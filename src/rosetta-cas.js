/**
 * rosetta-cas.js
 * Zero-Dependency Symbolic Algebra, Calculus, Equation Solver,
 * Central-Difference Numerical Verification Oracle & Ed25519 Proof Receipts.
 *
 * SPDX-License-Identifier: Apache-2.0
 */

const textEncoder = new TextEncoder();

export const VERSION = "1.0.0";

const ALLOWED_FUNCTIONS = new Set(["sin", "cos", "tan", "exp", "ln", "sqrt", "abs"]);

function bytesToHex(bytes) {
  let out = "";
  for (let i = 0; i < bytes.length; i++) out += bytes[i].toString(16).padStart(2, "0");
  return out;
}

function bytesToBase64(bytes) {
  if (typeof Buffer !== "undefined") return Buffer.from(bytes).toString("base64");
  let bin = "";
  for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
  return btoa(bin);
}

function base64ToBytes(b64) {
  if (typeof Buffer !== "undefined") return new Uint8Array(Buffer.from(b64, "base64"));
  const bin = atob(b64);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

/**
 * Normalize convenience glyphs (superscript ², − minus sign, ·) and tokenize.
 */
export function tokenize(input) {
  if (typeof input !== "string" || !input.trim()) {
    throw new Error("EMPTY_EXPRESSION");
  }
  const normalized = input
    .replace(/\u00b2/g, "^2")
    .replace(/\u00b3/g, "^3")
    .replace(/\u2212/g, "-")
    .replace(/\u00d7|\u22c5/g, "*")
    .replace(/\u00f7/g, "/");

  const tokens = [];
  let i = 0;
  while (i < normalized.length) {
    const ch = normalized[i];
    if (/\s/.test(ch)) {
      i += 1;
      continue;
    }
    if (/[0-9.]/.test(ch)) {
      let s = "";
      let dots = 0;
      while (i < normalized.length && /[0-9.]/.test(normalized[i])) {
        if (normalized[i] === ".") dots += 1;
        if (dots > 1) throw new Error("MALFORMED_NUMBER");
        s += normalized[i++];
      }
      const val = Number(s);
      if (!Number.isFinite(val)) throw new Error(`INVALID_NUMBER: ${s}`);
      tokens.push({ type: "num", value: val });
      continue;
    }
    if (/[a-zA-Z_]/.test(ch)) {
      let id = "";
      while (i < normalized.length && /[a-zA-Z0-9_]/.test(normalized[i])) id += normalized[i++];
      if (id === "x" || id === "pi" || id === "PI" || id === "e") {
        tokens.push({ type: "ident", value: id });
      } else if (ALLOWED_FUNCTIONS.has(id)) {
        tokens.push({ type: "func", value: id });
      } else {
        throw new Error(`UNKNOWN_SYMBOL: '${id}'`);
      }
      continue;
    }
    if ("+-*/^()=".includes(ch)) {
      tokens.push({ type: ch, value: ch });
      i += 1;
      continue;
    }
    throw new Error(`UNEXPECTED_CHARACTER: '${ch}'`);
  }
  return tokens;
}

const Num = (value) => ({ op: "num", value });
const Var = (name = "x") => ({ op: "var", name });
const Const = (name) => ({ op: "const", name });
const Neg = (arg) => ({ op: "neg", arg });
const Bin = (op, left, right) => ({ op, left, right });
const Call = (fn, arg) => ({ op: "call", fn, arg });

export function parseExpr(input) {
  const tokens = tokenize(input);
  let pos = 0;
  const peek = () => tokens[pos] || null;
  const consume = (expected) => {
    const t = peek();
    if (!t || (expected && t.type !== expected)) {
      throw new Error(`SYNTAX_ERROR: expected '${expected}', got '${t ? t.type : "EOF"}'`);
    }
    pos += 1;
    return t;
  };

  function startsImplicitFactor(tok) {
    return tok && (tok.type === "num" || tok.type === "ident" || tok.type === "func" || tok.type === "(");
  }

  function parseAdd() {
    let left = parseMul();
    while (peek() && (peek().type === "+" || peek().type === "-")) {
      const op = consume().type;
      left = Bin(op, left, parseMul());
    }
    return left;
  }

  function parseMul() {
    let left = parseUnary();
    while (peek()) {
      const t = peek().type;
      if (t === "*" || t === "/") {
        consume();
        left = Bin(t, left, parseUnary());
      } else if (startsImplicitFactor(peek())) {
        left = Bin("*", left, parseUnary());
      } else {
        break;
      }
    }
    return left;
  }

  function parseUnary() {
    if (peek() && peek().type === "-") {
      consume("-");
      return Neg(parseUnary());
    }
    if (peek() && peek().type === "+") {
      consume("+");
      return parseUnary();
    }
    return parsePower();
  }

  function parsePower() {
    const base = parsePrimary();
    if (peek() && peek().type === "^") {
      consume("^");
      return Bin("^", base, parseUnary());
    }
    return base;
  }

  function parsePrimary() {
    const tok = peek();
    if (!tok) throw new Error("UNEXPECTED_EOF");
    if (tok.type === "num") {
      consume("num");
      return Num(tok.value);
    }
    if (tok.type === "ident") {
      consume("ident");
      if (tok.value === "x") return Var("x");
      if (tok.value === "pi" || tok.value === "PI") return Const("pi");
      return Const("e");
    }
    if (tok.type === "func") {
      consume("func");
      consume("(");
      const arg = parseAdd();
      consume(")");
      return Call(tok.value, arg);
    }
    if (tok.type === "(") {
      consume("(");
      const inner = parseAdd();
      consume(")");
      return inner;
    }
    throw new Error(`UNEXPECTED_TOKEN: '${tok.type}'`);
  }

  const ast = parseAdd();
  if (pos !== tokens.length) {
    throw new Error(`TRAILING_TOKEN: '${tokens[pos].value}'`);
  }
  return ast;
}

export function evaluateAst(node, x = 0) {
  switch (node.op) {
    case "num": return node.value;
    case "var": return x;
    case "const": return node.name === "pi" ? Math.PI : Math.E;
    case "neg": return -evaluateAst(node.arg, x);
    case "call": {
      const v = evaluateAst(node.arg, x);
      switch (node.fn) {
        case "sin": return Math.sin(v);
        case "cos": return Math.cos(v);
        case "tan": return Math.tan(v);
        case "exp": return Math.exp(v);
        case "ln": return v > 0 ? Math.log(v) : NaN;
        case "sqrt": return v >= 0 ? Math.sqrt(v) : NaN;
        case "abs": return Math.abs(v);
        default: return NaN;
      }
    }
    case "+": return evaluateAst(node.left, x) + evaluateAst(node.right, x);
    case "-": return evaluateAst(node.left, x) - evaluateAst(node.right, x);
    case "*": return evaluateAst(node.left, x) * evaluateAst(node.right, x);
    case "/": {
      const den = evaluateAst(node.right, x);
      return den === 0 ? NaN : evaluateAst(node.left, x) / den;
    }
    case "^": return Math.pow(evaluateAst(node.left, x), evaluateAst(node.right, x));
    default: return NaN;
  }
}

export function simplifyAst(node) {
  if (!node) return node;
  if (node.op === "neg") {
    const a = simplifyAst(node.arg);
    if (a.op === "num") return Num(-a.value === 0 ? 0 : -a.value);
    if (a.op === "neg") return a.arg;
    return Neg(a);
  }
  if (node.op === "call") {
    const a = simplifyAst(node.arg);
    if (a.op === "num") {
      const val = evaluateAst(Call(node.fn, a), 0);
      if (Number.isFinite(val) && Math.abs(val - Math.round(val)) < 1e-12) {
        return Num(Math.round(val));
      }
    }
    return Call(node.fn, a);
  }
  if (!node.left) return node;

  const l = simplifyAst(node.left);
  const r = simplifyAst(node.right);

  switch (node.op) {
    case "+":
      if (l.op === "num" && l.value === 0) return r;
      if (r.op === "num" && r.value === 0) return l;
      if (l.op === "num" && r.op === "num") return Num(l.value + r.value);
      return Bin("+", l, r);
    case "-":
      if (r.op === "num" && r.value === 0) return l;
      if (l.op === "num" && l.value === 0) return simplifyAst(Neg(r));
      if (l.op === "num" && r.op === "num") return Num(l.value - r.value);
      if (formatAst(l) === formatAst(r)) return Num(0);
      return Bin("-", l, r);
    case "*":
      if ((l.op === "num" && l.value === 0) || (r.op === "num" && r.value === 0)) return Num(0);
      if (l.op === "num" && l.value === 1) return r;
      if (r.op === "num" && r.value === 1) return l;
      if (l.op === "num" && l.value === -1) return simplifyAst(Neg(r));
      if (r.op === "num" && r.value === -1) return simplifyAst(Neg(l));
      if (l.op === "num" && r.op === "num") return Num(l.value * r.value);
      return Bin("*", l, r);
    case "/":
      if (l.op === "num" && l.value === 0) return Num(0);
      if (r.op === "num" && r.value === 1) return l;
      if (l.op === "num" && r.op === "num" && r.value !== 0 && Number.isInteger(l.value / r.value)) {
        return Num(l.value / r.value);
      }
      return Bin("/", l, r);
    case "^":
      if (r.op === "num" && r.value === 0) return Num(1);
      if (r.op === "num" && r.value === 1) return l;
      if (l.op === "num" && r.op === "num") return Num(Math.pow(l.value, r.value));
      return Bin("^", l, r);
    default:
      return Bin(node.op, l, r);
  }
}

export function formatAst(node, parentPrec = 0) {
  if (!node) return "";
  switch (node.op) {
    case "num": return Number.isInteger(node.value) ? String(node.value) : String(Number(node.value.toFixed(6)));
    case "var": return "x";
    case "const": return node.name;
    case "call": return `${node.fn}(${formatAst(node.arg, 0)})`;
    case "neg": {
      const inner = formatAst(node.arg, 3);
      const s = `-${inner}`;
      return parentPrec > 3 ? `(${s})` : s;
    }
    case "+":
    case "-": {
      const l = formatAst(node.left, 1);
      const r = formatAst(node.right, 2);
      const s = `${l} ${node.op} ${r}`;
      return parentPrec > 1 ? `(${s})` : s;
    }
    case "*": {
      if (node.left.op === "num" && (node.right.op === "var" || node.right.op === "call")) {
        const coeff = node.left.value;
        if (coeff === 1) return formatAst(node.right, parentPrec);
        if (coeff === -1) return `-${formatAst(node.right, 3)}`;
      }
      const l = formatAst(node.left, 2);
      const r = formatAst(node.right, 2);
      const s = `${l} * ${r}`;
      return parentPrec > 2 ? `(${s})` : s;
    }
    case "/": {
      const l = formatAst(node.left, 2);
      const r = formatAst(node.right, 4);
      const s = `${l} / ${r}`;
      return parentPrec > 2 ? `(${s})` : s;
    }
    case "^": {
      const l = formatAst(node.left, 5);
      const r = formatAst(node.right, 4);
      const s = `${l}^${r}`;
      return parentPrec > 4 ? `(${s})` : s;
    }
    default:
      return "";
  }
}

// --- Polynomial Map Helpers ---
function polyAdd(a, b, sign = 1) {
  const out = new Map(a);
  for (const [deg, coeff] of b.entries()) {
    const next = (out.get(deg) || 0) + sign * coeff;
    if (Math.abs(next) < 1e-12) out.delete(deg);
    else out.set(deg, next);
  }
  return out;
}

function polyMul(a, b) {
  const out = new Map();
  for (const [d1, c1] of a.entries()) {
    for (const [d2, c2] of b.entries()) {
      const deg = d1 + d2;
      const next = (out.get(deg) || 0) + c1 * c2;
      if (Math.abs(next) < 1e-12) out.delete(deg);
      else out.set(deg, next);
    }
  }
  return out;
}

function astToPoly(node) {
  switch (node.op) {
    case "num": {
      const m = new Map();
      if (node.value !== 0) m.set(0, node.value);
      return m;
    }
    case "var": return new Map([[1, 1]]);
    case "neg": return polyAdd(new Map(), astToPoly(node.arg), -1);
    case "+": return polyAdd(astToPoly(node.left), astToPoly(node.right), 1);
    case "-": return polyAdd(astToPoly(node.left), astToPoly(node.right), -1);
    case "*": return polyMul(astToPoly(node.left), astToPoly(node.right));
    case "/": {
      const num = astToPoly(node.left);
      const den = astToPoly(node.right);
      if (!num || !den || den.size !== 1 || !den.has(0) || den.get(0) === 0) return null;
      return polyMul(num, new Map([[0, 1 / den.get(0)]]));
    }
    case "^": {
      if (node.right.op !== "num" || !Number.isInteger(node.right.value) || node.right.value < 0 || node.right.value > 12) {
        return null;
      }
      const base = astToPoly(node.left);
      if (!base) return null;
      let res = new Map([[0, 1]]);
      for (let i = 0; i < node.right.value; i++) res = polyMul(res, base);
      return res;
    }
    default:
      return null;
  }
}

export function formatPoly(poly) {
  if (!poly || poly.size === 0) return "0";
  const degrees = Array.from(poly.keys()).sort((a, b) => b - a);
  const parts = [];
  for (const d of degrees) {
    const c = poly.get(d);
    if (Math.abs(c) < 1e-12) continue;
    const absC = Math.abs(c);
    const numStr = Number.isInteger(absC) ? String(absC) : String(Number(absC.toFixed(6)));
    let term = "";
    if (d === 0) term = numStr;
    else if (d === 1) term = absC === 1 ? "x" : `${numStr}x`;
    else term = absC === 1 ? `x^${d}` : `${numStr}x^${d}`;
    if (parts.length === 0) parts.push(c < 0 ? `-${term}` : term);
    else parts.push(c < 0 ? ` - ${term}` : ` + ${term}`);
  }
  return parts.length === 0 ? "0" : parts.join("");
}

export function expandPolynomial(input) {
  const ast = parseExpr(input);
  const poly = astToPoly(ast);
  if (!poly) {
    throw new Error("NOT_A_POLYNOMIAL: expression contains non-polynomial operators or non-integer exponents");
  }
  const degree = poly.size === 0 ? 0 : Math.max(...poly.keys());
  const coefficients = {};
  for (const [d, c] of Array.from(poly.entries()).sort((a, b) => b[0] - a[0])) {
    coefficients[d] = Number(c.toFixed(10));
  }
  const expanded = formatPoly(poly);
  return {
    ok: true,
    mode: "EXPAND",
    input: formatAst(ast),
    expanded,
    degree,
    coefficients,
    steps: [
      `Parse AST: ${formatAst(ast)}`,
      `Distribute products and collect like powers of x up to degree ${degree}`,
      `Canonical polynomial form: ${expanded}`,
    ],
  };
}

function astDependsOnX(node) {
  if (!node) return false;
  if (node.op === "var") return true;
  if (node.arg) return astDependsOnX(node.arg);
  if (node.left || node.right) return astDependsOnX(node.left) || astDependsOnX(node.right);
  return false;
}

function derivAst(node, steps) {
  switch (node.op) {
    case "num":
    case "const":
      return Num(0);
    case "var":
      return Num(1);
    case "neg":
      return Neg(derivAst(node.arg, steps));
    case "+":
      return Bin("+", derivAst(node.left, steps), derivAst(node.right, steps));
    case "-":
      return Bin("-", derivAst(node.left, steps), derivAst(node.right, steps));
    case "*":
      steps.push(`Product rule: d/dx(${formatAst(node.left)} * ${formatAst(node.right)})`);
      return Bin("+", Bin("*", derivAst(node.left, steps), node.right), Bin("*", node.left, derivAst(node.right, steps)));
    case "/":
      steps.push(`Quotient rule: d/dx((${formatAst(node.left)}) / (${formatAst(node.right)}))`);
      return Bin(
        "/",
        Bin("-", Bin("*", derivAst(node.left, steps), node.right), Bin("*", node.left, derivAst(node.right, steps))),
        Bin("^", node.right, Num(2)),
      );
    case "^": {
      const f = node.left;
      const g = node.right;
      const depF = astDependsOnX(f);
      const depG = astDependsOnX(g);
      if (!depG && g.op === "num") {
        steps.push(`Power/chain rule on (${formatAst(f)})^${g.value}`);
        return Bin("*", Bin("*", Num(g.value), Bin("^", f, Num(g.value - 1))), derivAst(f, steps));
      }
      if (!depF) {
        steps.push(`Exponential rule on (${formatAst(f)})^(${formatAst(g)})`);
        return Bin("*", Bin("*", node, Call("ln", f)), derivAst(g, steps));
      }
      steps.push(`Generalized logarithmic differentiation on (${formatAst(f)})^(${formatAst(g)})`);
      return Bin(
        "*",
        node,
        Bin("+", Bin("*", derivAst(g, steps), Call("ln", f)), Bin("*", g, Bin("/", derivAst(f, steps), f))),
      );
    }
    case "call": {
      const u = node.arg;
      const du = derivAst(u, steps);
      steps.push(`Chain rule for ${node.fn}(${formatAst(u)})`);
      switch (node.fn) {
        case "sin": return Bin("*", Call("cos", u), du);
        case "cos": return Bin("*", Neg(Call("sin", u)), du);
        case "tan": return Bin("*", Bin("/", Num(1), Bin("^", Call("cos", u), Num(2))), du);
        case "exp": return Bin("*", Call("exp", u), du);
        case "ln": return Bin("*", Bin("/", Num(1), u), du);
        case "sqrt": return Bin("*", Bin("/", Num(1), Bin("*", Num(2), Call("sqrt", u))), du);
        default: throw new Error(`UNSUPPORTED_DERIVATIVE_FN: ${node.fn}`);
      }
    }
    default:
      throw new Error(`UNSUPPORTED_NODE: ${node.op}`);
  }
}

export function verifyDerivativeNumerical(fAst, dfAst, samples = [0.5, 1.25, 2.0, 3.0], h = 1e-6) {
  let maxAbsError = 0;
  let testedPoints = 0;
  for (const x of samples) {
    const fPlus = evaluateAst(fAst, x + h);
    const fMinus = evaluateAst(fAst, x - h);
    const dfVal = evaluateAst(dfAst, x);
    if (!Number.isFinite(fPlus) || !Number.isFinite(fMinus) || !Number.isFinite(dfVal)) continue;
    const numeric = (fPlus - fMinus) / (2 * h);
    const err = Math.abs(dfVal - numeric);
    if (err > maxAbsError) maxAbsError = err;
    testedPoints += 1;
  }
  return {
    verified: testedPoints > 0 && maxAbsError < 1e-4,
    testedPoints,
    maxAbsError,
  };
}

export function differentiate(input) {
  const ast = parseExpr(input);
  const steps = [`Input function: f(x) = ${formatAst(ast)}`];
  const rawDeriv = derivAst(ast, steps);
  const simplified = simplifyAst(simplifyAst(rawDeriv));
  const oracle = verifyDerivativeNumerical(ast, simplified);
  const derivativeStr = formatAst(simplified);
  steps.push(`Simplified derivative: f'(x) = ${derivativeStr}`);
  steps.push(`Central-difference oracle across ${oracle.testedPoints} sample(s): verified=${oracle.verified} (maxError=${oracle.maxAbsError.toExponential(2)})`);

  return {
    ok: oracle.verified,
    mode: "DIFFERENTIATE",
    input: formatAst(ast),
    derivative: derivativeStr,
    ast: simplified,
    steps,
    oracle,
  };
}

function matchLinearAffine(node) {
  // Matches a*x + b via polynomial extractor
  const p = astToPoly(node);
  if (!p) return null;
  for (const d of p.keys()) if (d > 1) return null;
  return { a: p.get(1) || 0, b: p.get(0) || 0 };
}

function matchLogDerivativeRatio(numPoly, denPoly) {
  // Check if numPoly(x) == k * denPoly'(x) for scalar constant k
  const denDeriv = new Map();
  for (const [d, c] of denPoly.entries()) {
    if (d > 0) denDeriv.set(d - 1, d * c);
  }
  if (denDeriv.size === 0) return null;
  const topDeg = Math.max(...denDeriv.keys());
  if (numPoly.size !== denDeriv.size) return null;
  const k = (numPoly.get(topDeg) || 0) / denDeriv.get(topDeg);
  if (!Number.isFinite(k) || k === 0) return null;
  for (const [d, c] of denDeriv.entries()) {
    if (Math.abs((numPoly.get(d) || 0) - k * c) > 1e-10) return null;
  }
  return k;
}

function buildAntiderivativeAst(node, steps) {
  // 1. Check polynomial directly
  const poly = astToPoly(node);
  if (poly) {
    steps.push(`Integrate polynomial term-by-term: ${formatPoly(poly)}`);
    const out = new Map();
    for (const [d, c] of poly.entries()) {
      out.set(d + 1, c / (d + 1));
    }
    const str = formatPoly(out);
    return { text: `${str} + C`, ast: parseExpr(str === "0" ? "0" : str) };
  }

  // 2. Sum / Difference split recursively
  if (node.op === "+" || node.op === "-") {
    const left = buildAntiderivativeAst(node.left, steps);
    const right = buildAntiderivativeAst(node.right, steps);
    return {
      text: `${left.text.replace(/ \+ C$/, "")} ${node.op} (${right.text.replace(/ \+ C$/, "")}) + C`,
      ast: Bin(node.op, left.ast, right.ast),
    };
  }

  // 3. Scalar multiple k * u
  if (node.op === "*" && !astDependsOnX(node.left)) {
    const sub = buildAntiderivativeAst(node.right, steps);
    const kAst = node.left;
    return {
      text: `${formatAst(kAst)} * (${sub.text.replace(/ \+ C$/, "")}) + C`,
      ast: simplifyAst(Bin("*", kAst, sub.ast)),
    };
  }
  if (node.op === "*" && !astDependsOnX(node.right)) {
    const sub = buildAntiderivativeAst(node.left, steps);
    return {
      text: `${formatAst(node.right)} * (${sub.text.replace(/ \+ C$/, "")}) + C`,
      ast: simplifyAst(Bin("*", node.right, sub.ast)),
    };
  }

  // 4. Elementary calls on affine argument (a*x + b)
  if (node.op === "call") {
    const aff = matchLinearAffine(node.arg);
    if (aff && aff.a !== 0) {
      const uStr = formatAst(node.arg);
      const scale = 1 / aff.a;
      const scaleStr = Number.isInteger(scale) ? String(scale) : String(Number(scale.toFixed(6)));
      if (node.fn === "sin") {
        steps.push(`Antiderivative of sin(${uStr}) is (-1/${aff.a})*cos(${uStr})`);
        const ast = simplifyAst(Bin("*", Num(-scale), Call("cos", node.arg)));
        return { text: `${formatAst(ast)} + C`, ast };
      }
      if (node.fn === "cos") {
        steps.push(`Antiderivative of cos(${uStr}) is (1/${aff.a})*sin(${uStr})`);
        const ast = simplifyAst(Bin("*", Num(scale), Call("sin", node.arg)));
        return { text: `${formatAst(ast)} + C`, ast };
      }
      if (node.fn === "exp") {
        steps.push(`Antiderivative of exp(${uStr}) is (1/${aff.a})*exp(${uStr})`);
        const ast = simplifyAst(Bin("*", Num(scale), Call("exp", node.arg)));
        return { text: `${formatAst(ast)} + C`, ast };
      }
    }
  }

  // 5. Log-derivative ratio P(x) / Q(x) where P(x) = k * Q'(x) -> k * ln|Q(x)|
  if (node.op === "/") {
    const numP = astToPoly(node.left);
    const denP = astToPoly(node.right);
    if (numP && denP) {
      const k = matchLogDerivativeRatio(numP, denP);
      if (k !== null) {
        const qStr = formatPoly(denP);
        const kFormatted = Number.isInteger(k) ? String(k) : String(Number(k.toFixed(6)));
        steps.push(`Log-derivative match: numerator = ${kFormatted} * d/dx(${qStr})`);
        const ast = simplifyAst(Bin("*", Num(k), Call("ln", Call("abs", node.right))));
        const text = k === 1 ? `ln(|${qStr}|) + C` : `${kFormatted} * ln(|${qStr}|) + C`;
        return { text, ast };
      }
    }
  }

  throw new Error(`UNSUPPORTED_CLOSED_FORM_INTEGRAL: '${formatAst(node)}'`);
}

export function integrate(input) {
  const ast = parseExpr(input);
  const steps = [`Integrand: f(x) = ${formatAst(ast)}`];
  const { text, ast: F } = buildAntiderivativeAst(ast, steps);

  // Verify F'(x) ~= f(x) numerically across sample points
  const h = 1e-6;
  let maxAbsError = 0;
  let testedPoints = 0;
  for (const x of [0.5, 1.25, 2.0, 2.75]) {
    const fVal = evaluateAst(ast, x);
    const FPlus = evaluateAst(F, x + h);
    const FMinus = evaluateAst(F, x - h);
    if (!Number.isFinite(fVal) || !Number.isFinite(FPlus) || !Number.isFinite(FMinus)) continue;
    const numeric = (FPlus - FMinus) / (2 * h);
    const err = Math.abs(numeric - fVal);
    if (err > maxAbsError) maxAbsError = err;
    testedPoints += 1;
  }
  const verified = testedPoints > 0 && maxAbsError < 1e-4;
  steps.push(`Antiderivative: ∫ f(x) dx = ${text}`);
  steps.push(`Oracle F'(x) == f(x) check across ${testedPoints} sample(s): verified=${verified} (maxError=${maxAbsError.toExponential(2)})`);

  return {
    ok: verified,
    mode: "INTEGRATE",
    input: formatAst(ast),
    integral: text,
    antiderivativeAst: F,
    steps,
    oracle: { verified, testedPoints, maxAbsError },
  };
}

export function solveEquation(eqInput) {
  const parts = String(eqInput).split("=");
  if (parts.length !== 2) {
    throw new Error("EQUATION_REQUIRES_ONE_EQUALS: expected 'LHS = RHS'");
  }
  const lhsAst = parseExpr(parts[0]);
  const rhsAst = parseExpr(parts[1]);
  const lhsPoly = astToPoly(lhsAst);
  const rhsPoly = astToPoly(rhsAst);
  if (!lhsPoly || !rhsPoly) {
    throw new Error("SOLVER_REQUIRES_POLYNOMIAL_SIDES");
  }
  const net = polyAdd(lhsPoly, rhsPoly, -1);
  const degree = net.size === 0 ? 0 : Math.max(...net.keys());
  if (degree > 2) {
    throw new Error(`SOLVER_SUPPORTS_UP_TO_QUADRATIC (got degree ${degree})`);
  }

  const a = net.get(2) || 0;
  const b = net.get(1) || 0;
  const c = net.get(0) || 0;
  const steps = [`Standard form (LHS - RHS = 0): ${formatPoly(net)} = 0`];

  if (degree === 0) {
    const identity = Math.abs(c) < 1e-12;
    return {
      ok: true,
      mode: "SOLVE",
      equation: `${formatAst(lhsAst)} = ${formatAst(rhsAst)}`,
      degree: 0,
      roots: [],
      classification: identity ? "IDENTITY_ALL_REALS" : "INCONSISTENT_NO_SOLUTION",
      steps,
    };
  }

  if (Math.abs(a) < 1e-12) {
    const root = -c / b;
    steps.push(`Linear solution: x = -(${c}) / ${b} = ${root}`);
    return {
      ok: true,
      mode: "SOLVE",
      equation: `${formatAst(lhsAst)} = ${formatAst(rhsAst)}`,
      degree: 1,
      roots: [root],
      complexRoots: null,
      steps,
    };
  }

  const disc = b * b - 4 * a * c;
  steps.push(`Quadratic discriminant D = b^2 - 4ac = ${disc}`);
  if (disc >= 0) {
    const sqrtD = Math.sqrt(disc);
    const r1 = (-b - sqrtD) / (2 * a);
    const r2 = (-b + sqrtD) / (2 * a);
    const roots = Math.abs(r1 - r2) < 1e-12 ? [r1] : [r1, r2].sort((u, v) => u - v);
    steps.push(`Real root(s): ${roots.map((r) => `x = ${r}`).join(", ")}`);
    return {
      ok: true,
      mode: "SOLVE",
      equation: `${formatAst(lhsAst)} = ${formatAst(rhsAst)}`,
      degree: 2,
      discriminant: disc,
      roots,
      complexRoots: null,
      steps,
    };
  }

  const realPart = -b / (2 * a);
  const imagPart = Math.sqrt(-disc) / (2 * a);
  steps.push(`Complex conjugate roots: ${realPart} +- ${imagPart}i`);
  return {
    ok: true,
    mode: "SOLVE",
    equation: `${formatAst(lhsAst)} = ${formatAst(rhsAst)}`,
    degree: 2,
    discriminant: disc,
    roots: [],
    complexRoots: [`${realPart} - ${imagPart}i`, `${realPart} + ${imagPart}i`],
    steps,
  };
}

export function verifySolution(eqInput, candidateX) {
  const x = Number(candidateX);
  if (!Number.isFinite(x)) throw new Error("NON_FINITE_CANDIDATE_X");
  const parts = String(eqInput).split("=");
  if (parts.length !== 2) throw new Error("EQUATION_REQUIRES_ONE_EQUALS");
  const lhsVal = evaluateAst(parseExpr(parts[0]), x);
  const rhsVal = evaluateAst(parseExpr(parts[1]), x);
  const residual = Math.abs(lhsVal - rhsVal);
  const ok = Number.isFinite(residual) && residual < 1e-9;
  return {
    ok,
    candidateX: x,
    lhs: lhsVal,
    rhs: rhsVal,
    residual,
    message: ok
      ? `Correct — x = ${x} satisfies ${eqInput.trim()} (residual=${residual.toExponential(2)}).`
      : `Mismatch — at x = ${x}, LHS=${lhsVal} vs RHS=${rhsVal} (residual=${residual.toExponential(2)}).`,
  };
}

export async function sealMathProof(derivationResult, options = {}) {
  const issuedAt = options.issuedAt || new Date().toISOString();
  const keyPair =
    options.keyPair ||
    (await globalThis.crypto.subtle.generateKey({ name: "Ed25519" }, true, ["sign", "verify"]));
  const payload = {
    schema: "rosetta-cas-math/1",
    issuedAt,
    mode: derivationResult.mode || "CUSTOM",
    input: derivationResult.input || derivationResult.equation || "",
    ok: Boolean(derivationResult.ok),
    summary:
      derivationResult.expanded ||
      derivationResult.derivative ||
      derivationResult.integral ||
      JSON.stringify(derivationResult.roots || derivationResult.complexRoots || []),
  };
  const digest = await globalThis.crypto.subtle.digest("SHA-256", textEncoder.encode(JSON.stringify(payload)));
  payload.sha256Hex = bytesToHex(new Uint8Array(digest));
  const sig = new Uint8Array(
    await globalThis.crypto.subtle.sign("Ed25519", keyPair.privateKey, textEncoder.encode(JSON.stringify(payload))),
  );
  const spki = new Uint8Array(await globalThis.crypto.subtle.exportKey("spki", keyPair.publicKey));
  return {
    payload,
    signatureB64: bytesToBase64(sig),
    publicKeySpkiB64: bytesToBase64(spki),
    edFxTag: `ED-FX:${bytesToHex(sig.slice(0, 8)).toUpperCase()}`,
  };
}

export async function verifyMathProof(receipt) {
  if (!receipt || !receipt.payload || receipt.payload.schema !== "rosetta-cas-math/1") {
    return { ok: false, error: "INVALID_RECEIPT_SCHEMA" };
  }
  try {
    const pub = await globalThis.crypto.subtle.importKey(
      "spki",
      base64ToBytes(receipt.publicKeySpkiB64),
      { name: "Ed25519" },
      false,
      ["verify"],
    );
    const sigValid = await globalThis.crypto.subtle.verify(
      "Ed25519",
      pub,
      base64ToBytes(receipt.signatureB64),
      textEncoder.encode(JSON.stringify(receipt.payload)),
    );
    return { ok: sigValid, signatureValid: sigValid };
  } catch (err) {
    return { ok: false, signatureValid: false, error: err.message };
  }
}
