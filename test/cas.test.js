import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  VERSION,
  parseExpr,
  evaluateAst,
  expandPolynomial,
  differentiate,
  integrate,
  solveEquation,
  verifySolution,
  sealMathProof,
  verifyMathProof,
} from "../src/rosetta-cas.js";

const __dirname = path.dirname(fileURLToPath(import.meta.url));

test("Package parity: src/rosetta-cas.js and docs/rosetta-cas.js are byte-identical", () => {
  assert.equal(VERSION, "1.0.0");
  const a = fs.readFileSync(path.join(__dirname, "../src/rosetta-cas.js"), "utf8");
  const b = fs.readFileSync(path.join(__dirname, "../docs/rosetta-cas.js"), "utf8");
  assert.equal(a, b);
});

test("Unary vs power precedence (-2^2 = -4) and polynomial expansion", () => {
  assert.equal(evaluateAst(parseExpr("-2^2"), 0), -4);
  assert.equal(evaluateAst(parseExpr("2^-2"), 0), 0.25);

  const p1 = expandPolynomial("(x + 2)(x + 3)");
  assert.equal(p1.expanded, "x^2 + 5x + 6");
  assert.deepEqual(p1.coefficients, { 2: 1, 1: 5, 0: 6 });

  const p2 = expandPolynomial("(2x - 1)^3");
  assert.equal(p2.expanded, "8x^3 - 12x^2 + 6x - 1");
});

test("Symbolic differentiation with automatic central-difference oracle verification", () => {
  for (const expr of ["x^x", "sin(x^2)", "(3x^2 + 1) / (x + 2)", "exp(2x) * cos(x)"]) {
    const res = differentiate(expr);
    assert.equal(res.ok, true, `Oracle failed on ${expr}: maxError=${res.oracle.maxAbsError}`);
    assert.ok(res.oracle.testedPoints >= 3);
    assert.ok(res.oracle.maxAbsError < 1e-5, `Too much error on ${expr}: ${res.oracle.maxAbsError}`);
  }
});

test("Symbolic integration (polynomials, trig, exp, log-derivative P(x)/Q(x)) passes F'(x)==f(x) oracle", () => {
  for (const expr of ["3x^2 + 2x - 5", "x / (x^2 + 1)", "(2x + 3) / (x^2 + 3x + 5)", "cos(2x)", "exp(3x)"]) {
    const res = integrate(expr);
    assert.equal(res.ok, true, `Integration oracle failed on ${expr}`);
    assert.ok(res.oracle.maxAbsError < 1e-5);
  }
  assert.equal(integrate("x / (x^2 + 1)").integral, "0.5 * ln(|x^2 + 1|) + C");
});

test("Equation solver (linear, quadratic real & complex) + verifySolution + fail-closed syntax/Ed25519 receipt", async () => {
  const qReal = solveEquation("2x^2 - 5x + 3 = 0");
  assert.deepEqual(qReal.roots, [1, 1.5]);
  assert.equal(verifySolution("2x^2 - 5x + 3 = 0", 1).ok, true);
  assert.equal(verifySolution("2x^2 - 5x + 3 = 0", 2).ok, false);

  const qComplex = solveEquation("x^2 + 4 = 0");
  assert.deepEqual(qComplex.complexRoots, ["0 - 2i", "0 + 2i"]);

  const lin = solveEquation("3x - 9 = 0");
  assert.deepEqual(lin.roots, [3]);

  assert.throws(() => parseExpr("unknownFn(x)"), /UNKNOWN_SYMBOL/);

  const deriv = differentiate("x^x");
  const receipt = await sealMathProof(deriv);
  assert.equal((await verifyMathProof(receipt)).ok, true);
  const bad = structuredClone(receipt);
  bad.payload.summary = "tampered";
  assert.equal((await verifyMathProof(bad)).ok, false);
});
