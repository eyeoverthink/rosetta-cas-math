# Rosetta CAS Math (`v1.0.0`)

[![CI](https://github.com/eyeoverthink/rosetta-cas-math/actions/workflows/ci.yml/badge.svg)](https://github.com/eyeoverthink/rosetta-cas-math/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

Hardened, **100% offline**, zero-dependency symbolic algebra, calculus, equation solver/verifier, central-difference numerical oracle, 2D plotter, and Ed25519 proof-receipt workbench extracted from `rosetta__rosetta-math.html` (fixing missing UTF-8 `<meta charset>`, removing disabled AI tutor chrome, and stripping external fonts).

- **Live Symbolic Math Studio:** https://eyeoverthink.github.io/rosetta-cas-math/
- **Repository:** https://github.com/eyeoverthink/rosetta-cas-math (`v1.0.0`, Apache-2.0)

---

## Capabilities

- **Polynomial Expansion:** `(x + 2)(x + 3) -> x^2 + 5x + 6`, `(2x - 1)^3 -> 8x^3 - 12x^2 + 6x - 1`.
- **Symbolic Differentiation + Numerical Oracle:** Product, quotient, chain, trigonometric, exponential, logarithm, and generalized logarithmic rules (`x^x` -> `x^x * (ln(x) + 1)`) checked live against central-difference `(f(x+h)-f(x-h))/(2h)`.
- **Symbolic Integration + Numerical Oracle:** Term-by-term polynomials, affine trig/exp, and log-derivative ratio matching (`x / (x^2 + 1) -> 0.5 * ln(|x^2 + 1|) + C`) checked live via $F'(x) \approx f(x)$.
- **Equation Solver & Candidate Verifier:** Exact linear & quadratic solver (real & complex roots) + residual checker `verifySolution()`.
- **Ed25519 Receipts:** WebCrypto SHA-256 + Ed25519 signature over canonical derivations.

## Quick Start

```bash
npm test
```

## License

Apache-2.0 — see [LICENSE](LICENSE).
