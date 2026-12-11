# Multi-Degree Telescoping Perspective Barriers for Improved Explicit Poincaré and KLS Constants

[![CI](https://github.com/lluiseriksson/kls-poincare-multidegree-barrier/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/kls-poincare-multidegree-barrier/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Exact-$\mathbb{Q}$ certificate, AST-audited zero-float verifier, adversarial test suite, and standalone `Init`-only Lean 4.36.0 formalization for:

> **Lluis Eriksson**, *Multi-Degree Telescoping Perspective Barriers and Improved Explicit Poincaré and KLS Constants for Isotropic Log-Concave Measures*, AIRR.SCIENCE `ARR-2026-Z9SJPBNSP8KHVHKE` (2026).

## Headline Certified Bounds

Building on the Appell-energy and centered-integration operator framework of Balasubramanian & Kasiviswanathan (`arXiv:2610.07728v3`, 2026) and Klartag's Cheeger–Poincaré bridge (`arXiv:2303.14938`, Eq. 1.4), this repository proves:

| Quantity | Standing (`arXiv:2610.07728v3` / `2303.14938`) | This Work (Exact $\mathbb{Q}$) | Decimal | Improvement |
| --- | :---: | :---: | :---: | :---: |
| Cubic constant $B_3 = h_3/36$ | $121/4 = 30.25$ | **`601/20`** | $30.0500$ | $-0.66\%$ |
| Uniform Appell growth $K_{\mathrm{tail}}$ | $223/10 = 22.30$ | **`448/25`** | $17.9200$ | **$-19.64\%$** |
| Centered integration norm $\|J\|_{\mathrm{op}}^2$ | $24$ | **`79/4`** | $19.7500$ | **$-17.71\%$** |
| Poincaré constant $C_P(\mu)$ | $25$ | **`83/4`** | $20.7500$ | **$-17.00\%$** |
| KLS inverse Cheeger constant $C_{20c}$ | $5\sqrt{\pi} \approx 8.86227$ | **`1009239/125000`** | $8.073912$ | **$-8.90\%$** |

Key structural results:
1. **Breaking the 1-Step Perspective Floor ($20.0819 \to 16$):** Multi-degree convex perspective barriers preserve simultaneous all-degree terminal cumulant cancellation under a single perturbation $f_t = f_* + t\ell_{B_1}$ and lower the ideal analytic floor from $K_{\mathrm{1\text{-}step}}^* \approx 20.0819$ to $K_{\mathrm{multi}}^* = \min_{\beta \in (0,1)} \frac{4}{\beta(1-\beta)} = 16$ (uniquely at $\beta = 1/2, \lambda = 3/4$).
2. **Exact-$\mathbb{Q}$ Four-Block Certificate (`certs/kls_cert.json`):**
   - **Block 1 (`d = 3..6`):** Degree-3 concave polynomial inverse barriers certified via exact rational Bernstein arithmetic over $\mathbb{Q}$.
   - **Block 2 (`d = 7..100`):** Exact multi-degree telescoping linear barriers with exact envelope lock at $d_1 = 76$.
   - **Block 3 (ALL `d >= 101`):** Uniform all-$d$ infinite-tail theorem proving $c_d^2 \le \frac{71}{40}\left(\frac{448}{25}\right)^{d-2}$ for every $d \ge 3$.
   - **Block 4 (Lyapunov & KLS):** 99-step conservative rational lower-bound Lyapunov induction + monotone tail energy $E_{100} > 0$ + Machin's alternating series proof of $\pi < 355/113$.
3. **Weighted-Shift Sharpness:** Explicit backward weighted shift $J$ and diagonal defect $L$ showing the discrete Lyapunov recurrence is algebraically sharp ($M_* \in (19.74, 19.75]$).

## Quick Verification

```bash
# 1. AST-audited zero-float rational verifier (pure Python stdlib, 0 floats)
python3 src/verify_zero_float.py

# 2. 12-test adversarial suite (mpmath 50-dps cross-check + 9 negative tamper controls)
pytest -W error -v tests/test_adversarial.py

# 3. Standalone Init-only Lean 4.36.0 formalization (15 theorems, 0 warnings, 0 sorryAx)
lean -DwarningAsError=true lean/KlsPoincare.lean
```

## Repository Layout

- `certs/kls_cert.json` — Complete exact-$\mathbb{Q}$ four-block certificate (SHA-256: `f6b1e228aa86daebcbd8d7d0ec96d52ccadbec1fe337b525cff32b0b7bce30a9`).
- `src/verify_zero_float.py` — Pure stdlib AST-audited zero-float verifier (`(0, 0, 0, 0)`).
- `src/gen_full_cert.py` — Reproducible certificate generator.
- `src/make_figures.py` — Publication figure generator (`paper/fig1_barrier_and_growth.pdf`, `paper/fig2_lyapunov_and_kls.pdf`).
- `lean/KlsPoincare.lean` — Standalone `Init`-only Lean 4.36.0 formalization (`15` theorems).
- `tests/test_adversarial.py` — 12-test adversarial verification suite.
- `paper/` — LaTeX manuscript, bibliography, figures, and compiled PDF.

## License

MIT License — see [LICENSE](LICENSE).
