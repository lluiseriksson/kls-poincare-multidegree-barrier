#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for Cycle #65 from certs/kls_cert.json."""

import json
import math
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

cert = json.loads(Path("certs/kls_cert.json").read_text(encoding="utf-8"))
Path("paper").mkdir(exist_ok=True)

# === FIGURE 1: Analytic Growth Floor & Certified K_d Profile ===
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0), dpi=300)

# Panel (a): Analytic floor curves K_1step(beta) vs K_multi(beta)
betas = np.linspace(0.22, 0.78, 400)
A_b = 4.0 / (1.0 - betas) - 2.0
K_1step = (A_b / betas) * np.power(A_b / 2.0, 2.0 / (A_b - 2.0))
K_multi = 4.0 / (betas * (1.0 - betas))

ax1.plot(betas, K_1step, color="#c0392b", lw=2.0, label=r"1-step floor $K_{\mathrm{1\mathrm{-}step}}(\beta)$ (min $20.082$)")
ax1.plot(betas, K_multi, color="#1f618d", lw=2.2, label=r"Multi-degree floor $K_{\mathrm{multi}}(\beta)=\frac{4}{\beta(1-\beta)}$ (min $16$)")
ax1.axhline(22.30, color="#c0392b", ls=":", lw=1.3, label=r"BK2026 certified $K=223/10=22.30$")
ax1.axhline(17.92, color="#117a65", ls="--", lw=1.5, label=r"This work certified $K_{\mathrm{tail}}=448/25=17.92$")
ax1.scatter([0.5], [16.0], color="#1f618d", s=38, zorder=5)
ax1.annotate(r"$(\frac{1}{2}, 16)$", xy=(0.5, 16.0), xytext=(0.54, 15.1),
             fontsize=8.5, color="#1f618d", arrowprops=dict(arrowstyle="->", color="#1f618d", lw=0.9))
ax1.set_xlim(0.22, 0.78)
ax1.set_ylim(14.5, 27.0)
ax1.set_xlabel(r"Curvature splitting parameter $\beta \in (0,1)$")
ax1.set_ylabel(r"Asymptotic geometric growth constant $K$")
ax1.set_title(r"(a) Breaking the 1-Step Barrier ($20.08 \to 16$)")
ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

# Panel (b): Certified K_d for d = 3..100 + uniform tail d >= 101
b1 = cert["block1_low_degree_poly_U"]
b2 = cert["block2_multidegree_telescoping"]
ds_b1 = [e["j"] for e in b1]
ks_b1 = [float(Fraction(e["K_step"])) for e in b1]
ds_b2a = [e["j"] for e in b2 if e["j"] <= 75]
ks_b2a = [float(Fraction(e["K_step"])) for e in b2 if e["j"] <= 75]
ds_b2b = [e["j"] for e in b2 if e["j"] >= 77]
ks_b2b = [float(Fraction(e["K_step"])) for e in b2 if e["j"] >= 77]

ax2.plot(ds_b1, ks_b1, "o-", color="#8e44ad", ms=4.5, lw=1.6, label=r"Block 1: Poly $U_d$ ($d=3\dots 6$)")
ax2.plot(ds_b2a, ks_b2a, "-", color="#1f618d", lw=2.0, label=r"Block 2a: Telescoping ($d=7\dots 75$, min $17.84$)")
ax2.plot(ds_b2b + [101, 115], ks_b2b + [17.92, 17.92], "-", color="#117a65", lw=2.2,
         label=r"Blocks 2b & 3: Uniform tail $K_{\mathrm{tail}}=17.92$ ($d \geq 77$)")
ax2.axhline(22.30, color="#c0392b", ls=":", lw=1.4, label=r"BK2026 uniform $K=22.30$")
ax2.axhline(16.00, color="#7f8c8d", ls="-.", lw=1.1, label=r"Multi-degree ideal floor $K^*=16$")
ax2.axvline(76, color="#95a5a6", ls="--", lw=0.9)
ax2.text(77.5, 21.3, r"Envelope" + "\n" + r"lock $d_1=76$", fontsize=7.8, color="#555555")
ax2.set_xlim(2, 115)
ax2.set_ylim(14.5, 23.2)
ax2.set_xlabel(r"Appell degree $d$")
ax2.set_ylabel(r"Certified step growth $K_d = c_d^2 / c_{d-1}^2$")
ax2.set_title(r"(b) Certified Step Ratios $K_d$ ($d=3\dots\infty$)")
ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.6)

fig.tight_layout()
fig.savefig("paper/fig1_barrier_and_growth.pdf", bbox_inches="tight")
plt.close(fig)

# === FIGURE 2: Lyapunov Ratio Trajectory & Explicit Constant Improvements ===
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0), dpi=300)

# Build exact c2[1..100] from cert
c2 = {1: Fraction(1), 2: Fraction(2)}
for e in b1 + b2:
    c2[e["j"]] = c2[e["j"] - 1] * Fraction(e["K_step"])
Kt = float(Fraction(cert["block3_uniform_infinite_tail"]["K_tail"]))
Ct = float(Fraction(cert["block3_uniform_infinite_tail"]["C_tail"]))
logc2 = {m: math.log(float(c2[m])) for m in range(1, 101)}

def run_traj(M0, L=100):
    ms = [1]
    rs = [M0]
    r = M0
    logu = math.log(M0)
    for m in range(1, L):
        lcm = logc2[m + 1] if m + 1 <= 100 else math.log(Ct) + (m - 1) * math.log(Kt)
        r = r - math.exp(lcm - logu)
        ms.append(m + 1)
        rs.append(r)
        if r <= 0:
            break
        logu += math.log(r)
    return ms, rs

m_cert, r_cert = run_traj(19.75, 100)
m_sub, r_sub = run_traj(19.65, 100)
m_bk, r_bk = run_traj(24.00, 100)

ax1.plot(m_cert, r_cert, color="#117a65", lw=2.2, label=r"Certified $M_0 = 79/4 = 19.75$ ($E_{100}>0$)")
ax1.plot(m_sub, r_sub, color="#d35400", lw=1.7, ls="--", label=r"Sub-threshold $M_0 = 19.65$ (crosses $K_{\mathrm{tail}}$)")
ax1.axhline(Kt, color="#1f618d", ls="-.", lw=1.4, label=r"Tail growth $K_{\mathrm{tail}} = 448/25 = 17.92$")
ax1.fill_between([1, 100], 17.0, Kt, color="#e74c3c", alpha=0.07)
ax1.scatter([100], [r_cert[-1]], color="#117a65", s=34, zorder=5)
ax1.annotate(r"$r_{100}=18.239$", xy=(100, r_cert[-1]), xytext=(72, 18.62),
             fontsize=8.3, color="#117a65", arrowprops=dict(arrowstyle="->", color="#117a65", lw=0.9))
ax1.set_xlim(1, 102)
ax1.set_ylim(17.5, 20.0)
ax1.set_xlabel(r"Lyapunov step $m$")
ax1.set_ylabel(r"Lower-bound ratio $r_m$")
ax1.set_title(r"(a) Multi-Step Lyapunov Trajectory ($m=1\dots 100$)")
ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

# Panel (b): Grouped bar comparison of the 4 explicit constants
labels = [r"$K_{\mathrm{tail}}$", r"$\|J\|^2$", r"$C_P(\mu)$", r"$C_{20c}$ (KLS)"]
bk_vals = [22.30, 24.00, 25.00, 5.0 * math.sqrt(math.pi)]
new_vals = [17.92, 19.75, 20.75, 1009239 / 125000]
x = np.arange(len(labels))
w = 0.35

rects1 = ax2.bar(x - w / 2, bk_vals, w, color="#c0392b", alpha=0.82, label="BK2026 (arXiv:2610.07728v3)")
rects2 = ax2.bar(x + w / 2, new_vals, w, color="#117a65", alpha=0.90, label="This work (exact-Q + Lean 4)")

for r1, r2, v1, v2 in zip(rects1, rects2, bk_vals, new_vals):
    pct = 100.0 * (v2 - v1) / v1
    ax2.text(r1.get_x() + r1.get_width() / 2, v1 + 0.35, f"{v1:.2f}", ha="center", va="bottom", fontsize=7.8, color="#922b21")
    ax2.text(r2.get_x() + r2.get_width() / 2, v2 + 0.35, f"{v2:.2f}\n({pct:+.1f}%)", ha="center", va="bottom", fontsize=7.6, color="#0e6251", fontweight="bold")

ax2.set_xticks(x)
ax2.set_xticklabels(labels)
ax2.set_ylim(0, 29.0)
ax2.set_ylabel("Certified explicit upper bound")
ax2.set_title("(b) Standing vs. New Explicit Constants")
ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

fig.tight_layout()
fig.savefig("paper/fig2_lyapunov_and_kls.pdf", bbox_inches="tight")
plt.close(fig)
print("Generated paper/fig1_barrier_and_growth.pdf and paper/fig2_lyapunov_and_kls.pdf successfully!")
