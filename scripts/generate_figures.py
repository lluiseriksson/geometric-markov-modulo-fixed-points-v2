#!/usr/bin/env python3
"""Deterministic vector PDF figure generator for ARR-2026-1HR3DENYAZ9S8VCR v2.

Note: Plotting scripts live in scripts/ (outside the zero-float audited src/ and tests/).
All curves and marked points match the exact analytical formulas proved in Lean 4 and src/exact_verify.py.
"""
from __future__ import annotations

import pathlib
import numpy as np
from scipy.linalg import expm
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches

FIG_DIR = pathlib.Path(__file__).resolve().parent.parent / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8), gridspec_kw={"width_ratios": [1.35, 1.0]})

    t = np.linspace(0.0, 0.995, 500)
    full_dir = (1 - t**2) * (2 + t**2) / (1 + t**2)
    v1_col = (1 - t**2) * (1 + t)**2 / (1 + t**2)
    v2_col = (1 - t**2) / (1 + t**2)

    ax1.plot(t, full_dir, lw=2.0, color="#1f4e79", label=r"Full Dirichlet $-\langle X, \mathcal{L}X\rangle_\mu$")
    ax1.plot(t, v1_col, lw=2.0, ls="--", color="#b83227", label=r"Refuted v1 collar $\mathcal{D}_B(P_{B^{+1}}X)$")
    ax1.plot(t, v2_col, lw=2.0, ls="-.", color="#2e7d32", label=r"Proved v2 collar $\mathcal{D}_B(P_{B^{+2}}X)$")

    mask = t >= 0.5
    ax1.fill_between(t[mask], full_dir[mask], v1_col[mask], color="#b83227", alpha=0.16,
                     label=r"v1 violation ($t > 1/2$, $\beta J > \frac{1}{2}\ln 3$)")
    ax1.axvline(0.5, color="#555555", ls=":", lw=1.2)
    ax1.text(0.515, 0.14, r"$t_c = \frac{1}{2}$", fontsize=9, color="#333333")

    # Exact rational witness t = 3/5
    tw = 0.6
    ax1.scatter([tw, tw, tw], [472/425, 512/425, 8/17], color=["#1f4e79", "#b83227", "#2e7d32"], s=36, zorder=5)
    ax1.annotate(r"Exact witness $t=3/5$: excess $+8/85$",
                 xy=(tw, 512/425), xytext=(0.18, 1.56),
                 arrowprops=dict(arrowstyle="->", color="#b83227", lw=1.0),
                 fontsize=8.3, color="#8a1c14")

    ax1.set_xlabel(r"Coupling parameter $t = \tanh(\beta J)$")
    ax1.set_ylabel(r"Dirichlet functional value")
    ax1.set_title(r"(a) Sharp $N=4$ threshold for $X = \sigma_0^z + \sigma_1^z$")
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(0.0, 2.15)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)
    ax1.grid(alpha=0.22)

    # Panel (b): 2D 2x3 Ising ladder collar-shadow diagram (clean non-overlapping layout)
    ax2.set_xlim(-0.55, 2.65)
    ax2.set_ylim(-0.85, 1.80)
    ax2.axis("off")
    ax2.set_title(r"(b) 2D $2\times 3$ ladder collar-shadow vacuity")

    # Region boxes
    ax2.add_patch(patches.FancyBboxPatch((-0.34, -0.32), 0.68, 1.60, boxstyle="round,pad=0.05",
                                         fc="#e8f1fa", ec="#1f4e79", lw=1.4))
    ax2.add_patch(patches.FancyBboxPatch((0.66, -0.32), 0.68, 1.60, boxstyle="round,pad=0.05",
                                         fc="#fff5d6", ec="#b37b00", lw=1.4, ls="--"))
    ax2.add_patch(patches.FancyBboxPatch((1.66, -0.32), 0.68, 1.60, boxstyle="round,pad=0.05",
                                         fc="#e7f5e8", ec="#2e7d32", lw=1.4))
    # Outer U = S_B U W_B dashed frame
    ax2.add_patch(patches.FancyBboxPatch((0.55, -0.45), 1.90, 1.86, boxstyle="round,pad=0.05",
                                         fc="none", ec="#444444", lw=1.1, ls=":"))

    pos = [(0, 1.0), (0, 0.05), (1, 1.0), (1, 0.05), (2, 1.0), (2, 0.05)]
    edges = [(0, 1), (2, 3), (4, 5), (0, 2), (1, 3), (2, 4), (3, 5)]
    for u, v in edges:
        ax2.plot([pos[u][0], pos[v][0]], [pos[u][1], pos[v][1]], color="#444444", lw=1.5, zorder=1)
    colors = ["#1f4e79", "#1f4e79", "#b37b00", "#b37b00", "#2e7d32", "#2e7d32"]
    labels = ["(0,0)", "(1,0)", "(0,1)", "(1,1)", "(0,2)", "(1,2)"]
    for (x, y), col, lbl in zip(pos, colors, labels):
        ax2.scatter([x], [y], s=230, color=col, edgecolors="white", lw=1.2, zorder=3)
        ax2.text(x, y - 0.18, lbl, ha="center", va="top", fontsize=7.5, color="#222222")

    ax2.text(0.0, 1.56, r"Bulk $A$", ha="center", fontsize=8.8, fontweight="bold", color="#1f4e79")
    ax2.text(1.0, 1.56, r"Shadow $S_B$", ha="center", fontsize=8.8, fontweight="bold", color="#9a6800")
    ax2.text(2.0, 1.56, r"Collar $W_B=B$", ha="center", fontsize=8.8, fontweight="bold", color="#2e7d32")
    ax2.text(1.05, -0.72, r"$U = S_B \cup W_B$: $P_U X = P_{S_B} X \Rightarrow \mathcal{D}_B(P_U X) = 0$",
             ha="center", fontsize=8.2, color="#222222")

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_bulk_collar_threshold.pdf")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8))

    betas = np.linspace(0.05, 2.2, 200)
    r_inst_arr = []
    R_M9_arr = []
    lam1_arr = []
    lam_inf_arr = []
    N = 9

    for b in betas:
        t = np.tanh(b)
        r_inst_arr.append((1 - t**2) / (1 + t**2))
        lam_inf_arr.append((1 - t)**2 / (1 + t**2))
        G = np.array([[t**abs(i - j) for j in range(N)] for i in range(N)])
        Lmat = np.zeros((N, N))
        a = t / (1 + t**2)
        Lmat[0, 0] = 1.0; Lmat[1, 0] = -t
        Lmat[N - 1, N - 1] = 1.0; Lmat[N - 2, N - 1] = -t
        for i in range(1, N - 1):
            Lmat[i, i] = 1.0; Lmat[i - 1, i] = -a; Lmat[i + 1, i] = -a
        ones = np.ones(N)
        R_M9_arr.append((ones @ (G @ Lmat) @ ones) / (ones @ G @ ones))
        lam1_arr.append(np.min(np.real(np.linalg.eigvals(Lmat))))

    ax1.semilogy(betas, r_inst_arr, lw=2.0, color="#b83227", ls="--",
                 label=r"Instantaneous $r_{\mathrm{inst}} = \mathrm{sech}(2\beta J)$ (v1 Cor. A.6)")
    ax1.semilogy(betas, R_M9_arr, lw=1.9, color="#d97706", label=r"Magnetization Rayleigh $R(M_9; t)$")
    ax1.semilogy(betas, lam1_arr, lw=2.0, color="#1f4e79", label=r"Exact $N=9$ gap $\lambda_1(9, t)$")
    ax1.semilogy(betas, lam_inf_arr, lw=1.7, color="#2e7d32", ls=":", label=r"Bulk limit $\lambda_\infty = 1 - \tanh(2\beta J)$")
    ax1.axvline(1.0, color="#666666", ls=":", lw=1.0)
    ax1.scatter([1.0, 1.0, 1.0], [1/np.cosh(2), 0.064280, 0.058922],
                color=["#b83227", "#d97706", "#1f4e79"], s=32, zorder=5)
    ax1.text(1.04, 0.30, r"$\beta J = 1$ benchmark", fontsize=8.2, color="#444444")
    ax1.set_xlabel(r"Inverse coupling $\beta J$")
    ax1.set_ylabel(r"Decay rate (log scale)")
    ax1.set_title(r"(a) Exact $N=9$ Ising-Z rate hierarchy")
    ax1.set_xlim(0.05, 2.2)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=8.0)
    ax1.grid(alpha=0.22, which="both")

    # Panel (b): Time evolution of ||e^{t L} sigma_2^z||_{2,mu} at N=9, beta*J=1
    t_val = np.tanh(1.0)
    G = np.array([[t_val**abs(i - j) for j in range(N)] for i in range(N)])
    Lmat = np.zeros((N, N))
    a = t_val / (1 + t_val**2)
    Lmat[0, 0] = 1.0; Lmat[1, 0] = -t_val
    Lmat[N - 1, N - 1] = 1.0; Lmat[N - 2, N - 1] = -t_val
    for i in range(1, N - 1):
        Lmat[i, i] = 1.0; Lmat[i - 1, i] = -a; Lmat[i + 1, i] = -a

    r_inst_1 = (1 - t_val**2) / (1 + t_val**2)
    lam1_1 = np.min(np.real(np.linalg.eigvals(Lmat)))

    e2 = np.zeros(N); e2[2] = 1.0
    times = np.linspace(0.0, 22.0, 220)
    norms = []
    for tau in times:
        vec = expm(-tau * Lmat) @ e2
        norms.append(np.sqrt(float(vec @ G @ vec)))
    norms = np.array(norms)

    ax2.semilogy(times, norms, lw=2.2, color="#1f4e79", label=r"Exact $\|e^{t\mathcal{L}}(\sigma_2^z)\|_{2,\mu}$")
    ax2.semilogy(times, np.exp(-r_inst_1 * times), lw=1.8, ls="--", color="#b83227",
                 label=r"Refuted v1 bound $e^{-0.2658\, t}$")
    ax2.semilogy(times, np.exp(-lam1_1 * times), lw=1.6, ls=":", color="#2e7d32",
                 label=r"True spectral bound $e^{-0.0589\, t}$")
    ax2.fill_between(times, np.exp(-r_inst_1 * times), norms, where=(norms > np.exp(-r_inst_1 * times)),
                     color="#b83227", alpha=0.14, label=r"v1 Cor. A.6 violation region")

    ax2.set_xlabel(r"Evolution time $t$")
    ax2.set_ylabel(r"Normalized $L^2(\mu)$ norm")
    ax2.set_title(r"(b) Semigroup decay failure on $N=9$, $\beta J = 1$, $i = 2$")
    ax2.set_xlim(0.0, 22.0)
    ax2.set_ylim(1e-3, 1.3)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=8.0)
    ax2.grid(alpha=0.22, which="both")

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_ising_semigroup_paradox.pdf")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8))

    eta = np.linspace(0.0, 0.999, 400)

    def Lambda(l1: float, l2: float, e: np.ndarray) -> np.ndarray:
        return 0.5 * ((l1 + l2) - np.sqrt((l1 - l2)**2 + 4 * l1 * l2 * e**2))

    ax1.plot(eta, Lambda(1.0, 1.0, eta), lw=2.1, color="#1f4e79", label=r"Exact $\Lambda(1, 1; \eta) = 1 - \eta$")
    ax1.plot(eta, Lambda(1.0, 2.0, eta), lw=1.9, color="#2e7d32", label=r"Exact $\Lambda(1, 2; \eta)$")
    ax1.plot(eta, Lambda(1.0, 5.0, eta), lw=1.9, color="#7b2cbf", ls="-.", label=r"Exact $\Lambda(1, 5; \eta)$")
    ax1.plot(eta, 1.0 - eta, lw=1.2, color="#666666", ls=":", label=r"Universal bound $\min(\lambda_1,\lambda_2)(1-\eta)$")

    # Exact models attaining equality
    ax1.scatter([9/25], [16/25], s=55, color="#d97706", edgecolors="black", zorder=6)
    ax1.annotate(r"5-spin Ising ($w=1$): $(\frac{9}{25}, \frac{16}{25})$",
                 xy=(9/25, 16/25), xytext=(0.06, 0.42),
                 arrowprops=dict(arrowstyle="->", color="#b35c00", lw=1.0), fontsize=8.2)
    ax1.scatter([3/5], [2/5], s=55, color="#b83227", edgecolors="black", zorder=6)
    ax1.annotate(r"4D DFS tilted dephasing: $(\frac{3}{5}, \frac{2}{5})$",
                 xy=(3/5, 2/5), xytext=(0.24, 0.14),
                 arrowprops=dict(arrowstyle="->", color="#b83227", lw=1.0), fontsize=8.2)

    ax1.set_xlabel(r"Static collar contraction (Friedrichs cosine) $\eta$")
    ax1.set_ylabel(r"Quotient spectral gap $\Lambda(\lambda_1, \lambda_2; \eta)$")
    ax1.set_title(r"(a) Unconditional Two-Projection Quotient Gap")
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(0.0, 1.06)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=8.0)
    ax1.grid(alpha=0.22)

    # Panel (b): Collar-width scaling on 1D Ising overlapping-block model
    ws = np.arange(1, 7)
    for t_val, lbl, col, mk in [
        (0.5, r"$t = 1/2$", "#2e7d32", "o"),
        (0.6, r"$t = 3/5$ ($e^{\beta J}=2$)", "#1f4e79", "s"),
        (0.75, r"$t = 3/4$", "#d97706", "^"),
        (0.9, r"$t = 9/10$", "#b83227", "D"),
    ]:
        gaps = 1.0 - t_val**(ws + 1)
        ax2.plot(ws, gaps, marker=mk, lw=1.8, ms=5.5, color=col, label=lbl)

    ax2.axhline(1.0, color="#555555", ls=":", lw=1.1, label=r"Local block rate $\gamma = 1$")
    ax2.set_xlabel(r"Collar width $w = |B|$")
    ax2.set_ylabel(r"Exact two-block gap $\lambda_{\mathrm{gap}}(w) = 1 - t^{w+1}$")
    ax2.set_title(r"(b) Exponential collar-width inheritance ($\gamma_1 = \gamma_2 = 1$)")
    ax2.set_xticks(ws)
    ax2.set_ylim(0.0, 1.08)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=8.2)
    ax2.grid(alpha=0.22)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_two_projection_quotient_gap.pdf")
    plt.close(fig)


def make_fig4() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8))

    # Panel (a): Matched Stroock-Varopoulos LSI vs Quotient MLSI on 2-state reset channel
    ps = np.geomspace(1e-4, 0.4999, 160)
    matched_lsi = 2.0 * (1 - 2 * ps) / np.log((1 - ps) / ps)
    qmlsi = []
    q_grid = np.linspace(1e-6, 1 - 1e-6, 4000)
    for p in ps:
        qg = q_grid[np.abs(q_grid - p) > 1e-6]
        dqp = qg * np.log(qg / p) + (1 - qg) * np.log((1 - qg) / (1 - p))
        dpq = p * np.log(p / qg) + (1 - p) * np.log((1 - p) / (1 - qg))
        qmlsi.append(float(np.min((dqp + dpq) / (2 * dqp))))

    ax1.semilogx(ps, qmlsi, lw=2.2, color="#1f4e79", label=r"Exact Quotient MLSI $\alpha_{\mathcal{F}}(p)/\gamma$")
    ax1.axhline(0.5, lw=1.7, ls="--", color="#2e7d32", label=r"Universal proved floor $1/2$ (Thm. 2.4(c))")
    ax1.semilogx(ps, matched_lsi, lw=2.0, ls="-.", color="#b83227",
                 label=r"Matched LSI $2\alpha_{\mathrm{DSC}}/\gamma = \frac{2(1-2p)}{\ln((1-p)/p)} \to 0$")
    ax1.axvline(0.024737, color="#666666", ls=":", lw=1.1)
    ax1.text(0.028, 0.12, r"$p_* \approx 0.0247$", fontsize=8.0, color="#444444")
    ax1.set_xlabel(r"Minimal within-block probability $p$ (log scale)")
    ax1.set_ylabel(r"Normalized entropic rate constant ($/\gamma$)")
    ax1.set_title(r"(a) Universal Quotient MLSI vs. matched LSI")
    ax1.set_xlim(1e-4, 0.5)
    ax1.set_ylim(0.0, 1.08)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=8.0)
    ax1.grid(alpha=0.22, which="both")

    # Panel (b): Pythagoras modulo F relative-entropy dynamics (2-block model from Suite 2)
    pi = np.array([1/10, 4/10, 1/4, 1/4])
    rho0 = np.array([1/4, 1/2, 1/6, 1/12])
    e_rho = np.array([3/20, 12/20, 1/8, 1/8])
    g = np.array([2.0, 2.0, 3.0, 3.0])

    ts = np.linspace(0.0, 3.0, 250)
    d_tot = []
    d_quot = []
    d_floor = float(np.sum(e_rho * np.log(e_rho / pi)))  # (1/4)*ln(27/16)

    for tau in ts:
        rt = e_rho + np.exp(-g * tau) * (rho0 - e_rho)
        d_tot.append(float(np.sum(rt * np.log(rt / pi))))
        d_quot.append(float(np.sum(rt * np.log(rt / e_rho))))

    d_tot = np.array(d_tot)
    d_quot = np.array(d_quot)
    d_quot0 = d_quot[0]

    ax2.plot(ts, d_tot, lw=2.2, color="#b83227", label=r"Global $D(\rho_t \| \rho_\infty)$ (stalls at floor)")
    ax2.axhline(d_floor, lw=1.6, ls=":", color="#8a1c14",
                label=r"$\omega=0$ floor $D(E_{\mathcal{F}}^*\rho_0 \| \rho_\infty) = \frac{1}{4}\ln\frac{27}{16}$")
    ax2.plot(ts, d_quot, lw=2.2, color="#1f4e79", label=r"Quotient $D(\rho_t \| E_{\mathcal{F}}^*\rho_0) \to 0$")
    ax2.plot(ts, d_quot0 * np.exp(-2.0 * ts), lw=1.6, ls="--", color="#2e7d32",
             label=r"qMLSI bound $e^{-\gamma_{\min} t} D(\rho_0 \| E_{\mathcal{F}}^*\rho_0)$")

    ax2.set_xlabel(r"Evolution time $t$")
    ax2.set_ylabel(r"Relative entropy (nats)")
    ax2.set_title(r"(b) Relative-entropy Pythagoras modulo $\mathcal{F}$")
    ax2.set_xlim(0.0, 3.0)
    ax2.set_ylim(-0.005, max(d_tot) * 1.12)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.9)
    ax2.grid(alpha=0.22)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig4_quotient_mlsi_separation.pdf")
    plt.close(fig)


def main() -> None:
    make_fig1()
    make_fig2()
    make_fig3()
    make_fig4()
    print(f"Generated 4 vector PDF figures in {FIG_DIR}")


if __name__ == "__main__":
    main()
