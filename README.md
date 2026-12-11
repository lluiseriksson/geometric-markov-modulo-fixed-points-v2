# Geometric Markov Bounds, Quotient-Space Contraction, and Structural Obstructions to Rate Inheritance Modulo Fixed-Point Algebras (`ARR-2026-1HR3DENYAZ9S8VCR` v2)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Canonical Record:** https://airr.science/papers/ARR-2026-1HR3DENYAZ9S8VCR/  
**Licenses:** Manuscript `CC-BY-4.0`, Metadata `CC0-1.0`, Code & Data `MIT`

## Summary

Self-contained, formally verified Version 2 reconstruction of `ARR-2026-1HR3DENYAZ9S8VCR` establishing:

1. **Retraction & Resolution of Version 1 Defects:** Explicitly retires six mathematical and structural defects from the archived first release (including the broken single-collar Theorem 5.4, the false $N=9$ Ising-$Z$ semigroup bound in Corollary A.6, the out-of-scope Type III AQFT split lift, and the 1D-only misdiagnosis of bulk-collar vacuity).
2. **Sharp Recoverability & Quotient MLSI Modulo $\mathcal{F}$:** Proves sharpness of the Fawzi--Renner squared-fidelity constant $1$ ($F_{\max} = 1/d$ over all CPTP maps, refuting $-2\log F$ for all $d \ge 2$), exact relative-entropy Pythagoras modulo $\mathcal{F} = \ker(\mathcal{L})$, primitive gap/MLSI vanishing when $\dim\mathcal{F} \ge 2$, and a universal dimension-independent Quotient MLSI $\alpha_{\mathcal{F}} \ge \gamma_{\min}/2$ beating standard asymmetric LSI.
3. **Range-Decoupled Bulk--Collar Comparison & All-Dimension Collar-Shadow Vacuity:** Decouples $r_{\mathrm{blk}}$ from $r_{\mathrm{int}}$, proves the exact $N=4$ phase transition threshold $t_c = 1/2$ ($\beta_{\mathrm{crit}} J = \frac{1}{2}\ln 3$, exact rational excess $+8/85$ at $t=3/5$), and proves $\mathcal{D}_B(P_U X) = 0$ identically on every finite graph whenever $A$ is separated from $W_B$ by its collar shadow $S_B$ (witnessed by an exact rational 2D $2\times 3$ Ising ladder).
4. **Exact All-$N$ 1D Ising-$Z$ Semigroup Decay Paradox:** Proves $\lambda_\infty(t) = (1-t)^2/(1+t^2) < \lambda_1(N,t) \le R(M_N; t) < r_{\mathrm{inst}}(t) = (1-t^2)/(1+t^2)$ for every $N \ge 3$ and $t \in (0,1)$, with unbounded ratio $r_{\mathrm{inst}}/\lambda_\infty = e^{2\beta J}$.
5. **Unconditional Two-Projection Quotient Spectral Gap Modulo $\mathcal{F}$:** Proves via an elementary eigenvector-free Sum-of-Squares identity that $\lambda_{\mathcal{F}^\perp}(\mathcal{L}_1 + \mathcal{L}_2) \ge \Lambda(\lambda_1,\lambda_2;\eta) \ge \min(\lambda_1,\lambda_2)(1-\eta)$, attaining exact equality on the 5-spin Ising overlapping-block chain ($\eta = 9/25, \lambda_{\mathrm{gap}} = 16/25$) and a 4D non-abelian DFS tilted-dephasing quantum model ($\eta = 3/5, \lambda_{\mathcal{F}^\perp} = 2/5$).

## Reproduce All Verification Gates

```bash
lake build
lake env lean lean/AuditAxioms.lean
python3 src/ast_zero_float_audit.py
python3 src/exact_verify.py
pytest -v -W error tests/
```
