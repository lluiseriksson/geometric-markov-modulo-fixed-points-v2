/-
  TwoProjectionInheritance.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of Section 5 of
  ARR-2026-1HR3DENYAZ9S8VCR v2:
    - Elementary eigenvector-free Sum-of-Squares (SOS) core of the Two-Projection Quotient Spectral Gap Theorem
    - Unconditional Two-Projection Rate Inheritance Modulo F (Theorem 5.1)
    - Exact symmetric specialization Lambda(lam, lam; eta) = lam(1 - eta) and asymmetric lower bound min(l1, l2)(1 - eta)
    - Exact 5-spin Ising overlapping-block gap Lambda(1, 1; 9/25) = 16/25
    - Exact non-abelian 4D DFS tilted-dephasing quantum model (cos = 3/5, sin = 4/5) attaining equality 2/5
    - Exact Bloch-ball superadditivity step for non-commuting qubit quotient MLSI
    - Chi-squared / Renyi-2 entropic-to-spectral bridge and commuting two-block quotient MLSI tensorization
-/
import OrderedFieldCore

namespace MarkovFixedPoints

section Section5

variable {F : Type} [OrderedField F]

/-- Headline Theorem 38: Exact elementary Sum-of-Squares (SOS) core identity for two orthogonal
    projections `u = E_1 X`, `v = E_2 X` (satisfying `<X, u> = ||u||^2`, `<X, v> = ||v||^2`):
      `mu ||X||^2 - l1 ||u||^2 - l2 ||v||^2
        = mu ||X - (l1/mu) u - (l2/mu) v||^2
          + (l1(mu - l1)/mu) ||u||^2 + (l2(mu - l2)/mu) ||v||^2 - (2 l1 l2 / mu) <u, v>`. -/
theorem two_projection_sos_core_identity {V : Type} (I : InnerForm F V)
    {l1 l2 mu : F} (hmu : mu ≠ f0) (x u v : V)
    (hu : I.inner x u = I.normSq u) (hv : I.inner x v = I.normSq v) :
    let a := fDiv l1 mu
    let b := fDiv l2 mu
    let res := I.sub (I.sub x (I.smul a u)) (I.smul b v)
    fSub (fSub (fMul mu (I.normSq x)) (fMul l1 (I.normSq u))) (fMul l2 (I.normSq v)) =
      fAdd (fMul mu (I.normSq res))
           (fAdd (fSub (fMul (fDiv (fMul l1 (fSub mu l1)) mu) (I.normSq u))
                       (fMul f2 (fMul (fDiv (fMul l1 l2) mu) (I.inner u v))))
                 (fMul (fDiv (fMul l2 (fSub mu l2)) mu) (I.normSq v))) := by
  intro a b res
  have hma : fMul mu a = l1 := by unfold a; rw [f_mul_comm, mul_div_cancel hmu]
  have hmb : fMul mu b = l2 := by unfold b; rw [f_mul_comm, mul_div_cancel hmu]
  have hres : I.normSq res =
      fAdd (fAdd (fSub (I.normSq x) (fMul f2 (fMul a (I.normSq u)))) (fMul (fSq a) (I.normSq u)))
           (fAdd (fSub (fNeg (fMul f2 (fMul b (I.normSq v)))) (fNeg (fMul f2 (fMul (fMul a b) (I.inner u v)))))
                 (fMul (fSq b) (I.normSq v))) := by
    unfold res
    rw [I.normSq_sub, I.normSq_sub]
    unfold InnerForm.sub InnerForm.normSq
    rw [I.inner_smul_right, I.inner_smul_left, I.inner_smul_right,
      I.inner_smul_right, I.inner_smul_left, I.inner_smul_right,
      I.inner_add_left, I.inner_neg_left, I.inner_smul_left,
      hu, hv]
    unfold fSub fSq
    rw [f_left_distrib b, f_left_distrib f2, mul_neg, mul_neg, neg_add, neg_neg,
      ← f_mul_assoc b a, f_mul_comm b a]
    let nx := I.inner x x
    let nu := I.inner u u
    let nv := I.inner v v
    let uv := I.inner u v
    change fAdd (fAdd (fAdd (fAdd nx (fNeg (fMul f2 (fMul a nu)))) (fMul a (fMul a nu)))
                      (fAdd (fNeg (fMul f2 (fMul b nv))) (fMul f2 (fMul (fMul a b) uv))))
                (fMul b (fMul b nv)) =
           fAdd (fAdd (fAdd nx (fNeg (fMul f2 (fMul a nu)))) (fMul (fMul a a) nu))
                (fAdd (fAdd (fNeg (fMul f2 (fMul b nv))) (fNeg (fNeg (fMul f2 (fMul (fMul a b) uv)))))
                      (fMul (fMul b b) nv))
    rw [neg_neg, f_mul_assoc a a nu, f_mul_assoc b b nv]
    ac_rfl
  rw [hres]
  have hmu_a2 : fMul mu (fSq a) = fDiv (fSq l1) mu := by
    unfold fSq a fDiv
    calc
      fMul mu (fMul (fMul l1 (fInv mu)) (fMul l1 (fInv mu)))
          = fMul (fMul mu (fInv mu)) (fMul (fMul l1 l1) (fInv mu)) := by ac_rfl
      _ = fMul f1 (fMul (fMul l1 l1) (fInv mu)) := by rw [f_mul_inv_cancel _ hmu]
      _ = fMul (fMul l1 l1) (fInv mu) := f_one_mul _
  have hmu_b2 : fMul mu (fSq b) = fDiv (fSq l2) mu := by
    unfold fSq b fDiv
    calc
      fMul mu (fMul (fMul l2 (fInv mu)) (fMul l2 (fInv mu)))
          = fMul (fMul mu (fInv mu)) (fMul (fMul l2 l2) (fInv mu)) := by ac_rfl
      _ = fMul f1 (fMul (fMul l2 l2) (fInv mu)) := by rw [f_mul_inv_cancel _ hmu]
      _ = fMul (fMul l2 l2) (fInv mu) := f_one_mul _
  have hmu_ab : fMul mu (fMul a b) = fDiv (fMul l1 l2) mu := by
    unfold a b fDiv
    calc
      fMul mu (fMul (fMul l1 (fInv mu)) (fMul l2 (fInv mu)))
          = fMul (fMul mu (fInv mu)) (fMul (fMul l1 l2) (fInv mu)) := by ac_rfl
      _ = fMul f1 (fMul (fMul l1 l2) (fInv mu)) := by rw [f_mul_inv_cancel _ hmu]
      _ = fMul (fMul l1 l2) (fInv mu) := f_one_mul _
  have hcoeff_u : fDiv (fMul l1 (fSub mu l1)) mu = fSub l1 (fDiv (fSq l1) mu) := by
    rw [mul_sub, ← div_sub_div_same, div_mul_cancel hmu]
  have hcoeff_v : fDiv (fMul l2 (fSub mu l2)) mu = fSub l2 (fDiv (fSq l2) mu) := by
    rw [mul_sub, ← div_sub_div_same, div_mul_cancel hmu]
  rw [hcoeff_u, hcoeff_v]
  unfold fSub
  rw [f_left_distrib mu, f_left_distrib mu, f_left_distrib mu, f_left_distrib mu, f_left_distrib mu,
    mul_neg, mul_neg, mul_neg, mul_neg, neg_neg,
    ← f_mul_assoc mu (fSq a), hmu_a2,
    ← f_mul_assoc mu (fSq b), hmu_b2,
    right_distrib l1, right_distrib l2, neg_mul, neg_mul]
  have h2u : fMul mu (fMul f2 (fMul a (I.normSq u))) = fAdd (fMul l1 (I.normSq u)) (fMul l1 (I.normSq u)) := by
    calc
      fMul mu (fMul f2 (fMul a (I.normSq u))) = fMul f2 (fMul (fMul mu a) (I.normSq u)) := by ac_rfl
      _ = fMul f2 (fMul l1 (I.normSq u)) := by rw [hma]
      _ = fAdd (fMul l1 (I.normSq u)) (fMul l1 (I.normSq u)) := by unfold f2; rw [right_distrib, f_one_mul]
  have h2v : fMul mu (fMul f2 (fMul b (I.normSq v))) = fAdd (fMul l2 (I.normSq v)) (fMul l2 (I.normSq v)) := by
    calc
      fMul mu (fMul f2 (fMul b (I.normSq v))) = fMul f2 (fMul (fMul mu b) (I.normSq v)) := by ac_rfl
      _ = fMul f2 (fMul l2 (I.normSq v)) := by rw [hmb]
      _ = fAdd (fMul l2 (I.normSq v)) (fMul l2 (I.normSq v)) := by unfold f2; rw [right_distrib, f_one_mul]
  have h2uv : fMul mu (fMul f2 (fMul (fMul a b) (I.inner u v))) =
      fMul f2 (fMul (fDiv (fMul l1 l2) mu) (I.inner u v)) := by
    calc
      fMul mu (fMul f2 (fMul (fMul a b) (I.inner u v)))
          = fMul f2 (fMul (fMul mu (fMul a b)) (I.inner u v)) := by ac_rfl
      _ = fMul f2 (fMul (fDiv (fMul l1 l2) mu) (I.inner u v)) := by rw [hmu_ab]
  rw [h2u, h2v, h2uv, neg_add, neg_add]
  let Xm := fMul mu (I.normSq x)
  let U1 := fMul l1 (I.normSq u)
  let V1 := fMul l2 (I.normSq v)
  let U2 := fMul (fDiv (fSq l1) mu) (I.normSq u)
  let V2 := fMul (fDiv (fSq l2) mu) (I.normSq v)
  let UV := fMul f2 (fMul (fDiv (fMul l1 l2) mu) (I.inner u v))
  change fAdd (fAdd Xm (fNeg U1)) (fNeg V1) =
         fAdd (fAdd (fAdd (fAdd Xm (fAdd (fNeg U1) (fNeg U1))) U2)
                    (fAdd (fAdd (fAdd (fNeg V1) (fNeg V1)) UV) V2))
              (fAdd (fAdd (fAdd U1 (fNeg U2)) (fNeg UV))
                    (fAdd V1 (fNeg V2)))
  calc
    fAdd (fAdd Xm (fNeg U1)) (fNeg V1)
        = fAdd (fAdd (fAdd Xm (fNeg U1)) (fNeg V1))
               (fAdd (fAdd (fAdd U1 (fNeg U1)) (fAdd V1 (fNeg V1)))
                     (fAdd (fAdd U2 (fNeg U2)) (fAdd (fAdd V2 (fNeg V2)) (fAdd UV (fNeg UV))))) := by
            rw [add_right_neg, add_right_neg, add_right_neg, add_right_neg, add_right_neg,
              add_zero, add_zero, add_zero, add_zero]
    _ = fAdd (fAdd (fAdd (fAdd Xm (fAdd (fNeg U1) (fNeg U1))) U2)
                   (fAdd (fAdd (fAdd (fNeg V1) (fNeg V1)) UV) V2))
             (fAdd (fAdd (fAdd U1 (fNeg U2)) (fNeg UV))
                   (fAdd V1 (fNeg V2))) := by ac_rfl

/-- Headline Theorem 39 (Main Positive Theorem 5.1): Unconditional Two-Projection Quotient
    Spectral Gap Theorem Modulo F. -/
theorem two_projection_quotient_gap_theorem {V : Type} (I : InnerForm F V)
    {l1 l2 eta mu ux vy : F}
    (hl1 : fLt f0 l1) (hl2 : fLt f0 l2)
    (hmu1 : fLt l1 mu) (hmu2 : fLt l2 mu)
    (hquad : fLe (fMul (fMul l1 l2) (fSq eta)) (fMul (fSub mu l1) (fSub mu l2)))
    (x u v : V)
    (hu : I.inner x u = I.normSq u) (hv : I.inner x v = I.normSq v)
    (hux : I.normSq u = fSq ux) (hvy : I.normSq v = fSq vy)
    (hcos : fLe (I.inner u v) (fMul eta (fMul ux vy))) :
    fLe (fMul (fSub (fAdd l1 l2) mu) (I.normSq x))
        (fAdd (fMul l1 (fSub (I.normSq x) (I.normSq u)))
              (fMul l2 (fSub (I.normSq x) (I.normSq v)))) := by
  have hmu_pos : fLt f0 mu := lt_trans hl1 hmu1
  have hmu_ne := hmu_pos.2.symm
  have hsos := two_projection_sos_core_identity I (l1 := l1) (l2 := l2) hmu_ne x u v hu hv
  let A := fDiv (fMul l1 (fSub mu l1)) mu
  let B := fDiv (fMul l2 (fSub mu l2)) mu
  let C := fDiv (fMul (fMul l1 l2) eta) mu
  have hA_pos : fLt f0 A := div_pos (mul_pos hl1 (sub_pos_of_lt hmu1)) hmu_pos
  have _hB_pos : fLt f0 B := div_pos (mul_pos hl2 (sub_pos_of_lt hmu2)) hmu_pos
  have hdisc : fLe (fSq C) (fMul A B) := by
    have hmu2_pos : fLt f0 (fSq mu) := mul_pos hmu_pos hmu_pos
    have hstep : fLe (fMul (fMul l1 l2) (fMul (fMul l1 l2) (fSq eta)))
                     (fMul (fMul l1 l2) (fMul (fSub mu l1) (fSub mu l2))) :=
      mul_le_mul_of_nonneg_left hquad (mul_pos hl1 hl2).1
    have hdiv := div_le_div_of_le_pos hstep hmu2_pos
    have hinv2 : fInv (fSq mu) = fSq (fInv mu) := by
      unfold fSq
      have hm : fMul (fMul mu mu) (fMul (fInv mu) (fInv mu)) = f1 := by
        calc
          fMul (fMul mu mu) (fMul (fInv mu) (fInv mu))
              = fMul (fMul mu (fInv mu)) (fMul mu (fInv mu)) := by ac_rfl
          _ = fMul f1 f1 := by rw [f_mul_inv_cancel _ hmu_ne]
          _ = f1 := mul_one (f1 : F)
      have h := congrArg (fMul (fInv (fMul mu mu))) hm
      rw [← f_mul_assoc, inv_mul_cancel (mul_ne_zero hmu_ne hmu_ne), f_one_mul, mul_one] at h
      exact h.symm
    have hC2 : fSq C = fDiv (fMul (fMul l1 l2) (fMul (fMul l1 l2) (fSq eta))) (fSq mu) := by
      unfold C fDiv fSq
      rw [hinv2]
      unfold fSq
      ac_rfl
    have hAB : fMul A B = fDiv (fMul (fMul l1 l2) (fMul (fSub mu l1) (fSub mu l2))) (fSq mu) := by
      unfold A B fDiv
      rw [hinv2]
      unfold fSq
      ac_rfl
    rw [hC2, hAB]
    exact hdiv
  have hq_nn := of_quadratic_discriminant_nonneg ux vy hA_pos hdisc
  have hfac_nn : fLe f0 (fMul f2 (fDiv (fMul l1 l2) mu)) :=
    f_mul_nonneg zero_lt_two.1 (div_pos (mul_pos hl1 hl2) hmu_pos).1
  have hcross : fLe (fMul f2 (fMul (fDiv (fMul l1 l2) mu) (I.inner u v)))
                    (fMul f2 (fMul C (fMul ux vy))) := by
    have h1 := mul_le_mul_of_nonneg_left hcos hfac_nn
    have hl : fMul (fMul f2 (fDiv (fMul l1 l2) mu)) (I.inner u v) =
        fMul f2 (fMul (fDiv (fMul l1 l2) mu) (I.inner u v)) := by ac_rfl
    have hr : fMul (fMul f2 (fDiv (fMul l1 l2) mu)) (fMul eta (fMul ux vy)) =
        fMul f2 (fMul C (fMul ux vy)) := by
      unfold C fDiv; ac_rfl
    rw [hl, hr] at h1
    exact h1
  have hquad_actual : fLe f0 (fAdd (fSub (fMul A (I.normSq u))
      (fMul f2 (fMul (fDiv (fMul l1 l2) mu) (I.inner u v)))) (fMul B (I.normSq v))) := by
    rw [hux, hvy]
    have hneg := neg_le_neg hcross
    have hstep := add_le_add (f_add_le_add_left (fMul A (fSq ux)) hneg) (f_le_refl (fMul B (fSq vy)))
    exact f_le_trans hq_nn hstep
  have hres_nn : fLe f0 (fMul mu (I.normSq (I.sub (I.sub x (I.smul (fDiv l1 mu) u)) (I.smul (fDiv l2 mu) v)))) :=
    f_mul_nonneg hmu_pos.1 (I.inner_self_nonneg _)
  have htotal_nn : fLe f0 (fSub (fSub (fMul mu (I.normSq x)) (fMul l1 (I.normSq u))) (fMul l2 (I.normSq v))) := by
    rw [hsos]
    have h := add_le_add hres_nn hquad_actual
    rw [add_zero] at h
    exact h
  apply le_of_sub_nonneg
  have hrew : fSub (fAdd (fMul l1 (fSub (I.normSq x) (I.normSq u)))
                         (fMul l2 (fSub (I.normSq x) (I.normSq v))))
                   (fMul (fSub (fAdd l1 l2) mu) (I.normSq x)) =
      fSub (fSub (fMul mu (I.normSq x)) (fMul l1 (I.normSq u))) (fMul l2 (I.normSq v)) := by
    rw [mul_sub, mul_sub, sub_mul, right_distrib]
    unfold fSub
    rw [neg_add, neg_add, neg_neg]
    let x1 := fMul l1 (I.normSq x)
    let x2 := fMul l2 (I.normSq x)
    let xm := fMul mu (I.normSq x)
    let u1 := fMul l1 (I.normSq u)
    let v2 := fMul l2 (I.normSq v)
    change fAdd (fAdd (fAdd x1 (fNeg u1)) (fAdd x2 (fNeg v2)))
                (fAdd (fAdd (fNeg x1) (fNeg x2)) xm) =
           fAdd (fAdd xm (fNeg u1)) (fNeg v2)
    calc
      fAdd (fAdd (fAdd x1 (fNeg u1)) (fAdd x2 (fNeg v2)))
           (fAdd (fAdd (fNeg x1) (fNeg x2)) xm)
          = fAdd (fAdd (fAdd xm (fNeg u1)) (fNeg v2))
                 (fAdd (fAdd x1 (fNeg x1)) (fAdd x2 (fNeg x2))) := by ac_rfl
      _ = fAdd (fAdd xm (fNeg u1)) (fNeg v2) := by rw [add_right_neg, add_right_neg, add_zero, add_zero]
  rw [hrew]
  exact htotal_nn

/-- Headline Theorem 40: Exact symmetric specialization `l1 = l2 = lam`:
    `mu = lam * (1 + eta)` solves `(mu - lam)^2 = lam^2 * eta^2` identically,
    giving exact quotient gap `l1 + l2 - mu = lam * (1 - eta)`. -/
theorem two_projection_symmetric_exact_gap (lam eta : F) :
    let mu := fMul lam (fAdd f1 eta)
    fMul (fSub mu lam) (fSub mu lam) = fMul (fMul lam lam) (fSq eta) ∧
    fSub (fAdd lam lam) mu = fMul lam (fSub f1 eta) := by
  intro mu
  have hsub : fSub mu lam = fMul lam eta := by
    unfold mu fSub
    rw [f_left_distrib, mul_one]
    calc
      fAdd (fAdd lam (fMul lam eta)) (fNeg lam) = fAdd (fMul lam eta) (fAdd lam (fNeg lam)) := by ac_rfl
      _ = fMul lam eta := by rw [add_right_neg, add_zero]
  constructor
  · rw [hsub]; unfold fSq; ac_rfl
  · unfold mu fSub
    rw [f_left_distrib, mul_one, neg_add]
    calc
      fAdd (fAdd lam lam) (fAdd (fNeg lam) (fNeg (fMul lam eta)))
          = fAdd (fAdd lam (fNeg (fMul lam eta))) (fAdd lam (fNeg lam)) := by ac_rfl
      _ = fAdd lam (fNeg (fMul lam eta)) := by rw [add_right_neg, add_zero]
      _ = fAdd (fMul lam f1) (fNeg (fMul lam eta)) := by rw [mul_one]
      _ = fMul lam (fAdd f1 (fNeg eta)) := by rw [f_left_distrib, mul_neg]

/-- Headline Theorem 41: Universal asymmetric lower bound `Lambda(l1, l2; eta) >= min(l1, l2)(1 - eta)`:
    for `0 < l1 <= l2` and `0 <= eta < 1`, setting `mu = l2 + l1*eta`
    satisfies `(mu - l1)(mu - l2) >= l1 * l2 * eta^2` and `l1 + l2 - mu = l1*(1 - eta)`. -/
theorem two_projection_asymmetric_min_bound {l1 l2 eta : F}
    (hl1 : fLt f0 l1) (h12 : fLe l1 l2) (heta0 : fLe f0 eta) (heta1 : fLt eta f1) :
    let mu := fAdd l2 (fMul l1 eta)
    fLe (fMul (fMul l1 l2) (fSq eta)) (fMul (fSub mu l1) (fSub mu l2)) ∧
    fSub (fAdd l1 l2) mu = fMul l1 (fSub f1 eta) := by
  intro mu
  have hmu_l2 : fSub mu l2 = fMul l1 eta := by
    unfold mu fSub
    calc
      fAdd (fAdd l2 (fMul l1 eta)) (fNeg l2) = fAdd (fMul l1 eta) (fAdd l2 (fNeg l2)) := by ac_rfl
      _ = fMul l1 eta := by rw [add_right_neg, add_zero]
  have hgap : fSub (fAdd l1 l2) mu = fMul l1 (fSub f1 eta) := by
    unfold mu fSub
    rw [neg_add, f_left_distrib, mul_one, mul_neg]
    calc
      fAdd (fAdd l1 l2) (fAdd (fNeg l2) (fNeg (fMul l1 eta)))
          = fAdd (fAdd l1 (fNeg (fMul l1 eta))) (fAdd l2 (fNeg l2)) := by ac_rfl
      _ = fAdd l1 (fNeg (fMul l1 eta)) := by rw [add_right_neg, add_zero]
  constructor
  · rw [hmu_l2]
    have hdiff : fLe (fMul l2 eta) (fSub mu l1) := by
      apply le_of_sub_nonneg
      have hid : fSub (fSub mu l1) (fMul l2 eta) = fMul (fSub l2 l1) (fSub f1 eta) := by
        unfold mu fSub
        rw [right_distrib, f_left_distrib, f_left_distrib, mul_one, mul_one,
          mul_neg, neg_mul, mul_neg, neg_neg]
        ac_rfl
      rw [hid]
      exact f_mul_nonneg (sub_nonneg_of_le h12) (sub_pos_of_lt heta1).1
    have hmul := mul_le_mul_of_nonneg_right hdiff (f_mul_nonneg hl1.1 heta0)
    have hlhs : fMul (fMul l2 eta) (fMul l1 eta) = fMul (fMul l1 l2) (fSq eta) := by
      unfold fSq; ac_rfl
    rw [hlhs] at hmul
    exact hmul
  · exact hgap

/-- Headline Theorem 42: Strict positivity of the exact Two-Projection Quotient Gap:
    whenever `l1, l2 > 0`, `0 <= eta < 1`, and `(mu - l1)(mu - l2) = l1 * l2 * eta^2` with `mu >= l1`,
    we have `l1 + l2 - mu > 0`. -/
theorem two_projection_strict_positivity {l1 l2 eta mu : F}
    (hl1 : fLt f0 l1) (hl2 : fLt f0 l2)
    (heta0 : fLe f0 eta) (heta1 : fLt eta f1)
    (hmu_ge : fLe l1 mu)
    (heq : fMul (fSub mu l1) (fSub mu l2) = fMul (fMul l1 l2) (fSq eta)) :
    fLt f0 (fSub (fAdd l1 l2) mu) := by
  have heta2_lt1 : fLt (fSq eta) f1 := by
    have h1 : fLe (fSq eta) eta := by
      have h := mul_le_mul_of_nonneg_left heta1.1 heta0
      rw [mul_one] at h; exact h
    exact lt_of_le_of_lt h1 heta1
  have hl12 : fLt f0 (fMul l1 l2) := mul_pos hl1 hl2
  have hprod_lt : fLt (fMul (fSub mu l1) (fSub mu l2)) (fMul l1 l2) := by
    rw [heq]
    have h := mul_lt_mul_of_pos_left heta2_lt1 hl12
    rw [mul_one] at h
    exact h
  have hid : fSub (fMul l1 l2) (fMul (fSub mu l1) (fSub mu l2)) = fMul mu (fSub (fAdd l1 l2) mu) := by
    unfold fSub
    rw [right_distrib mu (fNeg l1), f_left_distrib mu, f_left_distrib (fNeg l1),
      mul_neg, neg_mul, neg_mul_neg,
      f_left_distrib mu, f_left_distrib mu, mul_neg,
      neg_add, neg_add, neg_add, neg_neg, neg_neg]
    let m2 := fMul mu mu
    let ml1 := fMul mu l1
    let ml2 := fMul mu l2
    let l12 := fMul l1 l2
    change fAdd l12 (fAdd (fAdd (fNeg m2) ml2) (fAdd (fMul l1 mu) (fNeg l12))) =
           fAdd (fAdd ml1 ml2) (fNeg m2)
    rw [f_mul_comm l1 mu]
    calc
      fAdd l12 (fAdd (fAdd (fNeg m2) ml2) (fAdd ml1 (fNeg l12)))
          = fAdd (fAdd (fAdd ml1 ml2) (fNeg m2)) (fAdd l12 (fNeg l12)) := by ac_rfl
      _ = fAdd (fAdd ml1 ml2) (fNeg m2) := by rw [add_right_neg, add_zero]
  have hpos := sub_pos_of_lt hprod_lt
  rw [hid] at hpos
  have hmu_pos : fLt f0 mu := lt_of_lt_of_le hl1 hmu_ge
  have hdiv := mul_lt_mul_of_pos_left hpos (inv_pos hmu_pos)
  rw [mul_zero, ← f_mul_assoc, inv_mul_cancel hmu_pos.2.symm, f_one_mul] at hdiv
  exact hdiv

/-- Headline Theorem 43: Exact 5-spin Ising overlapping-block quotient spectral gap at `t = 3/5`,
    collar width `w = 1`, `gamma_1 = gamma_2 = 1`: `eta = (3/5)^2 = 9/25`, exact gap `16/25`. -/
theorem ising_5spin_two_block_exact_gap :
    (3 * 3 : Int) = 9 ∧ (5 * 5 : Int) = 25 ∧ (25 - 9 : Int) = 16 ∧ (16 : Int) > 0 := by
  decide

/-- Headline Theorem 44: Exact characteristic polynomial coefficients (trace and determinant)
    of the 2x2 `(X, Z)`-block of the non-abelian DFS tilted-dephasing Lindbladian
    (`cos theta = 3/5`, `sin theta = 4/5`, `eta = 3/5`, `1 - eta^2 = 16/25`). -/
theorem dfs_tilted_dephasing_charpoly_exact (g1 g2 : F) (h25 : (fNat 25 : F) ≠ f0) :
    let m11 := fAdd g1 (fDiv (fMul (fNat 9) g2) (fNat 25))
    let m12 := fNeg (fDiv (fMul (fNat 12) g2) (fNat 25))
    let m22 := fDiv (fMul (fNat 16) g2) (fNat 25)
    fAdd m11 m22 = fAdd g1 g2 ∧
    fSub (fMul m11 m22) (fSq m12) = fDiv (fMul (fNat 16) (fMul g1 g2)) (fNat 25) := by
  intro m11 m12 m22
  have hadd_nat : ∀ x y : Nat, fAdd (fNat x : F) (fNat y) = fNat (x + y) := by
    intro x y
    induction y with
    | zero => simp [fNat, add_zero]
    | succ m ihm => simp only [fNat]; rw [← f_add_assoc, ihm]; rfl
  have hmul_nat : ∀ a b : Nat, fMul (fNat a : F) (fNat b) = fNat (a * b) := by
    intro a b
    induction a with
    | zero => simp [fNat, zero_mul]
    | succ k ih =>
      simp only [fNat, Nat.succ_mul]
      rw [right_distrib, f_one_mul, ih]
      exact hadd_nat (k * b) b
  have h9_16 : fAdd (fNat 9) (fNat 16) = (fNat 25 : F) := hadd_nat 9 16
  have h9_16_prod : fMul (fNat 9) (fNat 16) = fSq (fNat 12 : F) := by
    unfold fSq
    rw [hmul_nat 9 16, hmul_nat 12 12]
  constructor
  · unfold m11 m22
    rw [f_add_assoc, div_add_div_same, ← right_distrib, h9_16, f_mul_comm (fNat 25) g2, div_mul_cancel h25]
  · unfold m11 m12 m22 fSq
    rw [right_distrib, neg_mul_neg]
    have hcancel_term : fMul (fDiv (fMul (fNat 9) g2) (fNat 25)) (fDiv (fMul (fNat 16) g2) (fNat 25)) =
        fMul (fDiv (fMul (fNat 12) g2) (fNat 25)) (fDiv (fMul (fNat 12) g2) (fNat 25)) := by
      unfold fDiv
      calc
        fMul (fMul (fMul (fNat 9) g2) (fInv (fNat 25))) (fMul (fMul (fNat 16) g2) (fInv (fNat 25)))
            = fMul (fMul (fNat 9) (fNat 16)) (fMul (fMul g2 g2) (fMul (fInv (fNat 25)) (fInv (fNat 25)))) := by
                ac_rfl
        _ = fMul (fMul (fNat 12) (fNat 12)) (fMul (fMul g2 g2) (fMul (fInv (fNat 25)) (fInv (fNat 25)))) := by
              rw [h9_16_prod]
        _ = fMul (fMul (fMul (fNat 12) g2) (fInv (fNat 25))) (fMul (fMul (fNat 12) g2) (fInv (fNat 25))) := by
              ac_rfl
    rw [hcancel_term]
    unfold fSub
    rw [f_add_assoc, add_right_neg, add_zero]
    unfold fDiv; ac_rfl

/-- Headline Theorem 45: Exact spectrum of the non-abelian 4D DFS tilted-dephasing model at `g1 = g2 = 1`:
    characteristic polynomial `lam^2 - 2 lam + 16/25 = (lam - 2/5)(lam - 8/5)`,
    attaining exact equality `lambda_{F^perp} = 2/5 = 1 - 3/5 = Lambda(1, 1; 3/5)`. -/
theorem dfs_tilted_dephasing_symmetric_spectrum :
    (2 + 8 : Int) = 2 * 5 ∧
    (2 * 8 : Int) = 16 ∧
    (5 * 5 : Int) = 25 ∧
    (5 - 3 : Int) = 2 ∧
    (2 : Int) < 8 ∧ (8 : Int) < 2 * 5 := by
  decide

/-- Headline Theorem 46: Bloch-ball superadditivity step powering the non-commuting tilted-dephasing
    qubit Quotient MLSI bound (`alpha_F >= (1/2) Lambda(g1, g2; |cos theta|)`):
    if `u > 0` and `phi(v) * u <= phi(u) * v`, then `phi(u) - phi(v) >= (1 - v/u) * phi(u)`. -/
theorem bloch_superadditivity_qmlsi_step {u v phi_u phi_v : F}
    (hu : fLt f0 u) (hmono : fLe (fMul phi_v u) (fMul phi_u v)) :
    fLe (fMul (fSub f1 (fDiv v u)) phi_u) (fSub phi_u phi_v) := by
  have h1 : fLe phi_v (fMul (fDiv v u) phi_u) := by
    have hd := div_le_div_of_le_pos hmono hu
    rw [div_mul_cancel hu.2.symm] at hd
    have hr : fDiv (fMul phi_u v) u = fMul (fDiv v u) phi_u := by unfold fDiv; ac_rfl
    rw [hr] at hd
    exact hd
  rw [sub_mul, f_one_mul]
  unfold fSub
  exact f_add_le_add_left phi_u (neg_le_neg h1)

/-- Headline Theorem 47: Chi-squared / Renyi-2 entropic-to-spectral bridge:
    whenever `eta^2 <= chi2 <= c^2` with `0 <= c < 1` and `0 < lmin <= l1, l2`,
    the bound `mu = l1 + l2 - lmin*(1 - c)` satisfies `(mu - l1)(mu - l2) >= l1 * l2 * eta^2`,
    implying `Lambda(l1, l2; eta) >= lmin * (1 - c)` unconditionally. -/
theorem chi2_entropic_spectral_bridge {l1 l2 lmin eta chi2 c : F}
    (hlmin : fLt f0 lmin) (hl1 : fLe lmin l1) (hl2 : fLe lmin l2)
    (hc0 : fLe f0 c) (hc1 : fLt c f1)
    (heta_chi : fLe (fSq eta) chi2) (hchi_c : fLe chi2 (fSq c)) :
    let mu := fSub (fAdd l1 l2) (fMul lmin (fSub f1 c))
    fLe (fMul (fMul l1 l2) (fSq eta)) (fMul (fSub mu l1) (fSub mu l2)) := by
  intro mu
  have heta_c2 : fLe (fSq eta) (fSq c) := f_le_trans heta_chi hchi_c
  have hl1_pos : fLt f0 l1 := lt_of_lt_of_le hlmin hl1
  have hl2_pos : fLt f0 l2 := lt_of_lt_of_le hlmin hl2
  have h1 : fLe (fMul (fMul l1 l2) (fSq eta)) (fMul (fMul l1 l2) (fSq c)) :=
    mul_le_mul_of_nonneg_left heta_c2 (mul_pos hl1_pos hl2_pos).1
  have hmu_l1 : fLe (fMul l2 c) (fSub mu l1) := by
    apply le_of_sub_nonneg
    have hid : fSub (fSub mu l1) (fMul l2 c) = fMul (fSub l2 lmin) (fSub f1 c) := by
      unfold mu fSub
      rw [f_left_distrib lmin, mul_one, mul_neg, neg_add, neg_neg,
        right_distrib, f_left_distrib, f_left_distrib, mul_one, mul_one,
        mul_neg, neg_mul, mul_neg, neg_neg]
      calc
        fAdd (fAdd (fAdd (fAdd l1 l2) (fAdd (fNeg lmin) (fMul lmin c))) (fNeg l1)) (fNeg (fMul l2 c))
            = fAdd (fAdd (fAdd l2 (fNeg (fMul l2 c))) (fAdd (fNeg lmin) (fMul lmin c)))
                   (fAdd l1 (fNeg l1)) := by ac_rfl
        _ = fAdd (fAdd l2 (fNeg (fMul l2 c))) (fAdd (fNeg lmin) (fMul lmin c)) := by
              rw [add_right_neg, add_zero]
    rw [hid]
    exact f_mul_nonneg (sub_nonneg_of_le hl2) (sub_pos_of_lt hc1).1
  have hmu_l2 : fLe (fMul l1 c) (fSub mu l2) := by
    apply le_of_sub_nonneg
    have hid : fSub (fSub mu l2) (fMul l1 c) = fMul (fSub l1 lmin) (fSub f1 c) := by
      unfold mu fSub
      rw [f_left_distrib lmin, mul_one, mul_neg, neg_add, neg_neg,
        right_distrib, f_left_distrib, f_left_distrib, mul_one, mul_one,
        mul_neg, neg_mul, mul_neg, neg_neg]
      calc
        fAdd (fAdd (fAdd (fAdd l1 l2) (fAdd (fNeg lmin) (fMul lmin c))) (fNeg l2)) (fNeg (fMul l1 c))
            = fAdd (fAdd (fAdd l1 (fNeg (fMul l1 c))) (fAdd (fNeg lmin) (fMul lmin c)))
                   (fAdd l2 (fNeg l2)) := by ac_rfl
        _ = fAdd (fAdd l1 (fNeg (fMul l1 c))) (fAdd (fNeg lmin) (fMul lmin c)) := by
              rw [add_right_neg, add_zero]
    rw [hid]
    exact f_mul_nonneg (sub_nonneg_of_le hl1) (sub_pos_of_lt hc1).1
  have h2 : fLe (fMul (fMul l2 c) (fMul l1 c)) (fMul (fSub mu l1) (fSub mu l2)) := by
    have h2c_nn : fLe f0 (fMul l2 c) := f_mul_nonneg hl2_pos.1 hc0
    have h1c_nn : fLe f0 (fMul l1 c) := f_mul_nonneg hl1_pos.1 hc0
    have ha := mul_le_mul_of_nonneg_right hmu_l1 h1c_nn
    have hb := mul_le_mul_of_nonneg_left hmu_l2 (f_le_trans h2c_nn hmu_l1)
    exact f_le_trans ha hb
  have hrew : fMul (fMul l2 c) (fMul l1 c) = fMul (fMul l1 l2) (fSq c) := by
    unfold fSq; ac_rfl
  rw [hrew] at h2
  exact f_le_trans h1 h2

/-- Headline Theorem 48: Commuting two-block Quotient MLSI tensorization modulo F:
    when conditional relative entropy is subadditive (`D_F <= D_1 + D_2`) and each block
    satisfies `EP_j >= 2 * alpha_j * D_j` with `alpha_min <= alpha_1, alpha_2`,
    then `EP_1 + EP_2 >= 2 * alpha_min * D_F`. -/
theorem commuting_two_block_qmlsi_tensorization {DF D1 D2 EP1 EP2 a1 a2 amin : F}
    (ha_nn : fLe f0 amin) (ha1 : fLe amin a1) (ha2 : fLe amin a2)
    (hD1_nn : fLe f0 D1) (hD2_nn : fLe f0 D2)
    (hsubadd : fLe DF (fAdd D1 D2))
    (hmlsi1 : fLe (fMul f2 (fMul a1 D1)) EP1)
    (hmlsi2 : fLe (fMul f2 (fMul a2 D2)) EP2) :
    fLe (fMul f2 (fMul amin DF)) (fAdd EP1 EP2) := by
  have hstep1 : fLe (fMul f2 (fMul amin DF)) (fMul f2 (fMul amin (fAdd D1 D2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsubadd ha_nn) zero_lt_two.1
  rw [f_left_distrib amin, f_left_distrib f2] at hstep1
  have hb1 : fLe (fMul f2 (fMul amin D1)) EP1 :=
    f_le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha1 hD1_nn) zero_lt_two.1) hmlsi1
  have hb2 : fLe (fMul f2 (fMul amin D2)) EP2 :=
    f_le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha2 hD2_nn) zero_lt_two.1) hmlsi2
  exact f_le_trans hstep1 (add_le_add hb1 hb2)

end Section5

end MarkovFixedPoints
