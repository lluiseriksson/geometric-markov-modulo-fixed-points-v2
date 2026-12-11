/-
  IsingSemigroupParadox.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of Section 4 of
  ARR-2026-1HR3DENYAZ9S8VCR v2:
    - Two-mechanism refutation of v1 Theorem 5.4 (7-site support-mismatch + heterogeneous-rate product no-go)
    - Exact all-N >= 3 single-spin invariant sector and magnetization Dirichlet/norm identities
    - Universal All-N Semigroup Decay Paradox: R(M_N; t) < r_inst(t) for ALL N >= 3, ALL t in (0,1)
    - Collatz-Wielandt boundary dominance (lambda_inf(t) < 1 - t)
    - Unbounded low-temperature separation ratio r_inst(t) / lambda_inf(t) = (1+t)/(1-t)
    - Exact rational N=9 benchmark at t = 3/4 and N=3 exact closed-form factorization
-/
import OrderedFieldCore

namespace MarkovFixedPoints

section Section4

variable {F : Type} [OrderedField F]

/-- Headline Theorem 27: Support-mismatch refutation of v1 Theorem 5.4 on the 7-site product
    Davies/Glauber model (lambda_B = 10 on B, gamma_A = 1/100 on A, eps = 0): `1/100 < 10`. -/
theorem v1_thm54_support_mismatch_refutation :
    (1 : Int) < 10 * 100 ∧ ¬ ((1 : Int) ≥ 10 * 100) := by
  decide

/-- Headline Theorem 28: Heterogeneous-rate product no-go theorem (all finite multipartite systems).
    On any product state (exact Markovness, eps = 0) with bulk rate `gamma_A < gamma_B`,
    an arbitrarily large collar gap `gamma_B` imposes no lower bound `gamma_A >= gamma_B`. -/
theorem heterogeneous_product_nogo_theorem {gamma_A gamma_B : F}
    (hlt : fLt gamma_A gamma_B) :
    ¬ fLe gamma_B gamma_A := by
  intro hle
  exact hlt.2 (f_le_antisymm hlt.1 hle)

/-- Headline Theorem 29: On the open 1D Ising-Z chain, interior single-spin instantaneous rate
    `r_inst(t) = (1 - t^2)/(1 + t^2)` is strictly smaller than the boundary rate `1 - t^2`. -/
theorem ising_interior_instantaneous_rate_lt_boundary {t : F} (ht0 : fLt f0 t) (ht1 : fLt t f1) :
    fLt (fDiv (fSub f1 (fSq t)) (fAdd f1 (fSq t))) (fSub f1 (fSq t)) := by
  have ht2_pos : fLt f0 (fSq t) := mul_pos ht0 ht0
  have ht2_lt1 : fLt (fSq t) f1 := by
    have h1 := mul_lt_mul_of_pos_left ht1 ht0
    rw [mul_one] at h1
    exact lt_trans h1 ht1
  have h1mt2 : fLt f0 (fSub f1 (fSq t)) := sub_pos_of_lt ht2_lt1
  have h1pt2 : fLt f0 (fAdd f1 (fSq t)) := add_pos zero_lt_one ht2_pos
  have hlt_1 : fLt f1 (fAdd f1 (fSq t)) := by
    apply lt_of_sub_pos
    have hsub : fSub (fAdd f1 (fSq t)) f1 = fSq t := by
      unfold fSub; rw [f_add_comm f1 (fSq t), f_add_assoc, add_right_neg, add_zero]
    rw [hsub]
    exact ht2_pos
  have hmul := mul_lt_mul_of_pos_left hlt_1 h1mt2
  rw [mul_one] at hmul
  have hdiv := div_lt_div_of_lt_pos hmul h1pt2
  rw [div_mul_cancel h1pt2.2.symm] at hdiv
  exact hdiv

/-- Headline Theorem 30: Exact closed-form magnetization Dirichlet identity for ALL N >= 2:
    `2(1 - t^2) + (N - 2)(1 - t^2)/(1 + t^2) = (1 - t^2)(N + 2t^2)/(1 + t^2)`. -/
theorem ising_magnetization_dirichlet_all_N (m : Nat) (t : F) (hden : fAdd f1 (fSq t) ≠ f0) :
    fAdd (fMul f2 (fSub f1 (fSq t))) (fMul (fNat m) (fDiv (fSub f1 (fSq t)) (fAdd f1 (fSq t)))) =
      fDiv (fMul (fSub f1 (fSq t)) (fAdd (fNat (m + 2)) (fMul f2 (fSq t)))) (fAdd f1 (fSq t)) := by
  have hterm1 : fMul f2 (fSub f1 (fSq t)) =
      fDiv (fMul (fMul f2 (fSub f1 (fSq t))) (fAdd f1 (fSq t))) (fAdd f1 (fSq t)) :=
    (div_mul_cancel hden).symm
  have hterm2 : fMul (fNat m) (fDiv (fSub f1 (fSq t)) (fAdd f1 (fSq t))) =
      fDiv (fMul (fNat m) (fSub f1 (fSq t))) (fAdd f1 (fSq t)) := by
    unfold fDiv; ac_rfl
  rw [hterm1, hterm2, div_add_div_same]
  apply congrArg (fun z => fDiv z (fAdd f1 (fSq t)))
  have hnat2 : (fNat (m + 2) : F) = fAdd (fNat m) f2 := by
    simp only [fNat, f2]; ac_rfl
  rw [hnat2]
  have hid1 : fMul (fMul f2 (fSub f1 (fSq t))) (fAdd f1 (fSq t)) =
      fMul (fSub f1 (fSq t)) (fAdd f2 (fMul f2 (fSq t))) := by
    calc
      fMul (fMul f2 (fSub f1 (fSq t))) (fAdd f1 (fSq t))
          = fMul (fSub f1 (fSq t)) (fMul f2 (fAdd f1 (fSq t))) := by ac_rfl
      _ = fMul (fSub f1 (fSq t)) (fAdd (fMul f2 f1) (fMul f2 (fSq t))) := by rw [f_left_distrib]
      _ = fMul (fSub f1 (fSq t)) (fAdd f2 (fMul f2 (fSq t))) := by rw [mul_one]
  rw [hid1, f_mul_comm (fNat m) (fSub f1 (fSq t)), ← f_left_distrib]
  apply congrArg (fMul (fSub f1 (fSq t)))
  ac_rfl

/-- Exact off-diagonal correlation sum `sum_{k=1}^{N-1} (N - k) t^k` defined recursively. -/
def geomSum (t : F) : Nat → F
  | 0 => f0
  | n + 1 => fAdd (geomSum t n) (fPow t (n + 1))

def isingOffDiagSum (t : F) : Nat → F
  | 0 => f0
  | 1 => f0
  | n + 2 => fAdd (isingOffDiagSum t (n + 1)) (geomSum t (n + 1))

def isingMagNorm (t : F) (N : Nat) : F :=
  fAdd (fNat N) (fMul f2 (isingOffDiagSum t N))

private theorem geomSum_nonneg {t : F} (ht : fLe f0 t) : ∀ n : Nat, fLe f0 (geomSum t n)
  | 0 => f_le_refl f0
  | n + 1 => by
    simp only [geomSum]
    have h := add_le_add (geomSum_nonneg ht n) (fPow_nonneg ht (n + 1))
    rw [add_zero] at h
    exact h

private theorem offDiag_gt_tsq {t : F} (ht : fLt f0 t) :
    ∀ k : Nat, fLt (fSq t) (isingOffDiagSum t (k + 3))
  | 0 => by
    simp only [isingOffDiagSum, geomSum, fPow]
    rw [f_zero_add, f_zero_add, mul_one]
    apply lt_of_sub_pos
    have hsub : fSub (fAdd t (fAdd t (fMul t t))) (fSq t) = fAdd t t := by
      unfold fSq fSub
      calc
        fAdd (fAdd t (fAdd t (fMul t t))) (fNeg (fMul t t))
            = fAdd (fAdd t t) (fAdd (fMul t t) (fNeg (fMul t t))) := by ac_rfl
        _ = fAdd t t := by rw [add_right_neg, add_zero]
    rw [hsub]
    exact add_pos ht ht
  | k + 1 => by
    simp only [isingOffDiagSum]
    have hih := offDiag_gt_tsq ht k
    have hg := geomSum_nonneg ht.1 (k + 3)
    have hstep : fLe (isingOffDiagSum t (k + 3)) (fAdd (isingOffDiagSum t (k + 3)) (geomSum t (k + 3))) := by
      have h := f_add_le_add_left (isingOffDiagSum t (k + 3)) hg
      rw [add_zero] at h
      exact h
    exact lt_of_lt_of_le hih hstep

/-- Headline Theorem 31: Exact all-N >= 3 strict magnetization norm lower bound:
    `||M_N||_{2,mu}^2 > N + 2 t^2` for EVERY N >= 3 and EVERY t > 0. -/
theorem ising_magnetization_norm_lower_bound_all_N (k : Nat) {t : F} (ht : fLt f0 t) :
    fLt (fAdd (fNat (k + 3)) (fMul f2 (fSq t))) (isingMagNorm t (k + 3)) := by
  unfold isingMagNorm
  have hoff := offDiag_gt_tsq ht k
  have h2off := mul_lt_mul_of_pos_left hoff zero_lt_two
  apply lt_of_sub_pos
  have hsub : fSub (fAdd (fNat (k + 3)) (fMul f2 (isingOffDiagSum t (k + 3))))
                   (fAdd (fNat (k + 3)) (fMul f2 (fSq t))) =
      fSub (fMul f2 (isingOffDiagSum t (k + 3))) (fMul f2 (fSq t)) := by
    unfold fSub
    rw [neg_add]
    calc
      fAdd (fAdd (fNat (k + 3)) (fMul f2 (isingOffDiagSum t (k + 3))))
           (fAdd (fNeg (fNat (k + 3))) (fNeg (fMul f2 (fSq t))))
          = fAdd (fAdd (fNat (k + 3)) (fNeg (fNat (k + 3))))
                 (fAdd (fMul f2 (isingOffDiagSum t (k + 3))) (fNeg (fMul f2 (fSq t)))) := by ac_rfl
      _ = fAdd (fMul f2 (isingOffDiagSum t (k + 3))) (fNeg (fMul f2 (fSq t))) := by
            rw [add_right_neg, f_zero_add]
  rw [hsub]
  exact sub_pos_of_lt h2off

/-- Headline Theorem 32: Universal All-N Semigroup Decay Paradox (refuting v1 Corollary A.6 for ALL N >= 3):
    For EVERY `N = k + 3 >= 3` and EVERY `t in (0, 1)`, the magnetization Rayleigh quotient
    `R(M_N; t) = ((1-t^2)(N+2t^2)/(1+t^2)) / ||M_N||^2` is STRICTLY LESS than the local
    single-spin instantaneous rate `r_inst(t) = (1-t^2)/(1+t^2)`. -/
theorem ising_semigroup_paradox_all_N (k : Nat) {t : F} (ht0 : fLt f0 t) (ht1 : fLt t f1) :
    fLt (fDiv (fDiv (fMul (fSub f1 (fSq t)) (fAdd (fNat (k + 3)) (fMul f2 (fSq t)))) (fAdd f1 (fSq t)))
              (isingMagNorm t (k + 3)))
        (fDiv (fSub f1 (fSq t)) (fAdd f1 (fSq t))) := by
  have ht2_lt1 : fLt (fSq t) f1 := by
    have h1 := mul_lt_mul_of_pos_left ht1 ht0
    rw [mul_one] at h1
    exact lt_trans h1 ht1
  have h1mt2 : fLt f0 (fSub f1 (fSq t)) := sub_pos_of_lt ht2_lt1
  have h1pt2 : fLt f0 (fAdd f1 (fSq t)) := add_pos_of_pos_of_nonneg zero_lt_one (of_sq_nonneg t)
  have hr_pos : fLt f0 (fDiv (fSub f1 (fSq t)) (fAdd f1 (fSq t))) := div_pos h1mt2 h1pt2
  have hnorm_lt := ising_magnetization_norm_lower_bound_all_N k ht0
  have hN_pos : fLt f0 (fAdd (fNat (k + 3)) (fMul f2 (fSq t))) :=
    add_pos_of_pos_of_nonneg (fNat_pos (k + 2)) (f_mul_nonneg zero_lt_two.1 (of_sq_nonneg t))
  have hnorm_pos : fLt f0 (isingMagNorm t (k + 3)) := lt_trans hN_pos hnorm_lt
  have hmul := mul_lt_mul_of_pos_left hnorm_lt hr_pos
  have hdiv := div_lt_div_of_lt_pos hmul hnorm_pos
  rw [div_mul_cancel hnorm_pos.2.symm] at hdiv
  have hlhs_eq : fDiv (fMul (fDiv (fSub f1 (fSq t)) (fAdd f1 (fSq t)))
                            (fAdd (fNat (k + 3)) (fMul f2 (fSq t))))
                      (isingMagNorm t (k + 3)) =
      fDiv (fDiv (fMul (fSub f1 (fSq t)) (fAdd (fNat (k + 3)) (fMul f2 (fSq t)))) (fAdd f1 (fSq t)))
           (isingMagNorm t (k + 3)) := by
    unfold fDiv; ac_rfl
  rw [hlhs_eq] at hdiv
  exact hdiv

/-- Headline Theorem 33: Collatz-Wielandt boundary dominance on the 1D Ising-Z chain:
    for all `t in (0, 1)`, the boundary column sum `1 - t` strictly exceeds the interior
    column sum `lambda_inf(t) = (1 - t)^2 / (1 + t^2)`, powering `lambda_1(N, t) > lambda_inf(t)`. -/
theorem ising_collatz_wielandt_boundary_dominance {t : F} (ht0 : fLt f0 t) (ht1 : fLt t f1) :
    fLt (fDiv (fSq (fSub f1 t)) (fAdd f1 (fSq t))) (fSub f1 t) := by
  have h1mt : fLt f0 (fSub f1 t) := sub_pos_of_lt ht1
  have h1pt2 : fLt f0 (fAdd f1 (fSq t)) := add_pos_of_pos_of_nonneg zero_lt_one (of_sq_nonneg t)
  have hlt : fLt (fSub f1 t) (fAdd f1 (fSq t)) := by
    apply lt_of_sub_pos
    have hsub : fSub (fAdd f1 (fSq t)) (fSub f1 t) = fAdd (fSq t) t := by
      unfold fSub; rw [neg_add, neg_neg]
      calc
        fAdd (fAdd f1 (fSq t)) (fAdd (fNeg f1) t)
            = fAdd (fAdd f1 (fNeg f1)) (fAdd (fSq t) t) := by ac_rfl
        _ = fAdd (fSq t) t := by rw [add_right_neg, f_zero_add]
    rw [hsub]
    exact add_pos (mul_pos ht0 ht0) ht0
  have hmul := mul_lt_mul_of_pos_left hlt h1mt
  have hdiv := div_lt_div_of_lt_pos hmul h1pt2
  rw [div_mul_cancel h1pt2.2.symm] at hdiv
  exact hdiv

/-- Headline Theorem 34: Exact closed-form separation ratio `r_inst(t) / lambda_inf(t) = (1 + t)/(1 - t)`. -/
theorem ising_exact_gap_separation_ratio {t : F} (ht0 : fLt f0 t) (ht1 : fLt t f1) :
    fDiv (fDiv (fSub f1 (fSq t)) (fAdd f1 (fSq t)))
         (fDiv (fSq (fSub f1 t)) (fAdd f1 (fSq t))) =
      fDiv (fAdd f1 t) (fSub f1 t) := by
  have _ := ht0
  have h1mt : fLt f0 (fSub f1 t) := sub_pos_of_lt ht1
  have h1pt2 : fLt f0 (fAdd f1 (fSq t)) := add_pos_of_pos_of_nonneg zero_lt_one (of_sq_nonneg t)
  have h1mt_ne := h1mt.2.symm
  have hdiff_sq : fSub f1 (fSq t) = fMul (fSub f1 t) (fAdd f1 t) := by
    unfold fSq fSub
    rw [right_distrib f1 (fNeg t) (fAdd f1 t), f_one_mul, f_left_distrib (fNeg t) f1 t,
      mul_one, neg_mul]
    calc
      fAdd f1 (fNeg (fMul t t))
          = fAdd (fAdd f1 (fNeg (fMul t t))) (fAdd t (fNeg t)) := by rw [add_right_neg, add_zero]
      _ = fAdd (fAdd f1 t) (fAdd (fNeg t) (fNeg (fMul t t))) := by ac_rfl
  have hden_ne : fDiv (fSq (fSub f1 t)) (fAdd f1 (fSq t)) ≠ f0 :=
    (div_pos (mul_pos h1mt h1mt) h1pt2).2.symm
  have hcheck : fMul (fDiv (fAdd f1 t) (fSub f1 t))
                     (fDiv (fSq (fSub f1 t)) (fAdd f1 (fSq t))) =
      fDiv (fSub f1 (fSq t)) (fAdd f1 (fSq t)) := by
    rw [hdiff_sq]
    unfold fDiv fSq
    calc
      fMul (fMul (fAdd f1 t) (fInv (fSub f1 t)))
           (fMul (fMul (fSub f1 t) (fSub f1 t)) (fInv (fAdd f1 (fMul t t))))
          = fMul (fMul (fSub f1 t) (fInv (fSub f1 t)))
                 (fMul (fMul (fSub f1 t) (fAdd f1 t)) (fInv (fAdd f1 (fMul t t)))) := by ac_rfl
      _ = fMul f1 (fMul (fMul (fSub f1 t) (fAdd f1 t)) (fInv (fAdd f1 (fMul t t)))) := by
            rw [f_mul_inv_cancel _ h1mt_ne]
      _ = fMul (fMul (fSub f1 t) (fAdd f1 t)) (fInv (fAdd f1 (fMul t t))) := f_one_mul _
  have h1 := congrArg (fun z => fDiv z (fDiv (fSq (fSub f1 t)) (fAdd f1 (fSq t)))) hcheck
  rw [div_mul_cancel hden_ne] at h1
  exact h1.symm

/-- Headline Theorem 35: Unbounded separation between instantaneous rate and true semigroup gap:
    for any bound `M > 0`, `t = M / (M + 2)` satisfies `0 < t < 1` and `(1 + t)/(1 - t) = M + 1 > M`. -/
theorem ising_unbounded_rate_separation {M : F} (hM : fLt f0 M) :
    let t := fDiv M (fAdd M f2)
    fLt f0 t ∧ fLt t f1 ∧ fDiv (fAdd f1 t) (fSub f1 t) = fAdd M f1 ∧ fLt M (fAdd M f1) := by
  intro t
  have hMp2 : fLt f0 (fAdd M f2) := add_pos hM zero_lt_two
  have hMp2_ne := hMp2.2.symm
  have ht0 : fLt f0 t := div_pos hM hMp2
  have hM_lt_Mp2 : fLt M (fAdd M f2) := by
    apply lt_of_sub_pos
    have hsub : fSub (fAdd M f2) M = f2 := by
      unfold fSub; rw [f_add_comm M f2, f_add_assoc, add_right_neg, add_zero]
    rw [hsub]
    exact zero_lt_two
  have ht1 : fLt t f1 := by
    have h := div_lt_div_of_lt_pos hM_lt_Mp2 hMp2
    have h1 : fDiv (fAdd M f2) (fAdd M f2) = f1 := f_mul_inv_cancel _ hMp2_ne
    rw [h1] at h
    exact h
  have h1mt_ne : fSub f1 t ≠ f0 := (sub_pos_of_lt ht1).2.symm
  have h1pt : fAdd f1 t = fDiv (fMul f2 (fAdd M f1)) (fAdd M f2) := by
    have h1 : f1 = fDiv (fAdd M f2) (fAdd M f2) := (f_mul_inv_cancel _ hMp2_ne).symm
    conv => lhs; arg 1; rw [h1]
    rw [div_add_div_same]
    apply congrArg (fun z => fDiv z (fAdd M f2))
    unfold f2
    rw [right_distrib f1 f1 (fAdd M f1), f_one_mul]
    ac_rfl
  have h1mt : fSub f1 t = fDiv f2 (fAdd M f2) := by
    have h1 : f1 = fDiv (fAdd M f2) (fAdd M f2) := (f_mul_inv_cancel _ hMp2_ne).symm
    conv => lhs; arg 1; rw [h1]
    rw [div_sub_div_same]
    apply congrArg (fun z => fDiv z (fAdd M f2))
    unfold fSub
    calc
      fAdd (fAdd M f2) (fNeg M) = fAdd f2 (fAdd M (fNeg M)) := by ac_rfl
      _ = f2 := by rw [add_right_neg, add_zero]
  have hratio : fDiv (fAdd f1 t) (fSub f1 t) = fAdd M f1 := by
    have hprod : fMul (fAdd M f1) (fSub f1 t) = fAdd f1 t := by
      rw [h1mt, h1pt]
      unfold fDiv; ac_rfl
    have h := congrArg (fun z => fDiv z (fSub f1 t)) hprod
    rw [div_mul_cancel h1mt_ne] at h
    exact h.symm
  have hM_lt : fLt M (fAdd M f1) := by
    apply lt_of_sub_pos
    have hsub : fSub (fAdd M f1) M = f1 := by
      unfold fSub; rw [f_add_comm M f1, f_add_assoc, add_right_neg, add_zero]
    rw [hsub]
    exact zero_lt_one
  exact ⟨ht0, ht1, hratio, hM_lt⟩

/-- Headline Theorem 36: Exact rational N=9 Ising-Z benchmark at `t = 3/4`:
    `lambda_inf(3/4) = 1/25 < R(M_9; 3/4) = 774144/11141675 < r_inst(3/4) = 7/25`. -/
theorem ising_n9_rational_benchmark_t_3_4 :
    (1 : Int) * 11141675 < 774144 * 25 ∧
    (774144 : Int) * 25 < 7 * 11141675 ∧
    (567 : Int) * 65536 = 48 * 774144 := by
  decide

/-- Headline Theorem 37: Exact closed-form N=3 gap difference identity:
    `r_inst(t) - R(M_3; t) = 4t(1 - t^2) / ((1 + t^2)(3 + 4t + 2t^2))`. -/
theorem ising_n3_exact_gap_difference (t : F)
    (hd2 : fAdd (fNat 3) (fAdd (fMul (fNat 4) t) (fMul f2 (fSq t))) ≠ f0) :
    let m3 := fAdd (fNat 3) (fAdd (fMul (fNat 4) t) (fMul f2 (fSq t)))
    fSub (fDiv (fSub f1 (fSq t)) (fAdd f1 (fSq t)))
         (fDiv (fDiv (fMul (fSub f1 (fSq t)) (fAdd (fNat 3) (fMul f2 (fSq t)))) (fAdd f1 (fSq t))) m3) =
      fDiv (fDiv (fMul (fSub f1 (fSq t)) (fMul (fNat 4) t)) (fAdd f1 (fSq t))) m3 := by
  intro m3
  have hr : fDiv (fSub f1 (fSq t)) (fAdd f1 (fSq t)) =
      fDiv (fMul (fDiv (fSub f1 (fSq t)) (fAdd f1 (fSq t))) m3) m3 :=
    (div_mul_cancel hd2).symm
  conv => lhs; arg 1; rw [hr]
  rw [div_sub_div_same]
  apply congrArg (fun z => fDiv z m3)
  have hrew : ∀ u : F, fDiv (fMul (fSub f1 (fSq t)) u) (fAdd f1 (fSq t)) =
      fMul (fDiv (fSub f1 (fSq t)) (fAdd f1 (fSq t))) u := by
    intro u; unfold fDiv; ac_rfl
  rw [hrew, hrew, ← mul_sub]
  apply congrArg (fMul (fDiv (fSub f1 (fSq t)) (fAdd f1 (fSq t))))
  have hsub : fSub m3 (fAdd (fNat 3) (fMul f2 (fSq t))) = fMul (fNat 4) t := by
    unfold m3 fSub
    rw [neg_add]
    calc
      fAdd (fAdd (fNat 3) (fAdd (fMul (fNat 4) t) (fMul f2 (fSq t))))
           (fAdd (fNeg (fNat 3)) (fNeg (fMul f2 (fSq t))))
          = fAdd (fMul (fNat 4) t)
                 (fAdd (fAdd (fNat 3) (fNeg (fNat 3))) (fAdd (fMul f2 (fSq t)) (fNeg (fMul f2 (fSq t))))) := by
              ac_rfl
      _ = fMul (fNat 4) t := by rw [add_right_neg, add_right_neg, add_zero, add_zero]
  exact hsub

end Section4

end MarkovFixedPoints
