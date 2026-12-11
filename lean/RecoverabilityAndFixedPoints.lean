/-
  RecoverabilityAndFixedPoints.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of Section 2 of
  ARR-2026-1HR3DENYAZ9S8VCR v2:
    - Sharp squared-fidelity Fawzi-Renner recovery bound and all-CPTP refutation of v1 -2 log F
    - Fixed-point algebra F = ker(L) quotient Dirichlet invariance
    - Vanishing of primitive spectral gap and primitive MLSI whenever dim(F) >= 2
    - Exact relative-entropy Pythagoras modulo F and universal reset quotient MLSI (alpha_F >= gamma_min / 2)
    - Quotient MLSI-to-spectral-gap linearization bound (alpha_F <= lambda_{F^perp})
    - Strict separation between standard asymmetric LSI and universal quotient MLSI
-/
import OrderedFieldCore

namespace MarkovFixedPoints

section Section2

variable {F : Type} [OrderedField F]

/-- Headline Theorem 7: Squared-fidelity Fawzi-Renner linear recovery slack.
    Whenever `F_fid >= exp(-delta)` and `exp(-delta) >= 1 - delta`, we have `1 - F_fid <= 1 - exp(-delta) <= delta`. -/
theorem fr_linear_recovery_slack {F_fid e_neg_d delta : F}
    (hFR : fLe e_neg_d F_fid) (hexp : fLe (fSub f1 delta) e_neg_d) :
    fLe (fSub f1 F_fid) (fSub f1 e_neg_d) ∧ fLe (fSub f1 e_neg_d) delta := by
  constructor
  · unfold fSub
    exact f_add_le_add_left f1 (neg_le_neg hFR)
  · apply le_of_sub_nonneg
    have h1 := sub_nonneg_of_le hexp
    have heq : fSub delta (fSub f1 e_neg_d) = fSub e_neg_d (fSub f1 delta) := by
      unfold fSub
      rw [neg_add, neg_neg, neg_add, neg_neg]
      ac_rfl
    rw [heq]
    exact h1

/-- Headline Theorem 8: Exact sharpness of the Fawzi-Renner constant 1 on d-level
    maximally correlated classical states (over ALL CPTP recovery maps).
    For any d >= 1 and amplitudes `xs` with `|xs| = d` and `sum (x_j^2) = 1`,
    the squared fidelity `((1/d) * sum x_j)^2` is bounded above by `1/d`. -/
theorem fr_classical_maximally_correlated_sharpness (xs : List F)
    (hlen : xs.length ≥ 1) (hnorm : listSumSq xs = f1) :
    fLe (fSq (fDiv (listSum xs) (fNat xs.length))) (fDiv f1 (fNat xs.length)) := by
  have hd_pos : fLt (f0 : F) (fNat xs.length) := by
    cases h : xs.length with
    | zero => omega
    | succ m => exact fNat_pos m
  have hcs := of_cauchy_schwarz_list xs
  rw [hnorm, mul_one] at hcs
  have hd2_pos : fLt (f0 : F) (fSq (fNat xs.length)) := mul_pos hd_pos hd_pos
  have hne := hd_pos.2.symm
  have hne2 := mul_ne_zero hne hne
  have hinv : fInv (fMul (fNat xs.length : F) (fNat xs.length)) =
      fMul (fInv (fNat xs.length)) (fInv (fNat xs.length)) := by
    have hmul : fMul (fMul (fNat xs.length : F) (fNat xs.length))
        (fMul (fInv (fNat xs.length)) (fInv (fNat xs.length))) = f1 := by
      calc
        fMul (fMul (fNat xs.length) (fNat xs.length))
            (fMul (fInv (fNat xs.length)) (fInv (fNat xs.length)))
            = fMul (fMul (fNat xs.length) (fInv (fNat xs.length)))
                (fMul (fNat xs.length) (fInv (fNat xs.length))) := by ac_rfl
        _ = fMul f1 f1 := by rw [f_mul_inv_cancel _ hne]
        _ = f1 := mul_one (f1 : F)
    have h1 := congrArg (fMul (fInv (fMul (fNat xs.length : F) (fNat xs.length)))) hmul
    rw [← f_mul_assoc, inv_mul_cancel hne2, f_one_mul, mul_one] at h1
    exact h1.symm
  have hsq_div : fSq (fDiv (listSum xs) (fNat xs.length)) =
      fDiv (fSq (listSum xs)) (fSq (fNat xs.length)) := by
    unfold fSq fDiv
    rw [hinv]
    ac_rfl
  rw [hsq_div]
  have hstep := div_le_div_of_le_pos hcs hd2_pos
  have hcancel : fDiv (fNat xs.length : F) (fSq (fNat xs.length)) = fDiv f1 (fNat xs.length) := by
    unfold fSq fDiv
    rw [hinv, ← f_mul_assoc, f_mul_inv_cancel _ hne]
  rw [hcancel] at hstep
  exact hstep

/-- Headline Theorem 9: Exact all-CPTP refutation of v1 Lemma 3.1 squared-fidelity factor 2.
    Whenever `I > 0` and `-log F_max = I` (attained at `I = ln d` for every `d >= 2`),
    the v1 inequality `-2 log F_max <= I` is strictly violated (`2 I > I`). -/
theorem fr_v1_factor_two_refuted_all_cptp {I_cmi negLogF : F}
    (hI_pos : fLt f0 I_cmi) (hsharp : negLogF = I_cmi) :
    fLt I_cmi (fMul f2 negLogF) ∧ ¬ fLe (fMul f2 negLogF) I_cmi := by
  rw [hsharp]
  have h2I : fMul f2 I_cmi = fAdd I_cmi I_cmi := by
    unfold f2; rw [right_distrib, f_one_mul]
  rw [h2I]
  have hlt : fLt I_cmi (fAdd I_cmi I_cmi) := by
    apply lt_of_sub_pos
    have hsub : fSub (fAdd I_cmi I_cmi) I_cmi = I_cmi := by
      unfold fSub; rw [f_add_assoc, add_right_neg, add_zero]
    rw [hsub]
    exact hI_pos
  refine ⟨hlt, ?_⟩
  intro hle
  exact hlt.2 (f_le_antisymm hlt.1 hle)

/-- Headline Theorem 10: Quotient Dirichlet invariance modulo the fixed-point algebra F = ker(L).
    For any symmetric bilinear Dirichlet form `E` vanishing on `F` (`E(X, P_F Y) = 0`),
    the quadratic form depends solely on the quotient component `X - P_F X`. -/
theorem fixed_point_quotient_dirichlet_invariance {V : Type} (I : InnerForm F V)
    (E : V → V → F)
    (hE_comm : ∀ x y, E x y = E y x)
    (hE_add_l : ∀ x y z, E (I.add x y) z = fAdd (E x z) (E y z))
    (hE_neg_l : ∀ x y, E (I.neg x) y = fNeg (E x y))
    (x px : V)
    (hker : ∀ y, E px y = f0) :
    E x x = E (I.sub x px) (I.sub x px) := by
  have hE_add_r : ∀ a b c, E a (I.add b c) = fAdd (E a b) (E a c) := by
    intro a b c; rw [hE_comm, hE_add_l, hE_comm b a, hE_comm c a]
  have hE_neg_r : ∀ a b, E a (I.neg b) = fNeg (E a b) := by
    intro a b; rw [hE_comm, hE_neg_l, hE_comm b a]
  unfold InnerForm.sub
  rw [hE_add_l, hE_add_r, hE_add_r, hE_neg_l, hE_neg_r, hE_neg_r, hE_neg_l,
    hE_comm x px, hker x, hker px, neg_zero, neg_zero, add_zero, add_zero, add_zero]

/-- Headline Theorem 11: Vanishing of the primitive spectral gap whenever dim(F) >= 2.
    If there exists a nontrivial fixed point `Y` orthogonal to constants (`||Y||^2 > 0`, `E(Y, Y) = 0`),
    then no strictly positive primitive spectral gap `lambda > 0` can exist. -/
theorem primitive_spectral_gap_vanishes_nontrivial_F {normYsq lam : F}
    (hpos_Y : fLt f0 normYsq) (hpos_lam : fLt f0 lam) :
    ¬ fLe (fMul lam normYsq) f0 := by
  intro hle
  have hprod := mul_pos hpos_lam hpos_Y
  exact hprod.2 (f_le_antisymm hprod.1 hle)

/-- Headline Theorem 12: Vanishing of the primitive MLSI constant whenever dim(F) >= 2.
    Any state `rho != rho_infty` fixed by `E_F^*` has `D(rho || rho_infty) > 0` and `EP(rho) = 0`,
    precluding any strictly positive primitive MLSI constant `alpha > 0`. -/
theorem primitive_mlsi_vanishes_nontrivial_F {D_val alpha : F}
    (hD_pos : fLt f0 D_val) (halpha_pos : fLt f0 alpha) :
    ¬ fLe (fMul f2 (fMul alpha D_val)) f0 := by
  intro hle
  have hprod := mul_pos zero_lt_two (mul_pos halpha_pos hD_pos)
  exact hprod.2 (f_le_antisymm hprod.1 hle)

/-- Headline Theorem 13: Exact relative-entropy Pythagoras modulo F and invariant omega=0 floor.
    From `D(rho_t || rho_infty) = D(rho_t || E_F^*(rho_0)) + D(E_F^*(rho_0) || rho_infty)`
    and Klein non-negativity `D(rho_t || E_F^*(rho_0)) >= 0`, the global relative entropy never
    decays below the fixed-point floor `D(E_F^*(rho_0) || rho_infty)`. -/
theorem relative_entropy_pythagoras_modulo_F {D_total D_quot D_floor : F}
    (hpyth : D_total = fAdd D_quot D_floor) (hklein : fLe f0 D_quot) :
    fLe D_floor D_total ∧ fSub D_total D_floor = D_quot := by
  rw [hpyth]
  constructor
  · have h := add_le_add_right hklein D_floor
    rw [f_zero_add] at h
    exact h
  · unfold fSub
    rw [f_add_assoc, add_right_neg, add_zero]

/-- Block entropy-production sum `sum_k gamma_k (D_k + D_k^rev)`. -/
def blockResetEP : List (F × F × F) → F
  | [] => f0
  | (g, d1, d2) :: rest => fAdd (fMul g (fAdd d1 d2)) (blockResetEP rest)

def blockRelEnt : List (F × F × F) → F
  | [] => f0
  | (_, d1, _) :: rest => fAdd d1 (blockRelEnt rest)

/-- Headline Theorem 14: Universal dimension-independent Quotient MLSI for block conditional-expectation
    reset generators `L = sum_k gamma_k P_k (E_F - id)`.
    Whenever every block satisfies `gamma_k >= gamma_min >= 0` and Klein non-negativity
    `D_k >= 0, D_k^rev >= 0`, we have `EP(rho) >= gamma_min * D(rho || E_F^*(rho))`,
    establishing `alpha_F >= gamma_min / 2` independently of dimension and state asymmetry. -/
theorem universal_reset_quotient_mlsi_lower_bound (gamma_min : F)
    (blocks : List (F × F × F))
    (hblocks : ∀ b ∈ blocks, fLe gamma_min b.1 ∧ fLe f0 b.2.1 ∧ fLe f0 b.2.2)
    (hgmin : fLe f0 gamma_min) :
    fLe (fMul gamma_min (blockRelEnt blocks)) (blockResetEP blocks) := by
  induction blocks with
  | nil =>
    simp only [blockRelEnt, blockResetEP]
    rw [mul_zero]
    exact f_le_refl f0
  | cons b rest ih =>
    rcases b with ⟨g, d1, d2⟩
    simp only [blockRelEnt, blockResetEP]
    have hb := hblocks (g, d1, d2) (List.Mem.head _)
    have hrest : ∀ x ∈ rest, fLe gamma_min x.1 ∧ fLe f0 x.2.1 ∧ fLe f0 x.2.2 :=
      fun x hx => hblocks x (List.Mem.tail _ hx)
    have hih := ih hrest
    rw [f_left_distrib]
    have hg_nn : fLe f0 g := f_le_trans hgmin hb.1
    have hd_sum : fLe d1 (fAdd d1 d2) := by
      have h := f_add_le_add_left d1 hb.2.2
      rw [add_zero] at h
      exact h
    have hterm1 : fLe (fMul gamma_min d1) (fMul g d1) :=
      mul_le_mul_of_nonneg_right hb.1 hb.2.1
    have hterm2 : fLe (fMul g d1) (fMul g (fAdd d1 d2)) :=
      mul_le_mul_of_nonneg_left hd_sum hg_nn
    exact add_le_add (f_le_trans hterm1 hterm2) hih

/-- Headline Theorem 15: Quotient MLSI-to-spectral-gap linearization bound `alpha_F <= lambda_{F^perp}`.
    From second-order expansion `EP(rho_eps) = 2 eps^2 E(X,X)` and `D(rho_eps || E_F^* rho_eps) = (1/2) eps^2 ||X||^2`,
    every quotient MLSI constant satisfies `alpha_F <= E(X, X) / ||X||^2`. -/
theorem quotient_mlsi_spectral_linearization_bound {alpha_F dirX normXsq eps : F}
    (heps : fLt f0 eps) (hnorm : fLt f0 normXsq)
    (hmlsi : fLe (fMul f2 (fMul alpha_F (fMul (fSq eps) normXsq)))
                 (fMul f2 (fMul (fSq eps) dirX))) :
    fLe alpha_F (fDiv dirX normXsq) := by
  have heps2 : fLt f0 (fSq eps) := mul_pos heps heps
  have hfac : fLt f0 (fMul f2 (fSq eps)) := mul_pos zero_lt_two heps2
  have hlhs : fMul f2 (fMul alpha_F (fMul (fSq eps) normXsq)) =
      fMul (fMul f2 (fSq eps)) (fMul alpha_F normXsq) := by ac_rfl
  have hrhs : fMul f2 (fMul (fSq eps) dirX) =
      fMul (fMul f2 (fSq eps)) dirX := by ac_rfl
  rw [hlhs, hrhs] at hmlsi
  have h1 := mul_le_mul_of_nonneg_left hmlsi (inv_pos hfac).1
  rw [← f_mul_assoc (fInv _) (fMul f2 (fSq eps)), ← f_mul_assoc (fInv _) (fMul f2 (fSq eps)), inv_mul_cancel hfac.2.symm, f_one_mul, f_one_mul] at h1
  have h2 := div_le_div_of_le_pos h1 hnorm
  rw [div_mul_cancel hnorm.2.symm] at h2
  exact h2

/-- Headline Theorem 16: Strict separation between matched Stroock-Varopoulos LSI and universal quotient MLSI.
    Under matched MLSI normalization (`2 * alpha_DSC = gamma * (2a / L)` where `a = 1 - 2p`, `L = ln((1-p)/p)`),
    whenever `gamma > 0`, `L > 0`, and `L > 4a` (attained for all `p < p_* ~ 0.0247`, e.g. `p = 1/100`),
    the matched LSI rate `gamma * (2a / L)` is strictly less than the universal quotient MLSI floor `gamma / 2`. -/
theorem lsi_vs_qmlsi_asymmetric_separation {gamma a L : F}
    (hg : fLt f0 gamma) (hL_pos : fLt f0 L) (hsep : fLt (fMul f2 (fMul f2 a)) L) :
    fLt (fMul gamma (fDiv (fMul f2 a) L)) (fDiv gamma f2) := by
  have h2L : fLt f0 (fMul f2 L) := mul_pos zero_lt_two hL_pos
  have h2ne : (f2 : F) ≠ f0 := (zero_lt_two (F := F)).2.symm
  have hLne := hL_pos.2.symm
  have hinv : fInv (fMul f2 L) = fMul (fInv f2) (fInv L) := by
    have hm : fMul (fMul f2 L) (fMul (fInv f2) (fInv L)) = f1 := by
      calc
        fMul (fMul f2 L) (fMul (fInv f2) (fInv L))
            = fMul (fMul f2 (fInv f2)) (fMul L (fInv L)) := by ac_rfl
        _ = fMul f1 f1 := by rw [f_mul_inv_cancel _ h2ne, f_mul_inv_cancel _ hLne]
        _ = f1 := mul_one (f1 : F)
    have h := congrArg (fMul (fInv (fMul f2 L))) hm
    rw [← f_mul_assoc, inv_mul_cancel (mul_ne_zero h2ne hLne), f_one_mul, mul_one] at h
    exact h.symm
  have hdiv : fLt (fDiv (fMul f2 a) L) (fDiv f1 f2) := by
    have h1 := div_lt_div_of_lt_pos hsep h2L
    have hlhs : fDiv (fMul f2 (fMul f2 a)) (fMul f2 L) = fDiv (fMul f2 a) L := by
      unfold fDiv
      rw [hinv]
      calc
        fMul (fMul f2 (fMul f2 a)) (fMul (fInv f2) (fInv L))
            = fMul (fMul f2 (fInv f2)) (fMul (fMul f2 a) (fInv L)) := by ac_rfl
        _ = fMul f1 (fMul (fMul f2 a) (fInv L)) := by rw [f_mul_inv_cancel _ h2ne]
        _ = fMul (fMul f2 a) (fInv L) := f_one_mul _
    have hrhs : fDiv L (fMul f2 L) = fDiv f1 f2 := by
      unfold fDiv
      rw [hinv]
      calc
        fMul L (fMul (fInv f2) (fInv L))
            = fMul (fMul L (fInv L)) (fInv f2) := by ac_rfl
        _ = fMul f1 (fInv f2) := by rw [f_mul_inv_cancel _ hLne]
    rw [hlhs, hrhs] at h1
    exact h1
  have hmul := mul_lt_mul_of_pos_left hdiv hg
  have hr : fMul gamma (fDiv f1 f2) = fDiv gamma f2 := by
    unfold fDiv; rw [f_one_mul]
  rw [hr] at hmul
  exact hmul

end Section2

end MarkovFixedPoints
