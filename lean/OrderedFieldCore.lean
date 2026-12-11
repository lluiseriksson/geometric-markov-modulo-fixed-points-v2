/-
  OrderedFieldCore.lean
  Standalone zero-Mathlib Lean 4.36.0 ordered-field and abstract inner-product
  projection core for ARR-2026-1HR3DENYAZ9S8VCR v2.
-/

namespace MarkovFixedPoints

/-- Minimal axiomatic ordered field (instantiated simultaneously by R and Q). -/
class OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  le : F → F → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)

section FieldCore

variable {F : Type} [OrderedField F]

abbrev f0 : F := OrderedField.zero
abbrev f1 : F := OrderedField.one
abbrev fAdd (a b : F) : F := OrderedField.add a b
abbrev fNeg (a : F) : F := OrderedField.neg a
abbrev fSub (a b : F) : F := fAdd a (fNeg b)
abbrev fMul (a b : F) : F := OrderedField.mul a b
abbrev fInv (a : F) : F := OrderedField.inv a
abbrev fDiv (a b : F) : F := fMul a (fInv b)
abbrev fLe (a b : F) : Prop := OrderedField.le a b
abbrev fLt (a b : F) : Prop := fLe a b ∧ a ≠ b
abbrev fSq (a : F) : F := fMul a a
abbrev f2 : F := fAdd f1 f1

def fNat : Nat → F
  | 0 => f0
  | n + 1 => fAdd (fNat n) f1

def fPow (a : F) : Nat → F
  | 0 => f1
  | n + 1 => fMul a (fPow a n)

-- Wrapper axioms matching fAdd / fMul / f0 / f1 / fLe directly
theorem f_add_comm (a b : F) : fAdd a b = fAdd b a := OrderedField.add_comm a b
theorem f_add_assoc (a b c : F) : fAdd (fAdd a b) c = fAdd a (fAdd b c) := OrderedField.add_assoc a b c
theorem f_zero_add (a : F) : fAdd f0 a = a := OrderedField.zero_add a
theorem f_add_left_neg (a : F) : fAdd (fNeg a) a = f0 := OrderedField.add_left_neg a
theorem f_mul_comm (a b : F) : fMul a b = fMul b a := OrderedField.mul_comm a b
theorem f_mul_assoc (a b c : F) : fMul (fMul a b) c = fMul a (fMul b c) := OrderedField.mul_assoc a b c
theorem f_one_mul (a : F) : fMul f1 a = a := OrderedField.one_mul a
theorem f_left_distrib (a b c : F) : fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c) := OrderedField.left_distrib a b c
theorem f_zero_ne_one : (f0 : F) ≠ f1 := OrderedField.zero_ne_one
theorem f_mul_inv_cancel (a : F) (h : a ≠ f0) : fMul a (fInv a) = f1 := OrderedField.mul_inv_cancel a h
theorem f_le_refl (a : F) : fLe a a := OrderedField.le_refl a
theorem f_le_trans {a b c : F} (h1 : fLe a b) (h2 : fLe b c) : fLe a c := OrderedField.le_trans a b c h1 h2
theorem f_le_antisymm {a b : F} (h1 : fLe a b) (h2 : fLe b a) : a = b := OrderedField.le_antisymm a b h1 h2
theorem f_le_total (a b : F) : fLe a b ∨ fLe b a := OrderedField.le_total a b
theorem f_add_le_add_left {a b : F} (c : F) (h : fLe a b) : fLe (fAdd c a) (fAdd c b) := OrderedField.add_le_add_left a b c h
theorem f_mul_nonneg {a b : F} (ha : fLe f0 a) (hb : fLe f0 b) : fLe f0 (fMul a b) := OrderedField.mul_nonneg a b ha hb

instance : Std.Associative (fAdd (F := F)) := ⟨f_add_assoc⟩
instance : Std.Commutative (fAdd (F := F)) := ⟨f_add_comm⟩
instance : Std.Associative (fMul (F := F)) := ⟨f_mul_assoc⟩
instance : Std.Commutative (fMul (F := F)) := ⟨f_mul_comm⟩

theorem add_zero (a : F) : fAdd a f0 = a := by
  rw [f_add_comm, f_zero_add]

theorem add_right_neg (a : F) : fAdd a (fNeg a) = f0 := by
  rw [f_add_comm, f_add_left_neg]

theorem mul_one (a : F) : fMul a f1 = a := by
  rw [f_mul_comm, f_one_mul]

theorem right_distrib (a b c : F) : fMul (fAdd a b) c = fAdd (fMul a c) (fMul b c) := by
  rw [f_mul_comm, f_left_distrib, f_mul_comm c a, f_mul_comm c b]

theorem add_left_cancel {a b c : F} (h : fAdd c a = fAdd c b) : a = b := by
  have h1 : fAdd (fNeg c) (fAdd c a) = fAdd (fNeg c) (fAdd c b) := congrArg (fAdd (fNeg c)) h
  rw [← f_add_assoc, ← f_add_assoc, f_add_left_neg, f_zero_add, f_zero_add] at h1
  exact h1

theorem mul_zero (a : F) : fMul a f0 = f0 := by
  have h : fAdd (fMul a f0) (fMul a f0) = fAdd (fMul a f0) f0 := by
    rw [← f_left_distrib, f_zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : fMul f0 a = f0 := by
  rw [f_mul_comm, mul_zero]

theorem neg_zero : fNeg (f0 : F) = f0 := by
  have h : fAdd (f0 : F) (fNeg f0) = fAdd f0 f0 := by
    rw [add_right_neg, add_zero]
  exact add_left_cancel h

theorem neg_neg (a : F) : fNeg (fNeg a) = a := by
  have h : fAdd (fNeg a) (fNeg (fNeg a)) = fAdd (fNeg a) a := by
    rw [add_right_neg, f_add_left_neg]
  exact add_left_cancel h

theorem neg_add (a b : F) : fNeg (fAdd a b) = fAdd (fNeg a) (fNeg b) := by
  apply add_left_cancel (c := fAdd a b)
  rw [add_right_neg]
  calc
    f0 = fAdd f0 f0 := (add_zero f0).symm
    _ = fAdd (fAdd a (fNeg a)) (fAdd b (fNeg b)) := by rw [add_right_neg, add_right_neg]
    _ = fAdd a (fAdd (fNeg a) (fAdd b (fNeg b))) := f_add_assoc _ _ _
    _ = fAdd a (fAdd (fAdd (fNeg a) b) (fNeg b)) := by rw [f_add_assoc]
    _ = fAdd a (fAdd (fAdd b (fNeg a)) (fNeg b)) := by rw [f_add_comm (fNeg a) b]
    _ = fAdd a (fAdd b (fAdd (fNeg a) (fNeg b))) := by rw [f_add_assoc]
    _ = fAdd (fAdd a b) (fAdd (fNeg a) (fNeg b)) := (f_add_assoc _ _ _).symm

theorem mul_neg (a b : F) : fMul a (fNeg b) = fNeg (fMul a b) := by
  apply add_left_cancel (c := fMul a b)
  rw [← f_left_distrib, add_right_neg, mul_zero, add_right_neg]

theorem neg_mul (a b : F) : fMul (fNeg a) b = fNeg (fMul a b) := by
  rw [f_mul_comm, mul_neg, f_mul_comm]

theorem neg_mul_neg (a b : F) : fMul (fNeg a) (fNeg b) = fMul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : F) : fMul a (fSub b c) = fSub (fMul a b) (fMul a c) := by
  unfold fSub
  rw [f_left_distrib, mul_neg]

theorem sub_mul (a b c : F) : fMul (fSub a b) c = fSub (fMul a c) (fMul b c) := by
  unfold fSub
  rw [right_distrib, neg_mul]

theorem sub_self (a : F) : fSub a a = f0 := add_right_neg a

theorem sub_zero (a : F) : fSub a f0 = a := by
  unfold fSub
  rw [neg_zero, add_zero]

theorem add_le_add_right {a b : F} (h : fLe a b) (c : F) : fLe (fAdd a c) (fAdd b c) := by
  rw [f_add_comm a c, f_add_comm b c]
  exact f_add_le_add_left c h

theorem add_le_add {a b c d : F} (h1 : fLe a b) (h2 : fLe c d) : fLe (fAdd a c) (fAdd b d) :=
  f_le_trans (add_le_add_right h1 c) (f_add_le_add_left b h2)

theorem le_of_sub_nonneg {a b : F} (h : fLe f0 (fSub b a)) : fLe a b := by
  have h1 := add_le_add_right h a
  rw [f_zero_add] at h1
  have h2 : fAdd (fSub b a) a = b := by
    unfold fSub
    rw [f_add_assoc, f_add_left_neg, add_zero]
  rw [h2] at h1
  exact h1

theorem sub_nonneg_of_le {a b : F} (h : fLe a b) : fLe f0 (fSub b a) := by
  have h1 := add_le_add_right h (fNeg a)
  rw [add_right_neg] at h1
  exact h1

theorem sub_pos_of_lt {a b : F} (h : fLt a b) : fLt f0 (fSub b a) := by
  refine ⟨sub_nonneg_of_le h.1, ?_⟩
  intro heq
  apply h.2
  have h1 : fAdd (f0 : F) a = fAdd (fSub b a) a := congrArg (fun z => fAdd z a) heq
  rw [f_zero_add] at h1
  have h2 : fAdd (fSub b a) a = b := by
    unfold fSub
    rw [f_add_assoc, f_add_left_neg, add_zero]
  rw [h2] at h1
  exact h1

theorem lt_of_sub_pos {a b : F} (h : fLt f0 (fSub b a)) : fLt a b := by
  refine ⟨le_of_sub_nonneg h.1, ?_⟩
  intro heq
  apply h.2
  rw [heq, sub_self]

theorem neg_nonneg_of_nonpos {a : F} (h : fLe a f0) : fLe f0 (fNeg a) := by
  have h1 := sub_nonneg_of_le h
  unfold fSub at h1
  rw [f_zero_add] at h1
  exact h1

theorem neg_le_neg {a b : F} (h : fLe a b) : fLe (fNeg b) (fNeg a) := by
  apply le_of_sub_nonneg
  unfold fSub
  rw [neg_neg, f_add_comm]
  exact sub_nonneg_of_le h

/-- Headline Theorem 1: Every square in an ordered field is non-negative. -/
theorem of_sq_nonneg (a : F) : fLe f0 (fSq a) := by
  cases f_le_total f0 a with
  | inl h => exact f_mul_nonneg h h
  | inr h =>
    have hn : fLe f0 (fNeg a) := neg_nonneg_of_nonpos h
    have hs : fLe f0 (fMul (fNeg a) (fNeg a)) := f_mul_nonneg hn hn
    rw [neg_mul_neg] at hs
    exact hs

theorem zero_lt_one : fLt (f0 : F) f1 := by
  have h1 : fLe (f0 : F) f1 := by
    have h := of_sq_nonneg (f1 : F)
    unfold fSq at h
    rw [f_one_mul] at h
    exact h
  exact ⟨h1, f_zero_ne_one⟩

theorem zero_le_one : fLe (f0 : F) f1 := zero_lt_one.1

theorem zero_lt_two : fLt (f0 : F) f2 := by
  have h01 : fLe (f0 : F) f1 := zero_le_one
  have hle : fLe (f0 : F) f2 := by
    have h := add_le_add h01 h01
    rw [add_zero] at h
    exact h
  refine ⟨hle, ?_⟩
  intro h
  have h1 : fLe (f1 : F) f0 := by
    have ha := add_le_add_right h01 f1
    rw [f_zero_add] at ha
    unfold f2 at h; rw [← h] at ha
    exact ha
  exact f_zero_ne_one (f_le_antisymm h01 h1)

theorem lt_of_le_of_lt {a b c : F} (h1 : fLe a b) (h2 : fLt b c) : fLt a c := by
  refine ⟨f_le_trans h1 h2.1, ?_⟩
  intro heq
  rw [heq] at h1
  exact h2.2 (f_le_antisymm h2.1 h1)

theorem lt_of_lt_of_le {a b c : F} (h1 : fLt a b) (h2 : fLe b c) : fLt a c := by
  refine ⟨f_le_trans h1.1 h2, ?_⟩
  intro heq
  rw [← heq] at h2
  exact h1.2 (f_le_antisymm h1.1 h2)

theorem lt_trans {a b c : F} (h1 : fLt a b) (h2 : fLt b c) : fLt a c :=
  lt_of_lt_of_le h1 h2.1

theorem add_pos_of_pos_of_nonneg {a b : F} (ha : fLt f0 a) (hb : fLe f0 b) : fLt f0 (fAdd a b) := by
  have h1 : fLe a (fAdd a b) := by
    have h := f_add_le_add_left a hb
    rw [add_zero] at h
    exact h
  exact lt_of_lt_of_le ha h1

theorem add_pos {a b : F} (ha : fLt f0 a) (hb : fLt f0 b) : fLt f0 (fAdd a b) :=
  add_pos_of_pos_of_nonneg ha hb.1

theorem mul_ne_zero {a b : F} (ha : a ≠ f0) (hb : b ≠ f0) : fMul a b ≠ f0 := by
  intro h
  have h1 : fMul (fMul a b) (fMul (fInv b) (fInv a)) = fMul f0 (fMul (fInv b) (fInv a)) :=
    congrArg (fun z => fMul z (fMul (fInv b) (fInv a))) h
  rw [zero_mul] at h1
  have h2 : fMul (fMul a b) (fMul (fInv b) (fInv a)) = f1 := by
    calc
      fMul (fMul a b) (fMul (fInv b) (fInv a))
          = fMul a (fMul b (fMul (fInv b) (fInv a))) := f_mul_assoc _ _ _
      _ = fMul a (fMul (fMul b (fInv b)) (fInv a)) := by rw [f_mul_assoc b (fInv b) (fInv a)]
      _ = fMul a (fMul f1 (fInv a)) := by rw [f_mul_inv_cancel b hb]
      _ = fMul a (fInv a) := by rw [f_one_mul]
      _ = f1 := f_mul_inv_cancel a ha
  rw [h2] at h1
  exact f_zero_ne_one h1.symm

theorem mul_pos {a b : F} (ha : fLt f0 a) (hb : fLt f0 b) : fLt f0 (fMul a b) :=
  ⟨f_mul_nonneg ha.1 hb.1, (mul_ne_zero ha.2.symm hb.2.symm).symm⟩

theorem inv_pos {a : F} (ha : fLt f0 a) : fLt f0 (fInv a) := by
  have hne : fInv a ≠ f0 := by
    intro h
    have hc := f_mul_inv_cancel a ha.2.symm
    rw [h, mul_zero] at hc
    exact f_zero_ne_one hc
  cases f_le_total f0 (fInv a) with
  | inl hle => exact ⟨hle, hne.symm⟩
  | inr hle =>
    have hneg : fLe f0 (fNeg (fInv a)) := neg_nonneg_of_nonpos hle
    have hp : fLe f0 (fMul a (fNeg (fInv a))) := f_mul_nonneg ha.1 hneg
    rw [mul_neg, f_mul_inv_cancel a ha.2.symm] at hp
    have h1 : fLe (f1 : F) f0 := by
      have h2 := add_le_add_right hp f1
      rw [f_zero_add, f_add_left_neg] at h2
      exact h2
    exact False.elim (f_zero_ne_one (f_le_antisymm (zero_le_one : fLe (f0 : F) f1) h1))

theorem div_pos {a b : F} (ha : fLt f0 a) (hb : fLt f0 b) : fLt f0 (fDiv a b) :=
  mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : F} (ha : fLe f0 a) (hb : fLt f0 b) : fLe f0 (fDiv a b) :=
  f_mul_nonneg ha (inv_pos hb).1

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : fLe a b) (hc : fLe f0 c) :
    fLe (fMul c a) (fMul c b) := by
  apply le_of_sub_nonneg
  rw [← mul_sub]
  exact f_mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : F} (h : fLe a b) (hc : fLe f0 c) :
    fLe (fMul a c) (fMul b c) := by
  rw [f_mul_comm a c, f_mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : F} (h : fLt a b) (hc : fLt f0 c) :
    fLt (fMul c a) (fMul c b) := by
  apply lt_of_sub_pos
  rw [← mul_sub]
  exact mul_pos hc (sub_pos_of_lt h)

theorem mul_lt_mul_of_pos_right {a b c : F} (h : fLt a b) (hc : fLt f0 c) :
    fLt (fMul a c) (fMul b c) := by
  rw [f_mul_comm a c, f_mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem inv_mul_cancel {a : F} (ha : a ≠ f0) : fMul (fInv a) a = f1 := by
  rw [f_mul_comm, f_mul_inv_cancel a ha]

theorem mul_div_cancel {a b : F} (hb : b ≠ f0) : fMul (fDiv a b) b = a := by
  unfold fDiv
  rw [f_mul_assoc, inv_mul_cancel hb, mul_one]

theorem div_mul_cancel {a b : F} (hb : b ≠ f0) : fDiv (fMul a b) b = a := by
  unfold fDiv
  rw [f_mul_assoc, f_mul_inv_cancel b hb, mul_one]

theorem div_add_div_same (a b c : F) : fAdd (fDiv a c) (fDiv b c) = fDiv (fAdd a b) c := by
  unfold fDiv
  rw [← right_distrib]

theorem div_sub_div_same (a b c : F) : fSub (fDiv a c) (fDiv b c) = fDiv (fSub a b) c := by
  unfold fDiv
  rw [← sub_mul]

theorem div_le_div_of_le_pos {a b c : F} (h : fLe a b) (hc : fLt f0 c) :
    fLe (fDiv a c) (fDiv b c) :=
  mul_le_mul_of_nonneg_right h (inv_pos hc).1

theorem div_lt_div_of_lt_pos {a b c : F} (h : fLt a b) (hc : fLt f0 c) :
    fLt (fDiv a c) (fDiv b c) :=
  mul_lt_mul_of_pos_right h (inv_pos hc)

theorem fNat_nonneg : ∀ n : Nat, fLe (f0 : F) (fNat n)
  | 0 => f_le_refl f0
  | n + 1 => by
    unfold fNat
    have h := add_le_add (fNat_nonneg n) zero_le_one
    rw [add_zero] at h
    exact h

theorem fNat_pos : ∀ n : Nat, fLt (f0 : F) (fNat (n + 1))
  | n => by
    unfold fNat
    rw [f_add_comm]
    exact add_pos_of_pos_of_nonneg zero_lt_one (fNat_nonneg n)

theorem fPow_nonneg {a : F} (ha : fLe f0 a) : ∀ n : Nat, fLe f0 (fPow a n)
  | 0 => zero_le_one
  | n + 1 => f_mul_nonneg ha (fPow_nonneg ha n)

theorem fPow_pos {a : F} (ha : fLt f0 a) : ∀ n : Nat, fLt f0 (fPow a n)
  | 0 => zero_lt_one
  | n + 1 => mul_pos ha (fPow_pos ha n)

/-- Headline Theorem 2: Algebraic AM-GM inequality `2ab <= a^2 + b^2`. -/
theorem of_am_gm_sq (a b : F) : fLe (fMul f2 (fMul a b)) (fAdd (fSq a) (fSq b)) := by
  apply le_of_sub_nonneg
  have hid : fSub (fAdd (fSq a) (fSq b)) (fMul f2 (fMul a b)) = fSq (fSub a b) := by
    unfold fSq f2 fSub
    rw [right_distrib f1 f1 (fMul a b), f_one_mul, neg_add,
      right_distrib a (fNeg b) (fAdd a (fNeg b)),
      f_left_distrib a a (fNeg b), f_left_distrib (fNeg b) a (fNeg b),
      mul_neg, neg_mul, neg_mul_neg, f_mul_comm b a]
    let aa := fMul a a
    let ab := fNeg (fMul a b)
    let bb := fMul b b
    change fAdd (fAdd aa bb) (fAdd ab ab) = fAdd (fAdd aa ab) (fAdd ab bb)
    calc
      fAdd (fAdd aa bb) (fAdd ab ab) = fAdd aa (fAdd bb (fAdd ab ab)) := f_add_assoc _ _ _
      _ = fAdd aa (fAdd (fAdd ab ab) bb) := by rw [f_add_comm bb (fAdd ab ab)]
      _ = fAdd aa (fAdd ab (fAdd ab bb)) := by rw [f_add_assoc]
      _ = fAdd (fAdd aa ab) (fAdd ab bb) := (f_add_assoc _ _ _).symm
  rw [hid]
  exact of_sq_nonneg (fSub a b)

def listSum : List F → F
  | [] => f0
  | x :: xs => fAdd x (listSum xs)

def listSumSq : List F → F
  | [] => f0
  | x :: xs => fAdd (fSq x) (listSumSq xs)

private theorem cs_step (x s : F) (xs : List F)
    (ih : fLe (fSq (listSum xs)) (fMul (fNat xs.length) (listSumSq xs)))
    (hsum : s = listSum xs) :
    fLe (fSq (fAdd x s)) (fMul (fNat (xs.length + 1)) (fAdd (fSq x) (listSumSq xs))) := by
  subst hsum
  have hsum_diff : ∀ ys : List F,
      fLe (fMul f2 (fMul x (listSum ys))) (fAdd (fMul (fNat ys.length) (fSq x)) (listSumSq ys)) := by
    intro ys
    induction ys with
    | nil =>
      simp only [listSum, listSumSq, List.length_nil, fNat]
      rw [mul_zero, mul_zero, zero_mul, add_zero]
      exact f_le_refl f0
    | cons y rest ih_y =>
      simp only [listSum, listSumSq, List.length_cons, fNat]
      have h1 := of_am_gm_sq x y
      have hcomb := add_le_add h1 ih_y
      have hlhs : fAdd (fMul f2 (fMul x y)) (fMul f2 (fMul x (listSum rest))) =
          fMul f2 (fMul x (fAdd y (listSum rest))) := by
        rw [← f_left_distrib, ← f_left_distrib]
      have hrhs : fAdd (fAdd (fSq x) (fSq y)) (fAdd (fMul (fNat rest.length) (fSq x)) (listSumSq rest)) =
          fAdd (fMul (fAdd (fNat rest.length) f1) (fSq x)) (fAdd (fSq y) (listSumSq rest)) := by
        rw [right_distrib, f_one_mul, f_add_comm (fMul (fNat rest.length) (fSq x)) (fSq x)]
        calc
          fAdd (fAdd (fSq x) (fSq y)) (fAdd (fMul (fNat rest.length) (fSq x)) (listSumSq rest))
              = fAdd (fSq x) (fAdd (fSq y) (fAdd (fMul (fNat rest.length) (fSq x)) (listSumSq rest))) :=
                f_add_assoc _ _ _
          _ = fAdd (fSq x) (fAdd (fAdd (fSq y) (fMul (fNat rest.length) (fSq x))) (listSumSq rest)) := by
                rw [f_add_assoc]
          _ = fAdd (fSq x) (fAdd (fAdd (fMul (fNat rest.length) (fSq x)) (fSq y)) (listSumSq rest)) := by
                rw [f_add_comm (fSq y)]
          _ = fAdd (fSq x) (fAdd (fMul (fNat rest.length) (fSq x)) (fAdd (fSq y) (listSumSq rest))) := by
                rw [f_add_assoc]
          _ = fAdd (fAdd (fSq x) (fMul (fNat rest.length) (fSq x))) (fAdd (fSq y) (listSumSq rest)) :=
                (f_add_assoc _ _ _).symm
      rw [hlhs, hrhs] at hcomb
      exact hcomb
  have h1 := hsum_diff xs
  have hexp : fSq (fAdd x (listSum xs)) =
      fAdd (fAdd (fSq x) (fMul f2 (fMul x (listSum xs)))) (fSq (listSum xs)) := by
    unfold fSq f2
    rw [right_distrib f1 f1 (fMul x (listSum xs)), f_one_mul,
      right_distrib x (listSum xs) (fAdd x (listSum xs)),
      f_left_distrib x x (listSum xs), f_left_distrib (listSum xs) x (listSum xs),
      f_mul_comm (listSum xs) x, ← f_add_assoc, f_add_assoc (fMul x x)]
  rw [hexp]
  have hbound1 : fLe (fAdd (fAdd (fSq x) (fMul f2 (fMul x (listSum xs)))) (fSq (listSum xs)))
      (fAdd (fAdd (fSq x) (fAdd (fMul (fNat xs.length) (fSq x)) (listSumSq xs)))
            (fMul (fNat xs.length) (listSumSq xs))) :=
    add_le_add (f_add_le_add_left (fSq x) h1) ih
  have hrhs_eq : fAdd (fAdd (fSq x) (fAdd (fMul (fNat xs.length) (fSq x)) (listSumSq xs)))
        (fMul (fNat xs.length) (listSumSq xs)) =
      fMul (fNat (xs.length + 1)) (fAdd (fSq x) (listSumSq xs)) := by
    simp only [fNat]
    rw [right_distrib, f_one_mul, f_left_distrib,
      f_add_comm (fMul (fNat xs.length) (fSq x)) (fMul (fNat xs.length) (listSumSq xs))]
    calc
      fAdd (fAdd (fSq x) (fAdd (fMul (fNat xs.length) (fSq x)) (listSumSq xs)))
            (fMul (fNat xs.length) (listSumSq xs))
          = fAdd (fAdd (fAdd (fSq x) (fMul (fNat xs.length) (fSq x))) (listSumSq xs))
              (fMul (fNat xs.length) (listSumSq xs)) := by rw [← f_add_assoc (fSq x)]
      _ = fAdd (fAdd (fSq x) (fMul (fNat xs.length) (fSq x)))
            (fAdd (listSumSq xs) (fMul (fNat xs.length) (listSumSq xs))) := f_add_assoc _ _ _
      _ = fAdd (fAdd (fMul (fNat xs.length) (fSq x)) (fSq x))
            (fAdd (fMul (fNat xs.length) (listSumSq xs)) (listSumSq xs)) := by
              rw [f_add_comm (fSq x), f_add_comm (listSumSq xs)]
      _ = fAdd (fMul (fNat xs.length) (fSq x))
            (fAdd (fSq x) (fAdd (fMul (fNat xs.length) (listSumSq xs)) (listSumSq xs))) :=
              f_add_assoc _ _ _
      _ = fAdd (fMul (fNat xs.length) (fSq x))
            (fAdd (fAdd (fSq x) (fMul (fNat xs.length) (listSumSq xs))) (listSumSq xs)) := by
              rw [f_add_assoc]
      _ = fAdd (fMul (fNat xs.length) (fSq x))
            (fAdd (fAdd (fMul (fNat xs.length) (listSumSq xs)) (fSq x)) (listSumSq xs)) := by
              rw [f_add_comm (fSq x)]
      _ = fAdd (fMul (fNat xs.length) (fSq x))
            (fAdd (fMul (fNat xs.length) (listSumSq xs)) (fAdd (fSq x) (listSumSq xs))) := by
              rw [f_add_assoc]
      _ = fAdd (fAdd (fMul (fNat xs.length) (fSq x)) (fMul (fNat xs.length) (listSumSq xs)))
            (fAdd (fSq x) (listSumSq xs)) := (f_add_assoc _ _ _).symm
      _ = fAdd (fAdd (fMul (fNat xs.length) (listSumSq xs)) (fMul (fNat xs.length) (fSq x)))
            (fAdd (fSq x) (listSumSq xs)) := by
              rw [f_add_comm (fMul (fNat xs.length) (fSq x))]
  rw [hrhs_eq] at hbound1
  exact hbound1

/-- Headline Theorem 3: Finite Cauchy-Schwarz inequality `(sum xs)^2 <= |xs| * sum (x^2)`. -/
theorem of_cauchy_schwarz_list (xs : List F) :
    fLe (fSq (listSum xs)) (fMul (fNat xs.length) (listSumSq xs)) := by
  induction xs with
  | nil =>
    simp only [listSum, listSumSq, List.length_nil, fNat, fSq]
    rw [mul_zero]
    exact f_le_refl f0
  | cons x rest ih =>
    simp only [listSum, listSumSq, List.length_cons]
    exact cs_step x (listSum rest) rest ih rfl

/-- Headline Theorem 4: Positive-discriminant binary quadratic form non-negativity. -/
theorem of_quadratic_discriminant_nonneg {A B C : F} (x y : F)
    (hA : fLt f0 A) (hdisc : fLe (fSq C) (fMul A B)) :
    fLe f0 (fAdd (fSub (fMul A (fSq x)) (fMul f2 (fMul C (fMul x y)))) (fMul B (fSq y))) := by
  have hid : fMul A (fAdd (fSub (fMul A (fSq x)) (fMul f2 (fMul C (fMul x y)))) (fMul B (fSq y))) =
      fAdd (fSq (fSub (fMul A x) (fMul C y))) (fMul (fSub (fMul A B) (fSq C)) (fSq y)) := by
    unfold fSq f2 fSub
    rw [f_left_distrib A, f_left_distrib A, mul_neg,
      right_distrib (fMul A x) (fNeg (fMul C y)) (fAdd (fMul A x) (fNeg (fMul C y))),
      f_left_distrib (fMul A x) (fMul A x) (fNeg (fMul C y)),
      f_left_distrib (fNeg (fMul C y)) (fMul A x) (fNeg (fMul C y)),
      mul_neg, neg_mul, neg_mul_neg,
      right_distrib (fMul A B) (fNeg (fMul C C)) (fMul y y), neg_mul]
    have hAA : fMul A (fMul A (fMul x x)) = fMul (fMul A x) (fMul A x) := by ac_rfl
    have hAB : fMul A (fMul B (fMul y y)) = fMul (fMul A B) (fMul y y) :=
      (f_mul_assoc _ _ _).symm
    have hCC : fMul (fMul C y) (fMul C y) = fMul (fMul C C) (fMul y y) := by
      calc
        fMul (fMul C y) (fMul C y) = fMul (fMul (fMul C y) C) y := (f_mul_assoc _ _ _).symm
        _ = fMul (fMul C (fMul C y)) y := by rw [f_mul_comm (fMul C y) C]
        _ = fMul (fMul (fMul C C) y) y := by rw [← f_mul_assoc]
        _ = fMul (fMul C C) (fMul y y) := f_mul_assoc _ _ _
    have hAC : fMul A (fMul (fAdd f1 f1) (fMul C (fMul x y))) =
        fAdd (fMul (fMul A x) (fMul C y)) (fMul (fMul C y) (fMul A x)) := by
      rw [right_distrib, f_one_mul, f_left_distrib]
      have hterm : fMul A (fMul C (fMul x y)) = fMul (fMul A x) (fMul C y) := by ac_rfl
      rw [hterm, f_mul_comm (fMul C y) (fMul A x)]
    rw [hAA, hAB, hAC, hCC, neg_add]
    have hcancel : fAdd (fAdd (fAdd (fMul (fMul A x) (fMul A x)) (fNeg (fMul (fMul A x) (fMul C y))))
        (fAdd (fNeg (fMul (fMul C y) (fMul A x))) (fMul (fMul C C) (fMul y y))))
        (fAdd (fMul (fMul A B) (fMul y y)) (fNeg (fMul (fMul C C) (fMul y y)))) =
      fAdd (fAdd (fMul (fMul A x) (fMul A x))
          (fAdd (fNeg (fMul (fMul A x) (fMul C y))) (fNeg (fMul (fMul C y) (fMul A x)))))
        (fMul (fMul A B) (fMul y y)) := by
      let t1 := fMul (fMul A x) (fMul A x)
      let t2 := fNeg (fMul (fMul A x) (fMul C y))
      let t3 := fNeg (fMul (fMul C y) (fMul A x))
      let t4 := fMul (fMul C C) (fMul y y)
      let t5 := fMul (fMul A B) (fMul y y)
      change fAdd (fAdd (fAdd t1 t2) (fAdd t3 t4)) (fAdd t5 (fNeg t4)) =
             fAdd (fAdd t1 (fAdd t2 t3)) t5
      calc
        fAdd (fAdd (fAdd t1 t2) (fAdd t3 t4)) (fAdd t5 (fNeg t4))
            = fAdd (fAdd (fAdd t1 (fAdd t2 t3)) t5) (fAdd t4 (fNeg t4)) := by ac_rfl
        _ = fAdd (fAdd t1 (fAdd t2 t3)) t5 := by rw [add_right_neg, add_zero]
    exact hcancel.symm
  have hrhs_nn : fLe f0 (fAdd (fSq (fSub (fMul A x) (fMul C y)))
      (fMul (fSub (fMul A B) (fSq C)) (fSq y))) := by
    have h1 := of_sq_nonneg (fSub (fMul A x) (fMul C y))
    have h2 := f_mul_nonneg (sub_nonneg_of_le hdisc) (of_sq_nonneg y)
    have h3 := add_le_add h1 h2
    rw [add_zero] at h3
    exact h3
  rw [← hid] at hrhs_nn
  have hmul := mul_le_mul_of_nonneg_left hrhs_nn (inv_pos hA).1
  rw [mul_zero, ← f_mul_assoc, inv_mul_cancel hA.2.symm, f_one_mul] at hmul
  exact hmul

/-- Abstract real inner-product / quadratic-form space over an OrderedField F. -/
structure InnerForm (F : Type) [OrderedField F] (V : Type) where
  add : V → V → V
  neg : V → V
  smul : F → V → V
  inner : V → V → F
  inner_comm : ∀ x y, inner x y = inner y x
  inner_add_left : ∀ x y z, inner (add x y) z = fAdd (inner x z) (inner y z)
  inner_neg_left : ∀ x y, inner (neg x) y = fNeg (inner x y)
  inner_smul_left : ∀ c x y, inner (smul c x) y = fMul c (inner x y)
  inner_self_nonneg : ∀ x, fLe f0 (inner x x)

namespace InnerForm

variable {F : Type} [OrderedField F] {V : Type} (I : InnerForm F V)

abbrev sub (x y : V) : V := I.add x (I.neg y)
abbrev normSq (x : V) : F := I.inner x x

theorem inner_add_right (x y z : V) : I.inner x (I.add y z) = fAdd (I.inner x y) (I.inner x z) := by
  rw [I.inner_comm, I.inner_add_left, I.inner_comm y x, I.inner_comm z x]

theorem inner_neg_right (x y : V) : I.inner x (I.neg y) = fNeg (I.inner x y) := by
  rw [I.inner_comm, I.inner_neg_left, I.inner_comm y x]

theorem inner_smul_right (c : F) (x y : V) : I.inner x (I.smul c y) = fMul c (I.inner x y) := by
  rw [I.inner_comm, I.inner_smul_left, I.inner_comm y x]

theorem normSq_sub (x y : V) :
    I.normSq (I.sub x y) = fAdd (fSub (I.normSq x) (fMul f2 (I.inner x y))) (I.normSq y) := by
  unfold normSq sub fSub f2
  rw [I.inner_add_left, I.inner_add_right, I.inner_add_right,
    I.inner_neg_right, I.inner_neg_left, I.inner_neg_left, I.inner_neg_right,
    neg_neg, I.inner_comm y x, right_distrib, f_one_mul, neg_add,
    ← f_add_assoc, f_add_assoc (I.inner x x)]

/-- Headline Theorem 5: Abstract projection Pythagoras identity `||X||^2 = ||P X||^2 + ||X - P X||^2`. -/
theorem of_projection_pythagoras (x px : V) (hproj : I.inner x px = I.normSq px) :
    I.normSq x = fAdd (I.normSq px) (I.normSq (I.sub x px)) := by
  rw [I.normSq_sub, hproj]
  unfold fSub f2
  rw [right_distrib, f_one_mul, neg_add]
  let a := I.normSq x
  let b := I.normSq px
  change a = fAdd b (fAdd (fAdd a (fAdd (fNeg b) (fNeg b))) b)
  calc
    a = fAdd a (fAdd (fAdd b (fNeg b)) (fAdd b (fNeg b))) := by rw [add_right_neg, add_zero, add_zero]
    _ = fAdd b (fAdd (fAdd a (fAdd (fNeg b) (fNeg b))) b) := by ac_rfl

/-- Headline Theorem 6: Abstract orthogonal projection contraction `||P X||^2 <= ||X||^2`. -/
theorem of_projection_contraction (x px : V) (hproj : I.inner x px = I.normSq px) :
    fLe (I.normSq px) (I.normSq x) := by
  rw [I.of_projection_pythagoras x px hproj]
  have hnn := I.inner_self_nonneg (I.sub x px)
  have h := f_add_le_add_left (I.normSq px) hnn
  rw [add_zero] at h
  exact h

end InnerForm

end FieldCore

end MarkovFixedPoints
