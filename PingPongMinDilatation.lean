/-!
PingPongMinDilatation.lean. Core Lean 4 only (no Mathlib, no axiom, no sorry).

Part 1 of the Universal Model B Ping-Pong Minimal-Dilatation Theorem:
* Minimal linearly ordered field abstraction `OrdField`, `Rat` instance, quadratic
  ordered field extension `QuadExt F Δ` adjoining `√Δ` for non-square `Δ > 0`,
  and universal square-root extension `exists_sqrt_extension` for all `Δ > 0`.
* 2×2 matrix algebra over any `OrdField F` with parabolic generators
    `U a m = [[1, m·a], [0, 1]]`,  `L b n = [[1, 0], [-n·b, 1]]`.
* Universal Ping-Pong Lemma (`ping_pong_free_rank2`): for all `a > 0, b > 0, a·b ≥ 4`,
  every non-empty reduced word in `U_a^{±1}, L_b^{±1}` evaluates to a matrix `≠ ±I`,
  so `⟨U_a, L_b⟩` is free of rank 2.
* Exact cone-sign-expansion and δ-decay lemmas giving the universal exponential trace
  lower bound `|tr(W)| ≥ λ^k + λ^{-k}` for every alternating word `W` of block-length `k ≥ 1`.
* Universal Minimal-Trace Theorem (`universal_min_trace_ge`, `universal_min_trace_iff`,
  `universal_min_trace_LU_ge`, `universal_min_trace_LU_iff`):
  for all `a > 0, b > 0, a·b > 4` and every cyclically reduced alternating word `W`,
    `|tr(W)| ≥ a·b - 2`,
  with equality if and only if `W` is one of the shortest words `U_a·L_b`, `U_a⁻¹·L_b⁻¹`,
  `L_b·U_a`, or `L_b⁻¹·U_a⁻¹`.
* Universal Dilatation Monotonicity (`dilatation_strict_mono`): for hyperbolic roots
  `λ > 1` of `λ² - t·λ + 1 = 0` (`t > 2`), `t₁ < t₂ ↔ λ₁ < λ₂`.
-/

namespace PingPong

/-! ## Minimal linearly ordered field abstraction -/

class OrdField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  mul : F → F → F
  neg : F → F
  inv : F → F
  lt : F → F → Prop
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_neg : ∀ a : F, add a (neg a) = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a : F, ¬ lt a a
  lt_trans : ∀ a b c : F, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : F, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c : F, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : F, lt zero a → lt zero b → lt zero (mul a b)

section OrdFieldLemmas

variable {F : Type} [OrdField F]

abbrev fzero : F := OrdField.zero
abbrev fone : F := OrdField.one
abbrev fadd (a b : F) : F := OrdField.add a b
abbrev fmul (a b : F) : F := OrdField.mul a b
abbrev fneg (a : F) : F := OrdField.neg a
abbrev finv (a : F) : F := OrdField.inv a
abbrev fsub (a b : F) : F := OrdField.add a (OrdField.neg b)
abbrev fdiv (a b : F) : F := OrdField.mul a (OrdField.inv b)
abbrev flt (a b : F) : Prop := OrdField.lt a b
abbrev fle (a b : F) : Prop := OrdField.lt a b ∨ a = b

scoped infixl:65 " ⊞ " => OrdField.add
scoped notation:65 a:65 " ⊖ " b:66 => OrdField.add a (OrdField.neg b)
scoped infixl:70 " ⊗ " => OrdField.mul
scoped notation:70 a:70 " ⊘ " b:71 => OrdField.mul a (OrdField.inv b)
scoped prefix:75 "⊝" => OrdField.neg
scoped infix:50 " ≺ " => OrdField.lt
scoped notation:50 a:50 " ≼ " b:51 => OrdField.lt a b ∨ a = b

def ftwo : F := fone ⊞ fone
def ffour : F := ftwo ⊞ ftwo

theorem add_zero (a : F) : a ⊞ fzero = a := by
  rw [OrdField.add_comm, OrdField.zero_add]

theorem neg_add (a : F) : (⊝a) ⊞ a = fzero := by
  rw [OrdField.add_comm, OrdField.add_neg]

theorem mul_one (a : F) : a ⊗ fone = a := by
  rw [OrdField.mul_comm, OrdField.one_mul]

theorem right_distrib (a b c : F) : (a ⊞ b) ⊗ c = (a ⊗ c) ⊞ (b ⊗ c) := by
  rw [OrdField.mul_comm, OrdField.left_distrib, OrdField.mul_comm c a, OrdField.mul_comm c b]

theorem add_left_cancel {a b c : F} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊝a) ⊞ (a ⊞ b) = (⊝a) ⊞ (a ⊞ c) := congrArg (OrdField.add (⊝a)) h
  rw [← OrdField.add_assoc, ← OrdField.add_assoc] at h1
  have h2 : OrdField.add (OrdField.neg a) a = OrdField.zero := neg_add a
  rw [h2, OrdField.zero_add, OrdField.zero_add] at h1
  exact h1

theorem mul_zero (a : F) : a ⊗ fzero = fzero := by
  have h : (a ⊗ fzero) ⊞ (a ⊗ fzero) = (a ⊗ fzero) ⊞ fzero := by
    calc (a ⊗ fzero) ⊞ (a ⊗ fzero) = a ⊗ (fzero ⊞ fzero) := by
          rw [← OrdField.left_distrib]
      _ = a ⊗ fzero := by rw [add_zero]
      _ = (a ⊗ fzero) ⊞ fzero := (add_zero _).symm
  exact add_left_cancel h

theorem zero_mul (a : F) : fzero ⊗ a = fzero := by
  rw [OrdField.mul_comm]; exact mul_zero a

theorem neg_eq_of_add_eq_zero {a b : F} (h : a ⊞ b = fzero) : b = ⊝a := by
  apply add_left_cancel (a := a)
  rw [h]; exact (OrdField.add_neg a).symm

theorem neg_neg (a : F) : ⊝(⊝a) = a :=
  (neg_eq_of_add_eq_zero (neg_add a)).symm

theorem neg_zero : (⊝(fzero : F)) = fzero :=
  (neg_eq_of_add_eq_zero (add_zero fzero)).symm

theorem neg_add_rev (a b : F) : ⊝(a ⊞ b) = (⊝a) ⊞ (⊝b) := by
  symm; apply neg_eq_of_add_eq_zero
  calc OrdField.add (OrdField.add a b) (OrdField.add (OrdField.neg a) (OrdField.neg b))
      = OrdField.add a (OrdField.add b (OrdField.add (OrdField.neg a) (OrdField.neg b))) :=
          OrdField.add_assoc _ _ _
    _ = OrdField.add a (OrdField.add (OrdField.neg a) (OrdField.add b (OrdField.neg b))) := by
          rw [← OrdField.add_assoc b, OrdField.add_comm b (OrdField.neg a), OrdField.add_assoc]
    _ = OrdField.add (OrdField.add a (OrdField.neg a)) (OrdField.add b (OrdField.neg b)) :=
          (OrdField.add_assoc _ _ _).symm
    _ = OrdField.zero := by rw [OrdField.add_neg, OrdField.add_neg, OrdField.zero_add]

theorem mul_neg (a b : F) : a ⊗ (⊝b) = ⊝(a ⊗ b) := by
  apply neg_eq_of_add_eq_zero
  calc (a ⊗ b) ⊞ (a ⊗ (⊝b)) = a ⊗ (b ⊞ (⊝b)) := by rw [← OrdField.left_distrib]
    _ = a ⊗ fzero := by rw [OrdField.add_neg]
    _ = fzero := mul_zero a

theorem neg_mul (a b : F) : (⊝a) ⊗ b = ⊝(a ⊗ b) := by
  rw [OrdField.mul_comm, OrdField.mul_comm a b]; exact mul_neg b a

theorem neg_mul_neg (a b : F) : (⊝a) ⊗ (⊝b) = a ⊗ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : F) : a ⊖ a = fzero := OrdField.add_neg a

theorem sub_zero (a : F) : a ⊖ fzero = a := by
  rw [neg_zero, add_zero]

theorem zero_sub (a : F) : fzero ⊖ a = ⊝a := OrdField.zero_add _

theorem sub_eq_zero {a b : F} : a ⊖ b = fzero ↔ a = b := by
  constructor
  · intro h
    have h1 : (a ⊖ b) ⊞ b = fzero ⊞ b := congrArg (fun x => x ⊞ b) h
    rw [OrdField.add_assoc, neg_add, add_zero, OrdField.zero_add] at h1
    exact h1
  · intro h; rw [h, sub_self]

theorem neg_sub (a b : F) : ⊝(a ⊖ b) = b ⊖ a := by
  rw [neg_add_rev, neg_neg, OrdField.add_comm]

theorem sub_add_cancel (a b : F) : (a ⊖ b) ⊞ b = a := by
  rw [OrdField.add_assoc, neg_add, add_zero]

theorem add_sub_cancel (a b : F) : (a ⊞ b) ⊖ b = a := by
  rw [OrdField.add_assoc, OrdField.add_neg, add_zero]

theorem left_distrib_sub (a b c : F) : a ⊗ (b ⊖ c) = (a ⊗ b) ⊖ (a ⊗ c) := by
  rw [OrdField.left_distrib]; exact congrArg (OrdField.add _) (mul_neg a c)

theorem right_distrib_sub (a b c : F) : (a ⊖ b) ⊗ c = (a ⊗ c) ⊖ (b ⊗ c) := by
  rw [OrdField.mul_comm, left_distrib_sub, OrdField.mul_comm c a, OrdField.mul_comm c b]

theorem inv_mul_cancel {a : F} (ha : a ≠ fzero) : finv a ⊗ a = fone := by
  rw [OrdField.mul_comm]; exact OrdField.mul_inv_cancel a ha

theorem mul_div_cancel {a b : F} (hb : b ≠ fzero) : (a ⊘ b) ⊗ b = a := by
  rw [OrdField.mul_assoc, inv_mul_cancel hb, mul_one]

theorem div_mul_cancel {a b : F} (hb : b ≠ fzero) : (a ⊗ b) ⊘ b = a := by
  rw [OrdField.mul_assoc, OrdField.mul_inv_cancel b hb, mul_one]

/-! ### Order lemmas -/

theorem le_refl (a : F) : a ≼ a := Or.inr rfl
theorem le_of_lt {a b : F} (h : a ≺ b) : a ≼ b := Or.inl h
theorem lt_asymm {a b : F} (h : a ≺ b) : ¬ (b ≺ a) :=
  fun h' => OrdField.lt_irrefl a (OrdField.lt_trans a b a h h')
theorem ne_of_lt {a b : F} (h : a ≺ b) : a ≠ b :=
  fun heq => OrdField.lt_irrefl a (heq ▸ h)
theorem ne_of_gt {a b : F} (h : b ≺ a) : a ≠ b := (ne_of_lt h).symm

theorem lt_of_lt_of_le {a b c : F} (h1 : a ≺ b) (h2 : b ≼ c) : a ≺ c := by
  cases h2 with | inl h => exact OrdField.lt_trans a b c h1 h | inr h => exact h ▸ h1

theorem lt_of_le_of_lt {a b c : F} (h1 : a ≼ b) (h2 : b ≺ c) : a ≺ c := by
  cases h1 with | inl h => exact OrdField.lt_trans a b c h h2 | inr h => exact h ▸ h2

theorem le_trans {a b c : F} (h1 : a ≼ b) (h2 : b ≼ c) : a ≼ c := by
  cases h1 with | inl h => exact Or.inl (lt_of_lt_of_le h h2) | inr h => exact h ▸ h2

theorem le_antisymm {a b : F} (h1 : a ≼ b) (h2 : b ≼ a) : a = b := by
  cases h1 with
  | inl h =>
    cases h2 with
    | inl h' => exact False.elim (lt_asymm h h')
    | inr h' => exact h'.symm
  | inr h => exact h

theorem not_lt_of_ge {a b : F} (h : b ≼ a) : ¬ (a ≺ b) :=
  fun hlt => OrdField.lt_irrefl a (lt_of_lt_of_le hlt h)

theorem not_le_of_gt {a b : F} (h : b ≺ a) : ¬ (a ≼ b) :=
  fun hle => OrdField.lt_irrefl b (lt_of_lt_of_le h hle)

theorem lt_of_not_ge {a b : F} (h : ¬ (b ≼ a)) : a ≺ b := by
  rcases OrdField.lt_trichotomy a b with hlt | heq | hgt
  · exact hlt
  · exact False.elim (h (Or.inr heq.symm))
  · exact False.elim (h (Or.inl hgt))

theorem le_of_not_gt {a b : F} (h : ¬ (b ≺ a)) : a ≼ b := by
  rcases OrdField.lt_trichotomy a b with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · exact False.elim (h hgt)

theorem add_lt_add_right {a b : F} (h : a ≺ b) (c : F) : a ⊞ c ≺ b ⊞ c := by
  rw [OrdField.add_comm a c, OrdField.add_comm b c]
  exact OrdField.add_lt_add_left a b c h

theorem add_le_add_left {a b : F} (h : a ≼ b) (c : F) : c ⊞ a ≼ c ⊞ b := by
  cases h with
  | inl hlt => exact Or.inl (OrdField.add_lt_add_left a b c hlt)
  | inr heq => exact Or.inr (congrArg (OrdField.add c) heq)

theorem add_le_add_right {a b : F} (h : a ≼ b) (c : F) : a ⊞ c ≼ b ⊞ c := by
  cases h with
  | inl hlt => exact Or.inl (add_lt_add_right hlt c)
  | inr heq => exact Or.inr (congrArg (fun x => x ⊞ c) heq)

theorem add_le_add {a b c d : F} (h1 : a ≼ b) (h2 : c ≼ d) : a ⊞ c ≼ b ⊞ d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_of_lt_of_le {a b c d : F} (h1 : a ≺ b) (h2 : c ≼ d) : a ⊞ c ≺ b ⊞ d :=
  lt_of_lt_of_le (add_lt_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_of_le_of_lt {a b c d : F} (h1 : a ≼ b) (h2 : c ≺ d) : a ⊞ c ≺ b ⊞ d :=
  lt_of_le_of_lt (add_le_add_right h1 c) (OrdField.add_lt_add_left c d b h2)

theorem add_pos {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b) : fzero ≺ a ⊞ b := by
  have h := add_lt_add_of_lt_of_le ha (le_of_lt hb); rwa [add_zero] at h

theorem add_nonneg {a b : F} (ha : fzero ≼ a) (hb : fzero ≼ b) : fzero ≼ a ⊞ b := by
  have h := add_le_add ha hb; rwa [add_zero] at h

theorem neg_lt_neg {a b : F} (h : a ≺ b) : (⊝b) ≺ (⊝a) := by
  have h1 := OrdField.add_lt_add_left a b (⊝a) h
  have h2 := add_lt_add_right h1 (⊝b)
  have hl : ((⊝a) ⊞ a) ⊞ (⊝b) = ⊝b := by rw [neg_add, OrdField.zero_add]
  have hr : ((⊝a) ⊞ b) ⊞ (⊝b) = ⊝a := by
    rw [OrdField.add_assoc, OrdField.add_neg, add_zero]
  rw [hl, hr] at h2; exact h2

theorem neg_le_neg {a b : F} (h : a ≼ b) : (⊝b) ≼ (⊝a) := by
  cases h with
  | inl hlt => exact Or.inl (neg_lt_neg hlt)
  | inr heq => exact Or.inr (congrArg fneg heq.symm)

theorem neg_pos_of_neg {a : F} (h : a ≺ fzero) : fzero ≺ ⊝a := by
  have h1 := neg_lt_neg h; rwa [neg_zero] at h1

theorem neg_neg_of_pos {a : F} (h : fzero ≺ a) : (⊝a) ≺ fzero := by
  have h1 := neg_lt_neg h; rwa [neg_zero] at h1

theorem sub_pos {a b : F} : fzero ≺ a ⊖ b ↔ b ≺ a := by
  constructor
  · intro h; have h1 := add_lt_add_right h b; rwa [OrdField.zero_add, sub_add_cancel] at h1
  · intro h; have h1 := add_lt_add_right h (⊝b); rwa [OrdField.add_neg] at h1

theorem sub_nonneg {a b : F} : fzero ≼ a ⊖ b ↔ b ≼ a := by
  constructor
  · intro h
    cases h with
    | inl hlt => exact Or.inl (sub_pos.mp hlt)
    | inr heq => exact Or.inr (sub_eq_zero.mp heq.symm).symm
  · intro h
    cases h with
    | inl hlt => exact Or.inl (sub_pos.mpr hlt)
    | inr heq => exact Or.inr (by rw [heq, sub_self])

theorem sub_le_sub {a b c d : F} (h1 : a ≼ b) (h2 : d ≼ c) : a ⊖ c ≼ b ⊖ d :=
  add_le_add h1 (neg_le_neg h2)

theorem sub_lt_sub_of_lt_of_le {a b c d : F} (h1 : a ≺ b) (h2 : d ≼ c) : a ⊖ c ≺ b ⊖ d :=
  add_lt_add_of_lt_of_le h1 (neg_le_neg h2)

theorem zero_lt_one : (fzero : F) ≺ fone := by
  rcases OrdField.lt_trichotomy (fzero : F) fone with h | h | h
  · exact h
  · exact False.elim (OrdField.zero_ne_one h)
  · have hpos : fzero ≺ (⊝(fone : F)) := neg_pos_of_neg h
    have hsq : fzero ≺ (⊝(fone : F)) ⊗ (⊝(fone : F)) := OrdField.mul_pos _ _ hpos hpos
    rw [neg_mul_neg, mul_one] at hsq
    exact False.elim (lt_asymm h hsq)

theorem zero_lt_two : (fzero : F) ≺ ftwo := add_pos zero_lt_one zero_lt_one
theorem one_lt_two : (fone : F) ≺ ftwo := by
  have h := add_lt_add_of_le_of_lt (le_refl (fone : F)) zero_lt_one; rwa [add_zero] at h
theorem zero_lt_four : (fzero : F) ≺ ffour := add_pos zero_lt_two zero_lt_two

theorem mul_nonneg {a b : F} (ha : fzero ≼ a) (hb : fzero ≼ b) : fzero ≼ a ⊗ b := by
  cases ha with
  | inl hap =>
    cases hb with
    | inl hbp => exact Or.inl (OrdField.mul_pos a b hap hbp)
    | inr hbz => rw [← hbz, mul_zero]; exact le_refl _
  | inr haz => rw [← haz, zero_mul]; exact le_refl _

theorem mul_lt_mul_of_pos_left {a b c : F} (h : a ≺ b) (hc : fzero ≺ c) : c ⊗ a ≺ c ⊗ b := by
  have hmul : fzero ≺ c ⊗ (b ⊖ a) := OrdField.mul_pos c (b ⊖ a) hc (sub_pos.mpr h)
  rw [left_distrib_sub] at hmul; exact sub_pos.mp hmul

theorem mul_lt_mul_of_pos_right {a b c : F} (h : a ≺ b) (hc : fzero ≺ c) : a ⊗ c ≺ b ⊗ c := by
  rw [OrdField.mul_comm a c, OrdField.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : a ≼ b) (hc : fzero ≼ c) : c ⊗ a ≼ c ⊗ b := by
  have hmul : fzero ≼ c ⊗ (b ⊖ a) := mul_nonneg hc (sub_nonneg.mpr h)
  rw [left_distrib_sub] at hmul; exact sub_nonneg.mp hmul

theorem mul_le_mul_of_nonneg_right {a b c : F} (h : a ≼ b) (hc : fzero ≼ c) : a ⊗ c ≼ b ⊗ c := by
  rw [OrdField.mul_comm a c, OrdField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem inv_pos {a : F} (ha : fzero ≺ a) : fzero ≺ finv a := by
  rcases OrdField.lt_trichotomy fzero (finv a) with h | h | h
  · exact h
  · have h1 : a ⊗ finv a = fone := OrdField.mul_inv_cancel a (ne_of_gt ha)
    rw [← h, mul_zero] at h1; exact False.elim (OrdField.zero_ne_one h1)
  · have hmul : fzero ≺ a ⊗ (⊝(finv a)) := OrdField.mul_pos _ _ ha (neg_pos_of_neg h)
    rw [mul_neg, OrdField.mul_inv_cancel a (ne_of_gt ha)] at hmul
    exact False.elim (lt_asymm zero_lt_one (by have := neg_lt_neg hmul; rwa [neg_zero, neg_neg] at this))

theorem div_pos {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b) : fzero ≺ a ⊘ b :=
  OrdField.mul_pos a (finv b) ha (inv_pos hb)

theorem inv_lt_inv_of_pos {a b : F} (ha : fzero ≺ a) (h : a ≺ b) : finv b ≺ finv a := by
  have hb : fzero ≺ b := OrdField.lt_trans fzero a b ha h
  have h2 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h (inv_pos ha)) (inv_pos hb)
  have hl : (finv a ⊗ a) ⊗ finv b = finv b := by rw [inv_mul_cancel (ne_of_gt ha), OrdField.one_mul]
  have hr : (finv a ⊗ b) ⊗ finv b = finv a := by
    rw [OrdField.mul_assoc, OrdField.mul_inv_cancel b (ne_of_gt hb), mul_one]
  rw [hl, hr] at h2; exact h2

theorem lt_of_mul_lt_mul_left {a b c : F} (h : c ⊗ a ≺ c ⊗ b) (hc : fzero ≺ c) : a ≺ b := by
  have h1 := mul_lt_mul_of_pos_left h (inv_pos hc)
  rw [← OrdField.mul_assoc, ← OrdField.mul_assoc, inv_mul_cancel (ne_of_gt hc),
      OrdField.one_mul, OrdField.one_mul] at h1
  exact h1

theorem le_of_mul_le_mul_left {a b c : F} (h : c ⊗ a ≼ c ⊗ b) (hc : fzero ≺ c) : a ≼ b := by
  cases h with
  | inl hlt => exact Or.inl (lt_of_mul_lt_mul_left hlt hc)
  | inr heq =>
    apply Or.inr
    have h1 := congrArg (OrdField.mul (finv c)) heq
    rw [← OrdField.mul_assoc, ← OrdField.mul_assoc, inv_mul_cancel (ne_of_gt hc),
        OrdField.one_mul, OrdField.one_mul] at h1
    exact h1

theorem mul_eq_zero {a b : F} (h : a ⊗ b = fzero) : a = fzero ∨ b = fzero := by
  by_cases ha : a = fzero
  · exact Or.inl ha
  · apply Or.inr
    have h1 := congrArg (OrdField.mul (finv a)) h
    rw [← OrdField.mul_assoc, inv_mul_cancel ha, OrdField.one_mul, mul_zero] at h1
    exact h1

/-! ### Absolute value -/

noncomputable def absF (a : F) : F :=
  @ite _ (a ≺ fzero) (Classical.propDecidable _) (⊝a) a

theorem absF_of_neg {a : F} (h : a ≺ fzero) : absF a = ⊝a := by unfold absF; simp [h]
theorem absF_of_nonneg {a : F} (h : fzero ≼ a) : absF a = a := by unfold absF; simp [not_lt_of_ge h]
theorem absF_zero : absF (fzero : F) = fzero := absF_of_nonneg (le_refl fzero)
theorem absF_one : absF (fone : F) = fone := absF_of_nonneg (le_of_lt zero_lt_one)

theorem absF_nonneg (a : F) : fzero ≼ absF a := by
  by_cases h : a ≺ fzero
  · rw [absF_of_neg h]; exact le_of_lt (neg_pos_of_neg h)
  · rw [absF_of_nonneg (le_of_not_gt h)]; exact le_of_not_gt h

theorem absF_neg (a : F) : absF (⊝a) = absF a := by
  rcases OrdField.lt_trichotomy a fzero with h | h | h
  · rw [absF_of_neg h, absF_of_nonneg (le_of_lt (neg_pos_of_neg h))]
  · rw [h, neg_zero]
  · rw [absF_of_nonneg (le_of_lt h), absF_of_neg (neg_neg_of_pos h), neg_neg]

theorem le_absF_self (a : F) : a ≼ absF a := by
  by_cases h : a ≺ fzero
  · rw [absF_of_neg h]; exact le_of_lt (OrdField.lt_trans a fzero (⊝a) h (neg_pos_of_neg h))
  · rw [absF_of_nonneg (le_of_not_gt h)]; exact le_refl a

theorem neg_le_absF (a : F) : (⊝a) ≼ absF a := by
  rw [← absF_neg]; exact le_absF_self (⊝a)

theorem absF_le_iff {a b : F} : absF a ≼ b ↔ (⊝b) ≼ a ∧ a ≼ b := by
  constructor
  · intro h
    constructor
    · have h2 := neg_le_neg (le_trans (neg_le_absF a) h); rwa [neg_neg] at h2
    · exact le_trans (le_absF_self a) h
  · rintro ⟨h1, h2⟩
    by_cases h : a ≺ fzero
    · rw [absF_of_neg h]; have h3 := neg_le_neg h1; rwa [neg_neg] at h3
    · rw [absF_of_nonneg (le_of_not_gt h)]; exact h2

theorem absF_add_le (a b : F) : absF (a ⊞ b) ≼ absF a ⊞ absF b := by
  rw [absF_le_iff]
  constructor
  · rw [neg_add_rev]
    have ha : (⊝(absF a)) ≼ a := by have := neg_le_neg (neg_le_absF a); rwa [neg_neg] at this
    have hb : (⊝(absF b)) ≼ b := by have := neg_le_neg (neg_le_absF b); rwa [neg_neg] at this
    exact add_le_add ha hb
  · exact add_le_add (le_absF_self a) (le_absF_self b)

theorem absF_sub_ge (a b : F) : absF a ⊖ absF b ≼ absF (a ⊞ b) := by
  have h1 : absF a = absF ((a ⊞ b) ⊖ b) := by rw [add_sub_cancel]
  have h2 : absF ((a ⊞ b) ⊖ b) ≼ absF (a ⊞ b) ⊞ absF (⊝b) := absF_add_le (a ⊞ b) (⊝b)
  rw [absF_neg, ← h1] at h2
  have h3 := add_le_add_right h2 (⊝(absF b))
  rwa [add_sub_cancel] at h3

theorem absF_mul (a b : F) : absF (a ⊗ b) = absF a ⊗ absF b := by
  by_cases ha : a ≺ fzero
  · by_cases hb : b ≺ fzero
    · rw [absF_of_neg ha, absF_of_neg hb, neg_mul_neg]
      have hpos := OrdField.mul_pos _ _ (neg_pos_of_neg ha) (neg_pos_of_neg hb)
      rw [neg_mul_neg] at hpos; exact absF_of_nonneg (le_of_lt hpos)
    · have hbn : fzero ≼ b := le_of_not_gt hb
      rw [absF_of_neg ha, absF_of_nonneg hbn, neg_mul]
      cases hbn with
      | inl hbp =>
        have hneg : a ⊗ b ≺ fzero := by
          have := OrdField.mul_pos _ _ (neg_pos_of_neg ha) hbp
          rw [neg_mul] at this
          have := neg_lt_neg this; rwa [neg_zero, neg_neg] at this
        exact absF_of_neg hneg
      | inr hbz => rw [← hbz, mul_zero, absF_zero, neg_zero]
  · have han : fzero ≼ a := le_of_not_gt ha
    by_cases hb : b ≺ fzero
    · rw [absF_of_nonneg han, absF_of_neg hb, mul_neg]
      cases han with
      | inl hap =>
        have hneg : a ⊗ b ≺ fzero := by
          have := OrdField.mul_pos _ _ hap (neg_pos_of_neg hb)
          rw [mul_neg] at this
          have := neg_lt_neg this; rwa [neg_zero, neg_neg] at this
        exact absF_of_neg hneg
      | inr haz => rw [← haz, zero_mul, absF_zero, neg_zero]
    · have hbn : fzero ≼ b := le_of_not_gt hb
      rw [absF_of_nonneg han, absF_of_nonneg hbn, absF_of_nonneg (mul_nonneg han hbn)]

/-! ### Natural / integer embeddings and powers -/

def ofNatF : Nat → F
  | 0 => fzero
  | n + 1 => ofNatF n ⊞ fone

def ofIntF : Int → F
  | Int.ofNat n => ofNatF n
  | Int.negSucc n => ⊝(ofNatF (n + 1))

theorem ofNatF_zero : (ofNatF 0 : F) = fzero := rfl
theorem ofNatF_one : (ofNatF 1 : F) = fone := OrdField.zero_add fone
theorem ofNatF_two : (ofNatF 2 : F) = ftwo := by simp [ofNatF, ftwo, OrdField.zero_add]

theorem ofNatF_pos {n : Nat} (hn : 0 < n) : (fzero : F) ≺ ofNatF n := by
  match n, hn with
  | k + 1, _ =>
    induction k with
    | zero => rw [ofNatF_one]; exact zero_lt_one
    | succ m ih => exact add_pos (ih (Nat.succ_pos m)) zero_lt_one

theorem ofNatF_ge_one {n : Nat} (hn : 1 ≤ n) : (fone : F) ≼ ofNatF n := by
  match n, hn with
  | 1, _ => rw [ofNatF_one]; exact le_refl fone
  | k + 2, _ =>
    have h2 := add_lt_add_right (ofNatF_pos (F := F) (Nat.succ_pos k)) fone
    rw [OrdField.zero_add] at h2; exact le_of_lt h2

theorem ofNatF_ge_two {n : Nat} (hn : 2 ≤ n) : (ftwo : F) ≼ ofNatF n := by
  match n, hn with
  | 2, _ => rw [ofNatF_two]; exact le_refl ftwo
  | k + 3, _ =>
    have h1 : (ftwo : F) ≼ ofNatF (k + 2) := ofNatF_ge_two (by omega)
    have h2 := add_lt_add_of_le_of_lt h1 zero_lt_one
    rw [add_zero] at h2; exact le_of_lt h2

theorem ofIntF_zero : (ofIntF 0 : F) = fzero := rfl
theorem ofIntF_one : (ofIntF 1 : F) = fone := ofNatF_one
theorem ofIntF_neg_one : (ofIntF (-1) : F) = ⊝fone := by
  change (⊝(ofNatF 1 : F)) = ⊝fone; rw [ofNatF_one]

theorem absF_ofIntF_ge_one {m : Int} (hm : m ≠ 0) : (fone : F) ≼ absF (ofIntF m) := by
  cases m with
  | ofNat n =>
    have hn0 : n ≠ 0 := fun h => hm (by rw [h]; rfl)
    have hge := ofNatF_ge_one (F := F) (by omega : 1 ≤ n)
    change fone ≼ absF (ofNatF n : F)
    rw [absF_of_nonneg (le_trans (le_of_lt zero_lt_one) hge)]; exact hge
  | negSucc k =>
    have hge := ofNatF_ge_one (F := F) (Nat.succ_pos k)
    change fone ≼ absF (⊝(ofNatF (k + 1) : F))
    rw [absF_neg, absF_of_nonneg (le_trans (le_of_lt zero_lt_one) hge)]; exact hge

theorem absF_ofIntF_ge_two {m : Int} (hm : m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1) :
    (ftwo : F) ≼ absF (ofIntF m) := by
  cases m with
  | ofNat n =>
    have hn0 : n ≠ 0 := fun h => hm.1 (by rw [h]; rfl)
    have hn1 : n ≠ 1 := fun h => hm.2.1 (by rw [h]; rfl)
    have hge := ofNatF_ge_two (F := F) (by omega : 2 ≤ n)
    change ftwo ≼ absF (ofNatF n : F)
    rw [absF_of_nonneg (le_trans (le_of_lt zero_lt_two) hge)]; exact hge
  | negSucc k =>
    have hge := ofNatF_ge_two (F := F) (by omega : 2 ≤ k + 1)
    change ftwo ≼ absF (⊝(ofNatF (k + 1) : F))
    rw [absF_neg, absF_of_nonneg (le_trans (le_of_lt zero_lt_two) hge)]; exact hge

def intSignF (m : Int) : F := if m > 0 then fone else ⊝fone

theorem intSignF_cases (m : Int) : (intSignF m : F) = fone ∨ (intSignF m : F) = ⊝fone := by
  unfold intSignF; split <;> simp

theorem intSignF_mul_ofIntF (m : Int) : (intSignF m : F) ⊗ ofIntF m = absF (ofIntF m) := by
  unfold intSignF
  cases m with
  | ofNat n =>
    cases n with
    | zero => simp [ofIntF, ofNatF, mul_zero, absF_zero]
    | succ k =>
      have hpos : (Int.ofNat (k + 1)) > 0 := by show (0 : Int) < (k + 1 : Nat); omega
      simp only [hpos, ↓reduceIte, OrdField.one_mul]
      exact (absF_of_nonneg (le_of_lt (ofNatF_pos (Nat.succ_pos k)))).symm
  | negSucc k =>
    have hneg : ¬ (Int.negSucc k > 0) := by show ¬ ((0 : Int) < -(k + 1 : Int)); omega
    simp only [hneg, ↓reduceIte]
    change (⊝fone) ⊗ (⊝(ofNatF (k + 1) : F)) = absF (⊝(ofNatF (k + 1) : F))
    rw [neg_mul_neg, OrdField.one_mul, absF_neg]
    exact (absF_of_nonneg (le_of_lt (ofNatF_pos (Nat.succ_pos k)))).symm

theorem absF_sign_mul {s : F} (hs : s = fone ∨ s = ⊝fone) (x : F) :
    absF (s ⊗ x) = absF x := by
  cases hs with
  | inl h => rw [h, OrdField.one_mul]
  | inr h => rw [h, neg_mul, OrdField.one_mul, absF_neg]

theorem sign_mul_sign {s1 s2 : F} (h1 : s1 = fone ∨ s1 = ⊝fone) (h2 : s2 = fone ∨ s2 = ⊝fone) :
    s1 ⊗ s2 = fone ∨ s1 ⊗ s2 = ⊝fone := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl (mul_one fone)
  · exact Or.inr (OrdField.one_mul _)
  · exact Or.inr (mul_one _)
  · exact Or.inl (by rw [neg_mul_neg, mul_one])

theorem sign_sq {s : F} (hs : s = fone ∨ s = ⊝fone) : s ⊗ s = fone := by
  rcases hs with rfl | rfl
  · exact mul_one fone
  · rw [neg_mul_neg, mul_one]

def fpow (a : F) : Nat → F
  | 0 => fone
  | n + 1 => fpow a n ⊗ a

theorem fpow_pos {a : F} (ha : fzero ≺ a) (n : Nat) : fzero ≺ fpow a n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact OrdField.mul_pos _ _ ih ha

theorem fpow_gt_one {a : F} (ha : fone ≺ a) {n : Nat} (hn : 1 ≤ n) : fone ≺ fpow a n := by
  have ha0 : fzero ≺ a := OrdField.lt_trans fzero fone a zero_lt_one ha
  match n, hn with
  | 1, _ => simp [fpow, OrdField.one_mul]; exact ha
  | k + 2, _ =>
    have ih := fpow_gt_one ha (Nat.succ_pos k)
    have h1 := mul_lt_mul_of_pos_right ih ha0
    rw [OrdField.one_mul] at h1
    exact OrdField.lt_trans fone a (fpow a (k + 1) ⊗ a) ha h1

theorem inv_fpow_succ {a : F} (ha : a ≠ fzero) (n : Nat) :
    finv (fpow a (n + 1)) = finv (fpow a n) ⊘ a := by
  have hfn : fpow a n ≠ fzero := by
    induction n with
    | zero => exact (OrdField.zero_ne_one).symm
    | succ k ih =>
      intro h; cases mul_eq_zero h with | inl h1 => exact ih h1 | inr h2 => exact ha h2
  have hfn1 : fpow a (n + 1) ≠ fzero := by
    intro h; cases mul_eq_zero h with | inl h1 => exact hfn h1 | inr h2 => exact ha h2
  have hm : (finv (fpow a n) ⊘ a) ⊗ fpow a (n + 1) = fone := by
    change (OrdField.mul (OrdField.mul (OrdField.inv (fpow a n)) (OrdField.inv a)) (OrdField.mul (fpow a n) a)) = fone
    calc OrdField.mul (OrdField.mul (OrdField.inv (fpow a n)) (OrdField.inv a)) (OrdField.mul (fpow a n) a)
        = OrdField.mul (OrdField.inv (fpow a n)) (OrdField.mul (OrdField.inv a) (OrdField.mul (fpow a n) a)) :=
            OrdField.mul_assoc _ _ _
      _ = OrdField.mul (OrdField.inv (fpow a n)) (OrdField.mul (fpow a n) (OrdField.mul (OrdField.inv a) a)) := by
            rw [← OrdField.mul_assoc (OrdField.inv a), OrdField.mul_comm (OrdField.inv a) (fpow a n),
                OrdField.mul_assoc (fpow a n)]
      _ = OrdField.mul (OrdField.inv (fpow a n)) (fpow a n) := by
            rw [inv_mul_cancel ha, mul_one]
      _ = fone := inv_mul_cancel hfn
  have hm2 := congrArg (fun x => x ⊗ finv (fpow a (n + 1))) hm
  rw [OrdField.mul_assoc, OrdField.mul_inv_cancel (fpow a (n + 1)) hfn1, mul_one, OrdField.one_mul] at hm2
  exact hm2.symm

/-- For λ > 1 and k ≥ 2, λ^k + λ^{-k} > λ + λ^{-1}. -/
theorem fpow_sum_gt_base {lam : F} (hlam : fone ≺ lam) {k : Nat} (hk : 2 ≤ k) :
    lam ⊞ finv lam ≺ fpow lam k ⊞ finv (fpow lam k) := by
  have hlam0 : fzero ≺ lam := OrdField.lt_trans fzero fone lam zero_lt_one hlam
  have hpow_km1 : fone ≺ fpow lam (k - 1) := fpow_gt_one hlam (by omega)
  have hk_eq : k = (k - 1) + 1 := by omega
  have hpow_k : fpow lam k = fpow lam (k - 1) ⊗ lam :=
    congrArg (fpow lam) hk_eq
  have hpk_pos : fzero ≺ fpow lam k := fpow_pos hlam0 k
  have h1 : fzero ≺ fpow lam (k - 1) ⊖ fone := sub_pos.mpr hpow_km1
  have hinv_k_lt_one : finv (fpow lam k) ≺ fone := by
    have hk1 : 1 ≤ k := by omega
    have := inv_lt_inv_of_pos zero_lt_one (fpow_gt_one hlam hk1)
    have hinv1 : finv (fone : F) = fone := by
      have h := OrdField.mul_inv_cancel (fone : F) (ne_of_gt zero_lt_one)
      rwa [OrdField.one_mul] at h
    rwa [hinv1] at this
  have h2 : fzero ≺ lam ⊖ finv (fpow lam k) :=
    sub_pos.mpr (OrdField.lt_trans _ fone _ hinv_k_lt_one hlam)
  have hprod := OrdField.mul_pos _ _ h1 h2
  have hkey : fpow lam (k - 1) ⊗ finv (fpow lam k) = finv lam := by
    have hne : fpow lam k ≠ fzero := ne_of_gt hpk_pos
    have hne_l : lam ≠ fzero := ne_of_gt hlam0
    have hmul : (fpow lam (k - 1) ⊗ finv (fpow lam k)) ⊗ fpow lam k = finv lam ⊗ fpow lam k := by
      calc (fpow lam (k - 1) ⊗ finv (fpow lam k)) ⊗ fpow lam k
          = fpow lam (k - 1) ⊗ (finv (fpow lam k) ⊗ fpow lam k) := OrdField.mul_assoc _ _ _
        _ = fpow lam (k - 1) := by rw [inv_mul_cancel hne, mul_one]
        _ = fpow lam (k - 1) ⊗ (lam ⊗ finv lam) := by rw [OrdField.mul_inv_cancel lam hne_l, mul_one]
        _ = fpow lam k ⊗ finv lam := by rw [← OrdField.mul_assoc, ← hpow_k]
        _ = finv lam ⊗ fpow lam k := OrdField.mul_comm _ _
    have hmul2 := congrArg (fun x => x ⊗ finv (fpow lam k)) hmul
    rw [OrdField.mul_assoc, OrdField.mul_inv_cancel (fpow lam k) hne, mul_one,
        OrdField.mul_assoc, OrdField.mul_inv_cancel (fpow lam k) hne, mul_one] at hmul2
    exact hmul2
  have hexp : (fpow lam (k - 1) ⊖ fone) ⊗ (lam ⊖ finv (fpow lam k)) =
      (fpow lam k ⊞ finv (fpow lam k)) ⊖ (lam ⊞ finv lam) := by
    rw [right_distrib_sub, left_distrib_sub, left_distrib_sub,
        OrdField.one_mul, OrdField.one_mul, ← hpow_k, hkey]
    rw [neg_add_rev, neg_add_rev, neg_neg]
    generalize finv (fpow lam k) = D; generalize fpow lam k = A; generalize finv lam = B; generalize lam = C
    calc OrdField.add (OrdField.add A (OrdField.neg B)) (OrdField.add (OrdField.neg C) D)
        = OrdField.add A (OrdField.add (OrdField.neg B) (OrdField.add (OrdField.neg C) D)) := OrdField.add_assoc _ _ _
      _ = OrdField.add A (OrdField.add D (OrdField.add (OrdField.neg C) (OrdField.neg B))) := by
            rw [OrdField.add_comm (OrdField.neg C) D, ← OrdField.add_assoc (OrdField.neg B),
                OrdField.add_comm (OrdField.neg B) D, OrdField.add_assoc D,
                OrdField.add_comm (OrdField.neg B) (OrdField.neg C)]
      _ = OrdField.add (OrdField.add A D) (OrdField.add (OrdField.neg C) (OrdField.neg B)) := (OrdField.add_assoc _ _ _).symm
  rw [hexp] at hprod; exact sub_pos.mp hprod

end OrdFieldLemmas

/-! ## Rat instance of OrdField -/

instance : OrdField Rat where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  inv := (·⁻¹)
  lt := (· < ·)
  add_assoc := fun a b c => by grind
  add_comm := fun a b => by grind
  zero_add := fun a => by grind
  add_neg := fun a => by grind
  mul_assoc := fun a b c => by grind
  mul_comm := fun a b => by grind
  one_mul := fun a => by grind
  left_distrib := fun a b c => by grind
  zero_ne_one := by decide
  mul_inv_cancel := fun a ha => Rat.mul_inv_cancel a ha
  lt_irrefl := fun a => by grind
  lt_trans := fun a b c h1 h2 => by grind
  lt_trichotomy := fun a b => by
    by_cases h1 : a < b
    · exact Or.inl h1
    · by_cases h2 : a = b
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by grind))
  add_lt_add_left := fun a b c h => by grind
  mul_pos := fun a b ha hb => Rat.mul_pos ha hb

/-! ## Quadratic ordered field extension F[√Δ] and universal square-root embedding -/

structure QuadExt (F : Type) (Δ : F) where
  re : F
  im : F
deriving DecidableEq

theorem QuadExt.mk_eq {F : Type} {Δ : F} {a b c d : F} (h1 : a = c) (h2 : b = d) :
    (⟨a, b⟩ : QuadExt F Δ) = ⟨c, d⟩ := by rw [h1, h2]

namespace QuadExt

variable {F : Type} [OrdField F]

def qzero (Δ : F) : QuadExt F Δ := ⟨fzero, fzero⟩
def qone (Δ : F) : QuadExt F Δ := ⟨fone, fzero⟩
def qadd {Δ : F} (x y : QuadExt F Δ) : QuadExt F Δ := ⟨x.re ⊞ y.re, x.im ⊞ y.im⟩
def qneg {Δ : F} (x : QuadExt F Δ) : QuadExt F Δ := ⟨⊝x.re, ⊝x.im⟩
def qsub {Δ : F} (x y : QuadExt F Δ) : QuadExt F Δ := qadd x (qneg y)
def qmul {Δ : F} (x y : QuadExt F Δ) : QuadExt F Δ :=
  ⟨(x.re ⊗ y.re) ⊞ ((Δ ⊗ x.im) ⊗ y.im), (x.re ⊗ y.im) ⊞ (x.im ⊗ y.re)⟩
def qnorm {Δ : F} (x : QuadExt F Δ) : F := (x.re ⊗ x.re) ⊖ ((Δ ⊗ x.im) ⊗ x.im)
def qinv {Δ : F} (x : QuadExt F Δ) : QuadExt F Δ :=
  ⟨x.re ⊘ qnorm x, (⊝x.im) ⊘ qnorm x⟩

def qpos {Δ : F} (x : QuadExt F Δ) : Prop :=
  (fzero ≺ x.re ∧ fzero ≼ x.im) ∨
  (fzero ≼ x.re ∧ fzero ≺ x.im) ∨
  (fzero ≺ x.re ∧ x.im ≺ fzero ∧ (Δ ⊗ x.im) ⊗ x.im ≺ x.re ⊗ x.re) ∨
  (x.re ≺ fzero ∧ fzero ≺ x.im ∧ x.re ⊗ x.re ≺ (Δ ⊗ x.im) ⊗ x.im)

def qlt {Δ : F} (x y : QuadExt F Δ) : Prop := qpos (qsub y x)

theorem qadd_assoc {Δ : F} (a b c : QuadExt F Δ) : qadd (qadd a b) c = qadd a (qadd b c) := by
  unfold qadd; exact QuadExt.mk_eq (OrdField.add_assoc _ _ _) (OrdField.add_assoc _ _ _)

theorem qadd_comm {Δ : F} (a b : QuadExt F Δ) : qadd a b = qadd b a := by
  unfold qadd; exact QuadExt.mk_eq (OrdField.add_comm _ _) (OrdField.add_comm _ _)

theorem qzero_add {Δ : F} (a : QuadExt F Δ) : qadd (qzero Δ) a = a := by
  cases a; unfold qadd qzero; exact QuadExt.mk_eq (OrdField.zero_add _) (OrdField.zero_add _)

theorem qadd_neg {Δ : F} (a : QuadExt F Δ) : qadd a (qneg a) = qzero Δ := by
  unfold qadd qneg qzero; exact QuadExt.mk_eq (OrdField.add_neg _) (OrdField.add_neg _)

theorem qmul_comm {Δ : F} (a b : QuadExt F Δ) : qmul a b = qmul b a := by
  unfold qmul
  refine QuadExt.mk_eq ?_ ?_
  · congr 1
    · exact OrdField.mul_comm _ _
    · rw [OrdField.mul_assoc, OrdField.mul_comm a.im b.im, ← OrdField.mul_assoc]
  · rw [OrdField.add_comm]; congr 1 <;> exact OrdField.mul_comm _ _

theorem qone_mul {Δ : F} (a : QuadExt F Δ) : qmul (qone Δ) a = a := by
  cases a; unfold qmul qone
  refine QuadExt.mk_eq ?_ ?_
  · rw [OrdField.one_mul, mul_zero, zero_mul, add_zero]
  · rw [OrdField.one_mul, zero_mul, add_zero]

theorem qleft_distrib {Δ : F} (a b c : QuadExt F Δ) :
    qmul a (qadd b c) = qadd (qmul a b) (qmul a c) := by
  unfold qmul qadd
  refine QuadExt.mk_eq ?_ ?_
  · rw [OrdField.left_distrib, OrdField.left_distrib]
    calc OrdField.add (OrdField.add (a.re ⊗ b.re) (a.re ⊗ c.re))
            (OrdField.add ((Δ ⊗ a.im) ⊗ b.im) ((Δ ⊗ a.im) ⊗ c.im))
        = OrdField.add (a.re ⊗ b.re) (OrdField.add (a.re ⊗ c.re)
            (OrdField.add ((Δ ⊗ a.im) ⊗ b.im) ((Δ ⊗ a.im) ⊗ c.im))) := OrdField.add_assoc _ _ _
      _ = OrdField.add (a.re ⊗ b.re) (OrdField.add ((Δ ⊗ a.im) ⊗ b.im)
            (OrdField.add (a.re ⊗ c.re) ((Δ ⊗ a.im) ⊗ c.im))) := by
            rw [← OrdField.add_assoc (a.re ⊗ c.re), OrdField.add_comm (a.re ⊗ c.re) ((Δ ⊗ a.im) ⊗ b.im),
                OrdField.add_assoc ((Δ ⊗ a.im) ⊗ b.im)]
      _ = OrdField.add (OrdField.add (a.re ⊗ b.re) ((Δ ⊗ a.im) ⊗ b.im))
            (OrdField.add (a.re ⊗ c.re) ((Δ ⊗ a.im) ⊗ c.im)) := (OrdField.add_assoc _ _ _).symm
  · rw [OrdField.left_distrib, OrdField.left_distrib]
    calc OrdField.add (OrdField.add (a.re ⊗ b.im) (a.re ⊗ c.im))
            (OrdField.add (a.im ⊗ b.re) (a.im ⊗ c.re))
        = OrdField.add (a.re ⊗ b.im) (OrdField.add (a.re ⊗ c.im)
            (OrdField.add (a.im ⊗ b.re) (a.im ⊗ c.re))) := OrdField.add_assoc _ _ _
      _ = OrdField.add (a.re ⊗ b.im) (OrdField.add (a.im ⊗ b.re)
            (OrdField.add (a.re ⊗ c.im) (a.im ⊗ c.re))) := by
            rw [← OrdField.add_assoc (a.re ⊗ c.im), OrdField.add_comm (a.re ⊗ c.im) (a.im ⊗ b.re),
                OrdField.add_assoc (a.im ⊗ b.re)]
      _ = OrdField.add (OrdField.add (a.re ⊗ b.im) (a.im ⊗ b.re))
            (OrdField.add (a.re ⊗ c.im) (a.im ⊗ c.re)) := (OrdField.add_assoc _ _ _).symm

theorem qmul_assoc {Δ : F} (a b c : QuadExt F Δ) : qmul (qmul a b) c = qmul a (qmul b c) := by
  unfold qmul
  refine QuadExt.mk_eq ?_ ?_
  · rw [right_distrib, OrdField.left_distrib, right_distrib, OrdField.left_distrib, OrdField.left_distrib]
    have t1 : OrdField.mul (OrdField.mul a.re b.re) c.re = OrdField.mul a.re (OrdField.mul b.re c.re) := OrdField.mul_assoc _ _ _
    have t2 : OrdField.mul (OrdField.mul (OrdField.mul Δ a.im) b.im) c.re =
        OrdField.mul (OrdField.mul Δ a.im) (OrdField.mul b.im c.re) := OrdField.mul_assoc _ _ _
    have t3 : OrdField.mul (OrdField.mul Δ (OrdField.mul a.re b.im)) c.im =
        OrdField.mul a.re (OrdField.mul (OrdField.mul Δ b.im) c.im) := by
      rw [← OrdField.mul_assoc Δ a.re b.im, OrdField.mul_comm Δ a.re, OrdField.mul_assoc a.re Δ b.im,
          OrdField.mul_assoc a.re (OrdField.mul Δ b.im) c.im]
    have t4 : OrdField.mul (OrdField.mul Δ (OrdField.mul a.im b.re)) c.im =
        OrdField.mul (OrdField.mul Δ a.im) (OrdField.mul b.re c.im) := by
      rw [← OrdField.mul_assoc Δ a.im b.re, OrdField.mul_assoc (OrdField.mul Δ a.im) b.re c.im]
    rw [t1, t2, t3, t4]
    calc OrdField.add (OrdField.add _ _) (OrdField.add _ _)
        = OrdField.add (OrdField.mul a.re (OrdField.mul b.re c.re))
            (OrdField.add (OrdField.mul (OrdField.mul Δ a.im) (OrdField.mul b.im c.re))
              (OrdField.add (OrdField.mul a.re (OrdField.mul (OrdField.mul Δ b.im) c.im))
                (OrdField.mul (OrdField.mul Δ a.im) (OrdField.mul b.re c.im)))) := OrdField.add_assoc _ _ _
      _ = OrdField.add (OrdField.mul a.re (OrdField.mul b.re c.re))
            (OrdField.add (OrdField.mul a.re (OrdField.mul (OrdField.mul Δ b.im) c.im))
              (OrdField.add (OrdField.mul (OrdField.mul Δ a.im) (OrdField.mul b.re c.im))
                (OrdField.mul (OrdField.mul Δ a.im) (OrdField.mul b.im c.re)))) := by
            rw [← OrdField.add_assoc (OrdField.mul (OrdField.mul Δ a.im) (OrdField.mul b.im c.re)),
                OrdField.add_comm (OrdField.mul (OrdField.mul Δ a.im) (OrdField.mul b.im c.re))
                  (OrdField.mul a.re (OrdField.mul (OrdField.mul Δ b.im) c.im)),
                OrdField.add_assoc (OrdField.mul a.re (OrdField.mul (OrdField.mul Δ b.im) c.im)),
                OrdField.add_comm (OrdField.mul (OrdField.mul Δ a.im) (OrdField.mul b.im c.re))]
      _ = OrdField.add (OrdField.add _ _) (OrdField.add _ _) := (OrdField.add_assoc _ _ _).symm
  · rw [right_distrib, right_distrib, OrdField.left_distrib, OrdField.left_distrib]
    have t1 : OrdField.mul (OrdField.mul a.re b.re) c.im = OrdField.mul a.re (OrdField.mul b.re c.im) := OrdField.mul_assoc _ _ _
    have t2 : OrdField.mul (OrdField.mul (OrdField.mul Δ a.im) b.im) c.im =
        OrdField.mul a.im (OrdField.mul (OrdField.mul Δ b.im) c.im) := by
      rw [OrdField.mul_comm Δ a.im, OrdField.mul_assoc a.im Δ b.im, OrdField.mul_assoc a.im (OrdField.mul Δ b.im) c.im]
    have t3 : OrdField.mul (OrdField.mul a.re b.im) c.re = OrdField.mul a.re (OrdField.mul b.im c.re) := OrdField.mul_assoc _ _ _
    have t4 : OrdField.mul (OrdField.mul a.im b.re) c.re = OrdField.mul a.im (OrdField.mul b.re c.re) := OrdField.mul_assoc _ _ _
    rw [t1, t2, t3, t4]
    calc OrdField.add (OrdField.add _ _) (OrdField.add _ _)
        = OrdField.add (OrdField.mul a.re (OrdField.mul b.re c.im))
            (OrdField.add (OrdField.mul a.im (OrdField.mul (OrdField.mul Δ b.im) c.im))
              (OrdField.add (OrdField.mul a.re (OrdField.mul b.im c.re))
                (OrdField.mul a.im (OrdField.mul b.re c.re)))) := OrdField.add_assoc _ _ _
      _ = OrdField.add (OrdField.mul a.re (OrdField.mul b.re c.im))
            (OrdField.add (OrdField.mul a.re (OrdField.mul b.im c.re))
              (OrdField.add (OrdField.mul a.im (OrdField.mul b.re c.re))
                (OrdField.mul a.im (OrdField.mul (OrdField.mul Δ b.im) c.im)))) := by
            rw [← OrdField.add_assoc (OrdField.mul a.im (OrdField.mul (OrdField.mul Δ b.im) c.im)),
                OrdField.add_comm (OrdField.mul a.im (OrdField.mul (OrdField.mul Δ b.im) c.im))
                  (OrdField.mul a.re (OrdField.mul b.im c.re)),
                OrdField.add_assoc (OrdField.mul a.re (OrdField.mul b.im c.re)),
                OrdField.add_comm (OrdField.mul a.im (OrdField.mul (OrdField.mul Δ b.im) c.im))]
      _ = OrdField.add (OrdField.add _ _) (OrdField.add _ _) := (OrdField.add_assoc _ _ _).symm

theorem qnorm_ne_zero {Δ : F} (hnsq : ∀ r : F, r ⊗ r ≠ Δ)
    {x : QuadExt F Δ} (hx : x ≠ qzero Δ) : qnorm x ≠ fzero := by
  intro hn
  have heq : x.re ⊗ x.re = (Δ ⊗ x.im) ⊗ x.im := sub_eq_zero.mp hn
  by_cases him : x.im = fzero
  · rw [him, mul_zero] at heq
    cases mul_eq_zero heq with
    | inl hre => exact hx (by cases x; simp only [qzero] at *; exact QuadExt.mk_eq hre him)
    | inr hre => exact hx (by cases x; simp only [qzero] at *; exact QuadExt.mk_eq hre him)
  · have hne : x.im ⊗ x.im ≠ fzero := fun h => by
      cases mul_eq_zero h with | inl h0 => exact him h0 | inr h0 => exact him h0
    have hr : (x.re ⊘ x.im) ⊗ (x.re ⊘ x.im) = Δ := by
      have hinv : finv x.im ⊗ finv x.im = finv (x.im ⊗ x.im) := by
        have hm : (finv x.im ⊗ finv x.im) ⊗ (x.im ⊗ x.im) = fone := by
          have h1 : finv x.im ⊗ (x.im ⊗ x.im) = x.im := by
            rw [← OrdField.mul_assoc, inv_mul_cancel him, OrdField.one_mul]
          rw [OrdField.mul_assoc, h1, inv_mul_cancel him]
        have hm2 := congrArg (fun z => z ⊗ finv (x.im ⊗ x.im)) hm
        rw [OrdField.mul_assoc, OrdField.mul_inv_cancel (x.im ⊗ x.im) hne, mul_one, OrdField.one_mul] at hm2
        exact hm2
      have h1 : (x.re ⊘ x.im) ⊗ (x.re ⊘ x.im) = (x.re ⊗ x.re) ⊘ (x.im ⊗ x.im) := by
        calc OrdField.mul (OrdField.mul x.re (OrdField.inv x.im)) (OrdField.mul x.re (OrdField.inv x.im))
            = OrdField.mul x.re (OrdField.mul (OrdField.inv x.im) (OrdField.mul x.re (OrdField.inv x.im))) := OrdField.mul_assoc _ _ _
          _ = OrdField.mul x.re (OrdField.mul x.re (OrdField.mul (OrdField.inv x.im) (OrdField.inv x.im))) := by
                rw [← OrdField.mul_assoc (OrdField.inv x.im) x.re (OrdField.inv x.im), OrdField.mul_comm (OrdField.inv x.im) x.re, OrdField.mul_assoc x.re (OrdField.inv x.im)]
          _ = OrdField.mul (OrdField.mul x.re x.re) (OrdField.mul (OrdField.inv x.im) (OrdField.inv x.im)) := (OrdField.mul_assoc _ _ _).symm
          _ = OrdField.mul (OrdField.mul x.re x.re) (OrdField.inv (OrdField.mul x.im x.im)) := by rw [hinv]
      rw [h1, heq]
      have h2 : (Δ ⊗ x.im) ⊗ x.im = Δ ⊗ (x.im ⊗ x.im) := OrdField.mul_assoc Δ x.im x.im
      rw [h2, div_mul_cancel hne]
    exact hnsq (x.re ⊘ x.im) hr

theorem qmul_inv_cancel {Δ : F} (hnsq : ∀ r : F, r ⊗ r ≠ Δ)
    (x : QuadExt F Δ) (hx : x ≠ qzero Δ) : qmul x (qinv x) = qone Δ := by
  have hn := qnorm_ne_zero hnsq hx
  unfold qmul qinv qone qnorm
  refine QuadExt.mk_eq ?_ ?_
  · rw [← OrdField.mul_assoc x.re x.re, ← OrdField.mul_assoc (Δ ⊗ x.im) (⊝x.im),
        mul_neg, ← right_distrib]
    exact OrdField.mul_inv_cancel _ hn
  · rw [← OrdField.mul_assoc x.re (⊝x.im), ← OrdField.mul_assoc x.im x.re,
        mul_neg, OrdField.mul_comm x.im x.re, ← right_distrib, neg_add, zero_mul]

theorem qpos_not_zero {Δ : F} : ¬ qpos (qzero Δ) := by
  unfold qpos qzero
  rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩) <;> exact OrdField.lt_irrefl fzero h

theorem qpos_not_neg {Δ : F} {x : QuadExt F Δ} (hx : qpos x) : ¬ qpos (qneg x) := by
  unfold qpos qneg
  intro hnx
  rcases hx with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi, hsq⟩ | ⟨hr, hi, hsq⟩ <;>
  rcases hnx with ⟨hr', hi'⟩ | ⟨hr', hi'⟩ | ⟨hr', hi', hsq'⟩ | ⟨hr', hi', hsq'⟩
  · exact lt_asymm hr (by have := neg_lt_neg hr'; rwa [neg_zero, neg_neg] at this)
  · exact not_lt_of_ge (by have := neg_le_neg hr'; rwa [neg_zero, neg_neg] at this) hr
  · exact lt_asymm hr (by have := neg_lt_neg hr'; rwa [neg_zero, neg_neg] at this)
  · exact not_lt_of_ge hi (by have := neg_lt_neg hi'; rwa [neg_zero, neg_neg] at this)
  · exact not_lt_of_ge (by have := neg_le_neg hi'; rwa [neg_zero, neg_neg] at this) hi
  · exact lt_asymm hi (by have := neg_lt_neg hi'; rwa [neg_zero, neg_neg] at this)
  · exact not_lt_of_ge hr (by have := neg_lt_neg hr'; rwa [neg_zero, neg_neg] at this)
  · exact lt_asymm hi (by have := neg_lt_neg hi'; rwa [neg_zero, neg_neg] at this)
  · exact lt_asymm hr (by have := neg_lt_neg hr'; rwa [neg_zero, neg_neg] at this)
  · exact not_lt_of_ge (by have := neg_le_neg hr'; rwa [neg_zero, neg_neg] at this) hr
  · exact lt_asymm hr (by have := neg_lt_neg hr'; rwa [neg_zero, neg_neg] at this)
  · rw [neg_mul_neg, OrdField.mul_assoc, neg_mul_neg, ← OrdField.mul_assoc] at hsq'; exact lt_asymm hsq hsq'
  · exact not_lt_of_ge (by have := neg_le_neg hi'; rwa [neg_zero, neg_neg] at this) hi
  · exact lt_asymm hi (by have := neg_lt_neg hi'; rwa [neg_zero, neg_neg] at this)
  · rw [neg_mul_neg, OrdField.mul_assoc, neg_mul_neg, ← OrdField.mul_assoc] at hsq'; exact lt_asymm hsq hsq'
  · exact lt_asymm hi (by have := neg_lt_neg hi'; rwa [neg_zero, neg_neg] at this)

theorem qpos_trichotomy {Δ : F} (hnsq : ∀ r : F, r ⊗ r ≠ Δ) (x : QuadExt F Δ) :
    qpos x ∨ x = qzero Δ ∨ qpos (qneg x) := by
  rcases OrdField.lt_trichotomy fzero x.re with hrp | hrz | hrn
  · rcases OrdField.lt_trichotomy fzero x.im with hip | hiz | hin
    · exact Or.inl (Or.inl ⟨hrp, le_of_lt hip⟩)
    · exact Or.inl (Or.inl ⟨hrp, Or.inr hiz⟩)
    · have hq := qnorm_ne_zero hnsq (fun h => ne_of_gt hrp (congrArg QuadExt.re h))
      rcases OrdField.lt_trichotomy ((Δ ⊗ x.im) ⊗ x.im) (x.re ⊗ x.re) with hlt | heq | hgt
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hrp, hin, hlt⟩)))
      · exact False.elim (hq (sub_eq_zero.mpr heq.symm))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨neg_neg_of_pos hrp, neg_pos_of_neg hin, ?_⟩))))
        change (⊝x.re) ⊗ (⊝x.re) ≺ (Δ ⊗ (⊝x.im)) ⊗ (⊝x.im)
        rw [neg_mul_neg, OrdField.mul_assoc, neg_mul_neg, ← OrdField.mul_assoc]; exact hgt
  · rcases OrdField.lt_trichotomy fzero x.im with hip | hiz | hin
    · exact Or.inl (Or.inr (Or.inl ⟨Or.inr hrz, hip⟩))
    · exact Or.inr (Or.inl (by cases x; simp only [qzero] at *; exact QuadExt.mk_eq hrz.symm hiz.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [qneg, ← hrz, neg_zero], neg_pos_of_neg hin⟩)))
  · rcases OrdField.lt_trichotomy fzero x.im with hip | hiz | hin
    · have hq := qnorm_ne_zero hnsq (fun h => ne_of_lt hrn (congrArg QuadExt.re h))
      rcases OrdField.lt_trichotomy (x.re ⊗ x.re) ((Δ ⊗ x.im) ⊗ x.im) with hlt | heq | hgt
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hrn, hip, hlt⟩)))
      · exact False.elim (hq (sub_eq_zero.mpr heq))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨neg_pos_of_neg hrn, neg_neg_of_pos hip, ?_⟩))))
        change (Δ ⊗ (⊝x.im)) ⊗ (⊝x.im) ≺ (⊝x.re) ⊗ (⊝x.re)
        rw [neg_mul_neg, OrdField.mul_assoc, neg_mul_neg, ← OrdField.mul_assoc]; exact hgt
    · exact Or.inr (Or.inr (Or.inl ⟨neg_pos_of_neg hrn, by simp [qneg, ← hiz, neg_zero]⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨neg_pos_of_neg hrn, le_of_lt (neg_pos_of_neg hin)⟩))

private theorem sq_lt_of_pos_le {a b : F} (ha : fzero ≼ a) (h : a ≺ b) : a ⊗ a ≺ b ⊗ b :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt h) ha)
                 (mul_lt_mul_of_pos_right h (lt_of_le_of_lt ha h))

private theorem lt_of_sq_lt {a b : F} (hb : fzero ≼ b) (h : a ⊗ a ≺ b ⊗ b) : a ≺ b := by
  apply lt_of_not_ge; intro hge
  have hsq : b ⊗ b ≼ a ⊗ a := by
    cases hge with
    | inl hlt => exact le_of_lt (sq_lt_of_pos_le hb hlt)
    | inr heq => exact Or.inr (by rw [heq])
  exact not_lt_of_ge hsq h

private theorem quad_cauchy_le_lt {Δ a b c d : F} (hΔ : fzero ≺ Δ)
    (ha : fzero ≺ a) (_hb : fzero ≺ b) (hc : fzero ≺ c) (hd : fzero ≺ d)
    (h1 : (Δ ⊗ b) ⊗ b ≼ a ⊗ a) (h2 : (Δ ⊗ d) ⊗ d ≺ c ⊗ c) :
    (Δ ⊗ (b ⊞ d)) ⊗ (b ⊞ d) ≺ (a ⊞ c) ⊗ (a ⊞ c) := by
  have hbd_sq : ((Δ ⊗ b) ⊗ d) ⊗ ((Δ ⊗ b) ⊗ d) = ((Δ ⊗ b) ⊗ b) ⊗ ((Δ ⊗ d) ⊗ d) := by
    calc OrdField.mul (OrdField.mul (OrdField.mul Δ b) d) (OrdField.mul (OrdField.mul Δ b) d)
        = OrdField.mul (OrdField.mul Δ b) (OrdField.mul d (OrdField.mul (OrdField.mul Δ b) d)) := OrdField.mul_assoc _ _ _
      _ = OrdField.mul (OrdField.mul Δ b) (OrdField.mul (OrdField.mul Δ b) (OrdField.mul d d)) := by
            rw [← OrdField.mul_assoc d, OrdField.mul_comm d (OrdField.mul Δ b), OrdField.mul_assoc (OrdField.mul Δ b)]
      _ = OrdField.mul (OrdField.mul Δ b) (OrdField.mul b (OrdField.mul Δ (OrdField.mul d d))) := by
            congr 1; rw [OrdField.mul_comm Δ b, OrdField.mul_assoc b Δ]
      _ = OrdField.mul (OrdField.mul (OrdField.mul Δ b) b) (OrdField.mul (OrdField.mul Δ d) d) := by
            rw [← OrdField.mul_assoc (OrdField.mul Δ b) b, ← OrdField.mul_assoc Δ d d]
  have hac_sq : (a ⊗ c) ⊗ (a ⊗ c) = (a ⊗ a) ⊗ (c ⊗ c) := by
    calc OrdField.mul (OrdField.mul a c) (OrdField.mul a c)
        = OrdField.mul a (OrdField.mul c (OrdField.mul a c)) := OrdField.mul_assoc _ _ _
      _ = OrdField.mul a (OrdField.mul a (OrdField.mul c c)) := by
            rw [← OrdField.mul_assoc c, OrdField.mul_comm c a, OrdField.mul_assoc a]
      _ = OrdField.mul (OrdField.mul a a) (OrdField.mul c c) := (OrdField.mul_assoc _ _ _).symm
  have hDdd_pos : fzero ≺ (Δ ⊗ d) ⊗ d := OrdField.mul_pos _ _ (OrdField.mul_pos _ _ hΔ hd) hd
  have hmul_sq : ((Δ ⊗ b) ⊗ b) ⊗ ((Δ ⊗ d) ⊗ d) ≺ (a ⊗ a) ⊗ (c ⊗ c) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (le_of_lt hDdd_pos))
                   (mul_lt_mul_of_pos_left h2 (OrdField.mul_pos _ _ ha ha))
  rw [← hbd_sq, ← hac_sq] at hmul_sq
  have hbd_lt_ac : (Δ ⊗ b) ⊗ d ≺ a ⊗ c :=
    lt_of_sq_lt (le_of_lt (OrdField.mul_pos _ _ ha hc)) hmul_sq
  have hL : (Δ ⊗ (b ⊞ d)) ⊗ (b ⊞ d) =
      (((Δ ⊗ b) ⊗ b) ⊞ ((Δ ⊗ d) ⊗ d)) ⊞ (((Δ ⊗ b) ⊗ d) ⊞ ((Δ ⊗ b) ⊗ d)) := by
    rw [OrdField.left_distrib (Δ ⊗ (b ⊞ d)) b d, OrdField.left_distrib Δ b d, right_distrib, right_distrib]
    have hcomm : (Δ ⊗ d) ⊗ b = (Δ ⊗ b) ⊗ d := by
      rw [OrdField.mul_assoc, OrdField.mul_comm d b, ← OrdField.mul_assoc]
    rw [hcomm]
    calc OrdField.add (OrdField.add _ _) (OrdField.add _ _)
        = OrdField.add _ (OrdField.add _ (OrdField.add _ _)) := OrdField.add_assoc _ _ _
      _ = OrdField.add _ (OrdField.add ((Δ ⊗ d) ⊗ d) (OrdField.add _ _)) := by
            rw [← OrdField.add_assoc ((Δ ⊗ b) ⊗ d), OrdField.add_comm (OrdField.add _ _) ((Δ ⊗ d) ⊗ d)]
      _ = OrdField.add (OrdField.add _ _) (OrdField.add _ _) := (OrdField.add_assoc _ _ _).symm
  have hR : (a ⊞ c) ⊗ (a ⊞ c) = ((a ⊗ a) ⊞ (c ⊗ c)) ⊞ ((a ⊗ c) ⊞ (a ⊗ c)) := by
    rw [right_distrib, OrdField.left_distrib, OrdField.left_distrib, OrdField.mul_comm c a]
    calc OrdField.add (OrdField.add _ _) (OrdField.add _ _)
        = OrdField.add _ (OrdField.add _ (OrdField.add _ _)) := OrdField.add_assoc _ _ _
      _ = OrdField.add _ (OrdField.add (c ⊗ c) (OrdField.add _ _)) := by
            rw [← OrdField.add_assoc (a ⊗ c), OrdField.add_comm (OrdField.add _ _) (c ⊗ c)]
      _ = OrdField.add (OrdField.add _ _) (OrdField.add _ _) := (OrdField.add_assoc _ _ _).symm
  rw [hL, hR]
  exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt h1 h2)
    (le_of_lt (add_lt_add_of_lt_of_le hbd_lt_ac (le_of_lt hbd_lt_ac)))

private theorem quad_cauchy_rev_le_lt {Δ a b c d : F} (hΔ : fzero ≺ Δ)
    (_ha : fzero ≺ a) (hb : fzero ≺ b) (hc : fzero ≺ c) (hd : fzero ≺ d)
    (h1 : a ⊗ a ≼ (Δ ⊗ b) ⊗ b) (h2 : c ⊗ c ≺ (Δ ⊗ d) ⊗ d) :
    (a ⊞ c) ⊗ (a ⊞ c) ≺ (Δ ⊗ (b ⊞ d)) ⊗ (b ⊞ d) := by
  have hbd_sq : ((Δ ⊗ b) ⊗ d) ⊗ ((Δ ⊗ b) ⊗ d) = ((Δ ⊗ b) ⊗ b) ⊗ ((Δ ⊗ d) ⊗ d) := by
    calc OrdField.mul (OrdField.mul (OrdField.mul Δ b) d) (OrdField.mul (OrdField.mul Δ b) d)
        = OrdField.mul (OrdField.mul Δ b) (OrdField.mul d (OrdField.mul (OrdField.mul Δ b) d)) := OrdField.mul_assoc _ _ _
      _ = OrdField.mul (OrdField.mul Δ b) (OrdField.mul (OrdField.mul Δ b) (OrdField.mul d d)) := by
            rw [← OrdField.mul_assoc d, OrdField.mul_comm d (OrdField.mul Δ b), OrdField.mul_assoc (OrdField.mul Δ b)]
      _ = OrdField.mul (OrdField.mul Δ b) (OrdField.mul b (OrdField.mul Δ (OrdField.mul d d))) := by
            congr 1; rw [OrdField.mul_comm Δ b, OrdField.mul_assoc b Δ]
      _ = OrdField.mul (OrdField.mul (OrdField.mul Δ b) b) (OrdField.mul (OrdField.mul Δ d) d) := by
            rw [← OrdField.mul_assoc (OrdField.mul Δ b) b, ← OrdField.mul_assoc Δ d d]
  have hac_sq : (a ⊗ c) ⊗ (a ⊗ c) = (a ⊗ a) ⊗ (c ⊗ c) := by
    calc OrdField.mul (OrdField.mul a c) (OrdField.mul a c)
        = OrdField.mul a (OrdField.mul c (OrdField.mul a c)) := OrdField.mul_assoc _ _ _
      _ = OrdField.mul a (OrdField.mul a (OrdField.mul c c)) := by
            rw [← OrdField.mul_assoc c, OrdField.mul_comm c a, OrdField.mul_assoc a]
      _ = OrdField.mul (OrdField.mul a a) (OrdField.mul c c) := (OrdField.mul_assoc _ _ _).symm
  have hDbb_pos : fzero ≺ (Δ ⊗ b) ⊗ b := OrdField.mul_pos _ _ (OrdField.mul_pos _ _ hΔ hb) hb
  have hDbd_pos : fzero ≺ (Δ ⊗ b) ⊗ d := OrdField.mul_pos _ _ (OrdField.mul_pos _ _ hΔ hb) hd
  have hmul_sq : (a ⊗ a) ⊗ (c ⊗ c) ≺ ((Δ ⊗ b) ⊗ b) ⊗ ((Δ ⊗ d) ⊗ d) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (le_of_lt (OrdField.mul_pos _ _ hc hc)))
                   (mul_lt_mul_of_pos_left h2 hDbb_pos)
  rw [← hbd_sq, ← hac_sq] at hmul_sq
  have hac_lt_bd : a ⊗ c ≺ (Δ ⊗ b) ⊗ d := lt_of_sq_lt (le_of_lt hDbd_pos) hmul_sq
  have hL : (Δ ⊗ (b ⊞ d)) ⊗ (b ⊞ d) =
      (((Δ ⊗ b) ⊗ b) ⊞ ((Δ ⊗ d) ⊗ d)) ⊞ (((Δ ⊗ b) ⊗ d) ⊞ ((Δ ⊗ b) ⊗ d)) := by
    rw [OrdField.left_distrib (Δ ⊗ (b ⊞ d)) b d, OrdField.left_distrib Δ b d, right_distrib, right_distrib]
    have hcomm : (Δ ⊗ d) ⊗ b = (Δ ⊗ b) ⊗ d := by
      rw [OrdField.mul_assoc, OrdField.mul_comm d b, ← OrdField.mul_assoc]
    rw [hcomm]
    calc OrdField.add (OrdField.add _ _) (OrdField.add _ _)
        = OrdField.add _ (OrdField.add _ (OrdField.add _ _)) := OrdField.add_assoc _ _ _
      _ = OrdField.add _ (OrdField.add ((Δ ⊗ d) ⊗ d) (OrdField.add _ _)) := by
            rw [← OrdField.add_assoc ((Δ ⊗ b) ⊗ d), OrdField.add_comm (OrdField.add _ _) ((Δ ⊗ d) ⊗ d)]
      _ = OrdField.add (OrdField.add _ _) (OrdField.add _ _) := (OrdField.add_assoc _ _ _).symm
  have hR : (a ⊞ c) ⊗ (a ⊞ c) = ((a ⊗ a) ⊞ (c ⊗ c)) ⊞ ((a ⊗ c) ⊞ (a ⊗ c)) := by
    rw [right_distrib, OrdField.left_distrib, OrdField.left_distrib, OrdField.mul_comm c a]
    calc OrdField.add (OrdField.add _ _) (OrdField.add _ _)
        = OrdField.add _ (OrdField.add _ (OrdField.add _ _)) := OrdField.add_assoc _ _ _
      _ = OrdField.add _ (OrdField.add (c ⊗ c) (OrdField.add _ _)) := by
            rw [← OrdField.add_assoc (a ⊗ c), OrdField.add_comm (OrdField.add _ _) (c ⊗ c)]
      _ = OrdField.add (OrdField.add _ _) (OrdField.add _ _) := (OrdField.add_assoc _ _ _).symm
  rw [hL, hR]
  exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt h1 h2)
    (le_of_lt (add_lt_add_of_lt_of_le hac_lt_bd (le_of_lt hac_lt_bd)))

private theorem qpos_add_nonneg {Δ : F} (hΔ : fzero ≺ Δ)
    {x : QuadExt F Δ} (hx : qpos x) {a b : F} (ha : fzero ≼ a) (hb : fzero ≼ b) :
    qpos (⟨x.re ⊞ a, x.im ⊞ b⟩ : QuadExt F Δ) := by
  rcases hx with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi, hsq⟩ | ⟨hr, hi, hsq⟩
  · exact Or.inl ⟨lt_of_lt_of_le hr (by have := add_le_add_left ha x.re; rwa [add_zero] at this),
                  add_nonneg hi hb⟩
  · exact Or.inr (Or.inl ⟨add_nonneg hr ha,
                  lt_of_lt_of_le hi (by have := add_le_add_left hb x.im; rwa [add_zero] at this)⟩)
  · have hr' : fzero ≺ x.re ⊞ a :=
      lt_of_lt_of_le hr (by have := add_le_add_left ha x.re; rwa [add_zero] at this)
    by_cases hi' : x.im ⊞ b ≺ fzero
    · refine Or.inr (Or.inr (Or.inl ⟨hr', hi', ?_⟩))
      have hle_im : ⊝(x.im ⊞ b) ≼ ⊝x.im := by
        rw [neg_add_rev]; have := add_le_add_left (neg_le_neg hb) (⊝x.im); rwa [neg_zero, add_zero] at this
      have h1 : (Δ ⊗ (x.im ⊞ b)) ⊗ (x.im ⊞ b) ≼ (Δ ⊗ x.im) ⊗ x.im := by
        have hp : fzero ≼ ⊝(x.im ⊞ b) := le_of_lt (neg_pos_of_neg hi')
        have hsq_le := le_trans (mul_le_mul_of_nonneg_left hle_im hp)
                                (mul_le_mul_of_nonneg_right hle_im (le_trans hp hle_im))
        rw [neg_mul_neg, neg_mul_neg] at hsq_le
        have := mul_le_mul_of_nonneg_left hsq_le (le_of_lt hΔ)
        rwa [← OrdField.mul_assoc, ← OrdField.mul_assoc] at this
      have h2 : x.re ⊗ x.re ≼ (x.re ⊞ a) ⊗ (x.re ⊞ a) := by
        have hle_re : x.re ≼ x.re ⊞ a := by have := add_le_add_left ha x.re; rwa [add_zero] at this
        exact le_trans (mul_le_mul_of_nonneg_left hle_re (le_of_lt hr))
                       (mul_le_mul_of_nonneg_right hle_re (le_of_lt hr'))
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hsq h2)
    · exact Or.inl ⟨hr', le_of_not_gt hi'⟩
  · have hi' : fzero ≺ x.im ⊞ b :=
      lt_of_lt_of_le hi (by have := add_le_add_left hb x.im; rwa [add_zero] at this)
    by_cases hr' : x.re ⊞ a ≺ fzero
    · refine Or.inr (Or.inr (Or.inr ⟨hr', hi', ?_⟩))
      have hle_re : ⊝(x.re ⊞ a) ≼ ⊝x.re := by
        rw [neg_add_rev]; have := add_le_add_left (neg_le_neg ha) (⊝x.re); rwa [neg_zero, add_zero] at this
      have h1 : (x.re ⊞ a) ⊗ (x.re ⊞ a) ≼ x.re ⊗ x.re := by
        have hp : fzero ≼ ⊝(x.re ⊞ a) := le_of_lt (neg_pos_of_neg hr')
        have hsq_le := le_trans (mul_le_mul_of_nonneg_left hle_re hp)
                                (mul_le_mul_of_nonneg_right hle_re (le_trans hp hle_re))
        rwa [neg_mul_neg, neg_mul_neg] at hsq_le
      have h2 : (Δ ⊗ x.im) ⊗ x.im ≼ (Δ ⊗ (x.im ⊞ b)) ⊗ (x.im ⊞ b) := by
        have hle_im : x.im ≼ x.im ⊞ b := by have := add_le_add_left hb x.im; rwa [add_zero] at this
        have hsq_le := le_trans (mul_le_mul_of_nonneg_left hle_im (le_of_lt hi))
                                (mul_le_mul_of_nonneg_right hle_im (le_of_lt hi'))
        have := mul_le_mul_of_nonneg_left hsq_le (le_of_lt hΔ)
        rwa [← OrdField.mul_assoc, ← OrdField.mul_assoc] at this
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hsq h2)
    · exact Or.inr (Or.inl ⟨le_of_not_gt hr', hi'⟩)

private theorem qpos_add_branch34 {Δ : F} (hΔ : fzero ≺ Δ) {x y : QuadExt F Δ}
    (hxr : fzero ≺ x.re) (hxi : x.im ≺ fzero) (hxsq : (Δ ⊗ x.im) ⊗ x.im ≺ x.re ⊗ x.re)
    (hyr : y.re ≺ fzero) (hyi : fzero ≺ y.im) (hysq : y.re ⊗ y.re ≺ (Δ ⊗ y.im) ⊗ y.im) :
    qpos (qadd x y) := by
  rcases OrdField.lt_trichotomy fzero (x.re ⊞ y.re) with hsrp | hsrz | hsrn
  · rcases OrdField.lt_trichotomy fzero (x.im ⊞ y.im) with hsip | hsiz | hsin
    · exact Or.inl ⟨hsrp, le_of_lt hsip⟩
    · exact Or.inl ⟨hsrp, Or.inr hsiz⟩
    · refine Or.inr (Or.inr (Or.inl ⟨hsrp, hsin, lt_of_not_ge fun hge => ?_⟩))
      have h1 : (x.re ⊞ y.re) ⊗ (x.re ⊞ y.re) ≼ (Δ ⊗ (⊝(x.im ⊞ y.im))) ⊗ (⊝(x.im ⊞ y.im)) := by
        rw [OrdField.mul_assoc, neg_mul_neg, ← OrdField.mul_assoc]; exact hge
      have h2 : (⊝y.re) ⊗ (⊝y.re) ≺ (Δ ⊗ y.im) ⊗ y.im := by rw [neg_mul_neg]; exact hysq
      have hsum_re : (x.re ⊞ y.re) ⊞ (⊝y.re) = x.re := add_sub_cancel x.re y.re
      have hsum_im : (⊝(x.im ⊞ y.im)) ⊞ y.im = ⊝x.im := by
        rw [neg_add_rev, OrdField.add_assoc, neg_add, add_zero]
      have hcontra := quad_cauchy_rev_le_lt hΔ hsrp (neg_pos_of_neg hsin) (neg_pos_of_neg hyr) hyi h1 h2
      rw [hsum_re, hsum_im, OrdField.mul_assoc, neg_mul_neg, ← OrdField.mul_assoc] at hcontra
      exact lt_asymm hxsq hcontra
  · have hre_eq : x.re = ⊝y.re := neg_eq_of_add_eq_zero (by rw [OrdField.add_comm]; exact hsrz.symm)
    have hDsq : (Δ ⊗ (⊝x.im)) ⊗ (⊝x.im) ≺ (Δ ⊗ y.im) ⊗ y.im := by
      rw [OrdField.mul_assoc, neg_mul_neg, ← OrdField.mul_assoc]
      have h1 : x.re ⊗ x.re = y.re ⊗ y.re := by rw [hre_eq, neg_mul_neg]
      exact OrdField.lt_trans _ (x.re ⊗ x.re) _ hxsq (h1 ▸ hysq)
    rw [OrdField.mul_assoc, OrdField.mul_assoc] at hDsq
    have him_lt := lt_of_sq_lt (le_of_lt hyi) (lt_of_mul_lt_mul_left hDsq hΔ)
    have hsum_pos : fzero ≺ x.im ⊞ y.im := by
      have := add_lt_add_right him_lt x.im; rwa [neg_add, OrdField.add_comm y.im x.im] at this
    exact Or.inr (Or.inl ⟨Or.inr hsrz, hsum_pos⟩)
  · have hre_lt : x.re ≺ ⊝y.re := by
      have := add_lt_add_right hsrn (⊝y.re); rwa [add_sub_cancel, OrdField.zero_add] at this
    have hDsq : (Δ ⊗ (⊝x.im)) ⊗ (⊝x.im) ≺ (Δ ⊗ y.im) ⊗ y.im := by
      rw [OrdField.mul_assoc, neg_mul_neg, ← OrdField.mul_assoc]
      have hsq1 : x.re ⊗ x.re ≺ y.re ⊗ y.re := by
        have := sq_lt_of_pos_le (le_of_lt hxr) hre_lt; rwa [neg_mul_neg] at this
      exact OrdField.lt_trans _ (x.re ⊗ x.re) _ hxsq (OrdField.lt_trans _ (y.re ⊗ y.re) _ hsq1 hysq)
    rw [OrdField.mul_assoc, OrdField.mul_assoc] at hDsq
    have him_lt := lt_of_sq_lt (le_of_lt hyi) (lt_of_mul_lt_mul_left hDsq hΔ)
    have hsip : fzero ≺ x.im ⊞ y.im := by
      have := add_lt_add_right him_lt x.im; rwa [neg_add, OrdField.add_comm y.im x.im] at this
    refine Or.inr (Or.inr (Or.inr ⟨hsrn, hsip, lt_of_not_ge fun hge => ?_⟩))
    have hsum_re : (⊝(x.re ⊞ y.re)) ⊞ x.re = ⊝y.re := by
      rw [OrdField.add_comm, neg_add_rev, ← OrdField.add_assoc, OrdField.add_neg, OrdField.zero_add]
    have hsum_im : (x.im ⊞ y.im) ⊞ (⊝x.im) = y.im := by
      rw [OrdField.add_comm, ← OrdField.add_assoc, neg_add, OrdField.zero_add]
    have h1 : (Δ ⊗ (x.im ⊞ y.im)) ⊗ (x.im ⊞ y.im) ≼ (⊝(x.re ⊞ y.re)) ⊗ (⊝(x.re ⊞ y.re)) := by
      rw [neg_mul_neg]; exact hge
    have h2 : (Δ ⊗ (⊝x.im)) ⊗ (⊝x.im) ≺ x.re ⊗ x.re := by rw [OrdField.mul_assoc, neg_mul_neg, ← OrdField.mul_assoc]; exact hxsq
    have hcontra := quad_cauchy_le_lt hΔ (neg_pos_of_neg hsrn) hsip hxr (neg_pos_of_neg hxi) h1 h2
    rw [hsum_re, hsum_im, neg_mul_neg] at hcontra
    exact lt_asymm hysq hcontra


theorem qpos_add {Δ : F} (hΔ : fzero ≺ Δ) {x y : QuadExt F Δ}
    (hx : qpos x) (hy : qpos y) : qpos (qadd x y) := by
  rcases hx with ⟨hxr, hxi⟩ | ⟨hxr, hxi⟩ | ⟨hxr, hxi, hxsq⟩ | ⟨hxr, hxi, hxsq⟩
  · have := qpos_add_nonneg hΔ hy (le_of_lt hxr) hxi
    simpa [qadd, OrdField.add_comm] using this
  · have := qpos_add_nonneg hΔ hy hxr (le_of_lt hxi)
    simpa [qadd, OrdField.add_comm] using this
  · rcases hy with ⟨hyr, hyi⟩ | ⟨hyr, hyi⟩ | ⟨hyr, hyi, hysq⟩ | ⟨hyr, hyi, hysq⟩
    · exact qpos_add_nonneg hΔ (Or.inr (Or.inr (Or.inl ⟨hxr, hxi, hxsq⟩))) (le_of_lt hyr) hyi
    · exact qpos_add_nonneg hΔ (Or.inr (Or.inr (Or.inl ⟨hxr, hxi, hxsq⟩))) hyr (le_of_lt hyi)
    · refine Or.inr (Or.inr (Or.inl ⟨add_pos hxr hyr, ?_, ?_⟩))
      · have h := add_lt_add_of_lt_of_le hxi (le_of_lt hyi); rwa [add_zero] at h
      · have hxsq' : (Δ ⊗ (⊝x.im)) ⊗ (⊝x.im) ≼ x.re ⊗ x.re := by rw [OrdField.mul_assoc, neg_mul_neg, ← OrdField.mul_assoc]; exact le_of_lt hxsq
        have hysq' : (Δ ⊗ (⊝y.im)) ⊗ (⊝y.im) ≺ y.re ⊗ y.re := by rw [OrdField.mul_assoc, neg_mul_neg, ← OrdField.mul_assoc]; exact hysq
        have hc := quad_cauchy_le_lt hΔ hxr (neg_pos_of_neg hxi) hyr (neg_pos_of_neg hyi) hxsq' hysq'
        rw [← neg_add_rev, OrdField.mul_assoc, neg_mul_neg, ← OrdField.mul_assoc] at hc; exact hc
    · exact qpos_add_branch34 hΔ hxr hxi hxsq hyr hyi hysq
  · rcases hy with ⟨hyr, hyi⟩ | ⟨hyr, hyi⟩ | ⟨hyr, hyi, hysq⟩ | ⟨hyr, hyi, hysq⟩
    · exact qpos_add_nonneg hΔ (Or.inr (Or.inr (Or.inr ⟨hxr, hxi, hxsq⟩))) (le_of_lt hyr) hyi
    · exact qpos_add_nonneg hΔ (Or.inr (Or.inr (Or.inr ⟨hxr, hxi, hxsq⟩))) hyr (le_of_lt hyi)
    · rw [qadd_comm]
      exact qpos_add_branch34 hΔ hyr hyi hysq hxr hxi hxsq
    · refine Or.inr (Or.inr (Or.inr ⟨?_, add_pos hxi hyi, ?_⟩))
      · have h := add_lt_add_of_lt_of_le hxr (le_of_lt hyr); rwa [add_zero] at h
      · have hxsq' : (⊝x.re) ⊗ (⊝x.re) ≼ (Δ ⊗ x.im) ⊗ x.im := by rw [neg_mul_neg]; exact le_of_lt hxsq
        have hysq' : (⊝y.re) ⊗ (⊝y.re) ≺ (Δ ⊗ y.im) ⊗ y.im := by rw [neg_mul_neg]; exact hysq
        have hc := quad_cauchy_rev_le_lt hΔ (neg_pos_of_neg hxr) hxi (neg_pos_of_neg hyr) hyi hxsq' hysq'
        rw [← neg_add_rev, neg_mul_neg] at hc; exact hc

private theorem qpos_mul_scalar {Δ : F} (_hΔ : fzero ≺ Δ) {k : F} (hk : fzero ≺ k)
    {x : QuadExt F Δ} (hx : qpos x) : qpos (⟨k ⊗ x.re, k ⊗ x.im⟩ : QuadExt F Δ) := by
  have hk2 : fzero ≺ k ⊗ k := OrdField.mul_pos k k hk hk
  have hre_sq : (k ⊗ x.re) ⊗ (k ⊗ x.re) = (k ⊗ k) ⊗ (x.re ⊗ x.re) := by
    calc OrdField.mul (OrdField.mul k x.re) (OrdField.mul k x.re)
        = OrdField.mul k (OrdField.mul x.re (OrdField.mul k x.re)) := OrdField.mul_assoc _ _ _
      _ = OrdField.mul k (OrdField.mul k (OrdField.mul x.re x.re)) := by
            rw [← OrdField.mul_assoc x.re, OrdField.mul_comm x.re k, OrdField.mul_assoc k]
      _ = OrdField.mul (OrdField.mul k k) (OrdField.mul x.re x.re) := (OrdField.mul_assoc _ _ _).symm
  have him_sq : (Δ ⊗ (k ⊗ x.im)) ⊗ (k ⊗ x.im) = (k ⊗ k) ⊗ ((Δ ⊗ x.im) ⊗ x.im) := by
    calc OrdField.mul (OrdField.mul Δ (OrdField.mul k x.im)) (OrdField.mul k x.im)
        = OrdField.mul (OrdField.mul k (OrdField.mul Δ x.im)) (OrdField.mul k x.im) := by
            rw [← OrdField.mul_assoc Δ k x.im, OrdField.mul_comm Δ k, OrdField.mul_assoc k Δ x.im]
      _ = OrdField.mul k (OrdField.mul (OrdField.mul Δ x.im) (OrdField.mul k x.im)) := OrdField.mul_assoc _ _ _
      _ = OrdField.mul k (OrdField.mul k (OrdField.mul (OrdField.mul Δ x.im) x.im)) := by
            rw [← OrdField.mul_assoc (OrdField.mul Δ x.im), OrdField.mul_comm (OrdField.mul Δ x.im) k,
                OrdField.mul_assoc k (OrdField.mul Δ x.im)]
      _ = OrdField.mul (OrdField.mul k k) (OrdField.mul (OrdField.mul Δ x.im) x.im) := (OrdField.mul_assoc _ _ _).symm
  rcases hx with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi, hsq⟩ | ⟨hr, hi, hsq⟩
  · exact Or.inl ⟨OrdField.mul_pos k x.re hk hr, mul_nonneg (le_of_lt hk) hi⟩
  · exact Or.inr (Or.inl ⟨mul_nonneg (le_of_lt hk) hr, OrdField.mul_pos k x.im hk hi⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨OrdField.mul_pos k x.re hk hr, ?_, ?_⟩))
    · have := OrdField.mul_pos k (⊝x.im) hk (neg_pos_of_neg hi)
      rw [mul_neg] at this; have := neg_lt_neg this; rwa [neg_zero, neg_neg] at this
    · rw [hre_sq, him_sq]; exact mul_lt_mul_of_pos_left hsq hk2
  · refine Or.inr (Or.inr (Or.inr ⟨?_, OrdField.mul_pos k x.im hk hi, ?_⟩))
    · have := OrdField.mul_pos k (⊝x.re) hk (neg_pos_of_neg hr)
      rw [mul_neg] at this; have := neg_lt_neg this; rwa [neg_zero, neg_neg] at this
    · rw [hre_sq, him_sq]; exact mul_lt_mul_of_pos_left hsq hk2

private theorem qpos_mul_sqrt {Δ : F} (hΔ : fzero ≺ Δ) {x : QuadExt F Δ} (hx : qpos x) :
    qpos (⟨Δ ⊗ x.im, x.re⟩ : QuadExt F Δ) := by
  have hsq_eq : (Δ ⊗ x.im) ⊗ (Δ ⊗ x.im) = Δ ⊗ ((Δ ⊗ x.im) ⊗ x.im) := by
    calc OrdField.mul (OrdField.mul Δ x.im) (OrdField.mul Δ x.im)
        = OrdField.mul Δ (OrdField.mul x.im (OrdField.mul Δ x.im)) := OrdField.mul_assoc _ _ _
      _ = OrdField.mul Δ (OrdField.mul (OrdField.mul Δ x.im) x.im) := by
            rw [← OrdField.mul_assoc x.im, OrdField.mul_comm x.im Δ]
  have hre_eq : (Δ ⊗ x.re) ⊗ x.re = Δ ⊗ (x.re ⊗ x.re) := OrdField.mul_assoc _ _ _
  rcases hx with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi, hsq⟩ | ⟨hr, hi, hsq⟩
  · exact Or.inr (Or.inl ⟨mul_nonneg (le_of_lt hΔ) hi, hr⟩)
  · exact Or.inl ⟨OrdField.mul_pos Δ x.im hΔ hi, hr⟩
  · refine Or.inr (Or.inr (Or.inr ⟨?_, hr, ?_⟩))
    · have := OrdField.mul_pos Δ (⊝x.im) hΔ (neg_pos_of_neg hi)
      rw [mul_neg] at this; have := neg_lt_neg this; rwa [neg_zero, neg_neg] at this
    · rw [hsq_eq, hre_eq]; exact mul_lt_mul_of_pos_left hsq hΔ
  · refine Or.inr (Or.inr (Or.inl ⟨OrdField.mul_pos Δ x.im hΔ hi, hr, ?_⟩))
    · rw [hsq_eq, hre_eq]; exact mul_lt_mul_of_pos_left hsq hΔ

private theorem qpos_mul_nonneg_coords {Δ : F} (hΔ : fzero ≺ Δ)
    {a b : F} (ha : fzero ≼ a) (hb : fzero ≼ b) (hpos : fzero ≺ a ∨ fzero ≺ b)
    {y : QuadExt F Δ} (hy : qpos y) : qpos (qmul ⟨a, b⟩ y) := by
  cases ha with
  | inl hap =>
    cases hb with
    | inl hbp =>
      have h1 := qpos_mul_scalar hΔ hap hy
      have h2 := qpos_mul_scalar hΔ hbp (qpos_mul_sqrt hΔ hy)
      have heq : qmul ⟨a, b⟩ y = qadd ⟨a ⊗ y.re, a ⊗ y.im⟩ ⟨b ⊗ (Δ ⊗ y.im), b ⊗ y.re⟩ := by
        unfold qmul qadd; congr 1; congr 1
        rw [← OrdField.mul_assoc b Δ y.im, OrdField.mul_comm b Δ]
      rw [heq]; exact qpos_add hΔ h1 h2
    | inr hbz =>
      have heq : qmul ⟨a, b⟩ y = ⟨a ⊗ y.re, a ⊗ y.im⟩ := by
        unfold qmul; rw [← hbz, mul_zero, zero_mul, zero_mul, add_zero, add_zero]
      rw [heq]; exact qpos_mul_scalar hΔ hap hy
  | inr haz =>
    have hbp : fzero ≺ b := by
      cases hpos with
      | inl hap => exact False.elim (OrdField.lt_irrefl fzero (by rw [← haz] at hap; exact hap))
      | inr hbp => exact hbp
    have heq : qmul ⟨a, b⟩ y = ⟨b ⊗ (Δ ⊗ y.im), b ⊗ y.re⟩ := by
      unfold qmul; rw [← haz, zero_mul, zero_mul, OrdField.zero_add, OrdField.zero_add]
      congr 1; rw [← OrdField.mul_assoc b Δ y.im, OrdField.mul_comm b Δ]
    rw [heq]; exact qpos_mul_scalar hΔ hbp (qpos_mul_sqrt hΔ hy)

private theorem qmul_neg_right {Δ : F} (x y : QuadExt F Δ) : qmul x (qneg y) = qneg (qmul x y) := by
  unfold qmul qneg
  refine QuadExt.mk_eq ?_ ?_
  · rw [mul_neg, mul_neg, neg_add_rev]
  · rw [mul_neg, mul_neg, neg_add_rev]

private theorem qmul_zero_right {Δ : F} (x : QuadExt F Δ) : qmul x (qzero Δ) = qzero Δ := by
  unfold qmul qzero
  refine QuadExt.mk_eq ?_ ?_ <;> rw [mul_zero, mul_zero, add_zero]

theorem qpos_mul {Δ : F} (hΔ : fzero ≺ Δ) (hnsq : ∀ r : F, r ⊗ r ≠ Δ)
    {x y : QuadExt F Δ} (hx : qpos x) (hy : qpos y) : qpos (qmul x y) := by
  rcases hx with ⟨hxr, hxi⟩ | ⟨hxr, hxi⟩ | ⟨hxr, hxi, hxsq⟩ | ⟨hxr, hxi, hxsq⟩
  · exact qpos_mul_nonneg_coords hΔ (le_of_lt hxr) hxi (Or.inl hxr) hy
  · exact qpos_mul_nonneg_coords hΔ hxr (le_of_lt hxi) (Or.inr hxi) hy
  · have hbar_x : qmul (⟨x.re, ⊝x.im⟩ : QuadExt F Δ) x = ⟨qnorm x, fzero⟩ := by
      unfold qmul qnorm
      refine QuadExt.mk_eq ?_ ?_
      · rw [mul_neg, neg_mul]
      · rw [neg_mul, OrdField.mul_comm x.im x.re, OrdField.add_neg]
    have hprod_pos : qpos (qmul ⟨x.re, ⊝x.im⟩ (qmul x y)) := by
      rw [← qmul_assoc, hbar_x]
      have heq : qmul ⟨qnorm x, fzero⟩ y = ⟨qnorm x ⊗ y.re, qnorm x ⊗ y.im⟩ := by
        unfold qmul; rw [mul_zero, zero_mul, zero_mul, add_zero, add_zero]
      rw [heq]; exact qpos_mul_scalar hΔ (sub_pos.mpr hxsq) hy
    rcases qpos_trichotomy hnsq (qmul x y) with hp | hz | hn
    · exact hp
    · rw [hz, qmul_zero_right] at hprod_pos; exact False.elim (qpos_not_zero hprod_pos)
    · have hneg_pos := qpos_mul_nonneg_coords hΔ (le_of_lt hxr) (le_of_lt (neg_pos_of_neg hxi)) (Or.inl hxr) hn
      rw [qmul_neg_right] at hneg_pos
      exact False.elim (qpos_not_neg hprod_pos hneg_pos)
  · have hbar_x : qmul (⟨⊝x.re, x.im⟩ : QuadExt F Δ) x = ⟨⊝(qnorm x), fzero⟩ := by
      unfold qmul qnorm
      refine QuadExt.mk_eq ?_ ?_
      · rw [neg_sub, neg_mul]; rw [OrdField.add_comm]
      · rw [neg_mul, OrdField.mul_comm x.im x.re, neg_add]
    have hprod_pos : qpos (qmul ⟨⊝x.re, x.im⟩ (qmul x y)) := by
      rw [← qmul_assoc, hbar_x]
      have heq : qmul ⟨⊝(qnorm x), fzero⟩ y = ⟨(⊝(qnorm x)) ⊗ y.re, (⊝(qnorm x)) ⊗ y.im⟩ := by
        unfold qmul; rw [mul_zero, zero_mul, zero_mul, add_zero, add_zero]
      rw [heq]
      have hnpos : fzero ≺ ⊝(qnorm x) := by unfold qnorm; rw [neg_sub]; exact sub_pos.mpr hxsq
      exact qpos_mul_scalar hΔ hnpos hy
    rcases qpos_trichotomy hnsq (qmul x y) with hp | hz | hn
    · exact hp
    · rw [hz, qmul_zero_right] at hprod_pos; exact False.elim (qpos_not_zero hprod_pos)
    · have hneg_pos := qpos_mul_nonneg_coords hΔ (le_of_lt (neg_pos_of_neg hxr)) (le_of_lt hxi) (Or.inr hxi) hn
      rw [qmul_neg_right] at hneg_pos
      exact False.elim (qpos_not_neg hprod_pos hneg_pos)

@[instance_reducible] def instOrdField (Δ : F) (hΔ : fzero ≺ Δ) (hnsq : ∀ r : F, r ⊗ r ≠ Δ) :
    OrdField (QuadExt F Δ) where
  zero := qzero Δ
  one := qone Δ
  add := qadd
  mul := qmul
  neg := qneg
  inv := qinv
  lt := qlt
  add_assoc := qadd_assoc
  add_comm := qadd_comm
  zero_add := qzero_add
  add_neg := qadd_neg
  mul_assoc := qmul_assoc
  mul_comm := qmul_comm
  one_mul := qone_mul
  left_distrib := qleft_distrib
  zero_ne_one := fun h => OrdField.zero_ne_one (congrArg QuadExt.re h)
  mul_inv_cancel := qmul_inv_cancel hnsq
  lt_irrefl := fun a h => by unfold qlt qsub at h; rw [qadd_neg] at h; exact qpos_not_zero h
  lt_trans := fun a b c h1 h2 => by
    unfold qlt qsub at *
    have hsum : qadd (qadd c (qneg b)) (qadd b (qneg a)) = qadd c (qneg a) := by
      rw [qadd_assoc, ← qadd_assoc (qneg b) b, qadd_comm (qneg b) b, qadd_neg, qzero_add]
    rw [← hsum]; exact qpos_add hΔ h2 h1
  lt_trichotomy := fun a b => by
    unfold qlt qsub
    rcases qpos_trichotomy hnsq (qadd b (qneg a)) with hp | hz | hn
    · exact Or.inl hp
    · apply Or.inr; apply Or.inl
      have h1 := congrArg (fun z => qadd z a) hz
      rw [qadd_assoc, qadd_comm (qneg a) a, qadd_neg, qadd_comm b (qzero Δ), qzero_add, qzero_add] at h1
      exact h1.symm
    · apply Or.inr; apply Or.inr
      have hneg : qneg (qadd b (qneg a)) = qadd a (qneg b) := by
        unfold qneg qadd; exact QuadExt.mk_eq (by rw [neg_add_rev, neg_neg, OrdField.add_comm])
                                                    (by rw [neg_add_rev, neg_neg, OrdField.add_comm])
      rwa [hneg] at hn
  add_lt_add_left := fun a b c h => by
    unfold qlt qsub at *
    have hcancel : ∀ x y z : F, (z ⊞ y) ⊞ ⊝(z ⊞ x) = y ⊞ (⊝x) := fun x y z => by
      rw [neg_add_rev]
      calc OrdField.add (OrdField.add z y) (OrdField.add (OrdField.neg z) (OrdField.neg x))
          = OrdField.add z (OrdField.add y (OrdField.add (OrdField.neg z) (OrdField.neg x))) := OrdField.add_assoc _ _ _
        _ = OrdField.add z (OrdField.add (OrdField.neg z) (OrdField.add y (OrdField.neg x))) := by
              rw [← OrdField.add_assoc y, OrdField.add_comm y (OrdField.neg z), OrdField.add_assoc]
        _ = OrdField.add (OrdField.add z (OrdField.neg z)) (OrdField.add y (OrdField.neg x)) := (OrdField.add_assoc _ _ _).symm
        _ = OrdField.add y (OrdField.neg x) := by rw [OrdField.add_neg, OrdField.zero_add]
    have heq : qadd (qadd c b) (qneg (qadd c a)) = qadd b (qneg a) := by
      unfold qadd qneg; exact QuadExt.mk_eq (hcancel a.re b.re c.re) (hcancel a.im b.im c.im)
    rw [heq]; exact h
  mul_pos := fun a b ha hb => by
    unfold qlt qsub at *
    have h0 : ∀ z : QuadExt F Δ, qadd z (qneg (qzero Δ)) = z := fun z => by
      cases z; unfold qadd qneg qzero; exact QuadExt.mk_eq (by rw [neg_zero, add_zero]) (by rw [neg_zero, add_zero])
    rw [h0] at ha hb ⊢
    exact qpos_mul hΔ hnsq ha hb

end QuadExt

/-- Ordered-field embedding structure. -/
structure OrdFieldHom (F G : Type) [OrdField F] [OrdField G] where
  toFun : F → G
  map_zero : toFun fzero = fzero
  map_one : toFun fone = fone
  map_add : ∀ x y, toFun (x ⊞ y) = toFun x ⊞ toFun y
  map_mul : ∀ x y, toFun (x ⊗ y) = toFun x ⊗ toFun y
  map_neg : ∀ x, toFun (⊝x) = ⊝(toFun x)
  map_lt_iff : ∀ x y, toFun x ≺ toFun y ↔ x ≺ y

namespace OrdFieldHom

variable {F G : Type} [OrdField F] [OrdField G] (ι : OrdFieldHom F G)

theorem map_sub (x y : F) : ι.toFun (x ⊖ y) = ι.toFun x ⊖ ι.toFun y := by
  rw [ι.map_add, ι.map_neg]

theorem map_le_iff (x y : F) : ι.toFun x ≼ ι.toFun y ↔ x ≼ y := by
  constructor
  · intro h
    cases h with
    | inl hlt => exact Or.inl ((ι.map_lt_iff x y).mp hlt)
    | inr heq =>
      apply Or.inr
      rcases OrdField.lt_trichotomy x y with h1 | h2 | h3
      · exact False.elim (OrdField.lt_irrefl _ (heq ▸ (ι.map_lt_iff x y).mpr h1))
      · exact h2
      · exact False.elim (OrdField.lt_irrefl _ (heq ▸ (ι.map_lt_iff y x).mpr h3))
  · intro h
    cases h with
    | inl hlt => exact Or.inl ((ι.map_lt_iff x y).mpr hlt)
    | inr heq => exact Or.inr (congrArg ι.toFun heq)

theorem map_abs (x : F) : ι.toFun (absF x) = absF (ι.toFun x) := by
  by_cases hx : x ≺ fzero
  · have hgx : ι.toFun x ≺ fzero := by rw [← ι.map_zero]; exact (ι.map_lt_iff x fzero).mpr hx
    rw [absF_of_neg hx, absF_of_neg hgx, ι.map_neg]
  · have hnn : fzero ≼ x := le_of_not_gt hx
    have hgnn : fzero ≼ ι.toFun x := by rw [← ι.map_zero]; exact (ι.map_le_iff fzero x).mpr hnn
    rw [absF_of_nonneg hnn, absF_of_nonneg hgnn]

theorem map_ofNat (n : Nat) : ι.toFun (ofNatF n) = ofNatF n := by
  induction n with
  | zero => exact ι.map_zero
  | succ k ih => simp only [ofNatF]; rw [ι.map_add, ih, ι.map_one]

theorem map_ofInt (m : Int) : ι.toFun (ofIntF m) = ofIntF m := by
  cases m with
  | ofNat n => exact ι.map_ofNat n
  | negSucc k => simp only [ofIntF]; rw [ι.map_neg, ι.map_ofNat]

theorem map_two : ι.toFun ftwo = ftwo := by
  unfold ftwo; rw [ι.map_add, ι.map_one]

end OrdFieldHom

/-- Universal square-root extension: for any OrdField F and any Δ > 0 in F,
    there exists an OrdField G, an ordered-field embedding ι : F → G,
    and an element s : G with 0 < s and s * s = ι Δ. -/
theorem exists_sqrt_extension {F : Type} [OrdField F] {Δ : F} (hΔ : fzero ≺ Δ) :
    ∃ (G : Type) (_ : OrdField G) (ι : OrdFieldHom F G) (s : G),
      fzero ≺ s ∧ s ⊗ s = ι.toFun Δ := by
  by_cases hsq : ∃ r : F, r ⊗ r = Δ
  · rcases hsq with ⟨r, hr⟩
    refine ⟨F, inferInstance, ⟨id, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩, absF r, ?_, ?_⟩
    · have hr0 : r ≠ fzero := fun h => by rw [h, mul_zero] at hr; exact OrdField.lt_irrefl fzero (by rw [← hr] at hΔ; exact hΔ)
      rcases OrdField.lt_trichotomy r fzero with hlt | heq | hgt
      · rw [absF_of_neg hlt]; exact neg_pos_of_neg hlt
      · exact False.elim (hr0 heq)
      · rw [absF_of_nonneg (le_of_lt hgt)]; exact hgt
    · rw [← absF_mul, hr]; exact absF_of_nonneg (le_of_lt hΔ)
  · have hnsq : ∀ r : F, r ⊗ r ≠ Δ := fun r hr => hsq ⟨r, hr⟩
    let instG : OrdField (QuadExt F Δ) := QuadExt.instOrdField Δ hΔ hnsq
    let ι : @OrdFieldHom F (QuadExt F Δ) _ instG := {
      toFun := fun x => ⟨x, fzero⟩
      map_zero := rfl
      map_one := rfl
      map_add := fun x y => by
        change (⟨x ⊞ y, fzero⟩ : QuadExt F Δ) = ⟨x ⊞ y, fzero ⊞ fzero⟩
        rw [add_zero]
      map_mul := fun x y => by
        change (⟨x ⊗ y, fzero⟩ : QuadExt F Δ) = ⟨(x ⊗ y) ⊞ ((Δ ⊗ fzero) ⊗ fzero), (x ⊗ fzero) ⊞ (fzero ⊗ y)⟩
        simp only [mul_zero, zero_mul, add_zero]
      map_neg := fun x => by
        change (⟨⊝x, fzero⟩ : QuadExt F Δ) = ⟨⊝x, ⊝fzero⟩
        rw [neg_zero]
      map_lt_iff := fun x y => by
        change QuadExt.qpos ⟨y ⊞ ⊝x, fzero ⊞ ⊝fzero⟩ ↔ x ≺ y
        rw [neg_zero, add_zero]
        unfold QuadExt.qpos
        constructor
        · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩)
          · exact sub_pos.mp h
          · exact False.elim (OrdField.lt_irrefl fzero h)
          · exact sub_pos.mp h
          · exact False.elim (OrdField.lt_irrefl fzero h)
        · intro h; exact Or.inl ⟨sub_pos.mpr h, le_refl fzero⟩
    }
    refine ⟨QuadExt F Δ, instG, ι, ⟨fzero, fone⟩, ?_, ?_⟩
    · change QuadExt.qpos ⟨fzero ⊞ ⊝fzero, fone ⊞ ⊝fzero⟩
      rw [neg_zero, add_zero, add_zero]
      exact Or.inr (Or.inl ⟨le_refl fzero, zero_lt_one⟩)
    · change QuadExt.qmul ⟨fzero, fone⟩ ⟨fzero, fone⟩ = ⟨Δ, fzero⟩
      unfold QuadExt.qmul
      refine QuadExt.mk_eq ?_ ?_
      · rw [zero_mul, OrdField.zero_add, mul_one, mul_one]
      · rw [zero_mul, mul_zero, add_zero]

/-! ## 2×2 Matrix Algebra and Parabolic Generators U_a, L_b -/

structure M2 (F : Type) where
  p : F
  q : F
  r : F
  s : F
deriving DecidableEq

section Matrices

variable {F : Type} [OrdField F]

def id2 : M2 F := ⟨fone, fzero, fzero, fone⟩
def negId2 : M2 F := ⟨⊝fone, fzero, fzero, ⊝fone⟩

def mul2 (A B : M2 F) : M2 F :=
  ⟨(A.p ⊗ B.p) ⊞ (A.q ⊗ B.r),
   (A.p ⊗ B.q) ⊞ (A.q ⊗ B.s),
   (A.r ⊗ B.p) ⊞ (A.s ⊗ B.r),
   (A.r ⊗ B.q) ⊞ (A.s ⊗ B.s)⟩

def det2 (A : M2 F) : F := (A.p ⊗ A.s) ⊖ (A.q ⊗ A.r)
def tr2 (A : M2 F) : F := A.p ⊞ A.s
def act2 (A : M2 F) (v : F × F) : F × F :=
  ((A.p ⊗ v.1) ⊞ (A.q ⊗ v.2), (A.r ⊗ v.1) ⊞ (A.s ⊗ v.2))

/-- Horizontal parabolic shear U_a^m = [[1, m·a], [0, 1]]. -/
def U (a : F) (m : Int) : M2 F := ⟨fone, ofIntF m ⊗ a, fzero, fone⟩

/-- Vertical parabolic shear L_b^n = [[1, 0], [-n·b, 1]] (matching ModelBFamily's DV sign). -/
def L (b : F) (n : Int) : M2 F := ⟨fone, fzero, ⊝(ofIntF n ⊗ b), fone⟩

theorem mul2_id_left (A : M2 F) : mul2 id2 A = A := by
  cases A; unfold mul2 id2
  simp only [OrdField.one_mul, zero_mul, add_zero, OrdField.zero_add]

theorem mul2_id_right (A : M2 F) : mul2 A id2 = A := by
  cases A; unfold mul2 id2
  simp only [mul_one, mul_zero, add_zero, OrdField.zero_add]

theorem mul2_assoc (A B C : M2 F) : mul2 (mul2 A B) C = mul2 A (mul2 B C) := by
  unfold mul2
  have h4 : ∀ x1 x2 y1 y2 z1 z2 w1 w2 : F,
      ((x1 ⊗ y1) ⊞ (x2 ⊗ z1)) ⊗ w1 ⊞ ((x1 ⊗ y2) ⊞ (x2 ⊗ z2)) ⊗ w2 =
      x1 ⊗ ((y1 ⊗ w1) ⊞ (y2 ⊗ w2)) ⊞ x2 ⊗ ((z1 ⊗ w1) ⊞ (z2 ⊗ w2)) := by
    intro x1 x2 y1 y2 z1 z2 w1 w2
    rw [right_distrib, right_distrib, OrdField.left_distrib, OrdField.left_distrib,
        OrdField.mul_assoc, OrdField.mul_assoc, OrdField.mul_assoc, OrdField.mul_assoc]
    calc OrdField.add (OrdField.add (x1 ⊗ (y1 ⊗ w1)) (x2 ⊗ (z1 ⊗ w1)))
            (OrdField.add (x1 ⊗ (y2 ⊗ w2)) (x2 ⊗ (z2 ⊗ w2)))
        = OrdField.add (x1 ⊗ (y1 ⊗ w1)) (OrdField.add (x2 ⊗ (z1 ⊗ w1))
            (OrdField.add (x1 ⊗ (y2 ⊗ w2)) (x2 ⊗ (z2 ⊗ w2)))) := OrdField.add_assoc _ _ _
      _ = OrdField.add (x1 ⊗ (y1 ⊗ w1)) (OrdField.add (x1 ⊗ (y2 ⊗ w2))
            (OrdField.add (x2 ⊗ (z1 ⊗ w1)) (x2 ⊗ (z2 ⊗ w2)))) := by
            rw [← OrdField.add_assoc (x2 ⊗ (z1 ⊗ w1)),
                OrdField.add_comm (x2 ⊗ (z1 ⊗ w1)) (x1 ⊗ (y2 ⊗ w2)),
                OrdField.add_assoc (x1 ⊗ (y2 ⊗ w2))]
      _ = OrdField.add (OrdField.add (x1 ⊗ (y1 ⊗ w1)) (x1 ⊗ (y2 ⊗ w2)))
            (OrdField.add (x2 ⊗ (z1 ⊗ w1)) (x2 ⊗ (z2 ⊗ w2))) := (OrdField.add_assoc _ _ _).symm
  exact congr (congr (congr (congrArg M2.mk (h4 _ _ _ _ _ _ _ _)) (h4 _ _ _ _ _ _ _ _)) (h4 _ _ _ _ _ _ _ _)) (h4 _ _ _ _ _ _ _ _)

theorem act2_mul (A B : M2 F) (v : F × F) : act2 (mul2 A B) v = act2 A (act2 B v) := by
  unfold act2 mul2
  have h2 : ∀ x1 x2 y1 y2 z1 z2 v1 v2 : F,
      ((x1 ⊗ y1) ⊞ (x2 ⊗ z1)) ⊗ v1 ⊞ ((x1 ⊗ y2) ⊞ (x2 ⊗ z2)) ⊗ v2 =
      x1 ⊗ ((y1 ⊗ v1) ⊞ (y2 ⊗ v2)) ⊞ x2 ⊗ ((z1 ⊗ v1) ⊞ (z2 ⊗ v2)) := by
    intro x1 x2 y1 y2 z1 z2 v1 v2
    rw [right_distrib, right_distrib, OrdField.left_distrib, OrdField.left_distrib,
        OrdField.mul_assoc, OrdField.mul_assoc, OrdField.mul_assoc, OrdField.mul_assoc]
    calc OrdField.add (OrdField.add _ _) (OrdField.add _ _)
        = OrdField.add (x1 ⊗ (y1 ⊗ v1)) (OrdField.add (x2 ⊗ (z1 ⊗ v1))
            (OrdField.add (x1 ⊗ (y2 ⊗ v2)) (x2 ⊗ (z2 ⊗ v2)))) := OrdField.add_assoc _ _ _
      _ = OrdField.add (x1 ⊗ (y1 ⊗ v1)) (OrdField.add (x1 ⊗ (y2 ⊗ v2))
            (OrdField.add (x2 ⊗ (z1 ⊗ v1)) (x2 ⊗ (z2 ⊗ v2)))) := by
            rw [← OrdField.add_assoc (x2 ⊗ (z1 ⊗ v1)),
                OrdField.add_comm (x2 ⊗ (z1 ⊗ v1)) (x1 ⊗ (y2 ⊗ v2)),
                OrdField.add_assoc (x1 ⊗ (y2 ⊗ v2))]
      _ = OrdField.add (OrdField.add _ _) (OrdField.add _ _) := (OrdField.add_assoc _ _ _).symm
  exact Prod.ext (h2 _ _ _ _ _ _ _ _) (h2 _ _ _ _ _ _ _ _)

theorem tr2_mul_comm (A B : M2 F) : tr2 (mul2 A B) = tr2 (mul2 B A) := by
  unfold tr2 mul2
  have h1 : A.p ⊗ B.p = B.p ⊗ A.p := OrdField.mul_comm _ _
  have h2 : A.q ⊗ B.r = B.r ⊗ A.q := OrdField.mul_comm _ _
  have h3 : A.r ⊗ B.q = B.q ⊗ A.r := OrdField.mul_comm _ _
  have h4 : A.s ⊗ B.s = B.s ⊗ A.s := OrdField.mul_comm _ _
  rw [h1, h2, h3, h4]
  calc OrdField.add (OrdField.add (B.p ⊗ A.p) (B.r ⊗ A.q)) (OrdField.add (B.q ⊗ A.r) (B.s ⊗ A.s))
      = OrdField.add (B.p ⊗ A.p) (OrdField.add (B.r ⊗ A.q) (OrdField.add (B.q ⊗ A.r) (B.s ⊗ A.s))) := OrdField.add_assoc _ _ _
    _ = OrdField.add (B.p ⊗ A.p) (OrdField.add (B.q ⊗ A.r) (OrdField.add (B.r ⊗ A.q) (B.s ⊗ A.s))) := by
          rw [← OrdField.add_assoc (B.r ⊗ A.q), OrdField.add_comm (B.r ⊗ A.q) (B.q ⊗ A.r), OrdField.add_assoc (B.q ⊗ A.r)]
    _ = OrdField.add (OrdField.add (B.p ⊗ A.p) (B.q ⊗ A.r)) (OrdField.add (B.r ⊗ A.q) (B.s ⊗ A.s)) := (OrdField.add_assoc _ _ _).symm

theorem det2_U (a : F) (m : Int) : det2 (U a m) = fone := by
  unfold det2 U; rw [mul_one, mul_zero, sub_zero]

theorem det2_L (b : F) (n : Int) : det2 (L b n) = fone := by
  unfold det2 L; rw [mul_one, zero_mul, sub_zero]

/-! ## Part 1A: Universal Ping-Pong Lemma (Free Group of Rank 2 for a·b ≥ 4) -/

-- Non-empty reduced words in U_a^{±1}, L_b^{±1}, indexed by their leftmost generator.
mutual
  inductive WordU where
    | uOnly (m : Int) (hm : m ≠ 0) : WordU
    | uCons (m : Int) (hm : m ≠ 0) (rest : WordL) : WordU
  inductive WordL where
    | lOnly (n : Int) (hn : n ≠ 0) : WordL
    | lCons (n : Int) (hn : n ≠ 0) (rest : WordU) : WordL
end

inductive RedWord where
  | startU (w : WordU) : RedWord
  | startL (w : WordL) : RedWord

mutual
  def evalU (a b : F) : WordU → M2 F
    | .uOnly m _ => U a m
    | .uCons m _ rest => mul2 (U a m) (evalL a b rest)
  def evalL (a b : F) : WordL → M2 F
    | .lOnly n _ => L b n
    | .lCons n _ rest => mul2 (L b n) (evalU a b rest)
end

def evalRed (a b : F) : RedWord → M2 F
  | .startU w => evalU a b w
  | .startL w => evalL a b w

/-- Ping-pong regions A and B on F²  {0}. -/
def inA (a : F) (v : F × F) : Prop := a ⊗ absF v.2 ≺ ftwo ⊗ absF v.1
def inB (b : F) (v : F × F) : Prop := b ⊗ absF v.1 ≺ ftwo ⊗ absF v.2

theorem inA_inB_disjoint {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b) (hab : ffour ≼ a ⊗ b)
    {v : F × F} (hA : inA a v) (hB : inB b v) : False := by
  have hx_pos : fzero ≺ absF v.1 := by
    have hnn : fzero ≼ a ⊗ absF v.2 := mul_nonneg (le_of_lt ha) (absF_nonneg v.2)
    have h2x : fzero ≺ ftwo ⊗ absF v.1 := lt_of_le_of_lt hnn hA
    rw [← mul_zero ftwo] at h2x; exact lt_of_mul_lt_mul_left h2x zero_lt_two
  have hy_pos : fzero ≺ absF v.2 := by
    have hnn : fzero ≼ b ⊗ absF v.1 := mul_nonneg (le_of_lt hb) (absF_nonneg v.1)
    have h2y : fzero ≺ ftwo ⊗ absF v.2 := lt_of_le_of_lt hnn hB
    rw [← mul_zero ftwo] at h2y; exact lt_of_mul_lt_mul_left h2y zero_lt_two
  -- Multiply hA by b and hB by 2: (a*b)*|y| < 2*b*|x| < 4*|y|, contradicting 4 ≤ a*b!
  have h1 : b ⊗ (a ⊗ absF v.2) ≺ b ⊗ (ftwo ⊗ absF v.1) := mul_lt_mul_of_pos_left hA hb
  have h2 : ftwo ⊗ (b ⊗ absF v.1) ≺ ftwo ⊗ (ftwo ⊗ absF v.2) := mul_lt_mul_of_pos_left hB zero_lt_two
  have hmid : b ⊗ (ftwo ⊗ absF v.1) = ftwo ⊗ (b ⊗ absF v.1) := by
    rw [← OrdField.mul_assoc, OrdField.mul_comm b ftwo, OrdField.mul_assoc]
  rw [hmid] at h1
  have hlt : b ⊗ (a ⊗ absF v.2) ≺ ftwo ⊗ (ftwo ⊗ absF v.2) := OrdField.lt_trans _ _ _ h1 h2
  have hL : b ⊗ (a ⊗ absF v.2) = (a ⊗ b) ⊗ absF v.2 := by
    rw [← OrdField.mul_assoc, OrdField.mul_comm b a]
  have hR : ftwo ⊗ (ftwo ⊗ absF v.2) = ffour ⊗ absF v.2 := by
    unfold ffour ftwo; rw [← OrdField.mul_assoc, OrdField.left_distrib, mul_one]
  rw [hL, hR] at hlt
  have hge : ffour ⊗ absF v.2 ≼ (a ⊗ b) ⊗ absF v.2 := mul_le_mul_of_nonneg_right hab (le_of_lt hy_pos)
  exact not_lt_of_ge hge hlt

theorem U_maps_B_to_A {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b) (hab : ffour ≼ a ⊗ b)
    {m : Int} (hm : m ≠ 0) {v : F × F} (hB : inB b v) : inA a (act2 (U a m) v) := by
  unfold inA act2 U
  simp only [OrdField.one_mul, zero_mul, OrdField.zero_add]
  have hy_pos : fzero ≺ absF v.2 := by
    have h2y : fzero ≺ ftwo ⊗ absF v.2 := lt_of_le_of_lt (mul_nonneg (le_of_lt hb) (absF_nonneg v.1)) hB
    rw [← mul_zero ftwo] at h2y; exact lt_of_mul_lt_mul_left h2y zero_lt_two
  -- Show b * (a * |y|) < b * (2 * |x + m a y|)
  have hm1 : (fone : F) ≼ absF (ofIntF m) := absF_ofIntF_ge_one hm
  have htri : absF (ofIntF m ⊗ a) ⊗ absF v.2 ⊖ absF v.1 ≼ absF (v.1 ⊞ (ofIntF m ⊗ a) ⊗ v.2) := by
    rw [OrdField.add_comm v.1, ← absF_mul]; exact absF_sub_ge ((ofIntF m ⊗ a) ⊗ v.2) v.1
  have hma : a ⊗ absF v.2 ≼ absF (ofIntF m ⊗ a) ⊗ absF v.2 := by
    rw [absF_mul, absF_of_nonneg (le_of_lt ha)]
    have h1 := mul_le_mul_of_nonneg_right hm1 (le_of_lt ha); rw [OrdField.one_mul] at h1
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt hy_pos)
  have hsub : a ⊗ absF v.2 ⊖ absF v.1 ≼ absF (v.1 ⊞ (ofIntF m ⊗ a) ⊗ v.2) :=
    le_trans (sub_le_sub hma (le_refl _)) htri
  -- Multiply by b: (ab)|y| - b|x| ≤ b|x'|, and b|x| < 2|y|, so (ab - 2)|y| < b|x'|!
  have hbmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hb)
  rw [left_distrib_sub] at hbmul
  have hgt : ((a ⊗ b) ⊖ ftwo) ⊗ absF v.2 ≺ b ⊗ absF (v.1 ⊞ (ofIntF m ⊗ a) ⊗ v.2) := by
    have hstep : ((a ⊗ b) ⊖ ftwo) ⊗ absF v.2 ≺ b ⊗ (a ⊗ absF v.2) ⊖ b ⊗ absF v.1 := by
      rw [right_distrib_sub]
      have hcomm : b ⊗ (a ⊗ absF v.2) = (a ⊗ b) ⊗ absF v.2 := by
        rw [← OrdField.mul_assoc, OrdField.mul_comm b a]
      rw [hcomm]; exact add_lt_add_of_le_of_lt (le_refl _) (neg_lt_neg hB)
    exact lt_of_lt_of_le hstep hbmul
  -- Multiply by 2: 2*(ab - 2)*|y| ≥ ab*|y| since ab ≥ 4!
  have h2ab : a ⊗ b ≼ ftwo ⊗ ((a ⊗ b) ⊖ ftwo) := by
    have hdiff : ftwo ⊗ ((a ⊗ b) ⊖ ftwo) ⊖ (a ⊗ b) = (a ⊗ b) ⊖ ffour := by
      rw [left_distrib_sub]
      have h2x : ∀ x : F, ftwo ⊗ x = x ⊞ x := fun x => by unfold ftwo; rw [right_distrib, OrdField.one_mul]
      rw [h2x, h2x]; unfold ffour
      calc (((a ⊗ b) ⊞ (a ⊗ b)) ⊞ ⊝(ftwo ⊞ ftwo)) ⊞ ⊝(a ⊗ b)
          = ((a ⊗ b) ⊞ (a ⊗ b)) ⊞ (⊝(ftwo ⊞ ftwo) ⊞ ⊝(a ⊗ b)) := OrdField.add_assoc _ _ _
        _ = ((a ⊗ b) ⊞ (a ⊗ b)) ⊞ (⊝(a ⊗ b) ⊞ ⊝(ftwo ⊞ ftwo)) := by rw [OrdField.add_comm (⊝(ftwo ⊞ ftwo))]
        _ = (((a ⊗ b) ⊞ (a ⊗ b)) ⊞ ⊝(a ⊗ b)) ⊞ ⊝(ftwo ⊞ ftwo) := (OrdField.add_assoc _ _ _).symm
        _ = (a ⊗ b) ⊞ ⊝(ftwo ⊞ ftwo) := by rw [add_sub_cancel]
    have := sub_nonneg.mpr hab
    rw [← hdiff] at this; exact sub_nonneg.mp this
  have hmul2 := mul_lt_mul_of_pos_left hgt zero_lt_two
  have hL : b ⊗ (a ⊗ absF v.2) ≼ ftwo ⊗ (((a ⊗ b) ⊖ ftwo) ⊗ absF v.2) := by
    have h1 : b ⊗ (a ⊗ absF v.2) = (a ⊗ b) ⊗ absF v.2 := by
      rw [← OrdField.mul_assoc, OrdField.mul_comm b a]
    rw [h1, ← OrdField.mul_assoc]
    exact mul_le_mul_of_nonneg_right h2ab (le_of_lt hy_pos)
  have hfinal := lt_of_le_of_lt hL hmul2
  have hR : ftwo ⊗ (b ⊗ absF (v.1 ⊞ (ofIntF m ⊗ a) ⊗ v.2)) = b ⊗ (ftwo ⊗ absF (v.1 ⊞ (ofIntF m ⊗ a) ⊗ v.2)) := by
    rw [← OrdField.mul_assoc, OrdField.mul_comm ftwo b, OrdField.mul_assoc]
  rw [hR] at hfinal
  exact lt_of_mul_lt_mul_left hfinal hb

theorem L_maps_A_to_B {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b) (hab : ffour ≼ a ⊗ b)
    {n : Int} (hn : n ≠ 0) {v : F × F} (hA : inA a v) : inB b (act2 (L b n) v) := by
  unfold inB act2 L
  simp only [OrdField.one_mul, zero_mul, add_zero]
  have hx_pos : fzero ≺ absF v.1 := by
    have h2x : fzero ≺ ftwo ⊗ absF v.1 := lt_of_le_of_lt (mul_nonneg (le_of_lt ha) (absF_nonneg v.2)) hA
    rw [← mul_zero ftwo] at h2x; exact lt_of_mul_lt_mul_left h2x zero_lt_two
  have hn1 : (fone : F) ≼ absF (ofIntF n) := absF_ofIntF_ge_one hn
  have htri : absF (ofIntF n ⊗ b) ⊗ absF v.1 ⊖ absF v.2 ≼ absF ((⊝(ofIntF n ⊗ b)) ⊗ v.1 ⊞ v.2) := by
    have hneg : absF ((⊝(ofIntF n ⊗ b)) ⊗ v.1) = absF (ofIntF n ⊗ b) ⊗ absF v.1 := by
      rw [neg_mul, absF_neg, absF_mul]
    rw [← hneg]; exact absF_sub_ge ((⊝(ofIntF n ⊗ b)) ⊗ v.1) v.2
  have hnb : b ⊗ absF v.1 ≼ absF (ofIntF n ⊗ b) ⊗ absF v.1 := by
    rw [absF_mul, absF_of_nonneg (le_of_lt hb)]
    have h1 := mul_le_mul_of_nonneg_right hn1 (le_of_lt hb); rw [OrdField.one_mul] at h1
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt hx_pos)
  have hsub := le_trans (sub_le_sub hnb (le_refl _)) htri
  have hamul := mul_le_mul_of_nonneg_left hsub (le_of_lt ha)
  rw [left_distrib_sub] at hamul
  have hgt : ((a ⊗ b) ⊖ ftwo) ⊗ absF v.1 ≺ a ⊗ absF ((⊝(ofIntF n ⊗ b)) ⊗ v.1 ⊞ v.2) := by
    have hstep : ((a ⊗ b) ⊖ ftwo) ⊗ absF v.1 ≺ a ⊗ (b ⊗ absF v.1) ⊖ a ⊗ absF v.2 := by
      rw [right_distrib_sub, OrdField.mul_assoc]
      exact add_lt_add_of_le_of_lt (le_refl _) (neg_lt_neg hA)
    exact lt_of_lt_of_le hstep hamul
  have h2ab : a ⊗ b ≼ ftwo ⊗ ((a ⊗ b) ⊖ ftwo) := by
    have hdiff : ftwo ⊗ ((a ⊗ b) ⊖ ftwo) ⊖ (a ⊗ b) = (a ⊗ b) ⊖ ffour := by
      rw [left_distrib_sub]
      have h2x : ∀ x : F, ftwo ⊗ x = x ⊞ x := fun x => by unfold ftwo; rw [right_distrib, OrdField.one_mul]
      rw [h2x, h2x]; unfold ffour
      calc (((a ⊗ b) ⊞ (a ⊗ b)) ⊞ ⊝(ftwo ⊞ ftwo)) ⊞ ⊝(a ⊗ b)
          = ((a ⊗ b) ⊞ (a ⊗ b)) ⊞ (⊝(ftwo ⊞ ftwo) ⊞ ⊝(a ⊗ b)) := OrdField.add_assoc _ _ _
        _ = ((a ⊗ b) ⊞ (a ⊗ b)) ⊞ (⊝(a ⊗ b) ⊞ ⊝(ftwo ⊞ ftwo)) := by rw [OrdField.add_comm (⊝(ftwo ⊞ ftwo))]
        _ = (((a ⊗ b) ⊞ (a ⊗ b)) ⊞ ⊝(a ⊗ b)) ⊞ ⊝(ftwo ⊞ ftwo) := (OrdField.add_assoc _ _ _).symm
        _ = (a ⊗ b) ⊞ ⊝(ftwo ⊞ ftwo) := by rw [add_sub_cancel]
    have := sub_nonneg.mpr hab; rw [← hdiff] at this; exact sub_nonneg.mp this
  have hmul2 := mul_lt_mul_of_pos_left hgt zero_lt_two
  have hL : a ⊗ (b ⊗ absF v.1) ≼ ftwo ⊗ (((a ⊗ b) ⊖ ftwo) ⊗ absF v.1) := by
    rw [← OrdField.mul_assoc, ← OrdField.mul_assoc]
    exact mul_le_mul_of_nonneg_right h2ab (le_of_lt hx_pos)
  have hfinal := lt_of_le_of_lt hL hmul2
  have hR : ftwo ⊗ (a ⊗ absF ((⊝(ofIntF n ⊗ b)) ⊗ v.1 ⊞ v.2)) = a ⊗ (ftwo ⊗ absF ((⊝(ofIntF n ⊗ b)) ⊗ v.1 ⊞ v.2)) := by
    rw [← OrdField.mul_assoc, OrdField.mul_comm ftwo a, OrdField.mul_assoc]
  rw [hR] at hfinal
  exact lt_of_mul_lt_mul_left hfinal ha

private theorem e1_inA {a : F} : inA a (fone, fzero) := by
  unfold inA; simp only [absF_zero, absF_one, mul_zero, mul_one]; exact zero_lt_two

private theorem e2_inB {b : F} : inB b (fzero, fone) := by
  unfold inB; simp only [absF_zero, absF_one, mul_zero, mul_one]; exact zero_lt_two

-- Every WordU sends e2 = (0, 1) into A, and every WordL sends e1 = (1, 0) into B.
mutual
  theorem evalU_e2_inA {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b) (hab : ffour ≼ a ⊗ b) :
      ∀ w : WordU, inA a (act2 (evalU a b w) (fzero, fone))
    | .uOnly m hm => U_maps_B_to_A ha hb hab hm e2_inB
    | .uCons m hm rest => by
      simp only [evalU, act2_mul]
      exact U_maps_B_to_A ha hb hab hm (evalL_e2_inB ha hb hab rest)

  theorem evalL_e2_inB {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b) (hab : ffour ≼ a ⊗ b) :
      ∀ w : WordL, inB b (act2 (evalL a b w) (fzero, fone))
    | .lOnly n _ => by
      simp only [evalL, act2, L, mul_zero, zero_mul, OrdField.one_mul, add_zero, OrdField.zero_add]
      exact e2_inB
    | .lCons n hn rest => by
      simp only [evalL, act2_mul]
      exact L_maps_A_to_B ha hb hab hn (evalU_e2_inA ha hb hab rest)
end

mutual
  theorem evalL_e1_inB {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b) (hab : ffour ≼ a ⊗ b) :
      ∀ w : WordL, inB b (act2 (evalL a b w) (fone, fzero))
    | .lOnly n hn => L_maps_A_to_B ha hb hab hn e1_inA
    | .lCons n hn rest => by
      simp only [evalL, act2_mul]
      exact L_maps_A_to_B ha hb hab hn (evalU_e1_inA ha hb hab rest)

  theorem evalU_e1_inA {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b) (hab : ffour ≼ a ⊗ b) :
      ∀ w : WordU, inA a (act2 (evalU a b w) (fone, fzero))
    | .uOnly m _ => by
      simp only [evalU, act2, U, mul_zero, zero_mul, OrdField.one_mul, add_zero]
      exact e1_inA
    | .uCons m hm rest => by
      simp only [evalU, act2_mul]
      exact U_maps_B_to_A ha hb hab hm (evalL_e1_inB ha hb hab rest)
end

/-- UNIVERSAL PING-PONG LEMMA: For any OrdField F and any a > 0, b > 0 with a·b ≥ 4,
    every non-empty reduced word in U_a^{±1}, L_b^{±1} evaluates to a matrix ≠ ±I
    (hence ⟨U_a, L_b⟩ is free of rank 2 in PSL(2, F) and SL(2, F)). -/
theorem ping_pong_free_rank2 {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b) (hab : ffour ≼ a ⊗ b)
    (w : RedWord) : evalRed a b w ≠ id2 ∧ evalRed a b w ≠ negId2 := by
  cases w with
  | startU wu =>
    have hA := evalU_e2_inA ha hb hab wu
    constructor
    · intro h; simp only [evalRed] at h; rw [h] at hA
      have hB : inB b (act2 id2 (fzero, fone)) := by
        simp only [act2, id2, zero_mul, OrdField.one_mul, OrdField.zero_add]; exact e2_inB
      exact inA_inB_disjoint ha hb hab hA hB
    · intro h; simp only [evalRed] at h; rw [h] at hA
      have hB : inB b (act2 negId2 (fzero, fone)) := by
        simp only [act2, negId2, mul_zero, mul_one, OrdField.zero_add]
        unfold inB; simp only [absF_zero, absF_neg, absF_one, mul_zero, mul_one]; exact zero_lt_two
      exact inA_inB_disjoint ha hb hab hA hB
  | startL wl =>
    have hB := evalL_e1_inB ha hb hab wl
    constructor
    · intro h; simp only [evalRed] at h; rw [h] at hB
      have hA : inA a (act2 id2 (fone, fzero)) := by
        simp only [act2, id2, mul_zero, zero_mul, OrdField.one_mul, add_zero]; exact e1_inA
      exact inA_inB_disjoint ha hb hab hA hB
    · intro h; simp only [evalRed] at h; rw [h] at hB
      have hA : inA a (act2 negId2 (fone, fzero)) := by
        simp only [act2, negId2, mul_zero, mul_one, add_zero]
        unfold inA; simp only [absF_zero, absF_neg, absF_one, mul_zero, mul_one]; exact zero_lt_two
      exact inA_inB_disjoint ha hb hab hA hB

/-! ## Part 1B: Universal Minimal-Trace Lower Bound for Cyclically Reduced Alternating Words -/

abbrev AltWord := List (Int × Int)

def ValidAlt (w : AltWord) : Prop :=
  w ≠ [] ∧ ∀ p ∈ w, p.1 ≠ 0 ∧ p.2 ≠ 0

def blockUL (a b : F) (m n : Int) : M2 F := mul2 (U a m) (L b n)
def blockLU (a b : F) (m n : Int) : M2 F := mul2 (L b n) (U a m)

def evalAltUL (a b : F) : AltWord → M2 F
  | [] => id2
  | (m, n) :: rest => mul2 (blockUL a b m n) (evalAltUL a b rest)

def evalAltLU (a b : F) : AltWord → M2 F
  | [] => id2
  | (m, n) :: rest => mul2 (blockLU a b m n) (evalAltLU a b rest)

/-- Conjugation by diag(1, a) reduces (a, b) to normalized (1, a·b) without changing trace! -/
def diag1a (a : F) : M2 F := ⟨fone, fzero, fzero, a⟩
def diag1aInv (a : F) : M2 F := ⟨fone, fzero, fzero, finv a⟩

theorem conj_blockUL {a b : F} (ha : a ≠ fzero) (m n : Int) :
    mul2 (mul2 (diag1a a) (blockUL a b m n)) (diag1aInv a) = blockUL fone (a ⊗ b) m n := by
  unfold blockUL diag1a diag1aInv U L mul2
  simp only [OrdField.one_mul, mul_one, zero_mul, mul_zero, add_zero, OrdField.zero_add]
  refine congr (congr (congr (congrArg M2.mk ?_) ?_) ?_) ?_
  · rw [mul_neg, mul_neg]; congr 1; congr 1
    calc (ofIntF m ⊗ a) ⊗ (ofIntF n ⊗ b)
        = ofIntF m ⊗ (a ⊗ (ofIntF n ⊗ b)) := OrdField.mul_assoc _ _ _
      _ = ofIntF m ⊗ (ofIntF n ⊗ (a ⊗ b)) := by
            rw [← OrdField.mul_assoc a, OrdField.mul_comm a (ofIntF n), OrdField.mul_assoc (ofIntF n)]
  · rw [OrdField.mul_assoc, OrdField.mul_inv_cancel a ha, mul_one]
  · rw [mul_neg]; congr 1
    calc a ⊗ (ofIntF n ⊗ b)
        = (a ⊗ ofIntF n) ⊗ b := (OrdField.mul_assoc _ _ _).symm
      _ = (ofIntF n ⊗ a) ⊗ b := by rw [OrdField.mul_comm a (ofIntF n)]
      _ = ofIntF n ⊗ (a ⊗ b) := OrdField.mul_assoc _ _ _
  · exact OrdField.mul_inv_cancel a ha

theorem conj_evalAltUL {a b : F} (ha : a ≠ fzero) (w : AltWord) :
    mul2 (mul2 (diag1a a) (evalAltUL a b w)) (diag1aInv a) = evalAltUL fone (a ⊗ b) w := by
  induction w with
  | nil =>
    unfold evalAltUL diag1a diag1aInv id2 mul2
    simp only [mul_one, zero_mul, mul_zero, add_zero, OrdField.zero_add]
    exact congrArg (M2.mk fone fzero fzero) (OrdField.mul_inv_cancel a ha)
  | cons hd tl ih =>
    rcases hd with ⟨m, n⟩
    simp only [evalAltUL]
    have hdiag : mul2 (diag1aInv a) (diag1a a) = id2 := by
      unfold diag1aInv diag1a id2 mul2
      simp only [mul_one, zero_mul, mul_zero, add_zero, OrdField.zero_add]
      exact congrArg (M2.mk fone fzero fzero) (inv_mul_cancel ha)
    calc mul2 (mul2 (diag1a a) (mul2 (blockUL a b m n) (evalAltUL a b tl))) (diag1aInv a)
        = mul2 (mul2 (mul2 (diag1a a) (blockUL a b m n)) id2) (mul2 (evalAltUL a b tl) (diag1aInv a)) := by
            rw [mul2_id_right, mul2_assoc, mul2_assoc, mul2_assoc]
      _ = mul2 (mul2 (mul2 (diag1a a) (blockUL a b m n)) (mul2 (diag1aInv a) (diag1a a)))
               (mul2 (evalAltUL a b tl) (diag1aInv a)) := by rw [hdiag]
      _ = mul2 (mul2 (mul2 (diag1a a) (blockUL a b m n)) (diag1aInv a))
               (mul2 (mul2 (diag1a a) (evalAltUL a b tl)) (diag1aInv a)) := by
            rw [← mul2_assoc (mul2 (diag1a a) (blockUL a b m n)) (diag1aInv a) (diag1a a),
                mul2_assoc (mul2 (mul2 (diag1a a) (blockUL a b m n)) (diag1aInv a)) (diag1a a),
                ← mul2_assoc (diag1a a) (evalAltUL a b tl) (diag1aInv a)]
      _ = mul2 (blockUL fone (a ⊗ b) m n) (evalAltUL fone (a ⊗ b) tl) := by
            rw [conj_blockUL ha, ih]

theorem tr2_evalAltUL_norm {a b : F} (ha : a ≠ fzero) (w : AltWord) :
    tr2 (evalAltUL a b w) = tr2 (evalAltUL fone (a ⊗ b) w) := by
  rw [← conj_evalAltUL ha w, tr2_mul_comm, ← mul2_assoc]
  have hdiag : mul2 (diag1aInv a) (diag1a a) = id2 := by
    unfold diag1aInv diag1a id2 mul2
    simp only [mul_one, zero_mul, mul_zero, add_zero, OrdField.zero_add]
    exact congrArg (M2.mk fone fzero fzero) (inv_mul_cancel ha)
  rw [hdiag, mul2_id_left]

/-! ### Exact Cone-Sign-Expansion and δ-Decay for normalized blocks B_std(c, m, n) -/

/-- Sign of a single normalized block B(1, c, m, n): σ = -sign(m)·sign(n).
    (Negative because L(c, n) has -n·c in its lower-left entry.) -/
def blockSign (m n : Int) : F := ⊝(intSignF m ⊗ intSignF n)

def wordSign : AltWord → F
  | [] => fone
  | (m, n) :: rest => blockSign m n ⊗ wordSign rest

theorem blockSign_cases (m n : Int) : (blockSign m n : F) = fone ∨ (blockSign m n : F) = ⊝fone := by
  unfold blockSign
  rcases sign_mul_sign (intSignF_cases (F := F) m) (intSignF_cases (F := F) n) with h | h
  · exact Or.inr (congrArg fneg h)
  · exact Or.inl (by rw [h, neg_neg])

theorem wordSign_cases (w : AltWord) : (wordSign w : F) = fone ∨ (wordSign w : F) = ⊝fone := by
  induction w with
  | nil => exact Or.inl rfl
  | cons hd tl ih => exact sign_mul_sign (blockSign_cases hd.1 hd.2) ih

/-- Single-block cone-sign-expansion:
    If λ > 1, c · λ ≥ (λ + 1)², x > 0, and λ |y| ≤ (λ + 1) x, then for any m ≠ 0, n ≠ 0,
    (x', y') = blockUL 1 c m n · (x, y) satisfies:
      σ · x' ≥ λ · x > 0   and   λ |y'| ≤ (λ + 1) (σ · x'),  where σ = blockSign m n. -/
theorem cone_block_step {c lam : F} (hlam : fone ≺ lam) (hc : (lam ⊞ fone) ⊗ (lam ⊞ fone) ≼ c ⊗ lam)
    {m n : Int} (hm : m ≠ 0) (hn : n ≠ 0)
    {x y : F} (hx : fzero ≺ x) (hcone : lam ⊗ absF y ≼ (lam ⊞ fone) ⊗ x) :
    let v' := act2 (blockUL fone c m n) (x, y)
    let σ : F := blockSign m n
    lam ⊗ x ≼ σ ⊗ v'.1 ∧ lam ⊗ absF v'.2 ≼ (lam ⊞ fone) ⊗ (σ ⊗ v'.1) := by
  have hlam0 : fzero ≺ lam := OrdField.lt_trans fzero fone lam zero_lt_one hlam
  have hlam1_pos : fzero ≺ lam ⊞ fone := add_pos hlam0 zero_lt_one
  have hc0 : fzero ≺ c := by
    have hsq : fzero ≺ (lam ⊞ fone) ⊗ (lam ⊞ fone) := OrdField.mul_pos _ _ hlam1_pos hlam1_pos
    have hcl : fzero ≺ c ⊗ lam := lt_of_lt_of_le hsq hc
    have h := mul_lt_mul_of_pos_right hcl (inv_pos hlam0)
    rwa [zero_mul, OrdField.mul_assoc, OrdField.mul_inv_cancel lam (ne_of_gt hlam0), mul_one] at h
  -- Unpack v' = U(1, m) (L(c, n) (x, y))
  -- y1 = y - n c x,  x' = x + m y1,  y' = y1
  let y1 : F := (⊝(ofIntF n ⊗ c)) ⊗ x ⊞ y
  let x' : F := x ⊞ ofIntF m ⊗ y1
  have hv' : act2 (blockUL fone c m n) (x, y) = (x', y1) := by
    unfold blockUL; rw [act2_mul]; unfold act2 U L
    simp only [OrdField.one_mul, mul_one, zero_mul, add_zero, OrdField.zero_add]
    exact Prod.ext rfl rfl
  rw [hv']
  -- Step 1: Let sn = -intSignF n. Then sn * y1 ≥ (λ + 1) * x > 0!
  let sn : F := ⊝(intSignF n)
  have hsn_cases : sn = fone ∨ sn = ⊝fone := by
    rcases intSignF_cases (F := F) n with h | h
    · exact Or.inr (congrArg fneg h)
    · exact Or.inl (by change ⊝(intSignF n) = fone; rw [h, neg_neg])
  have hsn_y1_eq : sn ⊗ y1 = (absF (ofIntF n) ⊗ c) ⊗ x ⊞ sn ⊗ y := by
    change (⊝(intSignF n)) ⊗ ((⊝(ofIntF n ⊗ c)) ⊗ x ⊞ y) = _
    rw [OrdField.left_distrib, ← OrdField.mul_assoc, neg_mul_neg, ← OrdField.mul_assoc,
        intSignF_mul_ofIntF]
  have hsn_y_ge : ⊝(absF y) ≼ sn ⊗ y := by
    have h1 := neg_le_absF (sn ⊗ y)
    have h2 := neg_le_neg h1; rw [neg_neg, absF_sign_mul hsn_cases] at h2; exact h2
  have hn1 : (fone : F) ≼ absF (ofIntF n) := absF_ofIntF_ge_one hn
  have hnc_ge : c ≼ absF (ofIntF n) ⊗ c := by
    have := mul_le_mul_of_nonneg_right hn1 (le_of_lt hc0); rwa [OrdField.one_mul] at this
  have hlam_sny1 : lam ⊗ ((lam ⊞ fone) ⊗ x) ≼ lam ⊗ (sn ⊗ y1) := by
    rw [hsn_y1_eq, OrdField.left_distrib]
    have h1 : (lam ⊞ fone) ⊗ (lam ⊞ fone) ⊗ x ≼ lam ⊗ ((absF (ofIntF n) ⊗ c) ⊗ x) := by
      have ha : (lam ⊞ fone) ⊗ (lam ⊞ fone) ≼ lam ⊗ (absF (ofIntF n) ⊗ c) := by
        have h' : c ⊗ lam ≼ lam ⊗ (absF (ofIntF n) ⊗ c) := by
          rw [OrdField.mul_comm c lam]; exact mul_le_mul_of_nonneg_left hnc_ge (le_of_lt hlam0)
        exact le_trans hc h'
      rw [← OrdField.mul_assoc lam]; exact mul_le_mul_of_nonneg_right ha (le_of_lt hx)
    have h2 : ⊝((lam ⊞ fone) ⊗ x) ≼ lam ⊗ (sn ⊗ y) := by
      have hneg := neg_le_neg hcone
      have hmul := mul_le_mul_of_nonneg_left hsn_y_ge (le_of_lt hlam0)
      rw [mul_neg] at hmul; exact le_trans hneg hmul
    have hsum := add_le_add h1 h2
    have hsimp : ((lam ⊞ fone) ⊗ (lam ⊞ fone)) ⊗ x ⊞ ⊝((lam ⊞ fone) ⊗ x) = lam ⊗ ((lam ⊞ fone) ⊗ x) := by
      have hA : ((lam ⊞ fone) ⊗ (lam ⊞ fone)) ⊗ x = (lam ⊗ ((lam ⊞ fone) ⊗ x)) ⊞ ((lam ⊞ fone) ⊗ x) := by
        rw [right_distrib, OrdField.one_mul, right_distrib, OrdField.mul_assoc]
      rw [hA]; exact add_sub_cancel _ _
    rwa [hsimp] at hsum
  have hsny1_ge : (lam ⊞ fone) ⊗ x ≼ sn ⊗ y1 := le_of_mul_le_mul_left hlam_sny1 hlam0
  have hsny1_pos : fzero ≺ sn ⊗ y1 := lt_of_lt_of_le (OrdField.mul_pos _ _ hlam1_pos hx) hsny1_ge
  have habs_y1 : absF y1 = sn ⊗ y1 := by
    rw [← absF_sign_mul hsn_cases y1]; exact absF_of_nonneg (le_of_lt hsny1_pos)
  -- Step 2: σ = intSignF m * sn = -(intSignF m * intSignF n) = blockSign m n!
  have hσ_eq : blockSign m n = intSignF m ⊗ sn := by
    unfold blockSign; change ⊝(intSignF m ⊗ intSignF n) = intSignF m ⊗ (⊝(intSignF n))
    exact (mul_neg _ _).symm
  have hσx'_eq : blockSign m n ⊗ x' = (absF (ofIntF m) ⊗ (sn ⊗ y1)) ⊞ (blockSign m n ⊗ x) := by
    rw [hσ_eq]; change (intSignF m ⊗ sn) ⊗ (x ⊞ ofIntF m ⊗ y1) = _
    rw [OrdField.left_distrib, OrdField.add_comm]
    congr 1
    -- (intSignF m * sn) * (ofIntF m * y1) = (intSignF m * ofIntF m) * (sn * y1) = absF (ofIntF m) * (sn * y1)
    rw [← intSignF_mul_ofIntF m]
    calc OrdField.mul (OrdField.mul (intSignF m) sn) (OrdField.mul (ofIntF m) y1)
        = OrdField.mul (intSignF m) (OrdField.mul sn (OrdField.mul (ofIntF m) y1)) := OrdField.mul_assoc _ _ _
      _ = OrdField.mul (intSignF m) (OrdField.mul (ofIntF m) (OrdField.mul sn y1)) := by
            rw [← OrdField.mul_assoc sn, OrdField.mul_comm sn (ofIntF m), OrdField.mul_assoc (ofIntF m)]
      _ = OrdField.mul (OrdField.mul (intSignF m) (ofIntF m)) (OrdField.mul sn y1) := (OrdField.mul_assoc _ _ _).symm
  have hσx_ge : ⊝x ≼ blockSign m n ⊗ x := by
    have h1 := neg_le_absF (blockSign m n ⊗ x)
    have h2 := neg_le_neg h1
    rw [neg_neg, absF_sign_mul (blockSign_cases m n), absF_of_nonneg (le_of_lt hx)] at h2
    exact h2
  have hm1 : (fone : F) ≼ absF (ofIntF m) := absF_ofIntF_ge_one hm
  have hσx'_ge_sny1_sub : (sn ⊗ y1) ⊖ x ≼ blockSign m n ⊗ x' := by
    rw [hσx'_eq]
    have h1 : sn ⊗ y1 ≼ absF (ofIntF m) ⊗ (sn ⊗ y1) := by
      have := mul_le_mul_of_nonneg_right hm1 (le_of_lt hsny1_pos); rwa [OrdField.one_mul] at this
    exact add_le_add h1 hσx_ge
  constructor
  · -- λ x ≤ (λ + 1) x - x ≤ sn*y1 - x ≤ σ*x'
    have h1 : lam ⊗ x = ((lam ⊞ fone) ⊗ x) ⊖ x := by
      rw [right_distrib, OrdField.one_mul, add_sub_cancel]
    rw [h1]; exact le_trans (sub_le_sub hsny1_ge (le_refl x)) hσx'_ge_sny1_sub
  · -- λ |y1| = λ (sn y1) ≤ (λ + 1) (sn y1 - x) ≤ (λ + 1) (σ x')
    rw [habs_y1]
    have h1 : lam ⊗ (sn ⊗ y1) ≼ (lam ⊞ fone) ⊗ ((sn ⊗ y1) ⊖ x) := by
      rw [left_distrib_sub, right_distrib, OrdField.one_mul]
      -- Need λ (sn y1) ≤ λ (sn y1) + (sn y1 - (λ + 1) x)
      have hdiff : fzero ≼ (sn ⊗ y1) ⊖ ((lam ⊞ fone) ⊗ x) := sub_nonneg.mpr hsny1_ge
      have hadd := add_le_add_left hdiff (lam ⊗ (sn ⊗ y1))
      rw [add_zero] at hadd
      have hreassoc : (lam ⊗ (sn ⊗ y1)) ⊞ ((sn ⊗ y1) ⊖ ((lam ⊞ fone) ⊗ x)) =
          ((lam ⊗ (sn ⊗ y1)) ⊞ (sn ⊗ y1)) ⊖ ((lam ⊞ fone) ⊗ x) :=
        (OrdField.add_assoc _ _ _).symm
      rwa [hreassoc] at hadd
    exact le_trans h1 (mul_le_mul_of_nonneg_left hσx'_ge_sny1_sub (le_of_lt hlam1_pos))

/-- Multi-block cone-sign-expansion by induction on w. -/
theorem cone_word {c lam : F} (hlam : fone ≺ lam) (hc : (lam ⊞ fone) ⊗ (lam ⊞ fone) ≼ c ⊗ lam)
    (w : AltWord) (hw : ∀ p ∈ w, p.1 ≠ 0 ∧ p.2 ≠ 0)
    {x y : F} (hx : fzero ≺ x) (hcone : lam ⊗ absF y ≼ (lam ⊞ fone) ⊗ x) :
    let v' := act2 (evalAltUL fone c w) (x, y)
    let σ : F := wordSign w
    fpow lam w.length ⊗ x ≼ σ ⊗ v'.1 ∧ lam ⊗ absF v'.2 ≼ (lam ⊞ fone) ⊗ (σ ⊗ v'.1) := by
  induction w with
  | nil =>
    simp only [evalAltUL, act2, id2, wordSign, List.length_nil, fpow,
      OrdField.one_mul, zero_mul, add_zero, OrdField.zero_add]
    exact ⟨Or.inr trivial, hcone⟩
  | cons hd tl ih =>
    rcases hd with ⟨m, n⟩
    have hhd : m ≠ 0 ∧ n ≠ 0 := hw (m, n) (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, p.1 ≠ 0 ∧ p.2 ≠ 0 := fun p hp => hw p (List.mem_cons_of_mem _ hp)
    have ⟨ih1, ih2⟩ := ih htl
    have hlam0 : fzero ≺ lam := OrdField.lt_trans fzero fone lam zero_lt_one hlam
    let v1 := act2 (evalAltUL fone c tl) (x, y)
    let σ1 : F := wordSign tl
    have hσ1_cases := wordSign_cases (F := F) tl
    have hσ1_pos : fzero ≺ σ1 ⊗ v1.1 :=
      lt_of_lt_of_le (OrdField.mul_pos _ _ (fpow_pos hlam0 tl.length) hx) ih1
    have hstep := cone_block_step hlam hc hhd.1 hhd.2 hσ1_pos
      (by rw [absF_sign_mul hσ1_cases]; exact ih2)
    -- Relate act2 (blockUL 1 c m n) (σ1 * v1.1, σ1 * v1.2) = σ1 * act2 (blockUL 1 c m n) v1
    have hscale : act2 (blockUL fone c m n) (σ1 ⊗ v1.1, σ1 ⊗ v1.2) =
        (σ1 ⊗ (act2 (blockUL fone c m n) v1).1, σ1 ⊗ (act2 (blockUL fone c m n) v1).2) := by
      unfold act2
      have hcomm : ∀ a b : F, a ⊗ (σ1 ⊗ b) = σ1 ⊗ (a ⊗ b) := fun a b => by
        rw [← OrdField.mul_assoc, OrdField.mul_comm a σ1, OrdField.mul_assoc]
      refine Prod.ext ?_ ?_
      · dsimp only; rw [OrdField.left_distrib, hcomm, hcomm]
      · dsimp only; rw [OrdField.left_distrib, hcomm, hcomm]
    simp only [evalAltUL, wordSign, List.length_cons, fpow]
    rw [act2_mul]
    change fpow lam tl.length ⊗ lam ⊗ x ≼ (blockSign m n ⊗ σ1) ⊗ (act2 (blockUL fone c m n) v1).1 ∧
           lam ⊗ absF (act2 (blockUL fone c m n) v1).2 ≼
             (lam ⊞ fone) ⊗ ((blockSign m n ⊗ σ1) ⊗ (act2 (blockUL fone c m n) v1).1)
    rw [hscale] at hstep
    have hre1 : blockSign m n ⊗ (σ1 ⊗ (act2 (blockUL fone c m n) v1).1) =
        (blockSign m n ⊗ σ1) ⊗ (act2 (blockUL fone c m n) v1).1 := (OrdField.mul_assoc _ _ _).symm
    change lam ⊗ (σ1 ⊗ v1.1) ≼ blockSign m n ⊗ (σ1 ⊗ (act2 (blockUL fone c m n) v1).1) ∧
           lam ⊗ absF (σ1 ⊗ (act2 (blockUL fone c m n) v1).2) ≼
             (lam ⊞ fone) ⊗ (blockSign m n ⊗ (σ1 ⊗ (act2 (blockUL fone c m n) v1).1)) at hstep
    rw [hre1, absF_sign_mul hσ1_cases] at hstep
    constructor
    · have hpow_comm : (fpow lam tl.length ⊗ lam) ⊗ x = lam ⊗ (fpow lam tl.length ⊗ x) := by
        rw [OrdField.mul_comm (fpow lam tl.length) lam, OrdField.mul_assoc]
      rw [hpow_comm]
      exact le_trans (mul_le_mul_of_nonneg_left ih1 (le_of_lt hlam0)) hstep.1
    · exact hstep.2

/-- Exact δ-decay on the second column (q, s) = W (0, 1):
    For any non-empty valid AltWord w of length k ≥ 1,
      (λ + 1) |q| - λ |s| ≥ λ^{1 - k}. -/
theorem delta_step {c lam : F} (hlam : fone ≺ lam) (hc : (lam ⊞ fone) ⊗ (lam ⊞ fone) ≼ c ⊗ lam)
    {m n : Int} (hm : m ≠ 0) (hn : n ≠ 0)
    {q s δ : F} (_hδ0 : fzero ≼ δ) (hδ : δ ≼ (lam ⊞ fone) ⊗ absF q ⊖ lam ⊗ absF s) :
    let v' := act2 (blockUL fone c m n) (q, s)
    δ ⊘ lam ≼ (lam ⊞ fone) ⊗ absF v'.1 ⊖ lam ⊗ absF v'.2 := by
  have hlam0 : fzero ≺ lam := OrdField.lt_trans fzero fone lam zero_lt_one hlam
  have hlam1_pos : fzero ≺ lam ⊞ fone := add_pos hlam0 zero_lt_one
  have hc0 : fzero ≺ c := by
    have hsq := OrdField.mul_pos _ _ hlam1_pos hlam1_pos
    have hcl := lt_of_lt_of_le hsq hc
    have h := mul_lt_mul_of_pos_right hcl (inv_pos hlam0)
    rwa [zero_mul, OrdField.mul_assoc, OrdField.mul_inv_cancel lam (ne_of_gt hlam0), mul_one] at h
  let s' : F := (⊝(ofIntF n ⊗ c)) ⊗ q ⊞ s
  let q' : F := q ⊞ ofIntF m ⊗ s'
  have hv' : act2 (blockUL fone c m n) (q, s) = (q', s') := by
    unfold blockUL; rw [act2_mul]; unfold act2 U L
    simp only [OrdField.one_mul, mul_one, zero_mul, add_zero, OrdField.zero_add]
    exact Prod.ext rfl rfl
  rw [hv']
  -- Step 1: |s'| ≥ c |q| - |s|
  have hs'_ge : c ⊗ absF q ⊖ absF s ≼ absF s' := by
    have h1 : absF ((⊝(ofIntF n ⊗ c)) ⊗ q) ⊖ absF s ≼ absF s' := absF_sub_ge _ _
    rw [neg_mul, absF_neg, absF_mul, absF_mul, absF_of_nonneg (le_of_lt hc0)] at h1
    have h2 : c ⊗ absF q ≼ (absF (ofIntF n) ⊗ c) ⊗ absF q := by
      have hn1 := absF_ofIntF_ge_one (F := F) hn
      have ha := mul_le_mul_of_nonneg_right hn1 (le_of_lt hc0); rw [OrdField.one_mul] at ha
      exact mul_le_mul_of_nonneg_right ha (absF_nonneg q)
    exact le_trans (sub_le_sub h2 (le_refl _)) h1
  -- Step 2: |s'| - (λ + 1)|q| ≥ δ / λ
  have hs'_gap : δ ⊘ lam ≼ absF s' ⊖ (lam ⊞ fone) ⊗ absF q := by
    -- Multiply both sides by λ > 0:
    -- δ ≤ (λ + 1)|q| - λ|s|
    -- λ (c|q| - |s| - (λ+1)|q|) = (cλ - λ(λ+1))|q| - λ|s| ≥ ((λ+1)² - λ(λ+1))|q| - λ|s| = (λ+1)|q| - λ|s| ≥ δ!
    apply le_of_mul_le_mul_left (hc := hlam0)
    have hL : lam ⊗ (δ ⊘ lam) = δ := by
      rw [OrdField.mul_comm, mul_div_cancel (ne_of_gt hlam0)]
    rw [hL]
    have h1 : lam ⊗ (c ⊗ absF q ⊖ absF s ⊖ (lam ⊞ fone) ⊗ absF q) ≼
        lam ⊗ (absF s' ⊖ (lam ⊞ fone) ⊗ absF q) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hs'_ge (le_refl _)) (le_of_lt hlam0)
    have h2 : (lam ⊞ fone) ⊗ absF q ⊖ lam ⊗ absF s ≼
        lam ⊗ (c ⊗ absF q ⊖ absF s ⊖ (lam ⊞ fone) ⊗ absF q) := by
      -- Expand RHS = (c*λ - λ*(λ+1))|q| - λ|s|, and c*λ - λ*(λ+1) ≥ (λ+1)² - λ*(λ+1) = λ+1!
      have hcoef : lam ⊞ fone ≼ c ⊗ lam ⊖ lam ⊗ (lam ⊞ fone) := by
        have hid : (lam ⊞ fone) ⊗ (lam ⊞ fone) ⊖ lam ⊗ (lam ⊞ fone) = lam ⊞ fone := by
          rw [right_distrib, OrdField.one_mul, OrdField.add_comm (lam ⊗ (lam ⊞ fone)) (lam ⊞ fone), add_sub_cancel]
        exact le_trans (Or.inr hid.symm) (sub_le_sub hc (le_refl _))
      have hcoef_q := mul_le_mul_of_nonneg_right hcoef (absF_nonneg q)
      have hsub_s := sub_le_sub hcoef_q (le_refl (lam ⊗ absF s))
      have hR_eq : lam ⊗ (c ⊗ absF q ⊖ absF s ⊖ (lam ⊞ fone) ⊗ absF q) =
          (c ⊗ lam ⊖ lam ⊗ (lam ⊞ fone)) ⊗ absF q ⊖ lam ⊗ absF s := by
        rw [left_distrib_sub, left_distrib_sub, right_distrib_sub,
            ← OrdField.mul_assoc lam c, OrdField.mul_comm lam c, ← OrdField.mul_assoc lam (lam ⊞ fone)]
        rw [OrdField.add_assoc, OrdField.add_comm (⊝(lam ⊗ absF s)), ← OrdField.add_assoc]
      rwa [← hR_eq] at hsub_s
    exact le_trans hδ (le_trans h2 h1)
  -- Step 3: |q'| ≥ |s'| - |q|, so (λ + 1)|q'| - λ|s'| ≥ |s'| - (λ + 1)|q| ≥ δ / λ!
  have hq'_ge : absF s' ⊖ absF q ≼ absF q' := by
    have h1 : absF (ofIntF m ⊗ s') ⊖ absF q ≼ absF q' := by
      unfold q'; rw [OrdField.add_comm q]; exact absF_sub_ge _ _
    rw [absF_mul] at h1
    have h2 : absF s' ≼ absF (ofIntF m) ⊗ absF s' := by
      have := mul_le_mul_of_nonneg_right (absF_ofIntF_ge_one (F := F) hm) (absF_nonneg s')
      rwa [OrdField.one_mul] at this
    exact le_trans (sub_le_sub h2 (le_refl _)) h1
  have hfinal : absF s' ⊖ (lam ⊞ fone) ⊗ absF q ≼ (lam ⊞ fone) ⊗ absF q' ⊖ lam ⊗ absF s' := by
    have h1 := sub_le_sub (mul_le_mul_of_nonneg_left hq'_ge (le_of_lt hlam1_pos)) (le_refl (lam ⊗ absF s'))
    have hsimp : (lam ⊞ fone) ⊗ (absF s' ⊖ absF q) ⊖ lam ⊗ absF s' =
        absF s' ⊖ (lam ⊞ fone) ⊗ absF q := by
      rw [left_distrib_sub, right_distrib, OrdField.one_mul]
      calc OrdField.add (OrdField.add (OrdField.add (lam ⊗ absF s') (absF s')) (OrdField.neg ((lam ⊞ fone) ⊗ absF q)))
              (OrdField.neg (lam ⊗ absF s'))
          = OrdField.add (OrdField.add (lam ⊗ absF s') (OrdField.neg (lam ⊗ absF s')))
              (OrdField.add (absF s') (OrdField.neg ((lam ⊞ fone) ⊗ absF q))) := by
                rw [OrdField.add_assoc (lam ⊗ absF s'), OrdField.add_assoc (lam ⊗ absF s'),
                    OrdField.add_comm (OrdField.add (absF s') (OrdField.neg ((lam ⊞ fone) ⊗ absF q))) (OrdField.neg (lam ⊗ absF s')),
                    ← OrdField.add_assoc (lam ⊗ absF s')]
        _ = OrdField.add (absF s') (OrdField.neg ((lam ⊞ fone) ⊗ absF q)) := by
              rw [OrdField.add_neg, OrdField.zero_add]
    rwa [hsimp] at h1
  exact le_trans hs'_gap hfinal

theorem delta_word {c lam : F} (hlam : fone ≺ lam) (hc : (lam ⊞ fone) ⊗ (lam ⊞ fone) ≼ c ⊗ lam)
    (w : AltWord) (hw : ValidAlt w) :
    let v := act2 (evalAltUL fone c w) (fzero, fone)
    finv (fpow lam (w.length - 1)) ≼ (lam ⊞ fone) ⊗ absF v.1 ⊖ lam ⊗ absF v.2 := by
  have hlam0 : fzero ≺ lam := OrdField.lt_trans fzero fone lam zero_lt_one hlam
  rcases hw with ⟨hne, hall⟩
  match w, hne with
  | [(m, n)], _ =>
    have hmn := hall (m, n) (List.mem_cons_self ..)
    simp only [evalAltUL, blockUL, act2, mul2, U, L, id2, List.length_singleton, Nat.sub_self, fpow,
      OrdField.one_mul, mul_one, mul_zero, add_zero, OrdField.zero_add, absF_one]
    have hinv1 : finv (fone : F) = fone := by
      have h := OrdField.mul_inv_cancel (fone : F) (ne_of_gt zero_lt_one); rwa [OrdField.one_mul] at h
    rw [hinv1]
    have hm1 := absF_ofIntF_ge_one (F := F) hmn.1
    have h1 := mul_le_mul_of_nonneg_left hm1 (le_of_lt (add_pos hlam0 zero_lt_one))
    rw [mul_one] at h1
    have h2 := sub_le_sub h1 (le_refl lam)
    have hsimp : (lam ⊞ fone) ⊖ lam = fone := by
      rw [OrdField.add_comm lam fone, add_sub_cancel]
    rwa [hsimp] at h2
  | (m, n) :: hd2 :: tl, _ =>
    have hmn := hall (m, n) (List.mem_cons_self ..)
    have hrest : ValidAlt (hd2 :: tl) :=
      ⟨List.cons_ne_nil _ _, fun p hp => hall p (List.mem_cons_of_mem _ hp)⟩
    have ih := delta_word hlam hc (hd2 :: tl) hrest
    simp only [evalAltUL, act2_mul, List.length_cons]
    have hstep := delta_step hlam hc hmn.1 hmn.2 (le_of_lt (inv_pos (fpow_pos hlam0 _))) ih
    have hpow : finv (fpow lam (tl.length + 1)) = finv (fpow lam tl.length) ⊘ lam :=
      inv_fpow_succ (ne_of_gt hlam0) tl.length
    simp only [Nat.add_sub_cancel]
    rw [hpow]
    simpa only [evalAltUL, act2_mul, List.length_cons, Nat.add_sub_cancel] using hstep

/-- Exact exponential trace lower bound:
    If λ > 1 and c · λ ≥ (λ + 1)², then for EVERY valid alternating word w of length k ≥ 1,
      |tr(evalAltUL 1 c w)| ≥ λ^k + λ^{-k}. -/
theorem abs_tr_ge_fpow_sum {c lam : F} (hlam : fone ≺ lam) (hc : (lam ⊞ fone) ⊗ (lam ⊞ fone) ≼ c ⊗ lam)
    (w : AltWord) (hw : ValidAlt w) :
    fpow lam w.length ⊞ finv (fpow lam w.length) ≼ absF (tr2 (evalAltUL fone c w)) := by
  have hlam0 : fzero ≺ lam := OrdField.lt_trans fzero fone lam zero_lt_one hlam
  have hlam1_pos : fzero ≺ lam ⊞ fone := add_pos hlam0 zero_lt_one
  let W := evalAltUL fone c w
  let σ : F := wordSign w
  have hσ_cases := wordSign_cases (F := F) w
  -- Apply cone_word to v_+ = (λ, λ+1) and v_- = (λ, -(λ+1))!
  have hvp := (cone_word hlam hc w hw.2 hlam0 (by
    rw [absF_of_nonneg (le_of_lt hlam1_pos), OrdField.mul_comm]; exact le_refl _)).1
  have hvm := (cone_word hlam hc w hw.2 hlam0 (by
    rw [absF_neg, absF_of_nonneg (le_of_lt hlam1_pos), OrdField.mul_comm]; exact le_refl _)).1
  -- Both σ (λ p + (λ+1) q) ≥ λ^{k+1} and σ (λ p - (λ+1) q) ≥ λ^{k+1}!
  have hp_bound : fpow lam (w.length + 1) ≼ lam ⊗ absF W.p ⊖ (lam ⊞ fone) ⊗ absF W.q := by
    have hsw : ∀ a b : F, σ ⊗ (a ⊗ b) = b ⊗ (σ ⊗ a) := fun a b => by
      rw [OrdField.mul_comm a b, ← OrdField.mul_assoc, OrdField.mul_comm σ b, OrdField.mul_assoc]
    have hv1 : σ ⊗ (W.p ⊗ lam ⊞ W.q ⊗ (lam ⊞ fone)) =
        lam ⊗ (σ ⊗ W.p) ⊞ (lam ⊞ fone) ⊗ (σ ⊗ W.q) := by
      rw [OrdField.left_distrib, hsw W.p lam, hsw W.q (lam ⊞ fone)]
    have hv2 : σ ⊗ (W.p ⊗ lam ⊞ W.q ⊗ (⊝(lam ⊞ fone))) =
        lam ⊗ (σ ⊗ W.p) ⊖ (lam ⊞ fone) ⊗ (σ ⊗ W.q) := by
      rw [mul_neg, OrdField.left_distrib, mul_neg, hsw W.p lam, hsw W.q (lam ⊞ fone)]
    change fpow lam w.length ⊗ lam ≼ σ ⊗ (W.p ⊗ lam ⊞ W.q ⊗ (lam ⊞ fone)) at hvp
    change fpow lam w.length ⊗ lam ≼ σ ⊗ (W.p ⊗ lam ⊞ W.q ⊗ (⊝(lam ⊞ fone))) at hvm
    rw [hv1] at hvp; rw [hv2] at hvm
    -- Regardless of the sign of σ * W.q, lam * (σ * W.p) - (lam + 1) * |W.q| ≥ lam^{k+1}!
    have hkey : fpow lam (w.length + 1) ≼ lam ⊗ (σ ⊗ W.p) ⊖ (lam ⊞ fone) ⊗ absF W.q := by
      change fpow lam w.length ⊗ lam ≼ _
      rw [← absF_sign_mul hσ_cases W.q]
      by_cases hq : σ ⊗ W.q ≺ fzero
      · rw [absF_of_neg hq, mul_neg]; rw [neg_neg]; exact hvp
      · rw [absF_of_nonneg (le_of_not_gt hq)]; exact hvm
    -- In particular lam * (σ * W.p) > 0, so σ * W.p > 0, hence |W.p| = σ * W.p!
    have hσp_pos : fzero ≺ σ ⊗ W.p := by
      have h1 : fzero ≺ lam ⊗ (σ ⊗ W.p) ⊖ (lam ⊞ fone) ⊗ absF W.q :=
        lt_of_lt_of_le (fpow_pos hlam0 (w.length + 1)) hkey
      have h2 := sub_pos.mp h1
      have h3 := lt_of_le_of_lt (mul_nonneg (le_of_lt hlam1_pos) (absF_nonneg W.q)) h2
      rw [← mul_zero lam] at h3; exact lt_of_mul_lt_mul_left h3 hlam0
    have habs_p : absF W.p = σ ⊗ W.p := by
      rw [← absF_sign_mul hσ_cases W.p]; exact absF_of_nonneg (le_of_lt hσp_pos)
    rwa [habs_p]
  -- Now add delta_word!
  have hq_bound := delta_word hlam hc w hw
  have hv2_eq : act2 W (fzero, fone) = (W.q, W.s) := by
    unfold act2; simp only [mul_zero, mul_one, OrdField.zero_add]
  change finv (fpow lam (w.length - 1)) ≼ (lam ⊞ fone) ⊗ absF (act2 W (fzero, fone)).1 ⊖ lam ⊗ absF (act2 W (fzero, fone)).2 at hq_bound
  rw [hv2_eq] at hq_bound
  -- Sum hp_bound + hq_bound: λ^{k+1} + λ^{1-k} ≤ λ (|p| - |s|)
  have hsum := add_le_add hp_bound hq_bound
  have hR_cancel : (lam ⊗ absF W.p ⊖ (lam ⊞ fone) ⊗ absF W.q) ⊞ ((lam ⊞ fone) ⊗ absF W.q ⊖ lam ⊗ absF W.s) =
      lam ⊗ (absF W.p ⊖ absF W.s) := by
    rw [left_distrib_sub]
    rw [OrdField.add_assoc, ← OrdField.add_assoc (⊝((lam ⊞ fone) ⊗ absF W.q)), neg_add, OrdField.zero_add]
  have hL_eq : fpow lam (w.length + 1) ⊞ finv (fpow lam (w.length - 1)) =
      lam ⊗ (fpow lam w.length ⊞ finv (fpow lam w.length)) := by
    rw [OrdField.left_distrib]
    congr 1
    · exact OrdField.mul_comm _ _
    · have hk1 : w.length = (w.length - 1) + 1 := by
        cases w with | nil => exact False.elim (hw.1 rfl) | cons _ _ => simp
      have hinv_eq : finv (fpow lam w.length) = finv (fpow lam (w.length - 1)) ⊘ lam := by
        rw [congrArg (fun k => finv (fpow lam k)) hk1]
        exact inv_fpow_succ (ne_of_gt hlam0) _
      rw [hinv_eq, OrdField.mul_comm, mul_div_cancel (ne_of_gt hlam0)]
  rw [hR_cancel, hL_eq] at hsum
  have hps : fpow lam w.length ⊞ finv (fpow lam w.length) ≼ absF W.p ⊖ absF W.s :=
    le_of_mul_le_mul_left hsum hlam0
  exact le_trans hps (absF_sub_ge W.p W.s)

/-- UNIVERSAL MINIMAL-TRACE STRICT BOUND FOR LENGTH ≥ 2:
    Over ANY OrdField F with a > 0, b > 0, a·b > 4, every valid alternating word w
    with w.length ≥ 2 satisfies |tr(evalAltUL a b w)| > a·b - 2 strictly! -/
theorem universal_min_trace_strict_len {a b : F} (ha : fzero ≺ a) (_hb : fzero ≺ b)
    (hab : ffour ≺ a ⊗ b) (w : AltWord) (hw : ValidAlt w) (hlen : 2 ≤ w.length) :
    (a ⊗ b) ⊖ ftwo ≺ absF (tr2 (evalAltUL a b w)) := by
  let c : F := a ⊗ b
  have hc4 : ffour ≺ c := hab
  have hc0 : fzero ≺ c := OrdField.lt_trans fzero ffour c zero_lt_four hc4
  -- Δ = c * (c - 4) > 0
  have hΔ : fzero ≺ c ⊗ (c ⊖ ffour) := OrdField.mul_pos _ _ hc0 (sub_pos.mpr hc4)
  rcases exists_sqrt_extension hΔ with ⟨G, instG, ι, s, hs_pos, hs_sq⟩
  letI := instG
  -- In G, let cg = ι c, lam = ((cg - 2) + s) / 2
  let cg : G := ι.toFun c
  have hcg4 : ffour ≺ cg := by
    have h4 : ι.toFun ffour = ffour := by unfold ffour; rw [ι.map_add, ι.map_two]
    rw [← h4]; exact (ι.map_lt_iff ffour c).mpr hc4
  have htwo_ne : (ftwo : G) ≠ fzero := ne_of_gt zero_lt_two
  let lam : G := ((cg ⊖ ftwo) ⊞ s) ⊘ ftwo
  -- Check lam > 1: since cg > 4 => cg - 2 > 2 and s > 0 => (cg - 2) + s > 2 => lam > 1!
  have hcg_sub2 : ftwo ≺ cg ⊖ ftwo := by
    have h := sub_lt_sub_of_lt_of_le hcg4 (le_refl (ftwo : G))
    have h42 : (ffour : G) ⊖ ftwo = ftwo := by unfold ffour; exact add_sub_cancel ftwo ftwo
    rwa [h42] at h
  have hlam_gt1 : fone ≺ lam := by
    apply lt_of_mul_lt_mul_left (hc := zero_lt_two)
    rw [mul_one, OrdField.mul_comm ftwo lam, mul_div_cancel htwo_ne]
    exact lt_of_lt_of_le hcg_sub2 (by have := add_le_add_left (le_of_lt hs_pos) (cg ⊖ ftwo); rwa [add_zero] at this)
  have hlam_pos : fzero ≺ lam := OrdField.lt_trans fzero fone lam zero_lt_one hlam_gt1
  -- Check lam² - (cg - 2) lam + 1 = 0, hence lam + lam⁻¹ = cg - 2 and (lam + 1)² = cg * lam!
  have hquad : lam ⊗ lam ⊞ fone = (cg ⊖ ftwo) ⊗ lam := by
    -- Multiply both sides by 4 = 2 * 2:
    -- ((cg - 2) + s)² + 4 = (cg - 2)² + 2(cg-2)s + s² + 4
    -- s² = cg(cg - 4) = (cg - 2)² - 4, so LHS = 2(cg - 2)² + 2(cg - 2)s = 2(cg - 2)((cg - 2) + s) = RHS!
    have hs_sq' : s ⊗ s = cg ⊗ (cg ⊖ ffour) := by
      rw [hs_sq, ι.map_mul, ι.map_sub]
      have h4 : ι.toFun ffour = ffour := by unfold ffour; rw [ι.map_add, ι.map_two]
      rw [h4]
    have hmul4 : ffour ⊗ (lam ⊗ lam ⊞ fone) = ffour ⊗ ((cg ⊖ ftwo) ⊗ lam) := by
      have h2lam : ftwo ⊗ lam = (cg ⊖ ftwo) ⊞ s := by
        rw [OrdField.mul_comm, mul_div_cancel htwo_ne]
      have h4_eq : (ffour : G) = ftwo ⊗ ftwo := by
        unfold ffour ftwo; rw [OrdField.left_distrib, mul_one]
      have h4lam2 : ffour ⊗ (lam ⊗ lam) = (ftwo ⊗ lam) ⊗ (ftwo ⊗ lam) := by
        rw [h4_eq]
        calc OrdField.mul (OrdField.mul ftwo ftwo) (OrdField.mul lam lam)
            = OrdField.mul ftwo (OrdField.mul ftwo (OrdField.mul lam lam)) := OrdField.mul_assoc _ _ _
          _ = OrdField.mul ftwo (OrdField.mul lam (OrdField.mul ftwo lam)) := by
                rw [← OrdField.mul_assoc ftwo lam lam, OrdField.mul_comm (ftwo ⊗ lam) lam]
          _ = OrdField.mul (OrdField.mul ftwo lam) (OrdField.mul ftwo lam) := (OrdField.mul_assoc _ _ _).symm
      rw [OrdField.left_distrib, mul_one, h4lam2, h2lam]
      have hR : ffour ⊗ ((cg ⊖ ftwo) ⊗ lam) = (ftwo ⊗ (cg ⊖ ftwo)) ⊗ ((cg ⊖ ftwo) ⊞ s) := by
        rw [h4_eq, ← h2lam]
        calc OrdField.mul (OrdField.mul ftwo ftwo) (OrdField.mul (cg ⊖ ftwo) lam)
            = OrdField.mul ftwo (OrdField.mul ftwo (OrdField.mul (cg ⊖ ftwo) lam)) := OrdField.mul_assoc _ _ _
          _ = OrdField.mul ftwo (OrdField.mul (cg ⊖ ftwo) (OrdField.mul ftwo lam)) := by
                rw [← OrdField.mul_assoc ftwo (cg ⊖ ftwo) lam, OrdField.mul_comm ftwo (cg ⊖ ftwo), OrdField.mul_assoc (cg ⊖ ftwo)]
          _ = OrdField.mul (OrdField.mul ftwo (cg ⊖ ftwo)) (OrdField.mul ftwo lam) := (OrdField.mul_assoc _ _ _).symm
      rw [hR]
      -- Expand LHS = ((cg-2) + s)² + 4 = (cg-2)² + 2(cg-2)s + (cg(cg-4) + 4)
      -- Note cg(cg-4) + 4 = (cg-2)²!
      have hsq_id : cg ⊗ (cg ⊖ ffour) ⊞ ffour = (cg ⊖ ftwo) ⊗ (cg ⊖ ftwo) := by
        rw [left_distrib_sub, right_distrib_sub, left_distrib_sub, left_distrib_sub]
        have h4eq : cg ⊗ ffour = cg ⊗ ftwo ⊞ ftwo ⊗ cg := by
          unfold ffour; rw [OrdField.left_distrib, OrdField.mul_comm ftwo cg]
        have h22 : (ftwo : G) ⊗ ftwo = ffour := by unfold ffour ftwo; rw [OrdField.left_distrib, mul_one]
        rw [h4eq, h22, neg_add_rev, neg_add_rev, neg_neg,
            OrdField.add_assoc (cg ⊗ cg), OrdField.add_assoc (⊝(cg ⊗ ftwo)),
            ← OrdField.add_assoc (cg ⊗ cg)]
      rw [right_distrib (cg ⊖ ftwo) s ((cg ⊖ ftwo) ⊞ s),
          OrdField.left_distrib (cg ⊖ ftwo) (cg ⊖ ftwo) s,
          OrdField.left_distrib s (cg ⊖ ftwo) s,
          OrdField.mul_comm s (cg ⊖ ftwo),
          OrdField.add_assoc, OrdField.add_assoc, hs_sq',
          OrdField.add_assoc ((cg ⊖ ftwo) ⊗ s), hsq_id]
      have h2t : ftwo ⊗ (cg ⊖ ftwo) = (cg ⊖ ftwo) ⊞ (cg ⊖ ftwo) := by
        unfold ftwo; rw [right_distrib, OrdField.one_mul]
      rw [h2t, right_distrib (cg ⊖ ftwo) (cg ⊖ ftwo) ((cg ⊖ ftwo) ⊞ s),
          OrdField.left_distrib (cg ⊖ ftwo) (cg ⊖ ftwo) s, OrdField.add_assoc]
      congr 1
      rw [OrdField.add_comm ((cg ⊖ ftwo) ⊗ s) ((cg ⊖ ftwo) ⊗ (cg ⊖ ftwo))]
    have hmul4_inv := congrArg (OrdField.mul (finv ffour)) hmul4
    rw [← OrdField.mul_assoc (finv ffour) ffour, inv_mul_cancel (ne_of_gt zero_lt_four), OrdField.one_mul,
        ← OrdField.mul_assoc (finv ffour) ffour, inv_mul_cancel (ne_of_gt zero_lt_four), OrdField.one_mul] at hmul4_inv
    exact hmul4_inv
  have hsum_lam : lam ⊞ finv lam = cg ⊖ ftwo := by
    have h1 := congrArg (fun x => x ⊗ finv lam) hquad
    rw [right_distrib, OrdField.one_mul, OrdField.mul_assoc,
        OrdField.mul_inv_cancel lam (ne_of_gt hlam_pos), mul_one,
        OrdField.mul_assoc, OrdField.mul_inv_cancel lam (ne_of_gt hlam_pos), mul_one] at h1
    exact h1
  have hcone_cond : (lam ⊞ fone) ⊗ (lam ⊞ fone) ≼ cg ⊗ lam := by
    apply Or.inr
    have h1 : (lam ⊞ fone) ⊗ (lam ⊞ fone) = (lam ⊗ lam ⊞ fone) ⊞ ftwo ⊗ lam := by
      rw [right_distrib, OrdField.left_distrib, OrdField.left_distrib, mul_one, OrdField.one_mul, OrdField.one_mul]
      unfold ftwo; rw [right_distrib, OrdField.one_mul]
      calc OrdField.add (OrdField.add (lam ⊗ lam) lam) (OrdField.add lam fone)
          = OrdField.add (lam ⊗ lam) (OrdField.add lam (OrdField.add lam fone)) := OrdField.add_assoc _ _ _
        _ = OrdField.add (lam ⊗ lam) (OrdField.add fone (OrdField.add lam lam)) := by
              rw [← OrdField.add_assoc lam lam fone, OrdField.add_comm (OrdField.add lam lam) fone]
        _ = OrdField.add (OrdField.add (lam ⊗ lam) fone) (OrdField.add lam lam) := (OrdField.add_assoc _ _ _).symm
    rw [h1, hquad, ← right_distrib, sub_add_cancel]
  -- Apply abs_tr_ge_fpow_sum in G!
  have hge_G := abs_tr_ge_fpow_sum hlam_gt1 hcone_cond w hw
  have hgt_G : cg ⊖ ftwo ≺ absF (tr2 (evalAltUL fone cg w)) := by
    rw [← hsum_lam]
    exact lt_of_lt_of_le (fpow_sum_gt_base hlam_gt1 hlen) hge_G
  -- Map tr2 (evalAltUL 1 c w) from F to G via ι!
  have hmap_eval : ∀ u : AltWord,
      evalAltUL fone (ι.toFun c) u =
        ⟨ι.toFun (evalAltUL fone c u).p, ι.toFun (evalAltUL fone c u).q,
         ι.toFun (evalAltUL fone c u).r, ι.toFun (evalAltUL fone c u).s⟩ := by
    intro u
    induction u with
    | nil =>
      unfold evalAltUL id2; rw [ι.map_one, ι.map_zero]
    | cons hd tl ih =>
      rcases hd with ⟨m, n⟩
      simp only [evalAltUL, ih]
      unfold blockUL U L mul2
      simp only [ι.map_add, ι.map_mul, ι.map_neg, ι.map_one, ι.map_zero, ι.map_ofInt]
  have hmap_tr : ι.toFun (tr2 (evalAltUL fone c w)) = tr2 (evalAltUL fone cg w) := by
    rw [hmap_eval w]; unfold tr2; exact ι.map_add _ _
  rw [tr2_evalAltUL_norm (ne_of_gt ha)]
  rw [← ι.map_lt_iff, ι.map_sub, ι.map_two, ι.map_abs, hmap_tr]
  exact hgt_G

/-- Exact length-1 trace characterization for evalAltUL. -/
theorem tr2_evalAltUL_singleton (a b : F) (m n : Int) :
    tr2 (evalAltUL a b [(m, n)]) = ftwo ⊖ (ofIntF m ⊗ ofIntF n) ⊗ (a ⊗ b) := by
  simp only [evalAltUL, blockUL, U, L, id2, mul2, tr2, ftwo,
    OrdField.one_mul, mul_one, mul_zero, add_zero, OrdField.zero_add, mul_neg]
  rw [OrdField.add_comm (fone ⊞ ⊝((ofIntF m ⊗ a) ⊗ (ofIntF n ⊗ b))) fone,
      ← OrdField.add_assoc fone fone]
  congr 1; congr 1
  calc OrdField.mul (OrdField.mul (ofIntF m) a) (OrdField.mul (ofIntF n) b)
      = OrdField.mul (ofIntF m) (OrdField.mul a (OrdField.mul (ofIntF n) b)) := OrdField.mul_assoc _ _ _
    _ = OrdField.mul (ofIntF m) (OrdField.mul (ofIntF n) (OrdField.mul a b)) := by
          rw [← OrdField.mul_assoc a, OrdField.mul_comm a (ofIntF n), OrdField.mul_assoc (ofIntF n)]
    _ = OrdField.mul (OrdField.mul (ofIntF m) (ofIntF n)) (OrdField.mul a b) := (OrdField.mul_assoc _ _ _).symm

theorem singleton_min_trace {a b : F} (hab : ffour ≺ a ⊗ b) {m n : Int} (hm : m ≠ 0) (hn : n ≠ 0) :
    (a ⊗ b) ⊖ ftwo ≼ absF (tr2 (evalAltUL a b [(m, n)])) ∧
    (absF (tr2 (evalAltUL a b [(m, n)])) = (a ⊗ b) ⊖ ftwo ↔ (m = 1 ∧ n = 1) ∨ (m = -1 ∧ n = -1)) := by
  rw [tr2_evalAltUL_singleton]
  have hc0 : fzero ≺ a ⊗ b := OrdField.lt_trans fzero ffour _ zero_lt_four hab
  have h2_lt_c : ftwo ≺ a ⊗ b := OrdField.lt_trans ftwo ffour _ (by unfold ffour; have := add_lt_add_of_le_of_lt (le_refl (ftwo : F)) zero_lt_two; rwa [add_zero] at this) hab
  have hcm2_pos : fzero ≺ (a ⊗ b) ⊖ ftwo := sub_pos.mpr h2_lt_c
  -- Case split on m * n: either (1,1)/(-1,-1), or (1,-1)/(-1,1), or |m*n| ≥ 2!
  by_cases hpos1 : (m = 1 ∧ n = 1) ∨ (m = -1 ∧ n = -1)
  · have hmn : (ofIntF m : F) ⊗ ofIntF n = fone := by
      rcases hpos1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ofIntF_one, mul_one]
      · rw [ofIntF_neg_one, neg_mul_neg, mul_one]
    rw [hmn, OrdField.one_mul]
    have hneg : ftwo ⊖ (a ⊗ b) ≺ fzero := by
      have := neg_neg_of_pos hcm2_pos; rwa [neg_sub] at this
    rw [absF_of_neg hneg, neg_sub]
    exact ⟨le_refl _, ⟨fun _ => hpos1, fun _ => rfl⟩⟩
  · -- Show strict inequality (a*b - 2) < |2 - mn*ab|!
    have hstrict : (a ⊗ b) ⊖ ftwo ≺ absF (ftwo ⊖ (ofIntF m ⊗ ofIntF n) ⊗ (a ⊗ b)) := by
      by_cases hneg1 : (m = 1 ∧ n = -1) ∨ (m = -1 ∧ n = 1)
      · have hmn : (ofIntF m : F) ⊗ ofIntF n = ⊝fone := by
          rcases hneg1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [ofIntF_one, ofIntF_neg_one, OrdField.one_mul]
          · rw [ofIntF_neg_one, ofIntF_one, mul_one]
        rw [hmn, neg_mul, OrdField.one_mul]; rw [neg_neg]
        have hp : fzero ≺ ftwo ⊞ (a ⊗ b) := add_pos zero_lt_two hc0
        rw [absF_of_nonneg (le_of_lt hp)]
        -- ab - 2 < 2 + ab
        have h1 : (⊝(ftwo : F)) ≺ ftwo := OrdField.lt_trans _ fzero _ (neg_neg_of_pos zero_lt_two) zero_lt_two
        have h2 := OrdField.add_lt_add_left (⊝(ftwo : F)) ftwo (a ⊗ b) h1
        rwa [OrdField.add_comm (a ⊗ b) ftwo] at h2
      · -- At least one of |m|, |n| is ≥ 2, so |mn| ≥ 2!
        have habs_ge2 : (ftwo : F) ≼ absF (ofIntF m ⊗ ofIntF n) := by
          rw [absF_mul]
          by_cases hm1 : m = 1 ∨ m = -1
          · have hn2 : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ -1 := by
              refine ⟨hn, ?_, ?_⟩
              · intro h; rcases hm1 with rfl | rfl
                · exact hpos1 (Or.inl ⟨rfl, h⟩)
                · exact hneg1 (Or.inr ⟨rfl, h⟩)
              · intro h; rcases hm1 with rfl | rfl
                · exact hneg1 (Or.inl ⟨rfl, h⟩)
                · exact hpos1 (Or.inr ⟨rfl, h⟩)
            have h1 := mul_le_mul_of_nonneg_right (absF_ofIntF_ge_one (F := F) hm) (le_of_lt zero_lt_two)
            rw [OrdField.one_mul] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_left (absF_ofIntF_ge_two hn2) (absF_nonneg _))
          · have hm2 : m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1 := ⟨hm, fun h => hm1 (Or.inl h), fun h => hm1 (Or.inr h)⟩
            have h1 := mul_le_mul_of_nonneg_left (absF_ofIntF_ge_one (F := F) hn) (le_of_lt zero_lt_two)
            rw [mul_one] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_right (absF_ofIntF_ge_two hm2) (absF_nonneg _))
        -- |2 - mn*ab| ≥ |mn*ab| - 2 ≥ 2*ab - 2 > ab - 2!
        have htri : absF ((ofIntF m ⊗ ofIntF n) ⊗ (a ⊗ b)) ⊖ ftwo ≼
            absF (ftwo ⊖ (ofIntF m ⊗ ofIntF n) ⊗ (a ⊗ b)) := by
          have h := absF_sub_ge (⊝((ofIntF m ⊗ ofIntF n) ⊗ (a ⊗ b))) ftwo
          rw [absF_neg, absF_of_nonneg (le_of_lt zero_lt_two), OrdField.add_comm (⊝((ofIntF m ⊗ ofIntF n) ⊗ (a ⊗ b))) ftwo] at h
          exact h
        have h2c : ftwo ⊗ (a ⊗ b) ≼ absF ((ofIntF m ⊗ ofIntF n) ⊗ (a ⊗ b)) := by
          rw [absF_mul, absF_of_nonneg (le_of_lt hc0)]
          exact mul_le_mul_of_nonneg_right habs_ge2 (le_of_lt hc0)
        have hlt : (a ⊗ b) ⊖ ftwo ≺ ftwo ⊗ (a ⊗ b) ⊖ ftwo := by
          have h1 : a ⊗ b ≺ ftwo ⊗ (a ⊗ b) := by
            unfold ftwo; rw [right_distrib, OrdField.one_mul]
            have := add_lt_add_of_le_of_lt (le_refl (a ⊗ b)) hc0; rwa [add_zero] at this
          exact sub_lt_sub_of_lt_of_le h1 (le_refl ftwo)
        exact lt_of_lt_of_le hlt (le_trans (sub_le_sub h2c (le_refl ftwo)) htri)
    exact ⟨le_of_lt hstrict, ⟨fun heq => False.elim (ne_of_lt hstrict heq.symm), fun h => False.elim (hpos1 h)⟩⟩

/-- UNIVERSAL MINIMAL-TRACE THEOREM (U-first words):
    For any OrdField F, any a > 0, b > 0 with a·b > 4, and any valid alternating word w:
      |tr(evalAltUL a b w)| ≥ a·b - 2,
    with equality iff w = [(1, 1)] or w = [(-1, -1)]. -/
theorem universal_min_trace_ge {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b)
    (hab : ffour ≺ a ⊗ b) (w : AltWord) (hw : ValidAlt w) :
    (a ⊗ b) ⊖ ftwo ≼ absF (tr2 (evalAltUL a b w)) := by
  match w, hw with
  | [], ⟨hne, _⟩ => exact False.elim (hne rfl)
  | [(m, n)], ⟨_, hall⟩ =>
    have hmn := hall (m, n) (List.mem_cons_self ..)
    exact (singleton_min_trace hab hmn.1 hmn.2).1
  | _ :: _ :: _, hw =>
    exact le_of_lt (universal_min_trace_strict_len ha hb hab _ hw (by simp))

theorem universal_min_trace_iff {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b)
    (hab : ffour ≺ a ⊗ b) (w : AltWord) (hw : ValidAlt w) :
    absF (tr2 (evalAltUL a b w)) = (a ⊗ b) ⊖ ftwo ↔ w = [(1, 1)] ∨ w = [(-1, -1)] := by
  match w, hw with
  | [], ⟨hne, _⟩ => exact False.elim (hne rfl)
  | [(m, n)], ⟨_, hall⟩ =>
    have hmn := hall (m, n) (List.mem_cons_self ..)
    rw [(singleton_min_trace hab hmn.1 hmn.2).2]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h) <;> injection h with h1 <;> injection h1 with hm hn
      · exact Or.inl ⟨hm, hn⟩
      · exact Or.inr ⟨hm, hn⟩
  | _ :: _ :: _, hw =>
    have hlt := universal_min_trace_strict_len ha hb hab _ hw (by simp)
    constructor
    · intro heq; exact False.elim (ne_of_lt hlt heq.symm)
    · rintro (h | h) <;> cases h

/-- Cyclic-shift reduction from L-first alternating words to U-first alternating words:
    tr(L(n₁) U(m₁) ... L(n_k) U(m_k)) = tr(U(m₁) L(n₂) ... U(m_k) L(n₁)). -/
def shiftLUtoUL (n1 : Int) : AltWord → AltWord
  | [] => []
  | [(m, _)] => [(m, n1)]
  | (m, _) :: (m2, n2) :: rest => (m, n2) :: shiftLUtoUL n1 ((m2, n2) :: rest)

private theorem evalAltLU_shift_aux (a b : F) (n1 : Int) :
    ∀ (m : Int) (rest : AltWord),
      mul2 (U a m) (evalAltLU a b rest) =
      mul2 (evalAltUL a b (shiftLUtoUL n1 ((m, n1) :: rest))) (L b (-n1))
  | m, [] => by
    simp only [shiftLUtoUL, evalAltLU, evalAltUL, blockUL, mul2_id_right]
    rw [mul2_assoc]
    have hL0 : mul2 (L b n1) (L b (-n1)) = id2 := by
      unfold L id2 mul2
      simp only [OrdField.one_mul, mul_one, zero_mul, mul_zero, add_zero, OrdField.zero_add]
      refine congrArg (fun x => M2.mk fone fzero x fone) ?_
      have hneg : ofIntF (-n1) = ⊝(ofIntF n1 : F) := by
        cases n1 with
        | ofNat k => cases k with | zero => exact neg_zero.symm | succ j => rfl
        | negSucc j => change (ofNatF (j + 1) : F) = ⊝(⊝(ofNatF (j + 1))); exact (neg_neg _).symm
      rw [hneg, neg_mul, neg_neg, neg_add]
    rw [hL0, mul2_id_right]
  | m, (m2, n2) :: rest => by
    simp only [shiftLUtoUL, evalAltLU, evalAltUL, blockLU, blockUL]
    rw [mul2_assoc (L b n2) (U a m2), ← mul2_assoc (U a m) (L b n2)]
    -- Note shiftLUtoUL n1 ((m2, n2) :: rest) ignores the first tuple's second coordinate!
    have hign : shiftLUtoUL n1 ((m2, n2) :: rest) = shiftLUtoUL n1 ((m2, n1) :: rest) := by
      cases rest <;> rfl
    rw [hign, evalAltLU_shift_aux a b n1 m2 rest, ← mul2_assoc (mul2 (U a m) (L b n2))]

theorem tr2_evalAltLU_eq_shift (a b : F) (m1 n1 : Int) (rest : AltWord) :
    tr2 (evalAltLU a b ((m1, n1) :: rest)) =
    tr2 (evalAltUL a b (shiftLUtoUL n1 ((m1, n1) :: rest))) := by
  simp only [evalAltLU, blockLU]
  rw [mul2_assoc, tr2_mul_comm (L b n1), evalAltLU_shift_aux a b n1 m1 rest, mul2_assoc]
  have hL0 : mul2 (L b (-n1)) (L b n1) = id2 := by
    unfold L id2 mul2
    simp only [OrdField.one_mul, mul_one, zero_mul, mul_zero, add_zero, OrdField.zero_add]
    refine congrArg (fun x => M2.mk fone fzero x fone) ?_
    have hneg : ofIntF (-n1) = ⊝(ofIntF n1 : F) := by
      cases n1 with
      | ofNat k => cases k with | zero => exact neg_zero.symm | succ j => rfl
      | negSucc j => change (ofNatF (j + 1) : F) = ⊝(⊝(ofNatF (j + 1))); exact (neg_neg _).symm
    rw [hneg, neg_mul, neg_neg, OrdField.add_neg]
  rw [hL0, mul2_id_right]

private theorem shiftLUtoUL_valid (n1 : Int) (hn1 : n1 ≠ 0) :
    ∀ (m : Int) (rest : AltWord), m ≠ 0 → (∀ p ∈ rest, p.1 ≠ 0 ∧ p.2 ≠ 0) →
      ValidAlt (shiftLUtoUL n1 ((m, n1) :: rest))
  | m, [], hm, _ => ⟨List.cons_ne_nil _ _, fun p hp => by
      simp only [shiftLUtoUL, List.mem_singleton] at hp; rw [hp]; exact ⟨hm, hn1⟩⟩
  | m, (m2, n2) :: rest, hm, hall => by
    have h2 := hall (m2, n2) (List.mem_cons_self ..)
    have hrest := fun p hp => hall p (List.mem_cons_of_mem _ hp)
    have ih := shiftLUtoUL_valid n1 hn1 m2 rest h2.1 hrest
    have hign : shiftLUtoUL n1 ((m2, n2) :: rest) = shiftLUtoUL n1 ((m2, n1) :: rest) := by
      cases rest <;> rfl
    refine ⟨List.cons_ne_nil _ _, fun p hp => ?_⟩
    simp only [shiftLUtoUL, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact ⟨hm, h2.2⟩
    · rw [hign] at hmem; exact ih.2 p hmem

/-- UNIVERSAL MINIMAL-TRACE THEOREM (L-first words):
    |tr(evalAltLU a b w)| ≥ a·b - 2, with equality iff w = [(1, 1)] or w = [(-1, -1)]. -/
theorem universal_min_trace_LU_ge {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b)
    (hab : ffour ≺ a ⊗ b) (w : AltWord) (hw : ValidAlt w) :
    (a ⊗ b) ⊖ ftwo ≼ absF (tr2 (evalAltLU a b w)) := by
  match w, hw with
  | [], ⟨hne, _⟩ => exact False.elim (hne rfl)
  | (m1, n1) :: rest, ⟨_, hall⟩ =>
    have h1 := hall (m1, n1) (List.mem_cons_self ..)
    have hrest := fun p hp => hall p (List.mem_cons_of_mem _ hp)
    rw [tr2_evalAltLU_eq_shift]
    exact universal_min_trace_ge ha hb hab _ (shiftLUtoUL_valid n1 h1.2 m1 rest h1.1 hrest)

theorem universal_min_trace_LU_iff {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b)
    (hab : ffour ≺ a ⊗ b) (w : AltWord) (hw : ValidAlt w) :
    absF (tr2 (evalAltLU a b w)) = (a ⊗ b) ⊖ ftwo ↔ w = [(1, 1)] ∨ w = [(-1, -1)] := by
  match w, hw with
  | [], ⟨hne, _⟩ => exact False.elim (hne rfl)
  | (m1, n1) :: rest, ⟨_, hall⟩ =>
    have h1 := hall (m1, n1) (List.mem_cons_self ..)
    have hrest := fun p hp => hall p (List.mem_cons_of_mem _ hp)
    rw [tr2_evalAltLU_eq_shift,
        universal_min_trace_iff ha hb hab _ (shiftLUtoUL_valid n1 h1.2 m1 rest h1.1 hrest)]
    cases rest with
    | nil => simp [shiftLUtoUL]
    | cons hd2 tl =>
      simp only [shiftLUtoUL]
      constructor
      · rintro (h | h) <;> injection h with _ htl <;>
        · cases tl <;> simp [shiftLUtoUL] at htl
      · rintro (h | h) <;> cases h

/-! ## Part 1C: Universal Dilatation Monotonicity -/

/-- For hyperbolic matrices in SL(2, F) with |tr| = t > 2, the dilatation λ > 1
    satisfying λ² - t·λ + 1 = 0 (equivalently λ + λ⁻¹ = t) is strictly increasing in t:
      t₁ < t₂ ↔ λ₁ < λ₂. -/
theorem dilatation_strict_mono {t1 t2 lam1 lam2 : F}
    (hlam1 : fone ≺ lam1) (hlam2 : fone ≺ lam2)
    (heq1 : lam1 ⊗ lam1 ⊞ fone = t1 ⊗ lam1)
    (heq2 : lam2 ⊗ lam2 ⊞ fone = t2 ⊗ lam2) :
    t1 ≺ t2 ↔ lam1 ≺ lam2 := by
  have hl1_pos : fzero ≺ lam1 := OrdField.lt_trans fzero fone lam1 zero_lt_one hlam1
  have hl2_pos : fzero ≺ lam2 := OrdField.lt_trans fzero fone lam2 zero_lt_one hlam2
  have ht1 : t1 = lam1 ⊞ finv lam1 := by
    have h := congrArg (fun x => x ⊗ finv lam1) heq1
    rw [right_distrib, OrdField.one_mul, OrdField.mul_assoc, OrdField.mul_assoc,
        OrdField.mul_inv_cancel lam1 (ne_of_gt hl1_pos), mul_one, mul_one] at h
    exact h.symm
  have ht2 : t2 = lam2 ⊞ finv lam2 := by
    have h := congrArg (fun x => x ⊗ finv lam2) heq2
    rw [right_distrib, OrdField.one_mul, OrdField.mul_assoc, OrdField.mul_assoc,
        OrdField.mul_inv_cancel lam2 (ne_of_gt hl2_pos), mul_one, mul_one] at h
    exact h.symm
  -- Identity: (λ₂ + λ₂⁻¹) - (λ₁ + λ₁⁻¹) = (λ₂ - λ₁) * (1 - (λ₁ λ₂)⁻¹)
  have hdiff : t2 ⊖ t1 = (lam2 ⊖ lam1) ⊗ (fone ⊖ finv (lam1 ⊗ lam2)) := by
    rw [ht1, ht2]
    have hprod_ne : lam1 ⊗ lam2 ≠ fzero := ne_of_gt (OrdField.mul_pos _ _ hl1_pos hl2_pos)
    have h1 : lam2 ⊗ finv (lam1 ⊗ lam2) = finv lam1 := by
      have hm : (lam2 ⊗ finv (lam1 ⊗ lam2)) ⊗ (lam1 ⊗ lam2) = finv lam1 ⊗ (lam1 ⊗ lam2) := by
        rw [OrdField.mul_assoc, inv_mul_cancel hprod_ne, mul_one,
            ← OrdField.mul_assoc, inv_mul_cancel (ne_of_gt hl1_pos), OrdField.one_mul]
      have hm2 := congrArg (fun x => x ⊗ finv (lam1 ⊗ lam2)) hm
      rw [OrdField.mul_assoc, OrdField.mul_inv_cancel (lam1 ⊗ lam2) hprod_ne, mul_one, OrdField.mul_assoc, OrdField.mul_inv_cancel (lam1 ⊗ lam2) hprod_ne, mul_one] at hm2
      exact hm2
    have h2 : lam1 ⊗ finv (lam1 ⊗ lam2) = finv lam2 := by
      have hm : (lam1 ⊗ finv (lam1 ⊗ lam2)) ⊗ (lam1 ⊗ lam2) = finv lam2 ⊗ (lam1 ⊗ lam2) := by
        rw [OrdField.mul_assoc, inv_mul_cancel hprod_ne, mul_one,
            OrdField.mul_comm lam1 lam2, ← OrdField.mul_assoc, inv_mul_cancel (ne_of_gt hl2_pos), OrdField.one_mul]
      have hm2 := congrArg (fun x => x ⊗ finv (lam1 ⊗ lam2)) hm
      rw [OrdField.mul_assoc, OrdField.mul_inv_cancel (lam1 ⊗ lam2) hprod_ne, mul_one, OrdField.mul_assoc, OrdField.mul_inv_cancel (lam1 ⊗ lam2) hprod_ne, mul_one] at hm2
      exact hm2
    rw [right_distrib_sub, left_distrib_sub, left_distrib_sub, mul_one, mul_one, h1, h2]
    rw [neg_add_rev, neg_add_rev, neg_neg]
    calc OrdField.add (OrdField.add lam2 (finv lam2)) (OrdField.add (OrdField.neg lam1) (OrdField.neg (finv lam1)))
        = OrdField.add lam2 (OrdField.add (finv lam2) (OrdField.add (OrdField.neg lam1) (OrdField.neg (finv lam1)))) := OrdField.add_assoc _ _ _
      _ = OrdField.add lam2 (OrdField.add (OrdField.neg (finv lam1)) (OrdField.add (OrdField.neg lam1) (finv lam2))) := by
            rw [OrdField.add_comm (OrdField.neg lam1) (OrdField.neg (finv lam1)),
                ← OrdField.add_assoc (finv lam2), OrdField.add_comm (finv lam2) (OrdField.neg (finv lam1)),
                OrdField.add_assoc (OrdField.neg (finv lam1)), OrdField.add_comm (finv lam2)]
      _ = OrdField.add (OrdField.add lam2 (OrdField.neg (finv lam1))) (OrdField.add (OrdField.neg lam1) (finv lam2)) := (OrdField.add_assoc _ _ _).symm
  have hfac_pos : fzero ≺ fone ⊖ finv (lam1 ⊗ lam2) := by
    apply sub_pos.mpr
    have hprod_gt1 : fone ≺ lam1 ⊗ lam2 := by
      have := mul_lt_mul_of_pos_right hlam1 hl2_pos
      rw [OrdField.one_mul] at this
      exact OrdField.lt_trans fone lam2 _ hlam2 this
    have h := inv_lt_inv_of_pos zero_lt_one hprod_gt1
    have hinv1 : finv (fone : F) = fone := by
      have h0 := OrdField.mul_inv_cancel (fone : F) (ne_of_gt zero_lt_one); rwa [OrdField.one_mul] at h0
    rwa [hinv1] at h
  constructor
  · intro hlt
    have hpos : fzero ≺ (lam2 ⊖ lam1) ⊗ (fone ⊖ finv (lam1 ⊗ lam2)) := by
      rw [← hdiff]; exact sub_pos.mpr hlt
    have h := mul_lt_mul_of_pos_right hpos (inv_pos hfac_pos)
    rw [zero_mul, OrdField.mul_assoc, OrdField.mul_inv_cancel (fone ⊖ finv (lam1 ⊗ lam2)) (ne_of_gt hfac_pos), mul_one] at h
    exact sub_pos.mp h
  · intro hlt
    apply sub_pos.mp; rw [hdiff]
    exact OrdField.mul_pos _ _ (sub_pos.mpr hlt) hfac_pos

theorem dilatation_mono_le {t1 t2 lam1 lam2 : F}
    (hlam1 : fone ≺ lam1) (hlam2 : fone ≺ lam2)
    (heq1 : lam1 ⊗ lam1 ⊞ fone = t1 ⊗ lam1)
    (heq2 : lam2 ⊗ lam2 ⊞ fone = t2 ⊗ lam2) :
    t1 ≼ t2 ↔ lam1 ≼ lam2 := by
  constructor
  · intro h; apply le_of_not_gt; intro hgt
    exact not_lt_of_ge h ((dilatation_strict_mono hlam2 hlam1 heq2 heq1).mpr hgt)
  · intro h; apply le_of_not_gt; intro hgt
    exact not_lt_of_ge h ((dilatation_strict_mono hlam2 hlam1 heq2 heq1).mp hgt)

end Matrices

end PingPong
