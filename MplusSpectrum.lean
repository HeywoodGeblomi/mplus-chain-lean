import MplusChain

/-!
MplusSpectrum.lean. Tier 1: the full algebraic spectrum of the stored blocks
P, Q and A over Z[√3]. No Mathlib, no axiom, no sorry.

Builds on the frozen MplusChain.lean (imported unchanged). Z3 = Int × Int encodes a + b√3.

Proves:
* Z[√3] ring laws, the norm N(a + b√3) = a² - 3b² and its multiplicativity, N(u) = 1,
  u * conj u = 1, and that Z[√3] has no zero divisors (from a² = 3b² → a = b = 0, by
  3-adic descent on Nat).
* det P = det Q = det A = 1.
* charPoly P λ = λ² + 14λ + 1 = (λ + u²)(λ + u⁻²),
  charPoly Q λ = λ² + 4λ + 1 = (λ + u)(λ + u⁻¹),
  charPoly A λ = λ² - 52λ + 1 = (λ - u³)(λ - u⁻³).
* Eigenvalue uniqueness: any λ in Z[√3] with a nonzero eigenvector is one of the two roots.
* Exact dominance: |λ_max| > 1 > |λ_min| in the Z[√3] order, and
  |λ_max P| = u² = |λ_max Q|², |λ_max A| = u³ = |λ_max Q|³ (exact 2:1 and 3:1 power
  identities, no real logarithm needed).

Does NOT prove: anything geometric. These are the stored toy-sign matrices of
MplusChain.lean; the exact 2:1 is a toy-sign artifact (see README).
-/

namespace MplusSpectrum

open LucasMplus

/-! ## Ring operations on Z[√3] -/

def zero : Z3 := (0, 0)
def one : Z3 := (1, 0)
def neg (p : Z3) : Z3 := (-p.1, -p.2)
def sub (p q : Z3) : Z3 := (p.1 - q.1, p.2 - q.2)
def conj (p : Z3) : Z3 := (p.1, -p.2)
def nrm (p : Z3) : Int := p.1 * p.1 - 3 * p.2 * p.2

theorem mul_comm' (p q : Z3) : mul p q = mul q p := by
  cases p; cases q; simp only [mul, Prod.mk.injEq]
  constructor <;> ac_rfl

theorem mul_assoc' (p q r : Z3) : mul (mul p q) r = mul p (mul q r) := by
  cases p; cases q; cases r; simp only [mul, Prod.mk.injEq]; constructor <;> grind

theorem one_mul' (p : Z3) : mul one p = p := by
  cases p; simp [mul, one]

theorem mul_one' (p : Z3) : mul p one = p := by
  cases p; simp [mul, one]

theorem mul_add' (p q r : Z3) : mul p (add q r) = add (mul p q) (mul p r) := by
  cases p; cases q; cases r; simp only [mul, add, Prod.mk.injEq]; constructor <;> grind

theorem add_comm' (p q : Z3) : add p q = add q p := by
  cases p; cases q; simp only [add, Prod.mk.injEq]; omega

theorem add_assoc' (p q r : Z3) : add (add p q) r = add p (add q r) := by
  cases p; cases q; cases r; simp only [add, Prod.mk.injEq]; omega

theorem add_zero' (p : Z3) : add p zero = p := by
  cases p; simp [add, zero]

theorem add_neg' (p : Z3) : add p (neg p) = zero := by
  cases p; simp [add, neg, zero]; omega

theorem sub_eq' (p q : Z3) : sub p q = add p (neg q) := by
  cases p; cases q; simp [sub, add, neg, Int.sub_eq_add_neg]

theorem mul_neg' (p q : Z3) : mul p (neg q) = neg (mul p q) := by
  cases p; cases q; simp only [mul, neg, Prod.mk.injEq]; constructor <;> grind

theorem neg_mul' (p q : Z3) : mul (neg p) q = neg (mul p q) := by
  cases p; cases q; simp only [mul, neg, Prod.mk.injEq]; constructor <;> grind

theorem neg_neg' (p : Z3) : neg (neg p) = p := by
  cases p; simp [neg]

theorem mul_sub' (p q r : Z3) : mul p (sub q r) = sub (mul p q) (mul p r) := by
  rw [sub_eq', mul_add', mul_neg', sub_eq']

theorem conj_mul (p q : Z3) : conj (mul p q) = mul (conj p) (conj q) := by
  cases p; cases q; simp only [mul, conj, Prod.mk.injEq]; constructor <;> grind

theorem conj_conj (p : Z3) : conj (conj p) = p := by
  cases p; simp [conj]

theorem nrm_conj (p : Z3) : nrm (conj p) = nrm p := by
  cases p; simp only [nrm, conj]; grind

/-- N(p) as the product p * conj p. -/
theorem mul_conj_eq_nrm (p : Z3) : mul p (conj p) = (nrm p, 0) := by
  cases p; simp only [mul, conj, nrm, Prod.mk.injEq]; constructor <;> grind

/-- Multiplicativity of the norm. -/
theorem nrm_mul (p q : Z3) : nrm (mul p q) = nrm p * nrm q := by
  cases p; cases q; simp only [mul, nrm]; grind

theorem nrm_u : nrm u = 1 := by decide
theorem u_mul_conj : mul u (conj u) = one := by decide

def uinv : Z3 := conj u
def uinv2 : Z3 := mul uinv uinv
def uinv3 : Z3 := mul uinv uinv2

theorem uinv_val : uinv = (2, -1) := by decide
theorem uinv2_val : uinv2 = (7, -4) := by decide
theorem uinv3_val : uinv3 = (26, -15) := by decide

theorem u_uinv : mul u uinv = one := u_mul_conj
theorem u2_uinv2 : mul u2 uinv2 = one := by decide
theorem u3_uinv3 : mul u3 uinv3 = one := by decide

/-! ## No zero divisors, by 3-adic descent -/

theorem three_dvd_of_three_dvd_sq (n : Nat) (h : 3 ∣ n * n) : 3 ∣ n := by
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · exact Nat.dvd_of_mod_eq_zero h0
  · exfalso
    have : n * n % 3 = 1 := by rw [Nat.mul_mod, h1]
    have h3 : n * n % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    omega
  · exfalso
    have : n * n % 3 = 1 := by rw [Nat.mul_mod, h2]
    have h3 : n * n % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    omega

/-- Descent: if a² = 3 b² in Nat then a = 0. -/
theorem descent : ∀ s a b : Nat, a + b = s → a * a = 3 * (b * b) → a = 0 := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b hs hab
    by_cases ha : a = 0
    · exact ha
    · have h3a : 3 ∣ a * a := ⟨b * b, hab⟩
      obtain ⟨a', ha'⟩ := three_dvd_of_three_dvd_sq a h3a
      have hb2 : b * b = 3 * (a' * a') := by
        have : 3 * (b * b) = 3 * (3 * (a' * a')) := by rw [← hab, ha']; grind
        omega
      have h3b : 3 ∣ b * b := ⟨a' * a', hb2⟩
      obtain ⟨b', hb'⟩ := three_dvd_of_three_dvd_sq b h3b
      have hrec : a' * a' = 3 * (b' * b') := by
        have : 3 * (3 * (a' * a')) = 3 * (3 * (3 * (b' * b'))) := by
          rw [← hb2, hb']; grind
        omega
      have hlt : a' + b' < s := by omega
      have := ih (a' + b') hlt a' b' rfl hrec
      omega

/-- a² = 3 b² in Int forces a = b = 0. -/
theorem sq_eq_three_sq (a b : Int) (h : a * a = 3 * (b * b)) : a = 0 ∧ b = 0 := by
  have hn : a.natAbs * a.natAbs = 3 * (b.natAbs * b.natAbs) := by
    have h1 : (a * a).natAbs = (3 * (b * b)).natAbs := by rw [h]
    simpa [Int.natAbs_mul] using h1
  have ha := descent (a.natAbs + b.natAbs) a.natAbs b.natAbs rfl hn
  have hb : b.natAbs = 0 := by
    rw [ha] at hn
    have : b.natAbs * b.natAbs = 0 := by omega
    have h2 := Nat.mul_eq_zero.mp this
    omega
  exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb⟩

theorem nrm_eq_zero (p : Z3) (h : nrm p = 0) : p = zero := by
  cases p with
  | mk a b =>
    have hab : a * a = 3 * (b * b) := by simp only [nrm] at h; grind
    obtain ⟨ha, hb⟩ := sq_eq_three_sq a b hab
    simp [zero, ha, hb]

theorem mul_eq_zero (p q : Z3) (h : mul p q = zero) : p = zero ∨ q = zero := by
  have hn : nrm p * nrm q = 0 := by rw [← nrm_mul, h]; decide
  rcases Int.mul_eq_zero.mp hn with h1 | h2
  · exact Or.inl (nrm_eq_zero p h1)
  · exact Or.inr (nrm_eq_zero q h2)

theorem mul_left_cancel_ne_zero (c x y : Z3) (hc : c ≠ zero) (h : mul c x = mul c y) : x = y := by
  have hd : mul c (sub x y) = zero := by
    rw [mul_sub', h, sub_eq']; exact add_neg' _
  rcases mul_eq_zero c (sub x y) hd with h1 | h2
  · exact absurd h1 hc
  · cases x; cases y; simp only [sub, zero, Prod.mk.injEq] at h2; simp; omega

/-! ## 2×2 matrices over Z[√3] and over Int -/

abbrev M2 := Int × Int × Int × Int

def tr (m : M2) : Int := m.1 + m.2.2.2
def det (m : M2) : Int := m.1 * m.2.2.2 - m.2.1 * m.2.2.1

theorem det_P : det P = 1 := by decide
theorem det_Q : det Q = 1 := by decide
theorem det_A : det A = 1 := by decide

/-- Characteristic polynomial λ² - tr λ + det, evaluated in Z[√3]. -/
def charPoly (m : M2) (l : Z3) : Z3 :=
  add (sub (mul l l) (sc (tr m) l)) (sc (det m) one)

theorem charPoly_P (l : Z3) : charPoly P l = add (add (mul l l) (sc 14 l)) one := by
  have ht : tr P = -14 := by decide
  have hd : det P = 1 := by decide
  simp only [charPoly, ht, hd]
  cases l; simp only [sub, add, sc, mul, one, Prod.mk.injEq]; constructor <;> omega

theorem charPoly_Q (l : Z3) : charPoly Q l = add (add (mul l l) (sc 4 l)) one := by
  have ht : tr Q = -4 := by decide
  have hd : det Q = 1 := by decide
  simp only [charPoly, ht, hd]
  cases l; simp only [sub, add, sc, mul, one, Prod.mk.injEq]; constructor <;> omega

theorem charPoly_A (l : Z3) : charPoly A l = add (sub (mul l l) (sc 52 l)) one := by
  have ht : tr A = 52 := by decide
  have hd : det A = 1 := by decide
  simp only [charPoly, ht, hd]
  cases l; simp only [sub, add, sc, mul, one, Prod.mk.injEq]; constructor <;> omega

/-- (λ - r)(λ - s) expanded. -/
theorem factor_expand (l r s : Z3) :
    mul (sub l r) (sub l s) = add (sub (mul l l) (mul (add r s) l)) (mul r s) := by
  cases l; cases r; cases s
  simp only [sub, add, mul, Prod.mk.injEq]; constructor <;> grind

theorem factor_P (l : Z3) : charPoly P l = mul (add l u2) (add l uinv2) := by
  rw [charPoly_P]
  have e1 : add l u2 = sub l (neg u2) := by rw [sub_eq', neg_neg']
  have e2 : add l uinv2 = sub l (neg uinv2) := by rw [sub_eq', neg_neg']
  rw [e1, e2, factor_expand]
  have hs : add (neg u2) (neg uinv2) = (-14, 0) := by decide
  have hp : mul (neg u2) (neg uinv2) = one := by decide
  rw [hs, hp]
  cases l; simp only [sub, add, sc, mul, one, Prod.mk.injEq]; constructor <;> grind

theorem factor_Q (l : Z3) : charPoly Q l = mul (add l u) (add l uinv) := by
  rw [charPoly_Q]
  have e1 : add l u = sub l (neg u) := by rw [sub_eq', neg_neg']
  have e2 : add l uinv = sub l (neg uinv) := by rw [sub_eq', neg_neg']
  rw [e1, e2, factor_expand]
  have hs : add (neg u) (neg uinv) = (-4, 0) := by decide
  have hp : mul (neg u) (neg uinv) = one := by decide
  rw [hs, hp]
  cases l; simp only [sub, add, sc, mul, one, Prod.mk.injEq]; constructor <;> grind

theorem factor_A (l : Z3) : charPoly A l = mul (sub l u3) (sub l uinv3) := by
  rw [charPoly_A]
  rw [factor_expand]
  have hs : add u3 uinv3 = (52, 0) := by decide
  have hp : mul u3 uinv3 = one := by decide
  rw [hs, hp]
  cases l; simp only [sub, add, sc, mul, one, Prod.mk.injEq]; constructor <;> grind

/-! ## Eigenvalue uniqueness -/

/-- Scalar multiple by an integer, on Z[√3]. -/
theorem sc_eq_mul (k : Int) (p : Z3) : sc k p = mul (k, 0) p := by
  cases p; simp [sc, mul]

theorem sub_mul' (p q r : Z3) : mul (sub p q) r = sub (mul p r) (mul q r) := by
  rw [mul_comm' (sub p q) r, mul_sub', mul_comm' r p, mul_comm' r q]

theorem add_mul' (p q r : Z3) : mul (add p q) r = add (mul p r) (mul q r) := by
  rw [mul_comm' (add p q) r, mul_add', mul_comm' r p, mul_comm' r q]

theorem zero_mul' (p : Z3) : mul zero p = zero := by
  cases p; simp [mul, zero]

theorem eq_neg_of_add_eq_zero (x y : Z3) (h : add x y = zero) : x = neg y := by
  cases x; cases y; simp only [add, zero, neg, Prod.mk.injEq] at *; omega

/-- If M v = λ v with v ≠ 0, then charPoly M λ = 0 (Cayley–Hamilton elimination). -/
theorem charPoly_eq_zero_of_eigen (m : M2) (l : Z3) (v : Z3 × Z3)
    (hv : v.1 ≠ zero ∨ v.2 ≠ zero) (h : mv m v = smul l v) : charPoly m l = zero := by
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ := v
  obtain ⟨a, b, c, d⟩ := m
  have h1 : add (sc a (x1, x2)) (sc b (y1, y2)) = mul l (x1, x2) := congrArg Prod.fst h
  have h2 : add (sc c (x1, x2)) (sc d (y1, y2)) = mul l (y1, y2) := congrArg Prod.snd h
  -- e1 : (λ - a) x = b y ;  e2 : (λ - d) y = c x
  have e1 : mul (sub l (a, 0)) (x1, x2) = mul (b, 0) (y1, y2) := by
    rw [sub_mul', ← sc_eq_mul, ← sc_eq_mul, ← h1, sub_eq']
    cases l; simp only [add, neg, mul, sc, Prod.mk.injEq] at h1 ⊢
    constructor <;> grind
  have e2 : mul (sub l (d, 0)) (y1, y2) = mul (c, 0) (x1, x2) := by
    rw [sub_mul', ← sc_eq_mul, ← sc_eq_mul, ← h2, sub_eq']
    cases l; simp only [add, neg, mul, sc, Prod.mk.injEq] at h1 ⊢
    constructor <;> grind
  have key : ∀ z : Z3, mul (charPoly (a, b, c, d) l) z = zero →
      (z = (x1, x2) ∨ z = (y1, y2)) → z = zero → True := fun _ _ _ _ => trivial
  have kx : mul (charPoly (a, b, c, d) l) (x1, x2) = zero := by
    have hx : mul (sub l (d, 0)) (mul (sub l (a, 0)) (x1, x2)) =
        mul (mul (b, 0) (c, 0)) (x1, x2) := by
      rw [e1, ← mul_assoc', mul_comm' (sub l (d, 0)) (b, 0), mul_assoc', e2, ← mul_assoc']
    have hcp : charPoly (a, b, c, d) l =
        sub (mul (sub l (d, 0)) (sub l (a, 0))) (mul (b, 0) (c, 0)) := by
      simp only [charPoly, tr, det, sub, mul, add, sc, one, Prod.mk.injEq]
      constructor <;> grind
    rw [hcp, sub_eq', add_mul', neg_mul', mul_assoc', hx]
    exact add_neg' _
  have ky : mul (charPoly (a, b, c, d) l) (y1, y2) = zero := by
    have hy : mul (sub l (a, 0)) (mul (sub l (d, 0)) (y1, y2)) =
        mul (mul (c, 0) (b, 0)) (y1, y2) := by
      rw [e2, ← mul_assoc', mul_comm' (sub l (a, 0)) (c, 0), mul_assoc', e1, ← mul_assoc']
    have hcp : charPoly (a, b, c, d) l =
        sub (mul (sub l (a, 0)) (sub l (d, 0))) (mul (c, 0) (b, 0)) := by
      simp only [charPoly, tr, det, sub, mul, add, sc, one, Prod.mk.injEq]
      constructor <;> grind
    rw [hcp, sub_eq', add_mul', neg_mul', mul_assoc', hy]
    exact add_neg' _
  by_cases hc : charPoly (a, b, c, d) l = zero
  · exact hc
  · exfalso
    have zx : (x1, x2) = zero := by
      rcases mul_eq_zero _ _ kx with h' | h'
      · exact absurd h' hc
      · exact h'
    have zy : (y1, y2) = zero := by
      rcases mul_eq_zero _ _ ky with h' | h'
      · exact absurd h' hc
      · exact h'
    rcases hv with h' | h'
    · exact h' zx
    · exact h' zy

/-- A product of two factors is zero only if one factor is. Used to read off roots. -/
theorem root_of_factor (l r s : Z3) (h : mul (sub l r) (sub l s) = zero) : l = r ∨ l = s := by
  rcases mul_eq_zero _ _ h with h1 | h2
  · left; cases l; cases r; simp only [sub, zero, Prod.mk.injEq] at h1; simp; omega
  · right; cases l; cases s; simp only [sub, zero, Prod.mk.injEq] at h2; simp; omega

theorem root_of_factor_add (l r s : Z3) (h : mul (add l r) (add l s) = zero) :
    l = neg r ∨ l = neg s := by
  rcases mul_eq_zero _ _ h with h1 | h2
  · exact Or.inl (eq_neg_of_add_eq_zero _ _ h1)
  · exact Or.inr (eq_neg_of_add_eq_zero _ _ h2)

/-- Eigenvalue uniqueness for P. -/
theorem P_eigen_unique (l : Z3) (v : Z3 × Z3) (hv : v.1 ≠ zero ∨ v.2 ≠ zero)
    (h : mv P v = smul l v) : l = neg u2 ∨ l = neg uinv2 := by
  have hc := charPoly_eq_zero_of_eigen P l v hv h
  rw [factor_P] at hc
  exact root_of_factor_add _ _ _ hc

/-- Eigenvalue uniqueness for Q. -/
theorem Q_eigen_unique (l : Z3) (v : Z3 × Z3) (hv : v.1 ≠ zero ∨ v.2 ≠ zero)
    (h : mv Q v = smul l v) : l = neg u ∨ l = neg uinv := by
  have hc := charPoly_eq_zero_of_eigen Q l v hv h
  rw [factor_Q] at hc
  exact root_of_factor_add _ _ _ hc

/-- Eigenvalue uniqueness for A. -/
theorem A_eigen_unique (l : Z3) (v : Z3 × Z3) (hv : v.1 ≠ zero ∨ v.2 ≠ zero)
    (h : mv A v = smul l v) : l = u3 ∨ l = uinv3 := by
  have hc := charPoly_eq_zero_of_eigen A l v hv h
  rw [factor_A] at hc
  exact root_of_factor _ _ _ hc

/-! ## Order on Z[√3] and spectral-radius dominance -/

/-- `Pos x`: x > 0 in R, decided by signs and by comparing squares. -/
def Pos (x : Z3) : Bool :=
  if 0 ≤ x.1 then
    if 0 ≤ x.2 then decide (0 < x.1 ∨ 0 < x.2)
    else decide (3 * (x.2 * x.2) < x.1 * x.1)
  else
    if 0 ≤ x.2 then decide (x.1 * x.1 < 3 * (x.2 * x.2))
    else false

/-- `Lt x y`: x < y. -/
def Lt (x y : Z3) : Bool := Pos (sub y x)

def absZ (x : Z3) : Z3 := if Pos x then x else neg x

theorem u2_gt_one : Lt one u2 = true := by decide
theorem one_gt_uinv2 : Lt uinv2 one = true := by decide
theorem uinv2_pos : Pos uinv2 = true := by decide
theorem u_gt_one : Lt one u = true := by decide
theorem one_gt_uinv : Lt uinv one = true := by decide
theorem uinv_pos : Pos uinv = true := by decide
theorem u3_gt_one : Lt one u3 = true := by decide
theorem one_gt_uinv3 : Lt uinv3 one = true := by decide
theorem uinv3_pos : Pos uinv3 = true := by decide

/-- Absolute values of the eigenvalues. -/
theorem abs_neg_u2 : absZ (neg u2) = u2 := by decide
theorem abs_neg_uinv2 : absZ (neg uinv2) = uinv2 := by decide
theorem abs_neg_u : absZ (neg u) = u := by decide
theorem abs_neg_uinv : absZ (neg uinv) = uinv := by decide
theorem abs_u3 : absZ u3 = u3 := by decide
theorem abs_uinv3 : absZ uinv3 = uinv3 := by decide

/-- P: |λ_max| = u² > 1 > u⁻² = |λ_min|. -/
theorem P_dominance : absZ (neg u2) = u2 ∧ Lt one u2 = true ∧
    Lt uinv2 one = true ∧ absZ (neg uinv2) = uinv2 :=
  ⟨abs_neg_u2, u2_gt_one, one_gt_uinv2, abs_neg_uinv2⟩

/-- Q: |λ_max| = u > 1 > u⁻¹ = |λ_min|. -/
theorem Q_dominance : absZ (neg u) = u ∧ Lt one u = true ∧
    Lt uinv one = true ∧ absZ (neg uinv) = uinv :=
  ⟨abs_neg_u, u_gt_one, one_gt_uinv, abs_neg_uinv⟩

/-- A: |λ_max| = u³ > 1 > u⁻³ = |λ_min|. -/
theorem A_dominance : absZ u3 = u3 ∧ Lt one u3 = true ∧
    Lt uinv3 one = true ∧ absZ uinv3 = uinv3 :=
  ⟨abs_u3, u3_gt_one, one_gt_uinv3, abs_uinv3⟩

/-- Exact 2:1 power identity: |λ_max P| = |λ_max Q|². -/
theorem P_max_eq_Q_max_sq : absZ (neg u2) = mul (absZ (neg u)) (absZ (neg u)) := by decide

/-- Exact 3:1 power identity: |λ_max A| = |λ_max Q|³. -/
theorem A_max_eq_Q_max_cube :
    absZ u3 = mul (absZ (neg u)) (mul (absZ (neg u)) (absZ (neg u))) := by decide

/-- The same for the contracting eigenvalues. -/
theorem P_min_eq_Q_min_sq : absZ (neg uinv2) = mul (absZ (neg uinv)) (absZ (neg uinv)) := by decide
theorem A_min_eq_Q_min_cube :
    absZ uinv3 = mul (absZ (neg uinv)) (mul (absZ (neg uinv)) (absZ (neg uinv))) := by decide

/-- Products of paired eigenvalues are 1 (det = 1). -/
theorem eigenvalue_products : mul (neg u2) (neg uinv2) = one ∧ mul (neg u) (neg uinv) = one ∧
    mul u3 uinv3 = one := by decide

end MplusSpectrum
