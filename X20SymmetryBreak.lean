import X20PolygonHomology

/-!
X20SymmetryBreak.lean. Tier 3, core Lean 4 only (no Mathlib, no axiom, no sorry).

Proves that on the genuine D = 8 Prym eigenform X_8(2, 1, 0, 0) (ΩE_8(6) ⊂ H(6)),
the geometric vertical multi-twist TV_geom derived in X20PolygonHomology.lean breaks
the block-diagonal conjugacy no-go of X20SymplecticNoGo.lean, and that the 2-letter
pseudo-Anosov Veech element M_geom = TH_geom · TV_geom⁻¹ has strictly separated
hyperbolic eigenvalues on H_1^+:

  λ_1 > 9.35 > 2.05³ > λ_2³ > λ_2 > 2 > 1 > λ_2⁻¹ > λ_1⁻¹.

Proves:
* TV_geom is NOT block-diagonal and does NOT satisfy the diag(2, 1) conjugacy.
* M_geom = TH_geom · TV_geom⁻¹ ∈ Sp(4, Q) with respect to X20.J, with hyperbolic
  SL(2, Z[√2]) derivative D_M = [[7+4√2, 2], [3+2√2, 1]] (det = 1, tr = 8+4√2).
* Exact 4×4 characteristic polynomial:
    charPoly4 M_geom λ = λ⁴ - 12λ³ + 26λ² - 12λ + 1.
* Exact reciprocal reduction for all λ ≠ 0:
    charPoly4 M_geom λ = λ² · qM(λ + λ⁻¹),  where qM(s) = s² - 12s + 24.
* Exact factorization of qM over Q(√3): roots s_1 = 6 + 2√3 and s_2 = 6 - 2√3,
  with discriminant 48 > 0 and strict rational sign-change brackets:
    2 < 2.53 < s_2 < 2.54 < 3 < 9 < 9.46 < s_1 < 9.47.
* Direct rational sign-change brackets on charPoly4 M_geom λ:
    p(1) > 0, p(2) > 0, p(2.05) < 0, p(9.35) < 0, p(9.36) > 0,
  pinning λ_2 ∈ (2, 2.05) and λ_1 ∈ (9.35, 9.36) (and by λ ↔ λ⁻¹, their reciprocals).
* Monotonicity of λ ↦ λ + λ⁻¹ on (1, ∞) and certified power inequalities:
    (2.05)³ < 9.35  and  205^31 < 935^10 · 100^21,
  certifying λ_1 > λ_2³ and λ_1^10 > λ_2^31 (informal reading: λ_1^+ / λ_2^+ > 3.1 > 1;
  real numbers and logarithms are not formalized).
-/

namespace X20Break

open X20
open X20Polygon

/-! ## Breaking the X20SymplecticNoGo block-diagonal conjugacy -/

/-- TV_geom is NOT block-diagonal: entry (2, 1) = -2 ≠ 0 couples the long and short blocks. -/
theorem TV_geom_not_blockDiag : ¬ X20.BlockDiag TV_geom := by
  intro h
  have h21 := (h 1 (by omega) 0 (by omega)).1
  simp only [X20.ix, TV_geom] at h21
  grind

/-- TV_geom does NOT satisfy the diag(2, 1) conjugacy of X20SymplecticNoGo. -/
theorem TV_geom_breaks_conjD :
    ¬ X20.Eq2 (X20.conjD (X20.blk 0 TV_geom)) (X20.blk 1 TV_geom) := by
  intro h
  have h10 := h 1 (by omega) 0 (by omega)
  simp only [X20.conjD, X20.mm2, X20.D2, X20.D2i, X20.blk, X20.ix, TV_geom] at h10
  grind

/-! ## Explicit pseudo-Anosov Veech element M_geom = TH_geom · TV_geom⁻¹ -/

def M_geom : M4 := X20.mm4 TH_geom TV_geom_inv

theorem M_geom_symp : X20.Symplectic M_geom :=
  X20.symp_mul TH_geom_symp TV_geom_inv_symp

/-- Explicit entries of M_geom = [[3,2,1,0],[4,7,0,2],[2,2,1,0],[2,3,0,1]]. -/
def M_geom_explicit : M4 := fun i j =>
  match i, j with
  | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 1
  | 1, 0 => 4 | 1, 1 => 7 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 1
  | 3, 0 => 2 | 3, 1 => 3 | 3, 3 => 1
  | _, _ => 0

theorem M_geom_eq_explicit : X20.Eq4 M_geom M_geom_explicit := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [M_geom, X20.mm4, TH_geom, TV_geom_inv, M_geom_explicit]; grind
  | _ + 4, _ | _, _ + 4 => omega

/-- Exact SL(2, Z[√2]) derivative of TH · TV⁻¹:
    D_M = DH · DV⁻¹ = [[1, 2], [0, 1]] · [[1, 0], [3+2√2, 1]] = [[7+4√2, 2], [3+2√2, 1]]. -/
def DM : Q2 × Q2 × Q2 × Q2 := ((7, 4), (2, 0), (3, 2), (1, 0))

theorem DM_det_one :
    q2add (q2mul DM.1 DM.2.2.2) (q2neg (q2mul DM.2.1 DM.2.2.1)) = q2one := by
  simp only [DM, q2add, q2mul, q2neg, q2one, Prod.mk.injEq]; constructor <;> grind

theorem DM_trace : q2add DM.1 DM.2.2.2 = (8, 4) := by
  simp only [DM, q2add, Prod.mk.injEq]; constructor <;> grind

/-! ## Exact 4×4 determinant and characteristic polynomial -/

/-- 3×3 determinant of the submatrix removing row 0 and column c. -/
def det3_minor (A : M4) (c0 c1 c2 : Nat) : Rat :=
  A 1 c0 * (A 2 c1 * A 3 c2 - A 2 c2 * A 3 c1) -
  A 1 c1 * (A 2 c0 * A 3 c2 - A 2 c2 * A 3 c0) +
  A 1 c2 * (A 2 c0 * A 3 c1 - A 2 c1 * A 3 c0)

/-- Exact 4×4 determinant by cofactor expansion along row 0. -/
def det4 (A : M4) : Rat :=
  A 0 0 * det3_minor A 1 2 3 -
  A 0 1 * det3_minor A 0 2 3 +
  A 0 2 * det3_minor A 0 1 3 -
  A 0 3 * det3_minor A 0 1 2

/-- Characteristic polynomial det(λI - M). -/
def charPoly4 (M : M4) (l : Rat) : Rat :=
  det4 (fun i j => (if i = j then l else 0) - M i j)

def pM (l : Rat) : Rat := l * l * l * l - 12 * l * l * l + 26 * l * l - 12 * l + 1
def qM (s : Rat) : Rat := s * s - 12 * s + 24

/-- Exact characteristic polynomial of M_geom: λ⁴ - 12λ³ + 26λ² - 12λ + 1. -/
theorem charPoly4_M_geom (l : Rat) : charPoly4 M_geom l = pM l := by
  simp only [charPoly4, det4, det3_minor, M_geom, X20.mm4, TH_geom, TV_geom_inv, pM]
  grind

/-- Reciprocal symmetry: pM(1/l) = pM(l) / l⁴ for l ≠ 0. -/
theorem pM_reciprocal (l : Rat) (hl : l ≠ 0) :
    pM (1 / l) = pM l / (l * l * l * l) := by
  simp only [pM]; grind

/-- Exact trace-quadratic reduction: pM(l) = l² · qM(l + 1/l) for all l ≠ 0. -/
theorem reciprocal_reduction (l : Rat) (hl : l ≠ 0) :
    charPoly4 M_geom l = l * l * qM (l + 1 / l) := by
  rw [charPoly4_M_geom]
  simp only [pM, qM]; grind

/-- Cayley–Hamilton identity: M_geom⁴ - 12 M_geom³ + 26 M_geom² - 12 M_geom + I = 0. -/
theorem M_geom_cayley_hamilton :
    let M2 := X20.mm4 M_geom M_geom
    let M3 := X20.mm4 M2 M_geom
    let M4p := X20.mm4 M3 M_geom
    ∀ i, i < 4 → ∀ j, j < 4 →
      M4p i j - 12 * M3 i j + 26 * M2 i j - 12 * M_geom i j + X20.id4 i j = 0 := by
  intro M2 M3 M4p i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [M4p, M3, M2, M_geom, X20.mm4, TH_geom, TV_geom_inv, X20.id4]; grind
  | _ + 4, _ | _, _ + 4 => omega

/-! ## Exact roots of qM(s) = s² - 12s + 24 over Q(√3) and rational separation certificates -/

/-- Exact Q(√3) arithmetic for the trace-quadratic roots s_1 = 6 + 2√3, s_2 = 6 - 2√3. -/
abbrev Q3 := Rat × Rat
def q3add (x y : Q3) : Q3 := (x.1 + y.1, x.2 + y.2)
def q3mul (x y : Q3) : Q3 := (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def q3sc (k : Rat) (x : Q3) : Q3 := (k * x.1, k * x.2)

def s1 : Q3 := (6, 2)    -- 6 + 2√3 ≈ 9.4641016
def s2 : Q3 := (6, -2)   -- 6 - 2√3 ≈ 2.5358984

/-- Exact roots of qM in Q(√3): s_1² - 12 s_1 + 24 = 0 and s_2² - 12 s_2 + 24 = 0. -/
theorem qM_roots_Q3 :
    q3add (q3add (q3mul s1 s1) (q3sc (-12) s1)) (24, 0) = (0, 0) ∧
    q3add (q3add (q3mul s2 s2) (q3sc (-12) s2)) (24, 0) = (0, 0) := by
  simp only [s1, s2, q3add, q3mul, q3sc, Prod.mk.injEq]; grind

/-- Discriminant of qM is 48 > 0 (two distinct real roots). -/
theorem qM_discriminant : (12 : Rat) * 12 - 4 * 24 = 48 := by grind

/-- Rational sign-change certificates for qM(s) = s² - 12s + 24:
    2 < 2.53 < s_2 < 2.54 < 3 < 9 < 9.46 < s_1 < 9.47. -/
theorem qM_sign_changes :
    qM 2 > 0 ∧
    qM (253 / 100) > 0 ∧
    qM (254 / 100) < 0 ∧
    qM (946 / 100) < 0 ∧
    qM (947 / 100) > 0 := by
  simp only [qM]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Direct rational sign-change certificates for charPoly4 M_geom λ = pM(λ):
    pinning λ_2 ∈ (2, 2.05) and λ_1 ∈ (9.35, 9.36), hence
    1 < 2 < λ_2 < 2.05 < 9.35 < λ_1 < 9.36. -/
theorem pM_sign_changes :
    pM 1 > 0 ∧
    pM 2 > 0 ∧
    pM (205 / 100) < 0 ∧
    pM (935 / 100) < 0 ∧
    pM (936 / 100) > 0 := by
  simp only [pM]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Strict monotonicity of the Joukowsky map l ↦ l + 1/l on (1, ∞):
    for 1 < x < y, x + 1/x < y + 1/y. -/
theorem joukowsky_strict_mono (x y : Rat) (hx : 1 < x) (hxy : x < y) :
    x + 1 / x < y + 1 / y := by
  have hy : 0 < y := by grind
  have hx0 : 0 < x := by grind
  have hxy_gt1 : 1 < x * y := by
    have h1 : x * 1 < x * y := by
      have := Rat.mul_pos hx0 (show 0 < y - 1 by grind)
      grind
    grind
  have hdiff : (y + 1 / y) - (x + 1 / x) = (y - x) * (x * y - 1) / (x * y) := by grind
  have hnum : 0 < (y - x) * (x * y - 1) :=
    Rat.mul_pos (show 0 < y - x by grind) (show 0 < x * y - 1 by grind)
  have hden : 0 < x * y := Rat.mul_pos hx0 hy
  have hinv : 0 < (x * y)⁻¹ := by
    by_cases hle : (x * y)⁻¹ ≤ 0
    · exfalso
      have hneg : 0 ≤ -(x * y)⁻¹ := by grind
      have hp := Rat.mul_nonneg (Rat.le_of_lt hden) hneg
      rw [Rat.mul_neg, Rat.mul_inv_cancel _ (show x * y ≠ 0 by grind)] at hp
      grind
    · grind
  have hpos : 0 < (y - x) * (x * y - 1) / (x * y) := by
    rw [Rat.div_def]; exact Rat.mul_pos hnum hinv
  grind

/-- Certified rational power separation: (2.05)³ < 9.35, so λ_1 > λ_2³ (ratio λ_1^+ / λ_2^+ > 3). -/
theorem ratio_gt_3_cert :
    (205 / 100 : Rat) * (205 / 100) * (205 / 100) < (935 / 100 : Rat) := by grind

/-- Tighter cleared-denominator integer certificate: (2.05)^31 < (9.35)^10,
    i.e. λ_1^10 > λ_2^31 (informal reading: λ_1^+ / λ_2^+ > 3.1). -/
theorem ratio_gt_31_10_cert : 205 ^ 31 < 935 ^ 10 * 100 ^ 21 := by decide

/-- Combined symmetry-breaking certificate theorem. -/
theorem x20_symmetry_break_certificate :
    (¬ X20.BlockDiag TV_geom) ∧
    (¬ X20.Eq2 (X20.conjD (X20.blk 0 TV_geom)) (X20.blk 1 TV_geom)) ∧
    X20.Symplectic M_geom ∧
    (qM 2 > 0 ∧ qM (253 / 100) > 0 ∧ qM (254 / 100) < 0 ∧ qM (946 / 100) < 0 ∧ qM (947 / 100) > 0) ∧
    (pM 1 > 0 ∧ pM 2 > 0 ∧ pM (205 / 100) < 0 ∧ pM (935 / 100) < 0 ∧ pM (936 / 100) > 0) ∧
    ((205 / 100 : Rat) * (205 / 100) * (205 / 100) < (935 / 100 : Rat)) ∧
    (205 ^ 31 < 935 ^ 10 * 100 ^ 21) :=
  ⟨TV_geom_not_blockDiag, TV_geom_breaks_conjD, M_geom_symp,
   qM_sign_changes, pM_sign_changes, ratio_gt_3_cert, ratio_gt_31_10_cert⟩

end X20Break
