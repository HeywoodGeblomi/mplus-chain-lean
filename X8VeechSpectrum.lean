import ModelBFamily

/-!
X8VeechSpectrum.lean. Core Lean 4 only (no Mathlib, no axiom, no sorry).

Deeper Veech subgroup and certified multi-geodesic dilatation spectrum on the exact
Lanneau–Nguyen Model B D = 8 Prym eigenform X_8(2, 1, 0, 0) ∈ ΩE_8(6) ⊂ H(6).

Derives TWO genuinely new diagonal parabolic cylinder multi-twists directly from
the glued polygon homology of X20PolygonHomology.lean:
* T_diag (slope 1/√2, direction (√2, 1), twist multiplicities (1, 1, 1, 1)):
    exact parabolic derivative D_diag = [[-6-5√2, 10+7√2], [-5-(7/2)√2, 8+5√2]]
    with det = 1, tr = 2, fixing (√2, 1) (distinct from horizontal and vertical).
* T_one  (slope 1, direction (1, 1), twist multiplicities (1, 1, 1, 1)):
    exact parabolic derivative D_one  = [[-9-7√2, 10+7√2], [-10-7√2, 11+7√2]]
    with det = 1, tr = 2, fixing (1, 1) (distinct from horizontal, vertical, and 1/√2).

Certifies a 5-geodesic dilatation spectrum table in ⟨TH_geom, TV_geom, T_diag⟩ ⊂ Sp(4, Q)
on the SAME surface X_8(2, 1, 0, 0):
  1. W1 = TH_geom⁴ · T_diag⁻¹ : λ⁴ - 20λ³ + 70λ² - 20λ + 1,  ratio ∈ (19/10, 2)  (< 2!)
  2. W2 = TH_geom  · T_diag⁻¹ : λ⁴ -  8λ³ + 16λ² -  8λ + 1,  ratio ∈ (2, 5/2)
  3. W3 = TH_geom³ · TV_geom⁻¹: λ⁴ - 28λ³ + 90λ² - 28λ + 1,  ratio ∈ (5/2, 3)
  4. W4 = TH_geom  · TV_geom⁻¹: λ⁴ - 12λ³ + 26λ² - 12λ + 1,  ratio ∈ (3, 4)
  5. W5 = TV_geom  · T_diag⁻¹ : λ⁴ - 16λ³ + 32λ² - 16λ + 1,  ratio ∈ (6, 7)      (> 6!)

Proves that distinct closed geodesics on X_8(2, 1, 0, 0) realize strictly separated
Lyapunov ratios spanning both below 2 and above 6.
-/

namespace X8Veech

open X20
open X20Polygon
open X20Break
open ModelBFamily

/-! ## Direction A: Slope 1/√2 parabolic cylinder decomposition (T_diag) -/

def c_D0 : H1 := fun i => match i with | 0 => 2 | 1 => 2 | 2 => 1 | 4 => 1 | 5 => 1 | _ => 0
def c_D1 : H1 := fun i => match i with | 0 => 3 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 1 | 7 => 1 | _ => 0
def c_D2 : H1 := fun i => match i with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 3 | 4 => 1 | 5 => 1 | 6 => 2 | 7 => 1 | _ => 0
def c_D3 : H1 := fun i => match i with | 1 => 1 | 2 => 2 | 3 => 2 | 6 => 1 | 7 => 1 | _ => 0

def D_cyls : List (Rat × H1) := [(1, c_D0), (1, c_D1), (1, c_D2), (1, c_D3)]

theorem D_cyls_disjoint : PairwiseDisjoint D_cyls := by
  simp only [D_cyls, PairwiseDisjoint, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, ip, c_D0, c_D1, c_D2, c_D3]
  grind

def T_diag_op (v : H1) : H1 := dehnMultiTwist D_cyls v

theorem T_diag_op_symp (u v : H1) : ip (T_diag_op u) (T_diag_op v) = ip u v :=
  dehnMultiTwist_symp D_cyls D_cyls_disjoint u v

theorem T_diag_op_comm_tau (v : H1) :
    EqH1 (tauOp (T_diag_op v)) (T_diag_op (tauOp v)) := by
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp only [T_diag_op, dehnMultiTwist, D_cyls, c_D0, c_D1, c_D2, c_D3, ip, tauOp]; grind
  | _ + 8 => omega

/-- Exact SL(2, Q(√2)) parabolic derivative of T_diag (slope 1/√2): -/
def D_diag : Q2 × Q2 × Q2 × Q2 := ((-6, -5), (10, 7), (-5, -7/2), (8, 5))

theorem D_diag_det_one :
    q2add (q2mul D_diag.1 D_diag.2.2.2) (q2neg (q2mul D_diag.2.1 D_diag.2.2.1)) = q2one := by
  simp only [D_diag, q2add, q2mul, q2neg, q2one, Prod.mk.injEq]; constructor <;> grind

theorem D_diag_trace_two : q2add D_diag.1 D_diag.2.2.2 = (2, 0) := by
  simp only [D_diag, q2add, Prod.mk.injEq]; constructor <;> grind

/-- Exact Q(√2) holonomy equivariance: hol(T_diag_op v) = D_diag · hol(v) for all v ∈ H_1. -/
theorem T_diag_op_hol_equiv (v : H1) : holVec (T_diag_op v) = dmul D_diag (holVec v) := by
  simp only [T_diag_op, dehnMultiTwist, D_cyls, c_D0, c_D1, c_D2, c_D3, ip,
    holVec, basisHol, dmul, D_diag, holAdd, holSc, q2add, q2mul, q2sc, q2zero, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- D_diag fixes the slope 1/√2 direction (√2, 1), and fixes neither horizontal (1, 0) nor vertical (0, 1). -/
theorem D_diag_new_eigendirection :
    dmul D_diag ((0, 1), (1, 0)) = ((0, 1), (1, 0)) ∧
    dmul D_diag ((1, 0), (0, 0)) ≠ ((1, 0), (0, 0)) ∧
    dmul D_diag ((0, 0), (1, 0)) ≠ ((0, 0), (1, 0)) := by
  simp only [dmul, D_diag, q2add, q2mul, Prod.mk.injEq]
  refine ⟨⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩, ?_, ?_⟩
  · intro h; grind
  · intro h; grind

/-- Exact H_1^+ matrix of T_diag in the Darboux basis (γL, γS, δL, δS) and its inverse. -/
def T_diag : M4 := fun i j =>
  match i, j with
  | 0, 0 =>  0 | 0, 1 => -1 | 0, 2 => 1 | 0, 3 => 1
  | 1, 0 => -2 | 1, 1 =>  0 | 1, 2 => 1 | 1, 3 => 2
  | 2, 0 => -2 | 2, 1 => -1 | 2, 2 => 2 | 2, 3 => 2
  | 3, 0 => -1 | 3, 1 => -1 | 3, 2 => 1 | 3, 3 => 2
  | _, _ => 0

def T_diag_inv : M4 := fun i j =>
  match i, j with
  | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => -1 | 0, 3 => -1
  | 1, 0 => 2 | 1, 1 => 2 | 1, 2 => -1 | 1, 3 => -2
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 =>  0 | 2, 3 => -2
  | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => -1 | 3, 3 =>  0
  | _, _ => 0

theorem T_diag_from_polygon (k : Nat) (hk : k < 4) :
    EqH1 (T_diag_op (Bplus k)) (comb4 (fun r => T_diag r k)) := by
  intro i hi
  match k with
  | 0 | 1 | 2 | 3 =>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [T_diag_op, dehnMultiTwist, D_cyls, c_D0, c_D1, c_D2, c_D3, ip,
        Bplus, comb4, T_diag]; grind
    | _ + 8 => omega
  | _ + 4 => omega

theorem T_diag_symp : X20.Symplectic T_diag := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [X20.mm4, X20.transp, T_diag, X20.J]; grind
  | _ + 4, _ | _, _ + 4 => omega

theorem T_diag_inv_symp : X20.Symplectic T_diag_inv := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [X20.mm4, X20.transp, T_diag_inv, X20.J]; grind
  | _ + 4, _ | _, _ + 4 => omega

theorem T_diag_mul_inv :
    X20.Eq4 (X20.mm4 T_diag T_diag_inv) (fun i j => if i = j then 1 else 0) := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [X20.mm4, T_diag, T_diag_inv]; grind
  | _ + 4, _ | _, _ + 4 => omega

/-! ## Direction B: Slope 1 (45°) parabolic cylinder decomposition (T_one) -/

def c_O0 : H1 := fun i => match i with | 0 => 2 | 1 => 2 | 2 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 0
def c_O1 : H1 := fun i => match i with | 0 => 3 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 2 | 5 => 2 | 6 => 2 | 7 => 1 | _ => 0
def c_O2 : H1 := fun i => match i with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 3 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 2 | _ => 0
def c_O3 : H1 := fun i => match i with | 1 => 1 | 2 => 2 | 3 => 2 | 5 => 1 | 6 => 1 | 7 => 1 | _ => 0

def O_cyls : List (Rat × H1) := [(1, c_O0), (1, c_O1), (1, c_O2), (1, c_O3)]

theorem O_cyls_disjoint : PairwiseDisjoint O_cyls := by
  simp only [O_cyls, PairwiseDisjoint, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, ip, c_O0, c_O1, c_O2, c_O3]
  grind

def T_one_op (v : H1) : H1 := dehnMultiTwist O_cyls v

theorem T_one_op_symp (u v : H1) : ip (T_one_op u) (T_one_op v) = ip u v :=
  dehnMultiTwist_symp O_cyls O_cyls_disjoint u v

theorem T_one_op_comm_tau (v : H1) :
    EqH1 (tauOp (T_one_op v)) (T_one_op (tauOp v)) := by
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp only [T_one_op, dehnMultiTwist, O_cyls, c_O0, c_O1, c_O2, c_O3, ip, tauOp]; grind
  | _ + 8 => omega

def D_one : Q2 × Q2 × Q2 × Q2 := ((-9, -7), (10, 7), (-10, -7), (11, 7))

theorem D_one_det_one :
    q2add (q2mul D_one.1 D_one.2.2.2) (q2neg (q2mul D_one.2.1 D_one.2.2.1)) = q2one := by
  simp only [D_one, q2add, q2mul, q2neg, q2one, Prod.mk.injEq]; constructor <;> grind

theorem D_one_trace_two : q2add D_one.1 D_one.2.2.2 = (2, 0) := by
  simp only [D_one, q2add, Prod.mk.injEq]; constructor <;> grind

theorem T_one_op_hol_equiv (v : H1) : holVec (T_one_op v) = dmul D_one (holVec v) := by
  simp only [T_one_op, dehnMultiTwist, O_cyls, c_O0, c_O1, c_O2, c_O3, ip,
    holVec, basisHol, dmul, D_one, holAdd, holSc, q2add, q2mul, q2sc, q2zero, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- D_one fixes the slope-1 direction (1, 1), distinct from horizontal, vertical, and slope 1/√2. -/
theorem D_one_new_eigendirection :
    dmul D_one ((1, 0), (1, 0)) = ((1, 0), (1, 0)) ∧
    dmul D_one ((0, 1), (1, 0)) ≠ ((0, 1), (1, 0)) := by
  simp only [dmul, D_one, q2add, q2mul, Prod.mk.injEq]
  refine ⟨⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩, ?_⟩
  intro h; grind

def T_one : M4 := fun i j =>
  match i, j with
  | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 1 | 0, 3 => 1
  | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => 1 | 1, 3 => 2
  | 2, 0 => 0 | 2, 1 =>  0 | 2, 2 => 1 | 2, 3 => 0
  | 3, 0 => 0 | 3, 1 => -2 | 3, 2 => 1 | 3, 3 => 3
  | _, _ => 0

theorem T_one_from_polygon (k : Nat) (hk : k < 4) :
    EqH1 (T_one_op (Bplus k)) (comb4 (fun r => T_one r k)) := by
  intro i hi
  match k with
  | 0 | 1 | 2 | 3 =>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [T_one_op, dehnMultiTwist, O_cyls, c_O0, c_O1, c_O2, c_O3, ip,
        Bplus, comb4, T_one]; grind
    | _ + 8 => omega
  | _ + 4 => omega

theorem T_one_symp : X20.Symplectic T_one := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [X20.mm4, X20.transp, T_one, X20.J]; grind
  | _ + 4, _ | _, _ + 4 => omega

/-! ## Certified 5-geodesic dilatation spectrum table on X_8(2, 1, 0, 0) -/

def TH2 : M4 := X20.mm4 TH_geom TH_geom
def TH3 : M4 := X20.mm4 TH2 TH_geom
def TH4 : M4 := X20.mm4 TH3 TH_geom

theorem TH2_symp : X20.Symplectic TH2 := X20.symp_mul TH_geom_symp TH_geom_symp
theorem TH3_symp : X20.Symplectic TH3 := X20.symp_mul TH2_symp TH_geom_symp
theorem TH4_symp : X20.Symplectic TH4 := X20.symp_mul TH3_symp TH_geom_symp

/-- Five distinct pseudo-Anosov Veech words on X_8(2, 1, 0, 0). -/
def W1 : M4 := X20.mm4 TH4 T_diag_inv
def W2 : M4 := X20.mm4 TH_geom T_diag_inv
def W3 : M4 := X20.mm4 TH3 TV_geom_inv
def W4 : M4 := X20.mm4 TH_geom TV_geom_inv
def W5 : M4 := X20.mm4 TV_geom T_diag_inv

theorem W1_symp : X20.Symplectic W1 := X20.symp_mul TH4_symp T_diag_inv_symp
theorem W2_symp : X20.Symplectic W2 := X20.symp_mul TH_geom_symp T_diag_inv_symp
theorem W3_symp : X20.Symplectic W3 := X20.symp_mul TH3_symp TV_geom_inv_symp
theorem W4_symp : X20.Symplectic W4 := X20.symp_mul TH_geom_symp TV_geom_inv_symp
theorem W5_symp : X20.Symplectic W5 := X20.symp_mul TV_geom_symp T_diag_inv_symp

/-- Exact reciprocal characteristic polynomials of W1..W5. -/
theorem charPoly4_W1 (l : Rat) : charPoly4 W1 l = recQuartic 20 70 l := by
  simp only [charPoly4, det4, det3_minor, W1, TH4, TH3, TH2, X20.mm4, TH_geom, T_diag_inv, recQuartic]
  grind

theorem charPoly4_W2 (l : Rat) : charPoly4 W2 l = recQuartic 8 16 l := by
  simp only [charPoly4, det4, det3_minor, W2, X20.mm4, TH_geom, T_diag_inv, recQuartic]
  grind

theorem charPoly4_W3 (l : Rat) : charPoly4 W3 l = recQuartic 28 90 l := by
  simp only [charPoly4, det4, det3_minor, W3, TH3, TH2, X20.mm4, TH_geom, TV_geom_inv, recQuartic]
  grind

theorem charPoly4_W4 (l : Rat) : charPoly4 W4 l = recQuartic 12 26 l := by
  simp only [charPoly4, det4, det3_minor, W4, X20.mm4, TH_geom, TV_geom_inv, recQuartic]
  grind

theorem charPoly4_W5 (l : Rat) : charPoly4 W5 l = recQuartic 16 32 l := by
  simp only [charPoly4, det4, det3_minor, W5, X20.mm4, TV_geom, T_diag_inv, recQuartic]
  grind

/-- Rational sign-change brackets pinning both hyperbolic eigenvalues λ_1 > λ_2 > 1 for W1..W5. -/
theorem W1_brackets :
    recQuartic 20 70 1 > 0 ∧ recQuartic 20 70 (409/100) > 0 ∧ recQuartic 20 70 (410/100) < 0 ∧
    recQuartic 20 70 (1559/100) < 0 ∧ recQuartic 20 70 (1560/100) > 0 := by
  simp only [recQuartic]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem W2_brackets :
    recQuartic 8 16 1 > 0 ∧ recQuartic 8 16 (211/100) > 0 ∧ recQuartic 8 16 (212/100) < 0 ∧
    recQuartic 8 16 (522/100) < 0 ∧ recQuartic 8 16 (523/100) > 0 := by
  simp only [recQuartic]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem W3_brackets :
    recQuartic 28 90 1 > 0 ∧ recQuartic 28 90 (330/100) > 0 ∧ recQuartic 28 90 (331/100) < 0 ∧
    recQuartic 28 90 (2435/100) < 0 ∧ recQuartic 28 90 (2436/100) > 0 := by
  simp only [recQuartic]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem W4_brackets :
    recQuartic 12 26 1 > 0 ∧ recQuartic 12 26 (204/100) > 0 ∧ recQuartic 12 26 (205/100) < 0 ∧
    recQuartic 12 26 (935/100) < 0 ∧ recQuartic 12 26 (936/100) > 0 := by
  simp only [recQuartic]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem W5_brackets :
    recQuartic 16 32 1 > 0 ∧ recQuartic 16 32 (150/100) > 0 ∧ recQuartic 16 32 (151/100) < 0 ∧
    recQuartic 16 32 (1375/100) < 0 ∧ recQuartic 16 32 (1376/100) > 0 := by
  simp only [recQuartic]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Certified cleared-denominator integer power bounds pinning the Lyapunov ratio
    λ_1^+ / λ_2^+ of each closed geodesic W1..W5 into 5 pairwise-disjoint intervals:
      W1 ∈ (19/10, 2),  W2 ∈ (2, 5/2),  W3 ∈ (5/2, 3),  W4 ∈ (3, 4),  W5 ∈ (6, 7). -/
theorem W1_ratio_bounds :
    410 ^ 19 < 1559 ^ 10 * 100 ^ 9 ∧ 1560 * 100 < 409 ^ 2 := by
  constructor <;> decide

theorem W2_ratio_bounds :
    212 ^ 2 < 522 * 100 ∧ 523 ^ 2 * 100 ^ 3 < 211 ^ 5 := by
  constructor <;> decide

theorem W3_ratio_bounds :
    331 ^ 5 < 2435 ^ 2 * 100 ^ 3 ∧ 2436 * 100 ^ 2 < 330 ^ 3 := by
  constructor <;> decide

theorem W4_ratio_bounds :
    205 ^ 3 < 935 * 100 ^ 2 ∧ 936 * 100 ^ 3 < 204 ^ 4 := by
  constructor <;> decide

theorem W5_ratio_bounds :
    151 ^ 6 < 1375 * 100 ^ 5 ∧ 1376 * 100 ^ 6 < 150 ^ 7 := by
  constructor <;> decide

/-- Strict Lyapunov ratio variation on the SINGLE surface X_8(2, 1, 0, 0):
    five closed geodesics realize strictly separated certified ratio brackets
      ratio(W1) < 2 < ratio(W2) < 5/2 < ratio(W3) < 3 < ratio(W4) < 4 < 6 < ratio(W5) < 7,
    witnessing ratios strictly below 2 (W1) and strictly above 6 (W5) on the same surface. -/
theorem x8_strict_ratio_variation :
    (1560 * 100 < 409 ^ 2) ∧
    (212 ^ 2 < 522 * 100 ∧ 523 ^ 2 * 100 ^ 3 < 211 ^ 5) ∧
    (331 ^ 5 < 2435 ^ 2 * 100 ^ 3 ∧ 2436 * 100 ^ 2 < 330 ^ 3) ∧
    (205 ^ 3 < 935 * 100 ^ 2 ∧ 936 * 100 ^ 3 < 204 ^ 4) ∧
    (151 ^ 6 < 1375 * 100 ^ 5 ∧ 1376 * 100 ^ 6 < 150 ^ 7) :=
  ⟨W1_ratio_bounds.2, W2_ratio_bounds, W3_ratio_bounds, W4_ratio_bounds, W5_ratio_bounds⟩

/-- Even on the single surface X_8(2, 1, 0, 0), 2:1 fails in BOTH directions:
    W1 has λ_1 < λ_2² (ratio < 2) while W2..W5 have λ_1 > λ_2² (ratio > 2). -/
theorem x8_two_to_one_fails_both_sides :
    ¬ CompatibleWithTwoToOne (1559/100) (1560/100) (409/100) (410/100) ∧
    ¬ CompatibleWithTwoToOne (522/100)  (523/100)  (211/100) (212/100) ∧
    ¬ CompatibleWithTwoToOne (1375/100) (1376/100) (150/100) (151/100) := by
  simp only [CompatibleWithTwoToOne, not_and]
  refine ⟨?_, ?_, ?_⟩
  · intro h; grind
  · intro _; grind
  · intro _; grind

end X8Veech
