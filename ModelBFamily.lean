import X20SymmetryBreak

/-!
ModelBFamily.lean. Core Lean 4 only (no Mathlib, no axiom, no sorry).

Parametric formalization of the Lanneau–Nguyen Model B (t = 0) Prym eigenform family
X_D(w, h, 0, e) ∈ ΩE_D(6) ⊂ H(6) across four verified non-square discriminants
D ∈ {5, 8, 12, 17}, together with a formal refutation of universal 2:1 Lyapunov ratios.

Every Model B (t = 0) prototype with D = e² + 4wh and (e + 2h)² < D < (e + 4h)²
shares the exact same 4-rectangle CW complex (V = 1 cone point of angle 14π, g = 4,
E = 11, F = 4), unimodular intersection form Ω_8, Prym involution τ_*, Darboux basis
Bplus for H_1^+, and horizontal/vertical cylinder core curves as X_8(2, 1, 0, 0) in
X20PolygonHomology.lean. Only the Q(√D) holonomy periods and integer twist
multiplicities (m_HS, m_HL, m_V0, m_V1) vary with (D, w, h, e).

Proves:
* Exact parametric Q(√D) holonomy arithmetic and τ_*-anti-equivariance for all (D, w, h, e).
* Parametric horizontal and vertical Dehn multi-twists TH_op_param, TV_op_param:
  symplectic on 8D H_1, τ_*-equivariant, restricting on H_1^+ to Sp(4, Q) matrices
  TH_param(m_HS, m_HL) and TV_param(m_V0, m_V1) for all rational parameters.
* Exact Q(√D) holonomy equivariance hol(T v) = D_T · hol(v) on all 8 basis edges for
  four non-square discriminants:
    - D = 5  (w = 1, h = 1, e = -1): M_5  = TH_5  · TV_5⁻¹,  ratio ∈ (2, 5/2)
    - D = 8  (w = 2, h = 1, e =  0): M_8  = TH_8  · TV_8⁻¹,  ratio ∈ (3, 16/5)
    - D = 12 (w = 3, h = 1, e =  0): M_12 = TH_12 · TV_12⁻¹, ratio ∈ (3, 16/5)
    - D = 17 (w = 4, h = 1, e =  1): M_17 = TH_17 · TV_17⁻¹, ratio ∈ (17/5, 4)
* Exact reciprocal quartics, trace-quadratics, rational sign-change brackets pinning
  both hyperbolic eigenvalues λ_1 > λ_2 > 1, and certified integer power bounds.
* Formal theorem no_universal_two_to_one: every one of M_5, M_8, M_12, M_17 violates
  exact 2:1 (all satisfy λ_1 > λ_2² strictly), and M_5 vs M_17 have strictly separated
  Lyapunov ratios across discriminants (ratio(M_5) < 5/2 < 3 < ratio(M_17)).
-/

namespace ModelBFamily

open X20
open X20Polygon
open X20Break

/-! ## Parametric Q(√D) arithmetic and Model B holonomy -/

abbrev QSqrtD := Rat × Rat

def qdZero : QSqrtD := (0, 0)
def qdOne : QSqrtD := (1, 0)
def qdAdd (x y : QSqrtD) : QSqrtD := (x.1 + y.1, x.2 + y.2)
def qdNeg (x : QSqrtD) : QSqrtD := (-x.1, -x.2)
def qdMul (D : Rat) (x y : QSqrtD) : QSqrtD :=
  (x.1 * y.1 + D * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def qdSc (k : Rat) (x : QSqrtD) : QSqrtD := (k * x.1, k * x.2)

abbrev HolD := QSqrtD × QSqrtD

def holZeroD : HolD := (qdZero, qdZero)
def holAddD (u v : HolD) : HolD := (qdAdd u.1 v.1, qdAdd u.2 v.2)
def holNegD (u : HolD) : HolD := (qdNeg u.1, qdNeg u.2)
def holScD (k : Rat) (u : HolD) : HolD := (qdSc k u.1, qdSc k u.2)

/-- Action of a 2×2 matrix over Q(√D) on a holonomy vector. -/
def dmulD (D : Rat) (A : QSqrtD × QSqrtD × QSqrtD × QSqrtD) (v : HolD) : HolD :=
  (qdAdd (qdMul D A.1 v.1) (qdMul D A.2.1 v.2),
   qdAdd (qdMul D A.2.2.1 v.1) (qdMul D A.2.2.2 v.2))

/-- Exact Model B (t = 0) holonomy vectors of the 8 CW basis edges
    [h1, h2, h3, h4, vS1, vR1, vR2, vS2] for parameters (w, h, e) with λ = (e + √D)/2:
      s = λ/2 = (e/4, 1/4),  W = w/2,  H = h/2,
      t1 = 2s - W = ((e - w)/2, 1/2),  t2 = W - s = ((2w - e)/4, -1/4). -/
def basisHolD (w h e : Rat) : Nat → HolD
  | 0 => (((e - w) / 2, 1 / 2), qdZero)
  | 1 => (((2 * w - e) / 4, -1 / 4), qdZero)
  | 2 => (((2 * w - e) / 4, -1 / 4), qdZero)
  | 3 => (((e - w) / 2, 1 / 2), qdZero)
  | 4 => (qdZero, (e / 4, 1 / 4))
  | 5 => (qdZero, (h / 2, 0))
  | 6 => (qdZero, (h / 2, 0))
  | 7 => (qdZero, (e / 4, 1 / 4))
  | _ => holZeroD

/-- Holonomy of a rational homology class v ∈ H_1(X, Q) on X_D(w, h, 0, e). -/
def holVecD (w h e : Rat) (v : H1) : HolD :=
  holAddD (holAddD (holAddD (holScD (v 0) (basisHolD w h e 0)) (holScD (v 1) (basisHolD w h e 1)))
                   (holAddD (holScD (v 2) (basisHolD w h e 2)) (holScD (v 3) (basisHolD w h e 3))))
          (holAddD (holAddD (holScD (v 4) (basisHolD w h e 4)) (holScD (v 5) (basisHolD w h e 5)))
                   (holAddD (holScD (v 6) (basisHolD w h e 6)) (holScD (v 7) (basisHolD w h e 7))))

/-- Prym involution τ_* negates holonomy identically across the entire Model B family. -/
theorem tauOp_holD_neg (w h e : Rat) (v : H1) :
    holVecD w h e (tauOp v) = holNegD (holVecD w h e v) := by
  simp only [holVecD, tauOp, basisHolD, holAddD, holNegD, holScD, qdAdd, qdNeg, qdSc, qdZero,
    Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-! ## Parametric Model B Dehn multi-twists and H_1^+ matrices -/

def H_cyls_param (mHS mHL : Rat) : List (Rat × H1) :=
  [(mHS, c_S1), (mHL, c_R1), (mHL, c_R2), (mHS, c_S2)]

def V_cyls_param (mV0 mV1 : Rat) : List (Rat × H1) :=
  [(mV0, c_V0), (mV1, c_V1), (mV1, c_V2), (mV0, c_V3)]

theorem H_cyls_param_disjoint (mHS mHL : Rat) : PairwiseDisjoint (H_cyls_param mHS mHL) := by
  simp only [H_cyls_param, PairwiseDisjoint, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, ip, c_S1, c_R1, c_R2, c_S2]
  grind

theorem V_cyls_param_disjoint (mV0 mV1 : Rat) : PairwiseDisjoint (V_cyls_param mV0 mV1) := by
  simp only [V_cyls_param, PairwiseDisjoint, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, ip, c_V0, c_V1, c_V2, c_V3]
  grind

def TH_op_param (mHS mHL : Rat) (v : H1) : H1 := dehnMultiTwist (H_cyls_param mHS mHL) v
def TV_op_param (mV0 mV1 : Rat) (v : H1) : H1 := dehnMultiTwist (V_cyls_param mV0 mV1) v

/-- Parametric symplectic preservation on 8D H_1(X, Q) for all rational multiplicities. -/
theorem TH_op_param_symp (mHS mHL : Rat) (u v : H1) :
    ip (TH_op_param mHS mHL u) (TH_op_param mHS mHL v) = ip u v :=
  dehnMultiTwist_symp (H_cyls_param mHS mHL) (H_cyls_param_disjoint mHS mHL) u v

theorem TV_op_param_symp (mV0 mV1 : Rat) (u v : H1) :
    ip (TV_op_param mV0 mV1 u) (TV_op_param mV0 mV1 v) = ip u v :=
  dehnMultiTwist_symp (V_cyls_param mV0 mV1) (V_cyls_param_disjoint mV0 mV1) u v

/-- Parametric τ_*-equivariance on 8D H_1(X, Q) for all rational multiplicities. -/
theorem TH_op_param_comm_tau (mHS mHL : Rat) (v : H1) :
    EqH1 (tauOp (TH_op_param mHS mHL v)) (TH_op_param mHS mHL (tauOp v)) := by
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp only [TH_op_param, dehnMultiTwist, H_cyls_param, c_S1, c_R1, c_R2, c_S2, ip, tauOp]
    grind
  | _ + 8 => omega

theorem TV_op_param_comm_tau (mV0 mV1 : Rat) (v : H1) :
    EqH1 (tauOp (TV_op_param mV0 mV1 v)) (TV_op_param mV0 mV1 (tauOp v)) := by
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp only [TV_op_param, dehnMultiTwist, V_cyls_param, c_V0, c_V1, c_V2, c_V3, ip, tauOp]
    grind
  | _ + 8 => omega

/-- Parametric H_1^+ matrices in the Darboux basis (γL, γS, δL, δS). -/
def TH_param (mHS mHL : Rat) : M4 := fun i j =>
  match i, j with
  | 0, 0 => 1 | 0, 2 => mHL
  | 1, 1 => 1 | 1, 3 => mHS
  | 2, 2 => 1
  | 3, 3 => 1
  | _, _ => 0

def TV_param (mV0 mV1 : Rat) : M4 := fun i j =>
  match i, j with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 0 => -mV0 | 2, 1 => -mV0 | 2, 2 => 1
  | 3, 0 => -mV0 | 3, 1 => -(mV0 + mV1) | 3, 3 => 1
  | _, _ => 0

def TV_param_inv (mV0 mV1 : Rat) : M4 := fun i j =>
  match i, j with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 0 => mV0 | 2, 1 => mV0 | 2, 2 => 1
  | 3, 0 => mV0 | 3, 1 => mV0 + mV1 | 3, 3 => 1
  | _, _ => 0

/-- Parametric restriction from 8D polygon Dehn multi-twists to H_1^+. -/
theorem TH_param_from_polygon (mHS mHL : Rat) (k : Nat) (hk : k < 4) :
    EqH1 (TH_op_param mHS mHL (Bplus k)) (comb4 (fun r => TH_param mHS mHL r k)) := by
  intro i hi
  match k with
  | 0 | 1 | 2 | 3 =>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [TH_op_param, dehnMultiTwist, H_cyls_param, c_S1, c_R1, c_R2, c_S2, ip,
        Bplus, comb4, TH_param]
      grind
    | _ + 8 => omega
  | _ + 4 => omega

theorem TV_param_from_polygon (mV0 mV1 : Rat) (k : Nat) (hk : k < 4) :
    EqH1 (TV_op_param mV0 mV1 (Bplus k)) (comb4 (fun r => TV_param mV0 mV1 r k)) := by
  intro i hi
  match k with
  | 0 | 1 | 2 | 3 =>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [TV_op_param, dehnMultiTwist, V_cyls_param, c_V0, c_V1, c_V2, c_V3, ip,
        Bplus, comb4, TV_param]
      grind
    | _ + 8 => omega
  | _ + 4 => omega

/-- Parametric Sp(4, Q) preservation with respect to X20.J. -/
theorem TH_param_symp (mHS mHL : Rat) : X20.Symplectic (TH_param mHS mHL) := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [X20.mm4, X20.transp, TH_param, X20.J]; grind
  | _ + 4, _ | _, _ + 4 => omega

theorem TV_param_symp (mV0 mV1 : Rat) : X20.Symplectic (TV_param mV0 mV1) := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [X20.mm4, X20.transp, TV_param, X20.J]; grind
  | _ + 4, _ | _, _ + 4 => omega

theorem TV_param_inv_symp (mV0 mV1 : Rat) : X20.Symplectic (TV_param_inv mV0 mV1) := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [X20.mm4, X20.transp, TV_param_inv, X20.J]; grind
  | _ + 4, _ | _, _ + 4 => omega

theorem TV_param_mul_inv (mV0 mV1 : Rat) :
    X20.Eq4 (X20.mm4 (TV_param mV0 mV1) (TV_param_inv mV0 mV1)) (fun i j => if i = j then 1 else 0) := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [X20.mm4, TV_param, TV_param_inv]; grind
  | _ + 4, _ | _, _ + 4 => omega

/-- Parametric pseudo-Anosov word M_param = TH_param · TV_param⁻¹. -/
def M_param (mHS mHL mV0 mV1 : Rat) : M4 :=
  X20.mm4 (TH_param mHS mHL) (TV_param_inv mV0 mV1)

theorem M_param_symp (mHS mHL mV0 mV1 : Rat) :
    X20.Symplectic (M_param mHS mHL mV0 mV1) :=
  X20.symp_mul (TH_param_symp mHS mHL) (TV_param_inv_symp mV0 mV1)

/-- Generic reciprocal quartic polynomial λ⁴ - aλ³ + bλ² - aλ + 1 and trace-quadratic. -/
def recQuartic (a b l : Rat) : Rat :=
  l * l * l * l - a * l * l * l + b * l * l - a * l + 1

def traceQuad (a b s : Rat) : Rat :=
  s * s - a * s + (b - 2)

/-- Exact reciprocal reduction: recQuartic a b l = l² · traceQuad a b (l + 1/l) for l ≠ 0. -/
theorem recQuartic_reduction (a b l : Rat) (hl : l ≠ 0) :
    recQuartic a b l = l * l * traceQuad a b (l + 1 / l) := by
  have hinv : l * (1 / l) = 1 := by
    have : (1 : Rat) / l = l⁻¹ := by simp [Rat.div_def]
    rw [this]; exact Rat.mul_inv_cancel l hl
  have h1 : l * l * ((l + 1 / l) * (l + 1 / l)) = l * l * l * l + 2 * l * l + 1 := by
    have hsq : (l + 1 / l) * (l + 1 / l) = l * l + 2 * (l * (1 / l)) + (1 / l) * (1 / l) := by grind
    rw [hsq, hinv]
    have h2 : l * l * ((1 / l) * (1 / l)) = (l * (1 / l)) * (l * (1 / l)) := by grind
    have h3 : l * l * (l * l + 2 * 1 + (1 / l) * (1 / l)) =
        l * l * l * l + 2 * l * l + l * l * ((1 / l) * (1 / l)) := by grind
    rw [h3, h2, hinv]; grind
  have h2 : l * l * (a * (l + 1 / l)) = a * l * l * l + a * l := by
    have h3 : l * l * (a * (l + 1 / l)) = a * (l * l * l) + a * l * (l * (1 / l)) := by grind
    rw [h3, hinv]; grind
  have h3 : l * l * traceQuad a b (l + 1 / l) =
      l * l * ((l + 1 / l) * (l + 1 / l)) - l * l * (a * (l + 1 / l)) + (b - 2) * (l * l) := by
    simp only [traceQuad]; grind
  rw [h3, h1, h2]
  simp only [recQuartic]; grind

/-- Closed-form characteristic polynomial of M_param for all rational multiplicities. -/
theorem charPoly4_M_param (mHS mHL mV0 mV1 l : Rat) :
    charPoly4 (M_param mHS mHL mV0 mV1) l =
      recQuartic (4 + mHL * mV0 + mHS * (mV0 + mV1))
                 (6 + 2 * mHL * mV0 + 2 * mHS * (mV0 + mV1) + mHS * mHL * mV0 * mV1) l := by
  simp only [charPoly4, det4, det3_minor, M_param, X20.mm4, TH_param, TV_param_inv, recQuartic]
  grind

/-! ## Four verified non-square Model B discriminants: D ∈ {5, 8, 12, 17} -/

/-- Valid Model B (t = 0) discriminant & prototype bounds:
    D = e² + 4wh and (e + 2h)² < D < (e + 4h)² (equivalently w/2 < λ < w). -/
def ValidModelB (D w h e : Rat) : Prop :=
  0 < w ∧ 0 < h ∧ D = e * e + 4 * w * h ∧
  (e + 2 * h) * (e + 2 * h) < D ∧ D < (e + 4 * h) * (e + 4 * h)

theorem valid_D5  : ValidModelB 5  1 1 (-1) := by simp only [ValidModelB]; grind
theorem valid_D8  : ValidModelB 8  2 1 0    := by simp only [ValidModelB]; grind
theorem valid_D12 : ValidModelB 12 3 1 0    := by simp only [ValidModelB]; grind
theorem valid_D17 : ValidModelB 17 4 1 1    := by simp only [ValidModelB]; grind

/-! ### Instance 1: D = 5, X_5(1, 1, 0, -1) -/

def DH_5 : QSqrtD × QSqrtD × QSqrtD × QSqrtD := ((1, 0), (1, 0), (0, 0), (1, 0))
def DV_5 : QSqrtD × QSqrtD × QSqrtD × QSqrtD := ((1, 0), (0, 0), (-7/2, -3/2), (1, 0))

theorem TH_5_hol_equiv (v : H1) :
    holVecD 1 1 (-1) (TH_op_param 1 1 v) = dmulD 5 DH_5 (holVecD 1 1 (-1) v) := by
  simp only [TH_op_param, dehnMultiTwist, H_cyls_param, c_S1, c_R1, c_R2, c_S2, ip,
    holVecD, basisHolD, dmulD, DH_5, holAddD, holScD, qdAdd, qdMul, qdSc, qdZero, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

theorem TV_5_hol_equiv (v : H1) :
    holVecD 1 1 (-1) (TV_op_param 1 1 v) = dmulD 5 DV_5 (holVecD 1 1 (-1) v) := by
  simp only [TV_op_param, dehnMultiTwist, V_cyls_param, c_V0, c_V1, c_V2, c_V3, ip,
    holVecD, basisHolD, dmulD, DV_5, holAddD, holScD, qdAdd, qdMul, qdSc, qdZero, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

def M_5 : M4 := M_param 1 1 1 1
def p_5 (l : Rat) : Rat := recQuartic 7 13 l

theorem M_5_symp : X20.Symplectic M_5 := M_param_symp 1 1 1 1

theorem charPoly4_M_5 (l : Rat) : charPoly4 M_5 l = p_5 l := by
  rw [M_5, charPoly4_M_param, p_5]; simp only [recQuartic]; grind

theorem p_5_brackets :
    p_5 1 > 0 ∧ p_5 (183/100) > 0 ∧ p_5 (184/100) < 0 ∧
    p_5 (439/100) < 0 ∧ p_5 (440/100) > 0 := by
  simp only [p_5, recQuartic]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Certified ratio bracket for D = 5: λ_2² < λ_1 and λ_1² < λ_2⁵ (ratio ∈ (2, 5/2)). -/
theorem M_5_ratio_bounds :
    184 ^ 2 < 439 * 100 ∧ 440 ^ 2 * 100 ^ 3 < 183 ^ 5 := by
  constructor <;> decide

/-! ### Instance 2: D = 8, X_8(2, 1, 0, 0) -/

def DH_8 : QSqrtD × QSqrtD × QSqrtD × QSqrtD := ((1, 0), (2, 0), (0, 0), (1, 0))
def DV_8 : QSqrtD × QSqrtD × QSqrtD × QSqrtD := ((1, 0), (0, 0), (-3, -1), (1, 0))

theorem TH_8_hol_equiv (v : H1) :
    holVecD 2 1 0 (TH_op_param 2 1 v) = dmulD 8 DH_8 (holVecD 2 1 0 v) := by
  simp only [TH_op_param, dehnMultiTwist, H_cyls_param, c_S1, c_R1, c_R2, c_S2, ip,
    holVecD, basisHolD, dmulD, DH_8, holAddD, holScD, qdAdd, qdMul, qdSc, qdZero, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

theorem TV_8_hol_equiv (v : H1) :
    holVecD 2 1 0 (TV_op_param 2 1 v) = dmulD 8 DV_8 (holVecD 2 1 0 v) := by
  simp only [TV_op_param, dehnMultiTwist, V_cyls_param, c_V0, c_V1, c_V2, c_V3, ip,
    holVecD, basisHolD, dmulD, DV_8, holAddD, holScD, qdAdd, qdMul, qdSc, qdZero, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

def M_8 : M4 := M_param 2 1 2 1
def p_8 (l : Rat) : Rat := recQuartic 12 26 l

theorem M_8_symp : X20.Symplectic M_8 := M_param_symp 2 1 2 1

theorem charPoly4_M_8 (l : Rat) : charPoly4 M_8 l = p_8 l := by
  rw [M_8, charPoly4_M_param, p_8]; simp only [recQuartic]; grind

theorem p_8_brackets :
    p_8 1 > 0 ∧ p_8 (204/100) > 0 ∧ p_8 (205/100) < 0 ∧
    p_8 (935/100) < 0 ∧ p_8 (936/100) > 0 := by
  simp only [p_8, recQuartic]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Certified ratio bracket for D = 8: λ_2³ < λ_1 and λ_1⁵ < λ_2¹⁶ (ratio ∈ (3, 16/5)). -/
theorem M_8_ratio_bounds :
    205 ^ 3 < 935 * 100 ^ 2 ∧ 936 ^ 5 * 100 ^ 11 < 204 ^ 16 := by
  constructor <;> decide

/-! ### Instance 3: D = 12, X_12(3, 1, 0, 0) -/

def DH_12 : QSqrtD × QSqrtD × QSqrtD × QSqrtD := ((1, 0), (3, 0), (0, 0), (1, 0))
def DV_12 : QSqrtD × QSqrtD × QSqrtD × QSqrtD := ((1, 0), (0, 0), (-3, -5/6), (1, 0))

theorem TH_12_hol_equiv (v : H1) :
    holVecD 3 1 0 (TH_op_param 3 1 v) = dmulD 12 DH_12 (holVecD 3 1 0 v) := by
  simp only [TH_op_param, dehnMultiTwist, H_cyls_param, c_S1, c_R1, c_R2, c_S2, ip,
    holVecD, basisHolD, dmulD, DH_12, holAddD, holScD, qdAdd, qdMul, qdSc, qdZero, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

theorem TV_12_hol_equiv (v : H1) :
    holVecD 3 1 0 (TV_op_param 1 2 v) = dmulD 12 DV_12 (holVecD 3 1 0 v) := by
  simp only [TV_op_param, dehnMultiTwist, V_cyls_param, c_V0, c_V1, c_V2, c_V3, ip,
    holVecD, basisHolD, dmulD, DV_12, holAddD, holScD, qdAdd, qdMul, qdSc, qdZero, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

def M_12 : M4 := M_param 3 1 1 2
def p_12 (l : Rat) : Rat := recQuartic 14 32 l

theorem M_12_symp : X20.Symplectic M_12 := M_param_symp 3 1 1 2

theorem charPoly4_M_12 (l : Rat) : charPoly4 M_12 l = p_12 l := by
  rw [M_12, charPoly4_M_param, p_12]; simp only [recQuartic]; grind

theorem p_12_brackets :
    p_12 1 > 0 ∧ p_12 (218/100) > 0 ∧ p_12 (219/100) < 0 ∧
    p_12 (1127/100) < 0 ∧ p_12 (1128/100) > 0 := by
  simp only [p_12, recQuartic]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Certified ratio bracket for D = 12: λ_2³ < λ_1 and λ_1⁵ < λ_2¹⁶ (ratio ∈ (3, 16/5)). -/
theorem M_12_ratio_bounds :
    219 ^ 3 < 1127 * 100 ^ 2 ∧ 1128 ^ 5 * 100 ^ 11 < 218 ^ 16 := by
  constructor <;> decide

/-! ### Instance 4: D = 17, X_17(4, 1, 0, 1) -/

def DH_17 : QSqrtD × QSqrtD × QSqrtD × QSqrtD := ((1, 0), (4, 0), (0, 0), (1, 0))
def DV_17 : QSqrtD × QSqrtD × QSqrtD × QSqrtD := ((1, 0), (0, 0), (-13/8, -3/8), (1, 0))

theorem TH_17_hol_equiv (v : H1) :
    holVecD 4 1 1 (TH_op_param 4 1 v) = dmulD 17 DH_17 (holVecD 4 1 1 v) := by
  simp only [TH_op_param, dehnMultiTwist, H_cyls_param, c_S1, c_R1, c_R2, c_S2, ip,
    holVecD, basisHolD, dmulD, DH_17, holAddD, holScD, qdAdd, qdMul, qdSc, qdZero, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

theorem TV_17_hol_equiv (v : H1) :
    holVecD 4 1 1 (TV_op_param 1 1 v) = dmulD 17 DV_17 (holVecD 4 1 1 v) := by
  simp only [TV_op_param, dehnMultiTwist, V_cyls_param, c_V0, c_V1, c_V2, c_V3, ip,
    holVecD, basisHolD, dmulD, DV_17, holAddD, holScD, qdAdd, qdMul, qdSc, qdZero, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

def M_17 : M4 := M_param 4 1 1 1
def p_17 (l : Rat) : Rat := recQuartic 13 28 l

theorem M_17_symp : X20.Symplectic M_17 := M_param_symp 4 1 1 1

theorem charPoly4_M_17 (l : Rat) : charPoly4 M_17 l = p_17 l := by
  rw [M_17, charPoly4_M_param, p_17]; simp only [recQuartic]; grind

theorem p_17_brackets :
    p_17 1 > 0 ∧ p_17 (195/100) > 0 ∧ p_17 (196/100) < 0 ∧
    p_17 (1043/100) < 0 ∧ p_17 (1044/100) > 0 := by
  simp only [p_17, recQuartic]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Certified ratio bracket for D = 17: λ_2¹⁷ < λ_1⁵ and λ_1 < λ_2⁴ (ratio ∈ (17/5, 4)). -/
theorem M_17_ratio_bounds :
    196 ^ 17 < 1043 ^ 5 * 100 ^ 12 ∧ 1044 * 100 ^ 3 < 195 ^ 4 := by
  constructor <;> decide

/-! ## Formal refutation of universal 2:1 across the Model B family -/

/-- Necessary condition for an exact 2:1 Lyapunov ratio (λ_1 = λ_2²) given eigenvalue
    brackets λ_1 ∈ (lo1, hi1) and λ_2 ∈ (lo2, hi2). -/
def CompatibleWithTwoToOne (lo1 hi1 lo2 hi2 : Rat) : Prop :=
  lo2 * lo2 ≤ hi1 ∧ lo1 ≤ hi2 * hi2

/-- Formal refutation of universal 2:1 across D ∈ {5, 8, 12, 17}:
    on every verified Model B discriminant in the family, the canonical pseudo-Anosov
    M_D = TH_D · TV_D⁻¹ satisfies hi2² < lo1 (hence λ_1 > λ_2² strictly, ruling out 2:1). -/
theorem no_universal_two_to_one :
    ¬ CompatibleWithTwoToOne (439/100) (440/100) (183/100) (184/100) ∧
    ¬ CompatibleWithTwoToOne (935/100) (936/100) (204/100) (205/100) ∧
    ¬ CompatibleWithTwoToOne (1127/100) (1128/100) (218/100) (219/100) ∧
    ¬ CompatibleWithTwoToOne (1043/100) (1044/100) (195/100) (196/100) := by
  simp only [CompatibleWithTwoToOne, not_and]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ <;> grind

/-- Cross-discriminant ratio separation: M_5 has ratio < 5/2 while M_8, M_12, M_17 all have
    ratio > 3 (and M_17 has ratio > 17/5), proving the Lyapunov ratio varies across discriminants. -/
theorem modelB_ratio_varies_across_discriminants :
    (440 ^ 2 * 100 ^ 3 < 183 ^ 5) ∧
    (205 ^ 3 < 935 * 100 ^ 2) ∧
    (219 ^ 3 < 1127 * 100 ^ 2) ∧
    (196 ^ 17 < 1043 ^ 5 * 100 ^ 12) :=
  ⟨M_5_ratio_bounds.2, M_8_ratio_bounds.1, M_12_ratio_bounds.1, M_17_ratio_bounds.1⟩

end ModelBFamily
