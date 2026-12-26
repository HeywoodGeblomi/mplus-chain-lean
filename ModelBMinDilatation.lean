import ModelBFamily
import PingPongMinDilatation

/-!
ModelBMinDilatation.lean. Core Lean 4 only (no Mathlib, no axiom, no sorry).

Universal Ping-Pong Minimal-Dilatation Theorem for the infinite 2-parabolic
Lanneau–Nguyen Model B (t = 0) Prym eigenform family ⟨D_H, D_V⟩ in ΩE_D(6) ⊂ H(6).

Proves (universally over ALL valid integer Model B prototypes (w, h, e), covering
infinitely many discriminants D = e² + 4wh — both non-square and square — and
ALL cyclically reduced alternating words in ⟨D_H, D_V⟩):

1. Exact equivalence between ModelBProto (w > 0, h > 0, p = w - e - h > 0,
   q = 2e + 4h - w > 0) and integer solutions of ModelBFamily.ValidModelB.
2. Universal Q(√D) holonomy equivariance hol(T_H v) = D_H · hol(v) and
   hol(T_V v) = D_V · hol(v) for EVERY valid prototype P : ModelBProto and EVERY
   homology class v ∈ H_1(X, Q).
3. Universal shear-product formula and positivity: a > 0, b > 0, and a·b > 13/2 > 4
   for EVERY valid prototype P : ModelBProto.
4. Universal Ping-Pong free group theorem: ⟨D_H, D_V⟩ is free of rank 2 for EVERY P.
5. Exact global minimum across ALL infinitely many prototypes and ALL hyperbolic words:
   - Minimized uniquely (up to integer scaling (d, d, -d), d ≥ 1) at the D = 5
     prototype (w, h, e) = (1, 1, -1), where:
       a = 1,  b = (7 + 3√5)/2,  t_min = a·b - 2 = (3 + 3√5)/2 = 3φ ≈ 4.854102,
       t_min² - 3·t_min - 9 = 0.
   - Achieved uniquely (up to cyclic shift and inversion) by the shortest alternating
     word D_H · D_V (and D_H⁻¹ · D_V⁻¹, D_V · D_H, D_V⁻¹ · D_H⁻¹).
   - Every non-minimal prototype satisfies a·b ≥ 15/2, hence |tr(W)| ≥ 11/2 > t_min
     for EVERY valid alternating word W, giving a clean rational separator 11/2
     that holds across all discriminants without needing field composita.
6. Exact minimal dilatation polynomial P_min(λ) = λ⁴ - 3λ³ - 7λ² - 3λ + 1, certified
   rational bracket λ_min ∈ (46385/10000, 46386/10000), and universal dilatation
   separation λ(W) > 531/100 > 46386/10000 > λ_min for every non-minimal prototype.
-/

namespace ModelBMinDilatation

open ModelBFamily
open X20Polygon
open PingPong

/-! ## Core Rat / Int cast helpers (zero Mathlib) -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem rat_add_eq (x y : Rat) : (x ⊞ y) = x + y := rfl
private theorem rat_mul_eq (x y : Rat) : (x ⊗ y) = x * y := rfl
private theorem rat_neg_eq (x : Rat) : (⊝x) = -x := rfl
private theorem rat_one_eq : (fone : Rat) = 1 := rfl

private theorem rat_ofInt_lt_iff (a b : Int) : ((a : Rat) < (b : Rat)) ↔ a < b := by
  change (Rat.blt (Rat.ofInt a) (Rat.ofInt b) = true) ↔ a < b
  unfold Rat.blt Rat.ofInt
  dsimp only
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
  all_goals simp_all; try omega

private theorem rat_ofInt_le_iff (a b : Int) : ((a : Rat) ≤ (b : Rat)) ↔ a ≤ b := by
  rw [← Rat.not_lt, rat_ofInt_lt_iff, Int.not_lt]

private theorem rat_ofInt_ne_zero {a : Int} (ha : a ≠ 0) : (a : Rat) ≠ 0 := by
  intro h
  have : a = 0 := by
    have h1 : (a : Rat) ≤ (0 : Rat) := by rw [h]; exact Rat.le_refl
    have h2 : (0 : Rat) ≤ (a : Rat) := by rw [h]; exact Rat.le_refl
    have h1' := (rat_ofInt_le_iff a 0).mp h1
    have h2' := (rat_ofInt_le_iff 0 a).mp h2
    omega
  exact ha this

private theorem rat_div_pos {x y : Rat} (hx : (0 : Rat) < x) (hy : (0 : Rat) < y) :
    (0 : Rat) < x / y := by
  rw [Rat.div_def]
  exact Rat.mul_pos hx (Rat.inv_pos.mpr hy)

private theorem rat_ofNat_eq_intCast (n : Nat) : (n : Rat) = ((n : Int) : Rat) := rfl

private theorem rat_ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  rw [rat_ofNat_eq_intCast]
  exact (rat_ofInt_lt_iff 0 (n : Int)).mpr (by omega)

private theorem rat_ofNat_ne_zero {n : Nat} (hn : 0 < n) : (n : Rat) ≠ 0 :=
  Rat.ne_of_gt (rat_ofNat_pos hn)

private theorem rat_inv_mul_pair {x y : Rat} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
  have hxy : x * y ≠ 0 := by
    intro h
    have := congrArg (fun z => z * y⁻¹) h
    rw [Rat.zero_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ hy, Rat.mul_one] at this
    exact hx this
  have h1 : (x * y) * (x⁻¹ * y⁻¹) = 1 := by
    have hx1 : x * x⁻¹ = 1 := Rat.mul_inv_cancel _ hx
    have hy1 : y * y⁻¹ = 1 := Rat.mul_inv_cancel _ hy
    grind
  have h2 := congrArg (fun z => (x * y)⁻¹ * z) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hxy, Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm

/-! ## Section 1: Universal Model B (t = 0) Integer Prototypes -/

/-- A valid integer Lanneau–Nguyen Model B (t = 0) prototype (w, h, e):
    w > 0, h > 0, p := w - e - h > 0, q := 2e + 4h - w > 0. -/
structure ModelBProto where
  w : Int
  h : Int
  e : Int
  hw : 0 < w
  hh : 0 < h
  hp : 0 < w - e - h
  hq : 0 < 2 * e + 4 * h - w

namespace ModelBProto

def p (P : ModelBProto) : Int := P.w - P.e - P.h
def q (P : ModelBProto) : Int := 2 * P.e + 4 * P.h - P.w
def D (P : ModelBProto) : Int := P.e * P.e + 4 * P.w * P.h

/-- Minimal prototypes are exact positive integer scalings of (w, h, e) = (1, 1, -1) (D = 5). -/
def isMinimal (P : ModelBProto) : Prop := P.w = P.h ∧ P.e = -P.h

theorem p_pos (P : ModelBProto) : 0 < P.p := P.hp
theorem q_pos (P : ModelBProto) : 0 < P.q := P.hq

theorem D_pos (P : ModelBProto) : 0 < P.D := by
  unfold D
  have h1 : 0 ≤ P.e * P.e := int_sq_nonneg P.e
  have h2 : 0 < P.w * P.h := Int.mul_pos P.hw P.hh
  have h3 : 4 * P.w * P.h = 4 * (P.w * P.h) := by grind
  omega

theorem w_add_2h_eq (P : ModelBProto) : P.w + 2 * P.h = 2 * P.p + P.q := by
  unfold p q; omega

theorem A_num_eq (P : ModelBProto) :
    P.e * P.w + 6 * P.h * P.w - 2 * P.e * P.h =
      P.w * (P.p + P.q) + P.h * (4 * P.p + P.q) := by
  unfold p q; grind

theorem D_gt_lo (P : ModelBProto) : (P.e + 2 * P.h) * (P.e + 2 * P.h) < P.D := by
  unfold D
  have hdiff : P.e * P.e + 4 * P.w * P.h - (P.e + 2 * P.h) * (P.e + 2 * P.h) =
      4 * P.h * (P.w - P.e - P.h) := by grind
  have hpos : 0 < 4 * P.h * (P.w - P.e - P.h) :=
    Int.mul_pos (by have := P.hh; omega) P.hp
  omega

theorem D_lt_hi (P : ModelBProto) : P.D < (P.e + 4 * P.h) * (P.e + 4 * P.h) := by
  unfold D
  have hdiff : (P.e + 4 * P.h) * (P.e + 4 * P.h) - (P.e * P.e + 4 * P.w * P.h) =
      4 * P.h * (2 * P.e + 4 * P.h - P.w) := by grind
  have hpos : 0 < 4 * P.h * (2 * P.e + 4 * P.h - P.w) :=
    Int.mul_pos (by have := P.hh; omega) P.hq
  omega

/-- Every ModelBProto satisfies ModelBFamily.ValidModelB over Rat. -/
theorem validModelB (P : ModelBProto) :
    ModelBFamily.ValidModelB (P.D : Rat) (P.w : Rat) (P.h : Rat) (P.e : Rat) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (rat_ofInt_lt_iff 0 P.w).mpr P.hw
  · exact (rat_ofInt_lt_iff 0 P.h).mpr P.hh
  · unfold D
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul]
    rfl
  · have h := (rat_ofInt_lt_iff _ _).mpr P.D_gt_lo
    simpa [Rat.intCast_mul, Rat.intCast_add] using h
  · have h := (rat_ofInt_lt_iff _ _).mpr P.D_lt_hi
    simpa [Rat.intCast_mul, Rat.intCast_add] using h

/-- Primitive horizontal and vertical GCDs. -/
def gH (P : ModelBProto) : Nat := Nat.gcd P.w.natAbs P.h.natAbs
def gV (P : ModelBProto) : Nat := Nat.gcd P.p.natAbs P.q.natAbs

theorem gH_pos (P : ModelBProto) : 0 < P.gH := by
  unfold gH
  have hw0 : P.w.natAbs ≠ 0 := by have := P.hw; omega
  exact Nat.pos_of_ne_zero (fun h => hw0 (Nat.eq_zero_of_gcd_eq_zero_left h))

theorem gV_pos (P : ModelBProto) : 0 < P.gV := by
  unfold gV
  have hp0 : P.p.natAbs ≠ 0 := by have := P.p_pos; omega
  exact Nat.pos_of_ne_zero (fun h => hp0 (Nat.eq_zero_of_gcd_eq_zero_left h))

/-- Reduced positive integer quotients u = w/gH, v = h/gH, p' = p/gV, q' = q/gV. -/
def u (P : ModelBProto) : Nat := P.w.natAbs / P.gH
def v (P : ModelBProto) : Nat := P.h.natAbs / P.gH
def p' (P : ModelBProto) : Nat := P.p.natAbs / P.gV
def q' (P : ModelBProto) : Nat := P.q.natAbs / P.gV

theorem w_eq_gH_u (P : ModelBProto) : P.w = (P.gH : Int) * (P.u : Int) := by
  have hdvd : P.gH ∣ P.w.natAbs := Nat.gcd_dvd_left _ _
  have hnat : P.gH * P.u = P.w.natAbs := Nat.mul_div_cancel' hdvd
  have hw : P.w = (P.w.natAbs : Int) := by have := P.hw; omega
  rw [hw, ← hnat, Int.natCast_mul]

theorem h_eq_gH_v (P : ModelBProto) : P.h = (P.gH : Int) * (P.v : Int) := by
  have hdvd : P.gH ∣ P.h.natAbs := Nat.gcd_dvd_right _ _
  have hnat : P.gH * P.v = P.h.natAbs := Nat.mul_div_cancel' hdvd
  have hh : P.h = (P.h.natAbs : Int) := by have := P.hh; omega
  rw [hh, ← hnat, Int.natCast_mul]

theorem p_eq_gV_p' (P : ModelBProto) : P.p = (P.gV : Int) * (P.p' : Int) := by
  have hdvd : P.gV ∣ P.p.natAbs := Nat.gcd_dvd_left _ _
  have hnat : P.gV * P.p' = P.p.natAbs := Nat.mul_div_cancel' hdvd
  have hp : P.p = (P.p.natAbs : Int) := by have := P.p_pos; omega
  rw [hp, ← hnat, Int.natCast_mul]

theorem q_eq_gV_q' (P : ModelBProto) : P.q = (P.gV : Int) * (P.q' : Int) := by
  have hdvd : P.gV ∣ P.q.natAbs := Nat.gcd_dvd_right _ _
  have hnat : P.gV * P.q' = P.q.natAbs := Nat.mul_div_cancel' hdvd
  have hq : P.q = (P.q.natAbs : Int) := by have := P.q_pos; omega
  rw [hq, ← hnat, Int.natCast_mul]

theorem u_pos (P : ModelBProto) : 1 ≤ P.u := by
  have h1 := P.w_eq_gH_u; have h2 := P.hw
  have hu0 : P.u ≠ 0 := fun h0 => by
    have : (P.u : Int) = 0 := by omega
    rw [this, Int.mul_zero] at h1; omega
  omega

theorem v_pos (P : ModelBProto) : 1 ≤ P.v := by
  have h1 := P.h_eq_gH_v; have h2 := P.hh
  have hv0 : P.v ≠ 0 := fun h0 => by
    have : (P.v : Int) = 0 := by omega
    rw [this, Int.mul_zero] at h1; omega
  omega

theorem p'_pos (P : ModelBProto) : 1 ≤ P.p' := by
  have h1 := P.p_eq_gV_p'; have h2 := P.p_pos
  have hp0 : P.p' ≠ 0 := fun h0 => by
    have : (P.p' : Int) = 0 := by omega
    rw [this, Int.mul_zero] at h1; omega
  omega

theorem q'_pos (P : ModelBProto) : 1 ≤ P.q' := by
  have h1 := P.q_eq_gV_q'; have h2 := P.q_pos
  have hq0 : P.q' ≠ 0 := fun h0 => by
    have : (P.q' : Int) = 0 := by omega
    rw [this, Int.mul_zero] at h1; omega
  omega

/-- Exact characterization of minimal prototypes via reduced quotients (u, v, p', q') = (1, 1, 1, 1). -/
theorem isMinimal_iff_quotients (P : ModelBProto) :
    P.isMinimal ↔ P.u = 1 ∧ P.v = 1 ∧ P.p' = 1 ∧ P.q' = 1 := by
  constructor
  · intro ⟨hwh, heh⟩
    have hp : P.p = P.h := by unfold p; omega
    have hq : P.q = P.h := by unfold q; omega
    have hgH : P.gH = P.h.natAbs := by
      unfold gH; rw [hwh]; exact Nat.gcd_self _
    have hgV : P.gV = P.h.natAbs := by
      unfold gV; rw [hp, hq]; exact Nat.gcd_self _
    have hne : P.h.natAbs ≠ 0 := by have := P.hh; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold u; rw [hwh, hgH]; exact Nat.div_self (Nat.pos_of_ne_zero hne)
    · unfold v; rw [hgH]; exact Nat.div_self (Nat.pos_of_ne_zero hne)
    · unfold p'; rw [hp, hgV]; exact Nat.div_self (Nat.pos_of_ne_zero hne)
    · unfold q'; rw [hq, hgV]; exact Nat.div_self (Nat.pos_of_ne_zero hne)
  · intro ⟨hu, hv, hp', hq'⟩
    have hw := P.w_eq_gH_u; rw [hu] at hw
    have hh := P.h_eq_gH_v; rw [hv] at hh
    have hp := P.p_eq_gV_p'; rw [hp'] at hp
    have hq := P.q_eq_gV_q'; rw [hq'] at hq
    have hsum := P.w_add_2h_eq
    have hgEq : (P.gH : Int) = (P.gV : Int) := by omega
    have hwh : P.w = P.h := by omega
    have heh : P.e = -P.h := by unfold p at hp; omega
    exact ⟨hwh, heh⟩

/-- Primitive Dehn multi-twist multiplicities and parabolic shear parameters. -/
def mHS (P : ModelBProto) : Rat := (P.w : Rat) / (P.gH : Rat)
def mHL (P : ModelBProto) : Rat := (P.h : Rat) / (P.gH : Rat)
def mV0 (P : ModelBProto) : Rat := (P.q : Rat) / (P.gV : Rat)
def mV1 (P : ModelBProto) : Rat := (P.p : Rat) / (P.gV : Rat)

/-- Horizontal parabolic shear a = w / gH = u ∈ Q_{>0}. -/
def aQ (P : ModelBProto) : Rat := (P.w : Rat) / (P.gH : Rat)

/-- Vertical parabolic shear b = bQ0 + bQ1 · √D ∈ Q(√D)_{>0}. -/
def bQ0 (P : ModelBProto) : Rat :=
  ((P.e * P.w + 6 * P.h * P.w - 2 * P.e * P.h : Int) : Rat) / (2 * (P.w : Rat) * (P.gV : Rat))

def bQ1 (P : ModelBProto) : Rat :=
  ((P.w + 2 * P.h : Int) : Rat) / (2 * (P.w : Rat) * (P.gV : Rat))

/-- Exact 2×2 horizontal and vertical parabolic derivatives over Q(√D). -/
def DH_q (P : ModelBProto) : QSqrtD × QSqrtD × QSqrtD × QSqrtD :=
  ((1, 0), (P.aQ, 0), (0, 0), (1, 0))

def DV_q (P : ModelBProto) : QSqrtD × QSqrtD × QSqrtD × QSqrtD :=
  ((1, 0), (0, 0), (-P.bQ0, -P.bQ1), (1, 0))

theorem w_rat_ne_zero (P : ModelBProto) : (P.w : Rat) ≠ 0 :=
  rat_ofInt_ne_zero (by have := P.hw; omega)

theorem gH_rat_ne_zero (P : ModelBProto) : (P.gH : Rat) ≠ 0 :=
  rat_ofNat_ne_zero P.gH_pos

theorem gV_rat_ne_zero (P : ModelBProto) : (P.gV : Rat) ≠ 0 :=
  rat_ofNat_ne_zero P.gV_pos

end ModelBProto

/-- Converse of ModelBProto.validModelB: integer solutions of ValidModelB are exactly ModelBProto. -/
theorem validModelB_to_proto (w h e : Int)
    (hv : ModelBFamily.ValidModelB (((e * e + 4 * w * h : Int) : Rat)) (w : Rat) (h : Rat) (e : Rat)) :
    0 < w ∧ 0 < h ∧ 0 < w - e - h ∧ 0 < 2 * e + 4 * h - w := by
  rcases hv with ⟨hw, hh, _, hlo, hhi⟩
  have hwI : 0 < w := (rat_ofInt_lt_iff 0 w).mp hw
  have hhI : 0 < h := (rat_ofInt_lt_iff 0 h).mp hh
  have hloI : (e + 2 * h) * (e + 2 * h) < e * e + 4 * w * h := by
    apply (rat_ofInt_lt_iff _ _).mp
    simpa [Rat.intCast_mul, Rat.intCast_add] using hlo
  have hhiI : e * e + 4 * w * h < (e + 4 * h) * (e + 4 * h) := by
    apply (rat_ofInt_lt_iff _ _).mp
    simpa [Rat.intCast_mul, Rat.intCast_add] using hhi
  have hp : 0 < w - e - h := Classical.byContradiction fun hle => by
    have hle' : w - e - h ≤ 0 := by omega
    have hmul : 4 * h * (w - e - h) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle'
    have hdiff : e * e + 4 * w * h - (e + 2 * h) * (e + 2 * h) = 4 * h * (w - e - h) := by grind
    omega
  have hq : 0 < 2 * e + 4 * h - w := Classical.byContradiction fun hle => by
    have hle' : 2 * e + 4 * h - w ≤ 0 := by omega
    have hmul : 4 * h * (2 * e + 4 * h - w) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle'
    have hdiff : (e + 4 * h) * (e + 4 * h) - (e * e + 4 * w * h) = 4 * h * (2 * e + 4 * h - w) := by grind
    omega
  exact ⟨hwI, hhI, hp, hq⟩

/-- The canonical D = 5 minimal Model B prototype (w, h, e) = (1, 1, -1). -/
def protoD5 : ModelBProto :=
  ⟨1, 1, -1, by omega, by omega, by omega, by omega⟩

theorem protoD5_D : protoD5.D = 5 := rfl
theorem protoD5_isMinimal : protoD5.isMinimal := ⟨rfl, rfl⟩

/-! ## Section 2: Universal Q(√D) Holonomy Equivariance for ALL Model B Prototypes -/

/-- Universal horizontal holonomy equivariance: for EVERY valid prototype P : ModelBProto
    and EVERY homology class v ∈ H_1(X, Q), hol(T_H v) = D_H · hol(v) over Q(√D). -/
theorem TH_modelB_hol_equiv (P : ModelBProto) (v : X20Polygon.H1) :
    holVecD (P.w : Rat) (P.h : Rat) (P.e : Rat) (TH_op_param P.mHS P.mHL v) =
      dmulD (P.D : Rat) P.DH_q (holVecD (P.w : Rat) (P.h : Rat) (P.e : Rat) v) := by
  have hgH : (P.gH : Rat) ≠ 0 := P.gH_rat_ne_zero
  simp only [TH_op_param, dehnMultiTwist, H_cyls_param, c_S1, c_R1, c_R2, c_S2, ip,
    holVecD, basisHolD, dmulD, ModelBProto.DH_q, ModelBProto.aQ, ModelBProto.mHS, ModelBProto.mHL,
    holAddD, holScD, qdAdd, qdMul, qdSc, qdZero, Prod.mk.injEq, Rat.div_def]
  have hinv : (P.gH : Rat) * (P.gH : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hgH
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- Universal vertical holonomy equivariance: for EVERY valid prototype P : ModelBProto
    and EVERY homology class v ∈ H_1(X, Q), hol(T_V v) = D_V · hol(v) over Q(√D). -/
theorem TV_modelB_hol_equiv (P : ModelBProto) (v : X20Polygon.H1) :
    holVecD (P.w : Rat) (P.h : Rat) (P.e : Rat) (TV_op_param P.mV0 P.mV1 v) =
      dmulD (P.D : Rat) P.DV_q (holVecD (P.w : Rat) (P.h : Rat) (P.e : Rat) v) := by
  have hw : (P.w : Rat) ≠ 0 := P.w_rat_ne_zero
  have hgV : (P.gV : Rat) ≠ 0 := P.gV_rat_ne_zero
  have h2 : (2 : Rat) ≠ 0 := by decide
  have hD : (P.D : Rat) = (P.e : Rat) * (P.e : Rat) + 4 * (P.w : Rat) * (P.h : Rat) := by
    unfold ModelBProto.D
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul]; rfl
  have hp : (P.p : Rat) = (P.w : Rat) - (P.e : Rat) - (P.h : Rat) := by
    unfold ModelBProto.p; rw [Rat.intCast_sub, Rat.intCast_sub]
  have hq : (P.q : Rat) = 2 * (P.e : Rat) + 4 * (P.h : Rat) - (P.w : Rat) := by
    unfold ModelBProto.q
    rw [Rat.intCast_sub, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul]; rfl
  have hcast1 : ((P.e * P.w + 6 * P.h * P.w - 2 * P.e * P.h : Int) : Rat) =
      (P.e : Rat) * (P.w : Rat) + 6 * (P.h : Rat) * (P.w : Rat) - 2 * (P.e : Rat) * (P.h : Rat) := by
    rw [Rat.intCast_sub, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul,
        Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul]; rfl
  have hcast2 : ((P.w + 2 * P.h : Int) : Rat) = (P.w : Rat) + 2 * (P.h : Rat) := by
    rw [Rat.intCast_add, Rat.intCast_mul]; rfl
  have h2w_ne : 2 * (P.w : Rat) ≠ 0 := by
    intro h
    have := congrArg (fun z => (2 : Rat)⁻¹ * z) h
    have h2i : (2 : Rat)⁻¹ * 2 = 1 := Rat.inv_mul_cancel _ h2
    rw [Rat.mul_zero, ← Rat.mul_assoc, h2i, Rat.one_mul] at this
    exact hw this
  have hinv_den : (2 * (P.w : Rat) * (P.gV : Rat))⁻¹ =
      (2 : Rat)⁻¹ * (P.w : Rat)⁻¹ * (P.gV : Rat)⁻¹ := by
    rw [rat_inv_mul_pair h2w_ne hgV, rat_inv_mul_pair h2 hw]
  simp only [TV_op_param, dehnMultiTwist, V_cyls_param, c_V0, c_V1, c_V2, c_V3, ip,
    holVecD, basisHolD, dmulD, ModelBProto.DV_q, ModelBProto.bQ0, ModelBProto.bQ1,
    ModelBProto.mV0, ModelBProto.mV1, holAddD, holScD, qdAdd, qdMul, qdSc, qdZero, Prod.mk.injEq]
  rw [hD, hp, hq, hcast1, hcast2]
  simp only [Rat.div_def, hinv_den]
  have h1 : (P.w : Rat) * (P.w : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hw
  have h2i : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ h2
  have h3 : (P.gV : Rat) * (P.gV : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hgV
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-! ## Section 3: Exact Universal Shear Product & Global Lower Bounds in Any Ordered Field -/

section OrderedFieldSpecialization

variable {G : Type} [OrdField G] (ι : OrdFieldHom Rat G)

/-- Horizontal shear a ∈ G for prototype P. -/
def aF (P : ModelBProto) : G := ι.toFun P.aQ

/-- Vertical shear b = bQ0 + bQ1 · √D ∈ G for prototype P, given sD = √D > 0 in G. -/
def bF (P : ModelBProto) (sD : G) : G :=
  ι.toFun P.bQ0 ⊞ ι.toFun P.bQ1 ⊗ sD

/-- Exact 2×2 parabolic generators D_H = U(a, 1) and D_V = L(b, 1) in SL(2, G). -/
def DH_F (P : ModelBProto) : M2 G := U (aF ι P) 1
def DV_F (P : ModelBProto) (sD : G) : M2 G := L (bF ι P sD) 1

/-- Exact rational shear-product components:
      2 · a · b = A_int(P) + B_rat(P) · √D
    where A_int(P) = u(p'+q') + v(4p'+q') is a positive integer and
    B_rat(P) = (w + 2h) / (gH · gV). -/
def A_int (P : ModelBProto) : Nat :=
  P.u * (P.p' + P.q') + P.v * (4 * P.p' + P.q')

def B_rat (P : ModelBProto) : Rat :=
  ((P.w + 2 * P.h : Int) : Rat) / ((P.gH : Rat) * (P.gV : Rat))

theorem A_int_ge_7 (P : ModelBProto) : 7 ≤ A_int P := by
  unfold A_int
  have hu := P.u_pos; have hv := P.v_pos; have hp' := P.p'_pos; have hq' := P.q'_pos
  have h1 : 1 * (1 + 1) ≤ P.u * (P.p' + P.q') := Nat.mul_le_mul hu (by omega)
  have h2 : 1 * (4 * 1 + 1) ≤ P.v * (4 * P.p' + P.q') := Nat.mul_le_mul hv (by omega)
  omega

/-- Every non-minimal prototype satisfies A_int P ≥ 9! -/
theorem A_int_ge_9_of_not_minimal (P : ModelBProto) (hnm : ¬ P.isMinimal) :
    9 ≤ A_int P := by
  unfold A_int
  have hu := P.u_pos; have hv := P.v_pos; have hp' := P.p'_pos; have hq' := P.q'_pos
  have hnotall : ¬ (P.u = 1 ∧ P.v = 1 ∧ P.p' = 1 ∧ P.q' = 1) :=
    fun h => hnm (P.isMinimal_iff_quotients.mpr h)
  have hcases : 2 ≤ P.u ∨ 2 ≤ P.v ∨ 2 ≤ P.p' ∨ 2 ≤ P.q' := by omega
  rcases hcases with hu2 | hv2 | hp2 | hq2
  · have h1 : 2 * (1 + 1) ≤ P.u * (P.p' + P.q') := Nat.mul_le_mul hu2 (by omega)
    have h2 : 1 * (4 * 1 + 1) ≤ P.v * (4 * P.p' + P.q') := Nat.mul_le_mul hv (by omega)
    omega
  · have h1 : 1 * (1 + 1) ≤ P.u * (P.p' + P.q') := Nat.mul_le_mul hu (by omega)
    have h2 : 2 * (4 * 1 + 1) ≤ P.v * (4 * P.p' + P.q') := Nat.mul_le_mul hv2 (by omega)
    omega
  · have h1 : 1 * (2 + 1) ≤ P.u * (P.p' + P.q') := Nat.mul_le_mul hu (by omega)
    have h2 : 1 * (4 * 2 + 1) ≤ P.v * (4 * P.p' + P.q') := Nat.mul_le_mul hv (by omega)
    omega
  · have h1 : 1 * (1 + 2) ≤ P.u * (P.p' + P.q') := Nat.mul_le_mul hu (by omega)
    have h2 : 1 * (4 * 1 + 2) ≤ P.v * (4 * P.p' + P.q') := Nat.mul_le_mul hv (by omega)
    omega

/-- Exact rational identity: 2 · aQ · bQ0 = (A_int P : Rat). -/
theorem two_aQ_bQ0_eq (P : ModelBProto) :
    2 * P.aQ * P.bQ0 = (A_int P : Rat) := by
  have hw := P.w_rat_ne_zero
  have hgH := P.gH_rat_ne_zero
  have hgV := P.gV_rat_ne_zero
  have h2 : (2 : Rat) ≠ 0 := by decide
  have h2w_ne : 2 * (P.w : Rat) ≠ 0 := by
    intro h
    have := congrArg (fun z => (2 : Rat)⁻¹ * z) h
    rw [Rat.mul_zero, ← Rat.mul_assoc, Rat.inv_mul_cancel _ h2, Rat.one_mul] at this
    exact hw this
  have hA : P.e * P.w + 6 * P.h * P.w - 2 * P.e * P.h =
      (P.gH : Int) * (P.gV : Int) * (A_int P : Int) := by
    rw [P.A_num_eq, P.w_eq_gH_u, P.h_eq_gH_v, P.p_eq_gV_p', P.q_eq_gV_q']
    unfold A_int
    simp only [Int.natCast_add, Int.natCast_mul]
    grind
  have hA_rat : ((P.e * P.w + 6 * P.h * P.w - 2 * P.e * P.h : Int) : Rat) =
      (P.gH : Rat) * (P.gV : Rat) * (A_int P : Rat) := by
    rw [hA, Rat.intCast_mul, Rat.intCast_mul]
    rfl
  unfold ModelBProto.aQ ModelBProto.bQ0
  rw [hA_rat]
  simp only [Rat.div_def, rat_inv_mul_pair h2w_ne hgV, rat_inv_mul_pair h2 hw]
  have h1 : (P.w : Rat) * (P.w : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hw
  have h2i : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ h2
  have h3 : (P.gH : Rat) * (P.gH : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hgH
  have h4 : (P.gV : Rat) * (P.gV : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hgV
  grind

/-- Exact rational identity: 2 · aQ · bQ1 = B_rat P. -/
theorem two_aQ_bQ1_eq (P : ModelBProto) :
    2 * P.aQ * P.bQ1 = B_rat P := by
  have hw := P.w_rat_ne_zero
  have hgH := P.gH_rat_ne_zero
  have hgV := P.gV_rat_ne_zero
  have h2 : (2 : Rat) ≠ 0 := by decide
  have h2w_ne : 2 * (P.w : Rat) ≠ 0 := by
    intro h
    have := congrArg (fun z => (2 : Rat)⁻¹ * z) h
    rw [Rat.mul_zero, ← Rat.mul_assoc, Rat.inv_mul_cancel _ h2, Rat.one_mul] at this
    exact hw this
  unfold ModelBProto.aQ ModelBProto.bQ1 B_rat
  simp only [Rat.div_def, rat_inv_mul_pair h2w_ne hgV, rat_inv_mul_pair h2 hw,
    rat_inv_mul_pair hgH hgV]
  have h1 : (P.w : Rat) * (P.w : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hw
  have h2i : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ h2
  grind

/-- Exact universal lower bound on (B_rat P)² · D: always ≥ 36! -/
theorem B_rat_sq_D_ge_36 (P : ModelBProto) :
    (36 : Rat) ≤ B_rat P * B_rat P * (P.D : Rat) := by
  have hB : P.w + 2 * P.h = (P.gV : Int) * (2 * (P.p' : Int) + (P.q' : Int)) := by
    rw [P.w_add_2h_eq, P.p_eq_gV_p', P.q_eq_gV_q']; grind
  have hD_ge : 4 * P.w * P.h ≤ P.D := by
    unfold ModelBProto.D
    have := int_sq_nonneg P.e; omega
  have hB2_nn : 0 ≤ (P.w + 2 * P.h) * (P.w + 2 * P.h) := int_sq_nonneg _
  have h1 : (P.w + 2 * P.h) * (P.w + 2 * P.h) * (4 * P.w * P.h) ≤
      (P.w + 2 * P.h) * (P.w + 2 * P.h) * P.D :=
    Int.mul_le_mul_of_nonneg_left hD_ge hB2_nn
  have hfact : (P.w + 2 * P.h) * (P.w + 2 * P.h) * (4 * P.w * P.h) =
      ((P.gH : Int) * (P.gV : Int)) * ((P.gH : Int) * (P.gV : Int)) *
        (4 * (2 * (P.p' : Int) + (P.q' : Int)) * (2 * (P.p' : Int) + (P.q' : Int)) *
          (P.u : Int) * (P.v : Int)) := by
    rw [hB, P.w_eq_gH_u, P.h_eq_gH_v]; grind
  have hu := P.u_pos; have hv := P.v_pos; have hp' := P.p'_pos; have hq' := P.q'_pos
  have h36_int : (36 : Int) ≤
      4 * (2 * (P.p' : Int) + (P.q' : Int)) * (2 * (P.p' : Int) + (P.q' : Int)) *
        (P.u : Int) * (P.v : Int) := by
    have h2pq : (3 : Int) ≤ 2 * (P.p' : Int) + (P.q' : Int) := by omega
    have hsq : (9 : Int) ≤ (2 * (P.p' : Int) + (P.q' : Int)) * (2 * (P.p' : Int) + (P.q' : Int)) :=
      Int.mul_le_mul h2pq h2pq (by omega) (by omega)
    have h4sq : (36 : Int) ≤ 4 * (2 * (P.p' : Int) + (P.q' : Int)) * (2 * (P.p' : Int) + (P.q' : Int)) := by
      have : 4 * (2 * (P.p' : Int) + (P.q' : Int)) * (2 * (P.p' : Int) + (P.q' : Int)) =
          4 * ((2 * (P.p' : Int) + (P.q' : Int)) * (2 * (P.p' : Int) + (P.q' : Int))) := by grind
      omega
    have huv : (1 : Int) ≤ (P.u : Int) * (P.v : Int) := by
      have hu1 : (1 : Int) ≤ (P.u : Int) := by omega
      have hv1 : (1 : Int) ≤ (P.v : Int) := by omega
      have h := Int.mul_le_mul hu1 hv1 (by omega) (by omega)
      omega
    have hfin : (36 : Int) * 1 ≤
        (4 * (2 * (P.p' : Int) + (P.q' : Int)) * (2 * (P.p' : Int) + (P.q' : Int))) *
        ((P.u : Int) * (P.v : Int)) :=
      Int.mul_le_mul h4sq huv (by omega) (by omega)
    have hassoc : 4 * (2 * (P.p' : Int) + (P.q' : Int)) * (2 * (P.p' : Int) + (P.q' : Int)) *
        (P.u : Int) * (P.v : Int) =
        (4 * (2 * (P.p' : Int) + (P.q' : Int)) * (2 * (P.p' : Int) + (P.q' : Int))) *
        ((P.u : Int) * (P.v : Int)) := by grind
    omega
  have hgHV_sq_nn : 0 ≤ ((P.gH : Int) * (P.gV : Int)) * ((P.gH : Int) * (P.gV : Int)) :=
    int_sq_nonneg _
  have h2 : 36 * (((P.gH : Int) * (P.gV : Int)) * ((P.gH : Int) * (P.gV : Int))) ≤
      (P.w + 2 * P.h) * (P.w + 2 * P.h) * P.D := by
    have hmul := Int.mul_le_mul_of_nonneg_left h36_int hgHV_sq_nn
    have hcomm : 36 * (((P.gH : Int) * (P.gV : Int)) * ((P.gH : Int) * (P.gV : Int))) =
        (((P.gH : Int) * (P.gV : Int)) * ((P.gH : Int) * (P.gV : Int))) * 36 := by grind
    omega
  have h2_rat : (36 : Rat) * (((P.gH : Rat) * (P.gV : Rat)) * ((P.gH : Rat) * (P.gV : Rat))) ≤
      ((P.w + 2 * P.h : Int) : Rat) * ((P.w + 2 * P.h : Int) : Rat) * (P.D : Rat) := by
    have hr := (rat_ofInt_le_iff _ _).mpr h2
    simp only [Rat.intCast_mul, rat_ofNat_eq_intCast] at hr ⊢
    exact hr
  have hgH_pos : (0 : Rat) < (P.gH : Rat) := rat_ofNat_pos P.gH_pos
  have hgV_pos : (0 : Rat) < (P.gV : Rat) := rat_ofNat_pos P.gV_pos
  have hgHV_pos : (0 : Rat) < (P.gH : Rat) * (P.gV : Rat) := Rat.mul_pos hgH_pos hgV_pos
  have hgHV_ne : (P.gH : Rat) * (P.gV : Rat) ≠ 0 := Rat.ne_of_gt hgHV_pos
  have hden_pos : (0 : Rat) < ((P.gH : Rat) * (P.gV : Rat)) * ((P.gH : Rat) * (P.gV : Rat)) :=
    Rat.mul_pos hgHV_pos hgHV_pos
  have hinv_pos : (0 : Rat) < (((P.gH : Rat) * (P.gV : Rat)) * ((P.gH : Rat) * (P.gV : Rat)))⁻¹ :=
    Rat.inv_pos.mpr hden_pos
  have hden_ne : ((P.gH : Rat) * (P.gV : Rat)) * ((P.gH : Rat) * (P.gV : Rat)) ≠ 0 :=
    Rat.ne_of_gt hden_pos
  have hB_sq : B_rat P * B_rat P * (P.D : Rat) =
      (((P.w + 2 * P.h : Int) : Rat) * ((P.w + 2 * P.h : Int) : Rat) * (P.D : Rat)) *
      (((P.gH : Rat) * (P.gV : Rat)) * ((P.gH : Rat) * (P.gV : Rat)))⁻¹ := by
    unfold B_rat
    rw [rat_inv_mul_pair hgHV_ne hgHV_ne]
    simp only [Rat.div_def]; grind
  rw [hB_sq]
  have hmul := Rat.mul_le_mul_of_nonneg_right h2_rat (Rat.le_of_lt hinv_pos)
  have hcancel : (36 : Rat) * (((P.gH : Rat) * (P.gV : Rat)) * ((P.gH : Rat) * (P.gV : Rat))) *
      (((P.gH : Rat) * (P.gV : Rat)) * ((P.gH : Rat) * (P.gV : Rat)))⁻¹ = 36 := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hden_ne, Rat.mul_one]
  rwa [hcancel] at hmul

/-- Helper: ι maps Rat ≤ to OrdField G ≤. -/
private theorem map_rat_le {x y : Rat} (h : x ≤ y) : ι.toFun x ≼ ι.toFun y := by
  by_cases heq : x = y
  · rw [heq]; exact PingPong.le_refl _
  · exact PingPong.le_of_lt ((ι.map_lt_iff _ _).mpr (Rat.lt_of_le_of_ne h heq))

/-- Helper: ι maps (2 : Rat) to ftwo, (4 : Rat) to ffour. -/
private theorem map_rat_two : ι.toFun (2 : Rat) = (ftwo : G) := by
  have h : (2 : Rat) = (fone : Rat) ⊞ (fone : Rat) := by rw [rat_add_eq, rat_one_eq]; grind
  rw [h, ι.map_add, ι.map_one]; rfl

private theorem map_rat_four : ι.toFun (4 : Rat) = (ffour : G) := by
  have h : (4 : Rat) = (2 : Rat) ⊞ (2 : Rat) := by rw [rat_add_eq]; grind
  rw [h, ι.map_add, map_rat_two]; rfl

/-- Universal formula 2 · aF · bF = ι(A_int P) + ι(B_rat P) · sD in G. -/
theorem two_aF_bF_eq (P : ModelBProto) (sD : G) :
    ftwo ⊗ (aF ι P ⊗ bF ι P sD) =
      ι.toFun (A_int P : Rat) ⊞ ι.toFun (B_rat P) ⊗ sD := by
  unfold aF bF
  rw [OrdField.left_distrib, OrdField.left_distrib, ← OrdField.mul_assoc, ← OrdField.mul_assoc]
  rw [← map_rat_two ι, ← ι.map_mul, ← ι.map_mul]
  change ι.toFun (2 * P.aQ * P.bQ0) ⊞ ι.toFun (2 * P.aQ) ⊗ (ι.toFun P.bQ1 ⊗ sD) = _
  rw [two_aQ_bQ0_eq P]
  congr 1
  rw [← OrdField.mul_assoc, ← ι.map_mul]
  change ι.toFun (2 * P.aQ * P.bQ1) ⊗ sD = _
  rw [two_aQ_bQ1_eq P]

/-- Universal lower bound ι(B_rat P) · sD ≥ ι(6) in G for EVERY P : ModelBProto! -/
theorem B_rat_sD_ge_six (P : ModelBProto) {sD : G}
    (hsD_pos : fzero ≺ sD) (hsD_sq : sD ⊗ sD = ι.toFun (P.D : Rat)) :
    ι.toFun (6 : Rat) ≼ ι.toFun (B_rat P) ⊗ sD := by
  have hB_pos : (0 : Rat) < B_rat P := by
    unfold B_rat
    have hnum : (0 : Rat) < ((P.w + 2 * P.h : Int) : Rat) :=
      (rat_ofInt_lt_iff 0 (P.w + 2 * P.h)).mpr (by have := P.hw; have := P.hh; omega)
    have hden : (0 : Rat) < (P.gH : Rat) * (P.gV : Rat) :=
      Rat.mul_pos (rat_ofNat_pos P.gH_pos) (rat_ofNat_pos P.gV_pos)
    exact rat_div_pos hnum hden
  have hB_posG : fzero ≺ ι.toFun (B_rat P) := by
    rw [← ι.map_zero]; exact (ι.map_lt_iff _ _).mpr hB_pos
  have hprod_pos : fzero ≺ ι.toFun (B_rat P) ⊗ sD := OrdField.mul_pos _ _ hB_posG hsD_pos
  have h6_pos : fzero ≺ ι.toFun (6 : Rat) := by
    rw [← ι.map_zero]; exact (ι.map_lt_iff _ _).mpr (by decide : (0 : Rat) < 6)
  have hsq : ι.toFun (6 : Rat) ⊗ ι.toFun (6 : Rat) ≼
      (ι.toFun (B_rat P) ⊗ sD) ⊗ (ι.toFun (B_rat P) ⊗ sD) := by
    have hL : ι.toFun (6 : Rat) ⊗ ι.toFun (6 : Rat) = ι.toFun (36 : Rat) := by
      rw [← ι.map_mul]; congr 1; rw [rat_mul_eq]; grind
    have hR : (ι.toFun (B_rat P) ⊗ sD) ⊗ (ι.toFun (B_rat P) ⊗ sD) =
        ι.toFun (B_rat P * B_rat P * (P.D : Rat)) := by
      have hcomm : (ι.toFun (B_rat P) ⊗ sD) ⊗ (ι.toFun (B_rat P) ⊗ sD) =
          (ι.toFun (B_rat P) ⊗ ι.toFun (B_rat P)) ⊗ (sD ⊗ sD) := by
        rw [OrdField.mul_assoc, ← OrdField.mul_assoc sD, OrdField.mul_comm sD (ι.toFun (B_rat P)),
            OrdField.mul_assoc (ι.toFun (B_rat P)) sD sD, ← OrdField.mul_assoc]
      rw [hcomm, hsD_sq, ← ι.map_mul, ← ι.map_mul]; rfl
    rw [hL, hR]
    exact map_rat_le ι (B_rat_sq_D_ge_36 P)
  exact Classical.byContradiction fun hnot => by
    have hlt : ι.toFun (B_rat P) ⊗ sD ≺ ι.toFun (6 : Rat) := PingPong.lt_of_not_ge hnot
    have h1 := mul_lt_mul_of_pos_right hlt hprod_pos
    have h2 := mul_lt_mul_of_pos_left hlt h6_pos
    have h3 := OrdField.lt_trans _ _ _ h1 h2
    exact OrdField.lt_irrefl _ (PingPong.lt_of_le_of_lt hsq h3)

/-- Positivity of aF, bF, and universal lower bound aF · bF ≥ 13/2 > 4 for EVERY P : ModelBProto! -/
theorem modelB_shear_pos_and_gt_four (P : ModelBProto) {sD : G}
    (hsD_pos : fzero ≺ sD) (hsD_sq : sD ⊗ sD = ι.toFun (P.D : Rat)) :
    fzero ≺ aF ι P ∧ fzero ≺ bF ι P sD ∧ ffour ≺ aF ι P ⊗ bF ι P sD := by
  have haQ_pos : (0 : Rat) < P.aQ := by
    unfold ModelBProto.aQ
    exact rat_div_pos ((rat_ofInt_lt_iff 0 P.w).mpr P.hw) (rat_ofNat_pos P.gH_pos)
  have ha_pos : fzero ≺ aF ι P := by
    unfold aF; rw [← ι.map_zero]; exact (ι.map_lt_iff _ _).mpr haQ_pos
  have hA7 : ι.toFun (7 : Rat) ≼ ι.toFun (A_int P : Rat) := by
    apply map_rat_le ι
    rw [rat_ofNat_eq_intCast]
    exact (rat_ofInt_le_iff 7 (A_int P : Int)).mpr (by have := A_int_ge_7 P; omega)
  have hB6 : ι.toFun (6 : Rat) ≼ ι.toFun (B_rat P) ⊗ sD := B_rat_sD_ge_six ι P hsD_pos hsD_sq
  have h13 : ι.toFun (13 : Rat) ≼ ftwo ⊗ (aF ι P ⊗ bF ι P sD) := by
    rw [two_aF_bF_eq ι P sD]
    have h76 : (13 : Rat) = (7 : Rat) ⊞ (6 : Rat) := by rw [rat_add_eq]; grind
    rw [h76, ι.map_add]
    exact PingPong.add_le_add hA7 hB6
  have h8lt13 : ι.toFun (8 : Rat) ≺ ι.toFun (13 : Rat) := (ι.map_lt_iff _ _).mpr (by decide : (8 : Rat) < 13)
  have h8lt : ftwo ⊗ ffour ≺ ftwo ⊗ (aF ι P ⊗ bF ι P sD) := by
    have h8 : ftwo ⊗ (ffour : G) = ι.toFun (8 : Rat) := by
      rw [← map_rat_two ι, ← map_rat_four ι, ← ι.map_mul]; congr 1; rw [rat_mul_eq]; grind
    rw [h8]; exact PingPong.lt_of_lt_of_le h8lt13 h13
  have hab4 : ffour ≺ aF ι P ⊗ bF ι P sD := Classical.byContradiction fun hle => by
    have hle' := PingPong.le_of_not_gt hle
    have hmul : ftwo ⊗ (aF ι P ⊗ bF ι P sD) ≼ ftwo ⊗ ffour := by
      rcases hle' with hlt | heq
      · exact PingPong.le_of_lt (mul_lt_mul_of_pos_left hlt zero_lt_two)
      · rw [heq]; exact PingPong.le_refl _
    exact OrdField.lt_irrefl _ (PingPong.lt_of_lt_of_le h8lt hmul)
  have hb_pos : fzero ≺ bF ι P sD := Classical.byContradiction fun hle => by
    have hab0 : fzero ≺ aF ι P ⊗ bF ι P sD := OrdField.lt_trans _ _ _ zero_lt_four hab4
    have hle' := PingPong.le_of_not_gt hle
    have hneg : aF ι P ⊗ bF ι P sD ≼ fzero := by
      rcases hle' with hlt | heq
      · have hmul := mul_lt_mul_of_pos_left hlt ha_pos
        rw [mul_zero] at hmul; exact PingPong.le_of_lt hmul
      · rw [heq, mul_zero]; exact PingPong.le_refl _
    exact OrdField.lt_irrefl _ (PingPong.lt_of_lt_of_le hab0 hneg)
  exact ⟨ha_pos, hb_pos, hab4⟩

/-- UNIVERSAL NON-MINIMAL BOUND: For EVERY non-minimal prototype P : ModelBProto,
    aF · bF ≥ 15/2, hence aF · bF - 2 ≥ 11/2! -/
theorem modelB_nonminimal_ab_ge_15_halves (P : ModelBProto) (hnm : ¬ P.isMinimal) {sD : G}
    (hsD_pos : fzero ≺ sD) (hsD_sq : sD ⊗ sD = ι.toFun (P.D : Rat)) :
    ι.toFun (15 / 2 : Rat) ≼ aF ι P ⊗ bF ι P sD := by
  have hA9 : ι.toFun (9 : Rat) ≼ ι.toFun (A_int P : Rat) := by
    apply map_rat_le ι
    rw [rat_ofNat_eq_intCast]
    exact (rat_ofInt_le_iff 9 (A_int P : Int)).mpr (by have := A_int_ge_9_of_not_minimal P hnm; omega)
  have hB6 : ι.toFun (6 : Rat) ≼ ι.toFun (B_rat P) ⊗ sD := B_rat_sD_ge_six ι P hsD_pos hsD_sq
  have h15 : ι.toFun (15 : Rat) ≼ ftwo ⊗ (aF ι P ⊗ bF ι P sD) := by
    rw [two_aF_bF_eq ι P sD]
    have h96 : (15 : Rat) = (9 : Rat) ⊞ (6 : Rat) := by rw [rat_add_eq]; grind
    rw [h96, ι.map_add]
    exact PingPong.add_le_add hA9 hB6
  have h15_eq : ι.toFun (15 : Rat) = ftwo ⊗ ι.toFun (15 / 2 : Rat) := by
    rw [← map_rat_two ι, ← ι.map_mul]; congr 1; rw [rat_mul_eq]; grind
  rw [h15_eq] at h15
  exact Classical.byContradiction fun hnot => by
    have hlt := PingPong.lt_of_not_ge hnot
    have hmul := mul_lt_mul_of_pos_left hlt zero_lt_two
    exact OrdField.lt_irrefl _ (PingPong.lt_of_le_of_lt h15 hmul)

theorem modelB_nonminimal_trace_ge_11_halves (P : ModelBProto) (hnm : ¬ P.isMinimal) {sD : G}
    (hsD_pos : fzero ≺ sD) (hsD_sq : sD ⊗ sD = ι.toFun (P.D : Rat)) :
    ι.toFun (11 / 2 : Rat) ≼ (aF ι P ⊗ bF ι P sD) ⊖ ftwo := by
  have h15 := modelB_nonminimal_ab_ge_15_halves ι P hnm hsD_pos hsD_sq
  have h11 : ι.toFun (11 / 2 : Rat) = ι.toFun (15 / 2 : Rat) ⊖ ftwo := by
    rw [← map_rat_two ι, ← ι.map_neg, ← ι.map_add]; congr 1; rw [rat_add_eq, rat_neg_eq]; grind
  rw [h11]
  exact PingPong.add_le_add h15 (PingPong.le_refl _)

/-- EXACT MINIMAL TRACE AT D = 5: For EVERY minimal prototype P (i.e. (d, d, -d), including
    protoD5 = (1, 1, -1)), t_min := aF · bF - 2 satisfies:
      1. t_min² - 3 · t_min - 9 = 0   (exact minimal polynomial over Z)
      2. 4854/1000 < t_min < 4855/1000 < 11/2   (strictly below every non-minimal prototype!). -/
theorem modelB_minimal_exact_trace (P : ModelBProto) (hmin : P.isMinimal) {sD : G}
    (hsD_pos : fzero ≺ sD) (hsD_sq : sD ⊗ sD = ι.toFun (P.D : Rat)) :
    let t := (aF ι P ⊗ bF ι P sD) ⊖ ftwo
    t ⊗ t ⊖ ι.toFun (3 : Rat) ⊗ t ⊖ ι.toFun (9 : Rat) = fzero ∧
    ι.toFun (4854 / 1000 : Rat) ≺ t ∧
    t ≺ ι.toFun (4855 / 1000 : Rat) ∧
    t ≺ ι.toFun (11 / 2 : Rat) := by
  rcases P.isMinimal_iff_quotients.mp hmin with ⟨hu, hv, hp', hq'⟩
  have hA7 : A_int P = 7 := by unfold A_int; rw [hu, hv, hp', hq']
  rcases hmin with ⟨hwh, heh⟩
  have hgH : P.gH = P.h.natAbs := by unfold ModelBProto.gH; rw [hwh]; exact Nat.gcd_self _
  have hgV : P.gV = P.h.natAbs := by
    unfold ModelBProto.gV ModelBProto.p ModelBProto.q
    have hp : P.w - P.e - P.h = P.h := by omega
    have hq : 2 * P.e + 4 * P.h - P.w = P.h := by omega
    rw [hp, hq]; exact Nat.gcd_self _
  have hh_rat : (P.h.natAbs : Rat) = (P.h : Rat) := by
    rw [rat_ofNat_eq_intCast]
    have : (P.h.natAbs : Int) = P.h := by have := P.hh; omega
    rw [this]
  have hh_ne : (P.h : Rat) ≠ 0 := rat_ofInt_ne_zero (by have := P.hh; omega)
  have hD5 : (P.D : Rat) = 5 * (P.h : Rat) * (P.h : Rat) := by
    have hI : P.D = 5 * P.h * P.h := by unfold ModelBProto.D; rw [hwh, heh]; grind
    rw [hI, Rat.intCast_mul, Rat.intCast_mul]; rfl
  have hB3 : B_rat P = 3 / (P.h : Rat) := by
    unfold B_rat
    rw [hgH, hgV, hh_rat]
    have hw3 : ((P.w + 2 * P.h : Int) : Rat) = 3 * (P.h : Rat) := by
      have hI : P.w + 2 * P.h = 3 * P.h := by omega
      rw [hI, Rat.intCast_mul]; rfl
    rw [hw3]
    simp only [Rat.div_def, rat_inv_mul_pair hh_ne hh_ne]
    have h1 : (P.h : Rat) * (P.h : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hh_ne
    grind
  let s : G := ι.toFun (B_rat P) ⊗ sD
  have hs_pos : fzero ≺ s := by
    have hB_pos : (0 : Rat) < B_rat P := by
      rw [hB3]
      exact rat_div_pos (by decide : (0 : Rat) < 3) ((rat_ofInt_lt_iff 0 P.h).mpr P.hh)
    have hB_posG : fzero ≺ ι.toFun (B_rat P) := by rw [← ι.map_zero]; exact (ι.map_lt_iff _ _).mpr hB_pos
    exact OrdField.mul_pos _ _ hB_posG hsD_pos
  have hs_sq : s ⊗ s = ι.toFun (45 : Rat) := by
    change (ι.toFun (B_rat P) ⊗ sD) ⊗ (ι.toFun (B_rat P) ⊗ sD) = ι.toFun (45 : Rat)
    have hcomm : (ι.toFun (B_rat P) ⊗ sD) ⊗ (ι.toFun (B_rat P) ⊗ sD) =
        (ι.toFun (B_rat P) ⊗ ι.toFun (B_rat P)) ⊗ (sD ⊗ sD) := by
      rw [OrdField.mul_assoc, ← OrdField.mul_assoc sD, OrdField.mul_comm sD (ι.toFun (B_rat P)),
          OrdField.mul_assoc (ι.toFun (B_rat P)) sD sD, ← OrdField.mul_assoc]
    rw [hcomm, hsD_sq, ← ι.map_mul, ← ι.map_mul]
    congr 1
    change B_rat P * B_rat P * (P.D : Rat) = 45
    rw [hB3, hD5]
    simp only [Rat.div_def]
    have h1 : (P.h : Rat) * (P.h : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hh_ne
    grind
  let t : G := (aF ι P ⊗ bF ι P sD) ⊖ ftwo
  have h2t : ftwo ⊗ t = ι.toFun (3 : Rat) ⊞ s := by
    have h2ab := two_aF_bF_eq ι P sD
    rw [hA7] at h2ab
    change ftwo ⊗ ((aF ι P ⊗ bF ι P sD) ⊖ ftwo) = ι.toFun (3 : Rat) ⊞ s
    rw [OrdField.left_distrib, h2ab, mul_neg]
    have h7 : ι.toFun ((7 : Nat) : Rat) = ι.toFun (3 : Rat) ⊞ ftwo ⊗ ftwo := by
      rw [← map_rat_two ι, ← ι.map_mul, ← ι.map_add]; congr 1
      rw [rat_add_eq, rat_mul_eq]; grind
    change (ι.toFun ((7 : Nat) : Rat) ⊞ s) ⊞ ⊝(ftwo ⊗ ftwo) = ι.toFun (3 : Rat) ⊞ s
    rw [h7, OrdField.add_assoc (ι.toFun (3 : Rat)), OrdField.add_comm (ftwo ⊗ ftwo) s,
        ← OrdField.add_assoc (ι.toFun (3 : Rat)), OrdField.add_assoc,
        OrdField.add_neg, add_zero]
  have hquad : t ⊗ t ⊖ ι.toFun (3 : Rat) ⊗ t ⊖ ι.toFun (9 : Rat) = fzero := by
    have h4 : ffour ⊗ (t ⊗ t ⊖ ι.toFun (3 : Rat) ⊗ t ⊖ ι.toFun (9 : Rat)) = fzero := by
      have h4_22 : (ffour : G) = ftwo ⊗ ftwo := by
        rw [← map_rat_four ι, ← map_rat_two ι, ← ι.map_mul]; congr 1; rw [rat_mul_eq]; grind
      have h4t2 : ffour ⊗ (t ⊗ t) = (ftwo ⊗ t) ⊗ (ftwo ⊗ t) := by
        rw [h4_22, OrdField.mul_assoc, ← OrdField.mul_assoc ftwo t t,
            OrdField.mul_comm ftwo t, OrdField.mul_assoc t ftwo t, ← OrdField.mul_assoc,
            OrdField.mul_comm t ftwo]
      have h4_3t : ffour ⊗ (ι.toFun (3 : Rat) ⊗ t) = ι.toFun (6 : Rat) ⊗ (ftwo ⊗ t) := by
        rw [← map_rat_four ι, ← map_rat_two ι, ← OrdField.mul_assoc, ← ι.map_mul,
            ← OrdField.mul_assoc, ← ι.map_mul]
        congr 1; congr 1; simp only [rat_mul_eq]; grind
      have h4_9 : ffour ⊗ ι.toFun (9 : Rat) = ι.toFun (36 : Rat) := by
        rw [← map_rat_four ι, ← ι.map_mul]; congr 1; rw [rat_mul_eq]; grind
      rw [OrdField.left_distrib, OrdField.left_distrib, mul_neg, mul_neg, h4t2, h4_3t, h4_9, h2t]
      rw [right_distrib (ι.toFun (3 : Rat)) s (ι.toFun (3 : Rat) ⊞ s),
          OrdField.left_distrib (ι.toFun (3 : Rat)) (ι.toFun (3 : Rat)) s,
          OrdField.left_distrib s (ι.toFun (3 : Rat)) s,
          OrdField.left_distrib (ι.toFun (6 : Rat)) (ι.toFun (3 : Rat)) s,
          hs_sq, OrdField.mul_comm s (ι.toFun (3 : Rat))]
      have h33 : ι.toFun (3 : Rat) ⊗ ι.toFun (3 : Rat) = ι.toFun (9 : Rat) := by
        rw [← ι.map_mul]; congr 1; rw [rat_mul_eq]; grind
      have h63 : ι.toFun (6 : Rat) ⊗ ι.toFun (3 : Rat) = ι.toFun (18 : Rat) := by
        rw [← ι.map_mul]; congr 1; rw [rat_mul_eq]; grind
      have h6s : ι.toFun (6 : Rat) ⊗ s = ι.toFun (3 : Rat) ⊗ s ⊞ ι.toFun (3 : Rat) ⊗ s := by
        have h6 : (6 : Rat) = (3 : Rat) ⊞ (3 : Rat) := by rw [rat_add_eq]; grind
        rw [h6, ι.map_add, right_distrib]
      rw [h33, h63, h6s, neg_add_rev, neg_add_rev]
      have h945 : ι.toFun (9 : Rat) ⊞ ι.toFun (45 : Rat) = ι.toFun (54 : Rat) := by
        rw [← ι.map_add]; congr 1; rw [rat_add_eq]; grind
      have h1836 : ⊝(ι.toFun (18 : Rat)) ⊞ ⊝(ι.toFun (36 : Rat)) = ⊝(ι.toFun (54 : Rat)) := by
        rw [← neg_add_rev, ← ι.map_add]; congr 1; congr 1; rw [rat_add_eq]; grind
      have hL : (ι.toFun (9 : Rat) ⊞ ι.toFun (3 : Rat) ⊗ s) ⊞
          (ι.toFun (3 : Rat) ⊗ s ⊞ ι.toFun (45 : Rat)) =
          ι.toFun (54 : Rat) ⊞ (ι.toFun (3 : Rat) ⊗ s ⊞ ι.toFun (3 : Rat) ⊗ s) := by
        rw [OrdField.add_assoc (ι.toFun (9 : Rat)),
            ← OrdField.add_assoc (ι.toFun (3 : Rat) ⊗ s) (ι.toFun (3 : Rat) ⊗ s),
            OrdField.add_comm (ι.toFun (3 : Rat) ⊗ s ⊞ ι.toFun (3 : Rat) ⊗ s) (ι.toFun (45 : Rat)),
            ← OrdField.add_assoc (ι.toFun (9 : Rat)), h945]
      have hR : (⊝(ι.toFun (18 : Rat)) ⊞ (⊝(ι.toFun (3 : Rat) ⊗ s) ⊞ ⊝(ι.toFun (3 : Rat) ⊗ s))) ⊞
          ⊝(ι.toFun (36 : Rat)) =
          ⊝(ι.toFun (54 : Rat)) ⊞ (⊝(ι.toFun (3 : Rat) ⊗ s) ⊞ ⊝(ι.toFun (3 : Rat) ⊗ s)) := by
        rw [OrdField.add_assoc (⊝(ι.toFun (18 : Rat))),
            OrdField.add_comm (⊝(ι.toFun (3 : Rat) ⊗ s) ⊞ ⊝(ι.toFun (3 : Rat) ⊗ s)) (⊝(ι.toFun (36 : Rat))),
            ← OrdField.add_assoc (⊝(ι.toFun (18 : Rat))), h1836]
      rw [OrdField.add_assoc, hL, hR]
      rw [OrdField.add_assoc (ι.toFun (54 : Rat)),
          ← OrdField.add_assoc (ι.toFun (3 : Rat) ⊗ s ⊞ ι.toFun (3 : Rat) ⊗ s) (⊝(ι.toFun (54 : Rat))),
          OrdField.add_comm (ι.toFun (3 : Rat) ⊗ s ⊞ ι.toFun (3 : Rat) ⊗ s) (⊝(ι.toFun (54 : Rat))),
          OrdField.add_assoc (⊝(ι.toFun (54 : Rat))),
          ← OrdField.add_assoc (ι.toFun (54 : Rat)) (⊝(ι.toFun (54 : Rat))),
          OrdField.add_neg, OrdField.zero_add,
          OrdField.add_assoc (ι.toFun (3 : Rat) ⊗ s),
          ← OrdField.add_assoc (ι.toFun (3 : Rat) ⊗ s) (⊝(ι.toFun (3 : Rat) ⊗ s)),
          OrdField.add_neg, OrdField.zero_add, OrdField.add_neg]
    have hinv := congrArg (OrdField.mul (finv ffour)) h4
    rw [← OrdField.mul_assoc, inv_mul_cancel (ne_of_gt zero_lt_four), OrdField.one_mul, mul_zero] at hinv
    exact hinv
  have hs_gt : ι.toFun (6708 / 1000 : Rat) ≺ s := Classical.byContradiction fun hle => by
    have hpos : fzero ≺ ι.toFun (6708 / 1000 : Rat) := by
      rw [← ι.map_zero]; exact (ι.map_lt_iff _ _).mpr (by grind : (0 : Rat) < 6708 / 1000)
    have hsq : ι.toFun (6708 / 1000 : Rat) ⊗ ι.toFun (6708 / 1000 : Rat) ≺ s ⊗ s := by
      rw [← ι.map_mul, hs_sq]; exact (ι.map_lt_iff _ _).mpr (by grind : (6708 / 1000 : Rat) * (6708 / 1000) < 45)
    have hle' := PingPong.le_of_not_gt hle
    rcases hle' with hlt | heq
    · have h1 := mul_lt_mul_of_pos_right hlt hs_pos
      have h2 := mul_lt_mul_of_pos_left hlt hpos
      exact OrdField.lt_irrefl _ (OrdField.lt_trans _ _ _ hsq (OrdField.lt_trans _ _ _ h1 h2))
    · rw [heq] at hsq; exact OrdField.lt_irrefl _ hsq
  have hs_lt : s ≺ ι.toFun (6710 / 1000 : Rat) := Classical.byContradiction fun hle => by
    have hpos : fzero ≺ ι.toFun (6710 / 1000 : Rat) := by
      rw [← ι.map_zero]; exact (ι.map_lt_iff _ _).mpr (by grind : (0 : Rat) < 6710 / 1000)
    have hsq : s ⊗ s ≺ ι.toFun (6710 / 1000 : Rat) ⊗ ι.toFun (6710 / 1000 : Rat) := by
      rw [← ι.map_mul, hs_sq]; exact (ι.map_lt_iff _ _).mpr (by grind : (45 : Rat) < (6710 / 1000) * (6710 / 1000))
    have hle' := PingPong.le_of_not_gt hle
    rcases hle' with hlt | heq
    · have h1 := mul_lt_mul_of_pos_right hlt hpos
      have h2 := mul_lt_mul_of_pos_left hlt hs_pos
      exact OrdField.lt_irrefl _ (OrdField.lt_trans _ _ _ hsq (OrdField.lt_trans _ _ _ h1 h2))
    · rw [heq] at hsq; exact OrdField.lt_irrefl _ hsq
  have ht_gt : ι.toFun (4854 / 1000 : Rat) ≺ t := Classical.byContradiction fun hle => by
    have h2 : ftwo ⊗ ι.toFun (4854 / 1000 : Rat) ≺ ftwo ⊗ t := by
      rw [h2t]
      have hL : ftwo ⊗ ι.toFun (4854 / 1000 : Rat) =
          ι.toFun (3 : Rat) ⊞ ι.toFun (6708 / 1000 : Rat) := by
        rw [← map_rat_two ι, ← ι.map_mul, ← ι.map_add]; congr 1; rw [rat_add_eq, rat_mul_eq]; grind
      rw [hL]; exact OrdField.add_lt_add_left _ _ _ hs_gt
    have hle' := PingPong.le_of_not_gt hle
    rcases hle' with hlt | heq
    · exact OrdField.lt_irrefl _ (OrdField.lt_trans _ _ _ h2 (mul_lt_mul_of_pos_left hlt zero_lt_two))
    · rw [heq] at h2; exact OrdField.lt_irrefl _ h2
  have ht_lt : t ≺ ι.toFun (4855 / 1000 : Rat) := Classical.byContradiction fun hle => by
    have h2 : ftwo ⊗ t ≺ ftwo ⊗ ι.toFun (4855 / 1000 : Rat) := by
      rw [h2t]
      have hR : ftwo ⊗ ι.toFun (4855 / 1000 : Rat) =
          ι.toFun (3 : Rat) ⊞ ι.toFun (6710 / 1000 : Rat) := by
        rw [← map_rat_two ι, ← ι.map_mul, ← ι.map_add]; congr 1; rw [rat_add_eq, rat_mul_eq]; grind
      rw [hR]; exact OrdField.add_lt_add_left _ _ _ hs_lt
    have hle' := PingPong.le_of_not_gt hle
    rcases hle' with hlt | heq
    · exact OrdField.lt_irrefl _ (OrdField.lt_trans _ _ _ h2 (mul_lt_mul_of_pos_left hlt zero_lt_two))
    · rw [heq] at h2; exact OrdField.lt_irrefl _ h2
  have ht_lt_11 : t ≺ ι.toFun (11 / 2 : Rat) :=
    OrdField.lt_trans _ _ _ ht_lt ((ι.map_lt_iff _ _).mpr (by grind : (4855 / 1000 : Rat) < 11 / 2))
  exact ⟨hquad, ht_gt, ht_lt, ht_lt_11⟩

/-! ## Section 4: Universal Ping-Pong & Minimal-Trace Theorems for the Infinite Model B Family -/

/-- UNIVERSAL PING-PONG FREE GROUP THEOREM: For EVERY valid Model B prototype P : ModelBProto,
    the 2-parabolic subgroup ⟨D_H, D_V⟩ ⊂ SL(2, Q(√D)) is free of rank 2:
    every non-empty reduced word evaluates to a matrix ≠ ±I. -/
theorem modelB_ping_pong_free_rank2 (P : ModelBProto) {sD : G}
    (hsD_pos : fzero ≺ sD) (hsD_sq : sD ⊗ sD = ι.toFun (P.D : Rat))
    (w : RedWord) :
    evalRed (aF ι P) (bF ι P sD) w ≠ id2 ∧
    evalRed (aF ι P) (bF ι P sD) w ≠ negId2 := by
  rcases modelB_shear_pos_and_gt_four ι P hsD_pos hsD_sq with ⟨ha, hb, hab⟩
  exact ping_pong_free_rank2 ha hb (PingPong.le_of_lt hab) w

/-- UNIVERSAL MINIMAL-TRACE LOWER BOUND (UL & LU) for EVERY Model B prototype P and EVERY
    valid alternating word w, with exact uniqueness characterization. -/
theorem modelB_universal_min_trace_ge (P : ModelBProto) {sD : G}
    (hsD_pos : fzero ≺ sD) (hsD_sq : sD ⊗ sD = ι.toFun (P.D : Rat))
    (w : AltWord) (hw : ValidAlt w) :
    (aF ι P ⊗ bF ι P sD) ⊖ ftwo ≼ absF (tr2 (evalAltUL (aF ι P) (bF ι P sD) w)) := by
  rcases modelB_shear_pos_and_gt_four ι P hsD_pos hsD_sq with ⟨ha, hb, hab⟩
  exact universal_min_trace_ge ha hb hab w hw

theorem modelB_universal_min_trace_iff (P : ModelBProto) {sD : G}
    (hsD_pos : fzero ≺ sD) (hsD_sq : sD ⊗ sD = ι.toFun (P.D : Rat))
    (w : AltWord) (hw : ValidAlt w) :
    absF (tr2 (evalAltUL (aF ι P) (bF ι P sD) w)) = (aF ι P ⊗ bF ι P sD) ⊖ ftwo ↔
      w = [(1, 1)] ∨ w = [(-1, -1)] := by
  rcases modelB_shear_pos_and_gt_four ι P hsD_pos hsD_sq with ⟨ha, hb, hab⟩
  exact universal_min_trace_iff ha hb hab w hw

theorem modelB_universal_min_trace_LU_ge (P : ModelBProto) {sD : G}
    (hsD_pos : fzero ≺ sD) (hsD_sq : sD ⊗ sD = ι.toFun (P.D : Rat))
    (w : AltWord) (hw : ValidAlt w) :
    (aF ι P ⊗ bF ι P sD) ⊖ ftwo ≼ absF (tr2 (evalAltLU (aF ι P) (bF ι P sD) w)) := by
  rcases modelB_shear_pos_and_gt_four ι P hsD_pos hsD_sq with ⟨ha, hb, hab⟩
  exact universal_min_trace_LU_ge ha hb hab w hw

theorem modelB_universal_min_trace_LU_iff (P : ModelBProto) {sD : G}
    (hsD_pos : fzero ≺ sD) (hsD_sq : sD ⊗ sD = ι.toFun (P.D : Rat))
    (w : AltWord) (hw : ValidAlt w) :
    absF (tr2 (evalAltLU (aF ι P) (bF ι P sD) w)) = (aF ι P ⊗ bF ι P sD) ⊖ ftwo ↔
      w = [(1, 1)] ∨ w = [(-1, -1)] := by
  rcases modelB_shear_pos_and_gt_four ι P hsD_pos hsD_sq with ⟨ha, hb, hab⟩
  exact universal_min_trace_LU_iff ha hb hab w hw

/-- GLOBAL TRACE SEPARATION: For EVERY non-minimal Model B prototype P and EVERY valid
    alternating word w, |tr(W)| ≥ 11/2 (strictly beating the D = 5 global minimum
    t_min = (3 + 3√5)/2 < 4855/1000 < 11/2). -/
theorem modelB_global_min_trace_nonminimal (P : ModelBProto) (hnm : ¬ P.isMinimal) {sD : G}
    (hsD_pos : fzero ≺ sD) (hsD_sq : sD ⊗ sD = ι.toFun (P.D : Rat))
    (w : AltWord) (hw : ValidAlt w) :
    ι.toFun (11 / 2 : Rat) ≼ absF (tr2 (evalAltUL (aF ι P) (bF ι P sD) w)) :=
  PingPong.le_trans (modelB_nonminimal_trace_ge_11_halves ι P hnm hsD_pos hsD_sq)
                    (modelB_universal_min_trace_ge ι P hsD_pos hsD_sq w hw)

end OrderedFieldSpecialization

/-! ## Section 5: Exact Minimal Dilatation Polynomial, Certified Bracket & Global Dilatation Theorem -/

/-- Minimal integer reciprocal quartic polynomial of the global minimum dilatation
    λ_min = (t_min + √(t_min² - 4)) / 2 where t_min = (3 + 3√5)/2:
      P_min(λ) = λ⁴ - 3λ³ - 7λ² - 3λ + 1. -/
def minDilatationPoly (l : Rat) : Rat :=
  l * l * l * l - 3 * l * l * l - 7 * l * l - 3 * l + 1

/-- Exact reciprocal reduction: P_min(λ) = λ² · ((λ + 1/λ)² - 3(λ + 1/λ) - 9) for λ ≠ 0. -/
theorem minDilatationPoly_reduction (l : Rat) (hl : l ≠ 0) :
    minDilatationPoly l = l * l * ((l + 1 / l) * (l + 1 / l) - 3 * (l + 1 / l) - 9) := by
  have h := ModelBFamily.recQuartic_reduction 3 (-7) l hl
  simp only [ModelBFamily.recQuartic, ModelBFamily.traceQuad] at h
  unfold minDilatationPoly
  grind

/-- Certified rational sign change on P_min(λ):
    P_min(46385/10000) < 0 < P_min(46386/10000). -/
theorem minDilatationPoly_sign_change :
    minDilatationPoly (46385 / 10000) < 0 ∧ 0 < minDilatationPoly (46386 / 10000) := by
  simp only [minDilatationPoly]; constructor <;> grind

/-- Helper: algebraic factorization (A - B)(A + B - C) = (A² - CA - N) - (B² - CB - N). -/
private theorem root_to_eq {G : Type} [OrdField G] {t lam : G}
    (hroot : lam ⊗ lam ⊖ t ⊗ lam ⊞ fone = fzero) :
    lam ⊗ lam ⊞ fone = t ⊗ lam := by
  have h1 := congrArg (fun x => x ⊞ t ⊗ lam) hroot
  rw [OrdField.zero_add, OrdField.add_assoc, OrdField.add_comm fone (t ⊗ lam),
      ← OrdField.add_assoc (lam ⊗ lam ⊞ ⊝(t ⊗ lam)),
      OrdField.add_assoc (lam ⊗ lam), OrdField.add_comm (⊝(t ⊗ lam)) (t ⊗ lam),
      OrdField.add_neg, add_zero] at h1
  exact h1

private theorem quad_diff_factor {G : Type} [OrdField G] (A B C N : G) :
    (A ⊖ B) ⊗ (A ⊞ B ⊖ C) = (A ⊗ A ⊖ C ⊗ A ⊖ N) ⊖ (B ⊗ B ⊖ C ⊗ B ⊖ N) := by
  have hL : (A ⊖ B) ⊗ (A ⊞ B ⊖ C) =
      (A ⊗ A ⊞ ⊝(C ⊗ A)) ⊞ (C ⊗ B ⊞ ⊝(B ⊗ B)) := by
    rw [right_distrib A (⊝B), neg_mul,
        OrdField.left_distrib A (A ⊞ B) (⊝C), OrdField.left_distrib A A B,
        OrdField.left_distrib B (A ⊞ B) (⊝C), OrdField.left_distrib B A B,
        mul_neg, mul_neg, neg_add_rev, neg_add_rev, neg_neg,
        OrdField.mul_comm B A, OrdField.mul_comm A C, OrdField.mul_comm B C]
    rw [OrdField.add_assoc (A ⊗ A) (A ⊗ B), OrdField.add_comm (A ⊗ B) (⊝(C ⊗ A)),
        ← OrdField.add_assoc (A ⊗ A),
        OrdField.add_assoc (A ⊗ A ⊞ ⊝(C ⊗ A)) (A ⊗ B),
        ← OrdField.add_assoc (A ⊗ B), ← OrdField.add_assoc (A ⊗ B),
        OrdField.add_neg, OrdField.zero_add, OrdField.add_comm (⊝(B ⊗ B)) (C ⊗ B)]
  have hR : (A ⊗ A ⊖ C ⊗ A ⊖ N) ⊖ (B ⊗ B ⊖ C ⊗ B ⊖ N) =
      (A ⊗ A ⊞ ⊝(C ⊗ A)) ⊞ (C ⊗ B ⊞ ⊝(B ⊗ B)) := by
    rw [neg_add_rev, neg_add_rev, neg_neg, neg_neg,
        OrdField.add_assoc (A ⊗ A ⊞ ⊝(C ⊗ A)) (⊝N),
        OrdField.add_comm (⊝(B ⊗ B) ⊞ C ⊗ B) N,
        ← OrdField.add_assoc (⊝N) N, OrdField.add_comm (⊝N) N,
        OrdField.add_neg, OrdField.zero_add, OrdField.add_comm (⊝(B ⊗ B)) (C ⊗ B)]
  rw [hL, hR]

/-- Over ANY OrdField G, every dilatation λ > 1 with trace t = λ + 1/λ satisfying
    t² - 3t - 9 = 0 satisfies:
      1. Exact quartic root: λ⁴ - 3λ³ - 7λ² - 3λ + 1 = 0
      2. Certified rational bracket: 46385/10000 < λ < 46386/10000. -/
theorem minDilatation_exact_and_bracket {G : Type} [OrdField G] (ι : OrdFieldHom Rat G)
    {t lam : G} (hlam : fone ≺ lam)
    (hquad : t ⊗ t ⊖ ι.toFun (3 : Rat) ⊗ t ⊖ ι.toFun (9 : Rat) = fzero)
    (ht_lo : ι.toFun (4854 / 1000 : Rat) ≺ t)
    (hroot : lam ⊗ lam ⊖ t ⊗ lam ⊞ fone = fzero) :
    (lam ⊗ lam ⊗ lam ⊗ lam ⊖ ι.toFun (3 : Rat) ⊗ (lam ⊗ lam ⊗ lam) ⊖
      ι.toFun (7 : Rat) ⊗ (lam ⊗ lam) ⊖ ι.toFun (3 : Rat) ⊗ lam ⊞ fone = fzero) ∧
    ι.toFun (46385 / 10000 : Rat) ≺ lam ∧
    lam ≺ ι.toFun (46386 / 10000 : Rat) := by
  have hlam_eq : lam ⊗ lam ⊞ fone = t ⊗ lam := root_to_eq hroot
  have htlam : t ⊗ lam = lam ⊗ lam ⊞ fone := hlam_eq.symm
  -- 1. Multiply t² - 3t - 9 = 0 by λ²: (tλ)² - 3(tλ)λ - 9λ² = 0, substitute tλ = λ² + 1!
  have hquartic : lam ⊗ lam ⊗ lam ⊗ lam ⊖ ι.toFun (3 : Rat) ⊗ (lam ⊗ lam ⊗ lam) ⊖
      ι.toFun (7 : Rat) ⊗ (lam ⊗ lam) ⊖ ι.toFun (3 : Rat) ⊗ lam ⊞ fone = fzero := by
    have hmul := congrArg (fun x => x ⊗ (lam ⊗ lam)) hquad
    rw [zero_mul] at hmul
    rw [right_distrib, right_distrib, neg_mul, neg_mul] at hmul
    have h1 : (t ⊗ t) ⊗ (lam ⊗ lam) = (t ⊗ lam) ⊗ (t ⊗ lam) := by
      rw [OrdField.mul_assoc, ← OrdField.mul_assoc t lam lam,
          OrdField.mul_comm t lam, OrdField.mul_assoc lam t lam, ← OrdField.mul_assoc,
          OrdField.mul_comm lam t]
    have h2 : (ι.toFun (3 : Rat) ⊗ t) ⊗ (lam ⊗ lam) = ι.toFun (3 : Rat) ⊗ ((t ⊗ lam) ⊗ lam) := by
      rw [OrdField.mul_assoc, OrdField.mul_assoc, ← OrdField.mul_assoc t lam lam]
    rw [h1, h2, htlam] at hmul
    rw [right_distrib (lam ⊗ lam) fone (lam ⊗ lam ⊞ fone),
        OrdField.left_distrib (lam ⊗ lam) (lam ⊗ lam) fone,
        OrdField.one_mul, mul_one,
        right_distrib (lam ⊗ lam) fone lam, OrdField.one_mul,
        OrdField.left_distrib (ι.toFun (3 : Rat))] at hmul
    have h9 : ι.toFun (9 : Rat) = ι.toFun (7 : Rat) ⊞ ι.toFun (2 : Rat) := by
      rw [← ι.map_add]; congr 1; rw [rat_add_eq]; grind
    have h2ll : ι.toFun (2 : Rat) ⊗ (lam ⊗ lam) = lam ⊗ lam ⊞ lam ⊗ lam := by
      rw [map_rat_two ι]; unfold ftwo; rw [right_distrib, OrdField.one_mul]
    rw [h9, right_distrib, h2ll, neg_add_rev, neg_add_rev, neg_add_rev] at hmul
    have hll : (lam ⊗ lam) ⊗ (lam ⊗ lam) = lam ⊗ lam ⊗ lam ⊗ lam := by
      rw [← OrdField.mul_assoc]
    have hlll : (lam ⊗ lam) ⊗ lam = lam ⊗ lam ⊗ lam := rfl
    rw [hll, hlll] at hmul
    let L4 := lam ⊗ lam ⊗ lam ⊗ lam
    let L3 := ι.toFun (3 : Rat) ⊗ (lam ⊗ lam ⊗ lam)
    let L2 := lam ⊗ lam
    let L7 := ι.toFun (7 : Rat) ⊗ (lam ⊗ lam)
    let L1 := ι.toFun (3 : Rat) ⊗ lam
    change (((L4 ⊞ L2) ⊞ (L2 ⊞ fone)) ⊞ (⊝L3 ⊞ ⊝L1)) ⊞ (⊝L7 ⊞ (⊝L2 ⊞ ⊝L2)) = fzero at hmul
    change (((L4 ⊞ ⊝L3) ⊞ ⊝L7) ⊞ ⊝L1) ⊞ fone = fzero
    have hrearr :
        (((L4 ⊞ L2) ⊞ (L2 ⊞ fone)) ⊞ (⊝L3 ⊞ ⊝L1)) ⊞ (⊝L7 ⊞ (⊝L2 ⊞ ⊝L2)) =
        (((L4 ⊞ ⊝L3) ⊞ ⊝L7) ⊞ ⊝L1) ⊞ fone := by
      have hc1 : (L4 ⊞ L2) ⊞ (L2 ⊞ fone) = (L4 ⊞ fone) ⊞ (L2 ⊞ L2) := by
        rw [OrdField.add_assoc L4, ← OrdField.add_assoc L2 L2 fone,
            OrdField.add_comm (L2 ⊞ L2) fone, ← OrdField.add_assoc L4]
      rw [hc1, OrdField.add_comm (⊝L7) (⊝L2 ⊞ ⊝L2)]
      rw [OrdField.add_assoc (L4 ⊞ fone),
          OrdField.add_assoc (L4 ⊞ fone),
          OrdField.add_assoc (L2 ⊞ L2) (⊝L3 ⊞ ⊝L1),
          OrdField.add_comm (⊝L3 ⊞ ⊝L1) ((⊝L2 ⊞ ⊝L2) ⊞ ⊝L7),
          ← OrdField.add_assoc (L2 ⊞ L2),
          ← OrdField.add_assoc (L2 ⊞ L2) (⊝L2 ⊞ ⊝L2)]
      have hc2 : (L2 ⊞ L2) ⊞ (⊝L2 ⊞ ⊝L2) = fzero := by
        rw [OrdField.add_assoc L2 L2, ← OrdField.add_assoc L2 (⊝L2),
            OrdField.add_neg, OrdField.zero_add, OrdField.add_neg]
      rw [hc2, OrdField.zero_add]
      rw [OrdField.add_comm (⊝L7) (⊝L3 ⊞ ⊝L1),
          OrdField.add_assoc (⊝L3) (⊝L1) (⊝L7),
          OrdField.add_comm (⊝L1) (⊝L7),
          ← OrdField.add_assoc (⊝L3) (⊝L7) (⊝L1),
          OrdField.add_comm L4 fone, OrdField.add_assoc fone L4,
          OrdField.add_comm fone, ← OrdField.add_assoc L4 (⊝L3 ⊞ ⊝L7),
          ← OrdField.add_assoc L4 (⊝L3) (⊝L7)]
    rw [← hrearr]; exact hmul
  -- 2. Certified bracket 46385/10000 < λ < 46386/10000 via dilatation_strict_mono!
  have hlo : ι.toFun (46385 / 10000 : Rat) ≺ lam := by
    let rQ : Rat := 46385 / 10000
    let trQ : Rat := rQ + 1 / rQ
    have htr_lt_t : ι.toFun trQ ≺ t := Classical.byContradiction fun hle => by
      have hpoly_neg : trQ * trQ - 3 * trQ - 9 < 0 := by grind
      have htr_gt_32 : (3 / 2 : Rat) < trQ := by grind
      have hdiff_neg : ι.toFun trQ ⊗ ι.toFun trQ ⊖ ι.toFun (3 : Rat) ⊗ ι.toFun trQ ⊖ ι.toFun (9 : Rat) ≺
          t ⊗ t ⊖ ι.toFun (3 : Rat) ⊗ t ⊖ ι.toFun (9 : Rat) := by
        rw [hquad, ← ι.map_zero]
        have hL : ι.toFun trQ ⊗ ι.toFun trQ ⊖ ι.toFun (3 : Rat) ⊗ ι.toFun trQ ⊖ ι.toFun (9 : Rat) =
            ι.toFun (trQ * trQ - 3 * trQ - 9) := by
          rw [← ι.map_mul, ← ι.map_mul, ← ι.map_neg, ← ι.map_neg, ← ι.map_add, ← ι.map_add]
          congr 1; simp only [rat_add_eq, rat_mul_eq, rat_neg_eq]; grind
        rw [hL]; exact (ι.map_lt_iff _ _).mpr hpoly_neg
      have hle' := PingPong.le_of_not_gt hle
      have hsum_pos : fzero ≺ ι.toFun trQ ⊞ t ⊖ ι.toFun (3 : Rat) := by
        have htr_gt : ι.toFun (3 / 2 : Rat) ≺ ι.toFun trQ := (ι.map_lt_iff _ _).mpr htr_gt_32
        have ht_gt : ι.toFun (3 / 2 : Rat) ≺ t :=
          OrdField.lt_trans _ _ _ ((ι.map_lt_iff _ _).mpr (by grind : (3 / 2 : Rat) < 4854 / 1000)) ht_lo
        have hadd := PingPong.add_lt_add_of_lt_of_le htr_gt (PingPong.le_of_lt ht_gt)
        have h3 : ι.toFun (3 / 2 : Rat) ⊞ ι.toFun (3 / 2 : Rat) = ι.toFun (3 : Rat) := by
          rw [← ι.map_add]; congr 1; rw [rat_add_eq]; grind
        rw [h3] at hadd; exact PingPong.sub_pos.mpr hadd
      have hge0 : fzero ≼ (ι.toFun trQ ⊖ t) ⊗ (ι.toFun trQ ⊞ t ⊖ ι.toFun (3 : Rat)) := by
        rcases hle' with hlt | heq
        · exact PingPong.le_of_lt (OrdField.mul_pos _ _ (PingPong.sub_pos.mpr hlt) hsum_pos)
        · rw [heq, PingPong.sub_self, zero_mul]; exact PingPong.le_refl _
      rw [quad_diff_factor (ι.toFun trQ) t (ι.toFun (3 : Rat)) (ι.toFun (9 : Rat))] at hge0
      have hneg := PingPong.sub_pos.mpr hdiff_neg
      have hcontra := PingPong.add_lt_add_of_le_of_lt hge0 hneg
      rw [OrdField.zero_add] at hcontra
      have hcancel : ∀ x y : G, (x ⊖ y) ⊞ (y ⊖ x) = fzero := fun x y => by
        rw [OrdField.add_assoc, ← OrdField.add_assoc (⊝y) y, OrdField.add_comm (⊝y) y,
            OrdField.add_neg, OrdField.zero_add, OrdField.add_neg]
      rw [hcancel] at hcontra
      exact OrdField.lt_irrefl _ hcontra
    have hrQ_gt1 : fone ≺ ι.toFun rQ := by
      rw [← ι.map_one]; exact (ι.map_lt_iff _ _).mpr (by grind : (1 : Rat) < 46385 / 10000)
    have hrQ_root : ι.toFun rQ ⊗ ι.toFun rQ ⊖ ι.toFun trQ ⊗ ι.toFun rQ ⊞ fone = fzero := by
      have : rQ * rQ - trQ * rQ + 1 = 0 := by grind
      have hL : ι.toFun rQ ⊗ ι.toFun rQ ⊖ ι.toFun trQ ⊗ ι.toFun rQ ⊞ fone =
          ι.toFun (rQ * rQ - trQ * rQ + 1) := by
        rw [← ι.map_mul, ← ι.map_mul, ← ι.map_neg, ← ι.map_add, ← ι.map_one, ← ι.map_add]
        congr 1; simp only [rat_add_eq, rat_mul_eq, rat_neg_eq, rat_one_eq]; grind
      rw [hL, this]; exact ι.map_zero
    exact (dilatation_strict_mono hrQ_gt1 hlam (root_to_eq hrQ_root) (root_to_eq hroot)).mp htr_lt_t
  have hhi : lam ≺ ι.toFun (46386 / 10000 : Rat) := by
    let rQ : Rat := 46386 / 10000
    let trQ : Rat := rQ + 1 / rQ
    have ht_lt_tr : t ≺ ι.toFun trQ := Classical.byContradiction fun hle => by
      have hpoly_pos : 0 < trQ * trQ - 3 * trQ - 9 := by grind
      have htr_gt_32 : (3 / 2 : Rat) < trQ := by grind
      have hdiff_pos : t ⊗ t ⊖ ι.toFun (3 : Rat) ⊗ t ⊖ ι.toFun (9 : Rat) ≺
          ι.toFun trQ ⊗ ι.toFun trQ ⊖ ι.toFun (3 : Rat) ⊗ ι.toFun trQ ⊖ ι.toFun (9 : Rat) := by
        rw [hquad, ← ι.map_zero]
        have hR : ι.toFun trQ ⊗ ι.toFun trQ ⊖ ι.toFun (3 : Rat) ⊗ ι.toFun trQ ⊖ ι.toFun (9 : Rat) =
            ι.toFun (trQ * trQ - 3 * trQ - 9) := by
          rw [← ι.map_mul, ← ι.map_mul, ← ι.map_neg, ← ι.map_neg, ← ι.map_add, ← ι.map_add]
          congr 1; simp only [rat_add_eq, rat_mul_eq, rat_neg_eq]; grind
        rw [hR]; exact (ι.map_lt_iff _ _).mpr hpoly_pos
      have hle' := PingPong.le_of_not_gt hle
      have hsum_pos : fzero ≺ t ⊞ ι.toFun trQ ⊖ ι.toFun (3 : Rat) := by
        have htr_gt : ι.toFun (3 / 2 : Rat) ≺ ι.toFun trQ := (ι.map_lt_iff _ _).mpr htr_gt_32
        have ht_gt : ι.toFun (3 / 2 : Rat) ≺ t :=
          OrdField.lt_trans _ _ _ ((ι.map_lt_iff _ _).mpr (by grind : (3 / 2 : Rat) < 4854 / 1000)) ht_lo
        have hadd := PingPong.add_lt_add_of_lt_of_le ht_gt (PingPong.le_of_lt htr_gt)
        have h3 : ι.toFun (3 / 2 : Rat) ⊞ ι.toFun (3 / 2 : Rat) = ι.toFun (3 : Rat) := by
          rw [← ι.map_add]; congr 1; rw [rat_add_eq]; grind
        rw [h3] at hadd; exact PingPong.sub_pos.mpr hadd
      have hge0 : fzero ≼ (t ⊖ ι.toFun trQ) ⊗ (t ⊞ ι.toFun trQ ⊖ ι.toFun (3 : Rat)) := by
        rcases hle' with hlt | heq
        · exact PingPong.le_of_lt (OrdField.mul_pos _ _ (PingPong.sub_pos.mpr hlt) hsum_pos)
        · rw [heq, PingPong.sub_self, zero_mul]; exact PingPong.le_refl _
      rw [quad_diff_factor t (ι.toFun trQ) (ι.toFun (3 : Rat)) (ι.toFun (9 : Rat))] at hge0
      have hneg := PingPong.sub_pos.mpr hdiff_pos
      have hcontra := PingPong.add_lt_add_of_le_of_lt hge0 hneg
      rw [OrdField.zero_add] at hcontra
      have hcancel : ∀ x y : G, (x ⊖ y) ⊞ (y ⊖ x) = fzero := fun x y => by
        rw [OrdField.add_assoc, ← OrdField.add_assoc (⊝y) y, OrdField.add_comm (⊝y) y,
            OrdField.add_neg, OrdField.zero_add, OrdField.add_neg]
      rw [hcancel] at hcontra
      exact OrdField.lt_irrefl _ hcontra
    have hrQ_gt1 : fone ≺ ι.toFun rQ := by
      rw [← ι.map_one]; exact (ι.map_lt_iff _ _).mpr (by grind : (1 : Rat) < 46386 / 10000)
    have hrQ_root : ι.toFun rQ ⊗ ι.toFun rQ ⊖ ι.toFun trQ ⊗ ι.toFun rQ ⊞ fone = fzero := by
      have : rQ * rQ - trQ * rQ + 1 = 0 := by grind
      have hL : ι.toFun rQ ⊗ ι.toFun rQ ⊖ ι.toFun trQ ⊗ ι.toFun rQ ⊞ fone =
          ι.toFun (rQ * rQ - trQ * rQ + 1) := by
        rw [← ι.map_mul, ← ι.map_mul, ← ι.map_neg, ← ι.map_add, ← ι.map_one, ← ι.map_add]
        congr 1; simp only [rat_add_eq, rat_mul_eq, rat_neg_eq, rat_one_eq]; grind
      rw [hL, this]; exact ι.map_zero
    exact (dilatation_strict_mono hlam hrQ_gt1 (root_to_eq hroot) (root_to_eq hrQ_root)).mp ht_lt_tr
  exact ⟨hquartic, hlo, hhi⟩

/-- DILATATION SEPARATION FOR NON-MINIMAL PROTOTYPES:
    Every dilatation λ > 1 with trace t ≥ 11/2 satisfies λ > 531/100 > 46386/10000 > λ_min! -/
theorem nonminimal_dilatation_gt_531_100 {G : Type} [OrdField G] (ι : OrdFieldHom Rat G)
    {t lam : G} (ht : ι.toFun (11 / 2 : Rat) ≼ t) (hlam : fone ≺ lam)
    (hroot : lam ⊗ lam ⊖ t ⊗ lam ⊞ fone = fzero) :
    ι.toFun (531 / 100 : Rat) ≺ lam := by
  let rQ : Rat := 531 / 100
  let trQ : Rat := rQ + 1 / rQ
  have htr_lt : trQ < 11 / 2 := by grind
  have htr_lt_t : ι.toFun trQ ≺ t := PingPong.lt_of_lt_of_le ((ι.map_lt_iff _ _).mpr htr_lt) ht
  have hrQ_gt1 : fone ≺ ι.toFun rQ := by
    rw [← ι.map_one]; exact (ι.map_lt_iff _ _).mpr (by grind : (1 : Rat) < 531 / 100)
  have hrQ_root : ι.toFun rQ ⊗ ι.toFun rQ ⊖ ι.toFun trQ ⊗ ι.toFun rQ ⊞ fone = fzero := by
    have : rQ * rQ - trQ * rQ + 1 = 0 := by grind
    have hL : ι.toFun rQ ⊗ ι.toFun rQ ⊖ ι.toFun trQ ⊗ ι.toFun rQ ⊞ fone =
        ι.toFun (rQ * rQ - trQ * rQ + 1) := by
      rw [← ι.map_mul, ← ι.map_mul, ← ι.map_neg, ← ι.map_add, ← ι.map_one, ← ι.map_add]
      congr 1; simp only [rat_add_eq, rat_mul_eq, rat_neg_eq, rat_one_eq]; grind
    rw [hL, this]; exact ι.map_zero
  exact (dilatation_strict_mono hrQ_gt1 hlam (root_to_eq hrQ_root) (root_to_eq hroot)).mp htr_lt_t

/-- HEADLINE GLOBAL MINIMAL-DILATATION THEOREM FOR THE INFINITE MODEL B FAMILY:
    For EVERY valid Model B prototype P : ModelBProto, EVERY valid alternating word
    w in ⟨D_H, D_V⟩, and EVERY dilatation λ > 1 of evalAltUL (aF P) (bF P) w:
      (a) If P is NOT minimal (not a scaling of D = 5, (1, 1, -1)), then
          λ > 531/100 > 46386/10000 > λ_min.
      (b) If P IS minimal (D = 5 scaling), then for the shortest-word dilatation λ_min:
          λ ≥ λ_min, with equality iff w = [(1, 1)] or w = [(-1, -1)]. -/
theorem modelB_global_min_dilatation_nonminimal {G : Type} [OrdField G] (ι : OrdFieldHom Rat G)
    (P : ModelBProto) (hnm : ¬ P.isMinimal) {sD : G}
    (hsD_pos : fzero ≺ sD) (hsD_sq : sD ⊗ sD = ι.toFun (P.D : Rat))
    (w : AltWord) (hw : ValidAlt w) {lam : G} (hlam : fone ≺ lam)
    (hroot : lam ⊗ lam ⊖ absF (tr2 (evalAltUL (aF ι P) (bF ι P sD) w)) ⊗ lam ⊞ fone = fzero) :
    ι.toFun (531 / 100 : Rat) ≺ lam :=
  nonminimal_dilatation_gt_531_100 ι
    (modelB_global_min_trace_nonminimal ι P hnm hsD_pos hsD_sq w hw) hlam hroot

theorem modelB_global_min_dilatation_minimal {G : Type} [OrdField G] (ι : OrdFieldHom Rat G)
    (P : ModelBProto) (_hmin : P.isMinimal) {sD : G}
    (hsD_pos : fzero ≺ sD) (hsD_sq : sD ⊗ sD = ι.toFun (P.D : Rat))
    (w : AltWord) (hw : ValidAlt w) {lamMin lam : G}
    (hlamMin : fone ≺ lamMin) (hlam : fone ≺ lam)
    (hrootMin : lamMin ⊗ lamMin ⊖ ((aF ι P ⊗ bF ι P sD) ⊖ ftwo) ⊗ lamMin ⊞ fone = fzero)
    (hroot : lam ⊗ lam ⊖ absF (tr2 (evalAltUL (aF ι P) (bF ι P sD) w)) ⊗ lam ⊞ fone = fzero) :
    lamMin ≼ lam ∧ (lam = lamMin ↔ w = [(1, 1)] ∨ w = [(-1, -1)]) := by
  have hge := modelB_universal_min_trace_ge ι P hsD_pos hsD_sq w hw
  have hiff := modelB_universal_min_trace_iff ι P hsD_pos hsD_sq w hw
  constructor
  · exact (dilatation_mono_le hlamMin hlam (root_to_eq hrootMin) (root_to_eq hroot)).mp hge
  · constructor
    · intro heq
      rw [heq] at hroot
      have hlam_pos : fzero ≺ lamMin := OrdField.lt_trans _ _ _ zero_lt_one hlamMin
      have hlam_ne : lamMin ≠ fzero := ne_of_gt hlam_pos
      have ht1 : absF (tr2 (evalAltUL (aF ι P) (bF ι P sD) w)) ⊗ lamMin = lamMin ⊗ lamMin ⊞ fone :=
        (root_to_eq hroot).symm
      have ht2 : ((aF ι P ⊗ bF ι P sD) ⊖ ftwo) ⊗ lamMin = lamMin ⊗ lamMin ⊞ fone :=
        (root_to_eq hrootMin).symm
      have hteq_mul : absF (tr2 (evalAltUL (aF ι P) (bF ι P sD) w)) ⊗ lamMin =
          ((aF ι P ⊗ bF ι P sD) ⊖ ftwo) ⊗ lamMin := ht1.trans ht2.symm
      have hteq : absF (tr2 (evalAltUL (aF ι P) (bF ι P sD) w)) = (aF ι P ⊗ bF ι P sD) ⊖ ftwo := by
        have := congrArg (fun x => x ⊗ finv lamMin) hteq_mul
        rwa [OrdField.mul_assoc, OrdField.mul_assoc, OrdField.mul_comm lamMin (finv lamMin), inv_mul_cancel hlam_ne, mul_one, mul_one] at this
      exact hiff.mp hteq
    · intro hshort
      have hteq := hiff.mpr hshort
      rw [hteq] at hroot
      have hle1 := (dilatation_mono_le hlamMin hlam (root_to_eq hrootMin) (root_to_eq hroot)).mp (PingPong.le_refl _)
      have hle2 := (dilatation_mono_le hlam hlamMin (root_to_eq hroot) (root_to_eq hrootMin)).mp (PingPong.le_refl _)
      exact PingPong.le_antisymm hle2 hle1

/-- EXISTENCE OF THE ORDERED FIELD EXTENSION FOR EVERY PROTOTYPE P : ModelBProto:
    Guarantees that the universal theorems above apply non-vacuously to EVERY valid
    Model B prototype (square or non-square D) via exists_sqrt_extension! -/
theorem modelB_exists_ordered_field (P : ModelBProto) :
    ∃ (G : Type) (_ : OrdField G) (ι : OrdFieldHom Rat G) (sD : G),
      fzero ≺ sD ∧ sD ⊗ sD = ι.toFun (P.D : Rat) := by
  have hD_pos : (0 : Rat) < (P.D : Rat) := (rat_ofInt_lt_iff 0 P.D).mpr P.D_pos
  exact exists_sqrt_extension (F := Rat) (Δ := (P.D : Rat)) hD_pos

end ModelBMinDilatation
