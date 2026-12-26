import X20SymplecticNoGo

/-!
X20PolygonHomology.lean. Full Tier 2, core Lean 4 only (no Mathlib, no axiom, no sorry).

Derives the exact H_1^+ horizontal and vertical Dehn multi-twists directly from the
Lanneau–Nguyen Model B D = 8 Prym eigenform X_8(2, 1, 0, 0) in ΩE_8(6) ⊂ H(6)
(Lanneau–Nguyen, arXiv:1802.04879 Prop. 2.2 / Fig. 2 right; arXiv:2210.13503 §4.4).

Surface X_8(2, 1, 0, 0):
- Four rectangles in Q(√2)²: two (√2/2 × √2/2) squares S1, S2 and two (1 × 1/2) rectangles R1, R2.
- CW complex: V = 1 cone point (total angle 14π, genus g = 4, stratum H(6)), E = 11 edges, F = 4 faces.
- Three independent face-boundary relations leave the 8-element Z-basis of H_1(X, Z):
    e_0 = h1, e_1 = h2, e_2 = h3, e_3 = h4, e_4 = vS1, e_5 = vR1, e_6 = vR2, e_7 = vS2.

Proves:
* Exact unimodular skew-symmetric intersection form Ω_8 on H_1(X, Z) and H_1(X, Q) (Ω_8 · Ω_8⁻¹ = I_8).
* Exact Prym involution τ_* (τ_*² = I_8, τ_*^T Ω_8 τ_* = Ω_8, hol(τ_* v) = -hol(v)).
* Exact 4D +1-eigenspace H_1^+ Darboux basis (γL, γS, δL, δS) on which Ω_8 restricts to 2·X20.J.
* General Dehn multi-twist operator dehnMultiTwist: proved symplectic on H_1 for any
  pairwise-disjoint cylinder family, and proved to commute with τ_* for any τ-paired family.
* Instantiation on the exact horizontal and vertical cylinder decompositions of X_8(2, 1, 0, 0):
  - Exact Q(√2) holonomy equivariance:
      hol(TH_op v) = [[1, 2], [0, 1]] · hol(v),
      hol(TV_op v) = [[1, 0], [-(3+2√2), 1]] · hol(v).
  - Exact restriction to the H_1^+ Darboux basis:
      TH_geom = [[1,0,1,0],[0,1,0,2],[0,0,1,0],[0,0,0,1]]  (block-diagonal),
      TV_geom = [[1,0,0,0],[0,1,0,0],[-2,-2,1,0],[-2,-3,0,1]] (couples long and short blocks),
    both proved in Sp(4, Q) with respect to X20.J.
-/

namespace X20Polygon

open X20

/-! ## Exact Q(√2) arithmetic for holonomy periods -/

abbrev Q2 := Rat × Rat

def q2zero : Q2 := (0, 0)
def q2one : Q2 := (1, 0)
def q2add (x y : Q2) : Q2 := (x.1 + y.1, x.2 + y.2)
def q2neg (x : Q2) : Q2 := (-x.1, -x.2)
def q2mul (x y : Q2) : Q2 := (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def q2sc (k : Rat) (x : Q2) : Q2 := (k * x.1, k * x.2)

abbrev Hol := Q2 × Q2

def holZero : Hol := (q2zero, q2zero)
def holAdd (u v : Hol) : Hol := (q2add u.1 v.1, q2add u.2 v.2)
def holNeg (u : Hol) : Hol := (q2neg u.1, q2neg u.2)
def holSc (k : Rat) (u : Hol) : Hol := (q2sc k u.1, q2sc k u.2)

/-- Action of a 2×2 matrix over Q(√2) on a holonomy vector. -/
def dmul (D : Q2 × Q2 × Q2 × Q2) (v : Hol) : Hol :=
  (q2add (q2mul D.1 v.1) (q2mul D.2.1 v.2),
   q2add (q2mul D.2.2.1 v.1) (q2mul D.2.2.2 v.2))

/-- Exact holonomy vectors of the 8 CW basis edges [h1, h2, h3, h4, vS1, vR1, vR2, vS2] of X_8(2,1,0,0).
Lengths: t1 = -1 + √2, t2 = 1 - √2/2, s = √2/2, H = 1/2. -/
def basisHol : Nat → Hol
  | 0 => ((-1, 1), q2zero)        -- h1: (-1 + √2, 0)
  | 1 => ((1, -1/2), q2zero)      -- h2: (1 - √2/2, 0)
  | 2 => ((1, -1/2), q2zero)      -- h3: (1 - √2/2, 0)
  | 3 => ((-1, 1), q2zero)        -- h4: (-1 + √2, 0)
  | 4 => (q2zero, (0, 1/2))       -- vS1: (0, √2/2)
  | 5 => (q2zero, (1/2, 0))       -- vR1: (0, 1/2)
  | 6 => (q2zero, (1/2, 0))       -- vR2: (0, 1/2)
  | 7 => (q2zero, (0, 1/2))       -- vS2: (0, √2/2)
  | _ => holZero

/-! ## 8D integral homology H_1(X, Z) and rational homology H_1(X, Q) -/

abbrev M8Z := Nat → Nat → Int
abbrev H1 := Nat → Rat
abbrev M8 := Nat → Nat → Rat

def EqH1 (u v : H1) : Prop := ∀ i, i < 8 → u i = v i
def Eq8Z (X Y : M8Z) : Prop := ∀ i, i < 8 → ∀ j, j < 8 → X i j = Y i j

def id8Z : M8Z := fun i j => if i = j then 1 else 0
def sum8Z (f : Nat → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
def mm8Z (X Y : M8Z) : M8Z := fun i j => sum8Z fun k => X i k * Y k j
def transp8Z (X : M8Z) : M8Z := fun i j => X j i

def m8Zeq (X Y : M8Z) : Bool :=
  (List.range 8).all fun i => (List.range 8).all fun j => decide (X i j = Y i j)

theorem m8Zeq_iff (X Y : M8Z) : m8Zeq X Y = true ↔ Eq8Z X Y := by
  simp [m8Zeq, Eq8Z, List.all_eq_true, List.mem_range]

/-- Exact ribbon-graph intersection matrix Ω_8 on [h1, h2, h3, h4, vS1, vR1, vR2, vS2] over Z. -/
def Omega8Z : M8Z := fun i j =>
  match i, j with
  | 0, 4 =>  1 | 0, 6 => -1 | 0, 7 =>  1
  | 1, 6 =>  1 | 1, 7 => -1
  | 2, 4 => -1 | 2, 5 =>  1
  | 3, 4 =>  1 | 3, 5 => -1 | 3, 7 =>  1
  | 4, 0 => -1 | 4, 2 =>  1 | 4, 3 => -1
  | 5, 2 => -1 | 5, 3 =>  1
  | 6, 0 =>  1 | 6, 1 => -1
  | 7, 0 => -1 | 7, 1 =>  1 | 7, 3 => -1
  | _, _ => 0

/-- Exact integer inverse of Ω_8 (certifying unimodularity det(Ω_8) = 1). -/
def Omega8Z_inv : M8Z := fun i j =>
  match i, j with
  | 0, 4 => -1 | 0, 5 => -1
  | 1, 4 => -1 | 1, 5 => -1 | 1, 6 => -1
  | 2, 5 => -1 | 2, 6 => -1 | 2, 7 => -1
  | 3, 6 => -1 | 3, 7 => -1
  | 4, 0 =>  1 | 4, 1 =>  1
  | 5, 0 =>  1 | 5, 1 =>  1 | 5, 2 =>  1
  | 6, 1 =>  1 | 6, 2 =>  1 | 6, 3 =>  1
  | 7, 2 =>  1 | 7, 3 =>  1
  | _, _ => 0

/-- Prym involution τ_* on H_1(X, Z): h1 ↔ -h4, h2 ↔ -h3, vS1 ↔ -vS2, vR1 ↔ -vR2. -/
def tau8Z : M8Z := fun i j =>
  match i, j with
  | 0, 3 => -1 | 3, 0 => -1
  | 1, 2 => -1 | 2, 1 => -1
  | 4, 7 => -1 | 7, 4 => -1
  | 5, 6 => -1 | 6, 5 => -1
  | _, _ => 0

theorem Omega8_skew : Eq8Z Omega8Z (fun i j => -Omega8Z j i) :=
  (m8Zeq_iff _ _).mp (by decide)

theorem Omega8_unimodular_right : Eq8Z (mm8Z Omega8Z Omega8Z_inv) id8Z :=
  (m8Zeq_iff _ _).mp (by decide)

theorem Omega8_unimodular_left : Eq8Z (mm8Z Omega8Z_inv Omega8Z) id8Z :=
  (m8Zeq_iff _ _).mp (by decide)

theorem tau8_invol : Eq8Z (mm8Z tau8Z tau8Z) id8Z :=
  (m8Zeq_iff _ _).mp (by decide)

theorem tau8_symp : Eq8Z (mm8Z (mm8Z (transp8Z tau8Z) Omega8Z) tau8Z) Omega8Z :=
  (m8Zeq_iff _ _).mp (by decide)

/-! ## Rational intersection pairing ⟨u, v⟩ = u^T Ω_8 v and τ_* on H_1(X, Q) -/

/-- Explicit sparse form of ⟨u, v⟩ = u^T Ω_8 v. -/
def ip (u v : H1) : Rat :=
  u 0 * (v 4 - v 6 + v 7) + u 1 * (v 6 - v 7) + u 2 * (-v 4 + v 5) + u 3 * (v 4 - v 5 + v 7) -
  (v 0 * (u 4 - u 6 + u 7) + v 1 * (u 6 - u 7) + v 2 * (-u 4 + u 5) + v 3 * (u 4 - u 5 + u 7))

def sum8 (f : Nat → Rat) : Rat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

/-- Verify that the sparse formula ip matches the full 8×8 sum ∑_{i,j<8} u_i Ω_{ij} v_j. -/
theorem ip_eq_sum8 (u v : H1) :
    ip u v = sum8 fun i => u i * sum8 fun j => (Omega8Z i j : Rat) * v j := by
  simp only [ip, sum8, Omega8Z]
  grind

/-- Action of τ_* on H_1(X, Q). -/
def tauOp (v : H1) : H1 := fun i =>
  match i with
  | 0 => -v 3 | 1 => -v 2 | 2 => -v 1 | 3 => -v 0
  | 4 => -v 7 | 5 => -v 6 | 6 => -v 5 | 7 => -v 4
  | _ => 0

theorem tauOp_invol (v : H1) : EqH1 (tauOp (tauOp v)) v := by
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp only [tauOp]; grind
  | _ + 8 => omega

theorem ip_skew (u v : H1) : ip u v = -ip v u := by
  simp only [ip]; grind

theorem ip_self_zero (u : H1) : ip u u = 0 := by
  have h := ip_skew u u; grind

theorem ip_add_left (u1 u2 v : H1) :
    ip (fun i => u1 i + u2 i) v = ip u1 v + ip u2 v := by
  simp only [ip]; grind

theorem ip_add_right (u v1 v2 : H1) :
    ip u (fun i => v1 i + v2 i) = ip u v1 + ip u v2 := by
  simp only [ip]; grind

theorem ip_sub_left (u1 u2 v : H1) :
    ip (fun i => u1 i - u2 i) v = ip u1 v - ip u2 v := by
  simp only [ip]; grind

theorem ip_sub_right (u v1 v2 : H1) :
    ip u (fun i => v1 i - v2 i) = ip u v1 - ip u v2 := by
  simp only [ip]; grind

theorem ip_sc_left (k : Rat) (u v : H1) :
    ip (fun i => k * u i) v = k * ip u v := by
  simp only [ip]; grind

theorem ip_sc_right (k : Rat) (u v : H1) :
    ip u (fun i => k * v i) = k * ip u v := by
  simp only [ip]; grind

theorem ip_tau (u v : H1) : ip (tauOp u) (tauOp v) = ip u v := by
  simp only [ip, tauOp]; grind

/-- Holonomy of any 1-cycle v ∈ H_1(X, Q). -/
def holVec (v : H1) : Hol :=
  holAdd
    (holAdd (holAdd (holSc (v 0) (basisHol 0)) (holSc (v 1) (basisHol 1)))
            (holAdd (holSc (v 2) (basisHol 2)) (holSc (v 3) (basisHol 3))))
    (holAdd (holAdd (holSc (v 4) (basisHol 4)) (holSc (v 5) (basisHol 5)))
            (holAdd (holSc (v 6) (basisHol 6)) (holSc (v 7) (basisHol 7))))

/-- Prym involution negates every holonomy period: τ^* ω = -ω. -/
theorem tauOp_hol_neg (v : H1) : holVec (tauOp v) = holNeg (holVec v) := by
  simp only [holVec, tauOp, basisHol, holAdd, holSc, holNeg, q2add, q2sc, q2neg, q2zero,
    Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-! ## General Dehn multi-twist operator -/

/-- Single Dehn twist along a core curve c with multiplicity m:
    T_{m,c}(v) = v - m ⟨v, c⟩ c = v + m ⟨c, v⟩ c. -/
def dehnTwist (m : Rat) (c v : H1) : H1 := fun i => v i - m * ip v c * c i

/-- Simultaneous Dehn multi-twist along a family of pairwise-disjoint cylinders. -/
def dehnMultiTwist : List (Rat × H1) → H1 → H1
  | [], v => v
  | (m, c) :: rest, v => fun i => dehnMultiTwist rest v i - m * ip v c * c i

/-- A single Dehn twist always preserves the intersection form ⟨·, ·⟩. -/
theorem dehnTwist_symp (m : Rat) (c u v : H1) :
    ip (dehnTwist m c u) (dehnTwist m c v) = ip u v := by
  unfold dehnTwist
  rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_sc_left, ip_sc_right, ip_sc_left, ip_sc_right,
      ip_self_zero]
  have h1 : ip c v = -ip v c := ip_skew c v
  grind

/-- Pairwise disjointness of cylinder core curves: ⟨c_a, c_b⟩ = 0 for all a, b. -/
def PairwiseDisjoint : List (Rat × H1) → Prop
  | [] => True
  | (_, c) :: rest => (∀ p ∈ rest, ip c p.2 = 0) ∧ PairwiseDisjoint rest

theorem ip_dehnMultiTwist_disjoint :
    ∀ (cyls : List (Rat × H1)) (c : H1), (∀ p ∈ cyls, ip c p.2 = 0) →
    ∀ v : H1, ip (dehnMultiTwist cyls v) c = ip v c
  | [], _, _, _ => rfl
  | (m, c1) :: rest, c, hdisj, v => by
    have h1 : ip c c1 = 0 := hdisj (m, c1) (List.Mem.head rest)
    have hrest : ∀ p ∈ rest, ip c p.2 = 0 := fun p hp => hdisj p (List.Mem.tail _ hp)
    have ih := ip_dehnMultiTwist_disjoint rest c hrest v
    show ip (fun i => dehnMultiTwist rest v i - m * ip v c1 * c1 i) c = ip v c
    rw [ip_sub_left, ip_sc_left, ih]
    have hc1c : ip c1 c = 0 := by rw [ip_skew]; grind
    rw [hc1c]; grind

/-- Sequential composition of pairwise-disjoint Dehn twists equals the simultaneous multi-twist. -/
theorem dehnMultiTwist_cons_eq_comp (m : Rat) (c : H1) (rest : List (Rat × H1))
    (hdisj : ∀ p ∈ rest, ip c p.2 = 0) (v : H1) :
    ∀ i, dehnMultiTwist ((m, c) :: rest) v i = dehnTwist m c (dehnMultiTwist rest v) i := by
  intro i
  simp only [dehnMultiTwist, dehnTwist]
  rw [ip_dehnMultiTwist_disjoint rest c hdisj v]

theorem ip_eqH1 {u1 u2 v1 v2 : H1} (hu : EqH1 u1 u2) (hv : EqH1 v1 v2) : ip u1 v1 = ip u2 v2 := by
  simp only [ip]
  rw [hu 0 (by omega), hu 1 (by omega), hu 2 (by omega), hu 3 (by omega),
      hu 4 (by omega), hu 5 (by omega), hu 6 (by omega), hu 7 (by omega),
      hv 0 (by omega), hv 1 (by omega), hv 2 (by omega), hv 3 (by omega),
      hv 4 (by omega), hv 5 (by omega), hv 6 (by omega), hv 7 (by omega)]

/-- General symplectic theorem: any pairwise-disjoint Dehn multi-twist preserves ⟨·, ·⟩. -/
theorem dehnMultiTwist_symp :
    ∀ (cyls : List (Rat × H1)), PairwiseDisjoint cyls →
    ∀ u v : H1, ip (dehnMultiTwist cyls u) (dehnMultiTwist cyls v) = ip u v
  | [], _, _, _ => rfl
  | (m, c) :: rest, ⟨hdisj, hrest⟩, u, v => by
    have hu : EqH1 (dehnMultiTwist ((m, c) :: rest) u) (dehnTwist m c (dehnMultiTwist rest u)) :=
      fun i _ => dehnMultiTwist_cons_eq_comp m c rest hdisj u i
    have hv : EqH1 (dehnMultiTwist ((m, c) :: rest) v) (dehnTwist m c (dehnMultiTwist rest v)) :=
      fun i _ => dehnMultiTwist_cons_eq_comp m c rest hdisj v i
    rw [ip_eqH1 hu hv, dehnTwist_symp, dehnMultiTwist_symp rest hrest]

/-- A τ-paired cylinder twist (m, c) + (m, -τ c) commutes with τ_*. -/
theorem dehnPair_comm_tau (m : Rat) (c v : H1) :
    EqH1 (tauOp (fun j => v j - m * ip v c * c j - m * ip v (fun k => -tauOp c k) * (-tauOp c j)))
         (fun i => (tauOp v i - m * ip (tauOp v) c * c i) -
                   m * ip (tauOp v) (fun k => -tauOp c k) * (-tauOp c i)) := by
  have h1 : ip v (fun k => -tauOp c k) = -ip (tauOp v) c := by
    have ht := ip_tau v (fun k => -tauOp c k)
    have htau2 : EqH1 (tauOp (fun k => -tauOp c k)) (fun k => -c k) := by
      intro k hk
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp only [tauOp]; grind
      | _ + 8 => omega
    rw [← ht, ip_eqH1 (fun _ _ => rfl) htau2]
    have hneg : ip (tauOp v) (fun k => -c k) = -ip (tauOp v) c := by
      have := ip_sc_right (-1) (tauOp v) c
      have heq : EqH1 (fun k => -c k) (fun k => (-1 : Rat) * c k) := fun _ _ => by grind
      rw [ip_eqH1 (fun _ _ => rfl) heq, this]; grind
    exact hneg
  have h2 : ip (tauOp v) (fun k => -tauOp c k) = -ip v c := by
    have hneg : ip (tauOp v) (fun k => -tauOp c k) = -ip (tauOp v) (tauOp c) := by
      have := ip_sc_right (-1) (tauOp v) (tauOp c)
      have heq : EqH1 (fun k => -tauOp c k) (fun k => (-1 : Rat) * tauOp c k) := fun _ _ => by grind
      rw [ip_eqH1 (fun _ _ => rfl) heq, this]; grind
    rw [hneg, ip_tau]
  intro i hi
  rw [h1, h2]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp only [tauOp]; grind
  | _ + 8 => omega

/-! ## Exact Darboux basis of H_1^+ -/

/-- The 4 basis vectors of H_1^+(X_8(2,1,0,0), Q):
    0: γL = γL1 - γL2 = h1 - h4
    1: γS = γS1 - γS2 = h1 + h2 - h3 - h4
    2: δL = vR1 - vR2
    3: δS = vS1 - vS2 -/
def Bplus (k : Nat) : H1 :=
  match k with
  | 0 => fun i => match i with | 0 => 1 | 3 => -1 | _ => 0
  | 1 => fun i => match i with | 0 => 1 | 1 => 1 | 2 => -1 | 3 => -1 | _ => 0
  | 2 => fun i => match i with | 5 => 1 | 6 => -1 | _ => 0
  | 3 => fun i => match i with | 4 => 1 | 7 => -1 | _ => 0
  | _ => fun _ => 0

/-- Every basis vector of Bplus lies in the +1-eigenspace H_1^+ of τ_*. -/
theorem Bplus_in_H1plus (k : Nat) (hk : k < 4) : EqH1 (tauOp (Bplus k)) (Bplus k) := by
  intro i hi
  match k with
  | 0 | 1 | 2 | 3 =>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp only [tauOp, Bplus] <;> grind
    | _ + 8 => omega
  | _ + 4 => omega

/-- Restricted intersection matrix on Bplus equals exactly 2 · X20.J. -/
theorem OmegaPlus_eq_two_J : ∀ i, i < 4 → ∀ j, j < 4 → ip (Bplus i) (Bplus j) = 2 * X20.J i j := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [ip, Bplus, X20.J]; grind
  | _ + 4, _ | _, _ + 4 => omega

/-! ## Exact horizontal and vertical cylinder decompositions of X_8(2, 1, 0, 0) -/

def c_S1 : H1 := fun i => match i with | 0 => 1 | 1 => 1 | _ => 0
def c_R1 : H1 := fun i => match i with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0
def c_R2 : H1 := fun i => match i with | 1 => 1 | 2 => 1 | 3 => 1 | _ => 0
def c_S2 : H1 := fun i => match i with | 2 => 1 | 3 => 1 | _ => 0

def c_V0 : H1 := fun i => match i with | 4 => 1 | 5 => 1 | _ => 0
def c_V1 : H1 := fun i => match i with | 4 => 1 | 5 => 1 | 6 => 1 | _ => 0
def c_V2 : H1 := fun i => match i with | 5 => 1 | 6 => 1 | 7 => 1 | _ => 0
def c_V3 : H1 := fun i => match i with | 6 => 1 | 7 => 1 | _ => 0

/-- Exact horizontal cylinder list: (multiplicity, core curve).
    Moduli are μ_S = 1, μ_L = 2; global shear k_H = 2 gives twist multiplicities 2, 1, 1, 2. -/
def H_cyls : List (Rat × H1) := [(2, c_S1), (1, c_R1), (1, c_R2), (2, c_S2)]

/-- Exact vertical cylinder list: (multiplicity, core curve).
    Moduli are μ(V0)=μ(V3)=3/2+√2, μ(V1)=μ(V2)=3+2√2=2·μ(V0); global shear k_V = 3+2√2
    gives twist multiplicities 2, 1, 1, 2. -/
def V_cyls : List (Rat × H1) := [(2, c_V0), (1, c_V1), (1, c_V2), (2, c_V3)]

theorem H_cyls_disjoint : PairwiseDisjoint H_cyls := by
  simp only [H_cyls, PairwiseDisjoint, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, ip, c_S1, c_R1, c_R2, c_S2]
  grind

theorem V_cyls_disjoint : PairwiseDisjoint V_cyls := by
  simp only [V_cyls, PairwiseDisjoint, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, ip, c_V0, c_V1, c_V2, c_V3]
  grind

/-- Exact Dehn multi-twist operators on H_1(X, Q). -/
def TH_op (v : H1) : H1 := dehnMultiTwist H_cyls v
def TV_op (v : H1) : H1 := dehnMultiTwist V_cyls v

theorem TH_op_symp (u v : H1) : ip (TH_op u) (TH_op v) = ip u v :=
  dehnMultiTwist_symp H_cyls H_cyls_disjoint u v

theorem TV_op_symp (u v : H1) : ip (TV_op u) (TV_op v) = ip u v :=
  dehnMultiTwist_symp V_cyls V_cyls_disjoint u v

/-- Exact Veech derivatives in SL(2, Z[√2]):
    DH = [[1, 2], [0, 1]] and DV = [[1, 0], [-(3+2√2), 1]]. -/
def DH : Q2 × Q2 × Q2 × Q2 := ((1, 0), (2, 0), (0, 0), (1, 0))
def DV : Q2 × Q2 × Q2 × Q2 := ((1, 0), (0, 0), (-3, -2), (1, 0))

/-- Exact Q(√2) holonomy equivariance for TH_op: hol(TH_op v) = DH · hol(v) for ALL v ∈ H_1. -/
theorem TH_op_hol_equiv (v : H1) : holVec (TH_op v) = dmul DH (holVec v) := by
  simp only [TH_op, dehnMultiTwist, H_cyls, c_S1, c_R1, c_R2, c_S2, ip,
    holVec, basisHol, dmul, DH, holAdd, holSc, q2add, q2mul, q2sc, q2zero, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- Exact Q(√2) holonomy equivariance for TV_op: hol(TV_op v) = DV · hol(v) for ALL v ∈ H_1. -/
theorem TV_op_hol_equiv (v : H1) : holVec (TV_op v) = dmul DV (holVec v) := by
  simp only [TV_op, dehnMultiTwist, V_cyls, c_V0, c_V1, c_V2, c_V3, ip,
    holVec, basisHol, dmul, DV, holAdd, holSc, q2add, q2mul, q2sc, q2zero, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-! ## Exact 4×4 matrices on the H_1^+ Darboux basis -/

/-- Geometric horizontal multi-twist on H_1^+ in Darboux basis (γL, γS, δL, δS). -/
def TH_geom : M4 := fun i j =>
  match i, j with
  | 0, 0 => 1 | 0, 2 => 1
  | 1, 1 => 1 | 1, 3 => 2
  | 2, 2 => 1
  | 3, 3 => 1
  | _, _ => 0

/-- Geometric vertical multi-twist on H_1^+ in Darboux basis (γL, γS, δL, δS).
    Non-block-diagonal: the off-diagonal -2 entries couple the long and short blocks. -/
def TV_geom : M4 := fun i j =>
  match i, j with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 0 => -2 | 2, 1 => -2 | 2, 2 => 1
  | 3, 0 => -2 | 3, 1 => -3 | 3, 3 => 1
  | _, _ => 0

def TV_geom_inv : M4 := fun i j =>
  match i, j with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 1
  | 3, 0 => 2 | 3, 1 => 3 | 3, 3 => 1
  | _, _ => 0

/-- Linear combination of the 4 H_1^+ basis vectors. -/
def comb4 (c : Nat → Rat) : H1 := fun i =>
  c 0 * Bplus 0 i + c 1 * Bplus 1 i + c 2 * Bplus 2 i + c 3 * Bplus 3 i

/-- Proof that TH_op restricted to H_1^+ has matrix TH_geom in the Darboux basis. -/
theorem TH_geom_from_polygon (k : Nat) (hk : k < 4) :
    EqH1 (TH_op (Bplus k)) (comb4 (fun r => TH_geom r k)) := by
  intro i hi
  match k with
  | 0 | 1 | 2 | 3 =>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [TH_op, dehnMultiTwist, H_cyls, c_S1, c_R1, c_R2, c_S2, ip, Bplus, comb4, TH_geom]
      grind
    | _ + 8 => omega
  | _ + 4 => omega

/-- Proof that TV_op restricted to H_1^+ has matrix TV_geom in the Darboux basis. -/
theorem TV_geom_from_polygon (k : Nat) (hk : k < 4) :
    EqH1 (TV_op (Bplus k)) (comb4 (fun r => TV_geom r k)) := by
  intro i hi
  match k with
  | 0 | 1 | 2 | 3 =>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [TV_op, dehnMultiTwist, V_cyls, c_V0, c_V1, c_V2, c_V3, ip, Bplus, comb4, TV_geom]
      grind
    | _ + 8 => omega
  | _ + 4 => omega

/-- Direct Sp(4, Q) verification for TH_geom, TV_geom, and TV_geom_inv with respect to X20.J. -/
theorem TH_geom_symp : X20.Symplectic TH_geom := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [X20.mm4, X20.transp, TH_geom, X20.J]; grind
  | _ + 4, _ | _, _ + 4 => omega

theorem TV_geom_symp : X20.Symplectic TV_geom := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [X20.mm4, X20.transp, TV_geom, X20.J]; grind
  | _ + 4, _ | _, _ + 4 => omega

theorem TV_geom_inv_symp : X20.Symplectic TV_geom_inv := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [X20.mm4, X20.transp, TV_geom_inv, X20.J]; grind
  | _ + 4, _ | _, _ + 4 => omega

theorem TV_geom_mul_inv : X20.Eq4 (X20.mm4 TV_geom TV_geom_inv) X20.id4 := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [X20.mm4, TV_geom, TV_geom_inv, X20.id4]; grind
  | _ + 4, _ | _, _ + 4 => omega

end X20Polygon
