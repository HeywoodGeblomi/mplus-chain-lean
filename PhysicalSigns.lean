import MplusChain

/-!
PhysicalSigns.lean. Local, not merged. No Mathlib, no `axiom`, no `sorry`.

Contents, in three labelled parts:

PART 1, "As stored". The word `w = [(1,3),(2,4),(2,4),(3,2),(0,2)]` applied with every
letter turned the SAME direction rebuilds the stored `M_plus` and `A` (data/kz_along_A.json).
The exact 2:1 lives here. Nothing in this part is an assumption: it is a computation on the
stored data and on Lucas's toy model (prym-direction-check, square_tiled/toy_model.py).

PART 2, "Assumption: physical signs". This is a MODELING ASSUMPTION, NOT recovered from repo
data: that vertical letters (core index 2 or 3) twist the opposite way, k -> -k, so that the
homology action has the same handedness as the derivative `A_h`, `A_v`. It is a definition
choice (`physicalConv`), not an `axiom`. Everything proved about `physicalConv` is "if you
adopt that convention, then ...". No stored file contains the resulting matrix `M_phys`.

PART 3, ratio bounds. Rational bounds certified by squaring, then integer power inequalities.
Real numbers and `log` are NOT formalized. The two certificate theorems are integer facts
that are equivalent to `1.399 < log(lam18)/log(lam8) < 1.400` only through the informal step
"log is monotone and the cleared-denominator bounds bracket lam18 and lam8"; Lean here checks
the integer arithmetic only.
-/
namespace PhysicalSigns

abbrev Mat := List (List Int)

def ent (M : Mat) (r c : Nat) : Int := (M.getD r []).getD c 0

def idN (n : Nat) : Mat :=
  (List.range n).map fun r => (List.range n).map fun c => if r = c then 1 else 0

/-- n×n integer matrix product, entries read with default 0. -/
def mmul (n : Nat) (X Y : Mat) : Mat :=
  (List.range n).map fun r => (List.range n).map fun c =>
    ((List.range n).map fun k => ent X r k * ent Y k c).foldl (· + ·) 0

def tr2 (M : Mat) : Int := ent M 0 0 + ent M 1 1
def det2 (M : Mat) : Int := ent M 0 0 * ent M 1 1 - ent M 0 1 * ent M 1 0

/-- The 2×2 block of a 4×4 matrix on basis vectors `r`, `s`. -/
def block (M : Mat) (r s : Nat) : Mat :=
  [[ent M r r, ent M r s], [ent M s r, ent M s s]]

/-- Symplectic pairing `Om(c0,c2) = Om(c1,c3) = a`, antisymmetric, zero otherwise. -/
def Om (a : Int) (i j : Nat) : Int :=
  if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then a
  else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then -a
  else 0

/-- Matrix of the letter `(i,k)`: `x ↦ x + k * Om(c_i, x) * c_i`, as in toy_model.py. -/
def transv (a : Int) (i : Nat) (k : Int) : Mat :=
  (List.range 4).map fun r => (List.range 4).map fun c =>
    (if r = c then 1 else 0) + (if r = i then k * Om a i c else 0)

/-- A sign convention: the sign multiplied into `k` for a letter with core index `i`. -/
structure Conv where
  sign : Nat → Int

/-- Every letter twists the same direction (this is what toy_model.py does). -/
def storedConv : Conv := ⟨fun _ => 1⟩

/-- MODELING ASSUMPTION, not recovered from repo data: the "physical signs" convention
"flip k to -k for vertical letters (core index 2 or 3)". It is chosen so that the homology
action has the same handedness as the derivatives `A_h(k)`, `A_v(k)`. It is a definition
choice, not an `axiom`; nothing stored in omega-ed6-h1plus-measure contains `M_phys`. -/
def physicalConv : Conv := ⟨fun i => if i = 2 ∨ i = 3 then -1 else 1⟩

/-- Word applied left to right (first letter acts first), so each letter multiplies on the left. -/
def wordAct (cv : Conv) (a : Int) (w : List (Nat × Int)) : Mat :=
  w.foldl (fun M ik => mmul 4 (transv a ik.1 (cv.sign ik.1 * ik.2)) M) (idN 4)

def Ah (k : Int) : Mat := [[1, 0], [k, 1]]
def Av (k : Int) : Mat := [[1, k], [0, 1]]

/-- Derivative of the word: `A_h(k)` for `i ∈ {0,1}`, `A_v(k)` for `i ∈ {2,3}`. It does not
depend on the sign convention. -/
def deriv (w : List (Nat × Int)) : Mat :=
  w.foldl (fun D ik => mmul 2 (if ik.1 = 0 ∨ ik.1 = 1 then Ah ik.2 else Av ik.2) D) (idN 2)

def w : List (Nat × Int) := [(1, 3), (2, 4), (2, 4), (3, 2), (0, 2)]

/-- Numbers `x + y√d` as integer pairs `(x, y)`; `d` is a parameter. -/
abbrev Zd := Int × Int
def mulD (d : Int) (p q : Zd) : Zd := (p.1 * q.1 + d * p.2 * q.2, p.1 * q.2 + p.2 * q.1)
def addD (p q : Zd) : Zd := (p.1 + q.1, p.2 + q.2)
def scD (k : Int) (p : Zd) : Zd := (k * p.1, k * p.2)
/-- Apply a 2×2 integer matrix to a vector with entries in `Z[√d]` (the matrix is integer, so `d` is not needed here). -/
def mvD (M : Mat) (v : Zd × Zd) : Zd × Zd :=
  (addD (scD (ent M 0 0) v.1) (scD (ent M 0 1) v.2),
   addD (scD (ent M 1 0) v.1) (scD (ent M 1 1) v.2))
def smulD (d : Int) (l : Zd) (v : Zd × Zd) : Zd × Zd := (mulD d l v.1, mulD d l v.2)

/-! ## PART 1. As stored (exact 2:1; computation on stored data) -/

def Mstored : Mat := [[-15, 0, -2, 0], [0, 1, 0, -3], [8, 0, 1, 0], [0, 2, 0, -5]]
def Astored : Mat := [[31, 10], [65, 21]]

/-- AS STORED: same-direction letters on `w` (Om(c0,c2)=Om(c1,c3)=-1) give the stored `M_plus`. -/
theorem stored_word_gives_Mplus : wordAct storedConv (-1) w = Mstored := by decide

/-- The derivative of `w` is the stored `A = [[31,10],[65,21]]`. -/
theorem stored_deriv_gives_A : deriv w = Astored := by decide

/-- AS STORED: block on (c0,c2) is `P` from `MplusChain.lean`. -/
theorem stored_block02_is_P :
    (ent (block Mstored 0 2) 0 0, ent (block Mstored 0 2) 0 1,
     ent (block Mstored 0 2) 1 0, ent (block Mstored 0 2) 1 1) = LucasMplus.P := by decide

/-- AS STORED: block on (c1,c3) is `Q` from `MplusChain.lean`. -/
theorem stored_block13_is_Q :
    (ent (block Mstored 1 3) 0 0, ent (block Mstored 1 3) 0 1,
     ent (block Mstored 1 3) 1 0, ent (block Mstored 1 3) 1 1) = LucasMplus.Q := by decide

/-- AS STORED: the stored `A` is `A` from `MplusChain.lean`. -/
theorem stored_A_is_A :
    (ent Astored 0 0, ent Astored 0 1, ent Astored 1 0, ent Astored 1 1) = LucasMplus.A := by
  decide

/-- AS STORED: `M_plus` has zero entries between the (c0,c2) and (c1,c3) blocks. -/
theorem stored_cross_entries_zero :
    ent Mstored 0 1 = 0 ∧ ent Mstored 0 3 = 0 ∧ ent Mstored 1 0 = 0 ∧ ent Mstored 1 2 = 0 ∧
    ent Mstored 2 1 = 0 ∧ ent Mstored 2 3 = 0 ∧ ent Mstored 3 0 = 0 ∧ ent Mstored 3 2 = 0 := by
  decide

/-- AS STORED: traces -14 and -4 (these give the exact 2:1) and determinant 1 for both blocks. -/
theorem stored_block_traces_dets :
    tr2 (block Mstored 0 2) = -14 ∧ tr2 (block Mstored 1 3) = -4 ∧
    det2 (block Mstored 0 2) = 1 ∧ det2 (block Mstored 1 3) = 1 := by decide

/-- AS STORED: the exact-2:1 eigenvector equations already in `MplusChain.lean`, re-exported. -/
theorem stored_P_eig : LucasMplus.mv LucasMplus.P ((1, 0), (-4, 2)) =
    LucasMplus.smul (LucasMplus.sc (-1) LucasMplus.u2) ((1, 0), (-4, 2)) := LucasMplus.P_eig
theorem stored_Q_eig : LucasMplus.mv LucasMplus.Q ((3, 0), (3, 1)) =
    LucasMplus.smul (LucasMplus.sc (-1) LucasMplus.u) ((3, 0), (3, 1)) := LucasMplus.Q_eig
theorem stored_A_eig : LucasMplus.mv LucasMplus.A ((10, 0), (-5, 15)) =
    LucasMplus.smul LucasMplus.u3 ((10, 0), (-5, 15)) := LucasMplus.A_eig

/-! ## PART 2. Assumption: physical signs (vertical twists flipped, k -> -k) -/

def Mphys : Mat := [[17, 0, -2, 0], [0, 1, 0, -3], [-8, 0, 1, 0], [0, -2, 0, 7]]

/-- ASSUMPTION-BASED: under `physicalConv` (a modeling assumption, see its docstring) the word
`w` gives `M_phys`. This matrix is derived from the assumption, not read from stored data. -/
theorem phys_word_gives_Mphys : wordAct physicalConv (-1) w = Mphys := by decide

/-- ASSUMPTION-BASED: the derivative is the same stored `A` under either convention. -/
theorem phys_deriv_same_A : deriv w = Astored := by decide

theorem phys_block02 : block Mphys 0 2 = [[17, -2], [-8, 1]] := by decide
theorem phys_block13 : block Mphys 1 3 = [[1, -3], [-2, 7]] := by decide

/-- ASSUMPTION-BASED: `M_phys` splits into the (c0,c2) and (c1,c3) blocks. -/
theorem phys_cross_entries_zero :
    ent Mphys 0 1 = 0 ∧ ent Mphys 0 3 = 0 ∧ ent Mphys 1 0 = 0 ∧ ent Mphys 1 2 = 0 ∧
    ent Mphys 2 1 = 0 ∧ ent Mphys 2 3 = 0 ∧ ent Mphys 3 0 = 0 ∧ ent Mphys 3 2 = 0 := by
  decide

/-- ASSUMPTION-BASED: traces 18 and 8, determinant 1, for the two `M_phys` blocks. -/
theorem phys_block_traces_dets :
    tr2 (block Mphys 0 2) = 18 ∧ tr2 (block Mphys 1 3) = 8 ∧
    det2 (block Mphys 0 2) = 1 ∧ det2 (block Mphys 1 3) = 1 := by decide

/-- The derivative blocks of toy_model.py: `A_h(2) A_v(8) = [[1,8],[2,17]]`. -/
theorem deriv_block_c0 : mmul 2 (Ah 2) (Av 8) = [[1, 8], [2, 17]] := by decide
/-- The derivative blocks of toy_model.py: `A_v(2) A_h(3) = [[7,2],[3,1]]`. -/
theorem deriv_block_c1 : mmul 2 (Av 2) (Ah 3) = [[7, 2], [3, 1]] := by decide

theorem deriv_block_traces_dets :
    tr2 (mmul 2 (Ah 2) (Av 8)) = 18 ∧ tr2 (mmul 2 (Av 2) (Ah 3)) = 8 ∧
    det2 (mmul 2 (Ah 2) (Av 8)) = 1 ∧ det2 (mmul 2 (Av 2) (Ah 3)) = 1 := by decide

/-- ASSUMPTION-BASED: the `M_phys` (c0,c2) block has eigenvalue `9 + 4√5` (d = 5). -/
theorem phys_B0_eig_plus :
    mvD (block Mphys 0 2) ((2, 0), (8, -4)) = smulD 5 (9, 4) ((2, 0), (8, -4)) := by decide
/-- ASSUMPTION-BASED: the `M_phys` (c0,c2) block has eigenvalue `9 - 4√5`. -/
theorem phys_B0_eig_minus :
    mvD (block Mphys 0 2) ((2, 0), (8, 4)) = smulD 5 (9, -4) ((2, 0), (8, 4)) := by decide
/-- ASSUMPTION-BASED: the `M_phys` (c1,c3) block has eigenvalue `4 + √15` (d = 15). -/
theorem phys_B1_eig_plus :
    mvD (block Mphys 1 3) ((3, 0), (-3, -1)) = smulD 15 (4, 1) ((3, 0), (-3, -1)) := by decide
/-- ASSUMPTION-BASED: the `M_phys` (c1,c3) block has eigenvalue `4 - √15`. -/
theorem phys_B1_eig_minus :
    mvD (block Mphys 1 3) ((3, 0), (-3, 1)) = smulD 15 (4, -1) ((3, 0), (-3, 1)) := by decide

theorem deriv_C0_eig_plus :
    mvD (mmul 2 (Ah 2) (Av 8)) ((8, 0), (8, 4)) = smulD 5 (9, 4) ((8, 0), (8, 4)) := by decide
theorem deriv_C0_eig_minus :
    mvD (mmul 2 (Ah 2) (Av 8)) ((8, 0), (8, -4)) = smulD 5 (9, -4) ((8, 0), (8, -4)) := by
  decide
theorem deriv_C1_eig_plus :
    mvD (mmul 2 (Av 2) (Ah 3)) ((2, 0), (-3, 1)) = smulD 15 (4, 1) ((2, 0), (-3, 1)) := by
  decide
theorem deriv_C1_eig_minus :
    mvD (mmul 2 (Av 2) (Ah 3)) ((2, 0), (-3, -1)) = smulD 15 (4, -1) ((2, 0), (-3, -1)) := by
  decide

/-- The eigenvalue products are 1: `(9+4√5)(9-4√5) = 1` and `(4+√15)(4-√15) = 1`. -/
theorem eigenvalue_products_one :
    mulD 5 (9, 4) (9, -4) = (1, 0) ∧ mulD 15 (4, 1) (4, -1) = (1, 0) := by decide

/-! ## PART 3. Ratio bounds without reals (integers only) -/

/-- `ratBelowSurd a n p q = true` certifies `p/q < a + √n` by squaring:
`a*q < p` and `(p - a*q)^2 < n*q^2`. (Nat subtraction is safe because `a*q < p`.) -/
def ratBelowSurd (a n p q : Nat) : Bool := decide (a * q < p) && decide ((p - a * q) ^ 2 < n * q ^ 2)

/-- `ratAboveSurd a n p q = true` certifies `a + √n < p/q` by squaring:
`a*q < p` and `n*q^2 < (p - a*q)^2`. -/
def ratAboveSurd (a n p q : Nat) : Bool := decide (a * q < p) && decide (n * q ^ 2 < (p - a * q) ^ 2)

/-- Common denominator of the rational bounds. -/
def bq : Nat := 10000

-- lam18 = 9 + √80 = 9 + 4√5 ≈ 17.94427191 ; lam8 = 4 + √15 ≈ 7.87298335.
/-- `L18 = 17.9442 < 9 + √80`. -/
theorem L18_below : ratBelowSurd 9 80 179442 bq = true := by decide
/-- `9 + √80 < 17.9443 = U18`. -/
theorem U18_above : ratAboveSurd 9 80 179443 bq = true := by decide
/-- `L8 = 7.8729 < 4 + √15`. -/
theorem L8_below : ratBelowSurd 4 15 78729 bq = true := by decide
/-- `4 + √15 < 7.8730 = U8`. -/
theorem U8_above : ratAboveSurd 4 15 78730 bq = true := by decide

/-- Cleared-denominator form of `U8^1399 < L18^1000`, i.e. `(78730/10^4)^1399 < (179442/10^4)^1000`.
With `U8_above` and `L18_below` this brackets `lam8^1399 < lam18^1000`, which is equivalent to
`1.399 < log(lam18)/log(lam8)` because `log` is monotone. `log` is not formalized here. -/
theorem pow_lower_cert : 78730 ^ 1399 < 179442 ^ 1000 * bq ^ 399 := by decide +kernel

/-- Cleared-denominator form of `U18^1000 < L8^1400`, i.e. `(179443/10^4)^1000 < (78729/10^4)^1400`.
With `U18_above` and `L8_below` this brackets `lam18^1000 < lam8^1400`, equivalent to
`log(lam18)/log(lam8) < 1.400` because `log` is monotone. `log` is not formalized here. -/
theorem pow_upper_cert : 179443 ^ 1000 * bq ^ 400 < 78729 ^ 1400 := by decide +kernel

/-- All six integer certificates in one statement. Equivalent to `1.399 < ratio < 1.400` only
through the informal monotone-log step; Lean checks the integer facts. -/
theorem ratio_1399_1400_certificate :
    ratBelowSurd 9 80 179442 bq = true ∧ ratAboveSurd 9 80 179443 bq = true ∧
    ratBelowSurd 4 15 78729 bq = true ∧ ratAboveSurd 4 15 78730 bq = true ∧
    78730 ^ 1399 < 179442 ^ 1000 * bq ^ 399 ∧ 179443 ^ 1000 * bq ^ 400 < 78729 ^ 1400 :=
  ⟨L18_below, U18_above, L8_below, U8_above, pow_lower_cert, pow_upper_cert⟩

end PhysicalSigns
