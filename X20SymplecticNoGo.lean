/-!
X20SymplecticNoGo.lean. Tier 2, core Lean 4 only (no Mathlib, no axiom, no sorry).

The exact horizontal/vertical multi-twists of the genuine D = 8 Prym surface X(2,0)
(ΩE_8(6), Lanneau–Nguyen arXiv:2210.13503 Fig 4.6), as stored in
omega-ed6-h1plus-measure data/x20_exact_affine.json, on the H_1^+ difference basis
(γL1-γL2, γS1-γS2, δL1-δL2, δS1-δS2). All matrices are over core Lean `Rat`.
-/

namespace X20

abbrev M4 := Nat → Nat → Rat
abbrev M2 := Nat → Nat → Rat

def mm4 (X Y : M4) : M4 := fun i j =>
  X i 0 * Y 0 j + X i 1 * Y 1 j + X i 2 * Y 2 j + X i 3 * Y 3 j

def mm2 (X Y : M2) : M2 := fun i j => X i 0 * Y 0 j + X i 1 * Y 1 j

def transp (X : M4) : M4 := fun i j => X j i

def id4 : M4 := fun i j => if i = j then 1 else 0

def Eq4 (X Y : M4) : Prop := ∀ i, i < 4 → ∀ j, j < 4 → X i j = Y i j
def Eq2 (X Y : M2) : Prop := ∀ i, i < 2 → ∀ j, j < 2 → X i j = Y i j

theorem Eq4.refl (X : M4) : Eq4 X X := fun _ _ _ _ => rfl
theorem Eq2.refl (X : M2) : Eq2 X X := fun _ _ _ _ => rfl
theorem Eq4symm {X Y : M4} (h : Eq4 X Y) : Eq4 Y X := fun i hi j hj => (h i hi j hj).symm
theorem Eq2symm {X Y : M2} (h : Eq2 X Y) : Eq2 Y X := fun i hi j hj => (h i hi j hj).symm
theorem Eq4.trans {X Y Z : M4} (h : Eq4 X Y) (h' : Eq4 Y Z) : Eq4 X Z :=
  fun i hi j hj => (h i hi j hj).trans (h' i hi j hj)
theorem Eq2.trans {X Y Z : M2} (h : Eq2 X Y) (h' : Eq2 Y Z) : Eq2 X Z :=
  fun i hi j hj => (h i hi j hj).trans (h' i hi j hj)

/-! ## Stored generators -/

def TH : M4 := fun i j =>
  match i, j with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 2 | 2, 2 => 1 | 3, 1 => 1 | 3, 3 => 1
  | _, _ => 0

def TV : M4 := fun i j =>
  match i, j with
  | 0, 0 => 1 | 0, 2 => 1/2 | 1, 1 => 1 | 1, 3 => 1 | 2, 2 => 1 | 3, 3 => 1
  | _, _ => 0

def THi : M4 := fun i j =>
  match i, j with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => -2 | 2, 2 => 1 | 3, 1 => -1 | 3, 3 => 1
  | _, _ => 0

def TVi : M4 := fun i j =>
  match i, j with
  | 0, 0 => 1 | 0, 2 => -1/2 | 1, 1 => 1 | 1, 3 => -1 | 2, 2 => 1 | 3, 3 => 1
  | _, _ => 0

/-- Symplectic form: each block (0,2) and (1,3) carries [[0,1],[-1,0]]. -/
def J : M4 := fun i j =>
  match i, j with
  | 0, 2 => 1 | 1, 3 => 1 | 2, 0 => -1 | 3, 1 => -1
  | _, _ => 0

def Symplectic (M : M4) : Prop := Eq4 (mm4 (mm4 (transp M) J) M) J

/-! Finite entry checks: split the bounded quantifiers and close each rational identity. -/
macro "fin4" : tactic =>
  `(tactic| (intro i hi j hj
             match i, j with
             | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
             | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
               simp only [mm4, mm2, transp, TH, TV, THi, TVi, J, id4] <;> grind
             | _ + 4, _ | _, _ + 4 => omega))

theorem TH_symp : Symplectic TH := by fin4
theorem TV_symp : Symplectic TV := by fin4
theorem THi_symp : Symplectic THi := by fin4
theorem TVi_symp : Symplectic TVi := by fin4

theorem TH_THi : Eq4 (mm4 TH THi) id4 := by fin4
theorem THi_TH : Eq4 (mm4 THi TH) id4 := by fin4
theorem TV_TVi : Eq4 (mm4 TV TVi) id4 := by fin4
theorem TVi_TV : Eq4 (mm4 TVi TV) id4 := by fin4


/-! ## Congruence and associativity (on indices < 4) -/

theorem mm4_congr {X X' Y Y' : M4} (hX : Eq4 X X') (hY : Eq4 Y Y') : Eq4 (mm4 X Y) (mm4 X' Y') := by
  intro i hi j hj
  simp only [mm4]
  rw [hX i hi 0 (by omega), hX i hi 1 (by omega), hX i hi 2 (by omega), hX i hi 3 (by omega),
      hY 0 (by omega) j hj, hY 1 (by omega) j hj, hY 2 (by omega) j hj, hY 3 (by omega) j hj]

theorem transp_congr {X X' : M4} (hX : Eq4 X X') : Eq4 (transp X) (transp X') :=
  fun i hi j hj => hX j hj i hi

theorem mm4_assoc (X Y Z : M4) : Eq4 (mm4 (mm4 X Y) Z) (mm4 X (mm4 Y Z)) := by
  intro i hi j hj; simp only [mm4]; grind

theorem mm4_id_left (X : M4) : Eq4 (mm4 id4 X) X := by
  intro i hi j hj
  match i with
  | 0 | 1 | 2 | 3 => simp [mm4, id4] <;> grind
  | _ + 4 => omega

theorem mm4_id_right (X : M4) : Eq4 (mm4 X id4) X := by
  intro i hi j hj
  match j with
  | 0 | 1 | 2 | 3 => simp [mm4, id4] <;> grind
  | _ + 4 => omega

theorem transp_mm4 (X Y : M4) : Eq4 (transp (mm4 X Y)) (mm4 (transp Y) (transp X)) := by
  intro i hi j hj; simp only [transp, mm4]; grind

/-! ## Words -/

inductive Gen where
  | TH | TV | THi | TVi
deriving DecidableEq, Repr

def genMat : Gen → M4
  | .TH => TH
  | .TV => TV
  | .THi => THi
  | .TVi => TVi

/-- A word acts left to right: the first letter acts first, so it multiplies on the right. -/
def evalWord : List Gen → M4
  | [] => id4
  | g :: w => mm4 (evalWord w) (genMat g)

theorem gen_symp : ∀ g : Gen, Symplectic (genMat g)
  | .TH => TH_symp
  | .TV => TV_symp
  | .THi => THi_symp
  | .TVi => TVi_symp

/-- Product of symplectic matrices is symplectic. -/
theorem symp_mul {X Y : M4} (hX : Symplectic X) (hY : Symplectic Y) : Symplectic (mm4 X Y) := by
  unfold Symplectic at *
  have s1 : Eq4 (mm4 (mm4 (transp (mm4 X Y)) J) (mm4 X Y))
      (mm4 (mm4 (mm4 (transp Y) (transp X)) J) (mm4 X Y)) :=
    mm4_congr (mm4_congr (transp_mm4 X Y) (Eq4.refl J)) (Eq4.refl _)
  have s2 : Eq4 (mm4 (mm4 (mm4 (transp Y) (transp X)) J) (mm4 X Y))
      (mm4 (mm4 (transp Y) (mm4 (transp X) J)) (mm4 X Y)) :=
    mm4_congr (mm4_assoc _ _ _) (Eq4.refl _)
  have s3 : Eq4 (mm4 (mm4 (transp Y) (mm4 (transp X) J)) (mm4 X Y))
      (mm4 (transp Y) (mm4 (mm4 (transp X) J) (mm4 X Y))) := mm4_assoc _ _ _
  have s4 : Eq4 (mm4 (transp Y) (mm4 (mm4 (transp X) J) (mm4 X Y)))
      (mm4 (transp Y) (mm4 (transp X) (mm4 J (mm4 X Y)))) :=
    mm4_congr (Eq4.refl _) (mm4_assoc _ _ _)
  have s5 : Eq4 (mm4 (transp Y) (mm4 (transp X) (mm4 J (mm4 X Y))))
      (mm4 (transp Y) (mm4 (transp X) (mm4 (mm4 J X) Y))) :=
    mm4_congr (Eq4.refl _) (mm4_congr (Eq4.refl _) (Eq4symm (mm4_assoc _ _ _)))
  have s6 : Eq4 (mm4 (transp Y) (mm4 (transp X) (mm4 (mm4 J X) Y)))
      (mm4 (transp Y) (mm4 (mm4 (transp X) (mm4 J X)) Y)) :=
    mm4_congr (Eq4.refl _) (Eq4symm (mm4_assoc _ _ _))
  have s7 : Eq4 (mm4 (transp Y) (mm4 (mm4 (transp X) (mm4 J X)) Y))
      (mm4 (transp Y) (mm4 (mm4 (mm4 (transp X) J) X) Y)) :=
    mm4_congr (Eq4.refl _) (mm4_congr (Eq4symm (mm4_assoc _ _ _)) (Eq4.refl _))
  have s8 : Eq4 (mm4 (transp Y) (mm4 (mm4 (mm4 (transp X) J) X) Y))
      (mm4 (transp Y) (mm4 J Y)) :=
    mm4_congr (Eq4.refl _) (mm4_congr hX (Eq4.refl _))
  exact Eq4.trans s1 (Eq4.trans s2 (Eq4.trans s3 (Eq4.trans s4 (Eq4.trans s5
    (Eq4.trans s6 (Eq4.trans s7 (Eq4.trans s8 (Eq4.trans (Eq4symm (mm4_assoc _ _ _)) hY))))))))

/-- Group closure: every word evaluates to a symplectic matrix. -/
theorem evalWord_symp : ∀ w : List Gen, Symplectic (evalWord w)
  | [] => by show Symplectic id4; fin4
  | g :: w => symp_mul (evalWord_symp w) (gen_symp g)

/-! ## Blocks on (0,2) and (1,3) -/

/-- Coordinate of block `b` (0 or 1), position `k` (0 or 1). -/
def ix (b k : Nat) : Nat := b + 2 * k

def blk (b : Nat) (M : M4) : M2 := fun i j => M (ix b i) (ix b j)

def B1 (w : List Gen) : M2 := blk 0 (evalWord w)
def B2 (w : List Gen) : M2 := blk 1 (evalWord w)

/-- Cross entries between the two blocks vanish. -/
def BlockDiag (M : M4) : Prop :=
  ∀ i, i < 2 → ∀ j, j < 2 → M (ix 0 i) (ix 1 j) = 0 ∧ M (ix 1 i) (ix 0 j) = 0

macro "fin2" : tactic =>
  `(tactic| (intro i hi j hj
             match i, j with
             | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
               simp only [mm4, mm2, blk, ix, TH, TV, THi, TVi, id4] <;> grind
             | _ + 2, _ | _, _ + 2 => omega))

theorem bd_cases (M : M4)
    (h : M 0 1 = 0 ∧ M 0 3 = 0 ∧ M 2 1 = 0 ∧ M 2 3 = 0 ∧
         M 1 0 = 0 ∧ M 1 2 = 0 ∧ M 3 0 = 0 ∧ M 3 2 = 0) : BlockDiag M := by
  intro i hi j hj
  obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4⟩ := h
  match i, j with
  | 0, 0 => exact ⟨a1, b1⟩
  | 0, 1 => exact ⟨a2, b2⟩
  | 1, 0 => exact ⟨a3, b3⟩
  | 1, 1 => exact ⟨a4, b4⟩
  | _ + 2, _ | _, _ + 2 => omega

theorem gen_blockDiag : ∀ g : Gen, BlockDiag (genMat g)
  | .TH => bd_cases _ (by decide)
  | .TV => bd_cases _ (by decide)
  | .THi => bd_cases _ (by decide)
  | .TVi => bd_cases _ (by decide)

theorem id_blockDiag : BlockDiag id4 := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [ix, id4]
  | _ + 2, _ | _, _ + 2 => omega

theorem ix_vals (b k : Nat) (hb : b < 2) (hk : k < 2) :
    (b = 0 ∧ k = 0 ∧ ix b k = 0) ∨ (b = 1 ∧ k = 0 ∧ ix b k = 1) ∨
    (b = 0 ∧ k = 1 ∧ ix b k = 2) ∨ (b = 1 ∧ k = 1 ∧ ix b k = 3) := by
  unfold ix
  match b, k with
  | 0, 0 => exact Or.inl ⟨rfl, rfl, rfl⟩
  | 1, 0 => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | 0, 1 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  | 1, 1 => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  | _ + 2, _ | _, _ + 2 => omega

/-- Block-diagonal matrices are closed under multiplication. -/
theorem blockDiag_mul {X Y : M4} (hX : BlockDiag X) (hY : BlockDiag Y) : BlockDiag (mm4 X Y) := by
  apply bd_cases
  have x01 := (hX 0 (by omega) 0 (by omega)).1
  have x03 := (hX 0 (by omega) 1 (by omega)).1
  have x21 := (hX 1 (by omega) 0 (by omega)).1
  have x23 := (hX 1 (by omega) 1 (by omega)).1
  have x10 := (hX 0 (by omega) 0 (by omega)).2
  have x12 := (hX 0 (by omega) 1 (by omega)).2
  have x30 := (hX 1 (by omega) 0 (by omega)).2
  have x32 := (hX 1 (by omega) 1 (by omega)).2
  have y01 := (hY 0 (by omega) 0 (by omega)).1
  have y03 := (hY 0 (by omega) 1 (by omega)).1
  have y21 := (hY 1 (by omega) 0 (by omega)).1
  have y23 := (hY 1 (by omega) 1 (by omega)).1
  have y10 := (hY 0 (by omega) 0 (by omega)).2
  have y12 := (hY 0 (by omega) 1 (by omega)).2
  have y30 := (hY 1 (by omega) 0 (by omega)).2
  have y32 := (hY 1 (by omega) 1 (by omega)).2
  simp only [ix] at *
  simp only [mm4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp_all <;> grind

/-- Blocks of a product of block-diagonal matrices are products of blocks. -/
theorem blk_mul {X Y : M4} (hX : BlockDiag X) (b : Nat) (hb : b < 2) :
    Eq2 (blk b (mm4 X Y)) (mm2 (blk b X) (blk b Y)) := by
  intro i hi j hj
  -- indices of the block: positions 0,2 for b = 0 and 1,3 for b = 1
  by_cases hb0 : b = 0
  · subst hb0
    have c1 : X (ix 0 i) 1 = 0 := by
      have := (hX i hi 0 (by omega)).1; simpa [ix] using this
    have c3 : X (ix 0 i) 3 = 0 := by
      have := (hX i hi 1 (by omega)).1; simpa [ix] using this
    simp only [ix] at c1 c3
    simp only [blk, mm4, mm2, ix]
    rw [c1, c3]
    match j with
    | 0 | 1 => grind
    | _ + 2 => omega
  · have hb1 : b = 1 := by omega
    subst hb1
    have c0 : X (ix 1 i) 0 = 0 := by
      have := (hX i hi 0 (by omega)).2; simpa [ix] using this
    have c2 : X (ix 1 i) 2 = 0 := by
      have := (hX i hi 1 (by omega)).2; simpa [ix] using this
    simp only [ix] at c0 c2
    simp only [blk, mm4, mm2, ix]
    rw [c0, c2]
    match j with
    | 0 | 1 => grind
    | _ + 2 => omega

theorem evalWord_blockDiag : ∀ w : List Gen, BlockDiag (evalWord w)
  | [] => id_blockDiag
  | g :: w => blockDiag_mul (evalWord_blockDiag w) (gen_blockDiag g)

/-! ## Conjugacy by D = diag(2, 1) -/

def mm2c (X Y : M2) : M2 := mm2 X Y

def D2 : M2 := fun i j => match i, j with
  | 0, 0 => 2 | 1, 1 => 1 | _, _ => 0
def D2i : M2 := fun i j => match i, j with
  | 0, 0 => 1/2 | 1, 1 => 1 | _, _ => 0

/-- Conjugation `D B D⁻¹`. -/
def conjD (B : M2) : M2 := mm2 (mm2 D2 B) D2i

theorem mm2_congr {X X' Y Y' : M2} (hX : Eq2 X X') (hY : Eq2 Y Y') : Eq2 (mm2 X Y) (mm2 X' Y') := by
  intro i hi j hj
  simp only [mm2]
  rw [hX i hi 0 (by omega), hX i hi 1 (by omega), hY 0 (by omega) j hj, hY 1 (by omega) j hj]

theorem mm2_assoc (X Y Z : M2) : Eq2 (mm2 (mm2 X Y) Z) (mm2 X (mm2 Y Z)) := by
  intro i hi j hj; simp only [mm2]; grind

theorem D2i_D2 : Eq2 (mm2 D2i D2) (fun i j => if i = j then 1 else 0) := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [mm2, D2, D2i] <;> grind
  | _ + 2, _ | _, _ + 2 => omega

theorem mm2_id_right (X : M2) : Eq2 (mm2 X (fun i j => if i = j then 1 else 0)) X := by
  intro i hi j hj
  match j with
  | 0 | 1 => simp [mm2] <;> grind
  | _ + 2 => omega

theorem mm2_id_left (X : M2) : Eq2 (mm2 (fun i j => if i = j then 1 else 0) X) X := by
  intro i hi j hj
  match i with
  | 0 | 1 => simp [mm2] <;> grind
  | _ + 2 => omega

/-- Conjugation is multiplicative. -/
theorem conjD_mul (X Y : M2) : Eq2 (conjD (mm2 X Y)) (mm2 (conjD X) (conjD Y)) := by
  unfold conjD
  -- right side: ((D X) D⁻¹) ((D Y) D⁻¹) = (D X) ((D⁻¹ D) (Y D⁻¹)) = (D X) (Y D⁻¹)
  have r1 : Eq2 (mm2 (mm2 (mm2 D2 X) D2i) (mm2 (mm2 D2 Y) D2i))
      (mm2 (mm2 D2 X) (mm2 D2i (mm2 (mm2 D2 Y) D2i))) := mm2_assoc _ _ _
  have r2 : Eq2 (mm2 (mm2 D2 X) (mm2 D2i (mm2 (mm2 D2 Y) D2i)))
      (mm2 (mm2 D2 X) (mm2 (mm2 D2i (mm2 D2 Y)) D2i)) :=
    mm2_congr (Eq2.refl _) (Eq2symm (mm2_assoc _ _ _))
  have r3 : Eq2 (mm2 (mm2 D2 X) (mm2 (mm2 D2i (mm2 D2 Y)) D2i))
      (mm2 (mm2 D2 X) (mm2 (mm2 (mm2 D2i D2) Y) D2i)) :=
    mm2_congr (Eq2.refl _) (mm2_congr (Eq2symm (mm2_assoc _ _ _)) (Eq2.refl _))
  have r4 : Eq2 (mm2 (mm2 D2 X) (mm2 (mm2 (mm2 D2i D2) Y) D2i))
      (mm2 (mm2 D2 X) (mm2 (mm2 (fun i j => if i = j then 1 else 0) Y) D2i)) :=
    mm2_congr (Eq2.refl _) (mm2_congr (mm2_congr D2i_D2 (Eq2.refl _)) (Eq2.refl _))
  have r5 : Eq2 (mm2 (mm2 D2 X) (mm2 (mm2 (fun i j => if i = j then 1 else 0) Y) D2i))
      (mm2 (mm2 D2 X) (mm2 Y D2i)) :=
    mm2_congr (Eq2.refl _) (mm2_congr (mm2_id_left _) (Eq2.refl _))
  have r6 : Eq2 (mm2 (mm2 D2 X) (mm2 Y D2i)) (mm2 (mm2 (mm2 D2 X) Y) D2i) :=
    Eq2symm (mm2_assoc _ _ _)
  have r7 : Eq2 (mm2 (mm2 (mm2 D2 X) Y) D2i) (mm2 (mm2 D2 (mm2 X Y)) D2i) :=
    mm2_congr (mm2_assoc _ _ _) (Eq2.refl _)
  exact Eq2symm (Eq2.trans r1 (Eq2.trans r2 (Eq2.trans r3 (Eq2.trans r4 (Eq2.trans r5
    (Eq2.trans r6 r7))))))

theorem conjD_id : Eq2 (conjD (fun i j => if i = j then 1 else 0)) (fun i j => if i = j then 1 else 0) := by
  intro i hi j hj
  match i, j with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [conjD, mm2, D2, D2i] <;> grind
  | _ + 2, _ | _, _ + 2 => omega

/-- Generator blocks: D conjugates block 1 of each generator to its block 2. -/
theorem gen_conj : ∀ g : Gen, Eq2 (conjD (blk 0 (genMat g))) (blk 1 (genMat g)) := by
  intro g
  intro i hi j hj
  cases g <;>
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp only [conjD, mm2, D2, D2i, blk, ix, genMat, TH, TV, THi, TVi] <;> grind
    | _ + 2, _ | _, _ + 2 => omega

/-- Blocks of a word, recursively: B_b (g :: w) = B_b w * B_b g. -/
theorem B_cons (b : Nat) (hb : b < 2) (g : Gen) (w : List Gen) :
    Eq2 (blk b (evalWord (g :: w))) (mm2 (blk b (evalWord w)) (blk b (genMat g))) :=
  blk_mul (evalWord_blockDiag w) b hb

/-- All-words conjugacy: D B1(w) D⁻¹ = B2(w) for every word w. -/
theorem all_words_conj : ∀ w : List Gen, Eq2 (conjD (B1 w)) (B2 w)
  | [] => by
    show Eq2 (conjD (blk 0 id4)) (blk 1 id4)
    have h0 : Eq2 (blk 0 id4) (fun i j => if i = j then 1 else 0) := by
      intro i hi j hj
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [blk, ix, id4]
      | _ + 2, _ | _, _ + 2 => omega
    have h1 : Eq2 (blk 1 id4) (fun i j => if i = j then 1 else 0) := by
      intro i hi j hj
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [blk, ix, id4]
      | _ + 2, _ | _, _ + 2 => omega
    exact Eq2.trans (mm2_congr (mm2_congr (Eq2.refl _) h0) (Eq2.refl _)) (Eq2.trans conjD_id (Eq2symm h1))
  | g :: w => by
    have ih := all_words_conj w
    have e1 : Eq2 (B1 (g :: w)) (mm2 (B1 w) (blk 0 (genMat g))) := B_cons 0 (by omega) g w
    have e2 : Eq2 (B2 (g :: w)) (mm2 (B2 w) (blk 1 (genMat g))) := B_cons 1 (by omega) g w
    unfold B1 B2 at *
    refine Eq2.trans (mm2_congr (mm2_congr (Eq2.refl _) e1) (Eq2.refl _)) ?_
    refine Eq2.trans (conjD_mul _ _) ?_
    refine Eq2.trans (mm2_congr ih (gen_conj g)) ?_
    exact Eq2symm e2

/-! ## Degeneracy corollaries -/

def det2 (X : M2) : Rat := X 0 0 * X 1 1 - X 0 1 * X 1 0
def tr2 (X : M2) : Rat := X 0 0 + X 1 1
def charPoly2 (X : M2) (l : Rat) : Rat := l * l - tr2 X * l + det2 X

/-- Explicit entries of the conjugate: `D B D⁻¹ = [[a, 2b], [c/2, d]]`. -/
theorem conjD_entries (B : M2) :
    conjD B 0 0 = B 0 0 ∧ conjD B 0 1 = 2 * B 0 1 ∧
    conjD B 1 0 = B 1 0 / 2 ∧ conjD B 1 1 = B 1 1 := by
  simp only [conjD, mm2, D2, D2i]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem tr_conjD (B : M2) : tr2 (conjD B) = tr2 B := by
  obtain ⟨h00, _, _, h11⟩ := conjD_entries B
  simp only [tr2, h00, h11]

theorem det_conjD (B : M2) : det2 (conjD B) = det2 B := by
  obtain ⟨h00, h01, h10, h11⟩ := conjD_entries B
  simp only [det2, h00, h01, h10, h11]
  grind

theorem tr_eq2 {X Y : M2} (h : Eq2 X Y) : tr2 X = tr2 Y := by
  simp only [tr2, h 0 (by omega) 0 (by omega), h 1 (by omega) 1 (by omega)]

theorem det_eq2 {X Y : M2} (h : Eq2 X Y) : det2 X = det2 Y := by
  simp only [det2, h 0 (by omega) 0 (by omega), h 0 (by omega) 1 (by omega),
    h 1 (by omega) 0 (by omega), h 1 (by omega) 1 (by omega)]

/-- Every word: the two blocks have equal trace. -/
theorem trace_B1_eq_trace_B2 (w : List Gen) : tr2 (B1 w) = tr2 (B2 w) := by
  rw [← tr_conjD (B1 w)]
  exact tr_eq2 (all_words_conj w)

/-- Every word: the two blocks have equal determinant. -/
theorem det_B1_eq_det_B2 (w : List Gen) : det2 (B1 w) = det2 (B2 w) := by
  rw [← det_conjD (B1 w)]
  exact det_eq2 (all_words_conj w)

/-- Determinant is multiplicative on 2×2 matrices. -/
theorem det2_mul (X Y : M2) : det2 (mm2 X Y) = det2 X * det2 Y := by
  simp only [det2, mm2]; grind

theorem det_eq2_of {X Y : M2} (h : Eq2 X Y) : det2 X = det2 Y := det_eq2 h

theorem gen_det : ∀ g : Gen, det2 (blk 0 (genMat g)) = 1 ∧ det2 (blk 1 (genMat g)) = 1 := by
  intro g; cases g <;> (simp only [det2, blk, ix, genMat, TH, TV, THi, TVi]; grind)

theorem B1_cons (g : Gen) (w : List Gen) : det2 (B1 (g :: w)) = det2 (B1 w) * det2 (blk 0 (genMat g)) := by
  unfold B1; rw [det_eq2 (B_cons 0 (by omega) g w), det2_mul]
theorem B2_cons (g : Gen) (w : List Gen) : det2 (B2 (g :: w)) = det2 (B2 w) * det2 (blk 1 (genMat g)) := by
  unfold B2; rw [det_eq2 (B_cons 1 (by omega) g w), det2_mul]

/-- Every word: both blocks have determinant 1, i.e. lie in SL(2, Q). -/
theorem det_blocks_one : ∀ w : List Gen, det2 (B1 w) = 1 ∧ det2 (B2 w) = 1
  | [] => by
    constructor <;> (simp only [det2, B1, B2, blk, ix, evalWord, id4]; grind)
  | g :: w => by
    obtain ⟨h1, h2⟩ := det_blocks_one w
    obtain ⟨g1, g2⟩ := gen_det g
    rw [B1_cons, B2_cons, h1, h2, g1, g2]
    exact ⟨by grind, by grind⟩

/-- Every word: the two blocks have the same characteristic polynomial. -/
theorem charPoly_B1_eq_B2 (w : List Gen) (l : Rat) : charPoly2 (B1 w) l = charPoly2 (B2 w) l := by
  simp only [charPoly2, trace_B1_eq_trace_B2 w, det_B1_eq_det_B2 w]

/-- Every word: a rational λ is an eigenvalue equation root for block 1 iff for block 2. -/
theorem eigenvalue_sets_agree (w : List Gen) (l : Rat) :
    (charPoly2 (B1 w) l = 0 ↔ charPoly2 (B2 w) l = 0) := by
  rw [charPoly_B1_eq_B2]

/-! ## Norm sandwich (max-entry norm) -/

def absR (x : Rat) : Rat := if x < 0 then -x else x

def maxR (x y : Rat) : Rat := if x ≤ y then y else x

/-- Max-entry norm of a 2×2 matrix. -/
def nrm2 (B : M2) : Rat :=
  maxR (maxR (absR (B 0 0)) (absR (B 0 1))) (maxR (absR (B 1 0)) (absR (B 1 1)))

theorem absR_nonneg (x : Rat) : 0 ≤ absR x := by
  unfold absR; split <;> grind

theorem le_absR (x : Rat) : x ≤ absR x := by
  unfold absR; split <;> grind

theorem neg_le_absR (x : Rat) : -x ≤ absR x := by
  unfold absR; split <;> grind

theorem absR_mul (x y : Rat) : absR (x * y) = absR x * absR y := by
  unfold absR
  by_cases hx : x < 0 <;> by_cases hy : y < 0
  · have hxy : ¬ x * y < 0 := by
      have hx' : 0 ≤ -x := by grind
      have hy' : 0 ≤ -y := by grind
      have := Rat.mul_nonneg hx' hy'
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at this
      grind
    simp [hx, hy, hxy]
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  · have hxy : x * y < 0 ∨ x * y = 0 := by
      have hx' : x ≤ 0 := by grind
      have hy' : 0 ≤ y := by grind
      by_cases hy0 : y = 0
      · rw [hy0, Rat.mul_zero]; grind
      · have hp := Rat.mul_pos (show 0 < -x by grind) (show 0 < y by grind)
        rw [Rat.neg_mul] at hp
        grind
    rcases hxy with h | h
    · simp [hx, hy, h]
      rw [Rat.neg_mul]
    · simp [hx, hy]
      rw [h]
      grind
  · have hxy : x * y < 0 ∨ x * y = 0 := by
      have hx' : 0 ≤ x := by grind
      have hy' : y ≤ 0 := by grind
      by_cases hx0 : x = 0
      · rw [hx0, Rat.zero_mul]; grind
      · have hp := Rat.mul_pos (show 0 < x by grind) (show 0 < -y by grind)
        rw [Rat.mul_neg] at hp
        grind
    rcases hxy with h | h
    · simp [hx, hy, h]
      rw [Rat.mul_neg]
    · simp [hx, hy]
      rw [h]
      grind
  · have hxy : ¬ x * y < 0 := by
      have hx' : 0 ≤ x := by grind
      have hy' : 0 ≤ y := by grind
      have := Rat.mul_nonneg hx' hy'
      grind
    simp [hx, hy, hxy]

theorem le_maxR_left (x y : Rat) : x ≤ maxR x y := by unfold maxR; split <;> grind
theorem le_maxR_right (x y : Rat) : y ≤ maxR x y := by unfold maxR; split <;> grind

theorem entry_le_nrm (B : M2) (i j : Nat) (hi : i < 2) (hj : j < 2) : absR (B i j) ≤ nrm2 B := by
  unfold nrm2
  match i, j with
  | 0, 0 =>
    have a := le_maxR_left (absR (B 0 0)) (absR (B 0 1))
    have b := le_maxR_left (maxR (absR (B 0 0)) (absR (B 0 1))) (maxR (absR (B 1 0)) (absR (B 1 1)))
    grind
  | 0, 1 =>
    have a := le_maxR_right (absR (B 0 0)) (absR (B 0 1))
    have b := le_maxR_left (maxR (absR (B 0 0)) (absR (B 0 1))) (maxR (absR (B 1 0)) (absR (B 1 1)))
    grind
  | 1, 0 =>
    have a := le_maxR_left (absR (B 1 0)) (absR (B 1 1))
    have b := le_maxR_right (maxR (absR (B 0 0)) (absR (B 0 1))) (maxR (absR (B 1 0)) (absR (B 1 1)))
    grind
  | 1, 1 =>
    have a := le_maxR_right (absR (B 1 0)) (absR (B 1 1))
    have b := le_maxR_right (maxR (absR (B 0 0)) (absR (B 0 1))) (maxR (absR (B 1 0)) (absR (B 1 1)))
    grind
  | _ + 2, _ | _, _ + 2 => omega

theorem nrm_le_of_entries (B : M2) (c : Rat)
    (h00 : absR (B 0 0) ≤ c) (h01 : absR (B 0 1) ≤ c)
    (h10 : absR (B 1 0) ≤ c) (h11 : absR (B 1 1) ≤ c) : nrm2 B ≤ c := by
  unfold nrm2 maxR
  split <;> split <;> split <;> grind

theorem nrm2_nonneg (B : M2) : 0 ≤ nrm2 B :=
  Rat.le_trans (absR_nonneg _) (entry_le_nrm B 0 0 (by omega) (by omega))

/-- Scaling bound: if every entry of C is, in absolute value, at most k times an entry of B
(with k ≥ 0), and each such entry is ≤ nrm B, then nrm C ≤ k * nrm B. Proved concretely below. -/
theorem absR_two_mul (x : Rat) : absR (2 * x) = 2 * absR x := by
  rw [absR_mul]
  have : absR (2 : Rat) = 2 := by unfold absR; split <;> grind
  rw [this]

theorem absR_half (x : Rat) : absR (x / 2) = absR x / 2 := by
  unfold absR
  by_cases hx : x < 0 <;> by_cases hh : x / 2 < 0 <;> simp [hx, hh] <;> grind

theorem nrm_conjD_le (B : M2) : nrm2 (conjD B) ≤ 2 * nrm2 B := by
  obtain ⟨h00, h01, h10, h11⟩ := conjD_entries B
  have n := nrm2_nonneg B
  apply nrm_le_of_entries
  · rw [h00]; exact entry_le_nrm B 0 0 (by omega) (by omega) |> fun h => by grind
  · rw [h01, absR_two_mul]
    have := entry_le_nrm B 0 1 (by omega) (by omega); grind
  · rw [h10, absR_half]
    have := entry_le_nrm B 1 0 (by omega) (by omega)
    have := absR_nonneg (B 1 0); grind
  · rw [h11]; exact entry_le_nrm B 1 1 (by omega) (by omega) |> fun h => by grind

/-- The reverse conjugation: entries of B from those of `conjD B`. -/
theorem conjD_back (B : M2) :
    B 0 1 = conjD B 0 1 / 2 ∧ B 1 0 = 2 * conjD B 1 0 := by
  obtain ⟨_, h01, h10, _⟩ := conjD_entries B
  constructor <;> grind

theorem nrm_le_two_conjD (B : M2) : nrm2 B ≤ 2 * nrm2 (conjD B) := by
  obtain ⟨h00, _, _, h11⟩ := conjD_entries B
  obtain ⟨b01, b10⟩ := conjD_back B
  have n := nrm2_nonneg (conjD B)
  apply nrm_le_of_entries
  · rw [← h00]; exact entry_le_nrm (conjD B) 0 0 (by omega) (by omega) |> fun h => by grind
  · rw [b01, absR_half]
    have := entry_le_nrm (conjD B) 0 1 (by omega) (by omega)
    have := absR_nonneg (conjD B 0 1); grind
  · rw [b10, absR_two_mul]
    have := entry_le_nrm (conjD B) 1 0 (by omega) (by omega); grind
  · rw [← h11]; exact entry_le_nrm (conjD B) 1 1 (by omega) (by omega) |> fun h => by grind

theorem nrm_eq2 {X Y : M2} (h : Eq2 X Y) : nrm2 X = nrm2 Y := by
  simp only [nrm2, h 0 (by omega) 0 (by omega), h 0 (by omega) 1 (by omega),
    h 1 (by omega) 0 (by omega), h 1 (by omega) 1 (by omega)]

/-- Every word: ‖B1 w‖ / 2 ≤ ‖B2 w‖ ≤ 2 ‖B1 w‖. -/
theorem norm_sandwich (w : List Gen) :
    nrm2 (B1 w) / 2 ≤ nrm2 (B2 w) ∧ nrm2 (B2 w) ≤ 2 * nrm2 (B1 w) := by
  have hc := all_words_conj w
  have e : nrm2 (conjD (B1 w)) = nrm2 (B2 w) := nrm_eq2 hc
  have h1 := nrm_conjD_le (B1 w)
  have h2 := nrm_le_two_conjD (B1 w)
  rw [e] at h1 h2
  constructor
  · grind
  · exact h1

/-! ## Powers -/

def mpow2 (B : M2) : Nat → M2
  | 0 => fun i j => if i = j then 1 else 0
  | n + 1 => mm2 (mpow2 B n) B

theorem mpow2_congr {X Y : M2} (h : Eq2 X Y) : ∀ n, Eq2 (mpow2 X n) (mpow2 Y n)
  | 0 => Eq2.refl _
  | n + 1 => mm2_congr (mpow2_congr h n) h

theorem conjD_pow (B : M2) : ∀ n, Eq2 (conjD (mpow2 B n)) (mpow2 (conjD B) n)
  | 0 => conjD_id
  | n + 1 => Eq2.trans (conjD_mul _ _) (mm2_congr (conjD_pow B n) (Eq2.refl _))

/-- Every word, every power n: ‖B1(w)^n‖ / 2 ≤ ‖B2(w)^n‖ ≤ 2 ‖B1(w)^n‖. -/
theorem norm_sandwich_pow (w : List Gen) (n : Nat) :
    nrm2 (mpow2 (B1 w) n) / 2 ≤ nrm2 (mpow2 (B2 w) n) ∧
    nrm2 (mpow2 (B2 w) n) ≤ 2 * nrm2 (mpow2 (B1 w) n) := by
  have hc : Eq2 (conjD (mpow2 (B1 w) n)) (mpow2 (B2 w) n) :=
    Eq2.trans (conjD_pow _ n) (mpow2_congr (all_words_conj w) n)
  have e := nrm_eq2 hc
  have h1 := nrm_conjD_le (mpow2 (B1 w) n)
  have h2 := nrm_le_two_conjD (mpow2 (B1 w) n)
  rw [e] at h1 h2
  exact ⟨by grind, h1⟩

end X20
