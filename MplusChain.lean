/-!
Lucas, v1. Pure computation linking the stored `M_plus` and `A` (data/kz_along_A.json,
omega-ed6-h1plus-measure @ b7c4a7a) to the stored 2:1 ratio. Numbers a + b√3 are integer pairs (a, b).
Proves: M_plus block P = [[-15,-2],[8,1]] (basis c0,c2) has eigenvalue -(2+√3)^2,
block Q = [[1,-3],[2,-5]] (basis c1,c3) has eigenvalue -(2+√3), and A has eigenvalue (2+√3)^3;
that these are the powers u^2, u^1, and u^3 of u = 2+√3 in this encoding; and the exponent
relations 2 = 2·1 and 2+1 = 3 (hence 3·2 = 2·3 and 3·1 = 3). The informal log-rates, the 2:1
log-ratio, and the 2/3 and 1/3 of log ρ(A) are this exponent bookkeeping on the proved
eigenvalue equations, not a proof of logs, of spectral radius, or of uniqueness or a top eigenvalue.
Does NOT prove: that these are the only eigenvalues, that M_plus is the real H1+ action of the
affine map with derivative A, or anything about the global Masur–Veech exponents.
-/
namespace LucasMplus

abbrev Z3 := Int × Int
def mul (p q : Z3) : Z3 := (p.1 * q.1 + 3 * p.2 * q.2, p.1 * q.2 + p.2 * q.1)
def add (p q : Z3) : Z3 := (p.1 + q.1, p.2 + q.2)
def sc (k : Int) (p : Z3) : Z3 := (k * p.1, k * p.2)
def mv (m : Int × Int × Int × Int) (v : Z3 × Z3) : Z3 × Z3 :=
  (add (sc m.1 v.1) (sc m.2.1 v.2), add (sc m.2.2.1 v.1) (sc m.2.2.2 v.2))
def smul (l : Z3) (v : Z3 × Z3) : Z3 × Z3 := (mul l v.1, mul l v.2)

def u : Z3 := (2, 1)                      -- 2 + √3
def u2 : Z3 := mul u u                    -- (2+√3)^2
def u3 : Z3 := mul u u2                   -- (2+√3)^3

theorem u2_val : u2 = (7, 4) := by decide
theorem u3_val : u3 = (26, 15) := by decide
theorem u2_mul : u2 = mul u u := rfl
theorem u3_mul : u3 = mul u (mul u u) := rfl

def P := ((-15 : Int), (-2 : Int), (8 : Int), (1 : Int))
def Q := ((1 : Int), (-3 : Int), (2 : Int), (-5 : Int))
def A := ((31 : Int), (10 : Int), (65 : Int), (21 : Int))

theorem P_eig : mv P ((1, 0), (-4, 2)) = smul (sc (-1) u2) ((1, 0), (-4, 2)) := by decide
theorem Q_eig : mv Q ((3, 0), (3, 1)) = smul (sc (-1) u) ((3, 0), (3, 1)) := by decide
theorem A_eig : mv A ((10, 0), (-5, 15)) = smul u3 ((10, 0), (-5, 15)) := by decide

/-- Exponents in the pair encoding for the proved eigenvalues `-(u ^ P_exp)`,
`-(u ^ Q_exp)`, and `u ^ A_exp`. Nat bookkeeping only: not logs, not spectral radius. -/
def P_exp : Nat := 2
def Q_exp : Nat := 1
def A_exp : Nat := 3

def upow : Nat → Z3
  | 0 => (1, 0)
  | n + 1 => mul (upow n) u

theorem upow_Q : upow Q_exp = u := by decide
theorem upow_P : upow P_exp = u2 := by decide
theorem upow_A : upow A_exp = u3 := by decide

theorem P_eig_upow :
    mv P ((1, 0), (-4, 2)) = smul (sc (-1) (upow P_exp)) ((1, 0), (-4, 2)) := by
  simpa [upow_P] using P_eig

theorem Q_eig_upow :
    mv Q ((3, 0), (3, 1)) = smul (sc (-1) (upow Q_exp)) ((3, 0), (3, 1)) := by
  simpa [upow_Q] using Q_eig

theorem A_eig_upow :
    mv A ((10, 0), (-5, 15)) = smul (upow A_exp) ((10, 0), (-5, 15)) := by
  simpa [upow_A] using A_eig

/-- The exponent of `P`'s proved eigenvalue is twice the exponent of `Q`'s. -/
theorem P_exp_two_Q : P_exp = 2 * Q_exp := by decide

/-- The `P` and `Q` exponents sum to the `A` exponent. -/
theorem exps_sum_A : P_exp + Q_exp = A_exp := by decide

/-- Equivalent form of the 2/3 and 1/3 exponent fractions: not a claim about `log ρ(A)`. -/
theorem P_exp_three_two_A : 3 * P_exp = 2 * A_exp := by decide
theorem Q_exp_three_A : 3 * Q_exp = A_exp := by decide

end LucasMplus
