module

public import C24.Clifford
public import C24.Defs

/-!
# OQM C24: the operators of the counterexample

The code lives on `ℂ⁵ ⊕ ℂ⁴ ⊕ ℂ⁴ ⊕ ℂ³`, of dimension sixteen. The first summand holds a classical
flag, the second carries the five anticommuting matrices `gam`, the third is a pair of qubits and
the fourth is not used by the code. All states and all measurement operators have the form
`op a b v c w d` with real parameters, which stands for `diag a ⊕ b (1 + v·gam) ⊕ c (pair w) ⊕ d`.

* `op_posSemidef`: when `op` is positive semidefinite;
* `trace_op_mul`: the trace of a product of two such operators as a real expression;
* `sum_words`, `sum_sgn`, `sum_sgn_mul_sgn`: sums over all words of five bits;
* `IsPOVM.submatrix`, `bitError_submatrix`: relabelling the basis keeps measurements and their
  errors.
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace C24

/-! ## Two qubits -/

/-- A vector with five entries read on two qubits: `(1 + w₀X + w₁Y + w₂Z) ⊗ (1 + w₃X + w₄Y)`. -/
def pair (w : Fin 5 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  bloch pauli ![w 0, w 1, w 2] ⊗ₖ bloch pauli ![w 3, w 4, 0]

/-- `pair w` is positive semidefinite when both parts of `w` have length at most one. -/
theorem pair_posSemidef {w : Fin 5 → ℝ} (h1 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ 1)
    (h2 : w 3 ^ 2 + w 4 ^ 2 ≤ 1) : (pair w).PosSemidef := by
  refine PosSemidef.kronecker (bloch_posSemidef pauli_clifford ?_)
    (bloch_posSemidef pauli_clifford ?_)
  · simpa [Fin.sum_univ_three] using h1
  · simpa [Fin.sum_univ_three] using h2

theorem trace_pair (w : Fin 5 → ℝ) : (pair w).trace = 4 := by
  rw [pair, trace_kronecker, trace_bloch pauli_clifford, trace_bloch pauli_clifford]
  norm_num

/-- The trace of a product of two operators `pair` splits into one factor for each qubit. -/
theorem trace_pair_mul (v w : Fin 5 → ℝ) :
    (pair v * pair w).trace = ((4 * ((1 + v 0 * w 0 + v 1 * w 1 + v 2 * w 2) *
      (1 + v 3 * w 3 + v 4 * w 4)) : ℝ) : ℂ) := by
  rw [pair, pair, ← mul_kronecker_mul, trace_kronecker, trace_bloch_mul pauli_clifford,
    trace_bloch_mul pauli_clifford, ← Complex.ofReal_mul]
  congr 1
  simp [Fin.sum_univ_three]
  ring

/-! ## Direct sums -/

/-- A direct sum of positive semidefinite matrices is positive semidefinite. -/
theorem fromBlocks_posSemidef {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m m ℂ}
    {D : Matrix n n ℂ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks A 0 0 D).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (hA.isHermitian.fromBlocks (by simp) hD.isHermitian)
    fun x => ?_
  rw [fromBlocks_mulVec, dotProduct_block]
  simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
    (hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

theorem trace_fromBlocks {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℂ)
    (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [trace, Fintype.sum_sum_type]

/-- Only the diagonal blocks of `Q` matter for the trace against a direct sum. -/
theorem trace_mul_fromBlocks {m n : Type*} [Fintype m] [Fintype n] (Q : Matrix (m ⊕ n) (m ⊕ n) ℂ)
    (A : Matrix m m ℂ) (D : Matrix n n ℂ) :
    (Q * fromBlocks A 0 0 D).trace = (Q.toBlocks₁₁ * A).trace + (Q.toBlocks₂₂ * D).trace := by
  conv_lhs => rw [← fromBlocks_toBlocks Q, fromBlocks_multiply, trace_fromBlocks]
  simp

theorem sum_fromBlocks {Y m n : Type*} [Fintype Y] (A : Y → Matrix m m ℂ) (D : Y → Matrix n n ℂ) :
    ∑ y, fromBlocks (A y) 0 0 (D y) = fromBlocks (∑ y, A y) 0 0 (∑ y, D y) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.sum_apply]

/-- The index set of the sixteen basis vectors: flags, Clifford block, two qubits, unused. -/
abbrev Ix : Type := Fin 5 ⊕ (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) ⊕ Fin 3

/-- The operator `diag a ⊕ b (1 + v·gam) ⊕ c (pair w) ⊕ d`. -/
def op (a : Fin 5 → ℝ) (b : ℝ) (v : Fin 5 → ℝ) (c : ℝ) (w : Fin 5 → ℝ) (d : ℝ) :
    Matrix Ix Ix ℂ :=
  fromBlocks (diagonal fun j => (a j : ℂ)) 0 0
    (fromBlocks (b • bloch gam v) 0 0 (fromBlocks (c • pair w) 0 0 (d • 1)))

/-- `op a b v c w d` is positive semidefinite for nonnegative weights and vectors of length at most
one. -/
theorem op_posSemidef {a : Fin 5 → ℝ} {b : ℝ} {v : Fin 5 → ℝ} {c : ℝ} {w : Fin 5 → ℝ} {d : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : 0 ≤ b) (hv : ∑ i, v i ^ 2 ≤ 1) (hc : 0 ≤ c)
    (h1 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ 1) (h2 : w 3 ^ 2 + w 4 ^ 2 ≤ 1) (hd : 0 ≤ d) :
    (op a b v c w d).PosSemidef :=
  fromBlocks_posSemidef (posSemidef_diagonal_iff.mpr fun j => by exact_mod_cast ha j)
    (fromBlocks_posSemidef ((bloch_posSemidef gam_clifford hv).smul hb)
      (fromBlocks_posSemidef ((pair_posSemidef h1 h2).smul hc) (PosSemidef.one.smul hd)))

/-- The trace of a product of two such operators, in real terms. -/
theorem trace_op_mul (a a' v v' w w' : Fin 5 → ℝ) (b b' c c' d d' : ℝ) :
    (op a b v c w d * op a' b' v' c' w' d').trace.re =
      ∑ j, a j * a' j + 4 * (b * b') * (1 + ∑ i, v i * v' i) +
        4 * (c * c') * ((1 + w 0 * w' 0 + w 1 * w' 1 + w 2 * w' 2) *
          (1 + w 3 * w' 3 + w 4 * w' 4)) + 3 * (d * d') := by
  simp only [op, fromBlocks_multiply, trace_fromBlocks, diagonal_mul_diagonal, trace_diagonal,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_mul_smul_comm, trace_smul,
    trace_bloch_mul gam_clifford, trace_pair_mul, Matrix.mul_one, trace_one, Complex.add_re,
    Complex.re_sum, Complex.smul_re, ← Complex.ofReal_mul, Complex.ofReal_re, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul, Complex.natCast_re]
  push_cast
  ring

theorem trace_op (a v w : Fin 5 → ℝ) (b c d : ℝ) :
    (op a b v c w d).trace = ((∑ j, a j + 4 * b + 4 * c + 3 * d : ℝ) : ℂ) := by
  simp only [op, trace_fromBlocks, trace_diagonal, trace_smul, trace_bloch gam_clifford, trace_pair,
    trace_one, Fintype.card_prod, Fintype.card_fin, Complex.real_smul]
  push_cast
  ring

/-! ## Signs and sums over words -/

/-- The sign of a bit: `false ↦ 1` and `true ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem sgn_true : sgn true = -1 := rfl

@[simp] theorem sgn_false : sgn false = 1 := rfl

@[simp] theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp

@[simp] theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp

@[simp] theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by rw [pow_two, sgn_mul_self]

/-- A sum over the thirty-two words, bit by bit. -/
theorem sum_words {M : Type*} [AddCommMonoid M] (f : Bool → Bool → Bool → Bool → Bool → M) :
    ∑ y : Fin 5 → Bool, f (y 0) (y 1) (y 2) (y 3) (y 4) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e := by
  let E : (Fin 5 → Bool) ≃ Bool × Bool × Bool × Bool × Bool :=
    { toFun := fun y => (y 0, y 1, y 2, y 3, y 4)
      invFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
      left_inv := fun y => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  refine (Fintype.sum_equiv E _ (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    fun _ => rfl).trans ?_
  simp only [Fintype.sum_prod_type]

/-- A sum over words of a product of a function of the first three bits and one of the last two. -/
theorem sum_words_mul (f : Bool → Bool → Bool → ℝ) (g : Bool → Bool → ℝ) :
    ∑ y : Fin 5 → Bool, f (y 0) (y 1) (y 2) * g (y 3) (y 4) =
      (∑ a, ∑ b, ∑ c, f a b c) * ∑ d, ∑ e, g d e := by
  rw [sum_words fun a b c d e => f a b c * g d e]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- A function of a word that changes sign when bit `i` is flipped adds up to zero. -/
theorem sum_eq_zero_of_flip (i : Fin 5) {F : (Fin 5 → Bool) → ℝ}
    (hF : ∀ y, F (Function.update y i (!y i)) = -F y) : ∑ y, F y = 0 := by
  have hinv : Function.Involutive fun y : Fin 5 → Bool => Function.update y i (!y i) := fun y => by
    simp
  have h := Equiv.sum_comp hinv.toPerm F
  simp only [Function.Involutive.coe_toPerm, hF, Finset.sum_neg_distrib] at h
  linarith

/-- The signs of one bit cancel over all words. -/
theorem sum_sgn (i : Fin 5) : ∑ y : Fin 5 → Bool, sgn (y i) = 0 :=
  sum_eq_zero_of_flip i fun y => by simp

/-- The signs of two different bits are uncorrelated over all words. -/
theorem sum_sgn_mul_sgn (i j : Fin 5) :
    ∑ y : Fin 5 → Bool, sgn (y i) * sgn (y j) = if i = j then 32 else 0 := by
  split_ifs with h
  · subst h
    simp
  · refine sum_eq_zero_of_flip i fun y => ?_
    rw [Function.update_self, Function.update_of_ne (Ne.symm h), sgn_not, neg_mul]

/-! ## Relabelling the basis -/

section Relabel

variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Relabelling the basis turns a measurement into a measurement. -/
theorem IsPOVM.submatrix {M : ι → Matrix n n ℂ} (h : IsPOVM M) (e : m ≃ n) :
    IsPOVM fun y => (M y).submatrix e e where
  posSemidef y := (h.posSemidef y).submatrix e
  sum_eq_one := by
    ext i j
    have h1 := congrFun (congrFun h.sum_eq_one (e i)) (e j)
    rw [Matrix.sum_apply] at h1 ⊢
    simpa [Matrix.one_apply] using h1

omit [DecidableEq m] [DecidableEq n] in
theorem trace_submatrix (A : Matrix n n ℂ) (e : m ≃ n) : (A.submatrix e e).trace = A.trace :=
  e.sum_comp fun i => A i i

omit [DecidableEq m] [DecidableEq n] in
theorem trace_submatrix_mul (A B : Matrix n n ℂ) (e : m ≃ n) :
    (A.submatrix e e * B.submatrix e e).trace = (A * B).trace := by
  rw [submatrix_mul_equiv, trace_submatrix]

omit [DecidableEq m] [DecidableEq n] in
/-- Relabelling the basis of the states and of the measurement does not change any error. -/
theorem bitError_submatrix {k : ℕ} (Q ρ : (Fin k → Bool) → Matrix n n ℂ) (e : m ≃ n)
    (x : Fin k → Bool) (i : Fin k) :
    bitError (fun y => (Q y).submatrix e e) (fun y => (ρ y).submatrix e e) x i =
      bitError Q ρ x i := by
  simp only [bitError, trace_submatrix_mul]

end Relabel

end C24
