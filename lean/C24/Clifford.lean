module

public import Mathlib

/-!
# OQM C24: anticommuting involutions

Every quantum operator in the counterexample is a nonnegative multiple of an operator of the form
`1 + ∑ i, v i • A i`, or of a tensor product of two of them, where the `A i` are Hermitian
involutions of trace zero that anticommute in pairs and `v` is a real vector. (The quantum
operators are the blocks of the states and effects outside the classical flags; see `C24.Blocks`.)
This file proves the four facts about the operators `1 + ∑ i, v i • A i` that the rest of the
package uses:

* `bloch_posSemidef`: the operator is positive semidefinite when `∑ i, v i ^ 2 ≤ 1`;
* `trace_bloch`: its trace is the dimension `d`;
* `trace_bloch_mul`: `Tr ((1 + v·A) (1 + w·A)) = d (1 + v ⬝ w)` in dimension `d`;
* `sum_bloch`: a sum of such operators whose vectors cancel is a multiple of the identity.

The families are the three Pauli matrices `pauli` on one qubit (`pauli_clifford`) and the five
products `X⊗1, Y⊗1, Z⊗X, Z⊗Y, Z⊗Z` on two qubits (`gam_clifford`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace C24

/-- Hermitian involutions of trace zero that anticommute in pairs. -/
structure IsClifford {ι d : Type*} [DecidableEq ι] [Fintype d] [DecidableEq d]
    (A : ι → Matrix d d ℂ) : Prop where
  isHermitian : ∀ i, (A i).IsHermitian
  anticomm : ∀ i j, A i * A j + A j * A i = if i = j then 2 else 0
  trace_eq_zero : ∀ i, (A i).trace = 0

/-- The operator `1 + ∑ i, v i • A i`. -/
def bloch {ι d : Type*} [Fintype ι] [DecidableEq d] (A : ι → Matrix d d ℂ) (v : ι → ℝ) :
    Matrix d d ℂ :=
  1 + ∑ i, v i • A i

section General

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  {A : ι → Matrix d d ℂ}

/-- Anticommuting involutions multiply like an orthonormal frame. -/
theorem IsClifford.mul_add_mul (h : IsClifford A) (v w : ι → ℝ) :
    (∑ i, v i • A i) * (∑ i, w i • A i) + (∑ i, w i • A i) * (∑ i, v i • A i) =
      (2 * ∑ i, v i * w i) • (1 : Matrix d d ℂ) := by
  have h1 : (∑ i, v i • A i) * (∑ i, w i • A i) = ∑ i, ∑ j, (v i * w j) • (A i * A j) := by
    rw [Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have h2 : (∑ i, w i • A i) * (∑ i, v i • A i) = ∑ i, ∑ j, (v i * w j) • (A j * A i) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm, mul_comm (w _)]
  have h3 : (2 : Matrix d d ℂ) = (2 : ℝ) • 1 := by rw [two_smul, one_add_one_eq_two]
  rw [h1, h2, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← smul_add, h.anticomm, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [h3, Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]

/-- A real combination of anticommuting involutions squares to the squared length of its vector. -/
theorem IsClifford.sq (h : IsClifford A) (v : ι → ℝ) :
    (∑ i, v i • A i) * (∑ i, v i • A i) = (∑ i, v i ^ 2) • (1 : Matrix d d ℂ) := by
  have h1 := h.mul_add_mul v v
  rw [← two_smul ℝ, mul_smul] at h1
  simpa only [pow_two] using smul_right_injective _ (two_ne_zero (α := ℝ)) h1

theorem IsClifford.sum_isHermitian (h : IsClifford A) (v : ι → ℝ) :
    (∑ i, v i • A i).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [conjTranspose_smul, (h.isHermitian i).eq, star_trivial]

theorem IsClifford.trace_sum (h : IsClifford A) (v : ι → ℝ) : (∑ i, v i • A i).trace = 0 := by
  rw [Matrix.trace_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [trace_smul, h.trace_eq_zero, smul_zero]

/-- `1 + v·A` is positive semidefinite for a vector of length at most one, being the sum of
`(1 + v·A)² / 2` and `(1 - |v|²) / 2`. -/
theorem bloch_posSemidef (h : IsClifford A) {v : ι → ℝ} (hv : ∑ i, v i ^ 2 ≤ 1) :
    (bloch A v).PosSemidef := by
  have h1 : bloch A v = (1 / 2 : ℝ) • ((1 + ∑ i, v i • A i)ᴴ * (1 + ∑ i, v i • A i)) +
      ((1 - ∑ i, v i ^ 2) / 2) • 1 := by
    rw [conjTranspose_add, conjTranspose_one, (h.sum_isHermitian v).eq, add_mul, mul_add, mul_add,
      h.sq, one_mul, mul_one, one_mul, bloch]
    module
  rw [h1]
  exact ((posSemidef_conjTranspose_mul_self _).smul (by norm_num)).add
    (PosSemidef.one.smul (by linarith))

theorem trace_bloch (h : IsClifford A) (v : ι → ℝ) :
    (bloch A v).trace = Fintype.card d := by
  rw [bloch, trace_add, trace_one, h.trace_sum, add_zero]

/-- The trace form of two such operators is the euclidean one. -/
theorem trace_bloch_mul (h : IsClifford A) (v w : ι → ℝ) :
    (bloch A v * bloch A w).trace = ((Fintype.card d * (1 + ∑ i, v i * w i) : ℝ) : ℂ) := by
  have h1 := congrArg Matrix.trace (h.mul_add_mul v w)
  rw [trace_add, trace_mul_comm (∑ i, w i • A i), trace_smul, trace_one, Complex.real_smul] at h1
  rw [bloch, bloch, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, trace_add, trace_add,
    trace_add, h.trace_sum, h.trace_sum, trace_one]
  push_cast at h1 ⊢
  linear_combination h1 / 2

omit [DecidableEq ι] [Fintype d] in
/-- A finite sum of operators `1 + v·A` whose vectors add up to zero. -/
theorem sum_bloch {Y : Type*} [Fintype Y] {v : Y → ι → ℝ} (hv : ∀ i, ∑ y, v y i = 0) :
    ∑ y, bloch A (v y) = (Fintype.card Y : ℝ) • (1 : Matrix d d ℂ) := by
  simp only [bloch]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [← Finset.sum_smul, hv, zero_smul, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.card_univ]
  rw [Nat.cast_smul_eq_nsmul]

end General

/-! ## The Pauli matrices and their products -/

/-- The Pauli matrices `X, Y, Z`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The Pauli matrices are Hermitian involutions of trace zero that anticommute in pairs. -/
theorem pauli_clifford : IsClifford pauli where
  isHermitian i := by
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [pauli]
  anticomm i j := by
    fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [pauli, Matrix.ofNat_apply] <;> norm_num
  trace_eq_zero i := by fin_cases i <;> simp [pauli, trace_fin_two]

theorem pauli_mul_self (i : Fin 3) : pauli i * pauli i = 1 := by
  have h := pauli_clifford.sq (Pi.single i 1)
  simpa [Pi.single_apply, ite_smul] using h

theorem pauli_mul_comm {i j : Fin 3} (hij : i ≠ j) : pauli i * pauli j = -(pauli j * pauli i) := by
  have h := pauli_clifford.anticomm i j
  rw [ite_eq_right hij] at h
  exact eq_neg_of_add_eq_zero_left h

theorem neg_kron {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext; simp

theorem kron_neg {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext; simp

/-- Five products of Pauli matrices on two qubits: `X⊗1, Y⊗1, Z⊗X, Z⊗Y, Z⊗Z`. -/
def gam : Fin 5 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![pauli 0 ⊗ₖ 1, pauli 1 ⊗ₖ 1, pauli 2 ⊗ₖ pauli 0, pauli 2 ⊗ₖ pauli 1, pauli 2 ⊗ₖ pauli 2]

/-- So are the five products `gam`. -/
theorem gam_clifford : IsClifford gam where
  isHermitian i := by
    have h := fun i => (pauli_clifford.isHermitian i).eq
    fin_cases i <;> simp [gam, IsHermitian, conjTranspose_kronecker, h]
  anticomm i j := by
    have h10 := pauli_mul_comm (i := 1) (j := 0) (by decide)
    have h20 := pauli_mul_comm (i := 2) (j := 0) (by decide)
    have h21 := pauli_mul_comm (i := 2) (j := 1) (by decide)
    fin_cases i <;> fin_cases j <;>
      simp [gam, ← mul_kronecker_mul, pauli_mul_self, h10, h20, h21, neg_kron, kron_neg,
        one_add_one_eq_two]
  trace_eq_zero i := by
    fin_cases i <;> simp [gam, trace_kronecker, pauli_clifford.trace_eq_zero]

end C24
