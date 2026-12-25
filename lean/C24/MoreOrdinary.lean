module

public import C24.MoreSigns

/-!
# OQM C24: the ordinary words of the general code, three bits per qubit

In the necessity proof of Theorem 3.1 the words that are not special are encoded "using groups of at
most three bits with the states `T` above, padding by zeros": bits `3q, 3q + 1, 3q + 2` go to qubit
`q` in the state `T = (1 + v·σ)/2` whose Bloch vector `v` has the entries `± 1/2` (or `0` past the
end of the word), and the word is the tensor product of these states on `g ≥ n/3` qubits
(`ordState`). Measuring the matching Pauli matrix on the qubit of bit `i` (`ordTest`) reads that bit
with signed bias `1/2` on every word (`ordTest_bias`).

Tensor products of `g` one-qubit matrices are the matrices `piKron E` on `Fin g → Fin 2`, adapted
from the user's library (`quantum/lean/math/ManyBitPauli.lean`): they multiply and take traces
factor by factor, and a product of positive semidefinite factors is positive semidefinite.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace C24

section PiKron

variable {g : ℕ}

-- Adapted from the user's library: quantum/lean/math/ManyBitPauli.lean
/-- The tensor product of `g` one-qubit matrices. -/
def piKron (E : Fin g → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin g → Fin 2) (Fin g → Fin 2) ℂ :=
  Matrix.of fun a b => ∏ k, E k (a k) (b k)

theorem piKron_apply (E : Fin g → Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin g → Fin 2) :
    piKron E a b = ∏ k, E k (a k) (b k) := rfl

-- Adapted from the user's library: quantum/lean/math/ManyBitPauli.lean
theorem piKron_mul (E F : Fin g → Matrix (Fin 2) (Fin 2) ℂ) :
    piKron E * piKron F = piKron fun k => E k * F k := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.mul_apply]
  simp only [piKron_apply, ← Finset.prod_mul_distrib, Matrix.mul_apply]
  exact (Fintype.prod_sum (fun i j => E i (x i) j * F i j (y i))).symm

-- Adapted from the user's library: quantum/lean/math/ManyBitPauli.lean
theorem trace_piKron (E : Fin g → Matrix (Fin 2) (Fin 2) ℂ) :
    (piKron E).trace = ∏ k, (E k).trace :=
  (Fintype.prod_sum (fun i j => E i j j)).symm

-- Adapted from the user's library: quantum/lean/math/ManyBitPauli.lean
theorem conjTranspose_piKron (E : Fin g → Matrix (Fin 2) (Fin 2) ℂ) :
    (piKron E)ᴴ = piKron fun k => (E k)ᴴ := by
  refine Matrix.ext fun i j => ?_
  simp [piKron_apply, conjTranspose_apply, star_prod]

-- Adapted from the user's library: quantum/lean/math/ManyBitPauli.lean
theorem piKron_one : piKron (fun _ : Fin g => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  refine Matrix.ext fun a b => ?_
  change ∏ k, (1 : Matrix (Fin 2) (Fin 2) ℂ) (a k) (b k) =
    (1 : Matrix (Fin g → Fin 2) (Fin g → Fin 2) ℂ) a b
  simp only [Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · rw [ite_eq_right hab]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

open scoped MatrixOrder in
/-- A tensor product of positive semidefinite matrices is positive semidefinite. -/
theorem piKron_posSemidef {E : Fin g → Matrix (Fin 2) (Fin 2) ℂ} (hE : ∀ k, (E k).PosSemidef) :
    (piKron E).PosSemidef := by
  have h : ∀ k, ∃ C : Matrix (Fin 2) (Fin 2) ℂ, E k = Cᴴ * C := fun k => by
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hE k).nonneg
    exact ⟨C, hC⟩
  choose C hC using h
  have h1 : piKron E = (piKron C)ᴴ * piKron C := by
    rw [conjTranspose_piKron, piKron_mul]
    exact congrArg piKron (funext hC)
  rw [h1]
  exact posSemidef_conjTranspose_mul_self _

end PiKron

/-- In a family of anticommuting involutions on `d` dimensions, `Tr(A_c (1 + v·A)) = d v_c`. -/
theorem trace_mul_bloch_single {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d]
    [DecidableEq d] {A : ι → Matrix d d ℂ} (h : IsClifford A) (c : ι) (v : ι → ℝ) :
    (A c * bloch A v).trace = ((Fintype.card d * v c : ℝ) : ℂ) := by
  have h1 := trace_bloch_mul h (Pi.single c 1) v
  have h2 : bloch A (Pi.single c 1) = 1 + A c := by
    simp [bloch, Pi.single_apply]
  rw [h2, add_mul, Matrix.one_mul, trace_add, trace_bloch h] at h1
  have h3 : ∑ i, (Pi.single c (1 : ℝ) : ι → ℝ) i * v i = v c := by
    simp [Pi.single_apply]
  rw [h3] at h1
  push_cast at h1 ⊢
  linear_combination h1

section Ordinary

variable {n g : ℕ}

/-- Entry `c` of the Bloch vector of qubit `q` for the word `x`: half the sign of bit `3q + c`, or
zero past the end of the word. -/
def ordVec (x : Fin n → Bool) (q : Fin g) (c : Fin 3) : ℝ :=
  if h : 3 * q.val + c.val < n then sgn (x ⟨3 * q.val + c.val, h⟩) / 2 else 0

/-- The state of an ordinary word: the tensor product of the one-qubit states `(1 + v·σ)/2`. -/
def ordState (x : Fin n → Bool) : Matrix (Fin g → Fin 2) (Fin g → Fin 2) ℂ :=
  piKron fun q => (1 / 2 : ℝ) • bloch pauli (ordVec x q)

theorem ordVec_sq_le (x : Fin n → Bool) (q : Fin g) : ∑ c, ordVec x q c ^ 2 ≤ 1 := by
  have h : ∀ c, ordVec x q c ^ 2 ≤ 1 / 4 := by
    intro c
    unfold ordVec
    split_ifs
    · rw [div_pow, sgn_sq]; norm_num
    · norm_num
  calc ∑ c, ordVec x q c ^ 2 ≤ ∑ _c : Fin 3, (1 / 4 : ℝ) := Finset.sum_le_sum fun c _ => h c
    _ ≤ 1 := by norm_num

/-- The states of the ordinary words are density operators. -/
theorem ordState_density (x : Fin n → Bool) :
    (ordState (g := g) x).PosSemidef ∧ (ordState (g := g) x).trace = 1 := by
  refine ⟨piKron_posSemidef fun q =>
    (bloch_posSemidef pauli_clifford (ordVec_sq_le x q)).smul (by norm_num), ?_⟩
  rw [ordState, trace_piKron]
  refine Finset.prod_eq_one fun q _ => ?_
  rw [trace_smul, trace_bloch pauli_clifford]
  simp

/-- The qubit that carries bit `i`. -/
def qubitOf (hg : n ≤ 3 * g) (i : Fin n) : Fin g := ⟨i.val / 3, by omega⟩

/-- The Pauli matrix that reads bit `i` on its qubit. -/
def pauliOf (i : Fin n) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The observable of bit `i`: the Pauli matrix `pauliOf i` on the qubit `qubitOf i`. -/
def ordObs (hg : n ≤ 3 * g) (i : Fin n) : Matrix (Fin g → Fin 2) (Fin g → Fin 2) ℂ :=
  piKron (Function.update (fun _ => 1) (qubitOf hg i) (pauli (pauliOf i)))

/-- The individual test of bit `i` on the ordinary words: measure `ordObs i`. -/
def ordTest (hg : n ≤ 3 * g) (i : Fin n) (b : Bool) : Matrix (Fin g → Fin 2) (Fin g → Fin 2) ℂ :=
  (1 / 2 : ℝ) • (1 + sgn b • ordObs hg i)

theorem ordObs_isHermitian (hg : n ≤ 3 * g) (i : Fin n) : (ordObs hg i).IsHermitian := by
  rw [IsHermitian, ordObs, conjTranspose_piKron]
  congr 1
  funext k
  by_cases hk : k = qubitOf hg i
  · subst hk
    simp [(pauli_clifford.isHermitian _).eq]
  · simp [Function.update_of_ne hk]

theorem ordObs_mul_self (hg : n ≤ 3 * g) (i : Fin n) : ordObs hg i * ordObs hg i = 1 := by
  rw [ordObs, piKron_mul]
  have h : (fun k => Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (qubitOf hg i)
      (pauli (pauliOf i)) k * Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (qubitOf hg i) (pauli (pauliOf i)) k) = fun _ => 1 := by
    funext k
    by_cases hk : k = qubitOf hg i
    · subst hk
      simp [pauli_mul_self]
    · simp [Function.update_of_ne hk]
  rw [h, piKron_one]

/-- The two operators `ordTest i b` form a measurement. -/
theorem ordTest_isPOVM (hg : n ≤ 3 * g) (i : Fin n) : IsPOVM (ordTest hg i) where
  posSemidef b := by
    have h : ordTest hg i b = (1 / 4 : ℝ) •
        ((1 + sgn b • ordObs hg i)ᴴ * (1 + sgn b • ordObs hg i)) := by
      rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_trivial,
        (ordObs_isHermitian hg i).eq, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, smul_mul_smul_comm, ordObs_mul_self, sgn_mul_self, ordTest]
      module
    rw [h]
    exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num)
  sum_eq_one := by
    rw [Fintype.sum_bool, ordTest, ordTest, sgn_true, sgn_false]
    module

/-- **The ordinary words.** The test `ordTest i` reads bit `i` of every word with signed bias
`1/2`. -/
theorem ordTest_bias (hg : n ≤ 3 * g) (i : Fin n) (x : Fin n → Bool) :
    (ordTest hg i (x i) * ordState x).trace.re - (ordTest hg i (!x i) * ordState x).trace.re =
      1 / 2 := by
  rw [signedBias_eq]
  have h1 : ordTest hg i false - ordTest hg i true = ordObs hg i := by
    rw [ordTest, ordTest, sgn_true, sgn_false]
    module
  have h2 : ordVec x (qubitOf hg i) (pauliOf i) = sgn (x i) / 2 := by
    have h3 : 3 * (qubitOf hg i).val + (pauliOf i).val = i.val := Nat.div_add_mod i.val 3
    unfold ordVec
    split_ifs with h5
    · congr 3
      exact Fin.ext h3
    · exact absurd (h3 ▸ i.isLt) h5
  have h4 : (fun k => (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (qubitOf hg i)
      (pauli (pauliOf i)) k * ((1 / 2 : ℝ) • bloch pauli (ordVec x k))).trace) =
      fun k => if k = qubitOf hg i then ((sgn (x i) / 2 : ℝ) : ℂ) else 1 := by
    funext k
    by_cases hk : k = qubitOf hg i
    · subst hk
      rw [Function.update_self, ite_eq_left rfl, Matrix.mul_smul, trace_smul,
        trace_mul_bloch_single pauli_clifford, h2]
      simp only [Fintype.card_fin, Complex.real_smul]
      push_cast
      ring
    · rw [Function.update_of_ne hk, ite_eq_right hk, Matrix.one_mul, trace_smul,
        trace_bloch pauli_clifford]
      simp
  rw [h1, ordObs, ordState, piKron_mul, trace_piKron]
  rw [h4, Finset.prod_ite_eq']
  simp only [Finset.mem_univ, ite_true, Complex.ofReal_re]
  rw [← mul_div_assoc, sgn_mul_self]

end Ordinary

end C24
