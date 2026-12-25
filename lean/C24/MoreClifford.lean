module

public import C24.Converse

/-!
# OQM C24: anticommuting involutions for any number of bits

The necessity proof of Theorem 3.1 needs, for each `n`, `n` Hermitian involutions of trace zero that
anticommute in pairs, on a space of dimension `2^⌊n/2⌋`. Rødgaard takes Jordan–Wigner strings. Here
the family is built one qubit at a time: from a family `A` on `d`, the family `A i ⊗ Z`, `1 ⊗ X`,
`1 ⊗ Y` on `d × Fin 2` (`cliffStep`, `IsClifford.step`), starting from the three Pauli matrices.
This gives `2r + 3` involutions on `2^(r+1)` dimensions (`exists_clifford`), hence `n` of them on
`2^⌊n/2⌋` dimensions for `n ≥ 2` (`exists_clifford_n`).

`trace_mul_sum_le` is the operator inequality behind the converse: for a positive semidefinite `F`
and a real vector `v`, `∑ j, v j Tr(F Γ_j) ≤ ‖v‖ Tr F`, because `1 - (v·Γ)/‖v‖` is positive
semidefinite.
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace C24

section General

variable {ι κ d e : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype d] [DecidableEq d] [Fintype e]
  [DecidableEq e]

omit [Fintype d] [Fintype e] in
theorem two_submatrix (σ : e ≃ d) : (2 : Matrix d d ℂ).submatrix σ σ = 2 := by
  have h1 : (1 + 1 : Matrix d d ℂ).submatrix σ σ = (1 : Matrix d d ℂ).submatrix σ σ +
      (1 : Matrix d d ℂ).submatrix σ σ := rfl
  rw [← one_add_one_eq_two, h1, submatrix_one_equiv, one_add_one_eq_two]

/-- Anticommuting involutions restrict along an injection of the labels. -/
theorem IsClifford.comp {A : ι → Matrix d d ℂ} (h : IsClifford A) {f : κ → ι}
    (hf : Function.Injective f) : IsClifford (A ∘ f) where
  isHermitian k := h.isHermitian (f k)
  anticomm k l := by simp only [Function.comp, h.anticomm, hf.eq_iff]
  trace_eq_zero k := h.trace_eq_zero (f k)

/-- Anticommuting involutions stay so after relabelling the basis. -/
theorem IsClifford.reindex {A : ι → Matrix d d ℂ} (h : IsClifford A) (σ : e ≃ d) :
    IsClifford fun i => (A i).submatrix σ σ where
  isHermitian i := (h.isHermitian i).submatrix σ
  anticomm i j := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
    have h1 : (A i * A j).submatrix σ σ + (A j * A i).submatrix σ σ =
        (A i * A j + A j * A i).submatrix σ σ := rfl
    rw [h1, h.anticomm]
    split_ifs
    · exact two_submatrix σ
    · simp
  trace_eq_zero i := by rw [trace_submatrix, h.trace_eq_zero]

/-- From a family on `d`, the family `A i ⊗ Z`, `1 ⊗ X`, `1 ⊗ Y` on `d × Fin 2`. -/
def cliffStep (A : ι → Matrix d d ℂ) : ι ⊕ Fin 2 → Matrix (d × Fin 2) (d × Fin 2) ℂ
  | .inl i => A i ⊗ₖ pauli 2
  | .inr c => 1 ⊗ₖ pauli (Fin.castSucc c)

omit [Fintype d] in
theorem two_kron_one : (2 : Matrix d d ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
  calc (2 : Matrix d d ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 + 1 : Matrix d d ℂ) ⊗ₖ 1 := by
        rw [one_add_one_eq_two]
    _ = 2 := by rw [add_kronecker, one_kronecker_one, one_add_one_eq_two]

omit [Fintype d] in
theorem one_kron_two : (1 : Matrix d d ℂ) ⊗ₖ (2 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
  calc (1 : Matrix d d ℂ) ⊗ₖ (2 : Matrix (Fin 2) (Fin 2) ℂ) =
        1 ⊗ₖ (1 + 1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [one_add_one_eq_two]
    _ = 2 := by rw [kronecker_add, one_kronecker_one, one_add_one_eq_two]

theorem pauli_two_anticomm (c : Fin 2) :
    pauli 2 * pauli (Fin.castSucc c) + pauli (Fin.castSucc c) * pauli 2 = 0 := by
  have h := pauli_clifford.anticomm 2 (Fin.castSucc c)
  simpa [show (2 : Fin 3) ≠ Fin.castSucc c by fin_cases c <;> decide] using h

/-- The step keeps a family of anticommuting involutions. -/
theorem IsClifford.step {A : ι → Matrix d d ℂ} (h : IsClifford A) : IsClifford (cliffStep A) where
  isHermitian := by
    rintro (i | c)
    · simp [cliffStep, IsHermitian, conjTranspose_kronecker, (h.isHermitian i).eq,
        (pauli_clifford.isHermitian 2).eq]
    · simp [cliffStep, IsHermitian, conjTranspose_kronecker, (pauli_clifford.isHermitian _).eq]
  anticomm := by
    rintro (i | c) (j | c')
    · simp only [cliffStep, ← mul_kronecker_mul, pauli_mul_self, ← add_kronecker, h.anticomm,
        Sum.inl.injEq]
      split_ifs
      · exact two_kron_one
      · simp
    · simp only [cliffStep, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        ← kronecker_add, pauli_two_anticomm, kronecker_zero, reduceCtorEq, ite_false]
    · simp only [cliffStep, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        ← kronecker_add, add_comm (pauli (Fin.castSucc c) * pauli 2), pauli_two_anticomm,
        kronecker_zero, reduceCtorEq, ite_false]
    · simp only [cliffStep, ← mul_kronecker_mul, Matrix.mul_one, ← kronecker_add,
        pauli_clifford.anticomm, Fin.castSucc_inj, Sum.inr.injEq]
      split_ifs
      · exact one_kron_two
      · simp
  trace_eq_zero := by
    rintro (i | c)
    · simp [cliffStep, trace_kronecker, pauli_clifford.trace_eq_zero]
    · simp [cliffStep, trace_kronecker, pauli_clifford.trace_eq_zero]

end General

/-- `2r + 3` anticommuting involutions on `2^(r+1)` dimensions. -/
theorem exists_clifford (r : ℕ) : ∃ A : Fin (2 * r + 3) → Matrix (Fin (2 ^ (r + 1)))
    (Fin (2 ^ (r + 1))) ℂ, IsClifford A := by
  induction r with
  | zero =>
    exact ⟨fun i => (pauli (finCongr (by norm_num) i)).submatrix (finCongr (by norm_num))
      (finCongr (by norm_num)), (pauli_clifford.comp (finCongr _).injective).reindex _⟩
  | succ r ih =>
    obtain ⟨A, hA⟩ := ih
    let e1 : Fin (2 * (r + 1) + 3) ≃ Fin (2 * r + 3) ⊕ Fin 2 :=
      (finCongr (by ring)).trans finSumFinEquiv.symm
    let e2 : Fin (2 ^ (r + 1 + 1)) ≃ Fin (2 ^ (r + 1)) × Fin 2 :=
      (finCongr (by ring)).trans finProdFinEquiv.symm
    exact ⟨fun i => (cliffStep A (e1 i)).submatrix e2 e2, (hA.step.comp e1.injective).reindex e2⟩

/-- For `n ≥ 2`, `n` anticommuting involutions on `2^⌊n/2⌋` dimensions. -/
theorem exists_clifford_n {n : ℕ} (hn : 2 ≤ n) : ∃ A : Fin n → Matrix (Fin (2 ^ (n / 2)))
    (Fin (2 ^ (n / 2))) ℂ, IsClifford A := by
  obtain ⟨A, hA⟩ := exists_clifford (n / 2 - 1)
  have h1 : 2 ^ (n / 2) = 2 ^ (n / 2 - 1 + 1) := by congr 1; omega
  have h2 : n ≤ 2 * (n / 2 - 1) + 3 := by omega
  exact ⟨fun i => (A (Fin.castLE h2 i)).submatrix (finCongr h1) (finCongr h1),
    (hA.comp (Fin.castLE_injective h2)).reindex (finCongr h1)⟩

section Bound

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

omit [DecidableEq ι] in
theorem trace_mul_bloch_re (F : Matrix d d ℂ) (A : ι → Matrix d d ℂ) (v : ι → ℝ) :
    (F * bloch A v).trace.re = F.trace.re + ∑ i, v i * (F * A i).trace.re := by
  simp only [bloch, mul_add, Matrix.mul_one, Finset.mul_sum, Matrix.mul_smul, trace_add, trace_sum,
    trace_smul, Complex.add_re, Complex.re_sum, Complex.smul_re, smul_eq_mul]

/-- For positive semidefinite `F`, anticommuting involutions `Γ` and a real vector `v`,
`∑ j, v j Tr(F Γ_j) ≤ ‖v‖ Tr F`. -/
theorem trace_mul_sum_le {Γ : ι → Matrix d d ℂ} (hΓ : IsClifford Γ) {F : Matrix d d ℂ}
    (hF : F.PosSemidef) (v : ι → ℝ) :
    ∑ j, v j * (F * Γ j).trace.re ≤ √(∑ j, v j ^ 2) * F.trace.re := by
  have hS : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  by_cases hs : √(∑ j, v j ^ 2) = 0
  · have h0 : ∀ j, v j = 0 := by
      intro j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).mp
        ((Real.sqrt_eq_zero hS).mp hs) j (Finset.mem_univ _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    simp [h0]
  · have hs0 : 0 < √(∑ j, v j ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
    have hsq : √(∑ j, v j ^ 2) ^ 2 = ∑ j, v j ^ 2 := Real.sq_sqrt hS
    have h1 : (bloch Γ fun j => -v j / √(∑ j, v j ^ 2)).PosSemidef := by
      refine bloch_posSemidef hΓ (le_of_eq ?_)
      simp only [div_pow, neg_sq, ← Finset.sum_div, hsq]
      exact div_self fun h0 => hs (by rw [h0, Real.sqrt_zero])
    have h2 := trace_mul_nonneg hF h1
    rw [trace_mul_bloch_re] at h2
    have h3 : ∑ j, -v j / √(∑ j, v j ^ 2) * (F * Γ j).trace.re =
        -(∑ j, v j * (F * Γ j).trace.re) / √(∑ j, v j ^ 2) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h3, neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_iff₀ hs0] at h2
    linarith

end Bound

end C24
