module

public import C24.Code

/-!
# OQM C24: every measurement of the whole word makes a large error somewhere

For a measurement `Q` of a whole word let `F y` be the block of `Q y` on the Clifford summand. Add
up the errors at bit `j` of the two words special at `j`, for all `j`. The flags contribute `5/2`
whatever `Q` is, because the two words have the same flag and opposite bits. The Clifford summand
contributes `(1/8) ∑ y, (5 Tr (F y) - Tr (F y * H y))` with `H y = ∑ j, ± gam j`, and
`Tr (F y * H y) ≤ √5 Tr (F y)` because `H y / √5` combines the matrices `gam j` with a unit vector
(`signed_sum_le`). As `∑ y, Tr (F y) = 4`, the ten errors add up to at least `5 - √5/2`
(`ten_errors`), so one of them is at least a tenth of that, `1/2 - 1/(4√5)` (`converse`).
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace C24

open scoped MatrixOrder in
/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg {d : Type*} [Fintype d] [DecidableEq d] {A B : Matrix d d ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.le_def.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1

/-- The block of an operator on the Clifford summand. -/
def shared (M : Matrix Ix Ix ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  M.submatrix (fun i => Sum.inr (Sum.inl i)) fun i => Sum.inr (Sum.inl i)

theorem trace_mul_bloch (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (v : Fin 5 → ℝ) :
    (F * bloch gam v).trace.re = F.trace.re + ∑ i, v i * (F * gam i).trace.re := by
  simp only [bloch, mul_add, mul_one, Finset.mul_sum, Matrix.mul_smul, trace_add, trace_sum,
    trace_smul, Complex.add_re, Complex.re_sum, Complex.smul_re, smul_eq_mul]

/-- The probability that an effect `M` assigns to a state on the flag and the Clifford summand. -/
theorem trace_mul_op (M : Matrix Ix Ix ℂ) (a v : Fin 5 → ℝ) (b : ℝ) :
    (M * op a b v 0 0 0).trace.re = ∑ j, (M (Sum.inl j) (Sum.inl j)).re * a j +
      b * (shared M * bloch gam v).trace.re := by
  have h1 : (M.toBlocks₁₁ * diagonal fun j => (a j : ℂ)).trace.re =
      ∑ j, (M (Sum.inl j) (Sum.inl j)).re * a j := by
    simp [trace, toBlocks₁₁]
  have h2 : M.toBlocks₂₂.toBlocks₁₁ = shared M := rfl
  rw [op, trace_mul_fromBlocks, trace_mul_fromBlocks, trace_mul_fromBlocks, Complex.add_re, h1, h2]
  simp

/-- For positive semidefinite `F` and any signs, `∑ j, ± Tr (F * gam j)` is at most `√5 Tr F`. -/
theorem signed_sum_le {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hF : F.PosSemidef)
    (y : Fin 5 → Bool) : ∑ j, sgn (y j) * (F * gam j).trace.re ≤ √5 * F.trace.re := by
  have h5 : (0 : ℝ) < √5 := by positivity
  have h1 : (bloch gam fun j => -sgn (y j) / √5).PosSemidef := by
    refine bloch_posSemidef gam_clifford (le_of_eq ?_)
    simp [div_pow]
  have h2 := trace_mul_nonneg hF h1
  have h3 : ∑ j, -sgn (y j) / √5 * (F * gam j).trace.re =
      -(∑ j, sgn (y j) * (F * gam j).trace.re) / √5 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [trace_mul_bloch, h3, neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_iff₀ h5] at h2
  linarith

section Bound

variable {Q : (Fin 5 → Bool) → Matrix Ix Ix ℂ}

/-- The two errors at bit `j` of the words special at `j`, added up. -/
theorem two_errors (Q : (Fin 5 → Bool) → Matrix Ix Ix ℂ) (j : Fin 5) :
    ∑ s, bitError Q code (special j s) j =
      ∑ y, ((Q y (Sum.inl j) (Sum.inl j)).re / 2 + ((shared (Q y)).trace.re -
        sgn (y j) * (shared (Q y) * gam j).trace.re) / 8) := by
  simp only [bitError]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : ∀ s, (Q y * code (special j s)).trace.re = (Q y (Sum.inl j) (Sum.inl j)).re / 2 +
      ((shared (Q y)).trace.re + sgn s * (shared (Q y) * gam j).trace.re) / 8 := by
    intro s
    rw [code_of_some (flag_special j s), trace_mul_op, trace_mul_bloch]
    simp [Pi.single_apply]
    ring
  have h2 : ∀ (b : Bool) (g : Bool → ℝ), ∑ s, (if b ≠ s then g s else 0) = g (!b) := by
    intro b g
    cases b <;> simp
  simp only [special_self]
  rw [h2 (y j) fun s => (Q y * code (special j s)).trace.re, h1, sgn_not]
  ring

/-- **The converse.** The ten errors at bit `j` of the two words special at `j` add up to at least
`5 - √5/2`. -/
theorem ten_errors (hQ : IsPOVM Q) :
    5 - √5 / 2 ≤ ∑ j, ∑ s, bitError Q code (special j s) j := by
  have h1 : ∀ j, ∑ y, (Q y (Sum.inl j) (Sum.inl j)).re = 1 := by
    intro j
    have h := congrFun (congrFun hQ.sum_eq_one (Sum.inl j)) (Sum.inl j)
    rw [Matrix.sum_apply, one_apply_eq] at h
    rw [← Complex.re_sum, h, Complex.one_re]
  have h2 : ∑ y, (shared (Q y)).trace.re = 4 := by
    have h : ∑ y, shared (Q y) = 1 := by
      have h := congrArg shared hQ.sum_eq_one
      rw [show shared 1 = 1 from submatrix_one _ (Sum.inr_injective.comp Sum.inl_injective)] at h
      rw [← h]
      ext i k
      simp [shared, Matrix.sum_apply]
    rw [← Complex.re_sum, ← trace_sum, h, trace_one]
    norm_num
  have h3 : ∀ y, √5 * (shared (Q y)).trace.re ≥
      ∑ j, sgn (y j) * (shared (Q y) * gam j).trace.re := fun y =>
    signed_sum_le ((hQ.posSemidef y).submatrix _) y
  calc 5 - √5 / 2 = ∑ y, (∑ j, (Q y (Sum.inl j) (Sum.inl j)).re / 2 +
        (5 * (shared (Q y)).trace.re - √5 * (shared (Q y)).trace.re) / 8) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        simp only [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
        simp
        ring
    _ ≤ ∑ y, ∑ j, ((Q y (Sum.inl j) (Sum.inl j)).re / 2 + ((shared (Q y)).trace.re -
        sgn (y j) * (shared (Q y) * gam j).trace.re) / 8) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_div _ _ (8 : ℝ), Finset.sum_sub_distrib]
        have := h3 y
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        linarith
    _ = ∑ j, ∑ s, bitError Q code (special j s) j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (two_errors Q j).symm

/-- The bound is a tenth of `5 - √5/2`. -/
theorem bound_eq : 1 / 2 - 1 / (4 * √5) = (5 - √5 / 2) / 10 := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h0 : √5 ≠ 0 := by positivity
  field_simp
  linarith

/-- Every measurement of the whole word errs with probability at least `1/2 - 1/(4√5)` at some bit
of some word. -/
theorem converse (hQ : IsPOVM Q) : ∃ x i, 1 / 2 - 1 / (4 * √5) ≤ bitError Q code x i := by
  by_contra! h
  have h1 : ∑ j, ∑ s, bitError Q code (special j s) j <
      ∑ _j : Fin 5, ∑ _s : Bool, (1 / 2 - 1 / (4 * √5)) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => h _ _
  have h2 := ten_errors hQ
  rw [bound_eq] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul] at h1
  push_cast at h1
  linarith

end Bound

end C24
