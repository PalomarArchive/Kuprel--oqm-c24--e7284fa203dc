module

public import C24.MoreSigns

/-!
# OQM C24: sufficiency in Theorem 3.1, one word measurement with prescribed marginals

Let `M i` be the individual tests of a code, `A i = M i false - M i true` their observables, and
`u` a real vector with `∑ i, u i ^ 2 ≤ 1`. Rødgaard's word measurement is
`Q_y = 2^{-n-1} ((1 + H_y)ᴴ (1 + H_y) + 1 - ∑ i, u_i² A_i²)` with `H_y = ∑ i, u_i y_i A_i`
(`joint`). This file proves:

* `one_sub_obs_sq`: `1 - A²` is positive semidefinite, being `4 (P T P + T P T)` for `P = M false`,
  `T = M true`; so `joint` is positive semidefinite (`joint_posSemidef`);
* `sum_smul_joint`: any weighted sum of the operators `joint`, written through sums of signs;
  with the sums of `C24.MoreSigns`, the operators add up to one (`joint_isPOVM`) and the signed
  sum at bit `j` is `u_j A_j` (`sum_sgn_smul_joint`);
* `joint_bias`: hence the bias of `joint` at bit `i` of `x` is `u i` times the signed bias of the
  individual test `M i` on `x`.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace C24

variable {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]

/-- For a two-outcome measurement `M`, the operator `1 - A²` with `A = M false - M true` is
positive semidefinite. -/
theorem one_sub_obs_sq {M : Bool → Matrix d d ℂ} (hM : IsPOVM M) :
    (1 - (M false - M true) * (M false - M true)).PosSemidef := by
  have hsum : M true + M false = 1 := by simpa [Fintype.sum_bool] using hM.sum_eq_one
  have hT : M true = 1 - M false := by rw [← hsum]; abel
  have hS : ((M false)ᴴ * M true * M false + (M true)ᴴ * M false * M true).PosSemidef :=
    ((hM.posSemidef true).conjTranspose_mul_mul_same _).add
      ((hM.posSemidef false).conjTranspose_mul_mul_same _)
  have h1 : 1 - (M false - M true) * (M false - M true) =
      ((M false)ᴴ * M true * M false + (M true)ᴴ * M false * M true) +
      ((M false)ᴴ * M true * M false + (M true)ᴴ * M false * M true) +
      ((M false)ᴴ * M true * M false + (M true)ᴴ * M false * M true) +
      ((M false)ᴴ * M true * M false + (M true)ᴴ * M false * M true) := by
    rw [(hM.posSemidef false).isHermitian.eq, (hM.posSemidef true).isHermitian.eq, hT]
    noncomm_ring
  rw [h1]
  exact ((hS.add hS).add hS).add hS

/-- The combination `H_y = ∑ i, u_i y_i A_i` (with signs `y_i = sgn (y i)`). -/
def signedSum (A : Fin n → Matrix d d ℂ) (u : Fin n → ℝ) (y : Fin n → Bool) : Matrix d d ℂ :=
  ∑ i, (u i * sgn (y i)) • A i

/-- The operator `∑ i, u_i² A_i²`. -/
def squares (A : Fin n → Matrix d d ℂ) (u : Fin n → ℝ) : Matrix d d ℂ :=
  ∑ i, (u i ^ 2) • (A i * A i)

/-- Rødgaard's word measurement `Q_y = 2^{-n-1} ((1 + H_y)ᴴ (1 + H_y) + 1 - ∑ i, u_i² A_i²)`. -/
def joint (A : Fin n → Matrix d d ℂ) (u : Fin n → ℝ) (y : Fin n → Bool) : Matrix d d ℂ :=
  ((2 : ℝ) ^ (n + 1))⁻¹ • ((1 + signedSum A u y)ᴴ * (1 + signedSum A u y) + (1 - squares A u))

/-- Each `joint A u y` is positive semidefinite when `1 - A_i²` is and `∑ i, u_i² ≤ 1`. -/
theorem joint_posSemidef {A : Fin n → Matrix d d ℂ} (hA : ∀ i, (1 - A i * A i).PosSemidef)
    {u : Fin n → ℝ} (hu : ∑ i, u i ^ 2 ≤ 1) (y : Fin n → Bool) : (joint A u y).PosSemidef := by
  have h1 : 1 - squares A u = (1 - ∑ i, u i ^ 2) • (1 : Matrix d d ℂ) +
      ∑ i, (u i ^ 2) • (1 - A i * A i) := by
    simp only [squares, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
    abel
  have h2 : (1 - squares A u).PosSemidef := by
    rw [h1]
    exact (PosSemidef.one.smul (sub_nonneg.mpr hu)).add
      (posSemidef_sum _ fun i _ => (hA i).smul (sq_nonneg _))
  exact ((posSemidef_conjTranspose_mul_self _).add h2).smul (by positivity)

omit [Fintype d] [DecidableEq d] in
theorem signedSum_isHermitian {A : Fin n → Matrix d d ℂ} (hA : ∀ i, (A i).IsHermitian)
    (u : Fin n → ℝ) (y : Fin n → Bool) : (signedSum A u y).IsHermitian := by
  rw [IsHermitian, signedSum, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [conjTranspose_smul, (hA i).eq, star_trivial]

/-- `joint` without the adjoint: `2^{-n-1} (2 + 2 H_y + H_y² - ∑ i, u_i² A_i²)`. -/
theorem joint_eq {A : Fin n → Matrix d d ℂ} (hA : ∀ i, (A i).IsHermitian) (u : Fin n → ℝ)
    (y : Fin n → Bool) : joint A u y = ((2 : ℝ) ^ (n + 1))⁻¹ •
      ((2 : ℝ) • (1 - squares A u) + (2 : ℝ) • signedSum A u y +
        signedSum A u y * signedSum A u y + squares A u) := by
  rw [joint, conjTranspose_add, conjTranspose_one, (signedSum_isHermitian hA u y).eq, add_mul,
    mul_add, mul_add, one_mul, mul_one, one_mul]
  congr 1
  module

theorem signedSum_mul (A : Fin n → Matrix d d ℂ) (u : Fin n → ℝ) (y : Fin n → Bool) :
    signedSum A u y * signedSum A u y =
      ∑ i, ∑ k, (u i * u k * (sgn (y i) * sgn (y k))) • (A i * A k) := by
  rw [signedSum, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring_nf

omit [Fintype d] [DecidableEq d] in
theorem sum_smul_signedSum (A : Fin n → Matrix d d ℂ) (u : Fin n → ℝ)
    (w : (Fin n → Bool) → ℝ) :
    ∑ y, w y • signedSum A u y = ∑ i, (u i * ∑ y, w y * sgn (y i)) • A i := by
  simp only [signedSum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

theorem sum_smul_signedSum_mul (A : Fin n → Matrix d d ℂ) (u : Fin n → ℝ)
    (w : (Fin n → Bool) → ℝ) : ∑ y, w y • (signedSum A u y * signedSum A u y) =
      ∑ i, ∑ k, (u i * u k * ∑ y, w y * (sgn (y i) * sgn (y k))) • (A i * A k) := by
  simp only [signedSum_mul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

/-- A weighted sum of the operators `joint`, in terms of sums of signs. -/
theorem sum_smul_joint {A : Fin n → Matrix d d ℂ} (hA : ∀ i, (A i).IsHermitian) (u : Fin n → ℝ)
    (w : (Fin n → Bool) → ℝ) : ∑ y, w y • joint A u y = ((2 : ℝ) ^ (n + 1))⁻¹ •
      ((∑ y, w y) • ((2 : ℝ) • (1 - squares A u) + squares A u) +
        (2 : ℝ) • ∑ i, (u i * ∑ y, w y * sgn (y i)) • A i +
        ∑ i, ∑ k, (u i * u k * ∑ y, w y * (sgn (y i) * sgn (y k))) • (A i * A k)) := by
  simp only [joint_eq hA, smul_comm (w _) ((2 : ℝ) ^ (n + 1))⁻¹, ← Finset.smul_sum]
  congr 1
  rw [← sum_smul_signedSum, ← sum_smul_signedSum_mul]
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.smul_sum]
  simp only [smul_comm (w _) (2 : ℝ)]
  module

/-- Rødgaard's word measurement is a measurement. -/
theorem joint_isPOVM {A : Fin n → Matrix d d ℂ} (hA : ∀ i, (A i).IsHermitian)
    (hA1 : ∀ i, (1 - A i * A i).PosSemidef) {u : Fin n → ℝ} (hu : ∑ i, u i ^ 2 ≤ 1) :
    IsPOVM (joint A u) where
  posSemidef := joint_posSemidef hA1 hu
  sum_eq_one := by
    have h := sum_smul_joint hA u fun _ => 1
    simp only [one_smul, one_mul, sum_sgn_n, mul_zero, zero_smul, Finset.sum_const_zero,
      smul_zero, add_zero, sum_sgn_mul_sgn_n, mul_ite, ite_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at h
    have h1 : ∑ _y : Fin n → Bool, (1 : ℝ) = 2 ^ n := by simp
    have h2 : ∑ i, (u i * u i * 2 ^ n) • (A i * A i) = (2 ^ n : ℝ) • squares A u := by
      simp only [squares, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun i _ => by ring_nf
    rw [h, h1, h2]
    have h3 : (2 ^ n : ℝ) • ((2 : ℝ) • (1 - squares A u) + squares A u) +
        (2 ^ n : ℝ) • squares A u = ((2 : ℝ) ^ (n + 1)) • (1 : Matrix d d ℂ) := by
      rw [pow_succ]
      module
    rw [h3, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- The signed sum of Rødgaard's word measurement at bit `j` is `u_j A_j`. -/
theorem sum_sgn_smul_joint {A : Fin n → Matrix d d ℂ} (hA : ∀ i, (A i).IsHermitian)
    (u : Fin n → ℝ) (j : Fin n) : ∑ y, sgn (y j) • joint A u y = u j • A j := by
  have h3 : ∀ i k, ∑ y : Fin n → Bool, sgn (y j) * (sgn (y i) * sgn (y k)) = 0 := fun i k => by
    simp only [← mul_assoc, sum_sgn_mul_sgn_mul_sgn_n]
  rw [sum_smul_joint hA u]
  simp only [sum_sgn_n, zero_smul, zero_add, h3, mul_zero, Finset.sum_const_zero, add_zero,
    sum_sgn_mul_sgn_n, mul_ite, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [smul_smul]
  congr 1
  rw [pow_succ]
  field_simp

/-- **The bias of Rødgaard's word measurement.** At bit `i` of `x` it is `u i` times the signed bias
of the individual test `M i`, where `A i = M i false - M i true`. -/
theorem joint_bias {ρ : (Fin n → Bool) → Matrix d d ℂ} (hρ : ∀ x, (ρ x).trace = 1)
    {M : Fin n → Bool → Matrix d d ℂ} (hM : ∀ i, IsPOVM (M i)) {u : Fin n → ℝ}
    (hu : ∑ i, u i ^ 2 ≤ 1) (x : Fin n → Bool) (i : Fin n) :
    bias (joint (fun i => M i false - M i true) u) ρ x i =
      u i * ((M i (x i) * ρ x).trace.re - (M i (!x i) * ρ x).trace.re) := by
  have hA : ∀ i, (M i false - M i true).IsHermitian := fun i =>
    ((hM i).posSemidef false).isHermitian.sub ((hM i).posSemidef true).isHermitian
  have hQ := joint_isPOVM hA (fun i => one_sub_obs_sq (hM i)) hu
  rw [bias_eq_sum hQ.sum_eq_one (hρ x), signedBias_eq]
  have h1 : ∑ y, sgn (x i) * sgn (y i) *
      (joint (fun i => M i false - M i true) u y * ρ x).trace.re = sgn (x i) *
      ((∑ y, sgn (y i) • joint (fun i => M i false - M i true) u y) * ρ x).trace.re := by
    simp only [Finset.sum_mul, trace_sum, Complex.re_sum, smul_mul_assoc, trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul, Finset.mul_sum, mul_assoc]
  rw [h1, sum_sgn_smul_joint hA, smul_mul_assoc, trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul]
  ring

/-- **Sufficiency in Theorem 3.1.** For a code with individual tests `M i` and any vector `u` with
`∑ i, u i ^ 2 ≤ 1`, one word measurement has, at every bit `i` of every word `x`, the bias `u i`
times the signed bias of `M i` on `x`. -/
theorem sufficiency {ρ : (Fin n → Bool) → Matrix d d ℂ} (hρ : ∀ x, (ρ x).trace = 1)
    {M : Fin n → Bool → Matrix d d ℂ} (hM : ∀ i, IsPOVM (M i)) {u : Fin n → ℝ}
    (hu : ∑ i, u i ^ 2 ≤ 1) : ∃ Q : (Fin n → Bool) → Matrix d d ℂ, IsPOVM Q ∧ ∀ x i,
      bias Q ρ x i = u i * ((M i (x i) * ρ x).trace.re - (M i (!x i) * ρ x).trace.re) :=
  ⟨_, joint_isPOVM (fun i => ((hM i).posSemidef false).isHermitian.sub
    ((hM i).posSemidef true).isHermitian) (fun i => one_sub_obs_sq (hM i)) hu,
    joint_bias hρ hM hu⟩

end C24
