module

public import C24.MoreConverse
public import C24.MoreSuff

/-!
# OQM C24: the two directions of Theorem 3.1, and the thresholds for Conjecture 1

* `guaranteedOn_of_sum_le` (sufficiency): if `∑ i, (t i / b i)² ≤ 1`, every code on any number of
  qubits with separate biases `b` has a word measurement with biases `t`: Rødgaard's measurement
  with `u_i = t_i / b_i` (`C24.sufficiency`).
* `necessity`: for `n ≥ 5`, `0 < b i ≤ 1/2` and every `m ≥ n - 1`, the flagged code of
  `C24.MoreCode`, moved to `m` qubits, has separate biases `b`, and every word measurement with
  biases `t ≥ 0` on it has `∑ i, (t i / b i)² ≤ 1`. The code needs
  `n + 2^⌊n/2⌋ + 2^⌈n/3⌉ ≤ 2^(n-1)` dimensions (`card_le`).
* `conjecture_holds`, `conjecture_fails`: the two halves of `ConjectureThreshold`, with separate
  biases `2p - 1` and target biases `(2p - 1)²`, which is the error `2p(1-p)`.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace C24

/-- The dimension count of the flagged code: `n + 2^⌊n/2⌋ + 2^⌈n/3⌉ ≤ 2^(n-1)` for `n ≥ 5`. -/
theorem card_le {n : ℕ} (hn : 5 ≤ n) : n + (2 ^ (n / 2) + 2 ^ ((n + 2) / 3)) ≤ 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have h1 : 2 ^ ((k + 5) / 2) ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ ((k + 5 + 2) / 3) ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : k < 2 ^ k := Nat.lt_two_pow_self
  have h4 : k + 5 - 1 = k + 4 := by omega
  rw [h4]
  have h5 : 2 ^ (k + 4) = 2 ^ k * 16 := by rw [pow_add]; norm_num
  have h6 : 2 ^ (k + 2) = 2 ^ k * 4 := by rw [pow_add]; norm_num
  omega

/-- **Sufficiency in Theorem 3.1.** -/
theorem guaranteedOn_of_sum_le {n m : ℕ} {b t : Fin n → ℝ} (hb : ∀ i, 0 < b i)
    (ht : ∀ i, 0 ≤ t i) (hS : ∑ i, (t i / b i) ^ 2 ≤ 1) : GuaranteedOn n m b t := by
  intro ρ hρ
  choose M hM hMb using hρ.decodable
  obtain ⟨Q, hQ, hbias⟩ := sufficiency (fun x => (hρ.density x).2) hM hS
  refine ⟨Q, hQ, fun x i => ?_⟩
  rw [hbias]
  calc t i = t i / b i * b i := by field_simp [(hb i).ne']
    _ ≤ t i / b i * ((M i (x i) * ρ x).trace.re - (M i (!x i) * ρ x).trace.re) :=
        mul_le_mul_of_nonneg_left (hMb i x) (div_nonneg (ht i) (hb i).le)

/-- **Necessity in Theorem 3.1**, on any number `m ≥ n - 1` of qubits. -/
theorem necessity {n : ℕ} (hn : 5 ≤ n) {b : Fin n → ℝ} (hb : ∀ i, 0 < b i ∧ b i ≤ 1 / 2)
    {m : ℕ} (hm : n - 1 ≤ m) :
    ∃ ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ, HasSeparateBiases n m b ρ ∧
      ∀ Q : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ, IsPOVM Q →
        ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → (∀ x i, t i ≤ bias Q ρ x i) →
          ∑ i, (t i / b i) ^ 2 ≤ 1 := by
  obtain ⟨Γ, hΓ⟩ := exists_clifford_n (n := n) (by omega)
  have hD : 0 < 2 ^ (n / 2) := by positivity
  have hg : n ≤ 3 * ((n + 2) / 3) := by omega
  have hcard : Fintype.card (IxN n (2 ^ (n / 2)) ((n + 2) / 3)) ≤
      Fintype.card (Fin m → Bool) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    exact (card_le hn).trans (Nat.pow_le_pow_right (by norm_num) hm)
  obtain ⟨ρ, hd, htest, hQ⟩ := embed hcard b (codeN b Γ ((n + 2) / 3))
    (codeN_density hb hΓ hD) fun i =>
      ⟨testN Γ hg i, testN_isPOVM hΓ hg i, testN_bias (by omega) hb hΓ hD hg i⟩
  refine ⟨ρ, ⟨hd, htest⟩, fun Q' hQ' t ht hQt => ?_⟩
  obtain ⟨Q, hQ, heq⟩ := hQ Q' hQ'
  exact converseN (by omega) (fun i => (hb i).1) hΓ hD hQ ht fun x i => by
    rw [bias, ← heq]
    exact hQt x i

/-- **Necessity in Theorem 3.1.** -/
theorem sum_le_of_guaranteedOn {n m : ℕ} (hn : 5 ≤ n) (hm : n - 1 ≤ m) {b t : Fin n → ℝ}
    (hb : ∀ i, 0 < b i ∧ b i ≤ 1 / 2) (ht : ∀ i, 0 ≤ t i) (hG : GuaranteedOn n m b t) :
    ∑ i, (t i / b i) ^ 2 ≤ 1 := by
  obtain ⟨ρ, hρ, hconv⟩ := necessity hn hb hm
  obtain ⟨Q, hQ, hQt⟩ := hG ρ hρ
  exact hconv Q hQ t ht hQt

/-- The success probabilities of the two answers of a test add up to one. -/
theorem success_add {d : Type*} [Fintype d] [DecidableEq d] {M : Bool → Matrix d d ℂ}
    (hM : IsPOVM M) {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) (c : Bool) :
    (M c * ρ).trace.re + (M (!c) * ρ).trace.re = 1 := by
  have h := sum_trace_mul hM.sum_eq_one hρ
  rw [Fintype.sum_bool] at h
  cases c <;> simp only [Bool.not_false, Bool.not_true] <;> linarith

/-- `n (2p-1)² ≤ 1` when `0 ≤ 2p - 1 ≤ 1/√n`. -/
theorem card_mul_sq_le {n : ℕ} {β : ℝ} (h0 : 0 ≤ β) (h : β ≤ 1 / √n) : n * β ^ 2 ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  · have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have h1 : β * √n ≤ 1 := by rwa [le_div_iff₀ hs] at h
    have h2 : (β * √n) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg h0 hs.le]
    rw [mul_pow, hsq] at h2
    linarith

/-- `1 < n (2p-1)²` when `1/√n < 2p - 1`. -/
theorem one_lt_card_mul_sq {n : ℕ} (hn : 0 < n) {β : ℝ} (h : 1 / √n < β) : 1 < n * β ^ 2 := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have h1 : 1 < β * √n := by rwa [div_lt_iff₀ hs] at h
  have h2 : 1 < (β * √n) ^ 2 := by nlinarith
  rw [mul_pow, hsq] at h2
  linarith

/-- **Conjecture 1 holds when `2p - 1 ≤ 1/√n`.** -/
theorem conjecture_holds (n m : ℕ) (p : ℝ) (hp : 1 / 2 ≤ p) (h : 2 * p - 1 ≤ 1 / √n) :
    PointwiseConjectureAt n m p := by
  intro ρ hρ
  choose M hM hMp using hρ.decodable
  have hu : ∑ _i : Fin n, (2 * p - 1) ^ 2 ≤ 1 := by
    simpa using card_mul_sq_le (by linarith) h
  obtain ⟨Q, hQ, hbias⟩ := sufficiency (fun x => (hρ.density x).2) hM hu
  refine ⟨Q, hQ, fun x i => ?_⟩
  have h1 := hbias x i
  have h2 := success_add (hM i) (hρ.density x).2 (x i)
  have h3 := hMp i x
  have h4 : (2 * p - 1) * (2 * p - 1) ≤ (2 * p - 1) *
      ((M i (x i) * ρ x).trace.re - (M i (!x i) * ρ x).trace.re) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [bias] at h1
  nlinarith

/-- **Conjecture 1 fails when `1/√n < 2p - 1 ≤ 1/2` and `n ≥ 5`**, on `m ≥ n - 1` qubits. -/
theorem conjecture_fails {n : ℕ} (hn : 5 ≤ n) {p : ℝ} (h1 : 1 / √n < 2 * p - 1)
    (h2 : 2 * p - 1 ≤ 1 / 2) {m : ℕ} (hm : n - 1 ≤ m) : ¬ PointwiseConjectureAt n m p := by
  intro hc
  have hβ : 0 < 2 * p - 1 := lt_of_le_of_lt (by positivity) h1
  obtain ⟨ρ, hρ, hconv⟩ := necessity hn (b := fun _ => 2 * p - 1) (fun _ => ⟨hβ, h2⟩) hm
  have hq : IsQRAC n m p ρ := by
    refine ⟨hρ.density, fun i => ?_⟩
    obtain ⟨M, hM, hMb⟩ := hρ.decodable i
    refine ⟨M, hM, fun x => ?_⟩
    have h3 := hMb x
    have h4 := success_add hM (hρ.density x).2 (x i)
    linarith
  obtain ⟨Q, hQ, hQe⟩ := hc ρ hq
  have h5 := hconv Q hQ (fun _ => (2 * p - 1) ^ 2) (fun _ => sq_nonneg _) fun x i => by
    have := hQe x i
    rw [bias]
    nlinarith
  have h6 : (2 * p - 1) ^ 2 / (2 * p - 1) = 2 * p - 1 := by
    rw [sq, mul_div_assoc, div_self hβ.ne', mul_one]
  rw [h6, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  have h7 := one_lt_card_mul_sq (by omega) h1
  linarith

end C24
