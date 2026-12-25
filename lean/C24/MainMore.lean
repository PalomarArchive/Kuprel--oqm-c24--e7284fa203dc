module

public import C24.MoreAssembly

/-!
# OQM C24: Theorem 3.1 of Rødgaard's preprint and the thresholds for Conjecture 1

The statements are at the end of `C24.Defs` (re-exported by `C24.DefsMore`); this file proves one
theorem for each.

* `biasRegion : BiasRegion` is Theorem 3.1 of R. B. Rødgaard, "A counterexample to the pointwise
  decoding conjecture for quantum random access codes" (GitHub preprint of 15 December 2026,
  Section 3): for `n ≥ 5` and separate biases `0 < b i ≤ 1/2`, the simultaneous biases `t ≥ 0`
  that one word measurement can guarantee on every code are exactly those with
  `∑ i, (t i / b i)² ≤ 1`, also when only codes on `n - 1` qubits are considered. Sufficiency is
  Rødgaard's measurement `2^{-n-1}((1 + H_y)² + 1 - ∑ u_i² A_i²)` (`C24.MoreSuff`); necessity is his
  flagged code with `n` anticommuting involutions (`C24.MoreCode`, `C24.MoreConverse`).
* `conjectureThreshold : ConjectureThreshold`: Conjecture 1 of Lin and de Wolf holds at `(n, m, p)`
  when `2p - 1 ≤ 1/√n`, and fails for every `n ≥ 5` when `1/√n < 2p - 1 ≤ 1/2`, on `n - 1` qubits
  and more.
* `pointwiseConjecture_iff`: `PointwiseConjecture` of `C24.Defs` is `PointwiseConjectureAt` for all
  `n`, `m` and `p ≥ 1/2`.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace C24

/-- **Rødgaard's Theorem 3.1.** For `n ≥ 5` and separate biases `0 < b i ≤ 1/2`, the guaranteed
simultaneous biases are exactly `∑ i, (t i / b i)² ≤ 1`, also among codes on `n - 1` qubits. -/
theorem biasRegion : BiasRegion := fun n hn b _ hb ht =>
  have hb0 : ∀ i, 0 < b i := fun i => (hb i).1
  ⟨⟨fun hG => sum_le_of_guaranteedOn hn le_rfl hb ht (hG (n - 1)),
      fun hS _ => guaranteedOn_of_sum_le hb0 ht hS⟩,
    ⟨sum_le_of_guaranteedOn hn le_rfl hb ht, guaranteedOn_of_sum_le hb0 ht⟩⟩

/-- **Where Conjecture 1 holds and where it fails.** It holds when `2p - 1 ≤ 1/√n`, and for
`n ≥ 5` it fails when `1/√n < 2p - 1 ≤ 1/2`, on every number `m ≥ n - 1` of qubits. -/
theorem conjectureThreshold : ConjectureThreshold :=
  ⟨conjecture_holds, fun _ hn _ h1 h2 _ hm => conjecture_fails hn h1 h2 hm⟩

/-- Conjecture 1 is `PointwiseConjectureAt n m p` for all `n`, `m` and `p ≥ 1/2`. -/
theorem pointwiseConjecture_iff :
    PointwiseConjecture ↔ ∀ (n m : ℕ) (p : ℝ), 1 / 2 ≤ p → PointwiseConjectureAt n m p :=
  Iff.rfl

end C24
