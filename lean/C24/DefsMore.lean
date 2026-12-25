module

public import C24.Defs

/-!
# OQM C24: the further results of Rødgaard's preprint (the statements)

`C24.Defs` states Theorem 2.1 of R. B. Rødgaard, "A counterexample to the pointwise decoding
conjecture for quantum random access codes" (GitHub preprint of 15 December 2026, submitted to the
Open Quantum Problems catalogue in its issue #175), and Conjecture 1 of H.-H. Lin and R. de Wolf.
This file states the rest of what the preprint proves and what the catalogue entry derives from it.

* `BiasRegion` is Theorem 3.1 of the preprint (Section 3, page 3): for `n ≥ 5` and separate biases
  `0 < b i ≤ 1/2`, a vector `t ≥ 0` of simultaneous biases is guaranteed exactly when
  `∑ i, (t i / b i)² ≤ 1`, also when only codes on `n - 1` qubits are considered.
* `ConjectureThreshold` is the consequence recorded by the catalogue entry: Conjecture 1 holds at
  `(n, m, p)` when `2p - 1 ≤ 1/√n`, and fails for every `n ≥ 5` when `1/√n < 2p - 1 ≤ 1/2`.

The preprint writes bits as signs `±1`; here, as in `C24.Defs`, a bit is a `Bool`, and the signed
bias of a two-outcome test `M` on the word `x` is `tr(M_{x_i} ρ_x) - tr(M_{¬x_i} ρ_x)`, the
probability of the right answer minus that of the wrong one. The proofs are in `C24.MainMore`.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace C24

/-- The bias `b_{xi}(Q) = 1 - 2 L_{xi}(Q)` of the word measurement `Q` at bit `i` of the word `x`,
where `L_{xi}(Q) = bitError Q ρ x i` is the probability of getting that bit wrong (Rødgaard,
Section 1: "Its error and bias are `L_{xi}(Q) = ∑_{y : y_i ≠ x_i} tr(Q_y ρ_x)`,
`b_{xi}(Q) = 1 - 2 L_{xi}(Q)`"). -/
def bias {n : ℕ} {d : Type*} [Fintype d] (Q ρ : (Fin n → Bool) → Matrix d d ℂ)
    (x : Fin n → Bool) (i : Fin n) : ℝ :=
  1 - 2 * bitError Q ρ x i

/-- `ρ` encodes each word `x` of `n` bits in a density operator `ρ x` on `m` qubits, and for each
`i` an individual test, a two-outcome measurement `M`, has signed bias at least `b i` on every word:
`tr(M_{x_i} ρ_x) - tr(M_{¬x_i} ρ_x) ≥ b i` (Rødgaard, Section 3: "suppose the individual tests
have signed bias at least `b_i` everywhere"). -/
structure HasSeparateBiases (n m : ℕ) (b : Fin n → ℝ)
    (ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ) : Prop where
  density : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1
  decodable : ∀ i, ∃ M : Bool → Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
    IsPOVM M ∧ ∀ x, b i ≤ (M (x i) * ρ x).trace.re - (M (!x i) * ρ x).trace.re

/-- Among codes on `m` qubits, the simultaneous biases `t` are guaranteed for the separate biases
`b`: every code on `m` qubits with separate biases `b` has one word measurement `Q` whose bias at
bit `i` is at least `t i` on every word. -/
def GuaranteedOn (n m : ℕ) (b t : Fin n → ℝ) : Prop :=
  ∀ ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ, HasSeparateBiases n m b ρ →
    ∃ Q : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ, IsPOVM Q ∧
      ∀ x i, t i ≤ bias Q ρ x i

/-- The simultaneous biases `t` are guaranteed for the separate biases `b` (Rødgaard, Section 3:
"Call `(t_i)`, `t_i ≥ 0`, guaranteed if every such code has one word measurement with biases at
least `t_i` for all inputs in coordinate `i`"): this holds for codes on any number of qubits. -/
def Guaranteed (n : ℕ) (b t : Fin n → ℝ) : Prop :=
  ∀ m, GuaranteedOn n m b t

/-- **Rødgaard's Theorem 3.1** (Section 3, page 3). "For `0 < b_i ≤ 1/2` [...] For `n ≥ 5` the
guaranteed region is exactly `∑_i (t_i/b_i)² ≤ 1`. It is unchanged if the quantifier over codes is
restricted to encodings in `n - 1` qubits." -/
def BiasRegion : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ b t : Fin n → ℝ, (∀ i, 0 < b i ∧ b i ≤ 1 / 2) → (∀ i, 0 ≤ t i) →
    (Guaranteed n b t ↔ ∑ i, (t i / b i) ^ 2 ≤ 1) ∧
    (GuaranteedOn n (n - 1) b t ↔ ∑ i, (t i / b i) ^ 2 ≤ 1)

/-- Conjecture 1 of Lin and de Wolf at fixed `n`, `m` and `p`: every `(n, m, p)` code has a single
word measurement whose error is at most `2p(1-p)` at every bit of every word. `PointwiseConjecture`
of `C24.Defs` is this statement for all `n`, `m` and all `p ≥ 1/2`
(`C24.pointwiseConjecture_iff`). -/
def PointwiseConjectureAt (n m : ℕ) (p : ℝ) : Prop :=
  ∀ ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ, IsQRAC n m p ρ →
    ∃ Q : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
      IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ 2 * p * (1 - p)

/-- **Where Conjecture 1 holds and where it fails**, as the catalogue entry derives from Theorem 3.1
("In particular the conjecture holds whenever `2p - 1 ≤ 1/√n`, and fails for every `n ≥ 5` when
`1/√n < 2p - 1 ≤ 1/2`"; the target error `2p(1-p)` is the bias `(2p-1)²`, Rødgaard, Section 1).
The first part is stated for every `n` (the proof does not use `n ≥ 5`); in the second the failing
codes live on `n - 1` qubits, and on any larger number of qubits. -/
def ConjectureThreshold : Prop :=
  (∀ (n m : ℕ) (p : ℝ), 1 / 2 ≤ p → 2 * p - 1 ≤ 1 / √n → PointwiseConjectureAt n m p) ∧
  (∀ n : ℕ, 5 ≤ n → ∀ p : ℝ, 1 / √n < 2 * p - 1 → 2 * p - 1 ≤ 1 / 2 →
    ∀ m, n - 1 ≤ m → ¬ PointwiseConjectureAt n m p)

end C24
