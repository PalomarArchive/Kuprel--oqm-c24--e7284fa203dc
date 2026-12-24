# C24 · The pointwise decoding conjecture for quantum random access codes is false, proved in Lean

**Status: proved in Lean 4.37.1 with Mathlib v4.37.1, using Lean's module system.** The proof is in
seven modules of about 1,100 lines in [lean/C24](lean/C24), with the statement file
[Challenge.lean](lean/Challenge.lean) and [Solution.lean](lean/Solution.lean) beside them. There is
no `sorry` outside Challenge.lean, no added axiom and no `native_decide`. The two compared theorems,
and 16 results they rest on, depend only on `propext`, `Classical.choice` and `Quot.sound`
([output/axioms.txt](output/axioms.txt)). The mathematics is not new: it is Theorem 2.1 of
R. B. Rødgaard's preprint of 15 December 2026. This repository adds a machine-checked proof of it.

## The question

An *(n, m, p) quantum random access code* assigns to each word x ∈ {0,1}ⁿ a density operator ρ_x
on m qubits such that, for each position i, some two-outcome measurement recovers the bit x_i with
probability at least p on every word (Definition 1 of Lin and de Wolf). H.-H. Lin and R. de Wolf
("Getting almost all the bits from a quantum random access code", arXiv:2506.01903) proved that one
measurement of the whole word, with outcomes y ∈ {0,1}ⁿ, has expected Hamming distance at most
2p(1−p)n from x, for every x (their Theorem 3). Their Conjecture 1 asks for the same bound bit by
bit: for every such code, a single measurement {Q_y} with

> ∑_{y : y_i ≠ x_i} Tr(Q_y ρ_x) ≤ 2p(1−p) for every word x and every position i.

The Open Quantum Problems catalogue lists this question as entry
[C24](https://openquantumproblems.com/p/C24), "Pointwise decoding of every bit of a quantum random
access code", with Rødgaard's preprint as a claimed solution (submitted in the catalogue's GitHub
issue #175 on 21 December 2026).

## The result

Both theorems are stated with `sorry` in [Challenge.lean](lean/Challenge.lean), which imports only
Mathlib, and proved in [C24/Main.lean](lean/C24/Main.lean), which Solution.lean imports:

```lean
theorem C24.fiveBitCode : C24.FiveBitCode
theorem C24.pointwiseConjecture_false : ¬ C24.PointwiseConjecture
```

* `fiveBitCode` is Rødgaard's Theorem 2.1. There is a (5, 4, 3/4) code, five bits in four qubits,
  such that
  * every measurement of the whole word errs with probability at least 1/2 − 1/(4√5) ≈ 0.38820 at
    some bit of some word;
  * some measurement of the whole word errs with probability at most 1/2 − 1/(4√5) at every bit of
    every word;
  * 3/8 = 2 · (3/4) · (1 − 3/4) < 1/2 − 1/(4√5).

  So the least possible worst-case bit error on this code is exactly 1/2 − 1/(4√5), more than the
  3/8 that the conjecture asks for.
* `pointwiseConjecture_false`: Conjecture 1 of Lin and de Wolf is false. It fails at n = 5, m = 4,
  p = 3/4.

The definitions, quoted from Challenge.lean (inside `namespace C24`, with `open Matrix` and
`open scoped ComplexOrder`; they are copied without change from
[C24/Defs.lean](lean/C24/Defs.lean)):

```lean
/-- A measurement (POVM) with outcomes in `ι`: positive semidefinite effects that sum to one. -/
structure IsPOVM {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n] (M : ι → Matrix n n ℂ) :
    Prop where
  posSemidef : ∀ y, (M y).PosSemidef
  sum_eq_one : ∑ y, M y = 1

/-- `ρ` is an `(n, m, p)` quantum random access code: each word `x` of `n` bits is encoded in a
density operator `ρ x` on `m` qubits, and for each `i` some two-outcome measurement recovers `x i`
with probability at least `p` on every `x`. -/
structure IsQRAC (n m : ℕ) (p : ℝ)
    (ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ) : Prop where
  density : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1
  decodable : ∀ i, ∃ M : Bool → Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
    IsPOVM M ∧ ∀ x, p ≤ (M (x i) * ρ x).trace.re

/-- The probability that the measurement `Q` of a whole word gets bit `i` wrong on input `x`:
the sum of `Tr(Q_y ρ_x)` over the words `y` with `y i ≠ x i`. -/
def bitError {n : ℕ} {d : Type*} [Fintype d] (Q ρ : (Fin n → Bool) → Matrix d d ℂ)
    (x : Fin n → Bool) (i : Fin n) : ℝ :=
  ∑ y, if y i ≠ x i then (Q y * ρ x).trace.re else 0

/-- **Conjecture 1 of Lin and de Wolf.** Every `(n, m, p)` code has a single measurement whose
error is at most `2p(1-p)` on every input `x` and at every position `i`. (Lin and de Wolf assume
`p > 1/2`. The boundary `p = 1/2`, where the claim is trivially true, is included as in DeepMind's
statement.) -/
def PointwiseConjecture : Prop :=
  ∀ (n m : ℕ) (p : ℝ), 1 / 2 ≤ p →
    ∀ ρ : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ, IsQRAC n m p ρ →
      ∃ Q : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
        IsPOVM Q ∧ ∀ x i, bitError Q ρ x i ≤ 2 * p * (1 - p)

/-- Rødgaard's Theorem 2.1: some `(5, 4, 3/4)` code has `min_Q max_{x,i}` error exactly
`1/2 - 1/(4√5)`, which exceeds `3/8 = 2p(1-p)`. -/
def FiveBitCode : Prop :=
  ∃ ρ : (Fin 5 → Bool) → Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ, IsQRAC 5 4 (3 / 4) ρ ∧
    (∀ Q : (Fin 5 → Bool) → Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ, IsPOVM Q →
      ∃ x i, 1 / 2 - 1 / (4 * √5) ≤ bitError Q ρ x i) ∧
    (∃ Q : (Fin 5 → Bool) → Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ, IsPOVM Q ∧
      ∀ x i, bitError Q ρ x i ≤ 1 / 2 - 1 / (4 * √5)) ∧
    2 * (3 / 4 : ℝ) * (1 - 3 / 4) < 1 / 2 - 1 / (4 * √5)
```

## How the definitions match the question

| Catalogue entry C24 | Lean ([Challenge.lean](lean/Challenge.lean)) |
|---|---|
| words x ∈ {0,1}ⁿ and positions i ∈ [n] | `x : Fin n → Bool` and `i : Fin n`, positions numbered from 0 |
| an m-qubit density operator ρ_x | `ρ x : Matrix (Fin m → Bool) (Fin m → Bool) ℂ`, positive semidefinite with trace 1 (`IsQRAC.density`) |
| for each i, some two-outcome measurement recovers x_i with probability at least p on every x | `IsQRAC.decodable`: a POVM `M : Bool → Matrix …` with `p ≤ (M (x i) * ρ x).trace.re` for every `x` |
| a measurement {Q_y}, y ∈ {0,1}ⁿ, on one copy of ρ_x | `Q : (Fin n → Bool) → Matrix …` with `IsPOVM Q`: positive semidefinite effects that sum to the identity |
| ∑_{y : y_i ≠ x_i} Tr(Q_y ρ_x) | `bitError Q ρ x i`, the real part of that sum |
| at most 2p(1−p) for every x and every i | `∀ x i, bitError Q ρ x i ≤ 2 * p * (1 - p)` |
| every such code | `∀ n m p, 1 / 2 ≤ p → ∀ ρ, IsQRAC n m p ρ → …` (see caveat 3) |

`FiveBitCode` matches Theorem 2.1 of the preprint: "There is a (5,4,3/4) code for which
min_Q max_{x,i} L_{xi}(Q) = 1/2 − 1/(4√5) > 3/8 = 2(3/4)(1−3/4)", where L_{xi}(Q) is the error at
bit i on input x, our `bitError`. The minimum over measurements of the maximum over (x, i) is
expressed by its two middle clauses: a lower bound for every measurement, and a measurement that
attains it.

## Modelling choices and caveats

1. **Scope.** Only Theorem 2.1 of the preprint and the failure of Conjecture 1 are formalized.
   Theorem 3.1 of the preprint is not. For n ≥ 5 and separate biases b_i ≤ 1/2 it determines
   exactly which simultaneous biases t_i one measurement of the whole word can guarantee: those
   with ∑ (t_i/b_i)² ≤ 1. As the catalogue entry notes, it follows that for n ≥ 5 Conjecture 1
   fails when 1/√n < 2p − 1 ≤ 1/2 and holds when 2p − 1 ≤ 1/√n. None of this is proved here, so
   this repository does not verify the whole claim recorded in catalogue entry C24.
2. **One counterexample.** The refutation is one code, with mixed states, at n = 5, m = 4, p = 3/4.
   Nothing is proved here about p > 3/4, codes with pure states, or codes on fewer qubits. The
   Hamming-distance bounds of Lin and de Wolf (their Theorems 2 and 3), which average over the
   bits, are not affected.
3. **The range of p.** `PointwiseConjecture` quantifies over all real p ≥ 1/2, as Google DeepMind's
   statement does. Lin and de Wolf assume p > 1/2, and the catalogue entry states no condition.
   Including p = 1/2 changes nothing: there the measurement that outputs a uniformly random word
   errs with probability exactly 1/2 = 2p(1−p). Some lower bound on p is needed to keep the
   question from failing for a trivial reason: at p = 0 every assignment of density operators is a
   code and the bound 2p(1−p) is 0, so the conjecture would demand a measurement that never errs,
   which is impossible already for one bit encoded in zero qubits. The counterexample is at
   p = 3/4, so it refutes the conjecture whether p > 1/2 or p ≥ 1/2 is assumed.
4. **Success at least 3/4.** A (5, 4, 3/4) code in the sense of `IsQRAC` recovers each bit with
   probability at least 3/4, and that is what `fiveBitCode` asserts. For the code constructed here
   the separate tests recover each bit with probability exactly 3/4 on every word, as in the
   preprint; this is the separate theorem `C24.qubitCode_decodable`, which is not part of the
   compared statement (and does not say that no other test does better).
5. **No infimum.** The value min over Q of max over (x, i) appears as the two facts above. No `sInf`
   or `iSup` is used.
6. **Qubits and bases.** Four qubits are 16 × 16 complex matrices indexed by `Fin 4 → Bool`. The
   code is written on ℂ⁵ ⊕ ℂ⁴ ⊕ ℂ⁴ ⊕ ℂ³ (the index type `Ix`) and moved to `Fin 4 → Bool` by a
   bijection obtained from the equal cardinalities (`Fintype.equivOfCardEq`, which uses choice), so
   the code is not written as an explicit matrix in the computational basis. The theorem only
   asserts that a code exists, and relabelling a basis preserves density operators, measurements,
   success probabilities and errors (`IsPOVM.submatrix`, `trace_submatrix_mul`,
   `bitError_submatrix`).
7. **Probabilities.** Probabilities are real parts of traces. For a positive semidefinite effect and
   a density operator the trace of the product is a real number, so taking the real part loses
   nothing.
8. **Bits and signs.** The preprint writes the bits 0 and 1 as the signs +1 and −1; the Lean files
   use the same convention (`sgn false = 1`, `sgn true = -1`). Positions are numbered 0 to 4
   instead of 1 to 5, and the cyclic successor j + 1 is taken in `Fin 5`.
9. **Google DeepMind's statement.** Google DeepMind's formalization of Lin and de Wolf's paper
   ([formal-papers-2025 at commit 6ef2753](https://github.com/google-deepmind/formal-papers-2025/tree/6ef2753ce1aa0af97ab518e696ca3cd9f6a75421/arxiv/2506.01903))
   states Conjecture 1 as `QRACWorstCaseBitConjecture` (`Defs.lean`, line 341), over the `POVM`,
   `densityProb` and `IsDensityMatrix` of its CslibFrontier library, and proves it for n = 1 only.
   `PointwiseConjecture` states the same conjecture in plain Mathlib, with the same quantifiers and
   the same boundary p ≥ 1/2, but it was not compiled against DeepMind's declaration, because
   that library was not available. During the statement review an agent proved the two statements
   equivalent in Lean over copies of the three library notions that it reconstructed from their use
   in DeepMind's files, in a scratch file that is not part of this repository. That this
   repository also refutes DeepMind's declaration therefore rests on comparing the two
   definitions, not on a Lean proof here.

## How the proof goes

The construction is Rødgaard's. In this section positions are numbered 1 to 5, as in the preprint
(0 to 4 in the Lean files), and bits 0 and 1 are the signs +1 and −1. Write X, Y, Z for the Pauli
matrices and Γ = (X⊗1, Y⊗1, Z⊗X, Z⊗Y, Z⊗Z) (`gam`): five Hermitian involutions of trace zero on two
qubits that anticommute in pairs. The sixteen-dimensional space is ℂ⁵ ⊕ ℂ⁴ ⊕ ℂ⁴ ⊕ ℂ³: a classical
flag, the *Clifford block* on which Γ acts, a pair of qubits, and an unused block.

* **The code.** For a position j and a bit s, the word `special j s` has bit s at j, bit 1 at j + 1
  (cyclically) and bit 0 elsewhere; these are the ten words x(j, s) of the preprint. Its state is
  ½|j⟩⟨j| ⊕ (1 ± Γ_j)/8 ⊕ 0 ⊕ 0, with the sign of s. The flag j reveals every bit except the j-th,
  and the Clifford block carries bit j. Each of the other 22 words is encoded on the pair of qubits
  as T(x₁, x₂, x₃) ⊗ T(x₄, x₅, 0), where T(a, b, c) = (2·1 + aX + bY + cZ)/4 with signs a, b, c.
* **Separate tests.** To read bit i: on flag j, answer the revealed bit if i ≠ j and toss a coin if
  i = j; measure Γ_i on the Clifford block; on the pair of qubits measure X, Y or Z on the first
  qubit for i = 1, 2, 3, and X or Y on the second qubit for i = 4, 5; toss a coin on the unused
  block. Every bit of every word is read with probability exactly 3/4.
* **Lower bound.** Take any measurement Q of the whole word, and let F_y be the block of Q_y on the
  Clifford summand. Add the errors at bit j of the two words special at j, over all five j: ten
  (word, bit) pairs. The flags contribute 5/2 whatever Q is, because the two words special at j
  have the same flag and differ at bit j. The Clifford block contributes
  (1/8) ∑_y (5 Tr F_y − Tr(F_y H_y)), where H_y = ∑_j ±Γ_j with the signs of y. The operator
  1 − H_y/√5 is positive semidefinite, because its coefficient vector has length one, so
  Tr(F_y H_y) ≤ √5 Tr F_y; and ∑_y Tr F_y = 4. Hence the ten errors add up to at least 5 − √5/2,
  and one of them is at least a tenth of that, 1/2 − 1/(4√5).
* **Attainment.** The measurement `best` outputs, on flag j, the revealed bits and a coin for bit j.
  Its effect for the outcome y is (1 + ∑_i ±Γ_i/√5)/32 on the Clifford block and
  (1 + (±X ± Y ± Z)/√3) ⊗ (1 + (±X ± Y)/√2)/32 on the pair of qubits, with the signs of y in both,
  and 1/32 on the unused block, a uniform guess. Its error is 1/2 − 1/(4√5) at bit j of a word
  special at j, 1/4 at the other bits of that word, and 1/2 − 1/(4√3) or 1/2 − 1/(4√2) at the bits
  of the other words, so at most 1/2 − 1/(4√5) everywhere.
* **Conclusion.** 3/8 < 1/2 − 1/(4√5) because 2 < √5. A measurement with error at most 3/8
  everywhere would contradict the lower bound, so the conjecture fails.

| Module | Content |
|---|---|
| [Defs](lean/C24/Defs.lean) | the statement: `IsPOVM`, `IsQRAC`, `bitError`, `PointwiseConjecture`, `FiveBitCode` |
| [Clifford](lean/C24/Clifford.lean) | anticommuting Hermitian involutions A: `1 + v·A` is positive semidefinite when \|v\| ≤ 1, its trace, the trace of a product, sums whose vectors cancel; the Pauli matrices and `gam` |
| [Blocks](lean/C24/Blocks.lean) | the index type `Ix`, the operators `op a b v c w d` = diag a ⊕ b(1 + v·gam) ⊕ c·pair w ⊕ d·1, their positivity and traces, sums over the 32 words, relabelling a basis |
| [Code](lean/C24/Code.lean) | special words, the states `code x` (`code_density`), the separate tests (`test_isPOVM`, `test_success`) |
| [Converse](lean/C24/Converse.lean) | the lower bound for every measurement (`signed_sum_le`, `ten_errors`, `converse`) |
| [Attain](lean/C24/Attain.lean) | the measurement `best` (`best_isPOVM`, `best_error`) |
| [Main](lean/C24/Main.lean) | the code on four qubits (`qubitCode`), `fiveBitCode`, `pointwiseConjecture_false` |
| [Challenge](lean/Challenge.lean) | the definitions of Defs and the two theorems with `sorry`; imports only Mathlib |
| [Solution](lean/Solution.lean) | imports Main, which proves the two theorems |

### Compared with the preprint

* The preprint averages the biases 1 − 2L over the ten pairs and shows that the mean is at most
  1/(2√5) < 1/4. The Lean proof adds the ten errors instead (at least 5 − √5/2), which is the same
  inequality.
* The preprint obtains H_y ≤ √5 from H_y² = 5. The Lean proof uses that 1 + v·Γ is positive
  semidefinite for the unit vector v = −y/√5 (`bloch_posSemidef`), which rests on (v·Γ)² = |v|².
* One positivity lemma (`op_posSemidef`) covers every state and every effect, including the states
  T ⊗ T.
* The preprint splits ℂ¹⁶ into blocks. The Lean files work on the index type `Ix` and move to four
  qubits by a bijection of the bases (caveat 6).

## How to check it

With Lean 4.37.1 (through [elan](https://github.com/leanprover/elan); `lean/lean-toolchain` selects
it), run in `lean/`:

```sh
lake exe cache get   # fetch the prebuilt Mathlib v4.37.1
lake build           # build C24, Challenge and Solution
lake comparator --config comparator.json   # compare Solution with Challenge
```

`lake-manifest.json` pins Mathlib at tag v4.37.1 (commit `58f6e1ab`), the revision of the Palomar
template. `lake comparator` checks that the two theorems of Challenge.lean are proved by
Solution.lean with the same statements, that the definitions they use are the same on both sides,
and that the proofs use no axiom other than `propext`, `Quot.sound` and `Classical.choice`. It needs
bubblewrap (`bwrap`) for its sandbox. The Palomar template's `scripts/verify-comparator.sh` runs it
with the independent kernels that ship with the toolchain (NanoDa and con-ron), as Palomar does.

Without lake, [lean/build.sh](lean/build.sh) compiles every module with plain `lean` against a
prebuilt Mathlib v4.37.1, with warnings as errors (Challenge.lean may only warn about its two
`sorry`). It then prints the axioms of the two theorems and of 16 results they rest on, fails unless
they are exactly `propext`, `Classical.choice` and `Quot.sound`, and replays every module in Lean's
kernel with `leanchecker`. Set `LEAN` to a Lean 4.37.1 binary and `PKG` to a directory of built
lake packages; the defaults are paths on the machine where the proof was checked.

What was run on this version, and recorded in [output/](output):

* [output/build.txt](output/build.txt): every module compiled with Lean 4.37.1 in dependency order,
  with warnings as errors except in Challenge.lean, whose only output is its two warnings
  "declaration uses `sorry`".
* [output/axioms.txt](output/axioms.txt): the axioms of the two compared theorems and of 16 results
  they rest on, all `propext`, `Classical.choice` and `Quot.sound`.

Both were run with local wrapper scripts, which call the same `lean` binary, against the same
Mathlib build, with the same options as build.sh. Lake was not used. Neither the `leanchecker`
replay nor `lake comparator` has been run on the Lean 4.37.1 version; Palomar's mechanical
verification runs Comparator, Lean's kernel and the independent kernel con-ron.

The proof was first written for Lean 4.33.0, and that version passed an independent audit: a clean
build with warnings as errors, the same axioms, a `leanchecker` replay of every module, and a review
of the statement against the sources. It was then ported to Lean 4.37.1 and the module system. The
port changed no definition and no theorem statement. Outside proofs it changed only the module
headers (`module`, `public import`, `@[expose] public noncomputable section`) and docstrings; inside
proofs it replaced four lemma names that Lean 4.37.1 deprecates (`if_pos`, `if_neg`, `if_true`,
`if_false`) by their successors (`ite_eq_left`, `ite_eq_right`, `ite_true`, `ite_false`). The
definitions of Challenge.lean are copied byte for byte from C24/Defs.lean, and the constants that
the two theorems depend on, printed in the environments of Challenge.lean and of Solution.lean,
agree apart from the internal names of anonymous instance arguments. Only Comparator's check of this
is binding.

The `lean/` directory follows the layout of the [Palomar](https://palomar-registry.org) registry:
Challenge.lean, Solution.lean, [comparator.json](lean/comparator.json) and
[formalization.yaml](lean/formalization.yaml), which records the sources, the authorship and the
AI use.

## Credits

* The question is Conjecture 1 of H.-H. Lin and R. de Wolf, "Getting almost all the bits from a
  quantum random access code", arXiv:2506.01903 (version 1, 2025).
* The counterexample and its proof are due to R. B. Rødgaard, "A counterexample to the pointwise
  decoding conjecture for quantum random access codes", GitHub preprint of 15 December 2026
  ([PDF at commit 0374dd4](https://github.com/FSD-roedgaard/fsd-research/blob/0374dd45f23959222b0469d307cbab23ee851732/papers/pointwise-qrac/main.pdf),
  Theorem 2.1), not peer reviewed. The preprint states that he directed the research and that
  OpenAI's ChatGPT and Codex contributed extensively, including to the flagged encoding and its
  converse. The code, the separate tests, the ten-pair converse and the attaining measurement
  formalized here are taken from the preprint.
* Google DeepMind's formal-papers-2025 project stated Conjecture 1 in Lean; `PointwiseConjecture`
  follows its boundary p ≥ 1/2.
* The Open Quantum Problems catalogue lists the question as entry C24.

## How this was made

Anthropic's Claude, working in Claude Code, wrote this repository under the direction of Brett
Kuprel, on 24 December 2026: the Lean statement, the proofs, the Challenge and Solution files,
build.sh, the README and the metadata (the licence is the standard Apache text). A coordinating
Claude session wrote the statement (C24/Defs.lean) before any proof. Separate agents then reviewed
the statement against the sources, wrote the proof against the fixed statement file, audited that
version, ported it to Lean 4.37.1 and the module system, and wrote these documents. The statement,
its review, the proof and the audit used the model claude-opus-5-6; the port and the documents used
claude-opus-5-5. The agents compiled only through wrapper scripts, and the rules of the work forbade
`sorry`, added axioms, `native_decide` and any change to a statement. No human expert has reviewed
the statement, the proofs or the documents. Brett Kuprel is the human author and maintainer.
[formalization.yaml](lean/formalization.yaml) records the sources, the authorship and the AI use.

## License

[Apache License 2.0](LICENSE), for this repository. The cited papers keep their own licences.
