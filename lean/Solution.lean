module

public import C24.Main
public import C24.MainMore

/-!
# Solution: the pointwise decoding conjecture for quantum random access codes (OQM C24)

The theorems `C24.fiveBitCode` and `C24.pointwiseConjecture_false` of `Challenge.lean` are proved
in `C24/Main.lean`, from the definitions of `C24/Defs.lean`. The theorems `C24.biasRegion`,
`C24.conjectureThreshold` and `C24.pointwiseConjecture_iff` are proved in `C24/MainMore.lean`, from
the definitions of `C24/Defs.lean` (re-exported by `C24/DefsMore.lean`). These definitions are
those of `Challenge.lean`. Comparator checks that the five statements and the definitions they use
agree, and that the proofs use no axioms other than `propext`, `Quot.sound` and `Classical.choice`.
-/
