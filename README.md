# OEIS A281977 in Lean: verified for every n ≤ 10^6

[![Lean build and axiom audit](https://github.com/Paulee314/oeis-a281977-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/Paulee314/oeis-a281977-lean/actions/workflows/lean.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25396610.svg)](https://doi.org/10.5281/zenodo.25396610)

[A281977](https://oeis.org/A281977)(n) counts the ways to write n = x² + y² + z² + w² with x, y, z, w
nonnegative integers such that both x and −7x − 8y + 8z + 16w are squares. Zhi-Wei Sun conjectured
in 2017 that A281977(n) > 0 for every n. The OEIS entry says the conjecture was verified for all
n = 0..10^6.

This repository proves that finite claim in Lean 4 with Mathlib. The statement is
`A281977_verified_up_to_1e6` from Epoch AI's OEIS Open benchmark
([source](https://github.com/epoch-research/LeanOpenProblems/blob/6d71225ff2a3793a48d85b46c8c329d6046c473d/apn/data/oeis/Isolated/A281977_verified_up_to_1e6.lean)).
The conjecture for all n is still open and is not addressed here. The project is packaged for
[Palomar](https://palomar-registry.org/).

| Lean name | Statement |
|---|---|
| `A281977_verified_up_to_1e6` | `∀ n ≤ 10^6, A281977 n > 0` |

## The proof

1. **Witnesses.** For each n ≤ 10^6 a C program found a, y, z, w, b with
   (a²)² + y² + z² + w² = n and −7a² − 8y + 8z + 16w = b². Every value fits in 48 bits
   (a < 32, y, z, w < 1024, b < 256), and the witnesses are packed into 101 natural numbers: one
   per block of 10,000 values of n, plus one for n = 10^6.
2. **Checking.** `chk` decodes a block and checks each witness with natural-number arithmetic.
   Each block is checked by `decide +kernel` (no `native_decide`).
3. **Soundness.** `pos_of_ok` shows that one valid witness makes the corresponding term of the
   sum defining A281977(n) equal to 1, so A281977(n) > 0. `chk_sound` lifts this to whole blocks.

Every theorem uses only `propext`, `Classical.choice` and `Quot.sound` (`AxiomAudit.lean`).

## Checks

* `lake build` at Lean v4.36.0-rc1 with Mathlib v4.36.0-rc1. The kernel checks take most of the
  build: about 30 minutes on an Apple Mac Studio.
* The same proof, ported to Epoch AI's own checking setup for OEIS Open (formal-conjectures commit
  `67338a15`, Lean v4.27.0), was accepted by
  [Comparator](https://github.com/leanprover/comparator) against the benchmark's file, unchanged.
* All 1,000,001 witnesses were also re-checked outside Lean.

## Files

| Path | Content |
|---|---|
| `Challenge.lean` | The definition and the statement, with `sorry`. This is the file to audit. |
| `Solution.lean` | The same declaration, proved. It does not import `Challenge.lean`. |
| `A281977/Defs.lean` | The definition `A281977`, copied verbatim from Epoch AI's file. |
| `A281977/Cert.lean` | The checker `chk` and its soundness lemmas. |
| `A281977/Chunks/Chunk00.lean` … `Chunk10.lean` | The packed certificates and their `decide +kernel` checks. |
| `A281977/Proof.lean` | Splits n into blocks and applies the checks. |
| `AxiomAudit.lean` | Prints the axioms of the main theorems. |
| `comparator.json`, `formalization.yaml` | Palomar metadata. |

## How this was made

The witness search and the Lean code were written by Claude (Anthropic) agent sessions at the
author's direction. The author is not a professional mathematician. No human expert has reviewed
it.

## License

Apache-2.0. The definition and statement are adapted from Epoch AI's OEIS Open benchmark
(Apache-2.0, "The Formal Conjectures Authors").
