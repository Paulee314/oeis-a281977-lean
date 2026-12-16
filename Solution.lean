/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Paul Lee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adaptation notice: the definition `A281977` and the statement are from Epoch AI's OEIS Open
benchmark, epoch-research/LeanOpenProblems,
`apn/data/oeis/Isolated/A281977_verified_up_to_1e6.lean` (commit
`6d71225ff2a3793a48d85b46c8c329d6046c473d`). The definition is copied verbatim. The import is
changed from `FormalConjectures.Util.ProblemImports` to `Mathlib`.
-/
module

public import A281977.Proof

/-!
# OEIS A281977: proved statement

The declaration below has the same name and type as in `Challenge.lean` (which this module does
not import). The definition it uses is in `A281977/Defs.lean`, copied verbatim from the same
source. The proof is `A281977Cert.verified` in `A281977/Proof.lean`.
-/

@[expose] public section

/-- We have verified the conjecture for all n = 0..10^6. -/
theorem A281977_verified_up_to_1e6 (n : ℕ) (h : n ≤ 10^6) : A281977 n > 0 :=
  A281977Cert.verified n h

end
