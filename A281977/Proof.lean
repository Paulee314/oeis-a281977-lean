/-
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
-/
module

public import A281977.Chunks.Chunk00
public import A281977.Chunks.Chunk01
public import A281977.Chunks.Chunk02
public import A281977.Chunks.Chunk03
public import A281977.Chunks.Chunk04
public import A281977.Chunks.Chunk05
public import A281977.Chunks.Chunk06
public import A281977.Chunks.Chunk07
public import A281977.Chunks.Chunk08
public import A281977.Chunks.Chunk09
public import A281977.Chunks.Chunk10

/-!
# OEIS A281977: every n ≤ 10^6 has a representation

`A281977Cert.verified`: split n = 10000 k + i and use the checked certificate for block k.
-/

@[expose] public section

namespace A281977Cert

theorem verified (n : ℕ) (h : n ≤ 10^6) : A281977 n > 0 := by
  obtain ⟨k, i, hi, rfl⟩ : ∃ k i, i < 10000 ∧ n = 10000 * k + i :=
    ⟨n / 10000, n % 10000, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 10000).symm⟩
  have hk : k ≤ 100 := by omega
  interval_cases k
  · exact chk_sound _ _ _ c0 i hi
  · exact chk_sound _ _ _ c1 i hi
  · exact chk_sound _ _ _ c2 i hi
  · exact chk_sound _ _ _ c3 i hi
  · exact chk_sound _ _ _ c4 i hi
  · exact chk_sound _ _ _ c5 i hi
  · exact chk_sound _ _ _ c6 i hi
  · exact chk_sound _ _ _ c7 i hi
  · exact chk_sound _ _ _ c8 i hi
  · exact chk_sound _ _ _ c9 i hi
  · exact chk_sound _ _ _ c10 i hi
  · exact chk_sound _ _ _ c11 i hi
  · exact chk_sound _ _ _ c12 i hi
  · exact chk_sound _ _ _ c13 i hi
  · exact chk_sound _ _ _ c14 i hi
  · exact chk_sound _ _ _ c15 i hi
  · exact chk_sound _ _ _ c16 i hi
  · exact chk_sound _ _ _ c17 i hi
  · exact chk_sound _ _ _ c18 i hi
  · exact chk_sound _ _ _ c19 i hi
  · exact chk_sound _ _ _ c20 i hi
  · exact chk_sound _ _ _ c21 i hi
  · exact chk_sound _ _ _ c22 i hi
  · exact chk_sound _ _ _ c23 i hi
  · exact chk_sound _ _ _ c24 i hi
  · exact chk_sound _ _ _ c25 i hi
  · exact chk_sound _ _ _ c26 i hi
  · exact chk_sound _ _ _ c27 i hi
  · exact chk_sound _ _ _ c28 i hi
  · exact chk_sound _ _ _ c29 i hi
  · exact chk_sound _ _ _ c30 i hi
  · exact chk_sound _ _ _ c31 i hi
  · exact chk_sound _ _ _ c32 i hi
  · exact chk_sound _ _ _ c33 i hi
  · exact chk_sound _ _ _ c34 i hi
  · exact chk_sound _ _ _ c35 i hi
  · exact chk_sound _ _ _ c36 i hi
  · exact chk_sound _ _ _ c37 i hi
  · exact chk_sound _ _ _ c38 i hi
  · exact chk_sound _ _ _ c39 i hi
  · exact chk_sound _ _ _ c40 i hi
  · exact chk_sound _ _ _ c41 i hi
  · exact chk_sound _ _ _ c42 i hi
  · exact chk_sound _ _ _ c43 i hi
  · exact chk_sound _ _ _ c44 i hi
  · exact chk_sound _ _ _ c45 i hi
  · exact chk_sound _ _ _ c46 i hi
  · exact chk_sound _ _ _ c47 i hi
  · exact chk_sound _ _ _ c48 i hi
  · exact chk_sound _ _ _ c49 i hi
  · exact chk_sound _ _ _ c50 i hi
  · exact chk_sound _ _ _ c51 i hi
  · exact chk_sound _ _ _ c52 i hi
  · exact chk_sound _ _ _ c53 i hi
  · exact chk_sound _ _ _ c54 i hi
  · exact chk_sound _ _ _ c55 i hi
  · exact chk_sound _ _ _ c56 i hi
  · exact chk_sound _ _ _ c57 i hi
  · exact chk_sound _ _ _ c58 i hi
  · exact chk_sound _ _ _ c59 i hi
  · exact chk_sound _ _ _ c60 i hi
  · exact chk_sound _ _ _ c61 i hi
  · exact chk_sound _ _ _ c62 i hi
  · exact chk_sound _ _ _ c63 i hi
  · exact chk_sound _ _ _ c64 i hi
  · exact chk_sound _ _ _ c65 i hi
  · exact chk_sound _ _ _ c66 i hi
  · exact chk_sound _ _ _ c67 i hi
  · exact chk_sound _ _ _ c68 i hi
  · exact chk_sound _ _ _ c69 i hi
  · exact chk_sound _ _ _ c70 i hi
  · exact chk_sound _ _ _ c71 i hi
  · exact chk_sound _ _ _ c72 i hi
  · exact chk_sound _ _ _ c73 i hi
  · exact chk_sound _ _ _ c74 i hi
  · exact chk_sound _ _ _ c75 i hi
  · exact chk_sound _ _ _ c76 i hi
  · exact chk_sound _ _ _ c77 i hi
  · exact chk_sound _ _ _ c78 i hi
  · exact chk_sound _ _ _ c79 i hi
  · exact chk_sound _ _ _ c80 i hi
  · exact chk_sound _ _ _ c81 i hi
  · exact chk_sound _ _ _ c82 i hi
  · exact chk_sound _ _ _ c83 i hi
  · exact chk_sound _ _ _ c84 i hi
  · exact chk_sound _ _ _ c85 i hi
  · exact chk_sound _ _ _ c86 i hi
  · exact chk_sound _ _ _ c87 i hi
  · exact chk_sound _ _ _ c88 i hi
  · exact chk_sound _ _ _ c89 i hi
  · exact chk_sound _ _ _ c90 i hi
  · exact chk_sound _ _ _ c91 i hi
  · exact chk_sound _ _ _ c92 i hi
  · exact chk_sound _ _ _ c93 i hi
  · exact chk_sound _ _ _ c94 i hi
  · exact chk_sound _ _ _ c95 i hi
  · exact chk_sound _ _ _ c96 i hi
  · exact chk_sound _ _ _ c97 i hi
  · exact chk_sound _ _ _ c98 i hi
  · exact chk_sound _ _ _ c99 i hi
  · have hi0 : i = 0 := by omega
    subst hi0
    exact chk_sound _ _ _ c100 0 (by norm_num)

end A281977Cert

end
