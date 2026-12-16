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

public import A281977.Cert

/-! # OEIS A281977: certificates for n = 1000000..1000000 (checked by `decide +kernel`) -/

@[expose] public section

namespace A281977Cert

/-- Packed witnesses for n = 1000000..1000000. -/
def cert100 : ℕ :=
  1386212518912

theorem c100 : chk 1 cert100 1000000 = true := by decide +kernel

end A281977Cert

end
