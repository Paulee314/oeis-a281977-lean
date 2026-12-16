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

public import A281977.Defs

/-!
# OEIS A281977: certificate checker and its soundness

For each n a witness (a, y, z, w, b) with x = a², x² + y² + z² + w² = n and
-7x - 8y + 8z + 16w = b² is packed in 48 bits (a: 5 bits, y, z, w: 10 bits each, b: 8 bits).
`chk c P n` decodes c consecutive witnesses from P, starting at n, and checks them. `chk_sound`
turns a passing check into `0 < A281977 (n + i)` for every i < c.
-/

@[expose] public section

open Nat Int Finset

namespace A281977Cert

def ok (n a y z w b : ℕ) : Bool :=
  (a * a) * (a * a) + y * y + z * z + w * w == n && 8 * z + 16 * w == b * b + 7 * (a * a) + 8 * y

def chk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, P, n =>
    let e := P % 2 ^ 48
    ok n (e % 32) ((e / 2 ^ 5) % 1024) ((e / 2 ^ 15) % 1024) ((e / 2 ^ 25) % 1024) ((e / 2 ^ 35) % 256)
      && chk c (P / 2 ^ 48) (n + 1)

lemma le_sum4 {R : Finset ℕ} (g : ℕ → ℕ → ℕ → ℕ → ℕ) {x y z w : ℕ}
    (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (hw : w ∈ R) :
    g x y z w ≤ R.sum (fun x => R.sum fun y => R.sum fun z => R.sum fun w => g x y z w) := by
  calc g x y z w ≤ ∑ w' ∈ R, g x y z w' :=
        Finset.single_le_sum (f := fun w' => g x y z w') (fun _ _ => Nat.zero_le _) hw
    _ ≤ ∑ z' ∈ R, ∑ w' ∈ R, g x y z' w' :=
        Finset.single_le_sum (f := fun z' => ∑ w' ∈ R, g x y z' w') (fun _ _ => Nat.zero_le _) hz
    _ ≤ ∑ y' ∈ R, ∑ z' ∈ R, ∑ w' ∈ R, g x y' z' w' :=
        Finset.single_le_sum (f := fun y' => ∑ z' ∈ R, ∑ w' ∈ R, g x y' z' w') (fun _ _ => Nat.zero_le _) hy
    _ ≤ ∑ x' ∈ R, ∑ y' ∈ R, ∑ z' ∈ R, ∑ w' ∈ R, g x' y' z' w' :=
        Finset.single_le_sum (f := fun x' => ∑ y' ∈ R, ∑ z' ∈ R, ∑ w' ∈ R, g x' y' z' w') (fun _ _ => Nat.zero_le _) hx

lemma pos_of_ok {n a y z w b : ℕ} (h : ok n a y z w b = true) : 0 < A281977 n := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  set x := a * a with hx
  have hxn : x * x ≤ n := by omega
  have hyn : y * y ≤ n := by nlinarith
  have hzn : z * z ≤ n := by nlinarith
  have hwn : w * w ≤ n := by nlinarith
  have mem : ∀ t, t * t ≤ n → t ∈ Finset.range (n.sqrt + 1) := fun t ht =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr ht))
  have hL : (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) = (b : ℤ) * (b : ℤ) := by
    have := congrArg (fun t : ℕ => (t : ℤ)) h2
    push_cast at this
    linarith
  have hterm : (if x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ x.sqrt * x.sqrt = x ∧
      ((-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) ≥ 0 ∧
        (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)).sqrt *
        (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)).sqrt =
        (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ))) then 1 else 0) = 1 := by
    rw [if_pos]
    refine ⟨by rw [← h1]; ring, by rw [hx, Nat.sqrt_eq], ?_, ?_⟩
    · rw [hL]; positivity
    · rw [hL, Int.sqrt_eq]; simp
  unfold A281977
  simp only
  refine lt_of_lt_of_le ?_ (le_sum4 (fun x y z w => if x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ x.sqrt * x.sqrt = x ∧
      ((-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) ≥ 0 ∧
        (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)).sqrt *
        (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)).sqrt =
        (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ))) then 1 else 0)
    (mem x hxn) (mem y hyn) (mem z hzn) (mem w hwn))
  beta_reduce
  rw [hterm]
  exact one_pos

lemma chk_sound : ∀ c P n, chk c P n = true → ∀ i < c, 0 < A281977 (n + i) := by
  intro c
  induction c with
  | zero => intro P n _ i hi; omega
  | succ c ih =>
    intro P n h i hi
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases i with _ | i
    · simpa using pos_of_ok h1
    · have := ih _ _ h2 i (by omega)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

end A281977Cert

end
