import OMAStatements.S_mo_394719

open OMA.S_mo_394719
namespace OMA_Helpers

def witness (a : ℕ) : ℕ :=
  let y := if a = 119828039 then 594426147 else (a + 1) * 4 + 3
  [58, 146, 322, 674].foldl (fun x k =>
    x * (powTwo k + 1) * powTwo 30 + y) (a * powTwo 30 + y)

def rep (i : Fin 256) : Fin 256 :=
  let table : List (Fin 256) :=
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
     8, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
     28, 17, 2, 3, 0, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
     48, 41, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63,
     62, 65, 52, 51, 50, 37, 40, 39, 38, 1, 8, 11, 10, 13, 12, 15,
     14, 9, 8, 3, 2, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
     96, 93, 98, 99, 100, 89, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111,
     112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
  table[min i.val (255 - i.val)]?.getD 0

def bits (i : Fin 256) := (replacementWord (rayNumerator i)).1

set_option maxHeartbeats 10000000 in
theorem reduce : ∀ i : Fin 256, exactRayPeriod (rayNumerator i) = true ∧
    bits i = bits (rep i) ∧ (rep i).val < 128 ∧ rep (rep i) = rep i := by
  decide +kernel

def batch (k : ℕ) : Prop :=
  ∀ j : Fin 8, let i : Fin 256 := ⟨(k * 8 + j.val) % 256, Nat.mod_lt _ (by decide)⟩
    rep i = i → extendsPrefix (rayNumerator i) (witness (rayNumerator i)) = true

set_option maxHeartbeats 10000000 in
theorem verified : ∀ k : Fin 16, batch k.val := by
  intro k
  fin_cases k <;> unfold batch <;> decide +kernel

theorem works (i : Fin 256) (hi : i.val < 128) (hr : rep i = i) :
    extendsPrefix (rayNumerator i) (witness (rayNumerator i)) = true := by
  have h := verified ⟨i.val / 8, by omega⟩ ⟨i.val % 8, by omega⟩
  have e : (⟨(i.val / 8 * 8 + i.val % 8) % 256, Nat.mod_lt _ (by decide)⟩ : Fin 256) = i :=
    Fin.ext (by dsimp; omega)
  dsimp only at h
  rw [e] at h
  exact h hr

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_394719.main := by
  refine ⟨by decide +kernel, fun i => ?_⟩
  obtain ⟨hp, he, hi, hr⟩ := OMA_Helpers.reduce i
  refine ⟨hp, witness (rayNumerator (rep i)), ?_⟩
  unfold extendsPrefix
  unfold bits at he
  rw [he]
  exact works (rep i) hi hr
