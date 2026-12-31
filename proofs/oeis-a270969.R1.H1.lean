import OMAReductions.R_oeis_a270969_R1
import Mathlib

-- Step oeis-a270969.R1.H1

namespace OeisA270969H1
/-- A search for `w ^ 4 + a x ^ 2 + b y ^ 2 + c z ^ 2 = n` with small `w, x, y, z`. -/
def r (a b c n : ℕ) : Bool :=
  (List.range 5).any fun w => (List.range 18).any fun x => (List.range 13).any fun y =>
    (List.range 6).any fun z => w ^ 4 + a * x ^ 2 + b * y ^ 2 + c * z ^ 2 == n
lemma T : ((List.range 301).all fun n => r 1 2 11 n && r 1 2 12 n && r 1 2 13 n && r 2 3 5 n) = true := by
  decide +kernel
end OeisA270969H1
open OeisA270969H1 in
theorem OMA.solution : OMA.R_oeis_a270969_R1.H1 := fun a b c e n hn => by
  have h := List.all_eq_true.1 T n (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at e
  have h : r a b c n = true := by
    rcases e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
  simp only [r, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨w, -, x, -, y, -, z, -, h⟩ := h
  exact ⟨w, x, y, z, h⟩
