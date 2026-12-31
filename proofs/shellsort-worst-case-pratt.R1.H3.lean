import OMAReductions.R_shellsort_worst_case_pratt_R1

-- Step shellsort-worst-case-pratt.R1.H3
-- Credit: @charlesbreeze
-- Credit: @nlhoahiep for the Shellsort formalization.
-- Source: https://math.mit.edu/~poonen/papers/shell.pdf
-- Credit: @thatoneguy006 for the potential reduction and the single-pass obligations.
-- Source: https://lefttosolve.com/r/187278
-- Lean proof by GPT-6.

open Finset

/- Send an inversion after the swap to its old positions. The only pair
   in one residue class whose order can change is the swapped pair.
   That pair is already in order after the swap, and deleting it from
   the range of the injection accounts for the strict decrease. -/

theorem OMA.solution : OMA.R_shellsort_worst_case_pratt_R1.H3 := by
  intro n h j a hp hj hn hbad
  let e := Equiv.swap j (j - h)
  have pos (x : ℕ) (hx : x < n) : e x < n := by
    simp only [e, Equiv.swap_apply_def]
    split_ifs <;> omega
  have rem (x : ℕ) : e x % h = x % h := by
    have hmod : (j - h) % h = j % h := by
      calc
        _ = (j - h + h) % h := (Nat.add_mod_right _ _).symm
        _ = _ := by rw [Nat.sub_add_cancel hj]
    simp only [e, Equiv.swap_apply_def]
    split_ifs <;> first | rfl | subst x; exact hmod | subst x; exact hmod.symm
  let I (f : ℕ → ℕ) := (range n ×ˢ range n).filter (fun t =>
    t.1 < t.2 ∧ t.1 % h = t.2 % h ∧ f t.2 < f t.1)
  have pair : (j-h,j) ∈ I a := by
    simp only [I, mem_filter, mem_product, mem_range]
    exact ⟨⟨by omega, hn⟩, by omega, by simpa [e] using rem j, hbad⟩
  change (I (fun x => if x = j then a (j-h) else if x = j-h then a j else a x)).card + 1 ≤
    (I a).card
  have b : (fun x => if x = j then a (j-h) else if x = j-h then a j else a x) =
      a ∘ e := by
    ext x
    simp only [Function.comp_apply, e, Equiv.swap_apply_def]
    split_ifs <;> rfl
  rw [b, ← card_erase_add_one pair]
  apply Nat.add_le_add_right
  apply card_le_card_of_injOn (Equiv.prodCongr e e)
  · rintro ⟨x,y⟩ hxy
    change (x,y) ∈ I (a ∘ e) at hxy
    simp only [I, mem_filter, mem_product, mem_range, Function.comp_apply] at hxy
    obtain ⟨⟨hx,hy⟩, lt, eq, inv⟩ := hxy
    have sep : x + h ≤ y := Nat.ModEq.add_le_of_lt eq lt
    have out : ¬(x = j-h ∧ y = j) := by
      rintro ⟨rfl,rfl⟩
      simp only [e, Equiv.swap_apply_left, Equiv.swap_apply_right] at inv
      omega
    have ord : e x < e y := by
      simp only [e, Equiv.swap_apply_def]
      split_ifs <;> omega
    change (e x,e y) ∈ (I a).erase (j-h,j)
    rw [mem_erase]
    refine ⟨?_, mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (pos x hx), mem_range.mpr (pos y hy)⟩,
      ord, by rw [rem, rem, eq], inv⟩⟩
    intro same
    have ex : e x = e j := (congrArg Prod.fst same).trans (Equiv.swap_apply_left _ _).symm
    have ey : e y = e (j-h) := (congrArg Prod.snd same).trans (Equiv.swap_apply_right _ _).symm
    have := e.injective ex
    have := e.injective ey
    omega
  · exact (Equiv.prodCongr e e).injective.injOn
