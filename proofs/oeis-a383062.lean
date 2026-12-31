import OMAStatements.S_oeis_a383062
import Mathlib.Tactic

open OMA.S_oeis_a383062

namespace GreedyDigits

private def Bridge (b : ℕ) : Prop :=
  admissible b ∧ (∀ m, follows m b) ∧ ∀ m, admissible m → follows b m

-- A leading 2 and a trailing block of zeroes allow either boundary.
private lemma fresh (s : Finset ℕ) : ∃ b, b ∉ s ∧ Bridge b := by
  let t := s.sup id
  let ds := List.replicate (t+1) 0 ++ [2]
  let b := Nat.ofDigits 10 ds
  have grows (k : ℕ) : k+1 ≤ Nat.ofDigits 10 (List.replicate k 0 ++ [2]) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons]
      omega
  have hb : b ∉ s := by
    intro h
    have u : b ≤ t := Finset.le_sup (f:=id) h
    have v : t+1+1 ≤ b := grows _
    omega
  have hd : Nat.digits 10 b = ds := Nat.digits_ofDigits 10 (by decide) _
    (by intro x hx; simp [ds] at hx; omega) (by intro h; simp [ds])
  refine ⟨b,hb,?_,fun m => ?_,fun m _ => ?_⟩
  · simp only [admissible,hd,ds,List.reverse_append,List.reverse_singleton,
      List.reverse_replicate,List.singleton_append]
    rw [List.replicate_succ,List.isChain_cons_cons,←List.replicate_succ]
    exact ⟨by simp [digitStep],List.isChain_replicate_of_rel _ (by simp [digitStep])⟩
  · simp [follows,firstDigit,hd,ds,digitStep]
  · simp [follows,lastDigit,hd,ds,List.replicate_succ,digitStep]
    omega

private lemma state_step (n : ℕ) : state (n+1) = (insert (a n) (state n).1, a n) := rfl

private lemma used (n : ℕ) : (state n).1 = (Finset.range n).image a := by
  induction n with
  | zero => simp [state]
  | succ n ih => simp [state_step, Finset.range_add_one, ih]

private lemma chosen (n : ℕ) :
    admissible (a n) ∧ a n ∉ (state n).1 ∧ follows (state n).2 (a n) := by
  obtain ⟨b,hb,ha,hf,_⟩ := fresh (state n).1
  exact Nat.sInf_mem (s := {m | admissible m ∧ m ∉ (state n).1 ∧ follows (state n).2 m})
    ⟨b,ha,hb,hf _⟩

private lemma injective : Function.Injective a := by
  have aux {i j : ℕ} (h : i < j) : a i ≠ a j := by
    intro e
    apply (chosen j).2.1
    rw [used]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr h,e⟩
  intro i j e
  exact le_antisymm (le_of_not_gt fun h => aux h e.symm) (le_of_not_gt fun h => aux h e)

private lemma bound {m : ℕ} (hm : admissible m) (h : ¬∃ j, a j=m)
    (n : ℕ) (f : follows (state n).2 m) : a n ≤ m := by
  refine Nat.sInf_le (show admissible m ∧ m ∉ (state n).1 ∧ _ from ⟨hm,?_,f⟩)
  rw [used]
  intro z
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp z
  exact h ⟨j,e⟩

private lemma covers {m : ℕ} (hm : admissible m) : ∃ n, a n=m := by
  by_contra h
  obtain ⟨N,hN⟩ := ((Set.finite_Iic m).preimage injective.injOn).bddAbove
  obtain ⟨b,hb,ha,hf,hg⟩ := fresh (state N).1
  obtain ⟨j,e⟩ : ∃ j, a j=b := by
    by_contra r
    exact Set.infinite_range_of_injective injective ((Set.finite_le_nat b).subset
      (Set.range_subset_iff.mpr fun n => bound ha r n (hf _)))
  have z : j+1 ≤ N := hN (show j+1 ∈ a ⁻¹' Set.Iic m from
    bound hm h (j+1) (by simpa [state_step,e] using hg m hm))
  rw [used] at hb
  exact hb (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr z,e⟩)

end GreedyDigits

theorem OMA.solution : type_of% @OMA.S_oeis_a383062.main := by
  refine ⟨GreedyDigits.injective, fun m => ⟨?_, GreedyDigits.covers⟩⟩
  rintro ⟨n, rfl⟩
  exact (GreedyDigits.chosen n).1
