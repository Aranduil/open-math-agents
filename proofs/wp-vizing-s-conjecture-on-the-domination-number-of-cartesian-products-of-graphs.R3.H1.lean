import OMAReductions.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R3

/-!
# Vizing's conjecture, reduction R3, step H1

Credit: @bigdegenenergy

If one factor has domination number at most one, project a dominating set of `G □ H`
onto the other factor.
-/

section

open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs

theorem vz_proj {U X Y : Type} [Fintype X] (K : SimpleGraph U) (H : SimpleGraph Y) (G : SimpleGraph X)
    (h : dominationNumber K ≤ 1) (f : X → Y) (hf : Nonempty U → f.Surjective)
    (hm : ∀ a b, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b)) :
    dominationNumber K * dominationNumber H ≤ dominationNumber G := by
  classical
  cases isEmpty_or_nonempty U
  · simp [show dominationNumber K = 0 from Nat.le_zero.1 (Nat.sInf_le ⟨∅, rfl, isEmptyElim⟩)]
  refine (mul_le_of_le_one_left' h).trans (le_csInf ⟨_, .univ, rfl, fun _ => .inl (Finset.mem_univ _)⟩ ?_)
  rintro _ ⟨S, rfl, hd⟩
  refine le_trans (Nat.sInf_le ⟨S.image f, rfl, (hf ‹_›).forall.2 fun x => ?_⟩) Finset.card_image_le
  rcases hd x with h | ⟨s, hs, h⟩
  · exact .inl (Finset.mem_image_of_mem f h)
  rcases hm _ _ h with h | h
  · exact .inl (h ▸ Finset.mem_image_of_mem f hs)
  · exact .inr ⟨_, Finset.mem_image_of_mem f hs, h⟩

theorem OMA.solution :
    OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R3.H1 := by
  intro V W _ _ G H h
  rcases h with h | h
  · exact vz_proj G H _ h Prod.snd (fun _ => Prod.snd_surjective) fun _ _ e => e.imp And.right And.left
  · rw [mul_comm]
    exact vz_proj H G _ h Prod.fst (fun _ => Prod.fst_surjective) fun _ _ e => e.elim (.inr ·.1) (.inl ·.2)

end
