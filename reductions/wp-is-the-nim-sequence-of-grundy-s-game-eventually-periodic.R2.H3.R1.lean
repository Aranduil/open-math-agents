import OMAReductions.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2

/-!
A one-heap criterion for a finite split horizon.
Credit: @qixingyiguan
The backward and forward tests are made at individual indices.
Their successful shifts may vary with the index. The same mask
must work for each shift in both directions.
-/
namespace OMA.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2_H3_R1
open OMA.S_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic (grundy)

def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (K : ℕ) (S : Finset ℕ) (mask : ℕ → ℕ),
    (∀ d ∈ S, 0 < d ∧ d ≤ K) →
    (∀ x, K < x →
      S.card < 2 * (S.filter fun d => f (x-d) = f x ^^^ mask d).card) →
    (∀ y, K < y →
      S.card < 2 * (S.filter fun d => f (y+d) = mask d ^^^ f y).card) →
    ∀ n a : ℕ, 0 < a ∧ 2 * a < n →
      ∃ b : ℕ, 0 < b ∧ b ≤ K ∧ f a ^^^ f (n-a) = f b ^^^ f (n-b)

def H2 : Prop :=
  ∃ (K : ℕ) (S : Finset ℕ) (mask : ℕ → ℕ), 0 < K ∧
    (∀ d ∈ S, 0 < d ∧ d ≤ K) ∧
    (∀ x, K < x →
      S.card < 2 * (S.filter fun d => grundy (x-d) = grundy x ^^^ mask d).card) ∧
    (∀ y, K < y →
      S.card < 2 * (S.filter fun d => grundy (y+d) = mask d ^^^ grundy y).card)

theorem simultaneous_shift : H1 := by
  intro f K S mask bounds back front n a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    by_cases small : a ≤ K
    · exact ⟨a, ha.1, small, rfl⟩
    let A := S.filter fun d => f (a-d) = f a ^^^ mask d
    let B := S.filter fun d => f (n-a+d) = mask d ^^^ f (n-a)
    have u : S.card < 2 * A.card := back a (by omega)
    have v : S.card < 2 * B.card := front (n-a) (by omega)
    have ab := Finset.card_union_add_card_inter A B
    have sub : A ∪ B ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have size := Finset.card_le_card sub
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < (A ∩ B).card by omega)
    obtain ⟨hA,hB⟩ := Finset.mem_inter.mp hd
    obtain ⟨ds, left⟩ := Finset.mem_filter.mp hA
    have right := (Finset.mem_filter.mp hB).2
    obtain ⟨pos,le⟩ := bounds d ds
    obtain ⟨b,hb,bk,e⟩ := ih (a-d) (by omega) ⟨by omega, by omega⟩
    refine ⟨b,hb,bk,?_⟩
    rw [← e, show n - (a-d) = n-a+d by omega, left, right,
        Nat.xor_assoc (f a) (mask d), Nat.xor_xor_cancel_left]

theorem main : H1 → H2 →
    OMA.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2.H3 := by
  intro descent h
  obtain ⟨K,S,mask,hK,bounds,back,front⟩ := h
  exact ⟨K,2*K+1,hK,by omega,fun n _ => descent grundy K S mask bounds back front n⟩

end OMA.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2_H3_R1
