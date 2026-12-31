import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1_H2_R2_H2_R1

-- Step ReconstructionConjecture.reconstruction_conjecture.R1.H2.R1.H2.R2.H2.R1.H1
-- Credit: @PythonProgrammer77

open Finset
open scoped Classical

private lemma threshold_subset_eq {V : Type} [Fintype V] (C D : V → V → Prop)
    (hCsym : ∀ x y, C x y → C y x) (hDsym : ∀ x y, D x y → D y x)
    (hCir : ∀ x, ¬ C x x) (hDir : ∀ x, ¬ D x x) :
    ∀ (k : ℕ) (S : Finset V), S.card = k →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        C a b → C c d → ¬ C a c → ¬ C b d → False) →
      (∀ x ∈ S, #(S.filter (C x)) = #(S.filter (D x))) →
      ∀ i ∈ S, ∀ j ∈ S, C i j → D i j := by
  intro k
  induction k with
  | zero =>
    intro S hcard _ _ i hi
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    exact absurd hi (Finset.notMem_empty i)
  | succ k ih =>
    intro S hcard hno hdeg
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hnest : ∀ x ∈ S, ∀ y ∈ S, #(S.filter (C x)) ≤ #(S.filter (C y)) →
        ∀ u ∈ S, u ≠ y → C x u → C y u := by
      intro x hx y hy hle u hu huy hCxu
      by_contra hnyu
      have hux : u ≠ x := fun h => hCir x (h ▸ hCxu)
      have hxy : x ≠ y := fun h => hnyu (h ▸ hCxu)
      let A := (S.filter (C x)).erase y
      let B := (S.filter (C y)).erase x
      have hAB : #A ≤ #B := by
        by_cases hCxy : C x y
        · have hyA : y ∈ S.filter (C x) := Finset.mem_filter.mpr ⟨hy, hCxy⟩
          have hxB : x ∈ S.filter (C y) := Finset.mem_filter.mpr ⟨hx, hCsym x y hCxy⟩
          have h1 : #A = #(S.filter (C x)) - 1 := Finset.card_erase_of_mem hyA
          have h2 : #B = #(S.filter (C y)) - 1 := Finset.card_erase_of_mem hxB
          omega
        · have hyA : y ∉ S.filter (C x) := fun h => hCxy (Finset.mem_filter.mp h).2
          have hxB : x ∉ S.filter (C y) := fun h => hCxy (hCsym y x (Finset.mem_filter.mp h).2)
          have h1 : #A = #(S.filter (C x)) := by simp [A, Finset.erase_eq_of_notMem hyA]
          have h2 : #B = #(S.filter (C y)) := by simp [B, Finset.erase_eq_of_notMem hxB]
          omega
      have huA : u ∈ A := Finset.mem_erase.mpr ⟨huy, Finset.mem_filter.mpr ⟨hu, hCxu⟩⟩
      have huB : u ∉ B := fun h => hnyu (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
      have hnot_sub : ¬ B ⊆ A := by
        intro hsub
        have hss : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => huB (h ▸ huA)⟩
        have hlt := Finset.card_lt_card hss
        omega
      obtain ⟨v, hvB, hvA⟩ := Finset.not_subset.mp hnot_sub
      have hvx : v ≠ x := (Finset.mem_erase.mp hvB).1
      have hvS : v ∈ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hvB).2).1
      have hCyv : C y v := (Finset.mem_filter.mp (Finset.mem_erase.mp hvB).2).2
      have hvy : v ≠ y := fun h => hCir y (h ▸ hCyv)
      have huv : u ≠ v := fun h => hnyu (h ▸ hCyv)
      have hnxv : ¬ C x v := fun h => hvA (Finset.mem_erase.mpr ⟨hvy, Finset.mem_filter.mpr ⟨hvS, h⟩⟩)
      exact hno x hx u hu v hvS y hy hux.symm hvx.symm hxy huv huy hvy
        hCxu (hCsym y v hCyv) hnxv (fun h => hnyu (hCsym u y h))
    by_cases hiso : ∃ x ∈ S, #(S.filter (C x)) = 0
    · obtain ⟨x, hx, hx0⟩ := hiso
      have hxC : ∀ y ∈ S, ¬ C x y := by
        intro y hy hCxy
        have hmem : y ∈ S.filter (C x) := Finset.mem_filter.mpr ⟨hy, hCxy⟩
        have hpos : 0 < #(S.filter (C x)) := Finset.card_pos.mpr ⟨y, hmem⟩
        omega
      have hxD0 : #(S.filter (D x)) = 0 := by rw [← hdeg x hx, hx0]
      have hxD : ∀ y ∈ S, ¬ D x y := by
        intro y hy hDxy
        have hmem : y ∈ S.filter (D x) := Finset.mem_filter.mpr ⟨hy, hDxy⟩
        have hpos : 0 < #(S.filter (D x)) := Finset.card_pos.mpr ⟨y, hmem⟩
        omega
      let S' := S.erase x
      have hS'card : S'.card = k := by
        dsimp only [S']
        rw [Finset.card_erase_of_mem hx]
        omega
      have hS'no : ∀ a ∈ S', ∀ b ∈ S', ∀ c ∈ S', ∀ d ∈ S',
          a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          C a b → C c d → ¬ C a c → ¬ C b d → False := fun a ha b hb c hc d hd =>
        hno a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
          c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd)
      have hS'deg : ∀ z ∈ S', #(S'.filter (C z)) = #(S'.filter (D z)) := by
        intro z hz
        have hzS : z ∈ S := Finset.mem_of_mem_erase hz
        have h1 : S'.filter (C z) = S.filter (C z) := by
          ext w
          simp only [S', Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hw⟩, hCzw⟩; exact ⟨hw, hCzw⟩
          · rintro ⟨hw, hCzw⟩
            refine ⟨⟨?_, hw⟩, hCzw⟩
            intro hwx
            rw [hwx] at hCzw
            exact hxC z hzS (hCsym z x hCzw)
        have h2 : S'.filter (D z) = S.filter (D z) := by
          ext w
          simp only [S', Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hw⟩, hDzw⟩; exact ⟨hw, hDzw⟩
          · rintro ⟨hw, hDzw⟩
            refine ⟨⟨?_, hw⟩, hDzw⟩
            intro hwx
            rw [hwx] at hDzw
            exact hxD z hzS (hDsym z x hDzw)
        rw [h1, h2]
        exact hdeg z hzS
      intro i hi j hj hCij
      by_cases hix : i = x
      · rw [hix] at hCij; exact absurd hCij (hxC j hj)
      · by_cases hjx : j = x
        · rw [hjx] at hCij; exact absurd (hCsym i x hCij) (hxC i hi)
        · exact ih S' hS'card hS'no hS'deg i (Finset.mem_erase.mpr ⟨hix, hi⟩)
            j (Finset.mem_erase.mpr ⟨hjx, hj⟩) hCij
    · push Not at hiso
      obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image S (fun v => #(S.filter (C v))) hSne
      have hx_univC : ∀ y ∈ S, y ≠ x → C x y := by
        intro y hy hyx
        by_contra hnxy
        have hypos : 0 < #(S.filter (C y)) := Nat.pos_of_ne_zero (hiso y hy)
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hypos
        have hzS : z ∈ S := (Finset.mem_filter.mp hz).1
        have hCyz : C y z := (Finset.mem_filter.mp hz).2
        have hzx : z ≠ x := fun h => hnxy (hCsym y x (h ▸ hCyz))
        exact hnxy (hnest z hzS x hx (hxmax z hzS) y hy hyx (hCsym y z hCyz))
      have hCx_eq : S.filter (C x) = S.erase x := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hy, hCxy⟩; exact ⟨fun h => hCir x (h ▸ hCxy), hy⟩
        · rintro ⟨hyx, hy⟩; exact ⟨hy, hx_univC y hy hyx⟩
      have hDx_sub : S.filter (D x) ⊆ S.erase x := by
        intro y hy
        rw [Finset.mem_filter] at hy
        exact Finset.mem_erase.mpr ⟨fun h => hDir x (h ▸ hy.2), hy.1⟩
      have hDx_eq : S.filter (D x) = S.erase x := by
        apply Finset.eq_of_subset_of_card_le hDx_sub
        rw [← hdeg x hx, hCx_eq]
      have hx_univD : ∀ y ∈ S, y ≠ x → D x y := by
        intro y hy hyx
        have hmem : y ∈ S.filter (D x) := by rw [hDx_eq]; exact Finset.mem_erase.mpr ⟨hyx, hy⟩
        exact (Finset.mem_filter.mp hmem).2
      let S' := S.erase x
      have hS'card : S'.card = k := by
        dsimp only [S']
        rw [Finset.card_erase_of_mem hx]
        omega
      have hS'no : ∀ a ∈ S', ∀ b ∈ S', ∀ c ∈ S', ∀ d ∈ S',
          a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          C a b → C c d → ¬ C a c → ¬ C b d → False := fun a ha b hb c hc d hd =>
        hno a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
          c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd)
      have hS'deg : ∀ z ∈ S', #(S'.filter (C z)) = #(S'.filter (D z)) := by
        intro z hz
        have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
        have hzS : z ∈ S := Finset.mem_of_mem_erase hz
        have h1 : S'.filter (C z) = (S.filter (C z)).erase x := by
          ext w; simp only [S', Finset.mem_filter, Finset.mem_erase]; tauto
        have h2 : S'.filter (D z) = (S.filter (D z)).erase x := by
          ext w; simp only [S', Finset.mem_filter, Finset.mem_erase]; tauto
        have hxCz : x ∈ S.filter (C z) := Finset.mem_filter.mpr ⟨hx, hCsym x z (hx_univC z hzS hzx)⟩
        have hxDz : x ∈ S.filter (D z) := Finset.mem_filter.mpr ⟨hx, hDsym x z (hx_univD z hzS hzx)⟩
        rw [h1, h2, Finset.card_erase_of_mem hxCz, Finset.card_erase_of_mem hxDz, hdeg z hzS]
      intro i hi j hj hCij
      by_cases hix : i = x
      · rw [hix] at hCij ⊢
        exact hx_univD j hj (fun h => hCir x (h ▸ hCij))
      · by_cases hjx : j = x
        · rw [hjx] at hCij ⊢
          exact hDsym x i (hx_univD i hi hix)
        · exact ih S' hS'card hS'no hS'deg i (Finset.mem_erase.mpr ⟨hix, hi⟩)
            j (Finset.mem_erase.mpr ⟨hjx, hj⟩) hCij

theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro V _ C D hCsym hDsym hCir hDir hdeg i j hCij hnDij
  by_contra hno
  push Not at hno
  have hno' : ∀ a ∈ (univ : Finset V), ∀ b ∈ (univ : Finset V),
      ∀ c ∈ (univ : Finset V), ∀ d ∈ (univ : Finset V),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      C a b → C c d → ¬ C a c → ¬ C b d → False := by
    intro a _ b _ c _ d _ hab hac had hbc hbd hcd hCab hCcd hnac hnbd
    exact hnbd (hno a b c d hab hac had hbc hbd hcd hCab hCcd hnac)
  have hD : D i j := threshold_subset_eq C D hCsym hDsym hCir hDir
    (univ : Finset V).card univ rfl hno' (fun x _ => hdeg x) i (mem_univ i) j (mem_univ j) hCij
  exact hnDij hD
