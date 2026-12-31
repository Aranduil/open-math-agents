import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H3_R1

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- Partition the exact free support according to whether its two
-- innermost distinct reflected positions have the same membership.
-- Both conditions are preserved by reflection.

open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1

def H1 : Prop := (∀ D : ℤ, 2 ≤ D → D ≤ 14 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 310 → 12 ≤ b → b ≤ 310 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 12454041600) ∧ (0 < x ∧ x ∣ 12454041600) ∧
        (0 < y ∧ y ∣ 12454041600) ∧ (0 < t ∧ t ∣ 12454041600) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z) →
    ∀ (a : Fin 16 → ℕ) (R B : ℕ),
    (univ.filter (fun i => a i ≠ 0)).card ≤ 5 →
    1000000 ≤ R → R ≤ 26000000 → 11*R ≤ 2*B → 2*B ≤ 19*R →
    ∀ s : Finset (Fin 16), s ⊆ univ.filter (fun i => a i = 0) → s.card = 11 →
    ((8 : Fin 16) ∈ s ↔ (7 : Fin 16) ∈ s) →
    ∃ f : Fin 16 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 12454041600) ∧
      (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

def H2 : Prop := (∀ D : ℤ, 2 ≤ D → D ≤ 14 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 310 → 12 ≤ b → b ≤ 310 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 12454041600) ∧ (0 < x ∧ x ∣ 12454041600) ∧
        (0 < y ∧ y ∣ 12454041600) ∧ (0 < t ∧ t ∣ 12454041600) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z) →
    ∀ (a : Fin 16 → ℕ) (R B : ℕ),
    (univ.filter (fun i => a i ≠ 0)).card ≤ 5 →
    1000000 ≤ R → R ≤ 26000000 → 11*R ≤ 2*B → 2*B ≤ 19*R →
    ∀ s : Finset (Fin 16), s ⊆ univ.filter (fun i => a i = 0) → s.card = 11 →
    ¬ ((8 : Fin 16) ∈ s ↔ (7 : Fin 16) ∈ s) →
    ∃ f : Fin 16 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 12454041600) ∧
      (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

theorem main : H1 → H2 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro x y p a R B paid lo hi l u
  have size := card_filter_add_card_filter_not (s := univ) (fun i => a i = 0)
  rw [card_fin] at size
  change (univ.filter (fun i => a i = 0)).card + (univ.filter (fun i => a i ≠ 0)).card = 16 at size
  have room : 11 ≤ (univ.filter (fun i => a i = 0)).card := by omega
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq room
  by_cases h : ((8 : Fin 16) ∈ s ↔ (7 : Fin 16) ∈ s)
  · exact x p a R B paid lo hi l u s hs hc h
  exact y p a R B paid lo hi l u s hs hc h

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
