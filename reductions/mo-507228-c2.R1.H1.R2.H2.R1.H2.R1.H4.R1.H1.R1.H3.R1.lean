import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- Adapt the patch in Section 12e of Patterson's Sun manuscript.
-- Two adjacent pairs supply a seed rectangle in mass and moment.
-- The remaining positions extend its two coordinate intervals.

open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1

def H1 : Prop := ∀ D : ℤ, 2 ≤ D → D ≤ 13 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 208 → 12 ≤ b → b ≤ 208 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 239500800) ∧ (0 < x ∧ x ∣ 239500800) ∧
        (0 < y ∧ y ∣ 239500800) ∧ (0 < t ∧ t ∣ 239500800) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z

-- On the four original sites we can exclude the factor 13 from
-- every coefficient. Some of the six remaining sites also exclude
-- that factor, so a single construction works for several marks.
def H2 : Prop := (∀ D : ℤ, 2 ≤ D → D ≤ 13 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 208 → 12 ≤ b → b ≤ 208 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 239500800) ∧ (0 < x ∧ x ∣ 239500800) ∧
        (0 < y ∧ y ∣ 239500800) ∧ (0 < t ∧ t ∣ 239500800) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z) →
  ∀ (a : Fin 15 → ℕ) (R B : ℕ) (t : Fin 15),
    (univ.filter (fun i => a i ≠ 0)).card = 5 →
    180000 ≤ R → R ≤ 2200000 → 12*R ≤ 2*B → 2*B ≤ 16*R →
    2 ≤ t.val → t.val ≤ 12 → a t = 0 →
    ∃ f : Fin 15 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 3113510400) ∧
      f t ∣ 239500800 ∧ (∀ i, a i ≠ 0 → f i = 0) ∧
      (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

def H3 : Prop := (∀ D : ℤ, 2 ≤ D → D ≤ 13 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 208 → 12 ≤ b → b ≤ 208 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 239500800) ∧ (0 < x ∧ x ∣ 239500800) ∧
        (0 < y ∧ y ∣ 239500800) ∧ (0 < t ∧ t ∣ 239500800) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z) →
  ∀ (a : Fin 15 → ℕ) (R B : ℕ) (t : Fin 15),
    (univ.filter (fun i => a i ≠ 0)).card = 5 →
    2200001 ≤ R → R ≤ 5900000 → 12*R ≤ 2*B → 2*B ≤ 16*R →
    2 ≤ t.val → t.val ≤ 12 → a t = 0 →
    ∃ f : Fin 15 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 3113510400) ∧
      f t ∣ 239500800 ∧ (∀ i, a i ≠ 0 → f i = 0) ∧
      (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

theorem main : H1 → H2 → H3 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro h x y a R B t paid lo hi u v
  by_cases r : R ≤ 2200000
  · exact x h a R B t paid lo r u v
  exact y h a R B t paid (by omega) hi u v

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
