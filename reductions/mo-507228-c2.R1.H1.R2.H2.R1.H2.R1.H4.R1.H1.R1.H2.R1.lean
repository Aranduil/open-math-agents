import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- Adapt the patch in Section 12e of Patterson's Sun manuscript.
-- Two adjacent pairs supply a seed rectangle in mass and moment.
-- The remaining positions extend its two coordinate intervals.

open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1

def H1 : Prop := ∀ D : ℤ, 2 ≤ D → D ≤ 13 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 310 → 12 ≤ b → b ≤ 310 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 3113510400) ∧ (0 < x ∧ x ∣ 3113510400) ∧
        (0 < y ∧ y ∣ 3113510400) ∧ (0 < t ∧ t ∣ 3113510400) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z

def H2 : Prop := (∀ D : ℤ, 2 ≤ D → D ≤ 13 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 310 → 12 ≤ b → b ≤ 310 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 3113510400) ∧ (0 < x ∧ x ∣ 3113510400) ∧
        (0 < y ∧ y ∣ 3113510400) ∧ (0 < t ∧ t ∣ 3113510400) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z) →
  ∀ (a : Fin 15 → ℕ) (R B : ℕ),
    (univ.filter (fun i => a i ≠ 0)).card ≤ 5 →
    180000 ≤ R → R ≤ 6900000 → 11*R ≤ 2*B → 2*B ≤ 17*R →
    ∃ f : Fin 15 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 3113510400) ∧
      (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

def H3 : Prop := (∀ D : ℤ, 2 ≤ D → D ≤ 13 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 310 → 12 ≤ b → b ≤ 310 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 3113510400) ∧ (0 < x ∧ x ∣ 3113510400) ∧
        (0 < y ∧ y ∣ 3113510400) ∧ (0 < t ∧ t ∣ 3113510400) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z) →
  ∀ (a : Fin 15 → ℕ) (R B : ℕ),
    (univ.filter (fun i => a i ≠ 0)).card ≤ 4 →
    ((550000 ≤ R ∧ R ≤ 25000000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 17*R) ∨
     (680000 ≤ R ∧ R ≤ 14000000 ∧ 10*R ≤ 2*B ∧ 2*B ≤ 18*R)) →
    ∃ f : Fin 15 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 3113510400) ∧
      (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

def H4 : Prop := (∀ D : ℤ, 2 ≤ D → D ≤ 13 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 310 → 12 ≤ b → b ≤ 310 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 3113510400) ∧ (0 < x ∧ x ∣ 3113510400) ∧
        (0 < y ∧ y ∣ 3113510400) ∧ (0 < t ∧ t ∣ 3113510400) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z) →
  ∀ (a : Fin 15 → ℕ) (R B : ℕ),
    (univ.filter (fun i => a i ≠ 0)).card ≤ 3 →
    900000 ≤ R → R ≤ 190000000 → 8*R ≤ 2*B → 2*B ≤ 20*R →
    ∃ f : Fin 15 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 3113510400) ∧
      (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro h x y z a R B q
  rcases q with ⟨p,l,u,v,w⟩ | ⟨p,c⟩ | ⟨p,c⟩ | ⟨p,l,u,v,w⟩
  · exact x h a R B p l u v w
  · exact y h a R B p (.inl c)
  · exact y h a R B p (.inr c)
  · exact z h a R B p l u v w

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
