import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- The four-site patch adapts Section 12e of Patterson's Sun manuscript.
-- Two adjacent pairs make a small integer box. Each remaining free
-- site changes one of the two directions and extends that box along
-- a list of divisors with overlapping translates. The three cases
-- require different numbers of sites and ranges of mass.

open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H3_R1

def H1 : Prop := ∀ D : ℤ, 2 ≤ D → D ≤ 14 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 310 → 12 ≤ b → b ≤ 310 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 12454041600) ∧ (0 < x ∧ x ∣ 12454041600) ∧
        (0 < y ∧ y ∣ 12454041600) ∧ (0 < t ∧ t ∣ 12454041600) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z

def H2 : Prop := (∀ D : ℤ, 2 ≤ D → D ≤ 14 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 310 → 12 ≤ b → b ≤ 310 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 12454041600) ∧ (0 < x ∧ x ∣ 12454041600) ∧
        (0 < y ∧ y ∣ 12454041600) ∧ (0 < t ∧ t ∣ 12454041600) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z) →
    ∀ (a : Fin 16 → ℕ) (R B : ℕ),
    (univ.filter (fun i => a i ≠ 0)).card ≤ 6 →
    1500000 ≤ R → R ≤ 9800000 → 13*R ≤ 2*B → 2*B ≤ 17*R →
    ∃ f : Fin 16 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 12454041600) ∧
      (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

def H3 : Prop := (∀ D : ℤ, 2 ≤ D → D ≤ 14 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 310 → 12 ≤ b → b ≤ 310 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 12454041600) ∧ (0 < x ∧ x ∣ 12454041600) ∧
        (0 < y ∧ y ∣ 12454041600) ∧ (0 < t ∧ t ∣ 12454041600) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z) →
    ∀ (a : Fin 16 → ℕ) (R B : ℕ),
    (univ.filter (fun i => a i ≠ 0)).card ≤ 5 →
    1000000 ≤ R → R ≤ 26000000 → 11*R ≤ 2*B → 2*B ≤ 19*R →
    ∃ f : Fin 16 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 12454041600) ∧
      (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

def H4 : Prop := (∀ D : ℤ, 2 ≤ D → D ≤ 14 →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ 310 → 12 ≤ b → b ≤ 310 →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ 12454041600) ∧ (0 < x ∧ x ∣ 12454041600) ∧
        (0 < y ∧ y ∣ 12454041600) ∧ (0 < t ∧ t ∣ 12454041600) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z) →
    ∀ (a : Fin 16 → ℕ) (R B : ℕ),
    (univ.filter (fun i => a i ≠ 0)).card ≤ 4 →
    2000000 ≤ R → R ≤ 300000000 → 9*R ≤ 2*B → 2*B ≤ 21*R →
    ∃ f : Fin 16 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 12454041600) ∧
      (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1.H3 := by
  intro h x y z a R B q
  rcases q with ⟨p,l,u,v,w⟩ | ⟨p,l,u,v,w⟩ | ⟨p,l,u,v,w⟩
  · exact x h a R B p l u v w
  · exact y h a R B p l u v w
  · exact z h a R B p l u v w

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H3_R1
