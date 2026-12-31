import OMAReductions.R_oeis_a389335_R2

/- 九边形弦上的二染色引理同时处理五阶和七阶的缺色集上界。再用后者推出七阶结论。 -/
namespace OMA.R_oeis_a389335_R2_H2_R1

def H1 : Prop :=
  (∀ c : Fin 17 → Fin 17 → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin 5 → Fin 17) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 5, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k) ∧
  (∀ c : Fin 25 → Fin 25 → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin 7 → Fin 25) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) = k) →
    ∀ (r : Fin 3) (A : Finset (Fin 25)),
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → c a b ≠ r) → A.card ≤ 10)

def H2 : Prop :=
  (∀ c : Fin 25 → Fin 25 → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin 7 → Fin 25) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) = k) →
    ∀ (r : Fin 3) (A : Finset (Fin 25)),
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → c a b ≠ r) → A.card ≤ 10) →
  ∀ c : Fin 25 → Fin 25 → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin 7 → Fin 25) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 7, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k

theorem main : H1 → H2 → OMA.R_oeis_a389335_R2.H2 := by
  intro a b
  exact ⟨a.1, b a.2⟩

end OMA.R_oeis_a389335_R2_H2_R1
