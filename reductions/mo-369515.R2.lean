import OMAStatements.S_mo_369515

/-! Factor the Boolean zeta symmetrization into its two complement sectors.
Richard Stanley identified the complement symmetry in MathOverflow 369515.
The disjointness matrix gives explicit half-size sector matrices. -/

namespace BooleanSectors
open OMA.S_mo_369515
open Matrix

private abbrev S (n : ℕ) := Finset (Fin n)

private def coords (n : ℕ) : S (n+1) ≃o S n × Finset (Fin 1) :=
  let e : Fin (n+1) ≃ Fin n ⊕ Fin 1 := finSumFinEquiv.symm
  let h : S (n+1) ≃o Finset (Fin n ⊕ Fin 1) :=
    { toEquiv := e.finsetCongr
      map_rel_iff' := by intro a b; exact Finset.map_subset_map }
  h.trans Finset.sumEquiv

private def tagged (n : ℕ) : (S n ⊕ S n) ≃ S n × Finset (Fin 1) where
  toFun := Sum.elim (fun s => (s,∅)) (fun s => (sᶜ,Finset.univ))
  invFun := fun (s,t) => if t = ∅ then .inl s else .inr sᶜ
  left_inv := by rintro (s|s) <;> simp
  right_inv := by
    rintro ⟨s,t⟩
    have h : ∀ u : Finset (Fin 1), u = ∅ ∨ u = Finset.univ := by decide
    rcases h t with rfl|rfl <;> simp

private def disj (n : ℕ) : Matrix (S n) (S n) ℚ :=
  fun a b => if Disjoint a b then 1 else 0

private lemma characteristic_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℚ) :
    (fromBlocks A B B A).charpoly = (A+B).charpoly * (A-B).charpoly := by
  let P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ := fromBlocks 1 0 1 1
  let Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ := fromBlocks 1 0 (-1) 1
  have inv : P*Q = 1 := by simp [P,Q,fromBlocks_multiply]
  have block : Q * fromBlocks A B B A * P = fromBlocks (A+B) B 0 (A-B) := by
    simp [P,Q,fromBlocks_multiply,sub_eq_add_neg]; abel
  calc
    _ = ((Q * fromBlocks A B B A)*P).charpoly := by
      rw [charpoly_mul_comm, ← mul_assoc, inv, one_mul]
    _ = _ := by rw [block, charpoly_fromBlocks_zero₂₁]

theorem factor_charpoly (n : ℕ) :
    (M (n+1)).charpoly = (M n + disj n).charpoly * (M n - disj n).charpoly := by
  let o := coords n
  let e := o.toEquiv.trans (tagged n).symm
  have sub (a b : S n × Finset (Fin 1)) :
      o.symm a ⊆ o.symm b ↔ a.1 ⊆ b.1 ∧ a.2 ⊆ b.2 := o.symm.le_iff_le
  have h : Matrix.reindex e e (M (n+1)) = fromBlocks (M n) (disj n) (disj n) (M n) := by
    ext i j
    change M (n+1) (o.symm (tagged n i)) (o.symm (tagged n j)) = _
    rcases i with a|a <;> rcases j with b|b <;>
      simp [tagged, M, C, disj, sub,
        Finset.subset_compl_iff_disjoint_right, add_comm]
    by_cases hab : Disjoint a b
    · rw [if_pos hab.symm, if_pos hab]
    · have hba : ¬ Disjoint b a := fun h => hab h.symm
      rw [if_neg hba, if_neg hab]
  rw [← Matrix.charpoly_reindex e, h, characteristic_blocks]

end BooleanSectors
namespace OMA.R_mo_369515_R2
open OMA.S_mo_369515 UniqueFactorizationMonoid

/-- Total factor count in the two complement sectors, counting a shared factor twice. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  let D : Matrix (Finset (Fin n)) (Finset (Fin n)) ℚ := fun s t => if Disjoint s t then 1 else 0
  (normalizedFactors (M n + D).charpoly).toFinset.card +
    (normalizedFactors (M n - D).charpoly).toFinset.card = n + 2 + (if n = 1 then 0 else 2)

/-- The only overlap to account for has size two from Boolean rank three onward. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  let D : Matrix (Finset (Fin n)) (Finset (Fin n)) ℚ := fun s t => if Disjoint s t then 1 else 0
  ((normalizedFactors (M n + D).charpoly).toFinset ∩
    (normalizedFactors (M n - D).charpoly).toFinset).card = (if n = 1 then 0 else 2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_369515.main := by
  intro h₁ h₂ n h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hn : 1 ≤ n := by omega
  have total := h₁ n hn
  have overlap := h₂ n hn
  let D := BooleanSectors.disj n
  let A := (normalizedFactors (M n + D).charpoly).toFinset
  let B := (normalizedFactors (M n - D).charpoly).toFinset
  change A.card + B.card = _ at total
  change (A ∩ B).card = _ at overlap
  rw [BooleanSectors.factor_charpoly n, normalizedFactors_mul
      (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero,
      Multiset.toFinset_add]
  change (A ∪ B).card = n + 1 + 1
  have := Finset.card_union_add_card_inter A B
  omega
end OMA.R_mo_369515_R2
