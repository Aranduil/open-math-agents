import OMAReductions.R_max_minimal_dominating_sets_R2
import Mathlib

/- Count on neighbor-closed sets. The global deletion hypothesis is kept
on G, since a component need not inherit it. A minimal nonempty closed
set is a component; the two tasks distinguish its maximum degree. -/
namespace OMA.R_max_minimal_dominating_sets_R2_H2_R1
open Finset OMA.S_max_minimal_dominating_sets
open scoped Classical

/-- Components of maximum degree at most three. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ (∃ X : Finset (Fin n), X.card ≤ n / 183 ∧
      ∀ V ⊆ Xᶜ, V.Nonempty → ∃ s ∈ V,
        ∀ x ∈ V, G.Adj s x → ∀ y ∈ V, G.Adj s y → x ≠ y → G.Adj x y) →
    let Closed := fun S : Finset (Fin n) => ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S
    let dom := fun S D : Finset (Fin n) => ∀ v ∈ S, v ∈ D ∨ ∃ u ∈ D, G.Adj u v
    ∀ S : Finset (Fin n), S.Nonempty → Closed S →
      (∀ A ⊂ S, A.Nonempty → ¬ Closed A) →
      (∀ x ∈ S, (S.filter (G.Adj x)).card ≤ 3) →
      (univ.filter fun D => D ⊆ S ∧ dom S D ∧ ∀ v ∈ D, ¬ dom S (D.erase v)).card ^ 6 ≤
        15 ^ S.card

/-- Components containing a vertex of degree at least four. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ (∃ X : Finset (Fin n), X.card ≤ n / 183 ∧
      ∀ V ⊆ Xᶜ, V.Nonempty → ∃ s ∈ V,
        ∀ x ∈ V, G.Adj s x → ∀ y ∈ V, G.Adj s y → x ≠ y → G.Adj x y) →
    let Closed := fun S : Finset (Fin n) => ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S
    let dom := fun S D : Finset (Fin n) => ∀ v ∈ S, v ∈ D ∨ ∃ u ∈ D, G.Adj u v
    ∀ S : Finset (Fin n), S.Nonempty → Closed S →
      (∀ A ⊂ S, A.Nonempty → ¬ Closed A) →
      (∃ x ∈ S, 3 < (S.filter (G.Adj x)).card) →
      (univ.filter fun D => D ⊆ S ∧ dom S D ∧ ∀ v ∈ D, ¬ dom S (D.erase v)).card ^ 6 ≤
        15 ^ S.card

theorem main : H1 → H2 → OMA.R_max_minimal_dominating_sets_R2.H2 := by
  intro h₁ h₂ n G bad
  let Closed := fun S : Finset (Fin n) => ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S
  let dom := fun S D : Finset (Fin n) => ∀ v ∈ S, v ∈ D ∨ ∃ u ∈ D, G.Adj u v
  let fam := fun S : Finset (Fin n) =>
    univ.filter fun D => D ⊆ S ∧ dom S D ∧ ∀ v ∈ D, ¬ dom S (D.erase v)
  have spec (S D) : D ∈ fam S ↔ D ⊆ S ∧ dom S D ∧ ∀ v ∈ D, ¬ dom S (D.erase v) := by
    simp only [fam,mem_filter,mem_univ,true_and]
  have restrict (S A D) (ha : A ⊆ S) (cl : Closed A) (hd : D ∈ fam S) :
      D ∩ A ∈ fam A := by
    obtain ⟨_,hits,mini⟩ := (spec S D).mp hd
    refine (spec _ _).mpr ⟨inter_subset_right,?_,?_⟩
    · intro v hv
      rcases hits v (ha hv) with hvd | ⟨u,hu,h⟩
      · exact Or.inl (mem_inter.mpr ⟨hvd,hv⟩)
      · exact Or.inr ⟨u,mem_inter.mpr ⟨hu,cl v hv u h.symm⟩,h⟩
    · intro x hx hdel
      obtain ⟨xd,xa⟩ := mem_inter.mp hx
      apply mini x xd
      intro v hv
      by_cases va : v ∈ A
      · have sub : (D ∩ A).erase x ⊆ D.erase x := by
          intro y hy
          obtain ⟨ne,hy⟩ := mem_erase.mp hy
          exact mem_erase.mpr ⟨ne,(mem_inter.mp hy).1⟩
        rcases hdel v va with t | ⟨u,hu,h⟩
        · exact Or.inl (sub t)
        · exact Or.inr ⟨u,sub hu,h⟩
      · rcases hits v hv with t | ⟨u,hu,h⟩
        · exact Or.inl (mem_erase.mpr ⟨fun e => va (e.symm ▸ xa),t⟩)
        · have hne : u ≠ x := by
            rintro rfl
            exact va (cl u xa v h)
          exact Or.inr ⟨u,mem_erase.mpr ⟨hne,hu⟩,h⟩
  have bound (S : Finset (Fin n)) (hs : Closed S) : (fam S).card ^ 6 ≤ 15 ^ S.card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl | ne
      · have sub : fam ∅ ⊆ {∅} := by
          intro D hd
          exact mem_singleton.mpr (subset_empty.mp ((spec _ _).mp hd).1)
        simpa using Nat.pow_le_pow_left (card_le_card sub) 6
      by_cases atom : ∀ A ⊂ S, A.Nonempty → ¬ Closed A
      · by_cases small : ∀ x ∈ S, (S.filter (G.Adj x)).card ≤ 3
        · exact h₁ n G bad S ne hs atom small
        · push Not at small
          exact h₂ n G bad S ne hs atom small
      push Not at atom
      obtain ⟨A,ha,na,ca⟩ := atom
      let B := S \ A
      have hb : B ⊂ S := sdiff_ssubset ha.1 na
      have cb : Closed B := by
        intro x hx y hxy
        obtain ⟨xs,xa⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨hs x xs y hxy,fun ya => xa (ca y ya x hxy.symm)⟩
      have recov (D) (hd : D ∈ fam S) : (D ∩ B) ∪ (D ∩ A) = D := by
        rw [← inter_union_distrib_left, show B ∪ A = S from sdiff_union_of_subset ha.1]
        exact inter_eq_left.mpr ((spec S D).mp hd).1
      have hcard : (fam S).card ≤ ((fam B) ×ˢ (fam A)).card := by
        refine card_le_card_of_injOn (fun D => (D ∩ B,D ∩ A)) ?_ ?_
        · exact fun D hd => mem_product.mpr
            ⟨restrict S B D hb.1 cb hd,restrict S A D ha.1 ca hd⟩
        · intro D hd E he heq
          have eq := congrArg (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ∪ p.2) heq
          exact (recov D hd).symm.trans (eq.trans (recov E he))
      rw [card_product] at hcard
      apply (Nat.pow_le_pow_left hcard 6).trans
      rw [mul_pow, ← card_sdiff_add_card_eq_card ha.1, pow_add]
      exact Nat.mul_le_mul (ih B hb cb) (ih A ha ca)
  have e : fam univ = univ.filter (OMA.S_max_minimal_dominating_sets.Minimal G) := by
    ext D
    simp [spec,OMA.S_max_minimal_dominating_sets.Minimal,dom,Dominates]
  have t := bound univ (fun _ _ _ _ => mem_univ _)
  rw [e,card_univ,Fintype.card_fin] at t
  exact t

end OMA.R_max_minimal_dominating_sets_R2_H2_R1

