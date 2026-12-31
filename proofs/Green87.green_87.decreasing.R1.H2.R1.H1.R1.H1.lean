import OMAReductions.R_Green87_green_87_decreasing_R1_H2_R1_H1_R1
import Mathlib.GroupTheory.Perm.Centralizer

/-
# Cycle-through-zero recurrence for joint fixed-set permutation counts

Proves `OMA.R_Green87_green_87_decreasing_R1_H2_R1_H1_R1.H1` (from the reduction by `@czm111111`,
PR `#388619`). The single-cycle decomposition of `Equiv.Perm (Fin (n + 1))` by the orbit of `0`
adapts the cycle-counting setup of `proofs/Green87.green_87.variants.exists_tendsto.lean`
(@prestoncoleman96, PR #139477, following @marcusbuffett, PR #1611) to an exact joint-event equivalence for arbitrary finite target sets `S : Finset ℕ`.
-/

-- Step Green87.green_87.decreasing.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Green87.green_87.decreasing.R1.H2.R1.H1.R1
-- Credit: @bdolan02

section
open Equiv Finset
open scoped BigOperators Nat Classical

private def Q {V : Type*} (S : Finset ℕ) (f : Perm V) : Prop :=
  ∃ B : Finset V, B.card ∈ S ∧ ∀ x, f x ∈ B ↔ x ∈ B

private lemma fix_iff {n : ℕ} (S : Finset ℕ) (f : Perm (Fin n)) :
    (∃ k ∈ S, Green87.FixesSet f k) ↔ Q S f :=
  ⟨fun ⟨_, hk, s, hs, h⟩ => ⟨s, hs ▸ hk, fun x => by
      simpa [h] using f.injective.mem_finset_image (a := x) (s := s)⟩,
   fun ⟨s, hs, h⟩ => ⟨_, hs, s, rfl, eq_of_subset_of_card_le (image_subset_iff.2 fun x => (h x).2)
      (card_image_of_injective _ f.injective).ge⟩⟩

private lemma inv_cyc {V : Type*} {f : Perm V} {S : Finset V} (h : ∀ y, f y ∈ S ↔ y ∈ S)
    {x y : V} (hc : f.SameCycle x y) (hx : x ∈ S) : y ∈ S := by
  obtain ⟨i, rfl⟩ := hc
  exact ((f.bijOn h).perm_zpow i).mapsTo hx

private lemma cyc_card (W : Type*) [Fintype W] [Nonempty W] :
    Nat.card {f : Perm W // ∀ x y, f.SameCycle x y} = (Fintype.card W - 1)! := by
  rcases le_or_gt (Fintype.card W) 1 with h | h
  · have := Fintype.card_le_one_iff_subsingleton.1 h
    have := Fintype.card_pos (α := W)
    rw [show Fintype.card W = 1 by omega]
    exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨1, fun x y => (Subsingleton.elim x y).sameCycle _⟩⟩
  have := Fintype.one_lt_card_iff_nontrivial.1 h
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun f : Perm W => f.cycleType = {Fintype.card W}) ?_),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Perm.card_of_cycleType_singleton h le_rfl,
    Nat.choose_self, mul_one]
  refine fun f => ⟨fun hf => ?_, fun hf x y => ?_⟩
  · have hm (x : W) : f x ≠ x := fun he => by
      obtain ⟨y, hy⟩ := exists_ne x
      exact hy ((hf x y).eq_of_left he).symm
    obtain ⟨x⟩ := ‹Nonempty W›
    rw [Perm.IsCycle.cycleType ⟨x, hm x, fun y _ => hf x y⟩,
      eq_univ_of_forall fun y => Perm.mem_support.2 (hm y), card_univ]
  · have hs : f.support = univ :=
      (card_eq_iff_eq_univ _).1 (by rw [← f.sum_cycleType, hf, Multiset.sum_singleton])
    have hm (z) : f z ≠ z := Perm.mem_support.1 (hs ▸ mem_univ z)
    exact (Perm.card_cycleType_eq_one.1 (by rw [hf]; rfl)).sameCycle (hm x) (hm y)

theorem OMA.solution : OMA.R_Green87_green_87_decreasing_R1_H2_R1_H1_R1.H1 := by
  intro n S
  let U j (T : Finset ℕ) := T ∪ (T.filter (j ≤ ·)).image (· - j)
  simp only [fix_iff]
  let O (f : Perm (Fin (n + 1))) := (univ.filter (f.SameCycle 0)).erase 0
  have hsl (T : Finset (Fin (n + 1))) (hT : T ∈ (univ.erase 0).powerset) :
      Nat.card {f // Q S f ∧ O f = T} =
        T.card ! * Nat.card {g : Perm (Fin (n - T.card)) // Q (U (T.card + 1) S) g} := by
    have h0 : 0 ∉ T := fun h => by simpa using mem_powerset.1 hT h
    let C := insert 0 T
    have hC : C.card = T.card + 1 := card_insert_of_notMem h0
    have x0 : 0 ∈ C := mem_insert_self ..
    have : Nonempty C := ⟨⟨0, x0⟩⟩
    let e : Fin (n - T.card) ≃ {y // y ∉ C} := (Fintype.equivFinOfCardEq (by simp [hC])).symm
    have hn (r) : (e r).1 ∉ C := (e r).2
    let jn (c : Perm C) (g : Perm (Fin (n - T.card))) := Perm.subtypeCongr c (e.permCongr g)
    have jmem (c g y) : jn c g y ∈ C ↔ y ∈ C := by
      by_cases hy : y ∈ C <;> simp [jn, hy, hn]
    have hO (c : Perm C) (hc : ∀ a b, c.SameCycle a b) (g) : O (jn c g) = T := by
      have h (y) : (jn c g).SameCycle 0 y ↔ y ∈ C := by
        refine ⟨fun h => inv_cyc (jmem c g) h x0, fun hy => ?_⟩
        have : (jn c g).subtypePerm (jmem c g) = c := by ext; simp [jn]
        exact Perm.sameCycle_subtypePerm.1 (this ▸ hc ⟨0, x0⟩ ⟨y, hy⟩)
      ext y
      by_cases hy : y = 0 <;> simp [O, h, C, hy, h0]
    have hQ (c : Perm C) (hc : ∀ a b, c.SameCycle a b) (g) :
        Q S (jn c g) ↔ Q (U (T.card + 1) S) g := by
      constructor
      · rintro ⟨B, hB, hin⟩
        have all (y z : C) (h : y.1 ∈ B) : z.1 ∈ B :=
          mem_subtype.1 (inv_cyc (S := B.subtype (· ∈ C)) (fun w => by simpa [jn] using hin w)
            (hc y z) (mem_subtype.2 h))
        refine ⟨(B.subtype (· ∉ C)).map e.symm.toEmbedding, ?_, fun r => by simpa [jn] using hin (e r)⟩
        rw [card_map, card_subtype, ← sdiff_eq_filter]
        by_cases h : 0 ∈ B
        · have hCB : C ⊆ B := fun z hz => all ⟨0, x0⟩ ⟨z, hz⟩ h
          refine mem_union_right _ (mem_image.2 ⟨_, mem_filter.2 ⟨hB, hC ▸ card_le_card hCB⟩, ?_⟩)
          rw [card_sdiff_of_subset hCB, hC]
        · have hd : Disjoint B C := disjoint_left.2 fun z hz hzC => h (all ⟨z, hzC⟩ ⟨0, x0⟩ hz)
          rw [sdiff_eq_self_of_disjoint hd]
          exact mem_union_left _ hB
      · rintro ⟨B, hB, hin⟩
        let E := B.image fun r => (e r).1
        have hd : ∀ y ∈ E, y ∉ C := forall_mem_image.2 fun r _ => hn r
        have hE1 : E.card = B.card := card_image_of_injective _ (Subtype.val_injective.comp e.injective)
        have hE (y) : jn c g y ∈ E ↔ y ∈ E := by
          by_cases hy : y ∈ C
          · exact iff_of_false (fun h => hd _ h ((jmem c g y).2 hy)) (hd _ · hy)
          · obtain ⟨r, hr⟩ := e.surjective ⟨y, hy⟩
            obtain rfl : (e r).1 = y := congrArg Subtype.val hr
            simp [E, jn, Subtype.val_inj, hin]
        rcases mem_union.1 hB with h | h
        · exact ⟨E, hE1 ▸ h, hE⟩
        · obtain ⟨k, hk, hk'⟩ := mem_image.1 h
          obtain ⟨hkS, hle⟩ := mem_filter.1 hk
          refine ⟨C ∪ E, ?_, fun y => by simp only [mem_union, jmem, hE]⟩
          rw [card_union_of_disjoint (disjoint_right.2 hd), hC, hE1]
          convert hkS using 1
          omega
    rw [show T.card ! = Nat.card {c : Perm C // ∀ a b, c.SameCycle a b} by rw [cyc_card, Fintype.card_coe, hC]; rfl,
      ← Nat.card_prod]
    refine (Nat.card_eq_of_bijective (β := {f // Q S f ∧ O f = T})
      (fun a : {c : Perm C // ∀ a b, c.SameCycle a b} × {g // Q (U (T.card + 1) S) g} =>
        ⟨jn a.1.1 a.2.1, (hQ _ a.1.2 _).2 a.2.2, hO _ a.1.2 _⟩) ⟨?_, ?_⟩).symm
    · rintro ⟨⟨c, _⟩, g, _⟩ ⟨⟨c', _⟩, g', _⟩ h
      have := @Perm.subtypeCongrHom_injective _ (· ∈ C) _ (c, e.permCongr g) (c', e.permCongr g')
        (congrArg Subtype.val h)
      simp_all
    · rintro ⟨f, hf, hfT⟩
      have hCi (y) : y ∈ C ↔ f.SameCycle 0 y := by
        by_cases hy : y = 0 <;> simp [C, ← hfT, O, hy, Perm.SameCycle.refl]
      have hm (y) : f y ∈ C ↔ y ∈ C := by simp [hCi]
      let c : Perm C := f.subtypePerm hm
      let g := e.symm.permCongr (f.subtypePerm fun y => not_congr (hm y))
      have hj : jn c g = f := by
        ext y; by_cases hy : y ∈ C <;> simp [jn, c, g, hy]
      have hc (a b) : c.SameCycle a b :=
        Perm.sameCycle_subtypePerm.2 (((hCi _).1 a.2).symm.trans ((hCi _).1 b.2))
      exact ⟨(⟨c, hc⟩, ⟨g, (hQ c hc g).1 (by rwa [hj])⟩), Subtype.ext hj⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_eq_sum_card_fiberwise (f := O) (t := (univ.erase 0).powerset)
      fun _ _ => mem_powerset.2 (erase_subset_erase _ (subset_univ _))]
  simp only [filter_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rw [sum_congr rfl hsl, sum_powerset_apply_card
      (fun j => j ! * Nat.card {g : Perm (Fin (n - j)) // Q (U (j + 1) S) g}),
    card_erase_of_mem (mem_univ _), card_fin, Nat.add_sub_cancel]
  refine sum_congr rfl fun j hj => ?_
  rw [smul_eq_mul, ← mul_assoc, mul_comm (n.choose j), ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_div (mem_range_succ_iff.1 hj)]

end
