import OMAReductions.R_arxiv_2008_00573_R3_H1_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2008_00573_R3_H1_R1_H1

open Finset OMA.S_arxiv_2008_00573

theorem card_stub {V : Type} [Fintype V] [DecidableEq V] (a : V → ℕ) (v : V) :
    (univ.filter fun x : Σ i, Fin (a i) => x.1 = v).card = a v := by
  rw [card_filter, Fintype.sum_sigma]
  simp [apply_ite]

theorem extend_witness : OMA.R_arxiv_2008_00573_R3_H1_R1.H1 := by
  intro n m
  dsimp only
  intro k e a d b t has hbs hds hts hvd hfd hcmp ⟨p, q, v, f, hp, hq, hm, hl, hv, hf, he, hc, hg⟩
  choose A hA using fun i => (hvd i).2
  choose B hB using fun j => (hfd j).2
  obtain rfl : d = fun i => a i + (A i + A i) := funext fun i => by
    have := (hvd i).1; have := hA i; omega
  obtain rfl : t = fun j => b j + (B j + B j) := funext fun j => by
    have := (hfd j).1; have := hB j; omega
  simp only [sum_add_distrib] at hds hts hcmp
  have hall (s : Finset (Σ i, Fin (A i))) : s.card ≤
      (univ.filter fun y : Σ j, Fin (B j) => ∃ x ∈ s, ∃ z, v z = x.1 ∧ f z = y.1).card := by
    let I := s.image Sigma.fst
    let J := (univ.filter fun z => v z ∈ I).image f
    have h1 := card_le_card (show (univ.filter fun z => v z ∈ I) ⊆ univ.filter fun z => f z ∈ J from
      fun z hz => mem_filter.2 ⟨mem_univ _, mem_image_of_mem f hz⟩)
    simp only [← sum_card_fiberwise_eq_card_filter, hv, hf, ← mul_sum] at h1
    have h2 := hcmp I J (by omega)
    have h3 := card_le_card (show s ⊆ I.sigma fun _ => univ from
      fun x hx => mem_sigma.2 ⟨mem_image_of_mem _ hx, mem_univ _⟩)
    have h4 : (univ.filter fun y : Σ j, Fin (B j) => ∃ x ∈ s, ∃ z, v z = x.1 ∧ f z = y.1) =
        J.sigma fun _ => univ := by
      ext y
      simp [I, J]
    simp only [h4, card_sigma, card_univ, Fintype.card_fin] at h3 ⊢
    omega
  obtain ⟨g, hgi, hgr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective _).1 hall
  let M := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hgi, by simp; omega⟩)
  choose c hcv hcf using hgr
  let i : Flag k ⊕ ((Σ i, Fin (A i)) × Bool × Bool) ≃ Flag e :=
    Fintype.equivOfCardEq (by simp; omega)
  let σ := Sum.map p fun s : (Σ i, Fin (A i)) × Bool × Bool => (s.1, s.2.1, !s.2.2)
  let τ := Sum.map q fun s : (Σ i, Fin (A i)) × Bool × Bool => (s.1, !s.2.1, s.2.2)
  let r : Flag k ⊕ ((Σ i, Fin (A i)) × Bool × Bool) → Flag k := Sum.elim id fun s => c s.1
  have hcount {L : Type} [DecidableEq L] (h : Flag k → L) (l : L) :
      (univ.filter fun x => h (r (i.symm x)) = l).card =
      (univ.filter fun y => h y = l).card + 4 * (univ.filter fun s => h (c s) = l).card := by
    rw [card_equiv i.symm (t := (univ.filter fun y => h y = l).disjSum
      ((univ.filter fun s => h (c s) = l) ×ˢ univ)), card_disjSum, card_product]
    · simp [mul_comm]
    · intro x
      cases hx : i.symm x <;> simp [r, hx]
  refine ⟨i ∘ σ ∘ i.symm, i ∘ τ ∘ i.symm, v ∘ r ∘ i.symm, f ∘ r ∘ i.symm,
    i.surjective.forall.2 ?_, i.surjective.forall.2 ?_,
    i.surjective.forall.2 (Sum.forall.2 ⟨fun y => ?_, fun s => ?_⟩),
    i.surjective.forall.2 (Sum.forall.2 ⟨fun y => ?_, fun s => ?_⟩), ?_, ?_, ?_, ?_, ?_⟩
  · rintro (y | s) <;> simp [σ, hp _]
  · rintro (y | s) <;> simp [τ, hq _]
  · simpa [σ, τ] using hm y
  · simp [σ, τ, Prod.ext_iff]
  · simpa [σ, τ, r] using hl y
  · simp [σ, τ, r]
  · intro l
    refine (hcount v l).trans ?_
    simp only [hcv, card_stub, hv]
    omega
  · intro l
    refine (hcount f l).trans ?_
    rw [hf, card_equiv M (t := univ.filter fun y => y.1 = l) (by simp [M, hcf]), card_stub]
    beta_reduce
    omega
  · intro l
    exact (congrArg Even (hcount (fun y => (v y, f y)) l)).mpr ((he l).add (Even.mul_right ⟨2, rfl⟩ _))
  · intro u hu
    have key x : u x = u (i (.inl (r (i.symm x)))) := hu _ _ (by simp [r])
    have hu' y z (h : (v y, f y) = (v z, f z)) : u (i (.inl y)) = u (i (.inl z)) :=
      hu _ _ (by simpa [r] using h)
    refine ⟨fun hs x y h => ?_, fun hs x y h => ?_⟩ <;> rw [key x, key y]
    · exact (hc _ hu').1 (fun y => by simpa [σ] using hs (i (.inl y))) _ _ h
    · exact (hc _ hu').2 (fun y => by simpa [τ] using hs (i (.inl y))) _ _ h
  · intro u hu hu' x y
    have key x : u x = u (i (.inl (r (i.symm x)))) := hu _ _ (by simp [r])
    rw [key x, key y]
    exact hg _ (fun y z h => hu (i (.inl y)) (i (.inl z)) (by simpa [r] using h))
      (fun y z h => hu' (i (.inl y)) (i (.inl z)) (by simpa [r] using h)) _ _

end OMA.P_arxiv_2008_00573_R3_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2008_00573_R3_H1_R1.H1 :=
  OMA.P_arxiv_2008_00573_R3_H1_R1_H1.extend_witness
