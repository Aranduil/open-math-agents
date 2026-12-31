import OMAReductions.R_arxiv_2008_00573_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

section

open Finset OMA.S_arxiv_2008_00573

theorem pad_data {V : Type} [Fintype V] [DecidableEq V] {a d : V → ℕ}
    (h : ∀ i, a i ≤ d i ∧ Even (d i - a i)) :
    ∃ c : V → ℕ, (∀ i, d i = a i + 2 * c i) ∧
      (∀ s : Finset V, ∑ i ∈ s, d i = ∑ i ∈ s, a i + 2 * ∑ i ∈ s, c i) ∧
      ∀ i, #{y : Σ i, Fin (c i) | y.1 = i} = c i := by
  have h' i : ∃ c, d i = a i + 2 * c := by
    obtain ⟨_, c, _⟩ := h i
    exact ⟨c, by omega⟩
  choose c hc using h'
  refine ⟨c, hc, fun s => by simp [hc, sum_add_distrib, mul_sum], fun i => ?_⟩
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.sigmaSubtype i), Fintype.card_fin]

theorem OMA.solution : OMA.R_arxiv_2008_00573_R3_H2_R1_H2_R1.H1 :=
  by
  classical
  rintro n m W k e a d b t has hbs hds hts hvd hfd hcmp
    ⟨p, q, v, f, hp, hq, hm, hl, hv, hf, he, hc, hg, x₀, hx⟩
  obtain ⟨α, ha, sa, ca⟩ := pad_data hvd
  obtain ⟨β, hb, sb, cb⟩ := pad_data hfd
  have hall (s : Finset (Σ i, Fin (α i))) :
      #s ≤ #{y : Σ j, Fin (β j) | ∃ x ∈ s, ∃ z, v z = x.1 ∧ f z = y.1} := by
    let I := s.image Sigma.fst
    let J := image f {z | v z ∈ I}
    have h₁ : #{z | v z ∈ I} ≤ #{z | f z ∈ J} :=
      card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, mem_image_of_mem f hz⟩
    simp only [← sum_card_fiberwise_eq_card_filter, hv, hf, ← mul_sum] at h₁
    have h₂ := hcmp I J (by omega)
    rw [sa, sb] at h₂
    calc #s ≤ #(I.sigma fun i => (univ : Finset (Fin (α i)))) :=
          card_le_card fun x hx => mem_sigma.2 ⟨mem_image_of_mem _ hx, mem_univ _⟩
      _ ≤ #(J.sigma fun j => (univ : Finset (Fin (β j)))) := by simp; omega
      _ ≤ _ := card_le_card fun y hy => by
        simp only [J, I, mem_sigma, mem_image, mem_filter, mem_univ, true_and, and_true] at hy ⊢
        obtain ⟨z, ⟨x, hx, h⟩, hz⟩ := hy
        exact ⟨x, hx, z, h.symm, hz⟩
  obtain ⟨M, hMi, hM⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective _).1 hall
  choose c hcv hcf using hM
  have h₁ := sa univ
  have h₂ := sb univ
  have bij := (Fintype.bijective_iff_injective_and_card M).2 ⟨hMi, by simp; omega⟩
  let r : Flag k ⊕ (Σ i, Fin (α i)) × Bool × Bool → Flag k := Sum.elim id fun s => c s.1
  let E : Flag k ⊕ (Σ i, Fin (α i)) × Bool × Bool ≃ Flag e :=
    Fintype.equivOfCardEq (by simp; omega)
  have cnt {L : Type} [DecidableEq L] (g : Flag k → L) (y : L) :
      #{x : Flag e | g (r (E.symm x)) = y} = #{x | g x = y} + 4 * #{s | g (c s) = y} := by
    rw [card_equiv E.symm (t := {z | g (r z) = y}) (by simp)]
    simp [-sum_boole, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, r, mul_sum]
    exact congrArg _ (sum_congr rfl fun _ _ => by split_ifs <;> simp [*])
  refine ⟨E ∘ Sum.map p (Prod.map id (Prod.map id not)) ∘ E.symm,
    E ∘ Sum.map q (Prod.map id (Prod.map not id)) ∘ E.symm, v ∘ r ∘ E.symm, f ∘ r ∘ E.symm, ?_⟩
  simp only [Function.Involutive, E.surjective.forall, E.surjective.exists, Function.comp_apply,
    E.symm_apply_apply, E.injective.eq_iff]
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun j => ?_, fun l => ?_, fun u h => ?_,
    fun u h₁ h₂ x y => ?_, .inl x₀, hx⟩
  · rintro (x | ⟨s, b, b'⟩) <;> simp [hp _]
  · rintro (x | ⟨s, b, b'⟩) <;> simp [hq _]
  · rintro (x | ⟨s, b, b'⟩) <;> [simpa using hm x; simp]
  · rintro (x | s) <;> simp [r, hl]
  · simp only [cnt v, hv, hcv, ca, ha]
    omega
  · simp only [cnt f, hf, hcf, hb]
    rw [card_equiv (.ofBijective M bij) (t := {y | y.1 = j}) (by simp), cb]
    omega
  · rw [cnt fun z => (v z, f z)]
    exact (he l).add (.mul_right (by decide) _)
  · have hr z : u (E z) = u (E (.inl (r z))) := h _ _ rfl
    have h' := hc (u ∘ E ∘ .inl) fun x y => h (.inl x) (.inl y)
    exact ⟨fun hu x y hxy => (hr x).trans ((h'.1 (fun z => hu (.inl z)) _ _ hxy).trans (hr y).symm),
      fun hu x y hxy => (hr x).trans ((h'.2 (fun z => hu (.inl z)) _ _ hxy).trans (hr y).symm)⟩
  · have hr z : u (E z) = u (E (.inl (r z))) := h₁ _ _ rfl
    exact (hr x).trans ((hg (u ∘ E ∘ .inl) (fun x y => h₁ (.inl x) (.inl y))
      (fun x y => h₂ (.inl x) (.inl y)) _ _).trans (hr y).symm)

end
