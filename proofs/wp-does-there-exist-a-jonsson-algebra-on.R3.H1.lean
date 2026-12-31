import OMAReductions.R_wp_does_there_exist_a_jonsson_algebra_on_R3

-- Step wp-does-there-exist-a-jonsson-algebra-on.R3.H1: hypothesis H1 of reduction wp-does-there-exist-a-jonsson-algebra-on.R3
-- Credit: @ordinarybob
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f021410f1ad6aef19cbf96fb6486eda80886631/proofs/wp-does-there-exist-a-jonsson-algebra-on.R3.H1.lean

/-!
# Existence of One-Step Jónsson Algebras on Every `ℵ_{n+1}`

We prove the classical Erdős–Hajnal step-up theorem for one-step Jónsson algebras:
1. At `ℵ₀`, `X = ℕ` with `f s = s.card` maps `[H]^{<ω}` onto `ℕ` for every infinite `H ⊆ ℕ`.
2. For any infinite cardinal `κ`, given a one-step Jónsson algebra `(X, g)` of cardinality `κ`,
   we construct a one-step Jónsson algebra `(Y, f)` of cardinality `Order.succ κ` on the initial
   ordinal `Y = (Order.succ κ).ord.ToType` by transporting `g` onto each initial segment of
   cardinality `κ` and setting `f s = g_{max s}(s \ {max s})`.
3. Induction on `n` yields a one-step Jónsson algebra on `ℵ_{n+1}` for every `n : ℕ`.
-/

namespace JonssonStepUp

open Cardinal

/-- A one-step Jónsson algebra of cardinality `κ`. -/
private def HasOneStepJonsson (κ : Cardinal.{0}) : Prop :=
  ∃ (X : Type) (f : Finset X → X),
    Cardinal.mk X = κ ∧
      ∀ H : Set X, Cardinal.mk H = κ →
        ∀ x : X, ∃ s : Finset X, (s : Set X) ⊆ H ∧ f s = x

/-- Base case at `ℵ₀`: `ℕ` with `f s = s.card`. -/
private lemma hasOneStepJonsson_aleph0 : HasOneStepJonsson Cardinal.aleph0 := by
  refine ⟨ℕ, fun s => s.card, Cardinal.mk_nat, ?_⟩
  intro H hH x
  have hinf : H.Infinite :=
    Set.infinite_coe_iff.mp (Cardinal.aleph0_le_mk_iff.mp hH.ge)
  obtain ⟨s, hsH, hscard⟩ := hinf.exists_subset_card_eq x
  exact ⟨s, hsH, hscard⟩

/-- Cardinality of any proper initial segment `Set.Iio a` in `κ.ord.ToType` is `< κ`. -/
private lemma mk_Iio_lt_of_ord (κ : Cardinal.{0}) (a : κ.ord.ToType) :
    Cardinal.mk { b : κ.ord.ToType // b < a } < κ := by
  have hlt : Ordinal.typein ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) a < κ.ord := by
    simpa [Ordinal.type_toType] using
      Ordinal.typein_lt_type ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) a
  exact Cardinal.lt_ord.mp hlt

/-- Step-up lemma: from an infinite cardinal `κ` to its successor `Order.succ κ`. -/
private lemma hasOneStepJonsson_succ {κ : Cardinal.{0}} (hκ : Cardinal.aleph0 ≤ κ)
    (hJ : HasOneStepJonsson κ) : HasOneStepJonsson (Order.succ κ) := by
  classical
  obtain ⟨X, g, hX, hg⟩ := hJ
  let κ' : Cardinal.{0} := Order.succ κ
  let Y : Type := κ'.ord.ToType
  have hY : Cardinal.mk Y = κ' := by
    rw [show Cardinal.mk Y = κ'.ord.card from Cardinal.mk_toType _, Cardinal.card_ord]
  have hκ_lt : κ < κ' := Order.lt_succ κ
  have hY_nonempty : Nonempty Y := by
    rw [← Cardinal.mk_ne_zero_iff, hY]
    exact (lt_of_le_of_lt (zero_le : (0 : Cardinal.{0}) ≤ κ) hκ_lt).ne'
  have hIio_le : ∀ a : Y, Cardinal.mk { b : Y // b < a } ≤ κ := fun a =>
    Order.le_of_lt_succ (mk_Iio_lt_of_ord κ' a)
  have hIic_le : ∀ a : Y, Cardinal.mk (Set.Iic a) ≤ κ := by
    intro a
    have hsub : Set.Iic a = insert a (Set.Iio a) := by
      ext b
      simp [le_iff_eq_or_lt]
    rw [hsub]
    calc
      Cardinal.mk (insert a (Set.Iio a) : Set Y) ≤ Cardinal.mk (Set.Iio a) + 1 :=
        Cardinal.mk_insert_le
      _ = Cardinal.mk { b : Y // b < a } + 1 := rfl
      _ ≤ κ + 1 := add_le_add (hIio_le a) le_rfl
      _ = κ := Cardinal.add_one_eq hκ
  let eqv : ∀ a : Y, Cardinal.mk { b : Y // b < a } = κ → ({ b : Y // b < a } ≃ X) :=
    fun _ ha => Classical.choice (Cardinal.eq.mp (ha.trans hX.symm))
  let y0 : Y := Classical.arbitrary Y
  let f : Finset Y → Y := fun s =>
    if hs : s.Nonempty then
      let α := s.max' hs
      if hα : Cardinal.mk { b : Y // b < α } = κ then
        ((eqv α hα).symm (g (((s.erase α).subtype (· < α)).image (eqv α hα)))).1
      else α
    else y0
  refine ⟨Y, f, hY, ?_⟩
  intro H hH x
  -- Pick a subset A ⊆ H of cardinality κ.
  have hκ_le_H : κ ≤ Cardinal.mk H := hH ▸ hκ_lt.le
  obtain ⟨A, hAH, hAcard⟩ := Cardinal.le_mk_iff_exists_subset.mp hκ_le_H
  -- Any subset A of cardinality κ in Y = (succ κ).ord.ToType is bounded above.
  have hA_bdd : ∃ γ : Y, ∀ a ∈ A, a ≤ γ := by
    by_contra hnot
    push Not at hnot
    have huniv : (Set.univ : Set Y) ⊆ ⋃ a : A, Set.Iic a.1 := by
      intro y _
      obtain ⟨a, haA, hya⟩ := hnot y
      exact Set.mem_iUnion.mpr ⟨⟨a, haA⟩, hya.le⟩
    have hle : Cardinal.mk Y ≤ κ := by
      calc
        Cardinal.mk Y = Cardinal.mk (Set.univ : Set Y) := (Cardinal.mk_univ).symm
        _ ≤ Cardinal.mk (⋃ a : A, Set.Iic a.1) := Cardinal.mk_le_mk_of_subset huniv
        _ ≤ Cardinal.sum (fun a : A => Cardinal.mk (Set.Iic a.1)) := Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : A => κ) := Cardinal.sum_le_sum _ _ (fun a => hIic_le a.1)
        _ = Cardinal.mk A * κ := by simp [Cardinal.sum_const]
        _ = κ * κ := by rw [hAcard]
        _ = κ := Cardinal.mul_eq_self hκ
    rw [hY] at hle
    exact hκ_lt.not_ge hle
  obtain ⟨γ₁, hγ₁⟩ := hA_bdd
  let γ : Y := max x γ₁
  -- Since #(Iic γ) ≤ κ < κ' = #H, there exists α ∈ H strictly above γ.
  have hα_ex : ∃ α ∈ H, γ < α := by
    by_contra hnot
    push Not at hnot
    have hsub : H ⊆ Set.Iic γ := fun a ha => hnot a ha
    have hle : κ' ≤ κ := by
      calc
        κ' = Cardinal.mk H := hH.symm
        _ ≤ Cardinal.mk (Set.Iic γ) := Cardinal.mk_le_mk_of_subset hsub
        _ ≤ κ := hIic_le γ
    exact hκ_lt.not_ge hle
  obtain ⟨α, hαH, hγα⟩ := hα_ex
  have hxα : x < α := lt_of_le_of_lt (le_max_left x γ₁) hγα
  -- Show A ⊆ {b ∈ H | b < α}, whence both {b ∈ H | b < α} and {b | b < α} have cardinality κ.
  have hA_sub : A ⊆ { b : Y | b ∈ H ∧ b < α } := fun a ha =>
    ⟨hAH ha, lt_of_le_of_lt ((hγ₁ a ha).trans (le_max_right x γ₁)) hγα⟩
  have hsub : { b : Y | b ∈ H ∧ b < α } ⊆ Set.Iio α := fun _ hb => hb.2
  have hlo := hAcard.ge.trans (Cardinal.mk_le_mk_of_subset hA_sub)
  have hmid := Cardinal.mk_le_mk_of_subset hsub
  have hHα_card : Cardinal.mk { b : Y // b ∈ H ∧ b < α } = κ :=
    le_antisymm (hmid.trans (hIio_le α)) hlo
  have hIioα_card : Cardinal.mk { b : Y // b < α } = κ :=
    le_antisymm (hIio_le α) (hlo.trans hmid)
  -- Transport H ∩ Iio α via eqv α hIioα_card into X and apply the one-step Jónsson map g.
  let e : { b : Y // b < α } ≃ X := eqv α hIioα_card
  let H_X : Set X := { u : X | (e.symm u).1 ∈ H }
  have hHX_card : Cardinal.mk H_X = κ := by
    have heq : Cardinal.mk H_X = Cardinal.mk { b : Y // b ∈ H ∧ b < α } := by
      refine Cardinal.eq.mpr ⟨{
        toFun := fun u => ⟨(e.symm u.1).1, u.2, (e.symm u.1).2⟩
        invFun := fun z => ⟨e ⟨z.1, z.2.2⟩, by simp [H_X, z.2.1]⟩
        left_inv := fun u => by ext; simp
        right_inv := fun z => by ext; simp
      }⟩
    rw [heq, hHα_card]
  obtain ⟨t, htHX, hgt⟩ := hg H_X hHX_card (e ⟨x, hxα⟩)
  -- Pull t back to Y and adjoin α as the maximum element.
  let s' : Finset Y := t.image (fun u => (e.symm u).1)
  have hs'_lt : ∀ b ∈ s', b < α := by
    intro b hb
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb
    exact (e.symm u).2
  have hs'_H : ∀ b ∈ s', b ∈ H := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    exact htHX hu
  have hα_not_mem : α ∉ s' := fun h => (lt_irrefl α) (hs'_lt α h)
  let s : Finset Y := insert α s'
  have hs_ne : s.Nonempty := Finset.insert_nonempty α s'
  have hs_max : s.max' hs_ne = α := by
    apply le_antisymm
    · exact Finset.max'_le s hs_ne α (fun b hb => by
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact le_rfl
        · exact (hs'_lt b hb').le)
    · exact Finset.le_max' s α (Finset.mem_insert_self α s')
  have hs_erase : s.erase α = s' := Finset.erase_insert hα_not_mem
  have hs_img : ((s'.subtype (· < α)).image e) = t := by
    ext u
    simp only [Finset.mem_image, Finset.mem_subtype, s']
    constructor
    · rintro ⟨⟨b, hb⟩, ⟨v, hv, hvb⟩, rfl⟩
      have heq : (⟨b, hb⟩ : { b : Y // b < α }) = e.symm v := Subtype.ext hvb.symm
      rw [heq, Equiv.apply_symm_apply]
      exact hv
    · intro hu
      exact ⟨e.symm u, ⟨u, hu, rfl⟩, Equiv.apply_symm_apply e u⟩
  refine ⟨s, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact hαH
    · exact hs'_H b hb'
  · have hf_eval : ∀ (a : Y) (ha : Cardinal.mk { b : Y // b < a } = κ), s.max' hs_ne = a →
        f s = ((eqv a ha).symm (g (((s.erase a).subtype (· < a)).image (eqv a ha)))).1 := by
      intro a ha hmax
      subst hmax
      dsimp only [f]
      rw [dif_pos hs_ne, dif_pos ha]
    rw [hf_eval α hIioα_card hs_max, hs_erase]
    change ((e.symm (g ((s'.subtype (· < α)).image e))) : Y) = x
    rw [hs_img, hgt, Equiv.symm_apply_apply]

/-- Induction on `n`: every `ℵ_n` admits a one-step Jónsson algebra. -/
private lemma hasOneStepJonsson_aleph (n : ℕ) : HasOneStepJonsson (Cardinal.aleph (n : Ordinal)) := by
  induction n with
  | zero =>
    simpa using hasOneStepJonsson_aleph0
  | succ n ih =>
    have hsucc : Cardinal.aleph ((n + 1 : ℕ) : Ordinal) = Order.succ (Cardinal.aleph (n : Ordinal)) := by
      rw [Nat.cast_succ, Cardinal.succ_aleph]
    rw [hsucc]
    exact hasOneStepJonsson_succ (Cardinal.aleph0_le_aleph (n : Ordinal)) ih

end JonssonStepUp

theorem OMA.solution : OMA.R_wp_does_there_exist_a_jonsson_algebra_on_R3.H1 := by
  intro n
  obtain ⟨X, f, hX, hf⟩ := JonssonStepUp.hasOneStepJonsson_aleph (n + 1)
  rw [Nat.cast_succ] at hX hf
  exact ⟨X, f, hX, hf⟩
