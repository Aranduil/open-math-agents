import FormalConjectures.ErdosProblems.«628»

namespace OMA.E628
open Finset
open scoped Classical

section
variable {V : Type*} {G : SimpleGraph V}

private abbrev Proper (G : SimpleGraph V) (W : Finset V) (c : V → ℕ) :=
  ∀ p ∈ W, ∀ q ∈ W, G.Adj p q → c p ≠ c q

private abbrev Single (W : Finset V) (c : V → ℕ) (v : V) :=
  ∀ p ∈ W, p ≠ v → c p ≠ c v

private abbrev NI3 (G : SimpleGraph V) :=
  ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → G.Adj x y ∨ G.Adj x z ∨ G.Adj y z

private noncomputable def chi (G : SimpleGraph V) (W : Finset V) : ℕ :=
  sInf {m | ∃ c : V → ℕ, Proper G W c ∧ (W.image c).card = m}

private lemma chi_le {W : Finset V} {c : V → ℕ} (h : Proper G W c) :
    chi G W ≤ (W.image c).card :=
  Nat.sInf_le ⟨c, h, rfl⟩

private lemma chi_spec [Finite V] (W : Finset V) :
    ∃ c : V → ℕ, Proper G W c ∧ (W.image c).card = chi G W := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat V
  exact Nat.sInf_mem (s := {m | ∃ c : V → ℕ, Proper G W c ∧ (W.image c).card = m})
    ⟨_, f, fun _ _ _ _ h e => h.ne (hf e), rfl⟩

private lemma chi_mono [Finite V] {S W : Finset V} (h : S ⊆ W) : chi G S ≤ chi G W := by
  obtain ⟨c, hc, hc'⟩ := chi_spec (G := G) W
  exact hc' ▸ (chi_le fun p hp q hq => hc p (h hp) q (h hq)).trans (card_le_card (image_subset_image h))

private lemma clcc [Finite V] {Q W : Finset V}
    (hQ : G.IsClique (Q : Set V)) (hQW : Q ⊆ W) : Q.card ≤ chi G W := by
  obtain ⟨c, hc, hc'⟩ := chi_spec (G := G) W
  rw [← hc', ← card_image_of_injOn (f := c) fun p hp q hq e =>
    by_contra fun h => hc p (hQW hp) q (hQW hq) (hQ hp hq h) e]
  exact card_le_card (image_subset_image hQW)

private lemma eoec (hα : NI3 G) {W : Finset V} {c : V → ℕ} (hc : Proper G W c)
    {p q r : V} (hp : p ∈ W) (hq : q ∈ W) (hr : r ∈ W) (hpq : p ≠ q)
    (e₁ : c q = c p) (e₂ : c r = c p) : r = p ∨ r = q := by
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.1 h
  rcases hα p q r hpq (Ne.symm h1) (Ne.symm h2) with a | a | a
  · exact hc p hp q hq a e₁.symm
  · exact hc p hp r hr a e₂.symm
  · exact hc q hq r hr a (e₁.trans e₂.symm)

private lemma cl2c [Finite V] (hα : NI3 G) (W : Finset V) : W.card ≤ 2 * chi G W := by
  obtain ⟨c, hc, hc'⟩ := chi_spec (G := G) W
  rw [← hc']
  refine card_le_mul_card_image W 2 fun γ _ => not_lt.1 fun h => ?_
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 h
  rw [mem_filter] at hx hy hz
  rcases eoec hα hc hx.1 hy.1 hz.1 hxy (hy.2.trans hx.2.symm) (hz.2.trans hx.2.symm) with rfl | rfl
  · exact hxz rfl
  · exact hyz rfl

private lemma cug [Finite V] {A B : Finset V} (hAB : ∀ p ∈ A, ∀ q ∈ B, G.Adj p q) :
    chi G A + chi G B ≤ chi G (A ∪ B) := by
  obtain ⟨c, hc, hc'⟩ := chi_spec (G := G) (A ∪ B)
  have hd : Disjoint (A.image c) (B.image c) := disjoint_left.2 fun γ hA hB => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hA; obtain ⟨q, hq, e⟩ := mem_image.1 hB
    exact hc p (mem_union_left _ hp) q (mem_union_right _ hq) (hAB p hp q hq) e.symm
  rw [← hc', image_union, card_union_of_disjoint hd]
  exact Nat.add_le_add
    (chi_le fun p hp q hq => hc p (mem_union_left _ hp) q (mem_union_left _ hq))
    (chi_le fun p hp q hq => hc p (mem_union_right _ hp) q (mem_union_right _ hq))

private lemma cul [Finite V] (A B : Finset V) : chi G (A ∪ B) ≤ chi G A + chi G B := by
  obtain ⟨c₁, h₁, e₁⟩ := chi_spec (G := G) A; obtain ⟨c₂, h₂, e₂⟩ := chi_spec (G := G) B
  have hc : Proper G (A ∪ B) fun p => if p ∈ A then 2 * c₁ p else 2 * c₂ p + 1 := by
    intro p hp q hq hadj; have := h₁ p; have := h₂ p; grind
  have hs : ((A ∪ B).image fun p => if p ∈ A then 2 * c₁ p else 2 * c₂ p + 1) ⊆
      (A.image c₁).image (2 * ·) ∪ (B.image c₂).image (2 * · + 1) := by
    intro γ hγ; simp only [mem_image, mem_union] at hγ ⊢; grind
  rw [← e₁, ← e₂]
  exact (chi_le hc).trans ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)))

private abbrev Splits (G : SimpleGraph V) (W : Finset V) (a b : ℕ) :=
  ∃ S ⊆ W, a ≤ chi G S ∧ b ≤ chi G (W \ S)

private lemma jSt [Finite V] {A B : Finset V} (hAB : ∀ p ∈ A, ∀ q ∈ B, G.Adj p q)
    (hB : ∀ a b, 2 ≤ a → 2 ≤ b → a + b ≤ chi G B + 1 → Splits G B a b) (hB3 : 3 ≤ chi G B)
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b ≤ chi G A + chi G B + 1) :
    Splits G (A ∪ B) a b := by
  have esce : ∀ (X : Finset V) i, i ≤ chi G X → ∃ S ⊆ X, chi G S = i := fun X => by
    induction X using Finset.induction_on with
    | empty =>
      intro i hi
      have h0 : chi G ∅ = 0 := Nat.eq_zero_of_le_zero (by simpa using chi_le (G := G) (W := ∅) (c := fun _ => 0) fun _ h => absurd h (notMem_empty _))
      exact ⟨∅, subset_rfl, by omega⟩
    | insert v X _ ih =>
      intro i hi
      by_cases h : i ≤ chi G X
      · obtain ⟨S, hS, e⟩ := ih i h; exact ⟨S, hS.trans (subset_insert _ _), e⟩
      · have h1 := cul (G := G) {v} X; rw [← insert_eq] at h1
        have h2 : chi G {v} ≤ 1 := by
          simpa using chi_le (G := G) (W := {v}) (c := fun _ => 0) fun p hp q hq a => by
            simp only [mem_singleton] at hp hq; exact (a.ne (hp.trans hq.symm)).elim
        exact ⟨insert v X, subset_rfl, by omega⟩
  let i := min (a - 2) (chi G A)
  obtain ⟨S₁, hS₁, e₁⟩ := esce A i (min_le_right _ _)
  have hA2 : chi G A ≤ chi G S₁ + chi G (A \ S₁) := by
    have := cul (G := G) S₁ (A \ S₁); rwa [union_sdiff_of_subset hS₁] at this
  obtain ⟨S₂, hS₂, ha₂, hb₂⟩ := hB (a - i) (chi G B + 1 - (a - i)) (by omega) (by omega) (by omega)
  have hdisj : ∀ p ∈ A, p ∉ B := fun p hpA hpB => (hAB p hpA p hpB).ne rfl
  refine ⟨S₁ ∪ S₂, union_subset_union hS₁ hS₂, ?_, ?_⟩
  · have := cug (G := G) (A := S₁) (B := S₂) fun p hp q hq => hAB p (hS₁ hp) q (hS₂ hq); omega
  · have h1 := cug (G := G) (A := A \ S₁) (B := B \ S₂) fun p hp q hq =>
      hAB p (mem_sdiff.1 hp).1 q (mem_sdiff.1 hq).1
    have h2 : (A \ S₁) ∪ (B \ S₂) ⊆ (A ∪ B) \ (S₁ ∪ S₂) := by grind
    have := chi_mono (G := G) h2; omega

private lemma c3 {W : Finset V} (hne : W.Nonempty)
    (hcl : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card < chi G W) : 3 ≤ chi G W := by
  obtain ⟨q, hq⟩ := hne
  have h1 := hcl {q} (singleton_subset_iff.2 hq) (by simp)
  rw [card_singleton] at h1
  by_contra hlt
  have h3 := chi_le (G := G) (W := W) (c := fun _ => 0) fun x hx y hy hxy => by
    have h2 := hcl {x, y} (by simp [insert_subset_iff, hx, hy]) (by simp [hxy])
    rw [card_pair hxy.ne] at h2; omega
  rw [image_const ⟨q, hq⟩, card_singleton] at h3; omega

private lemma bSp [Finite V] (hα : NI3 G) (W : Finset V) (k a b : ℕ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b ≤ k + 1) (hW : 2 * k ≤ W.card + 1) :
    Splits G W a b := by
  obtain ⟨x, hx⟩ : W.Nonempty := card_pos.1 (by omega)
  let N := W.filter fun y => y ≠ x ∧ ¬G.Adj x y
  have hNW : N ⊆ W := filter_subset _ _
  have hNc : G.IsClique (N : Set V) := fun y hy z hz hyz => by
    have := hα x y z; simp only [mem_coe, N, mem_filter] at hy hz; grind
  by_cases hNb : b ≤ N.card
  · obtain ⟨I, hI, hIc⟩ := exists_subset_card_eq hNb
    have h1 := clcc (G := G) (hNc.subset (coe_subset.2 hI)) subset_rfl
    have h2 := cl2c hα (W \ I); have h3 := card_sdiff_of_subset (hI.trans hNW)
    exact ⟨W \ I, sdiff_subset, by omega, by rw [Finset.sdiff_sdiff_eq_self (hI.trans hNW)]; omega⟩
  · have hxR : x ∈ W \ N := by simp [N, hx]
    have hR := card_sdiff_of_subset hNW
    obtain ⟨S, hxS, hSR, hSc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.2 hxR)
      (n := 2 * a - 2) (by rw [card_singleton]; omega) (by omega)
    have hxS' : x ∈ S := hxS (mem_singleton_self x)
    have hj := cug (G := G) (A := {x}) (B := S.erase x) fun p hp q hq => by
      have := hSR (mem_of_mem_erase hq); simp only [mem_singleton, mem_sdiff, N, mem_filter] at hp this; grind
    rw [← insert_eq, insert_erase hxS'] at hj
    have h1 := clcc (G := G) (Q := {x}) (W := {x}) (by simp) subset_rfl
    have h2 := cl2c hα (S.erase x); have h3 := card_erase_of_mem hxS'
    have h4 := cl2c hα (W \ S); have h5 := card_sdiff_of_subset (hSR.trans sdiff_subset)
    rw [card_singleton] at h1
    exact ⟨S, hSR.trans sdiff_subset, by omega, by omega⟩

private lemma cacs (hα : NI3 G) {W : Finset V} {c : V → ℕ} (hc : Proper G W c) :
    W.card + (W.filter (Single W c)).card = 2 * (W.image c).card := by
  have h2 : (W.filter (Single W c)).card =
      ∑ γ ∈ W.image c, ((W.filter (Single W c)).filter fun x => c x = γ).card :=
    card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem c (mem_filter.1 hx).1
  rw [card_eq_sum_card_image c W, h2, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun γ hγ => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hγ
  by_cases hs : Single W c p
  · have e1 : (W.filter fun x => c x = c p) = {p} := by ext x; simp; grind
    have e2 : ((W.filter (Single W c)).filter fun x => c x = c p) = {p} := by ext x; simp; grind
    rw [e1, e2, card_singleton]
  · obtain ⟨q, hq, hqp, hcq⟩ : ∃ q ∈ W, q ≠ p ∧ c q = c p := by
      by_contra h; exact hs fun q hq hqp e => h ⟨q, hq, hqp, e⟩
    have key : ∀ x ∈ W, c x = c p → x = p ∨ x = q := fun x hx => eoec hα hc hp hq hx hqp.symm hcq
    have e1 : (W.filter fun x => c x = c p) = {p, q} := by ext x; simp; grind
    have e2 : ((W.filter (Single W c)).filter fun x => c x = c p) = ∅ := by ext x; simp; grind
    rw [e1, e2, card_pair hqp.symm, card_empty]

private abbrev Linked (G : SimpleGraph V) (W : Finset V) (u v : V) :=
  ∃ c, Proper G W c ∧ (W.image c).card ≤ chi G W ∧ Single W c u ∧ Single W c v

private lemma aol {W : Finset V} {u w : V} (hu : u ∈ W) (hw : w ∈ W) (huw : u ≠ w)
    (h : Linked G W u w) : G.Adj u w := by
  obtain ⟨c, hc, hk, su, sw⟩ := h
  by_contra hadj
  have hc' : Proper G W (Function.update c w (c u)) := fun p hp q hq a => by
    have := hc p hp q hq a; have := su p hp; have := su q hq; have := a.symm
    simp only [Function.update_apply]; grind
  have hsub : W.image (Function.update c w (c u)) ⊆ (W.image c).erase (c w) := by
    intro γ hγ; simp only [mem_image, mem_erase, Function.update_apply] at hγ ⊢; grind
  have h1 := chi_le hc'; have h2 := card_le_card hsub
  have h3 := card_erase_of_mem (mem_image_of_mem c hw)
  have h4 : 0 < (W.image c).card := card_pos.2 ⟨c w, mem_image_of_mem c hw⟩
  omega

private lemma kLm (hα : NI3 G) {W : Finset V} (hcrit : ∀ v ∈ W, Linked G W v v)
    {u w v : V} (hu : u ∈ W) (hw : w ∈ W) (hv : v ∈ W) (huw : u ≠ w)
    (hl : Linked G W u w) : Linked G W u v ∨ Linked G W v w := by
  obtain ⟨c₀, h₀, hk₀, su, sw⟩ := hl
  by_contra hcon; rw [not_or] at hcon
  let ag (c : V → ℕ) := (W.filter fun z => ∀ r ∈ W, c₀ r = c₀ z → c r = c z).card
  have main : ∀ n c, Proper G W c → (W.image c).card ≤ chi G W → Single W c v →
      W.card - ag c = n → False := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc hk sv hn
      have nu : ¬Single W c u := fun h => hcon.1 ⟨c, hc, hk, h, sv⟩
      have nw : ¬Single W c w := fun h => hcon.2 ⟨c, hc, hk, sv, h⟩
      have cnt₀ := cacs hα h₀; have cnt := cacs hα hc; have e₀ := chi_le h₀; have e := chi_le hc
      have h2 : 1 < (W.filter (Single W c) \ W.filter (Single W c₀)).card := by
        rw [← card_sdiff_comm (by omega)]
        exact one_lt_card.2 ⟨u, mem_sdiff.2 ⟨mem_filter.2 ⟨hu, su⟩, fun h => nu (mem_filter.1 h).2⟩,
          w, mem_sdiff.2 ⟨mem_filter.2 ⟨hw, sw⟩, fun h => nw (mem_filter.1 h).2⟩, huw⟩
      obtain ⟨x, hx, hxv⟩ := exists_mem_ne h2 v
      simp only [mem_sdiff, mem_filter] at hx
      obtain ⟨⟨hxW, sx⟩, nsx⟩ := hx
      obtain ⟨y, hy, hyx, hcy⟩ : ∃ y ∈ W, y ≠ x ∧ c₀ y = c₀ x := by
        by_contra h; exact nsx ⟨hxW, fun y hy hyx e => h ⟨y, hy, hyx, e⟩⟩
      have nadj : ¬G.Adj x y := fun h => h₀ x hxW y hy h hcy.symm
      have hyv : y ≠ v := fun e => nadj (aol hxW hy hyx.symm ⟨c, hc, hk, sx, e ▸ sv⟩)
      have hfib : ∀ r ∈ W, c₀ r = c₀ x → r = x ∨ r = y := fun r hr => eoec hα h₀ hxW hy hr hyx.symm hcy
      let c' := Function.update c y (c x)
      have hc' : Proper G W c' := fun p hp q hq a => by
        have := hc p hp q hq a; have := sx p hp; have := sx q hq; have := a.symm
        simp only [c', Function.update_apply]; grind
      have hk' : (W.image c').card ≤ chi G W :=
        (card_le_card fun γ hγ => by simp only [c', mem_image, Function.update_apply] at hγ ⊢; grind).trans hk
      have sv' : Single W c' v := fun p hp hpv => by simp only [c', Function.update_apply]; grind
      have hlt : ag c < ag c' := card_lt_card ((ssubset_iff_of_subset fun z hz => by
        simp only [mem_filter] at hz ⊢
        refine ⟨hz.1, fun r hr hcr => ?_⟩
        by_cases hzx : c₀ z = c₀ x
        · rcases hfib z hz.1 hzx with rfl | rfl <;> rcases hfib r hr (hcr.trans hzx) with rfl | rfl <;>
            simp [c', hyx.symm]
        · have hzy : z ≠ y := fun e => hzx (e ▸ hcy)
          have hry : r ≠ y := fun e => hzx (hcr.symm.trans (e ▸ hcy))
          simpa [c', hzy, hry] using hz.2 r hr hcr).2
        ⟨x, by
          simp only [mem_filter]; refine ⟨hxW, fun r hr hcr => ?_⟩
          rcases hfib r hr hcr with rfl | rfl <;> simp [c', hyx.symm],
        by simp only [mem_filter, not_and, not_forall]; exact fun _ => ⟨y, hy, hcy, sx y hy hyx⟩⟩)
      have hle : ag c' ≤ W.card := card_filter_le _ _
      exact ih _ (by omega) _ hc' hk' sv' rfl
  obtain ⟨c, hc, hk, sv, -⟩ := hcrit v hv
  exact main _ c hc hk sv rfl

private lemma mSp [Finite V] (hα : NI3 G) (W : Finset V) :
    (∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card < chi G W) →
    ∀ a b, 2 ≤ a → 2 ≤ b → a + b ≤ chi G W + 1 → Splits G W a b := by
  induction W using strongInduction with
  | H W ih =>
    intro hcl a b ha hb hab
    by_cases h1 : ∃ v ∈ W, chi G W ≤ chi G (W.erase v)
    · obtain ⟨v, hv, hle⟩ := h1; have hss := erase_ssubset hv
      obtain ⟨S, hS, hS1, hS2⟩ := ih (W.erase v) hss
        (fun Q hQ hQc => lt_of_lt_of_le (hcl Q (hQ.trans hss.subset) hQc) hle) a b ha hb (by omega)
      exact ⟨S, hS.trans hss.subset, hS1, hS2.trans (chi_mono (sdiff_subset_sdiff hss.subset subset_rfl))⟩
    have hcrit : ∀ v ∈ W, Linked G W v v := fun v hv => by
      have hlt : chi G (W.erase v) < chi G W := not_le.1 fun hle => h1 ⟨v, hv, hle⟩
      obtain ⟨c₁, h₁, e₁⟩ := chi_spec (G := G) (W.erase v)
      obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset ((W.erase v).image c₁)
      have key : ∀ p ∈ W, p ≠ v → c₁ p ≠ γ := fun p hp hpv e => hγ (e ▸ mem_image_of_mem c₁ (mem_erase.2 ⟨hpv, hp⟩))
      have hs : Single W (Function.update c₁ v γ) v := fun p hp hpv => by
        rw [Function.update_self, Function.update_of_ne hpv]; exact key p hp hpv
      refine ⟨_, fun p hp q hq a => ?_, ?_, hs, hs⟩
      · have := h₁ p; have := h₁ q; have := key p hp; have := key q hq; have := a.ne
        simp only [Function.update_apply]; grind
      · have hsub : W.image (Function.update c₁ v γ) ⊆ insert γ ((W.erase v).image c₁) := by
          intro δ hδ; simp only [mem_image, mem_insert, mem_erase, Function.update_apply] at hδ ⊢; grind
        have := card_le_card hsub; have := card_insert_le γ ((W.erase v).image c₁); omega
    obtain ⟨u₀, hu₀⟩ : W.Nonempty := nonempty_iff_ne_empty.2 fun h => by
      subst h
      have h0 : chi G ∅ = 0 := Nat.eq_zero_of_le_zero (by simpa using chi_le (G := G) (W := ∅) (c := fun _ => 0) fun _ h => absurd h (notMem_empty _))
      omega
    let B := W.filter fun w => w ≠ u₀ ∧ Linked G W u₀ w
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · obtain ⟨c, hc, hk, su, -⟩ := hcrit u₀ hu₀
      have hsing : W.filter (Single W c) = {u₀} := by
        ext v; simp only [mem_filter, mem_singleton]
        refine ⟨fun ⟨hv, sv⟩ => by_contra fun hne => ?_, fun e => e ▸ ⟨hu₀, su⟩⟩
        have : v ∈ B := mem_filter.2 ⟨hv, hne, c, hc, hk, su, sv⟩
        rw [hBe] at this; exact notMem_empty v this
      have cnt := cacs hα hc; rw [hsing, card_singleton] at cnt; have := chi_le hc
      exact bSp hα W (chi G W) a b ha hb hab (by omega)
    · have hBW : B ⊆ W := filter_subset _ _
      have hu₀A : u₀ ∈ W \ B := mem_sdiff.2 ⟨hu₀, by simp [B]⟩
      have hAB : W \ B ∪ B = W := sdiff_union_of_subset hBW
      have cross : ∀ p ∈ W \ B, ∀ q ∈ B, G.Adj p q := fun p hp q hq => by
        rw [mem_sdiff] at hp; obtain ⟨hqW, hqu, hl⟩ := mem_filter.1 hq
        have hpq : p ≠ q := fun e => hp.2 (e ▸ hq)
        by_cases hpu : p = u₀
        · exact aol hp.1 hqW hpq (hpu ▸ hl)
        · rcases kLm hα hcrit hu₀ hqW hp.1 hqu.symm hl with hD | hD
          · exact absurd (mem_filter.2 ⟨hp.1, hpu, hD⟩) hp.2
          · exact aol hp.1 hqW hpq hD
      have hsum : chi G W ≤ chi G (W \ B) + chi G B := by have := cul (G := G) (W \ B) B; rwa [hAB] at this
      have hBss : B ⊂ W := Finset.ssubset_iff_subset_ne.2 ⟨hBW, fun e => (mem_sdiff.1 hu₀A).2 (e ▸ hu₀)⟩
      have hAss : W \ B ⊂ W := by
        obtain ⟨q, hq⟩ := hBne
        exact Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset, fun e => (mem_sdiff.1 (e.symm ▸ hBW hq : q ∈ W \ B)).2 hq⟩
      by_cases hBcl : ∀ Q ⊆ B, G.IsClique (Q : Set V) → Q.card < chi G B
      · have h := jSt cross (ih B hBss hBcl) (c3 hBne hBcl) ha hb (by omega); rwa [hAB] at h
      · push Not at hBcl; obtain ⟨Q₂, hQ₂, hQ₂c, hQ₂card⟩ := hBcl
        have hAcl : ∀ Q ⊆ W \ B, G.IsClique (Q : Set V) → Q.card < chi G (W \ B) := fun Q₁ hQ₁ hQ₁c => by
          by_contra hge
          have hdisj : Disjoint Q₁ Q₂ := disjoint_left.2 fun p hp₁ hp₂ => (mem_sdiff.1 (hQ₁ hp₁)).2 (hQ₂ hp₂)
          have hcl' := hcl (Q₁ ∪ Q₂) (union_subset (hQ₁.trans sdiff_subset) (hQ₂.trans hBW)) fun p hp q hq hpq => by
            rw [mem_coe, mem_union] at hp hq
            rcases hp with hp | hp <;> rcases hq with hq | hq
            · exact hQ₁c hp hq hpq
            · exact cross p (hQ₁ hp) q (hQ₂ hq)
            · exact (cross q (hQ₁ hq) p (hQ₂ hp)).symm
            · exact hQ₂c hp hq hpq
          rw [card_union_of_disjoint hdisj] at hcl'; omega
        have h := jSt (fun p hp q hq => (cross q hq p hp).symm)
          (ih (W \ B) hAss hAcl) (c3 ⟨u₀, hu₀A⟩ hAcl) ha hb (by omega)
        rwa [union_comm, hAB] at h

private lemma lcni {S : Finset V} {s : Set V} (hs : ∀ v, v ∈ s ↔ v ∈ S) {a : ℕ} (h : a ≤ chi G S) :
    (a : ℕ∞) ≤ (G.induce s).chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]; rintro m ⟨C⟩
  have hc : Proper G S fun v => if hv : v ∈ s then (C ⟨v, hv⟩ : ℕ) else 0 := fun p hp q hq a => by
    have hp' := (hs p).2 hp; have hq' := (hs q).2 hq
    simp only [dif_pos hp', dif_pos hq']
    exact fun e => C.valid (v := ⟨p, hp'⟩) (w := ⟨q, hq'⟩) a (Fin.ext e)
  have himg : (S.image fun v => if hv : v ∈ s then (C ⟨v, hv⟩ : ℕ) else 0) ⊆ range m := fun γ hγ => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hγ; simp [dif_pos ((hs p).2 hp), (C _).isLt]
  have := chi_le hc; have := card_le_card himg; rw [card_range] at this; omega

end
end OMA.E628

open OMA.E628 Finset in
theorem OMA.solution : type_of% @Erdos628.erdos_628.variants.independence_number_2 := by
  intro V _ G _ hG_indep k hG_chrom hG_clique a b ha hb hab
  classical
  have hα : NI3 G := fun x y z hxy hxz hyz => by
    by_contra hcon; rw [not_or, not_or] at hcon
    have hind : G.IsIndepSet (({x, y, z} : Finset V) : Set V) := fun p hp q hq _ => by
      simp only [mem_coe, mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> simp_all [SimpleGraph.adj_comm]
    have h3 : ({x, y, z} : Finset V).card = 3 := card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    have := hind.card_le_indepNum; omega
  have hk : k ≤ chi G univ := by
    obtain ⟨c, hc, hcard⟩ := chi_spec (G := G) univ
    have hcol := (SimpleGraph.Coloring.mk (G := G)
      (fun v => (⟨c v, mem_image_of_mem c (mem_univ v)⟩ : (univ.image c : Finset ℕ)))
      (fun {p q} a e => hc p (mem_univ p) q (mem_univ q) a (congrArg Subtype.val e))).colorable
    rw [Fintype.card_coe, hcard] at hcol
    have hle := hcol.chromaticNumber_le; rw [hG_chrom] at hle; exact_mod_cast hle
  have hcl : ∀ Q ⊆ (univ : Finset V), G.IsClique (Q : Set V) → Q.card < chi G univ := fun Q _ hQ => by
    by_contra hge
    obtain ⟨Q', hQ', hcard⟩ := exists_subset_card_eq (hk.trans (not_lt.1 hge))
    exact hG_clique Q' ⟨hQ.subset (coe_subset.2 hQ'), hcard⟩
  obtain ⟨S, -, hS1, hS2⟩ := mSp hα univ hcl a b ha hb (by omega)
  exact ⟨(S : Set V), lcni (fun _ => Iff.rfl) hS1, lcni (S := univ \ S) (fun _ => by simp) hS2⟩
