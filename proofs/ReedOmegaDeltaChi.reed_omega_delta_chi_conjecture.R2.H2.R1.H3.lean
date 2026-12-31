import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1
import Mathlib

/-!
# Kempe-path Brooks step in the regular case

Step `ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H2.R1.H3`. Credit: @ordinarybob.
-/

namespace OMA.P_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H3

open SimpleGraph Finset
open scoped Classical

private def ProperExcept {V : Type} (G : SimpleGraph V) (k : ℕ) (u : V) (f : V → Fin k) : Prop :=
  ∀ a b, a ≠ u → b ≠ u → G.Adj a b → f a ≠ f b

private def KempeSet {V : Type} (k : ℕ) (v : V) (f : V → Fin k) (α β : Fin k) : Set V :=
  {z | z ≠ v ∧ (f z = α ∨ f z = β)}

private lemma recolor_hole_step {V : Type} {G : SimpleGraph V} {k : ℕ}
    (hbij : ∀ (u : V) (f : V → Fin k), ProperExcept G k u f →
      Function.Bijective (fun a : G.neighborSet u => f a.val))
    {u w : V} {f : V → Fin k} (hf : ProperExcept G k u f) (huw : G.Adj u w) :
    ProperExcept G k w (Function.update f u (f w)) := by
  intro a b haw hbw hab
  by_cases hau : a = u
  · subst hau
    have hbu : b ≠ a := (G.ne_of_adj hab).symm
    simp only [Function.update_self, Function.update_of_ne hbu]
    intro heq
    have hinj := (hbij a f hf).1
    have h1 : (⟨w, huw⟩ : G.neighborSet a) = ⟨b, hab⟩ := hinj heq
    exact hbw (congrArg Subtype.val h1).symm
  · by_cases hbu : b = u
    · subst hbu
      simp only [Function.update_self, Function.update_of_ne hau]
      intro heq
      have hinj := (hbij b f hf).1
      have h1 : (⟨a, hab.symm⟩ : G.neighborSet b) = ⟨w, huw⟩ := hinj heq
      exact haw (congrArg Subtype.val h1)
    · simp only [Function.update_of_ne hau, Function.update_of_ne hbu]
      exact hf a b hau hbu hab

private lemma exists_proper_of_reachable {V : Type} {G : SimpleGraph V} {k : ℕ}
    (hbij : ∀ (u : V) (f : V → Fin k), ProperExcept G k u f →
      Function.Bijective (fun a : G.neighborSet u => f a.val))
    {u w : V} {f : V → Fin k} (hf : ProperExcept G k u f) (hr : G.Reachable u w) :
    ∃ g : V → Fin k, ProperExcept G k w g := by
  obtain ⟨p⟩ := hr
  induction p generalizing f with
  | nil => exact ⟨f, hf⟩
  | @cons a b c hab p ih =>
    exact ih (recolor_hole_step hbij hf hab)

private lemma ncard_neighborSet_of_reachable {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hbij : ∀ (u : V) (f : V → Fin k), ProperExcept G k u f →
      Function.Bijective (fun a : G.neighborSet u => f a.val))
    {u w : V} {f : V → Fin k} (hf : ProperExcept G k u f) (hr : G.Reachable u w) :
    (G.neighborSet w).ncard = k := by
  obtain ⟨g, hg⟩ := exists_proper_of_reachable hbij hf hr
  let _ := Fintype.ofFinite V
  have hb := hbij w g hg
  have hc := Fintype.card_of_bijective hb
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hc
  exact hc

private lemma unique_color_nbr_of_adj {V : Type} {G : SimpleGraph V} {k : ℕ}
    (hbij : ∀ (u : V) (f : V → Fin k), ProperExcept G k u f →
      Function.Bijective (fun a : G.neighborSet u => f a.val))
    {v x : V} {f : V → Fin k} (hf : ProperExcept G k v f) (hvx : G.Adj v x)
    (δ : Fin k) (hδ : δ ≠ f x) :
    ∃! w : V, w ≠ v ∧ G.Adj x w ∧ f w = δ := by
  let f' := Function.update f v (f x)
  have hf' : ProperExcept G k x f' := recolor_hole_step hbij hf hvx
  have hb := hbij x f' hf'
  obtain ⟨⟨w, hxw⟩, hwδ⟩ := hb.2 δ
  have hwv : w ≠ v := by
    rintro rfl
    simp only [f', Function.update_self] at hwδ
    exact hδ hwδ.symm
  have hfw : f w = δ := by
    simpa only [f', Function.update_of_ne hwv] using hwδ
  refine ⟨w, ⟨hwv, hxw, hfw⟩, ?_⟩
  rintro w' ⟨hw'v, hxw', hfw'⟩
  have h1 : f' w' = f' w := by
    simp only [f', Function.update_of_ne hw'v, Function.update_of_ne hwv, hfw', hfw]
  exact congrArg Subtype.val (hb.1 (a₁ := ⟨w', hxw'⟩) (a₂ := ⟨w, hxw⟩) h1)

private noncomputable def kempeSwap {V : Type} {G : SimpleGraph V} {k : ℕ} (v : V) (f : V → Fin k)
    (α β : Fin k) (x : V) (hx : x ∈ KempeSet k v f α β) : V → Fin k :=
  fun w =>
    if hw : w ∈ KempeSet k v f α β then
      if (G.induce (KempeSet k v f α β)).Reachable ⟨x, hx⟩ ⟨w, hw⟩ then
        if f w = α then β else α
      else f w
    else f w

private lemma kempeSwap_of_notMem {V : Type} {G : SimpleGraph V} {k : ℕ} {v : V} {f : V → Fin k}
    {α β : Fin k} {x w : V} {hx : x ∈ KempeSet k v f α β}
    (hw : w ∉ KempeSet k v f α β) :
    kempeSwap (G := G) v f α β x hx w = f w :=
  dif_neg hw

private lemma kempeSwap_of_not_reachable {V : Type} {G : SimpleGraph V} {k : ℕ} {v : V}
    {f : V → Fin k} {α β : Fin k} {x w : V} {hx : x ∈ KempeSet k v f α β}
    (hw : w ∈ KempeSet k v f α β)
    (hnr : ¬ (G.induce (KempeSet k v f α β)).Reachable ⟨x, hx⟩ ⟨w, hw⟩) :
    kempeSwap (G := G) v f α β x hx w = f w := by
  simp only [kempeSwap, dif_pos hw, if_neg hnr]

private lemma kempeSwap_of_reachable {V : Type} {G : SimpleGraph V} {k : ℕ} {v : V}
    {f : V → Fin k} {α β : Fin k} {x w : V} {hx : x ∈ KempeSet k v f α β}
    (hw : w ∈ KempeSet k v f α β)
    (hr : (G.induce (KempeSet k v f α β)).Reachable ⟨x, hx⟩ ⟨w, hw⟩) :
    kempeSwap (G := G) v f α β x hx w = if f w = α then β else α := by
  simp only [kempeSwap, dif_pos hw, if_pos hr]

private lemma kempeSwap_proper {V : Type} {G : SimpleGraph V} {k : ℕ} {v : V} {f : V → Fin k}
    (hf : ProperExcept G k v f) {α β : Fin k} (hαβ : α ≠ β)
    {x : V} (hx : x ∈ KempeSet k v f α β) :
    ProperExcept G k v (kempeSwap (G := G) v f α β x hx) := by
  intro a b hav hbv hab
  have hne : f a ≠ f b := hf a b hav hbv hab
  by_cases haT : a ∈ KempeSet k v f α β <;> by_cases hbT : b ∈ KempeSet k v f α β
  · have hadj : (G.induce (KempeSet k v f α β)).Adj ⟨a, haT⟩ ⟨b, hbT⟩ := hab
    by_cases haR : (G.induce (KempeSet k v f α β)).Reachable ⟨x, hx⟩ ⟨a, haT⟩
    · have hbR : (G.induce (KempeSet k v f α β)).Reachable ⟨x, hx⟩ ⟨b, hbT⟩ :=
        haR.trans hadj.reachable
      rw [kempeSwap_of_reachable haT haR, kempeSwap_of_reachable hbT hbR]
      rcases haT.2 with haα | haβ <;> rcases hbT.2 with hbα | hbβ
      · exact (hne (haα.trans hbα.symm)).elim
      · rw [if_pos haα, if_neg (by rw [hbβ]; exact hαβ.symm)]; exact hαβ.symm
      · rw [if_neg (by rw [haβ]; exact hαβ.symm), if_pos hbα]; exact hαβ
      · exact (hne (haβ.trans hbβ.symm)).elim
    · have hbR : ¬ (G.induce (KempeSet k v f α β)).Reachable ⟨x, hx⟩ ⟨b, hbT⟩ :=
        fun h => haR (h.trans hadj.symm.reachable)
      rw [kempeSwap_of_not_reachable haT haR, kempeSwap_of_not_reachable hbT hbR]
      exact hne
  · rw [kempeSwap_of_notMem hbT]
    have hfbα : f b ≠ α := fun h => hbT ⟨hbv, Or.inl h⟩
    have hfbβ : f b ≠ β := fun h => hbT ⟨hbv, Or.inr h⟩
    by_cases haR : (G.induce (KempeSet k v f α β)).Reachable ⟨x, hx⟩ ⟨a, haT⟩
    · rw [kempeSwap_of_reachable haT haR]
      split_ifs
      · exact hfbβ.symm
      · exact hfbα.symm
    · rw [kempeSwap_of_not_reachable haT haR]
      exact hne
  · rw [kempeSwap_of_notMem haT]
    have hfaα : f a ≠ α := fun h => haT ⟨hav, Or.inl h⟩
    have hfaβ : f a ≠ β := fun h => haT ⟨hav, Or.inr h⟩
    by_cases hbR : (G.induce (KempeSet k v f α β)).Reachable ⟨x, hx⟩ ⟨b, hbT⟩
    · rw [kempeSwap_of_reachable hbT hbR]
      split_ifs
      · exact hfaβ
      · exact hfaα
    · rw [kempeSwap_of_not_reachable hbT hbR]
      exact hne
  · rw [kempeSwap_of_notMem haT, kempeSwap_of_notMem hbT]
    exact hne

private lemma kempe_reachable {V : Type} {G : SimpleGraph V} {k : ℕ}
    (hbij : ∀ (u : V) (f : V → Fin k), ProperExcept G k u f →
      Function.Bijective (fun a : G.neighborSet u => f a.val))
    {v x y : V} {f : V → Fin k} (hf : ProperExcept G k v f)
    (hvx : G.Adj v x) (hvy : G.Adj v y) :
    ∃ hx : x ∈ KempeSet k v f (f x) (f y), ∃ hy : y ∈ KempeSet k v f (f x) (f y),
      (G.induce (KempeSet k v f (f x) (f y))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hx : x ∈ KempeSet k v f (f x) (f y) := ⟨(G.ne_of_adj hvx).symm, Or.inl rfl⟩
  have hy : y ∈ KempeSet k v f (f x) (f y) := ⟨(G.ne_of_adj hvy).symm, Or.inr rfl⟩
  refine ⟨hx, hy, ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl _
  have hcol : f x ≠ f y := fun h => hxy (congrArg Subtype.val ((hbij v f hf).1
    (a₁ := ⟨x, hvx⟩) (a₂ := ⟨y, hvy⟩) h))
  by_contra hnr
  let f' := kempeSwap (G := G) v f (f x) (f y) x hx
  have hf' : ProperExcept G k v f' := kempeSwap_proper hf hcol hx
  have hfx' : f' x = f y := by
    simp [f', kempeSwap, hx, SimpleGraph.Reachable.refl]
  have hfy' : f' y = f y := by
    simp [f', kempeSwap, hy, hnr]
  have hinj := (hbij v f' hf').1
  have h1 : (⟨x, hvx⟩ : G.neighborSet v) = ⟨y, hvy⟩ := hinj (hfx'.trans hfy'.symm)
  exact hxy (congrArg Subtype.val h1)

private lemma not_reachable_of_closed_set {V : Type} {H : SimpleGraph V} {A : Set V}
    {x y : V} (hx : x ∈ A) (hy : y ∉ A) (hclosed : ∀ a ∈ A, ∀ b, H.Adj a b → b ∈ A) :
    ¬ H.Reachable x y := by
  rintro ⟨p⟩
  suffices ∀ {a b : V} (q : H.Walk a b), a ∈ A → b ∈ A from hy (this p hx)
  intro a b q ha
  induction q with
  | nil => exact ha
  | cons hab _ ih => exact ih (hclosed _ ha _ hab)

private lemma kempe_component_no_branch {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hbij : ∀ (u : V) (f : V → Fin k), ProperExcept G k u f →
      Function.Bijective (fun a : G.neighborSet u => f a.val))
    {v x y : V} {f : V → Fin k} (hf : ProperExcept G k v f)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y) :
    let T := KempeSet k v f (f x) (f y)
    ∃ (hx : x ∈ T) (hy : y ∈ T) (p : (G.induce T).Walk ⟨x, hx⟩ ⟨y, hy⟩),
      p.IsPath ∧
      (∀ z : V, ∀ hz : z ∈ T, (G.induce T).Reachable ⟨x, hx⟩ ⟨z, hz⟩ →
        (⟨z, hz⟩ : T) ∈ p.support) ∧
      (∀ i : ℕ, 0 < i → i < p.length →
        ∀ a b : V, a ≠ b → a ∈ T → b ∈ T → G.Adj (p.getVert i).val a → G.Adj (p.getVert i).val b →
          ∀ c : V, c ∈ T → G.Adj (p.getVert i).val c → c = a ∨ c = b) := by
  classical
  let _ := Fintype.ofFinite V
  let T := KempeSet k v f (f x) (f y)
  have hαβ : f x ≠ f y := fun h => hxy (congrArg Subtype.val ((hbij v f hf).1
    (a₁ := ⟨x, hvx⟩) (a₂ := ⟨y, hvy⟩) h))
  obtain ⟨hx, hy, hr⟩ := kempe_reachable hbij hf hvx hvy
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have huniq_x : ∀ w : T, (G.induce T).Adj ⟨x, hx⟩ w →
      ∀ w' : T, (G.induce T).Adj ⟨x, hx⟩ w' → w = w' := by
    intro w hw w' hw'
    have hfw : f w.val = f y := by
      rcases w.property.2 with h1 | h2
      · exact (hf x w.val hx.1 w.property.1 hw h1.symm).elim
      · exact h2
    have hfw' : f w'.val = f y := by
      rcases w'.property.2 with h1 | h2
      · exact (hf x w'.val hx.1 w'.property.1 hw' h1.symm).elim
      · exact h2
    obtain ⟨u, _, hu⟩ := unique_color_nbr_of_adj hbij hf hvx (f y) hαβ.symm
    exact Subtype.ext ((hu w.val ⟨w.property.1, hw, hfw⟩).trans
      (hu w'.val ⟨w'.property.1, hw', hfw'⟩).symm)
  have huniq_y : ∀ w : T, (G.induce T).Adj ⟨y, hy⟩ w →
      ∀ w' : T, (G.induce T).Adj ⟨y, hy⟩ w' → w = w' := by
    intro w hw w' hw'
    have hfw : f w.val = f x := by
      rcases w.property.2 with h1 | h2
      · exact h1
      · exact (hf y w.val hy.1 w.property.1 hw h2.symm).elim
    have hfw' : f w'.val = f x := by
      rcases w'.property.2 with h1 | h2
      · exact h1
      · exact (hf y w'.val hy.1 w'.property.1 hw' h2.symm).elim
    obtain ⟨u, _, hu⟩ := unique_color_nbr_of_adj hbij hf hvy (f x) hαβ
    exact Subtype.ext ((hu w.val ⟨w.property.1, hw, hfw⟩).trans
      (hu w'.val ⟨w'.property.1, hw', hfw'⟩).symm)
  have hp_len : 0 < p.length := by
    by_contra h0
    have h0' : p.length = 0 := by omega
    have hxy' : (⟨x, hx⟩ : T) = ⟨y, hy⟩ := Walk.eq_of_length_eq_zero h0'
    exact hxy (congrArg Subtype.val hxy')
  have hget_inj : ∀ i j : ℕ, i ≤ p.length → j ≤ p.length →
      p.getVert i = p.getVert j → i = j := by
    intro i j hi hj hij
    have hnd : p.support.Nodup := hp.support_nodup
    have hlen : p.support.length = p.length + 1 := Walk.length_support p
    have hi' : i < p.support.length := by omega
    have hj' : j < p.support.length := by omega
    rw [Walk.getVert_eq_support_getElem p hi, Walk.getVert_eq_support_getElem p hj] at hij
    exact (List.Nodup.getElem_inj_iff hnd).mp hij
  have hdeg_le_two : ∀ i : ℕ, 0 < i → i < p.length →
      ((G.induce T).neighborFinset (p.getVert i)).card ≤ 2 := by
    by_contra hbad
    push Not at hbad
    have hex : ∃ i : ℕ, 0 < i ∧ i < p.length ∧
        2 < ((G.induce T).neighborFinset (p.getVert i)).card := hbad
    let i := Nat.find hex
    obtain ⟨hi0, hilt, hcard⟩ := Nat.find_spec hex
    have hmin : ∀ j : ℕ, 0 < j → j < i →
        ((G.induce T).neighborFinset (p.getVert j)).card ≤ 2 := by
      intro j hj0 hji
      by_contra hgt
      have := Nat.find_min hex hji
      exact this ⟨hj0, lt_trans hji hilt, lt_of_not_ge hgt⟩
    let w : T := p.getVert i
    have hw_ne_x : w.val ≠ x := fun h => by
      have : p.getVert i = p.getVert 0 := Subtype.ext (by simpa [w] using h)
      have := hget_inj i 0 hilt.le (Nat.zero_le _) this
      omega
    have hw_ne_y : w.val ≠ y := fun h => by
      have : p.getVert i = p.getVert p.length := Subtype.ext (by simpa [w] using h)
      have := hget_inj i p.length hilt.le le_rfl this
      omega
    have hvw : ¬ G.Adj v w.val := by
      intro hadj
      rcases w.property.2 with h1 | h2
      · exact hw_ne_x (congrArg Subtype.val ((hbij v f hf).1
          (a₁ := ⟨w.val, hadj⟩) (a₂ := ⟨x, hvx⟩) h1))
      · exact hw_ne_y (congrArg Subtype.val ((hbij v f hf).1
          (a₁ := ⟨w.val, hadj⟩) (a₂ := ⟨y, hvy⟩) h2))
    have hreach_v : G.Reachable v w.val := by
      have h1 : G.Reachable v x := hvx.reachable
      have h2 : (G.induce T).Reachable ⟨x, hx⟩ w := ⟨p.takeUntil w (Walk.getVert_mem_support p i)⟩
      have h3 : G.Reachable x w.val := by
        obtain ⟨q⟩ := h2
        exact ⟨q.map (SimpleGraph.Embedding.induce T).toHom⟩
      exact h1.trans h3
    have hdeg_w : (G.neighborSet w.val).ncard = k :=
      ncard_neighborSet_of_reachable hbij hf hreach_v
    have hcol_exists : ∃ δ : Fin k, δ ≠ f x ∧ δ ≠ f y ∧ ∀ u : V, G.Adj w.val u → f u ≠ δ := by
      let N : Finset V := (G.neighborSet w.val).toFinset
      have hNcard : N.card = k := by
        rw [← Set.ncard_eq_toFinset_card', hdeg_w]
      let NT : Finset V := ((G.induce T).neighborFinset w).image Subtype.val
      have hNTsub : NT ⊆ N := by
        intro u hu
        rw [mem_image] at hu
        obtain ⟨z, hz, rfl⟩ := hu
        rw [SimpleGraph.mem_neighborFinset] at hz
        exact Set.mem_toFinset.mpr hz
      have hNTcard : 3 ≤ NT.card := by
        rw [card_image_of_injective _ Subtype.val_injective]
        change 2 < ((G.induce T).neighborFinset w).card at hcard
        omega
      let other : Fin k := if f w.val = f x then f y else f x
      have hNTcol : ∀ u ∈ NT, f u = other := by
        intro u hu
        rw [mem_image] at hu
        obtain ⟨z, hz, rfl⟩ := hu
        rw [SimpleGraph.mem_neighborFinset] at hz
        have hne : f w.val ≠ f z.val := hf w.val z.val w.property.1 z.property.1 hz
        rcases w.property.2 with h1 | h2 <;> rcases z.property.2 with h3 | h4
        · exact (hne (h1.trans h3.symm)).elim
        · simp [other, h1, h4]
        · simp [other, h2, hαβ.symm, h3]
        · exact (hne (h2.trans h4.symm)).elim
      have himg_sub : (N.image f) ⊆ insert other ((N \ NT).image f) := by
        intro c hc
        rw [mem_image] at hc
        obtain ⟨u, huN, rfl⟩ := hc
        by_cases huNT : u ∈ NT
        · rw [hNTcol u huNT]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_image.mpr ⟨u, mem_sdiff.mpr ⟨huN, huNT⟩, rfl⟩)
      have himg_card : (N.image f).card ≤ k - 2 := by
        have hleN := card_le_card hNTsub
        calc (N.image f).card
            ≤ (insert other ((N \ NT).image f)).card := card_le_card himg_sub
          _ ≤ ((N \ NT).image f).card + 1 := card_insert_le _ _
          _ ≤ (N \ NT).card + 1 := Nat.add_le_add_right card_image_le 1
          _ = N.card - NT.card + 1 := by rw [card_sdiff_of_subset hNTsub]
          _ ≤ k - 2 := by omega
      let used : Finset (Fin k) := insert (f x) (insert (f y) (N.image f))
      have hother_in : other ∈ ({f x, f y} : Finset (Fin k)) := by
        dsimp only [other]; split_ifs <;> simp
      have hother_in_img : other ∈ N.image f := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < NT.card)
        exact mem_image.mpr ⟨u, hNTsub hu, hNTcol u hu⟩
      have hused_card : used.card ≤ k - 1 := by
        have hsub_u : used ⊆ insert (f w.val) (N.image f) := by
          intro c hc
          simp only [used, mem_insert] at hc
          rcases hc with rfl | rfl | hc
          · rcases w.property.2 with h1 | h2
            · rw [← h1]; exact mem_insert_self _ _
            · have : other = f x := by simp [other, h2, hαβ.symm]
              rw [← this]; exact mem_insert_of_mem hother_in_img
          · rcases w.property.2 with h1 | h2
            · have : other = f y := by simp [other, h1]
              rw [← this]; exact mem_insert_of_mem hother_in_img
            · rw [← h2]; exact mem_insert_self _ _
          · exact mem_insert_of_mem hc
        calc used.card ≤ (insert (f w.val) (N.image f)).card := card_le_card hsub_u
          _ ≤ (N.image f).card + 1 := card_insert_le _ _
          _ ≤ k - 1 := by omega
      have hlt_univ : used.card < (Finset.univ : Finset (Fin k)).card := by
        rw [card_univ, Fintype.card_fin]; omega
      obtain ⟨δ, _, hδnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
      simp only [used, mem_insert, not_or] at hδnot
      refine ⟨δ, hδnot.1, hδnot.2.1, ?_⟩
      intro u hwu hfu
      exact hδnot.2.2 (mem_image.mpr ⟨u, Set.mem_toFinset.mpr hwu, hfu⟩)
    obtain ⟨δ, hδx, hδy, hδnbr⟩ := hcol_exists
    let f' := Function.update f w.val δ
    have hf' : ProperExcept G k v f' := by
      intro a b hav hbv hab
      by_cases haw : a = w.val
      · subst a
        have hbw : b ≠ w.val := (G.ne_of_adj hab).symm
        simp only [f', Function.update_self, Function.update_of_ne hbw]
        exact (hδnbr b hab).symm
      · by_cases hbw : b = w.val
        · subst b
          simp only [f', Function.update_self, Function.update_of_ne haw]
          exact hδnbr a hab.symm
        · simp only [f', Function.update_of_ne haw, Function.update_of_ne hbw]
          exact hf a b hav hbv hab
    have hf'x : f' x = f x := Function.update_of_ne hw_ne_x.symm δ f
    have hf'y : f' y = f y := Function.update_of_ne hw_ne_y.symm δ f
    obtain ⟨hx', hy', hr'⟩ := kempe_reachable hbij hf' hvx hvy
    let T' := KempeSet k v f' (f' x) (f' y)
    have hT'sub : ∀ u : V, u ∈ T' → u ∈ T ∧ u ≠ w.val := by
      intro u hu
      have huw : u ≠ w.val := by
        rintro rfl
        rcases hu.2 with h1 | h2
        · simp only [f', Function.update_self, hf'x] at h1; exact hδx h1
        · simp only [f', Function.update_self, hf'y] at h2; exact hδy h2
      refine ⟨⟨hu.1, ?_⟩, huw⟩
      rcases hu.2 with h1 | h2
      · simp only [f', Function.update_of_ne huw, hf'x] at h1; exact Or.inl h1
      · simp only [f', Function.update_of_ne huw, hf'y] at h2; exact Or.inr h2
    let A : Set T' := {u : T' | ∃ j : ℕ, j < i ∧ (p.getVert j).val = u.val}
    have hxA : (⟨x, hx'⟩ : T') ∈ A := ⟨0, hi0, by simp⟩
    have hyA : (⟨y, hy'⟩ : T') ∉ A := by
      rintro ⟨j, hji, hjy⟩
      have h1 : p.getVert j = p.getVert p.length := Subtype.ext (by simpa using hjy)
      have := hget_inj j p.length (le_of_lt (lt_trans hji hilt)) le_rfl h1
      omega
    have hAclosed : ∀ a ∈ A, ∀ b : T', (G.induce T').Adj a b → b ∈ A := by
      rintro a ⟨j, hji, hja⟩ b hab
      have hbT : b.val ∈ T := (hT'sub b.val b.property).1
      have hbw : b.val ≠ w.val := (hT'sub b.val b.property).2
      have haT : p.getVert j = ⟨a.val, (hT'sub a.val a.property).1⟩ := Subtype.ext hja
      have hadjT : (G.induce T).Adj (p.getVert j) ⟨b.val, hbT⟩ := by
        change G.Adj (p.getVert j).val b.val
        rw [hja]; exact hab
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have h1adj : (G.induce T).Adj ⟨x, hx⟩ (p.getVert 1) := by
          have := p.adj_getVert_succ (i := 0) (by omega)
          simpa using this
        have hbeq : (⟨b.val, hbT⟩ : T) = p.getVert 1 :=
          huniq_x ⟨b.val, hbT⟩ (by simpa [Walk.getVert_zero] using hadjT) (p.getVert 1) h1adj
        have h1ne : 1 ≠ i := by
          intro h1i
          apply hbw
          rw [congrArg Subtype.val hbeq, h1i]
        exact ⟨1, by omega, (congrArg Subtype.val hbeq).symm⟩
      · have hcardj := hmin j hj0 hji
        have hprev_adj : (G.induce T).Adj (p.getVert j) (p.getVert (j - 1)) := by
          have := p.adj_getVert_succ (i := j - 1) (by omega)
          rw [show j - 1 + 1 = j by omega] at this
          exact this.symm
        have hnext_adj : (G.induce T).Adj (p.getVert j) (p.getVert (j + 1)) :=
          p.adj_getVert_succ (i := j) (by omega)
        have hpn_ne : p.getVert (j - 1) ≠ p.getVert (j + 1) := by
          intro heq
          have := hget_inj (j - 1) (j + 1) (by omega) (by omega) heq
          omega
        have hsub2 : ({p.getVert (j - 1), p.getVert (j + 1)} : Finset T) ⊆
            (G.induce T).neighborFinset (p.getVert j) := by
          intro q hq
          simp only [mem_insert, mem_singleton] at hq
          rw [SimpleGraph.mem_neighborFinset]
          rcases hq with rfl | rfl
          · exact hprev_adj
          · exact hnext_adj
        have heq2 : ({p.getVert (j - 1), p.getVert (j + 1)} : Finset T) =
            (G.induce T).neighborFinset (p.getVert j) := by
          apply Finset.eq_of_subset_of_card_le hsub2
          rw [card_pair hpn_ne]
          exact hcardj
        have hbmem : (⟨b.val, hbT⟩ : T) ∈ ({p.getVert (j - 1), p.getVert (j + 1)} : Finset T) := by
          rw [heq2, SimpleGraph.mem_neighborFinset]
          exact hadjT
        simp only [mem_insert, mem_singleton] at hbmem
        rcases hbmem with h1 | h2
        · exact ⟨j - 1, by omega, (congrArg Subtype.val h1).symm⟩
        · have hj1ne : j + 1 ≠ i := by
            intro heq
            apply hbw
            rw [congrArg Subtype.val h2, heq]
          exact ⟨j + 1, by omega, (congrArg Subtype.val h2).symm⟩
    exact not_reachable_of_closed_set hxA hyA hAclosed hr'
  refine ⟨hx, hy, p, hp, ?_, ?_⟩
  · intro z hz hrz
    have hclosed : ∀ a : T, a ∈ p.support → ∀ b : T, (G.induce T).Adj a b → b ∈ p.support := by
      intro a ha b hab
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      have hlen : p.support.length = p.length + 1 := Walk.length_support p
      have hjle : j ≤ p.length := by omega
      rw [← Walk.getVert_eq_support_getElem p hjle] at hab
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have h1adj : (G.induce T).Adj ⟨x, hx⟩ (p.getVert 1) := by
          have := p.adj_getVert_succ (i := 0) (by omega)
          simpa using this
        have hbeq : b = p.getVert 1 :=
          huniq_x b (by simpa [Walk.getVert_zero] using hab) (p.getVert 1) h1adj
        rw [hbeq]
        exact Walk.getVert_mem_support p 1
      · rcases eq_or_lt_of_le hjle with rfl | hjlt
        · have hpadj : (G.induce T).Adj ⟨y, hy⟩ (p.getVert (p.length - 1)) := by
            have := p.adj_getVert_succ (i := p.length - 1) (by omega)
            rw [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at this
            exact this.symm
          have hbeq : b = p.getVert (p.length - 1) :=
            huniq_y b (by simpa [Walk.getVert_length] using hab) (p.getVert (p.length - 1)) hpadj
          rw [hbeq]
          exact Walk.getVert_mem_support p (p.length - 1)
        · have hcardj := hdeg_le_two j hj0 hjlt
          have hprev_adj : (G.induce T).Adj (p.getVert j) (p.getVert (j - 1)) := by
            have := p.adj_getVert_succ (i := j - 1) (by omega)
            rw [show j - 1 + 1 = j by omega] at this
            exact this.symm
          have hnext_adj : (G.induce T).Adj (p.getVert j) (p.getVert (j + 1)) :=
            p.adj_getVert_succ (i := j) (by omega)
          have hpn_ne : p.getVert (j - 1) ≠ p.getVert (j + 1) := by
            intro heq
            have := hget_inj (j - 1) (j + 1) (by omega) (by omega) heq
            omega
          have hsub2 : ({p.getVert (j - 1), p.getVert (j + 1)} : Finset T) ⊆
              (G.induce T).neighborFinset (p.getVert j) := by
            intro q hq
            simp only [mem_insert, mem_singleton] at hq
            rw [SimpleGraph.mem_neighborFinset]
            rcases hq with rfl | rfl
            · exact hprev_adj
            · exact hnext_adj
          have heq2 : ({p.getVert (j - 1), p.getVert (j + 1)} : Finset T) =
              (G.induce T).neighborFinset (p.getVert j) := by
            apply Finset.eq_of_subset_of_card_le hsub2
            rw [card_pair hpn_ne]
            exact hcardj
          have hbmem : b ∈ ({p.getVert (j - 1), p.getVert (j + 1)} : Finset T) := by
            rw [heq2, SimpleGraph.mem_neighborFinset]
            exact hab
          simp only [mem_insert, mem_singleton] at hbmem
          rcases hbmem with rfl | rfl
          · exact Walk.getVert_mem_support p (j - 1)
          · exact Walk.getVert_mem_support p (j + 1)
    obtain ⟨q⟩ := hrz
    suffices ∀ {a b : T} (w : (G.induce T).Walk a b), a ∈ p.support → b ∈ p.support from
      this q (Walk.start_mem_support p)
    intro a b w ha
    induction w with
    | nil => exact ha
    | cons hab _ ih => exact ih (hclosed _ ha _ hab)
  · intro i hi0 hilt a b hab haT hbT haadj hbadj c hcT hcadj
    have hcardj := hdeg_le_two i hi0 hilt
    have hab' : (⟨a, haT⟩ : T) ≠ ⟨b, hbT⟩ := fun h => hab (congrArg Subtype.val h)
    have hsub2 : ({⟨a, haT⟩, ⟨b, hbT⟩} : Finset T) ⊆
        (G.induce T).neighborFinset (p.getVert i) := by
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rw [SimpleGraph.mem_neighborFinset]
      rcases hq with rfl | rfl
      · exact haadj
      · exact hbadj
    have heq2 : ({⟨a, haT⟩, ⟨b, hbT⟩} : Finset T) =
        (G.induce T).neighborFinset (p.getVert i) := by
      apply Finset.eq_of_subset_of_card_le hsub2
      rw [card_pair hab']
      exact hcardj
    have hcmem : (⟨c, hcT⟩ : T) ∈ ({⟨a, haT⟩, ⟨b, hbT⟩} : Finset T) := by
      rw [heq2, SimpleGraph.mem_neighborFinset]
      exact hcadj
    simp only [mem_insert, mem_singleton] at hcmem
    rcases hcmem with h1 | h2
    · exact Or.inl (congrArg Subtype.val h1)
    · exact Or.inr (congrArg Subtype.val h2)

private lemma kempe_inter_singleton {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hbij : ∀ (u : V) (f : V → Fin k), ProperExcept G k u f →
      Function.Bijective (fun a : G.neighborSet u => f a.val))
    {v x y z : V} {f : V → Fin k} (hf : ProperExcept G k v f)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvz : G.Adj v z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : V} (hw1 : w ∈ KempeSet k v f (f x) (f y)) (hw2 : w ∈ KempeSet k v f (f x) (f z))
    (hr1 : (G.induce (KempeSet k v f (f x) (f y))).Reachable ⟨x, ⟨(G.ne_of_adj hvx).symm, Or.inl rfl⟩⟩ ⟨w, hw1⟩)
    (hr2 : (G.induce (KempeSet k v f (f x) (f z))).Reachable ⟨x, ⟨(G.ne_of_adj hvx).symm, Or.inl rfl⟩⟩ ⟨w, hw2⟩) :
    w = x := by
  classical
  let _ := Fintype.ofFinite V
  by_contra hwx
  have hαβ : f x ≠ f y := fun h => hxy (congrArg Subtype.val ((hbij v f hf).1
    (a₁ := ⟨x, hvx⟩) (a₂ := ⟨y, hvy⟩) h))
  have hαγ : f x ≠ f z := fun h => hxz (congrArg Subtype.val ((hbij v f hf).1
    (a₁ := ⟨x, hvx⟩) (a₂ := ⟨z, hvz⟩) h))
  have hβγ : f y ≠ f z := fun h => hyz (congrArg Subtype.val ((hbij v f hf).1
    (a₁ := ⟨y, hvy⟩) (a₂ := ⟨z, hvz⟩) h))
  have hfw : f w = f x := by
    rcases hw1.2 with h1 | h2
    · exact h1
    · rcases hw2.2 with h3 | h4
      · exact h3
      · exact (hβγ (h2.symm.trans h4)).elim
  have hwy : w ≠ y := fun h => hαβ (hfw.symm.trans (congrArg f h))
  have hwz : w ≠ z := fun h => hαγ (hfw.symm.trans (congrArg f h))
  obtain ⟨hx1, hy1, p1, hp1, hsup1, hdeg1⟩ := kempe_component_no_branch hbij hf hvx hvy hxy
  obtain ⟨hx2, hz2, p2, hp2, hsup2, _⟩ := kempe_component_no_branch hbij hf hvx hvz hxz
  have hmem1 : (⟨w, hw1⟩ : KempeSet k v f (f x) (f y)) ∈ p1.support := hsup1 w hw1 hr1
  have hmem2 : (⟨w, hw2⟩ : KempeSet k v f (f x) (f z)) ∈ p2.support := hsup2 w hw2 hr2
  obtain ⟨i1, hi1, hget1⟩ := List.mem_iff_getElem.mp hmem1
  obtain ⟨i2, hi2, hget2⟩ := List.mem_iff_getElem.mp hmem2
  have hlen1 : p1.support.length = p1.length + 1 := Walk.length_support p1
  have hlen2 : p2.support.length = p2.length + 1 := Walk.length_support p2
  have hi1_le : i1 ≤ p1.length := by omega
  have hi2_le : i2 ≤ p2.length := by omega
  rw [← Walk.getVert_eq_support_getElem p1 hi1_le] at hget1
  rw [← Walk.getVert_eq_support_getElem p2 hi2_le] at hget2
  have hi1_pos : 0 < i1 := by
    by_contra h0
    have h0' : i1 = 0 := by omega
    subst h0'
    simp only [Walk.getVert_zero] at hget1
    exact hwx (congrArg Subtype.val hget1).symm
  have hi1_lt : i1 < p1.length := by
    by_contra hge
    have hge' : i1 = p1.length := by omega
    subst hge'
    simp only [Walk.getVert_length] at hget1
    exact hwy (congrArg Subtype.val hget1).symm
  have hi2_pos : 0 < i2 := by
    by_contra h0
    have h0' : i2 = 0 := by omega
    subst h0'
    simp only [Walk.getVert_zero] at hget2
    exact hwx (congrArg Subtype.val hget2).symm
  have hi2_lt : i2 < p2.length := by
    by_contra hge
    have hge' : i2 = p2.length := by omega
    subst hge'
    simp only [Walk.getVert_length] at hget2
    exact hwz (congrArg Subtype.val hget2).symm
  have hget1_inj : ∀ a b : ℕ, a ≤ p1.length → b ≤ p1.length →
      p1.getVert a = p1.getVert b → a = b := by
    intro a b ha hb hab
    rw [Walk.getVert_eq_support_getElem p1 ha, Walk.getVert_eq_support_getElem p1 hb] at hab
    exact (List.Nodup.getElem_inj_iff hp1.support_nodup).mp hab
  have hget2_inj : ∀ a b : ℕ, a ≤ p2.length → b ≤ p2.length →
      p2.getVert a = p2.getVert b → a = b := by
    intro a b ha hb hab
    rw [Walk.getVert_eq_support_getElem p2 ha, Walk.getVert_eq_support_getElem p2 hb] at hab
    exact (List.Nodup.getElem_inj_iff hp2.support_nodup).mp hab
  let b1 : V := (p1.getVert (i1 - 1)).val
  let b2 : V := (p1.getVert (i1 + 1)).val
  let c1 : V := (p2.getVert (i2 - 1)).val
  let c2 : V := (p2.getVert (i2 + 1)).val
  have hb1_adj : G.Adj w b1 := by
    have := p1.adj_getVert_succ (i := i1 - 1) (by omega)
    rw [show i1 - 1 + 1 = i1 by omega, hget1] at this
    exact this.symm
  have hb2_adj : G.Adj w b2 := by
    have := p1.adj_getVert_succ (i := i1) (by omega)
    rw [hget1] at this
    exact this
  have hc1_adj : G.Adj w c1 := by
    have := p2.adj_getVert_succ (i := i2 - 1) (by omega)
    rw [show i2 - 1 + 1 = i2 by omega, hget2] at this
    exact this.symm
  have hc2_adj : G.Adj w c2 := by
    have := p2.adj_getVert_succ (i := i2) (by omega)
    rw [hget2] at this
    exact this
  have hb12_ne : b1 ≠ b2 := by
    intro heq
    have := hget1_inj (i1 - 1) (i1 + 1) (by omega) (by omega) (Subtype.ext heq)
    omega
  have hc12_ne : c1 ≠ c2 := by
    intro heq
    have := hget2_inj (i2 - 1) (i2 + 1) (by omega) (by omega) (Subtype.ext heq)
    omega
  have hfb1 : f b1 = f y := by
    rcases (p1.getVert (i1 - 1)).property.2 with h1 | h2
    · exact (hf w b1 hw1.1 (p1.getVert (i1 - 1)).property.1 hb1_adj (hfw.trans h1.symm)).elim
    · exact h2
  have hfb2 : f b2 = f y := by
    rcases (p1.getVert (i1 + 1)).property.2 with h1 | h2
    · exact (hf w b2 hw1.1 (p1.getVert (i1 + 1)).property.1 hb2_adj (hfw.trans h1.symm)).elim
    · exact h2
  have hfc1 : f c1 = f z := by
    rcases (p2.getVert (i2 - 1)).property.2 with h1 | h2
    · exact (hf w c1 hw2.1 (p2.getVert (i2 - 1)).property.1 hc1_adj (hfw.trans h1.symm)).elim
    · exact h2
  have hfc2 : f c2 = f z := by
    rcases (p2.getVert (i2 + 1)).property.2 with h1 | h2
    · exact (hf w c2 hw2.1 (p2.getVert (i2 + 1)).property.1 hc2_adj (hfw.trans h1.symm)).elim
    · exact h2
  have hreach_v : G.Reachable v w := by
    have h1 : G.Reachable v x := hvx.reachable
    obtain ⟨q⟩ := hr1
    exact h1.trans ⟨q.map (SimpleGraph.Embedding.induce _).toHom⟩
  have hdeg_w : (G.neighborSet w).ncard = k :=
    ncard_neighborSet_of_reachable hbij hf hreach_v
  let N : Finset V := (G.neighborSet w).toFinset
  have hNcard : N.card = k := by rw [← Set.ncard_eq_toFinset_card', hdeg_w]
  let Q : Finset V := {b1, b2, c1, c2}
  have hQsub : Q ⊆ N := by
    intro u hu
    simp only [Q, mem_insert, mem_singleton] at hu
    rw [Set.mem_toFinset]
    rcases hu with rfl | rfl | rfl | rfl
    · exact hb1_adj
    · exact hb2_adj
    · exact hc1_adj
    · exact hc2_adj
  have hQcard : Q.card = 4 := by
    have hbc1 : b1 ≠ c1 := fun h => hβγ (hfb1.symm.trans ((congrArg f h).trans hfc1))
    have hbc2 : b1 ≠ c2 := fun h => hβγ (hfb1.symm.trans ((congrArg f h).trans hfc2))
    have hbc3 : b2 ≠ c1 := fun h => hβγ (hfb2.symm.trans ((congrArg f h).trans hfc1))
    have hbc4 : b2 ≠ c2 := fun h => hβγ (hfb2.symm.trans ((congrArg f h).trans hfc2))
    simp [Q, hb12_ne, hc12_ne, hbc1, hbc2, hbc3, hbc4]
  have hk4 : 4 ≤ k := by
    have := card_le_card hQsub
    omega
  have himg_sub : N.image f ⊆ insert (f y) (insert (f z) ((N \ Q).image f)) := by
    intro c hc
    rw [mem_image] at hc
    obtain ⟨u, huN, rfl⟩ := hc
    by_cases huQ : u ∈ Q
    · simp only [Q, mem_insert, mem_singleton] at huQ
      rcases huQ with rfl | rfl | rfl | rfl
      · simp [hfb1]
      · simp [hfb2]
      · simp [hfc1]
      · simp [hfc2]
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨u, mem_sdiff.mpr ⟨huN, huQ⟩, rfl⟩))
  have himg_card : (N.image f).card ≤ k - 2 := by
    calc (N.image f).card
        ≤ (insert (f y) (insert (f z) ((N \ Q).image f))).card := card_le_card himg_sub
      _ ≤ (insert (f z) ((N \ Q).image f)).card + 1 := card_insert_le _ _
      _ ≤ ((N \ Q).image f).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
      _ ≤ (N \ Q).card + 2 := by have := card_image_le (f := f) (s := N \ Q); omega
      _ = N.card - Q.card + 2 := by rw [card_sdiff_of_subset hQsub]
      _ = k - 2 := by omega
  let used : Finset (Fin k) := insert (f x) (N.image f)
  have hused_card : used.card ≤ k - 1 := by
    calc used.card ≤ (N.image f).card + 1 := card_insert_le _ _
      _ ≤ k - 1 := by omega
  have hlt_univ : used.card < (Finset.univ : Finset (Fin k)).card := by
    rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨δ, _, hδnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  simp only [used, mem_insert, not_or] at hδnot
  have hδx : δ ≠ f x := hδnot.1
  have hδnbr : ∀ u : V, G.Adj w u → f u ≠ δ := fun u hwu hfu =>
    hδnot.2 (mem_image.mpr ⟨u, Set.mem_toFinset.mpr hwu, hfu⟩)
  have hδy : δ ≠ f y := fun h => hδnbr b1 hb1_adj (hfb1.trans h.symm)
  let f' := Function.update f w δ
  have hf' : ProperExcept G k v f' := by
    intro a b hav hbv hab
    by_cases haw : a = w
    · subst haw
      have hbw : b ≠ a := (G.ne_of_adj hab).symm
      simp only [f', Function.update_self, Function.update_of_ne hbw]
      exact (hδnbr b hab).symm
    · by_cases hbw : b = w
      · subst hbw
        simp only [f', Function.update_self, Function.update_of_ne haw]
        exact hδnbr a hab.symm
      · simp only [f', Function.update_of_ne haw, Function.update_of_ne hbw]
        exact hf a b hav hbv hab
  have hf'x : f' x = f x := Function.update_of_ne (Ne.symm hwx) δ f
  have hf'y : f' y = f y := Function.update_of_ne (Ne.symm hwy) δ f
  obtain ⟨hx', hy', hr'⟩ := kempe_reachable hbij hf' hvx hvy
  let T1 := KempeSet k v f (f x) (f y)
  let T' := KempeSet k v f' (f' x) (f' y)
  have hT'sub : ∀ u : V, u ∈ T' → u ∈ T1 ∧ u ≠ w := by
    intro u hu
    have huw : u ≠ w := by
      rintro rfl
      rcases hu.2 with h1 | h2
      · simp only [f', Function.update_self, hf'x] at h1; exact hδx h1
      · simp only [f', Function.update_self, hf'y] at h2; exact hδy h2
    refine ⟨⟨hu.1, ?_⟩, huw⟩
    rcases hu.2 with h1 | h2
    · simp only [f', Function.update_of_ne huw, hf'x] at h1; exact Or.inl h1
    · simp only [f', Function.update_of_ne huw, hf'y] at h2; exact Or.inr h2
  let A : Set T' := {u : T' | ∃ j : ℕ, j < i1 ∧ (p1.getVert j).val = u.val}
  have hxA : (⟨x, hx'⟩ : T') ∈ A := ⟨0, hi1_pos, by simp⟩
  have hyA : (⟨y, hy'⟩ : T') ∉ A := by
    rintro ⟨j, hji, hjy⟩
    have h1 : p1.getVert j = p1.getVert p1.length := Subtype.ext (by simpa using hjy)
    have := hget1_inj j p1.length (by omega) le_rfl h1
    omega
  have huniq_x : ∀ q : T1, (G.induce T1).Adj ⟨x, hx1⟩ q →
      ∀ q' : T1, (G.induce T1).Adj ⟨x, hx1⟩ q' → q = q' := by
    intro q hq q' hq'
    have hfq : f q.val = f y := by
      rcases q.property.2 with h1 | h2
      · exact (hf x q.val hx1.1 q.property.1 hq h1.symm).elim
      · exact h2
    have hfq' : f q'.val = f y := by
      rcases q'.property.2 with h1 | h2
      · exact (hf x q'.val hx1.1 q'.property.1 hq' h1.symm).elim
      · exact h2
    obtain ⟨u, _, hu⟩ := unique_color_nbr_of_adj hbij hf hvx (f y) hαβ.symm
    exact Subtype.ext ((hu q.val ⟨q.property.1, hq, hfq⟩).trans
      (hu q'.val ⟨q'.property.1, hq', hfq'⟩).symm)
  have hAclosed : ∀ a ∈ A, ∀ b : T', (G.induce T').Adj a b → b ∈ A := by
    rintro a ⟨j, hji, hja⟩ b hab
    have hbT : b.val ∈ T1 := (hT'sub b.val b.property).1
    have hbw : b.val ≠ w := (hT'sub b.val b.property).2
    have hadjT : (G.induce T1).Adj (p1.getVert j) ⟨b.val, hbT⟩ := by
      change G.Adj (p1.getVert j).val b.val
      rw [hja]; exact hab
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have h1adj : (G.induce T1).Adj ⟨x, hx1⟩ (p1.getVert 1) := by
        have := p1.adj_getVert_succ (i := 0) (by omega)
        simpa using this
      have hbeq : (⟨b.val, hbT⟩ : T1) = p1.getVert 1 :=
        huniq_x ⟨b.val, hbT⟩ (by simpa [Walk.getVert_zero] using hadjT) (p1.getVert 1) h1adj
      have h1ne : 1 ≠ i1 := by
        intro h1i
        apply hbw
        rw [congrArg Subtype.val hbeq, h1i, hget1]
      exact ⟨1, by omega, (congrArg Subtype.val hbeq).symm⟩
    · have hprev_adj : G.Adj (p1.getVert j).val (p1.getVert (j - 1)).val := by
        have := p1.adj_getVert_succ (i := j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at this
        exact this.symm
      have hnext_adj : G.Adj (p1.getVert j).val (p1.getVert (j + 1)).val :=
        p1.adj_getVert_succ (i := j) (by omega)
      have hpn_ne : (p1.getVert (j - 1)).val ≠ (p1.getVert (j + 1)).val := by
        intro heq
        have := hget1_inj (j - 1) (j + 1) (by omega) (by omega) (Subtype.ext heq)
        omega
      have hchoice := hdeg1 j hj0 (by omega) _ _ hpn_ne
        (p1.getVert (j - 1)).property (p1.getVert (j + 1)).property
        hprev_adj hnext_adj b.val hbT hadjT
      rcases hchoice with h1 | h2
      · exact ⟨j - 1, by omega, h1.symm⟩
      · have hj1ne : j + 1 ≠ i1 := by
          intro heq
          apply hbw
          rw [h2, heq, hget1]
        exact ⟨j + 1, by omega, h2.symm⟩
  exact not_reachable_of_closed_set hxA hyA hAclosed hr'

end OMA.P_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H3

open OMA.P_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H3 SimpleGraph
open scoped Classical

theorem OMA.solution :
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1.H3 := by
  intro V _ G k v c hk hc hbij _
  intro x hx y hy hxy
  by_contra hnotadj
  have hvx : G.Adj v x := hx
  have hvy : G.Adj v y := hy
  have hαβ : c x ≠ c y := fun h => hxy (congrArg Subtype.val ((hbij v c hc).1
    (a₁ := ⟨x, hvx⟩) (a₂ := ⟨y, hvy⟩) h))
  have hex_γ : ∃ γ : Fin k, γ ≠ c x ∧ γ ≠ c y := by
    have hlt : ({c x, c y} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_pair hαβ, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hγ
    exact ⟨γ, hγ.1, hγ.2⟩
  obtain ⟨γ, hγα, hγβ⟩ := hex_γ
  obtain ⟨⟨z, hvz⟩, hcz⟩ := (hbij v c hc).2 γ
  dsimp only at hcz
  have hxz : x ≠ z := fun h => hγα (hcz.symm.trans (congrArg c h.symm))
  have hyz : y ≠ z := fun h => hγβ (hcz.symm.trans (congrArg c h.symm))
  have hαz : c x ≠ c z := by rw [hcz]; exact hγα.symm
  obtain ⟨hx1, hy1, p, hp, hsup1, _⟩ := kempe_component_no_branch hbij hc hvx hvy hxy
  have hp_len2 : 2 ≤ p.length := by
    by_contra hlt
    have hp0 : p.length ≠ 0 := by
      intro h0
      exact hxy (congrArg Subtype.val (Walk.eq_of_length_eq_zero h0))
    have hp1 : p.length = 1 := by omega
    have hadj : (G.induce (KempeSet k v c (c x) (c y))).Adj (p.getVert 0) (p.getVert 1) :=
      p.adj_getVert_succ (i := 0) (by omega)
    rw [Walk.getVert_zero, show (1 : ℕ) = p.length by omega, Walk.getVert_length] at hadj
    exact hnotadj hadj
  let u : KempeSet k v c (c x) (c y) := p.getVert 1
  have hxu : G.Adj x u.val := by
    have := p.adj_getVert_succ (i := 0) (by omega)
    simpa [u] using this
  have hcu : c u.val = c y := by
    rcases u.property.2 with h1 | h2
    · exact (hc x u.val hx1.1 u.property.1 hxu h1.symm).elim
    · exact h2
  have huy : u.val ≠ y := fun h => hnotadj (h ▸ hxu)
  have hx2 : x ∈ KempeSet k v c (c x) (c z) := ⟨hx1.1, Or.inl rfl⟩
  have hz2 : z ∈ KempeSet k v c (c x) (c z) := ⟨(G.ne_of_adj hvz).symm, Or.inr rfl⟩
  obtain ⟨_, _, hrxz⟩ := kempe_reachable hbij hc hvx hvz
  let c' := kempeSwap (G := G) v c (c x) (c z) x hx2
  have hc' : ProperExcept G k v c' := kempeSwap_proper hc hαz hx2
  have hc'x : c' x = c z := by
    dsimp only [c']
    rw [kempeSwap_of_reachable hx2 (SimpleGraph.Reachable.refl _)]
    simp
  have hc'z : c' z = c x := by
    dsimp only [c']
    rw [kempeSwap_of_reachable hz2 hrxz, if_neg hαz.symm]
  have hc'y : c' y = c y := by
    have hynot : y ∉ KempeSet k v c (c x) (c z) := by
      rintro ⟨_, h1 | h2⟩
      · exact hαβ h1.symm
      · exact hγβ (hcz.symm.trans h2.symm)
    exact kempeSwap_of_notMem hynot
  have hc'u : c' u.val = c y := by
    have hunot : u.val ∉ KempeSet k v c (c x) (c z) := by
      rintro ⟨_, h1 | h2⟩
      · exact hαβ (hcu.symm.trans h1).symm
      · exact hγβ (hcz.symm.trans (h2.symm.trans hcu))
    exact (kempeSwap_of_notMem hunot).trans hcu
  have htail_same : ∀ j : ℕ, 1 ≤ j → j ≤ p.length → c' (p.getVert j).val = c (p.getVert j).val := by
    intro j hj1 hjle
    have hqx : (p.getVert j).val ≠ x := by
      intro h
      have h1 : p.getVert j = p.getVert 0 := Subtype.ext (by simpa using h)
      rw [Walk.getVert_eq_support_getElem p hjle,
          Walk.getVert_eq_support_getElem p (Nat.zero_le _)] at h1
      have := (List.Nodup.getElem_inj_iff hp.support_nodup).mp h1
      omega
    by_cases hq2 : (p.getVert j).val ∈ KempeSet k v c (c x) (c z)
    · have hnr : ¬ (G.induce (KempeSet k v c (c x) (c z))).Reachable ⟨x, hx2⟩ ⟨(p.getVert j).val, hq2⟩ := by
        intro hrq2
        have hrq1 : (G.induce (KempeSet k v c (c x) (c y))).Reachable ⟨x, hx1⟩ (p.getVert j) :=
          ⟨p.takeUntil (p.getVert j) (Walk.getVert_mem_support p j)⟩
        exact hqx (kempe_inter_singleton hbij hc hvx hvy hvz hxy hxz hyz
          (p.getVert j).property hq2 hrq1 hrq2)
      exact kempeSwap_of_not_reachable hq2 hnr
    · exact kempeSwap_of_notMem hq2
  have hu_in_y_z : u.val ∈ KempeSet k v c' (c' y) (c' z) := ⟨u.property.1, Or.inl (hc'u.trans hc'y.symm)⟩
  have hu_in_y_x : u.val ∈ KempeSet k v c' (c' y) (c' x) := ⟨u.property.1, Or.inl (hc'u.trans hc'y.symm)⟩
  have hr_u_y : (G.induce (KempeSet k v c' (c' y) (c' z))).Reachable
      ⟨y, ⟨hy1.1, Or.inl rfl⟩⟩ ⟨u.val, hu_in_y_z⟩ := by
    suffices ∀ m : ℕ, m ≤ p.length - 1 →
        ∃ hmem : (p.getVert (p.length - m)).val ∈ KempeSet k v c' (c' y) (c' z),
          (G.induce (KempeSet k v c' (c' y) (c' z))).Reachable
            ⟨y, ⟨hy1.1, Or.inl rfl⟩⟩ ⟨(p.getVert (p.length - m)).val, hmem⟩ by
      obtain ⟨hmem, hr⟩ := this (p.length - 1) le_rfl
      have hidx : p.length - (p.length - 1) = 1 := by omega
      have hveq : (p.getVert (p.length - (p.length - 1))).val = u.val := by rw [hidx]
      convert hr using 1
      exact Subtype.ext hveq.symm
    intro m hm
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp only [Nat.sub_zero, Walk.getVert_length]
        exact ⟨hy1.1, Or.inl rfl⟩
      · have h0 : (⟨(p.getVert (p.length - 0)).val, by
            simp only [Nat.sub_zero, Walk.getVert_length]; exact ⟨hy1.1, Or.inl rfl⟩⟩ :
            KempeSet k v c' (c' y) (c' z)) = ⟨y, ⟨hy1.1, Or.inl rfl⟩⟩ :=
          Subtype.ext (by simp)
        rw [h0]
    | succ m ih =>
      obtain ⟨hprev, hrprev⟩ := ih (by omega)
      have hj1 : 1 ≤ p.length - (m + 1) := by omega
      have hjle : p.length - (m + 1) ≤ p.length := by omega
      have hcur_mem : (p.getVert (p.length - (m + 1))).val ∈ KempeSet k v c' (c' y) (c' z) := by
        refine ⟨(p.getVert (p.length - (m + 1))).property.1, ?_⟩
        rw [htail_same (p.length - (m + 1)) hj1 hjle, hc'y, hc'z]
        rcases (p.getVert (p.length - (m + 1))).property.2 with h1 | h2
        · exact Or.inr h1
        · exact Or.inl h2
      have hadj : (G.induce (KempeSet k v c' (c' y) (c' z))).Adj
          ⟨(p.getVert (p.length - m)).val, hprev⟩
          ⟨(p.getVert (p.length - (m + 1))).val, hcur_mem⟩ := by
        have h1 := p.adj_getVert_succ (i := p.length - (m + 1)) (by omega)
        rw [show p.length - (m + 1) + 1 = p.length - m by omega] at h1
        exact h1.symm
      exact ⟨hcur_mem, hrprev.trans hadj.reachable⟩
  have hr_y_u_x : (G.induce (KempeSet k v c' (c' y) (c' x))).Reachable
      ⟨y, ⟨hy1.1, Or.inl rfl⟩⟩ ⟨u.val, hu_in_y_x⟩ := by
    obtain ⟨hy', hx', hryx⟩ := kempe_reachable hbij hc' hvy hvx
    have hxu' : (G.induce (KempeSet k v c' (c' y) (c' x))).Adj ⟨x, hx'⟩ ⟨u.val, hu_in_y_x⟩ := hxu
    exact hryx.trans hxu'.reachable
  exact huy (kempe_inter_singleton hbij hc' hvy hvz hvx hyz hxy.symm hxz.symm
    hu_in_y_z hu_in_y_x hr_u_y hr_y_u_x)
