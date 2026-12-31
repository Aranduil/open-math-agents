import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

open OMA.S_gillibert_ggraph_lovasz Gillibert in
theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H3_R1.H1 := by
  intro G _ _ S hc s t all distinct
  let N := Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G)
  have le (x : S) : N ≤ Subgroup.zpowers (x : G) := by
    rcases all x with rfl | rfl
    exacts [inf_le_left, inf_le_right]
  have : N.Normal := ⟨fun n hn g => by
    have central : n ∈ Subgroup.centralizer (Subgroup.closure S : Set G) := by
      rw [Subgroup.centralizer_closure]
      intro x hx
      obtain ⟨i, rfl⟩ := le ⟨x, hx⟩ hn
      exact Commute.self_zpow x i
    rw [Core.generates hc] at central
    rwa [central g trivial, mul_inv_cancel_right]⟩
  let q := QuotientGroup.mk' N
  have surj : Function.Surjective q := QuotientGroup.mk'_surjective N
  have key (x : S) (y : G) : q y ∈ Subgroup.zpowers (q x) ↔ y ∈ Subgroup.zpowers (x : G) := by
    rw [← MonoidHom.map_zpowers, ← Subgroup.mem_comap,
      Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' N).le.trans (le x))]
  have inj (a b : S) (h : q a = q b) : a = b := by
    have e : Subgroup.zpowers (a : G) = Subgroup.zpowers (b : G) := by
      ext z
      rw [← key, ← key, h]
    rcases all a with rfl | rfl <;> rcases all b with rfl | rfl
    exacts [rfl, (distinct e).elim, (distinct e.symm).elim, rfl]
  let f := Equiv.Set.imageOfInjOn q S fun x hx y hy h =>
    congrArg Subtype.val (inj ⟨x, hx⟩ ⟨y, hy⟩ h)
  let e (a : S) : Cycles (a : G) ≃ Cycles (q a) := Equiv.ofBijective
    (Quotient.map' q fun x y h => QuotientGroup.rightRel_apply.mpr <| by
      rw [← map_inv, ← map_mul]
      exact (key a _).mpr (QuotientGroup.rightRel_apply.mp h))
    ⟨fun c d => Quotient.inductionOn₂' c d fun x y h =>
      Quotient.sound' <| QuotientGroup.rightRel_apply.mpr <| (key a _).mp <| by
        rw [map_mul, map_inv]
        exact QuotientGroup.rightRel_apply.mp (Quotient.exact' h),
     fun c => Quotient.inductionOn' c fun y => by
      obtain ⟨x, rfl⟩ := surj y
      exact ⟨Quotient.mk'' x, rfl⟩⟩
  refine ⟨_, inferInstance, inferInstance, q '' S, f s, f t,
    f.injective.ne fun h => distinct (h ▸ rfl),
    f.surjective.forall.mpr fun a => (all a).imp (congrArg f) (congrArg f),
    (Subgroup.eq_bot_iff_forall _).mpr (surj.forall.mpr fun y hy =>
      (QuotientGroup.eq_one_iff y).mpr ⟨(key s y).mp hy.1, (key t y).mp hy.2⟩),
    ⟨⟨Equiv.sigmaCongr f e, and_congr f.injective.ne_iff (surj.exists.trans
      (exists_congr fun g => and_congr ((e _).apply_eq_iff_eq (x := .mk'' g))
        ((e _).apply_eq_iff_eq (x := .mk'' g))))⟩⟩⟩
