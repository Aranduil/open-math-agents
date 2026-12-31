import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1

-- Step ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H2.R1.H2: hypothesis H2 of reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H2.R1
-- Credit: @ordinarybob
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/05c1a73a44473f86dde2168f192b6fb8f2ab4079/proofs/ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H2.R1.H2.lean

/-!
# Proof of `ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H2.R1.H2`

Given a proper `k`-coloring `c` of `G - v` where `G` is not `k`-colorable:
1. Every color `i : Fin k` must appear on `N(v)` (else `v` takes `i`), giving `k ≤ |N(v)|`.
2. Letting `U` be the neighbors of `v` whose colors appear uniquely in `N(v)`, the remaining
   `k - |U|` colors appear at least twice, so `|N(v)| ≥ |U| + 2(k - |U|)`, i.e. `2k - |N(v)| ≤ |U|`.
3. For any `x, y ∈ U`, if `x` and `y` lay in different components of the `{c x, c y}`-colored
   subgraph of `G - v`, swapping `c x` and `c y` on `x`'s component would free color `c x`
   for `v`, contradicting `¬ G.Colorable k`.
-/

namespace OMA.P_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H2

open SimpleGraph Finset

private theorem main_proof : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1.H2 := by
  classical
  intro V hfin G v k c hnotcol hprop
  have : Fintype V := Fintype.ofFinite V
  let N : Finset V := univ.filter fun x => G.Adj v x
  have hN_set : (N : Set V) = G.neighborSet v := by
    ext x
    simp [N, SimpleGraph.mem_neighborSet]
  have hN_card : (G.neighborSet v).ncard = N.card := by
    rw [← hN_set, Set.ncard_coe_finset]
  let fib : Fin k → Finset V := fun i => N.filter fun x => c x = i
  have hsurj : ∀ i : Fin k, ∃ x ∈ N, c x = i := by
    intro i
    by_contra hnone
    push Not at hnone
    let c' : V → Fin k := fun z => if z = v then i else c z
    have hvalid : ∀ {a b : V}, G.Adj a b → c' a ≠ c' b := by
      intro a b hab
      have hne : a ≠ b := G.ne_of_adj hab
      by_cases hav : a = v
      · subst hav
        have hbv : b ≠ a := hne.symm
        have hbN : b ∈ N := mem_filter.mpr ⟨mem_univ _, hab⟩
        simp only [c', if_pos rfl, if_neg hbv]
        exact (hnone b hbN).symm
      · by_cases hbv : b = v
        · subst hbv
          have haN : a ∈ N := mem_filter.mpr ⟨mem_univ _, hab.symm⟩
          simp only [c', if_neg hav, if_pos rfl]
          exact hnone a haN
        · simp only [c', if_neg hav, if_neg hbv]
          exact hprop a b hav hbv hab
    exact hnotcol ⟨SimpleGraph.Coloring.mk c' fun hab => hvalid hab⟩
  have hfib_pos : ∀ i : Fin k, 1 ≤ (fib i).card := by
    intro i
    obtain ⟨x, hxN, hcx⟩ := hsurj i
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hxN, hcx⟩⟩
  have hsum_fib : ∑ i : Fin k, (fib i).card = N.card := by
    simpa [fib] using (card_eq_sum_card_fiberwise (s := N) (t := (univ : Finset (Fin k)))
      (f := c) (fun _ _ => mem_univ _)).symm
  have hk_le : k ≤ (G.neighborSet v).ncard := by
    rw [hN_card, ← hsum_fib]
    calc
      k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, (fib i).card := sum_le_sum fun i _ => hfib_pos i
  let U : Finset V := N.filter fun x => ∀ y ∈ N, c y = c x → y = x
  let S₁ : Finset (Fin k) := univ.filter fun i => (fib i).card = 1
  have hU_eq_S₁ : U.card = S₁.card := by
    refine card_bij (fun x _ => c x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxN, huniq⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hfib_eq : fib (c x) = {x} := by
        ext y
        simp only [fib, mem_filter, mem_singleton]
        exact ⟨fun ⟨hyN, hcy⟩ => huniq y hyN hcy, fun h => by rw [h]; exact ⟨hxN, rfl⟩⟩
      simp [hfib_eq]
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁U := (mem_filter.mp hx₁).2
      have hx₂N := (mem_filter.mp hx₂).1
      exact (hx₁U x₂ hx₂N heq.symm).symm
    · intro i hi
      have hcard1 : (fib i).card = 1 := (mem_filter.mp hi).2
      obtain ⟨x, hfx⟩ := card_eq_one.mp hcard1
      have hx_mem : x ∈ fib i := by rw [hfx]; exact mem_singleton_self x
      obtain ⟨hxN, hcx⟩ := mem_filter.mp hx_mem
      refine ⟨x, mem_filter.mpr ⟨hxN, fun y hyN hcy => ?_⟩, hcx⟩
      have hy_mem : y ∈ fib i := mem_filter.mpr ⟨hyN, hcy.trans hcx⟩
      rw [hfx] at hy_mem
      exact mem_singleton.mp hy_mem
  have hU_bound : 2 * k - (G.neighborSet v).ncard ≤ U.card := by
    rw [hN_card]
    have hcount : 2 * k ≤ N.card + S₁.card := by
      calc
        2 * k = ∑ _i : Fin k, 2 := by simp [mul_comm]
        _ ≤ ∑ i : Fin k, ((fib i).card + if (fib i).card = 1 then 1 else 0) := by
          refine sum_le_sum fun i _ => ?_
          have hpos := hfib_pos i
          split <;> omega
        _ = N.card + S₁.card := by simp [sum_add_distrib, hsum_fib, S₁]
    omega
  refine ⟨hk_le, U, hU_bound, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxN, huniq⟩ := mem_filter.mp hx
    exact ⟨(mem_filter.mp hxN).2, fun y hy hcy =>
      huniq y (mem_filter.mpr ⟨mem_univ _, hy⟩) hcy⟩
  · intro x hxU y hyU
    let T : Set V := {z | z ≠ v ∧ (c z = c x ∨ c z = c y)}
    have hxN : x ∈ N := (mem_filter.mp hxU).1
    have hyN : y ∈ N := (mem_filter.mp hyU).1
    have hx_adj : G.Adj v x := (mem_filter.mp hxN).2
    have hy_adj : G.Adj v y := (mem_filter.mp hyN).2
    have hx_uniq : ∀ z, G.Adj v z → c z = c x → z = x := fun z hz hcz =>
      (mem_filter.mp hxU).2 z (mem_filter.mpr ⟨mem_univ _, hz⟩) hcz
    have hy_uniq : ∀ z, G.Adj v z → c z = c y → z = y := fun z hz hcz =>
      (mem_filter.mp hyU).2 z (mem_filter.mpr ⟨mem_univ _, hz⟩) hcz
    have hxT : x ∈ T := ⟨(G.ne_of_adj hx_adj).symm, Or.inl rfl⟩
    have hyT : y ∈ T := ⟨(G.ne_of_adj hy_adj).symm, Or.inr rfl⟩
    refine ⟨hxT, hyT, ?_⟩
    by_contra hnotreach
    have hxy : x ≠ y := fun h => by
      subst h
      exact hnotreach (SimpleGraph.Reachable.refl _)
    have hcxcy : c x ≠ c y := fun h => hxy (hx_uniq y hy_adj h.symm).symm
    let C : Set V := {z | ∃ hz : z ∈ T, (G.induce T).Reachable ⟨x, hxT⟩ ⟨z, hz⟩}
    have hxC : x ∈ C := ⟨hxT, SimpleGraph.Reachable.refl _⟩
    have hyC : y ∉ C := fun ⟨_, hr⟩ => hnotreach hr
    let swap : Fin k → Fin k := fun i =>
      if i = c x then c y else if i = c y then c x else i
    have hswap_inj : Function.Injective swap :=
      Function.Involutive.injective fun i => by
        dsimp only [swap]
        by_cases h1 : i = c x
        · simp [h1, hcxcy.symm]
        · by_cases h2 : i = c y
          · simp [h2]
          · simp [h1, h2]
    let c' : V → Fin k := fun z =>
      if z = v then c x else if z ∈ C then swap (c z) else c z
    have hvalid_v : ∀ z : V, G.Adj v z → c' z ≠ c x := by
      intro z hzv
      have hznev : z ≠ v := (G.ne_of_adj hzv).symm
      simp only [c', if_neg hznev]
      by_cases hzC : z ∈ C
      · rw [if_pos hzC]
        obtain ⟨hzT, hzR⟩ := hzC
        rcases hzT.2 with hczx | hczy
        · simp only [swap, hczx, if_pos rfl]
          exact hcxcy.symm
        · exfalso
          exact hyC ((hy_uniq z hzv hczy) ▸ ⟨hzT, hzR⟩)
      · rw [if_neg hzC]
        intro hczx
        exact hzC ((hx_uniq z hzv hczx) ▸ hxC)
    have hvalid_edge : ∀ a b : V, a ≠ v → b ≠ v → G.Adj a b → c' a ≠ c' b := by
      intro a b hav hbv hab
      simp only [c', if_neg hav, if_neg hbv]
      have hcab : c a ≠ c b := hprop a b hav hbv hab
      by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C
      · rw [if_pos haC, if_pos hbC]
        exact fun h => hcab (hswap_inj h)
      · rw [if_pos haC, if_neg hbC]
        intro heq
        obtain ⟨haT, hra⟩ := haC
        have hcb_in : c b = c x ∨ c b = c y := by
          rw [← heq]
          rcases haT.2 with hax | hay
          · simp [swap, hax]
          · simp [swap, hay, hcxcy.symm]
        have hbT : b ∈ T := ⟨hbv, hcb_in⟩
        exact hbC ⟨hbT, hra.trans (SimpleGraph.Adj.reachable (show (G.induce T).Adj ⟨a, haT⟩ ⟨b, hbT⟩ from hab))⟩
      · rw [if_neg haC, if_pos hbC]
        intro heq
        obtain ⟨hbT, hrb⟩ := hbC
        have hca_in : c a = c x ∨ c a = c y := by
          rw [heq]
          rcases hbT.2 with hbx | hby
          · simp [swap, hbx]
          · simp [swap, hby, hcxcy.symm]
        have haT : a ∈ T := ⟨hav, hca_in⟩
        exact haC ⟨haT, hrb.trans (SimpleGraph.Adj.reachable (show (G.induce T).Adj ⟨b, hbT⟩ ⟨a, haT⟩ from hab.symm))⟩
      · rw [if_neg haC, if_neg hbC]
        exact hcab
    have hcol : G.Colorable k := by
      refine ⟨SimpleGraph.Coloring.mk c' fun {a b} hab => ?_⟩
      by_cases hav : a = v
      · subst hav
        simpa [c'] using (hvalid_v b hab).symm
      · by_cases hbv : b = v
        · subst hbv
          simpa [c'] using hvalid_v a hab.symm
        · exact hvalid_edge a b hav hbv hab
    exact hnotcol hcol

end OMA.P_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H2

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1.H2 :=
  OMA.P_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H2.main_proof
