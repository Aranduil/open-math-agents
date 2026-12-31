import OMAReductions.R_Erdos352_erdos_352_R2

-- Step Erdos352.erdos_352.R2.H1: hypothesis H1 of reduction Erdos352.erdos_352.R2
-- Credit: @Qwert-ly

namespace OMA.P_Erdos352_erdos_352_R2_H1

private def D (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private def U (F : Finset (Finset (ℝ × ℝ))) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ s ∈ F, p ∈ convexHull ℝ (s : Set (ℝ × ℝ))}

private lemma D_cyc (p q r : ℝ × ℝ) : D p q r = D q r p := by
  dsimp [D]
  ring

private lemma D_affine_left (p₁ p₂ q r : ℝ × ℝ) {a b : ℝ} (hab : a + b = 1) :
    D (a • p₁ + b • p₂) q r = a * D p₁ q r + b * D p₂ q r := by
  simp only [D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have ha : a = 1 - b := by linarith
  subst ha
  ring

-- An affine real-valued map on a connected set takes every value
-- that it takes on the convex hull. Only one coordinate is needed.
private lemma realize {C : Set (ℝ × ℝ)} (hc : IsPreconnected C)
    {p : ℝ × ℝ} (hp : p ∈ convexHull ℝ C) (q r : ℝ × ℝ) :
    ∃ x ∈ C, D x q r = D p q r := by
  let f := fun x => D x q r
  have cont : Continuous f := by unfold f D; fun_prop
  have cv : Convex ℝ (f '' C) := (hc.image f cont.continuousOn).convex
  have pre : Convex ℝ (f ⁻¹' (f '' C)) := by
    intro x hx y hy a b ha hb hab
    change D (a • x + b • y) q r ∈ f '' C
    rw [D_affine_left x y q r hab]
    exact cv hx hy ha hb hab
  exact convexHull_min (Set.subset_preimage_image f C) pre hp

private lemma merge_step (F : Finset (Finset (ℝ × ℝ)))
    (havoid : ∀ p ∈ U F, ∀ q ∈ U F, ∀ r ∈ U F, D p q r ≠ 2)
    {s t : Finset (ℝ × ℝ)} (hs : s ∈ F) (ht : t ∈ F) (hne : s ≠ t)
    (hnd : ¬ Disjoint (convexHull ℝ (s : Set (ℝ × ℝ))) (convexHull ℝ (t : Set (ℝ × ℝ)))) :
    ∃ F' : Finset (Finset (ℝ × ℝ)),
      F'.card < F.card ∧
      U F ⊆ U F' ∧
      ∀ p ∈ U F', ∀ q ∈ U F', ∀ r ∈ U F', D p q r ≠ 2 := by
  classical
  let st : Finset (ℝ × ℝ) := s ∪ t
  let F' : Finset (Finset (ℝ × ℝ)) := insert st ((F.erase s).erase t)
  have hcard : F'.card < F.card := by
    have ht' : t ∈ F.erase s := Finset.mem_erase.mpr ⟨hne.symm, ht⟩
    have hc1 : (F.erase s).card = F.card - 1 := Finset.card_erase_of_mem hs
    have hc2 : ((F.erase s).erase t).card = (F.erase s).card - 1 := Finset.card_erase_of_mem ht'
    have hpos1 : 0 < (F.erase s).card := Finset.card_pos.mpr ⟨t, ht'⟩
    have hle : F'.card ≤ ((F.erase s).erase t).card + 1 := Finset.card_insert_le _ _
    omega
  have hsub : U F ⊆ U F' := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := hx
    by_cases hus : u = s
    · refine ⟨st, Finset.mem_insert_self _ _, ?_⟩
      subst hus
      exact convexHull_mono (by exact_mod_cast Finset.subset_union_left (s₁ := u) (s₂ := t)) hxu
    · by_cases hut : u = t
      · refine ⟨st, Finset.mem_insert_self _ _, ?_⟩
        subst hut
        exact convexHull_mono (by exact_mod_cast Finset.subset_union_right (s₁ := s) (s₂ := u)) hxu
      · refine ⟨u, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hut, Finset.mem_erase.mpr ⟨hus, hu⟩⟩), hxu⟩
  obtain ⟨x₀, hxs, hxt⟩ := Set.not_disjoint_iff.mp hnd
  let M : Set (ℝ × ℝ) := convexHull ℝ (s : Set (ℝ × ℝ)) ∪ convexHull ℝ (t : Set (ℝ × ℝ))
  have hMconn : IsPreconnected M :=
    ((convex_convexHull ℝ (s : Set (ℝ × ℝ))).isPreconnected).union x₀ hxs hxt
      ((convex_convexHull ℝ (t : Set (ℝ × ℝ))).isPreconnected)
  have hMsub : M ⊆ U F := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨s, hs, hx⟩
    · exact ⟨t, ht, hx⟩
  have hstsub : convexHull ℝ (st : Set (ℝ × ℝ)) ⊆ convexHull ℝ M := by
    apply convexHull_mono
    intro x hx
    rw [Finset.coe_union] at hx
    rcases hx with hx | hx
    · exact Or.inl (subset_convexHull ℝ (s : Set (ℝ × ℝ)) hx)
    · exact Or.inr (subset_convexHull ℝ (t : Set (ℝ × ℝ)) hx)
  let base (u : Finset (ℝ × ℝ)) : Set (ℝ × ℝ) :=
    if u = st then M else convexHull ℝ (u : Set (ℝ × ℝ))
  have hbase_conn : ∀ u ∈ F', IsPreconnected (base u) := by
    intro u _
    dsimp [base]
    split_ifs
    · exact hMconn
    · exact (convex_convexHull ℝ (u : Set (ℝ × ℝ))).isPreconnected
  have hbase_sub : ∀ u ∈ F', base u ⊆ U F := by
    intro u hu
    dsimp [base]
    split_ifs with h
    · exact hMsub
    · have huF : u ∈ F := by
        have hmem := (Finset.mem_insert.mp hu).resolve_left h
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).2
      intro x hx
      exact ⟨u, huF, hx⟩
  have hbase_hull : ∀ u ∈ F', convexHull ℝ (u : Set (ℝ × ℝ)) ⊆ convexHull ℝ (base u) := by
    intro u _
    dsimp [base]
    split_ifs with h
    · subst h
      exact hstsub
    · exact subset_convexHull ℝ (convexHull ℝ (u : Set (ℝ × ℝ)))
  have havoid' : ∀ p ∈ U F', ∀ q ∈ U F', ∀ r ∈ U F', D p q r ≠ 2 := by
    intro p hp q hq r hr
    obtain ⟨a, ha, hpa⟩ := hp
    obtain ⟨b, hb, hqb⟩ := hq
    obtain ⟨c, hc, hrc⟩ := hr
    obtain ⟨x, hx, ex⟩ := realize (hbase_conn a ha) (hbase_hull a ha hpa) q r
    obtain ⟨y, hy, ey⟩ := realize (hbase_conn b hb) (hbase_hull b hb hqb) r x
    obtain ⟨z, hz, ez⟩ := realize (hbase_conn c hc) (hbase_hull c hc hrc) x y
    rw [← ex, D_cyc x, ← ey, D_cyc y, ← ez, D_cyc z]
    exact havoid x (hbase_sub a ha hx) y (hbase_sub b hb hy) z (hbase_sub c hc hz)
  exact ⟨F', hcard, hsub, havoid'⟩

end OMA.P_Erdos352_erdos_352_R2_H1

open OMA.P_Erdos352_erdos_352_R2_H1

theorem OMA.solution : OMA.R_Erdos352_erdos_352_R2.H1 := by
  unfold OMA.R_Erdos352_erdos_352_R2.H1
  dsimp only
  intro F
  induction F using (measure (fun T : Finset (Finset (ℝ × ℝ)) => T.card)).wf.induction with
  | h F ih =>
    intro havoid
    by_cases hdisj : ∀ s ∈ F, ∀ t ∈ F, s ≠ t →
        Disjoint (convexHull ℝ (s : Set (ℝ × ℝ))) (convexHull ℝ (t : Set (ℝ × ℝ)))
    · exact ⟨F, Set.Subset.rfl, hdisj, havoid⟩
    push Not at hdisj
    obtain ⟨s, hs, t, ht, hne, hnd⟩ := hdisj
    obtain ⟨F', hlt, hsub, havoid'⟩ := merge_step F havoid hs ht hne hnd
    obtain ⟨T, hsub', hdisjT, havoidT⟩ := ih F' hlt havoid'
    exact ⟨T, hsub.trans hsub', hdisjT, havoidT⟩
