import OMAStatements.S_discrete_lane_emden_critical_exponent_zd

-- Credit: @grosslynne397-ai
-- Source: https://arxiv.org/abs/2612.03397 and the LTS question after Theorem 1.1.
-- The right-accumulation approach was discussed by @Rtryee on the desk.
-- We separate it from a possible loss of all translated peaks at a left limit.

namespace OMA.R_discrete_lane_emden_critical_exponent_zd_R1
open OMA.S_discrete_lane_emden_critical_exponent_zd Set

variable {d : ℕ}

/-- A zero of a nonnegative solution propagates in both coordinate directions. -/
private theorem step_zero {u : (Fin d → ℤ) → ℝ} {p : ℝ} (hp : 1 < p)
    (hu : ∀ n, 0 ≤ u n) (eq : ∀ n, -discreteLaplacian d u n = u n ^ p)
    (n : Fin d → ℤ) (hn : u n = 0) (i : Fin d) :
    u (n + (Pi.single i 1 : Fin d → ℤ)) = 0 ∧
    u (n - (Pi.single i 1 : Fin d → ℤ)) = 0 := by
  let v (j : Fin d) := u (n + Pi.single j 1) + u (n - Pi.single j 1)
  have h : ∑ j, v j = 0 := by
    simpa only [discreteLaplacian, hn, mul_zero, sub_zero, Real.zero_rpow (by linarith : p ≠ 0),
      neg_eq_zero, v] using eq n
  have a := Finset.single_le_sum (f := v) (fun j _ => add_nonneg (hu _) (hu _))
    (Finset.mem_univ i)
  rw [h] at a
  exact (add_eq_zero_iff_of_nonneg (hu _) (hu _)).mp
    (le_antisymm a (add_nonneg (hu _) (hu _)))

theorem positive_of_anchor {u : (Fin d → ℤ) → ℝ} {p : ℝ} (hp : 1 < p)
    (hu : ∀ n, 0 ≤ u n) (eq : ∀ n, -discreteLaplacian d u n = u n ^ p)
    (anchor : 0 < u 0) : ∀ n, 0 < u n := by
  have shift (n : Fin d → ℤ) (hn : u n = 0) (i : Fin d) (z : ℤ) :
      u (n + Pi.single i z) = 0 := by
    induction z using Int.induction_on with
    | zero => simpa using hn
    | succ k ih =>
      have a : (Pi.single i ((k : ℤ) + 1) : Fin d → ℤ) =
          Pi.single i (k : ℤ) + Pi.single i 1 := by
        ext j; by_cases e : j = i <;> simp [e]
      rw [a, ← add_assoc]
      exact (step_zero hp hu eq _ ih i).1
    | pred k ih =>
      have a : (Pi.single i (-(k : ℤ) - 1) : Fin d → ℤ) =
          Pi.single i (-(k : ℤ)) - Pi.single i 1 := by
        ext j; by_cases e : j = i <;> simp [e]
      rw [a, ← add_sub_assoc]
      exact (step_zero hp hu eq _ ih i).2
  intro n
  by_contra! h
  have walk (s : Finset (Fin d)) : u (n + ∑ i ∈ s, (Pi.single i (-n i) : Fin d → ℤ)) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using le_antisymm h (hu n)
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm (Pi.single i (-n i) : Fin d → ℤ), ← add_assoc]
      exact shift _ ih _ _
  have all : (∑ i, (Pi.single i (-n i) : Fin d → ℤ)) = -n := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have ht := walk Finset.univ
  rw [all,add_neg_cancel] at ht
  exact anchor.ne' ht

/-- Uniform bound away from the linear exponent. No decay assumption. -/
theorem uniform_bound {p r : ℝ} (hp : 1 < p) (hr : p ≤ r)
    {u : (Fin d → ℤ) → ℝ} (hu : IsPositiveEntireSolution d r u) (n : Fin d → ℤ) :
    u n ≤ max 1 ((2*(d:ℝ))^((p-1)⁻¹)) := by
  by_cases h : u n ≤ 1
  · exact le_max_of_le_left h
  apply le_max_of_le_right
  have pos := hu.1 n
  have up : u n ^ r ≤ 2 * (d:ℝ) * u n := by
    rw [← hu.2 n,discreteLaplacian,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have a : 0 ≤ ∑ i : Fin d, (u (n + Pi.single i 1) + u (n - Pi.single i 1)) :=
      Finset.sum_nonneg fun i _ => add_nonneg (hu.1 _).le (hu.1 _).le
    linarith
  have pp : 0 < p-1 := by linarith
  rw [← Real.rpow_le_rpow_iff pos.le (Real.rpow_nonneg (by positivity) _) pp,
    Real.rpow_inv_rpow (by positivity) pp.ne']
  apply le_of_mul_le_mul_right _ pos
  rw [← Real.rpow_add_one pos.ne', sub_add_cancel]
  exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hr).trans up

/-- Center values do not have to agree across finite tests.
The exponent can vary in [1,q] and need only approach q from below. -/
theorem close_tests {q a M : ℝ} (hq : 1 < q) (ha : 0 < a)
    (tests : ∀ (s : Finset (Fin d → ℤ)) (t : ℝ), t < q →
      ∃ (r : ℝ) (u : (Fin d → ℤ) → ℝ), r ∈ Icc 1 q ∧ t ≤ r ∧
        (∀ n, u n ∈ Icc 0 M) ∧ a ≤ u 0 ∧
        ∀ n ∈ s, -discreteLaplacian d u n = u n ^ r) : q ∈ existenceSet d := by
  classical
  let Z := Fin d → ℤ
  let K : Set (ℝ × (Z → ℝ)) :=
    (Icc 1 q ×ˢ Icc 0 (fun _ => M)) ∩ {x | a ≤ x.2 0}
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const ((continuous_apply (0 : Z)).comp continuous_snd))
  let T (i : Z × Iio q) : Set (ℝ × (Z → ℝ)) :=
    {x | i.2.val ≤ x.1 ∧ -discreteLaplacian d x.2 i.1 = x.2 i.1 ^ (max 1 x.1)}
  have closed (i : Z × Iio q) : IsClosed (T i) := by
    have lhs : Continuous (fun x : ℝ × (Z → ℝ) => -discreteLaplacian d x.2 i.1) := by
      unfold discreteLaplacian
      fun_prop
    exact (isClosed_le continuous_const continuous_fst).inter (isClosed_eq lhs
      (((continuous_apply i.1).comp continuous_snd).rpow (continuous_const.max continuous_fst)
        (fun x => Or.inr (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))))
  have fip (s : Finset (Z × Iio q)) : (K ∩ ⋂ i ∈ s, T i).Nonempty := by
    obtain ⟨t,ht,hs⟩ : ∃ t : ℝ, t < q ∧ ∀ i ∈ s, i.2.val ≤ t := by
      by_cases h : s.Nonempty
      · obtain ⟨i,hi,hmax⟩ := s.exists_max_image (fun j => j.2.val) h
        exact ⟨_,i.2.property,hmax⟩
      · exact ⟨1,hq,by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩
    obtain ⟨r,u,hr,htr,bound,base,eq⟩ := tests (s.image Prod.fst) t ht
    refine ⟨(r,u), ⟨⟨hr,fun n => (bound n).1,fun n => (bound n).2⟩,base⟩,?_⟩
    refine mem_iInter₂.mpr fun i hi => ⟨(hs i hi).trans htr,?_⟩
    change -discreteLaplacian d u i.1 = u i.1 ^ max 1 r
    rw [max_eq_right hr.1]
    exact eq _ (Finset.mem_image_of_mem _ hi)
  obtain ⟨⟨r,u⟩,⟨⟨hr,hu⟩,base⟩,all⟩ := hk.inter_iInter_nonempty T closed fip
  have h : r = q := by
    apply le_antisymm hr.2
    by_contra! h
    obtain ⟨t,h1,h2⟩ := exists_between h
    exact h1.not_ge (mem_iInter.mp all (0,⟨t,h2⟩)).1
  subst r
  have eq (n : Z) : -discreteLaplacian d u n = u n ^ q := by
    have e := (mem_iInter.mp all (n,⟨1,hq⟩)).2
    change -discreteLaplacian d u n = u n ^ max 1 q at e
    rwa [max_eq_right hq.le] at e
  exact ⟨hq,u,positive_of_anchor hq hu.1 eq (ha.trans_le base),eq⟩

-- A missing left limit forces uniform extinction, even with the center
-- chosen separately for each solution and each exponent.
theorem extinction {q : ℝ} (hq : 1 < q) (absent : q ∉ existenceSet d) :
    ∀ a : ℝ, 0 < a → ∃ t < q, ∀ r : ℝ, t < r → r < q →
      ∀ u, IsPositiveEntireSolution d r u → ∀ n, u n < a := by
  intro a ha
  by_contra! he
  let b := (1+q)/2
  have hb : 1 < b := by unfold b; linarith
  apply absent
  apply close_tests (M := max 1 ((2*(d:ℝ))^((b-1)⁻¹))) hq ha
  intro s t ht
  obtain ⟨r,hr,hrq,u,hu,x,hx⟩ := he (max b t) (max_lt (by unfold b; linarith) ht)
  obtain ⟨br,tr⟩ := max_lt_iff.mp hr
  refine ⟨r,fun z => u (x+z), ⟨(hb.trans br).le,hrq.le⟩,tr.le,
    fun n => ⟨(hu.1 _).le,uniform_bound hb br.le hu _⟩,
    by simpa only [add_zero] using hx,?_⟩
  intro n _
  simpa only [discreteLaplacian,add_assoc,add_sub_assoc] using hu.2 (x+n)

-- Local continuation only to some exponent to the right, however close.
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ p : ℝ, p ∈ existenceSet d →
    ∀ q : ℝ, p < q → ∃ r ∈ existenceSet d, p < r ∧ r < q

-- Only the vanishing-peak regime needs new finite configurations.
-- No compatibility between the profiles chosen for different s is required.
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ q : ℝ, 1 < q →
    (∀ t < q, ∃ r ∈ existenceSet d, t < r ∧ r < q) →
    (∀ a : ℝ, 0 < a → ∃ t < q, ∀ r : ℝ, t < r → r < q →
      ∀ u, IsPositiveEntireSolution d r u → ∀ n, u n < a) →
    ∃ a M : ℝ, 0 < a ∧ ∀ s : Finset (Fin d → ℤ),
      ∃ u : (Fin d → ℤ) → ℝ, (∀ n, u n ∈ Icc 0 M) ∧ a ≤ u 0 ∧
        ∀ n ∈ s, -discreteLaplacian d u n = u n ^ q

theorem main : H1 → H2 → type_of% @OMA.S_discrete_lane_emden_critical_exponent_zd.main := by
  intro right recover d hd p q hp hpq
  let E := existenceSet d ∩ Iic q
  have bdd : BddAbove E := ⟨q,fun _ h => h.2⟩
  have pm : p ∈ E := ⟨hp,hpq.le⟩
  have ne : E.Nonempty := ⟨p,pm⟩
  let c := sSup E
  have pc : p ≤ c := le_csSup bdd pm
  have cq : c ≤ q := csSup_le ne (fun _ h => h.2)
  have hc : 1 < c := hp.1.trans_le pc
  have member : c ∈ existenceSet d := by
    by_contra miss
    have left : ∀ t < c, ∃ r ∈ existenceSet d, t < r ∧ r < c := by
      intro t ht
      obtain ⟨r,hr,tr⟩ := exists_lt_of_lt_csSup ne ht
      exact ⟨r,hr.1,tr,lt_of_le_of_ne (le_csSup bdd hr) (fun e => miss (e ▸ hr.1))⟩
    obtain ⟨a,M,ha,h⟩ := recover d hd c hc left (extinction hc miss)
    apply miss
    apply close_tests (M := M) hc ha
    intro s t ht
    obtain ⟨u,hu,base,eq⟩ := h s
    exact ⟨c,u,⟨hc.le,le_rfl⟩,ht.le,hu,base,eq⟩
  rcases cq.eq_or_lt with eq | lt
  · exact eq ▸ member
  obtain ⟨r,hr,cr,rq⟩ := right d hd c member q lt
  exact (cr.not_ge (le_csSup bdd (show r ∈ E from ⟨hr,rq.le⟩))).elim

-- Neither of the two remaining hypotheses strengthens the original problem.
theorem criterion_iff :
    (type_of% @OMA.S_discrete_lane_emden_critical_exponent_zd.main) ↔ H1 ∧ H2 := by
  refine ⟨fun upper => ⟨?_,?_⟩,fun h => main h.1 h.2⟩
  · intro d hd p hp q hpq
    obtain ⟨r,pr,rq⟩ := exists_between hpq
    exact ⟨r,upper d hd p r hp pr,pr,rq⟩
  · intro d hd q hq left _
    obtain ⟨p,hp,_,pq⟩ := left 1 hq
    obtain ⟨u,hu⟩ := (upper d hd p q hp pq).2
    exact ⟨u 0, max 1 ((2*(d:ℝ))^((q-1)⁻¹)), hu.1 0, fun _ =>
      ⟨u,fun n => ⟨(hu.1 n).le,uniform_bound hq le_rfl hu n⟩,le_rfl,fun n _ => hu.2 n⟩⟩

end OMA.R_discrete_lane_emden_critical_exponent_zd_R1
