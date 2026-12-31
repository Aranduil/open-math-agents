import OMAStatements.S_mo_165127

noncomputable section
namespace OMA.S_mo_165127
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem count_eq (h : ringChar F ≠ 2) (v : Option F → F) :
    points v = Fintype.card F + 1 + ∑ x, quadraticChar F (v x) := by
  have := fun x => quadraticChar_card_sqrts h (v x)
  simp at this
  simp [points, this, sum_add_distrib]
  ring

def deviation (a b : F) : ℤ :=
  ∑ x : F, quadraticChar F (x^3+a*x+b)

theorem translated (h : ringChar F ≠ 2) (c : F) : ∑ b : F, quadraticChar F (c+b) = 0 :=
  (Equiv.sum_comp (Equiv.addLeft c) (quadraticChar F)).trans (quadraticChar_sum_zero h)

theorem total_first (h : ringChar F ≠ 2) : ∑ v : F × F, deviation v.1 v.2 = 0 := by
  simp only [deviation, Fintype.sum_prod_type]
  exact sum_eq_zero fun a _ => sum_comm.trans (sum_eq_zero fun x _ => translated h _)

theorem square_sum : ∑ u : F, quadraticChar F u ^ 2 = (Fintype.card F : ℤ) - 1 := by
  have he (u : F) : quadraticChar F u ^ 2 = 1 - if u = 0 then 1 else 0 := by
    split_ifs with h <;> simp [h, quadraticChar_sq_one, quadraticChar_zero, -quadraticChar_apply]
  simp [he, sum_sub_distrib, -quadraticChar_apply]

theorem kernel_total (h : ringChar F ≠ 2) (x y : F) :
    ∑ v : F × F, quadraticChar F (x^3+v.1*x+v.2) * quadraticChar F (y^3+v.1*y+v.2) =
      if x=y then (Fintype.card F : ℤ) * (Fintype.card F-1 : ℤ) else 0 := by
  split_ifs with e
  · subst y
    simp_rw [Fintype.sum_prod_type, ← pow_two]
    exact (sum_congr rfl fun a _ => (Equiv.sum_comp (Equiv.addLeft (x^3+a*x)) fun b => quadraticChar F b ^ 2).trans
      square_sum).trans (by simp [mul_sub])
  · have hr := (Equiv.ofBijective (fun v : F × F => (x^3+v.1*x+v.2, y^3+v.1*y+v.2))
      (Finite.injective_iff_bijective.1 fun u v huv => ?_)).sum_comp fun z => quadraticChar F z.1 * quadraticChar F z.2
    · simpa [Fintype.sum_prod_type, ← mul_sum, quadraticChar_sum_zero h, -quadraticChar_apply] using hr
    · obtain ⟨h1, h2⟩ := Prod.mk.inj huv
      have ha : u.1 = v.1 := mul_right_cancel₀ (sub_ne_zero.2 e) (by linear_combination h1 - h2)
      rw [ha] at h1
      exact Prod.ext ha (add_left_cancel h1)

theorem total_second (h : ringChar F ≠ 2) :
    ∑ v : F × F, deviation v.1 v.2 ^ 2 = (Fintype.card F : ℤ)^2 * (Fintype.card F-1 : ℤ) := by
  simp_rw [deviation, sq, sum_mul_sum]
  rw [sum_comm]
  refine (sum_congr rfl fun x _ => sum_comm).trans ?_
  simp [kernel_total h, -quadraticChar_apply]
  ring

theorem remove_bad (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0) (v : F × F → ℤ) :
    (∑ p ∈ smooth F, v p) + ∑ r : F, v (singularPair r) = ∑ p, v p := by
  rw [← sum_image (f := v) (g := singularPair) fun r _ s _ e => ?_]
  · exact sum_compl_add_sum _ _
  have h := Prod.mk.inj e
  have hs : r^2=s^2 := mul_left_cancel₀ h3 (neg_inj.1 h.1)
  by_cases hz : s=0
  · simpa [hz] using hs
  refine mul_right_cancel₀ (pow_ne_zero 2 hz) ?_
  linear_combination mul_left_cancel₀ h2 h.2 - r*hs

theorem singular_sums (h : ringChar F ≠ 2) (h3 : (3:F) ≠ 0) :
    (∑ r : F, deviation (singularPair r).1 (singularPair r).2) = 0 ∧
    (∑ r : F, deviation (singularPair r).1 (singularPair r).2 ^ 2) = (Fintype.card F : ℤ)-1 := by
  have hd (r : F) : deviation (singularPair r).1 (singularPair r).2 = -quadraticChar F (3*r) := by
    have he (x : F) : quadraticChar F (x^3+(singularPair r).1*x+(singularPair r).2) =
        quadraticChar F (2*r+x) - if x=r then quadraticChar F (3*r) else 0 := by
      rw [show x^3+(singularPair r).1*x+(singularPair r).2 = (x-r)^2*(2*r+x) by dsimp [singularPair]; ring,
        map_mul]
      split_ifs with hx
      · subst x
        simp [show 2*r+r=3*r by ring]
      · simp [quadraticChar_sq_one' (sub_ne_zero.2 hx)]
    simp [deviation, he, translated h, -quadraticChar_apply]
  simp_rw [hd, neg_sq, sum_neg_distrib, neg_eq_zero]
  exact ⟨(Equiv.sum_comp (Equiv.mulLeft₀ _ h3) _).trans (quadraticChar_sum_zero h),
    (Equiv.sum_comp (Equiv.mulLeft₀ _ h3) fun x => quadraticChar F x ^ 2).trans square_sum⟩

theorem model_stats (h : ringChar F ≠ 2) (h3 : (3:F) ≠ 0) :
    avg (smooth F) (fun p => (cubicPoints p.1 p.2 : ℝ)) = (Fintype.card F : ℝ)+1 ∧
    var (smooth F) (fun p => (cubicPoints p.1 p.2 : ℝ)) =
      (Fintype.card F : ℝ) - 1/(Fintype.card F : ℝ) := by
  have h2 := Ring.two_ne_zero h
  have hc := remove_bad h2 h3 fun _ => 1
  have hm := remove_bad h2 h3 fun p => deviation p.1 p.2
  have hv := remove_bad h2 h3 fun p => deviation p.1 p.2 ^ 2
  simp [singular_sums h h3, total_first h, total_second h] at hc hm hv
  have he (p : F × F) : (cubicPoints p.1 p.2 : ℝ) = Fintype.card F+1+(deviation p.1 p.2 : ℝ) := by
    simp [cubicPoints, count_eq h, Fintype.sum_option, deviation]
  have hq : (1:ℝ) < Fintype.card F := mod_cast Fintype.one_lt_card
  rify at hc hm hv
  generalize (Fintype.card F : ℝ) = q at hc hv he hq ⊢
  have hp : 0 < q*q-q := by nlinarith
  have hq0 : q ≠ 0 := by positivity
  have hc' : ((smooth F).card : ℝ) = q*q-q := eq_sub_of_add_eq hc
  have hn := hc'.trans_ne hp.ne'
  have hA : avg (smooth F) (fun p => (cubicPoints p.1 p.2 : ℝ)) = q+1 := by
    rw [avg, div_eq_iff hn]
    simp [he, sum_add_distrib, hm]
    ring
  refine ⟨hA, ?_⟩
  rw [var, hA, avg, div_eq_iff hn, hc']
  simp only [he, add_sub_cancel_left, eq_sub_of_add_eq hv]
  field_simp

end OMA.S_mo_165127

open OMA.S_mo_165127 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_165127.main := by
  refine ⟨fun G F _ _ _ _ X _ _ _ _ => ?_, fun {F} _ _ _ h g f => ?_,
    fun {F} _ _ _ h h3 => ⟨fun a b => ?_, model_stats h h3⟩,
    fun ha ht => ?_, fun s f r hr => ?_, fun m => ?_⟩
  · have he (b : Option F) : ∑ g : G, (fixes (X b) g : ℝ) = Fintype.card G := by
      classical
      have : Unique (MulAction.orbitRel.Quotient G (X b)) := Classical.choice
        ((MulAction.pretransitive_iff_unique_quotient_of_nonempty G (X b)).1 inferInstance)
      have : Fintype (Quotient (MulAction.orbitRel G (X b))) := Fintype.ofFinite _
      have := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (X b)
      simp [fixes,Nat.card_eq_fintype_card,Fintype.card_unique] at this ⊢
      exact_mod_cast this
    unfold avg
    rw [sum_comm]
    simp [he,Fintype.card_ne_zero]
  · obtain ⟨c,hc⟩ := quadraticChar_exists_neg_one' h
    refine ⟨c,quadraticChar_neg_one_iff_not_isSquare.1 hc,?_⟩
    intro v N
    have ht : points (fun x => c*v x) = 2*((Fintype.card F:ℤ)+1) - points v := by
      simp [count_eq h,hc,-quadraticChar_apply]; ring
    have hm : avg univ N = Fintype.card F+1 := by simp [avg,N,ht]
    refine ⟨hm,?_,Bool.forall_bool.2 ⟨rfl,?_⟩⟩
    · rw [var,hm]; simp [avg,N,ht]; ring
    · simp [N,ht]; rw [← abs_neg]; ring_nf
  · simp only [smooth,mem_compl,mem_image,mem_univ,true_and]
    refine not_congr ⟨?_,fun ⟨x,y,hy,h0,hx⟩ => ?_⟩
    · rintro ⟨r,⟨⟩⟩
      exact ⟨r,0,by ring,by ring,by ring⟩
    · obtain rfl := (mul_eq_zero.1 h0).resolve_left (Ring.two_ne_zero h)
      refine ⟨x,Prod.ext ?_ ?_⟩ <;> dsimp [singularPair]
      · linear_combination -hx
      · linear_combination hy+x*hx
  · rw [← Real.norm_eq_abs,← Complex.norm_real]
    push_cast
    rw [ht,sub_sub_cancel_left,norm_neg]
    exact (norm_sum_le _ _).trans_eq (by simp [ha])
  · show _ ≤ (∑ x ∈ s, (f x-avg s f)^2)/s.card/r^2
    rw [div_right_comm]
    refine div_le_div_of_nonneg_right ((le_div_iff₀ (pow_pos hr 2)).2 ?_) (Nat.cast_nonneg _)
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun i hi => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => r ≤ |f x-avg s f|) s) fun _ _ _ => sq_nonneg _)
    exact (pow_le_pow_left₀ hr.le (mem_filter.1 hi).2 2).trans_eq (sq_abs _)
  · have hm : avg univ (outlier m) = 0 := by simp [avg,outlier,Fintype.sum_prod_type]
    refine ⟨hm,?_,by simp [outlier]⟩
    rw [var,hm]
    simp [avg,outlier,Fintype.sum_prod_type,ite_pow,sum_ite_irrel]
    field_simp
    ring
