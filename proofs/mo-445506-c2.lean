import OMAStatements.S_mo_445506_c2
import Mathlib.Analysis.Real.Cardinality
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four

open OMA.S_mo_445506_c2
open Set

private theorem ratInterval {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t ∈ closure ((Ioo (0 : ℝ) 1) ∩ range ((↑) : ℚ → ℝ)) := by
  apply mem_closure_iff_nhds.2
  intro U hU
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (Filter.inter_mem hU (isOpen_Ioo.mem_nhds ht))
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (hab.1.trans hab.2)
  obtain ⟨hUq, hIq⟩ := hsub ⟨hq, hq'⟩
  exact ⟨q, hUq, hIq, q, rfl⟩

private theorem curve_first {p : ℝ} (hp : 0 < p) :
    Ioo (0 : ℝ) 1 ⊆ Prod.fst '' realCurve p := by
  intro x hx
  let z := 1 - x ^ p
  have hz : 0 < z := sub_pos.mpr (Real.rpow_lt_one hx.1.le hx.2 hp)
  have hz1 : z < 1 := sub_lt_self _ (Real.rpow_pos_of_pos hx.1 _)
  have hi : 0 < 1 / p := by positivity
  refine ⟨(x,z ^ (1/p)), ⟨hx.1, hx.2, Real.rpow_pos_of_pos hz _,
    Real.rpow_lt_one hz.le hz1 hi, ?_⟩, rfl⟩
  change x ^ p + (z ^ (1/p)) ^ p = 1
  rw [← Real.rpow_mul hz.le, div_mul_cancel₀ _ hp.ne', Real.rpow_one]
  dsimp [z]
  ring

private theorem family (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    ((k : ℝ) / m) ∈ setZ := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hk0 : 0 < (k : ℝ) := by rcases hk with rfl | rfl <;> norm_num
  let p := (k : ℝ) / m
  have hp : 0 < p := div_pos hk0 hm0
  let a : ℝ → ℝ := fun t => if k = 1 then t else (2*t)/(1+t^2)
  let b : ℝ → ℝ := fun t => if k = 1 then 1-t else (1-t^2)/(1+t^2)
  let F : ℝ → ℝ × ℝ := fun t => (a t ^ m, b t ^ m)
  have hF : Continuous F := by
    have hd : ∀ t : ℝ, 1 + t^2 ≠ 0 := fun t => by positivity
    have ha : Continuous a := by
      dsimp [a]
      split_ifs <;> fun_prop
    have hb : Continuous b := by
      dsimp [b]
      split_ifs <;> fun_prop
    exact (ha.pow m).prodMk (hb.pow m)
  have hab (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      0 < a t ∧ a t < 1 ∧ 0 < b t ∧ b t < 1 ∧ a t ^ k + b t ^ k = 1 := by
    have ht0 := ht.1
    have ht1 := ht.2
    rcases hk with rfl | rfl
    · simp [a, b, ht0, ht1]
    · have hd : 0 < 1 + t^2 := by positivity
      simp only [a, b, show (2 : ℕ) ≠ 1 by decide, if_false]
      refine ⟨div_pos (by positivity) hd, (div_lt_one hd).2 ?_,
        div_pos (by nlinarith) hd, (div_lt_one hd).2 (by nlinarith [sq_pos_of_pos ht0]), ?_⟩
      · nlinarith [sq_pos_of_neg (show t-1 < 0 by linarith)]
      · field_simp
        <;> ring
  have power (u : ℝ) (hu : 0 ≤ u) :
      (u ^ m) ^ p = u ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    have : (m : ℝ) * p = k := by dsimp [p]; field_simp
    rw [this, Real.rpow_natCast]
  let aq : ℚ → ℚ := fun t => if k = 1 then t else (2*t)/(1+t^2)
  let bq : ℚ → ℚ := fun t => if k = 1 then 1-t else (1-t^2)/(1+t^2)
  let Q : ℚ → ℚ × ℚ := fun t => (aq t ^ m, bq t ^ m)
  have castQ (t : ℚ) : ((Q t).1 : ℝ) = (F t).1 ∧ ((Q t).2 : ℝ) = (F t).2 := by
    by_cases h : k = 1 <;> simp [Q, aq, bq, F, a, b, h]
  have hQ (t : ℚ) (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) : Q t ∈ ratCurve p := by
    obtain ⟨ha, ha1, hb, hb1, he⟩ := hab t ht
    obtain ⟨hc, hd⟩ := castQ t
    have ham : 0 < a (t : ℝ) ^ m := pow_pos ha _
    have hbm : 0 < b (t : ℝ) ^ m := pow_pos hb _
    have ham1 : a (t : ℝ) ^ m < 1 := pow_lt_one₀ ha.le ha1 (by omega)
    have hbm1 : b (t : ℝ) ^ m < 1 := pow_lt_one₀ hb.le hb1 (by omega)
    change 0 < (Q t).1 ∧ (Q t).1 < 1 ∧ 0 < (Q t).2 ∧ (Q t).2 < 1 ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast (show 0 < ((Q t).1 : ℝ) by rw [hc]; exact ham)
    · exact_mod_cast (show ((Q t).1 : ℝ) < 1 by rw [hc]; exact ham1)
    · exact_mod_cast (show 0 < ((Q t).2 : ℝ) by rw [hd]; exact hbm)
    · exact_mod_cast (show ((Q t).2 : ℝ) < 1 by rw [hd]; exact hbm1)
    · rw [hc, hd]
      change (a (t : ℝ) ^ m) ^ p + (b (t : ℝ) ^ m) ^ p = 1
      rwa [power _ ha.le, power _ hb.le]
  have hdense : realCurve p ⊆ closure (ratCurveR p) := by
    rintro ⟨x,y⟩ ⟨hx,hx1,hy,hy1,he⟩
    let u := x ^ (1 / (m : ℝ))
    let v := y ^ (1 / (m : ℝ))
    have hu : 0 < u := Real.rpow_pos_of_pos hx _
    have hv : 0 < v := Real.rpow_pos_of_pos hy _
    have hu1 : u < 1 := Real.rpow_lt_one hx.le hx1 (by positivity)
    have hv1 : v < 1 := Real.rpow_lt_one hy.le hy1 (by positivity)
    have hup (z : ℝ) (hz : 0 ≤ z) : (z ^ (1 / (m : ℝ))) ^ m = z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz, div_mul_cancel₀ _ hm0.ne', Real.rpow_one]
    have huk (z : ℝ) (hz : 0 ≤ z) : (z ^ (1 / (m : ℝ))) ^ k = z ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
      congr 1
      dsimp [p]
      ring
    have huv : u ^ k + v ^ k = 1 := by dsimp [u, v]; rwa [huk _ hx.le, huk _ hy.le]
    obtain ⟨t, ht, hat, hbt⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, a t = u ∧ b t = v := by
      rcases hk with rfl | rfl
      · exact ⟨u, ⟨hu, hu1⟩, by simp [a], by simp [b]; simp at huv; linarith⟩
      · let t := u / (1+v)
        have hd : 0 < 1+v := by positivity
        refine ⟨t, ⟨div_pos hu hd, (div_lt_one hd).2 (by linarith)⟩, ?_, ?_⟩
        · simp [a, t]
          field_simp
          linear_combination -huv
        · simp [b, t]
          field_simp
          linear_combination -(1+v) * huv
    have hFt : F t = (x,y) := by
      simp only [F, hat, hbt, Prod.mk.injEq]
      exact ⟨hup x hx.le, hup y hy.le⟩
    rw [← hFt]
    apply closure_mono _ (mem_closure_image hF.continuousAt (ratInterval ht))
    rintro _ ⟨_, ⟨hq, q, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := castQ q
    exact ⟨Q q, hQ q hq, Prod.ext h1 h2⟩
  refine ⟨hp, ?_, hdense⟩
  intro hfin
  have hf : (ratCurveR p).Finite := hfin.image _
  have hs : realCurve p ⊆ ratCurveR p := by simpa [hf.isClosed.closure_eq] using hdense
  exact (not_le_of_gt zero_lt_one) (Cardinal.Real.Ioo_countable_iff.1
    ((hf.image Prod.fst).countable.mono ((curve_first hp).trans (image_mono hs))))

private theorem denseX : Ioi (0 : ℝ) ⊆ closure setX := by
  intro p hp
  change 0 < p at hp
  let c : ℝ := 1 / 2
  have hc : c ∈ Ioo (0 : ℝ) 1 := by norm_num [c]
  let t := c ^ (1/p)
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hc.1 _, Real.rpow_lt_one hc.1.le hc.2 (by positivity)⟩
  let f := fun x : ℝ => Real.log c / Real.log x
  have logneg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : Real.log x < 0 :=
    Real.log_neg hx.1 hx.2
  have hf : ContinuousAt f t :=
    continuousAt_const.div (Real.continuousAt_log ht.1.ne') (logneg ht).ne
  have hft : f t = p := by
    dsimp [f, t]
    rw [Real.log_rpow hc.1]
    field_simp [(logneg hc).ne, hp.ne']
  rw [← hft]
  apply closure_mono _ (mem_closure_image hf (ratInterval ht))
  rintro _ ⟨_, ⟨hq, q, rfl⟩, rfl⟩
  have he : (q : ℝ) ^ f q = c := by
    rw [Real.rpow_def_of_pos hq.1]
    have hh : Real.log (q : ℝ) * f q = Real.log c := by
      dsimp [f]
      field_simp [(logneg hq).ne]
    rw [hh, Real.exp_log hc.1]
  have h0 : 0 < q := by exact_mod_cast hq.1
  have h1 : q < 1 := by exact_mod_cast hq.2
  exact ⟨div_pos_of_neg_of_neg (logneg hc) (logneg hq), (q,q), h0, h1, h0, h1,
    by change (q : ℝ) ^ f q + (q : ℝ) ^ f q = 1; rw [he]; norm_num [c]⟩

theorem OMA.solution : type_of% @OMA.S_mo_445506_c2.main := by
  have hh (m : ℕ) (hm : 1 ≤ m) : 1 / (m : ℝ) ∈ setZ ∧ 2 / (m : ℝ) ∈ setZ :=
    ⟨by simpa using family m hm 1 (Or.inl rfl), by simpa using family m hm 2 (Or.inr rfl)⟩
  have hzy : setZ ⊆ setY := fun _ h => ⟨h.1, h.2.1⟩
  have hyx : setY ⊆ setX := fun _ h => ⟨h.1, h.2.nonempty⟩
  have hz : (0 : ℝ) ∈ closure setZ := by
    apply mem_closure_iff_nhds.2
    intro U hU
    obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 hU
    obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (1/b))
    have hm1 : 1 < (m : ℝ) := (le_max_left _ _).trans_lt hm
    have hm0 : 0 < (m : ℝ) := by linarith
    refine ⟨1 / (m : ℝ), hs ⟨hab.1.trans (by positivity), ?_⟩, (hh m (by exact_mod_cast hm1.le)).1⟩
    exact (div_lt_iff₀ hm0).2 (by
      have := (div_lt_iff₀ hab.2).1 ((le_max_right _ _).trans_lt hm)
      simpa [mul_comm] using this)
  have hzi : setZ.Infinite := by
    intro hf
    exact (lt_irrefl (0 : ℝ)) (show 0 < (0 : ℝ) from
      (show (0 : ℝ) ∈ setZ by simpa [hf.isClosed.closure_eq] using hz).1)
  let S := fun q : ℚ × ℚ => {p : ℝ | q ∈ ratCurve p}
  have hS (q : ℚ × ℚ) : (S q).Countable := by
    apply Set.Subsingleton.countable
    intro p hp r hr
    change q ∈ ratCurve p at hp
    change q ∈ ratCurve r at hr
    obtain ⟨ha,ha1,hb,hb1,he⟩ := hp
    obtain ⟨_,_,_,_,he'⟩ := hr
    have contra {u v : ℝ} (huv : u < v)
        (hu : (q.1 : ℝ)^u+(q.2 : ℝ)^u = 1)
        (hv : (q.1 : ℝ)^v+(q.2 : ℝ)^v = 1) : False := by
      have h1 := Real.rpow_lt_rpow_of_exponent_gt (x := (q.1 : ℝ)) (by exact_mod_cast ha) (by exact_mod_cast ha1) huv
      have h2 := Real.rpow_lt_rpow_of_exponent_gt (x := (q.2 : ℝ)) (by exact_mod_cast hb) (by exact_mod_cast hb1) huv
      linarith
    rcases lt_trichotomy p r with h | h | h
    · exact (contra h he he').elim
    · exact h
    · exact (contra h he' he).elim
  have hc : setX.Countable := (countable_iUnion hS).mono (by
    rintro p ⟨_,q,hq⟩
    exact mem_iUnion.2 ⟨q,hq⟩)
  have hi : interior setX = ∅ := by
    by_contra hn
    obtain ⟨a,b,hab,hs⟩ := isOpen_interior.exists_Ioo_subset (nonempty_iff_ne_empty.2 hn)
    exact (not_le_of_gt hab) (Cardinal.Real.Ioo_countable_iff.1 (hc.mono (hs.trans interior_subset)))
  refine ⟨hh, ⟨hz, closure_mono hzy hz, closure_mono (hzy.trans hyx) hz⟩,
    ⟨hzy,hyx⟩, ⟨hc,hzi.mono (hzy.trans hyx),hzi.mono hzy,hzi⟩,
    ⟨denseX, hi, ?_, ?_⟩, ?_, ?_⟩
  · intro ho
    rw [ho.interior_eq] at hi
    exact hzi.nonempty.ne_empty (eq_empty_iff_forall_notMem.2 (fun p hp => by
      have hx := hzy.trans hyx hp
      simpa [hi] using hx))
  · intro hs
    have hsub : Ioo (0 : ℝ) 1 ⊆ setX := fun _ h => hs ⟨denseX h.1, h.1⟩
    exact (not_le_of_gt zero_lt_one) (Cardinal.Real.Ioo_countable_iff.1 (hc.mono hsub))
  · rintro n hn _ ⟨_,q,ha,_,hb,_,he⟩
    have hflt : FermatLastTheoremFor n := hn.elim
      (fun h => fermatLastTheoremThree.mono h) (fun h => fermatLastTheoremFour.mono h)
    apply (fermatLastTheoremFor_iff_rat.1 hflt) q.1 q.2 1 ha.ne' hb.ne' one_ne_zero
    simp only [Real.rpow_natCast] at he
    rw [one_pow]
    exact_mod_cast he
  · rintro p (rfl | rfl)
    · simpa using (hh 1 (by decide)).1.2.1
    · simpa using (hh 1 (by decide)).2.2.1
