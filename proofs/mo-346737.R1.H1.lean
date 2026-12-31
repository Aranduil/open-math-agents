import OMAReductions.R_mo_346737_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_346737 MvPolynomial Set MeasureTheory
open scoped ENNReal

namespace OMA.Mo346737Step

variable {N : ℕ}

private lemma scale {R : Type*} [CommRing R] (f : ℂ →+* R) (a : Fin N → R)
    (t : R) {p : Forms N} {k : ℕ} (hp : p.IsHomogeneous k) :
    eval₂Hom f (fun j => a j * t) p = eval₂Hom f a p * t ^ k := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, eval₂Hom_monomial, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [mul_pow, Finsupp.prod_mul, mul_assoc]
  rw [show (d.prod fun _ e => t ^ e) = t ^ k by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support hd]]

private lemma chart_prime (Y : Equations N) (i : Fin N) (d : ℕ)
    (hY : ProjectiveIntegral Y d) (hi : (X i : Forms N) ∉ Y) :
    (patch Y i).IsPrime := by
  letI : Y.IsPrime := hY.1
  let R := Forms N ⧸ Y
  let K := FractionRing R
  let u : Forms N →+* K := (algebraMap R K).comp (Ideal.Quotient.mk Y)
  have hu (p : Forms N) : u p = 0 ↔ p ∈ Y := by
    change algebraMap R K (Ideal.Quotient.mk Y p) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective R K), Ideal.Quotient.eq_zero_iff_mem]
  let a : Fin N → K := fun j => u (X j)
  let t : K := (a i)⁻¹
  have hai : a i ≠ 0 := fun h => hi ((hu _).mp h)
  let w := eval₂Hom (u.comp C) (fun j => a j * t)
  have heu : eval₂Hom (u.comp C) a = u := by ext <;> simp [a]
  have hw (p : Forms N) (k : ℕ) (hp : p.IsHomogeneous k) : w p = u p * t ^ k := by
    simpa only [w, heu] using scale (u.comp C) a t hp
  have hw1 : w (X i) = 1 := by
    rw [show w (X i) = a i * (a i)⁻¹ by simp [w, t]]
    exact mul_inv_cancel₀ hai
  have hle : patch Y i ≤ RingHom.ker w := by
    apply sup_le
    · intro p hp
      change w p = 0
      rw [← sum_homogeneousComponent p, map_sum]
      apply Finset.sum_eq_zero
      intro k _
      rw [hw _ k (homogeneousComponent_isHomogeneous _ _), (hu _).mpr (hY.2.1 p hp k), zero_mul]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change w (X i - 1) = 0
      rw [map_sub, hw1, map_one, sub_self]
  let q := Ideal.Quotient.mk (patch Y i)
  have hqi : q (X i) = 1 := by
    rw [← sub_eq_zero, ← map_one q, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  have hrep (p : Forms N) : ∃ (k : ℕ) (b : Forms N), b.IsHomogeneous k ∧ q b = q p := by
    refine ⟨p.totalDegree, ∑ k ∈ Finset.range (p.totalDegree + 1),
      X i ^ (p.totalDegree - k) * homogeneousComponent k p, ?_, ?_⟩
    · apply IsHomogeneous.sum
      intro k hk
      have hk' : k ≤ p.totalDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      simpa only [mul_one, Nat.sub_add_cancel hk'] using
        (isHomogeneous_X_pow i (p.totalDegree - k)).mul (homogeneousComponent_isHomogeneous k p)
    · simp only [map_sum, map_mul, map_pow, hqi, one_pow, one_mul]
      rw [← map_sum, sum_homogeneousComponent]
  have heq : patch Y i = RingHom.ker w := by
    refine le_antisymm hle ?_
    intro p hp
    obtain ⟨k, b, hb, hbq⟩ := hrep p
    have hbp : b - p ∈ patch Y i := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (b - p) = 0
      rw [map_sub, hbq, sub_self]
    have hbz : w b = 0 := by
      have hsub : w (b - p) = 0 := hle hbp
      rwa [map_sub, show w p = 0 from hp, sub_zero] at hsub
    rw [hw _ _ hb, mul_eq_zero] at hbz
    have hbY := (hu b).mp (hbz.resolve_right (pow_ne_zero _ (inv_ne_zero hai)))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← hbq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hbY)
  rw [heq]
  exact RingHom.ker_isPrime w

private lemma chart_coord {Y : Equations N} {i : Fin N} {x : Coord N}
    (hx : x ∈ zeroLocus ℂ (patch Y i)) : x i = 1 := by
  have h := (mem_zeroLocus_iff.mp hx) (X i - 1)
    (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  simpa [sub_eq_zero] using h

private lemma point_chart {Y : Equations N} (hY : ProjectiveIntegral Y 0) (i : Fin N) :
    (zeroLocus ℂ (patch Y i)).Subsingleton := by
  letI : Y.IsPrime := hY.1
  intro x hx y hy
  by_contra hxy
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ x j := by
    by_contra! h
    exact hxy (funext h).symm
  let a : Fin N → Polynomial ℂ := fun j => Polynomial.C (x j)
  let L := eval₂Hom Polynomial.C (fun j => a j * Polynomial.X)
  have ha : eval₂Hom Polynomial.C a = Polynomial.C.comp (eval x) := by
    ext <;> simp [a]
  have hL : Y ≤ RingHom.ker L := by
    intro p hp
    change L p = 0
    rw [← sum_homogeneousComponent p, map_sum]
    apply Finset.sum_eq_zero
    intro k _
    have hv := (mem_zeroLocus_iff.mp hx) _ (Ideal.mem_sup_left (hY.2.1 p hp k))
    rw [show L (homogeneousComponent k p) =
      eval₂Hom Polynomial.C a (homogeneousComponent k p) * Polynomial.X ^ k from
        scale Polynomial.C a Polynomial.X (homogeneousComponent_isHomogeneous k p)]
    change eval x (homogeneousComponent k p) = 0 at hv
    simp [ha, hv]
  let R := Forms N ⧸ Y
  let l : R →+* Polynomial ℂ := Ideal.Quotient.lift Y L hL
  let o : R →+* ℂ := (Polynomial.evalRingHom 0).comp l
  let B : PrimeSpectrum R := ⟨⊥, Ideal.bot_prime⟩
  let M : PrimeSpectrum R := ⟨RingHom.ker l, RingHom.ker_isPrime l⟩
  let T : PrimeSpectrum R := ⟨RingHom.ker o, RingHom.ker_isPrime o⟩
  have hBM : B < M := by
    apply lt_of_le_of_ne
    · change (⊥ : Ideal R) ≤ RingHom.ker l
      exact bot_le
    · intro e
      let p : Forms N := X j - C (x j) * X i
      have hz : Ideal.Quotient.mk Y p ∈ M.asIdeal := by
        change L p = 0
        simp [L, a, p, chart_coord hx]
      rw [← e] at hz
      have hh : Ideal.Quotient.mk Y p = 0 := Ideal.mem_bot.mp hz
      have hv := (mem_zeroLocus_iff.mp hy) p (Ideal.mem_sup_left (Ideal.Quotient.eq_zero_iff_mem.mp hh))
      exact hj (by simpa [p, chart_coord hy, sub_eq_zero] using hv)
  have hMT : M < T := by
    apply lt_of_le_of_ne
    · intro z hz
      change l z = 0 at hz
      change Polynomial.evalRingHom 0 (l z) = 0
      rw [hz, map_zero]
    · intro e
      have hxi : l (Ideal.Quotient.mk Y (X i)) = Polynomial.X := by
        change L (X i) = Polynomial.X
        simp [L, a, chart_coord hx]
      have hz : Ideal.Quotient.mk Y (X i) ∈ T.asIdeal := by
        change Polynomial.evalRingHom 0 (l (Ideal.Quotient.mk Y (X i))) = 0
        rw [hxi]
        simp
      rw [← e] at hz
      exact Polynomial.X_ne_zero (hxi.symm.trans hz)
  have hdim : Order.krullDim (PrimeSpectrum R) ≤ 1 := by
    simpa [ringKrullDim, R] using hY.2.2.le
  rcases Order.krullDim_le_one_iff.mp hdim M with hmin | hmax
  · exact (not_le_of_gt hBM) (hmin hBM.le)
  · exact (not_le_of_gt hMT) (hmax hMT.le)

private lemma integrable_of_nonzero {n r : ℕ} {J : Equations N} {x : Coord N}
    {F : Fin r → Forms N} {s : ℝ} (hs : 0 < s)
    (hc : ∃ U φ, Coordinates J x n U φ) {j : Fin r} (hj : eval x (F j) ≠ 0) :
    IntegrableAt n J x F s := by
  classical
  obtain ⟨U, φ, hU, h0, hφ0, hφ, V, ψ, hV, hψ, hb, hl⟩ := hc
  let g : Coord n → ℝ := fun z => ∑ a, ‖eval (φ z) (F a)‖ ^ 2
  have hg : ContinuousOn g U := by
    apply continuousOn_finset_sum
    intro a _
    exact ((MvPolynomial.continuous_eval (p := F a)).comp_continuousOn hφ.continuousOn).norm.pow 2
  have hg0 : 0 < g 0 := by
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun a => ‖eval (φ 0) (F a)‖ ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ j))
    rw [hφ0]
    exact pow_pos (norm_pos_iff.mpr hj) _
  let δ := g 0 / 2
  have hδ : 0 < δ := half_pos hg0
  have hop := hg.isOpen_inter_preimage hU (isOpen_Ioi (a := δ))
  have hmem : 0 ∈ U ∩ g ⁻¹' Ioi δ := ⟨h0, half_lt_self hg0⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds hmem)
  let D := Metric.ball (0 : Coord n) ε
  have hDU : D ⊆ U := fun z hz => (hεsub hz).1
  let W := V ∩ ψ ⁻¹' D
  refine ⟨D, φ, ⟨Metric.isOpen_ball, Metric.mem_ball_self hε, hφ0, hφ.mono hDU,
    W, ψ, hψ.continuousOn.isOpen_inter_preimage hV Metric.isOpen_ball,
    hψ.mono inter_subset_left, ?_, hl.mono hDU⟩, ?_⟩
  · refine ⟨?_, hb.injOn.mono hDU, ?_⟩
    · intro z hz
      obtain ⟨hzV, hzJ⟩ := hb.mapsTo (hDU hz)
      exact ⟨⟨hzV, show ψ (φ z) ∈ D by rw [hl (hDU hz)]; exact hz⟩, hzJ⟩
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := hb.surjOn ⟨hy.1.1, hy.2⟩
      have hzD : ψ (φ z) ∈ D := hy.1.2
      rw [hl hz] at hzD
      exact ⟨z, hzD, rfl⟩
  let b : ℝ≥0∞ := (ENNReal.ofReal δ) ^ (-s)
  have hbt : b < ∞ := by
    rw [show b = (ENNReal.ofReal δ ^ s)⁻¹ from ENNReal.rpow_neg _ _]
    exact lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (ne_of_gt (by positivity)))
  calc
    (∫⁻ z in D, (ENNReal.ofReal (g z)) ^ (-s)) ≤ ∫⁻ _ in D, b := by
      apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
      intro z hz
      simp only [b, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal ((hεsub hz).2.le)) hs.le)
    _ = b * volume D := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ < ∞ := ENNReal.mul_lt_top hbt measure_ball_lt_top

private lemma symbolic_ideal {J P : Equations N} (hP : P.IsPrime) (k : ℕ) :
    ∃ K : Equations N, ∀ f, f ∈ K ↔ Symbolic J P k f := by
  let D := J ⊔ P ^ k
  let K : Equations N :=
    { carrier := {f | ∃ g : Forms N, g ∉ P ∧ g * f ∈ D}
      zero_mem' := ⟨1, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr h), by simp⟩
      add_mem' := by
        rintro f h ⟨g, hg, hgf⟩ ⟨u, hu, huh⟩
        refine ⟨g * u, fun hgu => (hP.mem_or_mem hgu).elim hg hu, ?_⟩
        convert D.add_mem (D.mul_mem_left u hgf) (D.mul_mem_left g huh) using 1 <;> ring
      smul_mem' := by
        rintro a f ⟨g, hg, hgf⟩
        refine ⟨g, hg, ?_⟩
        change g * (a * f) ∈ D
        rw [mul_left_comm]
        exact D.mul_mem_left a hgf }
  exact ⟨K, fun f => by change _ ↔ P = ⊤ ∨ _; simp [hP.ne_top]; rfl⟩

private lemma infinite_threshold {n c : ℕ} {J P : Equations N} {x : Coord N}
    (hc : ∃ U φ, Coordinates J x n U φ)
    (h : ∃ K : Equations N, (∀ f, f ∈ K ↔ Symbolic J P c f) ∧
      ∃ f ∈ K, eval x f ≠ 0) : Threshold n c J P x = ⊤ := by
  obtain ⟨K, hK, f, hf, hf0⟩ := h
  obtain ⟨r, F, hF⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian K)
  have hspan : Ideal.span (range F) = K := hF
  have hnonzero : ∃ j, eval x (F j) ≠ 0 := by
    by_contra! hzero
    have hle : K ≤ RingHom.ker (eval x) := by
      rw [← hspan, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hzero j
    exact hf0 (hle hf)
  obtain ⟨j, hj⟩ := hnonzero
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro b
  let s : ℝ := (b : ℝ) + 1
  have hs : 0 < s := by dsimp [s]; positivity
  have hle : ENNReal.ofReal s ≤ Threshold n c J P x := by
    apply le_sSup
    exact ⟨1, r, F, s, Nat.one_pos, hs, by simpa [hspan] using hK,
      integrable_of_nonzero hs hc hj, by simp⟩
  exact (by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by dsimp [s]; linarith) : (b : ℝ≥0∞) ≤ ENNReal.ofReal s).trans hle

private lemma away {n c d : ℕ} {J Y : Equations N} {x : Coord N} {i : Fin N}
    (hy : ProjectiveIntegral Y d) (hc : ∃ U φ, Coordinates J x n U φ)
    (h : c = 0 ∨ x ∉ zeroLocus ℂ (patch Y i)) :
    Threshold n c J (patch Y i) x = ⊤ := by
  classical
  apply infinite_threshold hc
  let P := patch Y i
  have unit_case : (∀ f, Symbolic J P c f) →
      ∃ K : Equations N, (∀ f, f ∈ K ↔ Symbolic J P c f) ∧ ∃ f ∈ K, eval x f ≠ 0 := by
    intro hall
    exact ⟨⊤, fun f => iff_of_true (by simp) (hall f), 1, by simp, by simp⟩
  by_cases hP : P = ⊤
  · exact unit_case (fun f => Or.inl hP)
  have h1 : (1 : Forms N) ∉ P := fun h => hP ((Ideal.eq_top_iff_one P).mpr h)
  rcases h with rfl | hx
  · exact unit_case (fun f => Or.inr ⟨1, h1, by simp⟩)
  · have hi : (X i : Forms N) ∉ Y := by
      intro hi
      apply h1
      have hh : X i - 1 ∈ P := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
      simpa using P.sub_mem (Ideal.mem_sup_left hi) hh
    obtain ⟨K, hK⟩ := symbolic_ideal (chart_prime Y i d hy hi) c (J := J)
    rw [mem_zeroLocus_iff] at hx
    push_neg at hx
    obtain ⟨f, hf, hfx⟩ := hx
    refine ⟨K, hK, f ^ c, (hK _).mpr (Or.inr ⟨1, h1, ?_⟩), ?_⟩
    · rw [one_mul]
      exact Ideal.mem_sup_right (Ideal.pow_mem_pow hf c)
    · rw [map_pow]
      exact pow_ne_zero _ hfx

end OMA.Mo346737Step

open OMA.Mo346737Step in
theorem OMA.solution : OMA.R_mo_346737_R1.H1 := by
  classical
  intro N n c I Y hn hc hI hY hsub hcoord i
  let J := patch I i
  let P := patch Y i
  let t := Threshold n c J P
  have hout : ∀ x ∈ zeroLocus ℂ J, (c = 0 ∨ x ∉ zeroLocus ℂ P) → t x = ⊤ :=
    fun x hx h => away hY (hcoord i x hx) h
  refine ⟨hout, ?_⟩
  intro hcn
  have hY0 : ProjectiveIntegral Y 0 := by simpa [hcn] using hY
  have hpt : (zeroLocus ℂ P).Subsingleton := point_chart hY0 i
  let v : ℝ≥0∞ := if h : (zeroLocus ℂ P).Nonempty then t h.choose else 0
  refine ⟨2, (fun j => if j = 0 then P else ⊥), (fun j => if j = 0 then ⊤ else P),
    (fun j => if j = 0 then v else ⊤), ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ zeroLocus ℂ P
    · exact ⟨0, by simpa [zeroLocus_top] using h⟩
    · exact ⟨1, by simpa [zeroLocus_bot] using h⟩
  · intro j x hx
    by_cases hj : j = 0
    · subst j
      have hxP : x ∈ zeroLocus ℂ P := by simpa using hx.2.1
      have hne : (zeroLocus ℂ P).Nonempty := ⟨x, hxP⟩
      simp only [if_pos rfl, v, dif_pos hne]
      exact congrArg t (hpt hxP hne.choose_spec)
    · simp only [if_neg hj]
      exact hout x hx.1 (Or.inr (by simpa [hj] using hx.2.2))

