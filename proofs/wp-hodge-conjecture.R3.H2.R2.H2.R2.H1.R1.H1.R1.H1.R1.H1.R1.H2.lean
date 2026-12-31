import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @drdedge. Scaling lemma from #405784, after @William7743.
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1
open Set Filter
open scoped Topology

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro r n m s x D dense lift L t ht z lz sparse ε pos F good
  let proj (u : Fin (n+1) → ℂ) (j : Fin m) := ∑ l, L j l * u l
  have ev : ∀ᶠ a in atTop, ∀ P ∈ F, MvPolynomial.eval (proj (z a)) P ≠ 0 := by
    apply (eventually_all_finset F).mpr
    intro P hP
    obtain ⟨np,d,hp⟩ := good P hP
    have fin := Set.not_infinite.mp (sparse d P np hp)
    exact (Set.Finite.eventually_cofinite_notMem fin).filter_mono atTop_le_cofinite
  obtain ⟨a,near,ok⟩ := ((ht.eventually (Metric.ball_mem_nhds x pos)).and ev).exists
  obtain ⟨l,hl⟩ : ∃ l, z a l ≠ 0 := by
    by_contra! h
    exact (lz a).1 (funext h)
  let col (y : BarySimplex r) (i : Fin (n+1)) := s y (i,l)
  have scale (y : BarySimplex r) (v : Fin (n+1) → ℂ) (h : projPt v = s y)
      (P : MvPolynomial (Fin m) ℂ) (d : ℕ) (hp : P.IsHomogeneous d) :
      MvPolynomial.eval (proj (col y)) P =
        (star (v l) / ∑ j, v j * star (v j)) ^ d * MvPolynomial.eval (proj v) P := by
    have he : proj (col y) = (star (v l) / ∑ j, v j * star (v j)) • proj v := by
      funext j
      simp only [proj,col,← h,projPt,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [he,eval_smul hp]
  have many : ∀ᶠ y in 𝓝 (t a), ∀ P ∈ F, MvPolynomial.eval (proj (col y)) P ≠ 0 := by
    apply (eventually_all_finset F).mpr
    intro P hP
    have co : Continuous (fun y => MvPolynomial.eval (proj (col y)) P) :=
      (MvPolynomial.continuous_eval P).comp (continuous_pi fun j =>
        continuous_finsetSum _ fun i _ => continuous_const.mul
          ((continuous_apply (i,l)).comp s.continuous))
    apply co.continuousAt.eventually_ne
    obtain ⟨d,h⟩ := (good P hP).2
    rw [scale _ _ (lz a).2 _ _ h]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (star_ne_zero.mpr hl)
      (normSum_ne_zero' (lz a).1))) (ok P hP)
  obtain ⟨y,⟨hy,hF⟩,yd⟩ := (mem_closure_iff_nhds.mp (dense (t a))) _
    (inter_mem (Metric.isOpen_ball.mem_nhds near) many)
  obtain ⟨v,nv,eq⟩ := lift y
  refine ⟨y,yd,hy,v,nv,eq,?_⟩
  intro P hP hp
  obtain ⟨d,h⟩ := (good P hP).2
  apply hF P hP
  rw [scale _ _ eq P d h, hp, mul_zero]
