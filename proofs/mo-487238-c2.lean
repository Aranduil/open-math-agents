import OMAStatements.S_mo_487238_c2

namespace OMA
open OMA.S_mo_487238_c2

section
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (R : CominusculeMaxParabolic n V)

lemma cinj : ∀ c d : Fin n → ℝ, ∑ i, c i • R.α i = ∑ i, d i • R.α i → ∀ i, c i = d i :=
  Fintype.linearIndependent_iffₛ.1 R.α_linIndep

lemma mem_cot (μ : V) :
    μ ∈ cotangentWeights R ↔ ∃ γ ∈ R.posRoots, 0 < R.coeff γ R.k ∧ -γ = μ := by
  simp [cotangentWeights, and_assoc]

lemma low_mem : -R.α R.k ∈ cotangentWeights R := by
  refine (mem_cot R _).2 ⟨_, R.α_mem_pos _, ?_, rfl⟩
  have h := cinj R (fun j => R.coeff (R.α R.k) j) (Pi.single R.k 1)
    (by simp [← R.pos_decomp _ (R.α_mem_pos _), Pi.single_apply]) R.k
  simp at h
  omega

lemma low_dom : IsLeviDominant R (-R.α R.k) := fun j hj =>
  div_nonneg (by rw [inner_neg_left]; linarith [R.α_obtuse _ _ hj.symm]) real_inner_self_nonneg

lemma low_high : IsLeviHighest R (-R.α R.k) := by
  refine ⟨low_mem R, fun ν hν => ?_⟩
  obtain ⟨γ, hγ, hk, rfl⟩ := (mem_cot R _).1 hν
  have h1 : R.coeff γ R.k = 1 := le_antisymm (R.cominuscule γ hγ) hk
  refine ⟨fun j => if j = R.k then 0 else R.coeff γ j, by simp, ?_⟩
  simp [ite_smul, Finset.sum_ite, Finset.filter_not, Finset.filter_eq', ← R.pos_decomp γ hγ, h1]
  abel

lemma high_unique (μ : V) (h : IsLeviHighest R μ) : μ = -R.α R.k := by
  obtain ⟨m, -, hm⟩ := h.2 _ (low_mem R)
  obtain ⟨m', -, hm'⟩ := (low_high R).2 _ h.1
  refine sub_eq_zero.1 (hm.trans (Finset.sum_eq_zero fun j _ => ?_))
  have : m j + m' j = 0 := mod_cast cinj R (fun j => m j + m' j) (fun _ => 0)
    (by simp only [add_smul, Finset.sum_add_distrib, ← hm, ← hm', sub_add_sub_cancel, sub_self,
      zero_smul, Finset.sum_const_zero]) j
  simp [show m j = 0 by omega]

lemma raise_not_mem (j : Fin n) (hj : j ≠ R.k) : -R.α R.k + R.α j ∉ cotangentWeights R := by
  intro h
  obtain ⟨γ, hγ, -, he⟩ := (mem_cot R _).1 h
  have := cinj R (fun i => R.coeff γ i) (fun i => (if i = R.k then 1 else 0) - if i = j then 1 else 0)
    (by simp [sub_smul, ← R.pos_decomp γ hγ]; rw [← neg_neg γ, he]; abel) j
  simp [hj] at this
  linarith [(R.coeff γ j).cast_nonneg (α := ℝ)]
end

noncomputable def RR : CominusculeMaxParabolic 2 (EuclideanSpace ℝ (Fin 2)) where
  α := ![!₂[1, -1], !₂[0, 2]]
  α_linIndep := by simp [linearIndependent_fin2, PiLp.ext_iff, Fin.forall_fin_two]
  α_obtuse := by norm_num [Fin.forall_fin_two, PiLp.inner_apply, Fin.sum_univ_two]
  posRoots := {!₂[1, -1], !₂[0, 2], !₂[1, 1], !₂[2, 0]}
  α_mem_pos := by simp [Fin.forall_fin_two]
  coeff v := ![⌊v 0⌋₊, ⌊(v 0 + v 1) / 2⌋₊]
  pos_decomp γ h := by
    simp at h
    rcases h with rfl | rfl | rfl | rfl <;>
      norm_num [PiLp.ext_iff, Fin.sum_univ_two, Fin.forall_fin_two]
  k := 1
  cominuscule := by norm_num
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_487238_c2.main := by
  refine ⟨fun n V _ _ R => ⟨low_mem R, low_dom R, low_high R, high_unique R, raise_not_mem R⟩,
    ⟨RR, ![!₂[1, 0], !₂[1, 1]], rfl, ?_⟩,
    !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1], !![0,1,0,0; 0,0,0,0; 0,0,0,0; 0,0,-1,0],
    !![0,0,0,0; 1,0,0,0; 0,0,0,-1; 0,0,0,0],
    ![!![0,0,0,0; 0,0,0,0; 0,0,0,0; 0,1,0,0], !![0,0,0,0; 0,0,0,0; 0,1,0,0; 1,0,0,0],
      !![0,0,0,0; 0,0,0,0; 1,0,0,0; 0,0,0,0]],
    !![2,0,0; 0,0,0; 0,0,-2], !![0,-2,0; 0,0,-1; 0,0,0], !![0,0,0; -1,0,0; 0,-2,0],
    ?_, ?_, ?_, ?_, ?li, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?irr⟩
  case li =>
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp [Fin.sum_univ_three, ← Matrix.ext_iff, Fin.forall_fin_succ] at hg ⊢
    tauto
  case irr =>
    intro W h
    refine or_iff_not_imp_left.2 fun hb => ?_
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hb
    have key : ∀ c : ℂ, ∀ x ∈ W, c ≠ 0 → x = c • ![1, 0, 0] → (![1, 0, 0] : Fin 3 → ℂ) ∈ W :=
      fun c x hx hc e => (W.smul_mem_iff hc).1 (e ▸ hx)
    have h0 : (![1, 0, 0] : Fin 3 → ℂ) ∈ W := by
      have h1 := (h v hv).2.1
      by_cases c2 : v 2 = 0
      · by_cases c1 : v 1 = 0
        · exact key (v 0) v hv (fun c0 => hv0 (by ext i; fin_cases i <;> simp [*]))
            (by ext i; fin_cases i <;> simp [*])
        · exact key (-2 * v 1) _ h1 (by simp [c1])
            (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c2])
      · exact key (2 * v 2) _ (h _ h1).2.1 (by simp [c2])
          (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three])
    have h1 := (h _ h0).2.2
    refine Submodule.eq_top_iff'.2 fun x => ?_
    convert W.add_mem (W.add_mem (W.smul_mem (x 0) h0) (W.smul_mem (-x 1) h1))
      (W.smul_mem (x 2 / 2) (h _ h1).2.2) using 1
    ext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, low_dom _, ?_, ?_, low_high _,
      fun h => absurd (high_unique _ _ h) ?_, ?_⟩
    all_goals norm_num [mem_cot, S_mo_487238_c2.corootPair, S_mo_487238_c2.IsLeviDominant, RR,
      PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.forall_fin_two, Fin.sum_univ_two] <;>
      norm_num [PiLp.ext_iff, Fin.forall_fin_two, eq_comm]
  all_goals try norm_num [S_mo_487238_c2.InSp4, S_mo_487238_c2.sympJ, ← Matrix.ext_iff, Matrix.mul_apply,
    Fin.forall_fin_succ, Fin.sum_univ_succ, -Matrix.cons_mul, -Matrix.cons_transpose, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail]
  all_goals norm_num [funext_iff, Matrix.mulVec, dotProduct, Fin.forall_fin_succ, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Pi.single_apply] <;> decide
