import OMAStatements.S_mo_195056_c2

-- Credit: @bigdegenenergy and Claude Opus 5.5
-- Source: https://mathoverflow.net/questions/195056#comment485732_195056

open OMA.S_mo_195056_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_195056_c2.main := by
  intro X _ _ _ n α β h hzero
  suffices e : β = 0 from ⟨e, 0, by ext; simp [cup, e]⟩
  funext σ
  let q := 1+n
  obtain ⟨γ, hend, hn⟩ := h (σ (stdSimplex.vertex 0))
  let w (x : stdSimplex ℝ (Fin (1+q+1))) i := x.1 (back 1 q (Fin.succ i))
  let S x := ∑ i, w x i
  have hsum x : x.1 0 + (x.1 (back 1 q 0) + S x) = 1 := by
    have := Fin.sum_univ_add (a := 1) (b := q+1) x.1
    rw [Fin.sum_univ_one, Fin.sum_univ_succ] at this
    exact this.symm.trans x.2.2
  let v x i := max (w x i - x.1 0) 0
  have hv x : ∑ i, v x i ≤ S x :=
    Finset.sum_le_sum fun i _ => max_le (sub_le_self _ (x.2.1 _)) (x.2.1 _)
  let A x := stdSimplexHomeomorphUnitInterval.symm (Set.projIcc (0:ℝ) 1 zero_le_one (1 - x.1 0 + S x))
  let B x : stdSimplex ℝ (Fin (q+1)) :=
    ⟨Fin.cons (1 - ∑ i, v x i) (v x),
      Fin.cases (sub_nonneg.2 (show ∑ i, v x i ≤ 1 by
        linarith [hv x, hsum x, x.2.1 0, x.2.1 (back 1 q 0)])) (fun _ => le_max_right _ _),
      by simp [Fin.sum_univ_succ]⟩
  have glue x (he : S x = x.1 0) : γ (A x) = σ (B x) := by
    have hv₀ i : v x i = 0 := max_eq_right <| sub_nonpos.2 <|
      he ▸ Finset.single_le_sum (f := w x) (fun _ _ => x.2.1 _) (Finset.mem_univ i)
    have hB₀ : B x = stdSimplex.vertex 0 := by
      refine Subtype.ext (funext (Fin.cases ?_ fun j => ?_)) <;> simp [B, hv₀]
    rw [hB₀, ← hend]
    refine congrArg γ (Subtype.ext (funext fun i => ?_))
    fin_cases i <;> simp [A, he]
  have hc i : Continuous fun x : stdSimplex ℝ (Fin (1+q+1)) => x.1 i :=
    (continuous_apply i).comp continuous_subtype_val
  have hS : Continuous S := continuous_finsetSum _ fun i _ => hc _
  have hV i : Continuous fun x => v x i := ((hc _).sub (hc 0)).max continuous_const
  let s : Simplex X (1+q) :=
    ⟨fun x => if S x ≤ x.1 0 then γ (A x) else σ (B x),
      Continuous.if_le (γ.continuous.comp (stdSimplexHomeomorphUnitInterval.symm.continuous.comp
        (continuous_projIcc.comp ((continuous_const.sub (hc 0)).add hS))))
        (σ.continuous.comp (((continuous_const.sub (continuous_finsetSum _ fun i _ => hV i)).finCons
          (continuous_pi hV)).subtype_mk _)) hS (hc 0) glue⟩
  have hfront : s.comp (faceMap (front 1 q)) = γ := by
    ext y
    let x := faceMap (front 1 q) y
    have ht : x.1 0 = y.1 0 :=
      Finsupp.mapDomain_apply (f := front 1 q) (fun _ _ e => Fin.ext (Fin.mk.inj e)) _ 0
    have hS : S x = 0 := Finset.sum_eq_zero fun i _ =>
      Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => by
        have : j.val = 1 + (i.val + 1) := congrArg Fin.val hj
        omega
    have : A x = y := by
      have : 1 - x.1 0 + S x = stdSimplexHomeomorphUnitInterval y := by
        rw [ht, hS, add_zero]
        exact sub_eq_of_eq_add' (stdSimplex.add_eq_one y).symm
      simp only [A, this, Set.projIcc_val, Homeomorph.symm_apply_apply]
    exact (if_pos (hS.trans_le (x.2.1 0))).trans (congrArg γ this)
  have hback : s.comp (faceMap (back 1 q)) = σ := by
    ext y
    let x := faceMap (back 1 q) y
    have ht : x.1 0 = 0 := Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ => by
      have : 1 + i.val = 0 := congrArg Fin.val hi
      omega
    have hv' i : v x i = y.1 i.succ := by
      simp [v, ht, y.2.1 _, show w x i = y.1 i.succ from
        Finsupp.mapDomain_apply (f := back 1 q) (Fin.natAdd_injective _ _) _ _]
    have hBy : B x = y := Subtype.ext <| funext <| Fin.cases
      ((congrArg (1 - ·) (Fintype.sum_congr _ _ hv')).trans
        (sub_eq_of_eq_add (y.2.2.symm.trans (Fin.sum_univ_succ _)))) hv'
    exact (ite_eq_right_iff.2 fun he => glue x (he.antisymm
      (ht.trans_le (Finset.sum_nonneg fun _ _ => x.2.1 _)))).trans (congrArg σ hBy)
  have := (mul_eq_zero.1 (congrFun hzero s)).resolve_left (by rwa [hfront])
  rwa [hback] at this
