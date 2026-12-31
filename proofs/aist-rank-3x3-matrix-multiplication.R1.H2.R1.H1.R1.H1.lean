import OMAReductions.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1

-- Credit: @iKzN
-- Select generators modulo T and recover the complement in linear
-- sections. A largest coordinate in each input direction sets the scale.
private theorem section_compression :
  ∀ (V X Y : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (P : X → Y → V) (T : Submodule ℚ V), Module.finrank ℚ T = 9 →
    ((∃ u : Fin 22 → X, ∃ v : Fin 22 → Y,
      T ≤ Submodule.span ℚ (Set.range fun i => P (u i) (v i))) ↔
    (∃ a : Fin 13 → X, ∃ b : Fin 13 → Y, ∃ l : Fin 9 → X,
      let G := Set.range fun i => P (a i) (b i)
      let M := Submodule.span ℚ G ⊔ T
      M ≤ Submodule.span ℚ (G ∪ {m | m ∈ M ∧ ∃ j y, m = P (l j) y}))) := by
  classical
  intro V X Y _ _ _ P T dimT
  constructor
  · -- The image of the span in V/T has dimension at most 22 - 9.
    rintro ⟨u,v,cover⟩
    let x := fun i => P (u i) (v i)
    let L := Submodule.span ℚ (Set.range x)
    let q := T.mkQ
    have le : T ≤ L := cover
    have upper : Module.finrank ℚ L ≤ 22 := finrank_range_le_card x
    have qdim : Module.finrank ℚ (Submodule.span ℚ (Set.range (q ∘ x))) ≤ 13 := by
      have rn := (q.comp L.subtype).finrank_range_add_finrank_ker
      rw [← Submodule.finrank_map_subtype_eq L, LinearMap.ker_comp, Submodule.map_comap_eq,
        Submodule.range_subtype, LinearMap.range_comp, Submodule.range_subtype,
        show LinearMap.ker q = T from T.ker_mkQ, inf_eq_right.mpr le] at rn
      rw [Set.range_comp, ← Submodule.map_span]
      change Module.finrank ℚ (L.map q) ≤ 13
      omega
    obtain ⟨B,hB,cB,spB,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℚ
      (Set.range (q ∘ x))
    have get (b : ↥B) : ∃ i, q (x i) = b.val := hB b.property
    choose idx hidx using get
    let I := Finset.univ.image idx
    have small : I.card ≤ 13 := by
      have e : I.card ≤ B.card := by
        simpa [I] using (Finset.card_image_le (s := Finset.univ) (f := idx))
      omega
    obtain ⟨J,sub,_,size⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ I) small (show 13 ≤ (Finset.univ : Finset (Fin 22)).card by decide)
    have rest : Jᶜ.card = 9 := by simp [Finset.card_compl, size]
    let e := (Finset.equivFinOfCardEq size).symm
    let d := (Finset.equivFinOfCardEq rest).symm
    let a := fun i => u (e i).val
    let b := fun i => v (e i).val
    let l := fun j => u (d j).val
    let G := Set.range fun i => P (a i) (b i)
    let S := Submodule.span ℚ G
    let M := S ⊔ T
    have subG (j : Fin 22) (hj : j ∈ J) : x j ∈ G := by
      obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
      exact ⟨i, show x (e i).val = x j by rw [hi]⟩
    have qspan : Submodule.span ℚ (Set.range (q ∘ x)) ≤ S.map q := by
      rw [← spB]
      apply Submodule.span_le.mpr
      intro y hy
      let i : ↥B := ⟨y,hy⟩
      have hI : idx i ∈ I := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      exact ⟨x (idx i),Submodule.subset_span (subG _ (sub hI)),hidx i⟩
    have inM (j : Fin 22) : x j ∈ M := by
      have h : q (x j) ∈ S.map q :=
        qspan (Submodule.subset_span (Set.mem_range_self (f := q ∘ x) j))
      obtain ⟨s,hs,eq⟩ := h
      have diff : x j - s ∈ T := by
        rw [← T.ker_mkQ, LinearMap.mem_ker, map_sub]
        exact sub_eq_zero.mpr eq.symm
      exact Submodule.mem_sup.mpr ⟨s,hs,x j-s,diff,by abel⟩
    let bank := G ∪ {m | m ∈ M ∧ ∃ j y, m = P (l j) y}
    have all : L ≤ Submodule.span ℚ bank := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply Submodule.subset_span
      by_cases hj : j ∈ J
      · exact Or.inl (subG j hj)
      · obtain ⟨i,hi⟩ := d.surjective ⟨j,Finset.mem_compl.mpr hj⟩
        exact Or.inr ⟨inM j,i,v j,by simp [l,hi,x]⟩
    have subS : S ≤ L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span (Set.mem_range_self (f := x) (e i).val)
    exact ⟨a,b,l,le_trans (sup_le subS le) all⟩
  · -- Extract at most 22 products and pad to exactly 22 positions.
    rintro ⟨a,b,l,cover⟩
    let G := Set.range fun i => P (a i) (b i)
    let S := Submodule.span ℚ G
    let M := S ⊔ T
    let bank := G ∪ {m | m ∈ M ∧ ∃ j y, m = P (l j) y}
    let L := Submodule.span ℚ bank
    have eq : L = M := by
      refine le_antisymm (Submodule.span_le.mpr ?_) cover
      intro y hy
      rcases hy with hy | hy
      · exact (show S ≤ M from le_sup_left) (Submodule.subset_span hy)
      · exact hy.1
    have small : Module.finrank ℚ L ≤ 22 := by
      have s : Module.finrank ℚ S ≤ 13 := finrank_range_le_card (fun i => P (a i) (b i))
      have total := Submodule.finrank_sup_add_finrank_inf_eq S T
      rw [eq]
      change Module.finrank ℚ ↥(S ⊔ T) ≤ 22
      omega
    obtain ⟨f,hf,sp,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ bank
    let y : Fin 22 → V := fun i =>
      if h : i.val < Module.finrank ℚ L then f ⟨i.val,h⟩ else P (a 0) (b 0)
    have rep (i : Fin 22) : ∃ p q, P p q = y i := by
      dsimp [y]
      split
      · next h =>
          rcases hf ⟨i.val,h⟩ with ⟨j,hj⟩ | ⟨_,j,v,hj⟩
          · exact ⟨a j,b j,hj⟩
          · exact ⟨l j,v,hj.symm⟩
      · exact ⟨_,_,rfl⟩
    choose u v huv using rep
    have contain : Set.range f ⊆ Set.range y := by
      rintro _ ⟨i,rfl⟩
      have h : i.val < Module.finrank ℚ L := i.isLt
      exact ⟨⟨i.val,lt_of_lt_of_le h small⟩,by simp [y,h]⟩
    refine ⟨u,v,?_⟩
    rw [show (fun i => P (u i) (v i)) = y from funext huv]
    have hTL : T ≤ L := eq.symm ▸ (show T ≤ M from le_sup_right)
    exact hTL.trans (le_trans (le_of_eq sp.symm) (Submodule.span_mono contain))


private lemma normalize_vector (x : Fin 3 × Fin 3 → ℚ) :
    ∃ (y : {z : Fin 3 × Fin 3 → ℚ // (∃ p, z p = 1) ∧ ∀ p, |z p| ≤ 1})
      (t : ℚ), x = t • y.val := by
  by_cases hx : x = 0
  · exact ⟨⟨fun _ => 1, ⟨(0,0),rfl⟩, fun _ => by simp⟩,0,by simp [hx]⟩
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  obtain ⟨k,_,bound⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|)
    Finset.univ_nonempty
  have pos := lt_of_lt_of_le (abs_pos.mpr hi) (bound i (Finset.mem_univ _))
  have hk := abs_pos.mp pos
  refine ⟨⟨fun j => x j / x k, ⟨k,div_self hk⟩, fun j => ?_⟩, x k, ?_⟩
  · rw [abs_div,div_le_iff₀ pos,one_mul]
    exact bound j (Finset.mem_univ _)
  · funext j
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp

theorem OMA.solution : OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1.H1 := by
  intro T dim
  let E := Fin 3 × Fin 3
  let Dir := {x : E → ℚ // (∃ p, x p = 1) ∧ ∀ p, |x p| ≤ 1}
  let P (a b : Dir) := Matrix.vecMulVec a.val b.val
  constructor
  · rintro ⟨u,v,cover⟩
    choose a t ha using fun i => normalize_vector (u i)
    choose b s hb using fun i => normalize_vector (v i)
    have h : T ≤ Submodule.span ℚ (Set.range fun i => P (a i) (b i)) := by
      refine cover.trans (Submodule.span_le.mpr ?_)
      rintro m ⟨i,rfl⟩
      have e : Matrix.vecMulVec (u i) (v i) = (t i * s i) • P (a i) (b i) := by
        rw [ha i,hb i]
        ext j k
        simp only [Matrix.vecMulVec_apply,P,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
        ring
      change Matrix.vecMulVec (u i) (v i) ∈ Submodule.span ℚ (Set.range fun j => P (a j) (b j))
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    obtain ⟨x,y,z,good⟩ := (section_compression _ Dir Dir P T dim).mp ⟨a,b,h⟩
    refine ⟨x,y,z,good.trans (Submodule.span_mono ?_)⟩
    rintro m (hm|⟨inM,j,r,hr⟩)
    · exact Or.inl hm
    · exact Or.inr ⟨inM,j,r.val,hr⟩
  · rintro ⟨a,b,l,good⟩
    exact (section_compression _ (E → ℚ) (E → ℚ) Matrix.vecMulVec T dim).mpr
      ⟨fun i => (a i).val,fun i => (b i).val,fun i => (l i).val,good⟩
