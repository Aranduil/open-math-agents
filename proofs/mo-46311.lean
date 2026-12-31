import OMAStatements.S_mo_46311

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/870db7f363118210079d79f4c1e8d6580bbbb956/proofs/mo-46311.lean
-- Source: Michael Burge, https://mathoverflow.net/questions/46311 (question 3, unordered sums)
namespace TransfiniteElementary
open OMA.S_mo_46311 Filter Topology

private theorem series {I:Type*} (f:I→ℂ) (hf:Summable f) (z:ℂ) :
    HasSum (fun r:ℕ => coeff f r*z^r) (∏' i,(1+f i*z)) := by
  classical
  let g (s:Finset I) := ∏ i∈s,(f i*z)
  have hg : Summable g := summable_finsetProd_of_summable_norm (hf.mul_right z).norm
  have he := (Equiv.sigmaFiberEquiv (@Finset.card I)).hasSum_iff.mpr hg.hasSum
  rw [tprod_one_add hg]
  apply he.sigma
  intro r
  let P (s:{s:Finset I // s.card=r}) := ∏ i∈s.val,f i
  have hp : Summable P := (summable_finsetProd_of_summable_norm hf.norm).subtype _
  apply (hp.hasSum.mul_right (z^r)).congr_fun
  intro s
  change (∏i∈s.val,(f i*z))=(∏i∈s.val,f i)*z^r
  simp [Finset.prod_mul_distrib,s.property]

private theorem zero_coeff {I:Type*} (k:ℕ) : coeff (fun _:I => 0) (k+1)=0 := by
  have h (s : {s : Finset I // s.card = k+1}) : (∏ _ ∈ s.val, (0:ℂ)) = 0 := by
    rw [Finset.prod_const, s.property, zero_pow (Nat.succ_ne_zero _)]
  simp only [coeff, h, tsum_zero]

private theorem first (a:ℕ→ℂ) (k:ℕ) : block a (0,k)=a k := by simp [block,portion]
private theorem next (a:ℕ→ℂ) (b k:ℕ) : block a (b+1,k)=coeff (portion a b) (k+1) := by
  simp [block,portion]

private theorem stable (a:ℕ→ℂ) (b:ℕ) (i:Ix) :
    portion a b i=if i.1≤b then block a i else 0 := by
  induction b with
  | zero =>
    by_cases h : i.1 = 0 <;> simp [portion, block, h]
  | succ b ih =>
    by_cases h : i.1 = b+1
    · rw [if_pos (le_of_eq h), block, h]
    · simp only [portion, if_neg h, ih, show (i.1 ≤ b+1) ↔ (i.1 ≤ b) by omega]

private theorem row {b:ℕ} (a:ℕ→ℂ) (h:Summable a) :
    Summable (fun i:Ix => if i.1=b then a i.2 else 0) := by
  let f (i:Ix) := if i.1=b then a i.2 else 0
  apply ((Prod.mk_right_injective b).summable_iff (f:=f) ?_).mp
  · simpa [f,Function.comp_def] using h
  · rintro ⟨j,k⟩ hj
    have ne : j≠b := by rintro rfl; exact hj ⟨k,rfl⟩
    simp [f,ne]

private theorem blocks_summable (a:ℕ→ℂ) (h:Summable a) (b:ℕ) : Summable (portion a b) := by
  induction b with
  | zero => exact row a h
  | succ b ih =>
    have hs : Summable (coeff (portion a b)) := by simpa using (series _ ih 1).summable
    have hnext : Summable (fun k:ℕ => coeff (portion a b) (k+1)) :=
      hs.comp_injective (fun _ _ h => by omega)
    apply (ih.add (row (b:=b+1) _ hnext)).congr
    intro i
    by_cases hh:i.1=b+1
    · have hz : portion a b i = 0 := by rw [stable, if_neg (by omega)]
      simp [portion,hh,hz]
    · simp [portion,hh]

private theorem vanish {a:ℕ→ℂ} (ha:Summable (block a)) (r:ℕ) :
    coeff (block a) (r+1)=0 := by
  classical
  let J := {s:Finset Ix // s.card=r+1}
  let g (s:J) := ∏i∈s.val,block a i
  let h (b:ℕ) (s:J) := ∏i∈s.val,portion a b i
  have sg : Summable (fun s:J => ‖g s‖) := ((summable_finsetProd_of_summable_norm ha.norm).subtype _).norm
  have point (s:J) : Tendsto (fun b => h b s) atTop (𝓝 (g s)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (s.val.sup Prod.fst)] with b hb
    apply Finset.prod_congr rfl
    intro i hi
    rw [stable,if_pos ((Finset.le_sup (f:=Prod.fst) hi).trans hb)]
  have dom (b:ℕ) (s:J) : ‖h b s‖≤‖g s‖ := by
    dsimp [h,g]; rw [norm_prod,norm_prod]
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro i _
    rw [stable]; split <;> simp
  have lim : Tendsto (fun b => coeff (portion a b) (r+1)) atTop (𝓝 (coeff (block a) (r+1))) :=
    tendsto_tsum_of_dominated_convergence sg point (Eventually.of_forall dom)
  have ss : Summable (fun b:ℕ => block a (b+1,r)) := ha.comp_injective
    (fun _ _ h => Nat.succ.inj (congrArg Prod.fst h))
  apply tendsto_nhds_unique lim
  simpa only [next] using ss.tendsto_atTop_zero

private theorem all_zero {a:ℕ→ℂ} (ha:Summable (block a)) (k:ℕ) : a k=0 := by
  by_contra hk
  -- Every positive degree vanishes, so the product is independent of z.
  have prod (z : ℂ) : (∏' i, (1 + block a i*z)) = coeff (block a) 0 := by
    rw [← (series _ ha z).tsum_eq, tsum_eq_single 0]
    · simp
    · rintro (_ | r) h
      · exact (h rfl).elim
      · simp [vanish ha]
  -- Its value at zero is one, but the factor from (0,k) has a root.
  let z := -(a k)⁻¹
  have hz : (∏' i, (1 + block a i*z)) = 0 := by
    apply tprod_of_exists_eq_zero
    exact ⟨(0,k), by simp [first,z,hk]⟩
  have hp := (prod 0).trans (prod z).symm
  rw [hz] at hp
  simp at hp

end TransfiniteElementary

open OMA.S_mo_46311 TransfiniteElementary in
theorem OMA.solution : type_of% @OMA.S_mo_46311.main := by
  refine ⟨fun _ f hf z => series f hf z,fun _ r => zero_coeff r,?_⟩
  intro a
  refine ⟨first a,stable a,next a,blocks_summable a,fun h k => all_zero h k,?_⟩
  intro h
  have all (b:ℕ) : portion a b=0 := by
    induction b with
    | zero => funext i; simp [portion,h]
    | succ b ih =>
      funext i; simp [portion,ih,show (0:Ix→ℂ)=(fun _ => 0) by rfl,zero_coeff]
  apply (summable_zero (β:=Ix) (α:=ℂ)).congr
  intro i
  simp [block,all]
