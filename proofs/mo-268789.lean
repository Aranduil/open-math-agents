import OMAStatements.S_mo_268789
import Mathlib

/-!
# Signed ranks for codimension-two affine evaluation spaces

A planar Gale transform has two equations. Choose the first coordinate
generically, so only zero columns have vanishing first coordinate. Divide
each remaining second coordinate by its first to get a slope. A face then
requires a signed vector on its complement of total mass and moment zero.
The existence of such a vector depends just on the signs and slope comparisons.
Conversely, a balance on the full label set makes the constant function a
member of the kernel. Projecting off that function recovers the d coordinates.
-/

section
open OMA.S_mo_268789 Finset Module

namespace SignedRanks
section
variable {ι : Type} [Fintype ι] {P M : Finset ι} {w : ι → ℝ}

def signs (P M : Finset ι) (w : ι → ℝ) : Prop :=
  ∀ i, (0 < w i ↔ i ∈ P) ∧ (w i < 0 ↔ i ∈ M)

def balanced (P M : Finset ι) (r : ι → ℝ) : Prop :=
  ∃ w, signs P M w ∧ ∑ i, w i = 0 ∧ ∑ i, w i * r i = 0

lemma no_crossing (hw : signs P M w) (hs : ∑ i, w i = 0)
    (r : ι → ℝ) (hm : ∑ i, w i * r i = 0)
    (h : ∃ i ∈ P, ∃ j ∈ M, r j < r i) : ∃ i ∈ P, ∃ j ∈ M, r i < r j := by
  obtain ⟨i,hi,j,hj,lt⟩ := h
  by_contra! h
  obtain ⟨k,hk,top⟩ := M.exists_max_image r ⟨j,hj⟩
  have nonneg (u : ι) (_ : u ∈ univ) : 0 ≤ w u * (r u - r k) := by
    rcases lt_trichotomy (w u) 0 with hn | he | hp
    · exact mul_nonneg_of_nonpos_of_nonpos hn.le (sub_nonpos.2 (top _ ((hw u).2.1 hn)))
    · simp [he]
    · exact mul_nonneg hp.le (sub_nonneg.2 (h u ((hw u).1.1 hp) k hk))
  have z := (sum_eq_zero_iff_of_nonneg nonneg).1 (by simp [mul_sub,← sum_mul,hs,hm])
  have e (u : ι) (hu : w u ≠ 0) : r u = r k :=
    sub_eq_zero.1 ((mul_eq_zero.1 (z u (mem_univ _))).resolve_left hu)
  exact lt.ne ((e j ((hw j).2.2 hj).ne).trans (e i ((hw i).1.2 hi).ne').symm)

lemma balanced_test {r : ι → ℝ} (h : balanced P M r) : test P M r := by
  obtain ⟨w,hw,hs,hm⟩ := h
  refine ⟨⟨fun ⟨i,hi⟩ => ?_,fun ⟨i,hi⟩ => ?_⟩,fun h => ?_,no_crossing hw hs r hm⟩
  · obtain ⟨j,-,hj⟩ := exists_pos_of_sum_zero_of_exists_nonzero (-w) (by simp [hs])
      ⟨i,mem_univ _,neg_ne_zero.2 ((hw i).1.2 hi).ne'⟩
    exact ⟨j,(hw j).2.1 (neg_pos.1 hj)⟩
  · obtain ⟨j,-,hj⟩ := exists_pos_of_sum_zero_of_exists_nonzero w hs ⟨i,mem_univ _,((hw i).2.2 hi).ne⟩
    exact ⟨j,(hw j).1.1 hj⟩
  simpa using no_crossing hw hs (-r) (by simpa using hm) (by simpa using h)

lemma test_balanced {r : ι → ℝ} (h : test P M r) (hd : Disjoint P M) :
    balanced P M r := by
  classical
  let S (f : ι → ℝ) := ∑ a ∈ P ×ˢ M, max (f a.2 - f a.1) 0
  let c (i j : ι) : ℝ := if r i < r j then S (-r) else if r j < r i then S r else 1
  have pos (i) (hi : i ∈ P) (j) (hj : j ∈ M) : 0 < c i j := by
    have S0 (f : ι → ℝ) : (∃ p ∈ P, ∃ q ∈ M, f p < f q) → 0 < S f := fun ⟨p,hp,q,hq,a⟩ =>
      sum_pos' (fun _ _ => le_max_right _ _)
        ⟨(p,q),mk_mem_product hp hq,lt_max_of_lt_left (sub_pos.2 a)⟩
    dsimp only [c]
    split_ifs with a b
    · exact S0 _ (by simpa using h.2.1 ⟨i,hi,j,hj,a⟩)
    · exact S0 _ (h.2.2 ⟨i,hi,j,hj,b⟩)
    · exact one_pos
  have e (i j) : c i j * r i - c i j * r j =
      S r * max (r i - r j) 0 - S (-r) * max (r j - r i) 0 := by
    rcases lt_trichotomy (r i) (r j) with a|a|a <;>
      simp [c,a,a.le,a.not_gt] <;> ring
  refine ⟨fun k => (if k ∈ P then ∑ j ∈ M, c k j else 0) - (if k ∈ M then ∑ i ∈ P, c i k else 0),
    fun k => ?_,?_,?_⟩
  · by_cases p : k ∈ P
    · have := sum_pos (pos k p) (h.1.1 ⟨k,p⟩)
      simp [p,disjoint_left.1 hd p,this,this.not_gt]
    by_cases m : k ∈ M
    · have := sum_pos (fun i hi => pos i hi k m) (h.1.2 ⟨k,m⟩)
      simp [p,m,this,this.not_gt]
    simp [p,m]
  · simp [sum_sub_distrib,sum_ite_mem,sum_comm (s := M)]
  · simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_mem,univ_inter,sum_mul]
    rw [sum_comm (s := M),← sum_sub_distrib]
    simp only [← sum_sub_distrib,e]
    simp only [sum_sub_distrib,← mul_sum,← sum_product']
    simp [S,neg_add_eq_sub,mul_comm]

end

variable {d : ℕ}

noncomputable def rankOf (r : Label d → ℝ) (i : Label d) : Label d :=
  (((univ.image r).orderIsoOfFin rfl).symm ⟨r i,mem_image_of_mem r (mem_univ i)⟩).castLE
    (card_image_le.trans (by simp))

lemma rank_lt {r : Label d → ℝ} {i j : Label d} :
    rankOf r i < rankOf r j ↔ r i < r j := by
  simp [rankOf]

lemma crit {C : Code d} {r : Label d → ℝ} (h : ∀ k l, r k < r l ↔ C.2 k < C.2 l)
    (A : Finset (Label d)) : A ∈ faces C ↔ balanced (plus C A) (minus C A) r := by
  have e : test (plus C A) (minus C A) r ↔ test (plus C A) (minus C A) C.2 := by
    simp only [test,h]
  simp only [faces,mem_filter,mem_univ,true_and,← e]
  exact ⟨fun t => test_balanced t (disjoint_filter.2 fun _ _ a b => by simp [a.2] at b),
    balanced_test⟩

def positions (C : Code d) (u : Label d → ℝ) : Prop :=
  ∀ i, (0 < u i ↔ C.1 i = 1) ∧ (u i < 0 ↔ C.1 i = 2)

lemma not_zero {C : Code d} {u : Label d → ℝ} (h : positions C u) (i : Label d) :
    u i ≠ 0 ↔ C.1 i ≠ 0 := by
  rw [show ∀ a : Fin 3, a ≠ 0 ↔ a = 1 ∨ a = 2 by decide,← (h i).1,← (h i).2]
  exact ne_iff_lt_or_gt.trans or_comm

noncomputable def equations (u r : Label d → ℝ) :
    (Label d → ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun x := (∑ i, u i * x i, ∑ i, u i * x i * r i)
  map_add' x y := by simp [mul_add,add_mul,sum_add_distrib]
  map_smul' c x := by simp [mul_sum,mul_left_comm,mul_assoc]

lemma supports {C : Code d} {u : Label d → ℝ} (h : positions C u)
    (r : Label d → ℝ) (A : Finset (Label d)) :
    (∃ x ∈ LinearMap.ker (equations u r), exposes A x) ↔
    balanced (plus C A) (minus C A) r := by
  constructor
  · rintro ⟨x,hx,hex⟩
    refine ⟨fun i => u i * x i,fun i => ?_,congrArg Prod.fst hx,congrArg Prod.snd hx⟩
    by_cases hi : i ∈ A
    · simp [plus,minus,hi,(hex i).1 hi]
    · have xi := (hex i).2 hi
      simp [plus,minus,hi,mul_neg_iff,xi,xi.not_gt,h i]
  · rintro ⟨w,hw,hs,hz⟩
    have z (i : Label d) (a : i ∈ A ∨ u i = 0) : w i = 0 := by
      have := hw i
      rcases a with a|a <;> simp [plus,minus,a,← (h i).1,← (h i).2] at this <;>
        exact le_antisymm this.1 this.2
    let x (i : Label d) := if i ∈ A then (0:ℝ) else if u i = 0 then 1 else w i / u i
    have mul (i : Label d) : u i * x i = w i := by
      dsimp [x]
      split_ifs with ha hu <;> simp [*,z i,mul_div_cancel₀]
    refine ⟨x,by simp [equations,mul,hs,hz],fun i => ⟨fun ha => if_pos ha,fun ha => ?_⟩⟩
    dsimp [x]
    split_ifs with hu
    · exact one_pos
    simp [div_pos_iff,(hw i).1,(hw i).2,plus,minus,ha,← (h i).1,← (h i).2,(Ne.symm hu).lt_or_gt]

lemma onto_criterion (u r : Label d → ℝ) :
    Function.Surjective (equations u r) ↔
    ∃ i j, u i ≠ 0 ∧ u j ≠ 0 ∧ r i ≠ r j := by
  constructor
  · intro onto
    by_contra! h
    obtain ⟨y,hy⟩ := onto (0,1)
    obtain ⟨i,hi⟩ := Function.ne_iff.1 (show u ≠ 0 from fun a => by simp [a,equations] at hy)
    have key : (equations u r y).2 = (equations u r y).1 * r i := by
      change ∑ j, u j * y j * r j = (∑ j, u j * y j) * r i
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : u j = 0 <;> simp [hj,h i j hi]
    simp [hy] at key
  · rintro ⟨i,j,hi,hj,hij⟩ ⟨x,y⟩
    have col (k : Label d) (a : ℝ) :
        equations u r (Pi.single k a) = (u k * a, u k * a * r k) := by
      simp [equations,Pi.single_apply,mul_ite,ite_mul]
    let a := (y - x * r j) / (r i - r j)
    refine ⟨Pi.single i (a / u i) + Pi.single j ((x - a) / u j),?_⟩
    rw [map_add,col,col,mul_div_cancel₀ _ hi,mul_div_cancel₀ _ hj]
    have ea : a * (r i - r j) = y - x * r j := div_mul_cancel₀ _ (sub_ne_zero.2 hij)
    refine Prod.ext (add_sub_cancel _ _) (?_ : a * r i + (x - a) * r j = y)
    linear_combination ea

lemma planar (W : Submodule ℝ (Label d → ℝ)) (dim : finrank ℝ W = d+1) :
    ∃ u r : Label d → ℝ, LinearMap.ker (equations u r) = W ∧
      Function.Surjective (equations u r) := by
  have hd : finrank ℝ ((Label d → ℝ) ⧸ W) = finrank ℝ (ℝ × ℝ) := by
    have := W.finrank_quotient_add_finrank
    simp [dim] at this ⊢
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hd
  let L := e.toLinearMap.comp W.mkQ
  have sur : Function.Surjective L := e.surjective.comp W.mkQ_surjective
  have ker : LinearMap.ker L = W := (e.ker_comp _).trans W.ker_mkQ
  let v (i : Label d) := L fun j => if i = j then 1 else 0
  let a (i : Label d) := (v i).1
  let b (i : Label d) := (v i).2
  obtain ⟨z,hz⟩ := Finset.exists_notMem (univ.image fun i => -(a i) / b i)
  let u (i : Label d) := a i + z * b i
  have nonzero (i : Label d) (h : u i = 0) : b i = 0 := by
    by_contra hb
    refine hz (mem_image.2 ⟨i,mem_univ _,(div_eq_iff hb).2 ?_⟩)
    dsimp [u] at h
    linarith
  let r (i : Label d) := b i / u i
  have identity (x : Label d → ℝ) :
      equations u r x = ((L x).1 + z * (L x).2, (L x).2) := by
    have expansion : L x = (∑ i, a i * x i, ∑ i, b i * x i) := by
      rw [L.pi_apply_eq_sum_univ x]
      apply Prod.ext <;> simp [a,b,v,Prod.fst_sum,Prod.snd_sum,mul_comm]
    simp only [expansion,mul_sum,← sum_add_distrib]
    refine congr_arg₂ Prod.mk (sum_congr rfl fun i _ => by dsimp [u]; ring) (sum_congr rfl fun i _ => ?_)
    by_cases h : u i = 0
    · simp [h,nonzero _ h]
    · rw [mul_right_comm,mul_div_cancel₀ _ h]
  refine ⟨u,r,?_,?_⟩
  · rw [← ker]
    ext x
    simp only [LinearMap.mem_ker,identity,Prod.ext_iff]
    exact and_congr_left fun k => by simp [k]
  · rintro ⟨s,t⟩
    obtain ⟨x,hx⟩ := sur (s - z*t,t)
    exact ⟨x,by simp [identity,hx]⟩

/-- If the rows of allowable evaluations form a space of dimension d+1
containing the constants, read off d coordinates after subtracting the
value at label zero. This realizes the same face family with actual points. -/
lemma points_of_space (W : Submodule ℝ (Label d → ℝ))
    (dim : finrank ℝ W = d+1) (unit : (fun _ : Label d => (1 : ℝ)) ∈ W) :
    ∃ p : Points d, Function.Injective (evalForm p) ∧
      ∀ x : Label d → ℝ, x ∈ W ↔ ∃ a, evalForm p a = x := by
  let L : W →ₗ[ℝ] ℝ := (LinearMap.proj (0 : Label d)).comp W.subtype
  have dk : finrank ℝ (Fin d → ℝ) = finrank ℝ (LinearMap.ker L) := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero (f := L)
      fun h => one_ne_zero (LinearMap.congr_fun h ⟨_,unit⟩)
    rw [finrank_fin_fun]; omega
  have : Module.Free ℝ (LinearMap.ker L) := Module.Free.of_divisionRing ℝ (LinearMap.ker L)
  let e := LinearEquiv.ofFinrankEq _ _ dk
  let g := W.subtype.comp ((LinearMap.ker L).subtype.comp e.toLinearMap)
  let p : Points d := fun i => (LinearMap.proj i).comp g
  have atZero (a) : evalForm p a 0 = a.1 := add_eq_left.2 (e a.2).property
  refine ⟨p,fun x y h => ?_,fun x => ⟨fun hx => ?_,?_⟩⟩
  · have eq : x.1 = y.1 := by rw [← atZero x,← atZero y,h]
    refine Prod.ext eq (e.injective (Subtype.ext (Subtype.ext (funext fun i => ?_))))
    exact add_left_cancel (a := x.1) ((congrFun h i).trans (congrArg (· + g y.2 i) eq).symm)
  · obtain ⟨z,hz⟩ := e.surjective ⟨⟨_,W.sub_mem hx (W.smul_mem (x 0) unit)⟩,by simp [L]⟩
    refine ⟨(x 0,z),funext fun i => ?_⟩
    have he : g z i = x i - x 0 * 1 := congrArg (fun r : LinearMap.ker L => r.val.val i) hz
    change x 0 + g z i = x i
    linear_combination he
  · rintro ⟨a,rfl⟩
    convert W.add_mem (W.smul_mem a.1 unit) (e a.2).val.property using 1
    ext
    simp [evalForm,p,g]

/-- Encode a real configuration by ordering the slopes of the planar transform. -/
lemma encode {F : Family d} (hf : polytope F) : F ∈ catalogue d := by
  classical
  obtain ⟨vertices,p,inj,hface⟩ := hf
  let E : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (Label d → ℝ) := LinearMap.pi fun i => LinearMap.id.coprod (p i)
  obtain ⟨u,r,hker,onto⟩ := planar (LinearMap.range E) (by
    rw [LinearMap.finrank_range_of_inj (f := E) inj]
    simp [add_comm])
  let C : Code d := (fun i => if 0 < u i then 1 else if u i < 0 then 2 else 0, rankOf r)
  have h : positions C u := fun i => by
    rcases lt_trichotomy (u i) 0 with a|a|a <;> simp [C,a,a.not_gt]
  have eq : faces C = F := by
    ext A
    rw [crit (C := C) (r := r) (fun _ _ => rank_lt.symm),hface,← supports h r A,hker]
    exact Set.exists_range_iff
  refine mem_image.2 ⟨C,mem_filter.2 ⟨mem_univ _,?_⟩,eq⟩
  rw [valid,eq]
  obtain ⟨i,j,hi,hj,hneq⟩ := (onto_criterion u r).1 onto
  exact ⟨⟨i,j,(not_zero h i).1 hi,(not_zero h j).1 hj,
    ne_iff_lt_or_gt.2 (hneq.lt_or_gt.imp rank_lt.2 rank_lt.2)⟩,
    (hface ∅).2 ⟨(1,0),by simp [exposes,evalForm]⟩,vertices⟩

/-- A valid code transforms back into a full-dimensional configuration with
exactly its prescribed faces, including arbitrary slope ties and zero columns. -/
lemma decode {F : Family d} (hF : F ∈ catalogue d) : polytope F := by
  classical
  obtain ⟨C,hC,rfl⟩ := mem_image.1 hF
  obtain ⟨⟨i,j,hi,hj,diff⟩,full,vertices⟩ := (mem_filter.1 hC).2
  let r (k : Label d) : ℝ := (C.2 k).val
  have compare (k l) : r k < r l ↔ C.2 k < C.2 l := Nat.cast_lt
  obtain ⟨u,hu,hs,hz⟩ := (crit compare ∅).1 full
  have h : positions C u := fun k => by simpa [plus,minus] using hu k
  have onto : Function.Surjective (equations u r) :=
    (onto_criterion u r).2 ⟨i,j,(not_zero h i).2 hi,(not_zero h j).2 hj,
      ne_iff_lt_or_gt.2 (diff.lt_or_gt.imp (compare _ _).2 (compare _ _).2)⟩
  obtain ⟨p,inj,mem⟩ := points_of_space (LinearMap.ker (equations u r)) (d := d) (by
    have := (equations u r).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 onto] at this
    simp at this
    omega) (by simp [equations,hs,hz])
  refine ⟨vertices,p,inj,fun A => ?_⟩
  rw [crit compare,← supports h r A]
  simp only [mem,exists_exists_eq_and]

end SignedRanks

theorem OMA.solution : type_of% @OMA.S_mo_268789.main := by
  classical
  intro d
  have h (F : Family d) : polytope F ↔ F ∈ catalogue d :=
    ⟨SignedRanks.encode,SignedRanks.decode⟩
  exact ⟨h,by simp [h],by simp [h,countSimplicial,← coe_filter]⟩
end
