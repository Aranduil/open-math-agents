import OMAReductions.R_mo_504306_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-!
有理点列的对数微分。把一个对数微分基的指定列替换为任一坐标的对数微分，
行列式就是同一导子在该坐标上的对数导数。逐素数选择一列来控制公分母。
有限素位的换算及子域生成元的论证参考 erdos-52-lean 的 PrimePlace.lean 和 GenericField.lean。
-/
open Finset Filter OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Arith ArithmeticJacobian
open scoped Classical
noncomputable section
namespace SmallTangent

lemma ratNorm (w : FinPlace ℚ) (r : ℚ) :
    w.abv r = (padicNorm w.resPrime.val r : ℝ) := by
  let p := w.resPrime.val
  let _ : Fact p.Prime := ⟨w.resPrime.property⟩
  by_cases h : r = 0
  · simp [h]
  let z : PPlace ℚ p := ⟨w,rfl⟩
  have he : w.abv r = ‖(r : ℚ_[p])‖ := by
    simpa only [Rat.cast_id] using z.abv_ratCast r
  rw [he,Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast h),Padic.valuation_ratCast,
    padicNorm.eq_zpow_of_nonzero h, Rat.cast_zpow, Rat.cast_natCast]

lemma intUnit (w : FinPlace ℚ) (z : ℤ) :
    w.abv z = 1 ↔ ¬(w.resPrime.val : ℤ) ∣ z := by
  let _ : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  rw [ratNorm, ← padicNorm.int_eq_one_iff (p := w.resPrime.val)]
  norm_cast

lemma intLog (w : FinPlace ℚ) (z : ℤ) (hz : z ≠ 0) :
    Real.log (w.abv z) ≤ if (w.resPrime.val : ℤ) ∣ z then -Real.log w.resPrime.val else 0 := by
  let _ : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  split
  next h =>
    rw [← Real.log_inv]
    apply Real.log_le_log (w.abv.pos (by exact_mod_cast hz))
    rw [ratNorm]
    have hu := (padicNorm.dvd_iff_norm_le (p := w.resPrime.val) (n := 1) (z := z)).mp
      (by simpa using h)
    simp only [Nat.cast_one, zpow_neg, zpow_one] at hu
    simpa only [Rat.cast_inv, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hu
  next h => rw [(intUnit w _).mpr h, Real.log_one]

variable {I A : Type} [Fintype A] [Nonempty A]

def costExp (p : ℕ) (x : ℤ) (r : ℚ) : ℕ :=
  (-padicValRat p r - if (p : ℤ) ∣ x then 1 else 0).toNat

lemma clearOne {p N d : ℕ} (hp : p.Prime) (hN : p^d ∣ N)
    {x : ℤ} {r : ℚ} (hr : r ≠ 0) (hd : costExp p x r ≤ d) :
    padicNorm p ((N : ℚ) * r) ≤ if (p : ℤ) ∣ x then (p : ℚ) else 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hv := (padicNorm.dvd_iff_norm_le (p := p) (n := d) (z := N)).mp (by exact_mod_cast hN)
  rw [Int.cast_natCast] at hv
  have ht := mul_le_mul_of_nonneg_right hv (padicNorm.nonneg (p := p) r)
  rw [← padicNorm.mul, padicNorm.eq_zpow_of_nonzero (p := p) hr,
      ← zpow_add₀ (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0)] at ht
  apply ht.trans
  have h1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_le
  unfold costExp at hd
  split
  next h =>
    rw [if_pos h] at hd
    exact (zpow_le_zpow_right₀ h1 (show -(d : ℤ) + -padicValRat p r ≤ 1 by omega)).trans_eq
      (zpow_one _)
  next h =>
    rw [if_neg h] at hd
    exact (zpow_le_zpow_right₀ h1 (show -(d : ℤ) + -padicValRat p r ≤ 0 by omega)).trans_eq
      (zpow_zero _)

def fee (w : FinPlace ℚ) (y : I → ℤ) :=
  penalty (.fin w) (fun j => (y j : ℚ))

lemma fee_le (w : FinPlace ℚ) (y : I → ℤ) :
    fee w y ≤ Real.log w.resPrime.val := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ w.resPrime.val by exact_mod_cast w.resPrime.property.one_le)
  unfold fee penalty
  split
  · exact hl
  · exact div_le_self hl (by exact_mod_cast w.e_pos)

lemma noFee (w : FinPlace ℚ) (y : I → ℤ) (h : ∀ j, ¬ (w.resPrime.val : ℤ) ∣ y j) :
    fee w y = 0 :=
  if_pos (fun i => (intUnit w _).mpr (h i))

def exponent (w : FinPlace ℚ) (x : A → ℤ) (r : A → ℚ) :=
  univ.sup fun i => costExp w.resPrime.val (x i) (r i)

set_option maxHeartbeats 800000 in
lemma pick (w : FinPlace ℚ) (x : A → ℤ) (r : A → ℚ) (y : A → I → ℤ)
    (hr : ∀ a, r a ≠ 0) (a₀ : A) (h₀ : r a₀ = 1)
    (M : ℤ) (hm : M ≠ 0) (hy : ∀ a j, y a j ∣ M ∨ y a j = x a)
    (hz : ∀ j, y a₀ j ∣ M) :
    ∃ a, (exponent w x r : ℝ) * Real.log w.resPrime.val + Real.log (w.abv M) ≤
      Real.log (w.abv (r a)) - fee w (y a) := by
  let _ : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  have hM := intLog w M hm
  have hL := Real.log_nonneg (show (1:ℝ) ≤ w.resPrime.val by exact_mod_cast w.resPrime.property.one_le)
  by_cases he : exponent w x r = 0
  · refine ⟨a₀, ?_⟩
    rw [he, Nat.cast_zero, zero_mul, zero_add, h₀, map_one, Real.log_one]
    split at hM
    · linarith only [hM, fee_le w (y a₀)]
    next h =>
      rw [noFee _ _ (fun j d => h (d.trans (hz j))), sub_zero]
      exact hM
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup univ univ_nonempty
    (fun a => costExp w.resPrime.val (x a) (r a))
  change exponent w x r = _ at ha
  refine ⟨a, ?_⟩
  have he' : (exponent w x r : ℝ) =
      -(padicValRat w.resPrime.val (r a) : ℝ) -
      if (w.resPrime.val : ℤ) ∣ x a then 1 else 0 := by
    rw [ha] at he ⊢
    unfold costExp at *
    split <;> rename_i hh <;> simp only [hh, if_true, if_false] at he ⊢ <;>
      rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)] <;> push_cast <;> rfl
  rw [ratNorm w (r a), padicNorm.eq_zpow_of_nonzero (hr a), Rat.cast_zpow, Rat.cast_natCast,
    Real.log_zpow, Int.cast_neg, he', sub_mul]
  by_cases h : (w.resPrime.val : ℤ) ∣ x a
  · rw [if_pos h, one_mul]
    split at hM <;> linarith only [hM,hL,fee_le w (y a)]
  rw [if_neg h, zero_mul]
  split at hM
  · linarith only [hM,fee_le w (y a)]
  next h' =>
    have hu (j : I) : ¬(w.resPrime.val : ℤ) ∣ y a j := by
      intro d
      rcases hy a j with e | e
      · exact h' (d.trans e)
      · exact h (e ▸ d)
    rw [noFee _ _ hu]
    linarith only [hM]

open NumberField

lemma splitSum (g : Place ℚ → ℝ) (S : Finset (FinPlace ℚ))
    (h : ∀ w, w ∉ S → g (.fin w) = 0) :
    ∑ᶠ v, g v = g (.inf default) + ∑ w ∈ S, g (.fin w) := by
  have hs : Function.support (fun w => g (.fin w)) ⊆ ↑S :=
    fun w hw => by_contra (fun hn => hw (h w hn))
  have hg : Function.HasFiniteSupport g := by
    change {v | g v ≠ 0}.Finite
    exact eventually_cofinite.mp (Place.eventually_iff_fin.mpr
      (eventually_cofinite.mpr (S.finite_toSet.subset hs) : ∀ᶠ w in cofinite, g (.fin w) = 0))
  rw [Place.finsum_split hg, Fintype.sum_unique, finsum_eq_sum_of_support_subset _ hs]

lemma realInf (r : ℚ) : (Place.inf (default : InfinitePlace ℚ)).abv r = |(r : ℝ)| := by
  rw [← Real.norm_eq_abs, Rat.norm_cast_real]
  simpa only [Rat.cast_id] using! (default : InfinitePlace ℚ).map_ratCast r

set_option maxHeartbeats 1600000 in
lemma denominators (x : A → ℤ) (r : A → ℚ) (y : A → I → ℤ)
    (hr : ∀ a, r a ≠ 0) (a₀ : A) (h₀ : r a₀ = 1)
    (M : ℤ) (hm : M ≠ 0) (hy : ∀ a j, y a j ∣ M ∨ y a j = x a)
    (hz : ∀ j, y a₀ j ∣ M) (B : ℕ) (hB : 0 < B)
    (hu : ∀ f : Place ℚ → A, ∑ᶠ v, (Real.log (v.abv (r (f v))) -
       penalty v (fun j => (y (f v) j : ℚ))) ≤ Real.log B) :
    ∃ N : ℕ, 0 < N ∧ (∀ a, |(N : ℝ) * (r a : ℝ)| ≤ (B : ℝ) * |(M : ℝ)|) ∧
      ∀ a p, Nat.Prime p → padicNorm p ((N : ℚ) * r a) ≤ if (p : ℤ) ∣ x a then (p : ℚ) else 1 := by
  have good : ∀ᶠ w : FinPlace ℚ in cofinite, w.abv M = 1 ∧ ∀ a, w.abv (r a) = 1 :=
    (Place.eventually_iff_fin.mp (Place.eventually_one
      (show (M : ℚ) ≠ 0 by exact_mod_cast hm))).and
      (Filter.eventually_all.mpr fun a => Place.eventually_iff_fin.mp (Place.eventually_one (hr a)))
  let S := (eventually_cofinite.mp good).toFinset
  have out (w) (hw : w ∉ S) : w.abv M = 1 ∧ ∀ a, w.abv (r a) = 1 :=
    by_contra fun hn => hw ((eventually_cofinite.mp good).mem_toFinset.mpr hn)
  let N := ∏ w ∈ S, w.resPrime.val ^ exponent w x r
  have hN : 0 < N := prod_pos fun w _ => pow_pos w.resPrime.property.pos _
  refine ⟨N, hN, ?_, ?_⟩
  · intro a
    choose best hbest using fun w => pick w x r y hr a₀ h₀ M hm hy hz
    let f : Place ℚ → A
      | .inf _ => a
      | .fin w => if w ∈ S then best w else a₀
    let g := fun v : Place ℚ => Real.log (v.abv (r (f v))) -
       penalty v (fun j => (y (f v) j : ℚ))
    have hfin (w : FinPlace ℚ) : g (.fin w) =
        Real.log (w.abv (r (f (.fin w)))) - fee w (y (f (.fin w))) := rfl
    have hout (w) (hw : w ∉ S) : g (.fin w) = 0 := by
      rw [hfin, show f (.fin w) = a₀ from if_neg hw, h₀, map_one, Real.log_one,
        noFee _ _ (fun j hd => (intUnit w M).mp (out w hw).1 (hd.trans (hz j))), sub_zero]
    have hinf : g (.inf default) = Real.log |(r a : ℝ)| := by
      simp only [g,f,realInf,penalty,step,ite_self,sub_zero]
    have hu' : ∑ᶠ v, g v ≤ Real.log B := hu f
    rw [splitSum _ _ hout, hinf] at hu'
    have hm' : ∑ᶠ v : Place ℚ, Real.log (v.abv M) = 0 := by
      simpa only [Place.rat_weight,one_mul] using Place.product_formula (M : ℚ)
    rw [splitSum _ S (fun w hw => by rw [Place.abv_fin, (out w hw).1, Real.log_one]),
        realInf,Rat.cast_intCast] at hm'
    have hl : (∑ w ∈ S, ((exponent w x r : ℝ) * Real.log w.resPrime.val +
         Real.log (w.abv M))) ≤ ∑ w ∈ S, g (.fin w) := by
      apply sum_le_sum
      intro w hw
      rw [hfin,show f (.fin w) = best w from if_pos hw]
      exact hbest w
    rw [sum_add_distrib] at hl
    have hs : Real.log N = ∑ w ∈ S, (exponent w x r : ℝ) * Real.log w.resPrime.val := by
      unfold N
      rw [Nat.cast_prod, Real.log_prod (fun w _ => by exact_mod_cast
        (pow_ne_zero (exponent w x r) w.resPrime.property.ne_zero))]
      simp only [Nat.cast_pow, Real.log_pow]
    rw [← hs] at hl
    have hn : (N : ℝ) ≠ 0 := by positivity
    have ha : (r a : ℝ) ≠ 0 := by exact_mod_cast hr a
    have hm0 : (M : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [abs_mul, abs_of_pos (show 0 < (N : ℝ) by positivity)]
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul hn (abs_ne_zero.mpr ha),
      Real.log_mul (by positivity) (abs_ne_zero.mpr hm0)]
    simp only [Place.abv_fin] at hm'
    linarith only [hl,hu',hm']
  · intro a p hp
    let _ : Fact p.Prime := ⟨hp⟩
    let w := (Classical.arbitrary (PPlace ℚ p)).val
    have hw : w.resPrime.val = p := (Classical.arbitrary (PPlace ℚ p)).property
    by_cases hs : w ∈ S
    · apply clearOne hp (d := exponent w x r) _ (hr a)
      · rw [← hw]
        exact le_sup (f := fun i => costExp w.resPrime.val (x i) (r i)) (mem_univ a)
      · rw [← hw]
        exact dvd_prod_of_mem _ hs
    have he := (out w hs).2 a
    rw [ratNorm, hw] at he
    norm_cast at he
    rw [padicNorm.mul, he, mul_one]
    apply (padicNorm.of_nat _).trans
    split
    · exact_mod_cast hp.one_le
    · exact le_rfl

open IntermediateField OAI.NumberTheory.Transcendence.Fields Polynomial
abbrev U := Ultrafilter.of (atTop : Filter ℕ)
abbrev World := Ultrafield U (fun _ => ℚ)
def project : (ℕ → ℚ) →ₐ[ℚ] World :=
  (Ultrafield.mk (u := U) (F := fun _ => ℚ)).toRatAlgHom

lemma null {x : ℕ → ℚ} : project x = 0 ↔ ∀ᶠ m in U, x m = 0 :=
  Ultrafield.mk_eq_zero

lemma escape {x : ℕ → ℤ} (ha : IsAlgebraic ℚ (project fun m => (x m : ℚ))) :
    ∃ C : ℕ, ∀ᶠ m in U, (x m).natAbs ≤ C := by
  obtain ⟨p,hp,h⟩ := ha
  rw [aeval_algHom_apply, null] at h
  let S := p.roots.toFinset
  refine ⟨S.sup (fun q => q.num.natAbs), ?_⟩
  filter_upwards [h] with m hm
  rw [aeval_fn_apply] at hm
  change p.eval (x m : ℚ) = 0 at hm
  have hs : (x m : ℚ) ∈ S := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hm)
  simpa using le_sup (f := fun q : ℚ => q.num.natAbs) hs

variable {n : ℕ} {J : Type} [Fintype J]
abbrev Idx (n : ℕ) (J : Type) := Fin n ⊕ J
def row {R : Type} [CommRing R] (a : J → Fin n → ℤ) (x : Idx n J → R) (j : J) :=
  (∑ i, x (.inl i) * (a j i : R)) - x (.inr j)

lemma projectRow (x : Idx n J → ℕ → ℚ) (a : J → Fin n → ℤ) (j : J) :
    project (fun m => row a (fun i => x i m) j) = row a (fun i => project (x i)) j := by
  have he : (fun m => row a (fun i => x i m) j) = row a x j := by
    funext m
    simp [row,Finset.sum_apply]
  rw [he]
  simp only [row,map_sub,map_sum,map_mul,map_intCast]

lemma generators {T : Type} (x : T → World) :
    let K := adjoin ℚ (Set.range x)
    let y : T → K := fun j => ⟨x j,subset_adjoin _ _ (Set.mem_range_self j)⟩
    adjoin ℚ (Set.range y) = ⊤ := by
  intro K y
  let _ : Algebra ℚ K := K.algebra'
  have h : IntermediateField.map K.val (adjoin ℚ (Set.range y)) = K := by
    rw [adjoin_map,← Set.range_comp]
    rfl
  apply eq_top_iff.mpr
  intro a _
  have ha : K.val a ∈ IntermediateField.map K.val (adjoin ℚ (Set.range y)) := by
    rw [h]
    exact a.property
  obtain ⟨b,hb,he⟩ := ha
  exact K.val.injective he ▸ hb

variable {K : Type} [Field K] [CharZero K]

lemma leftGen (a : J → Fin n → ℤ) (b : J → ℤ) (X : Idx n J → K)
    (he : ∀ j, row a X j = b j) (ht : adjoin ℚ (Set.range X) = ⊤) :
    adjoin ℚ (Set.range (fun i => X (.inl i))) = ⊤ := by
  apply eq_top_iff.mpr
  rw [← ht, adjoin_le_iff]
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl i => exact subset_adjoin _ _ (Set.mem_range_self i)
  | inr j =>
    rw [show X (.inr j) = (∑ i, X (.inl i) * (a j i : K)) - b j from
      (by rw [← he j]; unfold row; abel)]
    exact sub_mem (sum_mem fun i _ => mul_mem (subset_adjoin _ _ (Set.mem_range_self i))
      (IntermediateField.intCast_mem _ _)) (IntermediateField.intCast_mem _ _)

lemma basisChoice (X : Idx n J → K)
    (ht : adjoin ℚ (Set.range (fun i => X (.inl i))) = ⊤)
    (hn : ∃ i, ¬IsAlgebraic ℚ (X i)) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (z : I → Idx n J),
      Fintype.card I ≤ n ∧ (∀ i, X (z i) ≠ 0) ∧
      ∃ e : Module.Basis I K Ω[K⁄ℚ], ∀ i, e i = dlog ℚ (X (z i)) := by
  let f : Fin n → K := fun i => X (.inl i)
  obtain ⟨s,hs,hi,hg⟩ := exists_basis_subset ℚ (Set.range f)
  letI := ((Set.finite_range f).subset hs).fintype
  have hh : (adjoin ℚ s).acl = ⊤ := by
    apply eq_top_iff.mpr
    rw [← ht, adjoin_le_iff]
    exact hg
  have hne : s.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,adjoin_empty,acl_bot] at hh
    obtain ⟨i,hi'⟩ := hn
    exact hi' (mem_algebraicClosure_iff.mp (hh.symm ▸ (show X i ∈ (⊤ : IntermediateField ℚ K) from trivial)))
  haveI : Nonempty s := hne.to_subtype
  choose k hk using fun i : s => hs i.property
  have hinj : Function.Injective k := fun i j e => Subtype.ext (by rw [← hk, ← hk, e])
  have hcard := Fintype.card_le_of_injective k hinj
  rw [Fintype.card_fin] at hcard
  have hb : IsTranscendenceBasis ℚ ((↑) : s → K) :=
    tb_iff.mpr ⟨hi,by rwa [Subtype.range_coe]⟩
  let u (i : s) := Units.mk0 (i : K)⁻¹ (inv_ne_zero (hi.ne_zero i))
  refine ⟨s, inferInstance, inferInstance, fun i => .inl (k i), hcard, ?_,
    (kaehlerBasis hb).unitsSMul u, ?_⟩
  · intro i
    change f (k i) ≠ 0
    rw [hk]
    exact hi.ne_zero i
  · intro i
    rw [Module.Basis.unitsSMul_apply, kaehlerBasis_apply]
    change _ = dlog ℚ (f (k i))
    rw [hk]
    rfl

variable [Fintype I] [DecidableEq I]

lemma detCoord (e : Module.Basis I K Ω[K⁄ℚ]) (i : I) (v : Ω[K⁄ℚ]) :
    e.det (Function.update (⇑e) i v) = e.coord i v := by
  have hm : Module.Basis.mk e.linearIndependent e.span_eq.ge = e :=
    DFunLike.ext _ _ fun j => Module.Basis.mk_apply _ _ j
  have h := e.det_smul_mk_coord_eq_det_update e.linearIndependent e.span_eq.ge i
  rw [hm,e.det_self,one_smul] at h
  exact (DFunLike.congr_fun h v).symm

lemma derivativeRow (a : J → Fin n → ℤ) (b : J → ℤ) (X : Idx n J → K)
    (he : ∀ j, row a X j = b j) (D : Derivation ℚ K K) (j : J) :
    row a (fun i => D (X i)) j = 0 := by
  have h := congrArg D (he j)
  simpa [row,map_sub,map_sum,D.leibniz,smul_eq_mul,mul_comm] using h

def Enough (a : J → Fin n → ℤ) (x : Idx n J → ℤ) (B : ℕ) : Prop :=
  ∃ v : Idx n J → ℤ, v ≠ 0 ∧ (∀ i, (v i).natAbs ≤ B ^ 5) ∧
    (∀ j, (∑ i, v (.inl i) * a j i) - v (.inr j) = 0) ∧
    ∀ (i : Idx n J) (p k : ℕ), p.Prime → p^(k+1) ∣ (x i).natAbs → p^k ∣ (v i).natAbs

lemma sizeReal {x : ℤ} {B : ℕ} : |(x : ℝ)| ≤ B ↔ x.natAbs ≤ B := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  norm_cast

set_option maxHeartbeats 1600000 in
lemma liftInts (localBound : OAI.ABC._milestoneProp_2)
    (a : J → Fin n → ℤ) (x : Idx n J → ℤ) (B : ℕ) (hb : 0 < B)
    (hx : ∀ i, (x i).natAbs ≤ B) (z : I → Idx n J) (hc : Fintype.card I ≤ 3)
    (hz : ∀ i, x (z i) ≠ 0) (i₀ : I) (r : Idx n J → ℚ)
    (hr : r (z i₀) = 1) (eqs : ∀ j, row a (fun i => r i * x i) j = 0)
    (C : Set (Idx n J)) (ha : ∀ i, i ∈ C ↔ r i ≠ 0)
    (hu : ∀ f : Place ℚ → C, ∑ᶠ v, (Real.log (v.abv (r (f v))) -
      penalty v (fun j => (x (Function.update z i₀ (f v : Idx n J) j) : ℚ))) ≤ Real.log B) :
    Enough a x B := by
  let a₀ : C := ⟨z i₀, (ha _).mpr (hr ▸ one_ne_zero)⟩
  letI : Nonempty C := ⟨a₀⟩
  let M := ∏ j, x (z j)
  have hm : M ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hz j
  have hM : |(M : ℝ)| ≤ (B : ℝ)^3 := by
    have ht : M.natAbs ≤ B^3 := by
      change Int.natAbsHom (∏ j, x (z j)) ≤ _
      rw [map_prod]
      apply (prod_le_prod' (s := univ) (f := fun j => (x (z j)).natAbs)
        (g := fun _ => B) (fun j _ => hx (z j))).trans
      rw [prod_const,card_univ]
      exact Nat.pow_le_pow_right hb hc
    simpa using sizeReal.mpr ht
  let y (b : C) (j : I) := x (Function.update z i₀ (b : Idx n J) j)
  have hd (j : I) : x (z j) ∣ M := dvd_prod_of_mem _ (mem_univ j)
  have hy (b : C) (j : I) : y b j ∣ M ∨ y b j = x b := by
    by_cases h : j = i₀
    · right; simp [y,h]
    · left; simpa [y,h] using hd j
  have hy₀ (j : I) : y a₀ j ∣ M := by simpa [y,a₀] using hd j
  obtain ⟨N,hN,arch,fin⟩ := denominators (fun b : C => x b) (fun b => r b) y
    (fun b => (ha _).mp b.property) a₀ hr M hm hy hy₀ B hb hu
  let w (i : Idx n J) : ℚ := N * (r i * (x i : ℚ))
  have hp (i) (p : ℕ) (pp : Nat.Prime p) :
      padicNorm p (w i / (x i : ℚ)) ≤ if (p : ℤ) ∣ x i then (p : ℚ) else 1 := by
    by_cases hn : x i = 0 ∨ r i = 0
    · have he : w i = 0 := by rcases hn with h|h <;> simp [w,h]
      rw [he,zero_div,padicNorm.zero]
      split <;> positivity
    push Not at hn
    unfold w
    rw [← mul_assoc, mul_div_cancel_right₀ _ (by exact_mod_cast hn.1)]
    exact fin ⟨i,(ha _).mpr hn.2⟩ p pp
  choose v hv hdiv using fun i => localBound (x i) (w i) (fun h => by simp [w,h]) (hp i)
  refine ⟨v, ?_, ?_, ?_, hdiv⟩
  · intro h
    have e := hv (z i₀)
    rw [h, Pi.zero_apply, Int.cast_zero] at e
    exact (show w (z i₀) ≠ 0 by
      simpa [w,hr] using And.intro hN.ne' (hz i₀)) e.symm
  · intro i
    apply sizeReal.mp
    have e := congrArg (fun t : ℚ => (t : ℝ)) (hv i)
    simp only [Rat.cast_intCast,w,Rat.cast_mul,Rat.cast_natCast] at e
    rw [e, ← mul_assoc, abs_mul,Nat.cast_pow]
    by_cases h : r i = 0
    · simp [h]
    have upper : |(N : ℝ) * r i| ≤ B * (B : ℝ)^3 :=
      (arch ⟨i,(ha _).mpr h⟩).trans (mul_le_mul_of_nonneg_left hM (by positivity))
    exact (mul_le_mul upper (sizeReal.mpr (hx i)) (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  · intro j
    have h := congrArg (fun q : ℚ => (N : ℚ) * q) (eqs j)
    simp only [row,mul_sub,mul_sum,← mul_assoc,mul_zero] at h
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_zero,hv,w,← mul_assoc]
    exact h

lemma isEval (φ : K →ₐ[ℚ] World) (ev : K → ℕ → ℚ) (he : ∀ t, project (ev t) = φ t) :
    IsEval (F := fun _ => ℚ) U ev where
  zero := null.mp (by rw [he, map_zero])
  one := Ultrafield.mk_eq_mk.mp (show project (ev 1) = project 1 by rw [he,map_one,map_one])
  add x y := Ultrafield.mk_eq_mk.mp (show project (ev (x+y)) = project (ev x + ev y) by
    rw [he,map_add,map_add,he,he])
  mul x y := Ultrafield.mk_eq_mk.mp (show project (ev (x*y)) = project (ev x * ev y) by
    rw [he,map_mul,map_mul,he,he])

set_option maxHeartbeats 2000000 in
lemma specialize [Algebra.EssFiniteType ℚ K]
    (localBound : OAI.ABC._milestoneProp_2) (jac : BoundedDegreeJacobianBound)
    (a : J → Fin n → ℤ) (b : J → ℤ)
    (x : ℕ → Idx n J → ℤ) (B : ℕ → ℕ) (hb : ∀ m, 0 < B m)
    (hx : ∀ m i, (x m i).natAbs ≤ B m)
    (hl : Tendsto (fun m => Real.log (B m)) U atTop)
    (X : Idx n J → K) (hX : ∀ j, row a X j = b j)
    (φ : K →ₐ[ℚ] World) (ev : K → ℕ → ℚ) (he : ∀ t, project (ev t) = φ t)
    (hp : ∀ i, project (fun m => (x m i : ℚ)) = φ (X i))
    (hh : ∀ t, ∃ C, ∀ᶠ m in U, height (ev t m) ≤ C * Real.log (B m))
    (z : I → Idx n J) (hc : Fintype.card I ≤ 3) (hz : ∀ i, X (z i) ≠ 0)
    (e : Module.Basis I K Ω[K⁄ℚ]) (heq : ∀ i, e i = dlog ℚ (X (z i))) (i₀ : I) :
    ∀ᶠ m in U, Enough a (x m) (B m) := by
  let D := (e.coord i₀).compDer (KaehlerDifferential.D ℚ K)
  let R (i) := e.coord i₀ (dlog ℚ (X i))
  have hR (i) : R i * X i = D (X i) := by
    rw [mul_comm,← smul_eq_mul]
    unfold R
    rw [← map_smul,self_smul_dlog]
    rfl
  have h₀ : R (z i₀) = 1 := by
    unfold R
    rw [← heq,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same]
  let C : Set (Idx n J) := {i | R i ≠ 0}
  letI : Nonempty C := ⟨⟨z i₀,show R (z i₀) ≠ 0 by rw [h₀]; exact one_ne_zero⟩⟩
  let y (c : C) (j : I) := X (Function.update z i₀ (c : Idx n J) j)
  have hy (c : C) (j : I) : y c j ≠ 0 := by
    by_cases h : j = i₀
    · simp only [y,h,Function.update_self]
      intro hn
      exact c.property (show R c = 0 by simp [R,hn,dlog])
    · simpa [y,h] using hz j
  have hdet (c : C) : R c = e.det (fun j => dlog ℚ (y c j)) := by
    rw [show (fun j => dlog ℚ (y c j)) = Function.update (⇑e) i₀ (dlog ℚ (X c)) by
      funext j
      by_cases h : j = i₀
      · simp [h,y]
      · simp [h,y,heq]]
    exact (detCoord e i₀ _).symm
  have hu := jac (isEval φ ev he) ⟨1,fun _ => (Module.finrank_self ℚ).le⟩
    hl hh e y hy (fun c => R c) hdet (fun c => c.property) (show (0 : ℝ) < 1 by norm_num)
  have hv : ∀ᶠ m in U, ∀ i, ev (X i) m = (x m i : ℚ) :=
    Filter.eventually_all.mpr fun i => Ultrafield.mk_eq_mk.mp ((he _).trans (hp i).symm)
  have hn : ∀ᶠ m in U, ∀ j, x m (z j) ≠ 0 := by
    refine Filter.eventually_all.mpr fun j => ?_
    have h : project (fun m => (x m (z j) : ℚ)) ≠ 0 := by
      rw [hp]; exact (map_ne_zero_iff φ φ.injective).mpr (hz j)
    simpa using (Ultrafield.mk_ne_zero.mp h)
  have hC : ∀ᶠ m in U, ∀ i, i ∈ C ↔ ev (R i) m ≠ 0 := by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases h : R i = 0
    · filter_upwards [(isEval φ ev he).zero] with m h0
      simp [C,h,h0]
    · have hu' : project (ev (R i)) ≠ 0 := by rw [he]; exact (map_ne_zero_iff φ φ.injective).mpr h
      filter_upwards [Ultrafield.mk_ne_zero.mp hu'] with m hm
      exact iff_of_true h hm
  have hr : ∀ᶠ m in U, ev (R (z i₀)) m = 1 := h₀.symm ▸ (isEval φ ev he).one
  have heqs : ∀ᶠ m in U, ∀ j, row a (fun i => ev (R i) m * (x m i : ℚ)) j = 0 := by
    refine Filter.eventually_all.mpr fun j => ?_
    let w (i : Idx n J) := ev (R i) * (fun m => (x m i : ℚ))
    apply null.mp
    change project (fun m => row a (fun i => w i m) j) = 0
    rw [projectRow]
    have eq (i : Idx n J) : project (w i) = φ (D (X i)) := by
      unfold w
      rw [map_mul,he,hp,← map_mul,hR]
    simp only [eq]
    simpa only [row,map_sub,map_sum,map_mul,map_intCast,map_zero] using
      congrArg φ (derivativeRow a b X hX D j)
  filter_upwards [hu,hv,hn,hC,hr,heqs] with m hm hev hn' hc' hr' he'
  refine liftInts localBound a (x m) (B m) (hb m) (hx m) z hc hn' i₀
    (fun i => ev (R i) m) hr' he' C hc' ?_
  intro f
  simpa only [y,hev, Place.rat_weight,one_mul,Rat.numberField_discr,
    Int.cast_one,abs_one,Real.log_one,zero_div,zero_add] using hm f

set_option maxHeartbeats 2000000 in
lemma along (localBound : OAI.ABC._milestoneProp_2) (jac : BoundedDegreeJacobianBound)
    (a : J → Fin n → ℤ) (b : J → ℤ) (hn : n ≤ 3)
    (x : ℕ → Idx n J → ℤ) (B : ℕ → ℕ)
    (hx : ∀ m i, (x m i).natAbs ≤ B m)
    (hg : ∀ m, ∃ i, m < (x m i).natAbs)
    (he : ∀ m j, (∑ i, x m (.inl i) * a j i) - x m (.inr j) = b j) :
    ∀ᶠ m in U, Enough a (x m) (B m) := by
  have hB (m) : m < B m := by
    obtain ⟨i,hi⟩ := hg m
    exact hi.trans_le (hx m i)
  have hb (m) : 0 < B m := (Nat.zero_le _).trans_lt (hB m)
  have hl : Tendsto (fun m => Real.log (B m)) U atTop := by
    have ht : Tendsto B atTop atTop := tendsto_atTop_mono (fun m => (hB m).le) tendsto_id
    exact (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)).mono_left
      (Ultrafilter.of_le _)
  let Y (i : Idx n J) := project (fun m => (x m i : ℚ))
  let K := adjoin ℚ (Set.range Y)
  let X : Idx n J → K := fun i => ⟨Y i,subset_adjoin _ _ (Set.mem_range_self i)⟩
  have ht : adjoin ℚ (Set.range X) = ⊤ := generators Y
  have hfg : (⊤ : IntermediateField ℚ K).FG := by
    use univ.image X
    simpa only [coe_image,coe_univ,Set.image_univ] using ht
  let _ : Algebra.EssFiniteType ℚ K := fg_top_iff.mp hfg
  have hX (j) : row a X j = b j := by
    apply K.val.injective
    have hj := projectRow (fun i m => (x m i : ℚ)) a j
    have hw : (fun m => row a (fun i => (x m i : ℚ)) j) = (b j : ℕ → ℚ) := by
      funext m
      rw [Pi.intCast_apply]
      simp only [row]
      exact_mod_cast he m j
    rw [hw,map_intCast] at hj
    simpa only [row,map_intCast,map_sum,map_mul,map_sub] using! hj.symm
  have hn' : ∃ i, ¬IsAlgebraic ℚ (X i) := by
    by_contra! hall
    have h (i) : IsAlgebraic ℚ (Y i) := (hall i).algHom K.val
    choose C hC using fun i => escape (x := fun m => x m i) (h i)
    let L := univ.sup C
    have h1 : ∀ᶠ m in U, ∀ i, (x m i).natAbs ≤ C i := Filter.eventually_all.mpr hC
    have h2 : ∀ᶠ m in U, L ≤ m := (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
    obtain ⟨m,hm,hlm⟩ := (h1.and h2).exists
    obtain ⟨i,hi⟩ := hg m
    exact hi.not_ge ((hm i).trans ((le_sup (f := C) (mem_univ i)).trans hlm))
  obtain ⟨I,fi,ni,z,hz,hnz,e,heq⟩ := basisChoice X (leftGen a b X hX ht) hn'
  let ev (t : K) := Ultrafield.rep (K.val t)
  have hv (t : K) : project (ev t) = K.val t := Ultrafield.mk_rep _
  have halg : Algebra.IsAlgebraic ℚ ℚ := inferInstance
  have hK : K.toSubfield ≤ @Ultrafield.bddHeight ℕ U (fun _ => ℚ) _ _ _ (fun _ => halg) hl := by
    apply adjoin_le_subfield
    · rintro _ ⟨q,rfl⟩
      exact SubfieldClass.ratCast_mem _ _
    rintro _ ⟨i,rfl⟩
    change ∃ C, ∀ᶠ m in U, height ((Y i).rep m) ≤ C * Real.log (B m)
    refine ⟨1, ?_⟩
    filter_upwards [Ultrafield.eventually_rep_mk U (F := fun _ => ℚ) (fun m => (x m i : ℚ))] with m hm
    change (Y i).rep m = (x m i : ℚ) at hm
    rw [hm, height_intCast, one_mul, Int.norm_eq_abs]
    apply Real.log_le_log (by positivity)
    exact max_le (by exact_mod_cast hb m) (sizeReal.mpr (hx m i))
  exact specialize localBound jac a b x B hb hx hl X hX K.val ev hv (fun _ => rfl)
    (fun t => hK t.property) z (hz.trans hn) hnz e heq
    (Classical.arbitrary I)
end SmallTangent

open SmallTangent in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_504306_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro localBound jac n J fj a b
  change ∃ H : ℕ, n ≤ 3 → ∀ (x : Idx n J → ℤ) (B : ℕ), (∀ i, (x i).natAbs ≤ B) →
    (∃ i, H < (x i).natAbs) →
    (∀ j, (∑ i, x (.inl i) * a j i) - x (.inr j) = b j) → Enough a x B
  by_contra h
  push Not at h
  have hn := (h 0).1
  choose x B hx hg he hbad using fun m => (h m).2
  obtain ⟨m,hm⟩ := (along localBound jac a b hn x B hx hg he).exists
  exact hbad m hm
