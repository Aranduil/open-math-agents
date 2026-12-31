import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1_H3_R1
import Mathlib

/-!
延拓二进赋值的构造改编自 AxiomProver 的 AxiomMath/NewmanParity (bf2d976)。
这里直接利用二次对应的严格收缩分离 CM 点，并在剩余域内得到两个置换。
-/
namespace NewmanParity
private def complexIntegers : Subring ℂ := (Int.castRingHom ℂ).range
private theorem two_nonunit_complexIntegers : ¬ IsUnit (2 : complexIntegers) := by
  intro h
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨m, hm⟩ := a.property
  have he : (2 : ℂ) * (m : ℂ) = 1 := by
    have hh := congrArg Subtype.val ha
    change ((2 : complexIntegers) : ℂ) * (a : ℂ) = 1 at hh
    rw [show ((2 : complexIntegers) : ℂ) = 2 from map_ofNat complexIntegers.subtype 2, ← hm] at hh
    exact hh
  have hh : (2 : ℤ) * m = 1 := by exact_mod_cast he
  omega
theorem exists_complexTwoValuationSubring : ∃ A : ValuationSubring ℂ,
    A.valuation (2 : ℂ) < 1 := by
  let I : Ideal complexIntegers := Ideal.span {2}
  have hI : I ≠ ⊤ := fun h ↦ two_nonunit_complexIntegers (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨A, _, hA⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have h2 : (2 : complexIntegers) ∈ I := Ideal.subset_span (by simp)
  have hn : (2 : ℂ) ∈ A.nonunits :=
    hA ⟨(2 : complexIntegers), h2, map_ofNat complexIntegers.subtype 2⟩
  obtain ⟨ha, hm⟩ := A.mem_nonunits_iff_exists_mem_maximalIdeal.mp hn
  exact ⟨A, (A.valuation_lt_one_iff ⟨(2 : ℂ), ha⟩).mp hm⟩
noncomputable def complexTwoValuationSubring : ValuationSubring ℂ :=
  exists_complexTwoValuationSubring.choose
theorem complexTwoValuation_lt_one : complexTwoValuationSubring.valuation (2 : ℂ) < 1 :=
  exists_complexTwoValuationSubring.choose_spec
abbrev ComplexTwoResidue := IsLocalRing.ResidueField complexTwoValuationSubring
instance : CharP ComplexTwoResidue 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  let A := complexTwoValuationSubring
  have ha : (2 : A) ∈ IsLocalRing.maximalIdeal A := by
    apply (A.valuation_lt_one_iff (2 : A)).mpr
    simpa only [show ((2 : A) : ℂ) = 2 from map_ofNat A.toSubring.subtype 2]
      using complexTwoValuation_lt_one
  have he := (IsLocalRing.residue_eq_zero_iff (2 : A)).mpr ha
  change (2 : ComplexTwoResidue) = 0
  simpa only [map_ofNat] using he
noncomputable section

abbrev V := complexTwoValuationSubring
abbrev v := V.valuation
abbrev K := ComplexTwoResidue
abbrev red := IsLocalRing.residue V

theorem v8 : v 8 < 1 := by
  rw [show (8:ℂ) = 2^3 by norm_num,map_pow]
  exact pow_lt_one₀ zero_le complexTwoValuation_lt_one (by decide)
theorem v9 : v 9 = 1 := by
  rw [show (9:ℂ) = 8+1 by norm_num,v.map_add_eq_of_lt_right (by rw [map_one];exact v8),map_one]
theorem v6 : v 6 < 1 := by
  rw [show (6:ℂ) = 8-2 by norm_num]
  exact v.map_sub_lt v8 complexTwoValuation_lt_one

def Edge (x w : ℂ) : Prop := w^2 - (x^2 - 8*x + 9)*w + x^2 = 0

theorem edge_of_step {x y w z : ℂ} (h : x+y=x*y+9) (h' : w+z=w*z+9)
    (ht : x^2*y=w*z^2) (hne : w ≠ y) : Edge x w := by
  have he : w*(w-9)^2 - (w-1)^2*x^2*y=0 := by
    rw [show w-9=(w-1)*z by linear_combination h',mul_assoc _ (x^2),ht]
    ring
  apply (mul_eq_zero.mp (show (w-y)*(w^2 - (x^2-8*x+9)*w+x^2) = 0 by
    linear_combination he - w*(w*x+w-x-9)*h)).resolve_left (sub_ne_zero.mpr hne)

theorem off_unit {x y : ℂ} (h : x+y=x*y+9) (hx : v x ≠ 1) : v y = 1 := by
  have ho : (x-1)*y = x-9 := by linear_combination -h
  have hv : v (x-9) = v (x-1) := by
    rcases hx.lt_or_gt with hlt|hgt
    · rw [v.map_sub_eq_of_lt_right (by rw [v9]; exact hlt),
        v.map_sub_eq_of_lt_right (by rw [map_one]; exact hlt), v9, map_one]
    · rw [v.map_sub_eq_of_lt_left (by rw [v9]; exact hgt),
        v.map_sub_eq_of_lt_left (by rw [map_one]; exact hgt)]
  have hp : 0 < v (x-1) := v.pos_iff.mpr (sub_ne_zero.mpr (fun e => hx (e ▸ v.map_one)))
  exact mul_left_cancel₀ hp.ne' (by rw [← map_mul,ho,hv,mul_one])

theorem prev_unit {x w : ℂ} (h : Edge x w) (hx : v x = 1) : v w = 1 := by
  have le : v (x^2-8*x+9) ≤ 1 := by
    apply v.map_add_le _ v9.le
    apply v.map_sub_le
    · rw [map_pow,hx,one_pow]
    · rw [map_mul,hx,mul_one]; exact v8.le
  unfold Edge at h
  have hu : v ((x^2-8*x+9)*w) ≤ v w := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_right le zero_le).trans (one_mul _).le
  rcases lt_trichotomy (v w) 1 with hl|he|hg
  · have ht : v (x^2) < 1 := by
      rw [show x^2=(x^2-8*x+9)*w-w^2 by linear_combination h]
      exact v.map_sub_lt (hu.trans_lt hl) (by rw [map_pow]; exact pow_lt_one₀ zero_le hl (by decide))
    rw [map_pow,hx,one_pow] at ht
    exact (lt_irrefl _ ht).elim
  · exact he
  · have ht : v (w^2) ≤ v w := by
      rw [show w^2=(x^2-8*x+9)*w-x^2 by linear_combination h]
      exact v.map_sub_le hu (by rw [map_pow,hx,one_pow]; exact hg.le)
    rw [map_pow, pow_two] at ht
    exact (not_lt.mpr ht (by simpa using mul_lt_mul_of_pos_left hg (zero_lt_one.trans hg))).elim

theorem perm_all_eq {I G : Type*} [Finite I] [LinearOrder G] (e : Equiv.Perm I)
    (f : I → G) (h : ∀ i, f (e i) ≤ f i) : ∀ i, f (e i) = f i := by
  classical
  letI := Fintype.ofFinite I
  intro i
  by_contra he
  let r (a : G) := (Finset.univ.filter fun j => f j ≤ a).card
  have mono : Monotone r := by
    intro a b hab
    exact Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hj).2 hab⟩)
  have hl : r (f (e i)) < r (f i) := by
    apply Finset.card_lt_card
    constructor
    · exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hj).2 (h i)⟩
    · intro hn
      have ht := (Finset.mem_filter.mp (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ i,le_rfl⟩))).2
      exact he (h i |>.antisymm ht)
  have hlt : ∑ j, r (f (e j)) < ∑ j, r (f j) :=
    Finset.sum_lt_sum (fun j _ => mono (h j)) ⟨i,Finset.mem_univ _,hl⟩
  exact (ne_of_lt hlt) (Equiv.sum_comp e (fun j => r (f j)))

theorem stable {I : Type*} [Finite I] (e : Equiv.Perm I) (P : I → Prop)
    (h : ∀ i, P i → P (e i)) (i : I) : P (e i) ↔ P i := by
  classical
  have he := perm_all_eq e (fun j => if P j then 0 else (1:ℕ))
    (fun j => by by_cases hj : P j
                 · simp [hj,h j hj]
                 · simp [hj]; split <;> omega) i
  by_cases hi : P i
  · exact iff_of_true (h _ hi) hi
  · simp [hi] at he ⊢; exact he

variable {I : Type} [Finite I] {x y : I → ℂ} {e : Equiv.Perm I}

theorem all_units (hx : ∀ i, x i ≠ 0) (h : ∀ i, x i+y i=x i*y i+9)
    (hr : ∀ i, x i^2*y i=x (e i)*y (e i)^2) (he : ∀ i, Edge (x i) (x (e i))) :
    ∀ i, v (x i) = 1 := by
  classical
  have hp := stable e (fun j => v (x j) = 1) (fun j hj => prev_unit (he j) hj)
  have sq (i : I) : v (x (e i)) = v (x i)^2 := by
    by_cases hi : v (x i) = 1
    · rw [(hp i).mpr hi,hi,one_pow]
    have he' := congrArg v (hr i)
    simp only [map_mul,map_pow,off_unit (h i) hi,off_unit (h (e i)) (mt (hp i).mp hi),
      one_pow,mul_one] at he'
    exact he'.symm
  have a := perm_all_eq e (fun i => min (v (x i)) 1) (by
    intro i
    rw [sq, pow_two]
    apply le_min _ (min_le_right _ _)
    rcases le_total (v (x i)) 1 with hi|hi
    · exact (min_le_left _ _).trans (by simpa using mul_le_mul_of_nonneg_left hi (show 0 ≤ v (x i) from zero_le))
    · exact (min_le_right _ _).trans hi)
  have b := perm_all_eq e.symm (fun i => max (v (x i)) 1) (by
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [e.symm_apply_apply,sq,pow_two]
    apply max_le _ (le_max_right _ _)
    rcases le_total (v (x j)) 1 with hi|hi
    · exact hi.trans (le_max_right _ _)
    · exact le_trans (by simpa using mul_le_mul_of_nonneg_left hi (show 0 ≤ v (x j) from zero_le)) (le_max_left _ _))
  intro i
  have hs : v (x i) ^ 2 = v (x i) := by
    have h1 := a i
    have h2 := b (e i)
    rw [e.symm_apply_apply] at h2
    rw [← sq]
    simp only [min_def,max_def] at h1 h2
    split_ifs at h1 h2 <;> order
  exact mul_left_cancel₀ (v.ne_zero_iff.mpr (hx i)) (by rw [← pow_two,hs,mul_one])

theorem basic8 {a b : ℂ} (h : a+b=a*b+9) :
    v (a-1)*v (b-1) = v 8 := by
  rw [← map_mul,show (a-1)*(b-1) = -8 by linear_combination -h, v.map_neg]

theorem near_both {x y w : ℂ} (h : x+y=x*y+9) (he : Edge x w)
    (ha : v (x-1) < 1) (hb : v (y-1) < 1) :
    v 8 < v (w-1) ∧ v (w-1) < v (x-1) := by
  let u := x-1
  let z := w-1
  have h8 : v 8 < v u := by
    have hpos : 0 < v u := v.pos_iff.mpr (by
      intro hc
      have hh := basic8 h
      rw [show x-1=0 from hc,map_zero,zero_mul] at hh
      exact (v.ne_zero_iff.mpr (by norm_num : (8:ℂ) ≠ 0)) hh.symm)
    rw [← basic8 h]
    exact (mul_lt_mul_of_pos_left hb hpos).trans_eq (mul_one _)
  have hu : 0 < v u := zero_le.trans_lt h8
  have h6 : v (6-u) < 1 := v.map_sub_lt v6 ha
  have hc : v ((6-u)*u) < v u := by
    rw [map_mul]; simpa using mul_lt_mul_of_pos_right h6 hu
  have heq : z^2+((6-u)*u)*z+8*u=0 := by
    unfold Edge at he
    dsimp only [z,u]
    linear_combination he
  constructor
  · by_contra! hz
    change v z ≤ v 8 at hz
    have he' : v (8*u) < v 8 * v u := by
      rw [show 8*u = -(z^2+((6-u)*u)*z) by linear_combination heq,v.map_neg]
      apply v.map_add_lt
      · rw [map_pow,pow_two]
        exact (mul_le_mul hz hz zero_le zero_le).trans_lt (mul_lt_mul_of_pos_left h8 (v.pos_iff.mpr (by norm_num)))
      · rw [map_mul,mul_comm]
        exact (mul_le_mul_of_nonneg_right hz zero_le).trans_lt (mul_lt_mul_of_pos_left hc (v.pos_iff.mpr (by norm_num)))
    rw [map_mul] at he'
    exact lt_irrefl _ he'
  · by_contra! hz
    change v u ≤ v z at hz
    have he' : v (z^2) < v z*v z := by
      rw [show z^2 = -(((6-u)*u)*z+8*u) by linear_combination heq, v.map_neg]
      apply v.map_add_lt
      · rw [map_mul]; exact mul_lt_mul_of_pos_right (hc.trans_le hz) (hu.trans_le hz)
      · rw [map_mul]
        exact (mul_lt_mul_of_pos_right (h8.trans_le hz) hu).trans_le
          (mul_le_mul_of_nonneg_left hz zero_le)
    rw [pow_two,map_mul] at he'
    exact lt_irrefl _ he'

open scoped Classical
theorem one_good (h : ∀ i, x i+y i=x i*y i+9) (he : ∀ i, Edge (x i) (x (e i)))
    (hx : ∀ i, v (x i) = 1) (hy : ∀ i, v (y i) = 1) (i : I) :
    (v (x i-1) = 1 ∧ v (y i-1) < 1) ∨ (v (x i-1) < 1 ∧ v (y i-1) = 1) := by
  have ha (j : I) : v (x j-1) ≤ 1 := v.map_sub_le (hx j).le (map_one _).le
  have hb (j : I) : v (y j-1) ≤ 1 := v.map_sub_le (hy j).le (map_one _).le
  let P (i : I) := v (x i-1) < 1 ∧ v (y i-1) < 1
  have hf (j : I) (hj : P j) : P (e j) := by
    obtain ⟨hl,hu⟩ := near_both (h j) (he j) hj.1 hj.2
    refine ⟨hu.trans hj.1,lt_of_le_of_ne (hb _) ?_⟩
    intro heq
    rw [← basic8 (h (e j)), heq,mul_one] at hl
    exact lt_irrefl _ hl
  have st := stable e P hf
  have no : ¬ P i := by
    intro hi
    have eq := perm_all_eq e (fun j => if P j then v (x j-1) else 1)
      (fun j => by
        rw [if_congr (st j) rfl rfl]
        split
        · rename_i hj
          exact (near_both (h j) (he j) hj.1 hj.2).2.le
        · exact le_rfl) i
    rw [if_pos (hf i hi),if_pos hi] at eq
    exact (near_both (h i) (he i) hi.1 hi.2).2.ne eq
  rcases (ha i).eq_or_lt with a|a
  · left
    have hh := basic8 (h i)
    rw [a,one_mul] at hh
    exact ⟨a,hh.trans_lt v8⟩
  · right
    exact ⟨a,(hb i).eq_or_lt.resolve_right (fun b => no ⟨a,b⟩)⟩

def Good (z : ℂ) : Prop := v z = 1 ∧ v (z-1) = 1

theorem diff2 {x w : ℂ} (h : Edge x w) (hw : Good w) (hx : v x = 1) :
    v (w-x^2) < 1 := by
  unfold Edge at h
  have eq : (w-1)*(w-x^2) = 8*w*(1-x) := by linear_combination h
  have hh := congrArg v eq
  simp only [map_mul,hw.1,hw.2,one_mul,mul_one] at hh
  rw [hh]
  have le : v (1-x) ≤ 1 := v.map_sub_le (map_one _).le hx.le
  exact (mul_le_mul_of_nonneg_left le zero_le).trans_lt (by simpa using v8)

theorem close_squares {x y : ℂ} (hx : v x = 1) (hy : v y = 1)
    (hc : v (x^2-y^2) < 1) : v (x-y) < 1 := by
  have h : v (x-y)^2 < 1 := by
    rw [← map_pow,show (x-y)^2=x^2-y^2-2*y*(x-y) by ring]
    apply v.map_sub_lt hc
    have le : v (x-y) ≤ 1 := v.map_sub_le hx.le hy.le
    rw [map_mul,map_mul,hy,mul_one]
    exact (mul_le_mul_of_nonneg_left le zero_le).trans_lt
      (by simpa using complexTwoValuation_lt_one)
  exact lt_of_not_ge (fun hn => (not_le.mpr h) (one_le_pow₀ hn))

theorem good_before {x w : ℂ} (he : Edge x w) (hw : Good w) (hx : v x = 1) : Good x := by
  refine ⟨hx, (v.map_sub_le hx.le (map_one v).le).eq_or_lt.resolve_right ?_⟩
  intro h
  have t : v (x+1) ≤ 1 := v.map_add_le hx.le (map_one v).le
  have hh : v (x^2-1) < 1 := by
    rw [show x^2-1=(x-1)*(x+1) by ring,map_mul]
    exact (mul_le_mul_of_nonneg_left t zero_le).trans_lt (by simpa using h)
  have hu := v.map_add_lt (diff2 he hw hx) hh
  rw [sub_add_sub_cancel,hw.2] at hu
  exact lt_irrefl _ hu

theorem contracts {x y w z : ℂ} (hx : Good x) (hy : Good y) (hw : Good w) (hz : Good z)
    (he : Edge x w) (hf : Edge y z) (h : v (w-z) < 1) (hne : w ≠ z) :
    v (w-z) < v (x-y) ∧ v (x-y) < 1 := by
  have h1 := diff2 he hw hx.1
  have h2 := diff2 hf hz hy.1
  have hc : v (x-y) < 1 := by
    apply close_squares hx.1 hy.1
    rw [show x^2-y^2=(w-z)-(w-x^2)+(z-y^2) by ring]
    exact v.map_add_lt (v.map_sub_lt h h1) h2
  have hu : v (w+z-(x^2-8*x+9)) = 1 := by
    have ha : v ((w-x^2)+8*(x-1)) < v (z-1) := by
      rw [hz.2]
      exact v.map_add_lt h1 (by rw [map_mul,hx.2,mul_one];exact v8)
    rw [show w+z-(x^2-8*x+9)=(z-1)+((w-x^2)+8*(x-1)) by ring,
      v.map_add_eq_of_lt_left ha,hz.2]
  have ht : v (x+y-8) < 1 := by
    rw [show x+y-8=(x-y)+2*y-8 by ring]
    exact v.map_sub_lt (v.map_add_lt hc (by rw [map_mul,hy.1,mul_one]; exact complexTwoValuation_lt_one)) v8
  unfold Edge at he hf
  have e0 : (w-z)*(w+z-(x^2-8*x+9))=(x-y)*((x+y-8)*(z-1)-8) := by
    linear_combination he - hf
  have ev := congrArg v e0
  have ht' : v ((x+y-8)*(z-1)-8) < 1 := by
    apply v.map_sub_lt _ v8
    rw [map_mul,hz.2,mul_one]; exact ht
  rw [map_mul,hu,mul_one,map_mul] at ev
  have hx0 : v (x-y) ≠ 0 := by
    intro hh
    rw [hh,zero_mul] at ev
    exact (v.ne_zero_iff.mpr (sub_ne_zero.mpr hne)) ev
  exact ⟨ev.trans_lt (by simpa using mul_lt_mul_of_pos_left ht' (pos_of_ne_zero hx0)),hc⟩

theorem separate (hx : ∀ i, Good (x i)) (hy : ∀ i, Good (y i))
    (he : ∀ i, Edge (x i) (x (e i))) (hf : ∀ i, Edge (y i) (y (e i)))
    (i j : I) (h : v (x i-y j) < 1) : x i = y j := by
  classical
  let d (a : I × I) := if v (x a.1-y a.2) < 1 then v (x a.1-y a.2) else 0
  let p := Equiv.prodCongr e e
  have dec : ∀ a, d (p a) ≤ d a := by
    rintro ⟨k,l⟩
    change (if v (x (e k)-y (e l)) < 1 then v (x (e k)-y (e l)) else 0) ≤ _
    split_ifs with hh
    · by_cases hh' : x (e k) = y (e l)
      · rw [hh',sub_self,map_zero]; exact zero_le
      have hh0 := contracts (hx _) (hy _) (hx _) (hy _) (he k) (hf l) hh hh'
      simpa only [d,if_pos hh0.2] using hh0.1.le
    · exact zero_le
  by_contra hn
  have hlt := contracts (hx _) (hy _) (hx i) (hy j)
    (by simpa using he (e.symm i) : Edge (x (e.symm i)) (x i))
    (by simpa using hf (e.symm j) : Edge (y (e.symm j)) (y j)) h hn
  have hr := perm_all_eq p d dec (e.symm i,e.symm j)
  change d (e (e.symm i),e (e.symm j)) = _ at hr
  simp only [e.apply_symm_apply,d,if_pos h,if_pos hlt.2] at hr
  exact hlt.1.ne hr

theorem good_ne {z : ℂ} (hz : Good z) : z ≠ 0 ∧ z ≠ 1 := by
  exact ⟨v.ne_zero_iff.mp (hz.1.trans_ne one_ne_zero),
    sub_ne_zero.mp (v.ne_zero_iff.mp (hz.2.trans_ne one_ne_zero))⟩

theorem good_inv {z : ℂ} (hz : Good z) : Good (9/z) := by
  constructor
  · rw [map_div₀,v9,hz.1,div_one]
  · rw [show (9:ℂ)/z - 1 = (8-(z-1))/z by field_simp [(good_ne hz).1]; ring,
        map_div₀,hz.1,div_one,v.map_sub_eq_of_lt_right (by rw [hz.2];exact v8),hz.2]

theorem inv_edge {z w : ℂ} (hz : Good z) (hw : Good w) (he : Edge z w) : Edge (9/z) (9/w) := by
  unfold Edge at *
  field_simp [(good_ne hz).1,(good_ne hw).1]
  ring_nf at he ⊢
  first | exact he | linear_combination 9*he | linear_combination 81*he

def subVal (x : ℂ) (h : v x = 1) : V := ⟨x,(V.valuation_le_one_iff x).mp h.le⟩
theorem red_eq (x y : V) : red x = red y ↔ v ((x:ℂ)-(y:ℂ)) < 1 := by
  rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff]
  exact V.valuation_lt_one_iff _
theorem red_ne (x : V) (hx : v (x:ℂ) = 1) : red x ≠ 0 :=
  (IsLocalRing.residue_ne_zero_iff_isUnit x).mpr ((V.valuation_eq_one_iff x).mpr hx)
theorem twoK : (2:K) = 0 := by exact CharP.cast_eq_zero K 2
theorem nineK : (9:K) = 1 := by linear_combination 4 * twoK

def conjU (z : ℂ) := z*((z-9)/(z-1))
theorem conjU_eq {x y : ℂ} (h : x+y=x*y+9) (hx : Good x) : conjU x = x*y := by
  unfold conjU
  congr 1
  apply (div_eq_iff (sub_ne_zero.mpr (good_ne hx).2)).mpr
  linear_combination h

theorem conjU_mul {x y : ℂ} (hx : Good x) (hy : Good y) (he : x = 9/y) :
    conjU x * conjU y = 81 := by
  have hx' := sub_ne_zero.mpr (good_ne hx).2
  have hy' := sub_ne_zero.mpr (good_ne hy).2
  have h : x*y=9 := (eq_div_iff (good_ne hy).1).mp he
  unfold conjU
  calc
    _ = x*y * ((x-9)*(y-9)) / ((x-1)*(y-1)) := by field_simp
    _ = _ := by
      apply (div_eq_iff (mul_ne_zero hx' hy')).mpr
      rw [show (x-9)*(y-9) = 9*((x-1)*(y-1)) by linear_combination -8*h,h]
      ring

def piece (P : I → Prop) (e f : Equiv.Perm I)
    (h : ∀ i, P (e i) ↔ P i) (k : ∀ i, P (f i) ↔ P i) : Equiv.Perm I where
  toFun i := if P i then e i else f i
  invFun i := if P i then e.symm i else f.symm i
  left_inv i := by
    by_cases hi : P i
    · simp [hi,(h i).mpr hi]
    · simp [hi,mt (k i).mp hi]
  right_inv i := by
    have he : P (e.symm i) ↔ P i := by simpa using (h (e.symm i)).symm
    have hf : P (f.symm i) ↔ P i := by simpa using (k (f.symm i)).symm
    by_cases hi : P i <;> simp [hi,he,hf]

theorem red_cubic {a b : V} (ha : red a ≠ 0) (hb : red b ≠ 0)
    (h : ((a:ℂ)+27)*((a:ℂ)+3)^3/(a:ℂ) = ((b:ℂ)+27)*((b:ℂ)+243)^3/(b:ℂ)^3) :
    (red a + 1)^4 / red a = (red b + 1)^4 / red b ^3 := by
  have ha' : (a:ℂ) ≠ 0 := fun he => ha (by rw [show a=0 from Subtype.ext he,map_zero])
  have hb' : (b:ℂ) ≠ 0 := fun he => hb (by rw [show b=0 from Subtype.ext he,map_zero])
  have he : (a+27)*(a+3)^3*b^3 = (b+27)*(b+243)^3*a := by
    apply (show Function.Injective V.toSubring.subtype from fun _ _ h => Subtype.ext h)
    simp only [map_mul,map_pow,map_add,map_ofNat]
    exact (div_eq_div_iff ha' (pow_ne_zero _ hb')).mp h
  have hr := congrArg red he
  simp only [map_mul,map_pow,map_add,map_ofNat,
    show (27:K)=1 by linear_combination 13*twoK,
    show (3:K)=1 by linear_combination twoK,
    show (243:K)=1 by linear_combination 121*twoK,← pow_succ'] at hr
  exact (div_eq_div_iff ha (pow_ne_zero _ hb)).mpr hr

theorem inject_conj {S : Finset ℂ} (z : S → ℂ) (a : S → K) (e : Equiv.Perm S)
    (hz : ∀ i, Good (z i)) (he : ∀ i, Edge (z i) (z (e i)))
    (hred : ∀ i, red (subVal (z i) (hz i).1) = a i)
    (hu : ∀ i : S, (i:ℂ) = conjU (z i)+4+81/conjU (z i)) :
    Function.Injective (fun i => a i+(a i)⁻¹) := by
  have hn (i : S) : a i ≠ 0 := (hred i).symm.trans_ne (red_ne _ (hz i).1)
  intro i j h
  change a i+(a i)⁻¹ = a j+(a j)⁻¹ at h
  have hcases : (a i-a j)*(a i*a j-1)=0 := by
    field_simp [hn i,hn j] at h
    linear_combination h
  apply Subtype.ext
  rw [hu,hu]
  rcases mul_eq_zero.mp hcases with h1|h2
  · have hh := (red_eq _ _).mp ((hred i).trans ((sub_eq_zero.mp h1).trans (hred j).symm))
    rw [separate hz hz he he i j hh]
  · let w (l : S) := 9/z l
    have hw (l : S) : Good (w l) := good_inv (hz l)
    have hf (l : S) : Edge (w l) (w (e l)) := inv_edge (hz l) (hz _) (he l)
    have hp : subVal (w j) (hw j).1 * subVal (z j) (hz j).1 = 9 := by
      apply Subtype.ext
      exact (div_mul_cancel₀ (9:ℂ) (good_ne (hz j)).1).trans (map_ofNat V.toSubring.subtype 9).symm
    have hr := congrArg red hp
    rw [map_mul,map_ofNat,nineK,hred] at hr
    have hh := (red_eq _ _).mp ((hred i).trans (mul_right_cancel₀ (hn j)
      ((sub_eq_zero.mp h2).trans hr.symm)))
    have hm := conjU_mul (hz i) (hz j) (separate hz hw he hf i j hh)
    obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp (hm.trans_ne (by norm_num))
    rw [(div_eq_iff hj).mpr hm.symm,(div_eq_iff hi).mpr (by rw [mul_comm,hm])]
    ring

end
end NewmanParity
open NewmanParity
open scoped Classical

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1_H3_R1.H2 := by
  unfold OMA.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1_H3_R1.H2
  rintro S ⟨x,y,σ,τ,h⟩
  have hx (i : S) := (h i).1
  have hy (i : S) := (h i).2.1
  have hp (i : S) := (h i).2.2.1
  have hp' (i : S) : y i + x i = y i*x i + 9 := by rw [add_comm,mul_comm,hp]
  have hr (i : S) := (h i).2.2.2.2.1
  have hn (i : S) := (h i).2.2.2.2.2.1
  have hr' (i : S) : y i^2*x i = y (σ.symm i)*x (σ.symm i)^2 := by
    rw [mul_comm,mul_comm (y _),hr,σ.apply_symm_apply]
  have he (i : S) := edge_of_step (hp i) (hp (σ i)) (hr i) (hn i)
  have he' (i : S) := edge_of_step (hp' i) (hp' (σ.symm i)) (hr' i)
    (by simpa using (hn (σ.symm i)).symm)
  have ux := all_units hx hp hr he
  have uy := all_units hy hp' hr' he'
  let P (i : S) := Good (x i)
  have hb := stable σ.symm P (by
    intro i hi
    exact good_before (by simpa using he (σ.symm i) : Edge (x (σ.symm i)) (x i)) hi (ux _))
  have hf (i : S) : P (σ i) ↔ P i := by simpa using (hb (σ i)).symm
  let z (i : S) := if P i then x i else y i
  let e := piece P σ σ.symm hf hb
  let p := piece P (Equiv.refl S) σ.symm (fun _ => Iff.rfl) hb
  have hg (i : S) := one_good hp he ux uy i
  have hg' (i : S) (hi : ¬ P i) : v (x i-1) < 1 ∧ v (y i-1) = 1 :=
    (hg i).resolve_left (fun hh => hi ⟨ux _,hh.1⟩)
  have hz (i : S) : Good (z i) := by
    by_cases hi : P i
    · simpa only [z,if_pos hi] using (show Good (x i) from hi)
    · simp only [z,if_neg hi]
      exact ⟨uy _,(hg' i hi).2⟩
  have hed (i : S) : Edge (z i) (z (e i)) := by
    change Edge (z i) (z (if P i then σ i else σ.symm i))
    by_cases hi : P i
    · simpa only [z,if_pos hi,if_pos ((hf i).mpr hi)] using he i
    · simpa only [z,if_neg hi,if_neg (mt (hb i).mp hi)] using he' i
  let X (i : S) := subVal (x i) (ux i)
  let Y (i : S) := subVal (y i) (uy i)
  let Z (i : S) := subVal (z i) (hz i).1
  let U (i : S) := X i * Y i
  let a (i : S) := red (U i)
  have nx (i : S) (hi : ¬P i) : red (X i) = 1 := by
    rw [← map_one red]; exact (red_eq _ _).mpr (hg' i hi).1
  have ny (i : S) (hi : P i) : red (Y i) = 1 := by
    rw [← map_one red]
    exact (red_eq _ _).mpr ((hg i).resolve_right (fun h => h.1.ne hi.2)).2
  have rz (i : S) : red (Z i) = a i := by
    dsimp only [a,U]; rw [map_mul]
    by_cases hi : P i
    · rw [ny i hi,mul_one]
      exact congrArg red (Subtype.ext (if_pos hi))
    · rw [nx i hi,one_mul]
      exact congrArg red (Subtype.ext (if_neg hi))
  have an (i : S) : a i ≠ 0 := (rz i).symm.trans_ne (red_ne _ (hz i).1)
  have a1 (i : S) : a i ≠ 1 := by
    rw [← rz,← map_one red,ne_eq,red_eq]
    exact not_lt.mpr (hz i).2.ge
  have ae (i : S) : a (e i) = a i ^ 2 := by
    rw [← rz,← rz,← map_pow,red_eq]
    exact diff2 (hed i) (hz _) (hz i).1
  let T (i : S) := X i * (Y i)^2
  have at' (i : S) : red (T i) = a (p i) := by
    change red (X i * Y i ^ 2) = a (if P i then i else σ.symm i)
    rw [map_mul,map_pow]
    by_cases hi : P i
    · rw [if_pos hi,ny _ hi,one_pow,mul_one]
      dsimp only [a,U]; rw [map_mul,ny _ hi,mul_one]
    · rw [if_neg hi,nx i hi,one_mul,← show e i = σ.symm i from if_neg hi,ae]
      dsimp only [a,U]; rw [map_mul,nx i hi,one_mul]
  have cub (i : S) : (a (p i)+1)^4/a (p i)=(a (p (τ i))+1)^4/a (p (τ i))^3 := by
    rw [← at',← at']
    exact red_cubic ((at' i).trans_ne (an _)) ((at' (τ i)).trans_ne (an _)) (h i).2.2.2.2.2.2
  let g := p.symm.trans (τ.trans p)
  let W (i : S) := subVal ((x i*y i)⁻¹) (by rw [map_inv₀,map_mul,ux,uy,mul_one,inv_one])
  let r (i : S) := U i + 4 + 81 * W i
  refine ⟨V,inferInstance,r,a,e,g,inject_conj z a e hz hed rz ?_,?_⟩
  · intro i
    rw [(h i).2.2.2.1]
    have hU : conjU (z i) = x i*y i := by
      by_cases hi : P i
      · rw [show z i = x i from if_pos hi]; exact conjU_eq (hp i) hi
      · rw [show z i = y i from if_neg hi,mul_comm]
        exact conjU_eq (hp' i) ⟨uy _,(hg' i hi).2⟩
    rw [hU]
  · intro i
    refine ⟨?_,?_,an i,a1 i,ae i,?_⟩
    · change V.toSubring.subtype (U i+4+81*W i) = (i:ℂ)
      rw [(h i).2.2.2.1,map_add,map_add,map_ofNat,map_mul _ 81,map_ofNat,div_eq_mul_inv]
      rfl
    · have hw : red (W i) = (a i)⁻¹ := by
        apply mul_right_cancel₀ (an i)
        rw [inv_mul_cancel₀ (an _)]
        change red (W i) * red (U i) = _
        rw [← map_mul, show W i * U i = 1 from Subtype.ext (inv_mul_cancel₀ (mul_ne_zero (hx i) (hy i))),map_one]
      dsimp only [r]; rw [map_add,map_add,map_ofNat,map_mul _ 81,map_ofNat,hw,
        show (4:K) = 0 by linear_combination 2*twoK,
        show (81:K) = 1 by linear_combination 40*twoK,add_zero,one_mul]
    · simpa only [g,Equiv.trans_apply,p.apply_symm_apply] using cub (p.symm i)
