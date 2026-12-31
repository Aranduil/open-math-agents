import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H2.R1.H2.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1

open Real Finset OMA.R_oeis_a346308_R2_H3_R1 OMA.R_oeis_a346308_R2_H3_R1_H2_R1
  OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1
open scoped Classical

/-!
Integer scores for distinct first returns

For d = 2 or 3 the distance from q/√d to an integer is strictly less
than 1/k precisely when one of the two integers bracketing kq/√d
is divisible by k. Here q,k are positive and kq/√d is irrational.
The lower integer is the integer square root of the quotient (kq)²/d.
Likewise the integer F is the floor of q(q-1)/√6, so V ≤ F tests Y ≤ 0.

Group the radii by their first return q. If the last radius in a group
is e, the group mass is approximated by the group size divided by e+1.
Rounding down to units of 1/16384 costs at most one unit per group.
For the upper bound the extra errors telescope over the radii. For the
lower bound only the last group can be cut short, at cost at most one.

H1 controls a single integer sum at arbitrary endpoints K. H2 bounds
an unweighted count of distinct returns. For a threshold of height at
most t, deleting the small positive returns costs at most this count.
For a higher threshold every negative return is absent. Height 1277
suffices for the entire grid by the fifth power comparison in grid_cap.

Rounding K down to 8 times a power of two costs at most one. At scale m
there are at most 8m+32 groups by packing. The total upper bound becomes
33(8m+32)/16384 + 3 + C, which is at most m/50 at sufficiently late scales.
Both arithmetic estimates remain open.

Uses joint, round_nearest, pack, pack_many, return_geometry and fiber_limit
of @MonMothma1ABY in the imported reductions.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8087534b50e07b7fb45a84b7900bf060decd4113/reductions/oeis-a346308.R2.H3.R1.lean#L109-L125 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8087534b50e07b7fb45a84b7900bf060decd4113/reductions/oeis-a346308.R2.H3.R1.H2.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8087534b50e07b7fb45a84b7900bf060decd4113/reductions/oeis-a346308.R2.H3.R1.H2.R1.H2.R1.lean (via LTS Wiki)

/-- At arbitrarily late integer endpoints, the excess of scores of
nonpositive records over those of positive records is at most 16 per record. -/
def H1 : Prop :=
  let near := fun d q k : ℕ =>
    let n := Nat.sqrt ((k*q)^2/d)
    k ∣ n ∨ k ∣ n+1
  let Q := fun k => sInf {q : ℕ | 0 < q ∧ 0 < k ∧ near 2 q k ∧ near 3 q k}
  let hit := fun i : ℕ => Nat.sqrt (i^2/2) < Nat.sqrt ((i+1)^2/2) ∧
    Nat.sqrt (i^2/3) < Nat.sqrt ((i+1)^2/3)
  let V := fun q => 2 * ∑ i ∈ range q, Nat.count hit i
  let F := fun q : ℕ => Nat.sqrt ((q*(q-1))^2/6)
  ∀ B : ℕ, ∃ K > B,
    let I := Ioc 1024 K
    let R := I.image Q
    let W := fun q =>
      let J := I.filter fun k => Q k = q
      16384 * J.card / (J.sup id + 1)
    (∑ q ∈ R, if V q ≤ F q then W q else 0) ≤
      (∑ q ∈ R, if V q ≤ F q then 0 else W q) + 16 * R.card

/-- Up to a fixed additive constant, at most one in 1024 distinct returns
is positive within the strip covering negative excursions, capped at 1277. -/
def H2 : Prop :=
  let near := fun d q k : ℕ =>
    let n := Nat.sqrt ((k*q)^2/d)
    k ∣ n ∨ k ∣ n+1
  let Q := fun k => sInf {q : ℕ | 0 < q ∧ 0 < k ∧ near 2 q k ∧ near 3 q k}
  let hit := fun i : ℕ => Nat.sqrt (i^2/2) < Nat.sqrt ((i+1)^2/2) ∧
    Nat.sqrt (i^2/3) < Nat.sqrt ((i+1)^2/3)
  let V := fun q => 2 * ∑ i ∈ range q, Nat.count hit i
  let F := fun q : ℕ => Nat.sqrt ((q*(q-1))^2/6)
  ∃ C : ℕ, ∀ K : ℕ,
    let R := (Ioc 1024 K).image Q
    ∃ t : ℕ, t ≤ 1277 ∧
      (t = 1277 ∨ ∀ q ∈ R, F q < V q + t*(q-1)) ∧
      1024 * (R.filter fun q => F q < V q ∧ V q ≤ F q + t*(q-1)).card ≤ R.card + 1024*C

lemma grid_cap {j : ℕ} (hj : j ∈ range 128) :
    (((j:ℝ)+1/2)/128)^((5:ℝ)⁻¹) ≤ 1277/1278 := by
  have h : (j:ℝ) ≤ 127 := by exact_mod_cast (show j ≤ 127 by have := mem_range.mp hj; omega)
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (5:ℕ) ≠ 0 by decide)]
  have he := Real.rpow_inv_natCast_pow (show (0:ℝ) ≤ ((j:ℝ)+1/2)/128 by positivity)
    (show (5:ℕ) ≠ 0 by decide)
  simp only [Nat.cast_ofNat] at he
  rw [he]
  linarith


lemma sqrt_floor (n d : ℕ) (hd : 0 < d) :
    Nat.sqrt (n^2/d) = ⌊(n:ℝ)/√d⌋₊ := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  apply eq_of_forall_le_iff
  intro m
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hd, Nat.le_floor_iff (by positivity),
    le_div_iff₀ (by positivity), ← pow_le_pow_iff_left₀ (show 0 ≤ (m:ℝ) * √d by positivity) (by positivity)
      (show (2:ℕ) ≠ 0 by decide),mul_pow,Real.sq_sqrt h.le,← sq]
  norm_cast

lemma jump_iff (i d : ℕ) (hd : 0 < d) :
    ⌊(i:ℝ)*(1/√d)⌋ < ⌊(i+1:ℕ)*(1/√d)⌋ ↔
    Nat.sqrt (i^2/d) < Nat.sqrt ((i+1)^2/d) := by
  rw [sqrt_floor i d hd, sqrt_floor _ _ hd, ← Nat.cast_lt (α:=ℤ), Int.natCast_floor_eq_floor (by positivity),
    Int.natCast_floor_eq_floor (by positivity)]
  simp only [← mul_div_assoc,mul_one]

lemma ordinate (q s : ℕ) (hq : 1 < q) :
    let f := Nat.sqrt ((q*(q-1))^2/6)
    let y := 2*(s:ℝ)/((q:ℝ)-1) - (q:ℝ)*(1/√2)*(1/√3)
    (2*s ≤ f ↔ y ≤ 0) ∧ (∀ t : ℕ, f < 2*s + t*(q-1) ↔ -(t:ℝ) < y) ∧
      ∀ t : ℕ, 2*s ≤ f + t*(q-1) ↔ y ≤ t := by
  intro f y
  let z := ((q*(q-1):ℕ):ℝ)/√6
  have hp : (0:ℝ) < q-1 := sub_pos.mpr (by exact_mod_cast hq)
  have hz : 0 ≤ z := by unfold z; positivity
  have e : f = ⌊z⌋₊ := sqrt_floor _ 6 (by decide)
  have a : (q:ℝ)*(1/√2)*(1/√3) = q/√6 := by
    rw [show (6:ℝ) = 2*3 by norm_num, Real.sqrt_mul (by norm_num)]
    ring
  have eq : y*((q:ℝ)-1) = 2*(s:ℝ) - z := by
    unfold y z
    rw [a, sub_mul, div_mul_cancel₀ _ hp.ne', Nat.cast_mul, Nat.cast_sub hq.le, Nat.cast_one]
    ring
  rw [e]
  refine ⟨?_,?_,?_⟩
  · rw [← mul_le_mul_iff_left₀ hp,Nat.le_floor_iff hz,eq, zero_mul]
    push_cast
    constructor <;> intro h <;> linarith
  · intro t
    rw [← mul_lt_mul_iff_left₀ hp,Nat.floor_lt hz,eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hq.le, Nat.cast_one, Nat.cast_ofNat]
    constructor <;> intro h <;> linarith
  · intro t
    rw [← mul_le_mul_iff_left₀ hp, ← Nat.floor_add_natCast hz, Nat.le_floor_iff (by positivity), eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq.le,
      Nat.cast_one,Nat.cast_ofNat]
    constructor <;> intro h <;> linarith

lemma residue_test {x : ℝ} {k : ℕ} (hk : 0 < k) (hx : 0 ≤ x)
    (hi : Irrational (k*x)) :
    (∃ z : ℤ, |x-z| < 1/(k:ℝ)) ↔ k ∣ ⌊k*x⌋₊ ∨ k ∣ ⌊k*x⌋₊ + 1 := by
  let n := ⌊k*x⌋₊
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have lo : (n:ℝ) < k*x := lt_of_le_of_ne (Nat.floor_le (by positivity))
    (fun he => hi.ne_int n (by simpa using he.symm))
  have up : (k:ℝ)*x < n+1 := Nat.lt_floor_add_one _
  have aux (z : ℤ) : |x-z| < 1/(k:ℝ) ↔ (k:ℤ)*z = n ∨ (k:ℤ)*z = (n:ℤ)+1 := by
    rw [lt_div_iff₀ kp, ← abs_of_pos kp, ← abs_mul, abs_lt]
    constructor
    · rintro ⟨hl,hu⟩
      have h1 : (n:ℝ) < k*(z:ℝ)+1 := by linarith
      have h2 : (k:ℝ)*(z:ℝ) < n+2 := by linarith
      have a : (n:ℤ) < (k:ℤ)*z+1 := by exact_mod_cast h1
      have b : (k:ℤ)*z < (n:ℤ)+2 := by exact_mod_cast h2
      omega
    · rintro (e|e)
      · have : (k:ℝ)*(z:ℝ) = n := by exact_mod_cast e
        constructor <;> linarith
      · have : (k:ℝ)*(z:ℝ) = n+1 := by exact_mod_cast e
        constructor <;> linarith
  simp_rw [aux]
  rw [exists_or, ← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast (m:=k) (n:=n+1)]
  simp only [dvd_def,Nat.cast_add,Nat.cast_one]
  exact or_congr (exists_congr fun _ => eq_comm) (exists_congr fun _ => eq_comm)

lemma near_sqrt (d q k : ℕ) (hd : 0 < d) (hq : 0 < q) (hk : 0 < k)
    (hi : Irrational (√(d:ℝ))) :
    (∃ z : ℤ, |(q:ℝ)*(1/√d)-z| < 1/(k:ℝ)) ↔
      k ∣ Nat.sqrt ((k*q)^2/d) ∨ k ∣ Nat.sqrt ((k*q)^2/d)+1 := by
  have he : (k:ℝ)*(q*(1/√d)) = ((k*q:ℕ):ℝ)/√d := by push_cast; ring
  have hir : Irrational ((k:ℝ)*(q*(1/√d))) := he.symm ▸ hi.natCast_div (Nat.mul_pos hk hq).ne'
  rw [residue_test hk (by positivity) hir,he,sqrt_floor _ _ hd]

lemma score_round (n e : ℕ) :
    let W := 16384*n / (e+1)
    (W:ℝ)/16384 ≤ (n:ℝ)/((e:ℝ)+1) ∧
      (n:ℝ)/((e:ℝ)+1) ≤ (W:ℝ)/16384 + 1/16384 := by
  intro W
  have h1 : ((e:ℝ)+1)*W ≤ 16384*n := by exact_mod_cast Nat.mul_div_le (16384*n) (e+1)
  have h2 : 16384*(n:ℝ) < ((e:ℝ)+1)*(W+1) := by
    exact_mod_cast Nat.lt_mul_div_succ (16384*n) (Nat.succ_pos e)
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · rw [← add_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

lemma diff_pos (i : ℕ) (hi : 0 < i) :
    1/(i:ℝ) - 1/((i:ℝ)+1) = 1/((i:ℝ)*(i+1)) := by
  have h : (0:ℝ) < i := by exact_mod_cast hi
  field_simp
  ring

lemma total_round (K : ℕ) (hK : 1024 < K) :
    (∑ i ∈ Ioc 1024 K, (1/(i:ℝ) - 1/((i:ℝ)+1))) ≤ 1 := by
  have e : Ioc 1024 K = Ico 1025 (K+1) := by
    ext i
    rw [mem_Ioc,mem_Ico]
    omega
  have h := sum_Ico_sub (fun i : ℕ => 1/(i:ℝ)) (show 1025 ≤ K+1 by omega)
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h
  rw [e]
  rw [sum_sub_distrib] at h ⊢
  linarith [show (0:ℝ) ≤ 1/((K:ℝ)+1) by positivity]

lemma fiber_round {J : Finset ℕ} {D : ℝ} (h : ∀ i ∈ J, 0 < i ∧ D ≤ 1/(i:ℝ)) :
    let W := 16384*J.card / (J.sup id+1)
    J.card*D ≤ (W:ℝ)/16384 + 1/16384 +
        ∑ i ∈ J, (1/(i:ℝ)-1/((i:ℝ)+1)) := by
  intro W
  obtain hJ|hJ := J.eq_empty_or_nonempty
  · subst J
    unfold W
    norm_num
  let e := J.sup id
  have he : e ∈ J := by
    obtain ⟨i,hi,hie⟩ := sup_mem_of_nonempty (f:=id) hJ
    change i = e at hie
    exact hie ▸ hi
  obtain ⟨hp,hu⟩ := h e he
  have he' : (0:ℝ) < e := by exact_mod_cast hp
  have a (i : ℕ) (hi : i ∈ J) :
      D-1/((e:ℝ)+1) ≤ 1/(i:ℝ)-1/((i:ℝ)+1) := by
    apply (sub_le_sub hu (le_refl (1/((e:ℝ)+1)))).trans
    rw [diff_pos _ hp,diff_pos _ (h _ hi).1]
    have hp' : (0:ℝ) < i := by exact_mod_cast (h _ hi).1
    have le : (i:ℝ) ≤ e := by exact_mod_cast (show i ≤ e from le_sup (f:=id) hi)
    gcongr
  have b := sum_le_sum a
  rw [sum_const,nsmul_eq_mul,mul_sub,← mul_div_assoc,mul_one] at b
  have c : (J.card:ℝ)/((e:ℝ)+1) ≤ (W:ℝ)/16384 + 1/16384 := (score_round _ _).2
  linarith

lemma fiber_lower {D : ℕ → ℝ} {Q : ℕ → ℕ}
    (hQ : ∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j)
    (hd : ∀ q, 0 ≤ D q) (K q : ℕ) :
    let J := (Ioc 1024 K).filter fun k => Q k = q
    let W := 16384*J.card / (J.sup id+1)
    (W:ℝ)/16384 ≤ J.card*D q + (if q = Q K then 1 else 0) := by
  intro J W
  let e := J.sup id
  apply (score_round J.card e).1.trans
  obtain h|h := J.eq_empty_or_nonempty
  · rw [h,card_empty,Nat.cast_zero,zero_div,zero_mul,zero_add]
    split <;> norm_num
  have he : e ∈ J := by
    obtain ⟨i,hi,hie⟩ := sup_mem_of_nonempty (f:=id) h
    change i = e at hie
    exact hie ▸ hi
  obtain ⟨hem,heq⟩ := mem_filter.mp he
  obtain ⟨hel,heu⟩ := mem_Ioc.mp hem
  have hep : 0 < e := by omega
  have her : (0:ℝ) < e := by exact_mod_cast hep
  have hr : 0 < (e:ℝ)+1 := add_pos her one_pos
  rw [div_le_iff₀ hr]
  split
  · have sub : J ⊆ range (e+1) := fun i hi =>
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
    have hc : J.card ≤ e+1 := by simpa using card_le_card sub
    have hc' : (J.card:ℝ) ≤ (e:ℝ)+1 := by exact_mod_cast hc
    apply hc'.trans
    exact le_mul_of_one_le_left hr.le (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hd q)))
  · rename_i hne
    have heK : e < K := lt_of_le_of_ne heu (fun eq => hne (heq.symm.trans (congrArg Q eq)))
    have hne' : Q (e+1) ≠ q := by
      intro eq
      have hm : e+1 ∈ J := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,heK⟩,eq⟩
      have : e+1 ≤ e := le_sup (f:=id) hm
      omega
    obtain ⟨hpos,hi,hm⟩ := hQ (e+1) (by omega)
    have hlt : q < Q (e+1) := lt_of_not_ge fun he' => by
      have hlt' : Q (e+1) < Q e := (lt_of_le_of_ne he' hne').trans_eq heq.symm
      apply hi.not_ge
      apply le_trans _ ((hQ e hep).2.2 _ hpos hlt')
      push_cast
      exact one_div_le_one_div_of_le her (by linarith)
    have qp : 0 < q := (hQ e hep).1.trans_eq heq
    have hh := hm q qp hlt
    rw [Nat.cast_add,Nat.cast_one,div_le_iff₀ hr] at hh
    rw [add_zero,mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hh

lemma scalar_sign (R : Finset ℕ) (V F W : ℕ → ℕ) (M E : ℕ → ℝ) (last : ℕ)
    (hs : (∑ q ∈ R, if V q ≤ F q then W q else 0) ≤
      (∑ q ∈ R, if V q ≤ F q then 0 else W q) + 16 * R.card)
    (he : ∀ q ∈ R, 0 ≤ E q)
    (hu : ∀ q ∈ R, M q ≤ (W q:ℝ)/16384 + 1/16384 + E q)
    (hl : ∀ q ∈ R, (W q:ℝ)/16384 ≤ M q + (if q = last then 1 else 0))
    (ht : (∑ q ∈ R, E q) ≤ 1) :
    (∑ q ∈ R, if V q ≤ F q then M q else -M q) ≤ 17*(R.card:ℝ)/16384 + 2 := by
  have h : (∑ q ∈ R, if V q ≤ F q then (W q:ℝ) else 0) ≤
      (∑ q ∈ R, if V q ≤ F q then 0 else (W q:ℝ)) + 16 * (R.card:ℝ) := by
    exact_mod_cast hs
  have a : (∑ q ∈ R, if q = last then (1:ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']
    split <;> norm_num
  have b (q : ℕ) (hq : q ∈ R) :
      (if V q ≤ F q then M q else -M q) ≤
      ((if V q ≤ F q then (W q:ℝ) else 0) - (if V q ≤ F q then 0 else (W q:ℝ)))/16384 +
      1/16384 + E q + (if q = last then 1 else 0) := by
    have u := hu q hq
    have l := hl q hq
    have e := he q hq
    split_ifs at * <;> linarith
  have c := sum_le_sum b
  simp only [sum_add_distrib,sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul] at c
  linarith

lemma filter_sign {L y M t : ℝ} (hn : 0 ≤ M) (hu : M ≤ 1)
    (hl : L*(1+t) ≤ t) (ht : 0 ≤ t) :
    (if L*(1+|y|) ≤ |y| then (if y < 0 then M else -M) else 0) ≤
      (if y ≤ 0 then M else -M) + (if 0 < y ∧ y ≤ t then 1 else 0) := by
  have good (h : t < y) : L*(1+|y|) ≤ |y| := by
    rw [abs_of_pos (ht.trans_lt h)]
    have hL : L ≤ 1 := by nlinarith
    nlinarith
  by_cases h : t < y
  · rw [if_pos (good h),if_neg (not_lt.mpr (ht.trans h.le)),
      if_neg (not_le.mpr (ht.trans_lt h)),if_neg (fun h' => h.not_ge h'.2)]
    simp
  · split_ifs <;> grind

lemma below_grid {L y M t : ℝ} (hn : 0 ≤ M) (hl : t < L*(1+t))
    (lc : L ≤ 1277/1278) (ht : -t < y) :
    (if L*(1+|y|) ≤ |y| then (if y < 0 then M else -M) else 0) ≤ 0 := by
  split
  · rename_i hf
    split
    · rename_i hy
      rw [abs_of_neg hy] at hf
      nlinarith
    · linarith
  · exact le_rfl

lemma test_all (C : ℕ) (R : Finset ℕ) (V F : ℕ → ℕ) (M Y : ℕ → ℝ)
    (hm : ∀ q ∈ R, 0 ≤ M q ∧ M q ≤ 1)
    (hy : ∀ q ∈ R, (V q ≤ F q ↔ Y q ≤ 0) ∧
      (∀ t : ℕ, F q < V q + t*(q-1) ↔ -(t:ℝ) < Y q) ∧
      ∀ t : ℕ, V q ≤ F q + t*(q-1) ↔ Y q ≤ t)
    (hs : (∑ q ∈ R, if V q ≤ F q then M q else -M q) ≤ 17*(R.card:ℝ)/16384 + 2)
    (hw : ∃ t : ℕ, t ≤ 1277 ∧
      (t = 1277 ∨ ∀ q ∈ R, F q < V q + t*(q-1)) ∧
      1024 * (R.filter fun q => F q < V q ∧ V q ≤ F q + t*(q-1)).card ≤ R.card + 1024*C)
    {L : ℝ} (hl : L ≤ 1277/1278) :
    (∑ q ∈ R, if L*(1+|Y q|) ≤ |Y q| then (if Y q < 0 then M q else -M q) else 0) ≤
      33*(R.card:ℝ)/16384 + 2 + C := by
  obtain ⟨t,_,hneg,hcount⟩ := hw
  rcases le_or_gt (L*(1+t)) (t:ℝ) with h|h
  · let P := fun q => F q < V q ∧ V q ≤ F q + t*(q-1)
    have e : 1024 * ((R.filter P).card:ℝ) ≤ R.card + 1024*(C:ℝ) := by exact_mod_cast hcount
    have f : (∑ q ∈ R, if P q then (1:ℝ) else 0) ≤ (R.card:ℝ)/1024 + C := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      linarith
    have point (q : ℕ) (hq : q ∈ R) :
        (if L*(1+|Y q|) ≤ |Y q| then (if Y q < 0 then M q else -M q) else 0) ≤
        (if V q ≤ F q then M q else -M q) + (if P q then 1 else 0) := by
      obtain ⟨ha,_,hb⟩ := hy q hq
      have pe : P q ↔ 0 < Y q ∧ Y q ≤ t := by
        unfold P
        rw [← not_le,ha,not_le,hb]
      simp only [ha,pe]
      exact filter_sign (hm q hq).1 (hm q hq).2 h (Nat.cast_nonneg _)
    apply (sum_le_sum point).trans
    rw [sum_add_distrib]
    linarith
  · have below : ∀ q ∈ R, -(t:ℝ) < Y q := by
      rcases hneg with he|he
      · subst t
        norm_num at h
        linarith
      · exact fun q hq => ((hy q hq).2.1 t).mp (he q hq)
    have aux (q : ℕ) (hq : q ∈ R) := below_grid (hm q hq).1 h hl (below q hq)
    exact (sum_nonpos aux).trans (by positivity)

lemma trim_endpoint (f : ℕ → ℝ) (A K : ℕ) (ha : 1024 ≤ A) (hk : A ≤ K)
    (hk' : K ≤ 2*A) (hf : ∀ k, A < k → -(1/(k:ℝ)) ≤ f k) :
    (∑ k ∈ Ioc 1024 A, f k) ≤ (∑ k ∈ Ioc 1024 K, f k) + 1 := by
  have hp : (0:ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have he : (-1:ℝ) ≤ ∑ k ∈ Ioc A K, f k := by
    have h (k : ℕ) (hm : k ∈ Ioc A K) : -(1/(A:ℝ)) ≤ f k := by
      have h' := (mem_Ioc.mp hm).1
      exact (neg_le_neg (one_div_le_one_div_of_le hp (by exact_mod_cast h'.le))).trans (hf k h')
    apply le_trans _ (sum_le_sum h)
    rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_neg,neg_le_neg_iff,
      ← mul_div_assoc,mul_one,div_le_iff₀ hp,one_mul]
    exact_mod_cast (show K-A ≤ A by omega)
  rw [← Ioc_union_Ioc_eq_Ioc ha hk,sum_union (by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact (mem_Ioc.mp hj).1.not_ge (mem_Ioc.mp hi).2)]
  linarith

lemma choose_scale {B K : ℕ} (hk : 8*2^(B+1) < K) :
    ∃ m > B, 8*2^m ≤ K ∧ K ≤ 2*(8*2^m) := by
  have hp : 0 < K := lt_trans (by positivity) hk
  have hb : 2^(3+(B+1)) ≤ K := by rw [pow_add]; exact hk.le
  have ht : 3+(B+1) ≤ K.log2 := by
    by_contra! h
    have : 2^(K.log2+1) ≤ 2^(3+(B+1)) := Nat.pow_le_pow_right (by decide) h
    exact (Nat.lt_log2_self (n:=K)).not_ge (this.trans hb)
  let m := K.log2-3
  have he : 8*2^m = 2^K.log2 := by
    rw [show (8:ℕ) = 2^3 by decide, ← pow_add, show 3+m = K.log2 by omega]
  refine ⟨m,by omega,?_,?_⟩
  · rw [he]
    exact Nat.log2_self_le hp.ne'
  · rw [he,mul_comm,← pow_succ]
    exact Nat.lt_log2_self.le

lemma test_at_radius (Q : ℕ → ℕ) (D Y : ℕ → ℝ) (K : ℕ) (L : ℝ) :
    let I := Ioc 1024 K
    let R := I.image Q
    let M := fun q => (((I.filter fun k => Q k = q).card:ℝ)*D q)
    (∑ k ∈ I, if L*(1+|Y (Q k)|) ≤ |Y (Q k)| then
      (if Y (Q k) < 0 then D (Q k) else -D (Q k)) else 0) =
    ∑ q ∈ R, if L*(1+|Y q|) ≤ |Y q| then (if Y q < 0 then M q else -M q) else 0 := by
  intro I R M
  have hm (k : ℕ) (hk : k ∈ I) : Q k ∈ R := mem_image_of_mem Q hk
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun q hq => ?_
  let J := I.filter fun k => Q k = q
  have e : (∑ k ∈ J, if L*(1+|Y (Q k)|) ≤ |Y (Q k)| then
      (if Y (Q k) < 0 then D (Q k) else -D (Q k)) else 0) =
      ∑ _k ∈ J, if L*(1+|Y q|) ≤ |Y q| then (if Y q < 0 then D q else -D q) else 0 := by
    exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]
  rw [e,sum_const, nsmul_eq_mul]
  unfold M
  split_ifs <;> simp only [J,mul_neg,mul_zero]

lemma transfer_at_endpoint (D Y : ℕ → ℝ) (Q V F : ℕ → ℕ)
    (hQ : ∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j)
    (hd : ∀ q, 0 ≤ D q)
    (K C : ℕ) (hK : 1024 < K)
    (hy : ∀ q ∈ (Ioc 1024 K).image Q, (V q ≤ F q ↔ Y q ≤ 0) ∧
      (∀ t : ℕ, F q < V q + t*(q-1) ↔ -(t:ℝ) < Y q) ∧
      ∀ t : ℕ, V q ≤ F q + t*(q-1) ↔ Y q ≤ t)
    (hmass : ∀ q : ℕ, (((Ioc 1024 K).filter fun i => Q i = q).card:ℝ)*D q ≤ 1)
    {L : ℝ} (hl : L ≤ 1277/1278) :
    let I := Ioc 1024 K
    let R := I.image Q
    let J := fun q => I.filter fun k => Q k = q
    let W := fun q => 16384 * (J q).card / ((J q).sup id + 1)
    (∑ q ∈ R, if V q ≤ F q then W q else 0) ≤
      (∑ q ∈ R, if V q ≤ F q then 0 else W q) + 16 * R.card →
    (∃ t : ℕ, t ≤ 1277 ∧
      (t = 1277 ∨ ∀ q ∈ R, F q < V q + t*(q-1)) ∧
      1024 * (R.filter fun q => F q < V q ∧ V q ≤ F q + t*(q-1)).card ≤ R.card + 1024*C) →
    (∑ k ∈ I, if L*(1+|Y (Q k)|) ≤ |Y (Q k)| then
      (if Y (Q k) < 0 then D (Q k) else -D (Q k)) else 0) ≤
      33*(R.card:ℝ)/16384 + 2 + C := by
  intro I R J W hs hw
  let M := fun q => ((J q).card:ℝ)*D q
  let E := fun q => ∑ k ∈ J q, (1/(k:ℝ)-1/((k:ℝ)+1))
  have pos (q : ℕ) (k : ℕ) (hk : k ∈ J q) : 0 < k ∧ D q ≤ 1/(k:ℝ) := by
    obtain ⟨hi,he⟩ := mem_filter.mp hk
    have hp : 0 < k := lt_trans (by decide) (mem_Ioc.mp hi).1
    exact ⟨hp, he ▸ (hQ k hp).2.1.le⟩
  have aux : ∀ k ∈ I, Q k ∈ R := fun _ hk => mem_image_of_mem Q hk
  have etot : (∑ q ∈ R, E q) ≤ 1 := by
    unfold E J
    rw [sum_fiberwise_of_maps_to aux]
    exact total_round K hK
  have epos (q : ℕ) (_ : q ∈ R) : 0 ≤ E q := by
    apply sum_nonneg
    intro k hk
    have h : (0:ℝ) < k := by exact_mod_cast (pos q k hk).1
    rw [diff_pos _ (pos q k hk).1]
    exact one_div_nonneg.mpr (mul_pos h (add_pos h one_pos)).le
  have h := scalar_sign R V F W M E (Q K) hs epos
    (fun q _ => fiber_round (pos q)) (fun q _ => fiber_lower hQ hd K q) etot
  rw [test_at_radius Q D Y K L]
  exact test_all C R V F M Y (fun q _ => ⟨mul_nonneg (Nat.cast_nonneg _) (hd q),hmass q⟩)
    hy h hw hl

set_option maxHeartbeats 800000 in
lemma from_scores (D Y : ℕ → ℝ) (Q V F : ℕ → ℕ)
    (hQ : ∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j)
    (hd : ∀ q, 0 ≤ D q)
    (hy : ∀ k, 1024 < k →
      let q := Q k
      (V q ≤ F q ↔ Y q ≤ 0) ∧
      (∀ t : ℕ, F q < V q + t*(q-1) ↔ -(t:ℝ) < Y q) ∧
      ∀ t : ℕ, V q ≤ F q + t*(q-1) ↔ Y q ≤ t)
    (hp : ∀ K m : ℕ, K ≤ 2*(8*2^m) → ((Ioc 1024 K).image Q).card ≤ 8*m+32)
    (hmass : ∀ K q : ℕ, (((Ioc 1024 K).filter fun i => Q i = q).card:ℝ)*D q ≤ 1)
    (hs : ∀ B : ℕ, ∃ K > B,
      let I := Ioc 1024 K
      let R := I.image Q
      let W := fun q =>
        let J := I.filter fun k => Q k = q
        16384 * J.card / (J.sup id + 1)
      (∑ q ∈ R, if V q ≤ F q then W q else 0) ≤
        (∑ q ∈ R, if V q ≤ F q then 0 else W q) + 16 * R.card)
    (hw : ∃ C : ℕ, ∀ K : ℕ,
      let R := (Ioc 1024 K).image Q
      ∃ t : ℕ, t ≤ 1277 ∧
        (t = 1277 ∨ ∀ q ∈ R, F q < V q + t*(q-1)) ∧
        1024 * (R.filter fun q => F q < V q ∧ V q ≤ F q + t*(q-1)).card ≤ R.card + 1024*C) :
    ∀ B : ℕ, ∃ m > B,
      let L := fun j : ℕ => (((j:ℝ)+1/2)/128) ^ ((5:ℝ)⁻¹)
      let I : Finset ℕ := Ioc 1024 (8*2^m)
      ∀ j ∈ range 128, (∑ k ∈ I.filter (fun k => L j * (1+|Y (Q k)|) ≤ |Y (Q k)|),
        (if Y (Q k) < 0 then D (Q k) else -D (Q k))) ≤ (m:ℝ)/50 := by
  intro B
  obtain ⟨C,hw⟩ := hw
  let A := max B (1000*(C+1))
  obtain ⟨K,hK,hscore⟩ := hs (8*2^(A+1))
  obtain ⟨m,hm,lo,up⟩ := choose_scale hK
  obtain ⟨mb,ml⟩ := max_lt_iff.mp hm
  have ha : 1024 ≤ 8*2^m := by
    have hh : 2^7 ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ke : 1024 < K := by
    have hh : 2^8 ≤ 2^(A+1) := Nat.pow_le_pow_right (by decide) (by unfold A; omega)
    omega
  refine ⟨m,mb,?_⟩
  intro L I j hj
  let f := fun k : ℕ => if L j*(1+|Y (Q k)|) ≤ |Y (Q k)| then
    (if Y (Q k) < 0 then D (Q k) else -D (Q k)) else 0
  have hf (k : ℕ) (hk' : 8*2^m < k) : -(1/(k:ℝ)) ≤ f k := by
    have h := (hQ k (by omega)).2.1
    have hh := hd (Q k)
    unfold f
    split_ifs <;> linarith
  have atK : (∑ k ∈ Ioc 1024 K, f k) ≤ 33*(((Ioc 1024 K).image Q).card:ℝ)/16384 + 2 + C := by
    refine transfer_at_endpoint D Y Q V F hQ hd K C ke ?_ (hmass K)
      (grid_cap hj) hscore (hw K)
    intro q hq
    obtain ⟨k,hk',rfl⟩ := mem_image.mp hq
    exact hy k (mem_Ioc.mp hk').1
  rw [sum_filter]
  apply (trim_endpoint f _ _ ha lo up hf).trans
  have hc : (((Ioc 1024 K).image Q).card:ℝ) ≤ 8*m+32 := by exact_mod_cast hp K m up
  have ml' : (1000:ℝ)*(C+1) < m := by exact_mod_cast ml
  linarith [Nat.cast_nonneg (α:=ℝ) C]

lemma nearest_dvd (d q k : ℕ) (hd : 0 < d) (hq : 0 < q) (hk : 0 < k)
    (hi : Irrational (√(d:ℝ))) :
    let x := (q:ℝ)*(1/√d)
    |x-⌊x+1/2⌋| < 1/(k:ℝ) ↔
      k ∣ Nat.sqrt ((k*q)^2/d) ∨ k ∣ Nat.sqrt ((k*q)^2/d)+1 := by
  intro x
  rw [← near_sqrt d q k hd hq hk hi]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨z,hz⟩
    exact (round_nearest x z).trans_lt hz

lemma arith_return :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ D j < 1/(k:ℝ)}
  let near := fun d q k : ℕ =>
    let n := Nat.sqrt ((k*q)^2/d)
    k ∣ n ∨ k ∣ n+1
  (fun k => sInf {q : ℕ | 0 < q ∧ 0 < k ∧ near 2 q k ∧ near 3 q k}) = Q := by
  intro a b u D Q near
  funext k
  by_cases hk : 0 < k
  · unfold Q
    apply congrArg sInf
    ext q
    simp only [Set.mem_ofPred_eq,hk,true_and]
    refine and_congr_right fun hq => ?_
    unfold D
    rw [max_lt_iff]
    have h₂ := nearest_dvd 2 q k (by decide) hq hk
      (irrational_sqrt_natCast_iff.mpr (by decide +kernel))
    have h₃ := nearest_dvd 3 q k (by decide) hq hk
      (irrational_sqrt_natCast_iff.mpr (by decide +kernel))
    simpa only [u,a,b,near,Nat.cast_ofNat] using (and_congr h₂ h₃).symm
  · have e : k = 0 := by omega
    subst k
    have h (j : ℕ) : 0 ≤ D j := (abs_nonneg _).trans (le_max_left _ _)
    simp [Q,fun j => (h j).not_gt]

lemma image_size (a b : ℝ) (Q : ℕ → ℕ) :
    let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
    let D := fun i => max |u a i| |u b i|
    (∀ k : ℕ, 0 < k → 0 < Q k ∧ D (Q k) < 1/(k:ℝ) ∧
      ∀ j : ℕ, 0 < j → j < Q k → 1/(k:ℝ) ≤ D j) →
    (∀ k, 1024 < k → 1 < Q k) →
    ∀ K m : ℕ, K ≤ 2*(8*2^m) → ((Ioc 1024 K).image Q).card ≤ 8*m+32 := by
  intro u D hQ hbig K m hK
  let R := (Ioc 1024 K).image Q
  let w := fun q => if q ∈ R then (1:ℝ) else 0
  have strict (q : ℕ) (hq : 0 < w q) : ∀ j, 0 < j → j < q → D q < D j := by
    have hm : q ∈ R := by
      by_contra h
      simp only [w,if_neg h,lt_self_iff_false] at hq
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    obtain ⟨_,lo,hi⟩ := hQ k (lt_trans (by decide) (mem_Ioc.mp hk).1)
    exact fun j hj hl => lo.trans_le (hi j hj hl)
  have n := pack_many (pack a b w strict) 0 (8+m+m)
  rw [pow_zero,zero_add] at n
  have sub : R ⊆ (Ioc 1 (2^(8+m+m))).filter (fun i => 0 < w i) := by
    intro q hq
    have hw : 0 < w q := by rw [show w q = 1 from if_pos hq]; norm_num
    refine mem_filter.mpr ⟨?_,hw⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hk
    refine mem_Ioc.mpr ⟨hbig k hl,?_⟩
    have kp : 0 < k := lt_trans (by decide) hl
    obtain ⟨r,hr,hr',⟨s,hs⟩,⟨t,ht⟩⟩ := joint a b k kp
    have h : D r < 1/(k:ℝ) := max_lt ((round_nearest _ s).trans_lt hs)
      ((round_nearest _ t).trans_lt ht)
    have le : Q k ≤ r := le_of_not_gt fun hq => h.not_ge ((hQ k kp).2.2 _ hr hq)
    apply le.trans (hr'.trans _)
    have hle := hu.trans hK
    apply (Nat.mul_le_mul hle hle).trans
    rw [pow_add,pow_add]
    apply le_of_eq
    ring
  exact (card_le_card sub).trans (n.trans (by omega))

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ D j < 1/(k:ℝ)}
  let hit := fun i : ℕ =>
    ⌊i*a⌋ < ⌊(i+1:ℕ)*a⌋ ∧ ⌊i*b⌋ < ⌊(i+1:ℕ)*b⌋
  let Y := fun q : ℕ => 2*(∑ i ∈ range q, (Nat.count hit i : ℝ)) / ((q:ℝ)-1) - q*a*b
  let near := fun d q k : ℕ =>
    let n := Nat.sqrt ((k*q)^2/d)
    k ∣ n ∨ k ∣ n+1
  let Q' := fun k => sInf {q : ℕ | 0 < q ∧ 0 < k ∧ near 2 q k ∧ near 3 q k}
  let hit' := fun i : ℕ => Nat.sqrt (i^2/2) < Nat.sqrt ((i+1)^2/2) ∧
    Nat.sqrt (i^2/3) < Nat.sqrt ((i+1)^2/3)
  let V := fun q => 2 * ∑ i ∈ range q, Nat.count hit' i
  let F := fun q : ℕ => Nat.sqrt ((q*(q-1))^2/6)
  obtain ⟨_,hQ,hbig,_⟩ := return_geometry
  have hd (q : ℕ) : 0 ≤ D q := (abs_nonneg _).trans (le_max_left _ _)
  have he : Q' = Q := arith_return
  have eq (i : ℕ) : hit i ↔ hit' i := by
    simpa only [hit,hit',a,b,Nat.cast_ofNat] using
      and_congr (jump_iff i 2 (by decide)) (jump_iff i 3 (by decide))
  have hc (n : ℕ) : Nat.count hit' n = Nat.count hit n := by
    rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
    exact congrArg Finset.card (filter_congr fun i _ => (eq i).symm)
  have hy (k : ℕ) (hk : 1024 < k) :
      let q := Q k
      (V q ≤ F q ↔ Y q ≤ 0) ∧
      (∀ t : ℕ, F q < V q + t*(q-1) ↔ -(t:ℝ) < Y q) ∧
      ∀ t : ℕ, V q ≤ F q + t*(q-1) ↔ Y q ≤ t := by
    intro q
    have hh := ordinate q (∑ i ∈ range q, Nat.count hit' i) (hbig k hk)
    unfold V Y F
    simp only [hc,Nat.cast_sum,a,b] at hh ⊢
    exact hh
  refine from_scores D Y Q V F hQ hd hy (image_size a b Q hQ hbig)
    (fiber_limit hQ) ?_ ?_
  · rw [← he]
    exact h1
  · rw [← he]
    exact h2

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H2_R1_H2_R1
