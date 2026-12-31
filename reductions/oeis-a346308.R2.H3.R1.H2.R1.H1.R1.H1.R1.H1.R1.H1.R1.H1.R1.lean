import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset Real
open scoped Classical
open OMA.R_oeis_a346308_R2_H3_R1_H2_R1

/-!
## A single table of integer minima

Fix n and put M = 4^n. Two integer strides give the values V(i) for 1 ≤ i ≤ M.
They are the integer parts of M times the maximum of the distances of
i/√2 and i/√3 to the nearest integer. Let p(i) be the minimum before i,
starting at M. We use only strict decreases v = V(i) < p(i) with
2^n ≤ v and 2^(n/2) v < M, where n/2 is rounded down.

When the least denominator changes between k and k+21100, take the
integer value v of its distance at the fixed scale M. Charge the first
index i attaining v. This ensures a strict decrease even if two different
denominators have the same rounded distance.

In units of 65536 ticks per logarithm to base two, a charged tick lies
below log₂(M/v). The later failure places it above log₂(M/(v+1))
minus 21101 ticks. Minimality places it above log₂(M/(p(i)+1))
minus one tick. These lower bounds yield a cap of 21102 and a saving
depending only on v and p(i). To make the saving integral, use
log(u/v) ≤ (u-v)/√(u v) for the natural logarithm, with u = p(i)+1.
The saving vanishes for 5v ≤ 4u.

H1 bounds the number of strict decreases. H2 bounds the aggregate
saving on small decreases. These open estimates use only integer
arithmetic at one scale. For n ≥ 300000 the resulting margin of
0.8508 n ticks covers the three units lost at the window endpoints.
-/

-- The mesh bounds, least_hit and the residual lemmas below are from
-- https://github.com/lefttosolve2/open-math-agents/pull/417312
-- Credit: @MonMothma1ABY
private lemma round_factor (z m : ℕ) (hm : 2*z ≤ m+1) :
    ((m:ℝ)+1)^z ≤ 2 * (m:ℝ)^z := by
  let a : ℝ := (m:ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 2*(z:ℝ) ≤ a := by dsimp [a]; exact_mod_cast hm
  have hi : -2 ≤ -(1/a) := by
    have h : 1/a ≤ 2 := (div_le_iff₀ ha).mpr (by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) m])
    linarith
  have hd : 1/2 ≤ 1 + (z:ℝ) * -(1/a) := by
    field_simp
    linarith
  have he := hd.trans (one_add_mul_le_pow hi z)
  have he' := mul_le_mul_of_nonneg_right he (pow_nonneg ha.le z)
  rw [← mul_pow,show (1 + -(1/a))*a = (m:ℝ) by field_simp; dsimp [a]; ring] at he'
  change a^z ≤ 2*(m:ℝ)^z
  linarith

private lemma mesh_bounds (z k : ℕ) (hz : 0 < z) (hk : 17*z ≤ k) (hb : 2*z ≤ 2^17) :
    let m := Nat.nthRoot z (2^k) + 1
    0 < m ∧ 2^k < m^z ∧ m^z ≤ 2^(k+1) ∧ (∀ n : ℕ, k+1 ≤ n*z → m ≤ 2^n) := by
  let r := Nat.nthRoot z (2^k)
  intro m
  have hm : 2^k < m^z := (Nat.nthRoot_lt_iff hz.ne').mp (Nat.lt_succ_self _)
  have hp : r^z ≤ 2^k := (Nat.le_nthRoot_iff hz.ne').mp le_rfl
  have hh : (2^17:ℕ) < m := by
    apply (Nat.pow_lt_pow_iff_left hz.ne').mp
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) hk).trans_lt hm
  have hf : (r+1)^z ≤ 2*r^z := by
    exact_mod_cast round_factor z r (hb.trans hh.le)
  have hu : m^z ≤ 2^(k+1) := by
    rw [pow_succ, mul_comm]
    exact hf.trans (Nat.mul_le_mul_left _ hp)
  refine ⟨Nat.succ_pos _,hm,hu,?_⟩
  intro n hn
  apply (Nat.pow_le_pow_iff_left hz.ne').mp
  rw [← pow_mul]
  exact hu.trans (Nat.pow_le_pow_right (by decide) hn)

private lemma ticks (z k m : ℕ) (hm : 0 < m)
    (hl : 2^k < m^z) (hu : m^z ≤ 2^(k+1)) :
    (k:ℝ) < logb 2 m * (z:ℝ) ∧ logb 2 m * (z:ℝ) ≤ (k:ℝ)+1 := by
  have hl' : (2:ℝ)^k < (m:ℝ)^z := by exact_mod_cast hl
  have hu' : (m:ℝ)^z ≤ (2:ℝ)^(k+1) := by exact_mod_cast hu
  have h1 := Real.logb_lt_logb (b:=2) (by norm_num) (by positivity) hl'
  have h2 := (Real.logb_le_logb (b:=2) (by norm_num) (by positivity) (by positivity)).mpr hu'
  have h : logb 2 2 = 1 := by
    rw [Real.logb,div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  rw [Real.logb_pow,Real.logb_pow,h,mul_one,mul_comm (z:ℝ)] at h1 h2
  exact ⟨h1,by push_cast at h2; exact h2⟩

-- The Dirichlet witness proves that the inserted value is never selected.
private lemma least_hit (D : ℕ → ℝ) (V : ℕ → ℕ → ℕ)
    (hit : ∀ m : ℕ, 0 < m → ∃ q ∈ Ioc 0 (m*m), (m:ℝ)*D q < 1)
    (bin : ∀ m q : ℕ, 0 < m → 0 < q → (V m q = 0 ↔ (m:ℝ)*D q < 1))
    (m : ℕ) (hm : 0 < m) :
    let S := (Ioc 0 (m*m)).filter (fun q => V m q = 0)
    let q := (insert (m*m+1) S).min' (insert_nonempty _ _)
    0 < q ∧ q ≤ m*m ∧ (m:ℝ)*D q < 1 ∧
      ∀ i : ℕ, 0 < i → i < q → ¬ (m:ℝ)*D i < 1 := by
  intro S q
  obtain ⟨j,hj,h⟩ := hit m hm
  have hmem : j ∈ S := mem_filter.mpr ⟨hj,(bin m j hm (mem_Ioc.mp hj).1).mpr h⟩
  have hq : q ≤ m*m :=
    ((insert (m*m+1) S).min'_le j (mem_insert_of_mem hmem)).trans (mem_Ioc.mp hj).2
  have hqmem : q ∈ insert (m*m+1) S := min'_mem _ _
  have hs := (mem_insert.mp hqmem).resolve_left (by omega)
  obtain ⟨hq',hv⟩ := mem_filter.mp hs
  have hqp := (mem_Ioc.mp hq').1
  refine ⟨hqp,hq,(bin m q hm hqp).mp hv,?_⟩
  intro i hi hiq h'
  have hiS : i ∈ S := mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hi,hiq.le.trans hq⟩,(bin m i hm hi).mpr h'⟩
  exact hiq.not_ge ((insert (m*m+1) S).min'_le i (mem_insert_of_mem hiS))

private lemma scaled_root_bin (n M q : ℕ) (hn : 0 < n) :
    let v := Nat.sqrt ((M*q)^2 / n)
    (v:ℝ) ≤ (M:ℝ) * (q * (1/√(n:ℝ))) ∧
      (M:ℝ) * (q * (1/√(n:ℝ))) < v + 1 := by
  intro v
  have hlo : v^2 * n ≤ (M*q)^2 :=
    (Nat.le_div_iff_mul_le hn).mp (by rw [sq]; exact Nat.sqrt_le _)
  have hhi : (M*q)^2 < (v+1)^2 * n :=
    (Nat.div_lt_iff_lt_mul hn).mp (by rw [sq (v+1)]; exact Nat.lt_succ_sqrt _)
  have hlo' : (v:ℝ)^2 * n ≤ ((M:ℝ)*q)^2 := by exact_mod_cast hlo
  have hhi' : ((M:ℝ)*q)^2 < ((v:ℝ)+1)^2 * n := by exact_mod_cast hhi
  rw [← mul_assoc, ← div_eq_mul_one_div]
  have hp : 0 < √(n:ℝ) := by positivity
  rw [le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rwa [mul_pow (_+1 : ℝ), Real.sq_sqrt (by positivity)]

private lemma scaled_fold (M v : ℕ) (hM : 0 < M) (x : ℝ) (h : (v:ℝ) < M*x)
    (h' : (M:ℝ)*x < v + 1) :
    let r := v % M
    let t := min r (M - 1 - r)
    (t:ℝ) < M * |x - ⌊x + 1/2⌋| ∧ M * |x - ⌊x + 1/2⌋| < t + 1 := by
  intro r t
  let m := v / M
  have hr : r < M := Nat.mod_lt _ hM
  have hc : (↑(M - 1 - r) : ℝ) + 1 + r = (M:ℝ) := by
    exact_mod_cast (show M - 1 - r + 1 + r = M by omega)
  have hv : (r:ℝ) + M * (m:ℝ) = v := by exact_mod_cast Nat.mod_add_div v M
  have hp : (0:ℝ) < M := by positivity
  let y := (M:ℝ) * (x - m)
  have h1 : (r:ℝ) < y := by dsimp only [y]; linarith
  have h2 : y < r + 1 := by dsimp only [y]; linarith
  have h3 : (↑(M-1-r):ℝ) < M - y := by linarith
  have h4 : (M:ℝ) - y < ↑(M-1-r) + 1 := by linarith
  have hx : (m:ℝ) < x := by
    apply lt_of_mul_lt_mul_left _ hp.le
    dsimp only [y] at h1
    linarith [(Nat.cast_nonneg (α:=ℝ) r)]
  have hx' : x < (m:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    dsimp only [y] at h3
    linarith [(Nat.cast_nonneg (α:=ℝ) (M-1-r))]
  have he : (M:ℝ) * |x - ⌊x + 1/2⌋| = min y (M-y) := by
    by_cases hmid : x < (m:ℝ)+1/2
    · have hz : ⌊x + 1/2⌋ = (m:ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [hz,Int.cast_natCast, abs_of_pos (by linarith : 0 < x - m), min_eq_left]
      dsimp only [y]
      nlinarith
    · have hz : ⌊x + 1/2⌋ = (m:ℤ)+1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [hz,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_of_neg (by linarith : x - (m+1:ℝ) < 0),
        min_eq_right]
      · dsimp only [y]; ring
      dsimp only [y]
      nlinarith
  rw [he]
  dsimp only [t]
  rw [Nat.cast_min, ← min_add_add_right]
  exact ⟨lt_min ((min_le_left _ _).trans_lt h1) ((min_le_right _ _).trans_lt h3),
    lt_min ((min_le_left _ _).trans_lt h2) ((min_le_right _ _).trans_lt h4)⟩

private lemma residual_bin (n M q : ℕ) (hn : 0 < n)
    (hi : Irrational √(n:ℝ)) (hM : 0 < M) (hq : 0 < q) :
    let x := (q:ℝ) * (1/√(n:ℝ))
    let r := Nat.sqrt ((M*q)^2 / n) % M
    let t := min r (M - 1 - r)
    (t:ℝ) < M * |x - ⌊x + 1/2⌋| ∧ M * |x - ⌊x + 1/2⌋| < t + 1 := by
  intro x r t
  have hx : Irrational x := by
    dsimp only [x]
    rw [one_div]
    exact hi.inv.natCast_mul hq.ne'
  obtain ⟨hl,hu⟩ := scaled_root_bin n M q hn
  exact scaled_fold M _ hM x (hl.lt_of_ne ((hx.natCast_mul hM.ne').ne_nat _).symm) hu

-- root_bounds and fixed_stride from the imported reduction
-- reductions/oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.lean
-- Credit: @MonMothma1ABY
private lemma root_bounds {d : ℕ} (hd : 0 < d) (y : ℕ) :
    let z := Nat.sqrt (y^2 / d)
    z^2*d ≤ y^2 ∧ y^2 < (z+1)^2*d ∧ z ≤ y := by
  intro z
  have h : z^2*d ≤ y^2 := (Nat.le_div_iff_mul_le hd).mp (by
    rw [sq]
    exact Nat.sqrt_le _)
  refine ⟨h,(Nat.div_lt_iff_lt_mul hd).mp ?_, ?_⟩
  · rw [sq (z+1)]
    exact Nat.lt_succ_sqrt _
  · by_contra! hl
    have h1 : y^2 < z^2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hl
    exact h1.not_ge (le_trans (Nat.le_mul_of_pos_right _ hd) h)

private lemma fixed_stride (M H q d : ℕ) (hM : 0 < M) (hH : 0 < H)
    (hq : 0 < q) (h : q ≤ H) (hd : 0 < d) (hd' : d ≤ 3) :
    let L := 16*M*H^2
    let A := Nat.sqrt ((M*L)^2/d)
    q*(A+1) / L = Nat.sqrt ((M*q)^2/d) := by
  intro L A
  let B := Nat.sqrt ((M*q)^2/d)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hA : A^2*d ≤ (M*L)^2 ∧ (M*L)^2 < (A+1)^2*d ∧ A ≤ M*L := root_bounds hd _
  have hB : B^2*d ≤ (M*q)^2 ∧ (M*q)^2 < (B+1)^2*d ∧ B ≤ M*q := root_bounds hd _
  have hlow : (B*L)^2*d < (q*(A+1))^2*d := by
    calc
      _ = B^2*d * L^2 := by ring
      _ ≤ (M*q)^2 * L^2 := Nat.mul_le_mul_right _ hB.1
      _ = (M*L)^2 * q^2 := by ring
      _ < (A+1)^2*d * q^2 := Nat.mul_lt_mul_of_pos_right hA.2.1 (by positivity)
      _ = _ := by ring
  have he : (2*A+1)*d*q^2 < L^2 := by
    calc
      _ ≤ (3*(M*L))*3*H^2 := by
        have hsmall : 2*A+1 ≤ 3*(M*L) := by
          have h₁ := hA.2.2
          have h₂ : 0 < M*L := by positivity
          omega
        gcongr
      _ = 9*M*H^2*L := by ring
      _ < 16*M*H^2*L := by gcongr; norm_num
      _ = L^2 := (sq L).symm
  have hhigh : (q*(A+1))^2*d < ((B+1)*L)^2*d := by
    calc
      _ = A^2*d*q^2 + (2*A+1)*d*q^2 := by ring
      _ < (M*L)^2*q^2 + L^2 := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hA.1) he
      _ = ((M*q)^2+1)*L^2 := by ring
      _ ≤ (B+1)^2*d*L^2 := Nat.mul_le_mul_right _ hB.2.1
      _ = _ := by ring
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hL]
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (lt_of_mul_lt_mul_right hhigh (by omega))
  · apply (Nat.le_div_iff_mul_le hL).mpr
    exact ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (lt_of_mul_lt_mul_right hlow (by omega))).le

-- joint_bin from the same reduction, adapted to any positive integral scale.
-- Credit: @MonMothma1ABY
private lemma joint_bin (M q : ℕ) (hm : 0 < M) (hq : 0 < q) :
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M - 1 - r)
    let v := max (e 2) (e 3)
    let u := fun t : ℝ => q*t - ⌊q*t+1/2⌋
    let D := max |u (1/√2)| |u (1/√3)|
    (v:ℝ) < M * D ∧ M * D < v + 1 := by
  intro e v u D
  have ha := residual_bin 2 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  have hb := residual_bin 3 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  norm_num only [Nat.cast_ofNat] at ha hb
  change ((e 2:ℝ) < M * |u (1/√2)| ∧ M * |u (1/√2)| < e 2 + 1) at ha
  change ((e 3:ℝ) < M * |u (1/√3)| ∧ M * |u (1/√3)| < e 3 + 1) at hb
  dsimp only [v,D]
  rw [Nat.cast_max, mul_max_of_nonneg _ _ (by positivity), ← max_add_add_right]
  exact ⟨max_lt (ha.1.trans_le (le_max_left _ _)) (hb.1.trans_le (le_max_right _ _)),
    max_lt (ha.2.trans_le (le_max_left _ _)) (hb.2.trans_le (le_max_right _ _))⟩

private lemma stride_bin (M : ℕ) (hm : 0 < M) :
    let L := 16*M*M^2
    let A := fun d : ℕ => Nat.sqrt ((M*L)^2/d)+1
    let V := fun q : ℕ =>
      let e := fun d : ℕ =>
        let r := q*A d/L % M
        min r (M-1-r)
      max (e 2) (e 3)
    let u := fun (t : ℝ) (q : ℕ) => q*t - ⌊q*t+1/2⌋
    let D := fun q => max |u (1/√2) q| |u (1/√3) q|
    ∀ q, 0 < q → q ≤ M → (V q:ℝ) < M * D q ∧ M * D q < V q+1 := by
  intro L A V u D q hq h
  have h₂ : q*A 2/L = Nat.sqrt ((M*q)^2/2) :=
    fixed_stride M M q 2 hm hm hq h (by decide) (by decide)
  have h₃ : q*A 3/L = Nat.sqrt ((M*q)^2/3) :=
    fixed_stride M M q 3 hm hm hq h (by decide) (by decide)
  dsimp only [V]
  rw [h₂,h₃]
  exact joint_bin M q hm hq

private lemma zero_bin (w : ℕ) (x : ℝ) (h : (w:ℝ) < x ∧ x < w+1) :
    w = 0 ↔ x < 1 := by
  constructor
  · rintro rfl
    simpa using h.2
  intro hx
  have hh : w < 1 := by exact_mod_cast h.1.trans hx
  omega

-- Charge a level only to the first index attaining it, even for a rounded tie.
private lemma first_level (M a q : ℕ) (V : ℕ → ℕ) (ha : 0 < a) (hq : 0 < q)
    (hv : V q < M) (old : ∀ j, 0 < j → j < q → V q ≤ V j ∧ M ≤ a * (V j+1)) :
    let p := fun i => (insert M ((Ico 1 i).image V)).min' (insert_nonempty _ _)
    ∃ i, 0 < i ∧ i ≤ q ∧ V i = V q ∧ V i < p i ∧ M ≤ a * (p i+1) := by
  intro p
  let S := (Ioc 0 q).filter fun i => V i = V q
  have hs : S.Nonempty := ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq,le_rfl⟩,rfl⟩⟩
  let i := S.min' hs
  obtain ⟨hi,he⟩ := mem_filter.mp (show i ∈ S from S.min'_mem hs)
  obtain ⟨hi0,hiq⟩ := mem_Ioc.mp hi
  refine ⟨i,hi0,hiq,he,?_⟩
  have hm : p i ∈ insert M ((Ico 1 i).image V) := min'_mem _ _
  rcases mem_insert.mp hm with h | h
  · rw [h,he]
    exact ⟨hv,(Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ ha)⟩
  obtain ⟨j,hj,hv'⟩ := mem_image.mp h
  obtain ⟨hj0,hji⟩ := mem_Ico.mp hj
  have hjq := hji.trans_le hiq
  obtain ⟨h₁,h₂⟩ := old j hj0 hjq
  rw [← hv',he]
  refine ⟨h₁.lt_of_ne ?_,h₂⟩
  intro heq
  exact hji.not_ge (S.min'_le _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hj0,hjq.le⟩,heq.symm⟩))

private lemma record_of_loss (M a b q lo hi : ℕ) (D : ℕ → ℝ) (V : ℕ → ℕ)
    (hM : M = hi*hi) (ha : 0 < a) (hb : 0 < b) (hl : lo ≤ a) (hu : b ≤ hi)
    (hq : 0 < q) (hqm : q ≤ M)
    (bin : ∀ j, 0 < j → j ≤ M → (V j:ℝ) < M * D j ∧ M * D j < V j + 1)
    (hit : (a:ℝ) * D q < 1) (miss : 1 ≤ (b:ℝ) * D q)
    (old : ∀ j, 0 < j → j < q → ¬ (a:ℝ) * D j < 1) :
    let p := fun i => (insert M ((Ico 1 i).image V)).min' (insert_nonempty _ _)
    let S := (Ioc 0 M).filter fun i => hi ≤ V i ∧ lo * V i < M ∧ V i < p i
    ∃ i ∈ S, a * V i < M ∧ M ≤ b * (V i+1) ∧ M ≤ a * (p i+1) := by
  intro p S
  have hm := hq.trans_le hqm
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have hd := bin q hq hqm
  have hsmall : a * V q < M := by
    have e : (a:ℝ) * V q < M := calc
      _ < a * ((M:ℝ)*D q) := mul_lt_mul_of_pos_left hd.1 ha'
      _ = M * ((a:ℝ)*D q) := by ring
      _ < _ := by simpa using mul_lt_mul_of_pos_left hit hm'
    exact_mod_cast e
  have hlarge (c j : ℕ) (hc : 0 < c) (hj : 0 < j) (hj' : j ≤ M)
      (he : 1 ≤ (c:ℝ) * D j) : M < c * (V j + 1) := by
    have e : (M:ℝ) < (c:ℝ) * (V j + 1) := calc
      _ ≤ M * ((c:ℝ) * D j) := by simpa using mul_le_mul_of_nonneg_left he hm'.le
      _ = c * ((M:ℝ)*D j) := by ring
      _ < _ := mul_lt_mul_of_pos_left (bin j hj hj').2 (by positivity)
    exact_mod_cast e
  have hbig := hlarge b q hb hq hqm miss
  have hbound : hi ≤ V q := by
    by_contra! hn
    exact hbig.not_ge (hM.symm ▸ Nat.mul_le_mul hu (Nat.succ_le_of_lt hn) : b * (V q + 1) ≤ M)
  have earlier (j : ℕ) (hj : 0 < j) (hjq : j < q) : V q ≤ V j ∧ M ≤ a*(V j+1) := by
    have h := hlarge a j ha hj (hjq.le.trans hqm) (le_of_not_gt (old j hj hjq))
    refine ⟨?_,h.le⟩
    exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left (hsmall.trans h) (Nat.zero_le _))
  obtain ⟨i,hip,hiq,eq,hp,hu'⟩ := first_level M a q V ha hq
    ((Nat.le_mul_of_pos_left _ ha).trans_lt hsmall) earlier
  have hiS : i ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hip,hiq.trans hqm⟩,
    eq.symm ▸ hbound, (Nat.mul_le_mul_right _ hl).trans_lt (by rwa [eq]),hp⟩
  exact ⟨i,hiS,by rwa [eq],by rw [eq];exact hbig.le,hu'⟩

-- Place each failed equality inside two intervals at one fixed scale.
private lemma position (a b k M v p : ℕ) (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (left : (k:ℝ) < logb 2 a * 65536)
    (right : logb 2 a * 65536 ≤ (k:ℝ)+1)
    (later : logb 2 b * 65536 ≤ (k:ℝ)+21101)
    (h1 : a*v < M) (h2 : M ≤ b*(v+1)) (h3 : M ≤ a*(p+1)) :
    (k:ℝ) < logb 2 ((M:ℝ)/v)*65536 ∧
    logb 2 ((M:ℝ)/(v+1))*65536 ≤ k+21101 ∧
    logb 2 ((M:ℝ)/(p+1))*65536 ≤ k+1 := by
  have hm := (Nat.zero_le _).trans_lt h1
  have hlow : (a:ℝ) < (M:ℝ)/v := (lt_div_iff₀ (by positivity)).mpr (by exact_mod_cast h1)
  have hh (c w : ℕ) (hc : 0 < c) (h : M ≤ c*(w+1)) :
      logb 2 ((M:ℝ)/(w+1))*65536 ≤ logb 2 c * 65536 := by
    have e : (M:ℝ)/(w+1) ≤ c :=
      (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h)
    exact mul_le_mul_of_nonneg_right
      ((Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mpr e)
      (by norm_num)
  exact ⟨left.trans (mul_lt_mul_of_pos_right
    (Real.logb_lt_logb (by norm_num) (by positivity) hlow) (by norm_num)),
    (hh _ _ hb h2).trans later,(hh _ _ ha h3).trans right⟩

private lemma mesh_log (z k : ℕ) (hz : 0 < z) (hk : 17*z ≤ k) (hb : 2*z ≤ 2^17) :
    let m := Nat.nthRoot z (2^k) + 1
    (k:ℝ) < logb 2 m * (z:ℝ) ∧ logb 2 m * (z:ℝ) ≤ (k:ℝ)+1 := by
  intro m
  have h := mesh_bounds z k hz hk hb
  exact ticks z k m h.1 h.2.1 h.2.2.1

private lemma tick_arith (n k : ℕ) (hn : 34 ≤ n)
    (hl : (n/2+2)*65536 ≤ k) (hu : k < (n-1)*65536) :
    17*65536 ≤ k ∧ 17*65536 ≤ k+21100 ∧
    n/2*65536 ≤ k ∧ k+21100+1 ≤ n*65536 := by omega

private lemma loss_witness (n : ℕ) (hn : 34 ≤ n) (D : ℕ → ℝ)
    (V : ℕ → ℕ) (F : ℕ → ℕ)
    (hF : ∀ a : ℕ, 0 < a → 0 < F a ∧ F a ≤ a*a ∧ (a:ℝ)*D (F a) < 1 ∧
      ∀ i : ℕ, 0 < i → i < F a → ¬ (a:ℝ)*D i < 1)
    (bin : ∀ j, 0 < j → j ≤ 2^(n+n) →
      (V j:ℝ) < (↑(2^(n+n):ℕ):ℝ)*D j ∧ (↑(2^(n+n):ℕ):ℝ)*D j < V j + 1) :
    let M := 2^(n+n)
    let p := fun i => (insert M ((Ico 1 i).image V)).min' (insert_nonempty _ _)
    let S := (Ioc 0 M).filter fun i => 2^n ≤ V i ∧ 2^(n/2)*V i < M ∧ V i < p i
    let m := fun k : ℕ => Nat.nthRoot 65536 (2^k) + 1
    ∀ k ∈ Ico ((n/2+2)*65536) ((n-1)*65536), F (m k) ≠ F (m (k+21100)) →
      ∃ i ∈ S, (k:ℝ) < logb 2 ((M:ℝ)/V i)*65536 ∧
      logb 2 ((M:ℝ)/(V i+1))*65536 ≤ k+21101 ∧
      logb 2 ((M:ℝ)/(p i+1))*65536 ≤ k+1 := by
  intro M p S m k hk hne
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  let a := m k
  let b := m (k+21100)
  obtain ⟨hk',hk'',hl',hu'⟩ := tick_arith n k hn hl hu
  have ma := mesh_bounds 65536 k (by decide) hk' (by decide)
  have mb := mesh_bounds 65536 (k+21100) (by decide) hk'' (by decide)
  have ta : (k:ℝ) < logb 2 a * 65536 ∧ logb 2 a * 65536 ≤ (k:ℝ)+1 := by
    simpa only [Nat.cast_ofNat] using mesh_log 65536 k (by decide) hk' (by decide)
  have tb : logb 2 b * 65536 ≤ (↑(k+21100:ℕ):ℝ)+1 := by
    simpa only [Nat.cast_ofNat] using (mesh_log 65536 (k+21100) (by decide) hk'' (by decide)).2
  push_cast at tb
  have hab : a ≤ b := by
    apply Nat.succ_le_succ
    apply (Nat.le_nthRoot_iff (by decide : 65536 ≠ 0)).mpr
    exact ((Nat.le_nthRoot_iff (by decide : 65536 ≠ 0)).mp
      (le_refl (Nat.nthRoot 65536 (2^k)))).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have ha : 2^(n/2) ≤ a := by
    apply Nat.le_succ_of_le
    apply (Nat.le_nthRoot_iff (by decide : 65536 ≠ 0)).mpr
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hl'
  have hb : b ≤ 2^n := mb.2.2.2 n hu'
  have hM : M = 2^n * 2^n := pow_add (2:ℕ) n n
  have hq := hF a ma.1
  have hq' := hF b mb.1
  have hm : F a ≤ M := hq.2.1.trans (hM.symm ▸ Nat.mul_le_mul (hab.trans hb) (hab.trans hb))
  have hlt : F a < F b := by
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact hh
    have hd : 0 ≤ D (F b) := by
      have hx := (bin (F b) hq'.1 (hh.le.trans hm)).1
      have hz := lt_of_le_of_lt (Nat.cast_nonneg (α:=ℝ) _) hx
      exact (pos_of_mul_pos_right hz (by positivity)).le
    exact (hq.2.2.2 _ hq'.1 hh
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hd).trans_lt hq'.2.2.1)).elim
  have miss : 1 ≤ (b:ℝ)*D (F a) := le_of_not_gt (hq'.2.2.2 _ hq.1 hlt)
  obtain ⟨i,hi,h1,h2,h3⟩ := record_of_loss M a b (F a) (2^(n/2)) (2^n) D V hM
    ma.1 mb.1 ha hb hq.1 hm bin hq.2.2.1 miss hq.2.2.2
  have hv : 0 < V i := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^n) (mem_filter.mp hi).2.1
  exact ⟨i,hi,position a b k M (V i) (p i) ma.1 mb.1 hv ta.1 ta.2
    (by linarith only [tb]) h1 h2 h3⟩

private lemma fiber_bound (f : Finset ℕ) (x y : ℝ) (hxy : y ≤ x)
    (hf : ∀ k ∈ f, (k:ℝ) < x ∧ x ≤ k + 21102 ∧ y ≤ k + 1) :
    (f.card:ℝ) ≤ 21102 ∧ (f.card:ℝ) ≤ x - y + 2 := by
  rcases f.eq_empty_or_nonempty with h | h
  · rw [h, card_empty, Nat.cast_zero]
    constructor <;> linarith
  let l := f.min' h
  let u := f.max' h
  have hl := hf l (f.min'_mem h)
  have hu := hf u (f.max'_mem h)
  have sub : f ⊆ Ico l (u+1) := fun k hk =>
    mem_Ico.mpr ⟨f.min'_le _ hk,Nat.lt_succ_of_le (f.le_max' _ hk)⟩
  have hcard := card_le_card sub
  rw [Nat.card_Ico] at hcard
  have hlu : l ≤ u := f.min'_le _ (f.max'_mem h)
  have hn : (f.card:ℝ) + l ≤ (u:ℝ) + 1 := by
    exact_mod_cast (show f.card + l ≤ u+1 by omega)
  have hint : u < l + 21102 := by
    exact_mod_cast (show (u:ℝ) < (l:ℝ) + 21102 from hu.1.trans_le hl.2.1)
  exact ⟨by exact_mod_cast (show f.card ≤ 21102 by omega),by linarith⟩

private lemma gap_exp (t : ℝ) (ht : 0 ≤ t) : 2*t ≤ exp t - exp (-t) := by
  let f := fun x : ℝ => exp x - exp (-x) - 2*x
  have der (x : ℝ) : HasDerivAt f (exp x + exp (-x) - 2) x := by
    have h := ((Real.hasDerivAt_exp x).sub (hasDerivAt_id' x).neg.exp).sub
      ((hasDerivAt_id' x).const_mul 2)
    simp only [mul_one, mul_neg, sub_neg_eq_add] at h
    exact h
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg der (by
    intro x
    have hh : exp x * exp (-x) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    apply nonneg_of_mul_nonneg_left _ (Real.exp_pos x)
    nlinarith [sq_nonneg (exp x-1)])
  have := hm ht
  simp [f] at this
  linarith

private lemma log_gap (u v : ℝ) (hv : 0 < v) (hvu : v ≤ u) :
    65536 * logb 2 (u/v) ≤ 94549 * (u-v) / √(u*v) := by
  have hu := hv.trans_le hvu
  have h := Real.sqrt_pos.2 (mul_pos hu hv)
  have hs := Real.sq_sqrt (mul_pos hu hv).le
  let t := log (u/v) / 2
  have h0 : 0 ≤ log (u/v) := Real.log_nonneg ((one_le_div hv).mpr hvu)
  have ht : 0 ≤ t := by unfold t; linarith
  have he : exp t = u / √(u*v) := by
    have hpos := Real.exp_pos t
    have hval : exp t ^ 2 = (u / √(u*v))^2 := by
      rw [← Real.exp_nat_mul,div_pow,hs,show (2:ℕ) * t = log (u/v) by
        norm_num; unfold t; ring,Real.exp_log (by positivity)]
      field_simp
    nlinarith [div_pos hu h]
  have hne : exp (-t) = v / √(u*v) := by
    rw [Real.exp_neg,he, inv_div]
    field_simp
    nlinarith
  have hg := gap_exp t ht
  rw [he,hne, ← sub_div,show 2*t = log (u/v) by unfold t; ring] at hg
  rw [Real.logb,← mul_div_assoc]
  have hc : (65536:ℝ) ≤ 94549 * log 2 := by linarith [Real.log_two_gt_d9]
  calc
    _ ≤ 94549 * log (u/v) := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
      nlinarith [mul_le_mul_of_nonneg_right hc h0]
    _ ≤ _ := by rw [mul_div_assoc];gcongr

private lemma nat_gap (u v w : ℕ) (hv : 0 < v) (hu : v ≤ u) (hw : w ≤ 21102)
    (hg : (w:ℝ) ≤ 65536 * logb 2 ((u:ℝ) / v) + 2) :
    w + (21100 - 94549 * (u-v) / Nat.sqrt (u*v)) ≤ 21102 := by
  have hl := hg.trans (add_le_add_left (log_gap (u:ℝ) (v:ℝ)
    (by exact_mod_cast hv) (by exact_mod_cast hu)) 2)
  by_cases h : w ≤ 2
  · exact (Nat.add_le_add h (Nat.sub_le _ _)).trans (by decide)
  have hp : 0 < u := hv.trans_le hu
  have hvu := Nat.mul_pos hp hv
  have hs : 0 < Nat.sqrt (u*v) := Nat.sqrt_pos.mpr hvu
  have hr : (Nat.sqrt (u*v):ℝ) ≤ √((u:ℝ)*v) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show Nat.sqrt (u*v)^2 ≤ u*v by rw [sq]; exact Nat.sqrt_le _)
  have hx : ((w:ℝ) - 2) * Nat.sqrt (u*v) ≤ 94549*((u:ℝ)-v) := by
    have h2 : (2:ℝ) ≤ w := by exact_mod_cast (show 2 ≤ w by omega)
    exact (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h2)).trans
      ((le_div_iff₀ (by positivity : (0:ℝ) < √((u:ℝ)*v))).mp (by linarith))
  have hh : w - 2 ≤ 94549 * (u-v) / Nat.sqrt (u*v) := by
    rw [Nat.le_div_iff_mul_le hs]
    have hx' : (↑(w-2 : ℕ) : ℝ) * Nat.sqrt (u*v) ≤ 94549 * ↑(u-v : ℕ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ w),Nat.cast_sub hu]
      norm_num
      exact hx
    exact_mod_cast hx'
  generalize 94549 * (u-v) / Nat.sqrt (u*v) = d at hh ⊢
  omega

-- Convert bounds at the two integer levels to a charge in mesh ticks.
private lemma charge_level (M v p : ℕ) (hM : 0 < M)
    (hv : 94549 ≤ v) (hp : v < p) (s : Finset ℕ)
    (hs : ∀ k ∈ s,
      (k:ℝ) < logb 2 ((M:ℝ)/v)*65536 ∧
      logb 2 ((M:ℝ)/(v+1))*65536 ≤ k+21101 ∧
      logb 2 ((M:ℝ)/(p+1))*65536 ≤ k+1) :
    s.card + (21100 - 94549 * (p+1-v) / Nat.sqrt ((p+1)*v)) ≤ 21102 := by
  let x := logb 2 ((M:ℝ)/v)*65536
  let y := logb 2 ((M:ℝ)/(p+1))*65536
  have hv' : (94549:ℝ) ≤ v := by exact_mod_cast hv
  have hv0 : (0:ℝ) < v := by linarith
  have gap (w : ℝ) (hw : 0 < w) :
      x - logb 2 ((M:ℝ)/w)*65536 = 65536 * logb 2 (w/v) := by
    unfold x
    rw [Real.logb_div (by positivity) hv0.ne',Real.logb_div (by positivity) hw.ne',
        Real.logb_div hw.ne' hv0.ne']
    ring
  have hg : x-y = 65536 * logb 2 (((p:ℝ)+1)/v) := gap _ (by positivity)
  have hy : y ≤ x := by
    rw [← sub_nonneg,hg]
    have hp' : (v:ℝ) ≤ p := by exact_mod_cast hp.le
    have ho : (1:ℝ) ≤ ((p:ℝ)+1)/v := (one_le_div hv0).mpr (by linarith)
    rw [Real.logb]
    exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg ho) (Real.log_nonneg (by norm_num)))
  have h1 : x - logb 2 ((M:ℝ)/(v+1))*65536 ≤ 1 := by
    rw [gap _ (by positivity)]
    refine (log_gap _ _ hv0 (by linarith)).trans ?_
    rw [div_le_iff₀ (by positivity),one_mul]
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hb := fiber_bound s x y hy (fun k hk => by
    obtain ⟨a,b,c⟩ := hs k hk
    exact ⟨a,by linarith,c⟩)
  refine nat_gap _ _ _ (by omega) (by omega) (by exact_mod_cast hb.1) ?_
  rw [Nat.cast_add,Nat.cast_one,← hg]
  exact hb.2

private lemma budget (n bad good C w : ℕ) (hn : 300000 ≤ n)
    (size : good + bad = (n-1)*65536 - (n/2+2)*65536)
    (hC : 10000*C ≤ 6174*n) (hw : 2242*n ≤ w)
    (used : bad + w ≤ C*21102) : 3354 * 65536 * n ≤ 10000 * good := by
  omega

private lemma add_charges (M : ℕ) (S T : Finset ℕ) (V p : ℕ → ℕ) (hM : 0 < M)
    (good : ∀ i ∈ S, 94549 ≤ V i ∧ V i < p i)
    (map : ∀ k ∈ T, ∃ i ∈ S, (k:ℝ) < logb 2 ((M:ℝ)/V i)*65536 ∧
      logb 2 ((M:ℝ)/(V i+1))*65536 ≤ k+21101 ∧
      logb 2 ((M:ℝ)/(p i+1))*65536 ≤ k+1) :
    T.card + (∑ i ∈ S, (21100 - 94549*(p i+1-V i)/Nat.sqrt ((p i+1)*V i))) ≤
    S.card*21102 := by
  choose! g hmem hpos using map
  let f := fun i => T.filter fun k => g k = i
  have cnt : (∑ i ∈ S, (f i).card) = T.card := by
    simpa [f] using sum_fiberwise_of_maps_to hmem (fun _ => (1:ℕ))
  rw [← cnt,← sum_add_distrib,← sum_const_nat
    (s:=S) (f:=fun _ => 21102) (m:=21102) (fun _ _ => rfl)]
  apply sum_le_sum
  intro i hi
  refine charge_level M (V i) (p i) hM (good i hi).1 (good i hi).2 (f i) ?_
  intro k hk
  obtain ⟨hkt,rfl⟩ := mem_filter.mp hk
  exact hpos k hkt

-- Large decreases contribute nothing to the correction.
private lemma outside (v u : ℕ) (hv : 0 < v) (h : 5*v ≤ 4*u) :
    21100 - 94549*(u-v)/Nat.sqrt (u*v) = 0 := by
  have hu : 0 < u := by omega
  have hs : 0 < Nat.sqrt (u*v) := Nat.sqrt_pos.mpr (by positivity)
  have hd : u*v ≤ 20*(u-v)^2 := by
    let d := u-v
    have e : u = v+d := by unfold d; omega
    have hf : v ≤ 4*d := by omega
    change u*v ≤ 20*d^2
    rw [e]
    exact (Nat.mul_le_mul (Nat.add_le_add_right hf d) hf).trans (by ring_nf; exact le_rfl)
  apply Nat.sub_eq_zero_of_le
  rw [Nat.le_div_iff_mul_le hs]
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,mul_pow]
  calc
    _ ≤ 21100^2 * (20*(u-v)^2) := Nat.mul_le_mul_left _
      ((show Nat.sqrt (u*v)^2 ≤ u*v by rw [sq]; exact Nat.sqrt_le _).trans hd)
    _ ≤ _ := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ (by decide)

private lemma short_only (S : Finset ℕ) (V p : ℕ → ℕ) (hv : ∀ i ∈ S, 0 < V i) :
    (∑ i ∈ S, (21100 - 94549*(p i+1-V i)/Nat.sqrt ((p i+1)*V i))) =
    ∑ i ∈ S.filter (fun i => 4*(p i+1) < 5*V i),
       (21100 - 94549*(p i+1-V i)/Nat.sqrt ((p i+1)*V i)) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi hn
  exact outside _ _ (hv i hi) (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi,h⟩))

private lemma sufficient (n : ℕ) (hn : 300000 ≤ n)
    (D : ℕ → ℝ) (V : ℕ → ℕ) (F : ℕ → ℕ)
    (hF : ∀ a : ℕ, 0 < a → 0 < F a ∧ F a ≤ a*a ∧ (a:ℝ)*D (F a) < 1 ∧
      ∀ i : ℕ, 0 < i → i < F a → ¬ (a:ℝ)*D i < 1)
    (bin : ∀ j, 0 < j → j ≤ 2^(n+n) →
      (V j:ℝ) < (↑(2^(n+n):ℕ):ℝ)*D j ∧ (↑(2^(n+n):ℕ):ℝ)*D j < V j + 1) :
    let M := 2^(n+n)
    let p := fun i => (insert M ((Ico 1 i).image V)).min' (insert_nonempty _ _)
    let S := (Ioc 0 M).filter fun i => 2^n ≤ V i ∧ 2^(n/2)*V i < M ∧ V i < p i
    let m := fun k : ℕ => Nat.nthRoot 65536 (2^k) + 1
    let W := Ico ((n/2+2)*65536) ((n-1)*65536)
    10000*S.card ≤ 6174*n →
    2242*n ≤ ∑ i ∈ S.filter (fun i => 4*(p i+1) < 5*V i),
      (21100 - 94549*(p i+1-V i)/Nat.sqrt ((p i+1)*V i)) →
    3354*65536*n ≤ 10000*(W.filter (fun k => F (m k) = F (m (k+21100)))).card := by
  intro M p S m W hC hw
  let T := W.filter fun k => F (m k) ≠ F (m (k+21100))
  have hv : 94549 ≤ (2:ℕ)^n :=
    (by decide : 94549 ≤ (2:ℕ)^17).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs (i : ℕ) (hi : i ∈ S) : 94549 ≤ V i ∧ V i < p i := by
    have h := (mem_filter.mp hi).2
    exact ⟨hv.trans h.1,h.2.2⟩
  have used := add_charges M S T V p (by unfold M; positivity) hs (by
    intro k hk
    obtain ⟨hwk,hne⟩ := mem_filter.mp hk
    exact loss_witness n (by omega) D V F hF bin k hwk hne)
  have hpos (i : ℕ) (hi : i ∈ S) : 0 < V i := (by decide : 0 < 94549).trans_le (hs i hi).1
  rw [short_only S V p hpos] at used
  refine budget n T.card _ _ _ hn ?_ hC hw used
  exact (card_filter_add_card_filter_not (s:=W) (fun k => F (m k) = F (m (k+21100)))).trans
    (Nat.card_Ico _ _)

/-- Bound the number of strict decreases of the running minimum in the band. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    let M := 2^(n+n)
    let L := 16*M*M^2
    let A := fun d : ℕ => Nat.sqrt ((M*L)^2/d)+1
    let V := fun q : ℕ =>
      let e := fun d : ℕ =>
        let r := q*A d/L % M
        min r (M-1-r)
      max (e 2) (e 3)
    let p := fun i => (insert M ((Ico 1 i).image V)).min' (insert_nonempty _ _)
    let S := (Ioc 0 M).filter fun i => 2^n ≤ V i ∧ 2^(n/2)*V i < M ∧ V i < p i
    10000*S.card ≤ 6174*n

/-- Count the savings from small decreases of the running minimum. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    let M := 2^(n+n)
    let L := 16*M*M^2
    let A := fun d : ℕ => Nat.sqrt ((M*L)^2/d)+1
    let V := fun q : ℕ =>
      let e := fun d : ℕ =>
        let r := q*A d/L % M
        min r (M-1-r)
      max (e 2) (e 3)
    let p := fun i => (insert M ((Ico 1 i).image V)).min' (insert_nonempty _ _)
    let S := (Ioc 0 M).filter fun i => 2^n ≤ V i ∧ 2^(n/2)*V i < M ∧ V i < p i
    2242*n ≤ ∑ i ∈ S.filter (fun i => 4*(p i+1) < 5*V i),
      (21100 - 94549*(p i+1-V i)/Nat.sqrt ((p i+1)*V i))

theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨b₁,h₁⟩ ⟨b₂,h₂⟩
  refine ⟨b₁+b₂+300000,?_⟩
  intro n hn
  have h1 := h₁ n (by omega)
  have h2 := h₂ n (by omega)
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (q : ℕ) => q*t - ⌊q*t+1/2⌋
  let D := fun q => max |u a q| |u b q|
  let R := fun m q : ℕ =>
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((m*q)^2/d) % m
      min r (m-1-r)
    max (e 2) (e 3)
  let F := fun m : ℕ =>
    let s := (Ioc 0 (m*m)).filter (fun q => R m q = 0)
    (insert (m*m+1) s).min' (insert_nonempty _ _)
  -- Dirichlet bound as in all_boxes in the parent reduction by @MonMothma1ABY.
  have hit (m : ℕ) (hm : 0 < m) : ∃ q ∈ Ioc 0 (m*m), (m:ℝ)*D q < 1 := by
    obtain ⟨q,hq,hb,⟨z,hz⟩,⟨v,hv⟩⟩ := OMA.R_oeis_a346308_R2_H3_R1.joint a b m hm
    refine ⟨q,mem_Ioc.mpr ⟨hq,hb⟩,(lt_div_iff₀' (by positivity : 0 < (m:ℝ))).mp ?_⟩
    exact max_lt ((round_nearest (q*a) z).trans_lt hz) ((round_nearest (q*b) v).trans_lt hv)
  have test (m q : ℕ) (hm : 0 < m) (hq : 0 < q) : R m q = 0 ↔ (m:ℝ)*D q < 1 :=
    zero_bin _ _ (joint_bin m q hm hq)
  let M : ℕ := 2^(n+n)
  let L := 16*M*M^2
  let A := fun d : ℕ => Nat.sqrt ((M*L)^2/d)+1
  let V := fun q : ℕ =>
    let e := fun d : ℕ =>
      let r := q*A d/L % M
      min r (M-1-r)
    max (e 2) (e 3)
  exact sufficient n (by omega) D V F (least_hit D R hit test)
    (stride_bin M (by unfold M; positivity)) h1 h2

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
