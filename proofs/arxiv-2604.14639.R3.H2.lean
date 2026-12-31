import OMAReductions.R_arxiv_2604_14639_R3
import Mathlib

-- Credit: @Qwert-ly
-- Integer localization and mode range for Byun-Poznanovic Conjecture 1.1 (arxiv-2604.14639.R3.H2),
-- adapted from our staged R2 localization modules.

namespace GPPeak
open OMA.S_arxiv_2604_14639 Finset
noncomputable section

private def B (m : ℕ) (a : ℝ) (i : ℕ) : ℝ := m.choose i * a^i
private def R (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ := ∑ i ∈ range (r+1), B m a i ^ l

lemma bp {m i : ℕ} {a : ℝ} (ha : 0 < a) (hi : i ≤ m) : 0 < B m a i :=
  mul_pos (by exact_mod_cast Nat.choose_pos hi) (by positivity)

lemma rp (m l r : ℕ) {a : ℝ} (ha : 0 < a) : 0 < R m l a r := by
  refine sum_pos' (fun i _ => by unfold B; positivity) ⟨0,by simp,?_⟩
  simp [B]

lemma rs (m l r : ℕ) (a : ℝ) : R m l a (r+1) = R m l a r + B m a (r+1)^l :=
  sum_range_succ _ _

lemma step {m i : ℕ} (hi : i ≤ m) (a : ℝ) :
    B m a (i+1) * (i+1 : ℝ) = B m a i * (a * (m-i : ℝ)) := by
  have e := congrArg (fun b : ℕ => (b:ℝ)) (Nat.choose_succ_right_eq m i)
  push_cast [Nat.cast_sub hi] at e
  unfold B
  rw [pow_succ]
  linear_combination (a^i*a)*e

lemma compare_dn {m l r : ℕ} {a v : ℝ} (ha : 0 < a)
    (hN : R m l a (r+1) < v * R m l a r)
    (hD : v * R r l a r ≤ R (r+1) l a (r+1)) :
    x m l a (r+1) < x m l a r := by
  change R m l a (r+1) / R (r+1) l a (r+1) < R m l a r / R r l a r
  rw [div_lt_div_iff₀ (rp _ _ _ ha) (rp _ _ _ ha)]
  exact (mul_lt_mul_of_pos_right hN (rp _ _ _ ha)).trans_le (by
    rw [mul_right_comm,mul_comm _ (R m l a r)]
    exact mul_le_mul_of_nonneg_left hD (rp _ _ _ ha).le)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2604.14639.R1.H3.R2.lean
lemma pt_bound (A f h : ℝ) (l : ℕ) (hA : 0 < A) (hf : 0 ≤ f) (hh : 0 ≤ h) :
    (f + A * h) ^ l ≤ (1 + A) ^ l / (1 + A) * f ^ l + A * (1 + A) ^ l / (1 + A) * h ^ l := by
  have h1 : (0:ℝ) < 1 + A := by linarith
  have hc := (convexOn_pow l).2 (show (1 + A) * f ∈ Set.Ici (0:ℝ) from by
      simp only [Set.mem_Ici]; positivity)
    (show (1 + A) * h ∈ Set.Ici (0:ℝ) from by simp only [Set.mem_Ici]; positivity)
    (show (0:ℝ) ≤ 1 / (1 + A) by positivity) (show (0:ℝ) ≤ A / (1 + A) by positivity)
    (show 1 / (1 + A) + A / (1 + A) = 1 by field_simp)
  simp only [smul_eq_mul] at hc
  have e1 : 1 / (1 + A) * ((1 + A) * f) + A / (1 + A) * ((1 + A) * h) = f + A * h := by
    field_simp
  rw [e1, mul_pow, mul_pow] at hc
  calc (f + A * h) ^ l ≤ _ := hc
    _ = _ := by field_simp

lemma D_shift (A : ℝ) (l r : ℕ) (hl : 0 < l) :
    ∑ i ∈ Finset.range (r + 1), ((r.choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l + 1 =
      ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l := by
  have := Finset.sum_range_succ' (fun i => ((r.choose i : ℝ) * A ^ i) ^ l) (r + 1)
  rw [Finset.sum_range_succ, Nat.choose_succ_self] at this
  simp only [Nat.cast_zero, zero_mul, zero_pow hl.ne', add_zero, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, one_mul, one_pow] at this
  linarith

lemma D_step (A : ℝ) (hA : 0 < A) (l r : ℕ) (hl : 0 < l) :
    ∑ i ∈ Finset.range (r + 2), (((r + 1).choose i : ℝ) * A ^ i) ^ l ≤
      (1 + A) ^ l * ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l := by
  have h1 : (0:ℝ) < 1 + A := by linarith
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_pow]
  have key : ∀ i ∈ Finset.range (r + 1), (((r + 1).choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l ≤
      (1 + A) ^ l / (1 + A) * ((r.choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l +
        A * (1 + A) ^ l / (1 + A) * ((r.choose i : ℝ) * A ^ i) ^ l := by
    intro i _
    have e : ((r + 1).choose (i + 1) : ℝ) * A ^ (i + 1) =
        (r.choose (i + 1) : ℝ) * A ^ (i + 1) + A * ((r.choose i : ℝ) * A ^ i) := by
      rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]; ring
    rw [e]
    exact pt_bound A _ _ l hA (by positivity) (by positivity)
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hsh := D_shift A l r hl
  have hc1 : 1 ≤ (1 + A) ^ l / (1 + A) := by
    rw [le_div_iff₀ h1, one_mul]
    calc 1 + A = (1 + A) ^ 1 := (pow_one _).symm
      _ ≤ (1 + A) ^ l := pow_le_pow_right₀ (by linarith) hl
  have hsum : (1 + A) ^ l / (1 + A) + A * (1 + A) ^ l / (1 + A) = (1 + A) ^ l := by
    field_simp
  set S := ∑ i ∈ Finset.range (r + 1), ((r.choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l
  set D := ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l
  have hS : S = D - 1 := by linarith
  rw [hS] at hs
  rw [← hsum]
  nlinarith

lemma t_step (a m r : ℕ) (ha : 0 < a) (h : (r + 1) * (a + 1) + a * r ≤ a * m) :
    (1 + (a:ℝ)) * ((m.choose r : ℝ) * (a:ℝ) ^ r) ≤ (m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1) := by
  have hrm : r < m := by
    by_contra hc
    rw [not_lt] at hc
    have : a * m ≤ a * r := Nat.mul_le_mul_left a hc
    nlinarith
  have hch := Nat.choose_succ_right_eq m r
  have hch' : (m.choose (r + 1) : ℝ) * ((r:ℝ) + 1) = (m.choose r : ℝ) * ((m:ℝ) - r) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hch
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hrm.le] at this
    exact this
  have hR : ((r:ℝ) + 1) * ((a:ℝ) + 1) + (a:ℝ) * r ≤ (a:ℝ) * m := by exact_mod_cast h
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  have hC : (0:ℝ) ≤ (m.choose r : ℝ) := by positivity
  have hpow : (0:ℝ) < (a:ℝ) ^ r := by positivity
  rw [pow_succ]
  have hk : (1 + (a:ℝ)) * (m.choose r : ℝ) ≤ (m.choose (r + 1) : ℝ) * a := by
    have hr1 : (0:ℝ) < (r:ℝ) + 1 := by positivity
    have : (1 + (a:ℝ)) * (m.choose r : ℝ) * ((r:ℝ) + 1) ≤
        (m.choose (r + 1) : ℝ) * a * ((r:ℝ) + 1) := by
      have e : (m.choose (r + 1) : ℝ) * a * ((r:ℝ) + 1) = (m.choose r : ℝ) * ((m:ℝ) - r) * a := by
        rw [← hch']; ring
      rw [e]
      have : ((r:ℝ) + 1) * (1 + (a:ℝ)) ≤ ((m:ℝ) - r) * a := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_right this hr1
  nlinarith

lemma N_bound (a m l : ℕ) (_hl : 0 < l) (ha : 0 < a) : ∀ r : ℕ,
    (r + 1) * (a + 1) + a * r ≤ a * m →
    (∑ i ∈ Finset.range (r + 1), ((m.choose i : ℝ) * (a:ℝ) ^ i) ^ l) * ((1 + (a:ℝ)) ^ l - 1) <
      ((m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1)) ^ l := by
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  intro r
  induction r with
  | zero =>
    intro h
    have ht := t_step a m 0 ha (by simpa using h)
    simp only [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
      one_pow, mul_one, zero_add] at ht ⊢
    have : (1 + (a:ℝ)) ^ l ≤ ((m.choose 1 : ℝ) * (a:ℝ) ^ 1) ^ l :=
      pow_le_pow_left₀ (by positivity) ht l
    linarith
  | succ r ih =>
    intro h
    have h' : (r + 1) * (a + 1) + a * r ≤ a * m := by nlinarith
    have hI := ih h'
    have ht := t_step a m (r + 1) ha h
    rw [Finset.sum_range_succ]
    set t1 := (m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1)
    have ht1 : 0 ≤ t1 := by positivity
    have hp : ((1 + (a:ℝ)) * t1) ^ l ≤ ((m.choose (r + 1 + 1) : ℝ) * (a:ℝ) ^ (r + 1 + 1)) ^ l :=
      pow_le_pow_left₀ (by positivity) ht l
    rw [mul_pow] at hp
    nlinarith

theorem ascent (l a m r : ℕ) (hl : 0 < l) (ha : 0 < a)
    (h : (r + 1) * (a + 1) + a * r ≤ a * m) :
    x m l (a : ℝ) r < x m l (a : ℝ) (r + 1) := by
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  have Dpos : ∀ s : ℕ, 0 < ∑ i ∈ Finset.range (s + 1), ((s.choose i : ℝ) * (a:ℝ) ^ i) ^ l := by
    intro s
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_pow]
    have : 0 ≤ ∑ i ∈ Finset.range s, ((s.choose (i + 1) : ℝ) * (a:ℝ) ^ (i + 1)) ^ l :=
      Finset.sum_nonneg (fun i _ => by positivity)
    linarith
  unfold x
  rw [div_lt_div_iff₀ (Dpos r) (Dpos (r + 1))]
  have hD := D_step (a:ℝ) hA l r hl
  have hN := N_bound a m l hl ha r h
  rw [Finset.sum_range_succ (fun i => ((m.choose i : ℝ) * (a:ℝ) ^ i) ^ l) (r + 1)]
  set N := ∑ i ∈ Finset.range (r + 1), ((m.choose i : ℝ) * (a:ℝ) ^ i) ^ l
  set D := ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * (a:ℝ) ^ i) ^ l
  set D' := ∑ i ∈ Finset.range (r + 1 + 1), (((r + 1).choose i : ℝ) * (a:ℝ) ^ i) ^ l
  set T := ((m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1)) ^ l
  have hN0 : 0 ≤ N := Finset.sum_nonneg (fun i _ => by positivity)
  have hDp := Dpos r
  have e1 : 0 ≤ N * ((1 + (a:ℝ)) ^ l * D - D') := mul_nonneg hN0 (by linarith)
  have e2 : 0 < (T - N * ((1 + (a:ℝ)) ^ l - 1)) * D := mul_pos (by linarith) hDp
  nlinarith


-- Pascal gives a location-independent lower bound.
lemma min_growth {a : ℝ} (ha : 0 < a) {l : ℕ} (hl : 0 < l) (r : ℕ) :
    (1 + a^l) * R r l a r ≤ R (r+1) l a (r+1) := by
  have aux (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      u^l + v^l ≤ (u+v)^l := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    rw [pow_succ,pow_succ,pow_succ,mul_add]
    gcongr <;> linarith
  have hp (j : ℕ) (_ : j ∈ range (r+1)) :
      B r a (j+1)^l + a^l * B r a j^l ≤ B (r+1) a (j+1)^l := by
    have e : B (r+1) a (j+1) = B r a (j+1) + a * B r a j := by
      unfold B
      rw [Nat.choose_succ_succ',Nat.cast_add,pow_succ]
      ring
    rw [e, ← mul_pow]
    exact aux _ _ (by unfold B; positivity) (by unfold B; positivity)
  have h := sum_le_sum hp
  rw [sum_add_distrib,← mul_sum] at h
  have hs : (∑ j ∈ range (r+1), B r a (j+1)^l) + 1 = R r l a r :=
    D_shift a l r hl
  have hr : R (r+1) l a (r+1) = (∑ j ∈ range (r+1), B (r+1) a (j+1)^l) + 1 := by
    rw [R,sum_range_succ']; simp [B]
  rw [hr, add_mul, one_mul]
  unfold R at *
  linarith only [h,hs]

-- Deleting one trial from a binomial distribution. Compare Schubr, ed. 9,
-- Lemma 2.2, https://doi.org/10.5281/zenodo.25643349 .
lemma delete_pt (a n i u v w : ℝ) (hn : 0 < n) (hi : 0 ≤ i) (hi' : i ≤ n)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : (n-i)*u + (i+1)*v = n*(1+a)*w) (d : ℕ) :
    n * ((1+a)*((1+a)*n/(n+1))^d*w^(d+1)) ≤ (n-i)*u^(d+1)+(i+1)*v^(d+1) := by
  have aux := (convexOn_pow (d+1)).2 (show u ∈ Set.Ici (0:ℝ) from hu)
    (show v ∈ Set.Ici (0:ℝ) from hv) (show 0 ≤ (n-i)/(n+1) from
      div_nonneg (by linarith) (by positivity)) (show 0 ≤ (i+1)/(n+1) by positivity)
    (show (n-i)/(n+1)+(i+1)/(n+1) = 1 by field_simp; ring)
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← add_div, h] at aux
  apply le_trans _ ((le_div_iff₀ (by positivity : 0 < n+1)).mp aux)
  rw [show n*(1+a)*w/(n+1) = (1+a)*n/(n+1)*w by ring,mul_pow,
    pow_succ ((1+a)*n/(n+1))]
  field_simp
  exact le_of_eq (by ring)

lemma collect (v : ℕ → ℝ) (r : ℕ) :
    ∑ i ∈ range (r+1), (((r:ℝ)+1-i)*v i+(i+1:ℝ)*v (i+1)) =
      ((r:ℝ)+1)*∑ i ∈ range (r+2), v i := by
  have e := sum_range_succ' (fun i : ℕ => (i:ℝ)*v i) (r+1)
  rw [sum_range_succ] at e
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,add_zero] at e
  rw [sum_add_distrib,← e,sum_range_succ v]
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  ring

lemma delete {a : ℝ} (ha : 0 < a) (r d : ℕ) :
    (1+a)*((1+a)*((r:ℝ)+1)/(r+1+1:ℝ))^d * R r (d+1) a r ≤ R (r+1) (d+1) a (r+1) := by
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)+1 by positivity)
  unfold R
  rw [mul_sum, mul_sum,← collect (fun i => B (r+1) a i ^ (d+1)) r]
  refine sum_le_sum fun i hi => ?_
  have hii : i ≤ r := by simpa using hi
  have h : (i:ℝ) ≤ r := by exact_mod_cast hii
  apply delete_pt _ _ _ _ _ _ (by positivity) (by positivity) (by linarith)
    (by unfold B; positivity) (by unfold B; positivity)
  have e := congrArg (fun b : ℕ => (b:ℝ)) (Nat.choose_mul_succ_eq r i)
  push_cast [Nat.cast_sub (show i ≤ r+1 by omega)] at e
  rw [mul_comm _ (B _ _ (i+1)), step (show i ≤ r+1 by omega)]
  unfold B
  push_cast
  linear_combination -(a^i*(1+a))*e

lemma half_dn {m l r : ℕ} {a : ℝ} (ha : 0 < a) (hl : 0 < l)
    (hr : 0 < r) (hrm : r < m) (hm : m ≤ 2*r+1) :
    x m l a (r+1) < x m l a r := by
  refine compare_dn ha ?_ (min_growth ha hl r)
  have ht : B m a (r+1) ≤ a*B m a r := by
    have hb := bp ha hrm.le
    apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)+1 by positivity)
    rw [step hrm.le]
    have h : (m:ℝ) ≤ 2*r+1 := by exact_mod_cast hm
    rw [mul_comm a (B m a r),mul_assoc (B m a r) a ((r:ℝ)+1)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) ha.le) hb.le
  have hs : B m a r ^ l < R m l a r := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [rs]; exact lt_add_of_pos_left _ (rp _ _ _ ha)
  rw [rs,add_mul,one_mul]
  apply add_lt_add_right
  have hp := pow_le_pow_left₀ (bp ha hrm).le ht l
  rw [mul_pow] at hp
  exact hp.trans_lt (mul_lt_mul_of_pos_left hs (by positivity))

-- A uniform prefix estimate. If the last ratio is t, all earlier
-- reciprocal ratios are at most q. The first moment of the distance
-- from the next index costs at most 1/(1-q^l), with strict endpoint.
lemma moment {r : ℕ} {w : ℕ → ℝ} {q : ℝ} (w0 : 0 < w 0)
    (hq : 0 < q) (h : ∀ i < r, w i ≤ q*w (i+1)) :
    (1-q) * (∑ i ∈ range (r+1), ((r:ℝ)+1-i)*w i) < ∑ i ∈ range (r+1), w i := by
  have e : ∑ i ∈ range (r+1), ((r:ℝ)+1-i)*w i - ∑ i ∈ range (r+1), w i =
      ∑ i ∈ range r, ((r:ℝ)-i)*w i := by
    rw [← sum_sub_distrib,sum_range_succ]
    simp only [show ((r:ℝ)+1-r)*w r-w r=0 by ring,add_zero]
    exact sum_congr rfl fun i _ => by ring
  have b : ∑ i ∈ range r, ((r:ℝ)-i)*w i <
      q * ∑ i ∈ range (r+1), ((r:ℝ)+1-i)*w i := by
    rw [sum_range_succ',mul_add,mul_sum]
    apply lt_add_of_le_of_pos
    · refine sum_le_sum fun i hi => ?_
      have hir := mem_range.mp hi
      have hz : (i:ℝ) ≤ r := by exact_mod_cast hir.le
      push_cast
      convert mul_le_mul_of_nonneg_left (h i hir) (sub_nonneg.mpr hz) using 1
      ring
    · simp only [Nat.cast_zero,sub_zero]; positivity
  linarith only [e,b]

lemma loss_pt {m r l : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hrm : r < m) (e : t*((r:ℝ)+1) = a*(m-r:ℝ)) {i : ℕ} (hi : i < r) :
    B m a (i+1)^l - t^l*B m a i^l ≤
      (l:ℝ)*((a+t)/(t*(r+1:ℝ)+a))*((r:ℝ)+1-↑(i+1)) * B m a (i+1)^l := by
  let u := t*((i:ℝ)+1)/(a*(m-i:ℝ))
  have ir : (i:ℝ)+1 ≤ r := by exact_mod_cast hi
  have mr : (r:ℝ) < m := by exact_mod_cast hrm
  have hp : 0 < a*(m-i:ℝ) := mul_pos ha (by linarith)
  have hu : 0 ≤ u := div_nonneg (by positivity) hp.le
  have hs : u * B m a (i+1) = t * B m a i := by
    unfold u
    rw [div_mul_eq_mul_div,div_eq_iff hp.ne']
    linear_combination t * step (show i ≤ m by omega) a
  have hu' : 1-u ≤ (a+t)/(t*(r+1:ℝ)+a)*((r:ℝ)+1-↑(i+1)) := by
    push_cast
    rw [show 1-u = (a+t)*((r:ℝ)+1-(i+1))/(a*(m-i:ℝ)) by
      unfold u; rw [eq_div_iff hp.ne',sub_mul,div_mul_cancel₀ _ hp.ne']; linarith only [e]]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (by linarith))
      (by positivity) (by rw [e]; nlinarith only [mul_le_mul_of_nonneg_left ir ha.le])
  have h := one_add_mul_le_pow (a := u-1) (by linarith) l
  rw [show 1+(u-1)=u by ring] at h
  rw [← mul_pow,← hs, mul_pow,← one_sub_mul]
  have nn := (bp ha (show i+1 ≤ m by omega)).le
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg nn l)
  linarith only [h,mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) l)]

lemma growth_prefix {m r l : ℕ} {a t q c : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 < l)
    (hrm : r < m) (e : t*((r:ℝ)+1) = a*(m-r:ℝ)) (hq : 0 < q)
    (hqr : (r:ℝ) ≤ q*(t*((r:ℝ)+1)+a))
    (hc : 0 < c) (hcq : ((r:ℝ)+1)*(a+t) ≤ c*(1-q^l)*(t*((r:ℝ)+1)+a)) :
    R m l a (r+1) < (t^l + l*c/((r:ℝ)+1)) * R m l a r := by
  let w := fun i => B m a i ^ l
  let z := (l:ℝ)*((a+t)/(t*(r+1:ℝ)+a))
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have w0 : 0 < w 0 := by simp [w,B]
  have hi (i : ℕ) (hir : i < r) : w i ≤ q^l*w (i+1) := by
    have ir : (i:ℝ)+1 ≤ r := by exact_mod_cast hir
    have mr : (r:ℝ) < m := by exact_mod_cast hrm
    unfold w
    rw [← mul_pow]
    have hbp := bp ha (show i ≤ m by omega)
    apply pow_le_pow_left₀ hbp.le
    apply le_of_mul_le_mul_right _ (show 0 < a*((m:ℝ)-i) from mul_pos ha (by linarith))
    rw [← step (show i ≤ m by omega),mul_comm q (B m a (i+1)),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (bp ha (show i+1 ≤ m by omega)).le
    refine ir.trans (hqr.trans (mul_le_mul_of_nonneg_left ?_ hq.le))
    rw [e]
    nlinarith only [mul_le_mul_of_nonneg_left ir ha.le]
  have hmo := moment w0 (pow_pos hq l) hi
  have hbound : z*(∑ i ∈ range (r+1), ((r:ℝ)+1-i)*w i) <
      (l*c/((r:ℝ)+1)) * ∑ i ∈ range (r+1), w i := by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hmo
      (show 0 < (l:ℝ)*c/((r:ℝ)+1) by positivity))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right
    · unfold z
      rw [mul_div_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hcq]
    · refine sum_nonneg fun i h => mul_nonneg ?_ (by unfold w B; positivity)
      exact sub_nonneg.mpr (by exact_mod_cast (mem_range.mp h).le)
  have z0 : 1 ≤ z*((r:ℝ)+1) := by
    have hz : 1 ≤ (a+t)/(t*(r+1:ℝ)+a)*((r:ℝ)+1) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith [show (0:ℝ) ≤ r by positivity]
    unfold z
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le l1 hz
  have b : (∑ i ∈ range (r+1), w i) - t^l * (∑ i ∈ range r, w i) ≤
      z * (∑ i ∈ range (r+1), ((r:ℝ)+1-i)*w i) := by
    rw [sum_range_succ',sum_range_succ' (fun i : ℕ => ((r:ℝ)+1-i)*w i),mul_add,
      add_sub_right_comm,mul_sum,← sum_sub_distrib,mul_sum]
    refine add_le_add (sum_le_sum fun i h => ?_) ?_
    · rw [← mul_assoc]
      exact loss_pt (l:=l) ha ht hrm e (mem_range.mp h)
    · rw [Nat.cast_zero,sub_zero,← mul_assoc]
      exact le_mul_of_one_le_left w0.le z0
  have te : w (r+1) = t^l*w r := by
    unfold w
    rw [← mul_pow]
    congr 1
    apply mul_right_cancel₀ (show (r:ℝ)+1 ≠ 0 by positivity)
    rw [step hrm.le,mul_comm t (B m a r),mul_assoc,e]
  change (∑ i ∈ range (r+1+1), w i) < (t^l+l*c/((r:ℝ)+1)) * ∑ i ∈ range (r+1), w i
  rw [sum_range_succ,te]
  linarith only [b,hbound,congrArg (fun u : ℝ => t^l*u) (sum_range_succ w r)]

-- For squares the convexity defect is exactly a sum of squared
-- differences. A linear weight telescopes against the row shift.
lemma square_one {a n : ℝ} (ha : 1 ≤ a) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : a*(u-v) = n*(u+a*v)) :
    (1+a)*(u^2+a*v^2) - (u+a*v)^2 ≤ a*n*(u^2-v^2) := by
  have e : 0 ≤ n*(u-v) := by
    by_cases hz : 0 < u+a*v
    · apply nonneg_of_mul_nonneg_left _ hz
      have hp : 0 ≤ a*(u-v)^2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith only [hp,congrArg (fun s : ℝ => s*(u-v)) h]
    have h₀ : 0 ≤ a*v := mul_nonneg (by linarith) hv
    have u0 : u=0 := by linarith
    have v0 : v=0 := by nlinarith
    rw [u0,v0]; simp
  have nn := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) hu) e
  linarith only [nn,congrArg (fun s : ℝ => s*(u-v)) h]

lemma square_growth {a : ℝ} (ha : 1 ≤ a) (r : ℕ) :
    ((1+a)^2 - a*(1+a)/((r:ℝ)+1)) * R r 2 a r ≤ R (r+1) 2 a (r+1) := by
  have ha0 : 0 < a := by linarith
  let f := B r a
  let v (i : ℕ) := if i=0 then 0 else f (i-1)
  let y (i : ℕ) := a - (1+a)*(i:ℝ)/((r:ℝ)+1)
  have pe (i : ℕ) : B (r+1) a i = f i + a*v i := by
    cases i with
    | zero => simp [f,B,v]
    | succ i =>
      simp only [f,B,v,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,Nat.choose_succ_succ',
        Nat.cast_add,pow_succ]
      ring
  have eq (i : ℕ) (hi : i ∈ range (r+2)) :
      a*(f i-v i) = y i * (f i + a*v i) := by
    cases i with
    | zero => simp [v,y]
    | succ i =>
      simp only [y, Nat.cast_succ,v,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,f]
      field_simp
      linear_combination (1+a)*step (show i ≤ r by simp at hi; omega) a
  have hg (i : ℕ) (hi : i ∈ range (r+2)) :
      (1+a)*(f i^2 + a*v i^2) - B (r+1) a i ^ 2 ≤ a*(y i*f i^2 - y i*v i^2) := by
    rw [pe,← mul_sub,← mul_assoc]
    exact square_one ha (by unfold f B; positivity)
      (by unfold v; split; exact le_rfl; unfold f B; positivity) (eq i hi)
  have hs := sum_le_sum hg
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib] at hs
  have st (g : ℕ → ℝ) :
      ∑ i ∈ range (r+2), g i*f i^2 = ∑ i ∈ range (r+1), g i*f i^2 := by
    rw [sum_range_succ]
    simp [f,B]
  have sv (g : ℕ → ℝ) :
      ∑ i ∈ range (r+2), g i*v i^2 = ∑ i ∈ range (r+1), g (i+1)*f i^2 := by
    rw [sum_range_succ']; simp [v]
  have st1 := st (fun _ => 1)
  have sv1 := sv (fun _ => 1)
  simp only [one_mul] at st1 sv1
  rw [st1,sv1,st y,sv y,← sum_sub_distrib] at hs
  have d (i : ℕ) : y i*f i^2-y (i+1)*f i^2 = (1+a)/((r:ℝ)+1)*f i^2 := by
    simp only [y,Nat.cast_succ]; ring
  simp only [d,← mul_sum] at hs
  unfold f at hs
  unfold R
  rw [mul_div_assoc a]
  linarith only [hs]

end
end GPPeak


namespace GPPeak
open OMA.S_arxiv_2604_14639 Finset

lemma wide_gap {a n t : ℝ} (ha : 2 ≤ a) (hn : 0 < n) (ht : a < t)
    (he : t*n+(1+a) ≤ (1+a)*n) (d : ℕ) :
    t^(d+2) + ((d:ℝ)+2)*3/n ≤ (1+a)*((1+a)*n/(n+1))^(d+1) := by
  have ht0 : 0 < t := by linarith
  have hz : t ≤ (1+a)*n/(n+1) := by
    rw [le_div_iff₀ (by positivity)]
    have : t < 1+a := lt_of_mul_lt_mul_right (by linarith : t*n < (1+a)*n) hn.le
    linarith
  have gp : ((d:ℝ)+2)*3 ≤ (1+a)*t^(d+1) := by
    induction d with
    | zero => push_cast; norm_num; nlinarith
    | succ d ih =>
      rw [pow_succ _ (d+1),← mul_assoc,Nat.cast_succ]
      nlinarith only [ih, show (0:ℝ) ≤ d by positivity,
        mul_le_mul ih (show (2:ℝ) ≤ t by linarith) (by norm_num) (by positivity)]
  have gap : ((d:ℝ)+2)*3/n ≤ (1+a-t)*t^(d+1) := by
    rw [div_le_iff₀ hn]
    linarith only [gp,mul_le_mul_of_nonneg_right he (pow_nonneg ht0.le (d+1))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hz (d+1)) (by linarith : 0 ≤ 1+a))
  rw [pow_succ t (d+1)]
  linarith only [gap]

theorem weight_dn {m r l a : ℕ} (ha : 2 ≤ a) (hl : 0 < l)
    (hr : 0 < r) (hrm : r < m)
    (hm : a*(m+1)+(a+1) ≤ (2*a+1)*(r+1))
    (he : l = 1 → a*(m+1)+4 ≤ (2*a+1)*(r+1)) :
    x m l a (r+1) < x m l a r := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0:ℝ) < a := by linarith
  by_cases hh : m ≤ 2*r+1
  · exact half_dn ha0 hl hr hrm hh
  let t := (a:ℝ)*(m-r:ℝ)/(r+1:ℝ)
  have hn : 0 < (r:ℝ)+1 := by positivity
  have eq : t*((r:ℝ)+1) = a*(m-r:ℝ) := div_mul_cancel₀ _ hn.ne'
  have ht : (a:ℝ) < t := by
    have h : 2*(r:ℝ)+1 < m := by exact_mod_cast lt_of_not_ge hh
    apply lt_of_mul_lt_mul_right _ hn.le
    rw [eq]; nlinarith
  have ht0 := ha0.trans ht
  have hq : (r:ℝ) ≤ (1/2:ℝ)*(t*(r+1:ℝ)+a) := by
    nlinarith [show (0:ℝ) ≤ r by positivity]
  have haux : ((r:ℝ)+1)*(a+t) ≤ 2*(t*(r+1:ℝ)+a) := by
    linarith only [mul_lt_mul_of_pos_right ht hn,ha0]
  have hgap : t*((r:ℝ)+1)+(1+a) ≤ (1+a)*((r:ℝ)+1) := by
    have e : (a:ℝ)*(m+1:ℝ)+(a+1:ℝ) ≤ (2*a+1:ℝ)*(r+1:ℝ) := by exact_mod_cast hm
    linarith only [e,eq]
  rcases (show l=1 ∨ 2 ≤ l by omega) with rfl | hl2
  · have h := growth_prefix ha0 ht0 hl hrm eq (by norm_num : 0 < (1/2:ℝ)) hq
      (by norm_num : (0:ℝ) < 4) (by norm_num; linarith only [haux])
    refine compare_dn ha0 (h.trans_le ?_) (delete ha0 r 0)
    apply mul_le_mul_of_nonneg_right _ (rp _ _ _ ha0).le
    have h4 : (a:ℝ)*(m+1:ℝ)+4 ≤ (2*a+1:ℝ)*(r+1:ℝ) := by exact_mod_cast he rfl
    norm_num
    rw [← le_sub_iff_add_le', div_le_iff₀ hn]
    linarith only [eq,h4]
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hl2
    rw [add_comm] at hd
    subst l
    have h := growth_prefix ha0 ht0 hl hrm eq (by norm_num : 0 < (1/2:ℝ)) hq
      (by norm_num : (0:ℝ) < 3) (by
        refine haux.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have hp : (1/2:ℝ)^(d+2) ≤ (1/2:ℝ)^2 := pow_le_pow_of_le_one
          (by norm_num) (by norm_num) (by omega)
        linarith)
    refine compare_dn ha0 (h.trans_le ?_) (delete ha0 r (d+1))
    apply mul_le_mul_of_nonneg_right _ (rp _ _ _ ha0).le
    push_cast
    exact wide_gap ha' hn ht hgap d

-- Comparisons propagate to smaller ambient rows since the forward
-- ratios of the coefficients increase with the ambient row.
lemma smaller {l m r : ℕ} (_ha : 0 < l)
    (h : x (m+1) l 1 (r+1) < x (m+1) l 1 r) (hr : r < m) :
    x m l 1 (r+1) < x m l 1 r := by
  have ch (i : ℕ) (hi : i ≤ m+1) :
      B m 1 i * ((m:ℝ)+1) = B (m+1) 1 i * ((m:ℝ)+1-i) := by
    have e := congrArg (fun b : ℕ => (b:ℝ)) (Nat.choose_mul_succ_eq m i)
    push_cast [Nat.cast_sub hi] at e
    simpa only [B,one_pow,mul_one] using e
  have t (i : ℕ) (hi : i ∈ range (r+1)) :
      B m 1 (r+1)^l * B (m+1) 1 i^l ≤ B (m+1) 1 (r+1)^l * B m 1 i^l := by
    have ir := mem_range.mp hi
    rw [← mul_pow,← mul_pow]
    apply pow_le_pow_left₀ (by unfold B; positivity)
    apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+1 by positivity)
    rw [mul_right_comm, ch _ (by omega),mul_assoc (B (m+1) 1 (r+1)) (B m 1 i),
      ch i (by omega),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by unfold B; positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (by exact_mod_cast ir.le) _) (by unfold B; positivity)
  have s := sum_le_sum t
  rw [← mul_sum,← mul_sum] at s
  change B m 1 (r+1)^l * R (m+1) l 1 r ≤ B (m+1) 1 (r+1)^l * R m l 1 r at s
  let u := R (m+1) l 1 (r+1) / R (m+1) l 1 r
  have p : 0 < (1:ℝ) := one_pos
  have hN : R m l 1 (r+1) ≤ u * R m l 1 r := by
    unfold u
    rw [div_mul_eq_mul_div,le_div_iff₀ (rp _ _ _ p),rs,rs]
    linarith only [s]
  change R (m+1) l 1 (r+1) / R (r+1) l 1 (r+1) < R (m+1) l 1 r / R r l 1 r at h
  rw [div_lt_div_iff₀ (rp _ _ _ p) (rp _ _ _ p)] at h
  have hD : u*R r l 1 r < R (r+1) l 1 (r+1) := by
    unfold u; rw [div_mul_eq_mul_div,div_lt_iff₀ (rp _ _ _ p)]
    linarith only [h]
  change R m l 1 (r+1) / R (r+1) l 1 (r+1) < R m l 1 r / R r l 1 r
  rw [div_lt_div_iff₀ (rp _ _ _ p) (rp _ _ _ p)]
  linarith only [mul_le_mul_of_nonneg_right hN (rp r l r p).le,
    mul_lt_mul_of_pos_left hD (rp m l r p)]

lemma down_m {l m r M : ℕ} (hl : 0 < l) (hr : r < m) (hm : m ≤ M)
    (h : x M l 1 (r+1) < x M l 1 r) : x m l 1 (r+1) < x m l 1 r := by
  induction M, hm using Nat.le_induction with
  | base => exact h
  | succ M hM ih => exact ih (smaller hl h (by omega))

lemma long_gap (n t : ℝ) (hn : 3 ≤ n) (ht : t*n=2*n-2) (d : ℕ) :
    t^(d+3)+((d:ℝ)+3)*2/n ≤ 2*(2*n/(n+1))^(d+2) := by
  have hn0 : 0 < n := by linarith
  have te : t=(2*n-2)/n := (eq_div_iff hn0.ne').mpr ht
  have ht0 : 0 ≤ t := by apply nonneg_of_mul_nonneg_left _ hn0; linarith
  have hz : t ≤ 2*n/(n+1) := by
    rw [te,div_le_div_iff₀ hn0 (by linarith)]
    linarith
  have hz' : 3/2 ≤ 2*n/(n+1) := by rw [le_div_iff₀ (by linarith)]; linarith
  induction d with
  | zero =>
    rw [te]; push_cast; norm_num
    field_simp
    have h := sub_nonneg.mpr hn
    linarith only [h,pow_nonneg h 2,pow_nonneg h 3,pow_nonneg h 4]
  | succ d ih =>
    have h1 : t^(d+3) * t ≤ t^(d+3) * (2*n/(n+1)) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    have h2 : ((d:ℝ)+1+3)*2/n ≤ ((d:ℝ)+3)*2/n * (2*n/(n+1)) := by
      rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hn0]
      nlinarith only [hz',mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg (α:=ℝ) d),
        Nat.cast_nonneg (α:=ℝ) d]
    rw [show d+1+3=d+3+1 by omega,pow_succ,show d+1+2=d+2+1 by omega,
      pow_succ (2*n/(n+1)) (d+2),Nat.cast_succ,← mul_assoc]
    exact (add_le_add h1 h2).trans (by rw [← add_mul]; gcongr)

lemma unit_far {m l r : ℕ} (hl : 2 ≤ l) (hr : 0 < r) (hrm : r < m)
    (hm : m ≤ 3*r) : x m l 1 (r+1) < x m l 1 r := by
  by_cases hh : m ≤ 2*r+1
  · exact half_dn one_pos (by omega) hr hrm hh
  apply down_m (by omega) hrm hm
  let t := (2*(r:ℝ))/((r:ℝ)+1)
  have hn : 3 ≤ (r:ℝ)+1 := by exact_mod_cast (show 3 ≤ r+1 by omega)
  have hn0 : 0 < (r:ℝ)+1 := by positivity
  have ht : t*((r:ℝ)+1)=2*r := div_mul_cancel₀ _ hn0.ne'
  have ht0 : 0 < t := by unfold t; positivity
  have e : t*((r:ℝ)+1) = 1*((↑(3*r):ℝ)-r) := by push_cast; linarith
  have hp : (1/2:ℝ)^l ≤ (1/2:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
  have h := growth_prefix one_pos ht0 (show 0 < l by omega) (show r < 3*r by omega) e
    (by norm_num : 0 < (1/2:ℝ)) (by linarith only [ht])
    (by norm_num : (0:ℝ) < 2) (by
      have hw := mul_le_mul_of_nonneg_right hp (show 0 ≤ t*((r:ℝ)+1)+1 by positivity)
      linarith only [ht,hw])
  by_cases h2 : l = 2
  · subst l
    refine compare_dn one_pos (h.trans_le ?_) (square_growth le_rfl r)
    apply mul_le_mul_of_nonneg_right _ (rp _ _ _ one_pos).le
    unfold t
    push_cast
    field_simp
    linarith
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 3 ≤ l by omega)
    rw [add_comm] at hd; subst l
    refine compare_dn one_pos (h.trans_le ?_) (delete one_pos r (d+2))
    apply mul_le_mul_of_nonneg_right _ (rp _ _ _ one_pos).le
    push_cast
    rw [one_add_one_eq_two]
    exact long_gap _ _ hn (by linarith only [ht]) d

lemma unit_one {m r : ℕ} (hr : 0 < r) (hrm : r < m)
    (hm : m < 3*r) : x m 1 1 (r+1) < x m 1 1 r := by
  apply down_m one_pos hrm (show m ≤ 3*r-1 by omega)
  let t := (2*(r:ℝ)-1)/((r:ℝ)+1)
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ht : t*((r:ℝ)+1)=2*r-1 := div_mul_cancel₀ _ (by positivity)
  have ht0 : 0 < t := div_pos (by linarith) (by positivity)
  have e : t*((r:ℝ)+1) = 1*((↑(3*r-1):ℝ)-r) := by
    push_cast [Nat.cast_sub (show 1 ≤ 3*r by omega)]; linarith
  have h := growth_prefix one_pos ht0 (show (0:ℕ) < 1 by norm_num)
    (show r < 3*r-1 by omega) e (by norm_num : 0 < (1/2:ℝ))
    (by linarith only [ht]) (by norm_num : (0:ℝ) < 3) (by norm_num; linarith only [ht])
  refine compare_dn one_pos (h.trans_le ?_) (delete one_pos r 0)
  apply mul_le_mul_of_nonneg_right _ (rp _ _ _ one_pos).le
  norm_num
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [ht]

end GPPeak


namespace GPPeak
open OMA.S_arxiv_2604_14639 Finset

-- The curvature error can be summed by parts exactly. Only a third
-- moment is needed for the resulting bound, even at very high powers.
lemma telescope (s t e : ℕ → ℝ) (d σ : ℝ) (hd : 0 ≤ d)
    (hs : ∀ i, s (i+1) = s i + t i)
    (ht : ∀ i, t (i+1) = t i + e i) (ht0 : t 0 = 0)
    (he : ∀ i, 0 ≤ e i) (hc : ∀ i, -d*e i ≤ σ*(e (i+1) - e i)) (l : ℕ) :
    2*σ*s l ≤ 2*σ*s 0 + (σ*((l:ℝ)-1)+(l:ℝ)^2/4*d)*t l := by
  let f (i : ℕ) := σ*(i:ℝ)*(l-i:ℝ)*e i +
    (σ*(2*(i:ℝ)-l-1)+(l:ℝ)^2/4*d)*t i - 2*σ*s i
  have inc (i : ℕ) (hi : i < l) : f i ≤ f (i+1) := by
    have il : (i:ℝ)+1 ≤ l := by exact_mod_cast hi
    have b := mul_le_mul_of_nonneg_left (hc i)
      (show 0 ≤ ((i:ℝ)+1)*(l-(i+1):ℝ) from mul_nonneg (by positivity) (sub_nonneg.mpr il))
    have g := mul_nonneg (mul_nonneg hd (he i)) (sq_nonneg ((l:ℝ)-2*(i+1)))
    unfold f
    rw [hs,ht,Nat.cast_succ]
    linarith only [b,g]
  have aux : ∀ i ≤ l, f 0 ≤ f i := by
    intro i
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih => intro h; exact (ih (by omega)).trans (inc i h)
  have h := aux l le_rfl
  simp only [f,Nat.cast_zero,ht0] at h
  linarith only [h]

lemma tilt_pt {a z σ b : ℝ} (dir : σ=1 ∧ b=a-1 ∨ σ= -1 ∧ b=a)
    (ha : 1 ≤ a) (hu : 0 ≤ 1+a*z) (hv : 0 ≤ 1-z)
    (l : ℕ) :
    2*σ*((1+a*z)^l+a*(1-z)^l) ≤ 2*σ*(1+a) +
      (σ*((l:ℝ)-1)+(l:ℝ)^2/4*(b*|z|))*(a*z*((1+a*z)^l-(1-z)^l)) := by
  let s (i : ℕ) := (1+a*z)^i+a*(1-z)^i
  let t (i : ℕ) := a*z*((1+a*z)^i-(1-z)^i)
  let e (i : ℕ) := a*z^2*(a*(1+a*z)^i+(1-z)^i)
  have ha0 : 0 < a := by linarith
  have hp (i : ℕ) : 0 ≤ e i := by unfold e; positivity
  have hq (i : ℕ) : 0 ≤ t i := by
    unfold t
    rcases le_total 0 z with h | h
    · have hh := mul_nonneg ha0.le h
      exact mul_nonneg hh (sub_nonneg.mpr (pow_le_pow_left₀ hv (by linarith) i))
    · have hh := mul_nonpos_of_nonneg_of_nonpos ha0.le h
      exact mul_nonneg_of_nonpos_of_nonpos hh (sub_nonpos.mpr (pow_le_pow_left₀ hu (by linarith) i))
  have hb : 0 ≤ b := by rcases dir with ⟨_,rfl⟩|⟨_,rfl⟩ <;> linarith
  have hc (i : ℕ) : -(b*|z|)*e i ≤ σ*(e (i+1)-e i) := by
    rcases dir with ⟨rfl,rfl⟩ | ⟨rfl,be⟩
    case inr =>
      subst b
      have x : (1+a*z)^(i+1) ≤ (1+a*|z|)*(1+a*z)^i := by
        rw [pow_succ']
        gcongr
        exact le_abs_self _
      have y : (1-z)^(i+1) ≤ (1+a*|z|)*(1-z)^i := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (by
          linarith only [neg_le_abs z,mul_le_mul_of_nonneg_right ha (abs_nonneg z)]) (by positivity)
      have xy := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left x ha0.le) y) (show 0 ≤ a*z^2 by positivity)
      unfold e; linarith only [xy]
    have eq : e (i+1)-e i = (a-1)*z*e i + a*z^2*t i := by
      unfold e t; rw [pow_succ,pow_succ]; ring
    rw [eq]
    have aux := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (neg_abs_le z) (sub_nonneg.mpr ha)) (hp i)
    linarith only [aux,mul_nonneg (show 0 ≤ a*z^2 by positivity) (hq i)]
  have h := telescope s t e _ σ (mul_nonneg hb (abs_nonneg z))
    (by intro i; unfold s t; simp only [pow_succ]; ring)
    (by intro i; unfold t e; simp only [pow_succ]; ring)
    (by simp [t]) hp hc l
  simpa only [s,t,pow_zero,mul_one] using h

lemma advance_pow {u v : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) {l : ℕ} (hl : 0 < l) :
    (u-v)*u^(l-1) ≤ u^l - v^l := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hu (l-1)) hv
  rw [sub_mul,← pow_succ',Nat.sub_add_cancel hl]
  rw [← pow_succ',Nat.sub_add_cancel hl] at h
  linarith only [h]

lemma sq_cost {u v w z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u+v ≤ w)
    (hz : w*z=u-v) {l : ℕ} (hl : 0 < l) :
    z^2*(u^l+v^l) ≤ z*(u^l-v^l) := by
  have aux {u v t : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) (ht : 0 ≤ t)
      (hh : (u+v)*t ≤ u-v) : t^2*(u^l+v^l) ≤ t*(u^l-v^l) := by
    have h₀ := advance_pow hv hu hl
    have h₁ : u^l+v^l ≤ (u+v)*u^(l-1) := by
      rw [add_mul,← pow_succ',Nat.sub_add_cancel hl]
      apply add_le_add_right
      simpa only [← pow_succ',Nat.sub_add_cancel hl] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hu (l-1)) hv
    rw [sq,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht
    refine (mul_le_mul_of_nonneg_left h₁ ht).trans ?_
    rw [← mul_assoc,mul_comm t]
    exact (mul_le_mul_of_nonneg_right hh (pow_nonneg (hv.trans hu) _)).trans h₀
  rcases le_total 0 z with h | h
  · have h' := mul_le_mul_of_nonneg_right hw h
    exact aux hv (by nlinarith only [hz,h',mul_nonneg (add_nonneg hu hv) h]) h (h'.trans_eq hz)
  · have h' := mul_le_mul_of_nonneg_right hw (neg_nonneg.mpr h)
    have hn : (v+u)*(-z) ≤ v-u := by linarith only [hz,h']
    have he := aux hu (sub_nonneg.mp (le_trans
      (mul_nonneg (add_nonneg hv hu) (neg_nonneg.mpr h)) hn)) (neg_nonneg.mpr h) hn
    linarith only [he]

lemma row_est {a z u v w σ b : ℝ} (dir : σ=1 ∧ b=a-1 ∨ σ= -1 ∧ b=a)
    (ha : 1 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 < w) (he : w=u+a*v) (hz : w*z=u-v) (l : ℕ) :
    2*σ*(u^l+a*v^l) ≤ 2*σ*(1+a)*(w/(1+a))^l +
      (σ*((l:ℝ)-1)+(l:ℝ)^2/4*(b*|z|))*(a*z*(u^l-v^l)) := by
  have ha0 : 0 < a := by linarith
  have hw : 0 < w/(1+a) := by positivity
  have h1 : w/(1+a)*(1+a*z)=u := by
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
    linarith only [he,congrArg (fun s : ℝ => a*s) hz]
  have h2 : w/(1+a)*(1-z)=v := by
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
    linarith only [he,hz]
  have hm := mul_le_mul_of_nonneg_left (tilt_pt dir ha
    (nonneg_of_mul_nonneg_right (hu.trans_eq h1.symm) hw)
    (nonneg_of_mul_nonneg_right (hv.trans_eq h2.symm) hw) l) (pow_pos hw l).le
  have e1 : (w/(1+a))^l*(1+a*z)^l=u^l := by rw [←mul_pow,h1]
  have e2 : (w/(1+a))^l*(1-z)^l=v^l := by rw [←mul_pow,h2]
  rw [← e1,← e2]
  linarith only [hm]

lemma third {u v y : ℕ → ℝ} {h : ℝ} {n : ℕ} (hh : 0 < h)
    (uy : ∀ i, y i - y (i+1) = h)
    (hu : ∀ i, 0 ≤ u i)
    (hs : ∀ g : ℕ → ℝ, ∑ i ∈ range n, g i*v i = ∑ i ∈ range n, g (i+1)*u i)
    (sqb : ∀ i ∈ range n, y i^2*(u i+v i) ≤ y i*(u i-v i)) :
    ∑ i ∈ range n, y i^3*(u i-v i) ≤ (3*h/2)*∑ i ∈ range n, y i*(u i-v i) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum sqb) (by positivity : 0 ≤ 3*h/2))
  simp only [mul_sub, sum_sub_distrib, mul_add, sum_add_distrib]
  rw [hs (fun i => y i ^ 3),hs (fun i => y i ^ 2),← sum_sub_distrib,← mul_add,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h0 : y i^3 - y (i+1)^3 ≤ 3*h/2*(y i^2+y (i+1)^2) := by
    rw [show y i = h + y (i+1) by linarith only [uy i]]
    linarith only [show 0 < h^3 by positivity]
  linarith only [mul_le_mul_of_nonneg_right h0 (hu i)]

lemma aggregate {n l : ℕ} {a h c σ b : ℝ}
    (dir : σ=1 ∧ b=a-1 ∨ σ= -1 ∧ b=a) (hc : 0 ≤ c) {u v w z : ℕ → ℝ}
    (ha : 1 ≤ a) (hl : 0 < l) (hh : 0 < h)
    (hz : ∀ i, z i - z (i+1)=h)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hw : ∀ i ∈ range n, 0 < w i)
    (he : ∀ i ∈ range n, w i = u i+a*v i)
    (hf : ∀ i ∈ range n, w i*z i=u i-v i)
    (hs : ∀ g : ℕ → ℝ, ∑ i ∈ range n, g i*v i^l = ∑ i ∈ range n, g (i+1)*u i^l)
    (hsm : 3*h*((l:ℝ)^2/4*b)^2 ≤ 2*c^2) :
    (2*(1+a)*σ-(σ*(l-1:ℝ)+c)*(a*h))*(∑ i ∈ range n, u i^l) ≤
      (2*(1+a)*σ)*∑ i ∈ range n, (w i/(1+a))^l := by
  let T := fun i => z i*(u i^l-v i^l)
  let k := (l:ℝ)^2/4*b
  have h0 : 0 < a := by linarith
  have bnd (i : ℕ) (hi : i ∈ range n) : z i^2*(u i^l+v i^l) ≤ T i := by
    apply sq_cost (hu i) (hv i) _ (hf i hi) hl
    rw [he i hi]; nlinarith only [mul_le_mul_of_nonneg_right ha (hv i)]
  have h3 := third hh hz (fun i => pow_nonneg (hu i) l) hs bnd
  change _ ≤ 3*h/2 * ∑ i ∈ range n, T i at h3
  have ht (i : ℕ) (hi : i ∈ range n) : 0 ≤ T i :=
    le_trans (mul_nonneg (sq_nonneg _) (add_nonneg (pow_nonneg (hu _) _) (pow_nonneg (hv _) _))) (bnd i hi)
  have ex (i : ℕ) (hi : i ∈ range n) :
      2*c*(k*|z i| * T i) ≤ c^2*T i+k^2*(z i^3*(u i^l-v i^l)) := by
    have aux := mul_nonneg (sq_nonneg (c-k*|z i|)) (ht i hi)
    have es : |z i| ^2=z i^2 := sq_abs _
    unfold T at aux ⊢
    linarith only [aux,congrArg (fun s : ℝ => k^2*s*(z i*(u i^l-v i^l))) es]
  have hE : ∑ i ∈ range n, k*|z i| * T i ≤ c * ∑ i ∈ range n, T i := by
    rcases hc.eq_or_lt with rfl | hc'
    · change 3*h*k^2 ≤ 2*(0:ℝ)^2 at hsm
      have hk : k=0 := by
        by_contra hn
        have := mul_pos (show 0 < 3*h by positivity) (sq_pos_of_ne_zero hn)
        linarith
      simp [hk]
    have H := sum_le_sum ex
    rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at H
    apply le_of_mul_le_mul_left _ (show 0 < 2*c by positivity)
    change 3*h*k^2 ≤ 2*c^2 at hsm
    linarith only [H,mul_le_mul_of_nonneg_left h3 (sq_nonneg k),
      mul_le_mul_of_nonneg_right hsm (sum_nonneg ht)]
  have sumT : ∑ i ∈ range n, T i = h*∑ i ∈ range n, u i^l := by
    simp only [T,mul_sub,sum_sub_distrib]
    rw [hs z,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by rw [← sub_mul,hz]
  have hn := hs (fun _ => 1)
  simp only [one_mul] at hn
  have hi (i : ℕ) (hi : i ∈ range n) :
      2*σ*(u i^l+a*v i^l) ≤ (2*(1+a)*σ)*(w i/(1+a))^l+
        σ*((l:ℝ)-1)*a*T i+a*(k*|z i| * T i) := by
    unfold k T
    linarith only [row_est dir ha (hu i) (hv i) (hw i hi) (he i hi) (hf i hi) l]
  have hi' := sum_le_sum hi
  rw [← mul_sum,sum_add_distrib,← mul_sum,hn,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum,sumT] at hi'
  rw [sumT] at hE
  linarith only [hi',mul_le_mul_of_nonneg_left hE h0.le]

lemma D_control {a c σ b : ℝ} {l : ℕ}
    (dir : σ=1 ∧ b=a-1 ∨ σ= -1 ∧ b=a) (ha1 : 1 ≤ a) (hc : 0 ≤ c) (hl : 0 < l) (r : ℕ)
    (hn : 3*(1+a)*b^2*(l:ℝ)^4 ≤ 32*c^2*a*((r:ℝ)+1)) :
    (1+a)^l*(σ-(σ*((l:ℝ)-1)+c)/(2*((r:ℝ)+1))) * R r l a r ≤ σ*R (r+1) l a (r+1) := by
  have ha0 : 0 < a := by linarith
  let h := (1+a)/(a*((r:ℝ)+1))
  let z (i : ℕ) := 1-h*i
  let u := B r a
  let v (i : ℕ) := if i=0 then 0 else u (i-1)
  let w := B (r+1) a
  have hh : 0 < h := by unfold h; positivity
  have hz (i : ℕ) : z i - z (i+1)=h := by simp only [z,Nat.cast_succ]; ring
  have hu (i : ℕ) : 0 ≤ u i := by unfold u B; positivity
  have hv (i : ℕ) : 0 ≤ v i := by unfold v; split; exact le_rfl; exact hu _
  have hw (i : ℕ) (hi : i ∈ range (r+2)) : 0 < w i := bp ha0 (by exact Nat.le_of_lt_succ (mem_range.mp hi))
  have he (i : ℕ) (_ : i ∈ range (r+2)) : w i = u i + a*v i := by
    cases i with
    | zero => simp [u,v,w,B]
    | succ i =>
      simp only [w,v,u,B,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,Nat.choose_succ_succ',
        Nat.cast_add,pow_succ]
      ring
  have hf (i : ℕ) (hi : i ∈ range (r+2)) : w i*z i = u i-v i := by
    have e := congrArg (fun b : ℕ => (b:ℝ)) (Nat.choose_mul_succ_eq r i)
    push_cast [Nat.cast_sub (show i ≤ r+1 by exact Nat.le_of_lt_succ (mem_range.mp hi))] at e
    have hu' : u i*((r:ℝ)+1) = w i*((r:ℝ)+1-i) := by
      unfold u w B; linear_combination (a^i)*e
    unfold z h
    field_simp
    linear_combination -(1+a)*hu' - ((r:ℝ)+1)*he i hi
  have up (g : ℕ → ℝ) :
      ∑ i ∈ range (r+2), g i*u i^l = ∑ i ∈ range (r+1), g i*u i^l := by
    rw [sum_range_succ]; simp [u,B,zero_pow hl.ne']
  have hs (g : ℕ → ℝ) :
      ∑ i ∈ range (r+2), g i*v i^l = ∑ i ∈ range (r+2), g (i+1)*u i^l := by
    rw [up (fun i => g (i+1)),sum_range_succ']; simp [v,zero_pow hl.ne']
  have hsm : 3*h*((l:ℝ)^2/4*b)^2 ≤ 2*c^2 := by
    unfold h
    field_simp
    linarith only [hn]
  have H := aggregate dir hc ha1 hl hh hz hu hv hw he hf hs hsm
  have U := up (fun _ => 1)
  simp only [one_mul] at U
  simp only [U,div_pow,← sum_div] at H
  change (2*(1+a)*σ-(σ*((l:ℝ)-1)+c)*(a*h))*R r l a r ≤
    2*(1+a)*σ*(R (r+1) l a (r+1)/(1+a)^l) at H
  have eq : (2*(1+a)*σ-(σ*((l:ℝ)-1)+c)*(a*h)) =
      2*(1+a)*(σ-(σ*((l:ℝ)-1)+c)/(2*((r:ℝ)+1))) := by unfold h; field_simp
  rw [eq,mul_assoc,mul_assoc (2*(1+a)) σ,← mul_div_assoc] at H
  have H' := le_of_mul_le_mul_left H (show 0 < 2*(1+a) by positivity)
  rw [le_div_iff₀ (by positivity)] at H'
  linarith only [H']

lemma refined_D {a c : ℝ} {l : ℕ} (ha1 : 1 ≤ a) (hc : 0 ≤ c) (hl : 0 < l) (r : ℕ)
    (hn : 3*(1+a)*(a-1)^2*(l:ℝ)^4 ≤ 32*c^2*a*((r:ℝ)+1)) :
    (1+a)^l*(1-((l:ℝ)-1+c)/(2*((r:ℝ)+1))) * R r l a r ≤ R (r+1) l a (r+1) := by
  simpa only [one_mul] using D_control (σ:=1) (Or.inl ⟨rfl,rfl⟩) ha1 hc hl r hn

lemma reverse_D {a c : ℝ} {l : ℕ} (ha1 : 1 ≤ a) (hc : 0 ≤ c) (hl : 0 < l) (r : ℕ)
    (hn : 3*(1+a)*a^2*(l:ℝ)^4 ≤ 32*c^2*a*((r:ℝ)+1)) :
    R (r+1) l a (r+1) ≤ (1+a)^l*(1-((l:ℝ)-1-c)/(2*((r:ℝ)+1))) * R r l a r := by
  have H := D_control (σ:= -1) (Or.inr ⟨rfl,rfl⟩) ha1 hc hl r hn
  rw [show -1*((l:ℝ)-1)+c= -((l:ℝ)-1-c) by ring,neg_div] at H
  linarith only [H]

end GPPeak


namespace GPPeak
open OMA.S_arxiv_2604_14639 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2.lean
lemma quadratic (l : ℕ) (h : ℝ) (h0 : 0 ≤ h) (h2 : h ≤ 2) :
    (1-h/2)^l ≤ 1 - l*h/2 + l*((l:ℝ)-1)*h^2/8 := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [pow_succ,Nat.cast_succ]
    apply le_trans (mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1-h/2))
    have hp : 0 ≤ (l:ℝ)*((l:ℝ)-1) := by
      by_cases h : l=0
      · simp [h]
      · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
    linarith only [mul_nonneg hp (show 0 ≤ h^3 by positivity)]

lemma compare_mid {n a c t b : ℝ} {l : ℕ}
    (ha : 0 < a) (hn : 1 ≤ n) (he : t*n=(1+a)*n-(1+a)/2)
    (hx : (1+a)^l * ((1-c)*4*n - (l:ℝ)*(l-1:ℝ)) ≥ 8*l*b*n) :
    t^l + l*b/n ≤ (1+a)^l*(1-((l:ℝ)-1+c)/(2*n)) := by
  have hn0 : 0 < n := by linarith
  have hq := quadratic l (1/n) (by positivity)
    ((div_le_iff₀ hn0).mpr (by linarith))
  have ht : t = (1+a)*(1-1/n/2) := by field_simp; linarith only [he]
  rw [ht,mul_pow]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hq
    (show 0 ≤ (1+a)^l by positivity)) _).trans ?_
  field_simp
  linarith only [hx]

lemma mid_prefix {m r l : ℕ} {a t : ℝ} (ha : 1 ≤ a)
    (hrm : r < m) (hl : 4 ≤ l)
    (e : t*((r:ℝ)+1)=a*(m-r:ℝ)) (he : t*((r:ℝ)+1)=(1+a)*((r:ℝ)+1)-(1+a)/2)
    (h₀ : a=1 ∨ 3 ≤ a) :
    R m l a (r+1) < (t^l + l*(if a=1 then 8/5 else 3)/((r:ℝ)+1)) * R m l a r := by
  have ha0 : 0 < a := by linarith
  have ht : 0 < t := by
    apply pos_of_mul_pos_left _ (show (0:ℝ) ≤ r+1 by positivity)
    rw [e]; exact mul_pos ha0 (sub_pos.mpr (by exact_mod_cast hrm))
  have hq : (r:ℝ) ≤ 1/2 * (t*((r:ℝ)+1)+a) := by
    nlinarith only [ha,he, mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) r)]
  have hp : (1/2:ℝ)^l ≤ (1/2:ℝ)^4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
  have hp' := mul_le_mul_of_nonneg_right hp (show 0 ≤ t*((r:ℝ)+1)+a by positivity)
  refine growth_prefix ha0 ht (by omega) hrm e (by norm_num : (0:ℝ) < 1/2) hq
    (by split <;> norm_num) ?_
  rcases h₀ with h | h
  · rw [h] at he hp' ⊢
    simp only [if_true]
    linarith only [he,hp']
  · rw [if_neg (show a ≠ 1 by linarith)]
    linarith only [he,hp',ha,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) r),
      Nat.cast_nonneg (α:=ℝ) r]

lemma weight_power (a : ℝ) (ha : 3 ≤ a) (l : ℕ) (hl : 4 ≤ l) :
    64*(l:ℝ) ≤ (1+a)^l := by
  have h : 64*(l:ℝ) ≤ 4^l := by
    induction l, hl using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,show (4:ℝ) ≤ k by exact_mod_cast hk]
  exact h.trans (pow_le_pow_left₀ (by norm_num) (by linarith) l)

lemma mid_weight {m r l : ℕ} {a : ℝ} (ha : 3 ≤ a) (hl : 4 ≤ l) (hrm : r < m)
    (he : a*(m-r:ℝ)=(1+a)*((r:ℝ)+1)-(1+a)/2)
    (hn : 3*(a-1)^2*(l:ℝ)^4 ≤ 16*((r:ℝ)+1)) :
    x m l a (r+1) < x m l a r := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  let t := a*(m-r:ℝ)/((r:ℝ)+1)
  have eq : t*((r:ℝ)+1) = a*(m-r:ℝ) := div_mul_cancel₀ _ (by positivity)
  have hN := mid_prefix ha1 hrm hl eq (eq.trans he) (Or.inr ha)
  rw [if_neg (show a ≠ 1 by linarith)] at hN
  have hD := refined_D ha1 (by norm_num : (0:ℝ) ≤ 5/6) (show 0 < l by omega) r (by
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ 1+a by positivity),
      mul_le_mul_of_nonneg_right ha (show 0 ≤ (r:ℝ)+1 by positivity),
      show 0 ≤ (r:ℝ)+1 by positivity])
  refine compare_dn ha0 (hN.trans_le (mul_le_mul_of_nonneg_right
    (compare_mid ha0 (by simp) (eq.trans he) ?_) (rp _ _ _ ha0).le)) hD
  have h4 : 4 ≤ (l:ℝ) := by exact_mod_cast hl
  have h1 : 12*(l:ℝ)^2 ≤ (r:ℝ)+1 := by
    have hs : (2:ℝ)^2 ≤ (a-1)^2 := by gcongr; linarith
    have hb : (4:ℝ)^2 ≤ (l:ℝ)^2 := by gcongr
    linarith only [hn,mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ l^4 by positivity),
      mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ l^2 by positivity)]
  have h2 := mul_le_mul_of_nonneg_left
    (show 3/8*((r:ℝ)+1) ≤ (1-5/6)*4*((r:ℝ)+1)-(l:ℝ)*(l-1:ℝ) by
      linarith only [h1,h4,show 0 ≤ (r:ℝ)+1 by positivity])
    (show 0 ≤ (1+a)^l by positivity)
  linarith only [h2,mul_le_mul_of_nonneg_right (weight_power a ha l hl)
    (show 0 ≤ (r:ℝ)+1 by positivity)]

lemma mid_square {m r : ℕ} {a : ℝ} (ha : 3 ≤ a) (hrm : r < m)
    (he : a*(m-r:ℝ)=(1+a)*((r:ℝ)+1)-(1+a)/2)
    (hn : a ≤ r) (hb : 4 ≤ a ∨ 10 ≤ (r:ℝ)) :
    x m 2 a (r+1) < x m 2 a r := by
  have ha0 : 0 < a := by linarith
  let t := a*(m-r:ℝ)/((r:ℝ)+1)
  have et : t*((r:ℝ)+1) = a*(m-r:ℝ) := div_mul_cancel₀ _ (by positivity)
  have ht : 0 < t := div_pos (mul_pos ha0 (sub_pos.mpr (by exact_mod_cast hrm))) (by positivity)
  let c := (1+a)/2*(1-(1+a)/(4*((r:ℝ)+1)))
  have hc : 0 < c := mul_pos (by positivity)
    (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith)))
  have hq : (r:ℝ) ≤ 1/(1+a) * (t*((r:ℝ)+1)+a) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),et,he]; linarith
  have hp : ((r:ℝ)+1)*(a+t) ≤ c*(1-(1/(1+a))^2)*(t*((r:ℝ)+1)+a) := by
    have h1 : 1- (1/(1+a))^2 ≥ 0 := by
      have he1 : 1/(1+a) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      exact sub_nonneg.mpr (pow_le_one₀ (by positivity) he1)
    have e : ((r:ℝ)+1)*(a+t) = (2*(1+a)-1)*((r:ℝ)+1)-(1+a)/2 := by linarith only [et,he]
    rw [e]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show (1+a)*((r:ℝ)+1) ≤ t*((r:ℝ)+1)+a by linarith) (mul_nonneg hc.le h1))
    have bound : (1+a)*((1+a)^2-5) ≤ 4*((1+a)^2-4*(1+a)+1)*((r:ℝ)+1) := by
      rcases hb with h | h
      · have pp := sub_nonneg.mpr h
        have rr := sub_nonneg.mpr hn
        linarith only [pp,sq_nonneg (a-4),pow_nonneg pp 3,rr,
          mul_nonneg pp rr,mul_nonneg (sq_nonneg (a-4)) rr]
      · have pp := sub_nonneg.mpr ha
        have rr := sub_nonneg.mpr hn
        linarith only [pp,sq_nonneg (a-3),pow_nonneg pp 3,h,
          mul_nonneg pp rr,mul_nonneg (sq_nonneg (a-3)) rr]
    unfold c
    have ident : (1+a)/2*(1-(1+a)/(4*((r:ℝ)+1)))*(1-(1/(1+a))^2)*((1+a)*((r:ℝ)+1)) =
        ((1+a)^2-1)/2*((r:ℝ)+1-(1+a)/4) := by field_simp
    rw [ident]
    linarith only [bound]
  have hN := growth_prefix ha0 ht (by decide : (0:ℕ) < 2) hrm et
    (by positivity : 0 < 1/(1+a)) hq hc hp
  refine compare_dn ha0 (hN.trans_le ?_) (square_growth (by linarith : 1 ≤ a) r)
  apply mul_le_mul_of_nonneg_right _ (rp _ _ _ ha0).le
  have tt : t = ((1+a)*((r:ℝ)+1)-(1+a)/2)/((r:ℝ)+1) := (eq_div_iff (by positivity)).mpr (et.trans he)
  rw [tt]
  unfold c
  push_cast
  exact le_of_eq (by field_simp; ring)

lemma unit_small {r l : ℕ} (hl : 4 ≤ l)
    (hs : (l ≤ 5 ∧ 15 ≤ r+1) ∨ (6 ≤ l ∧ 14*(r+1) ≥ 5*l*(l-1))) :
    x (3*r+1) l 1 (r+1) < x (3*r+1) l 1 r := by
  let t := ((r:ℝ)+1-1/2)*2/((r:ℝ)+1)
  have et : t*((r:ℝ)+1) = ((r:ℝ)+1-1/2)*2 := div_mul_cancel₀ _ (by positivity)
  have eq : t*((r:ℝ)+1)=1*(↑(3*r+1)-r:ℝ) := by push_cast; linarith only [et]
  have he : t*((r:ℝ)+1)=(1+(1:ℝ))*((r:ℝ)+1)-(1+1)/2 := by linarith only [et]
  have hN := mid_prefix le_rfl (by omega : r < 3*r+1) hl eq he (Or.inl rfl)
  rw [if_pos rfl] at hN
  have hD := refined_D (le_rfl : (1:ℝ) ≤ 1) (le_rfl : (0:ℝ) ≤ 0) (show 0 < l by omega) r (by norm_num)
  refine compare_dn one_pos (hN.trans_le (mul_le_mul_of_nonneg_right
    (compare_mid one_pos (by simp) he ?_) (rp _ _ _ one_pos).le)) hD
  rcases hs with ⟨hl5,hr⟩ | ⟨hl6,hr⟩
  · have hn : (15:ℝ) ≤ r+1 := by exact_mod_cast hr
    interval_cases l <;> norm_num <;> linarith
  · have h : (32:ℝ)*l ≤ 3*2^l := by
      clear hN hD hl hr
      induction l,hl6 using Nat.le_induction with
      | base => norm_num
      | succ d hd ih =>
        rw [pow_succ,Nat.cast_succ]; linarith only [ih,show (6:ℝ) ≤ d by exact_mod_cast hd]
    have hn : 5*(l:ℝ)*(l-1:ℝ) ≤ 14*((r:ℝ)+1) := by
      have hb := (Nat.cast_le (α:=ℝ)).mpr hr
      push_cast [Nat.cast_sub (show 1 ≤ l by omega)] at hb
      exact hb
    rw [one_add_one_eq_two]
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ (2:ℝ)^l by positivity),
      mul_le_mul_of_nonneg_right h (show 0 ≤ (r:ℝ)+1 by positivity)]

end GPPeak


namespace GPUnit
open OMA.S_arxiv_2604_14639 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H2.lean
-- Adapted from @Oceanswave.
lemma case_l1 (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ range (k + 1), (3 * k).choose i) * (∑ i ∈ range (k + 2), (k + 1).choose i) ≠
      (∑ i ∈ range (k + 2), (3 * k).choose i) * (∑ i ∈ range (k + 1), k.choose i) := by
  by_cases hsmall : k ≤ 4
  · interval_cases k <;> decide
  have hk5 : 5 ≤ k := by omega
  have hpre : ∀ j ≤ k - 3, (k + 4) * ∑ i ∈ range (j + 1), (3 * k).choose i ≤ (2 * k + 3) * (3 * k).choose j := by
    intro j; induction j with
    | zero => intro _; simp; omega
    | succ j ih =>
      intro hj; have hprev := ih (by omega); rw [Finset.sum_range_succ, mul_add]
      have hch := Nat.choose_succ_right_eq (3 * k) j
      have h1 : (2 * k + 3) * (j + 1) ≤ (k - 1) * (3 * k - j) := by
        have hjz : (j : ℤ) + 1 ≤ (k : ℤ) - 3 := by omega
        have hkz : (5 : ℤ) ≤ (k : ℤ) := by omega
        zify [show 1 ≤ k by omega, show j ≤ 3 * k by omega]
        nlinarith
      have h2 : (2 * k + 3) * (3 * k).choose j * (j + 1) ≤ (k - 1) * (3 * k).choose (j + 1) * (j + 1) :=
        calc _ = (2 * k + 3) * (j + 1) * (3 * k).choose j := by ring
          _ ≤ (k - 1) * (3 * k - j) * (3 * k).choose j := Nat.mul_le_mul_right _ h1
          _ = (k - 1) * ((3 * k).choose j * (3 * k - j)) := by ring
          _ = (k - 1) * ((3 * k).choose (j + 1) * (j + 1)) := by rw [← hch]
          _ = _ := by ring
      have := Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos j)
      have : (k - 1) + (k + 4) = 2 * k + 3 := by omega
      nlinarith
  rw [Nat.sum_range_choose, Nat.sum_range_choose, Finset.sum_range_succ _ (k + 1), pow_succ]
  intro heq
  have hsum_eq : ∑ i ∈ range (k + 1), (3 * k).choose i = (3 * k).choose (k + 1) := by
    have : 0 < 2 ^ k := by positivity
    nlinarith
  have hp := hpre (k - 3) le_rfl
  have hc0 := Nat.choose_succ_right_eq (3 * k) (k - 3)
  have hc1 := Nat.choose_succ_right_eq (3 * k) (k - 2)
  have hc2 := Nat.choose_succ_right_eq (3 * k) (k - 1)
  have hc3 := Nat.choose_succ_right_eq (3 * k) k
  rw [show k - 3 + 1 = k - 2 by omega, show 3 * k - (k - 3) = 2 * k + 3 by omega] at hc0
  rw [show k - 2 + 1 = k - 1 by omega, show 3 * k - (k - 2) = 2 * k + 2 by omega] at hc1
  rw [show k - 1 + 1 = k by omega, show 3 * k - (k - 1) = 2 * k + 1 by omega] at hc2
  rw [show 3 * k - k = 2 * k by omega] at hc3
  have hsplit : ∑ i ∈ range (k + 1), (3 * k).choose i =
      ∑ i ∈ range (k - 3 + 1), (3 * k).choose i + (3 * k).choose (k - 2) +
        (3 * k).choose (k - 1) + (3 * k).choose k := by
    rw [show k + 1 = (k - 2) + 1 + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, show k - 3 + 1 = k - 2 by omega, show k - 2 + 1 = k - 1 by omega,
      show k - 2 + 2 = k by omega]
  have hm0 : (k + 4) * ∑ i ∈ range (k - 3 + 1), (3 * k).choose i ≤ (k - 2) * (3 * k).choose (k - 2) := by
    rw [Nat.mul_comm (2 * k + 3)] at hp; rw [← hc0] at hp; linarith
  have hm1 : (k + 4) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i + (3 * k).choose (k - 2)) ≤
      (k - 1) * (3 * k).choose (k - 1) := by
    have hk_eq1 : (k - 2) + (k + 4) = 2 * k + 2 := by omega
    have : (k + 4) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i + (3 * k).choose (k - 2)) ≤
        (2 * k + 2) * (3 * k).choose (k - 2) := by nlinarith
    rw [Nat.mul_comm (2 * k + 2)] at this; rw [← hc1] at this; linarith
  have hm2 : (k + 4) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i + (3 * k).choose (k - 2) +
      (3 * k).choose (k - 1)) ≤ (2 * k + 3) * (3 * k).choose (k - 1) := by
    have hk_eq2 : (k - 1) + (k + 4) = 2 * k + 3 := by omega
    nlinarith
  have hm3 : (k + 4) * (2 * k + 1) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i +
      (3 * k).choose (k - 2) + (3 * k).choose (k - 1)) ≤ (2 * k + 3) * k * (3 * k).choose k :=
    calc _ = (2 * k + 1) * ((k + 4) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i +
              (3 * k).choose (k - 2) + (3 * k).choose (k - 1))) := by ring
      _ ≤ (2 * k + 1) * ((2 * k + 3) * (3 * k).choose (k - 1)) := Nat.mul_le_mul_left _ hm2
      _ = (2 * k + 3) * ((3 * k).choose (k - 1) * (2 * k + 1)) := by ring
      _ = (2 * k + 3) * ((3 * k).choose k * k) := by rw [← hc2]
      _ = _ := by ring
  have hlt := Nat.mul_lt_mul_of_pos_right (show (2 * k + 3) * k * (k + 1) +
    (k + 4) * (2 * k + 1) * (k + 1) < (k + 4) * (2 * k + 1) * (2 * k) by nlinarith)
    (Nat.choose_pos (show k ≤ 3 * k by omega))
  have hm4 : (k + 4) * (2 * k + 1) * (2 * k) * (3 * k).choose k =
      (k + 4) * (2 * k + 1) * (k + 1) * (3 * k).choose (k + 1) := by
    calc _ = (k + 4) * (2 * k + 1) * ((3 * k).choose k * (2 * k)) := by ring
      _ = (k + 4) * (2 * k + 1) * ((3 * k).choose (k + 1) * (k + 1)) := by rw [← hc3]
      _ = _ := by ring
  rw [hsplit] at hsum_eq
  have hm3' := Nat.mul_le_mul_right (k + 1) hm3
  have hsum' : (k + 4) * (2 * k + 1) * (k + 1) * (3 * k).choose (k + 1) =
      (k + 4) * (2 * k + 1) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i +
        (3 * k).choose (k - 2) + (3 * k).choose (k - 1)) * (k + 1) +
      (k + 4) * (2 * k + 1) * (k + 1) * (3 * k).choose k := by
    rw [← hsum_eq]; ring
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.lean
lemma nat_of_x_eq (m l r : ℕ) (h : x m l (1 : ℝ) r = x m l (1 : ℝ) (r + 1)) :
    (∑ i ∈ Finset.range (r + 1), (m.choose i) ^ l) *
        (∑ i ∈ Finset.range (r + 2), ((r + 1).choose i) ^ l) =
      (∑ i ∈ Finset.range (r + 2), (m.choose i) ^ l) *
        (∑ i ∈ Finset.range (r + 1), (r.choose i) ^ l) := by
  have hD1 : (0 : ℝ) < ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * (1 : ℝ) ^ i) ^ l :=
    by apply Finset.sum_pos' (fun i _ => by positivity); exact ⟨0,by simp,by simp⟩
  have hD2 : (0 : ℝ) < ∑ i ∈ Finset.range (r + 2), (((r + 1).choose i : ℝ) * (1 : ℝ) ^ i) ^ l :=
    by apply Finset.sum_pos' (fun i _ => by positivity); exact ⟨0,by simp,by simp⟩
  unfold x at h
  rw [div_eq_div_iff hD1.ne' hD2.ne'] at h
  simp only [one_pow, mul_one] at h
  exact_mod_cast h

lemma choose_prefix_bound (k : ℕ) (hk : 1 ≤ k) : ∀ j : ℕ, j ≤ k →
    (k + 2) * ∑ i ∈ Finset.range j, (3 * k + 1).choose i < k * (3 * k + 1).choose j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.choose_zero_right, mul_one]
    omega
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    rw [Finset.sum_range_succ, mul_add]
    have hstep : (2 * k + 2) * (3 * k + 1).choose j ≤ k * (3 * k + 1).choose (j + 1) := by
      have hch := Nat.choose_succ_right_eq (3 * k + 1) j
      have hsub : 2 * k + 2 ≤ 3 * k + 1 - j := by omega
      have h1 : (2 * k + 2) * (j + 1) ≤ k * (3 * k + 1 - j) := by nlinarith
      have h2 : (2 * k + 2) * (3 * k + 1).choose j * (j + 1) ≤
          k * (3 * k + 1).choose (j + 1) * (j + 1) := by
        calc (2 * k + 2) * (3 * k + 1).choose j * (j + 1)
            = (2 * k + 2) * (j + 1) * (3 * k + 1).choose j := by ring
          _ ≤ k * (3 * k + 1 - j) * (3 * k + 1).choose j := Nat.mul_le_mul_right _ h1
          _ = k * ((3 * k + 1).choose j * (3 * k + 1 - j)) := by ring
          _ = k * ((3 * k + 1).choose (j + 1) * (j + 1)) := by rw [← hch]
          _ = k * (3 * k + 1).choose (j + 1) * (j + 1) := by ring
      exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos j)
    linarith

lemma choose_sum_lt_mod1 (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (k + 1), (3 * k + 1).choose i < (3 * k + 1).choose (k + 1) := by
  have hpre := choose_prefix_bound k hk k le_rfl
  rw [Finset.sum_range_succ]
  have h1 : (k + 2) * (∑ i ∈ Finset.range k, (3 * k + 1).choose i + (3 * k + 1).choose k) <
      (2 * k + 2) * (3 * k + 1).choose k := by
    rw [mul_add]; linarith
  have hch := Nat.choose_succ_right_eq (3 * k + 1) k
  have hsub : 3 * k + 1 - k = 2 * k + 1 := by omega
  rw [hsub] at hch
  have hpos : 0 < (3 * k + 1).choose k := Nat.choose_pos (by omega)
  have h2 : (2 * k + 2) * (k + 1) < (2 * k + 1) * (k + 2) := by nlinarith
  have h3 : (k + 2) * (k + 1) *
        (∑ i ∈ Finset.range k, (3 * k + 1).choose i + (3 * k + 1).choose k) <
      (k + 2) * (k + 1) * (3 * k + 1).choose (k + 1) := by
    calc (k + 2) * (k + 1) *
            (∑ i ∈ Finset.range k, (3 * k + 1).choose i + (3 * k + 1).choose k)
        = (k + 1) * ((k + 2) *
            (∑ i ∈ Finset.range k, (3 * k + 1).choose i + (3 * k + 1).choose k)) := by ring
      _ < (k + 1) * ((2 * k + 2) * (3 * k + 1).choose k) :=
          Nat.mul_lt_mul_of_pos_left h1 (Nat.succ_pos k)
      _ = (2 * k + 2) * (k + 1) * (3 * k + 1).choose k := by ring
      _ < (2 * k + 1) * (k + 2) * (3 * k + 1).choose k := Nat.mul_lt_mul_of_pos_right h2 hpos
      _ = (k + 2) * ((3 * k + 1).choose k * (2 * k + 1)) := by ring
      _ = (k + 2) * ((3 * k + 1).choose (k + 1) * (k + 1)) := by rw [← hch]
      _ = (k + 2) * (k + 1) * (3 * k + 1).choose (k + 1) := by ring
  exact Nat.lt_of_mul_lt_mul_left h3

lemma no_tie_l1_mod1 (k : ℕ) (hk : 1 ≤ k) :
    x (3 * k + 1) 1 (1 : ℝ) k ≠ x (3 * k + 1) 1 (1 : ℝ) (k + 1) := by
  intro heq
  have hnat := nat_of_x_eq (3 * k + 1) 1 k heq
  simp only [pow_one] at hnat
  rw [Nat.sum_range_choose, Nat.sum_range_choose, Finset.sum_range_succ _ (k + 1)] at hnat
  have hlt := choose_sum_lt_mod1 k hk
  have hpow : 0 < 2 ^ k := by positivity
  rw [pow_succ] at hnat
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R3.lean
-- Adapted from @qadmium.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11fe42f5a2b607df0ea80a2f7073d032c5ee51a7/reductions/oeis-a242169.R1.H2.R1.lean#L24-L109 (via LTS Wiki)
theorem recurrence (j : ℕ) : (j+2)^2 * (∑ i ∈ Finset.range ((j+2) + 1), ((j+2).choose i) ^ 3) =
    (7*j^2+21*j+16)*(∑ i ∈ Finset.range ((j+1) + 1), ((j+1).choose i) ^ 3) + 8*(j+1)^2*(∑ i ∈ Finset.range ((j) + 1), ((j).choose i) ^ 3) := by
  let franel (n : ℕ) := ∑ i ∈ Finset.range (n + 1), (n.choose i)^3
  change (j+2)^2 * franel (j+2) = (7*j^2+21*j+16)*franel (j+1) + 8*(j+1)^2*franel j
  let Pc (n k : ℚ) : ℚ :=
    k ^ 3 * (72 + 272 * n + 402 * n ^ 2 + 290 * n ^ 3 + 102 * n ^ 4 + 14 * n ^ 5) -
    k ^ 4 * (78 + 249 * n + 291 * n ^ 2 + 147 * n ^ 3 + 27 * n ^ 4) +
    k ^ 5 * (30 + 78 * n + 66 * n ^ 2 + 18 * n ^ 3) -
    k ^ 6 * (4 + 8 * n + 4 * n ^ 2)

  let H (n k : ℕ) : ℚ := Pc n k * ((n + 2).choose k : ℚ) ^ 3 / (((n : ℚ) + 1) * ((n : ℚ) + 2)) ^ 3

  have c1 (n k : ℕ) (hk : k ≤ n + 2) :
      ((n + 1).choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((n : ℚ) + 2) := by
    have h := Nat.choose_mul_succ_eq (n + 1) k
    have h' : ((n + 1).choose k : ℚ) * ((n : ℚ) + 2) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
      have : ((n + 1 + 1 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast h
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp; linarith

  have c0 (n k : ℕ) (hk : k ≤ n + 2) :
      (n.choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) /
        (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
    rcases Nat.lt_or_ge (n + 1) k with h | h
    · have hk2 : k = n + 2 := by omega
      subst hk2
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      push_cast; ring
    · have h1 := Nat.choose_mul_succ_eq n k
      have h' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
        have : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - k := by
          rw [Nat.cast_sub h]; push_cast; ring
        rw [← this]; exact_mod_cast h1
      rw [c1 n k hk] at h'
      have : ((n : ℚ) + 1) ≠ 0 := by positivity
      have : ((n : ℚ) + 2) ≠ 0 := by positivity
      field_simp at h' ⊢; linear_combination h'

  have cs (n k : ℕ) (hk : k ≤ n + 2) :
      ((n + 2).choose (k + 1) : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((k : ℚ) + 1) := by
    have h := Nat.choose_succ_right_eq (n + 2) k
    have h' : ((n + 2).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
      have : ((n + 2 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
        rw [Nat.cast_sub hk]; push_cast; ring
      rw [← this]; exact_mod_cast h
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    field_simp; linarith

  have term (n k : ℕ) (hk : k ≤ n + 2) :
      8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3 + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
        - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3 = H n (k + 1) - H n k := by
    unfold H
    rw [cs n k hk, c0 n k hk, c1 n k hk]
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    unfold Pc
    push_cast
    field_simp
    ring

  have ext_sum (n e : ℕ) : (franel n : ℚ) = ∑ k ∈ Finset.range (n + 1 + e), ((n.choose k : ℚ)) ^ 3 := by
    induction e with
    | zero => unfold franel; push_cast; rfl
    | succ e ih =>
      rw [← add_assoc, Finset.sum_range_succ, ← ih, Nat.choose_eq_zero_of_lt (by omega)]
      simp

  have frec (n : ℕ) : ((n : ℚ) + 2) ^ 2 * franel (n + 2) =
      (7 * (n : ℚ) ^ 2 + 21 * n + 16) * franel (n + 1) + 8 * ((n : ℚ) + 1) ^ 2 * franel n := by
    have htel := Finset.sum_range_sub (H n) (n + 3)
    have hsum : ∑ k ∈ Finset.range (n + 3), (8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3
        + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
        - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3) = H n (n + 3) - H n 0 := by
      rw [← htel]
      exact Finset.sum_congr rfl (fun k hk => term n k (by simp at hk; omega))
    have h0 : H n 0 = 0 := by simp [H, Pc]
    have h3 : H n (n + 3) = 0 := by simp [H]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, h0, h3] at hsum
    rw [ext_sum n 2, ext_sum (n + 1) 1, ext_sum (n + 2) 0]
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 + 1 = n + 3 by omega,
      show n + 2 + 1 + 0 = n + 3 by omega]
    linarith

  exact_mod_cast frec j

private lemma franel_squeeze (k : ℕ) (hk : 1 ≤ k) :
    8*k*(k+1)*(∑ i ∈ Finset.range ((k) + 1), ((k).choose i) ^ 3) ≤ (k+1)^2*(∑ i ∈ Finset.range ((k+1) + 1), ((k+1).choose i) ^ 3) ∧
    (k+1)^2*(∑ i ∈ Finset.range ((k+1) + 1), ((k+1).choose i) ^ 3) ≤ (8*k*(k+1)+4)*(∑ i ∈ Finset.range ((k) + 1), ((k).choose i) ^ 3) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hrec := recurrence k
    generalize (∑ i ∈ Finset.range ((k) + 1), ((k).choose i) ^ 3) = a at *
    generalize (∑ i ∈ Finset.range ((k+1) + 1), ((k+1).choose i) ^ 3) = b at *
    generalize (∑ i ∈ Finset.range ((k+2) + 1), ((k+2).choose i) ^ 3) = c at *
    rw [hrec]
    constructor
    · have aux : (k^2+3*k)*(8*k*(k+1)+4) ≤ 8*(k+1)^4 := by nlinarith
      have hh : (k^2+3*k)*((k+1)^2*b) ≤ 8*(k+1)^4*a := calc
        _ ≤ (k^2+3*k)*((8*k*(k+1)+4)*a) := Nat.mul_le_mul_left _ ih.2
        _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ aux
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (k+1)^2 by positivity)
      linarith only [hh]
    · have aux : 8*(k+1)^4 ≤ 8*k*(k+1)*(k^2+3*k+4) := by nlinarith
      have hh : 8*(k+1)^4*a ≤ (k^2+3*k+4)*((k+1)^2*b) := calc
        _ ≤ 8*k*(k+1)*(k^2+3*k+4)*a := Nat.mul_le_mul_right _ aux
        _ = (k^2+3*k+4)*(8*k*(k+1)*a) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ih.1
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (k+1)^2 by positivity)
      linarith only [hh]

open Finset

private theorem prefix_bound (k l j : ℕ) (hj : j ≤ k) :
    (2*k+2)^l * (∑ i ∈ range (j+1), ((3*k+1).choose i)^l) ≤
      k^l * (∑ i ∈ range (j+1), ((3*k+1).choose i)^l) + (2*k+2)^l * ((3*k+1).choose j)^l := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (2*k+2) * (3*k+1).choose j ≤ k * (3*k+1).choose (j+1) := calc
      _ ≤ (3*k+1).choose j * (3*k+1-j) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      _ = (3*k+1).choose (j+1) * (j+1) := (Nat.choose_succ_right_eq (3*k+1) j).symm
      _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hj
    have hp := Nat.pow_le_pow_left h l
    rw [mul_pow, mul_pow] at hp
    rw [sum_range_succ]
    linarith only [ih (by omega), hp]

private lemma lower_prefix (k l : ℕ) (hk : 1 ≤ k) :
    ((2*k+2)^l + k^l) * ((3*k+1).choose k)^l ≤ (2*k+2)^l * (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hr := Nat.choose_succ_right_eq (3*(j+1)+1) j
  rw [show 3*(j+1)+1-j = 2*(j+1)+2 by omega] at hr
  have hp := congrArg (fun t : ℕ => t^l) hr
  rw [mul_pow, mul_pow] at hp
  rw [sum_range_succ, sum_range_succ]
  rw [add_mul, mul_comm ((j+1)^l), hp]
  rw [mul_comm _ ((2*(j+1)+2)^l)]
  rw [add_comm, ← mul_add]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_left _ _) _)

lemma constraints (k l : ℕ) (hk : 1 ≤ k) (h : (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) * (∑ i ∈ range (k+1+1), ((k+1).choose i)^l) = (∑ i ∈ range (k+1+1), ((3*k+1).choose i)^l) * (∑ i ∈ range (k+1), ((k).choose i)^l)) :
    ((∑ i ∈ range (k+1+1), ((k+1).choose i)^l) - (∑ i ∈ range (k+1), ((k).choose i)^l)) ∣ ((3*k+1).choose (k+1))^l * (∑ i ∈ range (k+1), ((k).choose i)^l) ∧
    ((2*k+1)^l * (2*k+2)^l * (∑ i ∈ range (k+1), ((k).choose i)^l) ≤
      (k+1)^l * ((∑ i ∈ range (k+1+1), ((k+1).choose i)^l) - (∑ i ∈ range (k+1), ((k).choose i)^l)) * (2*k+2)^l + (2*k+1)^l * k^l * (∑ i ∈ range (k+1), ((k).choose i)^l)) ∧
    (((2*k+2)^l + k^l) * (k+1)^l * ((∑ i ∈ range (k+1+1), ((k+1).choose i)^l) - (∑ i ∈ range (k+1), ((k).choose i)^l)) ≤
      (2*k+2)^l * (2*k+1)^l * (∑ i ∈ range (k+1), ((k).choose i)^l)) := by
  have ht := prefix_bound k l k le_rfl
  have hs := lower_prefix k l hk
  have hh := Nat.choose_succ_right_eq (3*k+1) k
  rw [show 3*k+1-k = 2*k+1 by omega] at hh
  have hr : (k+1)^l*((3*k+1).choose (k+1))^l = (2*k+1)^l*((3*k+1).choose k)^l := by
    rw [mul_comm, ← mul_pow, hh, mul_pow, mul_comm]
  have hc : 0 < ((3*k+1).choose k)^l := pow_pos (Nat.choose_pos (by omega)) _
  have hn : 0 < (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) := by
    rw [sum_range_succ]
    exact Nat.add_pos_right _ hc
  rw [sum_range_succ (fun i => ((3*k+1).choose i)^l) (k+1)] at h
  generalize (∑ i ∈ range (k+1), ((k).choose i)^l) = d at *
  generalize (∑ i ∈ range (k+1+1), ((k+1).choose i)^l) = e at *
  generalize (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) = n at *
  generalize ((3*k+1).choose k)^l = u at *
  generalize ((3*k+1).choose (k+1))^l = v at *
  have de : d ≤ e := Nat.le_of_mul_le_mul_left (by rw [h]; exact Nat.mul_le_mul_right _ (Nat.le_add_right n v) : n*d ≤ n*e) hn
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le de
  subst e
  rw [Nat.add_sub_cancel_left]
  have hn' : n*g = v*d := by linarith only [h]
  refine ⟨⟨n, by rw [← hn', mul_comm]⟩, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hc
    have hng : (k+1)^l * (n*g) = (2*k+1)^l * u * d := by rw [hn', ← mul_assoc, hr]
    linarith only [Nat.mul_le_mul_right ((k+1)^l*g) ht,
      congrArg (fun t => (2*k+2)^l*t) hng, congrArg (fun t => k^l*t) hng]
  · apply Nat.le_of_mul_le_mul_right _ hc
    have hng : (k+1)^l * (n*g) = (2*k+1)^l * u * d := by rw [hn', ← mul_assoc, hr]
    linarith only [Nat.mul_le_mul_right ((k+1)^l*g) hs, congrArg (fun t => (2*k+2)^l*t) hng]

private lemma numeric_gap (k : ℕ) (hk : 11 ≤ k) :
    (7*k^2+6*k+3)*(k+1)*(2*k+2)^3 + (2*k+1)^3*k^3 < (2*k+1)^3*(2*k+2)^3 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  linarith only [Nat.zero_le t, Nat.zero_le (t^2), Nat.zero_le (t^3), Nat.zero_le (t^4), Nat.zero_le (t^5)]

lemma no_cube (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^3) * (∑ i ∈ range (k+1+1), ((k+1).choose i)^3) ≠ (∑ i ∈ range (k+1+1), ((3*k+1).choose i)^3) * (∑ i ∈ range (k+1), ((k).choose i)^3) := by
  by_cases h : 11 ≤ k
  · intro htie
    have low := (constraints k 3 hk htie).2.1
    have up := (franel_squeeze k hk).2
    have pos : 0 < (∑ i ∈ range (k+1), ((k).choose i)^3) := by
      rw [sum_range_succ]
      exact Nat.add_pos_right _ (by simp)
    generalize (∑ i ∈ range (k+1), ((k).choose i)^3) = d at *
    generalize (∑ i ∈ range (k+1+1), ((k+1).choose i)^3) = e at *
    have sub : (k+1)^2*(e-d) ≤ (7*k^2+6*k+3)*d := by
      rcases le_total e d with hle|hle
      · rw [Nat.sub_eq_zero_of_le hle, mul_zero]; omega
      · have hh := congrArg (fun x => (k+1)^2*x) (Nat.sub_add_cancel hle)
        linarith only [hh, up]
    have gap := Nat.mul_lt_mul_of_pos_right (numeric_gap k h) pos
    linarith only [low, gap, Nat.mul_le_mul_right ((k+1)*(2*k+2)^3) sub]
  · interval_cases k <;> decide +kernel

lemma unit_index (l : ℕ) (hl : 4 ≤ l) :
    (∑ i ∈ range (1+1), ((3*1+1).choose i)^l) * (∑ i ∈ range (1+1+1), ((1+1).choose i)^l) ≠ (∑ i ∈ range (1+1+1), ((3*1+1).choose i)^l) * (∑ i ∈ range (1+1), ((1).choose i)^l) := by
  intro h
  have up := (constraints 1 l le_rfl h).2.2
  have h43 : 2 * 3^l < 4^l := by
    clear h up
    induction l, hl using Nat.le_induction with
    | base => decide
    | succ l _ ih => rw [pow_succ, pow_succ]; linarith [Nat.zero_le (3^l)]
  norm_num [sum_range_succ, Nat.choose] at up
  have pw : 2^l * 2^l = 4^l := by rw [← mul_pow]; norm_num
  have he : 1 + 2^l + 1 - 2 = 2^l := by rw [add_comm 1, add_assoc, Nat.add_sub_cancel]
  rw [he, mul_assoc _ (2^l), pw] at up
  nlinarith [Nat.mul_lt_mul_of_pos_left h43 (pow_pos (by decide : 0 < (4 : ℕ)) l)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8b9969f66d0f798854288f461ed1bb50cb77b699/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.lean#L41-L59 (via LTS Wiki)
lemma geom (k : ℕ) : ∀ j ≤ k,
    (k + 2) * (3 * k + 2) * ∑ i ∈ range (j + 1), ((3 * k + 1).choose i) ^ 2 ≤
      (2 * k + 2) ^ 2 * ((3 * k + 1).choose j) ^ 2 := by
  intro j
  induction j with
  | zero => intro _; simp; nlinarith
  | succ j ih =>
    intro hj
    rw [sum_range_succ, mul_add]
    have h1 := ih (by omega)
    have hc := Nat.choose_succ_right_eq (3 * k + 1) j
    have h2 : (2 * k + 2) * (3 * k + 1).choose j ≤ k * (3 * k + 1).choose (j + 1) := by
      have ht : 2 * k + 2 ≤ 3 * k + 1 - j := by omega
      calc (2 * k + 2) * (3 * k + 1).choose j ≤ (3 * k + 1).choose j * (3 * k + 1 - j) := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ ht
        _ = (3 * k + 1).choose (j + 1) * (j + 1) := hc.symm
        _ ≤ k * (3 * k + 1).choose (j + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hj
    have h3 := Nat.mul_le_mul h2 h2
    nlinarith [h1, h3]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8b9969f66d0f798854288f461ed1bb50cb77b699/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.lean#L61-L90 (via LTS Wiki)
theorem tie_two : ∀ k : ℕ, 1 ≤ k →
  (∑ i ∈ Finset.range (k + 1), ((3 * k + 1).choose i) ^ 2) *
      (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ 2) ≠
    (∑ i ∈ Finset.range (k + 2), ((3 * k + 1).choose i) ^ 2) *
      (∑ i ∈ Finset.range (k + 1), (k.choose i) ^ 2) := by
  intro k hk
  have hg := geom k k le_rfl
  rw [sum_range_succ (fun i => ((3 * k + 1).choose i) ^ 2) (k + 1), Nat.sum_range_choose_sq,
    Nat.sum_range_choose_sq]
  have hD := Nat.succ_mul_centralBinom_succ k
  simp only [Nat.centralBinom] at hD
  have hc := Nat.choose_succ_right_eq (3 * k + 1) k
  rw [show 3 * k + 1 - k = 2 * k + 1 by omega] at hc
  have hc0 : 0 < (3 * k + 1).choose k := Nat.choose_pos (by omega)
  generalize ∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ 2 = N at *
  generalize (3 * k + 1).choose (k + 1) = c1 at *
  generalize (3 * k + 1).choose k = c at *
  have hB : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
  generalize (2 * k).choose k = B0 at *
  generalize (2 * (k + 1)).choose (k + 1) = B1 at *
  have key : (3 * k + 1) * N < (k + 1) * c1 ^ 2 := by
    have hpos : 0 < (k + 2) * (3 * k + 2) * (k + 1) ^ 2 := by positivity
    refine Nat.lt_of_mul_lt_mul_right (a := (k + 2) * (3 * k + 2) * (k + 1) ^ 2) ?_
    have e : (k + 1) * c1 ^ 2 * ((k + 2) * (3 * k + 2) * (k + 1) ^ 2) =
        (k + 1) * (k + 2) * (3 * k + 2) * (c * (2 * k + 1)) ^ 2 := by rw [← hc]; ring
    rw [e]
    nlinarith [Nat.mul_le_mul_left ((3 * k + 1) * (k + 1) ^ 2) hg, mul_pos (mul_pos hc0 hc0) (by positivity : 0 < (k + 1) * (4 * k ^ 3 + 3 * k ^ 2))]
  apply ne_of_lt
  refine Nat.lt_of_mul_lt_mul_left (a := k + 1) ?_
  nlinarith [key, hD]


end GPUnit


namespace GPArith
open OMA.S_arxiv_2604_14639 Finset

private def S (m l a r : ℕ) : ℕ := ∑ i ∈ range (r+1), (m.choose i*a^i)^l

lemma row_one (m l a r : ℕ) : S m l a r ≡ 1 [MOD a^l] := by
  rw [S,sum_range_succ']
  simp only [Nat.choose_zero_right,pow_zero,mul_one,one_pow]
  apply Nat.add_modEq_right_iff.mpr
  apply dvd_sum
  intro i _
  apply pow_dvd_pow_of_dvd
  exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _

lemma tie_nat {l a m r : ℕ} (ha : 0 < a)
    (h : x m l a r = x m l a (r+1)) :
    S m l a r * S (r+1) l a (r+1) =
      (S m l a r + (a^l)^(r+1) * (m.choose (r+1))^l)*S r l a r := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hd (s : ℕ) : 0 < ∑ i ∈ range (s+1), ((s.choose i:ℝ)*a^i)^l := by
    refine sum_pos' (fun i _ => by positivity) ⟨0,by simp,by simp⟩
  unfold x at h
  rw [div_eq_div_iff (hd _).ne' (hd _).ne'] at h
  have eq : S m l a r * S (r+1) l a (r+1) = S m l a (r+1) * S r l a r := by
    unfold S; exact_mod_cast h
  have e : S m l a (r+1) = S m l a r + (a^l)^(r+1)*(m.choose (r+1))^l := by
    rw [S,sum_range_succ,S,mul_pow,←pow_mul,mul_comm (r+1) l,pow_mul,mul_comm ((m.choose (r+1))^l)]
  rw [eq,e]

-- The extra digit of the increment is determined by the ambient row.
lemma quotient {t N D E B n : ℕ} (ht : 0 < t) (hN : 0 < N)
    (un : N ≡ 1 [MOD t]) (ud : D ≡ 1 [MOD t])
    (h : N*E = (N+t^n*B)*D) :
    ∃ v : ℕ, E = D+t^n*v ∧ N*v = B*D ∧ v ≡ B [MOD t] := by
  have hc : Nat.Coprime N t := Nat.coprime_of_mul_modEq_one 1 (by simpa using un)
  have de : D ≤ E := Nat.le_of_mul_le_mul_left
    (by rw [h]; exact Nat.mul_le_mul_right D (Nat.le_add_right _ _)) hN
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le de
  have eg : N*g = t^n*(B*D) := by linarith only [h]
  have hd : t^n ∣ g := (hc.symm.pow_left _).dvd_of_dvd_mul_left ⟨_,eg⟩
  obtain ⟨v,rfl⟩ := hd
  have ev : N*v = B*D := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos ht n)
    linarith only [eg]
  refine ⟨v,rfl,ev,?_⟩
  have cm : N*v ≡ B*D [MOD t] := ev ▸ Nat.ModEq.refl _
  simpa using ((un.mul_right v).symm.trans cm).trans (ud.mul_left B)

lemma point {a m r l : ℕ} (ha : 0 < a)
    (h : x m l a r = x m l a (r+1)) :
    ∃ v : ℕ, S (r+1) l a (r+1) = S r l a r+(a^l)^(r+1)*v ∧
      S m l a r*v=(m.choose (r+1))^l*S r l a r ∧ v ≡ (m.choose (r+1))^l [MOD a^l] := by
  have hp : 0 < S m l a r := by
    rw [S,sum_range_succ']; simp
  exact quotient (pow_pos ha _) hp (row_one _ _ _ _) (row_one _ _ _ _) (tie_nat ha h)

lemma row_two (m l a r : ℕ) :
    S m l a (r+1) ≡ 1+a^l*m^l [MOD a^l*a^l] := by
  rw [S,sum_range_succ',sum_range_succ']
  simp only [Nat.choose_zero_right,pow_zero,mul_one,one_pow,zero_add,Nat.choose_one_right,pow_one]
  rw [add_assoc,mul_pow,mul_comm (m^l),add_comm 1]
  apply Nat.add_modEq_right_iff.mpr
  apply dvd_sum
  intro i _
  rw [←mul_pow]
  apply pow_dvd_pow_of_dvd
  exact dvd_mul_of_dvd_right (by rw [pow_succ,pow_succ]; exact ⟨a^i,by ring⟩) _

lemma first_digit {a l r v : ℕ} (ha : 0 < a) (hr : 0 < r)
    (he : S (r+1) l a (r+1) = S r l a r+(a^l)^(r+1)*v) :
    a^l ∣ (r+1)^l-r^l := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have h : S (s+1) l a (s+1) ≡ S (s+1+1) l a (s+1+1) [MOD a^l*a^l] := by
    rw [he]
    apply Nat.left_modEq_add_iff.mpr
    apply dvd_mul_of_dvd_left
    rw [←pow_two]
    exact pow_dvd_pow _ (by omega)
  have hd := ((row_two (s+1) l a s).symm.trans h).trans (row_two (s+1+1) l a (s+1))
  exact (Nat.ModEq.mul_left_cancel' (pow_ne_zero l ha.ne')
    (Nat.ModEq.add_left_cancel' 1 hd)).dvd'

lemma row_three (m l a r : ℕ) :
    S m l a (r+2) ≡ 1+a^l*(m^l+a^l*(m.choose 2)^l) [MOD a^l*((a^l)^2)] := by
  rw [S,sum_range_succ',sum_range_succ',sum_range_succ']
  simp only [Nat.choose_zero_right,pow_zero,mul_one,one_pow,zero_add,Nat.choose_one_right,pow_one]
  rw [add_assoc _ _ (_ ^ _),add_assoc,add_assoc]
  have h : ∀ y : ℕ, (m.choose (1+1)*a^(1+1))^l+((m*a)^l+1)=1+a^l*(m^l+a^l*(m.choose 2)^l) := by
    intro y; rw [mul_pow,mul_pow,←pow_mul,mul_comm (1+1) l,pow_mul]; ring
  rw [h 0]
  apply Nat.add_modEq_right_iff.mpr
  apply dvd_sum
  intro i _
  rw [pow_two,←mul_pow,←mul_pow]
  apply pow_dvd_pow_of_dvd
  exact dvd_mul_of_dvd_right (by rw [pow_succ,pow_succ,pow_succ]; exact ⟨a^i,by ring⟩) _

lemma second_digit {a l r v : ℕ} (ha : 0 < a) (hr : 2 ≤ r)
    (he : S (r+1) l a (r+1) = S r l a r+(a^l)^(r+1)*v) :
    ((2*r)^l+a^l*(r*(r-1))^l) ≡
      ((2*(r+1))^l+a^l*((r+1)*r)^l) [MOD (a^l)^2] := by
  have aux (j : ℕ) (hj : 2 ≤ j) :
      S j l a j ≡ 1+a^l*(j^l+a^l*(j.choose 2)^l) [MOD a^l*((a^l)^2)] := by
    simpa [Nat.sub_add_cancel hj] using row_three j l a (j-2)
  have h : S r l a r ≡ S (r+1) l a (r+1) [MOD a^l*((a^l)^2)] := by
    rw [he]
    apply Nat.left_modEq_add_iff.mpr
    apply dvd_mul_of_dvd_left
    rw [←pow_succ']
    exact pow_dvd_pow _ (by omega)
  have hd := ((aux r hr).symm.trans h).trans (aux (r+1) (by omega))
  have e := (Nat.ModEq.mul_left_cancel' (pow_ne_zero l ha.ne')
    (Nat.ModEq.add_left_cancel' 1 hd)).mul_left (2^l)
  have cc (j : ℕ) : 2*j.choose 2 = j*(j-1) := by
    have ee := Nat.choose_succ_right_eq j 1
    simpa [Nat.choose_one_right,mul_comm] using ee
  rw [mul_add,mul_left_comm (2^l) (a^l),← mul_pow,← mul_pow,cc,
    mul_add (2^l),mul_left_comm (2^l) (a^l),← mul_pow 2 (r+1),← mul_pow 2 ((r+1).choose 2),cc,Nat.add_sub_cancel] at e
  exact e

-- Adapted and strengthened from @hristovassilev.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H3.R3.lean
private theorem powDiff_dvd (x y n : ℕ) (hyx : y ≤ x) :
    x - y ∣ x ^ n - y ^ n := by
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_sub hyx, Nat.cast_sub (Nat.pow_le_pow_left hyx n)]
  push_cast
  exact sub_dvd_pow_sub_pow (x : ℤ) (y : ℤ) n

theorem power_info {p r l k : ℕ} (hp : p.Prime) (hpOdd : Odd p)
    (hl : l ≠ 0) (hk : k ≠ 0) (h : p ^ k ∣ (r + 1) ^ l - r ^ l) :
    (¬ p ∣ r) ∧ (¬ p ∣ r + 1) ∧
      2 ≤ Nat.gcd l (p-1) ∧
      (Nat.gcd l (p-1) = 2 → p ∣ 2*r+1) ∧
      (∀ d : ℕ, 0 < d → p ∣ (r+1)^d-r^d → p^k ∣ l*((r+1)^d-r^d)) ∧
      p^k ∣ l*((r+1)^Nat.gcd l (p-1)-r^Nat.gcd l (p-1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpDiff : p ∣ (r + 1) ^ l - r ^ l := (dvd_pow_self _ hk).trans h
  have hlt : r ^ l < (r + 1) ^ l := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hl
  have hz := (ZMod.natCast_eq_zero_iff _ p).2 hpDiff
  rw [Nat.cast_sub hlt.le] at hz
  push_cast at hz
  have heq := sub_eq_zero.mp hz
  have hr : (r : ZMod p) ≠ 0 := by
    intro hr
    rw [hr, zero_pow hl] at heq
    exact (pow_ne_zero l (by simp)) heq
  have hs : (r : ZMod p) + 1 ≠ 0 := by
    intro hs
    rw [hs, zero_pow hl] at heq
    exact hr ((pow_eq_zero_iff hl).1 heq.symm)
  have hrd : ¬ p ∣ r := fun hd => hr ((ZMod.natCast_eq_zero_iff r p).2 hd)
  have hsd : ¬ p ∣ r + 1 := by
    intro hd
    apply hs
    exact_mod_cast (ZMod.natCast_eq_zero_iff (r + 1) p).2 hd
  let u : ZMod p := (r+1:ZMod p)/r
  have h₁ : u^l = 1 := by
    unfold u; rw [div_pow,heq,div_self (pow_ne_zero _ hr)]
  have h₂ : u^(p-1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (div_ne_zero hs hr)
  let g := Nat.gcd l (p-1)
  have hg : u^g=1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd
    (orderOf_dvd_iff_pow_eq_one.mpr h₁) (orderOf_dvd_iff_pow_eq_one.mpr h₂))
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hl)
  have g2 : 2 ≤ g := by
    by_contra! H
    rw [show g=1 by omega,pow_one] at hg
    have h0 := (div_eq_iff hr).mp hg
    simp at h0
  have bg : p ∣ (r+1)^g-r^g := by
    unfold u at hg
    rw [div_pow,div_eq_iff (pow_ne_zero _ hr),one_mul] at hg
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ r) g)]
    push_cast
    rw [hg,sub_self]
  have lift (d : ℕ) (hd : 0 < d) (hb : p ∣ (r+1)^d-r^d) :
      p^k ∣ l*((r+1)^d-r^d) := by
    have hlt' := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hd.ne'
    have hUnit : ¬ p ∣ (r + 1) ^ d := fun h => hsd (hp.dvd_of_dvd_pow h)
    have hLift : p ^ k ∣ ((r + 1) ^ d) ^ l - (r ^ d) ^ l := by
      simpa only [← pow_mul, Nat.mul_comm d l] using
        h.trans (powDiff_dvd ((r + 1) ^ l) (r ^ l) d hlt.le)
    have hval := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one
      (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left hlt' hl))).1 hLift
    rw [padicValNat.pow_sub_pow hpOdd hlt' hb hUnit hl] at hval
    refine (Nat.pow_dvd_iff_le_padicValNat hp.ne_one
      (mul_ne_zero hl (Nat.sub_ne_zero_of_lt hlt'))).2 ?_
    rwa [padicValNat.mul hl (Nat.sub_ne_zero_of_lt hlt'), add_comm]
  refine ⟨hrd,hsd,g2,?_,lift,lift _ gpos bg⟩
  intro hg'
  change g=2 at hg'
  rw [hg',show (r+1)^2-r^2=2*r+1 by
    rw [show (r+1)^2=r^2+(2*r+1) by ring,Nat.add_sub_cancel_left]] at bg
  exact bg

lemma odd_weight {a r l : ℕ} (hl : 0 < l) (hd : a^l ∣ (r+1)^l - r^l) :
    Odd a := by
  apply Nat.odd_iff.mpr
  have hn : 2 ∣ a → False := by
    intro h
    have he := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (Nat.le_succ r) l)).mpr
      ((dvd_pow h hl.ne').trans hd)
    unfold Nat.ModEq at he
    rw [Nat.pow_mod,Nat.pow_mod (r+1)] at he
    rcases (show r%2=0 ∨ r%2=1 by omega) with h0|h1
    · rw [h0,show (r+1)%2=1 by omega,zero_pow hl.ne',one_pow] at he
      omega
    · rw [h1,show (r+1)%2=0 by omega,zero_pow hl.ne',one_pow] at he
      omega
  by_contra hf
  apply hn
  omega

lemma at_prime {p k r a l : ℕ} (hp : p.Prime) (hk : 0 < k) (ha : p^k ∣ a)
    (hl : 0 < l) (hd : a^l ∣ (r+1)^l-r^l) :
    (¬ p ∣ r) ∧ (¬ p ∣ r+1) ∧ 2 ≤ Nat.gcd l (p-1) ∧
    (Nat.gcd l (p-1)=2 → p ∣ 2*r+1) ∧
    (p ∣ 2*r+1 → p^(k*l) ∣ l*(2*r+1)) ∧
    p^(k*l) ∣ l*((r+1)^Nat.gcd l (p-1)-r^Nat.gcd l (p-1)) := by
  have ho : Odd p := by
    rcases hp.eq_two_or_odd with h|h
    · subst p
      exact ((odd_weight hl hd).not_two_dvd_nat ((dvd_pow_self 2 hk.ne').trans ha)).elim
    · exact Nat.odd_iff.mpr h
  have h1 := (pow_dvd_pow_of_dvd ha l).trans hd
  rw [←pow_mul] at h1
  obtain ⟨hn,hm,hg,h₂,hc,hg'⟩ := power_info hp ho hl.ne' (Nat.mul_pos hk hl).ne' h1
  refine ⟨hn,hm,hg,h₂,?_,hg'⟩
  have e : (r+1)^2-r^2=2*r+1 := by
    rw [show (r+1)^2=r^2+(2*r+1) by ring,Nat.add_sub_cancel_left]
  simpa only [e] using hc 2 (by decide)

lemma central {a l r : ℕ} (hl : 0 < l) (hd : a^l ∣ (r+1)^l-r^l)
    (h : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ 2*r+1) :
    a^l ∣ l*(2*r+1) ∧ a ∣ 2*r+1 := by
  have hv (p k : ℕ) (hp : p.Prime) (hk : p^k ∣ a) :
      p^(k*l) ∣ l*(2*r+1) := by
    by_cases k0 : k=0
    · simp [k0]
    exact (at_prime hp (by omega) hk hl hd).2.2.2.2.1
      (h _ hp ((dvd_pow_self p k0).trans hk))
  constructor
  · apply (Nat.factorization_prime_le_iff_dvd (by
      have ha := odd_weight hl hd
      have : a ≠ 0 := by rintro rfl; simp at ha
      positivity) (by positivity)).mp
    intro p hp
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,mul_comm]
    exact (hp.pow_dvd_iff_le_factorization (by positivity)).mp
      (hv p _ hp (Nat.ordProj_dvd a p))
  · apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hk
    rcases Nat.eq_zero_or_pos k with rfl|hk'
    · simp
    let _ : Fact p.Prime := ⟨hp⟩
    have hkl := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (by positivity : l*(2*r+1) ≠ 0)).mp
      (hv p k hp hk)
    rw [padicValNat.mul hl.ne' (by positivity)] at hkl
    have hll : padicValNat p l < l := by
      by_contra! he
      have ht := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hl.ne').mpr he
      exact (Nat.lt_two_pow_self : l < 2^l).not_ge
        ((Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd hl ht))
    apply (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (by positivity : 2*r+1 ≠ 0)).mpr
    nlinarith

end GPArith


namespace GPArith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H3.R3.lean
private theorem swap_powers {p n : ℕ} (hp : 3 ≤ p) (hpn : p ≤ n) : n ^ p ≤ p ^ n := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hpn' : (p : ℝ) ≤ n := by exact_mod_cast hpn
  have hp0 : (0 : ℝ) < p := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have he : Real.exp 1 ≤ (p : ℝ) := Real.exp_one_lt_three.le.trans hp'
  have hlog := Real.log_div_self_antitoneOn he (he.trans hpn') hpn'
  have hc := (div_le_div_iff₀ hn0 hp0).1 hlog
  have out : (n : ℝ)^p ≤ (p : ℝ)^n := by
    apply (Real.log_le_log_iff (pow_pos hn0 _) (pow_pos hp0 _)).1
    rw [Real.log_pow, Real.log_pow]
    linarith
  exact_mod_cast out

theorem exponent_le_index {a l r : ℕ} (ha : 3 ≤ a) (ho : Odd a)
    (hl : 0 < l) (hr : 1 ≤ r) (hd : a^l ∣ (r+1)^l - r^l) :
    a ≤ r ∧ l ≤ r := by
  have ht := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hl.ne'
  have hlow := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) hd
  have har : a ≤ r := by
    by_contra! hn
    have hh := Nat.pow_le_pow_left hn l
    have hpos : 0 < r^l := pow_pos hr _
    omega
  refine ⟨har, ?_⟩
  by_contra! hrl
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpa : p ∣ a := Nat.minFac_dvd _
  have hpo : Odd p := by
    rcases hp.eq_two_or_odd with h | h
    · exact False.elim (ho.not_two_dvd_nat (h ▸ hpa))
    · exact Nat.odd_iff.mpr h
  have hp3 : 3 ≤ p := by obtain ⟨k,h⟩ := hpo; have := hp.two_le; omega
  have hpl : p ≤ l := (Nat.le_of_dvd (by omega) hpa).trans (by omega)
  have hpDiff := (pow_dvd_pow_of_dvd hpa l).trans hd
  obtain ⟨_,_,_,_,lift,_⟩ := power_info hp hpo hl.ne' hl.ne' hpDiff
  have hLift := lift _ (show 0 < p-1 by omega) (by
    let _ : Fact p.Prime := ⟨hp⟩
    have ne := power_info hp hpo hl.ne' hl.ne' hpDiff
    have he : (r : ZMod p) ≠ 0 := fun hu => ne.1 ((ZMod.natCast_eq_zero_iff _ _).1 hu)
    have he' : (↑(r+1) : ZMod p) ≠ 0 := fun hu => ne.2.1 ((ZMod.natCast_eq_zero_iff _ _).1 hu)
    apply (ZMod.natCast_eq_zero_iff _ p).1
    rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ r) (p-1)), Nat.cast_pow,Nat.cast_pow,
      ZMod.pow_card_sub_one_eq_one he',ZMod.pow_card_sub_one_eq_one he,sub_self])
  have h1 : 0 < (r+1)^(p-1) - r^(p-1) :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self r) (by omega))
  have h2 := Nat.le_of_dvd (Nat.mul_pos hl h1) hLift
  have hsmall : (r+1)^(p-1) - r^(p-1) < (r+1)^(p-1) := by
    have := pow_pos (n := p-1) (show 0 < r by omega)
    omega
  have h3 : l * ((r+1)^(p-1) - r^(p-1)) < l^p := calc
    _ < l * (r+1)^(p-1) := Nat.mul_lt_mul_of_pos_left hsmall hl
    _ ≤ l * l^(p-1) := Nat.mul_le_mul_left l (Nat.pow_le_pow_left hrl _)
    _ = l^p := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  exact (not_lt_of_ge (swap_powers hp3 hpl)) (h2.trans_lt h3)

lemma central_even {a l r : ℕ} (ha : 3 ≤ a) (hl : 0 < l)
    (hd : a^l ∣ (r+1)^l-r^l) (hz : a ∣ 2*r+1) : Even l := by
  by_contra h
  have ho := Nat.not_even_iff_odd.mp h
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  have hpa : p ∣ a := Nat.minFac_dvd _
  have ne := at_prime hp (by decide : 0 < 1) (by simpa using hpa) hl hd
  have hr : (r : ZMod p) ≠ 0 := fun he => ne.1 ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have e := (ZMod.natCast_eq_zero_iff _ p).2 (hpa.trans hz)
  push_cast at e
  have e' : (r:ZMod p)+1 = -r := by linear_combination e
  have oh := (ZMod.natCast_eq_zero_iff _ p).2 ((dvd_pow hpa hl.ne').trans hd)
  rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ r) l)] at oh
  push_cast at oh
  rw [e',ho.neg_pow] at oh
  have h2 : (2:ZMod p) * (r:ZMod p)^l = 0 := by linear_combination -oh
  have hh := (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hr)
  rw [hh,zero_mul,zero_add] at e
  exact one_ne_zero e

-- Once 8 a^l dominates 3(a-1)^2 l^5, the central congruence puts
-- the row in the uniform third moment range.
lemma exp_step {a l : ℕ} (ha : 3 ≤ a) (hl : 4 ≤ l) (ha' : 4 ≤ a ∨ 5 ≤ l) :
    (l+1)^5 ≤ l^5*a := by
  rcases ha' with ha' | hl'
  · have h := Nat.pow_le_pow_left (show 4*(l+1) ≤ 5*l by omega) 5
    rw [mul_pow,mul_pow] at h
    linarith only [h,Nat.mul_le_mul_left (l^5) ha',Nat.zero_le (l^5)]
  · have h := Nat.pow_le_pow_left (show 5*(l+1) ≤ 6*l by omega) 5
    rw [mul_pow,mul_pow] at h
    linarith only [h,Nat.mul_le_mul_left (l^5) ha,Nat.zero_le (l^5)]

lemma big_power {a l b : ℕ} (ha : 3 ≤ a) (hb : 4 ≤ b) (ha' : 4 ≤ a ∨ 5 ≤ b)
    (h : 3*(a-1)^2*b^5 ≤ 8*a^b) (hl : b ≤ l) :
    3*(a-1)^2*l^5 ≤ 8*a^l := by
  induction l,hl using Nat.le_induction with
  | base => exact h
  | succ i hi ih =>
    refine le_trans (Nat.mul_le_mul_left _ (exp_step ha (hb.trans hi) (by omega))) ?_
    rw [← mul_assoc,pow_succ a,← mul_assoc]
    exact Nat.mul_le_mul_right a ih

lemma power_or_exception {a l : ℕ} (ha : 3 ≤ a) (hl : 4 ≤ l) (hodd : Odd a) (he : Even l) :
    3*(a-1)^2*l^5 ≤ 8*a^l ∨
    (a=3 ∧ (l=4 ∨ l=6 ∨ l=8 ∨ l=10)) ∨ (a=5 ∧ (l=4 ∨ l=6)) ∨ (7 ≤ a ∧ a ≤ 17 ∧ l=4) := by
  rw [Nat.odd_iff] at hodd
  rw [Nat.even_iff] at he
  by_cases h19 : 19 ≤ a
  · left; apply big_power ha (by decide : 4 ≤ 4) (by omega) _ hl
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h19
    rw [show 19+x-1=18+x by omega]
    linarith only [Nat.zero_le x,Nat.zero_le (x^2),Nat.zero_le (x^3),Nat.zero_le (x^4)]
  by_cases h7 : 7 ≤ a
  · by_cases h6 : 6 ≤ l
    · left; apply big_power ha (by decide : 4 ≤ 6) (by omega) _ h6
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h7
      rw [show 7+x-1=6+x by omega]
      linarith only [Nat.zero_le x,Nat.zero_le (x^2),Nat.zero_le (x^3),Nat.zero_le (x^4),
        Nat.zero_le (x^5),Nat.zero_le (x^6)]
    · right; omega
  have hs : a=3 ∨ a=5 := by omega
  rcases hs with rfl | rfl
  · by_cases ht : 12 ≤ l
    · exact Or.inl (big_power ha (by decide : 4 ≤ 12) (by omega) (by decide) ht)
    · right; omega
  · by_cases ht : 8 ≤ l
    · exact Or.inl (big_power ha (by decide : 4 ≤ 8) (by omega) (by decide) ht)
    · right; omega

private lemma c3_4 (r : ℕ) (hv : 3^4 ∣ 4*(2*r+1))
    (h2 : ((2*r)^4+3^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+3^4*((r+1)*r)^4) [MOD (3^4)^2]) :
    3*(3-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  by_contra! h
  rcases (show r=40 ∨ r=121 by omega) with rfl | rfl <;>
    (revert h2; decide +kernel)

private lemma c3_6 (r : ℕ) (hv : 3^6 ∣ 6*(2*r+1))
    (h2 : ((2*r)^6+3^6*(r*(r-1))^6) ≡
      ((2*(r+1))^6+3^6*((r+1)*r)^6) [MOD (3^6)^2]) :
    3*(3-1)^2*6^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  by_contra! h
  rcases (show r=121 ∨ r=364 ∨ r=607 ∨ r=850 by omega) with rfl | rfl | rfl | rfl <;>
    (revert h2; decide +kernel)

private lemma c3_8 (r : ℕ) (hv : 3^8 ∣ 8*(2*r+1))
    (_h2 : ((2*r)^8+3^8*(r*(r-1))^8) ≡
      ((2*(r+1))^8+3^8*((r+1)*r)^8) [MOD (3^8)^2]) :
    3*(3-1)^2*8^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

private lemma c3_10 (r : ℕ) (hv : 3^10 ∣ 10*(2*r+1))
    (_h2 : ((2*r)^10+3^10*(r*(r-1))^10) ≡
      ((2*(r+1))^10+3^10*((r+1)*r)^10) [MOD (3^10)^2]) :
    3*(3-1)^2*10^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

private lemma c5_4 (r : ℕ) (hv : 5^4 ∣ 4*(2*r+1))
    (h2 : ((2*r)^4+5^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+5^4*((r+1)*r)^4) [MOD (5^4)^2]) :
    3*(5-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  by_contra! h
  rcases (show r=312 by omega) with rfl
  revert h2
  decide +kernel

private lemma c5_6 (r : ℕ) (hv : 5^6 ∣ 6*(2*r+1))
    (_h2 : ((2*r)^6+5^6*(r*(r-1))^6) ≡
      ((2*(r+1))^6+5^6*((r+1)*r)^6) [MOD (5^6)^2]) :
    3*(5-1)^2*6^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

private lemma c7_4 (r : ℕ) (hv : 7^4 ∣ 4*(2*r+1))
    (h2 : ((2*r)^4+7^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+7^4*((r+1)*r)^4) [MOD (7^4)^2]) :
    3*(7-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  by_contra! h
  rcases (show r=1200 by omega) with rfl
  revert h2
  decide +kernel

private lemma c9_4 (r : ℕ) (hv : 9^4 ∣ 4*(2*r+1))
    (_h2 : ((2*r)^4+9^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+9^4*((r+1)*r)^4) [MOD (9^4)^2]) :
    3*(9-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

private lemma c11_4 (r : ℕ) (hv : 11^4 ∣ 4*(2*r+1))
    (_h2 : ((2*r)^4+11^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+11^4*((r+1)*r)^4) [MOD (11^4)^2]) :
    3*(11-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

private lemma c13_4 (r : ℕ) (hv : 13^4 ∣ 4*(2*r+1))
    (_h2 : ((2*r)^4+13^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+13^4*((r+1)*r)^4) [MOD (13^4)^2]) :
    3*(13-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

private lemma c15_4 (r : ℕ) (hv : 15^4 ∣ 4*(2*r+1))
    (_h2 : ((2*r)^4+15^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+15^4*((r+1)*r)^4) [MOD (15^4)^2]) :
    3*(15-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

private lemma c17_4 (r : ℕ) (hv : 17^4 ∣ 4*(2*r+1))
    (_h2 : ((2*r)^4+17^4*(r*(r-1))^4) ≡
      ((2*(r+1))^4+17^4*((r+1)*r)^4) [MOD (17^4)^2]) :
    3*(17-1)^2*4^4 ≤ 16*(r+1) := by
  norm_num at hv ⊢
  omega

theorem central_size {a l r : ℕ} (ha : 3 ≤ a) (hl : 4 ≤ l) (ho : Odd a) (he : Even l)
    (hv : a^l ∣ l*(2*r+1))
    (h2 : ((2*r)^l+a^l*(r*(r-1))^l) ≡
      ((2*(r+1))^l+a^l*((r+1)*r)^l) [MOD (a^l)^2]) :
    3*(a-1)^2*l^4 ≤ 16*(r+1) := by
  rcases power_or_exception ha hl ho he with h|⟨rfl,h⟩|⟨rfl,h⟩|⟨h₁,h₂,rfl⟩
  · have hv' := Nat.le_of_dvd (by positivity) hv
    apply Nat.le_of_mul_le_mul_right _ (show 0 < l by omega)
    rw [mul_assoc (3*(a-1)^2),←pow_succ]
    change 3*(a-1)^2*l^5 ≤ _
    linarith only [h,hv',hl]
  · rcases h with rfl|rfl|rfl|rfl
    · exact c3_4 r hv h2
    · exact c3_6 r hv h2
    · exact c3_8 r hv h2
    · exact c3_10 r hv h2
  · rcases h with rfl|rfl
    · exact c5_4 r hv h2
    · exact c5_6 r hv h2
  · rw [Nat.odd_iff] at ho
    rcases (show a=7 ∨ a=9 ∨ a=11 ∨ a=13 ∨ a=15 ∨ a=17 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c7_4 r hv h2
    · exact c9_4 r hv h2
    · exact c11_4 r hv h2
    · exact c13_4 r hv h2
    · exact c15_4 r hv h2
    · exact c17_4 r hv h2

end GPArith


namespace GPPeak
open OMA.S_arxiv_2604_14639 Finset

-- Odd-index dominance at large powers, following the argument of
-- @MonMothma1ABY in Left to Solve note 3200556.
lemma prefix_cap {m l s : ℕ} {q : ℝ} (hs : s ≤ m)
    (h0 : 0 ≤ q) (hh : (s:ℝ) ≤ q*((m:ℝ)-s+1)) (hq : q^l ≤ 1/56) :
    R m l 1 s ≤ 56/55*B m 1 s^l := by
  have hb (i : ℕ) (hi : i < s) : B m 1 i^l ≤ 1/56 * B m 1 (i+1)^l := by
    have ih : (i:ℝ)+1 ≤ s := by exact_mod_cast hi
    have mh : (s:ℝ) ≤ m := by exact_mod_cast hs
    have hp : 0 < (m:ℝ)-i := by linarith
    have ht : B m 1 i ≤ q*B m 1 (i+1) := by
      apply le_of_mul_le_mul_right _ hp
      have he := step (show i ≤ m by omega) (1:ℝ)
      rw [one_mul] at he
      rw [← he,mul_comm q,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by unfold B; positivity)
      exact ih.trans (hh.trans (mul_le_mul_of_nonneg_left (by linarith) h0))
    have aux := pow_le_pow_left₀ (bp one_pos (show i ≤ m by omega)).le ht l
    rw [mul_pow] at aux
    exact aux.trans (mul_le_mul_of_nonneg_right hq (by unfold B; positivity))
  have h : ∑ i ∈ range s, B m 1 i^l ≤ 1/56*∑ i ∈ range (s+1), B m 1 i^l := by
    rw [sum_range_succ',mul_add,mul_sum]
    exact le_add_of_le_of_nonneg (sum_le_sum (fun i hi => hb i (mem_range.mp hi)))
      (by unfold B; positivity)
  unfold R
  rw [sum_range_succ] at h ⊢
  linarith only [h]

lemma prefix_cap_num {r s l : ℕ} (hr : 2 ≤ r) (hs : s ≤ r+1) (hl : 2*(r+2) ≤ l) :
    R (3*r+1) l 1 s ≤ 56/55 * B (3*r+1) 1 s^l := by
  refine prefix_cap (by omega) (by norm_num : (0:ℝ) ≤ 3/5) ?_ ?_
  · have h : (s:ℝ) ≤ r+1 := by exact_mod_cast hs
    have h' : (2:ℝ) ≤ r := by exact_mod_cast hr
    push_cast; linarith
  · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 8 ≤ l by omega)).trans (by norm_num)

lemma odd_cap {k l : ℕ} (hk : 0 < k) (hl : 4*k ≤ l) :
    R (2*k+1) l 1 (2*k+1) ≤ 2*(56/55)*B (2*k+1) 1 k^l := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have aux : ((k:ℝ)/(k+2))^l ≤ 1/56 := by
    have hg : (3:ℝ) ≤ (1+2/(k:ℝ))^k := by
      have hb := one_add_mul_le_pow (a:=2/(k:ℝ)) (by linarith [show 0 < 2/(k:ℝ) by positivity]) k
      rw [mul_div_cancel₀ _ hk'.ne'] at hb
      linarith
    have hm : 56 ≤ (1+2/(k:ℝ))^l := calc
      (56:ℝ) ≤ 3^4 := by norm_num
      _ ≤ ((1+2/(k:ℝ))^k)^4 := pow_le_pow_left₀ (by norm_num) hg _
      _ ≤ (1+2/(k:ℝ))^l := by
        rw [←pow_mul,mul_comm k]
        apply pow_le_pow_right₀ _ hl
        linarith [show 0 < 2/(k:ℝ) by positivity]
    rw [show (k:ℝ)/(k+2)=(1+2/(k:ℝ))⁻¹ by field_simp,inv_pow,one_div]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 56) hm
  have h := prefix_cap (by omega : k ≤ 2*k+1) (by positivity : (0:ℝ) ≤ k/(k+2:ℝ))
    (by push_cast; field_simp; linarith) aux
  have he : R (2*k+1) l 1 (2*k+1) = 2*R (2*k+1) l 1 k := by
    rw [two_mul (R _ _ _ _)]
    unfold R
    rw [show 2*k+1+1=k+1+(k+1) by omega,sum_range_add]
    congr 1
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have ik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [B, one_pow, mul_one]
    rw [show k+1+(k+1-1-i)=2*k+1-i by omega,Nat.choose_symm (by omega)]
  rw [he]; linarith only [h]

lemma central_term {s i : ℕ} (l : ℕ) (hi : i ≤ s) :
    B s 1 i^l ≤ R s l 1 s :=
  single_le_sum (f:= fun j => B s 1 j^l) (fun j _ => by unfold B; positivity)
    (mem_range.mpr (Nat.lt_add_one_of_le hi))

lemma tail_product {u v : ℝ} (_hu : 0 < u) (hv : 0 < v)
    (r l : ℕ) (hl : 2*(r+2) ≤ l)
    (hg : 4*v ≤ 9*((r:ℝ)+2)*(u-v)) :
    2*(56/55)^2*v^l < u^l := by
  have ht : 0 ≤ u/v-1 := by
    rw [sub_nonneg,le_div_iff₀ hv]
    have nn : (0:ℝ) < r+2 := by positivity
    by_contra! h
    nlinarith only [hg,hv,mul_neg_of_pos_of_neg nn (show u-v < 0 by linarith)]
  have h0 : (13:ℝ)/9 ≤ (u/v)^(r+2) := by
    have he := one_add_mul_le_pow (a:=u/v-1) (by linarith) (r+2)
    rw [show 1+(u/v-1)=u/v by ring] at he
    push_cast at he
    refine le_trans ?_ he
    field_simp
    linarith only [hg]
  have h : 2*(56/55:ℝ)^2 < (u/v)^l := calc
    _ < (13/9:ℝ)^2 := by norm_num
    _ ≤ ((u/v)^(r+2))^2 := pow_le_pow_left₀ (by norm_num) h0 _
    _ ≤ (u/v)^l := by
      rw [←pow_mul,mul_comm (r+2)]
      exact pow_le_pow_right₀ (by linarith) hl
  rwa [div_pow u v,lt_div_iff₀ (pow_pos hv l)] at h

lemma win_odd {r l s k : ℕ} (hr : 2 ≤ r) (hl : 2*(r+2) ≤ l)
    (hk : 0 < k) (hs : s ≤ r+1) (hk' : 2*k+1 ≤ r+1) (hs' : s/2 ≤ s)
    (hg : 4*(B (3*r+1) 1 s*B (2*k+1) 1 k) ≤
      9*((r:ℝ)+2)*(B (3*r+1) 1 (2*k+1)*B s 1 (s/2) - B (3*r+1) 1 s*B (2*k+1) 1 k)) :
    x (3*r+1) l 1 s < x (3*r+1) l 1 (2*k+1) := by
  change R (3*r+1) l 1 s/R s l 1 s < R (3*r+1) l 1 (2*k+1)/R (2*k+1) l 1 (2*k+1)
  rw [div_lt_div_iff₀ (rp _ _ _ one_pos) (rp _ _ _ one_pos)]
  have hl' : 4*k ≤ l := by omega
  have hU := mul_le_mul (prefix_cap_num hr hs hl) (odd_cap hk hl') (rp _ _ _ one_pos).le
    (by unfold B; positivity)
  have g := tail_product (mul_pos (bp one_pos (by omega : 2*k+1 ≤ 3*r+1)) (bp one_pos hs'))
    (mul_pos (bp one_pos (by omega : s ≤ 3*r+1)) (bp one_pos (by omega : k ≤ 2*k+1))) r l hl hg
  rw [mul_pow,mul_pow (B _ _ _)] at g
  have hL := mul_le_mul
    (show B (3*r+1) 1 (2*k+1)^l ≤ R (3*r+1) l 1 (2*k+1) from
      single_le_sum (f:=fun j => B (3*r+1) 1 j^l) (fun i _ => by unfold B; positivity) (by simp))
    (central_term l hs') (by unfold B; positivity) (rp _ _ _ one_pos).le
  linarith only [hU,g,hL]

lemma tail_ratio (r : ℕ) :
    B (3*r+1) 1 (r+1)*((r:ℝ)+1)=B (3*r+1) 1 r * (2*(r:ℝ)+1) := by
  rw [step (by omega : r ≤ 3*r+1)]; push_cast; ring

lemma center_ratio (r k : ℕ) (hk : k ≤ r) :
    B (r+1) 1 k*((r:ℝ)+1-k)=B r 1 k*((r:ℝ)+1) := by
  have h := congrArg (fun b : ℕ => (b:ℝ)) (Nat.choose_mul_succ_eq r k)
  push_cast [Nat.cast_sub (show k ≤ r+1 by omega)] at h
  simpa only [B,one_pow,mul_one] using h.symm

lemma even_tail (k l : ℕ) (hk : 0 < k) (hl : 2*(2*k+2) ≤ l) :
    x (3*(2*k)+1) l 1 (2*k) < x (3*(2*k)+1) l 1 (2*k+1) := by
  apply win_odd (by omega) hl hk (by omega) le_rfl (by omega)
  rw [show 2*k/2=k by omega]
  have hp := tail_ratio (2*k)
  have hc := center_ratio (2*k) k (by omega)
  push_cast at hp hc ⊢
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hgap : 4*(2*(k:ℝ)+1)^2 ≤ 9*(2*(k:ℝ)+2)*
      ((4*(k:ℝ)+1)*(k+1)-(2*k+1)^2) := by nlinarith
  let f := B (3*(2*k)+1) 1 (2*k)
  let g := B (2*k) 1 k
  have hf : 0 < f := bp one_pos (by omega)
  have hg : 0 < g := bp one_pos (by omega)
  apply le_of_mul_le_mul_right _ (show 0 < (2*(k:ℝ)+1)*(k+1) by positivity)
  have hh := mul_le_mul_of_nonneg_right hgap (mul_pos hf hg).le
  unfold f g at hh
  linear_combination hh + (9*(2*(k:ℝ)+2)+4)*(2*k+1)*B (3*(2*k)+1) 1 (2*k)*hc -
    9*(2*(k:ℝ)+2)*(k+1)*B (2*k) 1 k*hp

lemma odd_tail (k l : ℕ) (hk : 0 < k) (hl : 2*(2*k+1+2) ≤ l) :
    x (3*(2*k+1)+1) l 1 (2*k+1+1) < x (3*(2*k+1)+1) l 1 (2*k+1) := by
  apply win_odd (by omega) hl hk le_rfl (by omega) (by omega)
  rw [show (2*k+1+1)/2=k+1 by omega]
  have hp := tail_ratio (2*k+1)
  have hc : B (2*k+1+1) 1 (k+1) = 2*B (2*k+1) 1 k := by
    simp only [B, one_pow, mul_one]
    rw [Nat.choose_succ_succ',Nat.cast_add]
    rw [show (2*k+1).choose (k+1) = (2*k+1).choose k by
      rw [← Nat.choose_symm (by omega : k ≤ 2*k+1),show 2*k+1-k=k+1 by omega]]
    ring
  rw [hc]
  let f := B (3*(2*k+1)+1) 1 (2*k+1)
  let g := B (2*k+1) 1 k
  have hf : 0 < f := bp one_pos (by omega)
  have hg : 0 < g := bp one_pos (by omega)
  have hgap : 4*(2*(↑(2*k+1):ℝ)+1) ≤ 9*((↑(2*k+1):ℝ)+2) := by linarith [Nat.cast_nonneg (α:=ℝ) (2*k+1)]
  apply le_of_mul_le_mul_right _ (show 0 < (↑(2*k+1):ℝ)+1 by positivity)
  have hh := mul_le_mul_of_nonneg_right hgap (mul_pos hf hg).le
  unfold f g at hh
  linear_combination hh + (9*((↑(2*k+1):ℝ)+2)+4)*B (2*k+1) 1 k*hp

theorem tail_bound {r l : ℕ} (hr : 2 ≤ r) (h : x (3*r+1) l 1 r = x (3*r+1) l 1 (r+1)) :
    l < 2*(r+2) := by
  by_contra! hl
  rcases (show r=2*(r/2) ∨ r=2*(r/2)+1 by omega) with he|ho
  · have he' := even_tail (r/2) l (by omega) (by omega)
    rw [← he] at he'
    exact he'.ne h
  · have ho' := odd_tail (r/2) l (by omega) (by omega)
    rw [← ho] at ho'
    exact ho'.ne' h
end GPPeak


namespace GPPeak
open Finset OMA.S_arxiv_2604_14639

-- Effective localization uses the second side of the moment estimate.
lemma prefix_floor {m r l : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 0 < l)
    (hrm : r < m) (e : t*((r:ℝ)+1) = a*(m-r:ℝ)) :
    (t^l + 1/((r:ℝ)+1)) * R m l a r ≤ R m l a (r+1) := by
  let q := (r:ℝ)/(r+1)
  have hq : q*((r:ℝ)+1)=r := div_mul_cancel₀ _ (by positivity)
  have hq0 : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h (i : ℕ) (hi : i ∈ range r) :
      t^l * B m a i^l ≤ q * B m a (i+1)^l := by
    have ir : (i:ℝ)+1 ≤ r := by exact_mod_cast mem_range.mp hi
    have him := (mem_range.mp hi).trans hrm
    have e' : t * B m a i ≤ q * B m a (i+1) := by
      apply le_of_mul_le_mul_right _ (mul_pos ha (sub_pos.mpr
        (show (i:ℝ) < m by exact_mod_cast him)))
      rw [mul_assoc t,← step him.le,mul_comm t,mul_comm q _ ,mul_assoc,
        mul_assoc (B m a (i+1))]
      apply mul_le_mul_of_nonneg_left _ (bp ha him).le
      have h0 : t * (i+1:ℝ) ≤ t*r := mul_le_mul_of_nonneg_left ir ht.le
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (show (i:ℝ) ≤ r by linarith) ha.le) hq0
      linarith only [h0,h1,congrArg (fun s => q*s) e,congrArg (fun s => t*s) hq]
    rw [← mul_pow]
    refine (pow_le_pow_left₀ (mul_nonneg ht.le (bp ha him.le).le) e' l).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hq0 hq1 hl.ne') (by unfold B; positivity)
  have hb : t^l * (∑ i ∈ range r, B m a i^l) ≤ q*R m l a r := by
    unfold R
    rw [sum_range_succ',mul_add,mul_sum,mul_sum]
    exact le_add_of_le_of_nonneg (sum_le_sum h) (by unfold B; positivity)
  have et : t*B m a r = B m a (r+1) := by
    apply mul_right_cancel₀ (show (r:ℝ)+1 ≠ 0 by positivity)
    rw [step hrm.le, mul_comm t,mul_assoc,e]
  rw [rs,← et,mul_pow,add_mul]
  have he : R m l a r = (∑ i ∈ range r, B m a i^l)+B m a r ^ l := sum_range_succ _ _
  have eq : q+1/((r:ℝ)+1) = 1 := by unfold q; field_simp
  linarith only [hb,congrArg (fun s => t^l*s) he,congrArg (fun s => s*R m l a r) eq]

lemma tie_bounds {m r l : ℕ} {a t c : ℝ} (ha : 5 ≤ a) (ht : a ≤ t)
    (hl : 3 ≤ l) (hrm : r < m) (e : t*((r:ℝ)+1) = a*(m-r:ℝ))
    (hc : 0 ≤ c) (hn : 3*(1+a)*a*(l:ℝ)^4 ≤ 32*c^2*((r:ℝ)+1))
    (tie : x m l a r = x m l a (r+1)) :
    t^l + 1/((r:ℝ)+1) ≤ (1+a)^l*(1-((l:ℝ)-1-c)/(2*((r:ℝ)+1))) ∧
    (1+a)^l*(1-((l:ℝ)-1+c)/(2*((r:ℝ)+1))) < t^l + l*3/((r:ℝ)+1) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < t := by linarith
  have hl0 : 0 < l := by omega
  have he : 3*(1+a)*a^2*(l:ℝ)^4 ≤ 32*c^2*a*((r:ℝ)+1) := by
    linarith only [mul_le_mul_of_nonneg_left hn ha0.le]
  constructor
  · have hD := reverse_D ha1 hc hl0 r he
    have hN := prefix_floor ha0 ht0 hl0 hrm e
    change R m l a r/R r l a r=R m l a (r+1)/R (r+1) l a (r+1) at tie
    rw [div_eq_div_iff (rp _ _ _ ha0).ne' (rp _ _ _ ha0).ne'] at tie
    apply le_of_mul_le_mul_right _ (mul_pos (rp m l r ha0) (rp r l r ha0))
    linarith only [mul_le_mul_of_nonneg_right hN (rp r l r ha0).le,
      mul_le_mul_of_nonneg_left hD (rp m l r ha0).le,tie]
  · have hs : (a-1)^2 ≤ a^2 := by nlinarith
    have hD := refined_D ha1 hc hl0 r (le_trans (by gcongr) he)
    have hm := Nat.cast_nonneg (α:=ℝ) r
    have h0 := mul_le_mul_of_nonneg_right ht hm
    have h1 := mul_le_mul_of_nonneg_right ha hm
    have hq : (r:ℝ) ≤ 1/2*(t*((r:ℝ)+1)+a) := by linarith
    have h2 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl
    have hN := growth_prefix ha0 ht0 hl0 hrm e (by norm_num : (0:ℝ) < 1/2) hq
      (by norm_num : (0:ℝ) < 3) (by
        linarith only [mul_le_mul_of_nonneg_right h2
          (show 0 ≤ t*((r:ℝ)+1)+a by positivity),ht,h0,ha,h1,hm])
    by_contra! h
    exact (compare_dn ha0 (hN.trans_le (mul_le_mul_of_nonneg_right h (rp _ _ _ ha0).le)) hD).ne' tie

lemma power_scaled (A : ℝ) (hA : 6 ≤ A) (l : ℕ) (hl : 3 ≤ l) :
    12*(l:ℝ)*A ≤ A^l := by
  induction l,hl using Nat.le_induction with
  | base =>
    norm_num
    linarith only [mul_le_mul_of_nonneg_right
      (show (6:ℝ)^2 ≤ A^2 by gcongr) (show 0 ≤ A by linarith)]
  | succ k hk ih =>
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ,Nat.cast_succ]
    have p := mul_le_mul_of_nonneg_right ih (show 0 ≤ A by linarith)
    linarith only [p,mul_le_mul_of_nonneg_right hA (show 0 ≤ (k:ℝ)*A by
      apply mul_nonneg <;> linarith),mul_le_mul_of_nonneg_right hk' (show 0 ≤ A by linarith),hA]

lemma scale_compare {A t n δ c : ℝ} {l : ℕ} (hA : 6 ≤ A) (hn : 1 ≤ n)
    (hd : 0 ≤ δ) (hd' : δ ≤ A) (hl : 3 ≤ l) (he : t*n=A*n-δ)
    (lo : t^l+1/n ≤ A^l*(1-((l:ℝ)-1-c)/(2*n)))
    (hi : A^l*(1-((l:ℝ)-1+c)/(2*n)) < t^l+l*3/n) :
    ((l:ℝ)-1)*A+2*A/A^l ≤ 2*l*δ+A*c ∧
    2*l*δ < ((l:ℝ)-1)*A + A*c + (l:ℝ)^2*A/n + 1/2 := by
  have An : 0 < A := by linarith
  have nn : 0 < n := by linarith
  let y := δ/(A*n)
  have hy : 0 ≤ y := by unfold y; positivity
  have hy1 : y ≤ 1/n := by unfold y; field_simp; linarith
  have hy2 : y ≤ 1 := hy1.trans (by rw [div_le_iff₀ nn]; linarith)
  have te : t = A*(1-y) := by unfold y; field_simp; linarith only [he]
  rw [te,mul_pow] at lo hi
  constructor
  · have pp := one_add_mul_le_pow (a:= -y) (by linarith) l
    rw [← sub_eq_add_neg] at pp
    have hh := (add_le_add_left (mul_le_mul_of_nonneg_left pp (pow_pos An l).le) _).trans lo
    unfold y at hh
    field_simp at hh ⊢
    linarith only [hh]
  · have h := quadratic l (2*y) (by positivity) (by linarith)
    have h' : (1-y)^l ≤ 1-l*y+(l:ℝ)^2/(2*n^2) := by
      rw [mul_div_cancel_left₀ _ two_ne_zero] at h
      have H := pow_le_pow_left₀ hy hy1 2
      rw [div_pow 1 n,one_pow] at H
      rw [show (l:ℝ)^2/(2*n^2) = (l:ℝ)^2/2*(1/n^2) by ring]
      linarith only [h,mul_le_mul_of_nonneg_left H (sq_nonneg (l:ℝ)),
        show 0 ≤ (l:ℝ)*y^2 by positivity]
    have hh := hi.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left h' (pow_pos An l).le) _)
    have hlA := power_scaled A hA l hl
    unfold y at hh
    field_simp at hh ⊢
    apply lt_of_mul_lt_mul_right _ (pow_pos An l).le
    linarith only [hh,mul_le_mul_of_nonneg_right hlA nn.le]

lemma threshold {A n d L : ℝ} (hA : 6 ≤ A) (hL : 3 ≤ L)
    (hd : 2 ≤ d) (hu : d ≤ 2*L*A) (hn : 1 ≤ n) (hg : A^4*L^4 ≤ n*d^2) :
    3*A*(A-1)*L^4 ≤ 32*(d/(2*A))^2*n ∧ L^2*A/n ≤ d/4 := by
  have A0 : 0 < A := by linarith
  have n0 : 0 < n := by linarith
  have l0 : 0 < L := by linarith
  constructor
  · field_simp
    linarith only [hg,show 0 ≤ n*d^2 by positivity, show 0 ≤ A^3*L^4 by positivity]
  · field_simp
    apply le_of_mul_le_mul_right _ (show 0 < d by linarith)
    have h1 : 8 ≤ A^2*L := by
      have : (6:ℝ)^2*3 ≤ A^2*L := by gcongr
      linarith
    linarith only [hg,mul_le_mul_of_nonneg_left hu (show 0 ≤ L^2*A by positivity),
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ A^2*L^3 by positivity)]

lemma real_limit {m r l : ℕ} {a δ : ℝ} (ha : 5 ≤ a) (hl : 3 ≤ l) (hrm : r < m)
    (hd : 0 ≤ δ) (hd' : δ ≤ a) (hr : a ≤ (r:ℝ)+1)
    (he : a*(m-r:ℝ)=(1+a)*((r:ℝ)+1)-δ)
    (tie : x m l a r = x m l a (r+1)) :
    let d := |2*(l:ℝ)*δ-(l-1:ℝ)*(1+a)|
    (2 ≤ d → ((r:ℝ)+1)*d^2 < (1+a)^4*(l:ℝ)^4) ∧
    (d=0 → (r:ℝ)+1 < (1+a)^(2*l+2)*(l:ℝ)^4) := by
  let A := 1+a
  let n := (r:ℝ)+1
  let t := a*(m-r:ℝ)/n
  let D := 2*(l:ℝ)*δ-((l:ℝ)-1)*A
  have hA : 6 ≤ A := by unfold A; linarith
  have A0 : 0 < A := by linarith
  have hn : 1 ≤ n := by unfold n; simp
  have hn0 : 0 < n := by linarith
  have hL : (3:ℝ) ≤ l := by exact_mod_cast hl
  have et : t*n = a*(m-r:ℝ) := div_mul_cancel₀ _ hn0.ne'
  have ht : a ≤ t := by
    apply le_of_mul_le_mul_right _ hn0
    rw [et,he]; unfold n; linarith
  have aux (c : ℝ) (hc : 0 ≤ c) (hc' : 3*A*(A-1)*(l:ℝ)^4 ≤ 32*c^2*n) :
      2*A/A^l-A*c ≤ D ∧ D < A*c+(l:ℝ)^2*A/n+1/2 := by
    rw [show A-1=a by unfold A; ring] at hc'
    obtain ⟨lo,hi⟩ := tie_bounds ha ht hl hrm et hc hc' tie
    obtain ⟨g,h⟩ := scale_compare hA hn hd (by unfold A; linarith) hl (et.trans he) lo hi
    unfold D
    constructor <;> linarith only [g,h]
  change (2 ≤ |D| → n*|D| ^2 < A^4*(l:ℝ)^4) ∧ (|D|=0 → n < A^(2*l+2)*(l:ℝ)^4)
  constructor
  · intro h
    by_contra! hx
    have hu : |D| ≤ 2*l*A := by
      have hδ : δ ≤ A := by unfold A; linarith
      unfold D
      rw [abs_le]
      constructor <;> nlinarith only [hL,hA,hd,hδ]
    obtain ⟨h₁,h₂⟩ := threshold hA hL h hu hn hx
    obtain ⟨g,g'⟩ := aux _ (by positivity) h₁
    have e : A*(|D|/(2*A))=|D|/2 := by field_simp
    have f : 0 < 2*A/A^l := by positivity
    rcases abs_choice D with eq|eq <;> linarith only [h,h₂,g,g',e,f,eq]
  · intro h
    by_contra! hx
    rw [abs_eq_zero] at h
    have hc : 3*A*(A-1)*(l:ℝ)^4 ≤ 32*(1/A^l)^2*n := by
      rw [pow_add,mul_comm 2 l,pow_mul] at hx
      field_simp
      linarith only [hx,show 0 ≤ n by positivity, show 0 ≤ A*(l:ℝ)^4*(A^l)^2 by positivity]
    have g := (aux _ (by positivity) hc).1
    rw [h] at g
    field_simp at g
    linarith

end GPPeak


namespace GPArith
open OMA.S_arxiv_2604_14639

lemma power_limit {a p r l : ℕ} (ha : 5 ≤ a) (hp : 3 ≤ p) (hpa : p ≤ a)
    (hl : 3 ≤ l) (hlr : l ≤ r) (hg : p^l ∣ l*((r+1)^Nat.gcd l (p-1)-r^Nat.gcd l (p-1)))
    (hN : r+1 < (1+a)^4*l^4) : l < 16*a := by
  by_contra! hh
  let b := l/16
  have hab : a ≤ b := by unfold b; omega
  have hlb : l+1 ≤ 16*(b+1) := by unfold b; omega
  have hb : 5 ≤ b := by omega
  have hba : (1+a)*l ≤ b^4 := by
    calc
      _ ≤ (1+b)*(16*(b+1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = (4*(b+1))^2 := by ring
      _ ≤ (b^2)^2 := Nat.pow_le_pow_left (by nlinarith) _
      _ = b^4 := by ring
  have hgp := Nat.gcd_le_right l (show 0 < p-1 by omega)
  have hg0 := Nat.gcd_pos_of_pos_left (p-1) (show 0 < l by omega)
  have hL := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < l) (Nat.sub_pos_of_lt
    (Nat.pow_lt_pow_left (Nat.lt_succ_self r) hg0.ne'))) hg
  have hRb : r+1 < (b^4)^4 := by
    rw [← mul_pow] at hN
    exact hN.trans_le (Nat.pow_le_pow_left hba _)
  have h := calc
    p^l ≤ l*((r+1)^Nat.gcd l (p-1)-r^Nat.gcd l (p-1)) := hL
    _ ≤ (r+1)*(r+1)^(p-1) := Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans
      (Nat.pow_le_pow_right (by omega) hgp))
    _ = (r+1)^p := by rw [←pow_succ', Nat.sub_add_cancel (by omega)]
    _ < ((b^4)^4)^p := Nat.pow_lt_pow_left hRb (by omega)
    _ = (b^p)^16 := by rw [←pow_mul,←pow_mul,←pow_mul]; ring
    _ ≤ (p^b)^16 := Nat.pow_le_pow_left (swap_powers hp (by omega)) _
    _ ≤ p^l := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by omega) (by unfold b; omega)
  exact lt_irrefl _ h

lemma restrict_indices {a m r l p : ℕ} (ha : 5 ≤ a) (hp : 3 ≤ p) (hpa : p ≤ a)
    (hrm : r < m) (hl : 3 ≤ l) (hlr : l ≤ r) (har : a ≤ r)
    (hg : p^l ∣ l*((r+1)^Nat.gcd l (p-1)-r^Nat.gcd l (p-1)))
    (ho : Odd a) (he : a*m+(r+1)%a=a*r+(1+a)*(r+1))
    (tie : x m l a r = x m l a (r+1)) :
    let d := Nat.dist (2*l*((r+1)%a)) ((l-1)*(1+a))
    l < 16*a ∧ ((2 ≤ d ∧ (r+1)*d^2 < (1+a)^4*l^4) ∨
      (2*l*((r+1)%a)=(l-1)*(1+a) ∧ l ∣ 1+a ∧ r+1 < (1+a)^(2*l+2)*l^4)) := by
  let δ := (r+1)%a
  have hδ : δ < a := Nat.mod_lt _ (by omega)
  have he' : (a:ℝ)*((m:ℝ)-r)=(1+(a:ℝ))*((r:ℝ)+1)-δ := by
    have h : (a:ℝ)*m+δ=(a:ℝ)*r+(1+(a:ℝ))*((r:ℝ)+1) := by exact_mod_cast he
    linarith
  have lim := GPPeak.real_limit (by exact_mod_cast ha : (5:ℝ) ≤ a) hl hrm
    (Nat.cast_nonneg δ) (by exact_mod_cast hδ.le) (by exact_mod_cast har.trans (Nat.le_succ r)) he' tie
  let u := 2*l*δ
  let v := (l-1)*(1+a)
  let d := Nat.dist u v
  have eu : (u:ℝ) = 2*l*(δ:ℝ) := by unfold u; push_cast; rfl
  have ev : (v:ℝ) = ((l:ℝ)-1)*(1+a:ℝ) := by
    unfold v; push_cast [Nat.cast_sub (show 1 ≤ l by omega)]; rfl
  have ed : (d:ℝ) = |(u:ℝ)-v| := by
    unfold d Nat.dist
    rcases le_total u v with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]; ring
    · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [eu,ev] at ed
  dsimp only at lim ⊢
  rw [← ed] at lim
  by_cases eq : u=v
  · have d0 : d=0 := by simp [d,eq,Nat.dist]
    have ln : l ∣ 1+a := by
      have e : 1+a+2*l*δ=l*(1+a) := by
        unfold u v at eq
        rw [eq,add_comm,← Nat.succ_mul,show (l-1).succ=l by omega]
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_left l 2) δ)).mp (by rw [e]; exact dvd_mul_right _ _)
    have hle := Nat.le_of_dvd (by omega) ln
    exact ⟨by omega, Or.inr ⟨eq,ln,by exact_mod_cast lim.2 (by simp [d0])⟩⟩
  · have h2 : 2 ≤ d := by
      obtain ⟨k,hk⟩ := ho
      have e : v=2*((l-1)*(k+1)) := by unfold v; rw [hk]; ring
      have f : u=2*(l*δ) := by unfold u; ring
      unfold d Nat.dist
      omega
    have hd : (r+1)*d^2 < (1+a)^4*l^4 := by exact_mod_cast lim.1 (by exact_mod_cast h2)
    have hN : r+1 < (1+a)^4*l^4 :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hd
    exact ⟨power_limit ha hp hpa hl hlr hg hN, Or.inl ⟨h2,hd⟩⟩

end GPArith


namespace GPArith
open OMA.S_arxiv_2604_14639 GPPeak

-- For cubes the first digit forces the weight to be 1 modulo 6.
lemma all_one {a : ℕ} (ha : 0 < a) (h : ∀ p : ℕ, p.Prime → p ∣ a → p%6=1) :
    a%6=1 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h1 : a=1
    · simp [h1]
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨k,rfl⟩ := hpa
    have hk : 0 < k := Nat.pos_of_mul_pos_left ha
    have hlt : k < p*k := by nlinarith [hp.two_le]
    rw [Nat.mul_mod,h p hp (dvd_mul_right p k),
      ih k hlt hk (fun q hq d => h q hq (dvd_mul_of_dvd_right d _))]

lemma cubic_residue {a r : ℕ} (ha : 0 < a) (hd : a^3 ∣ (r+1)^3-r^3) : a%6=1 := by
  apply all_one ha
  intro p hp hpa
  have h := (at_prime hp (by decide : 0 < 1) (by simpa using hpa) (by decide) hd).2.2.1
  have h1 := Nat.gcd_dvd_left 3 (p-1)
  have h2 := Nat.gcd_dvd_right 3 (p-1)
  have h3 := Nat.le_of_dvd (by decide : 0 < 3) h1
  have hn := hp.two_le
  have hg : Nat.gcd 3 (p-1)=3 := by
    rcases (show Nat.gcd 3 (p-1) = 2 ∨ Nat.gcd 3 (p-1)=3 by omega) with h|h
    · rw [h] at h1; contradiction
    · exact h
  rw [hg] at h2
  rcases hp.eq_two_or_odd with he|he <;> omega

lemma recast {a b c : ℤ} (h : a ∣ b) (e : c=b) : a ∣ c := by rwa [e]

lemma cubic_distance {a r : ℕ} (ha : 7 ≤ a) (hd : a^3 ∣ (r+1)^3-r^3) :
    let D := 6*(↑((r+1)%a):ℝ)-2*(1+(a:ℝ))
    4 ≤ |D| ∧ (13 ≤ a → 3*(a:ℝ) ≤ |D| ^2) := by
  let U := 3*(↑((r+1)%a):ℤ)-(1+(a:ℤ))
  have h : (a:ℤ) ∣ (↑(r+1):ℤ)^3-(r:ℤ)^3 := by
    have hv := (dvd_pow_self a (by decide : 3 ≠ 0)).trans hd
    have e := (Int.natCast_dvd_natCast.mpr hv)
    rw [Int.natCast_sub (Nat.pow_le_pow_left (Nat.le_succ r) 3)] at e
    push_cast at e ⊢; exact e
  have hU : U ≡ 3*(↑(r+1):ℤ)-1 [ZMOD a] := by
    have hm := Int.natCast_modEq_iff.mpr (Nat.mod_modEq (r+1) a)
    unfold U
    apply Int.modEq_iff_dvd.mpr
    refine recast (dvd_add (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hm) (3:ℤ)) (dvd_refl (a:ℤ))) ?_
    ring
  have hd' : (a:ℤ) ∣ U^2-U+1 := by
    apply (((hU.pow 2).sub hU).add (Int.ModEq.refl 1)).dvd_iff.mpr
    refine recast (dvd_mul_of_dvd_right h (3:ℤ)) ?_
    push_cast; ring
  have hle := Int.le_of_dvd (by nlinarith [sq_nonneg (2*U-1)] : 0 < U^2-U+1) hd'
  have hA : (7:ℤ) ≤ a := by exact_mod_cast ha
  have g : (4:ℤ) ≤ |2*U| := by
    by_contra! hh
    rw [abs_lt] at hh
    nlinarith
  have hh : 13 ≤ a → (3:ℤ)*(a:ℤ) ≤ |2*U| ^2 := by
    intro h13
    rw [sq_abs]
    have hA' : (13:ℤ) ≤ a := by exact_mod_cast h13
    have h' : U ≤ -4 ∨ 2 ≤ U := by
      by_contra! hf
      have hm : U= -3 := by
        by_contra he
        have := (show -2 ≤ U by omega); nlinarith
      have : a=13 := by rw [hm] at hle; omega
      unfold U at hm
      omega
    rcases h' with ht|ht <;> nlinarith
  have he : 6*(↑((r+1)%a):ℝ)-2*(1+(a:ℝ)) = ↑(2*U) := by
    unfold U; generalize (r+1)%a=b; push_cast; ring
  dsimp only
  rw [he]
  exact ⟨by exact_mod_cast g,fun h => by exact_mod_cast hh h⟩

lemma cubic_cut {m r : ℕ} {a δ : ℝ} (ha : 7 ≤ a) (har : a ≤ r)
    (hrm : r < m) (hd : 0 ≤ δ) (hd' : δ ≤ a)
    (he : a*(m-r:ℝ)=(1+a)*((r:ℝ)+1)-δ)
    (tie : x m 3 a r=x m 3 a (r+1)) (hb : 4 ≤ |6*δ-2*(1+a)|) :
    ((r:ℝ)+1)*|6*δ-2*(1+a)| ^2 < 12*(1+a)^4 := by
  let A := 1+a
  let n := (r:ℝ)+1
  let t := a*(m-r:ℝ)/n
  let D := 6*δ-2*A
  let d := |D|
  have hA : 8 ≤ A := by unfold A; linarith
  have An : 0 < A := by linarith
  have hn : 1 ≤ n := by unfold n; simp
  have nn : 0 < n := by linarith
  have hh : 4 ≤ d := hb
  have hu : d ≤ 4*A := by
    unfold d D A; rw [abs_le]; constructor <;> linarith
  have et : t*n = a*(m-r:ℝ) := div_mul_cancel₀ _ nn.ne'
  have ht : a ≤ t := by
    apply le_of_mul_le_mul_right _ nn
    rw [et,he]; unfold n; linarith
  change n*d^2 < 12*A^4
  by_contra! hx
  let c := 4*d/(5*A)
  have hc : 0 ≤ c := by unfold c d; positivity
  have he' : 3*A*a*(↑(3:ℕ):ℝ)^4 ≤ 32*c^2*n := by
    unfold c
    rw [show a=A-1 by unfold A; ring]
    norm_num
    field_simp
    linarith only [hx,show 0 ≤ A^4 by positivity,show 0 ≤ A^3 by positivity]
  obtain ⟨lo,hi⟩ := tie_bounds (by linarith) ht (by decide) hrm et hc he' tie
  obtain ⟨g,h⟩ := scale_compare (by linarith : 6 ≤ A) hn hd (by unfold A; linarith)
    (by decide) (et.trans he) lo hi
  norm_num at g h
  have ec : A*c=4*d/5 := by unfold c; field_simp
  have hp : 0 < 2*A/A^3 := by positivity
  have hy : 9*A/n ≤ d/20 := by
    field_simp
    apply le_of_mul_le_mul_right _ (show 0 < d by linarith)
    have hAA : (8:ℝ)^2 ≤ A^2 := by gcongr
    linarith only [hx,mul_le_mul_of_nonneg_right hu An.le,
      mul_le_mul_of_nonneg_right hAA (sq_nonneg A),sq_nonneg A]
  have eq : d=D ∨ d= -D := abs_choice D
  unfold D at eq
  rcases eq with e|e <;> linarith only [g,h,ec,hp,hy,e,hh]

lemma cubic_size {a r m : ℕ} (ha : 7 ≤ a) (har : a ≤ r) (hrm : r < m)
    (hd : a^3 ∣ (r+1)^3-r^3) (hs : a*m+(r+1)%a=a*r+(1+a)*(r+1))
    (tie : x m 3 a r=x m 3 a (r+1)) :
    (a=7 → r < 3100) ∧ (13 ≤ a → 2*(r+1) < 11*a^3) := by
  obtain ⟨h4,h⟩ := cubic_distance ha hd
  let δ := (r+1)%a
  let D := |6*(δ:ℝ)-2*(1+(a:ℝ))|
  have he : (a:ℝ)*(m-r:ℝ)=(1+a)*((r:ℝ)+1)-δ := by
    have h : (a:ℝ)*m+δ=(a:ℝ)*r+(1+(a:ℝ))*((r:ℝ)+1) := by exact_mod_cast hs
    linarith
  have limit : ((r:ℝ)+1)*D^2 < 12*(1+(a:ℝ))^4 := cubic_cut
    (by exact_mod_cast ha) (by exact_mod_cast har) hrm (Nat.cast_nonneg δ)
    (by exact_mod_cast (Nat.mod_lt (r+1) (by omega : 0 < a)).le) he tie h4
  constructor
  · intro heq
    have he' : (a:ℝ)=7 := by exact_mod_cast heq
    rw [he'] at limit
    have hb : (4:ℝ)^2 ≤ D^2 := pow_le_pow_left₀ (by norm_num) h4 2
    have hl : (r:ℝ) < 3100 := by
      linarith only [limit,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (r:ℝ)+1)]
    exact_mod_cast hl
  · intro ha13
    have h13 : (13:ℝ) ≤ a := by exact_mod_cast ha13
    have h14 : (1+(a:ℝ))^4 ≤ (14/13*(a:ℝ))^4 := by gcongr; linarith
    have hD : 3*(a:ℝ) ≤ D^2 := h ha13
    have hl : 2*((r:ℝ)+1) < 11*(a:ℝ)^3 := by
      apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α:=ℝ) a)
      linarith only [limit,h14,mul_le_mul_of_nonneg_right hD
        (by positivity : 0 ≤ (r:ℝ)+1),show 0 ≤ (a:ℝ)^4 by positivity]
    exact_mod_cast hl

end GPArith


namespace GPArith
private def cubetest (r : ℕ) : ℕ := 12*(3*r^2+3*r+1)+343*(3*r+2)
private def cv (v : ℕ) : ℕ := 6561*v^2+349-1863*v

theorem seven : ∀ r ∈ List.range 3100, 0 < cubetest r % (343^2) := by
  decide +kernel

-- Blocks keep the numerical part within a small memory footprint.
private def block3 (i : ℕ) : Bool :=
  (List.range 10).all fun j =>
    (List.range 1106).all fun v => cv v % ((6*(10*i+j)+13)^3) != 0

private lemma b3_0 : block3 0 = true := by decide +kernel
private lemma b3_1 : block3 1 = true := by decide +kernel
private lemma b3_2 : block3 2 = true := by decide +kernel
private lemma b3_3 : block3 3 = true := by decide +kernel
private lemma b3_4 : block3 4 = true := by decide +kernel
private lemma b3_5 : block3 5 = true := by decide +kernel
private lemma b3_6 : block3 6 = true := by decide +kernel
private lemma b3_7 : block3 7 = true := by decide +kernel
private lemma b3_8 : block3 8 = true := by decide +kernel
private lemma b3_9 : block3 9 = true := by decide +kernel
private lemma b3_10 : block3 10 = true := by decide +kernel
private lemma b3_11 : block3 11 = true := by decide +kernel
private lemma b3_12 : block3 12 = true := by decide +kernel
private lemma b3_13 : block3 13 = true := by decide +kernel
private lemma b3_14 : block3 14 = true := by decide +kernel
private lemma b3_15 : block3 15 = true := by decide +kernel
private lemma b3_16 : block3 16 = true := by decide +kernel
private lemma b3_17 : block3 17 = true := by decide +kernel
private lemma b3_18 : block3 18 = true := by decide +kernel
private lemma b3_19 : block3 19 = true := by decide +kernel
private lemma b3_20 : block3 20 = true := by decide +kernel
private lemma b3_21 : block3 21 = true := by decide +kernel
private lemma b3_22 : block3 22 = true := by decide +kernel
private lemma b3_23 : block3 23 = true := by decide +kernel
private lemma b3_24 : block3 24 = true := by decide +kernel
private lemma b3_25 : block3 25 = true := by decide +kernel
private lemma b3_26 : block3 26 = true := by decide +kernel
private lemma b3_27 : block3 27 = true := by decide +kernel
private lemma b3_28 : block3 28 = true := by decide +kernel
private lemma b3_29 : block3 29 = true := by decide +kernel
private lemma b3_30 : block3 30 = true := by decide +kernel
private lemma b3_31 : block3 31 = true := by decide +kernel
private lemma b3_32 : block3 32 = true := by decide +kernel
private lemma b3_33 : block3 33 = true := by decide +kernel

lemma cubetest1 (v : ℕ) (hv : v < 1106) (j : ℕ) (hj : j < 340) :
    (cv v % ((6*j+13)^3) != 0) = true := by
  have h (i : ℕ) (hi : i < 34) : block3 i = true := by
    interval_cases i
    · exact b3_0
    · exact b3_1
    · exact b3_2
    · exact b3_3
    · exact b3_4
    · exact b3_5
    · exact b3_6
    · exact b3_7
    · exact b3_8
    · exact b3_9
    · exact b3_10
    · exact b3_11
    · exact b3_12
    · exact b3_13
    · exact b3_14
    · exact b3_15
    · exact b3_16
    · exact b3_17
    · exact b3_18
    · exact b3_19
    · exact b3_20
    · exact b3_21
    · exact b3_22
    · exact b3_23
    · exact b3_24
    · exact b3_25
    · exact b3_26
    · exact b3_27
    · exact b3_28
    · exact b3_29
    · exact b3_30
    · exact b3_31
    · exact b3_32
    · exact b3_33

  have t := h (j/10) (by omega)
  unfold block3 at t
  have a := List.all_eq_true.mp (List.all_eq_true.mp t (j%10) (List.mem_range.mpr (by omega)))
    v (List.mem_range.mpr hv)
  rw [show 10*(j/10)+j%10=j by omega] at a
  exact a

end GPArith


namespace GPArith
open Finset OMA.S_arxiv_2604_14639

lemma four_terms (j a : ℕ) (hj : 3 ≤ j) :
    S j 3 a j ≡ 1+a^3*(j^3+a^3*((j.choose 2)^3+a^3*(j.choose 3)^3))
      [MOD a^3*(a^3)^3] := by
  unfold S
  rw [show j+1=4+(j-3) by omega, sum_range_add]
  have h0 : ∑ i ∈ range 4, (j.choose i*a^i)^3 =
      1+a^3*(j^3+a^3*((j.choose 2)^3+a^3*(j.choose 3)^3)) := by
    norm_num [sum_range_succ]; ring
  rw [h0]
  apply Nat.ModEq.symm
  apply Nat.left_modEq_add_iff.mpr
  apply dvd_sum
  intro i _
  rw [show a^3*(a^3)^3=(a^4)^3 by ring]
  exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _

lemma scaled_three (j : ℕ) (hj : 3 ≤ j) (q : ℤ) :
    216*((j:ℤ)^3+q*((j.choose 2:ℤ)^3+q*(j.choose 3:ℤ)^3)) =
    216*(j:ℤ)^3+27*q*((j:ℤ)*(j-1:ℤ))^3+q^2*((j:ℤ)*(j-1:ℤ)*(j-2:ℤ))^3 := by
  have g := congrArg (fun n : ℕ => (n:ℤ)) (Nat.choose_succ_right_eq j 1)
  have h := congrArg (fun n : ℕ => (n:ℤ)) (Nat.choose_succ_right_eq j 2)
  simp only [Nat.choose_one_right] at g
  push_cast [Nat.cast_sub (show 1 ≤ j by omega),Nat.cast_sub (show 2 ≤ j by omega)] at g h
  have e₂ : (j:ℤ)*(j-1:ℤ)=2*(j.choose 2:ℤ) := by linarith only [g]
  have e₃ : (j:ℤ)*(j-1:ℤ)*(j-2:ℤ)=6*(j.choose 3:ℤ) := by
    rw [e₂]; linarith only [h]
  rw [e₃,e₂]; ring

lemma third_cubic {r a v : ℕ} (ha : 0 < a) (hr : 3 ≤ r)
    (he : S (r+1) 3 a (r+1) = S r 3 a r+(a^3)^(r+1)*v) :
    let n := (r:ℤ)+1
    let q := (a:ℤ)^3
    q^3 ∣ 216*(n^3-(n-1)^3) + 27*q*((n*(n-1))^3-((n-1)*(n-2))^3)
      + q^2*((n*(n-1)*(n-2))^3-((n-1)*(n-2)*(n-3))^3) := by
  have h : S r 3 a r ≡ S (r+1) 3 a (r+1) [MOD a^3*(a^3)^3] := by
    rw [he]
    apply Nat.left_modEq_add_iff.mpr
    apply dvd_mul_of_dvd_left
    rw [←pow_succ']
    exact pow_dvd_pow _ (by omega)
  have hd := ((four_terms r a hr).symm.trans h).trans (four_terms (r+1) a (by omega))
  have hh := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr
    (Nat.ModEq.mul_left_cancel' (pow_ne_zero 3 ha.ne') (Nat.ModEq.add_left_cancel' 1 hd)))
  push_cast at hh
  have hh' := dvd_mul_of_dvd_right hh (216:ℤ)
  have g := scaled_three r hr ((a:ℤ)^3)
  have f := scaled_three (r+1) (by omega) ((a:ℤ)^3)
  push_cast at f
  dsimp only
  refine recast hh' ?_
  linear_combination g - f

-- Eliminate the higher powers of n from the second and third digits
-- by polynomial division by F = n^3 - (n-1)^3.
lemma cubic_elim (q n : ℤ) (h2 : IsCoprime q 2) (hf : q ∣ n^3-(n-1)^3)
    (hd : q^3 ∣ 216*(n^3-(n-1)^3) + 27*q*((n*(n-1))^3-((n-1)*(n-2))^3)
      + q^2*((n*(n-1)*(n-2))^3-((n-1)*(n-2)*(n-3))^3)) :
    q^3 ∣ 81*(12*(n^3-(n-1)^3)+q*(3*n-1))+q^2*(14-51*n) := by
  let F := n^3-(n-1)^3
  let G := (n*(n-1))^3-((n-1)*(n-2))^3
  let H := (n*(n-1)*(n-2))^3-((n-1)*(n-2)*(n-3))^3
  let L := 3*n^3-12*n^2+18*n-11
  let W := 536+2988*n-9978*n^2+12456*n^3-8028*n^4+2700*n^5-378*n^6
  have e : 3*G=2*(3*n-1+L*F) := by unfold G L F; ring
  have f : 36*H-81*L*G=8*(14-51*n)+W*F := by unfold H L G W F; ring
  change q^3 ∣ 216*F+27*q*G+q^2*H at hd
  have hF : q^3 ∣ q^2*F := by rw [show q^3=q^2*q by ring]; exact mul_dvd_mul_left _ hf
  have hh := dvd_add (dvd_sub (dvd_mul_of_dvd_right hd (3*(12-q*L))) (dvd_mul_of_dvd_right hF W))
    (dvd_mul_right (q^3) (3*L*H))
  apply (show IsCoprime (q^3) 8 from h2.pow (m:=3) (n:=3)).dvd_of_dvd_mul_left
  change q^3 ∣ 8*(81*(12*F+q*(3*n-1))+q^2*(14-51*n))
  refine recast hh ?_
  linear_combination -(324*q)*e - q^2*f

lemma cube_certificate {r a w : ℕ} (ha : 0 < a) (hr : 3 ≤ r) (ha6 : a%6=1)
    (hf : a^3 ∣ (r+1)^3-r^3)
    (he : S (r+1) 3 a (r+1) = S r 3 a r+(a^3)^(r+1)*w) :
    ∃ v : ℕ, 12*(3*r^2+3*r+1)+a^3*(3*r+2)=(a^3)^2*v ∧ a^3 ∣ cv v := by
  let q := (a:ℤ)^3
  let n := (r:ℤ)+1
  have q2 : IsCoprime q 2 :=
    (show IsCoprime (a:ℤ) 2 from ⟨1,-(↑(a/2):ℤ),by omega⟩).pow_left
  have q3 : IsCoprime q 3 :=
    (show IsCoprime (a:ℤ) 3 from ⟨1,-(↑(a/3):ℤ),by omega⟩).pow_left
  have hF : q ∣ n^3-(n-1)^3 := by
    have h := Int.natCast_dvd_natCast.mpr hf
    rw [Int.natCast_sub (Nat.pow_le_pow_left (Nat.le_succ r) 3)] at h
    push_cast at h
    unfold n; rw [add_sub_cancel_right]; exact h
  have H := cubic_elim q n q2 hF (third_cubic ha hr he)
  have hs : q^2 ∣ 12*(n^3-(n-1)^3)+q*(3*n-1) := by
    apply (show IsCoprime (q^2) 81 from q3.pow (m:=2) (n:=4)).dvd_of_dvd_mul_left
    exact (dvd_add_left (dvd_mul_right _ _)).mp ((pow_dvd_pow q (by decide : 2 ≤ 3)).trans H)
  have hN : (a^3)^2 ∣ 12*(3*r^2+3*r+1)+a^3*(3*r+2) := by
    rw [← Int.natCast_dvd_natCast]; push_cast
    unfold n q at hs
    refine recast hs ?_
    ring
  obtain ⟨v,hv⟩ := hN
  refine ⟨v,hv,?_⟩
  have e : 12*(n^3-(n-1)^3)+q*(3*n-1)=q^2*v := by
    have t := congrArg (fun x : ℕ => (x:ℤ)) hv
    push_cast at t
    unfold n q
    linear_combination t
  rw [e,show q^3=q^2*q by ring,mul_left_comm 81,← mul_add] at H
  have H' : q ∣ 81*(v:ℤ)+(14-51*n) := by
    obtain ⟨k,hk⟩ := H
    rw [mul_assoc] at hk
    exact ⟨k,mul_left_cancel₀ (show q^2 ≠ 0 by unfold q; positivity) hk⟩
  have hh := dvd_add (dvd_mul_of_dvd_right H' (81*(v:ℤ)+14+51*n-51))
    (dvd_mul_of_dvd_right hF 867)
  have vv : 1863*v ≤ 6561*v^2+349 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) v]
  unfold cv
  rw [← Int.natCast_dvd_natCast,Int.natCast_sub vv]
  push_cast
  refine recast hh ?_
  ring

end GPArith


namespace GPArith
open OMA.S_arxiv_2604_14639

lemma cube_check {a r v : ℕ} (ha : 13 ≤ a) (ha6 : a%6=1)
    (hn : 2*(r+1) < 11*a^3)
    (hv : 12*(3*r^2+3*r+1)+a^3*(3*r+2)=(a^3)^2*v)
    (hcv : a^3 ∣ cv v) : False := by
  have hl : v < 1106 := by
    apply Nat.lt_of_mul_lt_mul_left (a := (a^3)^2)
    have h1 := Nat.pow_le_pow_left hn.le 2
    linarith only [hv,h1,Nat.mul_le_mul_left (a^3) hn.le,
      show 0 < a^3 by positivity,show 0 < (a^3)^2 by positivity,Nat.zero_le r]
  have hp : 0 < cv v := by
    unfold cv
    exact Nat.sub_pos_of_lt (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) v])
  have hi : a < 2053 := by
    by_contra! he
    have h := Nat.le_of_dvd hp hcv
    have hm := Nat.pow_le_pow_left (show v ≤ 1105 by omega) 2
    unfold cv at h
    have h2 := Nat.pow_le_pow_left he 3
    norm_num at h2 hm
    omega
  obtain ⟨j,hj,ej⟩ : ∃ j : ℕ, j < 340 ∧ a=6*j+13 := ⟨a/6-2,by omega,by omega⟩
  have test := cubetest1 v hl j hj
  rw [← ej,Nat.mod_eq_zero_of_dvd hcv] at test
  contradiction

theorem no_weight_cube {a m r v : ℕ} (ha : 5 ≤ a) (har : a ≤ r) (hrm : r < m)
    (hd : a^3 ∣ (r+1)^3-r^3) (hs : a*m+(r+1)%a=a*r+(1+a)*(r+1))
    (he : S (r+1) 3 a (r+1) = S r 3 a r+(a^3)^(r+1)*v)
    (tie : x m 3 a r=x m 3 a (r+1)) : False := by
  have ha6 := cubic_residue (by omega) hd
  obtain ⟨w,hw,hq⟩ := cube_certificate (by omega) (by omega) ha6 hd he
  have hb := cubic_size (by omega) har hrm hd hs tie
  rcases (show a=7 ∨ 13 ≤ a by omega) with h|h
  · subst a
    have h7 : 343^2 ∣ cubetest r := ⟨w,hw⟩
    exact (Nat.ne_of_gt (seven r (List.mem_range.mpr (hb.1 rfl)))) (Nat.mod_eq_zero_of_dvd h7)
  · exact cube_check h ha6 (hb.2 h) hw hq

end GPArith


namespace GPTheta
open Real Finset
noncomputable section

-- Compare the discrete Gaussian on any translated lattice with the
-- centered one. The error bound is needed only on the half lattice.
private def g (b x : ℝ) (j : ℤ) := exp (-b*((j:ℝ)-x)^2)
private def G (b x : ℝ) := ∑' j : ℤ, g b x j

lemma geom {b : ℝ} (hb : 0 < b) :
    HasSum (fun i : ℤ => exp (-b*|(i:ℝ)|)) (1+2/(exp b-1)) := by
  have h := hasSum_geometric_of_lt_one (exp_pos (-b)).le (exp_lt_one_iff.mpr (by linarith))
  have h' : HasSum (fun i : ℤ => exp (-b*|(i:ℝ)|))
      ((1-exp (-b))⁻¹+(1-exp (-b))⁻¹-exp (-b*|(↑(0:ℤ):ℝ)|)) := by
    apply HasSum.of_nat_of_neg
    · simpa only [Int.cast_natCast,Nat.abs_cast, mul_comm, exp_nat_mul] using h
    · simpa only [Int.cast_neg,abs_neg,Int.cast_natCast,Nat.abs_cast,mul_comm,exp_nat_mul] using h
  have h1 : 1 < exp b := one_lt_exp_iff.mpr hb
  have h2 : 0 < exp b := exp_pos _
  convert h' using 1
  simp only [Int.cast_zero,abs_zero,mul_zero,exp_zero,exp_neg]
  have h₃ : 0 < exp b-1 := by linarith
  rw [show 1-(exp b)⁻¹=(exp b-1)/exp b by field_simp]
  field_simp
  ring

lemma sg {b : ℝ} (hb : 0 < b) (x : ℝ) : Summable (g b x) := by
  apply Summable.of_nonneg_of_le (fun i => (exp_pos _).le) _
    ((geom hb).summable.mul_left (exp (b*(|x|+1))))
  intro j
  rw [← exp_add,exp_le_exp]
  have he : |(j:ℝ)| ≤ |(j:ℝ)-x|+|x| := by
    linarith only [abs_sub_abs_le_abs_sub (j:ℝ) x]
  have h0 := sq_nonneg (|(j:ℝ)-x|-1/2)
  rw [sub_sq,sq_abs] at h0
  linarith only [mul_le_mul_of_nonneg_left he hb.le,mul_nonneg hb.le h0,hb]

lemma upperG {b : ℝ} (hb : 0 < b) : G b 0 ≤ 1+2/(exp b-1) := by
  apply hasSum_le _ (sg hb 0).hasSum (geom hb)
  intro j
  have h : |(j:ℝ)| ≤ (j:ℝ)^2 := by
    have d : |j| ≤ j^2 := by
      rw [← sq_abs]
      rcases eq_or_ne j 0 with rfl|h
      · simp
      · nlinarith [show (1:ℤ) ≤ |j| from Int.add_one_le_of_lt (abs_pos.mpr h)]
    exact_mod_cast d
  unfold g
  rw [sub_zero,exp_le_exp]
  exact mul_le_mul_of_nonpos_left h (by linarith)

lemma s_bounds {f : ℤ → ℂ} (hs : Summable f) (h0 : f 0=1) :
    2-(∑' j, ‖f j‖) ≤ ‖∑' j, f j‖ ∧ ‖∑' j, f j‖ ≤ ∑' j, ‖f j‖ := by
  refine ⟨?_,norm_tsum_le_tsum_norm hs.norm⟩
  let a (j : ℤ) : ℂ := if j=0 then 1 else 0
  have ha : HasSum a 1 := hasSum_ite_eq 0 1
  have ha' : HasSum (fun j => ‖a j‖) 1 := by
    apply (hasSum_ite_eq (0:ℤ) (1:ℝ)).congr_fun; intro i
    by_cases h : i=0 <;> simp [a,h]
  have he (i : ℤ) : ‖a i-f i‖=‖f i‖-‖a i‖ := by
    by_cases h : i=0 <;> simp [a,h,h0]
  have hh := norm_tsum_le_tsum_norm ((ha.summable.sub hs).norm)
  simp_rw [he] at hh
  rw [ha.summable.tsum_sub hs,ha.tsum_eq,hs.norm.tsum_sub ha'.summable,ha'.tsum_eq] at hh
  have hn := norm_sub_norm_le (1:ℂ) (∑' j, f j)
  rw [norm_one] at hn
  linarith

private def C (b : ℝ) := ‖1/((↑(π/b:ℝ):ℂ)^(1/2:ℂ))‖
private def F (b x : ℝ) (j : ℤ) := Complex.exp ((↑(-(π^2/b)*(j:ℝ)^2):ℂ) +
    ↑(2*π*x*(j:ℝ))*Complex.I)

lemma fourier {b : ℝ} (hb : 0 < b) (x : ℝ) :
    ‖∑' j : ℤ, F b x j‖ = C b*G b x := by
  let a := π/b
  have ha : 0 < (a:ℂ).re := by rw [Complex.ofReal_re]; unfold a; positivity
  have H := Complex.tsum_exp_neg_quadratic ha (Complex.I*x)
  have e (j : ℤ) : F b x j = Complex.exp
      (-↑π*(a:ℂ)*(j:ℂ)^2+2*↑π*(Complex.I*x)*j) := by
    unfold F a; congr 1; push_cast; ring
  have e' (j : ℤ) : Complex.exp (-↑π/(a:ℂ)*((j:ℂ)+Complex.I*(Complex.I*x))^2) =
      ↑(g b x j) := by
    rw [← mul_assoc Complex.I,← sq,Complex.I_sq]
    unfold g a
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hB : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp
    ring
  simp_rw [← e,e'] at H
  rw [← Complex.ofReal_tsum] at H
  rw [H,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ ∑' j : ℤ, g b x j from tsum_nonneg (fun i => (exp_pos _).le))]
  rfl

lemma fnorm (b x : ℝ) (j : ℤ) : ‖F b x j‖ = g (π^2/b) 0 j := by
  rw [F, Complex.norm_exp,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im]
  simp [g]

lemma bounds {b : ℝ} (hb : 0 < b) (x : ℝ) :
    2-G (π^2/b) 0 ≤ C b*G b x ∧ C b*G b x ≤ G (π^2/b) 0 := by
  have hs : Summable (F b x) := by
    apply Summable.of_norm
    simp_rw [fnorm]
    exact sg (by positivity) 0
  have h := s_bounds hs (by simp [F])
  simp_rw [fnorm,fourier hb] at h
  exact h

lemma peak0 {b : ℝ} (hb : 0 < b) : C b*G b 0 = G (π^2/b) 0 := by
  have h (j : ℤ) : F b 0 j = (g (π^2/b) 0 j:ℂ) := by
    simp [F,g,Complex.ofReal_exp]
  rw [←fourier hb]
  simp_rw [h]
  rw [← Complex.ofReal_tsum,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (tsum_nonneg (fun i => (exp_pos _).le))

lemma compareG {b c u : ℝ} (hb : 0 < b) (hu : 0 < u)
    (hc : (∃ i : ℤ, c=i) ∨ 4*u+3 ≤ exp (π^2/b)) (x : ℝ) :
    G b x ≤ exp (1/u)*G b c := by
  have hp : 0 < C b := by
    apply norm_pos_iff.mpr
    refine div_ne_zero one_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl ?_))
    exact_mod_cast (show π/b ≠ 0 by positivity)
  have h0 : 0 ≤ G b c := tsum_nonneg fun i => (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp (1/u)) h0)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm (C b)]
  apply (bounds hb x).2.trans
  rcases hc with ⟨i,rfl⟩|he
  · have eq : G b i=G b 0 := by
      unfold G
      rw [← (Equiv.subRight i).tsum_eq (g b 0)]
      exact tsum_congr fun j => by simp [g]
    rw [eq,peak0 hb]
    exact le_mul_of_one_le_left (tsum_nonneg fun j => (exp_pos _).le)
      (by linarith [show 0 < 1/u by positivity])
  have e : 0 < exp (π^2/b)-1 := by linarith
  have h := upperG (by positivity : 0 < π^2/b)
  have k : (2*u+1)*(G (π^2/b) 0-1) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h)
      (show 0 ≤ 2*u+1 by positivity)).trans
    rw [←mul_div_assoc,div_le_iff₀ e]
    linarith
  have w := (bounds hb c).1
  field_simp
  linarith only [k,w,mul_le_mul_of_nonneg_left w hu.le]

lemma tilted {b : ℝ} (hb : 0 < b) (c z : ℝ) :
    HasSum (fun j : ℤ => g b c j * exp (z*((j:ℝ)-c)))
      (exp (z^2/(4*b))*G b (c+z/(2*b))) := by
  apply ((sg hb (c+z/(2*b))).hasSum.mul_left (exp (z^2/(4*b)))).congr_fun
  intro j
  unfold g
  rw [← exp_add,← exp_add]
  congr 1
  field_simp
  ring

lemma cosh_sum {b c u : ℝ} (hb : 0 < b) (hu : 0 < u)
    (hc : (∃ i : ℤ, c=i) ∨ 4*u+3 ≤ exp (π^2/b)) (z : ℝ) :
    ∃ w : ℝ, HasSum (fun j : ℤ => g b c j * cosh (z*((j:ℝ)-c))) w ∧
      w ≤ exp (z^2/(4*b)+1/u)*G b c := by
  have h := ((tilted hb c z).add (tilted hb c (-z))).div_const 2
  refine ⟨_,h.congr_fun ?_,?_⟩
  · intro j
    rw [cosh_eq]
    simp only [neg_mul]; ring
  · rw [exp_add,neg_sq,mul_assoc]
    have aux (x : ℝ) := mul_le_mul_of_nonneg_left (compareG hb hu hc x) (exp_pos (z^2/(4*b))).le
    linarith only [aux (c+z/(2*b)),aux (c+ -z/(2*b))]

end
end GPTheta


namespace GPTheta
open Real Finset GPPeak
noncomputable section

lemma double_factorial (l i : ℕ) :
    l.descFactorial (2*i) ≤ (l*(l-1))^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ',← mul_assoc]
    apply Nat.mul_le_mul _ ih
    rw [mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)

lemma even_sum (f : ℕ → ℝ) (h : ∀ i : ℕ, Odd i → f i=0) (l : ℕ) :
    ∑ i ∈ range (l+1), f i = ∑ i ∈ range (l/2+1), f (2*i) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,ih]
    rcases Nat.even_or_odd (l+1) with ⟨k,hk⟩|ho
    · rw [show (l+1)/2=l/2+1 by omega,sum_range_succ _ (l/2+1),show 2*(l/2+1)=l+1 by omega]
    · rw [h _ ho,add_zero,show (l+1)/2=l/2 by obtain ⟨k,hk⟩ := ho; omega]

lemma tilt {l : ℕ} (hl : 1 ≤ l) {q : ℝ} (hq : q^2=(l:ℝ)*(l-1:ℝ)) (t : ℝ) :
    ((1+t)^l+(1-t)^l)/2 ≤ cosh (q*t) := by
  rw [add_comm (1:ℝ),sub_eq_add_neg,add_comm (1:ℝ),add_pow,add_pow,←sum_add_distrib,
    sum_div]
  refine le_trans ((even_sum _ ?_ _).le) ?_
  · intro i hi
    rw [hi.neg_pow]
    ring
  apply le_trans _ (sum_le_hasSum (range (l/2+1))
    (fun i _ => by rw [pow_mul]; positivity) (hasSum_cosh (q*t)))
  refine sum_le_sum fun i _ => ?_
  rw [show (-t)^(2*i)=t^(2*i) by rw [pow_mul,pow_mul,neg_sq]]
  have h := double_factorial l i
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have hh := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast [Nat.cast_sub hl] at hh
  rw [← hq,←pow_mul] at hh
  rw [le_div_iff₀ (by positivity),mul_pow]
  simp only [one_pow]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ t^(2*i) by rw [pow_mul]; positivity)]

lemma exp_step {x y : ℝ} (hy : 0 < y) (hx : y ≤ x) :
    exp (2*(x-y)/(x+y)) ≤ x/y := by
  have xp : 0 < x := by linarith
  have h := le_log_one_add_of_nonneg (div_nonneg (sub_nonneg.mpr hx) hy.le)
  rw [show 1+(x-y)/y=x/y by field_simp; ring] at h
  rw [← le_log_iff_exp_le (by positivity)]
  refine le_trans ?_ h
  have hz : 0 ≤ (x-y)/y := div_nonneg (sub_nonneg.mpr hx) hy.le
  apply le_of_eq
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

private def u (n i : ℕ) := (i:ℝ)-n/2
private def b (n l : ℕ) := 2*(l:ℝ)/(n+1)
private def W (n l i : ℕ) := (n.choose i:ℝ)^l
private def L (n i : ℕ) := (n.choose i:ℝ)*exp (2/((n:ℝ)+1)*(u n i)^2)

lemma L_down {n i : ℕ} (hi : n ≤ 2*i+1) (hn : i < n) :
    L n (i+1) ≤ L n i := by
  have h0 : 0 < (n:ℝ)-i := sub_pos.mpr (by exact_mod_cast hn)
  have h1 : (n:ℝ) ≤ 2*i+1 := by exact_mod_cast hi
  have h := exp_step h0 (show (n:ℝ)-i ≤ i+1 by linarith)
  rw [show (i:ℝ)+1+((n:ℝ)-i)=n+1 by ring,
    show 2*((i:ℝ)+1-(n-i:ℝ))/((n:ℝ)+1)=
      2/((n:ℝ)+1)*(u n (i+1))^2-2/((n:ℝ)+1)*(u n i)^2 by
        unfold u; push_cast; ring,exp_sub] at h
  rw [div_le_div_iff₀ (exp_pos _) h0] at h
  have e := congrArg (fun k : ℕ => (k:ℝ)) (Nat.choose_succ_right_eq n i)
  push_cast [Nat.cast_sub hn.le] at e
  unfold L
  apply le_of_mul_le_mul_right _ h0
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ n.choose (i+1))).trans_eq ?_
  rw [←mul_assoc,e]; ring

lemma L_symm {n i : ℕ} (h : i ≤ n) :
    L n (max i (n-i))=L n i ∧ u n (max i (n-i))=|u n i| := by
  have ha : (i:ℝ) ≤ n := by exact_mod_cast h
  rcases le_total i (n-i) with hi|hi
  · have e : 2*(i:ℝ) ≤ n := by exact_mod_cast (show 2*i ≤ n by omega)
    rw [max_eq_right hi]
    have he : u n (n-i)= -u n i := by unfold u; rw [Nat.cast_sub h]; ring
    constructor
    · unfold L; rw [Nat.choose_symm h,he,neg_sq]
    · rw [he,abs_of_nonpos (by unfold u; linarith)]
  · have e : (n:ℝ) ≤ 2*i := by exact_mod_cast (show n ≤ 2*i by omega)
    rw [max_eq_left hi]
    exact ⟨rfl,(abs_of_nonneg (show 0 ≤ u n i by unfold u; linarith)).symm⟩

lemma Likelihood {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : |u n i| ≤ |u n j|) :
    L n j ≤ L n i := by
  obtain ⟨fi,ei⟩ := L_symm hi
  obtain ⟨fj,ej⟩ := L_symm hj
  rw [←fi,←fj]
  rw [←ei,←ej] at h
  unfold u at h
  have hh : max i (n-i) ≤ max j (n-j) := by exact_mod_cast (sub_le_sub_iff_right _).mp h
  have aux {k m : ℕ} (h1 : k ≤ m) (hk : n ≤ 2*k+1) (hm : m ≤ n) : L n m ≤ L n k := by
    induction m,h1 using Nat.le_induction with
    | base => exact le_rfl
    | succ m he ih => exact (L_down (by omega) (by omega)).trans (ih (by omega))
  exact aux hh (by omega) (by omega)

lemma ratio (n l i : ℕ) :
    W n l i / g (b n l) (n/2:ℝ) i = (L n i)^l := by
  simp only [g,W,L,b,u,Int.cast_natCast,mul_pow,div_eq_mul_inv,← exp_neg,← exp_nat_mul]
  congr 2
  ring

lemma pair {n i j : ℕ} (l : ℕ) (z : ℝ) (hi : i ≤ n) (hj : j ≤ n)
    (h : |u n i| ≤ |u n j|) :
    0 ≤ (W n l i*g (b n l) (n/2:ℝ) j-W n l j*g (b n l) (n/2:ℝ) i) *
      (cosh (z*u n j)-cosh (z*u n i)) := by
  apply mul_nonneg
  · rw [sub_nonneg,← div_le_div_iff₀ (by unfold g; positivity) (by unfold g; positivity),ratio,ratio]
    exact pow_le_pow_left₀ (by unfold L; positivity) (Likelihood hi hj h) l
  · rw [sub_nonneg,cosh_le_cosh,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma compare_finite (S : Finset ℕ) (w g f : ℕ → ℝ)
    (h : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ (w i*g j-w j*g i)*(f j-f i)) :
    0 ≤ ∑ j ∈ S, g j*(f j*(∑ i ∈ S, w i) - ∑ i ∈ S, w i*f i) := by
  let A (i j : ℕ) := w i*g j*(f j-f i)
  have e : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (A i j+A j i) := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    unfold A
    linarith only [h i hi j hj]
  simp only [sum_add_distrib] at e
  rw [sum_comm (f:=A)] at e
  have hh : 0 ≤ ∑ j ∈ S, ∑ i ∈ S, A i j := by linarith
  refine hh.trans_eq (sum_congr rfl fun j _ => ?_)
  rw [mul_sub,mul_sum,mul_sum,mul_sum]
  rw [←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold A; ring

lemma dominate (n l : ℕ) (z : ℝ) {U : ℝ} (hl : 0 < l) (hu : 0 < U)
    (hc : (∃ i : ℤ, (n:ℝ)/2=i) ∨ 4*U+3 ≤ exp (π^2/b n l)) :
    ∑ i ∈ range (n+1), W n l i*cosh (z*u n i) ≤
      exp (z^2/(4*b n l)+1/U)*∑ i ∈ range (n+1), W n l i := by
  let c := (n:ℝ)/2
  let a := b n l
  let S := range (n+1)
  let w := W n l
  let f (i : ℤ) := cosh (z*((i:ℝ)-c))
  let V := ∑ i ∈ S, w i
  let Z := ∑ i ∈ S, w i*f i
  have ha : 0 < a := by unfold a b; positivity
  obtain ⟨v,tv,hv⟩ := cosh_sum ha hu hc z
  have ht := (tv.mul_right V).sub ((sg ha c).hasSum.mul_right Z)
  have h0 : 0 ≤ V := sum_nonneg (fun i _ => by unfold w W; positivity)
  have hG : 0 < G a c := (sg ha c).tsum_pos (fun j => (exp_pos _).le) 0 (exp_pos _)
  have hvz : 0 ≤ v*V-G a c*Z := by
    apply le_trans _ (sum_le_hasSum (S.image ((↑) : ℕ → ℤ)) _ ht)
    · rw [sum_image Nat.cast_injective.injOn]
      have he : ∀ i ∈ S, ∀ j ∈ S,
          0 ≤ (w i*g a c j-w j*g a c i)*(f j-f i) := by
        intro i hi j hj
        have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
        have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
        simp only [f,Int.cast_natCast]
        rcases le_total |u n i| |u n j| with h|h
        · exact pair l z hi' hj' h
        · rw [← neg_sub (w j*g a c i),← neg_sub (cosh (z*((i:ℝ)-c))),neg_mul_neg]
          exact pair l z hj' hi' h
      refine (compare_finite S w (fun i => g a c i) (fun i => f i) he).trans_eq ?_
      apply sum_congr rfl
      intro j _
      change g a c j*(f j*V-Z)=g a c j*f j*V-g a c j*Z
      ring
    · intro j hj
      have alt : j<0 ∨ (n:ℤ)<j := by
        by_contra! h
        exact hj (mem_image.mpr ⟨j.toNat,mem_range.mpr (by omega),by omega⟩)
      have hcc : c ≤ |(j:ℝ)-c| := by
        unfold c
        rw [le_abs]
        rcases alt with h|h
        · right; linarith only [show (j:ℝ) < 0 by exact_mod_cast h]
        · left; linarith only [show (n:ℝ) < j by exact_mod_cast h]
      have fj : Z ≤ f j * V := by
        unfold Z V
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        have h1 : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
        rw [mul_comm (f j)]
        apply mul_le_mul_of_nonneg_left _ (by unfold w W; positivity)
        simp only [f,cosh_le_cosh,abs_mul,Int.cast_natCast]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine le_trans ?_ hcc
        rw [abs_le]
        unfold c
        constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
      change 0 ≤ g a c j*f j*V-g a c j*Z
      rw [mul_assoc,←mul_sub]
      exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr fj)
  change Z ≤ exp (z^2/(4*a)+1/U)*V
  apply le_of_mul_le_mul_left _ hG
  linarith only [hvz,mul_le_mul_of_nonneg_right hv h0]

lemma tilt_sum (r l : ℕ) (hl : 0 < l) {q : ℝ} (hq : q^2=(l:ℝ)*(l-1:ℝ)) :
    2^l*R r l 1 r ≤ ∑ i ∈ range (r+2), W (r+1) l i *
      cosh ((2*q/((r:ℝ)+1))*u (r+1) i) := by
  let x (i : ℕ) := 2/((r:ℝ)+1)*u (r+1) i
  have h0 (i : ℕ) (hi : i ∈ range (r+2)) :
      W (r+1) l i*(1-x i)^l=2^l*(r.choose i:ℝ)^l := by
    have hi' : i ≤ r+1 := Nat.le_of_lt_succ (mem_range.mp hi)
    have h := congrArg (fun k : ℕ => (k:ℝ)) (Nat.choose_mul_succ_eq r i)
    push_cast [Nat.cast_sub hi'] at h
    unfold W x u
    rw [←mul_pow,←mul_pow,Nat.cast_succ]
    congr 1
    field_simp
    linarith only [h]
  have h1 : ∑ i ∈ range (r+2), W (r+1) l i*(1-x i)^l = 2^l*R r l 1 r := by
    rw [sum_congr rfl h0,← mul_sum,sum_range_succ]
    simp [R,B,zero_pow hl.ne']
  have h2 : ∑ i ∈ range (r+2), W (r+1) l i*(1+x i)^l = 2^l*R r l 1 r := by
    rw [← h1,← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r+1 := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [show r+2-1-i=r+1-i by omega]
    have hx : x (r+1-i)= -x i := by unfold x u; rw [Nat.cast_sub hi']; push_cast; ring
    unfold W
    rw [hx,Nat.choose_symm hi',← sub_eq_add_neg]
  have H : (∑ i ∈ range (r+2), W (r+1) l i*((1+x i)^l+(1-x i)^l)/2) = 2^l*R r l 1 r := by
    simp only [← sum_div, mul_add, sum_add_distrib,h1,h2,add_self_div_two]
  rw [←H]
  refine sum_le_sum fun i _ => ?_
  rw [mul_div_assoc, show 2*q/((r:ℝ)+1)*u (r+1) i=q*x i by unfold x; ring]
  exact mul_le_mul_of_nonneg_left (tilt hl hq _) (by unfold W; positivity)

end
end GPTheta


namespace GPTheta
open Real Finset GPPeak OMA.S_arxiv_2604_14639

lemma spare {t : ℝ} (ht : 15/8 ≤ t) {l : ℕ} (hl : 12 ≤ l) :
    (l:ℝ)*(8/5)*64 ≤ t^l := by
  have h : (l:ℝ)*(8/5)*64 ≤ (15/8)^l := by
    induction l,hl using Nat.le_induction with
    | base => norm_num
    | succ i hi ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith only [ih,show (12:ℝ) ≤ i by exact_mod_cast hi]
  exact h.trans (pow_le_pow_left₀ (by norm_num) ht _)

lemma round_gap {n p U : ℝ} (hn : 8 ≤ n) (hp : 0 ≤ p)
    (h : (p ≤ n ∧ U=16*n) ∨ (4*p ≤ 5*n ∧ U=64*n)) :
    (p-1)*(n+1)/(2*n^2)+1/U+1/(64*n) ≤ p*(2/(4*n-1)) := by
  have h0 : 0 < n := by linarith
  have h1 : 0 < 4*n-1 := by linarith
  have k : (4*n+1)/(8*n^2) ≤ 2/(4*n-1) := by
    rw [div_le_div_iff₀ (by positivity) h1]; nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_left k hp)
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩ <;> field_simp <;> linarith

lemma scale {n t U : ℝ} {l : ℕ} (hn : 8 ≤ n) (hl : 12 ≤ l)
    (ht : t*n=2*n-1) (h : ((l:ℝ) ≤ n ∧ U=16*n) ∨ (4*(l:ℝ) ≤ 5*n ∧ U=64*n)) :
    (t^l+l*(8/5)/n)*exp (((l:ℝ)-1)*(n+1)/(2*n^2)+1/U) ≤ 2^l := by
  have nn : 0 < n := by linarith
  have h0 : 15/8 ≤ t := by apply le_of_mul_le_mul_right _ nn; linarith only [ht,hn]
  have tp : 0 < t := by linarith
  have hh : t*exp (2/(4*n-1)) ≤ 2 := by
    have hb := exp_step (show 0 < 2*n-1 by linarith) (by linarith : 2*n-1 ≤ 2*n)
    rw [show 2*(2*n-(2*n-1))/(2*n+(2*n-1))=2/(4*n-1) by ring] at hb
    apply (mul_le_mul_of_nonneg_left hb tp.le).trans
    rw [←mul_div_assoc,div_le_iff₀ (by linarith)]
    linarith only [ht]
  have hN : t^l+l*(8/5)/n ≤ t^l*exp (1/(64*n)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (pow_pos tp l).le)
    field_simp
    linarith only [spare h0 hl]
  apply (mul_le_mul_of_nonneg_right hN (exp_pos _).le).trans
  have hg := round_gap hn (Nat.cast_nonneg l) h
  have h' := pow_le_pow_left₀ (by positivity : 0 ≤ t*exp (2/(4*n-1))) hh l
  rw [mul_pow,←exp_nat_mul] at h'
  rw [mul_assoc,←exp_add]
  apply le_trans _ h'
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hg])) (pow_pos tp l).le

lemma lattice {n l : ℕ} (hl : 0 < l)
    (h : (64*n+3)^l ≤ 2^(7*(n+1))) :
    4*(16*(n:ℝ))+3 ≤ exp (π^2/b n l) := by
  have h1 : 7*log 2 ≤ π^2/2 := by
    linarith only [log_two_lt_d9,pow_le_pow_left₀ (by norm_num) pi_gt_d2.le 2]
  have hh : (4*(16*(n:ℝ))+3)^l ≤ (2:ℝ)^(7*(n+1)) := by
    rw [show 4*(16*(n:ℝ))=64*n by ring]
    exact_mod_cast h
  apply le_of_pow_le_pow_left₀ hl.ne' (exp_pos _).le
  refine hh.trans ?_
  rw [← exp_nat_mul,← Real.exp_log (by norm_num : (0:ℝ) < 2),← exp_nat_mul,exp_le_exp]
  unfold b
  push_cast
  field_simp
  linarith only [h1]

lemma comparison {r l : ℕ} (hr : 40 ≤ r) (hl : 12 ≤ l) (U : ℝ)
    (hu : 0 < U) (hc : (∃ i : ℤ, ((r:ℝ)+1)/2=i) ∨ 4*U+3 ≤ exp (π^2/b (r+1) l))
    (h : ((l:ℝ) ≤ r+1 ∧ U=16*((r:ℝ)+1)) ∨
      (4*(l:ℝ) ≤ 5*((r:ℝ)+1) ∧ U=64*((r:ℝ)+1))) :
    x (3*r+1) l 1 (r+1) < x (3*r+1) l 1 r := by
  let n := (r:ℝ)+1
  let t := (2*n-1)/n
  let q := √((l:ℝ)*(l-1:ℝ))
  have hL : 12 ≤ (l:ℝ) := by exact_mod_cast hl
  have hn : 8 ≤ n := by unfold n; linarith [show (40:ℝ) ≤ r by exact_mod_cast hr]
  have hn0 : 0 < n := by linarith
  have et : t*n=2*n-1 := div_mul_cancel₀ _ hn0.ne'
  have ee : t*n=1*(↑(3*r+1)-r:ℝ) := by rw [et]; unfold n; push_cast; ring
  have hh : t*n=(1+1)*n-(1+1)/2 := by linarith only [et]
  have hN := mid_prefix le_rfl (by omega : r<3*r+1) (by omega : 4 ≤ l) ee hh (Or.inl rfl)
  rw [if_pos rfl] at hN
  have hl0 : 0 < l := by omega
  have eq : q^2=(l:ℝ)*(l-1:ℝ) := Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))
  have d := (tilt_sum r l hl0 eq).trans (dominate (r+1) l (2*q/n) hl0 hu (by
    rw [Nat.cast_succ]; exact hc))
  have ep : (2*q/n)^2/(4*b (r+1) l)=((l:ℝ)-1)*(n+1)/(2*n^2) := by
    unfold b; rw [Nat.cast_succ]
    have h0 : 0 < (l:ℝ) := by positivity
    rw [div_pow,mul_pow,eq]
    unfold n
    field_simp
    ring
  rw [ep] at d
  let E := exp (((l:ℝ)-1)*(n+1)/(2*n^2)+1/U)
  have d' : 2^l*R r l 1 r ≤ E * R (r+1) l 1 (r+1) := by
    simpa only [R,B,one_pow,mul_one,W,E] using d
  apply compare_dn one_pos hN
  apply le_of_mul_le_mul_left _ (show 0 < E from exp_pos _)
  linarith only [mul_le_mul_of_nonneg_right (scale hn hl et h) (rp r l r one_pos).le,
    show 2^l*R r l 1 r ≤ exp (((l:ℝ)-1)*(n+1)/(2*n^2)+1/U) * R (r+1) l 1 (r+1) from d']

lemma log_window {r l : ℕ} (hr : 40 ≤ r) (hl : 12 ≤ l)
    (tie : x (3*r+1) l 1 r=x (3*r+1) l 1 (r+1)) :
    2^(7*(r+2)) < (64*(r+1)+3)^l := by
  by_contra! h
  have hlr : l ≤ r+1 := by
    have ht := Nat.pow_le_pow_left (show 2^10 ≤ 64*(r+1)+3 by omega) l
    rw [←pow_mul] at ht
    have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (ht.trans h)
    omega
  have hl' : (l:ℝ) ≤ r+1 := by exact_mod_cast hlr
  have hh := lattice (n:=r+1) (by omega : 0 < l) h
  rw [Nat.cast_succ] at hh
  exact (comparison hr hl _ (by positivity : (0:ℝ) < 16*((r:ℝ)+1))
    (Or.inr hh) (Or.inl ⟨hl',rfl⟩)).ne' tie

end GPTheta


namespace GPTheta
open GPPeak OMA.S_arxiv_2604_14639 Real Finset

-- Away from the Gaussian regime it suffices to retain three terms.
lemma high_odd_cap {k l : ℕ} (hk : 0 < k) (hl : 5*(k+1) ≤ 2*l) :
    R (2*k+1) l 1 (2*k+1) ≤ 2*(56/55)*B (2*k+1) 1 k^l := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have e : exp (2/((k:ℝ)+1)) ≤ ((k:ℝ)+2)/k := by
    have e := exp_step hk' (by linarith : (k:ℝ) ≤ k+2)
    rwa [show 2*((k:ℝ)+2-k)/(k+2+k) = 2/((k:ℝ)+1) by field_simp; ring] at e
  have h5 : 56 ≤ exp (5:ℝ) := by
    rw [show (5:ℝ) = ↑(5:ℕ)*1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num : (56:ℝ) ≤ 2.7^5)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
  have he : (56:ℝ) ≤ (((k:ℝ)+2)/k)^l := by
    refine h5.trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) e _))
    rw [←exp_nat_mul,exp_le_exp,←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [show 5*((k:ℝ)+1) ≤ 2*l by exact_mod_cast hl]
  have aux : ((k:ℝ)/(k+2))^l ≤ 1/56 := by
    rw [←inv_div,inv_pow]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 56) he
  have h := prefix_cap (by omega : k ≤ 2*k+1) (by positivity : (0:ℝ) ≤ k/(k+2:ℝ))
    (by push_cast; field_simp; linarith) aux
  have hh : R (2*k+1) l 1 (2*k+1) = 2*R (2*k+1) l 1 k := by
    rw [two_mul (R _ _ _ _)]
    unfold R
    rw [show 2*k+1+1=k+1+(k+1) by omega,sum_range_add]
    congr 1
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have ik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [B, one_pow, mul_one]
    rw [show k+1+(k+1-1-i)=2*k+1-i by omega,Nat.choose_symm (by omega)]
  rw [hh]; linarith only [h]

lemma three_mid (k l : ℕ) :
    B (2*k+2) 1 (k+1)^l+2*B (2*k+2) 1 k^l ≤ R (2*k+2) l 1 (2*k+2) := by
  let s : Finset ℕ := {k,k+1,k+2}
  have hs : s ⊆ range (2*k+2+1) := by
    intro i hi; simp [s] at hi; rw [mem_range]; omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun i => B (2*k+2) 1 i^l) hs
    (fun i _ _ => by unfold B; positivity))
  have e : B (2*k+2) 1 (k+2)=B (2*k+2) 1 k := by
    unfold B
    rw [← Nat.choose_symm (show k ≤ 2*k+2 by omega),show 2*k+2-k=k+2 by omega]
    simp
  simp [s,e]
  ring_nf
  linarith

lemma three_est {k l : ℕ} {t : ℝ} (hk : 0 < k)
    (ht : t*(2*(k:ℝ)+2) = 2*(2*k+2)-1) (ht0 : 0 < t) :
    (1+2*((t/2)^l)^4)*(2*B (2*k+1) 1 k)^l ≤ R (2*k+2) l 1 (2*k+2) := by
  have e : B (2*k+2) 1 (k+1) = 2*B (2*k+1) 1 k := by
    simp only [B, one_pow, mul_one]
    rw [Nat.choose_succ_succ',Nat.cast_add]
    rw [show (2*k+1).choose (k+1) = (2*k+1).choose k by
      rw [← Nat.choose_symm (by omega : k ≤ 2*k+1),show 2*k+1-k=k+1 by omega]]
    ring
  have e' : (t/2)^4 * (2*B (2*k+1) 1 k) ≤ B (2*k+2) 1 k := by
    have hc := center_ratio (2*k+1) k (by omega)
    push_cast at hc
    have gap : (t/2)^4*((k:ℝ)+2) ≤ k+1 := by
      rw [show t=(2*(2*(k:ℝ)+2)-1)/(2*k+2) from (eq_div_iff (by positivity)).mpr ht]
      field_simp
      nlinarith only [Nat.cast_nonneg (α:=ℝ) k,sq_nonneg (k:ℝ),show 0 ≤ (k:ℝ)^3 by positivity]
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)+2 by positivity)
    linarith only [hc,mul_le_mul_of_nonneg_right gap (bp one_pos (show k ≤ 2*k+1 by omega)).le]
  refine le_trans ?_ (three_mid k l)
  rw [e,add_mul,one_mul]
  have hx := pow_le_pow_left₀ (show 0 ≤ (t/2)^4 * (2*B (2*k+1) 1 k) by unfold B; positivity) e' l
  rw [mul_pow,←pow_mul,mul_comm 4 l,pow_mul] at hx
  linarith only [hx]

lemma high_gap {n t : ℝ} {l : ℕ} (hn : 0 < n) (ht : t*n=2*n-1) (ht0 : 0 < t)
    (hl : 5*n ≤ 4*l) :
    2*(56/55)^2*(t/2)^l < 1+2*((t/2)^l)^4 := by
  have h0 : 20/11 ≤ exp (5/8) := by
    apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (exp_pos _).le
    rw [←exp_nat_mul,show ↑(8:ℕ)*(5/8:ℝ)=↑(5:ℕ)*1 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (20/11:ℝ)^8 ≤ 2.7^5)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
  have h : (t/2)^l ≤ 11/20 := by
    have ht' : t/2 ≤ exp (-(1/(2*n))) := by
      apply le_trans _ (add_one_le_exp _)
      field_simp; linarith only [ht]
    apply (pow_le_pow_left₀ (by positivity) ht' l).trans
    rw [←exp_nat_mul,mul_neg,exp_neg,inv_le_comm₀ (by positivity) (by norm_num)]
    refine le_trans (by norm_num : (11/20:ℝ)⁻¹ ≤ 20/11) (le_trans h0 ?_)
    rw [exp_le_exp,←mul_div_assoc,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hl]
  let y := (t/2)^l
  linarith only [h,sq_nonneg (y^2-(11/20)^2),sq_nonneg (y-11/20)]

lemma high_odd {k l : ℕ} (hk : 0 < k) (hl : 5*(2*k+2) ≤ 4*l) (hl' : 8 ≤ l) :
    x (3*(2*k+1)+1) l 1 (2*k+2) < x (3*(2*k+1)+1) l 1 (2*k+1) := by
  let m := 3*(2*k+1)+1
  let n := 2*(k:ℝ)+2
  let t := (2*n-1)/n
  have hn : 0 < n := by unfold n; positivity
  have et : t*n=2*n-1 := div_mul_cancel₀ _ hn.ne'
  have ht : 0 < t := pos_of_mul_pos_left (by rw [et]; unfold n; linarith [Nat.cast_nonneg (α:=ℝ) k] : 0 < t*n) hn.le
  have hg := high_gap hn et ht (show 5*n ≤ 4*l by unfold n; exact_mod_cast hl)
  have eq : t*B m 1 (2*k+1) = B m 1 (2*k+2) := by
    have hp := tail_ratio (2*k+1)
    push_cast at hp
    apply mul_right_cancel₀ hn.ne'
    rw [mul_comm t,mul_assoc,et]
    unfold n m
    linarith only [hp]
  have hnum : R m l 1 (2*k+2) ≤ 56/55 * (t*B m 1 (2*k+1))^l := by
    rw [eq]
    refine prefix_cap (by unfold m; omega) (by norm_num : (0:ℝ) ≤ 3/5) ?_ ?_
    · unfold m; push_cast; linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
    · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl').trans (by norm_num)
  have hden := high_odd_cap hk (by omega : 5*(k+1) ≤ 2*l)
  have hodd := mul_le_mul hnum hden (rp _ _ _ one_pos).le (by unfold B; positivity)
  have hr : B m 1 (2*k+1)^l ≤ R m l 1 (2*k+1) :=
    single_le_sum (f:=fun i => B m 1 i ^ l) (fun i _ => by unfold B; positivity) (by simp)
  have heven := mul_le_mul hr (three_est hk et ht (l:=l)) (by unfold B; positivity) (rp _ _ _ one_pos).le
  change R m l 1 (2*k+2)/R (2*k+2) l 1 (2*k+2) <
    R m l 1 (2*k+1)/R (2*k+1) l 1 (2*k+1)
  rw [div_lt_div_iff₀ (rp _ _ _ one_pos) (rp _ _ _ one_pos)]
  refine lt_of_le_of_lt hodd (lt_of_lt_of_le ?_ heven)
  have f := mul_lt_mul_of_pos_right hg
    (show 0 < B m 1 (2*k+1)^l * (2*B (2*k+1) 1 k)^l from
      mul_pos (pow_pos (bp one_pos (by unfold m; omega)) _)
        (pow_pos (mul_pos two_pos (bp one_pos (by omega))) _))
  simp only [div_pow t, mul_pow] at f ⊢
  rw [show 2*(56/55:ℝ)^2*(t^l/2^l)*(B m 1 (2*k+1)^l*(2^l*B (2*k+1) 1 k^l)) =
        2*(56/55:ℝ)^2*t^l*B m 1 (2*k+1)^l*B (2*k+1) 1 k^l by field_simp] at f
  linarith only [f]

theorem r_even {r l : ℕ} (hr : 40 ≤ r) (hl : 12 ≤ l)
    (tie : x (3*r+1) l 1 r=x (3*r+1) l 1 (r+1)) : Even r := by
  by_contra he
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp he
  by_cases hc : 4*l ≤ 5*(r+1)
  · have g := comparison hr hl _ (by positivity : (0:ℝ) < 64*((r:ℝ)+1))
      (Or.inl ⟨↑(k+1),by push_cast; rw [hk]; push_cast; ring⟩)
      (Or.inr ⟨by exact_mod_cast hc,rfl⟩)
    exact g.ne' tie
  · subst r
    exact (high_odd (k:=k) (l:=l) (by omega) (by omega) (by omega)).ne' tie

end GPTheta


namespace GPUnit
-- The finite interval is verified by the kernel, in short blocks.
private abbrev run (k l : ℕ) :=
  let d := ((List.range (k+1)).map fun i => (k.choose i)^l).sum
  let e := ((List.range (k+2)).map fun i => ((k+1).choose i)^l).sum
  0 < (((3*k+1).choose (k+1))^l * d) % (e-d)
private abbrev rows (j : ℕ) := ∀ i ∈ List.range 4, ∀ l ∈ List.range 82,
  2 ≤ 4*j+i → 4 ≤ l → l < 2*(4*j+i+2) → run (4*j+i) l
private lemma ub0 : rows 0 := by decide +kernel
private lemma ub1 : rows 1 := by decide +kernel
private lemma ub2 : rows 2 := by decide +kernel
private lemma ub3 : rows 3 := by decide +kernel
private lemma ub4 : rows 4 := by decide +kernel
private lemma ub5 : rows 5 := by decide +kernel
private lemma ub6 : rows 6 := by decide +kernel
private lemma ub7 : rows 7 := by decide +kernel
private lemma ub8 : rows 8 := by decide +kernel
private lemma ub9 : rows 9 := by decide +kernel

lemma initial {k l : ℕ} (hk : 2 ≤ k) (hk' : k < 40) (hl : 4 ≤ l) (hl' : l < 2*(k+2)) :
    let d := ∑ i ∈ Finset.range (k+1), k.choose i ^ l
    let e := ∑ i ∈ Finset.range (k+2), (k+1).choose i ^ l
    0 < (((3*k+1).choose (k+1))^l * d) % (e-d) := by
  have h (j : ℕ) (hj : j < 10) : rows j := by
    interval_cases j
    · exact ub0
    · exact ub1
    · exact ub2
    · exact ub3
    · exact ub4
    · exact ub5
    · exact ub6
    · exact ub7
    · exact ub8
    · exact ub9
  have hf := h (k/4) (by omega) (k%4) (List.mem_range.mpr (by omega)) l
    (List.mem_range.mpr (by omega)) (by omega) hl (by omega)
  rw [show 4*(k/4)+k%4=k by omega] at hf
  unfold run at hf
  simpa only [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] using hf

-- Only five even rows from 40 to 123 pass the first ternary test.
private abbrev testRow (r : ℕ) := r%2=0 →
    ((List.range (r+1)).map fun i => (3*r+1).choose i).sum ≡
      (3*r+1).choose (r+1) [MOD 3] →
    ∀ l ∈ List.range (2*(r+2)), 12 ≤ l → l%2=1 → run r l

private lemma late1 : ∀ r ∈ List.range 80, 40 ≤ r → testRow r := by decide +kernel
private lemma late2 : ∀ r ∈ List.range 124, 80 ≤ r → testRow r := by decide +kernel

lemma low_index {r l : ℕ} (hr : 40 ≤ r) (par : Even r) (hl12 : 12 ≤ l) (odd : Odd l)
    (hl : l < 2*(r+2))
    (h : (∑ i ∈ Finset.range (r+1), (3*r+1).choose i) ≡ (3*r+1).choose (r+1) [MOD 3])
    (dv : ((∑ i ∈ Finset.range (r+2), (r+1).choose i ^ l) -
      (∑ i ∈ Finset.range (r+1), r.choose i ^ l)) ∣
      ((3*r+1).choose (r+1))^l * (∑ i ∈ Finset.range (r+1), r.choose i ^ l)) : 124 ≤ r := by
  by_contra! hs
  have test : testRow r := by
    by_cases h80 : r < 80
    · exact late1 r (List.mem_range.mpr h80) hr
    exact late2 r (List.mem_range.mpr hs) (by omega)
  have g := test (Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp par))
    (by simpa only [← List.sum_toFinset _ List.nodup_range,List.toFinset_range] using h)
    l (List.mem_range.mpr hl) hl12 (Nat.odd_iff.mp odd)
  unfold run at g
  simp only [← List.sum_toFinset _ List.nodup_range,List.toFinset_range] at g
  exact (Nat.ne_of_gt g) (Nat.mod_eq_zero_of_dvd dv)

lemma low_exponent {r l : ℕ} (hr : 124 ≤ r)
    (h : 2^(7*(r+2)) < (64*(r+1)+3)^l) : 69 ≤ l := by
  have cap : (64*(r+1)+3)^68 ≤ 2^(7*(r+2)) := by
    clear h
    induction r,hr using Nat.le_induction with
    | base => decide +kernel
    | succ r hr ih =>
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 100^68 by positivity)
      calc
        _ = (100*(64*(r+1+1)+3))^68 := (mul_pow _ _ _).symm
        _ ≤ (101*(64*(r+1)+3))^68 := Nat.pow_le_pow_left (by omega) _
        _ = 101^68*(64*(r+1)+3)^68 := mul_pow _ _ _
        _ ≤ (100^68*2^7)*2^(7*(r+2)) := Nat.mul_le_mul (by decide) ih
        _ = _ := by rw [mul_assoc,←pow_add,show 7+7*(r+2)=7*(r+1+2) by omega]
  by_contra! hh
  exact h.not_ge ((Nat.pow_le_pow_right (by omega : 0 < 64*(r+1)+3) (by omega : l ≤ 68)).trans cap)

end GPUnit


namespace GPBits
open Finset

-- Dyadic block argument after @MonMothma1ABY, note 3201198.
-- Vandermonde provides the two successive powers of 2 needed in the
-- mixed difference, without dividing any even binomial coefficient.

lemma bump {h t a i : ℕ} (ha : 2^h ∣ a) (hi : 0 < i) (hit : i < 2^t) :
    2^(h+1-t) ∣ a.choose i := by
  by_cases hn : a.choose i=0
  · rw [hn]; exact dvd_zero _
  have ai : i ≤ a := le_of_not_gt (fun e => hn (Nat.choose_eq_zero_of_lt e))
  have hd : 2^h ∣ a.choose i*i := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left ha _
  have h₁ := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1)
    (mul_ne_zero hn hi.ne')).mp hd
  rw [padicValNat.mul hn hi.ne'] at h₁
  have h₂ : padicValNat 2 i < t := by
    by_contra! e
    exact hit.not_ge (Nat.le_of_dvd hi ((Nat.pow_dvd_iff_le_padicValNat (by decide) hi.ne').mpr e))
  exact (Nat.pow_dvd_iff_le_padicValNat (by decide) hn).mpr (by omega)

lemma slide {a i w : ℕ} (hi : 0 < i) (h : ∀ j, 0 < j → j < i → w ∣ a.choose j) (z : ℕ) :
    (a+z).choose i ≡ a.choose i+z.choose i [MOD w] := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Nat.add_choose_eq,Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => a.choose u * z.choose v),sum_range_succ,sum_range_succ']
  simp only [Nat.sub_self,Nat.choose_zero_right,one_mul,mul_one,Nat.sub_zero]
  rw [add_comm (a.choose _),add_assoc]
  apply Nat.add_modEq_right_iff.mpr
  apply dvd_sum
  intro j hj
  exact dvd_mul_of_dvd_left (h _ (by omega) (by have := mem_range.mp hj; omega)) _

lemma small {t a i : ℕ} (ha : 2^t ∣ a) (hi : i < 2^t) (z : ℕ) :
    (a+z).choose i ≡ z.choose i [MOD 2] := by
  rcases Nat.eq_zero_or_pos i with rfl|h
  · simp [Nat.ModEq]
  have g {j : ℕ} (h' : 0 < j) (l : j < 2^t) : 2 ∣ a.choose j := by
    simpa using bump ha h' l
  exact (slide h (fun _ hj j => g hj (j.trans hi)) z).trans
    (Nat.add_modEq_right_iff.mpr (g h hi))

lemma cut (m a i : ℕ) :
    m.choose (a+i)*(a+i).choose i=m.choose a*(m-a).choose i := by
  have h := Nat.choose_mul (n:=m) (Nat.le_add_right a i)
  rw [Nat.add_sub_cancel_left,← Nat.choose_symm (Nat.le_add_right a i),Nat.add_sub_cancel_left] at h
  exact h

lemma low {t x i : ℕ} (m : ℕ) (hx : 2^t ∣ x) (hi : i < 2^t) :
    m.choose (x+i) ≡ m.choose x*m.choose i [MOD 2] := by
  by_cases hm : x ≤ m
  · have f := (small hx hi i).mul_left (m.choose (x+i))
    rw [cut,Nat.choose_self,mul_one] at f
    have e := small hx hi (m-x)
    rw [Nat.add_sub_of_le hm] at e
    exact f.symm.trans (e.symm.mul_left _)
  rw [Nat.choose_eq_zero_of_lt (by omega : m < x+i),Nat.choose_eq_zero_of_lt (by omega : m < x)]
  simp [Nat.ModEq]

lemma mix_core {x y X Y a b c d M z : ℕ}
    (ef : X*a=x*b) (eg : Y*c=y*d)
    (ea : c ≡ z+a [MOD 2*M]) (eb : b ≡ z+d [MOD 2*M])
    (eh : M ∣ z) (eo : Odd (x*Y)) (eo' : Odd (x*y))
    (hw : (2*M).Coprime a) : x*Y ≡ y*X [MOD 2*M] := by
  have u : x*Y*(z+a) ≡ x*y*d [MOD 2*M] := calc
    _ ≡ x*Y*c [MOD 2*M] := ea.symm.mul_left _
    _ = _ := by rw [mul_assoc x,eg,mul_assoc]
  have v : y*X*a ≡ x*y*(z+d) [MOD 2*M] := calc
    _ = x*y*b := by rw [mul_assoc y,ef]; ring
    _ ≡ _ [MOD 2*M] := eb.mul_left _
  have w : 2*M ∣ (x*Y+x*y)*z := mul_dvd_mul ((even_iff_two_dvd.mp (eo.add_odd eo'))) eh
  rw [mul_add] at u v
  have e := u.trans (show x*y*d ≡ x*y*z+x*y*d+x*Y*z [MOD 2*M] by
    rw [show x*y*z+x*y*d+x*Y*z=x*y*d+(x*Y+x*y)*z by ring]
    exact Nat.left_modEq_add_iff.mpr w)
  apply Nat.ModEq.cancel_right_of_coprime hw
  rw [add_comm (x*Y*z)] at e
  exact Nat.ModEq.add_right_cancel' _ (e.trans (v.symm.add_right _))

lemma even_power {a b k l : ℕ} (h : a ≡ b [MOD 2^k]) (ha : Odd a) (hb : Odd b)
    (hl : Even l) : a^l ≡ b^l [MOD 2^(k+1)] := by
  obtain ⟨s,rfl⟩ := hl
  have h₂ : a^2 ≡ b^2 [MOD 2^(k+1)] := by
    have eq := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h)
    have ev : (2:ℤ) ∣ (b:ℤ)+a := by exact_mod_cast (even_iff_two_dvd.mp (hb.add_odd ha))
    apply Int.natCast_modEq_iff.mp
    rw [Int.modEq_iff_dvd,pow_succ,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow]
    rw [sq_sub_sq, mul_comm ((b:ℤ)+a)]
    rw [Nat.cast_pow] at eq
    exact mul_dvd_mul eq ev
  rw [←two_mul,pow_mul,pow_mul]
  exact h₂.pow _

lemma mixed {m l x t H : ℕ} (h : t < H) (hl : Even l) (hx : 2^(t+1) ∣ x)
    (h0 : Odd (m.choose x)) (h1 : Odd (m.choose (x+2^H)))
    (h2 : Odd (m.choose (x+2^H+2^t))) :
    (m.choose x)^l * (m.choose (x+2^H+2^t))^l ≡
      (m.choose (x+2^H))^l * (m.choose (x+2^t))^l [MOD 2^(H-t+2)] := by
  let T := 2^t
  let V := 2^H
  let M := 2^(H-t)
  have hV : 2^H ∣ V := dvd_refl _
  have ht : 0 < T := by unfold T; positivity
  have ht' : T < 2^(t+1) := by unfold T; rw [pow_succ]; omega
  have p : M ∣ V.choose T := by simpa [M] using bump hV ht ht'
  have step (k : ℕ) : (V+k).choose T ≡ V.choose T+k.choose T [MOD 2*M] := by
    refine slide ht (fun i hi hit => ?_) k
    rw [show 2*M=2^(H+1-t) by unfold M; rw [← pow_succ']; congr 1; omega]
    exact bump hV hi hit
  have hm : x+V ≤ m := le_of_not_gt (fun e => by rw [Nat.choose_eq_zero_of_lt e] at h1; simp at h1)
  have e := step (x+T)
  rw [show V+(x+T)=x+V+T by omega] at e
  have e' := step (m-(x+V))
  rw [show V+(m-(x+V))=m-x by omega] at e'
  have ho : Odd ((x+T).choose T) := by
    have g := small hx ht' T
    rw [Nat.choose_self] at g
    exact Nat.odd_iff.mpr g
  have hc : (2*M).Coprime ((x+T).choose T) := by
    rw [show 2*M=2^(H-t+1) by unfold M; rw [pow_succ']]
    exact (Nat.coprime_two_left.mpr ho).pow_left _
  have r := mix_core (cut m x T) (cut m (x+V) T) e e' p (h0.mul h2) (h0.mul h1) hc
  rw [show 2*M=2^(H-t+1) by unfold M; rw [pow_succ']] at r
  have o := r.of_dvd (dvd_pow_self 2 (by omega))
  have h3 := Nat.odd_iff.mpr (o.symm.trans (show _ ≡ 1 [MOD 2] from Nat.odd_iff.mp (h0.mul h2)))
  rw [←mul_pow,←mul_pow]
  exact even_power r (h0.mul h2) h3 hl

end GPBits


namespace GPBits
open Finset

private def row (m l x n : ℕ) := ∑ i ∈ range n, (m.choose (x+i))^l
private def d (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => d m t + (m.choose (2^t))%2

lemma dim (m t : ℕ) : d m t ≤ t := by
  induction t with
  | zero => simp [d]
  | succ t ih => rw [d]; omega

lemma split_row (m l x k n : ℕ) :
    row m l x (k+n) = row m l x k + row m l (x+k) n := by
  simp only [row,sum_range_add,add_assoc]

lemma bit {x t m : ℕ} (hx : 2^(t+1) ∣ x) (ho : Odd (m.choose x)) :
    m.choose (x+2^t)%2=m.choose (2^t)%2 := by
  have e : 2^t < (2:ℕ)^(t+1) := by rw [pow_succ]; omega
  have u := low m hx e
  exact u.trans (by simpa only [one_mul] using
    (show m.choose x ≡ 1 [MOD 2] from Nat.odd_iff.mp ho).mul_right (m.choose (2^t)))

lemma off {m t x l n : ℕ} (hx : 2^t ∣ x) (he : m.choose x%2=0) (hn : n ≤ 2^t) :
    row m l x n ≡ 0 [MOD 2^l] := by
  apply Nat.modEq_zero_iff_dvd.mpr
  refine dvd_sum fun i hi => pow_dvd_pow_of_dvd ?_ l
  have e := low m hx ((mem_range.mp hi).trans_le hn)
  unfold Nat.ModEq at e
  exact Nat.dvd_of_mod_eq_zero (e.trans (by rw [Nat.mul_mod,he,zero_mul,Nat.zero_mod]))

lemma scaled {x y z u v : ℕ} (h : x ≡ y [MOD 2^u]) (hz : 2^v ∣ z) :
    x*z ≡ y*z [MOD 2^(u+v)] := by
  obtain ⟨k,rfl⟩ := hz
  rw [←mul_assoc,←mul_assoc,pow_add]
  exact (h.mul_right' _).mul_right _

lemma patch {F G f g X Y M u v : ℕ} (hm : M=u+v)
    (h : f*Y ≡ g*X [MOD 2^M]) (k : F*g ≡ G*f [MOD 2^u])
    (hx : 2^v ∣ X) (ho : Odd f) :
    F*Y ≡ G*X [MOD 2^M] := by
  apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr ho).pow_left M)
  calc
    _ = F*(f*Y) := by ring
    _ ≡ F*(g*X) [MOD 2^M] := h.mul_left _
    _ ≡ G*f*X [MOD 2^M] := by rw [←mul_assoc,hm]; exact scaled k hx
    _ = _ := by ring

-- The high bit at H is compared uniformly on every aligned low block.
lemma across {m l H : ℕ} (hl : Even l) (hlH : H+2 ≤ l) (t : ℕ) (ht : t ≤ H)
    (hd : ∀ i < t, ∀ x : ℕ, 2^i ∣ x → Odd (m.choose x) → 2^(d m i) ∣ row m l x (2^i))
    {x : ℕ} (hx : 2^t ∣ x) (fx : Odd (m.choose x)) (fy : Odd (m.choose (x+2^H))) :
    (m.choose x)^l * row m l (x+2^H) (2^t) ≡
      (m.choose (x+2^H))^l * row m l x (2^t) [MOD 2^(H+2-t+d m t)] := by
  induction t generalizing x with
  | zero => simp [row,mul_comm,Nat.ModEq]
  | succ t ih =>
    have ih' {z : ℕ} := @ih (by omega) (fun i hi => hd i (by omega)) z
    have hx' := (pow_dvd_pow 2 (by omega : t ≤ t+1)).trans hx
    have hy := dvd_add hx (pow_dvd_pow 2 ht)
    have hy' := (pow_dvd_pow 2 (by omega : t ≤ t+1)).trans hy
    have hX := dvd_add hx' (dvd_refl (2^t))
    have hY := dvd_add hy' (dvd_refl (2^t))
    have hm : H+2-(t+1)+d m (t+1) ≤ H+2-t+d m t := by rw [d]; omega
    have h1 := (ih' hx' fx fy).of_dvd (pow_dvd_pow 2 hm)
    have bx := bit hx fx
    have by' := bit hy fy
    rw [pow_succ 2 t,mul_two,split_row,split_row,mul_add,mul_add]
    refine h1.add ?_
    rcases (show m.choose (2^t)%2=0 ∨ m.choose (2^t)%2=1 by omega) with b|b
    · have hM : H+2-(t+1)+d m (t+1) ≤ l := by have := dim m t; omega
      have u := (off (l:=l) hX (bx.trans b) le_rfl).of_dvd (pow_dvd_pow 2 hM)
      have v := (off (l:=l) hY (by'.trans b) le_rfl).of_dvd (pow_dvd_pow 2 hM)
      exact (v.mul_left _).trans (by simpa only [mul_zero] using (u.symm.mul_left ((m.choose (x+2^H))^l)))
    · have g := Nat.odd_iff.mpr (bx.trans b)
      have h := Nat.odd_iff.mpr (by'.trans b)
      have e := mixed ht hl hx fx fy h
      have k : x+2^H+2^t=x+2^t+2^H := by omega
      rw [k] at h
      have t' := (ih' hX g h).of_dvd (pow_dvd_pow 2 hm)
      rw [← k] at t'
      refine patch (v:=d m t) ?_ t' e (hd t (by omega) _ hX g) g.pow
      rw [d,b]; omega

lemma unit4 {x l : ℕ} (hx : Odd x) (hl : Even l) : x^l ≡ 1 [MOD 4] := by
  simpa using even_power (k:=1) (b:=1) (Nat.odd_iff.mp hx) hx (by decide) hl

lemma full {m l : ℕ} (hl : Even l) (t : ℕ) (ht : t+1 ≤ l)
    {x : ℕ} (hx : 2^t ∣ x) (ho : Odd (m.choose x)) :
    row m l x (2^t) ≡ 2^(d m t) [MOD 2^(d m t+1)] := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    cases t with
    | zero => simpa [row,d] using (unit4 ho hl).of_dvd (by decide : 2 ∣ 4)
    | succ t =>
      have hx' := (pow_dvd_pow 2 (by omega : t ≤ t+1)).trans hx
      have h := ih t (by omega) (by omega) hx' ho
      have hd (i : ℕ) (hi : i ≤ t) (y : ℕ) (hy : 2^i ∣ y) (o : Odd (m.choose y)) :
          2^(d m i) ∣ row m l y (2^i) :=
        ((ih i (by omega) (by omega) hy o).dvd_iff (pow_dvd_pow 2 (Nat.le_succ _))).mpr (dvd_refl _)
      have b := bit hx ho
      rw [pow_succ 2 t,mul_two,split_row,d]
      rcases (show m.choose (2^t)%2=0 ∨ m.choose (2^t)%2=1 by omega) with u|u
      · rw [u,add_zero]
        have g := off (l:=l) (dvd_add hx' (dvd_refl (2^t))) (b.trans u) le_rfl
        simpa only [add_zero] using h.add (g.of_dvd (pow_dvd_pow 2 (by have := dim m t; omega)))
      · rw [u]
        have fy := Nat.odd_iff.mpr (b.trans u)
        have r := across hl ht t le_rfl (fun i hi => hd i hi.le) hx' ho fy
        rw [show t+2-t+d m t=d m t+1+1 by omega] at r
        have e := scaled (u:=2) ((unit4 fy hl).trans (unit4 ho hl).symm) (hd t le_rfl x hx' ho)
        rw [show 2+d m t=d m t+1+1 by omega] at e
        have z := Nat.ModEq.cancel_left_of_coprime
          ((Nat.coprime_two_left.mpr (ho.pow : Odd ((m.choose x)^l))).pow_left _) (r.trans e)
        have p := h.mul_left' 2
        rw [←pow_succ',←pow_succ',two_mul] at p
        exact ((Nat.ModEq.refl _).add z).trans p

end GPBits


namespace GPBits
open Finset

lemma exact_val {P a : ℕ} (h : P ≡ 2^a [MOD 2^(a+1)]) :
    ∃ u : ℕ, P=2^a*u ∧ Odd u := by
  have hp := (h.dvd_iff (pow_dvd_pow 2 (Nat.le_succ _))).mpr (dvd_refl _)
  obtain ⟨u,hu⟩ := hp
  refine ⟨u,hu, Nat.odd_iff.mpr ?_⟩
  rw [hu,pow_succ] at h
  change u ≡ 1 [MOD 2]
  apply Nat.ModEq.mul_left_cancel' (by positivity : 2^a ≠ 0)
  simpa only [mul_one] using h

lemma not_next {P a : ℕ} (h : P ≡ 2^a [MOD 2^(a+1)]) : ¬ 2^(a+1) ∣ P := by
  intro he
  have d := (h.dvd_iff (dvd_refl _)).mp he
  have h' := Nat.le_of_dvd (by positivity) d
  rw [pow_succ] at h'
  have : 0 < (2:ℕ)^a := by positivity
  omega

lemma partial_block {m l : ℕ} (hl : Even l) (t : ℕ) (ht : t+1 ≤ l)
    {x n : ℕ} (hx : 2^t ∣ x) (ho : Odd (m.choose x)) (hn : 0 < n) (hm : n ≤ 2^t) :
    row m l x n ≡ row m l x (2^t) [MOD 2^l] ∨ ¬2^(d m t) ∣ row m l x n := by
  induction t generalizing x n with
  | zero => norm_num at hm; rw [show n=1 by omega]; left; rfl
  | succ t ih =>
    have hx' := (pow_dvd_pow 2 (by omega : t ≤ t+1)).trans hx
    have hy := dvd_add hx' (dvd_refl (2^t))
    have h1 := full hl t (by omega) hx' ho
    have dimle := dim m t
    have bit' := bit hx ho
    rw [pow_succ 2 t,mul_two] at hm ⊢
    rw [split_row,d]
    by_cases h : n ≤ 2^t
    · rcases ih (by omega) hx' ho hn h with g|g
      · rcases (show m.choose (2^t)%2=0 ∨ m.choose (2^t)%2=1 by omega) with b|b
        · left
          simpa only [add_zero] using g.add (off (l:=l) hy (bit'.trans b) le_rfl).symm
        · right
          rw [b]
          exact not_next ((g.of_dvd (pow_dvd_pow _ (by omega))).trans h1)
      · exact Or.inr (fun e => g ((pow_dvd_pow 2 (Nat.le_add_right _ _)).trans e))
    · have nk : n=2^t+(n-2^t) := by omega
      rw [nk,split_row]
      rcases (show m.choose (2^t)%2=0 ∨ m.choose (2^t)%2=1 by omega) with b|b
      · left
        exact ((off hy (bit'.trans b) (by omega)).trans (off hy (bit'.trans b) le_rfl).symm).add_left _
      rcases ih (by omega) hy (Nat.odd_iff.mpr (bit'.trans b)) (by omega : 0 < n-2^t)
        (by omega) with g|g
      · exact Or.inl (g.add_left _)
      right
      have hd := (h1.dvd_iff (pow_dvd_pow 2 (Nat.le_succ _))).mpr (dvd_refl _)
      exact fun e => g ((Nat.dvd_add_right hd).mp ((pow_dvd_pow 2 (Nat.le_add_right _ _)).trans e))

lemma nonzero {m l n : ℕ} (hl : Even l) (hlp : 0 < l) (hn : 0 < n) (hm : n ≤ 2^(l-1)) :
    ¬ 2^l ∣ ∑ i ∈ range n, (m.choose i)^l := by
  have ht : l-1+1 ≤ l := by omega
  have ho : Odd (m.choose 0) := by simp
  have hp := partial_block hl (l-1) ht (dvd_zero _) ho hn hm
  simp only [row,zero_add] at hp
  intro h
  have := dim m (l-1)
  rcases hp with hp|hp
  · have hh := full hl (l-1) ht (dvd_zero _) ho
    simp only [row,zero_add] at hh
    exact not_next hh ((pow_dvd_pow _ (by omega)).trans ((hp.dvd_iff (dvd_refl _)).mp h))
  · exact hp ((pow_dvd_pow _ (by omega)).trans h)

lemma Dval {m l : ℕ} (hl : Even l) (hlp : 0 < l) (hm : m < 2^(l-1)) :
    ∃ u : ℕ, ∑ i ∈ range (m+1), (m.choose i)^l=2^(d m (l-1))*u ∧ Odd u := by
  have h := full hl (l-1) (by omega) (dvd_zero _) (by simp : Odd (m.choose 0))
  have e : row m l 0 (2^(l-1)) = ∑ i ∈ range (m+1), (m.choose i)^l := by
    simp only [row,zero_add]
    symm
    refine sum_subset (range_mono hm) fun i hi hi' => ?_
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hi';omega),zero_pow hlp.ne']
  rw [e] at h
  exact exact_val h

-- An even row and the following row differ in the bottom bit only.
lemma low2 (k i : ℕ) (b : ℕ) (hb : b < 2) (c : ℕ) (hc : c < 2) :
    (2*k+b).choose (2*i+c) ≡ b.choose c*k.choose i [MOD 2] := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=2*k+b) (k:=2*i+c)
  rwa [show (2*k+b)%2=b by omega,show (2*k+b)/2=k by omega,
    show (2*i+c)%2=c by omega,show (2*i+c)/2=i by omega] at h

lemma dim_step (k t : ℕ) : d (2*k+1) (t+1) = d (2*k) (t+1)+1 := by
  induction t with
  | zero =>
    simp only [d,pow_zero,Nat.choose_one_right]
    omega
  | succ t ih =>
    have h : (2*k+1).choose (2^(t+1))%2=(2*k).choose (2^(t+1))%2 := by
      have h1 := low2 k (2^t) 1 (by decide) 0 (by decide)
      have h0 := low2 k (2^t) 0 (by decide) 0 (by decide)
      simp only [Nat.choose_zero_right,one_mul,add_zero] at h1 h0
      rw [pow_succ']
      exact h1.trans h0.symm
    change d (2*k+1) (t+1)+(2*k+1).choose (2^(t+1))%2 = d (2*k) (t+1)+(2*k).choose (2^(t+1))%2+1
    rw [ih,h]
    omega

end GPBits


namespace GPBits
open Finset OMA.S_arxiv_2604_14639

lemma pascal (n k : ℕ) :
    ∑ i ∈ range (k+1), (n+1).choose i ≡ n.choose k [MOD 2] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [sum_range_succ, Nat.choose_succ_succ]
    exact (ih.add_right _).trans (by unfold Nat.ModEq; simp only [Nat.succ_eq_add_one]; omega)

lemma parity_sum (k : ℕ) (hk : 0 < k) (hb : (3*k).choose k%2=1) :
    ∑ i ∈ range k, (3*k).choose i ≡ 1 [MOD 2] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have e := Nat.add_one_mul_choose_eq (3*k+2) k
  have f : 3*(3*k+2).choose k = (3*(k+1)).choose (k+1) := by
    apply Nat.mul_right_cancel (by omega : 0 < k+1)
    rw [show 3*(k+1)=3*k+2+1 by omega,←e]; ring
  rw [←f,Nat.mul_mod] at hb
  rw [show 3*(k+1)=3*k+2+1 by omega]
  exact (pascal _ _).trans (show (3*k+2).choose k ≡ 1 [MOD 2] by unfold Nat.ModEq; omega)

lemma twins {l : ℕ} (hl : Even l) (h2 : 2 ≤ l) (m k : ℕ) :
    (∑ i ∈ range (2*k), ((2*m+1).choose i)^l) ≡
      2*(∑ i ∈ range k, m.choose i) [MOD 4] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ _ i,mul_add,add_assoc]
    apply ih.add
    have h := low2 m i 1 (by decide) 0 (by decide)
    have g := low2 m i 1 (by decide) 1 (by decide)
    simp only [add_zero,Nat.choose_zero_right,Nat.choose_self,one_mul] at h g
    unfold Nat.ModEq at h g
    rcases (show m.choose i%2=0 ∨ m.choose i%2=1 by omega) with e|e
    · have u {z : ℕ} (hz : z ≡ m.choose i [MOD 2]) : z^l ≡ 0 [MOD 4] :=
        Nat.modEq_zero_iff_dvd.mpr (by
          unfold Nat.ModEq at hz
          exact (pow_dvd_pow 2 h2).trans (pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero (hz.trans e)) _))
      exact ((u h).add (u g)).trans (by unfold Nat.ModEq; omega)
    · exact ((unit4 (Nat.odd_iff.mpr (h.trans e)) hl).add
        (unit4 (Nat.odd_iff.mpr (g.trans e)) hl)).trans (by unfold Nat.ModEq; omega)

lemma prefix3 {k l : ℕ} (hk : 0 < k) (hl : Even l) (h2 : 2 ≤ l)
    (hb : Odd ((3*(2*k)+1).choose (2*k+1))) :
    ∑ i ∈ range (2*k+1), ((3*(2*k)+1).choose i)^l ≡ 3 [MOD 4] := by
  have e := Nat.choose_succ_right_eq (3*(2*k)+1) (2*k)
  have ho := hb.mul (show Odd (2*k+1) from ⟨k,rfl⟩)
  rw [e] at ho
  have h := (Nat.odd_mul.mp ho).1
  have g := low2 (3*k) k 1 (by decide) 0 (by decide)
  simp only [Nat.choose_zero_right,one_mul,add_zero,show 2*(3*k)=3*(2*k) by ring] at g
  unfold Nat.ModEq at g
  have p := parity_sum k hk (g.symm.trans (Nat.odd_iff.mp h))
  have t := twins hl h2 (3*k) k
  rw [show 2*(3*k)=3*(2*k) by ring] at t
  rw [sum_range_succ]
  exact (t.trans (p.mul_left' 2)).add (unit4 h hl)

lemma no_even {N b u v l : ℕ} (hl : Even l) (_hlp : 0 < l) (hu : Odd u) (hv : Odd v)
    (hp : 0 < N) (hne : ¬ 2^l ∣ N) (hn : Odd b → N ≡ 3 [MOD 4])
    (eq : N*(2*v)=(N+b^l)*u) : False := by
  rcases Nat.even_or_odd b with he|ho
  · have h : u ≤ 2*v := by
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [eq]; exact Nat.mul_le_mul_right _ (by omega)
    have h0 : Odd (2*v-u) := by
      rw [Nat.odd_iff] at hu ⊢; omega
    have h1 : N*(2*v-u) = b^l*u := by
      rw [Nat.mul_sub,eq,add_mul,Nat.add_sub_cancel_left]
    apply hne
    apply ((Nat.coprime_two_left.mpr h0).pow_left l).dvd_of_dvd_mul_right
    rw [h1]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp he) _) _
  have h2 : 2*v ≡ 2 [MOD 4] :=
    (show v ≡ 1 [MOD 2] from Nat.odd_iff.mp hv).mul_left' 2
  have g := (hn ho).mul h2
  rw [eq] at g
  have f := ((hn ho).add (unit4 ho hl)).mul_right u
  have h := g.symm.trans f
  unfold Nat.ModEq at h
  omega

lemma high_power (l : ℕ) (hl : 12 ≤ l) : 5*l*(l-1) < 14*2^(l-1) := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.add_sub_cancel,show 2^k=2^(k-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
    have e : k-1+1=k := by omega
    nlinarith [congrArg (fun i => k*i) e]

lemma only_odd {r l : ℕ} (hr : 40 ≤ r) (he : Even r) (hl : 12 ≤ l)
    (hn : 14*(r+1)<5*l*(l-1))
    (tie : x (3*r+1) l 1 r=x (3*r+1) l 1 (r+1)) : Odd l := by
  by_contra hu
  have hev := Nat.not_odd_iff_even.mp hu
  have size : r+1 < 2^(l-1) := by have := high_power l hl; omega
  have h1 : 0 < l := by omega
  have kn : ∃ k, r=2*k := by obtain ⟨k,hk⟩ := he; exact ⟨k,by omega⟩
  obtain ⟨k,rfl⟩ := kn
  obtain ⟨u,eu,hu⟩ := Dval (m:=2*k) hev h1 (by omega)
  obtain ⟨v,ev,hv⟩ := Dval hev h1 size
  have e : d (2*k+1) (l-1) = d (2*k) (l-1)+1 := by
    rw [show l-1=l-2+1 by omega,dim_step]
  rw [e,pow_succ] at ev
  have eq := GPUnit.nat_of_x_eq _ _ _ tie
  rw [eu,ev,sum_range_succ _ (2*k+1)] at eq
  refine no_even hev h1 hu hv ?_ (nonzero (m:=3*(2*k)+1) hev h1 (by omega) size.le)
    (prefix3 (by omega) hev (by omega)) ?_
  · rw [sum_range_succ']; simp
  · apply Nat.mul_left_cancel (show 0 < (2:ℕ)^d (2*k) (l-1) by positivity)
    linear_combination eq

end GPBits


namespace GPArith

-- Lift the possible residues one digit at a time. The distance from
-- the rational threshold is already known at the very first digit.
private def keep (a l k r : ℕ) : Bool :=
  let d := Nat.dist (2*l*((r+1)%a)) ((l-1)*(1+a))
  decide ((r+1)*d^2 < (1+a)^4*l^4 ∧ (2*r+1)%a ≠ 0 ∧
    (if k ≤ l then (r+1)^l ≡ r^l [MOD a^k] else
    (2*r)^l+a^l*(r*(r-1))^l ≡ (2*(r+1))^l+a^l*((r+1)*r)^l [MOD a^k]))

private def liftList (a l : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k+1 => ((liftList a l k).flatMap fun x =>
     (List.range a).map fun i => x+a^k*i).filter (keep a l (k+1))

lemma lift_mem {a r l : ℕ} (ha : 5 ≤ a)
    (hδ : 2 ≤ (r+1)%a) (hz : (2*r+1)%a ≠ 0)
    (hg : (r+1)*Nat.dist (2*l*((r+1)%a)) ((l-1)*(1+a))^2 < (1+a)^4*l^4)
    (hd : a^l ∣ (r+1)^l-r^l)
    (h2 : ((2*r)^l+a^l*(r*(r-1))^l) ≡
      ((2*(r+1))^l+a^l*((r+1)*r)^l) [MOD (a^l)^2])
    (k : ℕ) (hk : k ≤ 2*l) : r%(a^k) ∈ liftList a l k := by
  have ha0 : 0 < a := by omega
  induction k with
  | zero => simp [liftList,Nat.mod_one]
  | succ k ih =>
    let x := r%a^(k+1)
    have h : x ≡ r [MOD a^(k+1)] := Nat.mod_modEq _ _
    have h' : x ≡ r [MOD a] := h.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero k))
    have e : (x+1)%a=(r+1)%a := h'.add_right 1
    have hx : 0 < x := by
      by_contra! hy
      have : (x+1)%a ≤ x+1 := Nat.mod_le _ _
      omega
    have xr : x ≤ r := Nat.mod_le _ _
    rw [liftList,List.mem_filter]
    constructor
    · have h0 := Nat.mod_lt r (pow_pos ha0 (k+1))
      rw [pow_succ] at h0
      have hX : x < a^k*a := by unfold x; rw [pow_succ]; exact h0
      refine List.mem_flatMap.mpr ⟨r%a^k,ih (by omega),List.mem_map.mpr
        ⟨x/a^k,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm]; exact hX)),?_⟩⟩
      change r%a^k+a^k*(x/a^k) = x
      rw [← Nat.mod_mod_of_dvd r (pow_dvd_pow a (Nat.le_succ k))]
      exact Nat.mod_add_div x _
    · change keep a l (k+1) x=true
      unfold keep
      apply decide_eq_true
      rw [e]
      refine ⟨(Nat.mul_le_mul_right _ (Nat.add_le_add_right xr 1)).trans_lt hg,?_,?_⟩
      · have h0 : (2*x+1)%a=(2*r+1)%a := (h'.mul_left 2).add_right 1
        rwa [h0]
      split
      · have g := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (Nat.le_succ r) l)).mpr hd
        exact ((h.add_right 1).pow l).trans
          ((g.symm.of_dvd (pow_dvd_pow a (by omega : k+1 ≤ l))).trans (h.symm.pow l))
      · have v := h2.of_dvd (show a^(k+1) ∣ (a^l)^2 by
          rw [←pow_mul]; exact pow_dvd_pow _ (by omega))
        have h1 := h.add_right 1
        have h0 := h.sub_right (by omega : 1 ≤ x) (by omega : 1 ≤ r)
        exact (((h.mul_left 2).pow l).add (((h.mul h0).pow l).mul_left _)).trans
          (v.trans (((h1.mul_left 2).pow l).add (((h1.mul h).pow l).mul_left _)).symm)

private def tested (a l : ℕ) := decide (l < 4) || (liftList a l (min 12 (2*l))).isEmpty
private abbrev clearWeight (a : ℕ) := (List.range (16*a)).all (tested a) = true

private lemma clear5 : clearWeight 5 := by decide +kernel
private lemma clear7 : clearWeight 7 := by decide +kernel
private lemma clear9 : clearWeight 9 := by decide +kernel
-- Small batches also bound the memory used by kernel reduction.
private abbrev check11 (j : ℕ) :=
  ((List.range 44).all fun i => tested 11 (44*j+i)) = true
private lemma block0 : check11 0 := by decide +kernel
private lemma block1 : check11 1 := by decide +kernel
private lemma block2 : check11 2 := by decide +kernel
private lemma block3x : check11 3 := by decide +kernel
private lemma clear11 : clearWeight 11 := by
  have b (j : ℕ) (hj : j < 4) : check11 j := by
    interval_cases j
    · exact block0
    · exact block1
    · exact block2
    · exact block3x
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range.mp hi
  have g := List.all_eq_true.mp (b (i/44) (by omega)) (i%44) (List.mem_range.mpr (by omega))
  rwa [show 44*(i/44)+i%44=i by omega] at g

lemma weight_limit {a r l : ℕ} (ha : 5 ≤ a) (ho : Odd a) (hl : 4 ≤ l) (hl' : l < 16*a)
    (hδ : 2 ≤ (r+1)%a) (hz : (2*r+1)%a ≠ 0)
    (hg : (r+1)*Nat.dist (2*l*((r+1)%a)) ((l-1)*(1+a))^2 < (1+a)^4*l^4)
    (hd : a^l ∣ (r+1)^l-r^l)
    (h2 : ((2*r)^l+a^l*(r*(r-1))^l) ≡
      ((2*(r+1))^l+a^l*((r+1)*r)^l) [MOD (a^l)^2])
    : 13 ≤ a := by
  by_contra! h
  have c : clearWeight a := by
    have := Nat.odd_iff.mp ho
    rcases (show a=5 ∨ a=7 ∨ a=9 ∨ a=11 by omega) with e|e|e|e
    · rw [e]; exact clear5
    · rw [e]; exact clear7
    · rw [e]; exact clear9
    · rw [e]; exact clear11
  have w := List.all_eq_true.mp c l (List.mem_range.mpr hl')
  have f := lift_mem ha hδ hz hg hd h2 (min 12 (2*l)) (by omega)
  have he : liftList a l (min 12 (2*l))=[] := by
    simpa [tested,show ¬l<4 by omega] using w
  rw [he] at f
  contradiction

end GPArith


namespace GPUnit
open Finset OMA.S_arxiv_2604_14639

-- At every odd prime with p-1 dividing l-1 the full rows reduce to 2^j.
-- Both the full row and its increment are units, fixing the entire
-- p-adic order of the truncated sum.
lemma fermat_filter {r l : ℕ} (hl : 0 < l)
    (tie : x (3*r+1) l 1 r=x (3*r+1) l 1 (r+1))
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (he : p-1 ∣ l-1) :
    let b := (3*r+1).choose (r+1)
    (∑ i ∈ range (r+1), (3*r+1).choose i) ≡ b [MOD p] ∧
    ∀ k : ℕ, p^k ∣ (∑ i ∈ range (r+1), ((3*r+1).choose i)^l) ↔ p^k ∣ b^l := by
  let _ : Fact p.Prime := ⟨hp⟩
  have power (u : ZMod p) : u^l=u := by
    by_cases h : u=0
    · rw [h,zero_pow hl.ne']
    obtain ⟨j,hj⟩ := he
    rw [show l=(p-1)*j+1 by omega,pow_succ,pow_mul,
      ZMod.pow_card_sub_one_eq_one h,one_pow,one_mul]
  let D (j : ℕ) := ∑ i ∈ range (j+1), (j.choose i)^l
  let N := ∑ i ∈ range (r+1), ((3*r+1).choose i)^l
  let b := (3*r+1).choose (r+1)
  have row (j : ℕ) : (D j : ZMod p)=2^j := by
    unfold D
    simp only [Nat.cast_sum,Nat.cast_pow,power]
    simpa only [Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t:ZMod p)) (Nat.sum_range_choose j)
  have h2 : (2:ZMod p)^r ≠ 0 := by
    apply pow_ne_zero
    have h : ¬p ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  have eq := nat_of_x_eq _ _ _ tie
  rw [sum_range_succ (fun i => ((3*r+1).choose i)^l) (r+1)] at eq
  change N*D (r+1)=(N+b^l)*D r at eq
  have hN : 0 < N := by unfold N; rw [sum_range_succ']; simp
  have hd : D r ≤ D (r+1) := by
    apply Nat.le_of_mul_le_mul_left _ hN
    rw [eq]; exact Nat.mul_le_mul_right _ (by omega)
  have e : N*(D (r+1)-D r)=b^l*D r := by
    rw [Nat.mul_sub,eq,add_mul,Nat.add_sub_cancel_left]
  have ed : (↑(D (r+1)-D r) : ZMod p)=2^r := by
    rw [Nat.cast_sub hd,row,row,pow_succ]; ring
  constructor
  · have g := congrArg (fun x : ℕ => (x:ZMod p)) e
    change (↑(N*(D (r+1)-D r)) : ZMod p) = ↑(b^l*D r) at g
    rw [Nat.cast_mul,Nat.cast_mul,ed,row,Nat.cast_pow,power] at g
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [N,Nat.cast_sum,Nat.cast_pow,power] using mul_right_cancel₀ h2 g
  · intro k
    have cop (z : ℕ) (h : (z:ZMod p)=2^r) : Nat.Coprime (p^k) z :=
      (hp.coprime_iff_not_dvd.mpr fun d => h2 (h.symm.trans
        ((ZMod.natCast_eq_zero_iff z p).mpr d))).pow_left k
    constructor
    · intro d
      apply (cop _ (row r)).dvd_of_dvd_mul_right
      rw [←e]
      exact dvd_mul_of_dvd_left d _
    · intro d
      apply (cop _ ed).dvd_of_dvd_mul_right
      rw [e]
      exact dvd_mul_of_dvd_left d _

end GPUnit
namespace OMA.Arxiv2604R3H2

open OMA.S_arxiv_2604_14639 GPPeak GPArith GPUnit

private lemma unit_loc {m l r : ℕ} (hl : 0 < l) (hr : 0 < r) (hrm : r < m)
    (tie : x m l 1 r=x m l 1 (r+1)) :
    m = 3*r+1 ∧ 124 ≤ r ∧ Even r ∧ 69 ≤ l ∧ Odd l ∧ l < 2*(r+2) := by
  have hmm : m ≤ 3*r+1 := by
    by_contra! hn
    have hi := ascent l 1 m r hl one_pos (by omega)
    rw [Nat.cast_one] at hi
    exact hi.ne tie
  have hm : m=3*r+1 := by
    by_contra he
    by_cases h1 : l=1
    · subst l
      by_cases hk : m=3*r
      · subst m
        exact case_l1 r hr (by simpa only [pow_one] using nat_of_x_eq _ _ _ tie)
      exact (unit_one hr hrm (by omega)).ne' tie
    exact (unit_far (by omega) hr hrm (by omega)).ne' tie
  subst m
  have ht := nat_of_x_eq _ _ _ tie
  have h4 : 4 ≤ l := by
    by_contra! hlt
    rcases (show l=1 ∨ l=2 ∨ l=3 by omega) with rfl|rfl|rfl
    · exact no_tie_l1_mod1 r hr tie
    · exact tie_two r hr ht
    · exact no_cube r hr ht
  have h2 : 2 ≤ r := by
    by_contra! hg
    obtain rfl : r=1 := by omega
    exact unit_index l h4 ht
  obtain ⟨dv,_,_⟩ := constraints r l hr ht
  have htail := tail_bound h2 tie
  have h40 : 40 ≤ r := by
    by_contra! hs
    exact (Nat.ne_of_gt (initial h2 hs h4 htail)) (Nat.mod_eq_zero_of_dvd dv)
  have hl6 : 6 ≤ l := by
    by_contra! hg
    exact (unit_small h4 (Or.inl ⟨by omega,by omega⟩)).ne' tie
  have hn : 14*(r+1) < 5*l*(l-1) := by
    by_contra! hg
    exact (unit_small h4 (Or.inr ⟨hl6,hg⟩)).ne' tie
  have hl12 : 12 ≤ l := by
    by_contra! hlt
    have := Nat.mul_le_mul (show 5*l ≤ 55 by omega) (show l-1 ≤ 10 by omega)
    omega
  have par := GPTheta.r_even h40 hl12 tie
  have lim := GPTheta.log_window h40 hl12 tie
  have odd := GPBits.only_odd h40 par hl12 hn tie
  have tests := fermat_filter hl tie
  have h3 := (tests 3 (by decide) le_rfl (by have := Nat.odd_iff.mp odd; omega)).1
  have h124 := low_index h40 par hl12 odd htail h3 dv
  exact ⟨rfl, h124, par, low_exponent h124 lim, odd, htail⟩

private lemma shift_info {m l a r : ℕ} (ha : 3 ≤ a) (hl : 0 < l) (hr : 0 < r) (hrm : r < m)
    (hd : a^l ∣ (r+1)^l-r^l) (tie : x m l a r=x m l a (r+1)) :
    2 ≤ (r+1)%a ∧ m=2*r+1+(r+1)/a ∧ a*m+(r+1)%a=a*r+(1+a)*(r+1) := by
  have hs : a*m < (r+1)*(a+1)+a*r := by
    by_contra! h
    exact (ascent l a m r hl (by omega) h).ne tie
  have ht : (2*a+1)*(r+1) < a*(m+1)+(a+1) := by
    by_contra! h
    exact (weight_dn (by omega) hl hr hrm h (by intro; omega)).ne' tie
  have hu : 2*r+1 < m := by
    by_contra! hh
    exact (half_dn (by positivity : (0:ℝ) < a) hl hr hrm hh).ne' tie
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpa : p ∣ a := Nat.minFac_dvd _
  have ne := at_prime hp (by decide : 0 < 1) (by simpa using hpa) hl hd
  let k := m-(2*r+1)
  have ek : m=2*r+1+k := by unfold k; omega
  rw [ek] at hs ht
  have lo : a*k < r+1 := by linarith only [hs]
  have hi : r+1 ≤ a*(k+1) := by linarith only [ht]
  have q : (r+1)/a=k := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; exact lo.le
    · rw [mul_comm]
      exact lt_of_le_of_ne hi (fun e => ne.2.1 (e.symm ▸ dvd_mul_of_dvd_left hpa _))
  have eb := Nat.mod_add_div (r+1) a
  rw [q] at eb ⊢
  refine ⟨?_,ek,?_⟩
  · have ne' : a*k ≠ r := fun e => ne.1 (e ▸ dvd_mul_of_dvd_left hpa _)
    omega
  · rw [ek]
    linarith only [eb]

private lemma central_strict {a m l r : ℕ} (ha : 3 ≤ a) (ho : Odd a) (hl : 0 < l)
    (har : a ≤ r) (hrm : r < m) (hd : a^l ∣ (r+1)^l-r^l)
    (hδ : 2 ≤ (r+1)%a) (hs : a*m+(r+1)%a=a*r+(1+a)*(r+1))
    (h2 : ((2*r)^l+a^l*(r*(r-1))^l) ≡
      ((2*(r+1))^l+a^l*((r+1)*r)^l) [MOD (a^l)^2])
    (hz : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ 2*r+1)
    (tie : x m l a r=x m l a (r+1)) : False := by
  obtain ⟨hv,hc⟩ := central hl hd hz
  have hE := central_even ha hl hd hc
  have eh : 2*((r+1)%a) = 1+a := by
    obtain ⟨k,hk⟩ := hc
    have hr := Nat.mod_lt (r+1) (by omega : 0 < a)
    have eq := Nat.mod_add_div (r+1) a
    have hk1 : 2*((r+1)/a) < k := by
      apply Nat.lt_of_mul_lt_mul_left (a:=a)
      linarith only [hδ,eq,hk]
    have hk2 : k < 2*((r+1)/a)+2 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=a)
      linarith only [hr,eq,hk]
    rw [show k=2*((r+1)/a)+1 by omega] at hk
    linarith only [eq,hk]
  have he : (a:ℝ)*(m-r:ℝ)=(1+a)*((r:ℝ)+1)-(1+a)/2 := by
    have k : (a:ℝ)*m+↑((r+1)%a)=(a:ℝ)*r+(1+(a:ℝ))*((r:ℝ)+1) := by exact_mod_cast hs
    have k' : 2*(↑((r+1)%a):ℝ)=1+(a:ℝ) := by exact_mod_cast eh
    linarith
  have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
  by_cases h : l=2
  · subst l
    have hb : 4 ≤ a ∨ 10 ≤ r := by
      by_contra! h
      obtain rfl : a=3 := by omega
      obtain rfl : r=4 := by omega
      revert h2
      decide +kernel
    exact (mid_square ha' hrm he (by exact_mod_cast har) (by exact_mod_cast hb)).ne' tie
  have hl4 : 4 ≤ l := by obtain ⟨i,hi⟩ := hE; omega
  have size := central_size ha hl4 ho hE hv h2
  have hh := (Nat.cast_le (α:=ℝ)).mpr size
  push_cast [Nat.cast_sub (show 1 ≤ a by omega)] at hh
  exact (mid_weight ha' hl4 hrm he hh).ne' tie

private lemma weight_loc {a m l r : ℕ} (ha : 2 ≤ a) (hl : 0 < l)
    (hr : 0 < r) (hrm : r < m) (tie : x m l a r=x m l a (r+1)) :
    13 ≤ a ∧ Odd a ∧ a ≤ r ∧ 4 ≤ l ∧ l ≤ r ∧ l < 16*a ∧ m = 2*r+1+(r+1)/a := by
  have ha0 : 0 < a := by omega
  obtain ⟨v,he,_,_⟩ := point ha0 tie
  have hd := first_digit ha0 hr he
  have ho := odd_weight hl hd
  have ha3 : 3 ≤ a := by have := Nat.odd_iff.mp ho; omega
  obtain ⟨har,hlr⟩ := exponent_le_index ha3 ho hl hr hd
  obtain ⟨hδ,hm,hs⟩ := shift_info ha3 hl hr hrm hd tie
  have h2 := second_digit ha0 (by omega) he
  by_cases hz : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ 2*r+1
  · exact False.elim (central_strict ha3 ho hl har hrm hd hδ hs h2 hz tie)
  push Not at hz
  obtain ⟨p,hp,hpa,hpn⟩ := hz
  have ne := at_prime hp (by decide : 0 < 1) (by simpa using hpa) hl hd
  have hg : 3 ≤ Nat.gcd l (p-1) := by
    have := ne.2.2.1
    by_contra! h'
    exact hpn (ne.2.2.2.1 (by omega))
  have hl3 := hg.trans (Nat.gcd_le_left (p-1) hl)
  have hp4 := hg.trans (Nat.gcd_le_right l (by have := hp.two_le; omega))
  have hpa' := Nat.le_of_dvd ha0 hpa
  have ha5 : 5 ≤ a := by have := Nat.odd_iff.mp ho; omega
  have hl4 : 4 ≤ l := by
    by_contra! hlt
    obtain rfl : l=3 := by omega
    exact no_weight_cube ha5 har hrm hd hs he tie
  have hp' := ne.2.2.2.2.2
  rw [one_mul] at hp'
  obtain ⟨hl16,hgt⟩ := restrict_indices ha5 (by omega) hpa' hrm hl3 hlr har hp' ho hs tie
  have hnz : (2*r+1)%a ≠ 0 := fun e => hpn (hpa.trans (Nat.dvd_of_mod_eq_zero e))
  have hlim : (r+1)*Nat.dist (2*l*((r+1)%a)) ((l-1)*(1+a))^2 < (1+a)^4*l^4 := by
    rcases hgt with ⟨_,s⟩|⟨eq,_,_⟩
    · exact s
    · rw [eq]; simp [Nat.dist]; positivity
  have hbig := weight_limit ha5 ho hl4 hl16 hδ hnz hlim hd h2
  exact ⟨hbig, ho, har, hl4, hlr, hl16, hm⟩

private lemma mode_range {m l a j : ℕ} (ha : 0 < a) (hl : 0 < l) (hj : j ≤ m)
    (hs : ∀ s ≤ m, s ≠ j → x m l a s < x m l a j) :
    (a*m+a+2)/(2*a+1) ≤ j+1 ∧ j ≤ (a*m+a+2)/(2*a+1)+1 := by
  constructor
  · by_contra! hh
    have h := (Nat.le_div_iff_mul_le (by omega : 0 < 2*a+1)).mp hh
    have h1 : (j+1)*(a+1)+a*j ≤ a*m := by linarith only [h,ha]
    have hm : j < m := by
      by_contra! hn
      nlinarith only [h1,Nat.mul_le_mul_left a hn,Nat.zero_le j,Nat.zero_le a,Nat.zero_le (a*j)]
    exact (ascent _ _ _ _ hl ha h1).not_ge (hs (j+1) hm (by omega)).le
  · by_contra! hh
    have hq : 1 < j := lt_of_le_of_lt (Nat.succ_pos _) hh
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hr : 0 < r := by omega
    have hx : (a*m+a+2)/(2*a+1) < r := by omega
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*a+1)).mp hx
    have hp := (hs r (by omega) (by omega)).not_ge
    apply hp
    by_cases h1 : a=1
    · subst a
      rw [Nat.cast_one]
      by_cases h2 : l=1
      · subst l; exact (unit_one hr hj (by omega)).le
      · exact (unit_far (by omega) hr hj (by omega)).le
    exact (weight_dn (by omega) hl hr hj (by linarith only [h,ha])
      (by intro; linarith only [h,ha])).le

end OMA.Arxiv2604R3H2

theorem OMA.solution : OMA.R_arxiv_2604_14639_R3.H2 := by
  intro l a m hl ha hm
  refine ⟨fun j hj hs => OMA.Arxiv2604R3H2.mode_range ha hl hj hs, ?_⟩
  intro r hrm tie
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact False.elim ((GPPeak.ascent l a m 0 hl ha (by nlinarith)).ne tie)
  by_cases h1 : a = 1
  · subst a
    rw [Nat.cast_one] at tie
    exact Or.inl ⟨rfl, OMA.Arxiv2604R3H2.unit_loc hl hr hrm tie⟩
  · exact Or.inr (OMA.Arxiv2604R3H2.weight_loc (by omega) hl hr hrm tie)
