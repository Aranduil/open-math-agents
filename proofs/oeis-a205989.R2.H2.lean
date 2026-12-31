import OMAReductions.R_oeis_a205989_R2
import Mathlib

-- Credit: Justin Dehorty (@jdehorty), Number Rosette.
-- Original formalization by Sudharsan Rajendiran.
-- https://doi.org/10.5281/zenodo.24490947

/-!
The orbit index and the three ranges in Hooley's method. Removing the
nonsquare test first saves half the progressions in the middle range.
The two numerical prime-weight estimates are the hypotheses of this step.
-/
namespace RosetteOrder
def Full (n b : ℕ) : Prop := n.Prime ∧ orderOf (b : ZMod n) = n-1
end RosetteOrder

section
/-!
Elementary prime estimates used for the Wilson interval.
The log of a factorial counts prime powers with their multiples.
This works at real endpoints, including endpoints that are integers.
-/
open Finset Real
open ArithmeticFunction hiding log id
noncomputable section
namespace WilsonElementary

def lf (x : ℝ) : ℝ := ∑ k ∈ Ioc 0 ⌊x⌋₊, log (k : ℝ)

lemma lf_nat (n : ℕ) :
    lf n = ∑ k ∈ Ioc 0 n, log (k : ℝ) := by simp [lf]

lemma lf_coe (x : ℝ) : lf (⌊x⌋₊ : ℝ) = lf x := by simp [lf]

lemma lf_power (x : ℝ) :
    lf x = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ : ℝ) := by
  let N := ⌊x⌋₊
  have h (k : ℕ) (hk : k ∈ Ioc 0 N) :
      log (k : ℝ) = ∑ d ∈ Ioc 0 N, if d ∣ k then Λ d else 0 := by
    obtain ⟨hp,hle⟩ := mem_Ioc.mp hk
    have eq : (Ioc 0 N).filter (· ∣ k) = k.divisors := by
      ext d
      simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
      exact ⟨fun hd => ⟨hd.2,hp.ne'⟩,fun hd =>
        ⟨⟨Nat.pos_of_dvd_of_pos hd.1 hp,(Nat.le_of_dvd hp hd.1).trans hle⟩,hd.1⟩⟩
    rw [← sum_filter, eq, vonMangoldt_sum]
  unfold lf
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.floor_div_natCast, mul_comm]
  
lemma lf_wide {x y : ℝ} (h : x ≤ y) :
    lf x = ∑ d ∈ Ioc 0 ⌊y⌋₊, Λ d * (⌊x / d⌋₊ : ℝ) := by
  rw [lf_power]
  refine sum_subset (Ioc_subset_Ioc le_rfl (Nat.floor_mono h)) fun d hd hn => ?_
  have lt : ⌊x⌋₊ < d := by
    have := (mem_Ioc.mp hd).1
    exact lt_of_not_ge (fun hh => hn (mem_Ioc.mpr ⟨this,hh⟩))
  simp [Nat.floor_div_natCast, Nat.div_eq_of_lt lt]

lemma slope {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a*(log b - log a) ≤ b-a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', le_sub_iff_add_le, le_div_iff₀ ha] at h
  linarith

lemma lf_integral_nat {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)*log n - n + 1 ≤ lf n ∧ lf n ≤ (n:ℝ)*log n - n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [lf]
  | succ n hn ih =>
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have he : lf ((n+1:ℕ):ℝ) = lf (n:ℝ) + log ((n:ℝ)+1) := by
      rw [lf_nat,lf_nat,← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le n),
        sum_insert (by simp), Nat.cast_add,Nat.cast_one,add_comm]
    rw [he, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith [slope hn' (show (0:ℝ) < n+1 by positivity),
      slope (show (0:ℝ) < n+1 by positivity) hn']

lemma lf_integral {x : ℝ} (hx : 1 ≤ x) :
    x*log x - x + 1 - log x ≤ lf x ∧ lf x ≤ x*log x - x + 1 + log x := by
  let n := ⌊x⌋₊
  have h1 : 1 ≤ n := (Nat.one_le_floor_iff _).mpr hx
  have hp : 0 < (n:ℝ) := by exact_mod_cast h1
  have xp : 0 < x := by linarith
  have le : (n:ℝ) ≤ x := Nat.floor_le xp.le
  have lt : x < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have u := lf_integral_nat h1
  rw [show lf n = lf x from lf_coe x] at u
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast h1
  constructor
  · nlinarith [slope hp xp, mul_nonneg (sub_nonneg.mpr lt.le) (log_nonneg hx)]
  · nlinarith [slope xp hp, log_le_log hp le, mul_nonneg (sub_nonneg.mpr le) (log_nonneg hn)]

def weighted (x : ℝ) := ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d

lemma sandwich (x : ℝ) : lf x ≤ x * weighted x ∧ x * weighted x ≤ lf x + Chebyshev.psi x := by
  by_cases hx : 0 ≤ x
  · rw [lf_power, weighted, mul_sum, Chebyshev.psi, ← sum_add_distrib]
    have term (d : ℕ) : x * (Λ d / d) = Λ d * (x / d) := by ring
    constructor
    · apply sum_le_sum
      intro d _
      rw [term]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) vonMangoldt_nonneg
    · apply sum_le_sum
      intro d _
      rw [term, ← mul_add_one]
      exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le vonMangoldt_nonneg
  · simp [lf,weighted,Chebyshev.psi,Nat.floor_eq_zero.mpr (show x < 1 by linarith)]

end WilsonElementary
end
end

section
/-! Effective logarithmic error bounds. No asymptotic threshold is used. -/
open Finset Real
open ArithmeticFunction hiding log id
noncomputable section
namespace WilsonElementary

lemma large_one {x : ℝ} (hx : exp 100 ≤ x) : 1 ≤ x :=
  (one_le_exp (show (0:ℝ) ≤ 100 by norm_num)).trans hx

lemma small_log {x : ℝ} (hx : exp 100 ≤ x) :
    1 + log x ≤ 0.00001 * √x ∧ 1 + log x ≤ 0.00001 * x := by
  have hp := (exp_pos _).trans_le hx
  have hl : 100 ≤ log x := (le_log_iff_exp_le hp).mpr hx
  have large : (1048576:ℝ) ≤ exp 20 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 20
    rw [← exp_nat_mul] at h
    norm_num at h
    exact h
  have h : 1048576*(log x/2-19) ≤ √x := by
    calc
      _ ≤ exp 20 * exp (log x/2-20) := by
        apply mul_le_mul large _ (by linarith) (exp_pos _).le
        linarith [add_one_le_exp (log x/2-20)]
      _ = _ := by rw [← exp_add,show 20+(log x/2-20)=log x/2 by ring,exp_half,exp_log hp]
  have sq : √x ≤ x := by
    rw [sqrt_le_left hp.le]
    exact le_self_pow₀ (large_one hx) (by norm_num)
  constructor <;> linarith

lemma power_error {x : ℝ} (hx : exp 100 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 0.00002 * x := by
  have hp := (exp_pos _).trans_le hx
  have h := mul_le_mul_of_nonneg_left (small_log hx).1 (sqrt_nonneg x)
  nlinarith only [h, sq_sqrt hp.le, sqrt_nonneg x, Chebyshev.psi_sub_theta_le (large_one hx)]

lemma psi_crude {x : ℝ} (hx : exp 100 ≤ x) :
    Chebyshev.psi x ≤ 1.39 * x := by
  have hp := (exp_pos _).trans_le hx
  have h : log 4 ≤ 1.387 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, log_pow]
    push_cast
    linarith [log_two_lt_d9]
  linarith [power_error hx, Chebyshev.theta_le_log4_mul_x hp.le,
    mul_le_mul_of_nonneg_right h hp.le]

lemma weighted_bounds {x : ℝ} (hx : exp 100 ≤ x) :
    log x - 1.001 ≤ weighted x ∧ weighted x ≤ log x + 0.391 := by
  obtain ⟨lo,hi⟩ := lf_integral (large_one hx)
  obtain ⟨a,b⟩ := sandwich x
  have hp := (exp_pos _).trans_le hx
  have h := (small_log hx).2
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith
  · apply le_of_mul_le_mul_left _ hp
    linarith [psi_crude hx]

lemma weighted_band {x y : ℝ} (hx : exp 100 ≤ x) (h : x ≤ y) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ y) :
    ∑ p ∈ s, log (p:ℝ) / p ≤ log y - log x + 1.4 := by
  have x0 := (exp_pos _).trans_le hx
  have y0 := x0.trans_le h
  have b : Disjoint (Ioc 0 ⌊x⌋₊) s := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    exact (hs p hp').2.1.not_ge ((Nat.le_floor_iff x0.le).mp (mem_Ioc.mp hp).2)
  have sub : Ioc 0 ⌊x⌋₊ ∪ s ⊆ Ioc 0 ⌊y⌋₊ := by
    intro p hp
    rcases mem_union.mp hp with a|a
    · exact Ioc_subset_Ioc le_rfl (Nat.floor_mono h) a
    · exact mem_Ioc.mpr ⟨(hs p a).1.pos, (Nat.le_floor_iff y0.le).mpr (hs p a).2.2⟩
  have le : weighted x + ∑ p ∈ s, log (p:ℝ) / p ≤ weighted y := by
    have eq : ∑ p ∈ s, log (p:ℝ) / p = ∑ p ∈ s, Λ p / p := by
      refine sum_congr rfl fun p hp => ?_
      rw [vonMangoldt_apply_prime (hs p hp).1]
    rw [weighted, weighted, eq, ← sum_union b]
    exact sum_le_sum_of_subset_of_nonneg sub fun i _ _ =>
      div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  linarith [(weighted_bounds hx).1, (weighted_bounds (hx.trans h)).2]

lemma reciprocal_band {L : ℝ} (hl : 1100 ≤ L) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp (0.487*L) < (p:ℝ) ∧ (p:ℝ) ≤ exp (0.504*L)) :
    ∑ p ∈ s, (p:ℝ)⁻¹ ≤ 0.038 := by
  have lo : exp 100 ≤ exp (0.487*L) := exp_le_exp.mpr (by linarith)
  have le : exp (0.487*L) ≤ exp (0.504*L) := exp_le_exp.mpr (by linarith)
  have h := weighted_band lo le s hs
  rw [log_exp,log_exp] at h
  apply le_of_mul_le_mul_left _ (show 0 < 0.487 * L by linarith)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, log (p:ℝ) / p := by
      refine sum_le_sum fun p hp => ?_
      have a := (hs p hp).2.1
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right ((lt_log_iff_exp_lt ((exp_pos _).trans a)).mpr a).le
        (by positivity)
    _ ≤ _ := by linarith

end WilsonElementary
end
end

section
/-!
# The two-fold test for decimal order

The character of 10 on odd primes is the product of the two-symbol
and the character modulo 5. Its partial sums stay between -2 and 2.
-/
open Finset ZMod
namespace WilsonForty

def five (n : ℕ) : ℤ :=
  if n%5 = 0 then 0 else if n%5 = 1 ∨ n%5 = 4 then 1 else -1

def chi (n : ℕ) : ℤ :=
  (if n%2 = 0 then 0 else if n%8 = 1 ∨ n%8 = 7 then 1 else -1) * five n

def accum (n : ℕ) : ℤ :=
  let a := n%20
  let b : ℤ := if a = 0 ∨ a = 19 then 0 else
    if a ≤ 2 ∨ a = 7 ∨ a = 8 ∨ a = 11 ∨ a = 12 ∨ 17 ≤ a then 1 else 2
  if n%40 < 20 then b else -b

lemma chi_mod (n : ℕ) : chi n = chi (n%40) := by
  simp only [chi,five,Nat.mod_mod_of_dvd n (by decide : 2 ∣ 40),
    Nat.mod_mod_of_dvd n (by decide : 8 ∣ 40),Nat.mod_mod_of_dvd n (by decide : 5 ∣ 40)]

lemma accum_mod (n : ℕ) : accum n = accum (n%40) := by
  simp only [accum,Nat.mod_mod_of_dvd n (by decide : 20 ∣ 40),Nat.mod_mod]

lemma accum_step (n : ℕ) : accum (n+1) = accum n + chi (n+1) := by
  have h : ∀ a : Fin 40, accum (a.val+1) = accum a.val + chi (a.val+1) := by decide +kernel
  have he : (n+1)%40 = (n%40+1)%40 := by omega
  rw [accum_mod (n+1),chi_mod (n+1),he,← accum_mod,← chi_mod,accum_mod n]
  exact h ⟨n%40,Nat.mod_lt _ (by decide)⟩

lemma accum_abs (n : ℕ) : |accum n| ≤ 2 := by
  have h : ∀ a : Fin 40, |accum a.val| ≤ 2 := by decide +kernel
  rw [accum_mod]
  exact h ⟨n%40,Nat.mod_lt _ (by decide)⟩

lemma chi_cases (n : ℕ) : chi n = -1 ∨ chi n = 0 ∨ chi n = 1 := by
  have h : ∀ a : Fin 40, chi a.val = -1 ∨ chi a.val = 0 ∨ chi a.val = 1 := by decide +kernel
  rw [chi_mod]
  exact h ⟨n%40,Nat.mod_lt _ (by decide)⟩

lemma accum_sum (n : ℕ) : ∑ i ∈ Ioc 0 n, chi i = accum n := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    rw [← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le n),sum_insert (by simp),ih,
      accum_step,add_comm]

lemma five_legendre [Fact (Nat.Prime 5)] (n : ℕ) : five n = legendreSym 5 n := by
  rw [legendreSym.mod]
  have hm : (n:ℤ) % 5 = ((n%5:ℕ):ℤ) := by norm_cast
  rw [Nat.cast_ofNat,hm]
  unfold five
  have hv := Nat.mod_lt n (by decide : (0:ℕ) < 5)
  generalize n%5 = a at *
  interval_cases a <;> norm_num

lemma chi_mul (a b : ℕ) : chi (a*b) = chi a * chi b := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  simp only [chi, ← χ₈_nat_eq_if_mod_eight, five_legendre,Nat.cast_mul,
    map_mul,legendreSym.mul]
  ring

lemma chi_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : chi p = legendreSym p 10 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have qr := legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (by decide) hp
  norm_num only [Nat.cast_ofNat] at qr
  rw [chi, ← χ₈_nat_eq_if_mod_eight, five_legendre,show (10:ℤ) = 2*5 by decide,
    legendreSym.mul, legendreSym.at_two hp,qr]

lemma opposite {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hn : chi p = -1) :
    (10 : ZMod p) ^ ((p-1)/2) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h := legendreSym.eq_pow p 10
  rw [← chi_prime hp2.ne', hn] at h
  push_cast at h
  have od := hp.eq_two_or_odd.resolve_left hp2.ne'
  rw [show (p-1)/2 = p/2 by omega,← h]
  intro eq
  have h2 : (2:ZMod p) = 0 := by
    calc
      (2:ZMod p) = 1 + 1 := by norm_num
      _ = 0 := by nth_rw 1 [← eq]; simp
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  exact hp2.not_ge (Nat.le_of_dvd (by decide) hd)

end WilsonForty
end

section
/-! # Elementary interval and sieve tools -/
open Finset Real
noncomputable section
namespace WilsonInterval
open RosetteOrder Classical OMA.S_oeis_a205989

def wt (p : ℕ) := log (p:ℝ)
def mass (s : Finset ℕ) := ∑ p ∈ s, wt p

lemma wt_nonneg (p : ℕ) : 0 ≤ wt p := by
  rcases p with _ | p
  · simp [wt]
  · exact log_nonneg (by simp)

lemma mono {s t : Finset ℕ} (h : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => wt_nonneg i

lemma union_bound {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Finset ℕ) :
    mass (s.biUnion f) ≤ ∑ i ∈ s, mass (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h0 : 0 ≤ mass (f a ∩ s.biUnion f) := sum_nonneg fun _ _ => wt_nonneg _
    have h1 : mass (f a ∪ s.biUnion f) + mass (f a ∩ s.biUnion f) =
        mass (f a) + mass (s.biUnion f) := sum_union_inter
    linarith

def fails (p r : ℕ) : Prop :=
  r ∣ p-1 ∧ (10 : ZMod p)^((p-1)/r) = 1

lemma deficient {p : ℕ} (hp : p.Prime) (h10 : 10 < p)
    (h : ¬ Full p 10) : ∃ r : ℕ, r.Prime ∧ fails p r := by
  let : Fact p.Prime := ⟨hp⟩
  have ne : (10 : ZMod p) ≠ 0 := by
    have e := ZMod.val_natCast p 10
    rw [Nat.mod_eq_of_lt h10] at e
    norm_num at e
    intro h0
    simp [h0] at e
  have d := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ne)
  obtain ⟨k,hk⟩ := d
  have kn : k ≠ 1 := by
    rintro rfl
    exact h ⟨hp,by simpa using hk.symm⟩
  obtain ⟨r,hr,c,hc⟩ := Nat.exists_prime_and_dvd kn
  have ep : p-1 = r * (orderOf (10 : ZMod p) * c) := by rw [hk,hc]; ring
  exact ⟨r,hr,⟨_,ep⟩,orderOf_dvd_iff_pow_eq_one.mp (by
    rw [ep, Nat.mul_div_cancel_left _ hr.pos]
    exact dvd_mul_right _ _)⟩

lemma subadd (s t : Finset ℕ) : mass (s ∪ t) ≤ mass s + mass t := by
  have hn : 0 ≤ mass (s ∩ t) := sum_nonneg fun _ _ => wt_nonneg _
  exact (le_add_of_nonneg_right hn).trans (le_of_eq sum_union_inter)

def scale (n : ℕ) : ℝ := n * log 10
def reciprocal (r : ℕ) : ℝ := 1 / ((r:ℝ) * (r-1:ℝ))

lemma recip_nonneg (r : ℕ) : 0 ≤ reciprocal r := by
  by_cases h : 1 ≤ r
  · have h' : (1:ℝ) ≤ r := by exact_mod_cast h
    unfold reciprocal; positivity
  · have he : r = 0 := by omega
    simp [reciprocal,he]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma first_fifty :
    (∑ p ∈ Nat.primesLE 50, reciprocal p) + 1/50 ≤ 0.79 := by
  have h : (∑ p ∈ Nat.primesLE 50, 1 / ((p:ℚ) * (p-1:ℚ))) + 1/50 ≤ 79/100 := by
    decide +kernel
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  unfold reciprocal
  linarith

lemma recip_total (m : ℕ) : ∑ p ∈ Nat.primesLE m, reciprocal p ≤ 0.79 := by
  let b := max m 50
  have hb : 50 ≤ b := le_max_right _ _
  have ht : ∑ i ∈ Ico 51 (b+1), reciprocal i ≤ 1/50 := by
    let f := fun i : ℕ => -(1 / ((i:ℝ)-1))
    have he : ∀ i ∈ Ico 51 (b+1), reciprocal i = f (i+1) - f i := by
      intro i hi
      have hl : (51:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
      have hp : (i:ℝ) ≠ 0 := by linarith
      have hp' : (i:ℝ)-1 ≠ 0 := by linarith
      simp only [f, reciprocal, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      ring
    rw [sum_congr rfl he, sum_Ico_sub f (by omega)]
    dsimp [f]
    push_cast
    have : 0 ≤ 1 / (b:ℝ) := by positivity
    rw [add_sub_cancel_right]
    linarith
  have sub : Nat.primesLE m ⊆ Nat.primesLE 50 ∪ Ico 51 (b+1) := by
    intro i hi
    obtain ⟨him,hp⟩ := Nat.mem_primesLE.mp hi
    have hmb : m ≤ b := le_max_left _ _
    rw [mem_union, Nat.mem_primesLE, mem_Ico]
    by_cases h : i ≤ 50
    · exact .inl ⟨h,hp⟩
    · exact .inr ⟨by omega, by omega⟩
  apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => recip_nonneg i)).trans
  rw [sum_union (by
    rw [disjoint_left]
    intro p hp hi
    have := (Nat.mem_primesLE.mp hp).1
    have := (mem_Ico.mp hi).1
    omega)]
  linarith [first_fifty]

lemma exp_lower {u : ℝ} (hu : 14 ≤ u) : 1050000 * (u - 13) ≤ exp u := by
  have h14 : (1050000:ℝ) ≤ exp 14 := by
    rw [show (14:ℝ) = (14:ℕ)*1 by norm_num, exp_nat_mul]
    exact (by norm_num : (1050000:ℝ) ≤ (2.7:ℝ)^14).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  calc
    _ ≤ exp 14 * exp (u - 14) := by
      have hb : u - 13 ≤ exp (u - 14) := by linarith [add_one_le_exp (u-14)]
      have : 0 ≤ u - 13 := by linarith
      exact mul_le_mul h14 hb this (exp_pos _).le
    _ = _ := by rw [← exp_add]; ring_nf

lemma linear_exp {L u : ℝ} (hL : 1100 ≤ L) (hu : 0.013*L ≤ u) :
    1200 * L ≤ exp u :=
  (by linarith : 1200 * L ≤ 1050000 * (u-13)).trans (exp_lower (by linarith))

lemma xlarge {L : ℝ} (h : 1100 ≤ L) : 10 < exp L := by linarith [add_one_le_exp L]

end WilsonInterval
end

section Kernel
/-!
# Harmonic weights for an elementary progression sieve
Label each n ≤ z by its squarefree kernel. Put the mass 1/n on that
label. Möbius inversion gives coefficients supported on [1,z].
The harmonic mass of a label d is at most 1/φ(d): charge n to
the totient of M/n among the divisors of d^z, where M = d^(z+1).
-/
open Finset UniqueFactorizationMonoid ArithmeticFunction
noncomputable section
namespace WilsonInterval.Sieve

abbrev seg (z : ℕ) := Icc 1 z
def H (z : ℕ) : ℝ := ∑ n ∈ seg z, (n:ℝ)⁻¹
def groupMass (z k : ℕ) : ℝ := ∑ n ∈ seg z with radical n = k, (n:ℝ)⁻¹

lemma H_nonneg (z : ℕ) : 0 ≤ H z := sum_nonneg fun _ _ => by positivity

lemma H_lower {u : ℝ} (hu : 0 ≤ u) : Real.log u ≤ H ⌊u⌋₊ := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, H, seg]
    using log_le_harmonic_floor u hu

lemma label_mem {z n : ℕ} (hn : n ∈ seg z) : radical n ∈ seg z := by
  obtain ⟨hn1,hnz⟩ := mem_Icc.mp hn
  exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero radical_ne_zero, (Nat.le_of_dvd hn1 radical_dvd_self).trans hnz⟩

lemma total (z : ℕ) : ∑ k ∈ seg z, groupMass z k = H z :=
  sum_fiberwise_of_maps_to (g := radical) (fun _ h => label_mem h) _

lemma sum_inject {s t : Finset ℕ} {f : ℕ → ℕ} {g h : ℕ → ℝ}
    (hmap : ∀ n ∈ s, f n ∈ t) (hinj : Set.InjOn f s)
    (hle : ∀ n ∈ s, g n ≤ h (f n)) (hp : ∀ n ∈ t, 0 ≤ h n) :
    ∑ n ∈ s, g n ≤ ∑ n ∈ t, h n := by
  calc
    _ ≤ ∑ n ∈ s, h (f n) := sum_le_sum hle
    _ = ∑ n ∈ s.image f, h n := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmap) (fun i hi _ => hp i hi)

lemma totient_proportional {u v : ℕ} (same : u.primeFactors = v.primeFactors) :
    (u.totient:ℝ) * v = (v.totient:ℝ) * u := by
  have h : (u.totient:ℚ)*v = (v.totient:ℚ)*u := by
    rw [Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors, same]
    ring
  exact_mod_cast (show u.totient * v = v.totient * u by exact_mod_cast h)

lemma label_cap {z k : ℕ} (hk : 0 < k) :
    (k.totient:ℝ) * groupMass z k ≤ 1 := by
  let M := k^(z+1)
  have hM : 0 < M := by unfold M; positivity
  let F := (seg z).filter fun n => radical n = k
  have hd (n) (hn : n ∈ F) : n ∣ k^z := by
    obtain ⟨h,he⟩ := mem_filter.mp hn
    obtain ⟨hp,hz⟩ := mem_Icc.mp h
    rw [← he]
    exact (Nat.dvd_radical_pow_self (by omega)).trans (pow_dvd_pow _ hz)
  have dvdM (n) (hn : n ∈ F) : n ∣ M :=
    (hd n hn).trans (pow_dvd_pow _ (Nat.le_succ z))
  have comp (n) (hn : n ∈ F) : M/n ∈ M.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (dvdM n hn),hM.ne'⟩
  have inj : Set.InjOn (fun n => M/n) F := by
    intro i hi j hj hij
    calc i = M/(M/i) := (Nat.div_div_self (dvdM i hi) hM.ne').symm
         _ = M/(M/j) := congrArg (M / ·) hij
         _ = j := Nat.div_div_self (dvdM j hj) hM.ne'
  have rel (n) (hn : n ∈ F) : k.primeFactors = (M/n).primeFactors := by
    have d : k ∣ M/n := by
      rw [Nat.dvd_div_iff_mul_dvd (dvdM n hn)]
      exact (show n*k ∣ k^(z+1) by rw [pow_succ]; exact mul_dvd_mul_right (hd _ hn) k)
    refine Subset.antisymm (Nat.primeFactors_mono d (Nat.pos_of_mem_divisors (comp n hn)).ne') ?_
    have h := Nat.primeFactors_mono (Nat.div_dvd_of_dvd (dvdM n hn)) hM.ne'
    rwa [show M.primeFactors = k.primeFactors from Nat.primeFactors_pow _ (by omega : z+1 ≠ 0)] at h
  have small (n) (hn : n ∈ F) : M/n ∈ (k^z).divisors := by
    have d : k ∣ n := (mem_filter.mp hn).2 ▸ radical_dvd_self (a := n)
    apply Nat.mem_divisors.mpr
    refine ⟨?_, by positivity⟩
    rw [← Nat.mul_dvd_mul_iff_left hk, mul_comm k, mul_comm k, ← pow_succ]
    exact (mul_dvd_mul_left (M/n) d).trans (dvd_of_eq (Nat.div_mul_cancel (dvdM n hn)))
  rw [groupMass, mul_sum]
  calc
    _ ≤ ∑ i ∈ (k^z).divisors, (i.totient:ℝ) / (↑(k^z:ℕ):ℝ) := by
      refine sum_inject (f := fun n => M/n) small inj ?_ (fun i _ => by positivity)
      intro n hn
      have h := totient_proportional (rel n hn)
      rw [Nat.cast_div_charZero (dvdM n hn)] at h
      have hp : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
      apply le_of_eq
      rw [show M = k^z*k from pow_succ k z, Nat.cast_mul] at h
      field_simp at h ⊢
      rw [show M = k^z*k from pow_succ k z]
      exact h
    _ = 1 := by
      rw [← sum_div, ← Nat.cast_sum, Nat.sum_totient, div_self (by positivity)]

def mu (d : ℕ) : ℝ := ArithmeticFunction.moebius d

lemma mu_abs (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  rw [← Int.cast_abs]
  exact_mod_cast abs_moebius_le_one (n := d)

lemma mu_rad (n : ℕ) : mu (radical n)^2 = 1 := by
  unfold mu
  exact_mod_cast moebius_sq_eq_one_of_squarefree (squarefree_radical (a := n))

/-- Invert the multiple sum on a single divisor lattice. -/
lemma delta {k l : ℕ} (hk : 0 < k) (_hl : 0 < l) :
    (∑ d ∈ k.divisors, mu (k/d) * (if l ∣ d then 1 else 0)) =
       if k = l then 1 else 0 := by
  have t : ∀ n > 0, ∑ i ∈ Nat.divisors n, (if i = l then (1:ℝ) else 0) =
      (if l ∣ n then 1 else 0) := by
    intro n h
    simp [sum_ite_eq', Nat.mem_divisors, h.ne']
  have r := (sum_eq_iff_sum_mul_moebius_eq (f := fun i => if i = l then (1:ℝ) else 0)
    (g := fun i => if l ∣ i then 1 else 0)).mp t k hk
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (ArithmeticFunction.moebius a : ℝ) *
    (if l ∣ b then 1 else 0))] at r
  exact r

def term (n d : ℕ) : ℝ :=
  if d ∣ radical n then mu (radical n / d) * (mu (radical n) / n) else 0

lemma gcd_expand {d e z : ℕ} (hd : d ∈ seg z) :
    ((Nat.gcd d e):ℝ) =
      ∑ l ∈ seg z, (l.totient:ℝ) * (if l ∣ d then 1 else 0) * (if l ∣ e then 1 else 0) := by
  have gp := Nat.gcd_pos_of_pos_left e (show 0 < d from (mem_Icc.mp hd).1)
  have filt : (seg z).filter (fun l => l ∣ d.gcd e) = (d.gcd e).divisors := by
    ext l
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, gp.ne'⟩, fun h => ⟨mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos h.1 gp, (Nat.le_of_dvd gp h.1).trans
        ((Nat.gcd_le_left e (mem_Icc.mp hd).1).trans (mem_Icc.mp hd).2)⟩,h.1⟩⟩
  calc
    _ = ∑ l ∈ (d.gcd e).divisors, (l.totient:ℝ) := by rw [← Nat.cast_sum, Nat.sum_totient]
    _ = _ := by
      rw [← filt, sum_filter]
      apply sum_congr rfl
      intro l _
      by_cases h : l ∣ d <;> by_cases h' : l ∣ e <;> simp [Nat.dvd_gcd_iff,h,h']

lemma count_nat (a b m v : ℕ) (hm : 0 < m) (hab : a ≤ b) :
    |(((Ioc a b).filter fun n => n ≡ v [MOD m]).card:ℝ) -
      ((b:ℝ)-a)/m| ≤ 1 := by
  let s := (Ioc a b).filter fun n => n ≡ v [MOD m]
  let l := ((a:ℚ)-v)/m
  let u := ((b:ℚ)-v)/m
  have hl : l ≤ u := by unfold l u; gcongr
  have h : (s.card : ℤ) = ⌊u⌋ - ⌊l⌋ :=
    (Nat.Ioc_filter_modEq_card a b hm v).trans (max_eq_left (sub_nonneg.mpr (Int.floor_mono hl)))
  have h' : (s.card:ℚ) = ↑⌊u⌋ - (⌊l⌋:ℚ) := by exact_mod_cast h
  have hh : |(s.card:ℚ) - ((b:ℚ)-a)/m| ≤ 1 := by
    have e : ((b:ℚ)-a)/m = u-l := by unfold u l; ring
    rw [e,h',abs_le]
    constructor <;> linarith [Int.floor_le u, Int.floor_le l, Int.lt_floor_add_one l, Int.lt_floor_add_one u]
  have hr := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at hr
  exact hr

end WilsonInterval.Sieve
end
end Kernel
end

section
open Finset Real
noncomputable section
namespace WilsonForty
def halfFree (x : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊2*x⌋₊).filter fun p : ℕ => x < p ∧ chi p = -1

lemma halfFree_iff {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ halfFree x ↔ p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ 2*x ∧ chi p = -1 := by
  rw [halfFree,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff (by positivity)]
  tauto

end WilsonForty
end
end

section
/-!
# A sieve that omits the prime divisors of the progression modulus

Use the same harmonic decomposition as in the interval argument, keeping
only the integers coprime to the progression modulus. The summands are
grouped by squarefree kernel. Removing a prime q preserves at least (q-1)/q
of the harmonic mass even when the upper limit is small.
-/
open Finset UniqueFactorizationMonoid WilsonInterval.Sieve
noncomputable section
namespace WilsonAP

def pool (m z : ℕ) := (seg z).filter fun n => m.Coprime n
def harmonic (m z : ℕ) := ∑ n ∈ pool m z, (n:ℝ)⁻¹

lemma pool_mem {m z n : ℕ} (hn : n ∈ pool m z) : 0 < n ∧ n ≤ z ∧ m.Coprime n := by
  change 1 ≤ n ∧ n ≤ z ∧ m.Coprime n
  simpa only [pool,seg,mem_filter,mem_Icc,and_assoc] using hn

lemma pool_div {m z n d : ℕ} (hn : n ∈ pool m z) (h : d ∣ n) : d ∈ pool m z := by
  obtain ⟨hp,hz,hc⟩ := pool_mem hn
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h hp,(Nat.le_of_dvd hp h).trans hz⟩,
    hc.of_dvd_right h⟩

lemma harm_pos (m : ℕ) {z : ℕ} (hz : 1 ≤ z) : 0 < harmonic m z := by
  apply sum_pos
  · intro n hn
    exact inv_pos.mpr (by exact_mod_cast (pool_mem hn).1)
  · exact ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hz⟩,Nat.coprime_one_right _⟩⟩

lemma harm_one (z : ℕ) : harmonic 1 z = H z := by simp [harmonic,pool,H]

lemma remove_prime (m z : ℕ) {p : ℕ} (hp : p.Prime) :
    (1 - 1/(p:ℝ))*harmonic m z ≤ harmonic (m*p) z := by
  let v := (pool m z).filter (fun n => p ∣ n)
  have e : (pool m z).filter (fun n => ¬ p ∣ n) = pool (m*p) z := by
    ext n
    simp only [pool,mem_filter,Nat.coprime_mul_iff_left,hp.coprime_iff_not_dvd,and_assoc]
  have part : (∑ n ∈ v, (n:ℝ)⁻¹) + harmonic (m*p) z = harmonic m z := by
    simpa only [harmonic,← e,v] using sum_filter_add_sum_filter_not (pool m z) (p ∣ ·)
      (fun n => (n:ℝ)⁻¹)
  have div (n : ℕ) (hn : n ∈ v) : p ∣ n := (mem_filter.mp hn).2
  have cap : ∑ n ∈ v, (n:ℝ)⁻¹ ≤ (1/(p:ℝ))*harmonic m z := by
    unfold harmonic
    rw [mul_sum]
    refine sum_inject (f := fun n => n/p) ?_ ?_ ?_ (fun _ _ => by positivity)
    · intro n hn
      exact pool_div (mem_filter.mp hn).1 (Nat.div_dvd_of_dvd (div n hn))
    · intro i hi j hj
      exact (Nat.div_left_inj (div _ hi) (div _ hj)).mp
    · intro n hn
      rw [Nat.cast_div_charZero (div _ hn),inv_div]
      have np := (pool_mem (mem_filter.mp hn).1).1
      have pp := hp.pos
      exact le_of_eq (by field_simp)
  linarith only [part,cap]

lemma forty (z : ℕ) : 0.4*H z ≤ harmonic 40 z := by
  have a := remove_prime 1 z Nat.prime_two
  have b := remove_prime 2 z (by decide : Nat.Prime 5)
  have e : pool 40 z = pool (2*5) z := by
    ext n
    rw [show 40 = 2^3 * 5 by decide]
    simp only [pool,mem_filter,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (by decide : 0 < 3)]
  have eq : harmonic 40 z = harmonic (2*5) z := by rw [harmonic,harmonic,e]
  rw [harm_one,one_mul] at a
  rw [eq]
  push_cast at a b
  linarith only [a,b]

def group (m z l : ℕ) := ∑ n ∈ pool m z with radical n = l, (n:ℝ)⁻¹

lemma group_sum (m z : ℕ) : ∑ l ∈ seg z, group m z l = harmonic m z :=
  sum_fiberwise_of_maps_to (g := radical) (fun _ hn => label_mem (mem_filter.mp hn).1) _

lemma group_cap (m z : ℕ) {l : ℕ} (hl : 0 < l) : (l.totient:ℝ)*group m z l ≤ 1 := by
  have sub : (pool m z).filter (fun n => radical n = l) ⊆
      (seg z).filter (fun n => radical n = l) :=
    filter_subset_filter _ (filter_subset _ _)
  have e : group m z l ≤ groupMass z l :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
  exact (mul_le_mul_of_nonneg_left e (by positivity)).trans (label_cap hl)

def coef (m z d : ℕ) := (d:ℝ) * ∑ n ∈ pool m z, term n d

lemma coef_one (m z : ℕ) : coef m z 1 = harmonic m z := by
  simp only [coef,Nat.cast_one,one_mul,harmonic]
  refine sum_congr rfl fun n _ => ?_
  rw [term, if_pos (one_dvd _), Nat.div_one, ← mul_div_assoc, ← sq, mu_rad, one_div]

lemma coef_support {m z d : ℕ} (h : ¬ m.Coprime d) : coef m z d = 0 := by
  have he (n : ℕ) (hn : n ∈ pool m z) : term n d = 0 := by
    rw [term,if_neg]
    exact fun hd => h ((pool_mem hn).2.2.of_dvd_right (hd.trans radical_dvd_self))
  rw [coef,sum_eq_zero he,mul_zero]

lemma coef_le (m z : ℕ) {d : ℕ} (hd : 0 < d) : |coef m z d| ≤ harmonic m z := by
  let s := (pool m z).filter fun n => d ∣ radical n
  have hdiv (n) (hn : n ∈ s) : d ∣ n := dvd_trans (mem_filter.mp hn).2 radical_dvd_self
  rw [coef, show (∑ n ∈ pool m z, term n d) =
    ∑ n ∈ s, mu (radical n / d) * (mu (radical n) / n) by simp only [s,term,sum_filter],mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold harmonic
  refine sum_inject (f := fun n => n/d) ?_ ?_ ?_ (fun _ _ => by positivity)
  · intro n hn
    exact pool_div (mem_filter.mp hn).1 (Nat.div_dvd_of_dvd (hdiv _ hn))
  · intro i hi j hj
    exact (Nat.div_left_inj (hdiv _ hi) (hdiv _ hj)).mp
  · intro n hn
    rw [Nat.cast_div_charZero (hdiv _ hn),inv_div,abs_mul,abs_mul,abs_div,
      Nat.abs_cast,Nat.abs_cast]
    calc
      _ ≤ (d:ℝ)*(1*(1/n)) := by gcongr <;> apply mu_abs
      _ = _ := by ring

lemma invert (m : ℕ) {l z : ℕ} (hl : 0 < l) :
    (∑ d ∈ seg z, if l ∣ d then coef m z d / d else 0) = mu l * group m z l := by
  have aux (d) (hd : d ∈ seg z) :
      (if l ∣ d then coef m z d / d else 0) =
      ∑ n ∈ pool m z, term n d * (if l ∣ d then 1 else 0) := by
    have h : 0 < d := (mem_Icc.mp hd).1
    rw [coef, mul_div_cancel_left₀ _ (by positivity), ← sum_mul]
    split <;> simp
  rw [sum_congr rfl aux, sum_comm, group, sum_filter, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  let k := radical n
  have hk : 0 < k := Nat.pos_of_ne_zero radical_ne_zero
  have sub : k.divisors ⊆ seg z := by
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp (label_mem (mem_filter.mp hn).1)).2⟩
  rw [← sum_subset sub (by
    intro d _ h
    have : ¬ d ∣ radical n := fun e => h (Nat.mem_divisors.mpr ⟨e,hk.ne'⟩)
    simp [term, this])]
  calc
    _ = (∑ d ∈ k.divisors, mu (k/d) * (if l ∣ d then 1 else 0)) * (mu k / n) := by
      rw [sum_mul]
      refine sum_congr rfl fun d hd => ?_
      rw [term, if_pos (Nat.dvd_of_mem_divisors hd)]
      dsimp [k]; ring
    _ = _ := by
      rw [delta hk hl]
      by_cases h : k = l
      · change radical n = l at h
        simp [k,h,div_eq_mul_inv]
      · simp [k] at h ⊢
        simp [h]

def component (m z l d : ℕ) : ℝ := if l ∣ d then coef m z d / d else 0

lemma entry (m : ℕ) {z d e : ℕ} (hd : d ∈ seg z) (he : e ∈ seg z) :
    coef m z d * coef m z e / (d.lcm e:ℝ) =
    ∑ l ∈ seg z, (l.totient:ℝ) * component m z l d * component m z l e := by
  have pd : 0 < d := (mem_Icc.mp hd).1
  have pe : 0 < e := (mem_Icc.mp he).1
  have pl := Nat.lcm_pos pd pe
  have eq : ((d.gcd e:ℕ):ℝ)* ↑(d.lcm e) = (d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
  calc
    _ = (d.gcd e:ℝ) * (coef m z d / d) * (coef m z e / e) := by
      field_simp
      linear_combination -coef m z d * coef m z e * eq
    _ = _ := by
      rw [gcd_expand hd, sum_mul, sum_mul]
      apply sum_congr rfl
      intro l _
      unfold component
      split_ifs <;> ring

lemma quadratic (m z : ℕ) :
    ∑ d ∈ seg z, ∑ e ∈ seg z, coef m z d * coef m z e / (d.lcm e:ℝ) ≤ harmonic m z := by
  calc
    _ = ∑ d ∈ seg z, ∑ e ∈ seg z, ∑ l ∈ seg z, (l.totient:ℝ) * component m z l d * component m z l e :=
      sum_congr rfl fun _ hd => sum_congr rfl fun _ he => entry m hd he
    _ = ∑ l ∈ seg z, (l.totient:ℝ) * (∑ d ∈ seg z, component m z l d)^2 := by
      rw [sum_congr rfl (fun d _ => sum_comm (s := seg z) (t := seg z)
        (f := fun e l => (l.totient:ℝ) * component m z l d * component m z l e)), sum_comm]
      apply sum_congr rfl
      intro l _
      simp only [sq, ← mul_assoc, mul_sum, sum_mul]
      exact sum_comm
    _ ≤ ∑ l ∈ seg z, group m z l := by
      apply sum_le_sum
      intro l hl
      have lp : 0 < l := (mem_Icc.mp hl).1
      have h0 : 0 ≤ group m z l := sum_nonneg fun _ _ => by positivity
      have hm := sq_le_sq.mpr (show |mu l| ≤ |(1:ℝ)| by simpa using mu_abs l)
      unfold component
      rw [invert m lp, mul_pow]
      calc
        _ ≤ (l.totient:ℝ) * (1^2 * group m z l ^ 2) := by gcongr
        _ = ((l.totient:ℝ) * group m z l) * group m z l := by ring
        _ ≤ group m z l := mul_le_of_le_one_left h0 (group_cap m z lp)
    _ = harmonic m z := group_sum m z

end WilsonAP
end
end

section
/-! # A dyadic upper sieve in one specified progression -/
open Finset WilsonInterval.Sieve
noncomputable section
namespace WilsonAP

def progression (x : ℝ) (m a : ℕ) := (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter fun n => n ≡ a [MOD m]

lemma rounded {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m) (v : ℕ) :
    |(((Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter fun n => n ≡ v [MOD m]).card:ℝ) - x/m| ≤ 2 := by
  have h := count_nat ⌊x⌋₊ ⌊2*x⌋₊ m v hm (Nat.floor_mono (by linarith))
  have haux : |((⌊2*x⌋₊:ℝ) - ⌊x⌋₊)/m - x/m| ≤ 1 := by
    rw [← sub_div, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity), abs_le]
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    constructor <;> linarith [Nat.floor_le hx, Nat.floor_le (show 0 ≤ 2*x by positivity),
      Nat.lt_floor_add_one x, Nat.lt_floor_add_one (2*x)]
  exact (abs_sub_le _ _ _).trans ((add_le_add h haux).trans (by norm_num))

lemma simultaneous {x : ℝ} (hx : 0 ≤ x) {m d e : ℕ} (a : ℕ)
    (hm : 0 < m) (hd : 0 < d) (he : 0 < e) (cd : m.Coprime d) (ce : m.Coprime e) :
    |(((progression x m a).filter fun n => d ∣ n ∧ e ∣ n).card:ℝ)
        - x/m / (d.lcm e:ℝ)| ≤ 2 := by
  have hc : m.Coprime (d.lcm e) :=
    (cd.mul_right ce).of_dvd_right (Nat.lcm_dvd_mul d e)
  obtain ⟨v,h1,h0⟩ := Nat.chineseRemainder hc a 0
  have eq : ((progression x m a).filter fun n => d ∣ n ∧ e ∣ n) =
      ((Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter fun n => n ≡ v [MOD m * d.lcm e]) := by
    ext n
    simp only [progression,mem_filter,← Nat.modEq_and_modEq_iff_modEq_mul hc,
      ← Nat.lcm_dvd_iff,and_assoc]
    simp only [← Nat.modEq_zero_iff_dvd]
    exact and_congr_right fun _ => ⟨fun h => ⟨h.1.trans h1.symm,h.2.trans h0.symm⟩,
      fun h => ⟨h.1.trans h1,h.2.trans h0⟩⟩
  rw [eq]
  simpa only [Nat.cast_mul,div_mul_eq_div_div] using
    rounded hx (Nat.mul_pos hm (Nat.lcm_pos hd he)) v

def entryAt (m z n d : ℕ) : ℝ := if d ∣ n then coef m z d else 0
def weight (m z n : ℕ) := (∑ d ∈ seg z, entryAt m z n d)^2

lemma weight_prime (m : ℕ) {z p : ℕ} (hz : 1 ≤ z) (hp : p.Prime) (hl : z < p) :
    weight m z p = harmonic m z ^ 2 := by
  unfold weight
  rw [sum_eq_single_of_mem 1 (show 1 ∈ seg z from mem_Icc.mpr ⟨le_rfl,hz⟩)]
  · simp only [entryAt,one_dvd,if_true,coef_one]
  intro d hd hn
  rw [entryAt, if_neg]
  intro h
  have := (mem_Icc.mp hd).2
  exact hl.not_ge (((hp.eq_one_or_self_of_dvd d h).resolve_left hn).symm.le.trans this)

lemma offDiag {x : ℝ} (hx : 0 ≤ x) {m z d e : ℕ} (a : ℕ) (hm : 0 < m)
    (hz : 1 ≤ z) (hd : d ∈ seg z) (he : e ∈ seg z) :
    ∑ n ∈ progression x m a, entryAt m z n d * entryAt m z n e ≤
      (x/m) * (coef m z d * coef m z e / (d.lcm e:ℝ)) + 2 * harmonic m z ^ 2 := by
  let c := ((progression x m a).filter fun n => d ∣ n ∧ e ∣ n).card
  have eq : (∑ n ∈ progression x m a, entryAt m z n d * entryAt m z n e) =
      (c:ℝ) * (coef m z d * coef m z e) := by
    unfold c entryAt
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases u : d ∣ n <;> by_cases v : e ∣ n <;> simp [u,v]
  rw [eq]
  by_cases cd : m.Coprime d
  · by_cases ce : m.Coprime e
    · have dp := (mem_Icc.mp hd).1
      have ep := (mem_Icc.mp he).1
      have h := simultaneous hx a hm dp ep cd ce
      change |(c:ℝ) - x/m/(d.lcm e:ℝ)| ≤ 2 at h
      have bound : ((c:ℝ) - x/m/(d.lcm e:ℝ)) * (coef m z d * coef m z e)
          ≤ 2 * harmonic m z ^ 2 := by
        apply (le_abs_self _).trans
        rw [abs_mul,abs_mul,sq]
        have := harm_pos m hz
        gcongr
        · exact coef_le m z dp
        · exact coef_le m z ep
      simp only [div_eq_mul_inv] at bound ⊢
      linarith only [bound]
    · simp only [coef_support ce,mul_zero,zero_div,zero_add]
      positivity
  · simp only [coef_support cd,zero_mul,mul_zero,zero_div,zero_add]
    positivity

theorem sieve {x : ℝ} (hx : 0 ≤ x) {m a z : ℕ} (hm : 0 < m)
    (hz : 1 ≤ z) {s : Finset ℕ} (sub : s ⊆ progression x m a)
    (prime : ∀ p ∈ s, p.Prime ∧ z < p) :
    (s.card:ℝ) ≤ x/m / harmonic m z + 2*(z:ℝ)^2 := by
  have hH := harm_pos m hz
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hH)
  calc
    _ = ∑ n ∈ s, weight m z n := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun p hp => (weight_prime m hz (prime _ hp).1 (prime _ hp).2).symm
    _ ≤ ∑ n ∈ progression x m a, weight m z n :=
      sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => sq_nonneg _)
    _ = ∑ d ∈ seg z, ∑ e ∈ seg z, ∑ n ∈ progression x m a, entryAt m z n d * entryAt m z n e := by
      simp only [weight,sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ d ∈ seg z, ∑ e ∈ seg z,
        ((x/m) * (coef m z d * coef m z e / (d.lcm e:ℝ)) + 2 * harmonic m z ^ 2) :=
      sum_le_sum fun _ hd => sum_le_sum fun _ he => offDiag hx a hm hz hd he
    _ = (x/m)*(∑ d ∈ seg z, ∑ e ∈ seg z, coef m z d * coef m z e / (d.lcm e:ℝ)) +
          2*(z:ℝ)^2*harmonic m z^2 := by
      simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,seg,Nat.card_Icc,
        Nat.add_sub_cancel]
      ring
    _ ≤ (x/m) * harmonic m z + 2*(z:ℝ)^2*harmonic m z^2 := by gcongr; exact quadratic m z
    _ = _ := by field_simp

end WilsonAP
end
end

section
/-!
# Count admissible predecessor divisibilities after the quadratic test

For r different from 5, each of the eight nonsquare classes modulo 40
and p=1 modulo r gives a single progression modulo 40*r.
For r=5 there are two progressions modulo 40.
-/
open Finset Real WilsonForty WilsonInterval WilsonInterval.Sieve
noncomputable section
namespace WilsonAP

def classes (r : ℕ) : Finset ℕ :=
  if r=5 then {11,21} else {7,11,17,19,21,23,29,33}

def modulus (r : ℕ) := if r=5 then 40 else 40*r

def marked (x : ℝ) (r : ℕ) := (halfFree x).filter (fun p => r ∣ p-1)

lemma class_mem {p r : ℕ} (h : chi p = -1) (hp : 1 ≤ p) (hd : r ∣ p-1) :
    p%40 ∈ classes r := by
  have f : ∀ a : Fin 40, chi a.val = -1 → a.val ∈ classes 7 := by decide +kernel
  have g : ∀ a : Fin 40, chi a.val = -1 → a.val%5=1 → a.val ∈ classes 5 := by decide +kernel
  rw [chi_mod] at h
  by_cases e : r=5
  · subst r
    apply g ⟨p%40,Nat.mod_lt _ (by decide)⟩ h
    change p%40%5 = 1
    rw [Nat.mod_mod_of_dvd p (by decide : 5 ∣ 40)]
    have b : 1 ≡ p [MOD 5] := (Nat.modEq_iff_dvd' hp).mpr hd
    exact b.symm
  · have a := f ⟨p%40,Nat.mod_lt _ (by decide)⟩ h
    simpa [classes,e] using a

lemma num_classes (r : ℕ) : (classes r).card ≤ 8 := by
  by_cases h : r=5
  · subst r; decide
  · rw [classes,if_neg h]; decide

lemma mpos {r : ℕ} (hr : r.Prime) : 0 < modulus r := by
  have := hr.pos
  unfold modulus
  split <;> positivity

lemma same {x : ℝ} (hx : 0 ≤ x) {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    {p q : ℕ} (hp : p ∈ marked x r) (hq : q ∈ marked x r) (h : p%40=q%40) :
    p ≡ q [MOD modulus r] := by
  by_cases he : r = 5
  · rw [modulus,if_pos he]; exact h
  have co : Nat.Coprime 40 r := by
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    rw [show 40 = 2^3*5 by decide]
    intro hd
    rcases hr.dvd_mul.mp hd with a|a
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hr.dvd_of_dvd_pow a)
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) a
      omega
  have step (u : ℕ) (hu : u ∈ marked x r) : 1 ≡ u [MOD r] := by
    obtain ⟨hb,hd⟩ := mem_filter.mp hu
    exact (Nat.modEq_iff_dvd' ((halfFree_iff hx).mp hb).1.one_le).mpr hd
  rw [modulus,if_neg he,← Nat.modEq_and_modEq_iff_modEq_mul co]
  exact ⟨h,(step p hp).symm.trans (step q hq)⟩

lemma factor {r : ℕ} (hr : r.Prime) (z : ℕ) :
    ((classes r).card:ℝ)*2*(r-1:ℝ)*H z ≤ (modulus r:ℝ)*harmonic (modulus r) z := by
  by_cases h : r=5
  · subst r
    rw [show (classes 5).card = 2 by decide, show modulus 5 = 40 by decide]
    push_cast
    linarith only [forty z]
  have rp : (1:ℝ) ≤ r := by exact_mod_cast hr.one_le
  have c : (classes r).card = 8 := by rw [classes,if_neg h];decide
  rw [c,modulus,if_neg h,Nat.cast_mul]
  push_cast
  have a := remove_prime 40 z hr
  have b := mul_le_mul_of_nonneg_left (forty z) (show 0 ≤ (r:ℝ)-1 by linarith)
  have e : (r:ℝ)*(1 - 1/(r:ℝ)) = r-1 := by
    have rr := hr.pos
    field_simp
  have d := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg r)
  rw [← mul_assoc,e] at d
  linarith only [b,d]

theorem marked_bound {x : ℝ} (hx : 0 ≤ x) {r z : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (hz : 1 ≤ z) (hzx : (z:ℝ) ≤ x) :
    ((marked x r).card:ℝ) ≤ x / (2*(r-1:ℝ)*H z) + 16*(z:ℝ)^2 := by
  let s := marked x r
  let m := modulus r
  have hm := mpos hr
  have hp := harm_pos m hz
  have hH : 0 < H z := (harm_one z) ▸ harm_pos 1 hz
  have rp : (1:ℝ) < r := by exact_mod_cast hr.one_lt
  let fibre := fun a : ℕ => s.filter fun p => p%40 = a
  have per (a : ℕ) : ((fibre a).card:ℝ) ≤ x/m / harmonic m z + 2*(z:ℝ)^2 := by
    rcases (fibre a).eq_empty_or_nonempty with he|⟨q,hq⟩
    · rw [he,card_empty,Nat.cast_zero]; positivity
    have step (p : ℕ) (h : p ∈ fibre a) : p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ 2*x ∧ chi p = -1 :=
      (halfFree_iff hx).mp (mem_filter.mp (mem_filter.mp h).1).1
    apply sieve (a := q) hx hm hz
    · intro p h
      obtain ⟨_,lo,hi,_⟩ := step p h
      obtain ⟨a1,a2⟩ := mem_filter.mp h
      obtain ⟨b1,b2⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hx).mpr lo,
        (Nat.le_floor_iff (by positivity)).mpr hi⟩,same hx hr hr5 a1 b1 (a2.trans b2.symm)⟩
    · intro p h
      exact ⟨(step p h).1,by exact_mod_cast hzx.trans_lt (step p h).2.1⟩
  have eq : (s.card:ℝ) = ∑ a ∈ classes r, ((fibre a).card:ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    symm
    refine card_eq_sum_card_fiberwise (f := fun p : ℕ => p%40) ?_ |>.symm
    intro p h
    obtain ⟨hb,hd⟩ := mem_filter.mp h
    have st := (halfFree_iff hx).mp hb
    exact class_mem st.2.2.2 st.1.one_le hd
  change (s.card:ℝ) ≤ _
  apply eq.le.trans
  apply (sum_le_sum fun a _ => per a).trans
  rw [sum_const,nsmul_eq_mul,mul_add]
  apply add_le_add
  · rw [← div_mul_eq_div_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have f : (classes r).card * (2 : ℝ)*(r-1:ℝ)*H z ≤ (m:ℝ)*harmonic m z := factor hr z
    linarith only [mul_le_mul_of_nonneg_left f hx]
  · have c : ((classes r).card:ℝ) ≤ 8 := by exact_mod_cast num_classes r
    linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg (z:ℝ))]

end WilsonAP
end
end

section
/-!
# The cost of prime divisors of the predecessor
The sieve can go deeper for the smallest exponents. For the other
exponents the reciprocal-sum argument will absorb the larger constant.
-/
open Finset Real WilsonForty WilsonInterval WilsonInterval.Sieve
noncomputable section
namespace WilsonAP

lemma log_dyad {L : ℝ} (hl : 1100 ≤ L) : log (2*exp L) ≤ 1.001*L := by
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
  linarith [log_two_lt_d9]

lemma spare {L : ℝ} (hl : 1100 ≤ L) : 20000*L ≤ exp (0.02*L) := by
  have e : 32 ≤ exp (5:ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [exp_one_gt_d9]) 5
    rw [← exp_nat_mul] at h
    norm_num at h
    exact h
  have v := linear_exp hl (show 0.013*L ≤ 0.02*L-5 by linarith)
  have t := mul_le_mul e v (by linarith) (exp_pos _).le
  rw [← exp_add,show 5+(0.02*L-5) = 0.02*L by ring] at t
  linarith

lemma rounding {L a b : ℝ} (hl : 1100 ≤ L) (h : 2*a+b ≤ 0.98)
    {r : ℕ} (hr : (r:ℝ) ≤ exp (b*L)) :
    16*(⌊exp (a*L)⌋₊:ℝ)^2 * (1.001*L) * (r-1:ℝ) ≤ 0.001*exp L := by
  have lp : 0 < L := by linarith
  calc
    _ ≤ 16*exp (a*L)^2*(1.001*L)*exp (b*L) := by
      apply (mul_le_mul_of_nonneg_left (sub_le_self (r:ℝ) zero_le_one) (by positivity)).trans
      gcongr
      exact Nat.floor_le (exp_pos _).le
    _ = exp ((2*a+b)*L)*(16.016*L) := by
      rw [show (2*a+b)*L=a*L+a*L+b*L by ring,exp_add,exp_add]
      ring
    _ ≤ exp (0.98*L)*(0.001*exp (0.02*L)) := by
      apply mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h lp.le)) _
        (by positivity) (exp_pos _).le
      linarith [spare hl]
    _ = _ := by rw [mul_left_comm,← exp_add,show 0.98*L+0.02*L=L by ring]

lemma generic_marked {L a b c : ℝ} (hl : 1100 ≤ L) (ha : 0 < a) (hu : a ≤ 1)
    (h : 2*a+b ≤ 0.98) (hc : 1.001/(2*a)+0.001 ≤ c)
    {r : ℕ} (pr : r.Prime) (hr : 5 ≤ r) (hi : (r:ℝ) ≤ exp (b*L)) :
    mass (marked (exp L) r) ≤ c*exp L/((r:ℝ)-1) := by
  let z := ⌊exp (a*L)⌋₊
  have lp : 0 < L := by linarith
  have rp : (1:ℝ) < r := by exact_mod_cast pr.one_lt
  have hz : 1 ≤ z := (Nat.one_le_floor_iff _).mpr (one_le_exp (by positivity))
  have zx : (z:ℝ) ≤ exp L := (Nat.floor_le (exp_pos _).le).trans
    (exp_le_exp.mpr (mul_le_of_le_one_left lp.le hu))
  have cnt := marked_bound (exp_pos L).le pr hr hz zx
  have hh : a*L ≤ H z := by
    simpa only [log_exp,z] using H_lower (exp_pos (a*L)).le
  have main : exp L / (2*((r:ℝ)-1)*H z) * (1.001*L) * (r-1:ℝ)
      ≤ 1.001/(2*a)*exp L := by
    calc
      _ ≤ exp L / (2*((r:ℝ)-1)*(a*L)) * (1.001*L) * (r-1:ℝ) := by gcongr
      _ = _ := by field_simp [show (r:ℝ)-1 ≠ 0 by linarith]
  have wt : mass (marked (exp L) r) ≤ ((marked (exp L) r).card:ℝ)*(1.001*L) := by
    unfold mass
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have t := (halfFree_iff (exp_pos _).le).mp (mem_filter.mp hp).1
    exact (log_le_log ((exp_pos _).trans t.2.1) t.2.2.1).trans (log_dyad hl)
  apply (wt.trans (mul_le_mul_of_nonneg_right cnt (by positivity))).trans
  rw [le_div_iff₀ (by positivity),add_mul,add_mul]
  have e : 16*(z:ℝ)^2 * (1.001*L) * (r-1:ℝ) ≤ 0.001*exp L := rounding hl h hi
  linarith only [main,e,mul_le_mul_of_nonneg_right hc (exp_pos L).le]

theorem marked_small {L : ℝ} (hl : 1100 ≤ L) {r : ℕ} (pr : r.Prime)
    (hr : 5 ≤ r) (hi : r ≤ 1000) :
    mass (marked (exp L) r) ≤ 1.05*exp L/(r-1:ℝ) := by
  apply generic_marked (a:=0.48) (b:=0.02) hl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) pr hr
  have h : (r:ℝ) ≤ 1000 := by exact_mod_cast hi
  linarith [spare hl]

theorem marked_wide {L : ℝ} (hl : 1100 ≤ L) {r : ℕ} (pr : r.Prime)
    (hr : 5 ≤ r) (hi : (r:ℝ) ≤ exp (0.504*L)) :
    mass (marked (exp L) r) ≤ 2.11*exp L/(r-1:ℝ) :=
  generic_marked (a:=0.238) (b:=0.504) hl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) pr hr hi

end WilsonAP
end
end

section
/-!
# Working up to twice the number of words

Discard the short right edge where a composite may still cover all
the words, and all failures at exponents above the small range.
Neither discard uses an assumption on prime distribution.
-/
open Finset Real WilsonInterval WilsonForty WilsonAP RosetteOrder
noncomputable section
namespace WilsonDyad
open Classical

def edge (x : ℝ) := (halfFree x).filter fun p : ℕ => 2*x < ((p+p.sqrt:ℕ):ℝ)
def working (x : ℝ) := (halfFree x).filter fun p : ℕ =>
  ((p+p.sqrt:ℕ):ℝ) ≤ 2*x ∧ Full p 10

lemma edge_card {L : ℝ} (hl : 1100 ≤ L) :
    ((edge (exp L)).card:ℝ) ≤ 3*exp (L/2) := by
  let N := ⌊2*exp L⌋₊
  have hit (p : ℕ) (hp : p ∈ edge (exp L)) : p ≤ N ∧ N < p+p.sqrt := by
    obtain ⟨h,k⟩ := mem_filter.mp hp
    exact ⟨(Nat.le_floor_iff (by positivity)).mpr ((halfFree_iff (exp_pos _).le).mp h).2.2.1,
      (Nat.floor_lt (by positivity)).mpr k⟩
  have le : (edge (exp L)).card ≤ (Finset.range (N.sqrt+1)).card := by
    refine card_le_card_of_injOn (fun p : ℕ => N-p) ?_ ?_
    · intro p hp
      obtain ⟨a,b⟩ := hit p hp
      have := Nat.sqrt_le_sqrt a
      apply mem_range.mpr
      change N-p < N.sqrt+1
      omega
    · intro p hp q hq he
      have a := (hit p hp).1
      have b := (hit q hq).1
      change N-p = N-q at he
      omega
  rw [card_range] at le
  have e : exp (L/2)^2 = exp L := by rw [sq,← exp_add,add_halves]
  have up : (↑N.sqrt:ℝ) ≤ 2*exp (L/2) := by
    have b : (↑N.sqrt:ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
    have t : (N:ℝ) ≤ 2*exp L := Nat.floor_le (by positivity)
    nlinarith only [e,b,t,exp_pos L,Nat.cast_nonneg (α:=ℝ) N.sqrt,exp_pos (L/2)]
  have a : ((edge (exp L)).card:ℝ) ≤ N.sqrt + (1:ℝ) := by exact_mod_cast le
  linarith only [a,up,one_le_exp (show 0 ≤ L/2 by linarith)]

lemma edge_bound {L : ℝ} (hl : 1100 ≤ L) :
    mass (edge (exp L)) ≤ 0.001*exp L := by
  have b : 20000*L ≤ exp (L/2) :=
    (spare hl).trans (exp_le_exp.mpr (by linarith))
  calc
    _ ≤ ∑ _p ∈ edge (exp L), 1.001*L := by
      apply sum_le_sum
      intro p hp
      have t := (halfFree_iff (exp_pos _).le).mp (mem_filter.mp hp).1
      exact (log_le_log ((exp_pos _).trans t.2.1) t.2.2.1).trans (log_dyad hl)
    _ = ((edge (exp L)).card:ℝ)*(1.001*L) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 3*exp (L/2)*(1.001*L) := mul_le_mul_of_nonneg_right (edge_card hl) (by linarith)
    _ ≤ 0.001*exp L := by
      have e : exp (L/2)^2 = exp L := by rw [sq,← exp_add,add_halves]
      linarith only [e,exp_pos L,mul_le_mul_of_nonneg_left b (exp_pos (L/2)).le]

def returns (x : ℝ) (a : ℕ) := (halfFree x).filter (fun p => p ∣ 10^a - 1)
def last (L : ℝ) :=
  (Icc 1 ⌊(2*exp L)/exp (0.504*L)⌋₊).biUnion (returns (exp L))

lemma mass_return {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : 1 ≤ a) :
    mass (returns x a) ≤ 3 * (a:ℝ) := by
  have hp : ∀ p ∈ returns x a, Nat.Prime p :=
    fun p h => ((halfFree_iff hx).mp (mem_filter.mp h).1).1
  have hd : ∏ p ∈ returns x a, p ∣ 10^a-1 :=
    prod_primes_dvd _ (fun p h => (hp p h).prime) fun _ h => (mem_filter.mp h).2
  have pos : 0 < (10:ℕ)^a - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))
  have hle : (∏ p ∈ returns x a, p) ≤ (10:ℕ)^a :=
    (Nat.le_of_dvd pos hd).trans (Nat.sub_le _ _)
  have h10 : log 10 ≤ 3 := by
    rw [log_le_iff_le_exp (by norm_num), show (3:ℝ) = (3:ℕ)*1 by norm_num, exp_nat_mul]
    nlinarith [show (2.7:ℝ)^3 ≤ exp 1 ^ 3 from pow_le_pow_left₀ (by norm_num)
      (by linarith [exp_one_gt_d9]) _]
  unfold mass wt
  rw [← Real.log_prod (fun p h => by exact_mod_cast (hp p h).ne_zero)]
  calc
    _ ≤ log ((10:ℝ)^a) := log_le_log (prod_pos fun p h => by exact_mod_cast (hp p h).pos)
      (by rw [← Nat.cast_prod]; exact_mod_cast hle)
    _ ≤ _ := by rw [log_pow]; nlinarith [Nat.cast_nonneg (α := ℝ) a]

lemma return_bound {x : ℝ} (hx : 0 ≤ x) (a : ℕ) :
    mass ((Icc 1 a).biUnion (returns x)) ≤ 3 * (a:ℝ)^2 := by
  apply (union_bound _ _).trans
  calc
    _ ≤ ∑ _i ∈ Icc 1 a, 3 * (a:ℝ) := sum_le_sum fun i hi =>
      (mass_return hx (mem_Icc.mp hi).1).trans (by gcongr; exact (mem_Icc.mp hi).2)
    _ = _ := by simp [Nat.card_Icc]; ring

lemma large_to_return {x z : ℝ} (hx : 10 < x) (hz : 0 < z)
    {p r : ℕ} (hp : p ∈ halfFree x) (hr : z < r) (hf : fails p r) :
    p ∈ (Icc 1 ⌊(2*x)/z⌋₊).biUnion (returns x) := by
  have h := (halfFree_iff (by linarith : 0 ≤ x)).mp hp
  have hr0 : 0 < r := by exact_mod_cast (hz.trans hr)
  let a := (p-1)/r
  have ha : r*a = p-1 := Nat.mul_div_cancel' hf.1
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun e => by
    rw [e, mul_zero] at ha
    have := h.1.two_le
    omega
  have hle : (a:ℝ) ≤ (2*x)/z := by
    apply (le_div_iff₀ hz).mpr
    calc
      _ ≤ (r:ℝ)*a := by rw [mul_comm]; gcongr
      _ ≤ (p:ℝ) := by exact_mod_cast (ha.le.trans (Nat.sub_le _ _))
      _ ≤ _ := h.2.2.1
  refine mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨ha0, (Nat.le_floor_iff (by positivity)).mpr hle⟩,
    mem_filter.mpr ⟨hp, ?_⟩⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide) : 1 ≤ (10:ℕ)^a), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, show (10:ZMod p)^a = 1 from hf.2, sub_self]

theorem last_bound {L : ℝ} (hl : 1100 ≤ L) :
    mass (last L) ≤ 0.003*exp L := by
  apply (return_bound (exp_pos L).le _).trans
  have h : 3*((2*exp L)/exp (0.504*L))^2 ≤ 0.003*exp L := by
    have hp : (4096:ℝ) ≤ exp (0.008*L) := by
      have h : (2:ℝ)^12 ≤ exp (0.008*L) := by
        nth_rw 1 [← exp_log (by norm_num : (0:ℝ)<2)]
        rw [← exp_nat_mul]
        apply exp_le_exp.mpr
        push_cast
        linarith [Real.log_two_lt_d9]
      norm_num at h ⊢
      exact h
    have hb : exp L*4096 ≤ exp (0.504*L)^2 := by
      apply (mul_le_mul_of_nonneg_left hp (exp_pos L).le).trans
      rw [← exp_add, sq, ← exp_add]
      exact le_of_eq (by ring_nf)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hb (exp_pos L).le]
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _) (by norm_num)

end WilsonDyad
end
end

section
/-!
# Adapting the interval to the explicit error in the Lean proof of Hooley's theorem

For L at least 1150 the small cutoff is exp(0.462 L). The product cutoff
remains exp(0.504 L). The two changes that leave room for a fourth power
of the logarithm are the nonsquare restriction and the nearly doubled
upper endpoint.
-/
open Finset Real WilsonInterval WilsonForty WilsonDyad WilsonAP WilsonElementary
noncomputable section
namespace WilsonEffective

def first (L : ℝ) := Nat.primesLE ⌊exp (0.462*L)⌋₊
def band (L : ℝ) := (Nat.primesLE ⌊exp (0.504*L)⌋₊).filter fun r : ℕ =>
    exp (0.462*L) < (r:ℝ)

lemma first_iff {L : ℝ} {r : ℕ} :
    r ∈ first L ↔ (r:ℝ) ≤ exp (0.462*L) ∧ r.Prime := by
  rw [first,Nat.mem_primesLE,Nat.le_floor_iff (exp_pos _).le]

lemma band_iff {L : ℝ} {r : ℕ} : r ∈ band L ↔
    r.Prime ∧ exp (0.462*L) < (r:ℝ) ∧ (r:ℝ) ≤ exp (0.504*L) := by
  rw [band,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff (exp_pos _).le]
  tauto

lemma scale_lower {n : ℕ} (hn : 500 ≤ n) : 1150 ≤ scale n := by
  have h : (500:ℝ) ≤ n := by exact_mod_cast hn
  have b : (2.3:ℝ) ≤ log 10 := by
    rw [show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9,log_five_gt_d9]
  exact (by norm_num : (1150:ℝ) ≤ 500*2.3).trans (mul_le_mul h b (by norm_num) (by positivity))

lemma gain {L : ℝ} (hl : 1150 ≤ L) :
    6000000000 * L^3 ≤ exp (0.038*L) := by
  have lp : 0 < L := by linarith
  have ratio := log_le_sub_one_of_pos (show (0:ℝ) < L/1150 by positivity)
  calc
    _ ≤ (2:ℝ)^63 * (L/1150)^3 := by
      linarith only [show 0 ≤ L^3 by positivity]
    _ = exp ((63:ℝ)*log 2 + 3*log (L/1150)) := by
      rw [exp_add,show (63:ℝ)=(63:ℕ) by norm_num,show (3:ℝ)=(3:ℕ) by norm_num,
        exp_nat_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),exp_log (by positivity)]
    _ ≤ _ := exp_le_exp.mpr (by linarith [log_two_lt_d9])

def oneCost (L : ℝ) := 4000000 * exp (L/2) * L^4

lemma reference_error {L : ℝ} (hl : 1150 ≤ L) : oneCost L ≤ 0.0001*exp L := by
  have lp : 0 < L := by linarith
  have b := linear_exp (show 1100 ≤ L by linarith) (show 0.013*L ≤ 0.462*L by linarith)
  have h := mul_le_mul (gain hl) b (by positivity) (exp_pos _).le
  rw [← exp_add,show 0.038*L+0.462*L=L/2 by ring] at h
  have a := mul_le_mul_of_nonneg_left h (exp_pos (L/2)).le
  rw [← exp_add,add_halves] at a
  unfold oneCost
  linarith only [a,exp_pos L]

lemma first_count {L : ℝ} (hL : 1100 ≤ L) :
    ((first L).card:ℝ) ≤ 8*exp (0.462*L)/L := by
  have lp : 0 < L := by linarith
  rw [first,Nat.primesLE_card_eq_primeCounting]
  apply (Chebyshev.pi_le_log4_mul_div (one_lt_exp_iff.mpr
    (by linarith : 0 < 0.462*L))).trans
  have hs : L ≤ exp (0.462*L/2) :=
    (by linarith : L ≤ 1200*L).trans (linear_exp hL (by linarith))
  have hb : L*exp (0.462*L/2) ≤ exp (0.462*L) := by
    apply (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans
    rw [← exp_add]
    exact le_of_eq (by ring_nf)
  rw [← exp_half, log_exp]
  have l4 : log 4 ≤ 1.4 := by
    rw [show (4:ℝ)=2^(2:ℕ) by norm_num, log_pow]
    push_cast
    linarith [log_two_lt_d9]
  field_simp
  linarith only [hb, mul_le_mul_of_nonneg_right l4 (exp_pos (0.462*L)).le, exp_pos (0.462*L)]

lemma reciprocal_sum {L : ℝ} (hl : 1150 ≤ L) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ exp (0.462*L) < (p:ℝ) ∧ (p:ℝ) ≤ exp (0.504*L)) :
    ∑ p ∈ s, (p:ℝ)⁻¹ ≤ 0.0936 := by
  have lo : exp 100 ≤ exp (0.462*L) := exp_le_exp.mpr (by linarith)
  have le : exp (0.462*L) ≤ exp (0.504*L) := exp_le_exp.mpr (by linarith)
  have h := weighted_band lo le s hs
  rw [log_exp,log_exp] at h
  apply le_of_mul_le_mul_left _ (show 0 < 0.462 * L by linarith)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, log (p:ℝ) / p := by
      refine sum_le_sum fun p hp => ?_
      have a := (hs p hp).2.1
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right ((lt_log_iff_exp_lt ((exp_pos _).trans a)).mpr a).le
        (by positivity)
    _ ≤ _ := by linarith

theorem band_cost {L : ℝ} (hl : 1150 ≤ L) :
    ∑ r ∈ band L, mass (marked (exp L) r) ≤ 0.199*exp L := by
  have h := reciprocal_sum hl (band L) fun r hr => band_iff.mp hr
  have bd (r : ℕ) (hr : r ∈ band L) :
      mass (marked (exp L) r) ≤ 2.12*exp L*(r:ℝ)⁻¹ := by
    obtain ⟨pr,lo,hi⟩ := band_iff.mp hr
    have big : 220 < (r:ℝ) := by linarith [add_one_le_exp (0.462*L)]
    have b : 5 ≤ r := by exact_mod_cast (by linarith : (5:ℝ) ≤ r)
    apply (marked_wide (show 1100 ≤ L by linarith) pr b hi).trans
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [mul_lt_mul_of_pos_left big (exp_pos L),exp_pos L]
  apply (sum_le_sum bd).trans
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos L).le,exp_pos L]

lemma cost_total {L : ℝ} (hl : 1150 ≤ L) :
    ((first L).card:ℝ)*oneCost L ≤ 0.006 * exp L := by
  have lp : 0 < L := by linarith
  unfold oneCost
  apply (mul_le_mul_of_nonneg_right (first_count (by linarith : 1100 ≤ L))
    (by positivity)).trans
  have a := mul_le_mul_of_nonneg_left (gain hl)
    (show 0 ≤ exp (0.462*L) * exp (L/2) by positivity)
  rw [← exp_add,← exp_add,show 0.462*L+L/2+0.038*L=L by ring, exp_add] at a
  rw [div_mul_eq_mul_div,div_le_iff₀ lp]
  linarith only [mul_le_mul_of_nonneg_right a lp.le, mul_pos (exp_pos L) lp]

end WilsonEffective
end
end

section
/-!
# Effective interval argument for the original Wilson statement

We use strict cutoffs in the two summatory functions to match the formal
Dedekind estimate. The endpoints at a decade are composite. The prime
divisors of the order index are separated into three ranges. All but the
first range keep the condition that 10 is a nonsquare.
-/
open Finset Real WilsonInterval WilsonForty WilsonDyad WilsonAP RosetteOrder OMA.S_oeis_a205989
noncomputable section
namespace WilsonEffective
open Classical

def passes (r p : ℕ) : Prop :=
  p.Prime ∧ ¬((p : ℤ) ∣ 10) ∧ r ∣ p-1 ∧ ((10:ℤ) : ZMod p)^((p-1)/r) = 1

def cut (r t : ℕ) := ∑ p ∈ (range t).filter (passes r), log (p:ℝ)
def slice (n r : ℕ) := (Ico (10^n) (2*10^n)).filter (passes r)
/-- Only the lower estimate for the trivial exponent and upper estimates for
prime exponents are used. Each sum stops strictly before the indicated integer. -/
def Accurate (n : ℕ) : Prop :=
  exp (scale n) - oneCost (scale n) ≤ cut 1 (2*10^n) - cut 1 (10^n) ∧
  ∀ r ∈ first (scale n),
    cut r (2*10^n) - cut r (10^n) ≤ exp (scale n)*reciprocal r + oneCost (scale n)

lemma cut_diff (n r : ℕ) :
    mass (slice n r) = cut r (2*10^n) - cut r (10^n) := by
  let N := 10^n
  have eq : ((range (2*N)).filter (passes r)) =
      slice n r ∪ (range N).filter (passes r) := by
    ext p
    simp only [slice,mem_union,mem_filter,mem_range,mem_Ico]
    dsimp only [N]
    grind
  have hd : Disjoint (slice n r) ((range N).filter (passes r)) := by
    rw [disjoint_left]
    intro p hp hq
    exact (mem_range.mp (mem_filter.mp hq).1).not_ge (mem_Ico.mp (mem_filter.mp hp).1).1
  unfold cut
  rw [eq,sum_union hd,add_sub_cancel_right]
  rfl

lemma scale_exp (n : ℕ) : exp (scale n) = (10:ℝ)^n := by
  rw [scale,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 10)]

lemma p_range {n p : ℕ} (hn : 500 ≤ n) (hp : p ∈ slice n 1) :
    p.Prime ∧ 10 < p ∧ exp (scale n) < (p:ℝ) ∧ (p:ℝ) ≤ 2*exp (scale n) := by
  obtain ⟨h,pr,_⟩ := mem_filter.mp hp
  obtain ⟨lo,up⟩ := mem_Ico.mp h
  have big : 10 ≤ 10^n := by
    simpa using (Nat.pow_le_pow_right (by decide : (0:ℕ) < 10) (by omega : 1 ≤ n))
  have lt : 10^n < p := by
    apply lt_of_le_of_ne lo
    intro he
    have d : 2 ∣ p := he ▸ dvd_pow (by decide : 2 ∣ 10) (by omega : n ≠ 0)
    have := (Nat.dvd_prime pr).mp d
    omega
  rw [scale_exp]
  exact ⟨pr, by omega, by exact_mod_cast lt, by exact_mod_cast up.le⟩

lemma small_two_mem {L : ℝ} (hl : 1150 ≤ L) : 2 ∈ first L :=
  first_iff.mpr ⟨by norm_num; linarith [add_one_le_exp (0.462*L)],Nat.prime_two⟩

lemma in_slice {p n r : ℕ} (h : p ∈ slice n 1) (hf : fails p r) : p ∈ slice n r := by
  obtain ⟨pos,pr,h10,_⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨pos,pr,h10,hf.1,by simpa only [Int.cast_ofNat] using hf.2⟩

lemma nonreturn {p : ℕ} (pr : p.Prime) (h10 : 10 < p) (h : ¬ fails p 2) :
    chi p = -1 := by
  have : Fact p.Prime := ⟨pr⟩
  have odd := pr.eq_two_or_odd.resolve_left (by omega)
  have nz : ((10:ℤ):ZMod p) ≠ 0 := by
    have nn : ((10:ℕ):ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) h10
    norm_cast at nn ⊢
  rw [chi_prime (by omega)]
  apply (legendreSym.eq_one_or_neg_one p nz).resolve_left
  intro eq
  have z := legendreSym.eq_pow p 10
  rw [eq,Int.cast_one,Int.cast_ofNat] at z
  exact h ⟨by omega,by rw [show (p-1)/2=p/2 by omega]; exact z.symm⟩

lemma total_lower {n : ℕ} (hn : 500 ≤ n) (e : Accurate n) :
    0.9999*exp (scale n) ≤ mass (slice n 1) := by
  rw [cut_diff]
  linarith only [e.1,reference_error (scale_lower hn)]

lemma early_cost {n : ℕ} (hn : 500 ≤ n) (e : Accurate n) :
    mass ((first (scale n)).biUnion (slice n)) ≤ 0.796 * exp (scale n) := by
  let L := scale n
  have hl := scale_lower hn
  have bd (r : ℕ) (hr : r ∈ first L) :
      mass (slice n r) ≤ exp L*reciprocal r + oneCost L := by
    rw [cut_diff]
    exact e.2 r hr
  apply (union_bound _ _).trans
  apply (sum_le_sum bd).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have h : ∑ r ∈ first L, reciprocal r ≤ 0.79 := recip_total _
  linarith only [cost_total hl,mul_le_mul_of_nonneg_left h (exp_pos L).le]

def secondary (L : ℝ) := (band L).biUnion (marked (exp L))

theorem cover {n : ℕ} (hn : 500 ≤ n) :
    let L := scale n
    slice n 1 ⊆ ((first L).biUnion (slice n) ∪ secondary L) ∪
      (last L ∪ (edge (exp L) ∪ working (exp L))) := by
  intro L p hp
  have hl : 1150 ≤ L := scale_lower hn
  obtain ⟨pr,h10,lo,hi⟩ := p_range hn hp
  have early (r : ℕ) (hr : r ∈ first L) (hf : fails p r) : p ∈ (first L).biUnion (slice n) :=
    mem_biUnion.mpr ⟨r,hr,in_slice hp hf⟩
  by_cases h : fails p 2
  · exact mem_union_left _ (mem_union_left _ (early 2 (small_two_mem hl) h))
  have good : p ∈ halfFree (exp L) :=
    (halfFree_iff (exp_pos _).le).mpr ⟨pr,lo,hi,nonreturn pr h10 h⟩
  by_cases full : Full p 10
  · refine mem_union_right _ (mem_union_right _ ?_)
    rcases le_or_gt ((p+p.sqrt:ℕ):ℝ) (2*exp L) with ok|lt
    · exact mem_union_right _ (mem_filter.mpr ⟨good,ok,full⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨good,lt⟩)
  obtain ⟨r,hr,hf⟩ := deficient pr h10 full
  rcases le_or_gt (r:ℝ) (exp (0.462*L)) with le|gt
  · exact mem_union_left _ (mem_union_left _ (early r (first_iff.mpr ⟨le,hr⟩) hf))
  rcases le_or_gt (r:ℝ) (exp (0.504*L)) with le|g
  · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨r,band_iff.mpr ⟨hr,gt,le⟩,mem_filter.mpr ⟨good,hf.1⟩⟩))
  exact mem_union_right _ (mem_union_left _ (large_to_return (xlarge (by linarith : 1100 ≤ L))
    (exp_pos _) good g hf))

theorem usable_mass {n : ℕ} (hn : 500 ≤ n) (h : Accurate n) :
    0.0009*exp (scale n) ≤ mass (working (exp (scale n))) := by
  let L := scale n
  let A := (first L).biUnion (slice n)
  let B := secondary L
  let C := last L
  let D := edge (exp L)
  let E := working (exp L)
  have hl : 1150 ≤ L := scale_lower hn
  have hl' : 1100 ≤ L := by linarith
  have a : mass A ≤ 0.796*exp L := early_cost hn h
  have b : mass B ≤ 0.199*exp L := (union_bound _ _).trans (band_cost hl)
  have c : mass C ≤ 0.003*exp L := last_bound hl'
  have d : mass D ≤ 0.001*exp L := edge_bound hl'
  have cap : mass (slice n 1) ≤ mass ((A ∪ B) ∪ (C ∪ (D ∪ E))) := WilsonInterval.mono (cover hn)
  linarith only [a,b,c,d,cap,total_lower hn h,subadd A B,subadd D E,
    subadd C (D ∪ E),subadd (A ∪ B) (C ∪ (D ∪ E))]


theorem supply {n : ℕ} (hn : 500 ≤ n) (h : Accurate n) :
    ∃ q : ℕ, (q.Prime ∧ orderOf (10 : ZMod q) = q-1) ∧
      10^n < q ∧ q + Nat.sqrt q ≤ 2*10^n := by
  have ex : (working (exp (scale n))).Nonempty := by
    by_contra! he
    have pos := usable_mass hn h
    have eq : mass (working (exp (scale n))) = 0 := by simp [he,mass]
    linarith only [eq,pos,exp_pos (scale n)]
  obtain ⟨q,hq⟩ := ex
  obtain ⟨hfree,hi,hfull⟩ := mem_filter.mp hq
  have lo := ((halfFree_iff (exp_pos _).le).mp hfree).2.1
  rw [scale_exp] at lo hi
  exact ⟨q,⟨hfull.1,by simpa only [Nat.cast_ofNat] using hfull.2⟩,
    by exact_mod_cast lo, by exact_mod_cast hi⟩

end WilsonEffective
end
end

open scoped Classical in
lemma WilsonEffective.directCut (r t : ℕ) :
    (∑ p ∈ (Finset.range t).filter (fun p : ℕ =>
        p.Prime ∧ ¬((p : ℤ) ∣ 10) ∧ r ∣ p-1 ∧ ((10:ℤ) : ZMod p)^((p-1)/r) = 1),
        Real.log (p:ℝ)) = WilsonEffective.cut r t := by
  unfold WilsonEffective.cut
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, WilsonEffective.passes]

theorem convertCounts : (∀ n : ℕ, 500 ≤ n →
    let L : ℝ := n * Real.log 10
    let err := 4000000 * Real.exp (L/2) * L^4
    let cut := fun r t : ℕ =>
      ∑ p ∈ (Finset.range t).filter (fun p : ℕ =>
        p.Prime ∧ ¬((p : ℤ) ∣ 10) ∧ r ∣ p-1 ∧ ((10:ℤ) : ZMod p)^((p-1)/r) = 1),
        Real.log (p:ℝ)
    Real.exp L - err ≤ cut 1 (2*10^n) - cut 1 (10^n) ∧
    ∀ r ∈ Nat.primesLE ⌊Real.exp (0.462*L)⌋₊,
      cut r (2*10^n) - cut r (10^n) ≤ Real.exp L * (1 / ((r:ℝ)*(r-1:ℝ))) + err) ↔
    ∀ n, 500 ≤ n → WilsonEffective.Accurate n := by
  simp only [WilsonEffective.directCut]
  rfl

theorem OMA.solution : OMA.R_oeis_a205989_R2.H2 := by
  intro weights n hn
  exact WilsonEffective.supply hn (convertCounts.mp weights n hn)
