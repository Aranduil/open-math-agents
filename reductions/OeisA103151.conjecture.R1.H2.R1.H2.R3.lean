import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1
import Mathlib

-- Reduction OeisA103151.conjecture.R1.H2.R1.H2.R3 of step OeisA103151.conjecture.R1.H2.R1.H2
-- Credit: @vovakirdan

/-!
# Lemoine representations on the progression n = 6k+5

For A103151, a(n) counts odd-prime representations 2n+1=2p+q.

Unconditional results below, in namespace Lemoine:
* positive_proportion: for every sufficiently large Y, at least cY
  indices n<Y satisfying all four restrictions of this step have
  a(n)>=cY/floor(log_2 Y)^2 and a(n)>=1, for an absolute c>0.
* upper_moments: for all n<Y together and all orders k>=1, the
  k-th root of the mean k-th power of the normalized multiplicity
  a(n) floor(log_2 Y)^2/Y is O(log(2k)), uniformly in k.
* retention: even after retaining any fraction >=1/J of the pairs
  in this progression, at least cY/(J log log(16J)) indices have
  retained multiplicity >=cY/(J floor(log_2 Y)^2). This uses the
  unrestricted summand range. The constants are not practical.
* finite_range: every index of the step through n=24000005 works.
  Kernel arithmetic on a compressed sieve checks 4000000 positions.

Compare Yi Yu, Zenodo 24702318 and 24768764 (small doubled summands,
arbitrary deletions, factorial moments). The unrestricted setting
here permits a two-form upper sieve before taking powers. We average
its divisor-dependent bound by expanding only factors with p>4k.
The first moment uses three real characters mod 12, bounded partial
sums and Chebyshev estimates. No prime number theorem is needed.

For larger inputs the two open steps are separate lower bounds for
a prime count minus a semiprime count, on opposite sides of the same
sifted interval. The reference product is made of two individual
prime counts and is positive by 5 and 13. By scale it even gives a
pointwise order-of-magnitude lower bound if the steps hold. The
positive-proportion theorem does not rule out an exceptional set.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R3

/-
Elementary weighted bounds for real characters modulo twelve.
Only bounds on prefixes and complete multiplicativity are needed.
-/
namespace Lemoine
open Finset Nat
open scoped ArithmeticFunction

lemma sum_interval {α : Type*} [AddCommMonoid α] {a b c : ℕ} (h : a ≤ b) (k : b ≤ c)
    (f : ℕ → α) :
    (∑ i ∈ Ioc a b, f i) + ∑ i ∈ Ioc b c,f i = ∑ i ∈ Ioc a c,f i := by
  have eq : Ioc a b ∪ Ioc b c = Ioc a c := by
    ext x
    simp only [mem_union,mem_Ioc]
    omega
  have dis : Disjoint (Ioc a b) (Ioc b c) := by
    rw [disjoint_left]
    exact fun _ e g => Nat.not_lt_of_ge (mem_Ioc.mp e).2 (mem_Ioc.mp g).1
  rw [← sum_union dis,eq]

lemma abel_bound (f w : ℕ → ℝ) (C : ℝ) (_pos : 0 ≤ C) (a b : ℕ) (ab : a ≤ b)
    (pbound : ∀ t ≥ a, |∑ n ∈ Ioc a t, f n| ≤ C)
    (nonneg : ∀ n > a, 0 ≤ w n) (decr : ∀ n > a, w (n+1) ≤ w n) :
    |∑ n ∈ Ioc a b, f n*w n| ≤ C*w (a+1) := by
  let F (t : ℕ) := ∑ n ∈ Ioc a t,f n
  let G (t : ℕ) := ∑ n ∈ Ioc a t,f n*w n
  have aux (t : ℕ) (at' : a ≤ t) :
      |G t-F t*w (t+1)| ≤ C*(w (a+1)-w (t+1)) := by
    induction t,at' using Nat.le_induction with
    | base => simp [F,G]
    | succ t ht ih =>
      have diff : G (t+1)-F (t+1)*w (t+1+1) =
          G t-F t*w (t+1)+F (t+1)*(w (t+1)-w (t+1+1)) := by
        unfold F G
        rw [sum_Ioc_succ_top ht,sum_Ioc_succ_top ht]
        ring
      rw [diff]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (decr _ (by omega)))]
      have bound : |F (t+1)| ≤ C := pbound _ (by omega)
      have := mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr (decr (t+1) (by omega)))
      linarith only [ih,this]
  have e := aux b ab
  have bound : |F b| ≤ C := pbound b ab
  have l := mul_le_mul_of_nonneg_right bound (nonneg (b+1) (by omega))
  have p := abs_add_le (G b-F b*w (b+1)) (F b*w (b+1))
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (nonneg _ (by omega))] at p
  change |G b| ≤ _
  linarith only [p,l,e]

lemma harmonic_tail (f : ℕ → ℝ) (a b : ℕ) (ab : a ≤ b) (C : ℝ) (pos : 0 ≤ C)
    (bound : ∀ t ≥ a, |∑ i ∈ Ioc a t,f i| ≤ C) :
    |∑ i ∈ Ioc a b,f i/(i:ℝ)| ≤ C/((a:ℝ)+1) := by
  have e := abel_bound f (fun n => 1/(n:ℝ)) C pos a b ab bound
    (by intros;positivity)
    (by
      intro n hn
      exact one_div_le_one_div_of_le (by exact_mod_cast Nat.zero_lt_of_lt hn)
        (by exact_mod_cast Nat.le_succ n))
  simpa only [Nat.cast_add,Nat.cast_one,one_div,← div_eq_mul_inv] using e

lemma prefix_difference (f : ℕ → ℝ)
    (h : ∀ t : ℕ, -1 ≤ ∑ i ∈ Ioc 0 t,f i ∧ (∑ i ∈ Ioc 0 t,f i) ≤ 2)
    (a t : ℕ) (ht : a ≤ t) : |∑ i ∈ Ioc a t,f i| ≤ 3 := by
  have g := sum_interval (Nat.zero_le a) ht f
  obtain ⟨a1,a2⟩ := h a
  obtain ⟨b1,b2⟩ := h t
  rw [abs_le]
  constructor <;> linarith only [g,a1,a2,b1,b2]

lemma initial (f : ℕ → ℝ) (one : f 1=1) (zero : ∀ i ∈ Ioc 1 4, f i=0)
    (w : ℕ → ℝ) {a : ℕ} (lo : 1 ≤ a) (hi : a ≤ 4) :
    ∑ i ∈ Ioc 0 a, f i*w i = w 1 := by
  rw [Finset.sum_eq_single_of_mem 1 (mem_Ioc.mpr ⟨by decide,lo⟩),one,one_mul]
  intro t ht ne
  obtain ⟨l,r⟩ := mem_Ioc.mp ht
  rw [zero t (mem_Ioc.mpr (by omega)),zero_mul]

lemma harmonic_positive (f : ℕ → ℝ)
    (h : ∀ t : ℕ, -1 ≤ ∑ i ∈ Ioc 0 t,f i ∧ (∑ i ∈ Ioc 0 t,f i) ≤ 2)
    (one : f 1=1) (zero : ∀ i ∈ Ioc 1 4, f i=0)
    {N : ℕ} (hn : 0<N) :
    (2:ℝ)/5 ≤ ∑ i ∈ Ioc 0 N, f i/(i:ℝ) := by
  have small (a : ℕ) (lo : 1 ≤ a) (hi : a ≤ 4) :
      ∑ i ∈ Ioc 0 a, f i/(i:ℝ) = 1 := by
    simpa [div_eq_mul_inv] using initial f one zero (fun i => (i:ℝ)⁻¹) lo hi
  by_cases le : N ≤ 4
  · rw [small _ hn le]
    norm_num
  have e := harmonic_tail f 4 N (by omega) 3 (by norm_num) (prefix_difference f h 4)
  have g := sum_interval (by decide : 0 ≤ 4) (by omega : 4 ≤ N) (fun i => f i/(i:ℝ))
  rw [small 4 (by decide) le_rfl] at g
  norm_num at e
  linarith [(abs_le.mp e).1]

lemma log_weight (f : ℕ → ℝ)
    (h : ∀ t : ℕ, -1 ≤ ∑ i ∈ Ioc 0 t,f i ∧ (∑ i ∈ Ioc 0 t,f i) ≤ 2)
    (one : f 1=1) (zero : ∀ i ∈ Ioc 1 4, f i=0) (N : ℕ) :
    |∑ i ∈ Ioc 0 N, f i * (Real.log i / i)| ≤ 3 := by
  let w := fun i : ℕ => Real.log i / i
  have early (b : ℕ) (le : b ≤ 4) : ∑ i ∈ Ioc 0 b,f i*w i=0 := by
    by_cases z : b=0
    · simp [z]
    rw [initial f one zero w (by omega : 1 ≤ b) le]
    simp [w]
  change |∑ i ∈ Ioc 0 N,f i*w i| ≤ 3
  by_cases small : N ≤ 4
  · rw [early N small,abs_zero];norm_num
  have big : 4 ≤ N := by omega
  rw [← sum_interval (Nat.zero_le 4) big,early 4 le_rfl,zero_add]
  have m (n : ℕ) (hn : 4 < n) : Real.exp 1 ≤ n := by
    have l : (5:ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  apply (abel_bound f w 3 (by norm_num) 4 N big (prefix_difference f h 4) ?_ ?_).trans
  · have le := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)
    unfold w
    norm_num
    linarith
  · intro n hn
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) (by positivity)
  · intro n hn
    exact Real.log_div_self_antitoneOn (m n hn) (m (n+1) (by omega))
      (by exact_mod_cast Nat.le_succ n)

end Lemoine

namespace Lemoine
open Finset Nat
open scoped ArithmeticFunction

lemma psi_upper (n : ℕ) :
    ∑ d ∈ Ioc 0 n, Λ d ≤ 6*(n:ℝ) := by
  have h := Chebyshev.psi_le_const_mul_self (x:=(n:ℝ)) (by positivity)
  rw [Chebyshev.psi,Nat.floor_natCast] at h
  have v : Real.log 4 + 4 ≤ 6 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  exact h.trans (mul_le_mul_of_nonneg_right v (by positivity))

lemma divisor_flip {A : Type*} [AddCommMonoid A] (N : ℕ) (g : ℕ → ℕ → A) :
    (∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, g d n) =
    ∑ d ∈ Ioc 0 N, ∑ i ∈ Ioc 0 (N/d), g d (d*i) := by
  have divs (n : ℕ) (hn : n ∈ Ioc 0 N) :
      n.divisors = (Ioc 0 N).filter fun d => d ∣ n := by
    obtain ⟨pn,le⟩ := mem_Ioc.mp hn
    ext d
    constructor
    · intro hd
      obtain ⟨dvd,_⟩ := Nat.mem_divisors.mp hd
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos dvd pn,
        (Nat.le_of_dvd pn dvd).trans le⟩,dvd⟩
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,pn.ne'⟩
  have inner (d : ℕ) (hd : d ∈ Ioc 0 N) :
      (∑ n ∈ Ioc 0 N, if d ∣ n then g d n else 0) = ∑ i ∈ Ioc 0 (N/d),g d (d*i) := by
    have pos := (mem_Ioc.mp hd).1
    have e : (Ioc 0 (N/d)).image (fun i => d*i) = (Ioc 0 N).filter fun n => d∣n := by
      ext n
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        obtain ⟨ip,lt⟩ := mem_Ioc.mp hi
        have ub := (Nat.le_div_iff_mul_le pos).mp lt
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos pos ip,by rwa [Nat.mul_comm]⟩,dvd_mul_right _ _⟩
      · intro h
        obtain ⟨mem,dvd⟩ := mem_filter.mp h
        obtain ⟨l,r⟩ := mem_Ioc.mp mem
        exact mem_image.mpr ⟨n/d,mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l dvd) pos,
          Nat.div_le_div_right r⟩, Nat.mul_div_cancel' dvd⟩
    rw [← sum_filter,← e,sum_image (by
      intro i _ j _ eq
      exact Nat.eq_of_mul_eq_mul_left pos eq)]
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N, if d ∣ n then g d n else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [divs n hn,sum_filter]
    _ = _ := by rw [sum_comm]; exact sum_congr rfl inner

lemma mangoldt_identity (f : ℕ → ℝ) (mult : ∀ a b, f (a*b)=f a*f b) (N : ℕ) :
    (∑ i ∈ Ioc 0 N,f i*(Real.log i / i)) =
      ∑ d ∈ Ioc 0 N, (f d*(Λ d / d))*(∑ i ∈ Ioc 0 (N/d),f i/i) := by
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors,f n*(Λ d / n) := by
      apply sum_congr rfl
      intro n _
      rw [← Finset.mul_sum,← sum_div,ArithmeticFunction.vonMangoldt_sum]
    _ = _ := by
      rw [divisor_flip N (fun d n => f n*(Λ d / n))]
      apply sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mult,Nat.cast_mul]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

lemma character_sum (f : ℕ → ℝ)
    (bounds : ∀ t : ℕ, -1 ≤ ∑ i ∈ Ioc 0 t,f i ∧ (∑ i ∈ Ioc 0 t,f i) ≤ 2)
    (unit : ∀ i, |f i| ≤ 1) (mult : ∀ a b, f (a*b)=f a*f b)
    (one : f 1=1) (zero : ∀ i ∈ Ioc 1 4, f i=0)
    {N : ℕ} (hn : 0 < N) :
    |∑ d ∈ Ioc 0 N,f d*(Λ d / d)| ≤ 53 := by
  let H := fun n : ℕ => ∑ i ∈ Ioc 0 n,f i/i
  let term := fun d : ℕ => f d*(Λ d / d)
  have tail (d : ℕ) (hd : d ∈ Ioc 0 N) :
      |term d * (H N-H (N/d))| ≤ 3*(Λ d / N) := by
    have pd := (mem_Ioc.mp hd).1
    have pp : (0:ℝ)<d := by exact_mod_cast pd
    have pn : (0:ℝ)<N := by exact_mod_cast hn
    have div : N/d ≤ N := Nat.div_le_self _ _
    have a : |H N-H (N/d)| ≤ 3/(((N/d:ℕ):ℝ)+1) := by
      have h := harmonic_tail f (N/d) N div 3 (by norm_num) (prefix_difference f bounds _)
      unfold H
      rw [← sum_interval (Nat.zero_le (N/d)) div, add_sub_cancel_left]
      exact h
    have b : |term d| ≤ Λ d / d := by
      unfold term
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ Λ d / d)]
      exact mul_le_of_le_one_left (by positivity) (unit _)
    have top : (N:ℝ) ≤ (d:ℝ)*(((N/d:ℕ):ℝ)+1) := by
      have u := Nat.mod_lt N pd
      have e := Nat.div_add_mod N d
      have : N ≤ d*(N/d+1) := by rw [Nat.mul_add,mul_one];omega
      exact_mod_cast this
    rw [abs_mul]
    apply (mul_le_mul b a (abs_nonneg _) (by positivity)).trans
    calc
      _ = 3*(Λ d / (d*(((N/d:ℕ):ℝ)+1))) := by simp only [div_eq_mul_inv,mul_inv_rev];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
        ArithmeticFunction.vonMangoldt_nonneg pn top) (by norm_num)
  have discrepancy : |(∑ d ∈ Ioc 0 N,term d) * H N -
      ∑ d ∈ Ioc 0 N,term d * H (N/d)| ≤ 18 := by
    rw [Finset.sum_mul,← sum_sub_distrib]
    simp_rw [← mul_sub]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum tail).trans
    rw [← Finset.mul_sum,← sum_div]
    have pn : (0:ℝ)<N := by exact_mod_cast hn
    have e := (div_le_iff₀ pn).mpr (psi_upper N)
    linarith only [e]
  have low : (2:ℝ)/5 ≤ H N := harmonic_positive f bounds one zero hn
  have b : |∑ d ∈ Ioc 0 N,term d*H (N/d)| ≤ 3 := by
    have e := log_weight f bounds one zero N
    rwa [mangoldt_identity f mult] at e
  have e := abs_add_le ((∑ d ∈ Ioc 0 N,term d)*H N - ∑ d ∈ Ioc 0 N,term d*H (N/d))
    (∑ d ∈ Ioc 0 N,term d*H (N/d))
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (by linarith : 0 ≤ H N)] at e
  change |∑ d ∈ Ioc 0 N,term d| ≤ _
  linarith only [e,discrepancy,b,mul_le_mul_of_nonneg_left low
    (abs_nonneg (∑ d ∈ Ioc 0 N,term d))]

end Lemoine

namespace Lemoine
open Finset Nat
open scoped ArithmeticFunction

lemma characters :
    ∃ f : ℕ → ℕ → ℝ,
      (∀ i < 3, (∀ t : ℕ, -1 ≤ ∑ j ∈ Ioc 0 t,f i j ∧ (∑ j ∈ Ioc 0 t,f i j) ≤ 2) ∧
        (∀ n, |f i n| ≤ 1) ∧ (∀ a b, f i (a*b)=f i a*f i b) ∧
        f i 1=1 ∧ (∀ j ∈ Ioc 1 4, f i j=0)) ∧
      (∀ b : ℕ, b=1 ∨ b=5 → ∀ p : ℕ, 3 < p → p.Prime →
        1 + ∑ i ∈ range 3, f i b*f i p = if p%12=b then 4 else 0) := by
  let F : ℕ → ℕ → ℤ := fun i r =>
    if r=1 then 1 else if r=5 then (if i=1 then 1 else -1)
    else if r=7 then (if i=0 then 1 else -1)
    else if r=11 then (if i=2 then 1 else -1) else 0
  let B : ℕ → ℕ → ℤ := fun i r => ∑ j ∈ Ioc 0 r,F i j
  have check : ∀ i : Fin 3,
      (∀ a b : Fin 12, F i.val ((a.val*b.val)%12)=F i.val a.val*F i.val b.val) ∧
      (∀ t : Fin 12, -1 ≤ B i.val t.val ∧ B i.val t.val ≤ 2 ∧
        (B i.val t.val + F i.val ((t.val+1)%12) = B i.val ((t.val+1)%12)) ∧
        -1 ≤ F i.val t.val ∧ F i.val t.val ≤ 1) := by
    unfold B F
    decide +kernel
  have ortho : ∀ b r : Fin 12, (b.val=1 ∨ b.val=5) →
      r.val % 2 ≠ 0 → r.val % 3 ≠ 0 →
      (1:ℤ)+∑ i ∈ range 3,F i b.val*F i r.val =
        (if r.val=b.val then 4 else 0) := by
    unfold F
    decide +kernel
  let f := fun i n => (F i (n%12) : ℝ)
  refine ⟨f,?_,?_⟩
  · intro i hi
    obtain ⟨mul,rows⟩ := check ⟨i,hi⟩
    have row (n : ℕ) := rows ⟨n%12,Nat.mod_lt _ (by decide)⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro t
      have key (n : ℕ) : ∑ j ∈ Ioc 0 n,f i j = (B i (n%12):ℝ) := by
        induction n with
        | zero => simp [B]
        | succ n ih =>
          rw [Finset.sum_Ioc_succ_top (Nat.zero_le n),ih]
          have e : B i (n%12)+ F i ((n%12+1)%12) = B i ((n%12+1)%12) := (row n).2.2.1
          rw [Nat.mod_add_mod] at e
          unfold f
          exact_mod_cast e
      rw [key]
      have a : -1 ≤ B i (t%12) := (row t).1
      have b : B i (t%12) ≤ 2 := (row t).2.1
      exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩
    · intro n
      have a : -1 ≤ F i (n%12) := (row n).2.2.2.1
      have b : F i (n%12) ≤ 1 := (row n).2.2.2.2
      unfold f
      exact abs_le.mpr ⟨by exact_mod_cast a, by exact_mod_cast b⟩
    · intro a b
      have e : F i ((a%12*(b%12))%12) = F i (a%12)*F i (b%12) :=
        mul ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
      rw [← Nat.mul_mod] at e
      unfold f
      exact_mod_cast e
    · norm_num [f,F]
    · intro j hj
      obtain ⟨lo,le⟩ := mem_Ioc.mp hj
      interval_cases j <;> norm_num [f,F]
  · intro b hb p big hp
    have neq2 : p%2 ≠ 0 := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have neq3 : p%3 ≠ 0 := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have e : (1:ℤ) + ∑ i ∈ range 3,F i b*F i (p%12) =
        (if p%12=b then 4 else 0) :=
      ortho ⟨b,by omega⟩ ⟨p%12,Nat.mod_lt _ (by decide)⟩ hb
        (by change p%12%2≠0;omega) (by change p%12%3≠0;omega)
    unfold f
    rw [Nat.mod_eq_of_lt (by omega : b<12)]
    exact_mod_cast e

end Lemoine

namespace Lemoine
open Finset Nat
open scoped ArithmeticFunction

lemma psi_lower (N : ℕ) (hN : 0 < N) :
    16*(N:ℝ) ≤ ∑ d ∈ Ioc 0 (64*N), Λ d := by
  have b := Chebyshev.psi_ge (64*N)
  rw [Chebyshev.psi,Nat.floor_natCast] at b
  push_cast at b
  have n : (1:ℝ)≤N := by exact_mod_cast hN
  have l := Real.log_le_sub_one_of_pos
    (by positivity : 0 < (64*(N:ℝ)+1)/16)
  rw [Real.log_div (by positivity) (by norm_num), show (16:ℝ)=2^4 by norm_num,
    Real.log_pow] at l
  norm_num at l
  have lower := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) N)
  linarith only [b,n,l,lower,Real.log_two_lt_d9]

lemma block_weight (N : ℕ) (hN : 0<N) :
    (1:ℝ)/8 ≤ ∑ d ∈ Ioc N (64*N), Λ d / d := by
  have p := psi_lower N hN
  have q := psi_upper N
  rw [← sum_interval (Nat.zero_le N) (by omega : N ≤ 64*N)] at p
  have lo : 10*(N:ℝ) ≤ ∑ d ∈ Ioc N (64*N),Λ d := by linarith
  have pos : (0:ℝ)<N := by exact_mod_cast hN
  calc
    _ ≤ (∑ d ∈ Ioc N (64*N),Λ d) / (64*(N:ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    _ ≤ _ := by
      rw [Finset.sum_div]
      apply sum_le_sum
      intro d hd
      obtain ⟨le,hi⟩ := mem_Ioc.mp hd
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
        (by exact_mod_cast hN.trans le) (by exact_mod_cast hi)

lemma block_power (N r : ℕ) (hN : 0<N) :
    (r:ℝ)/8 ≤ ∑ d ∈ Ioc N (64^r*N),Λ d / d := by
  induction r with
  | zero => simp
  | succ r ih =>
    have le : N ≤ 64^r*N := Nat.le_mul_of_pos_left _ (by positivity)
    have b := block_weight _ (hN.trans_le le)
    have e : 64^(r+1)*N=64*(64^r*N) := by ring
    rw [e,← sum_interval le (by omega : 64^r*N ≤ 64*(64^r*N))]
    push_cast
    linarith only [ih,b]

lemma nonprime_mass : ∃ T : ℝ, 0 ≤ T ∧ ∀ I : Finset ℕ,
    ∑ d ∈ I, (if d.Prime then 0 else Λ d)/(d:ℝ) ≤ T := by
  let f := fun d : ℕ => (if d.Prime then 0 else Λ d)/(d:ℝ)
  have nonneg (d : ℕ) : 0 ≤ f d := by unfold f;split <;> positivity
  have h : Summable f := by
    have e := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
    apply e.congr
    intro d
    have q : (d : ZMod 1) = 0 := Subsingleton.elim _ _
    simp [ArithmeticFunction.vonMangoldt.residueClass,Set.indicator,q,f]
  exact ⟨∑' d,f d,tsum_nonneg nonneg,fun I => h.sum_le_tsum I (fun i _ => nonneg i)⟩

end Lemoine

namespace Lemoine
open Finset Nat
open scoped ArithmeticFunction

lemma weighted_classes {M N b : ℕ} (gt : 3 ≤ M) (le : M ≤ N) (hb : b=1 ∨ b=5) :
    (∑ d ∈ Ioc M N,Λ d / d) - 318 ≤
      4*(∑ d ∈ (Ioc M N).filter (fun d => d.Prime ∧ d%12=b), Real.log d/d) +
      4*(∑ d ∈ Ioc M N,(if d.Prime then 0 else Λ d)/d) := by
  obtain ⟨f,spec,orth⟩ := characters
  let I := Ioc M N
  let W := fun d : ℕ => Λ d/d
  let U := fun d : ℕ => ∑ i ∈ range 3, f i b*f i d
  have shift (i : ℕ) (hi : i ∈ range 3) :
      |∑ d ∈ I,f i d * W d| ≤ 106 := by
    obtain ⟨pref,unit,mult,one,zero⟩ := spec i (mem_range.mp hi)
    have h {N : ℕ} (p : 0 < N) := character_sum (f i) pref unit mult one zero p
    have a := abs_le.mp (h (N:=M) (by omega))
    have z := abs_le.mp (h (N:=N) (by omega))
    rw [← sum_interval (Nat.zero_le M) le] at z
    unfold I W
    rw [abs_le]
    constructor <;> linarith only [a.1,a.2,z.1,z.2]
  have low : -(318:ℝ) ≤ ∑ d ∈ I,U d * W d := by
    unfold U
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _i ∈ range 3,(-106:ℝ) := by norm_num
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        apply (abs_le.mp _).1
        rw [abs_mul]
        exact (mul_le_mul ((spec i (mem_range.mp hi)).2.1 b)
          (shift i hi) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  calc
    _ ≤ ∑ d ∈ I, (1+U d)*W d := by
      simp_rw [add_mul,one_mul,sum_add_distrib]
      exact sub_le_iff_le_add.mpr (by unfold I W at *;linarith only [low])
    _ ≤ _ := by
      rw [sum_filter,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro d hd
      have lo : 3 < d := (gt.trans_lt (mem_Ioc.mp hd).1)
      by_cases prime : d.Prime
      · unfold U W
        rw [orth b hb d lo prime,ArithmeticFunction.vonMangoldt_apply_prime prime]
        by_cases hit : d%12=b <;> simp [prime,hit]
      · have cap : U d ≤ 3 := by
          calc
            _ ≤ ∑ _i ∈ range 3, (1:ℝ) := by
              apply sum_le_sum
              intro i hi
              have un := (spec i (mem_range.mp hi)).2.1
              apply (le_abs_self _).trans
              rw [abs_mul]
              exact (mul_le_mul (un b) (un d) (abs_nonneg _) (by norm_num)).trans (by norm_num)
            _ = _ := by norm_num
        simp only [prime,false_and,↓reduceIte,mul_zero,zero_add,W]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma enough_prime_weight :
    ∃ r : ℕ, ∀ b : ℕ, b=1 ∨ b=5 → ∀ M : ℕ, 3 ≤ M →
      1 ≤ ∑ d ∈ (Ioc M (64^r*M)).filter (fun d => d.Prime ∧ d%12=b),Real.log d/d := by
  obtain ⟨T,_,bound⟩ := nonprime_mass
  obtain ⟨r,hr⟩ := exists_nat_gt (8*(318+4+4*T))
  refine ⟨r,?_⟩
  intro b hb M gt
  have e := weighted_classes gt (Nat.le_mul_of_pos_left M (by positivity : 0<64^r)) hb
  have a := block_power M r (by omega)
  linarith only [hr,e,a,bound (Ioc M (64^r*M))]

theorem prime_count_AP :
    ∃ K : ℕ, 0<K ∧ ∀ X ≥ 4*K, ∀ b : ℕ, b=1 ∨ b=5 →
      (X:ℝ) ≤ 2*K*Real.log X*((Ioc 0 X).filter (fun d => d.Prime ∧ d%12=b)).card := by
  obtain ⟨r,hr⟩ := enough_prime_weight
  let K := 64^r
  have kp : 0 < K := by unfold K;positivity
  refine ⟨K,kp,?_⟩
  intro X hx b hb
  let M := X/K
  have v : 4 ≤ M := (Nat.le_div_iff_mul_le kp).mpr hx
  have high : K*M ≤ X := Nat.mul_div_le X K
  have below : X ≤ 2*K*M := by
    have eq : K*M+X%K=X := Nat.div_add_mod _ _
    have more := Nat.mod_lt X kp
    have e : K ≤ K*M := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_assoc]
    omega
  have pos : 0 < X := by omega
  have ln : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast pos)
  let A := (Ioc M (K*M)).filter fun d => d.Prime ∧ d%12=b
  let B := (Ioc 0 X).filter fun d => d.Prime ∧ d%12=b
  have sub : A ⊆ B := by
    intro d hd
    obtain ⟨mem,h⟩ := mem_filter.mp hd
    obtain ⟨a,b⟩ := mem_Ioc.mp mem
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,b.trans high⟩,h⟩
  have lower : (1:ℝ) ≤ ∑ d ∈ A,Real.log d/d := hr b hb M (by omega)
  have bd : (M:ℝ) ≤ Real.log X * B.card := by
    calc
      _ ≤ (M:ℝ) * (∑ d ∈ A, Real.log d/d) := le_mul_of_one_le_right (by positivity) lower
      _ ≤ ∑ _d ∈ A,Real.log X := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro d hd
        obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hd).1
        have pd : 0 < d := by omega
        have ld : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast pd)
        calc
          _ ≤ (d:ℝ)*(Real.log d/d) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast lo.le) (by positivity)
          _ = Real.log d := by field_simp
          _ ≤ _ := Real.log_le_log (by positivity) (by exact_mod_cast hi.trans high)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) ln
  have b' : (X:ℝ) ≤ 2*K*M := by exact_mod_cast below
  exact b'.trans ((mul_le_mul_of_nonneg_left bd (by positivity : (0:ℝ)≤2*K)).trans_eq (by ring))

end Lemoine

namespace Lemoine
open Finset Nat
open scoped Classical

lemma quarter_primes :
    ∃ B M : ℕ, 0<B ∧ ∀ n ≥ M, ∀ b : ℕ, b=1 ∨ b=5 →
      n ≤ B*Nat.log 2 n*((Ioc 0 (n/4)).filter (fun p => p.Prime ∧ p%12=b)).card := by
  obtain ⟨K,kp,h⟩ := prime_count_AP
  refine ⟨32*K,16*K,by omega,?_⟩
  intro n hn b hb
  let X := n/4
  have hx : 4*K ≤ X := by unfold X;omega
  have px : 0 < X := by omega
  have high : n ≤ 8*X := by unfold X;omega
  let l := Nat.log 2 n
  have lp : 1 ≤ l := Nat.le_log_of_pow_le (by decide : 1<2) (by norm_num;omega)
  have size : (X:ℝ) ≤ (2:ℝ)^(l+1) := by
    exact_mod_cast (Nat.div_le_self n 4).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have log : Real.log X ≤ 2*(l:ℝ) := by
    apply (Real.log_le_log (by positivity) size).trans
    rw [Real.log_pow]
    push_cast
    have le : 1 ≤ (l:ℝ) := by exact_mod_cast lp
    nlinarith only [Real.log_two_lt_d9,le]
  let P := ((Ioc 0 X).filter (fun p => p.Prime ∧ p%12=b)).card
  have goal : (n:ℝ) ≤ 32*K*l*P := by
    calc
      _ ≤ 8*(X:ℝ) := by exact_mod_cast high
      _ ≤ 8*(2*K*Real.log X*P) := mul_le_mul_of_nonneg_left (h X hx b hb) (by norm_num)
      _ ≤ 8*(2*K*(2*(l:ℝ))*P) := by gcongr
      _ = _ := by ring
  exact_mod_cast goal

lemma scale :
    ∃ C M : ℕ, 0<C ∧ ∀ n ≥ M, ∀ A : ℕ,
      ((Ioc 0 (n/4)).filter (fun p => p.Prime ∧ p%12=5)).card *
        ((Ioc 0 (n/4)).filter (fun p => p.Prime ∧ p%12=1)).card ≤ n*A →
      n ≤ C*(Nat.log 2 n)^2*A := by
  obtain ⟨B,M,bp,b⟩ := quarter_primes
  refine ⟨B^2,max M 1,by positivity,?_⟩
  intro n hn A h
  have lower := Nat.mul_le_mul (b n (by omega) 5 (Or.inr rfl)) (b n (by omega) 1 (Or.inl rfl))
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<n)
  apply lower.trans
  rw [mul_mul_mul_comm]
  apply (Nat.mul_le_mul_left _ h).trans
  exact le_of_eq (by ring)
end Lemoine

namespace Lemoine
open Finset Nat
open scoped Classical

lemma pairs (X : ℕ) :
    ((Ioc 0 X).filter (fun d => d.Prime ∧ d%12=5)).card *
      ((Ioc 0 X).filter (fun d => d.Prime ∧ d%12=1)).card ≤
    ∑ n ∈ (range (2*X)).filter (fun n => 4≤n ∧ n%3=2 ∧ ¬(n-1).Prime ∧ n%2=1),
      ((range (n+1)).filter fun p => p.Prime ∧ p ≠ 2 ∧ 2*p < 2*n+1 ∧
        Nat.Prime (2*n+1-2*p)).card := by
  let P := (Ioc 0 X).filter (fun d => d.Prime ∧ d%12=5)
  let Q := (Ioc 0 X).filter (fun d => d.Prime ∧ d%12=1)
  let B := (range (2*X)).filter (fun n => 4≤n ∧ n%3=2 ∧ ¬(n-1).Prime ∧ n%2=1)
  let f := fun u : ℕ × ℕ => u.1 + u.2/2
  have data (u : ℕ × ℕ) (h : u ∈ P ×ˢ Q) :
      f u ∈ B ∧ u.1.Prime ∧ u.1 ≠ 2 ∧ 2*u.1 < 2*f u+1 ∧
      2*f u+1-2*u.1=u.2 ∧ u.2.Prime := by
    obtain ⟨p,q⟩ := u
    obtain ⟨hp,hq⟩ := mem_product.mp h
    obtain ⟨mp,pr,ep⟩ := mem_filter.mp hp
    obtain ⟨mq,qr,eq⟩ := mem_filter.mp hq
    have := (mem_Ioc.mp mp).2
    have := (mem_Ioc.mp mq).2
    have := qr.two_le
    unfold f
    dsimp
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega,?_,by omega⟩,
      pr,by omega,by omega,by omega,qr⟩
    intro prime
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp (by omega)
    omega
  rw [← card_product,Finset.card_eq_sum_card_fiberwise (f:=f) (t:=B)
    (fun u hu => (data u hu).1)]
  refine sum_le_sum fun n hn => ?_
  let U := (P ×ˢ Q).filter fun u => f u=n
  have eq (u : ℕ × ℕ) (hu : u ∈ U) : 2*n+1-2*u.1=u.2 := by
    obtain ⟨h,e⟩ := mem_filter.mp hu
    rw [← e]
    exact (data _ h).2.2.2.2.1
  have inj : Set.InjOn (fun u : ℕ × ℕ => u.1) ↑U := by
    intro u hu v hv e
    change u.1=v.1 at e
    exact Prod.ext e (by rw [← eq u hu,← eq v hv,e])
  rw [← Finset.card_image_of_injOn inj]
  refine card_le_card fun p hp => ?_
  obtain ⟨u,h,rfl⟩ := mem_image.mp hp
  obtain ⟨mem,e⟩ := mem_filter.mp h
  obtain ⟨_,pr,ne,le,sub,qr⟩ := data _ mem
  rw [← e]
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),pr,ne,le,by rwa [sub]⟩

lemma prime_dyadic :
    ∃ K : ℕ, 0<K ∧ ∀ t ≥ K, ∀ b : ℕ, b=1 ∨ b=5 →
      let X := 2^(1024*t);
      X ≤ K*t*((Ioc 0 X).filter (fun d => d.Prime ∧ d%12=b)).card := by
  obtain ⟨k,kp,bound⟩ := prime_count_AP
  refine ⟨2048*k,by omega,?_⟩
  intro t ht b hb X
  have hx : 4*k ≤ X := by
    have h := Nat.lt_two_pow_self (n:=1024*t)
    unfold X
    omega
  have lg : Real.log X ≤ 1024*(t:ℝ) := by
    unfold X
    push_cast
    rw [Real.log_pow]
    push_cast
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  have u := bound X hx b hb
  let A := ((Ioc 0 X).filter (fun d => d.Prime ∧ d%12=b)).card
  have le : (X:ℝ) ≤ (2048*k:ℝ)*t*A := by
    apply u.trans
    calc
      _ ≤ 2*(k:ℝ)*(1024*(t:ℝ))*A := by gcongr
      _ = _ := by ring
  exact_mod_cast le

lemma first_moment :
    ∃ K : ℕ, 0<K ∧ ∀ t ≥ K, let X := 2^(1024*t);
      X^2 ≤ K*t^2*∑ n ∈ (range (2*X)).filter (fun n => 4≤n ∧ n%3=2 ∧ ¬(n-1).Prime ∧ n%2=1),
        ((range (n+1)).filter fun p => p.Prime ∧ p ≠ 2 ∧ 2*p < 2*n+1 ∧
          Nat.Prime (2*n+1-2*p)).card := by
  obtain ⟨k,kp,b⟩ := prime_dyadic
  refine ⟨k^2,by positivity,?_⟩
  intro t ht X
  have tt := (Nat.le_self_pow (by decide : 2≠0) k).trans ht
  have le := Nat.mul_le_mul (b t tt 5 (Or.inr rfl)) (b t tt 1 (Or.inl rfl))
  apply le_trans _ (Nat.mul_le_mul_left _ (pairs X))
  rw [sq,sq,sq]
  unfold X
  exact le.trans (le_of_eq (by ring))

end Lemoine

namespace Lemoine
open Finset Nat
open scoped Classical

lemma square_decomposition {x : ℕ} (hx : 0 < x) :
    ∃ a : ℕ, ∃ T : Finset ℕ, 0 < a ∧ x=a^2*(∏ p ∈ T,p) ∧
      ∀ p ∈ T, p.Prime := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases one : x=1
    · exact ⟨1,∅,by decide,by simp [one],by simp⟩
    obtain ⟨p,hp,b,rfl⟩ := Nat.exists_prime_and_dvd one
    have pb : 0 < b := Nat.pos_of_mul_pos_left hx
    have lt : b < p*b := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pb
    obtain ⟨a,T,ha,e,pr⟩ := ih b lt pb
    by_cases hit : p ∈ T
    · refine ⟨p*a,T.erase p,Nat.mul_pos hp.pos ha,?_,fun _ h => pr _ (mem_erase.mp h).2⟩
      rw [e,← mul_prod_erase _ _ hit]
      ring
    · refine ⟨a,insert p T,ha,?_,?_⟩
      · rw [e,prod_insert hit];ring
      · intro t h
        rcases mem_insert.mp h with rfl|u
        · exact hp
        · exact pr _ u

lemma squares_recip (N : ℕ) :
    ∑ i ∈ Ioc 0 N,(1:ℚ)/(i:ℚ)^2 ≤ 2-2/((N:ℚ)+1) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n)]
    push_cast
    apply (add_le_add_left ih ((1:ℚ)/((n:ℚ)+1)^2)).trans
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℚ) n]

lemma harmonic_low (h : ℕ) :
    ((h:ℚ)+1)/2 ≤ ∑ t ∈ Ioc (0:ℕ) (2^h), (1:ℚ)/t := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    let N := 2^h
    have pos : 0 < N := by unfold N;positivity
    have p : 0 < (N : ℚ) := by exact_mod_cast pos
    have eq : Ioc 0 (2^(h+1)) = Ioc 0 N ∪ Ioc N (N+N) := by
      rw [pow_succ]
      change Ioc 0 (N*2) = _
      ext i
      simp only [mem_union,mem_Ioc]
      omega
    have disj : Disjoint (Ioc 0 N) (Ioc N (N+N)) := by
      rw [disjoint_left]
      exact fun _ a b => (not_lt_of_ge (mem_Ioc.mp a).2) (mem_Ioc.mp b).1
    have low : 1/2 ≤ ∑ t ∈ Ioc N (N+N), (1:ℚ)/t := by
      calc
        (1:ℚ)/2 = ∑ _t ∈ Ioc N (N+N), (1:ℚ)/(N+N) := by
          rw [sum_const,Nat.card_Ioc,Nat.add_sub_cancel_left,nsmul_eq_mul]
          field_simp
          ring
        _ ≤ _ := by
          apply sum_le_sum
          intro t ht
          obtain ⟨le,lt⟩ := mem_Ioc.mp ht
          exact one_div_le_one_div_of_le (by exact_mod_cast (pos.trans le)) (by exact_mod_cast lt)
    rw [eq,sum_union disj]
    unfold N at *
    push_cast
    linarith

lemma squarefree_recip {P : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (data : ∀ p ∈ P, p.Prime ∧ p ∣ m) :
    ∏ p ∈ P, (1+(1:ℚ)/p) ≤ ∑ d ∈ m.divisors,(1:ℚ)/d := by
  let f := fun T : Finset ℕ => ∏ p ∈ T,p
  have pr (T : Finset ℕ) (h : T ∈ P.powerset) (p : ℕ) (hp : p ∈ T) :
      p.Prime := (data _ (mem_powerset.mp h hp)).1
  have inj : Set.InjOn f ↑P.powerset := by
    intro T ht U hu eq
    calc
      T = (f T).primeFactors := (Nat.primeFactors_prod (pr _ ht)).symm
      _ = (f U).primeFactors := by rw [eq]
      _ = U := Nat.primeFactors_prod (pr _ hu)
  have sub : P.powerset.image f ⊆ m.divisors := by
    intro z hz
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hz
    exact Nat.mem_divisors.mpr ⟨Finset.prod_primes_dvd _
      (fun p hp => Nat.prime_iff.mp (pr _ ht p hp)) (fun p hp => (data _ (mem_powerset.mp ht hp)).2),hm.ne'⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  rw [sum_image inj,prod_one_add]
  exact le_of_eq (by simp [f])

lemma euler_lower (h : ℕ) :
    (h:ℚ)+1 ≤ 4 * ∏ p ∈ Nat.primesLE (2^h), (1+(1:ℚ)/p) := by
  let N := 2^h
  let A := Ioc 0 N
  let P := Nat.primesLE N
  let B := A ×ˢ P.powerset
  let f := fun r : ℕ × Finset ℕ => r.1^2 * ∏ p ∈ r.2,p
  have sub : A ⊆ B.image f := by
    intro x hx
    obtain ⟨pos,le⟩ := mem_Ioc.mp hx
    obtain ⟨a,T,ha,e,pr⟩ := square_decomposition pos
    have sz : a ≤ x := by
      rw [e]
      exact le_trans (Nat.le_self_pow (by decide : 2≠0) a)
        (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ h => (pr _ h).pos))
    refine mem_image.mpr ⟨(a,T),mem_product.mpr ⟨mem_Ioc.mpr ⟨ha,sz.trans le⟩,mem_powerset.mpr ?_⟩,e.symm⟩
    intro p hp
    have d : p ∣ x := by rw [e]; exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ hp) _
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd pos d).trans le,pr p hp⟩
  let V := ∏ p ∈ P, (1+(1:ℚ)/p)
  have v0 : 0 ≤ V := Finset.prod_nonneg (fun _ _ => by positivity)
  have see : ((h:ℚ)+1)/2 ≤ 2*V := by
    calc
      _ ≤ ∑ d ∈ A,(1:ℚ)/d := harmonic_low h
      _ ≤ ∑ d ∈ B.image f,(1:ℚ)/d := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ ≤ ∑ z ∈ B,(1:ℚ)/f z := Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = (∑ a ∈ A, (1:ℚ)/(a:ℚ)^2)*V := by
        unfold B V
        rw [sum_product,Finset.sum_mul,prod_one_add]
        apply sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro t _
        simp [f,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((squares_recip N).trans
        (sub_le_self _ (by positivity))) v0
  change _ ≤ 4*V
  linarith only [see]

end Lemoine

/-
We reuse the relative-error sieve proved by the same contributor in
lefttosolve2/open-math-agents PR 282325, previously applied to A046927.
The dyadic primorial estimate also appears in PR 281307.
-/
namespace ThreeForms
open Nat Finset
open scoped Classical

lemma rotate {p m a : ℕ} (h : Nat.Coprime p a) :
    Set.InjOn (fun u => (m+a*u)%p) ↑(range p) := by
  intro u hu v hv e
  have ea : a*u ≡ a*v [MOD p] := Nat.ModEq.add_left_cancel' m e
  exact (Nat.ModEq.cancel_left_of_coprime h ea).eq_of_lt_of_lt (mem_range.mp hu) (mem_range.mp hv)

lemma residue_count {p m a : ℕ} (h : Nat.Coprime p a) (pos : 0 < p)
    (R : Finset ℕ) (sub : R ⊆ range p) :
    ((range p).filter fun u => (m+a*u)%p ∈ R).card=R.card := by
  let f := fun u => (m+a*u)%p
  have inj := rotate (m:=m) h
  have all : (range p).image f = range p := by
    refine eq_of_subset_of_card_le ?_ (by simpa only [f] using (Finset.card_image_of_injOn inj).ge)
    exact image_subset_iff.mpr (fun _ _ => mem_range.mpr (Nat.mod_lt _ pos))
  have eq : ((range p).filter fun u => f u ∈ R).image f = R := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      have := sub hx
      rw [← all] at this
      obtain ⟨u,hp,rfl⟩ := mem_image.mp this
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hp,hx⟩,rfl⟩
  have inj' : Set.InjOn f ↑((range p).filter fun u => f u ∈ R) :=
    inj.mono (by intro i hi;exact (mem_filter.mp hi).1)
  exact (Finset.card_image_of_injOn inj').symm.trans (congrArg Finset.card eq)

lemma sum_filter_card {α β : Type*} (A : Finset α) (B : Finset β)
    (Q : α → β → Prop) [∀ x y, Decidable (Q x y)] :
    ((A ×ˢ B).filter fun z => Q z.1 z.2).card =
      ∑ x ∈ A, (B.filter fun y => Q x y).card := by
  rw [← Nat.cast_id (((A ×ˢ B).filter fun z => Q z.1 z.2).card),← sum_boole,sum_product]
  simp only [sum_boole,Nat.cast_id]

lemma division_pair (p i : ℕ) (hp : 0 < p) (u v : ℕ) (hu : u < p) (e : i=u+p*v) :
    i%p=u ∧ i/p=v := by
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu,Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hu,zero_add]
  exact ⟨rfl,rfl⟩

lemma progression_loss
    (R : ℕ → Finset ℕ) (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ T N m a, S T N m a =
      ((range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q).card)
    (p : ℕ) (hp : 0 < p) (T : Finset ℕ) (N m a : ℕ) :
    let U := (range p).filter fun u => (m+a*u)%p ∈ R p
    (∑ u ∈ U, S T (N/p) (m+a*u) (a*p)) + S (insert p T) N m a ≤ S T N m a ∧
    S T N m a ≤ (∑ u ∈ U, S T (N/p+1) (m+a*u) (a*p)) + S (insert p T) N m a := by
  intro U
  let J := (range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q
  let D := J.filter fun i => (m+a*i)%p ∈ R p
  let C := fun M => (U ×ˢ range M).filter fun z =>
    ∀ q ∈ T, (m+a*z.1+a*p*z.2)%q ∉ R q
  have eq (M : ℕ) : (C M).card = ∑ u ∈ U,S T M (m+a*u) (a*p) := by
    unfold C
    rw [sum_filter_card U (range M) (fun u v =>
      ∀ q ∈ T, (m+a*u+a*p*v)%q ∉ R q)]
    simp_rw [hs]
  have partition : D.card + S (insert p T) N m a = S T N m a := by
    have e : S (insert p T) N m a =
        (J.filter fun i => (m+a*i)%p ∉ R p).card := by
      unfold J
      rw [hs,filter_filter]
      congr 1
      apply filter_congr
      intro i _
      simp [and_comm]
    rw [e,hs]
    exact Finset.card_filter_add_card_filter_not (s:=J) _
  have mod (u v : ℕ) : (m+a*(u+p*v))%p=(m+a*u)%p := by
    rw [show m+a*(u+p*v)=m+a*u+p*(a*v) by ring,Nat.add_mul_mod_self_left]
  have lo : (C (N/p)).card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun z => z.1+p*z.2)
    · rintro ⟨u,v⟩ h
      obtain ⟨e,g⟩ := mem_filter.mp h
      obtain ⟨z,l⟩ := mem_product.mp e
      obtain ⟨ut,hit⟩ := mem_filter.mp z
      have up : u<p := mem_range.mp ut
      have vle : v+1 ≤ N/p := mem_range.mp l
      have size := (Nat.le_div_iff_mul_le hp).mp vle
      rw [add_mul,one_mul,Nat.mul_comm v p] at size
      change u+p*v ∈ D
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
      · rw [show m+a*(u+p*v)=m+a*u+a*p*v by ring]
        exact g
      · rwa [mod]
    · rintro ⟨u,v⟩ hu ⟨x,y⟩ hx e
      have ut : u<p := mem_range.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hu).1).1).1
      have xt : x<p := mem_range.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).1
      obtain ⟨u1,v1⟩ := division_pair p (u+p*v) hp u v ut rfl
      obtain ⟨x1,y1⟩ := division_pair p (u+p*v) hp x y xt e
      exact Prod.ext (u1.symm.trans x1) (v1.symm.trans y1)
  have hi : D.card ≤ (C (N/p+1)).card := by
    apply card_le_card_of_injOn (fun i => (i%p,i/p))
    · intro i h
      obtain ⟨mem,hit⟩ := mem_filter.mp h
      obtain ⟨le,g⟩ := mem_filter.mp mem
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),?_⟩,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp le).le))⟩,?_⟩
      · rw [← mod (i%p) (i/p),Nat.mod_add_div]
        exact hit
      · change ∀ q ∈ T, (m+a*(i%p)+a*p*(i/p))%q ∉ R q
        rw [show m+a*(i%p)+a*p*(i/p)=m+a*(i%p+p*(i/p)) by ring,Nat.mod_add_div]
        exact g
    · intro i _ j _ e
      obtain ⟨u,v⟩ := Prod.mk.inj e
      exact Nat.ext_div_modEq v u
  rw [← eq,← eq]
  exact ⟨(Nat.add_le_add_right lo _).trans_eq partition,partition.ge.trans (Nat.add_le_add_right hi _)⟩

lemma density (R : ℕ → Finset ℕ) {p : ℕ} (pos : 0 < p)
    (lt : (R p).card < p) (few : (R p).card ≤ 3) :
    (1:ℚ)/4 ≤ 1 - ((R p).card:ℚ)/p ∧ 1 - ((R p).card:ℚ)/p ≤ 1 := by
  have cmp : 4*(R p).card ≤ 3*p := by omega
  have pp : (0:ℚ) < p := by exact_mod_cast pos
  have e : (4:ℚ)*(R p).card ≤ 3*p := by exact_mod_cast cmp
  constructor
  · have f : ((R p).card : ℚ)/p ≤ 3/4 := (div_le_iff₀ pp).mpr (by linarith)
    linarith
  · exact sub_le_self _ (by positivity)

lemma product_range (T : Finset ℕ) (w : ℕ → ℚ)
    (bounds : ∀ p ∈ T, (1:ℚ)/4 ≤ 1-w p ∧ 1-w p ≤ 1) :
    (1:ℚ)/4^T.card ≤ ∏ p ∈ T, (1-w p) ∧ ∏ p ∈ T, (1-w p) ≤ 1 := by
  constructor
  · calc
      _ = ∏ _p ∈ T, (1:ℚ)/4 := by rw [prod_const,div_pow,one_pow]
      _ ≤ _ := prod_le_prod (fun _ _ => by norm_num) (fun p hp => (bounds p hp).1)
  · exact prod_le_one (fun p hp => le_trans (by norm_num) (bounds p hp).1)
      (fun p hp => (bounds p hp).2)

lemma floor_gap (N p : ℕ) (pos : 0 < p) :
    ((N/p:ℕ):ℚ) ≤ (N:ℚ)/p ∧ (N:ℚ)/p ≤ ((N/p:ℕ):ℚ)+1 := by
  have pp : (0:ℚ) < p := by exact_mod_cast pos
  refine ⟨(le_div_iff₀ pp).mpr ?_,(div_le_iff₀ pp).mpr ?_⟩
  · exact_mod_cast Nat.div_mul_le_self N p
  · have v := Nat.div_add_mod N p
    have := Nat.mod_lt N pos
    have h : N ≤ (N/p+1)*p := by rw [Nat.add_mul,one_mul,Nat.mul_comm (N/p) p];omega
    exact_mod_cast h

lemma loss_bound (R : ℕ → Finset ℕ) (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ T N m a, S T N m a =
      ((range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q).card)
    (p : ℕ) (hp : 0 < p) (T : Finset ℕ) (N m a : ℕ)
    (sub : R p ⊆ range p) (hpa : Nat.Coprime p a) (V E : ℚ)
    (lo : ∀ u, (N:ℚ)/p*V-E ≤ (S T (N/p) u (a*p):ℚ))
    (hi : ∀ u, (S T (N/p+1) u (a*p):ℚ) ≤ (N:ℚ)/p*V+E) :
    |((S (insert p T) N m a:ℚ) - N*((1-((R p).card:ℚ)/p)*V)) -
      ((S T N m a:ℚ) - N*V)| ≤ (R p).card * E := by
  let U := (range p).filter fun u => (m+a*u)%p ∈ R p
  have sz : U.card = (R p).card := residue_count hpa hp (R p) sub
  obtain ⟨lower,upper⟩ := progression_loss R S hs p hp T N m a
  change (∑ u ∈ U, S T (N/p) (m+a*u) (a*p)) + _ ≤ _ at lower
  change _ ≤ (∑ u ∈ U, S T (N/p+1) (m+a*u) (a*p)) + _ at upper
  have e : (R p).card * ((N:ℚ)/p*V-E) + (S (insert p T) N m a:ℚ) ≤ S T N m a := by
    calc
      _ = (∑ _u ∈ U,((N:ℚ)/p*V-E))+(S (insert p T) N m a:ℚ) := by
        rw [sum_const,nsmul_eq_mul,sz]
      _ ≤ (∑ u ∈ U,(S T (N/p) (m+a*u) (a*p):ℚ)) + S (insert p T) N m a :=
        add_le_add_left (Finset.sum_le_sum fun u _ => lo (m+a*u)) _
      _ ≤ _ := by exact_mod_cast lower
  have f : (S T N m a:ℚ) ≤ (R p).card * ((N:ℚ)/p*V+E) + S (insert p T) N m a := by
    calc
      _ ≤ (∑ u ∈ U,(S T (N/p+1) (m+a*u) (a*p):ℚ)) + S (insert p T) N m a := by
        exact_mod_cast upper
      _ ≤ (∑ _u ∈ U,((N:ℚ)/p*V+E))+(S (insert p T) N m a:ℚ) :=
        add_le_add_left (Finset.sum_le_sum fun u _ => hi (m+a*u)) _
      _ = _ := by rw [sum_const,nsmul_eq_mul,sz]
  rw [abs_le]
  simp only [div_eq_mul_inv] at e f ⊢
  constructor <;> linarith only [e,f]

lemma crude (R : ℕ → Finset ℕ) (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ T N m a, S T N m a =
      ((range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q).card)
    (T : Finset ℕ) (data : ∀ p ∈ T, p.Prime ∧ R p ⊆ range p ∧ (R p).card < p ∧ (R p).card ≤ 3)
    (N m a : ℕ) (co : ∀ p ∈ T, Nat.Coprime p a) :
    |(S T N m a:ℚ) - N * ∏ p ∈ T, (1-((R p).card:ℚ)/p)| ≤ (7:ℚ)^T.card := by
  induction T using Finset.induction_on generalizing N m a with
  | empty => simp [hs]
  | @insert p T fresh ih =>
    let V := ∏ q ∈ T,(1-((R q).card:ℚ)/q)
    let e := (7:ℚ)^T.card
    have dt := fun q h => data q (mem_insert_of_mem h)
    obtain ⟨pr,sub,lt,few⟩ := data p (mem_insert_self _ _)
    have cop (q : ℕ) (h : q ∈ T) := co q (mem_insert_of_mem h)
    have cop' (q : ℕ) (h : q ∈ T) : Nat.Coprime q (a*p) := by
      have ne : q ≠ p := by intro eq;exact fresh (eq ▸ h)
      exact (cop q h).mul_right ((Nat.coprime_primes (dt q h).1 pr).mpr ne)
    have bd : (1:ℚ)/4^T.card ≤ V ∧ V ≤ 1 :=
      product_range T (fun q => ((R q).card:ℚ)/q)
        (fun q h => density R (dt q h).1.pos (dt q h).2.2.1 (dt q h).2.2.2)
    have v0 : 0 ≤ V := (show (0:ℚ) ≤ 1/4^T.card by positivity).trans bd.1
    have e1 : 1 ≤ e := one_le_pow₀ (by norm_num : (1:ℚ) ≤ 7)
    have f := floor_gap N p pr.pos
    have loss := loss_bound R S hs p pr.pos T N m a sub (co p (mem_insert_self _ _)) V (2*e)
      (by
        intro u
        have low := (abs_le.mp (ih dt (N/p) u (a*p) cop')).1
        change -e ≤ _ - _ * V at low
        linarith only [low,e1,bd.2,mul_le_mul_of_nonneg_right f.2 v0])
      (by
        intro u
        have high := (abs_le.mp (ih dt (N/p+1) u (a*p) cop')).2
        push_cast at high
        change _ - _ * V ≤ e at high
        linarith only [high,e1,bd.2,mul_le_mul_of_nonneg_right f.1 v0])
    have old := ih dt N m a cop
    change |(S T N m a:ℚ) - N*V| ≤ e at old
    have le : ((R p).card:ℚ) ≤ 3 := by exact_mod_cast few
    rw [prod_insert fresh,card_insert_of_notMem fresh,pow_succ]
    change |(S (insert p T) N m a:ℚ)-N*((1-((R p).card:ℚ)/p)*V)| ≤ e*7
    rw [abs_le] at loss old ⊢
    constructor <;> nlinarith only [loss.1,loss.2,old.1,old.2,le,e1]

/- The elementary primorial argument is reused from my proof in PR 281307. -/
lemma large_primes (P : Finset ℕ) (X h : ℕ)
    (data : ∀ p ∈ P, p.Prime ∧ p ≤ X ∧ 2^h < p) :
    h * P.card ≤ 2*X := by
  have sub : P ⊆ (range (X+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨pr,le,_⟩ := data p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩
  have a : 2^(h*P.card) ≤ 2^(2*X) := by
    calc
      _ = ∏ _p ∈ P, (2:ℕ)^h := by rw [prod_const,pow_mul]
      _ ≤ ∏ p ∈ P,p := Finset.prod_le_prod' (fun p hp => (data p hp).2.2.le)
      _ ≤ primorial X := Nat.le_of_dvd (primorial_pos X)
        (Finset.prod_dvd_prod_of_subset _ _ _ sub)
      _ ≤ 4^X := primorial_le_four_pow _
      _ = _ := by rw [pow_mul];rfl
  by_contra! h
  exact Nat.not_lt_of_ge a (Nat.pow_lt_pow_of_lt (by decide) h)

lemma shell_bound (R : ℕ → Finset ℕ) (T : Finset ℕ) (h c : ℕ) (ch : c ≤ h)
    (data : ∀ p ∈ T, p.Prime ∧ (R p).card ≤ 3 ∧ 2^h < p ∧ p ≤ 2^(h+1)) :
    (c:ℚ)*(∑ p ∈ T, ((R p).card:ℚ)/p) ≤ 12 := by
  have b := large_primes T (2^(h+1)) h
    (fun p hp => ⟨(data p hp).1,(data p hp).2.2.2,(data p hp).2.2.1⟩)
  have bd : c*T.card ≤ 4*2^h := by
    apply (Nat.mul_le_mul_right _ ch).trans
    rw [pow_succ] at b
    omega
  have bq : (c:ℚ)*T.card ≤ 4*2^h := by exact_mod_cast bd
  have z : (0:ℚ) < 2^h := by positivity
  calc
    _ ≤ (c:ℚ)*∑ _p ∈ T, (3:ℚ)/2^h := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro p hp
      obtain ⟨_,few,gt,_⟩ := data p hp
      exact div_le_div₀ (by norm_num) (by exact_mod_cast few) z (by exact_mod_cast gt.le)
    _ = (c:ℚ)*T.card*3/2^h := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ _ := (div_le_iff₀ z).mpr (by linarith)

lemma shells (R : ℕ → Finset ℕ) (T : Finset ℕ) (h c : ℕ) (ch : c ≤ h)
    (data : ∀ p ∈ T, p.Prime ∧ (R p).card ≤ 3 ∧ 2^c < p ∧ p ≤ 2^h) :
    (c:ℚ)*(∑ p ∈ T, ((R p).card:ℚ)/p) ≤ 12*((h:ℚ)-c) := by
  induction h, ch using Nat.le_induction generalizing T with
  | base =>
    have e : T=∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (Nat.not_lt_of_ge (data p hp).2.2.2) (data p hp).2.2.1
    simp [e]
  | succ h le ih =>
    have old := ih (T.filter fun p => p ≤ 2^h) (by
      intro p hp
      obtain ⟨mem,s⟩ := mem_filter.mp hp
      obtain ⟨pr,f,l,_⟩ := data p mem
      exact ⟨pr,f,l,s⟩)
    have new := shell_bound R (T.filter fun p => ¬ p ≤ 2^h) h c le (by
      intro p hp
      obtain ⟨mem,s⟩ := mem_filter.mp hp
      obtain ⟨pr,f,_,t⟩ := data p mem
      exact ⟨pr,f,lt_of_not_ge s,t⟩)
    rw [← Finset.sum_filter_add_sum_filter_not T (fun p => p ≤ 2^h)]
    push_cast
    linarith only [old,new]

lemma small_mass (R : ℕ → Finset ℕ) (T : Finset ℕ) (h c : ℕ)
    (c0 : 0 < c) (ch : c ≤ h) (le : 192*(h-c) ≤ c)
    (data : ∀ p ∈ T, p.Prime ∧ (R p).card ≤ 3 ∧ 2^c < p ∧ p ≤ 2^h) :
    ∑ p ∈ T, ((R p).card:ℚ)/p ≤ 1/16 := by
  have t := shells R T h c ch data
  have cmp : (192:ℚ) * (h-c:ℕ) ≤ c := by exact_mod_cast le
  rw [Nat.cast_sub ch] at cmp
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<c by exact_mod_cast c0)
  linarith only [t,cmp]

lemma prod_drop (w : ℕ → ℚ) (T : Finset ℕ)
    (data : ∀ p ∈ T, 0 ≤ w p ∧ w p ≤ 1) :
    1-∑ p ∈ T,w p ≤ ∏ p ∈ T, (1-w p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T fresh ih =>
    have old := ih (fun q hq => data q (mem_insert_of_mem hq))
    obtain ⟨a,b⟩ := data _ (mem_insert_self _ _)
    have nonneg : 0 ≤ ∑ q ∈ T,w q := sum_nonneg (fun q hq => (data q (mem_insert_of_mem hq)).1)
    rw [sum_insert fresh,prod_insert fresh]
    nlinarith only [old,nonneg,a,b,mul_nonneg a nonneg,
      mul_le_mul_of_nonneg_left old (sub_nonneg.mpr b)]

lemma prod_dec (R : ℕ → Finset ℕ) {A T : Finset ℕ} (sub : A ⊆ T)
    (data : ∀ p ∈ T, p.Prime ∧ R p ⊆ range p ∧ (R p).card < p ∧ (R p).card ≤ 3) :
    (∏ q ∈ T, (1-((R q).card:ℚ)/q)) ≤ ∏ q ∈ A, (1-((R q).card:ℚ)/q) := by
  have good (q : ℕ) (hq : q ∈ T) := density R (data q hq).1.pos
    (data q hq).2.2.1 (data q hq).2.2.2
  have a := product_range A (fun q => ((R q).card:ℚ)/q) (fun q h => good q (sub h))
  have b := product_range (T \ A) (fun q => ((R q).card:ℚ)/q)
    (fun q h => good q (mem_sdiff.mp h).1)
  rw [← prod_sdiff sub]
  exact mul_le_of_le_one_left ((show (0:ℚ)≤1/4^A.card by positivity).trans a.1) b.2

lemma product_positive (R : ℕ → Finset ℕ) {T : Finset ℕ}
    (data : ∀ p ∈ T, p.Prime ∧ R p ⊆ range p ∧ (R p).card < p ∧ (R p).card ≤ 3) :
    0 < ∏ q ∈ T, (1-((R q).card:ℚ)/q) := by
  refine Finset.prod_pos ?_
  intro p hp
  obtain ⟨pr,_,lt,f⟩ := data p hp
  exact lt_of_lt_of_le (by norm_num : (0:ℚ)<1/4) (density R pr.pos lt f).1

lemma upper_rounding {x y V W E : ℚ}
    (ey : y ≤ x) (ex : x ≤ y+1)
    (v : 0 ≤ V) (w : V ≤ W) (e0 : 0 ≤ E) (e : E ≤ 1/2) (big : 1 ≤ E*x) :
    x*V - 6*E*x*W ≤ y*V - 2*E*y*W ∧
    (y+1)*V + 3*E*(y+1)*W ≤ x*V + 6*E*x*W := by
  have w0 := v.trans w
  have m := mul_le_mul_of_nonneg_right big w0
  have c := mul_le_mul_of_nonneg_right e w0
  have a := mul_le_mul_of_nonneg_right ey (mul_nonneg e0 w0)
  have f := mul_le_mul_of_nonneg_right ey v
  have g := mul_le_mul_of_nonneg_right ex v
  constructor <;> linarith only [w0,w,m,c,a,f,g]

lemma sum_errors (A P : Finset ℕ) (sub : A ⊆ P) (w : ℕ → ℚ) (F : Finset ℕ → ℚ)
    (H : ℚ)
    (step : ∀ p ∈ P \ A, ∀ T : Finset ℕ, A ⊆ T → T ⊆ P → p ∉ T →
      |F (insert p T)-F T| ≤ H*w p) :
    |F P| ≤ |F A| + H*∑ p ∈ P \ A,w p := by
  have aux (D : Finset ℕ) (inc : D ⊆ P \ A) :
      |F (A ∪ D)| ≤ |F A| + H*∑ p ∈ D,w p := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert p D fresh ih =>
      have mem : p ∈ P \ A := inc (mem_insert_self _ _)
      have rest : D ⊆ P \ A := fun _ h => inc (mem_insert_of_mem h)
      have le : A ∪ D ⊆ P := union_subset sub (fun _ h => (mem_sdiff.mp (rest h)).1)
      have h := step p mem (A ∪ D) subset_union_left le
        (by simp [fresh,(mem_sdiff.mp mem).2])
      have eq : A ∪ insert p D = insert p (A ∪ D) := by ext; simp
      rw [eq,sum_insert fresh]
      have tri := abs_add_le (F (insert p (A ∪ D))-F (A ∪ D)) (F (A ∪ D))
      rw [sub_add_cancel] at tri
      linarith only [tri,h,ih rest]
  simpa only [Finset.union_sdiff_of_subset sub] using aux (P \ A) (by exact Subset.rfl)

/-- The upper block costs at most 1/16 of the local density.
A factor two improvement on the smaller block absorbs the accumulated error. -/
lemma glue_errors (R : ℕ → Finset ℕ) (P A : Finset ℕ) (sub : A ⊆ P)
    (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (data : ∀ p ∈ P, p.Prime ∧ R p ⊆ range p ∧ (R p).card < p ∧ (R p).card ≤ 3)
    (N m a : ℕ) (E : ℚ) (e0 : 0 ≤ E)
    (mass : ∑ p ∈ P \ A, ((R p).card:ℚ)/p ≤ 1/16)
    (base : |(S A N m a:ℚ) - N * ∏ p ∈ A, (1-((R p).card:ℚ)/p)| ≤
      E/2*N*∏ p ∈ A, (1-((R p).card:ℚ)/p))
    (step : ∀ p ∈ P \ A, ∀ T : Finset ℕ, A ⊆ T → T ⊆ P → p ∉ T →
      |((S (insert p T) N m a:ℚ)-N * ∏ q ∈ insert p T,(1-((R q).card:ℚ)/q)) -
        ((S T N m a:ℚ)-N * ∏ q ∈ T,(1-((R q).card:ℚ)/q))| ≤
        (6*E*N*(∏ q ∈ A,(1-((R q).card:ℚ)/q))) * (((R p).card:ℚ)/p)) :
    |(S P N m a:ℚ) - N * ∏ p ∈ P,(1-((R p).card:ℚ)/p)| ≤
      E*N*∏ p ∈ P,(1-((R p).card:ℚ)/p) := by
  let w := fun p : ℕ => ((R p).card:ℚ)/p
  let V := fun T : Finset ℕ => ∏ q ∈ T,(1-w q)
  let F := fun T : Finset ℕ => (S T N m a:ℚ)-N*V T
  have va : 0 < V A := product_positive R (fun p h => data p (sub h))
  have va0 : 0 ≤ E*N*V A := by positivity
  have low : (1-∑ p ∈ P \ A,w p)*V A ≤ V P := by
    have drop := prod_drop w (P \ A) (by
      intro p hp
      obtain ⟨pr,_,lt,_⟩ := data _ (mem_sdiff.mp hp).1
      unfold w
      exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast lt.le) (by positivity)⟩)
    have tmp := mul_le_mul_of_nonneg_right drop va.le
    unfold V
    rw [← prod_sdiff sub]
    exact tmp
  change |F A| ≤ E/2*N*V A at base
  change (∑ p ∈ P \ A,w p) ≤ 1/16 at mass
  change |F P| ≤ E*N*V P
  have bd := sum_errors A P sub w F (6*E*N*V A) step
  linarith only [bd,base,va0,mul_le_mul_of_nonneg_left mass va0,
    mul_le_mul_of_nonneg_left low (show 0 ≤ E*N by positivity)]

lemma raw_to_relative {N r t : ℕ} (size : 2^(5*t+r+1) ≤ N)
    (V : ℚ) (low : 1/(4:ℚ)^t ≤ V) :
    (7:ℚ)^t ≤ 1/(2:ℚ)^(r+1)*N*V := by
  apply le_trans _ (mul_le_mul_of_nonneg_left low (show (0:ℚ) ≤ 1/2^(r+1)*N by positivity))
  have p : 7^t*(2^(r+1)*4^t) ≤ N := by
    calc
      _ ≤ 8^t*(2^(r+1)*4^t) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) t)
      _ = 2^(5*t+r+1) := by
        rw [show 5*t+r+1=t*3+(r+1+t*2) by ring,pow_add (2:ℕ) (t*3),pow_add (2:ℕ) (r+1) (t*2),
          Nat.mul_comm t 3, Nat.mul_comm t 2,pow_mul 2 3,pow_mul 2 2]
        rfl
      _ ≤ _ := size
  have pq : (7:ℚ)^t*(2^(r+1)*4^t) ≤ N := by exact_mod_cast p
  field_simp
  linarith only [pq]

lemma tiny_primes (R : ℕ → Finset ℕ) (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ T N m a, S T N m a =
      ((range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q).card)
    (P : Finset ℕ)
    (data : ∀ p ∈ P, p.Prime ∧ R p ⊆ range p ∧ (R p).card < p ∧ (R p).card ≤ 3)
    (h r C N m a : ℕ) (co : ∀ p ∈ P, Nat.Coprime p a)
    (cap : ∀ p ∈ P, p ≤ 2^h) (small : h ≤ 512)
    (c0 : 5*2^512+1 ≤ C) (size : 2^(C+h*(512+r)) ≤ N) :
    |(S P N m a:ℚ)-N * ∏ p ∈ P, (1-((R p).card:ℚ)/p)| ≤
      1/(2:ℚ)^(r+1)*N*∏ p ∈ P, (1-((R p).card:ℚ)/p) := by
  by_cases z : h=0
  · have e : P=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have b := cap _ hp
      rw [z,pow_zero] at b
      exact Nat.not_lt_of_ge b (data _ hp).1.one_lt
    rw [e,hs]
    simp
  have sub : P ⊆ Icc 1 (2^h) := fun p hp => mem_Icc.mpr ⟨(data p hp).1.pos,cap p hp⟩
  have card : P.card ≤ 2^512 := by
    have d := card_le_card sub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at d
    exact d.trans (Nat.pow_le_pow_right (by decide) small)
  have bd : 5*P.card+r+1 ≤ C+h*(512+r) := by
    have := Nat.le_mul_of_pos_left (512+r) (show 0<h by omega)
    omega
  apply (crude R S hs P data N m a co).trans
  apply raw_to_relative ((Nat.pow_le_pow_right (by decide) bd).trans size)
  exact (product_range P (fun p => ((R p).card:ℚ)/p) (fun p hp =>
    density R (data _ hp).1.pos (data _ hp).2.2.1 (data _ hp).2.2.2)).1

lemma floor_size {C h k p N : ℕ} (pos : 0 < p) (le : p ≤ 2^h)
    (large : 2^(C+h*(k+1)) ≤ N) : 2^(C+h*k) ≤ N/p := by
  apply (Nat.le_div_iff_mul_le pos).mpr
  exact (Nat.mul_le_mul_left _ le).trans (by
    rw [← pow_add,show C+h*k+h=C+h*(k+1) by ring];exact large)

lemma divide_cost {C h r N p : ℕ} (h0 : 0 < h) (pos : 0 < p) (le : p ≤ 2^h)
    (size : 2^(C+h*(512+r)) ≤ N) :
    (1:ℚ) ≤ 1/2^(r+1)*((N:ℚ)/p) := by
  have e : 2^(r+1) ≤ N/p := by
    rw [show 512+r=511+r+1 by omega] at size
    refine le_trans (b:=2^(C+h*(511+r))) ?_ (floor_size pos le size)
    exact Nat.pow_le_pow_right (by decide) (by
      have := Nat.le_mul_of_pos_left (511+r) h0
      omega)
  have big : (2:ℚ)^(r+1) ≤ (N:ℚ)/p := le_trans (by exact_mod_cast e : (2:ℚ)^(r+1) ≤ ↑(N/p)) (floor_gap N p pos).1
  exact le_trans (by rw [one_div, inv_mul_cancel₀ (by positivity)] : (1:ℚ) ≤ 1/2^(r+1)*2^(r+1))
    (mul_le_mul_of_nonneg_left big (by positivity))

lemma acc {r : ℕ} : 0 ≤ (1:ℚ)/2^(r+1) ∧ (1:ℚ)/2^(r+1) ≤ 1/2 := by
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) ?_⟩
  rw [pow_succ]
  linarith only [one_le_pow₀ (n:=r) (by norm_num : (1:ℚ) ≤ 2)]

lemma twice (r : ℕ) : (1:ℚ)/2^(r+1) = 2*(1/2^(r+1+1)) := by
  rw [pow_succ (2:ℚ) (r+1)]
  field_simp

lemma insertion (R : ℕ → Finset ℕ) (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ T N m a, S T N m a =
      ((range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q).card)
    (p : ℕ) (hp : 0 < p) (T : Finset ℕ) (N m a : ℕ)
    (sub : R p ⊆ range p) (hpa : Nat.Coprime p a) (fresh : p ∉ T)
    (W E : ℚ) (v0 : 0 ≤ ∏ q ∈ T,(1-((R q).card:ℚ)/q))
    (vw : ∏ q ∈ T,(1-((R q).card:ℚ)/q) ≤ W)
    (e0 : 0 ≤ E) (e : E ≤ 1/2) (big : 1 ≤ E*((N:ℚ)/p))
    (lo : ∀ u, ((N/p:ℕ):ℚ)*(∏ q ∈ T,(1-((R q).card:ℚ)/q)) -
      2*E*((N/p:ℕ):ℚ)*W ≤ (S T (N/p) u (a*p):ℚ))
    (hi : ∀ u, (S T (N/p+1) u (a*p):ℚ) ≤
      (((N/p:ℕ):ℚ)+1)*(∏ q ∈ T,(1-((R q).card:ℚ)/q)) +
      3*E*(((N/p:ℕ):ℚ)+1)*W) :
    |((S (insert p T) N m a:ℚ)-N * ∏ q ∈ insert p T,(1-((R q).card:ℚ)/q)) -
        ((S T N m a:ℚ)-N * ∏ q ∈ T,(1-((R q).card:ℚ)/q))| ≤
        (6*E*N*W) * (((R p).card:ℚ)/p) := by
  have b := floor_gap N p hp
  have c := upper_rounding b.1 b.2 v0 vw e0 e big
  rw [prod_insert fresh]
  have h := loss_bound R S hs p hp T N m a sub hpa _ _ (fun u => c.1.trans (lo u))
    (fun u => (hi u).trans c.2)
  exact h.trans_eq (by ring)

lemma sift_mono (R : ℕ → Finset ℕ) (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ T N m a, S T N m a =
      ((range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q).card)
    (A T : Finset ℕ) (sub : A ⊆ T) (N m a : ℕ) :
    S T N m a ≤ S A N m a := by
  rw [hs,hs]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨mem,ok⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem,fun q hq => ok q (sub hq)⟩

lemma renewed {x y V W E : ℚ} (e0 : 0 ≤ E) (y0 : 0 ≤ y) (v0 : 0 ≤ V) (vw : V ≤ W)
    (h : |x - y*V| ≤ 2*E*y*V) :
    y*V-2*E*y*W ≤ x ∧ x ≤ y*V+3*E*y*W := by
  obtain ⟨l,u⟩ := abs_le.mp h
  have e := mul_nonneg e0 y0
  have w := mul_le_mul_of_nonneg_left vw e
  have p := mul_nonneg e (v0.trans vw)
  constructor <;> linarith only [l,u,w,p]

theorem fundamental (R : ℕ → Finset ℕ) (S : Finset ℕ → ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ T N m a, S T N m a =
      ((range N).filter fun i => ∀ q ∈ T, (m+a*i)%q ∉ R q).card)
    (C : ℕ) (c0 : 5*2^512+1 ≤ C)
    (t : ℕ) : ∀ (P : Finset ℕ) (h r N m a : ℕ),
    h + P.card < t →
    (∀ p ∈ P, p.Prime ∧ R p ⊆ range p ∧ (R p).card < p ∧ (R p).card ≤ 3) →
    (∀ p ∈ P, Nat.Coprime p a) →
    (∀ p ∈ P, p ≤ 2^h) → 2^(C+h*(512+r)) ≤ N →
    |(S P N m a:ℚ)-N * ∏ p ∈ P,(1-((R p).card:ℚ)/p)| ≤
      1/(2:ℚ)^(r+1)*N*∏ p ∈ P,(1-((R p).card:ℚ)/p) := by
  induction t with
  | zero => intro P h r N m a b;omega
  | succ t ih =>
    intro P h r N m a ht data co cap size
    by_cases small : h ≤ 512
    · exact tiny_primes R S hs P data h r C N m a co cap small c0 size
    let c := h-(h/512+1)
    have cpos : 0 < c := by unfold c;omega
    have ch : c < h := by unfold c;omega
    have thin : 192*(h-c) ≤ c := by unfold c;omega
    have shrink : (513+r)*c ≤ (512+r)*h := by
      have g : 513*c ≤ 512*h := by unfold c;omega
      nlinarith only [g,Nat.mul_le_mul_left r ch.le]
    have shrink0 : c*512 ≤ h*511 := by unfold c;omega
    let A := P.filter fun q => q ≤ 2^c
    let V := fun T : Finset ℕ => ∏ q ∈ T, (1-((R q).card:ℚ)/q)
    have sub : A ⊆ P := filter_subset _ _
    have bd (q : ℕ) (mem : q ∈ A) := (mem_filter.mp mem).2
    have da (q : ℕ) (mem : q ∈ A) := data q (sub mem)
    have ha : c+A.card < t := by have := card_le_card sub;omega
    have nonneg : 0 < V A := product_positive R da
    apply glue_errors R P A sub S data N m a _ (by positivity)
    · apply small_mass R _ h c cpos ch.le thin
      intro p hp
      obtain ⟨mem,notmem⟩ := mem_sdiff.mp hp
      exact ⟨(data p mem).1,(data p mem).2.2.2,lt_of_not_ge
        (fun e => notmem (mem_filter.mpr ⟨mem,e⟩)),cap p mem⟩
    · have red : 2^(C+c*(512+(r+1))) ≤ N := by
        apply le_trans _ size
        apply Nat.pow_le_pow_right (by decide)
        rw [show 512+(r+1)=513+r by omega,Nat.mul_comm c,Nat.mul_comm h]
        exact Nat.add_le_add_left shrink _
      have main := ih A c (r+1) N m a ha da (fun q mem => co _ (sub mem)) bd red
      rw [show (1:ℚ)/2^(r+1)/2=1/2^(r+1+1) by linarith only [twice r]]
      exact main
    · intro p hp T at' tp fresh
      have mem := (mem_sdiff.mp hp).1
      have pr := (data _ mem).1
      have csize : h+T.card < t := by
        have lt := card_lt_card (show T ⊂ P from ⟨tp,fun rev => fresh (rev mem)⟩)
        omega
      have dt (q : ℕ) (hq : q ∈ T) := data q (tp hq)
      have good (q : ℕ) (hq : q ∈ T) : Nat.Coprime q (a*p) := by
        have ne : q ≠ p := by intro e;exact fresh (e ▸ hq)
        exact (co q (tp hq)).mul_right ((Nat.coprime_primes (dt q hq).1 pr).mpr ne)
      have v0 : 0 < V T := product_positive R dt
      have vw : V T ≤ V A := prod_dec R at' dt
      have pc := divide_cost (by omega : 0<h) pr.pos (cap _ mem) size
      have eps := acc (r:=r)
      let E := (1:ℚ)/2^(r+1)
      have inner (u : ℕ) (Y : ℕ) (hy : N/p ≤ Y) :
          (Y:ℚ)*V T - 2*E*Y*V A ≤ (S T Y u (a*p):ℚ) ∧
          (S T Y u (a*p):ℚ) ≤ (Y:ℚ)*V T + 3*E*Y*V A := by
        by_cases boundary : r=0
        · have length : 2^(C+c*(512+0)) ≤ Y := by
            apply le_trans _ hy
            rw [boundary] at size
            have down := floor_size (C:=C) (h:=h) (k:=511) pr.pos (cap _ mem) size
            exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left shrink0 _)) down
          have low := ih A c 0 Y u (a*p) ha da (fun q hq => good q (at' hq)) bd length
          have mono : (S T Y u (a*p):ℚ) ≤ S A Y u (a*p) := by
            exact_mod_cast sift_mono R S hs A T at' Y u (a*p)
          have val : E = 1/2 := by unfold E;rw [boundary];norm_num
          rw [val]
          have up : (S A Y u (a*p):ℚ)-Y*V A ≤ 1/2*Y*V A := (abs_le.mp low).2
          have lt := mul_le_mul_of_nonneg_left vw (Nat.cast_nonneg (α:=ℚ) Y)
          have z := mul_nonneg (Nat.cast_nonneg (α:=ℚ) Y) v0.le
          constructor <;> linarith only [mono,up,lt,z,Nat.cast_nonneg (α:=ℚ) (S T Y u (a*p))]
        · have len : 2^(C+h*(512+(r-1))) ≤ Y := by
            rw [show 512+r=512+(r-1)+1 by omega] at size
            exact (floor_size pr.pos (cap _ mem) size).trans hy
          have old := ih T h (r-1) Y u (a*p) csize dt good (fun q e => cap q (tp e)) len
          have identity : (1:ℚ)/2^(r-1+1)=2*E := by
            unfold E
            rw [Nat.sub_add_cancel (by omega : 1 ≤ r),pow_succ (2:ℚ) r]
            field_simp
          rw [identity] at old
          exact renewed eps.1 (Nat.cast_nonneg _) v0.le vw old
      apply insertion R S hs p pr.pos T N m a (data _ mem).2.1 (co p mem) fresh
        (V A) E v0.le vw eps.1 eps.2 pc (fun u => (inner u _ le_rfl).1)
      intro u
      have hi := (inner u (N/p+1) (Nat.le_succ _)).2
      rw [Nat.cast_add,Nat.cast_one] at hi
      exact hi

end ThreeForms

/-
An elementary upper estimate for the reciprocal product over squarefree
divisors. Weight each prime by its binary length. The primorial bound
controls its first moment on each dyadic shell. A positive proportion
of the reciprocal mass then lies below a fixed power of the cutoff.
-/

namespace ThreeForms
open Nat Finset
open scoped Classical

lemma grade_shell (P : Finset ℕ) (h : ℕ)
    (data : ∀ p ∈ P, p.Prime ∧ 2^h < p ∧ p ≤ 2^(h+1)) :
    ∑ p ∈ P, ((Nat.log 2 p+1:ℕ):ℚ)/p ≤ 12 := by
  have b := large_primes P (2^(h+1)) h
    (fun p hp => ⟨(data p hp).1,(data p hp).2.2,(data p hp).2.1⟩)
  have bd : P.card * (h+2) ≤ 12*2^h := by
    by_cases z : h=0
    · have sub : P ⊆ range 3 := by
        intro p hp
        have := (data _ hp).2.2
        rw [z] at this
        exact mem_range.mpr (by omega)
      have := Finset.card_le_card sub
      rw [card_range] at this
      subst h
      omega
    · rw [pow_succ] at b
      have := Nat.mul_le_mul_right P.card (show h+2 ≤ 3*h by omega)
      nlinarith only [this,b]
  have z : (0:ℚ)<2^h := by positivity
  calc
    _ ≤ ∑ _p ∈ P, ((h+2:ℕ):ℚ)/2^h := by
      apply sum_le_sum
      intro p hp
      obtain ⟨pr,lo,hi⟩ := data p hp
      have log : Nat.log 2 p ≤ h+1 :=
        (Nat.log_mono_right hi).trans_eq (Nat.log_pow (by decide : 1<(2:ℕ)) _)
      exact div_le_div₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ log) z (by exact_mod_cast lo.le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
      exact (div_le_iff₀ z).mpr (by exact_mod_cast bd)

lemma grade_sum (P : Finset ℕ) (h : ℕ)
    (data : ∀ p ∈ P, p.Prime ∧ p ≤ 2^h) :
    ∑ p ∈ P, ((Nat.log 2 p+1:ℕ):ℚ)/p ≤ 12*(h:ℚ) := by
  induction h generalizing P with
  | zero =>
    have e : P=∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (Nat.not_lt_of_ge (data _ hp).2) (data _ hp).1.one_lt
    simp [e]
  | succ h ih =>
    have a := ih (P.filter fun p => p ≤ 2^h) (by
      intro p hp
      obtain ⟨mem,s⟩ := mem_filter.mp hp
      exact ⟨(data p mem).1,s⟩)
    have b := grade_shell (P.filter fun p => ¬p ≤ 2^h) h (by
      intro p hp
      obtain ⟨mem,s⟩ := mem_filter.mp hp
      exact ⟨(data p mem).1,lt_of_not_ge s,(data p mem).2⟩)
    rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 2^h)]
    push_cast at a b ⊢
    linarith only [a,b]

lemma moment (P : Finset ℕ) (w : ℕ → ℕ) :
    (∑ T ∈ P.powerset, (∑ t ∈ T, (w t:ℚ))*(∏ p ∈ T,(1:ℚ)/p)) ≤
    (∑ p ∈ P, (w p:ℚ)/p)*(∏ p ∈ P, (1+(1:ℚ)/p)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P fresh ih =>
    let W := ∑ T ∈ P.powerset, (∑ t ∈ T, (w t:ℚ))*(∏ q ∈ T,(1:ℚ)/q)
    let L := ∑ q ∈ P, (w q:ℚ)/q
    let V := ∏ q ∈ P, (1+(1:ℚ)/q)
    let x := (1:ℚ)/p
    have e : (∑ T ∈ P.powerset, (∑ t ∈ insert p T,(w t:ℚ))*(∏ q ∈ insert p T,(1:ℚ)/q))
        = (w p:ℚ)*x*V + x*W := by
      unfold V W
      rw [prod_one_add,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
      apply Finset.sum_congr rfl
      intro T hT
      have nt : p ∉ T := fun mem => fresh ((mem_powerset.mp hT) mem)
      rw [sum_insert nt,prod_insert nt]
      unfold x
      ring
    rw [sum_powerset_insert fresh,e,sum_insert fresh,prod_insert fresh]
    have z : (w p:ℚ)/p = w p*x := by unfold x;ring
    rw [z]
    change W + (w p*x*V+x*W) ≤ ((w p:ℚ)*x+L)*((1+x)*V)
    have hx : 0 ≤ x := by unfold x;positivity
    have v0 : 0 ≤ V := by unfold V;exact prod_nonneg (fun _ _ => by positivity)
    change W ≤ L*V at ih
    linarith only [ih,mul_le_mul_of_nonneg_left ih hx,
      show 0 ≤ (w p:ℚ)*x*x*V from by positivity]

/-- Dyadic harmonic bounds, also used in my proof for Erdos 711(i), PR 281307. -/
lemma harmonic_pow (k : ℕ) :
    ((k:ℚ)+1)/2 ≤ ∑ t ∈ Icc (1:ℕ) (2^k), (1:ℚ)/t ∧
    (∑ t ∈ Icc (1:ℕ) (2^k), (1:ℚ)/t) ≤ k+1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    let N := 2^k
    have pos : 0 < N := by unfold N;positivity
    have p : 0 < (N : ℚ) := by exact_mod_cast pos
    have eq : Icc (1:ℕ) (2^(k+1)) = Icc 1 N ∪ Ioc N (N+N) := by
      rw [pow_succ]
      change Icc 1 (N*2) = _
      ext i
      simp only [mem_union,mem_Icc,mem_Ioc]
      omega
    have disj : Disjoint (Icc 1 N) (Ioc N (N+N)) := by
      rw [disjoint_left]
      exact fun _ a b => (not_lt_of_ge (mem_Icc.mp a).2) (mem_Ioc.mp b).1
    have low : 1/2 ≤ ∑ t ∈ Ioc N (N+N), (1:ℚ)/t := by
      calc
        (1:ℚ)/2 = ∑ _t ∈ Ioc N (N+N), (1:ℚ)/(N+N) := by
          rw [sum_const,Nat.card_Ioc,Nat.add_sub_cancel_left,nsmul_eq_mul]
          field_simp
          ring
        _ ≤ _ := by
          apply sum_le_sum
          intro t ht
          obtain ⟨le,lt⟩ := mem_Ioc.mp ht
          exact one_div_le_one_div_of_le (by exact_mod_cast (pos.trans le)) (by exact_mod_cast lt)
    have high : (∑ t ∈ Ioc N (N+N), (1:ℚ)/t) ≤ 1 := by
      calc
        _ ≤ ∑ _t ∈ Ioc N (N+N), (1:ℚ)/N := by
          apply sum_le_sum
          intro t ht
          exact one_div_le_one_div_of_le p (by exact_mod_cast (mem_Ioc.mp ht).1.le)
        _ = _ := by
          rw [sum_const,Nat.card_Ioc,Nat.add_sub_cancel_left,nsmul_eq_mul]
          field_simp
    rw [eq,sum_union disj]
    unfold N at *
    push_cast
    constructor <;> linarith

end ThreeForms

namespace ThreeForms
open Nat Finset
open scoped Classical

lemma squarefree_mass (P : Finset ℕ) (h : ℕ)
    (data : ∀ p ∈ P, p.Prime ∧ p ≤ 2^h) :
    ∏ q ∈ P, (1+(1:ℚ)/q) ≤ 50*((h:ℚ)+1) := by
  let V := ∏ q ∈ P, (1+(1:ℚ)/q)
  let w := fun p : ℕ => Nat.log 2 p+1
  let b := 24*(h+1)
  let small := P.powerset.filter fun T => (∑ p ∈ T,w p) ≤ b
  let large := P.powerset.filter fun T => ¬(∑ p ∈ T,w p) ≤ b
  let val := fun T : Finset ℕ => ∏ q ∈ T, (1:ℚ)/q
  let weight := fun T : Finset ℕ => (∑ t ∈ T,(w t:ℚ))*val T
  have v0 : 0 ≤ V := Finset.prod_nonneg (fun _ _ => by positivity)
  have nonneg (T) : 0 ≤ val T := Finset.prod_nonneg fun _ _ => by positivity
  have wh (T) : 0 ≤ weight T := mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (nonneg T)
  have total : ∑ T ∈ P.powerset, weight T ≤ 12*(h:ℚ)*V :=
    (moment P w).trans (mul_le_mul_of_nonneg_right (grade_sum P h data) v0)
  have tail : ∑ T ∈ large, val T ≤ V/2 := by
    have z : (0:ℚ)<b := by unfold b;positivity
    apply le_of_mul_le_mul_left _ z
    calc
      _ = ∑ T ∈ large, (b:ℚ)*val T := Finset.mul_sum _ _ _
      _ ≤ ∑ T ∈ large, weight T := by
        apply Finset.sum_le_sum
        intro T hT
        have low := Nat.le_of_not_ge (mem_filter.mp hT).2
        apply mul_le_mul_of_nonneg_right _ (nonneg T)
        exact_mod_cast low
      _ ≤ ∑ T ∈ P.powerset, weight T :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun T _ _ => wh T)
      _ ≤ 12*(h:ℚ)*V := total
      _ ≤ (b:ℚ)*(V/2) := by unfold b;push_cast;linarith
  let f := fun T : Finset ℕ => ∏ p ∈ T,p
  have primes (T) (hT : T ∈ small) (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (data p (mem_powerset.mp (mem_filter.mp hT).1 hp)).1
  have inj : Set.InjOn f ↑small := by
    intro T ht U hu eq
    calc
      T = (f T).primeFactors := (Nat.primeFactors_prod (primes T ht)).symm
      _ = (f U).primeFactors := by rw [eq]
      _ = U := Nat.primeFactors_prod (primes U hu)
  have sub : small.image f ⊆ Icc (1:ℕ) (2^b) := by
    intro x hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
    apply mem_Icc.mpr
    refine ⟨Finset.prod_pos (fun p hp => (primes T ht p hp).pos),?_⟩
    calc
      _ ≤ ∏ p ∈ T,2^(w p) := Finset.prod_le_prod'
        fun p _ => (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) p).le
      _ = 2^(∑ p ∈ T,w p) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (mem_filter.mp ht).2
  have main : ∑ T ∈ small,val T ≤ (b:ℚ)+1 := by
    calc
      _ = ∑ d ∈ small.image f,(1:ℚ)/d := by
        rw [sum_image inj]
        apply sum_congr rfl
        intro T _
        simp [val, f]
      _ ≤ ∑ d ∈ Icc (1:ℕ) (2^b),(1:ℚ)/d :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ ≤ _ := (harmonic_pow b).2
  have e : (∑ T ∈ small,val T) + ∑ T ∈ large,val T = V :=
    (Finset.sum_filter_add_sum_filter_not P.powerset _ val).trans (Finset.prod_one_add P).symm
  change V ≤ _
  unfold b at main
  push_cast at main
  linarith only [e,main,tail,Nat.cast_nonneg (α:=ℚ) h]

end ThreeForms

namespace Lemoine
open Finset Nat
open scoped Classical

lemma roots (n p : ℕ) (hp : p.Prime) :
    let R := (range p).filter fun x => x = 0 ∨ (2*x)%p=(2*n+1)%p
    1 ≤ R.card ∧ R.card < p ∧ R.card ≤ 2 ∧ (¬p ∣ 4*n+2 → R.card=2) := by
  intro R
  have z : 0 ∈ R := mem_filter.mpr ⟨mem_range.mpr hp.pos,Or.inl rfl⟩
  have lo : 1 ≤ R.card := card_pos.mpr ⟨_,z⟩
  refine ⟨lo,?_⟩
  by_cases two : p=2
  · subst p
    have e : R={0} := by
      ext i
      simp only [R,mem_filter,mem_range,mem_singleton]
      omega
    rw [e,card_singleton]
    omega
  have co : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun h =>
    two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  let A := (range p).filter fun x => (2*x)%p=(2*n+1)%p
  have one : A.card=1 := by
    have h := ThreeForms.residue_count (m:=0) co hp.pos {(2*n+1)%p}
      (singleton_subset_iff.mpr (mem_range.mpr (Nat.mod_lt _ hp.pos)))
    simpa [A] using h
  have e : R=insert 0 A := by
    ext x
    simp only [R,A,mem_insert,mem_filter,mem_range]
    have := hp.pos
    omega
  rw [e]
  have u := card_insert_le 0 A
  have := hp.two_le
  refine ⟨by omega,by omega,?_⟩
  intro non
  have ne : 0 ∉ A := by
    intro hit
    have eq := (mem_filter.mp hit).2
    have d : p ∣ 2*n+1 := Nat.dvd_of_mod_eq_zero (by simpa using eq.symm)
    exact non (by rw [show 4*n+2=2*(2*n+1) by ring];exact dvd_mul_of_dvd_right d _)
  rw [card_insert_of_notMem ne,one]

lemma local_factor {p k : ℕ} (hp : p.Prime) (lo : 1 ≤ k)
    (n : ℕ) (two : ¬p ∣ 4*n+2 → k=2) :
    (1-(k:ℚ)/p)*(1+(1:ℚ)/p)^2 ≤ if p ∣ 4*n+2 then 1+(1:ℚ)/p else 1 := by
  have pos : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have a : (0:ℚ) ≤ 1/(p:ℚ) := by positivity
  split_ifs with h
  · have u : (1:ℚ)/p ≤ k/(p:ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast lo) pos.le
    apply (mul_le_mul_of_nonneg_right (sub_le_sub_left u 1) (sq_nonneg _)).trans
    linarith only [sq_nonneg (1/(p:ℚ)),pow_nonneg a 3]
  · rw [two h]
    push_cast
    rw [show (2:ℚ)/p=2*(1/(p:ℚ)) by ring]
    linarith only [sq_nonneg (1/(p:ℚ)),pow_nonneg a 3]

lemma density (n t : ℕ) (R : ℕ → Finset ℕ)
    (hr : ∀ p, R p=(range p).filter fun x => x = 0 ∨ (2*x)%p=(2*n+1)%p) :
    (t:ℚ)^2*(∏ p ∈ Nat.primesLE (2^t), (1-((R p).card:ℚ)/p)) ≤
      16*(∏ p ∈ (Nat.primesLE (2^t)).filter (fun p => p ∣ 4*n+2), (1+(1:ℚ)/p)) := by
  let P := Nat.primesLE (2^t)
  let V := ∏ p ∈ P, (1-((R p).card:ℚ)/p)
  let Z := ∏ p ∈ P, (1+(1:ℚ)/p)
  have non (p : ℕ) (h : p ∈ P) : 0 ≤ (1-((R p).card:ℚ)/p) := by
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp h
    have cp : (R p).card < p := by rw [hr];exact (roots n p pr).2.1
    have pos : (0:ℚ) < p := by exact_mod_cast pr.pos
    exact sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by rw [one_mul];exact_mod_cast cp.le))
  have v0 : 0 ≤ V := prod_nonneg non
  have prod : V * Z^2 ≤ ∏ p ∈ (Nat.primesLE (2^t)).filter (fun p => p ∣ 4*n+2), (1+(1:ℚ)/p) := by
    unfold V Z
    rw [← Finset.prod_pow,← prod_mul_distrib]
    rw [prod_filter]
    refine Finset.prod_le_prod (fun p hp => mul_nonneg (non p hp) (sq_nonneg _)) ?_
    intro p hp
    have pr := (Nat.mem_primesLE.mp hp).2
    rw [hr]
    exact local_factor pr (roots n p pr).1 n (roots n p pr).2.2.2
  have zl : (t:ℚ) ≤ 4*Z := le_trans (by linarith : (t:ℚ) ≤ t+1) (euler_lower t)
  calc
    _ ≤ (4*Z)^2*V := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) zl 2) v0
    _ = 16*(V*Z^2) := by ring
    _ ≤ _ := by gcongr

lemma sifting_upper (n t N : ℕ) (big : 5*2^512+1 ≤ t)
    (size : 2^(t+t*512) ≤ N) :
    (t:ℚ)^2 * ((range N).filter fun i => ∀ p ∈ Nat.primesLE (2^t),
      i%p ∉ (range p).filter fun x => x=0 ∨ (2*x)%p=(2*n+1)%p).card ≤
    24*N*(∏ p ∈ (Nat.primesLE (2^t)).filter (fun p => p ∣ 4*n+2), (1+(1:ℚ)/p)) := by
  let R := fun p => (range p).filter fun x => x=0 ∨ (2*x)%p=(2*n+1)%p
  let P := Nat.primesLE (2^t)
  let S := fun (T : Finset ℕ) (m b a : ℕ) =>
    ((range m).filter fun i => ∀ q ∈ T, (b+a*i)%q ∉ R q).card
  let V := ∏ p ∈ P,(1-((R p).card:ℚ)/p)
  have raw := ThreeForms.fundamental R S (fun _ _ _ _ => rfl) t big (t+P.card+1) P t 0 N 0 1
    (by omega) (by
      intro p hp
      have pr := (Nat.mem_primesLE.mp hp).2
      exact ⟨pr,filter_subset _ _,(roots n p pr).2.1, (roots n p pr).2.2.1.trans (by decide)⟩)
    (fun _ _ => Nat.coprime_one_right _) (fun _ hp => (Nat.mem_primesLE.mp hp).1) size
  have up : (S P N 0 1:ℚ) ≤ (3/2)*N*V := by
    have p : (S P N 0 1:ℚ)-N*V ≤ 1/(2:ℚ)^(0+1)*N*V := (abs_le.mp raw).2
    linarith only [p]
  have z : (t:ℚ)^2*V ≤ 16*(∏ p ∈ (Nat.primesLE (2^t)).filter (fun p => p ∣ 4*n+2), (1+(1:ℚ)/p)) := density n t R (fun _ => rfl)
  have s : S P N 0 1 = ((range N).filter fun i => ∀ p ∈ P, i%p ∉ R p).card := by simp [S]
  rw [← s]
  calc
    _ ≤ (t:ℚ)^2 * (3/2*N*V) := by gcongr
    _ = 3/2*(N:ℚ)*((t:ℚ)^2*V) := by ring
    _ ≤ 3/2*(N:ℚ)*(16*(∏ p ∈ (Nat.primesLE (2^t)).filter (fun p => p ∣ 4*n+2), (1+(1:ℚ)/p))) := by gcongr
    _ = _ := by ring

end Lemoine

namespace Lemoine
open Finset Nat
open scoped Classical

lemma witness_split {n N z : ℕ} (size : n < N) :
    ((range (n+1)).filter fun p => p.Prime ∧ p ≠ 2 ∧ 2*p < 2*n+1 ∧
        Nat.Prime (2*n+1-2*p)).card ≤ 2*z +
      ((range N).filter fun i => ∀ p ∈ Nat.primesLE z,
        i%p ∉ (range p).filter fun x => x=0 ∨ (2*x)%p=(2*n+1)%p).card := by
  let A := (range (n+1)).filter fun p => p.Prime ∧ p ≠ 2 ∧ 2*p < 2*n+1 ∧
        Nat.Prime (2*n+1-2*p)
  let B := A.filter fun p => 2*n+1-2*p ≤ z
  let C := (range N).filter fun i => ∀ p ∈ Nat.primesLE z,
        i%p ∉ (range p).filter fun x => x=0 ∨ (2*x)%p=(2*n+1)%p
  have b : B.card ≤ z := by
    let f := fun p => 2*n+1-2*p
    have mem (p : ℕ) (h : p ∈ B) : 2*p < 2*n+1 := (mem_filter.mp (mem_filter.mp h).1).2.2.2.1
    have inj : Set.InjOn f ↑B := by
      intro i hi j hj eq
      unfold f at eq
      have := mem i hi
      have := mem j hj
      omega
    have sub : B.image f ⊆ Ioc 0 z := by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      exact mem_Ioc.mpr ⟨Nat.sub_pos_of_lt (mem p hp),(mem_filter.mp hp).2⟩
    simpa [Finset.card_image_of_injOn inj] using card_le_card sub
  have sub : A ⊆ Ioc 0 z ∪ B ∪ C := by
    intro i hi
    obtain ⟨-,pr,-,lt,qr⟩ := mem_filter.mp hi
    by_cases small : i ≤ z
    · exact mem_union_left _ (mem_union_left _ (mem_Ioc.mpr ⟨pr.pos,small⟩))
    by_cases other : 2*n+1-2*i ≤ z
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,other⟩))
    refine mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩)
    intro p hp h
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
    rcases (mem_filter.mp h).2 with div|eq
    · have dd := (Nat.prime_dvd_prime_iff_eq prime pr).mp (Nat.dvd_of_mod_eq_zero div)
      omega
    · have e : 2*i ≡ 2*n+1 [MOD p] := by
        change (2*i)%p=_
        rwa [Nat.mul_mod_mod] at eq
      have d : p ∣ 2*n+1-2*i := (Nat.modEq_iff_dvd' lt.le).mp e
      have := (Nat.prime_dvd_prime_iff_eq prime qr).mp d
      omega
  have u := (card_le_card sub).trans (card_union_le _ _)
  have v := card_union_le (Ioc 0 z) B
  rw [Nat.card_Ioc,Nat.sub_zero] at v
  change A.card ≤ 2*z+C.card
  omega

lemma sum_recip_ge_one (n : ℕ) : 1 ≤ ∑ d ∈ (4*n+2).divisors,(1:ℚ)/d := by
  have h : 1 ∈ (4*n+2).divisors := Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  simpa using Finset.single_le_sum (f:=fun d : ℕ => (1:ℚ)/d) (fun _ _ => by positivity) h

lemma product_upper (n t X : ℕ) (hx : X=2^(1024*t)) (big : 5*2^512+1 ≤ t) (hn : n < 2*X) :
    (t:ℚ)^2 * ((range (n+1)).filter fun p => p.Prime ∧ p ≠ 2 ∧ 2*p < 2*n+1 ∧
      Nat.Prime (2*n+1-2*p)).card ≤ 50*X*(∏ p ∈ (Nat.primesLE (2^t)).filter (fun p => p ∣ 4*n+2), (1+(1:ℚ)/p)) := by
  have size : 2^(t+t*512) ≤ 2*X := by
    apply le_trans _ (Nat.le_mul_of_pos_left X (by decide : 0<2))
    rw [hx]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have sm : t^2*2^t ≤ X := by
    have le : t ≤ 2^t := (Nat.lt_two_pow_self (n:=t)).le
    apply (Nat.mul_le_mul_right (2^t) (Nat.pow_le_pow_left le 2)).trans
    rw [← pow_mul,← pow_add,hx]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have eb : (t:ℚ)^2*(2^t:ℚ) ≤ X := by exact_mod_cast sm
  let D := ∏ p ∈ (Nat.primesLE (2^t)).filter (fun p => p ∣ 4*n+2), (1+(1:ℚ)/p)
  have ub : (t:ℚ)^2*(2^t:ℚ) ≤ X*D := eb.trans (le_mul_of_one_le_right
    (by positivity) (Finset.one_le_prod (fun _ _ => le_add_of_nonneg_right (by positivity))))
  have sp := Nat.cast_le (α:=ℚ) |>.mpr (witness_split (z:=2^t) hn)
  push_cast at sp
  have v := sifting_upper n t (2*X) big size
  push_cast at v
  apply (mul_le_mul_of_nonneg_left sp (sq_nonneg (t:ℚ))).trans
  unfold D at ub
  linarith only [ub,v]

lemma upper (n t X : ℕ) (hx : X=2^(1024*t)) (big : 5*2^512+1 ≤ t) (hn : n < 2*X) :
    (t:ℚ)^2 * ((range (n+1)).filter fun p => p.Prime ∧ p ≠ 2 ∧ 2*p < 2*n+1 ∧
      Nat.Prime (2*n+1-2*p)).card ≤ 50*X*(∑ d ∈ (4*n+2).divisors, (1:ℚ)/d) := by
  apply (product_upper n t X hx big hn).trans
  exact mul_le_mul_of_nonneg_left (squarefree_recip (by omega)
    (fun p hp => ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩))
      (by positivity)
end Lemoine

namespace Lemoine
open Finset Nat
open scoped Classical

lemma tail_sq (D : ℕ) (pd : 0 < D) (N : ℕ) :
    (∑ i ∈ Ioc D N,(1:ℚ)/(i:ℚ)^2) ≤ 1/(D:ℚ) := by
  by_cases lt : D ≤ N
  · suffices (∑ i ∈ Ioc D N,(1:ℚ)/(i:ℚ)^2) ≤ 1/(D:ℚ)-1/(N:ℚ) from
      this.trans (sub_le_self _ (by positivity))
    induction N,lt using Nat.le_induction with
    | base => simp
    | succ n le ih =>
      rw [sum_Ioc_succ_top le]
      push_cast
      apply (add_le_add_left ih ((1:ℚ)/((n:ℚ)+1)^2)).trans
      have pos : 0 < (n:ℚ) := by exact_mod_cast pd.trans_le le
      have k : (1:ℚ)/((n:ℚ)+1)^2 ≤ 1/(n:ℚ)-1/((n:ℚ)+1) := by
        field_simp
        linarith
      linarith only [k]
  · rw [Ioc_eq_empty_of_le (by omega),sum_empty];positivity

lemma divisor_tail (D : ℕ) (pd : 0 < D) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, if D<d then (1:ℚ)/d else 0) ≤ N/(D:ℚ) := by
  rw [divisor_flip N (fun d _ => if D<d then (1:ℚ)/d else 0)]
  have w : (Ioc 0 N).filter (fun i => D < i) = Ioc D N := by
    ext i
    simp only [mem_filter,mem_Ioc]
    omega
  calc
    _ ≤ ∑ d ∈ Ioc 0 N, if D < d then N*((1:ℚ)/(d:ℚ)^2) else 0 := by
      apply sum_le_sum
      intro d hd
      rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
      split_ifs
      · have pos : 0 < (d:ℚ) := by exact_mod_cast (mem_Ioc.mp hd).1
        have le : ((N/d:ℕ):ℚ)*d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
        field_simp
        linarith only [le]
      · simp
    _ = (N:ℚ)*∑ d ∈ Ioc D N, (1:ℚ)/(d:ℚ)^2 := by rw [← sum_filter,w,mul_sum]
    _ ≤ _ := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (tail_sq D pd N)
        (Nat.cast_nonneg (α:=ℚ) N)

lemma divisor_mass (D : ℕ) (pd : 0 < D) (X : ℕ) (S : Finset ℕ)
    (sub : S ⊆ range (2*X)) :
    (∑ n ∈ S, ∑ d ∈ (4*n+2).divisors, (1:ℚ)/d) ≤ D*(S.card:ℚ)+(8*X:ℚ)/D := by
  let F := fun m : ℕ => ∑ d ∈ m.divisors, if D<d then (1:ℚ)/d else 0
  let f := fun n : ℕ => 4*n+2
  have map : S.image f ⊆ Ioc 0 (8*X) := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    have := mem_range.mp (sub hn)
    unfold f
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hi : (∑ n ∈ S,F (f n)) ≤ (8*X:ℚ)/D := by
    have inj : Set.InjOn f ↑S := by intro a _ b _ eq;unfold f at eq;omega
    rw [← sum_image inj]
    apply (sum_le_sum_of_subset_of_nonneg map (by
      intro m _ _
      unfold F
      exact sum_nonneg fun _ _ => by split <;> positivity)).trans
    simpa [F] using divisor_tail D pd (8*X)
  have cut (m : ℕ) :
      (∑ d ∈ m.divisors, (1:ℚ)/d) ≤ D+F m := by
    let B := m.divisors.filter fun d => d ≤ D
    have cover : B ⊆ Ioc 0 D := by
      intro d hd
      obtain ⟨h,lt⟩ := mem_filter.mp hd
      exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors h,lt⟩
    have small : (∑ d ∈ B,(1:ℚ)/d) ≤ (D:ℚ) := by
      calc
        _ ≤ ∑ _d ∈ B, (1:ℚ) := by
          refine sum_le_sum fun d hd => ?_
          have pd' : (1:ℚ) ≤ d := by exact_mod_cast (mem_Ioc.mp (cover hd)).1
          simpa using one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) pd'
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul,mul_one]
          exact_mod_cast (show B.card ≤ D by simpa using card_le_card cover)
    apply le_trans _ (add_le_add_left small (F m))
    unfold B F
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rcases le_or_gt i D with h|h
    · simp [h,not_lt.mpr h]
    · simp [h,not_le.mpr h]
  calc
    _ ≤ ∑ n ∈ S,((D:ℚ)+F (f n)) := sum_le_sum (fun n _ => cut (f n))
    _ = (D:ℚ)*S.card + ∑ n ∈ S,F (f n) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := by gcongr

end Lemoine

namespace Lemoine
open Finset Nat
open scoped Classical

lemma spread_algebra {x k g : ℚ} (px : 0 < x) (pk : 0 < k)
    (h : x^2 ≤ k*(2*x*(x/(4*k))+50*x*(1600*k*g+8*x/(1600*k)))) :
    x ≤ 320000*k^2*g := by
  apply le_of_mul_le_mul_left _ px
  have e : k*(2*x*(x/(4*k))+50*x*(1600*k*g+8*x/(1600*k))) =
      3/4*x^2+80000*k^2*x*g := by
    field_simp
    ring
  linarith only [h,e]

/-- A lower bound on the total mass suffices, even if representations were removed. -/
lemma spread (X t K : ℕ) (px : 0 < X) (pk : 0 < K) (B : Finset ℕ)
    (sub : B ⊆ range (2*X)) (a : ℕ → ℕ)
    (low : X^2 ≤ K*t^2*∑ n ∈ B,a n)
    (high : ∀ n ∈ B, (t:ℚ)^2*a n ≤ 50*X*(∑ d ∈ (4*n+2).divisors,(1:ℚ)/d)) :
    X ≤ 320000*K^2*(B.filter (fun n => X ≤ 4*K*t^2*a n)).card := by
  let c := (X:ℚ)/(4*K)
  let F := fun n : ℕ => ∑ d ∈ (4*n+2).divisors,(1:ℚ)/d
  let G := B.filter (fun n => X ≤ 4*K*t^2*a n)
  have kp : (0:ℚ) < K := by exact_mod_cast pk
  have xp : (0:ℚ) < X := by exact_mod_cast px
  have each (n : ℕ) (h : n ∈ B) :
      (t:ℚ)^2*a n ≤ c+50*X*(if X ≤ 4*K*t^2*a n then F n else 0) := by
    split_ifs with ok
    · exact (high n h).trans (le_add_of_nonneg_left (by unfold c;positivity))
    · rw [mul_zero,add_zero]
      apply (le_div_iff₀ (by positivity : 0 < 4*(K:ℚ))).mpr
      rw [mul_comm,← mul_assoc]
      exact_mod_cast (not_le.mp ok).le
  have cap : (B.card:ℚ) ≤ 2*X := by
    exact_mod_cast (show B.card ≤ 2*X by simpa using card_le_card sub)
  have tail : (∑ n ∈ G,F n) ≤ 1600*K*(G.card:ℚ)+8*X/(1600*K) := by
    have d := divisor_mass (1600*K) (by positivity) X G ((filter_subset _ _).trans sub)
    push_cast at d
    exact d
  have total : (t:ℚ)^2*(∑ n ∈ B,(a n:ℚ)) ≤
      2*X*c+50*X*(1600*K*(G.card:ℚ)+8*X/(1600*K)) := by
    rw [mul_sum]
    apply (sum_le_sum each).trans
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_filter]
    exact add_le_add (mul_le_mul_of_nonneg_right cap (by unfold c;positivity))
      (mul_le_mul_of_nonneg_left tail (by positivity))
  have start : (X:ℚ)^2 ≤ K*((t:ℚ)^2*∑ n ∈ B,(a n:ℚ)) := by
    rw [← mul_assoc]
    exact_mod_cast low
  have result := spread_algebra (g:=(G.card:ℚ)) xp kp
    (start.trans (mul_le_mul_of_nonneg_left total kp.le))
  exact_mod_cast result

theorem dyadic_many (a : ℕ → ℕ) (ha : ∀ n, a n =
    ((range (n+1)).filter fun p => p.Prime ∧ p ≠ 2 ∧ 2*p < 2*n+1 ∧
        Nat.Prime (2*n+1-2*p)).card) :
    ∃ L T : ℕ, 0<L ∧ ∀ t ≥ T, let X := 2^(1024*t);
      X ≤ L*((range (2*X)).filter (fun n =>
        4≤n ∧ n%3=2 ∧ ¬(n-1).Prime ∧ n%2=1 ∧ X ≤ L*t^2*a n)).card := by
  obtain ⟨K,kp,h⟩ := first_moment
  let L := 320000*K^2
  refine ⟨L,max K (5*2^512+1),by unfold L; positivity,?_⟩
  intro t ht X
  obtain ⟨k,big⟩ := max_le_iff.mp ht
  let B := (range (2*X)).filter (fun n => 4≤n ∧ n%3=2 ∧ ¬(n-1).Prime ∧ n%2=1)
  have u := spread X t K (by unfold X; positivity) kp B (filter_subset _ _) a
    (by simp_rw [ha];exact h t k)
    (fun n hn => by rw [ha]; exact upper n t X rfl big (mem_range.mp (mem_filter.mp hn).1))
  apply u.trans
  refine Nat.mul_le_mul_left _ (card_le_card ?_)
  intro n hn
  obtain ⟨hb,ok⟩ := mem_filter.mp hn
  obtain ⟨mem,lo,e,npr,od⟩ := mem_filter.mp hb
  have le : 4*K ≤ L := by
    have := Nat.le_self_pow (by decide : 2≠0) K
    unfold L
    omega
  exact mem_filter.mpr ⟨mem,lo,e,npr,od,ok.trans (by gcongr)⟩

end Lemoine

namespace Lemoine
open Finset Nat
open scoped Classical

lemma scales (T Y : ℕ) (hy : 2^(1024*T+1) ≤ Y) :
    ∃ t ≥ T, t ≤ Nat.log 2 Y ∧ 2*2^(1024*t) ≤ Y ∧ Y ≤ 2^1025*2^(1024*t) := by
  let t := (Nat.log 2 Y - 1)/1024
  have large := Nat.le_log_of_pow_le (by decide : 1<2) hy
  have h : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have le : 1024*t+1 ≤ Nat.log 2 Y := by unfold t; omega
  have gt : Nat.log 2 Y +1 ≤ 1025+1024*t := by unfold t; omega
  refine ⟨t,by unfold t;omega,by omega,?_,?_⟩
  · rw [mul_comm,← pow_succ]
    exact (Nat.pow_le_pow_right (by decide) le).trans (Nat.pow_log_le_self _ h.ne')
  · rw [← pow_add]
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) Y).le.trans
      (Nat.pow_le_pow_right (by decide) gt)

/-- Positive lower density with the correct order of magnitude as a lower
bound on each multiplicity. The indices satisfy all hypotheses of the step. -/
theorem positive_proportion (a : ℕ → ℕ) (ha : ∀ n, a n =
    ((range (n+1)).filter fun p => p.Prime ∧ p ≠ 2 ∧ 2*p < 2*n+1 ∧
        Nat.Prime (2*n+1-2*p)).card) :
    ∃ C Y₀ : ℕ, 0<C ∧ ∀ Y ≥ Y₀,
      Y ≤ C*((range Y).filter (fun n =>
        4≤n ∧ n%3=2 ∧ ¬(n-1).Prime ∧ n%2=1 ∧ 1≤a n ∧ Y ≤ C*(Nat.log 2 Y)^2*a n)).card := by
  obtain ⟨L,T,pos,u⟩ := dyadic_many a ha
  refine ⟨2^1025*L,2^(1024*T+1),by positivity,?_⟩
  intro Y hy
  obtain ⟨t,ht,le,lo,hi⟩ := scales T Y hy
  have b := u t ht
  dsimp only at b
  rw [mul_assoc (2^1025) L]
  apply hi.trans
  refine Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _ (card_le_card ?_)))
  intro n hn
  obtain ⟨m,h4,e,pr,od,s⟩ := mem_filter.mp hn
  have q : 1 ≤ a n := by
    by_contra! h
    rw [show a n=0 by omega,mul_zero] at s
    exact (not_lt_of_ge s) (by positivity)
  refine mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp m).trans_le lo),h4,e,pr,od,q,hi.trans ?_⟩
  rw [mul_assoc (2^1025) L,mul_assoc (2^1025)]
  apply Nat.mul_le_mul_left
  exact s.trans (by gcongr)

end Lemoine

namespace Lemoine
open Finset Nat
open scoped Classical

lemma multiples_bound (d N : ℕ) (pd : 0 < d) :
    (((Ioc 0 N).filter (fun n => d ∣ n)).card:ℚ) ≤ (N:ℚ)/d := by
  let A := (Ioc 0 N).filter (fun n => d ∣ n)
  have sub : A ⊆ (Ioc 0 (N/d)).image (fun i => d*i) := by
    intro n hn
    obtain ⟨m,dv⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ioc.mp m
    exact mem_image.mpr ⟨n/d,mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd lo dv) pd,
      Nat.div_le_div_right hi⟩, Nat.mul_div_cancel' dv⟩
  have b : A.card ≤ N/d := by simpa using (card_le_card sub).trans card_image_le
  apply (le_div_iff₀ (by exact_mod_cast pd : 0 < (d:ℚ))).mpr
  exact_mod_cast (Nat.le_div_iff_mul_le pd).mp b

lemma local_expansion (T : Finset ℕ) (data : ∀ p ∈ T, p.Prime) (n : ℕ) (c : ℚ) :
    (∏ p ∈ T, if p ∣ n then c/p else 0) =
      if (∏ p ∈ T,p) ∣ n then ∏ p ∈ T,c/p else 0 := by
  split_ifs with h
  · exact prod_congr rfl fun p hp => if_pos ((dvd_prod_of_mem _ hp).trans h)
  · have non : ¬∀ p ∈ T,p ∣ n := fun u =>
      h (Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (data p hp)) u)
    push Not at non
    obtain ⟨p,hp,np⟩ := non
    exact prod_eq_zero hp (if_neg np)

lemma product_mean (P : Finset ℕ) (data : ∀ p ∈ P, p.Prime) (N : ℕ) (c : ℚ) (hc : 0 ≤ c) :
    (∑ n ∈ Ioc 0 N, ∏ p ∈ P.filter (fun p => p ∣ n), (1+c/p)) ≤
      N * ∏ p ∈ P,(1+c/(p:ℚ)^2) := by
  have e (n : ℕ) :
      (∏ p ∈ P.filter (fun p => p ∣ n), (1+c/p)) =
        ∑ T ∈ P.powerset, ∏ p ∈ T, if p ∣ n then c/p else 0 := by
    rw [← prod_one_add,prod_filter]
    refine prod_congr rfl fun p _ => ?_
    split <;> simp
  simp_rw [e]
  rw [sum_comm,prod_one_add,Finset.mul_sum]
  apply sum_le_sum
  intro T hT
  have pr : ∀ p ∈ T, p.Prime := fun p hp => data _ (mem_powerset.mp hT hp)
  simp_rw [local_expansion T pr]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  let d := ∏ p ∈ T,p
  have pd : 0 < d := prod_pos (fun p hp => (pr p hp).pos)
  apply (mul_le_mul_of_nonneg_right (multiples_bound d N pd)
      (prod_nonneg (fun _ _ => by positivity))).trans
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold d
  rw [Nat.cast_prod,← Finset.prod_div_distrib]
  exact le_of_eq (prod_congr rfl (fun p _ => by rw [sq,div_div]))

lemma prod_est (P : Finset ℕ) (f : ℕ → ℚ) (h : ∀ p, 0 ≤ f p) :
    (∏ p ∈ P, (1+f p)) ≤ 1 + (∑ p ∈ P,f p) * ∏ p ∈ P, (1+f p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P np ih =>
    rw [prod_insert np,sum_insert np]
    have v := Finset.prod_nonneg (s:=P) (f:=fun i => 1+f i)
      (fun i _ => add_nonneg zero_le_one (h i))
    have s := Finset.sum_nonneg (s:=P) (fun i _ => h i)
    linarith only [ih,mul_nonneg (mul_nonneg (h p) (h p)) v,
      mul_nonneg (mul_nonneg (h p) s) v]

lemma large_product (P : Finset ℕ) (k z : ℕ) (pk : 0 < k)
    (bounds : ∀ p ∈ P, 4*k<p ∧ p ≤ z) :
    (∏ p ∈ P,(1+2*k/(p:ℚ)^2)) ≤ 2 := by
  have sub : P ⊆ Ioc (4*k) z := fun p hp => mem_Ioc.mpr (bounds p hp)
  have l : (∑ p ∈ P,(2*k:ℚ)/(p:ℚ)^2) ≤ 1/2 := by
    apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    have e := tail_sq (4*k) (by omega) z
    push_cast at e
    calc
      _ = 2*(k:ℚ)*(∑ p ∈ Ioc (4*k) z, (1:ℚ)/(p:ℚ)^2) := by
        rw [mul_sum]
        exact sum_congr rfl fun p _ => by ring
      _ ≤ 2*(k:ℚ)*(1/(4*k)) := by gcongr
      _ = _ := by field_simp;norm_num
  have h := prod_est P (fun p => (2*k:ℚ)/(p:ℚ)^2) (fun _ => by positivity)
  have v := Finset.prod_nonneg (s:=P) (f:=fun p : ℕ => 1+(2*k:ℚ)/(p:ℚ)^2)
      (fun _ _ => by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right l v]

end Lemoine

namespace Lemoine
open Finset Nat
open scoped Classical

lemma power_prime (k p : ℕ) (u : 4*k<p) :
    (1+1/(p:ℚ))^k ≤ 1+2*k/(p:ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have pos : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
    have h : 2*(k:ℚ) ≤ p := by exact_mod_cast (show 2*k ≤ p by omega)
    apply (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans
    field_simp
    linarith

lemma power_split (P : Finset ℕ) (data : ∀ p ∈ P, p.Prime) (k n : ℕ) :
    (∏ p ∈ P.filter (fun p => p ∣ n), (1+(1:ℚ)/p))^k ≤
      (50*((Nat.log 2 (4*k):ℚ)+2))^k*
      (∏ p ∈ (P.filter (fun p => 4*k < p)).filter (fun p => p ∣ n), (1+(2*k:ℚ)/p)) := by
  let Q := P.filter (fun p => p ∣ n)
  let A := Q.filter (fun p => p ≤ 4*k)
  let B := Q.filter (fun p => ¬p ≤ 4*k)
  have e : (P.filter (fun p => 4*k < p)).filter (fun p => p ∣ n) = B := by
    ext p
    simp [Q,B,and_assoc,and_comm]
  rw [e,← prod_filter_mul_prod_filter_not Q (fun p => p ≤ 4*k),mul_pow]
  have low : (∏ p ∈ A, (1+(1:ℚ)/p)) ≤ 50*((Nat.log 2 (4*k):ℚ)+2) := by
    have h := ThreeForms.squarefree_mass A (Nat.log 2 (4*k)+1) (by
      intro p hp
      obtain ⟨h,lt⟩ := mem_filter.mp hp
      exact ⟨data p (mem_filter.mp h).1,
        lt.trans (Nat.lt_pow_succ_log_self (by decide : 1<2) (4*k)).le⟩)
    push_cast at h
    linarith only [h]
  apply mul_le_mul (pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity) low k) _
    (pow_nonneg (prod_nonneg fun _ _ => by positivity) _) (by positivity)
  rw [← prod_pow]
  exact prod_le_prod (fun p _ => by positivity)
    (fun p hp => power_prime k p (not_le.mp (mem_filter.mp hp).2))

lemma weight_moments (k N z : ℕ) (pk : 0 < k) :
    (∑ n ∈ Ioc 0 N, (∏ p ∈ (Nat.primesLE z).filter
        (fun p => p ∣ n), (1+(1:ℚ)/p))^k) ≤
      2*N*(50*((Nat.log 2 (4*k):ℚ)+2))^k := by
  let P := Nat.primesLE z
  let Q := P.filter (fun p => 4*k < p)
  let C := (50*((Nat.log 2 (4*k):ℚ)+2))^k
  have data (p : ℕ) (hp : p ∈ P) := (Nat.mem_primesLE.mp hp).2
  have mean := product_mean Q (fun p hp => data p (mem_filter.mp hp).1) N (2*k) (by positivity)
  have prod := large_product Q k z pk (fun p hp =>
    ⟨(mem_filter.mp hp).2,(Nat.mem_primesLE.mp (mem_filter.mp hp).1).1⟩)
  have pr := mean.trans (mul_le_mul_of_nonneg_left prod (Nat.cast_nonneg N))
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, C*∏ p ∈ Q.filter (fun p => p ∣ n), (1+(2*k:ℚ)/p) :=
      sum_le_sum (fun n _ => power_split P data k n)
    _ ≤ C*(N*2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left pr (by unfold C;positivity)
    _ = _ := by unfold C;ring

end Lemoine

namespace Lemoine
open Finset Nat
open scoped Classical

lemma index_average (Y z k : ℕ) (pk : 0 < k) :
    (∑ n ∈ range Y, (∏ p ∈ (Nat.primesLE z).filter
        (fun p => p ∣ 4*n+2), (1+(1:ℚ)/p))^k) ≤
      8*Y*(50*((Nat.log 2 (4*k):ℚ)+2))^k := by
  let f := fun n : ℕ => 4*n+2
  let F := fun m : ℕ => (∏ p ∈ (Nat.primesLE z).filter
        (fun p => p ∣ m), (1+(1:ℚ)/p))^k
  have inj : Set.InjOn f ↑(range Y) := by intro i _ j _ eq;unfold f at eq;omega
  have sub : (range Y).image f ⊆ Ioc 0 (4*Y) := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have := mem_range.mp hi
    unfold f
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  change (∑ n ∈ range Y,F (f n)) ≤ _
  rw [← sum_image inj]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
    pow_nonneg (prod_nonneg fun _ _ => by positivity) _)).trans ?_
  have h := weight_moments k (4*Y) z pk
  push_cast at h
  rw [← mul_assoc,show (2:ℚ)*4=8 by norm_num] at h
  exact h

set_option maxRecDepth 4096 in
lemma all_indices (a : ℕ → ℕ) (ha : ∀ n, a n =
    ((range (n+1)).filter fun p => p.Prime ∧ p ≠ 2 ∧ 2*p < 2*n+1 ∧
        Nat.Prime (2*n+1-2*p)).card) :
    ∃ B N : ℕ, 0<B ∧ ∀ Y ≥ N, ∃ z : ℕ, ∀ n < Y,
      (Nat.log 2 Y:ℚ)^2*a n ≤ B*Y*(∏ p ∈ (Nat.primesLE z).filter
        (fun p => p ∣ 4*n+2), (1+(1:ℚ)/p)) := by
  obtain ⟨H,hH⟩ : ∃ H : ℕ, H=2^1024 := ⟨_,rfl⟩
  obtain ⟨T,hT⟩ : ∃ T : ℕ, T=5*2^512+1 := ⟨_,rfl⟩
  refine ⟨1024^2*50*H,2^(1024*T),by rw [hH];positivity,?_⟩
  intro Y hy
  let t := Nat.log 2 Y/1024+1
  let X := 2^(1024*t)
  have lg := Nat.le_log_of_pow_le (by decide : 1<2) hy
  have big : T ≤ t := by clear hT hH;unfold t;omega
  have le : Nat.log 2 Y+1 ≤ 1024*t := by clear hT hH;unfold t;omega
  have gt : 1024*t ≤ 1024+Nat.log 2 Y := by clear hT hH;unfold t;omega
  have pos : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have xl : Y < X := (Nat.lt_pow_succ_log_self (by decide : 1<2) Y).trans_le
    (Nat.pow_le_pow_right (by decide) le)
  have hi : X ≤ H*Y := by
    refine le_trans ?_ (Nat.mul_le_mul_left H (Nat.pow_log_le_self 2 pos.ne'))
    rw [hH];unfold X
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) gt
  refine ⟨2^t,?_⟩
  intro n hn
  let V := ∏ p ∈ (Nat.primesLE (2^t)).filter (fun p => p ∣ 4*n+2), (1+(1:ℚ)/p)
  have vp : 0 ≤ V := prod_nonneg (fun _ _ => add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg _)))
  have q : (t:ℚ)^2*a n ≤ 50*X*V := by
    rw [ha]
    exact product_upper n t X rfl (hT ▸ big) ((hn.trans xl).trans_le (Nat.le_mul_of_pos_left _ (by decide)))
  have u : (Nat.log 2 Y:ℚ) ≤ 1024*t := by
    exact_mod_cast (show Nat.log 2 Y ≤ 1024*t by clear hT hH;omega)
  have v : (X:ℚ) ≤ H*(Y:ℚ) := by exact_mod_cast hi
  push_cast
  calc
    _ ≤ (1024*(t:ℚ))^2*a n := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) u _) (Nat.cast_nonneg _)
    _ = 1024^2*((t:ℚ)^2*a n) := by ring
    _ ≤ 1024^2*(50*X*V) := by gcongr
    _ ≤ 1024^2*(50*(H*(Y:ℚ))*V) := by exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v (by positivity)) vp) (by positivity)
    _ = _ := by unfold V;ring

/-- Uniform in the moment order k, with no restriction on the odd prime summands. -/
theorem upper_moments (a : ℕ → ℕ) (ha : ∀ n, a n =
    ((range (n+1)).filter fun p => p.Prime ∧ p ≠ 2 ∧ 2*p < 2*n+1 ∧
        Nat.Prime (2*n+1-2*p)).card) :
    ∃ C N : ℕ, 0<C ∧ ∀ Y ≥ N, ∀ k : ℕ, 0<k →
      ∑ n ∈ range Y, ((Nat.log 2 Y)^2*a n)^k ≤
        8*Y * (C*Y*(Nat.log 2 (4*k)+2))^k := by
  obtain ⟨B,N,bp,all⟩ := all_indices a ha
  refine ⟨50*B,N,by positivity,?_⟩
  intro Y hy k pk
  obtain ⟨z,cap⟩ := all Y hy
  let V := fun n : ℕ => ∏ p ∈ (Nat.primesLE z).filter
        (fun p => p ∣ 4*n+2), (1+(1:ℚ)/p)
  have h : (∑ n ∈ range Y, ((Nat.log 2 Y:ℚ)^2*a n)^k) ≤
      8*Y * (50*B*Y*((Nat.log 2 (4*k):ℚ)+2))^k := by
    calc
      _ ≤ ∑ n ∈ range Y, ((B*(Y:ℚ))^k*(V n)^k) := by
        apply sum_le_sum
        intro n hn
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (cap n (mem_range.mp hn)) _
      _ ≤ (B*(Y:ℚ))^k*(8*Y*(50*((Nat.log 2 (4*k):ℚ)+2))^k) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (index_average Y z k pk) (by positivity)
      _ = _ := by simp only [mul_pow]; ring
  exact_mod_cast h

end Lemoine

namespace Lemoine
open Finset Nat
open scoped Classical

lemma order_choice (P : ℕ) :
    let j := 2*(Nat.log 2 P+10);
    32*P*(Nat.log 2 (4*(j+1))+2) ≤ 2^j := by
  intro j
  let m := Nat.log 2 P+10
  have lg := Nat.log_le_self 2 (4*(j+1))
  have small : Nat.log 2 (4*(j+1))+2 ≤ 16*m := by unfold j at lg ⊢; unfold m;omega
  have u : P ≤ 2^(Nat.log 2 P+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) P).le
  have v : m ≤ 2^m := (Nat.lt_two_pow_self (n:=m)).le
  calc
    _ ≤ 32*2^(Nat.log 2 P+1)*(16*2^m) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ u) (small.trans (Nat.mul_le_mul_left _ v))
    _ = 2^9*2^(Nat.log 2 P+1)*2^m := by ring
    _ = _ := by
      rw [← pow_add,← pow_add]
      congr 1
      unfold j m
      omega

lemma heavy_mass (B : Finset ℕ) (w : ℕ → ℕ) (Y M j : ℕ) (pm : 0<M)
    (moment : ∑ n ∈ B,(w n)^(j+1) ≤ 8*Y*M^(j+1)) :
    2^j*(∑ n ∈ B.filter (fun n => 2*M < w n),w n) ≤ 8*Y*M := by
  let H := B.filter (fun n => 2*M < w n)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pm j)
  calc
    _ = ∑ n ∈ H,(2*M)^j*w n := by rw [← mul_sum,mul_pow]; ring
    _ ≤ ∑ n ∈ H,(w n)^(j+1) := by
      apply sum_le_sum
      intro n hn
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (mem_filter.mp hn).2.le _)
    _ ≤ ∑ n ∈ B,(w n)^(j+1) := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := moment.trans (le_of_eq (by ring))

lemma trim (B : Finset ℕ) (w : ℕ → ℕ) (Y D C j : ℕ)
    (py : 0<Y) (_pd : 0<D) (pc : 0<C) (sub : B.card ≤ Y)
    (mass : Y^2 ≤ D*∑ n ∈ B,w n) (cut : 32*D*C ≤ 2^j)
    (moment : ∑ n ∈ B,(w n)^(j+1) ≤ 8*Y*(C*Y)^(j+1)) :
    Y ≤ 4*D*C*(B.filter (fun n => Y ≤ 4*D*w n ∧ w n ≤ 2*(C*Y))).card := by
  let G := fun n => Y ≤ 4*D*w n ∧ w n ≤ 2*(C*Y)
  let H := fun n => 2*(C*Y)<w n
  let h := ∑ n ∈ B.filter H,w n
  let g := (B.filter G).card
  have heavy : 4*D*h ≤ Y^2 := by
    have top := heavy_mass B w Y (C*Y) j (by positivity) moment
    have bound := (Nat.mul_le_mul_right h cut).trans top
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<8*C)
    change 32*D*C*h ≤ 8*Y*(C*Y) at bound
    linarith only [bound]
  have each (n : ℕ) (_hn : n ∈ B) :
      4*D*w n ≤ Y + (if G n then 8*D*(C*Y) else 0) + 4*D*(if H n then w n else 0) := by
    by_cases large : H n
    · rw [if_pos large]
      omega
    rw [if_neg large,mul_zero,add_zero]
    by_cases enough : Y ≤ 4*D*w n
    · have le : w n ≤ 2*(C*Y) := le_of_not_gt large
      rw [if_pos (show G n from ⟨enough,le⟩)]
      linarith only [Nat.mul_le_mul_left (4*D) le,Nat.zero_le Y]
    · omega
  have cap : 4*D*(∑ n ∈ B,w n) ≤ B.card*Y+g*(8*D*(C*Y))+4*D*h := by
    have sum := sum_le_sum each
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,
      ← mul_sum,← sum_filter,smul_eq_mul,smul_eq_mul] at sum
    exact sum
  apply Nat.le_of_mul_le_mul_left _ py
  change _ ≤ Y*(4*D*C*g)
  linarith only [mass,heavy,cap,Nat.mul_le_mul_right Y sub]

end Lemoine

namespace Lemoine
open Finset Nat
open scoped Classical

lemma mass_bound (Y A : ℕ) (B : Finset ℕ) (w : ℕ → ℕ)
    (many : Y ≤ A*(B.filter (fun n => Y ≤ A*w n)).card) :
    Y^2 ≤ A^2*∑ n ∈ B,w n := by
  let G := B.filter (fun n => Y ≤ A*w n)
  have s : G.card*Y ≤ A*∑ n ∈ B,w n := by
    calc
      _ = ∑ _n ∈ G,Y := by simp
      _ ≤ ∑ n ∈ G,A*w n := sum_le_sum (fun n hn => (mem_filter.mp hn).2)
      _ ≤ _ := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  rw [sq,sq,mul_assoc]
  apply (Nat.mul_le_mul_right Y many).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ s

/-- An adversary keeps a fraction at least 1/J of all the representations on
the target progression. The assertion holds simultaneously for every J,
including when J grows with Y. The logarithmic loss L is of order log log J. -/
theorem retention (a : ℕ → ℕ) (ha : ∀ n, a n =
    ((range (n+1)).filter fun p => p.Prime ∧ p ≠ 2 ∧ 2*p < 2*n+1 ∧
        Nat.Prime (2*n+1-2*p)).card) :
    ∃ C N : ℕ, 0<C ∧ ∀ Y ≥ N, ∀ J : ℕ, 0<J →
      let B := (range Y).filter (fun n => 4≤n ∧ n%3=2 ∧ ¬(n-1).Prime ∧ n%2=1)
      let j := 2*(Nat.log 2 (C*J*C)+10)
      let L := Nat.log 2 (4*(j+1))+2
      ∀ r : ℕ → ℕ, (∀ n ∈ B, r n ≤ a n) → (∑ n ∈ B,a n) ≤ J*∑ n ∈ B,r n →
        Y ≤ 4*(C*J)*(C*L)*(B.filter (fun n =>
          Y ≤ 4*(C*J)*((Nat.log 2 Y)^2*r n) ∧ (Nat.log 2 Y)^2*r n ≤ 2*(C*L*Y))).card := by
  obtain ⟨A,M,ap,many⟩ := positive_proportion a ha
  obtain ⟨U,T,up,bound⟩ := upper_moments a ha
  let C := A^2+U
  have cp : 0<C := by unfold C;omega
  refine ⟨C,max 1 (max M T),cp,?_⟩
  intro Y hy J jp B j L r le keep
  have py : 0 < Y := by omega
  let z := (Nat.log 2 Y)^2
  have lo : Y ≤ A*(B.filter (fun n => Y ≤ A*(z*a n))).card := by
    apply (many Y (by omega)).trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro n hn
    obtain ⟨m,h4,e,pr,od,_,h⟩ := mem_filter.mp hn
    rw [mul_assoc] at h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,h4,e,pr,od⟩,h⟩
  have init := mass_bound Y A B (fun n => z*a n) lo
  have left : Y^2 ≤ C*J*∑ n ∈ B,z*r n := by
    rw [← mul_sum] at init ⊢
    calc
      _ ≤ _ := init
      _ ≤ C*(z*(J*∑ n ∈ B,r n)) := by
        exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.mul_le_mul_left _ keep)
      _ = _ := by ring
  have cut : 32*(C*J)*(C*L) ≤ 2^j := by
    rw [← mul_assoc, mul_assoc 32 (C*J) C]
    exact order_choice (C*J*C)
  have lim : (∑ n ∈ B,(z*r n)^(j+1)) ≤ 8*Y*(C*L*Y)^(j+1) := by
    calc
      _ ≤ ∑ n ∈ B,(z*a n)^(j+1) :=
        sum_le_sum (fun n hn => Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (le n hn)) _)
      _ ≤ ∑ n ∈ range Y,(z*a n)^(j+1) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ 8*Y*(U*Y*L)^(j+1) := bound Y (by omega) _ (by omega)
      _ ≤ _ := by
        rw [mul_right_comm C L Y]
        have : U ≤ C := Nat.le_add_left _ _
        gcongr
  exact trim B (fun n => z*r n) Y (C*J) (C*L) j py (Nat.mul_pos cp jp)
    (Nat.mul_pos cp (Nat.succ_pos _)) (by simpa using card_le_card (show B ⊆ range Y from filter_subset _ _))
    left cut lim

end Lemoine

/-
The bit lemmas for repunits, unions and shifts are from my earlier proof
for A046927 (PR 282325). Here a single bit represents an entire residue
class position. A divisor d starts at d^2 and marks indices d apart.
-/
namespace Lemoine
open Nat
/-- A repunit in base 2^d, with all exponents multiples of d. -/
lemma comb_step (d t : ℕ) (pos : 0 < d) :
    (2^(d*(t+1))-1)/(2^d-1) =
      2^d*((2^(d*t)-1)/(2^d-1))+1 := by
  let b := 2^d
  have b1 : 1 < b := Nat.one_lt_two_pow pos.ne'
  have e (k : ℕ) : (b^k-1)/(b-1)*(b-1) = b^k-1 := by
    apply Nat.div_mul_cancel
    exact Nat.sub_one_dvd_pow_sub_one b k
  rw [pow_mul,pow_mul]
  change (b^(t+1)-1)/(b-1)=b*((b^t-1)/(b-1))+1
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < b-1)
  rw [e,add_mul,mul_assoc,e,one_mul,pow_succ]
  have bt : 1 ≤ b^t := Nat.one_le_pow _ _ (by omega)
  rw [Nat.mul_sub_left_distrib,mul_one,Nat.mul_comm b (b^t)]
  have := Nat.mul_le_mul_right b bt
  rw [one_mul] at this
  omega

lemma comb_bit {d k i : ℕ} (pos : 0 < d) (lt : i < k) :
    Nat.testBit ((2^(d*k)-1)/(2^d-1)) (d*i) = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [comb_step d k pos]
    have h := Nat.one_lt_two_pow pos.ne'
    rw [Nat.testBit_two_pow_mul_add _ h]
    cases i with
    | zero => simp [pos]
    | succ i =>
      have e : d*(i+1) ≥ d := by rw [Nat.mul_succ];omega
      rw [if_neg (not_lt_of_ge e),Nat.mul_succ,Nat.add_sub_cancel]
      exact ih (by omega)

lemma affine_factors (d v k : ℕ) (e : 12*k+1=d*v) (h : d ≤ v) :
    (d*d)%12=1 ∧ ∃ i : ℕ, k=d*d/12+d*i := by
  have eq : d%12 * (v%12) %12=1 := by
    rw [← Nat.mul_mod,← e]
    omega
  have u : ∀ a b : Fin 12, (a.val*b.val)%12=1 →
      a.val=b.val ∧ a.val*a.val%12=1 := by decide
  obtain ⟨same,sq⟩ := u ⟨d%12,Nat.mod_lt _ (by decide)⟩ ⟨v%12,Nat.mod_lt _ (by decide)⟩ eq
  have s : d*d%12=1 := by rw [Nat.mul_mod];exact sq
  refine ⟨s,?_⟩
  have div : 12 ∣ v-d := (Nat.modEq_iff_dvd' h).mp same
  obtain ⟨i,hi⟩ := div
  have a : v=d+12*i := by omega
  rw [a,show d*(d+12*i)=d*d+12*(d*i) by ring] at e
  exact ⟨i,by omega⟩

lemma progression_bit {B k d : ℕ} (hk : k<B) (hd : 0<d)
    (ex : ∃ i : ℕ, k=d*d/12+d*i) :
    Nat.testBit (((2^(d*(B/d+1))-1)/(2^d-1)) <<< (d*d/12)) k = true := by
  obtain ⟨i,e⟩ := ex
  have cap : i ≤ B/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm];omega)
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨by omega,?_⟩
  rw [show k-d*d/12=d*i by omega]
  exact comb_bit hd (by omega)

lemma progression_sieve (B F : ℕ) (f : F = Nat.factorial 84) (bad : ℕ → ℕ)
    (start : bad 0 = 1)
    (step : ∀ j, let d := j+2
                 bad (j+1) =
                  if (d*d%12 == 1) && ((d ≤ 84) || (F%d != 0)) then
                    bad j ||| (((2^(d*(B/d+1))-1)/(2^d-1)) <<< (d*d/12))
                  else bad j)
    (j k : ℕ) (hk : k<B) :
    (k=0 ∨ (¬(12*k+1).Prime ∧ (12*k+1).minFac ≤ j+1)) →
    (bad j).testBit k = true := by
  induction j with
  | zero =>
    intro h
    rcases h with z|⟨np,b⟩
    · simp [start,z]
    · by_cases z : k=0
      · simp [start,z]
      have := (Nat.minFac_prime (by omega : 12*k+1≠1)).two_le
      omega
  | succ j ih =>
    intro h
    rw [step]
    by_cases small : k=0 ∨ (¬(12*k+1).Prime ∧ (12*k+1).minFac ≤ j+1)
    · have a := ih small
      split
      · rw [Nat.testBit_or,a];rfl
      · exact a
    have ne : k≠0 := fun q => small (Or.inl q)
    obtain ⟨np,lim⟩ := h.resolve_left ne
    have fac : (12*k+1).minFac = j+2 := by
      have l : ¬ (12*k+1).minFac ≤ j+1 := fun le => small (Or.inr ⟨np,le⟩)
      omega
    let d := j+2
    have pos : 0<d := by unfold d;omega
    have pr : d.Prime := by
      rw [show d=(12*k+1).minFac from fac.symm]
      exact Nat.minFac_prime (by omega)
    obtain ⟨v,e⟩ : d∣12*k+1 := by rw [show d=(12*k+1).minFac from fac.symm];apply Nat.minFac_dvd
    have sq := Nat.minFac_sq_le_self (by omega : 0<12*k+1) np
    rw [fac,pow_two] at sq
    have lt : d ≤ v := Nat.le_of_mul_le_mul_left (e ▸ (show d*d ≤ 12*k+1 from sq)) pos
    obtain ⟨s,ex⟩ := affine_factors d v k e lt
    have skip : d ≤ 84 ∨ F%d ≠ 0 := by
      by_cases a : d ≤ 84
      · exact .inl a
      · right
        intro div
        exact a (pr.dvd_factorial.mp (f ▸ Nat.dvd_of_mod_eq_zero div))
    have flag : ((d*d%12 == 1) && ((d ≤ 84) || (F%d != 0))) = true := by
      simpa only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] using
        And.intro s skip
    rw [if_pos flag,Nat.testBit_or,Bool.or_eq_true]
    exact .inr (progression_bit hk pos ex)

end Lemoine

namespace Lemoine
open Nat

lemma prime_union (k : ℕ) (us : List ℕ) (V : ℕ)
    (pr : ∀ u ∈ us, Nat.Prime (6*u+5))
    (h : Nat.testBit (List.foldr (fun u mask => Nat.lor (Nat.shiftLeft V u) mask) 0 us) k = true) :
    ∃ u, Nat.Prime (6*u+5) ∧ u ≤ k ∧ Nat.testBit V (k-u) = true := by
  induction us with
  | nil => simp at h
  | cons a t ih =>
    change ((V <<< a) ||| List.foldr (fun u mask => Nat.lor (Nat.shiftLeft V u) mask) 0 t).testBit k = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with hit|rest
    · exact ⟨a,pr a (by simp),hit⟩
    · exact ih (fun u hu => pr u (List.mem_cons_of_mem _ hu)) rest

lemma affine_prime (B J : ℕ) (size : 12*B+1 < (J+2)^2)
    (F : ℕ) (f : F = Nat.factorial 84) (bad : ℕ → ℕ)
    (start : bad 0 = 1)
    (step : ∀ j, let d := j+2
                 bad (j+1) =
                  if (d*d%12 == 1) && ((d ≤ 84) || (F%d != 0)) then
                    bad j ||| (((2^(d*(B/d+1))-1)/(2^d-1)) <<< (d*d/12))
                  else bad j)
    (k : ℕ) (hit : ((2^B-1) &&& ((2^B-1) ^^^ bad J)).testBit k = true) :
    Nat.Prime (12*k+1) := by
  rw [Nat.testBit_and,Bool.and_eq_true] at hit
  obtain ⟨le,miss⟩ := hit
  rw [Nat.testBit_xor,le] at miss
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at le
  by_contra np
  have clr := progression_sieve B F f bad start step J k le (by
    right
    refine ⟨np,?_⟩
    have sq := Nat.minFac_sq_le_self (by omega : 0<12*k+1) np
    by_contra! h
    have := Nat.pow_le_pow_left (show J+2 ≤ (12*k+1).minFac by omega) 2
    omega)
  rw [clr] at miss
  contradiction

lemma left_one (k : ℕ) : Nat.shiftLeft 1 k = 2^k := by
  change 1 <<< k = _
  rw [Nat.shiftLeft_eq,one_mul]

lemma bit_cover (B J : ℕ) (size : 12*B+1 < (J+2)^2)
    (F : ℕ) (f : F = Nat.factorial 84)
    (comb : ℕ → ℕ → ℕ) (bad : ℕ → ℕ) (V : ℕ) (us : List ℕ)
    (eq : ∀ d j, comb d j=(2^(d*j)-1)/(2^d-1))
    (start : bad 0 = 1)
    (step : ∀ j, let d := j+2
                 bad (j+1) =
                  if (d*d%12 == 1) && ((d ≤ 84) || (F%d != 0)) then
                    bad j ||| (comb d (B/d+1) <<< (d*d/12))
                  else bad j)
    (unmark : V = (2^B-1) &&& ((2^B-1) ^^^ bad J))
    (pr : ∀ u ∈ us, Nat.Prime (6*u+5))
    (checked : let need := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (B-1)) 1) 1
               Nat.land (List.foldr (fun u mask => Nat.lor (Nat.shiftLeft V u) mask) 0 us) need = need)
    (k : ℕ) (pk : 0 < k) (lt : k < B) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 2*p < 2*(6*k+5)+1 ∧
        Nat.Prime (2*(6*k+5)+1-2*p) := by
  let need := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (B-1)) 1) 1
  let mask := List.foldr (fun u mask => Nat.lor (Nat.shiftLeft V u) mask) 0 us
  have used : Nat.testBit need k = true := by
    unfold need
    rw [left_one]
    change Nat.testBit ((2^(B-1)-1) <<< 1) k = true
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  have both : Nat.testBit (mask &&& need) k = true := by
    change mask &&& need = need at checked
    rwa [checked]
  rw [Nat.testBit_and,Bool.and_eq_true] at both
  obtain ⟨u,pu,le,h⟩ := prime_union k us V pr both.1
  rw [unmark] at h
  refine ⟨6*u+5,pu,by omega,by omega,?_⟩
  rw [show 2*(6*k+5)+1-2*(6*u+5)=12*(k-u)+1 by omega]
  exact affine_prime B J size F f bad start (fun j => by simpa only [eq] using step j) _ h

end Lemoine

namespace Lemoine
open Nat

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 100000 in
theorem finite_certificate (k : ℕ) (pk : 0<k) (hk : k<4000001) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 2*p < 2*(6*k+5)+1 ∧
        Nat.Prime (2*(6*k+5)+1-2*p) := by
  let us : List ℕ := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 21, 22, 24, 27, 28, 29, 31, 32, 37, 38, 39, 41, 42, 43, 44, 46, 48, 51, 52, 57, 58, 59, 63, 64, 66, 69, 71, 73, 74, 76, 77, 79, 81, 83, 84, 86, 92, 93, 94, 98, 99, 102, 106, 107, 108, 109, 112, 116, 119, 123, 126, 128, 134]
  let F : ℕ := 3314240134565353266999387579130131288000666286242049487118846032383059131291716864129885722968716753156177920000000000000000000
  let comb := fun d i => Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul d i)) 1) (Nat.sub (Nat.shiftLeft 1 d) 1)
  let bad := Nat.rec (motive:=fun _ => ℕ) 1
    (fun j old =>
      let d := Nat.add j 2
      if (Nat.mod (Nat.mul d d) 12 == 1) && ((d ≤ 84) || (Nat.mod F d != 0)) then
        Nat.lor old (Nat.shiftLeft (comb d (Nat.add (Nat.div 4000001 d) 1)) (Nat.div (Nat.mul d d) 12))
      else old)
  let M := Nat.sub (Nat.shiftLeft 1 4000001) 1
  let V := Nat.land M (Nat.xor M (bad 6928))
  have eq (d i : ℕ) : comb d i = (2^(d*i)-1)/(2^d-1) := by
    unfold comb
    rw [left_one,left_one]
    rfl
  have mask (b v : ℕ) :
      let m := Nat.sub (Nat.shiftLeft 1 b) 1
      Nat.land m (Nat.xor m v) = (2^b-1) &&& ((2^b-1) ^^^ v) := by
    rw [left_one]
    rfl
  have hf : F = Nat.factorial 84 := by unfold F;decide +kernel
  have primes : ∀ u ∈ us, Nat.Prime (6*u+5) := by unfold us;decide +kernel
  refine bit_cover 4000001 6928 (by decide) F hf comb bad V us eq rfl (fun _ => rfl)
    (mask 4000001 (bad 6928)) primes ?_ k pk hk
  unfold V M bad F comb us
  decide +kernel

end Lemoine

namespace Lemoine
open Finset Nat
open scoped Classical

/- The least factor argument adapts the one in PR 282325 to the cube root. -/
lemma prime_or_two {n x : ℕ} (gt : 1 < x) (le : x ≤ 2*n+1)
    (rough : ∀ p : ℕ, p.Prime → p^3 ≤ 2*n+1 → ¬p ∣ x)
    (np : ¬ x.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ x=a*b := by
  let p := x.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨b,e⟩ := Nat.minFac_dvd x
  change x=p*b at e
  have b2 : 1 < b := by
    by_contra! h
    rcases (show b=0 ∨ b=1 by omega) with z|z
    · simp [z] at e;omega
    · apply np
      rw [e,z,mul_one]
      exact hp
  refine ⟨p,b,hp,?_,e⟩
  by_contra bad
  have ub := Nat.minFac_sq_le_self (show 0<b by omega) bad
  have lb : p ≤ b.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b≠1)).two_le
      ((Nat.minFac_dvd b).trans (show b ∣ x by rw [e];exact dvd_mul_left _ _))
  have small : p^3 ≤ 2*n+1 := by
    apply le_trans _ le
    rw [e,show p^3=p*p^2 by ring]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left lb _).trans ub)
  exact rough p hp small (Nat.minFac_dvd _)

lemma margins (T : Finset ℕ) (g a b : ℕ → Prop) [DecidablePred g]
    (cover : ∀ p ∈ T, ¬g p → a p ∨ b p) (n R : ℕ)
    (h1 : 2*n*(T.filter a).card+R ≤ n*T.card)
    (h2 : 2*n*(T.filter b).card+R ≤ n*T.card) :
    R ≤ n*(T.filter g).card := by
  classical
  have sub : (T.filter fun p => ¬g p) ⊆ T.filter a ∪ T.filter b := by
    intro p hp
    obtain ⟨mem,ng⟩ := mem_filter.mp hp
    rcases cover _ mem ng with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,h⟩)
  have e := Finset.card_filter_add_card_filter_not (s:=T) g
  have cap := (card_le_card sub).trans (Finset.card_union_le _ _)
  linarith only [h1,h2,Nat.mul_le_mul_left n cap,congrArg (n*·) e]

lemma bridge (n R : ℕ) (large : 24000005<n)
    (T : Finset ℕ)
    (ht : T = (Ioc (n/4) (n/2)).filter (fun p =>
      ∀ d : ℕ, d.Prime → d^3 ≤ 2*n+1 → ¬d ∣ p ∧ ¬d ∣ (2*n+1-2*p)))
    (h1 : 2*n*(T.filter (fun p => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ p=a*b)).card+R ≤ n*T.card)
    (h2 : 2*n*(T.filter (fun p => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 2*n+1-2*p=a*b)).card+R ≤ n*T.card) :
    R ≤ n*((range (n+1)).filter fun p => p.Prime ∧ p ≠ 2 ∧ 2*p < 2*n+1 ∧
        Nat.Prime (2*n+1-2*p)).card := by
  let g := fun p : ℕ => p.Prime ∧ Nat.Prime (2*n+1-2*p)
  have cover (p : ℕ) (hp : p ∈ T) (ng : ¬g p) :
      (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ p=a*b) ∨
      (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 2*n+1-2*p=a*b) := by
    rw [ht] at hp
    obtain ⟨m,rough⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp m
    by_cases pr : p.Prime
    · right
      exact prime_or_two (n:=n) (by omega) (by omega) (fun d pd le => (rough d pd le).2)
        (fun q => ng ⟨pr,q⟩)
    · left
      exact prime_or_two (n:=n) (by omega) (by omega) (fun d pd le => (rough d pd le).1) pr
  apply (margins T g _ _ cover n R h1 h2).trans
  refine Nat.mul_le_mul_left _ (card_le_card ?_)
  intro p hp
  obtain ⟨mem,pr,qr⟩ := mem_filter.mp hp
  rw [ht] at mem
  obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp mem).1
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),pr,by omega,by omega,qr⟩

lemma anchor (n : ℕ) (large : 24000005<n) :
    0 < ((Ioc 0 (n/4)).filter (fun p => p.Prime ∧ p%12=5)).card *
        ((Ioc 0 (n/4)).filter (fun p => p.Prime ∧ p%12=1)).card := by
  exact Nat.mul_pos
    (Finset.card_pos.mpr ⟨5, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide,by omega⟩,by decide,by decide⟩⟩)
    (Finset.card_pos.mpr ⟨13,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide,by omega⟩,by decide,by decide⟩⟩)

lemma finite_range (n : ℕ) (ge : 4≤n) (m : n%3=2) (odd : n%2=1) (hi : n≤24000005) :
    1 ≤ ((range (n+1)).filter fun p => p.Prime ∧ p ≠ 2 ∧ 2*p < 2*n+1 ∧
        Nat.Prime (2*n+1-2*p)).card := by
  apply Finset.card_pos.mpr
  by_cases small : n=5
  · subst n
    exact ⟨3,by decide⟩
  let k := n/6
  have eq : n=6*k+5 := by unfold k;omega
  obtain ⟨p,hp,ne,lt,qr⟩ := finite_certificate k (by omega) (by omega)
  rw [eq]
  exact ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,ne,lt,qr⟩⟩

end Lemoine

open Finset Nat
open scoped Classical

/-- Prime excess on the doubled side, after sifting both forms to the cube root. -/
def H1 : Prop := by
  classical
  exact ∀ n : ℕ, 24000005<n → n%3=2 → n%2=1 →
    let T := (Ioc (n/4) (n/2)).filter (fun p =>
      ∀ d : ℕ, d.Prime → d^3 ≤ 2*n+1 → ¬d ∣ p ∧ ¬d ∣ (2*n+1-2*p))
    let S := T.filter (fun p => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ p=a*b)
    let P := (Ioc 0 (n/4)).filter (fun p => p.Prime ∧ p%12=5)
    let Q := (Ioc 0 (n/4)).filter (fun p => p.Prime ∧ p%12=1)
    2*n*S.card+P.card*Q.card ≤ n*T.card

/-- Prime excess on the undoubled side. -/
def H2 : Prop := by
  classical
  exact ∀ n : ℕ, 24000005<n → n%3=2 → n%2=1 →
    let T := (Ioc (n/4) (n/2)).filter (fun p =>
      ∀ d : ℕ, d.Prime → d^3 ≤ 2*n+1 → ¬d ∣ p ∧ ¬d ∣ (2*n+1-2*p))
    let S := T.filter (fun p => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 2*n+1-2*p=a*b)
    let P := (Ioc 0 (n/4)).filter (fun p => p.Prime ∧ p%12=5)
    let Q := (Ioc 0 (n/4)).filter (fun p => p.Prime ∧ p%12=1)
    2*n*S.card+P.card*Q.card ≤ n*T.card

lemma consequence (h1 : H1) (h2 : H2) (n : ℕ) (large : 24000005<n)
    (m : n%3=2) (odd : n%2=1) :
    ((Ioc 0 (n/4)).filter (fun p => p.Prime ∧ p%12=5)).card *
        ((Ioc 0 (n/4)).filter (fun p => p.Prime ∧ p%12=1)).card ≤ n*OeisA103151.a n := by
  exact Lemoine.bridge n _ large _ rfl (h1 n large m odd) (h2 n large m odd)

theorem conditional_abundance (h1 : H1) (h2 : H2) :
    ∃ C M : ℕ, 0<C ∧ ∀ n ≥ M, n%3=2 → n%2=1 →
      n ≤ C*(Nat.log 2 n)^2*OeisA103151.a n := by
  obtain ⟨C,M,pc,h⟩ := Lemoine.scale
  refine ⟨C,max M 24000006,pc,?_⟩
  intro n hn m odd
  exact h n (by omega) _ (consequence h1 h2 n (by omega) m odd)

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n ge m _ odd
  by_cases large : 24000005<n
  · have u := lt_of_lt_of_le (Lemoine.anchor n large) (consequence h1 h2 n large m odd)
    exact Nat.pos_of_mul_pos_left u
  · exact Lemoine.finite_range n ge m odd (by omega)

end OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R3
