import OMAReductions.R_oeis_a245089_R1
import Mathlib

-- Reduction oeis-a245089.R1.H2.R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A245089

namespace OMA.R_oeis_a245089_R1_H2_R1
open Finset OMA.S_oeis_a245089

lemma recurrence (n : ℕ) (x : ℚ) :
    (↑(n+1:ℕ):ℚ) * (Polynomial.bernoulli n).eval x =
      (↑(n+1:ℕ):ℚ) * x^n - ∑ k ∈ range n,
        (↑((n+1).choose k):ℚ) * (Polynomial.bernoulli k).eval x := by
  simpa only [Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_X,nsmul_eq_mul, Polynomial.eval_mul,Polynomial.eval_natCast] using
    congrArg (Polynomial.eval x) (Polynomial.bernoulli_eq_sub_sum n)

/- Directly clear denominators by the triangular recurrence.
This works for arbitrary integral numerators and moduli. -/
set_option maxHeartbeats 1200000 in
lemma clear_difference (n p a b : ℕ) (ha : (p:ℤ) ∣ 3*(a:ℤ)-b) :
    ∃ z : ℤ, ((n+1).factorial:ℚ) * 3^n *
      ((Polynomial.bernoulli n).eval (a:ℚ) - (Polynomial.bernoulli n).eval (b/3:ℚ))
       = p * (z:ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpow : ∃ y : ℤ, (3:ℚ)^n * ((a:ℚ)^n - (b/3:ℚ)^n) = p * (y:ℚ) := by
      obtain ⟨y,hy⟩ := ha.trans (sub_dvd_pow_sub_pow (3*(a:ℤ)) (b:ℤ) n)
      refine ⟨y,?_⟩
      rw [mul_sub,← mul_pow,← mul_pow, mul_div_cancel₀ _ (by norm_num : (3:ℚ) ≠ 0)]
      exact_mod_cast hy
    let x (k : ℕ) := (Polynomial.bernoulli k).eval (a:ℚ)
    let v (k : ℕ) := (Polynomial.bernoulli k).eval (b/3:ℚ)
    have step (k : ℕ) (hk : k ∈ range n) :
        ∃ z : ℤ, (n.factorial:ℚ) * 3^n *
          ((↑((n+1).choose k):ℚ) * x k - (↑((n+1).choose k):ℚ) * v k) = p * (z:ℚ) := by
      have lt := mem_range.mp hk
      obtain ⟨z,hz⟩ := ih k lt
      obtain ⟨j,hj⟩ := Nat.factorial_dvd_factorial (show k+1 ≤ n by omega)
      obtain ⟨l,hl⟩ := pow_dvd_pow 3 lt.le
      refine ⟨↑j * ↑(l:ℕ) * ↑((n+1).choose k) * z, ?_⟩
      have hc : (3:ℚ)^n = (3:ℚ)^k * l := by exact_mod_cast hl
      rw [hj,hc]
      unfold x v
      push_cast
      linear_combination (j:ℚ) * l * ((n+1).choose k) * hz
    choose! z hz using step
    obtain ⟨y,hy⟩ := hpow
    refine ⟨↑n.factorial * ↑(n+1:ℕ) * y - ∑ k ∈ range n, z k, ?_⟩
    have total := sum_congr (rfl : range n = range n) hz
    rw [← mul_sum, ← mul_sum,sum_sub_distrib] at total
    unfold x v at total
    rw [Nat.factorial_succ,Nat.cast_mul]
    have u := recurrence n (a:ℚ)
    have w := recurrence n (b/3:ℚ)
    push_cast at u w ⊢
    linear_combination (n.factorial:ℚ)*3^n * u - (n.factorial:ℚ)*3^n * w +
      (n.factorial:ℚ)*(n+1:ℚ)*hy - total

lemma move_num (p d c : ℕ) (hp : p.Prime) (hd : ¬ p ∣ d)
    (q : ℚ) (z : ℤ) (e : (d:ℚ)*(c-q) = p * (z:ℚ)) :
    (p:ℤ) ∣ q.num ↔ p ∣ c := by
  have eq : (d:ℤ)*c*q.den = d*q.num + p*z*q.den := by
    suffices h : (d:ℚ)*c*q.den = d*(q.num:ℚ) + p*(z:ℚ)*q.den by exact_mod_cast h
    rw [← Rat.mul_den_eq_num q]
    linear_combination (q.den:ℚ) * e
  have pr := Nat.prime_iff_prime_int.mp hp
  have hnd : ¬ (p:ℤ) ∣ d := by exact_mod_cast hd
  have rest : (p:ℤ) ∣ p*z*q.den :=
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  constructor
  · intro num
    have den : ¬ (p:ℤ) ∣ q.den := by
      intro h
      have nd := Int.natCast_dvd.mp num
      have dd := Int.natCast_dvd_natCast.mp h
      exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left nd q.reduced)) dd
    have hc : (p:ℤ) ∣ (d:ℤ)*c*q.den := eq.symm ▸ dvd_add (dvd_mul_of_dvd_right num d) rest
    exact Int.natCast_dvd_natCast.mp ((pr.dvd_mul.mp ((pr.dvd_mul.mp hc).resolve_right den)).resolve_left hnd)
  · intro yes
    have hc : (p:ℤ) ∣ (d:ℤ)*c*q.den :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr yes) _) _
    rw [eq] at hc
    exact (pr.dvd_mul.mp ((Int.dvd_add_left rest).mp hc)).resolve_left hnd

lemma at_third (p a b : ℕ) (hp : p.Prime) (gt : 3 < p) (ha : (p:ℤ) ∣ 3*(a:ℤ)-b) :
    (p:ℤ) ∣ ((Polynomial.bernoulli (p-2)).eval (b/3:ℚ)).num ↔
      p ∣ ∑ k ∈ range a, k^(p-3) := by
  have odd : Odd (p-2) := Nat.odd_iff.mpr (by
    have pp := (hp.mod_two_eq_one_iff_ne_two).mpr (by omega)
    omega)
  have form : (Polynomial.bernoulli (p-2)).eval (a:ℚ) =
      (↑((p-2)*(∑ k ∈ range a, k^(p-3)) : ℕ):ℚ) := by
    have e := Polynomial.bernoulli_succ_eval a (p-3)
    rw [show (p-3).succ = p-2 by omega,bernoulli_eq_zero_of_odd odd (by omega),zero_add] at e
    have s : (↑(p-3:ℕ):ℚ)+1 = ↑(p-2:ℕ) := by exact_mod_cast (show p-3+1=p-2 by omega)
    rw [e,s,Nat.cast_mul,Nat.cast_sum]
    simp only [Nat.cast_pow]
  obtain ⟨z,hz⟩ := clear_difference (p-2) p a b ha
  rw [form] at hz
  have nd : ¬p ∣ (p-2+1).factorial * 3^(p-2) := by
    intro d
    rcases hp.dvd_mul.mp d with d|d
    · have := hp.dvd_factorial.mp d
      omega
    · exact (not_le.mpr gt) (Nat.le_of_dvd (by decide : 0<3) (hp.dvd_of_dvd_pow d))
  have e := move_num p _ ((p-2)*(∑ k ∈ range a, k^(p-3))) hp nd
    ((Polynomial.bernoulli (p-2)).eval (b/3:ℚ)) z
  have notd : ¬p ∣ p-2 := fun d =>
    (not_le.mpr (show p-2 < p by omega)) (Nat.le_of_dvd (by omega) d)
  rw [e (by simpa using hz), hp.dvd_mul, or_iff_right notd]

/-- Reduction to the initial third of a power sum, in both
nonzero residue classes modulo three. -/
lemma bern_iff (p : ℕ) (hp : p.Prime) (gt : 3 < p) :
    (p:ℤ) ∣ (bern p).num ↔ p ∣ ∑ k ∈ range (p/3+1), k^(p-3) := by
  have rem : p%3 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold bern
  by_cases f : p%3 = 2
  · have ha : (p:ℤ) ∣ 3*(↑(p/3+1:ℕ):ℤ)-1 := by
      exact dvd_of_eq (by omega)
    simpa only [Nat.cast_one] using at_third p (p/3+1) 1 hp gt ha
  · have ha : (p:ℤ) ∣ 3*(↑(p/3+1:ℕ):ℤ)-2 := by
      exact dvd_of_eq (by omega)
    have h := at_third p (p/3+1) 2 hp gt ha
    have odd : Odd (p-2) := Nat.odd_iff.mpr (by
      have pp := (hp.mod_two_eq_one_iff_ne_two).mpr (by omega)
      omega)
    rw [show (↑(2:ℕ):ℚ)/3 = 1-1/3 by norm_num,
      Polynomial.bernoulli_eval_one_sub, odd.neg_one_pow,neg_one_mul] at h
    simpa only [Rat.neg_num,dvd_neg] using h

/- Truncate the product after its first correction. Fermat's theorem
turns each reciprocal square into an ordinary nonnegative power. -/
set_option maxHeartbeats 1600000 in
lemma product_expansion (p t : ℕ) (hp : p.Prime) (gt : 3 < p) (ht : t < p) :
    (p:ℤ)^3 ∣ (∏ i ∈ range t, (((i:ℤ)+1)^2 - (p:ℤ)^2)) -
      (t.factorial:ℤ)^2 * (1 - (p:ℤ)^2 * ↑(∑ i ∈ range (t+1), i^(p-3))) := by
  induction t with
  | zero =>
    have ne : p-3 ≠ 0 := by omega
    simp [zero_pow ne]
  | succ t ih =>
    obtain ⟨u,hu⟩ := ih (by omega)
    have cp := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ t+1 from
      fun h => (not_le.mpr ht) (Nat.le_of_dvd (by omega) h))
    have fm := (Nat.ModEq.pow_card_sub_one_eq_one hp cp.symm).symm.dvd
    rw [Nat.cast_pow,Nat.cast_one,show p-1 = 2+(p-3) by omega,pow_add] at fm
    obtain ⟨z,hz⟩ := fm
    refine ⟨u*(((t:ℤ)+1)^2 - (p:ℤ)^2) +
      (t.factorial:ℤ)^2*(z+(p:ℤ)*↑(∑ i ∈ range (t+1), i^(p-3))),?_⟩
    rw [prod_range_succ,Nat.factorial_succ,sum_range_succ (n:=t+1)]
    push_cast at hu hz ⊢
    linear_combination (((t:ℤ)+1)^2 - (p:ℤ)^2) * hu +
      (t.factorial:ℤ)^2*(p:ℤ)^2 * hz

lemma binomial_product (p t : ℕ) (ht : t < p) :
    (∏ i ∈ range t, (((i:ℤ)+1)^2 - (p:ℤ)^2)) =
      (t.factorial:ℤ)^2 * ((-1:ℤ)^t * ↑((p-1).choose t) * ↑((p+t).choose t)) := by
  have ds : ∏ i ∈ range t, (↑(p-1-i:ℕ):ℤ) =
      (t.factorial:ℤ) * ↑((p-1).choose t) := by
    rw [← Nat.cast_prod,← Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  have as' : ∏ i ∈ range t, (↑(p+1+i:ℕ):ℤ) =
      (t.factorial:ℤ) * ↑((p+t).choose t) := by
    rw [← Nat.cast_prod,← Nat.ascFactorial_eq_prod_range,Nat.ascFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  calc
    _ = ∏ i ∈ range t, ((-1:ℤ)*↑(p-1-i:ℕ)*↑(p+1+i:ℕ)) := by
      apply prod_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [Nat.cast_sub (by omega : i ≤ p-1),Nat.cast_sub (by omega : 1 ≤ p)]
      push_cast
      ring
    _ = _ := by rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_range,ds,as']; ring

lemma binom_test (p t : ℕ) (hp : p.Prime) (gt : 3 < p) (ht : t < p) :
    p ∣ (∑ i ∈ range (t+1), i^(p-3)) ↔
      (p:ℤ)^3 ∣ ((-1:ℤ)^t * ↑((p-1).choose t) * ↑((p+t).choose t) - 1) := by
  let B : ℤ := (-1:ℤ)^t * ↑((p-1).choose t) * ↑((p+t).choose t)
  let S : ℕ := ∑ i ∈ range (t+1), i^(p-3)
  have h := product_expansion p t hp gt ht
  rw [binomial_product p t ht,← mul_sub,sub_sub_eq_add_sub,add_sub_right_comm] at h
  have cc : (p^3).Coprime (t.factorial^2) :=
    ((hp.coprime_iff_not_dvd.mpr (fun h => ht.not_ge (hp.dvd_factorial.mp h))).pow_left 3).pow_right 2
  have hd : (p:ℤ)^3 ∣ B - 1 + (p:ℤ)^2 * S := by
    rw [← Nat.cast_pow,Int.natCast_dvd]
    apply cc.dvd_of_dvd_mul_left
    rw [← Nat.cast_pow,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h
    exact h
  change p ∣ S ↔ (p:ℤ)^3 ∣ B - 1
  constructor
  · intro dv
    have hS : (p:ℤ)^3 ∣ (p:ℤ)^2 * S := by
      rw [pow_succ]
      exact mul_dvd_mul_left _ (Int.natCast_dvd_natCast.mpr dv)
    exact (Int.dvd_add_left hS).mp hd
  · intro dv
    have hS := (Int.dvd_add_right dv).mp hd
    rw [pow_succ] at hS
    exact Int.natCast_dvd_natCast.mp (Int.dvd_of_mul_dvd_mul_left (by positivity) hS)

/-- A purely binomial zero test for the balanced residue. -/
theorem criterion (p : ℕ) (hp : p.Prime) (gt : 3 < p) :
    (p:ℤ) ∣ (bern p).num ↔
    (p:ℤ)^3 ∣ ((-1:ℤ)^(p/3) * ↑((p-1).choose (p/3)) * ↑((p+p/3).choose (p/3)) - 1) :=
  (bern_iff p hp gt).trans (binom_test p (p/3) hp gt (by omega))

/-- A certificate evaluates successive blocks independently, reducing
each block modulo M before multiplying the results. -/
lemma blocks (n m M : ℕ) (f : ℕ → ℕ) :
    (((List.range' 0 n).map (fun j =>
      (((List.range' (j*m) m).map f).prod % M))).prod) ≡
      ∏ i ∈ range (n*m), f i [MOD M] := by
  have aux (x y : ℕ) :
      ((List.range' x y).map f).prod = ∏ i ∈ range y, f (x+i) := by
    induction y with
    | zero => simp
    | succ y ih =>
      rw [List.range'_1_concat,List.map_append,List.prod_append,ih,prod_range_succ]
      simp
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [List.range'_1_concat,List.map_append,List.prod_append,Nat.zero_add,
      Nat.succ_mul,prod_range_add]
    refine ih.mul ?_
    rw [List.map_singleton,List.prod_singleton,aux]
    exact Nat.mod_modEq _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
lemma example_mod :
    ((List.range' 0 259).map (fun j =>
      (((List.range' (j*264) 264).map (fun i => (205128-i)*(205130+i))).prod % (205129^3)))).prod
      ≡
    ((List.range' 0 259).map (fun j =>
      (((List.range' (j*264) 264).map (fun i => (i+1)*(i+1))).prod % (205129^3)))).prod
    [MOD 205129^3] := by decide +kernel

lemma from_products (p t : ℕ) (hp : p.Prime) (gt : 3 < p) (ht : t < p)
    (third : p/3 = t) (sign : (-1:ℤ)^t = 1)
    (h : (∏ i ∈ range t, (p-1-i)*(p+1+i)) ≡
      ∏ i ∈ range t, (i+1)*(i+1) [MOD p^3]) : (p:ℤ) ∣ (bern p).num := by
  have cp := ((hp.coprime_iff_not_dvd.mpr
    (fun h => ht.not_ge (hp.dvd_factorial.mp h))).pow_left 3).pow_right 2
  rw [prod_mul_distrib,prod_mul_distrib,← Nat.descFactorial_eq_prod_range,
    ← Nat.ascFactorial_eq_prod_range,← Nat.factorial_eq_prod_range_add_one,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.ascFactorial_eq_factorial_mul_choose,
    mul_mul_mul_comm,← sq] at h
  have h1 : (p-1).choose t * (p+t).choose t ≡ 1 [MOD p^3] := by
    apply Nat.ModEq.cancel_left_of_coprime cp
    rw [mul_one]
    exact h
  have h2 := h1.symm.dvd
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_one] at h2
  apply (criterion p hp gt).mpr
  rw [third,sign,one_mul]
  exact h2

/- Sun's example. The evaluated products have 259 blocks of 264
terms, with no expansion of the degree 205127 polynomial. -/
set_option maxRecDepth 4096 in
theorem sun_example : (205129:ℤ) ∣ (bern 205129).num := by
  have prime : Nat.Prime 205129 := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
    intro m lo hi
    have bound : Nat.sqrt 205129 ≤ 452 := by decide +kernel
    have test : (List.range' 2 451).all (fun i => 205129 % i != 0) = true :=
      by decide +kernel
    have mem : m ∈ List.range' 2 451 := by
      rw [List.mem_range'_1]
      omega
    have ne : 205129 % m ≠ 0 := by simpa using List.all_eq_true.mp test m mem
    exact fun h => ne (Nat.mod_eq_zero_of_dvd h)
  have h := ((blocks 259 264 (205129^3) (fun i => (205128-i)*(205130+i))).symm.trans
    example_mod).trans (blocks 259 264 (205129^3) (fun i => (i+1)*(i+1)))
  exact from_products 205129 68376 prime (by decide) (by decide) (by decide)
    (by decide +kernel) h

/-- Count two neighboring residues together. Here J is always 1
modulo p². The lower bound is required only along a subsequence. -/
def H1 : Prop := ∀ L : ℕ, ∃ N ≥ L,
    let J (p : ℕ) := (-1:ℤ)^(p/3) * ↑((p-1).choose (p/3)) * ↑((p+p/3).choose (p/3))
    let S := ∑ i ∈ range N, {p : ℕ | p.Prime}.indicator (fun j => (1:ℝ)/j) i
    3*S ≤ 2*(((range N).filter (fun p : ℕ => p.Prime ∧ 3 < p ∧
      ((p:ℤ)^3 ∣ J p-1 ∨ (p:ℤ)^3 ∣ J p-1-(p:ℤ)^2))).card:ℝ)

/-- An upper bound on the neighboring, nonzero residue alone. -/
def H2 : Prop := ∃ L : ℕ, ∀ N ≥ L,
    let J (p : ℕ) := (-1:ℤ)^(p/3) * ↑((p-1).choose (p/3)) * ↑((p+p/3).choose (p/3))
    let S := ∑ i ∈ range N, {p : ℕ | p.Prime}.indicator (fun j => (1:ℝ)/j) i
    4*(((range N).filter (fun p : ℕ => p.Prime ∧ 3 < p ∧
      (p:ℤ)^3 ∣ J p-1-(p:ℤ)^2)).card:ℝ) ≤ 5*S

theorem main : H1 → H2 → OMA.R_oeis_a245089_R1.H2 := by
  intro lower upper
  obtain ⟨L,up⟩ := upper
  intro finite
  let f := {p : ℕ | p.Prime}.indicator (fun j => (1:ℝ)/j)
  have nn (i : ℕ) : 0 ≤ f i := by
    simp only [f, Set.indicator_apply]
    split <;> positivity
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le nn (c:=4*(finite.toFinset.card:ℝ))
  intro k
  obtain ⟨N,hN,lo⟩ := lower (max k L)
  have hi := up N (le_trans (le_max_right _ _) hN)
  let J (p : ℕ) := (-1:ℤ)^(p/3) * ↑((p-1).choose (p/3)) * ↑((p+p/3).choose (p/3))
  let A := (range N).filter (fun p : ℕ => p.Prime ∧ 3 < p ∧
      ((p:ℤ)^3 ∣ J p-1 ∨ (p:ℤ)^3 ∣ J p-1-(p:ℤ)^2))
  let B := (range N).filter (fun p : ℕ => p.Prime ∧ 3 < p ∧
      (p:ℤ)^3 ∣ J p-1-(p:ℤ)^2)
  have sub : A ⊆ finite.toFinset ∪ B := by
    intro p hp
    obtain ⟨lt,pr,gt,h⟩ := mem_filter.mp hp
    apply mem_union.mpr
    rcases h with zero|one
    · left
      have ne := (pr.mod_two_eq_one_iff_ne_two).mpr (show p ≠ 2 by omega)
      exact finite.mem_toFinset.mpr ⟨⟨pr,gt,(criterion p pr gt).mpr zero⟩,by omega⟩
    · exact Or.inr (mem_filter.mpr ⟨lt,pr,gt,one⟩)
  have count : (A.card:ℝ) ≤ finite.toFinset.card + (B.card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  change 3*(∑ i ∈ range N, f i) ≤ 2*(A.card:ℝ) at lo
  change 4*(B.card:ℝ) ≤ 5*(∑ i ∈ range N, f i) at hi
  have mono : (∑ i ∈ range k, f i) ≤ ∑ i ∈ range N, f i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => nn i)
  linarith

end OMA.R_oeis_a245089_R1_H2_R1
