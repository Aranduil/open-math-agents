import OMAReductions.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R2
import Mathlib

/-!
# Local divisibility errors in the cube-root sieve

For each prime p, measure the excess of multiples of p among the
integers surviving earlier primes, over the prediction 1/p.
After j exclusions the absolute error is at most 2^j by splitting
off multiples. We pay for the initial primes geometrically and only
need control of positive errors among the remaining primes.
-/

open Finset
open scoped Classical

namespace OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R2_H2_R1

/-- A Mertens product estimate at the explicit cutoff. -/
def H1 : Prop := ∀ x : ℕ, 2^46 < x →
  let P := (range x).filter (fun p => p.Prime ∧ p^3 < x^2)
  9/8 ≤ (Nat.log 2 x : ℝ) * ∏ p ∈ P, (1 - 1/(p:ℝ))

/-- An aggregate upper bound for positive local errors after skipping
the first half-logarithm many primes. Each local term compares the
original interval with its quotient interval using the same exclusions. -/
def H2 : Prop := ∀ x : ℕ, 2^46 < x →
  let P := (range x).filter (fun p => p.Prime ∧ p^3 < x^2)
  let a := x*(x-1)
  let b := x^2-1
  let M := fun (a b : ℕ) (T : Finset ℕ) =>
      (((Ioc a b).filter (fun n => ∀ q ∈ T, ¬ q ∣ n)).card : ℝ)
  (∑ p ∈ P, (let T := P.filter (· < p)
    if T.card < Nat.log 2 x / 2 then (0:ℝ) else max 0 (M (a/p) (b/p) T - M a b T / p)))
    ≤ (x:ℝ) / Nat.log 2 x / 10

variable (M : ℕ → ℕ → Finset ℕ → ℝ)
  (spec : M = fun (a b : ℕ) (T : Finset ℕ) =>
      (((Ioc a b).filter (fun n => ∀ q ∈ T, ¬ q ∣ n)).card : ℝ))

include spec

/-- Removing a prime changes both interval endpoints by floor division. -/
lemma remove_prime (a b p : ℕ) (T : Finset ℕ) (hp : p.Prime) (out : p ∉ T)
    (pr : ∀ q ∈ T, Nat.Prime q) :
    M a b (insert p T) + M (a/p) (b/p) T = M a b T := by
  let S := fun a b => (Ioc a b).filter (fun n => ∀ q ∈ T, ¬ q ∣ n)
  have bij : (S (a/p) (b/p)).card = ((S a b).filter fun n => p ∣ n).card := by
    have equiv (n : ℕ) : n ∈ S (a/p) (b/p) ↔ n*p ∈ S a b := by
      simp only [S,mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul hp.pos,
        Nat.le_div_iff_mul_le hp.pos]
      refine and_congr_right fun _ => forall_congr' fun q => forall_congr' fun hq => ?_
      have ne : ¬q ∣ p := fun d => out ((Nat.prime_dvd_prime_iff_eq (pr q hq) hp).mp d ▸ hq)
      simp [(pr q hq).dvd_mul,ne]
    apply card_bij (fun n _ => n*p)
    · exact fun n hn => mem_filter.mpr ⟨(equiv n).mp hn,dvd_mul_left p n⟩
    · exact fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_right hp.pos eq
    · intro n hn
      obtain ⟨h,d⟩ := mem_filter.mp hn
      obtain ⟨k,rfl⟩ := d
      rw [mul_comm p] at h ⊢
      exact ⟨k,(equiv k).mpr h,rfl⟩
  have rest : (Ioc a b).filter (fun n => ∀ q ∈ insert p T, ¬q ∣ n) =
      (S a b).filter fun n => ¬p ∣ n := by
    ext n
    simp [S,and_comm,and_left_comm,and_assoc]
  rw [spec]
  dsimp only
  rw [rest,bij,add_comm,← Nat.cast_add,card_filter_add_card_filter_not]

/-- The loss from one further prime after j earlier exclusions is at most
2^j in absolute value, independently of the position of the interval. -/
lemma local_bound (a b p : ℕ) (T : Finset ℕ) (hab : a ≤ b)
    (hp : p.Prime) (out : p ∉ T) (pr : ∀ q ∈ T, Nat.Prime q) :
    |M (a/p) (b/p) T - M a b T / p| ≤ 2^T.card := by
  induction T using Finset.induction_on generalizing a b with
  | empty =>
    have err (n : ℕ) : 0 ≤ (n:ℝ)/p - ↑(n/p) ∧ (n:ℝ)/p - ↑(n/p) ≤ 1 := by
      refine ⟨sub_nonneg.mpr Nat.cast_div_le, sub_le_iff_le_add.mpr ?_⟩
      apply (div_le_iff₀ (Nat.cast_pos.mpr hp.pos : (0:ℝ)<p)).mpr
      rw [add_mul,one_mul,add_comm]
      exact_mod_cast (Nat.lt_div_mul_add (a:=n) hp.pos).le
    rw [spec]
    simp only [notMem_empty,IsEmpty.forall_iff,implies_true,filter_true,Nat.card_Ioc,
      Nat.cast_sub (Nat.div_le_div_right hab),Nat.cast_sub hab,card_empty,pow_zero,sub_div]
    exact abs_sub_le_iff.mpr ⟨by linarith [err a,err b],by linarith [err a,err b]⟩
  | @insert q T hq ih =>
    have qt : q.Prime := pr _ (mem_insert_self _ _)
    have pri : ∀ r ∈ T, Nat.Prime r := fun r h => pr r (mem_insert_of_mem h)
    have pt : p ∉ T := fun h => out (mem_insert_of_mem h)
    have h := ih a b hab pt pri
    have g := ih (a/q) (b/q) (Nat.div_le_div_right hab) pt pri
    have st := remove_prime M spec a b q T qt hq pri
    have sp := remove_prime M spec (a/p) (b/p) q T qt hq pri
    have divs (n : ℕ) : n / p / q = n / q / p := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm p q]
    rw [divs a,divs b] at sp
    rw [eq_sub_of_add_eq st,eq_sub_of_add_eq sp,card_insert_of_notMem hq,pow_succ,
      sub_div,sub_sub_sub_comm,mul_two]
    exact (abs_sub _ _).trans (add_le_add h g)

/-- A finite lower sieve. At most 2^k−1 is lost on the first k primes.
Only excesses of multiples on the remaining levels can hurt the bound. -/
theorem sieve (a b k : ℕ) (P : Finset ℕ) (hab : a ≤ b) (pr : ∀ p ∈ P, Nat.Prime p) :
    (↑(b-a) : ℝ) * (∏ p ∈ P, (1 - 1/(p:ℝ))) ≤
      M a b P + (2^min P.card k - 1) +
        ∑ p ∈ P, (let T := P.filter (· < p)
          if T.card < k then (0:ℝ) else max 0 (M (a/p) (b/p) T - M a b T / p)) := by
  let E := fun (p : ℕ) (T : Finset ℕ) =>
    if T.card < k then (0:ℝ) else max 0 (M (a/p) (b/p) T - M a b T / p)
  induction P using Finset.induction_on_max with
  | empty => simp [spec]
  | insert p T ht ih =>
    have hp := pr _ (mem_insert_self p T)
    have out : p ∉ T := fun h => (ht p h).false
    have pri : ∀ q ∈ T, Nat.Prime q := fun q h => pr q (mem_insert_of_mem h)
    let W := ∑ q ∈ T, E q (T.filter (· < q))
    have hw : 0 ≤ W := sum_nonneg fun q _ => by unfold E; split <;> simp
    have fac : 0 ≤ 1 - 1/(p:ℝ) := sub_nonneg.mpr (by
      have h : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
      exact one_div_le_one_div_of_le (by norm_num) h |>.trans (by norm_num))
    have hn : 0 ≤ (2:ℝ)^min T.card k - 1 + W :=
      add_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hw
    have err := remove_prime M spec a b p T hp out pri
    have ss : (∑ q ∈ insert p T, E q ((insert p T).filter (· < q))) = E p T + W := by
      rw [sum_insert out,filter_insert,if_neg (lt_irrefl p),filter_true_of_mem ht]
      congr 1
      refine sum_congr rfl ?_
      intro q hq
      rw [filter_insert,if_neg (not_lt.mpr (ht q hq).le)]
    change _ ≤ M a b (insert p T) + _ + ∑ q ∈ insert p T, E q ((insert p T).filter (· < q))
    rw [ss,card_insert_of_notMem out,prod_insert out,mul_left_comm,mul_comm (1 - _)]
    have main := mul_le_mul_of_nonneg_right (ih pri) fac
    have save := mul_nonneg hn (show (0:ℝ) ≤ 1 / p by positivity)
    have step : M (a/p) (b/p) T - M a b T / p ≤
        (2:ℝ)^min (T.card+1) k - 2^min T.card k + E p T := by
      by_cases small : T.card < k
      · rw [min_eq_left small,min_eq_left small.le,pow_succ]
        simp only [E,if_pos small]
        linarith only [(le_abs_self _).trans (local_bound M spec a b p T hab hp out pri)]
      · rw [min_eq_right (by omega),min_eq_right (by omega)]
        simp [E,small]
    change _ ≤ (M a b T + (2^min T.card k - 1) + W) * (1 - 1/(p:ℝ)) at main
    simp only [div_eq_mul_inv] at step save main ⊢
    linarith only [main,save,step,err]

omit spec

lemma early_cost (L : ℕ) (h : 46 ≤ L) : 80 * L ≤ 2^(L-L/2) := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases hl : L < 48
    · interval_cases L <;> norm_num
    have prev := ih (L-2) (by omega) (by omega)
    rw [show L-L/2 = (L-2-(L-2)/2)+1 by omega,pow_succ]
    omega

lemma rough (x : ℕ) (hx : 2 ≤ x) (P : Finset ℕ)
    (hP : P = (range x).filter (fun p => p.Prime ∧ p^3 < x^2)) :
    ((Ioc (x*(x-1)) (x^2-1)).filter fun n =>
      ∀ q ∈ P, ¬ q ∣ n) =
    ((Ioo (x*(x-1)) (x^2)).filter fun n => x^2 ≤ n.minFac^3) := by
  have lo : x ≤ x*(x-1) := by simpa using Nat.mul_le_mul_left x (show 1 ≤ x-1 by omega)
  have pos : 0 < x^2 := by positivity
  ext n
  rw [mem_filter,mem_filter,mem_Ioc,mem_Ioo,hP]
  constructor
  · rintro ⟨⟨a,b⟩,good⟩
    refine ⟨⟨a,by omega⟩,le_of_not_gt ?_⟩
    intro bad
    have lt : n.minFac < x := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
      (bad.trans_le (Nat.pow_le_pow_right (by omega) (by decide)))
    exact good _ (mem_filter.mpr ⟨mem_range.mpr lt,Nat.minFac_prime (by omega),bad⟩)
      (Nat.minFac_dvd n)
  · rintro ⟨⟨a,b⟩,good⟩
    refine ⟨⟨a,by omega⟩,?_⟩
    intro q hq d
    obtain ⟨_,prime,small⟩ := mem_filter.mp hq
    exact small.not_ge (good.trans (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd prime.two_le d) _))

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R2.H2 := by
  intro prod loss x hx
  let L := Nat.log 2 x
  let k := L/2
  let P := (range x).filter (fun p => p.Prime ∧ p^3 < x^2)
  let a := x*(x-1)
  let b := x^2-1
  let M := fun (a b : ℕ) (T : Finset ℕ) =>
      (((Ioc a b).filter (fun n => ∀ q ∈ T, ¬ q ∣ n)).card : ℝ)
  have xl : 90 < x := by omega
  have hl : 46 ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : x ≠ 0)).mpr hx.le
  have lpos : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hlen : a + (x-1) = b := by
    unfold a b
    rw [Nat.mul_sub_left_distrib,mul_one,pow_two]
    have : x ≤ x*x := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have pr : ∀ p ∈ P, Nat.Prime p := fun p h => (mem_filter.mp h).2.1
  have h := (sieve M rfl a b k P (by omega) pr).trans
    (add_le_add (le_refl _) (loss x hx))
  rw [show b-a=x-1 by omega,Nat.cast_sub (by omega : 1 ≤ x),Nat.cast_one] at h
  have cost : (2:ℝ)^min P.card k * (80 * L) ≤ x := by
    have cheap : 2^min P.card k * (80 * L) ≤ x := by
      calc
        _ ≤ 2^k * 2^(L-L/2) := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide) (min_le_right _ _)) (early_cost L hl)
        _ = 2^L := by rw [← pow_add,show k+(L-L/2) = L by unfold k; omega]
        _ ≤ x := Nat.pow_log_le_self _ (by omega)
    exact_mod_cast cheap
  let V := ∏ p ∈ P, (1 - 1/(p:ℝ))
  have hv : 9/8 ≤ L * V := prod x hx
  have low := mul_le_mul_of_nonneg_left hv
    (sub_nonneg.mpr (show (1:ℝ) ≤ x by exact_mod_cast (show 1 ≤ x by omega)))
  have x90 : (90:ℝ) < x := by exact_mod_cast xl
  change ((x:ℝ)-1)*V ≤ M a b P + (2^min P.card k - 1) + (x:ℝ)/L/10 at h
  have claim : (x:ℝ)/L < M a b P := by
    apply (div_lt_iff₀ lpos).mpr
    have h' := mul_le_mul_of_nonneg_right h lpos.le
    rw [add_mul,div_right_comm (x:ℝ) (L:ℝ) 10,div_mul_cancel₀ _ lpos.ne'] at h'
    linarith only [cost,low,h',x90,lpos]
  have final : (↑(x/L) : ℝ) < M a b P := Nat.cast_div_le.trans_lt claim
  unfold M a b at final
  rw [rough x (by omega) P rfl] at final
  exact_mod_cast final

end OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R2_H2_R1
