import OMAReductions.R_oeis_a223088_R1_H2_R2
import Mathlib

/-!
# Lower-octave visits and the parity of a return
Credit: @Zihanbubu. Source: https://oeis.org/A223088.
An exact coboundary identity converts lower-octave visits to odd iterates.
The contribution of rounding along any injective positive prefix is
bounded by a telescoping product. Only a sign test on returns remains.
The finite-set product argument adapts my earlier A199636 estimate.
Source: https://github.com/lefttosolve2/open-math-agents/pull/402672
-/

namespace OMA.R_oeis_a223088_R1_H2_R2_H1_R1
open OMA.S_oeis_a223088
open Finset

private lemma rise (x : ℕ) (hx : 0 < x) : 0 < f x ∧
    2^(1+x%2) * f x * x ≤ 3*x*(x+1) := by
  have h : 0 < f x ∧ 2^(1+x%2) * f x ≤ 3*(x+1) := by
    unfold f
    split_ifs <;> rcases Nat.mod_two_eq_zero_or_one x with e | e <;> rw [e] <;> norm_num <;> omega
  exact ⟨h.1, (Nat.mul_le_mul_right x h.2).trans_eq (by ring)⟩

private lemma pack (s : Finset ℕ) :
    ∀ m : ℕ, (∀ x ∈ s, m ≤ x) →
    m * (∏ x ∈ s, (x+1)) ≤ (m+s.card) * ∏ x ∈ s, x := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert x s hx ih =>
    intro m hm
    have lo := hm x (mem_insert_self ..)
    have rest := ih (m+1) (by intro y hy; exact lt_of_le_of_lt lo (hx y hy))
    have no : x ∉ s := fun p => lt_irrefl x (hx x p)
    rw [prod_insert no,prod_insert no,card_insert_of_notMem no]
    calc
      _ = (m*(x+1)) * ∏ y ∈ s, (y+1) := by ring
      _ ≤ (x*(m+1)) * ∏ y ∈ s, (y+1) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = x * ((m+1) * ∏ y ∈ s, (y+1)) := by ring
      _ ≤ x * ((m+1+s.card) * ∏ y ∈ s, y) := Nat.mul_le_mul_left _ rest
      _ = _ := by ring

private lemma correction (z : ℕ → ℕ) (hz : ∀ i, 0 < z i)
    (step : ∀ i, z (i+1) = f (z i)) (inj : Function.Injective z) (n : ℕ) :
    2^(n + ∑ i ∈ range n, z i % 2) * z n ≤ 3^n * z 0 * (1+n) := by
  have acc (k : ℕ) :
      2^(k + ∑ i ∈ range k, z i % 2) * z k * (∏ i ∈ range k, z i) ≤
      3^k * z 0 * ∏ i ∈ range k, (z i+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, prod_range_succ, prod_range_succ,
        show k+1+((∑ i ∈ range k, z i%2)+z k%2) =
          (k+∑ i ∈ range k, z i%2)+(1+z k%2) by omega, pow_add, pow_succ (3:ℕ)]
      have bound := (rise _ (hz k)).2
      rw [← step] at bound
      calc
        _ = (2^(k + ∑ i ∈ range k, z i % 2) * (∏ i ∈ range k, z i)) *
            (2^(1+z k%2) * z (k+1) * z k) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left (2^(k + ∑ i ∈ range k, z i % 2) * (∏ i ∈ range k, z i)) bound).trans (by
          calc
            _ = (2^(k + ∑ i ∈ range k, z i % 2) * z k * (∏ i ∈ range k, z i)) *
                (3*(z k+1)) := by ring
            _ ≤ (3^k*z 0*(∏ i ∈ range k, (z i+1))) * (3*(z k+1)) :=
              Nat.mul_le_mul_right _ ih
            _ = _ := by ring)
  have h := pack ((range n).image z) 1 (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hz i)
  rw [card_image_of_injective _ inj, card_range, prod_image inj.injOn, prod_image inj.injOn,
    one_mul] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ i ∈ range n, z i from
    Finset.prod_pos (fun i _ => hz i))
  refine (acc n).trans ?_
  rw [mul_assoc (3^n*z 0)]
  exact Nat.mul_le_mul_left _ h

/-- The octave change accounts exactly for the difference of the two bits. -/
def H1 : Prop := ∀ x : ℕ, 0 < x →
  (if 2*f x < 3*2^(Nat.log 2 (f x)) then 1 else 0) + Nat.log 2 x =
    x%2 + Nat.log 2 (f x)

/-- One-sided test only on finite returns. No visit function or limit. -/
def H2 : Prop := ∀ p : ℕ, 0 < p → f^[p] 82 = 82 →
  2^(p + ∑ i ∈ range p, (f^[i] 82)%2) ≤ 3^p

theorem octave : H1 := by
  intro x hx
  have lo := Nat.pow_log_le_self 2 hx.ne'
  have hi := Nat.lt_pow_succ_log_self (show 1 < (2:ℕ) by decide) x
  rw [pow_succ] at hi
  by_cases even : x % 2 = 0
  · have eq : f x = 3*x/2 := by simp [f,even]
    by_cases large : 2^(Nat.log 2 x+1) ≤ f x
    · have d := Nat.log_eq_of_pow_le_of_lt_pow large
        (show f x < 2^(Nat.log 2 x+1+1) by rw [pow_succ, pow_succ]; omega)
      rw [d,pow_succ]
      split <;> omega
    · have d := Nat.log_eq_of_pow_le_of_lt_pow
        (show 2^(Nat.log 2 x) ≤ f x by omega) (lt_of_not_ge large)
      rw [d]
      split <;> omega
  · have rel : 3*x ≤ 4*f x+1 ∧ 4*f x ≤ 3*x+1 := by unfold f; split_ifs <;> omega
    by_cases large : 2^Nat.log 2 x ≤ f x
    · have d := Nat.log_eq_of_pow_le_of_lt_pow large
        (show f x < 2^(Nat.log 2 x+1) by rw [pow_succ]; omega)
      rw [d]
      split <;> omega
    · obtain ⟨k,hk⟩ : ∃ k, Nat.log 2 x = k+1 := by
        cases h : Nat.log 2 x with
        | zero => rw [h, pow_zero] at large; have := (rise _ hx).1; omega
        | succ k => exact ⟨k,rfl⟩
      rw [hk,pow_succ] at lo large
      have d := Nat.log_eq_of_pow_le_of_lt_pow
        (show 2^k ≤ f x by omega) (show f x < 2^(k+1) by rw [pow_succ]; omega)
      rw [d,hk]
      split <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a223088_R1_H2_R2.H1 := by
  intro oct ret
  let z := fun i : ℕ => f^[i] 82
  let h := fun x : ℕ => if 2*x < 3*2^(Nat.log 2 x) then 1 else 0
  have s (i : ℕ) : z (i+1) = f (z i) := Function.iterate_succ_apply' f i 82
  have pos (i : ℕ) : 0 < z i := by
    induction i with
    | zero => decide
    | succ i ih => rw [s]; exact (rise _ ih).1
  have link (n : ℕ) :
      (∑ j ∈ range n, h (z j)) + h (z n) + Nat.log 2 82 =
        h 82 + (∑ j ∈ range n, z j%2) + Nat.log 2 (z n) := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      have d : h (z (n+1)) + Nat.log 2 (z n) = z n%2+Nat.log 2 (z (n+1)) := by
        rw [s]; exact oct _ (pos n)
      rw [sum_range_succ, sum_range_succ]
      omega
  intro M
  change ∃ n : ℕ, M < n ∧ 2^(n+∑ j ∈ range n, h (z j)) ≤ 4*(n+1)*3^n
  by_cases cycle : ∃ p, 0 < p ∧ z p = 82
  · obtain ⟨p,hp,r⟩ := cycle
    have many (j : ℕ) : z (j*p) = 82 := by
      induction j with
      | zero => simp [z]
      | succ j ih =>
        unfold z at ih r ⊢
        rw [Nat.succ_mul,Function.iterate_add_apply,r,ih]
    let n := (M+1)*p
    have hn : M < n := by unfold n; nlinarith
    have rz : z n = 82 := many _
    have e := link n
    rw [rz] at e
    refine ⟨n,hn,?_⟩
    rw [show (∑ j ∈ range n, h (z j)) = ∑ j ∈ range n, z j%2 by omega]
    exact (ret n (by omega) rz).trans (Nat.le_mul_of_pos_left _ (by positivity))
  push Not at cycle
  have finj : Function.Injective f := by
    let g := fun y : ℕ => if y%3=0 then 2*y/3 else if y%3=1 then (4*y-1)/3 else (4*y+1)/3
    have left : Function.LeftInverse g f := by
      intro x
      unfold g f
      split_ifs <;> omega
    exact left.injective
  have distinct : Function.Injective z := by
    have sep (i j : ℕ) (lt : i < j) (e : z i = z j) : False := by
      apply cycle (j-i) (by omega)
      apply finj.iterate i
      rw [← Function.iterate_add_apply,Nat.add_sub_of_le lt.le]
      exact e.symm
    intro i j e
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (sep i j lt e).elim
    · exact eq
    · exact (sep j i gt e.symm).elim
  let n := M+1
  refine ⟨n, by omega, ?_⟩
  have bound := correction z pos s distinct n
  have l := link n
  have num : h 82 = 1 := by decide
  have L : Nat.log 2 82 = 6 := by decide
  have le : n+(∑ j ∈ range n, h (z j))+6 ≤ n+(∑ j ∈ range n, z j%2)+Nat.log 2 (z n)+1 := by omega
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) le
  rw [pow_add _ _ 6, pow_succ 2 (n+(∑ j ∈ range n, z j%2)+Nat.log 2 (z n)), pow_add _ _ (Nat.log 2 (z n))] at a
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^6 by decide)
  have b := Nat.pow_log_le_self 2 (pos n).ne'
  have c := (Nat.mul_le_mul_left (2^(n+∑ j ∈ range n, z j%2)) b).trans bound
  have e : z 0 = 82 := rfl
  rw [e] at c
  apply a.trans
  apply (Nat.mul_le_mul_right 2 c).trans
  nlinarith [Nat.zero_le (3^n),Nat.zero_le (n*3^n)]

theorem required (assumeVisits : OMA.R_oeis_a223088_R1_H2_R2.H1) : H2 := by
  intro p hp e
  have oct := octave
  let z := fun i : ℕ => f^[i] 82
  let h := fun x : ℕ => if 2*x < 3*2^(Nat.log 2 x) then 1 else 0
  have s (i : ℕ) : z (i+1) = f (z i) := Function.iterate_succ_apply' f i 82
  have pos (i : ℕ) : 0 < z i := by
    induction i with
    | zero => decide
    | succ i ih => rw [s]; exact (rise _ ih).1
  have link (n : ℕ) :
      (∑ j ∈ range n, h (z j)) + h (z n) + Nat.log 2 82 =
        h 82 + (∑ j ∈ range n, z j%2) + Nat.log 2 (z n) := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      have d : h (z (n+1)) + Nat.log 2 (z n) = z n%2+Nat.log 2 (z (n+1)) := by
        rw [s]; exact oct _ (pos n)
      rw [sum_range_succ, sum_range_succ]
      omega
  have per (i : ℕ) : h (z (i+p)) = h (z i) := by
    unfold z
    rw [Function.iterate_add_apply,e]
  have applyP := (OMA.R_oeis_a223088_R1_H2_R2.compare186
    (fun i => h (z i)) p hp per (by intro i; unfold h; split <;> omega)).1 assumeVisits
  have eq := link p
  have zz : z p = 82 := e
  rw [zz] at eq
  change 2^(p+∑ i ∈ range p, h (z i)) ≤ 3^p at applyP
  rw [show (∑ i ∈ range p, h (z i)) = ∑ i ∈ range p, z i % 2 by omega] at applyP
  exact applyP

end OMA.R_oeis_a223088_R1_H2_R2_H1_R1
