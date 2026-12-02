import OMAStatements.S_oeis_a371916

namespace OMA.DecimalTetranacciMild
open OMA.S_oeis_a371916

private lemma compressed_positive {s : ℕ} (hs : 0<s) : 0<zeroless s := by
  let ds := Nat.digits 10 s
  have hne : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have last : ds.getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 (by omega)
  have mem : ds.getLast hne ∈ ds.filter (· ≠ 0) := by
    simp [ds.getLast_mem hne,last]
  by_contra! h
  have hz : zeroless s=0 := by omega
  exact last (Nat.digits_zero_of_eq_zero (by decide : (10:ℕ)≠0) hz _ mem)

private lemma term_pos (n : ℕ) : 0<a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => decide
    | m+4 =>
      apply compressed_positive
      have := ih m (by omega)
      omega

private def raw (n : ℕ) := a n+a (n+1)+a (n+2)+a (n+3)

private lemma retained {s : ℕ} (h : 0 ∉ Nat.digits 10 s) : zeroless s = s := by
  unfold zeroless
  rw [show (Nat.digits 10 s).filter (· ≠ 0) = Nat.digits 10 s from
    List.filter_eq_self.mpr fun d hd => by
      have e : d≠0 := by rintro rfl;exact h hd
      simp [e], Nat.ofDigits_digits]

/-- Removing k zero digits reduces a natural number by at most a factor of 10^k. -/
theorem decimal_loss (xs : List ℕ) :
    Nat.ofDigits 10 xs ≤ 10^(xs.count 0) * Nat.ofDigits 10 (xs.filter (·≠0)) := by
  induction xs with
  | nil => simp
  | cons d t ih =>
    by_cases h : d=0
    · subst d
      have e : (0::t).filter (· ≠ 0) = t.filter (· ≠ 0) := by simp
      rw [e,List.count_cons_self,Nat.ofDigits_cons,pow_succ]
      nlinarith only [ih]
    · have e : (d::t).filter (· ≠ 0) = d::t.filter (· ≠ 0) := by simp [h]
      have c : (d::t).count 0 = t.count 0 := by simp [h]
      rw [e,c,Nat.ofDigits_cons,Nat.ofDigits_cons]
      have hp : 0 < (10:ℕ)^(t.count 0) := by positivity
      have hd := Nat.mul_le_mul_right d (show 1≤(10:ℕ)^(t.count 0) by omega)
      nlinarith only [ih,hd]

private lemma rec_eq (n : ℕ) : a (n+4)=zeroless (raw n) := rfl
private lemma clean_eq (n : ℕ) (h : 0 ∉ Nat.digits 10 (raw n)) : a (n+4)=raw n := by
  rw [rec_eq,retained h]

private lemma clean_increases (n : ℕ) (h : 0 ∉ Nat.digits 10 (raw n)) : raw n < raw (n+1) := by
  have eq := clean_eq n h
  have hp := term_pos (n+1)
  unfold raw at eq ⊢
  simp only [Nat.add_assoc,Nat.reduceAdd] at eq ⊢
  omega

/-- After five clean additions, a sum containing at most one zero strictly raises the
    raw height. The conclusion persists up to and including the next erasing sum. -/
theorem growth_after_five (n j : ℕ) (hj : 0 < j)
    (clean : ∀ i : ℕ, i < 5 → 0 ∉ Nat.digits 10 (raw (n+i)))
    (mild : (Nat.digits 10 (raw (n+5))).count 0 ≤ 1)
    (interior : ∀ i : ℕ, 0 < i → i < j → 0 ∉ Nat.digits 10 (raw (n+5+i))) :
    raw (n+5) < raw (n+5+j) := by
  have eq (i : ℕ) (h : i < 5) := clean_eq (n+i) (clean i h)
  have e0 := eq 0 (by decide)
  have e1 := eq 1 (by decide)
  have e2 := eq 2 (by decide)
  have e3 := eq 3 (by decide)
  have e4 := eq 4 (by decide)
  have ratio : 10*a (n+5) < raw (n+5) := by
    have hp := term_pos n
    unfold raw at e0 e1 e2 e3 e4 ⊢
    simp only [Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] at e0 e1 e2 e3 e4 ⊢
    omega
  have bound : raw (n+5) ≤ 10*a (n+5+4) := by
    rw [rec_eq]
    have h := decimal_loss (Nat.digits 10 (raw (n+5)))
    have pow_bound : 10^((Nat.digits 10 (raw (n+5))).count 0) ≤ (10:ℕ) :=
      (Nat.pow_le_pow_right (by decide) mild).trans_eq (by simp)
    exact (by simpa only [Nat.ofDigits_digits,zeroless] using h : raw (n+5) ≤
      10^((Nat.digits 10 (raw (n+5))).count 0)*zeroless (raw (n+5))).trans
      (Nat.mul_le_mul_right _ pow_bound)
  have first : raw (n+5) < raw (n+5+1) := by
    have improved : a (n+5) < a (n+5+4) := by omega
    unfold raw
    simp only [Nat.add_assoc,Nat.reduceAdd] at improved ⊢
    omega
  have step (i : ℕ) (hi : 0 < i) (hj' : i < j) : raw (n+5+i) < raw (n+5+(i+1)) := by
    simpa only [Nat.add_assoc] using clean_increases _ (interior i hi hj')
  have mono (i : ℕ) : i < j → raw (n+5+1) ≤ raw (n+5+(i+1)) := by
    induction i with
    | zero => intro;exact le_rfl
    | succ i ih =>
      intro xi
      exact (ih (by omega)).trans (step (i+1) (by omega) xi).le
  simpa only [show j-1+1=j by omega] using first.trans_le (mono (j-1) (by omega))
end OMA.DecimalTetranacciMild
