import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2_H3_R1

/-!
# An exponential weight bound independent of row length

The prefix divisibilities give integer carries. H1 quantitatively bounds
their size after a finite difference. The lcm estimate below uses
Kummer's count of carries and binomial symmetry to bound each step.
The resulting restriction in H2 leaves only finitely many weights and
rows for each exponent. The argument uses the adjacent-row test of the
parent reductions, building on work by o4, xg7, xg15 and gp3.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2_H3_R1_H4_R1
open Finset

/-- A finite difference estimate for integer carries in base B. -/
def H1 : Prop :=
  ∀ B r l t : ℕ, 0 < l → 0 < t → l*t < r → r ≤ l*(t+1) → (l+1)^l < B →
    (∀ x : ℕ, x ≤ r → (B:ℤ)^(x+1) ∣
      ∑ i ∈ range (x+1), (B:ℤ)^i * (((r+1).choose i:ℤ)^l - (r.choose i:ℤ)^l)) →
    (B-(l+1)^l)*B^t ≤ (r+t).lcmUpto^l * (l+1)^l

/-- Remaining regular window with an explicit upper bound on the weight. -/
def H2 : Prop :=
  let D (a l k : ℕ) := ∑ i ∈ range (k+1), (k.choose i*a^i)^l
  ∀ a l r : ℕ, 1003 ≤ a → Odd a → 8 ≤ l → a < 2^(2*l+3) →
    l < 128*a → a ≤ r → r+1 < 128*(a+1)^4*l^4 → a^l ∣ (r+1)^l-r^l →
    ¬ D a l r ≡ D a l (r+1) [MOD a^(l*(r+1))]

lemma prefix_sum {a x r l : ℕ} (hx : x ≤ r) (hl : 0 < l)
    (e : (∑ i ∈ range (r+1), (r.choose i*a^i)^l) ≡
        (∑ i ∈ range (r+1+1), ((r+1).choose i*a^i)^l) [MOD a^(l*(r+1))]) :
    ((a:ℤ)^l)^(x+1) ∣ ∑ i ∈ range (x+1), ((a:ℤ)^l)^i * (((r+1).choose i:ℤ)^l - (r.choose i:ℤ)^l) := by
  have he := Nat.modEq_iff_dvd.mp e
  have ex : (∑ i ∈ range (r+1), (r.choose i*a^i)^l) =
      ∑ i ∈ range (r+1+1), (r.choose i*a^i)^l := by
    rw [sum_range_succ _ (r+1)]; simp [hl.ne']
  rw [ex] at he
  push_cast at he
  have eq : (∑ i ∈ range (r+1+1), ((a:ℤ)^l)^i * (((r+1).choose i:ℤ)^l - (r.choose i:ℤ)^l)) =
      (∑ i ∈ range (r+1+1), (((r+1).choose i:ℤ)*(a:ℤ)^i)^l) -
      (∑ i ∈ range (r+1+1), ((r.choose i:ℤ)*(a:ℤ)^i)^l) := by
    rw [←sum_sub_distrib]; apply sum_congr rfl
    intro i _; rw [mul_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm l i]; ring
  have hd : ((a:ℤ)^l)^(x+1) ∣ ∑ i ∈ range (r+1+1), ((a:ℤ)^l)^i * (((r+1).choose i:ℤ)^l - (r.choose i:ℤ)^l) := by
    rw [eq]; rw [pow_mul] at he
    exact (pow_dvd_pow _ (by omega : x+1 ≤ r+1)).trans he
  rw [show r+1+1=x+1+(r+1-x) by omega, sum_range_add] at hd
  have tail : ((a:ℤ)^l)^(x+1) ∣ ∑ i ∈ range (r+1-x),
      ((a:ℤ)^l)^(x+1+i)*(((r+1).choose (x+1+i):ℤ)^l - (r.choose (x+1+i):ℤ)^l) :=
    dvd_sum (fun i _ => dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  exact (dvd_add_left tail).mp hd

lemma lcm_step (n h : ℕ) (he : h ≤ n) (hh : n ≤ 2*h) :
    n.lcmUpto ∣ h.lcmUpto * n.choose h := by
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero he))]
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero he),
    Finsupp.add_apply,Nat.factorization_lcmUpto _ hp,Nat.factorization_lcmUpto _ hp,
    Nat.factorization_choose hp he (Nat.lt_succ_self _)]
  have aux : Ico (p.log h+1) (p.log n+1) ⊆
      {i ∈ Ico 1 (p.log n+1) | p^i ≤ h%p^i + (n-h)%p^i} := by
    intro i hi
    obtain ⟨lo,up⟩ := mem_Ico.mp hi
    have hi' : h < p^i := by
      by_cases hz : h = 0
      · rw [hz]; exact pow_pos hp.pos _
      exact (Nat.log_lt_iff_lt_pow hp.one_lt hz).mp lo
    have hpow : p^i ≤ n := by
      by_cases hn : n=0
      · simp [hn] at up; omega
      exact le_of_not_gt (fun hv => by have := Nat.log_lt_of_lt_pow hn hv; omega)
    rw [mem_filter,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt (show n-h < p^i by omega)]
    exact ⟨mem_Ico.mpr ⟨by omega,up⟩,by omega⟩
  have bd := card_le_card aux
  rw [Nat.card_Ico] at bd
  simp only [Nat.succ_eq_add_one]
  omega

lemma half_choose (n k : ℕ) : (n+1).choose k ≤ 2^n := by
  induction n generalizing k with
  | zero =>
    rcases k with _|_|k
    · simp
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k+2)]; omega
  | succ n ih =>
    cases k with
    | zero => rw [Nat.choose_zero_right]; exact Nat.one_le_pow _ _ (by decide)
    | succ k =>
      rw [Nat.choose_succ_succ,pow_succ]
      simp only [Nat.succ_eq_add_one]
      have := ih k; have := ih (k+1); omega

lemma lcm_size (n : ℕ) : n.lcmUpto ≤ 2^(2*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n ≤ 1
    · interval_cases n <;> simp [Nat.lcmUpto]
    let h := (n+1)/2
    have ht : h < n := by unfold h; omega
    have hh : n ≤ 2*h := by unfold h; omega
    have bd := Nat.le_of_dvd (mul_pos (Nat.lcmUpto_pos h) (Nat.choose_pos ht.le)) (lcm_step n h ht.le hh)
    have hc : n.choose h ≤ 2^(n-1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using half_choose (n-1) h
    apply bd.trans
    apply (Nat.mul_le_mul (ih h ht) hc).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold h; omega)

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2_H3_R1.H4 := by
  intro carry remaining a l r ha0 ho hl0 lim hr hu0 hd e
  apply remaining a l r ha0 ho hl0 _ lim hr hu0 hd e
  have hl : 2 ≤ l := by omega
  by_contra! h
  have hl' : 0 < l := by omega
  have h1 : l+1 ≤ 2^l := Nat.lt_two_pow_self
  have ha : (l+1)^2 ≤ a := by
    apply le_trans (Nat.pow_le_pow_left h1 2)
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : l*2 ≤ 2*l+3)).trans h
  have hr' : 1 ≤ r := by nlinarith
  let t := (r-1)/l
  have ht : l*t < r := by
    have := Nat.mul_div_le (r-1) l
    unfold t; omega
  have hu : r ≤ l*(t+1) := by
    have hh := (Nat.div_lt_iff_lt_mul hl').mp (by exact Nat.lt_succ_self t : (r-1)/l < t+1)
    rw [mul_comm] at hh
    omega
  have ht' : l ≤ t := (Nat.le_div_iff_mul_le hl').mpr (by
    rw [Nat.le_sub_iff_add_le hr']; nlinarith)
  have ha' : 2*(l+1) ≤ a := by nlinarith
  have half : 2*(l+1)^l ≤ a^l := by
    have b := Nat.pow_le_pow_left ha' l
    rw [mul_pow] at b
    exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2^l)).trans b
  have obs := carry (a^l) r l t hl' (by omega) ht hu
    (Nat.pow_lt_pow_left (by omega : l+1 < a) hl'.ne') (by
      intro x hx
      rw [Nat.cast_pow]
      exact prefix_sum hx hl' e)
  have en : 1 + (2*(r+t)*l + l*l) < (2*l+3)*(l*(t+1)) := by
    nlinarith [Nat.mul_le_mul_left l hu, Nat.mul_le_mul_left l ht']
  have fin : a^(l*(t+1)) ≤ 2^(1 + (2*(r+t)*l + l*l)) := by
    calc
      _ = a^l * (a^l)^t := by rw [pow_mul,pow_succ,mul_comm]
      _ ≤ 2*(a^l-(l+1)^l) * (a^l)^t := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2*((r+t).lcmUpto^l * (l+1)^l) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ obs
      _ ≤ 2*((2^(2*(r+t)))^l * (2^l)^l) := by
        gcongr
        exact lcm_size _
      _ = _ := by rw [←pow_mul,←pow_mul,pow_add 2 1, pow_one,←pow_add]
  have bot := Nat.pow_le_pow_left h (l*(t+1))
  rw [←pow_mul] at bot
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) en).not_ge (bot.trans fin)

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2_H3_R1_H4_R1
