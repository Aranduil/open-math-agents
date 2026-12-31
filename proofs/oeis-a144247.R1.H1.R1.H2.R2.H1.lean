import OMAReductions.R_oeis_a144247_R1_H1_R1_H2_R2

namespace A144247LeadingDigit

private def val (k : ℕ) : ℕ := 11^k-10

private theorem value_large {k : ℕ} (hk : 2 ≤ k) : 111 ≤ val k := by
  have h : 11^2 ≤ (11 : ℕ)^k := Nat.pow_le_pow_right (by decide) hk
  norm_num at h
  unfold val
  omega

private theorem value_last {k : ℕ} (hk : 2 ≤ k) : val k%10=1 := by
  have hpow : (11 : ℕ)^k ≡ 1 [MOD 10] := by
    simpa using (by decide : 11 ≡ 1 [MOD 10]).pow k
  have hb : 10 ≤ (11 : ℕ)^k := by
    have := value_large hk
    unfold val at this
    omega
  have h := congrArg (fun t : ℕ => t%10) (Nat.sub_add_cancel hb)
  change ((11^k-10)+10)%10 = 11^k%10 at h
  change (11 : ℕ)^k %10=1%10 at hpow
  rw [hpow] at h
  simpa [val] using h

private theorem palindrome_upper {N : ℕ} (hN : N ≠ 0) (hunit : N%10=1)
    (hpal : (Nat.digits 10 N).reverse=Nat.digits 10 N) :
    N < 2*10^(Nat.log 10 N) := by
  let ds := Nat.digits 10 N
  let e := Nat.log 10 N
  have hn : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hN
  have hhead : ds.head? = some 1 := by
    dsimp [ds]
    rw [Nat.digits_eq_cons_digits_div (by decide) hN,hunit]
    rfl
  have hlast? : ds.getLast? = some 1 := by
    rw [List.getLast?_eq_head?_reverse,show ds.reverse=ds from hpal,hhead]
  have hlast : ds.getLast hn = 1 := by
    simpa only [List.getLast?_eq_some_getLast hn, Option.some.injEq] using hlast?
  have hsplit : ds.dropLast ++ [1] = ds := by
    rw [← hlast]
    exact List.dropLast_append_getLast hn
  have hlen : ds.length = e+1 := Nat.length_digits _ _ (by decide) hN
  have hdlen : ds.dropLast.length = e := by rw [List.length_dropLast,hlen]; omega
  have hd : Nat.ofDigits 10 ds.dropLast < 10^e := by
    rw [← hdlen]
    exact Nat.ofDigits_lt_base_pow_length (by decide)
      (fun a ha => Nat.digits_lt_base (by decide) (List.mem_of_mem_dropLast ha))
  have hdecomp : N = Nat.ofDigits 10 ds.dropLast+10^e := by
    have h := Nat.ofDigits_digits 10 N
    change Nat.ofDigits 10 ds = N at h
    rw [← hsplit,Nat.ofDigits_append,Nat.ofDigits_singleton,mul_one,hdlen] at h
    exact h.symm
  change N < 2*10^e
  rw [hdecomp]
  omega

private theorem twelve_step {k : ℕ} (hk : 2 ≤ k)
    (hpal : (Nat.digits 10 (val k)).reverse = Nat.digits 10 (val k)) :
    (Nat.digits 10 (val (k+12))).reverse ≠ Nat.digits 10 (val (k+12)) := by
  let e := Nat.log 10 (val k)
  let C := (11 : ℕ)^12
  have hpos : val k ≠ 0 := by have := value_large hk; omega
  have hupper : val k < 2*10^e := palindrome_upper hpos (value_last hk) hpal
  have hlower : 10^e ≤ val k := Nat.pow_log_le_self _ hpos
  have hten : 10 ≤ 10^e := by
    have hm : 10^1 ≤ val k := by have := value_large hk; omega
    exact Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (Nat.le_log_of_pow_le (by decide) hm)
  have heq : val (k+12)+10 = (val k+10)*C := by
    have ha : 10 ≤ (11 : ℕ)^k := by have := value_large hk; unfold val at this; omega
    have hb : 10 ≤ (11 : ℕ)^(k+12) := by
      have h := Nat.pow_le_pow_right (show 0 < (11 : ℕ) by decide) (show k ≤ k+12 by omega)
      exact ha.trans h
    change (11^(k+12)-10)+10 = ((11^k-10)+10)*11^12
    rw [Nat.sub_add_cancel hb,Nat.sub_add_cancel ha,pow_add]
  have hU : val (k+12) < 10^(e+12+1) := by
    have h1 : val k+10 ≤ 3*10^e := by omega
    have h2 := Nat.mul_le_mul_right C h1
    have h3 := Nat.mul_lt_mul_of_pos_left (show 3*C < (10 : ℕ)^13 by decide)
      (show 0 < (10 : ℕ)^e by positivity)
    have hf : 3*10^e*C = 10^e*(3*C) := by ring
    rw [hf] at h2
    calc
      val (k+12) < val (k+12)+10 := by omega
      _ = (val k+10)*C := heq
      _ ≤ 10^e*(3*C) := h2
      _ < 10^(e+12+1) := by
        rw [show e+12+1=e+13 by omega,pow_add]
        exact h3
  have hL : 2*10^(e+12) ≤ val (k+12) := by
    have h1 := Nat.mul_le_mul_right C hlower
    have h2 := Nat.mul_le_mul_left ((10 : ℕ)^e) (show 2*10^12 ≤ C by decide)
    have h3 : val k*C ≤ val (k+12) := by
      have hcancel : val k*C+10 ≤ val (k+12)+10 := by
        rw [heq,Nat.add_mul]
        have hC : 10 ≤ 10*C := by decide
        exact Nat.add_le_add_left hC _
      exact Nat.le_of_add_le_add_right hcancel
    have hf : 2*10^(e+12) = 10^e*(2*10^12) := by rw [pow_add]; ring
    rw [hf]
    exact h2.trans (h1.trans h3)
  have hlog : Nat.log 10 (val (k+12)) = e+12 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow _ hU
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hL
  have hbig := value_large (show 2 ≤ k+12 by omega)
  intro h
  have h' := palindrome_upper (show val (k+12) ≠ 0 by omega)
    (value_last (show 2 ≤ k+12 by omega)) h
  rw [hlog] at h'
  exact (not_lt_of_ge hL) h'

theorem solution : OMA.R_oeis_a144247_R1_H1_R1_H2_R2.H1 := by
  constructor
  · intro k hk h
    change 2*10^(Nat.log 10 (val k)) ≤ val k at h
    intro hp
    have hh := palindrome_upper (show val k ≠ 0 by have := value_large hk; omega)
      (value_last hk) hp
    omega
  · exact fun _ hk hp => twelve_step hk hp

end A144247LeadingDigit

theorem OMA.solution : OMA.R_oeis_a144247_R1_H1_R1_H2_R2.H1 :=
  A144247LeadingDigit.solution
