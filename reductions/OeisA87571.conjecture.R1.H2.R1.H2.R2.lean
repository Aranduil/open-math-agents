import OMAReductions.R_OeisA87571_conjecture_R1_H2_R1

/-!
OEIS A087571, the tail above 680.  Use just two blocks of width 2e.
Let B = 10^e, m = B²+1 and X = B⁴.  A prime p in (X/5,X] with
p = −1 modulo m gives p = n B² + (n−1) for an even n of that width.

The two analytic hypotheses bound different families of characters.
The estimates concern a single sparse sequence of moduli at the
square root scale, so a bound averaged over all moduli does not suffice.
-/
-- Credit: @kumagi
namespace OMA.R_OeisA87571_conjecture_R1_H2_R1_H2_R2
open Finset Real OeisA87571
open scoped Classical

/-- Lower bound for the nonprincipal even part. -/
def H1 : Prop := ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e →
  let B : ℕ := 10^e
  let m := B^2+1
  let P := Nat.primesLE (B^4) \ Nat.primesLE (B^4 / 5)
  (-(B : ℝ)^4 / 8) ≤ ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ m)).filter
    (fun χ => χ.Even), ∑ p ∈ P, log p * (χ (p : ZMod m)).re

/-- Upper bound for the odd part. -/
def H2 : Prop := ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e →
  let B : ℕ := 10^e
  let m := B^2+1
  let P := Nat.primesLE (B^4) \ Nat.primesLE (B^4 / 5)
  (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ m)).filter
    (fun χ => χ.Odd), ∑ p ∈ P, log p * (χ (p : ZMod m)).re) ≤ (B : ℝ)^4 / 8

set_option maxHeartbeats 800000 in
/-- The principal mass is controlled by elementary Chebyshev bounds. -/
lemma interval_mass (B : ℕ) (hB : 1000 ≤ B) :
    (B : ℝ)^4 / 3 <
      ∑ p ∈ Nat.primesLE (B^4) \ Nat.primesLE (B^4 / 5), log p := by
  have h : (1000 : ℝ) ≤ B := by exact_mod_cast hB
  have hb : 1 ≤ (B : ℝ) := by linarith
  have hx : 1 ≤ (B : ℝ)^4 := one_le_pow₀ hb
  have hlog : log ((B : ℝ)^4) ≤ 4*B := by
    rw [log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < B by linarith)]
  have hplus : log ((B : ℝ)^4+1) ≤ 1 + 4*B := by
    have h' := log_le_log (by positivity : 0 < (B : ℝ)^4+1)
      (by linarith : (B : ℝ)^4+1 ≤ 2*(B : ℝ)^4)
    rw [log_mul (by norm_num) (by positivity)] at h'
    linarith [log_two_lt_d9]
  have hsub : Nat.primesLE (B^4/5) ⊆ Nat.primesLE (B^4) := by
    intro p hp
    obtain ⟨hl,hp'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl.trans (Nat.div_le_self _ _),hp'⟩
  rw [sum_sdiff_eq_sub hsub, ← Chebyshev.theta_eq_sum_primesLE_log,
    ← Chebyshev.theta_eq_sum_primesLE_log]
  have low := Chebyshev.theta_ge (B^4)
  have high := Chebyshev.theta_le_log4_mul_x
    (show (0 : ℝ) ≤ ((B^4/5 : ℕ) : ℝ) by positivity)
  have hd : 5 * ((B^4/5 : ℕ) : ℝ) ≤ (B : ℝ)^4 := by
    exact_mod_cast Nat.mul_div_le (B^4) 5
  rw [show log 4 = 2 * log 2 by convert log_pow (2:ℝ) 2 using 1 <;> norm_num] at high
  rw [Nat.cast_pow,show (B : ℝ)^4 = ((B : ℝ)^2)^2 by ring,
    sqrt_sq (sq_nonneg _), ← pow_mul] at low
  norm_num only [Nat.reduceMul] at low
  rw [Nat.cast_pow]
  have hbig : (1000:ℝ)*B^3 ≤ (B : ℝ)^4 := by
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ (B:ℝ)^3 by positivity)
  have hc : (B:ℝ) ≤ (B:ℝ)^3 := by simpa using pow_le_pow_right₀ hb (by decide : 1 ≤ 3)
  have hpos := mul_le_mul_of_nonneg_right hd (show 0 ≤ log 2 by linarith [log_two_gt_d9])
  have hl := mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ (B:ℝ)^4 by positivity)
  have hu := mul_le_mul_of_nonneg_left hlog (sq_nonneg (B:ℝ))
  linarith only [low,high,hplus,hpos,hl,hu,hbig,hc,hb]

set_option maxHeartbeats 1000000 in
/-- Exact weighted orthogonality, split according to parity.
The condition on P accounts for the principal character exactly. -/
theorem parity_identity (m : ℕ) [NeZero m] (P : Finset ℕ)
    (hp : ∀ p ∈ P, IsUnit (p : ZMod m)) :
    let S := fun χ : DirichletCharacter ℂ m => ∑ p ∈ P, log p * (χ (p : ZMod m)).re
    (m.totient : ℝ) * (∑ p ∈ P with ((p : ℕ) : ZMod m) = -1, log p) =
      (∑ p ∈ P, log p) +
      (∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ m)).filter (fun χ => χ.Even), S χ) -
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ m)).filter (fun χ => χ.Odd), S χ) := by
  intro S
  let F := fun χ : DirichletCharacter ℂ m => ∑ p ∈ P, log p * (χ (-(p : ZMod m))).re
  have hor : (m.totient : ℝ) * (∑ p ∈ P with ((p : ℕ) : ZMod m) = -1, log p) =
      ∑ χ, F χ := by
    unfold F
    rw [sum_comm, sum_filter, mul_sum]
    apply sum_congr rfl
    intro p _
    rw [← mul_sum, ← Complex.re_sum, DirichletCharacter.sum_characters_eq ℂ]
    by_cases h : (p : ZMod m) = -1
    · simp [h, mul_comm]
    · have hn : -(p : ZMod m) ≠ 1 := fun he => h (neg_eq_iff_eq_neg.mp he)
      simp [h,hn]
  have fe (χ : DirichletCharacter ℂ m) (h : χ.Even) : F χ = S χ := by
    unfold F S
    apply sum_congr rfl
    intro p _
    rw [← neg_one_mul (p : ZMod m),map_mul, show χ (-1) = 1 from h,one_mul]
  have fo (χ : DirichletCharacter ℂ m) (h : χ.Odd) : F χ = -S χ := by
    unfold F S
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro p _
    rw [← neg_one_mul (p : ZMod m),map_mul,show χ (-1) = -1 from h]
    simp
  have one : (1 : DirichletCharacter ℂ m).Even :=
    MulChar.one_apply (isUnit_one.neg)
  have principal : F 1 = ∑ p ∈ P, log p := by
    rw [fe _ one]
    unfold S
    apply sum_congr rfl
    intro p h
    rw [show (1 : DirichletCharacter ℂ m) (p : ZMod m) = 1 from MulChar.one_apply (hp p h)]
    simp
  let U := univ.erase (1 : DirichletCharacter ℂ m)
  have eqo : U.filter (fun χ => ¬ χ.Even) =
      (univ : Finset (DirichletCharacter ℂ m)).filter (fun χ => χ.Odd) := by
    ext χ
    simp only [U,mem_filter,mem_erase,mem_univ,and_true,true_and]
    exact ⟨fun h => χ.even_or_odd.resolve_left h.2,
      fun h => ⟨fun e => χ.not_even_and_odd ⟨e.symm ▸ one,h⟩,fun he => χ.not_even_and_odd ⟨he,h⟩⟩⟩
  have hsplit := sum_filter_add_sum_filter_not U (fun χ => χ.Even) F
  rw [eqo, sum_congr (rfl : U.filter (fun χ => χ.Even) = _)
    (fun χ h => fe χ (mem_filter.mp h).2),
    sum_congr (rfl : (univ : Finset (DirichletCharacter ℂ m)).filter (fun χ => χ.Odd) = _)
    (fun χ h => fo χ (mem_filter.mp h).2),sum_neg_distrib] at hsplit
  rw [hor,← add_sum_erase _ F (mem_univ 1),principal,← hsplit,sub_eq_add_neg,add_assoc]

lemma window (B p : ℕ) (hB : 1000 ≤ B)
    (hp : p ∈ Nat.primesLE (B^4) \ Nat.primesLE (B^4/5)) :
    p.Prime ∧ p ≤ B^4 ∧ B^4 < 5*p ∧ B^2+1 < p := by
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hp
  obtain ⟨hb,pr⟩ := Nat.mem_primesLE.mp hu
  have hlow : B^4/5 < p := lt_of_not_ge fun h => hl (Nat.mem_primesLE.mpr ⟨h,pr⟩)
  have hsq : 100 ≤ B^2 := by nlinarith
  have h4 : 5*(B^2+1) ≤ B^4 := by nlinarith [Nat.mul_le_mul_right (B^2) hsq]
  exact ⟨pr,hb,by omega,by omega⟩

set_option maxHeartbeats 1000000 in
/-- The two hypotheses imply a quantitative lower bound on the
number of primes in the required residue class in every large window. -/
theorem abundance (h1 : H1) (h2 : H2) :
    ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e →
      let B : ℕ := 10^e
      let m := B^2+1
      let P := Nat.primesLE (B^4) \ Nat.primesLE (B^4/5)
      let Q := P.filter fun p : ℕ => (p : ZMod m) = -1
      (B : ℝ)^2 < 24 * Q.card * log ((B:ℝ)^4) ∧ B < Q.card := by
  obtain ⟨i,h₁⟩ := h1
  obtain ⟨j,h₂⟩ := h2
  refine ⟨max 3 (max i j),?_⟩
  intro e he B m P Q
  have hB : 1000 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 3 ≤ e)
  have hp (p : ℕ) (h : p ∈ P) : IsUnit (p : ZMod m) := by
    obtain ⟨pr,_,_,lt⟩ := window B p hB h
    exact ZMod.isUnit_prime_of_not_dvd pr (Nat.not_dvd_of_pos_of_lt (by unfold m; positivity) lt)
  let S := fun χ : DirichletCharacter ℂ m => ∑ p ∈ P, log p * (χ (p : ZMod m)).re
  let E := ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ m)).filter (fun χ => χ.Even), S χ
  let O := ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ m)).filter (fun χ => χ.Odd), S χ
  have heven : -(B : ℝ)^4/8 ≤ E := h₁ e (by omega)
  have hodd : O ≤ (B : ℝ)^4/8 := h₂ e (by omega)
  have hm : (B:ℝ)^4/3 < ∑ p ∈ P, log p := interval_mass B hB
  have hid : (m.totient:ℝ) * (∑ p ∈ Q, log p) = (∑ p ∈ P, log p) + E - O :=
    parity_identity m P hp
  have hmain : (B:ℝ)^4/12 < (m.totient:ℝ) * (∑ p ∈ Q, log p) := by
    linarith only [hid,heven,hodd,hm]
  have hb : (1000:ℝ) ≤ B := by exact_mod_cast hB
  have hb0 : (0:ℝ) < B := by linarith
  have hlog : 0 ≤ log ((B:ℝ)^4) := log_nonneg (one_le_pow₀ (by linarith))
  have hφ : (m.totient:ℝ) ≤ 2*(B:ℝ)^2 := by
    exact_mod_cast (Nat.totient_le m).trans (show B^2+1 ≤ 2*B^2 by nlinarith)
  have hu : (∑ p ∈ Q, log p) ≤ Q.card * log ((B:ℝ)^4) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p h
    obtain ⟨pr,hl,_⟩ := window B p hB (mem_filter.mp h).1
    exact log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast hl)
  have hi := hmain.trans_le (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
    |>.trans (mul_le_mul_of_nonneg_right hφ (mul_nonneg (Nat.cast_nonneg _) hlog)))
  have hq : (B:ℝ)^2 < 24 * Q.card * log ((B:ℝ)^4) := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (B:ℝ))
    linarith only [hi]
  refine ⟨hq,?_⟩
  by_contra! hbad
  have hc : (Q.card:ℝ) ≤ B := by exact_mod_cast hbad
  have ht : log 1024 ≤ 7 := by
    have h := log_pow (2:ℝ) 10
    norm_num at h
    linarith [log_two_lt_d9]
  have hl : log ((B:ℝ)^4) ≤ (B:ℝ)/25 := by
    have h := log_le_sub_one_of_pos (show 0 < (B:ℝ)/1024 by positivity)
    rw [log_div hb0.ne' (by norm_num)] at h
    rw [log_pow]
    norm_num
    linarith
  have hle := mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 24))
    hl hlog (by positivity)
  nlinarith

lemma read_rev (l : List ℕ) (u : ℕ) :
    l.reverse.foldl (fun acc d => acc*10 + d) u =
      u * 10^l.length + Nat.ofDigits 10 l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,
      List.length_cons,Nat.ofDigits_cons,pow_succ]
    ring

lemma two_blocks (n d : ℕ) (h : (Nat.digits 10 (n-1)).length = d) :
    concatNum n 1 = n * 10^d + (n-1) := by
  change ofDigitsMsf (getAllDigitsMsf [n-0,n-1]) = _
  simp only [Nat.sub_zero,ofDigitsMsf,getAllDigitsMsf,List.map_cons,List.map_nil,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.foldl_append,read_rev,
    Nat.ofDigits_digits,h,zero_mul,zero_add]

/-- For a composite start, the prime at the next block is the
value of the sequence, since the first test rejects the start. -/
lemma first_two {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) (hp : (concatNum n 1).Prime) :
    a n = concatNum n 1 := by
  have h0 : concatNum n 0 = n := by
    change ofDigitsMsf (getAllDigitsMsf [n-0]) = _
    simp only [Nat.sub_zero,ofDigitsMsf,getAllDigitsMsf,List.map_cons,List.map_nil,
      List.flatten_cons,List.flatten_nil,List.append_nil,read_rev,Nat.ofDigits_digits,
      zero_mul,zero_add]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  rw [Nat.add_comm] at hj
  have hr : ∃ l, List.range n = 0 :: 1 :: l := by
    rw [hj,List.range_succ_eq_map,List.range_succ_eq_map,List.map_cons]
    exact ⟨_,rfl⟩
  obtain ⟨l,hl⟩ := hr
  unfold a
  simp [hl,h0,hnp,hp]

set_option maxHeartbeats 800000 in
lemma decode (e p : ℕ) (he : 3 ≤ e) :
    let B : ℕ := 10^e
    let m := B^2+1
    p ∈ Nat.primesLE (B^4) \ Nat.primesLE (B^4/5) →
    (p : ZMod m) = -1 →
    ∃ n : ℕ, B < n ∧ n < B^2 ∧ Even n ∧ ¬ n.Prime ∧
      (Nat.digits 10 (n-1)).length = 2*e ∧ concatNum n 1 = p ∧ a n = p := by
  intro B m hp hc
  have hB : 1000 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 10) he
  obtain ⟨pr,hu,hl,hm⟩ := window B p hB hp
  have hd : m ∣ p+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hc,neg_add_cancel]
  obtain ⟨n,hn⟩ := hd
  change p+1 = (B^2+1)*n at hn
  have hsq : 1000 ≤ B^2 := by nlinarith
  have n_hi : n < B^2 := by
    by_contra! hge
    nlinarith [Nat.mul_le_mul_left (B^2+1) hge]
  have n_lo : B^2 < 10*n := by
    by_contra! hle
    nlinarith [Nat.mul_le_mul_left (B^2+1) hle,
      Nat.mul_le_mul_left (B^2) hsq]
  have n_gt : B < n := by nlinarith
  have hodd : Odd (B^2+1) := by
    have hh : Even B := Even.pow_of_ne_zero (by decide : Even 10) (by omega : e ≠ 0)
    exact (hh.pow_of_ne_zero (by decide : 2 ≠ 0)).add_one
  have hn2 : 2 ∣ n := by
    have ho := pr.odd_of_ne_two (by omega)
    have h2 : 2 ∣ (B^2+1)*n := hn ▸ (ho.add_one.two_dvd)
    exact (Nat.prime_two.dvd_mul.mp h2).resolve_left hodd.not_two_dvd_nat
  have hnp : ¬ n.Prime := fun h => (show 2 ≠ n by omega)
    (((Nat.dvd_prime h).mp hn2).resolve_left (by decide))
  have hpow : 10^(2*e) = B^2 := by rw [Nat.mul_comm, pow_mul]
  have hw : (Nat.digits 10 (n-1)).length = 2*e := by
    apply le_antisymm
    · rw [Nat.digits_length_le_iff (by decide : 1 < 10),hpow]
      omega
    · have h : 10^(2*e-1)*10 = B^2 := by
        rw [← pow_succ,show 2*e-1+1 = 2*e by omega,hpow]
      have hs := (Nat.lt_digits_length_iff (k := 2*e-1) (by decide : 1 < 10) (n-1)).mpr
        (by omega)
      omega
  have hv : concatNum n 1 = p := by
    rw [two_blocks n _ hw,hpow]
    have ht : n-1+1 = n := by omega
    nlinarith
  exact ⟨n,n_gt,n_hi,even_iff_two_dvd.mpr hn2,hnp,hw,hv,
    (first_two (by omega) hnp (hv.symm ▸ pr)).trans hv⟩

/-- At every sufficiently large even width 2e, more than 10^e
different composite starts succeed on the second block. -/
theorem many_starts (h1 : H1) (h2 : H2) :
    ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e →
      let B : ℕ := 10^e
      B < ((Ioo B (B^2)).filter fun n => Even n ∧ ¬ n.Prime ∧
        (Nat.digits 10 (n-1)).length = 2*e ∧ a n = concatNum n 1 ∧ (a n).Prime).card := by
  obtain ⟨e₀,h⟩ := abundance h1 h2
  refine ⟨max 3 e₀,?_⟩
  intro e he B
  obtain ⟨_,hc⟩ := h e (by omega)
  apply lt_of_lt_of_le hc
  apply card_le_card_of_surjOn a
  intro p hp
  obtain ⟨hwin,hres⟩ := mem_filter.mp hp
  obtain ⟨n,hn,hn',hev,hnp,hw,hv,ha⟩ := decode e p (by omega) hwin hres
  have pr := (Nat.mem_primesLE.mp (mem_sdiff.mp hwin).1).2
  exact ⟨n,mem_filter.mpr ⟨mem_Ioo.mpr ⟨hn,hn'⟩,hev,hnp,hw,ha.trans hv.symm,
    ha.symm ▸ pr⟩,ha⟩

theorem main : H1 → H2 → OMA.R_OeisA87571_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 M hM
  obtain ⟨e₀,h⟩ := many_starts h1 h2
  let e := max e₀ M
  have hlarge : M ≤ 10^e := le_trans (le_max_right _ _)
    (Nat.lt_pow_self (by decide : 1 < 10) (n := e)).le
  obtain ⟨n,hn⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (h e (le_max_left _ _)))
  obtain ⟨hm,_,hnp,_,_,ha⟩ := mem_filter.mp hn
  have hlt := hlarge.trans_lt (mem_Ioo.mp hm).1
  exact ⟨n,hlt,by omega,hnp,ha.ne_zero⟩

end OMA.R_OeisA87571_conjecture_R1_H2_R1_H2_R2
