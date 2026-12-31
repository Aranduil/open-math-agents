import OMAStatements.S_oeis_a317058_c2
import Mathlib

/-!
Prime power sums force the Giuga congruences and the divisibility of n by p − 1.
Minimality forces the odd prime divisors of n to have predecessors forming a
divisibility chain. This bounds the Euler product and hence the sum of the
reciprocals of the prime divisors of n + 1.
-/

open Finset Nat OMA.S_oeis_a317058_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a317058_c2.main := by
  intro n hn he
  unfold a at he
  let S := {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ (∑ i ∈ Icc 1 n, i ^ (k - 1)) ≡ n [MOD k]}
  change sInf S = n + 1 at he
  have hs : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at he
    omega
  have hmem := Nat.sInf_mem hs
  rw [he] at hmem
  obtain ⟨_, hcomp, hcon⟩ := hmem
  have hmin (k : ℕ) (hk : k ∈ S) : n + 1 ≤ k := he ▸ Nat.sInf_le hk
  have hsum (p l t : ℕ) (hp : p.Prime) (hl : 0 < l) :
      (∑ i ∈ range (p * t), (i : ZMod p) ^ l) =
        if p - 1 ∣ l then -(t : ZMod p) else 0 := by
    have : Fact p.Prime := ⟨hp⟩
    have hbij : (∑ v ∈ Ico 1 p, (v : ZMod p) ^ l) = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ l :=
      Finset.sum_bij'
        (fun v hv ↦ Units.mk0 (v : ZMod p) (mt (ZMod.natCast_eq_zero_iff v p).mp (by
          grind [not_dvd_of_pos_of_lt])))
        (fun u _ ↦ (u : ZMod p).val)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun u _ ↦ by grind [u.ne_zero, ZMod.val_ne_zero, ZMod.val_lt])
        (fun v hv ↦ by simp [ZMod.val_cast_of_lt (Finset.mem_Ico.mp hv).2])
        (fun u _ ↦ Units.ext (ZMod.natCast_zmod_val _))
        (fun _ _ ↦ rfl)
    have hbase : (∑ i ∈ range p, (i : ZMod p) ^ l) =
        if p - 1 ∣ l then -1 else 0 := by
      rw [← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (by exact hp.pos),
        Nat.cast_zero, zero_pow hl.ne', zero_add, hbij, FiniteField.sum_pow_units, ZMod.card]
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, hbase]
      split <;> simp [add_comm]
  have hi (l : ℕ) (hl : 0 < l) :
      (∑ i ∈ Icc 1 n, i ^ l) = ∑ i ∈ range (n+1), i ^ l := by
    rw [← Ico_add_one_right_eq_Icc, ← Nat.Ico_zero_eq_range,
      sum_eq_sum_Ico_succ_bot (Nat.succ_pos n), zero_pow hl.ne', zero_add]
    rfl
  rw [Nat.add_sub_cancel, hi n hn] at hcon
  have hprime (p : ℕ) (hp : p.Prime) (hd : p ∣ n+1) :
      p - 1 ∣ n ∧ ((n+1)/p : ℕ) ≡ 1 [MOD p] := by
    have : Fact p.Prime := ⟨hp⟩
    have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hcon.of_dvd hd)
    rw [Nat.cast_sum] at h
    simp only [Nat.cast_pow] at h
    have h' := hsum p n ((n+1)/p) hp hn
    rw [Nat.mul_div_cancel' hd] at h'
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    rw [Nat.cast_add, Nat.cast_one] at hz
    rw [h] at h'
    split at h'
    · rename_i hdiv
      refine ⟨hdiv, (ZMod.natCast_eq_natCast_iff _ _ p).mp ?_⟩
      rw [Nat.cast_one]
      grind
    · rw [h', zero_add] at hz
      exact False.elim (one_ne_zero hz)
  have heven : 2 ∣ n := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n+1 ≠ 1 by omega)
    by_cases h : p = 2
    · subst p
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show (n+1)/2 ≠ 1 by
        have := Nat.mul_div_cancel' hd
        have : n+1 ≠ 2 := fun e => hcomp (e.symm ▸ Nat.prime_two)
        omega)
      have hq2 : q ≠ 2 := by
        have := (hprime 2 Nat.prime_two hd).2
        unfold Nat.ModEq at this
        rintro rfl
        omega
      exact dvd_trans (show 2 ∣ q - 1 from by obtain ⟨k,hk⟩ := hq.odd_of_ne_two hq2; exact ⟨k, by omega⟩)
        (hprime q hq (hqd.trans (Nat.div_dvd_of_dvd hd))).1
    exact dvd_trans (show 2 ∣ p - 1 from by obtain ⟨k,hk⟩ := hp.odd_of_ne_two h; exact ⟨k, by omega⟩) (hprime p hp hd).1
  have hfour : ¬ 4 ∣ n := by
    rintro ⟨t, ht⟩
    have h4 : 4 ∈ S := by
      refine ⟨by decide, by decide, ?_⟩
      rw [hi _ (by decide), ht]
      apply (ZMod.natCast_eq_natCast_iff _ _ 4).mp
      push_cast
      clear ht
      induction t with
      | zero => norm_num
      | succ t ih =>
        rw [show 4 * (t+1) + 1 = 4*t+1+4 by omega, sum_range_add, ih]
        simp only [sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, show (4 : ZMod 4) = 0 by decide,
          zero_mul, zero_add]
        decide
    have := hmin 4 h4
    omega
  let m := n / 2
  have hm : n = 2 * m := by unfold m; omega
  have hm0 : 0 < m := by omega
  have hm2 : ¬ 2 ∣ m := by omega
  have hchain (p q : ℕ) (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors)
      (hpq : p < q) : 2 * (p-1) ≤ q-1 := by
    obtain ⟨pp,dp,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp hq
    have cp := (Nat.coprime_primes pp pq).mpr hpq.ne
    have d := (cp.mul_dvd_of_dvd_of_dvd dp dq).trans (show m ∣ n by exact ⟨2, by omega⟩)
    have hpp := pp.one_lt
    have hprod : 1 < p*q := by nlinarith
    by_contra! hsmall
    have hnd (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
        (hlt : b-1 < 2*(a-1)) : ¬ a-1 ∣ a*b-1 := by
      intro hd
      have hsub : a-1 ∣ b-1 := by
        have h := Nat.dvd_sub hd (dvd_mul_right (a-1) b)
        rwa [show a*b-1-(a-1)*b = b-1 by
          rw [Nat.sub_mul, one_mul]; have : b ≤ a*b := by nlinarith
          omega] at h
      obtain ⟨c,hc⟩ := hsub
      rcases lt_trichotomy c 1 with h|h|h
      · rw [show c = 0 by omega, mul_zero] at hc; omega
      · rw [h, mul_one] at hc; omega
      · nlinarith
    have hdiv (a : ℕ) (pa : a.Prime) (da : a ∣ m) (nd : ¬ a-1 ∣ p*q-1) :
        a ∣ ∑ i ∈ Icc 1 n, i ^ (p*q-1) := by
      have hl : 0 < p*q-1 := by omega
      have dn := da.trans (show m ∣ n from ⟨2, by omega⟩)
      have hh := hsum a (p*q-1) (n/a) pa hl
      rw [Nat.mul_div_cancel' dn, if_neg nd] at hh
      rw [hi _ hl, ← ZMod.natCast_eq_zero_iff, Nat.cast_sum, sum_range_succ]
      simp only [Nat.cast_pow, hh, (ZMod.natCast_eq_zero_iff n a).mpr dn, zero_pow hl.ne', zero_add]
    have h1 := hdiv p pp dp (hnd p q hpp pq.one_lt hpq.ne hsmall)
    have h2 := hdiv q pq dq (by rw [mul_comm p q]; exact hnd q p pq.one_lt hpp hpq.ne' (by omega))
    have hk : p*q ∈ S := by
      refine ⟨hprod, Nat.not_prime_mul hpp.ne' pq.one_lt.ne', ?_⟩
      exact (Nat.modEq_zero_iff_dvd.mpr (cp.mul_dvd_of_dvd_of_dvd h1 h2)).trans
        (Nat.modEq_zero_iff_dvd.mpr d).symm
    exact (Nat.not_succ_le_self n) ((hmin _ hk).trans (Nat.le_of_dvd hn d))
  have hbound (s : Finset ℕ) (sub : s ⊆ m.primeFactors) (b : ℕ) (hb : 4 ≤ b)
      (lo : ∀ p ∈ s, b ≤ p-1) :
      (b-2) * (∏ p ∈ s, p) ≤ b * ∏ p ∈ s, (p-1) := by
    induction s using Finset.strongInductionOn generalizing b with
    | _ s ih =>
      by_cases h : s.Nonempty
      · let p := s.min' h
        have hp : p ∈ s := min'_mem s h
        have bp := lo p hp
        have step := ih (s.erase p) (erase_ssubset hp) ((erase_subset _ _).trans sub)
          (2*b) (by omega) (by
            intro q hq
            obtain ⟨hne,hqs⟩ := mem_erase.mp hq
            have pq : p ≤ q := min'_le s q hqs
            have := hchain p q (sub hp) (sub hqs) (by omega)
            omega)
        have step' : (b-1) * (∏ q ∈ s.erase p, q) ≤ b * ∏ q ∈ s.erase p, (q-1) := by
          rw [show 2*b-2 = 2*(b-1) by omega, mul_assoc, mul_assoc] at step
          omega
        have small : (b-2)*p ≤ (p-1)*(b-1) := by
          have : b ≤ p := by omega
          rw [Nat.sub_mul, Nat.mul_sub, Nat.sub_mul, one_mul, mul_one, mul_comm b p]
          omega
        rw [← mul_prod_erase s (fun q => q) hp, ← mul_prod_erase s (fun q => q-1) hp]
        calc
          _ = (b-2)*p * (∏ q ∈ s.erase p, q) := by rw [mul_assoc]
          _ ≤ (p-1)*(b-1) * (∏ q ∈ s.erase p, q) := Nat.mul_le_mul_right _ small
          _ ≤ _ := by rw [mul_assoc, mul_left_comm b]; exact Nat.mul_le_mul_left _ step'
      · simp [not_nonempty_iff_eq_empty.mp h]
  have hb := hbound (m.primeFactors.erase 3) (erase_subset _ _) 4 le_rfl (by
    intro p hp
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    obtain ⟨pp,dp,_⟩ := Nat.mem_primeFactors.mp hp
    have := pp.two_le
    have h2 : p ≠ 2 := fun e => hm2 (e ▸ dp)
    have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) pp
    omega)
  have hphi : m ≤ (if 3 ∣ m then 3 else 2) * m.totient := by
    have hpos : 0 < ∏ p ∈ m.primeFactors, (p-1) :=
      Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [← Nat.totient_mul_prod_primeFactors, mul_assoc, mul_left_comm]
    apply Nat.mul_le_mul_left
    split
    · rename_i h
      have hh := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h,hm0.ne'⟩
      rw [← mul_prod_erase m.primeFactors (fun q => q) hh,
        ← mul_prod_erase m.primeFactors (fun q => q-1) hh]
      omega
    · rename_i h
      rw [erase_eq_of_notMem (fun hh => h (Nat.dvd_of_mem_primeFactors hh))] at hb
      omega
  have hmultip (a b : ℕ) (ha : 0 < a) : (a*b).totient ≤ a * b.totient := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases ho : a = 1
      · simp [ho]
      obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd ho
      obtain ⟨c,rfl⟩ := d
      have hc : 0 < c := Nat.pos_of_mul_pos_left ha
      have h := ih c (by have := hp.one_lt; nlinarith) hc
      rw [mul_assoc, mul_assoc]
      apply le_trans _ (Nat.mul_le_mul_left p h)
      by_cases hd : p ∣ c*b
      · exact le_of_eq (Nat.totient_mul_of_prime_of_dvd hp hd)
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  clear hsum hi hchain hbound hb hmin hcon he hs hfour hm2
  let P := (n+1).primeFactors
  let f := fun p : ℕ => n / (p-1)
  have hf (p : ℕ) (hp : p ∈ P) : (p-1) * f p = n ∧ 0 < f p ∧ (p-1)/2 * f p = m := by
    obtain ⟨pp,dp,_⟩ := Nat.mem_primeFactors.mp hp
    have e : (p-1) * f p = n := Nat.mul_div_cancel' (hprime p pp dp).1
    have h2 : p ≠ 2 := by rintro rfl; omega
    obtain ⟨k,hk⟩ := pp.odd_of_ne_two h2
    refine ⟨e, Nat.pos_of_mul_pos_left (e.symm ▸ hn : 0 < (p-1)*f p), ?_⟩
    rw [show (p-1)/2 = k by omega]
    rw [show p-1 = 2*k by omega, mul_assoc] at e
    omega
  have hpne : P.Nonempty := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n+1 ≠ 1 by omega)
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩
  have hsub : P.image f ⊆ m.divisors := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨dvd_of_mul_left_eq _ (hf p hp).2.2,hm0.ne'⟩
  have hinj : Set.InjOn f P := by
    intro p hp q hq heq
    have ep := (hf p hp).1
    rw [heq, ← (hf q hq).1] at ep
    have := Nat.eq_of_mul_eq_mul_right (hf q hq).2.1 ep
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have := (Nat.prime_of_mem_primeFactors hq).two_le
    omega
  have hcap : (∑ p ∈ P, (f p).totient) ≤ 2*m.totient := by
    rw [← sum_image hinj]
    by_cases h3 : 3 ∣ m
    · rw [if_pos h3] at hphi
      have hnot : m ∉ P.image f := by
        intro h
        obtain ⟨p,hp,heq⟩ := mem_image.mp h
        have ep := (hf p hp).1
        rw [heq, hm] at ep
        have := Nat.eq_of_mul_eq_mul_right hm0 ep
        have dp := Nat.dvd_of_mem_primeFactors hp
        rw [show p = 3 by omega] at dp
        omega
      have hle : insert m (P.image f) ⊆ m.divisors :=
        insert_subset (Nat.mem_divisors.mpr ⟨dvd_refl _,hm0.ne'⟩) hsub
      have hh := sum_le_sum_of_subset hle (f := Nat.totient)
      rw [sum_insert hnot, Nat.sum_totient] at hh
      omega
    · rw [if_neg h3] at hphi
      exact (sum_le_sum_of_subset hsub).trans ((Nat.sum_totient m).le.trans hphi)
  let T := ∑ p ∈ P, (n+1)/p
  have hup : T < n+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2*m.totient)
    unfold T
    rw [Finset.mul_sum]
    calc
      _ < ∑ p ∈ P, (n+1)*(f p).totient := by
        apply Finset.sum_lt_sum_of_nonempty hpne
        intro p hp
        obtain ⟨pp,dp,_⟩ := Nat.mem_primeFactors.mp hp
        have e := (hf p hp).2.2
        have pos := (hf p hp).2.1
        have := pp.two_le
        have hne : p ≠ 2 := by rintro rfl; omega
        have h := hmultip ((p-1)/2) (f p) (by omega)
        rw [e] at h
        have hlt : 2*m.totient < p*(f p).totient := by
          have h1 := Nat.mul_lt_mul_of_pos_right (show 2*((p-1)/2) < p by omega)
            (Nat.totient_pos.mpr pos)
          rw [mul_assoc] at h1
          omega
        have h2 := Nat.mul_lt_mul_of_pos_right hlt
          (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) dp) pp.pos)
        rwa [mul_right_comm p, Nat.mul_div_cancel' dp] at h2
      _ ≤ _ := by rw [← Finset.mul_sum, mul_comm (2*m.totient)]; exact Nat.mul_le_mul_left _ hcap
  have hlo : 1 < T := by
    obtain ⟨p,hp⟩ := hpne
    obtain ⟨pp,dp,_⟩ := Nat.mem_primeFactors.mp hp
    have e := Nat.mul_div_cancel' dp
    have h : 1 < (n+1)/p := by
      by_contra! h
      interval_cases (n+1)/p
      · rw [mul_zero] at e; omega
      · rw [mul_one] at e; exact hcomp (e ▸ pp)
    exact h.trans_le (Finset.single_le_sum (f := fun q => (n+1)/q) (fun _ _ => Nat.zero_le _) hp)
  have hsq : Squarefree (n+1) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have dp := (dvd_mul_right p p).trans hd
    have hh := (Nat.dvd_div_iff_mul_dvd dp).mpr hd
    have h1 := (hprime p hp dp).2.symm.trans (Nat.modEq_zero_iff_dvd.mpr hh)
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp h1)
  have hd : n+1 ∣ T-1 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    apply (Nat.prod_primeFactors_dvd_iff (by omega : T-1 ≠ 0)).mpr
    intro p hp
    obtain ⟨pp,dp,_⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨pp, (Nat.modEq_iff_dvd' hlo.le).mp ?_, by omega⟩
    have hr : p ∣ ∑ q ∈ P.erase p, (n+1)/q := by
      apply Finset.dvd_sum
      intro q hq
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp hq
      apply (Nat.dvd_div_iff_mul_dvd dq).mpr
      exact ((Nat.coprime_primes pq pp).mpr hne).mul_dvd_of_dvd_of_dvd dq dp
    unfold T
    rw [← add_sum_erase P (fun q => (n+1)/q) hp]
    exact ((hprime p pp dp).2.symm.add_right 0).trans
      ((Nat.modEq_zero_iff_dvd.mpr hr).symm.add_left _)
  exact (Nat.not_le_of_lt (by omega : T-1 < n+1)) (Nat.le_of_dvd (by omega) hd)
