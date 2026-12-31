import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H3_R1_H2_R1

/-!
# A376338. The exponent and the size of the prime support

Credit: @jdehorty. Source: https://oeis.org/A376338.
Source: https://doi.org/10.5281/zenodo.24490947 (Number Rosette).
Related work: @para1lel proposed a ten-million cutoff in PR 267915.
This reduces @walterreade's step above 600. @kumagi's earlier R2 route
(PR 380650) handles bases through 52222. Here the cutoff is 32000000,
with separate cubic and quartic restrictions beyond it.
The argument below gives bounds with no upper limit on the base or
exponent. It uses the large factor and squarefree theorems from
@HelpfulEngineer (PR 301116), following @theopavlove and @samuelmichelich.
The simultaneous dyadic restrictions also occur in @kumagi's reduction.

The Number Rosette comparison retains the same prime r in two products
at every position. With X the product of the primes already visited,
B = p φ(X) and F = B − (p−1)X, the positive gap changes to g = r F − B.
Controlling B²/F through this update yields the first-crossing estimate.
The integer argument is related to P. Nielsen's product bound
(Integers 3, 2003, A14, Lemma 1). Retaining the first gap of at least
two gives a sharper bound for these odd primes.
-/

namespace OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H3_R1_H2_R1_H2_R1
open Finset

/-- All the small denominators belong to the same remaining set. -/
private theorem tail_cost (S : Finset ℕ) (r : ℕ) (hr : ∀ q ∈ S, r ≤ q)
    (hp : ∀ q ∈ S, 1 ≤ q) :
    r * (∏ q ∈ S, q) ≤ S.card * (∏ q ∈ S, q) + r * (∏ q ∈ S, (q-1)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hn ih =>
    have hq := hr q (mem_insert_self _ _)
    have hq1 := hp q (mem_insert_self _ _)
    have hd : (∏ x ∈ S, (x-1)) ≤ ∏ x ∈ S, x :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun x _ => Nat.sub_le x 1)
    specialize ih (fun p h => hr p (mem_insert_of_mem h)) (fun p h => hp p (mem_insert_of_mem h))
    rw [prod_insert hn, prod_insert hn, card_insert_of_notMem hn]
    generalize (∏ x ∈ S, x) = P, (∏ x ∈ S, (x-1)) = D at *
    calc
      _ = q * (r * P) := by ring
      _ ≤ q * (S.card * P + r * D) := Nat.mul_le_mul_left _ ih
      _ = S.card * (q * P) + r * D + r * ((q-1)*D) := by
        obtain ⟨x,hx⟩ : ∃ x, q = x+1 := ⟨q-1,by omega⟩
        rw [hx,Nat.add_sub_cancel]
        ring
      _ ≤ S.card * (q * P) + q * P + r * ((q-1)*D) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul hq hd) _) _
      _ = _ := by ring

private theorem step_limit {S : Finset ℕ} {r a b f : ℕ}
    (hmin : ∀ q ∈ S, r ≤ q) (hs : ∀ q ∈ S, 1 ≤ q)
    (hgap : b * (∏ q ∈ S, (q-1)) ≤ a * (∏ q ∈ S, q))
    (hb : b = a+f) : r*f ≤ S.card*b := by
  have h := tail_cost S r hmin hs
  have hpos : 0 < ∏ q ∈ S, q := prod_pos (fun q h => hs q h)
  generalize (∏ x ∈ S, x) = P, (∏ x ∈ S, (x-1)) = D at *
  apply Nat.le_of_mul_le_mul_right _ hpos
  apply Nat.le_of_add_le_add_right (b := r * (b*D))
  calc
    _ ≤ r*f*P + r*(a*P) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hgap) _
    _ = r*P*b := by rw [hb]; ring
    _ ≤ (S.card*P + r*D)*b := Nat.mul_le_mul_right _ h
    _ = _ := by ring

/-- Control the square of the numerator divided by the positive gap.
    The small factor (g−1) is kept in the comparison until the last step. -/
private theorem square_step {a b f r g v : ℕ} (hf : 0 < f) (hb : b = a+f)
    (hg : 0 < g) (hid : f*r = g+b)
    (hs : g+b+b ≤ b*b) (hv : b^2 ≤ f*v) :
    (b*(r-1))^2 ≤ g*(v^2) := by
  have he : f*(r-1) = g+a := by rw [Nat.mul_sub, Nat.mul_one, hid]; omega
  have hcomp : (g+a)^2 ≤ g*b^2 := by
    obtain ⟨z, hz⟩ : ∃ z, g = z+1 := ⟨g-1,by omega⟩
    calc
      _ ≤ (b+z)^2 := Nat.pow_le_pow_left (by omega) _
      _ = b^2 + z*(b+b+z) := by ring
      _ ≤ b^2 + z*(b*b) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = _ := by rw [hz]; ring
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hf 2)
  calc
    f^2 * (b*(r-1))^2 = b^2 * (f*(r-1))^2 := by ring
    _ = b^2 * (g+a)^2 := by rw [he]
    _ ≤ b^2 * (g*b^2) := Nat.mul_le_mul_left _ hcomp
    _ = g * (b^2)^2 := by ring
    _ ≤ g * (f*v)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)
    _ = _ := by ring

/-- A small terminal excess controls all proper prefixes. The estimate
    uses the *same* next denominator for both products. -/
theorem crossing_bound (S : Finset ℕ) (a b f v d : ℕ)
    (hs : ∀ q ∈ S, 3 ≤ q) (hc : S.card < b)
    (hb : b = a + f) (hf : 0 < f) (hv : b^2 ≤ f*v)
    (hd : d < 2*b)
    (heq : b * (∏ q ∈ S, (q-1)) + d = a * (∏ q ∈ S, q)) :
    a * (∏ q ∈ S, q) ≤ v^(2^(S.card-1)) := by
  induction S using Finset.induction_on_min generalizing a b f v with
  | empty =>
    simp only [prod_empty, mul_one] at heq
    omega
  | insert r T hmin ih =>
    have hr := hs r (mem_insert_self _ _)
    have hn : r ∉ T := fun hr => lt_irrefl _ (hmin r hr)
    have hT : ∀ q ∈ T, 3 ≤ q := fun q h => hs q (mem_insert_of_mem h)
    have hmin' : ∀ q ∈ insert r T, r ≤ q := by
      intro q hq
      rcases mem_insert.mp hq with h|h
      · exact h.ge
      exact (hmin q h).le
    have hstep := step_limit hmin' (fun q h => (by have := hs q h; omega))
      (show b * (∏ q ∈ insert r T, (q-1)) ≤ a * (∏ q ∈ insert r T, q) by omega) hb
    rw [card_insert_of_notMem hn] at hc hstep ⊢
    rw [prod_insert hn, prod_insert hn, ← mul_assoc, ← mul_assoc] at heq
    rw [prod_insert hn, ← mul_assoc]
    rcases T.eq_empty_or_nonempty with h|h
    · subst T
      simp only [card_empty,zero_add,one_mul] at hstep
      simp only [card_empty,zero_add,Nat.sub_self,pow_zero,pow_one,prod_empty,mul_one]
      apply Nat.le_of_mul_le_mul_left _ hf
      calc
        f*(a*r) = a*(r*f) := by ring
        _ ≤ b*b := Nat.mul_le_mul (by omega) hstep
        _ ≤ _ := by simpa [pow_two] using hv
    have hB : 2*b ≤ b*(r-1) := by
      rw [mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    have hlt : a*r < b*(r-1) := by
      by_contra! hbad
      have hcost : (∏ q ∈ T,(q-1))+1 ≤ ∏ q ∈ T,q :=
        Finset.prod_lt_prod_of_nonempty (f := fun r : ℕ => r-1) (g := fun r => r)
          (fun q hq => by have := hT q hq; omega)
          (fun q hq => by have := hT q hq; omega) h
      have hint := Nat.mul_le_mul hbad hcost
      rw [Nat.mul_add,Nat.mul_one] at hint
      omega
    let g := b*(r-1)-a*r
    have hg : 0 < g := Nat.sub_pos_of_lt hlt
    have hnext : b*(r-1) = a*r + g := by unfold g; omega
    have hfg : f*r = g+b := by
      have ht : r*f = f*r := mul_comm _ _
      rw [Nat.mul_sub,Nat.mul_one] at hnext
      have : b ≤ b*r := Nat.le_mul_of_pos_right _ (by omega)
      have : b*r = a*r+f*r := by rw [hb,add_mul]
      omega
    have hlim : g+b+b ≤ b*b := by
      have h' := Nat.mul_le_mul_right b (show T.card+1+1 ≤ b by omega)
      rw [add_mul,one_mul] at h'
      rw [mul_comm f r] at hfg
      omega
    have hsq := square_step hf hb hg hfg hlim hv
    have hrec := ih (a*r) (b*(r-1)) g (v^2) hT (by omega) hnext hg hsq (by omega) heq
    have hpos := Finset.card_pos.mpr h
    rw [← pow_mul, show 2 * 2^(T.card-1) = (2:ℕ)^T.card by
      rw [← pow_succ',Nat.sub_add_cancel hpos]] at hrec
    simpa only [Nat.add_sub_cancel] using hrec

/-- If every candidate is at least p+2, the first positive gap is at
    least two. Keeping this gap improves the base of the power bound. -/
theorem first_gap_bound (S : Finset ℕ) (p d : ℕ) (hp : 5 ≤ p) (ho : Odd p)
    (hs : ∀ q ∈ S, p+2 ≤ q) (hc : 2*S.card ≤ p) (hd : d < 2*p)
    (hgap : p * (∏ q ∈ S, (q-1)) + d = (p-1) * (∏ q ∈ S, q)) :
    (p-1) * (∏ q ∈ S, q) ≤ (p^2 * ((p+1)^2 / 2))^(2^(S.card-2)) := by
  have hne : S.Nonempty := by
    by_contra! h
    rw [h,prod_empty,prod_empty,mul_one,mul_one] at hgap
    omega
  let r := S.min' hne
  have hr : r ∈ S := S.min'_mem hne
  have hr0 := hs r hr
  have hs0 : ∀ q ∈ S, 1 ≤ q := fun q h => by have := hs q h; omega
  have hmin : ∀ q ∈ S, r ≤ q := fun q h => S.min'_le q h
  have hr1 : r ≤ S.card * p := by
    have hh := step_limit hmin hs0
      (show p * (∏ q ∈ S, (q-1)) ≤ (p-1) * (∏ q ∈ S, q) by omega)
      (by omega : p=p-1+1)
    simpa using hh
  have hr2 : 2*r ≤ p*p := by
    have := Nat.mul_le_mul_right p hc
    rw [mul_assoc] at this
    omega
  let T := S.erase r
  have htc : T.card = S.card - 1 := card_erase_of_mem hr
  have hB : p ≤ p*(r-1) := Nat.le_mul_of_pos_right _ (by omega)
  have hsum : p*(r-1) = (p-1)*r + (r-p) := by
    rw [Nat.mul_sub, Nat.mul_one,Nat.sub_mul,Nat.one_mul]
    have hp1 := Nat.le_mul_of_pos_left r (show 0 < p by omega)
    have hp2 := Nat.le_mul_of_pos_right p (show 0 < r by omega)
    omega
  have hquad : 2*(r-1)^2 ≤ (r-p)*(p+1)^2 := by
    obtain ⟨z,hz⟩ : ∃ z, r = p+2+z := ⟨r-(p+2),by omega⟩
    have haux : 2*(2*p+2+z) ≤ (p+1)^2 := by nlinarith only [hr2,hz]
    calc
      _ = 2*(p+1)^2 + z*(2*(2*p+2+z)) := by rw [show r-1=p+1+z by omega]; ring
      _ ≤ 2*(p+1)^2 + z*(p+1)^2 := Nat.add_le_add_left (Nat.mul_le_mul_left z haux) _
      _ = _ := by rw [show r-p=2+z by omega];ring
  have hwt : (p*(r-1))^2 ≤ (r-p)*(p^2*((p+1)^2/2)) := by
    have h2 : 2 ∣ (p+1)^2 := dvd_pow (even_iff_two_dvd.mp ho.add_one) (by decide : (2:ℕ) ≠ 0)
    have hh := Nat.mul_div_cancel' h2
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ) by decide)
    calc
      _ = p^2 * (2*(r-1)^2) := by ring
      _ ≤ p^2 * ((r-p)*(p+1)^2) := Nat.mul_le_mul_left _ hquad
      _ = p^2 * ((r-p)*(2*((p+1)^2/2))) := by rw [hh]
      _ = _ := by ring
  have heq : p*(r-1)*(∏ q ∈ T,(q-1)) + d = (p-1)*r*(∏ q ∈ T,q) := by
    rw [← mul_prod_erase _ _ hr, ← mul_prod_erase _ (fun q => q) hr] at hgap
    rw [mul_assoc, mul_assoc (p-1)]
    exact hgap
  have hh := crossing_bound T ((p-1)*r) (p*(r-1)) (r-p) (p^2*((p+1)^2/2)) d
    (fun q h => by have := hs q (mem_of_mem_erase h); omega) (by omega) hsum
    (by omega) hwt (by omega) heq
  rw [htc,Nat.sub_sub] at hh
  rw [← mul_prod_erase _ (fun q => q) hr, ← mul_assoc]
  exact hh

private theorem root_neg {p a q : ℕ} (hd : q ∣ p^a+1) :
    (p : ZMod q)^a = -1 := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using
    (ZMod.natCast_eq_zero_iff _ _).mpr hd

/-- Compare the two ways to raise p to the same exponent. -/
private theorem root_power {p a q : ℕ} (hq : q.Prime) (h2 : 2 < q)
    (hd : q ∣ p^a+1) (ha : 0 < a) (t : ℕ) (ht : 2^t ∣ a) :
    2^(t+1) ∣ q-1 := by
  induction t with
  | zero =>
    have ho := hq.eq_two_or_odd.resolve_left (by omega)
    rw [Nat.pow_one]
    omega
  | succ t ih =>
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨u,hu⟩ := ht
    obtain ⟨v,hv⟩ := ih ((pow_dvd_pow 2 (by omega : t ≤ t+1)).trans ⟨u,hu⟩)
    have hz := root_neg hd
    have hx : (p : ZMod q) ≠ 0 := by
      intro h
      rw [h, zero_pow ha.ne'] at hz
      exact neg_ne_zero.mpr one_ne_zero hz.symm
    have hrel : (-1 : ZMod q)^v = 1 := by
      rw [← hz, ← pow_mul, show a*v=(q-1)*u by rw [hu,hv]; ring, pow_mul,
        ZMod.pow_card_sub_one_eq_one hx, one_pow]
    rcases Nat.even_or_odd v with hev|hod
    · rw [hv, pow_succ (2:ℕ) (t+1)]
      exact Nat.mul_dvd_mul (dvd_refl _) (even_iff_two_dvd.mp hev)
    rw [hod.neg_pow,one_pow] at hrel
    have hzero : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -hrel
    exact False.elim (h2.not_ge (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 2 q).mp hzero)))

/-- The odd unit after cancelling p+1 from p^(a-1)(p-1)-2. -/
private theorem odd_cofactor {p a : ℕ} (hp : 3 ≤ p) (ho : Odd p)
    (ha : 2 ≤ a) (he : Even a) :
    ∃ u : ℕ, Odd u ∧ p^(a-1)*(p-1) = (p+1)*u+2 := by
  obtain ⟨k,hk⟩ : ∃ k, a = 2*k+2 := by
    obtain ⟨t,ht⟩ := he
    exact ⟨t-1,by omega⟩
  have hmod : 1 ≡ p^2 [MOD p+1] := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr
    refine ⟨p-1, ?_⟩
    apply Nat.sub_eq_of_eq_add
    obtain ⟨t,ht⟩ : ∃ t : ℕ, p = t+1 := ⟨p-1,by omega⟩
    rw [ht,Nat.add_sub_cancel]
    ring
  have hv : p+1 ∣ p^(2*k)-1 := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp
    simpa only [one_pow, ← pow_mul] using hmod.pow k
  obtain ⟨z,hz⟩ := hv
  have hz' : p^(2*k) = (p+1)*z+1 := by
    have : 1 ≤ p^(2*k) := Nat.one_le_pow _ _ (by omega)
    omega
  refine ⟨p-2+p*(p-1)*z, ?_, ?_⟩
  · have oe : Even (p-1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega
    exact Odd.add_even (by rw [Nat.odd_iff]; rw [Nat.odd_iff] at ho; omega)
      ((oe.mul_left p).mul_right z)
  rw [hk,show 2*k+2-1=2*k+1 by omega,pow_succ,hz']
  obtain ⟨u,hpu⟩ : ∃ u, p = u+2 := ⟨p-2,by omega⟩
  rw [hpu, show u+2-1=u+1 by omega, show u+2-2=u by omega]
  ring

private theorem support_divisor {p a m : ℕ} (hp : 3 ≤ p) (ho : Odd p)
    (ha : 2 ≤ a) (he : Even a) (hm : 2*m=p^a+1)
    (ht : p^(a-1)*(p-1)=2*m.totient+2)
    (large : ∀ q ∈ m.primeFactors, p < q) (t : ℕ) (hd : 2^t ∣ a) :
    2^((t+1)*m.primeFactors.card+1) ∣ p+1 := by
  have hv : (∏ _q ∈ m.primeFactors, 2^(t+1)) ∣ ∏ q ∈ m.primeFactors, (q-1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    have hq2 := large q hq
    have hqm : q ∣ p^a+1 := hm ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 2
    exact root_power (Nat.prime_of_mem_primeFactors hq) (by omega) hqm (by omega) t hd
  rw [Finset.prod_const, ← pow_mul] at hv
  have hφ : 2^((t+1)*m.primeFactors.card) ∣ m.totient := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    exact dvd_mul_of_dvd_right hv _
  obtain ⟨u,hu,h⟩ := odd_cofactor hp ho ha he
  rw [h] at ht
  have heq := Nat.add_right_cancel ht
  apply ((Nat.coprime_two_left.mpr hu).pow_left _).dvd_of_dvd_mul_right
  rw [heq,pow_succ']
  exact Nat.mul_dvd_mul (dvd_refl _) hφ

private theorem four_length {p a m : ℕ} (hp : 5 ≤ p) (ho : Odd p)
    (he : Even a) (hm : 2*m=p^a+1)
    (ht : p^(a-1)*(p-1)=2*m.totient+2)
    (large : ∀ q ∈ m.primeFactors, p < q) : 4 ∣ a := by
  by_contra h
  obtain ⟨j, hj⟩ := he
  have hj' : Odd j := by rw [Nat.odd_iff]; omega
  let N := (p^2+1)/2
  have hN : 2*N=p^2+1 := by
    have hodd : Odd (p^2) := ho.pow
    rw [Nat.odd_iff] at hodd
    unfold N
    omega
  have hdiv : N ∣ m := by
    have hneg : (p : ZMod (p^2+1))^2 = -1 := root_neg (dvd_refl _)
    have hdz : p^2+1 ∣ p^a+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,show a=2*j by omega,pow_mul,hneg,hj'.neg_pow]
      simp
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [hN,hm]
    exact hdz
  have hbig : 1 < N := by nlinarith
  have hprime : N.Prime := by
    by_contra hn
    have ht0 := Nat.minFac_prime (by omega : N ≠ 1)
    have hlarge := large N.minFac (Nat.mem_primeFactors.mpr
      ⟨ht0,(Nat.minFac_dvd _).trans hdiv,by omega⟩)
    have hlim := Nat.minFac_sq_le_self (by omega : 0 < N) hn
    nlinarith
  have hfac := Nat.totient_dvd_of_dvd hdiv
  rw [Nat.totient_prime hprime] at hfac
  have hpn : p-1 ∣ 2*(N-1) := by
    refine ⟨p+1, ?_⟩
    rw [Nat.mul_sub, Nat.mul_one, hN]
    obtain ⟨u,hu⟩ : ∃ u, p = u+1 := ⟨p-1,by omega⟩
    rw [hu,Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add
    ring
  have hdiv2 : p-1 ∣ 2 :=
    (Nat.dvd_add_right (hpn.trans (Nat.mul_dvd_mul (dvd_refl 2) hfac))).mp
      (ht ▸ dvd_mul_left (p-1) (p^(a-1)))
  have hh := Nat.le_of_dvd (by decide : 0 < 2) hdiv2
  omega

private theorem gap_identity {p a m : ℕ} (hp : 3 ≤ p)
    (ha : 2 ≤ a) (hm : 2*m=p^a+1) (ht : p^(a-1)*(p-1)=2*m.totient+2) :
    p*m.totient + (3*p-1)/2 = (p-1)*m := by
  have hpow : p*p^(a-1)=p^a := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have h1 : 2*(p*m.totient) + (3*p-1) = 2*((p-1)*m) := by
    have hp1 : p-1+1=p := by omega
    have hp2 : 3*p-1+1=3*p := by omega
    nlinarith only [congrArg (fun x => x*(p-1)) hm, congrArg (fun x => x*p) ht,
      congrArg (fun x => x*(p-1)) hpow,hp1,hp2]
  omega

private theorem exponent_bound {p a m : ℕ} (hp : 5 ≤ p) (ho : Odd p)
    (ha : 2 ≤ a) (he : Even a) (hm : 2*m=p^a+1)
    (ht : p^(a-1)*(p-1)=2*m.totient+2) (hsq : Squarefree m)
    (large : ∀ q ∈ m.primeFactors, p < q) :
    4 ∣ a ∧ a < 2^m.primeFactors.card ∧
    ∀ t : ℕ, 2^t ∣ a → 2^((t+1)*m.primeFactors.card+1) ∣ p+1 ∧
      2*(a+1)^(t+1) ≤ p+1 := by
  have div := support_divisor (by omega : 3 ≤ p) ho ha he hm ht large
  have hk : m.primeFactors.card < p := by
    have hsmall := div 0 (by simp)
    rw [zero_add,one_mul] at hsmall
    have ht0 := Nat.le_of_dvd (by omega : 0 < p+1) hsmall
    have := (Nat.lt_two_pow_self (n := m.primeFactors.card+1)).trans_le ht0
    omega
  have hpos : 1 < m := by
    have := Nat.le_self_pow (by omega : a ≠ 0) p
    omega
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hne : 0 < m.primeFactors.card := by
    by_contra! h
    rw [Finset.card_eq_zero.mp (by omega : m.primeFactors.card=0),Finset.prod_empty] at hprod
    omega
  have hφ := Nat.totient_eq_div_primeFactors_mul m
  rw [hprod, Nat.div_self (by omega : 0 < m),one_mul] at hφ
  have hgap := gap_identity (by omega : 3 ≤ p) ha hm ht
  have hbound := crossing_bound m.primeFactors (p-1) p 1 (p^2) ((3*p-1)/2)
    (fun q hq => by have := large q hq; omega) hk (by omega) (by decide)
    (by simp) (by omega) (by rw [hprod,← hφ]; exact hgap)
  rw [hprod, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hne] at hbound
  have hpower : p^a < p^(2^m.primeFactors.card) := by
    have hpm : 2*m ≤ (p-1)*m := Nat.mul_le_mul_right m (by omega)
    exact lt_of_lt_of_le (by omega) hbound
  have ha' : a < 2^m.primeFactors.card := by
    by_contra! hh
    exact hpower.not_ge (Nat.pow_le_pow_right (by omega) hh)
  refine ⟨four_length hp ho he hm ht large, ha', ?_⟩
  intro t hta
  have hd := div t hta
  refine ⟨hd, ?_⟩
  apply le_trans _ (Nat.le_of_dvd (by omega : 0 < p+1) hd)
  rw [pow_succ' (2:ℕ), mul_comm (t+1), pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha' _)

private theorem transfer {p a m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : 4 ≤ a)
    (he : Even a) (hm : 2*m=p^a+1)
    (hterm : ((p^a).totient : ℚ) / 2 - 1 = (p^a+1).totient) :
    7 ≤ p ∧ p^2 ≤ p^(a-1) ∧ 2*m=p*p^(a-1)+1 ∧
      p^(a-1)*(p-1)=2*m.totient+2 := by
  have hp2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hmod : p^2 ≡ 1 [MOD 4] := by
    change p^2%4 = 1%4
    rw [Nat.pow_mod]
    rcases (show p%4=1 ∨ p%4=3 by omega) with h|h <;> rw [h]
  obtain ⟨u,hu⟩ := he
  have hmod' : p^a ≡ 1 [MOD 4] := by
    rw [show a=2*u by omega, pow_mul]
    simpa using hmod.pow u
  have ho : Odd m := by
    change p^a % 4 = 1 % 4 at hmod'
    rw [Nat.odd_iff]
    omega
  have hφ : (p^a+1).totient = m.totient := by
    rw [← hm,Nat.totient_mul (Nat.coprime_two_left.mpr ho),Nat.totient_two,one_mul]
  rw [hφ] at hterm
  have ht : (p^a).totient = 2*m.totient+2 := by
    exact_mod_cast (show ((p^a).totient : ℚ) = 2*m.totient+2 by linarith)
  rw [Nat.totient_prime_pow hp (by omega)] at ht
  have h5 : p ≠ 5 := by
    intro h
    subst p
    have hv := Nat.le_self_pow (by omega : a ≠ 0) 5
    obtain ⟨b,hb⟩ := Nat.totient_even (show 2 < m by omega)
    omega
  refine ⟨by omega,Nat.pow_le_pow_right (by omega) (by omega), ?_, ht⟩
  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)]
  exact hm

private theorem strengthened {p a m : ℕ} (hp : 5 ≤ p) (ho : Odd p)
    (ha : 2 ≤ a) (he : Even a) (hm : 2*m=p^a+1)
    (ht : p^(a-1)*(p-1)=2*m.totient+2) (hsq : Squarefree m)
    (large : ∀ q ∈ m.primeFactors, p < q) :
    (p-1)*m ≤ (p^2*((p+1)^2/2))^(2^(m.primeFactors.card-2)) := by
  have hs : ∀ q ∈ m.primeFactors, p+2 ≤ q := by
    intro q hq
    have b := large q hq
    have hq' := (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd
    have hp' := Nat.odd_iff.mp ho
    omega
  have hd := support_divisor (by omega) ho ha he hm ht large 0 (by simp)
  rw [zero_add,one_mul,pow_succ'] at hd
  have hbound := Nat.le_of_dvd (by omega : 0 < p+1) hd
  have hpow := Nat.lt_two_pow_self (n := m.primeFactors.card)
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hφ := Nat.totient_eq_div_primeFactors_mul m
  rw [hprod, Nat.div_self (by omega : 0 < m),one_mul] at hφ
  have hgap := gap_identity (by omega : 3 ≤ p) ha hm ht
  have h := first_gap_bound m.primeFactors p ((3*p-1)/2) hp ho hs (by omega)
    (by omega) (by rw [hprod,← hφ]; exact hgap)
  rwa [hprod] at h

open OMA.S_oeis_a376338
open OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3

/-- Simultaneous restrictions for *arbitrary* prime bases at least five
    and even exponents at least four. The same support both controls the
    exponent from above and contributes powers of two to p+1. -/
theorem prime_power_bounds {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 4 ≤ a) (he : Even a) (ht : IsTerm (p^a)) :
    let m := (p^a+1)/2
    let k := m.primeFactors.card
    4 ∣ a ∧ a < 2^k ∧
    (p-1)*m ≤ (p^2*((p+1)^2/2))^(2^(k-2)) ∧
    ∀ t : ℕ, 2^t ∣ a → 2^((t+1)*k+1) ∣ p+1 ∧ 2*(a+1)^(t+1) ≤ p+1 := by
  let m := (p^a+1)/2
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hm : 2*m=p^a+1 := Nat.mul_div_cancel'
    (even_iff_two_dvd.mp (show Even (p^a+1) from (show Odd (p^a) from ho.pow).add_one))
  obtain ⟨hp7,hpow,hm',ht'⟩ := transfer hp hp5 ha he hm ht.2
  have hlarge : ∀ q ∈ m.primeFactors, p < q := by
    intro q h
    exact large_factor hp7 hpow hm' ht' (Nat.prime_of_mem_primeFactors h)
      (Nat.dvd_of_mem_primeFactors h)
  have hp8 : p % 8 = 7 := by
    have hd := support_divisor (by omega) ho (by omega) he hm ht' hlarge 1 (even_iff_two_dvd.mp he)
    have hp1 : 1 < m := by
      have := Nat.le_self_pow (by omega : a ≠ 0) p
      omega
    have hcount := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hp1)
    have h8 : 8 ∣ p+1 := (pow_dvd_pow 2
      (show 3 ≤ (1+1)*m.primeFactors.card+1 by omega)).trans hd
    omega
  have hsq := square_free hp8 hpow hm' ht'
  obtain ⟨hd,he',htall⟩ := exponent_bound hp5 ho (by omega) he hm ht' hsq hlarge
  exact ⟨hd,he',strengthened hp5 ho (by omega) he hm ht' hsq hlarge,htall⟩


/-- An exponent now directly fixes a residue of the base. This avoids
    needing the prime factorization of (p^a+1)/2 to state the obstruction. -/
theorem residue_obstruction {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 4 ≤ a) (he : Even a) (ht : IsTerm (p^a)) (t : ℕ) (h : 2^t ∣ a) :
    2^((t+1)*(Nat.log 2 a+1)+1) ∣ p+1 ∧ 2*(a+2^t)^(t+1) ≤ p+1 := by
  let k := ((p^a+1)/2).primeFactors.card
  obtain ⟨_,hcard,_,hlevels⟩ := prime_power_bounds hp hp5 ha he ht
  change a < 2^k at hcard
  have hlog : Nat.log 2 a < k := by
    by_contra! hk
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    exact hcard.not_ge (hle.trans (Nat.pow_log_le_self 2 (by omega : a ≠ 0)))
  have htk : t ≤ k := by
    by_contra! hh
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hh.le
    exact hcard.not_ge (hle.trans (Nat.le_of_dvd (by omega : 0 < a) h))
  have hdiv : 2^t ∣ 2^k - a := Nat.dvd_sub (pow_dvd_pow 2 htk) h
  have hadv : a+2^t ≤ 2^k := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hcard) hdiv
    omega
  have hhigh : 2^((t+1)*k+1) ∣ p+1 := (hlevels t h).1
  refine ⟨(pow_dvd_pow 2 (Nat.add_le_add_right (Nat.mul_le_mul_left (t+1) hlog) 1)).trans hhigh, ?_⟩
  apply le_trans _ (Nat.le_of_dvd (by omega : 0 < p+1) hhigh)
  rw [pow_succ' (2:ℕ), mul_comm (t+1), pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hadv _)

/-- In particular all even exponents in this unbounded region fail. -/
theorem cubic_exclusion {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 4 ≤ a) (he : Even a) (hb : p+1 < 2*(a+4)^3) : ¬ IsTerm (p^a) := by
  intro ht
  have hd := (prime_power_bounds hp hp5 ha he ht).1
  exact hb.not_ge (residue_obstruction hp hp5 ha he ht 2 hd).2


/-!
## Finite verification from the unbounded obstruction

The converse and the prime case follow R1 by @loopstudioapp and the prior
R1.H1 proof. The even-input comparison builds on the observation about
the 21st odd prime in the parent notes. The square and odd exponent arguments follow R1.H2.R4 and
the base-three approach used by @irreg and @kumagi. For exponent four
we also use @HelpfulEngineer's restriction modulo 6144.

For a greater even exponent the preceding inequalities bound a in terms
of p and give one residue of p modulo a power of two. At each candidate
p, Euler's theorem must hold for the specific totient required by the
equation. We check this necessary condition by exact remainders, without
factoring p^a+1. The comparison for even k uses the first twenty odd
primes and holds on the full interval, including composite even k.
-/
private theorem force_odd {p a : ℕ} (hp : Odd p) (he : Even a) :
    Odd ((p^a+1)/2) := by
  have hmod : p^2 ≡ 1 [MOD 4] := by
    rw [Nat.odd_iff] at hp
    change p^2%4 = 1%4
    rw [Nat.pow_mod]
    rcases (show p%4=1 ∨ p%4=3 by omega) with h|h <;> rw [h]
  obtain ⟨u,hu⟩ := he
  have hmod' : p^a ≡ 1 [MOD 4] := by
    rw [show a=2*u by omega, pow_mul]
    simpa using hmod.pow u
  change p^a % 4 = 1 % 4 at hmod'
  rw [Nat.odd_iff]
  omega

private theorem integer_term {n : ℕ} (h : IsTerm n) :
    n.totient = 2*(n+1).totient+2 := by
  have hh := h.2
  exact_mod_cast (show (n.totient : ℚ) = 2*(n+1).totient+2 by linarith)

private theorem at_eight {p a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : 2 ≤ a) (he : Even a) (h : IsTerm (p^a)) : p%8=7 := by
  let m := (p^a+1)/2
  have hpodd := hp.odd_of_ne_two (by omega)
  have hmo : Odd m := force_odd hpodd he
  have hpa : 3 ≤ p^a := hp3.trans (Nat.le_self_pow (by omega) p)
  have hm : 2*m=p^a+1 := Nat.mul_div_cancel'
    (even_iff_two_dvd.mp (show Even (p^a+1) from (show Odd (p^a) from hpodd.pow).add_one))
  have hphi := integer_term h
  rw [← hm, Nat.totient_two_mul_of_odd hmo,Nat.totient_prime_pow hp (by omega)] at hphi
  obtain ⟨q, hq,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hq2 : 2 < q := by
    have hqo := hmo.of_dvd_nat hd
    rw [Nat.odd_iff] at hqo
    have := hq.two_le
    omega
  have h4 := root_power hq hq2 (show q ∣ p^a+1 from hm ▸ dvd_mul_of_dvd_right hd 2)
    (by omega) 1 (even_iff_two_dvd.mp he)
  have hdq := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime hq] at hdq
  have h8 : 8 ∣ 2*m.totient := Nat.mul_dvd_mul (dvd_refl 2) (h4.trans hdq)
  obtain ⟨u,hu,hu'⟩ := odd_cofactor hp3 hpodd ha he
  rw [hu'] at hphi
  rw [← Nat.add_right_cancel hphi] at h8
  have hdiv : 8 ∣ p+1 := ((Nat.coprime_two_left.mpr hu).pow_left 3).dvd_of_dvd_mul_right h8
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem high_exponents
    (quart : ∀ p : ℕ, p.Prime → p%8=7 → IsTerm (p^4) → 6144 ∣ p+1)
    {p a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : 4 ≤ a) (he : Even a) (hb : p ≤ 32000000) : ¬ IsTerm (p^a) := by
  let remTwo (m : ℕ) : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun j => 2^j % m) (fun _ prev j => (prev (j/16)^16 * 2^(j%16)) % m)
  have remTwo_eq (m k j : ℕ) : remTwo m k j = 2^j % m := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      change (remTwo m k (j/16)^16 * 2^(j%16)) % m = _
      rw [ih]
      calc
        _ = ((2^(j/16))^16 * 2^(j%16)) % m := by
          rw [Nat.mul_mod, ← Nat.pow_mod,Nat.mul_mod ((2^(j/16))^16)]
        _ = 2^j % m := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']

  let pass (a p : ℕ) : Bool :=
    decide (p.gcd (Nat.factorial 139) ≠ 1) ||
    @decide (remTwo ((p^a+1)/2) (7*a) ((p^(a-1)*(p-1)-2)/2) ≠ (1 : ℕ)) (by exact @instDecidableNot _ (Nat.decEq _ _))

  have pass_sound {p a m : ℕ} (hp : p.Prime) (hl : 139 < p)
      (ho : Odd m) (hm : m=(p^a+1)/2) (hm1 : 1 < m)
      (ht : p^(a-1)*(p-1) = 2*m.totient+2) : pass a p ≠ true := by
    have hg : p.gcd (Nat.factorial 139) = 1 := hp.coprime_factorial_of_lt hl
    have hz : 2^m.totient % m = (1:ℕ) % m :=
      Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)
    rw [Nat.mod_eq_of_lt hm1] at hz
    intro h
    simp only [pass, Bool.or_eq_true, decide_eq_true_eq, remTwo_eq] at h
    rcases h with h|h
    · exact h hg
    rw [← hm,ht,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<2)] at h
    exact h hz

  let depth (a : ℕ) : ℕ := if a%16=0 then 4 else if a%8=0 then 3 else 2

  let stride (a : ℕ) : ℕ :=
    if a=4 then 6144 else 2^((depth a+1)*(Nat.log 2 a+1)+1)

  let scan (a step : ℕ) : ℕ → Bool := Nat.rec (motive := fun _ => Bool) true
    (fun i prev => pass a (step*(i+1)-1) && prev)
  have scan_ok {a d n : ℕ} (h : scan a d n = true) (j : ℕ)
      (hj : 1 ≤ j) (hu : j ≤ n) : pass a (d*j-1) = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (pass a (d*(n+1)-1) && scan a d n) = true at h
      rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hu with he|lt
      · rw [he]
        exact h.1
      exact ih h.2 (by omega)

  let table (a : ℕ) : Bool :=
    scan a (stride a) (32000001 / stride a)

  have table_ok : ∀ a : Fin 128, 4 ≤ a.val → 4 ∣ a.val → table a.val = true := by
    decide +kernel

  have impossible_table {p a : ℕ} (hp : p.Prime) (he : Even a)
      (ha : 4 ≤ a) (h4 : 4 ∣ a) (hu : a < 128) (hl : 139 < p) (hb : p ≤ 32000000)
      (hd : stride a ∣ p+1)
      (ht : p^(a-1)*(p-1)=2*((p^a+1)/2).totient+2) : False := by
    have htab := table_ok ⟨a,hu⟩ ha h4
    change scan a (stride a) (32000001 / stride a) = true at htab
    obtain ⟨j,hj⟩ := hd
    have hpos : 0 < stride a := by by_contra! hc; rw [Nat.eq_zero_of_le_zero hc,zero_mul] at hj; omega
    have h1 : 1 ≤ j := by by_contra! hh; rw [show j=0 by omega,mul_zero] at hj; omega
    have h2 : j ≤ 32000001 / stride a := by
      rw [Nat.le_div_iff_mul_le hpos, mul_comm]
      omega
    have hcheck := scan_ok htab j h1 h2
    rw [← hj,Nat.add_sub_cancel] at hcheck
    have hpo := hp.odd_of_ne_two (by omega)
    have hpa := Nat.le_self_pow (by omega : a ≠ 0) p
    exact pass_sound hp hl (force_odd hpo he) rfl (by omega) ht hcheck

  intro ht
  have hp8 := at_eight hp hp3 (by omega) he ht
  have h5 : 5 ≤ p := by omega
  obtain ⟨h4,hpow,_,hd'⟩ := prime_power_bounds hp h5 ha he ht
  let k := ((p^a+1)/2).primeFactors.card
  change a < 2^k at hpow
  have hd : 2^(3*k+1) ∣ p+1 := (hd' 2 h4).1
  have hK : 3 ≤ k := by
    by_contra! h
    have hie : (2:ℕ)^k ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hle := Nat.le_of_dvd (show 0 < p+1 by omega) hd
  have hl : 139 < p := by
    have hie : 2^10 ≤ (2:ℕ)^(3*k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hk : k ≤ 7 := by
    by_contra! h
    have hie : 2^25 ≤ (2:ℕ)^(3*k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hu : a < 128 := hpow.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hstride : stride a ∣ p+1 := by
    unfold stride
    split
    · rename_i h
      subst a
      exact quart p hp hp8 ht
    have hstep : 2^depth a ∣ a := by
      unfold depth
      split
      · omega
      split
      · omega
      exact h4
    exact (residue_obstruction hp h5 ha he ht (depth a) hstep).1
  have ho := hp.odd_of_ne_two (by omega)
  have hm : 2*((p^a+1)/2)=p^a+1 := Nat.mul_div_cancel'
    (even_iff_two_dvd.mp (show Even (p^a+1) from (show Odd (p^a) from ho.pow).add_one))
  obtain ⟨_,_,_,hφ⟩ := transfer hp h5 ha he hm ht.2
  exact impossible_table hp he ha h4 hu hl hb hstride hφ

private theorem wt_nonneg (p : ℕ) : 0 ≤ ((((p : ℕ) - 1 : ℕ) : ℚ) / (p : ℕ)) := by
  positivity

private theorem wt_le (p : ℕ) (hp : 0 < p) : ((((p : ℕ) - 1 : ℕ) : ℚ) / (p : ℕ)) ≤ 1 := by
  apply (div_le_iff₀ (by positivity : (0:ℚ) < p)).mpr
  rw [one_mul]
  exact_mod_cast Nat.sub_le p 1

private theorem wt_pos (p : ℕ) (hp : 2 ≤ p) : 0 < ((((p : ℕ) - 1 : ℕ) : ℚ) / (p : ℕ)) := by
  have : 0 < p - 1 := by omega
  positivity

private theorem wt_mono {p q : ℕ} (hp : 2 ≤ p) (h : p ≤ q) : ((((p : ℕ) - 1 : ℕ) : ℚ) / (p : ℕ)) ≤ ((((q : ℕ) - 1 : ℕ) : ℚ) / (q : ℕ)) := by
  have hq : 2 ≤ q := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  have h' : (p : ℚ) ≤ q := by exact_mod_cast h
  nlinarith

private theorem fraction {n : ℕ} (hn : 0 < n) :
    (n.totient : ℚ) / n = ∏ q ∈ n.primeFactors, ((((q : ℕ) - 1 : ℕ) : ℚ) / (q : ℕ)) := by
  have hp : 0 < ∏ q ∈ n.primeFactors, q :=
    prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    div_eq_div_iff (by positivity) (by positivity),mul_comm _ (n:ℚ)]
  exact_mod_cast Nat.totient_mul_prod_primeFactors n


set_option maxRecDepth 4000 in
private theorem starter :
    10^30+1 < 74 * (∏ p ∈ ((range 74).filter (fun p : ℕ => 3 ≤ p ∧ p.Prime)),p) ∧
    (∏ p ∈ ((range 74).filter (fun p : ℕ => 3 ≤ p ∧ p.Prime)),p) < 4 * (∏ p ∈ ((range 74).filter (fun p : ℕ => 3 ≤ p ∧ p.Prime)),(p-1)) := by decide +kernel

private theorem odd_totient {n : ℕ} (hn : Odd n) (hbound : n ≤ 10^30+1) :
    n < 4*n.totient := by
  let S := n.primeFactors
  let T := ((range 74).filter (fun p : ℕ => 3 ≤ p ∧ p.Prime))
  let U := S ∩ T
  have hUS : U ⊆ S := inter_subset_left
  have hUT : U ⊆ T := inter_subset_right
  have hsmall : ∀ r ∈ T, 3 ≤ r ∧ r < 74 := by
    intro r hr
    exact ⟨(mem_filter.mp hr).2.1,mem_range.mp (mem_filter.mp hr).1⟩
  have hbig : ∀ r ∈ S \ U, 74 ≤ r := by
    intro r hr
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hr
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hs
    have hro := hn.of_dvd_nat hd
    rw [Nat.odd_iff] at hro
    have hr2 := hp.two_le
    by_contra! h
    exact hu (mem_inter.mpr ⟨hs, mem_filter.mpr ⟨mem_range.mpr h,by omega,hp⟩⟩)
  have hn0 : 0 < n := by obtain ⟨z,hz⟩ := hn; omega
  have size : (S \ U).card ≤ (T \ U).card := by
    by_contra! h
    have hLt : (∏ r ∈ T \ U, r) ≤ 74^(T \ U).card := by
      simpa using Finset.prod_le_prod (s := T \ U) (f := fun r => r) (g := fun _ => 74)
        (fun _ _ => Nat.zero_le _) (fun _ h => (hsmall _ (mem_sdiff.mp h).1).2.le)
    have hGt : 74^(S \ U).card ≤ ∏ r ∈ S \ U,r := by
      simpa using Finset.prod_le_prod (s := S \ U) (f := fun _ => 74) (g := fun r => r)
        (fun _ _ => Nat.zero_le _) hbig
    have hsum : 74*(∏ r ∈ T,r) ≤ ∏ r ∈ S,r := by
      rw [← prod_sdiff hUT, ← prod_sdiff hUS, ← mul_assoc]
      apply Nat.mul_le_mul_right
      apply le_trans (Nat.mul_le_mul_left 74 hLt)
      rw [← pow_succ']
      exact (Nat.pow_le_pow_right (by decide : 0<74) h).trans hGt
    exact (not_le.mpr starter.1) ((hsum.trans (Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n))).trans hbound)
  have hs0 : 0 < ∏ p ∈ T,p := prod_pos (fun p hp => by have := hsmall p hp; omega)
  have hrat : (1:ℚ)/4 < ∏ p ∈ T,((((p : ℕ) - 1 : ℕ) : ℚ) / (p : ℕ)) := by
    rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
      div_lt_div_iff₀ (by decide) (Nat.cast_pos.mpr hs0),one_mul,mul_comm _ 4]
    exact_mod_cast starter.2
  have hcomp : (∏ p ∈ T,((((p : ℕ) - 1 : ℕ) : ℚ) / (p : ℕ))) ≤ ∏ p ∈ S,((((p : ℕ) - 1 : ℕ) : ℚ) / (p : ℕ)) := by
    rw [← prod_sdiff hUT, ← prod_sdiff hUS]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun p _ => wt_nonneg p))
    calc
      (∏ p ∈ T \ U,((((p : ℕ) - 1 : ℕ) : ℚ) / (p : ℕ))) ≤ ∏ _p ∈ T \ U,((((74 : ℕ) - 1 : ℕ) : ℚ) / (74 : ℕ)) := prod_le_prod
        (fun p _ => wt_nonneg p) (fun p hp => by
          have := hsmall p (mem_sdiff.mp hp).1
          exact wt_mono (by omega) this.2.le)
      _ ≤ ∏ _p ∈ S \ U,((((74 : ℕ) - 1 : ℕ) : ℚ) / (74 : ℕ)) := by
        rw [prod_const,prod_const]
        exact pow_le_pow_of_le_one (wt_nonneg 74) (wt_le 74 (by decide)) size
      _ ≤ _ := prod_le_prod (fun _ _ => wt_nonneg 74) (fun p hp => wt_mono (by decide) (hbig p hp))
  have h : (1:ℚ)/4 < (n.totient:ℚ)/n := by rw [fraction hn0]; exact hrat.trans_le hcomp
  rw [div_lt_div_iff₀ (by decide) (Nat.cast_pos.mpr hn0),one_mul,mul_comm _ 4] at h
  exact_mod_cast h

private theorem even_removed {k : ℕ} (he : Even k) (hb : k ≤ 10^30)
    (ht : k.totient = 2*(k+1).totient+2) : False := by
  have ho := odd_totient (show Odd (k+1) by rw [Nat.odd_iff]; rw [Nat.even_iff] at he; omega) (by omega)
  obtain ⟨u,hu⟩ : ∃ u, k = 2*u := even_iff_two_dvd.mp he
  have hle : k.totient ≤ u := by
    rw [hu]
    simpa only [show (2:ℕ)-1=1 by decide,one_mul] using totient_mul_prime_le Nat.prime_two u
  omega

private theorem two_factors {N q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd2 : 2 ∣ N) (hdq : q ∣ N) (hn : 0 < N) :
    N.totient * (2*q) ≤ (q-1)*N := by
  have hsub : ({2,q} : Finset ℕ) ⊆ N.primeFactors := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd2,hn.ne'⟩
    exact Nat.mem_primeFactors.mpr ⟨hq,hdq,hn.ne'⟩
  have hh := Finset.prod_le_prod_of_subset_of_le_one (f := fun p : ℕ => ((p-1 : ℕ) : ℚ)/p) hsub
    (fun q _ => wt_nonneg q) (fun _ h _ => wt_le _ (Nat.prime_of_mem_primeFactors h).pos)
  rw [← fraction hn,prod_insert (by simp [hq2.symm] : 2 ∉ ({q}:Finset ℕ)),prod_singleton,
    div_mul_div_comm,show (2:ℕ)-1=1 by decide,Nat.cast_one,one_mul,
    div_le_div_iff₀ (Nat.cast_pos.mpr hn) (by have := hq.pos; positivity)] at hh
  exact_mod_cast hh

private theorem odd_base {p a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 3 ≤ a)
    (ho : Odd a) (ht : IsTerm (p^a)) : p = 3 := by
  have he := integer_term ht
  rw [Nat.totient_prime_pow hp (by omega)] at he
  have hd : p+1 ∣ p^a+1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow p 1 ho
  have hpos : p^2 ≤ p^(a-1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hmod : p%4 = 3 := by
    have hpodd := hp.eq_two_or_odd
    have hmin := Nat.le_self_pow (by omega : a ≠ 0) p
    obtain ⟨z,hz⟩ := Nat.totient_even (show 2 < p^a+1 by omega)
    by_contra hx
    have h4 : 4 ∣ p^(a-1)*(p-1) := dvd_mul_of_dvd_right (by omega : 4 ∣ p-1) _
    omega
  have h8 : ¬8 ∣ p+1 := by
    intro h8
    have hf := Nat.totient_dvd_of_dvd (h8.trans hd)
    rw [show Nat.totient 8 = 4 by decide] at hf
    obtain ⟨t,ht⟩ := ho
    have hs : p^2 ≡ 1 [MOD 8] := by
      change p^2%8=1%8
      rw [Nat.pow_mod,show p%8=7 by omega]
    have hv : p^(a-1) ≡ 1 [MOD 8] := by
      rw [show a-1=2*t by omega,pow_mul]
      simpa using hs.pow t
    have hg := hv.mul (show p-1 ≡ 6 [MOD 8] by change (p-1)%8=6%8;omega)
    change (p^(a-1)*(p-1))%8=(1*6)%8 at hg
    omega
  by_contra hpne
  let y := (p+1)/4
  have hy : p+1=4*y := by unfold y;omega
  have hyo : Odd y := by rw [Nat.odd_iff];omega
  obtain ⟨q,hq,hqy⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
  have hq2 : q ≠ 2 := by have := Nat.odd_iff.mp (hyo.of_dvd_nat hqy);omega
  have hqN : q ∣ p^a+1 := (show q ∣ p+1 by rw [hy]; exact dvd_mul_of_dvd_right hqy _).trans hd
  have htwo : 2 ∣ p^a+1 := (show 2 ∣ p+1 by omega).trans hd
  have hphi := two_factors hq hq2 htwo hqN (by omega)
  have hsmall := Nat.le_of_dvd (show 0 < y by omega) hqy
  have hlin : 2*(p^a+1).totient + p^(a-1) + 3 = p^a+1 := by
    have hpow : p^(a-1)*p=p^a := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    rw [Nat.mul_sub,Nat.mul_one,hpow] at he
    have := Nat.pow_le_pow_right hp.pos (show a-1 ≤ a by omega)
    omega
  have hN : p^a+1 ≤ q*(p^(a-1)+3) := by
    have hb : (q-1+1)*(p^a+1) = q*(p^a+1) := by rw [Nat.sub_add_cancel hq.pos]
    nlinarith only [hphi,hb,congrArg (fun z => q*z) hlin]
  have hpow : p^(a-1)*p=p^a := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have hgap : q+1 ≤ p := by omega
  have : 3*q < p^(a-1) := by nlinarith only [hp3,hpos,hgap]
  nlinarith only [hN,hpow,this,Nat.mul_le_mul_left (p^(a-1)) hgap]

private theorem cube_residue {q : ℕ} (hq : q.Prime) (h3 : 3 < q) (x : ZMod q)
    (hx : x^2 = -3) : 3 ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hn : (2:ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  let z := (x-1)/2
  have h2z : 2*z = x-1 := by
    dsimp [z]
    rw [mul_comm,div_mul_cancel₀ _ hn]
  have hh : z^2+z+1 = 0 := by
    apply (mul_eq_zero.mp (show (2:ZMod q)^2 * (z^2+z+1)=0 by
      linear_combination hx + (2*z+x+1)*h2z)).resolve_left (pow_ne_zero _ hn)
  have hc : z^3 = 1 := by linear_combination (z-1)*hh
  have hz : z ≠ 0 := by intro h; rw [h] at hc; simp at hc
  have hv : z ≠ 1 := by
    intro h
    rw [h] at hh
    have h0 : ((3:ℕ):ZMod q) = 0 := by push_cast; linear_combination hh
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp h0
    exact h3.not_ge (Nat.le_of_dvd (by decide) hd)
  have hne : ¬ 3 ∣ q := fun h =>
    (by omega : 3 ≠ q) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h)
  by_contra h
  obtain ⟨t,ht⟩ : ∃ t, q-1=3*t+1 := ⟨(q-1)/3,by omega⟩
  have hf := ZMod.pow_card_sub_one_eq_one hz
  rw [ht,pow_succ,pow_mul,hc,one_pow,one_mul] at hf
  exact hv hf

private theorem no_odd_three {a : ℕ} (ha : 3 ≤ a) (ho : Odd a) :
    ¬ IsTerm (3^a) := by
  intro ht
  obtain ⟨t,h⟩ := ho
  have hmod : 3^a ≡ 3 [MOD 8] := by
    have hh : (3:ℕ)^2 ≡ 1 [MOD 8] := by decide
    rw [h,pow_succ,pow_mul]
    simpa using (hh.pow t).mul_right 3
  change 3^a % 8 = 3 % 8 at hmod
  let m := (3^a+1)/4
  have hn : 4*m=3^a+1 := by unfold m;omega
  have hm : Odd m := by rw [Nat.odd_iff]; unfold m;omega
  have hl : 3^3 ≤ (3:ℕ)^a := Nat.pow_le_pow_right (by decide) ha
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hdq : q ∣ 3^a+1 := hn ▸ dvd_mul_of_dvd_right hd 4
  have hq3 : 3 < q := by
    have hqo := Nat.odd_iff.mp (hm.of_dvd_nat hd)
    have hq2 := hq.two_le
    have h3 : 3 ∣ 3^a := dvd_pow_self 3 (by omega)
    by_contra! hb
    have : q=3 := by omega
    subst q
    omega
  have hx : ((3:ZMod q)^(t+1))^2 = -3 := by
    have hneg : (3:ZMod q)^a = -1 := by simpa only [Nat.cast_ofNat] using root_neg hdq
    rw [← pow_mul,show (t+1)*2=a+1 by omega,pow_succ,hneg]
    ring
  have hq1 := cube_residue hq hq3 _ hx
  have hφ := Nat.totient_dvd_of_dvd hdq
  rw [Nat.totient_prime hq] at hφ
  have hdiv := hq1.trans hφ
  have hterm := integer_term ht
  rw [Nat.totient_prime_pow Nat.prime_three (by omega)] at hterm
  have hd3 : 3 ∣ 3^(a-1) := dvd_pow_self 3 (by omega)
  omega

private theorem square_only {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ht : IsTerm (p^2)) :
    p=7 := by
  have hp8 := at_eight hp hp3 (by decide) (by decide) ht
  by_contra hn
  have hp11 : 11 ≤ p := by omega
  let m := (p^2+1)/2
  have ho := hp.odd_of_ne_two (by omega)
  have hm : 2*m=p^2+1 := Nat.mul_div_cancel'
    (even_iff_two_dvd.mp (show Even (p^2+1) from (show Odd (p^2) from ho.pow).add_one))
  have hp2 : 11^2 ≤ p^2 := Nat.pow_le_pow_left hp11 _
  have he := integer_term ht
  rw [← hm,Nat.totient_two_mul_of_odd (force_odd ho (by decide : Even 2)),
    Nat.totient_prime_pow hp (by decide : 0 < 2),show 2-1=1 by decide,pow_one] at he
  have hdiff : 2*m=2*m.totient+p+3 := by nlinarith [show p-1+1=p by omega]
  have hnp : ¬m.Prime := by intro h;rw [Nat.totient_prime h] at hdiff;omega
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨u,hu⟩ := Nat.minFac_dvd m
  change m=q*u at hu
  have hs : q^2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hqu : q ≤ u := Nat.le_of_mul_le_mul_left (by rw [←sq,← hu]; exact hs) hq.pos
  have hΦ : m.totient ≤ (q-1)*u := by rw [hu];exact totient_mul_prime_le hq u
  have hb : 2*u ≤ p+3 := by
    have : (q-1)*u + u = m := by rw [← Nat.succ_mul,show (q-1).succ=q by have := hq.pos;omega,hu]
    omega
  have hb2 : 4*m ≤ (p+3)^2 := by
    rw [hu]
    nlinarith only [Nat.pow_le_pow_left hb 2,Nat.mul_le_mul_right u hqu]
  nlinarith only [hb2,hm,hp11]

private theorem shape {n : ℕ} (ht : IsTerm n) : 1 < n ∧ ¬ 4 ∣ n.totient := by
  have hmin := ht.1
  have he := integer_term ht
  have hn : 1 < n := by
    by_contra! hh
    rw [show n=1 by omega,Nat.totient_one] at he
    omega
  obtain ⟨x,hx⟩ := Nat.totient_even (show 2 < n+1 by omega)
  exact ⟨hn,by omega⟩

private theorem odd_structure {n : ℕ} (ht : IsTerm n) (ho : Odd n) :
    ∃ p a : ℕ, p.Prime ∧ 0 < a ∧ n = p^a := by
  obtain ⟨hn,h4⟩ := shape ht
  have hv : (∏ _q ∈ n.primeFactors, 2) ∣ ∏ q ∈ n.primeFactors, (q-1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    have h := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
    omega
  rw [Finset.prod_const] at hv
  have hcard : n.primeFactors.card = 1 := by
    have hpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
    by_contra hh
    apply h4
    rw [Nat.totient_eq_div_primeFactors_mul]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow 2 (show 2 ≤ n.primeFactors.card by omega)).trans hv) _
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hcard
  have hprime := Nat.prime_of_mem_primeFactors (show p ∈ n.primeFactors by simp [hp])
  have hmul := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
  rw [hp,prod_singleton] at hmul
  refine ⟨p,n.factorization p,hprime,?_,hmul⟩
  by_contra! h
  rw [show n.factorization p=0 by omega,pow_zero] at hmul
  omega

private theorem prime_shape {k : ℕ} (hp : k.Prime) (ht : IsTerm k) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ k = 4*p-1 := by
  have hh := integer_term ht
  rw [Nat.totient_prime hp] at hh
  have hko : Odd k := hp.odd_of_ne_two (by intro h; subst k; omega)
  obtain ⟨m,hm⟩ := even_iff_two_dvd.mp hko.add_one
  rw [hm] at hh
  have hkm := hp.two_le
  obtain ⟨z,hz⟩ := Nat.totient_even (show 2 < 2*m by omega)
  obtain ⟨p,hp'⟩ : ∃ p, m=2*p := ⟨m/2,by omega⟩
  rw [hp',Nat.totient_two_mul_of_even (even_two_mul _)] at hh
  have hpo : Odd p := by
    rcases Nat.even_or_odd p with h|h
    · rw [Nat.totient_two_mul_of_even h] at hh
      rw [Nat.even_iff] at h
      omega
    exact h
  rw [Nat.totient_two_mul_of_odd hpo] at hh
  have h2 := Nat.odd_iff.mp hpo
  exact ⟨p,(Nat.totient_eq_iff_prime (by omega : 0 < p)).mp (by omega),by omega,by omega⟩

private theorem composite_power
    (quart : ∀ p : ℕ, p.Prime → p%8=7 → IsTerm (p^4) → 6144 ∣ p+1)
    {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (ht : IsTerm (p^a))
    (lim : 4 ≤ a → p ≤ 32000000) : p^a = 49 := by
  have h3 : 3 ≤ p := by
    have hp2 := hp.two_le
    by_contra! h
    have he : p=2 := by omega
    subst p
    by_cases h2 : a=2
    · have hh := integer_term ht
      rw [h2] at hh
      exact False.elim ((by decide : (2^2:ℕ).totient ≠ 2*(2^2+1:ℕ).totient+2) hh)
    have h4 := (shape ht).2
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)] at h4
    exact False.elim (h4 (dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ a-1 by omega)) _))
  by_cases h2 : a=2
  · subst a
    rw [square_only hp h3 ht]
    decide
  rcases Nat.even_or_odd a with he|ho
  · have h4 : 4 ≤ a := by have := Nat.even_iff.mp he; omega
    exact False.elim (high_exponents quart hp h3 h4 he (lim h4) ht)
  · have p3 := odd_base hp h3 (by omega) ho ht
    subst p
    exact False.elim (no_odd_three (by omega) ho ht)

private theorem to_list
    (quart : ∀ p : ℕ, p.Prime → p%8=7 → IsTerm (p^4) → 6144 ∣ p+1)
    {k : ℕ} (hk : k ≤ 10^30) (ht : IsTerm k) :
    k = 49 ∨ k.Prime ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ k = 4*p-1 := by
  by_cases h : k.Prime
  · exact Or.inr ⟨h,prime_shape h ht⟩
  left
  rcases Nat.even_or_odd k with he|ho
  · exact False.elim (even_removed he hk (integer_term ht))
  obtain ⟨p,a,hp,ha,hk'⟩ := odd_structure ht ho
  have ha' : 2 ≤ a := by
    by_contra! h1
    rw [show a=1 by omega,pow_one] at hk'
    exact h (hk'.symm ▸ hp)
  subst k
  refine composite_power quart hp ha' ht ?_
  intro h4
  by_contra! hbig
  have hpow : 32000000^4 < p^4 := Nat.pow_lt_pow_left hbig (by decide)
  have hle := Nat.pow_le_pow_right hp.pos h4
  omega

private theorem quartic_step : ∀ p : ℕ, p.Prime → p%8=7 → IsTerm (p^4) → 6144 ∣ p+1 :=
  fun p hp h8 ht => (quartic p hp h8 ht).1

/-- A376338 restricted to prime powers with small base.
    There is no hypothesis bounding the exponent. -/
theorem prime_power_classification {p a : ℕ} (hp : p.Prime)
    (hb : p ≤ 32000000) (ha : 2 ≤ a) : IsTerm (p^a) ↔ p^a = 49 := by
  constructor
  · intro ht
    exact composite_power quartic_step hp ha ht (fun _ => hb)
  · intro h
    rw [h]
    exact OMA.R_oeis_a376338_R1.term_49

/-- Both directions of the OEIS conjecture on the entire indicated range. -/
theorem classification {k : ℕ} (hk : k ≤ 10^30) :
    IsTerm k ↔ k=49 ∨ (k.Prime ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ k=4*p-1) := by
  constructor
  · exact to_list quartic_step hk
  rintro (rfl | ⟨hq,p,hp,hne,rfl⟩)
  · exact OMA.R_oeis_a376338_R1.term_49
  exact OMA.R_oeis_a376338_R1.term_prime p hp hne hq


def H1 : Prop :=
  ∀ p a : ℕ, 32000000 < p → p.Prime → p%8 = 7 → 4 < a → 4 ∣ a → ¬ 8 ∣ a →
    2^(3*(Nat.log 2 a+1)+1) ∣ p+1 → 2*(a+4)^3 ≤ p+1 → ¬ IsTerm (p^a)

def H2 : Prop :=
  ∀ p a : ℕ, 32000000 < p → p.Prime → p%8 = 7 → 4 < a → 4 ∣ a → 8 ∣ a →
    2^(4*(Nat.log 2 a+1)+1) ∣ p+1 → 2*(a+8)^4 ≤ p+1 → ¬ IsTerm (p^a)

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H3_R1_H2_R1.H2 := by
  intro one two p a low hp h8 ha he ht
  by_cases hb : p ≤ 32000000
  · exact high_exponents quartic_step hp (by omega) (by omega) he hb ht
  have h4 := (prime_power_bounds hp (by omega) (by omega) he ht).1
  by_cases hd : 8 ∣ a
  · obtain ⟨d,b⟩ := residue_obstruction hp (by omega) (by omega) he ht 3 hd
    exact two p a (by omega) hp h8 ha h4 hd d b ht
  · obtain ⟨d,b⟩ := residue_obstruction hp (by omega) (by omega) he ht 2 h4
    exact one p a (by omega) hp h8 ha h4 hd d b ht

end OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H3_R1_H2_R1_H2_R1
