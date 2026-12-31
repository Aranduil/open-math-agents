import OMAReductions.R_oeis_a264865_R1
-- Reduction of oeis-a264865.R1.H3
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A264865

/-!
# Averaging the growing residue cover

This addresses the finite sieve estimate H3 in @kumagi's reduction.
A shift of the index by H = (q-1) times the product of p(p-1) over
smaller primes preserves all earlier weights. Among q such translates,
the q-divisibility bonus occurs at most once. Averaging costs only a
boundary term, used for primes up to a small multiple of log x. For
larger primes the earlier collision_bound suffices. The remaining
hypotheses concern ordinary prime counts and products only.
-/

namespace OMA.R_oeis_a264865_R1_H3_R1
open Finset

variable {x : ℕ} {s : ℕ → ℕ} {f : ℕ → ℕ → ℝ}

lemma divShift (hs : ∀ a, s a = 2^x - (2^(x-a)+a)) (hx : 4 ≤ x)
    {a q : ℕ} (ha : 1 ≤ a) (ax : a ≤ x) :
    q ∣ s a ↔ 2^(x-a)+a ≡ 2^x [MOD q] := by
  have b : x ≤ 2^(x-1) := by
    have := Nat.lt_two_pow_self (n:=x-1)
    omega
  have e : 2^x = 2^(x-1)*2 := by
    calc
      _ = 2^(x-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ x)]
      _ = _ := pow_succ _ _
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show x-a ≤ x-1 by omega)
  rw [hs, Nat.modEq_iff_dvd' (show 2^(x-a)+a ≤ 2^x by omega)]

lemma powers {p a b : ℕ} (hp : p.Prime) (ax : a < x) (bx : b < x)
    (h : a ≡ b [MOD p-1]) : 2^(x-a) ≡ 2^(x-b) [MOD p] := by
  by_cases h2 : p=2
  · subst p
    have h1 : 2 ∣ 2^(x-a) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2^(x-b) := dvd_pow_self 2 (by omega)
    exact (Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr h2).symm
  have ep : x-a ≡ x-b [MOD p.totient] := by
    rw [Nat.totient_prime hp]
    exact Nat.ModEq.sub ax.le bx.le Nat.ModEq.rfl h
  have co := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2)
  unfold Nat.ModEq at *
  rw [Nat.pow_totient_mod (k := x-a) hp.one_lt co,
    Nat.pow_totient_mod (k := x-b) hp.one_lt co,ep]

lemma translate {p H a j : ℕ} (d : p ∣ H) : a+H*j ≡ a [MOD p] := by
  simpa using Nat.ModEq.add_left a
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left d j))

lemma unchanged (hs : ∀ a, s a = 2^x - (2^(x-a)+a)) (hx : 4 ≤ x)
    {p H a j : ℕ} (hp : p.Prime) (d : p*(p-1) ∣ H)
    (ha : 1 ≤ a) (ax : a+H*j < x) : p ∣ s (a+H*j) ↔ p ∣ s a := by
  rw [divShift hs hx (by omega) ax.le, divShift hs hx ha (by omega)]
  have e := (powers (b:=a) (a:=a+H*j) hp ax (by omega)
    (translate ((dvd_mul_left _ _).trans d))).add
      (translate (a:=a) (j:=j) ((dvd_mul_right _ _).trans d))
  exact ⟨fun h => e.symm.trans h, fun h => e.trans h⟩

lemma atMostOne (hs : ∀ a, s a = 2^x - (2^(x-a)+a)) (hx : 4 ≤ x)
    {q H a : ℕ} (hq : q.Prime) (cop : q.Coprime H) (per : q-1 ∣ H)
    (ha : 1 ≤ a) (ax : a+H*q < x) :
    ((range q).filter fun j => q ∣ s (a+H*j)).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  obtain ⟨ii,di⟩ := mem_filter.mp hi
  obtain ⟨jj,dj⟩ := mem_filter.mp hj
  rw [mem_range] at ii jj
  have lx (k : ℕ) (h : k < q) : a+H*k < x :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left H h.le) _) ax
  rw [divShift hs hx (by omega) (lx i ii).le] at di
  rw [divShift hs hx (by omega) (lx j jj).le] at dj
  have p := powers hq (lx i ii) (lx j jj)
    ((translate per).trans (translate per).symm)
  have e : H*i ≡ H*j [MOD q] :=
    (Nat.ModEq.refl a).add_left_cancel (p.add_left_cancel (di.trans dj.symm))
  exact (Nat.ModEq.cancel_left_of_coprime cop e).eq_of_lt_of_lt ii jj

lemma stride {q : ℕ} (hq : q.Prime) :
    let H := (q-1) * ∏ p ∈ (range q).filter Nat.Prime, p*(p-1)
    q.Coprime H ∧ q-1 ∣ H ∧ ∀ p : ℕ, p.Prime → p < q → p*(p-1) ∣ H := by
  intro H
  have lt (r : ℕ) (hr : 0 < r) (rq : r < q) : q.Coprime r :=
    hq.coprime_iff_not_dvd.mpr (fun h => rq.not_ge (Nat.le_of_dvd hr h))
  have := hq.two_le
  refine ⟨(lt (q-1) (by omega) (by omega)).mul_right ?_, dvd_mul_right _ _, ?_⟩
  · apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨pq,pr⟩ := mem_filter.mp hp
    rw [mem_range] at pq
    have := pr.two_le
    exact (lt p pr.pos pq).mul_right (lt (p-1) (by omega) (by omega))
  · intro p hp pq
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun u : ℕ => u*(u-1))
      (mem_filter.mpr ⟨mem_range.mpr pq,hp⟩)) _

variable (hs : ∀ a, s a = 2^x - (2^(x-a)+a)) (hx : 4 ≤ x)
  (hf : ∀ a q, f a q = ((q:ℝ) - 2 + (if q ∣ s a then 1 else 0)) / (q-1))

include hf in
lemma bounded (a : ℕ) {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    0 ≤ ∏ p ∈ P, f a p ∧ ∏ p ∈ P, f a p ≤ 1 := by
  have t (p : ℕ) (h : p ∈ P) : 0 ≤ f a p ∧ f a p ≤ 1 := by
    have v : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    rw [hf]
    constructor
    · apply div_nonneg _ (by linarith)
      split <;> linarith
    · rw [div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)]
      split <;> linarith
  exact ⟨prod_nonneg (fun p h => (t p h).1), prod_le_one (fun p h => (t p h).1)
    (fun p h => (t p h).2)⟩

include hs hx hf in
lemma progression {q H a : ℕ} (hq : q.Prime) (cop : q.Coprime H) (per : q-1 ∣ H)
    (ha : 1 ≤ a) (ax : a+H*q < x) :
    ∑ j ∈ range q, f (a+H*j) q ≤ (q:ℝ)-1 := by
  have e := atMostOne hs hx hq cop per ha ax
  have p : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  simp_rw [hf]
  rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, card_range,
    sum_boole, div_le_iff₀ (by linarith : 0 < (q:ℝ)-1)]
  have : ((((range q).filter fun j => q ∣ s (a+H*j)).card) : ℝ) ≤ 1 := by
    exact_mod_cast e
  linarith

lemma boundary (F : ℕ → ℝ) (h : ∀ a, F a ≤ 1) (x t z : ℕ) (tz : t ≤ z) :
    ∑ a ∈ Icc 1 x, F a ≤ (∑ a ∈ Icc 1 (x-z), F (a+t)) + z := by
  let A := (Icc 1 (x-z)).image fun a => a+t
  have sub : A ⊆ Icc 1 x := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [mem_Icc] at hb ⊢
    omega
  have inj : Set.InjOn (fun a : ℕ => a+t) ↑(Icc 1 (x-z)) := by
    intro a _ b _ e
    exact Nat.add_right_cancel e
  have c : ((Icc 1 x) \ A).card ≤ z := by
    rw [card_sdiff_of_subset sub, show A.card = _ from card_image_of_injOn inj,
      Nat.card_Icc, Nat.card_Icc]
    omega
  have m := sum_le_card_nsmul ((Icc 1 x) \ A) F 1 (fun a _ => h a)
  rw [nsmul_eq_mul,mul_one] at m
  have v : (((Icc 1 x) \ A).card : ℝ) ≤ z := by exact_mod_cast c
  have e : ∑ a ∈ A, F a = ∑ a ∈ Icc 1 (x-z), F (a+t) := sum_image inj
  rw [← sum_sdiff sub, e]
  linarith only [m,v]

include hs hx hf in
lemma small {q : ℕ} {P : Finset ℕ} (hq : q.Prime)
    (hp : ∀ p ∈ P, Nat.Prime p) (pq : ∀ p ∈ P, p < q) :
    let H := (q-1) * ∏ p ∈ (range q).filter Nat.Prime, p*(p-1)
    (∑ a ∈ Icc 1 x, ∏ p ∈ insert q P, f a p) ≤
      ((q:ℝ)-1)/q * (∑ a ∈ Icc 1 x, ∏ p ∈ P, f a p) + (↑(H*q+1 : ℕ) : ℝ) := by
  intro H
  obtain ⟨co,per,d⟩ := stride hq
  let z := H*q+1
  let F := fun a => ∏ p ∈ insert q P, f a p
  let G := fun a => ∏ p ∈ P, f a p
  have hz : q ∉ P := fun e => (pq q e).false
  have hp' : ∀ p ∈ insert q P, Nat.Prime p := by
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact hq
    exact hp p h
  have step (a : ℕ) (ha : a ∈ Icc 1 (x-z)) :
      ∑ j ∈ range q, F (a+H*j) ≤ ((q:ℝ)-1)*G a := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp ha
    have ax : a+H*q < x := by unfold z at hi; omega
    have equal (j : ℕ) (hj : j ∈ range q) : F (a+H*j) = f (a+H*j) q * G a := by
      have t := Nat.mul_le_mul_left H (mem_range.mp hj).le
      unfold F G
      rw [prod_insert hz]
      congr 1
      apply prod_congr rfl
      intro p h
      have e : p ∣ s (a+H*j) ↔ p ∣ s a := unchanged hs hx (hp p h) (d p (hp p h) (pq p h)) lo
        (show a+H*j < x by omega)
      simp only [hf,e]
    rw [sum_congr rfl equal, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (progression hs hx hf hq co per lo ax)
      (bounded hf a hp).1
  have all : (q:ℝ) * (∑ a ∈ Icc 1 x, F a) ≤
      ((q:ℝ)-1) * (∑ a ∈ Icc 1 x, G a) + (q:ℝ)*z := by
    calc
      _ = ∑ _j ∈ range q, ∑ a ∈ Icc 1 x, F a := by simp
      _ ≤ ∑ j ∈ range q, ((∑ a ∈ Icc 1 (x-z), F (a+H*j)) + z) := by
        apply sum_le_sum
        intro j hj
        have := Nat.mul_le_mul_left H (mem_range.mp hj).le
        exact boundary F (fun a => (bounded hf a hp').2) x (H*j) z (by unfold z; omega)
      _ = (∑ a ∈ Icc 1 (x-z), ∑ j ∈ range q, F (a+H*j)) + (q:ℝ)*z := by
        rw [sum_add_distrib, sum_comm, sum_const, nsmul_eq_mul, card_range]
      _ ≤ (∑ a ∈ Icc 1 (x-z), ((q:ℝ)-1)*G a) + (q:ℝ)*z :=
        add_le_add_left (sum_le_sum step) _
      _ ≤ _ := by
        rw [← mul_sum]
        have : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith)) le_rfl
        exact sum_le_sum_of_subset_of_nonneg
            (fun i hi => by rw [mem_Icc] at hi ⊢; omega)
            (fun a _ _ => (bounded hf a hp).1)
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  change (∑ a ∈ Icc 1 x, F a) ≤ ((q:ℝ)-1)/q * (∑ a ∈ Icc 1 x, G a) + z
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ qp]
  linarith only [all]

include hs hx hf in
lemma large {q : ℕ} {P : Finset ℕ} (hq : q.Prime) (odd : q ≠ 2)
    (hp : ∀ p ∈ P, Nat.Prime p) (pq : ∀ p ∈ P, p < q) :
    (∑ a ∈ Icc 1 x, ∏ p ∈ insert q P, f a p) ≤
      ((q:ℝ)-1)/q * (∑ a ∈ Icc 1 x, ∏ p ∈ P, f a p) +
      (↑(x/q+(q-1) : ℕ) : ℝ)/((q:ℝ)-1) := by
  have hz : q ∉ P := fun e => (pq q e).false
  have qp : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have pos : 0 < (q:ℝ)-1 := by linarith
  have diff : ((q:ℝ)-2)/(q-1) ≤ ((q:ℝ)-1)/q := by
    rw [div_le_div_iff₀ pos (by linarith : 0 < (q:ℝ))]
    linarith
  have col : ((Icc 1 x).filter fun a => q ∣ s a).card ≤ x/q+(q-1) := by
    simp_rw [hs]
    exact OMA.R_oeis_a264865_R1.collision_bound hx hq odd
  calc
    _ ≤ ∑ a ∈ Icc 1 x, (((q:ℝ)-1)/q * (∏ p ∈ P, f a p) +
        (if q ∣ s a then (1:ℝ) else 0)/(q-1)) := by
      apply sum_le_sum
      intro a _
      rw [prod_insert hz, hf, add_div, add_mul]
      obtain ⟨lo,hi⟩ := bounded hf a hp
      refine add_le_add (mul_le_mul_of_nonneg_right diff lo) (mul_le_of_le_one_right ?_ hi)
      exact div_nonneg (by split <;> norm_num) pos.le
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_div, sum_boole]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast col) pos.le)

include hs hx hf in
lemma sieve (z : ℕ) (hz : 2 ≤ z) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    let err := fun q : ℕ => if q ≤ z then
        (↑((q-1) * (∏ p ∈ (range q).filter Nat.Prime, p*(p-1)) * q + 1 : ℕ) : ℝ)
      else (↑(x/q+(q-1) : ℕ) : ℝ)/((q:ℝ)-1)
    (∑ a ∈ Icc 1 x, ∏ p ∈ P, f a p) ≤
      x * (∏ p ∈ P, ((p:ℝ)-1)/p) + ∑ p ∈ P, err p := by
  intro err
  induction P using Finset.induction_on_max with
  | empty => simp [Nat.card_Icc]
  | insert q P pq ih =>
    have hq := hp q (mem_insert_self q P)
    have hP : ∀ p ∈ P, Nat.Prime p := fun p h => hp p (mem_insert_of_mem h)
    have hzq : q ∉ P := fun e => (pq q e).false
    have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
    have r0 : 0 ≤ ((q:ℝ)-1)/q := div_nonneg (by linarith) (by linarith)
    have r1 : ((q:ℝ)-1)/q ≤ 1 := by rw [div_le_iff₀ (by linarith : 0 < (q:ℝ))]; linarith
    have ge : 0 ≤ ∑ p ∈ P, err p := by
      apply sum_nonneg
      intro p h
      have u : (2:ℝ) ≤ p := by exact_mod_cast (hP p h).two_le
      unfold err
      split
      · positivity
      · exact div_nonneg (by positivity) (by linarith)
    have one : (∑ a ∈ Icc 1 x, ∏ p ∈ insert q P, f a p) ≤
        ((q:ℝ)-1)/q * (∑ a ∈ Icc 1 x, ∏ p ∈ P, f a p) + err q := by
      unfold err
      split
      · exact small hs hx hf hq hP pq
      · exact large hs hx hf hq (by omega) hP pq
    rw [prod_insert hzq, sum_insert hzq]
    refine one.trans ?_
    have u := mul_le_mul_of_nonneg_left (ih hP) r0
    have v := mul_le_of_le_one_left ge r1
    linarith only [u,v]

/-- Prime product estimate. Take all primes up to x/log² x and
z about (log x)/10. Mertens gives the main term, the two sums of
errors are of smaller order. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ x ≥ L, ∃ z : ℕ, ∃ P : Finset ℕ,
    2 ≤ z ∧ (∀ q ∈ P, Nat.Prime q) ∧ (∀ q ∈ P, q ≤ x) ∧
    (∏ q ∈ P, q)^16000 ≤ 2^x ∧
    let err := fun q : ℕ => if q ≤ z then
        (↑((q-1) * (∏ p ∈ (range q).filter Nat.Prime, p*(p-1)) * q + 1 : ℕ) : ℝ)
      else (↑(x/q+(q-1) : ℕ) : ℝ)/((q:ℝ)-1)
    x * (∏ p ∈ P, ((p:ℝ)-1)/p) + (∑ p ∈ P, err p) ≤
      562/1000 * (x:ℝ)/Real.log x

/-- Ordinary prime supply and a size budget. Take all primes in (x,4x],
round 0.562 x/log x up for k and round x/log x up for l. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ x ≥ L, ∃ k l : ℕ, ∃ T : Finset ℕ,
    (∀ q ∈ T, Nat.Prime q) ∧ (∀ q ∈ T, x < q ∧ q ≤ 4*x) ∧
    k+l ≤ T.card ∧ 2^x < x^l ∧ 562/1000 * (x:ℝ)/Real.log x ≤ k ∧
    ∀ M : ℕ, M^16000 ≤ 2^x → (M * (4*x)^k)^16 ≤ 2^(13*x)

include hf in
lemma clearDenoms {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) {k : ℕ}
    (h : (∑ a ∈ Icc 1 x, ∏ p ∈ P, f a p) ≤ k) :
    (∑ a ∈ Icc 1 x, ∏ p ∈ P, (if s a % p = 0 then p-1 else p-2)) ≤
      k * ∏ p ∈ P, (p-1) := by
  let d := ∏ p ∈ P, (p-1)
  have eq (a : ℕ) : (∏ p ∈ P, f a p) * (d:ℝ) =
      ((∏ p ∈ P, (if s a % p = 0 then p-1 else p-2) : ℕ) : ℝ) := by
    unfold d
    rw [Nat.cast_prod, Nat.cast_prod, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p ph
    have u := (hp p ph).two_le
    have v : (2:ℝ) ≤ p := by exact_mod_cast u
    rw [hf, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one,
      div_mul_cancel₀ _ (by linarith : (p:ℝ)-1 ≠ 0)]
    simp only [← Nat.dvd_iff_mod_eq_zero]
    split
    · rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      ring
    · rw [Nat.cast_sub u, Nat.cast_ofNat, add_zero]
  have u := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) d)
  rw [sum_mul] at u
  simp_rw [eq] at u
  exact_mod_cast u

theorem main : H1 → H2 → OMA.R_oeis_a264865_R1.H3 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨A+B+4,fun x hx => ?_⟩
  obtain ⟨z,P,hz,hp,up,prod,est⟩ := ha x (by omega)
  obtain ⟨k,l,T,ht,bnd,supply,size,slots,budget⟩ := hb x (by omega)
  refine ⟨k,l,P,T,hp,ht,up,bnd,supply,size,?_,budget _ prod⟩
  let S := fun a : ℕ => 2^x - (2^(x-a)+a)
  let F := fun a q : ℕ => ((q:ℝ) - 2 + (if q ∣ S a then 1 else 0)) / (q-1)
  have e := sieve (x:=x) (s:=S) (f:=F) (fun _ => rfl) (by omega)
    (fun _ _ => rfl) z hz P hp
  exact clearDenoms (s:=S) (f:=F) (fun _ _ => rfl) hp (e.trans (est.trans slots))

end OMA.R_oeis_a264865_R1_H3_R1
