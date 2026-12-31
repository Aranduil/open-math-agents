import OMAReductions.R_oeis_a289111_R1

-- Reduction oeis-a289111.R1.H2.R1 of step oeis-a289111.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a289111_R1_H2_R1

open OMA.S_oeis_a289111

/-
A289111. The paired period-48 obstruction is already minimal.

First check every even center below 24432. Trial division with 256! suffices
for the small witnesses. Nineteen exceptions need later exponents. Two use
explicit Lucas primality certificates, including the exponent 82 at 14022.
This extends the small-range checks of @joce and @flash631.

Next work with the nine prime divisors of 2^48 - 1. A complete cover requires
each of the 96 targets 2^k ± 1 to agree with m modulo one of these primes.
The first four primes 3, 5, 7, 17 together with parity give modulus 3570.
For either sign, the remaining primes 13, 97, 241, 257, 673 can hit at
most 4, 1, 2, 3, 1 positions respectively. This leaves at most eleven
misses per sign and only 27 possible even residues modulo 3570.

The recursive certificate selects a still missed target and tries every prime
that could hit it. In each pair (p,e), e is 1 modulo p and 0 modulo F/p,
where F = 187649984473770 is twice the product of the nine primes. This
gives the next residue by the Chinese remainder theorem. A residue already
at or above 444813635232 cannot extend to a smaller integer.

The two remaining claims are conjectural. The first concerns a single odd
offset after a finite screen on its neighbor. It asks for divisors of
bounded period on an initial segment of the side with more gaps.
Consider odd neighbors at distance two. First sieve out pairs having a
prime or unit shift at exponent at most 1024 on either side. For a
remaining pair with a positive gap count, seek a prime or unit shift on
each side attaining the larger count, allowing exponents past 4096.
The second has only finite gcd tests. No assertion that arbitrary sequences
of composite shifts must have a period-48 cover is used as a lemma.
-/

/-- A one-sided witness problem after a finite screen. For an odd t, count
shifts among the first 4096 with no prime factor of order at most 256.
Take the side with at least as many such gaps. On the other side u, only
the first 1024 compositeness tests are needed. -/
def H1 : Prop :=
  let D := ∏ i ∈ Finset.range 256, ((2:ℕ)^(i+1)-1)
  let gaps := fun t : ℕ =>
    ((Finset.range 4096).filter (fun j => Nat.Coprime ((t:ℤ) - 2^(j+1)).natAbs D)).card
  ∀ t u : ℕ, Odd t → 24431 ≤ t → t < 444813635232 →
    24431 ≤ u → u < 444813635232 → (t + 2 = u ∨ u + 2 = t) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 1024 → Composite ((u:ℤ) - 2^k).natAbs) →
    gaps u ≤ gaps t →
    (∀ k : ℕ, 1 ≤ k → Composite ((t:ℤ) - 2^k).natAbs) → gaps t = 0

/-- A finite sieve using gcd tests only. Paired obstructions for the larger
modulus must already give a cover for period 48 in this range. -/
def H2 : Prop :=
  let D := ∏ i ∈ Finset.range 256, ((2:ℕ)^(i+1)-1)
  let gaps := fun t : ℕ =>
    ((Finset.range 4096).filter (fun j => Nat.Coprime ((t:ℤ) - 2^(j+1)).natAbs D)).card
  ∀ m : ℕ, Even m → 24432 ≤ m → m < 444813635232 →
    gaps (m-1) = 0 → gaps (m+1) = 0 →
    ∀ t ∈ ([m-1,m+1] : List ℕ), ∀ k : ℕ, 1 ≤ k → k ≤ 48 →
      ¬ Nat.Coprime ((t:ℤ) - 2^k).natAbs (2^48-1)

lemma large_cert (p : ℕ) (factors : List ℕ)
    (hp : 1 < p) (hsize : p < 2 ^ 96)
    (hprod : p-1 = factors.prod)
    (hpr : ∀ q ∈ factors, Nat.Prime q)
    (htest :
      let test := (fun n : ℕ =>
        Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
          (fun _ f t => ((f (t/2))^2 * 2^(t%2))%p) 96 n % p)
      test (p-1) = 1 ∧ factors.all (fun q => decide (test ((p-1)/q) ≠ 1)) = true) :
    p.Prime := by
  let f := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ g t => ((g (t/2))^2 * 2^(t%2))%p)
  have hv (b n : ℕ) (hn : n < 2 ^ b) : (Nat.cast (f b n) : ZMod p) = 2^n := by
    induction b generalizing n with
    | zero =>
      rw [pow_zero] at hn
      have eq : n = 0 := by omega
      subst n
      exact Nat.cast_one.trans (pow_zero _).symm
    | succ b ih =>
      rw [pow_succ] at hn
      change (Nat.cast (((f b (n/2))^2 * 2^(n%2))%p) : ZMod p) = _
      rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
        ih _ (by omega), ← pow_mul, ← pow_add]
      congr 1
      omega
  have hiff (n : ℕ) (hn : n < 2^96) :
      (2 : ZMod p)^n = 1 ↔ f 96 n % p = 1 := by
    rw [← hv 96 n hn, ← (Nat.cast_one (R := ZMod p)), ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hp]
  obtain ⟨ha,hb⟩ := htest
  apply lucas_primality p 2 ((hiff _ (by omega)).mpr ha)
  intro q hq hd
  rw [hprod] at hd
  obtain ⟨r,hr,hd⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hq)).mp hd
  have he := ((hpr r hr).eq_one_or_self_of_dvd _ hd).resolve_left hq.ne_one
  subst r
  intro eq
  have hle := Nat.div_le_self (p-1) q
  exact of_decide_eq_true (List.all_eq_true.mp hb q hr) ((hiff _ (by omega)).mp eq)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
lemma first_big : Nat.Prime 4835703278458516698810683 := by
  refine large_cert _ [2,12301,497093,2135563,185156599] (by decide) (by decide) (by decide) ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
lemma second_big : Nat.Prime 2199023240509 := by
  refine large_cert _ [2,2,3,3,3,3,3,7951,284539] (by decide) (by decide) (by decide) ?_ ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
lemma exceptional (m : ℕ) (hm : m ∈ ([4152,4812,4842,5730,8922,10512,12732,13092,14022,14532,15042,17370,18612,20142,20322,20382,20652,21672,24132] : List ℕ)) (h : goodEven m) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (h.2 18 (by decide)).2.2 (show Nat.Prime 257993 by norm_num)
  · exact (h.2 26 (by decide)).2.2 (show Nat.Prime 67104053 by norm_num)
  · exact (h.2 17 (by decide)).1.2 (show Nat.Prime 126229 by norm_num)
  · exact (h.2 21 (by decide)).1.2 (show Nat.Prime 2091421 by norm_num)
  · exact (h.2 17 (by decide)).1.2 (show Nat.Prime 122149 by norm_num)
  · exact (h.2 21 (by decide)).1.2 (show Nat.Prime 2086639 by norm_num)
  · exact (h.2 21 (by decide)).1.2 (show Nat.Prime 2084419 by norm_num)
  · exact (h.2 17 (by decide)).1.2 (show Nat.Prime 117979 by norm_num)
  · exact (h.2 82 (by decide)).2.2 (first_big)
  · exact (h.2 17 (by decide)).1.2 (show Nat.Prime 116539 by norm_num)
  · exact (h.2 41 (by decide)).1.2 (second_big)
  · exact (h.2 25 (by decide)).1.2 (show Nat.Prime 33537061 by norm_num)
  · exact (h.2 17 (by decide)).1.2 (show Nat.Prime 112459 by norm_num)
  · exact (h.2 25 (by decide)).1.2 (show Nat.Prime 33534289 by norm_num)
  · exact (h.2 17 (by decide)).1.2 (show Nat.Prime 110749 by norm_num)
  · exact (h.2 25 (by decide)).1.2 (show Nat.Prime 33534049 by norm_num)
  · exact (h.2 17 (by decide)).1.2 (show Nat.Prime 110419 by norm_num)
  · exact (h.2 18 (by decide)).2.2 (show Nat.Prime 240473 by norm_num)
  · exact (h.2 30 (by decide)).2.2 (show Nat.Prime 1073717693 by norm_num)

lemma trial_small {t : ℕ} (h : Composite t) :
    (if t ≤ 256 then decide (t ≤ 1 ∨ t.Prime)
     else decide (t ≤ 65536 ∧ Nat.gcd t (Nat.factorial 256) = 1)) = false := by
  obtain ⟨ht,hc⟩ := h
  split
  · simp [not_le.mpr ht,hc]
  apply decide_eq_false
  rintro ⟨hle,hg⟩
  have hp := Nat.minFac_prime (by omega : t ≠ 1)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < t) hc
  have hmin : t.minFac ≤ 256 := by nlinarith
  exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.minFac_dvd t) (Nat.dvd_factorial hp.pos hmin))

lemma abs_shift (m k : ℕ) :
    ((m : ℤ) - 2^k + 1).natAbs = m+1 - 2^k + (2^k - (m+1)) ∧
    ((m : ℤ) - 2^k - 1).natAbs = m - (2^k+1) + (2^k+1-m) := by
  have hx : (2:ℤ)^k = ↑((2:ℕ)^k) := by norm_cast
  rw [hx]
  omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma lower24432 (m : ℕ) (h : goodEven m) : 24432 ≤ m := by
  by_contra! hlt
  obtain ⟨j,hj⟩ := h.1
  have hm : m = 2*j := by omega
  let test := fun t : ℕ =>
    if t ≤ 256 then decide (t ≤ 1 ∨ t.Prime)
    else decide (t ≤ 65536 ∧ Nat.gcd t (Nat.factorial 256) = 1)
  let win := fun x : ℕ => (List.range 16).any (fun i =>
      let b := 2^(i+1)
      test (x+1-b + (b-(x+1))) || test (x-(b+1)+(b+1-x))) ||
    decide (x ∈ ([4152,4812,4842,5730,8922,10512,12732,13092,14022,14532,15042,17370,18612,20142,20322,20382,20652,21672,24132] : List ℕ))
  let run := fun j => win (2*j)
  have good : run j = true := by
    have aux (a b : ℕ) (ha : a ≤ j) (hb : j < a+b) : j ∈ List.range' a b :=
      List.mem_range'.mpr ⟨j-a,by omega,by omega⟩
    have hh : j ∈ List.range' 0 3054 ∨ j ∈ List.range' 3054 3054 ∨
        j ∈ List.range' 6108 3054 ∨ j ∈ List.range' 9162 3054 := by
      by_cases h₁ : j < 3054
      · exact Or.inl (aux _ _ (by omega) h₁)
      right
      by_cases h₂ : j < 6108
      · exact Or.inl (aux _ _ (by omega) h₂)
      right
      by_cases h₃ : j < 9162
      · exact Or.inl (aux _ _ (by omega) h₃)
      exact Or.inr (aux _ _ (by omega) (by omega))
    rcases hh with ha|ha|ha|ha <;>
      exact (List.all_eq_true (p := run)).mp (by unfold run win test; decide +kernel) j ha
  change win (2*j) = true at good
  rw [← hm] at good
  unfold win at good
  rw [Bool.or_eq_true] at good
  rcases good with yes | exc
  · obtain ⟨i,_,he⟩ := List.any_eq_true.mp yes
    obtain ⟨h₁,h₂⟩ := h.2 (i+1) (by omega)
    rw [(abs_shift m _).1] at h₁
    rw [(abs_shift m _).2] at h₂
    simp only [test,trial_small h₁,trial_small h₂,Bool.or_false] at he
    contradiction
  exact exceptional m (of_decide_eq_true exc) h

lemma fresh {m q r P p : ℕ}
    (hm : m < 444813635232) (hr : r = m % P) (hp : p.Prime)
    (hf : p ∣ 187649984473770) (he : m % p = q % p)
    (hg : Nat.gcd (q + 187649984473770 - r) P = 1) : ¬ p ∣ P := by
  intro hd
  have hz : q + 187649984473770 ≡ m [MOD p] :=
    ((Nat.modEq_zero_iff_dvd.mpr hf).add_left q).trans (show q ≡ m [MOD p] from he.symm)
  have hle : r ≤ m := hr ▸ Nat.mod_le m P
  have h₁ : r ≡ q + 187649984473770 [MOD p] := by
    apply Nat.ModEq.trans _ hz.symm
    rw [hr]
    exact Nat.mod_mod_of_dvd m hd
  have h₂ := (Nat.modEq_iff_dvd' (by omega : r ≤ q + 187649984473770)).mp h₁
  exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd h₂ hd)

lemma extend_crt {m q r P p e : ℕ}
    (hm : m < 444813635232) (hr : r = m % P)
    (hP : P ∣ 187649984473770) (hp : p.Prime)
    (hf : p ∣ 187649984473770) (hu : 187649984473770 / p ∣ e) (hv : e % p = 1 % p)
    (he : m % p = q % p) (hd : ¬ p ∣ P) :
    (r + e * (q + 187649984473770 - r)) % (P*p) = m % (P*p) ∧
      P*p ∣ 187649984473770 := by
  have hc := hp.coprime_iff_not_dvd.mpr hd
  have hf' := hc.mul_dvd_of_dvd_of_dvd hf hP
  have h₁ : P ∣ e := dvd_trans ((Nat.dvd_div_iff_mul_dvd hf).mpr hf') hu
  have hle : r ≤ m := hr ▸ Nat.mod_le m P
  refine ⟨(Nat.modEq_and_modEq_iff_modEq_mul hc.symm).mp ⟨?_,?_⟩,mul_comm p P ▸ hf'⟩
  · apply Nat.ModEq.trans (((Nat.modEq_zero_iff_dvd.mpr h₁).mul_right
      (q + 187649984473770 - r)).add_left r)
    simp only [zero_mul, add_zero, hr, Nat.ModEq,Nat.mod_mod]
  · apply Nat.ModEq.trans (((show e ≡ 1 [MOD p] from hv).mul_right
      (q + 187649984473770 - r)).add_left r)
    rw [one_mul, Nat.add_sub_of_le (by omega)]
    exact ((Nat.modEq_zero_iff_dvd.mpr hf).add_left q).trans (show q ≡ m [MOD p] from he.symm)

lemma count_missing (qs : List ℕ) (m : ℕ)
    (h : ∀ q ∈ qs, Nat.gcd (q + 187649984473770 - m % 3570) 3570 = 1 →
        m % 13 = q % 13 ∨
        m % 97 = q % 97 ∨
        m % 241 = q % 241 ∨
        m % 257 = q % 257 ∨
        m % 673 = q % 673) :
    qs.countP (fun q => decide (Nat.gcd (q + 187649984473770 - m % 3570) 3570 = 1)) ≤
      qs.countP (fun q => decide (m % 13 = q % 13)) +
      qs.countP (fun q => decide (m % 97 = q % 97)) +
      qs.countP (fun q => decide (m % 241 = q % 241)) +
      qs.countP (fun q => decide (m % 257 = q % 257)) +
      qs.countP (fun q => decide (m % 673 = q % 673)) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq := h q (by simp)
    have htail := ih (fun a ha => h a (List.mem_cons_of_mem q ha))
    simp only [List.countP_cons, decide_eq_true_eq]
    split
    · next e =>
        rcases hq e with h₁|h₁|h₁|h₁|h₁ <;> rw [if_pos h₁] <;> omega
    · omega

lemma initial_hit (m q : ℕ) (hm : m < 444813635232)
    (h : ∃ a ∈ ([(3, 62549994824590),
       (5, 150119987579016),
       (7, 160842843834660),
       (17, 22076468761620),
       (13, 72173070951450),
       (97, 88988652430860),
       (241, 48275099740140),
       (257, 46729957223040),
       (673, 5018870312820)] : List (ℕ × ℕ)), m % a.1 = q % a.1)
    (hg : Nat.gcd (q + 187649984473770 - m % 3570) 3570 = 1) :
    m % 13 = q % 13 ∨
    m % 97 = q % 97 ∨
    m % 241 = q % 241 ∨
    m % 257 = q % 257 ∨
    m % 673 = q % 673 := by
  obtain ⟨a, ha, he⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (fresh hm rfl (show Nat.Prime 3 by decide) (by decide) he hg (by decide))
  · exact False.elim (fresh hm rfl (show Nat.Prime 5 by decide) (by decide) he hg (by decide))
  · exact False.elim (fresh hm rfl (show Nat.Prime 7 by decide) (by decide) he hg (by decide))
  · exact False.elim (fresh hm rfl (show Nat.Prime 17 by decide) (by decide) he hg (by decide))
  all_goals simp only at he
  all_goals tauto

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma cap (qs : List ℕ)
    (ht : qs = ((List.range 48).map (fun j : ℕ => 2 ^ (j+1) + 1)) ∨
          qs = ((List.range 48).map (fun j : ℕ => 2 ^ (j+1) - 1)))
    (m : ℕ) (hm : m < 444813635232)
    (h : ∀ q ∈ qs, ∃ a ∈ ([(3, 62549994824590),
       (5, 150119987579016),
       (7, 160842843834660),
       (17, 22076468761620),
       (13, 72173070951450),
       (97, 88988652430860),
       (241, 48275099740140),
       (257, 46729957223040),
       (673, 5018870312820)] : List (ℕ × ℕ)), m % a.1 = q % a.1) :
    qs.countP (fun q => decide (Nat.gcd (q + 187649984473770 - m % 3570) 3570 = 1)) ≤ 11 := by
  have hcnt := count_missing qs m (fun q hq => initial_hit m q hm (h q hq))
  let valid := fun p b : ℕ =>
    (List.range p).all (fun t => decide ((qs.countP (fun q => decide (t = q % p))) ≤ b))
  have test : (valid 13 4 && valid 97 1 && valid 241 2 && valid 257 3 && valid 673 1) = true := by
    rcases ht with rfl | rfl <;> unfold valid <;> decide +kernel
  have bound (p b : ℕ) (h₁ : 0 < p) (h₂ : valid p b = true) :
      qs.countP (fun q => decide (m % p = q % p)) ≤ b :=
    of_decide_eq_true (List.all_eq_true.mp h₂ (m%p) (List.mem_range.mpr (Nat.mod_lt _ h₁)))
  simp only [Bool.and_eq_true] at test
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := test
  have a := bound _ _ (by decide) h₁
  have b := bound _ _ (by decide) h₂
  have c := bound _ _ (by decide) h₃
  have d := bound _ _ (by decide) h₄
  have e := bound _ _ (by decide) h₅
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
lemma no_cover (m : ℕ) (heven : Even m) (hm : m < 444813635232)
    (h : ∀ q ∈ (((List.range 48).map (fun j : ℕ => 2 ^ (j+1) + 1)) ++ ((List.range 48).map (fun j : ℕ => 2 ^ (j+1) - 1)) : List ℕ),
      ∃ a ∈ ([(3, 62549994824590),
       (5, 150119987579016),
       (7, 160842843834660),
       (17, 22076468761620),
       (13, 72173070951450),
       (97, 88988652430860),
       (241, 48275099740140),
       (257, 46729957223040),
       (673, 5018870312820)] : List (ℕ × ℕ)), m % a.1 = q % a.1) :
    False := by
  let A : List ℕ := ((List.range 48).map (fun j : ℕ => 2 ^ (j+1) + 1))
  let B : List ℕ := ((List.range 48).map (fun j : ℕ => 2 ^ (j+1) - 1))
  let qs := A ++ B
  let L : List (ℕ × ℕ) := [(3, 62549994824590),
       (5, 150119987579016),
       (7, 160842843834660),
       (17, 22076468761620),
       (13, 72173070951450),
       (97, 88988652430860),
       (241, 48275099740140),
       (257, 46729957223040),
       (673, 5018870312820)]
  let ok := fun P r q : ℕ => decide (Nat.gcd (q + 187649984473770 - r) P = 1)
  let step := fun (f : ℕ → ℕ → Bool) (P r : ℕ) =>
    if 444813635232 ≤ r then true else
    qs.any (fun q => ok P r q && L.all (fun a => decide (P % a.1 = 0) ||
        f (P * a.1) ((r + a.2 * (q + 187649984473770 - r)) % (P * a.1))))
  let run : ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ r => decide (444813635232 ≤ r)) (fun _ f => step f)
  have valid : L.all (fun a => decide (a.1.Prime ∧ a.1 ∣ 187649984473770 ∧
      187649984473770 / a.1 ∣ a.2 ∧ a.2 % a.1 = 1 % a.1)) = true := by
    unfold L
    decide +kernel
  have sound (d P r : ℕ) (hP : P ∣ 187649984473770) (hr : r = m % P)
      (test : run d P r = true) : False := by
    have hlt : r < 444813635232 := (show r ≤ m from hr ▸ Nat.mod_le m P).trans_lt hm
    induction d generalizing P r with
    | zero =>
      change decide (444813635232 ≤ r) = true at test
      exact not_le.mpr hlt (of_decide_eq_true test)
    | succ d ih =>
      change step (run d) P r = true at test
      simp only [step,if_neg (not_le.mpr hlt)] at test
      obtain ⟨q,hq,hz⟩ := List.any_eq_true.mp test
      rw [Bool.and_eq_true] at hz
      have hg : Nat.gcd (q + 187649984473770 - r) P = 1 := of_decide_eq_true hz.1
      obtain ⟨a,ha,haq⟩ := h q hq
      have hvalid := List.all_eq_true.mp valid a ha
      obtain ⟨hp,hf,hu,hv⟩ := of_decide_eq_true hvalid
      have hd := fresh hm hr hp hf haq hg
      have hx := extend_crt hm hr hP hp hf hu hv haq hd
      have hu' : ¬P % a.1 = 0 := fun h₁ => hd (Nat.dvd_of_mod_eq_zero h₁)
      have hs := Bool.or_eq_true_iff.mp (List.all_eq_true.mp hz.2 a ha)
      exact ih _ _ hx.2 hx.1 (hs.resolve_left fun e => hu' (of_decide_eq_true e))
        (by rw [hx.1]; exact (Nat.mod_le _ _).trans_lt hm)
  let good := fun r => if A.countP (ok 3570 r) ≤ 11 ∧ B.countP (ok 3570 r) ≤ 11
      then run 6 3570 r else true
  have checked : (List.range 1785).all (fun j => good (2*j)) = true := by
    unfold good run step ok L qs A B
    decide +kernel
  have ha := cap A (Or.inl rfl) m hm (fun q hq => h q (List.mem_append_left _ hq))
  have hb := cap B (Or.inr rfl) m hm (fun q hq => h q (List.mem_append_right _ hq))
  have h0 := Nat.mod_lt m (by decide : 0 < 3570)
  obtain ⟨t,ht⟩ := heven
  have eq : 2 * (m % 3570 / 2) = m % 3570 := by omega
  have v := List.all_eq_true.mp checked (m % 3570 / 2) (List.mem_range.mpr (by omega))
  change good (2 * (m % 3570 / 2)) = true at v
  rw [eq] at v
  unfold good at v
  rw [if_pos ⟨ha,hb⟩] at v
  exact sound 6 3570 _ (by decide) rfl v

lemma recover_cover (m q : ℕ)
    (h : ¬ Nat.Coprime ((m:ℤ) - q).natAbs (2^48-1)) :
    ∃ a ∈ ([(3, 62549994824590),
       (5, 150119987579016),
       (7, 160842843834660),
       (17, 22076468761620),
       (13, 72173070951450),
       (97, 88988652430860),
       (241, 48275099740140),
       (257, 46729957223040),
       (673, 5018870312820)] : List (ℕ × ℕ)), m % a.1 = q % a.1 := by
  by_contra hno
  have cop (p e : ℕ) (hp : p.Prime)
      (ha : (p,e) ∈ ([(3, 62549994824590),
       (5, 150119987579016),
       (7, 160842843834660),
       (17, 22076468761620),
       (13, 72173070951450),
       (97, 88988652430860),
       (241, 48275099740140),
       (257, 46729957223040),
       (673, 5018870312820)] : List (ℕ × ℕ))) :
      Nat.Coprime ((m:ℤ) - q).natAbs p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have he : q ≡ m [MOD p] := Nat.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr hd)
    exact hno ⟨(p,e),ha,he.symm⟩
  have h0 := cop 3 62549994824590 (by norm_num) (by decide)
  have h1 := cop 5 150119987579016 (by norm_num) (by decide)
  have h2 := cop 7 160842843834660 (by norm_num) (by decide)
  have h3 := cop 17 22076468761620 (by norm_num) (by decide)
  have h4 := cop 13 72173070951450 (by norm_num) (by decide)
  have h5 := cop 97 88988652430860 (by norm_num) (by decide)
  have h6 := cop 241 48275099740140 (by norm_num) (by decide)
  have h7 := cop 257 46729957223040 (by norm_num) (by decide)
  have h8 := cop 673 5018870312820 (by norm_num) (by decide)
  apply h
  rw [show (2^48-1 : ℕ) = 3*(3*(5*(7*(17*(13*(97*(241*(257*673)))))))) by decide]
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨h0,h0,h1,h2,h3,h4,h5,h6,h7,h8⟩

theorem main : H1 → H2 → OMA.R_oeis_a289111_R1.H2 := by
  intro hsingle hcollapse m h
  change goodEven m at h
  by_contra! hlt
  have hlo := lower24432 m h
  have he := h.1
  obtain ⟨u,hu⟩ := he
  have htest (t : ℕ) (ht : t ∈ ([m-1,m+1] : List ℕ)) (k : ℕ) (hk : 1 ≤ k) :
      Composite ((t:ℤ) - 2^k).natAbs := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · rw [show ((↑(m-1 : ℕ):ℤ) - 2^k) = (m:ℤ) - 2^k - 1 by omega]
      exact (h.2 k hk).2
    · rw [show ((↑(m+1 : ℕ):ℤ) - 2^k) = (m:ℤ) - 2^k + 1 by omega]
      exact (h.2 k hk).1
  let D := ∏ i ∈ Finset.range 256, ((2:ℕ)^(i+1)-1)
  let gaps := fun t : ℕ =>
    ((Finset.range 4096).filter (fun j => Nat.Coprime ((t:ℤ) - 2^(j+1)).natAbs D)).card
  have gr : gaps (m-1) = 0 ∧ gaps (m+1) = 0 := by
    have left := htest (m-1) (by simp)
    have right := htest (m+1) (by simp)
    rcases le_total (gaps (m-1)) (gaps (m+1)) with le | le
    · have hz : gaps (m+1) = 0 :=
        hsingle (m+1) (m-1) (Nat.odd_iff.mpr (by omega)) (by omega) (by omega)
          (by omega) (by omega) (Or.inr (by omega)) (fun k hk _ => left k hk) le right
      exact ⟨le_antisymm (le.trans (le_of_eq hz)) (Nat.zero_le _), hz⟩
    · have hz : gaps (m-1) = 0 :=
        hsingle (m-1) (m+1) (Nat.odd_iff.mpr (by omega)) (by omega) (by omega)
          (by omega) (by omega) (Or.inl (by omega)) (fun k hk _ => right k hk) le left
      exact ⟨hz, le_antisymm (le.trans (le_of_eq hz)) (Nat.zero_le _)⟩
  have hcov := hcollapse m h.1 hlo hlt gr.1 gr.2
  apply no_cover m h.1 hlt
  intro q hq
  apply recover_cover
  rcases List.mem_append.mp hq with ha | hb
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    have hj' := List.mem_range.mp hj
    have h' := hcov (m-1) (by simp) (j+1) (by omega) (by omega)
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    rwa [show (m:ℤ) - (2^(j+1)+1) = ↑(m-1 : ℕ) - (2:ℤ)^(j+1) by omega]
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    have hj' := List.mem_range.mp hj
    have h' := hcov (m+1) (by simp) (j+1) (by omega) (by omega)
    rw [Nat.cast_sub Nat.one_le_two_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    rwa [show (m:ℤ) - (2^(j+1)-1) = ↑(m+1 : ℕ) - (2:ℤ)^(j+1) by omega]

end OMA.R_oeis_a289111_R1_H2_R1
