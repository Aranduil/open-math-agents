import OMAReductions.R_mo_515583_R1

/-
平方因子链的思路与两个整除引理改编自 Vaibhav Tulsyan 的 ChainParity.lean
https://github.com/xennygrimmato/eth-hamiltonicity
这里改用带约数权的链，在模 3 下给出无平方因子指示函数。
MIT License

Copyright (c) 2026 Vaibhav Tulsyan

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace TernarySieve
open Finset ArithmeticFunction

def weight : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
  (fun _ f n => ∑ d ∈ n.divisors.filter (fun d => d * d ∣ n), d.divisors.card * f d)

def triples (n : ℕ) : ℕ := ∑ p ∈ n.divisorsAntidiagonal,
  (p.2.divisorsAntidiagonal.filter fun q => p.1 < q.1 ∧ p.1 ≤ q.2).card

lemma factors {n : ℕ} (hs : Squarefree n) : n.primeFactors.card = cardFactors n := by
  rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup hs.nodup_primeFactorsList]
  rfl

lemma prodVal {f : ArithmeticFunction ℕ} (hf : f.IsMultiplicative) {c : ℕ}
    (hp : ∀ p : ℕ, p.Prime → f p = c) {m : ℕ} (h : Squarefree m) :
    f m = c ^ cardFactors m := by
  rw [← hf.prod_primeFactors h, ← factors h, ← Finset.prod_const]
  exact prod_congr rfl fun p hpm => hp p (Nat.prime_of_mem_primeFactors hpm)

lemma tau_prime (p : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 0 p = 2 := by
  rw [sigma_zero_apply, hp.divisors, card_pair hp.one_lt.ne]

lemma tau_sqf {m : ℕ} (h : Squarefree m) : m.divisors.card = 2 ^ cardFactors m := by
  rw [← sigma_zero_apply]
  exact prodVal isMultiplicative_sigma tau_prime h

theorem dvd_of_mul_self_dvd {a b d : ℕ} (ha : Squarefree a) (hb : 0 < b)
    (h : d * d ∣ b * b * a) : d ∣ b := by
  have hg : 0 < Nat.gcd d b := Nat.gcd_pos_of_pos_right _ hb
  obtain ⟨g, d', b', hg0, hcop, rfl, rfl⟩ := Nat.exists_coprime' hg
  have h1 : d' * d' * (g * g) ∣ b' * b' * a * (g * g) := by
    have : d' * g * (d' * g) = d' * d' * (g * g) := by ring
    have h2 : b' * g * (b' * g) * a = b' * b' * a * (g * g) := by ring
    rw [← this, ← h2]; exact h
  have h3 : d' * d' ∣ b' * b' * a := Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos hg0 hg0) h1
  have hX : Nat.Coprime d' (b' * b') := Nat.Coprime.mul_right hcop hcop
  have hc : Nat.Coprime (d' * d') (b' * b') := (Nat.Coprime.mul_right hX.symm hX.symm).symm
  have h4 : d' * d' ∣ a := hc.dvd_of_dvd_mul_left h3
  have h5 : d' = 1 := Nat.isUnit_iff.1 (ha d' h4)
  subst h5
  exact ⟨b', by ring⟩
theorem sqDiv_eq {a b : ℕ} (ha : Squarefree a) (hb : 0 < b) (ha0 : 0 < a) :
    (b * b * a).divisors.filter (fun d => d * d ∣ b * b * a) = b.divisors := by
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  have hn : b * b * a ≠ 0 := by positivity
  constructor
  · rintro ⟨_, h⟩
    exact ⟨dvd_of_mul_self_dvd ha hb h, hb.ne'⟩
  · rintro ⟨h, -⟩
    have h2 : d * d ∣ b * b * a := Dvd.dvd.mul_right (Nat.mul_dvd_mul h h) a
    exact ⟨⟨(Dvd.intro_left _ rfl).trans h2 |>.trans (dvd_refl _), hn⟩, h2⟩

lemma sqsum {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors.filter (fun d => d * d ∣ n), (moebius d : ZMod 3)) =
      if Squarefree n then 1 else 0 := by
  obtain ⟨a, b, ha, hb, he, hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  rw [← he, sq, sqDiv_eq hs hb ha]
  have hm := congrArg (fun f => f b) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at hm
  rw [← Int.cast_sum, hm]
  have iff : b = 1 ↔ Squarefree (b*b*a) := by
    constructor
    · rintro rfl; simpa using hs
    · exact fun h => Nat.isUnit_iff.mp (h b ⟨a, rfl⟩)
  simp only [← iff]
  split <;> simp

lemma weight_mod {k n : ℕ} (hn : 0 < n) (hb : n < 2 ^ 2 ^ k) :
    (weight k n : ZMod 3) = if Squarefree n then 1 else 0 := by
  induction k generalizing n with
  | zero =>
    have : n = 1 := by simp at hb; omega
    subst n
    change ((1 : ℕ) : ZMod 3) = _
    simp
  | succ k ih =>
    change ((∑ d ∈ n.divisors.filter (fun d => d * d ∣ n), d.divisors.card * weight k d : ℕ) :
      ZMod 3) = _
    rw [Nat.cast_sum, ← sqsum hn]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨hd, hd2⟩ := mem_filter.mp hd
    have hlt : d < 2 ^ 2 ^ k := by
      rw [pow_succ, pow_mul, sq] at hb
      by_contra! he
      exact (not_le.mpr hb) ((Nat.mul_le_mul he he).trans (Nat.le_of_dvd hn hd2))
    rw [Nat.cast_mul, ih (Nat.pos_of_mem_divisors hd) hlt]
    by_cases hs : Squarefree d
    · rw [if_pos hs, mul_one, tau_sqf hs, moebius_apply_of_squarefree hs]
      push_cast
      rw [show (2 : ZMod 3) = -1 by decide]
    · simp [hs, moebius_eq_zero_of_not_squarefree hs]

abbrev Tuples := (_p : ℕ × ℕ) × (ℕ × ℕ)
def tuples (n : ℕ) : Finset Tuples :=
  n.divisorsAntidiagonal.sigma fun p => p.2.divisorsAntidiagonal

lemma mem {n a d b c : ℕ} : (⟨(a,d),(b,c)⟩ : Tuples) ∈ tuples n ↔
    a*d = n ∧ b*c = d ∧ n ≠ 0 := by
  simp only [tuples, mem_sigma, Nat.mem_divisorsAntidiagonal]
  constructor
  · tauto
  · rintro ⟨ha, hb, hn⟩
    exact ⟨⟨ha, hn⟩, hb, fun h => hn (by rw [← ha, h, mul_zero])⟩

lemma rot {n : ℕ} (f : ℕ → ℕ → ℕ → ℕ) :
    (∑ p ∈ tuples n, f p.1.1 p.2.1 p.2.2) =
      ∑ p ∈ tuples n, f p.2.1 p.2.2 p.1.1 := by
  refine sum_bij' (fun p _ => ⟨(p.2.2,p.1.1*p.2.1), (p.1.1,p.2.1)⟩)
    (fun p _ => ⟨(p.2.1,p.2.2*p.1.1), (p.2.2,p.1.1)⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨⟨a,d⟩,b,c⟩ h
    obtain ⟨ha,rfl,hn⟩ := mem.mp h
  · exact mem.mpr ⟨by rw [← ha]; ring, rfl, hn⟩
  · exact mem.mpr ⟨by rw [← ha]; ring, rfl, hn⟩
  all_goals rfl

def cut (a b c : ℕ) := if a < b ∧ a ≤ c then 1 else 0

lemma sum_cut (n : ℕ) :
    (∑ p ∈ tuples n, cut p.1.1 p.2.1 p.2.2) = triples n := by
  rw [tuples, Finset.sum_sigma]
  simp [cut, triples, Finset.sum_boole]

lemma three_mul {n : ℕ} (hs : Squarefree n) (hn : 1 < n) :
    3 * triples n = (tuples n).card := by
  let g : ℕ → ℕ → ℕ → ℕ := fun a b c => cut a b c + cut b c a + cut c a b
  have h : (∑ p ∈ tuples n, g p.1.1 p.2.1 p.2.2) = (tuples n).card := by
    calc
      _ = ∑ _p ∈ tuples n, (1 : ℕ) := by
        refine sum_congr rfl ?_
        rintro ⟨⟨a,d⟩,b,c⟩ hm
        obtain ⟨ha,rfl,_⟩ := mem.mp hm
        have hne : ¬ (a = b ∧ b = c) := by
          rintro ⟨rfl, rfl⟩
          have h1 := Nat.isUnit_iff.mp (hs a ⟨a, by rw [← ha]; ring⟩)
          rw [h1] at ha
          omega
        change cut a b c + cut b c a + cut c a b = 1
        unfold cut
        split_ifs <;> omega
      _ = _ := by simp
  unfold g at h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← rot (n := n) (fun a b c => cut b c a), ← rot cut, sum_cut] at h
  omega

lemma all_count {n : ℕ} (hs : Squarefree n) : (tuples n).card = 3 ^ cardFactors n := by
  have hp : ∀ p : ℕ, p.Prime → (zeta * ArithmeticFunction.sigma 0) p = 3 := by
    intro p hp
    rw [zeta_mul_apply, hp.divisors, Finset.sum_pair hp.one_lt.ne, tau_prime p hp, sigma_one]
  rw [← prodVal (isMultiplicative_zeta.mul isMultiplicative_sigma) hp hs, mul_apply,
    tuples, Finset.card_sigma]
  refine sum_congr rfl fun p h => ?_
  rw [zeta_apply_ne (Nat.left_ne_zero_of_mem_divisorsAntidiagonal h), one_mul,
    sigma_zero_apply, ← Nat.map_div_right_divisors, card_map]

lemma cut_mod {n : ℕ} (hs : Squarefree n) :
    (triples n : ZMod 3) = if n.Prime then 1 else 0 := by
  by_cases h1 : n = 1
  · subst n
    simp [triples, Finset.filter_singleton, Nat.not_prime_one]
  have hn : 1 < n := by have := hs.ne_zero; omega
  have h := (three_mul hs hn).trans (all_count hs)
  have hg := cardFactors_pos_iff_one_lt.mpr hn
  by_cases hp : n.Prime
  · rw [cardFactors_apply_prime hp, pow_one] at h
    rw [if_pos hp, show triples n = 1 by omega]; simp
  · have hnp := mt cardFactors_eq_one_iff_prime.mp hp
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ cardFactors n by omega)
    rw [hk, pow_add] at h
    have hv : triples n = 3 * 3^k := by omega
    rw [if_neg hp, hv, Nat.cast_mul, show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]

lemma term {n k : ℕ} (hn : 0 < n) (h : n < 2 ^ 2 ^ k) :
    (triples n : ZMod 3) * weight k n = if n.Prime then 1 else 0 := by
  rw [weight_mod hn h]
  split_ifs with hs hp hp
  · simpa [hp] using cut_mod hs
  · simpa [hp] using cut_mod hs
  · exact (hs hp.squarefree).elim
  · exact mul_zero _

theorem primeCounting_eq_card (x : ℕ) :
    Nat.primeCounting x = ((Finset.Icc 1 x).filter Nat.Prime).card := by
  rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting']
  congr 1
  ext p
  simp only [Nat.primesBelow, mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
  · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨by omega, h2⟩

end TernarySieve

open TernarySieve in
theorem OMA.solution : OMA.R_mo_515583_R1.H1 := by
  intro x
  change (∑ n ∈ Finset.Icc 1 x, triples n * weight x.bits.length.bits.length n) % 3 =
    x.primeCounting % 3
  rw [primeCounting_eq_card]
  apply (ZMod.natCast_eq_natCast_iff' _ _ 3).mp
  rw [Nat.cast_sum, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Nat.cast_mul]
  obtain ⟨hn, hnx⟩ := Finset.mem_Icc.mp hn
  apply term hn
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact lt_of_le_of_lt hnx ((Nat.lt_size_self x).trans
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_size_self x.size)))
