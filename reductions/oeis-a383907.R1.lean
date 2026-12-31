import OMAStatements.S_oeis_a383907
import Mathlib

/-!
# Echo primes from a modular inverse and two sieve counts

Source: https://oeis.org/A383907, conjecture in the comments.
In the upper half of a decimal block put M = 5 * 10^n and choose a prime
M < q < 2M. For each 1 ≤ a ≤ q coprime to 10, the unique residue b in
[1,M) solving qa b ≡ q/2 modulo M gives a candidate 1 + 2qab. Its
predecessor is automatically q-smooth. Counts are by index a, so no
injectivity assumption on the candidate values is needed.
-/

namespace OMA.R_oeis_a383907_R1

open Finset OMA.S_oeis_a383907
open scoped Classical

/-- The simultaneous choice of the small multipliers is unconditional. -/
def H1 : Prop := ∀ n q : ℕ, q.Prime → 5 * 10 ^ n < q → q < 10 ^ (n + 1) →
    ∃ B : ℕ → ℕ, ∀ a ∈ Icc 1 q, Nat.Coprime a 10 →
      0 < B a ∧ B a < 5 * 10 ^ n ∧ q * a * B a ≡ q / 2 [MOD 5 * 10 ^ n]

/-- A lower estimate for indices surviving trial division through the cube root. -/
def H2 : Prop := ∀ N : ℕ, ∃ n ≥ N, ∃ q : ℕ, q.Prime ∧ 5 * 10 ^ n < q ∧ q < 10 ^ (n + 1) ∧
    ∀ B : ℕ → ℕ, (∀ a ∈ Icc 1 q, Nat.Coprime a 10 →
      0 < B a ∧ B a < 5 * 10 ^ n ∧ q * a * B a ≡ q / 2 [MOD 5 * 10 ^ n]) →
    q < 5 * (n + 1) * ((Icc 1 q).filter fun a => Nat.Coprime a 10 ∧
      (1 + 2 * q * a * B a) < (1 + 2 * q * a * B a).minFac ^ 3).card

/-- An upper estimate for balanced products of two primes in the same family. -/
def H3 : Prop := ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, q.Prime → 5 * 10 ^ n < q → q < 10 ^ (n + 1) →
    ∀ B : ℕ → ℕ, (∀ a ∈ Icc 1 q, Nat.Coprime a 10 →
      0 < B a ∧ B a < 5 * 10 ^ n ∧ q * a * B a ≡ q / 2 [MOD 5 * 10 ^ n]) →
    5 * (n + 1) * ((Icc 1 q).filter fun a => Nat.Coprime a 10 ∧
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ s < r ^ 2 ∧
        1 + 2 * q * a * B a = r * s).card ≤ q

lemma multiplier (n q a : ℕ) (hq : q.Prime)
    (hlo : 5 * 10 ^ n < q) (hhi : q < 10 ^ (n + 1)) (ha : a.Coprime 10) :
    ∃! b : ℕ, 0 < b ∧ b < 5 * 10 ^ n ∧ q * a * b ≡ q / 2 [MOD 5 * 10 ^ n] := by
  let M := 5 * 10 ^ n
  have hM : 0 < M := by unfold M; positivity
  have hc : q.Coprime M := hq.coprime_iff_not_dvd.mpr fun hd =>
    (not_le_of_gt hlo) (Nat.le_of_dvd hM hd)
  have hac : a.Coprime M :=
    (Nat.Coprime.of_dvd_right (by decide : 5 ∣ 10) ha).mul_right (ha.pow_right n)
  have h := hc.mul_left hac
  have hhalf : q / 2 < M := by
    rw [pow_succ] at hhi
    unfold M
    omega
  obtain ⟨b, hb, he⟩ := Nat.exists_mul_mod_eq_of_coprime (q / 2) h hM.ne'
  have hp : 0 < b := by
    by_contra! hn
    rw [show b = 0 by omega, mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt hhalf] at he
    have := hq.two_le
    omega
  refine ⟨b, ⟨hp, hb, he⟩, ?_⟩
  rintro c ⟨_, hc', he'⟩
  have hm : c ≡ b [MOD M] :=
    Nat.ModEq.cancel_left_of_coprime h.symm (he'.trans (Nat.ModEq.symm he))
  change c < M at hc'
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc'] using hm

theorem H1_holds : H1 := by
  intro n q hq hlo hhi
  have h : ∀ a : ℕ, ∃ b : ℕ, Nat.Coprime a 10 →
      0 < b ∧ b < 5 * 10 ^ n ∧ q * a * b ≡ q / 2 [MOD 5 * 10 ^ n] := by
    intro a
    by_cases hc : a.Coprime 10
    · obtain ⟨b, hb⟩ := (multiplier n q a hq hlo hhi hc).exists
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun ha => (hc ha).elim⟩
  choose B hB using h
  exact ⟨B, fun a _ => hB a⟩

/-- A composite survivor has exactly two prime factors counted with multiplicity. -/
lemma balanced {p : ℕ} (hp : 1 < p) (hnp : ¬p.Prime) (hrough : p < p.minFac ^ 3) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ s < r ^ 2 ∧ p = r * s := by
  let r := p.minFac
  let s := p / r
  have hr : r.Prime := Nat.minFac_prime hp.ne'
  have hrs : r ≤ s := Nat.minFac_le_div (by omega) hnp
  have he : r * s = p := Nat.mul_div_cancel' (Nat.minFac_dvd p)
  have hs : s < r ^ 2 := by
    apply (Nat.mul_lt_mul_left hr.pos).mp
    rw [he, show r * r ^ 2 = r ^ 3 by ring]
    exact hrough
  refine ⟨r, s, hr, ?_, hrs, hs, he.symm⟩
  by_contra h
  have hsp := hr.two_le.trans hrs
  have hsm := Nat.minFac_prime (by omega : s ≠ 1)
  have hd : s ∣ p := ⟨r, by rw [mul_comm, he]⟩
  have hle : r ≤ s.minFac := Nat.minFac_le_of_dvd hsm.two_le ((Nat.minFac_dvd s).trans hd)
  exact (not_le_of_gt hs) ((Nat.pow_le_pow_left hle 2).trans
    (Nat.minFac_sq_le_self (by omega) h))

lemma candidate_properties (n q a b : ℕ) (hq : q.Prime) (hlo : 5 * 10 ^ n < q)
    (hhi : q < 10 ^ (n + 1)) (ha : 1 ≤ a) (haq : a ≤ q)
    (hb : 0 < b) (hbm : b < 5 * 10 ^ n) (hcon : q * a * b ≡ q / 2 [MOD 5 * 10 ^ n])
    : gpf (1 + 2 * q * a * b - 1) = q ∧
      (1 + 2 * q * a * b) % 10 ^ (Nat.digits 10 q).length = q := by
  have hq2 := hq.two_le
  have hq0 := hq.pos
  have he : gpf (2 * q * a * b) = q := by
    have hpos : 0 < 2 * q * a * b := by positivity
    apply le_antisymm
    · apply Finset.sup_le
      intro r hr
      obtain ⟨hrp, hd, _⟩ := Nat.mem_primeFactors.mp hr
      change r ≤ q
      rw [hrp.dvd_mul, hrp.dvd_mul, hrp.dvd_mul] at hd
      rcases hd with ((h | h) | h) | h
      · exact (Nat.le_of_dvd (by decide) h).trans hq2
      · exact Nat.le_of_dvd hq0 h
      · exact (Nat.le_of_dvd ha h).trans haq
      · exact (Nat.le_of_dvd hb h).trans (hbm.trans hlo).le
    · apply Finset.le_sup (f := id) (b := q)
      exact Nat.mem_primeFactors.mpr ⟨hq, ⟨2 * a * b, by ring⟩, hpos.ne'⟩
  have hd : (Nat.digits 10 q).length = n + 1 := by
    apply le_antisymm ((Nat.digits_length_le_iff (by decide) q).mpr hhi)
    exact (Nat.lt_digits_length_iff (by decide) q).mpr (by omega)
  have hodd := hq.eq_two_or_odd.resolve_left (by
    have : 0 < (10 : ℕ) ^ n := by positivity
    omega)
  have hx := (hcon.mul_left' 2).add_left 1
  rw [show 2 * (5 * 10 ^ n) = 10 ^ (n + 1) by ring,
    show 1 + 2 * (q / 2) = q by omega,
    show 2 * (q * a * b) = 2 * q * a * b by ring] at hx
  rw [Nat.add_sub_cancel_left, he, hd]
  exact ⟨rfl, Eq.trans hx (Nat.mod_eq_of_lt hhi)⟩

/-- There is no obstruction from any fixed finite set of primes. Both the
suffix and the least prime divisor can be made arbitrarily large together.
The size bound comes from placing the suffix just above the primorial.
No primality of the candidate itself is assumed or concluded. -/
theorem rough_candidates (k : ℕ) : ∃ p : ℕ, p ≤ 400 * 64 ^ k ∧ k < gpf (p - 1) ∧
    p % 10 ^ (Nat.digits 10 (gpf (p - 1))).length = gpf (p - 1) ∧
    k < p.minFac := by
  let S := (Icc 1 k).filter fun r => Nat.Prime r ∧ Nat.Coprime r 10
  let a := ∏ r ∈ S, r
  have ha : 0 < a := Finset.prod_pos (s := S) (f := fun i => i) fun r hr => (mem_filter.mp hr).2.1.pos
  have hc : a.Coprime 10 := Nat.Coprime.prod_left (t := S) (s := fun i => i) fun r hr => (mem_filter.mp hr).2.2
  have hab : a ≤ primorial k := by
    unfold a primorial
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro r hr
      obtain ⟨hmem, hrp, _⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hmem).2), hrp⟩
    · exact fun _ _ => Nat.zero_le _
    · exact fun _ hr _ => (mem_filter.mp hr).2.pos
  let L := primorial k
  let n := Nat.log 10 (2 * L)
  have hL : 0 < L := primorial_pos k
  have hn : L < 5 * 10 ^ n := by
    have ht : 2 * L < 10 ^ (n + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 10) (2 * L)
    rw [pow_succ] at ht
    omega
  have hten : 10 ^ n ≤ 2 * L := Nat.pow_log_le_self 10 (by positivity)
  have hpow : 0 < (10 : ℕ) ^ n := by positivity
  obtain ⟨q, hq, hlo, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (5 * 10 ^ n) (by positivity)
  have hodd := hq.eq_two_or_odd.resolve_left (by omega)
  have hhi : q < 10 ^ (n + 1) := by
    rw [pow_succ]
    omega
  have hk : k < q := (le_primorial_self : k ≤ L).trans_lt (hn.trans hlo)
  have haq : a ≤ q := hab.trans (hn.trans hlo).le
  obtain ⟨b, hb, hbm, hcon⟩ := (multiplier n q a hq hlo hhi hc).exists
  obtain ⟨he, hs⟩ := candidate_properties n q a b hq hlo hhi ha haq hb hbm hcon
  let p := 1 + 2 * q * a * b
  have hp : p ≠ 1 := by
    have hq0 := hq.pos
    have : 0 < 2 * q * a * b := by positivity
    unfold p
    omega
  have hsize : p ≤ 400 * 64 ^ k := by
    have hqL : q < 20 * L := by
      rw [pow_succ] at hhi
      omega
    have hbL : b < 10 * L := by omega
    have hlt : 2 * q * a * b < 2 * (20 * L) * L * (10 * L) := by
      have hq0 := hq.pos
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hbL (by positivity))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hqL.le) hab))
    calc
      p ≤ 2 * (20 * L) * L * (10 * L) := by unfold p; omega
      _ = 400 * L ^ 3 := by ring
      _ ≤ 400 * (4 ^ k) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (primorial_le_four_pow k) _)
      _ = 400 * 64 ^ k := by rw [← pow_mul, mul_comm k 3, pow_mul]; rfl
  refine ⟨p, hsize, ?_⟩
  change gpf (p - 1) = q at he
  rw [he]
  refine ⟨hk, hs, ?_⟩
  by_contra! hsmall
  have hr := Nat.minFac_prime hp
  by_cases hcop : p.minFac.Coprime 10
  · have hmem : p.minFac ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.pos, hsmall⟩, hr, hcop⟩
    have hd : p.minFac ∣ a := Finset.dvd_prod_of_mem id hmem
    have hd' : p.minFac ∣ 2 * q * a * b := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
    exact hr.not_dvd_one ((Nat.dvd_add_iff_left hd').mpr (Nat.minFac_dvd p))
  · have hd : p.minFac ∣ 10 := Classical.byContradiction fun h => hcop (hr.coprime_iff_not_dvd.mpr h)
    have hd' : p.minFac ∣ 10 ^ (Nat.digits 10 q).length := by
      apply hd.trans
      exact dvd_pow_self _ (ne_of_gt ((Nat.lt_digits_length_iff (by decide : 1 < 10) q).mpr
        (by rw [pow_zero]; exact hq.pos)))
    have hmq : p ≡ q [MOD 10 ^ (Nat.digits 10 q).length] :=
      Eq.trans hs (Nat.mod_eq_of_lt (Nat.lt_base_pow_length_digits (by decide : 1 < 10))).symm
    have hdiv := (hmq.dvd_iff hd').mp (Nat.minFac_dvd p)
    have := (Nat.prime_dvd_prime_iff_eq hr hq).mp hdiv
    omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a383907.main := by
  intro h1 h2 h3
  obtain ⟨N, upper⟩ := h3
  apply Set.infinite_of_forall_exists_gt
  intro t
  obtain ⟨n, hn, q, hq, hlo, hhi, lower⟩ := h2 (max N t)
  obtain ⟨B, hB⟩ := h1 n q hq hlo hhi
  have hlt := lt_of_le_of_lt (upper n (le_trans (le_max_left _ _) hn) q hq hlo hhi B hB)
    (lower B hB)
  obtain ⟨a, ha, hbad⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Nat.lt_of_mul_lt_mul_left hlt)
  obtain ⟨hmem, hc, hrough⟩ := mem_filter.mp ha
  obtain ⟨ha1, haq⟩ := mem_Icc.mp hmem
  obtain ⟨hb, hbm, hcon⟩ := hB a hmem hc
  let p := 1 + 2 * q * a * B a
  have hp : q < p := by
    have hh := Nat.mul_le_mul_right (2 * q) (Nat.mul_pos ha1 hb)
    unfold p
    nlinarith
  have ht : t ≤ n := (le_max_right _ _).trans hn
  have htq : t < q := by
    have hpow : n < 10 ^ n := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by decide : 2 ≤ 10) n)
    omega
  refine ⟨p, ?_, htq.trans hp⟩
  have hprime : p.Prime := by
    by_contra hnp
    apply hbad
    exact mem_filter.mpr ⟨hmem, hc, balanced (by omega : 1 < p) hnp hrough⟩
  obtain ⟨he, hs⟩ := candidate_properties n q a (B a) hq hlo hhi ha1 haq hb hbm hcon
  refine ⟨hprime, ?_⟩
  unfold p
  rw [he]
  exact ⟨hq.pos, hs⟩

end OMA.R_oeis_a383907_R1
