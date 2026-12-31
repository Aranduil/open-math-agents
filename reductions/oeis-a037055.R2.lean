import OMAStatements.S_oeis_a037055
import Mathlib

-- Credit: @sunidhiashtekar
namespace OMA.R_oeis_a037055_R2
open OMA.S_oeis_a037055

lemma rep_succ (n : ℕ) : (Nat.ofDigits 10 (List.replicate (n+1) 1)) = 1 + 10 * (Nat.ofDigits 10 (List.replicate n 1)) := by
  simp [List.replicate_succ, Nat.ofDigits_cons]

lemma rep_pos {n : ℕ} (hn : 0 < n) : 0 < (Nat.ofDigits 10 (List.replicate n 1)) := by
  cases n <;> simp_all [rep_succ]

lemma digits_value (n d : ℕ) : Nat.ofDigits 10 (List.replicate n d) = d * (Nat.ofDigits 10 (List.replicate n 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih, rep_succ]; ring

private lemma prefix_digits (n t : ℕ) (ht : t < 10^n) :
    Nat.digits 10 (t + 10^n) = Nat.digitsAppend 10 n t ++ [1] := by
  have hl := (Nat.digits_length_le_iff (by decide : 1 < 10) t).mpr ht
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (n := t) (m := 1)
    (k := n - (Nat.digits 10 t).length) (by decide) (by decide)
  have eqn : (Nat.digits 10 t).length + (n - (Nat.digits 10 t).length) = n := by omega
  simpa only [Nat.digitsAppend, eqn, mul_one, show Nat.digits 10 1 = [1] by decide] using h.symm

/-- Below twice 10^n the only possible competing primes start with one and
end in a constant block of threes, sevens, or nines. -/
theorem classify {n p d : ℕ} (hn : 1 < n) (hp : p.Prime) (hd : d < 10)
    (hc : (Nat.digits 10 p).count d = n) (h1 : d ≠ 1) (hbound : p < 2*10^n) :
    (d = 3 ∨ d = 7 ∨ d = 9) ∧ p = 10^n + d * (Nat.ofDigits 10 (List.replicate n 1)) := by
  have hwide : 10^n ≤ p := by
    by_contra! small
    have hl := (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr small
    have hlow := List.count_le_length (a := d) (l := Nat.digits 10 p)
    have hall := List.replicate_count_eq_of_count_eq_length (by omega :
      (Nat.digits 10 p).count d = (Nat.digits 10 p).length)
    rw [hc] at hall
    have he : p = d * (Nat.ofDigits 10 (List.replicate n 1)) := by rw [← digits_value, hall, Nat.ofDigits_digits]
    have hrep : 1 < (Nat.ofDigits 10 (List.replicate n 1)) := by
      cases n with
      | zero => omega
      | succ k => rw [rep_succ]; have := rep_pos (n := k) (by omega); omega
    rw [he, Nat.prime_mul_iff] at hp
    rcases hp with h | h <;> omega
  let t := p - 10^n
  have ht : t < 10^n := by dsimp [t]; omega
  have hpt : p = t + 10^n := by dsimp [t]; omega
  rw [hpt, prefix_digits _ _ ht] at hc
  simp [Ne.symm h1] at hc
  have hl := Nat.length_digitsAppend (by decide : 1 < 10) n ht
  have hall := List.replicate_count_eq_of_count_eq_length (by omega :
    (Nat.digitsAppend 10 n t).count d = (Nat.digitsAppend 10 n t).length)
  rw [hc] at hall
  have he : t = d * (Nat.ofDigits 10 (List.replicate n 1)) := by
    rw [← digits_value, hall, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero,
      Nat.ofDigits_digits]
  have eqp : p = 10^n + d * (Nat.ofDigits 10 (List.replicate n 1)) := by omega
  refine ⟨?_,eqp⟩
  cases n with
  | zero => omega
  | succ k =>
    have big : 10 < p := by
      have hpow : (10:ℕ)^2 ≤ 10^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have n2 := hp.eq_one_or_self_of_dvd 2
    have n5 := hp.eq_one_or_self_of_dvd 5
    rw [pow_succ, rep_succ] at eqp
    have hn2 : ¬ 2 ∣ p := fun h => by rcases n2 h with h | h <;> omega
    have hn5 : ¬ 5 ∣ p := fun h => by rcases n5 h with h | h <;> omega
    interval_cases d <;> omega


lemma rep_identity (n : ℕ) : 9 * (Nat.ofDigits 10 (List.replicate n 1)) + 1 = 10^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [rep_succ, pow_succ, ← ih]; ring

lemma even_threes {k : ℕ} (hk : 0 < k) : ¬(10^(2*k) + 3 * (Nat.ofDigits 10 (List.replicate (2*k) 1))).Prime := by
  intro hp
  let a := 10^k - 1
  have ht : 10 ≤ (10:ℕ)^k := by simpa using Nat.pow_le_pow_right (n := 10) (by decide) hk
  have ha : 10^k = a+1 := by dsimp [a]; omega
  have hs : (10:ℕ)^(2*k) = (a+1)^2 := by rw [Nat.mul_comm 2 k, pow_mul, ha]
  let p := 10^(2*k) + 3 * (Nat.ofDigits 10 (List.replicate (2*k) 1))
  have hf : 3*p = (2*a+1)*(2*a+3) := by
    have := rep_identity (2*k)
    dsimp [p]; rw [hs] at *; nlinarith
  have hp' : p.Prime := hp
  have ha9 : 9 ≤ a := by omega
  have hsquare := Nat.mul_le_mul ha9 ha9
  have hgt : 2*a+3 < p := by
    dsimp [p]
    rw [hs, show (a+1)^2 = a*a+2*a+1 by ring]
    omega
  have hd : p ∣ (2*a+1)*(2*a+3) := ⟨3, by rw [← hf, Nat.mul_comm]⟩
  rcases hp'.dvd_mul.mp hd with h | h
  · have := Nat.le_of_dvd (by positivity) h; omega
  · have := Nat.le_of_dvd (by positivity) h; omega

/-- A single prime below the first rival settles a length independently of
the values of either minimum. -/
theorem under_first_rival {n p : ℕ} (hn : 1 < n)
    (hex : ∃ q < 10^n + 3 * (Nat.ofDigits 10 (List.replicate n 1)), q.Prime ∧ hasNDigits1 n q) :
    IsLeast {q : ℕ | q.Prime ∧ hasNDigits1 n q} p ↔
      IsLeast {q : ℕ | q.Prime ∧ hasSomeDigitNTimes n q} p := by
  obtain ⟨s, hs, hsp, hsc⟩ := hex
  have hrep := rep_identity n
  have hsmall {v : ℕ} (hv : v ≤ s) (hvp : v.Prime) (hvc : hasSomeDigitNTimes n v) :
      hasNDigits1 n v := by
    obtain ⟨d,hd,hc⟩ := hvc
    by_cases he : d = 1
    · subst d; exact hc
    obtain ⟨hd',eqv⟩ := classify hn hvp hd hc he (by omega)
    have h3 : 3 ≤ d := by omega
    have := Nat.mul_le_mul_right ((Nat.ofDigits 10 (List.replicate n 1))) h3
    omega
  have incl {v : ℕ} (hv : hasNDigits1 n v) : hasSomeDigitNTimes n v :=
    ⟨1,by decide,hv⟩
  constructor
  · intro h
    have hps : p ≤ s := h.2 (show s ∈ _ from ⟨hsp,hsc⟩)
    refine ⟨⟨h.1.1,incl h.1.2⟩,?_⟩
    intro v hv
    by_contra! hlt
    have := h.2 (show v ∈ _ from ⟨hv.1, hsmall (by omega) hv.1 hv.2⟩)
    omega
  · intro h
    have hps : p ≤ s := h.2 (show s ∈ _ from ⟨hsp,incl hsc⟩)
    exact ⟨⟨h.1.1,hsmall hps h.1.1 h.1.2⟩,fun v hv => h.2 ⟨hv.1,incl hv.2⟩⟩

/-- The three possible short rivals must each admit a smaller repeated-digit prime.
For the block of threes only odd lengths need to be tested. -/
def H1 : Prop := ∀ n d : ℕ, 1 < n → (d = 3 ∨ d = 7 ∨ d = 9) →
    (d = 3 → ¬ Even n) → (¬ ∃ q < 10^n + 3 * (Nat.ofDigits 10 (List.replicate n 1)), q.Prime ∧ hasNDigits1 n q) →
    (10^n + d * (Nat.ofDigits 10 (List.replicate n 1))).Prime →
    ∃ q < 10^n + d * (Nat.ofDigits 10 (List.replicate n 1)), q.Prime ∧ hasSomeDigitNTimes n q

/-- Long competitors need attention only at lengths with no short ones-prime.
It suffices to undercut each rival by any repeated-digit prime. -/
def H2 : Prop := ∀ n p : ℕ, 1 < n → 2 * 10^n ≤ p →
    (¬ ∃ q < 2 * 10^n, q.Prime ∧ hasNDigits1 n q) →
    p.Prime → hasSomeDigitNTimes n p → ¬ hasNDigits1 n p →
    ∃ q < p, q.Prime ∧ hasSomeDigitNTimes n q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037055.main := by
  classical
  intro hshort hlong n p hn
  by_cases safe : ∃ q < 10^n + 3 * (Nat.ofDigits 10 (List.replicate n 1)), q.Prime ∧ hasNDigits1 n q
  · exact under_first_rival hn safe
  let A := {q : ℕ | q.Prime ∧ hasNDigits1 n q}
  let B := {q : ℕ | q.Prime ∧ hasSomeDigitNTimes n q}
  change IsLeast A p ↔ IsLeast B p
  have incl : A ⊆ B := fun _ h => ⟨h.1,1,by decide,h.2⟩
  have convertMin (m : ℕ) (hm : IsLeast B m) : IsLeast A m := by
    refine ⟨⟨hm.1.1,?_⟩, fun _ h => hm.2 (incl h)⟩
    by_contra hbad
    have descend : ∃ q < m, q ∈ B := by
      by_cases small : m < 2*10^n
      · obtain ⟨d,hd,hc⟩ := hm.1.2
        have hne : d ≠ 1 := by rintro rfl; exact hbad hc
        obtain ⟨casesD, eqm⟩ := classify hn hm.1.1 hd hc hne small
        have hodd : d = 3 → ¬ Even n := by
          rintro rfl ⟨k,hk⟩
          have eqn : n = 2*k := by omega
          have prime := hm.1.1
          rw [eqm,eqn] at prime
          exact even_threes (by omega) prime
        obtain ⟨q,hq,hqp⟩ := hshort n d hn casesD hodd safe (eqm ▸ hm.1.1)
        exact ⟨q, eqm ▸ hq, hqp⟩
      · apply hlong n m hn (by omega) _ hm.1.1 hm.1.2 hbad
        rintro ⟨q,hq,hqa⟩
        have := hm.2 (incl (show q ∈ A from hqa))
        omega
    obtain ⟨q,hq,hqb⟩ := descend
    have := hm.2 hqb
    omega
  refine ⟨?_,convertMin p⟩
  intro hp
  have ex : ∃ q, q ∈ B := ⟨p,incl hp.1⟩
  have hm : IsLeast B (Nat.find ex) := ⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩
  have he : p = Nat.find ex := le_antisymm (hp.2 (convertMin _ hm).1) (hm.2 (incl hp.1))
  exact he ▸ hm

end OMA.R_oeis_a037055_R2
