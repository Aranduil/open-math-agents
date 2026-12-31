import OMAReductions.R_oeis_a186080_R2
import Mathlib

/-!
For a root with d+1 digits, its fourth power has 4d+1+e digits with e in
{0,1,2,3}. Compare leading prefixes of the root and its fourth power.
The palindrome conditions recover each successive leading digit from
the low end, so only the next root digit has to be tried.

At width j the root prefix a and power prefix b must satisfy
a^4 < (b+1)*10^(3*(j-1)+e) and b*10^(3*(j-1)+e) < (a+1)^4.
Past the last digit we pad both readings with zeros. This lets one
finite calculation handle short roots as well as arbitrarily long ones.
-/

namespace A186080Widths

def ten (f : ℕ → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8 && f 9

/-- At a node of width j, t = 10^j and B = 10^(3*j+e).
The prefixes are a and b, and r is the low j digits of the root.
A true result certifies that every branch was ruled out within the fuel. -/
def check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, t, B, a, r, b => ten fun i =>
    let x := a*10+i
    let z := r+t*i
    let y := b*10+z^4/t%10
    decide (x=0) || decide ((x+1)^4 ≤ y*B) || decide ((y+1)*B ≤ x^4) ||
    check n (10*t) (1000*B) x z y

theorem gap_one : check 7 1 10 0 0 0 = true := by decide +kernel

theorem gap_three : check 2 1 1000 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 10000 in
theorem gap_two : check 94 1 100 0 0 0 = true := by decide +kernel

open OMA.S_oeis_a186080

/-- Read from the high end, with zero padding once the list runs out. -/
def headValue (l : List ℕ) (j : ℕ) : ℕ :=
  Nat.ofDigits 10 l.reverse * 10^j / 10^l.length

theorem head_zero (l : List ℕ) (hl : ∀ i ∈ l, i < 10) :
    headValue l 0 = 0 := by
  unfold headValue
  rw [pow_zero, mul_one]
  apply Nat.div_eq_of_lt
  have h := Nat.ofDigits_lt_base_pow_length (l := l.reverse) (by decide : 1 < 10)
    (by simpa using hl)
  simpa using h

theorem head_cons (i : ℕ) (l : List ℕ) (j : ℕ) :
    headValue (i::l) (j+1) = headValue l j + i*10^j := by
  unfold headValue
  rw [List.reverse_cons, Nat.ofDigits_append, List.length_reverse, List.length_cons,
    Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero, pow_succ, pow_succ,
    ← mul_assoc, Nat.mul_div_mul_right _ _ (by decide : 0 < 10), add_mul, mul_assoc,
    Nat.add_mul_div_left _ _ (by positivity)]

theorem head_step (l : List ℕ) (hl : ∀ i ∈ l, i < 10) (j : ℕ) :
    headValue l (j+1) =
      headValue l j * 10 + Nat.ofDigits 10 l / 10^j % 10 := by
  induction l generalizing j with
  | nil => simp [headValue]
  | cons i l ih =>
    have hi := hl i (by simp)
    have ht : ∀ u ∈ l, u < 10 := fun u hu => hl u (List.mem_cons_of_mem i hu)
    cases j with
    | zero =>
      rw [head_cons, head_zero _ hl, head_zero _ ht, Nat.ofDigits_cons, pow_zero,
        Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
      simp
    | succ j =>
      rw [head_cons, head_cons, ih ht, Nat.ofDigits_cons]
      have hdiv : (i + 10 * Nat.ofDigits 10 l) / 10^(j+1) = Nat.ofDigits 10 l / 10^j := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt hi, zero_add]
      rw [hdiv, pow_succ]
      ring

def scale (m : ℕ) : ℕ := 10^(Nat.digits 10 m).length

def front (m j : ℕ) : ℕ := m * 10^j / scale m

theorem front_step {m : ℕ} (hm : IsPalindrome m) (j : ℕ) :
    front m (j+1) = front m j * 10 + m / 10^j % 10 := by
  have h := head_step (Nat.digits 10 m) (fun _ hx => Nat.digits_lt_base (by decide) hx) j
  unfold IsPalindrome at hm
  simpa only [headValue, front, scale, hm, Nat.ofDigits_digits] using h

theorem front_zero (m : ℕ) : front m 0 = 0 := by
  simp only [front, pow_zero, mul_one]
  exact Nat.div_eq_of_lt (Nat.lt_base_pow_length_digits (by decide : 1 < 10))

theorem front_bounds (m j : ℕ) :
    front m j * scale m ≤ m * 10^j ∧ m * 10^j < (front m j + 1) * scale m := by
  unfold front
  have hp : 0 < scale m := by unfold scale; positivity
  exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)⟩

theorem intersect {k j B : ℕ}
    (hB : scale (k^4) * (10^(j+1))^3 = B * scale k ^ 4) :
    front (k^4) (j+1)*B < (front k (j+1)+1)^4 ∧
    front k (j+1)^4 < (front (k^4) (j+1)+1)*B := by
  obtain ⟨hl, hu⟩ := front_bounds k (j+1)
  obtain ⟨hl',hu'⟩ := front_bounds (k^4) (j+1)
  have step : k^4 * 10^(j+1) * (10^(j+1))^3 = (k * 10^(j+1))^4 := by ring
  constructor
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le (scale k ^ 4))
    calc
      _ = front (k^4) (j+1) * scale (k^4) * (10^(j+1))^3 := by
        rw [mul_assoc, ← hB, mul_assoc]
      _ ≤ k^4 * 10^(j+1) * (10^(j+1))^3 := Nat.mul_le_mul_right _ hl'
      _ = _ := step
      _ < ((front k (j+1)+1)*scale k)^4 := Nat.pow_lt_pow_left hu (by decide)
      _ = _ := mul_pow _ _ _
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le (scale k ^ 4))
    calc
      _ = (front k (j+1)*scale k)^4 := (mul_pow _ _ _).symm
      _ ≤ (k*10^(j+1))^4 := Nat.pow_le_pow_left hl _
      _ = _ := step.symm
      _ < (front (k^4) (j+1)+1) * scale (k^4) * (10^(j+1))^3 :=
        Nat.mul_lt_mul_of_pos_right hu' (by positivity)
      _ = _ := by rw [mul_assoc, hB, mul_assoc]

theorem fourth_digit (k j : ℕ) :
    (k % 10^(j+1))^4 / 10^j % 10 = k^4 / 10^j % 10 := by
  have h : (k % 10^(j+1)) ≡ k [MOD 10^(j+1)] := Nat.mod_mod _ _
  have h' := congrArg (fun z : ℕ => z / 10^j) (show
    (k % 10^(j+1))^4 % 10^(j+1) = k^4 % 10^(j+1) from h.pow 4)
  simpa only [pow_succ 10 j, Nat.mod_mul_right_div_self] using h'

theorem ten_true {f : ℕ → Bool} (h : ten f = true) {i : ℕ} (hi : i < 10) :
    f i = true := by
  simp only [ten, Bool.and_eq_true] at h
  interval_cases i <;> simp_all

theorem impossible {k : ℕ} (hk : 0 < k) (hp : IsPalindrome k) (hq : IsPalindrome (k^4))
    (n j B : ℕ) (hB : scale (k^4) * (10^(j+1))^3 = B * scale k ^ 4)
    (hc : check n (10^j) B (front k j) (k % 10^j) (front (k^4) j) = true) :
    False := by
  induction n generalizing j B with
  | zero => simp only [check, Bool.false_eq_true] at hc
  | succ n ih =>
    rw [check] at hc
    have hd := ten_true hc (Nat.mod_lt (k / 10^j) (by decide : 0 < 10))
    dsimp only at hd
    rw [← Nat.mod_pow_succ, fourth_digit, ← front_step hp, ← front_step hq] at hd
    have hpos : 1 ≤ front k (j+1) := by
      apply (Nat.le_div_iff_mul_le (by unfold scale; positivity : 0 < scale k)).mpr
      rw [one_mul]
      calc
        _ ≤ 10*k := Nat.base_pow_length_digits_le 10 k (by decide) hk.ne'
        _ = k*10 := Nat.mul_comm _ _
        _ ≤ k*10^(j+1) := Nat.mul_le_mul_left _ (by
          exact Nat.le_self_pow (by omega) 10)
    obtain ⟨hlo,hhi⟩ := intersect hB
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
    rcases hd with ((h|h)|h)|h
    · omega
    · exact (not_le.mpr hlo) h
    · exact (not_le.mpr hhi) h
    · apply ih (j+1) (1000*B)
      · calc
          _ = 1000 * (scale (k^4) * (10^(j+1))^3) := by rw [pow_succ 10 (j+1)]; ring
          _ = _ := by rw [hB, mul_assoc]
      · simpa only [pow_succ' 10 j] using h

theorem exclude {k d e : ℕ} (hk : 0 < k) (hp : IsPalindrome k) (hq : IsPalindrome (k^4))
    (hlen : (Nat.digits 10 k).length = d+1)
    (hpow : (Nat.digits 10 (k^4)).length = 4*d+1+e)
    (n : ℕ) (hc : check n 1 (10^e) 0 0 0 = true) : False := by
  apply impossible hk hp hq n 0 (10^e)
  · unfold scale
    rw [hlen, hpow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  · simpa only [front_zero, pow_zero, Nat.mod_one] using hc

end A186080Widths

open A186080Widths

theorem OMA.solution : OMA.R_oeis_a186080_R2.H2 := by
  intro k d hlen hp hq
  have hk : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    simp [hz] at hlen
  have hL : 10^d ≤ k := by
    have h := Nat.base_pow_length_digits_le 10 k (by decide) hk.ne'
    rw [hlen, pow_succ'] at h
    omega
  have hU : k < 10^(d+1) := hlen ▸ Nat.lt_base_pow_length_digits (m := k) (by decide : 1 < 10)
  have lo : 4*d < (Nat.digits 10 (k^4)).length := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    rw [mul_comm 4 d, pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hL _) (Nat.lt_base_pow_length_digits (by decide))
  have hi : (Nat.digits 10 (k^4)).length ≤ 4*d + 4 := by
    have h := Nat.base_pow_length_digits_le 10 (k^4) (by decide) (by positivity)
    have hu := Nat.pow_lt_pow_left hU (by decide : 4 ≠ 0)
    rw [← pow_mul, show (d+1)*4 = 4*d+4 by omega] at hu
    by_contra! hbad
    have hh := Nat.pow_le_pow_right (by decide : 0 < 10)
      (show 4*d+4+1 ≤ (Nat.digits 10 (k^4)).length from hbad)
    rw [pow_succ'] at hh
    omega
  have cases : (Nat.digits 10 (k^4)).length = 4*d+1 ∨
      (Nat.digits 10 (k^4)).length = 4*d+1+1 ∨
      (Nat.digits 10 (k^4)).length = 4*d+1+2 ∨
      (Nat.digits 10 (k^4)).length = 4*d+1+3 := by omega
  rcases cases with h|h|h|h
  · exact h
  · exact (exclude hk hp hq hlen h 7 gap_one).elim
  · exact (exclude hk hp hq hlen h 94 gap_two).elim
  · exact (exclude hk hp hq hlen h 2 gap_three).elim
