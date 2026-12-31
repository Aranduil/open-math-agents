import OMAStatements.S_oeis_a136958
import Mathlib

/-! A nonzero term begins with eight. The mixed coefficient of two such blocks begins with one, which rules out any cut whose three square coefficients fit separately. Strong induction then isolates the first occurrence of a shorter admissible suffix. -/
namespace OMA.R_oeis_a136958_R2

open OMA.S_oeis_a136958

private def checkDigits (n : ℕ) : Bool :=
  (Nat.digits 10 n).all fun d => decide (d = 0 ∨ d = 4 ∨ d = 7 ∨ d = 8)

private theorem check_iff (n : ℕ) : checkDigits n = true ↔ UsesDigits0478 n := by
  simp [checkDigits, UsesDigits0478, List.all_eq_true]

theorem splitDigits {x y k : ℕ} (hx : x < 10 ^ k)
    (h : UsesDigits0478 (x + 10 ^ k * y)) : UsesDigits0478 x ∧ UsesDigits0478 y := by
  by_cases hy : y = 0
  · subst y
    exact ⟨by simpa using h, by simp [UsesDigits0478]⟩
  have len := (Nat.digits_length_le_iff (by decide : 1 < 10) x).2 hx
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le len
  rw [hr] at h
  unfold UsesDigits0478 at h
  rw [← Nat.digits_append_zeroes_append_digits (by decide) (by omega : 0 < y)] at h
  exact ⟨fun d hd => h d (by simp [hd]), fun d hd => h d (by simp [hd])⟩

theorem quotientDigits {x : ℕ} (h : UsesDigits0478 x) (k : ℕ) :
    UsesDigits0478 (x / 10 ^ k) := by
  exact (splitDigits (Nat.mod_lt _ (by positivity : 0 < 10 ^ k))
    (by simpa only [Nat.mod_add_div] using h : UsesDigits0478 (x % 10^k + 10^k * (x / 10^k)))).2

private theorem band {v p l h : ℕ} (hp : 0 < p) (hl : l*p ≤ v) (hh : v < h*p) :
    l ≤ v/p ∧ v/p < h :=
  ⟨(Nat.le_div_iff_mul_le hp).2 hl, (Nat.div_lt_iff_lt_mul hp).2 hh⟩

/-- The leading digit of every positive term is eight. -/
theorem leadingEight {n : ℕ} (hn : 0 < n) (h : IsTerm n) :
    ∃ i : ℕ, 8 * 10^i ≤ n ∧ n < 9 * 10^i := by
  let i := Nat.log 10 n
  let p := 10 ^ i
  have hp : 0 < p := by positivity
  have lo : p ≤ n := Nat.pow_log_le_self _ (by omega)
  have hi : n < 10*p := by simpa [p, i, pow_succ, Nat.mul_comm] using
    Nat.lt_pow_succ_log_self (by decide : 1 < 10) n
  obtain ⟨hlo, hhi⟩ := band hp (l := 1) (by simpa using lo) hi
  have small : ∀ d : Fin 10, checkDigits d = true → d.val = 0 ∨ d.val = 4 ∨ d.val = 7 ∨ d.val = 8 := by decide
  have choices := small ⟨n/p,hhi⟩ ((check_iff _).2 (quotientDigits h.1 i))
  change n/p = 0 ∨ n/p = 4 ∨ n/p = 7 ∨ n/p = 8 at choices
  have sq := quotientDigits h.2 (i+i)
  rw [pow_add] at sq
  change UsesDigits0478 (n^2 / (p*p)) at sq
  have bad : ∀ j : Fin 64, (16 ≤ j.val ∧ j.val < 25 ∨ 49 ≤ j.val) → checkDigits j = false := by decide
  have excl (v : ℕ) (e : n/p = v) : v*p ≤ n ∧ n < (v+1)*p :=
    ⟨(Nat.le_div_iff_mul_le hp).1 (by omega), (Nat.div_lt_iff_lt_mul hp).1 (by omega)⟩
  rcases choices with z | four | seven | eight
  · omega
  · obtain ⟨a,b⟩ := excl 4 four
    have bounds := band (Nat.mul_pos hp hp) (l := 16) (h := 25) (v := n^2)
      (by nlinarith [Nat.mul_self_le_mul_self a]) (by nlinarith [Nat.mul_self_lt_mul_self b])
    have no := bad ⟨_, by omega⟩ (Or.inl bounds)
    exact False.elim (Bool.noConfusion (no.symm.trans ((check_iff _).2 sq)))
  · obtain ⟨a,b⟩ := excl 7 seven
    have bounds := band (Nat.mul_pos hp hp) (l := 49) (h := 64) (v := n^2)
      (by nlinarith [Nat.mul_self_le_mul_self a]) (by nlinarith [Nat.mul_self_lt_mul_self b])
    have no := bad ⟨_, bounds.2⟩ (Or.inr bounds.1)
    exact False.elim (Bool.noConfusion (no.symm.trans ((check_iff _).2 sq)))
  · exact ⟨i, excl 8 eight⟩

theorem mixedProduct {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (A : IsTerm a) (B : IsTerm b) :
    ¬ UsesDigits0478 (2*a*b) := by
  obtain ⟨i, ai, ai'⟩ := leadingEight ha A
  obtain ⟨j, bj, bj'⟩ := leadingEight hb B
  intro h
  have q := quotientDigits h (i+j+2)
  rw [pow_add, pow_add] at q
  have hp : 0 < 10^i * 10^j * 10^2 := by positivity
  obtain ⟨lo, hi⟩ := band hp (l := 1) (h := 2) (v := 2*a*b)
    (by nlinarith [Nat.mul_le_mul ai bj]) (by nlinarith [Nat.mul_lt_mul_of_lt_of_lt ai' bj'])
  have e : 2*a*b / (10^i*10^j*10^2) = 1 := by omega
  rw [e] at q
  exact (by decide : checkDigits 1 ≠ true) ((check_iff 1).2 q)

/-- A positive term cannot split into two nonzero decimal blocks with all three
coefficients of its square fitting in separate blocks. -/
theorem noSeparatedSplit {a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (low : b^2 < 10^k) (middle : 2*a*b < 10^k) :
    ¬ IsTerm (b + 10^k * a) := by
  intro h
  have ⟨B,A⟩ := splitDigits (show b < 10^k by nlinarith) h.1
  have s := h.2
  rw [show (b + 10^k*a)^2 = b^2 + 10^k*(2*a*b + 10^k*a^2) by ring] at s
  obtain ⟨b2, rest⟩ := splitDigits low s
  obtain ⟨cross, a2⟩ := splitDigits middle rest
  exact mixedProduct ha hb ⟨A,a2⟩ ⟨B,b2⟩ cross


/-- At every nontrivial decimal cut, at least two coefficients of the square
overlap. The local mixed-product obstruction proves this for every term. -/
private theorem overlap_of_term {n : ℕ} (hn : IsTerm n) : (∀ u v k : ℕ, 0 < u → 0 < v → n = v + 10^k*u →
    10^k ≤ v^2 ∨ 10^k ≤ 2*u*v) := by
  intro a b k ha hb eq
  by_contra! h
  exact noSeparatedSplit ha hb h.1 h.2 (eq ▸ hn)

def H1 : Prop := ∀ n : ℕ, n % 10 ≠ 0 → IsTerm n → (∀ u v k : ℕ, 0 < u → 0 < v → n = v + 10^k*u →
    10^k ≤ v^2 ∨ 10^k ≤ 2*u*v) →
  (∀ j : ℕ, 0 < j → 10^j ≤ n → ¬ IsTerm (n % 10^j)) → n = 88 ∨ n = 878

/-- A shorter normalized term in a proper suffix of a least counterexample
must itself be 88 or 878. A square with separated blocks is already excluded. -/
def H2 : Prop := ∀ a b j : ℕ, 0 < a → b = 88 ∨ b = 878 → b < 10^j →
  (∀ u v k : ℕ, 0 < u → 0 < v → (b + 10^j*a) = v + 10^k*u →
    10^k ≤ v^2 ∨ 10^k ≤ 2*u*v) → ¬ IsTerm (b + 10^j*a)

theorem normalized (h1 : H1) (h2 : H2) (n : ℕ) :
    n % 10 ≠ 0 → IsTerm n → n = 88 ∨ n = 878 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro last term
    apply h1 n last term (overlap_of_term term)
    intro j hj hn suffix
    have pos : 0 < 10^j := by positivity
    have bound : n % 10^j < n := (Nat.mod_lt n pos).trans_le hn
    have dvd : 10 ∣ 10^j := dvd_pow_self 10 (by omega)
    have last' : n % 10^j % 10 ≠ 0 := by rwa [Nat.mod_mod_of_dvd _ dvd]
    have known := ih _ bound last' suffix
    have den : 0 < n / 10^j := (Nat.div_pos hn pos)
    exact h2 (n/10^j) (n%10^j) j den known (Nat.mod_lt _ pos)
      (by simpa only [Nat.mod_add_div] using overlap_of_term term)
      (by simpa only [Nat.mod_add_div] using term)

private theorem classify (h1 : H1) (h2 : H2) (n : ℕ) : IsTerm n → n ≠ 0 →
    ∃ m : ℕ, n = 88 * 10^m ∨ n = 878 * 10^m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro term hn
    by_cases last : n % 10 = 0
    · let v := n / 10
      have eq : n = 10*v := by simpa only [v, last, zero_add] using (Nat.mod_add_div n 10).symm
      have lo : v ≠ 0 := by intro h; simp [h] at eq; omega
      have lt : v < n := Nat.div_lt_self (by omega) (by decide)
      have t : IsTerm v := by
        constructor
        · exact quotientDigits term.1 1
        · have h := quotientDigits term.2 2
          rw [show n^2 = v^2 * 100 by rw [eq]; ring] at h
          simpa using h
      obtain ⟨m, hm | hm⟩ := ih v lt t lo
      · exact ⟨m+1, Or.inl (by rw [eq, hm]; ring)⟩
      · exact ⟨m+1, Or.inr (by rw [eq, hm]; ring)⟩
    · obtain h | h := normalized h1 h2 n last term
      · exact ⟨0, Or.inl (by simpa using h)⟩
      · exact ⟨0, Or.inr (by simpa using h)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a136958.main := by
  intro h1 h2
  refine ⟨?_, classify h1 h2⟩
  intro n term
  by_cases zero : n = 0
  · simp [zero]
  obtain ⟨m, e | e⟩ := classify h1 h2 n term zero
  · rw [e, Nat.mul_comm, Nat.digits_base_pow_mul (by decide : 1 < 10) (by decide : 0 < 88)]
    simp
  · rw [e, Nat.mul_comm, Nat.digits_base_pow_mul (by decide : 1 < 10) (by decide : 0 < 878)]
    simp

end OMA.R_oeis_a136958_R2
