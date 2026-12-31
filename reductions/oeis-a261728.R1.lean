import OMAStatements.S_oeis_a261728

-- Reduction oeis-a261728.R1 of A261728: a(1)=1; a(2*n) = 3*n; for odd n>1, a(n) is the smallest number not already present which is entailed by the rules (i) k present =>
-- Credit: @hafidh561
--
-- The statement is an equivalence between a property of the recursively defined sequence and
-- the Collatz conjecture.  The split is the one used by the OEIS entry itself:
--   H1 is the explicit closed form (OEIS comment by V. Shevelev, "Theorem"), and
--   H2 is the Collatz conjecture, the genuinely open half of the equivalence.
-- main proves that the closed form makes `term` a bijection from the positive integers onto
-- themselves (positivity, injectivity and surjectivity are proved here from H1 alone); the
-- forward implication of the equivalence is then exactly H2.

namespace OMA.R_oeis_a261728_R1

open OMA.S_oeis_a261728

def H1 : Prop :=
  (∀ k : ℕ, term (2 * k) = 3 * k) ∧
  (∀ k : ℕ, term (6 * k + 1) = 6 * k + 1) ∧
  (∀ k : ℕ, term (6 * k + 3) = 6 * k + 4) ∧
  (∀ k : ℕ, term (6 * k + 5) = 3 * k + 2)

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k : ℕ, Nat.iterate collatzStep k n = 1

lemma val0 (h1 : H1) {n : ℕ} (h : n % 6 = 0) : term n = 9 * (n / 6) := by
  conv_lhs => rw [show n = 2 * (3 * (n / 6)) by omega]
  rw [h1.1]
  ring

lemma val1 (h1 : H1) {n : ℕ} (h : n % 6 = 1) : term n = n := by
  conv_lhs => rw [show n = 6 * (n / 6) + 1 by omega]
  rw [h1.2.1]
  omega

lemma val2 (h1 : H1) {n : ℕ} (h : n % 6 = 2) : term n = 9 * (n / 6) + 3 := by
  conv_lhs => rw [show n = 2 * (3 * (n / 6) + 1) by omega]
  rw [h1.1]
  ring

lemma val3 (h1 : H1) {n : ℕ} (h : n % 6 = 3) : term n = n + 1 := by
  conv_lhs => rw [show n = 6 * (n / 6) + 3 by omega]
  rw [h1.2.2.1]
  omega

lemma val4 (h1 : H1) {n : ℕ} (h : n % 6 = 4) : term n = 9 * (n / 6) + 6 := by
  conv_lhs => rw [show n = 2 * (3 * (n / 6) + 2) by omega]
  rw [h1.1]
  ring

lemma val5 (h1 : H1) {n : ℕ} (h : n % 6 = 5) : term n = 3 * (n / 6) + 2 := by
  conv_lhs => rw [show n = 6 * (n / 6) + 5 by omega]
  rw [h1.2.2.2]

lemma tval (h1 : H1) {n : ℕ} (hn : 0 < n) :
    term n = (if n % 6 = 0 then 9 * (n / 6)
      else if n % 6 = 1 then n
      else if n % 6 = 2 then 9 * (n / 6) + 3
      else if n % 6 = 3 then n + 1
      else if n % 6 = 4 then 9 * (n / 6) + 6
      else 3 * (n / 6) + 2) := by
  have hr : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 6
  · rw [val0 h1 h]; simp
  · rw [val1 h1 h]; simp
  · rw [val2 h1 h]; simp
  · rw [val3 h1 h]; simp
  · rw [val4 h1 h]; simp
  · rw [val5 h1 h]; simp

lemma hpos (h1 : H1) {n : ℕ} (hn : 0 < n) : 0 < term n := by
  rw [tval h1 hn]
  have hr : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hd : 6 * (n / 6) + n % 6 = n := Nat.div_add_mod n 6
  interval_cases h : n % 6 <;> simp <;> omega

lemma hinj (h1 : H1) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (heq : term a = term b) : a = b := by
  rw [tval h1 ha, tval h1 hb] at heq
  have hra : a % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hrb : b % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hda : 6 * (a / 6) + a % 6 = a := Nat.div_add_mod a 6
  have hdb : 6 * (b / 6) + b % 6 = b := Nat.div_add_mod b 6
  interval_cases hA : a % 6 <;> interval_cases hB : b % 6 <;> simp at heq <;> omega

lemma hsurj (h1 : H1) {m : ℕ} (hm : 0 < m) : ∃ n, 0 < n ∧ term n = m := by
  have hr : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hd : 6 * (m / 6) + m % 6 = m := Nat.div_add_mod m 6
  interval_cases h : m % 6
  · refine ⟨4 * (m / 6), by omega, ?_⟩
    rw [show 4 * (m / 6) = 2 * (2 * (m / 6)) by ring, h1.1]
    omega
  · refine ⟨m, hm, ?_⟩
    exact val1 h1 h
  · refine ⟨12 * (m / 6) + 5, by omega, ?_⟩
    have hn : (12 * (m / 6) + 5) % 6 = 5 := by omega
    rw [val5 h1 hn]
    omega
  · refine ⟨4 * (m / 6) + 2, by omega, ?_⟩
    rw [show 4 * (m / 6) + 2 = 2 * (2 * (m / 6) + 1) by ring, h1.1]
    omega
  · refine ⟨m - 1, by omega, ?_⟩
    have hn : (m - 1) % 6 = 3 := by omega
    rw [val3 h1 hn]
    omega
  · refine ⟨12 * (m / 6) + 11, by omega, ?_⟩
    have hn : (12 * (m / 6) + 11) % 6 = 5 := by omega
    rw [val5 h1 hn]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261728.main := by
  intro h1 h2
  refine ⟨fun _ => h2, ?_⟩
  intro _
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact hpos h1 hx
  · intro a ha b hb hab
    exact hinj h1 ha hb hab
  · intro m hm
    exact hsurj h1 hm

end OMA.R_oeis_a261728_R1
