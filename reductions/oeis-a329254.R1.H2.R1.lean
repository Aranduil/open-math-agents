import OMAReductions.R_oeis_a329254_R1
import Mathlib

/-
Short palindromes in two bases

The first three hypotheses are proved here.

For n + 1 = 10 ^ (w + 2r), with w and r positive, let a be the decimal
repunit of width w. The digits a, 10 ^ (w + r) + a, a in base n give a
decimal palindrome. Its successive runs have digits 1, 0, 9, 8, 9, 0, 1
and lengths w, r, r, w, r, r, w. Choosing w to be one or two handles
both parities. For example, n = 9999 gives 1109889011. The theorem
sharp_nines shows that three digits are necessary in this family.
H1 also covers the three neighboring families of bases. Two further
constructions use runs of nines and threes when a power of ten is
a multiple of the square of the predecessor or successor of n.
The precise size and congruence conditions appear in H1.

If k has three digits in base n, it is palindromic exactly when its
two outer digits agree. Equivalently, the residue of the product of
k and (n cubed plus one minus n squared), taken modulo n cubed, must
be smaller than n squared. H2 obtains this bound by matching two
shifted cells of width n squared over two.

H3 gives a local counting criterion. In two families of decimal
palindromes, limit corresponding digits so their sum is at most nine.
If their cell images occupy more places in an interval than it contains,
counting the two images separately, the overlap gives a simultaneous
palindrome. H4 asks for that inequality after the direct constructions
and all possible witnesses with two digits have been excluded. The
converse shows that this formulation loses no possible witnesses.
-/

namespace OMA.R_oeis_a329254_R1_H2_R1
open OMA.S_oeis_a329254 Finset

lemma by_digits {n a b : ℕ} (hn : 1 < n) (ha : 0 < a) (han : a < n) (hb : b < n) :
    n ≤ a + n * (b + n * a) ∧ a + n * (b + n * a) < n ^ 3 ∧
    IsPalindromeIn n (a + n * (b + n * a)) := by
  have hbpos : 0 < b + n * a := by positivity
  have hblt : b + n * a < n * n := by
    have h := Nat.mul_le_mul_left n han
    rw [Nat.mul_succ] at h
    omega
  refine ⟨?_, ?_, ?_⟩
  · have h := Nat.mul_le_mul_left n hbpos
    simp only [Nat.mul_one] at h
    omega
  · have h := Nat.mul_le_mul_left n hblt
    rw [Nat.mul_succ] at h
    rw [show n ^ 3 = n * (n * n) by ring]
    omega
  · unfold IsPalindromeIn
    rw [Nat.digits_add n hn a _ han (Or.inl ha.ne'),
      Nat.digits_add n hn b a hb (Or.inr ha.ne'), Nat.digits_of_lt n a ha.ne' han]
    rfl

lemma two_digit {n k : ℕ} (hn : 1 < n) (hlo : n ≤ k) (hhi : k < n ^ 2)
    (hd : (n + 1) ∣ k) : IsPalindromeIn n k := by
  obtain ⟨a, rfl⟩ := hd
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hlo
    omega
  have hlt : a < n := by
    by_contra! h
    have := Nat.mul_le_mul_left (n + 1) h
    nlinarith
  unfold IsPalindromeIn
  rw [show (n + 1) * a = a + n * a by ring,
    Nat.digits_add n hn a a hlt (Or.inl ha), Nat.digits_of_lt n a ha hlt]
  rfl

lemma three_digit {n k : ℕ} (hn : 1 < n) (hlo : n ^ 2 ≤ k) (hhi : k < n ^ 3)
    (heq : k % n = k / n ^ 2) : IsPalindromeIn n k := by
  have hn0 : 0 < n := by omega
  have hk : 0 < k := lt_of_lt_of_le (by positivity) hlo
  have hq : 0 < k / n := Nat.div_pos (by nlinarith) hn0
  have hqq : 0 < k / n ^ 2 := Nat.div_pos hlo (by positivity)
  have hlt : k / n ^ 2 < n := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by nlinarith)
  unfold IsPalindromeIn
  rw [Nat.digits_def' hn hk, Nat.digits_def' hn hq, Nat.div_div_eq_div_mul, ← pow_two,
    Nat.digits_of_lt n _ hqq.ne' hlt, heq]
  rfl

lemma repdigit (w d : ℕ) :
    9 * Nat.ofDigits 10 (List.replicate w d) + d = d * 10 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    nlinarith

lemma decimal_runs (w r n : ℕ) (hw : 0 < w)
    (hn : n + 1 = 10 ^ w * (10 ^ r) ^ 2) :
    let a := Nat.ofDigits 10 (List.replicate w 1)
    let b := 10 ^ w * 10 ^ r + a
    IsPalindromeIn 10 (a + n * (b + n * a)) := by
  intro a b
  let L := List.replicate w 1 ++ (List.replicate r 0 ++ (List.replicate r 9 ++
    (List.replicate w 8 ++ (List.replicate r 9 ++ (List.replicate r 0 ++ List.replicate w 1)))))
  have hpal : L.reverse = L := by simp [L, List.append_assoc]
  have hdigits : ∀ d ∈ L, d < 10 := by
    intro d hd
    simp only [L, List.mem_append, List.mem_replicate] at hd
    omega
  have hlast : ∀ h : L ≠ [], L.getLast h ≠ 0 := by
    intro h
    have hlast : L.getLast? = some 1 := by
      rw [← List.head?_reverse, hpal]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
      simp [L, List.replicate_succ]
    rw [List.getLast?_eq_some_getLast h] at hlast
    exact (Option.some.inj hlast) ▸ (by decide : (1 : ℕ) ≠ 0)
  have he : Nat.ofDigits 10 L = a + n * (b + n * a) := by
    have hr := repdigit r 9
    have ho := repdigit w 1
    have hs := repdigit w 8
    simp only [L, b, a, Nat.ofDigits_append, List.length_replicate, Nat.ofDigits_replicate_zero]
    zify at hr ho hs hn ⊢
    have hr' : (Nat.ofDigits 10 (List.replicate r 9) : ℤ) = (10 : ℤ) ^ r - 1 := by linarith
    have hs' : (Nat.ofDigits 10 (List.replicate w 8) : ℤ) =
        8 * (Nat.ofDigits 10 (List.replicate w 1) : ℤ) := by linarith
    have hn' : (n : ℤ) = (10 : ℤ) ^ w * ((10 : ℤ) ^ r) ^ 2 - 1 := by linarith
    have ho' : (10 : ℤ) ^ w = 9 * (Nat.ofDigits 10 (List.replicate w 1) : ℤ) + 1 := by linarith
    rw [hr', hs', hn', ho']
    ring
  unfold IsPalindromeIn
  rw [← he, Nat.digits_ofDigits 10 (by decide) L hdigits hlast, hpal]

lemma repeated_digit_pal (d x : ℕ) (hx : x ≠ 0) (h : x < 10) :
    IsPalindromeIn 10 (Nat.ofDigits 10 (List.replicate d x)) := by
  have hvalid : ∀ i ∈ List.replicate d x, i < 10 := by
    intro i hi
    exact (List.mem_replicate.mp hi).2 ▸ h
  unfold IsPalindromeIn
  rw [Nat.digits_ofDigits _ (by decide) _ hvalid (by intro hne; simpa using hx)]
  simp

theorem near_power :
    ∀ n d : ℕ, 1000 < n →
    (n + 2 = 10 ^ d ∨ n + 1 = 10 ^ d ∨ n = 10 ^ d ∨ n = 10 ^ d + 1) →
    ∃ k : ℕ, n ≤ k ∧ k < n ^ 3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k := by
  intro n d hn h
  have hn1 : 1 < n := by omega
  have hn2 : n + 1 < n ^ 2 := by nlinarith
  have hn3 : n ^ 2 ≤ n ^ 3 := by nlinarith [Nat.mul_le_mul_left (n ^ 2) hn1.le]
  rcases h with h | h | h | h
  · have hr := repdigit d 9
    have h9 : Nat.ofDigits 10 (List.replicate d 9) = n + 1 := by omega
    exact ⟨n + 1, by omega, by omega, h9 ▸ repeated_digit_pal d 9 (by decide) (by decide),
      two_digit hn1 (by omega) hn2 (dvd_refl _)⟩
  · have hd : 3 ≤ d := by
      by_contra! hsmall
      have hle : (10 : ℕ) ^ d ≤ 10 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    let r := (d - 1) / 2
    let w := d - 2 * r
    have hr : 0 < r := by unfold r; omega
    have hw : 0 < w := by unfold w r; omega
    have he : n + 1 = 10 ^ w * (10 ^ r) ^ 2 := by
      rw [h, ← pow_mul, ← pow_add]
      congr 1
      unfold w r
      omega
    let a := Nat.ofDigits 10 (List.replicate w 1)
    let b := 10 ^ w * 10 ^ r + a
    have ha : 9 * a + 1 = 10 ^ w := by simpa only [one_mul] using repdigit w 1
    have hr10 : 10 ≤ 10 ^ r := by simpa using Nat.pow_le_pow_right (n := 10) (by decide) hr
    have hw10 : 10 ≤ 10 ^ w := by simpa using Nat.pow_le_pow_right (n := 10) (by decide) hw
    have hb : b < n := by
      have hh : 10 ^ r + 2 ≤ (10 ^ r) ^ 2 := by nlinarith
      have hle := Nat.mul_le_mul_left (10 ^ w) hh
      rw [Nat.mul_add, ← he] at hle
      unfold b
      omega
    obtain ⟨hlo, hhi, hp⟩ := by_digits hn1 (show 0 < a by omega) (by unfold b at hb; omega) hb
    exact ⟨_, hlo, hhi, decimal_runs w r n hw he, hp⟩
  · have hd : 0 < d := by
      by_contra! hzero
      have : d = 0 := by omega
      simp [this] at h
      omega
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    let L := [1] ++ (List.replicate e 0 ++ [1])
    have he : Nat.ofDigits 10 L = n + 1 := by
      simp only [L, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, Nat.ofDigits_singleton,
        List.length_singleton, List.length_replicate, h, pow_succ]
      ring
    have hpal : IsPalindromeIn 10 (n + 1) := by
      unfold IsPalindromeIn
      rw [← he, Nat.digits_ofDigits 10 (by decide) L]
      · simp [L]
      · intro x hx
        simp only [L, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
        omega
      · intro hne
        simp [L]
    exact ⟨_, by omega, by omega, hpal, two_digit hn1 (by omega) hn2 (dvd_refl _)⟩
  · let a := Nat.ofDigits 10 (List.replicate d 1)
    let b := a - 2
    have ha : 9 * a + 1 = 10 ^ d := by simpa only [one_mul] using repdigit d 1
    have hb : b < n := by unfold b; omega
    have he : Nat.ofDigits 10 (List.replicate (d + d + 1) 1) = 1 + n * (b + n * 1) := by
      have hh := repdigit (d + d + 1) 1
      rw [one_mul, pow_succ, pow_add] at hh
      have hba : b + 2 = a := by unfold b; omega
      nlinarith [congrArg (fun x : ℕ => x * x) h, congrArg (fun x : ℕ => x * n) ha,
        congrArg (fun x : ℕ => x * n) hba, congrArg (fun x : ℕ => x * n) h]
    obtain ⟨hlo, hhi, hp⟩ := by_digits hn1 (show 0 < 1 by decide) hn1 hb
    exact ⟨_, hlo, hhi, he ▸ repeated_digit_pal _ 1 (by decide) (by decide), hp⟩

/- Use a run of nines when a power of ten is a small multiple of
the square of the predecessor of the base. -/
lemma scale_nines {n d s : ℕ} (hn : 1 < n) (hs : 1 < s) (hl : 2 * s ≤ n)
    (hpow : 10 ^ d = s * (n - 1) ^ 2) :
    ∃ k : ℕ, n ≤ k ∧ k < n ^ 3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k := by
  let a := s - 1
  let b := n - 2 * s
  have ha : a + 1 = s := by unfold a; omega
  have hb : b + 2 * s = n := by unfold b; omega
  have hk : Nat.ofDigits 10 (List.replicate d 9) + 1 = 10 ^ d := by
    have := repdigit d 9
    omega
  have he : Nat.ofDigits 10 (List.replicate d 9) = a + n * (b + n * a) := by
    have hh : (n - 1) ^ 2 + 2 * n = n ^ 2 + 1 := by nlinarith [Nat.sub_add_cancel hn.le]
    rw [hpow] at hk
    nlinarith [congrArg (fun t => s * t) hh, congrArg (fun t => t * n ^ 2) ha,
      congrArg (fun t => t * n) hb]
  obtain ⟨hlo, hhi, hp⟩ := by_digits hn (show 0 < a by omega) (by omega) (show b < n by omega)
  exact ⟨_, hlo, hhi, he ▸ repeated_digit_pal d 9 (by decide) (by decide), hp⟩

/- Use a run of threes for a corresponding multiple of the square of
the successor. The congruence ensures that both digits are integral. -/
lemma scale_threes {n d s : ℕ} (hn : 1 < n) (hs : 1 < s) (hl : s < n) (hm : n % 3 = 1)
    (hpow : 10 ^ d = s * (n + 1) ^ 2) :
    ∃ k : ℕ, n ≤ k ∧ k < n ^ 3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k := by
  have h10 : 10 ^ d % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have hm' := congrArg (fun t => t % 3) hpow
  rw [h10, Nat.mul_mod, Nat.pow_mod, Nat.add_mod, hm] at hm'
  norm_num at hm'
  have hs3 : s % 3 = 1 := by omega
  let a := s / 3
  let b := (n + 2 * s) / 3
  have ha : 3 * a + 1 = s := by unfold a; omega
  have hb : 3 * b = n + 2 * s := by unfold b; omega
  have hk : 3 * Nat.ofDigits 10 (List.replicate d 3) + 1 = 10 ^ d := by
    have := repdigit d 3
    omega
  have he : Nat.ofDigits 10 (List.replicate d 3) = a + n * (b + n * a) := by
    rw [hpow] at hk
    nlinarith [congrArg (fun t => t * n ^ 2) ha, congrArg (fun t => t * n) hb]
  obtain ⟨hlo, hhi, hp⟩ := by_digits hn (show 0 < a by omega) (by omega) (show b < n by omega)
  exact ⟨_, hlo, hhi, he ▸ repeated_digit_pal d 3 (by decide) (by decide), hp⟩

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ((∃ d : ℕ, n + 2 = 10 ^ d ∨ n + 1 = 10 ^ d ∨ n = 10 ^ d ∨ n = 10 ^ d + 1) ∨
      (∃ d s : ℕ, 1 < s ∧ 2 * s ≤ n ∧ 10 ^ d = s * (n - 1) ^ 2) ∨
      (∃ d s : ℕ, 1 < s ∧ s < n ∧ n % 3 = 1 ∧ 10 ^ d = s * (n + 1) ^ 2)) →
    ∃ k : ℕ, n ≤ k ∧ k < n ^ 3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k

theorem explicit_families : H1 := by
  rintro n hn (⟨d, hd⟩ | ⟨d, s, hs, hl, he⟩ | ⟨d, s, hs, hl, hm, he⟩)
  · exact near_power n d hn hd
  · exact scale_nines (by omega) hs hl he
  · exact scale_threes (by omega) hs hl hm he

/- Opposite shifts of a grid of width half a square of the base.
A suitable pair of cells leaves a remainder strictly below a square. -/
def H2 : Prop :=
  ∀ n x y u v : ℕ, 1 < n → n ^ 2 ≤ x + y → x + y < n ^ 3 → u + v = n ^ 2 →
    let c := 2 * (n ^ 3 + 1 - n ^ 2)
    ((c * x + u) / n ^ 2) % (2 * n) =
      (2 * n + 1 - ((c * y + v) / n ^ 2) % (2 * n)) % (2 * n) →
    IsPalindromeIn n (x + y)

lemma reflected_cells {m r s : ℕ} (hm : 1 < m)
    (h : r % m = (m + 1 - s % m) % m) :
    r + s = 1 + m * ((r + s) / m) := by
  have he : (r + s) % m = 1 := by
    have hs := Nat.mod_lt s (show 0 < m by omega)
    rw [Nat.add_mod, h, Nat.mod_add_mod, Nat.sub_add_cancel (show s % m ≤ m + 1 by omega),
      Nat.add_mod_left, Nat.mod_eq_of_lt hm]
  exact (Nat.mod_add_div (r + s) m).symm.trans (by rw [he])

lemma extract_equal_digits {n k d q : ℕ} (hn : 1 < n)
    (hd : d < n ^ 2) (hhi : k < n ^ 3)
    (he : (n ^ 3 + 1 - n ^ 2) * k = d + n ^ 3 * q) :
    k % n = k / n ^ 2 := by
  have hpow : n ^ 2 ≤ n ^ 3 + 1 := by nlinarith [Nat.mul_le_mul_left (n ^ 2) hn.le]
  have h : k + n ^ 2 * (n * k) = d + n ^ 2 * (k + n * q) := by
    calc
      _ = (n ^ 3 + 1) * k := by ring
      _ = (n ^ 3 + 1 - n ^ 2 + n ^ 2) * k := by rw [Nat.sub_add_cancel hpow]
      _ = _ := by rw [add_mul, he]; ring
  have h2 : 0 < n ^ 2 := by positivity
  have hh := congrArg (fun t => t / n ^ 2) h
  rw [Nat.add_mul_div_left _ _ h2, Nat.add_mul_div_left _ _ h2, Nat.div_eq_of_lt hd,
    Nat.zero_add] at hh
  have ht : k / n ^ 2 < n := (Nat.div_lt_iff_lt_mul h2).mpr (by nlinarith)
  have hr := congrArg (fun t => t % n) hh
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht] at hr
  exact hr.symm

theorem cell_match : H2 := by
  intro n x y u v hn hlo hhi huv c hmatch
  let X := c * x + u
  let Y := c * y + v
  let q := (X / n ^ 2 + Y / n ^ 2) / (2 * n)
  have hcell : X / n ^ 2 + Y / n ^ 2 = 1 + 2 * n * q :=
    reflected_cells (by omega) hmatch
  let a := n ^ 3 + 1 - n ^ 2
  have hxy : 2 * (a * (x + y)) =
      X % n ^ 2 + Y % n ^ 2 + 2 * (n ^ 3 * q) := by
    have hval : X + Y = 2 * (a * (x + y)) + n ^ 2 := by
      unfold X Y c a
      rw [← huv]
      ring
    have hsum : X + Y = X % n ^ 2 + Y % n ^ 2 + n ^ 2 * (X / n ^ 2 + Y / n ^ 2) := by
      rw [mul_add, add_add_add_comm (X % n ^ 2), Nat.mod_add_div, Nat.mod_add_div]
    rw [hval, hcell] at hsum
    nlinarith
  have h2 : 0 < n ^ 2 := by positivity
  have hx := Nat.mod_lt X h2
  have hy := Nat.mod_lt Y h2
  let d := a * (x + y) - n ^ 3 * q
  have hd : d < n ^ 2 := by unfold d; omega
  have hq : n ^ 3 * q ≤ a * (x + y) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (2 : ℕ))
    rw [hxy]
    exact Nat.le_add_left _ _
  have he : a * (x + y) = d + n ^ 3 * q := (Nat.sub_add_cancel hq).symm
  exact three_digit hn hlo hhi (extract_equal_digits hn hd hhi he)

/- A local counting principle for two sets of decimal words. -/
def H3 : Prop :=
  ∀ (X Y : Finset (List ℕ)) (W : Finset ℕ) (f g : ℕ → ℕ) (L H d t : ℕ),
    let good := fun A : Finset (List ℕ) => fun c : ℕ =>
      ∀ x ∈ A, x.length = d ∧ x.reverse = x ∧ ∀ j ∈ x, j ≤ c
    t ≤ 9 → good X t → good Y (9 - t) → (∀ x ∈ X, x.getLast? ≠ some 0) →
    (∀ x ∈ X, ∀ y ∈ Y, L ≤ Nat.ofDigits 10 x + Nat.ofDigits 10 y ∧
      Nat.ofDigits 10 x + Nat.ofDigits 10 y < H) →
    W.card < (W ∩ X.image (fun x => f (Nat.ofDigits 10 x))).card +
      (W ∩ Y.image (fun y => g (Nat.ofDigits 10 y))).card →
    ∃ x y, L ≤ x + y ∧ x + y < H ∧ IsPalindromeIn 10 (x + y) ∧ f x = g y

/- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a006960.R3.lean#L245-L255 (via LTS Wiki) -/
lemma ofDigits_zip_add (xs ys : List ℕ) (hlen : xs.length = ys.length) :
    Nat.ofDigits 10 (xs.zipWith (· + ·) ys) = Nat.ofDigits 10 xs + Nat.ofDigits 10 ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Nat.ofDigits]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons, Nat.ofDigits_cons, ih ys hlen]
      omega

lemma packed_sum {x y : List ℕ} {t : ℕ}
    (ht : t ≤ 9) (hlen : x.length = y.length) (hx : x.reverse = x) (hy : y.reverse = y)
    (hxv : ∀ i ∈ x, i ≤ t) (hyv : ∀ j ∈ y, j ≤ 9 - t) (hlead : x.getLast? ≠ some 0) :
    IsPalindromeIn 10 (Nat.ofDigits 10 x + Nat.ofDigits 10 y) := by
  let s := x.zipWith (· + ·) y
  have hs : s.length = x.length := by simp [s, ← hlen]
  have hvalid : ∀ d ∈ s, d < 10 := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    have ix : i < x.length := hs ▸ hi
    have iy : i < y.length := hlen ▸ ix
    have h1 := hxv x[i] (List.getElem_mem ix)
    have h2 := hyv y[i] (List.getElem_mem iy)
    simp only [s, List.getElem_zipWith]
    omega
  have hlast : ∀ h : s ≠ [], s.getLast h ≠ 0 := by
    intro h
    have hxpos : 0 < x.length := hs ▸ List.length_pos_iff.mpr h
    have hu : x.getLast (List.length_pos_iff.mp hxpos) ≠ 0 := by
      rw [List.getLast?_eq_some_getLast (List.length_pos_iff.mp hxpos)] at hlead
      exact fun he => hlead (congrArg some he)
    rw [List.getLast_eq_getElem] at hu ⊢
    simp only [s, List.getElem_zipWith, List.length_zipWith, ← hlen, min_self]
    omega
  have hpal : s.reverse = s := by
    unfold s
    rw [List.reverse_zipWith hlen, hx, hy]
  unfold IsPalindromeIn
  rw [← ofDigits_zip_add _ _ hlen, Nat.digits_ofDigits 10 (by decide) s hvalid hlast, hpal]

theorem local_count : H3 := by
  intro X Y W f g L H d t good ht hx hy hlead hbounds hcount
  let A := W ∩ X.image (fun x => f (Nat.ofDigits 10 x))
  let B := W ∩ Y.image (fun y => g (Nat.ofDigits 10 y))
  have hsub : A ∪ B ⊆ W := union_subset inter_subset_left inter_subset_left
  have hn : (A ∩ B).Nonempty := by
    have hle := card_le_card hsub
    have hu := card_union_add_card_inter A B
    change W.card < A.card + B.card at hcount
    exact card_pos.mp (by omega)
  obtain ⟨z, hz⟩ := hn
  obtain ⟨ha, hb⟩ := mem_inter.mp hz
  obtain ⟨x, hxX, hf⟩ := mem_image.mp (mem_inter.mp ha).2
  obtain ⟨y, hyY, hg⟩ := mem_image.mp (mem_inter.mp hb).2
  obtain ⟨hxlen, hxpal, hxv⟩ := hx x hxX
  obtain ⟨hylen, hypal, hyv⟩ := hy y hyY
  obtain ⟨hlo, hhi⟩ := hbounds x hxX y hyY
  exact ⟨_, _, hlo, hhi, packed_sum ht (hxlen.trans hylen.symm) hxpal hypal hxv hyv
    (hlead x hxX), hf.trans hg.symm⟩

/- Find an interval where the sum of the two occupied cell counts
exceeds its length. The two families use complementary digit caps. -/
def H4 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ¬((∃ d : ℕ, n + 2 = 10 ^ d ∨ n + 1 = 10 ^ d ∨ n = 10 ^ d ∨ n = 10 ^ d + 1) ∨
      (∃ d s : ℕ, 1 < s ∧ 2 * s ≤ n ∧ 10 ^ d = s * (n - 1) ^ 2) ∨
      (∃ d s : ℕ, 1 < s ∧ s < n ∧ n % 3 = 1 ∧ 10 ^ d = s * (n + 1) ^ 2)) →
    (∀ k : ℕ, n ≤ k → k < n ^ 2 → (n + 1) ∣ k → ¬IsPalindromeIn 10 k) →
    ∃ (X Y : Finset (List ℕ)) (d t u v a b c e l r : ℕ),
      let words := fun (cap lo hi : ℕ) (x : List ℕ) =>
        x.length = d ∧ x.reverse = x ∧ (∀ j ∈ x, j ≤ cap) ∧
          lo ≤ Nat.ofDigits 10 x ∧ Nat.ofDigits 10 x ≤ hi
      let grid := fun s z : ℕ => (2 * (n ^ 3 + 1 - n ^ 2) * z + s) / n ^ 2 % (2 * n)
      let W := Ico l r
      (t = 4 ∨ t = 5) ∧ u + v = n ^ 2 ∧ n ^ 2 ≤ a + c ∧ b + e < n ^ 3 ∧
      (∀ x, x ∈ X ↔ words t a b x ∧ x.getLast? ≠ some 0) ∧
      (∀ y, y ∈ Y ↔ words (9 - t) c e y) ∧
      l < r ∧ r ≤ 2 * n ∧
      W.card < (W ∩ X.image (fun x => grid u (Nat.ofDigits 10 x))).card +
        (W ∩ Y.image (fun y => (2 * n + 1 - grid v (Nat.ofDigits 10 y)) % (2 * n))).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a329254_R1.H2 := by
  intro hnear hcell hcount hcover n hn
  have hn1 : 1 < n := by omega
  by_cases h : ((∃ d : ℕ, n + 2 = 10 ^ d ∨ n + 1 = 10 ^ d ∨ n = 10 ^ d ∨ n = 10 ^ d + 1) ∨
      (∃ d s : ℕ, 1 < s ∧ 2 * s ≤ n ∧ 10 ^ d = s * (n - 1) ^ 2) ∨
      (∃ d s : ℕ, 1 < s ∧ s < n ∧ n % 3 = 1 ∧ 10 ^ d = s * (n + 1) ^ 2))
  · exact hnear n hn h
  by_cases htwo : ∃ k : ℕ, n ≤ k ∧ k < n ^ 2 ∧ (n + 1) ∣ k ∧ IsPalindromeIn 10 k
  · obtain ⟨k, hlo, hhi, hd, hp⟩ := htwo
    have hn3 : n ^ 2 ≤ n ^ 3 := by nlinarith [Nat.mul_le_mul_left (n ^ 2) hn1.le]
    exact ⟨k, hlo, hhi.trans_le hn3, hp, two_digit hn1 hlo hhi hd⟩
  obtain ⟨X, Y, d, t, u, v, a, b, c, e, l, r, ht, huv, hlo, hhi, hx, hy, _, _, hsize⟩ :=
    hcover n hn h (fun k hk hkn hd hp => htwo ⟨k, hk, hkn, hd, hp⟩)
  let grid := fun s z : ℕ => (2 * (n ^ 3 + 1 - n ^ 2) * z + s) / n ^ 2 % (2 * n)
  let reflected := fun z => (2 * n + 1 - grid v z) % (2 * n)
  have hbounds : ∀ x ∈ X, ∀ y ∈ Y,
      n ^ 2 ≤ Nat.ofDigits 10 x + Nat.ofDigits 10 y ∧
      Nat.ofDigits 10 x + Nat.ofDigits 10 y < n ^ 3 := by
    intro x hX y hY
    obtain ⟨_, _, _, hx1, hx2⟩ := ((hx x).mp hX).1
    obtain ⟨_, _, _, hy1, hy2⟩ := (hy y).mp hY
    exact ⟨hlo.trans (Nat.add_le_add hx1 hy1), lt_of_le_of_lt (Nat.add_le_add hx2 hy2) hhi⟩
  obtain ⟨x, y, hmin, hmax, hpal, hmatch⟩ :=
    hcount X Y (Ico l r) (grid u) reflected (n ^ 2) (n ^ 3) d t (by omega)
      (fun x hX => ((hx x).mp hX).1.imp_right (fun p => ⟨p.1, p.2.1⟩))
      (fun y hY => ((hy y).mp hY).imp_right (fun p => ⟨p.1, p.2.1⟩))
      (fun x hX => ((hx x).mp hX).2) hbounds hsize
  exact ⟨x + y, (show n ≤ n ^ 2 by nlinarith).trans hmin, hmax, hpal,
    hcell n x y u v hn1 hmin hmax huv hmatch⟩


lemma necessary_two {n k : ℕ} (hn : 1 < n) (hlo : n ≤ k) (hhi : k < n ^ 2)
    (hp : IsPalindromeIn n k) : (n + 1) ∣ k := by
  have hn0 : 0 < n := by omega
  have hk : 0 < k := by omega
  have hq : 0 < k / n := Nat.div_pos hlo hn0
  have ht : k / n < n := (Nat.div_lt_iff_lt_mul hn0).mpr (by nlinarith)
  unfold IsPalindromeIn at hp
  rw [Nat.digits_def' hn hk, Nat.digits_of_lt n _ hq.ne' ht] at hp
  have he : k / n = k % n := (List.cons.inj hp).1
  exact ⟨k / n, by
    have h := Nat.mod_add_div k n
    rw [← he] at h
    nlinarith⟩

/- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a083125.R1.H1.lean#L17-L27 (via LTS Wiki) -/
theorem pal_not_dvd_ten (P : ℕ) (hP : 0 < P) (hpal : (Nat.digits 10 P).reverse = Nat.digits 10 P) :
    ¬ 10 ∣ P := by
  intro h10
  have hne : P ≠ 0 := by omega
  have hd : Nat.digits 10 P = P % 10 :: Nat.digits 10 (P / 10) := Nat.digits_def' (by norm_num) hP
  have hmod : P % 10 = 0 := by omega
  have h1 : (Nat.digits 10 P).reverse.head? = some 0 := by
    rw [hpal, hd, hmod]
    rfl
  rw [List.head?_reverse, List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hne)] at h1
  exact Nat.getLast_digit_ne_zero 10 hne (Option.some_injective _ h1)

/- For every base above 1000 consisting solely of nines, the smallest
simultaneous palindrome at least as large as the base needs three digits. -/
theorem sharp_nines {n d : ℕ} (hn : 1000 < n) (hd : n + 1 = 10 ^ d) :
    (∃ k : ℕ, n ^ 2 ≤ k ∧ k < n ^ 3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k) ∧
    (∀ k : ℕ, n ≤ k → IsPalindromeIn 10 k → IsPalindromeIn n k → n ^ 2 ≤ k) := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hd
    omega
  have hten : 10 ∣ n + 1 := hd.symm ▸ dvd_pow_self 10 hd0
  have hl : ∀ k : ℕ, n ≤ k → IsPalindromeIn 10 k → IsPalindromeIn n k → n ^ 2 ≤ k := by
    intro k hk hdecimal hbase
    by_contra! h
    exact pal_not_dvd_ten k (by omega) hdecimal
      (hten.trans (necessary_two (by omega) hk h hbase))
  obtain ⟨k, hk, hhi, hp, hq⟩ := near_power n d hn (Or.inr (Or.inl hd))
  exact ⟨⟨k, hl k hk hp hq, hhi, hp, hq⟩, hl⟩

lemma necessary_three {n k : ℕ} (hn : 1 < n) (hlo : n ^ 2 ≤ k) (hhi : k < n ^ 3)
    (hp : IsPalindromeIn n k) : k % n = k / n ^ 2 := by
  have hn0 : 0 < n := by omega
  have hk : 0 < k := lt_of_lt_of_le (by positivity) hlo
  have hq : 0 < k / n := Nat.div_pos (by nlinarith) hn0
  have hqq : 0 < k / n ^ 2 := Nat.div_pos hlo (by positivity)
  have hlt : k / n ^ 2 < n := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by nlinarith)
  unfold IsPalindromeIn at hp
  rw [Nat.digits_def' hn hk, Nat.digits_def' hn hq, Nat.div_div_eq_div_mul, ← pow_two,
    Nat.digits_of_lt n _ hqq.ne' hlt] at hp
  exact (List.cons.inj hp).1.symm

lemma reverse_residue {n k : ℕ} (hn : 1 < n) (h : k % n = k / n ^ 2) :
    (n ^ 3 + 1 - n ^ 2) * k = k % n ^ 2 + n ^ 3 * (k - k / n) := by
  have hpow : n ^ 2 ≤ n ^ 3 + 1 := by nlinarith [Nat.mul_le_mul_left (n ^ 2) hn.le]
  have h1 := Nat.mod_add_div k n
  rw [h] at h1
  have h2 := Nat.mod_add_div k (n ^ 2)
  have ha := Nat.sub_add_cancel hpow
  have hb := Nat.sub_add_cancel (Nat.div_le_self k n)
  nlinarith [congrArg (fun t : ℕ => t * k) ha,
    congrArg (fun t : ℕ => t * n ^ 2) h1, congrArg (fun t : ℕ => t * n ^ 3) hb]

lemma split_offset {m z : ℕ} (hm : z < m) (x : ℕ) :
    ∃ u q, u ≤ m ∧ x + u = z + m * q := by
  have he := Nat.mod_add_div x m
  have hr := Nat.mod_lt x (by omega : 0 < m)
  by_cases h : x % m ≤ z
  · exact ⟨z - x % m, x / m, by omega, by omega⟩
  · exact ⟨z + m - x % m, x / m + 1, by omega, by rw [Nat.mul_succ]; omega⟩

lemma reverse_cells {m r s q : ℕ} (hm : 1 < m) (h : r + s = 1 + m * q) :
    r % m = (m + 1 - s % m) % m := by
  have hs := Nat.mod_lt s (show 0 < m by omega)
  calc
    r % m = (m + r) % m := (Nat.add_mod_left m r).symm
    _ = (m - s % m + (r + s % m)) % m := by congr 1; omega
    _ = (m - s % m + (r + s) % m) % m := by rw [Nat.add_mod_mod, ← add_assoc, Nat.add_mod_mod, add_assoc]
    _ = _ := by
      rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
      congr 1
      omega

lemma shifts_exist {n x y : ℕ} (hn : 1 < n) (h : (x + y) % n = (x + y) / n ^ 2) :
    let c := 2 * (n ^ 3 + 1 - n ^ 2)
    ∃ u v, u + v = n ^ 2 ∧
      ((c * x + u) / n ^ 2) % (2 * n) =
        (2 * n + 1 - ((c * y + v) / n ^ 2) % (2 * n)) % (2 * n) := by
  intro c
  let z := (x + y) % n ^ 2
  let q := x + y - (x + y) / n
  have h2 : 0 < n ^ 2 := by positivity
  have hz : z < n ^ 2 := Nat.mod_lt _ h2
  obtain ⟨u, p, hu, he⟩ := split_offset hz (c * x)
  let v := n ^ 2 - u
  have huv : u + v = n ^ 2 := Nat.add_sub_of_le hu
  have hsum : c * x + u + (c * y + v) = z + z + n ^ 2 * (1 + 2 * n * q) := by
    have hs : c * (x + y) = 2 * (z + n ^ 3 * q) := by
      unfold c
      rw [mul_assoc, reverse_residue hn h]
    nlinarith
  have hv : c * y + v + n ^ 2 * p = z + n ^ 2 * (1 + 2 * n * q) := by omega
  have hv' := congrArg (fun t => t / n ^ 2) hv
  rw [Nat.add_mul_div_left _ _ h2, Nat.add_mul_div_left _ _ h2, Nat.div_eq_of_lt hz,
    Nat.zero_add] at hv'
  refine ⟨u, v, huv, reverse_cells (q := q) (by omega) ?_⟩
  rw [he, Nat.add_mul_div_left _ _ h2, Nat.div_eq_of_lt hz, Nat.zero_add, add_comm]
  exact hv'

lemma split_decimal {k : ℕ} (hk : k ≠ 0) (hp : IsPalindromeIn 10 k) :
    ∃ x y : List ℕ, x.length = y.length ∧ x.reverse = x ∧ y.reverse = y ∧
      (∀ j ∈ x, j ≤ 5) ∧ (∀ j ∈ y, j ≤ 4) ∧ x.getLast? ≠ some 0 ∧
      Nat.ofDigits 10 x + Nat.ofDigits 10 y = k := by
  let L := Nat.digits 10 k
  let x := L.map (fun i => min i 5)
  let y := L.map (fun i => i - 5)
  have hx : x.length = y.length := by simp [x, y]
  have hl : L.reverse = L := hp
  refine ⟨x, y, hx, by simp only [x, ← List.map_reverse, hl], by simp only [y, ← List.map_reverse, hl],
    ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    exact min_le_right _ _
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have := Nat.digits_lt_base (by decide : 1 < 10) hi
    omega
  · have hne : L ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hk
    have hlast : L.getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 hk
    unfold x
    rw [List.getLast?_map, List.getLast?_eq_some_getLast hne, Option.map_some]
    intro h
    have := Option.some.inj h
    omega
  · have hz : ∀ l : List ℕ,
        (l.map (fun i => min i 5)).zipWith (· + ·) (l.map (fun i => i - 5)) = l := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, List.zipWith_cons_cons, ih, List.cons.injEq, and_true]
        omega
    rw [← ofDigits_zip_add x y hx, show x.zipWith (· + ·) y = L from hz L]
    exact Nat.ofDigits_digits 10 k

lemma one_word {x : List ℕ} {d t : ℕ} (ht : t < 10) (hd : x.length = d)
    (hp : x.reverse = x) (hc : ∀ j ∈ x, j ≤ t) (y : List ℕ) :
    y ∈ ({x} : Finset (List ℕ)) ↔ y.length = d ∧ y.reverse = y ∧ (∀ j ∈ y, j ≤ t) ∧
      Nat.ofDigits 10 x ≤ Nat.ofDigits 10 y ∧ Nat.ofDigits 10 y ≤ Nat.ofDigits 10 x := by
  rw [mem_singleton]
  constructor
  · rintro rfl
    exact ⟨hd, hp, hc, le_rfl, le_rfl⟩
  · rintro ⟨hy, _, hc', hlo, hhi⟩
    exact Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10) (hy.trans hd.symm)
      (fun i hi => (hc' i hi).trans_lt ht) (fun i hi => (hc i hi).trans_lt ht)
      (le_antisymm hhi hlo)

/- A witness also supplies a grid count, so the residual question
requires no unproved uniform distribution assumption. -/
theorem converse (hp : ∀ n : ℕ, 1000 < n →
    ∃ k : ℕ, n ≤ k ∧ k < n ^ 3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k) : H4 := by
  intro n hn _ hnone
  obtain ⟨k, hlo, hhi, hdecimal, hbase⟩ := hp n hn
  have hn1 : 1 < n := by omega
  have hlow : n ^ 2 ≤ k := by
    by_contra! h
    exact hnone k hlo h (necessary_two hn1 hlo h hbase) hdecimal
  have he := necessary_three hn1 hlow hhi hbase
  obtain ⟨x, y, hlen, hx, hy, hx5, hy4, hlead, hsum⟩ := split_decimal (by omega : k ≠ 0) hdecimal
  rw [← hsum] at he hlow hhi
  obtain ⟨u, v, huv, hmatch⟩ := shifts_exist hn1 he
  let grid := fun s z : ℕ => (2 * (n ^ 3 + 1 - n ^ 2) * z + s) / n ^ 2 % (2 * n)
  let j := grid u (Nat.ofDigits 10 x)
  have hj : j < 2 * n := Nat.mod_lt _ (by omega)
  refine ⟨{x}, {y}, x.length, 5, u, v, Nat.ofDigits 10 x, Nat.ofDigits 10 x,
    Nat.ofDigits 10 y, Nat.ofDigits 10 y, j, j + 1, Or.inr rfl, huv, hlow, hhi, ?_, ?_,
    by omega, hj, ?_⟩
  · intro z
    have hword := one_word (by decide : 5 < 10) rfl hx hx5 z
    exact ⟨fun h => ⟨hword.mp h, (mem_singleton.mp h).symm ▸ hlead⟩, fun h => hword.mpr h.1⟩
  · exact one_word (by decide : 4 < 10) hlen.symm hy hy4
  · dsimp only
    rw [Nat.Ico_succ_singleton, image_singleton, image_singleton, ← hmatch]
    change ({j} : Finset ℕ).card < (({j} : Finset ℕ) ∩ {j}).card +
      (({j} : Finset ℕ) ∩ {j}).card
    simp

end OMA.R_oeis_a329254_R1_H2_R1
