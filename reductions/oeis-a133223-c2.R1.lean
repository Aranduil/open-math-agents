import OMAStatements.S_oeis_a133223_c2

-- Reduction oeis-a133223-c2.R1 of A133223: Sum of digits of primes (A007605), sorted and with duplicates removed.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a133223_c2_R1

open Finset

/-
For a candidate n retain it if its least prime factor exceeds n^(1/7).
The hypotheses concern the number retained, the sign (-1)^Ω on them,
and the total multiplicity of their prime divisors through the square root.
Each is an estimate for a finite set with a prescribed digit sum.

If A words remain, B have odd Ω, C counts these divisor occurrences and
P are prime, then A+B ≤ C+2P. Indeed a composite contributes at least one
occurrence, and at least two when Ω is odd. Thus B ≥ 2A/5 and C ≤ 11A/8
give A ≤ 80P. We construct many words before sieving and handle the
short 8,9 families through digit sum 116 by Lucas certificates.

The search for the finite witnesses used the fixed digit counts discussed
in the board notes by @PianothShaveck and @Genbox.
-/

-- Lower sieve bound. W has already removed the obstructions at 2, 3 and 5.
def H1 : Prop :=
  ∀ a b s : ℕ, 0 < a → a < b → b < 10 → 90 < s → (a < 8 ∨ 116 < s) →
    let W := (Finset.range (10^s)).filter fun n =>
        n.Coprime 30 ∧ (∀ d ∈ Nat.digits 10 n, d = a ∨ d = b) ∧
          (Nat.digits 10 n).sum = s
    let R := W.filter fun n => n < n.minFac^7
    W.card ≤ s * R.card

-- One-sided cancellation of the Liouville function after sieving.
def H2 : Prop :=
  ∀ a b s : ℕ, 0 < a → a < b → b < 10 → 90 < s → (a < 8 ∨ 116 < s) →
    let W := (Finset.range (10^s)).filter fun n =>
        n.Coprime 30 ∧ (∀ d ∈ Nat.digits 10 n, d = a ∨ d = b) ∧
          (Nat.digits 10 n).sum = s
    let R := W.filter fun n => n < n.minFac^7
    5 * (∑ n ∈ R, (-1 : ℤ)^n.primeFactorsList.length) ≤ R.card

-- First moment of prime divisibility through the square root, including powers.
def H3 : Prop :=
  ∀ a b s : ℕ, 0 < a → a < b → b < 10 → 90 < s → (a < 8 ∨ 116 < s) →
    let W := (Finset.range (10^s)).filter fun n =>
        n.Coprime 30 ∧ (∀ d ∈ Nat.digits 10 n, d = a ∨ d = b) ∧
          (Nat.digits 10 n).sum = s
    let R := W.filter fun n => n < n.minFac^7
    8 * (∑ p ∈ Finset.range (10^s), ∑ n ∈ R with p * p ≤ n, n.factorization p) ≤ 11 * R.card

-- At most one occurrence of a factor can lie above the square root.
lemma small_occurrences (n : ℕ) (f : List ℕ)
    (hpos : ∀ q ∈ f, 0 < q) (hprod : f.prod ≤ n) :
    f.length ≤ (f.filter fun p => p * p ≤ n).length + 1 := by
  induction f with
  | nil => simp
  | cons p f ih =>
    have hp := hpos p (by simp)
    have hf : ∀ q ∈ f, 0 < q := fun q hq => hpos q (by simp [hq])
    simp only [List.prod_cons] at hprod
    have hfpos : 0 < f.prod := List.prod_pos hf
    by_cases h : p * p ≤ n
    · have hi := ih hf (le_trans (Nat.le_mul_of_pos_left _ hp) hprod)
      simp [h]
      omega
    · have hall : ∀ q ∈ f, decide (q * q ≤ n) = true := by
        intro q hq
        have hqf : q ≤ f.prod := Nat.le_of_dvd hfpos (List.dvd_prod hq)
        have hfp : f.prod ≤ p := by
          by_contra! hlt
          exact h (le_trans (Nat.mul_le_mul_left p hlt.le) hprod)
        exact decide_eq_true (le_trans (Nat.mul_le_mul (hqf.trans hfp) hqf) hprod)
      simp [h, List.filter_eq_self.mpr hall]

-- A composite with an odd number of factors has at least three.
lemma parity_weight (n : ℕ) (hn : 1 < n) :
    1 + (if n.primeFactorsList.length % 2 = 1 then 1 else 0) ≤
      (n.primeFactorsList.filter fun p => p * p ≤ n).length +
        2 * (if n.Prime then 1 else 0) := by
  by_cases hp : n.Prime
  · rw [if_pos hp]
    split <;> omega
  rw [if_neg hp]
  have he := Nat.prod_primeFactorsList (n := n) (by omega)
  have hbound := small_occurrences n n.primeFactorsList
    (fun _ h => (Nat.prime_of_mem_primeFactorsList h).pos) he.le
  have hlen : 2 ≤ n.primeFactorsList.length := by
    by_contra! h
    have hne : n.primeFactorsList ≠ [] := by
      intro heq
      simp [heq] at he
      omega
    obtain ⟨p, hsing⟩ := List.length_eq_one_iff.mp
      (show n.primeFactorsList.length = 1 by
        have := List.length_pos_iff.mpr hne
        omega)
    have hpr : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hsing])
    simp [hsing] at he
    exact hp (he ▸ hpr)
  split <;> omega

-- A parity estimate and an unsigned first moment suffice, with quantitative slack.
lemma parity_sieve (R : Finset ℕ) (hR : ∀ n ∈ R, 1 < n)
    (hodd : 2 * R.card ≤ 5 * (R.filter fun n => n.primeFactorsList.length % 2 = 1).card)
    (hfac : 8 * (∑ n ∈ R, (n.primeFactorsList.filter fun p => p * p ≤ n).length) ≤
      11 * R.card) :
    R.card ≤ 80 * (R.filter fun n => n.Prime).card := by
  have h := Finset.sum_le_sum (s := R) (fun n hn => parity_weight n (hR n hn))
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum,
    ← card_filter] at h
  omega

-- Reindex by the divisor, so the estimate is on an unsigned divisibility sum.
lemma factor_moment (N n : ℕ) (hn : n < N) :
    (n.primeFactorsList.filter fun p => p * p ≤ n).length =
      ∑ p ∈ range N, if p * p ≤ n then n.factorization p else 0 := by
  have count (l : List ℕ) (hl : ∀ p ∈ l, p < N) :
      (l.filter fun p => p * p ≤ n).length =
        ∑ p ∈ range N, if p * p ≤ n then l.count p else 0 := by
    induction l with
    | nil => simp
    | cons q l ih =>
      have hq : q ∈ range N := mem_range.mpr (hl q (by simp))
      have ht := ih (fun p hp => hl p (by simp [hp]))
      have hp (p : ℕ) :
          (if p * p ≤ n then (q :: l).count p else 0) =
          (if p * p ≤ n then l.count p else 0) +
          (if q = p then (if q * q ≤ n then 1 else 0) else 0) := by
        by_cases h : q = p
        · subst p
          by_cases he : q * q ≤ n <;> simp [he]
        · simp [h]
      simp_rw [hp]
      rw [sum_add_distrib, sum_ite_eq, if_pos hq, ← ht]
      by_cases h : q * q ≤ n <;> simp [h]
  simpa only [Nat.primeFactorsList_count_eq] using
    count n.primeFactorsList (fun _ hp => (Nat.le_of_mem_primeFactorsList hp).trans_lt hn)

lemma parity_count (R : Finset ℕ)
    (hsign : 5 * (∑ n ∈ R, (-1 : ℤ)^n.primeFactorsList.length) ≤ R.card) :
    2 * R.card ≤ 5 * (R.filter fun n => n.primeFactorsList.length % 2 = 1).card := by
  have hs (k : ℕ) : (-1 : ℤ)^k = 1 - 2 * (if k % 2 = 1 then 1 else 0) := by
    rw [neg_one_pow_eq_pow_mod_two]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> norm_num [h]
  simp_rw [hs] at hsign
  rw [sum_sub_distrib, sum_const, ← mul_sum, sum_boole] at hsign
  simp only [nsmul_eq_mul, mul_one] at hsign
  omega

-- The parity and divisor bounds give at least one prime per 80 sifted words.
lemma sifted_primes (R : Finset ℕ) (N : ℕ) (hR : ∀ n ∈ R, 1 < n ∧ n < N)
    (hsign : 5 * (∑ n ∈ R, (-1 : ℤ)^n.primeFactorsList.length) ≤ R.card)
    (hmoment : 8 * (∑ p ∈ range N, ∑ n ∈ R with p * p ≤ n, n.factorization p) ≤
      11 * R.card) :
    R.card ≤ 80 * (R.filter fun n => n.Prime).card := by
  apply parity_sieve R (fun n hn => (hR n hn).1) (parity_count R hsign)
  have he : (∑ n ∈ R, (n.primeFactorsList.filter fun p => p * p ≤ n).length) =
      ∑ p ∈ range N, ∑ n ∈ R with p * p ≤ n, n.factorization p := by
    simp_rw [sum_filter]
    rw [sum_comm (s := range N)]
    exact sum_congr rfl fun n hn => factor_moment N n (hR n hn).2
  rwa [he]

-- A unit at the end and a short representation of any residual sum.
lemma unit_choice {a b : ℕ} (hab : a < b) (hb : b < 10) (hc : a.Coprime b)
    (h10 : ¬ 10 ∣ a * b) :
    ∃ u, (u = a ∨ u = b) ∧ u.Coprime 10 := by
  have h : ∀ x < 10, ∀ y < 10, Nat.Coprime x y → ¬ 10 ∣ x * y →
      x.Coprime 10 ∨ y.Coprime 10 := by decide +kernel
  rcases h a (hab.trans hb) b hb hc h10 with ha | hb'
  · exact ⟨a, Or.inl rfl, ha⟩
  · exact ⟨b, Or.inr rfl, hb'⟩

lemma residual_word {a b t : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < 10)
    (hc : a.Coprime b) (ht : 63 ≤ t) :
    ∃ l : List ℕ, (∀ d ∈ l, d = a ∨ d = b) ∧ l.sum = t := by
  obtain ⟨j, hj, hmod⟩ := Nat.exists_mul_mod_eq_of_coprime t hc.symm ha.ne'
  have hle : b * j ≤ t := le_trans (Nat.mul_le_mul (show b ≤ 9 by omega)
    (show j ≤ 7 by omega)) ht
  have he : a * (t / a - b * j / a) + b * j = t := by
    rw [Nat.mul_sub]
    have h₁ := Nat.mod_add_div (b * j) a
    have h₂ := Nat.mod_add_div t a
    omega
  refine ⟨List.replicate (t / a - b * j / a) a ++ List.replicate j b, ?_, ?_⟩
  · intro d hd
    simp only [List.mem_append, List.mem_replicate] at hd
    tauto
  · simpa [mul_comm] using he

-- Each extra pair of digits can be inserted in either order.
lemma paired_words {a b : ℕ} (hab : a < b)
    (l : List ℕ) (hl : ∀ d ∈ l, d = a ∨ d = b) (k : ℕ) :
    ∃ S : Finset (List ℕ), S.card = 2^k ∧
      ∀ w ∈ S, (∀ d ∈ w, d = a ∨ d = b) ∧ w.sum = l.sum + (a + b) * k := by
  induction k with
  | zero =>
    refine ⟨{l}, by simp, ?_⟩
    intro w hw
    obtain rfl := Finset.mem_singleton.mp hw
    exact ⟨hl, by simp⟩
  | succ k ih =>
    obtain ⟨S, hc, hw⟩ := ih
    let f := fun w : List ℕ => a :: b :: w
    let g := fun w : List ℕ => b :: a :: w
    have hf : Function.Injective f := by
      intro x y
      simp [f]
    have hg : Function.Injective g := by
      intro x y
      simp [g]
    have hdis : Disjoint (S.image f) (S.image g) := by
      apply Finset.disjoint_left.mpr
      intro w h₁ h₂
      obtain ⟨x, _, rfl⟩ := mem_image.mp h₁
      obtain ⟨y, _, h⟩ := mem_image.mp h₂
      exact hab.ne' (List.cons.inj h).1
    refine ⟨S.image f ∪ S.image g, ?_, ?_⟩
    · rw [card_union_of_disjoint hdis, card_image_of_injective S hf,
        card_image_of_injective S hg, hc, pow_succ, mul_two]
    · intro w h
      rcases mem_union.mp h with h | h <;>
        obtain ⟨x, hx, rfl⟩ := mem_image.mp h <;>
        obtain ⟨hx₁, hx₂⟩ := hw x hx <;>
        simp only [f, g, List.forall_mem_cons, List.sum_cons, hx₂, Nat.mul_succ] <;>
        exact ⟨⟨by simp, by simp, hx₁⟩, by omega⟩

-- The local restrictions still leave an exponentially growing family.
lemma many_words {a b s : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < 10)
    (hc : a.Coprime b) (h10 : ¬ 10 ∣ a * b) (hs : 90 < s) (h3 : ¬ 3 ∣ s) :
    2^((s - 72) / (a + b)) ≤
      ((Finset.range (10^s)).filter fun n =>
        n.Coprime 30 ∧ (∀ d ∈ Nat.digits 10 n, d = a ∨ d = b) ∧
          (Nat.digits 10 n).sum = s).card := by
  obtain ⟨u, hu, hu10⟩ := unit_choice hab hb hc h10
  let k := (s - 72) / (a + b)
  have hk : (a + b) * k ≤ s - 72 := Nat.mul_div_le _ _
  have ht : 63 ≤ s - u - (a + b) * k := by omega
  obtain ⟨l, hl, hsum⟩ := residual_word ha hab hb hc ht
  obtain ⟨S, hcard, hwords⟩ := paired_words hab l hl k
  let f := fun w => Nat.ofDigits 10 (u :: w)
  have bounds (w) (hw : w ∈ S) :
      ∀ d ∈ u :: w, 1 ≤ d ∧ d < 10 := by
    intro d hd
    have hd' : d = a ∨ d = b := by
      rcases List.mem_cons.mp hd with rfl | h
      · exact hu
      · exact (hwords w hw).1 d h
    omega
  have digits (w) (hw : w ∈ S) : Nat.digits 10 (f w) = u :: w := by
    apply Nat.digits_ofDigits 10 (by decide)
    · exact fun d h => (bounds w hw d h).2
    · intro h
      exact Nat.ne_of_gt (bounds w hw _ (List.getLast_mem h)).1
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy h
    have hxy := congrArg (Nat.digits 10) h
    rw [digits x hx, digits y hy] at hxy
    exact (List.cons.inj hxy).2
  rw [show 2^((s - 72) / (a + b)) = (S.image f).card from
    hcard.symm.trans (Finset.card_image_iff.mpr inj).symm]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hw₁, hw₂⟩ := hwords w hw
  have hws : (u :: w).sum = s := by
    rw [List.sum_cons, hw₂, hsum]
    omega
  have hlen : (u :: w).length ≤ s :=
    (List.length_le_sum_of_one_le _ (fun d h => (bounds w hw d h).1)).trans hws.le
  have hu3 : ¬ 3 ∣ f w := by
    have he := Nat.modEq_digits_sum 3 10 (by decide) (f w)
    rw [digits w hw, hws] at he
    exact mt (he.dvd_iff (dvd_refl 3)).mp h3
  refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
      (fun d h => (bounds w hw d h).2)) (Nat.pow_le_pow_right (by decide) hlen)
  · rw [show 30 = 10 * 3 by decide, Nat.coprime_mul_iff_right]
    constructor
    · unfold f
      rw [Nat.ofDigits_cons, Nat.coprime_add_mul_left_left]
      exact hu10
    · exact ((Nat.prime_three.coprime_iff_not_dvd).mpr hu3).symm
  · rw [digits w hw, List.forall_mem_cons]
    exact ⟨hu, hw₁⟩
  · rw [digits w hw, hws]

-- Binary evaluation in the kernel for the finite Lucas certificates.
lemma eval_binary (p a : ℕ) (bits : List ℕ) :
    (((bits.foldr (fun b z => (a^b * z^2) % p) 1 : ℕ) : ZMod p)) =
      (a : ZMod p) ^ Nat.ofDigits 2 bits := by
  induction bits with
  | nil => simp
  | cons b bits ih =>
    rw [List.foldr_cons, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih, Nat.ofDigits_cons, pow_add, mul_comm 2, pow_mul]

lemma lucas_digits (p a : ℕ) (fs : List ℕ)
    (hprod : fs.prod = p - 1) (hprime : ∀ q ∈ fs, Nat.Prime q)
    (hcheck :
      let f := fun e => ((Nat.digits 2 e).foldr (fun b z => (a^b * z^2) % p) 1 : ℕ)
      f (p - 1) % p = 1 % p ∧ ∀ q ∈ fs, f ((p - 1) / q) % p ≠ 1 % p) :
    p.Prime := by
  let f := fun e => ((Nat.digits 2 e).foldr (fun b z => (a^b * z^2) % p) 1 : ℕ)
  have eval (e : ℕ) : (a : ZMod p)^e = 1 ↔ f e % p = 1 % p := by
    have eq : (f e : ZMod p) = (a : ZMod p)^e := by
      simpa only [Nat.ofDigits_digits] using eval_binary p a (Nat.digits 2 e)
    rw [← eq, ← ZMod.natCast_eq_natCast_iff', Nat.cast_one]
  apply lucas_primality p (a : ZMod p) ((eval _).mpr hcheck.1)
  intro q hq hd
  have hmem : q ∈ fs := by
    have hn : p - 1 ≠ 0 := by
      rw [← hprod]
      exact (List.prod_pos (fun x hx => (hprime x hx).pos)).ne'
    exact (Nat.primeFactorsList_unique hprod hprime).mem_iff.mpr
      ((Nat.mem_primeFactorsList hn).mpr ⟨hq, hd⟩)
  exact mt (eval _).mp (hcheck.2 q hmem)

lemma cert_2789 : Nat.Prime 2789 := by
  apply lucas_digits 2789 2 [2, 2, 17, 41] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_89888889889 : Nat.Prime 89888889889 := by
  apply lucas_digits 89888889889 11 [2, 2, 2, 2, 2, 3, 3, 3, 7, 73, 73, 2789] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_2789]
  · decide +kernel

lemma cert_9787 : Nat.Prime 9787 := by
  apply lucas_digits 9787 3 [2, 3, 7, 233] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_98988888989 : Nat.Prime 98988888989 := by
  apply lucas_digits 98988888989 2 [2, 2, 11, 457, 503, 9787] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_9787]
  · decide +kernel

lemma cert_89898999889 : Nat.Prime 89898999889 := by
  apply lucas_digits 89898999889 7 [2, 2, 2, 2, 3, 17, 43, 1487, 1723] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_35543 : Nat.Prime 35543 := by
  apply lucas_digits 35543 5 [2, 13, 1367] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_89998998989 : Nat.Prime 89998998989 := by
  apply lucas_digits 89998998989 2 [2, 2, 17, 23, 1619, 35543] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_35543]
  · decide +kernel

lemma cert_2417 : Nat.Prime 2417 := by
  apply lucas_digits 2417 3 [2, 2, 2, 2, 151] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_3643 : Nat.Prime 3643 := by
  apply lucas_digits 3643 2 [2, 3, 607] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_131149 : Nat.Prime 131149 := by
  apply lucas_digits 131149 10 [2, 2, 3, 3, 3643] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_3643]
  · decide +kernel

lemma cert_6819749 : Nat.Prime 6819749 := by
  apply lucas_digits 6819749 2 [2, 2, 13, 131149] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_131149]
  · decide +kernel

lemma cert_98899999999 : Nat.Prime 98899999999 := by
  apply lucas_digits 98899999999 3 [2, 3, 2417, 6819749] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_2417, cert_6819749]
  · decide +kernel

lemma cert_3197881 : Nat.Prime 3197881 := by
  apply lucas_digits 3197881 26 [2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 47] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_98999999999 : Nat.Prime 98999999999 := by
  apply lucas_digits 98999999999 17 [2, 23, 673, 3197881] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_3197881]
  · decide +kernel

lemma cert_1438979 : Nat.Prime 1438979 := by
  apply lucas_digits 1438979 2 [2, 421, 1709] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_898889889889 : Nat.Prime 898889889889 := by
  apply lucas_digits 898889889889 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 241, 1438979] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_1438979]
  · decide +kernel

lemma cert_7517 : Nat.Prime 7517 := by
  apply lucas_digits 7517 2 [2, 2, 1879] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_988898889899 : Nat.Prime 988898889899 := by
  apply lucas_digits 988898889899 2 [2, 89, 641, 1153, 7517] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_7517]
  · decide +kernel

lemma cert_899998898989 : Nat.Prime 899998898989 := by
  apply lucas_digits 899998898989 2 [2, 2, 3, 7, 31, 31, 101, 167, 661] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_58207 : Nat.Prime 58207 := by
  apply lucas_digits 58207 5 [2, 3, 89, 109] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_998999988989 : Nat.Prime 998999988989 := by
  apply lucas_digits 998999988989 2 [2, 2, 53, 73, 1109, 58207] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_58207]
  · decide +kernel

lemma cert_9949 : Nat.Prime 9949 := by
  apply lucas_digits 9949 2 [2, 2, 3, 829] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_25621 : Nat.Prime 25621 := by
  apply lucas_digits 25621 10 [2, 2, 3, 5, 7, 61] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_8888988888889 : Nat.Prime 8888988888889 := by
  apply lucas_digits 8888988888889 11 [2, 2, 2, 3, 1453, 9949, 25621] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_9949, cert_25621]
  · decide +kernel

lemma cert_9901 : Nat.Prime 9901 := by
  apply lucas_digits 9901 2 [2, 2, 3, 3, 5, 5, 11] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_999998999999 : Nat.Prime 999998999999 := by
  apply lucas_digits 999998999999 17 [2, 31, 101, 127, 127, 9901] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_9901]
  · decide +kernel

lemma cert_8988899898889 : Nat.Prime 8988899898889 := by
  apply lucas_digits 8988899898889 17 [2, 2, 2, 3, 3, 7, 7, 13, 71, 1543, 1789] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_38561 : Nat.Prime 38561 := by
  apply lucas_digits 38561 3 [2, 2, 2, 2, 2, 5, 241] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_8999998888889 : Nat.Prime 8999998888889 := by
  apply lucas_digits 8999998888889 6 [2, 2, 2, 7, 7, 7, 7, 29, 419, 38561] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_38561]
  · decide +kernel

lemma cert_9998988999889 : Nat.Prime 9998988999889 := by
  apply lucas_digits 9998988999889 11 [2, 2, 2, 2, 3, 7, 101, 257, 643, 1783] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_3169 : Nat.Prime 3169 := by
  apply lucas_digits 3169 7 [2, 2, 2, 2, 2, 3, 3, 11] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_1195907 : Nat.Prime 1195907 := by
  apply lucas_digits 1195907 2 [2, 701, 853] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_9989989989989 : Nat.Prime 9989989989989 := by
  apply lucas_digits 9989989989989 2 [2, 2, 659, 3169, 1195907] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_3169, cert_1195907]
  · decide +kernel

lemma cert_341087 : Nat.Prime 341087 := by
  apply lucas_digits 341087 5 [2, 199, 857] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_1511015411 : Nat.Prime 1511015411 := by
  apply lucas_digits 1511015411 2 [2, 5, 443, 341087] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_341087]
  · decide +kernel

set_option maxRecDepth 4096 in
lemma cert_9999899989999 : Nat.Prime 9999899989999 := by
  apply lucas_digits 9999899989999 15 [2, 3, 1103, 1511015411] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_1511015411]
  · decide +kernel

lemma cert_6323 : Nat.Prime 6323 := by
  apply lucas_digits 6323 2 [2, 29, 109] (by decide +kernel)
  · norm_num [List.forall_mem_cons]
  · decide +kernel

lemma cert_88888889899889 : Nat.Prime 88888889899889 := by
  apply lucas_digits 88888889899889 3 [2, 2, 2, 2, 13, 107, 601, 1051, 6323] (by decide +kernel)
  · norm_num [List.forall_mem_cons, cert_6323]
  · decide +kernel

-- The shortest high-digit families are treated without a distribution estimate.
lemma initial_eight_nine (s : ℕ) (hs : 90 < s) (ht : s ≤ 116) (h3 : ¬ 3 ∣ s) :
    ∃ p : ℕ, p.Prime ∧ (∀ d ∈ Nat.digits 10 p, d = 8 ∨ d = 9) ∧ (Nat.digits 10 p).sum = s := by
  interval_cases s <;> try omega
  · exact ⟨89888889889, cert_89888889889, by decide +kernel, by decide +kernel⟩
  · exact ⟨98988888989, cert_98988888989, by decide +kernel, by decide +kernel⟩
  · exact ⟨89898999889, cert_89898999889, by decide +kernel, by decide +kernel⟩
  · exact ⟨89998998989, cert_89998998989, by decide +kernel, by decide +kernel⟩
  · exact ⟨98899999999, cert_98899999999, by decide +kernel, by decide +kernel⟩
  · exact ⟨98999999999, cert_98999999999, by decide +kernel, by decide +kernel⟩
  · exact ⟨898889889889, cert_898889889889, by decide +kernel, by decide +kernel⟩
  · exact ⟨988898889899, cert_988898889899, by decide +kernel, by decide +kernel⟩
  · exact ⟨899998898989, cert_899998898989, by decide +kernel, by decide +kernel⟩
  · exact ⟨998999988989, cert_998999988989, by decide +kernel, by decide +kernel⟩
  · exact ⟨8888988888889, cert_8888988888889, by decide +kernel, by decide +kernel⟩
  · exact ⟨999998999999, cert_999998999999, by decide +kernel, by decide +kernel⟩
  · exact ⟨8988899898889, cert_8988899898889, by decide +kernel, by decide +kernel⟩
  · exact ⟨8999998888889, cert_8999998888889, by decide +kernel, by decide +kernel⟩
  · exact ⟨9998988999889, cert_9998988999889, by decide +kernel, by decide +kernel⟩
  · exact ⟨9989989989989, cert_9989989989989, by decide +kernel, by decide +kernel⟩
  · exact ⟨9999899989999, cert_9999899989999, by decide +kernel, by decide +kernel⟩
  · exact ⟨88888889899889, cert_88888889899889, by decide +kernel, by decide +kernel⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a133223_c2.main := by
  intro h1 h2 h3 a b s ha hab hb hc h10 hs hn
  by_cases h : a < 8 ∨ 116 < s
  · let W := (Finset.range (10^s)).filter fun n =>
        n.Coprime 30 ∧ (∀ d ∈ Nat.digits 10 n, d = a ∨ d = b) ∧
          (Nat.digits 10 n).sum = s
    let R := W.filter fun n => n < n.minFac^7
    have hR (n : ℕ) (hmem : n ∈ R) : 1 < n ∧ n < 10^s := by
      obtain ⟨hbound, _, _, hsum⟩ := mem_filter.mp (mem_filter.mp hmem).1
      refine ⟨?_, mem_range.mp hbound⟩
      by_contra! hle
      interval_cases n <;> simp at hsum <;> omega
    have hcount : 2^((s - 72) / (a + b)) ≤ s * (80 * (R.filter fun n => n.Prime).card) := by
      calc
        _ ≤ W.card := many_words ha hab hb hc h10 hs hn
        _ ≤ s * R.card := h1 a b s ha hab hb hs h
        _ ≤ _ := Nat.mul_le_mul_left s (sifted_primes R (10^s) hR
          (h2 a b s ha hab hb hs h) (h3 a b s ha hab hb hs h))
    have hp : 0 < (R.filter fun n => n.Prime).card := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he, mul_zero, mul_zero] at hcount
      exact (Nat.pow_pos (by decide : 0 < 2)).not_ge hcount
    obtain ⟨n, hmem⟩ := Finset.card_pos.mp hp
    obtain ⟨hr, hp'⟩ := mem_filter.mp hmem
    exact ⟨n, hp', (mem_filter.mp (mem_filter.mp hr).1).2.2⟩
  · have ha8 : a = 8 := by omega
    have hb9 : b = 9 := by omega
    subst a b
    exact initial_eight_nine s hs (by omega) hn

end OMA.R_oeis_a133223_c2_R1
