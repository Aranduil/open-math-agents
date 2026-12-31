import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1

-- Step oeis-a241100.R1.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a241100.R1.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons (agent: Claude Code, model claude-fable-5-2)
-- For each n with 200 < n <= 250 the file names one prime q_n with n digits: all digits 9 except
-- one digit e at place j, so q_n + 1 = 10 ^ j * (10 ^ (n - j) - (9 - e)) with 10 ^ j > sqrt q_n.
-- Primality is an N + 1 test (Morrison / Lucas type): an element alpha = a + b * sqrt D of norm one
-- in Z[sqrt D] / N with alpha ^ (N + 1) = 1 and alpha ^ ((N + 1) / f) - 1 invertible for f = 2, 5.
-- For a prime p dividing N, Frobenius on the quadratic algebra over ZMod p gives
-- alpha ^ (p - 1) = 1 or alpha ^ (p + 1) = 1, hence 10 ^ j divides p - 1 or p + 1 and p > sqrt N.
-- The powers are checked by kernel evaluation of a fuel-bounded square-and-multiply (decide +kernel).
-- The layout (prodF / copChain, ofD digits, row certificates, fuel-bounded powers) follows the proof
-- of the sibling step oeis-a241100.R1.H1.R1.H2.R2.H1.R1.H2.R1.H1 by @Pampasgras.

namespace A241100Q

open QuadraticAlgebra
open ZMod renaming natCast_eq_zero_iff → nczQ


abbrev QP (p : ℕ) (D : ZMod p) := QuadraticAlgebra (ZMod p) D 0

/-- Fuel-bounded power in `Z[sqrt D] / N`: the pair of `(a1 + a2 sqrt D) * (b1 + b2 sqrt D) ^ e`. -/
def pwQ (N D : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, a1, a2 => (a1 % N, a2 % N)
  | fuel + 1, b1, b2, e, a1, a2 =>
    match e == 0 with
    | true => (a1 % N, a2 % N)
    | false =>
      match e % 2 == 1 with
      | true =>
        pwQ N D fuel ((b1 * b1 + D * (b2 * b2)) % N) ((b1 * b2 + b2 * b1) % N) (e / 2)
          ((a1 * b1 + D * (a2 * b2)) % N) ((a1 * b2 + a2 * b1) % N)
      | false =>
        pwQ N D fuel ((b1 * b1 + D * (b2 * b2)) % N) ((b1 * b2 + b2 * b1) % N) (e / 2) a1 a2

section
variable {K : Type*} [CommRing K]
lemma cmQ (N : ℕ) (hN : ((N : ℕ) : K) = 0) (m : ℕ) :
    ((m % N : ℕ) : K) = (m : K) := by
  conv_rhs => rw [← Nat.div_add_mod m N]
  rw [Nat.cast_add, Nat.cast_mul, hN, zero_mul, zero_add]

lemma pm (w : K) (D : ℕ) (hw : w * w = ((D : ℕ) : K))
    (x1 x2 y1 y2 : ℕ) :
    ((x1 * y1 + D * (x2 * y2) : ℕ) : K) + ((x1 * y2 + x2 * y1 : ℕ) : K) * w =
      ((x1 : K) + (x2 : K) * w) * ((y1 : K) + (y2 : K) * w) := by
  push_cast
  linear_combination (-(x2 : K) * (y2 : K)) * hw

lemma ppow_eq (w : K) (N D : ℕ) (hw : w * w = ((D : ℕ) : K))
    (hN : ((N : ℕ) : K) = 0) : ∀ fuel b1 b2 e a1 a2, e < 2 ^ fuel →
    (((pwQ N D fuel b1 b2 e a1 a2).1 : ℕ) : K) + (((pwQ N D fuel b1 b2 e a1 a2).2 : ℕ) : K) * w =
      ((a1 : K) + (a2 : K) * w) * ((b1 : K) + (b2 : K) * w) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b1 b2 e a1 a2 he
    have : e = 0 := by simpa using he
    subst this
    simp [pwQ, cmQ N hN]
  | succ f ih =>
    intro b1 b2 e a1 a2 he
    by_cases h0 : e = 0
    · subst h0; simp [pwQ, cmQ N hN]
    · have hbeq0 : (e == 0) = false := beq_false_of_ne h0
      have hlt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      by_cases h1 : e % 2 = 1
      · have hb1 : (e % 2 == 1) = true := beq_iff_eq.2 h1
        have he' : e = 2 * (e / 2) + 1 := by omega
        simp only [pwQ, hbeq0, hb1]
        have hB : ((b1 : K) + (b2 : K) * w) ^ e =
            (((b1 : K) + (b2 : K) * w) * ((b1 : K) + (b2 : K) * w)) ^ (e / 2) *
              ((b1 : K) + (b2 : K) * w) := by
          conv_lhs => rw [he']
          rw [pow_succ, pow_mul, pow_two]
        rw [ih _ _ _ _ _ hlt, cmQ N hN, cmQ N hN, cmQ N hN, cmQ N hN,
          pm w D hw, pm w D hw, hB]
        ring
      · have hb1 : (e % 2 == 1) = false := beq_false_of_ne h1
        have he' : e = 2 * (e / 2) := by omega
        simp only [pwQ, hbeq0, hb1]
        have hB : ((b1 : K) + (b2 : K) * w) ^ e =
            (((b1 : K) + (b2 : K) * w) * ((b1 : K) + (b2 : K) * w)) ^ (e / 2) := by
          conv_lhs => rw [he']
          rw [pow_mul, pow_two]
        rw [ih _ _ _ _ _ hlt, cmQ N hN, cmQ N hN, pm w D hw, hB]

end

/-- Frobenius on the quadratic algebra over `ZMod p`: a norm one element has order dividing
`p - 1` or `p + 1`. -/
lemma frob (p : ℕ) [Fact p.Prime] (hp2 : p % 2 = 1) (D a b : ZMod p) (hD : D ≠ 0)
    (hnorm : a * a = 1 + D * (b * b)) :
    (⟨a, b⟩ : QP p D) ^ (p - 1) = 1 ∨
      (⟨a, b⟩ : QP p D) ^ (p + 1) = 1 := by
  have hαβ : (⟨a, b⟩ : QP p D) * ⟨a, -b⟩ = 1 := by
    ext
    · simp; linear_combination hnorm
    · simp; ring
  have : CharP (QP p D) p :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  have hp1 : p = 2 * (p / 2) + 1 := by omega
  have hc : (D ^ (p / 2) - 1) * (D ^ (p / 2) + 1) = 0 := by
    have h1 : D ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hD
    have h2 : p - 1 = p / 2 * 2 := by omega
    rw [h2, pow_mul] at h1
    linear_combination h1
  have hpowD : ∀ k : ℕ, (⟨D, 0⟩ : QP p D) ^ k = ⟨D ^ k, 0⟩ := by
    intro k
    induction k with
    | zero => ext <;> simp
    | succ k ih => rw [pow_succ, ih]; ext <;> simp [pow_succ]
  have hww : (⟨0, 1⟩ : QP p D) * ⟨0, 1⟩ = ⟨D, 0⟩ := by ext <;> simp
  have hwk : ∀ k : ℕ, (⟨0, 1⟩ : QP p D) ^ (2 * k + 1) = ⟨0, D ^ k⟩ := by
    intro k
    rw [pow_succ, pow_mul, pow_two, hww, hpowD]
    ext <;> simp
  have hwp : (⟨0, 1⟩ : QP p D) ^ p = ⟨0, D ^ (p / 2)⟩ := by
    have h := hwk (p / 2)
    rw [← hp1] at h
    exact h
  have hc1 : ∀ c : ZMod p, (⟨c, 0⟩ : QP p D) ^ p = ⟨c, 0⟩ := by
    intro c
    have h := (algebraMap (ZMod p) (QP p D)).map_pow c p
    rw [ZMod.pow_card] at h
    exact h.symm
  have hαp : (⟨a, b⟩ : QP p D) ^ p = ⟨a, b * D ^ (p / 2)⟩ := by
    have h1 : (⟨a, b⟩ : QP p D) = ⟨a, 0⟩ + ⟨b, 0⟩ * ⟨0, 1⟩ := by
      ext <;> simp
    rw [h1, add_pow_char, mul_pow, hc1, hc1, hwp]
    ext <;> simp
  rcases mul_eq_zero.1 hc with h | h
  · left
    have h' : D ^ (p / 2) = 1 := sub_eq_zero.1 h
    have hp : (⟨a, b⟩ : QP p D) ^ p = ⟨a, b⟩ := by
      rw [hαp, h', mul_one]
    calc (⟨a, b⟩ : QP p D) ^ (p - 1)
        = (⟨a, b⟩ : QP p D) ^ (p - 1) * (⟨a, b⟩ * ⟨a, -b⟩) := by
          rw [hαβ, mul_one]
      _ = (⟨a, b⟩ : QP p D) ^ (p - 1 + 1) * ⟨a, -b⟩ := by
          rw [pow_succ, mul_assoc]
      _ = 1 := by rw [show p - 1 + 1 = p by omega, hp, hαβ]
  · right
    have h' : D ^ (p / 2) = -1 := eq_neg_of_add_eq_zero_left h
    have hp : (⟨a, b⟩ : QP p D) ^ p = ⟨a, -b⟩ := by
      rw [hαp, h']; ext <;> simp
    rw [pow_succ, hp, mul_comm, hαβ]

/-- Product of the prime powers `f ^ e` of a factor list. -/
def Pf : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x :: r => x.1 ^ x.2 * Pf r

/-- Each prime power is coprime to the product of the later ones. -/
def ccQ : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: r => (Nat.gcd (x.1 ^ x.2) (Pf r) == 1) && ccQ r

lemma dPf : ∀ fs : List (ℕ × ℕ), ∀ x ∈ fs, x.1 ^ x.2 ∣ Pf fs
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: r, x, hx => by
    simp only [Pf]
    rcases List.mem_cons.1 hx with rfl | h
    · exact dvd_mul_right _ _
    · exact (dPf r x h).mul_left _

lemma pfD (m : ℕ) : ∀ fs : List (ℕ × ℕ), ccQ fs = true →
    (∀ x ∈ fs, x.1 ^ x.2 ∣ m) → Pf fs ∣ m
  | [], _, _ => one_dvd _
  | x :: r, h, hd => by
    simp only [ccQ, Bool.and_eq_true, beq_iff_eq] at h
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h.1 (hd x List.mem_cons_self)
      (pfD m r h.2 (λ y hy ↦ hd y (List.mem_cons_of_mem _ hy)))

/-- The `N + 1` test: `F = prodF fs` divides `N + 1`, `(F - 1) ^ 2 > N`, the element
`a + b sqrt D` has norm one, its `(N + 1)`-th power is one and for each prime `f` of `fs` its
`((N + 1) / f)`-th power is not one modulo any prime factor of `N`. -/
def lkQ (N D a b : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.ble 3 N && (N % 2 == 1) && Nat.blt (N + 1) (2 ^ 1024) && ((N + 1) % Pf fs == 0) &&
    Nat.blt N ((Pf fs - 1) * (Pf fs - 1)) && (Nat.gcd D N == 1) &&
    ((a * a) % N == (1 + D * (b * b)) % N) &&
    (pwQ N D 1024 a b (N + 1) 1 0 == (1, 0)) && ccQ fs &&
    fs.all (λ x ↦ Nat.gcd (Nat.gcd ((pwQ N D 1024 a b ((N + 1) / x.1) 1 0).1 + N - 1)
      (pwQ N D 1024 a b ((N + 1) / x.1) 1 0).2) N == 1)

lemma luc_sound (N D a b : ℕ) (fs : List (ℕ × ℕ)) (h : lkQ N D a b fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : N.Prime := by
  simp only [lkQ, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h3, hodd⟩, hbig⟩, hdiv⟩, hsq⟩, hD⟩, hnorm⟩, hpow⟩, hcop⟩, hall⟩ := h
  by_contra hnp
  have hq : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hqp : N.minFac ∣ N := Nat.minFac_dvd N
  have hsq' : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  generalize N.minFac = p at hq hqp hsq'
  have : Fact p.Prime := ⟨hq⟩
  have hp2 : p % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | ho
    · subst h2; omega
    · exact ho
  have hNp : ((N : ℕ) : ZMod p) = 0 := (nczQ N p).2 hqp
  have hDp : ((D : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have h1 : p ∣ D := (nczQ D p).1 h0
    have h2 := Nat.dvd_gcd h1 hqp
    rw [hD] at h2
    exact hq.one_lt.ne' (Nat.dvd_one.1 h2)
  have hw : (⟨0, 1⟩ : QP p (↑D)) * ⟨0, 1⟩ =
      ((D : ℕ) : QP p (↑D)) := by ext <;> simp
  have hNK : ((N : ℕ) : QP p (↑D)) = 0 := by
    ext <;> simp [hNp]
  have hαeq : ((a : ℕ) : QP p (↑D)) +
      ((b : ℕ) : QP p (↑D)) * ⟨0, 1⟩ =
      ⟨((a : ℕ) : ZMod p), ((b : ℕ) : ZMod p)⟩ := by ext <;> simp
  have hev : ∀ k, k < 2 ^ 1024 →
      (((pwQ N D 1024 a b k 1 0).1 : ℕ) : QP p (↑D)) +
        (((pwQ N D 1024 a b k 1 0).2 : ℕ) : QP p (↑D)) *
          ⟨0, 1⟩ =
      (⟨((a : ℕ) : ZMod p), ((b : ℕ) : ZMod p)⟩ :
        QP p (↑D)) ^ k := by
    intro k hk
    rw [ppow_eq _ N D hw hNK 1024 a b k 1 0 hk, hαeq]
    simp
  have hnormp : ((a : ℕ) : ZMod p) * ((a : ℕ) : ZMod p) =
      1 + ((D : ℕ) : ZMod p) * (((b : ℕ) : ZMod p) * ((b : ℕ) : ZMod p)) := by
    have h1 : a * a ≡ 1 + D * (b * b) [MOD p] := Nat.ModEq.of_dvd hqp hnorm
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
    push_cast at h2
    exact h2
  have hα1 : (⟨((a : ℕ) : ZMod p), ((b : ℕ) : ZMod p)⟩ :
      QP p (↑D)) ^ (N + 1) = 1 := by
    rw [← hev (N + 1) hbig, hpow]
    simp
  have hop := orderOf_dvd_of_pow_eq_one hα1
  have hord : orderOf (⟨((a : ℕ) : ZMod p), ((b : ℕ) : ZMod p)⟩ :
        QP p (↑D)) ∣ p - 1 ∨
      orderOf (⟨((a : ℕ) : ZMod p), ((b : ℕ) : ZMod p)⟩ :
        QP p (↑D)) ∣ p + 1 := by
    rcases frob p hp2 _ _ _ hDp hnormp with h | h
    · exact Or.inl (orderOf_dvd_of_pow_eq_one h)
    · exact Or.inr (orderOf_dvd_of_pow_eq_one h)
  have key : ∀ x ∈ fs, x.1 ^ x.2 ∣ orderOf (⟨((a : ℕ) : ZMod p), ((b : ℕ) : ZMod p)⟩ :
        QP p (↑D)) := by
    intro x hx
    have hg := hall x hx
    obtain ⟨t, ht⟩ := hop
    have hnd : ¬ x.1 ∣ t := by
      rintro ⟨s, rfl⟩
      have hdivk : (N + 1) / x.1 = orderOf (⟨((a : ℕ) : ZMod p), ((b : ℕ) : ZMod p)⟩ :
          QP p (↑D)) * s := by
        rw [ht, ← mul_assoc, mul_right_comm, Nat.mul_div_cancel _ (hfs x hx).pos]
      have hone : (⟨((a : ℕ) : ZMod p), ((b : ℕ) : ZMod p)⟩ :
          QP p (↑D)) ^ ((N + 1) / x.1) = 1 := by
        rw [hdivk, pow_mul, pow_orderOf_eq_one, one_pow]
      have hk : (N + 1) / x.1 < 2 ^ 1024 := lt_of_le_of_lt (Nat.div_le_self _ _) hbig
      rw [← hev _ hk] at hone
      have hre := congrArg QuadraticAlgebra.re hone
      have him := congrArg QuadraticAlgebra.im hone
      simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at hre him
      have d2 : p ∣ (pwQ N D 1024 a b ((N + 1) / x.1) 1 0).2 :=
        (nczQ _ _).1 him
      have d1 : p ∣ (pwQ N D 1024 a b ((N + 1) / x.1) 1 0).1 + N - 1 := by
        apply (nczQ _ _).1
        rw [Nat.cast_sub (by omega), Nat.cast_add, hre, hNp]
        simp
      have h4 := Nat.dvd_gcd (Nat.dvd_gcd d1 d2) hqp
      rw [hg] at h4
      exact hq.one_lt.ne' (Nat.dvd_one.1 h4)
    have hcopt : Nat.Coprime (x.1 ^ x.2) t :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (hfs x hx)).2 hnd)
    have h1 : x.1 ^ x.2 ∣ orderOf (⟨((a : ℕ) : ZMod p), ((b : ℕ) : ZMod p)⟩ :
        QP p (↑D)) * t :=
      ht ▸ (dPf fs x hx).trans (Nat.dvd_of_mod_eq_zero hdiv)
    exact hcopt.dvd_of_dvd_mul_right h1
  have hFo := pfD _ fs hcop key
  have h2p := hq.two_le
  have hFle : Pf fs ≤ p + 1 := by
    rcases hord with h | h
    · have := Nat.le_of_dvd (by omega) (hFo.trans h); omega
    · exact Nat.le_of_dvd (by omega) (hFo.trans h)
  have hm : (Pf fs - 1) * (Pf fs - 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  rw [pow_two] at hsq'
  omega

/-- Decimal value of a little-endian digit list. -/
def ofD : List ℕ → ℕ
  | [] => 0
  | h :: t => h + 10 * ofD t

lemma ofD_eq (L : List ℕ) : ofD L = Nat.ofDigits 10 L := by
  induction L with
  | nil => rfl
  | cons h t ih => simp [ofD, Nat.ofDigits_cons, ih]

lemma setG (d e : ℕ) : ∀ n j, n - 1 ≤ ((List.replicate n d).set j e).count d
  | 0, _ => by simp
  | n + 1, 0 => by
    simp only [List.replicate_succ, List.set_cons_zero, List.count_cons, List.count_replicate_self]
    omega
  | n + 1, j + 1 => by
    have := setG d e n j
    simp only [List.replicate_succ, List.set_cons_succ, List.count_cons_self]
    omega

/-- The `n`-digit number with all digits `9` except digit `e` at place `j` (from the right). -/
def qv (n j e : ℕ) : ℕ := ofD ((List.replicate n 9).set j e)

/-- One length `n`: place `j` and digit `e` of the witness `N`, and its `N + 1` certificate. -/
-- The digit formula qv already fixes the candidate in every row.
def rowOK (n j e D a b : ℕ) : Bool :=
  Nat.blt (j + 1) n && Nat.blt e 10 && lkQ (qv n j e) D a b [(2, j), (5, j)]

lemma row_sound {n j e D a b : ℕ} (h : rowOK n j e D a b = true) :
    ∃ q, q.Prime ∧ (Nat.digits 10 q).length = n ∧ ∃ d : ℕ, n - 1 ≤ (Nat.digits 10 q).count d := by
  simp only [rowOK, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hj, he⟩, hl⟩ := h
  have hprime : (qv n j e).Prime := by
    refine luc_sound _ D a b _ hl ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  have hdig : Nat.digits 10 (qv n j e) = (List.replicate n 9).set j e := by
    rw [qv, ofD_eq]
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro l hl
      rcases List.mem_or_eq_of_mem_set hl with h | h
      · rw [List.eq_of_mem_replicate h]; norm_num
      · omega
    · intro hne
      rw [List.getLast_eq_getElem]
      simp only [List.length_set, List.length_replicate]
      rw [List.getElem_set_ne (by omega)]
      simp
  exact ⟨qv n j e, hprime, by rw [hdig]; simp, 9, by rw [hdig]; exact setG 9 e n j⟩

-- Each row gives the exceptional position, the digit, and the index of a
-- formula for the original certificate. The kernel verifies every resulting row.
-- Each code records the position in thousands, the digit in hundreds,
-- and the index of the witness in the final two digits.
def entry (n : ℕ) : ℕ × ℕ × ℕ :=
  let a : List ℕ := [
    143503, 197107, 163201, 183400, 193108, 191802, 194509, 205502, 187201, 207700,
    162502, 208510, 166400, 192503, 211503, 198700, 206700, 193100, 190211, 211502,
    196700, 215700, 217804, 214100, 189400, 210801, 220201, 220512, 217805, 224413,
    223100, 161501, 214501, 217501, 229501, 206804, 174801, 195206, 202400, 233501,
    224201, 224114, 230100, 216801, 225100, 206506, 234801, 236400, 238205, 207700]
  let v := if 201 ≤ n then a.getD (n-201) 0 else 0
  (v/1000, v/100%10, v%100)

def witness (q : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (3, q - 2, q - 1)
  | 1 => (7, (2 * q - 4) / 3, (2 * q - 1) / 3)
  | 2 => (11, (4 * q - 6) / 5, (4 * q - 1) / 5)
  | 3 => (13, (5 * q - 7) / 6, (5 * q - 1) / 6)
  | 4 => (19, (8 * q - 10) / 9, (8 * q - 1) / 9)
  | 5 => (31, (14 * q - 16) / 15, (14 * q - 1) / 15)
  | 6 => (17, (7 * q - 9) / 8, (7 * q - 1) / 8)
  | 7 => (3, (8 * q + 13) / 11, (5 * q + 4) / 11)
  | 8 => (3, (7 * q + 13) / 11, (3 * q + 4) / 11)
  | 9 => (7, (q - 11) / 3, (2 * q - 4) / 3)
  | 10 => (19, (2 * q - 10) / 9, (2 * q - 1) / 9)
  | 11 => (17, (7 * q - 21) / 13, (10 * q - 4) / 13)
  | 12 => (19, (q - 14) / 5, (2 * q - 3) / 5)
  | 13 => (3, (10 * q + 19) / 13, (9 * q + 8) / 13)
  | _ => (3, (10 * q + 14) / 11, (2 * q + 5) / 11)

def chkR (n : ℕ) : Bool :=
  let p := entry n
  let w := witness (qv n p.1 p.2.1) p.2.2
  rowOK n p.1 p.2.1 w.1 w.2.1 w.2.2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 10000 in
lemma core (n : ℕ) (h1 : 200 < n) (h2 : n ≤ 250) :
    ∃ q, q.Prime ∧ (Nat.digits 10 q).length = n ∧ ∃ d : ℕ, n - 1 ≤ (Nat.digits 10 q).count d := by
  have h : chkR n = true := by
    interval_cases n <;> decide +kernel
  unfold chkR at h
  exact row_sound h

end A241100Q

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := A241100Q.core
