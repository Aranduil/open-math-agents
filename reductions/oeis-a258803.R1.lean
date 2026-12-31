import OMAStatements.S_oeis_a258803

-- Reduction oeis-a258803.R1 of A258803: Least prime p such that n = (prime(q)-1)/(prime(p)-1) for some prime q.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a258803_R1

/-
Write the ratio in lowest terms a/b and consider positive scales 2k.
Count the four positions separately, even if two values coincide. The sieve
keeps entries n > 1 whose least prime factor exceeds the cube root of n.
Every composite left by this test is a product p*q with p ≤ q < p².
Mark these semiprime positions, counting squares too.

For one prefix let M count surviving rows and let A, B, C count marked
positions, pairs and triples within rows. We need no estimate for quadruples.
The separate bounds 9 A² ≤ 25 M B and 10 C ≤ 3 B force at least M/126
unmarked rows by the identity proved below and a square completion.
Nonemptiness, the pair bound and the triple bound remain open.
-/

private lemma balanced_factors {n : ℕ} (hn : 1 < n) (hr : n < n.minFac ^ 3)
    (hc : ¬n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p ^ 2 ∧ n = p * q := by
  let p := n.minFac
  let q := n / p
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have he : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hl : p ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [he, ← sq]
    exact Nat.minFac_sq_le_self (by omega) hc
  have hu : q < p ^ 2 := by
    apply lt_of_mul_lt_mul_left _ hp.pos.le
    rw [he, ← pow_succ']
    exact hr
  have hq : q.Prime := by
    by_contra h
    have hqp : 1 < q := hp.one_lt.trans_le hl
    have hle : p ≤ q.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime hqp.ne').two_le
        ((Nat.minFac_dvd q).trans (he ▸ dvd_mul_left q p : q ∣ n))
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) h
    exact hu.not_ge ((Nat.pow_le_pow_left hle 2).trans hsq)
  exact ⟨p, q, hp, hq, hl, hu, he.symm⟩

private lemma prime_of_unmarked {n : ℕ} (hn : 1 < n) (hr : n < n.minFac ^ 3)
    (hu : n.primeFactorsList.length ≠ 2) : n.Prime := by
  by_contra hc
  obtain ⟨p, q, hp, hq, _, _, rfl⟩ := balanced_factors hn hr hc
  apply hu
  rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq,
    List.length_append, Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
  rfl

-- The alternating sum for four slots counts zero marks minus four marks.
private lemma marks_identity (t : ℕ) (hi : t ≤ 4) :
    1 + t.choose 2 + (if t = 4 then 1 else 0) =
      t + t.choose 3 + (if t = 0 then 1 else 0) := by
  interval_cases t <;> decide

-- Z and V count rows with zero and four marks respectively.
-- Multiply by 63 after clearing the denominators to complete the square.
private lemma dispersion_bound (M A B C Z V : ℕ)
    (hM : 0 < M) (heq : M + B + V = A + C + Z)
    (hp : 9 * A ^ 2 ≤ 25 * M * B) (ht : 10 * C ≤ 3 * B) :
    M + 126 * V ≤ 126 * Z := by
  have h : 10 * M + 7 * B + 10 * V ≤ 10 * A + 10 * Z := by omega
  have hmul := Nat.mul_le_mul_left (25 * M) h
  apply le_of_mul_le_mul_left _ hM
  zify at hp hmul ⊢
  nlinarith only [hp, hmul, sq_nonneg (63 * (A : ℤ) - 125 * M)]

private lemma marks_bound (F : Finset ℕ) (w : ℕ → ℕ)
    (hne : F.Nonempty) (hlen : ∀ k ∈ F, w k ≤ 4)
    (hp : 9 * (∑ k ∈ F, w k) ^ 2 ≤
      25 * F.card * ∑ k ∈ F, (w k).choose 2)
    (ht : 10 * (∑ k ∈ F, (w k).choose 3) ≤
      3 * ∑ k ∈ F, (w k).choose 2) :
    F.card + 126 * (F.filter fun k => w k = 4).card ≤
      126 * (F.filter fun k => w k = 0).card := by
  have hsum := Finset.sum_congr (s₁ := F) rfl fun k hk =>
    marks_identity (w k) (hlen k hk)
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_boole] at hsum
  exact dispersion_bound _ _ _ _ _ _ (Finset.card_pos.mpr hne) hsum hp ht

private lemma row_hit (row : ℕ → List ℕ) (len : ∀ k, (row k).length = 4)
    (h0 : ∃ k : ℕ, 2 ≤ k ∧ ∀ n ∈ row k, 1 < n ∧ n < n.minFac ^ 3) :
    let F := fun N : ℕ => (Finset.Icc 2 N).filter fun k =>
      ∀ n ∈ row k, 1 < n ∧ n < n.minFac ^ 3
    let w := fun k => (row k).countP fun n => decide (n.primeFactorsList.length = 2)
    (∀ L : ℕ, ∃ N ≥ L, 9 * (∑ k ∈ F N, w k) ^ 2 ≤
      25 * (F N).card * ∑ k ∈ F N, (w k).choose 2) →
    (∃ L : ℕ, ∀ N ≥ L, 10 * (∑ k ∈ F N, (w k).choose 3) ≤
      3 * ∑ k ∈ F N, (w k).choose 2) →
    ∃ k : ℕ, 0 < k ∧ ∀ n ∈ row k, n.Prime := by
  intro F w hp ht
  obtain ⟨j, hj, hjr⟩ := h0
  obtain ⟨L, hL⟩ := ht
  obtain ⟨N, hN, hpair⟩ := hp (max j L)
  obtain ⟨hjN, hLN⟩ := max_le_iff.mp hN
  have hne : (F N).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, hjN⟩, hjr⟩⟩
  have hw : ∀ k ∈ F N, w k ≤ 4 := fun k _ => (List.countP_le_length).trans_eq (len k)
  have hbound := marks_bound (F N) w hne hw hpair (hL N hLN)
  have hpos := Finset.card_pos.mpr hne
  have hz : 0 < ((F N).filter fun k => w k = 0).card := by omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hz
  obtain ⟨hkF, hk0⟩ := Finset.mem_filter.mp hk
  obtain ⟨hkI, hkr⟩ := Finset.mem_filter.mp hkF
  refine ⟨k, lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp hkI).1, ?_⟩
  intro n hn
  have hu := List.countP_eq_zero.mp hk0 n hn
  exact prime_of_unmarked (hkr n hn).1 (hkr n hn).2 (by simpa using hu)

private lemma indexed_gt (i : ℕ) : 1 < Nat.nth Nat.Prime i :=
  (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).one_lt

private lemma indexed_as_nth {x : ℕ} (hx : x.Prime) :
    Nat.nth Nat.Prime (Nat.primeCounting x - 1) = x := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ, if_pos hx, Nat.add_sub_cancel, Nat.nth_count hx]

private lemma one_signs (s t : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (1 : ℚ) = ((Nat.nth Nat.Prime (p - 1) : ℚ) + s) /
        ((Nat.nth Nat.Prime (q - 1) : ℚ) + t) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact ⟨2, 2, by norm_num, by norm_num, by norm_num [Nat.nth_prime_one_eq_three]⟩
  · exact ⟨2, 3, by norm_num, by norm_num, by norm_num [Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]⟩
  · exact ⟨3, 2, by norm_num, by norm_num, by norm_num [Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]⟩
  · exact ⟨2, 2, by norm_num, by norm_num, by norm_num [Nat.nth_prime_one_eq_three]⟩

private lemma integer_of_rep {n p q : ℕ}
    (h : (n : ℚ) = ((Nat.nth Nat.Prime (p - 1) : ℚ) + ((-1 : ℤ) : ℚ)) /
      ((Nat.nth Nat.Prime (q - 1) : ℚ) + ((-1 : ℤ) : ℚ))) :
    Nat.nth Nat.Prime (p - 1) - 1 = n * (Nat.nth Nat.Prime (q - 1) - 1) := by
  have hp := indexed_gt (p - 1)
  have hq := indexed_gt (q - 1)
  push_cast at h
  have hd : (0 : ℚ) < (Nat.nth Nat.Prime (q - 1) : ℚ) - 1 :=
    sub_pos.mpr (by exact_mod_cast hq)
  simp only [← sub_eq_add_neg] at h
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_sub hp.le, Nat.cast_mul, Nat.cast_sub hq.le, Nat.cast_one]
  exact ((eq_div_iff hd.ne').mp h).symm

private lemma shift_coprime {m k : ℕ} (hk : 1 ≤ k) (h : m ∣ k)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    Nat.Coprime ((k : ℤ) - s).toNat m := by
  apply Nat.Coprime.of_dvd_right h
  rcases hs with rfl | rfl
  · rw [show ((k : ℤ) - 1).toNat = k - 1 by omega, Nat.coprime_self_sub_left hk]
    exact Nat.coprime_one_left _
  · rw [show ((k : ℤ) - -1).toNat = k + 1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)

private lemma scale_rep {a b k : ℕ} (hk : 0 < k) (hb : 0 < b) (s t : ℤ)
    {x y : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hu : x.primeCounting.Prime) (hv : y.primeCounting.Prime)
    (ex : (x : ℤ) + s = 2 * (a : ℤ) * k)
    (ey : (y : ℤ) + t = 2 * (b : ℤ) * k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (a : ℚ) / b = ((Nat.nth Nat.Prime (p - 1) : ℚ) + s) /
        ((Nat.nth Nat.Prime (q - 1) : ℚ) + t) := by
  refine ⟨_, _, hu, hv, ?_⟩
  rw [indexed_as_nth hx, indexed_as_nth hy,
    show (x : ℚ) + (s : ℚ) = 2 * (a : ℚ) * k by exact_mod_cast ex,
    show (y : ℚ) + (t : ℚ) = 2 * (b : ℚ) * k by exact_mod_cast ey]
  field_simp

private lemma local_pair (a b m : ℕ) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (s t : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    Nat.Coprime (((2 * (a : ℤ) * m - s).toNat) * ((2 * (b : ℤ) * m - t).toNat)) m := by
  apply Nat.coprime_mul_iff_left.mpr
  constructor
  · exact_mod_cast shift_coprime (k := 2 * a * m)
      (Nat.one_le_iff_ne_zero.mpr (by positivity)) (dvd_mul_left m _) s hs
  · exact_mod_cast shift_coprime (k := 2 * b * m)
      (Nat.one_le_iff_ne_zero.mpr (by positivity)) (dvd_mul_left m _) t ht

private lemma general_of_ordered
    (h : ∀ (a b : ℕ), 0 < b → b < a → a.Coprime b →
      ∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
          (a : ℚ) / b = ((Nat.nth Nat.Prime (p - 1) : ℚ) + s) /
            ((Nat.nth Nat.Prime (q - 1) : ℚ) + t)) :
    ∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → ∀ r : ℚ, 0 < r →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        r = ((Nat.nth Nat.Prime (p - 1) : ℚ) + s) /
          ((Nat.nth Nat.Prime (q - 1) : ℚ) + t) := by
  intro s t hs ht r hr
  have hn := Rat.num_pos.mpr hr
  have ha : 0 < r.num.natAbs := by omega
  have hb := r.den_pos
  have he : r = (r.num.natAbs : ℚ) / r.den := by
    conv => lhs; rw [← Rat.num_div_den r]
    have hcast : (r.num.natAbs : ℤ) = r.num := by omega
    rw [← Int.cast_natCast (R := ℚ) r.num.natAbs, hcast]
  rw [he]
  rcases lt_trichotomy r.den r.num.natAbs with hab | hab | hab
  · exact h _ _ hb hab r.reduced s t hs ht
  · rw [← hab, div_self (by positivity : (r.den : ℚ) ≠ 0)]
    exact one_signs s t hs ht
  · obtain ⟨p, q, hp, hq, eq⟩ := h _ _ ha hab r.reduced.symm t s ht hs
    exact ⟨q, p, hq, hp, by simpa only [inv_div] using congrArg Inv.inv eq⟩

private lemma shift_exact {a k : ℕ} (ha : 0 < a) (hk : 0 < k)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (((2 * (a : ℤ) * k - s).toNat : ℤ) + s) = 2 * (a : ℤ) * k := by
  have h : (0 : ℤ) < 2 * (a : ℤ) * k := by positivity
  omega

-- On admissible forms, find a scale surviving the cube-root sieve.
def H1 : Prop :=
  ∀ (a b : ℕ) (s t : ℤ), 0 < b → b < a → a.Coprime b →
    (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
    let row := fun k : ℕ =>
      let x := (2 * (a : ℤ) * k - s).toNat
      let y := (2 * (b : ℤ) * k - t).toNat
      [x, y, x.primeCounting, y.primeCounting]
    (¬ ∀ n ∈ row 1, n.Prime) →
    (∀ d : ℕ, 0 < d → ∃ k : ℕ, 0 < k ∧
      Nat.Coprime ((2 * (a : ℤ) * k - s).toNat * (2 * (b : ℤ) * k - t).toNat) d) →
    ∃ k : ℕ, 2 ≤ k ∧ ∀ n ∈ row k, 1 < n ∧ n < n.minFac ^ 3

-- Lower bound on the second factorial moment along arbitrarily long prefixes.
def H2 : Prop :=
  ∀ (a b : ℕ) (s t : ℤ), 0 < b → b < a → a.Coprime b →
    (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
    let row := fun k : ℕ =>
      let x := (2 * (a : ℤ) * k - s).toNat
      let y := (2 * (b : ℤ) * k - t).toNat
      [x, y, x.primeCounting, y.primeCounting]
    (¬ ∀ n ∈ row 1, n.Prime) →
    let F := fun N : ℕ => (Finset.Icc 2 N).filter fun k =>
      ∀ n ∈ row k, 1 < n ∧ n < n.minFac ^ 3
    let w := fun k => (row k).countP fun n => decide (n.primeFactorsList.length = 2)
    ∀ L : ℕ, ∃ N ≥ L, 9 * (∑ k ∈ F N, w k) ^ 2 ≤
      25 * (F N).card * ∑ k ∈ F N, (w k).choose 2

-- Upper bound on marked triples relative to marked pairs, eventually.
def H3 : Prop :=
  ∀ (a b : ℕ) (s t : ℤ), 0 < b → b < a → a.Coprime b →
    (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
    let row := fun k : ℕ =>
      let x := (2 * (a : ℤ) * k - s).toNat
      let y := (2 * (b : ℤ) * k - t).toNat
      [x, y, x.primeCounting, y.primeCounting]
    (¬ ∀ n ∈ row 1, n.Prime) →
    let F := fun N : ℕ => (Finset.Icc 2 N).filter fun k =>
      ∀ n ∈ row k, 1 < n ∧ n < n.minFac ^ 3
    let w := fun k => (row k).countP fun n => decide (n.primeFactorsList.length = 2)
    ∃ L : ℕ, ∀ N ≥ L, 10 * (∑ k ∈ F N, (w k).choose 3) ≤
      3 * ∑ k ∈ F N, (w k).choose 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a258803.main := by
  intro h1 h2 h3
  have ordered
      (a b : ℕ) (hb : 0 < b) (hab : b < a) (hc : a.Coprime b)
      (s t : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        (a : ℚ) / b = ((Nat.nth Nat.Prime (p - 1) : ℚ) + s) /
          ((Nat.nth Nat.Prime (q - 1) : ℚ) + t) := by
    have ha := hb.trans hab
    let row := fun k : ℕ =>
      let x := (2 * (a : ℤ) * k - s).toNat
      let y := (2 * (b : ℤ) * k - t).toNat
      [x, y, x.primeCounting, y.primeCounting]
    have hh : ∃ k : ℕ, 0 < k ∧ ∀ n ∈ row k, n.Prime := by
      by_cases hbase : ∀ n ∈ row 1, n.Prime
      · exact ⟨1, by decide, hbase⟩
      · have h0 := h1 a b s t hb hab hc hs ht hbase
          (fun d hd => ⟨d, hd, local_pair a b d ha hb hd s t hs ht⟩)
        exact row_hit row (fun _ => rfl) h0
          (h2 a b s t hb hab hc hs ht hbase) (h3 a b s t hb hab hc hs ht hbase)
    obtain ⟨k, hk, hrow⟩ := hh
    simp only [row, List.forall_mem_cons] at hrow
    exact scale_rep hk hb s t hrow.1 hrow.2.1 hrow.2.2.1 hrow.2.2.2.1
      (shift_exact ha hk hs) (shift_exact hb hk ht)
  have h := general_of_ordered ordered
  refine ⟨?_, h⟩
  intro n hn
  have hpos : 0 < n := hn
  obtain ⟨p, q, hp, hq, he⟩ := h (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    (n : ℚ) (by positivity)
  exact ⟨q, p, hq, hp, integer_of_rep he⟩

end OMA.R_oeis_a258803_R1
