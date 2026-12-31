import OMAReductions.R_oeis_a239232_R1_H3_R1_H2_R1

namespace OMA.Proof_A239232_676

open PowerSeries PowerSeries.WithPiTopology Finset OMA.S_oeis_a239232

private theorem prod_eq_one :
    (PowerSeries.mk fun n => (p n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : (PowerSeries.mk fun n => (p n : ℤ)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧) := by
    have := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True)
    simpa [Nat.Partition.restricted, p] using this
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := by
    intro i
    have := tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ℤ)
      (f := (X ^ (i + 1) : ℤ⟦X⟧)) (by simp)
    simpa [pow_mul] using this
  simp_rw [h2]
  exact tprod_one

private def T : List (ℕ × ℤ) :=
  ((List.range 44).map fun i => (i : ℤ) - 21).map fun k => (pentagonal k, (Int.negOnePow k : ℤ))

private def row (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  (T.map fun z => if z.1 ≤ n then z.2 * f (n - z.1) else 0).sum

private def S (R : List (ℕ × ℤ)) (n : ℕ) : ℤ :=
  (R.map fun z => if z.1 = n then z.2 else 0).sum

private lemma pent_bound {k : ℤ} {n : ℕ} (hk : pentagonal k ≤ n) (hn : n ≤ 735) :
    k ∈ Finset.Icc (-21 : ℤ) 22 := by
  have h : (pentagonal k : ℤ) ≤ 735 := by exact_mod_cast hk.trans hn
  have eq := two_mul_natCast_pentagonal k
  apply Finset.mem_Icc.mpr
  constructor <;> by_contra! bad
  · nlinarith [sq_nonneg (k + 21)]
  · nlinarith [sq_nonneg (k - 22)]

private lemma sparse (f : ℕ → ℤ) (n : ℕ) (hn : n ≤ 735) :
    coeff n (pentagonalSeries ℤ * mk f) = row f n := by
  rw [coeff_mul, show row f n = ∑ k ∈ Icc (-21 : ℤ) 22,
    if pentagonal k ≤ n then (Int.negOnePow k : ℤ) * f (n - pentagonal k) else 0 from rfl,
    ← sum_filter]
  symm
  apply sum_of_injOn (fun k => (pentagonal k, n - pentagonal k))
  · intro a _ b _ h
    exact pentagonal_injective (congrArg Prod.fst h)
  · intro k hk
    simp at hk ⊢
    omega
  · rintro ⟨i, j⟩ hij hne
    refine mul_eq_zero_of_left (coeff_pentagonalSeries_eq_zero ℤ ?_) _
    rintro ⟨k, rfl⟩
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    exact hne ⟨k, mem_filter.2 ⟨pent_bound (by omega) hn, by omega⟩, Prod.ext rfl (by dsimp; omega)⟩
  · intro k _
    simp only [coeff_pentagonalSeries_pentagonal, coeff_mk, Int.cast_id]

private lemma uniq (f g : ℕ → ℤ) (n : ℕ) (hn : n ≤ 735)
    (h : ∀ n ≤ 735, row f n = coeff n (pentagonalSeries ℤ * mk g)) : f n = g n := by
  have e (F : ℕ → ℤ) : mk F = mk (fun n => (p n : ℤ)) * (pentagonalSeries ℤ * mk F) := by
    rw [← mul_assoc, prod_eq_one, one_mul]
  rw [← coeff_mk n f, ← coeff_mk n g, e f, e g, coeff_mul, coeff_mul]
  exact sum_congr rfl fun x hx => by
    rw [sparse f x.2 ((HasAntidiagonal.antidiagonal.snd_le hx).trans hn),
      h x.2 ((HasAntidiagonal.antidiagonal.snd_le hx).trans hn)]

private lemma from_table (u : ℕ → ℤ) (hu : ∀ n ≤ 735, row u n + S [(0, -1)] n = 0)
    (n : ℕ) (hn : n ≤ 735) : u n = p n := by
  refine uniq u (fun n => (p n : ℤ)) n hn fun n hn => ?_
  rw [mul_comm, prod_eq_one, coeff_one, eq_neg_of_add_eq_zero_left (hu n hn)]
  rcases n with _ | n <;> simp [S]

private lemma shift_digit (x B d n : ℕ) (hb : 0 < B) :
    x * B ^ d / B ^ n % B = if d ≤ n then x / B ^ (n - d) % B else 0 := by
  split
  next h =>
    rw [show B ^ n = B ^ (n - d) * B ^ d by rw [← pow_add]; congr 1; omega,
      Nat.mul_div_mul_right x _ (Nat.pow_pos hb)]
  next h =>
    obtain ⟨l, rfl⟩ : ∃ l, d = n + 1 + l := ⟨d - (n + 1), by omega⟩
    rw [show B ^ (n + 1 + l) = B ^ (l + 1) * B ^ n by rw [← pow_add]; congr 1; omega,
      ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos hb), pow_succ, ← Nat.mul_assoc,
      Nat.mul_mod_left]

private lemma mono (B i n : ℕ) (hb : 1 < B) : B ^ i / B ^ n % B = if i = n then 1 else 0 := by
  rcases lt_trichotomy i n with lt | rfl | gt
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right hb lt), Nat.zero_mod, if_neg lt.ne]
  · rw [Nat.div_self (Nat.pow_pos (by omega)), Nat.mod_eq_of_lt hb, if_pos rfl]
  · obtain ⟨j, eq⟩ : ∃ j, i = j + 1 + n := ⟨i - (n + 1), by omega⟩
    rw [if_neg gt.ne', eq, pow_add, Nat.mul_div_cancel _ (Nat.pow_pos (by omega)), pow_succ,
      Nat.mul_mod_left]

private theorem packed_zeros (L : List (ℕ × ℤ)) (B N : ℕ) (hb : 0 < B)
    (div : (B : ℤ) ^ (N + 1) ∣ (L.map (fun z => z.2 * (z.1 : ℤ))).sum)
    (bound : ∀ i ≤ N, |(L.map (fun z => z.2 * ((z.1 / B ^ i % B : ℕ) : ℤ))).sum| < (B : ℤ)) :
    ∀ i ≤ N, (L.map (fun z => z.2 * ((z.1 / B ^ i % B : ℕ) : ℤ))).sum = 0 := by
  let value (L : List (ℕ × ℤ)) := (L.map (fun z => z.2 * (z.1 : ℤ))).sum
  let digit (i : ℕ) (L : List (ℕ × ℤ)) :=
    (L.map (fun z => z.2 * ((z.1 / B ^ i % B : ℕ) : ℤ))).sum
  let lower (L : List (ℕ × ℤ)) := L.map (fun z => (z.1 / B, z.2))
  have split (L : List (ℕ × ℤ)) : value L = digit 0 L + B * value (lower L) := by
    induction L with
    | nil => simp [value, digit, lower]
    | cons z L ih =>
      have part : (z.1 : ℤ) = (z.1 % B : ℕ) + (B : ℤ) * (z.1 / B : ℕ) := by
        exact_mod_cast (Nat.mod_add_div z.1 B).symm
      change z.2 * (z.1 : ℤ) + value L =
        (z.2 * ((z.1 / B ^ 0 % B : ℕ) : ℤ) + digit 0 L) +
        B * (z.2 * ((z.1 / B : ℕ) : ℤ) + value (lower L))
      simp only [pow_zero, Nat.div_one, ih]
      linear_combination z.2 * part
  have shifted (L : List (ℕ × ℤ)) (i : ℕ) : digit i (lower L) = digit (i + 1) L := by
    simp only [digit, lower, List.map_map, Function.comp_def, Nat.div_div_eq_div_mul, pow_succ']
  have strip {L : List (ℕ × ℤ)} {m : ℕ} (h : (B : ℤ) ^ (m + 1) ∣ value L)
      (small : |digit 0 L| < (B : ℤ)) : digit 0 L = 0 ∧ (B : ℤ) ^ m ∣ value (lower L) := by
    obtain ⟨t, ht⟩ := h
    have d : (B : ℤ) ∣ digit 0 L := by
      refine ⟨(B : ℤ) ^ m * t - value (lower L), ?_⟩
      rw [pow_succ'] at ht
      linear_combination ht - split L
    have zero : digit 0 L = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d
      rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs,
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ B)]
      exact small
    refine ⟨zero, t, ?_⟩
    apply mul_left_cancel₀ (show (B : ℤ) ≠ 0 by exact_mod_cast hb.ne')
    rw [pow_succ'] at ht
    rw [split L, zero, zero_add] at ht
    linear_combination ht
  change (B : ℤ) ^ (N + 1) ∣ value L at div
  change ∀ i ≤ N, |digit i L| < (B : ℤ) at bound
  change ∀ i ≤ N, digit i L = 0
  induction N generalizing L with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact (strip div (bound 0 (by omega))).1
  | succ N ih =>
    obtain ⟨zero, rest⟩ := strip div (bound 0 (by omega))
    intro i hi
    cases i with
    | zero => exact zero
    | succ i =>
      rw [← shifted]
      exact ih (lower L) rest (fun j hj => by rw [shifted]; exact bound _ (by omega)) _ (by omega)

private lemma sum_magnitude (L : List (ℕ × ℤ)) (B i m : ℕ)
    (h : ∀ z ∈ L, z.1 / B ^ i % B ≤ m ∧ |z.2| ≤ 1) :
    |(L.map (fun z => z.2 * ((z.1 / B ^ i % B : ℕ) : ℤ))).sum| ≤ (L.length : ℤ) * m := by
  induction L with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨hz, hw⟩ := h z (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (z.1 / B ^ i % B : ℕ))]
    have hz' : ((z.1 / B ^ i % B : ℕ) : ℤ) ≤ m := by exact_mod_cast hz
    nlinarith [mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℤ) ≤ (z.1 / B ^ i % B : ℕ))]

private lemma packed_rows (R : List (ℕ × ℤ)) (B X m : ℕ) (hb : 1 < B) (hm : 0 < m)
    (size : (T.length + R.length) * m < B) (hR : ∀ z ∈ T ++ R, |z.2| ≤ 1)
    (caps : ∀ i ≤ 735, X / B ^ i % B ≤ m)
    (div : (B : ℤ) ^ (735 + 1) ∣ (((T.map fun z => (X * B ^ z.1, z.2)) ++
      R.map fun z => (B ^ z.1, z.2)).map fun z => z.2 * (z.1 : ℤ)).sum)
    (n : ℕ) (hn : n ≤ 735) : row (fun i => (X / B ^ i % B : ℕ)) n + S R n = 0 := by
  have h := packed_zeros _ B 735 (by omega) div (fun i hi => (sum_magnitude _ B i m fun z hz => by
    simp only [List.mem_append, List.mem_map] at hz
    rcases hz with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · refine ⟨?_, hR a (by simp [ha])⟩
      dsimp only
      rw [shift_digit _ _ _ _ (by omega)]
      split
      · exact caps _ (by omega)
      · omega
    · refine ⟨?_, hR a (by simp [ha])⟩
      dsimp only
      rw [mono B _ _ hb]
      split <;> omega).trans_lt (by simp; exact_mod_cast size)) n hn
  simp only [List.map_append, List.sum_append, List.map_map] at h
  convert h using 2
  · unfold row
    congr 1
    apply List.map_congr_left
    intro z _
    simp only [Function.comp, shift_digit _ _ _ _ (by omega : 0 < B)]
    split <;> simp
  · unfold S
    congr 1
    apply List.map_congr_left
    intro z _
    simp only [Function.comp, mono B _ _ hb]
    split <;> simp

private def B : ℕ := 2 ^ 96

private def ev1 : ℤ := (T.map fun z => z.2 * ((B ^ z.1 : ℕ) : ℤ)).sum

private def newt (e : ℤ) (b N : ℕ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, y => y
  | s + 1, m, y =>
    let m' := min (2 * m) (N + 1)
    let M : ℤ := ((b ^ m' : ℕ) : ℤ)
    newt e b N s m' (y * (2 - e % M * y) % M)

private def P0 : ℕ := (newt ev1 B 735 10 1 1 % ((B ^ 736 : ℕ) : ℤ)).toNat

private def checkCaps (X : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | i, cnt + 1 => decide (X / B ^ i % B ≤ 2 ^ 90) && checkCaps X (i + 1) cnt

private lemma checkCaps_sound {X start cnt : ℕ} (h : checkCaps X start cnt = true) :
    ∀ j < cnt, X / B ^ (start + j) % B ≤ 2 ^ 90 := by
  induction cnt generalizing start with
  | zero => intro j hj; omega
  | succ cnt ih =>
    simp only [checkCaps, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have h1 := ih h.2 j (by omega)
      have heq : start + 1 + j = start + (j + 1) := by omega
      exact Eq.mp (congrArg (fun x => X / B ^ x % B ≤ 2 ^ 90) heq) h1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private lemma caps0_ok : checkCaps P0 0 736 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private lemma div0_ok :
    (B : ℤ) ^ (735 + 1) ∣ (((T.map fun z => (P0 * B ^ z.1, z.2)) ++
      ([(0, -1)] : List (ℕ × ℤ)).map fun z => (B ^ z.1, z.2)).map fun z => z.2 * (z.1 : ℤ)).sum := by
  decide +kernel

private lemma digit (k : ℕ) (hk : k ≤ 735) : p k = P0 / B ^ k % B := by
  have hc0 : ∀ i ≤ 735, P0 / B ^ i % B ≤ 2 ^ 90 := fun i hi => by
    simpa using checkCaps_sound caps0_ok i (by omega)
  have h1 := from_table _
    (packed_rows [(0, -1)] B P0 (2 ^ 90) (by decide +kernel) (by decide) (by decide +kernel)
      (by decide +kernel) hc0 div0_ok) k hk
  exact_mod_cast h1.symm

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) =
      (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    have : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem prime_143831 : Nat.Prime 143831 := by
  apply lucas_prime _ 7 [2, 5, 19, 757] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime_347989 : Nat.Prime 347989 := by
  apply lucas_prime _ 10 [2, 2, 3, 47, 617] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime_16081267669 : Nat.Prime 16081267669 := by
  apply lucas_prime _ 2 [2, 2, 3, 3851, 347989] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_347989
  · decide +kernel

private theorem prime_538561654234811 : Nat.Prime 538561654234811 := by
  apply lucas_prime _ 2 [2, 5, 17, 197, 16081267669] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_16081267669
  · decide +kernel

private theorem prime_p491 : Nat.Prime 1394313503224447816939 := by
  apply lucas_prime _ 2 [2, 3, 3, 143831, 538561654234811] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime_143831
    · exact prime_538561654234811
  · decide +kernel

private theorem prime_81041 : Nat.Prime 81041 := by
  apply lucas_prime _ 6 [2, 2, 2, 2, 5, 1013] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime_14103014617 : Nat.Prime 14103014617 := by
  apply lucas_prime _ 5 [2, 2, 2, 3, 3, 103, 349, 5449] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem prime_p735 : Nat.Prime 307417131305664218954016427 := by
  apply lucas_prime _ 2 [2, 3, 3, 7, 211, 2003, 5051, 81041, 14103014617] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_81041
    · exact prime_14103014617
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private lemma p491_eq : P0 / B ^ 491 % B = 1394313503224447816939 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private lemma p735_eq : P0 / B ^ 735 % B = 307417131305664218954016427 := by decide +kernel

private theorem at_index {n j : ℕ} (lo : n < j) (hi : j ≤ 2 * n) (hp : (p j).Prime) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ (p (n + k)).Prime :=
  ⟨j - n, by omega, by omega, by rwa [Nat.add_sub_of_le lo.le]⟩

theorem solve_H1 : OMA.R_oeis_a239232_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h491 : n < 491
  · apply at_index h491 (by omega)
    rw [digit 491 (by decide), p491_eq]
    exact prime_p491
  · apply at_index (j := 735) (by omega) (by omega)
    rw [digit 735 (by decide), p735_eq]
    exact prime_p735

end OMA.Proof_A239232_676

theorem OMA.solution : OMA.R_oeis_a239232_R1_H3_R1_H2_R1.H1 :=
  OMA.Proof_A239232_676.solve_H1
