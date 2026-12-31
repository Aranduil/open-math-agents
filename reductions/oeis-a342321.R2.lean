import OMAStatements.S_oeis_a342321

-- Reduction of OEIS A342321.
-- Credit: @GTXFerrari, building on @dywsy21 and @fabiengrilleau.

namespace OMA.R_oeis_a342321_R2

open Polynomial hiding bernoulli
open OMA.S_oeis_a342321

-- OEIS A342321. Combine a bound for consecutive Bernoulli zeros,
-- two prime intervals, and two sums of complex roots. All small cases
-- are proved with explicit certificates in the last part of this file.
-- The argument for large indices ends at large_index, and below_cutoff
-- is the corresponding unconditional theorem for the finite range.

-- Both inputs are special cases of published estimates, with weaker
-- constants. P. Dusart, Estimates of Some Functions Over Primes Without
-- R.H., https://arxiv.org/abs/1002.0442v1, Prop. 6.8 and Th. 5.2.
-- The proof below is conditional on these two inputs only.

-- Prop. 6.8, using log N > 13.8, so 25 log² N > 4750.
def H1 : Prop :=
  ∀ N : ℕ, 999200 ≤ N → ∃ p : ℕ, p.Prime ∧ N < p ∧ 4750*p ≤ 4751*N

-- Th. 5.2, using log x > 13 and 3.965 / 13² < 0.024.
def H2 : Prop :=
  ∀ x : ℝ, 500000 ≤ x → |Chebyshev.theta x - x| ≤ 0.024*x

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/269300
-- Credit: @dywsy21, with the derivative observation by @fabiengrilleau.
-- Retained through the single-index criterion, under the new namespace.
-- The fresh gap and small-factor arguments start after the criterion.

section Local

lemma two_roots_bound {K : Type*} [Field K] {G : K[X]} (hG : G ≠ 0) :
    G.rootMultiplicity 0 + G.rootMultiplicity 1 ≤ G.natDegree := by
  have hc := isCoprime_X_sub_C_of_isUnit_sub (a := (0 : K)) (b := 1) (by simp)
  have hd := hc.pow.mul_dvd (G.pow_rootMultiplicity_dvd 0) (G.pow_rootMultiplicity_dvd 1)
  have h := natDegree_le_of_dvd hd hG
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
      (pow_ne_zero _ (X_sub_C_ne_zero _)), natDegree_pow, natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C, mul_one, mul_one] at h
  exact h

lemma shape_data {K : Type*} [Field K] {u : K} (hu : u ≠ 0) (a b : ℕ)
    {P : K[X]} (he : P = C u * X ^ a * (X - 1) ^ b) :
    P ≠ 0 ∧ P.natDegree = a + b ∧ P.rootMultiplicity 0 = a ∧ P.rootMultiplicity 1 = b := by
  have h0 := pow_ne_zero a (X_sub_C_ne_zero (0 : K))
  have h1 := pow_ne_zero b (X_sub_C_ne_zero (1 : K))
  have hC : C u ≠ 0 := C_ne_zero.mpr hu
  have h01 := mul_ne_zero (mul_ne_zero hC h0) h1
  have he' : P = C u * (X - C 0) ^ a * (X - C 1) ^ b := by simpa using he
  rw [he']
  refine ⟨h01, ?_, ?_, ?_⟩
  · rw [natDegree_mul (mul_ne_zero hC h0) h1, natDegree_C_mul hu, natDegree_pow,
      natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C, mul_one, mul_one]
  · rw [rootMultiplicity_mul h01, rootMultiplicity_mul (mul_ne_zero hC h0),
      rootMultiplicity_C, rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero
        (p := (X - C 1 : K[X]) ^ b) (by simp [IsRoot]), zero_add, add_zero]
  · rw [rootMultiplicity_mul h01, rootMultiplicity_mul (mul_ne_zero hC h0),
      rootMultiplicity_C, rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero
        (p := (X - C 0 : K[X]) ^ a) (by simp [IsRoot]), zero_add, zero_add]

lemma one_nonzero {l : ℕ} {a b : ℤ} (hs : ¬ (l : ℤ) ^ 2 ∣ a * b) :
    (a : ZMod l) ≠ 0 ∨ (b : ZMod l) ≠ 0 := by
  by_contra! h
  rw [sq] at hs
  exact hs (mul_dvd_mul ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2))

lemma root_side {l : ℕ} [Fact l.Prime] {G H : ℤ[X]} (x : ℤ)
    (hs : ¬ (l : ℤ) ^ 2 ∣ (G * H).eval x) :
    (G.map (Int.castRingHom (ZMod l))).rootMultiplicity (x : ZMod l) = 0 ∨
    (H.map (Int.castRingHom (ZMod l))).rootMultiplicity (x : ZMod l) = 0 := by
  rw [eval_mul] at hs
  have aux (A : ℤ[X]) (h : ((A.eval x : ℤ) : ZMod l) ≠ 0) :
      (A.map (Int.castRingHom (ZMod l))).rootMultiplicity (x : ZMod l) = 0 := by
    apply rootMultiplicity_eq_zero
    change (A.map (Int.castRingHom (ZMod l))).eval (Int.castRingHom (ZMod l) x) ≠ 0
    rw [eval_map_apply]
    exact h
  exact (one_nonzero hs).imp (aux G) (aux H)

-- Each of the multiplicities at zero, one and infinity must be
-- allocated in its entirety to one of the two factors.
lemma local_degree {l a b : ℕ} [Fact l.Prime] {G H : ℤ[X]}
    (hpos : 0 < G.natDegree) (hle : G.natDegree ≤ H.natDegree)
    (hd : (G * H).natDegree = a + b + (a + 1))
    (hz : ¬ (l : ℤ) ^ 2 ∣ (G * H).eval 0)
    (ho : ¬ (l : ℤ) ^ 2 ∣ (G * H).eval 1)
    (hi : ¬ (l : ℤ) ^ 2 ∣ (G * H).leadingCoeff)
    {u : ZMod l} (hu : u ≠ 0)
    (he : (G * H).map (Int.castRingHom (ZMod l)) = C u * X ^ a * (X - 1) ^ b) :
    G.natDegree = a ∨ G.natDegree = a + 1 ∨
    G.natDegree = 2 * a + 1 ∨ G.natDegree = b := by
  let φ := Int.castRingHom (ZMod l)
  have hG : G ≠ 0 := by rintro rfl; simp at hpos
  have hH : H ≠ 0 := by rintro rfl; simp at hle; omega
  rw [natDegree_mul hG hH] at hd
  rw [Polynomial.map_mul] at he
  obtain ⟨hne, hdeg, ha, hb⟩ := shape_data hu a b he
  have hG' := left_ne_zero_of_mul hne
  have hH' := right_ne_zero_of_mul hne
  rw [natDegree_mul hG' hH'] at hdeg
  rw [rootMultiplicity_mul hne] at ha hb
  have hgm := two_roots_bound hG'
  have hhm := two_roots_bound hH'
  have hgl : (G.map φ).natDegree ≤ G.natDegree := natDegree_map_le
  have hhl : (H.map φ).natDegree ≤ H.natDegree := natDegree_map_le
  have hn0 := root_side 0 hz
  have hn1 := root_side 1 ho
  rw [Int.cast_zero] at hn0
  rw [Int.cast_one] at hn1
  rw [leadingCoeff_mul] at hi
  have htop : (G.map φ).natDegree = G.natDegree ∨ (H.map φ).natDegree = H.natDegree :=
    (one_nonzero hi).imp (fun h => natDegree_map_of_leadingCoeff_ne_zero φ h)
      (fun h => natDegree_map_of_leadingCoeff_ne_zero φ h)
  dsimp only [φ] at hgl hhl htop
  omega

end Local

-- Remove the content before using Gauss's lemma. The modular restrictions
-- apply to any positive-degree splitting of the original integer row.
lemma rational_irreducible {F : ℤ[X]} (hd : 0 < F.natDegree)
    (no_split : ∀ G H : ℤ[X], F = G * H → 0 < G.natDegree → G.natDegree ≤ H.natDegree → False) :
    Irreducible (F.map (Int.castRingHom ℚ)) := by
  have hn : F ≠ 0 := by rintro rfl; simp at hd
  have hc : F.content ≠ 0 := content_eq_zero_iff.not.mpr hn
  have hd' : 0 < F.primPart.natDegree := by rwa [natDegree_primPart]
  have hu (G : ℤ[X]) (hg : G ∣ F.primPart) (hg0 : G.natDegree = 0) : IsUnit G := by
    rw [eq_C_of_natDegree_eq_zero hg0] at hg ⊢
    exact (F.isPrimitive_primPart _ hg).map C
  have hprim : Irreducible F.primPart := by
    refine ⟨fun h => hd'.ne' (natDegree_eq_zero_of_isUnit h), ?_⟩
    intro G H he
    by_cases hG : G.natDegree = 0
    · exact .inl (hu G ⟨H, he⟩ hG)
    by_cases hH : H.natDegree = 0
    · exact .inr (hu H ⟨G, he.trans (mul_comm ..)⟩ hH)
    have he' := F.eq_C_content_mul_primPart
    rw [he] at he'
    exfalso
    rcases le_total G.natDegree H.natDegree with h | h
    · exact no_split G (C F.content * H) (he'.trans (mul_left_comm ..))
        (Nat.pos_of_ne_zero hG) (by rwa [natDegree_C_mul hc])
    · exact no_split H (C F.content * G) (he'.trans (by ring))
        (Nat.pos_of_ne_zero hH) (by rwa [natDegree_C_mul hc])
  have hq := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast F.isPrimitive_primPart).mp hprim
  have hc' : IsUnit (C (Int.castRingHom ℚ F.content) : ℚ[X]) :=
    (isUnit_iff_ne_zero.mpr (by simpa using hc : Int.castRingHom ℚ F.content ≠ 0)).map C
  rw [F.eq_C_content_mul_primPart, Polynomial.map_mul, map_C, irreducible_isUnit_mul hc']
  exact hq

lemma finite_field_test {l : ℕ} [Fact l.Prime] {F : ℤ[X]}
    (hd : 0 < F.natDegree) (hl : (F.leadingCoeff : ZMod l) ≠ 0)
    (hir : Irreducible (F.map (Int.castRingHom (ZMod l)))) :
    Irreducible (F.map (Int.castRingHom ℚ)) := by
  apply rational_irreducible hd
  intro G H he hp hle
  let φ := Int.castRingHom (ZMod l)
  rw [he, leadingCoeff_mul, Int.cast_mul] at hl
  rw [he, Polynomial.map_mul] at hir
  rcases hir.isUnit_or_isUnit rfl with h | h
  · have hgd : (G.map φ).natDegree = G.natDegree :=
      natDegree_map_of_leadingCoeff_ne_zero φ (left_ne_zero_of_mul hl)
    exact hp.ne' (hgd.symm.trans (natDegree_eq_zero_of_isUnit h))
  · have hhd : (H.map φ).natDegree = H.natDegree :=
      natDegree_map_of_leadingCoeff_ne_zero φ (right_ne_zero_of_mul hl)
    exact (hp.trans_le hle).ne' (hhd.symm.trans (natDegree_eq_zero_of_isUnit h))

lemma factorial_square {l n : ℕ} (hl : l.Prime) (hn : n < 2 * l) :
    ¬ (l : ℤ) ^ 2 ∣ (n.factorial : ℤ) := by
  have hpow : n < l ^ 2 := hn.trans_le (by rw [sq]; exact Nat.mul_le_mul_right l hl.two_le)
  have hlog : Nat.log l n < 2 := Nat.log_lt_of_lt_pow' (by decide) hpow
  have hh : ¬ l ^ 2 ∣ n.factorial := by
    rw [hl.pow_dvd_factorial_iff hlog, show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide,
      Finset.sum_singleton, pow_one, not_le, Nat.div_lt_iff_lt_mul hl.pos]
    exact hn
  exact_mod_cast hh

lemma eval_square {l m : ℕ} (hl : l.Prime) (hm : m + 1 < 2 * l)
    (hnum : ¬ (l : ℤ) ∣ (bernoulli m).num) {z : ℤ}
    (hz : (z : ℚ) = ((m + 1).factorial : ℚ) * bernoulli m) :
    ¬ (l : ℤ) ^ 2 ∣ z := by
  have heq : z * ((bernoulli m).den : ℤ) =
      ((m + 1).factorial : ℤ) * (bernoulli m).num := by
    have heq' : (z : ℚ) * ((bernoulli m).den : ℚ) =
        ((m + 1).factorial : ℚ) * (bernoulli m).num := by
      rw [hz, mul_assoc]
      have hden : ((bernoulli m).den : ℚ) ≠ 0 := by exact_mod_cast (bernoulli m).den_ne_zero
      rw [← (div_eq_iff hden).mp (bernoulli m).num_div_den]
    exact_mod_cast heq'
  intro hd
  apply factorial_square hl hm
  apply (Nat.prime_iff_prime_int.mp hl).pow_dvd_of_dvd_mul_right 2 hnum
  rw [← heq]
  exact dvd_mul_of_dvd_left hd _

-- For fixed k, at most one of the primes can give k in {a,a+1}
-- since the a's are two apart. At most one can give k in {2a+1,b}
-- since b is even and strictly increases with the prime.
lemma incompatible_degrees {n k r s t : ℕ}
    (hrs : r < s) (hst : s < t)
    (h : ∀ l : ℕ, l = r ∨ l = s ∨ l = t →
      Odd l ∧ l ≤ n ∧ n + n % 2 + 2 ≤ 2 * l ∧
      (k = n - l ∨ k = n - l + 1 ∨ k = 2 * (n - l) + 1 ∨ k = 2 * l - n - n % 2 - 2)) :
    False := by
  obtain ⟨hr, hrn, hr', kr⟩ := h r (.inl rfl)
  obtain ⟨hs, hsn, hs', ks⟩ := h s (.inr (.inl rfl))
  obtain ⟨ht, htn, ht', kt⟩ := h t (.inr (.inr rfl))
  rw [Nat.odd_iff] at hr hs ht
  omega

lemma three_primes {n : ℕ} (hn : 17 ≤ n)
    (hpr : ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ l : ℕ, l = r ∨ l = s ∨ l = t →
      l.Prime ∧ n + n % 2 < 2 * l ∧ l < n + n % 2 ∧
        ¬ (l : ℤ) ∣ (bernoulli (n + n % 2)).num) {F : ℤ[X]}
    (hd : F.natDegree = n - 1 - n % 2)
    (hc : F.leadingCoeff = (n.factorial : ℤ))
    (hz : F.eval 0 = -((n - 1).factorial : ℤ))
    (ho : ∃ z : ℤ, (z = F.eval 1 ∨ z = -F.eval 1) ∧
      (z : ℚ) = ((n + n % 2 + 1).factorial : ℚ) * bernoulli (n + n % 2))
    (hmod : ∀ l : ℕ, l.Prime → n + n % 2 < 2 * l → l ≤ n →
      ∃ u : ZMod l, u ≠ 0 ∧ F.map (Int.castRingHom (ZMod l)) =
        C u * X ^ (n - l) * (X - 1) ^ (2 * l - n - n % 2 - 2)) :
    Irreducible (F.map (Int.castRingHom ℚ)) := by
  obtain ⟨r, s, t, hrs, hst, h⟩ := hpr
  apply rational_irreducible (by omega)
  intro G H he hp hle
  apply incompatible_degrees (k := G.natDegree) (n := n) hrs hst
  intro l hl
  obtain ⟨hlp, hlb, hlt, hln⟩ := h l hl
  have : Fact l.Prime := ⟨hlp⟩
  have hlN : l ≤ n := by omega
  have hb : n + n % 2 + 2 ≤ 2 * l := by omega
  refine ⟨hlp.odd_of_ne_two (by omega), hlN, hb, ?_⟩
  obtain ⟨u, hu, hshape⟩ := hmod l hlp hlb hlN
  rw [he] at hd hc hz ho hshape
  refine local_degree (l := l) (a := n - l) (b := 2 * l - n - n % 2 - 2)
    hp hle (by omega) ?_ ?_ ?_ hu hshape
  · rw [hz, dvd_neg]
    exact factorial_square hlp (by omega)
  · obtain ⟨z, hs, hz'⟩ := ho
    have hns := eval_square hlp (by omega) hln hz'
    rcases hs with h | h
    · rwa [← h]
    · rwa [h, dvd_neg] at hns
  · rw [hc]
    exact factorial_square hlp (by omega)

section Rows

lemma eulerian_vanish (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) : eulerian n k = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [eulerian, Nat.sub_eq_zero_of_le (show n ≤ k by omega), zero_mul, add_zero]
      cases n with
      | zero => rw [eulerian, mul_zero]
      | succ n => rw [ih (k + 1) (by omega) (by omega), mul_zero]

lemma eulerian_edge (n : ℕ) : eulerian (n + 1) n = 1 := by
  induction n with
  | zero => rw [eulerian, eulerian]
  | succ n ih =>
    rw [eulerian, eulerian_vanish (n + 1) (n + 1) (by omega) le_rfl, ih]
    simp

lemma eulerian_start (n : ℕ) : eulerian n 0 = 1 := by
  induction n with
  | zero => rw [eulerian]
  | succ n ih => rw [eulerian, ih]

lemma row_data {n : ℕ} (hn : 3 ≤ n) {S : ℤ[X]}
    (hs : S = ∑ k ∈ Finset.range n, C ((-1 : ℤ) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) :
    S.natDegree = n - 1 ∧ S.leadingCoeff = (n.factorial : ℤ) ∧
    S.eval 0 = (-1 : ℤ) ^ (n - 1) * (n - 1).factorial := by
  have htop : S.coeff (n - 1) = (n.factorial : ℤ) := by
    rw [hs, finsetSum_coeff, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp [eulerian_start]
    · intro k hk hk0
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
  have hd : S.natDegree = n - 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (htop ▸ by positivity)
    rw [hs]
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le ..)
  refine ⟨hd, by rwa [leadingCoeff, hd], ?_⟩
  rw [← coeff_zero_eq_eval_zero, hs, finsetSum_coeff,
    Finset.sum_eq_single_of_mem (n - 1) (Finset.mem_range.mpr (by omega))]
  · have he : eulerian n (n - 1) = 1 := by
      simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using eulerian_edge (n - 1)
    rw [coeff_C_mul_X_pow]
    simp [he, show n - (n - 1) = 1 by omega]
  · intro k hk hkn
    rw [Finset.mem_range] at hk
    rw [coeff_C_mul_X_pow, if_neg (by omega)]

lemma row_scaled {n : ℕ} (hn : 3 ≤ n) {S : ℤ[X]}
    (hs : S = ∑ k ∈ Finset.range n, C ((-1 : ℤ) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) :
    C ((n + 1).factorial : ℚ) * p n = X * S.map (Int.castRingHom ℚ) := by
  rw [p, Finset.sum_range_succ, eulerian_vanish n n (by omega) le_rfl,
    Nat.cast_zero, mul_zero, zero_div, map_zero, zero_mul, add_zero, Finset.mul_sum,
    hs, Polynomial.map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, mul_left_comm X,
    ← pow_succ', show n - 1 - k + 1 = n - k by omega, ← mul_assoc, ← C_mul]
  congr 2
  have hch : (n.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk.le).ne'
  rw [Nat.factorial_succ, ← Nat.choose_mul_factorial_mul_factorial hk.le]
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

lemma row_map {n : ℕ} {S : ℤ[X]}
    (hs : S = ∑ k ∈ Finset.range n, C ((-1 : ℤ) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) (l : ℕ) :
    S.map (Int.castRingHom (ZMod l)) =
      ∑ k ∈ Finset.range n, C ((-1 : ZMod l) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k) := by
  simp only [hs, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
    Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]

lemma value_one (S : ℤ[X]) :
    (S.map (Int.castRingHom ℚ)).eval 1 = (S.eval 1 : ℤ) := by
  simp

section Moments

-- Worpitzky's identity in the falling factorial basis.
lemma eulerian_shift (n : ℕ) (f : ℕ → ℚ[X]) :
    (∑ k ∈ Finset.range (n + 2), (eulerian (n + 1) k : ℚ[X]) * f k) =
      ∑ k ∈ Finset.range (n + 1), (eulerian n k : ℚ[X]) *
        (((k : ℚ[X]) + 1) * f k + ((n : ℚ[X]) - k) * f (k + 1)) := by
  have htop : eulerian n (n + 1) = 0 := by
    cases n with
    | zero => rw [eulerian]
    | succ n => exact eulerian_vanish _ _ (by omega) (by omega)
  let A := fun k : ℕ => (eulerian n k : ℚ[X]) * (((k : ℚ[X]) + 1) * f k)
  let B := fun k : ℕ => (eulerian n k : ℚ[X]) * (((n : ℚ[X]) - k) * f (k + 1))
  have ha : ∑ k ∈ Finset.range (n + 2), A k = ∑ k ∈ Finset.range (n + 1), A k := by
    rw [Finset.sum_range_succ _ (n + 1)]
    simp [A, htop]
  have hstep (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      (eulerian (n + 1) (k + 1) : ℚ[X]) * f (k + 1) = A (k + 1) + B k := by
    rw [Finset.mem_range] at hk
    dsimp [A, B]
    rw [eulerian, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [mul_add (eulerian n _ : ℚ[X]), Finset.sum_add_distrib]
  change _ = (∑ k ∈ Finset.range (n + 1), A k) + ∑ k ∈ Finset.range (n + 1), B k
  rw [← ha, Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' A (n + 1),
    Finset.sum_congr rfl hstep, Finset.sum_add_distrib, add_right_comm]
  simp [A, eulerian_start]

lemma falling_right (n k : ℕ) :
    (descPochhammer ℚ (n + 1)).comp (X + (k : ℚ[X])) =
      (descPochhammer ℚ n).comp (X + (k : ℚ[X])) * (X + (k : ℚ[X]) - (n : ℚ[X])) := by
  rw [descPochhammer_succ_right, mul_comp, sub_comp, X_comp, natCast_comp]

lemma falling_left (n k : ℕ) :
    (descPochhammer ℚ (n + 1)).comp (X + ((k + 1 : ℕ) : ℚ[X])) =
      (X + (k : ℚ[X]) + 1) * (descPochhammer ℚ n).comp (X + (k : ℚ[X])) := by
  rw [descPochhammer_succ_left, mul_comp, X_comp, comp_assoc, sub_comp,
    X_comp, one_comp, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]

lemma worpitzky (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (eulerian n k : ℚ[X]) *
      (descPochhammer ℚ n).comp (X + (k : ℚ[X]))) = (n.factorial : ℚ[X]) * X ^ n := by
  induction n with
  | zero => simp [eulerian]
  | succ n ih =>
    rw [eulerian_shift n (fun k => (descPochhammer ℚ (n + 1)).comp (X + (k : ℚ[X]))),
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    calc
      _ = ((n + 1 : ℕ) : ℚ[X]) * X *
          (∑ k ∈ Finset.range (n + 1), (eulerian n k : ℚ[X]) *
            (descPochhammer ℚ n).comp (X + (k : ℚ[X]))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [falling_right, falling_left, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by rw [ih]; ring

lemma moment_exists : ∃ L : ℚ[X] →ₗ[ℚ] ℚ, ∀ i : ℕ, L (X ^ i) = bernoulli i := by
  refine ⟨(basisMonomials ℚ).constr ℚ bernoulli, fun i => ?_⟩
  simpa only [coe_basisMonomials, ← C_mul_X_pow_eq_monomial, C_1, one_mul] using
    (basisMonomials ℚ).constr_basis ℚ bernoulli i

lemma moment_const (L : ℚ[X] →ₗ[ℚ] ℚ) (c : ℚ) (P : ℚ[X]) :
    L (C c * P) = c * L P := by rw [C_mul', map_smul, smul_eq_mul]

lemma moment_nat (L : ℚ[X] →ₗ[ℚ] ℚ) (c : ℕ) (P : ℚ[X]) :
    L ((c : ℚ[X]) * P) = (c : ℚ) * L P := by rw [← C_eq_natCast, moment_const]

-- The Bernoulli functional of a forward difference is the derivative at zero.
lemma forward_difference (L : ℚ[X] →ₗ[ℚ] ℚ) (hL : ∀ i : ℕ, L (X ^ i) = bernoulli i)
    (P : ℚ[X]) :
    L (P.comp (X + 1) - P) = (derivative P).eval 0 := by
  have hm (n : ℕ) : L ((X + 1) ^ n - X ^ n) = (derivative (X ^ n)).eval 0 := by
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_pow, mul_one,
      mul_one, add_sub_cancel_right, map_sum, ← coeff_zero_eq_eval_zero, coeff_derivative,
      coeff_X_pow]
    have he (j : ℕ) : L ((X : ℚ[X]) ^ j * 1 ^ (n - j) * (n.choose j : ℚ[X])) =
        (n.choose j : ℚ) * bernoulli j := by
      rw [one_pow, mul_one, mul_comm, moment_nat, hL]
    simp only [he, _root_.sum_bernoulli, zero_add, Nat.cast_zero, mul_one, eq_comm]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [add_comp, add_sub_add_comm, map_add, hP, hQ, map_add, eval_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, ← mul_sub,
      moment_const, hm, derivative_mul, derivative_C, zero_mul, zero_add, eval_C_mul]

lemma falling_derivative {n k : ℕ} (hk : k ≤ n) :
    (derivative ((descPochhammer ℚ (n + 1)).comp (X + (k : ℚ[X])))).eval 0 =
      (-1 : ℚ) ^ (n - k) * k.factorial * (n - k).factorial := by
  have hminus (d : ℕ) : (descPochhammer ℚ d).eval (-1) = (-1 : ℚ) ^ d * d.factorial := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [descPochhammer_succ_eval, ih, Nat.factorial_succ, pow_succ]
      push_cast
      ring
  have he : (descPochhammer ℚ (n + 1)).comp (X + (k : ℚ[X])) =
      (descPochhammer ℚ k).comp (X + (k : ℚ[X])) * descPochhammer ℚ (n - k + 1) := by
    have hd := descPochhammer_mul ℚ k (n - k + 1)
    rw [show k + (n - k + 1) = n + 1 by omega] at hd
    rw [← hd, mul_comp, comp_assoc, sub_comp, X_comp, natCast_comp, add_sub_cancel_right, comp_X]
  rw [he, derivative_mul, eval_add, eval_mul, descPochhammer_ne_zero_eval_zero ℚ (Nat.succ_ne_zero (n - k)),
    mul_zero, zero_add, eval_mul, eval_comp, eval_add, eval_X, zero_add, eval_natCast,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self,
    descPochhammer_succ_left ℚ (n - k), derivative_mul, derivative_X, eval_add, eval_mul,
    eval_one, eval_comp, eval_sub, eval_X, eval_one, zero_sub, hminus, eval_mul, eval_X]
  ring

lemma falling_moment (L : ℚ[X] →ₗ[ℚ] ℚ) (hL : ∀ i : ℕ, L (X ^ i) = bernoulli i)
    {n k : ℕ} (hk : k ≤ n) :
    ((n : ℚ) + 1) * L ((descPochhammer ℚ n).comp (X + (k : ℚ[X]))) =
      (-1 : ℚ) ^ (n - k) * k.factorial * (n - k).factorial := by
  have he := forward_difference L hL ((descPochhammer ℚ (n + 1)).comp (X + (k : ℚ[X])))
  rw [falling_derivative hk, comp_assoc, add_comp, X_comp, natCast_comp,
    show (X + 1 + (k : ℚ[X]) : ℚ[X]) = X + ((k + 1 : ℕ) : ℚ[X]) by push_cast; ring,
    falling_left, falling_right] at he
  rw [show (X + (k : ℚ[X]) + 1) * (descPochhammer ℚ n).comp (X + (k : ℚ[X])) -
        (descPochhammer ℚ n).comp (X + (k : ℚ[X])) * (X + (k : ℚ[X]) - (n : ℚ[X])) =
        ((n + 1 : ℕ) : ℚ[X]) * (descPochhammer ℚ n).comp (X + (k : ℚ[X])) by push_cast; ring,
      moment_nat, Nat.cast_add, Nat.cast_one] at he
  exact he

lemma falling_next_moment (L : ℚ[X] →ₗ[ℚ] ℚ) (hL : ∀ i : ℕ, L (X ^ i) = bernoulli i)
    {n k : ℕ} (hk : k ≤ n) :
    ((n : ℚ) + 2) * L (X * (descPochhammer ℚ n).comp (X + (k : ℚ[X]))) =
      -((k : ℚ) + 1) * L ((descPochhammer ℚ n).comp (X + (k : ℚ[X]))) := by
  have hn := falling_moment L hL hk
  have hs := falling_moment L hL (show k ≤ n + 1 by omega)
  rw [falling_right, mul_comm _ (X + (k : ℚ[X]) - (n : ℚ[X])), sub_mul, add_mul X, map_sub, map_add, moment_nat,
    moment_nat, show n + 1 - k = n - k + 1 by omega, pow_succ, Nat.factorial_succ] at hs
  push_cast at hs
  rw [Nat.cast_sub hk] at hs
  linear_combination hs + ((n : ℚ) - k + 1) * hn

lemma normalized_moment (L : ℚ[X] →ₗ[ℚ] ℚ) (hL : ∀ i : ℕ, L (X ^ i) = bernoulli i)
    {n k : ℕ} (hk : k ≤ n) :
    (-1 : ℚ) ^ n * (n.factorial : ℚ) *
      ((-1 : ℚ) ^ k * (eulerian n k : ℚ) / ((n + 1 : ℚ) * (n.choose k : ℚ))) =
      (eulerian n k : ℚ) * L ((descPochhammer ℚ n).comp (X + (k : ℚ[X]))) := by
  have hs : (-1 : ℚ) ^ n * (-1 : ℚ) ^ k = (-1 : ℚ) ^ (n - k) := by
    rw [← pow_add, show n + k = n - k + 2 * k by omega, pow_add, pow_mul]
    norm_num
  have hn := falling_moment L hL hk
  have hc : (n.choose k : ℚ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hk
  rw [← Nat.choose_mul_factorial_mul_factorial hk, Nat.cast_mul, Nat.cast_mul]
  field_simp
  linear_combination (eulerian n k : ℚ) * (k.factorial : ℚ) * (n - k).factorial * hs -
    (eulerian n k : ℚ) * hn

lemma value_moment (n : ℕ) :
    (-1 : ℚ) ^ n * (p n).eval 1 = bernoulli n := by
  obtain ⟨L, hL⟩ := moment_exists
  apply mul_left_cancel₀ (show (n.factorial : ℚ) ≠ 0 by positivity)
  rw [← mul_assoc, mul_comm (n.factorial : ℚ), ← hL, ← moment_nat, ← worpitzky, map_sum]
  simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one,
    Finset.mul_sum, moment_nat]
  apply Finset.sum_congr rfl
  intro k hk
  exact normalized_moment L hL (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

lemma derivative_moment (n : ℕ) :
    (-1 : ℚ) ^ n * (derivative (p n)).eval 1 =
      ((n : ℚ) + 1) * bernoulli n + ((n : ℚ) + 2) * bernoulli (n + 1) := by
  obtain ⟨L, hL⟩ := moment_exists
  have hx : (n.factorial : ℚ) * bernoulli (n + 1) = L (X * ((n.factorial : ℚ[X]) * X ^ n)) := by
    rw [mul_left_comm X, ← pow_succ', moment_nat, hL]
  apply mul_left_cancel₀ (show (n.factorial : ℚ) ≠ 0 by positivity)
  rw [← mul_assoc, mul_comm (n.factorial : ℚ), mul_add (n.factorial : ℚ),
    mul_left_comm (n.factorial : ℚ) ((n : ℚ) + 1), mul_left_comm (n.factorial : ℚ) ((n : ℚ) + 2),
    hx, ← hL n, ← moment_nat, ← worpitzky, Finset.mul_sum, map_sum, map_sum]
  simp only [p, derivative_sum, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
    eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [← mul_assoc, normalized_moment L hL hkn, Nat.cast_sub hkn,
    moment_nat, mul_left_comm X (eulerian n k : ℚ[X]), moment_nat,
    mul_left_comm ((n : ℚ) + 2) (eulerian n k : ℚ), falling_next_moment L hL hkn]
  ring

lemma moments (n : ℕ) (hn : 3 ≤ n) :
    (p n).eval 1 = bernoulli n ∧
    (Odd n → (derivative (p n)).eval 1 = -((n : ℚ) + 2) * bernoulli (n + 1)) := by
  have hv := value_moment n
  constructor
  · rcases Nat.even_or_odd n with h | h
    · rwa [h.neg_one_pow, one_mul] at hv
    · rw [bernoulli_eq_zero_of_odd h (by omega)] at hv ⊢
      exact (mul_eq_zero.mp hv).resolve_left (by simp)
  · intro ho
    have hd := derivative_moment n
    rw [ho.neg_one_pow, neg_one_mul, bernoulli_eq_zero_of_odd ho (by omega),
      mul_zero, zero_add] at hd
    rw [neg_mul]
    exact neg_eq_iff_eq_neg.mp hd

end Moments

lemma integral_factor {n : ℕ} (hn : 3 ≤ n) {S : ℤ[X]}
    (hz : S.eval 0 = (-1 : ℤ) ^ (n - 1) * (n - 1).factorial)
    (hs : C ((n + 1).factorial : ℚ) * p n = X * S.map (Int.castRingHom ℚ)) :
    ∃ F : ℤ[X], S = (X - 1) ^ (n % 2) * F ∧
      F.eval 0 = -((n - 1).factorial : ℤ) ∧
      ∃ z : ℤ, (z = F.eval 1 ∨ z = -F.eval 1) ∧
        (z : ℚ) = ((n + n % 2 + 1).factorial : ℚ) * bernoulli (n + n % 2) := by
  have hs1 := congrArg (eval (1 : ℚ)) hs
  rw [eval_mul, eval_C, (moments n hn).1, eval_mul, eval_X, one_mul, value_one] at hs1
  rcases Nat.even_or_odd n with h | h
  · have hodd : Odd (n - 1) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at h; omega
    rw [Nat.even_iff] at h
    rw [hodd.neg_one_pow, neg_one_mul] at hz
    refine ⟨S, by rw [h, pow_zero, one_mul], hz, S.eval 1, .inl rfl, ?_⟩
    simpa only [h, add_zero] using hs1.symm
  · have hm := Nat.odd_iff.mp h
    have he : Even (n - 1) := by rw [Nat.even_iff]; omega
    rw [he.neg_one_pow, one_mul] at hz
    rw [bernoulli_eq_zero_of_odd h (by omega), mul_zero] at hs1
    have hroot : IsRoot S 1 := by
      rw [IsRoot]
      exact_mod_cast hs1.symm
    obtain ⟨F, hF⟩ := dvd_iff_isRoot.mpr hroot
    rw [map_one] at hF
    refine ⟨F, by rw [hm, pow_one, hF], ?_, -F.eval 1, .inr rfl, ?_⟩
    · rw [hF, eval_mul, eval_sub, eval_X, eval_one, zero_sub, neg_one_mul] at hz
      exact neg_eq_iff_eq_neg.mp hz
    · rw [hF, Polynomial.map_mul, Polynomial.map_sub, map_X, Polynomial.map_one] at hs
      have hd := congrArg (fun P : ℚ[X] => (derivative P).eval 1) hs
      simp only [derivative_mul, derivative_C, derivative_X, map_sub, derivative_one, eval_add,
        eval_mul, eval_C, eval_one, eval_X, eval_sub, value_one, (moments n hn).2 h,
        zero_mul, zero_add, add_zero, sub_zero, sub_self, one_mul] at hd
      rw [hm, Nat.factorial_succ (n + 1), Int.cast_neg, ← hd]
      push_cast
      ring

end Rows

section Congruence

lemma signed_step (l n k : ℕ) :
    (eulerian (n + 1) (k + 1) : ZMod l) =
      ((k : ZMod l) + 2) * eulerian n (k + 1) +
      ((n : ZMod l) - k) * eulerian n k := by
  rw [eulerian, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  rcases le_or_gt k n with h | h
  · rw [Nat.cast_sub h]
  · have hv : eulerian n k = 0 := by
      cases n with
      | zero =>
        cases k with
        | zero => omega
        | succ k => rw [eulerian]
      | succ n => exact eulerian_vanish _ _ (by omega) (by omega)
    rw [hv, Nat.cast_zero, mul_zero, mul_zero]

lemma alternating_row (l n k : ℕ) :
    (eulerian n k : ZMod l) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ZMod l) ^ j * (n + 1).choose j *
        ((k : ZMod l) + 1 - j) ^ n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [eulerian]
    | succ k =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hz : (∑ j ∈ Finset.range k, (-1 : ZMod l) ^ (j + 1 + 1) *
          (0 + 1).choose (j + 1 + 1) * (((k + 1 : ℕ) : ZMod l) + 1 - (↑(j + 1 + 1 : ℕ))) ^ 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
      rw [hz]
      simp [eulerian]
  | succ n ih =>
    cases k with
    | zero => simp [eulerian_start]
    | succ k =>
      rw [signed_step, ih (k + 1), ih k, Finset.sum_range_succ' _ (k + 1),
        Finset.sum_range_succ' _ (k + 1), mul_add, add_right_comm,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        have hch := congrArg (fun v : ℕ => (v : ZMod l)) (Nat.add_one_mul_choose_eq (n + 1) j)
        rw [Nat.choose_succ_succ' (n + 1) j] at hch ⊢
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hch ⊢
        rw [add_sub_add_right_eq_sub, pow_succ (-1 : ZMod l) j,
          pow_succ _ n]
        linear_combination (-1 : ZMod l) ^ j * ((k : ZMod l) + 1 - j) ^ n * hch
      · simp only [Nat.cast_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, sub_zero,
          Nat.cast_add, pow_succ]
        ring

lemma prime_row {l : ℕ} [Fact l.Prime] (k : ℕ) (hk : k < l) :
    (eulerian l k : ZMod l) = 1 := by
  rw [alternating_row]
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : (∑ j ∈ Finset.range k, (-1 : ZMod l) ^ (j + 1 + 1) *
        (l + 1).choose (j + 1 + 1) * (((k + 1 : ℕ) : ZMod l) + 1 - (↑(j + 1 + 1 : ℕ))) ^ l) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      have hd : l ∣ (l + 1).choose (j + 1 + 1) :=
        (Fact.out : l.Prime).dvd_choose (by omega) (by omega) (by omega)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, mul_zero, zero_mul]
    rw [hz]
    simp [ZMod.pow_card]
    ring

lemma constant_window {l : ℕ} [Fact l.Prime] (a k : ℕ) (ha : a ≤ k) (hk : k < l) :
    (eulerian (l + a) k : ZMod l) = ((a + 1).factorial : ZMod l) := by
  induction a generalizing k with
  | zero => simpa using prime_row k hk
  | succ a ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [← Nat.add_assoc, signed_step, ih (k + 1) (by omega) hk, ih k (by omega) (by omega),
        Nat.factorial_succ (a + 1)]
      push_cast
      rw [ZMod.natCast_self]
      ring

-- Inside the surviving window the two factorials are a binomial
-- coefficient times a constant, by taking the ratio at successive j.
lemma factorial_window {l a b : ℕ} [Fact l.Prime] (hab : a + 2 + b = l)
    (j : ℕ) (hj : j ≤ b) :
    ((a + 1 + j).factorial : ZMod l) * (l - 1 - j).factorial =
      ((a + 1).factorial : ZMod l) * (l - 1).factorial * b.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hn : ((j + 1 : ℕ) : ZMod l) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have he : ((b - j : ℕ) : ZMod l) = - ((a + 1 + j + 1 : ℕ) : ZMod l) := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show b - j + (a + 1 + j + 1) = l by omega,
        ZMod.natCast_self]
    have hf : ((l - 1 - j).factorial : ZMod l) =
        - ((j + 1 : ℕ) : ZMod l) * (l - 1 - (j + 1)).factorial := by
      have he' : ((l - 1 - j : ℕ) : ZMod l) = - ((j + 1 : ℕ) : ZMod l) := by
        rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show l - 1 - j + (j + 1) = l by omega,
          ZMod.natCast_self]
      rw [← he']
      have e : l - 1 - j = l - 1 - (j + 1) + 1 := by omega
      conv_lhs => rw [e, Nat.factorial_succ, Nat.cast_mul, ← e]
    have hc := congrArg (fun v : ℕ => (v : ZMod l)) (Nat.choose_succ_right_eq b j)
    simp only [Nat.cast_mul, he] at hc
    apply mul_right_cancel₀ hn
    rw [mul_assoc _ (↑(b.choose (j + 1)) : ZMod l), hc, ← mul_assoc, ← ih (by omega),
      hf, ← Nat.add_assoc, Nat.factorial_succ (a + 1 + j), Nat.cast_mul]
    ring

lemma row_congruence (n l : ℕ) (hn : 17 ≤ n) (hl : l.Prime)
    (hb : n + n % 2 < 2 * l) (hln : l ≤ n) :
    ∃ u : ZMod l, u ≠ 0 ∧
      (∑ k ∈ Finset.range n, C ((-1 : ZMod l) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) =
        C u * X ^ (n - l) * (X - 1) ^ (2 * l - n - 2) := by
  have : Fact l.Prime := ⟨hl⟩
  set a := n - l
  set b := 2 * l - n - 2
  have hna : l + a = n := by omega
  have hab : a + 2 + b = l := by omega
  have hfact (k : ℕ) (hk : k < l) : (k.factorial : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hl.dvd_factorial]
    exact hk.not_ge
  have hzero (k : ℕ) (hk : l ≤ k) : (k.factorial : ZMod l) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hl.dvd_factorial.mpr hk)
  let u : ZMod l := (-1) ^ (a + 1) * (a + 1).factorial *
    ((a + 1).factorial * ((l - 1).factorial : ZMod l))
  refine ⟨u, mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (hfact _ (by omega))) (mul_ne_zero (hfact _ (by omega)) (hfact _ (by omega))), ?_⟩
  ext i
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem (n - 1 - i) (Finset.mem_range.mpr (by omega))]
  · rw [coeff_C_mul_X_pow, mul_assoc (C u), coeff_C_mul, coeff_X_pow_mul']
    by_cases hi : i < a
    · rw [if_neg (show ¬ a ≤ i by omega), mul_zero, hzero (n - 1 - i) (by omega),
        mul_zero, zero_mul, ite_self]
    rw [if_pos (show a ≤ i by omega), show (X - 1 : (ZMod l)[X]) = X + C (-1) by simp [sub_eq_add_neg],
      coeff_X_add_C_pow]
    by_cases hj : b < i - a
    · rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, mul_zero, mul_zero,
        hzero (n - (n - 1 - i)) (by omega), mul_zero, ite_self]
    rw [if_pos (show i = n - 1 - (n - 1 - i) by omega)]
    have hw := constant_window (l := l) a (n - 1 - i) (by omega) (by omega)
    rw [hna] at hw
    have hf := factorial_window hab (i - a) (by omega)
    rw [hw, show n - (n - 1 - i) = a + 1 + (i - a) by omega,
      show n - 1 - i = l - 1 - (i - a) by omega, mul_assoc, mul_comm (↑(l - 1 - (i - a)).factorial : ZMod l),
      hf, show l - 1 - (i - a) = a + 1 + (b - (i - a)) by omega, pow_add]
    dsimp [u]
    ring
  · intro k hk hne
    rw [Finset.mem_range] at hk
    rw [coeff_C_mul_X_pow, if_neg (by omega)]

end Congruence

lemma quotient_shape {n l : ℕ} (hn : 17 ≤ n) (hl : l.Prime)
    (hb : n + n % 2 < 2 * l) (hln : l ≤ n)
    {F S : ℤ[X]} (hf : S = (X - 1) ^ (n % 2) * F)
    (hs : S = ∑ k ∈ Finset.range n, C ((-1 : ℤ) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) :
    ∃ u : ZMod l, u ≠ 0 ∧ F.map (Int.castRingHom (ZMod l)) =
        C u * X ^ (n - l) * (X - 1) ^ (2 * l - n - n % 2 - 2) := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨u, hu, he⟩ := row_congruence n l hn hl hb hln
  have hrow := (row_map hs l).trans he
  rw [hf, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
    Polynomial.map_one] at hrow
  refine ⟨u, hu, ?_⟩
  have hne : (X - 1 : (ZMod l)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ZMod l)
  apply mul_left_cancel₀ (pow_ne_zero (n % 2) hne)
  rw [hrow, mul_left_comm, ← pow_add,
    show n % 2 + (2 * l - n - n % 2 - 2) = 2 * l - n - 2 by omega]

lemma quotient_irreducible {n : ℕ} (hn : 3 ≤ n)
    (cert :
      (17 ≤ n ∧ ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ l : ℕ, l = r ∨ l = s ∨ l = t →
        l.Prime ∧ n + n % 2 < 2 * l ∧ l < n + n % 2 ∧
          ¬ (l : ℤ) ∣ (bernoulli (n + n % 2)).num) ∨
      (∃ l : ℕ, l.Prime ∧ n < l ∧ ∃ Q : (ZMod l)[X], Irreducible Q ∧
        (∑ k ∈ Finset.range n, C ((-1 : ZMod l) ^ k * eulerian n k *
          k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) =
          (X - 1) ^ (n % 2) * Q))
    {F S : ℤ[X]}
    (hs : S = ∑ k ∈ Finset.range n, C ((-1 : ℤ) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k))
    (hf : S = (X - 1) ^ (n % 2) * F)
    (hz : F.eval 0 = -((n - 1).factorial : ℤ))
    (ho : ∃ z : ℤ, (z = F.eval 1 ∨ z = -F.eval 1) ∧
      (z : ℚ) = ((n + n % 2 + 1).factorial : ℚ) * bernoulli (n + n % 2)) :
    Irreducible (F.map (Int.castRingHom ℚ)) := by
  obtain ⟨hd, hc, _⟩ := row_data hn hs
  have hF : F ≠ 0 := by
    intro h
    rw [hf, h, mul_zero, natDegree_zero] at hd
    omega
  have hx : (X - 1 : ℤ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
  rw [hf, natDegree_mul (pow_ne_zero _ hx) hF, natDegree_pow,
    show (X - 1 : ℤ[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1 : ℤ), mul_one] at hd
  rw [hf, leadingCoeff_mul, leadingCoeff_pow,
    show (X - 1 : ℤ[X]).leadingCoeff = 1 by simpa using leadingCoeff_X_sub_C (1 : ℤ),
    one_pow, one_mul] at hc
  rcases cert with ⟨hge, hpr⟩ | hmod
  · apply three_primes hge hpr (by omega) hc hz ho
    intro l hl hb hln
    exact quotient_shape hge hl hb hln hf hs
  · obtain ⟨l, hl, hln, Q, hQ, he⟩ := hmod
    have : Fact l.Prime := ⟨hl⟩
    have hrow := (row_map hs l).trans he
    rw [hf, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
      Polynomial.map_one] at hrow
    have hne' : (X - 1 : (ZMod l)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ZMod l)
    have hq := mul_left_cancel₀ (pow_ne_zero (n % 2) hne') hrow
    apply finite_field_test (l := l) (by omega)
    · rw [hc, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff, hl.dvd_factorial]
      exact hln.not_ge
    · rw [hq]
      exact hQ

-- A certificate at just one index suffices to conclude that instance.
lemma criterion (n : ℕ) (hn : 3 ≤ n)
    (cert :
      (17 ≤ n ∧ ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ l : ℕ, l = r ∨ l = s ∨ l = t →
        l.Prime ∧ n + n % 2 < 2 * l ∧ l < n + n % 2 ∧
          ¬ (l : ℤ) ∣ (bernoulli (n + n % 2)).num) ∨
      (∃ l : ℕ, l.Prime ∧ n < l ∧ ∃ Q : (ZMod l)[X], Irreducible Q ∧
        (∑ k ∈ Finset.range n, C ((-1 : ZMod l) ^ k * eulerian n k *
          k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) =
          (X - 1) ^ (n % 2) * Q)) :
    ∃ q : ℚ[X], p n = X * (X - 1) ^ (n % 2) * q ∧ Irreducible q := by
  let S : ℤ[X] := ∑ k ∈ Finset.range n, C ((-1 : ℤ) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k)
  have hscaled := row_scaled hn (S := S) rfl
  obtain ⟨F, hf, hz, ho⟩ := integral_factor hn (S := S) (row_data hn rfl).2.2 hscaled
  have hir := quotient_irreducible hn cert rfl hf hz ho
  let c : ℚ := (n + 1).factorial
  have hc : c ≠ 0 := by dsimp [c]; positivity
  refine ⟨C c⁻¹ * F.map (Int.castRingHom ℚ), ?_, ?_⟩
  · rw [hf, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
      Polynomial.map_one] at hscaled
    calc
      p n = C c⁻¹ * (C c * p n) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      _ = _ := by rw [show C c * p n = _ from hscaled]; ring
  · exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map C)).mpr hir

open scoped Classical

-- I. Consecutive zeros and transfer to lower Bernoulli indices.

/-! A degree obstruction for polynomial differences. Each step of the construction
adds a point to an arithmetic progression of multiple roots. -/
section Gap

variable {K : Type*} [Field K]

lemma decrease_order {R : Type*} [CommSemiring R] {A P : R[X]} {d : ℕ} (h : A ^ (d + 1) ∣ P) :
    A ^ d ∣ derivative P := by
  obtain ⟨V, rfl⟩ := h
  rw [derivative_mul, derivative_pow, Nat.add_sub_cancel, pow_succ]
  apply dvd_add
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

lemma transport_order (i d : ℕ) (P : K[X])
    (h : (X - (i : K[X])) ^ d ∣ P.comp (X + 1)) :
    (X - ((i + 1 : ℕ) : K[X])) ^ d ∣ P := by
  obtain ⟨V, hv⟩ := h
  use V.comp (X - 1)
  have he := congrArg (fun R : K[X] => R.comp (X - 1)) hv
  rw [comp_assoc, add_comp, X_comp, one_comp, sub_add_cancel, comp_X,
    mul_comp, pow_comp, sub_comp, X_comp, natCast_comp] at he
  rw [he, Nat.cast_add, Nat.cast_one, show (X - 1 - (i : K[X])) = X - ((i : K[X]) + 1) by ring]

set_option maxHeartbeats 1800000 in
/-- A polynomial with this forward difference cannot start with a long
block of zero coefficients. The field need only separate 0 through t. -/
lemma polynomial_gap {M t : ℕ} (ht : 0 < t) (hm : 2*t < M) (hb : M < (t+1)^2)
    (hc : ∀ i j : ℕ, i ≤ t → j ≤ t → (i : K) = j → i = j)
    (P : K[X]) (hd : P.natDegree = M)
    (h : P.comp (X + 1) = P + derivative (X ^ M)) (hv : X ^ (2*t) ∣ P) : False := by
  let raiseOrder (M r : ℕ) (P : K[X]) : K[X] :=
    ((r : K[X]) - (M : K[X])) * P + (X - (r : K[X])) * derivative P

  have raise_coeff (M r i : ℕ) (P : K[X]) :
      (raiseOrder M r P).coeff i =
        ((r : K) - M + i) * P.coeff i - r * P.coeff (i+1) * (i+1) := by
    unfold raiseOrder
    rw [sub_mul, sub_mul, coeff_add, coeff_sub, coeff_sub, coeff_natCast_mul,
      coeff_natCast_mul, coeff_natCast_mul, coeff_derivative]
    cases i with
    | zero => rw [coeff_X_mul_zero, Nat.cast_zero]; ring
    | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; ring

  have raise_degree {M r : ℕ} {P : K[X]} (hM : 0 < M) (hP : P.natDegree = M)
      (hr : (r : K) ≠ 0) : (raiseOrder M r P).natDegree = M := by
    have hz := natDegree_le_iff_coeff_eq_zero.mp hP.le
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [raise_coeff, hz i hi, hz (i+1) (by omega)]
      ring
    · have hne : P ≠ 0 := by rintro rfl; simp at hP; omega
      have hc : P.coeff M ≠ 0 := by rw [← hP, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hne
      rw [raise_coeff, hz (M+1) (by omega), sub_add_cancel, mul_zero, zero_mul, sub_zero]
      exact mul_ne_zero hr hc

  let gapShift (M r : ℕ) (P : K[X]) : Prop :=
    (raiseOrder M r P).comp (X + 1) =
      raiseOrder M r P + (r : K[X]) * derivative P

  have diff_shift {P V : K[X]} (h : P.comp (X + 1) = V) :
      (derivative P).comp (X + 1) = derivative V := by
    rw [← h, derivative_comp, map_add, derivative_X, derivative_one, add_zero, one_mul]

  have start_shift {M : ℕ} (P : K[X])
      (h : P.comp (X + 1) = P + derivative (X ^ M)) :
      gapShift M 1 P := by
    have hx : (X : K[X]) * derivative (X ^ M) = (M : K[X]) * X ^ M := by
      cases M with
      | zero => simp
      | succ m =>
        rw [derivative_X_pow, Nat.add_sub_cancel, pow_succ, map_natCast]
        ring
    have he := congrArg (fun V : K[X] => derivative V) hx
    rw [derivative_mul, derivative_mul, derivative_X, derivative_natCast, zero_mul, zero_add,
      one_mul] at he
    unfold gapShift raiseOrder
    rw [add_comp, mul_comp, sub_comp, natCast_comp, natCast_comp, h, mul_comp, sub_comp,
      X_comp, natCast_comp, diff_shift h, map_add, Nat.cast_one]
    linear_combination he

  have next_shift {M r : ℕ} {P : K[X]} (h : gapShift M r P) :
      gapShift M (r+1) (raiseOrder M r P) := by
    unfold gapShift at h ⊢
    let Q := raiseOrder M r P
    have he : derivative Q =
        ((r : K[X]) + 1 - (M : K[X])) * derivative P + (X - (r : K[X])) * derivative (derivative P) := by
      unfold Q raiseOrder
      rw [map_add, derivative_mul, derivative_mul, derivative_sub, derivative_natCast,
        derivative_natCast, derivative_sub, derivative_X, derivative_natCast]
      ring
    change gapShift M (r+1) Q
    change Q.comp (X+1) = Q + (r : K[X]) * derivative P at h
    unfold gapShift raiseOrder
    rw [add_comp, mul_comp, sub_comp, natCast_comp, natCast_comp, h, mul_comp, sub_comp,
      X_comp, natCast_comp, diff_shift h, map_add, derivative_mul, derivative_natCast, he,
      Nat.cast_add, Nat.cast_one]
    ring

  have add_point {M r d : ℕ} {P : K[X]} (h : gapShift M r P)
      (hz : ∀ i : ℕ, i ≤ r → (X - (i : K[X])) ^ (d+1) ∣ P) :
      ∀ i : ℕ, i ≤ r+1 → (X - (i : K[X])) ^ d ∣ raiseOrder M r P := by
    have hi (i : ℕ) (hri : i ≤ r) : (X - (i : K[X])) ^ d ∣ raiseOrder M r P := by
      apply dvd_add
      · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.le_succ d)).trans (hz i hri)) _
      · exact dvd_mul_of_dvd_right (decrease_order (hz i hri)) _
    intro i hr
    by_cases hri : i ≤ r
    · exact hi i hri
    obtain rfl : i = r+1 := by omega
    apply transport_order
    rw [show (raiseOrder M r P).comp (X + 1) = _ from h]
    exact dvd_add (hi r le_rfl) (dvd_mul_of_dvd_right (decrease_order (hz r le_rfl)) _)
  have build (r : ℕ) (hr : 1 ≤ r) (hrt : r ≤ t) :
      ∃ Q : K[X], Q.natDegree = M ∧ gapShift M r Q ∧
        ∀ i : ℕ, i ≤ r → (X - (i : K[X])) ^ (2*t+1-r) ∣ Q := by
    induction r, hr using Nat.le_induction with
    | base =>
      refine ⟨P, hd, start_shift P h, ?_⟩
      intro i hi
      rw [Nat.add_sub_cancel]
      interval_cases i
      · simpa using hv
      · apply transport_order 0
        rw [Nat.cast_zero, sub_zero, h, derivative_X_pow]
        exact dvd_add hv (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
    | succ r hr ih =>
      obtain ⟨Q, hQ, hs, hz⟩ := ih (by omega)
      have hne : (r : K) ≠ 0 := by
        intro he
        have := hc r 0 (by omega) (by omega) (by simpa using he)
        omega
      refine ⟨raiseOrder M r Q, raise_degree (by omega) hQ hne, next_shift hs, ?_⟩
      apply add_point hs
      rw [show 2*t+1-(r+1)+1 = 2*t+1-r by omega]
      exact hz
  obtain ⟨Q, hQ, _, hz⟩ := build t ht le_rfl
  rw [show 2*t+1-t = t+1 by omega] at hz
  let f : ℕ → K[X] := fun i => (X - (i : K[X])) ^ (t+1)
  have hdiv : ∏ i ∈ Finset.range (t+1), f i ∣ Q := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      have hij' : (i : K) ≠ j :=
        fun he => hij (hc i j (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
          (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) he)
      have hco := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hij'))
      simpa only [map_natCast] using (hco.pow (m := t+1) (n := t+1))
    · exact fun i hi => hz i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hf (i : ℕ) : f i ≠ 0 := by
    apply pow_ne_zero
    simpa only [map_natCast] using X_sub_C_ne_zero (i : K)
  have he (i : ℕ) : (f i).natDegree = t+1 := by
    unfold f
    rw [natDegree_pow, ← map_natCast C i, natDegree_X_sub_C, mul_one]
  have hle := natDegree_le_of_dvd hdiv (by rintro rfl; simp at hQ; omega)
  rw [natDegree_prod _ _ (fun i _ => hf i), hQ] at hle
  simp only [he, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  exact hb.not_ge (by simpa [sq] using hle)

end Gap

section BernoulliGap

lemma clear_bernoulli (n : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ((n+1).factorial : ℚ) * bernoulli n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨1, by simp⟩
    have haux (i : ℕ) (hi : i < n) :
        ∃ z : ℤ, (z : ℚ) = (n.factorial : ℚ) *
          (((n+1).choose i : ℚ) * bernoulli i) := by
      obtain ⟨a, ha⟩ := ih i hi
      obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (show i+1 ≤ n by omega)
      refine ⟨(a * c * ((n+1).choose i) : ℤ), ?_⟩
      rw [hc]
      push_cast
      rw [ha]
      ring
    choose! z hz using haux
    refine ⟨-∑ i ∈ Finset.range n, z i, ?_⟩
    have hs := _root_.sum_bernoulli (n+1)
    rw [if_neg (by omega), Finset.sum_range_succ, Nat.choose_succ_self_right] at hs
    rw [Int.cast_neg, Int.cast_sum, Nat.factorial_succ, Nat.cast_mul]
    have he := Finset.sum_congr (Eq.refl (Finset.range n))
      (fun i hi => hz i (Finset.mem_range.mp hi))
    rw [he, ← Finset.mul_sum]
    linear_combination -(n.factorial : ℚ) * hs

lemma clear_bernoulli_of_le {i n : ℕ} (hi : i ≤ n) :
    ∃ z : ℤ, (z : ℚ) = ((n+1).factorial : ℚ) * bernoulli i := by
  obtain ⟨a, ha⟩ := clear_bernoulli i
  obtain ⟨b, hb⟩ := Nat.factorial_dvd_factorial (show i+1 ≤ n+1 by omega)
  refine ⟨(a * b : ℤ), ?_⟩
  rw [hb]
  push_cast
  rw [ha]
  ring

lemma num_unit_den {l : ℕ} (hl : l.Prime) {q : ℚ} (h : (l : ℤ) ∣ q.num) :
    ¬ (l : ℤ) ∣ (q.den : ℤ) := by
  intro hd
  have hg := Nat.dvd_gcd (Int.natCast_dvd.mp h) (Int.natCast_dvd_natCast.mp hd)
  rw [q.reduced.gcd_eq_one] at hg
  exact hl.not_dvd_one hg

lemma num_multiple {l : ℕ} (hl : l.Prime) {q : ℚ} (h : (l : ℤ) ∣ q.num)
    {b z : ℤ} (he : (z : ℚ) = b * q) : (l : ℤ) ∣ z := by
  have hd : z * (q.den : ℤ) = b * q.num := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_mul, he, mul_assoc, Rat.mul_den_eq_num]
  have hm : (l : ℤ) ∣ z * (q.den : ℤ) := hd.symm ▸ (dvd_mul_of_dvd_right h b)
  exact ((Nat.prime_iff_prime_int.mp hl).dvd_or_dvd hm).resolve_right (num_unit_den hl h)

set_option maxHeartbeats 1800000 in
lemma bernoulli_gap {l j t : ℕ} [Fact l.Prime] (hj : 2 ≤ j) (ht : 0 < t)
    (hb : j ≤ t^2) (hl : j+2*t < l) :
    ∃ i : ℕ, j ≤ i ∧ i < j+2*t ∧ ¬ (l : ℤ) ∣ (bernoulli i).num := by
  let integralBern (M : ℕ) : ℤ[X] :=
    ∑ i ∈ Finset.range (M+1), monomial i
      ((clear_bernoulli_of_le (Nat.sub_le M i)).choose * (M.choose i : ℤ))

  have map_integralBern (M : ℕ) :
      (integralBern M).map (Int.castRingHom ℚ) =
        ((M+1).factorial : ℚ[X]) * Polynomial.bernoulli M := by
    unfold integralBern
    rw [Polynomial.map_sum, bernoulli_def, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← mul_assoc,
      ← map_natCast C (M+1).factorial, ← map_mul]
    change C (((_ : ℤ) : ℚ)) * _ = _
    rw [Int.cast_mul, Int.cast_natCast, (clear_bernoulli_of_le (Nat.sub_le M i)).choose_spec,
      mul_assoc]

  have coeff_integralBern (M i : ℕ) :
      ((integralBern M).coeff i : ℚ) =
        ((M+1).factorial : ℚ) *
          (if i ≤ M then bernoulli (M-i) * M.choose i else 0) := by
    have h := congrArg (fun P : ℚ[X] => P.coeff i) (map_integralBern M)
    rw [coeff_map, coeff_natCast_mul, coeff_bernoulli] at h
    exact h

  have shift_integralBern (M : ℕ) :
      (integralBern M).comp (X + 1) = integralBern M +
        ((M+1).factorial : ℤ[X]) * ((M : ℤ[X]) * X ^ (M-1)) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (fun _ _ h => Int.cast_injective h)
    rw [map_comp, Polynomial.map_add, map_X, Polynomial.map_one, Polynomial.map_add,
      map_integralBern, mul_comp, natCast_comp, add_comm X, bernoulli_comp_one_add_X,
      nsmul_eq_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_natCast, Polynomial.map_natCast, map_X, mul_add]
  by_contra! hbad
  let M := j + 2*t - 1
  let φ := Int.castRingHom (ZMod l)
  let P := (integralBern M).map φ
  let c : ZMod l := (M+1).factorial
  have hpr := (Fact.out : l.Prime)
  have hm : 2*t < M := by unfold M; omega
  have hc : c ≠ 0 := by
    change ((M+1).factorial : ZMod l) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff, hpr.dvd_factorial]
    unfold M
    omega
  have hd : P.natDegree = M := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      have h0 : (integralBern M).coeff i = 0 := by
        apply Int.cast_injective (α := ℚ)
        rw [coeff_integralBern, if_neg (by omega), mul_zero, Int.cast_zero]
      unfold P
      rw [coeff_map, h0, map_zero]
    · have he : (integralBern M).coeff M = ((M+1).factorial : ℤ) := by
        apply Int.cast_injective (α := ℚ)
        simp [coeff_integralBern]
      unfold P
      rw [coeff_map, he, map_natCast]
      exact hc
  have hv : X ^ (2*t) ∣ P := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have hz := num_multiple hpr (hbad (M-i) (by unfold M; omega) (by unfold M; omega))
      (b := ((M+1).factorial : ℤ) * M.choose i) (z := (integralBern M).coeff i) (by
        rw [coeff_integralBern, if_pos (by omega)]
        push_cast
        ring)
    unfold P
    rw [coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz
  have hs : P.comp (X+1) = P + C c * derivative (X ^ M) := by
    have he := congrArg (Polynomial.map φ) (shift_integralBern M)
    rw [map_comp, Polynomial.map_add, map_X, Polynomial.map_one, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast,
      Polynomial.map_natCast, map_X] at he
    unfold c
    rw [derivative_X_pow, map_natCast, map_natCast]
    exact he
  have hi (a b : ℕ) (ha : a ≤ t) (hb' : b ≤ t) (he : (a : ZMod l) = b) : a = b := by
    have hh := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : a < l), ZMod.val_natCast_of_lt (by omega : b < l)] at hh
    exact hh
  apply polynomial_gap ht hm (lt_of_le_of_lt (Nat.sub_le _ _) (by nlinarith)) hi (C c⁻¹ * P)
  · rw [natDegree_C_mul (inv_ne_zero hc), hd]
  · rw [mul_comp, C_comp, hs, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,
      map_one, one_mul]
  · exact dvd_mul_of_dvd_right hv _

end BernoulliGap

section PowerSums

open Finset

/-- After scaling by (q+1)!, the Faulhaber expansion has integral
coefficients. At even q above two, the quadratic term is zero. -/
lemma psum_scaled (l q : ℕ) {z : ℤ}
    (hz : (z : ℚ) = ((q+1).factorial : ℚ) * bernoulli q)
    (r : ℕ) (hr : r = 2 ∨ (r = 3 ∧ 2 < q ∧ Even q)) :
    (l : ℤ)^r ∣ ((q+1).factorial : ℤ) * (∑ x ∈ range l, (x : ℤ)^q) - l * z := by
  have term (i : ℕ) (hi : i ∈ range q) :
      ∃ y : ℤ, (y : ℚ) = ((q+1).factorial : ℚ) *
        (bernoulli i * ((q+1).choose i) * (l : ℚ)^(q+1-i) / (q+1 : ℚ)) ∧
        (l : ℤ)^r ∣ y := by
    have hi' := mem_range.mp hi
    by_cases h : r ≤ q+1-i
    · obtain ⟨a, ha⟩ := clear_bernoulli_of_le (show i ≤ q-1 by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at ha
      refine ⟨a * ((q+1).choose i : ℤ) * (l : ℤ)^(q+1-i), ?_,
        dvd_mul_of_dvd_right (pow_dvd_pow _ h) _⟩
      rw [Nat.factorial_succ]
      push_cast
      rw [ha]
      field_simp
    · obtain ⟨-, hq, he⟩ := hr.resolve_left (by omega)
      have hodd : Odd i := by
        obtain ⟨k,hk⟩ := he
        exact ⟨k-1, by omega⟩
      refine ⟨0, ?_, dvd_zero _⟩
      rw [bernoulli_eq_zero_of_odd hodd (by omega)]
      simp
  choose! y hy hd using term
  have he : ((q+1).factorial : ℤ) * (∑ x ∈ range l, (x : ℤ)^q) = (∑ i ∈ range q, y i) + l * z := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [sum_range_pow, sum_range_succ, mul_add, mul_sum]
    congr 1
    · exact (sum_congr rfl (fun i hi => hy i hi)).symm
    · rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one, hz]
      push_cast
      field_simp
  rw [he, add_sub_cancel_right]
  exact dvd_sum hd

lemma prime_coprimeZ {l : ℕ} (hl : l.Prime) {x : ℤ} (hx : ¬(l : ℤ) ∣ x) :
    IsCoprime (l : ℤ) x := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hl.coprime_iff_not_dvd]
  exact mt Int.natCast_dvd.mpr hx

lemma psum_high {l d : ℕ} (hl : l.Prime) (hd : 2 < d) (he : Even d)
    {z : ℤ}
    (hz : (z : ℚ) = ((d+1).factorial : ℚ) * bernoulli d)
    (hv : (l : ℤ)^2 ∣ z) (hf : ¬ (l : ℤ)^2 ∣ ((d+1).factorial : ℤ))
    (hle : l ≤ d+1) :
    (l : ℤ)^2 ∣ (∑ x ∈ range l, (x : ℤ)^d) := by
  have h0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have h1 : (l : ℤ)^3 ∣ ((d+1).factorial : ℤ) * (∑ x ∈ range l, (x : ℤ)^d) := by
    have h := psum_scaled l d hz 3 (.inr ⟨rfl, hd, he⟩)
    have h2 : (l : ℤ)^3 ∣ (l : ℤ) * z := by
      rw [pow_succ']
      exact mul_dvd_mul_left _ hv
    exact (dvd_sub_left h2).mp h
  obtain ⟨u, hu⟩ := Int.natCast_dvd_natCast.mpr (hl.dvd_factorial.mpr hle)
  have hu' : ¬ (l : ℤ) ∣ u := by
    intro h
    apply hf
    rw [hu, sq]
    exact mul_dvd_mul_left _ h
  rw [hu, mul_assoc, pow_succ'] at h1
  exact (prime_coprimeZ hl hu').pow_left.dvd_of_dvd_mul_left
    ((mul_dvd_mul_iff_left h0).mp h1)

lemma psum_low {l j : ℕ} (hl : l.Prime) (hj : j+1 < l)
    (h : (l : ℤ)^2 ∣ (∑ x ∈ range l, (x : ℤ)^j)) : (l : ℤ) ∣ (bernoulli j).num := by
  obtain ⟨z,hz⟩ := clear_bernoulli j
  have h0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have h1 : (l : ℤ)^2 ∣ (l : ℤ) * z := by
    have h2 := psum_scaled l j hz 2 (.inl rfl)
    exact (dvd_sub_right (dvd_mul_of_dvd_right h ((j+1).factorial : ℤ))).mp h2
  rw [sq] at h1
  have hd := (mul_dvd_mul_iff_left h0).mp h1
  have he : ((j+1).factorial : ℤ) * (bernoulli j).num = z * (bernoulli j).den := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hz, mul_assoc, Rat.mul_den_eq_num]
  have hh : (l : ℤ) ∣ ((j+1).factorial : ℤ) * (bernoulli j).num := by
    rw [he]
    exact dvd_mul_of_dvd_left hd _
  apply ((Nat.prime_iff_prime_int.mp hl).dvd_or_dvd hh).resolve_left
  rw [Int.natCast_dvd_natCast, hl.dvd_factorial]
  omega

lemma sum_reps (l : ℕ) [Fact l.Prime] (q : ℕ) :
    ∑ x : ZMod l, (x.val : ℤ)^q = (∑ x ∈ range l, (x : ℤ)^q) := by
  apply Finset.sum_bij (fun x _ => x.val)
  · exact fun x _ => mem_range.mpr x.val_lt
  · exact fun _ _ _ _ he => ZMod.val_injective _ he
  · exact fun i hi => ⟨(i : ZMod l), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · intros; rfl

lemma unit_for_index {l j : ℕ} [Fact l.Prime] (h1 : 0 < j) (h2 : j+1 < l) :
    ∃ c : ZMod l, c ≠ 0 ∧ c^j ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod l)ˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card] at hg
  refine ⟨g, g.ne_zero, ?_⟩
  intro h
  have hpow : g^j = 1 := Units.ext (by simpa using h)
  have hd := orderOf_dvd_iff_pow_eq_one.mpr hpow
  rw [hg] at hd
  have := Nat.le_of_dvd h1 hd
  omega

lemma diff_sum_mod {l : ℕ} [Fact l.Prime] {a b : ℤ} (he : (a : ZMod l) = b)
    {q : ℕ} (hq : 0 < q) :
    ((∑ i ∈ range q, a^i * b^(q-1-i) : ℤ) : ZMod l) = (q : ZMod l) * (b : ZMod l)^(q-1) := by
  rw [Int.cast_sum]
  have hh (i : ℕ) (hi : i ∈ range q) :
      ((a^i * b^(q-1-i) : ℤ) : ZMod l) = (b : ZMod l)^(q-1) := by
    have := mem_range.mp hi
    rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, he, ← pow_add,
      show i+(q-1-i)=q-1 by omega]
  rw [Finset.sum_congr rfl hh, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Linearize two differences at congruent inputs and cancel their first
derivatives using Fermat. -/
lemma two_powers {l d j : ℕ} [Fact l.Prime] (hj : 2 ≤ j) (hd : d = j + (l-1))
    {a b : ℤ} (he : (a : ZMod l) = b) :
    (l : ℤ)^2 ∣ (j : ℤ) * (a^d-b^d) - (d : ℤ) * (a^j-b^j) := by
  let G : ℕ → ℤ := fun q => ∑ i ∈ range q, a^i * b^(q-1-i)
  have hpow : (b : ZMod l)^(d-1) = (b : ZMod l)^(j-1) := by
    rw [show d-1 = (j-2)+l by have := (Fact.out : l.Prime).two_le; omega,
      pow_add, ZMod.pow_card, ← pow_succ, show j-2+1=j-1 by omega]
  have hg : (l : ℤ) ∣ (j : ℤ)*G d - (d : ℤ)*G j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    unfold G
    rw [diff_sum_mod he (by omega), diff_sum_mod he (by omega), hpow]
    ring
  have hab : (l : ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, he, sub_self]
  have h := mul_dvd_mul hg hab
  rw [sub_mul, mul_assoc, mul_assoc (d : ℤ)] at h
  unfold G at h
  rw [geom_sum₂_mul, geom_sum₂_mul] at h
  rwa [sq]

lemma psum_identity {l d j : ℕ} [Fact l.Prime] (hj : 2 ≤ j) (hd : d = j + (l-1))
    {c : ZMod l} (hc : c ≠ 0) :
    (l : ℤ)^2 ∣ (j : ℤ) * ((c.val : ℤ)^d - 1) * (∑ x ∈ range l, (x : ℤ)^d) -
      (d : ℤ) * ((c.val : ℤ)^j - 1) * (∑ x ∈ range l, (x : ℤ)^j) := by
  let a := fun x : ZMod l => (c.val : ℤ) * x.val
  let b := fun x : ZMod l => ((c*x).val : ℤ)
  have ha (x : ZMod l) : (a x : ZMod l) = (b x : ZMod l) := by
    simp [a, b]
  have he (q : ℕ) : ∑ x : ZMod l, ((a x)^q - (b x)^q) =
      ((c.val : ℤ)^q - 1) * (∑ x ∈ range l, (x : ℤ)^q) := by
    have h1 : ∑ x : ZMod l, (b x)^q = (∑ x ∈ range l, (x : ℤ)^q) :=
      (Equiv.sum_comp (Equiv.mulLeft₀ c hc) (fun x : ZMod l => (x.val : ℤ)^q)).trans (sum_reps l q)
    rw [sum_sub_distrib, h1]
    simp only [a, mul_pow, ← Finset.mul_sum, sum_reps]
    ring
  have h : (l : ℤ)^2 ∣ ∑ x : ZMod l, ((j : ℤ) * ((a x)^d - (b x)^d) -
      (d : ℤ) * ((a x)^j - (b x)^j)) :=
    Finset.dvd_sum (fun x _ => two_powers hj hd (ha x))
  rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, he, he, ← mul_assoc,
    ← mul_assoc (d : ℤ)] at h
  exact h

lemma psum_transfer {l d j : ℕ} [Fact l.Prime] (hj : 2 ≤ j) (hj' : j+1 < l)
    (hd : d = j + (l-1)) (hs : (l : ℤ)^2 ∣ (∑ x ∈ range l, (x : ℤ)^d)) :
    (l : ℤ)^2 ∣ (∑ x ∈ range l, (x : ℤ)^j) := by
  obtain ⟨c, hc, hc'⟩ := unit_for_index (by omega : 0 < j) hj'
  have he := psum_identity hj hd hc
  have h1 := (dvd_sub_right (dvd_mul_of_dvd_right hs _)).mp he
  have hnd : (d : ZMod l) ≠ 0 := by
    rw [show d = l + (j-1) by omega, Nat.cast_add, ZMod.natCast_self, zero_add,
      Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (by omega : j-1 < l).not_ge (Nat.le_of_dvd (by omega) h)
  have h2 : ¬ (l : ℤ) ∣ (d : ℤ) * ((c.val : ℤ)^j - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_natCast, Int.cast_sub,
      Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one]
    exact mul_ne_zero hnd (sub_ne_zero.mpr hc')
  exact (prime_coprimeZ Fact.out h2).pow_left.dvd_of_dvd_mul_left h1

end PowerSums

/-- The required part of Kummer's congruence, with all high-index denominators
cleared. Even at the upper edge we have d+1 < 2l. -/
lemma kummer_scaled {l j d : ℕ} (hl : l.Prime) (hj : 2 ≤ j) (hj' : j+1 < l)
    (hd : d = j + (l-1)) {z : ℤ}
    (hz : (z : ℚ) = ((d+1).factorial : ℚ) * bernoulli d)
    (hv : (l : ℤ)^2 ∣ z) : (l : ℤ) ∣ (bernoulli j).num := by
  have : Fact l.Prime := ⟨hl⟩
  rcases Nat.even_or_odd j with h | h
  · have he : Even d := by
      have ho := hl.odd_of_ne_two (by omega)
      rw [Nat.odd_iff] at ho
      rw [Nat.even_iff] at h ⊢
      omega
    have hu : d+1 < 2*l := by omega
    have hp := psum_high hl (by omega : 2 < d) he hz hv (factorial_square hl hu) (by omega)
    exact psum_low hl hj' (psum_transfer hj hj' hd hp)
  · simp [bernoulli_eq_zero_of_odd h (by omega)]

lemma kummer_num {l j d : ℕ} (hl : l.Prime) (hj : 2 ≤ j) (hj' : j+1 < l)
    (hd : d = j + (l-1)) (hv : (l : ℤ) ∣ (bernoulli d).num) :
    (l : ℤ) ∣ (bernoulli j).num := by
  obtain ⟨z,hz⟩ := clear_bernoulli d
  have hm : (l : ℤ) ∣ ((d+1).factorial : ℤ) :=
    Int.natCast_dvd_natCast.mpr (hl.dvd_factorial.mpr (by omega))
  have he : z * (bernoulli d).den = ((d+1).factorial : ℤ) * (bernoulli d).num := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hz, mul_assoc, Rat.mul_den_eq_num]
  apply kummer_scaled hl hj hj' hd hz
  apply (prime_coprimeZ hl (num_unit_den hl hv)).pow_left.dvd_of_dvd_mul_right
  rw [he, sq]
  exact mul_dvd_mul hm hv

/-- Consecutive factorial-scaled Bernoulli values cannot all vanish
modulo l² in the indicated interval. -/
lemma no_scaled_gap {l m t : ℕ} (hl : l.Prime) (hm : l < m) (ht : 0 < t)
    (h1 : m-l+1 ≤ t^2) (h2 : m+2*t+2 ≤ 2*l)
    (h : ∀ i : ℕ, i < 2*t → ∃ z : ℤ,
      (z : ℚ) = ((m+i+1).factorial : ℚ) * bernoulli (m+i) ∧ (l : ℤ)^2 ∣ z) :
    False := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨j,hj,hj',hu⟩ := bernoulli_gap (l := l) (by omega : 2 ≤ m-l+1) ht h1 (by omega)
  obtain ⟨z,hz,hv⟩ := h (j-(m-l+1)) (by omega)
  exact hu (kummer_scaled hl (by omega : 2 ≤ j) (by omega) (by omega) hz hv)

-- II. Sharing of multiplicity at 1, then the two-prime argument.

lemma falling_product (L : ℚ[X] →ₗ[ℚ] ℚ) (s n i : ℕ) :
    L (X ^ (s+1) * (descPochhammer ℚ n).comp (X + (i : ℚ[X]))) =
    ((n : ℚ)-i) * L (X ^ s * (descPochhammer ℚ n).comp (X + (i : ℚ[X]))) +
      L (X ^ s * (descPochhammer ℚ (n+1)).comp (X + (i : ℚ[X]))) := by
  rw [falling_right, sub_mul, ← moment_nat, ← moment_nat, ← map_sub, ← map_add]
  congr 1
  ring

lemma lift_order {l r : ℕ} {P : ℤ[X]}
    (h : (X-1)^r ∣ P.map (Int.castRingHom (ZMod l))) :
    ∃ A B : ℤ[X], P = (X-1)^r*A + C (l : ℤ)*B := by
  let φ := Int.castRingHom (ZMod l)
  obtain ⟨U, hu⟩ := h
  obtain ⟨A, rfl⟩ := Polynomial.map_surjective φ (ZMod.ringHom_surjective φ) U
  have he : (P - (X-1)^r*A).map φ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      map_X, Polynomial.map_one, sub_eq_zero]
    exact hu
  have hd : C (l : ℤ) ∣ P - (X-1)^r*A := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change φ _ = 0
    rw [← coeff_map, he, coeff_zero]
  obtain ⟨B, hb⟩ := hd
  exact ⟨A, B, by rw [← hb]; ring⟩

set_option maxHeartbeats 2500000 in
/-- Each copy of the linear factor shared after reduction makes another
Taylor coefficient vanish modulo the prime square. Applying the integer
Euler operators to the Worpitzky formula would produce a forbidden gap. -/
lemma overlap_impossible {l n t : ℕ} (hn : 1 ≤ n) (hl : l.Prime)
    (hm : l < n+n%2) (ht : 0 < t)
    (h1 : n+n%2-l+1 ≤ t^2) (h2 : n+n%2+2*t+2 ≤ 2*l)
    {H J : ℤ[X]} (h : (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i)) = (X-1)^(n%2)*(H*J))
    (hh : (X-1)^(2*t) ∣ H.map (Int.castRingHom (ZMod l)))
    (hj : (X-1)^(2*t) ∣ J.map (Int.castRingHom (ZMod l))) : False := by

  -- Scale the s-th moment by (n+s+1)! to keep every weight integral.
  let weight : ℕ → ℕ → ℕ → ℤ := Nat.rec (motive := fun _ => ℕ → ℕ → ℤ)
    (fun _ _ => 1) (fun s W n i => ((n : ℤ)+s+2)*((n : ℤ)-i)*W n i -
        ((n : ℤ)+1)*((n : ℤ)+1-i)*W (n+1) i)
  have wzero (m i : ℕ) : weight 0 m i = 1 := rfl
  have wstep (s m i : ℕ) : weight (s+1) m i =
      ((m : ℤ)+s+2)*((m : ℤ)-i)*weight s m i -
        ((m : ℤ)+1)*((m : ℤ)+1-i)*weight s (m+1) i := rfl

  have higher_moment (L : ℚ[X] →ₗ[ℚ] ℚ) (hL : ∀ i : ℕ, L (X ^ i) = bernoulli i)
      (s n i : ℕ) (hi : i ≤ n) :
      ((n+s+1).factorial : ℚ) * L (X ^ s * (descPochhammer ℚ n).comp (X + (i : ℚ[X]))) =
      (n.factorial : ℚ) * ((-1 : ℚ)^(n-i) * i.factorial * (n-i).factorial) * (Int.cast (weight s n i) : ℚ) := by
    induction s generalizing n with
    | zero =>
      rw [Nat.add_zero, pow_zero, one_mul, wzero, Int.cast_one, mul_one, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← falling_moment L hL hi]
      ring
    | succ s ih =>
      have hn := ih n hi
      have hs := ih (n+1) (by omega)
      rw [show n+1+s+1 = n+(s+1)+1 by omega, show n+1-i=n-i+1 by omega,
        pow_succ, Nat.factorial_succ (n-i), Nat.factorial_succ n] at hs
      rw [wstep, falling_product, mul_add, hs, show n+(s+1)+1=n+s+1+1 by omega,
        Nat.factorial_succ (n+s+1)]
      push_cast
      rw [Nat.cast_sub hi]
      linear_combination ((n:ℚ)+s+2)*((n:ℚ)-i)*hn

  let entry (n i : ℕ) : ℤ := (-1 : ℤ)^i * eulerian n i * i.factorial * (n-i).factorial

  have sum_weight (n s : ℕ) (hn : 1 ≤ n) :
      ((n+s+1).factorial : ℚ) * bernoulli (n+s) =
        (-1 : ℚ)^n * ((∑ i ∈ Finset.range n, entry n i * weight s n i : ℤ) : ℚ) := by
    obtain ⟨L,hL⟩ := moment_exists
    have hw := worpitzky n
    rw [Finset.sum_range_succ, eulerian_vanish n n hn le_rfl, Nat.cast_zero, zero_mul,
      add_zero] at hw
    apply mul_left_cancel₀ (show (n.factorial : ℚ) ≠ 0 by positivity)
    rw [← hL, mul_left_comm, ← moment_nat, pow_add, mul_comm (X^n), mul_left_comm _ (X^s),
      ← hw, Finset.mul_sum, map_sum, Finset.mul_sum, Int.cast_sum,
      Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Nat.le_of_lt (Finset.mem_range.mp hi)
    rw [mul_left_comm (X^s), moment_nat, mul_left_comm _ (eulerian n i : ℚ),
      higher_moment L hL s n i hi']
    have hsg : (-1 : ℚ)^(n-i) = (-1 : ℚ)^n * (-1 : ℚ)^i := by
      rw [← pow_add, show n+i=n-i+2*i by omega, pow_add, pow_mul]
      norm_num
    rw [hsg]
    unfold entry
    push_cast
    ring

  -- A multiple of (X-1)^r up to a multiple of the prime square.
  let jetZero (l r : ℕ) (P : ℤ[X]) : Prop :=
    ∃ B : ℤ[X], (X-1)^r ∣ P - C ((l : ℤ)^2) * B

  have product_jet {l r : ℕ} (e : ℕ) {H J : ℤ[X]}
      (hh : (X-1)^r ∣ H.map (Int.castRingHom (ZMod l)))
      (hj : (X-1)^r ∣ J.map (Int.castRingHom (ZMod l))) :
      jetZero l (r+e) ((X-1)^e * (H*J)) := by
    obtain ⟨A,B,rfl⟩ := lift_order hh
    obtain ⟨U,V,rfl⟩ := lift_order hj
    refine ⟨(X-1)^e*(B*V), A*((X-1)^r * U + C (l : ℤ)*V) + C (l : ℤ)*B*U, ?_⟩
    rw [pow_add, map_pow]
    ring

  have jet_mono {l r s : ℕ} {P : ℤ[X]} (h : jetZero l r P) (hs : s ≤ r) :
      jetZero l s P := by
    obtain ⟨B,hB⟩ := h
    exact ⟨B, (pow_dvd_pow _ hs).trans hB⟩

  have jet_eval {l : ℕ} {P : ℤ[X]} (h : jetZero l 1 P) : (l : ℤ)^2 ∣ P.eval 1 := by
    obtain ⟨B,A,he⟩ := h
    refine ⟨B.eval 1, ?_⟩
    have he' := congrArg (Polynomial.eval (1 : ℤ)) he
    simpa only [eval_sub, eval_mul, eval_C, pow_one, eval_X, eval_one,
      sub_self, zero_mul, sub_eq_zero] using he'

  have jet_deriv {l r : ℕ} {P : ℤ[X]} (h : jetZero l (r+1) P) (z : ℤ) :
      jetZero l r (C z*P + X*derivative P) := by
    obtain ⟨B,hB⟩ := h
    refine ⟨C z*B + X*derivative B, ?_⟩
    have h1 := (pow_dvd_pow _ (Nat.le_succ r)).trans hB
    have h2 := decrease_order (R := ℤ) hB
    rw [derivative_sub, derivative_C_mul] at h2
    have he := dvd_add (dvd_mul_of_dvd_right h1 (C z)) (dvd_mul_of_dvd_right h2 X)
    rw [show C z * P + X * derivative P - C ((l : ℤ)^2) * (C z * B + X * derivative B) =
      C z * (P - C ((l : ℤ)^2) * B) + X * (derivative P - C ((l : ℤ)^2) * derivative B) by ring]
    exact he

  let polyRow (n : ℕ) (c : ℕ → ℤ) : ℤ[X] :=
    ∑ i ∈ Finset.range n, C (c i) * X ^ (n-1-i)

  have row_deriv (n u : ℕ) (c : ℕ → ℤ) :
      polyRow n (fun i => c i * ((u : ℤ)-i)) =
      C ((u : ℤ) - (n-1 : ℕ)) * polyRow n c + X * derivative (polyRow n c) := by
    unfold polyRow
    rw [derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    have he (d : ℕ) : X * derivative (C (c i) * X ^ d) =
        C (c i * (d : ℤ)) * X ^ d := by
      cases d with
      | zero => simp
      | succ k => rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, pow_succ]; ring
    rw [he, Nat.cast_sub hi', ← mul_assoc, ← map_mul, ← add_mul, ← map_add]
    congr 2
    ring

  have jet_weight {l n s : ℕ} (u : ℕ) (c : ℕ → ℤ)
      (h : jetZero l (s+1) (polyRow n c)) :
      (l : ℤ)^2 ∣ ∑ i ∈ Finset.range n, c i * weight s u i := by
    induction s generalizing c u with
    | zero =>
      have he := jet_eval h
      simpa only [polyRow, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow,
        wzero, mul_one] using he
    | succ s ih =>
      have hi (a : ℕ) :
          (l : ℤ)^2 ∣ ∑ i ∈ Finset.range n, c i * ((a : ℤ)-i) * weight s a i := by
        apply ih a (fun i => c i * ((a : ℤ)-i))
        rw [row_deriv]
        exact jet_deriv h _
      have h0 := dvd_sub (dvd_mul_of_dvd_right (hi u) ((u : ℤ)+s+2))
        (dvd_mul_of_dvd_right (hi (u+1)) ((u : ℤ)+1))
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib] at h0
      refine (show (∑ i ∈ Finset.range n, c i * weight (s+1) u i) = _ from ?_).symm ▸ h0
      apply Finset.sum_congr rfl
      intro i _
      rw [wstep]
      push_cast
      ring

  have jet_scaled {l n s r : ℕ} (hn : 1 ≤ n)
      (h : jetZero l r (polyRow n (entry n))) (hs : s < r) :
      ∃ z : ℤ, (z : ℚ) = ((n+s+1).factorial : ℚ) * bernoulli (n+s) ∧ (l : ℤ)^2 ∣ z := by
    refine ⟨(-1 : ℤ)^n * ∑ i ∈ Finset.range n, entry n i * weight s n i, ?_, ?_⟩
    · rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, sum_weight n s hn]
    · exact dvd_mul_of_dvd_right (jet_weight n (entry n) (jet_mono h hs)) _

  change polyRow n (entry n) = (X-1)^(n%2)*(H*J) at h
  have hz := product_jet (n%2) hh hj
  rw [← h] at hz
  apply no_scaled_gap hl hm ht h1 h2
  intro i hi
  rw [add_assoc n (n%2) i]
  exact jet_scaled hn hz (by omega)

/-! Extend the three-place calculation to primes that can divide the
Bernoulli numerator. -/
section LocalBounds

lemma split_endpoints {n : ℕ} (hn : 3 ≤ n) {F : ℤ[X]}
    (h : (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i)) = (X-1)^(n%2) * F) :
    F ≠ 0 ∧ F.natDegree + n%2 + 1 = n ∧ F.leadingCoeff = (n.factorial : ℤ) ∧
    F.eval 0 = -((n-1).factorial : ℤ) := by
  obtain ⟨hd,hc,hz⟩ := row_data hn (S := (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i))) rfl
  have hF : F ≠ 0 := by intro he; rw [h, he, mul_zero, natDegree_zero] at hd; omega
  have hx : (X-1 : ℤ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
  rw [h, natDegree_mul (pow_ne_zero _ hx) hF, natDegree_pow,
    show (X-1 : ℤ[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1 : ℤ), mul_one] at hd
  rw [h, leadingCoeff_mul, leadingCoeff_pow,
    show (X-1 : ℤ[X]).leadingCoeff = 1 by simpa using leadingCoeff_X_sub_C (1 : ℤ),
    one_pow, one_mul] at hc
  refine ⟨hF, by omega, hc, ?_⟩
  rw [h, eval_mul, eval_pow, eval_sub, eval_X, eval_one, zero_sub] at hz
  rcases Nat.even_or_odd n with he | ho
  · have ho : Odd (n-1) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at he; omega
    rw [Nat.even_iff] at he
    rwa [he, pow_zero, one_mul, ho.neg_one_pow, neg_one_mul] at hz
  · have he : Even (n-1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega
    rw [Nat.odd_iff] at ho
    rw [ho, pow_one, neg_one_mul, he.neg_one_pow, one_mul] at hz
    exact neg_eq_iff_eq_neg.mp hz

-- The allocation calculation follows local_degree of @dywsy21, now
-- leaving the two multiplicities at 1 free to split arbitrarily.
lemma split_orders {n l : ℕ} (hn : 17 ≤ n) (hl : l.Prime) (hm : l < n+n%2)
    (hb : n+n%2+2 ≤ 2*l) {H J : ℤ[X]}
    (hf : (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i)) = (X-1)^(n%2) * (H*J)) :
    let φ := Int.castRingHom (ZMod l)
    let x := (H.map φ).rootMultiplicity 1
    let y := (J.map φ).rootMultiplicity 1
    x + y = 2*l-n-n%2-2 ∧
    H.natDegree ≤ x + 2*(n-l)+1 ∧ J.natDegree ≤ y + 2*(n-l)+1 ∧
    (H.natDegree < n-l →
      x = H.natDegree ∧ (H.map φ).natDegree = H.natDegree ∧ H.map φ ≠ 0) := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨hne,hd,hc,hz⟩ := split_endpoints (by omega) hf
  have hH := left_ne_zero_of_mul hne
  have hJ := right_ne_zero_of_mul hne
  rw [natDegree_mul hH hJ] at hd
  have h0 := root_side (l := l) (G := H) (H := J) 0 (by
    rw [hz, dvd_neg]
    exact factorial_square hl (by omega))
  rw [Int.cast_zero] at h0
  have htop : ¬ (l : ℤ)^2 ∣ H.leadingCoeff * J.leadingCoeff := by
    rw [← leadingCoeff_mul, hc]
    exact factorial_square hl (by omega)
  let φ := Int.castRingHom (ZMod l)
  have htop' : (H.map φ).natDegree = H.natDegree ∨ (J.map φ).natDegree = J.natDegree :=
    (one_nonzero htop).imp (fun h => natDegree_map_of_leadingCoeff_ne_zero φ h)
      (fun h => natDegree_map_of_leadingCoeff_ne_zero φ h)
  obtain ⟨u,hu,he⟩ := quotient_shape hn hl (by omega) (by omega) hf rfl
  rw [Polynomial.map_mul] at he
  obtain ⟨hne',hdeg,ha,hb'⟩ := shape_data hu _ _ he
  have hH' := left_ne_zero_of_mul hne'
  have hJ' := right_ne_zero_of_mul hne'
  rw [natDegree_mul hH' hJ'] at hdeg
  rw [rootMultiplicity_mul hne'] at ha hb'
  have hhm := two_roots_bound hH'
  have hjm := two_roots_bound hJ'
  have hhl : (H.map φ).natDegree ≤ H.natDegree := natDegree_map_le
  have hjl : (J.map φ).natDegree ≤ J.natDegree := natDegree_map_le
  dsimp only [φ] at hhl hjl htop'
  refine ⟨hb', by omega, by omega, fun h => ⟨by omega, by omega, hH'⟩⟩

lemma factor_mod {n l : ℕ} (hn : 17 ≤ n) (hl : l.Prime) (hm : l < n+n%2)
    (hb : n+n%2+2 ≤ 2*l) {H J : ℤ[X]}
    (hf : (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i)) = (X-1)^(n%2) * (H*J)) (hk : H.natDegree < n-l) :
    H.map (Int.castRingHom (ZMod l)) =
        C (H.leadingCoeff : ZMod l) * (X-1)^H.natDegree ∧ (H.leadingCoeff : ZMod l) ≠ 0 := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨hx,hd,hne⟩ := (split_orders hn hl hm hb hf).2.2.2 hk
  let φ := Int.castRingHom (ZMod l)
  have he : (H.map φ).leadingCoeff = (H.leadingCoeff : ZMod l) := by
    rw [← coeff_natDegree, hd, coeff_map, coeff_natDegree]
    rfl
  have hdiv := (H.map φ).pow_rootMultiplicity_dvd 1
  rw [hx] at hdiv
  have hdeg : (H.map φ).natDegree ≤ ((X-C 1 : (ZMod l)[X]) ^ H.natDegree).natDegree := by
    rw [hd, natDegree_pow, natDegree_X_sub_C, mul_one]
  have e := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    ((monic_X_sub_C 1).pow _) hdiv hdeg
  rw [he, C_1] at e
  exact ⟨e, he ▸ (leadingCoeff_ne_zero.mpr hne)⟩

lemma order_bound {n l t : ℕ} (hn : 17 ≤ n) (hl : l.Prime)
    (hm : l < n+n%2) (ht : 0 < t)
    (h1 : n+n%2-l+1 ≤ t^2) (h2 : n+n%2+2*t+2 ≤ 2*l)
    {H J : ℤ[X]} (hf : (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i)) = (X-1)^(n%2)*(H*J))
    (hle : H.natDegree ≤ J.natDegree) :
    H.natDegree < 2*(n-l)+1+2*t ∧
      (H.natDegree < n-l → H.natDegree + 2*t ≤ 2*l-n-n%2-2 → H.natDegree < 2*t) := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨hs,hH,hJ,ha⟩ := split_orders hn hl hm (by omega) hf
  let φ := Int.castRingHom (ZMod l)
  have hd (P : (ZMod l)[X]) (h : 2*t ≤ P.rootMultiplicity 1) : (X-1)^(2*t) ∣ P := by
    simpa only [C_1] using (pow_dvd_pow _ h).trans (P.pow_rootMultiplicity_dvd 1)
  have hf' : (H.map φ).rootMultiplicity 1 < 2*t ∨ (J.map φ).rootMultiplicity 1 < 2*t := by
    by_contra! h
    exact overlap_impossible (by omega) hl hm ht h1 h2 hf (hd _ h.1) (hd _ h.2)
  dsimp only [φ] at hf'
  exact ⟨by omega, fun h _ => by have := (ha h).1; omega⟩

/-- Two prime witnesses force a small degree, without testing either
Bernoulli numerator. -/
lemma two_prime_bound {n l r t u : ℕ} (hn : 17 ≤ n)
    (hl : l.Prime) (hlm : l < n+n%2) (ht : 0 < t)
    (ht1 : n+n%2-l+1 ≤ t^2) (ht2 : n+n%2+2*t+2 ≤ 2*l)
    (hr : r.Prime) (hrm : r < n+n%2) (hu : 0 < u)
    (hu1 : n+n%2-r+1 ≤ u^2) (hu2 : n+n%2+2*u+2 ≤ 2*r)
    (hgap : 2*(n-l)+1+2*t ≤ n-r)
    (hwide : n-r+2*u ≤ 2*r-n-n%2-2)
    {H J : ℤ[X]} (hf : (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i)) = (X-1)^(n%2)*(H*J))
    (hle : H.natDegree ≤ J.natDegree) : H.natDegree < 2*u := by
  have hk := (order_bound hn hl hlm ht ht1 ht2 hf hle).1
  exact (order_bound hn hr hrm hu hu1 hu2 hf hle).2 (by omega) (by omega)

end LocalBounds

lemma sqrt_large {n : ℕ} (hn : 1000000 ≤ n) :
    1000 ≤ n.sqrt ∧ 1000 * n.sqrt ≤ n := by
  have h : 1000 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  exact ⟨h, (Nat.mul_le_mul_right _ h).trans (Nat.sqrt_le n)⟩

lemma sqrt_cover {n d : ℕ} (hd : 0 < d) : n < d^2 * (n.sqrt / d + 1)^2 := by
  rw [← mul_pow]
  apply Nat.sqrt_lt'.mp
  rw [mul_add, mul_one]
  have h := Nat.mod_add_div n.sqrt d
  have := Nat.mod_lt n.sqrt hd
  omega

/-- The prime hypothesis is a weakening of Dusart, arXiv:1002.0442,
Proposition 6.8. All applications here are at arguments at least 999200. -/
lemma degree_bound (hp : ∀ N : ℕ, 999200 ≤ N → ∃ p : ℕ, p.Prime ∧ N < p ∧ 4750*p ≤ 4751*N)
    {n : ℕ} (hn : 1000000 ≤ n) {H J : ℤ[X]}
    (hf : (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i)) = (X-1)^(n%2)*(H*J))
    (hle : H.natDegree ≤ J.natDegree) : 50 * H.natDegree ≤ 3 * n.sqrt := by
  have ⟨hs,hs'⟩ := sqrt_large hn
  obtain ⟨l,hl,hl1,hl2⟩ := hp (3999*n/4000) (by omega)
  obtain ⟨r,hr,hr1,hr2⟩ := hp (1249*n/1250) (by omega)
  let t := n.sqrt / 62 + 1
  let u := n.sqrt / 35 + 1
  have ht : n < 3844 * t^2 := sqrt_cover (n := n) (by decide : 0 < 62)
  have hu : n < 1225 * u^2 := sqrt_cover (n := n) (by decide : 0 < 35)
  have hat : 4000 * (n-l) ≤ n := by omega
  have hau : 1250 * (n-r) ≤ n := by omega
  have ht1 : n+n%2-l+1 ≤ t^2 := by omega
  have hu1 : n+n%2-r+1 ≤ u^2 := by omega
  have hnt : 50000*t ≤ n := by unfold t; omega
  have hnu : 30000*u ≤ n := by unfold u; omega
  have hgap : 2*(n-l)+1+2*t ≤ n-r := by omega
  have hwide : n-r+2*u ≤ 2*r-n-n%2-2 := by omega
  have hk := two_prime_bound (by omega : 17 ≤ n)
    hl (by omega) (by unfold t; omega) ht1 (by omega)
    hr (by omega) (by unfold u; omega) hu1 (by omega) hgap hwide hf hle
  unfold u at hk
  omega

-- III. Congruences and bounds for the endpoints of a primitive factor.

section Modulus

open Finset Real

lemma prime_window (hθ : ∀ x : ℝ, 500000 ≤ x → |Chebyshev.theta x - x| ≤ 0.024*x)
    {n : ℕ} (hn : 1000000 ≤ n) :
    ∃ s : Finset ℕ, (∀ l ∈ s, Nat.Prime l ∧ 501*n < 1000*l ∧ 1000*l ≤ 999*n) ∧
      exp (0.46*n) < ∏ l ∈ s, (l : ℝ) := by
  let x := 0.501*(n : ℝ)
  let y := 0.999*(n : ℝ)
  have hn' : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 500000 ≤ x := by unfold x; linarith
  have hxy : x ≤ y := by unfold x y; linarith
  have hy := hx.trans hxy
  have hle := Nat.primesLE_mono (Nat.floor_mono hxy)
  let s := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
  have hmem (l : ℕ) (hl : l ∈ s) :
      Nat.Prime l ∧ 501*n < 1000*l ∧ 1000*l ≤ 999*n := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hl
    obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp h₁
    have hbot : ⌊x⌋₊ < l := lt_of_not_ge (fun h => h₂ (Nat.mem_primesLE.mpr ⟨h,hp⟩))
    have ha := (Nat.floor_lt (by linarith : 0 ≤ x)).mp hbot
    have hb := (Nat.le_floor_iff (by linarith : 0 ≤ y)).mp hu
    refine ⟨hp, ?_, ?_⟩
    · exact_mod_cast (by unfold x at ha; linarith : 501*(n : ℝ) < 1000*l)
    · exact_mod_cast (by unfold y at hb; linarith : 1000*(l : ℝ) ≤ 999*n)
  have hpos (l : ℕ) (hl : l ∈ s) : (0 : ℝ) < l := by exact_mod_cast (hmem l hl).1.pos
  refine ⟨s, hmem, (lt_log_iff_exp_lt (Finset.prod_pos hpos)).mp ?_⟩
  rw [Real.log_prod (fun l hl => (hpos l hl).ne'), sum_sdiff_eq_sub hle,
    ← Chebyshev.theta_eq_sum_primesLE, ← Chebyshev.theta_eq_sum_primesLE]
  have hx' := (abs_le.mp (hθ x hx)).2
  have hy' := (abs_le.mp (hθ y hy)).1
  change 0.46*(n : ℝ) < Chebyshev.theta y - Chebyshev.theta x
  linarith [show 0.46*(n : ℝ) < y-x-0.024*x-0.024*y by unfold x y; linarith]

lemma coeff_cong {l : ℕ} {H : ℤ[X]}
    (he : H.map (Int.castRingHom (ZMod l)) =
      C (H.leadingCoeff : ZMod l) * (X-1)^H.natDegree) (i : ℕ) :
    (H.coeff i : ZMod l) = H.leadingCoeff *
      ((-1 : ZMod l)^(H.natDegree-i) * (H.natDegree.choose i : ZMod l)) := by
  have e := congrArg (fun P : (ZMod l)[X] => P.coeff i) he
  rw [coeff_map, coeff_C_mul, sub_eq_add_neg, ← C_1, ← map_neg, coeff_X_add_C_pow] at e
  exact e

lemma four_cong {l : ℕ} {H : ℤ[X]} (hk : 0 < H.natDegree)
    (he : H.map (Int.castRingHom (ZMod l)) =
      C (H.leadingCoeff : ZMod l) * (X-1)^H.natDegree) :
    (l : ℤ) ∣ H.eval 1 ∧
    (l : ℤ) ∣ H.eval 0 - (-1 : ℤ)^H.natDegree * H.leadingCoeff ∧
    (l : ℤ) ∣ H.coeff (H.natDegree-1) + H.natDegree * H.leadingCoeff ∧
    (l : ℤ) ∣ H.coeff 1 + H.natDegree * H.eval 0 := by
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  have h0 := coeff_cong he 0
  rw [coeff_zero_eq_eval_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
  refine ⟨?_, by rw [h0]; ring, ?_, ?_⟩
  · have h := congrArg (Polynomial.eval (1 : ZMod l)) he
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_one, sub_self, zero_pow hk.ne', mul_zero] at h
    rw [← _root_.map_one (Int.castRingHom (ZMod l)), eval_map_apply] at h
    exact h
  · rw [coeff_cong he, Nat.sub_sub_self hk, Nat.choose_symm hk, Nat.choose_one_right, pow_one]
    ring
  · rw [coeff_cong he, Nat.choose_one_right, h0,
      show (-1 : ZMod l)^H.natDegree = (-1 : ZMod l)^(H.natDegree-1)*(-1) by
        rw [← pow_succ, Nat.sub_add_cancel hk]]
    ring

lemma factor_constraints (hθ : ∀ x : ℝ, 500000 ≤ x → |Chebyshev.theta x - x| ≤ 0.024*x)
    {n : ℕ} (hn : 1000000 ≤ n) {H J : ℤ[X]}
    (hf : (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i)) = (X-1)^(n%2)*(H*J))
    (hk : 0 < H.natDegree) (hs : 50*H.natDegree ≤ 3*n.sqrt) :
    ∃ P : ℤ, exp (0.46*n) < (P : ℝ) ∧ P ∣ H.eval 1 ∧
      P ∣ H.eval 0 - (-1 : ℤ)^H.natDegree * H.leadingCoeff ∧
      P ∣ H.coeff (H.natDegree-1) + H.natDegree * H.leadingCoeff ∧
      P ∣ H.coeff 1 + H.natDegree * H.eval 0 := by
  have ⟨_,hs'⟩ := sqrt_large hn
  obtain ⟨s,hmem,hlarge⟩ := prime_window hθ hn
  have hdiv {x : ℤ} (h : ∀ l ∈ s, (l : ℤ) ∣ x) : (∏ l ∈ s, (l : ℤ)) ∣ x := by
    apply Finset.prod_dvd_of_coprime _ h
    intro a ha b hb hab
    apply Int.isCoprime_iff_nat_coprime.mpr
    rw [Int.natAbs_natCast, Int.natAbs_natCast, Nat.coprime_primes (hmem a ha).1 (hmem b hb).1]
    exact hab
  have he (l : ℕ) (hl : l ∈ s) : H.map (Int.castRingHom (ZMod l)) =
      C (H.leadingCoeff : ZMod l) * (X-1)^H.natDegree := by
    obtain ⟨hp,ha,hb⟩ := hmem l hl
    exact (factor_mod (by omega : 17 ≤ n) hp (by omega) (by omega) hf (by omega)).1
  refine ⟨∏ l ∈ s, (l : ℤ), ?_,
    hdiv (fun l hl => (four_cong hk (he l hl)).1),
    hdiv (fun l hl => (four_cong hk (he l hl)).2.1),
    hdiv (fun l hl => (four_cong hk (he l hl)).2.2.1),
    hdiv (fun l hl => (four_cong hk (he l hl)).2.2.2)⟩
  simpa only [Int.cast_prod, Int.cast_natCast] using hlarge

end Modulus

section HeightInt
open Finset

lemma no_square_lcm {q n : ℕ} (hp : q.Prime) (hq : n.sqrt < q) :
    ¬ (q : ℤ)^2 ∣ (n.lcmUpto : ℤ) := by
  have h : ¬q^2 ∣ n.lcmUpto := by
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero n),
      Nat.factorization_lcmUpto _ hp, not_le]
    exact Nat.log_lt_of_lt_pow' (by decide) (Nat.sqrt_lt'.mp hq)
  exact_mod_cast h

lemma height_of_support {n k a : ℕ} (hn : 0 < n) (hk : k+1 ≤ n)
    (hd : a ∣ n.lcmUpto)
    (hlarge : ∀ q : ℕ, q.Prime → n.sqrt < q → q ∣ a → q ∣ n.descFactorial (k+1)) :
    a ≤ n^(n.sqrt+k+1) := by
  let B := ∏ i ∈ Icc 1 n.sqrt, i ^ Nat.log i n
  let D := n.descFactorial (k+1)
  have hb : 0 < B := Finset.prod_pos fun i hi => pow_pos (mem_Icc.mp hi).1 _
  have hd' : 0 < D := Nat.descFactorial_pos.mpr hk
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.lcmUpto_ne_zero n) hd
  have hv : a ∣ B*D := by
    rw [← Nat.factorization_prime_le_iff_dvd ha (Nat.mul_pos hb hd').ne']
    intro q hp
    have hu := (Nat.factorization_prime_le_iff_dvd ha (Nat.lcmUpto_ne_zero n)).mpr hd q hp
    rw [Nat.factorization_lcmUpto _ hp] at hu
    by_cases hl : n.sqrt < q
    · by_cases ha' : q ∣ a
      · have hdv : q ∣ B*D := dvd_mul_of_dvd_right (hlarge q hp hl ha') _
        have h1 := hp.factorization_pos_of_dvd (Nat.mul_pos hb hd').ne' hdv
        have h2 := Nat.log_lt_of_lt_pow' (by decide : (2:ℕ) ≠ 0) (Nat.sqrt_lt'.mp hl)
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd ha']
        exact Nat.zero_le _
    · apply hu.trans
      apply (hp.pow_dvd_iff_le_factorization (Nat.mul_pos hb hd').ne').mp
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => i ^ Nat.log i n)
        (Finset.mem_Icc.mpr ⟨hp.one_le, le_of_not_gt hl⟩)) _
  have hB : B ≤ n^n.sqrt := by
    calc
      B ≤ ∏ _i ∈ Finset.Icc 1 n.sqrt, n :=
        Finset.prod_le_prod' (fun i _ => Nat.pow_log_le_self i hn.ne')
      _ = _ := by simp [Nat.card_Icc]
  refine (Nat.le_of_dvd (Nat.mul_pos hb hd') hv).trans ?_
  rw [Nat.add_assoc, pow_add]
  exact Nat.mul_le_mul hB (Nat.descFactorial_le_pow n (k+1))

lemma desc_dvd {n i j : ℕ} (h : i ≤ j) : n.descFactorial i ∣ n.descFactorial j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih => rw [Nat.descFactorial_succ]; exact dvd_mul_of_dvd_right ih _

end HeightInt

section Normalization

lemma coeff_index {n i j : ℕ} (a : ℕ → ℤ) (hi : i+j+1=n) :
    (∑ r ∈ Finset.range n, C (a r) * X^(n-1-r)).coeff j = a i := by
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · rw [coeff_C_mul_X_pow, if_pos (by omega)]
  · intro r hr hne
    have := Finset.mem_range.mp hr
    rw [coeff_C_mul_X_pow, if_neg (by omega)]

/-- Clear the much smaller denominator lcm(1,...,n) instead of n!.
A primitive integral factor still divides the new row by Gauss's lemma. -/
lemma smaller_row {n : ℕ} (hn : 3 ≤ n) {H : ℤ[X]} (hp : H.IsPrimitive)
    (h : H ∣ (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i))) :
    ∃ U : ℤ[X], H ∣ U ∧ U.natDegree = n-1 ∧ U.leadingCoeff = (n.lcmUpto : ℤ) ∧
      U.eval 0 ∣ (n.lcmUpto : ℤ) ∧ ∀ i j : ℕ, i+j+1=n →
        (n.choose i : ℤ) * U.coeff j = n.lcmUpto * ((-1 : ℤ)^i * eulerian n i) := by
  have haux (i : ℕ) (hi : i ≤ n) : ∃ z : ℤ, (n.choose i : ℤ) * z =
      n.lcmUpto * ((-1 : ℤ)^i * eulerian n i) := by
    obtain ⟨b,hb⟩ := Chebyshev.choose_dvd_lcmUpto hi
    refine ⟨(b : ℤ) * ((-1 : ℤ)^i * eulerian n i), ?_⟩
    rw [hb, Nat.cast_mul, mul_assoc]
  choose! a ha using haux
  let U : ℤ[X] := ∑ i ∈ Finset.range n, C (a i) * X^(n-1-i)
  have he (i j : ℕ) (hi : i+j+1=n) :
      (n.choose i : ℤ) * U.coeff j = n.lcmUpto * ((-1 : ℤ)^i * eulerian n i) := by
    unfold U
    rw [coeff_index a hi, ha i (by omega)]
  have hu : U.coeff (n-1) = (n.lcmUpto : ℤ) := by
    simpa [eulerian_start] using he 0 (n-1) (by omega)
  have hdeg : U.natDegree = n-1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
    · rw [hu]
      exact_mod_cast Nat.lcmUpto_ne_zero n
  refine ⟨U, ?_, hdeg, ?_, ?_, he⟩
  · let S : ℤ[X] := (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i))
    have hS : H ∣ S := h
    have hmul : C (n.factorial : ℤ) * U = C (n.lcmUpto : ℤ) * S := by
      unfold U S
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have ht : i ≤ n := (Finset.mem_range.mp hi).le
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      have hh : (n.factorial : ℤ) * a i =
          n.lcmUpto * ((-1 : ℤ)^i * eulerian n i * i.factorial * (n-i).factorial) := by
        rw [← Nat.choose_mul_factorial_mul_factorial ht, Nat.cast_mul, Nat.cast_mul]
        linear_combination (i.factorial : ℤ) * (n-i).factorial * ha i ht
      rw [hh]
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast H U hp]
    let φ := Int.castRingHom ℚ
    have hun : IsUnit (C (φ (n.factorial : ℤ)) : ℚ[X]) := by
      apply IsUnit.map
      rw [isUnit_iff_ne_zero]
      change (((n.factorial : ℤ) : ℚ)) ≠ 0
      positivity
    apply hun.dvd_mul_left.mp
    rw [← map_C, ← Polynomial.map_mul, hmul, Polynomial.map_mul]
    exact dvd_mul_of_dvd_right (Polynomial.map_dvd _ hS) _
  · rw [← coeff_natDegree, hdeg, hu]
  · have hi : eulerian n (n-1) = 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact eulerian_edge m
    have ht := he (n-1) 0 (by omega)
    rw [coeff_zero_eq_eval_zero, hi, Nat.cast_one, mul_one] at ht
    have hus : IsUnit ((-1 : ℤ)^(n-1)) := (isUnit_one.neg).pow _
    apply hus.dvd_mul_right.mp
    rw [← ht]
    exact dvd_mul_left _ _

end Normalization

lemma primitive_mod {q : ℕ} (hq : q.Prime) {H : ℤ[X]} (hp : H.IsPrimitive) :
    H.map (Int.castRingHom (ZMod q)) ≠ 0 := by
  intro he
  apply (Nat.prime_iff_prime_int.mp hq).not_isUnit
  apply hp
  rw [C_dvd_iff_dvd_coeff]
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom (ZMod q) _ = 0
  rw [← coeff_map, he, coeff_zero]

lemma endpoint_support {n q : ℕ} (hn : 3 ≤ n) (hq : q.Prime) (hl : n.sqrt < q)
    {H V : ℤ[X]} (hp : H.IsPrimitive)
    (hd : (H*V).natDegree = n-1)
    (ht : (H*V).leadingCoeff = (n.lcmUpto : ℤ))
    (hc : (H*V).eval 0 ∣ (n.lcmUpto : ℤ))
    (h : (q : ℤ) ∣ H.leadingCoeff ∨ (q : ℤ) ∣ H.eval 0) :
    ∃ i j : ℕ, i+j+1=n ∧ (i ≤ H.natDegree ∨ j ≤ H.natDegree) ∧
      ¬ (q : ℤ) ∣ (H*V).coeff j := by
  have : Fact q.Prime := ⟨hq⟩
  let φ := Int.castRingHom (ZMod q)
  have hm : H.map φ ≠ 0 := primitive_mod hq hp
  have hv : V ≠ 0 := by intro h; rw [h, mul_zero, natDegree_zero] at hd; omega
  have hd' := hd
  rw [natDegree_mul hp.ne_zero hv] at hd'
  have hpow := no_square_lcm hq hl
  rw [sq] at hpow
  have hdeg : (H.map φ).natDegree ≤ H.natDegree := natDegree_map_le
  rcases h with h | h
  · have hu : φ V.leadingCoeff ≠ 0 := by
      intro h0
      apply hpow
      rw [← ht, leadingCoeff_mul]
      exact mul_dvd_mul h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    have hm' : V.map φ ≠ 0 := by
      intro h0
      apply hu
      rw [← coeff_natDegree, ← coeff_map, h0, coeff_zero]
    have he := natDegree_map_of_leadingCoeff_ne_zero φ hu
    let j := ((H*V).map φ).natDegree
    have hj : j = (H.map φ).natDegree + V.natDegree := by
      unfold j
      rw [Polynomial.map_mul, natDegree_mul hm hm', he]
    refine ⟨n-1-j, j, by omega, .inl (by omega), ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change φ _ ≠ 0
    rw [← coeff_map]
    unfold j
    rw [coeff_natDegree, leadingCoeff_ne_zero, Polynomial.map_mul]
    exact mul_ne_zero hm hm'
  · have hu : φ (V.eval 0) ≠ 0 := by
      intro h0
      apply hpow
      apply dvd_trans _ hc
      rw [eval_mul]
      exact mul_dvd_mul h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    have h0 : (V.map φ).eval 0 ≠ 0 := by rw [eval_zero_map]; exact hu
    have hm' : V.map φ ≠ 0 := fun he => h0 (by rw [he, eval_zero])
    have hx : ¬ X^(H.natDegree+1) ∣ (H*V).map φ := by
      rw [Polynomial.map_mul]
      intro hx
      have hle : H.natDegree+1 ≤ ((H.map φ)*(V.map φ)).rootMultiplicity 0 :=
        (le_rootMultiplicity_iff (mul_ne_zero hm hm')).mpr (by simpa using hx)
      rw [rootMultiplicity_mul (mul_ne_zero hm hm'),
        rootMultiplicity_eq_zero (p := V.map φ) (show ¬ (V.map φ).IsRoot 0 from h0)] at hle
      have := two_roots_bound hm
      omega
    rw [X_pow_dvd_iff] at hx
    push Not at hx
    obtain ⟨j, hj, hj'⟩ := hx
    refine ⟨n-1-j, j, by omega, .inr (by omega), ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [coeff_map] at hj'
    exact hj'

lemma endpoint_height {n : ℕ} (hn : 3 ≤ n) {H : ℤ[X]} (hp : H.IsPrimitive)
    (h : H ∣ (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i))) :
    H.leadingCoeff.natAbs ≤ n^(n.sqrt+H.natDegree+1) ∧
    (H.eval 0).natAbs ≤ n^(n.sqrt+H.natDegree+1) := by
  obtain ⟨U,⟨V,rfl⟩,hd,ht,hc,he⟩ := smaller_row hn hp h
  have hv : V ≠ 0 := by intro h0; rw [h0, mul_zero, natDegree_zero] at hd; omega
  have hdeg := hd
  rw [natDegree_mul hp.ne_zero hv] at hdeg
  have hl : H.leadingCoeff ∣ (n.lcmUpto : ℤ) := by
    rw [← ht, leadingCoeff_mul]
    exact dvd_mul_right _ _
  have h0 : H.eval 0 ∣ (n.lcmUpto : ℤ) := by
    apply dvd_trans _ hc
    rw [eval_mul]
    exact dvd_mul_right _ _
  have bound (a : ℤ) (ha : a ∣ (n.lcmUpto : ℤ)) (ha' : a = H.leadingCoeff ∨ a = H.eval 0) :
      a.natAbs ≤ n^(n.sqrt+H.natDegree+1) := by
    have ha'' := Int.natAbs_dvd_natAbs.mpr ha
    rw [Int.natAbs_natCast] at ha''
    apply height_of_support (by omega) (by omega) ha''
    intro q hq hs hqa
    have hqa' := Int.natCast_dvd.mpr hqa
    obtain ⟨i,j,hij,hor,hcoeff⟩ := endpoint_support hn hq hs hp hd ht hc
      (by rcases ha' with heq | heq <;> rw [heq] at hqa' <;> first | exact .inl hqa' | exact .inr hqa')
    have hnq := Int.natCast_dvd_natCast.mp (hqa'.trans ha)
    have hdv : (q : ℤ) ∣ (n.choose i : ℤ) * (H*V).coeff j := by
      rw [he i j hij]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hnq) _
    have hqi : q ∣ n.choose i :=
      Int.natCast_dvd_natCast.mp (((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hdv).resolve_right hcoeff)
    rcases hor with hor | hor
    · apply dvd_trans _ (desc_dvd (by omega : i ≤ H.natDegree+1))
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_mul_of_dvd_right hqi _
    · apply dvd_trans _ (desc_dvd (by omega : n-i ≤ H.natDegree+1))
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm (by omega)]
      exact dvd_mul_of_dvd_right hqi _
  exact ⟨bound _ hl (.inl rfl), bound _ h0 (.inr rfl)⟩

section Estimates
open Real

lemma large_real {n : ℕ} (hn : 1000000 ≤ n) :
    (1000 : ℝ) ≤ n.sqrt ∧ (n.sqrt : ℝ)^2 ≤ n ∧ 1000*(n.sqrt : ℝ) ≤ n := by
  obtain ⟨h1,h3⟩ := sqrt_large hn
  exact ⟨by exact_mod_cast h1, by rw [sq]; exact_mod_cast Nat.sqrt_le n,
    by exact_mod_cast h3⟩

lemma log_bound {n : ℕ} (hn : 1000000 ≤ n) :
    log (n : ℝ) ≤ 0.014*(n.sqrt : ℝ) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs := (large_real hn).1
  have hs' : (n : ℝ) < ((n.sqrt : ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have hc : log 1000 < 6.94 := by
    have h := log_lt_log (by norm_num : (0:ℝ) < 1000) (by norm_num : (1000:ℝ) < 2^10)
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  have ht := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n.sqrt : ℝ)+1)/1000)
  rw [log_div (by positivity) (by norm_num)] at ht
  have h := log_lt_log h0 hs'
  rw [log_pow] at h
  norm_num at h
  linarith

lemma log_linear {n : ℕ} (hn : 1000000 ≤ n) : log (n : ℝ) ≤ 0.000014*(n : ℝ) := by
  linarith [(large_real hn).2.2, log_bound hn]

lemma large_height {n k : ℕ} (hn : 1000000 ≤ n) (hk : 50*k ≤ 3*n.sqrt) :
    (n : ℝ)^(n.sqrt+k+1) < exp (0.015*n) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hs,hss,_⟩ := large_real hn
  have hkr : (50 : ℝ)*k ≤ 3*(n.sqrt : ℝ) := by exact_mod_cast hk
  rw [← log_lt_iff_lt_exp (by positivity), log_pow]
  push_cast
  have hk' : (n.sqrt : ℝ)+k+1 ≤ 1.061*(n.sqrt : ℝ) := by linarith
  refine (mul_le_mul hk' (log_bound hn) (log_natCast_nonneg n) (by positivity)).trans_lt ?_
  nlinarith

lemma int_size (a : ℤ) : |(a : ℝ)| = (a.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

lemma size_of_dvd {a P : ℤ} (ha : a ≠ 0) (hd : P ∣ a) : (P : ℝ) ≤ |(a : ℝ)| := by
  have he : P.natAbs ≤ a.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr hd)
  apply (le_abs_self (P : ℝ)).trans
  rw [int_size, int_size]
  exact_mod_cast he

lemma huge_window {n : ℕ} (hn : 1000000 ≤ n) :
    20*(n : ℝ)^2*exp (0.421*n) < exp (0.46*n) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn' : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 20*(n : ℝ)^2 ≤ (n : ℝ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ))
      (by linarith : (0:ℝ) ≤ n-20)]
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_lt
  rw [← log_lt_iff_lt_exp (by positivity), log_mul (by positivity) (by positivity), log_pow, log_exp]
  push_cast
  linarith [log_linear hn]

lemma bernoulli_even_nonzero {m : ℕ} (hm : 0 < m) (he : Even m) : bernoulli m ≠ 0 := by
  obtain ⟨k, hk⟩ := he
  rw [show m=2*k by omega]
  intro hz
  have hn : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h := riemannZeta_ne_zero_of_one_lt_re (s := (2 : ℂ)*k) (by
    norm_num [Complex.mul_re]
    linarith)
  rw [riemannZeta_two_mul_nat (by omega), hz] at h
  simp at h

end Estimates

-- IV. Locate successive roots using real division and the intermediate value theorem.

/-! Division by a linear monic polynomial is useful even before we know
the root exists. This gives elementary substitutes for contour estimates. -/
section LinearDivision

variable {K : Type*} [NormedField K]

lemma strip_coeff (P : K[X]) (x : K) (i : ℕ) :
    (P /ₘ (X-C x)).coeff i = P.coeff (i+1) + x * (P /ₘ (X-C x)).coeff (i+1) := by
  have he := congrArg (fun Q : K[X] => Q.coeff (i+1))
    (X_sub_C_mul_divByMonic_eq_sub_modByMonic P x)
  rw [coeff_X_sub_C_mul, modByMonic_X_sub_C_eq_C_eval, coeff_sub, coeff_C_succ, sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

lemma strip_eval (P : K[X]) (x : K) :
    P.eval x = P.coeff 0 + x * (P /ₘ (X-C x)).coeff 0 := by
  have he := congrArg (fun Q : K[X] => Q.eval 0)
    (X_sub_C_mul_divByMonic_eq_sub_modByMonic P x)
  rw [modByMonic_X_sub_C_eq_C_eval, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_C] at he
  rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]
  linear_combination he

lemma strip_bound (P : K[X]) (x : K) (E : ℕ → ℝ)
    (hE : ∀ i, 0 ≤ E i)
    (hc : ∀ i, ‖P.coeff (i+1)‖ ≤ 2 * E i)
    (hs : ∀ i, ‖x‖ * E (i+1) ≤ 0.01 * E i) :
    ∀ i : ℕ, ‖(P /ₘ (X-C x)).coeff i‖ ≤ 3 * E i := by
  let Q := P /ₘ (X-C x)
  intro i
  let N := Q.natDegree + i + 1
  have hN : Q.natDegree < N := by unfold N; omega
  have hh : ‖Q.coeff N‖ ≤ 3 * E N := by
    rw [coeff_eq_zero_of_natDegree_lt hN, norm_zero]
    linarith [hE N]
  refine Nat.decreasingInduction' (P := fun j => ‖Q.coeff j‖ ≤ 3*E j)
    ?_ (by unfold N; omega : i ≤ N) hh
  intro j _ _ h
  have he : Q.coeff j = P.coeff (j+1) + x * Q.coeff (j+1) := strip_coeff P x j
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg x), hc j, hs j, hE j]

lemma root_scale (P : K[X]) (E : ℕ → ℝ) (ρ : ℝ)
    (hr : 0 < ρ) (he : 0 < E 0) (hE : ∀ i, 0 ≤ E i)
    (hl : 0.98 * E 0 ≤ ‖P.coeff 0‖)
    (hc : ∀ i, ‖P.coeff (i+1)‖ ≤ 2 * E (i+1))
    (h1 : E 1 = ρ * E 0)
    (hs : ∀ i, E (i+2) ≤ 0.000001 * ρ * E (i+1))
    (x : K) (hx : P.IsRoot x) : ‖x⁻¹‖ ≤ 4 * ρ := by
  by_cases h0 : x = 0
  · simp [h0, hr.le]
  rw [norm_inv]
  by_contra! h
  have ha : ‖x‖ * ρ < 0.25 := by
    have := (lt_inv_comm₀ (by positivity : 0 < 4*ρ) (norm_pos_iff.mpr h0)).mp h
    have ha := (lt_div_iff₀ (by positivity : 0 < 4*ρ)).mp
      (show ‖x‖ < 1 / (4*ρ) by rwa [one_div])
    linarith
  have hs' (i : ℕ) : ‖x‖ * E (i+2) ≤ 0.01 * E (i+1) := by
    linarith [mul_le_mul_of_nonneg_left (hs i) (norm_nonneg x),
      mul_le_mul_of_nonneg_right ha.le (hE (i+1)), hE (i+1)]
  have hb := strip_bound P x (fun i => E (i+1)) (fun i => hE _) hc hs' 0
  have hz : P.coeff 0 = -(x * (P /ₘ (X-C x)).coeff 0) := by
    rw [IsRoot, strip_eval] at hx
    exact eq_neg_of_add_eq_zero_left hx
  rw [hz, norm_neg, norm_mul] at hl
  change ‖(P /ₘ (X-C x)).coeff 0‖ ≤ 3 * E 1 at hb
  rw [h1] at hb
  linarith [mul_le_mul_of_nonneg_left hb (norm_nonneg x),
    mul_lt_mul_of_pos_right ha he]

end LinearDivision

section RealDivision

lemma strip_at_real (P : ℝ[X]) (E : ℕ → ℝ) (ρ : ℝ)
    (hE : ∀ i, 0 ≤ E i)
    (hc : ∀ i, ‖P.coeff (i+1)‖ ≤ 2 * E (i+1))
    (hs : ∀ i, E (i+2) ≤ 0.000001 * ρ * E (i+1))
    {x : ℝ} (hx : 0 ≤ x) (hu : x * ρ ≤ 1.005) :
    ∀ i : ℕ, ‖(P /ₘ (X-C x)).coeff i‖ ≤ 3 * E (i+1) := by
  apply strip_bound P x (fun i => E (i+1)) (fun _ => hE _) hc
  intro i
  rw [Real.norm_of_nonneg hx]
  change x * E (i+2) ≤ 0.01 * E (i+1)
  linarith [mul_le_mul_of_nonneg_left (hs i) hx,
    mul_le_mul_of_nonneg_right hu (hE (i+1)), hE (i+1)]

lemma two_terms (P : ℝ[X]) (E : ℕ → ℝ) (ρ σ : ℝ)
    (hσ : |σ| = 1) (hE : ∀ i, 0 ≤ E i)
    (hc : ∀ i, ‖P.coeff (i+1)‖ ≤ 2 * E (i+1))
    (h1 : E 1 = ρ * E 0)
    (hs : ∀ i, E (i+2) ≤ 0.000001 * ρ * E (i+1))
    (ha : |σ * P.coeff 0 - E 0| ≤ 0.0001 * E 0)
    (hb : |σ * P.coeff 1 + E 1| ≤ 0.0001 * E 1)
    {x : ℝ} (hx : 0 ≤ x) (hu : x * ρ ≤ 1.005) :
    |σ * P.eval x - (1 - x*ρ) * E 0| ≤ 0.001 * E 0 := by
  let Q := P /ₘ (X-C x)
  have hq : |Q.coeff 1| ≤ 3*E 2 := strip_at_real P E ρ hE hc hs hx hu 1
  have hx1 : x * E 1 ≤ 1.005 * E 0 := by
    rw [h1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (hE 0)
  have hx2 : x * |Q.coeff 1| ≤ 0.00001 * E 1 := by
    have h := hs 0
    norm_num at h
    linarith [mul_le_mul_of_nonneg_left h hx,
      mul_le_mul_of_nonneg_right hu (hE 1), mul_le_mul_of_nonneg_left hq hx, hE 1]
  have he : Q.coeff 0 = P.coeff 1 + x * Q.coeff 1 := strip_coeff P x 0
  have he' : P.eval x = P.coeff 0 + x * Q.coeff 0 := strip_eval P x
  rw [he] at he'
  rw [show σ * P.eval x - (1 - x*ρ) * E 0 =
      (σ * P.coeff 0 - E 0) + x * (σ * P.coeff 1 + E 1) + x * (x * (σ * Q.coeff 1)) by
        rw [he', h1]; ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  simp only [abs_mul, abs_of_nonneg hx, hσ, one_mul]
  linarith [mul_le_mul_of_nonneg_left hb hx, mul_le_mul_of_nonneg_left hx2 hx, hE 0]

lemma positive_root (P : ℝ[X]) (E : ℕ → ℝ) (ρ σ : ℝ)
    (hr : 0 < ρ) (he : 0 < E 0)
    (hσ : |σ| = 1) (hE : ∀ i, 0 ≤ E i)
    (hc : ∀ i, ‖P.coeff (i+1)‖ ≤ 2 * E (i+1))
    (h1 : E 1 = ρ * E 0)
    (hs : ∀ i, E (i+2) ≤ 0.000001 * ρ * E (i+1))
    (ha : |σ * P.coeff 0 - E 0| ≤ 0.0001 * E 0)
    (hb : |σ * P.coeff 1 + E 1| ≤ 0.0001 * E 1) :
    ∃ x : ℝ, P.IsRoot x ∧ 0 < x ∧ x*ρ ≤ 1.005 ∧
      0.99*ρ ≤ x⁻¹ ∧ x⁻¹ ≤ 1.01*ρ := by
  let a := 0.995 / ρ
  let b := 1.005 / ρ
  have hapos : 0 < a := by unfold a; positivity
  have hbpos : 0 < b := by unfold b; positivity
  have ha' : a*ρ = 0.995 := div_mul_cancel₀ _ hr.ne'
  have hb' : b*ρ = 1.005 := div_mul_cancel₀ _ hr.ne'
  have test := fun {x : ℝ} => two_terms P E ρ σ hσ hE hc h1 hs ha hb (x := x)
  have hpa : 0 ≤ σ * P.eval a := by
    have h := (abs_le.mp (test hapos.le (by linarith))).1
    rw [ha'] at h
    linarith
  have hpb : σ * P.eval b ≤ 0 := by
    have h := (abs_le.mp (test hbpos.le hb'.le)).2
    rw [hb'] at h
    linarith
  have hab : a ≤ b := by unfold a b; gcongr; norm_num
  have hcont : Continuous (fun x : ℝ => σ * P.eval x) := continuous_const.mul P.continuous
  obtain ⟨x,⟨hx,hx'⟩,hval⟩ := intermediate_value_Icc' hab hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (σ * P.eval b) (σ * P.eval a) from ⟨hpb,hpa⟩)
  have hpos := hapos.trans_le hx
  have hne : σ ≠ 0 := by intro h; simp [h] at hσ
  have hx1 := (mul_le_mul_of_nonneg_right hx hr.le)
  have hx2 := (mul_le_mul_of_nonneg_right hx' hr.le)
  refine ⟨x, (mul_eq_zero.mp hval).resolve_left hne, hpos, hx2.trans hb'.le, ?_, ?_⟩
  · rw [← one_div, le_div_iff₀ hpos]
    linarith
  · rw [← one_div, div_le_iff₀ hpos]
    linarith

end RealDivision

section RootFamily

lemma strip_roots {P : ℝ[X]} {x : ℝ} (hne : P ≠ 0) (h : P.IsRoot x) :
    (P.map Complex.ofRealHom).roots.map (fun z => z⁻¹) =
      ((x⁻¹ : ℝ) : ℂ) ::ₘ (((P /ₘ (X-C x)).map Complex.ofRealHom).roots.map
        (fun z => z⁻¹)) := by
  have he := X_sub_C_mul_divByMonic_eq_sub_modByMonic P x
  rw [modByMonic_X_sub_C_eq_C_eval, show P.eval x = 0 from h, C_0, sub_zero] at he
  have hm := congrArg (Polynomial.map Complex.ofRealHom) he
  rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C] at hm
  have hz := Polynomial.map_ne_zero (f := Complex.ofRealHom) hne
  rw [← hm] at hz
  rw [← hm, roots_mul hz, roots_X_sub_C, Multiset.singleton_add, Multiset.map_cons,
    Complex.ofReal_inv]
  rfl

lemma strip_roots_bound (P : ℝ[X]) (E : ℕ → ℝ) (ρ : ℝ)
    (hr : 0 < ρ) (he : 0 < E 0) (hE : ∀ i, 0 ≤ E i)
    (hl : 0.98 * E 0 ≤ ‖P.coeff 0‖)
    (hc : ∀ i, ‖P.coeff (i+1)‖ ≤ 2 * E (i+1))
    (h1 : E 1 = ρ * E 0)
    (hs : ∀ i, E (i+2) ≤ 0.000001 * ρ * E (i+1))
    (z : ℂ) (hz : z ∈ (P.map Complex.ofRealHom).roots.map (fun x => x⁻¹)) :
    ‖z‖ ≤ 4 * ρ := by
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
  have hcoeff (i : ℕ) : ‖(P.map Complex.ofRealHom).coeff i‖ = ‖P.coeff i‖ := by
    rw [coeff_map]
    exact Complex.norm_real _
  exact root_scale _ E ρ hr he hE (by rw [hcoeff]; exact hl)
    (fun i => by rw [hcoeff]; exact hc i) h1 hs x (isRoot_of_mem_roots hx)

/-- One step adds only a multiple of the next envelope to the coefficient
error. Consequently the errors do not accumulate with the number of roots. -/
lemma strip_error (P Q : ℝ[X]) (E R : ℕ → ℝ) {j : ℕ}
    (hj : 0 < R (j+1)) (hE : ∀ i, 0 ≤ E i)
    (hs : ∀ i, E (j+i+2) ≤ 0.000001 * R (j+1) * E (j+i+1))
    (hc : ∀ i, ‖Q.coeff (i+1)‖ ≤ 2 * E (j+i+1))
    (ha : ∀ i, |Q.coeff i - P.coeff (j+i)| * R (j+1) ≤ 0.00001 * E (j+i+1))
    {x : ℝ} (hx : 0 ≤ x) (hu : x * R (j+1) ≤ 1.005) (i : ℕ) :
    |(Q /ₘ (X-C x)).coeff i - P.coeff (j+1+i)| * R (j+1) ≤ 4 * E (j+1+i+1) := by
  let V := Q /ₘ (X-C x)
  have hq : |V.coeff (i+1)| ≤ 3 * E (j+i+2) :=
    strip_at_real Q (fun t => E (j+t)) _ (fun _ => hE _) hc hs hx hu (i+1)
  have h := ha (i+1)
  have hdx : |V.coeff i - Q.coeff (i+1)| = x * |V.coeff (i+1)| := by
    have hh : V.coeff i = Q.coeff (i+1) + x*V.coeff (i+1) := strip_coeff _ _ _
    rw [hh, add_sub_cancel_left, abs_mul, abs_of_nonneg hx]
  rw [Nat.add_right_comm j 1 i]
  apply (mul_le_mul_of_nonneg_right (abs_sub_le _ (Q.coeff (i+1)) _) hj.le).trans
  rw [hdx, add_mul]
  have hh := mul_le_mul hu hq (abs_nonneg _) (by norm_num)
  rw [← Nat.add_assoc j i 1] at h
  rw [show j+i+2 = j+i+1+1 by omega] at hh
  linarith only [h, hh, hE (j+i+1+1)]

lemma approx_signed {a b σ E : ℝ} (he : 0 ≤ E) (hσ : |σ| = 1)
    (h : |a-b| ≤ 0.00001 * E) (hb : |σ*b - E| ≤ 0.00001 * E) :
    |σ*a - E| ≤ 0.0001 * E := by
  apply (abs_sub_le _ (σ*b) _).trans
  rw [← mul_sub, abs_mul, hσ, one_mul]
  linarith

set_option maxHeartbeats 1200000 in
/-- Locate the large reciprocal roots without an argument-principle assumption.
The input envelope is extended by zero past the polynomial. -/
lemma large_reciprocals (P : ℝ[X]) (E R σ : ℕ → ℝ) (s : ℕ)
    (hE : ∀ i, 0 ≤ E i) (hpos : ∀ i, i < s → 0 < E i)
    (hr : ∀ j, j < s → 0 < R (j+1))
    (hσ : ∀ i, |σ i| = 1) (hσ' : ∀ i, σ (i+1) = -σ i)
    (hc : ∀ i, |P.coeff i| ≤ E i)
    (hnear : ∀ i, i ≤ s → |σ i * P.coeff i - E i| ≤ 0.00001 * E i)
    (hstep : ∀ i, i < s → E (i+1) = R (i+1) * E i)
    (hs : ∀ j, j < s → ∀ i, E (j+i+2) ≤ 0.000001 * R (j+1) * E (j+i+1))
    (hsep : ∀ j m, j < m → m < s → R (m+1) ≤ 0.000001 * R (j+1)) :
    ∃ A : ℕ → Multiset ℂ,
      A 0 = (P.map Complex.ofRealHom).roots.map (fun z => z⁻¹) ∧
      ∀ j, j < s →
        (∀ z ∈ A j, ‖z‖ ≤ 4 * R (j+1)) ∧
        ∃ a : ℝ, 0.99 * R (j+1) ≤ a ∧ a ≤ 1.01 * R (j+1) ∧
          A j = (a : ℂ) ::ₘ A (j+1) := by
  let good (j : ℕ) (Q : ℝ[X]) : Prop :=
    (∀ i, |Q.coeff i - P.coeff (j+i)| ≤ 0.00001 * E (j+i)) ∧
    ∀ m, j ≤ m → m < s → ∀ i,
      |Q.coeff i - P.coeff (j+i)| * R (m+1) ≤ 0.00001 * E (j+i+1)
  have hg : good 0 P := by
    constructor
    · intro i
      simpa using (show 0 ≤ 0.00001 * E i by have := hE i; positivity)
    · intro m _ _ i
      simpa using (show 0 ≤ 0.00001 * E (i+1) by have := hE (i+1); positivity)
  have step (j : ℕ) (Q : ℝ[X]) (hj : j < s) (hq : good j Q) :
      ∃ x : ℝ, good (j+1) (Q /ₘ (X-C x)) ∧
        (∀ z ∈ (Q.map Complex.ofRealHom).roots.map (fun a => a⁻¹), ‖z‖ ≤ 4*R (j+1)) ∧
        0.99 * R (j+1) ≤ x⁻¹ ∧ x⁻¹ ≤ 1.01 * R (j+1) ∧
        (Q.map Complex.ofRealHom).roots.map (fun z => z⁻¹) =
          ((x⁻¹ : ℝ) : ℂ) ::ₘ (((Q /ₘ (X-C x)).map Complex.ofRealHom).roots.map
            (fun z => z⁻¹)) := by
    have hc' (i : ℕ) : ‖Q.coeff (i+1)‖ ≤ 2 * E (j+i+1) := by
      rw [Real.norm_eq_abs, Nat.add_assoc]
      linarith [abs_sub_abs_le_abs_sub (Q.coeff (i+1)) (P.coeff (j+(i+1))),
        hq.1 (i+1), hc (j+(i+1)), hE (j+(i+1))]
    have ha : |σ j * Q.coeff 0 - E j| ≤ 0.0001 * E j :=
      approx_signed (hE j) (hσ j) (hq.1 0) (hnear j hj.le)
    have hb : |σ j * Q.coeff 1 + E (j+1)| ≤ 0.0001 * E (j+1) := by
      have h := approx_signed (hE (j+1)) (hσ (j+1)) (hq.1 1) (hnear (j+1) hj)
      rw [hσ', neg_mul, ← neg_add', abs_neg] at h
      exact h
    have hl : 0.98 * E j ≤ ‖Q.coeff 0‖ := by
      have h := le_abs_self (σ j * Q.coeff 0)
      rw [abs_mul, hσ, one_mul] at h
      rw [Real.norm_eq_abs]
      linarith [(abs_le.mp ha).1, hE j]
    have hn : Q ≠ 0 := by
      intro h
      rw [h, coeff_zero, norm_zero] at hl
      linarith [hpos _ hj]
    obtain ⟨x,hx,hx0,hux,h1,h2⟩ :=
      positive_root Q (fun i => E (j+i)) _ _ (hr j hj) (hpos j hj)
        (hσ j) (fun _ => hE _) hc' (hstep j hj) (hs j hj) ha hb
    refine ⟨x, ?_, strip_roots_bound Q (fun i => E (j+i)) _ (hr j hj) (hpos j hj)
      (fun _ => hE _) hl hc' (hstep j hj) (hs j hj), h1, h2, strip_roots hn hx⟩
    have he := strip_error P Q E R (hr j hj) hE (hs j hj) hc' (hq.2 j le_rfl hj) hx0.le hux
    constructor
    · intro i
      apply le_of_mul_le_mul_right _ (hr j hj)
      have h := hs j hj i
      rw [Nat.add_right_comm j 1 i]
      have he' := he i
      rw [Nat.add_right_comm j 1 i] at he'
      change E (j+i+1+1) ≤ _ at h
      linarith [mul_nonneg (hr j hj).le (hE (j+i+1))]
    · intro m hm hms i
      have h := hsep j m hm hms
      apply le_of_mul_le_mul_right _ (hr j hj)
      have hbound := mul_le_mul_of_nonneg_left h
        (abs_nonneg ((Q /ₘ (X-C x)).coeff i - P.coeff (j+1+i)))
      have e := mul_le_mul_of_nonneg_right hbound (hr j hj).le
      have e' := mul_le_mul_of_nonneg_right (he i) (hr j hj).le
      linarith [mul_nonneg (hE (j+1+i+1)) (hr j hj).le]
  choose! x hx using step
  let F : ℕ → ℝ[X] := Nat.rec (motive := fun _ => ℝ[X]) P
    (fun j Q => Q /ₘ (X-C (x j Q)))
  have hf (j : ℕ) (hj : j ≤ s) : good j (F j) := by
    induction j with
    | zero => exact hg
    | succ j ih => exact (hx j (F j) hj (ih (by omega))).1
  refine ⟨fun j => ((F j).map Complex.ofRealHom).roots.map (fun z => z⁻¹), rfl, ?_⟩
  intro j hj
  obtain ⟨_,hb,h1,h2,he⟩ := hx j (F j) hj (hf j hj.le)
  exact ⟨hb, (x j (F j))⁻¹, h1, h2, he⟩

end RootFamily

-- V. Bounds on the Eulerian row and the two families of scales.

section EulerEst
open Finset

lemma row_reflection {n i j : ℕ} (h : i+j+1=n) : eulerian n i = eulerian n j := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [show j=n by omega, eulerian_start, eulerian_edge]
    | succ i =>
      cases j with
      | zero =>
        rw [show i+1=n by omega, eulerian_start, eulerian_edge]
      | succ j =>
        rw [eulerian, eulerian, ih (show i+1+j+1=n by omega),
          ih (show i+(j+1)+1=n by omega), show n-i=j+2 by omega, show n-j=i+2 by omega, add_comm]

lemma worpitzky_nat (n t : ℕ) :
    ∑ i ∈ range (n+1), eulerian n i * (t+i).choose n = t^n := by
  have he := congrArg (Polynomial.eval (t : ℚ)) (worpitzky n)
  simp only [eval_finsetSum, eval_mul, eval_natCast, eval_comp, eval_add, eval_X,
    ← Nat.cast_add, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, eval_pow] at he
  have he' : ∑ i ∈ range (n+1), eulerian n i * (n.factorial * (t+i).choose n) =
      n.factorial * t^n := by exact_mod_cast he
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n)
  rw [← he', Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma neighbour_choose {n r : ℕ} (h : r+1 ≠ n) :
    (r+1).choose n ≤ (n+1) * r.choose n := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    omega
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r+1-n)
    rw [← Nat.choose_mul_succ_eq, mul_comm (n+1), mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith [show r+1=(r+1-n)+n by omega,
      Nat.mul_le_mul_left n (show 1 ≤ r+1-n by omega)]

lemma eulerian_bounds {n i : ℕ} (hi : i < n) :
    eulerian n i ≤ (i+1)^n ∧ (i+1)^n ≤ eulerian n i + (n+1)*i^n := by
  let j := n-1-i
  have hj : i+j+1=n := by unfold j; omega
  have hj' : j ∈ range (n+1) := mem_range.mpr (by omega)
  let f := fun r => eulerian n r * (i+1+r).choose n
  have he : f j = eulerian n i := by
    unfold f
    rw [show i+1+j=n by omega, Nat.choose_self, mul_one, row_reflection hj]
  have hs : ∑ r ∈ range (n+1), f r = (i+1)^n := worpitzky_nat n (i+1)
  rw [← Finset.sum_erase_add _ _ hj', he] at hs
  have hle : ∑ r ∈ (range (n+1)).erase j, f r ≤ (n+1)*i^n := by
    rw [← worpitzky_nat n i, Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _)
      (fun i _ _ => Nat.zero_le _))
    apply Finset.sum_le_sum
    intro r hr
    have hrj := (mem_erase.mp hr).1
    unfold f
    rw [show i+1+r=i+r+1 by omega, mul_left_comm (n+1)]
    exact Nat.mul_le_mul_left _ (neighbour_choose (by omega))
  omega

end EulerEst

section Scale
open Real

lemma base_gap {i t n : ℕ} (hn : 0 < n) (hi : 0 < i) (ht : 0 < t)
    {L : ℝ} (hg : L * t * ((i : ℝ)+1) ≤ n * ((t : ℝ)-i)) :
    (((t : ℝ)+1)/t)^n * exp L ≤ (((i : ℝ)+1)/i)^n := by
  have hi' : (0 : ℝ) < i := by positivity
  have ht' : (0 : ℝ) < t := by positivity
  have hn' : (0 : ℝ) < n := by positivity
  have h := log_le_sub_one_of_pos
    (by positivity : 0 < (((t : ℝ)+1)/t)/(((i : ℝ)+1)/i))
  rw [log_div (by positivity) (by positivity)] at h
  have he : (((t : ℝ)+1)/t)/(((i : ℝ)+1)/i) - 1 ≤ -L/n := by
    field_simp
    linarith
  have hh := (le_div_iff₀ hn').mp (h.trans he)
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity)
    (by positivity), log_exp, log_pow, log_pow]
  linarith

lemma base_lower {n i : ℕ} (hn : 1000000 ≤ n) (hi : 0 < i)
    (his : 50*i ≤ 9*n.sqrt) :
    (n : ℝ)^5 ≤ (((i : ℝ)+1)/i)^n := by
  obtain ⟨hs,hs',_⟩ := large_real hn
  have hi' : (50 : ℝ)*i ≤ 9*(n.sqrt : ℝ) := by exact_mod_cast his
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hip : (0 : ℝ) < i := by positivity
  have hib : (i : ℝ)+1 ≤ (n.sqrt : ℝ) := by linarith
  have hl := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (((i:ℝ)+1)/i)⁻¹)
  rw [log_inv, inv_div] at hl
  have he : (i : ℝ)/(i+1)-1 = -1/((i : ℝ)+1) := by field_simp; ring
  rw [he, neg_div, neg_le_neg_iff] at hl
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_left hl hn'.le)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  have h := mul_le_mul (log_bound hn) hib (by positivity) (by positivity)
  nlinarith

lemma eulerian_relative {n i : ℕ} (hn : 1000000 ≤ n) (his : 50*i ≤ 9*n.sqrt) :
    0.99999 * ((i : ℝ)+1)^n ≤ (eulerian n i : ℝ) ∧
      (eulerian n i : ℝ) ≤ ((i : ℝ)+1)^n := by
  have hs := (sqrt_large hn).2
  obtain ⟨h₁,h₂⟩ := eulerian_bounds (by omega : i < n)
  have ha : ((i : ℝ)+1)^n ≤ (eulerian n i : ℝ) + (n+1 : ℝ)*i^n := by exact_mod_cast h₂
  refine ⟨?_, by exact_mod_cast h₁⟩
  have hsm : ((n:ℝ)+1)*i^n ≤ 0.00001*((i:ℝ)+1)^n := by
    by_cases hi : i=0
    · rw [hi, Nat.cast_zero, zero_pow (by omega : n ≠ 0), mul_zero]
      positivity
    have h := base_lower hn (Nat.pos_of_ne_zero hi) his
    rw [div_pow, le_div_iff₀ (by positivity)] at h
    have hn' : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (n : ℝ)^2 ≤ (n : ℝ)^5 :=
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ n) (by decide)
    have hsmall : (n : ℝ)+1 ≤ 0.00001*(n : ℝ)^5 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n-1000000) (by positivity : (0 : ℝ) ≤ n)]
    exact (mul_le_mul_of_nonneg_right hsmall (by positivity : (0:ℝ) ≤ (i:ℝ)^n)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by norm_num))
  linarith

lemma near_base_gap {i t n : ℕ} (hn : 1000000 ≤ n) (hi : 0 < i) (hit : i < t)
    (his : 50*i ≤ 9*n.sqrt) :
    (((t : ℝ)+1)/t)^n * exp 20 ≤ (((i : ℝ)+1)/i)^n := by
  obtain ⟨hs,hs',_⟩ := large_real hn
  have hti : (i:ℝ)+1 ≤ t := by exact_mod_cast hit
  have hi' : (50 : ℝ)*i ≤ 9*(n.sqrt : ℝ) := by exact_mod_cast his
  have hib : (i : ℝ)+1 ≤ 0.2*(n.sqrt : ℝ) := by linarith
  have h1 : 20*((i : ℝ)+1)^2 ≤ n := by nlinarith [sq_le_sq₀ (by positivity) (by positivity) |>.mpr hib]
  have h2 : (t : ℝ) ≤ (i+1 : ℝ)*(t-i) := by
    nlinarith [mul_le_mul_of_nonneg_left hti (by positivity : 0 ≤ (i : ℝ))]
  apply base_gap (by omega) hi (by omega)
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ (t : ℝ)-i),
    mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (i : ℝ)+1)]

lemma far_base_gap {i t n : ℕ} (hn : 1000000 ≤ n) (hi : 0 < i) (hit : 6*i ≤ 5*t)
    (his : 50*i ≤ 9*n.sqrt) :
    (((t : ℝ)+1)/t)^n * (n : ℝ)^5 ≤ (((i : ℝ)+1)/i)^n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [← exp_log (by positivity : (0 : ℝ) < (n : ℝ)^5)]
  apply base_gap (by omega) hi (by omega)
  rw [log_pow]
  push_cast
  obtain ⟨hs,hs',_⟩ := large_real hn
  have hi' : (50 : ℝ)*i ≤ 9*(n.sqrt : ℝ) := by exact_mod_cast his
  have ht' : (6 : ℝ)*i ≤ 5*(t : ℝ) := by exact_mod_cast hit
  have hib : (i : ℝ)+1 ≤ (n.sqrt : ℝ) := by linarith
  have hl : 30*log (n : ℝ)*((i : ℝ)+1) ≤ n := by
    nlinarith [mul_le_mul (log_bound hn) hib (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left ht' hn'.le,
    mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (t : ℝ))]

lemma scale_interval {b i n : ℕ} (hb : b ≤ 1) (hi : 0 < i) (hin : i < n) :
    0 < ((i : ℝ)+b) / ((n : ℝ)+1-i-b) ∧ 1 ≤ (n : ℝ)*(((i : ℝ)+b) / ((n : ℝ)+1-i-b)) ∧
    ((i : ℝ)+b) / ((n : ℝ)+1-i-b) ≤ n := by
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (i : ℝ) + b ≤ n := by exact_mod_cast (by omega : i+b ≤ n)
  have h3 : (0 : ℝ) < n+1-(i:ℝ)-b := by linarith
  have h4 : (1 : ℝ) ≤ i + (b : ℝ) := by linarith [(show (0:ℝ) ≤ b by positivity)]
  refine ⟨div_pos (by linarith) h3, ?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ h3]
    nlinarith
  · rw [div_le_iff₀ h3]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ n)]

lemma scale_near {b i t n : ℕ} (hn : 1000000 ≤ n) (hb : b ≤ 1)
    (hi : 0 < i) (his : 50*i ≤ 9*n.sqrt) (ht : t ≤ 2*i) :
    ((t : ℝ)+b) / ((n : ℝ)+1-t-b) ≤ 4 * (((i : ℝ)+b) / ((n : ℝ)+1-i-b)) := by
  have hs := (sqrt_large hn).2
  have ht' : (t : ℝ)+b ≤ 2*((i : ℝ)+b) := by exact_mod_cast (by omega : t+b ≤ 2*(i+b))
  have hd : (n : ℝ)+1-i-b ≤ 2*((n : ℝ)+1-t-b) := by
    have hh : (2 : ℝ)*(t : ℝ)+b ≤ (n : ℝ)+1+i := by exact_mod_cast
      (by omega : 2*t+b ≤ n+1+i)
    linarith
  have hi' : (i : ℝ)+b ≤ n := by exact_mod_cast (by omega : i+b ≤ n)
  have h₁ : (0 : ℝ) < n+1-(i:ℝ)-b := by linarith
  have h₂ : (0 : ℝ) < n+1-(t:ℝ)-b := by linarith
  rw [← mul_div_assoc, div_le_div_iff₀ h₂ h₁]
  linarith [mul_le_mul_of_nonneg_right ht' h₁.le,
    mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ (i : ℝ)+b by positivity)]

lemma exp_twenty : (4000000 : ℝ) ≤ exp 20 := by
  have h : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  calc
    (4000000 : ℝ) ≤ (2.7 : ℝ)^20 := by norm_num
    _ ≤ exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) h _
    _ = exp 20 := by rw [← exp_nat_mul]; norm_num

end Scale

section Ratios
open Real

lemma far_ratio {n b i t : ℕ} (hn : 1000000 ≤ n) (hb : b ≤ 1)
    (hi : 0 < i) (his : 50*i ≤ 9*n.sqrt) (hit : 6*i ≤ 5*t) (ht : t < n) :
    ((((t : ℝ)+1)/t)^n * (((t : ℝ)+b) / ((n : ℝ)+1-t-b))) * (n : ℝ)^3 ≤ (((i : ℝ)+1)/i)^n * (((i : ℝ)+b) / ((n : ℝ)+1-i-b)) := by
  have ⟨hp,hu,_⟩ := scale_interval hb hi (show i < n by omega)
  have h := (scale_interval hb (by omega : 0 < t) ht).2.2
  have e := far_base_gap hn hi hit his
  calc
    _ ≤ ((((t : ℝ)+1)/t)^n * n) * (n : ℝ)^3 := by gcongr
    _ ≤ ((((t : ℝ)+1)/t)^n * n) * (n : ℝ)^3 * ((n : ℝ)*(((i : ℝ)+b) / ((n : ℝ)+1-i-b))) :=
      le_mul_of_one_le_right (by positivity) hu
    _ = ((((t : ℝ)+1)/t)^n * (n : ℝ)^5) * (((i : ℝ)+b) / ((n : ℝ)+1-i-b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right e hp.le

lemma separate_ratio {n b i t : ℕ} (hn : 1000000 ≤ n) (hb : b ≤ 1)
    (hi : 0 < i) (his : 50*i ≤ 9*n.sqrt) (hit : i < t) (ht : t < n) :
    (((t : ℝ)+1)/t)^n * (((t : ℝ)+b) / ((n : ℝ)+1-t-b)) ≤ 0.000001 * ((((i : ℝ)+1)/i)^n * (((i : ℝ)+b) / ((n : ℝ)+1-i-b))) := by
  have hp := (scale_interval hb hi (hit.trans ht)).1
  rcases le_or_gt t (2*i) with h | h
  · have h1 := scale_near hn hb hi his h
    have h2 := near_base_gap hn hi hit his
    have h3 := mul_le_mul_of_nonneg_left exp_twenty
      (show 0 ≤ (((t : ℝ)+1)/t)^n by positivity)
    have h4 : 4*(((t : ℝ)+1)/t)^n ≤ 0.000001*(((i : ℝ)+1)/i)^n := by linarith
    apply (mul_le_mul_of_nonneg_left h1 (show 0 ≤ (((t : ℝ)+1)/t)^n by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_right h4 hp.le]
  · have hf := far_ratio hn hb hi his (by omega : 6*i ≤ 5*t) ht
    have hn' : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (1000000 : ℝ) ≤ (n : ℝ)^3 := by
      exact hn'.trans (le_self_pow₀ (by linarith) (by decide))
    have htp := (scale_interval hb (by omega : 0 < t) ht).1
    have h2 : 0 ≤ (((t : ℝ)+1)/t)^n * (((t : ℝ)+b) / ((n : ℝ)+1-t-b)) := mul_nonneg (by positivity) htp.le
    linarith only [hf, mul_le_mul_of_nonneg_left h1 h2]

lemma ratio_big {n b i : ℕ} (hn : 1000000 ≤ n) (hb : b ≤ 1)
    (hi : 0 < i) (his : 50*i ≤ 9*n.sqrt) :
    100*(n : ℝ)^2 < (((i : ℝ)+1)/i)^n * (((i : ℝ)+b) / ((n : ℝ)+1-i-b)) := by
  have h := (sqrt_large hn).2
  obtain ⟨ha,hp,_⟩ := scale_interval hb hi (by omega : i < n)
  have hn' : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have h' : (100 : ℝ) < (n : ℝ)^2 := by nlinarith
  calc
    100*(n : ℝ)^2 < (n : ℝ)^2 * (n : ℝ)^2 :=
      mul_lt_mul_of_pos_right h' (by nlinarith)
    _ ≤ (n : ℝ)^2 * (n : ℝ)^2 * ((n : ℝ)*(((i : ℝ)+b) / ((n : ℝ)+1-i-b))) :=
      le_mul_of_one_le_right (by positivity) hp
    _ = (n : ℝ)^5 * (((i : ℝ)+b) / ((n : ℝ)+1-i-b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (base_lower hn hi his) ha.le

lemma ratio_pair {n i : ℕ} (hn : 1000000 ≤ n) (hi : 2 ≤ i)
    (his : 50*i ≤ 9*n.sqrt) :
    let r := (((i : ℝ)+1)/i)^n * (((i : ℝ)+(0:ℕ)) / ((n : ℝ)+1-i-(0:ℕ)))
    let u := (((i : ℝ)+1)/i)^n * (((i : ℝ)+(1:ℕ)) / ((n : ℝ)+1-i-(1:ℕ)))
    r ≤ u ∧ u ≤ 1.51*r := by
  have hs := (sqrt_large hn).2
  have h1 : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (200 : ℝ)+i ≤ n := by exact_mod_cast (by omega : 200+i ≤ n)
  have h3 : (0 : ℝ) < (n:ℝ)+1-i-1 := by linarith
  have h4 : (0 : ℝ) < (n:ℝ)+1-i := by linarith
  have hb : 0 ≤ (((i : ℝ)+1)/i)^n := by positivity
  dsimp only
  rw [Nat.cast_zero, Nat.cast_one, add_zero, sub_zero]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hb
    rw [div_le_div_iff₀ h4 h3]
    nlinarith
  · rw [mul_left_comm (1.51:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hb
    rw [← mul_div_assoc, div_le_div_iff₀ h3 h4]
    have hu := mul_le_mul (by linarith : (i:ℝ)+1 ≤ 1.5*i)
      (by linarith : (n:ℝ)+1-i ≤ 1.005*(n+1-i-1 : ℝ)) h4.le (by positivity)
    linarith [mul_pos (by linarith : (0:ℝ) < i) h3]

lemma pref_small {n b i : ℕ} (hn : 1000000 ≤ n) (hb : b ≤ 1)
    (his : 50*i ≤ 9*n.sqrt) :
    ((i : ℝ)+b) / ((n : ℝ)+1-i-b) ≤ 1 := by
  have hs := (sqrt_large hn).2
  have hd : (2 : ℝ)*((i:ℝ)+b) ≤ n := by exact_mod_cast (by omega : 2*(i+b) ≤ n)
  rw [div_le_iff₀ (by linarith [(show (0:ℝ) ≤ n by positivity)] : (0:ℝ) < n+1-i-b)]
  linarith

lemma second_scale {n b : ℕ} (hn : 1000000 ≤ n) (hb : b ≤ 1) :
    (((2 : ℝ)+1)/2)^n * (((2 : ℝ)+b) / ((n : ℝ)+1-2-b)) ≤ exp (0.406*n) := by
  apply le_trans (mul_le_of_le_one_right (by positivity)
    (pref_small (i := 2) hn hb (by have := (sqrt_large hn).1; omega)))
  norm_num
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow,
    Real.log_div (by norm_num) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right
    (show log 3 - log 2 ≤ 0.406 by linarith [log_three_lt_d9,log_two_gt_d9])
    (show (0 : ℝ) ≤ n by positivity)]

lemma last_scale {n b k i : ℕ} (hn : 1000000 ≤ n) (hb : b ≤ 1)
    (hk : 0 < k) (hi : 5*k ≤ 2*i) (his : 50*i ≤ 9*n.sqrt) :
    (((i : ℝ)+1)/i)^n * (((i : ℝ)+b) / ((n : ℝ)+1-i-b)) ≤ exp (0.4*n/k) := by
  apply le_trans (mul_le_of_le_one_right (by positivity) (pref_small hn hb his))
  have hi' : (5:ℝ)*k ≤ 2*(i:ℝ) := by exact_mod_cast hi
  have hip : (0:ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have hkp : (0:ℝ) < k := by positivity
  rw [← log_le_iff_le_exp (by positivity), log_pow]
  have hl := log_le_sub_one_of_pos (by positivity : (0:ℝ) < ((i:ℝ)+1)/i)
  have h : ((i:ℝ)+1)/i - 1 ≤ 0.4/k := by field_simp; linarith
  apply (mul_le_mul_of_nonneg_left (hl.trans h) (by positivity : (0:ℝ) ≤ n)).trans
  exact le_of_eq (by ring)

end Ratios

lemma ratio_step {n b i : ℕ} (hb : b ≤ 1) (hi : i+1 < n) :
    (((i : ℝ)+1+1)^n * ↑(i+1+b).factorial * ↑(n-(i+1)-b).factorial) =
      ((((i : ℝ)+1+1)/(i+1))^n * (((i : ℝ)+1+b)/(n+1-(i+1)-b))) *
        (((i : ℝ)+1)^n * ↑(i+b).factorial * ↑(n-i-b).factorial) := by
  have hx : i+1+b ≤ n := by omega
  have hp : (0:ℝ) < (n:ℝ)+1-(i+1)-b := by
    have h : (i:ℝ)+1+b ≤ n := by exact_mod_cast hx
    linarith
  rw [show i+1+b=i+b+1 by omega, Nat.factorial_succ (i+b),
    show n-i-b=n-(i+1)-b+1 by omega, Nat.factorial_succ (n-(i+1)-b)]
  push_cast [Nat.cast_sub (show b ≤ n-(i+1) by omega), Nat.cast_sub (show i+1 ≤ n by omega)]
  rw [show (n:ℝ)-(i+1)-b+1 = (n:ℝ)+1-(i+1)-b by ring, div_pow]
  field_simp
  ring

set_option maxHeartbeats 1100000 in
lemma eulerian_localization {n b s : ℕ} (hn : 1000000 ≤ n) (hb : b ≤ 1)
    (hs : 50*s ≤ 9*n.sqrt)
    (P : ℝ[X]) (σ R : ℕ → ℝ)
    (hsign : ∀ i, |σ i| = 1) (hsucc : ∀ i, σ (i+1) = -σ i)
    (hcoeff : ∀ i, i < n →
      σ i * P.coeff i = (eulerian n i : ℝ) * ↑(i+b).factorial * ↑(n-i-b).factorial)
    (hzero : ∀ i, n ≤ i → P.coeff i = 0)
    (hR : ∀ i : ℕ, R i = (((i : ℝ)+1)/i)^n * (((i : ℝ)+b) / ((n : ℝ)+1-i-b))) :
    ∃ A : ℕ → Multiset ℂ,
      A 0 = (P.map Complex.ofRealHom).roots.map (fun z => z⁻¹) ∧
      ∀ j, j < s →
        (∀ z ∈ A j, ‖z‖ ≤ 4 * R (j+1)) ∧
        ∃ a : ℝ, 0.99 * R (j+1) ≤ a ∧ a ≤ 1.01 * R (j+1) ∧
          A j = (a : ℂ) ::ₘ A (j+1) := by
  let E := fun i : ℕ => if i < n then (((i : ℝ)+1)^n * ↑(i+b).factorial * ↑(n-i-b).factorial) else (0 : ℝ)
  have hn' := (sqrt_large hn).2
  have hsn : s < n := by omega
  have hE (i : ℕ) : 0 ≤ E i := by unfold E; split <;> positivity
  have he (i : ℕ) (hi : i < s) : 0 < E i := by
    unfold E
    rw [if_pos (by omega)]
    positivity
  have hr (j : ℕ) (hj : j < s) : 0 < R (j+1) := by
    rw [hR]
    exact mul_pos (by positivity) (scale_interval hb (by omega : 0 < j+1) (by omega : j+1 < n)).1
  have hc (i : ℕ) : |P.coeff i| ≤ E i := by
    unfold E
    by_cases hi : i < n
    · rw [if_pos hi, show |P.coeff i| = |σ i * P.coeff i| by rw [abs_mul, hsign, one_mul], hcoeff i hi,
        abs_of_nonneg (by positivity)]
      gcongr
      exact_mod_cast (eulerian_bounds hi).1
    · simp [hi, hzero i (by omega)]
  have hv (i : ℕ) (hi : i ≤ s) : |σ i*P.coeff i - E i| ≤ 0.00001*E i := by
    have ht : i < n := by omega
    have hh := eulerian_relative hn (by omega : 50*i ≤ 9*n.sqrt)
    have h1 := mul_le_mul_of_nonneg_right hh.1
      (by positivity : (0:ℝ) ≤ ↑(i+b).factorial * ↑(n-i-b).factorial)
    have h2 := mul_le_mul_of_nonneg_right hh.2
      (by positivity : (0:ℝ) ≤ ↑(i+b).factorial * ↑(n-i-b).factorial)
    rw [hcoeff i ht]
    unfold E
    rw [if_pos ht, abs_le]
    constructor <;> linarith
  have step (i : ℕ) (hi : i+1 < n) : E (i+1) = R (i+1) * E i := by
    unfold E
    rw [if_pos hi, if_pos (by omega), hR, Nat.cast_add, Nat.cast_one]
    exact ratio_step hb hi
  have htail (j : ℕ) (hj : j < s) (i : ℕ) :
      E (j+i+2) ≤ 0.000001 * R (j+1) * E (j+i+1) := by
    by_cases h : j+i+2 < n
    · rw [show j+i+2=j+i+1+1 by omega, step _ h, hR, hR]
      exact mul_le_mul_of_nonneg_right (separate_ratio hn hb (by omega) (by omega)
        (by omega) h) (hE _)
    · have hz : E (j+i+2) = 0 := by simp [E, h]
      rw [hz]
      exact mul_nonneg (mul_nonneg (by norm_num) (hr j hj).le) (hE _)
  apply large_reciprocals P E R σ s hE he hr hsign hsucc hc hv
    (fun i hi => step i (by omega)) htail
  intro j m hj hm
  rw [hR, hR]
  exact separate_ratio hn hb (by omega) (by omega) (by omega) (by omega)

-- VI. Use each end of the row to control sums of roots of both factors.

section Reciprocal

lemma inverse_reverse (P : ℂ[X]) (h0 : P.eval 0 ≠ 0) :
    P.reverse.roots.map (fun z => z⁻¹) = P.roots := by
  have h1 : (1 : ℂ[X]).reverse = 1 := by simpa using reverse_C (1 : ℂ)
  have hs := IsAlgClosed.splits P
  induction hs using Submonoid.closure_induction with
  | mem p hp =>
    obtain (⟨r,rfl⟩ | ⟨a,rfl⟩) := hp
    · simp
    · have ha : a ≠ 0 := by simpa using h0
      have hx : (X : ℂ[X]).reverse = 1 := by simpa [h1] using reverse_mul_X (1 : ℂ[X])
      have he : (X + C a).reverse = C a * (X+C a⁻¹) := by
        rw [reverse_add_C, hx, natDegree_X, pow_one, mul_add, ← map_mul,
          mul_inv_cancel₀ ha, C_1, add_comm]
      rw [he, roots_C_mul _ ha]
      simp
  | one => simp [h1]
  | mul x y _ _ hx hy =>
    have hne : x*y ≠ 0 := by intro h; simp [h] at h0
    have hn' : x.reverse*y.reverse ≠ 0 := by
      rwa [← reverse_mul_of_domain, Ne, reverse_eq_zero]
    rw [eval_mul] at h0
    rw [reverse_mul_of_domain, roots_mul hn', Multiset.map_add,
      hx (left_ne_zero_of_mul h0), hy (right_ne_zero_of_mul h0), roots_mul hne]

lemma reverse_map_real (S : ℤ[X]) :
    ((S.reverse.map (Int.castRingHom ℝ)).map Complex.ofRealHom) =
      (S.map (Int.castRingHom ℂ)).reverse := by
  have hφ : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := by ext; simp
  rw [map_map, hφ, reverse, reverse, natDegree_map_eq_of_injective
    (show Function.Injective (Int.castRingHom ℂ) from fun _ _ h => Int.cast_injective h),
    reflect_map]

lemma inverse_trace (P : ℂ[X]) (h0 : P.eval 0 ≠ 0) :
    P.coeff 1 = -(P.eval 0) * (P.roots.map (fun z => z⁻¹)).sum := by
  have he := (IsAlgClosed.splits P).eval_derivative_eq_eval_mul_sum h0
  have hn : (P.roots.map (fun z => 1 / (0 - z))).sum =
      -(P.roots.map (fun z => z⁻¹)).sum := by
    rw [← Multiset.sum_map_neg', Multiset.map_map]
    simp [one_div]
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, zero_add, Nat.cast_zero, zero_add,
    mul_one, hn, mul_neg, ← neg_mul] at he
  exact he

lemma inverse_product (P : ℂ[X]) (h0 : P.eval 0 ≠ 0) :
    P.eval 1 = P.eval 0 * ((P.roots.map (fun z => z⁻¹)).map (fun z => 1-z)).prod := by
  have hf := IsAlgClosed.splits P
  rw [hf.eval_eq_prod_roots 0, hf.eval_eq_prod_roots 1,
    mul_assoc, Multiset.map_map, ← Multiset.prod_map_mul]
  congr 1
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro z hz
  have hz' : z ≠ 0 := by
    intro he
    rw [he] at hz
    exact h0 (isRoot_of_mem_roots hz)
  simp only [Function.comp_apply]
  field_simp
  ring

end Reciprocal

section BothEnds

lemma int_eval_cast (T : ℤ[X]) (x : ℤ) :
    (T.map (Int.castRingHom ℂ)).eval (x : ℂ) = ↑(T.eval x) := by
  exact eval_map_apply (Int.castRingHom ℂ) x

lemma int_eval_zero (T : ℤ[X]) :
    (T.map (Int.castRingHom ℂ)).eval 0 = ↑(T.eval 0) := by
  simp

lemma int_eval_one (T : ℤ[X]) :
    (T.map (Int.castRingHom ℂ)).eval 1 = ↑(T.eval 1) := by
  simp

lemma row_at {n i j : ℕ} {S : ℤ[X]} (hs : S = (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i)))
    (h : i+j+1 = n) :
    S.coeff j = (-1 : ℤ)^i * eulerian n i * i.factorial * (n-i).factorial := by
  rw [hs]
  exact coeff_index (fun r => (-1 : ℤ)^r * eulerian n r * r.factorial * (n-r).factorial) h

lemma sign_square (i : ℕ) : (-1 : ℝ)^i * (-1 : ℝ)^i = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

lemma direct_end {n s : ℕ} (hn : 1000000 ≤ n) (hs : 50*s ≤ 9*n.sqrt)
    {S : ℤ[X]} (he : S = (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i))) (R : ℕ → ℝ)
    (hr : ∀ i : ℕ, R i = (((i : ℝ)+1)/i)^n * (((i : ℝ)+(0:ℕ)) / ((n : ℝ)+1-i-(0:ℕ)))) :
    ∃ A : ℕ → Multiset ℂ, A 0 = (S.map (Int.castRingHom ℂ)).roots ∧
      ∀ j, j < s →
        (∀ z ∈ A j, ‖z‖ ≤ 4 * R (j+1)) ∧
        ∃ a : ℝ, 0.99 * R (j+1) ≤ a ∧ a ≤ 1.01 * R (j+1) ∧
          A j = (a : ℂ) ::ₘ A (j+1) := by
  obtain ⟨hd,_,h0⟩ := row_data (by omega) he
  have hz : (S.map (Int.castRingHom ℂ)).eval 0 ≠ 0 := by
    rw [int_eval_zero, h0]
    exact_mod_cast (mul_ne_zero (pow_ne_zero (n-1) (neg_ne_zero.mpr one_ne_zero))
      (by exact_mod_cast Nat.factorial_ne_zero (n-1) : ((n-1).factorial : ℤ) ≠ 0))
  have hc (i : ℕ) (hi : i < n) :
      (-1 : ℝ)^i * (S.reverse.map (Int.castRingHom ℝ)).coeff i =
        (eulerian n i : ℝ) * ↑(i+0).factorial * ↑(n-i-0).factorial := by
    rw [coeff_map, coeff_reverse, hd, revAt_le (by omega), row_at he (i:=i) (by omega)]
    simp only [Int.coe_castRingHom, Nat.add_zero, Nat.sub_zero]
    push_cast
    simp only [← mul_assoc, sign_square, one_mul]
  have hzero (i : ℕ) (hi : n ≤ i) :
      (S.reverse.map (Int.castRingHom ℝ)).coeff i = 0 := by
    exact coeff_eq_zero_of_natDegree_lt ((natDegree_map_le.trans
      S.reverse_natDegree_le).trans_lt (by omega))
  have h := eulerian_localization hn (by decide : 0 ≤ 1) hs
    (S.reverse.map (Int.castRingHom ℝ)) (fun i => (-1 : ℝ)^i) R
    (fun i => by simp [abs_pow]) (fun i => by simp [pow_succ]) hc hzero hr
  rwa [reverse_map_real, inverse_reverse _ hz] at h

lemma inverse_end {n s : ℕ} (hn : 1000000 ≤ n) (hs : 50*s ≤ 9*n.sqrt)
    {S : ℤ[X]} (he : S = (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i))) (R : ℕ → ℝ)
    (hr : ∀ i : ℕ, R i = (((i : ℝ)+1)/i)^n * (((i : ℝ)+(1:ℕ)) / ((n : ℝ)+1-i-(1:ℕ)))) :
    ∃ A : ℕ → Multiset ℂ,
      A 0 = (S.map (Int.castRingHom ℂ)).roots.map (fun z => z⁻¹) ∧
      ∀ j, j < s →
        (∀ z ∈ A j, ‖z‖ ≤ 4 * R (j+1)) ∧
        ∃ a : ℝ, 0.99 * R (j+1) ≤ a ∧ a ≤ 1.01 * R (j+1) ∧
          A j = (a : ℂ) ::ₘ A (j+1) := by
  have hd := (row_data (by omega) he).1
  have hc (i : ℕ) (hi : i < n) :
      ((-1 : ℝ)^i * (-1 : ℝ)^(n-1)) * (S.map (Int.castRingHom ℝ)).coeff i =
        (eulerian n i : ℝ) * ↑(i+1).factorial * ↑(n-i-1).factorial := by
    have hsign : (-1 : ℝ)^i * (-1 : ℝ)^(n-1) = (-1 : ℝ)^(n-1-i) := by
      rw [← pow_add, show i+(n-1)=n-1-i+(i+i) by omega, pow_add, pow_add, sign_square, mul_one]
    rw [hsign, coeff_map, row_at he (i:=n-1-i) (by omega),
      row_reflection (i:=n-1-i) (j:=i) (by omega : n-1-i+i+1=n), show n-(n-1-i)=i+1 by omega,
      show n-i-1=n-1-i by omega]
    simp only [Int.coe_castRingHom]
    push_cast
    simp only [← mul_assoc, sign_square, one_mul]
    ring
  have hzero (i : ℕ) (hi : n ≤ i) : (S.map (Int.castRingHom ℝ)).coeff i = 0 := by
    exact coeff_eq_zero_of_natDegree_lt (natDegree_map_le.trans_lt (by omega))
  have h := eulerian_localization hn (by decide : 1 ≤ 1) hs
    (S.map (Int.castRingHom ℝ)) (fun i => (-1 : ℝ)^i * (-1 : ℝ)^(n-1)) R
    (fun i => by simp [abs_pow, abs_mul]) (fun i => by simp [pow_succ]) hc hzero hr
  have hφ : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := by ext; simp
  rwa [map_map, hφ] at h

end BothEnds

section Tails

lemma sub_head {z : ℂ} {B A : Multiset ℂ} (h : B ≤ z ::ₘ A) :
    B ≤ A ∨ ∃ D : Multiset ℂ, B = z ::ₘ D ∧ D ≤ A := by
  by_cases hz : z ∈ B
  · obtain ⟨D, rfl⟩ := Multiset.exists_cons_of_mem hz
    exact .inr ⟨D, rfl, (Multiset.cons_le_cons_iff z).mp h⟩
  · exact .inl ((Multiset.le_cons_of_notMem hz).mp h)

lemma simple_total {B : Multiset ℂ} {t : ℝ} (h : ∀ z ∈ B, ‖z‖ ≤ t) :
    ‖B.sum‖ ≤ B.card * t := by
  apply (norm_multiset_sum_le B).trans
  have h' := Multiset.sum_le_card_nsmul (B.map (fun z => ‖z‖)) t (by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hu
    exact h z hz)
  rwa [Multiset.card_map, nsmul_eq_mul] at h'

lemma root_count {A : ℕ → Multiset ℂ} {R : ℕ → ℝ} {s : ℕ}
    (h : ∀ j, j < s →
        (∀ z ∈ A j, ‖z‖ ≤ 4 * R (j+1)) ∧
        ∃ a : ℝ, 0.99 * R (j+1) ≤ a ∧ a ≤ 1.01 * R (j+1) ∧
          A j = (a : ℂ) ::ₘ A (j+1)) {i : ℕ} (hi : i ≤ s) :
    (A i).card + i = (A 0).card := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨a,_,_,he⟩ := (h i hi).2
    have hc := ih (by omega)
    rw [he, Multiset.card_cons] at hc
    omega

lemma tail_estimate {A : ℕ → Multiset ℂ} {R : ℕ → ℝ} {s n : ℕ}
    (h : ∀ j, j < s →
        (∀ z ∈ A j, ‖z‖ ≤ 4 * R (j+1)) ∧
        ∃ a : ℝ, 0.99 * R (j+1) ≤ a ∧ a ≤ 1.01 * R (j+1) ∧
          A j = (a : ℂ) ::ₘ A (j+1))
    (hc : (A 0).card ≤ n) (hp : ∀ i, 0 < i → i ≤ s → 0 < R i)
    (hs : ∀ i, 0 < i → i < s → R (i+1) ≤ 0.000001 * R i)
    {j : ℕ} (hj : j < s) {B : Multiset ℂ} (hb : B ≤ A j) :
    ‖B.sum‖ ≤ 2 * R (j+1) + 4 * n * R s := by
  suffices ∀ d i : ℕ, i+d+1=s → ∀ D : Multiset ℂ, D ≤ A i →
      ‖D.sum‖ ≤ 2 * R (i+1) + 4 * n * R s from this (s-j-1) j (by omega) B hb
  intro d
  induction d with
  | zero =>
    intro i hi D hd
    have he : i+1 = s := by omega
    have hr := hp s (by omega) le_rfl
    have hd' : (D.card : ℝ) ≤ n := by
      exact_mod_cast (Multiset.card_le_card hd).trans
        ((Nat.le_add_right _ i).trans ((root_count h (show i ≤ s by omega)).le.trans hc))
    apply (simple_total (t := 4 * R (i+1)) (fun z hz =>
      (h i (by omega)).1 z (Multiset.subset_of_le hd hz))).trans
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right hd' hr.le]
  | succ d ih =>
    intro i hi D hd
    obtain ⟨a,ha,ha',he⟩ := (h i (by omega)).2
    rw [he] at hd
    have hr := hp (i+1) (by omega) (by omega)
    have hu := hs (i+1) (by omega) (by omega)
    rcases sub_head hd with hd | ⟨T,rfl,ht⟩
    · linarith [ih (i+1) (by omega) D hd]
    · rw [Multiset.sum_cons]
      apply (norm_add_le _ _).trans
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < a)]
      linarith [ih (i+1) (by omega) T ht]

lemma tail_small
    {n b k : ℕ} (hn : 1000000 ≤ n) (hb : b ≤ 1) (hk : 50*k ≤ 3*n.sqrt)
    {A : ℕ → Multiset ℂ} {R : ℕ → ℝ}
    (hr : ∀ i : ℕ, R i = (((i : ℝ)+1)/i)^n * (((i : ℝ)+b) / ((n : ℝ)+1-i-b)))
    (h : ∀ j, j < 3*k →
        (∀ z ∈ A j, ‖z‖ ≤ 4 * R (j+1)) ∧
        ∃ a : ℝ, 0.99 * R (j+1) ≤ a ∧ a ≤ 1.01 * R (j+1) ∧
          A j = (a : ℂ) ::ₘ A (j+1))
    (hc : (A 0).card ≤ n)
    {i : ℕ} (hi : 0 < i) (hi' : 2*i ≤ 5*k)
    {B : Multiset ℂ} (hB : B ≤ A i) :
    |B.sum.re| ≤ 0.001 * R i := by
  have hs := (sqrt_large hn).2
  have hp (j : ℕ) (hj : 0 < j) (hj' : j ≤ 3*k) : 0 < R j := by
    rw [hr]
    exact lt_of_le_of_lt (by positivity) (ratio_big hn hb hj (by omega))
  have hsep (j : ℕ) (hj : 0 < j) (hj' : j < 3*k) : R (j+1) ≤ 0.000001 * R j := by
    rw [hr, hr]
    exact separate_ratio hn hb hj (by omega) (by omega) (by omega)
  have ht : R (3*k) * (n:ℝ)^3 ≤ R i := by
    rw [hr, hr]
    exact far_ratio hn hb hi (by omega) (by omega) (by omega)
  have hn' : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : 4 * (n:ℝ) ≤ 0.0001 * (n:ℝ)^3 := by
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ n)
      (by nlinarith : (0:ℝ) ≤ (n:ℝ)^2-40000)]
  apply (Complex.abs_re_le_norm _).trans
  apply (tail_estimate h hc hp hsep (by omega) hB).trans
  linarith [hsep i hi (by omega), hp i hi (by omega),
    mul_le_mul_of_nonneg_left hh (hp (3*k) (by omega) le_rfl).le]

lemma trace_class
    {n b k : ℕ} (hn : 1000000 ≤ n) (hb : b ≤ 1) (hk : 50*k ≤ 3*n.sqrt)
    {A : ℕ → Multiset ℂ} {R : ℕ → ℝ}
    (hr : ∀ i : ℕ, R i = (((i : ℝ)+1)/i)^n * (((i : ℝ)+b) / ((n : ℝ)+1-i-b)))
    (h : ∀ j, j < 3*k →
        (∀ z ∈ A j, ‖z‖ ≤ 4 * R (j+1)) ∧
        ∃ a : ℝ, 0.99 * R (j+1) ≤ a ∧ a ≤ 1.01 * R (j+1) ∧
          A j = (a : ℂ) ::ₘ A (j+1))
    (hc : (A 0).card ≤ n)
    {j : ℕ} (hj : 2*(j+1) ≤ 5*k)
    {B : Multiset ℂ} (hB : B ≤ A j) :
    (B ≤ A (j+1) ∧ -(0.001 * R (j+1)) ≤ B.sum.re ∧ B.sum.re ≤ 0.001 * R (j+1)) ∨
      (0.98 * R (j+1) ≤ B.sum.re ∧ B.sum.re ≤ 1.02 * R (j+1)) := by
  obtain ⟨a,ha,ha',he⟩ := (h j (by omega)).2
  rw [he] at hB
  rcases sub_head hB with hd | ⟨T,rfl,ht⟩
  · exact .inl ⟨hd, abs_le.mp (tail_small hn hb hk hr h hc (by omega) hj hd)⟩
  · have ⟨hl,hu⟩ := abs_le.mp (tail_small hn hb hk hr h hc (by omega) hj ht)
    right
    rw [Multiset.sum_cons, Complex.add_re, Complex.ofReal_re]
    constructor <;> linarith

end Tails

section Force
open Real

lemma tiny_multiple {n : ℕ} {L P y : ℤ} {x : ℂ}
    (hn : 1000000 ≤ n) (hp : exp (0.46*n) < (P : ℝ))
    (hl : |(L : ℝ)| ≤ exp (0.015*n)) (hl' : L ≠ 0)
    (he : (y : ℂ) = L * x) (hd : P ∣ y)
    (hx : ‖x‖ ≤ 20*(n : ℝ)^2*exp (0.406*n)) : x = 0 := by
  by_contra h
  have hne : y ≠ 0 := by
    intro hy
    rw [hy, Int.cast_zero] at he
    exact mul_ne_zero (Int.cast_ne_zero.mpr hl') h he.symm
  have hh := size_of_dvd hne hd
  rw [← Complex.norm_intCast, he, norm_mul, Complex.norm_intCast] at hh
  apply (not_lt_of_ge (hh.trans (mul_le_mul hl hx (norm_nonneg _) (exp_pos _).le)))
  calc
    _ = 20*(n : ℝ)^2*exp (0.421*n) := by
      rw [show (0.421:ℝ)*n=0.015*n+0.406*n by ring, exp_add]
      ring
    _ < _ := (huge_window hn).trans hp

lemma factor_product {n k : ℕ} (hn : 1000000 ≤ n) (hk : 50*k ≤ 3*n.sqrt)
    (hk' : 0 < k) :
    exp (0.015*n) * (5 * exp (0.4*n/k))^k < exp (0.46*n) := by
  have hp : (0:ℝ) < k := by positivity
  have hu : 4*((n.sqrt : ℝ)) ≤ 0.004*n := by linarith [(large_real hn).2.2]
  have hk1 : (k : ℝ) ≤ n.sqrt := by exact_mod_cast (by omega : k ≤ n.sqrt)
  have he : 5 ≤ exp 4 := by linarith [Real.add_one_le_exp 4]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right he (exp_pos (0.4*n/k)).le) k) (exp_pos _).le)
  rw [← exp_add, ← exp_nat_mul, ← exp_add, exp_lt_exp,
    mul_add (k : ℝ), mul_div_cancel₀ _ hp.ne']
  linarith

lemma product_bound {B : Multiset ℂ} {u : ℝ} (hu : 1 ≤ u)
    (h : ∀ z ∈ B, ‖z‖ ≤ 4*u) :
    ‖(B.map (fun z => 1-z)).prod‖ ≤ (5*u)^B.card := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons z B ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    have hh : ‖(1:ℂ)-z‖ ≤ 5*u := by
      have := norm_sub_le (1:ℂ) z
      rw [norm_one] at this
      linarith [h z (by simp)]
    exact mul_le_mul hh (ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)))
      (norm_nonneg _) (by linarith)

lemma second_bound
    {n b k : ℕ} (hn : 1000000 ≤ n) (hb : b ≤ 1) (_hk : 50*k ≤ 3*n.sqrt)
    {A : ℕ → Multiset ℂ} {R : ℕ → ℝ}
    (hr : ∀ i : ℕ, R i = (((i : ℝ)+1)/i)^n * (((i : ℝ)+b) / ((n : ℝ)+1-i-b)))
    (h : ∀ j, j < 3*k →
        (∀ z ∈ A j, ‖z‖ ≤ 4 * R (j+1)) ∧
        ∃ a : ℝ, 0.99 * R (j+1) ≤ a ∧ a ≤ 1.01 * R (j+1) ∧
          A j = (a : ℂ) ::ₘ A (j+1))
    (hc : (A 0).card ≤ n)
    {B : Multiset ℂ} (hB : B ≤ A 1) (hk' : 0 < k) :
    ‖B.sum‖ ≤ 4*n*exp (0.406*n) := by
  have hr2 : R 2 ≤ exp (0.406*n) := by
    rw [hr]; simpa only [Nat.cast_ofNat] using second_scale hn hb
  have hcard : (B.card : ℝ) ≤ n := by
    have := root_count h (i:=1) (by omega)
    have := Multiset.card_le_card hB
    exact_mod_cast (by omega : B.card ≤ n)
  apply le_trans (simple_total (t := 4 * exp (0.406*n)) (fun z hz =>
    ((h 1 (by omega)).1 z (Multiset.subset_of_le hB hz)).trans
      (mul_le_mul_of_nonneg_left hr2 (by norm_num))))
  nlinarith [mul_le_mul_of_nonneg_right hcard (exp_pos (0.406*n)).le]

lemma force_sum
    {n b k : ℕ} (hn : 1000000 ≤ n) (hb : b ≤ 1) (hk : 50*k ≤ 3*n.sqrt)
    {A : ℕ → Multiset ℂ} {R : ℕ → ℝ}
    (hr : ∀ i : ℕ, R i = (((i : ℝ)+1)/i)^n * (((i : ℝ)+b) / ((n : ℝ)+1-i-b)))
    (h : ∀ j, j < 3*k →
        (∀ z ∈ A j, ‖z‖ ≤ 4 * R (j+1)) ∧
        ∃ a : ℝ, 0.99 * R (j+1) ≤ a ∧ a ≤ 1.01 * R (j+1) ∧
          A j = (a : ℂ) ::ₘ A (j+1))
    (hc : (A 0).card ≤ n)
    {B : Multiset ℂ} (hB : B ≤ A 1) (hk' : 0 < k)
    {L P y : ℤ} (hp : exp (0.46*n) < (P : ℝ))
    (hl : |(L : ℝ)| ≤ exp (0.015*n)) (hl' : L ≠ 0)
    (he : (y : ℂ) = L * (k - B.sum)) (hd : P ∣ y) :
    B.sum = k := by
  have hn' : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : (k : ℝ) ≤ n := by
    have := (sqrt_large hn).2
    exact_mod_cast (by omega : k ≤ n)
  have ht := second_bound hn hb hk hr h hc hB hk'
  apply Eq.symm
  apply sub_eq_zero.mp
  apply tiny_multiple hn hp hl hl' he hd
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_natCast]
  have he1 : (1 : ℝ) ≤ exp (0.406*n) := one_le_exp_iff.mpr (by positivity)
  have he2 : (n : ℝ) ≤ n * exp (0.406*n) := le_mul_of_one_le_right (by positivity) he1
  have he3 : 5*(n : ℝ) ≤ 20*(n:ℝ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right he3 (exp_pos (0.406*n)).le]

lemma force_head
    {n b k : ℕ} (hn : 1000000 ≤ n) (hb : b ≤ 1) (hk : 50*k ≤ 3*n.sqrt)
    {A : ℕ → Multiset ℂ} {R : ℕ → ℝ}
    (hr : ∀ i : ℕ, R i = (((i : ℝ)+1)/i)^n * (((i : ℝ)+b) / ((n : ℝ)+1-i-b)))
    (h : ∀ j, j < 3*k →
        (∀ z ∈ A j, ‖z‖ ≤ 4 * R (j+1)) ∧
        ∃ a : ℝ, 0.99 * R (j+1) ≤ a ∧ a ≤ 1.01 * R (j+1) ∧
          A j = (a : ℂ) ::ₘ A (j+1))
    (hc : (A 0).card ≤ n)
    {B D : Multiset ℂ} (hBD : A 0 = B+D) (hk' : 0 < k) (hcard : B.card = k)
    {L P y : ℤ} (hp : exp (0.46*n) < (P : ℝ))
    (hl : |(L : ℝ)| ≤ exp (0.015*n)) (hl' : L ≠ 0)
    (he : (y : ℂ) = L * (k - B.sum)) (hd : P ∣ y)
    {V : ℤ} (hv : V ≠ 0) (hpv : P ∣ V)
    (heval : (V : ℂ) = L * (B.map (fun z => 1-z)).prod) :
    D ≤ A 1 := by
  have hB : B ≤ A 0 := hBD.symm ▸ Multiset.le_add_right B D
  have hnot : ¬ B ≤ A 1 := by
    intro h1
    have ht := force_sum hn hb hk hr h hc h1 hk' hp hl hl' he hd
    have hq (i : ℕ) (hi : 1 ≤ i) (hi' : 2*i ≤ 5*k) : B ≤ A i := by
      induction i, hi using Nat.le_induction with
      | base => exact h1
      | succ i hi ih =>
        rcases trace_class hn hb hk hr h hc hi' (ih (by omega)) with hh | hh
        · exact hh.1
        · have hr' : 100*(n : ℝ)^2 < R (i+1) := by
            rw [hr]; exact ratio_big hn hb (by omega) (by omega)
          have hw : (k : ℝ) ≤ n := by
            have := (sqrt_large hn).2
            exact_mod_cast (by omega : k ≤ n)
          have ht' := hh.1
          rw [ht, Complex.natCast_re] at ht'
          have hn' : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
          exfalso
          nlinarith
    let q := 5*k/2
    have hq' := hq q (by unfold q; omega) (by unfold q; omega)
    have hu : R (q+1) ≤ exp (0.4*n/k) := by
      rw [hr]
      exact last_scale hn hb hk' (by unfold q; omega) (by unfold q; omega)
    have hprod := product_bound (B := B)
      (one_le_exp_iff.mpr (by positivity : (0:ℝ) ≤ 0.4*n/k)) (fun z hz =>
        ((h q (by unfold q; omega)).1 z (Multiset.subset_of_le hq' hz)).trans
          (mul_le_mul_of_nonneg_left hu (by norm_num)))
    rw [hcard] at hprod
    have hm := size_of_dvd hv hpv
    rw [← Complex.norm_intCast, heval, norm_mul, Complex.norm_intCast] at hm
    exact (not_lt_of_ge (hm.trans (mul_le_mul hl hprod (norm_nonneg _) (exp_pos _).le)))
      ((factor_product hn hk hk').trans hp)
  obtain ⟨a,_,_,ha⟩ := (h 0 (by omega)).2
  rw [ha] at hB
  obtain ⟨T,rfl,ht⟩ := (sub_head hB).resolve_left hnot
  rw [ha, Multiset.cons_add] at hBD
  exact (Multiset.le_add_left D T).trans ((Multiset.cons_le_cons_iff _).mp hBD.ge)

end Force

-- VII. Cancellation at any intermediate rank is impossible.

section Dual
open Real

lemma compare_direct {n k r t x y : ℝ} (hn : 1000000 ≤ n) (hk : 0 ≤ k)
    (hr : 100*n^2 < r) (ht : t ≤ 1.51*r)
    (he : (n-1)*y - 2*n*x = (n+1)*k)
    (hx : 0.98*r ≤ x) (hy : y ≤ 1.02*t) : False := by
  have hp : 0 < r := by nlinarith
  have h1 : (n-1)*y ≤ (n-1)*(1.55*r) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : 2*n*(0.98*r) ≤ 2*n*x := mul_le_mul_of_nonneg_left hx (by linarith)
  linarith [mul_pos (by linarith : 0 < n) hp,
    mul_nonneg (by linarith : 0 ≤ n+1) hk]

lemma compare_inverse {n k r t x y : ℝ} (hn : 1000000 ≤ n) (hk : k ≤ n)
    (hr : 100*n^2 < r) (ht : r ≤ t)
    (he : (n-1)*y - 2*n*x = (n+1)*k)
    (hx : x ≤ 0.001*r) (hy : 0.98*t ≤ y) : False := by
  have hp : 0 < r := by nlinarith
  have h1 : (n-1)*(0.98*r) ≤ (n-1)*y :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 2*n)
  have h3 := mul_le_mul_of_nonneg_left hk (by linarith : 0 ≤ n+1)
  have h4 := mul_le_mul_of_nonneg_right hn hp.le
  nlinarith

lemma dual_exclusion
    {n k : ℕ} (hn : 1000000 ≤ n) (hk : 50*k ≤ 3*n.sqrt) (hk' : 0 < k)
    {A U : ℕ → Multiset ℂ} {R T : ℕ → ℝ}
    (hr : ∀ i : ℕ, R i = (((i : ℝ)+1)/i)^n * (((i : ℝ)+(0:ℕ)) / ((n : ℝ)+1-i-(0:ℕ))))
    (ht : ∀ i : ℕ, T i = (((i : ℝ)+1)/i)^n * (((i : ℝ)+(1:ℕ)) / ((n : ℝ)+1-i-(1:ℕ))))
    (ha : ∀ j, j < 3*k →
        (∀ z ∈ A j, ‖z‖ ≤ 4 * R (j+1)) ∧
        ∃ a : ℝ, 0.99 * R (j+1) ≤ a ∧ a ≤ 1.01 * R (j+1) ∧
          A j = (a : ℂ) ::ₘ A (j+1))
    (hu : ∀ j, j < 3*k →
        (∀ z ∈ U j, ‖z‖ ≤ 4 * T (j+1)) ∧
        ∃ a : ℝ, 0.99 * T (j+1) ≤ a ∧ a ≤ 1.01 * T (j+1) ∧
          U j = (a : ℂ) ::ₘ U (j+1))
    (hc : (A 0).card ≤ n) (hc' : (U 0).card ≤ n)
    {D F : Multiset ℂ} (hd : D ≤ A 1) (hf : F ≤ U 1)
    (hcard : D.card+k = (A 0).card)
    (he : ((n:ℝ)-1)*F.sum.re - 2*n*D.sum.re = ((n:ℝ)+1)*k) : False := by
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : (k:ℝ) ≤ n := by
    have := (sqrt_large hn).2
    exact_mod_cast (by omega : k ≤ n)
  have hx (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ k+1) : D ≤ A i ∧ F ≤ U i := by
    induction i, hi using Nat.le_induction with
    | base => exact ⟨hd,hf⟩
    | succ i hi ih =>
      have his : 50*(i+1) ≤ 9*n.sqrt := by omega
      have hh : 2*(i+1) ≤ 5*k := by omega
      have hb : 100*(n : ℝ)^2 < R (i+1) := by
        rw [hr]
        exact ratio_big hn (by decide : 0 ≤ 1) (by omega) his
      have ⟨hl,hl'⟩ : R (i+1) ≤ T (i+1) ∧ T (i+1) ≤ 1.51*R (i+1) := by
        rw [hr, ht]; exact ratio_pair hn (by omega) his
      have ⟨hd',hf'⟩ := ih (by omega)
      have h1 := trace_class hn (by decide : 0 ≤ 1) hk hr ha hc hh hd'
      have h2 := trace_class hn (by decide : 1 ≤ 1) hk ht hu hc' hh hf'
      rcases h1 with ⟨h,_,h'⟩ | ⟨h,_⟩
      · rcases h2 with ⟨g,_⟩ | ⟨g,_⟩
        · exact ⟨h,g⟩
        · exact (compare_inverse hn' hk1 hb hl he h' g).elim
      · have hu' : F.sum.re ≤ 1.02 * T (i+1) := by
          rcases h2 with ⟨_,_,g⟩ | ⟨_,g⟩
          · linarith [sq_nonneg (n:ℝ)]
          · exact g
        exact (compare_direct hn' (by positivity) hb hl' he h hu').elim
  have ho := Multiset.card_le_card (hx (k+1) (by omega) le_rfl).1
  have hc0 := root_count ha (i:=k+1) (by omega)
  omega

lemma weighted_small {n k : ℕ} {x y : ℂ}
    (hn : 1000000 ≤ n) (hk : k ≤ n)
    (hx : ‖x‖ ≤ 4*n*exp (0.406*n)) (hy : ‖y‖ ≤ 4*n*exp (0.406*n)) :
    ‖((n:ℂ)-1)*y - 2*n*x - ((n:ℂ)+1)*k‖ ≤ 20*(n:ℝ)^2*exp (0.406*n) := by
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have he : 1 ≤ exp (0.406*n) := one_le_exp_iff.mpr (by positivity)
  have hh : (k:ℝ) ≤ n*exp (0.406*n) :=
    hk'.trans (le_mul_of_one_le_right (by positivity) he)
  have h1 : ‖(n:ℂ)-1‖ ≤ 2*(n:ℝ) := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_natCast, norm_one]; linarith
  have h2 : ‖(n:ℂ)+1‖ ≤ 2*(n:ℝ) := by
    apply (norm_add_le _ _).trans
    rw [Complex.norm_natCast, norm_one]; linarith
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (norm_sub_le _ _) _).trans
  rw [norm_mul, norm_mul, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num, Complex.norm_natCast, norm_mul,
    Complex.norm_natCast]
  apply (add_le_add (add_le_add
      (mul_le_mul h1 hy (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*(n:ℝ))))
    (mul_le_mul h2 hh (by positivity) (by positivity))).trans
  linarith [show 0 ≤ (n:ℝ)^2*exp (0.406*n) by positivity]

lemma dual_obstruction
    {n k : ℕ} (hn : 1000000 ≤ n) (hk : 50*k ≤ 3*n.sqrt) (hk' : 0 < k)
    {A U : ℕ → Multiset ℂ} {R T : ℕ → ℝ}
    (hr : ∀ i : ℕ, R i = (((i : ℝ)+1)/i)^n * (((i : ℝ)+(0:ℕ)) / ((n : ℝ)+1-i-(0:ℕ))))
    (ht : ∀ i : ℕ, T i = (((i : ℝ)+1)/i)^n * (((i : ℝ)+(1:ℕ)) / ((n : ℝ)+1-i-(1:ℕ))))
    (ha : ∀ j, j < 3*k →
        (∀ z ∈ A j, ‖z‖ ≤ 4 * R (j+1)) ∧
        ∃ a : ℝ, 0.99 * R (j+1) ≤ a ∧ a ≤ 1.01 * R (j+1) ∧
          A j = (a : ℂ) ::ₘ A (j+1))
    (hu : ∀ j, j < 3*k →
        (∀ z ∈ U j, ‖z‖ ≤ 4 * T (j+1)) ∧
        ∃ a : ℝ, 0.99 * T (j+1) ≤ a ∧ a ≤ 1.01 * T (j+1) ∧
          U j = (a : ℂ) ::ₘ U (j+1))
    (hc : (A 0).card ≤ n) (hc' : (U 0).card ≤ n)
    {D F : Multiset ℂ} (hd : D ≤ A 1) (hf : F ≤ U 1)
    (hcard : D.card+k = (A 0).card)
    {L P y : ℤ} (hp : exp (0.46*n) < (P : ℝ))
    (hl : |(L : ℝ)| ≤ exp (0.015*n)) (hl' : L ≠ 0)
    (he : (y : ℂ) = L * (((n:ℂ)-1)*F.sum - 2*n*D.sum - ((n:ℂ)+1)*k))
    (hy : P ∣ y) : False := by
  have hx := second_bound hn (by decide : 0 ≤ 1) hk hr ha hc hd hk'
  have hz := second_bound hn (by decide : 1 ≤ 1) hk ht hu hc' hf hk'
  have ht' := tiny_multiple hn hp hl hl' he hy (weighted_small hn (by omega) hx hz)
  apply dual_exclusion hn hk hk' hr ht ha hu hc hc' hd hf hcard
  have he' := congrArg Complex.re (sub_eq_zero.mp ht')
  simpa [Complex.mul_re, Complex.mul_im] using he'

end Dual

-- VIII. The total weighted sum vanishes, forcing a contradiction.

section Traces
open Real

lemma int_roots_card (H : ℤ[X]) :
    (H.map (Int.castRingHom ℂ)).roots.card = H.natDegree := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℂ)
      from fun _ _ h => Int.cast_injective h)]

lemma int_direct_trace {H : ℤ[X]} (hd : 0 < H.natDegree) :
    (H.coeff (H.natDegree-1) : ℂ) = -(H.leadingCoeff : ℂ) * (H.map (Int.castRingHom ℂ)).roots.sum := by
  have h := (IsAlgClosed.splits (H.map (Int.castRingHom ℂ))).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  have hi : Function.Injective (Int.castRingHom ℂ) := fun _ _ e => Int.cast_injective e
  rw [nextCoeff_of_natDegree_pos (by rwa [natDegree_map_eq_of_injective hi]),
    natDegree_map_eq_of_injective hi, coeff_map, leadingCoeff_map_of_injective hi] at h
  exact h

lemma int_inverse_trace {H : ℤ[X]} (h0 : H.eval 0 ≠ 0) :
    (H.coeff 1 : ℂ) = -↑(H.eval 0) *
      ((H.map (Int.castRingHom ℂ)).roots.map (fun z => z⁻¹)).sum := by
  have h := inverse_trace (H.map (Int.castRingHom ℂ)) (by
    rw [int_eval_zero]; exact Int.cast_ne_zero.mpr h0)
  rw [coeff_map, int_eval_zero] at h
  exact h

lemma int_direct_prod (H : ℤ[X]) :
    (↑(H.eval 1) : ℂ) = H.leadingCoeff *
      ((H.map (Int.castRingHom ℂ)).roots.map (fun z => 1-z)).prod := by
  rw [← int_eval_one, (IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map_of_injective
    (show Function.Injective (Int.castRingHom ℂ) from fun _ _ e => Int.cast_injective e)]
  rfl

lemma int_inverse_prod {H : ℤ[X]} (h0 : H.eval 0 ≠ 0) :
    (↑(H.eval 1) : ℂ) = ↑(H.eval 0) *
      (((H.map (Int.castRingHom ℂ)).roots.map (fun z => z⁻¹)).map (fun z => 1-z)).prod := by
  have h := inverse_product (H.map (Int.castRingHom ℂ)) (by
    rw [int_eval_zero]; exact Int.cast_ne_zero.mpr h0)
  rwa [int_eval_zero, int_eval_one] at h

lemma row_traces {n : ℕ} (hn : 3 ≤ n) {S : ℤ[X]} (hs : S = (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i)))
    {A : Multiset ℂ} (ha : A = (S.map (Int.castRingHom ℂ)).roots) :
    ((n:ℂ)-1) * (A.map (fun z => z⁻¹)).sum - 2*n*A.sum = 0 := by
  obtain ⟨hd,hl,h0⟩ := row_data hn hs
  have ha' : (n : ℂ)*A.sum = eulerian n 1 := by
    have h := int_direct_trace (H:=S) (by omega)
    rw [← ha, hl, hd, row_at hs (i:=1) (by omega), ← Nat.mul_factorial_pred (by omega : n ≠ 0)] at h
    norm_num at h
    apply mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (n-1) :
      ((n-1).factorial : ℂ) ≠ 0)
    linear_combination -h
  have hb' : ((n:ℂ)-1)*(A.map (fun z => z⁻¹)).sum = 2*(eulerian n 1 : ℂ) := by
    have ht : S.eval 0 ≠ 0 := by
      rw [h0]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (by exact_mod_cast Nat.factorial_ne_zero (n-1))
    have h := int_inverse_trace ht
    have hsign : (-1 : ℤ)^(n-1) = -(-1 : ℤ)^(n-2) := by
      rw [show n-1=n-2+1 by omega, pow_succ, mul_neg_one]
    rw [← ha, h0, hsign, row_at hs (i:=n-2) (by omega),
      row_reflection (i:=n-2) (j:=1) (by omega : n-2+1+1=n), show n-(n-2)=2 by omega,
      ← Nat.mul_factorial_pred (by omega : n-1 ≠ 0), show n-1-1=n-2 by omega,
      show Nat.factorial 2 = 2 by rfl] at h
    push_cast [show 1 ≤ n by omega] at h
    apply mul_left_cancel₀ (show (-1 : ℂ)^(n-2) * (n-2).factorial ≠ 0 from
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (by exact_mod_cast Nat.factorial_ne_zero (n-2)))
    linear_combination -h
  rw [hb', mul_assoc, ha', sub_self]

end Traces

section Pairing
open Real

lemma endpoints_exact {n k : ℕ} {L C P : ℤ} (hn : 1000000 ≤ n)
    (hp : exp (0.46*n) < (P : ℝ)) (hl : |(L : ℝ)| ≤ exp (0.015*n))
    (hc : |(C : ℝ)| ≤ exp (0.015*n))
    (hd : P ∣ C - (-1 : ℤ)^k * L) : (-1 : ℤ)^k * C = L := by
  have he : C = (-1 : ℤ)^k * L := by
    by_contra h
    have h0 := size_of_dvd (sub_ne_zero.mpr h) hd
    push_cast at h0
    have hu := abs_sub (C:ℝ) ((-1:ℝ)^k * L)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hu
    have hn' : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
    have hu' : 2 * exp (0.015*n) ≤ exp (0.46*n) := by
      rw [show (0.46:ℝ)*n=0.445*n+0.015*n by ring, exp_add]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      linarith [add_one_le_exp (0.445*n)]
    linarith
  rw [he, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

lemma combined_congruence {n k : ℕ} {L C P a b : ℤ} {B D E F : Multiset ℂ}
    (he : (-1 : ℤ)^k * C = L)
    (hw : ((n:ℂ)-1)*(E+F).sum - 2*n*(B+D).sum = 0)
    (ha : (a : ℂ) = L * (k - B.sum)) (hb : (b : ℂ) = C * (k - E.sum))
    (hda : P ∣ a) (hdb : P ∣ b) :
    ∃ y : ℤ, (y : ℂ) = L * (((n:ℂ)-1)*F.sum - 2*n*D.sum - ((n:ℂ)+1)*k) ∧ P ∣ y := by
  refine ⟨((n:ℤ)-1) * ((-1 : ℤ)^k * b) - 2*n*a, ?_,
    dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdb _) _) (dvd_mul_of_dvd_right hda _)⟩
  have he' : (-1 : ℂ)^k * C = L := by exact_mod_cast he
  push_cast
  rw [ha, hb, ← mul_assoc ((-1:ℂ)^k), he']
  rw [Multiset.sum_add, Multiset.sum_add] at hw
  linear_combination -(L:ℂ)*hw

lemma row_split_roots {H J S : ℤ[X]} (hf : S = H*J) (h0 : S.eval 0 ≠ 0) :
    (S.map (Int.castRingHom ℂ)).roots = (H.map (Int.castRingHom ℂ)).roots +
      (J.map (Int.castRingHom ℂ)).roots := by
  have hs : S.map (Int.castRingHom ℂ) ≠ 0 := by
    have he : (S.map (Int.castRingHom ℂ)).eval 0 ≠ 0 := by
      rw [int_eval_zero]; exact Int.cast_ne_zero.mpr h0
    intro hz
    simp [hz] at he
  rw [hf, Polynomial.map_mul] at hs ⊢
  exact roots_mul hs

set_option maxHeartbeats 1400000 in
lemma no_small_factor {n : ℕ} (hn : 1000000 ≤ n) {H J S : ℤ[X]}
    (hs : S = (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i)))
    (hf : S = H*J) (hk' : 0 < H.natDegree) (hk : 50*H.natDegree ≤ 3*n.sqrt)
    (hv : H.eval 1 ≠ 0)
    (hl : |(H.leadingCoeff : ℝ)| ≤ exp (0.015*n))
    (hc : |(↑(H.eval 0) : ℝ)| ≤ exp (0.015*n))
    {P : ℤ} (hp : exp (0.46*n) < (P : ℝ)) (hpv : P ∣ H.eval 1)
    (hpc : P ∣ H.eval 0 - (-1 : ℤ)^H.natDegree * H.leadingCoeff)
    (hpa : P ∣ H.coeff (H.natDegree-1) + H.natDegree * H.leadingCoeff)
    (hpb : P ∣ H.coeff 1 + H.natDegree * H.eval 0) : False := by
  obtain ⟨hnS,_,hz⟩ := row_data (by omega) hs
  have h0 : S.eval 0 ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (by exact_mod_cast Nat.factorial_ne_zero (n-1))
  have hh0 : H.eval 0 ≠ 0 := by
    rw [hf, eval_mul] at h0; exact left_ne_zero_of_mul h0
  have hL : H.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hk')
  let B := (H.map (Int.castRingHom ℂ)).roots
  let D := (J.map (Int.castRingHom ℂ)).roots
  let E := B.map (fun z => z⁻¹)
  let F := D.map (fun z => z⁻¹)
  have hb : B.card = H.natDegree := int_roots_card H
  have he : E.card = H.natDegree := (Multiset.card_map _ _).trans hb
  have hS : (S.map (Int.castRingHom ℂ)).roots = B+D := row_split_roots hf h0
  have hS' : (S.map (Int.castRingHom ℂ)).roots.map (fun z => z⁻¹) = E+F := by
    rw [hS, Multiset.map_add]
  have hwt := row_traces (by omega) hs hS.symm
  rw [Multiset.map_add] at hwt
  have ha' : (↑(H.coeff (H.natDegree-1) + H.natDegree * H.leadingCoeff) : ℂ) =
      H.leadingCoeff * (H.natDegree - B.sum) := by
    push_cast
    rw [int_direct_trace hk']
    unfold B; ring
  have hb' : (↑(H.coeff 1 + H.natDegree * H.eval 0) : ℂ) =
      ↑(H.eval 0) * (H.natDegree - E.sum) := by
    push_cast
    rw [int_inverse_trace hh0]
    unfold E B; ring
  let R := fun i : ℕ => (((i : ℝ)+1)/i)^n * (((i : ℝ)+(0:ℕ)) / ((n : ℝ)+1-i-(0:ℕ)))
  let T := fun i : ℕ => (((i : ℝ)+1)/i)^n * (((i : ℝ)+(1:ℕ)) / ((n : ℝ)+1-i-(1:ℕ)))
  have hs' : 50*(3*H.natDegree) ≤ 9*n.sqrt := by omega
  obtain ⟨A,ha0,ha⟩ := direct_end hn hs' hs R (fun _ => rfl)
  obtain ⟨U,hu0,hu⟩ := inverse_end hn hs' hs T (fun _ => rfl)
  have hCA : (A 0).card ≤ n := by rw [ha0, int_roots_card, hnS]; omega
  have hCU : (U 0).card ≤ n := by rw [hu0, Multiset.card_map, int_roots_card, hnS]; omega
  have hd := force_head hn (by decide : 0 ≤ 1) hk (R:=R) (fun _ => rfl) ha hCA
    (ha0.trans hS) hk' hb hp hl hL ha' hpa hv hpv (int_direct_prod H)
  have hF := force_head hn (by decide : 1 ≤ 1) hk (R:=T) (fun _ => rfl) hu hCU
    (hu0.trans hS') hk' he hp hc hh0 hb' hpb hv hpv (int_inverse_prod hh0)
  have hcard : D.card+H.natDegree = (A 0).card := by
    rw [ha0, hS, Multiset.card_add, hb, add_comm]
  obtain ⟨y,hy,hy'⟩ := combined_congruence (B:=B) (D:=D) (E:=E) (F:=F) (n:=n)
    (endpoints_exact hn hp hl hc hpc) hwt ha' hb' hpa hpb
  exact dual_obstruction hn hk hk' (R:=R) (T:=T) (fun _ => rfl) (fun _ => rfl)
    ha hu hCA hCU hd hF hcard hp hl hL hy hy'

end Pairing

section Large
open Real

set_option maxHeartbeats 1200000 in
lemma large_irreducible
    (h₁ : ∀ N : ℕ, 999200 ≤ N → ∃ p : ℕ, p.Prime ∧ N < p ∧ 4750*p ≤ 4751*N)
    (h₂ : ∀ x : ℝ, 500000 ≤ x → |Chebyshev.theta x - x| ≤ 0.024*x)
    {n : ℕ} (hn : 1000000 ≤ n) {F S : ℤ[X]}
    (hs : S = (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i)))
    (hf : S = (X-1)^(n%2) * F) (hv : F.eval 1 ≠ 0) :
    Irreducible (F.map (Int.castRingHom ℚ)) := by
  have hF := (split_endpoints (by omega : 3 ≤ n) (hs.symm.trans hf)).2.1
  apply rational_irreducible (by omega)
  intro G J he hg hgj
  have he' : (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i)) = (X-1)^(n%2)*(G*J) := by rw [← hs,hf,he]
  have hg' := degree_bound h₁ hn he' hgj
  let H := G.primPart
  let K := C G.content * J
  have hd : H.natDegree = G.natDegree := natDegree_primPart _
  have heH : F = H*K := by
    calc
      F = G*J := he
      _ = C G.content * H * J := congrArg (· * J) G.eq_C_content_mul_primPart
      _ = H*K := by unfold K; ring
  have heH' : (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i)) = (X-1)^(n%2)*(H*K) := by rw [← hs,hf,heH]
  have heS : S = H*((X-1)^(n%2)*K) := by rw [hf, heH, mul_left_comm]
  have hH : H ∣ (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i)) := ⟨_,hs.symm.trans heS⟩
  have hk : 50*H.natDegree ≤ 3*n.sqrt := by rwa [hd]
  have hk' : 0 < H.natDegree := by rwa [hd]
  obtain ⟨P,hp,hpv,hpc,hpa,hpb⟩ := factor_constraints h₂ hn heH' hk' hk
  obtain ⟨hl,hc⟩ := endpoint_height (by omega) G.isPrimitive_primPart hH
  have hu (a : ℤ) (ha : a.natAbs ≤ n^(n.sqrt+H.natDegree+1)) :
      |(a : ℝ)| ≤ exp (0.015*n) := by
    rw [int_size]
    apply le_trans _ (large_height hn hk).le
    exact_mod_cast ha
  rw [heH, eval_mul] at hv
  exact no_small_factor hn hs heS hk' hk (left_ne_zero_of_mul hv)
    (hu _ hl) (hu _ hc) hp hpv hpc hpa hpb

/-- Above the finite cutoff only two explicit bounds on primes are needed. -/
lemma large_index
    (h₁ : ∀ N : ℕ, 999200 ≤ N → ∃ p : ℕ, p.Prime ∧ N < p ∧ 4750*p ≤ 4751*N)
    (h₂ : ∀ x : ℝ, 500000 ≤ x → |Chebyshev.theta x - x| ≤ 0.024*x)
    {n : ℕ} (hn : 1000000 ≤ n) :
    ∃ q : ℚ[X], p n = X * (X - 1) ^ (n % 2) * q ∧ Irreducible q := by
  let S : ℤ[X] := (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i))
  have hn' : 3 ≤ n := by omega
  have hscaled := row_scaled hn' (S := S) rfl
  obtain ⟨F,hf,_,z,hz,hz'⟩ := integral_factor hn' (S := S) (row_data hn' rfl).2.2 hscaled
  have hv : F.eval 1 ≠ 0 := by
    have hb := bernoulli_even_nonzero (by omega : 0 < n+n%2) (by rw [Nat.even_iff]; omega)
    have hnz := mul_ne_zero (by positivity : ((n+n%2+1).factorial : ℚ) ≠ 0) hb
    intro hh
    rw [hh] at hz
    have he : z = 0 := by rcases hz with hz | hz <;> simpa using hz
    rw [he, Int.cast_zero] at hz'
    exact hnz hz'.symm
  have hir := large_irreducible h₁ h₂ hn rfl hf hv
  let c : ℚ := (n + 1).factorial
  have hc : c ≠ 0 := by dsimp [c]; positivity
  refine ⟨C c⁻¹ * F.map (Int.castRingHom ℚ), ?_, ?_⟩
  · rw [hf, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
      Polynomial.map_one] at hscaled
    calc
      p n = C c⁻¹ * (C c * p n) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      _ = _ := by rw [show C c * p n = _ from hscaled]; ring
  · exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map C)).mpr hir

end Large

-- IX. Cover all even m from 18 to one million by checked triples of primes.

section BTable

/-- Compute (i+1)! B_i as an integer. Each row stores all earlier values
in reverse order. Division in both weights is exact. -/
lemma btable_spec (B : ℕ → List ℤ) (h0 : B 0 = [1])
    (hB : ∀ n, B (n+1) = -((List.range (n+1)).map (fun i =>
        ((B n)[n-i]?.getD 0) * (↑((n+1).factorial/(i+1).factorial) : ℤ) *
          ↑((n+2).factorial / (i.factorial * (n+2-i).factorial)))).sum :: B n) (n i : ℕ) (hi : i ≤ n) :
    (↑((B n)[n-i]?.getD 0) : ℚ) = ((i+1).factorial : ℚ) * bernoulli i := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [h0]
  | succ n ih =>
    rw [hB]
    by_cases h : i ≤ n
    · rw [show n+1-i = n-i+1 by omega, List.getElem?_cons_succ]
      exact ih i h
    obtain rfl : i = n+1 := by omega
    rw [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
      Int.cast_neg, Int.cast_sum]
    have hu (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
        (↑(((B n)[n-j]?.getD 0) * (↑((n+1).factorial/(j+1).factorial) : ℤ) *
          ↑((n+2).factorial / (j.factorial * (n+2-j).factorial))) : ℚ) =
          ((n+1).factorial : ℚ) * (((n+2).choose j : ℚ) * bernoulli j) := by
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hd := Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (show j+1 ≤ n+1 by omega))
      rw [← Nat.choose_eq_factorial_div_factorial (by omega : j ≤ n+2),
        Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ih j hj']
      have hd' := congrArg (fun x : ℕ => (x : ℚ)) hd
      rw [Nat.cast_mul] at hd'
      linear_combination (bernoulli j * ((n+2).choose j : ℚ)) * hd'
    have hs := _root_.sum_bernoulli (n+2)
    rw [if_neg (by omega), Finset.sum_range_succ, Nat.choose_succ_self_right] at hs
    rw [Finset.sum_congr rfl hu, ← Finset.mul_sum, Nat.factorial_succ (n+1), Nat.cast_mul]
    linear_combination -((n+1).factorial : ℚ) * hs

lemma btable_divisors (B : ℕ → List ℤ) (h0 : B 0 = [1])
    (hB : ∀ n, B (n+1) = -((List.range (n+1)).map (fun i =>
        ((B n)[n-i]?.getD 0) * (↑((n+1).factorial/(i+1).factorial) : ℤ) *
          ↑((n+2).factorial / (i.factorial * (n+2-i).factorial)))).sum :: B n) (d : ℕ) :
    let W := ((List.range d).map
      (fun i => ((B (2*d))[2*d-(2*i+2)]?.getD 0).natAbs)).prod
    ∀ i : ℕ, i < d → ∃ z : ℤ, z.natAbs ∣ W ∧
      (z : ℚ) = ((2*i+3).factorial : ℚ) * bernoulli (2*i+2) := by
  intro W i hi
  refine ⟨_, ?_, btable_spec B h0 hB (2*d) (2*i+2) (by omega)⟩
  exact List.dvd_prod (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

end BTable

section Cover

/-- Certify the whole interval served by a single prime. -/
lemma good_leaf {d b W : ℕ} (_hd : 0 < d) (hw : ∀ i : ℕ, i < d → ∃ z : ℤ, z.natAbs ∣ W ∧
      (z : ℚ) = ((2*i+3).factorial : ℚ) * bernoulli (2*i+2))
    {p m : ℕ} (hm : Even m) (hp : 2*d+1 < p) (hlt : p < m)
    (hhi : m ≤ p+2*d) (hs : p < (b+1)^2) (hg : p.Coprime (b.factorial * W)) :
    p.Prime ∧ m < 2*p ∧ p < m ∧ ¬ (p : ℤ) ∣ (bernoulli m).num := by
  obtain ⟨hb,hg'⟩ := Nat.coprime_mul_iff_right.mp hg
  have hl : p.Prime := by
    by_contra hn
    have ht := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hb
    exact hs.not_ge ((Nat.pow_le_pow_left ht 2).trans (Nat.minFac_sq_le_self (by omega) hn))
  have hodd := Nat.odd_iff.mp (hl.odd_of_ne_two (by omega))
  rw [Nat.even_iff] at hm
  let i := (m-p)/2
  have hi : i < d := by unfold i; omega
  have hi' : m = 2*i+2 + (p-1) := by unfold i; omega
  obtain ⟨z,hz,he⟩ := hw i hi
  refine ⟨hl, by omega, hlt, ?_⟩
  intro hv
  have hd' := kummer_num hl (by omega) (by omega) hi' hv
  have hdz := num_multiple hl hd' (b:=↑(2*i+3).factorial) (by rw [Int.cast_natCast]; exact he : (z:ℚ) = _)
  exact hl.coprime_iff_not_dvd.mp hg' ((Int.natCast_dvd.mp hdz).trans hz)

/-- A list of triples covers the even indices above a starting value and
up to a final value. The fold advances only on overlapping intervals.
One product gcd verifies primality and all the Bernoulli tests in a batch. -/
lemma triple_cover {d b W : ℕ} (hd : 0 < d) (hw : ∀ i : ℕ, i < d → ∃ z : ℤ, z.natAbs ∣ W ∧
      (z : ℚ) = ((2*i+3).factorial : ℚ) * bernoulli (2*i+2))
    (ws : List (ℕ × ℕ × ℕ)) {lo hi : ℕ}
    (hg : Nat.gcd (ws.map (fun w => w.1 * w.2.1 * w.2.2)).prod (b.factorial*W) = 1)
    (he : hi ≤ ws.foldl (fun (u : ℕ) (w : ℕ × ℕ × ℕ) =>
        if 2*d+1 < w.1 ∧ w.1 < w.2.1 ∧ w.2.1 < w.2.2 ∧ w.2.2 ≤ u ∧ w.2.2 < (b+1)^2
        then w.1+2*d else u) lo)
    {m : ℕ} (hm : Even m) (hl : lo < m) (hu : m ≤ hi) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ p : ℕ, p = r ∨ p = s ∨ p = t →
      p.Prime ∧ m < 2*p ∧ p < m ∧ ¬ (p : ℤ) ∣ (bernoulli m).num := by
  induction ws generalizing lo with
  | nil => simp at he; omega
  | cons w ws ih =>
    rw [List.map_cons, List.prod_cons] at hg
    have hcop := Nat.coprime_iff_gcd_eq_one.mpr hg
    have hc := Nat.Coprime.coprime_dvd_left (dvd_mul_right _ _) hcop
    have ht := Nat.Coprime.coprime_dvd_left (dvd_mul_left _ _) hcop
    rw [List.foldl_cons] at he
    split_ifs at he with hw'
    · by_cases hm' : w.1+2*d < m
      · exact ih ht.gcd_eq_one he hm'
      obtain ⟨h1,h2,h3,h4,h5⟩ := hw'
      refine ⟨w.1,w.2.1,w.2.2,h2,h3,?_⟩
      intro p hp
      have hdv : p ∣ w.1 * w.2.1 * w.2.2 := by
        rcases hp with rfl | rfl | rfl
        · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        · exact dvd_mul_left _ _
      exact good_leaf hd hw hm (by omega) (by omega) (by omega) (by omega)
        (Nat.Coprime.coprime_dvd_left hdv hc)
    · exact ih ht.gcd_eq_one he hl

end Cover

section Batch

lemma certified_band (d b lo hi : ℕ) (ws : List (ℕ × ℕ × ℕ))
    (hd : 0 < d)
    (hg : let B : ℕ → List ℤ := Nat.rec [1] (fun n xs =>
        -((List.range (n+1)).map (fun i =>
          (xs[n-i]?.getD 0) * (↑((n+1).factorial/(i+1).factorial) : ℤ) *
            ↑((n+2).factorial / (i.factorial * (n+2-i).factorial)))).sum :: xs)
      let W := fun d : ℕ => ((List.range d).map
      (fun i => ((B (2*d))[2*d-(2*i+2)]?.getD 0).natAbs)).prod
      Nat.gcd (ws.map (fun w => w.1 * w.2.1 * w.2.2)).prod (b.factorial * W d) = 1)
    (he : hi ≤ ws.foldl (fun (u : ℕ) (w : ℕ × ℕ × ℕ) =>
        if 2*d+1 < w.1 ∧ w.1 < w.2.1 ∧ w.2.1 < w.2.2 ∧ w.2.2 ≤ u ∧ w.2.2 < (b+1)^2
        then w.1+2*d else u) lo)
    {m : ℕ} (hm : Even m) (hl : lo < m) (hu : m ≤ hi) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ p : ℕ, p = r ∨ p = s ∨ p = t →
      p.Prime ∧ m < 2*p ∧ p < m ∧ ¬ (p : ℤ) ∣ (bernoulli m).num := by
  let B : ℕ → List ℤ := Nat.rec [1] (fun n xs =>
      -((List.range (n+1)).map (fun i =>
        (xs[n-i]?.getD 0) * (↑((n+1).factorial/(i+1).factorial) : ℤ) *
          ↑((n+2).factorial / (i.factorial * (n+2-i).factorial)))).sum :: xs)
  exact triple_cover hd (btable_divisors B rfl (fun _ => rfl) d) ws (b:=b) hg he hm hl hu

end Batch

section Bands

-- Each decimal record occupies 12 digits. The first six are the least
-- prime, and the last two groups of three are offsets from that prime.
-- Blocks store the earliest records at the units end. Repeated final
-- records pad out the last block. Both prime tests and coverage are
-- computed by the kernel.

set_option maxRecDepth 9000 in
set_option maxHeartbeats 70000000 in
lemma band_0 {m : ℕ} (hm : Even m) (hl : 17 < m) (hu : m ≤ 20) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ p : ℕ, p = r ∨ p = s ∨ p = t →
      p.Prime ∧ m < 2*p ∧ p < m ∧ ¬ (p : ℤ) ∣ (bernoulli m).num := by
  let ws : List (ℕ × ℕ × ℕ) := [
    (11,13,17),(13,17,19)]
  refine certified_band 4 4 17 20 ws (by decide) ?_ ?_ hm hl hu
  · unfold ws
    decide +kernel
  · unfold ws
    decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 70000000 in
lemma band_1 {m : ℕ} (hm : Even m) (hl : 21 < m) (hu : m ≤ 22) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ p : ℕ, p = r ∨ p = s ∨ p = t →
      p.Prime ∧ m < 2*p ∧ p < m ∧ ¬ (p : ℤ) ∣ (bernoulli m).num := by
  let ws : List (ℕ × ℕ × ℕ) := [
    (13,17,19)]
  refine certified_band 5 4 21 22 ws (by decide) ?_ ?_ hm hl hu
  · unfold ws
    decide +kernel
  · unfold ws
    decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 70000000 in
lemma band_2 {m : ℕ} (hm : Even m) (hl : 23 < m) (hu : m ≤ 40) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ p : ℕ, p = r ∨ p = s ∨ p = t →
      p.Prime ∧ m < 2*p ∧ p < m ∧ ¬ (p : ℤ) ∣ (bernoulli m).num := by
  let ws : List (ℕ × ℕ × ℕ) := [
    (17,19,23),(23,29,31),(29,31,37)]
  refine certified_band 7 6 23 40 ws (by decide) ?_ ?_ hm hl hu
  · unfold ws
    decide +kernel
  · unfold ws
    decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 70000000 in
lemma band_3 {m : ℕ} (hm : Even m) (hl : 41 < m) (hu : m ≤ 60) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ p : ℕ, p = r ∨ p = s ∨ p = t →
      p.Prime ∧ m < 2*p ∧ p < m ∧ ¬ (p : ℤ) ∣ (bernoulli m).num := by
  let ws : List (ℕ × ℕ × ℕ) := [
    (31,37,41),(41,43,47),(43,47,53),(47,53,59)]
  refine certified_band 8 7 41 60 ws (by decide) ?_ ?_ hm hl hu
  · unfold ws
    decide +kernel
  · unfold ws
    decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 70000000 in
lemma band_4 {m : ℕ} (hm : Even m) (hl : 61 < m) (hu : m ≤ 160) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ p : ℕ, p = r ∨ p = s ∨ p = t →
      p.Prime ∧ m < 2*p ∧ p < m ∧ ¬ (p : ℤ) ∣ (bernoulli m).num := by
  let ws : List (ℕ × ℕ × ℕ) := [
    (53,59,61),(71,73,79),(83,89,97),(101,107,109),
    (109,113,127),(113,127,137),(127,137,139),(139,149,151)]
  refine certified_band 14 12 61 160 ws (by decide) ?_ ?_ hm hl hu
  · unfold ws
    decide +kernel
  · unfold ws
    decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 70000000 in
lemma band_5 {m : ℕ} (hm : Even m) (hl : 161 < m) (hu : m ≤ 1550) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ p : ℕ, p = r ∨ p = s ∨ p = t →
      p.Prime ∧ m < 2*p ∧ p < m ∧ ¬ (p : ℤ) ∣ (bernoulli m).num := by
  let ws : List (ℕ × ℕ × ℕ) := [
    (149,151,157),(181,191,193),(211,223,227),(241,251,257),
    (271,277,281),(311,313,317),(347,349,353),(379,383,389),
    (409,419,421),(439,443,449),(463,467,479),(499,503,509),
    (521,523,541),(547,557,563),(571,577,587),(601,607,613),
    (641,643,647),(661,673,677),(673,677,701),(701,709,719),
    (733,739,743),(761,769,773),(773,787,797),(797,809,811),
    (827,829,839),(857,859,863),(881,883,887),(907,911,919),
    (941,947,953),(971,977,983),(997,1009,1013),(1031,1033,1039),
    (1061,1063,1069),(1093,1097,1103),(1117,1123,1129),(1151,1153,1163),
    (1181,1187,1193),(1213,1217,1223),(1237,1249,1259),(1277,1279,1283),
    (1307,1319,1321),(1319,1321,1327),(1321,1327,1361),(1327,1361,1367),
    (1361,1367,1373),(1373,1381,1399),(1381,1399,1409),(1409,1423,1427),
    (1447,1451,1453),(1487,1489,1493),(1511,1523,1531)]
  refine certified_band 23 39 161 1550 ws (by decide) ?_ ?_ hm hl hu
  · unfold ws
    decide +kernel
  · unfold ws
    decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 70000000 in
lemma band_6 {m : ℕ} (hm : Even m) (hl : 1551 < m) (hu : m ≤ 250000) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ p : ℕ, p = r ∨ p = s ∨ p = t →
      p.Prime ∧ m < 2*p ∧ p < m ∧ ¬ (p : ℤ) ∣ (bernoulli m).num := by
  let ws : List (ℕ × ℕ × ℕ) := ([
    9539008012009413006008009277004006009137014020009007004006008867020026008761018022008641006022008513008014008377010012008263006010008123024038008009002008007879004022007753004006007607014032007487002012007351018042007243004010007121006008006997004016006863006008006719014018006599008020006473008018006359002008006217004012006089002012005953028034005843006008005701010016005581010042005477002006005347004034005231002006005107006012004967002006004831030040004723006010004597006024004483010024004357006016004231010012004091002008003947042054003853010024003727006012003593014020003469022030003347012014003209008020003083006026002963006008002819014018002689004010002549002008002417006020002287006010002153008026002039014024001913018020001789012022001663004006001531012018,
    17747002014017609014018017491006018017359018024017231008026017137022030017021006008016879004010016747012016016619012014016481006012016363006018016253014020016127012014016001006032015881006008015737002012015601006018015473020024015349010012015217010016015083008018014951006018014821006010014683016030014563028030014449012030014327014020014197010024014071010012013933030034013829002012013697012014013567010024013441010016013309004018013177006010013043006020012917002006012781010018012647006012012511006016012377002014012241010012012109004010011971010016011839024028011719012024011617004016011503016024011383010016011251006010011117002014010987006016010859002008010729004010010597004010010457002006010321010012010181012030010067002012009931010018009811006018009677002012,
    25733008014025601002008025463006008025367006024025247006014025117004010024977002012024851008026024733016030024611012020024499010018024373006018024239008012024103004006023957014020023827004006023687002032023581012018023447012026023327006012023201002008023059004012022921016022022807004010022669010022022541002008022409024032022291012016022171018022022067006012021929008014021803014018021673010028021557002012021419014048021319004022021191002020021059002008020921008018020789018020020663018030020549002014020431010012020323004010020183018036020071018030019949012014019819022024019699010018019571006012019441006016019309010024019213006018019079002008018959014020018839020030018743006014018617020044018517004006018379018022018253004016018127004006017987002026017863018028,
    33757010012033619004010033479008014033349004010033211012036033107006012032971012016032839004030032719030052032621012026032497006010032371006010032233004018032099018020031973008018031849010024031723004006031583018024031469008012031333004024031219004012031079002012030949022028030829010012030697006010030557002020030427004022030313006010030181006016030047012024029921006026029803016030029683034040029581006018029453020030029333006014029201006008029059004018028933016028028817020026028703008020028573006018028439008024028319030032028211008018028123028040028019008012027883010018027749002014027611006020027479002008027337024030027241012018027109018034027017014026026891002012026759018024026633008014026501012038026387006012026251010012026111002008025981016018025849018024,
    41669012018041539004010041399012014041263006018041143006018041011006012040883014020040759004012040627010012040493006014040357004030040241012036040129022024040009004022039883004018039749012020039623008036039509002012039371002012039233006008039097006010038959012018038833006018038707004006038569024034038453006008038327002006038183014018038053016030037951006012037811002020037693006024037579010012037441006022037321016018037189010012037057004030036943004030036821012026036697012016036563008020036433018024036307006012036187004022036061006012035923010028035801002008035677052054035591002006035449012042035339014024035227024030035111006018034981042046034897016022034781026038034673006014034537006012034421008018034297004006034159012024034039018022033967030052033871018022,
    49547002012049411006018049279018028049169002008049037006020048907040046048817004006048673004006048563008026048437012026048311002026048187006010048049024030047933006014047797010012047657002024047543020026047417002014047287006010047149012040047051006008046919014038046829002024046703020024046591010028046471006018046337012014046219010018046093006010045979010042045869018024045763004016045659008014045523010018045389014024045263018026045137002024045013040048044909008018044777012020044647004010044519012014044383006034044279002014044171008018044041012018043913020030043793008060043711006010043577002014043441010016043319002012043207016030043093010024042967012022042839002014042709010018042577012034042467006020042337012022042209012014042073010016041941006012041801008012,
    57557002014057427030040057331016018057203018020057073004016056941010016056807002006056663008018056533010036056437006016056311022048056209028030056093006008055949018038055843006028055721012042055631002008055501010028055381018030055259032054055163008038055049002008054907010012054779008020054667006012054547012016054419002018054287006024054163004018054037012022053917006010053777006014053639014018053527022024053407004012053269010012053129018020052999004018052879004010052747010022052627004012052501010016052369010018052237012016052103018024051977014032051859010012051719002030051599008014051473006008051329012014051193004006051047012014050909014020050789032044050683024040050587004006050441018020050311010018050177030044050069008018049937002006049801006010049669012028,
    65437010012065309014018065179004024065053010018064921006016064793018024064693016024064577002014064439012014064319008014064187002030064067014024063949028048063853004010063737006024063611006018063487006012063347006014063211030036063113014018062989040042062897006024062773018028062653006030062533006016062401016022062303008020062171018020062047006010061909018024061781032038061673008014061543004010061403006014061283008014061151002018061031012020060899002014060763010016060637010012060497012024060373010024060251006008060107020026059981018032059863016024059753018026059629022030059509004030059393006014059263010018059167016030059051002012058913008024058787002044058693006018058567006012058441010012058313008024058199008012058061006012057923020024057809020030057689008020,
    73243016034073127006014073009004010072871012018072739024028072617006026072493004010072353014026072229022024072101002008071983004010071843006018071713006028071597036050071503024034071387002012071257004006071129014018070997002014070867010012070729024040070621006018070501006028070379002014070241008030070123016018070003006016069877022034069767012042069661016030069539018054069457006010069317020024069193004010069061006012068927020036068813006008068699012014068567014030068449024028068329022042068219008020068099012014067987006036067883008018067751006008067607012024067481008012067343006026067219012028067103018026066977026044066877006012066751012040066643010040066533008020066413018036066301036042066191030048066103004006065981002012065843008024065719010012065579002008,
    81071006012080933020030080819012014080683004018080557010042080449022024080329012018080207002014080077030034079967006012079829012014079693004006079559002020079433018048079333004016079201028030079087016024078977002012078839014018078707006014078583010024078467012020078341006026078233008026078121016018077999008018077867026032077761012022077641006018077513008014077383034036077269010022077153014018077029012018076907006012076781020038076667006012076537004006076403018020076283006020076157002006076039040042075931006010075793004028075679004010075539002014075401002006075277012030075169012024075041038042074933008026074843014018074713004006074573014024074449004022074323030034074209010022074093006008073961012038073859008018073727024030073607002006073477006040073369010018,
    88721008020088591016018088463006008088337002042088241018020088117012052088019018050087917014026087803008030087691006010087553004006087427006016087313004010087179002008087049022034086939012020086813024030086693018026086573006014086441012020086311012030086197004012086069008014085931002060085843004010085717016034085607012014085469018044085363006018085243004016085133014026085037012024084919028042084809002018084691006010084551008038084449008014084313004006084191008020084067022054083969014018083843014026083717002020083591006018083459012018083341016042083231002012083101016036083003006020082889002014082759004022082633018024082507022024082387006034082279022028082183006010082051016022081967004006081839008014081701002006081559004010081439018024081331012018081199004024,
    96731006008096587002014096461008018096331006022096221002012096097040052096001012016095869004012095731006016095603014018095471008012095339030044095231002008095089004012094949002012094819004018094687006022094561012022094439002008094307002014094169032038094057006022093937004012093811016040093703016036093607022030093503020026093377006030093263018020093131002008092987006014092867026032092761006018092627012014092489014018092357006012092221006012092083024028091961006008091841026032091753004018091621010018091513016028091411012022091291006012091151002008091009010024090911006020090787006016090659018020090529004018090401002006090271010018090149014024090031022028089909008014089779004018089653004006089513006008089371010016089237024032089119004018088997006012088861006012,
    104543006008104399018060104309002014104173006010104047006012103913006038103801010012103681006018103549004012103409012014103291016028103177006040103067002012102929002024102811018030102701060062102611032036102497002006102359008038102251002008102139010022102013006010101873006018101741006008101599004012101467010016101333008014101203004006101063018026100937006020100811012018100693006010100559032050100459010024100333010024100207006030100103006026099991012028099881020026099767020026099643018024099523004006099397004012099259018030099137002012098999014018098869004018098737036042098627012014098491016028098377010012098251006018098129014050098041006016097919008012097787002026097673014038097571006008097429012024097301002026097213018028097103014024096979010018096847004010,
    112111010018111977020042111869002024111751016022111623014018111491002006111347026062111263006008111119002008110989040042110879002020110753018024110651030060110573008014110437004022110311010012110183038050110083036046109987030036109873010018109741010048109639022024109517002020109387004010109253014026109139002008109001012036108893014024108769022024108643006034108541012016108413008026108293008050108193010018108061018028107951020030107839004018107713004006107581018022107453014020107351006026107251018022107123014048107021012032106903004018106783004018106669012024106541002050106453034048106367006024106243018030106123006040106019012014105899008014105761006008105653014020105529004012105397004010105263006014105143024030105031006040104933014020104803024028104681002012,
    119827004012119689010012119557006012119419010028119299012022119179004012119039008018118913014018118799002020118669004012118529014020118411012018118297046064118211002008118081012046117979010012117839002012117701002008117563008014117431006012117329002024117203006020117071030038116959010022116833016034116719012022116593046064116507024026116381006030116269004010116131010028116009018032115891010012115777004006115637020026115513010034115399022030115279022024115151002012115013006008114901012040114799010028114679010012114547006024114419032048114319010024114217004012114083006030113969014020113843048056113749010012113621002026113497004016113371010012113233046054113173004016113041010022112927012024112799008032112687004054112601002020112481020026112361002036112249004012,
    127423024030127321010022127207010012127079002024126961006028126851006008126751006010126611002020126487004006126341008018126241016030126151022048126047020032125941018022125821042066125743010034125627012014125497010012125371012016125243018026125131010018125017012036124909010042124819004028124699004018124567010034124477012016124351012016124231016018124097024026123973006010123833020030123733004024123619012018123499004018123373004006123229010030123113008014123001006016122869018022122743010018122611040042122509018024122401042048122299022024122173028030122051002018121921010016121789054064121711010016121577002014121441006012121309004012121171010018121063004018120941002006120817006012120677012014120551006012120413014018120319012030120209014024120091006012119953010018,
    135197012014135059018030134947004042134839012018134707024034134593004016134471018032134353006010134213006014134087002006133967012014133831012022133717006016133597034036133493006026133379008012133241012020133109008012132971018042132863024030132757004006132623008014132491008020132367004016132233008014132103006010131969032050131893006016131771006008131627012014131497004010131363008018131231018020131101010012130973008014130843016030130769014018130651006030130531016022130409002014130279024028130183016018130051006018129919018034129803038050129719014018129589004018129461008030129341006020129223006040129119002008128993008018128861012018128749012018128659004010128521028030128399012014128273014018128153006020128033014020127921010030127807010012127669010012127529012020,
    142993060070142939010024142811026030142697002014142559008014142433020036142327030042142223008014142099012024141991016028141871036046141767002006141637012016141511018028141397006016141269008014141131026030141023018038140909020030140813014018140681002008140557030036140449004024140321012018140191006016140057012014139921018022139813018024139703006018139571018020139439018020139313020026139187012014139079012030138959008018138863006020138731008032138637004010138497014020138371002018138241006010138113026030137993006014137867002006137723014020137593004030137477006014137339002014137201008018137077010012136949002014136811002030136693016018136573028030136453010018136327006010136189004018136057010012135937040042135841010018135731012026135607006010135467002012135329018020,
    150659038048150559012024150431008042150329014044150223016024150107024044150001010040149899010012149759008012149623004006149521010012149381012018149249002008149113006030148991006020148861006012148723004024148609018024148483018030148361006020148229014020148123016024147997016024147881038056147793006018147671002018147541006010147401008018147293006018147163016034147047026036146933008020146801006018146677004006146543020038146437012040146347012022146221018028146117024044146011010012145879018024145759012018145637006024145513004018145381010018145259008024145133006044145031006012144899018032144779012038144671030038144563006014144427012024144307004016144173030050144071002032143981018032143873006008143729014050143629022024143501002008143357030044143257004006143113024028,
    158371022036158261008032158141002020158017012030157907024026157793006020157667002012157561010018157429004028157307014020157181008026157057004024156943024028156823010018156727006022156619004012156487004006156353008018156257002012156139012018156007004012155887004006155741006032155621006032155501008020155377004006155231020038155119018034155003006014154873004010154733014020154613006008154487006014154351018022154229014018154097014030153997004030153877010012153749008014153623018026153529004028153407002014153277004010153137014054153073004016152947006012152809010012152671010046152567030032152459002042152363014018152231008018152111012036152029010012151909028030151799014018151667006014151531006018151397026032151279010024151171018030151049002008150907012022150779012018,
    166043020038165941006020165829004028165713006008165589012022165463006016165331012018165211018022165083006020164953010034164839042054164743024028164621002006164477026036164363008014164231002008164093020024163993004018163861010022163741012030163621006012163481002006163363004030163243006016163151018020163027034036162947024026162821002008162683008020162553004010162413006026162293050066162229022028162109010034162017036042161911010012161773006010161639002020161521006010161387020024161281022028161167034054161071016022160967002014160829012032160709002014160583008020160453028030160343014024160217014026160091002026159979022030159857012014159721016018159589028034159473018026159347002014159223004010159097016022158981012032158863004018158749010012158617004016158489018030,
    173729012014173599018030173483008014173347010012173263004010173137004012172999022024172877006056172801006028172681006028172561012022172433006008172307006014172171010028172049020030171929008018171803008020171673006024171553006018171427012022171299018030171179024054171091012040171007016022170881006018170767006010170633008014170497006012170371012018170239004010170101010022169987004016169859030032169753016024169627006012169489004012169361008012169243006016169129022030169007002012168869018024168743018026168617012014168481010018168353038056168263006014168127016024168029008014167899012018167779022030167663014020167537006056167443006028167329010012167221028040167113004006166979008030166861006010166723016018166619008012166487054074166409008020166301002018166169014020,
    181243010030181123018034181019012020180907042052180847024036180749002024180623006024180497006014180371008020180239002008180097040064180023020030179909008014179779022028179657002014179527006022179407004022179281006036179167006036179051006032178933006018178817002014178697056060178627012016178513018024178393004010178259002030178141010028178021016018177913004016177787004010177647030032177533006020177433034040177323014024177223016034177113014018177011002008176887012016176753024026176629012022176521010016176389012024176261038042176153006008176021002020175891006018175759022024175633016030175519004024175393010018175261006016175129012082175069010012174931012028174829022030174721016028174599014018174467002014174331006016174197024044174091010030173977004016173851010016,
    188861002008188729024038188621012032188519008014188401006016188273008018188143004016188017004012187921006010187787006036187687012024187559014038187469002008187349012018187217002006187081010030186959044050186869002008186727006016186601018028186481070088186419018032186301010016186187004024186071026032185951006008185813006008185677004006185539004012185401028040185309014018185183006038185077012022184957010012184831006012184693010018184567004010184441006022184321012016184189010022184073008014183943006016183809014020183713048050183611026050183511012016183397040042183289010012183151016040183047012020182921006008182779010024182659022028182537012024182417006014182279018030182167010012182047010012181913006014181777010012181639028030181537012016181409012030181303058084,
    196387042052196291012016196177004010196039004012195919010012195791018026195709022024195581012018195469010024195343010016195229012024195103018024194977004012194869022030194749018022194653006018194521006022194413018030194309014044194203036060194113006028193993010024193871002006193727014024193603004016193493014020193381006012193247014036193139008014193009004022192883004006192737006012192601010012192463034036192347026030192229004010192091006012191953016024191831002006191693006014191563016036191467006024191341012072191281016018191161012028191039008018190909004012190787006020190657010012190529008014190409062098190369018022190249012022190121008026189997030034189887014026189767030032189653008018189523006024189401006020189271036040189169018030189061006066188983016028,
    203789018020203663006050203569010022203449010012203317004006203183024026203057060084203011006012202877002012202753004024202639022028202519010030202409032062202327012016202201018030202087012022201961012018201833014048201731012026201611012018201499012018201389012014201251030036201151012016201031006018200909018020200807036054200713010018200591006018200467016046200407030036200293004030200171006012200033008030199931002030199813006018199679008018199559008024199447006010199321016022199193014018199081022028198967004010198841010018198733028036198647012026198533020038198427010012198301012022198173006020198043004030197927006020197803004028197683006016197551016018197419004022197293004006197147012014197033026030196919008042196831006022196717010022196597016046196501018022,
    211571002012211441016028211333006016211213004006211067006026210943018024210853004016210719012020210601018030210487004012210359002032210241006016210109004018209977006010209837014020209707010012209569010012209431010018209299012018209173006016209039024032208927004006208807030036208721008018208589002020208459004010208333004034208217006014208099012022207971002026207847022030207743020026207643010018207517004006207377024032207257012030207139030048207037004024206911006012206779004024206651048098206603020024206477006012206341006010206209012024206081002042205981010012205847032036205759004024205657004006205529008020205397002020205267030040205157014030205043020026204917006014204793004010204667012040204563020024204437002006204299002012204161002012204023024036203909002012,
    219103016030218989004012218857016030218749012034218641010016218521006010218381008020218249030038218137006012218003018044217909024028217793030036217691006026217573004006217463026036217363004006217229012024217111006010216991010012216851008026216743008014216607010034216493016030216379018022216259004030216157016022216037024034215927012026215801026032215687002006215563010024215447012014215309008020215183008014215063014024214967020026214883008030214783004006214639012018214507010012214373008018214243016040214133008014214003004006213859022028213737014054213641008018213523010016213391006016213281006008213139010034213023006020212909008014212791010036212683018094212627006024212507050054212411008012212281012016212161006022212039018042211933010016211801010016211693018030,
    226819004024226697044056226609012022226483004028226367012014226231010036226129004012226001006012225871018048225769010012225629008042225523004006225383044048225289010018225161002006225037024030224921008026224797016034224699012018224569010022224443006018224309008018224197004012224057012014223939024030223823006008223681016030223589032044223481012026223367014036223259014018223129004022223051010012222919012022222791002008222647012032222533020024222419018042222323006014222193004006222059008014221951002006221827004022221713004006221567014020221447006014221311006016221203006016221071006012220931002008220793014018220673008014220537006016220403008018220279012022220151012018220021036042219943010016219809014020219679004010219547030040219437014026219313040048219217006034,
    234343018040234239020032234121010018233993014036233879002032233759018078233687002006233549002008233419004018233323004006233183018038233071012042232963024058232907012030232801010018232669012030232549018022232433006018232303004030232189018028232079002012231947014020231827012014231701008018231613018030231493010036231379030040231269002008231131038066231053014026230941018028230819008014230683010036230567030044230471008030230353004016230227006012230089012018229963016018229849048054229771006010229631006008229507012022229393006010229253008014229123004010228983006020228869012014228731002006228593008018228461008018228353006030228233018024228127004012227989004024227869004024227743046054227653010018227531002006227399008020227267014032227147006012227011016042226913024030,
    242083010018241951012022241823024038241711016028241597004006241453010016241321006012241183024046241079014038240967030046240869012014240733006010240607016024240479012024240353018026240263008020240131008020240007004010239873006020239753026030239633008038239521006010239383004006239263010024239137010030239017006010238897022024238781008020238657016024238529002018238417006022238291016022238163008018238031006008237901010028237791030060237701006032237581026038237467020042237379022030237283004018237157004006237011008032236897012020236773006010236641012018236507012020236387012020236261026032236143010024236017004036235901018026235793018020235673006026235559018032235447036042235337012032235231010012235099012018234979010024234851012018234721006012234589010024234463004010,
    249859004012249721006016249593014054249499004018249367010016249233020024249127004006248987030050248893010016248779004010248639002018248509024028248389012018248267024026248141020026248021012020247889012024247769002012247633016018247519010012247393016028247279022030247183010018247067002006246923006008246781006012246641002020246509002014246371020032246251020026246131002020246011006038245899010012245783006038245671010012245533028030245417002020245299018022245171002006245029004010244889008012244753006028244633004006244507022040244399004012244261030036244147010012244021012022243931022042243829010022243703004006243589024034243473006014243343024048243239020024243121016028242999012032242887024036242773006016242639008020242521012030242399014020242279030050242197004030] : List ℕ).flatMap (fun z =>
    (List.range 64).map (fun i =>
      let v := z / 10^(12*i) % 1000000000000
      let r := v/1000000
      (r, r+v/1000%1000, r+v%1000)))
  refine certified_band 76 500 1551 250000 ws (by decide) ?_ ?_ hm hl hu
  · unfold ws
    decide +kernel
  · unfold ws
    decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 70000000 in
lemma band_7 {m : ℕ} (hm : Even m) (hl : 250001 < m) (hu : m ≤ 500000) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ p : ℕ, p = r ∨ p = s ∨ p = t →
      p.Prime ∧ m < 2*p ∧ p < m ∧ ¬ (p : ℤ) ∣ (bernoulli m).num := by
  let ws : List (ℕ × ℕ × ℕ) := ([
    257437006010257297014024257171006018257053016024256931008026256813018060256723034048256639004012256499018042256393030048256313024036256199012020256121008012255989030032255877010030255757006010255637004012255499004012255361010022255251002008255127006010254993014026254869004010254729002012254593030034254491028046254389018024254281010018254147014032254041006012253901006008253763006014253633004006253493008014253367002014253229014018253103006030252983020030252877004010252737024030252617024050252533008026252409010022252283006010252157006012252017012020251893004010251761028030251653010024251543018024251431006012251297026050251197004006251059004012250919030032250807006022250681006012250543040076250489010012250361042048250267012034250153016046250091018032249971002018,
    264787004006264643016054264559018022264443020044264371020032264263006020264133004006264013016018263899010012263759002044263651006026263561006012263429008014263303020066263227012030263111008018262981028042262877006020262747034036262649002008262511002008262387004012262253008018262121006012261983024044261881006036261799024048261713008026261587006014261451012016261337010016261223006018261089012038261011002006260873006020260761012030260651020026260543006008260413004006260269048060260179010012260047034042259943006024259829008012259697020026259577006026259451002008259339040042259229042048259151006008259009010024258919030040258809018038258697006010258563006018258449020038258337016036258233008020258119008012257989004030257867002012257731052060257639018032257519020042,
    272347004006272203024028272093038048272011018028271897006022271769002018271637002014271499002018271393016036271277002012271169008012271043014024270923008014270791006008270667012022270547004006270407014030270287012020270157006010270029002008269891006032269779004012269651012032269539004022269419010012269281036046269179004010269041016022268913008014268781002008268643018050268547026060268459028034268343060096268297046106268283008014268153018036268043006020267913016028267797006014267661006010267521002020267391010012267259012018267143024044267037012060266953004018266821016018266701010018266603030038266489002032266381020030266261008020266129008024266003006020265873010018265739008018265613006008265541002006265403014020265271002006265141010016265007014030264899020032,
    280009004022279883030036279779038044279689018020279577006016279451028030279329008024279211010058279131006012279007016022278879002012278743010024278623004016278497004006278387006026278261008018278143004006278017012024277897006022277789004024277663024028277547002020277421006008277309022054277217006014277087010012276953008024276833006014276707014032276589004010276449012018276323014020276191018038276079004012275939002024275813014024275719010022275591002008275453006008275309012014275183018024275059024028274961012032274847006014274709002014274579004012274441010012274301032048274199002014274069012024273943024028273821006036273719008020273601012016273473030044273367066090273311002012273181006012273047012014272911006016272777030032272659024034272563004018272449004028,
    287501002036287387006050287291006030287173006018287047010012286927046054286831028042286753010018286619014032286499014020286381012016286249040052286163008036286063010040285953024026285827012014285697010012285557002012285421012030285301016042285199022028285079012022284957012032284839018042284737004006284593030040284489018020284357012020284227004006284083010028283961018042283861012048283763006008283631006008283511008030283397006014283277012026283193014018283097002014282959014018282833014018282703004010282589010028282481006012282383006008282253028034282143014024282053006018281927006020281797006010281663006020281551006012281423006008281321006018281189002018281063006018280963004016280837006022280711006018280591006012280451012036280339012034280243006010280121008018,
    295129024058295037002012294911008012294787006012294649010024294529022034294431008030294313004006294179002020294053006014293941016042293831030032293723006026293599004018293467006016293339012018293207006014293099008024292973006020292841008026292717010036292601026030292489004028292367014026292249018034292141006016292021006016291899002024291817012016291689002012291559004010291457024034291349010018291217036040291107006036290999008014290861008018290737024030290621002006290489008020290359010024290233010016290137004024290011010012289871018026289763008026289637006020289511032048289417006022289297012022289181008012289049014018288929002018288803014020288679004010288539012020288413014020288307006010288181010018288049004012287921012018287821028030287701030046287597014032,
    302647016034302551012016302417012026302299018030302221006040302111012032301997002012301867010030301747004006301601018026301489004012301361002020301243004024301123004018300997016030300877012016300757004022300631016018300497002014300397016030300277022024300149002014300017006026299891012018299771006036299671010012299539028030299417002030299311006018299179012018299059004028298943050056298847006014298709014024298583006018298451026032298339004010298213010024298087006012297953014018297833008020297727030052297629012030297509014024297391006012297263026054297169022064297083014030296971010012296831002012296729002012296591036060296507002012296377060064296299048054296201012020296071012028295951010022295831006012295693006010295567004024295441018072295363024048295259012018,
    310283008030310169012018310043006038309929002008309797014026309677030036309571006012309437020024309311002006309173020050309079004012308951038048308849002008308723038050308621018020308501006008308359024052308263028030308141008012308027014024307919020050307831012028307711022048307639012030307529008014307399010024307283006018307163006008307019012014306883010016306749014032306643010018306533008030306421010016306301028030306191002018306083008038305971028040305861006012305749010012305611010022305483006014305363006014305243024038305131012016305029004018304901002006304771010018304651012036304553006008304411006018304279022024304169024042304063004006303917014020303803014024303683006008303547004006303409012022303283004010303143008014303013006016302891012018302767012024,
    317903018020317783006014317671022030317557006030317437016022317323004010317197012030317077010012316951006010316817002030316699004018316571006012316453016018316339004024316213006010316087010022315967010036315857024026315739004012315599014018315467014026315349012024315223024028315103006024314989022024314879024038314771006008314627014024314527016022314399002008314261002006314117012020313991002006313849004030313727012014313603010016313477030040313381006018313249018024313127002006312989014020312863024036312773006026312679022024312551002012312427024042312353018030312241010012312107014054312031012016311897054060311807014020311677004006311533004006311393014026311293006010311153020024311027006014310931018038310831030036310729004012310591036052310507004040310397026036,
    325463014024325343006036325231018040325133020030325021006022324893008038324781010018324647014026324523006034324431006008324293006008324161018038324053014020323927006024323803016034323707004010323597002026323473034036323377004006323249002024323131006018323009018044322901018020322771010012322649020060322571002012322433026030322319008020322193020036322079014018321949012034321833014018321707002014321571006022321449018020321329002012321199004022321073004018320953054064320867032044320759008032320659010028320539022024320417014032320303014026320179030034320063018020319931006036319819010012319687004012319547020030319433006008319289024032319169014032319057004012318917002032318823010018318691010022318581008020318457010016318347002030318233014026318107020030318001006022,
    332903018030332791012046332687012024332561006008332417024030332303006014332191010012332053016028331943014024331819022024331711028042331613038050331523014020331391008032331277006024331153006018331027004016330907010036330821002018330689008014330563006024330439030070330359024030330241006030330133006016329999018020329873018026329761012018329627002012329503016030329393008026329269012024329143024034329027026032328919002012328781006008328637002014328513006030328421008018328291012036328177036066328093010016327967012016327853016018327721016018327599020030327479012014327343004058327251012026327127006036327011006012326881022042326773006058326707030034326609002008326479018024326351002018326257052066326171018032326063020024325943008014325807006042325697012026325571026036,
    340477004042340369012018340237024030340129040054340037012020339907036052339811006010339671002008339539018044339433034058339341032048339247010016339127010012338993006030338893016034338777014026338659010024338531012032338413010018338293004016338161006010338027006092337973026044337871002020337741010018337627006012337487002024337361006008337217002006337091006030336983006014336857006014336727030034336613018030336491008012336353008020336221002006336079022024335953004046335857022036335743004028335633008020335507012020335383028034335273008026335161010012335021008012334891006040334783004010334681012018334547002014334427002020334319012014334183006016334057012036333941018032333821036050333737020032333623008024333503014030333383014036333269002014333131008030333031010018,
    348097052066348011006020347887004012347771002008347629022042347539022024347411026032347317012024347197004012347069002030346961002042346873004018346739012024346639010012346501028042346393004006346259002018346147022040346039004012345923014030345823030046345727004006345581018020345451010012345311018068345259004012345133006010345011006008344873014020344749004010344621008018344497046070344417006012344291002030344173004016344039014044343939004012343799002014343661006026343547012014343411012022343309004018343177016022343061012020342929020042342821012020342691006042342593006014342467002014342341002006342197006014342073004028341953006010341813008014341681006020341569018028341447012014341311010012341179012024341059004024340933004006340801010018340693016030340591010028,
    355777006022355651018028355541008018355417010024355297010024355171022040355099010012354971002008354829004010354689012014354553028034354439004012354301006012354163006018354041002006353917004012353783014024353657020024353531026036353443010016353317004012353179022024353069012030352951022040352853014030352753004018352633004028352523020026352423018036352309018024352181012020352049008020351919010012351779018024351653008014351529022034351413014024351289004012351151006028351031006010350891008050350789014020350663014036350549012014350431006012350293054058350213006024350093014018349963004018349849022054349753006034349637026030349519010034349409002014349291012022349177006010349039004012348911006008348769010042348661010048348571012016348461002026348353014036348239002008,
    363061006058362977006010362863004034362753006048362657036050362561008020362429002014362293010016362177014026362053006016361919008024361793006014361663016024361549012028361481018026361357006016361223014018361091002020361001002012360869032038360769010012360637012016360541010048360439018022360317006020360193004030360071018020359981006026359869028042359761006022359657006044359549012014359417002024359291006008359147006020359017010024358909022042358811018036358703008020358573018024358447012024358327004022358219004010358079024030357989008042357883030084357817006012357683006020357571012016357437036066357353006024357229010012357107002024356981008018356869018024356749012054356663030038356567012024356443006010356311016022356197022046356093008020355969054070355891018022,
    370387012024370261112126370241006020370217024030370103018030369991006012369851026042369751040042369661012042369553004028369469018022369361046048369263006020369133004010369013010016368881018030368783006008368647004006368507006014368369030042368279008014368149004022368029018030367909040048367867012016367733006018367603010018367469032050367369022028367259002014367121002006366983014018366853006016366721006012366599008032366517004030366433004006366293014020366169004012366031022046365941028042365839012064365759014020365627012014365489018020365357012020365249002008365129008018365003014018364883008026364759042070364691008026364571012030364451008020364321012016364187006026364069004010363947002012363809020024363683008036363577004012363437002026363313004016363179020032,
    377617006016377491022030377371016022377287004010377173010024377059012040376969042052376889002008376757002012376633006024376511018020376393006024376307044066376237004046376133014020376001002008375857042044375761012018375631012016375509002014375373018034375259022024375157006012375043006016374909020030374797010022374681002006374537020050374447014036374333014018374203016036374093018024373969012018373837022024373721032036373613008018373487002014373357004006373213016018373091036060373003004016372877004024372763006010372637016024372511012028372413030038372299012014372167006012372067040054371971010028371857012016371737042060371669030050371573014044371471008020371341012018371213014020371083004016370949078080370897022052370801012036370693030066370631030032370511018026,
    385079002008384941020032384847004042384737014020384619004022384509024038384403004034384299002018384173014020384049012018383917006024383791006016383659022024383533016024383419010040383321026050383219002042383113030034382999012024382871002012382751012018382621010022382493014018382363010028382271032060382189040042382087016030381977012014381841012018381749008012381637022036381533008026381413006026381289012030381167002014381037010024380909008020380777020026380651006056380557006034380453006008380311016018380179010018380047012024379931032048379837012016379703018020379571002008379441010018379307012026379189010018379081006016378949004018378817004006378713020026378601018028378503006020378379022028378283006034378193030036378083006018377963018036377851022036377737012024,
    392599012030392477012026392363020026392269010012392131012018391999012034391889002014391751002006391627004012391487032050391397002006391283008018391151008012391019002012390883006010390763018028390653018020390539014042390491002008390347006012390211012052390113006038389999002044389911012016389783008014389651008012389531002008389401036046389297002006389171002018389057026032388937024026388813010024388697002014388567006054388483006016388363006010388237016022388117016042388009042048387911002006387781010018387677002006387551026036387437012026387313016028387199004028387089020048386987002006386851036040386747030062386677012016386543006026386429002008386297002006386159002014386039002008385897004010385771012022385657004006385531006028385417016054385321006010385193006030,
    400031002020399899012014399781006012399643004024399523004018399401002008399277004006399173008024399067004012398941028036398833024030398729002030398609002012398473004018398347006010398213006014398077010036397963010018397829020038397721002008397589002008397469020024397351006010397217006020397093006034396983014030396871010012396733100138396719014114396703006010396563014018396437006012396323026030396217022030396103004016396001028030395887004010395749018054395671006016395543038054395449004010395323054060395243008018395111002008394969012018394837024042394739008020394631002006394489012018394363004006394223018026394099024030393989008018393863008038393761018036393671006012393539002012393403010048393311020050393209032038393103006018392969012014392849002008392723014018,
    407263010024407137012016407023024036406907044062406817020042406717012022406633016028406517014030406403020044406309004018406177006030406093024030405991006022405863006008405719012030405599008012405473014018405341002006405199012022405073016018404977004006404843006008404779004040404671022028404557040114404533006024404431018030404321002036404221028030404113006010403979002014403849012018403721008036403607014042403499012038403391042048403289012020403159004022403061002018402943004006402817006030402697042054402601012030402517010012402379004024402253010024402133004006402043006010401903006014401773036040401669002020401537002014401407004010401311010018401179022030401077010024400949014048400853006018400721002018400597004010400457014024400339042052400247002014400123028034,
    414707002014414577030034414461006026414347014020414221020038414109022048414017002014413887024036413783024044413681002008413537014020413417012026413299054112413263004030413141002018413009018024412891010012412771022036412667050072412591012018412457006024412333006010412211002008412067006014411941006026411833008050411739004012411611002006411479012024411371008038411259028052411167026030411049018022410929024054410833024066410747002012410629022030410507006012410387006014410257022024410141002008409999010030409897004012409769008012409657034036409543030036409429004012409289002038409177010040409081018040408997010024408869042044408763006010408631006012408497036042408389014024408263008020408131006038408019022030407899018024407783006008407639012018407509012018407377006024,
    422137004046422041016022421913030060421831016060421739002044421633006010421501016058421409008014421279024034421163014018421033004016420919010022420803006008420677006014420557012014420419002020420293014020420163028030420041006032419933020026419821006010419693008018419563004016419429014020419303014026419189002012419057002030418981006012418843006018418709012030418597004006418459012034418349002008418207012052418109020048418009018022417881002018417751012022417631012018417509002014417383036054417293018024417173008014417037052060416947010016416821012018416693026068416623006036416513018030416401006012416263018028416167034052416077012030415993006018415861012018415729030054415631012020415507010016415381010028415271002048415189012024415061008012414929020030414809024048,
    429587002012429469018028429349012018429227014032429109010018428977030040428873026078428801006008428671006012428531008020428401010028428297002006428167006010428047036046427949002008427813036046427723004010427597022024427477036040427369010012427249030034427151018030427043024026426917002014426779008020426661030036426551002012426421006048426319012034426211018022426091012040425989018022425899004012425779004012425641012040425533016030425423018020425317012016425189008018425059012024424939022028424843006018424709018020424577020024424471010022424343008054424267004006424139008018424007012020423883004048423779002012423649018048423547010012423427004012423299008024423173006018423043010018422911012016422797006030422701006010422567006014422453006026422369008024422249018038,
    437351006012437219018024437093018020436979014020436853018036436739002018436607014020436477004006436343014056436253020026436127020024436003010024435893014020435763006016435661018048435571006012435439012042435349010022435221002026435103004006434977004012434849008018434717002026434597014050434501008020434383004006434243006018434113004028434009002020433877006012433759018022433633006018433501006012433361008012433229012020433099018024432983006020432857012036432743006038432637022024432511016028432391010022432277004010432137002006431993008014431867002014431729002030431611006010431479034042431377004022431267002020431141006012431017004012430883008014430747004006430603046060430513004030430393018034430277002012430139008054430081010012429953018020429827024026429727004006,
    444887006014444767024026444649022028444539008014444401002020444289004018444173006008444029014018443917022024443791046060443701010030443591012018443467022034443363006026443243006020443117006012442979008012442843018036442733014020442609010024442499002018442367030032442283008036442171006010442033028036441937016034441829010012441703010034441587020026441461018038441361042060441281026038441187004006441053020026440941012018440809012022440683028034440569010012440441002030440339008032440221006018440087006014439973008018439849004012439709014020439583018030439463008030439349008018439217036056439123010018438989018020438887012026438761008032438661006010438523004010438391010018438259012022438131002012438001016028437881028042437771038048437681006012437543014044437473024028,
    452279014018452161010030452041036042451933004006451799024032451679002012451541006012451411028030451309004022451183018024451069024028450949022042450841006018450707012020450599002018450481006012450343006018450209008014450071006012449941010018449807014026449689004010449567002024449441018032449381018030449261002008449129002020448999004012448873006010448733008036448631002036448531030066448451068080448397024054448313008038448207034042448141016018448013014018447893008014447779012014447641036042447541028030447451012016447319004012447179014018447053014026446933018036446827012036446717014036446603006044446503030046446401016040446293016030446179010012446041012040445931006012445799008030445691008012445583006014445447006016445321018042445271008012445141016028445021010012,
    459631016018459509012014459421006022459301012016459167002014459031006016458917004012458791006016458663006020458531002012458401006048458323004010458197010022458069050054457981006028457871018032457757032042457651010018457517030036457403008018457271006008457153030036457043006014456923026036456809002012456697030040456607004006456461038042456353014024456241042052456151016042456047014044455953016024455831018032455711006026455599004028455479010012455339002014455227006010455099024050455003008030454889002018454759004018454637036042454541002006454417034036454313018038454199012014454063016046453961016022453833014018453703004006453571028030453451010076453377002044453289004012453157004024453029024044452923030034452813008018452701030058452611018022452497022024452377016024,
    466787014032466673044050466573006030466451032066466373036050466283020038466171010012466043018026465917012014465781016018465649010030465541010040465433030036465319012018465209002050465107012026464993006014464857022040464747002006464603014018464479004042464381002032464263016018464137004006464011010022463889002018463763018024463649014030463537012042463457002026463343020044463237010012463103054078463033060070463003028030462899002012462773054068462697016022462571006018462443024038462337024036462221018042462113018036462013028054461917004016461801002018461689004018461561008020461443024036461327006032461207026032461093008026460973006008460829012014460709002012460609010018460477054066460403006014460297004040460189022028460073006008459929008032459829012018459703046060,
    474343004016474211012030474101018026473981006018473861006026473741002020473633014026473527004006473383028036473287006024473159008014473021006068472939024054472847012036472741010022472639004030472523018020472399012022472289012020472163026030472057006010471929002014471791012026471673004010471533006020471407032044471301012052471217024036471101036038470999008042470891012036470779004012470663006026470539012040470429014018470297002006470153008014470021018038469907012032469801010022469673014018469561022028469457030044469367002012469229008012469099022028468983026048468883004006468737002024468619004022468493006016468359012030468253018024468133004018468001010018467869010012467729008014467591020026467473004006467333020038467237002024467123018024467009008012466909004010,
    481633006018481513018036481417016030481307036056481211020038481141006012481003006018480881030038480773014030480661046052480569014018480451010012480341002008480209078090480157010012480017002006479881010022479753008018479623006016479497012016479371006016479263004024479137010016479029012052478967024032478861010018478739002008478603024028478481002012478343008048478243010016478111018028478001038062477913028034477811010012477677044050477577016042477469028042477361022048477277016036477163046058477073004018476977004012476851012018476719018024476599004012476479028034476363006018476243006036476137006030476029010012475897006010475763014026475639010030475523006026475427002014475289008012475151008018475037014036474923008014474787022024474671036038474571010012474443036048,
    489133024028489011008032488893004016488759020032488639002012488503010036488399002008488261002026488149004012488009002012487891006042487783006010487649002008487507054082487447010016487313036050487211002008487073006020486943004006486797020024486679004018486559010024486433010016486323006008486181012022486061010030485941018036485827004006485731022046485647010024485519024048485423014024485311036040485201006008485063018038484951036048484867060084484829024038484733018030484613008026484487002006484361008012484229014030484111006012483971020048483869014038483761006012483629014020483499004024483377012020483251030038483139024028483017014044482917024030482803016024482683004006482539030054482441042060482351008020482231002012482093006008481963034054481867012016481751002018,
    496579004030496471006010496333006010496211018020496079044048495983024036495877016022495751006018495619010018495491020036495401012020495277012024495151010030495041002026494917010016494783006020494671006016494539022024494413028030494317010024494191022046494093008014493973006020493859014018493733014044493627016030493523008018493397002006493277002014493147012022493021006022492893008018492769012030492659012014492523028040492413008018492299020078492227024026492103010124492083020030491977006030491857010016491737010036491627006012491497004006491357014020491261012018491129008020491003036038490891022030490769002014490643018020490537004006490393024028490277006032490159010024490031002026489913028030489803014020489679010012489571042060489493036046489389018020489257006026,
    499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499853026030499739008042499633004016499507012016499391006012499267010016499151006008499027006012498907016024498781006010498643004010498523004028498401002008498271030060498181028046498103016040497993006020497869004030497773028040497677012024497551006010497411006012497291006012497153018024497041006010496901012018496789024028496687016024] : List ℕ).flatMap (fun z =>
    (List.range 64).map (fun i =>
      let v := z / 10^(12*i) % 1000000000000
      let r := v/1000000
      (r, r+v/1000%1000, r+v%1000)))
  refine certified_band 76 707 250001 500000 ws (by decide) ?_ ?_ hm hl hu
  · unfold ws
    decide +kernel
  · unfold ws
    decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 70000000 in
lemma band_8 {m : ℕ} (hm : Even m) (hl : 500001 < m) (hu : m ≤ 750000) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ p : ℕ, p = r ∨ p = s ∨ p = t →
      p.Prime ∧ m < 2*p ∧ p < m ∧ ¬ (p : ℤ) ∣ (bernoulli m).num := by
  let ws : List (ℕ × ℕ × ℕ) := ([
    507421010040507313004016507193004024507103006010506963020030506843018030506729002014506593006016506459002020506327002006506183018030506083018030505961008018505871006036505763014018505657006012505523014036505409002020505279004022505157002024505033016018504901028036504787010012504661006010504521002006504379010024504269020030504149002008504017030044503911016018503779012024503653010054503563030036503453030048503389018024503267020030503147012050503053024070502973030044502883036038502771010016502651018036502543006010502409012020502277024044502171010046502081006012501953014018501827002014501703004016501577016024501451012042501341002026501217006012501077012026500953004024500831008030500719004010500587016042500483018026500363006026500239010018500111002008499969004010,
    514873016030514769014024514651018030514543018028514453046060514361018038514247002024514123004024514009004012513881018036513767002014513631010018513511018022513427004012513311002008513169004034513053006014512927002032512821022028512711002006512573006008512429014038512333020056512251018036512137010030512021026038511939022024511831012028511711012046511631002038511519004022511391018026511279010018511169002008511039018022510931010012510817006010510691016018510581002008510451006012510311008020510179020024510061006012509921018026509801032036509689004010509549008014509413004016509287006010509149054072509071016030508957004012508817024030508709018062508621016022508499014018508367006026508259012014508129030042508019002014507883018024507757022024507641026032507523034048,
    522281002008522157004010522017020030521903020026521789002020521659010012521537002014521401028046521309008020521177002024521063044056520967002014520853014036520747012016520633016046520529018020520411012016520279012018520151042062520063004010519931012016519797006020519691012022519577004010519457030042519349004010519217010012519089002008518953028030518831032036518717012020518587010024518467004006518341046048518239010022518123006008517981010018517861012016517733006014517619018020517547002006517403008014517303034040517211006018517087004042516991012052516907004024516793018028516673006016516539002024516431002006516293026030516179014020516049004028515929012022515813026030515701036040515597014024515477030042515371006010515237042056515153020038515041046048514939010028,
    529637012020529519012028529423048066529349008032529229008012529097006020528967004006528823010040528719044060528629002030528511016048528413006020528289010024528163004028528041002012527921008020527803006016527671028030527563018028527441006012527333014020527203004006527071010028526963030034526871038042526763014018526667012014526543028030526423006018526291006016526193006020526069004018525961018022525839030032525727004012525599008042525493024036525379012018525253004046525157006010525029014072524963006008524827004030524707024036524593006040524509010012524429024068524351002018524221010022524099014020523969018028523877026030523763008014523631006008523487002006523349002008523207006012523097012032523007014024522881002006522763024048522659002014522521002020522391018022,
    537041026030536923006010536791010012536677010022536563030046536467012024536353004024536227006016536099002012535973018026535859002020535741010016535609018028535489010022535361026030535243030060535159010022535033004028534943006028534857026032534739060072534671026036534571006010534431008042534323006018534211018030534091010022533963006008533831006026533713006010533573008020533453006056533371018028533257004006533111018038533003006008532867040052532781002008532639024030532529002008532391012026532267010016532141012018532009018024531901010018531799022024531673016028531571010018531457024040531347006012531229010024531103018030530983006034530869028042530767006030530653006016530539010028530429014018530329004010530197006012530063024030529973006008529829018042529741006010,
    544273004006544129004010544013008018543929038042543827014026543703004010543611006026543497006012543383024044543289010018543157004006543019010042542939008012542821010016542713006010542579008020542447014020542323048078542281012018542149004018542021002006541889012038541777004022541657004012541523006008541381010036541267004016541133008020541007020042540901006060540809014042540703010048540613006016540509002008540383006008540251018020540119002020539993048068539921026072539849014032539743018040539639002014539507002026539401046048539303006008539159008012539039008050538939004048538841030036538751012020538621028030538519004010538399012024538301002008538163036038538073006020537941050060537853024030537739004010537599012038537497030050537401002012537281006026537169012022,
    551959004022551843006018551723006008551581006016551461022028551339008024551219012014551099008014550969004024550843016018550721012036550607002014550469002020550351018028550241026038550127002012550007002020549877006034549767050066549683008018549551002018549431012018549319004012549203018026549089002008548953004010548833004010548693014026548567012024548459002030548347004016548213008014548083006016547957042046547871018030547753010016547627012016547499002014547363006010547229008012547093004010546967010040546859004010546719012020546613004006546467012042546367006024546263020026546137012014546019012028545899012018545773016018545647004016545551028048545449024028545329042058545257010034545141002020545023006010544889008014544757002014544627004024544501012016544373026030,
    559219012024559099024034559001048050558913018024558787004006558643018040558539002024558427004030558307012036558241010012558109004012557981006026557863028036557747012014557611022028557489030032557371006052557281022028557159038042557069018024556987012030556867016024556753010016556627012024556513006024556403038056556321006010556181030038556067002026555941012026555853004018555743018024555637024034555521002036555419002020555293008014555167042054555091006018554959010018554839004010554699008012554569004028554447006020554347030036554237026032554129008038554017034060553933028030553811026038553703024030553583006008553439008018553309042054553211018038553099004024552983008030552883004016552749002008552611038048552523004030552401002068552317024036552217022024552091012016,
    566557006010566441002012566311012036566231002042566149012024566023024034565909010012565771016022565651010016565559008012565427002014565289014030565177006012565049008020564919004018564793004034564703006010564607010036564497026036564401006008564257012014564127006022563999014018563887010042563777032036563663060080563593006030563489012014563359018042563249014038563149004034563039002008562897004012562763018026562651012018562517002020562399004010562259012014562129018040562021022070561943004018561809020030561703010030561607060096561551002008561419020042561313030034561199030052561101002008560969008050560893004036560783014020560669014020560543008018560411026036560299012018560171002008560029010018559907006032559807006024559687016022559583008014559459010024559357010012,
    573901028040573791018026573673006018573557012014573473006008573329012014573197050056573109010034573007024040572941022028572827006016572699008012572587010012572449012022572321002008572179004028572063006024571939030034571853008014571717004024571589012014571453018024571331008038571223006008571093006018570967024034570859022028570737006044570637006012570499010012570359014020570233020096570191026030570079004012569939018044569843008018569711002006569573006008569431016030569321002048569263004006569161028036569047006010568907006014568807016024568699010024568577032042568471010022568367020024568279010024568153010018568019008014567881002018567779014032567661006012567527002006567389012018567277042046567187022070567107014036567011002020566879032060566791030042566693008014,
    581429014018581303008020581177006020581047022024580919008020580813024030580691002020580561016046580471006016580343014018580213006018580081012052580001030032579883010024579763010016579643010030579533006008579409018024579287024044579179018020579079004028578957002014578827012016578693008026578573008014578441012026578317010036578203006010578093024038577981040048577879018022577751006030577637002030577529002008577387010012577259012020577147004006577007002026576883006016576769018022576689012014576551002026576427004012576299014020576167012026576049040052575963024038575849008014575711006012575593018030575489014024575369002032575261042056575177026036575063014024574939010024574813004046574733008056574643014024574529014018574429004010574297010012574169012014574031002020,
    589109002014588977044050588881012030588767006012588647002020588517004012588389008014588257020036588151016018588019018024587897030036587789024038587677010016587551012028587429008012587297006044587189012030587107010016586973006008586841008030586723018046586627004006586493006008586349012014586213024060586123006016585989008020585881002008585737006012585601018042585493010024585383008030585269002014585131018032585043006018584911006012584789002020584659004018584531026030584411006018584279002024584167016036584081018060583997014030583879024030583783006018583657012016583523014020583409008012583279012022583153016018583019002012582899032038582793016028582677012014582541010022582427006024582299018020582167006014582031006036581921020026581797012024581687012014581551006022,
    596503004034596399020024596293024048596209018022596081002012595949002008595807010036595709002008595571006008595451002030595333006018595201006028595087006010594953006008594823004006594697012024594569002008594427022030594313016046594211016030594103004016593977010016593869030034593777006062593689018022593573014024593447002026593321002032593227004006593083028036592987006016592861012016592727014020592601008020592483006024592357010012592219004018592087012034591973046054591887006014591757022034591659014032591553006028591443014026591317002024591193040066591113014018590983004040590899022024590771026038590657002012590543024030590437052100590389010018590267002012590141012030590027006014589903018030589807004022589681030036589583008018589453018028589331018026589231010012,
    604063006010603923008014603791002026603667012022603557006012603431012026603311008038603227030056603131002018603011002012602887004022602759014020602627012020602501012020602383018028602267002012602143010036602029004010601889008014601763008038601651018036601543046048601439012018601319014020601201006018601067012026600961012018600827006014600697004006600569008032600463006024600361006010600233006008600091010018599959024034599843014026599719022040599611012018599491022028599383004016599251022030599147002006599009012014598903028030598789010028598669012018598537004034598427012020598303004030598193026036598079014020597967030040597889010012597769012034597659012014597523016028597403004006597263006008597137032072597059014068596977006010596861002018596741008026596623010030,
    611419022030611297026036611189018024611069002012610933024036610817006012610681018022610567012016610447010022610327004012610187006012610063018060609989002008609859018028609743008014609619022054609527006014609407014030609289018024609179020030609067004012608947006030608831012020608701036042608593016018608471012026608347010012608213056060608131016030608011018022607889020032607769044050607667002014607531018042607421002050607337002012607199014020607093004016606967004030606847010016606743014048606653006020606559010022606433010016606311002012606173008050606077002006605933014020605809028040605707012072605629010012605497006012605369024032605249008012605147020026605023016028604907024032604787014024604661036038604547012032604427006014604309004010604171018052604073098116,
    619061006018618941030038618833008014618703004016618581006008618437002026618337010012618199028030618083036048617983046048617879008038617767010024617647004010617521010016617387014024617269004024617147006014617011016028616897012036616787002006616643026030616547032042616439020024616327034040616223006020616103008014615971026032615869014018615743006008615607010016615479012014615343024036615229004024615101002006614983036048614881012028614759014068614683004010614543018020614413004024614293004028614179004040614101012028613981012018613861022028613741006018613609024028613493006014613363004018613231012016613099042054613007002006612869008020612737014026612637006012612497014056612401006038612307010012612173008020612061006010611921006018611791010012611657014036611551006010,
    626363014026626239012022626117030042626011022040625909004018625777012034625663034036625609012018625477006012625351016018625231006022625109002020624977006020624847004012624727004010624599002008624479008018624347044054624251008020624119014020623989018042623879002014623767004036623677004006623531006032623423008014623299004022623171038050623107064102623057002014622927016030622813036048622723006028622613006008622477004006622337014030622243004006622123006010621997012022621871012022621757012022621641030038621527014056621451010022621359012030621239002020621133006010621043016040620933014024620821006010620689004028620569010034620467024040620363014020620237002014620099012018619979002008619841008026619739002014619607006014619471006040619373018024619309004022619187002020,
    633487010072633407020042633307010030633197012024633079012054632987006014632857024040632747026030632627002020632501002020632381008012632257010016632141006012632029012024631927004010631789028030631667012014631529002008631391008018631271002020631151002006631013026048630919022048630841022030630719014018630607006052630521002008630391042060630307012042630197032050630101006026629977010012629857004016629737006010629611006012629491018022629381002020629249014032629137006034629023006036628921016018628801010018628687012022628561022030628493006054628399024028628289012030628193014020628063030034627947006014627811030048627721012028627619018024627491020050627391042058627301028048627197020030627089002012626959004028626837024050626749012022626629034054626533006048626443034046,
    641089004012640967006026640853006020640727006014640589024032640477006022640363006048640267012036640153010040640061008038639949010034639839012014639701002012639563008014639433006018639299008012639167002014639053030038638959012018638839018022638717002050638633030036638527040054638431006022638303014024638177002024638059004022637933004006637831010042637727002024637601002006637463008026637337002012637201028042637097032042636997004006636851012026636763010018636631022042636541006012636407002014636283004018636149044062636061010012635923016036635813008024635689018022635567032036635461010022635333006014635197006010635057030062634969010034634859002012634727014020634597006012634471012022634343024030634223014018634091006012633953008014633833044050633739012018633613010016,
    648437012044648331010012648217012022648097004010647963024044647861030032647743004010647617010024647489014020647359004012647219042044647131016030647011022028646889008020646757014024646643026044646537006012646411010012646271002020646147010012646013014026645889004012645751012036645647002014645521006008645383014026645257056072645187046070645149030038645037004012644911012022644789008012644671016030644557006012644431012016644327014026644201026038644101006016643969022040643859014020643729022052643691002006643547006020643429010024643301002068643217014026643099022030642997012024642871006010642737002032642623050060642547010016642427030060642359002014642241006012642113008020641981030032641881010016641747002014641623010016641521028030641419018022641299018028641213014026,
    655847002012655717006010655583014018655471018036655357016022655229012014655103008018655003010018654877012040654767012014654629042050654541012030654421006018654293008014654169018022654047006020653929012022653801018030653707004006653561002018653431030042653321018036653207002036653113004030652991006008652849004022652747006012652609012018652493006014652357004012652217012020652087030034651997022036651881020032651767002026651641006008651503006014651401036038651293030038651181010012651043024028650933020038650827006024650701058060650623004046650537006012650401012048650317010012650189024038650081018026650011006048649907014030649799002014649661036048649559008014649423004034649307014054649217044056649123018024648997004010648859004012648719012044648619010012648481028082,
    663283018036663167024036663053018044662951002006662833006010662693020026662567024050662483008030662369032038662267014020662141002008662003018026661889008020661777046072661697024044661607006014661481002032661361012032661253006014661117004022661019008030660899002018660769018022660643016018660509012020660377002014660241010030660119012018659999002014659873008026659761022058659669002020659539024030659419004018659299018028659177012044659069008032658963006016658831006010658703048050658601006012658477010030658367012024658247006014658117006010657983018060657893018036657779014030657661042046657557024026657431008020657311002012657187006010657079010012656939012020656819014020656737004012656599004010656483036044656389018034656273018024656147006024656039024038655943018044,
    670249012030670139008038670039010012669923008014669787004052669689012018669577030034669481046070669419014018669289012022669173008068669091016022668963026036668869004010668741006020668623048054668533006010668407010064668347060070668273030074668243030060668153006026668047004022667921028042667819010018667691006008667561016070667487014020667363004016667241002032667127002014667013006008666871018030666769004042666667004016666541016018666439022028666329024074666269008032666173014018666041026032665923024030665813030044665723024038665617012016665501002006665369012018665251016028665131010022665011006018664879012054664789004010664687004006664549012022664421006020664289030042664199012044664091008018663961006012663821002006663683026030663583004006663437026080663371036038,
    677681002006677561002026677461010012677333024038677231002008677111002008676967012014676829030032676721006012676589008012676493030080676427036042676339010024676219022034676103008026675979028030675877004012675739004012675617012026675551002008675413006036675299014020675187010034675079004018674953004024674831002006674693006008674551012052674461022040674363008030674249014020674117006014673979012038673879012042673787006014673649018020673573006036673457002012673327012022673223018024673117004012672977006042672883018030672767012014672629012014672493006028672379060064672293018024672169012024672041002018671911006010671777002014671651030050671557024034671443024028671323016030671201018032671093030038670987004016670853014024670729010034670619008020670493014018670363016036,
    684989012030684869020054684773018020684643004040684557002012684419008014684287002006684157006034684053038056683957026050683857004006683719012018683591006012683489014024683377004024683251006022683143006016683047024036682933010018682811008090682763014026682657016022682531016066682447016024682327006010682207012022682079062068681997004012681883016030681763010018681631016042681521002018681403004006681257002014681127010024681001010018680881036048680783020026680657024050680567002020680443010046680341006012680213024036680107016022679999004028679883008014679751002030679639030042679531006030679423010028679309010024679183024036679067020044678959012030678859012024678739010018678607004024678479002014678341002026678217004012678077024026677953006030677857034070677791022036,
    692441012018692309018024692191030048692089010028691973006018691843028034691727002012691591040046691489010042691399010034691297012036691181002008691037014026690919010034690841028030690719002038690611018050690511022030690397010022690271010022690143020044690073016030689957002006689827004024689699014024689597002006689461006048689357012026689233004024689107006024688979020042688871018036688783016030688669010028688561012030688453024058688379014018688249004028688139008020688013014018687901016022687773006014687637004010687521002020687397006016687277012022687151010012687023008018686893004018686789008012686669002018686551012042686449004024686321012018686197004012686057030032685939024030685819030040685753006028685631006018685511002008685367002014685231016018685109014032,
    699817006046699757004010699617014024699493018028699373006010699241012030699119014032699001006036698899004024698773006048698669032044698567024074698491016030698371016022698251010012698111060072698053024030697937014030697819012058697727002006697603034040697513006010697397002012697261006010697133008024697013006020696887002006696743014020696623006030696503014020696373006030696257006014696119030062696077002006695939060080695873006008695743006028695621006020695503006058695411030036695297012026695171036068695087002012694951006028694829002038694717004030694597012022694471010012694333006016694201006022694081006010693967022052693877004066693793006016693659002018693527002006693401002008693257026060693167002012693041020038692927002006692789032062692707004010692567014024,
    707299022042707197022052707099012018706973014026706847036050706753004010706621010012706487012020706369004034706253014030706133008018706001002008705863008020705737014026705613018030705521012038705421006016705307010082705247012022705119008018704999012014704861002006704731016030704617030040704507014020704393006026704279002008704141012020704023004006703883014020703753010036703663010016703537022024703471018028703357022036703249018028703127012014703013020026702893020044702809008018702683018024702557030032702439012030702341006008702199004012702067010034701957006012701837026044701731010030701609002012701473006016701341016018701221006036701117030042701023010024700933004016700801010030700681022036700577014020700459012040700361002006700223006014700087012016699953008014,
    714577024042714479002008714349012028714247010036714163006036714061012046713957024030713863010028713743004010713611016042713501008032713407004010713309002020713189002038713077030040712967006014712837004006712693004018712561010012712429004018712319002012712183016036712067026042711967006016711839008020711709004018711577006012711437026042711329024042711223036064711143020030711023018026710911006018710779012034710683010030710569004030710449010024710327014024710207012014710089030100710053028036709957006010709823008020709691002012709561028042709451002018709349002032709237034036709123016018708997046060708923014020708803020036708703030048708599002042708493004024708371032066708287006024708163016036708053008038707951002006707813014018707683006028707561002012707429002008,
    721961018030721843006016721709024030721619002012721499030048721397042054721307012014721169008012721043008014720913018030720793036054720703040060720611006008720497030050720407006032720301010018720193004018720059030032719947004012719821012018719723008026719597002036719483020050719393020026719281016052719189008014719057006014718937006036718841006030718741006018718633024028718511002030718391020032718271032050718171012016718043006008717917002006717803008014717683014036717581008012717443006020717331010066717259012030717139010012717001010046716899018030716783006026716659004012716531012018716399012014716279012020716161010012716033030054715943018020715811006012715679002020715571006008715439002014715301002012715171018022715069004018714943004006714797012030714677014042,
    729503008024729389014024729271022030729173014018729041018032728953016018728831006008728687012014728551006010728417006020728303014030728207002054728113016018728003014024727877002014727747012016727613008020727499002042727399010028727297016030727183006018727049012014726911006012726779008018726647012032726527006032726413006018726287002014726149008014726013010030725909020030725789012018725663008024725537042050725437010012725323004018725189012020725111002008724991002018724879022024724777004006724651070072724573010024724447006012724309004022724219040048724117004006723977020024723851006008723721006018723607010016723479012014723353008026723227030032723109004010722971006012722849032050722749034042722639024030722537002026722411006020722299012018722167006046722069008024,
    736843004024736717004024736607032050736511066096736469002042736381006018736249010024736121026038736007006020735883018036735781028040735673016024735557014060735467006012735331006010735193016018735071002012734933008020734803004010734663024030734549008018734429002014734303026044734221012042734113018030734003014018733871008012733751002006733619020032733511006008733393006016733273004010733133008014732997006012732863014026732749012020732631022042732521012020732439010022732311012020732211006018732079018022731957024042731869012024731741020026731623016028731509022030731389024058731299028034731183006008731047006010730909004034730799012020730669010058730591012028730469018068730399022048730297024042730199018038730091020048729991012030729877030036729761018026729637006012,
    744019024052743921002012743791012028743671018022743549002024743423024084743363014038743269004010743131006012742999028048742897012016742789012028742723034036742607012050742507006012742369012024742243010034742127024026742031006026741913016028741809018024741691018030741569024030741479012014741343004030741233020050741131006032741011020032740891002006740749052100740737012064740653006018740521006012740387036042740303018020740171018020740059028040739967002044739859002050739777010022739649044050739549004030739439024030739331006020739201016040739099004012738961016028738839008012738707006014738589034054738499010024738379004012738247016054738151012022738043010028737921006008737797004012737657006026737533004030737413010018737293016034737183020024737089022030736973014020,
    749899010024749899010024749899010024749899010024749899010024749899010024749899010024749899010024749899010024749899010024749899010024749899010024749899010024749899010024749773006030749653006024749543014044749461006010749323016024749197012022749081002012748963010018748831018030748717006012748603006010748471010016748339004022748211006008748093040076748021018036747919022034747811016018747679034052747583004016747451006012747323020038747223016036747107006032746989048060746899004040746791006016746659012018746561002036746483014020746353010018746231002012746107010022745981012018745859014044745751002006745621010028745517012014745379012018745273028034745181006008745037014030744949010028744829004030744721006018744607030034744493010018744377012014744239012014744113014024] : List ℕ).flatMap (fun z =>
    (List.range 64).map (fun i =>
      let v := z / 10^(12*i) % 1000000000000
      let r := v/1000000
      (r, r+v/1000%1000, r+v%1000)))
  refine certified_band 76 866 500001 750000 ws (by decide) ?_ ?_ hm hl hu
  · unfold ws
    decide +kernel
  · unfold ws
    decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 70000000 in
lemma band_9 {m : ℕ} (hm : Even m) (hl : 750001 < m) (hu : m ≤ 1000000) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ p : ℕ, p = r ∨ p = s ∨ p = t →
      p.Prime ∧ m < 2*p ∧ p < m ∧ ¬ (p : ℤ) ∣ (bernoulli m).num := by
  let ws : List (ℕ × ℕ × ℕ) := ([
    757171010030757067042044756971048068756887032036756799030040756689014020756563008030756443020024756319004012756199028048756097004030755977034046755879020024755791018022755663018044755561006008755437004012755309002008755173030040755071006010754931006008754811018050754711006012754577006020754451012032754333004010754207004010754067006014753937004010753799004012753659018020753527020042753427010012753307022034753197032060753139004022753019004012752911018022752821010012752707040064752627012024752527042054752431016018752303048056752207044056752117020032751997012026751871008030751753006010751627004006751481042048751379032044751273004018751141006010751027030034750917012026750791006012750653008014750517004036750413006024750287024026750179024030750059018024749941030052,
    764593018030764471030050764369012030764261012032764149022040764051002008763907006014763771016030763649014024763523026036763409008014763271032036763157002026763031008012762913004006762779012030762659008062762577006022762479012020762373006016762241012016762121066090762061040060762001006016761869010028761773004006761633036038761521010012761389004010761251010012761119010034761003006020760891006010760759010024760649008044760561006018760433014020760301020042760211018020760079014024759961012046759881012030759763034036759653006020759523024030759401030032759301012028759193030036759089014024758963006008758827010024758707004006758561012018758441008012758323016018758189012014758053018030757937006014757829050074757751002012757633018028757517026036757417012016757297010022,
    772001002018771889010028771769012040771691006012771553016030771431006008771301048058771217010016771109034054771013006018770881016028770771018030770657006012770533004018770401016036770291018020770183008024770057002012769919008024769807030064769729004010769589002008769463006024769357030054769259002014769123024028769003004016768869012054768773014020768643010028768563008026768457004022768329014018768197002006768059014042767951006062767869012040767761012022767647030034767539010012767399024044767293016024767167036076767111020036766999018030766891010016766757006012766637002014766501010030766387006012766261012016766127036042766021018028765899008014765773008050765673034054765577004010765439022028765329024050765227002014765097006012764971006018764839010018764717002006,
    779353004024779239010028779159014030779063006018778933018030778819012028778697002012778559008020778439030068778357004006778237004010778123030040778027022024777901010018777781006036777671006012777571012018777463010016777349004024777221020026777097006012776983004018776851010018776719010030776599028052776507006014776389012040776287030040776179004022776059018040775963024040775861010028775741016036775627006012775507006010775367026050775267006042775163026030775043014020774919010012774803008018774679012024774577006012774439024028774317020026774199018024774071002012773953034036773837012026773713006010773603006008773501032036773393014024773273014026773147006012773029010028772909004012772789054058772697006024772573018046772477016040772367012014772231042048772127012020,
    786673018024786547004006786431002018786311008018786179018032786059002018785947004016785839018022785717014020785597026030785483018020785353004010785219002008785093008014784957004024784831006010784697020026784573004010784447004010784309004012784171010012784039022042783931022078783869008062783799004030783701002006783557012014783421052066783373006034783259010024783143006008783019004024782911010030782791048058782707004016782581030060782501018038782387002006782251012016782141006008782003006008781889008030781771028030781661012020781531028036781427006026781327024030781211006018781087024030780973018030780851002018780719002014780613018036780499024054780401020032780287036056780191002020780061058066779983010046779879008020779771020026779659004034779543018020779413064076,
    794063008014793927004012793787002026793673018026793553008038793439008014793333004010793207022046793123006016792991052078792919010022792793004028792713018038792613016024792487034042792397016046792293006008792151012028792061006012791927002006791797004006791663014036791563006010791431012016791317004030791209018024791093006018790961006008790819012024790697006012790567016022790451008030790331002020790201018040790093006028789977002026789851006032789749044074789671002012789533024038789419024054789331012036789221006030789137012032789017012014788891006012788761018028788651008026788531006018788399014020788267020042788159008014788027006014787903004036787817006020787711036040787601008020787469008014787333004024787207010036787091008032786979004042786887002014786763040060,
    801461008026801337004012801197020050801107020030801001006010800861012018800731010012800599022024800473004010800333018024800231006012800123008020799993006018799859014032799741012018799619002014799483006024799361002008799217002006799103044048799003018028798887024036798773008026798647002020798527006042798443008018798319012054798221002006798089008012797957020030797869018028797747020026797647034042797539010012797399018030797287022024797171030036797057006020796951016018796819028030796699010012796591028042796493024038796387004022796291012016796181008012796063004028795941002006795803024026795709004018795581008020795461006018795337006012795239012014795127012022795001006022794879002008794743006036794669024042794587006054794491018040794383006016794249078092794201002006,
    808777012016808681012018808559020030808441018040808363006010808237024030808147006022808021018060807941002008807817052054807733016024807629008018807509002014807371008012807241010018807119008032806999012018806917012024806791010016806657014062806581028058806503010018806381002008806269022028806153006024806033008018805901012032805811032042805703008020805573010016805451012020805331002008805187026032805067006014804929012014804829004018804697006012804577004012804443006030804329008012804211028048804113006014803977010012803849008018803731010018803623006028803501012018803393006024803287024036803171018036803059028034802951018028802829002044802721008012802597006012802463008036802357030064802279004018802177004006802031006042801947002012801817016024801701006008801571036040,
    816163006028816043004034815933006020815809010012815669002012815533006010815413004018815279012038815173024036815063060078814991038042814889012014814763008020814631002012814531006012814403020044814309018028814199012014814069012028813971020026813847016024813721028046813623024054813541018036813427016066813343018024813217004010813083006008812939024030812849008020812731028030812633006008812491010012812353006010812221012028812101028036811991006020811879018040811771006028811649002018811523030038811411018030811297040054811207024034811099024028810989048050810893014020810769022040810659012038810581002006810437006020810307012036810191002018810059012020809929052054809833006010809707012022809581006022809453008038809339018020809213018026809087006014808981010012808853014066,
    823601018020823483006016823351006022823243018028823127002026823013020038822901006048822803018020822683008014822551002006822407024026822361018022822233020026822113018026822007004006821861008018821741006012821603038044821497010022821377006034821281010016821153014020821039014018820909012018820789004048820691020032820577020032820459022030820349012018820241002006820117012016819991046060819913024030819799012024819673018028819563020030819449008014819311006008819167006020819073010028818959004010818821006016818707010016818579002024818453020056818359012024818231008018818113010030818011006010817907006012817777006010817637014032817519010030817403006030817303016018817169014042817081006012816947014024816821018020816691012018816587002006816451018048816353014024816239012032,
    830729012014830597020042830497006016830363020024830237020030830117014026829993010024829867010016829733024056829657030036829547014054829457006012829319030080829289030060829229008020829111010012828977024036828871010018828743014044828643006030828523024034828409022040828349012022828221018056828169030040828059008012827929012040827833004010827693006026827581010018827447014026827347022042827251018042827143004018827041022046826967012030826849018030826729024030826607006014826499042050826403008050826313020026826193008018826087006010825959002012825827002030825709024030825593018020825467012024825353008036825241006018825109022052825029018020824899012022824773004006824641006010824513018026824401012018824281006058824189002038824077004022823969012024823841002036823729012018,
    838043020026837937006042837833014020837721010016837611008020837503006018837379030034837283010024837157034046837073004006836951020066836873006008836749004012836609002014836497004012836369008018836239004028836117014020835987006010835859038050835759030052835663010024835559032044835453006016835319002008835213004036835099018024834983008018834859034054834761012020834629012014834497006014834367066072834311030056834277006010834143006008834013010046833927006020833801020038833689022024833563030034833449004012833309038044833201018050833099002018832969004018832837004024832717004012832591006016832457020026832331008030832211006042832121002008831983020080831911002006831811010018831679004018831553006030831433004010831301022028831191026030831073018036830957024032830849012024,
    845129008038845021006020844913014044844841006020844709008024844601002008844457006012844321030048844253026036844139002014844001012042843901006010843823010018843701036056843607006022843487010016843371006008843229024028843113014018842981006012842869010018842759008012842623004034842521010030842423024026842311010012842183020026842089022024841987016034841873006016841751042050841663028034841559014038841447010012841333016036841231006010841091006012840979010012840841018022840713014020840589012022840473006018840353086098840299020032840181006016840067016042839959004022839831006042839723008044839617004016839483008014839351002018839227034042839131030072839051020036838939010012838807006030838693018058838601008012838471012046838391002008838249100102838207040042838169002024,
    852409018028852287002014852151016028852037042064851953004018851843020038851731018030851639008020851507012030851393008020851261006012851131022028851017016024850891006042850781026042850679012032850571042060850481048056850393004010850261010012850121012018849991006018849857012026849731002012849593006008849461006020849347002006849217004006849083014020848959024034848849002008848707006030848593006018848473016058848383004016848251018022848131012018847997020054847919014018847789024028847673008014847537006012847423030054847339022028847219018028847103006026846983014026846869002008846751006028846667006022846563014026846493006036846401002006846259012064846179008038846067046070845987002050845893016028845771006038845657002026845531036068845459030032845371010016845237024042,
    859823018026859697012054859603006016859477016036859381012042859279018042859189024034859093016028858989008014858877006022858757006012858623008050858527036050858427006030858307004010858217006016858083018020857959004018857827012024857711002012857573006008857453006018857333008014857201002020857069012014856943006026856831010016856697002006856553014018856469014018856351018030856237004012856111006022855983006014855851006012855733004006855607012034855511010016855427004034855311006020855191008012855061006018854927002024854801006048854713016034854617004012854479048054854383004024854257006042854149010022854041006012853913020036853807006012853669018024853547024030853427002012853319020038853211006030853123010036853007024026852893020044852793006016852661010012852521036038,
    867079012042866969032038866857012052866759018024866639002014866519054062866431012030866311018042866213008018866101018022866003006008865871006018865769002014865637002006865493006018865363016046865261040046865159018042865057004012864917030036864803008014864691016042864581002006864439010052864341018020864223028054864131006020864007004006863867002012863729014020863609024032863491006018863363014030863323040054863231020048863131012022863003014044862913006008862777006012862651018052862567004006862423018024862297010022862171006010862033028034861937004010861803020026861691010012861559004012861433004006861299018048861199022040861089020032860971030042860861026030860747006012860623018024860507006026860383010016860257010034860143096114860113004030860063008014859933006040,
    874229020038874117004010873991010018873863014050873773008014873667004022873553016018873461002008873343006016873247004016873139018070873079004012872951002008872843020080872791052072872747002014872611010012872477002056872383004010872257012024872159002014872023010018871901018030871789028034871679002008871571018026871459004018871337012056871271018032871163014018871037024066870983014018870853018036870739004034870629012014870517016030870403004010870271012030870169004028870047002012869927024032869807002012869689018028869587010012869489012032869371010028869249002008869119012018868999018022868883008026868771012016868639024030868529002008868397012026868291022036868177022034868069004012867943004016867817010012867689012030867571006018867457006010867319018024867203008024,
    881663006018881533004006881417020032881317010016881197010022881071006028880949002012880813006010880699004010880559012014880427056060880337006012880199012020880069022028879953008020879821018038879709004012879581002026879457036066879371020030879259010012879119014024879001006022878873020056878783006014878651008012878513026038878413006030878291008018878197004024878077006012877937002012877823014020877699040072877621030040877543024030877423040046877351010016877223014044877117016052877027016030876913016034876797020026876677042044876569012024876443036038876331010018876203026030876103004018875969012014875851042072875773006010875647012016875513006008875377012016875263004006875117012024875011016022874891028066874813010018874693004018874567016030874459018028874343008030,
    889043008026888917002014888793006016888659002024888533008024888443008014888313006010888179024032888061016030887947040042887837002012887701006016887567006014887441008018887311012022887203030058887113028030886993006024886891018022886777016022886651012016886541006008886427002006886283024030886181002008886043026054885961006010885823016046885727006010885611012068885529022024885403018024885289012018885161002008885023018038884921030038884813014018884699018044884591002026884491006010884363006008884231012020884111018020884003008026883889032044883781002026883699004022883579034042883471012018883339004018883231006010883093016018882961006018882851012026882727006024882599018032882491026038882377012014882263026050882179008020882067004016881939014024881813020036881743036070,
    896323004018896191010072896113010030896009038060895927006030895823018038895709012020895579012034895471036058895393028030895277006014895151006008895007002032894893024030894779012014894643024046894547012034894431018020894301028042894203006008894059008014893933006056893839018024893719004024893591012018893489020032893381002026893257004024893149012034893059034040892951022036892841008020892709024038892597006012892457014024892357030034892267004024892153006016892027022030891907016022891797002012891661016018891551006008891409012018891277010034891161012018891049012018890927006014890797006012890657014026890543008020890441018026890333038044890237050054890147012014890011016042889907002014889769014060889703024044889597034042889489012030889373018038889271008018889139032038,
    903673004018903547016022903449002008903323014024903197014026903079024030902977004010902849024054902771006018902639014020902507014056902413024036902299004012902179012022902053034036901963010030901841020050901751030036901657022030901547020044901447004010901309024030901207004006901063004016900929002008900803014018900701018036900589004018900461020030900349048060900259024028900139004010900001006018899881010012899749004012899617042054899519012018899401012028899291018030899179004010899051006018898921006030898823030044898717010036898607006014898481002012898361008048898259020024898133014020898013006020897907024040897817012030897707002020897593008014897473024026897359014042897263006008897133004024897007004012896879018042896771012032896669008012896561012026896447002006,
    911011012022910883026056910799008018910691018020910577006026910453004018910361008060910279028082910213006016910103006018909973004030909859004018909731006012909599012014909463018058909371008012909241006012909119014032909019004012908879002014908741008018908617006010908491012022908363014018908233016054908153026030908041012016907913014044907813018030907693010024907567016022907457012014907321010042907213004010907073026038906973046048906869012032906751006016906617024032906497020026906371006012906233026030906121012058906029014060905951008012905843054066905759002008905617004012905477014020905347034066905291006008905171018026905053006018904919012014904781008012904643018020904511002006904369030072904297006060904207010012904103014018903979040048903883016030903761020042,
    918161012032918041026038917927024044917837006012917713016024917591002020917461010042917353010028917251030040917159014020917041010012916913018020916781006050916679024054916583030038916469002008916337002024916213004006916099004010915961012030915839012030915727004010915587002014915451028036915367012024915283018028915197002006915067004046914971010036914861006012914723008014914609002020914477014036914363006008914239018030914117014044914021006020913889018032913771028040913687022036913573006016913457026030913337036060913247012032913151026032913063004040912973006018912859010012912727036046912631016018912559022072912481006010912343006024912227012024912103064070912031016018911899004018911783036048911681002008911549044048911459044048911371042048911269022024911147012014,
    925447022040925339010030925217020024925117004030924997022030924877004030924773006020924643016018924529022028924421010016924299024038924191006050924097004012923977006010923849002012923711008032923591008012923453014018923347022024923233006016923141006030923023006024922897010034922813040048922739002042922631006008922487002012922351006016922223014024922099024070922027010012921887002014921751010028921629008014921491006008921353020026921241016018921133010016921001006012920869022052920783006008920641010012920519020042920419022024920291032042920197004006920053054070919979032042919883018020919757002012919621010058919531028040919423004024919351030042919249004018919147006022919021010012918899014044918793030036918679004054918583004030918469012028918371018026918263020038,
    932801002018932677004006932593004016932471002012932341012016932227004030932131018022932021018030931913008020931781002008931639018052931543028030931421066078931351012036931237004030931123004006930989002014930859004030930737012026930617002020930491008018930389020048930301022036930199012030930101012018929977006034929881010016929749028042929647024046929549008012929419012040929311012022929197010012929057002006928913014020928793006020928661018038928547012014928423004006928289018024928177046054928097002014927967006034927853010016927779012024927653018024927529004012927403028036927313004010927191038042927083006014926977006024926851016028926741006026926617006016926489014018926357020032926239012034926131022030926017010016925913008024925789034042925679018042925577002020,
    940201022028940087010040940001002018939871010030939767002006939623026038939511040070939443008026939317030032939203026044939109010012938969012014938831012026938713034048938611006048938507026030938387006050938293016030938183024036938071012018937943006026937819004022937693016028937591022036937477004024937351022028937241002012937147004024937033016034936919018022936797014030936679018030936557020030936437014032936319010042936223004010936097016022935971028036935861038042935771006020935639012014935513018024935423020024935303036050935201012042935093014020934961018020934837016024934723010030934603004010934481006008934343044050934243010016934111006010933973006028933853030040933761020026933643006028933523028030933407014026933301012018933173026036933061006012932941006010,
    947509030052947423008026947327014024947203036060947119010018946987006010946861012016946733008020946607054056946511002038946417036042946307020024946193014030946093016018945961022042945851030032945731002008945601028030945481040066945397012034945289004042945179030032945059030044944953010016944833024040944729002044944621030038944521006012944389004010944263034046944161018030944039032038943931020036943843006028943729012022943603034048943511030032943403006018943273004016943139014018943013018030942899002018942787024040942691018028942569008014942437002012942313004028942199018024942091010022941971010018941839022040941741006012941609008032941491012018941359024048941263004036941153006014941023004018940913008018940783004018940649020042940549004024940421048056940327022024,
    954857012014954743014020954623018026954497012020954379012030954263006014954131002008954001006010953881036042953773016018953671010028953551016042953443030040953341006058953273024048953171008020953053024028952937006020952813010016952687004022952583014036952487020026952379002018952253024026952129012022952001008036951887006024951787004016951659030038951581002008951449020030951331010012951193028066951107002024950993008026950867002012950743010040950633006014950497004010950363030038950251018030950161016018950029010012949889002014949771006018949643006008949513004010949381006010949253008050949153006018949051060070948971002018948839008014948707006014948593066078948547004010948407020032948287006030948169004018948067022024947963024044947861012032947753020030947647004012,
    962363050054962267036042962161016036962051012026961937006020961811002006961679008012961549018052961451002008961313006026961201040042961097002012960961016022960833030056960737026056960643004006960499022024960373010016960259034040960173018026960053006024959947006022959863004006959719004018959597006020959473004006959333006018959209010018959083010016958957006010958819010024958693036046958609018028958487012014958351006010958213046048958121002020957991016030957877012040957769004042957659042044957553004010957419012014957289028042957181012030957059012032956941010012956831012018956699014024956587030046956503010018956393006008956269004012956143004034956057026050955957006010955819022034955711016018955601006012955477004006955333004030955217006026955093010034954977002014,
    969719002024969599038042969497006012969377026030969259012042969167012014969037004012968897012014968761040048968663026036968557010016968423008014968299012022968173024040968063026038967951010028967831012016967699010022967583024044967481012020967349012014967229030032967111018028966997006022966871012022966751030052966653006008966509012018966389012020966257014036966149008042966041068072965969014020965851006042965749010024965621002018965491016028965369030032965249018042965147014024965023024036964927006012964793030036964697006024964589020048964499002008964357006016964261006022964133018020964039010042963943030036963847016024963719012032963607022036963497002062963419008042963311012020963181006010963047050056962963008030962861006008962737006010962617006010962497006012,
    977069018038976991030032976883026036976777022040976669030040976559002012976447006010976307002044976211020042976117010030976013020026975907034036975803008020975671020030975551002030975433006030975313010030975193006024975089044062974999012018974879008012974761012042974651002006974551006012974411006008974273006020974147012014974009024032973897004022973787002014973657012024973537010024973409002012973283006038973177010036973069004012972941002026972823004010972683018038972611002012972481012052972403004006972259004012972121010012971981008020971863036040971759008024971639012014971513008036971401018028971281010028971171006026971053010024970927012016970799014018970667020032970561012022970441006016970313038078970267012030970147054066970061002008969929048060969851012018,
    984593018024984481010016984349004010984211030042984127022040984037010022983911012018983791012018983659040042983579002018983447002014983327002020983197012036983083030036982967006014982829012014982693004010982577012026982453036040982343008020982213004018982087010012981947002014981811006012981703004010981569008018981439004012981301010018981187012022981061006012980921036042980827004024980719010012980599022042980503046054980417006014980293006028980173006024980047022024979919002030979807012024979691018026979567084124979549004018979457014024979337006024979211008018979103006014978973024028978853010018978727016022978611006008978473006018978343004006978203006014978067004006977923004048977831018030977723024038977609002020977513008026977407004006977269030054977191012018,
    991873010016991741010036991651012042991547020032991429018024991313014030991201016022991073006018990967006022990841010040990733028034990631006012990511012018990383006014990293014020990169010012990037006016989917004012989783014020989663008024989561018020989467010012989353024028989239010012989123048050989071010028988951012028988849010012988711016022988583008024988459024030988343014024988243028036988129018028988033018028987913016028987803006018987697016042987607024052987533008026987433024030987313040048987209002018987097004030986981002008986849002008986707010012986567002014986437034040986339012030986257010024986131006012985993004030985877026044985783016024985657010022985529002018985399004018985279012022985151026030985057006022984931016028984817030036984703004030,
    999433004018999307022024999181018036999067016024998947004010998813006018998681006008998539012022998411008012998273008014998147014020998017010012997897036052997807004006997693006034997583006014997453010058997369010022997267006012997151002012997013006008996881002006996739024042996637010012996529010022996403004006996263008030996143014018996011008038995909018032995791010042995713006024995591002020995461010052995377004010995237006036995147020026995051002030994933016030994831006022994711006012994571008012994447006010994309010012994183010016994051016018993919024042993821002006993683006020993589022028993493034048993401006030993283004036993169028030993049004030992941006022992819024038992707016030992591012018992461052060992371022046992267002014992129012024992011010012,
    999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999883024034999769004040999667004016999541012022] : List ℕ).flatMap (fun z =>
    (List.range 64).map (fun i =>
      let v := z / 10^(12*i) % 1000000000000
      let r := v/1000000
      (r, r+v/1000%1000, r+v%1000)))
  refine certified_band 76 1000 750001 1000000 ws (by decide) ?_ ?_ hm hl hu
  · unfold ws
    decide +kernel
  · unfold ws
    decide +kernel

lemma finite_range {m : ℕ} (hm : Even m) (hl : 18 ≤ m) (hu : m ≤ 1000000) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ ∀ p : ℕ, p = r ∨ p = s ∨ p = t →
      p.Prime ∧ m < 2*p ∧ p < m ∧ ¬ (p : ℤ) ∣ (bernoulli m).num := by
  have hm' := Nat.even_iff.mp hm
  by_cases h0 : m ≤ 20
  · exact band_0 hm (by omega) h0
  by_cases h1 : m ≤ 22
  · exact band_1 hm (by omega) h1
  by_cases h2 : m ≤ 40
  · exact band_2 hm (by omega) h2
  by_cases h3 : m ≤ 60
  · exact band_3 hm (by omega) h3
  by_cases h4 : m ≤ 160
  · exact band_4 hm (by omega) h4
  by_cases h5 : m ≤ 1550
  · exact band_5 hm (by omega) h5
  by_cases h6 : m ≤ 250000
  · exact band_6 hm (by omega) h6
  by_cases h7 : m ≤ 500000
  · exact band_7 hm (by omega) h7
  by_cases h8 : m ≤ 750000
  · exact band_8 hm (by omega) h8
  exact band_9 hm (by omega) hu

end Bands

-- X. Finite-field certificates for the remaining thirteen rows.

section FinitePower

/-- Every irreducible polynomial of degree i over a field of order p
divides X^(p^i)-X. Exclude the possible degrees of a smaller factor. -/
lemma finite_power_test {p : ℕ} [Fact p.Prime] {F : (ZMod p)[X]}
    (h : 0 < F.natDegree)
    (hF : ∀ i : ℕ, 0 < i → 2*i ≤ F.natDegree → IsCoprime F (X^(p^i)-X)) :
    Irreducible F := by
  have hn : F ≠ 0 := by rintro rfl; simp at h
  apply (irreducible_iff_lt_natDegree_lt hn
    (fun hu => h.ne' (natDegree_eq_zero_of_isUnit hu))).mpr
  intro G hG hd hdiv
  obtain ⟨hg,hg'⟩ := Finset.mem_Ioc.mp hd
  obtain ⟨Q,hq,hq'⟩ := exists_irreducible_of_natDegree_pos hg
  have he := natDegree_le_of_dvd hq' hG.ne_zero
  have ht := hF Q.natDegree hq.natDegree_pos (by omega)
  have hx := (hq.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=Q.natDegree)).mp dvd_rfl
  rw [Nat.card_zmod] at hx
  exact hq.not_isUnit (ht.isUnit_of_dvd' (hq'.trans hdiv) hx)

lemma pair_of_lookup {s : List (ℕ × ℕ)} {k u : ℕ}
    (h : s.lookup k = some u) : (k,u) ∈ s := by
  obtain ⟨l,r,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

/-- Check each step of an addition chain of powers, with polynomial
remainders and division witnesses. Invalid steps add no new entry. -/
lemma power_table {p : ℕ} [Fact p.Prime] (P : ℕ → (ZMod p)[X])
    (hz : P 0 = 0) (F : (ZMod p)[X]) (ok : ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hok : ∀ x y z q v, ok x y z q v = true →
      P x * P y = P z + P q * F + X * P v)
    (ops : List (ℕ × ℕ × ℕ × ℕ)) (s : List (ℕ × ℕ))
    (hs : ∀ w ∈ s, F ∣ X^w.1 - P w.2) :
    ∀ w ∈ ops.foldl (fun (a : List (ℕ × ℕ)) (w : ℕ × ℕ × ℕ × ℕ) =>
        match a.lookup w.1, a.lookup w.2.1 with
        | some x, some y =>
          if ok x y w.2.2.1 w.2.2.2 0 then (w.1+w.2.1,w.2.2.1)::a else a
        | _, _ => a) s, F ∣ X^w.1 - P w.2 := by
  induction ops generalizing s with
  | nil => exact hs
  | cons t ts ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · next x y hx hy =>
        split
        · next h =>
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · obtain ⟨a,ha⟩ := hs _ (pair_of_lookup hx)
              obtain ⟨b,hb⟩ := hs _ (pair_of_lookup hy)
              have he := hok _ _ _ _ _ h
              rw [hz, mul_zero, add_zero] at he
              dsimp only at ha hb ⊢
              refine ⟨a*X^t.2.1 + P x*b + P t.2.2.2, ?_⟩
              rw [pow_add]
              linear_combination X^t.2.1*ha + P x*hb + he
            · exact hs _ hw
        · exact hs
    · exact hs

lemma power_certificate {p D : ℕ} [Fact p.Prime]
    (P : ℕ → (ZMod p)[X]) (hz : P 0 = 0) (ho : P 1 = 1) (hx : P 100 = X)
    (F : (ZMod p)[X]) (hd : 0 < F.natDegree) (hu : F.natDegree ≤ D)
    (ok : ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hok : ∀ x y z q v, ok x y z q v = true →
      P x * P y = P z + P q * F + X * P v)
    (ops : List (ℕ × ℕ × ℕ × ℕ)) (bez : List (ℕ × ℕ))
    (hc : let table := ops.foldl (fun (a : List (ℕ × ℕ)) (w : ℕ × ℕ × ℕ × ℕ) =>
            match a.lookup w.1, a.lookup w.2.1 with
            | some x, some y =>
              if ok x y w.2.2.1 w.2.2.2 0 then (w.1+w.2.1,w.2.2.1)::a else a
            | _, _ => a) [(1,100)]
        (List.range (D/2)).all (fun i =>
          match table.lookup (p^(i+1)), bez[i]? with
          | some x, some (v,q) => ok x v 1 q v
          | _, _ => false) = true) : Irreducible F := by
  let table := ops.foldl (fun (a : List (ℕ × ℕ)) (w : ℕ × ℕ × ℕ × ℕ) =>
        match a.lookup w.1, a.lookup w.2.1 with
        | some x, some y =>
          if ok x y w.2.2.1 w.2.2.2 0 then (w.1+w.2.1,w.2.2.1)::a else a
        | _, _ => a) [(1,100)]
  have ht : ∀ w ∈ table, F ∣ X^w.1 - P w.2 :=
    power_table P hz F ok hok ops _ (by simp [hx])
  apply finite_power_test hd
  intro i hi hi'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have h := List.all_eq_true.mp hc j (List.mem_range.mpr (by omega))
  change (match table.lookup (p^(j+1)), bez[j]? with
    | some x, some (v,q) => ok x v 1 q v
    | _, _ => false) = true at h
  split at h
  · next x v q he _ =>
      obtain ⟨a,ha⟩ := ht _ (pair_of_lookup he)
      have hw := hok _ _ _ _ _ h
      rw [ho] at hw
      dsimp only at ha
      refine ⟨-(P q+a*P v), P v, ?_⟩
      rw [Nat.succ_eq_add_one j]
      linear_combination P v*ha + hw
  · contradiction

end FinitePower

section Digits

/-- The finite checks use polynomials of degree at most 15. Store the
coefficients as base-100 digits, from the constant coefficient up. -/
lemma decode_exists (p : ℕ) [Fact p.Prime]
    (a : ℕ → ℕ → ℕ) (ha : a = fun (w i : ℕ) => if i < 16 then w / 100^i % 100 else 0) :
    ∃ P : ℕ → (ZMod p)[X], P 0 = 0 ∧ P 1 = 1 ∧ P 100 = X ∧
      (∀ x i, (P x).coeff i = (a x i : ZMod p)) ∧ ∀ x, (P x).natDegree ≤ 15 := by
  let P := fun x : ℕ => ∑ i ∈ Finset.range 16, C (a x i : ZMod p) * X^i
  have hc (x i : ℕ) : (P x).coeff i = (a x i : ZMod p) := by
    unfold P
    rw [finsetSum_coeff]
    by_cases hi : i < 16
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
      · simp
      · intro j _ hj
        rw [coeff_C_mul_X_pow, if_neg (Ne.symm hj)]
    · rw [Finset.sum_eq_zero, ha]
      · simp [hi]
      · intro j hj
        rw [coeff_C_mul_X_pow, if_neg (ne_of_gt ((Finset.mem_range.mp hj).trans_le
          (le_of_not_gt hi)))]
  have hd (x : ℕ) : (P x).natDegree ≤ 15 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [hc, ha]
    simp [show ¬ k < 16 by omega]
  refine ⟨P, ?_, ?_, ?_, hc, hd⟩
  · ext k
    simp [hc, ha]
  · ext k
    rw [hc, ha, coeff_one]
    by_cases hk : k = 0
    · simp [hk]
    have ht : 1 < 100^k := one_lt_pow₀ (by decide) hk
    simp [hk, Nat.div_eq_of_lt ht]
  · ext k
    rw [hc, ha, coeff_X]
    by_cases hk : k < 2
    · interval_cases k <;> norm_num
    have ht : 100 < 100^k := (by decide : 100 < 100^2).trans_le
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt hk))
    simp [show 1 ≠ k by omega, Nat.div_eq_of_lt ht]

lemma check_product {p : ℕ} [Fact p.Prime] (P : ℕ → (ZMod p)[X])
    (hx : P 100 = X)
    (a : ℕ → ℕ → ℕ) (ha : ∀ x i, (P x).coeff i = (a x i : ZMod p))
    (hd : ∀ x, (P x).natDegree ≤ 15)
    (f : ℕ)
    (c : ℕ → ℕ → ℕ → ℕ) (hc : c = fun (x y k : ℕ) =>
    ((List.range (k+1)).map (fun i => a x i * a y (k-i))).sum)
    (ok : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (ho : ok = fun (x y z q v : ℕ) =>
    (List.range 31).all (fun k =>
      c x y k % p == (a z k + c q f k + c 100 v k) % p)) :
    ∀ x y z q v, ok x y z q v = true →
      P x * P y = P z + P q * P f + X * P v := by
  have hu (x y k : ℕ) : (P x * P y).coeff k = ↑(c x y k) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hc]
    simp only [ha, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
      Nat.cast_sum, Nat.cast_mul]
  have hd' (x y : ℕ) : (P x * P y).natDegree ≤ 30 :=
    natDegree_mul_le.trans (Nat.add_le_add (hd _) (hd _))
  intro x y z q v h
  rw [← hx]
  ext k
  by_cases hk : k < 31
  · rw [ho] at h
    have hh := beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_range.mpr hk))
    rw [coeff_add, coeff_add, ha, hu, hu, hu, ← Nat.cast_add, ← Nat.cast_add]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  · rw [coeff_add, coeff_add,
      coeff_eq_zero_of_natDegree_lt ((hd' x y).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((hd z).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((hd' q f).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((hd' 100 v).trans_lt (by omega)),
      add_zero, add_zero]

end Digits

section FRow

lemma certificate_row {n p : ℕ} (hn : 3 ≤ n) (hu : n ≤ 16) (hp : p.Prime)
    (hnp : n < p) (P : ℕ → (ZMod p)[X]) (a : ℕ → ℕ → ℕ)
    (ha : ∀ x i, (P x).coeff i = (a x i : ZMod p)) (hd : ∀ x, (P x).natDegree ≤ 15)
    (b : ℕ → ℕ) (hb : b = fun i : ℕ => if i < n then
    (p-1)^(n-1-i) * eulerian n (n-1-i) * (n-1-i).factorial * (i+1).factorial else 0)
    (f : ℕ) (hc : (List.range 17).all (fun i =>
      if n%2 = 0 then b i % p == a f i % p
      else (b i + a f i) % p == (if i = 0 then 0 else a f (i-1)) % p) = true) :
    (∑ k ∈ Finset.range n, C ((-1 : ZMod p) ^ k * eulerian n k *
        k.factorial * (n - k).factorial) * X ^ (n - 1 - k)) = (X-1)^(n%2)*P f ∧
    0 < (P f).natDegree ∧ (P f).natDegree ≤ n-1-n%2 := by
  let : Fact p.Prime := ⟨hp⟩
  let S : ℤ[X] := (∑ i ∈ Finset.range n, C ((-1 : ℤ)^i * eulerian n i *
      i.factorial * (n-i).factorial) * X^(n-1-i))
  obtain ⟨hds,hl,_⟩ := row_data hn (S:=S) rfl
  let T := S.map (Int.castRingHom (ZMod p))
  have ht : T.natDegree = n-1 := by
    apply Eq.trans _ hds
    apply natDegree_map_eq_iff.mpr
    left
    simp only [hl, Int.coe_castRingHom, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    exact hnp.not_ge
  have hes (i : ℕ) : T.coeff i = ((b i : ℕ) : ZMod p) := by
    simp only [hb]
    by_cases hi : i < n
    · have hpp : ((↑(p-1) : ZMod p)) = -1 := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
      unfold T
      rw [if_pos hi, coeff_map, row_at (S:=S) (n:=n) rfl (i:=n-1-i) (by omega),
        show n-(n-1-i) = i+1 by omega, Int.coe_castRingHom]
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_pow, Int.cast_natCast,
        Nat.cast_mul, Nat.cast_pow, hpp]
    · rw [if_neg hi, Nat.cast_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
  have hx : (X-1 : (ZMod p)[X]).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1 : ZMod p)
  have hy : ((X-1 : (ZMod p)[X])^(n%2)*P f).natDegree ≤ 16 := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow, hx, mul_one]
    have := hd f
    omega
  have he : T = (X-1)^(n%2)*P f := by
    ext i
    by_cases hi : i < 17
    · have hc' := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
      rw [hes]
      rcases Nat.mod_two_eq_zero_or_one n with he | he
      · rw [he, pow_zero, one_mul, ha]
        simp only [he, if_true, beq_iff_eq] at hc'
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc'
      · rw [he, pow_one, sub_mul, one_mul, coeff_sub, ha, eq_sub_iff_add_eq, ← Nat.cast_add]
        simp only [he, one_ne_zero, if_false, beq_iff_eq] at hc'
        have hE := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hc'
        cases i with
        | zero => simpa using hE
        | succ i => rw [coeff_X_mul, ha]; simpa using hE
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (hy.trans_lt (by omega))]
  have hne : (X-1 : (ZMod p)[X])^(n%2)*P f ≠ 0 := by
    rw [← he]
    intro hz; simp [hz] at ht; omega
  refine ⟨(row_map (S:=S) (n:=n) rfl p).symm.trans he, ?_⟩
  rw [he, natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    natDegree_pow, hx, mul_one] at ht
  omega

end FRow

section FCert

lemma check_index (n p f : ℕ) (ops : List (ℕ × ℕ × ℕ × ℕ)) (bez : List (ℕ × ℕ))
    (hn : 3 ≤ n) (hu : n ≤ 16) (hp : p.Prime) (hnp : n < p)
    (hc : let a := fun (w i : ℕ) => if i < 16 then w / 100^i % 100 else 0
      let b := fun i : ℕ => if i < n then
        (p-1)^(n-1-i) * eulerian n (n-1-i) * (n-1-i).factorial * (i+1).factorial else 0
      (List.range 17).all (fun i =>
        if n%2 = 0 then b i % p == a f i % p
        else (b i + a f i) % p == (if i = 0 then 0 else a f (i-1)) % p) = true)
    (ht : let a := fun (w i : ℕ) => if i < 16 then w / 100^i % 100 else 0
      let c := fun (x y k : ℕ) =>
        ((List.range (k+1)).map (fun i => a x i * a y (k-i))).sum
      let ok := fun (x y z q v : ℕ) =>
        (List.range 31).all (fun k =>
          c x y k % p == (a z k + c q f k + c 100 v k) % p)
      let D := n-1-n%2
      let table := ops.foldl (fun (a : List (ℕ × ℕ)) (w : ℕ × ℕ × ℕ × ℕ) =>
          match a.lookup w.1, a.lookup w.2.1 with
          | some x, some y =>
            if ok x y w.2.2.1 w.2.2.2 0 then (w.1+w.2.1,w.2.2.1)::a else a
          | _, _ => a) [(1,100)]
      (List.range (D/2)).all (fun i =>
        match table.lookup (p^(i+1)), bez[i]? with
        | some x, some (v,q) => ok x v 1 q v
        | _, _ => false) = true) :
    ∃ q : ℚ[X], OMA.S_oeis_a342321.p n = X * (X - 1) ^ (n % 2) * q ∧ Irreducible q := by
  let : Fact p.Prime := ⟨hp⟩
  let a := fun (w i : ℕ) => if i < 16 then w / 100^i % 100 else 0
  let b := fun i : ℕ => if i < n then
    (p-1)^(n-1-i) * eulerian n (n-1-i) * (n-1-i).factorial * (i+1).factorial else 0
  let c := fun (x y k : ℕ) =>
    ((List.range (k+1)).map (fun i => a x i * a y (k-i))).sum
  let ok := fun (x y z q v : ℕ) =>
    (List.range 31).all (fun k =>
      c x y k % p == (a z k + c q f k + c 100 v k) % p)
  obtain ⟨P,hz,ho,hx,ha,hd⟩ := decode_exists p a rfl
  obtain ⟨hr,h1,h2⟩ := certificate_row hn hu hp hnp P a ha hd b rfl f hc
  have hmul := check_product P hx a ha hd f c rfl ok rfl
  exact criterion n hn (.inr ⟨p,hp,hnp,P f,
    power_certificate P hz ho hx (P f) h1 h2 ok hmul ops bez ht, hr⟩)

end FCert

section InitialCases

-- The primes are from @dywsy21, PR 269300. The entries of ops are two
-- exponents, the product remainder and the quotient, in base 100. The
-- entries of bez certify that each tested power minus X is invertible
-- modulo the row quotient.

set_option maxRecDepth 7000 in
set_option maxHeartbeats 38000000 in
lemma small_case_3 :
    ∃ q : ℚ[X], p 3 = X * (X - 1) ^ (3 % 2) * q ∧ Irreducible q := by
  let ops : List (ℕ × ℕ × ℕ × ℕ) := [
    ]
  let bez : List (ℕ × ℕ) := [
    ]
  refine check_index 3 5 103 ops bez (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · unfold ops bez
    decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 38000000 in
lemma small_case_5 :
    ∃ q : ℚ[X], p 5 = X * (X - 1) ^ (5 % 2) * q ∧ Irreducible q := by
  let ops : List (ℕ × ℕ × ℕ × ℕ) := [
    (1,1,10000,0),
    (2,2,60207,1009),
    (4,1,30810,5),
    (5,5,101001,200),
    (10,1,81002,1)]
  let bez : List (ℕ × ℕ) := [
    (10300,306)]
  refine check_index 5 11 10020209 ops bez (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · unfold ops bez
    decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 38000000 in
lemma small_case_6 :
    ∃ q : ℚ[X], p 6 = X * (X - 1) ^ (6 % 2) * q ∧ Irreducible q := by
  let ops : List (ℕ × ℕ × ℕ × ℕ) := [
    (1,1,10000,0),
    (2,1,1000000,0),
    (3,3,108091007,811),
    (6,6,1209060107,8090812),
    (12,1,601080302,5),
    (13,13,3040010,2110002),
    (26,13,712071200,11102),
    (39,39,508090011,2110308),
    (78,78,1105110306,5051105),
    (156,13,904080611,8010204)]
  let bez : List (ℕ × ℕ) := [
    (1105081107,8010100),
    (101080312,7080304)]
  refine check_index 6 13 51101090610 ops bez (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · unfold ops bez
    decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 38000000 in
lemma small_case_7 :
    ∃ q : ℚ[X], p 7 = X * (X - 1) ^ (7 % 2) * q ∧ Irreducible q := by
  let ops : List (ℕ × ℕ × ℕ × ℕ) := [
    (1,1,10000,0),
    (2,1,1000000,0),
    (3,3,305030210,302),
    (6,6,904051210,1041008),
    (12,1,1002071005,1),
    (13,13,808021012,1080800),
    (26,13,7010010,6060503),
    (39,39,1012090707,410),
    (78,78,604110203,1101209),
    (156,13,811110511,11030607)]
  let bez : List (ℕ × ℕ) := [
    (1002000602,1080606),
    (503050010,3050512)]
  refine check_index 7 13 90703050008 ops bez (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · unfold ops bez
    decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 38000000 in
lemma small_case_8 :
    ∃ q : ℚ[X], p 8 = X * (X - 1) ^ (8 % 2) * q ∧ Irreducible q := by
  let ops : List (ℕ × ℕ × ℕ × ℕ) := [
    (1,1,10000,0),
    (2,2,100000000,0),
    (4,4,17181601001200,1000),
    (8,1,18010306100014,18),
    (9,9,5150103161606,101806080700),
    (18,1,15101701020603,12),
    (19,19,12111218090105,81704101203),
    (38,38,11071500071107,151813120404),
    (76,76,12161211001701,130102140317),
    (152,19,1120504111401,140916151811),
    (171,171,6090709151402,101200110104),
    (342,19,18130803181416,71211181102),
    (361,361,15111701130612,100609031812),
    (722,722,8060205131809,81305160911),
    (1444,1444,11101311031414,131008001417),
    (2888,361,14080817110604,40009081613),
    (3249,3249,10100907061509,31705180110),
    (6498,361,1140808150105,140306140314)]
  let bez : List (ℕ × ℕ) := [
    (5110900040300,90314120204),
    (1071808030111,90313041003),
    (3130202090007,111806130016)]
  refine check_index 8 19 200040206170014 ops bez (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · unfold ops bez
    decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 38000000 in
lemma small_case_9 :
    ∃ q : ℚ[X], p 9 = X * (X - 1) ^ (9 % 2) * q ∧ Irreducible q := by
  let ops : List (ℕ × ℕ × ℕ × ℕ) := [
    (1,1,10000,0),
    (2,1,1000000,0),
    (3,3,1000000000000,0),
    (6,6,11050411091103,60802100206),
    (12,1,11041004010907,1),
    (13,13,11030405010607,110109050107),
    (26,13,9080305050506,110008000005),
    (39,39,6120808060110,50407101200),
    (78,78,7090912060200,80812061108),
    (156,13,3040109030008,70008120103),
    (169,169,71007061110,20804100509),
    (338,169,6110406020704,909041104),
    (507,507,6110900040607,80110111208),
    (1014,1014,1011200091202,80106040910),
    (2028,169,7040108040908,50109050510)]
  let bez : List (ℕ × ℕ) := [
    (7120104100903,70311090712),
    (9110300090309,60603071001),
    (6010802000502,50200070109)]
  refine check_index 9 13 1107000105100706 ops bez (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · unfold ops bez
    decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 38000000 in
lemma small_case_10 :
    ∃ q : ℚ[X], p 10 = X * (X - 1) ^ (10 % 2) * q ∧ Irreducible q := by
  let ops : List (ℕ × ℕ × ℕ × ℕ) := [
    (1,1,10000,0),
    (2,1,1000000,0),
    (3,3,1000000000000,0),
    (6,1,100000000000000,0),
    (7,7,270949224516342944,121238471129),
    (14,14,183257071618573237,1607012434363137),
    (28,1,503711410721103349,39),
    (29,29,44715472023483200,2801521217254836),
    (58,1,510402191440144524,48),
    (59,59,505015541427012737,100565514311243),
    (118,59,501700523927161812,3857180346335218),
    (177,177,225020110451403303,2814425054471113),
    (354,59,23318493750300604,1244163954320641),
    (413,413,333129005705225613,4839334954434253),
    (826,826,565519152909021154,2937164229073406),
    (1652,59,15458430816401543,5256082654083431),
    (1711,1711,375633522257315250,1210173333313701),
    (3422,59,80234491457302432,4746155325392824),
    (3481,3481,251753573015192122,131111002374902),
    (6962,3481,85601490336453444,4030401002302537),
    (10443,10443,324546200426052346,115322312065855),
    (20886,3481,232544470647395200,418334854125606),
    (24367,24367,165008233758250535,3529230354534111),
    (48734,48734,391920273147142346,429502323230602),
    (97468,3481,573803160320340404,2714414613310414),
    (100949,100949,492710304808150143,4853545302205854),
    (201898,3481,131225252005031755,4335263232541313),
    (205379,205379,452502102445262037,2249471835031242),
    (410758,205379,210935004725034835,5854493008140812),
    (616137,616137,560616133943313427,4134222104485323),
    (1232274,205379,42346221809345548,436072124580017),
    (1437653,1437653,525202485530472416,1540105156081526),
    (2875306,2875306,131411321547240611,5753450352462941),
    (5750612,205379,80522424547075517,2207562553524204),
    (5955991,5955991,120908015734335528,117103612504809),
    (11911982,205379,413923483049425057,4348412707323143)]
  let bez : List (ℕ × ℕ) := [
    (563331264335343729,5244301733350426),
    (100142120241205731,1657075006561424),
    (63657253111183320,5141094751344344),
    (302354314950133527,1055030941294651)]
  refine check_index 10 59 5545812162610524729 ops bez (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · unfold ops bez
    decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 38000000 in
lemma small_case_11 :
    ∃ q : ℚ[X], p 11 = X * (X - 1) ^ (11 % 2) * q ∧ Irreducible q := by
  let ops : List (ℕ × ℕ × ℕ × ℕ) := [
    (1,1,10000,0),
    (2,2,100000000,0),
    (4,4,10000000000000000,0),
    (8,8,22521323838113845,1557163313130255),
    (16,16,166615172045015361,6053515133466219),
    (32,1,331932050800242238,39),
    (33,33,480316640243180102,5414375751375654),
    (66,1,382842246615481947,50),
    (67,67,591564270710476640,1960256021104029),
    (134,134,453749274601255048,2248154040042561),
    (268,268,411450570021494518,2419256064511220),
    (536,536,251559393238203711,2308595164440812),
    (1072,1072,614254196462503046,6242096009383420),
    (2144,67,2116611846020113,6449462562446546),
    (2211,2211,643547560851276224,494261245961),
    (4422,67,351965140942030139,3265572708412509),
    (4489,4489,331846093208293938,1762342544465856),
    (8978,8978,193830353865170938,5429662107090731),
    (17956,17956,162057311861264349,5527131256583637),
    (35912,35912,206650430919095758,2105353540042062),
    (71824,71824,223616321732491059,3723323301045355),
    (143648,4489,183615113212605144,2650063401120448),
    (148137,148137,532607250322511233,3653663363535034),
    (296274,4489,245629241111353815,2021390857530831),
    (300763,300763,174400011842441864,6455065839284034),
    (601526,601526,260330350852286261,4753111759583404),
    (1203052,1203052,412159595062650728,2302285355234920),
    (2406104,2406104,606534151617374323,2342191203111960),
    (4812208,4812208,541764316357565956,6564575430294910),
    (9624416,300763,253641495939042953,1062582100451258),
    (9925179,9925179,532253483044334620,6247474617663838),
    (19850358,300763,455941410224071332,5256451637170800)]
  let bez : List (ℕ × ℕ) := [
    (231063370306363103,4554540328375515),
    (390339104908576344,4045406005513033),
    (220337565225215504,1409480642223747),
    (200515356044441612,3315655819030053)]
  refine check_index 11 67 9064846212555540154 ops bez (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · unfold ops bez
    decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 38000000 in
lemma small_case_12 :
    ∃ q : ℚ[X], p 12 = X * (X - 1) ^ (12 % 2) * q ∧ Irreducible q := by
  let ops : List (ℕ × ℕ × ℕ × ℕ) := [
    (1,1,10000,0),
    (2,2,100000000,0),
    (4,4,10000000000000000,0),
    (8,1,1000000000000000000,0),
    (9,9,1108110402160311100604,206111718080201),
    (18,1,301030215121102091712,3),
    (19,19,1600071409160911091617,18090208080811171211),
    (38,38,1409160611160500010109,18161518031017080506),
    (76,76,1715100803150815020612,12081406030009180516),
    (152,19,1318141414090114051204,7120414000408000203),
    (171,171,604021817041810000405,15120115051116091602),
    (342,19,1712021700121207101615,17110115161306001503),
    (361,361,1805161109030016021607,8040912121013030412),
    (722,722,1018130907060001170407,2051308030702151118),
    (1444,1444,1080006000909171104,10090110041008041403),
    (2888,361,1100030108101300071803,151817011510120900),
    (3249,3249,1403050414110511130212,14040008051813030015),
    (6498,361,1404061214040617061401,1041218131502170417),
    (6859,6859,101160313090909071614,12130414161503100108),
    (13718,13718,105020204091805130200,2101309031013151608),
    (27436,27436,314070514181302170816,2071507121500090404),
    (54872,6859,1304020900070017160804,8030205111817100916),
    (61731,61731,606010601040717040518,15061604090418051410),
    (123462,6859,1710160704110402081006,16171013000515040816),
    (130321,130321,1703151710090313051305,8010910010803030516),
    (260642,260642,8061601170116021818,8000316130518030203),
    (521284,521284,1104060712150916150504,1406021802121315),
    (1042568,130321,105001405101118130016,13151809021609181017),
    (1172889,1172889,318150403180515041408,2070710000409080114),
    (2345778,130321,906181604041600070804,7090903070708060308)]
  let bez : List (ℕ × ℕ) := [
    (16160104091100121513,11701180212020004),
    (1212071211050615111411,9010418101014101416),
    (917010403170805150703,5121514000004061209),
    (1608100115080515120212,12010402111006051106),
    (106121407100415110714,18030416081515030210)]
  refine check_index 12 19 100816130013160009180215 ops bez (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · unfold ops bez
    decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 38000000 in
lemma small_case_13 :
    ∃ q : ℚ[X], p 13 = X * (X - 1) ^ (13 % 2) * q ∧ Irreducible q := by
  let ops : List (ℕ × ℕ × ℕ × ℕ) := [
    (1,1,10000,0),
    (2,2,100000000,0),
    (4,4,10000000000000000,0),
    (8,8,516160101110305081610,60107120315),
    (16,1,1408090716161313070403,13),
    (17,17,604151400061608040713,3100703010314121206),
    (34,34,608130203131315110703,12011406141106011306),
    (68,68,1203021316160003131004,12000213001415130501),
    (136,136,501121008100700081516,14151100041012041300),
    (272,17,1604091305011303141206,12030008091106150905),
    (289,289,507050904041114100000,6040409030516121614),
    (578,578,1615070116160611130309,14030613070103040605),
    (1156,1156,1302150213141305110006,6080203120008030015),
    (2312,2312,613050311141113020708,11051207150216080309),
    (4624,289,1130801110514140611,15091401041306041404),
    (4913,4913,1116101115071216100610,604040710040512),
    (9826,9826,1616080204041006061004,12060912151215000609),
    (19652,19652,810031412081206030309,6130410100204050815),
    (39304,39304,1516090011160012050614,10040000111603091610),
    (78608,4913,6041606110002120305,50609011414130406),
    (83521,83521,1509011204001209070911,1201010009150313),
    (167042,167042,201111608080204081516,7091216031514141404),
    (334084,334084,1021102121606040302,7111308070815061010),
    (668168,668168,5020104000208080206,608141409080803),
    (1336336,83521,1616120302161003041311,1001071114011414)]
  let bez : List (ℕ × ℕ) := [
    (611041200060305160709,11040608110905140312),
    (10071009101113150009,80116161503040714),
    (1116010807000016060812,151312030416051416),
    (13151614161204000907,912160709100500),
    (1313100702031308001401,7010113120908061002)]
  refine check_index 13 17 30815021014160214020705 ops bez (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · unfold ops bez
    decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 38000000 in
lemma small_case_14 :
    ∃ q : ℚ[X], p 14 = X * (X - 1) ^ (14 % 2) * q ∧ Irreducible q := by
  let ops : List (ℕ × ℕ × ℕ × ℕ) := [
    (1,1,10000,0),
    (2,2,100000000,0),
    (4,4,10000000000000000,0),
    (8,1,1000000000000000000,0),
    (9,9,16446656224567306450546719,653250214862),
    (18,18,4710205485960723409061042,696768456633311726464231),
    (36,36,40635434352328563002052249,185655662313552154592317),
    (72,1,49404109431900411529626855,45),
    (73,73,11092723416518450749691743,646615156327214733145209),
    (146,146,703208242372271664323133,542551444324340265036814),
    (292,292,63500717521047405107052821,1720343200349632842),
    (584,73,11510451640542111262072719,514013531337521154583766),
    (657,657,25620366411119611127066134,540602274829531908173351),
    (1314,1314,36141929691606711230713658,371821343534463928360144),
    (2628,2628,40366454313600452248100650,714710516411686003152436),
    (5256,73,70366636015733550131302960,153865031409135648436409),
    (5329,5329,58391606211947525724356325,14562056119286141495368),
    (10658,10658,5440014015336452426174641,256211471864547166272200),
    (21316,21316,14054407696314170228377053,195461642206486201243855),
    (42632,5329,48423129672415315267491204,440005180821701835221956),
    (47961,47961,51474757431451285002181003,370806571020366655130869),
    (95922,95922,38041819112017461031186769,705839211908230036003169),
    (191844,191844,70563648537034464057372141,554946201504262860033647),
    (383688,5329,8421400585756060066660848,11457504651526372692144),
    (389017,389017,28464738081341523869181547,723040192732321713536658),
    (778034,778034,2394572476662402865433321,62763124202571354406368),
    (1556068,1556068,10473524231467201927256925,414852313554093256186318),
    (3112136,389017,28486218314517164264513469,176127293034290507563017),
    (3501153,3501153,40235344523119616602381164,60722610146706721085426),
    (7002306,7002306,41655565082817023214006849,485361100043491205054407),
    (14004612,14004612,18725903031645371868182530,575640465448311364485651),
    (28009224,389017,1075871640922410249381558,161157041829492850292324),
    (28398241,28398241,34092265465217046028313055,656654482049711605590760),
    (56796482,56796482,18123522395827375354511663,234917172704091161561132),
    (113592964,113592964,39083904246869646252201335,365031512848114264176753),
    (227185928,28398241,24010568420058034553121138,532243170915572344495616),
    (255584169,255584169,58061612692469314243111320,641711311610172149082856),
    (511168338,511168338,64611621081830370007370302,252663163171511343602346),
    (1022336676,1022336676,36005012222860165600113540,96169465140416806023056),
    (2044673352,28398241,54704844100660164154413767,41260285562335028212448),
    (2073071593,2073071593,287058315404696968075439,325510086722271957715529),
    (4146143186,4146143186,45342140400157076119672704,6063006564325033433),
    (8292286372,8292286372,44663038566107653806720222,62440471549314015296958),
    (16584572744,2073071593,42330406077139254942200526,453140722823554320450243),
    (18657644337,18657644337,11123905027209231668471633,503513423052296147145838),
    (37315288674,37315288674,20486471122014104305283658,540858174906274417153759),
    (74630577348,74630577348,66003235315330403110132417,126842554454470557356009),
    (149261154696,2073071593,31176620106964056756083565,310055725212165009510557)]
  let bez : List (ℕ × ℕ) := [
    (66146750440869177055227055,431125012443604213286341),
    (71494734052958712101452541,254652405239342402694052),
    (29500108591731164918302425,422848486010411113681941),
    (39510253675670482357493427,534337086057333024621407),
    (58231271342236101544216410,566560590824474929036930),
    (69031612311831026925626935,436601006800421607011664)]
  refine check_index 14 73 936365546324471035053644515 ops bez (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · unfold ops bez
    decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 38000000 in
lemma small_case_15 :
    ∃ q : ℚ[X], p 15 = X * (X - 1) ^ (15 % 2) * q ∧ Irreducible q := by
  let ops : List (ℕ × ℕ × ℕ × ℕ) := [
    (1,1,10000,0),
    (2,2,100000000,0),
    (4,4,10000000000000000,0),
    (8,1,1000000000000000000,0),
    (9,9,10050712041302031107001110,60017031007),
    (18,1,5101709091712010315140207,3),
    (19,19,18010114041217111802161614,171112040107081707131304),
    (38,38,18101706121810021409091008,60711031813160005121809),
    (76,76,13001102151515041313080215,61314160011071604070617),
    (152,19,17050914011006101016180906,100106081316120605131601),
    (171,171,8000601050109161805061715,51302091214111707070510),
    (342,19,2040512050003161110010411,120504030407040604130014),
    (361,361,6031711020616101302071004,50118140716111009020015),
    (722,722,3180110100205060503010513,70709151716150604050415),
    (1444,1444,5040511100402011417161407,160205070018160411120212),
    (2888,361,12031306110107161103010703,31601030908070600161409),
    (3249,3249,1716120506151004131600,91404050918100810010507),
    (6498,361,4080015070103100217170613,14110116000303021311),
    (6859,6859,7101406160512010213091303,10410130518051805181613),
    (13718,13718,13140411001214181218131213,90406180507041316161418),
    (27436,27436,3181706181102010508090300,71818010312130502160009),
    (54872,6859,1171014110307151705021212,150613101809151012140416),
    (61731,61731,16081014170617110500150318,61409150414090517021703),
    (123462,6859,6020800130800111510170603,41002000205101812001115),
    (130321,130321,2021405030218020802181600,71115051301161103121307),
    (260642,260642,10130405110703161316040815,51010150113160501171001),
    (521284,521284,12020105041614140411001602,110202160113081700140313),
    (1042568,130321,5101102171514180204071316,140717141803010916131507),
    (1172889,1172889,18150205071007000306090418,171113040707131806040012),
    (2345778,130321,15060215011012181514151203,21507081006051517150908),
    (2476099,2476099,8000706111007001718070006,11612050607110515140815),
    (4952198,4952198,17061711160417141118001406,40012081804171105040117),
    (9904396,9904396,3181603031400140410180203,50809130812060515001713),
    (19808792,2476099,13040416011218170110080605,41801170210140107150201),
    (22284891,22284891,12011804170809150413050014,71602040805090803001017),
    (44569782,2476099,6040505131406041500140711,160915151714080211090503)]
  let bez : List (ℕ × ℕ) := [
    (12090613011104160402010710,180200000116021213070803),
    (11060015061000170105040011,181312041817081311181211),
    (6070509131414140907180508,110009040418020408041702),
    (10020810120415071717051614,180207030100060410171015),
    (6100303031600020607050904,81409050900120910060817),
    (12131009171011081606120910,141514051615120918160113)]
  refine check_index 15 19 1600181111141416161414180904 ops bez (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · unfold ops bez
    decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 38000000 in
lemma small_case_16 :
    ∃ q : ℚ[X], p 16 = X * (X - 1) ^ (16 % 2) * q ∧ Irreducible q := by
  let ops : List (ℕ × ℕ × ℕ × ℕ) := [
    (1,1,10000,0),
    (2,1,1000000,0),
    (3,3,1000000000000,0),
    (6,1,100000000000000,0),
    (7,7,10000000000000000000000000000,0),
    (14,1,11725301705142212020309030402,2),
    (15,15,51123192107002730032708022600,208072915181128002720061827),
    (30,1,161520163025041601062316102010,10),
    (31,31,60903010912011006230017171621,1615022910030901142201032214),
    (62,31,302717182517301407121918140402,609042029222106150417082609),
    (93,93,201518050704162717011310103003,218162808130515130007161630),
    (186,31,82908060716000016092024122111,2015110908240902081526210912),
    (217,217,231027121015091100051916301022,402240721281423262818282525),
    (434,31,140011261326131119010424162104,2310051101110709270001110601),
    (465,465,291901041922090715051116030401,2020151717051407082018192116),
    (930,31,281021302421100818072223140321,2919112220221408181524201411),
    (961,961,292920013030150916291808270005,1822283011210911140313180229),
    (1922,961,171709292927240501200409210214,1215060706242117241410041402),
    (2883,2883,210825110026242200140112130827,2029092125041307112330091117),
    (5766,961,300328152030062500070111120327,2929191207060609031315292818),
    (6727,6727,132116232401093027081102051619,221232402081323081823040303),
    (13454,961,171326020510270209171513170218,1525031211101912110517013022),
    (14415,14415,1813170907020813181812042308,2005022911220216172012292525),
    (28830,961,250530091626111014062213282130,16192727001518182719180717),
    (29791,29791,110806170025121804031520210702,1014101412061425170224211601),
    (59582,29791,301001170722190115062503261318,2306111320150909151714000020),
    (89373,89373,132029051028210909280823182021,224060223121203052515280307),
    (178746,29791,152316170918072315232028141502,3013080802091313262215021323),
    (208537,208537,92519093020132702242224031821,1601282324111502242503191717),
    (417074,29791,51616151506211322121322001929,1623201309271519290014012319),
    (446865,446865,90008221307011016060617291204,1929060411210403042828192600),
    (893730,29791,152220230313181504132115071514,1613162613231510282405170018),
    (923521,923521,152812060002292313100214251601,1603252005002809042815021722),
    (1847042,923521,292110002722143021061528061424,1628122730251907041224080310),
    (2770563,2770563,101802142015212030002723280004,826032823170101241004160717),
    (5541126,923521,140514092220161116052900140720,2109061626150204282303131926),
    (6464647,6464647,270425141223192127212509141719,2021171509030304282101170322),
    (12929294,923521,302205210826132505192122191420,410070627172910112610241402),
    (13852815,13852815,212014131229051902122611032200,207282630180023292924221403),
    (27705630,923521,260013231303120224021004220616,1015002211172523120619150716),
    (28629151,28629151,190513021002062024201906281422,1919201723200028110006201114),
    (57258302,28629151,150400110104291405101423091719,2708252201000703290028011708),
    (85887453,85887453,41911151108081422161212151328,1608022009201909141926190208),
    (171774906,28629151,200027132121181630281607040707,2218140325080821042800231724),
    (200404057,200404057,250630142824100510130104202030,2525061915042322090926082212),
    (400808114,28629151,262521102304220814160706282521,2900060617301005251509170906),
    (429437265,429437265,272829180503042802212224180110,1915211612231029211009283003),
    (858874530,28629151,302709080821050826080724200528,908152705192321121607000723),
    (887503681,887503681,112822040425261524171524030510,218171106282020141908150201),
    (1775007362,887503681,281619080801180222161612051513,920101715172125302123141812),
    (2662511043,2662511043,22816082020260121002201181717,1812132018080522151605292403),
    (5325022086,887503681,242100050115212102071829070327,2717080020300301090704173016),
    (6212525767,6212525767,121328300729100817272411010825,506120603240801000118221409),
    (12425051534,887503681,2817080810231003150206142606,709290300232026140109001119),
    (13312555215,13312555215,60914142304150216062514140417,180013122330241526020912),
    (26625110430,887503681,51227251326141010192328062022,1915051616062923030225231811)]
  let bez : List (ℕ × ℕ) := [
    (32129232705242900272729051902,321141229050822172510242712),
    (171121262423281629240222141914,2217210224092815192509120417),
    (210027050401042126030527100311,2720201118120017240221130712),
    (140525130128222003191212203005,1708291029300114283007262024),
    (133013122522020711172920091213,2504171515292612061210180210),
    (40023131821152930281823112801,2322050222182522172330301004),
    (282217130819260106121716152716,125200010000515281801262121)]
  refine check_index 16 31 16150703160713242025301411142930 ops bez (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · decide +kernel
  · unfold ops bez
    decide +kernel

lemma initial_cases {n : ℕ} (hn : 3 ≤ n) (he : n ≠ 4) (hu : n ≤ 16) :
    ∃ q : ℚ[X], p n = X * (X - 1) ^ (n % 2) * q ∧ Irreducible q := by
  interval_cases n
  · exact small_case_3
  · contradiction
  · exact small_case_5
  · exact small_case_6
  · exact small_case_7
  · exact small_case_8
  · exact small_case_9
  · exact small_case_10
  · exact small_case_11
  · exact small_case_12
  · exact small_case_13
  · exact small_case_14
  · exact small_case_15
  · exact small_case_16

end InitialCases

/-- All indices below the cut, with no prime distribution inputs. -/
lemma below_cutoff {n : ℕ} (hn : 3 ≤ n) (he : n ≠ 4) (hu : n < 1000000) :
    ∃ q : ℚ[X], p n = X * (X - 1) ^ (n % 2) * q ∧ Irreducible q := by
  rcases lt_or_ge n 17 with h | h
  · exact initial_cases hn he (by omega)
  apply criterion n hn
  exact .inl ⟨h, finite_range (by rw [Nat.even_iff]; omega) (by omega) (by omega)⟩

lemma all_indices (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 3 ≤ n) (hne : n ≠ 4) :
    ∃ q : ℚ[X], p n = X * (X - 1) ^ (n % 2) * q ∧ Irreducible q := by
  rcases lt_or_ge n 1000000 with ht | ht
  · exact below_cutoff hn hne ht
  · exact large_index h₁ h₂ ht

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342321.main := by
  intro h₁ h₂
  constructor
  · intro n hn he
    simpa only [Nat.even_iff.mp he, pow_zero, mul_one] using
      all_indices h₁ h₂ n (by omega) (by omega)
  · intro n hn ho
    have hm := Nat.odd_iff.mp ho
    simpa only [hm, pow_one, show (X : ℚ[X]) * (X - 1) = X ^ 2 - X by ring] using
      all_indices h₁ h₂ n hn (by omega)

end OMA.R_oeis_a342321_R2
