import OMAReductions.R_oeis_a322043_R1_H2_R1_H1_R1

-- Step oeis-a322043.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a322043.R1.H2.R1.H1.R1
-- Credit: @Pampasgras
-- H2 := ∀ k : ℕ, 203 < k → k ≤ 353 → OMA.S_oeis_a322043.Z k → ∃ m : ℕ, k = 53 + 429 * m * (m + 1) / 2
--
-- No k in the band is a zero at all. Coefficient k of the product over Icc 1 k equals coefficient k of
-- the product over Icc 1 353. All coefficients 0..353 of that product are computed modulo 2^32 in one
-- number (33-bit lanes, one lane per coefficient), factor by factor, and the kernel checks that lanes
-- 204..353 are nonzero (decide +kernel). Nonzero modulo 2^32 implies nonzero.

open PowerSeries

namespace A322043Band


-- The next two lemmas are copied from reductions/oeis-a322043.R1.lean (@tarnhold), where they are private.
lemma coeff_mul_one_sub_pow_gt (F : PowerSeries ℤ) {k m : ℕ} (hkm : k < m) (r : ℕ) :
    coeff k (F * ((1 : PowerSeries ℤ) - X ^ m) ^ r) = coeff k F := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, map_sub, coeff_mul_X_pow',
      if_neg (by omega), sub_zero, ih]

lemma coeff_prod_Icc_extend {k M : ℕ} (hkM : k ≤ M) :
    coeff k (∏ m ∈ Finset.Icc 1 k, ((1 : PowerSeries ℤ) - X ^ m) ^ 15) =
      coeff k (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ m) ^ 15) := by
  obtain ⟨d, rfl⟩ : ∃ d, M = k + d := ⟨M - k, by omega⟩
  clear hkM
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih, show k + (d + 1) = (k + d) + 1 by omega,
        Finset.prod_Icc_succ_top (by omega),
        coeff_mul_one_sub_pow_gt _ (by omega) 15]

/-- Lanes `f 0, ..., f (n-1)` of 33 bits each, packed little-endian in one number. -/
def pk (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, f i * 2 ^ (33 * i)

lemma pk_succ (f : ℕ → ℕ) (n : ℕ) : pk f (n + 1) = pk f n + 2 ^ (33 * n) * f n := by
  simp only [pk, Finset.sum_range_succ]
  ring

lemma pk_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) : pk f n = pk g n :=
  Finset.sum_congr rfl (fun i hi => by rw [h i (Finset.mem_range.mp hi)])

lemma pk_add (f g : ℕ → ℕ) (n : ℕ) : pk f n + pk g n = pk (fun i => f i + g i) n := by
  simp only [pk, ← Finset.sum_add_distrib, add_mul]

lemma pk_lt (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i < n, f i < 2 ^ 33) : pk f n < 2 ^ (33 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk_succ]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f n + 1 ≤ 2 ^ 33 := hf n (by omega)
    have h3 : 2 ^ (33 * (n + 1)) = 2 ^ (33 * n) * 2 ^ 33 := by rw [← pow_add, Nat.mul_succ]
    have h4 := Nat.mul_le_mul_left (2 ^ (33 * n)) h2
    rw [h3]
    rw [mul_add, mul_one] at h4
    omega

lemma pk_split (g : ℕ → ℕ) (a b : ℕ) :
    pk g (a + b) = pk g a + 2 ^ (33 * a) * pk (fun i => g (a + i)) b := by
  induction b with
  | zero => simp [pk]
  | succ b ih =>
    rw [← add_assoc, pk_succ, ih, pk_succ]
    ring

lemma pk_sub (f g : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, g i ≤ f i) :
    pk f n - pk g n = pk (fun i => f i - g i) n := by
  have e := pk_add (fun i => f i - g i) g n
  have e2 : pk (fun i => f i - g i + g i) n = pk f n :=
    pk_congr (fun i hi => Nat.sub_add_cancel (h i hi))
  omega

lemma and_split (A B a b c : ℕ) (hA : A < 2 ^ c) (hB : B < 2 ^ c) :
    (A + 2 ^ c * a) &&& (B + 2 ^ c * b) = (A &&& B) + 2 ^ c * (a &&& b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, add_comm A, add_comm B, add_comm (A &&& B),
    Nat.testBit_two_pow_mul_add _ hA, Nat.testBit_two_pow_mul_add _ hB,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hB)]
  split <;> simp [Nat.testBit_and]

lemma pk_and (f g : ℕ → ℕ) (n : ℕ) (hf : ∀ i < n, f i < 2 ^ 33) (hg : ∀ i < n, g i < 2 ^ 33) :
    pk f n &&& pk g n = pk (fun i => f i &&& g i) n := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk_succ, pk_succ, pk_succ,
      and_split _ _ _ _ _ (pk_lt f n (fun i hi => hf i (by omega)))
        (pk_lt g n (fun i hi => hg i (by omega))),
      ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))]

lemma pk_shift_mod (f : ℕ → ℕ) (n m : ℕ) (hf : ∀ i < n, f i < 2 ^ 33) :
    pk f n * 2 ^ (33 * m) % 2 ^ (33 * n) = pk (fun i => if m ≤ i then f (i - m) else 0) n := by
  set g : ℕ → ℕ := fun i => if m ≤ i then f (i - m) else 0 with hg
  have h1 : pk g (m + n) = 2 ^ (33 * m) * pk f n := by
    rw [pk_split]
    have h0 : pk g m = 0 := Finset.sum_eq_zero (fun i hi => by
      have : ¬ m ≤ i := by have := Finset.mem_range.mp hi; omega
      simp [hg, this])
    have hf' : pk (fun i => g (m + i)) n = pk f n := pk_congr (fun i _ => by simp [hg])
    rw [h0, hf', zero_add]
  have h2 : pk g (n + m) = pk g n + 2 ^ (33 * n) * pk (fun i => g (n + i)) m := pk_split g n m
  have hlt : pk g n < 2 ^ (33 * n) := pk_lt g n (fun i hi => by
    simp only [hg]
    split_ifs
    · exact hf _ (by omega)
    · norm_num)
  rw [mul_comm, ← h1, add_comm m n, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

lemma pk_lane (f : ℕ → ℕ) (n k : ℕ) (hk : k < n) (hf : ∀ i < n, f i < 2 ^ 33) :
    pk f n / 2 ^ (33 * k) % 2 ^ 33 = f k := by
  obtain ⟨j, rfl⟩ : ∃ j, n = k + 1 + j := ⟨n - k - 1, by omega⟩
  rw [pk_split, pk_succ]
  have hlt := pk_lt f k (fun i hi => hf i (by omega))
  have e : pk f k + 2 ^ (33 * k) * f k + 2 ^ (33 * (k + 1)) * pk (fun i => f (k + 1 + i)) j =
      pk f k + 2 ^ (33 * k) * (f k + 2 ^ 33 * pk (fun i => f (k + 1 + i)) j) := by ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf k (by omega))]

/-- The same packing by recursion (computable in the kernel). -/
def rp (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => rp c n + 2 ^ (33 * n) * c

lemma rp_eq (c n : ℕ) : rp c n = pk (fun _ => c) n := by
  induction n with
  | zero => simp [rp, pk]
  | succ n ih => rw [rp, ih, pk_succ]

/-- Number of lanes: coefficients `0 .. 353`. -/
def L : ℕ := 354

def MR : ℕ := rp 4294967295 L
def OR : ℕ := rp 1 L

/-- Multiply by `1 - X ^ m`, lane by lane modulo `2 ^ 32`, truncated to `L` lanes. -/
def step (m P : ℕ) : ℕ := (P + (MR - P * 2 ^ (33 * m) % 2 ^ (33 * L)) + OR) &&& MR

/-- Coefficient `i` of `F` modulo `2 ^ 32`. -/
noncomputable def rep (F : PowerSeries ℤ) (i : ℕ) : ℕ := (coeff i F % 4294967296).toNat

lemma rep_lt (F : PowerSeries ℤ) (i : ℕ) : rep F i < 4294967296 := by
  unfold rep
  omega

lemma step_spec (m : ℕ) (F : PowerSeries ℤ) :
    step m (pk (rep F) L) = pk (rep (F * (1 - X ^ m))) L := by
  have hF : ∀ i < L, rep F i < 2 ^ 33 := fun i _ => by
    have := rep_lt F i
    simp only [Nat.reducePow]
    omega
  have hsh : ∀ i < L, (if m ≤ i then rep F (i - m) else 0) ≤ 4294967295 := by
    intro i _
    split_ifs
    · have := rep_lt F (i - m)
      omega
    · omega
  unfold step MR OR
  rw [rp_eq, rp_eq, pk_shift_mod _ _ _ hF, pk_sub _ _ _ hsh, pk_add, pk_add, pk_and]
  · apply pk_congr
    intro i _
    rw [show (4294967295 : ℕ) = 2 ^ 32 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    simp only [rep, mul_sub, mul_one, map_sub, coeff_mul_X_pow', Nat.reducePow]
    split_ifs <;> omega
  · intro i _
    have := rep_lt F i
    simp only [Nat.reducePow]
    omega
  · intro i _
    simp only [Nat.reducePow]
    omega

def powStep (m : ℕ) : ℕ → ℕ → ℕ
  | 0, P => P
  | r + 1, P => step m (powStep m r P)

lemma powStep_spec (m r : ℕ) (F : PowerSeries ℤ) :
    powStep m r (pk (rep F) L) = pk (rep (F * (1 - X ^ m) ^ r)) L := by
  induction r with
  | zero => simp [powStep]
  | succ r ih => rw [powStep, ih, step_spec, pow_succ, mul_assoc]

def etaP : ℕ → ℕ
  | 0 => 1
  | m + 1 => powStep (m + 1) 15 (etaP m)

lemma pk_rep_one : pk (rep 1) L = 1 := by
  unfold pk
  rw [Finset.sum_eq_single 0]
  · simp [rep]
  · intro b _ hb
    simp [rep, coeff_one, hb]
  · simp [L]

lemma etaP_spec (K : ℕ) :
    etaP K = pk (rep (∏ m ∈ Finset.Icc 1 K, ((1 : PowerSeries ℤ) - X ^ m) ^ 15)) L := by
  induction K with
  | zero => simp [etaP, pk_rep_one]
  | succ m ih => rw [etaP, ih, powStep_spec, Finset.prod_Icc_succ_top (by omega)]

set_option maxRecDepth 100000 in
lemma check_band : ∀ k < 150, etaP 353 / 2 ^ (33 * (k + 204)) % 2 ^ 33 ≠ 0 := by
  decide +kernel

theorem band (k : ℕ) (hlo : 203 < k) (hhi : k ≤ 353) : ¬ OMA.S_oeis_a322043.Z k := by
  intro hZ
  unfold OMA.S_oeis_a322043.Z at hZ
  rw [coeff_prod_Icc_extend (M := 353) hhi] at hZ
  have hl := pk_lane (rep (∏ m ∈ Finset.Icc 1 353, ((1 : PowerSeries ℤ) - X ^ m) ^ 15)) L k
    (by unfold L; omega) (fun i _ => by
      have := rep_lt (∏ m ∈ Finset.Icc 1 353, ((1 : PowerSeries ℤ) - X ^ m) ^ 15) i
      simp only [Nat.reducePow]
      omega)
  rw [← etaP_spec, rep, hZ] at hl
  have hc := check_band (k - 204) (by omega)
  rw [show k - 204 + 204 = k by omega] at hc
  exact hc (by rw [hl]; rfl)

end A322043Band

theorem OMA.solution : OMA.R_oeis_a322043_R1_H2_R1_H1_R1.H2 :=
  fun k hlo hhi hZ => absurd hZ (A322043Band.band k hlo hhi)
