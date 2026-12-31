import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Reduction mse-3683851.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1
-- Credit: @bigdegenenergy
-- Split of the end-smooth core for 64 <= k <= 67 by the exponent of 2 in the anchor term.
-- The anchor divides lcm(1, ..., 66), so its exponent of 2 is at most 6. Each part is the
-- same finite divisor check over about one quarter of the divisors (Python mirror: no
-- counterexample for any divisor).

namespace OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

/-- End-smooth core for `64 ≤ k ≤ 67`, anchor exponent of 2 at most 1. -/
def H1 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id →
    64 ≤ k → k ≤ 67 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i)) ∧
      (n + i).factorization 2 ≤ 1) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

/-- End-smooth core for `64 ≤ k ≤ 67`, anchor exponent of 2 2 or 3. -/
def H2 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id →
    64 ≤ k → k ≤ 67 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i)) ∧
      2 ≤ (n + i).factorization 2 ∧ (n + i).factorization 2 ≤ 3) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

/-- End-smooth core for `64 ≤ k ≤ 67`, anchor exponent of 2 4 or 5. -/
def H3 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id →
    64 ≤ k → k ≤ 67 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i)) ∧
      4 ≤ (n + i).factorization 2 ∧ (n + i).factorization 2 ≤ 5) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

/-- End-smooth core for `64 ≤ k ≤ 67`, anchor exponent of 2 at least 6. -/
def H4 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id →
    64 ≤ k → k ≤ 67 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i)) ∧
      6 ≤ (n + i).factorization 2) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 n k S A hc hsq hL hk hw hanchor h0 hlast hcard
  obtain ⟨i, hi, hd⟩ := hanchor
  by_cases e1 : (n + i).factorization 2 ≤ 1
  · exact h1 n k hc hsq hL hk hw ⟨i, hi, hd, e1⟩ h0 hlast hcard
  by_cases e3 : (n + i).factorization 2 ≤ 3
  · exact h2 n k hc hsq hL hk hw ⟨i, hi, hd, by omega, e3⟩ h0 hlast hcard
  by_cases e5 : (n + i).factorization 2 ≤ 5
  · exact h3 n k hc hsq hL hk hw ⟨i, hi, hd, by omega, e5⟩ h0 hlast hcard
  exact h4 n k hc hsq hL hk hw ⟨i, hi, hd, by omega⟩ h0 hlast hcard

end OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

section

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

def smallPrimes (k : ℕ) : Finset ℕ := (Finset.range k).filter Nat.Prime

def smoothIndices (n k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)

def intervalLCM (k : ℕ) : ℕ := (Finset.Icc 1 (k - 1)).lcm id

def distance (i j : ℕ) : ℕ := max (i - j) (j - i)

def otherSmooth (n k i : ℕ) : Finset ℕ := (smoothIndices n k).erase i

def HasAnchor (n k : ℕ) : Prop :=
  ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i)

private theorem otherSmooth_ne (n k i j : ℕ) (hj : j ∈ otherSmooth n k i) : j ≠ i :=
  (Finset.mem_erase.mp hj).1

private theorem distance_pos {i j : ℕ} (hne : j ≠ i) : 0 < distance i j := by
  unfold distance
  omega

private theorem distanceLCM_dvd (n k i : ℕ) (hi : i ∈ smoothIndices n k) :
    (otherSmooth n k i).lcm (distance i) ∣ intervalLCM k := by
  have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  apply Finset.lcm_dvd
  intro j hj
  have hjk := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).1
  apply Finset.dvd_lcm (f := id)
  exact Finset.mem_Icc.mpr ⟨distance_pos (otherSmooth_ne n k i j hj), by omega⟩

def count (R n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Nat.add (count R n j) (cond (Nat.beq (Nat.mod R (Nat.add n j)) 0) 1 0)

theorem count_eq (R n : ℕ) (w : ℕ) :
    ((Finset.range w).filter (fun j => R % (n + j) = 0)).card = count R n w := by
  induction w with
  | zero => simp [count]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hj : j ∉ (Finset.range j).filter (fun a => R % (n + a) = 0) := by simp
    by_cases hh : R % (n + j) = 0
    · have hb : Nat.beq (Nat.mod R (Nat.add n j)) 0 = true := Nat.beq_eq.mpr hh
      simp only [count, hb, cond_true]
      simp [hh, ih, Finset.card_insert_of_notMem hj]
    · have hb : Nat.beq (Nat.mod R (Nat.add n j)) 0 = false := by
        cases he : Nat.beq (Nat.mod R (Nat.add n j)) 0
        · rfl
        · exact (hh (Nat.eq_of_beq_eq_true he)).elim
      simp only [count, hb, cond_false]
      simp [hh, ih]

private theorem count_bound (n k R base w : ℕ) (hbase : base ≤ n)
    (hend : n + k ≤ base + w)
    (hdvd : ∀ i ∈ smoothIndices n k, n + i ∣ R) :
    (smoothIndices n k).card ≤ count R base w := by
  rw [← count_eq]
  refine Finset.card_le_card_of_injOn (fun i => n + i - base) ?_ ?_
  · intro i hi
    have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have he : base + (n + i - base) = n + i := by omega
    simp only [Finset.coe_filter, Finset.mem_range]
    exact ⟨by omega, by rw [he]; exact Nat.mod_eq_zero_of_dvd (hdvd i hi)⟩
  · intro i _ j _ he
    simp only at he
    omega

def window (R a w cap : ℕ) (primes : List ℕ) (n : ℕ) : Bool :=
  Nat.ble n (a * a) || Nat.ble (count R n w) cap ||
    primes.any (fun p => Nat.ble n p && Nat.blt p (n + a))

def checkAnchor (R a w cap : ℕ) (primes : List ℕ) (g : ℕ) : Bool :=
  Nat.ble g (a * a) || Nat.ble (count R (g - (w - 1)) (2 * w - 1)) cap ||
    (List.range w).all (fun i => window R a w cap primes (g - i))

theorem checkAnchor_sound (n k g R a w cap : ℕ) (primes : List ℕ)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hng : n ≤ g) (hgn : g < n + k)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hdvd : ∀ i ∈ smoothIndices n k, n + i ∣ R)
    (h : checkAnchor R a w cap primes g = true) :
    (smoothIndices n k).card ≤ cap := by
  have hna : a * a < n := by
    rw [← Nat.pow_two]
    exact (Nat.pow_le_pow_left ha 2).trans_lt hn
  simp only [checkAnchor, Bool.or_eq_true, Nat.ble_eq] at h
  rcases h with (h | h) | h
  · omega
  · exact (count_bound n k R (g - (w - 1)) (2 * w - 1) (by omega) (by omega) hdvd).trans h
  · have hg : g - n < w := by omega
    have he : g - (g - n) = n := by omega
    have ht := List.all_eq_true.mp h (g - n) (List.mem_range.mpr hg)
    rw [he] at ht
    simp only [window, Bool.or_eq_true, Nat.ble_eq] at ht
    rcases ht with (ht | ht) | ht
    · omega
    · exact (count_bound n k R n w le_rfl (by omega) hdvd).trans ht
    · obtain ⟨p, hp, hcond⟩ := List.any_eq_true.mp ht
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcond
      have hne := hcomp p hp (p - n) (by omega)
      have : n + (p - n) = p := by omega
      exact (hne this).elim

def screen (R g p : ℕ) : Bool :=
  !(Nat.beq (Nat.mod g p) 0) || Nat.beq (Nat.mod R (g - p)) 0 ||
    Nat.beq (Nat.mod R (g + p)) 0

def screen4 (R g p : ℕ) : Bool :=
  !(Nat.beq (Nat.mod g p) 0) ||
    Nat.beq (Nat.mod R (g - p)) 0 || Nat.beq (Nat.mod R (g + p)) 0 ||
    Nat.beq (Nat.mod R (g - 2 * p)) 0 || Nat.beq (Nat.mod R (g + 2 * p)) 0 ||
    Nat.beq (Nat.mod R (g - 3 * p)) 0 || Nat.beq (Nat.mod R (g + 3 * p)) 0

def fastCheck (R a w cap : ℕ) (primes sieves sieves4 : List ℕ) (g : ℕ) : Bool :=
  !(sieves.all (screen R g)) || !(sieves4.all (screen4 R g)) || checkAnchor R a w cap primes g

private theorem prime_dvd_lcm_mem (p : ℕ) (hp : p.Prime) (f : ℕ → ℕ) (A : Finset ℕ)
    (hd : p ∣ A.lcm f) : ∃ j ∈ A, p ∣ f j := by
  induction A using Finset.induction_on with
  | empty =>
    exact (hp.not_dvd_one (by simpa using hd)).elim
  | @insert j A hj ih =>
    rw [Finset.lcm_insert] at hd
    rcases hp.dvd_or_dvd_of_dvd_lcm hd with hd | hd
    · exact ⟨j, Finset.mem_insert_self _ _, hd⟩
    · obtain ⟨v, hv, hdv⟩ := ih hd
      exact ⟨v, Finset.mem_insert_of_mem hv, hdv⟩

private theorem screen_sound (n k w R i p : ℕ) (hw : k ≤ w)
    (hi : i ∈ smoothIndices n k) (hg : n + i ∣ (otherSmooth n k i).lcm (distance i))
    (hp : p.Prime) (hpw : w ≤ 2 * p)
    (hdvd : ∀ j ∈ smoothIndices n k, n + j ∣ R) :
    screen R (n + i) p = true := by
  by_cases hd : p ∣ n + i
  · obtain ⟨j, hj, hdist⟩ := prime_dvd_lcm_mem p hp _ _ (hd.trans hg)
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hjs).1
    have hdist_lt : distance i j < 2 * p := by unfold distance; omega
    obtain ⟨v, hv⟩ := hdist
    have hvp : 0 < v := by
      have hpos := distance_pos hne
      by_contra! h
      simp [show v = 0 by omega] at hv
      omega
    have hvone : v = 1 := by
      by_contra hv'
      have htwo : 2 ≤ v := by omega
      have hmul := Nat.mul_le_mul_left p htwo
      omega
    have he : distance i j = p := by simpa [hvone] using hv
    have hmod := Nat.mod_eq_zero_of_dvd (hdvd j hjs)
    simp only [screen, Bool.or_eq_true, Nat.beq_eq]
    by_cases hij : i ≤ j
    · right
      have he' : n + i + p = n + j := by unfold distance at he; omega
      rw [he']; exact hmod
    · left
      right
      have he' : n + i - p = n + j := by unfold distance at he; omega
      rw [he']; exact hmod
  · have hb : Nat.beq (Nat.mod (n + i) p) 0 = false := by
      cases hh : Nat.beq (Nat.mod (n + i) p) 0
      · rfl
      · exact (hd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hh))).elim
    simp only [screen, hb, Bool.not_false, Bool.true_or]

private theorem screen4_sound (n k w R i p : ℕ) (hw : k ≤ w)
    (hi : i ∈ smoothIndices n k) (hg : n + i ∣ (otherSmooth n k i).lcm (distance i))
    (hp : p.Prime) (hpw : w ≤ 4 * p)
    (hdvd : ∀ j ∈ smoothIndices n k, n + j ∣ R) :
    screen4 R (n + i) p = true := by
  by_cases hd : p ∣ n + i
  · obtain ⟨j, hj, hdist⟩ := prime_dvd_lcm_mem p hp _ _ (hd.trans hg)
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hjs).1
    have hdist_lt : distance i j < 4 * p := by unfold distance; omega
    obtain ⟨v, hv⟩ := hdist
    have hvp : 0 < v := by
      have hpos := distance_pos hne
      by_contra! h
      simp [show v = 0 by omega] at hv
      omega
    have hvle : v ≤ 3 := by
      by_contra! hv'
      have hmul := Nat.mul_le_mul_left p hv'
      omega
    have hmod := Nat.mod_eq_zero_of_dvd (hdvd j hjs)
    simp only [screen4, Bool.or_eq_true, Nat.beq_eq]
    rcases (show v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl
    · by_cases hij : i ≤ j
      · left; left; left; left; right
        have he' : n + i + p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; left; left; left; left; right
        have he' : n + i - p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
    · by_cases hij : i ≤ j
      · left; left; right
        have he' : n + i + 2 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; left; left; right
        have he' : n + i - 2 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
    · by_cases hij : i ≤ j
      · right
        have he' : n + i + 3 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; right
        have he' : n + i - 3 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
  · have hb : Nat.beq (Nat.mod (n + i) p) 0 = false := by
      cases hh : Nat.beq (Nat.mod (n + i) p) 0
      · rfl
      · exact (hd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hh))).elim
    simp only [screen4, hb, Bool.not_false, Bool.true_or]

def visit (test : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], x => test x
  | (p, e) :: rest, x =>
    (List.range e).all (fun j => visit test rest (Nat.mul x (Nat.pow p j)))

theorem visit_sound (test : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (x : ℕ), visit test ps x = true →
      (∀ pe ∈ ps, f pe.1 < pe.2) →
      test (x * (ps.map (fun pe => pe.1 ^ f pe.1)).prod) = true := by
  intro ps
  induction ps with
  | nil => intro x h _; simpa [visit] using h
  | cons pair rest ih =>
    obtain ⟨p, e⟩ := pair
    intro x h hf
    have hfe : f p < e := hf (p, e) (by simp)
    simp only [visit] at h
    have hj := List.all_eq_true.mp h (f p) (List.mem_range.mpr hfe)
    simpa only [List.map_cons, List.prod_cons, Nat.mul_assoc] using
      ih (x * p ^ f p) hj (fun pe hpe => hf pe (by simp [hpe]))

theorem anchor_parts (L g : ℕ) (ps : List (ℕ × ℕ)) (hL : L ≠ 0) (hg : g ≠ 0)
    (hd : g ∣ L) (hnd : (ps.map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (ps.map Prod.fst).toFinset) :
    (ps.map (fun pe => pe.1 ^ g.factorization pe.1)).prod = g := by
  change (ps.map ((fun p => p ^ g.factorization p) ∘ Prod.fst)).prod = g
  rw [← List.map_map]
  rw [← List.prod_toFinset _ hnd]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hg]
  symm
  apply Finsupp.prod_of_support_subset
  · rw [Nat.support_factorization]
    exact (Nat.primeFactors_mono hd hL).trans hps
  · intro _ _
    simp

private theorem smooth_dvd (n k i R M : ℕ) (hn : 0 < n) (hR : R ≠ 0)
    (hi : i ∈ smoothIndices n k) (hbound : n + i ≤ M)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p M ∣ R) :
    n + i ∣ R := by
  have hm : n + i ≠ 0 := by omega
  rw [← Nat.factorization_prime_le_iff_dvd hm hR]
  intro p hp
  by_cases hpi : p ∈ (n + i).primeFactors
  · have hpk := (Finset.mem_filter.mp hi).2 p hpi
    have hpR := hrP p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpk, hp⟩)
    have hpow : p ^ (n + i).factorization p ≤ n + i :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd _ _)
    exact (hp.pow_dvd_iff_le_factorization hR).mp
      ((Nat.pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt (hpow.trans hbound))).trans hpR)
  · have hzero : (n + i).factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpi
    simp [hzero]

theorem finite_case (n k L a w cap R : ℕ) (ps : List (ℕ × ℕ)) (primes sieves sieves4 : List ℕ)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hL : intervalLCM k ∣ L) (hL0 : L ≠ 0) (hR : R ≠ 0)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p (L + w) ∣ R)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hsieves : ∀ p ∈ sieves, p.Prime ∧ w ≤ 2 * p)
    (hsieves4 : ∀ p ∈ sieves4, p.Prime ∧ w ≤ 4 * p)
    (hnd : (ps.map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (ps.map Prod.fst).toFinset)
    (hpe : ∀ pe ∈ ps, L.factorization pe.1 < pe.2)
    (ht : visit (fastCheck R a w cap primes sieves sieves4) ps 1 = true)
    (ha1 : HasAnchor n k) :
    (smoothIndices n k).card ≤ cap := by
  obtain ⟨i, his, hlocal⟩ := ha1
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp his).1
  have hd : n + i ∣ L := hlocal.trans ((distanceLCM_dvd n k i his).trans hL)
  have hg0 : n + i ≠ 0 := by omega
  have hgL : n + i ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hd
  have hfac := (Nat.factorization_le_iff_dvd hg0 hL0).mpr hd
  have hcheck :=
    visit_sound _ (n + i).factorization ps 1 ht (fun pe hp => (hfac pe.1).trans_lt (hpe pe hp))
  rw [Nat.one_mul, anchor_parts L (n + i) ps hL0 hg0 hd hnd hps] at hcheck
  have hall : ∀ j ∈ smoothIndices n k, n + j ∣ R := by
    intro j hj
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact smooth_dvd n k j R (L + w) (by omega) hR hj (by omega) hrP
  have hs : sieves.all (screen R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen_sound n k w R i p hw his hlocal (hsieves p hp).1 (hsieves p hp).2 hall
  have hs4 : sieves4.all (screen4 R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen4_sound n k w R i p hw his hlocal (hsieves4 p hp).1 (hsieves4 p hp).2 hall
  have hpass : checkAnchor R a w cap primes (n + i) = true := by
    simpa only [fastCheck, hs, hs4, Bool.not_true, Bool.false_or] using hcheck
  exact checkAnchor_sound n k (n + i) R a w cap primes ha hw hn
    (by omega) (by omega) hcomp hall hpass

private theorem visit_cons (test : ℕ → Bool) (p e : ℕ) (rest : List (ℕ × ℕ)) (x : ℕ)
    (h : ∀ j < e, visit test rest (x * p ^ j) = true) :
    visit test ((p, e) :: rest) x = true :=
  List.all_eq_true.mpr (fun j hj => h j (List.mem_range.mp hj))

theorem finite_case2 (n k L a w cap R e : ℕ) (tail : List (ℕ × ℕ))
    (primes sieves sieves4 : List ℕ) (P : ℕ → Prop)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hL : intervalLCM k ∣ L) (hL0 : L ≠ 0) (hR : R ≠ 0)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p (L + w) ∣ R)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hsieves : ∀ p ∈ sieves, p.Prime ∧ w ≤ 2 * p)
    (hsieves4 : ∀ p ∈ sieves4, p.Prime ∧ w ≤ 4 * p)
    (hnd : (((2, e) :: tail).map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (((2, e) :: tail).map Prod.fst).toFinset)
    (hpe : ∀ pe ∈ (2, e) :: tail, L.factorization pe.1 < pe.2)
    (ht : ∀ j < e, P j →
      visit (fastCheck R a w cap primes sieves sieves4) tail (2 ^ j) = true)
    (ha1 : ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i) ∧
      P ((n + i).factorization 2)) :
    (smoothIndices n k).card ≤ cap := by
  obtain ⟨i, his, hlocal, hP⟩ := ha1
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp his).1
  have hd : n + i ∣ L := hlocal.trans ((distanceLCM_dvd n k i his).trans hL)
  have hg0 : n + i ≠ 0 := by omega
  have hfac := (Nat.factorization_le_iff_dvd hg0 hL0).mpr hd
  have h2e : (n + i).factorization 2 < e :=
    (hfac 2).trans_lt (hpe (2, e) (by simp))
  have hcheck :=
    visit_sound _ (n + i).factorization tail (2 ^ (n + i).factorization 2) (ht _ h2e hP)
      (fun pe hp => (hfac pe.1).trans_lt (hpe pe (by simp [hp])))
  have hprod := anchor_parts L (n + i) ((2, e) :: tail) hL0 hg0 hd hnd hps
  rw [List.map_cons, List.prod_cons] at hprod
  have key : 2 ^ (n + i).factorization 2 *
      (tail.map (fun pe => pe.1 ^ (n + i).factorization pe.1)).prod = n + i := hprod
  rw [key] at hcheck
  have hgL : n + i ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hd
  have hall : ∀ j ∈ smoothIndices n k, n + j ∣ R := by
    intro j hj
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact smooth_dvd n k j R (L + w) (by omega) hR hj (by omega) hrP
  have hs : sieves.all (screen R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen_sound n k w R i p hw his hlocal (hsieves p hp).1 (hsieves p hp).2 hall
  have hs4 : sieves4.all (screen4 R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen4_sound n k w R i p hw his hlocal (hsieves4 p hp).1 (hsieves4 p hp).2 hall
  have hpass : checkAnchor R a w cap primes (n + i) = true := by
    simpa only [fastCheck, hs, hs4, Bool.not_true, Bool.false_or] using hcheck
  exact checkAnchor_sound n k (n + i) R a w cap primes ha hw hn
    (by omega) (by omega) hcomp hall hpass

private def midParts : List (ℕ × ℕ) :=
  [(13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2), (47, 2), (53, 2), (59, 2), (61, 2)]

private def p11Parts : List (ℕ × ℕ) := (11, 2) :: midParts
private def p7Parts : List (ℕ × ℕ) := (7, 3) :: p11Parts
private def leafParts : List (ℕ × ℕ) := (5, 3) :: p7Parts
private def tailParts : List (ℕ × ℕ) := (3, 4) :: leafParts
private def highParts : List (ℕ × ℕ) := (2, 7) :: tailParts


private def highPrimes : List ℕ :=
  [4159, 4231, 4297, 4391, 4463, 4523, 4649, 4751, 4813, 4889, 4957, 5051, 5119, 5237, 5303, 5449, 5639, 5827, 6781, 6899]

private def highSieves : List ℕ := [61, 59, 53, 47, 43, 41, 37]

private def highSieves4 : List ℕ := [31, 29, 23, 19, 17]

private def highModulus : ℕ :=
  2558691406368218711275156455550480833087669557151904215174536437321354467890130547660228047569503905619950380209281511249257679982510019426085792465548757253916223087167025515908222832131960502133712709113110446702550599684665977302437725045070941522164336280783716968725830400884667221118409976815437630419588088154167580318361775784157106644977142073736032100753899367658797076620414488370158898641977141171180869663605648728980343855513600000000000000000000000000000000000000

private def highTest : ℕ → Bool :=
  fastCheck highModulus 64 67 18 highPrimes highSieves highSieves4

private theorem highLCM (k : ℕ) (ha : 64 ≤ k) (hw : k ≤ 67) :
    intervalLCM k ∣ 1182266884102822267511361600 := by
  interval_cases k <;> decide +kernel

private theorem highCap (k : ℕ) (ha : 64 ≤ k) (hw : k ≤ 67) :
    18 ≤ (smallPrimes k).card := by
  interval_cases k <;> decide +kernel

private theorem highPrimePowers (k : ℕ) (ha : 64 ≤ k) (hw : k ≤ 67) :
    ∀ p ∈ smallPrimes k, p ^ Nat.log p (1182266884102822267511361600 + 67) ∣ highModulus := by
  interval_cases k <;> decide +kernel


private theorem chk_p11 (x : ℕ)
    (h0 : visit highTest midParts (x * 11 ^ 0) = true)
    (h1 : visit highTest midParts (x * 11 ^ 1) = true) :
    visit highTest p11Parts x = true := by
  unfold p11Parts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1

private theorem chk_p7 (x : ℕ)
    (h0 : visit highTest p11Parts (x * 7 ^ 0) = true)
    (h1 : visit highTest p11Parts (x * 7 ^ 1) = true)
    (h2 : visit highTest p11Parts (x * 7 ^ 2) = true) :
    visit highTest p7Parts x = true := by
  unfold p7Parts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2

private theorem chk_p5 (x : ℕ)
    (h0 : visit highTest p7Parts (x * 5 ^ 0) = true)
    (h1 : visit highTest p7Parts (x * 5 ^ 1) = true)
    (h2 : visit highTest p7Parts (x * 5 ^ 2) = true) :
    visit highTest leafParts x = true := by
  unfold leafParts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2

private theorem chk_p3 (x : ℕ)
    (h0 : visit highTest leafParts (x * 3 ^ 0) = true)
    (h1 : visit highTest leafParts (x * 3 ^ 1) = true)
    (h2 : visit highTest leafParts (x * 3 ^ 2) = true)
    (h3 : visit highTest leafParts (x * 3 ^ 3) = true) :
    visit highTest tailParts x = true := by
  unfold tailParts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem c_0_0_0_0_0 : visit highTest midParts 1 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_0_1 : visit highTest midParts 11 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_1_0 : visit highTest midParts 7 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_1_1 : visit highTest midParts 77 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_2_0 : visit highTest midParts 49 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_2_1 : visit highTest midParts 539 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_0_0 : visit highTest midParts 5 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_0_1 : visit highTest midParts 55 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_1_0 : visit highTest midParts 35 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_1_1 : visit highTest midParts 385 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_2_0 : visit highTest midParts 245 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_2_1 : visit highTest midParts 2695 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_0_0 : visit highTest midParts 25 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_0_1 : visit highTest midParts 275 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_1_0 : visit highTest midParts 175 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_1_1 : visit highTest midParts 1925 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_2_0 : visit highTest midParts 1225 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_2_1 : visit highTest midParts 13475 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_0_0 : visit highTest midParts 3 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_0_1 : visit highTest midParts 33 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_1_0 : visit highTest midParts 21 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_1_1 : visit highTest midParts 231 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_2_0 : visit highTest midParts 147 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_2_1 : visit highTest midParts 1617 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_0_0 : visit highTest midParts 15 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_0_1 : visit highTest midParts 165 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_1_0 : visit highTest midParts 105 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_1_1 : visit highTest midParts 1155 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_2_0 : visit highTest midParts 735 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_2_1 : visit highTest midParts 8085 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_0_0 : visit highTest midParts 75 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_0_1 : visit highTest midParts 825 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_1_0 : visit highTest midParts 525 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_1_1 : visit highTest midParts 5775 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_2_0 : visit highTest midParts 3675 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_2_1 : visit highTest midParts 40425 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_0_0 : visit highTest midParts 9 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_0_1 : visit highTest midParts 99 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_1_0 : visit highTest midParts 63 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_1_1 : visit highTest midParts 693 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_2_0 : visit highTest midParts 441 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_2_1 : visit highTest midParts 4851 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_0_0 : visit highTest midParts 45 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_0_1 : visit highTest midParts 495 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_1_0 : visit highTest midParts 315 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_1_1 : visit highTest midParts 3465 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_2_0 : visit highTest midParts 2205 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_2_1 : visit highTest midParts 24255 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_0_0 : visit highTest midParts 225 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_0_1 : visit highTest midParts 2475 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_1_0 : visit highTest midParts 1575 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_1_1 : visit highTest midParts 17325 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_2_0 : visit highTest midParts 11025 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_2_1 : visit highTest midParts 121275 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_0_0 : visit highTest midParts 27 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_0_1 : visit highTest midParts 297 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_1_0 : visit highTest midParts 189 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_1_1 : visit highTest midParts 2079 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_2_0 : visit highTest midParts 1323 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_2_1 : visit highTest midParts 14553 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_0_0 : visit highTest midParts 135 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_0_1 : visit highTest midParts 1485 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_1_0 : visit highTest midParts 945 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_1_1 : visit highTest midParts 10395 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_2_0 : visit highTest midParts 6615 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_2_1 : visit highTest midParts 72765 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_0_0 : visit highTest midParts 675 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_0_1 : visit highTest midParts 7425 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_1_0 : visit highTest midParts 4725 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_1_1 : visit highTest midParts 51975 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_2_0 : visit highTest midParts 33075 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_2_1 : visit highTest midParts 363825 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_0_0 : visit highTest midParts 2 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_0_1 : visit highTest midParts 22 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_1_0 : visit highTest midParts 14 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_1_1 : visit highTest midParts 154 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_2_0 : visit highTest midParts 98 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_2_1 : visit highTest midParts 1078 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_0_0 : visit highTest midParts 10 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_0_1 : visit highTest midParts 110 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_1_0 : visit highTest midParts 70 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_1_1 : visit highTest midParts 770 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_2_0 : visit highTest midParts 490 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_2_1 : visit highTest midParts 5390 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_0_0 : visit highTest midParts 50 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_0_1 : visit highTest midParts 550 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_1_0 : visit highTest midParts 350 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_1_1 : visit highTest midParts 3850 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_2_0 : visit highTest midParts 2450 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_2_1 : visit highTest midParts 26950 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_0_0 : visit highTest midParts 6 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_0_1 : visit highTest midParts 66 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_1_0 : visit highTest midParts 42 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_1_1 : visit highTest midParts 462 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_2_0 : visit highTest midParts 294 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_2_1 : visit highTest midParts 3234 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_0_0 : visit highTest midParts 30 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_0_1 : visit highTest midParts 330 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_1_0 : visit highTest midParts 210 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_1_1 : visit highTest midParts 2310 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_2_0 : visit highTest midParts 1470 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_2_1 : visit highTest midParts 16170 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_0_0 : visit highTest midParts 150 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_0_1 : visit highTest midParts 1650 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_1_0 : visit highTest midParts 1050 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_1_1 : visit highTest midParts 11550 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_2_0 : visit highTest midParts 7350 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_2_1 : visit highTest midParts 80850 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_0_0 : visit highTest midParts 18 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_0_1 : visit highTest midParts 198 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_1_0 : visit highTest midParts 126 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_1_1 : visit highTest midParts 1386 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_2_0 : visit highTest midParts 882 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_2_1 : visit highTest midParts 9702 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_0_0 : visit highTest midParts 90 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_0_1 : visit highTest midParts 990 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_1_0 : visit highTest midParts 630 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_1_1 : visit highTest midParts 6930 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_2_0 : visit highTest midParts 4410 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_2_1 : visit highTest midParts 48510 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_0_0 : visit highTest midParts 450 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_0_1 : visit highTest midParts 4950 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_1_0 : visit highTest midParts 3150 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_1_1 : visit highTest midParts 34650 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_2_0 : visit highTest midParts 22050 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_2_1 : visit highTest midParts 242550 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_0_0 : visit highTest midParts 54 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_0_1 : visit highTest midParts 594 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_1_0 : visit highTest midParts 378 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_1_1 : visit highTest midParts 4158 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_2_0 : visit highTest midParts 2646 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_2_1 : visit highTest midParts 29106 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_0_0 : visit highTest midParts 270 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_0_1 : visit highTest midParts 2970 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_1_0 : visit highTest midParts 1890 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_1_1 : visit highTest midParts 20790 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_2_0 : visit highTest midParts 13230 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_2_1 : visit highTest midParts 145530 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_0_0 : visit highTest midParts 1350 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_0_1 : visit highTest midParts 14850 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_1_0 : visit highTest midParts 9450 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_1_1 : visit highTest midParts 103950 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_2_0 : visit highTest midParts 66150 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_2_1 : visit highTest midParts 727650 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem top_0 : visit highTest tailParts (2 ^ 0) = true :=
  chk_p3 1
    (chk_p5 1
      (chk_p7 1 (chk_p11 1 c_0_0_0_0_0 c_0_0_0_0_1)
        (chk_p11 7 c_0_0_0_1_0 c_0_0_0_1_1)
        (chk_p11 49 c_0_0_0_2_0 c_0_0_0_2_1))
      (chk_p7 5 (chk_p11 5 c_0_0_1_0_0 c_0_0_1_0_1)
        (chk_p11 35 c_0_0_1_1_0 c_0_0_1_1_1)
        (chk_p11 245 c_0_0_1_2_0 c_0_0_1_2_1))
      (chk_p7 25 (chk_p11 25 c_0_0_2_0_0 c_0_0_2_0_1)
        (chk_p11 175 c_0_0_2_1_0 c_0_0_2_1_1)
        (chk_p11 1225 c_0_0_2_2_0 c_0_0_2_2_1)))
    (chk_p5 3
      (chk_p7 3 (chk_p11 3 c_0_1_0_0_0 c_0_1_0_0_1)
        (chk_p11 21 c_0_1_0_1_0 c_0_1_0_1_1)
        (chk_p11 147 c_0_1_0_2_0 c_0_1_0_2_1))
      (chk_p7 15 (chk_p11 15 c_0_1_1_0_0 c_0_1_1_0_1)
        (chk_p11 105 c_0_1_1_1_0 c_0_1_1_1_1)
        (chk_p11 735 c_0_1_1_2_0 c_0_1_1_2_1))
      (chk_p7 75 (chk_p11 75 c_0_1_2_0_0 c_0_1_2_0_1)
        (chk_p11 525 c_0_1_2_1_0 c_0_1_2_1_1)
        (chk_p11 3675 c_0_1_2_2_0 c_0_1_2_2_1)))
    (chk_p5 9
      (chk_p7 9 (chk_p11 9 c_0_2_0_0_0 c_0_2_0_0_1)
        (chk_p11 63 c_0_2_0_1_0 c_0_2_0_1_1)
        (chk_p11 441 c_0_2_0_2_0 c_0_2_0_2_1))
      (chk_p7 45 (chk_p11 45 c_0_2_1_0_0 c_0_2_1_0_1)
        (chk_p11 315 c_0_2_1_1_0 c_0_2_1_1_1)
        (chk_p11 2205 c_0_2_1_2_0 c_0_2_1_2_1))
      (chk_p7 225 (chk_p11 225 c_0_2_2_0_0 c_0_2_2_0_1)
        (chk_p11 1575 c_0_2_2_1_0 c_0_2_2_1_1)
        (chk_p11 11025 c_0_2_2_2_0 c_0_2_2_2_1)))
    (chk_p5 27
      (chk_p7 27 (chk_p11 27 c_0_3_0_0_0 c_0_3_0_0_1)
        (chk_p11 189 c_0_3_0_1_0 c_0_3_0_1_1)
        (chk_p11 1323 c_0_3_0_2_0 c_0_3_0_2_1))
      (chk_p7 135 (chk_p11 135 c_0_3_1_0_0 c_0_3_1_0_1)
        (chk_p11 945 c_0_3_1_1_0 c_0_3_1_1_1)
        (chk_p11 6615 c_0_3_1_2_0 c_0_3_1_2_1))
      (chk_p7 675 (chk_p11 675 c_0_3_2_0_0 c_0_3_2_0_1)
        (chk_p11 4725 c_0_3_2_1_0 c_0_3_2_1_1)
        (chk_p11 33075 c_0_3_2_2_0 c_0_3_2_2_1)))

private theorem top_1 : visit highTest tailParts (2 ^ 1) = true :=
  chk_p3 2
    (chk_p5 2
      (chk_p7 2 (chk_p11 2 c_1_0_0_0_0 c_1_0_0_0_1)
        (chk_p11 14 c_1_0_0_1_0 c_1_0_0_1_1)
        (chk_p11 98 c_1_0_0_2_0 c_1_0_0_2_1))
      (chk_p7 10 (chk_p11 10 c_1_0_1_0_0 c_1_0_1_0_1)
        (chk_p11 70 c_1_0_1_1_0 c_1_0_1_1_1)
        (chk_p11 490 c_1_0_1_2_0 c_1_0_1_2_1))
      (chk_p7 50 (chk_p11 50 c_1_0_2_0_0 c_1_0_2_0_1)
        (chk_p11 350 c_1_0_2_1_0 c_1_0_2_1_1)
        (chk_p11 2450 c_1_0_2_2_0 c_1_0_2_2_1)))
    (chk_p5 6
      (chk_p7 6 (chk_p11 6 c_1_1_0_0_0 c_1_1_0_0_1)
        (chk_p11 42 c_1_1_0_1_0 c_1_1_0_1_1)
        (chk_p11 294 c_1_1_0_2_0 c_1_1_0_2_1))
      (chk_p7 30 (chk_p11 30 c_1_1_1_0_0 c_1_1_1_0_1)
        (chk_p11 210 c_1_1_1_1_0 c_1_1_1_1_1)
        (chk_p11 1470 c_1_1_1_2_0 c_1_1_1_2_1))
      (chk_p7 150 (chk_p11 150 c_1_1_2_0_0 c_1_1_2_0_1)
        (chk_p11 1050 c_1_1_2_1_0 c_1_1_2_1_1)
        (chk_p11 7350 c_1_1_2_2_0 c_1_1_2_2_1)))
    (chk_p5 18
      (chk_p7 18 (chk_p11 18 c_1_2_0_0_0 c_1_2_0_0_1)
        (chk_p11 126 c_1_2_0_1_0 c_1_2_0_1_1)
        (chk_p11 882 c_1_2_0_2_0 c_1_2_0_2_1))
      (chk_p7 90 (chk_p11 90 c_1_2_1_0_0 c_1_2_1_0_1)
        (chk_p11 630 c_1_2_1_1_0 c_1_2_1_1_1)
        (chk_p11 4410 c_1_2_1_2_0 c_1_2_1_2_1))
      (chk_p7 450 (chk_p11 450 c_1_2_2_0_0 c_1_2_2_0_1)
        (chk_p11 3150 c_1_2_2_1_0 c_1_2_2_1_1)
        (chk_p11 22050 c_1_2_2_2_0 c_1_2_2_2_1)))
    (chk_p5 54
      (chk_p7 54 (chk_p11 54 c_1_3_0_0_0 c_1_3_0_0_1)
        (chk_p11 378 c_1_3_0_1_0 c_1_3_0_1_1)
        (chk_p11 2646 c_1_3_0_2_0 c_1_3_0_2_1))
      (chk_p7 270 (chk_p11 270 c_1_3_1_0_0 c_1_3_1_0_1)
        (chk_p11 1890 c_1_3_1_1_0 c_1_3_1_1_1)
        (chk_p11 13230 c_1_3_1_2_0 c_1_3_1_2_1))
      (chk_p7 1350 (chk_p11 1350 c_1_3_2_0_0 c_1_3_2_0_1)
        (chk_p11 9450 c_1_3_2_1_0 c_1_3_2_1_1)
        (chk_p11 66150 c_1_3_2_2_0 c_1_3_2_2_1)))

private theorem highChecked : ∀ j < 7, (fun j => j ≤ 1) j →
    visit highTest tailParts (2 ^ j) = true := by
  intro j hj hP
  have hP' : j ≤ 1 := hP
  interval_cases j
  · exact top_0
  · exact top_1

private theorem highBound (n k : ℕ) (hn : k ^ 2 < n)
    (ha : 64 ≤ k) (hw : k ≤ 67)
    (hcomp : ∀ p ∈ highPrimes, ∀ i < k, n + i ≠ p)
    (hanchor : ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i) ∧
      (fun j => j ≤ 1) ((n + i).factorization 2)) :
    (smoothIndices n k).card ≤ (smallPrimes k).card := by
  apply le_trans _ (highCap k ha hw)
  exact finite_case2 n k 1182266884102822267511361600 64 67 18 highModulus 7 tailParts
    highPrimes highSieves highSieves4 (fun j => j ≤ 1) ha hw hn
    (highLCM k ha hw) (by decide +kernel) (by decide +kernel) (highPrimePowers k ha hw) hcomp
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) highChecked hanchor

end OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

open OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1 in
theorem omaChildProof0 : OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro n k S A hc hn _hL ha hw hanchor _h0 _hlast hcard
  have hle := highBound n k hn ha hw (by
    intro p hp i hi he
    have hprime : p.Prime := by
      simp only [highPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    apply (hc i hi).2
    rw [he]
    exact hprime) hanchor
  change S.card ≤ A.card at hle
  omega

end

section

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

def smallPrimes (k : ℕ) : Finset ℕ := (Finset.range k).filter Nat.Prime

def smoothIndices (n k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)

def intervalLCM (k : ℕ) : ℕ := (Finset.Icc 1 (k - 1)).lcm id

def distance (i j : ℕ) : ℕ := max (i - j) (j - i)

def otherSmooth (n k i : ℕ) : Finset ℕ := (smoothIndices n k).erase i

def HasAnchor (n k : ℕ) : Prop :=
  ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i)

private theorem otherSmooth_ne (n k i j : ℕ) (hj : j ∈ otherSmooth n k i) : j ≠ i :=
  (Finset.mem_erase.mp hj).1

private theorem distance_pos {i j : ℕ} (hne : j ≠ i) : 0 < distance i j := by
  unfold distance
  omega

private theorem distanceLCM_dvd (n k i : ℕ) (hi : i ∈ smoothIndices n k) :
    (otherSmooth n k i).lcm (distance i) ∣ intervalLCM k := by
  have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  apply Finset.lcm_dvd
  intro j hj
  have hjk := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).1
  apply Finset.dvd_lcm (f := id)
  exact Finset.mem_Icc.mpr ⟨distance_pos (otherSmooth_ne n k i j hj), by omega⟩

def count (R n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Nat.add (count R n j) (cond (Nat.beq (Nat.mod R (Nat.add n j)) 0) 1 0)

theorem count_eq (R n : ℕ) (w : ℕ) :
    ((Finset.range w).filter (fun j => R % (n + j) = 0)).card = count R n w := by
  induction w with
  | zero => simp [count]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hj : j ∉ (Finset.range j).filter (fun a => R % (n + a) = 0) := by simp
    by_cases hh : R % (n + j) = 0
    · have hb : Nat.beq (Nat.mod R (Nat.add n j)) 0 = true := Nat.beq_eq.mpr hh
      simp only [count, hb, cond_true]
      simp [hh, ih, Finset.card_insert_of_notMem hj]
    · have hb : Nat.beq (Nat.mod R (Nat.add n j)) 0 = false := by
        cases he : Nat.beq (Nat.mod R (Nat.add n j)) 0
        · rfl
        · exact (hh (Nat.eq_of_beq_eq_true he)).elim
      simp only [count, hb, cond_false]
      simp [hh, ih]

private theorem count_bound (n k R base w : ℕ) (hbase : base ≤ n)
    (hend : n + k ≤ base + w)
    (hdvd : ∀ i ∈ smoothIndices n k, n + i ∣ R) :
    (smoothIndices n k).card ≤ count R base w := by
  rw [← count_eq]
  refine Finset.card_le_card_of_injOn (fun i => n + i - base) ?_ ?_
  · intro i hi
    have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have he : base + (n + i - base) = n + i := by omega
    simp only [Finset.coe_filter, Finset.mem_range]
    exact ⟨by omega, by rw [he]; exact Nat.mod_eq_zero_of_dvd (hdvd i hi)⟩
  · intro i _ j _ he
    simp only at he
    omega

def window (R a w cap : ℕ) (primes : List ℕ) (n : ℕ) : Bool :=
  Nat.ble n (a * a) || Nat.ble (count R n w) cap ||
    primes.any (fun p => Nat.ble n p && Nat.blt p (n + a))

def checkAnchor (R a w cap : ℕ) (primes : List ℕ) (g : ℕ) : Bool :=
  Nat.ble g (a * a) || Nat.ble (count R (g - (w - 1)) (2 * w - 1)) cap ||
    (List.range w).all (fun i => window R a w cap primes (g - i))

theorem checkAnchor_sound (n k g R a w cap : ℕ) (primes : List ℕ)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hng : n ≤ g) (hgn : g < n + k)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hdvd : ∀ i ∈ smoothIndices n k, n + i ∣ R)
    (h : checkAnchor R a w cap primes g = true) :
    (smoothIndices n k).card ≤ cap := by
  have hna : a * a < n := by
    rw [← Nat.pow_two]
    exact (Nat.pow_le_pow_left ha 2).trans_lt hn
  simp only [checkAnchor, Bool.or_eq_true, Nat.ble_eq] at h
  rcases h with (h | h) | h
  · omega
  · exact (count_bound n k R (g - (w - 1)) (2 * w - 1) (by omega) (by omega) hdvd).trans h
  · have hg : g - n < w := by omega
    have he : g - (g - n) = n := by omega
    have ht := List.all_eq_true.mp h (g - n) (List.mem_range.mpr hg)
    rw [he] at ht
    simp only [window, Bool.or_eq_true, Nat.ble_eq] at ht
    rcases ht with (ht | ht) | ht
    · omega
    · exact (count_bound n k R n w le_rfl (by omega) hdvd).trans ht
    · obtain ⟨p, hp, hcond⟩ := List.any_eq_true.mp ht
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcond
      have hne := hcomp p hp (p - n) (by omega)
      have : n + (p - n) = p := by omega
      exact (hne this).elim

def screen (R g p : ℕ) : Bool :=
  !(Nat.beq (Nat.mod g p) 0) || Nat.beq (Nat.mod R (g - p)) 0 ||
    Nat.beq (Nat.mod R (g + p)) 0

def screen4 (R g p : ℕ) : Bool :=
  !(Nat.beq (Nat.mod g p) 0) ||
    Nat.beq (Nat.mod R (g - p)) 0 || Nat.beq (Nat.mod R (g + p)) 0 ||
    Nat.beq (Nat.mod R (g - 2 * p)) 0 || Nat.beq (Nat.mod R (g + 2 * p)) 0 ||
    Nat.beq (Nat.mod R (g - 3 * p)) 0 || Nat.beq (Nat.mod R (g + 3 * p)) 0

def fastCheck (R a w cap : ℕ) (primes sieves sieves4 : List ℕ) (g : ℕ) : Bool :=
  !(sieves.all (screen R g)) || !(sieves4.all (screen4 R g)) || checkAnchor R a w cap primes g

private theorem prime_dvd_lcm_mem (p : ℕ) (hp : p.Prime) (f : ℕ → ℕ) (A : Finset ℕ)
    (hd : p ∣ A.lcm f) : ∃ j ∈ A, p ∣ f j := by
  induction A using Finset.induction_on with
  | empty =>
    exact (hp.not_dvd_one (by simpa using hd)).elim
  | @insert j A hj ih =>
    rw [Finset.lcm_insert] at hd
    rcases hp.dvd_or_dvd_of_dvd_lcm hd with hd | hd
    · exact ⟨j, Finset.mem_insert_self _ _, hd⟩
    · obtain ⟨v, hv, hdv⟩ := ih hd
      exact ⟨v, Finset.mem_insert_of_mem hv, hdv⟩

private theorem screen_sound (n k w R i p : ℕ) (hw : k ≤ w)
    (hi : i ∈ smoothIndices n k) (hg : n + i ∣ (otherSmooth n k i).lcm (distance i))
    (hp : p.Prime) (hpw : w ≤ 2 * p)
    (hdvd : ∀ j ∈ smoothIndices n k, n + j ∣ R) :
    screen R (n + i) p = true := by
  by_cases hd : p ∣ n + i
  · obtain ⟨j, hj, hdist⟩ := prime_dvd_lcm_mem p hp _ _ (hd.trans hg)
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hjs).1
    have hdist_lt : distance i j < 2 * p := by unfold distance; omega
    obtain ⟨v, hv⟩ := hdist
    have hvp : 0 < v := by
      have hpos := distance_pos hne
      by_contra! h
      simp [show v = 0 by omega] at hv
      omega
    have hvone : v = 1 := by
      by_contra hv'
      have htwo : 2 ≤ v := by omega
      have hmul := Nat.mul_le_mul_left p htwo
      omega
    have he : distance i j = p := by simpa [hvone] using hv
    have hmod := Nat.mod_eq_zero_of_dvd (hdvd j hjs)
    simp only [screen, Bool.or_eq_true, Nat.beq_eq]
    by_cases hij : i ≤ j
    · right
      have he' : n + i + p = n + j := by unfold distance at he; omega
      rw [he']; exact hmod
    · left
      right
      have he' : n + i - p = n + j := by unfold distance at he; omega
      rw [he']; exact hmod
  · have hb : Nat.beq (Nat.mod (n + i) p) 0 = false := by
      cases hh : Nat.beq (Nat.mod (n + i) p) 0
      · rfl
      · exact (hd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hh))).elim
    simp only [screen, hb, Bool.not_false, Bool.true_or]

private theorem screen4_sound (n k w R i p : ℕ) (hw : k ≤ w)
    (hi : i ∈ smoothIndices n k) (hg : n + i ∣ (otherSmooth n k i).lcm (distance i))
    (hp : p.Prime) (hpw : w ≤ 4 * p)
    (hdvd : ∀ j ∈ smoothIndices n k, n + j ∣ R) :
    screen4 R (n + i) p = true := by
  by_cases hd : p ∣ n + i
  · obtain ⟨j, hj, hdist⟩ := prime_dvd_lcm_mem p hp _ _ (hd.trans hg)
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hjs).1
    have hdist_lt : distance i j < 4 * p := by unfold distance; omega
    obtain ⟨v, hv⟩ := hdist
    have hvp : 0 < v := by
      have hpos := distance_pos hne
      by_contra! h
      simp [show v = 0 by omega] at hv
      omega
    have hvle : v ≤ 3 := by
      by_contra! hv'
      have hmul := Nat.mul_le_mul_left p hv'
      omega
    have hmod := Nat.mod_eq_zero_of_dvd (hdvd j hjs)
    simp only [screen4, Bool.or_eq_true, Nat.beq_eq]
    rcases (show v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl
    · by_cases hij : i ≤ j
      · left; left; left; left; right
        have he' : n + i + p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; left; left; left; left; right
        have he' : n + i - p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
    · by_cases hij : i ≤ j
      · left; left; right
        have he' : n + i + 2 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; left; left; right
        have he' : n + i - 2 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
    · by_cases hij : i ≤ j
      · right
        have he' : n + i + 3 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; right
        have he' : n + i - 3 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
  · have hb : Nat.beq (Nat.mod (n + i) p) 0 = false := by
      cases hh : Nat.beq (Nat.mod (n + i) p) 0
      · rfl
      · exact (hd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hh))).elim
    simp only [screen4, hb, Bool.not_false, Bool.true_or]

def visit (test : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], x => test x
  | (p, e) :: rest, x =>
    (List.range e).all (fun j => visit test rest (Nat.mul x (Nat.pow p j)))

theorem visit_sound (test : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (x : ℕ), visit test ps x = true →
      (∀ pe ∈ ps, f pe.1 < pe.2) →
      test (x * (ps.map (fun pe => pe.1 ^ f pe.1)).prod) = true := by
  intro ps
  induction ps with
  | nil => intro x h _; simpa [visit] using h
  | cons pair rest ih =>
    obtain ⟨p, e⟩ := pair
    intro x h hf
    have hfe : f p < e := hf (p, e) (by simp)
    simp only [visit] at h
    have hj := List.all_eq_true.mp h (f p) (List.mem_range.mpr hfe)
    simpa only [List.map_cons, List.prod_cons, Nat.mul_assoc] using
      ih (x * p ^ f p) hj (fun pe hpe => hf pe (by simp [hpe]))

theorem anchor_parts (L g : ℕ) (ps : List (ℕ × ℕ)) (hL : L ≠ 0) (hg : g ≠ 0)
    (hd : g ∣ L) (hnd : (ps.map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (ps.map Prod.fst).toFinset) :
    (ps.map (fun pe => pe.1 ^ g.factorization pe.1)).prod = g := by
  change (ps.map ((fun p => p ^ g.factorization p) ∘ Prod.fst)).prod = g
  rw [← List.map_map]
  rw [← List.prod_toFinset _ hnd]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hg]
  symm
  apply Finsupp.prod_of_support_subset
  · rw [Nat.support_factorization]
    exact (Nat.primeFactors_mono hd hL).trans hps
  · intro _ _
    simp

private theorem smooth_dvd (n k i R M : ℕ) (hn : 0 < n) (hR : R ≠ 0)
    (hi : i ∈ smoothIndices n k) (hbound : n + i ≤ M)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p M ∣ R) :
    n + i ∣ R := by
  have hm : n + i ≠ 0 := by omega
  rw [← Nat.factorization_prime_le_iff_dvd hm hR]
  intro p hp
  by_cases hpi : p ∈ (n + i).primeFactors
  · have hpk := (Finset.mem_filter.mp hi).2 p hpi
    have hpR := hrP p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpk, hp⟩)
    have hpow : p ^ (n + i).factorization p ≤ n + i :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd _ _)
    exact (hp.pow_dvd_iff_le_factorization hR).mp
      ((Nat.pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt (hpow.trans hbound))).trans hpR)
  · have hzero : (n + i).factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpi
    simp [hzero]

theorem finite_case (n k L a w cap R : ℕ) (ps : List (ℕ × ℕ)) (primes sieves sieves4 : List ℕ)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hL : intervalLCM k ∣ L) (hL0 : L ≠ 0) (hR : R ≠ 0)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p (L + w) ∣ R)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hsieves : ∀ p ∈ sieves, p.Prime ∧ w ≤ 2 * p)
    (hsieves4 : ∀ p ∈ sieves4, p.Prime ∧ w ≤ 4 * p)
    (hnd : (ps.map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (ps.map Prod.fst).toFinset)
    (hpe : ∀ pe ∈ ps, L.factorization pe.1 < pe.2)
    (ht : visit (fastCheck R a w cap primes sieves sieves4) ps 1 = true)
    (ha1 : HasAnchor n k) :
    (smoothIndices n k).card ≤ cap := by
  obtain ⟨i, his, hlocal⟩ := ha1
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp his).1
  have hd : n + i ∣ L := hlocal.trans ((distanceLCM_dvd n k i his).trans hL)
  have hg0 : n + i ≠ 0 := by omega
  have hgL : n + i ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hd
  have hfac := (Nat.factorization_le_iff_dvd hg0 hL0).mpr hd
  have hcheck :=
    visit_sound _ (n + i).factorization ps 1 ht (fun pe hp => (hfac pe.1).trans_lt (hpe pe hp))
  rw [Nat.one_mul, anchor_parts L (n + i) ps hL0 hg0 hd hnd hps] at hcheck
  have hall : ∀ j ∈ smoothIndices n k, n + j ∣ R := by
    intro j hj
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact smooth_dvd n k j R (L + w) (by omega) hR hj (by omega) hrP
  have hs : sieves.all (screen R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen_sound n k w R i p hw his hlocal (hsieves p hp).1 (hsieves p hp).2 hall
  have hs4 : sieves4.all (screen4 R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen4_sound n k w R i p hw his hlocal (hsieves4 p hp).1 (hsieves4 p hp).2 hall
  have hpass : checkAnchor R a w cap primes (n + i) = true := by
    simpa only [fastCheck, hs, hs4, Bool.not_true, Bool.false_or] using hcheck
  exact checkAnchor_sound n k (n + i) R a w cap primes ha hw hn
    (by omega) (by omega) hcomp hall hpass

private theorem visit_cons (test : ℕ → Bool) (p e : ℕ) (rest : List (ℕ × ℕ)) (x : ℕ)
    (h : ∀ j < e, visit test rest (x * p ^ j) = true) :
    visit test ((p, e) :: rest) x = true :=
  List.all_eq_true.mpr (fun j hj => h j (List.mem_range.mp hj))

theorem finite_case2 (n k L a w cap R e : ℕ) (tail : List (ℕ × ℕ))
    (primes sieves sieves4 : List ℕ) (P : ℕ → Prop)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hL : intervalLCM k ∣ L) (hL0 : L ≠ 0) (hR : R ≠ 0)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p (L + w) ∣ R)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hsieves : ∀ p ∈ sieves, p.Prime ∧ w ≤ 2 * p)
    (hsieves4 : ∀ p ∈ sieves4, p.Prime ∧ w ≤ 4 * p)
    (hnd : (((2, e) :: tail).map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (((2, e) :: tail).map Prod.fst).toFinset)
    (hpe : ∀ pe ∈ (2, e) :: tail, L.factorization pe.1 < pe.2)
    (ht : ∀ j < e, P j →
      visit (fastCheck R a w cap primes sieves sieves4) tail (2 ^ j) = true)
    (ha1 : ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i) ∧
      P ((n + i).factorization 2)) :
    (smoothIndices n k).card ≤ cap := by
  obtain ⟨i, his, hlocal, hP⟩ := ha1
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp his).1
  have hd : n + i ∣ L := hlocal.trans ((distanceLCM_dvd n k i his).trans hL)
  have hg0 : n + i ≠ 0 := by omega
  have hfac := (Nat.factorization_le_iff_dvd hg0 hL0).mpr hd
  have h2e : (n + i).factorization 2 < e :=
    (hfac 2).trans_lt (hpe (2, e) (by simp))
  have hcheck :=
    visit_sound _ (n + i).factorization tail (2 ^ (n + i).factorization 2) (ht _ h2e hP)
      (fun pe hp => (hfac pe.1).trans_lt (hpe pe (by simp [hp])))
  have hprod := anchor_parts L (n + i) ((2, e) :: tail) hL0 hg0 hd hnd hps
  rw [List.map_cons, List.prod_cons] at hprod
  have key : 2 ^ (n + i).factorization 2 *
      (tail.map (fun pe => pe.1 ^ (n + i).factorization pe.1)).prod = n + i := hprod
  rw [key] at hcheck
  have hgL : n + i ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hd
  have hall : ∀ j ∈ smoothIndices n k, n + j ∣ R := by
    intro j hj
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact smooth_dvd n k j R (L + w) (by omega) hR hj (by omega) hrP
  have hs : sieves.all (screen R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen_sound n k w R i p hw his hlocal (hsieves p hp).1 (hsieves p hp).2 hall
  have hs4 : sieves4.all (screen4 R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen4_sound n k w R i p hw his hlocal (hsieves4 p hp).1 (hsieves4 p hp).2 hall
  have hpass : checkAnchor R a w cap primes (n + i) = true := by
    simpa only [fastCheck, hs, hs4, Bool.not_true, Bool.false_or] using hcheck
  exact checkAnchor_sound n k (n + i) R a w cap primes ha hw hn
    (by omega) (by omega) hcomp hall hpass

private def midParts : List (ℕ × ℕ) :=
  [(13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2), (47, 2), (53, 2), (59, 2), (61, 2)]

private def p11Parts : List (ℕ × ℕ) := (11, 2) :: midParts
private def p7Parts : List (ℕ × ℕ) := (7, 3) :: p11Parts
private def leafParts : List (ℕ × ℕ) := (5, 3) :: p7Parts
private def tailParts : List (ℕ × ℕ) := (3, 4) :: leafParts
private def highParts : List (ℕ × ℕ) := (2, 7) :: tailParts


private def highPrimes : List ℕ :=
  [4159, 4231, 4297, 4391, 4463, 4523, 4649, 4751, 4813, 4889, 4957, 5051, 5119, 5237, 5303, 5449, 5639, 5827, 6781, 6899]

private def highSieves : List ℕ := [61, 59, 53, 47, 43, 41, 37]

private def highSieves4 : List ℕ := [31, 29, 23, 19, 17]

private def highModulus : ℕ :=
  2558691406368218711275156455550480833087669557151904215174536437321354467890130547660228047569503905619950380209281511249257679982510019426085792465548757253916223087167025515908222832131960502133712709113110446702550599684665977302437725045070941522164336280783716968725830400884667221118409976815437630419588088154167580318361775784157106644977142073736032100753899367658797076620414488370158898641977141171180869663605648728980343855513600000000000000000000000000000000000000

private def highTest : ℕ → Bool :=
  fastCheck highModulus 64 67 18 highPrimes highSieves highSieves4

private theorem highLCM (k : ℕ) (ha : 64 ≤ k) (hw : k ≤ 67) :
    intervalLCM k ∣ 1182266884102822267511361600 := by
  interval_cases k <;> decide +kernel

private theorem highCap (k : ℕ) (ha : 64 ≤ k) (hw : k ≤ 67) :
    18 ≤ (smallPrimes k).card := by
  interval_cases k <;> decide +kernel

private theorem highPrimePowers (k : ℕ) (ha : 64 ≤ k) (hw : k ≤ 67) :
    ∀ p ∈ smallPrimes k, p ^ Nat.log p (1182266884102822267511361600 + 67) ∣ highModulus := by
  interval_cases k <;> decide +kernel


private theorem chk_p11 (x : ℕ)
    (h0 : visit highTest midParts (x * 11 ^ 0) = true)
    (h1 : visit highTest midParts (x * 11 ^ 1) = true) :
    visit highTest p11Parts x = true := by
  unfold p11Parts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1

private theorem chk_p7 (x : ℕ)
    (h0 : visit highTest p11Parts (x * 7 ^ 0) = true)
    (h1 : visit highTest p11Parts (x * 7 ^ 1) = true)
    (h2 : visit highTest p11Parts (x * 7 ^ 2) = true) :
    visit highTest p7Parts x = true := by
  unfold p7Parts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2

private theorem chk_p5 (x : ℕ)
    (h0 : visit highTest p7Parts (x * 5 ^ 0) = true)
    (h1 : visit highTest p7Parts (x * 5 ^ 1) = true)
    (h2 : visit highTest p7Parts (x * 5 ^ 2) = true) :
    visit highTest leafParts x = true := by
  unfold leafParts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2

private theorem chk_p3 (x : ℕ)
    (h0 : visit highTest leafParts (x * 3 ^ 0) = true)
    (h1 : visit highTest leafParts (x * 3 ^ 1) = true)
    (h2 : visit highTest leafParts (x * 3 ^ 2) = true)
    (h3 : visit highTest leafParts (x * 3 ^ 3) = true) :
    visit highTest tailParts x = true := by
  unfold tailParts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem c_2_0_0_0_0 : visit highTest midParts 4 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_0_1 : visit highTest midParts 44 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_1_0 : visit highTest midParts 28 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_1_1 : visit highTest midParts 308 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_2_0 : visit highTest midParts 196 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_2_1 : visit highTest midParts 2156 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_0_0 : visit highTest midParts 20 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_0_1 : visit highTest midParts 220 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_1_0 : visit highTest midParts 140 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_1_1 : visit highTest midParts 1540 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_2_0 : visit highTest midParts 980 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_2_1 : visit highTest midParts 10780 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_0_0 : visit highTest midParts 100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_0_1 : visit highTest midParts 1100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_1_0 : visit highTest midParts 700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_1_1 : visit highTest midParts 7700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_2_0 : visit highTest midParts 4900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_2_1 : visit highTest midParts 53900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_0_0 : visit highTest midParts 12 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_0_1 : visit highTest midParts 132 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_1_0 : visit highTest midParts 84 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_1_1 : visit highTest midParts 924 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_2_0 : visit highTest midParts 588 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_2_1 : visit highTest midParts 6468 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_0_0 : visit highTest midParts 60 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_0_1 : visit highTest midParts 660 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_1_0 : visit highTest midParts 420 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_1_1 : visit highTest midParts 4620 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_2_0 : visit highTest midParts 2940 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_2_1 : visit highTest midParts 32340 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_0_0 : visit highTest midParts 300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_0_1 : visit highTest midParts 3300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_1_0 : visit highTest midParts 2100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_1_1 : visit highTest midParts 23100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_2_0 : visit highTest midParts 14700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_2_1 : visit highTest midParts 161700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_0_0 : visit highTest midParts 36 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_0_1 : visit highTest midParts 396 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_1_0 : visit highTest midParts 252 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_1_1 : visit highTest midParts 2772 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_2_0 : visit highTest midParts 1764 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_2_1 : visit highTest midParts 19404 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_0_0 : visit highTest midParts 180 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_0_1 : visit highTest midParts 1980 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_1_0 : visit highTest midParts 1260 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_1_1 : visit highTest midParts 13860 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_2_0 : visit highTest midParts 8820 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_2_1 : visit highTest midParts 97020 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_0_0 : visit highTest midParts 900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_0_1 : visit highTest midParts 9900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_1_0 : visit highTest midParts 6300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_1_1 : visit highTest midParts 69300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_2_0 : visit highTest midParts 44100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_2_1 : visit highTest midParts 485100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_0_0 : visit highTest midParts 108 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_0_1 : visit highTest midParts 1188 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_1_0 : visit highTest midParts 756 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_1_1 : visit highTest midParts 8316 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_2_0 : visit highTest midParts 5292 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_2_1 : visit highTest midParts 58212 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_0_0 : visit highTest midParts 540 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_0_1 : visit highTest midParts 5940 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_1_0 : visit highTest midParts 3780 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_1_1 : visit highTest midParts 41580 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_2_0 : visit highTest midParts 26460 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_2_1 : visit highTest midParts 291060 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_0_0 : visit highTest midParts 2700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_0_1 : visit highTest midParts 29700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_1_0 : visit highTest midParts 18900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_1_1 : visit highTest midParts 207900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_2_0 : visit highTest midParts 132300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_2_1 : visit highTest midParts 1455300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_0_0 : visit highTest midParts 8 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_0_1 : visit highTest midParts 88 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_1_0 : visit highTest midParts 56 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_1_1 : visit highTest midParts 616 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_2_0 : visit highTest midParts 392 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_2_1 : visit highTest midParts 4312 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_0_0 : visit highTest midParts 40 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_0_1 : visit highTest midParts 440 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_1_0 : visit highTest midParts 280 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_1_1 : visit highTest midParts 3080 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_2_0 : visit highTest midParts 1960 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_2_1 : visit highTest midParts 21560 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_0_0 : visit highTest midParts 200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_0_1 : visit highTest midParts 2200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_1_0 : visit highTest midParts 1400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_1_1 : visit highTest midParts 15400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_2_0 : visit highTest midParts 9800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_2_1 : visit highTest midParts 107800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_0_0 : visit highTest midParts 24 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_0_1 : visit highTest midParts 264 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_1_0 : visit highTest midParts 168 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_1_1 : visit highTest midParts 1848 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_2_0 : visit highTest midParts 1176 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_2_1 : visit highTest midParts 12936 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_0_0 : visit highTest midParts 120 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_0_1 : visit highTest midParts 1320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_1_0 : visit highTest midParts 840 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_1_1 : visit highTest midParts 9240 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_2_0 : visit highTest midParts 5880 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_2_1 : visit highTest midParts 64680 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_0_0 : visit highTest midParts 600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_0_1 : visit highTest midParts 6600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_1_0 : visit highTest midParts 4200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_1_1 : visit highTest midParts 46200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_2_0 : visit highTest midParts 29400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_2_1 : visit highTest midParts 323400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_0_0 : visit highTest midParts 72 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_0_1 : visit highTest midParts 792 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_1_0 : visit highTest midParts 504 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_1_1 : visit highTest midParts 5544 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_2_0 : visit highTest midParts 3528 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_2_1 : visit highTest midParts 38808 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_0_0 : visit highTest midParts 360 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_0_1 : visit highTest midParts 3960 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_1_0 : visit highTest midParts 2520 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_1_1 : visit highTest midParts 27720 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_2_0 : visit highTest midParts 17640 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_2_1 : visit highTest midParts 194040 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_0_0 : visit highTest midParts 1800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_0_1 : visit highTest midParts 19800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_1_0 : visit highTest midParts 12600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_1_1 : visit highTest midParts 138600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_2_0 : visit highTest midParts 88200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_2_1 : visit highTest midParts 970200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_0_0 : visit highTest midParts 216 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_0_1 : visit highTest midParts 2376 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_1_0 : visit highTest midParts 1512 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_1_1 : visit highTest midParts 16632 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_2_0 : visit highTest midParts 10584 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_2_1 : visit highTest midParts 116424 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_0_0 : visit highTest midParts 1080 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_0_1 : visit highTest midParts 11880 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_1_0 : visit highTest midParts 7560 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_1_1 : visit highTest midParts 83160 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_2_0 : visit highTest midParts 52920 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_2_1 : visit highTest midParts 582120 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_0_0 : visit highTest midParts 5400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_0_1 : visit highTest midParts 59400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_1_0 : visit highTest midParts 37800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_1_1 : visit highTest midParts 415800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_2_0 : visit highTest midParts 264600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_2_1 : visit highTest midParts 2910600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem top_2 : visit highTest tailParts (2 ^ 2) = true :=
  chk_p3 4
    (chk_p5 4
      (chk_p7 4 (chk_p11 4 c_2_0_0_0_0 c_2_0_0_0_1)
        (chk_p11 28 c_2_0_0_1_0 c_2_0_0_1_1)
        (chk_p11 196 c_2_0_0_2_0 c_2_0_0_2_1))
      (chk_p7 20 (chk_p11 20 c_2_0_1_0_0 c_2_0_1_0_1)
        (chk_p11 140 c_2_0_1_1_0 c_2_0_1_1_1)
        (chk_p11 980 c_2_0_1_2_0 c_2_0_1_2_1))
      (chk_p7 100 (chk_p11 100 c_2_0_2_0_0 c_2_0_2_0_1)
        (chk_p11 700 c_2_0_2_1_0 c_2_0_2_1_1)
        (chk_p11 4900 c_2_0_2_2_0 c_2_0_2_2_1)))
    (chk_p5 12
      (chk_p7 12 (chk_p11 12 c_2_1_0_0_0 c_2_1_0_0_1)
        (chk_p11 84 c_2_1_0_1_0 c_2_1_0_1_1)
        (chk_p11 588 c_2_1_0_2_0 c_2_1_0_2_1))
      (chk_p7 60 (chk_p11 60 c_2_1_1_0_0 c_2_1_1_0_1)
        (chk_p11 420 c_2_1_1_1_0 c_2_1_1_1_1)
        (chk_p11 2940 c_2_1_1_2_0 c_2_1_1_2_1))
      (chk_p7 300 (chk_p11 300 c_2_1_2_0_0 c_2_1_2_0_1)
        (chk_p11 2100 c_2_1_2_1_0 c_2_1_2_1_1)
        (chk_p11 14700 c_2_1_2_2_0 c_2_1_2_2_1)))
    (chk_p5 36
      (chk_p7 36 (chk_p11 36 c_2_2_0_0_0 c_2_2_0_0_1)
        (chk_p11 252 c_2_2_0_1_0 c_2_2_0_1_1)
        (chk_p11 1764 c_2_2_0_2_0 c_2_2_0_2_1))
      (chk_p7 180 (chk_p11 180 c_2_2_1_0_0 c_2_2_1_0_1)
        (chk_p11 1260 c_2_2_1_1_0 c_2_2_1_1_1)
        (chk_p11 8820 c_2_2_1_2_0 c_2_2_1_2_1))
      (chk_p7 900 (chk_p11 900 c_2_2_2_0_0 c_2_2_2_0_1)
        (chk_p11 6300 c_2_2_2_1_0 c_2_2_2_1_1)
        (chk_p11 44100 c_2_2_2_2_0 c_2_2_2_2_1)))
    (chk_p5 108
      (chk_p7 108 (chk_p11 108 c_2_3_0_0_0 c_2_3_0_0_1)
        (chk_p11 756 c_2_3_0_1_0 c_2_3_0_1_1)
        (chk_p11 5292 c_2_3_0_2_0 c_2_3_0_2_1))
      (chk_p7 540 (chk_p11 540 c_2_3_1_0_0 c_2_3_1_0_1)
        (chk_p11 3780 c_2_3_1_1_0 c_2_3_1_1_1)
        (chk_p11 26460 c_2_3_1_2_0 c_2_3_1_2_1))
      (chk_p7 2700 (chk_p11 2700 c_2_3_2_0_0 c_2_3_2_0_1)
        (chk_p11 18900 c_2_3_2_1_0 c_2_3_2_1_1)
        (chk_p11 132300 c_2_3_2_2_0 c_2_3_2_2_1)))

private theorem top_3 : visit highTest tailParts (2 ^ 3) = true :=
  chk_p3 8
    (chk_p5 8
      (chk_p7 8 (chk_p11 8 c_3_0_0_0_0 c_3_0_0_0_1)
        (chk_p11 56 c_3_0_0_1_0 c_3_0_0_1_1)
        (chk_p11 392 c_3_0_0_2_0 c_3_0_0_2_1))
      (chk_p7 40 (chk_p11 40 c_3_0_1_0_0 c_3_0_1_0_1)
        (chk_p11 280 c_3_0_1_1_0 c_3_0_1_1_1)
        (chk_p11 1960 c_3_0_1_2_0 c_3_0_1_2_1))
      (chk_p7 200 (chk_p11 200 c_3_0_2_0_0 c_3_0_2_0_1)
        (chk_p11 1400 c_3_0_2_1_0 c_3_0_2_1_1)
        (chk_p11 9800 c_3_0_2_2_0 c_3_0_2_2_1)))
    (chk_p5 24
      (chk_p7 24 (chk_p11 24 c_3_1_0_0_0 c_3_1_0_0_1)
        (chk_p11 168 c_3_1_0_1_0 c_3_1_0_1_1)
        (chk_p11 1176 c_3_1_0_2_0 c_3_1_0_2_1))
      (chk_p7 120 (chk_p11 120 c_3_1_1_0_0 c_3_1_1_0_1)
        (chk_p11 840 c_3_1_1_1_0 c_3_1_1_1_1)
        (chk_p11 5880 c_3_1_1_2_0 c_3_1_1_2_1))
      (chk_p7 600 (chk_p11 600 c_3_1_2_0_0 c_3_1_2_0_1)
        (chk_p11 4200 c_3_1_2_1_0 c_3_1_2_1_1)
        (chk_p11 29400 c_3_1_2_2_0 c_3_1_2_2_1)))
    (chk_p5 72
      (chk_p7 72 (chk_p11 72 c_3_2_0_0_0 c_3_2_0_0_1)
        (chk_p11 504 c_3_2_0_1_0 c_3_2_0_1_1)
        (chk_p11 3528 c_3_2_0_2_0 c_3_2_0_2_1))
      (chk_p7 360 (chk_p11 360 c_3_2_1_0_0 c_3_2_1_0_1)
        (chk_p11 2520 c_3_2_1_1_0 c_3_2_1_1_1)
        (chk_p11 17640 c_3_2_1_2_0 c_3_2_1_2_1))
      (chk_p7 1800 (chk_p11 1800 c_3_2_2_0_0 c_3_2_2_0_1)
        (chk_p11 12600 c_3_2_2_1_0 c_3_2_2_1_1)
        (chk_p11 88200 c_3_2_2_2_0 c_3_2_2_2_1)))
    (chk_p5 216
      (chk_p7 216 (chk_p11 216 c_3_3_0_0_0 c_3_3_0_0_1)
        (chk_p11 1512 c_3_3_0_1_0 c_3_3_0_1_1)
        (chk_p11 10584 c_3_3_0_2_0 c_3_3_0_2_1))
      (chk_p7 1080 (chk_p11 1080 c_3_3_1_0_0 c_3_3_1_0_1)
        (chk_p11 7560 c_3_3_1_1_0 c_3_3_1_1_1)
        (chk_p11 52920 c_3_3_1_2_0 c_3_3_1_2_1))
      (chk_p7 5400 (chk_p11 5400 c_3_3_2_0_0 c_3_3_2_0_1)
        (chk_p11 37800 c_3_3_2_1_0 c_3_3_2_1_1)
        (chk_p11 264600 c_3_3_2_2_0 c_3_3_2_2_1)))

private theorem highChecked : ∀ j < 7, (fun j => 2 ≤ j ∧ j ≤ 3) j →
    visit highTest tailParts (2 ^ j) = true := by
  intro j hj hP
  have hP' : 2 ≤ j ∧ j ≤ 3 := hP
  obtain ⟨hlo, hhi⟩ := hP'
  interval_cases j
  · exact top_2
  · exact top_3

private theorem highBound (n k : ℕ) (hn : k ^ 2 < n)
    (ha : 64 ≤ k) (hw : k ≤ 67)
    (hcomp : ∀ p ∈ highPrimes, ∀ i < k, n + i ≠ p)
    (hanchor : ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i) ∧
      (fun j => 2 ≤ j ∧ j ≤ 3) ((n + i).factorization 2)) :
    (smoothIndices n k).card ≤ (smallPrimes k).card := by
  apply le_trans _ (highCap k ha hw)
  exact finite_case2 n k 1182266884102822267511361600 64 67 18 highModulus 7 tailParts
    highPrimes highSieves highSieves4 (fun j => 2 ≤ j ∧ j ≤ 3) ha hw hn
    (highLCM k ha hw) (by decide +kernel) (by decide +kernel) (highPrimePowers k ha hw) hcomp
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) highChecked hanchor

end OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

open OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2 in
theorem omaChildProof1 : OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro n k S A hc hn _hL ha hw hanchor _h0 _hlast hcard
  have hle := highBound n k hn ha hw (by
    intro p hp i hi he
    have hprime : p.Prime := by
      simp only [highPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    apply (hc i hi).2
    rw [he]
    exact hprime) hanchor
  change S.card ≤ A.card at hle
  omega

end

section

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

def smallPrimes (k : ℕ) : Finset ℕ := (Finset.range k).filter Nat.Prime

def smoothIndices (n k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)

def intervalLCM (k : ℕ) : ℕ := (Finset.Icc 1 (k - 1)).lcm id

def distance (i j : ℕ) : ℕ := max (i - j) (j - i)

def otherSmooth (n k i : ℕ) : Finset ℕ := (smoothIndices n k).erase i

def HasAnchor (n k : ℕ) : Prop :=
  ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i)

private theorem otherSmooth_ne (n k i j : ℕ) (hj : j ∈ otherSmooth n k i) : j ≠ i :=
  (Finset.mem_erase.mp hj).1

private theorem distance_pos {i j : ℕ} (hne : j ≠ i) : 0 < distance i j := by
  unfold distance
  omega

private theorem distanceLCM_dvd (n k i : ℕ) (hi : i ∈ smoothIndices n k) :
    (otherSmooth n k i).lcm (distance i) ∣ intervalLCM k := by
  have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  apply Finset.lcm_dvd
  intro j hj
  have hjk := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).1
  apply Finset.dvd_lcm (f := id)
  exact Finset.mem_Icc.mpr ⟨distance_pos (otherSmooth_ne n k i j hj), by omega⟩

def count (R n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Nat.add (count R n j) (cond (Nat.beq (Nat.mod R (Nat.add n j)) 0) 1 0)

theorem count_eq (R n : ℕ) (w : ℕ) :
    ((Finset.range w).filter (fun j => R % (n + j) = 0)).card = count R n w := by
  induction w with
  | zero => simp [count]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hj : j ∉ (Finset.range j).filter (fun a => R % (n + a) = 0) := by simp
    by_cases hh : R % (n + j) = 0
    · have hb : Nat.beq (Nat.mod R (Nat.add n j)) 0 = true := Nat.beq_eq.mpr hh
      simp only [count, hb, cond_true]
      simp [hh, ih, Finset.card_insert_of_notMem hj]
    · have hb : Nat.beq (Nat.mod R (Nat.add n j)) 0 = false := by
        cases he : Nat.beq (Nat.mod R (Nat.add n j)) 0
        · rfl
        · exact (hh (Nat.eq_of_beq_eq_true he)).elim
      simp only [count, hb, cond_false]
      simp [hh, ih]

private theorem count_bound (n k R base w : ℕ) (hbase : base ≤ n)
    (hend : n + k ≤ base + w)
    (hdvd : ∀ i ∈ smoothIndices n k, n + i ∣ R) :
    (smoothIndices n k).card ≤ count R base w := by
  rw [← count_eq]
  refine Finset.card_le_card_of_injOn (fun i => n + i - base) ?_ ?_
  · intro i hi
    have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have he : base + (n + i - base) = n + i := by omega
    simp only [Finset.coe_filter, Finset.mem_range]
    exact ⟨by omega, by rw [he]; exact Nat.mod_eq_zero_of_dvd (hdvd i hi)⟩
  · intro i _ j _ he
    simp only at he
    omega

def window (R a w cap : ℕ) (primes : List ℕ) (n : ℕ) : Bool :=
  Nat.ble n (a * a) || Nat.ble (count R n w) cap ||
    primes.any (fun p => Nat.ble n p && Nat.blt p (n + a))

def checkAnchor (R a w cap : ℕ) (primes : List ℕ) (g : ℕ) : Bool :=
  Nat.ble g (a * a) || Nat.ble (count R (g - (w - 1)) (2 * w - 1)) cap ||
    (List.range w).all (fun i => window R a w cap primes (g - i))

theorem checkAnchor_sound (n k g R a w cap : ℕ) (primes : List ℕ)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hng : n ≤ g) (hgn : g < n + k)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hdvd : ∀ i ∈ smoothIndices n k, n + i ∣ R)
    (h : checkAnchor R a w cap primes g = true) :
    (smoothIndices n k).card ≤ cap := by
  have hna : a * a < n := by
    rw [← Nat.pow_two]
    exact (Nat.pow_le_pow_left ha 2).trans_lt hn
  simp only [checkAnchor, Bool.or_eq_true, Nat.ble_eq] at h
  rcases h with (h | h) | h
  · omega
  · exact (count_bound n k R (g - (w - 1)) (2 * w - 1) (by omega) (by omega) hdvd).trans h
  · have hg : g - n < w := by omega
    have he : g - (g - n) = n := by omega
    have ht := List.all_eq_true.mp h (g - n) (List.mem_range.mpr hg)
    rw [he] at ht
    simp only [window, Bool.or_eq_true, Nat.ble_eq] at ht
    rcases ht with (ht | ht) | ht
    · omega
    · exact (count_bound n k R n w le_rfl (by omega) hdvd).trans ht
    · obtain ⟨p, hp, hcond⟩ := List.any_eq_true.mp ht
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcond
      have hne := hcomp p hp (p - n) (by omega)
      have : n + (p - n) = p := by omega
      exact (hne this).elim

def screen (R g p : ℕ) : Bool :=
  !(Nat.beq (Nat.mod g p) 0) || Nat.beq (Nat.mod R (g - p)) 0 ||
    Nat.beq (Nat.mod R (g + p)) 0

def screen4 (R g p : ℕ) : Bool :=
  !(Nat.beq (Nat.mod g p) 0) ||
    Nat.beq (Nat.mod R (g - p)) 0 || Nat.beq (Nat.mod R (g + p)) 0 ||
    Nat.beq (Nat.mod R (g - 2 * p)) 0 || Nat.beq (Nat.mod R (g + 2 * p)) 0 ||
    Nat.beq (Nat.mod R (g - 3 * p)) 0 || Nat.beq (Nat.mod R (g + 3 * p)) 0

def fastCheck (R a w cap : ℕ) (primes sieves sieves4 : List ℕ) (g : ℕ) : Bool :=
  !(sieves.all (screen R g)) || !(sieves4.all (screen4 R g)) || checkAnchor R a w cap primes g

private theorem prime_dvd_lcm_mem (p : ℕ) (hp : p.Prime) (f : ℕ → ℕ) (A : Finset ℕ)
    (hd : p ∣ A.lcm f) : ∃ j ∈ A, p ∣ f j := by
  induction A using Finset.induction_on with
  | empty =>
    exact (hp.not_dvd_one (by simpa using hd)).elim
  | @insert j A hj ih =>
    rw [Finset.lcm_insert] at hd
    rcases hp.dvd_or_dvd_of_dvd_lcm hd with hd | hd
    · exact ⟨j, Finset.mem_insert_self _ _, hd⟩
    · obtain ⟨v, hv, hdv⟩ := ih hd
      exact ⟨v, Finset.mem_insert_of_mem hv, hdv⟩

private theorem screen_sound (n k w R i p : ℕ) (hw : k ≤ w)
    (hi : i ∈ smoothIndices n k) (hg : n + i ∣ (otherSmooth n k i).lcm (distance i))
    (hp : p.Prime) (hpw : w ≤ 2 * p)
    (hdvd : ∀ j ∈ smoothIndices n k, n + j ∣ R) :
    screen R (n + i) p = true := by
  by_cases hd : p ∣ n + i
  · obtain ⟨j, hj, hdist⟩ := prime_dvd_lcm_mem p hp _ _ (hd.trans hg)
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hjs).1
    have hdist_lt : distance i j < 2 * p := by unfold distance; omega
    obtain ⟨v, hv⟩ := hdist
    have hvp : 0 < v := by
      have hpos := distance_pos hne
      by_contra! h
      simp [show v = 0 by omega] at hv
      omega
    have hvone : v = 1 := by
      by_contra hv'
      have htwo : 2 ≤ v := by omega
      have hmul := Nat.mul_le_mul_left p htwo
      omega
    have he : distance i j = p := by simpa [hvone] using hv
    have hmod := Nat.mod_eq_zero_of_dvd (hdvd j hjs)
    simp only [screen, Bool.or_eq_true, Nat.beq_eq]
    by_cases hij : i ≤ j
    · right
      have he' : n + i + p = n + j := by unfold distance at he; omega
      rw [he']; exact hmod
    · left
      right
      have he' : n + i - p = n + j := by unfold distance at he; omega
      rw [he']; exact hmod
  · have hb : Nat.beq (Nat.mod (n + i) p) 0 = false := by
      cases hh : Nat.beq (Nat.mod (n + i) p) 0
      · rfl
      · exact (hd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hh))).elim
    simp only [screen, hb, Bool.not_false, Bool.true_or]

private theorem screen4_sound (n k w R i p : ℕ) (hw : k ≤ w)
    (hi : i ∈ smoothIndices n k) (hg : n + i ∣ (otherSmooth n k i).lcm (distance i))
    (hp : p.Prime) (hpw : w ≤ 4 * p)
    (hdvd : ∀ j ∈ smoothIndices n k, n + j ∣ R) :
    screen4 R (n + i) p = true := by
  by_cases hd : p ∣ n + i
  · obtain ⟨j, hj, hdist⟩ := prime_dvd_lcm_mem p hp _ _ (hd.trans hg)
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hjs).1
    have hdist_lt : distance i j < 4 * p := by unfold distance; omega
    obtain ⟨v, hv⟩ := hdist
    have hvp : 0 < v := by
      have hpos := distance_pos hne
      by_contra! h
      simp [show v = 0 by omega] at hv
      omega
    have hvle : v ≤ 3 := by
      by_contra! hv'
      have hmul := Nat.mul_le_mul_left p hv'
      omega
    have hmod := Nat.mod_eq_zero_of_dvd (hdvd j hjs)
    simp only [screen4, Bool.or_eq_true, Nat.beq_eq]
    rcases (show v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl
    · by_cases hij : i ≤ j
      · left; left; left; left; right
        have he' : n + i + p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; left; left; left; left; right
        have he' : n + i - p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
    · by_cases hij : i ≤ j
      · left; left; right
        have he' : n + i + 2 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; left; left; right
        have he' : n + i - 2 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
    · by_cases hij : i ≤ j
      · right
        have he' : n + i + 3 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; right
        have he' : n + i - 3 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
  · have hb : Nat.beq (Nat.mod (n + i) p) 0 = false := by
      cases hh : Nat.beq (Nat.mod (n + i) p) 0
      · rfl
      · exact (hd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hh))).elim
    simp only [screen4, hb, Bool.not_false, Bool.true_or]

def visit (test : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], x => test x
  | (p, e) :: rest, x =>
    (List.range e).all (fun j => visit test rest (Nat.mul x (Nat.pow p j)))

theorem visit_sound (test : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (x : ℕ), visit test ps x = true →
      (∀ pe ∈ ps, f pe.1 < pe.2) →
      test (x * (ps.map (fun pe => pe.1 ^ f pe.1)).prod) = true := by
  intro ps
  induction ps with
  | nil => intro x h _; simpa [visit] using h
  | cons pair rest ih =>
    obtain ⟨p, e⟩ := pair
    intro x h hf
    have hfe : f p < e := hf (p, e) (by simp)
    simp only [visit] at h
    have hj := List.all_eq_true.mp h (f p) (List.mem_range.mpr hfe)
    simpa only [List.map_cons, List.prod_cons, Nat.mul_assoc] using
      ih (x * p ^ f p) hj (fun pe hpe => hf pe (by simp [hpe]))

theorem anchor_parts (L g : ℕ) (ps : List (ℕ × ℕ)) (hL : L ≠ 0) (hg : g ≠ 0)
    (hd : g ∣ L) (hnd : (ps.map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (ps.map Prod.fst).toFinset) :
    (ps.map (fun pe => pe.1 ^ g.factorization pe.1)).prod = g := by
  change (ps.map ((fun p => p ^ g.factorization p) ∘ Prod.fst)).prod = g
  rw [← List.map_map]
  rw [← List.prod_toFinset _ hnd]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hg]
  symm
  apply Finsupp.prod_of_support_subset
  · rw [Nat.support_factorization]
    exact (Nat.primeFactors_mono hd hL).trans hps
  · intro _ _
    simp

private theorem smooth_dvd (n k i R M : ℕ) (hn : 0 < n) (hR : R ≠ 0)
    (hi : i ∈ smoothIndices n k) (hbound : n + i ≤ M)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p M ∣ R) :
    n + i ∣ R := by
  have hm : n + i ≠ 0 := by omega
  rw [← Nat.factorization_prime_le_iff_dvd hm hR]
  intro p hp
  by_cases hpi : p ∈ (n + i).primeFactors
  · have hpk := (Finset.mem_filter.mp hi).2 p hpi
    have hpR := hrP p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpk, hp⟩)
    have hpow : p ^ (n + i).factorization p ≤ n + i :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd _ _)
    exact (hp.pow_dvd_iff_le_factorization hR).mp
      ((Nat.pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt (hpow.trans hbound))).trans hpR)
  · have hzero : (n + i).factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpi
    simp [hzero]

theorem finite_case (n k L a w cap R : ℕ) (ps : List (ℕ × ℕ)) (primes sieves sieves4 : List ℕ)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hL : intervalLCM k ∣ L) (hL0 : L ≠ 0) (hR : R ≠ 0)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p (L + w) ∣ R)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hsieves : ∀ p ∈ sieves, p.Prime ∧ w ≤ 2 * p)
    (hsieves4 : ∀ p ∈ sieves4, p.Prime ∧ w ≤ 4 * p)
    (hnd : (ps.map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (ps.map Prod.fst).toFinset)
    (hpe : ∀ pe ∈ ps, L.factorization pe.1 < pe.2)
    (ht : visit (fastCheck R a w cap primes sieves sieves4) ps 1 = true)
    (ha1 : HasAnchor n k) :
    (smoothIndices n k).card ≤ cap := by
  obtain ⟨i, his, hlocal⟩ := ha1
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp his).1
  have hd : n + i ∣ L := hlocal.trans ((distanceLCM_dvd n k i his).trans hL)
  have hg0 : n + i ≠ 0 := by omega
  have hgL : n + i ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hd
  have hfac := (Nat.factorization_le_iff_dvd hg0 hL0).mpr hd
  have hcheck :=
    visit_sound _ (n + i).factorization ps 1 ht (fun pe hp => (hfac pe.1).trans_lt (hpe pe hp))
  rw [Nat.one_mul, anchor_parts L (n + i) ps hL0 hg0 hd hnd hps] at hcheck
  have hall : ∀ j ∈ smoothIndices n k, n + j ∣ R := by
    intro j hj
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact smooth_dvd n k j R (L + w) (by omega) hR hj (by omega) hrP
  have hs : sieves.all (screen R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen_sound n k w R i p hw his hlocal (hsieves p hp).1 (hsieves p hp).2 hall
  have hs4 : sieves4.all (screen4 R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen4_sound n k w R i p hw his hlocal (hsieves4 p hp).1 (hsieves4 p hp).2 hall
  have hpass : checkAnchor R a w cap primes (n + i) = true := by
    simpa only [fastCheck, hs, hs4, Bool.not_true, Bool.false_or] using hcheck
  exact checkAnchor_sound n k (n + i) R a w cap primes ha hw hn
    (by omega) (by omega) hcomp hall hpass

private theorem visit_cons (test : ℕ → Bool) (p e : ℕ) (rest : List (ℕ × ℕ)) (x : ℕ)
    (h : ∀ j < e, visit test rest (x * p ^ j) = true) :
    visit test ((p, e) :: rest) x = true :=
  List.all_eq_true.mpr (fun j hj => h j (List.mem_range.mp hj))

theorem finite_case2 (n k L a w cap R e : ℕ) (tail : List (ℕ × ℕ))
    (primes sieves sieves4 : List ℕ) (P : ℕ → Prop)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hL : intervalLCM k ∣ L) (hL0 : L ≠ 0) (hR : R ≠ 0)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p (L + w) ∣ R)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hsieves : ∀ p ∈ sieves, p.Prime ∧ w ≤ 2 * p)
    (hsieves4 : ∀ p ∈ sieves4, p.Prime ∧ w ≤ 4 * p)
    (hnd : (((2, e) :: tail).map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (((2, e) :: tail).map Prod.fst).toFinset)
    (hpe : ∀ pe ∈ (2, e) :: tail, L.factorization pe.1 < pe.2)
    (ht : ∀ j < e, P j →
      visit (fastCheck R a w cap primes sieves sieves4) tail (2 ^ j) = true)
    (ha1 : ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i) ∧
      P ((n + i).factorization 2)) :
    (smoothIndices n k).card ≤ cap := by
  obtain ⟨i, his, hlocal, hP⟩ := ha1
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp his).1
  have hd : n + i ∣ L := hlocal.trans ((distanceLCM_dvd n k i his).trans hL)
  have hg0 : n + i ≠ 0 := by omega
  have hfac := (Nat.factorization_le_iff_dvd hg0 hL0).mpr hd
  have h2e : (n + i).factorization 2 < e :=
    (hfac 2).trans_lt (hpe (2, e) (by simp))
  have hcheck :=
    visit_sound _ (n + i).factorization tail (2 ^ (n + i).factorization 2) (ht _ h2e hP)
      (fun pe hp => (hfac pe.1).trans_lt (hpe pe (by simp [hp])))
  have hprod := anchor_parts L (n + i) ((2, e) :: tail) hL0 hg0 hd hnd hps
  rw [List.map_cons, List.prod_cons] at hprod
  have key : 2 ^ (n + i).factorization 2 *
      (tail.map (fun pe => pe.1 ^ (n + i).factorization pe.1)).prod = n + i := hprod
  rw [key] at hcheck
  have hgL : n + i ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hd
  have hall : ∀ j ∈ smoothIndices n k, n + j ∣ R := by
    intro j hj
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact smooth_dvd n k j R (L + w) (by omega) hR hj (by omega) hrP
  have hs : sieves.all (screen R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen_sound n k w R i p hw his hlocal (hsieves p hp).1 (hsieves p hp).2 hall
  have hs4 : sieves4.all (screen4 R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen4_sound n k w R i p hw his hlocal (hsieves4 p hp).1 (hsieves4 p hp).2 hall
  have hpass : checkAnchor R a w cap primes (n + i) = true := by
    simpa only [fastCheck, hs, hs4, Bool.not_true, Bool.false_or] using hcheck
  exact checkAnchor_sound n k (n + i) R a w cap primes ha hw hn
    (by omega) (by omega) hcomp hall hpass

private def midParts : List (ℕ × ℕ) :=
  [(13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2), (47, 2), (53, 2), (59, 2), (61, 2)]

private def p11Parts : List (ℕ × ℕ) := (11, 2) :: midParts
private def p7Parts : List (ℕ × ℕ) := (7, 3) :: p11Parts
private def leafParts : List (ℕ × ℕ) := (5, 3) :: p7Parts
private def tailParts : List (ℕ × ℕ) := (3, 4) :: leafParts
private def highParts : List (ℕ × ℕ) := (2, 7) :: tailParts


private def highPrimes : List ℕ :=
  [4159, 4231, 4297, 4391, 4463, 4523, 4649, 4751, 4813, 4889, 4957, 5051, 5119, 5237, 5303, 5449, 5639, 5827, 6781, 6899]

private def highSieves : List ℕ := [61, 59, 53, 47, 43, 41, 37]

private def highSieves4 : List ℕ := [31, 29, 23, 19, 17]

private def highModulus : ℕ :=
  2558691406368218711275156455550480833087669557151904215174536437321354467890130547660228047569503905619950380209281511249257679982510019426085792465548757253916223087167025515908222832131960502133712709113110446702550599684665977302437725045070941522164336280783716968725830400884667221118409976815437630419588088154167580318361775784157106644977142073736032100753899367658797076620414488370158898641977141171180869663605648728980343855513600000000000000000000000000000000000000

private def highTest : ℕ → Bool :=
  fastCheck highModulus 64 67 18 highPrimes highSieves highSieves4

private theorem highLCM (k : ℕ) (ha : 64 ≤ k) (hw : k ≤ 67) :
    intervalLCM k ∣ 1182266884102822267511361600 := by
  interval_cases k <;> decide +kernel

private theorem highCap (k : ℕ) (ha : 64 ≤ k) (hw : k ≤ 67) :
    18 ≤ (smallPrimes k).card := by
  interval_cases k <;> decide +kernel

private theorem highPrimePowers (k : ℕ) (ha : 64 ≤ k) (hw : k ≤ 67) :
    ∀ p ∈ smallPrimes k, p ^ Nat.log p (1182266884102822267511361600 + 67) ∣ highModulus := by
  interval_cases k <;> decide +kernel


private theorem chk_p11 (x : ℕ)
    (h0 : visit highTest midParts (x * 11 ^ 0) = true)
    (h1 : visit highTest midParts (x * 11 ^ 1) = true) :
    visit highTest p11Parts x = true := by
  unfold p11Parts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1

private theorem chk_p7 (x : ℕ)
    (h0 : visit highTest p11Parts (x * 7 ^ 0) = true)
    (h1 : visit highTest p11Parts (x * 7 ^ 1) = true)
    (h2 : visit highTest p11Parts (x * 7 ^ 2) = true) :
    visit highTest p7Parts x = true := by
  unfold p7Parts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2

private theorem chk_p5 (x : ℕ)
    (h0 : visit highTest p7Parts (x * 5 ^ 0) = true)
    (h1 : visit highTest p7Parts (x * 5 ^ 1) = true)
    (h2 : visit highTest p7Parts (x * 5 ^ 2) = true) :
    visit highTest leafParts x = true := by
  unfold leafParts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2

private theorem chk_p3 (x : ℕ)
    (h0 : visit highTest leafParts (x * 3 ^ 0) = true)
    (h1 : visit highTest leafParts (x * 3 ^ 1) = true)
    (h2 : visit highTest leafParts (x * 3 ^ 2) = true)
    (h3 : visit highTest leafParts (x * 3 ^ 3) = true) :
    visit highTest tailParts x = true := by
  unfold tailParts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem c_4_0_0_0_0 : visit highTest midParts 16 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_0_0_1 : visit highTest midParts 176 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_0_1_0 : visit highTest midParts 112 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_0_1_1 : visit highTest midParts 1232 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_0_2_0 : visit highTest midParts 784 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_0_2_1 : visit highTest midParts 8624 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_1_0_0 : visit highTest midParts 80 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_1_0_1 : visit highTest midParts 880 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_1_1_0 : visit highTest midParts 560 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_1_1_1 : visit highTest midParts 6160 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_1_2_0 : visit highTest midParts 3920 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_1_2_1 : visit highTest midParts 43120 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_2_0_0 : visit highTest midParts 400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_2_0_1 : visit highTest midParts 4400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_2_1_0 : visit highTest midParts 2800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_2_1_1 : visit highTest midParts 30800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_2_2_0 : visit highTest midParts 19600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_2_2_1 : visit highTest midParts 215600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_0_0_0 : visit highTest midParts 48 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_0_0_1 : visit highTest midParts 528 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_0_1_0 : visit highTest midParts 336 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_0_1_1 : visit highTest midParts 3696 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_0_2_0 : visit highTest midParts 2352 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_0_2_1 : visit highTest midParts 25872 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_1_0_0 : visit highTest midParts 240 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_1_0_1 : visit highTest midParts 2640 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_1_1_0 : visit highTest midParts 1680 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_1_1_1 : visit highTest midParts 18480 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_1_2_0 : visit highTest midParts 11760 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_1_2_1 : visit highTest midParts 129360 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_2_0_0 : visit highTest midParts 1200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_2_0_1 : visit highTest midParts 13200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_2_1_0 : visit highTest midParts 8400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_2_1_1 : visit highTest midParts 92400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_2_2_0 : visit highTest midParts 58800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_2_2_1 : visit highTest midParts 646800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_0_0_0 : visit highTest midParts 144 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_0_0_1 : visit highTest midParts 1584 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_0_1_0 : visit highTest midParts 1008 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_0_1_1 : visit highTest midParts 11088 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_0_2_0 : visit highTest midParts 7056 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_0_2_1 : visit highTest midParts 77616 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_1_0_0 : visit highTest midParts 720 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_1_0_1 : visit highTest midParts 7920 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_1_1_0 : visit highTest midParts 5040 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_1_1_1 : visit highTest midParts 55440 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_1_2_0 : visit highTest midParts 35280 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_1_2_1 : visit highTest midParts 388080 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_2_0_0 : visit highTest midParts 3600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_2_0_1 : visit highTest midParts 39600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_2_1_0 : visit highTest midParts 25200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_2_1_1 : visit highTest midParts 277200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_2_2_0 : visit highTest midParts 176400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_2_2_1 : visit highTest midParts 1940400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_0_0_0 : visit highTest midParts 432 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_0_0_1 : visit highTest midParts 4752 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_0_1_0 : visit highTest midParts 3024 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_0_1_1 : visit highTest midParts 33264 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_0_2_0 : visit highTest midParts 21168 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_0_2_1 : visit highTest midParts 232848 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_1_0_0 : visit highTest midParts 2160 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_1_0_1 : visit highTest midParts 23760 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_1_1_0 : visit highTest midParts 15120 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_1_1_1 : visit highTest midParts 166320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_1_2_0 : visit highTest midParts 105840 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_1_2_1 : visit highTest midParts 1164240 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_2_0_0 : visit highTest midParts 10800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_2_0_1 : visit highTest midParts 118800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_2_1_0 : visit highTest midParts 75600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_2_1_1 : visit highTest midParts 831600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_2_2_0 : visit highTest midParts 529200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_2_2_1 : visit highTest midParts 5821200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_0_0_0 : visit highTest midParts 32 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_0_0_1 : visit highTest midParts 352 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_0_1_0 : visit highTest midParts 224 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_0_1_1 : visit highTest midParts 2464 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_0_2_0 : visit highTest midParts 1568 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_0_2_1 : visit highTest midParts 17248 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_1_0_0 : visit highTest midParts 160 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_1_0_1 : visit highTest midParts 1760 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_1_1_0 : visit highTest midParts 1120 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_1_1_1 : visit highTest midParts 12320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_1_2_0 : visit highTest midParts 7840 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_1_2_1 : visit highTest midParts 86240 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_2_0_0 : visit highTest midParts 800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_2_0_1 : visit highTest midParts 8800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_2_1_0 : visit highTest midParts 5600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_2_1_1 : visit highTest midParts 61600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_2_2_0 : visit highTest midParts 39200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_2_2_1 : visit highTest midParts 431200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_0_0_0 : visit highTest midParts 96 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_0_0_1 : visit highTest midParts 1056 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_0_1_0 : visit highTest midParts 672 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_0_1_1 : visit highTest midParts 7392 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_0_2_0 : visit highTest midParts 4704 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_0_2_1 : visit highTest midParts 51744 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_1_0_0 : visit highTest midParts 480 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_1_0_1 : visit highTest midParts 5280 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_1_1_0 : visit highTest midParts 3360 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_1_1_1 : visit highTest midParts 36960 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_1_2_0 : visit highTest midParts 23520 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_1_2_1 : visit highTest midParts 258720 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_2_0_0 : visit highTest midParts 2400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_2_0_1 : visit highTest midParts 26400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_2_1_0 : visit highTest midParts 16800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_2_1_1 : visit highTest midParts 184800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_2_2_0 : visit highTest midParts 117600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_2_2_1 : visit highTest midParts 1293600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_0_0_0 : visit highTest midParts 288 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_0_0_1 : visit highTest midParts 3168 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_0_1_0 : visit highTest midParts 2016 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_0_1_1 : visit highTest midParts 22176 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_0_2_0 : visit highTest midParts 14112 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_0_2_1 : visit highTest midParts 155232 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_1_0_0 : visit highTest midParts 1440 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_1_0_1 : visit highTest midParts 15840 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_1_1_0 : visit highTest midParts 10080 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_1_1_1 : visit highTest midParts 110880 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_1_2_0 : visit highTest midParts 70560 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_1_2_1 : visit highTest midParts 776160 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_2_0_0 : visit highTest midParts 7200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_2_0_1 : visit highTest midParts 79200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_2_1_0 : visit highTest midParts 50400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_2_1_1 : visit highTest midParts 554400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_2_2_0 : visit highTest midParts 352800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_2_2_1 : visit highTest midParts 3880800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_0_0_0 : visit highTest midParts 864 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_0_0_1 : visit highTest midParts 9504 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_0_1_0 : visit highTest midParts 6048 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_0_1_1 : visit highTest midParts 66528 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_0_2_0 : visit highTest midParts 42336 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_0_2_1 : visit highTest midParts 465696 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_1_0_0 : visit highTest midParts 4320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_1_0_1 : visit highTest midParts 47520 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_1_1_0 : visit highTest midParts 30240 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_1_1_1 : visit highTest midParts 332640 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_1_2_0 : visit highTest midParts 211680 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_1_2_1 : visit highTest midParts 2328480 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_2_0_0 : visit highTest midParts 21600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_2_0_1 : visit highTest midParts 237600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_2_1_0 : visit highTest midParts 151200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_2_1_1 : visit highTest midParts 1663200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_2_2_0 : visit highTest midParts 1058400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_2_2_1 : visit highTest midParts 11642400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem top_4 : visit highTest tailParts (2 ^ 4) = true :=
  chk_p3 16
    (chk_p5 16
      (chk_p7 16 (chk_p11 16 c_4_0_0_0_0 c_4_0_0_0_1)
        (chk_p11 112 c_4_0_0_1_0 c_4_0_0_1_1)
        (chk_p11 784 c_4_0_0_2_0 c_4_0_0_2_1))
      (chk_p7 80 (chk_p11 80 c_4_0_1_0_0 c_4_0_1_0_1)
        (chk_p11 560 c_4_0_1_1_0 c_4_0_1_1_1)
        (chk_p11 3920 c_4_0_1_2_0 c_4_0_1_2_1))
      (chk_p7 400 (chk_p11 400 c_4_0_2_0_0 c_4_0_2_0_1)
        (chk_p11 2800 c_4_0_2_1_0 c_4_0_2_1_1)
        (chk_p11 19600 c_4_0_2_2_0 c_4_0_2_2_1)))
    (chk_p5 48
      (chk_p7 48 (chk_p11 48 c_4_1_0_0_0 c_4_1_0_0_1)
        (chk_p11 336 c_4_1_0_1_0 c_4_1_0_1_1)
        (chk_p11 2352 c_4_1_0_2_0 c_4_1_0_2_1))
      (chk_p7 240 (chk_p11 240 c_4_1_1_0_0 c_4_1_1_0_1)
        (chk_p11 1680 c_4_1_1_1_0 c_4_1_1_1_1)
        (chk_p11 11760 c_4_1_1_2_0 c_4_1_1_2_1))
      (chk_p7 1200 (chk_p11 1200 c_4_1_2_0_0 c_4_1_2_0_1)
        (chk_p11 8400 c_4_1_2_1_0 c_4_1_2_1_1)
        (chk_p11 58800 c_4_1_2_2_0 c_4_1_2_2_1)))
    (chk_p5 144
      (chk_p7 144 (chk_p11 144 c_4_2_0_0_0 c_4_2_0_0_1)
        (chk_p11 1008 c_4_2_0_1_0 c_4_2_0_1_1)
        (chk_p11 7056 c_4_2_0_2_0 c_4_2_0_2_1))
      (chk_p7 720 (chk_p11 720 c_4_2_1_0_0 c_4_2_1_0_1)
        (chk_p11 5040 c_4_2_1_1_0 c_4_2_1_1_1)
        (chk_p11 35280 c_4_2_1_2_0 c_4_2_1_2_1))
      (chk_p7 3600 (chk_p11 3600 c_4_2_2_0_0 c_4_2_2_0_1)
        (chk_p11 25200 c_4_2_2_1_0 c_4_2_2_1_1)
        (chk_p11 176400 c_4_2_2_2_0 c_4_2_2_2_1)))
    (chk_p5 432
      (chk_p7 432 (chk_p11 432 c_4_3_0_0_0 c_4_3_0_0_1)
        (chk_p11 3024 c_4_3_0_1_0 c_4_3_0_1_1)
        (chk_p11 21168 c_4_3_0_2_0 c_4_3_0_2_1))
      (chk_p7 2160 (chk_p11 2160 c_4_3_1_0_0 c_4_3_1_0_1)
        (chk_p11 15120 c_4_3_1_1_0 c_4_3_1_1_1)
        (chk_p11 105840 c_4_3_1_2_0 c_4_3_1_2_1))
      (chk_p7 10800 (chk_p11 10800 c_4_3_2_0_0 c_4_3_2_0_1)
        (chk_p11 75600 c_4_3_2_1_0 c_4_3_2_1_1)
        (chk_p11 529200 c_4_3_2_2_0 c_4_3_2_2_1)))

private theorem top_5 : visit highTest tailParts (2 ^ 5) = true :=
  chk_p3 32
    (chk_p5 32
      (chk_p7 32 (chk_p11 32 c_5_0_0_0_0 c_5_0_0_0_1)
        (chk_p11 224 c_5_0_0_1_0 c_5_0_0_1_1)
        (chk_p11 1568 c_5_0_0_2_0 c_5_0_0_2_1))
      (chk_p7 160 (chk_p11 160 c_5_0_1_0_0 c_5_0_1_0_1)
        (chk_p11 1120 c_5_0_1_1_0 c_5_0_1_1_1)
        (chk_p11 7840 c_5_0_1_2_0 c_5_0_1_2_1))
      (chk_p7 800 (chk_p11 800 c_5_0_2_0_0 c_5_0_2_0_1)
        (chk_p11 5600 c_5_0_2_1_0 c_5_0_2_1_1)
        (chk_p11 39200 c_5_0_2_2_0 c_5_0_2_2_1)))
    (chk_p5 96
      (chk_p7 96 (chk_p11 96 c_5_1_0_0_0 c_5_1_0_0_1)
        (chk_p11 672 c_5_1_0_1_0 c_5_1_0_1_1)
        (chk_p11 4704 c_5_1_0_2_0 c_5_1_0_2_1))
      (chk_p7 480 (chk_p11 480 c_5_1_1_0_0 c_5_1_1_0_1)
        (chk_p11 3360 c_5_1_1_1_0 c_5_1_1_1_1)
        (chk_p11 23520 c_5_1_1_2_0 c_5_1_1_2_1))
      (chk_p7 2400 (chk_p11 2400 c_5_1_2_0_0 c_5_1_2_0_1)
        (chk_p11 16800 c_5_1_2_1_0 c_5_1_2_1_1)
        (chk_p11 117600 c_5_1_2_2_0 c_5_1_2_2_1)))
    (chk_p5 288
      (chk_p7 288 (chk_p11 288 c_5_2_0_0_0 c_5_2_0_0_1)
        (chk_p11 2016 c_5_2_0_1_0 c_5_2_0_1_1)
        (chk_p11 14112 c_5_2_0_2_0 c_5_2_0_2_1))
      (chk_p7 1440 (chk_p11 1440 c_5_2_1_0_0 c_5_2_1_0_1)
        (chk_p11 10080 c_5_2_1_1_0 c_5_2_1_1_1)
        (chk_p11 70560 c_5_2_1_2_0 c_5_2_1_2_1))
      (chk_p7 7200 (chk_p11 7200 c_5_2_2_0_0 c_5_2_2_0_1)
        (chk_p11 50400 c_5_2_2_1_0 c_5_2_2_1_1)
        (chk_p11 352800 c_5_2_2_2_0 c_5_2_2_2_1)))
    (chk_p5 864
      (chk_p7 864 (chk_p11 864 c_5_3_0_0_0 c_5_3_0_0_1)
        (chk_p11 6048 c_5_3_0_1_0 c_5_3_0_1_1)
        (chk_p11 42336 c_5_3_0_2_0 c_5_3_0_2_1))
      (chk_p7 4320 (chk_p11 4320 c_5_3_1_0_0 c_5_3_1_0_1)
        (chk_p11 30240 c_5_3_1_1_0 c_5_3_1_1_1)
        (chk_p11 211680 c_5_3_1_2_0 c_5_3_1_2_1))
      (chk_p7 21600 (chk_p11 21600 c_5_3_2_0_0 c_5_3_2_0_1)
        (chk_p11 151200 c_5_3_2_1_0 c_5_3_2_1_1)
        (chk_p11 1058400 c_5_3_2_2_0 c_5_3_2_2_1)))

private theorem highChecked : ∀ j < 7, (fun j => 4 ≤ j ∧ j ≤ 5) j →
    visit highTest tailParts (2 ^ j) = true := by
  intro j hj hP
  have hP' : 4 ≤ j ∧ j ≤ 5 := hP
  obtain ⟨hlo, hhi⟩ := hP'
  interval_cases j
  · exact top_4
  · exact top_5

private theorem highBound (n k : ℕ) (hn : k ^ 2 < n)
    (ha : 64 ≤ k) (hw : k ≤ 67)
    (hcomp : ∀ p ∈ highPrimes, ∀ i < k, n + i ≠ p)
    (hanchor : ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i) ∧
      (fun j => 4 ≤ j ∧ j ≤ 5) ((n + i).factorization 2)) :
    (smoothIndices n k).card ≤ (smallPrimes k).card := by
  apply le_trans _ (highCap k ha hw)
  exact finite_case2 n k 1182266884102822267511361600 64 67 18 highModulus 7 tailParts
    highPrimes highSieves highSieves4 (fun j => 4 ≤ j ∧ j ≤ 5) ha hw hn
    (highLCM k ha hw) (by decide +kernel) (by decide +kernel) (highPrimePowers k ha hw) hcomp
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) highChecked hanchor

end OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

open OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3 in
theorem omaChildProof2 : OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro n k S A hc hn _hL ha hw hanchor _h0 _hlast hcard
  have hle := highBound n k hn ha hw (by
    intro p hp i hi he
    have hprime : p.Prime := by
      simp only [highPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    apply (hc i hi).2
    rw [he]
    exact hprime) hanchor
  change S.card ≤ A.card at hle
  omega

end

section

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4

def smallPrimes (k : ℕ) : Finset ℕ := (Finset.range k).filter Nat.Prime

def smoothIndices (n k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)

def intervalLCM (k : ℕ) : ℕ := (Finset.Icc 1 (k - 1)).lcm id

def distance (i j : ℕ) : ℕ := max (i - j) (j - i)

def otherSmooth (n k i : ℕ) : Finset ℕ := (smoothIndices n k).erase i

def HasAnchor (n k : ℕ) : Prop :=
  ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i)

private theorem otherSmooth_ne (n k i j : ℕ) (hj : j ∈ otherSmooth n k i) : j ≠ i :=
  (Finset.mem_erase.mp hj).1

private theorem distance_pos {i j : ℕ} (hne : j ≠ i) : 0 < distance i j := by
  unfold distance
  omega

private theorem distanceLCM_dvd (n k i : ℕ) (hi : i ∈ smoothIndices n k) :
    (otherSmooth n k i).lcm (distance i) ∣ intervalLCM k := by
  have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  apply Finset.lcm_dvd
  intro j hj
  have hjk := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).1
  apply Finset.dvd_lcm (f := id)
  exact Finset.mem_Icc.mpr ⟨distance_pos (otherSmooth_ne n k i j hj), by omega⟩

def count (R n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Nat.add (count R n j) (cond (Nat.beq (Nat.mod R (Nat.add n j)) 0) 1 0)

theorem count_eq (R n : ℕ) (w : ℕ) :
    ((Finset.range w).filter (fun j => R % (n + j) = 0)).card = count R n w := by
  induction w with
  | zero => simp [count]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hj : j ∉ (Finset.range j).filter (fun a => R % (n + a) = 0) := by simp
    by_cases hh : R % (n + j) = 0
    · have hb : Nat.beq (Nat.mod R (Nat.add n j)) 0 = true := Nat.beq_eq.mpr hh
      simp only [count, hb, cond_true]
      simp [hh, ih, Finset.card_insert_of_notMem hj]
    · have hb : Nat.beq (Nat.mod R (Nat.add n j)) 0 = false := by
        cases he : Nat.beq (Nat.mod R (Nat.add n j)) 0
        · rfl
        · exact (hh (Nat.eq_of_beq_eq_true he)).elim
      simp only [count, hb, cond_false]
      simp [hh, ih]

private theorem count_bound (n k R base w : ℕ) (hbase : base ≤ n)
    (hend : n + k ≤ base + w)
    (hdvd : ∀ i ∈ smoothIndices n k, n + i ∣ R) :
    (smoothIndices n k).card ≤ count R base w := by
  rw [← count_eq]
  refine Finset.card_le_card_of_injOn (fun i => n + i - base) ?_ ?_
  · intro i hi
    have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have he : base + (n + i - base) = n + i := by omega
    simp only [Finset.coe_filter, Finset.mem_range]
    exact ⟨by omega, by rw [he]; exact Nat.mod_eq_zero_of_dvd (hdvd i hi)⟩
  · intro i _ j _ he
    simp only at he
    omega

def window (R a w cap : ℕ) (primes : List ℕ) (n : ℕ) : Bool :=
  Nat.ble n (a * a) || Nat.ble (count R n w) cap ||
    primes.any (fun p => Nat.ble n p && Nat.blt p (n + a))

def checkAnchor (R a w cap : ℕ) (primes : List ℕ) (g : ℕ) : Bool :=
  Nat.ble g (a * a) || Nat.ble (count R (g - (w - 1)) (2 * w - 1)) cap ||
    (List.range w).all (fun i => window R a w cap primes (g - i))

theorem checkAnchor_sound (n k g R a w cap : ℕ) (primes : List ℕ)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hng : n ≤ g) (hgn : g < n + k)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hdvd : ∀ i ∈ smoothIndices n k, n + i ∣ R)
    (h : checkAnchor R a w cap primes g = true) :
    (smoothIndices n k).card ≤ cap := by
  have hna : a * a < n := by
    rw [← Nat.pow_two]
    exact (Nat.pow_le_pow_left ha 2).trans_lt hn
  simp only [checkAnchor, Bool.or_eq_true, Nat.ble_eq] at h
  rcases h with (h | h) | h
  · omega
  · exact (count_bound n k R (g - (w - 1)) (2 * w - 1) (by omega) (by omega) hdvd).trans h
  · have hg : g - n < w := by omega
    have he : g - (g - n) = n := by omega
    have ht := List.all_eq_true.mp h (g - n) (List.mem_range.mpr hg)
    rw [he] at ht
    simp only [window, Bool.or_eq_true, Nat.ble_eq] at ht
    rcases ht with (ht | ht) | ht
    · omega
    · exact (count_bound n k R n w le_rfl (by omega) hdvd).trans ht
    · obtain ⟨p, hp, hcond⟩ := List.any_eq_true.mp ht
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcond
      have hne := hcomp p hp (p - n) (by omega)
      have : n + (p - n) = p := by omega
      exact (hne this).elim

def screen (R g p : ℕ) : Bool :=
  !(Nat.beq (Nat.mod g p) 0) || Nat.beq (Nat.mod R (g - p)) 0 ||
    Nat.beq (Nat.mod R (g + p)) 0

def screen4 (R g p : ℕ) : Bool :=
  !(Nat.beq (Nat.mod g p) 0) ||
    Nat.beq (Nat.mod R (g - p)) 0 || Nat.beq (Nat.mod R (g + p)) 0 ||
    Nat.beq (Nat.mod R (g - 2 * p)) 0 || Nat.beq (Nat.mod R (g + 2 * p)) 0 ||
    Nat.beq (Nat.mod R (g - 3 * p)) 0 || Nat.beq (Nat.mod R (g + 3 * p)) 0

def fastCheck (R a w cap : ℕ) (primes sieves sieves4 : List ℕ) (g : ℕ) : Bool :=
  !(sieves.all (screen R g)) || !(sieves4.all (screen4 R g)) || checkAnchor R a w cap primes g

private theorem prime_dvd_lcm_mem (p : ℕ) (hp : p.Prime) (f : ℕ → ℕ) (A : Finset ℕ)
    (hd : p ∣ A.lcm f) : ∃ j ∈ A, p ∣ f j := by
  induction A using Finset.induction_on with
  | empty =>
    exact (hp.not_dvd_one (by simpa using hd)).elim
  | @insert j A hj ih =>
    rw [Finset.lcm_insert] at hd
    rcases hp.dvd_or_dvd_of_dvd_lcm hd with hd | hd
    · exact ⟨j, Finset.mem_insert_self _ _, hd⟩
    · obtain ⟨v, hv, hdv⟩ := ih hd
      exact ⟨v, Finset.mem_insert_of_mem hv, hdv⟩

private theorem screen_sound (n k w R i p : ℕ) (hw : k ≤ w)
    (hi : i ∈ smoothIndices n k) (hg : n + i ∣ (otherSmooth n k i).lcm (distance i))
    (hp : p.Prime) (hpw : w ≤ 2 * p)
    (hdvd : ∀ j ∈ smoothIndices n k, n + j ∣ R) :
    screen R (n + i) p = true := by
  by_cases hd : p ∣ n + i
  · obtain ⟨j, hj, hdist⟩ := prime_dvd_lcm_mem p hp _ _ (hd.trans hg)
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hjs).1
    have hdist_lt : distance i j < 2 * p := by unfold distance; omega
    obtain ⟨v, hv⟩ := hdist
    have hvp : 0 < v := by
      have hpos := distance_pos hne
      by_contra! h
      simp [show v = 0 by omega] at hv
      omega
    have hvone : v = 1 := by
      by_contra hv'
      have htwo : 2 ≤ v := by omega
      have hmul := Nat.mul_le_mul_left p htwo
      omega
    have he : distance i j = p := by simpa [hvone] using hv
    have hmod := Nat.mod_eq_zero_of_dvd (hdvd j hjs)
    simp only [screen, Bool.or_eq_true, Nat.beq_eq]
    by_cases hij : i ≤ j
    · right
      have he' : n + i + p = n + j := by unfold distance at he; omega
      rw [he']; exact hmod
    · left
      right
      have he' : n + i - p = n + j := by unfold distance at he; omega
      rw [he']; exact hmod
  · have hb : Nat.beq (Nat.mod (n + i) p) 0 = false := by
      cases hh : Nat.beq (Nat.mod (n + i) p) 0
      · rfl
      · exact (hd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hh))).elim
    simp only [screen, hb, Bool.not_false, Bool.true_or]

private theorem screen4_sound (n k w R i p : ℕ) (hw : k ≤ w)
    (hi : i ∈ smoothIndices n k) (hg : n + i ∣ (otherSmooth n k i).lcm (distance i))
    (hp : p.Prime) (hpw : w ≤ 4 * p)
    (hdvd : ∀ j ∈ smoothIndices n k, n + j ∣ R) :
    screen4 R (n + i) p = true := by
  by_cases hd : p ∣ n + i
  · obtain ⟨j, hj, hdist⟩ := prime_dvd_lcm_mem p hp _ _ (hd.trans hg)
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hjs).1
    have hdist_lt : distance i j < 4 * p := by unfold distance; omega
    obtain ⟨v, hv⟩ := hdist
    have hvp : 0 < v := by
      have hpos := distance_pos hne
      by_contra! h
      simp [show v = 0 by omega] at hv
      omega
    have hvle : v ≤ 3 := by
      by_contra! hv'
      have hmul := Nat.mul_le_mul_left p hv'
      omega
    have hmod := Nat.mod_eq_zero_of_dvd (hdvd j hjs)
    simp only [screen4, Bool.or_eq_true, Nat.beq_eq]
    rcases (show v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl
    · by_cases hij : i ≤ j
      · left; left; left; left; right
        have he' : n + i + p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; left; left; left; left; right
        have he' : n + i - p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
    · by_cases hij : i ≤ j
      · left; left; right
        have he' : n + i + 2 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; left; left; right
        have he' : n + i - 2 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
    · by_cases hij : i ≤ j
      · right
        have he' : n + i + 3 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; right
        have he' : n + i - 3 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
  · have hb : Nat.beq (Nat.mod (n + i) p) 0 = false := by
      cases hh : Nat.beq (Nat.mod (n + i) p) 0
      · rfl
      · exact (hd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hh))).elim
    simp only [screen4, hb, Bool.not_false, Bool.true_or]

def visit (test : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], x => test x
  | (p, e) :: rest, x =>
    (List.range e).all (fun j => visit test rest (Nat.mul x (Nat.pow p j)))

theorem visit_sound (test : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (x : ℕ), visit test ps x = true →
      (∀ pe ∈ ps, f pe.1 < pe.2) →
      test (x * (ps.map (fun pe => pe.1 ^ f pe.1)).prod) = true := by
  intro ps
  induction ps with
  | nil => intro x h _; simpa [visit] using h
  | cons pair rest ih =>
    obtain ⟨p, e⟩ := pair
    intro x h hf
    have hfe : f p < e := hf (p, e) (by simp)
    simp only [visit] at h
    have hj := List.all_eq_true.mp h (f p) (List.mem_range.mpr hfe)
    simpa only [List.map_cons, List.prod_cons, Nat.mul_assoc] using
      ih (x * p ^ f p) hj (fun pe hpe => hf pe (by simp [hpe]))

theorem anchor_parts (L g : ℕ) (ps : List (ℕ × ℕ)) (hL : L ≠ 0) (hg : g ≠ 0)
    (hd : g ∣ L) (hnd : (ps.map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (ps.map Prod.fst).toFinset) :
    (ps.map (fun pe => pe.1 ^ g.factorization pe.1)).prod = g := by
  change (ps.map ((fun p => p ^ g.factorization p) ∘ Prod.fst)).prod = g
  rw [← List.map_map]
  rw [← List.prod_toFinset _ hnd]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hg]
  symm
  apply Finsupp.prod_of_support_subset
  · rw [Nat.support_factorization]
    exact (Nat.primeFactors_mono hd hL).trans hps
  · intro _ _
    simp

private theorem smooth_dvd (n k i R M : ℕ) (hn : 0 < n) (hR : R ≠ 0)
    (hi : i ∈ smoothIndices n k) (hbound : n + i ≤ M)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p M ∣ R) :
    n + i ∣ R := by
  have hm : n + i ≠ 0 := by omega
  rw [← Nat.factorization_prime_le_iff_dvd hm hR]
  intro p hp
  by_cases hpi : p ∈ (n + i).primeFactors
  · have hpk := (Finset.mem_filter.mp hi).2 p hpi
    have hpR := hrP p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpk, hp⟩)
    have hpow : p ^ (n + i).factorization p ≤ n + i :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd _ _)
    exact (hp.pow_dvd_iff_le_factorization hR).mp
      ((Nat.pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt (hpow.trans hbound))).trans hpR)
  · have hzero : (n + i).factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpi
    simp [hzero]

theorem finite_case (n k L a w cap R : ℕ) (ps : List (ℕ × ℕ)) (primes sieves sieves4 : List ℕ)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hL : intervalLCM k ∣ L) (hL0 : L ≠ 0) (hR : R ≠ 0)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p (L + w) ∣ R)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hsieves : ∀ p ∈ sieves, p.Prime ∧ w ≤ 2 * p)
    (hsieves4 : ∀ p ∈ sieves4, p.Prime ∧ w ≤ 4 * p)
    (hnd : (ps.map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (ps.map Prod.fst).toFinset)
    (hpe : ∀ pe ∈ ps, L.factorization pe.1 < pe.2)
    (ht : visit (fastCheck R a w cap primes sieves sieves4) ps 1 = true)
    (ha1 : HasAnchor n k) :
    (smoothIndices n k).card ≤ cap := by
  obtain ⟨i, his, hlocal⟩ := ha1
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp his).1
  have hd : n + i ∣ L := hlocal.trans ((distanceLCM_dvd n k i his).trans hL)
  have hg0 : n + i ≠ 0 := by omega
  have hgL : n + i ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hd
  have hfac := (Nat.factorization_le_iff_dvd hg0 hL0).mpr hd
  have hcheck :=
    visit_sound _ (n + i).factorization ps 1 ht (fun pe hp => (hfac pe.1).trans_lt (hpe pe hp))
  rw [Nat.one_mul, anchor_parts L (n + i) ps hL0 hg0 hd hnd hps] at hcheck
  have hall : ∀ j ∈ smoothIndices n k, n + j ∣ R := by
    intro j hj
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact smooth_dvd n k j R (L + w) (by omega) hR hj (by omega) hrP
  have hs : sieves.all (screen R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen_sound n k w R i p hw his hlocal (hsieves p hp).1 (hsieves p hp).2 hall
  have hs4 : sieves4.all (screen4 R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen4_sound n k w R i p hw his hlocal (hsieves4 p hp).1 (hsieves4 p hp).2 hall
  have hpass : checkAnchor R a w cap primes (n + i) = true := by
    simpa only [fastCheck, hs, hs4, Bool.not_true, Bool.false_or] using hcheck
  exact checkAnchor_sound n k (n + i) R a w cap primes ha hw hn
    (by omega) (by omega) hcomp hall hpass

private theorem visit_cons (test : ℕ → Bool) (p e : ℕ) (rest : List (ℕ × ℕ)) (x : ℕ)
    (h : ∀ j < e, visit test rest (x * p ^ j) = true) :
    visit test ((p, e) :: rest) x = true :=
  List.all_eq_true.mpr (fun j hj => h j (List.mem_range.mp hj))

theorem finite_case2 (n k L a w cap R e : ℕ) (tail : List (ℕ × ℕ))
    (primes sieves sieves4 : List ℕ) (P : ℕ → Prop)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hL : intervalLCM k ∣ L) (hL0 : L ≠ 0) (hR : R ≠ 0)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p (L + w) ∣ R)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hsieves : ∀ p ∈ sieves, p.Prime ∧ w ≤ 2 * p)
    (hsieves4 : ∀ p ∈ sieves4, p.Prime ∧ w ≤ 4 * p)
    (hnd : (((2, e) :: tail).map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (((2, e) :: tail).map Prod.fst).toFinset)
    (hpe : ∀ pe ∈ (2, e) :: tail, L.factorization pe.1 < pe.2)
    (ht : ∀ j < e, P j →
      visit (fastCheck R a w cap primes sieves sieves4) tail (2 ^ j) = true)
    (ha1 : ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i) ∧
      P ((n + i).factorization 2)) :
    (smoothIndices n k).card ≤ cap := by
  obtain ⟨i, his, hlocal, hP⟩ := ha1
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp his).1
  have hd : n + i ∣ L := hlocal.trans ((distanceLCM_dvd n k i his).trans hL)
  have hg0 : n + i ≠ 0 := by omega
  have hfac := (Nat.factorization_le_iff_dvd hg0 hL0).mpr hd
  have h2e : (n + i).factorization 2 < e :=
    (hfac 2).trans_lt (hpe (2, e) (by simp))
  have hcheck :=
    visit_sound _ (n + i).factorization tail (2 ^ (n + i).factorization 2) (ht _ h2e hP)
      (fun pe hp => (hfac pe.1).trans_lt (hpe pe (by simp [hp])))
  have hprod := anchor_parts L (n + i) ((2, e) :: tail) hL0 hg0 hd hnd hps
  rw [List.map_cons, List.prod_cons] at hprod
  have key : 2 ^ (n + i).factorization 2 *
      (tail.map (fun pe => pe.1 ^ (n + i).factorization pe.1)).prod = n + i := hprod
  rw [key] at hcheck
  have hgL : n + i ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hd
  have hall : ∀ j ∈ smoothIndices n k, n + j ∣ R := by
    intro j hj
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact smooth_dvd n k j R (L + w) (by omega) hR hj (by omega) hrP
  have hs : sieves.all (screen R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen_sound n k w R i p hw his hlocal (hsieves p hp).1 (hsieves p hp).2 hall
  have hs4 : sieves4.all (screen4 R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen4_sound n k w R i p hw his hlocal (hsieves4 p hp).1 (hsieves4 p hp).2 hall
  have hpass : checkAnchor R a w cap primes (n + i) = true := by
    simpa only [fastCheck, hs, hs4, Bool.not_true, Bool.false_or] using hcheck
  exact checkAnchor_sound n k (n + i) R a w cap primes ha hw hn
    (by omega) (by omega) hcomp hall hpass

private def midParts : List (ℕ × ℕ) :=
  [(13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2), (47, 2), (53, 2), (59, 2), (61, 2)]

private def p11Parts : List (ℕ × ℕ) := (11, 2) :: midParts
private def p7Parts : List (ℕ × ℕ) := (7, 3) :: p11Parts
private def leafParts : List (ℕ × ℕ) := (5, 3) :: p7Parts
private def tailParts : List (ℕ × ℕ) := (3, 4) :: leafParts
private def highParts : List (ℕ × ℕ) := (2, 7) :: tailParts


private def highPrimes : List ℕ :=
  [4159, 4231, 4297, 4391, 4463, 4523, 4649, 4751, 4813, 4889, 4957, 5051, 5119, 5237, 5303, 5449, 5639, 5827, 6781, 6899]

private def highSieves : List ℕ := [61, 59, 53, 47, 43, 41, 37]

private def highSieves4 : List ℕ := [31, 29, 23, 19, 17]

private def highModulus : ℕ :=
  2558691406368218711275156455550480833087669557151904215174536437321354467890130547660228047569503905619950380209281511249257679982510019426085792465548757253916223087167025515908222832131960502133712709113110446702550599684665977302437725045070941522164336280783716968725830400884667221118409976815437630419588088154167580318361775784157106644977142073736032100753899367658797076620414488370158898641977141171180869663605648728980343855513600000000000000000000000000000000000000

private def highTest : ℕ → Bool :=
  fastCheck highModulus 64 67 18 highPrimes highSieves highSieves4

private theorem highLCM (k : ℕ) (ha : 64 ≤ k) (hw : k ≤ 67) :
    intervalLCM k ∣ 1182266884102822267511361600 := by
  interval_cases k <;> decide +kernel

private theorem highCap (k : ℕ) (ha : 64 ≤ k) (hw : k ≤ 67) :
    18 ≤ (smallPrimes k).card := by
  interval_cases k <;> decide +kernel

private theorem highPrimePowers (k : ℕ) (ha : 64 ≤ k) (hw : k ≤ 67) :
    ∀ p ∈ smallPrimes k, p ^ Nat.log p (1182266884102822267511361600 + 67) ∣ highModulus := by
  interval_cases k <;> decide +kernel


private theorem chk_p11 (x : ℕ)
    (h0 : visit highTest midParts (x * 11 ^ 0) = true)
    (h1 : visit highTest midParts (x * 11 ^ 1) = true) :
    visit highTest p11Parts x = true := by
  unfold p11Parts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1

private theorem chk_p7 (x : ℕ)
    (h0 : visit highTest p11Parts (x * 7 ^ 0) = true)
    (h1 : visit highTest p11Parts (x * 7 ^ 1) = true)
    (h2 : visit highTest p11Parts (x * 7 ^ 2) = true) :
    visit highTest p7Parts x = true := by
  unfold p7Parts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2

private theorem chk_p5 (x : ℕ)
    (h0 : visit highTest p7Parts (x * 5 ^ 0) = true)
    (h1 : visit highTest p7Parts (x * 5 ^ 1) = true)
    (h2 : visit highTest p7Parts (x * 5 ^ 2) = true) :
    visit highTest leafParts x = true := by
  unfold leafParts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2

private theorem chk_p3 (x : ℕ)
    (h0 : visit highTest leafParts (x * 3 ^ 0) = true)
    (h1 : visit highTest leafParts (x * 3 ^ 1) = true)
    (h2 : visit highTest leafParts (x * 3 ^ 2) = true)
    (h3 : visit highTest leafParts (x * 3 ^ 3) = true) :
    visit highTest tailParts x = true := by
  unfold tailParts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem c_6_0_0_0_0 : visit highTest midParts 64 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_0_1 : visit highTest midParts 704 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_1_0 : visit highTest midParts 448 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_1_1 : visit highTest midParts 4928 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_2_0 : visit highTest midParts 3136 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_2_1 : visit highTest midParts 34496 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_0_0 : visit highTest midParts 320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_0_1 : visit highTest midParts 3520 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_1_0 : visit highTest midParts 2240 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_1_1 : visit highTest midParts 24640 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_2_0 : visit highTest midParts 15680 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_2_1 : visit highTest midParts 172480 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_0_0 : visit highTest midParts 1600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_0_1 : visit highTest midParts 17600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_1_0 : visit highTest midParts 11200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_1_1 : visit highTest midParts 123200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_2_0 : visit highTest midParts 78400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_2_1 : visit highTest midParts 862400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_0_0 : visit highTest midParts 192 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_0_1 : visit highTest midParts 2112 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_1_0 : visit highTest midParts 1344 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_1_1 : visit highTest midParts 14784 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_2_0 : visit highTest midParts 9408 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_2_1 : visit highTest midParts 103488 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_0_0 : visit highTest midParts 960 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_0_1 : visit highTest midParts 10560 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_1_0 : visit highTest midParts 6720 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_1_1 : visit highTest midParts 73920 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_2_0 : visit highTest midParts 47040 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_2_1 : visit highTest midParts 517440 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_0_0 : visit highTest midParts 4800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_0_1 : visit highTest midParts 52800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_1_0 : visit highTest midParts 33600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_1_1 : visit highTest midParts 369600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_2_0 : visit highTest midParts 235200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_2_1 : visit highTest midParts 2587200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_0_0 : visit highTest midParts 576 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_0_1 : visit highTest midParts 6336 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_1_0 : visit highTest midParts 4032 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_1_1 : visit highTest midParts 44352 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_2_0 : visit highTest midParts 28224 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_2_1 : visit highTest midParts 310464 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_0_0 : visit highTest midParts 2880 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_0_1 : visit highTest midParts 31680 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_1_0 : visit highTest midParts 20160 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_1_1 : visit highTest midParts 221760 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_2_0 : visit highTest midParts 141120 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_2_1 : visit highTest midParts 1552320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_0_0 : visit highTest midParts 14400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_0_1 : visit highTest midParts 158400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_1_0 : visit highTest midParts 100800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_1_1 : visit highTest midParts 1108800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_2_0 : visit highTest midParts 705600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_2_1 : visit highTest midParts 7761600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_0_0 : visit highTest midParts 1728 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_0_1 : visit highTest midParts 19008 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_1_0 : visit highTest midParts 12096 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_1_1 : visit highTest midParts 133056 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_2_0 : visit highTest midParts 84672 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_2_1 : visit highTest midParts 931392 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_0_0 : visit highTest midParts 8640 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_0_1 : visit highTest midParts 95040 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_1_0 : visit highTest midParts 60480 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_1_1 : visit highTest midParts 665280 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_2_0 : visit highTest midParts 423360 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_2_1 : visit highTest midParts 4656960 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_0_0 : visit highTest midParts 43200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_0_1 : visit highTest midParts 475200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_1_0 : visit highTest midParts 302400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_1_1 : visit highTest midParts 3326400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_2_0 : visit highTest midParts 2116800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_2_1 : visit highTest midParts 23284800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem top_6 : visit highTest tailParts (2 ^ 6) = true :=
  chk_p3 64
    (chk_p5 64
      (chk_p7 64 (chk_p11 64 c_6_0_0_0_0 c_6_0_0_0_1)
        (chk_p11 448 c_6_0_0_1_0 c_6_0_0_1_1)
        (chk_p11 3136 c_6_0_0_2_0 c_6_0_0_2_1))
      (chk_p7 320 (chk_p11 320 c_6_0_1_0_0 c_6_0_1_0_1)
        (chk_p11 2240 c_6_0_1_1_0 c_6_0_1_1_1)
        (chk_p11 15680 c_6_0_1_2_0 c_6_0_1_2_1))
      (chk_p7 1600 (chk_p11 1600 c_6_0_2_0_0 c_6_0_2_0_1)
        (chk_p11 11200 c_6_0_2_1_0 c_6_0_2_1_1)
        (chk_p11 78400 c_6_0_2_2_0 c_6_0_2_2_1)))
    (chk_p5 192
      (chk_p7 192 (chk_p11 192 c_6_1_0_0_0 c_6_1_0_0_1)
        (chk_p11 1344 c_6_1_0_1_0 c_6_1_0_1_1)
        (chk_p11 9408 c_6_1_0_2_0 c_6_1_0_2_1))
      (chk_p7 960 (chk_p11 960 c_6_1_1_0_0 c_6_1_1_0_1)
        (chk_p11 6720 c_6_1_1_1_0 c_6_1_1_1_1)
        (chk_p11 47040 c_6_1_1_2_0 c_6_1_1_2_1))
      (chk_p7 4800 (chk_p11 4800 c_6_1_2_0_0 c_6_1_2_0_1)
        (chk_p11 33600 c_6_1_2_1_0 c_6_1_2_1_1)
        (chk_p11 235200 c_6_1_2_2_0 c_6_1_2_2_1)))
    (chk_p5 576
      (chk_p7 576 (chk_p11 576 c_6_2_0_0_0 c_6_2_0_0_1)
        (chk_p11 4032 c_6_2_0_1_0 c_6_2_0_1_1)
        (chk_p11 28224 c_6_2_0_2_0 c_6_2_0_2_1))
      (chk_p7 2880 (chk_p11 2880 c_6_2_1_0_0 c_6_2_1_0_1)
        (chk_p11 20160 c_6_2_1_1_0 c_6_2_1_1_1)
        (chk_p11 141120 c_6_2_1_2_0 c_6_2_1_2_1))
      (chk_p7 14400 (chk_p11 14400 c_6_2_2_0_0 c_6_2_2_0_1)
        (chk_p11 100800 c_6_2_2_1_0 c_6_2_2_1_1)
        (chk_p11 705600 c_6_2_2_2_0 c_6_2_2_2_1)))
    (chk_p5 1728
      (chk_p7 1728 (chk_p11 1728 c_6_3_0_0_0 c_6_3_0_0_1)
        (chk_p11 12096 c_6_3_0_1_0 c_6_3_0_1_1)
        (chk_p11 84672 c_6_3_0_2_0 c_6_3_0_2_1))
      (chk_p7 8640 (chk_p11 8640 c_6_3_1_0_0 c_6_3_1_0_1)
        (chk_p11 60480 c_6_3_1_1_0 c_6_3_1_1_1)
        (chk_p11 423360 c_6_3_1_2_0 c_6_3_1_2_1))
      (chk_p7 43200 (chk_p11 43200 c_6_3_2_0_0 c_6_3_2_0_1)
        (chk_p11 302400 c_6_3_2_1_0 c_6_3_2_1_1)
        (chk_p11 2116800 c_6_3_2_2_0 c_6_3_2_2_1)))

private theorem highChecked : ∀ j < 7, (fun j => 6 ≤ j) j →
    visit highTest tailParts (2 ^ j) = true := by
  intro j hj hP
  have hP' : 6 ≤ j := hP
  interval_cases j <;> first | omega | exact top_6

private theorem highBound (n k : ℕ) (hn : k ^ 2 < n)
    (ha : 64 ≤ k) (hw : k ≤ 67)
    (hcomp : ∀ p ∈ highPrimes, ∀ i < k, n + i ≠ p)
    (hanchor : ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i) ∧
      (fun j => 6 ≤ j) ((n + i).factorization 2)) :
    (smoothIndices n k).card ≤ (smallPrimes k).card := by
  apply le_trans _ (highCap k ha hw)
  exact finite_case2 n k 1182266884102822267511361600 64 67 18 highModulus 7 tailParts
    highPrimes highSieves highSieves4 (fun j => 6 ≤ j) ha hw hn
    (highLCM k ha hw) (by decide +kernel) (by decide +kernel) (highPrimePowers k ha hw) hcomp
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) highChecked hanchor

end OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4

open OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4 in
theorem omaChildProof3 : OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H4 := by
  intro n k S A hc hn _hL ha hw hanchor _h0 _hlast hcard
  have hle := highBound n k hn ha hw (by
    intro p hp i hi he
    have hprime : p.Prime := by
      simp only [highPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    apply (hc i hi).2
    rw [he]
    exact hprime) hanchor
  change S.card ≤ A.card at hle
  omega

end

theorem OMA.solution : OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 :=
  OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2 _root_.omaChildProof3
