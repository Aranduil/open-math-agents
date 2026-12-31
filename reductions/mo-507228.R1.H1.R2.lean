import OMAReductions.R_mo_507228_R1
import Mathlib

-- Reduction mo-507228.R1.H1.R2 of step mo-507228.R1.H1
-- Credit: @xup5

/-!
# The tail of H1 through an additive band condition

H1 asks that every total from the threshold on is a sum of k positive integers whose least common multiple is a
product of k consecutive integers. Multipliers of the consecutive integers do this when, for each prime p, the slot
J p holding the largest power of p gets exactly the p-part of (J p)! (k-1-J p)!, and every other slot i stays
within the p-part of that factorial times p ^ (log_p (k-1) - v_p |i - J p|). The forced exponent is exact for every
starting point (vp_eq_gap, forced_exact), so these conditions do not depend on the starting point (jmap_shape_log).

For a slope S and a total n at least (k-1) S, the k-1 candidate blocks starting at n / S - c lie in one window of
length 2k-2, and the window's top slot of each prime fixes a max slot of every candidate block. H1 below is the
resulting finite condition for each k with S = 3 F, F = floor((k-1)/2)! ceil((k-1)/2)!: for every map T of primes to
window slots and every remainder m below S, some shift c works for every allowed slot choice. It contains no
consecutive integers and no least common multiples. A computer search checks it for k = 8, 9, 10. H2 is the original
statement below the cutoff (k-1) S. The proof of main applies band_tail_shift above the cutoff and H2 below it.
-/

namespace OMA.R_mo_507228_R1_H1_R2

open Finset OMA.S_mo_507228

def H1 : Prop := ∀ k : ℕ, 8 ≤ k →
  let S := 3 * (((k - 1) / 2).factorial * (k - 1 - (k - 1) / 2).factorial)
  ∀ T : ℕ → ℕ, (∀ p, T p < 2 * k - 2) → ∀ m, m < S → ∃ c, c ≤ k - 2 ∧
    ∀ J : ℕ → ℕ, (∀ p, J p < k) →
      (∀ p, p.Prime → (k - 2 - c + J p = T p ∨ (¬ (k - 2 - c ≤ T p ∧ T p < k - 2 - c + k) ∧
        ∀ i, i < k → ((T p - (k - 2 - c + i)) + ((k - 2 - c + i) - T p)).factorization p ≤
          ((T p - (k - 2 - c + J p)) + ((k - 2 - c + J p) - T p)).factorization p))) →
      ∃ cv : ℕ → ℕ, (∀ i, 0 < cv i) ∧
        (∀ p, p.Prime → (cv (J p)).factorization p =
          ((J p).factorial * (k - 1 - J p).factorial).factorization p) ∧
        (∀ p, p.Prime → ∀ i, i < k → i ≠ J p →
          (cv i).factorization p + ((J p - i) + (i - J p)).factorization p ≤
            ((J p).factorial * (k - 1 - J p).factorial).factorization p + Nat.log p (k - 1)) ∧
        ∑ i ∈ range k, cv i = S ∧ ∑ i ∈ range k, i * cv i = m + c * S

def H2 : Prop := ∀ k : ℕ, 8 ≤ k →
  let P := k.factorial.primeFactors
  let t := min (k-P.card) (k.factorial.factorization 2)
  ∀ n : ℕ, k + (∑ p ∈ P, (p ^ k.factorial.factorization p - 1)) + 2^t ≤ n →
    n < (k - 1) * (3 * (((k - 1) / 2).factorial * (k - 1 - (k - 1) / 2).factorial)) → sumWithLcm k n

/-- The product of the distances from slot `j` to the other slots `0, ..., k-1`. -/
lemma gap_prod (j k : ℕ) (hj : j < k) :
    ∏ i ∈ (range k).erase j, ((j - i) + (i - j)) = j.factorial * (k-1-j).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hj
  induction m with
  | zero =>
    have hs : (range (j+0+1)).erase j = range j := by
      rw [show j+0+1 = j+1 by omega, range_add_one, erase_insert (by simp)]
    rw [hs, show j+0+1-1-j = 0 by omega, Nat.factorial_zero, mul_one]
    have h : ∏ i ∈ range j, (j - 1 - i + 1) = ∏ i ∈ range j, (i + 1) :=
      Finset.prod_range_reflect (fun x => x + 1) j
    rw [← Finset.prod_range_add_one_eq_factorial, ← h]
    apply Finset.prod_congr rfl
    intro i hi
    have := mem_range.1 hi
    omega
  | succ m ih =>
    have hs : (range (j+(m+1)+1)).erase j = insert (j+m+1) ((range (j+m+1)).erase j) := by
      rw [show j+(m+1)+1 = (j+m+1)+1 by omega, range_add_one, erase_insert_of_ne (by omega)]
    have hn : j+m+1 ∉ (range (j+m+1)).erase j := by simp
    rw [hs, prod_insert hn, ih (by omega)]
    rw [show j+(m+1)+1-1-j = (j+m+1-1-j) + 1 by omega, Nat.factorial_succ]
    rw [show j - (j+m+1) + (j+m+1-j) = j+m+1-1-j+1 by omega]
    ring

/-- A common prime power of two slots divides their distance. -/
lemma pow_vp_dvd_gap (p r i j : ℕ) (hi : (r+i).factorization p ≤ (r+j).factorization p) :
    p ^ (r+i).factorization p ∣ (j - i) + (i - j) := by
  have h1 : p ^ (r+i).factorization p ∣ r + i := Nat.ordProj_dvd _ _
  have h2 : p ^ (r+i).factorization p ∣ r + j := (Nat.pow_dvd_pow p hi).trans (Nat.ordProj_dvd _ _)
  have h3 := Nat.dvd_sub h2 h1
  have h4 := Nat.dvd_sub h1 h2
  have e3 : r + j - (r + i) = j - i := by omega
  have e4 : r + i - (r + j) = i - j := by omega
  rw [e3] at h3
  rw [e4] at h4
  exact dvd_add h3 h4

/-- Any `m` consecutive integers starting at `r` contain a multiple of `m`. -/
lemma block_mult (m r : ℕ) (hm : 0 < m) : ∃ l, l < m ∧ m ∣ r + l := by
  have e := Nat.div_add_mod' (r + m - 1) m
  have hlt := Nat.mod_lt (r + m - 1) hm
  generalize hq : (r + m - 1) / m = q at e
  generalize hs : (r + m - 1) % m = s at e hlt
  refine ⟨q * m - r, ?_, ?_⟩
  · generalize hX : q * m = X at e ⊢
    omega
  · have h3 : r + (q * m - r) = q * m := by
      generalize hX : q * m = X at e ⊢
      omega
    rw [h3]
    exact dvd_mul_left m q

/-- The slot with the largest power of `p` has at least the `p`-power of every gap `d < k`. -/
lemma top_ge (p r k J d : ℕ) (hp : p.Prime) (hr : 0 < r) (hd : 0 < d) (hdk : d < k)
    (hmax : ∀ l, l < k → (r+l).factorization p ≤ (r+J).factorization p) :
    d.factorization p ≤ (r+J).factorization p := by
  obtain ⟨l, hl, hdl⟩ := block_mult (p ^ d.factorization p) r (pow_pos hp.pos _)
  have hle : p ^ d.factorization p ≤ d := Nat.le_of_dvd hd (Nat.ordProj_dvd d p)
  have h1 : d.factorization p ≤ (r + l).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hdl
  exact h1.trans (hmax l (by omega))

/-- Exact valuation: if slot `J` has the largest power of `p` in `r, ..., r+k-1`, then every
other slot `i` has exactly the `p`-power of its distance `|i - J|`. -/
lemma vp_eq_gap (p r k i J : ℕ) (hp : p.Prime) (hr : 0 < r) (hi : i < k) (hJ : J < k)
    (hiJ : i ≠ J) (hmax : ∀ l, l < k → (r+l).factorization p ≤ (r+J).factorization p) :
    (r+i).factorization p = ((J - i) + (i - J)).factorization p := by
  have hd0 : (J - i) + (i - J) ≠ 0 := by omega
  apply le_antisymm
  · exact (hp.pow_dvd_iff_le_factorization hd0).mp (pow_vp_dvd_gap p r i J (hmax i hi))
  · have hdJ := top_ge p r k J ((J - i) + (i - J)) hp hr (by omega) (by omega) hmax
    have hpJ : p ^ ((J - i) + (i - J)).factorization p ∣ r + J :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr hdJ
    have hpd : p ^ ((J - i) + (i - J)).factorization p ∣ (J - i) + (i - J) :=
      Nat.ordProj_dvd _ _
    have hpi : p ^ ((J - i) + (i - J)).factorization p ∣ r + i := by
      rcases lt_or_gt_of_ne hiJ with h | h
      · have h3 := Nat.dvd_sub hpJ hpd
        have e3 : r + J - ((J - i) + (i - J)) = r + i := by omega
        rwa [e3] at h3
      · have h3 := dvd_add hpJ hpd
        have e3 : r + J + ((J - i) + (i - J)) = r + i := by omega
        rwa [e3] at h3
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hpi

/-- The forced multiplier is exact: the `p`-part of the product of the other slots is the
`p`-part of `J! (k-1-J)!`, for every starting point `r`. -/
lemma forced_exact (k r p J : ℕ) (hp : p.Prime) (hr : 0 < r) (hJ : J < k)
    (hmax : ∀ l, l < k → (r+l).factorization p ≤ (r+J).factorization p) :
    (∏ i ∈ (range k).erase J, (r+i)).factorization p =
      (J.factorial * (k-1-J).factorial).factorization p := by
  have h0 : ∀ i ∈ (range k).erase J, (J - i) + (i - J) ≠ 0 := fun i hi => by
    have := ne_of_mem_erase hi
    omega
  have hA : (∏ i ∈ (range k).erase J, (r+i)).factorization =
      ∑ i ∈ (range k).erase J, (r+i).factorization :=
    Nat.factorization_prod (fun i _ => by omega)
  have hB : (∏ i ∈ (range k).erase J, ((J - i) + (i - J))).factorization =
      ∑ i ∈ (range k).erase J, ((J - i) + (i - J)).factorization :=
    Nat.factorization_prod h0
  rw [← gap_prod J k hJ, hA, hB, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  exact vp_eq_gap p r k i J hp hr (mem_range.1 (mem_of_mem_erase hi)) hJ
    (ne_of_mem_erase hi) hmax

/-- Shape theorem in terms of the max-slot map `J` (prime ↦ slot with the largest power).
Multipliers `c` work as soon as, for every prime `p`, the slot `J p` carries exactly the
`p`-part of `(J p)! (k-1-J p)!`, and every other slot stays inside the product. -/
theorem jmap_shape (k r : ℕ) (hk : 0 < k) (hr : 0 < r) (J : ℕ → ℕ) (hJk : ∀ p, J p < k)
    (hJmax : ∀ p l, l < k → (r+l).factorization p ≤ (r + J p).factorization p)
    (c : ℕ → ℕ) (cpos : ∀ i, 0 < c i)
    (hforced : ∀ p, p.Prime → (c (J p)).factorization p =
      ((J p).factorial * (k-1-J p).factorial).factorization p)
    (hroom : ∀ p, p.Prime → ∀ i, i < k → i ≠ J p →
      (c i).factorization p + ((J p - i) + (i - J p)).factorization p ≤
        ((J p).factorial * (k-1-J p).factorial).factorization p + (r + J p).factorization p) :
    sumWithLcm k (∑ i ∈ range k, c i * (r + i)) := by
  classical
  set P := ∏ i ∈ range k, (r + i) with hP
  have Ppos : 0 < P := Finset.prod_pos (fun i _ => by omega)
  have hvP : ∀ p, p.Prime → P.factorization p =
      ((J p).factorial * (k-1-J p).factorial).factorization p + (r + J p).factorization p := by
    intro p hp
    have hsplit : P = (r + J p) * ∏ i ∈ (range k).erase (J p), (r + i) :=
      (Finset.mul_prod_erase (range k) (fun i => r + i) (mem_range.2 (hJk p))).symm
    rw [hsplit, Nat.factorization_mul (by omega) (Finset.prod_pos (fun i _ => by omega)).ne',
      Finsupp.add_apply, forced_exact k r p (J p) hp hr (hJk p) (hJmax p), add_comm]
  have xdvd : ∀ i, i < k → c i * (r + i) ∣ P := by
    intro i hi
    apply (Nat.factorization_le_iff_dvd (Nat.mul_pos (cpos i) (by omega)).ne' Ppos.ne').mp
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul (cpos i).ne' (by omega), Finsupp.add_apply, hvP p hp]
      by_cases hiJ : i = J p
      · subst hiJ
        have := hforced p hp
        omega
      · rw [vp_eq_gap p r k i (J p) hp hr hi (hJk p) hiJ (hJmax p)]
        exact hroom p hp i hi hiJ
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  refine ⟨r, hr, fun i => c i.val * (r + i.val), fun i => Nat.mul_pos (cpos _) (by omega), ?_, ?_⟩
  · exact Fin.sum_univ_eq_sum_range (fun i => c i * (r + i)) k
  · have hnz : univ.lcm (fun i : Fin k => c i.val * (r + i.val)) ≠ 0 :=
      Finset.lcm_ne_zero_iff.mpr (fun i _ => (Nat.mul_pos (cpos _) (by omega)).ne')
    rw [Fin.prod_univ_eq_prod_range (fun i => r + i), ← hP]
    apply Nat.dvd_antisymm (Finset.lcm_dvd (fun i _ => xdvd i.val i.isLt))
    apply (Nat.factorization_le_iff_dvd Ppos.ne' hnz).mp
    intro q
    by_cases hq : q.Prime
    · apply (hq.pow_dvd_iff_le_factorization hnz).mp
      let j : Fin k := ⟨J q, hJk q⟩
      have hxj : q ^ P.factorization q ∣ c j.val * (r + j.val) := by
        apply (hq.pow_dvd_iff_le_factorization (Nat.mul_pos (cpos _) (by omega)).ne').mpr
        rw [Nat.factorization_mul (cpos _).ne' (by omega), Finsupp.add_apply, hvP q hq]
        show _ ≤ (c (J q)).factorization q + (r + J q).factorization q
        have := hforced q hq
        omega
      exact hxj.trans (Finset.dvd_lcm (mem_univ j))
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

/-- The `r`-free full room: on a non-max slot `i`, the `p`-power of `c i` may go up to the
`p`-part of `(J p)! (k-1-J p)!` times `p ^ (log_p (k-1) - v_p |i - J p|)`. -/
theorem jmap_shape_log (k r : ℕ) (hk : 2 ≤ k) (hr : 0 < r) (J : ℕ → ℕ)
    (hJk : ∀ p, J p < k)
    (hJmax : ∀ p l, l < k → (r+l).factorization p ≤ (r + J p).factorization p)
    (c : ℕ → ℕ) (cpos : ∀ i, 0 < c i)
    (hforced : ∀ p, p.Prime → (c (J p)).factorization p =
      ((J p).factorial * (k-1-J p).factorial).factorization p)
    (hroom : ∀ p, p.Prime → ∀ i, i < k → i ≠ J p →
      (c i).factorization p + ((J p - i) + (i - J p)).factorization p ≤
        ((J p).factorial * (k-1-J p).factorial).factorization p + Nat.log p (k-1)) :
    sumWithLcm k (∑ i ∈ range k, c i * (r + i)) := by
  apply jmap_shape k r (by omega) hr J hJk hJmax c cpos hforced
  intro p hp i hi hiJ
  have h1 := hroom p hp i hi hiJ
  have hle : p ^ Nat.log p (k-1) ≤ k - 1 := Nat.pow_log_le_self p (by omega)
  have hpos : 0 < p ^ Nat.log p (k-1) := pow_pos hp.pos _
  have hv : (p ^ Nat.log p (k-1)).factorization p = Nat.log p (k-1) := by
    rw [hp.factorization_pow]
    simp
  have h2 := top_ge p r k (J p) (p ^ Nat.log p (k-1)) hp hr hpos (by omega) (hJmax p)
  rw [hv] at h2
  omega

lemma exists_max_slot (k r p : ℕ) (hk : 0 < k) :
    ∃ j, j < k ∧ ∀ i, i < k → (r+i).factorization p ≤ (r+j).factorization p := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (range k) (fun i => (r+i).factorization p)
    ⟨0, mem_range.2 hk⟩
  exact ⟨j, mem_range.1 hj, fun i hi => hmax i (mem_range.2 hi)⟩

/-- Shift-band criterion with an `r`-free hypothesis over window maps `T`. For `n ≥ (k-1) S`
the candidate blocks `r = n/S - c` (`c ≤ k-2`) lie in one window of length `2k-2`; its top
slots `T p` determine a max slot of each candidate block. If for every window map and every
`m < S` some shift `c` works for every slot choice allowed by the slot condition, every `n ≥ (k-1) S`
is a sum of `k` positive integers whose lcm is a product of `k` consecutive integers. -/
theorem band_tail_shift (k S : ℕ) (hk : 2 ≤ k) (hS : 0 < S)
    (hyp : ∀ T : ℕ → ℕ, (∀ p, T p < 2 * k - 2) → ∀ m, m < S → ∃ c, c ≤ k - 2 ∧
      ∀ J : ℕ → ℕ, (∀ p, J p < k) → (∀ p, p.Prime → (k - 2 - c + J p = T p ∨ (¬ (k - 2 - c ≤ T p ∧ T p < k - 2 - c + k) ∧
        ∀ i, i < k → ((T p - (k - 2 - c + i)) + ((k - 2 - c + i) - T p)).factorization p ≤
          ((T p - (k - 2 - c + J p)) + ((k - 2 - c + J p) - T p)).factorization p))) →
      ∃ cv : ℕ → ℕ, (∀ i, 0 < cv i) ∧
        (∀ p, p.Prime → (cv (J p)).factorization p =
          ((J p).factorial * (k-1-J p).factorial).factorization p) ∧
        (∀ p, p.Prime → ∀ i, i < k → i ≠ J p →
          (cv i).factorization p + ((J p - i) + (i - J p)).factorization p ≤
            ((J p).factorial * (k-1-J p).factorial).factorization p + Nat.log p (k-1)) ∧
        ∑ i ∈ range k, cv i = S ∧ ∑ i ∈ range k, i * cv i = m + c * S) :
    ∀ n, (k - 1) * S ≤ n → sumWithLcm k n := by
  classical
  intro n hn
  have hdiv := Nat.div_add_mod n S
  have hmod := Nat.mod_lt n hS
  have hq : k - 1 ≤ n / S := (Nat.le_div_iff_mul_le hS).mpr hn
  generalize hQ : n / S = q at hdiv hq
  generalize hM : n % S = m at hdiv hmod
  have hw0pos : 0 < q - (k - 2) := by omega
  choose T hTk hTmax using fun p => exists_max_slot (2 * k - 2) (q - (k - 2)) p (by omega)
  obtain ⟨c, hc, hcJ⟩ := hyp T hTk m hmod
  have hr : 0 < q - c := by omega
  choose B hBk hBmax using fun p => exists_max_slot k (q - c) p (by omega)
  let J : ℕ → ℕ := fun p => if k - 2 - c ≤ T p ∧ T p < k - 2 - c + k then T p - (k - 2 - c) else B p
  have hJk : ∀ p, J p < k := by
    intro p
    by_cases h : k - 2 - c ≤ T p ∧ T p < k - 2 - c + k
    · simp only [J, if_pos h]
      omega
    · simp only [J, if_neg h]
      exact hBk p
  have hJmax : ∀ p l, l < k → (q - c + l).factorization p ≤ (q - c + J p).factorization p := by
    intro p l hl
    by_cases h : k - 2 - c ≤ T p ∧ T p < k - 2 - c + k
    · simp only [J, if_pos h]
      have e1 : q - c + l = q - (k - 2) + (k - 2 - c + l) := by omega
      have e2 : q - c + (T p - (k - 2 - c)) = q - (k - 2) + T p := by omega
      rw [e1, e2]
      exact hTmax p (k - 2 - c + l) (by omega)
    · simp only [J, if_neg h]
      exact hBmax p l hl
  have hOK : ∀ p, p.Prime → (k - 2 - c + J p = T p ∨ (¬ (k - 2 - c ≤ T p ∧ T p < k - 2 - c + k) ∧
        ∀ i, i < k → ((T p - (k - 2 - c + i)) + ((k - 2 - c + i) - T p)).factorization p ≤
          ((T p - (k - 2 - c + J p)) + ((k - 2 - c + J p) - T p)).factorization p)) := by
    intro p hp
    by_cases h : k - 2 - c ≤ T p ∧ T p < k - 2 - c + k
    · left
      simp only [J, if_pos h]
      omega
    · right
      refine ⟨h, fun i hi => ?_⟩
      simp only [J, if_neg h]
      have hne : ∀ j, j < k → k - 2 - c + j ≠ T p := fun j hj heq => h ⟨by omega, by omega⟩
      have hwin : ∀ j, j < k → (q - (k - 2) + (k - 2 - c + j)).factorization p =
          ((T p - (k - 2 - c + j)) + ((k - 2 - c + j) - T p)).factorization p := fun j hj =>
        vp_eq_gap p (q - (k - 2)) (2 * k - 2) (k - 2 - c + j) (T p) hp hw0pos (by omega) (hTk p)
          (hne j hj) (hTmax p)
      rw [← hwin i hi, ← hwin (B p) (hBk p)]
      have e1 : q - (k - 2) + (k - 2 - c + i) = q - c + i := by omega
      have e2 : q - (k - 2) + (k - 2 - c + B p) = q - c + B p := by omega
      rw [e1, e2]
      exact hBmax p i hi
  obtain ⟨cv, cpos, hf, hroom, hsum, hwsum⟩ := hcJ J hJk hOK
  have key := jmap_shape_log k (q - c) hk hr J hJk hJmax cv cpos hf hroom
  have hsplit : ∑ i ∈ range k, cv i * (q - c + i) =
      (q - c) * ∑ i ∈ range k, cv i + ∑ i ∈ range k, i * cv i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have e1 : (q - c) * S + c * S = q * S := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have e2 : q * S = S * q := Nat.mul_comm _ _
  have heq : ∑ i ∈ range k, cv i * (q - c + i) = n := by
    rw [hsplit, hsum, hwsum]
    generalize (q - c) * S = A at e1 ⊢
    generalize c * S = C at e1 ⊢
    generalize q * S = B0 at e1 e2
    generalize S * q = D at e2 hdiv
    omega
  rw [heq] at key
  exact key

theorem main : H1 → H2 → OMA.R_mo_507228_R1.H1 := by
  intro h1 h2 k hk
  dsimp only
  intro n hn
  have hSpos : 0 < 3 * (((k - 1) / 2).factorial * (k - 1 - (k - 1) / 2).factorial) :=
    Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  by_cases hbig : (k - 1) * (3 * (((k - 1) / 2).factorial * (k - 1 - (k - 1) / 2).factorial)) ≤ n
  · exact band_tail_shift k (3 * (((k - 1) / 2).factorial * (k - 1 - (k - 1) / 2).factorial)) (by omega) hSpos (h1 k hk) n hbig
  · exact h2 k hk n hn (Nat.lt_of_not_le hbig)

end OMA.R_mo_507228_R1_H1_R2
