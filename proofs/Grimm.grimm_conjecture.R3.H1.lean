import OMAReductions.R_Grimm_grimm_conjecture_R3

-- Credit: @GusEllerm

/-!
# Proof of `Grimm.grimm_conjecture.R3.H1`

We prove the smooth Hall condition for blocks of `4 ≤ k ≤ 10` consecutive composite integers:
for any `n ≥ 1`, `4 ≤ k ≤ 10`, with all `n + i` (`i : Fin k`) composite, and any subset
`S ⊆ Fin k` of `(k - 1)`-smooth indices, `S.card ≤ (S.biUnion (fun i => (n + i).primeFactors)).card`.

Proof (Grimm 1969 max-valuation pigeonhole + finite divisor check):
1. If `P := S.biUnion (fun i => (n + i).primeFactors)` has `P.card < S.card`, pick for each
   `p ∈ P` an element `f p ∈ S` maximizing `(n + i).factorization p`. Since `|P.image f| ≤ |P| < |S|`,
   there exists `j ∈ S \ P.image f`.
2. For every prime `p ∣ (n + j)`, `p < k ≤ 10` (so `p ∈ {2, 3, 5, 7}`), and `p^(v_p(n + j))`
   divides both `n + j` and `n + f p`, hence divides `|j - f p| ≤ k - 1 ≤ 9`.
   Therefore `v_2(n+j) ≤ 3`, `v_3(n+j) ≤ 2`, `v_5(n+j) ≤ 1`, `v_7(n+j) ≤ 1`, so `n + j ∣ 2520`.
3. Thus `n = d - j` for one of the 48 divisors `d ∣ 2520` and `j < k ≤ 10`. All such triples
   `(d, j, k)` are verified directly by `decide`.
-/

namespace GrimmR3H1

open Finset
open OMA.R_Grimm_grimm_conjecture_R3

private def divs2520 : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18, 20, 21, 24, 28, 30, 35, 36, 40,
   42, 45, 56, 60, 63, 70, 72, 84, 90, 105, 120, 126, 140, 168, 180, 210, 252, 280,
   315, 360, 420, 504, 630, 840, 1260, 2520]

private lemma mem_divs2520 {d : ℕ} (hd : d ∣ 2520) : d ∈ divs2520 := by
  obtain ⟨q, hq⟩ := hd
  have hcheck : ∀ x : Fin 51, 0 < x.1 → x.1 ∣ 2520 → x.1 ∈ divs2520 ∧ (2520 / x.1) ∈ divs2520 := by
    decide
  by_cases h50 : d ≤ 50
  · exact (hcheck ⟨d, by omega⟩ (by nlinarith) ⟨q, hq⟩).1
  · have hq50 : q ≤ 50 := by nlinarith
    have hqpos : 0 < q := by nlinarith
    have hdiv : 2520 / q = d := by
      rw [hq, Nat.mul_div_cancel d hqpos]
    rw [← hdiv]
    exact (hcheck ⟨q, by omega⟩ hqpos ⟨d, by linarith⟩).2

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def isPrimeFast (x : ℕ) : Bool :=
  decide (2 ≤ x) && smallPrimes.all (fun p => decide (x = p ∨ x % p ≠ 0))

private lemma prime_of_isPrimeFast {x : ℕ} (hx : x < 2809) (h : isPrimeFast x = true) :
    x.Prime := by
  unfold isPrimeFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hmf_prime : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_sq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt : x.minFac < 53 := by nlinarith
  have hmf_mem : x.minFac ∈ smallPrimes := by
    have hcheck : ∀ p : Fin 53, p.1.Prime → p.1 ∈ smallPrimes := by decide
    exact hcheck ⟨x.minFac, hmf_lt⟩ hmf_prime
  have hcond := hall x.minFac hmf_mem
  have hdvd : x.minFac ∣ x := Nat.minFac_dvd x
  rcases hcond with heq | hne
  · rw [← heq] at hmf_prime
    exact hnp hmf_prime
  · exact hne (Nat.mod_eq_zero_of_dvd hdvd)

private lemma not_composite_of_prime {x : ℕ} (hp : x.Prime) : ¬ x.Composite := by
  intro hc
  have h1 := hc.2
  exact h1 hp

private def hasNonComposite (n k : ℕ) : Bool :=
  (List.range k).any (fun i => decide (n + i ≤ 1) || isPrimeFast (n + i))

private lemma not_all_composite_of_hasNonComposite {n k : ℕ} (hbound : n + k ≤ 2809)
    (h : hasNonComposite n k = true) : ¬ (∀ i : Fin k, (n + i).Composite) := by
  intro hall
  unfold hasNonComposite at h
  simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨i, hi, hbad⟩ := h
  have hci : (n + i).Composite := hall ⟨i, hi⟩
  rcases hbad with hle1 | hpf
  · have hge4 := OMA.R_Grimm_grimm_conjecture_R3.composite_ge_four hci
    omega
  · exact not_composite_of_prime (prime_of_isPrimeFast (by omega) hpf) hci

private def strip (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % p = 0 then strip p fuel (x / p) else x

private lemma strip_dvd (p fuel x : ℕ) : strip p fuel x ∣ x := by
  induction fuel generalizing x with
  | zero => exact dvd_refl x
  | succ fuel ih =>
    unfold strip
    split_ifs with h
    · exact dvd_trans (ih (x / p)) (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h))
    · exact dvd_refl x

private lemma strip_pos (p fuel x : ℕ) (hx : 0 < x) (hp : 0 < p) : 0 < strip p fuel x := by
  induction fuel generalizing x with
  | zero => exact hx
  | succ fuel ih =>
    unfold strip
    split_ifs with h
    · have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero h
      have hle : p ≤ x := Nat.le_of_dvd hx hdvd
      exact ih (x / p) (Nat.div_pos hle hp)
    · exact hx

private lemma strip_not_dvd_of_lt {p fuel x : ℕ} (hp : 2 ≤ p) (hx : 0 < x)
    (hf : x < p ^ fuel) : ¬ (p ∣ strip p fuel x) := by
  induction fuel generalizing x with
  | zero =>
    simp at hf
    omega
  | succ fuel ih =>
    unfold strip
    split_ifs with h
    · have hpx : p ∣ x := Nat.dvd_of_mod_eq_zero h
      have hdiv_pos : 0 < x / p := Nat.div_pos (Nat.le_of_dvd hx hpx) (by omega)
      have hdiv_lt : x / p < p ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
        exact hf
      exact ih hdiv_pos hdiv_lt
    · intro hpx
      exact h (Nat.mod_eq_zero_of_dvd hpx)

private def isSmoothMask (mask x : ℕ) : Bool :=
  let x1 := if mask % 2 = 1 then strip 2 12 x else x
  let x2 := if (mask / 2) % 2 = 1 then strip 3 8 x1 else x1
  let x3 := if (mask / 4) % 2 = 1 then strip 5 5 x2 else x2
  let x4 := if (mask / 8) % 2 = 1 then strip 7 5 x3 else x3
  decide (x4 = 1)

private def popcount4 (mask : ℕ) : ℕ :=
  (mask % 2) + ((mask / 2) % 2) + ((mask / 4) % 2) + ((mask / 8) % 2)

private lemma isSmoothMask_of_primeFactors {mask x : ℕ} (hx : 0 < x) (hxb : x < 2809)
    (hpf : ∀ p ∈ x.primeFactors,
      (p = 2 ∧ mask % 2 = 1) ∨ (p = 3 ∧ (mask / 2) % 2 = 1) ∨
      (p = 5 ∧ (mask / 4) % 2 = 1) ∨ (p = 7 ∧ (mask / 8) % 2 = 1)) :
    isSmoothMask mask x = true := by
  unfold isSmoothMask
  simp only [decide_eq_true_eq]
  set x1 := if mask % 2 = 1 then strip 2 12 x else x
  set x2 := if (mask / 2) % 2 = 1 then strip 3 8 x1 else x1
  set x3 := if (mask / 4) % 2 = 1 then strip 5 5 x2 else x2
  set x4 := if (mask / 8) % 2 = 1 then strip 7 5 x3 else x3
  have hx1_dvd : x1 ∣ x := by dsimp [x1]; split_ifs <;> [exact strip_dvd _ _ _; exact dvd_refl _]
  have hx2_dvd : x2 ∣ x1 := by dsimp [x2]; split_ifs <;> [exact strip_dvd _ _ _; exact dvd_refl _]
  have hx3_dvd : x3 ∣ x2 := by dsimp [x3]; split_ifs <;> [exact strip_dvd _ _ _; exact dvd_refl _]
  have hx4_dvd : x4 ∣ x3 := by dsimp [x4]; split_ifs <;> [exact strip_dvd _ _ _; exact dvd_refl _]
  have hx1_pos : 0 < x1 := by dsimp [x1]; split_ifs <;> [exact strip_pos _ _ _ hx (by decide); exact hx]
  have hx2_pos : 0 < x2 := by dsimp [x2]; split_ifs <;> [exact strip_pos _ _ _ hx1_pos (by decide); exact hx1_pos]
  have hx3_pos : 0 < x3 := by dsimp [x3]; split_ifs <;> [exact strip_pos _ _ _ hx2_pos (by decide); exact hx2_pos]
  have hx4_pos : 0 < x4 := by dsimp [x4]; split_ifs <;> [exact strip_pos _ _ _ hx3_pos (by decide); exact hx3_pos]
  have hx1_le : x1 ≤ x := Nat.le_of_dvd hx hx1_dvd
  have hx2_le : x2 ≤ x1 := Nat.le_of_dvd hx1_pos hx2_dvd
  have hx3_le : x3 ≤ x2 := Nat.le_of_dvd hx2_pos hx3_dvd
  have hx4_le : x4 ≤ x3 := Nat.le_of_dvd hx3_pos hx4_dvd
  have hx4_dvd_x : x4 ∣ x := dvd_trans hx4_dvd (dvd_trans hx3_dvd (dvd_trans hx2_dvd hx1_dvd))
  by_contra hne1
  have hp : x4.minFac.Prime := Nat.minFac_prime hne1
  have hpdvd4 : x4.minFac ∣ x4 := Nat.minFac_dvd x4
  have hmem : x4.minFac ∈ x.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpdvd4 hx4_dvd_x, by omega⟩
  rcases hpf x4.minFac hmem with ⟨hp2, hm⟩ | ⟨hp3, hm⟩ | ⟨hp5, hm⟩ | ⟨hp7, hm⟩
  · have hnd : ¬ (2 ∣ x1) := by
      dsimp [x1]; rw [if_pos hm]
      exact strip_not_dvd_of_lt (by decide) hx (by omega)
    exact hnd (hp2 ▸ dvd_trans hpdvd4 (dvd_trans hx4_dvd (dvd_trans hx3_dvd hx2_dvd)))
  · have hnd : ¬ (3 ∣ x2) := by
      dsimp [x2]; rw [if_pos hm]
      exact strip_not_dvd_of_lt (by decide) hx1_pos (by omega)
    exact hnd (hp3 ▸ dvd_trans hpdvd4 (dvd_trans hx4_dvd hx3_dvd))
  · have hnd : ¬ (5 ∣ x3) := by
      dsimp [x3]; rw [if_pos hm]
      exact strip_not_dvd_of_lt (by decide) hx2_pos (by omega)
    exact hnd (hp5 ▸ dvd_trans hpdvd4 hx4_dvd)
  · have hnd : ¬ (7 ∣ x4) := by
      dsimp [x4]; rw [if_pos hm]
      exact strip_not_dvd_of_lt (by decide) hx3_pos (by omega)
    exact hnd (hp7 ▸ hpdvd4)

private def checkMask (n k mask : ℕ) : Bool :=
  decide (((List.range k).filter (fun i => isSmoothMask mask (n + i))).length ≤ popcount4 mask)

private def checkTriple (d j k : ℕ) : Bool :=
  let n := d - j
  hasNonComposite n k || (List.range 16).all (fun mask => checkMask n k mask)

private lemma finite_check :
    divs2520.all (fun d =>
      (List.range 10).all (fun j =>
        (List.range 11).all (fun k =>
          if 4 ≤ k ∧ j < k ∧ j < d then checkTriple d j k else true))) = true := by
  decide

private lemma prime_lt_10_mem {p : ℕ} (hp : p.Prime) (hlt : p < 10) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have hcheck : ∀ q : Fin 10, q.1.Prime → q.1 = 2 ∨ q.1 = 3 ∨ q.1 = 5 ∨ q.1 = 7 := by decide
  exact hcheck ⟨p, hlt⟩ hp

theorem main_h1 : H1 := by
  classical
  intro n k hn hk4 hk10 hcomp S hsmooth
  by_contra hlt
  push Not at hlt
  set P := S.biUnion (fun i : Fin k => (n + i).primeFactors)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  -- For each p ∈ P, choose f p ∈ S maximizing (n + i).factorization p
  have hex : ∀ p : ℕ, ∃ i ∈ S, ∀ i' ∈ S, (n + i').factorization p ≤ (n + i).factorization p := by
    intro p
    obtain ⟨i, hiS, hmax⟩ := Finset.exists_max_image S (fun i : Fin k => (n + i).factorization p) hSne
    exact ⟨i, hiS, hmax⟩
  choose f hfS hfmax using hex
  let T : Finset (Fin k) := P.image f
  have hTsub : T ⊆ S := by
    intro i hi
    obtain ⟨p, _, rfl⟩ := mem_image.mp hi
    exact hfS p
  have hTcard : T.card < S.card := lt_of_le_of_lt Finset.card_image_le hlt
  have hdiff_ne : (S \ T).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub]
    omega
  obtain ⟨j, hjST⟩ := hdiff_ne
  obtain ⟨hjS, hjT⟩ := mem_sdiff.mp hjST
  -- Show (n + j) ∣ 2520 by bounding each prime-power factorization
  have hdvd2520 : n + j.1 ∣ 2520 := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (by decide)]
    intro p
    by_cases hp : p ∈ (n + j.1).primeFactors
    · have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hp_lt : p < k := hsmooth j hjS p hp
      have hpP : p ∈ P := mem_biUnion.mpr ⟨j, hjS, hp⟩
      let i := f p
      have hiS : i ∈ S := hfS p
      have hiT : i ∈ T := mem_image.mpr ⟨p, hpP, rfl⟩
      have hij : i ≠ j := fun h => hjT (h ▸ hiT)
      have hvle : (n + j.1).factorization p ≤ (n + i.1).factorization p := hfmax p j hjS
      set e := (n + j.1).factorization p
      have hpe_j : p ^ e ∣ n + j.1 := Nat.ordProj_dvd (n + j.1) p
      have hpe_i : p ^ e ∣ n + i.1 :=
        dvd_trans (Nat.pow_dvd_pow p hvle) (Nat.ordProj_dvd (n + i.1) p)
      have hpe_le9 : p ^ e ≤ 9 := by
        have hij_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hij_val with hlt_ij | hgt_ij
        · have hsub : p ^ e ∣ (n + j.1) - (n + i.1) := Nat.dvd_sub hpe_j hpe_i
          have hpos : 0 < (n + j.1) - (n + i.1) := by omega
          have hle := Nat.le_of_dvd hpos hsub
          have := j.2
          omega
        · have hsub : p ^ e ∣ (n + i.1) - (n + j.1) := Nat.dvd_sub hpe_i hpe_j
          have hpos : 0 < (n + i.1) - (n + j.1) := by omega
          have hle := Nat.le_of_dvd hpos hsub
          have := i.2
          omega
      rcases prime_lt_10_mem hp_prime (by omega) with rfl | rfl | rfl | rfl
      · have he3 : e ≤ 3 := by
          by_contra hgt
          have : 2 ^ 4 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have h2520 : (2520 : ℕ).factorization 2 = 3 := by
          rw [show (2520 : ℕ) = 2 ^ 3 * 315 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 315)]
        omega
      · have he2 : e ≤ 2 := by
          by_contra hgt
          have : 3 ^ 3 ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have h2520 : (2520 : ℕ).factorization 3 = 2 := by
          rw [show (2520 : ℕ) = 3 ^ 2 * 280 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 280)]
        omega
      · have he1 : e ≤ 1 := by
          by_contra hgt
          have : 5 ^ 2 ≤ 5 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have h2520 : (2520 : ℕ).factorization 5 = 1 := by
          rw [show (2520 : ℕ) = 5 ^ 1 * 504 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_pow (by decide : Nat.Prime 5), Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 504)]
        omega
      · have he1 : e ≤ 1 := by
          by_contra hgt
          have : 7 ^ 2 ≤ 7 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have h2520 : (2520 : ℕ).factorization 7 = 1 := by
          rw [show (2520 : ℕ) = 7 ^ 1 * 360 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_pow (by decide : Nat.Prime 7), Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 360)]
        omega
    · have h0 : (n + j.1).factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff]
        simpa [Nat.support_factorization] using hp
      omega
  -- Apply finite_check at d = n + j.1, j = j.1, k = k
  set d := n + j.1
  have hd_mem : d ∈ divs2520 := mem_divs2520 hdvd2520
  have hd_le : d ≤ 2520 := Nat.le_of_dvd (by decide) hdvd2520
  have hcheck := finite_check
  simp only [List.all_eq_true, List.mem_range] at hcheck
  have htr : checkTriple d j.1 k = true := by
    have h1 := hcheck d hd_mem j.1 (by omega) k (by omega)
    rw [if_pos ⟨hk4, j.2, by omega⟩] at h1
    exact h1
  unfold checkTriple at htr
  have hdn : d - j.1 = n := by omega
  rw [hdn, Bool.or_eq_true, List.all_eq_true] at htr
  rcases htr with hnc | hmasks
  · exact not_all_composite_of_hasNonComposite (by omega) hnc hcomp
  · -- Construct mask for P ⊆ {2, 3, 5, 7}
    let b2 := if 2 ∈ P then 1 else 0
    let b3 := if 3 ∈ P then 1 else 0
    let b5 := if 5 ∈ P then 1 else 0
    let b7 := if 7 ∈ P then 1 else 0
    let mask := b2 + 2 * b3 + 4 * b5 + 8 * b7
    have hmask_lt : mask < 16 := by dsimp [mask, b2, b3, b5, b7]; split_ifs <;> omega
    have hPsub : P ⊆ {2, 3, 5, 7} := by
      intro p hp
      obtain ⟨i, hiS, hpi⟩ := mem_biUnion.mp hp
      have hp_prime := (Nat.mem_primeFactors.mp hpi).1
      have hp_lt := hsmooth i hiS p hpi
      rcases prime_lt_10_mem hp_prime (by omega) with rfl | rfl | rfl | rfl <;> simp
    have hpop_eq : popcount4 mask = P.card := by
      have hpop : popcount4 mask = b2 + b3 + b5 + b7 := by
        unfold popcount4
        dsimp [mask, b2, b3, b5, b7]
        split_ifs <;> omega
      rw [hpop]
      have hP_eq : P = ({2, 3, 5, 7} : Finset ℕ).filter (· ∈ P) := by
        ext p
        simp only [mem_filter]
        exact ⟨fun h => ⟨hPsub h, h⟩, fun h => h.2⟩
      conv_rhs => rw [hP_eq]
      dsimp [b2, b3, b5, b7]
      have : ∀ (q2 q3 q5 q7 : Prop) [Decidable q2] [Decidable q3] [Decidable q5] [Decidable q7],
          (if q2 then 1 else 0) + (if q3 then 1 else 0) + (if q5 then 1 else 0) +
            (if q7 then 1 else 0) =
          (({2, 3, 5, 7} : Finset ℕ).filter (fun x =>
            (x = 2 ∧ q2) ∨ (x = 3 ∧ q3) ∨ (x = 5 ∧ q5) ∨ (x = 7 ∧ q7))).card := by
        intro q2 q3 q5 q7 _ _ _ _
        by_cases h2 : q2 <;> by_cases h3 : q3 <;> by_cases h5 : q5 <;> by_cases h7 : q7 <;>
          (simp [h2, h3, h5, h7]; try decide)
      have hfilt_eq : ({2, 3, 5, 7} : Finset ℕ).filter (· ∈ P) =
          ({2, 3, 5, 7} : Finset ℕ).filter (fun x =>
            (x = 2 ∧ 2 ∈ P) ∨ (x = 3 ∧ 3 ∈ P) ∨ (x = 5 ∧ 5 ∈ P) ∨ (x = 7 ∧ 7 ∈ P)) := by
        ext x
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hx⟩ <;> simp [hx]
        · rintro ⟨hx, ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;> exact ⟨hx, h⟩
      rw [hfilt_eq]
      exact this (2 ∈ P) (3 ∈ P) (5 ∈ P) (7 ∈ P)
    have hcm : checkMask n k mask = true := hmasks mask (List.mem_range.mpr hmask_lt)
    unfold checkMask at hcm
    simp only [decide_eq_true_eq] at hcm
    have hcard_le : S.card ≤ ((List.range k).filter (fun i => isSmoothMask mask (n + i))).length := by
      have hinj : (S.image Fin.val).card = S.card :=
        Finset.card_image_of_injective S Fin.val_injective
      rw [← hinj]
      have hsub : S.image Fin.val ⊆ ((List.range k).filter (fun i => isSmoothMask mask (n + i))).toFinset := by
        intro idx hidx
        obtain ⟨i, hiS, rfl⟩ := mem_image.mp hidx
        rw [List.mem_toFinset, List.mem_filter, List.mem_range]
        refine ⟨i.2, isSmoothMask_of_primeFactors (by omega) (by omega) ?_⟩
        intro p hp
        have hp_prime := (Nat.mem_primeFactors.mp hp).1
        have hp_lt := hsmooth i hiS p hp
        have hpP : p ∈ P := mem_biUnion.mpr ⟨i, hiS, hp⟩
        rcases prime_lt_10_mem hp_prime (by omega) with rfl | rfl | rfl | rfl
        · left; refine ⟨rfl, ?_⟩; dsimp [mask, b2, b3, b5, b7]; rw [if_pos hpP]; split_ifs <;> omega
        · right; left; refine ⟨rfl, ?_⟩; dsimp [mask, b2, b3, b5, b7]; rw [if_pos hpP]; split_ifs <;> omega
        · right; right; left; refine ⟨rfl, ?_⟩; dsimp [mask, b2, b3, b5, b7]; rw [if_pos hpP]; split_ifs <;> omega
        · right; right; right; refine ⟨rfl, ?_⟩; dsimp [mask, b2, b3, b5, b7]; rw [if_pos hpP]; split_ifs <;> omega
      exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    omega

end GrimmR3H1

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R3.H1 :=
  GrimmR3H1.main_h1
