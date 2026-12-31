import OMAReductions.R_oeis_a223893_R1_H2_R2_H1_R1

/-!
Proof of `oeis-a223893.R1.H2.R2.H1.R1.H1`.

For all `x < 400`, `11^5 = 161051 > 400^2`, so for odd `x` with `2 < x < 400` the condition
`x^2 < x.minFac^5` is equivalent to `(3 ∣ x → x ≤ 15) ∧ (5 ∣ x → x ≤ 55) ∧ (7 ∣ x → x ≤ 129)`.
We verify:
1. Four sorted lists covering the 58 good integers in `[0, 50)`, `[50, 100)`, `[100, 150)`,
   and `[150, 200)` bound `R(200).card ≤ 58`.
2. For every even `M ∈ [200, 400]`, the explicit odd prime factorization of `M` determines
   `A(M)` and `D(M)` (all odd prime factors of even `M ≤ 400` are `< 200`), and an explicit
   strictly increasing list of good `x < M/2` with `M - x` good gives four pairwise disjoint
   subsets of `T(N)` proving `2 * (|hw(N)| + |hw(N - 2)|) ≤ T(N).card`.
3. Ten 10-row kernel checks verify all 100 even integers `202, 204, …, 400`.
-/

open Finset

private def isGood (x : ℕ) : Bool :=
  2 < x && x % 2 == 1 && !(x % 3 == 0 && 15 < x) &&
    !(x % 5 == 0 && 55 < x) && !(x % 7 == 0 && 129 < x)

private lemma isGood_iff (x : ℕ) (hx : x < 400) :
    isGood x = true ↔ 2 < x ∧ x % 2 = 1 ∧ x ^ 2 < x.minFac ^ 5 := by
  simp only [isGood, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨h2, hodd⟩, h3⟩, h5⟩, h7⟩
    refine ⟨h2, hodd, ?_⟩
    set p := x.minFac with hp_def
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ x := Nat.minFac_dvd x
    have hp2 : p ≠ 2 := by
      intro h
      rw [h] at hpdvd
      omega
    have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
    by_cases hp3 : p = 3
    · have hx3 : x % 3 = 0 := Nat.mod_eq_zero_of_dvd (hp3 ▸ hpdvd)
      have hx15 : ¬ 15 < x := by
        have := h3.resolve_left (by simp [hx3])
        simpa [decide_eq_false_iff_not] using this
      rw [hp3]
      nlinarith
    · by_cases hp5 : p = 5
      · have hx5 : x % 5 = 0 := Nat.mod_eq_zero_of_dvd (hp5 ▸ hpdvd)
        have hx55 : ¬ 55 < x := by
          have := h5.resolve_left (by simp [hx5])
          simpa [decide_eq_false_iff_not] using this
        rw [hp5]
        nlinarith
      · by_cases hp7 : p = 7
        · have hx7 : x % 7 = 0 := Nat.mod_eq_zero_of_dvd (hp7 ▸ hpdvd)
          have hx129 : ¬ 129 < x := by
            have := h7.resolve_left (by simp [hx7])
            simpa [decide_eq_false_iff_not] using this
          rw [hp7]
          nlinarith
        · have hp11 : 11 ≤ p := by
            by_contra hlt
            push Not at hlt
            interval_cases p
            · exact hp3 rfl
            · exact absurd hp (by decide)
            · exact hp5 rfl
            · exact absurd hp (by decide)
            · exact hp7 rfl
            · exact absurd hp (by decide)
            · exact absurd hp (by decide)
            · exact absurd hp (by decide)
          have hsq : x ^ 2 < 160000 := by nlinarith
          have hp5ge : (11 : ℕ) ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp11 5
          omega
  · rintro ⟨h2, hodd, hlt⟩
    refine ⟨⟨⟨⟨h2, hodd⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases hx3 : x % 3 = 0
      · right
        have hm : x.minFac ≤ 3 := Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hx3)
        have hpow : x.minFac ^ 5 ≤ 3 ^ 5 := Nat.pow_le_pow_left hm 5
        simp only [decide_eq_false_iff_not]; nlinarith
      · left; simp [hx3]
    · by_cases hx5 : x % 5 = 0
      · right
        have hm : x.minFac ≤ 5 := Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hx5)
        have hpow : x.minFac ^ 5 ≤ 5 ^ 5 := Nat.pow_le_pow_left hm 5
        simp only [decide_eq_false_iff_not]; nlinarith
      · left; simp [hx5]
    · by_cases hx7 : x % 7 = 0
      · right
        have hm : x.minFac ≤ 7 := Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hx7)
        have hpow : x.minFac ^ 5 ≤ 7 ^ 5 := Nat.pow_le_pow_left hm 5
        simp only [decide_eq_false_iff_not]; nlinarith
      · left; simp [hx7]

private def checkCover : ℕ → ℕ → List ℕ → Bool
  | _, 0, [] => true
  | _, 0, _ :: _ => false
  | x, k + 1, gs =>
    if isGood x then
      match gs with
      | g :: rest => (g == x) && checkCover (x + 1) k rest
      | [] => false
    else
      checkCover (x + 1) k gs

private lemma checkCover_sound :
    ∀ k x gs, checkCover x k gs = true →
      ∀ y, x ≤ y → y < x + k → isGood y = true → y ∈ gs
  | 0, x, gs, _, y, hlo, hhi, _ => by omega
  | k + 1, x, gs, hc, y, hlo, hhi, hy => by
    unfold checkCover at hc
    by_cases hx : isGood x = true
    · simp only [hx, ↓reduceIte] at hc
      cases gs with
      | nil => simp at hc
      | cons g rest =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        by_cases hxy : y = x
        · simp [hxy, hc.1]
        · exact List.mem_cons_of_mem _
            (checkCover_sound k (x + 1) rest hc.2 y (by omega) (by omega) hy)
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases hxy : y = x
      · subst hxy; exact absurd hy hx
      · exact checkCover_sound k (x + 1) gs hc y (by omega) (by omega) hy

private def isPrimeLt200 (p : ℕ) : Bool :=
  (p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13) ||
    (13 < p && p < 200 && p % 2 != 0 && p % 3 != 0 && p % 5 != 0 &&
      p % 7 != 0 && p % 11 != 0 && p % 13 != 0)

private lemma isPrimeLt200_prime (p : ℕ) (hp : isPrimeLt200 p = true) : p.Prime := by
  simp only [isPrimeLt200, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq, decide_eq_true_eq] at hp
  rcases hp with hsmall | ⟨⟨⟨⟨⟨⟨⟨h13, h200⟩, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13m⟩
  · rcases hsmall with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
  · by_cases hpp : p.Prime
    · exact hpp
    · exfalso
      set q := p.minFac
      have hqp : q.Prime := Nat.minFac_prime (by omega)
      have hqdvd : q ∣ p := Nat.minFac_dvd p
      have hqsq : q * q ≤ p := by
        have := Nat.minFac_sq_le_self (by omega : 0 < p) hpp
        simpa [sq] using this
      have hqlt : q ≤ 14 := by nlinarith
      have hq2 : 2 ≤ q := hqp.two_le
      interval_cases q
      · exact h2 (Nat.mod_eq_zero_of_dvd hqdvd)
      · exact h3 (Nat.mod_eq_zero_of_dvd hqdvd)
      · exact absurd hqp (by decide)
      · exact h5 (Nat.mod_eq_zero_of_dvd hqdvd)
      · exact absurd hqp (by decide)
      · exact h7 (Nat.mod_eq_zero_of_dvd hqdvd)
      · exact absurd hqp (by decide)
      · exact absurd hqp (by decide)
      · exact absurd hqp (by decide)
      · exact h11 (Nat.mod_eq_zero_of_dvd hqdvd)
      · exact absurd hqp (by decide)
      · exact h13m (Nat.mod_eq_zero_of_dvd hqdvd)
      · exact absurd hqp (by decide)

private def checkFacList (prev : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, a) :: rest =>
    (prev < p) && (0 < a) && isPrimeLt200 p && checkFacList p rest

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, a) :: rest => p ^ a * prodPow rest

private def prodA : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, _) :: rest => (p - 1) * prodA rest

private def prodD : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, _) :: rest => (p - 2) * prodD rest

private lemma prodPow_ne_zero :
    ∀ ps : List (ℕ × ℕ), (∀ pa ∈ ps, 0 < pa.2 ∧ pa.1.Prime) → prodPow ps ≠ 0
  | [], _ => by simp [prodPow]
  | (p, a) :: rest, h =>
    mul_ne_zero
      (pow_ne_zero a (h (p, a) (by simp)).2.ne_zero)
      (prodPow_ne_zero rest fun pa hpa => h pa (List.mem_cons_of_mem _ hpa))

private lemma checkFacList_spec :
    ∀ prev ps, checkFacList prev ps = true →
      (∀ pa ∈ ps, prev < pa.1 ∧ 0 < pa.2 ∧ pa.1.Prime) ∧
      (ps.map Prod.fst).Pairwise (· < ·)
  | _, [], _ => ⟨by simp, List.Pairwise.nil⟩
  | prev, (p, a) :: rest, hc => by
    simp only [checkFacList, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hprev, ha⟩, hp⟩, hrest⟩ := hc
    have hprime : p.Prime := isPrimeLt200_prime p hp
    obtain ⟨hmem, hpw⟩ := checkFacList_spec p rest hrest
    refine ⟨?_, ?_⟩
    · intro pa hpa
      rcases List.mem_cons.mp hpa with rfl | hm
      · exact ⟨hprev, ha, hprime⟩
      · obtain ⟨h1, h2, h3⟩ := hmem pa hm
        exact ⟨lt_trans hprev h1, h2, h3⟩
    · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro q hq
      obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp hq
      exact (hmem pa hpa).1

private lemma prodPow_primeFactors :
    ∀ ps : List (ℕ × ℕ),
      (∀ pa ∈ ps, 0 < pa.2 ∧ pa.1.Prime) →
      (prodPow ps).primeFactors = (ps.map Prod.fst).toFinset
  | [], _ => by simp [prodPow]
  | (p, a) :: rest, h => by
    have hp : p.Prime := (h (p, a) (by simp)).2
    have ha : 0 < a := (h (p, a) (by simp)).1
    have hrest : ∀ pa ∈ rest, 0 < pa.2 ∧ pa.1.Prime :=
      fun pa hpa => h pa (List.mem_cons_of_mem _ hpa)
    have hpos_pow : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
    have hpos_rest : prodPow rest ≠ 0 := prodPow_ne_zero rest hrest
    simp only [prodPow, List.map_cons, List.toFinset_cons]
    rw [Nat.primeFactors_mul hpos_pow hpos_rest, Nat.primeFactors_pow p (Nat.ne_of_gt ha),
      hp.primeFactors, prodPow_primeFactors rest hrest]
    simp

private lemma factors_AD (M e : ℕ) (ps : List (ℕ × ℕ))
    (hc : checkFacList 2 ps = true) (hprod : 2 ^ e * prodPow ps = M) :
    (∏ p ∈ M.primeFactors.erase 2, (p - 1)) = prodA ps ∧
    (∏ p ∈ M.primeFactors.erase 2, (p - 2)) = prodD ps := by
  obtain ⟨hmem, hpw⟩ := checkFacList_spec 2 ps hc
  have hmem' : ∀ pa ∈ ps, 0 < pa.2 ∧ pa.1.Prime :=
    fun pa hpa => ⟨(hmem pa hpa).2.1, (hmem pa hpa).2.2⟩
  have hpos_rest : prodPow ps ≠ 0 := prodPow_ne_zero ps hmem'
  have hpf : M.primeFactors.erase 2 = (ps.map Prod.fst).toFinset := by
    rw [← hprod, Nat.primeFactors_mul (by positivity) hpos_rest,
      prodPow_primeFactors ps hmem']
    have h2sub : (2 ^ e).primeFactors ⊆ {2} := by
      cases e with
      | zero => simp
      | succ k =>
        rw [Nat.primeFactors_pow 2 (Nat.succ_ne_zero k), Nat.Prime.primeFactors Nat.prime_two]
    have hnot2 : 2 ∉ (ps.map Prod.fst).toFinset := by
      simp only [List.mem_toFinset, List.mem_map]
      rintro ⟨pa, hpa, h2eq⟩
      have := (hmem pa hpa).1
      omega
    ext q
    simp only [Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hq2, hq | hq⟩
      · exact absurd (Finset.mem_singleton.mp (h2sub hq)) hq2
      · exact hq
    · intro hq
      exact ⟨fun h => hnot2 (h ▸ hq), Or.inr hq⟩
  have hnodup : (ps.map Prod.fst).Nodup := hpw.imp (fun h => ne_of_lt h)
  rw [hpf]
  have aux (f : ℕ → ℕ) :
      ∏ p ∈ (ps.map Prod.fst).toFinset, f p = (ps.map (fun pa => f pa.1)).prod := by
    rw [List.prod_toFinset f hnodup, List.map_map]
    rfl
  constructor
  · rw [aux (fun p => p - 1)]
    clear hc hprod hmem hpw hmem' hpos_rest hpf hnodup aux
    induction ps with
    | nil => simp [prodA]
    | cons pa rs ih => simp [prodA, ih]
  · rw [aux (fun p => p - 2)]
    clear hc hprod hmem hpw hmem' hpos_rest hpf hnodup aux
    induction ps with
    | nil => simp [prodD]
    | cons pa rs ih => simp [prodD, ih]

private def checkHalf (M : ℕ) (prev : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest =>
    (prev < x) && (2 * x < M) && isGood x && isGood (M - x) && checkHalf M x rest

private lemma checkHalf_spec (M : ℕ) :
    ∀ prev xs, checkHalf M prev xs = true →
      xs.Nodup ∧ ∀ x ∈ xs, 2 * x < M ∧ isGood x = true ∧ isGood (M - x) = true
  | _, [], _ => ⟨List.nodup_nil, by simp⟩
  | prev, x :: rest, hc => by
    simp only [checkHalf, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hprev, h2x⟩, hgx⟩, hgy⟩, hrest⟩ := hc
    have hgt : ∀ y ∈ rest, x < y := by
      clear hprev h2x hgx hgy
      induction rest generalizing x with
      | nil => simp
      | cons z zs ih =>
        simp only [checkHalf, Bool.and_eq_true, decide_eq_true_eq] at hrest
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hz
        · exact hrest.1.1.1.1
        · exact lt_trans hrest.1.1.1.1 (ih z hrest.2 y hz)
    obtain ⟨hnodup, hmem⟩ := checkHalf_spec M x rest hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (hgt x hx), hnodup⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hm
    · exact ⟨h2x, hgx, hgy⟩
    · exact hmem y hm

private lemma T_lower_bound (N : ℕ) (hN : N ≤ 400) (hw1 hw2 : List ℕ)
    (hc1 : checkHalf N 0 hw1 = true) (hc2 : checkHalf (N - 2) 0 hw2 = true) :
    let T := (range N ×ˢ range N).filter fun z =>
      (2 < z.1 ∧ 2 < z.2 ∧ z.1 % 2 = 1 ∧ z.2 % 2 = 1 ∧ z.1 ≠ z.2 ∧
        (z.1 + z.2 = N ∨ z.1 + z.2 + 2 = N)) ∧
      z.1 ^ 2 < z.1.minFac ^ 5 ∧ z.2 ^ 2 < z.2.minFac ^ 5
    2 * (hw1.length + hw2.length) ≤ T.card := by
  intro T
  obtain ⟨hn1, hm1⟩ := checkHalf_spec N 0 hw1 hc1
  obtain ⟨hn2, hm2⟩ := checkHalf_spec (N - 2) 0 hw2 hc2
  let S1 := (hw1.map fun x => (x, N - x)).toFinset
  let S2 := (hw1.map fun x => (N - x, x)).toFinset
  let S3 := (hw2.map fun x => (x, N - 2 - x)).toFinset
  let S4 := (hw2.map fun x => (N - 2 - x, x)).toFinset
  have hsub1 : S1 ⊆ T := by
    intro p hab
    simp only [S1, List.mem_toFinset, List.mem_map] at hab
    obtain ⟨x, hx, rfl⟩ := hab
    obtain ⟨h2x, hgx, hgy⟩ := hm1 x hx
    obtain ⟨hx2, hxodd, hxmin⟩ := (isGood_iff x (by omega)).mp hgx
    obtain ⟨hy2, hyodd, hymin⟩ := (isGood_iff (N - x) (by omega)).mp hgy
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, ⟨hx2, hy2, hxodd, hyodd, by omega, Or.inl (by omega)⟩, hxmin, hymin⟩
  have hsub2 : S2 ⊆ T := by
    intro p hab
    simp only [S2, List.mem_toFinset, List.mem_map] at hab
    obtain ⟨x, hx, rfl⟩ := hab
    obtain ⟨h2x, hgx, hgy⟩ := hm1 x hx
    obtain ⟨hx2, hxodd, hxmin⟩ := (isGood_iff x (by omega)).mp hgx
    obtain ⟨hy2, hyodd, hymin⟩ := (isGood_iff (N - x) (by omega)).mp hgy
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, ⟨hy2, hx2, hyodd, hxodd, by omega, Or.inl (by omega)⟩, hymin, hxmin⟩
  have hsub3 : S3 ⊆ T := by
    intro p hab
    simp only [S3, List.mem_toFinset, List.mem_map] at hab
    obtain ⟨x, hx, rfl⟩ := hab
    obtain ⟨h2x, hgx, hgy⟩ := hm2 x hx
    obtain ⟨hx2, hxodd, hxmin⟩ := (isGood_iff x (by omega)).mp hgx
    obtain ⟨hy2, hyodd, hymin⟩ := (isGood_iff (N - 2 - x) (by omega)).mp hgy
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, ⟨hx2, hy2, hxodd, hyodd, by omega, Or.inr (by omega)⟩, hxmin, hymin⟩
  have hsub4 : S4 ⊆ T := by
    intro p hab
    simp only [S4, List.mem_toFinset, List.mem_map] at hab
    obtain ⟨x, hx, rfl⟩ := hab
    obtain ⟨h2x, hgx, hgy⟩ := hm2 x hx
    obtain ⟨hx2, hxodd, hxmin⟩ := (isGood_iff x (by omega)).mp hgx
    obtain ⟨hy2, hyodd, hymin⟩ := (isGood_iff (N - 2 - x) (by omega)).mp hgy
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, ⟨hy2, hx2, hyodd, hxodd, by omega, Or.inr (by omega)⟩, hymin, hxmin⟩
  have hcS1 : S1.card = hw1.length := by
    rw [List.toFinset_card_of_nodup (hn1.map (fun _ _ h => (Prod.mk.inj h).1)), List.length_map]
  have hcS2 : S2.card = hw1.length := by
    rw [List.toFinset_card_of_nodup (hn1.map (fun _ _ h => (Prod.mk.inj h).2)), List.length_map]
  have hcS3 : S3.card = hw2.length := by
    rw [List.toFinset_card_of_nodup (hn2.map (fun _ _ h => (Prod.mk.inj h).1)), List.length_map]
  have hcS4 : S4.card = hw2.length := by
    rw [List.toFinset_card_of_nodup (hn2.map (fun _ _ h => (Prod.mk.inj h).2)), List.length_map]
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [S1, S2, List.mem_toFinset, List.mem_map, Prod.mk.injEq] at h1 h2
    obtain ⟨x, hx, h1a, h1b⟩ := h1; obtain ⟨y, hy, h2a, h2b⟩ := h2
    have := (hm1 x hx).1; have := (hm1 y hy).1; omega
  have hd13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h3
    simp only [S1, S3, List.mem_toFinset, List.mem_map, Prod.mk.injEq] at h1 h3
    obtain ⟨x, hx, h1a, h1b⟩ := h1; obtain ⟨y, hy, h3a, h3b⟩ := h3
    have := (hm1 x hx).1; have := (hm2 y hy).1; omega
  have hd14 : Disjoint S1 S4 := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h4
    simp only [S1, S4, List.mem_toFinset, List.mem_map, Prod.mk.injEq] at h1 h4
    obtain ⟨x, hx, h1a, h1b⟩ := h1; obtain ⟨y, hy, h4a, h4b⟩ := h4
    have := (hm1 x hx).1; have := (hm2 y hy).1; omega
  have hd23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h2 h3
    simp only [S2, S3, List.mem_toFinset, List.mem_map, Prod.mk.injEq] at h2 h3
    obtain ⟨x, hx, h2a, h2b⟩ := h2; obtain ⟨y, hy, h3a, h3b⟩ := h3
    have := (hm1 x hx).1; have := (hm2 y hy).1; omega
  have hd24 : Disjoint S2 S4 := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h2 h4
    simp only [S2, S4, List.mem_toFinset, List.mem_map, Prod.mk.injEq] at h2 h4
    obtain ⟨x, hx, h2a, h2b⟩ := h2; obtain ⟨y, hy, h4a, h4b⟩ := h4
    have := (hm1 x hx).1; have := (hm2 y hy).1; omega
  have hd34 : Disjoint S3 S4 := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h3 h4
    simp only [S3, S4, List.mem_toFinset, List.mem_map, Prod.mk.injEq] at h3 h4
    obtain ⟨x, hx, h3a, h3b⟩ := h3; obtain ⟨y, hy, h4a, h4b⟩ := h4
    have := (hm2 x hx).1; have := (hm2 y hy).1; omega
  have hsub : S1 ∪ S2 ∪ S3 ∪ S4 ⊆ T := by
    simp only [Finset.union_subset_iff]
    exact ⟨⟨⟨hsub1, hsub2⟩, hsub3⟩, hsub4⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, hcS1, hcS2, hcS3, hcS4] at hcard
  · omega
  · exact hd12
  · simp only [Finset.disjoint_union_left]; exact ⟨hd13, hd23⟩
  · simp only [Finset.disjoint_union_left]; exact ⟨⟨hd14, hd24⟩, hd34⟩

private abbrev Row := ℕ × ℕ × List (ℕ × ℕ) × List ℕ

private def checkRow (M : ℕ) (e : ℕ) (ps : List (ℕ × ℕ)) (hw : List ℕ) : Bool :=
  checkFacList 2 ps && (2 ^ e * prodPow ps == M) && checkHalf M 0 hw

private def checkSeg (prevM prevR prevA prevD prevH endM endR endA endD endH : ℕ) :
    List Row → Bool
  | [] =>
    (prevM == endM) && (prevR == endR) && (prevA == endA) &&
      (prevD == endD) && (prevH == endH)
  | (M, e, ps, hw) :: rest =>
    let curR := prevR + if isGood (M - 1) then 1 else 0
    let curA := prodA ps
    let curD := prodD ps
    let curH := hw.length
    (M == prevM + 2) &&
    checkRow M e ps hw &&
    (curR ^ 2 * (curA * prevD + prevA * curD) < M * curD * prevD * (2 * (curH + prevH))) &&
    checkSeg M curR curA curD curH endM endR endA endD endH rest

private lemma R_step_le (M : ℕ) (hM : M ≤ 400) (hMeven : M % 2 = 0) (hM2 : 2 ≤ M) :
    ((range M).filter fun x => 2 < x ∧ x % 2 = 1 ∧ x ^ 2 < x.minFac ^ 5).card ≤
      ((range (M - 2)).filter fun x => 2 < x ∧ x % 2 = 1 ∧ x ^ 2 < x.minFac ^ 5).card +
        (if isGood (M - 1) then 1 else 0) := by
  let P : ℕ → Prop := fun x => 2 < x ∧ x % 2 = 1 ∧ x ^ 2 < x.minFac ^ 5
  have hsplit : (range M).filter P ⊆
      ((range (M - 2)).filter P) ∪ (if isGood (M - 1) then {M - 1} else ∅) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨hlt, hP⟩
    by_cases h1 : x < M - 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hP⟩)
    · have hcase : x = M - 2 ∨ x = M - 1 := by omega
      rcases hcase with rfl | rfl
      · exfalso; have := hP.2.1; omega
      · have hg : isGood (M - 1) = true := (isGood_iff (M - 1) (by omega)).mpr hP
        exact Finset.mem_union_right _ (by simp [hg])
  have hcard := Finset.card_le_card hsplit
  have hbound : ((range (M - 2)).filter P ∪ (if isGood (M - 1) then {M - 1} else ∅)).card ≤
      ((range (M - 2)).filter P).card + (if isGood (M - 1) then 1 else 0) := by
    refine le_trans (Finset.card_union_le _ _) ?_
    by_cases hg : isGood (M - 1) = true <;> simp [hg]
  exact le_trans hcard hbound

private def SegState (M R A D H : ℕ) : Prop :=
  M % 2 = 0 ∧
  ((range M).filter fun x => 2 < x ∧ x % 2 = 1 ∧ x ^ 2 < x.minFac ^ 5).card ≤ R ∧
  (∏ p ∈ M.primeFactors.erase 2, (p - 1)) = A ∧
  (∏ p ∈ M.primeFactors.erase 2, (p - 2)) = D ∧
  (∃ hw : List ℕ, checkHalf M 0 hw = true ∧ hw.length = H)

private lemma checkSeg_mono :
    ∀ (prevM prevR prevA prevD prevH endM endR endA endD endH : ℕ) (rows : List Row),
      checkSeg prevM prevR prevA prevD prevH endM endR endA endD endH rows = true →
      prevM ≤ endM
  | prevM, _, _, _, _, endM, _, _, _, _, [], hc => by
    simp only [checkSeg, Bool.and_eq_true, beq_iff_eq] at hc
    omega
  | prevM, prevR, prevA, prevD, prevH, endM, endR, endA, endD, endH,
    (M, e, ps, hw) :: rest, hc => by
    simp only [checkSeg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    have hM_eq := hc.1.1.1
    subst hM_eq
    have := checkSeg_mono (prevM + 2) (prevR + if isGood (prevM + 2 - 1) then 1 else 0)
      (prodA ps) (prodD ps) hw.length endM endR endA endD endH rest hc.2
    omega

private lemma checkSeg_sound :
    ∀ (prevM prevR prevA prevD prevH endM endR endA endD endH : ℕ) (rows : List Row),
      endM ≤ 400 →
      SegState prevM prevR prevA prevD prevH →
      checkSeg prevM prevR prevA prevD prevH endM endR endA endD endH rows = true →
      (∀ N : ℕ, prevM < N → N ≤ endM → N % 2 = 0 →
        let R := (range N).filter fun x => 2 < x ∧ x % 2 = 1 ∧ x ^ 2 < x.minFac ^ 5
        let A := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p - 1)
        let D := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p - 2)
        let W := fun x y : ℕ => 2 < x ∧ 2 < y ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ x ≠ y ∧
          (x + y = N ∨ x + y + 2 = N)
        let T := (range N ×ˢ range N).filter fun z => W z.1 z.2 ∧
          z.1 ^ 2 < z.1.minFac ^ 5 ∧ z.2 ^ 2 < z.2.minFac ^ 5
        R.card ^ 2 * (A N * D (N - 2) + A (N - 2) * D N) <
          N * D N * D (N - 2) * T.card) ∧
      SegState endM endR endA endD endH
  | prevM, prevR, prevA, prevD, prevH, endM, endR, endA, endD, endH, [], _, hst, hc => by
    simp only [checkSeg, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hc
    exact ⟨fun N hlo hhi _ => by omega, hst⟩
  | prevM, prevR, prevA, prevD, prevH, endM, endR, endA, endD, endH,
    (M, e, ps, hw) :: rest, hend400, hst, hc => by
    obtain ⟨hprevEven, hRle, hprevA, hprevD, ⟨prevHW, hprevHW, hprevHlen⟩⟩ := hst
    simp only [checkSeg, checkRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hM_eq, ⟨⟨hfac, hprod⟩, hhw⟩⟩, hineq⟩, hrest⟩ := hc
    subst hM_eq
    have hM_even : (prevM + 2) % 2 = 0 := by omega
    have hM_le_end : prevM + 2 ≤ endM :=
      checkSeg_mono (prevM + 2) (prevR + if isGood (prevM + 2 - 1) then 1 else 0)
        (prodA ps) (prodD ps) hw.length endM endR endA endD endH rest hrest
    have hM_le400 : prevM + 2 ≤ 400 := le_trans hM_le_end hend400
    have ⟨hcurA, hcurD⟩ := factors_AD (prevM + 2) e ps hfac hprod
    have hcurRle :
        ((range (prevM + 2)).filter fun x => 2 < x ∧ x % 2 = 1 ∧ x ^ 2 < x.minFac ^ 5).card ≤
          prevR + if isGood (prevM + 2 - 1) then 1 else 0 := by
      have hs := R_step_le (prevM + 2) hM_le400 hM_even (by omega)
      simp only [Nat.add_sub_cancel] at hs
      omega
    have hst' : SegState (prevM + 2) (prevR + if isGood (prevM + 2 - 1) then 1 else 0)
        (prodA ps) (prodD ps) hw.length :=
      ⟨hM_even, hcurRle, hcurA, hcurD, ⟨hw, hhw, rfl⟩⟩
    obtain ⟨hih_all, hih_end⟩ := checkSeg_sound (prevM + 2)
      (prevR + if isGood (prevM + 2 - 1) then 1 else 0)
      (prodA ps) (prodD ps) hw.length endM endR endA endD endH rest hend400 hst' hrest
    refine ⟨?_, hih_end⟩
    intro N hlo hhi hNeven
    by_cases hN_eq : N = prevM + 2
    · subst hN_eq
      dsimp only
      have hT := T_lower_bound (prevM + 2) hM_le400 hw prevHW hhw
        (by simpa only [Nat.add_sub_cancel] using hprevHW)
      simp only [Nat.add_sub_cancel] at hT ⊢
      rw [hcurA, hcurD, hprevA, hprevD]
      have hsq :
          ((range (prevM + 2)).filter fun x => 2 < x ∧ x % 2 = 1 ∧ x ^ 2 < x.minFac ^ 5).card ^ 2 ≤
            (prevR + if isGood (prevM + 1) then 1 else 0) ^ 2 :=
        Nat.pow_le_pow_left hcurRle 2
      have h1 :
          ((range (prevM + 2)).filter fun x => 2 < x ∧ x % 2 = 1 ∧ x ^ 2 < x.minFac ^ 5).card ^ 2 *
            (prodA ps * prevD + prevA * prodD ps) ≤
            (prevR + if isGood (prevM + 1) then 1 else 0) ^ 2 *
              (prodA ps * prevD + prevA * prodD ps) :=
        Nat.mul_le_mul_right _ hsq
      have h2 :
          (prevM + 2) * prodD ps * prevD * (2 * (hw.length + prevH)) ≤
            (prevM + 2) * prodD ps * prevD *
              ((range (prevM + 2) ×ˢ range (prevM + 2)).filter fun z =>
                (2 < z.1 ∧ 2 < z.2 ∧ z.1 % 2 = 1 ∧ z.2 % 2 = 1 ∧ z.1 ≠ z.2 ∧
                  (z.1 + z.2 = prevM + 2 ∨ z.1 + z.2 + 2 = prevM + 2)) ∧
                z.1 ^ 2 < z.1.minFac ^ 5 ∧ z.2 ^ 2 < z.2.minFac ^ 5).card := by
        apply Nat.mul_le_mul_left
        simpa only [hprevHlen] using hT
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hineq h2)
    · exact hih_all N (by omega) hhi hNeven

private def good_c0 : List ℕ := [3, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49]
private def good_c1 : List ℕ := [53, 55, 59, 61, 67, 71, 73, 77, 79, 83, 89, 91, 97]
private def good_c2 : List ℕ := [101, 103, 107, 109, 113, 119, 121, 127, 131, 137, 139, 143, 149]
private def good_c3 : List ℕ := [151, 157, 163, 167, 169, 173, 179, 181, 187, 191, 193, 197, 199]

private theorem good_c0_ok : checkCover 0 50 good_c0 = true := by rfl
private theorem good_c1_ok : checkCover 50 50 good_c1 = true := by rfl
private theorem good_c2_ok : checkCover 100 50 good_c2 = true := by rfl
private theorem good_c3_ok : checkCover 150 50 good_c3 = true := by rfl

private def baseRow : Row :=
  (200, 3, [(5, 2)], [3, 7, 9, 13, 19, 31, 37, 43, 49, 61, 73, 79, 91, 97])

private def chunk0 : List Row :=
[
  (202, 1, [(101, 1)], [3, 5, 9, 11, 15, 23, 29, 35, 53, 59, 71, 83, 89]),
  (204, 2, [(3, 1), (17, 1)], [5, 7, 11, 13, 17, 23, 25, 31, 35, 37, 41, 47, 53, 55, 61, 67, 73, 77, 83, 91, 97, 101]),
  (206, 1, [(103, 1)], [7, 9, 13, 15, 19, 25, 37, 43, 49, 55, 67, 79, 97]),
  (208, 4, [(13, 1)], [9, 11, 15, 17, 29, 35, 41, 59, 71, 77, 89, 101]),
  (210, 1, [(3, 1), (5, 1), (7, 1)], [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 91, 97, 101, 103]),
  (212, 2, [(53, 1)], [3, 13, 15, 19, 25, 31, 43, 49, 55, 61, 73, 91, 103]),
  (214, 1, [(107, 1)], [3, 5, 15, 17, 23, 35, 41, 47, 71, 77, 83, 101]),
  (216, 3, [(3, 3)], [5, 7, 17, 19, 23, 25, 29, 35, 37, 43, 47, 49, 53, 59, 67, 73, 77, 79, 89, 97, 103, 107]),
  (218, 1, [(109, 1)], [7, 9, 19, 25, 31, 37, 49, 55, 61, 67, 79, 91, 97]),
  (220, 2, [(5, 1), (11, 1)], [9, 11, 23, 29, 41, 47, 53, 71, 77, 83, 89, 101, 107])
]

private def chunk1 : List Row :=
[
  (222, 1, [(3, 1), (37, 1)], [11, 13, 23, 25, 29, 31, 35, 41, 43, 49, 53, 55, 59, 71, 73, 79, 83, 91, 101, 103, 109]),
  (224, 5, [(7, 1)], [3, 13, 15, 25, 31, 37, 43, 55, 61, 67, 73, 97, 103]),
  (226, 1, [(113, 1)], [3, 5, 15, 17, 29, 35, 47, 53, 59, 77, 83, 89, 107]),
  (228, 2, [(3, 1), (19, 1)], [5, 7, 17, 19, 29, 31, 35, 37, 41, 47, 49, 55, 59, 61, 71, 77, 79, 89, 91, 97, 101, 107, 109]),
  (230, 1, [(5, 1), (23, 1)], [3, 7, 9, 19, 31, 37, 43, 49, 61, 67, 73, 79, 91, 103, 109]),
  (232, 3, [(29, 1)], [3, 5, 9, 11, 23, 35, 41, 53, 59, 83, 89, 101, 113]),
  (234, 1, [(3, 2), (13, 1)], [5, 7, 11, 13, 23, 25, 35, 37, 41, 43, 47, 53, 55, 61, 67, 71, 77, 83, 91, 97, 103, 107, 113]),
  (236, 2, [(59, 1)], [3, 7, 9, 13, 15, 25, 37, 43, 49, 55, 67, 73, 79, 97, 109]),
  (238, 1, [(7, 1), (17, 1)], [5, 9, 11, 15, 17, 29, 41, 47, 59, 71, 89, 101, 107]),
  (240, 4, [(3, 1), (5, 1)], [7, 11, 13, 17, 19, 29, 31, 41, 43, 47, 49, 53, 59, 61, 67, 71, 73, 77, 83, 89, 91, 97, 101, 103, 109, 113, 119])
]

private def chunk2 : List Row :=
[
  (242, 1, [(11, 2)], [3, 9, 13, 15, 19, 31, 43, 49, 55, 61, 73, 79, 91, 103]),
  (244, 2, [(61, 1)], [3, 5, 11, 15, 17, 23, 35, 47, 53, 71, 77, 101, 107, 113]),
  (246, 1, [(3, 1), (41, 1)], [5, 7, 13, 17, 19, 23, 25, 35, 37, 47, 49, 53, 55, 59, 67, 73, 77, 79, 83, 89, 97, 103, 107, 109, 119]),
  (248, 3, [(31, 1)], [7, 9, 15, 19, 25, 37, 49, 55, 61, 67, 79, 91, 97, 109, 121]),
  (250, 1, [(5, 3)], [3, 9, 11, 17, 23, 29, 41, 53, 59, 71, 77, 83, 101, 107, 113, 119]),
  (252, 2, [(3, 2), (7, 1)], [5, 11, 13, 19, 23, 25, 29, 31, 41, 43, 53, 55, 59, 61, 71, 73, 79, 83, 89, 101, 103, 109, 113, 121]),
  (254, 1, [(127, 1)], [3, 7, 13, 15, 25, 31, 43, 55, 61, 67, 73, 91, 97, 103]),
  (256, 8, [], [3, 5, 9, 15, 17, 23, 29, 35, 47, 59, 77, 83, 89, 107, 113, 119]),
  (258, 1, [(3, 1), (43, 1)], [5, 7, 11, 17, 19, 25, 29, 31, 35, 37, 47, 49, 59, 61, 67, 71, 77, 79, 89, 91, 101, 107, 109, 119, 121, 127]),
  (260, 2, [(5, 1), (13, 1)], [3, 7, 9, 13, 19, 31, 37, 49, 61, 67, 73, 79, 91, 97, 103, 109, 121])
]

private def chunk3 : List Row :=
[
  (262, 1, [(131, 1)], [5, 9, 11, 15, 23, 29, 35, 41, 53, 71, 83, 89, 113, 119]),
  (264, 3, [(3, 1), (11, 1)], [7, 11, 13, 17, 23, 25, 31, 35, 37, 41, 43, 53, 55, 67, 71, 73, 77, 83, 91, 97, 101, 107, 113, 121, 127]),
  (266, 1, [(7, 1), (19, 1)], [3, 9, 13, 15, 19, 25, 37, 43, 55, 67, 73, 79, 97, 103, 109, 127]),
  (268, 2, [(67, 1)], [5, 11, 15, 17, 29, 35, 41, 47, 59, 71, 77, 89, 101, 119, 131]),
  (270, 1, [(3, 3), (5, 1)], [7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 59, 61, 71, 73, 77, 79, 83, 89, 91, 97, 101, 103, 107, 113, 119, 121, 127, 131]),
  (272, 4, [(17, 1)], [3, 9, 15, 19, 25, 31, 43, 49, 61, 73, 79, 91, 103, 109, 121]),
  (274, 1, [(137, 1)], [3, 5, 11, 17, 23, 35, 41, 47, 53, 77, 83, 101, 107, 131]),
  (276, 2, [(3, 1), (23, 1)], [5, 7, 13, 19, 23, 25, 29, 35, 37, 43, 47, 49, 53, 55, 67, 77, 79, 83, 89, 97, 103, 107, 109, 113, 119, 127, 137]),
  (278, 1, [(139, 1)], [7, 9, 15, 25, 31, 37, 49, 55, 67, 79, 91, 97, 109, 121, 127]),
  (280, 3, [(5, 1), (7, 1)], [3, 9, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137])
]

private def chunk4 : List Row :=
[
  (282, 1, [(3, 1), (47, 1)], [5, 11, 13, 19, 25, 29, 31, 35, 41, 43, 49, 53, 55, 59, 61, 71, 73, 83, 89, 91, 101, 103, 109, 113, 119, 131, 139]),
  (284, 2, [(71, 1)], [3, 7, 13, 15, 31, 37, 43, 55, 61, 73, 91, 97, 103, 121, 127]),
  (286, 1, [(11, 1), (13, 1)], [3, 5, 9, 15, 17, 23, 29, 35, 47, 53, 59, 77, 89, 107, 113, 119, 137]),
  (288, 5, [(3, 2)], [5, 7, 11, 17, 19, 25, 31, 35, 37, 41, 47, 49, 55, 59, 61, 67, 77, 79, 89, 91, 97, 101, 107, 109, 119, 121, 131, 137, 139]),
  (290, 1, [(5, 1), (29, 1)], [7, 9, 13, 19, 37, 43, 49, 61, 67, 79, 91, 97, 103, 109, 121, 127, 139]),
  (292, 2, [(73, 1)], [3, 9, 11, 15, 23, 29, 35, 41, 53, 59, 71, 83, 101, 113, 119, 143]),
  (294, 1, [(3, 1), (7, 2)], [5, 11, 13, 17, 23, 25, 31, 37, 41, 43, 47, 53, 55, 61, 67, 71, 73, 83, 97, 101, 103, 107, 113, 121, 127, 131, 137, 143]),
  (296, 3, [(37, 1)], [3, 7, 13, 15, 19, 25, 43, 49, 55, 67, 73, 97, 103, 109, 127, 139]),
  (298, 1, [(149, 1)], [5, 9, 15, 17, 29, 35, 41, 47, 59, 71, 77, 89, 101, 107, 119, 131]),
  (300, 2, [(3, 1), (5, 2)], [7, 11, 17, 19, 23, 29, 31, 37, 43, 47, 49, 53, 59, 61, 67, 71, 73, 77, 79, 89, 91, 101, 103, 107, 109, 113, 119, 121, 127, 131, 137, 143, 149])
]

private def chunk5 : List Row :=
[
  (302, 1, [(151, 1)], [3, 9, 13, 19, 25, 31, 49, 55, 61, 73, 79, 91, 103, 109, 121, 139]),
  (304, 4, [(19, 1)], [5, 11, 15, 23, 35, 41, 47, 53, 71, 77, 83, 107, 113, 131, 137]),
  (306, 1, [(3, 2), (17, 1)], [7, 13, 17, 23, 25, 29, 35, 37, 43, 49, 53, 55, 59, 67, 73, 77, 79, 83, 97, 107, 109, 113, 119, 127, 137, 139, 143, 149]),
  (308, 2, [(7, 1), (11, 1)], [9, 15, 19, 25, 31, 37, 55, 61, 67, 79, 97, 109, 121, 127, 139, 151]),
  (310, 1, [(5, 1), (31, 1)], [3, 11, 17, 29, 41, 47, 53, 59, 71, 77, 83, 89, 101, 113, 119, 131, 137, 143]),
  (312, 3, [(3, 1), (13, 1)], [5, 13, 19, 23, 29, 31, 35, 41, 43, 49, 55, 59, 61, 71, 73, 79, 83, 89, 91, 101, 103, 113, 119, 121, 131, 139, 143, 149]),
  (314, 1, [(157, 1)], [3, 7, 15, 25, 31, 37, 43, 61, 67, 73, 91, 103, 121, 127, 151]),
  (316, 2, [(79, 1)], [3, 5, 9, 17, 23, 35, 47, 53, 59, 77, 83, 89, 107, 119, 137, 143, 149]),
  (318, 1, [(3, 1), (53, 1)], [5, 7, 11, 19, 25, 29, 35, 37, 41, 47, 49, 55, 61, 67, 71, 77, 79, 89, 91, 97, 107, 109, 119, 121, 127, 131, 137, 139, 149, 151]),
  (320, 6, [(5, 1)], [3, 7, 9, 13, 31, 37, 43, 49, 67, 73, 79, 91, 97, 109, 121, 127, 139, 151, 157])
]

private def chunk6 : List Row :=
[
  (322, 1, [(7, 1), (23, 1)], [3, 5, 9, 11, 15, 23, 29, 41, 53, 59, 71, 83, 89, 101, 113, 131, 143, 149]),
  (324, 2, [(3, 4)], [5, 7, 11, 13, 17, 25, 31, 35, 41, 43, 47, 53, 55, 61, 67, 71, 73, 77, 83, 91, 97, 101, 103, 113, 127, 131, 137, 143, 151, 157]),
  (326, 1, [(163, 1)], [3, 7, 9, 13, 15, 19, 37, 43, 49, 55, 73, 79, 97, 103, 127, 139, 157]),
  (328, 3, [(41, 1)], [5, 9, 11, 15, 17, 29, 35, 47, 59, 71, 77, 89, 101, 107, 119, 131, 137, 149]),
  (330, 1, [(3, 1), (5, 1), (11, 1)], [7, 11, 13, 17, 19, 23, 31, 37, 41, 47, 49, 53, 59, 61, 67, 73, 77, 79, 83, 89, 91, 97, 101, 103, 107, 109, 119, 121, 131, 137, 139, 143, 149, 151, 157, 163]),
  (332, 2, [(83, 1)], [9, 13, 15, 19, 25, 43, 49, 55, 61, 79, 91, 103, 109, 121, 139, 151, 163]),
  (334, 1, [(167, 1)], [3, 11, 15, 17, 23, 35, 41, 53, 71, 77, 83, 101, 107, 113, 137, 143]),
  (336, 4, [(3, 1), (7, 1)], [5, 13, 17, 19, 23, 25, 29, 37, 43, 47, 53, 55, 59, 67, 73, 79, 83, 89, 97, 103, 107, 109, 113, 127, 137, 139, 143, 149, 157, 163, 167]),
  (338, 1, [(13, 2)], [7, 15, 19, 25, 31, 49, 55, 61, 67, 91, 97, 109, 127, 139, 151, 157]),
  (340, 2, [(5, 1), (17, 1)], [3, 9, 17, 23, 29, 41, 47, 59, 71, 77, 83, 89, 101, 107, 113, 119, 131, 143, 149, 167])
]

private def chunk7 : List Row :=
[
  (342, 1, [(3, 2), (19, 1)], [5, 11, 19, 23, 25, 29, 31, 35, 43, 49, 53, 59, 61, 71, 73, 79, 89, 91, 101, 103, 109, 113, 119, 121, 131, 143, 149, 151, 163, 169]),
  (344, 3, [(43, 1)], [3, 7, 13, 25, 31, 37, 55, 61, 67, 73, 91, 97, 103, 121, 151, 157, 163]),
  (346, 1, [(173, 1)], [5, 9, 15, 23, 29, 35, 47, 53, 77, 83, 89, 107, 113, 119, 137, 149, 167]),
  (348, 2, [(3, 1), (29, 1)], [7, 11, 17, 25, 29, 31, 35, 37, 41, 49, 55, 59, 67, 71, 77, 79, 91, 97, 101, 107, 109, 119, 121, 127, 137, 139, 149, 151, 157, 167, 169]),
  (350, 1, [(5, 2), (7, 1)], [3, 9, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 121, 127, 139, 151, 157, 163, 169]),
  (352, 5, [(11, 1)], [3, 5, 11, 15, 29, 35, 41, 53, 59, 71, 83, 89, 101, 113, 119, 131, 143, 173]),
  (354, 1, [(3, 1), (59, 1)], [5, 7, 13, 17, 23, 31, 35, 37, 41, 43, 47, 55, 61, 71, 73, 77, 83, 91, 97, 101, 103, 107, 113, 121, 127, 131, 143, 157, 163, 167, 173]),
  (356, 2, [(89, 1)], [3, 7, 9, 15, 19, 25, 37, 43, 49, 67, 73, 79, 103, 109, 127, 157, 163, 169]),
  (358, 1, [(179, 1)], [5, 9, 11, 17, 35, 41, 47, 59, 77, 89, 101, 107, 119, 131, 137, 149, 167]),
  (360, 3, [(3, 2), (5, 1)], [7, 11, 13, 19, 23, 29, 37, 41, 43, 47, 49, 53, 61, 67, 71, 77, 79, 83, 89, 91, 97, 103, 107, 109, 113, 119, 121, 127, 131, 137, 139, 149, 151, 163, 167, 169, 173, 179])
]

private def chunk8 : List Row :=
[
  (362, 1, [(181, 1)], [3, 9, 13, 15, 25, 31, 43, 49, 55, 73, 79, 91, 109, 121, 139, 151, 163, 169]),
  (364, 2, [(7, 1), (13, 1)], [3, 5, 11, 15, 17, 23, 41, 47, 53, 71, 83, 101, 107, 113, 131, 137, 143, 167, 173]),
  (366, 1, [(3, 1), (61, 1)], [5, 7, 13, 17, 19, 25, 29, 35, 43, 47, 49, 53, 55, 59, 67, 73, 77, 83, 89, 97, 103, 109, 113, 119, 127, 137, 139, 143, 157, 167, 169, 173, 179]),
  (368, 4, [(23, 1)], [7, 9, 15, 19, 31, 37, 49, 55, 61, 79, 91, 97, 121, 127, 139, 157, 169, 181]),
  (370, 1, [(5, 1), (37, 1)], [3, 9, 11, 17, 23, 29, 47, 53, 59, 71, 77, 89, 101, 107, 113, 119, 131, 137, 143, 149, 173, 179]),
  (372, 2, [(3, 1), (31, 1)], [5, 11, 13, 19, 23, 25, 31, 35, 41, 49, 53, 55, 59, 61, 73, 79, 83, 89, 91, 101, 103, 109, 119, 121, 131, 139, 143, 149, 151, 163, 173, 179, 181]),
  (374, 1, [(11, 1), (17, 1)], [7, 13, 15, 25, 37, 43, 55, 61, 67, 91, 97, 103, 121, 127, 151, 163, 181]),
  (376, 3, [(47, 1)], [3, 9, 15, 17, 23, 29, 35, 53, 59, 77, 83, 107, 113, 119, 137, 143, 149, 167, 179]),
  (378, 1, [(3, 3), (7, 1)], [5, 11, 17, 19, 25, 29, 31, 37, 41, 47, 55, 59, 61, 67, 71, 79, 89, 97, 101, 107, 109, 121, 127, 131, 137, 139, 149, 151, 157, 167, 169, 179, 181, 187]),
  (380, 2, [(5, 1), (19, 1)], [3, 7, 13, 19, 31, 43, 49, 61, 67, 73, 91, 97, 103, 109, 127, 139, 151, 157, 169, 181, 187])
]

private def chunk9 : List Row :=
[
  (382, 1, [(191, 1)], [3, 5, 9, 15, 23, 29, 35, 41, 59, 71, 83, 89, 101, 113, 119, 131, 143, 149, 173]),
  (384, 7, [(3, 1)], [5, 7, 11, 17, 23, 25, 31, 35, 37, 43, 47, 53, 61, 67, 71, 73, 77, 91, 101, 103, 107, 113, 121, 127, 131, 137, 143, 151, 157, 163, 173, 187, 191]),
  (386, 1, [(193, 1)], [3, 7, 9, 13, 19, 25, 37, 49, 55, 67, 73, 79, 97, 103, 109, 139, 157, 163, 187]),
  (388, 2, [(97, 1)], [5, 9, 11, 15, 29, 35, 41, 47, 71, 77, 89, 107, 119, 131, 137, 149, 167, 179, 191]),
  (390, 1, [(3, 1), (5, 1), (13, 1)], [7, 11, 13, 17, 23, 29, 31, 37, 41, 43, 49, 53, 59, 67, 71, 73, 77, 79, 83, 91, 97, 101, 107, 109, 113, 119, 121, 127, 137, 139, 143, 149, 151, 157, 163, 167, 169, 179, 181, 191, 193]),
  (392, 3, [(7, 2)], [3, 9, 13, 15, 19, 25, 31, 43, 55, 61, 73, 79, 103, 109, 121, 139, 151, 163, 169, 181, 193]),
  (394, 1, [(197, 1)], [3, 5, 11, 15, 17, 35, 41, 47, 53, 71, 77, 83, 101, 113, 131, 137, 143, 167, 173]),
  (396, 2, [(3, 2), (11, 1)], [5, 7, 13, 17, 19, 23, 29, 35, 37, 43, 47, 49, 55, 59, 73, 77, 79, 83, 89, 97, 103, 107, 113, 119, 127, 139, 143, 149, 157, 163, 167, 169, 173, 187, 197]),
  (398, 1, [(199, 1)], [7, 9, 15, 19, 25, 31, 37, 49, 61, 67, 79, 91, 109, 121, 127, 151, 157, 169, 187]),
  (400, 4, [(5, 2)], [3, 9, 11, 17, 23, 41, 47, 53, 59, 77, 83, 89, 101, 107, 119, 131, 137, 143, 149, 167, 173, 179, 191])
]


private theorem baseRow_ok : checkRow baseRow.1 baseRow.2.1 baseRow.2.2.1 baseRow.2.2.2 = true := by
  rfl

private theorem chunk0_ok :
    checkSeg 200 58 4 3 14 220 60 40 27 13 chunk0 = true := by rfl

private theorem chunk1_ok :
    checkSeg 220 60 40 27 13 240 66 8 3 27 chunk1 = true := by rfl

private theorem chunk2_ok :
    checkSeg 240 66 8 3 27 260 71 48 33 17 chunk2 = true := by rfl

private theorem chunk3_ok :
    checkSeg 260 71 48 33 17 280 75 24 15 18 chunk3 = true := by rfl

private theorem chunk4_ok :
    checkSeg 280 75 24 15 18 300 80 8 3 33 chunk4 = true := by rfl

private theorem chunk5_ok :
    checkSeg 300 80 8 3 33 320 85 4 3 19 chunk5 = true := by rfl

private theorem chunk6_ok :
    checkSeg 320 85 4 3 19 340 88 64 45 20 chunk6 = true := by rfl

private theorem chunk7_ok :
    checkSeg 340 88 64 45 20 360 93 8 3 38 chunk7 = true := by rfl

private theorem chunk8_ok :
    checkSeg 360 93 8 3 38 380 98 72 51 21 chunk8 = true := by rfl

private theorem chunk9_ok :
    checkSeg 380 98 72 51 21 400 102 4 3 23 chunk9 = true := by rfl


theorem OMA.solution : OMA.R_oeis_a223893_R1_H2_R2_H1_R1.H1 := by
  have hR200 : ((range 200).filter fun x => 2 < x ∧ x % 2 = 1 ∧ x ^ 2 < x.minFac ^ 5).card ≤ 58 := by
    let G := (good_c0 ++ good_c1 ++ good_c2 ++ good_c3).toFinset
    have hsub : ((range 200).filter fun x => 2 < x ∧ x % 2 = 1 ∧ x ^ 2 < x.minFac ^ 5) ⊆ G := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      have hgx : isGood x = true := (isGood_iff x (by omega)).mpr hx.2
      simp only [G, List.mem_toFinset, List.mem_append]
      by_cases h50 : x < 50
      · left; left; left; exact checkCover_sound 50 0 good_c0 good_c0_ok x (by omega) (by omega) hgx
      · by_cases h100 : x < 100
        · left; left; right; exact checkCover_sound 50 50 good_c1 good_c1_ok x (by omega) (by omega) hgx
        · by_cases h150 : x < 150
          · left; right; exact checkCover_sound 50 100 good_c2 good_c2_ok x (by omega) (by omega) hgx
          · right; exact checkCover_sound 50 150 good_c3 good_c3_ok x (by omega) (by omega) hgx
    have hlen : (good_c0 ++ good_c1 ++ good_c2 ++ good_c3).length = 58 := by decide
    exact le_trans (Finset.card_le_card hsub) (hlen ▸ List.toFinset_card_le _)
  have hbase := baseRow_ok
  simp only [checkRow, Bool.and_eq_true, beq_iff_eq] at hbase
  have ⟨hA200, hD200⟩ := factors_AD 200 baseRow.2.1 baseRow.2.2.1 hbase.1.1 hbase.1.2
  intro N hlo hhi hNeven
  -- Segment state invariant at start of each 10-row chunk:
  have hst0 : SegState 200 58 4 3 14 :=
    ⟨by decide, hR200, hA200, hD200, ⟨baseRow.2.2.2, hbase.2, rfl⟩⟩
  by_cases hle0 : N ≤ 220
  · exact (checkSeg_sound 200 58 4 3 14 220 60 40 27 13 chunk0 (by omega) hst0 chunk0_ok).1 N hlo hle0 hNeven
  have hst1 : SegState 220 60 40 27 13 :=
    (checkSeg_sound 200 58 4 3 14 220 60 40 27 13 chunk0 (by omega) hst0 chunk0_ok).2
  by_cases hle1 : N ≤ 240
  · exact (checkSeg_sound 220 60 40 27 13 240 66 8 3 27 chunk1 (by omega) hst1 chunk1_ok).1 N (by omega) hle1 hNeven
  have hst2 : SegState 240 66 8 3 27 :=
    (checkSeg_sound 220 60 40 27 13 240 66 8 3 27 chunk1 (by omega) hst1 chunk1_ok).2
  by_cases hle2 : N ≤ 260
  · exact (checkSeg_sound 240 66 8 3 27 260 71 48 33 17 chunk2 (by omega) hst2 chunk2_ok).1 N (by omega) hle2 hNeven
  have hst3 : SegState 260 71 48 33 17 :=
    (checkSeg_sound 240 66 8 3 27 260 71 48 33 17 chunk2 (by omega) hst2 chunk2_ok).2
  by_cases hle3 : N ≤ 280
  · exact (checkSeg_sound 260 71 48 33 17 280 75 24 15 18 chunk3 (by omega) hst3 chunk3_ok).1 N (by omega) hle3 hNeven
  have hst4 : SegState 280 75 24 15 18 :=
    (checkSeg_sound 260 71 48 33 17 280 75 24 15 18 chunk3 (by omega) hst3 chunk3_ok).2
  by_cases hle4 : N ≤ 300
  · exact (checkSeg_sound 280 75 24 15 18 300 80 8 3 33 chunk4 (by omega) hst4 chunk4_ok).1 N (by omega) hle4 hNeven
  have hst5 : SegState 300 80 8 3 33 :=
    (checkSeg_sound 280 75 24 15 18 300 80 8 3 33 chunk4 (by omega) hst4 chunk4_ok).2
  by_cases hle5 : N ≤ 320
  · exact (checkSeg_sound 300 80 8 3 33 320 85 4 3 19 chunk5 (by omega) hst5 chunk5_ok).1 N (by omega) hle5 hNeven
  have hst6 : SegState 320 85 4 3 19 :=
    (checkSeg_sound 300 80 8 3 33 320 85 4 3 19 chunk5 (by omega) hst5 chunk5_ok).2
  by_cases hle6 : N ≤ 340
  · exact (checkSeg_sound 320 85 4 3 19 340 88 64 45 20 chunk6 (by omega) hst6 chunk6_ok).1 N (by omega) hle6 hNeven
  have hst7 : SegState 340 88 64 45 20 :=
    (checkSeg_sound 320 85 4 3 19 340 88 64 45 20 chunk6 (by omega) hst6 chunk6_ok).2
  by_cases hle7 : N ≤ 360
  · exact (checkSeg_sound 340 88 64 45 20 360 93 8 3 38 chunk7 (by omega) hst7 chunk7_ok).1 N (by omega) hle7 hNeven
  have hst8 : SegState 360 93 8 3 38 :=
    (checkSeg_sound 340 88 64 45 20 360 93 8 3 38 chunk7 (by omega) hst7 chunk7_ok).2
  by_cases hle8 : N ≤ 380
  · exact (checkSeg_sound 360 93 8 3 38 380 98 72 51 21 chunk8 (by omega) hst8 chunk8_ok).1 N (by omega) hle8 hNeven
  have hst9 : SegState 380 98 72 51 21 :=
    (checkSeg_sound 360 93 8 3 38 380 98 72 51 21 chunk8 (by omega) hst8 chunk8_ok).2
  by_cases hle9 : N ≤ 400
  · exact (checkSeg_sound 380 98 72 51 21 400 102 4 3 23 chunk9 (by omega) hst9 chunk9_ok).1 N (by omega) hle9 hNeven
  omega
