import OMAReductions.R_oeis_a375552_R1_H2_R1_H1_R1

/-
Direct proof of `oeis-a375552.R1.H2.R1.H1.R1.H1`:
for every `n ≤ 300`, exhibits a prime `q ≤ 139` such that `cat (Nat.nth Nat.Prime n + q) q`
is prime (max concatenated value `558,139`). Certifies `Nat.nth Nat.Prime n = (psOf 2000)[n]`
via `Nat.nth_count` and verifies all 301 witnesses with `decide +kernel`.
-/

open OMA.S_oeis_a375552

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 2) fuel

private theorem noDivFrom_sound (n : ℕ) : ∀ (fuel d : ℕ),
    noDivFrom n d fuel = true → 2 ≤ d → d % 2 = 1 → n < (d + 2 * fuel) ^ 2 →
    ∀ m : ℕ, d ≤ m → m * m ≤ n → m % 2 = 1 → ¬ m ∣ n
  | 0, d, _, _, _, hbd, m, hdm, hmsq, _ => by nlinarith
  | fuel + 1, d, h, hd2, hdodd, hbd, m, hdm, hmsq, hmodd => by
    unfold noDivFrom at h
    split_ifs at h with h1 h2
    · nlinarith
    · by_cases heq : m = d
      · subst heq
        intro hdvd
        have hmod : n % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp only [beq_iff_eq] at h2
        exact h2 hmod
      · exact noDivFrom_sound n fuel (d + 2) h (by omega) (by omega)
          (by
            have h' : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
            rw [h']
            exact hbd)
          m (by omega) hmsq hmodd

private theorem noDivFrom_complete (n : ℕ) (hn : n.Prime) : ∀ (fuel d : ℕ),
    2 ≤ d → noDivFrom n d fuel = true
  | 0, _, _ => rfl
  | fuel + 1, d, hd2 => by
    unfold noDivFrom
    split_ifs with h1 h2
    · rfl
    · exfalso
      simp only [beq_iff_eq] at h2
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h2
      rcases hn.eq_one_or_self_of_dvd d hdvd with h | h
      · omega
      · subst h; nlinarith
    · exact noDivFrom_complete n hn fuel (d + 2) (by omega)

private def isPrimeFuel (fuel n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else noDivFrom n 3 fuel

private theorem isPrimeFuel_sound {fuel n : ℕ} (hn : n < (3 + 2 * fuel) ^ 2)
    (h : isPrimeFuel fuel n = true) : n.Prime := by
  unfold isPrimeFuel at h
  split_ifs at h with hlt h2 hev
  · simp only [beq_iff_eq] at h2; subst h2; decide
  · have hne1 : n ≠ 1 := by omega
    have hodd : n % 2 = 1 := by simp only [beq_iff_eq] at hev; omega
    by_contra hnp
    have hmf := Nat.minFac_prime hne1
    have hdvd := Nat.minFac_dvd n
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_ne2 : n.minFac ≠ 2 := by
      intro heq
      rw [heq] at hdvd
      omega
    have hmf_ge3 : 3 ≤ n.minFac := by
      have := hmf.two_le
      omega
    have hmf_odd : n.minFac % 2 = 1 := by
      rcases hmf.eq_two_or_odd with h2' | hodd'
      · exact False.elim (hmf_ne2 h2')
      · exact hodd'
    exact noDivFrom_sound n fuel 3 h (by omega) (by omega) hn
      n.minFac hmf_ge3 (by simpa [sq] using hsq) hmf_odd hdvd

private theorem isPrimeFuel_complete {fuel n : ℕ} (hn : n.Prime) :
    isPrimeFuel fuel n = true := by
  unfold isPrimeFuel
  split_ifs with hlt h2 hev
  · have := hn.two_le; omega
  · rfl
  · exfalso
    simp only [beq_iff_eq] at h2 hev
    have hdvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero hev
    rcases hn.eq_one_or_self_of_dvd 2 hdvd with h | h
    · omega
    · exact h2 h.symm
  · exact noDivFrom_complete n hn fuel 3 (by omega)

private theorem isPrimeSmall_iff {n : ℕ} (hn : n < 2000) :
    isPrimeFuel 25 n = true ↔ n.Prime :=
  ⟨isPrimeFuel_sound (by omega), isPrimeFuel_complete⟩

private def psOf (M : ℕ) : List ℕ :=
  (List.range M).filter (isPrimeFuel 25)

private theorem psOf_pairwise (M : ℕ) : (psOf M).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private theorem psOf_lt (M : ℕ) {p : ℕ} (hp : p ∈ psOf M) : p < M := by
  simp only [psOf, List.mem_filter, List.mem_range] at hp
  exact hp.1

private theorem psOf_prime (M : ℕ) (hM : M ≤ 2000) {p : ℕ} (hp : p ∈ psOf M) : p.Prime := by
  simp only [psOf, List.mem_filter, List.mem_range] at hp
  exact (isPrimeSmall_iff (by omega)).mp hp.2

private theorem psOf_mem_iff (M : ℕ) (hM : M ≤ 2000) {p : ℕ} (hpM : p < M) :
    p ∈ psOf M ↔ p.Prime := by
  simp only [psOf, List.mem_filter, List.mem_range, hpM, true_and]
  exact isPrimeSmall_iff (by omega)

private theorem psOf_strictMono (M : ℕ) {i j : ℕ} (hi : i < (psOf M).length)
    (hj : j < (psOf M).length) (hij : i < j) : (psOf M)[i] < (psOf M)[j] :=
  List.pairwise_iff_getElem.mp (psOf_pairwise M) i j hi hj hij

private theorem psOf_count (M : ℕ) (hM : M ≤ 2000) {k : ℕ} (hk : k < (psOf M).length) :
    Nat.count Nat.Prime (psOf M)[k] = k := by
  rw [Nat.count_eq_card_filter_range]
  have hpk : (psOf M)[k] < M := psOf_lt M (List.getElem_mem hk)
  have hbij : ((Finset.range (psOf M)[k]).filter Nat.Prime).card = (Finset.range k).card := by
    symm
    refine Finset.card_nbij (fun i => if hi : i < (psOf M).length then (psOf M)[i] else 0) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_range] at hi
      have hil : i < (psOf M).length := lt_trans hi hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, dif_pos hil]
      exact ⟨psOf_strictMono M hil hk hi, psOf_prime M hM (List.getElem_mem hil)⟩
    · intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      have hil : i < (psOf M).length := lt_trans hi hk
      have hjl : j < (psOf M).length := lt_trans hj hk
      dsimp only at heq
      rw [dif_pos hil, dif_pos hjl] at heq
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim (ne_of_lt (psOf_strictMono M hil hjl hlt) heq)
      · rfl
      · exact False.elim (ne_of_gt (psOf_strictMono M hjl hil hgt) heq)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp
      have hpM : p < M := lt_trans hp.1 hpk
      have hmem : p ∈ psOf M := (psOf_mem_iff M hM hpM).mpr hp.2
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hik : i < k := by
        by_contra hge
        have hki : k ≤ i := by omega
        rcases eq_or_lt_of_le hki with rfl | hlt
        · exact lt_irrefl _ hp.1
        · exact absurd hp.1 (not_lt_of_gt (psOf_strictMono M hk hi hlt))
      exact ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr hik), by dsimp only; rw [dif_pos hi]⟩
  rw [hbij, Finset.card_range]

private theorem nth_prime_eq_psOf (M : ℕ) (hM : M ≤ 2000) {k : ℕ} (hk : k < (psOf M).length) :
    Nat.nth Nat.Prime k = (psOf M)[k] := by
  have hp : (psOf M)[k].Prime := psOf_prime M hM (List.getElem_mem hk)
  have hcnt := psOf_count M hM hk
  have h := Nat.nth_count hp
  rwa [hcnt] at h

private def okPair (p q : ℕ) : Bool :=
  decide (q < 2000) && isPrimeFuel 25 q &&
  decide (cat (p + q) q < 580000) && isPrimeFuel 380 (cat (p + q) q)

private theorem okPair_sound {p q : ℕ} (h : okPair p q = true) :
    q.Prime ∧ (cat (p + q) q).Prime := by
  simp only [okPair, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hqlt, hqP⟩, hclt⟩, hcP⟩
  exact ⟨isPrimeFuel_sound (by omega) hqP, isPrimeFuel_sound (by omega) hcP⟩

private def checkZip : List ℕ → List ℕ → Bool
  | _, [] => true
  | [], _ :: _ => false
  | p :: ps, q :: qs => okPair p q && checkZip ps qs

private theorem checkZip_sound : ∀ (ps qs : List ℕ) (i : ℕ),
    checkZip ps qs = true → i < qs.length →
    ∃ (hi : i < ps.length), ∃ q : ℕ, q.Prime ∧ (cat (ps[i] + q) q).Prime
  | _, [], _, _, hi => by simp at hi
  | [], _ :: _, _, h, _ => by simp [checkZip] at h
  | p :: ps, q :: qs, 0, h, _ => by
    simp only [checkZip, Bool.and_eq_true] at h
    exact ⟨Nat.zero_lt_succ _, q, okPair_sound h.1⟩
  | p :: ps, q :: qs, i + 1, h, hi => by
    simp only [checkZip, Bool.and_eq_true] at h
    simp only [List.length_cons] at hi
    obtain ⟨hip, q', hq'⟩ := checkZip_sound ps qs i h.2 (by omega)
    exact ⟨Nat.succ_lt_succ hip, q', hq'⟩

private def qs0 : List ℕ := [
  3, 7, 3, 3, 19, 3, 31, 3, 3, 7, 11, 17, 3, 3, 3,
  3, 13, 3, 29, 3, 23, 3, 3, 7, 41, 7, 3, 3, 3, 3,
  3, 31, 7, 3, 3, 3, 11, 3, 7, 19, 3, 11, 7, 11, 3,
  11, 3, 23, 7, 47, 19, 3, 23, 3, 7, 3, 7, 11, 3, 3,
  11, 3, 23, 7, 3, 3, 3, 29, 7, 11, 7, 3, 11, 23, 3,
  3, 3, 3, 13, 23, 139, 3, 61, 3, 3, 3, 3, 3, 3, 3,
  3, 31, 3, 3, 3, 7, 7, 37, 11, 3, 3, 7, 37, 37, 3,
  17, 3, 7, 7, 3, 17, 3, 3, 17, 3, 13, 53, 7, 3, 13,
  11, 3, 3, 3, 47, 3, 17, 19, 29, 11, 11, 7, 41, 3, 3,
  3, 67, 11, 13, 3, 23, 3, 3, 31, 11, 3, 3, 7, 3, 3,
  3
]

private def qs1 : List ℕ := [
  7, 3, 19, 3, 7, 59, 3, 3, 13, 7, 43, 23, 3, 3, 7,
  89, 11, 59, 3, 3, 3, 3, 41, 41, 7, 47, 7, 3, 3, 3,
  7, 23, 3, 43, 13, 17, 59, 17, 7, 11, 19, 3, 7, 3, 7,
  3, 3, 3, 3, 3, 3, 23, 11, 19, 37, 3, 7, 3, 11, 3,
  3, 3, 3, 7, 29, 11, 7, 31, 3, 23, 23, 31, 47, 3, 3,
  7, 3, 3, 3, 3, 11, 17, 3, 11, 7, 3, 61, 13, 7, 3,
  11, 23, 11, 7, 7, 23, 7, 3, 7, 29, 7, 3, 11, 31, 3,
  11, 11, 7, 3, 41, 3, 17, 3, 7, 17, 3, 19, 17, 13, 3,
  11, 23, 3, 23, 3, 3, 3, 3, 3, 7, 11, 3, 11, 17, 3,
  17, 3, 11, 37, 7, 13, 3, 7, 41, 31, 3, 3, 7, 11, 3
]

private theorem ok0 : checkZip (psOf 2000) qs0 = true := by decide +kernel
private theorem ok1 : checkZip ((psOf 2000).drop 151) qs1 = true := by decide +kernel
private theorem len0 : qs0.length = 151 := by decide +kernel
private theorem len1 : qs1.length = 150 := by decide +kernel

private theorem getElem_drop_eq {α : Type*} (L : List α) {k n : ℕ}
    (h1 : n - k < (L.drop k).length) (h2 : n < L.length) (hk : k ≤ n) :
    (L.drop k)[n - k] = L[n] := by
  rw [List.getElem_drop]
  congr 1
  omega

theorem OMA.solution : OMA.R_oeis_a375552_R1_H2_R1_H1_R1.H1 := by
  intro n hle
  by_cases h0 : n < 151
  · obtain ⟨hn, q, hq⟩ := checkZip_sound (psOf 2000) qs0 n ok0 (by rw [len0]; omega)
    rw [nth_prime_eq_psOf 2000 (le_refl _) hn]
    exact ⟨q, hq⟩
  · obtain ⟨hdrop, q, hq⟩ := checkZip_sound ((psOf 2000).drop 151) qs1 (n - 151) ok1
      (by rw [len1]; omega)
    have hn : n < (psOf 2000).length := by
      rw [List.length_drop] at hdrop
      omega
    have hget := getElem_drop_eq (psOf 2000) hdrop hn (by omega)
    rw [hget] at hq
    rw [nth_prime_eq_psOf 2000 (le_refl _) hn]
    exact ⟨q, hq⟩
