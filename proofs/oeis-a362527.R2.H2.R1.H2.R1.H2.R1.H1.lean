import OMAReductions.R_oeis_a362527_R2_H2_R1_H2_R1_H2_R1

namespace OMA.A362527Gap1200

private def oddPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def tdList (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => Nat.blt n (p * p) || (!Nat.beq (n % p) 0 && tdList n ps)

private def isOddPrime (n : ℕ) : Bool :=
  Nat.ble 3 n && tdList n oddPrimes

private lemma oddPrimes_pw : oddPrimes.Pairwise (· ≤ ·) := by decide +kernel

private lemma odd_prime_mem {m : ℕ} (hm : m.Prime) (hm2 : m ≠ 2) (hlt : m < 100) :
    m ∈ oddPrimes := by
  have hchk : (List.range 100).all (fun d => Nat.blt d 3 || oddPrimes.any (fun p => Nat.beq d p) ||
      [2, 3, 5, 7].any (fun k => Nat.blt k d && Nat.beq (d % k) 0)) = true := by decide +kernel
  have h := List.all_eq_true.mp hchk m (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Nat.blt_eq, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with (h3 | ⟨p, hp, rfl⟩) | ⟨k, hk, hkd, hmod⟩
  · have := hm.two_le; omega
  · exact hp
  · exfalso
    rcases hm.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · simp at hk
    · omega

private lemma tdList_sound {n m : ℕ} (hsq : m * m ≤ n) :
    ∀ ps : List ℕ, ps.Pairwise (· ≤ ·) → m ∈ ps → tdList n ps = true → n % m ≠ 0
  | [], _, hmem, _ => by cases hmem
  | p :: ps, hpw, hmem, htd => by
    simp only [tdList, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, Bool.not_eq_true'] at htd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rcases htd with hlt | ⟨hne, _⟩
      · omega
      · intro h0; simp [h0] at hne
    · have hp_le_m : p ≤ m := (List.pairwise_cons.mp hpw).1 m hmem'
      rcases htd with hlt | ⟨_, htd'⟩
      · exact absurd (le_trans (Nat.mul_le_mul hp_le_m hp_le_m) hsq) (by omega)
      · exact tdList_sound hsq ps (List.pairwise_cons.mp hpw).2 hmem' htd'

private lemma isOddPrime_sound {j : ℕ} (hj : j < 4900) (h : isOddPrime (2 * j + 1) = true) :
    (2 * j + 1).Prime := by
  simp only [isOddPrime, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h3, htd⟩ := h
  by_contra hnp
  set n := 2 * j + 1
  have hn_lt : n < 10000 := by omega
  have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hm_sq' : n.minFac * n.minFac ≤ n := by nlinarith
  have hm_lt100 : n.minFac < 100 := by nlinarith
  have hm_ne2 : n.minFac ≠ 2 := by
    intro h2
    have hdvd : 2 ∣ n := h2 ▸ Nat.minFac_dvd n
    omega
  have hmem := odd_prime_mem hm_prime hm_ne2 hm_lt100
  exact tdList_sound hm_sq' oddPrimes oddPrimes_pw hmem htd
    (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def cnt (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => cnt a l + if isOddPrime (2 * (a + l) + 1) then 1 else 0

private lemma cnt_eq (a : ℕ) : ∀ l,
    cnt a l = Nat.count (fun j => isOddPrime (2 * (a + j) + 1) = true) l
  | 0 => by simp [cnt]
  | l + 1 => by
    simp [cnt, Nat.count_succ, cnt_eq a l]

private lemma step {a c l d x e : ℕ}
    (h : Nat.count (fun j => isOddPrime (2 * j + 1) = true) a = c)
    (h2 : cnt a l = d) (hx : a + l = x) (he : c + d = e) :
    Nat.count (fun j => isOddPrime (2 * j + 1) = true) x = e := by
  rw [← hx, ← he, Nat.count_add, h, ← h2, cnt_eq]

private lemma c0 : Nat.count (fun j => isOddPrime (2 * j + 1) = true) 0 = 0 := Nat.count_zero _
private lemma c1 : Nat.count (fun j => isOddPrime (2 * j + 1) = true) 980 = 296 :=
  step (l := 980) (d := 296) c0 (by decide +kernel) rfl rfl
private lemma c2 : Nat.count (fun j => isOddPrime (2 * j + 1) = true) 1960 = 542 :=
  step (l := 980) (d := 246) c1 (by decide +kernel) rfl rfl
private lemma c3 : Nat.count (fun j => isOddPrime (2 * j + 1) = true) 2940 = 773 :=
  step (l := 980) (d := 231) c2 (by decide +kernel) rfl rfl
private lemma c4 : Nat.count (fun j => isOddPrime (2 * j + 1) = true) 3920 = 989 :=
  step (l := 980) (d := 216) c3 (by decide +kernel) rfl rfl
private lemma c5 : Nat.count (fun j => isOddPrime (2 * j + 1) = true) 4900 = 1207 :=
  step (l := 980) (d := 218) c4 (by decide +kernel) rfl rfl

private lemma count_ge : 1201 ≤ Nat.count Nat.Prime 9800 := by
  have hcard : ((Finset.range 4900).filter (fun j => isOddPrime (2 * j + 1) = true)).card = 1207 := by
    rw [← Nat.count_eq_card_filter_range]; exact c5
  have hinj : Set.InjOn (fun j => 2 * j + 1)
      ↑((Finset.range 4900).filter (fun j => isOddPrime (2 * j + 1) = true)) := by
    intro x _ y _ h; dsimp at h; omega
  have hsub : ((Finset.range 4900).filter (fun j => isOddPrime (2 * j + 1) = true)).image
      (fun j => 2 * j + 1) ⊆ (Finset.range 9800).filter Nat.Prime := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, isOddPrime_sound hj.1 hj.2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, hcard] at hle
  have hcnt : ((Finset.range 9800).filter Nat.Prime).card = Nat.count Nat.Prime 9800 := by
    convert (Nat.count_eq_card_filter_range Nat.Prime 9800).symm
  omega

end OMA.A362527Gap1200

open OMA.A362527Gap1200 in
theorem OMA.solution : OMA.R_oeis_a362527_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro k s _ hk hgap hbig _ _
  exfalso
  have hinf := Nat.infinite_setOfPred_prime
  have hpk_lt : Nat.nth Nat.Prime k < 9800 := by
    by_contra hge
    have hge' : 9800 ≤ Nat.nth Nat.Prime k := by omega
    have h1 := Nat.count_monotone Nat.Prime hge'
    rw [Nat.count_nth_of_infinite hinf] at h1
    have := count_ge
    omega
  have key : ∀ q, q.Prime → Nat.nth Nat.Prime k < q → Nat.nth Nat.Prime (k + 1) ≤ q := by
    intro q hq h
    by_contra! h'
    exact absurd (Nat.le_nth_of_lt_nth_succ h' hq) (by omega)
  rcases lt_or_ge (Nat.nth Nat.Prime k) 2039 with h1 | h1
  · have := key 2039 (by norm_num) h1; omega
  rcases lt_or_ge (Nat.nth Nat.Prime k) 4079 with h2 | h2
  · have := key 4079 (by norm_num) h2; omega
  rcases lt_or_ge (Nat.nth Nat.Prime k) 6113 with h3 | h3
  · have := key 6113 (by norm_num) h3; omega
  rcases lt_or_ge (Nat.nth Nat.Prime k) 8147 with h4 | h4
  · have := key 8147 (by norm_num) h4; omega
  · have := key 10181 (by norm_num) (by omega); omega
