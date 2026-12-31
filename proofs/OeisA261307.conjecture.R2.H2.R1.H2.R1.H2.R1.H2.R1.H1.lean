import OMAReductions.R_OeisA261307_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
The unique zero of OeisA261307.a in (600, 1200] is m = 899, where the
excursion reaches the prime potential 48817 after 8 nonunit jumps with
height 5928, violating (u k)^2 < b k for all k <= 8 and allowing no 9th jump.
-/

namespace OMA.A261307Range1200

open OeisA261307 OMA.R_OeisA261307_conjecture_R2

private def coprimeRange (lo hi B : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun t => Nat.gcd (lo + 1 + t) B == 1)

private lemma coprimeRange_spec {lo hi B : ℕ} (h : coprimeRange lo hi B = true) :
    ∀ z, lo < z → z ≤ hi → Nat.gcd z B = 1 := by
  intro z hlo hhi
  have hmem : z - (lo + 1) ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp h (z - (lo + 1)) hmem
  simp only [beq_iff_eq] at hall
  rwa [show lo + 1 + (z - (lo + 1)) = z by omega] at hall

private lemma cr0 : coprimeRange 6262 6299 50399 = true := by decide +kernel
private lemma cr1 : coprimeRange 6149 6161 49699 = true := by decide +kernel
private lemma cr2 : coprimeRange 6135 6136 49615 = true := by decide +kernel
private lemma cr3 : coprimeRange 6129 6130 49587 = true := by decide +kernel
private lemma cr4 : coprimeRange 6052 6126 49573 = true := by decide +kernel
private lemma cr5 : coprimeRange 5961 5963 48957 = true := by decide +kernel
private lemma cr6 : coprimeRange 5950 5958 48943 = true := by decide +kernel
private lemma cr7 : coprimeRange 5931 5933 48831 = true := by decide +kernel
private lemma hp48817 : Nat.Prime 48817 := by norm_num

private theorem countdown (m : ℕ) (lo : 119 ≤ m) (hi : m ≤ 899) :
    a m = 899 - m := by
  have start : a 119 = 780 := by decide +kernel
  have hp : Nat.Prime (7 * (119 + a 119) + 6) := by
    rw [start]
    norm_num
  have h := prime_run 119 (m - 119) (by decide) (by omega) hp
  rw [show 119 + (m - 119) = m by omega, start] at h
  omega

private lemma hop_seg {n A K D : ℕ} (hn : 0 < n) (ha : a n = A) (hK : K ≤ A)
    (hfree : coprimeRange (A - K) A (7 * (n + A) + 6) = true)
    (hD : Nat.gcd (A - K) (7 * (n + K) + 6) = D) (hpos : 0 < A - K) :
    (∀ m, n ≤ m → m ≤ n + K → 0 < a m) ∧ a (n + K + 1) = A - K - D := by
  have hrun : ∀ k ≤ K, a (n + k) = A - k := by
    intro k hk
    have := unit_run n k hn (by omega) (by
      rw [ha]
      intro x hlo hhi
      exact coprimeRange_spec hfree x (by omega) hhi)
    omega
  refine ⟨fun m hlo hhi => ?_, ?_⟩
  · have := hrun (m - n) (by omega)
    rw [show n + (m - n) = m by omega] at this
    omega
  · have haK : a (n + K) = A - K := hrun K le_rfl
    rw [positive_step (n + K) (by omega) (by omega), haK, hD]

private theorem pos_after_899 (m : ℕ) (lo : 899 < m) (hi : m ≤ 1200) : 0 < a m := by
  have h899 : a 899 = 0 := countdown 899 (by omega) (by omega)
  have h900 : a 900 = 6299 := restart_value 899 (by omega) h899
  obtain ⟨p0, h938⟩ := hop_seg (n := 900) (A := 6299) (K := 37) (D := 101)
    (by omega) h900 (by omega) cr0 (by decide) (by omega)
  obtain ⟨p1, h951⟩ := hop_seg (n := 938) (A := 6161) (K := 12) (D := 13)
    (by omega) h938 (by omega) cr1 (by decide) (by omega)
  obtain ⟨p2, h953⟩ := hop_seg (n := 951) (A := 6136) (K := 1) (D := 5)
    (by omega) h951 (by omega) cr2 (by decide) (by omega)
  obtain ⟨p3, h955⟩ := hop_seg (n := 953) (A := 6130) (K := 1) (D := 3)
    (by omega) h953 (by omega) cr3 (by decide) (by omega)
  obtain ⟨p4, h1030⟩ := hop_seg (n := 955) (A := 6126) (K := 74) (D := 89)
    (by omega) h955 (by omega) cr4 (by decide) (by omega)
  obtain ⟨p5, h1033⟩ := hop_seg (n := 1030) (A := 5963) (K := 2) (D := 3)
    (by omega) h1030 (by omega) cr5 (by decide) (by omega)
  obtain ⟨p6, h1042⟩ := hop_seg (n := 1033) (A := 5958) (K := 8) (D := 17)
    (by omega) h1033 (by omega) cr6 (by decide) (by omega)
  obtain ⟨p7, h1045⟩ := hop_seg (n := 1042) (A := 5933) (K := 2) (D := 3)
    (by omega) h1042 (by omega) cr7 (by decide) (by omega)
  by_cases c0 : m ≤ 937
  · exact p0 m (by omega) c0
  by_cases c1 : m ≤ 950
  · exact p1 m (by omega) c1
  by_cases c2 : m ≤ 952
  · exact p2 m (by omega) c2
  by_cases c3 : m ≤ 954
  · exact p3 m (by omega) c3
  by_cases c4 : m ≤ 1029
  · exact p4 m (by omega) c4
  by_cases c5 : m ≤ 1032
  · exact p5 m (by omega) c5
  by_cases c6 : m ≤ 1041
  · exact p6 m (by omega) c6
  by_cases c7 : m ≤ 1044
  · exact p7 m (by omega) c7
  have hpr := prime_run 1045 (m - 1045) (by omega) (by rw [h1045]; omega)
    (by rw [h1045]; exact hp48817)
  rw [show 1045 + (m - 1045) = m by omega, h1045] at hpr
  omega

private lemma step_contra {u b d : ℕ → ℕ} {j k U B : ℕ} (Z D U' B' : ℕ)
    (hstep : ∀ i < k, 1 < d i ∧ u (i+1) + d i ≤ u i ∧
      b (i+1) + 7*(d i-1) = b i ∧ d i = Nat.gcd (u (i+1) + d i) (b i) ∧
      ∀ z, u (i+1) + d i < z → z ≤ u i → Nat.gcd z (b i) = 1)
    (hsq : (u k)^2 < b k)
    (hge : j ≤ k) (hu : u j = U) (hb : b j = B)
    (hnsq : B ≤ U ^ 2)
    (hZle : Z ≤ U) (hD : Nat.gcd Z B = D) (hD1 : 1 < D)
    (hfree : coprimeRange Z U B = true)
    (hU' : U' + D = Z) (hB' : B' + 7 * (D - 1) = B) :
    j + 1 ≤ k ∧ u (j+1) = U' ∧ b (j+1) = B' := by
  have hjk : j < k := by
    by_contra hlt
    have hkj : k = j := by omega
    rw [hkj, hu, hb] at hsq
    omega
  obtain ⟨hd1, hle, hbeq, hdeq, hcop⟩ := hstep j hjk
  rw [hu] at hle hcop
  rw [hb] at hbeq hdeq hcop
  have hZeq : u (j+1) + d j = Z := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hcop Z hlt hZle
      omega
    · have := coprimeRange_spec hfree (u (j+1) + d j) hgt hle
      omega
  rw [hZeq] at hdeq
  exact ⟨hjk, by omega, by omega⟩

end OMA.A261307Range1200

open OMA.A261307Range1200 in
theorem OMA.solution : OMA.R_OeisA261307_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m q S k hlo hhi _ hz hq _ _ u b d hu0 hb0 hstep _ _ hsq _ _ _
  have hm899 : m = 899 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [countdown m (by omega) (by omega)] at hz
      omega
    · have := pos_after_899 m hgt hhi
      omega
  subst hm899
  have hq' : q = 6299 := by omega
  subst hq'
  have hb0' : b 0 = 50399 := by omega
  obtain ⟨k1, hu1, hb1⟩ := step_contra 6262 101 6161 49699 hstep hsq (Nat.zero_le k) hu0 hb0'
    (by decide) (by decide) (by decide) (by decide) cr0 (by decide) (by decide)
  obtain ⟨k2, hu2, hb2⟩ := step_contra 6149 13 6136 49615 hstep hsq k1 hu1 hb1
    (by decide) (by decide) (by decide) (by decide) cr1 (by decide) (by decide)
  obtain ⟨k3, hu3, hb3⟩ := step_contra 6135 5 6130 49587 hstep hsq k2 hu2 hb2
    (by decide) (by decide) (by decide) (by decide) cr2 (by decide) (by decide)
  obtain ⟨k4, hu4, hb4⟩ := step_contra 6129 3 6126 49573 hstep hsq k3 hu3 hb3
    (by decide) (by decide) (by decide) (by decide) cr3 (by decide) (by decide)
  obtain ⟨k5, hu5, hb5⟩ := step_contra 6052 89 5963 48957 hstep hsq k4 hu4 hb4
    (by decide) (by decide) (by decide) (by decide) cr4 (by decide) (by decide)
  obtain ⟨k6, hu6, hb6⟩ := step_contra 5961 3 5958 48943 hstep hsq k5 hu5 hb5
    (by decide) (by decide) (by decide) (by decide) cr5 (by decide) (by decide)
  obtain ⟨k7, hu7, hb7⟩ := step_contra 5950 17 5933 48831 hstep hsq k6 hu6 hb6
    (by decide) (by decide) (by decide) (by decide) cr6 (by decide) (by decide)
  obtain ⟨k8, hu8, hb8⟩ := step_contra 5931 3 5928 48817 hstep hsq k7 hu7 hb7
    (by decide) (by decide) (by decide) (by decide) cr7 (by decide) (by decide)
  change 8 ≤ k at k8
  change u 8 = 5928 at hu8
  change b 8 = 48817 at hb8
  rcases eq_or_lt_of_le k8 with rfl | h8k
  · rw [hb8]
    exact hp48817
  · obtain ⟨hd1, hle, _, hdeq, _⟩ := hstep 8 h8k
    rw [hu8] at hle
    rw [hb8] at hdeq
    have hdvd : d 8 ∣ 48817 := hdeq ▸ Nat.gcd_dvd_right _ 48817
    rcases (Nat.dvd_prime hp48817).mp hdvd with h1 | h2 <;> omega
