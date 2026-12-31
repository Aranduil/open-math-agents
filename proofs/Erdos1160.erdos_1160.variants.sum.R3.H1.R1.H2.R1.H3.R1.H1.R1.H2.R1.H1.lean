import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

theorem check_all : ∀ n < 101, n % 2 = 1 → 1 < n → ((List.range (n+1)).any fun p => decide (n % p = 0) && decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || decide (p % d ≠ 0)) && (List.range (n+1)).all (fun m => decide (m = 0) || decide (n % m ≠ 0) || decide (m % p ≠ 1) || decide (m = 1))) = true := by
  decide +kernel

theorem exists_prime_of_check (n : ℕ) (hn : 0 < n) (h : ((List.range (n+1)).any fun p => decide (n % p = 0) && decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || decide (p % d ≠ 0)) && (List.range (n+1)).all (fun m => decide (m = 0) || decide (n % m ≠ 0) || decide (m % p ≠ 1) || decide (m = 1))) = true) : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ m : ℕ, m ∣ n → m % p = 1 → m = 1 := by
  obtain ⟨p, hp, hP⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hP
  obtain ⟨⟨⟨hnp, h2p⟩, hprime⟩, hall⟩ := hP
  refine ⟨p, Nat.prime_def_lt.mpr ⟨h2p, fun d hd hdp => ?_⟩, Nat.dvd_of_mod_eq_zero hnp, fun m hm hm1 => ?_⟩
  · rcases hprime d hd with h | h
    · interval_cases d
      · rw [zero_dvd_iff] at hdp
        omega
      · rfl
    · exact absurd (Nat.mod_eq_zero_of_dvd hdp) h
  · have hmle : m ≤ n := Nat.le_of_dvd hn hm
    rcases hall m (by omega) with ((h | h) | h) | h
    · simp [h] at hm1
    · exact absurd (Nat.mod_eq_zero_of_dvd hm) h
    · exact absurd hm1 h
    · exact h

theorem solvable_of_sylow_card_one {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime) (hdvd : p ∣ Nat.card G) (hsimple : ∀ N : Subgroup G, N.Normal → N = ⊥ ∨ N = ⊤) (h1 : ∀ m : ℕ, m ∣ Nat.card G → m % p = 1 → m = 1) : Group.IsSolvable G := by
  haveI := Fact.mk hp
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hcard : Nat.card (Sylow p G) = 1 := by
    apply h1
    · rw [Sylow.card_eq_index_normalizer P]
      exact Subgroup.index_dvd_card _
    · have h := card_sylow_modEq_one (p := p) (G := G)
      unfold Nat.ModEq at h
      rw [h]
      exact Nat.mod_eq_of_lt hp.one_lt
  haveI hsub : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hcard).1
  have hnorm : (P : Subgroup G).Normal := by
    first
      | exact Sylow.normal_of_subsingleton P
      | exact P.normal_of_subsingleton
      | (haveI := Sylow.characteristic_of_subsingleton (p := p) P; infer_instance)
  rcases hsimple _ hnorm with hb | ht
  · exfalso
    have hnd : ¬ p ∣ (P : Subgroup G).index := by
      first
        | exact P.not_dvd_index
        | exact Sylow.not_dvd_index (P := P)
    apply hnd
    rw [hb, Subgroup.index_bot]
    exact hdvd
  · have hpg : IsPGroup p G := by
      intro g
      obtain ⟨k, hk⟩ := P.isPGroup' ⟨g, by rw [ht]; exact Subgroup.mem_top g⟩
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩
    haveI := hpg.isNilpotent
    infer_instance

theorem solvable_of_card_one {G : Type*} [Group G] (h : Nat.card G = 1) : Group.IsSolvable G := by
  haveI := (Nat.card_eq_one_iff_unique.mp h).1
  infer_instance

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro G hle hodd hs
  have hpos : 0 < Nat.card G := by
    obtain ⟨k, hk⟩ := hodd
    omega
  haveI : Finite G := Nat.finite_of_card_ne_zero hpos.ne'
  rcases Nat.lt_or_ge 1 (Nat.card G) with h1 | h1
  · obtain ⟨p, hp, hpd, hm⟩ := exists_prime_of_check (Nat.card G) hpos
      (check_all _ (by omega) (Nat.odd_iff.mp hodd) h1)
    exact solvable_of_sylow_card_one p hp hpd hs hm
  · exact solvable_of_card_one (by omega)
