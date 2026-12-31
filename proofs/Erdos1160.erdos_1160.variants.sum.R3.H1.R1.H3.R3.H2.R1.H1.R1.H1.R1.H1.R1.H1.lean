import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1

theorem odd_check_b : (List.range 101).all (fun n => if n % 2 = 1 ∧ 1 < n then ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ).any (fun p => n % p == 0 && (List.range (n + 1)).all (fun d => !(n % d == 0 && d % p == 1) || d == 1)) else true) = true := by
  decide +kernel

theorem odd_check (n : ℕ) (hn : n < 101) (hodd : n % 2 = 1) (h1 : 1 < n) : ∃ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ), n % p = 0 ∧ ∀ d < n + 1, n % d = 0 → d % p = 1 → d = 1 := by
  have h := List.all_eq_true.mp odd_check_b n (List.mem_range.mpr hn)
  try beta_reduce at h
  rw [if_pos (show n % 2 = 1 ∧ 1 < n from ⟨hodd, h1⟩)] at h
  obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp h
  try beta_reduce at hb
  rw [Bool.and_eq_true, beq_iff_eq] at hb
  refine ⟨p, hp, hb.1, fun d hd hnd hdp => ?_⟩
  have := List.all_eq_true.mp hb.2 d (List.mem_range.mpr hd)
  simpa [hnd, hdp] using this

theorem small_primes_prime {p : ℕ} (h : p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ)) : p.Prime := by
  simp at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem sylow_normal_of_dvd_cond {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hd : ∀ d, d ∣ Nat.card G → d % p = 1 → d = 1) : (P : Subgroup G).Normal := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hmod : Nat.card (Sylow p G) ≡ 1 [MOD p] := by
    first
    | exact card_sylow_modEq_one p G
    | exact card_sylow_modEq_one (p := p) (G := G)
    | exact card_sylow_modEq_one
  have hdvd : Nat.card (Sylow p G) ∣ Nat.card G := by
    first
    | exact (Sylow.card_dvd_index P).trans (Subgroup.index_dvd_card _)
    | exact P.card_dvd_index.trans (Subgroup.index_dvd_card _)
    | exact (Sylow.card_dvd_index P).trans (Subgroup.index_dvd_card (P : Subgroup G))
  have h1 : Nat.card (Sylow p G) = 1 := by
    apply hd _ hdvd
    have h := hmod
    unfold Nat.ModEq at h
    rw [h]
    exact Nat.mod_eq_of_lt hp
  haveI hsub : Subsingleton (Sylow p G) := by
    first
    | exact (Nat.card_eq_one_iff_unique.mp h1).1
    | exact Finite.card_le_one_iff_subsingleton.mp h1.le
  first
  | exact Sylow.normal_of_subsingleton P
  | exact P.normal_of_subsingleton
  | exact Subgroup.normal_of_characteristic (Sylow.characteristic_of_subsingleton P)
  | exact @Subgroup.normal_of_characteristic _ _ _ (Sylow.characteristic_of_subsingleton P)

theorem isMulCommutative_of_simple_pgroup {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] {p : ℕ} [Fact p.Prime] (h : IsPGroup p G) : IsMulCommutative G := by
  have hc : ⊥ < Subgroup.center G := h.bot_lt_center
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with h1 | h1
  · exact absurd h1 hc.ne'
  · first
    | exact Subgroup.center_eq_top_iff.mp h1
    | exact ⟨⟨fun a b => by
        have ha : a ∈ Subgroup.center G := h1 ▸ Subgroup.mem_top a
        exact ((Subgroup.mem_center_iff.mp ha) b).symm⟩⟩
    | exact ⟨⟨fun a b => by
        have ha : a ∈ Subgroup.center G := h1 ▸ Subgroup.mem_top a
        exact (Subgroup.mem_center_iff.mp ha) b⟩⟩

theorem simple_comm_of_sylow (S : Type) [Group S] [Finite S] [IsSimpleGroup S] {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card S) (hd : ∀ d, d ∣ Nat.card S → d % p = 1 → d = 1) : IsMulCommutative S := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have hn : (P : Subgroup S).Normal := sylow_normal_of_dvd_cond P hd
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup S) hn with h | h
  · exfalso
    first
    | exact P.ne_bot_of_dvd_card hdvd h
    | have h2 := P.dvd_card_of_dvd_card hdvd
      rw [h, Subgroup.card_bot] at h2
      exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  · have hpg : IsPGroup p S := by
      intro g
      have hg : g ∈ (P : Subgroup S) := h ▸ Subgroup.mem_top g
      obtain ⟨k, hk⟩ := P.isPGroup' ⟨g, hg⟩
      refine ⟨k, ?_⟩
      have := congrArg Subtype.val hk
      simpa using this
    exact isMulCommutative_of_simple_pgroup hpg

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro S _ _ _ hle hnc
  by_contra hodd
  have hpos : 0 < Nat.card S := Nat.card_pos
  have h1 : 1 < Nat.card S := Finite.one_lt_card
  have hodd' : Nat.card S % 2 = 1 := by
    have : ¬ Nat.card S % 2 = 0 := fun h => hodd (Nat.even_iff.mpr h)
    omega
  obtain ⟨p, hpmem, hpn, hpd⟩ := odd_check (Nat.card S) (by omega) hodd' h1
  exact hnc (simple_comm_of_sylow S (small_primes_prime hpmem) (Nat.dvd_of_mod_eq_zero hpn)
    fun d hd hdp => hpd d (Nat.lt_succ_of_le (Nat.le_of_dvd hpos hd)) (Nat.mod_eq_zero_of_dvd hd) hdp)
