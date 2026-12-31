import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H1_R1_H1_R1

namespace OMA_Aux1160_H1small

def chk (n p : ℕ) : Bool :=
  (n % p == 0) && (List.range (n + 1)).all (fun d => !(n % d == 0) || !(d % p == 1) || (d == 1))

def good (n : ℕ) : Bool :=
  (n % 2 == 0) || decide (n ≤ 1) ||
    ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ).any
      (fun p => chk n p)

lemma chk_sound {n p : ℕ} (h : chk n p = true) :
    n % p = 0 ∧ ∀ d < n + 1, n % d = 0 → d % p = 1 → d = 1 := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun d hd h1 h2 => ?_⟩
  have := h.2 d hd
  simpa [h1, h2] using this

lemma table (n : ℕ) (hn : n < 101) (hodd : n % 2 = 1) (h1 : 1 < n) :
    ∃ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ),
      n % p = 0 ∧ ∀ d < n + 1, n % d = 0 → d % p = 1 → d = 1 := by
  have hall : (List.range 101).all good = true := by decide +kernel
  have hg : good n = true := List.all_eq_true.mp hall n (List.mem_range.mpr hn)
  have hx : ∃ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ),
      chk n p = true := by
    simp only [good, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hg
    rcases hg with (h | h) | h
    · omega
    · omega
    · exact h
  obtain ⟨p, hp, hc⟩ := hx
  exact ⟨p, hp, chk_sound hc⟩

lemma sylow_ne_one {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p : ℕ) [hp : Fact p.Prime] (hdvd : p ∣ Nat.card S)
    (h1 : Nat.card (Sylow p S) = 1) : False := by
  haveI : Subsingleton (Sylow p S) := by
    first
    | exact (Nat.card_eq_one_iff_unique.mp h1).1
    | exact Finite.card_le_one_iff_subsingleton.mp h1.le
  obtain ⟨P⟩ : Nonempty (Sylow p S) := inferInstance
  have hN : (P : Subgroup S).Normal := by
    first
    | exact Sylow.normal_of_subsingleton P
    | exact P.normal_of_subsingleton
    | exact @Subgroup.normal_of_characteristic _ _ _ (Sylow.characteristic_of_subsingleton P)
  have hcard : Nat.card (P : Subgroup S) = p ^ (Nat.card S).factorization p := by
    first
    | exact P.card_eq_multiplicity
    | exact Sylow.card_eq_multiplicity P
  have hpos : 0 < (Nat.card S).factorization p :=
    hp.out.factorization_pos_of_dvd Nat.card_pos.ne' hdvd
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup S) hN with hb | ht
  · rw [hb, Subgroup.card_bot] at hcard
    have := Nat.one_lt_pow hpos.ne' hp.out.one_lt
    omega
  · rw [ht, Subgroup.card_top] at hcard
    have hpg : IsPGroup p S := IsPGroup.of_card hcard
    have hnt := hpg.center_nontrivial
    exact ((Subgroup.nontrivial_iff_ne_bot _).mp hnt)
      (OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2.center_eq_bot_of_simple_noncomm hnc)

end OMA_Aux1160_H1small

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H1_R1_H1_R1.H1 := by
  intro S _ _ _ hle hnc
  rcases Nat.even_or_odd (Nat.card S) with he | hodd
  · exact he
  exfalso
  have h2 : 1 < Nat.card S := Finite.one_lt_card
  obtain ⟨p, hpl, hpn, hd⟩ := OMA_Aux1160_H1small.table (Nat.card S) (by omega) (Nat.odd_iff.mp hodd) h2
  have hp : p.Prime := by
    simp at hpl
    rcases hpl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  haveI : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ Nat.card S := Nat.dvd_of_mod_eq_zero hpn
  have hmod : Nat.card (Sylow p S) ≡ 1 [MOD p] := by
    first
    | exact card_sylow_modEq_one p S
    | exact card_sylow_modEq_one
  have hmod1 : Nat.card (Sylow p S) % p = 1 := by
    have h' : Nat.card (Sylow p S) % p = 1 % p := hmod
    rw [h', Nat.mod_eq_of_lt hp.one_lt]
  obtain ⟨P⟩ : Nonempty (Sylow p S) := inferInstance
  have hdvd' : Nat.card (Sylow p S) ∣ Nat.card S := by
    first
    | exact P.card_dvd_index.trans (Subgroup.index_dvd_card _)
    | exact (Sylow.card_dvd_index P).trans (Subgroup.index_dvd_card _)
    | exact (Sylow.card_eq_index_normalizer P ▸ Subgroup.index_dvd_card _)
  have hone := hd (Nat.card (Sylow p S)) (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hdvd'))
    (Nat.mod_eq_zero_of_dvd hdvd') hmod1
  exact OMA_Aux1160_H1small.sylow_ne_one hnc p hdvd hone
