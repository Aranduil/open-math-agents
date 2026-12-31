import OMAReductions.R_oeis_a222603_R1

-- Credit: @ordinarybob

namespace OMA.P_oeis_a222603_R1_H2

open Finset OMA.S_oeis_a222603

private lemma isPractical_two : IsPractical 2 := by
  refine ⟨by decide, fun m hm => ?_⟩
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
  · exact ⟨∅, empty_subset _, by simp⟩
  · exact ⟨{1}, by decide, by simp⟩
  · exact ⟨{2}, by decide, by simp⟩

private lemma isPractical_two_mul {p : ℕ} (hp : IsPractical p) : IsPractical (2 * p) := by
  obtain ⟨hp_pos, hp_sum⟩ := hp
  refine ⟨by omega, fun m hm => ?_⟩
  obtain ⟨s, hs_sub, hs_sum⟩ := hp_sum (m / 2) (by omega)
  let t : Finset ℕ := s.image (fun d => 2 * d)
  have ht_sub : t ⊆ (2 * p).divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    have hd_dvd : d ∣ p := (Nat.mem_divisors.mp (hs_sub hd)).1
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 hd_dvd, by omega⟩
  have ht_sum : t.sum id = 2 * (m / 2) := by
    unfold t
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    calc ∑ d ∈ s, id (2 * d) = ∑ d ∈ s, 2 * id d := rfl
      _ = 2 * ∑ d ∈ s, id d := (Finset.mul_sum s id 2).symm
      _ = 2 * (m / 2) := by rw [hs_sum]
  have h1_not : (1 : ℕ) ∉ t := by
    intro h1
    obtain ⟨d, _, hd⟩ := mem_image.mp h1
    omega
  by_cases hpar : m % 2 = 0
  · exact ⟨t, ht_sub, by omega⟩
  · refine ⟨insert 1 t, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxt
      · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
      · exact ht_sub hxt
    · rw [Finset.sum_insert h1_not, ht_sum]
      simp only [id_eq]
      omega

private lemma main_proof : OMA.R_oeis_a222603_R1.H2 := by
  intro p hp
  have hp_pos : 0 < p := hp.1
  let S : Set ℕ := {q | p < q ∧ IsPractical q ∧ ∃ r, IsPractical r ∧ q + r = 2 * (p + 1)}
  have hmem : 2 * p ∈ S := ⟨by omega, isPractical_two_mul hp, 2, isPractical_two, by omega⟩
  have hinf : h p ∈ S := Nat.sInf_mem ⟨2 * p, hmem⟩
  exact ⟨hinf.2.1, hinf.1⟩

end OMA.P_oeis_a222603_R1_H2

theorem OMA.solution : OMA.R_oeis_a222603_R1.H2 :=
  OMA.P_oeis_a222603_R1_H2.main_proof
