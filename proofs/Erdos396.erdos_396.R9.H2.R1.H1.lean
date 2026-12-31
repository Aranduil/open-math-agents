import OMAReductions.R_Erdos396_erdos_396_R9_H2_R1

namespace OMA.P_Erdos396_erdos_396_R9_H2_R1_H1

open Finset
open scoped BigOperators Classical

private lemma div_sq_step (T j : ℕ) (hj : 0 < j) :
    T / (j + 1) + T / (j + 1) ^ 2 ≤ T / j := by
  rw [Nat.le_div_iff_mul_le hj]
  have h1 : T / (j + 1) * (j + 1) ≤ T := Nat.div_mul_le_self T (j + 1)
  have h2 : T / (j + 1) ^ 2 * (j + 1) ^ 2 ≤ T := Nat.div_mul_le_self T ((j + 1) ^ 2)
  have h3 : T / (j + 1) ^ 2 * (j + 1) ≤ T / (j + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < j + 1)]
    calc T / (j + 1) ^ 2 * (j + 1) * (j + 1) = T / (j + 1) ^ 2 * (j + 1) ^ 2 := by ring
      _ ≤ T := h2
  have h4 : T / (j + 1) ^ 2 * j ≤ T / (j + 1) ^ 2 * (j + 1) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

private lemma div_sq_telescope (T B l : ℕ) (hB : 0 < B) :
    (∑ j ∈ range l, T / (B + j + 1) ^ 2) + T / (B + l) ≤ T / B := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ]
    have hstep := div_sq_step T (B + l) (by omega)
    rw [show B + (l + 1) = B + l + 1 by omega]
    omega

private theorem h1_81420 :
    ∀ k B M T : ℕ, k + 1 < M → 2 ≤ B → k < B →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
        ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
          p ^ 2 ∣ M * (t + 1) - 1 - i → t ∈ bad := by
  intro k B M T hM hB2 hkB hMprim
  let S := Nat.sqrt (M * T)
  let P := (Finset.Ioc B S).filter Nat.Prime
  let hit : ℕ → ℕ → Finset ℕ := fun i p =>
    (range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)
  let bad : Finset ℕ := (range (k + 1)).biUnion (fun i => P.biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · -- Bound card of each hit i p by T / p^2 + 1
    have hhit_le : ∀ i ∈ range (k + 1), ∀ p ∈ P, (hit i p).card ≤ T / p ^ 2 + 1 := by
      intro i hi p hpP
      have hi_le : i ≤ k := by have := mem_range.1 hi; omega
      have hp_pr : p.Prime := (mem_filter.1 hpP).2
      have hp_gtB : B < p := (mem_Ioc.1 (mem_filter.1 hpP).1).1
      have hp_ndvdM : ¬ p ∣ M := fun hd => by linarith [hMprim p hp_pr hd]
      have hcop : Nat.Coprime (p ^ 2) M := (hp_pr.coprime_iff_not_dvd.2 hp_ndvdM).pow_left 2
      have hp2_pos : 0 < p ^ 2 := pow_pos hp_pr.pos 2
      -- Map t ↦ t / p^2 injects hit i p into range (T / p^2 + 1)
      have hinj : Set.InjOn (fun t => t / p ^ 2) (hit i p : Set ℕ) := by
        intro t1 ht1 t2 ht2 hdiv
        have hd1 : p ^ 2 ∣ M * (t1 + 1) - 1 - i := (mem_filter.1 ht1).2
        have hd2 : p ^ 2 ∣ M * (t2 + 1) - 1 - i := (mem_filter.1 ht2).2
        have hpos1 : 1 + i ≤ M * (t1 + 1) := by nlinarith
        have hpos2 : 1 + i ≤ M * (t2 + 1) := by nlinarith
        have hmod : t1 % p ^ 2 = t2 % p ^ 2 := by
          wlog hle : t1 ≤ t2 generalizing t1 t2
          · exact (this ht2 ht1 hdiv.symm hd2 hd1 hpos2 hpos1 (by omega)).symm
          have hsub_eq : (M * (t2 + 1) - 1 - i) - (M * (t1 + 1) - 1 - i) = M * (t2 - t1) := by
            have h1 : M * (t1 + 1) ≤ M * (t2 + 1) := Nat.mul_le_mul_left M (by omega)
            have h2 : M * (t2 + 1) - M * (t1 + 1) = M * (t2 - t1) := by
              rw [← Nat.mul_sub]; congr 1; omega
            omega
          have hdsub : p ^ 2 ∣ M * (t2 - t1) := by
            rw [← hsub_eq]; exact Nat.dvd_sub hd2 hd1
          have hdt : p ^ 2 ∣ t2 - t1 := hcop.dvd_of_dvd_mul_left hdsub
          obtain ⟨q, hq⟩ := hdt
          have ht2eq : t2 = t1 + p ^ 2 * q := by omega
          rw [ht2eq, Nat.add_mul_mod_self_left]
        have he1 := Nat.div_add_mod t1 (p ^ 2)
        have he2 := Nat.div_add_mod t2 (p ^ 2)
        dsimp only at hdiv
        rw [← he1, ← he2, hdiv, hmod]
      have hmaps : Set.MapsTo (fun t => t / p ^ 2) (hit i p : Set ℕ) (range (T / p ^ 2 + 1) : Set ℕ) := by
        intro t ht
        have htT : t < T := mem_range.1 (mem_filter.1 ht).1
        exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right htT.le)))
      have hle := card_le_card_of_injOn (fun t => t / p ^ 2) hmaps hinj
      simpa using hle
    have hP_sum : ∀ i ∈ range (k + 1), (P.biUnion (hit i)).card ≤ T / B + S + 1 := by
      intro i hi
      calc (P.biUnion (hit i)).card
          ≤ ∑ p ∈ P, (hit i p).card := card_biUnion_le
        _ ≤ ∑ p ∈ P, (T / p ^ 2 + 1) := sum_le_sum (fun p hp => hhit_le i hi p hp)
        _ ≤ ∑ p ∈ Finset.Ioc B S, (T / p ^ 2 + 1) :=
            sum_le_sum_of_subset (filter_subset _ _)
        _ = (∑ p ∈ Finset.Ioc B S, T / p ^ 2) + (Finset.Ioc B S).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
        _ ≤ T / B + S + 1 := by
            have hcard : (Finset.Ioc B S).card ≤ S := by simp [Nat.card_Ioc]
            have hsum_div : ∑ p ∈ Finset.Ioc B S, T / p ^ 2 ≤ T / B := by
              by_cases hBS : S ≤ B
              · rw [Finset.Ioc_eq_empty (by omega)]; simp
              · have heq : Finset.Ioc B S = (range (S - B)).image (fun j => B + j + 1) := by
                  ext p
                  simp only [mem_Ioc, mem_image, mem_range]
                  constructor
                  · rintro ⟨h1, h2⟩; exact ⟨p - B - 1, by omega, by omega⟩
                  · rintro ⟨j, hj, rfl⟩; omega
                rw [heq, sum_image (fun a _ b _ h => by omega)]
                have htel := div_sq_telescope T B (S - B) (by omega)
                exact (Nat.le_add_right _ _).trans htel
            omega
    calc bad.card
        ≤ ∑ i ∈ range (k + 1), (P.biUnion (hit i)).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range (k + 1), (T / B + S + 1) := sum_le_sum hP_sum
      _ = (k + 1) * (T / B + S + 1) := by rw [sum_const, card_range, smul_eq_mul]
  · intro t ht i hi p hp hBp hdvd
    refine mem_biUnion.2 ⟨i, mem_range.2 (by omega),
      mem_biUnion.2 ⟨p, ?_, mem_filter.2 ⟨mem_range.2 ht, hdvd⟩⟩⟩
    refine mem_filter.2 ⟨mem_Ioc.2 ⟨hBp, ?_⟩, hp⟩
    have hM1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    have hpos : 0 < M * (t + 1) - 1 - i := by omega
    have hp2_le : p ^ 2 ≤ M * (t + 1) - 1 - i := Nat.le_of_dvd hpos hdvd
    have hleMT : p * p ≤ M * T := by
      have h1 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
      have h2 : p ^ 2 ≤ M * T := by omega
      simpa [sq] using h2
    exact Nat.le_sqrt.2 hleMT

end OMA.P_Erdos396_erdos_396_R9_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9_H2_R1.H1 :=
  OMA.P_Erdos396_erdos_396_R9_H2_R1_H1.h1_81420
