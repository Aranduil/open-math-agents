import OMAReductions.R_Green74_green_74_variants_large_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green74_green_74_variants_large_R2_H2

open Filter Green74
open scoped BigOperators

private theorem card_le_grid_max {d N : ℕ} {A : Finset (Fin d → ℕ)}
    (hA : A ⊆ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc 1 N))
    (hcop : NoFiveCoplanar A) : A.card ≤ maxNoFiveCoplanar d N := by
  unfold maxNoFiveCoplanar
  apply le_csSup
  · refine ⟨(Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc 1 N)).card, ?_⟩
    rintro _ ⟨B, hB, rfl, _⟩
    exact Finset.card_le_card hB
  · exact ⟨A, hA, rfl, hcop⟩

private def point (x : Fin 4 → ℕ) (j : Fin 101) : ℕ :=
  if hj1 : j.val < 4 then
    x ⟨j.val, hj1⟩
  else if hj2 : j.val < 20 then
    let t := j.val - 4
    x ⟨t / 4, by omega⟩ * x ⟨t % 4, by omega⟩
  else if hj3 : j.val < 84 then
    let t := j.val - 20
    x ⟨t / 16, by omega⟩ * x ⟨(t / 4) % 4, by omega⟩ * x ⟨t % 4, by omega⟩
  else
    1

private def idx1 (a : Fin 4) : Fin 101 :=
  ⟨a.val, by omega⟩

private def idx2 (a b : Fin 4) : Fin 101 :=
  ⟨4 + 4 * a.val + b.val, by omega⟩

private def idx3 (a b c : Fin 4) : Fin 101 :=
  ⟨20 + 16 * a.val + 4 * b.val + c.val, by omega⟩

private lemma point_idx1 (x : Fin 4 → ℕ) (a : Fin 4) :
    point x (idx1 a) = x a := by
  simp [point, idx1]

private lemma point_idx2 (x : Fin 4 → ℕ) (a b : Fin 4) :
    point x (idx2 a b) = x a * x b := by
  have h1 : ¬ (idx2 a b).val < 4 := by simp [idx2]; omega
  have h2 : (idx2 a b).val < 20 := by simp [idx2]; omega
  have ha : ((idx2 a b).val - 4) / 4 = a.val := by simp [idx2]; omega
  have hb : ((idx2 a b).val - 4) % 4 = b.val := by simp [idx2]; omega
  simp only [point, dif_neg h1, dif_pos h2]
  congr 1
  · congr 1; exact Fin.ext ha
  · congr 1; exact Fin.ext hb

private lemma point_idx3 (x : Fin 4 → ℕ) (a b c : Fin 4) :
    point x (idx3 a b c) = x a * x b * x c := by
  have h1 : ¬ (idx3 a b c).val < 4 := by simp [idx3]; omega
  have h2 : ¬ (idx3 a b c).val < 20 := by simp [idx3]; omega
  have h3 : (idx3 a b c).val < 84 := by simp [idx3]; omega
  have ha : ((idx3 a b c).val - 20) / 16 = a.val := by simp [idx3]; omega
  have hb : (((idx3 a b c).val - 20) / 4) % 4 = b.val := by simp [idx3]; omega
  have hc : ((idx3 a b c).val - 20) % 4 = c.val := by simp [idx3]; omega
  simp only [point, dif_neg h1, dif_neg h2, dif_pos h3]
  congr 1
  · congr 1
    · congr 1; exact Fin.ext ha
    · congr 1; exact Fin.ext hb
  · congr 1; exact Fin.ext hc

private lemma point_injective : Function.Injective point := by
  intro x y h
  funext a
  simpa only [point_idx1] using congrFun h (idx1 a)

private lemma weight_zero
    (u0 u1 u2 u3 : Fin 4 → ℝ) (w0 w1 w2 w3 : ℝ)
    (hne1 : u0 ≠ u1) (hne2 : u0 ≠ u2) (hne3 : u0 ≠ u3)
    (h0 : w0 + w1 + w2 + w3 = 0)
    (h1 : ∀ a, w0 * u0 a + w1 * u1 a + w2 * u2 a + w3 * u3 a = 0)
    (h2 : ∀ a b, w0 * (u0 a * u0 b) + w1 * (u1 a * u1 b) + w2 * (u2 a * u2 b) +
      w3 * (u3 a * u3 b) = 0)
    (h3 : ∀ a b c, w0 * (u0 a * u0 b * u0 c) + w1 * (u1 a * u1 b * u1 c) +
      w2 * (u2 a * u2 b * u2 c) + w3 * (u3 a * u3 b * u3 c) = 0) :
    w0 = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne1
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hne2
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hne3
  have hprod : w0 * ((u0 a - u1 a) * (u0 b - u2 b) * (u0 c - u3 c)) = 0 := by
    linear_combination
      (h3 a b c)
      - u3 c * (h2 a b) - u2 b * (h2 a c) - u1 a * (h2 b c)
      + (u2 b * u3 c) * (h1 a) + (u1 a * u3 c) * (h1 b) + (u1 a * u2 b) * (h1 c)
      - (u1 a * u2 b * u3 c) * h0
  have hfac : (u0 a - u1 a) * (u0 b - u2 b) * (u0 c - u3 c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)) (sub_ne_zero.mpr hc)
  exact (mul_eq_zero.mp hprod).resolve_right hfac

private lemma exists_grid_param {N : ℕ} (hN : 82 ≤ N) :
    ∃ m : ℕ, 1 ≤ m ∧ m ^ 3 ≤ N ∧ N ≤ m ^ 4 := by
  classical
  have hex : ∃ m : ℕ, N ≤ m ^ 4 := ⟨N, Nat.le_self_pow (by decide) N⟩
  let m := Nat.find hex
  have hm_spec : N ≤ m ^ 4 := Nat.find_spec hex
  have hm4 : 4 ≤ m := by
    by_contra hlt
    have hle : m ≤ 3 := by omega
    have hpow : m ^ 4 ≤ 3 ^ 4 := Nat.pow_le_pow_left hle 4
    omega
  have hm_prev : (m - 1) ^ 4 < N := not_le.mp (Nat.find_min hex (by omega))
  let k := m - 4
  have hmk : m = k + 4 := by omega
  have hm1k : m - 1 = k + 3 := by omega
  have hpoly : (k + 4) ^ 3 ≤ (k + 3) ^ 4 := by
    have hid : (k + 3) ^ 4 = (k + 4) ^ 3 + (k ^ 4 + 11 * k ^ 3 + 42 * k ^ 2 + 60 * k + 17) := by
      ring
    omega
  have hm3 : m ^ 3 ≤ N := by
    rw [hmk]
    rw [hm1k] at hm_prev
    omega
  exact ⟨m, by omega, hm3, hm_spec⟩

theorem h2_proof : OMA.R_Green74_green_74_variants_large_R2.H2 := by
  change ∀ᶠ N : ℕ in atTop, ¬ N.Prime → N ≤ maxNoFiveCoplanar 101 N
  classical
  filter_upwards [eventually_ge_atTop (82 : ℕ)] with N hN _
  obtain ⟨m, hm1, hm3, hm4⟩ := exists_grid_param hN
  let G : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 ↦ Finset.Icc 1 m)
  let A : Finset (Fin 101 → ℕ) := G.map ⟨point, point_injective⟩
  have hcard : A.card = m ^ 4 := by simp [A, G]
  refine hm4.trans (hcard.ge.trans (card_le_grid_max (A := A) (N := N) ?_ ?_))
  · intro z hz
    rcases Finset.mem_map.mp hz with ⟨x, hxG, rfl⟩
    have hx : ∀ r : Fin 4, 1 ≤ x r ∧ x r ≤ m := fun r ↦
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxG r)
    have hm_pos : 0 < m := by omega
    have hm_sq : m ≤ m * m := Nat.le_mul_of_pos_right m hm_pos
    have hm_cu : m * m ≤ m * m * m := Nat.le_mul_of_pos_right (m * m) hm_pos
    have hm_cub_eq : m * m * m = m ^ 3 := by ring
    apply Fintype.mem_piFinset.mpr
    intro j
    apply Finset.mem_Icc.mpr
    change 1 ≤ point x j ∧ point x j ≤ N
    dsimp only [point]
    split_ifs with hj1 hj2 hj3
    · obtain ⟨hl, hu⟩ := hx ⟨j.val, hj1⟩
      exact ⟨hl, by omega⟩
    · obtain ⟨hl1, hu1⟩ := hx ⟨(j.val - 4) / 4, by omega⟩
      obtain ⟨hl2, hu2⟩ := hx ⟨(j.val - 4) % 4, by omega⟩
      have hmul1 : 1 ≤ x ⟨(j.val - 4) / 4, by omega⟩ * x ⟨(j.val - 4) % 4, by omega⟩ :=
        Nat.mul_le_mul hl1 hl2
      have hmul2 : x ⟨(j.val - 4) / 4, by omega⟩ * x ⟨(j.val - 4) % 4, by omega⟩ ≤ m * m :=
        Nat.mul_le_mul hu1 hu2
      exact ⟨hmul1, by omega⟩
    · obtain ⟨hl1, hu1⟩ := hx ⟨(j.val - 20) / 16, by omega⟩
      obtain ⟨hl2, hu2⟩ := hx ⟨((j.val - 20) / 4) % 4, by omega⟩
      obtain ⟨hl3, hu3⟩ := hx ⟨(j.val - 20) % 4, by omega⟩
      have hmul1 : 1 ≤ x ⟨(j.val - 20) / 16, by omega⟩ * x ⟨((j.val - 20) / 4) % 4, by omega⟩ *
          x ⟨(j.val - 20) % 4, by omega⟩ :=
        Nat.mul_le_mul (Nat.mul_le_mul hl1 hl2) hl3
      have hmul2 : x ⟨(j.val - 20) / 16, by omega⟩ * x ⟨((j.val - 20) / 4) % 4, by omega⟩ *
          x ⟨(j.val - 20) % 4, by omega⟩ ≤ m * m * m :=
        Nat.mul_le_mul (Nat.mul_le_mul hu1 hu2) hu3
      exact ⟨hmul1, by omega⟩
    · exact ⟨le_rfl, by omega⟩
  · intro S hS hS5 hc
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 4)
      (s := S) (by simp [hS5])
    have hpre (i : Fin 4) : ∃ x ∈ G, point x = f i := by
      have hi : f i ∈ A := hS (hf (Set.mem_range_self i))
      rcases Finset.mem_map.mp hi with ⟨x, hx, htx⟩
      exact ⟨x, hx, htx⟩
    choose u _ hu using hpre
    have huinj : Function.Injective u := by
      intro i j hij
      apply f.injective
      rw [← hu i, ← hu j, hij]
    let uR (i : Fin 4) (a : Fin 4) : ℝ := (u i a : ℝ)
    have huR_inj : Function.Injective uR := by
      intro i j hij
      apply huinj
      funext a
      exact Nat.cast_injective (congrFun hij a)
    let v : Fin 4 → Fin 101 → ℝ := fun i ↦ embed (f i)
    have ha : AffineIndependent ℝ v := by
      apply (affineIndependent_iff_of_fintype ℝ v).mpr
      intro w hw hv
      rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
      have hsum_coord (j : Fin 101) : ∑ i : Fin 4, w i * v i j = 0 := by
        simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using
          congrFun hv j
      have hv1 (i : Fin 4) (a : Fin 4) : v i (idx1 a) = uR i a := by
        change ((f i (idx1 a) : ℕ) : ℝ) = (u i a : ℝ)
        rw [← hu i, point_idx1]
      have hv2 (i : Fin 4) (a b : Fin 4) : v i (idx2 a b) = uR i a * uR i b := by
        change ((f i (idx2 a b) : ℕ) : ℝ) = (u i a : ℝ) * (u i b : ℝ)
        rw [← hu i, point_idx2, Nat.cast_mul]
      have hv3 (i : Fin 4) (a b c : Fin 4) : v i (idx3 a b c) = uR i a * uR i b * uR i c := by
        change ((f i (idx3 a b c) : ℕ) : ℝ) = (u i a : ℝ) * (u i b : ℝ) * (u i c : ℝ)
        rw [← hu i, point_idx3, Nat.cast_mul, Nat.cast_mul]
      have h0 : w 0 + w 1 + w 2 + w 3 = 0 := by
        simpa only [Fin.sum_univ_four] using hw
      have h1 (a : Fin 4) :
          w 0 * uR 0 a + w 1 * uR 1 a + w 2 * uR 2 a + w 3 * uR 3 a = 0 := by
        have hs := hsum_coord (idx1 a)
        simp only [hv1, Fin.sum_univ_four] at hs
        exact hs
      have h2 (a b : Fin 4) :
          w 0 * (uR 0 a * uR 0 b) + w 1 * (uR 1 a * uR 1 b) +
            w 2 * (uR 2 a * uR 2 b) + w 3 * (uR 3 a * uR 3 b) = 0 := by
        have hs := hsum_coord (idx2 a b)
        simp only [hv2, Fin.sum_univ_four] at hs
        exact hs
      have h3 (a b c : Fin 4) :
          w 0 * (uR 0 a * uR 0 b * uR 0 c) + w 1 * (uR 1 a * uR 1 b * uR 1 c) +
            w 2 * (uR 2 a * uR 2 b * uR 2 c) + w 3 * (uR 3 a * uR 3 b * uR 3 c) = 0 := by
        have hs := hsum_coord (idx3 a b c)
        simp only [hv3, Fin.sum_univ_four] at hs
        exact hs
      have hne : ∀ i j : Fin 4, i ≠ j → uR i ≠ uR j := fun _ _ hij h ↦ hij (huR_inj h)
      have hw0 : w 0 = 0 := weight_zero
        (uR 0) (uR 1) (uR 2) (uR 3) (w 0) (w 1) (w 2) (w 3)
        (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide))
        h0 h1 h2 h3
      have hw1 : w 1 = 0 := weight_zero
        (uR 1) (uR 0) (uR 2) (uR 3) (w 1) (w 0) (w 2) (w 3)
        (hne 1 0 (by decide)) (hne 1 2 (by decide)) (hne 1 3 (by decide))
        (by linarith [h0])
        (fun a ↦ by linarith [h1 a])
        (fun a b ↦ by linarith [h2 a b])
        (fun a b c ↦ by linarith [h3 a b c])
      have hw2 : w 2 = 0 := weight_zero
        (uR 2) (uR 1) (uR 0) (uR 3) (w 2) (w 1) (w 0) (w 3)
        (hne 2 1 (by decide)) (hne 2 0 (by decide)) (hne 2 3 (by decide))
        (by linarith [h0])
        (fun a ↦ by linarith [h1 a])
        (fun a b ↦ by linarith [h2 a b])
        (fun a b c ↦ by linarith [h3 a b c])
      have hw3 : w 3 = 0 := weight_zero
        (uR 3) (uR 1) (uR 2) (uR 0) (w 3) (w 1) (w 2) (w 0)
        (hne 3 1 (by decide)) (hne 3 2 (by decide)) (hne 3 0 (by decide))
        (by linarith [h0])
        (fun a ↦ by linarith [h1 a])
        (fun a b ↦ by linarith [h2 a b])
        (fun a b c ↦ by linarith [h3 a b c])
      intro i
      fin_cases i
      · exact hw0
      · exact hw1
      · exact hw2
      · exact hw3
    have hspan : vectorSpan ℝ (Set.range v) ≤ vectorSpan ℝ (embed '' (S : Set _)) := by
      apply vectorSpan_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨f i, hf (Set.mem_range_self i), rfl⟩
    have hle := Submodule.finrank_mono hspan
    have hcop := hc.finrank_le_two
    have hfour := ha.finrank_vectorSpan (n := 3) (by simp)
    omega

end OMA.P_Green74_green_74_variants_large_R2_H2

theorem OMA.solution : OMA.R_Green74_green_74_variants_large_R2.H2 :=
  OMA.P_Green74_green_74_variants_large_R2_H2.h2_proof
