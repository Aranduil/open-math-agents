import OMAStatements.S_mo_84207
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84207.main := by
  intro n S hS hcard
  have h : ∀ a ∈ S, ∃ k m : ℕ, Odd m ∧ a = 2 ^ k * m := by
    intro a ha
    have : a ≠ 0 := by
      have := Finset.mem_Icc.1 (hS ha); omega
    exact Nat.exists_eq_two_pow_mul_odd this
  choose! k m hm hkm using h
  have hmaps : ∀ a ∈ S, (m a - 1) / 2 ∈ Finset.range ((n + 1) / 2) := by
    intro a ha
    have h1 := hkm a ha
    have h2 := Finset.mem_Icc.1 (hS ha)
    have h3 : m a ≤ a := by
      have := Nat.le_mul_of_pos_left (m a) (Nat.two_pow_pos (k a))
      omega
    have h4 := hm a ha
    obtain ⟨t, ht⟩ := h4
    simp only [Finset.mem_range]
    omega
  obtain ⟨a, ha, b, hb, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simpa using hcard) hmaps
  have hma := hm a ha
  have hmb := hm b hb
  obtain ⟨s, hs⟩ := hma
  obtain ⟨t, ht⟩ := hmb
  have hmeq : m a = m b := by omega
  rcases le_total (k a) (k b) with hle | hle
  · refine ⟨a, ha, b, hb, hab, ?_⟩
    rw [hkm a ha, hkm b hb, hmeq]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 hle) _
  · refine ⟨b, hb, a, ha, hab.symm, ?_⟩
    rw [hkm a ha, hkm b hb, hmeq]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 hle) _
