import OMAReductions.R_erdos_475_R2
import Mathlib

/-!
# Valid ordering of the full nonzero group of `ZMod p`

For `A = F_p \ {0}`, list the powers `1, g, g^2, ..., g^(p-2)` of a generator `g` of the unit
group. The `m`-th partial sum times `g - 1` equals `g^m - 1`, so equal partial sums force
`g^m₁ = g^m₂`; cancelling one factor of `g` gives exponents below `orderOf g = p - 1`, hence
`m₁ = m₂`.
-/

open OMA.S_erdos_475

namespace Erdos475Full

lemma sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

end Erdos475Full

open Erdos475Full in
theorem OMA.solution : OMA.R_erdos_475_R2.H3 := by
  intro p _ A hA _ hcard
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  set l : List (ZMod p) := (List.range (p - 1)).map (fun k => ((g ^ k : (ZMod p)ˣ) : ZMod p))
    with hl
  have hlen : l.length = p - 1 := by simp [hl]
  have hnodup : l.Nodup := by
    rw [hl]
    refine List.Nodup.map_on ?_ (List.nodup_range)
    intro a ha b hb hab
    have := Units.ext hab
    have hinj := pow_injOn_Iio_orderOf (x := g)
    rw [List.mem_range] at ha hb
    exact hinj (by rw [Set.mem_Iio, hord]; exact ha) (by rw [Set.mem_Iio, hord]; exact hb) this
  have hU : A = Finset.univ.erase (0 : ZMod p) := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha; exact Finset.mem_erase.mpr ⟨hA a ha, Finset.mem_univ a⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, hcard]
  refine ⟨l, hnodup, ?_, ?_⟩
  · rw [hU]
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [List.mem_toFinset, hl, List.mem_map] at hx
      obtain ⟨k, _, rfl⟩ := hx
      exact Finset.mem_erase.mpr ⟨Units.ne_zero _, Finset.mem_univ _⟩
    · rw [List.toFinset_card_of_nodup hnodup, hlen, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
  · have hsum : ∀ m, m ≤ p - 1 →
        (l.take m).sum * ((g : ZMod p) - 1) = (g : ZMod p) ^ m - 1 := by
      intro m hm
      rw [hl, ← List.map_take, List.take_range, Nat.min_eq_left hm, sum_map_range]
      simp only [Units.val_pow_eq_pow_val]
      exact geom_sum_mul _ _
    intro m₁ m₂ h1 h1' h2 h2' heq
    rw [hlen] at h1' h2'
    have e := hsum m₁ h1'
    rw [heq, hsum m₂ h2'] at e
    have e2 : g ^ m₂ = g ^ m₁ := Units.ext (by simpa [Units.val_pow_eq_pow_val] using e)
    obtain ⟨a, rfl⟩ : ∃ a, m₁ = a + 1 := ⟨m₁ - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, m₂ = b + 1 := ⟨m₂ - 1, by omega⟩
    rw [pow_succ, pow_succ] at e2
    have e3 := mul_right_cancel e2
    have := pow_injOn_Iio_orderOf (x := g) (by rw [Set.mem_Iio, hord]; omega)
      (by rw [Set.mem_Iio, hord]; omega) e3
    omega

