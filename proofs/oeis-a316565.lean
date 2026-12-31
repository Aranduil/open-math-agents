import OMAStatements.S_oeis_a316565
import Mathlib

open Matrix Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a316565.main := fun p hp => by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have psq : p * p - 1 = (p - 1) * (p + 1) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    simp only [Nat.add_sub_cancel]
    have : (q + 1) * (q + 1) = q * (q + 1 + 1) + 1 := by ring
    omega
  have hfr : Module.finrank (ZMod p) (GaloisField p 2) = 2 := GaloisField.finrank p (by norm_num)
  let b := Module.finBasisOfFinrankEq _ _ hfr
  have : Fintype (GaloisField p 2) := Fintype.ofFinite _
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField p 2)ˣ)
  let f : GaloisField p 2 →* Matrix (Fin 2) (Fin 2) (ZMod p) := (Algebra.leftMulMatrix b : _ →* _)
  refine IsGreatest.csSup_eq ⟨⟨Units.map f u, ?_⟩, ?_⟩
  · dsimp only
    rw [orderOf_injective (Units.map f) (Units.map_injective (Algebra.leftMulMatrix_injective b)) u,
      orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_units, GaloisField.card p 2 (by norm_num), pow_two, psq]
  · rintro _ ⟨g, rfl⟩
    let M : Matrix (Fin 2) (Fin 2) (ZMod p) := g.val
    let φ : ZMod p × ZMod p → Matrix (Fin 2) (Fin 2) (ZMod p) := fun v => v.1 • 1 + v.2 • M
    have hCH : M * M = M.trace • M - M.det • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [trace, det_fin_two, mul_apply, Fin.sum_univ_two] <;> ring
    have hpow : ∀ k : ℕ, ∃ v, φ v = M ^ k := fun k => by
      induction k with
      | zero => exact ⟨(1, 0), by simp [φ]⟩
      | succ k ih =>
        obtain ⟨⟨x, y⟩, h⟩ := ih
        refine ⟨(-(y * M.det), x + y * M.trace), ?_⟩
        rw [pow_succ, ← h]; simp only [φ]; rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hCH]; module
    have hinj : Set.InjOn (fun k : ℕ => M ^ k) (range (orderOf g) : Set ℕ) := fun k hk l hl h =>
      pow_injOn_Iio_orderOf (by simpa using hk) (by simpa using hl) (Units.ext (by simpa [M] using h))
    have hsub : (range (orderOf g)).image (fun k : ℕ => M ^ k) ⊆ (univ.image φ).erase 0 := fun A hA => by
      obtain ⟨k, -, rfl⟩ := mem_image.1 hA
      exact mem_erase.2 ⟨by simpa [M] using (g ^ k).ne_zero, let ⟨v, hv⟩ := hpow k; mem_image.2 ⟨v, mem_univ _, hv⟩⟩
    have h0 : (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) ∈ univ.image φ := mem_image.2 ⟨(0, 0), mem_univ _, by simp [φ]⟩
    calc orderOf g = ((range (orderOf g)).image (fun k : ℕ => M ^ k)).card := by rw [card_image_of_injOn hinj, card_range]
      _ ≤ ((univ.image φ).erase 0).card := card_le_card hsub
      _ = (univ.image φ).card - 1 := card_erase_of_mem h0
      _ ≤ p * p - 1 := Nat.sub_le_sub_right (card_image_le.trans (by simp [ZMod.card])) 1
      _ = (p - 1) * (p + 1) := psq
