import OMAReductions.R_wpc_lang_trotter_conjecture_R2_H1_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open Matrix OMA.S_wpc_lang_trotter_conjecture

namespace ShearCounting

theorem divisible {n q : ℕ} [NeZero n] [NeZero q] {f : ZMod n →+* ZMod q}
    {x : ZMod n} (h : f x = 0) : (q : ZMod n) ∣ x := by
  have e : ((x.val : ℕ) : ZMod q) = 0 := by rw [← map_natCast f, ZMod.natCast_zmod_val, h]
  have d := (ZMod.natCast_eq_zero_iff x.val q).mp e
  simpa only [ZMod.natCast_zmod_val] using (Nat.cast_dvd_cast (α := ZMod n) d)

theorem table (q : ℕ) [NeZero q] :
    Nat.card (Matrix (Fin 2) (Fin 2) (ZMod q)) = q ^ 4 := by
  change Nat.card (Fin 2 → Fin 2 → ZMod q) = _
  rw [Nat.card_eq_fintype_card]
  simp [ZMod.card, ← pow_mul]

end ShearCounting

theorem OMA.solution : OMA.R_wpc_lang_trotter_conjecture_R2_H1_R2.H3 := by
  classical
  intro n q _ _ hq S mul dets sl
  let f := ZMod.castHom hq (ZMod q)
  let g : Matrix (Fin 2) (Fin 2) (ZMod n) →+* Matrix (Fin 2) (Fin 2) (ZMod q) :=
    f.mapMatrix
  have lift (P : Matrix (Fin 2) (Fin 2) (ZMod q)) :
      ∃ W : Matrix (Fin 2) (Fin 2) (ZMod n),
        (∃ Y, Y.det = 1 ∧ g Y = P) → W.det = 1 ∧ g W = P := by
    by_cases h : ∃ Y, Y.det = 1 ∧ g Y = P
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose rep hre using lift
  let T := {M : Matrix (Fin 2) (Fin 2) (ZMod n) | IsUnit M.det}
  have encode (X : T) : ∃ p : S × Matrix (Fin 2) (Fin 2) (ZMod q),
      X.val = p.1.val * rep p.2 := by
    obtain ⟨D, hD, hd⟩ := dets X.val.det X.property
    have unitD : IsUnit D.det := hd.symm ▸ (show IsUnit X.val.det from X.property)
    let Y := D⁻¹ * X.val
    have dy : Y.det = 1 := by
      unfold Y
      rw [det_mul, ← hd, ← det_mul, nonsing_inv_mul D unitD, det_one]
    let W := rep (g Y)
    have hw : W.det = 1 ∧ g W = g Y := hre (g Y) ⟨Y, dy, rfl⟩
    have unitW : IsUnit W.det := by rw [hw.1]; exact isUnit_one
    have ker : Y * W⁻¹ ∈ S := by
      apply sl
      · rw [det_mul, dy, ← hw.1, ← det_mul, mul_nonsing_inv W unitW, det_one, hw.1]
      · have hz : g (Y * W⁻¹ - 1) = 0 := by
          rw [map_sub, map_mul, ← hw.2, ← map_mul, mul_nonsing_inv W unitW, sub_self]
        intro i j
        exact ShearCounting.divisible (f := f) (congrArg (fun P => P i j) hz)
    refine ⟨(⟨D * (Y * W⁻¹), mul D hD _ ker⟩, g Y), ?_⟩
    change X.val = D * (Y * W⁻¹) * W
    rw [mul_assoc, mul_assoc, nonsing_inv_mul W unitW, mul_one]
    unfold Y
    rw [← mul_assoc, mul_nonsing_inv D unitD, one_mul]
  choose pack hpack using encode
  have inj : Function.Injective pack := by
    intro X Y h
    exact Subtype.ext ((hpack X).trans (by rw [h, ← hpack Y]))
  have count := Nat.card_le_card_of_injective pack inj
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq, ShearCounting.table] at count
  exact count
