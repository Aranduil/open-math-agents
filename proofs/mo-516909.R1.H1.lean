import OMAReductions.R_mo_516909_R1

/-!
# Wolstenholme's Theorem in Rising Factorial Form

Proves that for every prime `p ≥ 5`,
`∏ y ∈ Ico 1 p, ((y : ZMod (p ^ 3)) + p) = ∏ y ∈ Ico 1 p, (y : ZMod (p ^ 3))`.

Method:
1. Factor out `∏ y ∈ Ico 1 p, (y : ZMod (p ^ 3))` using `y⁻¹ * y = 1`, reducing to
   `∏ y ∈ Ico 1 p, (1 + P * y⁻¹) = 1` where `P = (p : ZMod (p ^ 3))` satisfies `P ^ 3 = 0`.
2. Expand `2 * ∏ y ∈ s, (1 + P * a y) = 2 + 2 * P * S₁ + P ^ 2 * (S₁ ^ 2 - S₂)` by
   induction on `s`, where `S₁ = ∑ a y` and `S₂ = ∑ (a y) ^ 2`.
3. Show `P ^ 2 * S₂ = 0` in `ZMod (p ^ 3)` because `∑ y ∈ Ico 1 p, (y : ZMod p)⁻² = 0`
   for `p ≥ 5` (via scaling by `2` in `ZMod p`, where `2 ^ 2 - 1 = 3 ≠ 0`).
4. Reflect `y ↦ p - y` to get `2 * P * S₁ = -P ^ 2 * S₂ = 0`, hence `P * S₁ = 0` and
   `P ^ 2 * S₁ ^ 2 = (P * S₁) ^ 2 = 0`.
5. Cancel the unit `2` in `ZMod (p ^ 3)`.
-/

namespace MO516909R1H1

open Finset OMA.R_mo_516909_R1

private lemma prod_one_add_mul_two {R : Type*} [CommRing R] {P : R} (hP : P ^ 3 = 0)
    (a : ℕ → R) (s : Finset ℕ) :
    2 * (∏ y ∈ s, (1 + P * a y)) =
      2 + 2 * P * (∑ y ∈ s, a y) + P ^ 2 * ((∑ y ∈ s, a y) ^ 2 - ∑ y ∈ s, (a y) ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, sum_insert hi]
    have hmul : 2 * ((1 + P * a i) * ∏ y ∈ s, (1 + P * a y)) =
        (1 + P * a i) * (2 * ∏ y ∈ s, (1 + P * a y)) := by ring
    rw [hmul, ih]
    generalize a i = x
    generalize (∑ y ∈ s, a y) = v
    generalize (∑ y ∈ s, (a y) ^ 2) = w
    linear_combination x * (v ^ 2 - w) * hP

private lemma sum_zmod_sq_eq_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (∑ x : ZMod p, x ^ 2) = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  have hbij : (∑ x : ZMod p, ((2 : ZMod p) * x) ^ 2) = ∑ x : ZMod p, x ^ 2 :=
    Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod p) h2) _ _ (fun _ => rfl)
  have h4 : (∑ x : ZMod p, ((2 : ZMod p) * x) ^ 2) = 4 * ∑ x : ZMod p, x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [h4] at hbij
  have hmul : (3 : ZMod p) * (∑ x : ZMod p, x ^ 2) = 0 := by
    linear_combination hbij
  exact (mul_eq_zero.mp hmul).resolve_left h3

private lemma sum_Ico_inv_sq_eq_zero_mod_p {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∑ y ∈ Ico 1 p, ((y : ZMod p)⁻¹) ^ 2) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hrange : (∑ y ∈ range p, ((y : ZMod p)⁻¹) ^ 2) = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    refine Finset.sum_bij (fun y _ => (y : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      have h1 := ZMod.val_natCast_of_lt (mem_range.mp ha)
      have h2 := ZMod.val_natCast_of_lt (mem_range.mp hb)
      rw [← h1, ← h2, hab]
    · intro x _
      exact ⟨x.val, mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  have hsplit : (∑ y ∈ range 1, ((y : ZMod p)⁻¹) ^ 2) + ∑ y ∈ Ico 1 p, ((y : ZMod p)⁻¹) ^ 2 =
      ∑ y ∈ range p, ((y : ZMod p)⁻¹) ^ 2 :=
    Finset.sum_range_add_sum_Ico (fun y => ((y : ZMod p)⁻¹) ^ 2) hp.pos
  simp only [Finset.sum_range_one, Nat.cast_zero, inv_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hsplit
  rw [hsplit, hrange]
  have hbij : (∑ x : ZMod p, (x⁻¹) ^ 2) = ∑ x : ZMod p, x ^ 2 :=
    Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ (fun _ => rfl)
  rw [hbij]
  exact sum_zmod_sq_eq_zero hp5

private lemma p_sq_mul_eq_zero_of_cast_zero {p : ℕ} (hp : p.Prime) (x : ZMod (p ^ 3))
    (hx : ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) x = 0) :
    (p : ZMod (p ^ 3)) ^ 2 * x = 0 := by
  let _ : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have hval_cast : (x.val : ZMod p) = 0 := by
    have h1 : ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) (x.val : ZMod (p ^ 3)) =
        (x.val : ZMod p) := map_natCast _ _
    rw [ZMod.natCast_zmod_val] at h1
    exact h1.symm.trans hx
  have hdvd : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp hval_cast
  rcases hdvd with ⟨q, hq⟩
  have hx' : x = (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) := by
    rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]
  have hp3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hx']
  linear_combination (q : ZMod (p ^ 3)) * hp3

end MO516909R1H1

theorem OMA.solution : OMA.R_mo_516909_R1.H1 := by
  intro p hp hp5
  let _ : Fact p.Prime := ⟨hp⟩
  let P : ZMod (p ^ 3) := (p : ZMod (p ^ 3))
  have hP3 : P ^ 3 = 0 := by
    dsimp only [P]
    rw [← Nat.cast_pow, ZMod.natCast_self]
  let u : ℕ → ZMod (p ^ 3) := fun y => (y : ZMod (p ^ 3))⁻¹
  have hu : ∀ y ∈ Finset.Ico 1 p, u y * (y : ZMod (p ^ 3)) = 1 := fun y hy =>
    (ZMod.inv_mul_eq_one_of_isUnit (OMA.R_mo_516909_R1.unitOfMem hp hy) _).mpr rfl
  have hfactor : (∏ y ∈ Finset.Ico 1 p, ((y : ZMod (p ^ 3)) + P)) =
      (∏ y ∈ Finset.Ico 1 p, (y : ZMod (p ^ 3))) * (∏ y ∈ Finset.Ico 1 p, (1 + P * u y)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y hy => ?_
    linear_combination -P * hu y hy
  rw [hfactor]
  suffices hprod1 : (∏ y ∈ Finset.Ico 1 p, (1 + P * u y)) = 1 by
    rw [hprod1, mul_one]
  let S₁ : ZMod (p ^ 3) := ∑ y ∈ Finset.Ico 1 p, u y
  let S₂ : ZMod (p ^ 3) := ∑ y ∈ Finset.Ico 1 p, (u y) ^ 2
  have hS2_zero : P ^ 2 * S₂ = 0 := by
    apply MO516909R1H1.p_sq_mul_eq_zero_of_cast_zero hp S₂
    rw [map_sum]
    have hterm : ∀ y ∈ Finset.Ico 1 p,
        ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) ((u y) ^ 2) =
          ((y : ZMod p)⁻¹) ^ 2 := by
      intro y hy
      rw [map_pow]
      congr 1
      have hy_ne : (y : ZMod p) ≠ 0 := by
        rcases Finset.mem_Ico.mp hy with ⟨h1, hlt⟩
        intro h
        have hd := (ZMod.natCast_eq_zero_iff y p).mp h
        have hle := Nat.le_of_dvd (by omega) hd
        omega
      have hmul := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p)) (hu y hy)
      simp only [map_mul, map_natCast, map_one] at hmul
      apply mul_right_cancel₀ hy_ne
      rw [hmul, inv_mul_cancel₀ hy_ne]
    rw [Finset.sum_congr rfl hterm]
    exact MO516909R1H1.sum_Ico_inv_sq_eq_zero_mod_p hp hp5
  have hpair : ∀ y ∈ Finset.Ico 1 p, P * (u y + u (p - y)) = -P ^ 2 * (u y) ^ 2 := by
    intro y hy
    rcases Finset.mem_Ico.mp hy with ⟨h1, hlt⟩
    have hpy : p - y ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have huy := hu y hy
    have hupy := hu (p - y) hpy
    have hcast_py : ((p - y : ℕ) : ZMod (p ^ 3)) = P - (y : ZMod (p ^ 3)) := by
      rw [Nat.cast_sub (by omega)]
    rw [hcast_py] at hupy
    have hsum_u : u y + u (p - y) = P * u y * u (p - y) := by
      apply (OMA.R_mo_516909_R1.unitOfMem hp hy).mul_right_cancel
      apply (OMA.R_mo_516909_R1.unitOfMem hp hpy).mul_right_cancel
      rw [hcast_py]
      linear_combination (P - (y : ZMod (p ^ 3))) * huy + (y : ZMod (p ^ 3)) * hupy -
        P * (u (p - y) * (P - (y : ZMod (p ^ 3)))) * huy - P * hupy
    have hsq_u : P ^ 2 * u (p - y) = -P ^ 2 * u y := by
      linear_combination P ^ 2 * hsum_u + u y * u (p - y) * hP3
    linear_combination P * hsum_u + u y * hsq_u
  have hreflect : (∑ y ∈ Finset.Ico 1 p, u (p - y)) = S₁ := by
    refine Finset.sum_bij' (fun y _ => p - y) (fun y _ => p - y) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy; rcases Finset.mem_Ico.mp hy with ⟨_, _⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro y hy; rcases Finset.mem_Ico.mp hy with ⟨_, _⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro y hy; rcases Finset.mem_Ico.mp hy with ⟨_, _⟩; omega
    · intro y hy; rcases Finset.mem_Ico.mp hy with ⟨_, _⟩; omega
  have h2PS1 : 2 * P * S₁ = 0 := by
    have h1 : 2 * P * S₁ = ∑ y ∈ Finset.Ico 1 p, P * (u y + u (p - y)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hreflect]
      ring
    rw [h1, Finset.sum_congr rfl hpair, ← Finset.mul_sum]
    change -P ^ 2 * S₂ = 0
    linear_combination -hS2_zero
  have h2unit : IsUnit (2 : ZMod (p ^ 3)) := by
    simpa using OMA.R_mo_516909_R1.unitOfMem hp (y := 2) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have hPS1 : P * S₁ = 0 := by
    apply h2unit.mul_left_cancel
    rw [mul_zero, ← mul_assoc]
    exact h2PS1
  have hexp := MO516909R1H1.prod_one_add_mul_two hP3 u (Finset.Ico 1 p)
  apply h2unit.mul_left_cancel
  rw [mul_one, hexp]
  change 2 + 2 * P * S₁ + P ^ 2 * (S₁ ^ 2 - S₂) = 2
  linear_combination h2PS1 + (P * S₁) * hPS1 - hS2_zero
