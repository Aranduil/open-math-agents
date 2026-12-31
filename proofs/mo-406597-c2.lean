import OMAStatements.S_mo_406597_c2

-- Upstream: lefttosolve statements/mo-406597-c2.lean (declaration OMA.S_mo_406597_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof: with f(x) = (1 + χ(x)χ(x-1))(1 + χ(x)χ(x+1)), the three sums Σχ(x)χ(x±1) and Σχ(x-1)χ(x+1)
-- are -1 (Jacobi sum of χ with itself, then the substitutions x ↦ -x, x ↦ x + 1, x ↦ 2x + 1),
-- so Σ f = q - 3 - χ(-1). Without a run f vanishes off {0, 1, -1} and is ≤ 1, 2, 2 there, so q ≤ 9.
-- Prime fields: `chi` is `quadraticChar (ZMod p)`; p = 3, 5, 7 are checked by `decide`.

namespace OMA.P_mo_406597_c2

section Field

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma vals (a : F) : quadraticChar F a = 0 ∨ quadraticChar F a = 1 ∨ quadraticChar F a = -1 := by
  by_cases ha : a = 0
  · left; simp [ha]
  · right; exact quadraticChar_dichotomy ha

lemma sum_shift (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F x * quadraticChar F (x + 1) = -1 := by
  set χ := quadraticChar F
  have hj := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
  rw [(quadraticChar_isQuadratic F).inv] at hj
  unfold jacobiSum at hj
  have h1 : ∑ x : F, χ x * χ (x + 1) = ∑ x : F, χ (-x) * χ (-x + 1) :=
    (Fintype.sum_equiv (Equiv.neg F) _ _ (fun x => by simp)).symm
  have h2 : ∀ x : F, χ (-x) * χ (-x + 1) = χ (-1) * (χ x * χ (1 - x)) := by
    intro x
    rw [neg_eq_neg_one_mul x, map_mul, neg_one_mul, neg_add_eq_sub]
    ring
  rw [h1, Finset.sum_congr rfl (fun x _ => h2 x), ← Finset.mul_sum, hj]
  have := quadraticChar_sq_one (F := F) (neg_ne_zero.2 (one_ne_zero (α := F)))
  simp only [χ] at this ⊢
  linear_combination -this

lemma sum_shift' (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F x * quadraticChar F (x - 1) = -1 := by
  rw [← sum_shift hF]
  refine Fintype.sum_equiv (Equiv.addRight (-1 : F)) _ _ (fun x => ?_)
  simp only [Equiv.coe_addRight, ← sub_eq_add_neg, sub_add_cancel]
  ring

lemma sum_two (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F (x - 1) * quadraticChar F (x + 1) = -1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hbij : Function.Bijective (fun y : F => 2 * y + 1) := by
    rw [← Finite.injective_iff_bijective]
    intro a b hab
    simpa [h2] using hab
  rw [← sum_shift hF]
  symm
  refine Fintype.sum_bijective _ hbij _ _ (fun y => ?_)
  have e1 : 2 * y + 1 - 1 = 2 * y := by ring
  have e2 : 2 * y + 1 + 1 = 2 * (y + 1) := by ring
  rw [e1, e2, map_mul, map_mul]
  have := quadraticChar_sq_one (F := F) h2
  linear_combination (-(quadraticChar F y * quadraticChar F (y + 1))) * this

lemma sum_sq (a : F → ℤ) :
    ∑ x : F, quadraticChar F x ^ 2 * a x = ∑ x : F, a x - a 0 := by
  have : ∀ x : F, quadraticChar F x ^ 2 * a x = a x - if x = 0 then a x else 0 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [if_neg hx, quadraticChar_sq_one hx]; ring
  rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

theorem field_run (hF : ringChar F ≠ 2) (hq : 9 < Fintype.card F) :
    ∃ x : F, quadraticChar F (x - 1) = quadraticChar F x ∧
      quadraticChar F x = quadraticChar F (x + 1) := by
  set χ := quadraticChar F with hχ
  by_contra hno
  push Not at hno
  let f : F → ℤ := fun x => (1 + χ x * χ (x - 1)) * (1 + χ x * χ (x + 1))
  -- the exact sum
  have hsum : ∑ x : F, f x = (Fintype.card F : ℤ) - 3 - χ (-1) := by
    have hexp : ∀ x : F, f x = 1 + χ x * χ (x - 1) + χ x * χ (x + 1) +
        χ x ^ 2 * (χ (x - 1) * χ (x + 1)) := fun x => by simp only [f]; ring
    rw [Finset.sum_congr rfl (fun x _ => hexp x), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, sum_shift' hF, sum_shift hF,
      sum_sq (fun x => χ (x - 1) * χ (x + 1)), sum_two hF]
    simp
    ring
  -- the bound in the absence of a run
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h1m : (1 : F) ≠ -1 := by
    intro h
    apply h2
    linear_combination h
  have hpt : ∀ x : F, f x ≤ (if x = 0 then 1 else 0) + (if x = 1 then 2 else 0) +
      (if x = -1 then 2 else 0) := by
    intro x
    have key : ∀ a b c : ℤ, (a = 0 ∨ a = 1 ∨ a = -1) → (b = 0 ∨ b = 1 ∨ b = -1) →
        (c = 0 ∨ c = 1 ∨ c = -1) → (a = b → b ≠ c) →
        (1 + b * a) * (1 + b * c) ≤ (if b = 0 then 1 else 0) + (if a = 0 then 2 else 0) +
          (if c = 0 then 2 else 0) := by
      intro a b c ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> decide
    have := key _ _ _ (vals (x - 1)) (vals x) (vals (x + 1)) (hno x)
    have e0 : (quadraticChar F x = 0) ↔ x = 0 := quadraticChar_eq_zero_iff
    have e1 : (quadraticChar F (x - 1) = 0) ↔ x = 1 := quadraticChar_eq_zero_iff.trans sub_eq_zero
    have e2 : (quadraticChar F (x + 1) = 0) ↔ x = -1 := quadraticChar_eq_zero_iff.trans add_eq_zero_iff_eq_neg
    simp only [e0, e1, e2] at this
    exact this
  have hle : ∑ x : F, f x ≤ 5 := by
    calc ∑ x : F, f x ≤ ∑ x : F, ((if x = 0 then (1 : ℤ) else 0) + (if x = 1 then 2 else 0) +
          (if x = -1 then 2 else 0)) := Finset.sum_le_sum (fun x _ => hpt x)
      _ = 5 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp
  have hm1 : χ (-1) ≤ 1 := by
    rcases vals (-1 : F) with h | h | h <;> rw [h] <;> norm_num
  have : (9 : ℤ) < Fintype.card F := by exact_mod_cast hq
  linarith

end Field

open OMA.S_mo_406597_c2

/-- The file's `chi` is the quadratic character of `ZMod p`. -/
lemma chi_eq (p : ℕ) [Fact p.Prime] (a : ℕ) : chi p a = quadraticChar (ZMod p) (a : ZMod p) := by
  unfold chi
  by_cases ha : a % p = 0
  · have : (a : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero ha
    simp [ha, this]
  · have ha' : (a : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => ha (Nat.mod_eq_zero_of_dvd h)
    rw [if_neg ha]
    have hsq : (∃ x ∈ Finset.range p, x * x % p = a % p) ↔ IsSquare (a : ZMod p) := by
      constructor
      · rintro ⟨x, -, hx⟩
        refine ⟨(x : ZMod p), ?_⟩
        have : ((x * x : ℕ) : ZMod p) = (a : ZMod p) := (ZMod.natCast_eq_natCast_iff' _ _ _).2 hx
        rw [← this]; push_cast; ring
      · rintro ⟨r, hr⟩
        refine ⟨r.val, Finset.mem_range.2 (ZMod.val_lt r), ?_⟩
        rw [← ZMod.natCast_eq_natCast_iff']
        push_cast
        rw [ZMod.natCast_zmod_val, hr]
    by_cases h : ∃ x ∈ Finset.range p, x * x % p = a % p
    · rw [if_pos h, (quadraticChar_one_iff_isSquare ha').2 (hsq.1 h)]
    · rw [if_neg h, quadraticChar_neg_one_iff_not_isSquare.2 (fun h' => h (hsq.2 h'))]

end OMA.P_mo_406597_c2

open OMA.S_mo_406597_c2 OMA.P_mo_406597_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_406597_c2.main := by
  refine ⟨?_, fun F _ _ _ hF hq => field_run hF hq⟩
  intro p hp hp3
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    by_contra hlt
    push Not at hlt
    have : p = 3 ∨ p = 5 ∨ p = 7 := by
      interval_cases p <;> first | omega | (exfalso; norm_num at hp)
    rcases this with rfl | rfl | rfl <;> interval_cases x <;> revert h1 h2 <;> decide
  · intro hp11
    have := Fact.mk hp
    have hF : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]; omega
    have hq : 9 < Fintype.card (ZMod p) := by rw [ZMod.card]; omega
    obtain ⟨y, h1, h2⟩ := field_run hF hq
    refine ⟨y.val, ZMod.val_lt y, ?_, ?_⟩
    · rw [chi_eq, chi_eq]
      have : ((y.val + p - 1 : ℕ) : ZMod p) = y - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; simp
      rw [this, ZMod.natCast_zmod_val]; exact h1
    · rw [chi_eq, chi_eq]
      push_cast
      rw [ZMod.natCast_zmod_val]; exact h2
