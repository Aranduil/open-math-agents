import OMAStatements.S_mo_485268
-- Source: https://mathoverflow.net/questions/485268
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b2af64d3bbf70f730d949be82ed5284d7db1f/proofs/mo-485268.lean
-- Credit: @lucataco
-- Darij Grinberg's comment suggests testing the unit condition modulo a prime.

/-!
# Disproof of the conjecture in MathOverflow question 485268

Idea, step by step (all computations take place in `ℤ[S_3]`):

1. Put `a = (0 1)`, `x = 1 + (1 2) - (0 1 2) - (0 2)` and `y = x (1 + a)`, where `(0 1 2)`
   is the cycle 0 ↦ 1 ↦ 2 ↦ 0. A finite computation gives x² = yx = 3x and y = N − 3w,
   where w = (0 1 2) + (0 2) and N is the sum of the six group elements.
   Multiplying yx = 3x on the right by 1 + a gives y² = 3y.
2. Right multiplication by 1 + a sends the left ideal of x onto the left ideal of y.
   Following it by right multiplication by x triples the input. The group ring is
   torsion-free as an additive group, so the first map is injective.
3. If αx = yβ with both factors units, x = α⁻¹yβ. Every permutation fixes N on the
   left, so (a − 1)zN = 0 for every z. Hence (a − 1)x is an integer multiple of 3.
4. Its coefficient at the identity is −1, a contradiction.
-/

open Equiv MonoidAlgebra

namespace OMA.P_mo_485268

abbrev R3 : Type := OMA.S_mo_485268.ZS 3

noncomputable def sg (g : Perm (Fin 3)) : R3 := single g 1

def pa : Perm (Fin 3) := swap 0 1
def pb : Perm (Fin 3) := swap 1 2
def pc : Perm (Fin 3) := swap 0 2
def pr : Perm (Fin 3) := swap 0 1 * swap 1 2
def pr2 : Perm (Fin 3) := swap 1 2 * swap 0 1

lemma perm_cases (g : Perm (Fin 3)) :
    g = 1 ∨ g = pa ∨ g = pb ∨ g = pc ∨ g = pr ∨ g = pr2 := by
  revert g; decide

lemma sg_mul (g h : Perm (Fin 3)) : sg g * sg h = sg (g * h) := by
  simp [sg, single_mul_single]

lemma sg_apply (g h : Perm (Fin 3)) : (sg g).coeff h = if g = h then 1 else 0 := by
  simp [sg, coeff_single, Finsupp.single_apply]

lemma one_eq : (1 : R3) = sg 1 := rfl

noncomputable def X : R3 := sg 1 + sg pb - sg pr - sg pc
noncomputable def Q : R3 := sg 1 + sg pa
noncomputable def Y : R3 := X * Q
noncomputable def N : R3 := sg 1 + sg pa + sg pb + sg pc + sg pr + sg pr2
noncomputable def W : R3 := sg pr + sg pc

lemma identities : X * X = (3 : ℕ) • X ∧ Y * X = (3 : ℕ) • X ∧
    Y = N - (3 : ℤ) • W := by
  refine ⟨?_, ?_, ?_⟩ <;> ext g <;>
    simp only [Y, X, Q, N, W, add_mul, mul_add, sub_mul, mul_sub, sg_mul, coeff_add,
      coeff_sub, coeff_smul, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
      sg_apply] <;>
    rcases perm_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma Y_sq : Y * Y = (3 : ℕ) • Y := by
  change Y * (X * Q) = (3 : ℕ) • (X * Q)
  rw [← mul_assoc, identities.2.1, smul_mul_assoc]

lemma sg_N (h : Perm (Fin 3)) : sg h * N = N := by
  rcases perm_cases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · ext g
    simp only [N, add_mul, mul_add, sg_mul, coeff_add, Finsupp.add_apply, sg_apply]
    rcases perm_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma coeff_key : ((sg pa - 1) * X).coeff 1 = -1 := by
  simp only [one_eq, X, add_mul, mul_add, sub_mul, mul_sub, sg_mul, coeff_add, coeff_sub,
    Finsupp.add_apply, Finsupp.sub_apply, sg_apply]
  decide

lemma annihilate (z : R3) : (sg pa - 1) * (z * N) = 0 := by
  induction z using MonoidAlgebra.induction_on with
  | of m =>
    change (sg pa - 1) * (sg m * N) = 0
    rw [sg_N, sub_mul, sg_N, one_mul, sub_self]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy, add_zero]
  | smul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx, smul_zero]

/-- Right multiplication by `Q`, as a map from the left ideal of `X` to the left ideal of `Y`. -/
noncomputable def phi : Submodule.span R3 {X} →ₗ[R3] Submodule.span R3 {Y} where
  toFun v := ⟨(v : R3) * Q, by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp v.2
    refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
    rw [← ha, smul_eq_mul, smul_eq_mul, Y, mul_assoc]⟩
  map_add' v w := by
    ext1
    simp [add_mul]
  map_smul' r v := by
    ext1
    simp [smul_eq_mul, mul_assoc]

lemma phi_bijective : Function.Bijective phi := by
  have back (v : Submodule.span R3 {X}) : (phi v : R3) * X = (3 : ℕ) • (v : R3) := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp v.2
    change (v : R3) * Q * X = _
    rw [← ha, smul_eq_mul, mul_assoc a X Q]
    change a * Y * X = _
    rw [mul_assoc, identities.2.1, mul_smul_comm]
  constructor
  · intro v w hvw
    have he : (3 : ℕ) • (v : R3) = (3 : ℕ) • (w : R3) := by
      rw [← back, ← back, hvw]
    apply Subtype.ext
    ext g
    have h := congrArg (fun z : R3 => z.coeff g) he
    simp only [coeff_smul, Finsupp.smul_apply] at h
    norm_num [nsmul_eq_mul] at h
    omega
  · intro w
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp w.2
    refine ⟨⟨b * X, Submodule.mem_span_singleton.mpr ⟨b, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    simp only [phi, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hb, smul_eq_mul, Y, mul_assoc]

end OMA.P_mo_485268

open OMA.P_mo_485268 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485268.main) := by
  intro h
  obtain ⟨α, β, hab⟩ := (h 3 X Y identities.1 Y_sq).mp ⟨LinearEquiv.ofBijective phi phi_bijective⟩
  -- X = α⁻¹ * Y * β
  have hX : X = ((α⁻¹ : R3ˣ) : R3) * (Y * (β : R3)) := by
    rw [← hab, ← mul_assoc, Units.inv_mul, one_mul]
  have hkey : (sg pa - 1) * X =
      (3 : ℤ) • (-((sg pa - 1) * ((α⁻¹ : R3ˣ) : R3) * W * (β : R3))) := by
    rw [hX, identities.2.2, ← mul_assoc, ← mul_assoc, mul_sub, mul_smul_comm,
      mul_assoc _ _ N, annihilate, zero_sub, neg_mul, smul_mul_assoc, smul_neg]
  have := congrArg (fun z : R3 => z.coeff 1) hkey
  simp only [coeff_key, coeff_smul, Finsupp.smul_apply, smul_eq_mul] at this
  omega
