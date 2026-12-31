import OMAStatements.S_mo_403634
-- Source: https://mathoverflow.net/questions/403634
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3269ce8448cfd6d25a361551d584e2e28e722e6e/proofs/mo-403634.lean
-- See also https://ivganev.github.io/notes/files/cover.pdf#page=5 for the kernel.
-- Credit: @yhay81
-- This proves the formalized quaternion and arithmetic identities only.
-- The Thom spectrum calculation is outside the scope of this statement.

open OMA.S_mo_403634

theorem OMA.solution : type_of% @OMA.S_mo_403634.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p1 q1 p2 q2 x
    simp [spin4Act, star_mul, mul_assoc]
  · intro p q x hp hq
    rw [spin4Act, map_mul, map_mul, Quaternion.normSq_star, hp, hq, one_mul, mul_one]
  · intro p q hp hq
    constructor
    · intro hact
      -- Multiplying once on the right handles every test vector, including 1.
      have hcomm (x : Quaternion ℝ) : p * x = x * q := by
        simpa only [spin4Act, mul_assoc, Quaternion.star_mul_self, hq,
          Quaternion.coe_one, mul_one] using congrArg (· * q) (hact x)
      have hpq : p = q := by simpa using hcomm 1
      subst q
      rw [Quaternion.normSq_def'] at hp
      rcases p with ⟨r, i, j, k⟩
      -- The commutators with the first two imaginary basis vectors suffice.
      have comm (x : QuaternionAlgebra ℝ (-1) 0 (-1)) :
          (⟨r, i, j, k⟩ : QuaternionAlgebra ℝ (-1) 0 (-1)) * x = x * ⟨r, i, j, k⟩ := hcomm x
      have hi := congrArg QuaternionAlgebra.imK (comm ⟨0, 0, 1, 0⟩)
      have hj := congrArg QuaternionAlgebra.imK (comm ⟨0, 1, 0, 0⟩)
      have hk := congrArg QuaternionAlgebra.imJ (comm ⟨0, 1, 0, 0⟩)
      simp at hi hj hk
      have hci : i = 0 := by linarith
      have hcj : j = 0 := by linarith
      have hck : k = 0 := by linarith
      change r ^ 2 + i ^ 2 + j ^ 2 + k ^ 2 = 1 at hp
      rw [hci, hcj, hck] at hp
      have hre_sq : r ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hre_sq with hre | hre
      · left
        constructor <;> ext <;> simp [hre, hci, hcj, hck] <;> rfl
      · right
        constructor <;> ext <;> simp [hre, hci, hcj, hck] <;> rfl
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x <;> simp [spin4Act]
  · -- (4) Lie-algebra dimensions for d = 4, 6, 8
    norm_num
