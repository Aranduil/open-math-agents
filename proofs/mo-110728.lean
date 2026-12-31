import OMAStatements.S_mo_110728

-- Source: https://mathoverflow.net/questions/110728 (pointwise curvature comparison)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bfbff6b7d0618229de20b266d6af9e3882a1e21b/proofs/mo-110728.lean
-- Background: Viaclovsky, PCMI lectures, Lecture 5, on the Kulkarni–Nomizu product.

open OMA.S_mo_110728

theorem OMA.solution : type_of% @OMA.S_mo_110728.main := by
  refine ⟨?_, ?_⟩
  · intro R ⟨h1, h2, _, _⟩ hric
    have z1 : ∀ a c d, R a a c d = 0 := fun a c d => by have := h1 a a c d; linarith
    have z2 : ∀ a b c, R a b c c = 0 := fun a b c => by have := h2 a b c c; linarith
    have r00 := hric 0 0
    have r11 := hric 1 1
    have r22 := hric 2 2
    simp only [Ric, Fin.sum_univ_three, z1, z2, zero_add, add_zero] at r00 r11 r22
    have swap (a b : Fin 3) : R a b a b = R b a b a := by
      rw [h1, h2, neg_neg]
    have s1 := swap 1 0
    have s2 := swap 2 0
    have s3 := swap 2 1
    have k1 : R 0 1 0 1 = 0 := by linarith
    have k2 : R 0 2 0 2 = 0 := by linarith
    have k3 : R 1 2 1 2 = 0 := by linarith
    -- For distinct b, d only one term of the contraction can survive.
    have shared (a b d : Fin 3) : R a b a d = 0 := by
      have h := hric b d
      fin_cases a <;> fin_cases b <;> fin_cases d <;>
        simp [Ric, Fin.sum_univ_three, z1, z2, s1, s2, s3, k1, k2, k3] at h ⊢ <;> exact h
    -- Four slots in dimension three force a repeated index.
    intro a b c d
    have rep : a = b ∨ c = d ∨ a = c ∨ a = d ∨ b = c ∨ b = d := by omega
    rcases rep with rfl | rfl | rfl | rfl | rfl | rfl
    · exact z1 _ _ _
    · exact z2 _ _ _
    · exact shared _ _ _
    · rw [h2, shared, neg_zero]
    · rw [h1, shared, neg_zero]
    · rw [h1, h2, shared, neg_zero, neg_zero]
  · intro n hn
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let i3 : Fin n := ⟨3, by omega⟩
    let h : Fin n → Fin n → ℝ := fun a b => (if a = i0 ∧ b = i0 then 1 else 0) - (if a = i1 ∧ b = i1 then 1 else 0)
    let k : Fin n → Fin n → ℝ := fun a b => (if a = i2 ∧ b = i2 then 1 else 0) - (if a = i3 ∧ b = i3 then 1 else 0)
    have hs : ∀ a b, h a b = h b a := fun a b => by simp only [h, and_comm]
    have ks : ∀ a b, k a b = k b a := fun a b => by simp only [k, and_comm]
    have trh : ∑ a, h a a = 0 := by simp [h, Finset.sum_sub_distrib]
    have trk : ∑ a, k a a = 0 := by simp [k, Finset.sum_sub_distrib]
    have hk : ∀ a b d, h a b * k a d = 0 := by
      intro a b d
      by_cases ha : a = i0 ∨ a = i1
      · rcases ha with rfl | rfl <;> simp [k, i0, i1, i2, i3, Fin.ext_iff]
      · push Not at ha
        simp [h, ha.1, ha.2]
    refine ⟨fun a b c d => h a c * k b d + h b d * k a c - h a d * k b c - h b c * k a d, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a b c d; ring
    · intro a b c d; ring
    · intro a b c d
      simp only [hs c a, hs d b, hs c b, hs d a, ks c a, ks d b, ks c b, ks d a]; ring
    · intro a b c d
      simp only [hs c a, hs b a, hs c b, ks c a, ks b a, ks c b]; ring
    · intro b d
      have left (a : Fin n) : h a d * k b a = 0 := by rw [ks b a, hk]
      have right (a : Fin n) : h b a * k a d = 0 := by rw [hs b a, hk]
      simp only [Ric, left, right, sub_zero, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, trh, trk, zero_mul, mul_zero, add_zero]
    · refine ⟨i0, i2, i0, i2, ?_⟩
      simp [h, k, i0, i1, i2, i3, Fin.ext_iff]
