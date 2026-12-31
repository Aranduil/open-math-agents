import OMAReductions.R_surjective_ca_dense_periodic_R1_H2_R2
import Mathlib

-- Credit: @GusEllerm

-- Direct count: with `k` free gaps of length `2 * R` between `k + 1` copies of `w`, surjectivity
-- makes the gap words an injective function of the `k + 1` input blocks, all of which lie in `S`.
theorem OMA.solution : OMA.R_surjective_ca_dense_periodic_R1_H2_R2.H1 := by
  intro n M R hn hM F hsurj hloc w S hS
  by_contra! hlt
  have hb : (0 : ℝ) < (n ^ (2 * R) : ℕ) := Nat.cast_pos.2 (Nat.pow_pos hn)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 hb)
    ((div_lt_one hb).2 (Nat.cast_lt.2 hlt))
  rw [div_pow, div_lt_div_iff₀ (pow_pos hb k) hb, one_mul] at hk
  norm_cast at hk
  obtain ⟨D, hD⟩ : ∃ D, D = M + 2 * R := ⟨_, rfl⟩
  have hD0 : 0 < D := by omega
  let Y : (Fin k → Fin (2 * R) → Fin n) → ℕ → Fin n := fun g s =>
    if h : s % D < M then w ⟨_, h⟩
    else if h' : s / D < k then g ⟨_, h'⟩ ⟨s % D - M, by have := Nat.mod_lt s hD0; omega⟩
    else ⟨0, hn⟩
  choose x hx using fun g => hsurj fun t => Y g (t - R).toNat
  have hxY : ∀ g (s : ℕ), F (x g) (R + s) = Y g s := fun g s => by simp [hx]
  have hmem : ∀ g (q : Fin (k + 1)), (fun a : Fin (M + 2 * R) => x g (a.val + D * q.val : ℕ)) ∈ S :=
    fun g q => hS (fun t => x g (t + (D * q.val : ℕ))) fun i => by
      rw [hloc _ (x g) _ (R + (D * q.val + i.val : ℕ)), hxY]
      · simp [Y, Nat.mod_eq_of_lt (show i.val < D by omega)]
      · exact fun d _ => congrArg (x g) (by push_cast; ring)
  have hinj : Function.Injective fun g q => (⟨_, hmem g q⟩ : S) := by
    intro g g' h
    funext q j
    have hgap : ∀ g : Fin k → Fin (2 * R) → Fin n,
        F (x g) (R + (D * q.val + (M + j.val) : ℕ)) = g q j := fun g => by
      have hj : M + j.val < D := by omega
      rw [hxY]
      simp [Y, Nat.mul_add_div hD0, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
    rw [← hgap g, ← hgap g']
    refine hloc _ _ _ _ fun d hd => ?_
    lift (R : ℤ) + (D * q.val + (M + j.val) : ℕ) + d to ℕ using by omega with e he
    have hq : D * q.val + D ≤ D * k := Nat.mul_le_mul_left D q.isLt
    have heD : e < D * k + D := by omega
    have := congrFun (congrArg Subtype.val (congrFun h ⟨e / D, Nat.div_lt_of_lt_mul heD⟩))
      ⟨e % D, by have := Nat.mod_lt e hD0; omega⟩
    simpa only [Nat.mod_add_div] using this
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, pow_succ] at this
  exact not_lt.2 (this.trans (Nat.mul_le_mul_left _ hlt.le)) hk
