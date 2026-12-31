import OMAStatements.S_oeis_a268255


open OMA.S_oeis_a268255 PowerSeries

def G {n} (s : Fin 3 → Prop) (x : Fin (n+1) → Fin 3) : Prop :=
  ∀ i : Fin n, x i.castSucc = x i.succ → ∀ w < x i.castSucc, s w ∨
    ∃ j < i, x j.castSucc = x j.succ ∧ x j.castSucc = w

theorem cs {n} (t : ℕ) (c b : Fin 3) (z : Fin n → Fin 3) :
    G (·.val < t) (Fin.cons c (Fin.cons b z)) ↔
      (c = b → c.val ≤ t) ∧ G (·.val < if c = b then max t (c+1) else t) (Fin.cons b z) := by
  unfold G
  rw [Fin.forall_fin_succ]
  simp only [Fin.exists_fin_succ, Fin.castSucc_zero, Fin.succ_pos, true_and,
      Fin.succ_lt_succ_iff, Fin.castSucc_succ, Fin.cons_zero, Fin.cons_succ, Fin.not_lt_zero, false_and]
  by_cases e : c = b
  · subst e
    simp
    rw [show (∀ w < c, ↑w < t) ↔ ↑c ≤ t from ⟨fun h => by by_contra! hn; exact (h ⟨t, by omega⟩ hn).false, fun h w hw => by omega⟩]
    refine and_congr_right fun h => ?_
    have k (w : Fin 3) : ↑w < t ∨ c = w ↔ ↑w < t ∨ w ≤ c := by rw [Fin.ext_iff, Fin.le_def]; omega
    simp only [← or_assoc, k]
  · simp [e]

noncomputable def N (n t : ℕ) (c : Fin 3) : ℤ := by
  classical exact ∑ z : Fin n → Fin 3, if G (·.val < t) (Fin.cons c z) then 1 else 0

theorem ss {n} (f : (Fin (n+1) → Fin 3) → ℤ) : ∑ x, f x = ∑ b, ∑ z, f (Fin.cons b z) := by
  rw [← (Fin.consEquiv fun _ => Fin 3).sum_comp f, Fintype.sum_prod_type]; rfl

theorem cst (n t : ℕ) (c : Fin 3) : N (n+1) t c = ∑ b, if c = b → c.val ≤ t then
      N n (if c = b then max t (c+1) else t) b else 0 := by
  classical
  rw [N, ss]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases e : c = b
  · subst e
    by_cases h : c.val ≤ t <;> simp [cs, h, N]
  · simp [cs, e, N]

theorem cf (n) (c : Fin 3) : N n 2 c = 3^n := by
  classical
  have h (z) : G (·.val < 2) (Fin.cons c z : Fin (n+1) → _) := fun i _ w hw => .inl (by omega)
  simp only [N, h]; simp

def S (v : Fin 7 → ℤ) : Fin 7 → ℤ :=
  ![v 3 + v 1 + v 2, v 0 + v 2, v 0 + v 1, v 3 + v 4 + v 5, v 3 + v 6 + v 5, v 3 + v 4, 3 * v 6]

noncomputable def V (n : ℕ) : Fin 7 → ℤ := ![N n 0 0, N n 0 1, N n 0 2, N n 1 0, N n 1 1, N n 1 2, 3^n]

theorem vs (n) : V (n+1) = S (V n) := by
  ext i; fin_cases i <;> simp [V, S, cst, Fin.sum_univ_three, cf, pow_succ] <;> ring

theorem at' (n) : (a n : ℤ) = V n 0 + V n 1 + V n 2 := by
  classical
  have e (x : Fin (n+1) → Fin 3) : RepeatsInOrder x ↔ G (·.val < 0) x := by simp [G, RepeatsInOrder, RepeatAt]
  rw [a, Finset.card_filter]; push_cast; simp only [e, ss, Fin.sum_univ_three]; rfl

theorem rc {K} [Field K] [CharZero K] (n) : (a (n+4) : K) = 7*a (n+3) - 15*a (n+2) + 7*a (n+1) + 6*a n := by
  have : (a (n+4) : ℤ) = 7*a (n+3) - 15*a (n+2) + 7*a (n+1) + 6*a n := by simp only [at', vs]; simp [S]; ring
  exact_mod_cast this

theorem st : a 0 = 3 ∧ a 1 = 7 ∧ a 2 = 17 ∧ a 3 = 42 ∧ a 4 = 106 := by
  have h (t c) : N 0 t c = 1 := by simp [N, G]
  zify; simp only [at']; repeat rw [vs]
  simp [V, S, h]


set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268255.main := by
  obtain ⟨a0,a1,a2,a3,a4⟩ := st
  have r := @rc
  generalize a = f at *
  constructor
  · ring_nf
    ext (_|_|_|_|_|n) <;>
      simp [← map_ofNat C,coeff_X_pow,coeff_X,coeff_mul_X_pow',coeff_X_pow_mul',a1,a2,a3,a4] <;> try norm_num
    linear_combination r (K := ℚ) (n+1)
  · have s := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have hi : 1 / √2 = √2 / 2 := by field_simp; nlinarith [Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)]
    suffices ∀ n, (f n : ℝ) = 2^n + 3^n/2 + (3/4-1/√2)*(1-√2)^n + (3/4+1/√2)*(1+√2)^n from fun n _ => this n
    intro n
    induction n using Nat.strong_induction_on with | h n ih =>
    rcases n with _|_|_|_|n
    all_goals norm_num [a0,a1,a2,a3,hi] <;> grind
