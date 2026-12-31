import OMAStatements.S_mo_515583

namespace OMA.R_mo_515583_R1

/-- 每层给平方因子 d² 附加一对乘积为 d 的正整数。 -/
def H1 : Prop :=
  let F : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ f n => ∑ d ∈ n.divisors.filter (fun d => d * d ∣ n), d.divisors.card * f d)
  let W : ℕ → ℕ := fun x =>
    ∑ n ∈ Finset.Icc 1 x,
      (∑ p ∈ n.divisorsAntidiagonal,
        (p.2.divisorsAntidiagonal.filter fun q => p.1 < q.1 ∧ p.1 ≤ q.2).card) *
          F x.bits.length.bits.length n
  ∀ x : ℕ, W x % 3 = x.primeCounting % 3

/-- 对任意原机器，增加一次从低位到高位扫描输出栈的过程。 -/
def H2 : Prop :=
  ∀ M : Turing.TM2ComputableAux Bool Bool, ∃ N : Turing.TM2ComputableAux Bool Bool,
    ∀ (w : List Bool) (y t : ℕ),
      Nonempty (Turing.TM2OutputsInTime M.tm (w.map M.inputAlphabet.symm)
        (some ((Nat.bits y).map M.outputAlphabet.symm)) t) →
      Nonempty (Turing.TM2OutputsInTime N.tm (w.map N.inputAlphabet.symm)
        (some ((Nat.bits (y % 3)).map N.outputAlphabet.symm)) ((Nat.bits y).length + 1 + t))

/-- 包含扫描步骤的总时间在正整数上有统一的四次方根上界。 -/
def H3 : Prop :=
  ∀ C q : ℕ, ∃ D : ℝ, ∀ x : ℕ, 1 ≤ x →
    ((q * (x.bits.length + 2) + 1 +
      ⌊(C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (Nat.bits x).length /
        Real.sqrt (Real.logb 2 ((Nat.bits x).length + 2)))⌋₊ : ℕ) : ℝ) ≤
        D * (x : ℝ) ^ ((1 : ℝ) / 2 - 1 / 4)

/-- 在缩小的变量范围上计数。输出长度至多为输入长度的线性函数。 -/
def H4 : Prop :=
  let F : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ f n => ∑ d ∈ n.divisors.filter (fun d => d * d ∣ n), d.divisors.card * f d)
  let W : ℕ → ℕ := fun x =>
    ∑ n ∈ Finset.Icc 1 x,
      (∑ p ∈ n.divisorsAntidiagonal,
        (p.2.divisorsAntidiagonal.filter fun q => p.1 < q.1 ∧ p.1 ≤ q.2).card) *
          F x.bits.length.bits.length n
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (C q : ℕ), ∀ x : ℕ,
    (W x).bits.length ≤ q * (x.bits.length + 2) ∧
      Nonempty (Turing.TM2OutputsInTime M.tm ((Nat.bits x).map M.inputAlphabet.symm)
        (some ((Nat.bits (W x)).map M.outputAlphabet.symm))
        ⌊(C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (Nat.bits x).length /
        Real.sqrt (Real.logb 2 ((Nat.bits x).length + 2)))⌋₊)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_515583.main := by
  intro h₁ h₂ h₃ h₄
  unfold H1 at h₁
  unfold H4 at h₄
  dsimp only at h₁ h₄
  obtain ⟨M, C, q, h⟩ := h₄
  obtain ⟨N, hN⟩ := h₂ M
  obtain ⟨D, hD⟩ := h₃ C q
  refine ⟨1/4, by norm_num, N, D, fun x hx => ?_⟩
  obtain ⟨ht, out⟩ := h x
  have v := hN _ _ _ out
  rw [h₁ x] at v
  refine ⟨_, le_trans ?_ (hD x hx), v⟩
  exact Nat.cast_le.mpr (Nat.add_le_add (Nat.add_le_add ht le_rfl) le_rfl)

end OMA.R_mo_515583_R1
