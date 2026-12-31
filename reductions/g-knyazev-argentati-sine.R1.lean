import OMAStatements.S_g_knyazev_argentati_sine

/-!
A split of the sine bound for changes in Ritz values into two cases. For given `A, X, Y` and
`m ≤ k`, the first case holds when at least one of these is true: some `m` indices with the largest
changes have changes of one weak sign, or all principal angles are equal, or the products
`sⱼ sin θⱼ` for `j ≤ m` are all equal. The second case holds when none of the three is true.
The split proves nothing by itself.
-/

namespace OMA.R_g_knyazev_argentati_sine_R1

open Matrix OMA.S_g_knyazev_argentati_sine

/-- The bound holds for `m` if some `m` largest changes `|λᵢ(X*AX) - λᵢ(Y*AY)|` come from differences that are all `≥ 0` or all `≤ 0`, or all `k` sines are equal, or the products `sⱼ sin θⱼ` with `j ≤ m` are all equal. -/
def H1 : Prop :=
  ∀ (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian), Xᴴ * X = 1 → Yᴴ * Y = 1 → ∀ m ≤ k,
      ((∃ I : Finset (Fin k), I.card = m ∧
          (∑ i ∈ I, |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) =
            topSum ((List.finRange k).map fun i =>
              |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ∧
          ((∀ i ∈ I, (eigs _ hY).getD i 0 ≤ (eigs _ hX).getD i 0) ∨
            (∀ i ∈ I, (eigs _ hX).getD i 0 ≤ (eigs _ hY).getD i 0))) ∨
        (∀ j < k, (sines X Y hM).getD j 0 = (sines X Y hM).getD 0 0) ∨
        (∀ j < m, spread A hA (j + 1) * (sines X Y hM).getD j 0 =
          spread A hA 1 * (sines X Y hM).getD 0 0)) →
      topSum ((List.finRange k).map fun i =>
          |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
        ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0

/-- The bound holds for `m` if no `m` largest changes come from differences that are all `≥ 0` or all `≤ 0`, and the `k` sines are not all equal, and the products `sⱼ sin θⱼ` with `j ≤ m` are not all equal. -/
def H2 : Prop :=
  ∀ (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian), Xᴴ * X = 1 → Yᴴ * Y = 1 → ∀ m ≤ k,
      ¬((∃ I : Finset (Fin k), I.card = m ∧
          (∑ i ∈ I, |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) =
            topSum ((List.finRange k).map fun i =>
              |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ∧
          ((∀ i ∈ I, (eigs _ hY).getD i 0 ≤ (eigs _ hX).getD i 0) ∨
            (∀ i ∈ I, (eigs _ hX).getD i 0 ≤ (eigs _ hY).getD i 0))) ∨
        (∀ j < k, (sines X Y hM).getD j 0 = (sines X Y hM).getD 0 0) ∨
        (∀ j < m, spread A hA (j + 1) * (sines X Y hM).getD j 0 =
          spread A hA 1 * (sines X Y hM).getD 0 0)) →
      topSum ((List.finRange k).map fun i =>
          |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
        ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0

theorem main : H1 → H2 → type_of% @OMA.S_g_knyazev_argentati_sine.main := by
  intro h₁ h₂ d k A X Y hA hX hY hM oX oY m hm
  exact (Classical.em _).elim (h₁ d k A X Y hA hX hY hM oX oY m hm)
    (h₂ d k A X Y hA hX hY hM oX oY m hm)

end OMA.R_g_knyazev_argentati_sine_R1
