import OMAReductions.R_OeisA234694_conjecture_1_R2

-- Credit: @dchaplinsky

/-!
For each rank i and candidate p in the block [N, 2N), consider the Goldbach
split of the even number q_i + 1 into p and q_i + 1 - p, with q_i the i-th
prime. H1 counts all such splits. H2 bounds the loss per bisection when
keeping pairs in the same subinterval. Initially there is no restriction
on the difference i - p. At width one, the surviving pairs have i = p.

The bounds below are hypotheses. For m = 6,...,17 a direct enumeration
checks both bounds, with equality in H2 at m = 6, b = 1 (17 and 6 pairs).
The conclusion includes an explicit lower bound on the diagonal count.
-/

namespace OMA.R_OeisA234694_conjecture_1_R2_H2_R1

open Finset

/-- A lower bound for the total number of ordered Goldbach splits. -/
def H1 : Prop := ∀ m : ℕ, 6 ≤ m →
  let N := 2 ^ m
  let J := Ico N (2 * N)
  let A := (J ×ˢ J).filter fun z =>
    Nat.Prime z.2 ∧ Nat.Prime (Nat.nth Nat.Prime (z.1 - 1) + 1 - z.2)
  3 * N ^ 2 ≤ (m + 1) ^ 2 * A.card

/-- One-sided dispersion for each level of the dyadic partition. -/
def H2 : Prop := ∀ m : ℕ, 6 ≤ m →
  let N := 2 ^ m
  let J := Ico N (2 * N)
  let A := (J ×ˢ J).filter fun z =>
    Nat.Prime z.2 ∧ Nat.Prime (Nat.nth Nat.Prime (z.1 - 1) + 1 - z.2)
  let C := fun b : ℕ => (A.filter fun z => z.1 / 2 ^ b = z.2 / 2 ^ b).card
  ∀ b : ℕ, b < m → m * C (b + 1) ≤ (2 * m + 5) * C b

theorem iterate_bound {m : ℕ} (C : ℕ → ℕ)
    (step : ∀ b : ℕ, b < m → m * C (b + 1) ≤ (2 * m + 5) * C b) :
    ∀ j ≤ m, m ^ j * C j ≤ (2 * m + 5) ^ j * C 0 := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = m ^ j * (m * C (j + 1)) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ m ^ j * ((2 * m + 5) * C j) := Nat.mul_le_mul_left _ (step j hj)
      _ = (2 * m + 5) * (m ^ j * C j) := by ac_rfl
      _ ≤ (2 * m + 5) * ((2 * m + 5) ^ j * C 0) :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by rw [pow_succ']; ac_rfl

theorem dyadic_count (mass : H1) (balance : H2) (m : ℕ) (hm : 6 ≤ m) :
    let N := 2 ^ m
    let J := Ico N (2 * N)
    let G := J.filter fun p =>
      p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) - p + 1)
    3 * N ^ 2 * m ^ m ≤ (m + 1) ^ 2 * ((2 * m + 5) ^ m * G.card) := by
  intro N J G
  let A := (J ×ˢ J).filter fun z =>
    Nat.Prime z.2 ∧ Nat.Prime (Nat.nth Nat.Prime (z.1 - 1) + 1 - z.2)
  let C := fun b : ℕ => (A.filter fun z => z.1 / 2 ^ b = z.2 / 2 ^ b).card
  have hn : 0 < N := by unfold N; positivity
  have block (x : ℕ) (hx : x ∈ J) : x / N = 1 := by
    obtain ⟨hl, hu⟩ := mem_Ico.mp hx
    have hl' : 1 ≤ x / N := (Nat.le_div_iff_mul_le hn).mpr (by simpa using hl)
    have hu' : x / N < 2 := (Nat.div_lt_iff_lt_mul hn).mpr hu
    omega
  have base : C m = A.card := by
    unfold C
    congr 1
    apply filter_eq_self.mpr
    intro z hz
    obtain ⟨h₁, h₂⟩ := mem_product.mp (mem_filter.mp hz).1
    exact (block _ h₁).trans (block _ h₂).symm
  have diagonal : C 0 ≤ G.card := by
    unfold C
    simp only [pow_zero, Nat.div_one]
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨i,p⟩ hz
      obtain ⟨hzA, he⟩ := mem_filter.mp hz
      change i = p at he
      subst i
      obtain ⟨hJ, hp, hq⟩ := mem_filter.mp hzA
      have hq' : p ≤ Nat.nth Nat.Prime (p - 1) := by
        have := Nat.add_two_le_nth_prime (p - 1)
        omega
      refine mem_filter.mpr ⟨(mem_product.mp hJ).2, hp, ?_⟩
      change Nat.Prime (Nat.nth Nat.Prime (p - 1) + 1 - p) at hq
      change Nat.Prime (Nat.nth Nat.Prime (p - 1) - p + 1)
      rwa [show Nat.nth Nat.Prime (p - 1) - p + 1 =
        Nat.nth Nat.Prime (p - 1) + 1 - p by omega]
    · intro x hx y hy he
      exact Prod.ext ((mem_filter.mp hx).2.trans (he.trans (mem_filter.mp hy).2.symm)) he
  have shrink := iterate_bound C (m := m) (balance m hm) m le_rfl
  rw [base] at shrink
  calc
    _ ≤ (m + 1) ^ 2 * A.card * m ^ m := Nat.mul_le_mul_right _ (mass m hm)
    _ = (m + 1) ^ 2 * (m ^ m * A.card) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (shrink.trans (Nat.mul_le_mul_left _ diagonal))

theorem in_window (mass : H1) (balance : H2) (n : ℕ) (hn : 32 ≤ n) :
    ∃ p : ℕ, n < p ∧ p < 4 * n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (p - 1) - p + 1) := by
  let m := Nat.log 2 n + 1
  have hm : 6 ≤ m := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide : 1 < 2) hn)
  have hlo : n < 2 ^ m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hhi : 2 ^ m ≤ 2 * n := by
    unfold m
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  let J := Ico (2 ^ m) (2 * 2 ^ m)
  let G := J.filter fun p =>
    p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) - p + 1)
  have hcount : 3 * (2 ^ m) ^ 2 * m ^ m ≤ (m + 1) ^ 2 * ((2 * m + 5) ^ m * G.card) :=
    dyadic_count mass balance m hm
  have hpos : 0 < G.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero, Nat.mul_zero] at hcount
    exact (by positivity : 0 < 3 * (2 ^ m) ^ 2 * m ^ m).not_ge hcount
  obtain ⟨p,hp⟩ := card_pos.mp hpos
  obtain ⟨hj, hp'⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  exact ⟨p, by omega, by omega, hp'⟩

theorem main : H1 → H2 → OMA.R_OeisA234694_conjecture_1_R2.H2 := by
  intro mass balance n hn
  obtain ⟨p, hl, hu, hp⟩ := in_window mass balance n (by omega)
  exact ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, by omega⟩, hp⟩⟩

end OMA.R_OeisA234694_conjecture_1_R2_H2_R1
