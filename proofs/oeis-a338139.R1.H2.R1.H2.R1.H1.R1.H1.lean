import OMAReductions.R_oeis_a338139_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a338139.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a338139.R1.H2.R1.H2.R1.H1.R1
-- Credit: @yidakra
-- H1 := ∀ n : ℕ, 450 < n → n ≤ 750 → n % 4 = 2 →     (¬ ∃ b z w : ℕ, ((∃ r : ℕ, b = 4 ^ r) ∨ b = 2 ∨ b = 5 ∨ b = 10) ∧       n = b + z ^ 2 + w ^ 2) →     ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧       (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k

namespace OMA.A338139s
/-- `n = m + z ^ 2 + w ^ 2` for some `z, w < 28`. -/
def q (m n : ℕ) : Bool :=
  (List.range 28).any fun z => (List.range 28).any fun w => n == m + z ^ 2 + w ^ 2
lemma Q {m n : ℕ} (h : q m n = true) : ∃ z w : ℕ, n = m + z ^ 2 + w ^ 2 := by
  simp only [q, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨z, -, w, -, e⟩ := h
  exact ⟨z, w, e⟩
/-- Row test: an excluded `n`, or one of the excluded shapes, or a witness of the required shape. -/
def r (n : ℕ) : Bool :=
  n % 4 != 2 || (List.range 5).any (fun e => q (4 ^ e) n) || q 2 n || q 5 n || q 10 n ||
    (List.range 28).any fun x => (List.range 28).any fun y =>
      (List.range 12).any (fun k => x ^ 2 + 26 * y ^ 2 == 11 * x * y + 2 ^ k &&
        (List.range 28).any fun z => (List.range 28).any fun w =>
          Nat.ble z w && n == x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
lemma T0 : ((List.range 60).all fun k => r (451 + k)) = true := by
  decide +kernel
lemma T1 : ((List.range 60).all fun k => r (511 + k)) = true := by
  decide +kernel
lemma T2 : ((List.range 60).all fun k => r (571 + k)) = true := by
  decide +kernel
lemma T3 : ((List.range 60).all fun k => r (631 + k)) = true := by
  decide +kernel
lemma T4 : ((List.range 60).all fun k => r (691 + k)) = true := by
  decide +kernel
lemma T (n : ℕ) (h1 : 451 ≤ n) (h2 : n < 751) : r n = true := by
  have key : ∀ a c : ℕ, ((List.range c).all fun k => r (a + k)) = true → a ≤ n → n < a + c →
      r n = true := by
    intro a c h ha hc
    have := List.all_eq_true.1 h (n - a) (List.mem_range.2 (by omega))
    rwa [show a + (n - a) = n by omega] at this
  rcases Nat.lt_or_ge n 511 with g0 | g0
  · exact key _ _ T0 (by omega) (by omega)
  rcases Nat.lt_or_ge n 571 with g1 | g1
  · exact key _ _ T1 (by omega) (by omega)
  rcases Nat.lt_or_ge n 631 with g2 | g2
  · exact key _ _ T2 (by omega) (by omega)
  rcases Nat.lt_or_ge n 691 with g3 | g3
  · exact key _ _ T3 (by omega) (by omega)
  exact key _ _ T4 (by omega) (by omega)
end OMA.A338139s

open OMA.A338139s in
theorem OMA.solution : OMA.R_oeis_a338139_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n h1 h2 h4 hy
  have h := T n (by omega) (by omega)
  simp only [r, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.any_eq_true,
    List.mem_range, Nat.ble_eq] at h
  rcases h with ((((h | ⟨e, -, h⟩) | h) | h) | h) | ⟨x, -, y, -, k, -, hk, z, -, w, -, hzw, hn⟩
  · exact absurd h4 h
  · obtain ⟨z, w, e'⟩ := Q h
    exact absurd ⟨4 ^ e, z, w, Or.inl ⟨e, rfl⟩, e'⟩ hy
  · obtain ⟨z, w, e'⟩ := Q h
    exact absurd ⟨2, z, w, Or.inr (Or.inl rfl), e'⟩ hy
  · obtain ⟨z, w, e'⟩ := Q h
    exact absurd ⟨5, z, w, Or.inr (Or.inr (Or.inl rfl)), e'⟩ hy
  · obtain ⟨z, w, e'⟩ := Q h
    exact absurd ⟨10, z, w, Or.inr (Or.inr (Or.inr rfl)), e'⟩ hy
  · have hk' : (x : ℤ) ^ 2 + 26 * (y : ℤ) ^ 2 = 11 * (x : ℤ) * (y : ℤ) + 2 ^ k := by exact_mod_cast hk
    exact ⟨x, y, z, w, k, hzw, hn, by linear_combination hk'⟩
