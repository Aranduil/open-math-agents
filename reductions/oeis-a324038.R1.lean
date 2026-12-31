import OMAStatements.S_oeis_a324038
import Mathlib

/-!
# Reduction oeis-a324038.R1

`∃!` splits into uniqueness and existence. Uniqueness holds outright and is proved below as
`H1_holds`: every label is odd, and the map `par` sends each child back to its parent, so a label
in row `n` reaches `1` after exactly `n` steps of `par` (and `1` lies only in row `0`). Hence the
level of a label is determined, and each row has no repeated labels. Existence (`H2`) says the
tree reaches every odd number; it is the Collatz-type part of the claim.
-/

namespace OMA.R_oeis_a324038_R1

open OMA.S_oeis_a324038

/-- The parent of an odd label, inverting `children`. -/
private def par (c : ℕ) : ℕ :=
  if c % 8 = 1 then (3 * c + 1) / 4 else if c % 8 = 5 then (c - 1) / 4 else (3 * c + 1) / 2

/-- Uniqueness: a label occurs at most once in the whole tree. -/
def H1 : Prop :=
  ∀ (o : ℕ) (p q : (Σ n : ℕ, Fin (row n).length)),
    (row p.1)[p.2] = o → (row q.1)[q.2] = o → p = q

/-- Existence: every positive odd integer occurs in the tree. -/
def H2 : Prop :=
  ∀ o : ℕ, Odd o → ∃ p : (Σ n : ℕ, Fin (row n).length), (row p.1)[p.2] = o

theorem par_children (m : ℕ) (hm : m % 2 = 1) :
    ∀ c ∈ children m, par c = m ∧ c % 2 = 1 := by
  intro c hc
  have h6 : m % 6 = 1 ∨ m % 6 = 3 ∨ m % 6 = 5 := by omega
  rcases h6 with h | h | h
  · simp only [children, h, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl <;> (unfold par; split_ifs <;> omega)
  · simp only [children, h, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    subst hc; unfold par; split_ifs <;> omega
  · simp only [children, h, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl <;> (unfold par; split_ifs <;> omega)

theorem children_nodup (m : ℕ) (hm : m % 2 = 1) : (children m).Nodup := by
  have h6 : m % 6 = 1 ∨ m % 6 = 3 ∨ m % 6 = 5 := by omega
  rcases h6 with h | h | h
  · simp only [children, h, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true]
    omega
  · simp [children, h]
  · simp only [children, h, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true]
    omega

theorem row_succ_odd : ∀ n, ∀ c ∈ row (n + 1), c % 2 = 1 := by
  intro n
  induction n with
  | zero => intro c hc; simp [row] at hc; omega
  | succ n ih =>
    intro c hc
    rw [show n + 1 + 1 = n + 2 by omega, row, List.mem_flatMap] at hc
    obtain ⟨m, hm, hc⟩ := hc
    exact (par_children m (ih m hm) c hc).2

theorem row_odd (n : ℕ) : ∀ c ∈ row n, c % 2 = 1 := by
  cases n with
  | zero => intro c hc; simp [row] at hc; omega
  | succ n => exact row_succ_odd n

theorem row_par : ∀ n, ∀ c ∈ row (n + 1), par c ∈ row n := by
  intro n c hc
  cases n with
  | zero =>
    simp [row] at hc
    subst hc
    simp [row, par]
  | succ n =>
    rw [show n + 1 + 1 = n + 2 by omega, row, List.mem_flatMap] at hc
    obtain ⟨m, hm, hc⟩ := hc
    rw [(par_children m (row_odd _ m hm) c hc).1]
    exact hm

theorem one_not_mem : ∀ n, 1 ∉ row (n + 1) := by
  intro n
  induction n with
  | zero => simp [row]
  | succ n ih =>
    intro h
    have := row_par (n + 1) 1 h
    simp only [par] at this
    exact ih this

theorem par_iter : ∀ n c, c ∈ row n → par^[n] c = 1 ∧ ∀ k < n, par^[k] c ≠ 1 := by
  intro n
  induction n with
  | zero =>
    intro c hc
    simp [row] at hc
    subst hc
    simp
  | succ n ih =>
    intro c hc
    obtain ⟨h1, h2⟩ := ih (par c) (row_par n c hc)
    refine ⟨by rw [Function.iterate_succ_apply]; exact h1, ?_⟩
    intro k hk
    cases k with
    | zero =>
      intro h
      simp only [Function.iterate_zero, id_eq] at h
      subst h
      exact one_not_mem n hc
    | succ k =>
      rw [Function.iterate_succ_apply]
      exact h2 k (by omega)

theorem level_unique {n n' c : ℕ} (h : c ∈ row n) (h' : c ∈ row n') : n = n' := by
  obtain ⟨a1, a2⟩ := par_iter n c h
  obtain ⟨b1, b2⟩ := par_iter n' c h'
  rcases Nat.lt_trichotomy n n' with lt | eq | gt
  · exact absurd a1 (b2 n lt)
  · exact eq
  · exact absurd b1 (a2 n' gt)

theorem row_nodup : ∀ n, (row n).Nodup := by
  intro n
  induction n with
  | zero => simp [row]
  | succ n ih =>
    cases n with
    | zero => simp [row]
    | succ n =>
      rw [show n + 1 + 1 = n + 2 by omega, row, List.nodup_flatMap]
      refine ⟨fun m hm => children_nodup m (row_odd _ m hm), ?_⟩
      refine ih.pairwise_of_forall_ne fun a ha b hb hab => ?_
      intro c hca hcb
      apply hab
      rw [← (par_children a (row_odd _ a ha) c hca).1,
        (par_children b (row_odd _ b hb) c hcb).1]

theorem H1_holds : H1 := by
  rintro o ⟨n, i⟩ ⟨n', i'⟩ h h'
  simp only [Fin.getElem_fin] at h h'
  have hm : o ∈ row n := h ▸ List.getElem_mem _
  have hm' : o ∈ row n' := h' ▸ List.getElem_mem _
  obtain rfl := level_unique hm hm'
  have hi : i = i' := Fin.ext ((row_nodup n).getElem_inj_iff.mp (h.trans h'.symm))
  subst hi
  rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a324038.main := by
  intro h1 h2 o ho
  obtain ⟨p, hp⟩ := h2 o ho
  exact ⟨p, hp, fun q hq => h1 o q p hq hp⟩

end OMA.R_oeis_a324038_R1
