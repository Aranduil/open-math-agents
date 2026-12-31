import OMAReductions.R_Erdos422_erdos_422_R2

-- Reduction Erdos422.erdos_422.R2.H2.R2 of step Erdos422.erdos_422.R2.H2
-- Credit: @granaria

/-
Reduction R2 of Erdos422.erdos_422.R2.H2 via 4-capped collision excess and
sparse late returns (fully constructive: axioms `[propext, Quot.sound]`).

For a cutoff `t`, let `L` be the list of the first `2 * t` values of `f`, and let
  `E(t) = ∑_{m = 0}^{t} min 4 (L.count m - 1)`
be the 4-capped collision excess of `L` on `[0, t]`. Capping each fiber's excess
contribution at 4 prevents a few anomalously large fibers from accounting for the
excess on their own.

- H1 (Sparse late returns): eventually for every `t ≥ B`, at most `t / 20` distinct
  values `≤ t` occur at indices `x > 2 * t` (recorded in a finite list `S` with
  `20 * S.length ≤ t`). Empirical max over `16384 ≤ t ≤ 2,500,000` (tail checked
  through `10^7`): `0.02398` vs threshold `0.05000`.
- H2 (Capped collision excess): for arbitrarily large `t`, `16 * t ≤ 15 * E(t)`.
  Empirical min over `16384 ≤ t ≤ 2,500,000`: `1.08650` vs threshold `1.06667`.

Setting `C := L ++ S ++ List.range (n + 1)` excludes all values `≤ n`, all values
hit on `[1, 2 * t]`, and (by H1) every value `≤ t` hit on `(2 * t, ∞)`. If every
`m ∈ [0, t]` appeared in `C`, then `E(m) + 1 ≤ C.count m`, so summing over
`m ∈ [0, t]` would give `E(t) + (t + 1) ≤ C.length ≤ 2 * t + t / 20 + (n + 1)`,
contradicting H2 once `t > 60 * n`.
-/

namespace OMA.R_Erdos422_erdos_422_R2_H2_R2

/-- Sparse late returns: eventually for all `t ≥ B`, all values `≤ t` attained at
indices `x > 2 * t` lie in a list `S` of length at most `t / 20`. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ B : ℕ, ∀ t : ℕ, B ≤ t →
      ∃ S : List ℕ, 20 * S.length ≤ t ∧
        ∀ x : ℕ+, 2 * t < (x : ℕ) → (f x : ℕ) ≤ t → (f x : ℕ) ∈ S

/-- Four-capped collision excess: for arbitrarily large `t`, the sum of
`min 4 (L.count m - 1)` over `0 ≤ m ≤ t` (where `L` lists the first `2 * t` outputs
of `f`) is at least `16 * t / 15`. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∀ B : ℕ, ∃ t : ℕ, B ≤ t ∧
      let L := (List.range (2 * t)).map (fun i => (f ⟨i + 1, Nat.succ_pos i⟩ : ℕ))
      16 * t ≤ 15 * ((List.range (t + 1)).map (fun m => min 4 (L.count m - 1))).sum

section

private theorem unitBound (a t : ℕ) :
    ((List.range t).map (fun m => if (a == m) = true then 1 else 0)).sum ≤ (1 : ℕ) := by
  induction t with
  | zero => exact Nat.zero_le 1
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    change _ + ((if (a == t) = true then 1 else 0) + 0) ≤ 1
    rcases Nat.decEq a t with h | h
    · rw [if_neg (mt (Eq.mp (Nat.beq_eq_true_eq a t)) h)]
      exact ih
    · subst a
      have z : ((List.range t).map (fun m => if (t == m) = true then 1 else 0)).sum ≤ (0 : ℕ) := by
        have h := List.sum_le_sum (l := List.range t)
          (f := fun m => if (t == m) = true then 1 else 0) (g := fun _ => (0 : ℕ))
          (fun m hm => by
            rw [if_neg (mt (Eq.mp (Nat.beq_eq_true_eq t m))
              (Nat.ne_of_gt (List.mem_range.mp hm)))])
        rw [List.map_const', List.sum_replicate_nat, Nat.mul_zero] at h
        exact h
      rw [if_pos (Eq.mpr (Nat.beq_eq_true_eq t t) rfl)]
      omega

private theorem budget (L : List ℕ) (t : ℕ) :
    ((List.range t).map (fun m => L.count m)).sum ≤ L.length := by
  induction L with
  | nil =>
    simp only [List.count_nil, List.map_const', List.sum_replicate_nat,
      Nat.mul_zero, List.length_nil, le_refl]
  | cons a L ih =>
    simp only [List.count_cons, List.sum_map_add, List.length_cons]
    exact Nat.add_le_add ih (unitBound a t)

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R2.H2 := by
  intro h₁ h₂ f hf n _
  obtain ⟨B, hB⟩ := h₁ f hf
  obtain ⟨t, ht, he⟩ := h₂ f hf (B + 60 * (n : ℕ) + 1)
  obtain ⟨S, hs, hlate⟩ := hB t (by omega)
  let L := (List.range (2 * t)).map (fun i => (f ⟨i + 1, Nat.succ_pos i⟩ : ℕ))
  let C := L ++ S ++ List.range ((n : ℕ) + 1)
  let E := fun m => min 4 (L.count m - 1)
  change 16 * t ≤ 15 * ((List.range (t + 1)).map E).sum at he
  have miss : ∃ m ∈ List.range (t + 1), C.count m = 0 := by
    apply Decidable.byContradiction
    intro no
    have le : ((List.range (t + 1)).map (fun m => E m + 1)).sum ≤ C.length := by
      refine Nat.le_trans (List.sum_le_sum ?_) (budget C (t + 1))
      intro m hm
      have pos : C.count m ≠ 0 := fun h => no ⟨m, hm, h⟩
      unfold E
      unfold C at pos ⊢
      simp only [List.count_append] at pos ⊢
      omega
    rw [List.sum_map_add, List.map_const', List.sum_replicate_nat,
      Nat.mul_one, List.length_range] at le
    unfold C L at le
    rw [List.length_append, List.length_append, List.length_range,
      List.length_map, List.length_range] at le
    omega
  obtain ⟨m, hm, hm0⟩ := miss
  have mt := List.mem_range.mp hm
  unfold C at hm0
  rw [List.count_append, List.count_append] at hm0
  have mn : (n : ℕ) < m := by
    have v := List.count_eq_zero.mp (show (List.range ((n : ℕ) + 1)).count m = 0 by omega)
    rw [List.mem_range] at v
    omega
  refine ⟨⟨m, by omega⟩, ?_, (PNat.coe_lt_coe _ _).mp mn⟩
  intro x hx
  have hy : (f x : ℕ) = m := congrArg (fun z : ℕ+ => (z : ℕ)) hx
  rcases Nat.lt_or_ge (2 * t) (x : ℕ) with h | h
  · have v : m ∈ S := hy ▸ hlate x h (by omega)
    have := List.count_pos_iff.mpr v
    omega
  · have xp := x.pos
    have e : (⟨(x : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = x :=
      Subtype.ext (Nat.sub_add_cancel xp)
    have v : m ∈ L := by
      refine List.mem_map.mpr ⟨(x : ℕ) - 1, List.mem_range.mpr (by omega), ?_⟩
      rw [e, hy]
    have := List.count_pos_iff.mpr v
    omega

end

end OMA.R_Erdos422_erdos_422_R2_H2_R2
