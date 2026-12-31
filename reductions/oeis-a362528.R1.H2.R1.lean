import OMAReductions.R_oeis_a362528_R1

-- Reduction oeis-a362528.R1.H2.R1 of step oeis-a362528.R1.H2
-- Credit: @scsa007316

/-!
Choose the representation with largest Lucas index `d` and root `t`. Every
other square gives a factorization of a Lucas difference with factor separation
`2*t`. Three earlier roots imply `6*t+10 ≤ L_d`. A finite computation settles `d ≤ 12`. For larger indices split off the
known classification of equal-parity square differences (Şiar and Keskin,
Theorem 8, https://doi.org/10.18514/MMN.2021.2852).
-/

namespace OMA.R_oeis_a362528_R1_H2_R1

open OMA.S_oeis_a362528

/-- The same-parity zero-root case of Şiar and Keskin, Theorem 8. Beyond d=12
the only possibility is the family with earlier index zero and d=2 modulo 4. -/
def H1 : Prop := ∀ d i : ℕ, 12 < d → i < d → i % 2 = d % 2 →
  (lucas d - lucas i).sqrt^2 = lucas d - lucas i → i = 0 ∧ d % 4 = 2

/-- Count opposite-parity square gaps. When d is two modulo four, the
same-parity family occupies one of the two places available for earlier roots. -/
def H2 : Prop := ∀ d : ℕ, 12 < d → 500 < lucas d →
  ((Finset.range d).filter fun i => i % 2 ≠ d % 2 ∧ (lucas d - lucas i).sqrt^2 = (lucas d - lucas i)).card ≤ if d % 4 = 2 then 1 else 2

/-- For a positive pivot root t, an earlier root t+h yields the factorization
L_d-L_i=h*(2*t+h). Three earlier roots require 6*t+10 ≤ L_d. -/
def H3 : Prop := ∀ d t : ℕ, 12 < d → 0 < t → 6*t+10 ≤ lucas d →
  500 < lucas d + t^2 →
  ((Finset.range d).filter fun i =>
      let gap := lucas d - lucas i
      let h := (gap + t^2).sqrt - t
      0 < h ∧ gap = h * (2*t+h)).card ≤ 2

section

private lemma lucas_pos (n : ℕ) : 0 < lucas n ∧ 0 < lucas (n+1) := by
  induction n with
  | zero => decide
  | succ n ih => exact ⟨ih.2, by rw [lucas]; omega⟩

private lemma lucas_strict : StrictMono (fun n => lucas (n+1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change lucas (n+1) < lucas (n+2)
  rw [lucas]; have := (lucas_pos n).1; omega

private lemma index_le (n : ℕ) : n ≤ lucas n := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => decide
    | succ n ih => have := lucas_strict (Nat.lt_succ_self n); dsimp at this; omega

private lemma earlier_lt {i d : ℕ} (hd : 3 ≤ d) (hi : i < d) : lucas i < lucas d := by
  rcases i with _ | i
  · change 2 < lucas d; have := index_le d; omega
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    exact lucas_strict (by omega : i < e)

private lemma lucas_injective : Function.Injective lucas := by
  have distinct {i j : ℕ} (lt : i < j) : lucas i ≠ lucas j := by
    by_cases hj : 3 ≤ j
    · exact (earlier_lt hj lt).ne
    · have table : ∀ a b : Fin 3, a.val < b.val → lucas a.val ≠ lucas b.val := by decide
      exact table ⟨i, by omega⟩ ⟨j, by omega⟩ lt
  intro i j eq
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (distinct h eq)
  · exact h
  · exact False.elim (distinct h eq.symm)

-- This finite table is checked by the Lean kernel.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem small_table : ∀ (d : Fin 13) (t : Fin 53),
    ((Finset.range d.val).filter fun i =>
      let gap := lucas d.val - lucas i
      let h := (gap + t.val^2).sqrt - t.val
      0 < h ∧ gap = h * (2*t.val+h)).card ≤ 2 ∨
    lucas d.val + t.val^2 ≤ 500 := by decide +kernel

end

theorem main : H1 → H2 → H3 → OMA.R_oeis_a362528_R1.H2 := by
  intro h1 h2 h3
  let hits (d t : ℕ) : Finset ℕ :=
    ((Finset.range d).filter fun i =>
      let gap := lucas d - lucas i
      let h := (gap + t^2).sqrt - t
      0 < h ∧ gap = h * (2*t+h))
  let oppositeHits (d : ℕ) := (hits d 0).filter fun i => i % 2 ≠ d % 2
  let indices (k : ℕ) : Finset ℕ := (Finset.range (k+1)).filter fun i =>
    lucas i ≤ k ∧ (k - lucas i).sqrt ^ 2 = k - lucas i
  have zero_root {d : ℕ}
      (hd : 12 < d) (hk : 500 < lucas d) : (hits d 0).card ≤ 2 := by
    have parts {i : ℕ} (hi : i ∈ hits d 0) : i < d ∧
        (lucas d - lucas i).sqrt^2 = lucas d - lucas i := by
      obtain ⟨lt, _, eq⟩ := Finset.mem_filter.mp hi
      exact ⟨Finset.mem_range.mp lt, by simpa [pow_two] using eq.symm⟩
    have subother : oppositeHits d ⊆ ((Finset.range d).filter fun i => i % 2 ≠ d % 2 ∧ (lucas d - lucas i).sqrt^2 = (lucas d - lucas i)) := by
      intro i hi
      obtain ⟨hit, par⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (parts hit).1, par, (parts hit).2⟩
    have bound := (Finset.card_le_card subother).trans (h2 d hd hk)
    by_cases two : d % 4 = 2
    · rw [if_pos two] at bound
      have sub : hits d 0 ⊆ insert 0 (oppositeHits d) := by
        intro i hi
        by_cases par : i % 2 = d % 2
        · exact Finset.mem_insert.mpr (Or.inl (h1 d i hd (parts hi).1 par (parts hi).2).1)
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi, par⟩)
      exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by omega))
    · rw [if_neg two] at bound
      have sub : hits d 0 ⊆ oppositeHits d := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨hi, fun par => two (h1 d i hd (parts hi).1 par (parts hi).2).2⟩
      exact (Finset.card_le_card sub).trans bound

  have hit_of_rep {i d t y : ℕ} (hd : 3 ≤ d) (hi : i < d)
      (he : lucas i + y^2 = lucas d + t^2) : i ∈ hits d t := by
    have lt := earlier_lt hd hi
    have sq : lucas d - lucas i + t^2 = y^2 := by omega
    have hy : t < y := by by_contra! h; have := Nat.pow_le_pow_left h 2; omega
    have ey : y = t + (y-t) := by omega
    have gap : lucas d - lucas i = (y-t)*(2*t+(y-t)) := by
      have hsq : (t+(y-t))^2 = y^2 := by rw [← ey]
      nlinarith
    simp only [hits, Finset.mem_filter, Finset.mem_range, sq, Nat.sqrt_eq']
    exact ⟨hi, by omega, gap⟩

  have high_root {d t : ℕ} (hd : 3 ≤ d) (high : lucas d < 6*t+10) :
      (hits d t).card ≤ 2 := by
    let h (i : ℕ) := (lucas d - lucas i + t^2).sqrt - t
    have spec {i : ℕ} (hi : i ∈ hits d t) :
        0 < h i ∧ lucas i + h i * (2*t+h i) = lucas d := by
      obtain ⟨lt, pos, gap⟩ := Finset.mem_filter.mp hi
      have li := earlier_lt hd (Finset.mem_range.mp lt)
      have le : lucas i ≤ lucas d := li.le
      change lucas d - lucas i = h i * (2*t+h i) at gap
      exact ⟨pos, by omega⟩
    have small {i : ℕ} (hi : i ∈ hits d t) : h i ≤ 2 := by
      obtain ⟨_, eq⟩ := spec hi
      have pos : 0 < lucas i := (lucas_pos i).1
      by_contra! big
      have lb : 3*(2*t+3) ≤ h i * (2*t+h i) := Nat.mul_le_mul big (by omega)
      omega
    calc
      (hits d t).card ≤ (Finset.range 2).card := by
        apply Finset.card_le_card_of_injOn (fun i => h i - 1)
        · intro i hi
          apply Finset.mem_range.mpr
          change h i - 1 < 2
          have := small hi
          omega
        · intro i hi j hj eq
          change h i - 1 = h j - 1 at eq
          obtain ⟨pi, ei⟩ := spec hi
          obtain ⟨pj, ej⟩ := spec hj
          have he : h i = h j := by omega
          rw [he] at ei
          have same : lucas i = lucas j := by omega
          exact lucas_injective same
      _ = 2 := Finset.card_range _

  have count_hits {d t : ℕ}
      (hk : 500 < lucas d + t^2) : (hits d t).card ≤ 2 := by
    by_cases three : d < 3
    · have sub : hits d t ⊆ Finset.range d := Finset.filter_subset _ _
      have bound := Finset.card_le_card sub
      rw [Finset.card_range] at bound
      omega
    by_cases bound : 6*t+10 ≤ lucas d
    · by_cases hd : d ≤ 12
      · have small : ∀ j : Fin 13, lucas j.val ≤ 322 := by decide
        have maxD := small ⟨d, by omega⟩
        change lucas d ≤ 322 at maxD
        exact (small_table ⟨d, by omega⟩ ⟨t, by omega⟩).resolve_right (by dsimp; omega)
      · cases t with
        | zero => exact zero_root (by omega) (by simpa using hk)
        | succ t => exact h3 d _ (by omega) (by omega) bound hk
    · exact high_root (by omega) (by omega)

  have index_mem {i y k : ℕ} (h : lucas i + y^2 = k) : i ∈ indices k := by
    have eq : k - lucas i = y^2 := by omega
    have lk : lucas i ≤ k := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((index_le i).trans lk)), lk, ?_⟩
    rw [eq, Nat.sqrt_eq']

  have index_rep {i k : ℕ} (h : i ∈ indices k) : lucas i + (k-lucas i).sqrt^2 = k := by
    simp only [indices, Finset.mem_filter, Finset.mem_range] at h
    omega

  have card_le_indices (k : ℕ) :
      {z : ℕ × ℕ | lucas z.1 + z.2^2 = k}.ncard ≤ (indices k).card := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn Prod.fst
    · rintro ⟨i,y⟩ h; exact index_mem h
    · rintro ⟨i,y⟩ hi ⟨j,z⟩ hj h
      change i = j at h; subst j
      change lucas i + y^2 = k at hi
      change lucas i + z^2 = k at hj
      have hsq : y^2 = z^2 := by omega
      have eq := congrArg Nat.sqrt hsq
      simp only [Nat.sqrt_eq'] at eq
      subst z; rfl
  intro k hk
  apply (card_le_indices k).trans
  by_cases hn : (indices k).Nonempty
  · let d := (indices k).max' hn
    have hd : d ∈ indices k := Finset.max'_mem _ _
    have highest {i : ℕ} (hi : i ∈ indices k) : i ≤ d := Finset.le_max' _ _ hi
    by_cases three : d < 3
    · have sub : indices k ⊆ Finset.range 3 := fun i hi => Finset.mem_range.mpr ((highest hi).trans_lt three)
      simpa only [Finset.card_range] using Finset.card_le_card sub
    · let t := (k-lucas d).sqrt
      have e : lucas d + t^2 = k := index_rep hd
      have sub : indices k ⊆ insert d (hits d t) := by
        intro i hi
        by_cases same : i = d
        · simp [same]
        · apply Finset.mem_insert_of_mem
          exact hit_of_rep (by omega) (lt_of_le_of_ne (highest hi) same) ((index_rep hi).trans e.symm)
      have c := count_hits (d := d) (t := t) (by simpa only [e] using hk)
      exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by omega))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]; decide

end OMA.R_oeis_a362528_R1_H2_R1
