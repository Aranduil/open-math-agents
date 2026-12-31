import OMAReductions.R_oeis_a384004_R1_H2_R1_H4_R1
import Mathlib

/-!
Reduce OMA.R_oeis_a384004_R1_H2_R1_H4_R1.H1 (both eligible powerful numbers k, l have exactly
4 distinct prime factors) by:
1. Proving smooth2357_of_card4_ne: whenever k.primeFactors.card = 4 and k.primeFactors ≠ {2, 3, 5, 7},
   smoothObstruct' {2, 3, 5, 7} n holds (via strict dominance of the sorted 4-tuple).
2. Symmetric three-way split:
   - H1: both have primeFactors = {2, 3, 5, 7};
   - H2: k.primeFactors = {2, 3, 5, 7}, l.primeFactors ≠ {2, 3, 5, 7} (carrying smoothObstruct' {2, 3, 5, 7} m);
   - H3: both ≠ {2, 3, 5, 7} (carrying smoothObstruct' {2, 3, 5, 7} on both n and m).
-/

namespace OMA.R_oeis_a384004_R1_H2_R1_H4_R1_H1_R1
open OMA.S_oeis_a384004

private def smoothObstruct' (P : Finset ℕ) (n : ℕ) : Prop :=
  ∀ t, 0 < t → t.primeFactors ⊆ P →
    ((Finset.Icc 1 t).filter (fun m => m.primeFactors ⊆ P)).card = n → ∃ p ∈ P, ¬ p ∣ t

private def elig' (n k : ℕ) : Prop :=
  1519 < n ∧ 20000000 < k ∧ Powerful k ∧ (¬ ∃ p e : ℕ, p.Prime ∧ k = p ^ e) ∧ A010846 k = n ∧
  (k.primeFactors.card = 2 → 2 ^ 68 < k ∧ 3 * n ≤ (Nat.log 2 k + 3) ^ 2) ∧
  (k.primeFactors.card = 3 → 955514880 ≤ k ∧ 18 * n ≤ (Nat.log 2 k + 4) ^ 3) ∧
  (k.primeFactors.card = 4 → 180 * n ≤ (Nat.log 2 k + 6) ^ 4) ∧
  (6 ≤ k.primeFactors.card → 901800900 ≤ k) ∧
  (∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → ∀ f : ℕ → ℕ,
    (∀ p ∈ k.primeFactors, f p ∈ P) → Set.InjOn f k.primeFactors →
    (∀ p ∈ k.primeFactors, f p ≤ p) →
    ((∃ p ∈ k.primeFactors, f p < p) ∨ ∃ q ∈ P, (∀ p ∈ k.primeFactors, f p ≠ q) ∧ q < k) →
    smoothObstruct' P n)

private theorem smooth2357_of_card4_ne {n k : ℕ} (he : elig' n k)
    (hc : k.primeFactors.card = 4) (hne : k.primeFactors ≠ {2, 3, 5, 7}) :
    smoothObstruct' {2, 3, 5, 7} n := by
  let L := k.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 4 := by rw [Finset.length_sort, hc]
  have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort k.primeFactors (· ≤ ·)
  have hnodup : L.Nodup := Finset.sort_nodup k.primeFactors (· ≤ ·)
  have hmem : ∀ x, x ∈ L ↔ x ∈ k.primeFactors := fun x => Finset.mem_sort (· ≤ ·)
  obtain ⟨a, b, c, d, hL⟩ : ∃ a b c d, L = [a, b, c, d] := by
    match L, hlen with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  rw [hL] at hsorted hnodup hmem
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hsorted
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  have hab : a < b := lt_of_le_of_ne hsorted.1.1 hnodup.1.1
  have hbc : b < c := lt_of_le_of_ne hsorted.2.1.1 hnodup.2.1.1
  have hcd : c < d := lt_of_le_of_ne hsorted.2.2.1 hnodup.2.2.1
  have hset : k.primeFactors = {a, b, c, d} := by
    ext x
    rw [← hmem x]
    simp
  have ha : a.Prime := (Nat.mem_primeFactors.mp (by rw [hset]; simp)).1
  have hb : b.Prime := (Nat.mem_primeFactors.mp (by rw [hset]; simp)).1
  have hc' : c.Prime := (Nat.mem_primeFactors.mp (by rw [hset]; simp)).1
  have hd : d.Prime := (Nat.mem_primeFactors.mp (by rw [hset]; simp)).1
  have ha2 : 2 ≤ a := ha.two_le
  have hb3 : 3 ≤ b := by omega
  have hc5 : 5 ≤ c := by
    by_contra h
    have : c = 4 := by omega
    subst this
    exact (by decide : ¬ Nat.Prime 4) hc'
  have hd7 : 7 ≤ d := by
    by_contra h
    have : d = 6 := by omega
    subst this
    exact (by decide : ¬ Nat.Prime 6) hd
  have hstrict : 2 < a ∨ 3 < b ∨ 5 < c ∨ 7 < d := by
    by_contra h
    push Not at h
    have heq : a = 2 ∧ b = 3 ∧ c = 5 ∧ d = 7 := by omega
    rw [hset, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2] at hne
    exact hne rfl
  let f : ℕ → ℕ := fun x =>
    if x = a then 2 else if x = b then 3 else if x = c then 5 else 7
  apply he.2.2.2.2.2.2.2.2.2 {2, 3, 5, 7} (by decide) f
  · intro x hx
    rw [hset] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxa | hxb | hxc | hxd
    · rw [hxa]; simp [f]
    · rw [hxb]; simp [f, show b ≠ a by omega]
    · rw [hxc]; simp [f, show c ≠ a by omega, show c ≠ b by omega]
    · rw [hxd]; simp [f, show d ≠ a by omega, show d ≠ b by omega, show d ≠ c by omega]
  · intro x hx y hy hxy
    rw [hset] at hx hy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hfa : f a = 2 := by simp [f]
    have hfb : f b = 3 := by simp [f, show b ≠ a by omega]
    have hfc : f c = 5 := by simp [f, show c ≠ a by omega, show c ≠ b by omega]
    have hfd : f d = 7 := by simp [f, show d ≠ a by omega, show d ≠ b by omega, show d ≠ c by omega]
    rcases hx with hxa | hxb | hxc | hxd <;> rcases hy with hya | hyb | hyc | hyd <;>
      simp_all
  · intro x hx
    rw [hset] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxa | hxb | hxc | hxd
    · rw [hxa]; simp [f]; exact ha2
    · rw [hxb]; simp [f, show b ≠ a by omega]; exact hb3
    · rw [hxc]; simp [f, show c ≠ a by omega, show c ≠ b by omega]; exact hc5
    · rw [hxd]; simp [f, show d ≠ a by omega, show d ≠ b by omega, show d ≠ c by omega]; exact hd7
  · left
    rcases hstrict with hlt | hlt | hlt | hlt
    · exact ⟨a, by rw [hset]; simp, by simp [f]; exact hlt⟩
    · exact ⟨b, by rw [hset]; simp, by simp [f, show b ≠ a by omega]; exact hlt⟩
    · exact ⟨c, by rw [hset]; simp, by simp [f, show c ≠ a by omega, show c ≠ b by omega]; exact hlt⟩
    · exact ⟨d, by rw [hset]; simp, by simp [f, show d ≠ a by omega, show d ≠ b by omega, show d ≠ c by omega]; exact hlt⟩

/-- Both eligible powerful numbers have primeFactors = {2, 3, 5, 7}. -/
def H1 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors = {2, 3, 5, 7} → l.primeFactors = {2, 3, 5, 7} →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- One has primeFactors = {2, 3, 5, 7}, the other differs (carrying {2, 3, 5, 7}-smooth obstruction). -/
def H2 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors = {2, 3, 5, 7} → l.primeFactors.card = 4 → l.primeFactors ≠ {2, 3, 5, 7} →
  smoothObstruct' {2, 3, 5, 7} m →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- Both have 4 prime factors different from {2, 3, 5, 7} (carrying {2, 3, 5, 7}-smooth obstruction on both). -/
def H3 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors.card = 4 → l.primeFactors.card = 4 →
  k.primeFactors ≠ {2, 3, 5, 7} → l.primeFactors ≠ {2, 3, 5, 7} →
  smoothObstruct' {2, 3, 5, 7} n → smoothObstruct' {2, 3, 5, 7} m →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a384004_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 n k m l hek hel hne hkc hlc
  by_cases hk : k.primeFactors = {2, 3, 5, 7}
  · by_cases hl : l.primeFactors = {2, 3, 5, 7}
    · exact h1 n k m l hek hel hne hk hl
    · exact h2 n k m l hek hel hne hk hlc hl (smooth2357_of_card4_ne hel hlc hl)
  · have hobsk := smooth2357_of_card4_ne hek hkc hk
    by_cases hl : l.primeFactors = {2, 3, 5, 7}
    · exact (h2 m l n k hel hek hne.symm hl hkc hk hobsk).symm
    · exact h3 n k m l hek hel hne hkc hlc hk hl hobsk (smooth2357_of_card4_ne hel hlc hl)

end OMA.R_oeis_a384004_R1_H2_R1_H4_R1_H1_R1
