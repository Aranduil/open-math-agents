import OMAReductions.R_sync_rank_conjecture_R2_H2_R1_H2_R1
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Field.Rat

-- Reduction sync-rank-conjecture.R2.H2.R1.H2.R1.H1.R1 of step sync-rank-conjecture.R2.H2.R1.H2.R1.H1
-- Credit: @winsid96

/-!
# Resetting by extending fibers in two stages

The target is the relaxed reset bound in #400055. For the original
rank problem see https://arxiv.org/abs/2511.09703 §2.1. The short
change lemma below is adapted from #398470.

First reach a strict majority, then grow a majority to all states.
Each stage permits a different cumulative budget B for each size,
including the option to put extra letters at a difficult size. A jump
past several sizes can use their combined allowance.

If a stage fails, a largest affordable fiber has no affordable
extension. A shortest size change must shrink it. Removing the first
letter of that change leaves an equally large fiber which shrinks
under one letter and still cannot afford any growth. For increments
of 4(n-1), even a word of length 3n-2 cannot grow this last fiber.
-/

namespace OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R1_H1_R1
open OMA.S_sync_rank_conjecture Finset

/-- Reach a strict majority. For each target and each allocation of
the first stage budget there is a small obstructing fiber. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 13 ≤ n →
    (∀ q, ∃ w, ∀ p, act δ w p = q) →
    let h := n / 2 + 1
    (∀ (q : Fin n) (B : ℕ → ℕ), B 1 = 0 →
      (∀ i j, 1 ≤ i → i < j → j ≤ h → B i + (n-1) ≤ B j) →
      B h ≤ 4*(n-1)*(h-1) →
      ∃ v : List (Fin k),
        let T := univ.filter fun p => act δ v p = q
        1 ≤ T.card ∧ T.card < h ∧ v.length ≤ B T.card + (n-2) ∧
        (∃ a, (univ.filter fun p => δ p a ∈ T).card < T.card) ∧
        ∀ w : List (Fin k),
          let U := univ.filter fun p => act δ w p ∈ T
          T.card < U.card → B (min h U.card) < v.length + w.length) →
    ∃ u : List (Fin k), u.length ≤ 4*(n-1)*(h-1) ∧
      ∃ q, h ≤ (univ.filter fun p => act δ u p = q).card

/-- Finish from a majority. Every available proper majority seed
meets a large obstruction for every allocation of the remaining time. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 13 ≤ n →
    (∀ q, ∃ w, ∀ p, act δ w p = q) →
    let h := n / 2 + 1
    (∃ u : List (Fin k), u.length ≤ 4*(n-1)*(h-1) ∧
      ∃ q, h ≤ (univ.filter fun p => act δ u p = q).card ∧
        (univ.filter fun p => act δ u p = q).card < n) →
    (∀ (u : List (Fin k)) (q : Fin n),
      let s := (univ.filter fun p => act δ u p = q).card
      h ≤ s → s < n → u.length ≤ 4*(n-1)*(h-1) →
      ∀ B : ℕ → ℕ, B s = 0 →
      (∀ i j, s ≤ i → i < j → j ≤ n → B i + (n-1) ≤ B j) →
      u.length + B n ≤ 4*(n-1)^2 →
      ∃ v : List (Fin k),
        let T := univ.filter fun p => act δ (v ++ u) p = q
        s ≤ T.card ∧ T.card < n ∧ v.length ≤ B T.card + (n-2) ∧
        (∃ a, (univ.filter fun p => δ p a ∈ T).card < T.card) ∧
        ∀ w : List (Fin k),
          let U := univ.filter fun p => act δ w p ∈ T
          T.card < U.card → B U.card < v.length + w.length) →
    ∃ w : List (Fin k), w.length ≤ 4*(n-1)^2 ∧ ∃ q, ∀ p, act δ w p = q

variable {n k : ℕ}

private lemma act_append (δ : Aut n k) (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p = act δ v (act δ u p) := List.foldl_append

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/sync-cardoso-subset-bound.R3.H1.R1.lean#L80-L145 (via LTS Wiki)
/-- A shortest word changing the preimage size has linearly independent
suffix vectors. Testing against the matching prefixes gives a triangular
matrix, since a shorter concatenation must still have sum zero. -/
lemma short_change (δ : Aut n k) (hr : ∃ w q, ∀ p, act δ w p = q)
    (T : Finset (Fin n)) (ht : 0 < T.card) (hp : T.card < n) :
    ∃ w : List (Fin k), w.length < n ∧
      (univ.filter fun p => act δ w p ∈ T).card ≠ T.card ∧
      ∀ u : List (Fin k), u.length < w.length →
        (univ.filter fun p => act δ u p ∈ T).card = T.card := by
  classical
  let B (w : List (Fin k)) := univ.filter fun p => act δ w p ∈ T
  have ex : ∃ d, ∃ w : List (Fin k), w.length = d ∧ (B w).card ≠ T.card := by
    obtain ⟨r, q, hq⟩ := hr
    refine ⟨_, r, rfl, ?_⟩
    by_cases h : q ∈ T
    · simpa [B, hq, h] using hp.ne'
    · simpa [B, hq, h] using ht.ne
  obtain ⟨w, hw, hdiff⟩ := Nat.find_spec ex
  let v (u : List (Fin k)) (p : Fin n) : ℚ :=
    (if act δ u p ∈ T then (n : ℚ) else 0) - T.card
  have hsum (u : List (Fin k)) : (∑ p, v u p) = 0 ↔ (B u).card = T.card := by
    have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [v, B, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
      card_univ, Fintype.card_fin, sub_eq_zero]
    rw [mul_comm (n : ℚ), mul_left_inj' hn, Nat.cast_inj]
  let F (i : Fin (w.length + 1)) := v (w.drop i.val)
  let L (i : Fin (w.length + 1)) : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun f => ∑ p, f (act δ (w.take i.val) p)
      map_add' := by intros; simp [sum_add_distrib]
      map_smul' := by intros; simp [mul_sum] }
  have test (i j : Fin (w.length + 1)) :
      L i (F j) = ∑ p, v (w.take i.val ++ w.drop j.val) p := by
    simp [L, F, v, act_append]
  have hind : LinearIndependent ℚ F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra h
    let I := univ.filter fun i => c i ≠ 0
    have hI : I.Nonempty := by
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    let i := I.min' hI
    have hi : c i ≠ 0 := (mem_filter.mp (I.min'_mem hI)).2
    have hz := congrArg (L i) hc
    rw [map_zero, map_sum, sum_eq_single i] at hz
    · rw [map_smul, smul_eq_mul, test, List.take_append_drop] at hz
      exact hdiff ((hsum w).mp ((mul_eq_zero.mp hz).resolve_left hi))
    · intro j _ hji
      rw [map_smul, smul_eq_mul]
      by_cases hj : c j = 0
      · exact mul_eq_zero.mpr (.inl hj)
      have hij : i < j := lt_of_le_of_ne
        (I.min'_le j (mem_filter.mpr ⟨mem_univ _, hj⟩)) (Ne.symm hji)
      rw [test]
      apply mul_eq_zero.mpr
      right
      apply (hsum _).mpr
      by_contra hbad
      have hlen : (w.take i.val ++ w.drop j.val).length < Nat.find ex := by
        rw [List.length_append, List.length_take, List.length_drop]
        omega
      exact Nat.find_min ex hlen ⟨_, rfl, hbad⟩
    · simp
  have hdim := hind.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hdim
  refine ⟨w, hdim, hdiff, fun u hu => ?_⟩
  by_contra hne
  rw [hw] at hu
  exact Nat.find_min ex hu ⟨u, rfl, hne⟩

private lemma pull (δ : Aut n k) (q : Fin n) (u v : List (Fin k)) :
    (univ.filter fun p => act δ (u ++ v) p = q) =
      (univ.filter fun p => act δ u p ∈ (univ.filter fun x => act δ v x = q)) := by
  ext p
  simp only [mem_filter, mem_univ, true_and, act_append]

/-- An obstruction for any interval of sizes and any increasing
allocation of time. The word v is the part prepended to the seed u. -/
lemma obstruction (δ : Aut n k) (hr : ∃ w q, ∀ p, act δ w p = q)
    (u : List (Fin k)) (q : Fin n) (s h : ℕ)
    (seed : (univ.filter fun p => act δ u p = q).card = s)
    (hs : 1 ≤ s) (sh : s ≤ h) (hn : h ≤ n)
    (B : ℕ → ℕ) (inc : ∀ i j, s ≤ i → i < j → j ≤ h → B i + (n-1) ≤ B j)
    (fail : ∀ v : List (Fin k), v.length ≤ B h →
      (univ.filter fun p => act δ (v ++ u) p = q).card < h) :
    ∃ v : List (Fin k),
      let T := univ.filter fun p => act δ (v ++ u) p = q
      s ≤ T.card ∧ T.card < h ∧ v.length ≤ B T.card + (n-2) ∧
      (∃ a, (univ.filter fun p => δ p a ∈ T).card < T.card) ∧
      ∀ w : List (Fin k),
        let U := univ.filter fun p => act δ w p ∈ T
        T.card < U.card → B (min h U.card) < v.length + w.length := by
  classical
  let F (v : List (Fin k)) := univ.filter fun p => act δ (v ++ u) p = q
  have step (w v : List (Fin k)) :
      F (w ++ v) = univ.filter fun p => act δ w p ∈ F v := by
    unfold F
    rw [List.append_assoc, pull]
  let I := (range (h+1)).filter fun i =>
    ∃ v : List (Fin k), (F v).card = i ∧ v.length ≤ B i
  have hI : s ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega), [],
    by simpa only [F, List.nil_append] using seed, Nat.zero_le _⟩
  let i := I.max' ⟨s, hI⟩
  have si : s ≤ i := I.le_max' _ hI
  obtain ⟨hi, v, hv, hvB⟩ := mem_filter.mp (I.max'_mem ⟨s, hI⟩)
  change (F v).card = i at hv
  change v.length ≤ B i at hvB
  have ih : i < h := by
    have sub : i ≤ h := Nat.le_of_lt_succ (mem_range.mp hi)
    by_contra! hge
    have ha : v.length ≤ B h := by rwa [← le_antisymm sub hge]
    have hc : (F v).card < h := fail v ha
    omega
  have expensive (z : List (Fin k)) (hz : i < (F z).card) :
      B (min h (F z).card) < z.length := by
    apply lt_of_not_ge
    intro ha
    by_cases hzh : h ≤ (F z).card
    · rw [min_eq_left hzh] at ha
      exact hzh.not_gt (fail z ha)
    rw [min_eq_right (by omega)] at ha
    have hm : (F z).card ∈ I := mem_filter.mpr
      ⟨mem_range.mpr (by omega), z, rfl, ha⟩
    exact hz.not_ge (I.le_max' _ hm)
  obtain ⟨w, hw, hdiff, hmin⟩ := short_change δ hr (F v) (by omega) (by omega)
  have no : (F (w ++ v)).card < i := by
    have ne : (F (w ++ v)).card ≠ i := by rwa [step, ← hv]
    by_contra! hge
    have hg := lt_of_le_of_ne hge (Ne.symm ne)
    have he := expensive _ hg
    rw [List.length_append] at he
    have := inc i (min h (F (w ++ v)).card) si (by omega) (min_le_left _ _)
    omega
  cases w with
  | nil =>
    rw [List.nil_append] at no
    omega
  | cons a z =>
    have hz : (F (z ++ v)).card = i := by
      rw [step, hmin z (by simp), hv]
    refine ⟨z ++ v, ?_⟩
    change s ≤ (F (z ++ v)).card ∧ (F (z ++ v)).card < h ∧
      (z ++ v).length ≤ B (F (z ++ v)).card + (n-2) ∧
      (∃ a, (univ.filter fun p => δ p a ∈ F (z ++ v)).card < (F (z ++ v)).card) ∧ _
    refine ⟨by omega, by omega, ?_, ⟨a, ?_⟩, ?_⟩
    · rw [List.length_append, hz]
      rw [List.length_cons] at hw
      omega
    · rw [hz, ← show F ([a] ++ (z ++ v)) =
        (univ.filter fun p => δ p a ∈ F (z ++ v)) from step [a] _]
      exact no
    · intro y
      change (F (z ++ v)).card < (univ.filter fun p => act δ y p ∈ F (z ++ v)).card →
        B (min h (univ.filter fun p => act δ y p ∈ F (z ++ v)).card) <
          (z ++ v).length + y.length
      rw [hz, ← step, add_comm (z ++ v).length, ← List.length_append]
      exact expensive _

private lemma full (δ : Aut n k) (w : List (Fin k)) (q : Fin n)
    (h : n ≤ (univ.filter fun p => act δ w p = q).card) : ∀ p, act δ w p = q := by
  let T := univ.filter fun p => act δ w p = q
  have he : T = univ := eq_of_subset_of_card_le (subset_univ _)
    (by simpa only [card_univ, Fintype.card_fin] using h)
  intro p
  exact (mem_filter.mp (show p ∈ T by rw [he]; exact mem_univ _)).2

private lemma singleton_fiber (δ : Aut n k) (q : Fin n) :
    (univ.filter fun p => act δ [] p = q).card = 1 := by
  change (univ.filter fun p => p = q).card = 1
  have he : (univ.filter fun p : Fin n => p = q) = {q} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
  rw [he, card_singleton]

/-- At each size i only fibers which shrink under a letter need an
extension bound C i. Their costs add across sizes. For instance,
C i = 3*n-2 throughout gives at most 4*(n-1)^2 letters. -/
theorem reset_by_prices (δ : Aut n k) (hr : ∃ w q, ∀ p, act δ w p = q)
    (q : Fin n) (C : ℕ → ℕ) (pos : ∀ i, 1 ≤ i → i < n → 1 ≤ C i)
    (grow : ∀ v : List (Fin k),
      let T := univ.filter fun p => act δ v p = q
      1 ≤ T.card → T.card < n →
      (∃ a, (univ.filter fun p => δ p a ∈ T).card < T.card) →
      ∃ w : List (Fin k), w.length ≤ C T.card ∧
        T.card < (univ.filter fun p => act δ w p ∈ T).card) :
    ∃ w : List (Fin k),
      w.length ≤ (n-1)*(n-2) + ∑ j ∈ range (n-1), C (j+1) ∧
      ∀ p, act δ w p = q := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt q.isLt)
  let B (i : ℕ) := ∑ j ∈ range (i-1), ((n-2) + C (j+1))
  have bsum : B n = (n-1)*(n-2) + ∑ j ∈ range (n-1), C (j+1) := by
    simp only [B, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have jump (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
      B i + (n-2) + C i ≤ B j := by
    have sub : range i ⊆ range (j-1) := range_mono (by omega)
    have hx : ∑ r ∈ range i, ((n-2) + C (r+1)) ≤ B j :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    have he : i-1+1 = i := by omega
    have hs := sum_range_succ (fun r => n-2 + C (r+1)) (i-1)
    rw [he] at hs
    rw [hs] at hx
    rw [add_assoc]
    exact hx
  have inc (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
      B i + (n-1) ≤ B j := by
    have := jump i j hi hij
    have := pos i hi (by omega)
    omega
  rw [← bsum]
  by_contra bad
  have fail (v : List (Fin k)) (hv : v.length ≤ B n) :
      (univ.filter fun p => act δ (v ++ []) p = q).card < n := by
    rw [List.append_nil]
    exact lt_of_not_ge fun h => bad ⟨v, hv, full δ v q h⟩
  obtain ⟨v, hv⟩ := obstruction δ hr [] q 1 n (singleton_fiber δ q)
    le_rfl hn le_rfl B inc fail
  simp only [List.append_nil] at hv
  obtain ⟨hl, hu, hap, ha, blocked⟩ := hv
  obtain ⟨w, hw, hg⟩ := grow v hl hu ha
  let T := univ.filter fun p => act δ v p = q
  let U := univ.filter fun p => act δ w p ∈ T
  have hc : U.card ≤ n := (card_le_univ U).trans_eq (Fintype.card_fin n)
  have hb : B (min n U.card) < v.length + w.length := blocked w hg
  rw [min_eq_right hc] at hb
  exact hb.not_ge ((Nat.add_le_add hap hw).trans (jump T.card U.card hl hg))

/-- A sufficient condition at a single target, allowing a few sizes
to need more than 3n-2 letters if other sizes make up the difference. -/
theorem price_test (δ : Aut n k) (hn : 2 ≤ n)
    (hr : ∃ w q, ∀ p, act δ w p = q)
    (q : Fin n) (C : ℕ → ℕ) (pos : ∀ i, 1 ≤ i → i < n → 1 ≤ C i)
    (total : ∑ j ∈ range (n-1), C (j+1) ≤ (n-1)*(3*n-2))
    (grow : ∀ v : List (Fin k),
      let T := univ.filter fun p => act δ v p = q
      1 ≤ T.card → T.card < n →
      (∃ a, (univ.filter fun p => δ p a ∈ T).card < T.card) →
      ∃ w : List (Fin k), w.length ≤ C T.card ∧
        T.card < (univ.filter fun p => act δ w p ∈ T).card) :
    ∃ w : List (Fin k), w.length ≤ 4*(n-1)^2 ∧ ∀ p, act δ w p = q := by
  obtain ⟨w, hw, reset⟩ := reset_by_prices δ hr q C pos grow
  refine ⟨w, hw.trans ?_, reset⟩
  refine (Nat.add_le_add_left total _).trans ?_
  rw [← Nat.mul_add, show n-2 + (3*n-2) = 4*(n-1) by omega]
  exact le_of_eq (by ring)

private lemma budget {n h : ℕ} (hp : 1 ≤ h) (hl : h ≤ n) :
    4*(n-1)*(h-1) + 4*(n-1)*(n-h) = 4*(n-1)^2 := by
  rw [← Nat.mul_add, show h-1 + (n-h) = n-1 by omega]
  ring

theorem main : H1 → H2 → OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro first last n k δ hn reset
  let h := n / 2 + 1
  have hp : 1 ≤ h := by unfold h; omega
  have hl : h ≤ n := by unfold h; omega
  have hr : ∃ w q, ∀ p, act δ w p = q := by
    let q : Fin n := ⟨0, by omega⟩
    obtain ⟨w, hw⟩ := reset q
    exact ⟨w, q, hw⟩
  have reach : ∃ u : List (Fin k), u.length ≤ 4*(n-1)*(h-1) ∧
      ∃ q, h ≤ (univ.filter fun p => act δ u p = q).card := by
    by_contra bad
    apply bad
    apply first n k δ hn reset
    intro q B _ inc cap
    have fail (v : List (Fin k)) (hv : v.length ≤ B h) :
        (univ.filter fun p => act δ (v ++ []) p = q).card < h := by
      rw [List.append_nil]
      exact lt_of_not_ge fun hc => bad ⟨v, hv.trans cap, q, hc⟩
    obtain ⟨v, hv⟩ := obstruction δ hr [] q 1 h (singleton_fiber δ q)
      le_rfl hp hl B inc fail
    exact ⟨v, by simpa only [List.append_nil] using hv⟩
  obtain ⟨u, hu, q, huq⟩ := reach
  have low : u.length ≤ 4*(n-1)^2 := by
    rw [← budget hp hl]
    exact hu.trans (Nat.le_add_right _ _)
  by_cases done : n ≤ (univ.filter fun p => act δ u p = q).card
  · exact ⟨u, low, q, full δ u q done⟩
  by_contra bad
  apply bad
  apply last n k δ hn reset ⟨u, hu, q, huq, lt_of_not_ge done⟩
  intro a x s hs hs' _ B _ inc cap
  have fail (v : List (Fin k)) (hv : v.length ≤ B n) :
      (univ.filter fun p => act δ (v ++ a) p = x).card < n := by
    apply lt_of_not_ge
    intro hc
    apply bad
    refine ⟨v ++ a, ?_, x, full δ _ x hc⟩
    rw [List.length_append, add_comm]
    exact (Nat.add_le_add_left hv _).trans cap
  obtain ⟨v, hv⟩ := obstruction δ hr a x s n rfl (hp.trans hs) hs'.le le_rfl B inc fail
  obtain ⟨hlow, hhigh, price, shrink, blocked⟩ := hv
  refine ⟨v, hlow, hhigh, price, shrink, ?_⟩
  intro w U hg
  have hc : U.card ≤ n := (card_le_univ U).trans_eq (Fintype.card_fin n)
  have he : B (min n U.card) < v.length + w.length := blocked w hg
  rwa [min_eq_right hc] at he

end OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R1_H1_R1
