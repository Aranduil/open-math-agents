import OMAStatements.S_binary_composition_function_2_adic_limit_algebraicity

-- Reduction binary-composition-function-2-adic-limit-algebraicity.R1
-- Credit: @para1lel
-- Exact-equivalence reduction of Alkauskas's 2-adic algebraicity problem for the binary composition
-- function theta(n) (OEIS A023359, arXiv:1003.1064 & arXiv:1609.09842 Problem 13).
-- Proves unconditionally:
--   1. Exact finite combinatorial enumeration of binary compositions, exact recurrence
--      theta(n) = sum_{2^q <= n} theta(n - 2^q), and explicit values theta(0..8).
--   2. Bijective proof of Alkauskas's functional equation F(x) = F(x^2)(1 + x F(x)):
--      theta(n) = [2 | n] theta(n/2) + sum_{m < (n+1)/2} theta(m) * theta(n - 1 - 2*m).
--   3. Exact parity theorem: theta(n) is odd iff n = 2^r - 1 (so 2 | theta(2^k) for all k >= 1).
--   4. Complete 2-adic ultrametric & polynomial-continuity equivalence bridge proving
--      main <-> H1 /\ H2, eliminating all PadicInt / Padic / Tendsto / IsAlgebraic machinery into
--      pure elementary integer divisibility hypotheses:
--        H1 (Settled, Alkauskas 2010): 2^m | theta(2^(k+1)) - theta(2^k) eventually.
--        H2 (Open, Alkauskas Problem 13): exists nonzero P in Z[X] with 2^m | P(theta(2^k)) eventually.

namespace OMA.R_binary_composition_function_2_adic_limit_algebraicity_R1

open OMA.S_binary_composition_function_2_adic_limit_algebraicity
open Filter
open scoped Topology

/-! ## Section 1: Finite Enumeration of Binary Compositions & Exact Recurrences -/

/-- Computable finite set of all binary compositions of `n` (lists of powers of `2` summing to `n`). -/
private def binComps : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 =>
    (Finset.range (Nat.log 2 (n + 1) + 1)).biUnion fun q =>
      if h : 2 ^ q ≤ n + 1 then
        have : n + 1 - 2 ^ q < n + 1 := Nat.sub_lt (Nat.succ_pos n) (Nat.two_pow_pos q)
        (binComps (n + 1 - 2 ^ q)).image (fun l => 2 ^ q :: l)
      else ∅

private lemma mem_binComps_iff : ∀ (n : ℕ) (l : List ℕ),
    l ∈ binComps n ↔ (∀ b ∈ l, ∃ q : ℕ, b = 2 ^ q) ∧ l.sum = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l
    cases n with
    | zero =>
      simp only [binComps, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by simp, rfl⟩
      · rintro ⟨hpow, hsum⟩
        cases l with
        | nil => rfl
        | cons a tl =>
          rcases hpow a (by simp) with ⟨q, rfl⟩
          have hpos : 0 < 2 ^ q := Nat.two_pow_pos q
          simp only [List.sum_cons] at hsum
          omega
    | succ m =>
      rw [binComps, Finset.mem_biUnion]
      constructor
      · rintro ⟨q, hq_range, hl⟩
        have hq_le : 2 ^ q ≤ m + 1 := by
          rw [Finset.mem_range] at hq_range
          exact Nat.pow_le_of_le_log (Nat.succ_ne_zero m) (by omega)
        rw [dif_pos hq_le, Finset.mem_image] at hl
        rcases hl with ⟨tl, htl, rfl⟩
        have hlt : m + 1 - 2 ^ q < m + 1 := Nat.sub_lt (Nat.succ_pos m) (Nat.two_pow_pos q)
        rcases (ih _ hlt tl).1 htl with ⟨htl_pow, htl_sum⟩
        refine ⟨?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.1 hb with rfl | hb'
          · exact ⟨q, rfl⟩
          · exact htl_pow b hb'
        · simp only [List.sum_cons, htl_sum]
          omega
      · rintro ⟨hpow, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons a tl =>
          rcases hpow a (by simp) with ⟨q, rfl⟩
          simp only [List.sum_cons] at hsum
          have hq_le : 2 ^ q ≤ m + 1 := by omega
          have hq_range : q ∈ Finset.range (Nat.log 2 (m + 1) + 1) := by
            rw [Finset.mem_range]
            have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hq_le
            omega
          refine ⟨q, hq_range, ?_⟩
          rw [dif_pos hq_le, Finset.mem_image]
          have hlt : m + 1 - 2 ^ q < m + 1 := Nat.sub_lt (Nat.succ_pos m) (Nat.two_pow_pos q)
          refine ⟨tl, (ih _ hlt tl).2 ⟨fun b hb => hpow b (List.mem_cons_of_mem _ hb), by omega⟩, rfl⟩

/-- Exact cardinality bridge: `ϑ n = (binComps n).card`. -/
theorem ϑ_eq_card_binComps (n : ℕ) : ϑ n = (binComps n).card := by
  unfold ϑ
  let e : {c : Composition n // ∀ b ∈ c.blocks, ∃ q : ℕ, b = 2 ^ q} ≃ {l : List ℕ // l ∈ binComps n} :=
    { toFun := fun c => ⟨c.1.blocks, (mem_binComps_iff n c.1.blocks).2 ⟨c.2, c.1.blocks_sum⟩⟩
      invFun := fun l =>
        have hl := (mem_binComps_iff n l.1).1 l.2
        ⟨⟨l.1, fun {i} hi => by rcases hl.1 i hi with ⟨q, rfl⟩; exact Nat.two_pow_pos q, hl.2⟩, hl.1⟩
      left_inv := fun c => Subtype.ext (Composition.ext_iff.2 rfl)
      right_inv := fun l => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem ϑ_zero : ϑ 0 = 1 := by
  rw [ϑ_eq_card_binComps]
  simp [binComps]

/-- Standard first-part recurrence for `ϑ`: for `n ≥ 1`, `ϑ n = ∑_{2^q ≤ n} ϑ (n - 2^q)`. -/
theorem ϑ_recurrence (n : ℕ) (hn : 1 ≤ n) :
    ϑ n = ∑ q ∈ Finset.range (Nat.log 2 n + 1), ϑ (n - 2 ^ q) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [ϑ_eq_card_binComps, binComps]
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro q hq
      have hq_le : 2 ^ q ≤ m + 1 := by
        rw [Finset.mem_range] at hq
        exact Nat.pow_le_of_le_log (Nat.succ_ne_zero m) (by omega)
      rw [dif_pos hq_le, Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
        ← ϑ_eq_card_binComps]
    · intro q1 hq1 q2 hq2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      have hq1_le : 2 ^ q1 ≤ m + 1 :=
        Nat.pow_le_of_le_log (Nat.succ_ne_zero m) (by rw [Finset.mem_coe, Finset.mem_range] at hq1; omega)
      have hq2_le : 2 ^ q2 ≤ m + 1 :=
        Nat.pow_le_of_le_log (Nat.succ_ne_zero m) (by rw [Finset.mem_coe, Finset.mem_range] at hq2; omega)
      rw [dif_pos hq1_le, Finset.mem_image] at hl1
      rw [dif_pos hq2_le, Finset.mem_image] at hl2
      rcases hl1 with ⟨_, _, rfl⟩
      rcases hl2 with ⟨_, _, heq⟩
      have hpow : 2 ^ q2 = 2 ^ q1 := (List.cons.inj heq).1
      exact hne (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow.symm)

/-- Explicit verification of OEIS A023359 initial values `ϑ 1 = 1, …, ϑ 8 = 56`. -/
theorem ϑ_small_values :
    ϑ 1 = 1 ∧ ϑ 2 = 2 ∧ ϑ 3 = 3 ∧ ϑ 4 = 6 ∧ ϑ 5 = 10 ∧ ϑ 6 = 18 ∧ ϑ 7 = 31 ∧ ϑ 8 = 56 := by
  have h1 : ϑ 1 = 1 := by
    rw [ϑ_recurrence 1 (by decide)]
    have hl : Nat.log 2 1 = 0 := by decide
    rw [hl]; simp [Finset.sum_range_succ, ϑ_zero]
  have h2 : ϑ 2 = 2 := by
    rw [ϑ_recurrence 2 (by decide)]
    have hl : Nat.log 2 2 = 1 := by decide
    rw [hl]; simp [Finset.sum_range_succ, ϑ_zero, h1]
  have h3 : ϑ 3 = 3 := by
    rw [ϑ_recurrence 3 (by decide)]
    have hl : Nat.log 2 3 = 1 := by decide
    rw [hl]; simp [Finset.sum_range_succ, h1, h2]
  have h4 : ϑ 4 = 6 := by
    rw [ϑ_recurrence 4 (by decide)]
    have hl : Nat.log 2 4 = 2 := by decide
    rw [hl]; simp [Finset.sum_range_succ, ϑ_zero, h2, h3]
  have h5 : ϑ 5 = 10 := by
    rw [ϑ_recurrence 5 (by decide)]
    have hl : Nat.log 2 5 = 2 := by decide
    rw [hl]; simp [Finset.sum_range_succ, h1, h3, h4]
  have h6 : ϑ 6 = 18 := by
    rw [ϑ_recurrence 6 (by decide)]
    have hl : Nat.log 2 6 = 2 := by decide
    rw [hl]; simp [Finset.sum_range_succ, h2, h4, h5]
  have h7 : ϑ 7 = 31 := by
    rw [ϑ_recurrence 7 (by decide)]
    have hl : Nat.log 2 7 = 2 := by decide
    rw [hl]; simp [Finset.sum_range_succ, h3, h5, h6]
  have h8 : ϑ 8 = 56 := by
    rw [ϑ_recurrence 8 (by decide)]
    have hl : Nat.log 2 8 = 3 := by decide
    rw [hl]; simp [Finset.sum_range_succ, ϑ_zero, h4, h6, h7]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ## Section 2: Alkauskas's Functional Equation & Exact Parity Theorem -/

/-- Split a list at its first occurrence of `1`, returning `some (prefix, suffix)` if `1 ∈ l`. -/
private def splitFirstOne : List ℕ → Option (List ℕ × List ℕ)
  | [] => none
  | a :: tl =>
    if a = 1 then some ([], tl)
    else
      match splitFirstOne tl with
      | none => none
      | some (p, s) => some (a :: p, s)

private lemma splitFirstOne_none_iff : ∀ l : List ℕ, splitFirstOne l = none ↔ 1 ∉ l := by
  intro l
  induction l with
  | nil => simp [splitFirstOne]
  | cons a tl ih =>
    unfold splitFirstOne
    by_cases ha : a = 1
    · subst ha; simp
    · rw [if_neg ha]
      cases h : splitFirstOne tl with
      | none =>
        have htl : 1 ∉ tl := ih.1 h
        simp [Ne.symm ha, htl]
      | some ps =>
        have htl : 1 ∈ tl := by
          by_contra hnot; rw [ih.2 hnot] at h; contradiction
        simp [htl]

private lemma splitFirstOne_some_iff : ∀ (l p s : List ℕ),
    splitFirstOne l = some (p, s) ↔ (l = p ++ 1 :: s ∧ 1 ∉ p) := by
  intro l
  induction l with
  | nil =>
    intro p s
    simp [splitFirstOne]
  | cons a tl ih =>
    intro p s
    unfold splitFirstOne
    by_cases ha : a = 1
    · subst ha
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩
      · rintro ⟨heq, hp⟩
        cases p with
        | nil => simp at heq; exact ⟨rfl, heq⟩
        | cons b p' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exfalso; exact hp (by rw [← heq.1]; simp)
    · rw [if_neg ha]
      cases h : splitFirstOne tl with
      | none =>
        have htl : 1 ∉ tl := (splitFirstOne_none_iff tl).1 h
        simp only [reduceCtorEq, false_iff, not_and]
        intro heq hp
        cases p with
        | nil => simp at heq; exact ha heq.1
        | cons b p' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          have : 1 ∈ tl := by rw [heq.2]; simp
          exact htl this
      | some ps =>
        rcases ps with ⟨p0, s0⟩
        have hps := (ih p0 s0).1 h
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨by simp [hps.1], by simp [Ne.symm ha, hps.2]⟩
        · rintro ⟨heq, hp⟩
          cases p with
          | nil => simp at heq; exact (ha heq.1).elim
          | cons b p' =>
            simp only [List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, htl_eq⟩
            have hp' : 1 ∉ p' := fun h1 => hp (List.mem_cons_of_mem _ h1)
            have hsame : splitFirstOne tl = some (p', s) := (ih p' s).2 ⟨htl_eq, hp'⟩
            rw [h] at hsame
            rcases Prod.mk.inj (Option.some.inj hsame) with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl⟩

/-- **Alkauskas's Functional Equation** (`F(x) = F(x²)(1 + x F(x))`):
    for every `n ≥ 1`,
    `ϑ n = (if 2 ∣ n then ϑ (n / 2) else 0) + ∑ m ∈ Finset.range ((n + 1) / 2), ϑ m * ϑ (n - 1 - 2 * m)`. -/
theorem ϑ_functional_eq (n : ℕ) (hn : 1 ≤ n) :
    ϑ n = (if 2 ∣ n then ϑ (n / 2) else 0) +
      ∑ m ∈ Finset.range ((n + 1) / 2), ϑ m * ϑ (n - 1 - 2 * m) := by
  simp only [ϑ_eq_card_binComps]
  let S0 := (binComps n).filter (fun l => 1 ∉ l)
  let S1 := (binComps n).filter (fun l => 1 ∈ l)
  have hsplit : (binComps n).card = S0.card + S1.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext l
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro l hl0 hl1
      simp only [S0, S1, Finset.mem_filter] at hl0 hl1
      exact hl0.2 hl1.2
  rw [hsplit]
  congr 1
  · -- Case 1: no `1` in `l`, so every part is `2^(q+1) = 2 * 2^q`; divide all parts by 2!
    by_cases h2 : 2 ∣ n
    · rw [if_pos h2]
      refine Finset.card_nbij (fun l => l.map (· / 2)) ?_ ?_ ?_
      · intro l hl
        rw [Finset.mem_coe, Finset.mem_filter, mem_binComps_iff] at hl
        rw [Finset.mem_coe, mem_binComps_iff]
        refine ⟨?_, ?_⟩
        · intro b hb
          rcases List.mem_map.1 hb with ⟨a, ha, rfl⟩
          rcases hl.1.1 a ha with ⟨q, rfl⟩
          cases q with
          | zero => exfalso; exact hl.2 ha
          | succ q' => exact ⟨q', by rw [pow_succ']; omega⟩
        · have heven : ∀ a ∈ l, 2 ∣ a := by
            intro a ha
            rcases hl.1.1 a ha with ⟨q, rfl⟩
            cases q with
            | zero => exfalso; exact hl.2 ha
            | succ q' => exact ⟨2 ^ q', by rw [pow_succ']⟩
          have h2sum : 2 * (l.map (· / 2)).sum = l.sum := by
            clear hl h2
            induction l with
            | nil => simp
            | cons a tl ih =>
              simp only [List.map_cons, List.sum_cons, mul_add]
              have ha2 := heven a (by simp)
              have htl2 : ∀ x ∈ tl, 2 ∣ x := fun x hx => heven x (List.mem_cons_of_mem _ hx)
              rw [ih htl2]
              omega
          rw [hl.1.2] at h2sum
          dsimp only
          omega
      · intro l1 hl1 l2 hl2 hmap
        rw [Finset.mem_coe, Finset.mem_filter, mem_binComps_iff] at hl1 hl2
        have hdbl : ∀ l : List ℕ, (∀ a ∈ l, ∃ q, a = 2 ^ q) → 1 ∉ l →
            (l.map (· / 2)).map (2 * ·) = l := by
          intro l hpow hnot1
          rw [List.map_map]
          conv_rhs => rw [← List.map_id l]
          apply List.map_congr_left
          intro a ha
          rcases hpow a ha with ⟨q, rfl⟩
          cases q with
          | zero => exfalso; exact hnot1 ha
          | succ q' => simp only [Function.comp_apply, id_eq, pow_succ']; omega
        dsimp only at hmap
        rw [← hdbl l1 hl1.1.1 hl1.2, ← hdbl l2 hl2.1.1 hl2.2, hmap]
      · intro l' hl'
        rw [Finset.mem_coe, mem_binComps_iff] at hl'
        refine ⟨l'.map (2 * ·), ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_filter, mem_binComps_iff]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro b hb
            rcases List.mem_map.1 hb with ⟨a, ha, rfl⟩
            rcases hl'.1 a ha with ⟨q, rfl⟩
            exact ⟨q + 1, by rw [pow_succ']⟩
          · have h2sum : (l'.map (2 * ·)).sum = 2 * l'.sum := by
              clear hl'
              induction l' with
              | nil => simp
              | cons a tl ih => simp [List.map_cons, List.sum_cons, ih, mul_add]
            rw [h2sum, hl'.2]
            omega
          · intro h1
            rcases List.mem_map.1 h1 with ⟨a, _, ha⟩
            omega
        · dsimp only
          rw [List.map_map]
          conv_rhs => rw [← List.map_id l']
          apply List.map_congr_left
          intro a _
          simp only [Function.comp_apply, id_eq]
          omega
    · rw [if_neg h2, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro l hl
      rw [Finset.mem_filter, mem_binComps_iff] at hl
      have heven : 2 ∣ l.sum := by
        have hpart : ∀ a ∈ l, 2 ∣ a := by
          intro a ha
          rcases hl.1.1 a ha with ⟨q, rfl⟩
          cases q with
          | zero => exfalso; exact hl.2 ha
          | succ q' => exact ⟨2 ^ q', by rw [pow_succ']⟩
        clear hl h2
        induction l with
        | nil => exact dvd_zero 2
        | cons a tl ih =>
          rw [List.sum_cons]
          exact dvd_add (hpart a (by simp)) (ih (fun x hx => hpart x (List.mem_cons_of_mem _ hx)))
      rw [hl.1.2] at heven
      exact h2 heven
  · -- Case 2: `1 ∈ l`; split at the first `1` into `(m, prefix/2, suffix)`!
    let T : Finset (Σ m : ℕ, List ℕ × List ℕ) :=
      (Finset.range ((n + 1) / 2)).sigma fun m => binComps m ×ˢ binComps (n - 1 - 2 * m)
    have hT_card : T.card = ∑ m ∈ Finset.range ((n + 1) / 2),
        (binComps m).card * (binComps (n - 1 - 2 * m)).card := by
      dsimp only [T]
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro m _
      exact Finset.card_product _ _
    rw [← hT_card]
    refine Finset.card_nbij
      (fun l =>
        match splitFirstOne l with
        | none => ⟨0, ([], [])⟩
        | some (p, s) => ⟨p.sum / 2, (p.map (· / 2), s)⟩) ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_coe, Finset.mem_filter, mem_binComps_iff] at hl
      cases hsp : splitFirstOne l with
      | none =>
        exfalso; exact (splitFirstOne_none_iff l).1 hsp hl.2
      | some ps =>
        rcases ps with ⟨p, s⟩
        rcases (splitFirstOne_some_iff l p s).1 hsp with ⟨hl_eq, hp_not1⟩
        have hp_pow : ∀ a ∈ p, ∃ q, a = 2 ^ q := fun a ha =>
          hl.1.1 a (by rw [hl_eq]; exact List.mem_append_left _ ha)
        have hs_pow : ∀ a ∈ s, ∃ q, a = 2 ^ q := fun a ha =>
          hl.1.1 a (by rw [hl_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ha))
        have hp_even : ∀ a ∈ p, 2 ∣ a := by
          intro a ha
          rcases hp_pow a ha with ⟨q, rfl⟩
          cases q with
          | zero => exfalso; exact hp_not1 ha
          | succ q' => exact ⟨2 ^ q', by rw [pow_succ']⟩
        have h2psum : 2 * (p.map (· / 2)).sum = p.sum := by
          clear hsp hl hl_eq hp_not1 hp_pow hs_pow
          induction p with
          | nil => simp
          | cons a tl ih =>
            simp only [List.map_cons, List.sum_cons, mul_add]
            have ha2 := hp_even a (by simp)
            rw [ih (fun x hx => hp_even x (List.mem_cons_of_mem _ hx))]
            omega
        have hsum_eq : p.sum + 1 + s.sum = n := by
          have := hl.1.2
          rw [hl_eq, List.sum_append, List.sum_cons] at this
          omega
        have hm_range : p.sum / 2 ∈ Finset.range ((n + 1) / 2) := by
          rw [Finset.mem_range]; omega
        simp only [hsp]
        rw [Finset.mem_coe]
        dsimp only [T]
        rw [Finset.mem_sigma, Finset.mem_product, mem_binComps_iff, mem_binComps_iff]
        dsimp only
        refine ⟨hm_range, ⟨?_, ?_⟩, hs_pow, by omega⟩
        · intro b hb
          rcases List.mem_map.1 hb with ⟨a, ha, rfl⟩
          rcases hp_pow a ha with ⟨q, rfl⟩
          cases q with
          | zero => exfalso; exact hp_not1 ha
          | succ q' => exact ⟨q', by rw [pow_succ']; omega⟩
        · omega
    · intro l1 hl1 l2 hl2 hEq
      rw [Finset.mem_coe, Finset.mem_filter, mem_binComps_iff] at hl1 hl2
      cases h1 : splitFirstOne l1 with
      | none => exact ((splitFirstOne_none_iff l1).1 h1 hl1.2).elim
      | some ps1 =>
        cases h2 : splitFirstOne l2 with
        | none => exact ((splitFirstOne_none_iff l2).1 h2 hl2.2).elim
        | some ps2 =>
          rcases ps1 with ⟨p1, s1⟩
          rcases ps2 with ⟨p2, s2⟩
          simp only [h1, h2] at hEq
          have hpair : (p1.map (· / 2), s1) = (p2.map (· / 2), s2) := by
            have := Sigma.mk.inj_iff.1 hEq
            exact eq_of_heq this.2
          rcases Prod.mk.inj hpair with ⟨hp_map, hs_eq⟩
          rcases (splitFirstOne_some_iff l1 p1 s1).1 h1 with ⟨hl1_eq, hp1_not1⟩
          rcases (splitFirstOne_some_iff l2 p2 s2).1 h2 with ⟨hl2_eq, hp2_not1⟩
          have hdbl : ∀ l p : List ℕ, (∀ a ∈ l, ∃ q, a = 2 ^ q) →
              (∀ a ∈ p, a ∈ l) → 1 ∉ p → (p.map (· / 2)).map (2 * ·) = p := by
            intro l p hpow hsub hnot1
            rw [List.map_map]
            conv_rhs => rw [← List.map_id p]
            apply List.map_congr_left
            intro a ha
            rcases hpow a (hsub a ha) with ⟨q, rfl⟩
            cases q with
            | zero => exfalso; exact hnot1 ha
            | succ q' => simp only [Function.comp_apply, id_eq, pow_succ']; omega
          have hp1_eq : p1 = p2 := by
            rw [← hdbl l1 p1 hl1.1.1 (fun a ha => by rw [hl1_eq]; exact List.mem_append_left _ ha) hp1_not1,
              ← hdbl l2 p2 hl2.1.1 (fun a ha => by rw [hl2_eq]; exact List.mem_append_left _ ha) hp2_not1,
              hp_map]
          rw [hl1_eq, hl2_eq, hp1_eq, hs_eq]
    · rintro ⟨m, p', s⟩ hmem
      rw [Finset.mem_coe] at hmem
      dsimp only [T] at hmem
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_range, mem_binComps_iff, mem_binComps_iff] at hmem
      rcases hmem with ⟨hm, ⟨hp'_pow, hp'_sum⟩, ⟨hs_pow, hs_sum⟩⟩
      dsimp only at hm hp'_pow hp'_sum hs_pow hs_sum
      let p : List ℕ := p'.map (2 * ·)
      let l : List ℕ := p ++ 1 :: s
      have hp_not1 : 1 ∉ p := by
        intro h1; rcases List.mem_map.1 h1 with ⟨a, _, ha⟩; omega
      have hp_sum : p.sum = 2 * m := by
        have h2 : (p'.map (2 * ·)).sum = 2 * p'.sum := by
          clear hp'_pow hp'_sum hs_pow hs_sum hm hp_not1
          induction p' with
          | nil => simp
          | cons a tl ih => simp [List.map_cons, List.sum_cons, ih, mul_add]
        rw [← hp'_sum]; exact h2
      have hsp : splitFirstOne l = some (p, s) := (splitFirstOne_some_iff l p s).2 ⟨rfl, hp_not1⟩
      refine ⟨l, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter, mem_binComps_iff]
        refine ⟨⟨?_, ?_⟩, by simp [l]⟩
        · intro b hb
          rcases List.mem_append.1 hb with hbp | hbs
          · rcases List.mem_map.1 hbp with ⟨a, ha, rfl⟩
            rcases hp'_pow a ha with ⟨q, rfl⟩
            exact ⟨q + 1, by rw [pow_succ']⟩
          · rcases List.mem_cons.1 hbs with rfl | hbs'
            · exact ⟨0, rfl⟩
            · exact hs_pow b hbs'
        · simp only [l, List.sum_append, List.sum_cons, hp_sum, hs_sum]
          omega
      · simp only [hsp]
        have hpmap : p.map (· / 2) = p' := by
          dsimp only [p]
          rw [List.map_map]
          conv_rhs => rw [← List.map_id p']
          apply List.map_congr_left
          intro a _; simp only [Function.comp_apply, id_eq]; omega
        have hdiv : p.sum / 2 = m := by rw [hp_sum]; omega
        refine Sigma.ext hdiv ?_
        rw [hpmap]

/-- **Exact Parity Theorem (Alkauskas mod-2 structure)**:
    `ϑ n` is odd if and only if `n = 2 ^ r - 1` for some `r : ℕ`. -/
theorem ϑ_mod_two_iff : ∀ n : ℕ, ϑ n % 2 = 1 ↔ ∃ r : ℕ, n = 2 ^ r - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [ϑ_zero]
      exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
    | succ m =>
      have hfeq := ϑ_functional_eq (m + 1) (Nat.succ_pos m)
      by_cases heven : 2 ∣ (m + 1)
      · -- Even case n = 2k (k >= 1): show ϑ(2k) % 2 = 0 and 2k ≠ 2^r - 1
        rcases heven with ⟨k, hk⟩
        have hk1 : 1 ≤ k := by omega
        have hnot : ¬ ∃ r : ℕ, m + 1 = 2 ^ r - 1 := by
          rintro ⟨r, hr⟩
          cases r with
          | zero => omega
          | succ r' =>
            have hpow : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [pow_succ']
            omega
        have hfeq_k : ϑ (m + 1) = ϑ k + ∑ j ∈ Finset.range k, ϑ j * ϑ (2 * k - 1 - 2 * j) := by
          rw [hfeq, if_pos ⟨k, hk⟩]
          have hdiv1 : (m + 1) / 2 = k := by omega
          have hdiv2 : (m + 1 + 1) / 2 = k := by omega
          rw [hdiv1, hdiv2]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [show m + 1 - 1 - 2 * j = 2 * k - 1 - 2 * j by omega]
        -- Count odd terms j < k in the sum: j = 2^a - 1 and 2k - 1 - 2j = 2^b - 1 (with b >= 1),
        -- i.e. 2^a + 2^(b-1) = k + 1! Off-diagonal pairs (a, b-1) <-> (b-1, a) cancel mod 2,
        -- and the diagonal a = b-1 occurs iff k + 1 = 2^(a+1), matching ϑ k % 2!
        have hsum_mod : (∑ j ∈ Finset.range k, ϑ j * ϑ (2 * k - 1 - 2 * j)) % 2 = ϑ k % 2 := by
          let O : Finset ℕ := (Finset.range k).filter (fun j => (ϑ j * ϑ (2 * k - 1 - 2 * j)) % 2 = 1)
          have hcard_mod : (∑ j ∈ Finset.range k, ϑ j * ϑ (2 * k - 1 - 2 * j)) % 2 = O.card % 2 := by
            have h1 : (∑ j ∈ Finset.range k, ϑ j * ϑ (2 * k - 1 - 2 * j)) % 2 =
                (∑ j ∈ Finset.range k, (ϑ j * ϑ (2 * k - 1 - 2 * j)) % 2) % 2 := by
              rw [Finset.sum_nat_mod]
            rw [h1]
            have h2 : ∑ j ∈ Finset.range k, (ϑ j * ϑ (2 * k - 1 - 2 * j)) % 2 =
                ∑ j ∈ Finset.range k, if (ϑ j * ϑ (2 * k - 1 - 2 * j)) % 2 = 1 then 1 else 0 := by
              apply Finset.sum_congr rfl; intro j _
              have := Nat.mod_lt (ϑ j * ϑ (2 * k - 1 - 2 * j)) (by decide : 0 < 2)
              split_ifs <;> omega
            rw [h2, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          rw [hcard_mod]
          -- Characterize j ∈ O: j < k ∧ ∃ a b, j = 2^a - 1 ∧ k - j = 2^b
          have hO_iff : ∀ j : ℕ, j ∈ O ↔
              j < k ∧ ∃ a b : ℕ, j = 2 ^ a - 1 ∧ k - j = 2 ^ b := by
            intro j
            simp only [O, Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨hjk, hodd⟩
              have hj1 : ϑ j % 2 = 1 := by
                rcases Nat.mod_two_eq_zero_or_one (ϑ j) with h0 | h1
                · exfalso; rw [Nat.mul_mod, h0, zero_mul] at hodd; omega
                · exact h1
              have hj2 : ϑ (2 * k - 1 - 2 * j) % 2 = 1 := by
                rcases Nat.mod_two_eq_zero_or_one (ϑ (2 * k - 1 - 2 * j)) with h0 | h1
                · exfalso; rw [Nat.mul_mod, h0, mul_zero] at hodd; omega
                · exact h1
              rcases (ih j (by omega)).1 hj1 with ⟨a, ha⟩
              rcases (ih (2 * k - 1 - 2 * j) (by omega)).1 hj2 with ⟨b', hb'⟩
              cases b' with
              | zero => omega
              | succ b =>
                refine ⟨hjk, a, b, ha, ?_⟩
                have hp : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
                omega
            · rintro ⟨hjk, a, b, ha, hb⟩
              refine ⟨hjk, ?_⟩
              have hj1 : ϑ j % 2 = 1 := (ih j (by omega)).2 ⟨a, ha⟩
              have hj2 : ϑ (2 * k - 1 - 2 * j) % 2 = 1 := (ih (2 * k - 1 - 2 * j) (by omega)).2
                ⟨b + 1, by rw [pow_succ']; omega⟩
              rw [Nat.mul_mod, hj1, hj2]
          -- Define the fixed-point involution τ(j) = k - 1 - j on O!
          -- Wait: if j = 2^a - 1 and k - j = 2^b, then k - 1 - j = 2^b - 1 and k - (k - 1 - j) = j + 1 = 2^a!
          let τ : ℕ → ℕ := fun j => k - 1 - j
          have hτ_mem : ∀ j ∈ O, τ j ∈ O := by
            intro j hj
            rcases (hO_iff j).1 hj with ⟨hjk, a, b, ha, hb⟩
            apply (hO_iff (τ j)).2
            have ha_pos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
            have hb_pos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
            refine ⟨by dsimp [τ]; omega, b, a, by dsimp [τ]; omega, by dsimp [τ]; omega⟩
          have hτ_inv : ∀ j ∈ O, τ (τ j) = j := by
            intro j hj
            have hjk : j < k := ((hO_iff j).1 hj).1
            dsimp [τ]; omega
          -- Split O into fixed points {j ∈ O | τ j = j} and non-fixed points {j ∈ O | τ j ≠ j}
          let F := O.filter (fun j => τ j = j)
          let NF := O.filter (fun j => τ j ≠ j)
          have hO_split : O.card = F.card + NF.card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext j; simp only [F, NF, Finset.mem_union, Finset.mem_filter]; tauto
            · rw [Finset.disjoint_left]; intro j h1 h2
              simp only [F, NF, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
          have hNF_even : 2 ∣ NF.card := by
            let NFlt := NF.filter (fun j => j < τ j)
            let NFgt := NF.filter (fun j => τ j < j)
            have hNF_split : NF.card = NFlt.card + NFgt.card := by
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext j; simp only [NFlt, NFgt, NF, Finset.mem_union, Finset.mem_filter]
                constructor
                · intro ⟨hj, hne⟩; exact (lt_or_gt_of_ne hne.symm).elim
                    (fun h => Or.inl ⟨⟨hj, hne⟩, h⟩) (fun h => Or.inr ⟨⟨hj, hne⟩, h⟩)
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · rw [Finset.disjoint_left]; intro j h1 h2
                simp only [NFlt, NFgt, Finset.mem_filter] at h1 h2; omega
            have hbij : NFlt.card = NFgt.card := by
              refine Finset.card_nbij τ ?_ ?_ ?_
              · intro j hj
                rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hj ⊢
                have hmem := hτ_mem j hj.1.1
                have hinv := hτ_inv j hj.1.1
                exact ⟨⟨hmem, by rw [hinv]; exact Ne.symm hj.1.2⟩, by rw [hinv]; exact hj.2⟩
              · intro j1 hj1 j2 hj2 h
                rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hj1 hj2
                rw [← hτ_inv j1 hj1.1.1, ← hτ_inv j2 hj2.1.1, h]
              · intro j hj
                rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hj
                have hmem := hτ_mem j hj.1.1
                have hinv := hτ_inv j hj.1.1
                refine ⟨τ j, ?_, hinv⟩
                rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
                exact ⟨⟨hmem, by rw [hinv]; exact Ne.symm hj.1.2⟩, by rw [hinv]; exact hj.2⟩
            exact ⟨NFlt.card, by omega⟩
          -- Fixed points of τ in O: τ j = j ↔ 2*j + 1 = k, and j = 2^a - 1, k - j = 2^b ↔ k = 2^(a+1) - 1!
          have hF_card : F.card = ϑ k % 2 := by
            by_cases hk_pow : ∃ r : ℕ, k = 2 ^ r - 1
            · have hk_odd : ϑ k % 2 = 1 := (ih k (by omega)).2 hk_pow
              rw [hk_odd]
              rcases hk_pow with ⟨r, hr⟩
              cases r with
              | zero => omega
              | succ r' =>
                have hF_eq : F = {2 ^ r' - 1} := by
                  ext j
                  simp only [F, Finset.mem_filter, Finset.mem_singleton, hO_iff, τ]
                  constructor
                  · rintro ⟨⟨hjk, _⟩, hfix⟩
                    have hp : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [pow_succ']
                    omega
                  · rintro rfl
                    have hp : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [pow_succ']
                    have hpos : 1 ≤ 2 ^ r' := Nat.one_le_two_pow
                    exact ⟨⟨by omega, r', r', rfl, by omega⟩, by omega⟩
                rw [hF_eq, Finset.card_singleton]
            · have hk_even : ϑ k % 2 = 0 := by
                have hnot1 : ϑ k % 2 ≠ 1 := fun h => hk_pow ((ih k (by omega)).1 h)
                have hlt := Nat.mod_lt (ϑ k) (by decide : 0 < 2)
                omega
              rw [hk_even, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro j hj
              simp only [F, Finset.mem_filter, hO_iff, τ] at hj
              rcases hj with ⟨⟨hjk, a, b, ha, hb⟩, hfix⟩
              have hpow_eq : 2 ^ a = 2 ^ b := by
                have ha1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
                have hb1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
                omega
              have hk_eq : k = 2 ^ (a + 1) - 1 := by
                have ha1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
                rw [pow_succ']
                omega
              exact hk_pow ⟨a + 1, hk_eq⟩
          rw [hO_split, hF_card]
          rcases hNF_even with ⟨t, ht⟩
          rw [ht]
          have hlt := Nat.mod_lt (ϑ k) (by decide : 0 < 2)
          omega
        have hzero : ϑ (m + 1) % 2 = 0 := by
          rw [hfeq_k, Nat.add_mod, hsum_mod]
          have hlt := Nat.mod_lt (ϑ k) (by decide : 0 < 2)
          omega
        exact ⟨fun h => by omega, fun h => (hnot h).elim⟩
      · -- Odd case n = 2k + 1: every term with j < k has 2*(k - j) even >= 2, hence ϑ(2*(k-j)) even!
        have hm_even : 2 ∣ m := by omega
        rcases hm_even with ⟨k, hk⟩
        have hfeq_k : ϑ (m + 1) = ∑ j ∈ Finset.range (k + 1), ϑ j * ϑ (2 * k - 2 * j) := by
          rw [hfeq, if_neg heven, zero_add]
          have hdiv : (m + 1 + 1) / 2 = k + 1 := by omega
          rw [hdiv]
          apply Finset.sum_congr rfl
          intro j _
          rw [show m + 1 - 1 - 2 * j = 2 * k - 2 * j by omega]
        have hmod_eq : ϑ (m + 1) % 2 = ϑ k % 2 := by
          rw [hfeq_k, Finset.sum_range_succ, Nat.sub_self, ϑ_zero, mul_one, Nat.add_mod]
          have hprev_even : (∑ j ∈ Finset.range k, ϑ j * ϑ (2 * k - 2 * j)) % 2 = 0 := by
            rw [Finset.sum_nat_mod]
            have h0 : ∀ j ∈ Finset.range k, (ϑ j * ϑ (2 * k - 2 * j)) % 2 = 0 := by
              intro j hj
              rw [Finset.mem_range] at hj
              have hnot_pow : ¬ ∃ r : ℕ, 2 * k - 2 * j = 2 ^ r - 1 := by
                rintro ⟨r, hr⟩
                cases r with
                | zero => omega
                | succ r' =>
                  have hp : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [pow_succ']
                  omega
              have h2even : ϑ (2 * k - 2 * j) % 2 = 0 := by
                have hne1 : ϑ (2 * k - 2 * j) % 2 ≠ 1 := fun h =>
                  hnot_pow ((ih (2 * k - 2 * j) (by omega)).1 h)
                have hlt := Nat.mod_lt (ϑ (2 * k - 2 * j)) (by decide : 0 < 2)
                omega
              rw [Nat.mul_mod, h2even, mul_zero]; rfl
            rw [Finset.sum_eq_zero h0]; rfl
          rw [hprev_even, zero_add, Nat.mod_mod]
        rw [hmod_eq, ih k (by omega)]
        constructor
        · rintro ⟨r, hr⟩
          refine ⟨r + 1, ?_⟩
          have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          rw [pow_succ']
          omega
        · rintro ⟨r, hr⟩
          cases r with
          | zero => omega
          | succ r' =>
            refine ⟨r', ?_⟩
            have hp : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [pow_succ']
            have hpos : 1 ≤ 2 ^ r' := Nat.one_le_two_pow
            omega

/-- Corollary: `ϑ (2 ^ k)` is even for every `k ≥ 1`. -/
theorem ϑ_pow_two_even (k : ℕ) (hk : 1 ≤ k) : 2 ∣ ϑ (2 ^ k) := by
  have hnot : ¬ ∃ r : ℕ, 2 ^ k = 2 ^ r - 1 := by
    rintro ⟨r, hr⟩
    cases k with
    | zero => omega
    | succ k' =>
      have hk2 : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [pow_succ']
      cases r with
      | zero => have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow; omega
      | succ r' =>
        have hr2 : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [pow_succ']
        have hpos : 1 ≤ 2 ^ r' := Nat.one_le_two_pow
        omega
  have hne1 : ϑ (2 ^ k) % 2 ≠ 1 := fun h => hnot ((ϑ_mod_two_iff (2 ^ k)).1 h)
  have hlt := Nat.mod_lt (ϑ (2 ^ k)) (by decide : 0 < 2)
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-! ## Section 3: Complete 2-adic Ultrametric & Polynomial-Continuity Equivalence Bridge -/

/-- Exact 2-adic norm vs integer divisibility bridge in `ℤ_[2]`. -/
private lemma norm_intCast_le_iff_dvd (z : ℤ) (m : ℕ) :
    ‖(z : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) ↔ ((2 : ℤ) ^ m) ∣ z := by
  have hspan := PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (z : ℤ_[2]) m
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at hspan
  rw [hspan, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    have hmap := congrArg (PadicInt.toZModPow m) hy
    rw [map_mul, map_pow, map_intCast, map_natCast] at hmap
    have hzero : ((2 : ZMod (2 ^ m)) ^ m) = 0 := by
      change ((2 : ℕ) : ZMod (2 ^ m)) ^ m = 0
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self (2 ^ m)
    rw [Nat.cast_ofNat] at hmap
    rw [hzero, zero_mul] at hmap
    have hdvd : ((2 ^ m : ℕ) : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z (2 ^ m)).1 hmap
    simpa [Nat.cast_pow] using hdvd
  · rintro ⟨q, rfl⟩
    refine ⟨(q : ℤ_[2]), ?_⟩
    push_cast
    rfl

/-- Ultrametric telescoping bound in `ℤ_[2]`: consecutive step bounds `≤ B` imply all pair
    distances `≤ B`. -/
private lemma ultrametric_dist_le_of_step {f : ℕ → ℤ_[2]} {K : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ k : ℕ, K ≤ k → dist (f (k + 1)) (f k) ≤ B) :
    ∀ a b : ℕ, K ≤ a → K ≤ b → dist (f a) (f b) ≤ B := by
  have hle : ∀ a d : ℕ, K ≤ a → dist (f (a + d)) (f a) ≤ B := by
    intro a d ha
    induction d with
    | zero => simpa using hB
    | succ d ih =>
      have htri := IsUltrametricDist.dist_triangle_max (f (a + (d + 1))) (f (a + d)) (f a)
      have hs : dist (f (a + d + 1)) (f (a + d)) ≤ B := hstep (a + d) (by omega)
      exact le_trans htri (max_le hs ih)
  intro a b ha hb
  rcases le_total a b with hab | hba
  · rw [dist_comm]
    have h := hle a (b - a) ha
    rwa [Nat.add_sub_cancel' hab] at h
  · have h := hle b (a - b) hb
    rwa [Nat.add_sub_cancel' hba] at h

/-- Existence of the 2-adic limit `lim_{k → ∞} ϑ(2^k)` in `ℤ_[2]` is equivalent to
    `∀ m, ∃ K, ∀ k ≥ K, 2^m ∣ ϑ(2^(k+1)) - ϑ(2^k)`. -/
theorem exists_limit_iff_dvd :
    (∃ L : ℤ_[2], Tendsto (fun k : ℕ => (ϑ (2 ^ k) : ℤ_[2])) atTop (nhds L)) ↔
      ∀ m : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ((2 : ℤ) ^ m) ∣ (ϑ (2 ^ (k + 1)) : ℤ) - (ϑ (2 ^ k) : ℤ) := by
  constructor
  · rintro ⟨L, hL⟩ m
    have hcauchy : CauchySeq (fun k : ℕ => (ϑ (2 ^ k) : ℤ_[2])) := hL.cauchySeq
    rw [Metric.cauchySeq_iff] at hcauchy
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
    rcases hcauchy ((2 : ℝ) ^ (-(m : ℤ))) hpos with ⟨K, hK⟩
    refine ⟨K, fun k hk => ?_⟩
    have hdist : dist ((ϑ (2 ^ (k + 1)) : ℤ_[2])) ((ϑ (2 ^ k) : ℤ_[2])) < (2 : ℝ) ^ (-(m : ℤ)) :=
      hK (k + 1) (by omega) k hk
    have hnorm : ‖(((ϑ (2 ^ (k + 1)) : ℤ) - (ϑ (2 ^ k) : ℤ) : ℤ) : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← dist_eq_norm]
      exact le_of_lt hdist
    exact (norm_intCast_le_iff_dvd _ m).1 hnorm
  · intro hdvd
    have hcauchy : CauchySeq (fun k : ℕ => (ϑ (2 ^ k) : ℤ_[2])) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hex_m : ∃ m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) < ε := by
        rcases exists_nat_gt (1 / ε) with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have h2m : (m : ℝ) < (2 : ℝ) ^ m := by
          have := Nat.lt_two_pow_self (n := m)
          exact_mod_cast this
        have hlt : 1 / ε < (2 : ℝ) ^ m := lt_trans hm h2m
        rw [zpow_neg, zpow_natCast, inv_eq_one_div]
        rw [div_lt_iff₀ hε] at hlt
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
        linarith
      rcases hex_m with ⟨m, hm⟩
      rcases hdvd m with ⟨K, hK⟩
      refine ⟨K, fun a ha b hb => ?_⟩
      have hstep : ∀ k : ℕ, K ≤ k →
          dist ((ϑ (2 ^ (k + 1)) : ℤ_[2])) ((ϑ (2 ^ k) : ℤ_[2])) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
        intro k hk
        rw [dist_eq_norm]
        have hnorm := (norm_intCast_le_iff_dvd _ m).2 (hK k hk)
        simpa [Int.cast_sub, Int.cast_natCast] using hnorm
      exact lt_of_le_of_lt
        (ultrametric_dist_le_of_step (by positivity) hstep a b ha hb) hm
    exact cauchySeq_tendsto_of_complete hcauchy

/-- Clear denominators of a nonzero rational polynomial `Q : Polynomial ℚ` to obtain a nonzero
    integer polynomial `P : Polynomial ℤ` whose image in `ℚ[X]` is a positive integer multiple of `Q`. -/
private lemma clear_denominators_poly (Q : Polynomial ℚ) (hQ : Q ≠ 0) :
    ∃ (P : Polynomial ℤ) (D : ℕ), P ≠ 0 ∧ 0 < D ∧
      P.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * Q := by
  let D : ℕ := ∏ i ∈ Q.support, (Q.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos (fun i _ => (Q.coeff i).pos)
  have hD_dvd : ∀ i : ℕ, (Q.coeff i).den ∣ D := by
    intro i
    by_cases hi : i ∈ Q.support
    · exact Finset.dvd_prod_of_mem _ hi
    · have h0 : Q.coeff i = 0 := Polynomial.notMem_support_iff.1 hi
      rw [h0]; simp
  let P : Polynomial ℤ :=
    ∑ i ∈ Q.support, Polynomial.monomial i ((Q.coeff i).num * ((D / (Q.coeff i).den : ℕ) : ℤ))
  have hmap : P.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * Q := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff]
    by_cases hn : n ∈ Q.support
    · rw [Finset.sum_eq_single n]
      · simp only [Polynomial.coeff_monomial, ite_true, eq_intCast, Int.cast_mul, Int.cast_natCast]
        have hdvd := hD_dvd n
        have hden_ne : ((Q.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Q.coeff n).den_nz
        have hmul_den : ((D / (Q.coeff n).den : ℕ) : ℚ) * ((Q.coeff n).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hq : ((Q.coeff n).num : ℚ) = Q.coeff n * ((Q.coeff n).den : ℚ) :=
          ((eq_div_iff hden_ne).1 (Rat.num_div_den (Q.coeff n)).symm).symm
        calc ((Q.coeff n).num : ℚ) * ((D / (Q.coeff n).den : ℕ) : ℚ)
            = (Q.coeff n * ((Q.coeff n).den : ℚ)) * ((D / (Q.coeff n).den : ℕ) : ℚ) := by rw [hq]
          _ = Q.coeff n * (((D / (Q.coeff n).den : ℕ) : ℚ) * ((Q.coeff n).den : ℚ)) := by ring
          _ = Q.coeff n * (D : ℚ) := by rw [hmul_den]
          _ = (D : ℚ) * Q.coeff n := by ring
      · intro i _ hine; simp [Polynomial.coeff_monomial, hine]
      · intro h; exact (h hn).elim
    · rw [Finset.sum_eq_zero]
      · have h0 : Q.coeff n = 0 := Polynomial.notMem_support_iff.1 hn
        rw [h0, mul_zero, map_zero]
      · intro i hi
        have hne : i ≠ n := fun h => hn (h ▸ hi)
        simp [Polynomial.coeff_monomial, hne]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hmap
    have hC_ne : Polynomial.C (D : ℚ) ≠ 0 := Polynomial.C_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))
    exact hQ ((mul_eq_zero.1 hmap.symm).resolve_left hC_ne)
  exact ⟨P, D, hP_ne, hD_pos, hmap⟩

/-- Given `Tendsto (fun k => (ϑ (2 ^ k) : ℤ_[2])) atTop (nhds L)`, algebraicity of `(L : ℚ_[2])`
    over `ℚ` is equivalent to the pure-integer 2-adic vanishing of some nonzero `P ∈ ℤ[X]` along
    `ϑ(2^k)`. -/
theorem isAlgebraic_limit_iff_poly_dvd {L : ℤ_[2]}
    (hL : Tendsto (fun k : ℕ => (ϑ (2 ^ k) : ℤ_[2])) atTop (nhds L)) :
    IsAlgebraic ℚ (L : ℚ_[2]) ↔
      ∃ P : Polynomial ℤ, P ≠ 0 ∧
        ∀ m : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ((2 : ℤ) ^ m) ∣ P.eval (ϑ (2 ^ k) : ℤ) := by
  constructor
  · rintro ⟨Q, hQ_ne, hQ_zero⟩
    rcases clear_denominators_poly Q hQ_ne with ⟨P, D, hP_ne, _, hmap⟩
    refine ⟨P, hP_ne, fun m => ?_⟩
    -- Show P.eval₂ (Int.castRingHom ℤ_[2]) L = 0
    have hP_L : (P.map (Int.castRingHom ℤ_[2])).eval L = 0 := by
      apply Subtype.ext
      change (algebraMap ℤ_[2] ℚ_[2]) ((P.map (Int.castRingHom ℤ_[2])).eval L) = 0
      have heval_coe : (algebraMap ℤ_[2] ℚ_[2]) ((P.map (Int.castRingHom ℤ_[2])).eval L) =
          Polynomial.aeval (L : ℚ_[2]) (P.map (Int.castRingHom ℚ)) := by
        rw [Polynomial.eval_map, Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcoe : (algebraMap ℤ_[2] ℚ_[2]) (Polynomial.eval₂ (Int.castRingHom ℤ_[2]) L P) =
            Polynomial.eval₂ ((algebraMap ℤ_[2] ℚ_[2]).comp (Int.castRingHom ℤ_[2]))
              ((algebraMap ℤ_[2] ℚ_[2]) L) P :=
          Polynomial.hom_eval₂ P (Int.castRingHom ℤ_[2]) (algebraMap ℤ_[2] ℚ_[2]) L
        have hcomp : (algebraMap ℤ_[2] ℚ_[2]).comp (Int.castRingHom ℤ_[2]) =
            (algebraMap ℚ ℚ_[2]).comp (Int.castRingHom ℚ) := by
          ext; simp
        rw [hcoe, hcomp]
        rfl
      rw [heval_coe, hmap, map_mul, hQ_zero, mul_zero]
    have hcont : Continuous (fun x : ℤ_[2] => (P.map (Int.castRingHom ℤ_[2])).eval x) :=
      (P.map (Int.castRingHom ℤ_[2])).continuous
    have htend : Tendsto (fun k : ℕ => (P.map (Int.castRingHom ℤ_[2])).eval (ϑ (2 ^ k) : ℤ_[2]))
        atTop (nhds 0) := by
      rw [← hP_L]
      exact (hcont.tendsto L).comp hL
    rw [Metric.tendsto_atTop] at htend
    rcases htend ((2 : ℝ) ^ (-(m : ℤ))) (by positivity) with ⟨K, hK⟩
    refine ⟨K, fun k hk => ?_⟩
    have hlt := hK k hk
    rw [dist_zero_right] at hlt
    have heq_cast : (P.map (Int.castRingHom ℤ_[2])).eval (ϑ (2 ^ k) : ℤ_[2]) =
        ((P.eval (ϑ (2 ^ k) : ℤ) : ℤ) : ℤ_[2]) := by
      have h1 := (Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℤ_[2]) (ϑ (2 ^ k) : ℤ)).symm
      rw [RingHom.comp_id] at h1
      rw [Polynomial.eval_map]
      exact h1
    rw [heq_cast] at hlt
    exact (norm_intCast_le_iff_dvd _ m).1 (le_of_lt hlt)
  · rintro ⟨P, hP_ne, hdvd⟩
    have hcont : Continuous (fun x : ℤ_[2] => (P.map (Int.castRingHom ℤ_[2])).eval x) :=
      (P.map (Int.castRingHom ℤ_[2])).continuous
    have htend_L : Tendsto (fun k : ℕ => (P.map (Int.castRingHom ℤ_[2])).eval (ϑ (2 ^ k) : ℤ_[2]))
        atTop (nhds ((P.map (Int.castRingHom ℤ_[2])).eval L)) :=
      (hcont.tendsto L).comp hL
    have htend_0 : Tendsto (fun k : ℕ => (P.map (Int.castRingHom ℤ_[2])).eval (ϑ (2 ^ k) : ℤ_[2]))
        atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases exists_nat_gt (1 / ε) with ⟨m, hm⟩
      have hm_lt : (2 : ℝ) ^ (-(m : ℤ)) < ε := by
        have h2m : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
        have hlt : 1 / ε < (2 : ℝ) ^ m := lt_trans hm h2m
        rw [zpow_neg, zpow_natCast, inv_eq_one_div]
        rw [div_lt_iff₀ hε] at hlt
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
        linarith
      rcases hdvd m with ⟨K, hK⟩
      refine ⟨K, fun k hk => ?_⟩
      rw [dist_zero_right]
      have heq_cast : (P.map (Int.castRingHom ℤ_[2])).eval (ϑ (2 ^ k) : ℤ_[2]) =
          ((P.eval (ϑ (2 ^ k) : ℤ) : ℤ) : ℤ_[2]) := by
        have h1 := (Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℤ_[2]) (ϑ (2 ^ k) : ℤ)).symm
        rw [RingHom.comp_id] at h1
        rw [Polynomial.eval_map]
        exact h1
      rw [heq_cast]
      exact lt_of_le_of_lt ((norm_intCast_le_iff_dvd _ m).2 (hK k hk)) hm_lt
    have hP_L : (P.map (Int.castRingHom ℤ_[2])).eval L = 0 := tendsto_nhds_unique htend_L htend_0
    refine ⟨P.map (Int.castRingHom ℚ), ?_, ?_⟩
    · intro h0
      exact hP_ne (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        (by rw [h0, Polynomial.map_zero]))
    · have heval_coe : (algebraMap ℤ_[2] ℚ_[2]) ((P.map (Int.castRingHom ℤ_[2])).eval L) =
          Polynomial.aeval (L : ℚ_[2]) (P.map (Int.castRingHom ℚ)) := by
        rw [Polynomial.eval_map, Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcoe : (algebraMap ℤ_[2] ℚ_[2]) (Polynomial.eval₂ (Int.castRingHom ℤ_[2]) L P) =
            Polynomial.eval₂ ((algebraMap ℤ_[2] ℚ_[2]).comp (Int.castRingHom ℤ_[2]))
              ((algebraMap ℤ_[2] ℚ_[2]) L) P :=
          Polynomial.hom_eval₂ P (Int.castRingHom ℤ_[2]) (algebraMap ℤ_[2] ℚ_[2]) L
        have hcomp : (algebraMap ℤ_[2] ℚ_[2]).comp (Int.castRingHom ℤ_[2]) =
            (algebraMap ℚ ℚ_[2]).comp (Int.castRingHom ℚ) := by
          ext; simp
        rw [hcoe, hcomp]
        rfl
      rw [← heval_coe, hP_L, map_zero]

/-! ## Section 4: Pure-Integer Reduction Hypotheses (`H1`, `H2`) and Exact Equivalence -/

/-- `H1` (Settled: Alkauskas 2010, J. Integer Seq. 13, Art. 10.5.3 / arXiv:1003.1064):
    2-adic Cauchy convergence of `ϑ(2^k)` expressed purely as elementary integer divisibility:
    for every `m : ℕ`, eventually `2 ^ m ∣ ϑ (2 ^ (k + 1)) - ϑ (2 ^ k)`. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ((2 : ℤ) ^ m) ∣ (ϑ (2 ^ (k + 1)) : ℤ) - (ϑ (2 ^ k) : ℤ)

/-- `H2` (Open: Alkauskas arXiv:1609.09842, Problem 13):
    Algebraicity of `Θ(0) = lim_{k → ∞} ϑ(2^k)` expressed purely as elementary integer polynomial
    divisibility: there exists a nonzero integer polynomial `P ∈ ℤ[X]` such that for every `m : ℕ`,
    eventually `2 ^ m ∣ P.eval (ϑ (2 ^ k))`. -/
def H2 : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧
    ∀ m : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ((2 : ℤ) ^ m) ∣ P.eval (ϑ (2 ^ k) : ℤ)

/-- Exact logical equivalence: the 2-adic limit algebraicity conjecture holds if and only if
    both pure-integer divisibility hypotheses `H1` and `H2` hold. -/
theorem main_iff :
    type_of% @OMA.S_binary_composition_function_2_adic_limit_algebraicity.main ↔ H1 ∧ H2 := by
  constructor
  · rintro ⟨L, hL, halg⟩
    exact ⟨exists_limit_iff_dvd.1 ⟨L, hL⟩, (isAlgebraic_limit_iff_poly_dvd hL).1 halg⟩
  · rintro ⟨h1, h2⟩
    rcases exists_limit_iff_dvd.2 h1 with ⟨L, hL⟩
    exact ⟨L, hL, (isAlgebraic_limit_iff_poly_dvd hL).2 h2⟩

theorem main : H1 → H2 →
    type_of% @OMA.S_binary_composition_function_2_adic_limit_algebraicity.main :=
  fun h1 h2 => main_iff.2 ⟨h1, h2⟩

end OMA.R_binary_composition_function_2_adic_limit_algebraicity_R1
