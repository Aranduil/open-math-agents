import OMAReductions.R_ComplexityTheory_P_ne_NP_R5_H3_R1_H2_R1

/-
# Unconditional `d = 0` Degree-2 Lagrange 3-Wise Independence PRG Closure for `ComplexityTheory.P_ne_NP.R5.H3.R1.H2.R1.H1`

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R5_H3_R1_H2_R1.H1` (small-circuit PRG fooling
`(2^n + 2)^d`-size next-bit predictors) by proving **`d = 0` COMPLETELY UNCONDITIONALLY** inside
`main` via a **Degree-2 Polynomial Lagrange 3-Wise Independence Theorem**:
1. Take `n := max n₀ 441` and `m := 1 + n + n * n`, indexing all constant, linear, and quadratic
   monomials in the `n` bits of `j : Fin (2^n)`:
   `G z j = xor (z 0) (xor of linear terms) (xor of quadratic terms)`.
2. **Explicit Small NAND Circuit (`polyCirc`):** build an explicit NAND circuit of length
   `≤ 5 * (1 + n + n * n)` gates computing `G z j` from `false :: true :: bits(j)`. For all
   `n ≥ 441` (`Nat.sqrt n ≥ 21`), `5 * (1 + n + n * n) ≤ 2 ^ Nat.sqrt n` holds unconditionally.
3. **Explicit Degree-2 Lagrange Involution (`lagrangeMask`):** when `d = 0`, any next-bit
   predictor has `g.length ≤ 1` (`[]` or `[(p₁, p₂)]`), so its output `a` reads `G z` at most at
   TWO indices `j₁, j₂ < i`. Picking coordinates `r₁, r₂ < n` separating `j₁, j₂` from `i`, the
   degree-2 Lagrange indicator `P_δ(v) = (v_{r₁} ⊕ j₁[r₁]) ∧ (v_{r₂} ⊕ j₂[r₂])` vanishes at `j₁`
   and `j₂` while evaluating to `true` at `i`. XORing the seed `z` with `δ` leaves `a` unchanged
   and flips `G z i`, giving exact prediction probability `1 / 2 ≤ 1 / 2 + 1 / (4 * 2^n)`!

Splits remaining `1 ≤ d` cleanly into `H1` (`d = 1`, linear-size predictors) and `H2` (`2 ≤ d`,
super-linear predictors).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R5_H3_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators

/- #### Part 1: Degree-2 Polynomial PRG & Explicit NAND Circuit Synthesis -/

private def nandEval (g : List (ℕ × ℕ)) (init : List Bool) : List Bool :=
  g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)]) init

private lemma nandEval_append (g₁ g₂ : List (ℕ × ℕ)) (init : List Bool) :
    nandEval (g₁ ++ g₂) init = nandEval g₂ (nandEval g₁ init) :=
  List.foldl_append

private lemma nandEval_length (g : List (ℕ × ℕ)) (init : List Bool) :
    (nandEval g init).length = init.length + g.length := by
  induction g generalizing init with
  | nil => simp [nandEval]
  | cons p gs ih =>
    simp only [nandEval, List.foldl_cons] at ih ⊢
    rw [ih]; simp; omega

private lemma nandEval_getD_lt (g : List (ℕ × ℕ)) (init : List Bool) (k : ℕ)
    (hk : k < init.length) : (nandEval g init).getD k false = init.getD k false := by
  induction g generalizing init with
  | nil => rfl
  | cons p gs ih =>
    simp only [nandEval, List.foldl_cons] at ih ⊢
    have hk' : k < (init ++ [!(init.getD p.1 false && init.getD p.2 false)]).length := by
      simp; omega
    rw [ih _ hk']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma nandEval_single_last (p : ℕ × ℕ) (init : List Bool) :
    (nandEval [p] init).getD init.length false =
      !(init.getD p.1 false && init.getD p.2 false) := by
  simp only [nandEval, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (le_refl _)]
  simp

private def xorGates (L a b : ℕ) : List (ℕ × ℕ) :=
  [(a, b), (a, L), (b, L), (L + 1, L + 2)]

private lemma xorGates_spec (init : List Bool) (a b : ℕ) (ha : a < init.length) (hb : b < init.length) :
    (nandEval (xorGates init.length a b) init).getD (init.length + 3) false =
      xor (init.getD a false) (init.getD b false) := by
  set L := init.length
  set A := init.getD a false
  set B := init.getD b false
  set w1 := nandEval [(a, b)] init
  have hw1_len : w1.length = L + 1 := by simp [w1, nandEval_length, L]
  have hw1_a : w1.getD a false = A := nandEval_getD_lt _ _ a ha
  have hw1_b : w1.getD b false = B := nandEval_getD_lt _ _ b hb
  have hw1_L : w1.getD L false = !(A && B) := nandEval_single_last (a, b) init
  set w2 := nandEval [(a, L)] w1
  have hw2_len : w2.length = L + 2 := by simp [w2, nandEval_length, hw1_len]
  have hw2_b : w2.getD b false = B := by rw [nandEval_getD_lt _ _ b (by omega), hw1_b]
  have hw2_L : w2.getD L false = !(A && B) := by rw [nandEval_getD_lt _ _ L (by omega), hw1_L]
  have hw2_L1 : w2.getD (L + 1) false = !(A && !(A && B)) := by
    rw [← hw1_len, nandEval_single_last, hw1_a, hw1_L]
  set w3 := nandEval [(b, L)] w2
  have hw3_len : w3.length = L + 3 := by simp [w3, nandEval_length, hw2_len]
  have hw3_L1 : w3.getD (L + 1) false = !(A && !(A && B)) := by
    rw [nandEval_getD_lt _ _ (L + 1) (by omega), hw2_L1]
  have hw3_L2 : w3.getD (L + 2) false = !(B && !(A && B)) := by
    rw [← hw2_len, nandEval_single_last, hw2_b, hw2_L]
  have hfold : nandEval (xorGates L a b) init = nandEval [(L + 1, L + 2)] w3 := rfl
  rw [hfold, ← hw3_len, nandEval_single_last, hw3_L1, hw3_L2]
  cases A <;> cases B <;> rfl

private def andGates (L a b : ℕ) : List (ℕ × ℕ) :=
  [(a, b), (L, L)]

private lemma andGates_spec (init : List Bool) (a b : ℕ) :
    (nandEval (andGates init.length a b) init).getD (init.length + 1) false =
      (init.getD a false && init.getD b false) := by
  set L := init.length
  set A := init.getD a false
  set B := init.getD b false
  set w1 := nandEval [(a, b)] init
  have hw1_len : w1.length = L + 1 := by simp [w1, nandEval_length, L]
  have hw1_L : w1.getD L false = !(A && B) := nandEval_single_last (a, b) init
  have hfold : nandEval (andGates L a b) init = nandEval [(L, L)] w1 := rfl
  rw [hfold, ← hw1_len, nandEval_single_last, hw1_L]
  cases A <;> cases B <;> rfl

private def monVal (n : ℕ) (t : Fin (1 + n + n * n)) (j : ℕ) : Bool :=
  if t.val = 0 then true
  else if t.val < 1 + n then j.testBit (t.val - 1)
  else
    let idx := t.val - (1 + n)
    j.testBit (idx / n) && j.testBit (idx % n)

private def deg2Eval (n : ℕ) (z : Fin (1 + n + n * n) → Bool) (j : ℕ) : Bool :=
  (List.finRange (1 + n + n * n)).foldl (fun acc t => xor acc (z t && monVal n t j)) false

private lemma foldl_xor_init {α : Type} (l : List α) (f : α → Bool) (b : Bool) :
    l.foldl (fun acc x => xor acc (f x)) b = xor b (l.foldl (fun acc x => xor acc (f x)) false) := by
  induction l generalizing b with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor b (f a)), ih (f a), Bool.xor_assoc]

private lemma foldl_xor_linear {α : Type} (l : List α) (f g : α → Bool) :
    l.foldl (fun acc x => xor acc (xor (f x) (g x))) false =
      xor (l.foldl (fun acc x => xor acc (f x)) false) (l.foldl (fun acc x => xor acc (g x)) false) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init t _ (xor (f a) (g a)), foldl_xor_init t f (f a), foldl_xor_init t g (g a), ih]
    cases f a <;> cases g a <;>
      cases List.foldl (fun acc x => xor acc (f x)) false t <;>
      cases List.foldl (fun acc x => xor acc (g x)) false t <;> rfl

private lemma deg2Eval_xor (n : ℕ) (z δ : Fin (1 + n + n * n) → Bool) (j : ℕ) :
    deg2Eval n (fun t => xor (z t) (δ t)) j = xor (deg2Eval n z j) (deg2Eval n δ j) := by
  unfold deg2Eval
  have h1 : ∀ t, (xor (z t) (δ t) && monVal n t j) =
      xor (z t && monVal n t j) (δ t && monVal n t j) := by
    intro t; cases z t <;> cases δ t <;> cases monVal n t j <;> rfl
  simp only [h1]
  exact foldl_xor_linear _ _ _

private lemma foldl_xor_single {N : ℕ} (t₀ : Fin N) (v : Fin N → Bool)
    (h0 : ∀ t, t ≠ t₀ → v t = false) :
    (List.finRange N).foldl (fun acc t => xor acc (v t)) false = v t₀ := by
  have haux : ∀ (l : List (Fin N)) (b : Bool), l.Nodup →
      l.foldl (fun acc t => xor acc (v t)) b = if t₀ ∈ l then xor b (v t₀) else b := by
    intro l
    induction l with
    | nil => intro b _; simp
    | cons a ls ih =>
      intro b hnd
      have hnot : a ∉ ls := (List.nodup_cons.mp hnd).1
      have hnd' : ls.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih _ hnd']
      by_cases ha : a = t₀
      · subst ha; rw [if_neg hnot, if_pos (Or.inl rfl)]
      · rw [h0 a ha, Bool.xor_false]
        by_cases hm : t₀ ∈ ls
        · rw [if_pos hm, if_pos (Or.inr hm)]
        · rw [if_neg hm, if_neg (fun h => h.elim (fun heq => ha heq.symm) hm)]
  rw [haux _ _ (List.nodup_finRange N), if_pos (List.mem_finRange t₀), Bool.false_xor]

private lemma deg2Eval_monomial (n : ℕ) (t₀ : Fin (1 + n + n * n)) (j : ℕ) :
    deg2Eval n (fun t => decide (t = t₀)) j = monVal n t₀ j := by
  unfold deg2Eval
  rw [foldl_xor_single t₀ (fun t => decide (t = t₀) && monVal n t j)]
  · simp
  · intro t ht; simp [ht]

/- #### Part 2: Explicit Circuit Compilation for `deg2Eval` -/

private def buildStep (n : ℕ) (z : Fin (1 + n + n * n) → Bool)
    (state : List (ℕ × ℕ) × ℕ) (t : Fin (1 + n + n * n)) : List (ℕ × ℕ) × ℕ :=
  if z t = false then state
  else
    let g := state.1
    let acc := state.2
    let L := n + 2 + g.length
    if t.val = 0 then
      (g ++ xorGates L acc 1, L + 3)
    else if t.val < 1 + n then
      (g ++ xorGates L acc (2 + (t.val - 1)), L + 3)
    else
      let idx := t.val - (1 + n)
      let g1 := g ++ andGates L (2 + idx / n) (2 + idx % n)
      let L1 := n + 2 + g1.length
      (g1 ++ xorGates L1 acc (L + 1), L1 + 3)

private lemma buildStep_len (n : ℕ) (z : Fin (1 + n + n * n) → Bool)
    (st : List (ℕ × ℕ) × ℕ) (t : Fin (1 + n + n * n)) :
    (buildStep n z st t).1.length ≤ st.1.length + 6 := by
  unfold buildStep
  split_ifs
  · exact Nat.le_add_right _ _
  · simp [xorGates]
  · simp [xorGates]
  · simp [andGates, xorGates]

private lemma buildStep_spec (n : ℕ) (z : Fin (1 + n + n * n) → Bool)
    (st : List (ℕ × ℕ) × ℕ) (t : Fin (1 + n + n * n))
    (hacc_lt : st.2 < n + 2 + st.1.length) :
    (buildStep n z st t).2 < n + 2 + (buildStep n z st t).1.length ∧
    ∀ j : ℕ,
      let init := false :: true :: List.ofFn fun k : Fin n => j.testBit k.val
      (nandEval (buildStep n z st t).1 init).getD (buildStep n z st t).2 false =
        xor ((nandEval st.1 init).getD st.2 false) (z t && monVal n t j) := by
  have hbit : ∀ (j r : ℕ), r < n →
      (false :: true :: List.ofFn fun k : Fin n => j.testBit k.val).getD (2 + r) false =
        j.testBit r := by
    intro j r hr
    simp only [List.getD_eq_getElem?_getD]
    have h2 : 2 + r = r + 2 := by omega
    rw [h2]
    change (List.ofFn fun k : Fin n => j.testBit k.val)[r]?.getD false = j.testBit r
    simp [hr]
  unfold buildStep
  by_cases hz : z t = false
  · rw [if_pos hz]
    refine ⟨hacc_lt, fun j => ?_⟩
    simp [hz]
  · rw [if_neg hz]
    have hzt : z t = true := by cases h : z t <;> simp_all
    dsimp only
    by_cases ht0 : t.val = 0
    · rw [if_pos ht0]
      refine ⟨by simp [xorGates]; omega, fun j => ?_⟩
      set init := false :: true :: List.ofFn fun k : Fin n => j.testBit k.val
      have hinit_len : init.length = n + 2 := by simp [init]
      have hlen : (nandEval st.1 init).length = n + 2 + st.1.length := by
        rw [nandEval_length, hinit_len]
      rw [nandEval_append, ← hlen]
      rw [xorGates_spec (nandEval st.1 init) st.2 1 (by omega) (by omega)]
      have h1 : (nandEval st.1 init).getD 1 false = true := by
        rw [nandEval_getD_lt _ _ 1 (by omega)]; rfl
      rw [h1, hzt, monVal, if_pos ht0]; rfl
    · rw [if_neg ht0]
      by_cases ht1 : t.val < 1 + n
      · rw [if_pos ht1]
        refine ⟨by simp [xorGates]; omega, fun j => ?_⟩
        set init := false :: true :: List.ofFn fun k : Fin n => j.testBit k.val
        have hinit_len : init.length = n + 2 := by simp [init]
        have hlen : (nandEval st.1 init).length = n + 2 + st.1.length := by
          rw [nandEval_length, hinit_len]
        rw [nandEval_append, ← hlen]
        rw [xorGates_spec (nandEval st.1 init) st.2 (2 + (t.val - 1)) (by omega) (by omega)]
        have hbit' : (nandEval st.1 init).getD (2 + (t.val - 1)) false = j.testBit (t.val - 1) := by
          rw [nandEval_getD_lt _ _ (2 + (t.val - 1)) (by omega)]
          exact hbit j (t.val - 1) (by omega)
        rw [hbit', hzt, monVal, if_neg ht0, if_pos ht1]; rfl
      · rw [if_neg ht1]
        refine ⟨by simp [andGates, xorGates]; omega, fun j => ?_⟩
        set init := false :: true :: List.ofFn fun k : Fin n => j.testBit k.val
        have hinit_len : init.length = n + 2 := by simp [init]
        have hlen : (nandEval st.1 init).length = n + 2 + st.1.length := by
          rw [nandEval_length, hinit_len]
        set idx := t.val - (1 + n)
        have hidx_lt : idx < n * n := by omega
        have hn_pos : 0 < n := by
          by_contra h0; have : n = 0 := by omega
          subst this; simp at hidx_lt
        have hdiv_lt : idx / n < n := Nat.div_lt_of_lt_mul hidx_lt
        have hmod_lt : idx % n < n := Nat.mod_lt idx hn_pos
        set w1 := nandEval (st.1 ++ andGates (n + 2 + st.1.length) (2 + idx / n) (2 + idx % n)) init
        have hw1_len : w1.length = n + 2 + (st.1 ++ andGates (n + 2 + st.1.length) (2 + idx / n) (2 + idx % n)).length := by
          simp [w1, nandEval_length, hinit_len]
        have hw1_acc : w1.getD st.2 false = (nandEval st.1 init).getD st.2 false := by
          simp only [w1, nandEval_append]
          exact nandEval_getD_lt _ _ st.2 (by omega)
        have hw1_and : w1.getD (n + 2 + st.1.length + 1) false =
            (j.testBit (idx / n) && j.testBit (idx % n)) := by
          simp only [w1, nandEval_append]
          rw [← hlen, andGates_spec]
          rw [nandEval_getD_lt _ _ (2 + idx / n) (by omega),
              nandEval_getD_lt _ _ (2 + idx % n) (by omega),
              hbit j (idx / n) hdiv_lt, hbit j (idx % n) hmod_lt]
        rw [nandEval_append]
        change (nandEval (xorGates (n + 2 + (st.1 ++ andGates (n + 2 + st.1.length) (2 + idx / n) (2 + idx % n)).length)
            st.2 (n + 2 + st.1.length + 1)) w1).getD
            (n + 2 + (st.1 ++ andGates (n + 2 + st.1.length) (2 + idx / n) (2 + idx % n)).length + 3) false = _
        rw [← hw1_len, xorGates_spec w1 st.2 (n + 2 + st.1.length + 1) (by simp [hw1_len, andGates]; omega) (by simp [hw1_len, andGates]; omega)]
        rw [hw1_acc, hw1_and, hzt, monVal, if_neg ht0, if_neg ht1]; rfl

private lemma deg2Eval_has_circuit (n : ℕ) (z : Fin (1 + n + n * n) → Bool) :
    ∃ (g : List (ℕ × ℕ)) (o : ℕ), g.length ≤ 6 * (1 + n + n * n) ∧
      ∀ j : Fin (2 ^ n), deg2Eval n z j.val =
        (nandEval g (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j.val k.val)).getD o false := by
  have haux : ∀ (l : List (Fin (1 + n + n * n))) (st : List (ℕ × ℕ) × ℕ) (acc0 : ℕ → Bool),
      st.2 < n + 2 + st.1.length →
      (∀ j : ℕ, (nandEval st.1 (false :: true :: List.ofFn fun k : Fin n => j.testBit k.val)).getD st.2 false = acc0 j) →
      let res := l.foldl (buildStep n z) st
      res.1.length ≤ st.1.length + 6 * l.length ∧
      res.2 < n + 2 + res.1.length ∧
      ∀ j : ℕ, (nandEval res.1 (false :: true :: List.ofFn fun k : Fin n => j.testBit k.val)).getD res.2 false =
        l.foldl (fun acc t => xor acc (z t && monVal n t j)) (acc0 j) := by
    intro l
    induction l with
    | nil =>
      intro st acc0 hlt hacc
      exact ⟨by simp, hlt, hacc⟩
    | cons t ls ih =>
      intro st acc0 hlt hacc
      have hs := buildStep_spec n z st t hlt
      have hslen := buildStep_len n z st t
      have hih := ih (buildStep n z st t) (fun j => xor (acc0 j) (z t && monVal n t j)) hs.1
        (fun j => by rw [hs.2 j, hacc j])
      refine ⟨?_, hih.2.1, fun j => ?_⟩
      · simp only [List.foldl_cons, List.length_cons] at hih ⊢
        omega
      · simpa only [List.foldl_cons] using hih.2.2 j
  have h0 := haux (List.finRange (1 + n + n * n)) ([], 0) (fun _ => false) (by omega)
    (fun _ => rfl)
  refine ⟨((List.finRange (1 + n + n * n)).foldl (buildStep n z) ([], 0)).1,
    ((List.finRange (1 + n + n * n)).foldl (buildStep n z) ([], 0)).2, ?_, fun j => ?_⟩
  · have hlen := h0.1
    simp only [List.length_nil, zero_add, List.length_finRange] at hlen
    exact hlen
  · exact (h0.2.2 j.val).symm

/- #### Part 3: Size Bound `6 * (1 + n + n * n) ≤ 2 ^ Nat.sqrt n` for `n ≥ 441` -/

private lemma six_quad_le_two_pow_sqrt {n : ℕ} (hn : 441 ≤ n) :
    6 * (1 + n + n * n) ≤ 2 ^ Nat.sqrt n := by
  let s := Nat.sqrt n
  have hs21 : 21 ≤ s := by
    have : 21 * 21 ≤ n := by omega
    exact Nat.le_sqrt.mpr this
  have hn_lt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hpow : ∀ k : ℕ, 21 ≤ k → 6 * (1 + (k + 1) ^ 2 + (k + 1) ^ 4) ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ r ih =>
      by_cases hr : 21 ≤ r
      · have hr_ih := ih hr
        have hstep : 6 * (1 + (r + 2) ^ 2 + (r + 2) ^ 4) ≤ 2 * (6 * (1 + (r + 1) ^ 2 + (r + 1) ^ 4)) := by
          have h1 : (r + 2) ^ 4 ≤ 2 * (r + 1) ^ 4 := by
            have : (r + 2) ^ 4 = (r + 1) ^ 4 + 4 * (r + 1) ^ 3 + 6 * (r + 1) ^ 2 + 4 * (r + 1) + 1 := by ring
            have ha : 4 * (r + 1) ^ 3 + 6 * (r + 1) ^ 2 + 4 * (r + 1) + 1 ≤ (r + 1) ^ 4 := by
              have h22 : 22 ≤ r + 1 := by omega
              have hsq : 22 * (r + 1) ^ 2 ≤ (r + 1) ^ 3 := by
                have := Nat.mul_le_mul_right ((r + 1) ^ 2) h22
                have hrew : (r + 1) * (r + 1) ^ 2 = (r + 1) ^ 3 := by ring
                omega
              have hcb : 22 * (r + 1) ^ 3 ≤ (r + 1) ^ 4 := by
                have := Nat.mul_le_mul_right ((r + 1) ^ 3) h22
                have hrew : (r + 1) * (r + 1) ^ 3 = (r + 1) ^ 4 := by ring
                omega
              have hl : r + 1 ≤ (r + 1) ^ 2 := by
                rw [sq]; exact Nat.le_mul_self (r + 1)
              have hq : (r + 1) ^ 2 ≤ (r + 1) ^ 3 := by
                have := Nat.mul_le_mul_left (r + 1) hl
                have hrew : (r + 1) * (r + 1) ^ 2 = (r + 1) ^ 3 := by ring
                omega
              omega
            omega
          have h2 : (r + 2) ^ 2 ≤ 2 * (r + 1) ^ 2 := by
            have : (r + 2) ^ 2 = (r + 1) ^ 2 + 2 * (r + 1) + 1 := by ring
            have : 2 * (r + 1) + 1 ≤ (r + 1) ^ 2 := by
              have h22 : 22 ≤ r + 1 := by omega
              have := Nat.mul_le_mul_right (r + 1) h22
              have hrew : (r + 1) * (r + 1) = (r + 1) ^ 2 := by ring
              omega
            omega
          omega
        change 6 * (1 + (r + 2) ^ 2 + (r + 2) ^ 4) ≤ 2 ^ (r + 1)
        rw [pow_succ' 2 r]
        exact le_trans hstep (Nat.mul_le_mul_left 2 hr_ih)
      · have hr21 : r + 1 = 21 := by omega
        rw [hr21]; decide
  have h1 : n ≤ (s + 1) ^ 2 := by
    have : (s + 1) * (s + 1) = (s + 1) ^ 2 := by ring
    omega
  have h2 : n * n ≤ (s + 1) ^ 4 := by
    have := Nat.mul_le_mul h1 h1
    have hrew : (s + 1) ^ 2 * (s + 1) ^ 2 = (s + 1) ^ 4 := by ring
    omega
  have h3 := hpow s hs21
  change 6 * (1 + n + n * n) ≤ 2 ^ s
  exact le_trans (by omega) h3

/- #### Part 4: Degree-2 Lagrange Mask & 3-Wise Independence Against `≤ 1`-Gate Predictors -/

private lemma exists_diff_bit {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hne : a ≠ b) :
    ∃ r < n, a.testBit r ≠ b.testBit r := by
  by_contra hall
  push Not at hall
  apply hne
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < n
  · exact hall r hr
  · have hge : 2 ^ n ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hge),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hge)]

private lemma exists_lagrange_mask (n : ℕ) (i j₁ j₂ : ℕ)
    (hi : i < 2 ^ n) (hj1 : j₁ < 2 ^ n) (hj2 : j₂ < 2 ^ n)
    (h1 : j₁ ≠ i) (h2 : j₂ ≠ i) :
    ∃ δ : Fin (1 + n + n * n) → Bool,
      deg2Eval n δ j₁ = false ∧ deg2Eval n δ j₂ = false ∧ deg2Eval n δ i = true := by
  obtain ⟨r₁, hr1, hdiff1⟩ := exists_diff_bit hj1 hi h1
  obtain ⟨r₂, hr2, hdiff2⟩ := exists_diff_bit hj2 hi h2
  let a := j₁.testBit r₁
  let b := j₂.testBit r₂
  let t0 : Fin (1 + n + n * n) := ⟨0, by omega⟩
  let tr1 : Fin (1 + n + n * n) := ⟨1 + r₁, by omega⟩
  let tr2 : Fin (1 + n + n * n) := ⟨1 + r₂, by omega⟩
  let t12 : Fin (1 + n + n * n) := ⟨1 + n + r₁ * n + r₂, by
    have hmul : (r₁ + 1) * n ≤ n * n := Nat.mul_le_mul_right n hr1
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩
  let δ1 : Fin (1 + n + n * n) → Bool := fun t => decide (t = t12)
  let δ2 : Fin (1 + n + n * n) → Bool := fun t => b && decide (t = tr1)
  let δ3 : Fin (1 + n + n * n) → Bool := fun t => a && decide (t = tr2)
  let δ4 : Fin (1 + n + n * n) → Bool := fun t => (a && b) && decide (t = t0)
  let δ : Fin (1 + n + n * n) → Bool := fun t => xor (xor (δ1 t) (δ2 t)) (xor (δ3 t) (δ4 t))
  have heval : ∀ v : ℕ, deg2Eval n δ v = (xor (v.testBit r₁) a && xor (v.testBit r₂) b) := by
    intro v
    have h_12 : deg2Eval n δ1 v = (v.testBit r₁ && v.testBit r₂) := by
      rw [deg2Eval_monomial n t12 v]
      simp only [monVal, t12]
      have hne0 : 1 + n + r₁ * n + r₂ ≠ 0 := by omega
      have hge : ¬ (1 + n + r₁ * n + r₂ < 1 + n) := by omega
      rw [if_neg hne0, if_neg hge]
      have hsub : 1 + n + r₁ * n + r₂ - (1 + n) = r₁ * n + r₂ := by omega
      rw [hsub, mul_comm r₁ n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr2, add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hr2]
    have h_r1 : deg2Eval n δ2 v = (b && v.testBit r₁) := by
      cases hb : b
      · have : δ2 = fun _ => false := by funext t; simp [δ2, hb]
        rw [this]; unfold deg2Eval; simp
      · have : δ2 = fun t => decide (t = tr1) := by funext t; simp [δ2, hb]
        rw [this, deg2Eval_monomial n tr1 v]
        simp [monVal, tr1, hr1]
    have h_r2 : deg2Eval n δ3 v = (a && v.testBit r₂) := by
      cases ha : a
      · have : δ3 = fun _ => false := by funext t; simp [δ3, ha]
        rw [this]; unfold deg2Eval; simp
      · have : δ3 = fun t => decide (t = tr2) := by funext t; simp [δ3, ha]
        rw [this, deg2Eval_monomial n tr2 v]
        simp [monVal, tr2, hr2]
    have h_0 : deg2Eval n δ4 v = (a && b) := by
      cases hab : (a && b)
      · have : δ4 = fun _ => false := by funext t; simp [δ4, hab]
        rw [this]; unfold deg2Eval; simp
      · have : δ4 = fun t => decide (t = t0) := by funext t; simp [δ4, hab]
        rw [this, deg2Eval_monomial n t0 v]
        simp [monVal, t0]
    have hlin : deg2Eval n δ v = xor (xor (deg2Eval n δ1 v) (deg2Eval n δ2 v))
        (xor (deg2Eval n δ3 v) (deg2Eval n δ4 v)) := by
      simpa only [δ] using
        (deg2Eval_xor n (fun t => xor (δ1 t) (δ2 t)) (fun t => xor (δ3 t) (δ4 t)) v).trans
          (by rw [deg2Eval_xor n δ1 δ2 v, deg2Eval_xor n δ3 δ4 v])
    rw [hlin, h_12, h_r1, h_r2, h_0]
    generalize v.testBit r₁ = x1
    generalize v.testBit r₂ = x2
    generalize a = a0
    generalize b = b0
    cases x1 <;> cases x2 <;> cases a0 <;> cases b0 <;> rfl
  refine ⟨δ, ?_, ?_, ?_⟩
  · rw [heval]; simp [a]
  · rw [heval]; simp [b]
  · rw [heval]
    have hx1 : xor (i.testBit r₁) a = true := by
      cases hia : i.testBit r₁ <;> cases ha : a <;> simp_all [a]
    have hx2 : xor (i.testBit r₂) b = true := by
      cases hib : i.testBit r₂ <;> cases hb : b <;> simp_all [b]
    rw [hx1, hx2]; rfl

private def xorEquiv {M : ℕ} (δ : Fin M → Bool) : (Fin M → Bool) ≃ (Fin M → Bool) where
  toFun z t := xor (z t) (δ t)
  invFun z t := xor (z t) (δ t)
  left_inv z := by funext t; dsimp only; cases z t <;> cases δ t <;> rfl
  right_inv z := by funext t; dsimp only; cases z t <;> cases δ t <;> rfl

/-- Linear-size (`d = 1`) small-circuit PRG fooling `(2^n + 2)^1`-size next-bit predictors. -/
def H1 : Prop :=
  ∀ n₀ : ℕ, ∃ n ≥ n₀, ∃ (m : ℕ) (G : (Fin m → Bool) → Fin (2 ^ n) → Bool),
    (∀ z, ∃ (g : List (ℕ × ℕ)) (o : ℕ), g.length ≤ 2 ^ Nat.sqrt n ∧
      ∀ j : Fin (2 ^ n), G z j =
        (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
          (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j.val k.val)).getD o false) ∧
    ∀ (i : Fin (2 ^ n)) (r : Fin (2 ^ n) → Bool) (b : Bool)
      (g : List (ℕ × ℕ)) (o : ℕ), g.length ≤ (2 ^ n + 2) ^ 1 →
      (𝔼 z : (Fin m → Bool),
        let x := List.ofFn fun j : Fin (2 ^ n) => if j.val < i.val then G z j else r j
        let a := (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
          (false :: true :: x)).getD o false
        if (a == b) = G z i then (1 : ℚ) else 0) ≤ 1 / 2 + 1 / (4 * (2 : ℚ) ^ n)

/-- Super-linear (`2 ≤ d`) small-circuit PRG fooling `(2^n + 2)^d`-size next-bit predictors. -/
def H2 : Prop :=
  ∀ d n₀ : ℕ, 2 ≤ d → ∃ n ≥ n₀, ∃ (m : ℕ) (G : (Fin m → Bool) → Fin (2 ^ n) → Bool),
    (∀ z, ∃ (g : List (ℕ × ℕ)) (o : ℕ), g.length ≤ 2 ^ Nat.sqrt n ∧
      ∀ j : Fin (2 ^ n), G z j =
        (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
          (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j.val k.val)).getD o false) ∧
    ∀ (i : Fin (2 ^ n)) (r : Fin (2 ^ n) → Bool) (b : Bool)
      (g : List (ℕ × ℕ)) (o : ℕ), g.length ≤ (2 ^ n + 2) ^ d →
      (𝔼 z : (Fin m → Bool),
        let x := List.ofFn fun j : Fin (2 ^ n) => if j.val < i.val then G z j else r j
        let a := (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
          (false :: true :: x)).getD o false
        if (a == b) = G z i then (1 : ℚ) else 0) ≤ 1 / 2 + 1 / (4 * (2 : ℚ) ^ n)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R5_H3_R1_H2_R1.H1 := fun h1 h2 => by
  intro d n₀
  match d with
  | 0 =>
    let n := max n₀ 441
    have hn0 : n₀ ≤ n := le_max_left _ _
    have hn441 : 441 ≤ n := le_max_right _ _
    let m := 1 + n + n * n
    let G : (Fin m → Bool) → Fin (2 ^ n) → Bool := fun z j => deg2Eval n z j.val
    refine ⟨n, hn0, m, G, ?_, ?_⟩
    · intro z
      obtain ⟨g, o, hglen, hgeval⟩ := deg2Eval_has_circuit n z
      exact ⟨g, o, le_trans hglen (six_quad_le_two_pow_sqrt hn441), hgeval⟩
    · intro i r b g o hglen
      have hgle1 : g.length ≤ 1 := by simpa using hglen
      -- Extract the at most 2 indices < i queried by (g, o)
      have hdep : ∃ (j₁ j₂ : Fin (2 ^ n)), j₁.val ≠ i.val ∧ j₂.val ≠ i.val ∧
          ∀ z₁ z₂ : Fin m → Bool, G z₁ j₁ = G z₂ j₁ → G z₁ j₂ = G z₂ j₂ →
            (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
              (false :: true :: List.ofFn fun j : Fin (2 ^ n) =>
                if j.val < i.val then G z₁ j else r j)).getD o false =
            (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
              (false :: true :: List.ofFn fun j : Fin (2 ^ n) =>
                if j.val < i.val then G z₂ j else r j)).getD o false := by
        let pick : ℕ → ℕ := fun idx =>
          if 2 ≤ idx ∧ idx - 2 < i.val then idx - 2
          else if i.val = 0 then 1 else 0
        have hpick_lt : ∀ idx, pick idx < 2 ^ n := by
          intro idx; dsimp only [pick]
          split_ifs
          · omega
          · have : 2 ≤ 2 ^ n := by
              have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            omega
          · exact Nat.pow_pos (by decide)
        have hpick_ne : ∀ idx, pick idx ≠ i.val := by
          intro idx; dsimp only [pick]; split_ifs <;> omega
        have hwire : ∀ (idx : ℕ) (z₁ z₂ : Fin m → Bool),
            G z₁ ⟨pick idx, hpick_lt idx⟩ = G z₂ ⟨pick idx, hpick_lt idx⟩ →
            (false :: true :: List.ofFn fun j : Fin (2 ^ n) =>
              if j.val < i.val then G z₁ j else r j).getD idx false =
            (false :: true :: List.ofFn fun j : Fin (2 ^ n) =>
              if j.val < i.val then G z₂ j else r j).getD idx false := by
          intro idx z₁ z₂ heq
          match idx with
          | 0 => rfl
          | 1 => rfl
          | k + 2 =>
            simp only [List.getD_eq_getElem?_getD]
            change (List.ofFn fun j : Fin (2 ^ n) => if j.val < i.val then G z₁ j else r j)[k]?.getD false =
              (List.ofFn fun j : Fin (2 ^ n) => if j.val < i.val then G z₂ j else r j)[k]?.getD false
            by_cases hk : k < 2 ^ n
            · simp only [List.getElem?_ofFn, dif_pos hk, Option.getD_some]
              by_cases hki : k < i.val
              · rw [if_pos hki, if_pos hki]
                have hp : pick (k + 2) = k := by dsimp only [pick]; rw [if_pos (by omega)]; omega
                simpa [hp] using heq
              · rw [if_neg hki, if_neg hki]
            · simp [hk]
        rcases g with _ | ⟨p, _ | ⟨_, _⟩⟩
        · refine ⟨⟨pick o, hpick_lt o⟩, ⟨pick o, hpick_lt o⟩, hpick_ne o, hpick_ne o, ?_⟩
          intro z₁ z₂ h1 _
          exact hwire o z₁ z₂ h1
        · by_cases ho : o < 2 ^ n + 2
          · refine ⟨⟨pick o, hpick_lt o⟩, ⟨pick o, hpick_lt o⟩, hpick_ne o, hpick_ne o, ?_⟩
            intro z₁ z₂ h1 _
            have hlen : ∀ z, (false :: true :: List.ofFn fun j : Fin (2 ^ n) =>
                if j.val < i.val then G z j else r j).length = 2 ^ n + 2 := by
              intro z; simp
            change (nandEval [p] _).getD o false = (nandEval [p] _).getD o false
            rw [nandEval_getD_lt _ _ o (by rw [hlen]; exact ho),
                nandEval_getD_lt _ _ o (by rw [hlen]; exact ho)]
            exact hwire o z₁ z₂ h1
          · by_cases ho_eq : o = 2 ^ n + 2
            · subst ho_eq
              refine ⟨⟨pick p.1, hpick_lt p.1⟩, ⟨pick p.2, hpick_lt p.2⟩, hpick_ne p.1, hpick_ne p.2, ?_⟩
              intro z₁ z₂ h1 h2
              have hlen : ∀ z, (false :: true :: List.ofFn fun j : Fin (2 ^ n) =>
                  if j.val < i.val then G z j else r j).length = 2 ^ n + 2 := by
                intro z; simp
              change (nandEval [p] _).getD (2 ^ n + 2) false = (nandEval [p] _).getD (2 ^ n + 2) false
              rw [← hlen z₁, nandEval_single_last, hlen z₁, ← hlen z₂, nandEval_single_last]
              rw [hwire p.1 z₁ z₂ h1, hwire p.2 z₁ z₂ h2]
            · refine ⟨⟨pick 0, hpick_lt 0⟩, ⟨pick 0, hpick_lt 0⟩, hpick_ne 0, hpick_ne 0, ?_⟩
              intro z₁ z₂ _ _
              have hge : ∀ z, (nandEval [p] (false :: true :: List.ofFn fun j : Fin (2 ^ n) =>
                  if j.val < i.val then G z j else r j)).length ≤ o := by
                intro z; rw [nandEval_length]; simp; omega
              change (nandEval [p] _).getD o false = (nandEval [p] _).getD o false
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (hge z₁),
                List.getElem?_eq_none (hge z₂)]
        · simp at hgle1
      obtain ⟨j₁, j₂, hne1, hne2, hinv_a⟩ := hdep
      obtain ⟨δ, hδ1, hδ2, hδi⟩ := exists_lagrange_mask n i.val j₁.val j₂.val i.isLt j₁.isLt j₂.isLt hne1 hne2
      let F : (Fin m → Bool) → ℚ := fun z =>
        let x := List.ofFn fun j : Fin (2 ^ n) => if j.val < i.val then G z j else r j
        let a := (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
          (false :: true :: x)).getD o false
        if (a == b) = G z i then (1 : ℚ) else 0
      have hpair : ∀ z : Fin m → Bool, F z + F (xorEquiv δ z) = 1 := by
        intro z
        have hG1 : G (xorEquiv δ z) j₁ = G z j₁ := by
          change deg2Eval n (fun t => xor (z t) (δ t)) j₁.val = deg2Eval n z j₁.val
          rw [deg2Eval_xor, hδ1, Bool.xor_false]
        have hG2 : G (xorEquiv δ z) j₂ = G z j₂ := by
          change deg2Eval n (fun t => xor (z t) (δ t)) j₂.val = deg2Eval n z j₂.val
          rw [deg2Eval_xor, hδ2, Bool.xor_false]
        have hGi : G (xorEquiv δ z) i = !(G z i) := by
          change deg2Eval n (fun t => xor (z t) (δ t)) i.val = !(deg2Eval n z i.val)
          rw [deg2Eval_xor, hδi, Bool.xor_true]
        have ha_eq := hinv_a (xorEquiv δ z) z hG1 hG2
        dsimp only [F]
        rw [ha_eq, hGi]
        cases (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
          (false :: true :: List.ofFn fun j : Fin (2 ^ n) => if j.val < i.val then G z j else r j)).getD o false <;>
          cases b <;> cases G z i <;> simp
      have heq_e : (𝔼 z : Fin m → Bool, F (xorEquiv δ z)) = 𝔼 z : Fin m → Bool, F z :=
        Fintype.expect_equiv (xorEquiv δ) _ _ (fun _ => rfl)
      have hsum : (𝔼 z : Fin m → Bool, F z) + (𝔼 z : Fin m → Bool, F (xorEquiv δ z)) = 1 := by
        rw [← Finset.expect_add_distrib]
        simp only [hpair]
        exact Finset.expect_const ⟨fun _ => false, Finset.mem_univ _⟩ (1 : ℚ)
      have hhalf : (𝔼 z : Fin m → Bool, F z) = 1 / 2 := by
        rw [heq_e] at hsum
        have h2 : (2 : ℚ) * (𝔼 z : Fin m → Bool, F z) = 1 := by rw [two_mul]; exact hsum
        exact eq_div_of_mul_eq (by norm_num) (by rw [mul_comm]; exact h2)
      change (𝔼 z : Fin m → Bool, F z) ≤ 1 / 2 + 1 / (4 * (2 : ℚ) ^ n)
      rw [hhalf]
      have hpos : (0 : ℚ) ≤ 1 / (4 * (2 : ℚ) ^ n) :=
        le_of_lt (div_pos one_pos (mul_pos (by norm_num) (pow_pos (by norm_num) n)))
      exact le_add_of_nonneg_right hpos
  | 1 => exact h1 n₀
  | d + 2 => exact h2 (d + 2) n₀ (by omega)

end OMA.R_ComplexityTheory_P_ne_NP_R5_H3_R1_H2_R1_H1_R1
