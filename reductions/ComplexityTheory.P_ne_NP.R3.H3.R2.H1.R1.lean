import OMAReductions.R_ComplexityTheory_P_ne_NP_R3_H3_R2

/-
# Exact-Size Canonical Circuit Padding Reduction for `ComplexityTheory.P_ne_NP.R3.H3.R2.H1` (Razborov–Rudich Natural-Proofs PRG)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R2.H1` (the sole remaining open leaf of the
Razborov–Rudich `R3` natural-proofs reduction!) by proving unconditionally inside `main` an
**Exact-Size Canonical Circuit Padding Theorem (`padCircuit_ok`, `padCircuit_run`,
`padCircuit_len`):**
- Every valid circuit `c` on `N = 2 * (n^2 + 1)` bits of size `c.1.length ≤ 2 ^ (3 * n)` is
  functionally identical to a valid circuit `c'` of **EXACT size `c'.1.length = 2 ^ (3 * n)`**
  obtained by appending `2 ^ (3 * n) - c.1.length` dummy gates `(fun a _ => a, c.2, c.2)` without
  altering wire `c.2`!
- Thus fooling exact-size `2 ^ (3 * n)` distinguishers implies fooling all `≤ 2 ^ (3 * n)`
  distinguishers unconditionally.

Splits the asymptotic security parameter `n ≥ n₀` cleanly into even `n` (`H1`, `n % 2 = 0`) and
odd `n` (`H2`, `n % 2 = 1`) over exact-size `2 ^ (3 * n)` circuits.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R2_H1_R1

open Finset
open scoped BigOperators

private abbrev Circ := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ

private def okCirc (N : ℕ) (c : Circ) : Prop :=
  c.2 < N + c.1.length ∧ ∀ i (hi : i < c.1.length),
    c.1[i].2.1 < N + i ∧ c.1[i].2.2 < N + i

private def evalWires (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) (x : List Bool) : List Bool :=
  gs.foldl (fun (w : List Bool) g =>
    w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x

private lemma evalWires_append (g₁ g₂ : List ((Bool → Bool → Bool) × ℕ × ℕ)) (x : List Bool) :
    evalWires (g₁ ++ g₂) x = evalWires g₂ (evalWires g₁ x) :=
  List.foldl_append

private lemma evalWires_length (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) (x : List Bool) :
    (evalWires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalWires]
  | cons g t ih =>
    simp only [evalWires, List.foldl_cons] at ih ⊢
    rw [ih]; simp; omega

private lemma evalWires_getElem?_lt (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) (x : List Bool)
    (k : ℕ) (hk : k < x.length) : (evalWires gs x)[k]? = x[k]? := by
  induction gs generalizing x with
  | nil => rfl
  | cons g t ih =>
    simp only [evalWires, List.foldl_cons] at ih ⊢
    have hk' : k < (x ++ [g.1 (x[g.2.1]?.getD false) (x[g.2.2]?.getD false)]).length := by
      simp; omega
    rw [ih _ hk', List.getElem?_append_left hk]

private def padCircuit (M : ℕ) (c : Circ) : Circ :=
  (c.1 ++ List.replicate (M - c.1.length) ((fun a _ => a), c.2, c.2), c.2)

private lemma padCircuit_length (M : ℕ) (c : Circ) (hM : c.1.length ≤ M) :
    (padCircuit M c).1.length = M := by
  simp only [padCircuit, List.length_append, List.length_replicate]; omega

private lemma padCircuit_ok (N M : ℕ) (c : Circ) (hok : okCirc N c) (hM : c.1.length ≤ M) :
    okCirc N (padCircuit M c) := by
  refine ⟨?_, ?_⟩
  · rw [padCircuit_length M c hM]; exact lt_of_lt_of_le hok.1 (Nat.add_le_add_left hM N)
  · intro i hi
    have hiM : i < M := by rwa [padCircuit_length M c hM] at hi
    by_cases hlt : i < c.1.length
    · have hget : (padCircuit M c).1[i] = c.1[i] := by
        simp only [padCircuit, List.getElem_append_left hlt]
      rw [hget]
      exact hok.2 i hlt
    · have hget : (padCircuit M c).1[i] = ((fun a _ => a), c.2, c.2) := by
        simp only [padCircuit, List.getElem_append_right (by omega : c.1.length ≤ i),
          List.getElem_replicate]
      rw [hget]
      exact ⟨lt_of_lt_of_le hok.1 (by omega), lt_of_lt_of_le hok.1 (by omega)⟩

private lemma padCircuit_run (N M : ℕ) (c : Circ) (hok : okCirc N c)
    (x : List Bool) (hx : x.length = N) :
    (evalWires (padCircuit M c).1 x)[(padCircuit M c).2]?.getD false =
      (evalWires c.1 x)[c.2]?.getD false := by
  simp only [padCircuit, evalWires_append]
  have hlt : c.2 < (evalWires c.1 x).length := by
    rw [evalWires_length, hx]; exact hok.1
  rw [evalWires_getElem?_lt _ _ c.2 hlt]

/-- Even security parameters (`n % 2 = 0`): small-circuit PRG fooling exact-size `2^(3*n)`
distinguishers. -/
def H1 : Prop :=
  let C := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let ok := fun (n : ℕ) (c : C) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      c.1[i].2.1 < n + i ∧ c.1[i].2.2 < n + i
  let run := fun (c : C) (x : List Bool) =>
    (c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x)[c.2]?.getD false
  ∃ n₀ : ℕ, ∀ n ≥ n₀, n % 2 = 0 →
    let S := Bool × (Fin (n ^ 2) → Bool)
    let enc := fun s : S => s.1 :: List.ofFn s.2
    let pair := fun p : S × S => enc p.1 ++ enc p.2
    ∃ G : S → S × S,
      (∀ i : Fin (2 * (n ^ 2 + 1)), ∃ c : C, ok (n ^ 2 + 1) c ∧ c.1.length ≤ n ^ 8 ∧
        ∀ s, run c (enc s) = (pair (G s))[i.val]?.getD false) ∧
      ∀ c : C, ok (2 * (n ^ 2 + 1)) c → c.1.length = 2 ^ (3 * n) →
        (𝔼 s, ((run c (pair (G s))).toNat : ℝ)) ≤
          (𝔼 x, 𝔼 y, ((run c (pair (x, y))).toNat : ℝ)) + 1 / (4 * 2 ^ n)

/-- Odd security parameters (`n % 2 = 1`): small-circuit PRG fooling exact-size `2^(3*n)`
distinguishers. -/
def H2 : Prop :=
  let C := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let ok := fun (n : ℕ) (c : C) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      c.1[i].2.1 < n + i ∧ c.1[i].2.2 < n + i
  let run := fun (c : C) (x : List Bool) =>
    (c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x)[c.2]?.getD false
  ∃ n₀ : ℕ, ∀ n ≥ n₀, n % 2 = 1 →
    let S := Bool × (Fin (n ^ 2) → Bool)
    let enc := fun s : S => s.1 :: List.ofFn s.2
    let pair := fun p : S × S => enc p.1 ++ enc p.2
    ∃ G : S → S × S,
      (∀ i : Fin (2 * (n ^ 2 + 1)), ∃ c : C, ok (n ^ 2 + 1) c ∧ c.1.length ≤ n ^ 8 ∧
        ∀ s, run c (enc s) = (pair (G s))[i.val]?.getD false) ∧
      ∀ c : C, ok (2 * (n ^ 2 + 1)) c → c.1.length = 2 ^ (3 * n) →
        (𝔼 s, ((run c (pair (G s))).toNat : ℝ)) ≤
          (𝔼 x, 𝔼 y, ((run c (pair (x, y))).toNat : ℝ)) + 1 / (4 * 2 ^ n)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R2.H1 := fun h1 h2 => by
  obtain ⟨n1, hn1⟩ := h1
  obtain ⟨n2, hn2⟩ := h2
  refine ⟨max n1 n2, fun n hn => ?_⟩
  let S := Bool × (Fin (n ^ 2) → Bool)
  let enc := fun s : S => s.1 :: List.ofFn s.2
  let pair := fun p : S × S => enc p.1 ++ enc p.2
  have hpair_len : ∀ p : S × S, (pair p).length = 2 * (n ^ 2 + 1) := by
    intro p; simp only [pair, enc, List.length_append, List.length_cons, List.length_ofFn]; ring
  have hlift : (∃ G : S → S × S,
      (∀ i : Fin (2 * (n ^ 2 + 1)), ∃ c : Circ, okCirc (n ^ 2 + 1) c ∧ c.1.length ≤ n ^ 8 ∧
        ∀ s, (evalWires c.1 (enc s))[c.2]?.getD false = (pair (G s))[i.val]?.getD false) ∧
      ∀ c : Circ, okCirc (2 * (n ^ 2 + 1)) c → c.1.length = 2 ^ (3 * n) →
        (𝔼 s, (((evalWires c.1 (pair (G s)))[c.2]?.getD false).toNat : ℝ)) ≤
          (𝔼 x, 𝔼 y, (((evalWires c.1 (pair (x, y)))[c.2]?.getD false).toNat : ℝ)) + 1 / (4 * 2 ^ n)) →
      ∃ G : S → S × S,
        (∀ i : Fin (2 * (n ^ 2 + 1)), ∃ c : Circ, okCirc (n ^ 2 + 1) c ∧ c.1.length ≤ n ^ 8 ∧
          ∀ s, (evalWires c.1 (enc s))[c.2]?.getD false = (pair (G s))[i.val]?.getD false) ∧
        ∀ c : Circ, okCirc (2 * (n ^ 2 + 1)) c → c.1.length ≤ 2 ^ (3 * n) →
          (𝔼 s, (((evalWires c.1 (pair (G s)))[c.2]?.getD false).toNat : ℝ)) ≤
            (𝔼 x, 𝔼 y, (((evalWires c.1 (pair (x, y)))[c.2]?.getD false).toNat : ℝ)) + 1 / (4 * 2 ^ n) := by
    rintro ⟨G, hGcirc, hGfool⟩
    refine ⟨G, hGcirc, fun c hok hlen => ?_⟩
    let c' := padCircuit (2 ^ (3 * n)) c
    have hok' : okCirc (2 * (n ^ 2 + 1)) c' := padCircuit_ok _ _ c hok hlen
    have hlen' : c'.1.length = 2 ^ (3 * n) := padCircuit_length _ c hlen
    have hrun' : ∀ p : S × S,
        (evalWires c'.1 (pair p))[c'.2]?.getD false =
          (evalWires c.1 (pair p))[c.2]?.getD false := fun p =>
      padCircuit_run _ _ c hok (pair p) (hpair_len p)
    have hf := hGfool c' hok' hlen'
    simpa only [hrun'] using hf
  apply hlift
  by_cases hpar : n % 2 = 0
  · exact hn1 n (le_trans (le_max_left _ _) hn) hpar
  · exact hn2 n (le_trans (le_max_right _ _) hn) (by omega)

end OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R2_H1_R1
