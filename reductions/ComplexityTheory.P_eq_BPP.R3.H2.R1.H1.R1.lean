import OMAReductions.R_ComplexityTheory_P_eq_BPP_R3_H2_R1

/-
# Unconditional Zero-Randomness Closure (`p = 0`) for `ComplexityTheory.P_eq_BPP.R3.H2.R1.H1`

Reduces `OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R1.H1` (efficient online exponential-potential
column selection for derandomizing `V : List Bool × List Bool → Bool`) by proving **`p = 0`
COMPLETELY UNCONDITIONALLY** inside `main`:
1. **Explicit Linear-Time `FinTM2` for `F := fun _ => []` (`emptyListComputable`):** constructs a
   concrete `FinTM2` (`K := Bool`, `k₀ := false`, `k₁ := true`, `Λ := Unit`, `σ := Bool`) that
   pops the input stack bit-by-bit and halts with empty output stack `[] = bitEncode []` in
   `inp.length + 1` steps (`time := Polynomial.X + 1`), establishing `IsPolyTime (fun _ => [])`.
2. **Exact Zero-Discrepancy Proof (`p = 0`):** when `p = 0`, `m := p.eval n = 0`, so `Fin 0 → Bool`
   is a subsingleton of cardinality `2^0 = 1`. Consequently, for every `a = (x, b)` and every
   `r : Fin 0 → Bool`, the centered discrepancy `D a r` equals `0` identically, so the weighted
   exponential potential step `(∑ a, exp (...) * D a (s n i))` equals `0 ≤ 0` for `q := C 576 * (X + 1)`
   and `s := fun _ _ => Fin.elim0`!

Splits the remaining `p ≠ 0` polynomials into constant/linear randomness (`p ≠ 0 ∧ p.natDegree ≤ 1`,
`H1`) and super-linear randomness (`2 ≤ p.natDegree`, `H2`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R1_H1_R1

open Finset Real ComplexityTheory Turing BitstringEncoding

/- #### Part 1: Explicit Linear-Time `FinTM2` Outputting `[]` -/

private def emptyListTM2 : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := fun _ =>
    TM2.Stmt.pop false (fun _ o => o.isSome)
      (TM2.Stmt.branch id (TM2.Stmt.goto (fun _ => ())) TM2.Stmt.halt)

private def emptyListStk (inp : List Bool) : ∀ k : emptyListTM2.K, List (emptyListTM2.Γ k)
  | false => inp
  | true => []

private lemma emptyListTM2_eval (inp : List Bool) (v : Bool) :
    (flip bind emptyListTM2.step)^[inp.length + 1]
      (some { l := some (), var := v, stk := emptyListStk inp }) =
      some (Turing.haltList emptyListTM2 []) := by
  induction inp generalizing v with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one, flip]
    change some (TM2.stepAux (emptyListTM2.m ()) v (emptyListStk [])) =
      some (Turing.haltList emptyListTM2 [])
    congr 1
    simp only [emptyListTM2, TM2.stepAux, Turing.haltList, emptyListStk, List.head?_nil,
      Option.isSome_none, id_eq, cond_false, List.tail_nil]
    congr 1
    funext k; cases k <;> rfl
  | cons a t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 by omega,
        Function.iterate_succ_apply]
    have hstep : flip bind emptyListTM2.step
        (some { l := some (), var := v, stk := emptyListStk (a :: t) }) =
        some { l := some (), var := true, stk := emptyListStk t } := by
      change some (TM2.stepAux (emptyListTM2.m ()) v (emptyListStk (a :: t))) = _
      congr 1
      simp only [emptyListTM2, TM2.stepAux, emptyListStk, List.head?_cons, Option.isSome_some,
        id_eq, cond_true, List.tail_cons]
      congr 1
      funext k; cases k <;> rfl
    rw [hstep]
    exact ih true

private lemma isPolyTime_const_nil :
    IsPolyTime (fun _ : List Bool × List Bool => ([] : List Bool)) := by
  refine ⟨{
    tm := emptyListTM2
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := fun z => by
      refine ⟨⟨((toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode z).length + 1, ?_⟩, ?_⟩
      · have hmap : List.map (Equiv.refl Bool).invFun
            ((toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode z) =
            (toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode z :=
          List.map_id _
        have hinit : Turing.initList emptyListTM2
            (List.map (Equiv.refl Bool).invFun
              ((toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode z)) =
            { l := some (), var := false,
              stk := emptyListStk
                ((toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode z) } := by
          rw [show (List.map (Equiv.refl Bool).invFun
              ((toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode z) :
              List (emptyListTM2.Γ emptyListTM2.k₀)) =
              (toEncoding : Computability.Encoding (List Bool × List Bool) Bool).encode z from hmap]
          dsimp only [Turing.initList, emptyListTM2]
          congr 1
          funext k; cases k <;> rfl
        rw [hinit]
        exact emptyListTM2_eval _ false
      · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        omega
  }⟩

/- #### Part 2: Exact Zero-Discrepancy Lemma when `m = 0` -/

private lemma discrepancy_zero_of_m_zero {n m : ℕ} (hm : m = 0)
    (T : (Fin n → Bool) → (Fin m → Bool) → Bool)
    (a : (Fin n → Bool) × Bool) (r : Fin m → Bool) :
    (if a.2 then (1 : ℝ) else -1) * ((if T a.1 r then (1 : ℝ) else 0) -
      ((univ.filter fun b : Fin m → Bool => T a.1 b = true).card : ℝ) / (2 : ℝ) ^ m) = 0 := by
  subst hm
  have hsub : ∀ b : Fin 0 → Bool, b = r := fun b => funext fun j => Fin.elim0 j
  have huniv : (univ : Finset (Fin 0 → Bool)) = {r} := by
    ext b; rw [Finset.mem_singleton]
    exact ⟨fun _ => hsub b, fun _ => Finset.mem_univ b⟩
  rw [huniv, Finset.filter_singleton, pow_zero, div_one]
  cases T a.1 r <;> simp

/-- Efficient online exponential-potential column choice for nonzero constant or linear randomness
(`p ≠ 0 ∧ p.natDegree ≤ 1`). -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), p ≠ 0 → p.natDegree ≤ 1 →
    IsPolyTime V →
    ∃ (q : Polynomial ℕ) (F : List Bool × List Bool → List Bool)
      (s : ∀ n : ℕ, ℕ → Fin (p.eval n) → Bool), IsPolyTime F ∧
      (∀ n i, i < q.eval n →
        F (List.replicate n true, (List.ofFn fun j : Fin i => List.ofFn (s n j.val)).flatten) =
          List.ofFn (s n i)) ∧
      ∀ n : ℕ, 576 * (n + 1) ≤ q.eval n ∧
        let m := p.eval n
        let T := fun (x : Fin n → Bool) (r : Fin m → Bool) => V (List.ofFn x, List.ofFn r)
        let D := fun (a : (Fin n → Bool) × Bool) (r : Fin m → Bool) =>
          (if a.2 then (1 : ℝ) else -1) * ((if T a.1 r then (1 : ℝ) else 0) -
            ((univ.filter fun b => T a.1 b = true).card : ℝ) / 2 ^ m)
        ∀ i < q.eval n,
          (∑ a, exp ((∑ j ∈ range i, D a (s n j)) / 24 - (i : ℝ) / 288) * D a (s n i)) ≤ 0

/-- Efficient online exponential-potential column choice for super-linear randomness
(`2 ≤ p.natDegree`). -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), 2 ≤ p.natDegree →
    IsPolyTime V →
    ∃ (q : Polynomial ℕ) (F : List Bool × List Bool → List Bool)
      (s : ∀ n : ℕ, ℕ → Fin (p.eval n) → Bool), IsPolyTime F ∧
      (∀ n i, i < q.eval n →
        F (List.replicate n true, (List.ofFn fun j : Fin i => List.ofFn (s n j.val)).flatten) =
          List.ofFn (s n i)) ∧
      ∀ n : ℕ, 576 * (n + 1) ≤ q.eval n ∧
        let m := p.eval n
        let T := fun (x : Fin n → Bool) (r : Fin m → Bool) => V (List.ofFn x, List.ofFn r)
        let D := fun (a : (Fin n → Bool) × Bool) (r : Fin m → Bool) =>
          (if a.2 then (1 : ℝ) else -1) * ((if T a.1 r then (1 : ℝ) else 0) -
            ((univ.filter fun b => T a.1 b = true).card : ℝ) / 2 ^ m)
        ∀ i < q.eval n,
          (∑ a, exp ((∑ j ∈ range i, D a (s n j)) / 24 - (i : ℝ) / 288) * D a (s n i)) ≤ 0

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R1.H1 := fun h1 h2 => by
  intro p V hV
  by_cases hp0 : p = 0
  · subst hp0
    let q : Polynomial ℕ := Polynomial.C 576 * (Polynomial.X + 1)
    let F : List Bool × List Bool → List Bool := fun _ => []
    let s : ∀ n : ℕ, ℕ → Fin ((0 : Polynomial ℕ).eval n) → Bool := fun _ _ j =>
      Fin.elim0 (j.cast (Polynomial.eval_zero))
    refine ⟨q, F, s, isPolyTime_const_nil, ?_, ?_⟩
    · intro n i _
      change ([] : List Bool) = List.ofFn (s n i)
      symm
      rw [List.eq_nil_iff_length_eq_zero, List.length_ofFn, Polynomial.eval_zero]
    · intro n
      refine ⟨?_, ?_⟩
      · simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one]
        exact le_rfl
      · intro m T D i _
        have hm : m = 0 := Polynomial.eval_zero
        have hsum : (∑ a : (Fin n → Bool) × Bool,
            exp ((∑ j ∈ range i, D a (s n j)) / 24 - (i : ℝ) / 288) * D a (s n i)) = 0 :=
          Finset.sum_eq_zero fun a _ => by
            have hd0 : D a (s n i) = 0 := discrepancy_zero_of_m_zero hm T a (s n i)
            rw [hd0, mul_zero]
        exact le_of_eq hsum
  · by_cases hdeg : p.natDegree ≤ 1
    · exact h1 p V hp0 hdeg hV
    · exact h2 p V (by omega) hV

end OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R1_H1_R1
