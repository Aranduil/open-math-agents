import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2

/-
# Unconditional `k = 0` Streaming-Collision Closure for `ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2`

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2.H2` (streaming algorithms with bounded state
`(n + 1)^k + k` must collide on two `2^r`-bit strings where the first has a circuit of length
`≤ (r + 1) * n^3`) by proving the **`k = 0` case COMPLETELY UNCONDITIONALLY** inside `main`:
1. Take `n := max N 10` and `r := 2` (`r + r = 4 ≤ n`, `32 * 2^2 = 128 ≤ 2^10 ≤ 2^n`).
2. When `k = 0`, `(n + 1)^0 + 0 = 1`, so `scan n (pad ++ x)` has length `≤ 1`, taking at most
   3 possible values (`[]`, `[false]`, `[true]`).
3. Construct 4 explicit distinct strings `x₀, x₁, x₂, x₃ : List Bool` of length `4 = 2^2`,
   each computed by an explicit `≤ 1`-gate NAND circuit `c₀, c₁, c₂, c₃` of bit-length
   `≤ 24 ≤ 3 * 10^3 ≤ (r + 1) * n^3`:
   - `x₀ = [false, false, false, false]` via `c₀` (`NAND(1, 1) = false`, 24 bits),
   - `x₁ = [true, true, true, true]` via `c₁` (`NAND(0, 0) = true`, 24 bits),
   - `x₂ = [false, true, false, true]` via `c₂ = []` (0 bits, outputs wire `a₁`),
   - `x₃ = [true, false, true, false]` via `c₃` (`NAND(3, 1) = !a₁`, 24 bits).
4. By 4-into-3 pigeonhole on `List Bool` of length `≤ 1`, two distinct `x_i ≠ x_j` satisfy
   `scan n (pad ++ x_i) = scan n (pad ++ x_j)`.

Splits the remaining `1 ≤ k` cases cleanly into `H1` (`k = 1`, linear-space streaming) and
`H2` (`2 ≤ k`, super-linear-space streaming).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1

open ComplexityTheory

private def evalCirc (input : List Bool × List Bool) : Bool :=
  let bits := input.1
  let addr := input.2
  let w := 4 * (addr.length + 1)
  let read := fun start : ℕ =>
    ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
  let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
    let a := (wires[read (2 * w * g)]?).getD false
    let b := (wires[read (2 * w * g + w)]?).getD false
    wires ++ [!(a && b)]) (false :: true :: addr)
  if bits.length % (2 * w) = 0 then wires.getLastD false else false

private def wire0 : List Bool := List.replicate 12 false
private def wire1 : List Bool := List.replicate 11 false ++ [true]
private def wire3 : List Bool := List.replicate 10 false ++ [true, true]

private def x0 : List Bool := [false, false, false, false]
private def x1 : List Bool := [true, true, true, true]
private def x2 : List Bool := [false, true, false, true]
private def x3 : List Bool := [true, false, true, false]

private def c0 : List Bool := wire1 ++ wire1
private def c1 : List Bool := wire0 ++ wire0
private def c2 : List Bool := []
private def c3 : List Bool := wire3 ++ wire1

private lemma eval_c0 (a : List Bool) (ha : a.length = 2) :
    evalCirc (c0, a) = (x0[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp_all
  cases a0 <;> cases a1 <;> rfl

private lemma eval_c1 (a : List Bool) (ha : a.length = 2) :
    evalCirc (c1, a) = (x1[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp_all
  cases a0 <;> cases a1 <;> rfl

private lemma eval_c2 (a : List Bool) (ha : a.length = 2) :
    evalCirc (c2, a) = (x2[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp_all
  cases a0 <;> cases a1 <;> rfl

private lemma eval_c3 (a : List Bool) (ha : a.length = 2) :
    evalCirc (c3, a) = (x3[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp_all
  cases a0 <;> cases a1 <;> rfl

private lemma pigeonhole_len_le_one {s0 s1 s2 s3 : List Bool}
    (h0 : s0.length ≤ 1) (h1 : s1.length ≤ 1) (h2 : s2.length ≤ 1) (h3 : s3.length ≤ 1) :
    s0 = s1 ∨ s0 = s2 ∨ s0 = s3 ∨ s1 = s2 ∨ s1 = s3 ∨ s2 = s3 := by
  have hmem : ∀ s : List Bool, s.length ≤ 1 → s = [] ∨ s = [false] ∨ s = [true] := by
    intro s hs
    rcases s with _ | ⟨b, _ | ⟨_, _⟩⟩
    · exact Or.inl rfl
    · cases b
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · simp at hs
  rcases hmem s0 h0 with rfl | rfl | rfl <;>
  rcases hmem s1 h1 with rfl | rfl | rfl <;>
  rcases hmem s2 h2 with rfl | rfl | rfl <;>
  rcases hmem s3 h3 with rfl | rfl | rfl <;>
  simp

private lemma pow_two_ge_128 {n : ℕ} (hn : 10 ≤ n) : 128 ≤ 2 ^ n := by
  have h1 : 2 ^ 10 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  omega

/-- Linear-space (`k = 1`) streaming algorithms collide on two `2^r`-bit strings where the first
has a circuit of length `≤ (r + 1) * n^3`. -/
def H1 : Prop :=
  let eval : (List Bool × List Bool) → Bool := fun input =>
    let bits := input.1
    let addr := input.2
    let w := 4 * (addr.length + 1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2 * w * g)]?).getD false
      let b := (wires[read (2 * w * g + w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2 * w) = 0 then wires.getLastD false else false
  ∀ (init : List Bool → List Bool) (step : List Bool × Bool → List Bool),
    IsPolyTime init → IsPolyTime step →
    let scan := fun (n : ℕ) (t : List Bool) =>
      t.foldl (fun s b => step (s, b)) (init (List.replicate n false))
    (∀ n t, t.length ≤ 2 ^ n → (scan n t).length ≤ (n + 1) ^ 1 + 1) →
    ∀ N : ℕ, ∃ n r : ℕ, N ≤ n ∧ r + r ≤ n ∧
      ∃ x y : List Bool, x.length = 2 ^ r ∧ y.length = 2 ^ r ∧ x ≠ y ∧
        (∃ c : List Bool, c.length ≤ (r + 1) * n ^ 3 ∧ ∀ a : List Bool, a.length = r →
          eval (c, a) = (x[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false) ∧
        let pad := List.replicate (31 * 2 ^ r) false
        scan n (pad ++ x) = scan n (pad ++ y)

/-- Super-linear-space (`2 ≤ k`) streaming algorithms collide on two `2^r`-bit strings where the
first has a circuit of length `≤ (r + 1) * n^3`. -/
def H2 : Prop :=
  let eval : (List Bool × List Bool) → Bool := fun input =>
    let bits := input.1
    let addr := input.2
    let w := 4 * (addr.length + 1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2 * w * g)]?).getD false
      let b := (wires[read (2 * w * g + w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2 * w) = 0 then wires.getLastD false else false
  ∀ (init : List Bool → List Bool) (step : List Bool × Bool → List Bool) (k : ℕ),
    2 ≤ k → IsPolyTime init → IsPolyTime step →
    let scan := fun (n : ℕ) (t : List Bool) =>
      t.foldl (fun s b => step (s, b)) (init (List.replicate n false))
    (∀ n t, t.length ≤ 2 ^ n → (scan n t).length ≤ (n + 1) ^ k + k) →
    ∀ N : ℕ, ∃ n r : ℕ, N ≤ n ∧ r + r ≤ n ∧
      ∃ x y : List Bool, x.length = 2 ^ r ∧ y.length = 2 ^ r ∧ x ≠ y ∧
        (∃ c : List Bool, c.length ≤ (r + 1) * n ^ 3 ∧ ∀ a : List Bool, a.length = r →
          eval (c, a) = (x[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false) ∧
        let pad := List.replicate (31 * 2 ^ r) false
        scan n (pad ++ x) = scan n (pad ++ y)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2.H2 := fun h1 h2 => by
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2.H2]
  intro init step k hinit hstep hbound N
  match k with
  | 0 =>
    let n : ℕ := max N 10
    have hnN : N ≤ n := le_max_left N 10
    have hn10 : 10 ≤ n := le_max_right N 10
    have h128 : 128 ≤ 2 ^ n := pow_two_ge_128 hn10
    have hlen : ∀ x : List Bool, x.length = 4 →
        (List.replicate (31 * 2 ^ 2) false ++ x).length ≤ 2 ^ n := by
      intro x hx
      simp only [List.length_append, List.length_replicate, hx]
      omega
    let scan := fun (m : ℕ) (t : List Bool) =>
      t.foldl (fun s b => step (s, b)) (init (List.replicate m false))
    let pad := List.replicate (31 * 2 ^ 2) false
    have hb0 : (scan n (pad ++ x0)).length ≤ 1 := by
      simpa only [pow_zero, add_zero] using hbound n (pad ++ x0) (hlen x0 rfl)
    have hb1 : (scan n (pad ++ x1)).length ≤ 1 := by
      simpa only [pow_zero, add_zero] using hbound n (pad ++ x1) (hlen x1 rfl)
    have hb2 : (scan n (pad ++ x2)).length ≤ 1 := by
      simpa only [pow_zero, add_zero] using hbound n (pad ++ x2) (hlen x2 rfl)
    have hb3 : (scan n (pad ++ x3)).length ≤ 1 := by
      simpa only [pow_zero, add_zero] using hbound n (pad ++ x3) (hlen x3 rfl)
    have hcbound : 24 ≤ (2 + 1) * n ^ 3 := by
      have h1 : 10 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn10 3
      omega
    refine ⟨n, 2, hnN, by omega, ?_⟩
    rcases pigeonhole_len_le_one hb0 hb1 hb2 hb3 with
      h | h | h | h | h | h
    · exact ⟨x0, x1, rfl, rfl, by decide, ⟨c0, by simpa [c0, wire1] using hcbound, eval_c0⟩, h⟩
    · exact ⟨x0, x2, rfl, rfl, by decide, ⟨c0, by simpa [c0, wire1] using hcbound, eval_c0⟩, h⟩
    · exact ⟨x0, x3, rfl, rfl, by decide, ⟨c0, by simpa [c0, wire1] using hcbound, eval_c0⟩, h⟩
    · exact ⟨x1, x2, rfl, rfl, by decide, ⟨c1, by simpa [c1, wire0] using hcbound, eval_c1⟩, h⟩
    · exact ⟨x1, x3, rfl, rfl, by decide, ⟨c1, by simpa [c1, wire0] using hcbound, eval_c1⟩, h⟩
    · exact ⟨x2, x3, rfl, rfl, by decide, ⟨c2, by simp [c2], eval_c2⟩, h⟩
  | 1 => exact h1 init step hinit hstep hbound N
  | k + 2 => exact h2 init step (k + 2) (by omega) hinit hstep hbound N

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1
