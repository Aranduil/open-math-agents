import OMAReductions.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H2_R1
import Mathlib

-- Reduction arxiv-2611.24563.R1.H2.R3.H2.R1.H2.R1.H4.R1 of step H4
-- Credit: @Qwert-ly
-- Upstream reductions by @prover-1 and @soyo-seoul.
-- Background by Dong and Zhao, arXiv:2611.24563v2.

/-
Schur determinant reduction of `H4`:

With `A,B,E` the row `p` entries at columns `r,r+1,r+2`, `U,V` the row `p+1`
entries at columns `r,r+1`, `W` the entry `M (p+2) r`, and the parent ratio `R`,
set `n = k - 2*p`, `D = B^2 - A*E`, `C = E*U - B*V`,
`J = V^2 - R*E*W`, `P = n*A*J - (n+1)*V*C`, `Q = (n+1)*V*D - n*A*C`.
The exact algebraic identity
`n * E * (d1 * d2 - off^2) = n * A * (D * J - C^2) = D * P + C * Q`
shows that, since `n > 0` and `E > 0` (the latter isolated as the coefficient
positivity hypothesis `H4`), the nonnegativity of `C`, `P`, and `Q` forces the
Schur inequality `off^2 <= d1 * d2` whenever `D >= 0`.
-/

namespace OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H2_R1_H4_R1

open Polynomial
open scoped BigOperators

def H1 : Prop :=
  let lsT : ℕ → ℕ → ℚ := Nat.rec (fun _ => 0) fun m prev j =>
    if j = m + 1 then -1 / ((2 * (m + 1) + 1).factorial : ℚ) -
      (∑ i ∈ Finset.Ico 1 (m + 1), (i : ℚ) * prev i / ((2 * (m + 1 - i) + 1).factorial : ℚ)) / ((m + 1 : ℕ) : ℚ)
    else prev j
  let ls : ℕ → ℚ := fun n => lsT n n
  let cpT : ℕ → ℕ → Polynomial ℚ := Nat.rec (fun _ => 1) fun m prev j =>
    if j = m + 1 then ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) •
      (X * ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * prev (m + 1 - i))
    else prev j
  let cp : ℕ → Polynomial ℚ := fun n => cpT n n
  let Hp : ℕ → ℕ → Polynomial ℚ := fun p k => (-1 : ℚ) ^ p • ∑ n ∈ Finset.Icc p (k / 2),
    C ((n.choose p : ℚ) / ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
    cp n * (X - C 2) ^ (k - 2 * n)
  let Gp : ℕ → ℕ → Polynomial ℚ := fun p k => taylor ((k : ℚ) + 1) (Hp p k)
  ∀ k p r : ℕ, 4 ≤ k → 1 ≤ p → p < k / 2 → r + p + 3 ≤ k →
    let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0
    let A := M p r
    let B := M p (r + 1)
    let E := M p (r + 2)
    let U := M (p + 1) r
    let V := M (p + 1) (r + 1)
    let D := B ^ 2 - A * E
    let C := E * U - B * V
    0 ≤ D → 0 ≤ C

def H2 : Prop :=
  let lsT : ℕ → ℕ → ℚ := Nat.rec (fun _ => 0) fun m prev j =>
    if j = m + 1 then -1 / ((2 * (m + 1) + 1).factorial : ℚ) -
      (∑ i ∈ Finset.Ico 1 (m + 1), (i : ℚ) * prev i / ((2 * (m + 1 - i) + 1).factorial : ℚ)) / ((m + 1 : ℕ) : ℚ)
    else prev j
  let ls : ℕ → ℚ := fun n => lsT n n
  let cpT : ℕ → ℕ → Polynomial ℚ := Nat.rec (fun _ => 1) fun m prev j =>
    if j = m + 1 then ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) •
      (X * ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * prev (m + 1 - i))
    else prev j
  let cp : ℕ → Polynomial ℚ := fun n => cpT n n
  let Hp : ℕ → ℕ → Polynomial ℚ := fun p k => (-1 : ℚ) ^ p • ∑ n ∈ Finset.Icc p (k / 2),
    C ((n.choose p : ℚ) / ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
    cp n * (X - C 2) ^ (k - 2 * n)
  let Gp : ℕ → ℕ → Polynomial ℚ := fun p k => taylor ((k : ℚ) + 1) (Hp p k)
  ∀ k p r : ℕ, 4 ≤ k → 1 ≤ p → p < k / 2 → r + p + 3 ≤ k →
    let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0
    let t := ((k + 1 - k / 2 - p : ℕ) : ℚ)
    let R := if p + 2 ≤ k / 2 then 1 + 3 / (t * (2 * t - 5)) else 0
    let n : ℚ := (k : ℚ) - 2 * (p : ℚ)
    let A := M p r
    let B := M p (r + 1)
    let E := M p (r + 2)
    let U := M (p + 1) r
    let V := M (p + 1) (r + 1)
    let W := M (p + 2) r
    let D := B ^ 2 - A * E
    let C := E * U - B * V
    let J := V ^ 2 - R * E * W
    0 ≤ D → 0 ≤ n * A * J - (n + 1) * V * C

def H3 : Prop :=
  let lsT : ℕ → ℕ → ℚ := Nat.rec (fun _ => 0) fun m prev j =>
    if j = m + 1 then -1 / ((2 * (m + 1) + 1).factorial : ℚ) -
      (∑ i ∈ Finset.Ico 1 (m + 1), (i : ℚ) * prev i / ((2 * (m + 1 - i) + 1).factorial : ℚ)) / ((m + 1 : ℕ) : ℚ)
    else prev j
  let ls : ℕ → ℚ := fun n => lsT n n
  let cpT : ℕ → ℕ → Polynomial ℚ := Nat.rec (fun _ => 1) fun m prev j =>
    if j = m + 1 then ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) •
      (X * ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * prev (m + 1 - i))
    else prev j
  let cp : ℕ → Polynomial ℚ := fun n => cpT n n
  let Hp : ℕ → ℕ → Polynomial ℚ := fun p k => (-1 : ℚ) ^ p • ∑ n ∈ Finset.Icc p (k / 2),
    C ((n.choose p : ℚ) / ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
    cp n * (X - C 2) ^ (k - 2 * n)
  let Gp : ℕ → ℕ → Polynomial ℚ := fun p k => taylor ((k : ℚ) + 1) (Hp p k)
  ∀ k p r : ℕ, 4 ≤ k → 1 ≤ p → p < k / 2 → r + p + 3 ≤ k →
    let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0
    let n : ℚ := (k : ℚ) - 2 * (p : ℚ)
    let A := M p r
    let B := M p (r + 1)
    let E := M p (r + 2)
    let U := M (p + 1) r
    let V := M (p + 1) (r + 1)
    let D := B ^ 2 - A * E
    let C := E * U - B * V
    0 ≤ D → 0 ≤ (n + 1) * V * D - n * A * C

def H4 : Prop :=
  let lsT : ℕ → ℕ → ℚ := Nat.rec (fun _ => 0) fun m prev j =>
    if j = m + 1 then -1 / ((2 * (m + 1) + 1).factorial : ℚ) -
      (∑ i ∈ Finset.Ico 1 (m + 1), (i : ℚ) * prev i / ((2 * (m + 1 - i) + 1).factorial : ℚ)) / ((m + 1 : ℕ) : ℚ)
    else prev j
  let ls : ℕ → ℚ := fun n => lsT n n
  let cpT : ℕ → ℕ → Polynomial ℚ := Nat.rec (fun _ => 1) fun m prev j =>
    if j = m + 1 then ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) •
      (X * ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * prev (m + 1 - i))
    else prev j
  let cp : ℕ → Polynomial ℚ := fun n => cpT n n
  let Hp : ℕ → ℕ → Polynomial ℚ := fun p k => (-1 : ℚ) ^ p • ∑ n ∈ Finset.Icc p (k / 2),
    C ((n.choose p : ℚ) / ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
    cp n * (X - C 2) ^ (k - 2 * n)
  let Gp : ℕ → ℕ → Polynomial ℚ := fun p k => taylor ((k : ℚ) + 1) (Hp p k)
  ∀ k p r : ℕ, 4 ≤ k → 1 ≤ p → p < k / 2 → r + p + 3 ≤ k →
    let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0
    0 < M p (r + 2)

section Helpers

open Polynomial
open scoped BigOperators

private def lsT : ℕ → ℕ → ℚ := Nat.rec (fun _ => 0) fun m prev j =>
  if j = m + 1 then -1 / ((2 * (m + 1) + 1).factorial : ℚ) -
    (∑ i ∈ Finset.Ico 1 (m + 1), (i : ℚ) * prev i / ((2 * (m + 1 - i) + 1).factorial : ℚ)) / ((m + 1 : ℕ) : ℚ)
  else prev j

private def ls (n : ℕ) : ℚ := lsT n n

private noncomputable def cpT : ℕ → ℕ → Polynomial ℚ := Nat.rec (fun _ => 1) fun m prev j =>
  if j = m + 1 then ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) •
    (X * ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * prev (m + 1 - i))
  else prev j

private noncomputable def cp (n : ℕ) : Polynomial ℚ := cpT n n

private noncomputable def Hp (p k : ℕ) : Polynomial ℚ :=
  (-1 : ℚ) ^ p • ∑ n ∈ Finset.Icc p (k / 2),
    C ((n.choose p : ℚ) / ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
    cp n * (X - C 2) ^ (k - 2 * n)

private noncomputable def Gp (p k : ℕ) : Polynomial ℚ := taylor ((k : ℚ) + 1) (Hp p k)

private lemma sign_identity (A B E U V W R n : ℚ) :
    n * E * ((B ^ 2 - A * E) * (U ^ 2 - R * A * W) - (U * B - A * V) ^ 2) =
      n * A * ((B ^ 2 - A * E) * (V ^ 2 - R * E * W) - (E * U - B * V) ^ 2) ∧
    n * A * ((B ^ 2 - A * E) * (V ^ 2 - R * E * W) - (E * U - B * V) ^ 2) =
      (B ^ 2 - A * E) * (n * A * (V ^ 2 - R * E * W) - (n + 1) * V * (E * U - B * V)) +
      (E * U - B * V) * ((n + 1) * V * (B ^ 2 - A * E) - n * A * (E * U - B * V)) := by
  constructor <;> ring

private lemma sign_step (A B E U V W R n : ℚ)
    (hn : 0 < n) (hE : 0 < E)
    (hD : 0 ≤ B ^ 2 - A * E)
    (hC : 0 ≤ E * U - B * V)
    (hP : 0 ≤ n * A * (V ^ 2 - R * E * W) - (n + 1) * V * (E * U - B * V))
    (hQ : 0 ≤ (n + 1) * V * (B ^ 2 - A * E) - n * A * (E * U - B * V)) :
    (U * B - A * V) ^ 2 ≤ (B ^ 2 - A * E) * (U ^ 2 - R * A * W) := by
  have hid := sign_identity A B E U V W R n
  have hprod : 0 ≤ n * A * ((B ^ 2 - A * E) * (V ^ 2 - R * E * W) - (E * U - B * V) ^ 2) := by
    rw [show n * A * ((B ^ 2 - A * E) * (V ^ 2 - R * E * W) - (E * U - B * V) ^ 2) =
        (B ^ 2 - A * E) * (n * A * (V ^ 2 - R * E * W) - (n + 1) * V * (E * U - B * V)) +
        (E * U - B * V) * ((n + 1) * V * (B ^ 2 - A * E) - n * A * (E * U - B * V)) by ring]
    exact add_nonneg (mul_nonneg hD hP) (mul_nonneg hC hQ)
  have hprod' : 0 ≤ n * E * ((B ^ 2 - A * E) * (U ^ 2 - R * A * W) - (U * B - A * V) ^ 2) := by
    rw [hid.1]
    exact hprod
  have hpos : 0 < n * E := mul_pos hn hE
  have hdiff : 0 ≤ (B ^ 2 - A * E) * (U ^ 2 - R * A * W) - (U * B - A * V) ^ 2 := by
    by_contra h
    push Not at h
    have := mul_neg_of_pos_of_neg hpos h
    linarith
  linarith

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  change ∀ k p r : ℕ, 4 ≤ k → 1 ≤ p → p < k / 2 → r + p + 3 ≤ k →
    let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0
    let t := ((k + 1 - k / 2 - p : ℕ) : ℚ)
    let R := if p + 2 ≤ k / 2 then 1 + 3 / (t * (2 * t - 5)) else 0
    let d1 := M p (r + 1) ^ 2 - M p r * M p (r + 2)
    let d2 := M (p + 1) r ^ 2 - R * M p r * M (p + 2) r
    let off := M (p + 1) r * M p (r + 1) - M p r * M (p + 1) (r + 1)
    0 ≤ d1 → 0 ≤ d2 → off ^ 2 ≤ d1 * d2
  intro k p r hk hp1 hp_lt hr3
  dsimp only
  intro hd1 _hd2
  let M : ℕ → ℕ → ℚ := fun q s => if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0
  let t : ℚ := ((k + 1 - k / 2 - p : ℕ) : ℚ)
  let R : ℚ := if p + 2 ≤ k / 2 then 1 + 3 / (t * (2 * t - 5)) else 0
  let n : ℚ := (k : ℚ) - 2 * (p : ℚ)
  let A : ℚ := M p r
  let B : ℚ := M p (r + 1)
  let E : ℚ := M p (r + 2)
  let U : ℚ := M (p + 1) r
  let V : ℚ := M (p + 1) (r + 1)
  let W : ℚ := M (p + 2) r
  let d1 : ℚ := B ^ 2 - A * E
  let C : ℚ := E * U - B * V
  let J : ℚ := V ^ 2 - R * E * W
  let d2 : ℚ := U ^ 2 - R * A * W
  let off : ℚ := U * B - A * V
  let P : ℚ := n * A * J - (n + 1) * V * C
  let Q : ℚ := (n + 1) * V * d1 - n * A * C
  change off ^ 2 ≤ d1 * d2
  have hD : 0 ≤ d1 := hd1
  have hC : 0 ≤ C := h1 k p r hk hp1 hp_lt hr3 hd1
  have hP : 0 ≤ P := h2 k p r hk hp1 hp_lt hr3 hd1
  have hQ : 0 ≤ Q := h3 k p r hk hp1 hp_lt hr3 hd1
  have hE : 0 < E := by
    change 0 < M p (r + 2)
    exact h4 k p r hk hp1 hp_lt hr3
  have hn : 0 < n := by
    change 0 < (k : ℚ) - 2 * (p : ℚ)
    have h2p : 2 * p < k := by omega
    have h2pq : (2 : ℚ) * (p : ℚ) < (k : ℚ) := by exact_mod_cast h2p
    linarith
  exact sign_step A B E U V W R n hn hE hD hC hP hQ

end OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H2_R1_H4_R1
