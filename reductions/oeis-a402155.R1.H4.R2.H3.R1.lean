import OMAReductions.R_oeis_a402155_R1_H4_R2
import Mathlib

/-!
# A finite integer linear feasibility test on the triangular support

Credit: @Magicalliuning (Liuning Peng) with OpenAI Codex (GPT-6).
Sources: Ferudun, https://oeis.org/A402155/a402155.txt §§2.1, 2.8;
@kamn, PR 188176 and the proof of R1.H3; @joaotiagojose, the growth bound
in notes 3161931, 3161933, 3161936 and the merged envelope PR 399846.

For each fixed n the grid test uses O(n+1) bounded integer variables.
It has no input height parameter, integer divisions or iteration. v counts
north departures, d is the excess south count, and t is the east net
current after removing the horizontal gradient of v. In particular d is
binary and t lies in {0,1,2}. The extra west column for t is intentional.

H1 gives existence and the same bottom output at every grid solution and
every accepted digit table. H2 asks only to construct ONE grid solution
per n satisfying an extra uniform two-sided linear inequality. H2 is open.
-/
namespace OMA.R_oeis_a402155_R1_H4_R2_H3_R1

def H1 : Prop :=
  let A (d : ℤ × ℤ → ℤ) (x y : ℤ) : ℤ :=
    (d (x,y+1)+3)/4 + (d (x-1,y)+2)/4 + (d (x,y-1)+1)/4 + d (x+1,y)/4
  let F (d b : ℤ × ℤ → ℤ) (v : ℤ × ℤ) : ℤ :=
    let x := v.1
    let y := v.2+1
    4*b (x,y) - b (x,y+1) - b (x-1,y) - b (x+1,y) + d (x,y) - A d x y
  let B (H : ℕ) (d : ℤ × ℤ → ℤ) := (F d)^[H+1] (fun _ => 0)
  let accept (n H : ℕ) (d : ℤ × ℤ → ℤ) : Prop :=
    ((∀ v, 0 ≤ d v ∧ d v < 4) ∧
     (∀ v, d v ≠ 0 → -(H:ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H)) ∧
    ∀ x : ℤ, B H d (x,0) = if x=0 then (n:ℤ) else 0
  let X (H : ℕ) (d : ℤ × ℤ → ℤ) (m : ℤ) := B H d (m,1) + (d (m,1)+3)/4
  let C (n : ℕ) (p : ℤ × ℤ) :=
    let r : ℤ := Nat.sqrt (24*n)
    1 ≤ p.2 ∧ -r ≤ p.1 ∧ p.1+p.2-1 ≤ r
  let L (n : ℕ) (v d t : ℤ × ℤ → ℤ) :=
    (∀ p, 0 ≤ v p ∧ 0 ≤ d p ∧ d p ≤ 1 ∧ v p + d p ≤ n ∧
      0 ≤ t p ∧ t p ≤ 1 + d p - d (p.1+1,p.2)) ∧
    ((∀ p, ¬C n p → v p = 0 ∧ d p = 0) ∧
     (∀ p, ¬C n p → ¬C n (p.1+1,p.2) → t p = 0)) ∧
    ∀ x y : ℤ, 1 ≤ y →
      4*v (x,y) - v (x+1,y) - v (x-1,y) - v (x,y-1) - v (x,y+1)
        + d (x,y) - d (x,y+1) + t (x,y) - t (x-1,y) =
          if (x,y) = (0,1) then (n:ℤ) else 0
  ∀ n : ℕ, (∃ v d t, L n v d t) ∧
    ∀ (H : ℕ) (z : ℤ × ℤ → ℤ), accept n H z →
      ∀ v d t, L n v d t → ∀ m : ℤ, X H z m = v (m,1) + d (m,1)

def H2 : Prop :=
  let C (n : ℕ) (p : ℤ × ℤ) :=
    let r : ℤ := Nat.sqrt (24*n)
    1 ≤ p.2 ∧ -r ≤ p.1 ∧ p.1+p.2-1 ≤ r
  let L (n : ℕ) (v d t : ℤ × ℤ → ℤ) :=
    (∀ p, 0 ≤ v p ∧ 0 ≤ d p ∧ d p ≤ 1 ∧ v p + d p ≤ n ∧
      0 ≤ t p ∧ t p ≤ 1 + d p - d (p.1+1,p.2)) ∧
    ((∀ p, ¬C n p → v p = 0 ∧ d p = 0) ∧
     (∀ p, ¬C n p → ¬C n (p.1+1,p.2) → t p = 0)) ∧
    ∀ x y : ℤ, 1 ≤ y →
      4*v (x,y) - v (x+1,y) - v (x-1,y) - v (x,y-1) - v (x,y+1)
        + d (x,y) - d (x,y+1) + t (x,y) - t (x-1,y) =
          if (x,y) = (0,1) then (n:ℤ) else 0
  ∃ K : ℤ, ∀ n : ℕ, ∃ v d t, L n v d t ∧
     |2*(v (0,1)+d (0,1)+(v (1,1)+d (1,1)))-(n:ℤ)| ≤ K

theorem main : H1 → H2 → OMA.R_oeis_a402155_R1_H4_R2.H3 := by
  intro all one
  obtain ⟨K,hK⟩ := one
  refine ⟨K,fun n H z hz => ?_⟩
  obtain ⟨v,d,t,h,b⟩ := hK n
  have g := (all n).2 H z hz v d t h
  rw [g 0,g 1]
  exact b

end OMA.R_oeis_a402155_R1_H4_R2_H3_R1
