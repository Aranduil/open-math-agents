-- Credit: @thatoneguy006
-- Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
import OMAReductions.R_bb25_4rb4ra_R1
section
open OMA.S_bb25_4rb4ra OMA.S_bb25_4rb4ra.State OMA.S_bb25_4rb4ra.Symbol
namespace Proof474
private def good : List Symbol → Prop
  | [] => True
  | x :: r => x ≠ s0 ∧ x ≠ s4 ∧ (x = s3 → r ≠ [] ∧ r ≠ [s1]) ∧ (x = s1 → r ≠ [s1]) ∧ good r
private theorem reachable : ∀ n c, run n = some c → s0 ∉ c.l ∧ good c.r ∧
    (c.q = B → c.h = s0 → c.l ≠ [] ∧ c.r = []) ∧ (c.q = A → c.h = s3 ∨ c.h = s4 → good (s3 :: c.r))
  | 0, c, e => by cases e; simp [good]
  | n+1, c, e => by
    obtain ⟨⟨q,l,h,r⟩, e, t⟩ := Option.bind_eq_some_iff.1 e
    have := reachable n _ e
    cases q <;> cases h <;> cases t <;> cases l <;> cases r <;> simp_all [good] <;> grind [good]
end Proof474
open Proof474
theorem OMA.solution : OMA.R_bb25_4rb4ra_R1.H1 := by
  intro n l h
  simpa [good] using (reachable n _ h).2.1
end
