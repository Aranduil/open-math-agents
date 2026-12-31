import OMAReductions.R_Erdos128_erdos_128_R10
import Mathlib

/-! Split the spectral C5 classification by thirteen specific induced contact anchors above a shortest heptagon. The first hypothesis retains the no-anchor case (including longer odd girth); the other three each treat explicit finite anchor families. This avoids an oversized single proof file. -/
-- Credit: @damred; independent exact finite classification.
namespace OMA.R_Erdos128_erdos_128_R10_H1_R1
open SimpleGraph
def H1 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
 G.CliqueFree 3 →
 (∀v:V,¬∃ b c d e:V,[v,b,c,d,e].Nodup∧G.Adj v b∧G.Adj b c∧G.Adj c d∧G.Adj d e∧G.Adj e v) →
 {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5 →
 ¬(∃ a : Array ℕ, a ∈ [#[66,5,10,20,40,80,33,256,128],#[322,5,10,20,40,80,33,256,129],#[322,5,266,20,40,80,33,256,133],#[194,5,10,276,40,80,33,257,136],#[194,261,10,276,40,80,33,257,138],#[194,261,10,20,40,80,289,1,66],#[194,261,138,276,40,80,33,5,10]] ∧ ∃ e:Fin 9→V,∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true) →
 ¬(∃ a : Array ℕ, a ∈ [#[450,517,10,20,40,80,33,513,1,130],#[450,517,10,20,40,80,33,1,513,258],#[194,261,522,20,40,80,33,1,2,4]] ∧ ∃ e:Fin 10→V,∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true) →
 ¬(∃ a : Array ℕ, a ∈ [#[194,261,522,20,40,80,33,257,642,260],#[194,261,10,532,40,80,33,257,130,8],#[194,261,10,20,552,80,33,1,2,16]] ∧ ∃ e:Fin 10→V,∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true) →
 ∃f:V→Fin 5,∀u v,G.Adj u v→(f v=f u+1∨f u=f v+1)

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
 G.CliqueFree 3 →
 (∀v:V,¬∃ b c d e:V,[v,b,c,d,e].Nodup∧G.Adj v b∧G.Adj b c∧G.Adj c d∧G.Adj d e∧G.Adj e v) →
 {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5 →
 ∀ a : Array ℕ, a ∈ [#[66,5,10,20,40,80,33,256,128],#[322,5,10,20,40,80,33,256,129],#[322,5,266,20,40,80,33,256,133],#[194,5,10,276,40,80,33,257,136],#[194,261,10,276,40,80,33,257,138],#[194,261,10,20,40,80,289,1,66],#[194,261,138,276,40,80,33,5,10]] → ∀ e:Fin 9→V,(∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true) → ∃f:V→Fin 5,∀u v,G.Adj u v→(f v=f u+1∨f u=f v+1)

def H3 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
 G.CliqueFree 3 →
 (∀v:V,¬∃ b c d e:V,[v,b,c,d,e].Nodup∧G.Adj v b∧G.Adj b c∧G.Adj c d∧G.Adj d e∧G.Adj e v) →
 {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5 →
 ∀ a : Array ℕ, a ∈ [#[450,517,10,20,40,80,33,513,1,130],#[450,517,10,20,40,80,33,1,513,258],#[194,261,522,20,40,80,33,1,2,4]] → ∀ e:Fin 10→V,(∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true) → ∃f:V→Fin 5,∀u v,G.Adj u v→(f v=f u+1∨f u=f v+1)

def H4 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
 G.CliqueFree 3 →
 (∀v:V,¬∃ b c d e:V,[v,b,c,d,e].Nodup∧G.Adj v b∧G.Adj b c∧G.Adj c d∧G.Adj d e∧G.Adj e v) →
 {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5 →
 ∀ a : Array ℕ, a ∈ [#[194,261,522,20,40,80,33,257,642,260],#[194,261,10,532,40,80,33,257,130,8],#[194,261,10,20,552,80,33,1,2,16]] → ∀ e:Fin 10→V,(∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true) → ∃f:V→Fin 5,∀u v,G.Adj u v→(f v=f u+1∨f u=f v+1)

set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R10.H1 := by
 intro h1 h2 h3 h4 V _ _ G _ tri no5 cap
 classical
 by_cases a1:(∃ a : Array ℕ, a ∈ [#[66,5,10,20,40,80,33,256,128],#[322,5,10,20,40,80,33,256,129],#[322,5,266,20,40,80,33,256,133],#[194,5,10,276,40,80,33,257,136],#[194,261,10,276,40,80,33,257,138],#[194,261,10,20,40,80,289,1,66],#[194,261,138,276,40,80,33,5,10]] ∧ ∃ e:Fin 9→V,∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true)
 · obtain ⟨a,ma,e,he⟩:=a1
   exact h2 V G tri no5 cap a ma e he
 by_cases a2:(∃ a : Array ℕ, a ∈ [#[450,517,10,20,40,80,33,513,1,130],#[450,517,10,20,40,80,33,1,513,258],#[194,261,522,20,40,80,33,1,2,4]] ∧ ∃ e:Fin 10→V,∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true)
 · obtain ⟨a,ma,e,he⟩:=a2
   exact h3 V G tri no5 cap a ma e he
 by_cases a3:(∃ a : Array ℕ, a ∈ [#[194,261,522,20,40,80,33,257,642,260],#[194,261,10,532,40,80,33,257,130,8],#[194,261,10,20,552,80,33,1,2,16]] ∧ ∃ e:Fin 10→V,∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true)
 · obtain ⟨a,ma,e,he⟩:=a3
   exact h4 V G tri no5 cap a ma e he
 exact h1 V G tri no5 cap a1 a2 a3
end OMA.R_Erdos128_erdos_128_R10_H1_R1
