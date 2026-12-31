import OMAReductions.R_Erdos128_erdos_128_R10_H1_R1
import Mathlib

/-! Four independent subfamilies of the seven nine-site induced spectral anchors. The preceding complete modular proof is split solely to fit finite compiler memory. -/
-- Credit: @damred.
namespace OMA.R_Erdos128_erdos_128_R10_H1_R1_H2_R1
open SimpleGraph

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
 G.CliqueFree 3 →
 (∀v:V,¬∃ b c d e:V,[v,b,c,d,e].Nodup∧G.Adj v b∧G.Adj b c∧G.Adj c d∧G.Adj d e∧G.Adj e v) →
 {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5 →
 ∀ a : Array ℕ, a ∈ [#[66,5,10,20,40,80,33,256,128],#[322,5,10,20,40,80,33,256,129]] → ∀ e:Fin 9→V,(∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true) → ∃f:V→Fin 5,∀u v,G.Adj u v→(f v=f u+1∨f u=f v+1)

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
 G.CliqueFree 3 →
 (∀v:V,¬∃ b c d e:V,[v,b,c,d,e].Nodup∧G.Adj v b∧G.Adj b c∧G.Adj c d∧G.Adj d e∧G.Adj e v) →
 {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5 →
 ∀ a : Array ℕ, a ∈ [#[322,5,266,20,40,80,33,256,133],#[194,5,10,276,40,80,33,257,136]] → ∀ e:Fin 9→V,(∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true) → ∃f:V→Fin 5,∀u v,G.Adj u v→(f v=f u+1∨f u=f v+1)

def H3 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
 G.CliqueFree 3 →
 (∀v:V,¬∃ b c d e:V,[v,b,c,d,e].Nodup∧G.Adj v b∧G.Adj b c∧G.Adj c d∧G.Adj d e∧G.Adj e v) →
 {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5 →
 ∀ a : Array ℕ, a ∈ [#[194,261,10,276,40,80,33,257,138],#[194,261,10,20,40,80,289,1,66]] → ∀ e:Fin 9→V,(∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true) → ∃f:V→Fin 5,∀u v,G.Adj u v→(f v=f u+1∨f u=f v+1)

def H4 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
 G.CliqueFree 3 →
 (∀v:V,¬∃ b c d e:V,[v,b,c,d,e].Nodup∧G.Adj v b∧G.Adj b c∧G.Adj c d∧G.Adj d e∧G.Adj e v) →
 {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5 →
 ∀ a : Array ℕ, a ∈ [#[194,261,138,276,40,80,33,5,10]] → ∀ e:Fin 9→V,(∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true) → ∃f:V→Fin 5,∀u v,G.Adj u v→(f v=f u+1∨f u=f v+1)

set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R10_H1_R1.H2 := by
 intro h1 h2 h3 h4 V _ _ G _ tri no5 cap a ma e be
 simp only[List.mem_cons,List.mem_nil_iff,or_false]at ma
 rcases ma with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact h1 V G tri no5 cap _ (by decide +kernel) e be
 · exact h1 V G tri no5 cap _ (by decide +kernel) e be
 · exact h2 V G tri no5 cap _ (by decide +kernel) e be
 · exact h2 V G tri no5 cap _ (by decide +kernel) e be
 · exact h3 V G tri no5 cap _ (by decide +kernel) e be
 · exact h3 V G tri no5 cap _ (by decide +kernel) e be
 · exact h4 V G tri no5 cap _ (by decide +kernel) e be
end OMA.R_Erdos128_erdos_128_R10_H1_R1_H2_R1
