import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
/-!
Separate the full closed-five family, including both native simple five-path
representatives as well as native forks, from genuinely nonclosed higher
components. The first hypothesis permits arbitrary physical size and all
antisymmetric phases.
Credit: @nlhoahiep (problem), the merged reduction authors, @damred.
-/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def H1 : Prop :=
  let V := ℤ×ℤ×Bool
  let F (H : Finset (ℤ×ℤ)) (u:V) : Prop := cellsOf u⊆H
  let L (u v:V) : Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop := (∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z → z∉K → (cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→C H ({u,v,w,z,p}:Finset V)
  ∀ H,IsBenzenoid H→E H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

def H2 : Prop :=
  let V := ℤ×ℤ×Bool
  let F (H : Finset (ℤ×ℤ)) (u:V) : Prop := cellsOf u⊆H
  let L (u v:V) : Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop := (∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z → z∉K → (cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→C H ({u,v,w,z,p}:Finset V)
  ∀ H,IsBenzenoid H→7≤H.card→(8≤H.card∨27≤(verts H).card)→
    (∃ u v:V,u≠v ∧ F H u ∧ F H v)→
    (¬∃ u v:V,F H u ∧ F H v ∧ L u v ∧ ∀ w,F H w→w=u∨w=v)→
    (∃ u v:V,F H u∧F H v∧u≠v∧2≤(cellsOf u∩cellsOf v).card)→
    ¬(∀ u v:V,F H u→F H v→L u v→∀ w,F H w→w≠u→w≠v→(cellsOf u∩cellsOf w).card≤1 ∧ (cellsOf v∩cellsOf w).card≤1)→
    ¬(∀ u v w:V,F H u→F H v→F H w→u≠w→L u v→L v w→C H ({u,v,w}:Finset V))→
    ¬(∀ u v w z:V,F H u→F H v→F H w→F H z→u≠w→v≠z→u≠z→L u v→L v w→L w z→C H ({u,v,w,z}:Finset V))→
    ¬E H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→(∀ u v,-Real.pi≤θ u v ∧ θ u v≤Real.pi)→traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0)

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 H hb hsize hlarge hm hno hAdj hNM h3 h4 hEN θ hs hbd
  unfold H1 at h1
  unfold H2 at h2
  dsimp only at h1 h2
  let V := ℤ×ℤ×Bool
  let F (H : Finset (ℤ×ℤ)) (u:V) : Prop := cellsOf u⊆H
  let L (u v:V) : Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop := (∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z → z∉K → (cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→C H ({u,v,w,z,p}:Finset V)
  by_cases h : E H
  · exact h1 H hb h θ hs
  · exact h2 H hb hsize hlarge hm hno hAdj hNM h3 h4 h θ hs hbd

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
