import FormalConjectures.ErdosProblems.«128»
import Mathlib
/-!
# Refined pentagon equal-core attachment: 4n/29 radius

The class consists of finite triangle-free G with a cyclic five-labeling, all
illegal edges inside O, |O|=r, and all five label fibres outside O of equal
size s with 5r≤4s, equivalent to r≤4n/29. Arbitrary missing lawful edges are
allowed. This improves the n/9 equal-core radius from the independent R19
class by separating cross and same-label bad edges, and using the exact two
asymmetric missing-contact prices for each core label.

H1 isolates the stronger explicitly rational price inequality: x,e,f are
cross and two diagonal outsider edge masses, m,n are scaled missing-contact
masses. H2 is the actual finite graph transfer via the ten exact fractional
trials, Mantel, incidence and lossless finite rounding. H3 is the residual
case. The complete conventional price certificate uses affine local dual
prices and 997 independently exact replayed cubic Bernstein simplex leaves
from 12 dihedral order representatives, but those proofs are separate H1
and H2 submissions. This reduction itself does not solve general #128 or
claim a first result. Credit prior @damred pentagon n/9 and global edit
methods, @mattdax R6.H1, @bigdegenenergy #260573 finite rounding,
@ashnewmanjones edge counts, Norin--Yepremyan qualitative stability.
-/
namespace OMA.R_Erdos128_erdos_128_R20
open Finset SimpleGraph
open scoped Classical
def H1 : Prop :=
  ∀ (a : Fin 5 → ℚ) (r s : ℚ),
    0 < s → 0 ≤ r → (∑ i, a i) = r → (∀ i, 0 ≤ a i) → 5*r ≤ 4*s →
    ∀ (x e f m n : Fin 5 → ℚ),
    (∀ i : Fin 5,
      let A := a (i+4); let B := a (i+1);
      0 ≤ x i ∧ 0 ≤ e i ∧ 0 ≤ f i ∧ 0 ≤ m i ∧ 0 ≤ n i ∧
      x i ≤ A*B ∧ e i ≤ A^2/4 ∧ f i ≤ B^2/4 ∧ m i ≤ A ∧ n i ≤ B ∧
      x i ≤ B*m i+A*n i ∧ e i ≤ A*m i ∧ f i ≤ B*n i ∧
      x i+e i+f i ≤ (A+B)*(m i+n i) ∧ x i+e i+f i ≤ (A+B)^2/4) →
    (∑ i : Fin 5, (3*x i+9*e i/4+9*f i/4
      -(s+r/2-a i/2-a (i+4)-a (i+2))*m i
      -(s+r/2-a i/2-a (i+1)-a (i+3))*n i)) ≤
      ∑ i : Fin 5, (a (i+1)+a (i+4)-2*r/5)^2

def H2 : Prop :=
  (
  ∀ (a : Fin 5 → ℚ) (r s : ℚ),
    0 < s → 0 ≤ r → (∑ i, a i) = r → (∀ i, 0 ≤ a i) → 5*r ≤ 4*s →
    ∀ (x e f m n : Fin 5 → ℚ),
    (∀ i : Fin 5,
      let A := a (i+4); let B := a (i+1);
      0 ≤ x i ∧ 0 ≤ e i ∧ 0 ≤ f i ∧ 0 ≤ m i ∧ 0 ≤ n i ∧
      x i ≤ A*B ∧ e i ≤ A^2/4 ∧ f i ≤ B^2/4 ∧ m i ≤ A ∧ n i ≤ B ∧
      x i ≤ B*m i+A*n i ∧ e i ≤ A*m i ∧ f i ≤ B*n i ∧
      x i+e i+f i ≤ (A+B)*(m i+n i) ∧ x i+e i+f i ≤ (A+B)^2/4) →
    (∑ i : Fin 5, (3*x i+9*e i/4+9*f i/4
      -(s+r/2-a i/2-a (i+4)-a (i+2))*m i
      -(s+r/2-a i/2-a (i+1)-a (i+3))*n i)) ≤
      ∑ i : Fin 5, (a (i+1)+a (i+4)-2*r/5)^2
  ) →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
  (∃ (C : V → Fin 5) (O : Finset V) (s : ℕ),
    5*O.card ≤ 4*s ∧
    (∀ i : Fin 5, ((Finset.univ : Finset V).filter fun v=>v∉O ∧ C v=i).card=s) ∧
    (∀ u v, G.Adj u v → (((C u).val+1)%5==(C v).val || ((C v).val+1)%5==(C u).val)=true ∨ (u∈O∧v∈O))) →
  ∃ S : Set V, 2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
  ¬ (∃ (C : V → Fin 5) (O : Finset V) (s : ℕ),
    5*O.card ≤ 4*s ∧
    (∀ i : Fin 5, ((Finset.univ : Finset V).filter fun v=>v∉O ∧ C v=i).card=s) ∧
    (∀ u v, G.Adj u v → (((C u).val+1)%5==(C v).val || ((C v).val+1)%5==(C u).val)=true ∨ (u∈O∧v∈O))) →
  ∃ S : Set V, 2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2

theorem main : H1 → H2 → H3 → type_of% @Erdos128.erdos_128 :=by
  classical
  intro price transfer far V _ G bad tri
  by_cases near : (∃ (C : V → Fin 5) (O : Finset V) (s : ℕ),
    5*O.card ≤ 4*s ∧
    (∀ i : Fin 5, ((Finset.univ : Finset V).filter fun v=>v∉O ∧ C v=i).card=s) ∧
    (∀ u v, G.Adj u v → (((C u).val+1)%5==(C v).val || ((C v).val+1)%5==(C u).val)=true ∨ (u∈O∧v∈O)))
  · obtain ⟨S,hs,hq⟩:=transfer price V G tri near
    exact (not_lt_of_ge hq) (bad S hs)
  · obtain ⟨S,hs,hq⟩:=far V G tri near
    exact (not_lt_of_ge hq) (bad S hs)
end OMA.R_Erdos128_erdos_128_R20
