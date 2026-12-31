import FormalConjectures.ErdosProblems.«128»
import Mathlib
/-!
# Equal-fibre pentagon vertex-deletion radius: exact five-mass price reduction
The target class consists of triangle-free graphs with a cyclic five-labeling
whose illegal edges are entirely inside O, |O|=r, and all five label fibres
outside O have size s, where 8r≤5s, equivalently r≤n/9. Missing legal edges
are unrestricted. In particular deleting r arbitrary vertices to leave a
complete equal-fibre pentagon blow-up suffices, with arbitrary attachments.
H1 isolates a concrete rational five-mass quadratic pricing inequality with
actual induced-edge/missing-contact bounds; H2 is the finite graph transfer
conditional on that inequality. H3 is the genuine residual class. The price
inequality comes from ten fractional trials, a Jensen variance and five
triangle-free contact charges. This is not a solution of all Erdős #128.
Credit the existing finite rounding work @bigdegenenergy (#260573), induced
edge counts @ashnewmanjones, previous pentagon core proofs @mattdax and
@damred, and Norin--Yepremyan's qualitative stability (arXiv:1311.5818).
The quantitative n/9 target assumes equal-size core fibres and legal incident
contacts; it does not subsume arbitrary unequal-fibre deletion cores.
-/
namespace OMA.R_Erdos128_erdos_128_R19
open Finset SimpleGraph
open scoped Classical
def H1 : Prop :=
  ∀ (a : Fin 5 → ℚ) (r s : ℚ),
    0 < s → 0 ≤ r → (∑ i, a i) = r → (∀ i, 0 ≤ a i) → 8*r ≤ 5*s →
    ∀ (d m : Fin 5 → ℚ), (∀ i, 0 ≤ d i) → (∀ i, 0 ≤ m i) →
    (∀ i, 4*d i ≤ (a (i+1)+a (i+4))^2) →
    (∀ i, s*d i ≤ (a (i+1)+a (i+4))*m i) →
    (∑ i : Fin 5, (3*d i - ((s+r/2-a i/2-max (a (i+4)+a (i+2)) (a (i+1)+a (i+3)))/s)*m i)) ≤
      ∑ i : Fin 5, (a (i+1)+a (i+4)-2*r/5)^2

def H2 : Prop :=
  (∀ (a : Fin 5 → ℚ) (r s : ℚ),
    0 < s → 0 ≤ r → (∑ i, a i) = r → (∀ i, 0 ≤ a i) → 8*r ≤ 5*s →
    ∀ (d m : Fin 5 → ℚ), (∀ i, 0 ≤ d i) → (∀ i, 0 ≤ m i) →
    (∀ i, 4*d i ≤ (a (i+1)+a (i+4))^2) →
    (∀ i, s*d i ≤ (a (i+1)+a (i+4))*m i) →
    (∑ i : Fin 5, (3*d i - ((s+r/2-a i/2-max (a (i+4)+a (i+2)) (a (i+1)+a (i+3)))/s)*m i)) ≤
      ∑ i : Fin 5, (a (i+1)+a (i+4)-2*r/5)^2) →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
  (∃ (C : V → Fin 5) (O : Finset V) (s : ℕ),
    8*O.card ≤ 5*s ∧
    (∀ i : Fin 5, ((Finset.univ : Finset V).filter fun v=>v∉O ∧ C v=i).card=s) ∧
    (∀ u v, G.Adj u v → (((C u).val+1)%5==(C v).val || ((C v).val+1)%5==(C u).val)=true ∨ (u∈O∧v∈O))) →
  ∃ S : Set V, 2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
  ¬ (∃ (C : V → Fin 5) (O : Finset V) (s : ℕ),
    8*O.card ≤ 5*s ∧
    (∀ i : Fin 5, ((Finset.univ : Finset V).filter fun v=>v∉O ∧ C v=i).card=s) ∧
    (∀ u v, G.Adj u v → (((C u).val+1)%5==(C v).val || ((C v).val+1)%5==(C u).val)=true ∨ (u∈O∧v∈O))) →
  ∃ S : Set V, 2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2

theorem main : H1 → H2 → H3 → type_of% @Erdos128.erdos_128 :=by
  classical
  intro price transfer far V _ G bad tri
  by_cases near : (∃ (C : V → Fin 5) (O : Finset V) (s : ℕ),
    8*O.card ≤ 5*s ∧
    (∀ i : Fin 5, ((Finset.univ : Finset V).filter fun v=>v∉O ∧ C v=i).card=s) ∧
    (∀ u v, G.Adj u v → (((C u).val+1)%5==(C v).val || ((C v).val+1)%5==(C u).val)=true ∨ (u∈O∧v∈O)))
  · obtain ⟨S,hs,hq⟩:=transfer price V G tri near
    exact (not_lt_of_ge hq) (bad S hs)
  · obtain ⟨S,hs,hq⟩:=far V G tri near
    exact (not_lt_of_ge hq) (bad S hs)
end OMA.R_Erdos128_erdos_128_R19
