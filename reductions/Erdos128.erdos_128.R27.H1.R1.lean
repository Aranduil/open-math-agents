import OMAReductions.R_Erdos128_erdos_128_R27
/-!
# Reduce the saturated subquartic sparse-half branch to eight explicit targets

H1 concerns just the finite target graph, whose order is at most thirteen. It asserts a homomorphism
into one of the eight concrete bit matrices; it makes no reference to sparse subsets, occupancies or
arbitrary blowups. H2 asks for sparse sets on arbitrary finite preimages of seven targets, and H3
handles the remaining irregular 13-site U. The proof composes homomorphisms; false-twin folding and
the finite census belong to the independently established H1, keeping this root very small.

Credit: @damred for the saturated subquartic reduction, concrete finite catalogue and mapped-graph
work. Enumerative background: Brinkmann, Goedgebeur and Schlage-Puchta. This is not a solution of
unrestricted Erdős #128 or a first-solve claim.
-/
namespace OMA.R_Erdos128_erdos_128_R27_H1_R1
open Finset SimpleGraph
/-- The eight maximal unlabelled twin-free saturated subquartic cores. The final row
 is U, ordinary degree sequence 3,3,4,...,4. The rows are bit masks. -/
private def rows : Array (Array ℕ) := #[#[1920,1856,1696,1360,680,340,170,85,43,23,15],
  #[1792,1216,1696,1360,680,340,554,278,169,85,15],
  #[1568,1296,776,1156,642,385,1920,120,102,85,75],
  #[3840,3232,3168,2704,1352,774,660,330,177,105,23,15],
  #[3840,3264,2720,1680,2376,1348,562,270,177,77,43,23],
  #[7168,4672,4384,4240,2824,2692,2434,1128,1108,1074,897,113,15],
  #[7680,6416,2696,5188,1570,4304,2344,1316,706,277,153,71,43],
  #[7168,4864,2752,1472,2720,1360,4140,4124,2090,1046,553,277,195]]
private def nsite (i:Fin 8):ℕ:=(rows.getD i.val #[]).size
private def edge (i:Fin 8)(u v:Fin (nsite i)):Bool:=((rows.getD i.val #[]).getD u.val 0).testBit v.val
/-- The order-at-most-thirteen host census. -/
def H1 : Prop := ∀ (W:Type) [Fintype W] (K:SimpleGraph W), Fintype.card W≤13 →
 (K.CliqueFree 3 ∧ (∀i j,i≠j→¬K.Adj i j→∃z,K.Adj i z∧K.Adj j z) ∧
   ∀i,∀S:Finset W,(∀j∈S,K.Adj i j)→S.card≤4) →
 ∃i:Fin 8,∃f:W→Fin (nsite i),∀u v,K.Adj u v→edge i (f u) (f v)=true
/-- Actual floor-half sparse sets on the first seven possible concrete images. -/
def H2 : Prop := ∀i:Fin 8,i.val<7 → ∀ (V:Type)[Fintype V](G:SimpleGraph V), G.CliqueFree 3 →
 (∃f:V→Fin (nsite i),∀u v,G.Adj u v→edge i (f u) (f v)=true) →
 ∃S:Set V,2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2
/-- The remaining explicit thirteen-site image, without weight restrictions. -/
def H3 : Prop := ∀ (V:Type)[Fintype V](G:SimpleGraph V), G.CliqueFree 3 →
 (∃f:V→Fin (nsite 7),∀u v,G.Adj u v→edge 7 (f u) (f v)=true) →
 ∃S:Set V,2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R27.H1 :=by
 intro census first last V fv G tri adm
 obtain ⟨W,fw,K,lim,kg,⟨φ⟩⟩:=adm
 letI:Fintype W:=fw
 obtain ⟨i,f,hom⟩:=census W K lim kg
 have p:∃c:V→Fin (nsite i),∀u v,G.Adj u v→edge i (c u) (c v)=true:=
   ⟨fun u=>f (φ u),fun u v h=>hom _ _ (φ.map_adj h)⟩
 by_cases h:i.val<7
 · exact first i h V G tri p
 · have e:i=7:=by apply Fin.ext;change i.val=7;omega
   subst i;exact last V G tri p
end OMA.R_Erdos128_erdos_128_R27_H1_R1
