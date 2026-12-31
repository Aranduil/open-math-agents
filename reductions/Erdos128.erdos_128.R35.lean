import FormalConjectures.ErdosProblems.«128»
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
/-!
# Traced treewidth-four templates, separated shores and Clebsch fibres

We construct a homomorphism to the concrete Clebsch graph for every triangle-free
finite graph with a filled elimination order using at most three earlier neighbours,
or four when the entering incidence trace is one of 321 admitted cases. This is
sharp as a LOCAL extension guarantee: explicit witnesses reject the other 67
of the 388 labelled triangle-free four-old-plus-one-new traces. It is not a
characterization of all globally colourable graphs. A ten-vertex K5 subdivision
included by the rule has treewidth exactly four. A distinct thirteen-vertex
width-four graph cannot map into Clebsch (but does map into Andrasfai A4).

An unconditional graph inequality eliminates any half-size shore split into
pieces of size at most 13n/80: an exact half costs at most 127n²/6400 plus
the number of inter-piece edges on the shore. Consequently up to n²/6400
such edges are allowed. There can be arbitrarily many pieces; graphs inside
are only assumed triangle-free. This applies in particular to mapped graphs
whose eight Clebsch matched pair blocks have size at most 13n/80, without
requiring equal balance between the two fibres within a block. Residual H1
is the heavy, unfragmented Clebsch case; H2 is unrestricted outside both
certificates. Neither hypothetical residual is introduced as an axiom.

Credit: @damred for the independently checked 321-trace refinement, witnesses
and cut accounting. Prior work: Naserasr, Nigussie and Skrekovski (Discrete
Mathematics, doi:10.1016/j.disc.2009.04.032) already cover triangle-free
K5-minor-free graphs, hence width three; Chen and Naserasr (JCTB 145,
doi:10.1016/j.jctb.2020.04.002) study partial 3-trees and projective cubes.
Reznikov proved the unrestricted Clebsch sparse-half theorem. The elementary
component argument uses Mantel, convex integer packing, and the project's
R6 degree count. Not a first Clebsch result or the unrestricted Erdos proof.
-/
namespace OMA.R_Erdos128_erdos_128_R35

/- # Exact square budget of any number of small separated pieces
Place integer weights greedily into bins of cap c. This convex packing bound
is about squared counts, independent of graph structure, and is inclusive. -/
namespace FragmentSquare32
open Finset
private def P (c s:ℕ):ℕ:=(s/c)*c^2+(s%c)^2
private theorem push (c s x:ℕ) (hc:0< c) (hx:x≤ c):P c s+x^2≤ P c (s+x):=by
 let r:=s%c;let q:=s/c
 have inv:r+c*q=s:=Nat.mod_add_div s c
 have hr:r< c:=Nat.mod_lt _ hc
 by_cases sm:r+x< c
 · obtain ⟨eq1,eq2⟩:= (Nat.div_mod_unique (a:=s+x) (c:=r+x) (d:=q) hc).mpr ⟨by omega,sm⟩
   unfold P;rw[eq1,eq2];change q*c^2+r^2+x^2≤ q*c^2+(r+x)^2
   nlinarith only[Nat.zero_le (r*x)]
 · let h:=r+x-c
   have hh:h+c=r+x:=Nat.sub_add_cancel (by omega)
   obtain ⟨eq1,eq2⟩:=(Nat.div_mod_unique (a:=s+x) (c:=h) (d:=q+1) hc).mpr ⟨by rw[Nat.mul_add,Nat.mul_one];omega,by omega⟩
   unfold P;rw[eq1,eq2];change q*c^2+r^2+x^2≤(q+1)*c^2+h^2
   have rz:r+(c-r)=c:=Nat.add_sub_of_le hr.le
   have xz:x+(c-x)=c:=Nat.add_sub_of_le hx
   zify at hh rz xz ⊢
   nlinarith only[hh,congrArg (fun y:ℤ=>y*y) hh,congrArg (fun y:ℤ=>y*↑c) hh,congrArg (fun y:ℤ=>y*(↑c-↑x)) rz,congrArg (fun y:ℤ=>y*↑(c-r:ℕ)) xz,Int.natCast_nonneg ((c-r)*(c-x))]
private theorem total {α:Type} (t:Finset α) (f:α→ℕ) (c:ℕ) (hc:0< c) (hf:∀i∈t,f i≤ c):∑i∈t,(f i)^2≤ P c (∑i∈t,f i):=by
 classical
 induction t using Finset.induction_on with
 | empty=>simp [P]
 | @insert a t ha ih=>
  rw[sum_insert ha,sum_insert ha,Nat.add_comm ((f a)^2),Nat.add_comm (f a)]
  exact (Nat.add_le_add_right (ih (fun i hi=>hf i (mem_insert_of_mem hi))) _).trans (push c _ _ hc (hf a (mem_insert_self _ _)))
/-- If every part contains at most 13n/80 vertices, any sum of parts of total
size at most n/2 has a square budget at most 508 n²/6400. No bound on part count. -/
theorem bound {α:Type} [Fintype α] (n:ℕ) (w:α→ℕ) (sz:2*(∑i,w i)≤ n)
 (cap:∀i,80*w i≤13*n):6400*(∑i,(w i)^2)≤508*n^2:=by
 classical
 by_cases hn:n=0
 · subst n;have z:∀i,w i=0:=fun i=>by have b:=cap i;omega
   simp[z]
 let c:=13*n
 let S:=∑i,80*w i
 have pos:0< c:=by dsimp[c];omega
 have sS:S=80*(∑i,w i):=by simp[S,mul_sum]
 have le:S≤40*n:=by omega
 have b:=total (univ:Finset α) (fun i=>80*w i) c pos (fun i _=>cap i)
 have rep:6400*(∑i,(w i)^2)=∑i,(80*w i)^2:=by rw[mul_sum];apply sum_congr rfl;intro i _;ring
 rw[rep];apply b.trans;change (S/c)*c^2+(S%c)^2≤508*n^2
 have hq:S/c<4:=(Nat.div_lt_iff_lt_mul pos).mpr (by dsimp[c];omega)
 have hr:S%c< c:=Nat.mod_lt _ pos
 by_cases low:S/c≤2
 · have H:=(Nat.add_le_add (Nat.mul_le_mul_right (c^2) low) (Nat.pow_le_pow_left hr.le 2));apply H.trans
   dsimp[c];nlinarith only[Nat.zero_le (n^2)]
 · have q3:S/c=3:=by omega
   have H:=Nat.mod_add_div S c;rw[q3]at H
   have r:S%c≤ n:=by dsimp[c]at *;omega
   rw[q3];calc 3*c^2+(S%c)^2≤3*c^2+n^2:=Nat.add_le_add_left (Nat.pow_le_pow_left r 2) _
              _=508*n^2:=by dsimp[c];ring
end FragmentSquare32

/- # A robust sparse half from one fragmented shore
A shore with at least floor(n/2) vertices may have arbitrarily many pieces.
Each spans a triangle-free graph and has order at most 13n/80; arbitrary edges
inside pieces and outside the shore. Inter-piece edges cost only their actual
count. Every exact half within this shore meets the 127/6400 bound plus error.
Finite degree double counting follows the project R6 helper credited to @damred. -/
namespace FragmentHalf32
open Finset SimpleGraph
variable {V:Type} [Fintype V] {I:Type} [Fintype I]
private noncomputable def piece (T:Finset V) (f:V→ I) (i:I):Finset V:=by classical exact T.filter (fun v=>f v=i)
private noncomputable def cross (G:SimpleGraph V) (T:Finset V) (f:V→ I):ℕ:=by
 classical exact ∑v∈T,(T.filter (fun w=>G.Adj v w ∧ f w≠f v)).card
omit [Fintype V] in
private theorem degree (G:SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] (S:Finset V):
 2*(G.induce (S:Set V)).edgeSet.ncard=∑v∈S,(S.filter (G.Adj v)).card:=by
 classical
 set H:=G.induce (S:Set V)
 rw[←H.coe_edgeFinset,Set.ncard_coe_finset,←H.sum_degrees_eq_twice_card_edges,←Finset.sum_coe_sort S]
 refine Fintype.sum_equiv (Equiv.refl _) _ _ (fun v=>?_)
 simp only[Equiv.refl_apply];rw[←SimpleGraph.card_neighborFinset_eq_degree]
 refine Finset.card_bij (fun w _=>(w:V)) ?_ ?_ ?_
 · intro w hw;simp only[SimpleGraph.mem_neighborFinset,H,SimpleGraph.comap_adj,Function.Embedding.coe_subtype] at hw
   exact mem_filter.mpr ⟨by simp,hw⟩
 · intro a _ b _ eq;exact Subtype.ext eq
 · intro w hw;obtain ⟨ws,adj⟩:=mem_filter.mp hw
   refine ⟨⟨w,by simp[ws]⟩,?_,rfl⟩;rw[SimpleGraph.mem_neighborFinset];exact adj
omit [Fintype V] in
private theorem mantel (G:SimpleGraph V) (tri:G.CliqueFree 3) (T:Finset V):4*(G.induce (T:Set V)).edgeSet.ncard≤ T.card^2:=by
 classical
 let H:=G.induce (T:Set V)
 have cl:H.CliqueFree (2+1):=SimpleGraph.CliqueFree.comap ⟨SimpleGraph.Copy.induce G _⟩ tri
 have e:=cl.card_edgeFinset_le
 let n:=Fintype.card (T:Set V)
 have mode:n%2<2:=Nat.mod_lt _ (by decide)
 change H.edgeFinset.card≤(n^2-(n%2)^2)*(2-1)/(2*2)+(n%2).choose 2 at e
 rw[Nat.choose_eq_zero_of_lt mode]at e
 simp only[Nat.reduceSub,mul_one,Nat.reduceMul,add_zero]at e
 change 4*H.edgeSet.ncard≤ T.card^2
 rw[←H.coe_edgeFinset,Set.ncard_coe_finset]
 have nEq:n=T.card:=Fintype.card_coe _
 have k:=Nat.div_mul_le_self (n^2-(n%2)^2) 4;rw[←nEq];omega
omit [Fintype V] in
private theorem split (G:SimpleGraph V) (T:Finset V) (f:V→ I):
 2*(G.induce (T:Set V)).edgeSet.ncard=2*(∑i,(G.induce ((piece T f i):Set V)).edgeSet.ncard)+cross G T f:=by
 classical
 let d (v:V):ℕ:=(T.filter (fun w=>G.Adj v w ∧ f w=f v)).card
 let e (v:V):ℕ:=(T.filter (fun w=>G.Adj v w ∧ f w≠f v)).card
 have part (v:V):(T.filter (G.Adj v)).card=d v+e v:=by
  have p:=(T.filter (G.Adj v)).card_filter_add_card_filter_not (p:=fun w=>f w=f v)
  simpa only[Finset.filter_filter, d,e]using p.symm
 have loc (i:I):2*(G.induce ((piece T f i):Set V)).edgeSet.ncard=∑v∈piece T f i,d v:=by
  rw[degree];apply sum_congr rfl;intro v hv
  have fi:f v=i:=(mem_filter.mp (show v∈T.filter (fun y=>f y=i) from hv)).2
  apply congrArg Finset.card;ext w;simp [piece,and_comm,and_assoc,and_left_comm,fi]
 rw[degree,Finset.mul_sum];simp_rw[part,loc];rw[sum_add_distrib]
 have roll:=Finset.sum_fiberwise_of_maps_to (s:=T) (t:=(univ:Finset I)) (g:=f) (fun i _=>mem_univ (f i)) d
 exact congrArg (fun z=>z+(∑v∈T,e v)) roll.symm
/-- The measured error is the number of ordered crossing edges (twice the ordinary count). -/
theorem bound (G:SimpleGraph V) (tri:G.CliqueFree 3) (T:Finset V) (f:V→ I)
 (sz:2*T.card≤ Fintype.card V) (cap:∀i,80*(piece T f i).card≤13*Fintype.card V):
 6400*(G.induce (T:Set V)).edgeSet.ncard≤127*(Fintype.card V)^2+3200*cross G T f:=by
 classical
 have mass:(∑i,(piece T f i).card)=T.card:=(Finset.card_eq_sum_card_fiberwise (s:=T) (t:=univ) (f:=f) (fun i _=>mem_univ (f i))).symm
 have sq:=FragmentSquare32.bound (Fintype.card V) (fun i=>(piece T f i).card) (by rwa[mass]) cap
 have mt:=Finset.sum_le_sum (s:=(univ:Finset I)) (fun i _=>mantel G tri (piece T f i));rw[←Finset.mul_sum]at mt
 have eq:=split G T f;omega
omit [Fintype V] [Fintype I] in
private theorem cross_mono (G:SimpleGraph V) {S T:Finset V} (st:S⊆T) (f:V→ I):cross G S f≤ cross G T f:=by
 classical
 unfold cross
 exact (Finset.sum_le_sum (s:=S) (fun v _=>Finset.card_le_card (Finset.filter_subset_filter _ st))).trans (Finset.sum_le_sum_of_subset_of_nonneg st (fun _ _ _=>Nat.zero_le _))
/-- Existence of an actual `floor(n/2)` set. It may be any such subset within U. -/
theorem near (G:SimpleGraph V) (tri:G.CliqueFree 3) (U:Finset V) (f:V→ I)
 (big:Fintype.card V/2≤ U.card) (cap:∀i,80*(piece U f i).card≤13*Fintype.card V):
 ∃T:Finset V,T⊆U ∧ T.card=Fintype.card V/2 ∧
 6400*(G.induce (T:Set V)).edgeSet.ncard≤127*(Fintype.card V)^2+3200*cross G U f:=by
 classical
 obtain ⟨T,ts,sz⟩:=Finset.exists_subset_card_eq big
 refine ⟨T,ts,sz,(bound G tri T f (by omega) (fun i=>?_)).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (cross_mono G ts f)) _)⟩
 exact (Nat.mul_le_mul_left 80 (Finset.card_le_card (Finset.filter_subset_filter (fun y=>f y=i) ts))).trans (cap i)
theorem edit (G:SimpleGraph V) (tri:G.CliqueFree 3) (U:Finset V) (f:V→ I)
 (big:Fintype.card V/2≤ U.card) (cap:∀i,80*(piece U f i).card≤13*Fintype.card V)
 (noise:3200*cross G U f≤(Fintype.card V)^2):∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 obtain ⟨T,_,ht,b⟩:=near G tri U f big cap;exact ⟨T,ht,by omega⟩
end FragmentHalf32

/- # Exact three- and four-site induced extension calculus in the Clebsch graph
For four distinct labels and prescribed incidences of a fresh fifth, the
finite bit table is the intersection of all extension profiles having that
induced labelled four-site graph. The public soundness lemmas re-evaluate the
actual Clebsch incidences and produce actual vertices (not opaque oracles).
Background for the three-site case: Chen--Naserasr, JCTB 145 (2020).
-/
namespace TreeClebsch32
private abbrev Site := Fin 16
private def rows : Array Nat := #[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]
private def edge (a b:Site) : Bool := ((rows.getD a.val 0).testBit b.val)
private def pool (a:Site) (r:Bool):Nat := if r then rows.getD a.val 0 else 65535 ^^^ ((rows.getD a.val 0) ||| (1 <<< a.val))
theorem self : ∀ a:Site,edge a a=false := by decide +kernel
theorem symm : ∀ a b:Site,edge a b=edge b a := by decide +kernel
theorem triangle : ∀ a b c:Site, edge a b=true → edge b c=true → edge c a=false := by decide +kernel
theorem poolBound : ∀(a:Site) (r:Bool),pool a r < 2^16 := by decide +kernel
theorem poolHelp : ∀(a j:Site) (r:Bool),(pool a r).testBit j.val = true ↔ j≠a ∧ edge j a=r := by decide +kernel
private def pack (a b c d e f:Bool):Nat := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat
private def shape (a b c d:Site):Nat := pack (edge a b) (edge a c) (edge a d) (edge b c) (edge b d) (edge c d)
private def safe : Array Nat := #[278,26487,23391,22039,21951,20839,17755,5463,15679,13847,7703,0,5161,5431,5407,0,13279,12647,4681,4951,4583,0,4447,0,9021,4919,4895,0,4415,0,278,0,4087,1633,3419,1879,1499,1399,0,0,2877,1847,1823,0,1343,278,0,0,957,887,863,278,383,0,0,0,0,0,0,0,0,0,0,0]
private def allowed (s m:Nat):Bool := (safe.getD s 0).testBit m
private def mask (a b c d:Bool):Nat := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat
private def p3 (a b c:Site) (x y z:Bool):Nat := pool a x &&& pool b y &&& pool c z
private def p4 (a b c d:Site) (x y z w:Bool):Nat := p3 a b c x y z &&& pool d w
private def ok3 (a b c:Site) (x y z:Bool):Bool := !(x && y && edge a b || x && z && edge a c || y && z && edge b c)
private def distinct4 (a b c d:Site):Bool := a != b && a != c && a != d && b != c && b != d && c != d
private theorem triple0 : ∀ (a b c:Site), a≠b → a≠c → b≠c → ∀x y z:Bool, ok3 a b c x y z=true → p3 a b c x y z≠0 := by decide +kernel
private theorem quad0: ∀ (b c d:Site), distinct4 0 b c d=true → ∀ x y z w:Bool, allowed (shape 0 b c d) (mask x y z w)=true → p4 0 b c d x y z w≠0 := by decide +kernel
private def move (a u:Site):Site:=⟨(a.val ^^^ u.val)%16,by omega⟩
private theorem moveSelf:∀a:Site,move a a=0:=by decide +kernel
private theorem twice:∀a u:Site,move a (move a u)=u:=by decide +kernel
private theorem moveEdge:∀a u v:Site,edge (move a u) (move a v)=edge u v:=by decide +kernel
private theorem minj (a:Site):Function.Injective (move a):=by intro u v e;have h:=congrArg (move a) e;simpa only[twice]using h
private theorem moveOut (a t u:Site) (x:Bool) (ok:t≠move a u ∧ edge t (move a u)=x):
 move a t≠u ∧ edge (move a t) u=x:=by
 constructor
 · intro e;apply ok.1;exact (twice a t).symm.trans (congrArg (move a) e)
 · calc edge (move a t) u = edge t (move a u) := by simpa only[twice]using moveEdge a t (move a u)
        _ = x := ok.2
/-- A fresh site with all three requested incidences and nonincidences. -/
theorem extend3 (a b c:Site) (ab:a≠b) (ac:a≠c) (bc:b≠c) (x y z:Bool)
 (hab:x=true → y=true → edge a b=false) (hac:x=true → z=true → edge a c=false) (hbc:y=true → z=true → edge b c=false):
 ∃t:Site,(t≠a ∧ edge t a=x) ∧ (t≠b ∧ edge t b=y) ∧ (t≠c ∧ edge t c=z):=by
 have ok:ok3 a b c x y z=true:=by cases x <;> cases y <;> cases z <;> simp_all [ok3]
 have nz:=triple0 a b c ab ac bc x y z ok
 have le:p3 a b c x y z ≤ pool a x:=Nat.and_le_left.trans Nat.and_le_left
 let t:Site:=⟨(p3 a b c x y z).log2,(Nat.log2_lt nz).mpr (le.trans_lt (poolBound a x))⟩
 have k:(p3 a b c x y z).testBit t.val=true:=Nat.testBit_log2 nz
 simp only[p3,Nat.testBit_and,Bool.and_eq_true] at k
 exact ⟨t,(poolHelp a t x).mp k.1.1,(poolHelp b t y).mp k.1.2,(poolHelp c t z).mp k.2⟩
private theorem fourthRaw (a b c d:Site) (x y z w:Bool) (nz:p4 a b c d x y z w≠0):
 ∃t:Site,(t≠a ∧ edge t a=x) ∧ (t≠b ∧ edge t b=y) ∧ (t≠c ∧ edge t c=z) ∧ (t≠d ∧ edge t d=w):=by
 have le:p4 a b c d x y z w ≤ pool a x:=Nat.and_le_left.trans (Nat.and_le_left.trans Nat.and_le_left)
 let t:Site:=⟨(p4 a b c d x y z w).log2,(Nat.log2_lt nz).mpr (le.trans_lt (poolBound a x))⟩
 have k:(p4 a b c d x y z w).testBit t.val=true:=Nat.testBit_log2 nz
 simp only[p4,p3,Nat.testBit_and,Bool.and_eq_true] at k
 exact ⟨t,(poolHelp a t x).mp k.1.1.1,(poolHelp b t y).mp k.1.1.2,(poolHelp c t z).mp k.1.2,(poolHelp d t w).mp k.2⟩
/-- Fresh site for any universally allowed four-site rooted trace. -/
theorem extend4 (a b c d:Site) (ab:a≠b) (ac:a≠c) (ad:a≠d) (bc:b≠c) (bd:b≠d) (cd:c≠d) (x y z w:Bool)
 (ok:allowed (shape a b c d) (mask x y z w)=true):
 ∃t:Site,(t≠a ∧ edge t a=x) ∧ (t≠b ∧ edge t b=y) ∧ (t≠c ∧ edge t c=z) ∧ (t≠d ∧ edge t d=w):=by
 have ds:distinct4 (move a a) (move a b) (move a c) (move a d)=true:=by
  simp [distinct4,(minj a).ne ab,(minj a).ne ac,(minj a).ne ad,(minj a).ne bc,(minj a).ne bd,(minj a).ne cd]
 have op:allowed (shape (move a a) (move a b) (move a c) (move a d)) (mask x y z w)=true:=by simpa only[shape,moveEdge]using ok
 rw[moveSelf]at ds op
 have nz:=quad0 (move a b) (move a c) (move a d) ds x y z w op
 obtain ⟨t,ta,tb,tc,td⟩:=fourthRaw 0 (move a b) (move a c) (move a d) x y z w nz
 exact ⟨move a t,moveOut a t a x (by simpa only[moveSelf]using ta),moveOut a t b y tb,moveOut a t c z tc,moveOut a t d w td⟩
/-- Every independent-neighbor trace extends over an induced P4. -/
theorem path4 : ∀x y z w:Bool, !(x && y || y && z || z && w)=true → allowed (pack true false false true false true) (mask x y z w)=true:=by decide +kernel
/-- Three distinct sites in this graph have *at most one* common neighbor. -/
private def common (a b c:Site):Nat := pool a true &&& pool b true &&& pool c true
private theorem unico : ∀ a b c:Site,a≠b → a≠c → b≠c → common a b c=0 ∨ common a b c=2^(common a b c).log2:=by decide +kernel
theorem tripleUnique (a b c:Site) (ab:a≠b) (ac:a≠c) (bc:b≠c) (u v:Site)
 (ua:edge u a=true) (ub:edge u b=true) (uc:edge u c=true) (va:edge v a=true) (vb:edge v b=true) (vc:edge v c=true): u=v := by
 have mark (t:Site) (a0:edge t a=true) (b0:edge t b=true) (c0:edge t c=true):(common a b c).testBit t.val=true:=by
  have ne (x:Site) (h:edge t x=true):t≠x:=by intro e;subst x;rw[self]at h;contradiction
  simp only [common,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨(poolHelp a t true).mpr ⟨ne a a0,a0⟩,(poolHelp b t true).mpr ⟨ne b b0,b0⟩⟩,(poolHelp c t true).mpr ⟨ne c c0,c0⟩⟩
 have mu:=mark u ua ub uc;have mv:=mark v va vb vc
 obtain h|h:=unico a b c ab ac bc
 · rw[h]at mu;simp at mu
 · rw[h,Nat.testBit_two_pow]at mu mv; exact Fin.ext ((of_decide_eq_true mu).symm.trans (of_decide_eq_true mv))
end TreeClebsch32

/- # Clebsch homomorphisms from triangle-free elimination orders

`WidthAtMost` uses the ordinary fill-graph definition of the treewidth bound:
each vertex has at most k earlier fill-neighbours, forming a fill-clique.
`Traced` also permits four earlier fill-neighbours whenever their labelled
induced graph and the entering vertex give one of the checked local traces.
There is no bound on graph order, maximum degree, or number of bags.
-/
namespace TreeClebschOrder32
open Finset TreeClebsch32
variable {V:Type}
private noncomputable def bitAdj (G:SimpleGraph V) (u v:V):Bool:=by classical exact decide (G.Adj u v)
@[simp] theorem bit_true (G:SimpleGraph V) (u v:V):bitAdj G u v=true ↔ G.Adj u v:=by classical simp [bitAdj]
@[simp] theorem bit_false (G:SimpleGraph V) (u v:V):bitAdj G u v=false ↔ ¬G.Adj u v:=by classical simp [bitAdj]
theorem bit_symm (G:SimpleGraph V) (u v:V):bitAdj G u v=bitAdj G v u:=by classical simp only[bitAdj];rw[G.adj_comm]
variable [Fintype V]
private noncomputable def prior (r:V≃Fin (Fintype.card V)) (F:SimpleGraph V) (x:V):Finset V:=by
 classical exact univ.filter (fun y=>(r y).val < (r x).val ∧ F.Adj x y)
@[simp] theorem prior_mem (r:V≃Fin (Fintype.card V)) (F:SimpleGraph V) (x y:V):y∈prior r F x ↔ (r y).val < (r x).val ∧ F.Adj x y:=by classical simp[prior]
private def EachClique (r:V≃Fin (Fintype.card V)) (F:SimpleGraph V):Prop:=∀x u v,u∈prior r F x→ v∈prior r F x→ u≠v→ F.Adj u v
private noncomputable def Four (H:SimpleGraph V) (x:V) (B:Finset V):Prop:=by
 classical exact ∃a b c d:V,a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
  B={a,b,c,d} ∧ allowed (pack (bitAdj H a b) (bitAdj H a c) (bitAdj H a d) (bitAdj H b c) (bitAdj H b d) (bitAdj H c d)) (mask (bitAdj H x a) (bitAdj H x b) (bitAdj H x c) (bitAdj H x d))=true
private def WidthAtMost (H:SimpleGraph V) (k:ℕ):Prop:= ∃(r:V≃Fin (Fintype.card V)) (F:SimpleGraph V), H≤ F ∧ EachClique r F ∧ ∀x,(prior r F x).card≤ k
private def Traced (H:SimpleGraph V):Prop:=∃(r:V≃Fin (Fintype.card V)) (F:SimpleGraph V), H≤ F ∧ EachClique r F ∧ ∀x,(prior r F x).card≤3 ∨ Four H x (prior r F x)
private def Maps (H:SimpleGraph V):Prop:=∃f:V→ Site,∀u v,H.Adj u v→ edge (f u) (f v)=true
theorem width3 (H:SimpleGraph V) (h:WidthAtMost H 3):Traced H:=by
 obtain ⟨r,F,k,c,b⟩:=h;exact ⟨r,F,k,c,fun x=>Or.inl (b x)⟩
/-- Complete three-site induced extension, also for sets smaller than three. -/
theorem small (A J:Finset Site) (sz:A.card≤3) (ind:∀a∈J,∀b∈J,edge a b=false):
 ∃t:Site,∀a∈A,t≠a ∧ edge t a=decide (a∈J):=by
 classical
 obtain ⟨S,sub,ss⟩:=Finset.exists_superset_card_eq (s:=A) sz (show 3≤ Fintype.card Site by decide)
 obtain ⟨a,b,c,ab,ac,bc,e⟩:=Finset.card_eq_three.mp ss
 obtain ⟨t,ta,tb,tc⟩:=extend3 a b c ab ac bc (decide (a∈J)) (decide (b∈J)) (decide (c∈J))
  (fun h k=>ind a (of_decide_eq_true h) b (of_decide_eq_true k))
  (fun h k=>ind a (of_decide_eq_true h) c (of_decide_eq_true k))
  (fun h k=>ind b (of_decide_eq_true h) c (of_decide_eq_true k))
 refine ⟨t,fun y hy=>?_⟩;have q:=sub hy;rw[e]at q;simp only[mem_insert,mem_singleton]at q
 rcases q with rfl|rfl|rfl
 · exact ta
 · exact tb
 · exact tc
omit [Fintype V] in
private theorem newLabel (H:SimpleGraph V) (tri:H.CliqueFree 3) (x:V) (B:Finset V) (c:V→ Site)
 (old:∀u∈B,∀v∈B,u≠v→ c u≠c v ∧ edge (c u) (c v)=bitAdj H u v)
 (ok:B.card≤3 ∨ Four H x B):∃t:Site,∀y∈B,t≠c y ∧ edge t (c y)=bitAdj H x y:=by
 classical
 rcases ok with sz|fo
 · let A:=B.image c
   let J:Finset Site:=(B.filter (fun y=>H.Adj x y)).image c
   have inj {u v:V}(hu:u∈B) (hv:v∈B) (eq:c u=c v): u=v:=by
    by_contra ne;exact (old u hu v hv ne).1 eq
   have mem (y:V) (hy:y∈B):c y∈J ↔ H.Adj x y:=by
    constructor
    · intro h;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp h;obtain ⟨vb,adj⟩:=Finset.mem_filter.mp hv
      simpa only[inj vb hy eq]using adj
    · intro hh;exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hh⟩,rfl⟩
   have ind:∀a∈J,∀b∈J,edge a b=false:=by
    intro a ha b hb;obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp ha;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hb
    obtain ⟨ub,xu⟩:=Finset.mem_filter.mp hu;obtain ⟨vb,xv⟩:=Finset.mem_filter.mp hv
    by_cases q:u=v
    · subst v;exact self _
    rw[(old u ub v vb q).2,bit_false];intro uv
    exact tri {x,u,v} (SimpleGraph.is3Clique_triple_iff.mpr ⟨xu,xv,uv⟩)
   obtain ⟨t,ht⟩:=small A J (Finset.card_image_le.trans sz) ind
   refine ⟨t,fun y hy=>?_⟩;have v:=ht (c y) (Finset.mem_image_of_mem c hy)
   exact ⟨v.1,v.2.trans (by simp only[bitAdj,mem y hy])⟩
 · obtain ⟨a,b,z,d,ab,az,ad,bz,bd,zd,eq,pass⟩:=fo
   have ha:a∈B:=by simp[eq]
   have hb:b∈B:=by simp[eq]
   have hz:z∈B:=by simp[eq]
   have hd:d∈B:=by simp[eq]
   have q:allowed (shape (c a) (c b) (c z) (c d)) (mask (bitAdj H x a) (bitAdj H x b) (bitAdj H x z) (bitAdj H x d))=true:=by
    simpa only[shape,(old a ha b hb ab).2,(old a ha z hz az).2,(old a ha d hd ad).2,(old b hb z hz bz).2,(old b hb d hd bd).2,(old z hz d hd zd).2] using pass
   obtain ⟨t,ta,tb,tz,td⟩:=extend4 (c a) (c b) (c z) (c d) (old a ha b hb ab).1 (old a ha z hz az).1 (old a ha d hd ad).1 (old b hb z hz bz).1 (old b hb d hd bd).1 (old z hz d hd zd).1 (bitAdj H x a) (bitAdj H x b) (bitAdj H x z) (bitAdj H x d) q
   refine ⟨t,fun y hy=>?_⟩;rw[eq]at hy;simp only[mem_insert,mem_singleton]at hy
   rcases hy with rfl|rfl|rfl|rfl
   · exact ta
   · exact tb
   · exact tz
   · exact td
/-- The order induction preserves induced color relations on all earlier fill edges;
ordinary edges need not exhaust the fill, the order need not be connected. -/
theorem recolour (H:SimpleGraph V) (tri:H.CliqueFree 3) (ok:Traced H): Maps H:=by
 classical
 obtain ⟨r,F,sub,cl,loc⟩:=ok
 let co (k:ℕ) (c:V→ Site):Prop:=∀u v,(r u).val< k→(r v).val< k→ F.Adj u v→ c u≠c v ∧ edge (c u) (c v)=bitAdj H u v
 have all(k:ℕ): ∃c:V→ Site,co k c:=by
  induction k with
  | zero=>exact ⟨fun _=>0,fun _ _ h=>by omega⟩
  | succ k ih=>
   obtain ⟨c,old⟩:=ih
   by_cases hk:k< Fintype.card V
   · let x:V:=r.symm ⟨k,hk⟩
     have rx:(r x).val=k:=by simp[x]
     let B:=prior r F x
     have rank(y:V) (hy:y∈B):(r y).val< k:=by have z:=(prior_mem r F x y).mp hy;omega
     have inc:∀u∈B,∀v∈B,u≠v→ c u≠c v ∧ edge (c u) (c v)=bitAdj H u v:=by
      intro u hu v hv n;exact old u v (rank u hu) (rank v hv) (cl x u v hu hv n)
     obtain ⟨z,fresh⟩:=newLabel H tri x B c inc (loc x)
     let c':V→ Site:=fun y=>if y=x then z else c y
     have lt (y:V) (ly:(r y).val< k+1) (ne:y≠x):(r y).val< k:=by
      have n:(r y).val≠k:=by intro e;apply ne;apply r.injective;apply Fin.ext;omega
      omega
     refine ⟨c',?_⟩;intro u v pu pv uv
     by_cases ux:u=x
     · subst u;have vx:v≠x:=uv.ne.symm;have bb:v∈B:=(prior_mem r F x v).mpr ⟨by rw[rx];exact lt v pv vx,uv⟩
       simpa only[c',if_pos rfl,if_neg vx]using fresh v bb
     by_cases vx:v=x
     · subst v;have bb:u∈B:=(prior_mem r F x u).mpr ⟨by rw[rx];exact lt u pu ux,uv.symm⟩
       obtain ⟨ne,e⟩:=fresh u bb
       refine ⟨by simpa only[c',if_neg ux,if_pos rfl]using ne.symm,?_⟩
       simp only[c',if_neg ux,if_pos rfl];rw[TreeClebsch32.symm,e,bit_symm]
     simpa only[c',if_neg ux,if_neg vx]using old u v (lt u pu ux) (lt v pv vx) uv
   · exact ⟨c,fun u v _ _ uv=>old u v (lt_of_lt_of_le (r u).isLt (by omega)) (lt_of_lt_of_le (r v).isLt (by omega)) uv⟩
 obtain ⟨c,ok⟩:=all (Fintype.card V)
 exact ⟨c,fun u v h=>(ok u v (r u).isLt (r v).isLt (sub h)).2.trans ((bit_true H u v).mpr h)⟩
end TreeClebschOrder32

/- # The two complementary induced matchings within Clebsch
The first and last eight sites each induce four disjoint edges. If no pair of
fibres in these eight matched pairs exceeds 13n/80, an actual floor-half costs
at most 127 n²/6400, not just 1/50. Unlike a uniform blowup hypothesis this
allows any distribution within each paired fibre. -/
namespace TreeClebschFragment32
open Finset TreeClebsch32 TreeClebschOrder32
variable {V:Type} [Fintype V]
private def side (u:Site):Bool:=decide (u.val<8)
private def component (u:Site):Fin 4:=⟨min (u.val%8) (7-u.val%8),by omega⟩
private theorem same:∀x y:Site,edge x y=true → side x=side y → component x=component y:=by decide +kernel
private noncomputable def shore (f:V→ Site) (s:Bool):Finset V:=by classical exact univ.filter (fun v=>side (f v)=s)
theorem large (f:V→ Site):∃b:Bool,Fintype.card V/2≤(shore f b).card:=by
 classical
 by_cases h:Fintype.card V/2≤(shore f true).card
 · exact ⟨true,h⟩
 · refine ⟨false,?_⟩
   have all:=Finset.card_filter_add_card_filter_not (s:=(univ:Finset V)) (fun v=>side (f v)=true)
   change (shore f true).card+_=_ at all
   have eq:(univ.filter (fun v=>¬side (f v)=true))=shore f false:=by ext v;simp [shore]
   rw[eq,card_univ]at all;omega
private theorem exactCross (G:SimpleGraph V) (f:V→ Site) (hom:∀u v,G.Adj u v→ edge (f u) (f v)=true) (s:Bool):
 FragmentHalf32.cross G (shore f s) (component ∘ f)=0:=by
 classical
 unfold FragmentHalf32.cross;apply sum_eq_zero;intro v hv
 apply card_eq_zero.mpr;ext w;simp only[mem_filter,notMem_empty,iff_false];rintro ⟨hw,hh⟩
 have a:side (f v)=s:=(mem_filter.mp (show v∈univ.filter (fun z=>side (f z)=s) from hv)).2
 have b:side (f w)=s:=(mem_filter.mp (show w∈univ.filter (fun z=>side (f z)=s) from hw)).2
 exact hh.2 (same _ _ (hom _ _ hh.1) (a.trans b.symm)).symm
/-- A certificate for any (potentially noisy) large shore; arbitrary pieces. -/
private def Frag (G:SimpleGraph V):Prop:=∃(k:ℕ)(U:Finset V)(f:V→ Fin k),Fintype.card V/2≤ U.card ∧
 (∀i,80*(FragmentHalf32.piece U f i).card≤13*Fintype.card V) ∧ 3200*FragmentHalf32.cross G U f≤(Fintype.card V)^2
theorem pairedFragment (G:SimpleGraph V) (f:V→ Site) (hom:∀u v,G.Adj u v→ edge (f u) (f v)=true)
 (small:∀s i,80*(FragmentHalf32.piece (shore f s) (component ∘ f) i).card≤13*Fintype.card V):Frag G:=by
 obtain ⟨s,big⟩:=large f;exact ⟨4,shore f s,component ∘ f,big,small s,by rw[exactCross G f hom s];omega⟩
theorem improved (G:SimpleGraph V) (tri:G.CliqueFree 3) (f:V→ Site) (hom:∀u v,G.Adj u v→ edge (f u) (f v)=true)
 (small:∀s i,80*(FragmentHalf32.piece (shore f s) (component ∘ f) i).card≤13*Fintype.card V):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 6400*(G.induce (T:Set V)).edgeSet.ncard≤127*(Fintype.card V)^2:=by
 obtain ⟨s,big⟩:=large f
 obtain ⟨T,_,sz,e⟩:=FragmentHalf32.near G tri (shore f s) (component ∘ f) big (small s)
 rw[exactCross G f hom s]at e;exact ⟨T,sz,by simpa only[mul_zero,add_zero]using e⟩
private def Admits (G:SimpleGraph V):Prop:=∃(W:Type)(fw:Fintype W)(H:SimpleGraph W),H.CliqueFree 3 ∧ @Traced W fw H ∧ Nonempty (G →g H)
omit [Fintype V] in
theorem map (G:SimpleGraph V) (ad:Admits G):Maps G:=by
 obtain ⟨W,fw,H,tri,tr,⟨f⟩⟩:=ad
 obtain ⟨c,ok⟩:=recolour H tri tr
 exact ⟨fun v=>c (f v),fun _ _ h=>ok _ _ (f.map_adj h)⟩
end TreeClebschFragment32

/- # Sharpness of the local four-site extension catalogue
Of the 388 labelled triangle-free graphs on four old sites and one new site,
321 new-site traces extend for every induced labelled copy of their four-site
graph in Clebsch. For each of the other 67 this file gives an explicit copy
with no suitable fresh vertex. This is a sharp statement of *local* guaranteed
extension; a global graph may still admit a different choice of colours.
-/
namespace TreeClebschSharp32
open TreeClebsch32
/-- The six bits of s are ordered 01,02,03,12,13,23. The four bits of m
are the entering site's desired contacts. Exactly triangle-freeness of this five-set. -/
private def possible (s m:Nat):Bool:=!((s.testBit 0 && s.testBit 1 && s.testBit 3) || (s.testBit 0 && s.testBit 2 && s.testBit 4) || (s.testBit 1 && s.testBit 2 && s.testBit 5) || (s.testBit 3 && s.testBit 4 && s.testBit 5) || (s.testBit 0 && m.testBit 0 && m.testBit 1) || (s.testBit 1 && m.testBit 0 && m.testBit 2) || (s.testBit 2 && m.testBit 0 && m.testBit 3) || (s.testBit 3 && m.testBit 1 && m.testBit 2) || (s.testBit 4 && m.testBit 1 && m.testBit 3) || (s.testBit 5 && m.testBit 2 && m.testBit 3))
private def raw:Array Nat:=#[1227924495452946188224636534117892635785132315297930281761,11930898681213883380721609275866873405699522560,830767497365572420564879412675215360000,34781165416880930183340043010048,8618318831237102514995200,3773678280033376163174707351594779803648,65318882686496195181558118820587050900157104128,1313621055659212837328163186602718638595066664547516416,197631799177981876610942016530939904,30978211543528148307376961748992,58391155773012816857088145752064,0,149661998989445865420467228512256,0,0,0,1808933840728142905344,672077924626601751750850795381194752,130647239986022356844018242359296,0,1018343549109796864,0,0,0,59253079992495865687060403450426696521400848384,222787655840629513593674206687188392808801217019904,0,0,0,0,90652529232026983070342694778315868866483326945,0,90228672954368,123516705359738541127849872551936,701284594455860156578400196720852992,0,3874969177040000909312,0,0,0,2851194050958644547378666144301347901440,0,5406406245639870307506095762875933343612928,0,0,5283681283245040599375496045426586423175,0,0,14662947929310248401244160,0,0,1056307892173550298580913542146297015,74914715189879340698192314368,0,0,0,0,0,0,0,0,0,0,0]
private def seed (s:Fin 64) (m:Fin 16) (i:Fin 3):Site:=⟨(((raw.getD s.val 0) >>> (12*m.val)) >>> (4*i.val))%16,by omega⟩
private def obstruction (s:Fin 64) (m:Fin 16):Prop:=
 let b:=seed s m 0; let c:=seed s m 1; let d:=seed s m 2
 (0:Site)≠b ∧ (0:Site)≠c ∧ (0:Site)≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ shape 0 b c d=s.val ∧
 ∀z:Site,z≠0→ z≠b→ z≠c→ z≠d→ mask (edge z 0) (edge z b) (edge z c) (edge z d)≠m.val
private instance (s:Fin 64) (m:Fin 16):Decidable (obstruction s m):=by unfold obstruction;infer_instance
theorem obstructionAt:∀(s:Fin 64) (m:Fin 16), possible s.val m.val=true → allowed s.val m.val=false → obstruction s m:=by decide +kernel
private def count (p:Nat→ Nat→ Bool): Nat:=((List.range 64).map (fun s=>(List.range 16).countP (fun m=>p s m))).sum
theorem counts:count possible=388 ∧ count allowed=321:=by decide +kernel
end TreeClebschSharp32

/- # The entire induced P4 attachment case, no entering mask restriction. -/
namespace TreeClebschPath32
open Finset SimpleGraph TreeClebsch32 TreeClebschOrder32
variable {V:Type} [DecidableEq V]
theorem trace (H:SimpleGraph V) (tri:H.CliqueFree 3) (x a b c d:V)
 (ab:a≠b) (ac:a≠c) (ad:a≠d) (bc:b≠c) (bd:b≠d) (cd:c≠d)
 (h01:H.Adj a b) (h12:H.Adj b c) (h23:H.Adj c d) (h02:¬H.Adj a c) (h03:¬H.Adj a d) (h13:¬H.Adj b d):Four H x {a,b,c,d}:=by
 classical
 refine ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,(by ext y; simp),?_⟩
 rw[(bit_true H a b).mpr h01,(bit_false H a c).mpr h02,(bit_false H a d).mpr h03,(bit_true H b c).mpr h12,(bit_false H b d).mpr h13,(bit_true H c d).mpr h23]
 apply path4
 have tri0 (u v:V) (uv:H.Adj u v):¬(H.Adj x u ∧ H.Adj x v):=fun h=>tri {x,u,v} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h.1,h.2,uv⟩)
 have p:=tri0 a b h01;have q:=tri0 b c h12;have r:=tri0 c d h23
 by_cases aa:H.Adj x a <;> by_cases bb:H.Adj x b <;> by_cases cc:H.Adj x c <;> by_cases dd:H.Adj x d <;> simp_all [bitAdj]
end TreeClebschPath32

/- # A genuine width-four positive example, containing a K5 subdivision
Start from a pentagon and subdivide the five omitted pairs once. Its displayed
elimination order uses an induced P4 at the fifth branch site. Arbitrarily
large degree of an input graph mapping to this example is allowed. No general
minor-monotonicity axiom: four internally disjoint short paths from a largest-
rank branch vertex force four distinct earlier fill neighbors in *any* order. -/
namespace TreeClebschPositive32
open Finset TreeClebschOrder32
private abbrev V:=Fin 10
private abbrev B:=Fin 5
private def ea (x y:V):Bool:=((#[114,389,554,212,777,5,9,10,18,20]:Array Nat).getD x.val 0).testBit y.val
private def fa (x y:V):Bool:=((#[126,413,571,215,783,5,9,10,18,20]:Array Nat).getD x.val 0).testBit y.val
private theorem sy:∀a b:V,ea a b=true → ea b a=true:=by decide +kernel
private theorem fy:∀a b:V,fa a b=true → fa b a=true:=by decide +kernel
private theorem ol:∀a:V,ea a a=false:=by decide +kernel
private theorem fl:∀a:V,fa a a=false:=by decide +kernel
private def O:SimpleGraph V where
 Adj a b:=ea a b=true
 symm:=⟨fun a b h=>sy a b h⟩
 loopless:=⟨fun a h=>by have k:=ol a;rw[h]at k;contradiction⟩
private instance : DecidableRel O.Adj := fun a b => (inferInstance : Decidable (ea a b=true))
private def F:SimpleGraph V where
 Adj a b:=fa a b=true
 symm:=⟨fun a b h=>fy a b h⟩
 loopless:=⟨fun a h=>by have k:=fl a;rw[h]at k;contradiction⟩
private theorem triangles:∀a b c:V,ea a b=true → ea a c=true → ea b c=false:=by decide +kernel
theorem triangleFree : O.CliqueFree 3:=by
 intro s hs;obtain ⟨a,b,c,ab,ac,bc,_⟩:=SimpleGraph.is3Clique_iff.mp hs
 have no:=triangles a b c ab ac;change ea b c=true at bc;rw[bc]at no;contradiction
private def pre (x:V):Finset V:=univ.filter (fun y=>y.val< x.val ∧ fa x y=true)
private theorem sup:∀a b:V,ea a b=true → fa a b=true:=by decide +kernel
private theorem cc:∀x a b:V,a∈pre x→ b∈pre x→ a≠b→ fa a b=true:=by decide +kernel
private theorem size:∀x:V,x≠4 → (pre x).card≤3:=by decide +kernel
private noncomputable def rank:V≃Fin (Fintype.card V):=finCongr (Fintype.card_fin 10).symm
private theorem pEq (x:V):prior rank F x=pre x:=by
 classical
 ext y;rw[prior_mem];simp only[pre,mem_filter,mem_univ,true_and];rfl
theorem traced:Traced O:=by
 refine ⟨rank,F,fun {a b} h=>sup a b h,?_,?_⟩
 · intro x a b ha hb ne;rw[pEq]at ha hb;exact cc x a b ha hb ne
 · intro x;rw[pEq];by_cases eq:x=4
   · subst x;right;rw[show pre 4={0,1,2,3} by decide +kernel]
     exact TreeClebschPath32.trace O triangleFree 4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   · exact Or.inl (size x eq)
theorem width4:WidthAtMost O 4:=by
 refine ⟨rank,F,fun {a b} h=>sup a b h,?_,?_⟩
 · intro x a b ha hb ne;rw[pEq]at ha hb;exact cc x a b ha hb ne
 · intro x;rw[pEq];exact (show ∀z:V,(pre z).card≤4 by decide +kernel) x
private def br (i:B):V:=⟨i.val,by omega⟩
private def mid (i j:B):V:=⟨((#[0,1,5,6,4,0,1,2,7,8,5,1,2,3,9,6,7,2,3,4,0,8,9,3,4]:Array Nat).getD (5*i.val+j.val) 0)%10,by omega⟩
private theorem path1:∀i j:B,i≠j → O.Adj (br i) (mid i j):=by decide +kernel
private theorem path2:∀i j:B,i≠j → mid i j≠br j → O.Adj (mid i j) (br j):=by decide +kernel
private theorem disjoint:∀i j k:B,i≠j → i≠k → j≠k → ∀b c:Bool,(if b then mid i j else br j)≠(if c then mid i k else br k):=by decide +kernel
/-- The K5 subdivision cannot have width three in any relabelling or fill. -/
theorem notWidth3:¬WidthAtMost O 3:=by
 classical
 rintro ⟨r,H,sub,cl,bd⟩
 obtain ⟨i,_,top⟩:=Finset.exists_max_image (univ:Finset B) (fun j=>(r (br j)).val) univ_nonempty
 let X:=univ.erase i
 let t (j:B):Bool:=decide ((r (mid i j)).val < (r (br i)).val)
 let v (j:B):V:=if t j then mid i j else br j
 have subp:X.image v ⊆ prior r H (br i):=by
  intro u hu;obtain ⟨j,hj,rfl⟩:=mem_image.mp hu
  have ne:j≠i:=(mem_erase.mp hj).1
  have ji:(r (br j)).val < (r (br i)).val:=by
   refine lt_of_le_of_ne (top j (mem_univ _)) ?_
   intro h;have e:=r.injective (Fin.ext h);apply ne;exact Fin.ext (congrArg (fun z:V=>z.val) e)
  have ax:=sub (path1 i j ne.symm)
  by_cases z:(r (mid i j)).val < (r (br i)).val
  · have pos:t j=true:=decide_eq_true z;have eq:v j=mid i j:=if_pos pos
    rw[eq];exact (prior_mem r H _ _).mpr ⟨z,ax⟩
  · have neg:t j≠true:=fun k=>z (of_decide_eq_true k);have eq:v j=br j:=if_neg neg
    rw[eq];apply (prior_mem r H _ _).mpr;refine ⟨ji,?_⟩
    have long:mid i j≠br j:=by intro he;rw[he]at z;exact z ji
    have lx:(r (br i)).val < (r (mid i j)).val:=by
     refine lt_of_le_of_ne (Nat.le_of_not_gt z) ?_
     intro e;exact ax.ne (r.injective (Fin.ext e))
    have pu:br i∈prior r H (mid i j):=(prior_mem r H _ _).mpr ⟨lx,ax.symm⟩
    have pv:br j∈prior r H (mid i j):=(prior_mem r H _ _).mpr ⟨ji.trans lx,sub (path2 i j ne.symm long)⟩
    exact cl _ _ _ pu pv (fun h=>ne (Fin.ext (congrArg (fun z:V=>z.val) h.symm)))
 have cinj:Set.InjOn v (X:Set B):=by
  intro j hj k hk eq;by_contra ne
  exact disjoint i j k (mem_erase.mp hj).1.symm (mem_erase.mp hk).1.symm ne (t j) (t k) eq
 have card:(X.image v).card=4:=by
  rw[Finset.card_image_of_injOn cinj];simp [X,card_erase_of_mem]
 have HH:=Finset.card_le_card subp;have h3:=bd (br i);omega
end TreeClebschPositive32

/- # Sharp treewidth cutoff for universal Clebsch homomorphisms
Start with the complete bipartite graph K_{3,2}; add internally disjoint paths
of length three between the four same-part pairs. The resulting 13-vertex graph
is triangle-free, has maximum degree four, and has treewidth exactly four.
It cannot map into Clebsch because three distinct sites there have at most one
common neighbour. It is not a sparse-half counterexample: an explicit map into
the fourth Andrasfai graph is provided.
-/
namespace TreeClebschObstruction32
open Finset TreeClebsch32 TreeClebschOrder32
private abbrev V:=Fin 13
private def e (a b:V):Bool:=((#[184,600,1304,2055,4103,65,34,257,132,1026,516,4104,2064]:Array Nat).getD a.val 0).testBit b.val
private def fill (a b:V):Bool:=((#[190,637,1947,2071,6159,67,34,261,132,1030,516,4120,2064]:Array Nat).getD a.val 0).testBit b.val
private theorem sy:∀a b:V,e a b=true→ e b a=true:=by decide +kernel
private theorem noLoop:∀a:V,e a a=false:=by decide +kernel
private theorem fy:∀a b:V,fill a b=true→ fill b a=true:=by decide +kernel
private theorem fl:∀a:V,fill a a=false:=by decide +kernel
private def O:SimpleGraph V where
 Adj a b:=e a b=true
 symm:=⟨fun a b h=>sy a b h⟩
 loopless:=⟨fun a h=>by have k:=noLoop a;rw[h]at k;contradiction⟩
private instance adjDec : DecidableRel O.Adj := fun a b => (inferInstance : Decidable (e a b=true))
private def F:SimpleGraph V where
 Adj a b:=fill a b=true
 symm:=⟨fun a b h=>fy a b h⟩
 loopless:=⟨fun a h=>by have k:=fl a;rw[h]at k;contradiction⟩
private theorem triangles:∀a b c:V,e a b=true → e a c=true → e b c=false:=by decide +kernel
theorem triangleFree : O.CliqueFree 3:=by
 intro s hs;obtain ⟨a,b,c,ab,ac,bc,_⟩:=SimpleGraph.is3Clique_iff.mp hs
 have no:=triangles a b c ab ac;change e b c=true at bc;rw[bc]at no;contradiction
private def pre (x:V):Finset V:=univ.filter (fun y=>y.val< x.val ∧ fill x y=true)
private theorem sup:∀a b:V,e a b=true → fill a b=true:=by decide +kernel
private theorem cc:∀x a b:V,a∈pre x→ b∈pre x→ a≠b→ fill a b=true:=by decide +kernel
private theorem size:∀x:V,(pre x).card≤4:=by decide +kernel
private noncomputable def rank:V≃Fin (Fintype.card V):=finCongr (Fintype.card_fin 13).symm
private theorem pEq (x:V):prior rank F x=pre x:=by
 classical
 ext y;rw[prior_mem];simp only[pre,mem_filter,mem_univ,true_and];rfl
theorem width4:WidthAtMost O 4:=by
 refine ⟨rank,F,fun {a b} h=>sup a b h,?_,?_⟩
 · intro x a b ha hb ne;rw[pEq]at ha hb;exact cc x a b ha hb ne
 · intro x;rw[pEq];exact size x
private theorem odd (a u v b:Site) (h:edge a u=true) (i:edge u v=true) (j:edge v b=true):a≠b:=by
 intro eq;subst b;have k:=TreeClebsch32.triangle a u v h i;rw[j]at k;contradiction
theorem notMaps:¬ Maps O:=by
 rintro ⟨f,h⟩
 have ne01:f 0≠f 1:=odd _ _ _ _ (h 0 5 (by decide)) (h 5 6 (by decide)) (h 6 1 (by decide))
 have ne02:f 0≠f 2:=odd _ _ _ _ (h 0 7 (by decide)) (h 7 8 (by decide)) (h 8 2 (by decide))
 have ne12:f 1≠f 2:=odd _ _ _ _ (h 1 9 (by decide)) (h 9 10 (by decide)) (h 10 2 (by decide))
 have ne34:f 3≠f 4:=odd _ _ _ _ (h 3 11 (by decide)) (h 11 12 (by decide)) (h 12 4 (by decide))
 exact ne34 (tripleUnique (f 0) (f 1) (f 2) ne01 ne02 ne12 (f 3) (f 4)
   (h 3 0 (by decide)) (h 3 1 (by decide)) (h 3 2 (by decide))
   (h 4 0 (by decide)) (h 4 1 (by decide)) (h 4 2 (by decide)))
theorem notWidth3:¬WidthAtMost O 3:=fun z=>notMaps (recolour O triangleFree (width3 O z))
private def A4Edge (a b:Fin 11):Bool:=((#[1920,1856,1696,1360,680,340,170,85,43,23,15]:Array Nat).getD a.val 0).testBit b.val
private def toA4 (i:V):Fin 11:=⟨((#[0,1,2,9,10,7,6,8,5,6,5,4,3]:Array Nat).getD i.val 0)%11,by omega⟩
theorem andrasMap:∀ i j:V,e i j=true → A4Edge (toA4 i) (toA4 j)=true:=by decide +kernel
end TreeClebschObstruction32

/- # Clebsch trace and fragmented-shore reductions for Erdős problem 128. -/
open Finset TreeClebschOrder32 TreeClebschFragment32
private def Sparse {V:Type} [Fintype V] (G:SimpleGraph V):Prop:=∃S:Set V,
 2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2
private theorem byShore {V:Type} [Fintype V] (G:SimpleGraph V) (tri:G.CliqueFree 3) (cert:Frag G):Sparse G:=by
 classical
 obtain ⟨k,U,f,sz,cap,no⟩:=cert
 obtain ⟨T,ht,b⟩:=FragmentHalf32.edit G tri U f sz cap no
 exact ⟨(T:Set V),by rw[Set.ncard_coe_finset,ht];omega,b⟩
/-- Residual specific to the 16-site Clebsch host. At least one of its eight
matched two-fibre blocks is heavy, and no small-piece shore meets the edit bound. -/
def H1 : Prop := ∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3→
 ∀f:V→ TreeClebsch32.Site,(∀u v,G.Adj u v → TreeClebsch32.edge (f u) (f v)=true)→
 (∃(s:Bool)(i:Fin 4),13*Fintype.card V<80*(FragmentHalf32.piece (shore f s) (component ∘ f) i).card) → ¬Frag G → Sparse G
/-- Global residual: no traced finite target (all three-old-site extensions and
321 four-old-site traces admitted), and no qualifying edited small-piece shore. -/
def H2 : Prop := ∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3 → ¬Admits G → ¬Frag G → Sparse G
theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 :=by
 intro core outside V inst G bad tri
 classical
 suffices s:Sparse G by obtain ⟨T,b,e⟩:=s;exact (not_lt_of_ge e) (bad T b)
 by_cases cert:Frag G
 · exact byShore G tri cert
 by_cases ad:Admits G
 · obtain ⟨f,hom⟩:=TreeClebschFragment32.map G ad
   refine core V G tri f hom ?_ cert
   by_contra! capped
   exact cert (TreeClebschFragment32.pairedFragment G f hom capped)
 · exact outside V G tri ad cert

end OMA.R_Erdos128_erdos_128_R35
