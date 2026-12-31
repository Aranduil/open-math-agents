import OMAReductions.R_e_misr_ptas_R1_H1_R1
/- 
Adapted from Sándor Kisfaludi-Bak, RectangleIndependentSet (5efe457),
Lax-610153, formalized by GPT-6.3 Astra and GPT-6.2 Sol, Apache-2.0.
Includes weighted independent set definitions from Édouard Bonnet, Lax-263307.
Changes: dependency pruning, namespace disambiguation, compatibility with
the full Mathlib import and specialization to the OMA rectangle problem.
-/

namespace RWt.WeightedIndependentSet
def weight {n:ℕ} (w:Fin n→ℚ) (I:Finset (Fin n)):ℚ :=
 ∑ v∈I,w v
end RWt.WeightedIndependentSet
namespace RX.Ranking
structure AxisInterval (α:Type*) where
 lo:α
 hi:α
structure Box (α:Type*) where
 x:AxisInterval α
 y:AxisInterval α
def separatedBy {α:Type*} (before:α→α→ Prop) (A B:Box α):Prop :=
 before A.x.hi B.x.lo∨before B.x.hi A.x.lo ∨
 before A.y.hi B.y.lo∨before B.y.hi A.y.lo
end RX.Ranking
namespace RX.Definitions
open RX.Ranking
abbrev Family (n:ℕ):=Finset (Fin n)
abbrev Point:=ℝ×ℝ
abbrev Region:=Set Point
def proper {α:Type} [LT α] (B:Box α):Prop :=
 B.x.lo< B.x.hi∧B.y.lo< B.y.hi
def closed (B:Box ℕ):Region :=
 Set.Icc (B.x.lo:ℝ) B.x.hi ×ˢ Set.Icc (B.y.lo:ℝ) B.y.hi
variable {n:ℕ}
def graph (B:Fin n→ Box ℕ):SimpleGraph (Fin n) where
 Adj i j:=i≠ j∧¬ separatedBy (·<·) (B i) (B j)
 symm:=⟨by
   intro i j h
   refine ⟨h.1.symm,fun h'=>h.2 ?_⟩
   rcases h' with h' | h' | h' | h'
   · exact Or.inr (Or.inl h')
   · exact Or.inl h'
   · exact Or.inr (Or.inr (Or.inr h'))
   · exact Or.inr (Or.inr (Or.inl h'))⟩
 loopless:=⟨fun _ h=>h.1 rfl⟩
end RX.Definitions
namespace RX.Spines
open RX.Definitions RX.Ranking
structure Segment where
 vertical:Bool
 lo:ℝ
 hi:ℝ
 level:ℝ
 length_pos:lo< hi
def turn (s:Segment):Segment:={ s with vertical:= !s.vertical }
def trace (a b c:ℝ):Region:=Set.Icc a b ×ˢ {c}
def points (s:Segment):Region :=
 if s.vertical then {s.level} ×ˢ Set.Icc s.lo s.hi else trace s.lo s.hi s.level
def heights (s:Segment):Set ℝ :=
 if s.vertical then {s.lo,s.hi} else {s.level}
def openBox (B:Box ℝ):Region :=
 Set.Ioo B.x.lo B.x.hi ×ˢ Set.Ioo B.y.lo B.y.hi
variable {ι:Type}
structure Free (S:ι→ Segment) (A:Finset ι) (B:Box ℝ):Prop where
 inside:∀ i∈A,points (S i)⊆ openBox B
 separate:(A:Set ι).PairwiseDisjoint fun i=>points (S i)
 distinctY:(A:Set ι).PairwiseDisjoint fun i=>heights (S i)
 distinctX:(A:Set ι).PairwiseDisjoint fun i=>heights (turn (S i))
end RX.Spines
namespace RX.Regions
open RX.Ranking RX.Definitions
def boxSet (A:Box ℝ):Region :=
 Set.Icc A.x.lo A.x.hi ×ˢ Set.Icc A.y.lo A.y.hi
def IsRegion (P:Region):Prop :=
 ∃ (k:ℕ) (A:Fin k→ Box ℝ),(∀ i,proper (A i))∧P=⋃ i,boxSet (A i)
def IsDisk (P:Region):Prop :=
 IsRegion P∧∃ γ:ℝ→ Point,ContinuousOn γ (Set.Icc 0 1)∧γ 0=γ 1 ∧
   Set.InjOn γ (Set.Ico 0 1)∧γ '' Set.Icc 0 1= frontier P
def offset (p t:ℝ) (positive:Bool):ℝ:=if positive then p+ t else p - t
def quadrant (P:Region) (p:Point) (right up:Bool):Prop :=
 ∃ δ:ℝ,0<δ∧∀ x∈Set.Ioo 0 δ,∀ y∈Set.Ioo 0 δ,
   (offset p.1 x right,offset p.2 y up)∈P
def corners (P:Region):Set (Point× Bool) :=
 {z | let q:=quadrant P z.1
      let a:=q true true↔q false false
      let b:=q false true↔q true false
      (z.2= false∧¬ (a↔b))∨(a∧b∧¬ (q true true↔q false true))}
noncomputable def sides (P:Region):ℕ:=(corners P).ncard
def IsFrame {n:ℕ} (B:Fin n→ Box ℕ) (F:Region):Prop :=
 (∃ A:Box ℝ,proper A∧F= boxSet A)∧∀ i,closed (B i)⊆ interior F
def frame (n:ℕ):Region :=
 Set.Icc (-1:ℝ) (2* n) ×ˢ Set.Icc (-1:ℝ) (2* n)
end RX.Regions
namespace RX.SegmentTrees
open RX.Definitions RX.Regions RX.Spines RX.Ranking
inductive RegionTree (W:ℕ):Region→ Set Region→ Prop
 | leaf (P:Region) (reg:IsRegion P) (budget:sides P≤ W):RegionTree W P {P}
 | split (P:Region) (children:Finset Region) (V:Region→ Set Region)
     (reg:IsRegion P) (ne:children.Nonempty)
     (cover:(⋃ Q∈children,Q)= P)
     (apart:(children:Set Region).PairwiseDisjoint interior)
     (budget:sides P+(∑ Q∈children,sides Q)≤ W)
     (below:∀ Q∈children,RegionTree W Q (V Q)) :
     RegionTree W P (⋃ Q∈children,V Q)
def isolates {ι:Type} (S:ι→ Segment) (T:Finset ι) (P:Region) (W:ℕ) :=
 ∃ (V:Set Region) (leaf:ι→ Region),RegionTree W P V∧Set.InjOn leaf (T:Set ι) ∧
   ∀ i∈T,leaf i∈V∧points (S i)⊆ interior (leaf i)
def SegmentBound (ι:Type) (B:Box ℝ) (ρ:ℚ) (W:ℕ) :=
 ∀ (S:ι→ Segment) (V:Finset ι),Free S V B →
   ∃ T⊆ V,(1 - ρ)*(V.card:ℚ)≤(T.card:ℚ)∧isolates S T (boxSet B) W
end RX.SegmentTrees
namespace RX.CellGrid
open RX.Definitions RX.Regions RX.Ranking
abbrev Site:=ℤ×ℤ
def east (p:Site):Site:=(p.1+1,p.2)
def north (p:Site):Site:=(p.1,p.2+1)
def neighbor (p q:Site):=east p= q∨north p= q∨east q= p∨north q= p
def incident (p:Site) (right up:Bool):Site :=
 (if right then p.1 else p.1-1,if up then p.2 else p.2-1)
def node (f g:ℤ→ℝ) (p:Site):Point:=(f p.1,g p.2)
def square (f g:ℤ→ℝ) (p:Site):Box ℝ :=
 ⟨⟨f p.1,f (p.1+1)⟩,⟨g p.2,g (p.2+1)⟩⟩
def mosaic (f g:ℤ→ℝ) (W:Finset Site):Region :=
 ⋃ i∈W,boxSet (square f g i)
end RX.CellGrid
namespace RX.Extensions
open RX.Definitions RX.Ranking RX.Spines
open  RX.Regions
def along (s:Segment) (x:ℝ):Point :=
 if s.vertical then (s.level,x) else (x,s.level)
end RX.Extensions
namespace RX.Schedules
open RX.Definitions
open RX.Extensions
def formulas (f:ℝ→ℝ):Prop :=
 ∃ S:Finset (ℝ×ℝ),∀ t,∃ p∈S,p.1≠0∧f t= p.1* t+ p.2
def piecewise (f:ℝ→ℝ):Prop :=
 ∃ K:Finset ℝ,∀ l r:ℝ,l< r→(∀ t∈Set.Ioo l r,t∉ K) →
   ∃ m b:ℝ,m≠0∧∀ x∈Set.Icc l r,f x= m* x+ b
end RX.Schedules
namespace RX.Versions
open    RX.Spines
open    RX.Extensions
def base (s:ℕ):=20* s^3
end RX.Versions
namespace RX.FastLift
def m (k:ℕ):ℕ:=16*(64* k)
def s (k:ℕ):ℕ:=(m k)^2
def Z (k:ℕ):ℕ:=m k* s k*(RX.Versions.base (s k)) ^ (m k)
def c (k:ℕ):ℕ:=(Z k)^32
def C (k:ℕ):ℕ:=(c k)^4
def groupSize (k:ℕ):ℕ:=(C k)^8
def H (k:ℕ):ℕ:=(groupSize k* Z k)^8
def gap (k:ℕ):ℕ:=2 ^ Nat.clog 2 ((C k)^4* H k)
def budget (k:ℕ):ℕ:=(gap k)^17
def width (k:ℕ):ℕ:=(gap k)^130
end RX.FastLift
noncomputable section
namespace RX.GridIndex
open RX.CellGrid
open scoped Classical
abbrev Color:=Fin 4
def near (x y:Color):=x= y∨x+1= y∨y+1= x
def jump (x y:Color):ℤ :=
 if x=0∧y=1 then 1 else if x=1∧y=0 then -1 else 0
def hor (W:Finset Site) (p:Site):=¬ (p∈W↔(p.1,p.2-1)∈W)
def ver (W:Finset Site) (p:Site):=¬ (p∈W↔(p.1-1,p.2)∈W)
def edge (W:Finset Site) (u v:Site) :=
 (hor W u∧v= east u)∨(hor W v∧u= east v) ∨
 (ver W u∧v= north u)∨(ver W v∧u= north v)
def circulation (W:Finset Site) (c:Site→ Color):ℤ :=
 let h:=fun p=>jump (c p) (c (east p))
 let v:=fun p=>jump (c p) (c (north p))
 ∑ p∈W,(h p+ v (east p) - h (north p) - v p)
variable {α:Type} (G:α→α→ Prop) (fixed:α→ Prop) (label c:α→ Color)
def compatible:=(∀ x,fixed x→ c x= label x) ∧
 ∀ x y,G x y→ near (c x) (c y)∧(¬fixed x→¬fixed y→ c x= c y)
def freeSteps (u v:α) :=
 Relation.ReflTransGen (fun x y=>G x y∧¬fixed x∧¬fixed y) u v
def contact (x p:α) :=
 fixed p∧∃ y,freeSteps G fixed x y∧G y p
def joined (p q:α) :=
 (fixed p∧fixed q∧G p q) ∨
   ∃ x,¬fixed x∧contact G fixed x p∧contact G fixed x q
end RX.GridIndex
noncomputable section
namespace RX.BoundaryTime
open RX.CellGrid RX.GridIndex RX.Definitions
structure Gates where
 a:ℝ
 b:ℝ
 c:ℝ
 d:ℝ
 ab:a< b
 bc:b< c
 cd:c< d
def band (g:Gates) (x:ℝ):Color :=
 if x< g.a then 3 else if x< g.b then 0 else if x< g.c then 1 else if x< g.d then 2 else 3
def times (W:Finset Site) (τ:Site→ℝ) (t:ℝ) :=
 ∃ x,(∃ y,edge W x y)∧τ x= t
def gap (U:ℝ→ Prop) (x y:ℝ) :=
 (∀ u,U u→¬ (x< u∧u< y))∨(∀ v,U v→¬ (v< x∨y< v))
def betweenCount (D:Finset ℝ) (x y:ℝ) :=
 (D.filter fun t=>min x y< t∧t< max x y).card
def outsideCount (D:Finset ℝ) (x y:ℝ) :=
 (D.filter fun t=>t< min x y∨max x y< t).card
end RX.BoundaryTime
noncomputable section
namespace RX.IndexTree
open RX.Definitions RX.Regions RX.CellGrid RX.GridIndex
inductive GridTree (f g:ℤ→ℝ) (U:Region→ Finset Site)
   (k:ℕ):Region→ Set Region→ Prop
 | leaf (P:Region) (reg:IsRegion P) (budget:sides P≤ k)
     (grid:mosaic f g (U P)= P):GridTree f g U k P {P}
 | split (P:Region) (children:Finset Region) (V:Region→ Set Region)
     (reg:IsRegion P) (ne:children.Nonempty)
     (cover:(⋃ Q∈children,Q)= P)
     (apart:(children:Set Region).PairwiseDisjoint interior)
     (budget:sides P+(∑ Q∈children,sides Q)≤ k)
     (grid:mosaic f g (U P)= P)
     (below:∀ Q∈children,GridTree f g U k Q (V Q)) :
     GridTree f g U k P (⋃ Q∈children,V Q)
def skeleton {ι:Type} (J:Finset ι) (Y:ι→ Finset Site) (p q:Site) :=
 ∃ i∈J,edge (Y i) p q
def allShort (G:Site→ Site→ Prop) (fixed:Site→ Prop) (label:Site→ Color) :=
 ∀ p q,joined G fixed p q→ near (label p) (label q)
end RX.IndexTree
noncomputable section
namespace RX.LinkChains
open RX.Definitions
def aligned (a b:Point):=a.1= b.1∨a.2= b.2
def axisChain (P:Region) (n:ℕ) (x:ℕ→ Point) :=
 ∀ i< n,aligned (x i) (x (i+1))∧Set.uIcc (x i) (x (i+1))⊆ P
def simpleChain (n:ℕ) (x:ℕ→ Point) :=
 (∀ i< n,x i≠ x (i+1)) ∧
 ∀ i j,i< j→ j< n→∀ p∈Set.uIcc (x i) (x (i+1)),
   p∈Set.uIcc (x j) (x (j+1))→ j= i+1∧p= x j
def trace (n:ℕ) (x:ℕ→ Point):Region :=
 {p | ∃ i< n,p∈Set.uIcc (x i) (x (i+1))}
def reaches (P:Region) (m:ℕ) (a b:Point) :=
 ∃ n≤ m,∃ x,axisChain P n x∧x 0= a∧x n= b
end RX.LinkChains
namespace RX.Shells
open RX.Definitions RX.Regions RX.Ranking
open RX.Spines
def coordinates (I:AxisInterval ℝ):Set ℝ:={I.lo,I.hi,(I.lo+I.hi)/2}
structure ShellFamily {n:ℕ} (R:Fin n→ Box ℕ) (S:Family n)
   (F:Region) (Q:Fin n→ Box ℝ):Prop where
 size:∀ i,proper (Q i)
 encloses:∀ i,closed (R i)⊆ interior (boxSet (Q i))
 inside:∀ i,boxSet (Q i)⊆ interior F
 separate:(S:Set (Fin n)).PairwiseDisjoint (fun i=>boxSet (Q i))
 x:(S:Set (Fin n)).PairwiseDisjoint (fun i=>coordinates (Q i).x)
 y:(S:Set (Fin n)).PairwiseDisjoint (fun i=>coordinates (Q i).y)
noncomputable def central (Q:Box ℝ) (ok:proper Q) (vertical:Bool):Segment :=
 if vertical then ⟨true,Q.y.lo,Q.y.hi,(Q.x.lo+Q.x.hi)/2,ok.2⟩
 else ⟨false,Q.x.lo,Q.x.hi,(Q.y.lo+Q.y.hi)/2,ok.1⟩
end RX.Shells
noncomputable section
namespace RX.AxisWindows
open RX.Definitions
variable {n:ℕ}
def consecutive (A:Family n) (key:Fin n→ℝ) (W:Family n):Prop :=
 W⊆ A∧∀ i∈W,∀ j∈W,∀ k∈A,key i≤ key k→ key k≤ key j→ k∈W
def straddles (key:Fin n→ℝ) (W:Family n) (k:Fin n):Prop :=
 ∃ i∈W,∃ j∈W,key i≤ key k∧key k≤ key j
def earlier (key:Fin n→ℝ) (W:Family n) (k:Fin n):ℕ :=
 (W.filter fun i=>key i< key k).card
def active (V:Family n) (lo hi:Fin n→ℝ) (x:ℝ) (after:Bool):Family n :=
 V.filter fun i=>lo i≤ x∧if after then x< hi i else x≤ hi i
def window (V:Family n) (key lo hi:Fin n→ℝ) (t:ℕ) (W:Family n) :=
 W.card= t∧∃ x,consecutive (active V lo hi x false) key W
def windows (V:Family n) (key lo hi:Fin n→ℝ) (t:ℕ):Finset (Family n) :=
 open scoped Classical in
 V.powerset.filter (window V key lo hi t)
end RX.AxisWindows
noncomputable section
namespace RX.ShellWindows
open RX.Definitions RX.Ranking RX.AxisWindows
open scoped Classical
variable {n:ℕ}
def perAxis (Q:Fin n→ Box ℝ) (V:Family n) (t:ℕ) (v:Bool):Finset (Family n) :=
 if v then windows V (fun i=>(Q i).x.lo) (fun i=>(Q i).y.lo) (fun i=>(Q i).y.hi) t
 else windows V (fun i=>(Q i).y.lo) (fun i=>(Q i).x.lo) (fun i=>(Q i).x.hi) t
def bad (v:Bool) (b:Fin n→ Bool) (W:Family n) :=
 4*(W.filter fun i=>b i= v).card< W.card
def affected (A:Finset (Family n)) (v:Bool) (b:Fin n→ Bool):Family n :=
 (A.filter (bad v b)).biUnion id
def exceptional (Q:Fin n→ Box ℝ) (V:Family n) (t:ℕ)
   (k:Fin n→ℤ) (b:Fin n→ Bool):Family n :=
 (V.image k).biUnion fun j =>
   Finset.univ.biUnion fun v =>
     affected (perAxis Q (V.filter fun i=>k i= j) t v) v b
end RX.ShellWindows
noncomputable section
namespace RX.PreparedShells
open RX.Definitions RX.Ranking RX.Regions
open RX.Spines RX.Shells RX.SegmentTrees RX.ShellWindows
open scoped Classical
variable {n:ℕ}
structure Prepared {R:Fin n→ Box ℕ} {V:Family n} {F:Region} {Q:Fin n→ Box ℝ}
   (h:ShellFamily R V F Q) (w:Fin n→ℚ) (ρ:ℚ) (budget t:ℕ)
   (k:Fin n→ℤ) (b:Fin n→ Bool) (T E:Family n):Prop where
 dyadic:∀ i∈V,(2:ℚ) ^ k i≤ w i∧w i<(2:ℚ) ^ (k i+1)
 length:8≤ t
 chosen:T⊆ V
 tree:isolates (fun i=>central (Q i) (h.size i) (b i)) T F budget
 kept:(1 - ρ)*(∑ i∈V,w i)≤∑ i∈T,w i
 errors:E=(V \ T)∪exceptional Q V t k b
 sub:E⊆ V
 loss:(∑ i∈E,w i)≤2*ρ*(∑ i∈V,w i)
structure Passage {R:Fin n→ Box ℕ} {V:Family n} {F:Region} {Q:Fin n→ Box ℝ}
   (h:ShellFamily R V F Q) (b:Fin n→ Bool) (T U:Family n) (s:Segment):Prop where
 sub:U⊆ V
 meet:∀ i∈V,i∈U↔(points s∩boxSet (Q i)).Nonempty
 span:∀ i∈U,if s.vertical then s.lo≤(Q i).y.lo∧(Q i).y.hi≤ s.hi
   else s.lo≤(Q i).x.lo∧(Q i).x.hi≤ s.hi
 hits:(T.filter fun i=>(points s∩points (central (Q i) (h.size i) (b i))).Nonempty).card≤1
end RX.PreparedShells
namespace RX.DynamicProgram
open RX.Definitions RWt.WeightedIndependentSet
variable {n:ℕ} (W:ℕ) (G:SimpleGraph (Fin n))
 [DecidableRel G.Adj] (w:Fin n→ℚ)
def Compatible (X Y:Family n):Prop :=
 Disjoint X Y∧∀ i∈X,∀ j∈Y,¬ G.Adj i j
end RX.DynamicProgram
namespace RX.Dissection
open RX.Ranking RX.Definitions RX.Regions
open RX.DynamicProgram RWt.WeightedIndependentSet
variable {n:ℕ} (B:Fin n→ Box ℕ) (W:ℕ)
noncomputable def inside (P:Region):Family n:=by
 classical
 exact Finset.univ.filter (fun i=>closed (B i)⊆ interior P)
inductive Isolates:Region→ Family n→ Prop
 | leaf (P:Region) (S:Family n) (disk:IsDisk P) (budget:sides P≤ W)
     (small:S.card≤1) (within:S⊆ inside B P):Isolates P S
 | split (P:Region) (children:Finset Region) (T:Region→ Family n)
     (disk:IsDisk P) (nonempty:children.Nonempty)
     (sub:∀ Q∈children,Q⊆ P)
     (cover:∀ p∈P,∃ Q∈children,p∈Q)
     (apart:(children:Set Region).PairwiseDisjoint interior)
     (budget:sides P+(∑ Q∈children,sides Q)≤ W)
     (next:∀ Q∈children,Isolates Q (T Q)) :
     Isolates P (children.biUnion T)
def Structural (F:Region) (w:Fin n→ℚ) (ε:ℚ):Prop :=
 ∀ S:Family n,(graph B).IsIndepSet S →
   ∃ T⊆ S,(1 - ε)* weight w S≤ weight w T∧Isolates B W F T
def GridDissectionBound (ε:ℚ) (bound:ℕ):Prop :=
 ∀ {n:ℕ} (R:Fin n→ Box ℕ),(∀ i,proper (R i)) →
   ∀ w:Fin n→ℚ,(∀ i,0≤ w i) →
   ∀ F,IsFrame R F→ Structural R bound F w ε
end RX.Dissection
noncomputable section
namespace RX.DiskCuts
open RX.Definitions RX.Ranking RX.Regions
open RX.Spines RX.Shells RX.SegmentTrees
open RX.PreparedShells RX.Dissection
open scoped Classical
variable {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n} {F:Region} {Q:Fin n→ Box ℝ}
def fresh (V:Family n) (Q:Fin n→ Box ℝ) (P:Region):Family n :=
 V.filter fun i=>boxSet (Q i)⊆ interior P
structure Partition (R:Fin n→ Box ℕ) (Q:Fin n→ Box ℝ)
   (W cap:ℕ) (P:Region) (X U D:Family n)
   (children:Finset Region) (Y:Region→ Family n):Prop where
 ne:children.Nonempty
 sub:∀ K∈children,K⊆ P
 cover:∀ p∈P,∃ K∈children,p∈K
 apart:(children:Set Region).PairwiseDisjoint interior
 disks:∀ K∈children,IsDisk K
 cost:sides P+(∑ K∈children,sides K)≤ W
 survive:X \ (U \ D)⊆ children.biUnion Y
 touch:∀ i∈U,∃ p∈boxSet (Q i),∀ K∈children,p∉ interior K
 current:∀ K∈children,Y K⊆ X
 next:∀ K∈children,
   ((Y K).card≤1∧Y K⊆ inside R K) ∨
   ((∀ i∈Y K,boxSet (Q i)⊆ K)∧sides K≤ cap ∧
     (Y K≠ X∨sides K< sides P))
def LocalCuts (h:ShellFamily R V F Q) (b:Fin n→ Bool) (T:Family n)
   (B q W:ℕ):Prop :=
 ∃ cap:ℕ,8≤ cap∧cap≤ W ∧
   ∀ (P:Region) (X:Family n),IsDisk P→ P⊆ F→ sides P≤ cap →
     X⊆ V→(∀ i∈X,boxSet (Q i)⊆ P)→ fresh V Q P⊆ X →
     2≤ X.card →
     ∃ (runs:Finset (Family n)) (U:Family n),
       (runs:Set (Family n)).PairwiseDisjoint id∧runs.biUnion id= U ∧
       runs.card≤3*B∧U⊆ fresh V Q P ∧
       (∀ A∈runs,∃ s,Passage h b T A s) ∧
       ∀ D⊆ U,D.card≤ q →
         ∃ children Y,Partition R Q W cap P X U D children Y
end RX.DiskCuts
noncomputable section
namespace RX.Guides
open RX.Definitions RX.Ranking RX.Regions
open RX.DiskCuts RX.LinkChains RX.GridIndex
open scoped Classical
variable {n:ℕ}
def freePart (P:Region) (X:Family n) (Q:Fin n→ Box ℝ):Region :=
 P \ ⋃ i∈X,interior (boxSet (Q i))
def marked (P:Region) (V:Family n) (Q:Fin n→ Box ℝ):Region :=
 frontier P∪⋃ i∈V \ fresh V Q P,boxSet (Q i)
structure Guide (P:Region) (V X:Family n) (Q:Fin n→ Box ℝ) (y:Point→ Point):Prop where
 onBoundary:∀ p∈frontier P,y p= p
 target:∀ p∈P∩marked P V Q,y p∈frontier P
 approach:∀ p∈freePart P X Q∩marked P V Q,reaches (freePart P X Q) 4 p (y p)
 shell:∀ i∈X,∀ p∈boxSet (Q i)∩marked P V Q,y p∈boxSet (Q i)
def shortRoutes (P:Region) (X:Family n) (Q:Fin n→ Box ℝ) (c:Point→ Color):Prop :=
 ∀ p∈frontier P,∀ q∈frontier P,reaches (freePart P X Q) 10 p q→ near (c p) (c q)
end RX.Guides
noncomputable section
namespace RX.GridNetwork
open RX.Definitions RX.Regions RX.CellGrid
open RX.GridIndex RX.Spines RX.LinkChains
open scoped Classical
def usesAxes (X Y:Finset ℤ) (u v:Site) :=
 (u.1= v.1∧u.1∈X)∨(u.2= v.2∧u.2∈Y)
def sparse {ι:Type} (S:ι→ Segment) (T:Finset ι) (A:Region) :=
 (T.filter fun i=>(A∩points (S i)).Nonempty).card≤1
structure Network {ι:Type} (f g:ℤ→ℝ) (W:Finset Site)
   (S:ι→ Segment) (T:Finset ι) (k:ℕ)
   (G:Site→ Site→ Prop):Prop where
 sym:∀ x y,G x y→ G y x
 cells:∀ x y,G x y→∃ A⊆ W,edge A x y
 support:∃ (X Y:Finset ℤ) (Z:Region),X.card≤ k+3∧Y.card≤ k+3∧sparse S T Z ∧
   ∀ x y,G x y→¬edge W x y→ usesAxes X Y x y∧Set.uIcc (node f g x) (node f g y)⊆ Z
def cellClose (W:Finset Site) (fixed:Site→ Prop) (label:Site→ Color) :=
 ∀ p∈W,fixed p→ fixed (east p)→ fixed (east (north p))→ fixed (north p) →
   near (label p) (label (east (north p)))∨near (label (east p)) (label (north p))
def boundedWalk {ι:Type} (S:ι→ Segment) (T:Finset ι) (P A:Region)
   (n:ℕ) (x:ℕ→ Point) :=
 axisChain P n x ∧
 (∀ i< n,sparse S T (Set.uIcc (x i) (x (i+1))) ∧
   Disjoint (Set.uIcc (x i) (x (i+1)) \ {x i,x (i+1)}) A) ∧
 ∀ i,0< i→ i< n→ x i∉ A
end RX.GridNetwork
noncomputable section
namespace RX.Shortcuts
open RX.Definitions RX.Regions RX.Ranking RX.LinkChains
open scoped Classical
variable {n:ℕ} (A:Family n) (Q:Fin n→ Box ℝ)
def related (p q:Point):Prop :=
 p= q∨∃ i∈A,p∈boxSet (Q i)∧q∈boxSet (Q i)
def hull (S:Region):Region:={p | ∃ q∈S,related A Q p q}
def tight (p q:Point):Prop :=
 ¬related A Q p q ∧
 (∀ z∈Set.uIcc p q,related A Q p z→ z= p) ∧
 (∀ z∈Set.uIcc p q,related A Q q z→ z= q) ∧
 (∀ i∈A,p∉ interior (boxSet (Q i))∧q∉ interior (boxSet (Q i)))
def sourceLink (l:ℕ) (x:ℕ→ Point) (p q:Point) :=
 ∃ i< l,Set.uIcc p q⊆ Set.uIcc (x i) (x (i+1))
inductive Runs (l:ℕ) (x:ℕ→ Point):ℕ→ Point→ Point→ Region→ Prop
 | last {p q:Point} (link:sourceLink l x p q) (ends:tight A Q p q) :
     Runs l x 1 p q (Set.uIcc p q)
 | step {p q r s:Point} {m:ℕ} {Z:Region}
     (link:sourceLink l x p q) (ends:tight A Q p q) (jump:related A Q q r)
     (rest:Runs l x m r s Z)
     (only:∀ z∈Set.uIcc p q,∀ w∈Z,related A Q z w→ z= q∧w= r) :
     Runs l x (m+1) p s (Set.uIcc p q∪Z)
end RX.Shortcuts
noncomputable section
namespace RX.Detours
open RX.Definitions RX.Regions RX.Ranking
open RX.LinkChains RX.Shortcuts
open scoped Classical
def arc (p q:Point) (m:ℕ) (K:Region):Prop :=
 ∃ l≤ m,∃ x,axisChain Set.univ l x∧simpleChain l x∧x 0= p∧x l= q ∧
   insert p (trace l x)= K
variable {n:ℕ} (V:Family n) (Q:Fin n→ Box ℝ)
def through (p q:Point) :=
 V.filter fun i=>(Set.uIcc p q∩boxSet (Q i)).Nonempty∧p∉ boxSet (Q i)∧q∉ boxSet (Q i)
def protects (p q:Point) (K:Region):Prop :=
 K⊆ Set.uIcc p q∪⋃ i∈V,frontier (boxSet (Q i)) ∧
 (∀ i∈V,Disjoint K (interior (boxSet (Q i)))) ∧
 ∀ z∈Set.uIcc p q,(∀ i∈V,z∉ interior (boxSet (Q i)))→ z∈K
end RX.Detours
noncomputable section
namespace RX.Winding
open RX.Definitions RX.Regions RX.Ranking RX.BoundaryTime
open RX.Spines RX.GridNetwork RX.Guides RX.LinkChains
def balanced (P:Region) (p q:Point) :=
 p∈frontier P∧q∈frontier P∧p≠ q ∧
 ∃ (γ:ℝ→ Point) (t:Point→ℝ) (D:Finset ℝ),
   ContinuousOn γ (Set.Icc 0 1)∧γ 0=γ 1∧Set.InjOn γ (Set.Ico 0 1) ∧
   γ '' Set.Icc 0 1= frontier P ∧
   (∀ z∈frontier P,t z∈Set.Ico 0 1∧γ (t z)= z) ∧
   (∀ u,u∈D↔∃ z∈corners P,t z.1= u) ∧
   sides P≤16* betweenCount D (t p) (t q)∧sides P≤16* outsideCount D (t p) (t q)
def middle {n:ℕ} (P:Region) (V X:Family n) (Q:Fin n→ Box ℝ)
   (S:Fin n→ Segment) (T:Family n) (k:ℕ) (p q:Point) :=
 let M:=freePart P X Q∩marked P V Q
 ∃ m≤(k+3)^2+1,∃ x,boundedWalk S T P (marked P V Q) m x∧x 0≠ x m ∧
   x 0∈M∧x m∈M∧reaches M 4 p (x 0)∧reaches M 4 q (x m) ∧
   ¬ reaches (freePart P X Q) 10 p q
end RX.Winding
noncomputable section
namespace RX.Drawing
open RX.Definitions RX.Ranking RX.Regions RX.DiskCuts
open RX.Guides RX.Detours RX.Shortcuts RX.Shells
open scoped Classical
variable {n:ℕ}
structure Draw (P:Region) (V X:Family n) (Q:Fin n→ Box ℝ)
   (U D:Family n) (p q:Point) (m:ℕ) (Z K:Region):Prop where
 path:arc p q m K
 inside:K⊆ P
 near:K⊆ hull (fresh V Q P) Q Z
 marks:∀ z∈K,z∈marked P V Q→ z∈Z
 left:∀ z∈K,related (fresh V Q P) Q p z→ z= p
 right:∀ z∈K,related (fresh V Q P) Q q z→ z= q
 safe:∀ i∈X \ (U \ D),Disjoint K (interior (boxSet (Q i)))
 hit:∀ i∈U,(K∩boxSet (Q i)).Nonempty
def ArcCut (P:Region) (X:Family n) (Q:Fin n→ Box ℝ)
   (U D:Family n) (p q:Point) (m:ℕ) :=
 ∃ K,arc p q m K∧K⊆ P∧(∀ i∈X \ (U \ D),Disjoint K (interior (boxSet (Q i)))) ∧
   ∀ i∈U,(K∩boxSet (Q i)).Nonempty
end RX.Drawing
noncomputable section
namespace RX.BoundaryRays
open RX.Definitions RX.Regions RX.LinkChains
def ray (p:Point) (vertical positive:Bool) (t:ℝ):Point :=
 if vertical then (p.1,offset p.2 t positive) else (offset p.1 t positive,p.2)
def germ (P:Region) (p:Point) (v s:Bool):Prop :=
 ∃ δ:ℝ,0<δ∧∀ t∈Set.Ioo 0 δ,ray p v s t∈P
def side (P:Region) (p:Point) (v s a:Bool) :=
 if v then quadrant P p a s else quadrant P p s a
def changes (P:Region) (p:Point) (v s:Bool) :=
 ¬ (side P p v s true↔side P p v s false)
def vertices (l:ℕ) (x:ℕ→ Point):Set Point:={z | ∃ i≤ l,x i= z}
end RX.BoundaryRays
namespace RX.DiskFaces
open RX.Definitions RX.Regions RX.Detours
structure Faces (P K:Region) (p q:Point) (J:Finset Region):Prop where
 ne:J.Nonempty
 sub:∀ C∈J,C⊆ P
 cover:∀ z∈P,∃ C∈J,z∈C
 apart:(J:Set Region).PairwiseDisjoint interior
 disks:∀ C∈J,IsDisk C
 conn:∀ C∈J,IsPreconnected (interior C)
 front:∀ C∈J,frontier C⊆ frontier P∪K
 avoid:∀ C∈J,Disjoint K (interior C)
 inheritSide:∀ A B:Region,IsClosed A→ IsClosed B→ A∪B= frontier P →
   A∩B={p,q}→ IsPreconnected A→ IsPreconnected B →
   ∀ C∈J,frontier C⊆ A∪K∨frontier C⊆ B∪K
def DiskSplitting:Prop :=
 ∀ {P K:Region} {p q:Point} {m:ℕ},IsDisk P →
   p∈frontier P→ q∈frontier P→ p≠ q→ arc p q m K→ K⊆ P →
   ∃ J,Faces P K p q J
end RX.DiskFaces
noncomputable section
namespace RX.Corridors
open RX.Definitions RX.Regions RX.Ranking RX.LinkChains
structure Corridor where
 a:ℝ
 b:ℝ
 c:ℝ
 d:ℝ
 u:ℝ
 v:ℝ
 w:ℝ
 ab:a< b
 bc:b< c
 cd:c< d
 uv:u< v
 vw:v< w
variable (e:Corridor)
def base:Region:=Set.Icc e.a e.d ×ˢ Set.Icc e.u e.v
def neck:Region:=Set.Icc e.b e.c ×ˢ Set.Icc e.v e.w
def room:Region:=base e∪neck e
def roof:Region:=Set.Icc e.b e.c ×ˢ {e.w}
def bend:ℕ→ Point
 | 0=>(e.b,e.w)
 | 1=>(e.b,e.v)
 | 2=>(e.a,e.v)
 | 3=>(e.a,e.u)
 | 4=>(e.d,e.u)
 | 5=>(e.d,e.v)
 | 6=>(e.c,e.v)
 | _=>(e.c,e.w)
def wall:Region:=trace 7 (bend e)
end RX.Corridors
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
lemma zdI (X:Finset ℝ) :
   ∃ f:ℤ→ℝ,StrictMono f∧∀ x∈X,∃ i,f i= x:=by
 rcases X.eq_empty_or_nonempty with empty | nonempty
 · subst X
   refine ⟨fun i=>i,?_,by simp⟩
   intro i j hi
   change (i:ℝ)<(j:ℝ)
   exact_mod_cast hi
 have pos:=Finset.card_pos.mpr nonempty
 let last:=X.card - 1
 have prior:last< X.card:=by dsimp [last]; omega
 let rank (i:ℤ):Fin X.card :=
   ⟨min i.toNat last,(min_le_right _ _).trans_lt prior⟩
 let mid:=X.orderEmbOfFin rfl
 let left (i:ℤ):ℝ:=min (i:ℝ) 0
 let right (i:ℤ):ℝ:=max ((i:ℝ) - (last:ℝ)) 0
 let axis (i:ℤ):ℝ:=mid (rank i)+ left i+ right i
 refine ⟨axis,strictMono_int_of_lt_succ ?_,?_⟩
 · intro i
   have mRank:rank i≤ rank (i+1):=by
     change min i.toNat last≤ min (i+1).toNat last
     exact min_le_min (by omega) le_rfl
   have mMid:=mid.monotone mRank
   have castSucc:(i:ℝ)<((i+1:ℤ):ℝ):=by
     exact_mod_cast (show i< i+1 by omega)
   have mLeft:left i≤ left (i+1):=min_le_min castSucc.le le_rfl
   have mRight:right i≤ right (i+1):=max_le_max (sub_le_sub_right castSucc.le _) le_rfl
   by_cases neg:i<0
   · have nonpos:i+1≤0:=by omega
     have step:left i< left (i+1):=by
       simpa only [left,min_eq_left (show (i:ℝ)≤0 by exact_mod_cast neg.le),
         min_eq_left (show ((i+1:ℤ):ℝ)≤0 by exact_mod_cast nonpos)] using castSucc
     exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt mMid step) mRight
   by_cases beforeEnd:i<(last:ℤ)
   · have step:mid (rank i)< mid (rank (i+1)):=by
       apply mid.strictMono
       change min i.toNat last< min (i+1).toNat last
       rw [min_eq_left (show i.toNat≤ last by omega),
         min_eq_left (show (i+1).toNat≤ last by omega)]
       omega
     exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le step mLeft) mRight
   · have start:(last:ℝ)≤(i:ℝ):=by exact_mod_cast (le_of_not_gt beforeEnd)
     have step:right i< right (i+1):=by
       change max ((i:ℝ) - (last:ℝ)) 0< max (((i+1:ℤ):ℝ) - (last:ℝ)) 0
       rw [max_eq_left (sub_nonneg.mpr start),
         max_eq_left (sub_nonneg.mpr (start.trans castSucc.le))]
       exact sub_lt_sub_right castSucc _
     exact add_lt_add_of_le_of_lt (add_le_add mMid mLeft) step
 · intro x hx
   have hit:x∈Set.range (X.orderEmbOfFin rfl):=by
     rw [X.range_orderEmbOfFin rfl]
     exact hx
   obtain ⟨j,eq⟩:=Set.mem_range.mp hit
   let i:ℤ:=(j.val:ℤ)
   have jle:j.val≤ last:=by
     dsimp [last]
     exact Nat.le_pred_of_lt j.isLt
   have ri:rank i= j:=by
     apply Fin.ext
     change min ((j.val:ℤ).toNat) last= j.val
     simpa only [Int.toNat_natCast] using min_eq_left jle
   have li:left i=0:=by simp [left,i]
   have hi:right i=0:=by
     apply max_eq_right (sub_nonpos.mpr _)
     change ((j.val:ℤ):ℝ)≤(last:ℝ)
     exact_mod_cast jle
   refine ⟨i,?_⟩
   simpa only [axis,ri,li,hi,add_zero] using eq
private lemma zbO {f:ℤ→ℝ} {a b:ℤ}
   (ab:a< b) {x:ℝ} (hx:x∈Set.Icc (f a) (f b)) :
   ∃ i∈Finset.Ico a b,x∈Set.Icc (f i) (f (i+1)):=by
 let H:=(Finset.Ico a b).filter fun i=>f i≤ x
 have start:a∈H:=Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,ab⟩,hx.1⟩
 have nonempty:H.Nonempty:=⟨a,start⟩
 let i:=H.max' nonempty
 have hi:i∈H:=H.max'_mem nonempty
 obtain ⟨cell,left⟩:=Finset.mem_filter.mp hi
 have ib:=(Finset.mem_Ico.mp cell).2
 refine ⟨i,cell,left,?_⟩
 by_cases last:i+1= b
 · exact last.symm ▸ hx.2
 · by_contra! above
   have next:i+1∈H:=Finset.mem_filter.mpr
     ⟨Finset.mem_Ico.mpr ⟨by have:=(Finset.mem_Ico.mp cell).1; omega,by omega⟩,above.le⟩
   have impossible:=H.le_max' (i+1) next
   change i+1≤ i at impossible
   omega
lemma zgm {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   {a b c d:ℤ} (ab:a< b) (cd:c< d) :
   mosaic f g ((Finset.Ico a b).product (Finset.Ico c d)) =
     boxSet ⟨⟨f a,f b⟩,⟨g c,g d⟩⟩:=by
 apply Set.Subset.antisymm
 · intro p hp
   obtain ⟨⟨i,j⟩,site,loc⟩:=Set.mem_iUnion₂.mp hp
   obtain ⟨hi,hj⟩:=Finset.mem_product.mp site
   have ix:=Finset.mem_Ico.mp hi
   have iy:=Finset.mem_Ico.mp hj
   exact ⟨⟨(hf.monotone ix.1).trans loc.1.1,loc.1.2.trans (hf.monotone (by omega))⟩,
     ⟨(hg.monotone iy.1).trans loc.2.1,loc.2.2.trans (hg.monotone (by omega))⟩⟩
 · intro p hp
   obtain ⟨i,hi,px⟩:=zbO ab hp.1
   obtain ⟨j,hj,py⟩:=zbO cd hp.2
   exact Set.mem_iUnion₂.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,px,py⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
lemma zbk {ι:Type*} [Fintype ι] {f g:ℤ→ℝ}
   (hf:StrictMono f) (hg:StrictMono g) (Q:ι→ Box ℝ)
   (properQ:∀ i,proper (Q i))
   (xAxis:∀ i,(Q i).x.lo∈Set.range f∧(Q i).x.hi∈Set.range f)
   (yAxis:∀ i,(Q i).y.lo∈Set.range g∧(Q i).y.hi∈Set.range g) :
   ∃ W:Finset Site,(⋃ i,boxSet (Q i))= mosaic f g W:=by
 choose l hl using fun i=>Set.mem_range.mp (xAxis i).1
 choose r hr using fun i=>Set.mem_range.mp (xAxis i).2
 choose b hb using fun i=>Set.mem_range.mp (yAxis i).1
 choose t ht using fun i=>Set.mem_range.mp (yAxis i).2
 let W (i:ι):=(Finset.Ico (l i) (r i)).product (Finset.Ico (b i) (t i))
 have box (i:ι):mosaic f g (W i)= boxSet (Q i):=by
   have lr:l i< r i:=hf.lt_iff_lt.mp (by rw [hl i,hr i]; exact (properQ i).1)
   have bt:b i< t i:=hg.lt_iff_lt.mp (by rw [hb i,ht i]; exact (properQ i).2)
   change mosaic f g ((Finset.Ico (l i) (r i)).product (Finset.Ico (b i) (t i)))= boxSet (Q i)
   rw [zgm hf hg lr bt,hl i,hr i,hb i,ht i]
 refine ⟨Finset.univ.biUnion W,Set.Subset.antisymm ?_ ?_⟩
 · intro z hz
   obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hz
   rw [←box i] at hi
   obtain ⟨q,hq,inCell⟩:=Set.mem_iUnion₂.mp hi
   exact Set.mem_iUnion₂.mpr ⟨q,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hq⟩,inCell⟩
 · intro z hz
   obtain ⟨q,hq,inCell⟩:=Set.mem_iUnion₂.mp hz
   obtain ⟨i,_,inW⟩:=Finset.mem_biUnion.mp hq
   have inTile:z∈mosaic f g (W i):=Set.mem_iUnion₂.mpr ⟨q,inW,inCell⟩
   exact Set.mem_iUnion.mpr ⟨i,box i ▸ inTile⟩
private lemma zg6 (f:ℤ→ℝ) (l:ℤ) :
   Set.range (fun j:ℤ=>f (j-1+l))= Set.range f:=by
 ext z
 constructor
 · rintro ⟨j,rfl⟩
   exact ⟨j-1+l,rfl⟩
 · rintro ⟨j,rfl⟩
   refine ⟨j-l+1,?_⟩
   change f ((j-l+1)-1+l)= f j
   rw [show (j-l+1)-1+l= j by omega]
private lemma zbp (a:ℤ):Finset.Ico 1 (a+1)= Finset.Icc 1 a:=by
 ext j
 simp only [Finset.mem_Ico,Finset.mem_Icc]
 omega
lemma zgP {B:Box ℝ} (V:Finset Region) (size:proper B)
   (reg:∀ T∈V,IsRegion T) :
   ∃ (f g:ℤ→ℝ) (a b:ℤ) (U:Region→ Finset Site),
     StrictMono f∧StrictMono g∧0<a∧0<b ∧
     boxSet B= mosaic f g ((Finset.Icc 1 a).product (Finset.Icc 1 b)) ∧
     ∀ T∈V,T= mosaic f g (U T):=by
 choose n A properA regionEq using fun T:↥V=>reg T T.2
 let J:=(Σ T:↥V,Fin (n T)) ⊕ Unit
 let Q:J→ Box ℝ
   | .inl ⟨T,i⟩=>A T i
   | .inr _=>B
 let coords (I:J→ AxisInterval ℝ):Finset ℝ :=
   (Finset.univ.image fun k=>(I k).lo)∪(Finset.univ.image fun k=>(I k).hi)
 have ends (I:J→ AxisInterval ℝ) (k:J) :
     (I k).lo∈coords I∧(I k).hi∈coords I :=
   ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
     Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩
 obtain ⟨F,hF,xRep⟩:=zdI (coords fun j=>(Q j).x)
 obtain ⟨G,hG,yRep⟩:=zdI (coords fun j=>(Q j).y)
 have frameX:=ends (fun j=>(Q j).x) (.inr ())
 have frameY:=ends (fun j=>(Q j).y) (.inr ())
 obtain ⟨left,atLeft⟩:=xRep B.x.lo frameX.1
 obtain ⟨right,atRight⟩:=xRep B.x.hi frameX.2
 obtain ⟨bottom,atBottom⟩:=yRep B.y.lo frameY.1
 obtain ⟨top,atTop⟩:=yRep B.y.hi frameY.2
 let a:=right-left
 let b:=top-bottom
 let f (j:ℤ):=F (j-1+left)
 let g (j:ℤ):=G (j-1+bottom)
 have ha:0< a:=sub_pos.mpr (hF.lt_iff_lt.mp (by rw [atLeft,atRight]; exact size.1))
 have hb:0< b:=sub_pos.mpr (hG.lt_iff_lt.mp (by rw [atBottom,atTop]; exact size.2))
 have hf:StrictMono f:=fun _ _ h=>hF (by omega)
 have hg:StrictMono g:=fun _ _ h=>hG (by omega)
 have tile (T:↥V):∃ W:Finset Site,T.1= mosaic f g W:=by
   rw [regionEq T]
   apply zbk hf hg (A T) (properA T)
   · intro j
     have hx:=ends (fun k=>(Q k).x) (.inl ⟨T,j⟩)
     change (A T j).x.lo∈Set.range (fun k:ℤ=>F (k-1+left)) ∧
       (A T j).x.hi∈Set.range (fun k:ℤ=>F (k-1+left))
     rw [zg6]
     exact ⟨xRep _ hx.1,xRep _ hx.2⟩
   · intro j
     have hy:=ends (fun k=>(Q k).y) (.inl ⟨T,j⟩)
     change (A T j).y.lo∈Set.range (fun k:ℤ=>G (k-1+bottom)) ∧
       (A T j).y.hi∈Set.range (fun k:ℤ=>G (k-1+bottom))
     rw [zg6]
     exact ⟨yRep _ hy.1,yRep _ hy.2⟩
 choose tiled tiledEq using tile
 let U (T:Region):=if h:T∈V then tiled ⟨T,h⟩ else ∅
 refine ⟨f,g,a,b,U,hf,hg,ha,hb,?_,?_⟩
 · have leftEq:f 1= B.x.lo:=by
     change F (1-1+left)= B.x.lo
     simpa only [sub_self,zero_add] using atLeft
   have rightEq:f (a+1)= B.x.hi:=by
     change F ((a+1)-1+left)= B.x.hi
     rw [show (a+1)-1+left= right by dsimp [a]; omega,atRight]
   have bottomEq:g 1= B.y.lo:=by
     change G (1-1+bottom)= B.y.lo
     simpa only [sub_self,zero_add] using atBottom
   have topEq:g (b+1)= B.y.hi:=by
     change G ((b+1)-1+bottom)= B.y.hi
     rw [show (b+1)-1+bottom= top by dsimp [b]; omega,atTop]
   rw [←zbp a,←zbp b,
     zgm hf hg (show 1<a+1 by omega) (show 1<b+1 by omega),
     leftEq,rightEq,bottomEq,topEq]
 · intro T hT
   simpa only [U,dif_pos hT] using tiledEq ⟨T,hT⟩
end RP
namespace RP
open RX.Regions RX.Ranking RX.Definitions
private lemma zhU {ι:Type*} [Fintype ι] (f:ι→ℝ)
   (hf:∀ i,0< f i):∃ δ>0,∀ i,δ≤ f i:=by
 classical
 have h:∀ s:Finset ι,∃ δ>0,∀ i∈s,δ≤ f i:=by
   intro s
   induction s using Finset.induction_on with
   | empty=>exact ⟨1,zero_lt_one,by simp⟩
   | @insert i s hi ih =>
     obtain ⟨δ,hδ,hδs⟩:=ih
     refine ⟨min δ (f i),lt_min hδ (hf i),?_⟩
     intro j hj
     rcases Finset.mem_insert.mp hj with rfl | hj
     · exact min_le_right _ _
     · exact (min_le_left _ _).trans (hδs j hj)
 obtain ⟨δ,hδ,hbound⟩:=h Finset.univ
 exact ⟨δ,hδ,fun i=>hbound i (Finset.mem_univ _)⟩
private lemma zfg {p t e:ℝ} (ht:0< t) (h:t< |p - e|) (side:Bool) :
   (offset p t side< e↔p< e)∧(e< offset p t side↔e< p):=by
 rcases le_total p e with hpe | hep
 · rw [abs_of_nonpos (sub_nonpos.mpr hpe)] at h
   have hlt:p< e:=by linarith
   have hoff:offset p t side< e:=by
     cases side <;> simp [offset] <;> linarith
   exact ⟨iff_of_true hoff hlt,iff_of_false (not_lt_of_gt hoff) (not_lt_of_gt hlt)⟩
 · rw [abs_of_nonneg (sub_nonneg.mpr hep)] at h
   have hlt:e< p:=by linarith
   have hoff:e< offset p t side:=by
     cases side <;> simp [offset] <;> linarith
   exact ⟨iff_of_false (not_lt_of_gt hoff) (not_lt_of_gt hlt),iff_of_true hoff hlt⟩
private lemma zem {k:ℕ} (B:Fin k→ AxisInterval ℝ) (p:ℝ)
   (hp:∀ i,p≠(B i).lo∧p≠(B i).hi) :
   ∃ δ>0,∀ i t,t∈Set.Ioo 0 δ →
     (offset p t true∈Set.Icc (B i).lo (B i).hi ↔
       offset p t false∈Set.Icc (B i).lo (B i).hi):=by
 obtain ⟨δ,hδ,h⟩:=zhU
   (fun i=>min |p - (B i).lo| |p - (B i).hi|)
   (fun i=>lt_min (abs_pos.mpr (sub_ne_zero.mpr (hp i).1))
     (abs_pos.mpr (sub_ne_zero.mpr (hp i).2)))
 refine ⟨δ,hδ,?_⟩
 intro i t ht
 have hlo:t< |p - (B i).lo|:=ht.2.trans_le ((h i).trans (min_le_left _ _))
 have hhi:t< |p - (B i).hi|:=ht.2.trans_le ((h i).trans (min_le_right _ _))
 have hmem (side:Bool) :
     offset p t side∈Set.Icc (B i).lo (B i).hi↔p∈Set.Icc (B i).lo (B i).hi:=by
   simpa only [Set.mem_Icc,not_lt] using
     and_congr (not_congr (zfg ht.1 hlo side).1) (not_congr (zfg ht.1 hhi side).2)
 exact (hmem true).trans (hmem false).symm
private lemma zf1 {P:Region} {p:Point} {δ:ℝ}
   {r u r' u':Bool} (hδ:0<δ)
   (h:∀ x∈Set.Ioo 0 δ,∀ y∈Set.Ioo 0 δ,
     (offset p.1 x r,offset p.2 y u)∈P↔(offset p.1 x r',offset p.2 y u')∈P) :
   quadrant P p r u↔quadrant P p r' u':=by
 have transfer {s t s' t':Bool}
     (hmap:∀ x∈Set.Ioo 0 δ,∀ y∈Set.Ioo 0 δ,
       (offset p.1 x s,offset p.2 y t)∈P→(offset p.1 x s',offset p.2 y t')∈P)
     (hq:quadrant P p s t):quadrant P p s' t':=by
   obtain ⟨ε,hε,hq⟩:=hq
   refine ⟨min δ ε,lt_min hδ hε,?_⟩
   intro x hx y hy
   have toδ {v:ℝ} (hv:v∈Set.Ioo 0 (min δ ε)):v∈Set.Ioo 0 δ :=
     ⟨hv.1,hv.2.trans_le (min_le_left _ _)⟩
   have toε {v:ℝ} (hv:v∈Set.Ioo 0 (min δ ε)):v∈Set.Ioo 0 ε :=
     ⟨hv.1,hv.2.trans_le (min_le_right _ _)⟩
   exact hmap x (toδ hx) y (toδ hy) (hq x (toε hx) y (toε hy))
 exact ⟨transfer (fun x hx y hy=>(h x hx y hy).mp),
   transfer (fun x hx y hy=>(h x hx y hy).mpr)⟩
lemma zb2 {k:ℕ} (A:Fin k→ Box ℝ) {z:Point× Bool}
   (hz:z∈corners (⋃ i,boxSet (A i))) :
   (∃ i,z.1.1=(A i).x.lo∨z.1.1=(A i).x.hi) ∧
     (∃ i,z.1.2=(A i).y.lo∨z.1.2=(A i).y.hi):=by
 constructor
 · by_contra hn
   obtain ⟨δ,hδ,h⟩:=zem (fun i=>(A i).x) z.1.1
     (fun i=>not_or.mp (fun hi=>hn ⟨i,hi⟩))
   have hq (b:Bool):quadrant (⋃ i,boxSet (A i)) z.1 true b ↔
       quadrant (⋃ i,boxSet (A i)) z.1 false b:=by
     refine zf1 hδ ?_
     intro x hx y _
     simp only [Set.mem_iUnion,boxSet,Set.mem_prod]
     exact exists_congr (fun i=>and_congr_left' (h i x hx))
   simp only [corners,Set.mem_ofPred_eq] at hz
   rw [propext (hq true),propext (hq false)] at hz
   simp at hz
 · by_contra hn
   obtain ⟨δ,hδ,h⟩:=zem (fun i=>(A i).y) z.1.2
     (fun i=>not_or.mp (fun hi=>hn ⟨i,hi⟩))
   have hq (b:Bool):quadrant (⋃ i,boxSet (A i)) z.1 b true ↔
       quadrant (⋃ i,boxSet (A i)) z.1 b false:=by
     refine zf1 hδ ?_
     intro x _ y hy
     simp only [Set.mem_iUnion,boxSet,Set.mem_prod]
     exact exists_congr (fun i=>and_congr_right' (h i y hy))
   simp only [corners,Set.mem_ofPred_eq] at hz
   rw [propext (hq true),propext (hq false)] at hz
   tauto
lemma zb1 {P:Region} (h:IsRegion P):(corners P).Finite:=by
 obtain ⟨k,A,_,rfl⟩:=h
 let X:Set ℝ:=Set.range (fun i:Fin k=>(A i).x.lo)∪Set.range (fun i:Fin k=>(A i).x.hi)
 let Y:Set ℝ:=Set.range (fun i:Fin k=>(A i).y.lo)∪Set.range (fun i:Fin k=>(A i).y.hi)
 have hX:X.Finite:=(Set.finite_range _).union (Set.finite_range _)
 have hY:Y.Finite:=(Set.finite_range _).union (Set.finite_range _)
 apply ((hX.prod hY).prod (Set.finite_univ:(Set.univ:Set Bool).Finite)).subset
 intro z hz
 obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩:=zb2 A hz
 exact ⟨⟨hi.imp (fun h=>⟨i,h.symm⟩) (fun h=>⟨i,h.symm⟩),
   hj.imp (fun h=>⟨j,h.symm⟩) (fun h=>⟨j,h.symm⟩)⟩,Set.mem_univ _⟩
lemma zdJ {k:ℕ} (A:Fin k→ Box ℝ) (X Y:Finset ℝ)
   (hx:∀ i,(A i).x.lo∈X∧(A i).x.hi∈X)
   (hy:∀ i,(A i).y.lo∈Y∧(A i).y.hi∈Y) :
   sides (⋃ i,boxSet (A i))≤ X.card* Y.card*2:=by
 let grid:=((X:Set ℝ) ×ˢ (Y:Set ℝ)) ×ˢ (Set.univ:Set Bool)
 have hg:grid.Finite:=(X.finite_toSet.prod Y.finite_toSet).prod Set.finite_univ
 have sub:corners (⋃ i,boxSet (A i))⊆ grid:=by
   intro z hz
   obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩:=zb2 A hz
   refine ⟨⟨?_,?_⟩,Set.mem_univ _⟩
   · exact hi.elim (fun h=>h.symm ▸ (hx i).1) (fun h=>h.symm ▸ (hx i).2)
   · exact hj.elim (fun h=>h.symm ▸ (hy j).1) (fun h=>h.symm ▸ (hy j).2)
 exact (Set.ncard_le_ncard sub hg).trans (by simp [grid,Set.ncard_prod])
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Regions RX.CellGrid
private lemma zd9 {f:ℤ→ℝ} (hf:StrictMono f)
   {i j:ℤ} {t:ℝ} (hi:t∈Set.Ioo (f i) (f (i+1)))
   (hj:t∈Set.Icc (f j) (f (j+1))):i= j:=by
 rcases lt_trichotomy i j with ij | eq | ji
 · exact (hi.2.not_ge ((hf.monotone (show i+1≤ j by omega)).trans hj.1)).elim
 · exact eq
 · exact (hi.1.not_ge (hj.2.trans (hf.monotone (show j+1≤ i by omega)))).elim
lemma zhs {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   {p q:Site} {x:Point} (hx:x∈interior (boxSet (square f g p)))
   (hy:x∈boxSet (square f g q)):p= q:=by
 rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc] at hx
 exact Prod.ext (zd9 hf hx.1 hy.1) (zd9 hg hx.2 hy.2)
private def axisGap (f:ℤ→ℝ) (p:ℤ) (r:Bool):ℝ :=
 if r then f (p+1) - f p else f p - f (p - 1)
private lemma zaC {f:ℤ→ℝ} (hf:StrictMono f) (p:ℤ) (r:Bool) :
   0< axisGap f p r:=by
 cases r
 · exact sub_pos.mpr (hf (by omega))
 · exact sub_pos.mpr (hf (by omega))
private lemma ze5 {f:ℤ→ℝ} {p:ℤ} {r:Bool} {t:ℝ}
   (ht:t∈Set.Ioo 0 (axisGap f p r)) :
   offset (f p) t r∈Set.Ioo (f (if r then p else p - 1)) (f ((if r then p else p - 1)+1)):=by
 obtain ⟨pos,room⟩:=ht
 cases r <;> simp only [axisGap,offset,Bool.false_eq_true,if_false,if_true,
   sub_add_cancel,Set.mem_Ioo] at room ⊢ <;> constructor <;> linarith
lemma zbq {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (p:Site) (r u:Bool) :
   quadrant (mosaic f g W) (node f g p) r u↔incident p r u∈W:=by
 have gx:=zaC hf p.1 r
 have gy:=zaC hg p.2 u
 have inward {x y:ℝ} (hx:x∈Set.Ioo 0 (axisGap f p.1 r))
     (hy:y∈Set.Ioo 0 (axisGap g p.2 u)) :
     (offset (node f g p).1 x r,offset (node f g p).2 y u) ∈
       interior (boxSet (square f g (incident p r u))):=by
   rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
   exact ⟨ze5 hx,ze5 hy⟩
 constructor
 · rintro ⟨δ,δpos,around⟩
   obtain ⟨x,xpos,xlt⟩:=exists_between (lt_min δpos gx)
   obtain ⟨y,ypos,ylt⟩:=exists_between (lt_min δpos gy)
   obtain ⟨q,hq,atQ⟩:=Set.mem_iUnion₂.mp
     (around x ⟨xpos,xlt.trans_le (min_le_left _ _)⟩ y ⟨ypos,ylt.trans_le (min_le_left _ _)⟩)
   have eq:=zhs hf hg
     (inward ⟨xpos,xlt.trans_le (min_le_right _ _)⟩ ⟨ypos,ylt.trans_le (min_le_right _ _)⟩) atQ
   exact eq.symm ▸ hq
 · intro mem
   refine ⟨min (axisGap f p.1 r) (axisGap g p.2 u),lt_min gx gy,?_⟩
   intro x hx y hy
   exact Set.mem_iUnion₂.mpr ⟨incident p r u,mem,interior_subset
     (inward ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩ ⟨hy.1,hy.2.trans_le (min_le_right _ _)⟩)⟩
lemma zdM {f g:ℤ→ℝ} (_hf:StrictMono f) (_hg:StrictMono g)
   (W:Finset Site) {z:Point× Bool} (hz:z∈corners (mosaic f g W)) :
   ∃ p:Site,node f g p= z.1:=by
 classical
 let e:=(Fintype.equivFin ↥W).symm
 let A (i:Fin (Fintype.card ↥W)):=square f g (e i).val
 have eq:mosaic f g W=⋃ i,boxSet (A i):=by
   ext x
   constructor
   · intro hx
     obtain ⟨p,hp,atP⟩:=Set.mem_iUnion₂.mp hx
     refine Set.mem_iUnion.mpr ⟨e.symm ⟨p,hp⟩,?_⟩
     simpa only [A,e.apply_symm_apply] using atP
   · intro hx
     obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
     exact Set.mem_iUnion₂.mpr ⟨(e i).val,(e i).property,hi⟩
 rw [eq] at hz
 obtain ⟨⟨i,hx⟩,⟨j,hy⟩⟩:=zb2 A hz
 have xx:∃ a:ℤ,f a= z.1.1:=by
   rcases hx with lo | hi
   · exact ⟨(e i).val.1,lo.symm⟩
   · exact ⟨(e i).val.1+1,hi.symm⟩
 have yy:∃ b:ℤ,g b= z.1.2:=by
   rcases hy with lo | hi
   · exact ⟨(e j).val.2,lo.symm⟩
   · exact ⟨(e j).val.2+1,hi.symm⟩
 obtain ⟨a,ha⟩:=xx
 obtain ⟨b,hb⟩:=yy
 exact ⟨(a,b),Prod.ext ha hb⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
variable {P Q:Region} {p x:Point} {r u:Bool}
lemma zf3 (sub:P⊆ Q) (inside:quadrant P p r u):quadrant Q p r u:=by
 obtain ⟨δ,pos,fill⟩:=inside
 exact ⟨δ,pos,fun a ha b hb=>sub (fill a ha b hb)⟩
lemma zbI (closed:IsClosed P) (inside:quadrant P p r u) :
   ∃ δ>0,∀ a∈Set.Icc 0 δ,∀ b∈Set.Icc 0 δ,(offset p.1 a r,offset p.2 b u)∈P:=by
 obtain ⟨δ,pos,fill⟩:=inside
 let j (z:Point):Point:=(offset p.1 z.1 r,offset p.2 z.2 u)
 have maps:Set.MapsTo j (Set.Ioo 0 δ ×ˢ Set.Ioo 0 δ) P :=
   fun z hz=>fill _ hz.1 _ hz.2
 have cont:Continuous j:=by
   cases r <;> cases u <;> simp only [j,offset,if_true,if_false,Bool.false_eq_true] <;> fun_prop
 have c:=maps.closure cont
 rw [closure_prod_eq,closure_Ioo pos.ne,closed.closure_eq] at c
 exact ⟨δ,pos,fun a ha b hb=>c (x:=(a,b)) ⟨ha,hb⟩⟩
private lemma zfk {p a d:ℝ} (ha:a∈Set.Ioo (p-d) (p+d)) :
   ∃ r:Bool,∃ t∈Set.Icc 0 d,offset p t r= a:=by
 rcases le_total p a with h|h
 · exact ⟨true,a-p,⟨sub_nonneg.mpr h,by linarith [ha.2]⟩,by simp [offset]⟩
 · exact ⟨false,p-a,⟨sub_nonneg.mpr h,by linarith [ha.1]⟩,by simp [offset]⟩
lemma zeg (closed:IsClosed P) :
   p∈interior P↔∀ r u,quadrant P p r u:=by
 constructor
 · intro hp r u
   obtain ⟨δ,pos,sub⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
   rw [←ball_prod_same p.1 p.2,Real.ball_eq_Ioo,Real.ball_eq_Ioo] at sub
   refine ⟨δ,pos,?_⟩
   intro a ha b hb
   apply sub
   constructor
   · cases r <;> simp only [offset,if_true,if_false,Bool.false_eq_true,Set.mem_Ioo] <;>
       constructor <;> linarith [ha.1,ha.2]
   · cases u <;> simp only [offset,if_true,if_false,Bool.false_eq_true,Set.mem_Ioo] <;>
       constructor <;> linarith [hb.1,hb.2]
 intro all
 choose d pos fill using fun r u=>zbI closed (all r u)
 obtain ⟨i,_,low⟩:=Finset.exists_min_image (Finset.univ:Finset (Bool× Bool))
   (fun i=>d i.1 i.2) Finset.univ_nonempty
 apply mem_interior_iff_mem_nhds.mpr
 refine Metric.mem_nhds_iff.mpr ⟨_,pos i.1 i.2,?_⟩
 rw [←ball_prod_same p.1 p.2,Real.ball_eq_Ioo,Real.ball_eq_Ioo]
 rintro ⟨a,b⟩ ⟨ha,hb⟩
 obtain ⟨r,t,ht,rfl⟩:=zfk ha
 obtain ⟨u,z,hz,rfl⟩:=zfk hb
 have le:d i.1 i.2≤ d r u:=low (r,u) (Finset.mem_univ _)
 exact fill r u _ ⟨ht.1,ht.2.trans le⟩ _ ⟨hz.1,hz.2.trans le⟩
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Spines
open  RX.Regions RX.Extensions
lemma zak {s:Segment} {x:ℝ}:along s x∈points s↔x∈Set.Icc s.lo s.hi:=by
 cases hv:s.vertical <;> simp [along,points,trace,hv]
lemma zfn {s:Segment} {p:Point} (hp:p∈points s) :
   ∃ x∈Set.Icc s.lo s.hi,along s x= p:=by
 obtain ⟨x,y⟩:=p
 cases hv:s.vertical
 · simp [points,trace,hv] at hp
   exact ⟨x,hp.1,by simp [along,hv,hp.2]⟩
 · simp [points,hv] at hp
   exact ⟨y,hp.2,by simp [along,hv,hp.1]⟩
end RP
namespace RP
lemma zdn {T:Set ℝ} (ht:IsClosed T) (h0:(0:ℝ)∉ T)
   {r:ℝ} (hr:0< r) (h:r∈T) :
   ∃ t∈Set.Ioc (0:ℝ) r,t∈T∧∀ u∈Set.Ico (0:ℝ) t,u∉ T:=by
 have compact:IsCompact (Set.Icc (0:ℝ) r∩T):=isCompact_Icc.inter_right ht
 obtain ⟨t,ht_min⟩:=compact.exists_isLeast ⟨r,⟨hr.le,le_rfl⟩,h⟩
 obtain ⟨⟨h0t,htr⟩,htT⟩:=ht_min.1
 have ht_pos:0< t:=h0t.lt_of_ne (fun e=>h0 (e.symm ▸ htT))
 refine ⟨t,⟨ht_pos,htr⟩,htT,?_⟩
 intro u hu huT
 exact hu.2.not_ge (ht_min.2 ⟨⟨hu.1,hu.2.le.trans htr⟩,huT⟩)
end RP
namespace RP
lemma zei (P:Finset (ℝ×ℝ))
   (ordered:∀ p∈P,∀ q∈P,p≠ q →
     (p.1< q.1∧p.2< q.2)∨(q.1< p.1∧q.2< p.2)) :
   ∃ f:ℝ→ℝ,StrictMono f∧Function.Surjective f ∧
     (∀ p∈P,f p.1= p.2) ∧
     ∃ S:Finset (ℝ×ℝ),∀ x:ℝ,∃ p∈S,0< p.1∧f x= p.1* x+ p.2:=by
 classical
 have translate (Q:Finset (ℝ×ℝ)) (d:ℝ) (fit:∀ p∈Q,p.1+ d= p.2) :
     ∃ f:ℝ→ℝ,StrictMono f∧Function.Surjective f ∧
       (∀ p∈Q,f p.1= p.2) ∧
       ∃ S:Finset (ℝ×ℝ),∀ x:ℝ,∃ p∈S,0< p.1∧f x= p.1* x+ p.2:=by
   refine ⟨fun x=>x+ d,fun _ _ h=>add_lt_add_left h d,?_,fit,{(1,d)},?_⟩
   · intro y
     exact ⟨y - d,sub_add_cancel y d⟩
   · intro x
     exact ⟨(1,d),Finset.mem_singleton_self _,zero_lt_one,by simp⟩
 induction P using Finset.strongInductionOn with
 | _ P ih =>
   by_cases nonempty:P.Nonempty
   · obtain ⟨p,hp,maximal⟩:=P.exists_max_image Prod.fst nonempty
     let A:=P.erase p
     have sub:A⊆ P:=Finset.erase_subset _ _
     by_cases previous:A.Nonempty
     · obtain ⟨q,hq,previousMax⟩:=A.exists_max_image Prod.fst previous
       have hqp:q.1< p.1∧q.2< p.2:=by
         have ne:=(Finset.mem_erase.mp hq).1
         exact (ordered q (sub hq) p hp ne).resolve_right
           (fun wrong=>(not_lt_of_ge (maximal q (sub hq))) wrong.1)
       obtain ⟨g,hg,onto,old,S,pieces⟩ :=
         ih A (Finset.erase_ssubset hp) (fun u hu v hv hne=>ordered u (sub hu) v (sub hv) hne)
       let m:=(p.2 - q.2) / (p.1 - q.1)
       let b:=q.2 - m* q.1
       have mpos:0< m:=div_pos (sub_pos.mpr hqp.2) (sub_pos.mpr hqp.1)
       have atQ:m* q.1+ b= q.2:=by dsimp [b]; ring
       have atP:m* p.1+ b= p.2:=by
         calc
           m* p.1+ b= m*(p.1 - q.1)+ q.2:=by dsimp [b]; ring
           _= p.2:=by
             dsimp [m]
             rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hqp.1)),sub_add_cancel]
       let f (x:ℝ):=if x≤ q.1 then g x else m* x+ b
       have affineMono:StrictMono (fun x:ℝ=>m* x+ b) :=
         fun _ _ hxy=>add_lt_add_left (mul_lt_mul_of_pos_left hxy mpos) b
       refine ⟨f,?_,?_,?_,insert (m,b) S,?_⟩
       · intro x y hxy
         by_cases hy:y≤ q.1
         · simpa only [f,if_pos hy,if_pos (hxy.le.trans hy)] using hg hxy
         · by_cases hx:x≤ q.1
           · simp only [f,if_pos hx,if_neg hy]
             calc
               g x≤ g q.1:=hg.monotone hx
               _= m* q.1+ b:=(old q hq).trans atQ.symm
               _< m* y+ b:=affineMono (lt_of_not_ge hy)
           · simpa only [f,if_neg hx,if_neg hy] using affineMono hxy
       · intro y
         by_cases hy:y≤ q.2
         · obtain ⟨x,rfl⟩:=onto y
           have hx:x≤ q.1:=by
             apply hg.le_iff_le.mp
             rwa [old q hq]
           exact ⟨x,by simp only [f,if_pos hx]⟩
         · let x:=(y - b) / m
           have value:m* x+ b= y:=by
             simp only [x]
             rw [mul_comm m,div_mul_cancel₀ _ (ne_of_gt mpos),sub_add_cancel]
           have hx:q.1< x:=by
             apply affineMono.lt_iff_lt.mp
             rw [atQ,value]
             exact lt_of_not_ge hy
           exact ⟨x,by simpa only [f,if_neg (not_le_of_gt hx)] using value⟩
       · intro r hr
         by_cases heq:r= p
         · subst r
           simpa only [f,if_neg (not_le_of_gt hqp.1)] using atP
         · have hr':r∈A:=Finset.mem_erase.mpr ⟨heq,hr⟩
           simpa only [f,if_pos (previousMax r hr')] using old r hr'
       · intro x
         by_cases hx:x≤ q.1
         · obtain ⟨r,hr,pos,value⟩:=pieces x
           exact ⟨r,Finset.mem_insert_of_mem hr,pos,by simpa only [f,if_pos hx] using value⟩
         · exact ⟨(m,b),Finset.mem_insert_self _ _,mpos,by simp only [f,if_neg hx]⟩
     · apply translate P (p.2 - p.1)
       intro r hr
       have eq:r= p:=by
         by_contra ne
         exact previous ⟨r,Finset.mem_erase.mpr ⟨ne,hr⟩⟩
       subst r
       exact add_sub_cancel p.1 p.2
   · exact translate P 0 (fun p hp=>(nonempty ⟨p,hp⟩).elim)
end RP
namespace RP
open RX.Schedules
lemma zad {f:ℝ→ℝ} (cont:Continuous f) (fin:formulas f):piecewise f:=by
 classical
 obtain ⟨S,active⟩:=fin
 let value (p:ℝ×ℝ) (x:ℝ):=p.1* x+ p.2
 have value_cont (p:ℝ×ℝ):Continuous (value p) :=
   (continuous_const.mul continuous_id).add continuous_const
 let crossing (pq:(ℝ×ℝ)×(ℝ×ℝ)) :=
   (pq.1.2 - pq.2.2) / (pq.2.1 - pq.1.1)
 let K:=(S ×ˢ S).image crossing
 refine ⟨K,?_⟩
 intro l r lr noCross
 have unique {x:ℝ} (hx:x∈Set.Ioo l r) {p q:ℝ×ℝ}
     (hp:p∈S) (hq:q∈S) (eq:value p x= value q x):p= q:=by
   by_cases slope:p.1= q.1
   · apply Prod.ext slope
     dsimp [value] at eq
     rw [slope] at eq
     linarith
   · exfalso
     apply noCross x hx
     refine Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,?_⟩
     change (p.2 - q.2) / (q.1 - p.1)= x
     apply (div_eq_iff (sub_ne_zero.mpr (Ne.symm slope))).mpr
     dsimp [value] at eq
     nlinarith
 obtain ⟨x,hx⟩:=Set.nonempty_Ioo.mpr lr
 obtain ⟨p,hp,slope,hxp⟩:=active x
 let U:={y | f y= value p y}
 let V:=⋃ q∈S.erase p,{y | f y= value q y}
 have closedU:IsClosed U:=isClosed_eq cont (value_cont p)
 have closedV:IsClosed V:=isClosed_biUnion_finset (fun q _=>isClosed_eq cont (value_cont q))
 have cover:Set.Ioo l r⊆ U∪V:=by
   intro y _
   obtain ⟨q,hq,_,eq⟩:=active y
   by_cases same:q= p
   · subst q
     exact Or.inl eq
   · exact Or.inr (Set.mem_iUnion₂.mpr ⟨q,Finset.mem_erase.mpr ⟨same,hq⟩,eq⟩)
 have fixed:Set.EqOn f (value p) (Set.Ioo l r):=by
   intro y hy
   by_contra h
   have hyV:y∈V:=(cover hy).resolve_left h
   obtain ⟨z,hz,hzU,hzV⟩:=isPreconnected_closed_iff.mp isPreconnected_Ioo
     U V closedU closedV cover ⟨x,hx,hxp⟩ ⟨y,hy,hyV⟩
   obtain ⟨q,hq,eq⟩:=Set.mem_iUnion₂.mp hzV
   obtain ⟨different,member⟩:=Finset.mem_erase.mp hq
   exact different (unique hz hp member (hzU.symm.trans eq)).symm
 have endpoint:=fixed.closure cont (value_cont p)
 rw [closure_Ioo lr.ne] at endpoint
 exact ⟨p.1,p.2,slope,endpoint⟩
end RP
namespace RP
lemma zdE {a b:ℝ} (ab:a< b) {G:Set ℝ} (fin:G.Finite)
   (sub:G⊆ Set.Ioo a b) :
   ∃ I:Set (ℝ×ℝ),I.Finite∧I.ncard≤ G.ncard+1 ∧
     (∀ z∈I,a≤ z.1∧z.1< z.2∧z.2≤ b∧z.1∈insert a G ∧
       z.2∈insert b G∧Disjoint (Set.Ioo z.1 z.2) G) ∧
     (∀ z∈I,∀ w∈I,z≠ w→ z.2≤ w.1∨w.2≤ z.1) ∧
     (∀ t∈Set.Icc a b,∃ z∈I,t∈Set.Icc z.1 z.2) ∧
     (∀ {α:Type} (R:ℝ→ℝ→ Set α),
       (∀ u v w:ℝ,a≤ u→ u≤ v→ v≤ w→ w≤ b→ R u v∪R v w= R u w) →
       (⋃ z∈I,R z.1 z.2)= R a b):=by
 rcases G.eq_empty_or_nonempty with empty | some
 · subst G
   refine ⟨{(a,b)},Set.finite_singleton _,by simp,?_,?_,?_,?_⟩
   · intro z hz
     obtain rfl:=Set.mem_singleton_iff.mp hz
     exact ⟨le_rfl,ab,le_rfl,Set.mem_insert _ _,Set.mem_insert _ _,disjoint_bot_right⟩
   · intro z hz w hw ne
     obtain rfl:=Set.mem_singleton_iff.mp hz
     obtain rfl:=Set.mem_singleton_iff.mp hw
     exact (ne rfl).elim
   · exact fun t ht=>⟨(a,b),Set.mem_singleton _,ht⟩
   · intro α R _
     simp
 · obtain ⟨c,hc,least⟩:=Set.exists_min_image G id fin some
   have ac:a< c:=(sub hc).1
   have cb:c< b:=(sub hc).2
   let H:=G \ {c}
   have subH:H⊆ Set.Ioo c b:=by
     intro x hx
     exact ⟨lt_of_le_of_ne (least x hx.1) (Ne.symm (Set.notMem_singleton_iff.mp hx.2)),
       (sub hx.1).2⟩
   have countH:H.ncard+1= G.ncard:=Set.ncard_sdiff_singleton_add_one hc fin
   obtain ⟨J,finJ,countJ,validJ,apartJ,coverJ,unionJ⟩ :=
     zdE cb (G:=H) fin.sdiff subH
   refine ⟨insert (a,c) J,finJ.insert _,?_,?_,?_,?_,?_⟩
   · calc
       (insert (a,c) J).ncard≤ J.ncard+1:=Set.ncard_insert_le _ _
       _≤ G.ncard+1:=Nat.add_le_add_right (countH ▸ countJ) _
   · intro z hz
     rcases Set.mem_insert_iff.mp hz with rfl | hz
     · refine ⟨le_rfl,ac,cb.le,Set.mem_insert _ _,Set.mem_insert_of_mem _ hc,?_⟩
       exact Set.disjoint_left.mpr fun _ h hx=>(not_lt_of_ge (least _ hx)) h.2
     · obtain ⟨cz,zw,wb,low,high,gap⟩:=validJ z hz
       refine ⟨ac.le.trans cz,zw,wb,?_,?_,?_⟩
       · rcases Set.mem_insert_iff.mp low with eq | mem
         · exact Set.mem_insert_of_mem _ (eq ▸ hc)
         · exact Set.mem_insert_of_mem _ mem.1
       · rcases Set.mem_insert_iff.mp high with eq | mem
         · exact Set.mem_insert_iff.mpr (Or.inl eq)
         · exact Set.mem_insert_of_mem _ mem.1
       · apply Set.disjoint_left.mpr
         intro x hx hxG
         have nc:x∉({c}:Set ℝ) :=
           Set.notMem_singleton_iff.mpr (ne_of_gt (cz.trans_lt hx.1))
         exact Set.disjoint_left.mp gap hx ⟨hxG,nc⟩
   · intro z hz w hw ne
     rcases Set.mem_insert_iff.mp hz with rfl | hz
     · rcases Set.mem_insert_iff.mp hw with rfl | hw
       · exact (ne rfl).elim
       · exact Or.inl (validJ w hw).1
     · rcases Set.mem_insert_iff.mp hw with rfl | hw
       · exact Or.inr (validJ z hz).1
       · exact apartJ z hz w hw ne
   · intro t ht
     by_cases tc:t≤ c
     · exact ⟨(a,c),Set.mem_insert _ _,⟨ht.1,tc⟩⟩
     · obtain ⟨z,hz,middle⟩:=coverJ t ⟨(lt_of_not_ge tc).le,ht.2⟩
       exact ⟨z,Set.mem_insert_of_mem _ hz,middle⟩
   · intro α R glue
     have tail:=unionJ R (fun u v w cu uv vw wb=>glue u v w (ac.le.trans cu) uv vw wb)
     rw [Set.biUnion_insert,tail]
     exact glue a c b le_rfl ac.le cb.le le_rfl
termination_by G.ncard
decreasing_by
 change H.ncard< G.ncard
 omega
end RP
namespace RP
open RX.Definitions RX.Regions
open scoped Classical
lemma zgp {P:Region} (h:IsRegion P):IsClosed P:=by
 obtain ⟨k,boxes,_,rfl⟩:=h
 exact isClosed_iUnion_of_finite fun i =>
   isClosed_Icc.prod isClosed_Icc
lemma zgn {P:Region} (h:IsRegion P):closure (interior P)= P:=by
 have sub:=closure_minimal interior_subset (zgp h)
 refine Set.Subset.antisymm sub ?_
 obtain ⟨k,boxes,properBoxes,rfl⟩:=h
 intro p hp
 obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hp
 have subBox:boxSet (boxes i)⊆⋃ j,boxSet (boxes j) :=
   Set.subset_iUnion (fun j=>boxSet (boxes j)) i
 have eq:closure (interior (boxSet (boxes i)))= boxSet (boxes i):=by
   rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc,closure_prod_eq,
     closure_Ioo (properBoxes i).1.ne,closure_Ioo (properBoxes i).2.ne]
 exact closure_mono (interior_mono subBox) (eq.symm ▸ hi)
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
variable {f g:ℤ→ℝ} {P:Region}
lemma zfR (hf:StrictMono f) (hg:StrictMono g) (p:Site) :
   proper (square f g p) :=
 ⟨hf (lt_add_one _),hg (lt_add_one _)⟩
lemma zbh {Q:Box ℝ} (h:proper Q):closure (interior (boxSet Q))= boxSet Q:=by
 rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc,closure_prod_eq,
   closure_Ioo h.1.ne,closure_Ioo h.2.ne]
lemma zbg {Q:Box ℝ} (h:proper Q):(interior (boxSet Q)).Nonempty:=by
 rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
 exact (Set.nonempty_Ioo.mpr h.1).prod (Set.nonempty_Ioo.mpr h.2)
lemma zdk {α:Type*} (W:Finset α) (R:α→ Box ℝ)
   (reg:∀ i∈W,proper (R i)):IsRegion (⋃ i∈W,boxSet (R i)):=by
 let e:=(Fintype.equivFin ↥W).symm
 refine ⟨_,fun j=>R (e j).val,fun j=>reg _ (e j).property,?_⟩
 ext x
 constructor
 · intro hx
   obtain ⟨i,hi,hx⟩:=Set.mem_iUnion₂.mp hx
   exact Set.mem_iUnion.mpr ⟨e.symm ⟨i,hi⟩,by simpa only [Equiv.apply_symm_apply] using hx⟩
 · intro hx
   obtain ⟨j,hx⟩:=Set.mem_iUnion.mp hx
   exact Set.mem_iUnion₂.mpr ⟨_,(e j).property,hx⟩
lemma ze3 (hf:StrictMono f) (hg:StrictMono g) (W:Finset Site) :
   IsRegion (mosaic f g W) :=
 zdk W (square f g) (fun p _=>zfR hf hg p)
lemma zd7 (hf:StrictMono f) (hg:StrictMono g)
   {W:Finset Site} {p:Site} {x:Point} (hx:x∈interior (mosaic f g W))
   (hit:x∈boxSet (square f g p)):p∈W:=by
 rw [←zbh (zfR hf hg p)] at hit
 obtain ⟨y,hy,inCell⟩:=mem_closure_iff.mp hit _ isOpen_interior hx
 obtain ⟨q,hq,inside⟩:=Set.mem_iUnion₂.mp (interior_subset hy)
 exact (zhs hf hg inCell inside).symm ▸ hq
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
lemma zgo {P:Region} (reg:IsRegion P) (p:Point) :
   ∃ (f g:ℤ→ℝ) (W:Finset Site) (z:Site),
     StrictMono f∧StrictMono g∧mosaic f g W= P∧node f g z= p:=by
 obtain ⟨n,R,sizes,description⟩:=reg
 let ends (I:Fin n→ AxisInterval ℝ) :=
   (Finset.univ.image fun i=>(I i).lo)∪(Finset.univ.image fun i=>(I i).hi)
 have endpoints (I:Fin n→ AxisInterval ℝ) (i:Fin n) :
     (I i).lo∈ends I∧(I i).hi∈ends I :=
   ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
     Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
 obtain ⟨f,hf,mapX⟩:=zdI (insert p.1 (ends fun i=>(R i).x))
 obtain ⟨g,hg,mapY⟩:=zdI (insert p.2 (ends fun i=>(R i).y))
 obtain ⟨a,ha⟩:=mapX p.1 (Finset.mem_insert_self _ _)
 obtain ⟨b,hb⟩:=mapY p.2 (Finset.mem_insert_self _ _)
 choose l hl using fun i=>mapX _ (Finset.mem_insert_of_mem (endpoints (fun j=>(R j).x) i).1)
 choose r hr using fun i=>mapX _ (Finset.mem_insert_of_mem (endpoints (fun j=>(R j).x) i).2)
 choose u hu using fun i=>mapY _ (Finset.mem_insert_of_mem (endpoints (fun j=>(R j).y) i).1)
 choose v hv using fun i=>mapY _ (Finset.mem_insert_of_mem (endpoints (fun j=>(R j).y) i).2)
 let cells (i:Fin n):=(Finset.Ico (l i) (r i)).product (Finset.Ico (u i) (v i))
 have each (i:Fin n):mosaic f g (cells i)= boxSet (R i):=by
   have lr:l i< r i:=hf.lt_iff_lt.mp (by rw [hl i,hr i]; exact (sizes i).1)
   have uv:u i< v i:=hg.lt_iff_lt.mp (by rw [hu i,hv i]; exact (sizes i).2)
   change mosaic f g ((Finset.Ico (l i) (r i)).product (Finset.Ico (u i) (v i)))= boxSet (R i)
   rw [zgm hf hg lr uv,hl i,hr i,hu i,hv i]
 let W:=Finset.univ.biUnion cells
 refine ⟨f,g,W,(a,b),hf,hg,?_,Prod.ext ha hb⟩
 rw [description]
 ext x
 constructor
 · intro hx
   obtain ⟨z,hz,own⟩:=Set.mem_iUnion₂.mp hx
   obtain ⟨i,_,hzi⟩:=Finset.mem_biUnion.mp hz
   have mem:x∈mosaic f g (cells i):=Set.mem_iUnion₂.mpr ⟨z,hzi,own⟩
   exact Set.mem_iUnion.mpr ⟨i,each i ▸ mem⟩
 · intro hx
   obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
   have mem:x∈mosaic f g (cells i):=(each i).symm ▸ hi
   obtain ⟨z,hz,own⟩:=Set.mem_iUnion₂.mp mem
   exact Set.mem_iUnion₂.mpr ⟨z,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩,own⟩
private lemma zds {ι:Type*} (W:Finset ι) (key:ι→ℤ) (L R:ℤ→ι)
   (keyL:∀ i,key (L i)= i) (keyR:∀ i,key (R i)= i)
   {i:ℤ} (different:¬ (L i∈W↔R i∈W)) :
   ∃ j,¬ (L j∈W↔R j∈W)∧(L (j-1)∈W↔R (j-1)∈W):=by
 let J:=(W.image key).filter (fun j=>¬ (L j∈W↔R j∈W))
 have recognized (j:ℤ) (diff:¬ (L j∈W↔R j∈W)):j∈J:=by
   apply Finset.mem_filter.mpr
   refine ⟨?_,diff⟩
   by_cases inL:L j∈W
   · exact Finset.mem_image.mpr ⟨L j,inL,keyL j⟩
   · have inR:R j∈W:=by
       by_contra outR
       exact diff (iff_of_false inL outR)
     exact Finset.mem_image.mpr ⟨R j,inR,keyR j⟩
 let j:=J.min' ⟨i,recognized i different⟩
 have hj:j∈J:=J.min'_mem _
 refine ⟨j,(Finset.mem_filter.mp hj).2,?_⟩
 by_contra diff
 have impossible:=J.min'_le (j-1) (recognized (j-1) diff)
 change j≤ j-1 at impossible
 omega
private lemma ze2 {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (a b:ℤ) :
   let P:=mosaic f g W
   let p:=node f g (a,b)
   ((∃ u,¬ (quadrant P p true u↔quadrant P p false u))→∃ z∈corners P,z.1.1= p.1) ∧
   ((∃ r,¬ (quadrant P p r true↔quadrant P p r false))→∃ z∈corners P,z.1.2= p.2):=by
 dsimp only
 have occupancy (i j:ℤ) (r u:Bool) :
     quadrant (mosaic f g W) (node f g (i,j)) r u ↔
       ((if r then i else i-1),(if u then j else j-1))∈W :=
   zbq hf hg W (i,j) r u
 constructor
 · rintro ⟨u,diff⟩
   rw [occupancy,occupancy] at diff
   have varies:¬ ((a,(if u then b else b-1))∈W↔(a-1,(if u then b else b-1))∈W):=by
     simpa only [if_true,Bool.false_eq_true,if_false] using diff
   obtain ⟨j,above,below⟩ :=
     zds W Prod.snd (fun j=>(a,j)) (fun j=>(a-1,j)) (fun _=>rfl) (fun _=>rfl) varies
   refine ⟨(node f g (a,j),false),?_,rfl⟩
   simp only [corners,Set.mem_ofPred_eq,occupancy,Bool.false_eq_true,if_false,if_true,true_and]
   tauto
 · rintro ⟨r,diff⟩
   rw [occupancy,occupancy] at diff
   have varies:¬ (((if r then a else a-1),b)∈W↔((if r then a else a-1),b-1)∈W):=by
     simpa only [if_true,Bool.false_eq_true,if_false] using diff
   obtain ⟨i,right,left⟩ :=
     zds W Prod.fst (fun i=>(i,b)) (fun i=>(i,b-1)) (fun _=>rfl) (fun _=>rfl) varies
   refine ⟨(node f g (i,b),false),?_,rfl⟩
   simp only [corners,Set.mem_ofPred_eq,occupancy,Bool.false_eq_true,if_false,if_true,true_and]
   tauto
lemma zbX {P:Region} (reg:IsRegion P) (p:Point) :
   ((∃ u,¬ (quadrant P p true u↔quadrant P p false u))→∃ z∈corners P,z.1.1= p.1) ∧
   ((∃ r,¬ (quadrant P p r true↔quadrant P p r false))→∃ z∈corners P,z.1.2= p.2):=by
 obtain ⟨f,g,W,⟨a,b⟩,hf,hg,eqP,eqp⟩:=zgo reg p
 rw [←eqP,←eqp]
 exact ze2 hf hg W a b
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Regions RX.CellGrid
open scoped Classical
private def cellGap (f:ℤ→ℝ) (i:ℤ) (r:Bool):ℝ :=
 if r then f (i+1) - f i else f i - f (i-1)
private lemma zbo {f:ℤ→ℝ} (hf:StrictMono f) (i:ℤ) (r:Bool) :
   0< cellGap f i r:=by
 cases r <;> exact sub_pos.mpr (hf (by omega))
private lemma zbn {f:ℤ→ℝ} {i:ℤ} {r:Bool} {t:ℝ}
   (ht:t∈Set.Ioo 0 (cellGap f i r)) :
   offset (f i) t r ∈
     Set.Ioo (f (if r then i else i-1)) (f ((if r then i else i-1)+1)):=by
 obtain ⟨pos,room⟩:=ht
 cases r <;>
   simp only [cellGap,offset,Bool.false_eq_true,if_false,if_true,
     sub_add_cancel,Set.mem_Ioo] at room ⊢ <;> constructor <;> linarith
lemma zf2 {P:Region} (reg:IsRegion P) (p:Point) (r u:Bool) :
   ∃ δ>0,∀ x∈Set.Ioo 0 δ,∀ y∈Set.Ioo 0 δ,
     ((offset p.1 x r,offset p.2 y u)∈interior P↔quadrant P p r u) ∧
     ((offset p.1 x r,offset p.2 y u)∈P↔quadrant P p r u):=by
 obtain ⟨f,g,W,z,hf,hg,eqP,eqp⟩:=zgo reg p
 rw [←eqP,←eqp]
 let d:=min (cellGap f z.1 r) (cellGap g z.2 u)
 refine ⟨d,lt_min (zbo hf z.1 r) (zbo hg z.2 u),?_⟩
 intro x hx y hy
 let w:Point:=(offset (node f g z).1 x r,offset (node f g z).2 y u)
 have inside:w∈interior (boxSet (square f g (incident z r u))):=by
   rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
   exact ⟨zbn ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩,
     zbn ⟨hy.1,hy.2.trans_le (min_le_right _ _)⟩⟩
 have fromP:w∈mosaic f g W→ quadrant (mosaic f g W) (node f g z) r u:=by
   intro mem
   obtain ⟨j,hj,inBox⟩:=Set.mem_iUnion₂.mp mem
   have same:=zhs hf hg inside inBox
   exact (zbq hf hg W z r u).mpr (same.symm ▸ hj)
 have toInterior:quadrant (mosaic f g W) (node f g z) r u→ w∈interior (mosaic f g W):=by
   intro q
   have sub:boxSet (square f g (incident z r u))⊆ mosaic f g W :=
     fun _ h=>Set.mem_iUnion₂.mpr ⟨_,(zbq hf hg W z r u).mp q,h⟩
   exact interior_mono sub inside
 exact ⟨⟨fun h=>fromP (interior_subset h),toInterior⟩,
   ⟨fromP,fun h=>interior_subset (toInterior h)⟩⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open scoped Classical
lemma zbi (H:Box ℝ):sides (boxSet H)≤8:=by
 let X:Finset ℝ:={H.x.lo,H.x.hi}
 let Y:Finset ℝ:={H.y.lo,H.y.hi}
 have xSize:X.card≤2:=(Finset.card_insert_le _ _).trans (by simp)
 have ySize:Y.card≤2:=(Finset.card_insert_le _ _).trans (by simp)
 let R (_:Fin 1):=H
 have xy:sides (boxSet H)≤ X.card* Y.card*2:=by
   have eq:(⋃ i,boxSet (R i))= boxSet H:=by
     apply Set.Subset.antisymm
     · intro x hx
       obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
       exact hi
     · exact fun _ h=>Set.mem_iUnion.mpr ⟨0,h⟩
   rw [←eq]
   exact zdJ R X Y (fun _=>by simp [R,X]) (fun _=>by simp [R,Y])
 exact xy.trans (Nat.mul_le_mul_right 2 (Nat.mul_le_mul xSize ySize))
end RP
namespace RP
open RX.Definitions RX.Regions RX.CellGrid
open RX.Spines RX.Extensions
open scoped Classical
lemma ze4 {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (U V:Finset Site):mosaic f g U⊆ mosaic f g V↔U⊆ V:=by
 constructor
 · intro sub i hi
   obtain ⟨x,hx⟩:=zbg (zfR hf hg i)
   have hit:x∈mosaic f g V:=sub (Set.mem_iUnion₂.mpr ⟨i,hi,interior_subset hx⟩)
   obtain ⟨j,hj,hx'⟩:=Set.mem_iUnion₂.mp hit
   exact (zhs hf hg hx hx').symm ▸ hj
 · intro sub x hx
   obtain ⟨i,hi,hx⟩:=Set.mem_iUnion₂.mp hx
   exact Set.mem_iUnion₂.mpr ⟨i,sub hi,hx⟩
end RP
namespace RP
open RX.Schedules
private lemma zhI (g:ℝ ≃o ℝ) (aff:formulas g) {a b:ℝ}
   (ab:a≤ b) :
   ∃ h:ℝ ≃o ℝ,formulas h∧(∀ x∈Set.Icc a b,h x= g x) ∧
     (∀ x≤ a,h x= x+(g a - a))∧(∀ x≥ b,h x= x+(g b - b)):=by
 classical
 let h (x:ℝ):=if x< a then x+(g a - a) else if b< x then x+(g b - b) else g x
 have mid (x:ℝ) (hx:x∈Set.Icc a b):h x= g x:=by
   simp only [h,if_neg hx.1.not_gt,if_neg hx.2.not_gt]
 have left (x:ℝ) (hx:x≤ a):h x= x+(g a - a):=by
   rcases hx.lt_or_eq with lt | eq
   · simp only [h,if_pos lt]
   · subst x
     rw [mid a ⟨le_rfl,ab⟩,add_sub_cancel a (g a)]
 have right (x:ℝ) (hx:b≤ x):h x= x+(g b - b):=by
   rcases hx.lt_or_eq with lt | rfl
   · simp only [h,if_neg (ab.trans lt.le).not_gt,if_pos lt]
   · rw [mid b ⟨ab,le_rfl⟩,add_sub_cancel b (g b)]
 have leftMono:StrictMonoOn h (Set.Iic a):=by
   intro x hx y hy xy
   rw [left x hx,left y hy]
   linarith
 have midMono:StrictMonoOn h (Set.Icc a b):=by
   intro x hx y hy xy
   rw [mid x hx,mid y hy]
   exact g.strictMono xy
 have rightMono:StrictMonoOn h (Set.Ici b):=by
   intro x hx y hy xy
   rw [right x hx,right y hy]
   linarith
 have join:Set.Iic a∪Set.Icc a b= Set.Iic b:=by
   ext x
   change (x≤ a∨a≤ x∧x≤ b)↔x≤ b
   exact ⟨fun h=>h.elim (fun xa=>xa.trans ab) And.right,
     fun xb=>(le_total x a).imp_right fun ax=>⟨ax,xb⟩⟩
 have mono:StrictMono h:=by
   have lower:=leftMono.union midMono isGreatest_Iic (isLeast_Icc ab)
   rw [join] at lower
   exact lower.Iic_union_Ici rightMono
 have onto:Function.Surjective h:=by
   intro y
   by_cases early:y< g a
   · refine ⟨y - (g a - a),(left _ (by linarith)).trans (sub_add_cancel _ _)⟩
   by_cases late:g b< y
   · refine ⟨y - (g b - b),(right _ (by linarith)).trans (sub_add_cancel _ _)⟩
   obtain ⟨x,rfl⟩:=g.surjective y
   exact ⟨x,mid x ⟨g.le_iff_le.mp (le_of_not_gt early),g.le_iff_le.mp (le_of_not_gt late)⟩⟩
 let o:=StrictMono.orderIsoOfSurjective h mono onto
 refine ⟨o,?_,mid,left,right⟩
 obtain ⟨R,each⟩:=aff
 refine ⟨insert (1,g a - a) (insert (1,g b - b) R),?_⟩
 intro t
 rcases lt_or_ge t a with early | al
 · exact ⟨(1,g a - a),Finset.mem_insert_self _ _,one_ne_zero,
     by change h t=1* t+(g a - a); rw [one_mul]; exact left t early.le⟩
 rcases lt_or_ge b t with late | ub
 · exact ⟨(1,g b - b),Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),one_ne_zero,
     by change h t=1* t+(g b - b); rw [one_mul]; exact right t late.le⟩
 obtain ⟨p,hp,nonzero,eq⟩:=each t
 exact ⟨p,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp),nonzero,
   (mid t ⟨al,ub⟩).trans eq⟩
lemma zdj (X:Finset ℝ) (f:ℝ→ℝ)
   (ordered:StrictMonoOn f (X:Set ℝ)) :
   ∃ g:ℝ ≃o ℝ,(∀ x∈X,g x= f x)∧formulas g ∧
     ∃ c d:ℝ,(∀ x,(∀ y∈X,x≤ y)→ g x= x+ c) ∧
       ∀ x,(∀ y∈X,y≤ x)→ g x= x+ d:=by
 classical
 let P:=X.image (fun x=>(x,f x))
 have sorted:∀ p∈P,∀ q∈P,p≠ q →
     (p.1< q.1∧p.2< q.2)∨(q.1< p.1∧q.2< p.2):=by
   intro p hp q hq diff
   obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
   obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hq
   have ne:x≠ y:=fun e=>diff (e ▸ rfl)
   exact (lt_or_gt_of_ne ne).imp (fun xy=>⟨xy,ordered hx hy xy⟩)
     (fun yx=>⟨yx,ordered hy hx yx⟩)
 obtain ⟨j,mono,onto,fit,R,each⟩:=zei P sorted
 let g:=StrictMono.orderIsoOfSurjective j mono onto
 have atSamples (x:ℝ) (hx:x∈X):g x= f x :=
   fit (x,f x) (Finset.mem_image_of_mem _ hx)
 have aff:formulas g:=by
   refine ⟨R,?_⟩
   intro x
   exact (each x).imp fun p hp=>⟨hp.1,hp.2.1.ne',hp.2.2⟩
 by_cases some:X.Nonempty
 · obtain ⟨a,ha,smallest⟩:=X.exists_min_image id some
   obtain ⟨b,hb,largest⟩:=X.exists_max_image id some
   obtain ⟨h,affh,same,left,right⟩:=zhI g aff (smallest b hb)
   refine ⟨h,fun x hx=>(same x ⟨smallest x hx,largest x hx⟩).trans (atSamples x hx),
     affh,g a - a,g b - b,?_,?_⟩
   · exact fun x lower=>left x (lower a ha)
   · exact fun x upper=>right x (upper b hb)
 · refine ⟨OrderIso.refl ℝ,fun x hx=>(some ⟨x,hx⟩).elim,?_,0,0,?_,?_⟩
   · exact ⟨{(1,0)},fun t=>⟨(1,0),Finset.mem_singleton_self _,one_ne_zero,by simp⟩⟩
   · simp
   · simp
end RP
namespace RP
open RX.Definitions RX.Regions RX.Schedules
open RX.Ranking
noncomputable def axisMap (g h:ℝ ≃o ℝ):Point ≃ₜ Point :=
 g.toHomeomorph.prodCongr h.toHomeomorph
@[simp] theorem axisMap_apply (g h : ℝ ≃o ℝ) (z : Point) :
    axisMap g h z = (g z.1, h z.2) :=
  rfl
@[simp] theorem axisMap_symm_apply (g h : ℝ ≃o ℝ) (z : Point) :
    (axisMap g h).symm z = (g.symm z.1, h.symm z.2) :=
  rfl
private lemma zaK (g h:ℝ ≃o ℝ) (P:Region) :
   axisMap g.symm h.symm '' (axisMap g h '' P)= P:=by
 rw [Set.image_image]
 simp
lemma zaJ (g h:ℝ ≃o ℝ) (P:Region) :
   axisMap g h '' interior P= interior (axisMap g h '' P) :=
 (axisMap g h).image_interior P
lemma zaI (g h:ℝ ≃o ℝ) (P:Region) :
   axisMap g h '' frontier P= frontier (axisMap g h '' P) :=
 (axisMap g h).image_frontier P
lemma zaD (g h:ℝ ≃o ℝ) (A:Box ℝ) :
   axisMap g h '' boxSet A =
     boxSet ⟨⟨g A.x.lo,g A.x.hi⟩,⟨h A.y.lo,h A.y.hi⟩⟩:=by
 ext p
 constructor
 · rintro ⟨z,⟨hx,hy⟩,rfl⟩
   exact ⟨⟨g.monotone hx.1,g.monotone hx.2⟩,⟨h.monotone hy.1,h.monotone hy.2⟩⟩
 · rintro ⟨hx,hy⟩
   refine ⟨(axisMap g h).symm p,?_,(axisMap g h).apply_symm_apply p⟩
   exact ⟨⟨g.le_iff_le.mp (by simpa using hx.1),g.le_iff_le.mp (by simpa using hx.2)⟩,
     ⟨h.le_iff_le.mp (by simpa using hy.1),h.le_iff_le.mp (by simpa using hy.2)⟩⟩
private lemma zaP (g h:ℝ ≃o ℝ) {P:Region} (reg:IsRegion P) :
   IsRegion (axisMap g h '' P):=by
 obtain ⟨k,A,properA,rfl⟩:=reg
 refine ⟨k,fun i=>⟨⟨g (A i).x.lo,g (A i).x.hi⟩,⟨h (A i).y.lo,h (A i).y.hi⟩⟩,
   fun i=>⟨g.strictMono (properA i).1,h.strictMono (properA i).2⟩,?_⟩
 rw [Set.image_iUnion]
 exact Set.iUnion_congr fun i=>zaD g h (A i)
lemma zaQ (g h:ℝ ≃o ℝ) (P:Region) :
   IsRegion (axisMap g h '' P)↔IsRegion P:=by
 constructor
 · intro reg
   simpa only [zaK] using zaP g.symm h.symm reg
 · exact zaP g h
private lemma zfj (g:ℝ ≃o ℝ) (p:ℝ) (d:Bool)
   {δ:ℝ} (pos:0<δ) :
   ∃ η:ℝ,0<η∧∀ t∈Set.Ioo 0 η,∃ u∈Set.Ioo 0 δ,
     g (offset p u d)= offset (g p) t d:=by
 cases d
 · refine ⟨g p - g (p - δ),sub_pos.mpr (g.strictMono (sub_lt_self _ pos)),?_⟩
   intro t ht
   let x:=g.symm (g p - t)
   have value:g x= g p - t:=g.apply_symm_apply _
   have lt:x< p:=g.lt_iff_lt.mp (by rw [value]; linarith [ht.1])
   have gt:p - δ< x:=g.lt_iff_lt.mp (by rw [value]; linarith [ht.2])
   refine ⟨p - x,⟨sub_pos.mpr lt,by linarith⟩,?_⟩
   simpa only [offset,Bool.false_eq_true,if_false,sub_sub_cancel] using value
 · refine ⟨g (p+δ) - g p,sub_pos.mpr (g.strictMono (lt_add_of_pos_right _ pos)),?_⟩
   intro t ht
   let x:=g.symm (g p+ t)
   have value:g x= g p+ t:=g.apply_symm_apply _
   have lt:x< p+δ:=g.lt_iff_lt.mp (by rw [value]; linarith [ht.2])
   have gt:p< x:=g.lt_iff_lt.mp (by rw [value]; linarith [ht.1])
   refine ⟨x - p,⟨sub_pos.mpr gt,by linarith⟩,?_⟩
   simpa only [offset,if_true,add_sub_cancel] using value
private lemma zaN (g h:ℝ ≃o ℝ) {P:Region} {p:Point}
   {right up:Bool} (q:quadrant P p right up) :
   quadrant (axisMap g h '' P) (axisMap g h p) right up:=by
 obtain ⟨δ,pos,grab⟩:=q
 obtain ⟨η,ηpos,xpull⟩:=zfj g p.1 right pos
 obtain ⟨θ,θpos,ypull⟩:=zfj h p.2 up pos
 refine ⟨min η θ,lt_min ηpos θpos,?_⟩
 intro x hx y hy
 obtain ⟨u,hu,eqx⟩:=xpull x ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
 obtain ⟨v,hv,eqy⟩:=ypull y ⟨hy.1,hy.2.trans_le (min_le_right _ _)⟩
 exact ⟨_,grab u hu v hv,Prod.ext eqx eqy⟩
lemma zaO (g h:ℝ ≃o ℝ) (P:Region) (p:Point) (right up:Bool) :
   quadrant (axisMap g h '' P) (axisMap g h p) right up↔quadrant P p right up:=by
 constructor
 · intro q
   have back:=zaN g.symm h.symm q
   rw [zaK] at back
   simpa using back
 · exact zaN g h
lemma zaG (g h:ℝ ≃o ℝ) (P:Region) :
   corners (axisMap g h '' P)=(fun z:Point× Bool=>(axisMap g h z.1,z.2)) '' corners P:=by
 have pointwise (z:Point× Bool) :
     (axisMap g h z.1,z.2)∈corners (axisMap g h '' P)↔z∈corners P:=by
   simp only [corners,Set.mem_ofPred_eq,zaO]
 ext z
 constructor
 · intro hz
   let y:Point× Bool:=((axisMap g h).symm z.1,z.2)
   have eq:(axisMap g h y.1,y.2)= z:=Prod.ext ((axisMap g h).apply_symm_apply z.1) rfl
   exact ⟨y,(pointwise y).mp (eq.symm ▸ hz),eq⟩
 · rintro ⟨y,hy,rfl⟩
   exact (pointwise y).mpr hy
lemma zaS (g h:ℝ ≃o ℝ) (P:Region) :
   sides (axisMap g h '' P)= sides P:=by
 rw [sides,sides,zaG,Set.ncard_image_of_injective]
 intro z w eq
 have same:(axisMap g h z.1,z.2)=(axisMap g h w.1,w.2):=eq
 have second:=congrArg (fun p:Point× Bool=>p.2) same
 exact Prod.ext ((axisMap g h).injective (congrArg Prod.fst same)) second
lemma zaH (g h:ℝ ≃o ℝ) (P:Region) :
   IsDisk (axisMap g h '' P)↔IsDisk P:=by
 have forward (u v:ℝ ≃o ℝ) (Q:Region) (disk:IsDisk Q) :
     IsDisk (axisMap u v '' Q):=by
   obtain ⟨reg,γ,cont,close,inj,exactFrontier⟩:=disk
   refine ⟨(zaQ u v Q).mpr reg,axisMap u v∘γ,
     (axisMap u v).continuous.comp_continuousOn cont,congrArg (axisMap u v) close,?_,?_⟩
   · exact fun _ hx _ hy eq=>inj hx hy ((axisMap u v).injective eq)
   · calc
       (axisMap u v∘γ) '' Set.Icc 0 1= axisMap u v '' (γ '' Set.Icc 0 1) :=
         (Set.image_image (axisMap u v) γ (Set.Icc (0:ℝ) 1)).symm
       _= frontier (axisMap u v '' Q):=by rw [exactFrontier,zaI]
 exact ⟨fun disk=>by simpa only [zaK] using forward g.symm h.symm _ disk,
   forward g h P⟩
end RP
namespace RP
open RX.Definitions RX.Regions
open    RX.Spines
open scoped Classical
lemma zbJ {V:Finset Region} {K:Region} (conn:IsPreconnected K)
   (ne:K.Nonempty) (apart:(V:Set Region).PairwiseDisjoint interior)
   (full:∀ p∈K,∃ T∈V,p∈interior T) :
   ∃! T,T∈V∧K⊆ interior T:=by
 obtain ⟨p,hp⟩:=ne
 obtain ⟨T,hT,inT⟩:=full p hp
 let others:Region:=⋃ Q∈V.erase T,interior Q
 have openOthers:IsOpen others:=isOpen_biUnion fun _ _=>isOpen_interior
 have separate:Disjoint (interior T) others:=by
   apply Set.disjoint_left.mpr
   intro q qT qo
   obtain ⟨Q,hQ,qQ⟩:=Set.mem_iUnion₂.mp qo
   obtain ⟨different,mem⟩:=Finset.mem_erase.mp hQ
   exact Set.disjoint_left.mp (apart hT mem different.symm) qT qQ
 have cover:K⊆ interior T∪others:=by
   intro q hq
   obtain ⟨Q,hQ,qQ⟩:=full q hq
   by_cases same:Q= T
   · exact Or.inl (same ▸ qQ)
   · exact Or.inr (Set.mem_iUnion₂.mpr ⟨Q,Finset.mem_erase.mpr ⟨same,hQ⟩,qQ⟩)
 obtain inside | outside:=conn.subset_or_subset isOpen_interior openOthers separate cover
 · refine ⟨T,⟨hT,inside⟩,?_⟩
   rintro Q ⟨hQ,allQ⟩
   by_contra different
   exact Set.disjoint_left.mp (apart hQ hT different) (allQ hp) inT
 · exact (Set.disjoint_left.mp separate inT (outside hp)).elim
end RP
namespace RP
open RX.Definitions RX.Regions RX.SegmentTrees
lemma zaU {W:ℕ} {P:Region} {V:Set Region}
   (g h:ℝ ≃o ℝ) (t:RegionTree W P V) :
   RegionTree W (axisMap g h '' P) ((fun Q:Region=>axisMap g h '' Q) '' V):=by
 classical
 let φ (Q:Region):Region:=axisMap g h '' Q
 have injective:Function.Injective φ:=Set.image_injective.mpr (axisMap g h).injective
 change RegionTree W (φ P) (φ '' V)
 induction t with
 | leaf P reg budget =>
   rw [Set.image_singleton]
   exact .leaf _ ((zaQ g h P).mpr reg) ((zaS g h P).symm ▸ budget)
 | split P children V reg ne cover apart budget _ ih =>
   let children':=children.image φ
   let V' (Q:Region):=φ '' V (axisMap g h ⁻¹' Q)
   have atChild (Q:Region):V' (φ Q)=φ '' V Q:=by
     unfold V' φ
     rw [Set.preimage_image_eq _ (axisMap g h).injective]
   have leaves:(⋃ Q∈children',V' Q)=φ '' (⋃ Q∈children,V Q):=by
     ext R
     constructor
     · intro hR
       obtain ⟨Q,hQ,hR⟩:=Set.mem_iUnion₂.mp hR
       obtain ⟨K,hK,rfl⟩:=Finset.mem_image.mp hQ
       rw [atChild] at hR
       obtain ⟨L,hL,rfl⟩:=hR
       exact ⟨L,Set.mem_iUnion₂.mpr ⟨K,hK,hL⟩,rfl⟩
     · rintro ⟨L,hL,rfl⟩
       obtain ⟨K,hK,hL⟩:=Set.mem_iUnion₂.mp hL
       exact Set.mem_iUnion₂.mpr ⟨φ K,Finset.mem_image_of_mem _ hK,(atChild K).symm ▸
         (show φ L∈φ '' V K from ⟨L,hL,rfl⟩)⟩
   rw [←leaves]
   refine .split (φ P) children' V' ((zaQ g h P).mpr reg)
     (ne.image φ) ?_ ?_ ?_ ?_
   · change (⋃ Q∈children',Q)=φ P
     rw [←cover]
     change (⋃ Q∈children',Q)= axisMap g h '' (⋃ K∈children,K)
     rw [Set.image_iUnion₂]
     ext p
     constructor
     · intro hp
       obtain ⟨Q,hQ,hp⟩:=Set.mem_iUnion₂.mp hp
       obtain ⟨K,hK,rfl⟩:=Finset.mem_image.mp hQ
       exact Set.mem_iUnion₂.mpr ⟨K,hK,hp⟩
     · intro hp
       obtain ⟨K,hK,hp⟩:=Set.mem_iUnion₂.mp hp
       exact Set.mem_iUnion₂.mpr ⟨φ K,Finset.mem_image_of_mem _ hK,hp⟩
   · intro A hA B hB ne
     obtain ⟨C,hC,rfl⟩:=Finset.mem_image.mp hA
     obtain ⟨D,hD,rfl⟩:=Finset.mem_image.mp hB
     apply Set.disjoint_left.mpr
     intro p hp hq
     change p∈interior (axisMap g h '' C) at hp
     change p∈interior (axisMap g h '' D) at hq
     rw [←zaJ] at hp hq
     obtain ⟨x,hx,rfl⟩:=hp
     obtain ⟨y,hy,same⟩:=hq
     have eq:y= x:=(axisMap g h).injective same
     exact Set.disjoint_left.mp (apart hC hD (fun e=>ne (congrArg φ e))) hx (eq ▸ hy)
   · change sides (axisMap g h '' P)+(∑ Q∈children.image φ,sides Q)≤ W
     rw [zaS,Finset.sum_image (fun _ _ _ _ eq=>injective eq)]
     simpa only [φ,zaS] using budget
   · intro Q hQ
     obtain ⟨K,hK,rfl⟩:=Finset.mem_image.mp hQ
     rw [atChild]
     exact ih K hK
end RP
namespace RP
open RX.Definitions RX.Regions RX.Spines RX.SegmentTrees
open scoped Classical
lemma zhK {W:ℕ} {P:Region} {V:Set Region} (t:RegionTree W P V) :
   (⋃ R∈V,R)= P∧V.PairwiseDisjoint interior:=by
 induction t with
 | leaf P _ _=>exact ⟨by simp,Set.pairwiseDisjoint_singleton _ _⟩
 | split P children V _ _ cover apart _ _ ih =>
   have inside {Q R:Region} (hQ:Q∈children) (hR:R∈V Q):R⊆ Q :=
     fun _ hx=>(ih Q hQ).1 ▸ Set.mem_iUnion₂.mpr ⟨R,hR,hx⟩
   refine ⟨?_,?_⟩
   · rw [←cover]
     ext p
     constructor
     · intro hp
       obtain ⟨R,hR,hp⟩:=Set.mem_iUnion₂.mp hp
       obtain ⟨Q,hQ,hR⟩:=Set.mem_iUnion₂.mp hR
       exact Set.mem_iUnion₂.mpr ⟨Q,hQ,inside hQ hR hp⟩
     · intro hp
       obtain ⟨Q,hQ,hp⟩:=Set.mem_iUnion₂.mp hp
       rw [←(ih Q hQ).1] at hp
       obtain ⟨R,hR,hp⟩:=Set.mem_iUnion₂.mp hp
       exact Set.mem_iUnion₂.mpr ⟨R,Set.mem_iUnion₂.mpr ⟨Q,hQ,hR⟩,hp⟩
   · intro L hL R hR distinct
     obtain ⟨X,hX,hL⟩:=Set.mem_iUnion₂.mp hL
     obtain ⟨Y,hY,hR⟩:=Set.mem_iUnion₂.mp hR
     by_cases same:X= Y
     · subst Y
       exact (ih X hX).2 hL hR distinct
     · exact (apart hX hY same).mono (interior_mono (inside hX hL)) (interior_mono (inside hY hR))
lemma zhL {W:ℕ} {P:Region} {V:Set Region} (t:RegionTree W P V)
   {R:Region} (hR:R∈V):R⊆ P :=
 fun _ hp=>(zhK t).1 ▸ Set.mem_iUnion₂.mpr ⟨R,hR,hp⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.Spines RX.Schedules
def copyEndpoint (axis high:Bool) (s:Segment):ℝ :=
 if s.vertical= axis then (if high then s.hi else s.lo) else s.level
lemma zeX (axis:Bool) (s:Segment) (x:ℝ) :
   x∈heights (if axis then s else turn s)↔∃ high:Bool,copyEndpoint axis high s= x:=by
 cases axis <;> cases hv:s.vertical <;>
   simp [turn,heights,copyEndpoint,hv,Bool.exists_bool,eq_comm]
lemma zbQ (axis high:Bool) (s:Segment) :
   copyEndpoint axis high s∈heights (if axis then s else turn s) :=
 (zeX _ _ _).mpr ⟨high,rfl⟩
private lemma zbP {B:Box ℝ} {s:Segment}
   (inside:points s⊆ openBox B) (axis high:Bool) :
   copyEndpoint axis high s∈(if axis then Set.Ioo B.y.lo B.y.hi else Set.Ioo B.x.lo B.x.hi):=by
 have p:(copyEndpoint false high s,copyEndpoint true high s)∈points s:=by
   cases high <;> cases hv:s.vertical <;>
     simp [points,trace,copyEndpoint,hv,s.length_pos.le]
 have inner:=inside p
 cases axis
 · exact inner.1
 · exact inner.2
private lemma zgw {ι:Type} (F:Finset ι)
   (u v:ι→ℝ) {l r:ℝ} (lr:l< r)
   (uInside:∀ i∈F,u i∈Set.Ioo l r) (vInside:∀ i∈F,v i∈Set.Ioo l r)
   (same:∀ i∈F,∀ j∈F,v i= v j→ u i= u j)
   (preserve:∀ i∈F,∀ j∈F,v i< v j→ u i< u j) :
   ∃ g:ℝ ≃o ℝ,piecewise g∧(∀ x∉ Set.Ioo l r,g x= x)∧∀ i∈F,g (u i)= v i:=by
 classical
 let X:=insert l (insert r (F.image u))
 let f (x:ℝ):=if e:∃ i∈F,u i= x then v e.choose else x
 have outcome (i:ι) (hi:i∈F):f (u i)= v i:=by
   have e:∃ j∈F,u j= u i:=⟨i,hi,rfl⟩
   rw [show f (u i)= v e.choose from dif_pos e]
   rcases lt_trichotomy (v e.choose) (v i) with h | h | h
   · exact ((preserve _ e.choose_spec.1 i hi h).ne e.choose_spec.2).elim
   · exact h
   · exact ((preserve i hi _ e.choose_spec.1 h).ne e.choose_spec.2.symm).elim
 have left:f l= l:=by
   change (if e:∃ i∈F,u i= l then v e.choose else l)= l
   exact dif_neg (fun ⟨i,hi,eq⟩=>(uInside i hi).1.ne eq.symm)
 have right:f r= r:=by
   change (if e:∃ i∈F,u i= r then v e.choose else r)= r
   exact dif_neg (fun ⟨i,hi,eq⟩=>(uInside i hi).2.ne eq)
 have sample (x:ℝ) (hx:x∈X) :
     x= l∨x= r∨∃ i∈F,u i= x:=by
   rcases Finset.mem_insert.mp hx with h | h
   · exact Or.inl h
   rcases Finset.mem_insert.mp h with h | h
   · exact Or.inr (Or.inl h)
   · exact Or.inr (Or.inr (Finset.mem_image.mp h))
 have ordered:StrictMonoOn f (X:Set ℝ):=by
   intro x hx y hy xy
   rcases sample x hx with rfl | rfl | ⟨i,hi,rfl⟩ <;>
     rcases sample y hy with rfl | rfl | ⟨j,hj,rfl⟩
   · exact (lt_irrefl _ xy).elim
   · simpa only [left,right] using lr
   · simpa only [left,outcome j hj] using (vInside j hj).1
   · exact (lr.not_gt xy).elim
   · exact (lt_irrefl _ xy).elim
   · exact ((uInside j hj).2.not_gt xy).elim
   · exact ((uInside i hi).1.not_gt xy).elim
   · simpa only [right,outcome i hi] using (vInside i hi).2
   · rw [outcome i hi,outcome j hj]
     rcases lt_trichotomy (v i) (v j) with eq | eq | eq
     · exact eq
     · exact (xy.ne (same i hi j hj eq)).elim
     · exact (xy.not_gt (preserve j hj i hi eq)).elim
 have allInside (x:ℝ) (hx:x∈X):x∈Set.Icc l r:=by
   rcases sample x hx with rfl | rfl | ⟨i,hi,rfl⟩
   · exact ⟨le_rfl,lr.le⟩
   · exact ⟨lr.le,le_rfl⟩
   · exact Set.Ioo_subset_Icc_self (uInside i hi)
 obtain ⟨g,fit,affine,a,b,early,late⟩:=zdj X f ordered
 have atLeft:g l= l:=(fit l (Finset.mem_insert_self _ _)).trans left
 have atRight:g r= r:=(fit r (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).trans right
 have azero:a=0:=by
   have bound:=early l (fun x hx=>(allInside x hx).1)
   linarith
 have bzero:b=0:=by
   have bound:=late r (fun x hx=>(allInside x hx).2)
   linarith
 refine ⟨g,zad g.continuous affine,?_,?_⟩
 · intro x hx
   rcases le_or_gt x l with lower | lower
   · rw [early x (fun y hy=>lower.trans (allInside y hy).1),azero,add_zero]
   · have upper:r≤ x:=le_of_not_gt fun h=>hx ⟨lower,h⟩
     rw [late x (fun y hy=>(allInside y hy).2.trans upper),bzero,add_zero]
 · intro i hi
   exact (fit (u i) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
     (Finset.mem_image_of_mem _ hi)))).trans (outcome i hi)
lemma zaR (g h:ℝ ≃o ℝ) {s t:Segment}
   (dir:s.vertical= t.vertical)
   (x:∀ e:Bool,g (copyEndpoint false e s)= copyEndpoint false e t)
   (y:∀ e:Bool,h (copyEndpoint true e s)= copyEndpoint true e t) :
   axisMap g h '' points s= points t:=by
 have eq:(axisMap g h:Point→ Point)= Prod.map g h:=rfl
 rw [eq]
 cases hs:s.vertical
 · have ht:t.vertical= false:=dir.symm.trans hs
   have lo:=x false
   have hi:=x true
   have level:=y false
   simp [copyEndpoint,hs,ht] at lo hi level
   simp only [points,hs,ht,Bool.false_eq_true,if_false,trace,Set.prodMap_image_prod,
     g.image_Icc,Set.image_singleton,lo,hi,level]
 · have ht:t.vertical= true:=dir.symm.trans hs
   have lo:=y false
   have hi:=y true
   have level:=x false
   simp [copyEndpoint,hs,ht] at lo hi level
   simp only [points,hs,ht,if_true,Set.prodMap_image_prod,
     h.image_Icc,Set.image_singleton,lo,hi,level]
lemma zgx {ι:Type} {V R:Finset ι} {B:Box ℝ}
   {S T:ι→ Segment} (size:proper B) (free:Free S V B) (retained:R⊆ V)
   (inside:∀ i∈R,points (T i)⊆ openBox B)
   (direction:∀ i∈R,(T i).vertical=(S i).vertical)
   (order:∀ i∈R,∀ j∈R,∀ axis e f:Bool,
     copyEndpoint axis e (S i)< copyEndpoint axis f (S j) →
       copyEndpoint axis e (T i)< copyEndpoint axis f (T j)) :
   ∃ g h:ℝ ≃o ℝ,piecewise g∧piecewise h ∧
     (∀ x∉ Set.Ioo B.x.lo B.x.hi,g x= x)∧(∀ y∉ Set.Ioo B.y.lo B.y.hi,h y= y) ∧
     (axisMap g h '' boxSet B= boxSet B) ∧
     ∀ i∈R,axisMap g h '' points (T i)= points (S i):=by
 classical
 let I:=R.product (Finset.univ:Finset Bool)
 let interval (axis:Bool):=if axis then B.y else B.x
 let u (axis:Bool) (p:ι× Bool):=copyEndpoint axis p.2 (T p.1)
 let v (axis:Bool) (p:ι× Bool):=copyEndpoint axis p.2 (S p.1)
 have indices (p:ι× Bool) (hp:p∈I):p.1∈R:=(Finset.mem_product.mp hp).1
 have member (i:ι) (hi:i∈R) (e:Bool):(i,e)∈I :=
   Finset.mem_product.mpr ⟨hi,Finset.mem_univ e⟩
 have same (axis:Bool) (p:ι× Bool) (hp:p∈I) (q:ι× Bool) (hq:q∈I)
     (eq:v axis p= v axis q):u axis p= u axis q:=by
   have index:p.1= q.1:=by
     by_contra ne
     have pOriginal:=zbQ axis p.2 (S p.1)
     have qOriginal:=zbQ axis q.2 (S q.1)
     have d:Disjoint (heights (if axis then S p.1 else turn (S p.1)))
         (heights (if axis then S q.1 else turn (S q.1))):=by
       cases axis
       · exact free.distinctX (retained (indices p hp)) (retained (indices q hq)) ne
       · exact free.distinctY (retained (indices p hp)) (retained (indices q hq)) ne
     have eq':copyEndpoint axis p.2 (S p.1)= copyEndpoint axis q.2 (S q.1):=eq
     exact Set.disjoint_left.mp d pOriginal (eq'.symm ▸ qOriginal)
   obtain ⟨i,e⟩:=p
   obtain ⟨j,f⟩:=q
   change i= j at index
   subst j
   change copyEndpoint axis e (S i)= copyEndpoint axis f (S i) at eq
   change copyEndpoint axis e (T i)= copyEndpoint axis f (T i)
   rw [copyEndpoint,copyEndpoint,direction i (indices (i,e) hp)]
   by_cases tangential:(S i).vertical= axis
   · simp only [copyEndpoint,if_pos tangential] at eq
     have sameEnd:e= f:=by
       cases e <;> cases f <;> try rfl
       · exact ((S i).length_pos.ne eq).elim
       · exact ((S i).length_pos.ne eq.symm).elim
     rw [sameEnd]
   · simp only [if_neg tangential]
 have maps (axis:Bool) :
     ∃ g:ℝ ≃o ℝ,piecewise g ∧
       (∀ x∉ Set.Ioo (interval axis).lo (interval axis).hi,g x= x) ∧
       ∀ p∈I,g (u axis p)= v axis p:=by
   have positive:(interval axis).lo<(interval axis).hi:=by
     cases axis
     · exact size.1
     · exact size.2
   refine zgw I (u axis) (v axis) positive ?_ ?_ (same axis) ?_
   · intro p hp
     cases axis
     · exact zbP (inside _ (indices p hp)) false p.2
     · exact zbP (inside _ (indices p hp)) true p.2
   · intro p hp
     cases axis
     · exact zbP (free.inside _ (retained (indices p hp))) false p.2
     · exact zbP (free.inside _ (retained (indices p hp))) true p.2
   · intro p hp q hq h
     exact order _ (indices p hp) _ (indices q hq) axis p.2 q.2 h
 obtain ⟨g,gp,gf,gx⟩:=maps false
 obtain ⟨h,hp,hf,gy⟩:=maps true
 change ∀ x∉ Set.Ioo B.x.lo B.x.hi,g x= x at gf
 change ∀ y∉ Set.Ioo B.y.lo B.y.hi,h y= y at hf
 refine ⟨g,h,gp,hp,gf,hf,?_,?_⟩
 · rw [zaD,gf _ (fun hh=>hh.1.false),gf _ (fun hh=>hh.2.false),
     hf _ (fun hh=>hh.1.false),hf _ (fun hh=>hh.2.false)]
 · intro i hi
   exact zaR g h (direction i hi) (fun e=>gx (i,e) (member i hi e))
     (fun e=>gy (i,e) (member i hi e))
end RP
namespace RP
open RX.FastLift
open RX.Versions (base)
lemma zdf (k:ℕ):m k≤ s k :=
 Nat.le_self_pow (by decide:2≠0) (m k)
lemma zdh (k:ℕ):(C k)^4* H k=(Z k)^8712:=by
 simp only [H,groupSize,C,c,mul_pow,←pow_mul,←pow_add]
lemma zda (k:ℕ):(C k)^4* H k≤ gap k :=
 Nat.le_pow_clog (by decide) _
lemma zc9 (k:ℕ):Z k≤ gap k :=
 (Nat.le_pow (Nat.succ_pos 8711)).trans (zdh k ▸ zda k)
lemma zdb (k:ℕ) (pos:0< k):k≤ gap k∧300000≤ gap k:=by
 have hm:1024≤ m k:=by unfold m; omega
 have hs:1024≤ s k:=hm.trans (zdf k)
 have hs':k≤ s k:=(show k≤ m k by unfold m; omega).trans (zdf k)
 have hb:0< base (s k):=by unfold base; positivity
 have leZ:m k* s k≤ Z k:=Nat.le_mul_of_pos_right _ (pow_pos hb _)
 exact ⟨hs'.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans (leZ.trans (zc9 k))),
   (by decide:300000≤1024*1024).trans
     ((Nat.mul_le_mul hm hs).trans (leZ.trans (zc9 k)))⟩
lemma zdd (k:ℕ) (pos:0< k) (t:ℕ) (ht:t≤2048*(Nat.log 2 k+1)) :
   let B:=((budget k)+3)^2+1
   300000*(B+100*B*t*k)^2≤ width k:=by
 obtain ⟨hk,hbig⟩:=zdb k pos
 let L:=gap k
 let a:=budget k
 let B:=(a+3)^2+1
 let d:=1+100*(t*k)
 have ha:3≤ a:=(by omega:3≤ L).trans (Nat.le_pow (by decide:0<17))
 have large:1≤ L:=by omega
 have logLe:Nat.log 2 k+1≤2*k:=by have:=Nat.log_le_self 2 k; omega
 have tLe:t≤ L^2:=calc
   t≤2048*(2*k):=ht.trans (Nat.mul_le_mul_left _ logLe)
   _=4096*k:=by rw [←Nat.mul_assoc]
   _≤ L*L:=Nat.mul_le_mul (by omega) hk
   _= L^2:=(pow_two _).symm
 have tk:t*k≤ L^3:=calc
   t*k≤ L^2*L:=Nat.mul_le_mul tLe hk
   _= L^3:=(pow_succ _ _).symm
 have hB:B≤ L^35:=calc
   B≤(2*a)^2+1:=Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 2) _
   _≤5*a^2:=by
     have one:1≤ a^2:=pow_pos (by omega:0< a) _
     rw [mul_pow,show (2:ℕ)^2=4 by decide]
     omega
   _≤ L*L^34:=Nat.mul_le_mul (by omega) (by change (L^17)^2≤ L^34; rw [←pow_mul])
   _= L^35:=(pow_succ' _ _).symm
 have hd:d≤ L^4:=calc
   d≤101*L^3:=by
     have le:=Nat.mul_le_mul_left 100 tk
     have one:1≤ L^3:=pow_pos (show 0< L from large) _
     unfold d
     omega
   _≤ L*L^3:=Nat.mul_le_mul_right _ (by omega)
   _= L^4:=(pow_succ' _ _).symm
 change 300000*(B+100*B*t*k)^2≤ L^130
 calc
   _=300000*(B*d)^2:=by unfold d; ring
   _≤ L*(L^35* L^4)^2:=Nat.mul_le_mul hbig (Nat.pow_le_pow_left (Nat.mul_le_mul hB hd) 2)
   _= L^79:=by rw [←pow_add,←pow_mul,←pow_succ']
   _≤ L^130:=Nat.pow_le_pow_right large (by decide)
end RP
namespace RP
open RX.Definitions RX.Regions RX.CellGrid RX.GridIndex
lemma zcC {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g) (W:Finset Site) :
   ∃ X Y:Finset ℤ,X.card≤ sides (mosaic f g W)∧Y.card≤ sides (mosaic f g W) ∧
     (∀ p,hor W p→ p.2∈Y)∧∀ p,ver W p→ p.1∈X:=by
 classical
 let P:=mosaic f g W
 have reg:IsRegion P:=ze3 hf hg W
 let C:=(zb1 reg).toFinset
 have siteFor (z:Point× Bool) (hz:z∈corners P):=zdM hf hg W hz
 choose! site same using siteFor
 let X:=C.image fun z=>(site z).1
 let Y:=C.image fun z=>(site z).2
 have size:C.card= sides P:=(Set.ncard_eq_toFinset_card _ (zb1 reg)).symm
 refine ⟨X,Y,Finset.card_image_le.trans size.le,Finset.card_image_le.trans size.le,?_,?_⟩
 · intro p edge
   have changes:¬ (quadrant P (node f g p) true true↔quadrant P (node f g p) true false):=by
     change ¬ (quadrant (mosaic f g W) (node f g p) true true ↔
       quadrant (mosaic f g W) (node f g p) true false)
     rw [zbq hf hg,zbq hf hg]
     exact edge
   obtain ⟨z,hz,axis⟩:=(zbX reg (node f g p)).2 ⟨true,changes⟩
   have eq:(site z).2= p.2:=hg.injective ((congrArg Prod.snd (same z hz)).trans axis)
   exact eq ▸ Finset.mem_image_of_mem _ ((zb1 reg).mem_toFinset.mpr hz)
 · intro p edge
   have changes:¬ (quadrant P (node f g p) true true↔quadrant P (node f g p) false true):=by
     change ¬ (quadrant (mosaic f g W) (node f g p) true true ↔
       quadrant (mosaic f g W) (node f g p) false true)
     rw [zbq hf hg,zbq hf hg]
     exact edge
   obtain ⟨z,hz,axis⟩:=(zbX reg (node f g p)).1 ⟨true,changes⟩
   have eq:(site z).1= p.1:=hf.injective ((congrArg Prod.fst (same z hz)).trans axis)
   exact eq ▸ Finset.mem_image_of_mem _ ((zb1 reg).mem_toFinset.mpr hz)
end RP
namespace RP
open RX.Definitions RX.Regions RX.CellGrid
open RX.IndexTree RX.SegmentTrees
open scoped Classical
lemma zdP {f g:ℤ→ℝ} {U:Region→ Finset Site} {k:ℕ} {P:Region}
   {L:Set Region} (t:GridTree f g U k P L) :
   IsRegion P∧sides P≤ k∧mosaic f g (U P)= P:=by
 cases t with
 | leaf P reg budget grid=>exact ⟨reg,budget,grid⟩
 | split P J V reg _ _ _ budget grid _ =>
   exact ⟨reg,(Nat.le_add_right _ _).trans budget,grid⟩
lemma zdO {f g:ℤ→ℝ} {U:Region→ Finset Site} {k:ℕ} {P:Region}
   {L:Set Region} (t:GridTree f g U k P L):RegionTree k P L:=by
 induction t with
 | leaf P reg budget _=>exact RegionTree.leaf P reg budget
 | split P J V reg ne cover apart budget _ _ ih =>
   exact RegionTree.split P J V reg ne cover apart budget ih
lemma zdQ {f g:ℤ→ℝ} {U:Region→ Finset Site} {k:ℕ} {P:Region}
   {L:Set Region} (t:GridTree f g U k P L) {x:Point} (hx:x∈P)
   (safe:∀ K∈L,x∈K→ x∈interior K):x∈interior P:=by
 have t':=zdO t
 have cover:=(zhK t').1
 rw [←cover] at hx
 obtain ⟨K,hK,inLeaf⟩:=Set.mem_iUnion₂.mp hx
 exact interior_mono (zhL t' hK) (safe K hK inLeaf)
lemma zdL {f g:ℤ→ℝ} {U:Region→ Finset Site} {k:ℕ}
   {J:Finset Region} {Y:Region→ Set Region}
   (_apart:(J:Set Region).PairwiseDisjoint interior)
   (below:∀ Q∈J,GridTree f g U k Q (Y Q)) {x:Point}
   (hx:∀ K∈(⋃ Q∈J,Y Q),x∈K→ x∈interior K) :
   ∀ Q∈J,x∉ frontier Q:=by
 intro Q hQ boundary
 have closed:=zgp (zdP (below Q hQ)).1
 have mem:x∈Q:=closed.closure_eq ▸ boundary.1
 exact boundary.2 (zdQ (below Q hQ) mem (fun K hK =>
   hx K (Set.mem_iUnion₂.mpr ⟨Q,hQ,hK⟩)))
private lemma zeA {k:ℕ} {P K:Region} {L:Set Region}
   (tree:RegionTree k P L) (leaf:K∈L):IsRegion K:=by
 induction tree with
 | leaf P reg budget =>
   exact (Set.mem_singleton_iff.mp leaf).symm ▸ reg
 | split P J V reg ne cover apart budget _ ih =>
   obtain ⟨Q,hQ,inQ⟩:=Set.mem_iUnion₂.mp leaf
   exact ih Q hQ inQ
lemma zeo {k:ℕ} {P K:Region} {L:Set Region}
   (tree:RegionTree k P L) (leaf:K∈L) {x:Point} (inside:x∈interior K) :
   ∀ Q∈L,x∈Q→ x∈interior Q:=by
 intro Q hQ atQ
 by_cases same:Q= K
 · exact same.symm ▸ inside
 · have apart:=(zhK tree).2 hQ leaf same
   have avoid:=apart.closure_left isOpen_interior
   rw [zgn (zeA tree hQ)] at avoid
   exact (Set.disjoint_left.mp avoid atQ inside).elim
end RP
namespace RP
open RX.CellGrid RX.GridIndex
open scoped Classical
private lemma za4 {α:Type} (J:Finset α) (Y:α→ Finset Site) {u v:Site}
   (boundary:¬ (u∈J.biUnion Y↔v∈J.biUnion Y)) :
   ∃ j∈J,¬ (u∈Y j↔v∈Y j):=by
 by_contra none
 have agreement (j:α) (hj:j∈J):u∈Y j↔v∈Y j :=
   of_not_not (fun different=>none ⟨j,hj,different⟩)
 apply boundary
 constructor
 · intro here
   obtain ⟨j,hj,hu⟩:=Finset.mem_biUnion.mp here
   exact Finset.mem_biUnion.mpr ⟨j,hj,(agreement j hj).mp hu⟩
 · intro there
   obtain ⟨j,hj,hv⟩:=Finset.mem_biUnion.mp there
   exact Finset.mem_biUnion.mpr ⟨j,hj,(agreement j hj).mpr hv⟩
lemma zcD {α:Type} (J:Finset α) (Y:α→ Finset Site) {u v:Site}
   (he:edge (J.biUnion Y) u v):∃ j∈J,edge (Y j) u v:=by
 rcases he with ⟨h,eq⟩ | ⟨h,eq⟩ | ⟨h,eq⟩ | ⟨h,eq⟩
 · obtain ⟨j,hj,atJ⟩:=za4 J Y h
   exact ⟨j,hj,Or.inl ⟨atJ,eq⟩⟩
 · obtain ⟨j,hj,atJ⟩:=za4 J Y h
   exact ⟨j,hj,Or.inr (Or.inl ⟨atJ,eq⟩)⟩
 · obtain ⟨j,hj,atJ⟩:=za4 J Y h
   exact ⟨j,hj,Or.inr (Or.inr (Or.inl ⟨atJ,eq⟩))⟩
 · obtain ⟨j,hj,atJ⟩:=za4 J Y h
   exact ⟨j,hj,Or.inr (Or.inr (Or.inr ⟨atJ,eq⟩))⟩
lemma zbC {α:Type} (J:Finset α) (Y:α→ Finset Site) (c:Site→ Color)
   (apart:(J:Set α).PairwiseDisjoint Y) :
   circulation (J.biUnion Y) c=∑ j∈J,circulation (Y j) c:=by
 simp only [circulation,Finset.sum_biUnion apart]
private lemma za7 (A B:Finset Site) {u v:Site}
   (boundary:¬ (u∈A∩B↔v∈A∩B)) :
   ¬ (u∈A↔v∈A)∨¬ (u∈B↔v∈B):=by
 by_cases sameA:u∈A↔v∈A
 · refine Or.inr fun sameB=>boundary ?_
   simpa only [Finset.mem_inter] using and_congr sameA sameB
 · exact Or.inl sameA
lemma zcE (A B:Finset Site) {u v:Site} (he:edge (A∩B) u v) :
   edge A u v∨edge B u v:=by
 rcases he with ⟨h,eq⟩ | ⟨h,eq⟩ | ⟨h,eq⟩ | ⟨h,eq⟩
 · exact (za7 A B h).imp (fun hA=>Or.inl ⟨hA,eq⟩) (fun hB=>Or.inl ⟨hB,eq⟩)
 · exact (za7 A B h).imp
     (fun hA=>Or.inr (Or.inl ⟨hA,eq⟩)) (fun hB=>Or.inr (Or.inl ⟨hB,eq⟩))
 · exact (za7 A B h).imp
     (fun hA=>Or.inr (Or.inr (Or.inl ⟨hA,eq⟩))) (fun hB=>Or.inr (Or.inr (Or.inl ⟨hB,eq⟩)))
 · exact (za7 A B h).imp
     (fun hA=>Or.inr (Or.inr (Or.inr ⟨hA,eq⟩))) (fun hB=>Or.inr (Or.inr (Or.inr ⟨hB,eq⟩)))
lemma zcP (W:Finset Site):∀ x y,edge W x y→ edge W y x:=by
 intro x y he
 rcases he with eastward | westward | northward | southward
 · exact Or.inr (Or.inl eastward)
 · exact Or.inl westward
 · exact Or.inr (Or.inr (Or.inr northward))
 · exact Or.inr (Or.inr (Or.inl southward))
lemma zet {α:Type} {G H:α→α→ Prop} {fixed:α→ Prop} {p q:α}
   (sub:∀ x y,G x y→ H x y) (h:joined G fixed p q):joined H fixed p q:=by
 have steps {x y:α} (path:freeSteps G fixed x y):freeSteps H fixed x y :=
   Relation.ReflTransGen.mono
     (fun a b (h:G a b∧¬ fixed a∧¬ fixed b)=>⟨sub a b h.1,h.2⟩) x y path
 have transfer {x y:α} (adj:contact G fixed x y):contact H fixed x y:=by
   obtain ⟨hy,z,path,last⟩:=adj
   exact ⟨hy,z,steps path,sub z y last⟩
 rcases h with ⟨hp,hq,he⟩ | ⟨x,hx,hp,hq⟩
 · exact Or.inl ⟨hp,hq,sub p q he⟩
 · exact Or.inr ⟨x,hx,transfer hp,transfer hq⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.CellGrid
open scoped Classical
private lemma zaE {f:ℤ→ℝ} (hf:StrictMono f) {i j:ℤ} {x:ℝ}
   (inside:x∈Set.Ioo (f i) (f (i+1))) (closed:x∈Set.Icc (f j) (f (j+1))):i= j:=by
 rcases lt_trichotomy i j with before | same | after
 · exact (not_lt_of_ge ((hf.monotone (show i+1≤ j by omega)).trans closed.1) inside.2).elim
 · exact same
 · exact (not_lt_of_ge (closed.2.trans (hf.monotone (show j+1≤ i by omega))) inside.1).elim
lemma zdY {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (p:Site) {x:ℝ} (hx:x∈Set.Ioo (f p.1) (f (p.1+1))) :
   ((x,g p.2)∈mosaic f g W↔p∈W∨(p.1,p.2-1)∈W) ∧
   ((x,g p.2)∈interior (mosaic f g W)↔p∈W∧(p.1,p.2-1)∈W) ∧
   ((x,g p.2)∈frontier (mosaic f g W)↔¬ (p∈W↔(p.1,p.2-1)∈W)):=by
 let below:Site:=(p.1,p.2-1)
 have higher:g p.2< g (p.2+1):=hg (by omega)
 have lower:g (p.2-1)< g p.2:=hg (by omega)
 have upBox:(x,g p.2)∈boxSet (square f g p):=⟨⟨hx.1.le,hx.2.le⟩,le_rfl,higher.le⟩
 have downBox:(x,g p.2)∈boxSet (square f g below):=by
   refine ⟨⟨hx.1.le,hx.2.le⟩,lower.le,?_⟩
   change g p.2≤ g (p.2-1+1)
   rw [sub_add_cancel]
 have mem:(x,g p.2)∈mosaic f g W↔p∈W∨below∈W:=by
   constructor
   · intro hit
     obtain ⟨q,hq,inBox⟩:=Set.mem_iUnion₂.mp hit
     have eqX:p.1= q.1:=zaE hf hx inBox.1
     have first:q.2≤ p.2:=hg.le_iff_le.mp inBox.2.1
     have last:p.2≤ q.2+1:=hg.le_iff_le.mp inBox.2.2
     by_cases same:q.2= p.2
     · exact Or.inl (Prod.ext eqX.symm same ▸ hq)
     · have eqY:q.2= p.2-1:=by omega
       have eq:q= below:=Prod.ext eqX.symm eqY
       exact Or.inr (eq ▸ hq)
   · rintro (hin | hin)
     · exact Set.mem_iUnion₂.mpr ⟨p,hin,upBox⟩
     · exact Set.mem_iUnion₂.mpr ⟨below,hin,downBox⟩
 have inside:(x,g p.2)∈interior (mosaic f g W)↔p∈W∧below∈W:=by
   constructor
   · intro atPoint
     exact ⟨zd7 hf hg atPoint upBox,zd7 hf hg atPoint downBox⟩
   · rintro ⟨up,down⟩
     let N:=Set.Ioo (f p.1) (f (p.1+1)) ×ˢ Set.Ioo (g (p.2-1)) (g (p.2+1))
     have sub:N⊆ mosaic f g W:=by
       rintro ⟨a,b⟩ ⟨xNear,yNear⟩
       by_cases low:b≤ g p.2
       · refine Set.mem_iUnion₂.mpr ⟨below,down,⟨xNear.1.le,xNear.2.le⟩,yNear.1.le,?_⟩
         change b≤ g (p.2-1+1)
         rwa [sub_add_cancel]
       · exact Set.mem_iUnion₂.mpr ⟨p,up,⟨xNear.1.le,xNear.2.le⟩,(le_of_not_ge low),yNear.2.le⟩
     exact (interior_maximal sub (isOpen_Ioo.prod isOpen_Ioo)) ⟨hx,lower,higher⟩
 refine ⟨mem,inside,?_⟩
 change (x,g p.2)∈frontier (mosaic f g W)↔¬ (p∈W↔below∈W)
 rw [frontier,(zgp (ze3 hf hg W)).closure_eq,Set.mem_sdiff,mem,inside]
 tauto
private def swappedCells (W:Finset Site):Finset Site:=W.image Prod.swap
private lemma zhA (W:Finset Site) (p:Site):p.swap∈swappedCells W↔p∈W:=by
 constructor
 · intro hp
   obtain ⟨q,hq,eq⟩:=Finset.mem_image.mp hp
   have same:q= p:=by simpa only [Prod.swap_swap] using congrArg Prod.swap eq
   exact same ▸ hq
 · exact fun hp=>Finset.mem_image_of_mem _ hp
private lemma zhz (f g:ℤ→ℝ) (W:Finset Site) :
   Homeomorph.prodComm ℝ ℝ '' mosaic f g W= mosaic g f (swappedCells W):=by
 ext z
 constructor
 · rintro ⟨y,hy,rfl⟩
   obtain ⟨p,hp,inCell⟩:=Set.mem_iUnion₂.mp hy
   exact Set.mem_iUnion₂.mpr ⟨p.swap,(zhA W p).mpr hp,inCell.2,inCell.1⟩
 · intro hz
   obtain ⟨q,hq,inCell⟩:=Set.mem_iUnion₂.mp hz
   obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
   exact ⟨z.swap,Set.mem_iUnion₂.mpr ⟨p,hp,inCell.2,inCell.1⟩,rfl⟩
private lemma zd6 {e:Point ≃ₜ Point} {P:Region} {x:Point} :
   e x∈e '' P↔x∈P:=by
 constructor
 · rintro ⟨y,hy,eq⟩
   exact e.injective eq ▸ hy
 · exact fun hy=>⟨x,hy,rfl⟩
lemma zhY {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (p:Site) {y:ℝ} (hy:y∈Set.Ioo (g p.2) (g (p.2+1))) :
   ((f p.1,y)∈mosaic f g W↔p∈W∨(p.1-1,p.2)∈W) ∧
   ((f p.1,y)∈interior (mosaic f g W)↔p∈W∧(p.1-1,p.2)∈W) ∧
   ((f p.1,y)∈frontier (mosaic f g W)↔¬ (p∈W↔(p.1-1,p.2)∈W)):=by
 let e:=Homeomorph.prodComm ℝ ℝ
 let z:Point:=(f p.1,y)
 have moved:e '' mosaic f g W= mosaic g f (swappedCells W):=zhz f g W
 have mem:(y,f p.1)∈mosaic g f (swappedCells W)↔z∈mosaic f g W:=by
   rw [←moved]
   exact zd6 (e:=e) (x:=z)
 have inside:(y,f p.1)∈interior (mosaic g f (swappedCells W))↔z∈interior (mosaic f g W):=by
   rw [←moved,←e.image_interior]
   exact zd6 (e:=e) (x:=z)
 have rim:(y,f p.1)∈frontier (mosaic g f (swappedCells W))↔z∈frontier (mosaic f g W):=by
   rw [←moved,←e.image_frontier]
   exact zd6 (e:=e) (x:=z)
 have status:=zdY hg hf (swappedCells W) p.swap hy
 change ((y,f p.1)∈mosaic g f (swappedCells W)↔p.swap∈swappedCells W ∨
   ((p.1-1,p.2):Site).swap∈swappedCells W) ∧
   ((y,f p.1)∈interior (mosaic g f (swappedCells W))↔p.swap∈swappedCells W ∧
   ((p.1-1,p.2):Site).swap∈swappedCells W) ∧
   ((y,f p.1)∈frontier (mosaic g f (swappedCells W))↔¬ (p.swap∈swappedCells W ↔
   ((p.1-1,p.2):Site).swap∈swappedCells W)) at status
 simpa only [mem,inside,rim,zhA,z] using status
lemma zdX {f g:ℤ→ℝ} (hf:StrictMono f) (p:Site) :
   Set.uIcc (node f g p) (node f g (east p)) =
     Set.Icc (f p.1) (f (p.1+1)) ×ˢ {g p.2}:=by
 rw [Set.uIcc_prod_eq]
 change Set.uIcc (f p.1) (f (p.1+1)) ×ˢ Set.uIcc (g p.2) (g p.2)= _
 rw [Set.uIcc_of_le (hf.monotone (by omega)),Set.uIcc_self]
lemma zhX {f g:ℤ→ℝ} (hg:StrictMono g) (p:Site) :
   Set.uIcc (node f g p) (node f g (north p)) =
     {f p.1} ×ˢ Set.Icc (g p.2) (g (p.2+1)):=by
 rw [Set.uIcc_prod_eq]
 change Set.uIcc (f p.1) (f p.1) ×ˢ Set.uIcc (g p.2) (g (p.2+1))= _
 rw [Set.uIcc_of_le (hg.monotone (by omega)),Set.uIcc_self]
lemma zdZ {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (p:Site) :
   Set.uIcc (node f g p) (node f g (east p))⊆ frontier (mosaic f g W) ↔
     ¬ (p∈W↔(p.1,p.2-1)∈W):=by
 rw [zdX hf]
 have length:f p.1< f (p.1+1):=hf (by omega)
 constructor
 · intro sub
   obtain ⟨x,lo,hi⟩:=exists_between length
   exact (zdY hf hg W p ⟨lo,hi⟩).2.2.mp (sub ⟨⟨lo.le,hi.le⟩,rfl⟩)
 · intro mixed
   have closedEdge:closure (Set.Ioo (f p.1) (f (p.1+1)) ×ˢ {g p.2}) =
       Set.Icc (f p.1) (f (p.1+1)) ×ˢ {g p.2}:=by
     rw [closure_prod_eq,closure_Ioo length.ne,isClosed_singleton.closure_eq]
   rw [←closedEdge]
   apply closure_minimal _ isClosed_frontier
   rintro ⟨x,y⟩ ⟨hx,hy⟩
   obtain rfl:=Set.mem_singleton_iff.mp hy
   exact (zdY hf hg W p hx).2.2.mpr mixed
lemma zhZ {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (p:Site) :
   Set.uIcc (node f g p) (node f g (north p))⊆ frontier (mosaic f g W) ↔
     ¬ (p∈W↔(p.1-1,p.2)∈W):=by
 rw [zhX hg]
 have length:g p.2< g (p.2+1):=hg (by omega)
 constructor
 · intro sub
   obtain ⟨y,lo,hi⟩:=exists_between length
   exact (zhY hf hg W p ⟨lo,hi⟩).2.2.mp (sub ⟨rfl,lo.le,hi.le⟩)
 · intro mixed
   have closedEdge:closure ({f p.1} ×ˢ Set.Ioo (g p.2) (g (p.2+1))) =
       {f p.1} ×ˢ Set.Icc (g p.2) (g (p.2+1)):=by
     rw [closure_prod_eq,isClosed_singleton.closure_eq,closure_Ioo length.ne]
   rw [←closedEdge]
   apply closure_minimal _ isClosed_frontier
   rintro ⟨x,y⟩ ⟨hx,hy⟩
   obtain rfl:=Set.mem_singleton_iff.mp hx
   exact (zhY hf hg W p hy).2.2.mpr mixed
lemma zdS {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (p:Site) :
   node f g p∈interior (mosaic f g W)↔∀ r u,incident p r u∈W :=
 (zeg (zgp (ze3 hf hg W))).trans
   (forall_congr' fun r=>forall_congr' fun u=>zbq hf hg W p r u)
end RP
namespace RP
open RX.Definitions RX.Regions RX.CellGrid RX.Spines
open RX.IndexTree RX.GridIndex RX.GridNetwork
open scoped Classical
lemma zcI {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   {A:Finset Site} {x y:Site} (e:edge A x y) :
   Set.uIcc (node f g x) (node f g y)⊆ frontier (mosaic f g A):=by
 rcases e with ⟨eastward,rfl⟩ | ⟨westward,rfl⟩ | ⟨northward,rfl⟩ | ⟨southward,rfl⟩
 · exact (zdZ hf hg A x).mpr eastward
 · rw [Set.uIcc_comm]
   exact (zdZ hf hg A y).mpr westward
 · exact (zhZ hf hg A x).mpr northward
 · rw [Set.uIcc_comm]
   exact (zhZ hf hg A y).mpr southward
private lemma zhn {A:Finset Site} {X Y:Finset ℤ}
   (horAxis:∀ p,hor A p→ p.2∈Y) (verAxis:∀ p,ver A p→ p.1∈X)
   {x y:Site} (he:edge A x y):usesAxes X Y x y:=by
 rcases he with ⟨eastward,rfl⟩ | ⟨westward,rfl⟩ | ⟨northward,rfl⟩ | ⟨southward,rfl⟩
 · exact Or.inr ⟨rfl,horAxis _ eastward⟩
 · exact Or.inr ⟨rfl,horAxis y westward⟩
 · exact Or.inl ⟨rfl,verAxis _ northward⟩
 · exact Or.inl ⟨rfl,verAxis y southward⟩
lemma zhq {ι:Type} {S:ι→ Segment} {T:Finset ι}
   {f g:ℤ→ℝ} {U:Region→ Finset Site} {k:ℕ}
   {J:Finset Region} {Y:Region→ Set Region}
   (hf:StrictMono f) (hg:StrictMono g) (W:Finset Site)
   (apart:(J:Set Region).PairwiseDisjoint interior)
   (below:∀ Q∈J,GridTree f g U k Q (Y Q))
   (cost:(∑ Q∈J,sides Q)≤ k)
   (safe:∀ i∈T,∀ x∈points (S i),
     ∀ K∈(⋃ Q∈J,Y Q),x∈K→ x∈interior K) :
   Network f g W S T k (skeleton J (fun Q=>W∩U Q)):=by
 have axes (Q:Region) (hQ:Q∈J) :
     ∃ X Y:Finset ℤ,X.card≤ sides Q∧Y.card≤ sides Q ∧
       (∀ p,hor (U Q) p→ p.2∈Y)∧∀ p,ver (U Q) p→ p.1∈X:=by
   obtain ⟨X,Y,xCount,yCount,horAxis,verAxis⟩:=zcC hf hg (U Q)
   rw [(zdP (below Q hQ)).2.2] at xCount yCount
   exact ⟨X,Y,xCount,yCount,horAxis,verAxis⟩
 choose! Xs Ys xCount yCount horAxis verAxis using axes
 let X:=J.biUnion Xs
 let Y':=J.biUnion Ys
 let Z:=⋃ Q∈J,frontier Q
 have countedX:X.card≤ k:=Finset.card_biUnion_le.trans ((Finset.sum_le_sum xCount).trans cost)
 have countedY:Y'.card≤ k:=Finset.card_biUnion_le.trans ((Finset.sum_le_sum yCount).trans cost)
 have sparseZ:sparse S T Z:=by
   have empty:(T.filter fun i=>(Z∩points (S i)).Nonempty)=∅:=by
     apply Finset.eq_empty_iff_forall_notMem.mpr
     intro i h
     obtain ⟨hi,x,inZ,onSegment⟩:=Finset.mem_filter.mp h
     obtain ⟨Q,hQ,onFrontier⟩:=Set.mem_iUnion₂.mp inZ
     exact zdL apart below (safe i hi x onSegment) Q hQ onFrontier
   unfold sparse
   rw [empty,Finset.card_empty]
   decide
 refine ⟨?_,?_,⟨X,Y',Z,countedX.trans (Nat.le_add_right _ _),countedY.trans (Nat.le_add_right _ _),sparseZ,?_⟩⟩
 · rintro x y ⟨Q,hQ,e⟩
   exact ⟨Q,hQ,zcP _ x y e⟩
 · rintro x y ⟨Q,_,e⟩
   exact ⟨W∩U Q,Finset.inter_subset_left,e⟩
 · rintro x y ⟨Q,hQ,e⟩ notOuter
   have childEdge:=(zcE W (U Q) e).resolve_left notOuter
   refine ⟨zhn
     (fun p hp=>Finset.mem_biUnion.mpr ⟨Q,hQ,horAxis Q hQ p hp⟩)
     (fun p hp=>Finset.mem_biUnion.mpr ⟨Q,hQ,verAxis Q hQ p hp⟩) childEdge,?_⟩
   intro p hp
   have onChild:=zcI hf hg childEdge hp
   exact Set.mem_iUnion₂.mpr ⟨Q,hQ,(zdP (below Q hQ)).2.2 ▸ onChild⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.CellGrid
open RX.GridIndex RX.BoundaryTime
open scoped Classical
private def west (x:Site):Site:=(x.1-1,x.2)
private def south (x:Site):Site:=(x.1,x.2-1)
private lemma zcF {W:Finset Site} {x:Site} (h:hor W x):edge W x (east x) :=
 Or.inl ⟨h,rfl⟩
private lemma zcK {W:Finset Site} {x:Site} (h:ver W x):edge W x (north x) :=
 Or.inr (Or.inr (Or.inl ⟨h,rfl⟩))
private lemma zcT {W:Finset Site} {x:Site} (h:hor W (west x)):edge W x (west x) :=
 Or.inr (Or.inl ⟨h,by simp [east,west]⟩)
private lemma zcO {W:Finset Site} {x:Site} (h:ver W (south x)):edge W x (south x) :=
 Or.inr (Or.inr (Or.inr ⟨h,by simp [north,south]⟩))
private lemma zfc {W:Finset Site} {x:Site} (ex:∃ y,edge W x y) :
   hor W x∨hor W (west x)∨ver W x∨ver W (south x):=by
 obtain ⟨y,e⟩:=ex
 rcases e with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
 · exact Or.inl h
 · exact Or.inr (Or.inl (by simpa [east,west] using h))
 · exact Or.inr (Or.inr (Or.inl h))
 · exact Or.inr (Or.inr (Or.inr (by simpa [north,south] using h)))
lemma zdR (W:Finset Site) (x:Site) (ex:∃ y,edge W x y) :
   ∃ u v,u≠ v∧edge W x u∧edge W x v:=by
 by_contra none
 have avoid (u v:Site) (ne:u≠ v) (hu:edge W x u):¬ edge W x v :=
   fun hv=>none ⟨u,v,ne,hu,hv⟩
 have ew:east x≠ west x:=by simp [east,west,Prod.ext_iff]; omega
 have en:east x≠ north x:=by simp [east,north,Prod.ext_iff]
 have es:east x≠ south x:=by simp [east,south,Prod.ext_iff]
 have wn:west x≠ north x:=by simp [west,north,Prod.ext_iff]
 have ws:west x≠ south x:=by simp [west,south,Prod.ext_iff]
 have ns:north x≠ south x:=by simp [north,south,Prod.ext_iff]; omega
 let a:=x∈W
 let b:=west x∈W
 let c:=(x.1-1,x.2-1)∈W
 let d:=south x∈W
 have eastTest:hor W x↔¬ (a↔d):=Iff.rfl
 have westTest:hor W (west x)↔¬ (b↔c):=Iff.rfl
 have northTest:ver W x↔¬ (a↔b):=Iff.rfl
 have southTest:ver W (south x)↔¬ (d↔c):=Iff.rfl
 rcases zfc ex with h | h | h | h
 · have w:¬ hor W (west x):=fun hit=>avoid _ _ ew (zcF h) (zcT hit)
   have n:¬ ver W x:=fun hit=>avoid _ _ en (zcF h) (zcK hit)
   have s:¬ ver W (south x):=fun hit=>avoid _ _ es (zcF h) (zcO hit)
   rw [eastTest] at h
   rw [westTest,not_not] at w
   rw [northTest,not_not] at n
   rw [southTest,not_not] at s
   exact h (n.trans (w.trans s.symm))
 · have e:¬ hor W x:=fun hit=>avoid _ _ ew.symm (zcT h) (zcF hit)
   have n:¬ ver W x:=fun hit=>avoid _ _ wn (zcT h) (zcK hit)
   have s:¬ ver W (south x):=fun hit=>avoid _ _ ws (zcT h) (zcO hit)
   rw [westTest] at h
   rw [eastTest,not_not] at e
   rw [northTest,not_not] at n
   rw [southTest,not_not] at s
   exact h (n.symm.trans (e.trans s))
 · have e:¬ hor W x:=fun hit=>avoid _ _ en.symm (zcK h) (zcF hit)
   have w:¬ hor W (west x):=fun hit=>avoid _ _ wn.symm (zcK h) (zcT hit)
   have s:¬ ver W (south x):=fun hit=>avoid _ _ ns (zcK h) (zcO hit)
   rw [northTest] at h
   rw [eastTest,not_not] at e
   rw [westTest,not_not] at w
   rw [southTest,not_not] at s
   exact h (e.trans (s.trans w.symm))
 · have e:¬ hor W x:=fun hit=>avoid _ _ es.symm (zcO h) (zcF hit)
   have w:¬ hor W (west x):=fun hit=>avoid _ _ ws.symm (zcO h) (zcT hit)
   have n:¬ ver W x:=fun hit=>avoid _ _ ns.symm (zcO h) (zcK hit)
   rw [southTest] at h
   rw [eastTest,not_not] at e
   rw [westTest,not_not] at w
   rw [northTest,not_not] at n
   exact h (e.symm.trans (n.trans w))
private lemma zbT {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) {z:Point× Bool} (hz:z∈corners (mosaic f g W)) :
   ∃ x:Site,node f g x= z.1∧∃ y,edge W x y:=by
 obtain ⟨x,eq⟩:=zdM hf hg W hz
 refine ⟨x,eq,?_⟩
 by_contra no
 have same (r:Bool):quadrant (mosaic f g W) (node f g x) r true ↔
     quadrant (mosaic f g W) (node f g x) r false:=by
   rw [zbq hf hg,zbq hf hg]
   by_contra diff
   cases r
   · exact no ⟨west x,zcT diff⟩
   · exact no ⟨east x,zcF diff⟩
 simp only [corners,Set.mem_ofPred_eq,←eq] at hz
 rw [propext (same false),propext (same true)] at hz
 tauto
lemma zbV {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (p:Point× Bool) (hp:p∈corners (mosaic f g W)) :
   p.1∈frontier (mosaic f g W):=by
 obtain ⟨x,eq,y,hy⟩:=zbT hf hg W hp
 rw [←eq]
 exact zcI hf hg hy Set.left_mem_uIcc
lemma zb0 {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (t:Point→ℝ) (inj:Set.InjOn t (frontier (mosaic f g W))) :
   ∃ D:Finset ℝ,(∀ u,u∈D↔∃ z∈corners (mosaic f g W),t z.1= u) ∧
     sides (mosaic f g W)≤2*D.card∧∀ u∈D,times W (t∘ node f g) u:=by
 let C:=corners (mosaic f g W)
 have fin:=zb1 (ze3 hf hg W)
 let D:=fin.toFinset.image (fun z=>t z.1)
 have timesMem (u:ℝ):u∈D↔∃ z∈C,t z.1= u:=by
   simp only [D,C,Finset.mem_image,fin.mem_toFinset]
 refine ⟨D,timesMem,?_,?_⟩
 · let code (z:Point× Bool):=(t z.1,z.2)
   have maps (z:Point× Bool) (hz:z∈fin.toFinset) :
       code z∈D.product (Finset.univ:Finset Bool) :=
     Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz,Finset.mem_univ _⟩
   have distinct:Set.InjOn code (fin.toFinset:Set (Point× Bool)):=by
     intro x hx y hy eq
     have xBoundary:=zbV hf hg W x (fin.mem_toFinset.mp hx)
     have yBoundary:=zbV hf hg W y (fin.mem_toFinset.mp hy)
     exact Prod.ext (inj xBoundary yBoundary (congrArg Prod.fst eq)) (congrArg (fun p:ℝ× Bool=>p.2) eq)
   calc
     sides (mosaic f g W)= fin.toFinset.card:=Set.ncard_eq_toFinset_card _ fin
     _≤(D.product (Finset.univ:Finset Bool)).card :=
       Finset.card_le_card_of_injOn code maps distinct
     _=2*D.card:=by simp [Finset.card_product,Nat.mul_comm]
 · intro u hu
   obtain ⟨z,hz,eq⟩:=(timesMem u).mp hu
   obtain ⟨x,hx,edge⟩:=zbT hf hg W hz
   exact ⟨x,edge,(congrArg t hx).trans eq⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.CellGrid
lemma zae {a b c:Point}
   (same:(a.1= b.1∧b.1= c.1)∨(a.2= b.2∧b.2= c.2)) :
   Set.uIcc a c⊆ Set.uIcc a b∪Set.uIcc b c:=by
 intro p hp
 rw [Set.uIcc_prod_eq] at hp
 rcases same with ⟨ab,bc⟩ | ⟨ab,bc⟩
 · have ac:=ab.trans bc
   have x:p.1= a.1:=by simpa [←ac] using hp.1
   rcases Set.uIcc_subset_uIcc_union_uIcc (b:=b.2) hp.2 with before | after
   · exact Or.inl (by rw [Set.uIcc_prod_eq]; exact ⟨by simp [←ab,x],before⟩)
   · exact Or.inr (by rw [Set.uIcc_prod_eq]; exact ⟨by simp [←bc,←ab,x],after⟩)
 · have ac:=ab.trans bc
   have y:p.2= a.2:=by simpa [←ac] using hp.2
   rcases Set.uIcc_subset_uIcc_union_uIcc (b:=b.1) hp.1 with before | after
   · exact Or.inl (by rw [Set.uIcc_prod_eq]; exact ⟨before,by simp [←ab,y]⟩)
   · exact Or.inr (by rw [Set.uIcc_prod_eq]; exact ⟨after,by simp [←bc,←ab,y]⟩)
private lemma zfa {f g:ℤ→ℝ} {x y z:Site}
   (same:x.1= y.1∧y.1= z.1∨x.2= y.2∧y.2= z.2) :
   ((node f g x).1=(node f g y).1∧(node f g y).1=(node f g z).1) ∨
     ((node f g x).2=(node f g y).2∧(node f g y).2=(node f g z).2) :=
 same.imp (fun h=>⟨congrArg f h.1,congrArg f h.2⟩) (fun h=>⟨congrArg g h.1,congrArg g h.2⟩)
lemma zeq {f g:ℤ→ℝ} {x y z:Site} (_hf:StrictMono f) (_hg:StrictMono g)
   (same:x.1= y.1∧y.1= z.1∨x.2= y.2∧y.2= z.2) :
   Set.uIcc (node f g x) (node f g z) ⊆
     Set.uIcc (node f g x) (node f g y)∪Set.uIcc (node f g y) (node f g z) :=
 zae (zfa same)
lemma zfr {a b c:Point} {A:Region}
   (same:(a.1= b.1∧b.1= c.1)∨(a.2= b.2∧b.2= c.2))
   (left:Disjoint (Set.uIcc a b \ {a,b}) A) (right:Disjoint (Set.uIcc b c \ {b,c}) A)
   (joint:b∉ A):Disjoint (Set.uIcc a c \ {a,c}) A:=by
 apply Set.disjoint_left.mpr
 rintro p ⟨hp,excluded⟩ forbidden
 have notB:p≠ b:=fun h=>joint (h ▸ forbidden)
 have neither:p≠ a∧p≠ c:=by simpa using excluded
 rcases zae same hp with first | second
 · exact Set.disjoint_left.mp left ⟨first,by simp [neither.1,notB]⟩ forbidden
 · exact Set.disjoint_left.mp right ⟨second,by simp [notB,neither.2]⟩ forbidden
lemma zfs {f g:ℤ→ℝ} {x y z:Site} {A:Region}
   (_hf:StrictMono f) (_hg:StrictMono g)
   (same:x.1= y.1∧y.1= z.1∨x.2= y.2∧y.2= z.2)
   (left:Disjoint (Set.uIcc (node f g x) (node f g y) \ {node f g x,node f g y}) A)
   (right:Disjoint (Set.uIcc (node f g y) (node f g z) \ {node f g y,node f g z}) A)
   (joint:node f g y∉ A) :
   Disjoint (Set.uIcc (node f g x) (node f g z) \ {node f g x,node f g z}) A :=
 zfr (zfa same) left right joint
private lemma zd0 {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (x:Site) {p:Point}
   (onEdge:p∈Set.uIcc (node f g x) (node f g (east x)) \ {node f g x,node f g (east x)})
   (hit:p∈mosaic f g W) :
   node f g x∈mosaic f g W∧node f g (east x)∈mosaic f g W:=by
 obtain ⟨a,b⟩:=p
 obtain ⟨on,ends⟩:=onEdge
 rw [zdX hf] at on
 obtain ⟨bounds,hb⟩:=on
 obtain rfl:=Set.mem_singleton_iff.mp hb
 have lower:f x.1< a:=lt_of_le_of_ne bounds.1 (fun eq =>
   ends (Set.mem_insert_iff.mpr (Or.inl (Prod.ext eq.symm rfl))))
 have upper:a< f (x.1+1):=lt_of_le_of_ne bounds.2 (fun eq =>
   ends (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Prod.ext eq rfl)))))
 have occ:=(zdY hf hg W x ⟨lower,upper⟩).1.mp hit
 have wholeOpen:Set.Ioo (f x.1) (f (x.1+1)) ×ˢ {g x.2}⊆ mosaic f g W:=by
   rintro ⟨u,v⟩ ⟨inner,eq⟩
   obtain rfl:=Set.mem_singleton_iff.mp eq
   exact (zdY hf hg W x inner).1.mpr occ
 have whole:=closure_minimal wholeOpen (zgp (ze3 hf hg W))
 rw [closure_prod_eq,closure_Ioo (lower.trans upper).ne,isClosed_singleton.closure_eq,
   ←zdX hf] at whole
 exact ⟨whole Set.left_mem_uIcc,whole Set.right_mem_uIcc⟩
private lemma zh0 {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (x:Site) {p:Point}
   (onEdge:p∈Set.uIcc (node f g x) (node f g (north x)) \ {node f g x,node f g (north x)})
   (hit:p∈mosaic f g W) :
   node f g x∈mosaic f g W∧node f g (north x)∈mosaic f g W:=by
 obtain ⟨a,b⟩:=p
 obtain ⟨on,ends⟩:=onEdge
 rw [zhX hg] at on
 obtain ⟨ha,bounds⟩:=on
 obtain rfl:=Set.mem_singleton_iff.mp ha
 have lower:g x.2< b:=lt_of_le_of_ne bounds.1 (fun eq =>
   ends (Set.mem_insert_iff.mpr (Or.inl (Prod.ext rfl eq.symm))))
 have upper:b< g (x.2+1):=lt_of_le_of_ne bounds.2 (fun eq =>
   ends (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Prod.ext rfl eq)))))
 have occ:=(zhY hf hg W x ⟨lower,upper⟩).1.mp hit
 have wholeOpen:{f x.1} ×ˢ Set.Ioo (g x.2) (g (x.2+1))⊆ mosaic f g W:=by
   rintro ⟨u,v⟩ ⟨eq,inner⟩
   obtain rfl:=Set.mem_singleton_iff.mp eq
   exact (zhY hf hg W x inner).1.mpr occ
 have whole:=closure_minimal wholeOpen (zgp (ze3 hf hg W))
 rw [closure_prod_eq,isClosed_singleton.closure_eq,closure_Ioo (lower.trans upper).ne,
   ←zhX hg] at whole
 exact ⟨whole Set.left_mem_uIcc,whole Set.right_mem_uIcc⟩
lemma zfo {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) {x y:Site} (adj:neighbor x y) {p:Point}
   (onEdge:p∈Set.uIcc (node f g x) (node f g y) \ {node f g x,node f g y})
   (hit:p∈mosaic f g W) :
   node f g x∈mosaic f g W∧node f g y∈mosaic f g W:=by
 have opposite:p∈Set.uIcc (node f g y) (node f g x) \ {node f g y,node f g x}:=by
   rwa [Set.uIcc_comm,Set.pair_comm]
 rcases adj with eastward | northward | westward | southward
 · subst y
   exact zd0 hf hg W x onEdge hit
 · subst y
   exact zh0 hf hg W x onEdge hit
 · subst x
   exact (zd0 hf hg W y opposite hit).symm
 · subst x
   exact (zh0 hf hg W y opposite hit).symm
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.CellGrid RX.GridIndex RX.Guides
lemma zdN {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) {x y:Site} (e:edge W x y) :
   Set.uIcc (node f g x) (node f g y)⊆ frontier (mosaic f g W):=by
 rcases e with ⟨eh,rfl⟩ | ⟨eh,rfl⟩ | ⟨ev,rfl⟩ | ⟨ev,rfl⟩
 · exact (zdZ hf hg W _).mpr eh
 · rw [Set.uIcc_comm]
   exact (zdZ hf hg W _).mpr eh
 · exact (zhZ hf hg W _).mpr ev
 · rw [Set.uIcc_comm]
   exact (zhZ hf hg W _).mpr ev
private lemma zd4 {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (x:Site) {p:Point}
   (relative:p∈Set.uIcc (node f g x) (node f g (east x)) \ {node f g x,node f g (east x)})
   (hit:p∈frontier (mosaic f g W)):hor W x:=by
 obtain ⟨u,v⟩:=p
 obtain ⟨on,ends⟩:=relative
 rw [zdX hf] at on
 obtain ⟨bounds,level⟩:=on
 obtain rfl:=Set.mem_singleton_iff.mp level
 have lower:f x.1< u:=lt_of_le_of_ne bounds.1 (fun eq =>
   ends (Set.mem_insert_iff.mpr (Or.inl (Prod.ext eq.symm rfl))))
 have upper:u< f (x.1+1):=lt_of_le_of_ne bounds.2 (fun eq =>
   ends (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Prod.ext eq rfl)))))
 exact (zdY hf hg W x ⟨lower,upper⟩).2.2.mp hit
private lemma zh4 {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (x:Site) {p:Point}
   (relative:p∈Set.uIcc (node f g x) (node f g (north x)) \ {node f g x,node f g (north x)})
   (hit:p∈frontier (mosaic f g W)):ver W x:=by
 obtain ⟨u,v⟩:=p
 obtain ⟨on,ends⟩:=relative
 rw [zhX hg] at on
 obtain ⟨level,bounds⟩:=on
 obtain rfl:=Set.mem_singleton_iff.mp level
 have lower:g x.2< v:=lt_of_le_of_ne bounds.1 (fun eq =>
   ends (Set.mem_insert_iff.mpr (Or.inl (Prod.ext rfl eq.symm))))
 have upper:v< g (x.2+1):=lt_of_le_of_ne bounds.2 (fun eq =>
   ends (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Prod.ext rfl eq)))))
 exact (zhY hf hg W x ⟨lower,upper⟩).2.2.mp hit
lemma zfp {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) {x y:Site} (adj:neighbor x y) {p:Point}
   (on:p∈Set.uIcc (node f g x) (node f g y) \ {node f g x,node f g y})
   (hit:p∈frontier (mosaic f g W)):edge W x y:=by
 have opposite:p∈Set.uIcc (node f g y) (node f g x) \ {node f g y,node f g x}:=by
   rwa [Set.uIcc_comm,Set.pair_comm]
 rcases adj with eastward | northward | westward | southward
 · subst y
   exact Or.inl ⟨zd4 hf hg W x on hit,rfl⟩
 · subst y
   exact Or.inr (Or.inr (Or.inl ⟨zh4 hf hg W x on hit,rfl⟩))
 · subst x
   exact Or.inr (Or.inl ⟨zd4 hf hg W y opposite hit,rfl⟩)
 · subst x
   exact Or.inr (Or.inr (Or.inr ⟨zh4 hf hg W y opposite hit,rfl⟩))
lemma zfq {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) {x y:Site} (adj:neighbor x y) {p:Point}
   (on:p∈Set.uIcc (node f g x) (node f g y) \ {node f g x,node f g y})
   (hit:p∈frontier (mosaic f g W)) :
   node f g x∈frontier (mosaic f g W)∧node f g y∈frontier (mosaic f g W):=by
 have full:=zdN hf hg W (zfp hf hg W adj on hit)
 exact ⟨full Set.left_mem_uIcc,full Set.right_mem_uIcc⟩
lemma zeU {n:ℕ} {V:Family n} {Q:Fin n→ Box ℝ} {P:Region} {x y:Site}
   {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (domain:∃ W,mosaic f g W= P)
   (boxes:∀ i∈V,∃ A,mosaic f g A= boxSet (Q i))
   (adj:neighbor x y) (out:node f g x∉ marked P V Q∨node f g y∉ marked P V Q) :
   Disjoint (Set.uIcc (node f g x) (node f g y) \ {node f g x,node f g y}) (marked P V Q):=by
 apply Set.disjoint_left.mpr
 intro p on hit
 have both:node f g x∈marked P V Q∧node f g y∈marked P V Q:=by
   rcases hit with rim | shell
   · obtain ⟨W,rfl⟩:=domain
     obtain ⟨hx,hy⟩:=zfq hf hg W adj on rim
     exact ⟨Or.inl hx,Or.inl hy⟩
   · obtain ⟨i,hi,inside⟩:=Set.mem_iUnion₂.mp shell
     obtain ⟨A,eq⟩:=boxes i (Finset.mem_sdiff.mp hi).1
     rw [←eq] at inside
     obtain ⟨hx,hy⟩:=zfo hf hg A adj on inside
     exact ⟨Or.inr (Set.mem_iUnion₂.mpr ⟨i,hi,eq ▸ hx⟩),
       Or.inr (Set.mem_iUnion₂.mpr ⟨i,hi,eq ▸ hy⟩)⟩
 exact out.elim (fun no=>no both.1) (fun no=>no both.2)
private lemma zfe {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (x:Site) (hit:node f g x∈mosaic f g W) :
   ∃ r u:Bool,incident x r u∈W:=by
 obtain ⟨p,hp,inCell⟩:=Set.mem_iUnion₂.mp hit
 have xl:p.1≤ x.1:=hf.le_iff_le.mp inCell.1.1
 have xr:x.1≤ p.1+1:=hf.le_iff_le.mp inCell.1.2
 have yl:p.2≤ x.2:=hg.le_iff_le.mp inCell.2.1
 have yr:x.2≤ p.2+1:=hg.le_iff_le.mp inCell.2.2
 have xs:p.1= x.1∨p.1= x.1-1:=by omega
 have ys:p.2= x.2∨p.2= x.2-1:=by omega
 rcases xs with sx | sx <;> rcases ys with sy | sy
 · exact ⟨true,true,(Prod.ext sx sy:p= incident x true true) ▸ hp⟩
 · exact ⟨true,false,(Prod.ext sx sy:p= incident x true false) ▸ hp⟩
 · exact ⟨false,true,(Prod.ext sx sy:p= incident x false true) ▸ hp⟩
 · exact ⟨false,false,(Prod.ext sx sy:p= incident x false false) ▸ hp⟩
lemma zfb {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (x:Site) :
   node f g x∈frontier (mosaic f g W)↔∃ y,edge W x y:=by
 constructor
 · intro rim
   have closed:=zgp (ze3 hf hg W)
   have hit:node f g x∈mosaic f g W:=closed.closure_eq ▸ rim.1
   obtain ⟨r,u,occ⟩:=zfe hf hg W x hit
   by_contra noEdge
   have eastAgree:(incident x true true∈W↔incident x true false∈W):=by
     by_contra gap
     exact noEdge ⟨east x,Or.inl ⟨by simpa [hor,incident] using gap,rfl⟩⟩
   have northAgree:(incident x true true∈W↔incident x false true∈W):=by
     by_contra gap
     exact noEdge ⟨north x,Or.inr (Or.inr (Or.inl ⟨by simpa [ver,incident] using gap,rfl⟩))⟩
   have done:east (incident x false true)= x:=by
     simp [east,incident]
   have westAgree:(incident x false true∈W↔incident x false false∈W):=by
     by_contra gap
     exact noEdge ⟨incident x false true,Or.inr (Or.inl ⟨by simpa [hor,incident] using gap,done.symm⟩)⟩
   have all:∀ a b,incident x a b∈W↔incident x true true∈W:=by
     intro a b
     cases a <;> cases b
     · exact westAgree.symm.trans northAgree.symm
     · exact northAgree.symm
     · exact eastAgree.symm
     · exact Iff.rfl
   have tt:=(all r u).mp occ
   exact rim.2 ((zdS hf hg W x).mpr (fun a b=>(all a b).mpr tt))
 · rintro ⟨y,e⟩
   exact (zdN hf hg W e) Set.left_mem_uIcc
end RP
namespace RP
open RX.GridIndex RX.BoundaryTime
private noncomputable def rankValue (D:Finset ℝ):Fin D.card ↪o ℝ :=
 D.orderEmbOfFin rfl
private lemma zf7 (D:Finset ℝ) (P:ℝ→ Prop) [DecidablePred P]
   (j m:ℕ) (room:j+ m≤ D.card)
   (all:∀ i:Fin m,P (rankValue D ⟨j+ i.val,by omega⟩)):m≤(D.filter P).card:=by
 let atRank (i:Fin m):Fin D.card:=⟨j+ i.val,by omega⟩
 have injective:Function.Injective atRank:=by
   intro i i' same
   have val:=congrArg Fin.val same
   apply Fin.ext
   dsimp only [atRank] at val
   omega
 have maps:Set.MapsTo (fun i=>rankValue D (atRank i)) (↑(Finset.univ:Finset (Fin m)):Set (Fin m))
     (D.filter P:Set ℝ):=fun i _ =>
   Finset.mem_filter.mpr ⟨D.orderEmbOfFin_mem rfl (atRank i),all i⟩
 have count:=Finset.card_le_card_of_injOn (fun i=>rankValue D (atRank i)) maps
   ((rankValue D).injective.comp injective).injOn
 simpa using count
private lemma zf8 (D:Finset ℝ) (j m:ℕ) (right:j+ m< D.card) :
   m≤(D.filter (fun x=>rankValue D ⟨j,by omega⟩≤ x ∧
     x< rankValue D ⟨j+ m,right⟩)).card:=by
 apply zf7 D _ j m right.le
 intro i
 exact ⟨(rankValue D).monotone (by change j≤ j+ i.val; omega),
   (rankValue D).strictMono (by change j+ i.val< j+ m; omega)⟩
private lemma zf9 (D:Finset ℝ) (j m:ℕ)
   (left:j< D.card) (room:j+ m≤ D.card) :
   m≤(D.filter (fun x=>rankValue D ⟨j,left⟩≤ x)).card:=by
 apply zf7 D _ j m room
 intro i
 exact (rankValue D).monotone (by change j≤ j+ i.val; omega)
private lemma ze7 {x y:Color} (h:near x y):near y x:=by
 rcases h with eq | forward | backward
 · exact Or.inl eq.symm
 · exact Or.inr (Or.inr forward)
 · exact Or.inr (Or.inl backward)
private lemma zfv (g:Gates) {x y:ℝ} (order:x≤ y)
   (opposite:¬ near (band g x) (band g y)) :
   (x< g.a∧g.b≤ y∧y< g.c) ∨
   (x< g.b∧g.c≤ y∧y< g.d) ∨
   (g.b≤ x∧x< g.c∧g.d≤ y):=by
 unfold band at opposite
 split_ifs at opposite
 all_goals
   first
   | exact (opposite (by unfold near; decide)).elim
   | left; exact ⟨by assumption,le_of_not_gt (by assumption),by assumption⟩
   | right; left; exact ⟨by assumption,le_of_not_gt (by assumption),by assumption⟩
   | right; right; exact ⟨le_of_not_gt (by assumption),by assumption,le_of_not_gt (by assumption)⟩
   | exfalso; linarith [g.ab,g.bc,g.cd]
lemma zbA (D:Finset ℝ) (big:16≤ D.card) :
   ∃ g:Gates,g.a∈D∧g.b∈D∧g.c∈D∧g.d∈D ∧
     ∀ x y:ℝ,¬ near (band g x) (band g y) →
       D.card≤8* betweenCount D x y∧D.card≤8* outsideCount D x y:=by
 classical
 let m:=D.card / 4
 have pos:0< m:=by dsimp [m]; omega
 have room:m+ m+ m+ m≤ D.card:=by dsimp [m]; omega
 have ample:D.card≤8* m:=by dsimp [m]; omega
 let e:=rankValue D
 let a:Fin D.card:=⟨0,by omega⟩
 let b:Fin D.card:=⟨m,by omega⟩
 let c:Fin D.card:=⟨m+ m,by omega⟩
 let d:Fin D.card:=⟨m+ m+ m,by omega⟩
 let g:Gates:=⟨e a,e b,e c,e d,e.strictMono (by change 0< m; omega),
   e.strictMono (by change m< m+ m; omega),
   e.strictMono (by change m+ m< m+ m+ m; omega)⟩
 have zeroBand:m≤(D.filter (fun t=>g.a≤ t∧t< g.b)).card:=by
   simpa only [g,a,b,e,Nat.zero_add] using zf8 D 0 m (by omega)
 have oneBand:m≤(D.filter (fun t=>g.b≤ t∧t< g.c)).card :=
   zf8 D m m (by omega)
 have twoBand:m≤(D.filter (fun t=>g.c≤ t∧t< g.d)).card :=
   zf8 D (m+ m) m (by omega)
 have wrapBand:m≤(D.filter (fun t=>g.d≤ t)).card :=
   zf9 D (m+ m+ m) m (by omega) room
 have ordered (x y:ℝ) (le:x≤ y) (opposite:¬ near (band g x) (band g y)) :
     D.card≤8* betweenCount D x y∧D.card≤8* outsideCount D x y:=by
   have between (P:ℝ→ Prop) [DecidablePred P] (count:m≤(D.filter P).card)
       (inside:∀ t,P t→ x< t∧t< y):D.card≤8* betweenCount D x y:=by
     apply ample.trans (Nat.mul_le_mul_left _ (count.trans (Finset.card_le_card ?_)))
     intro t ht
     have h:=Finset.mem_filter.mp ht
     simpa only [betweenCount,Finset.mem_filter,min_eq_left le,max_eq_right le] using
       And.intro h.1 (inside t h.2)
   have outside (P:ℝ→ Prop) [DecidablePred P] (count:m≤(D.filter P).card)
       (away:∀ t,P t→ t< x∨y< t):D.card≤8* outsideCount D x y:=by
     apply ample.trans (Nat.mul_le_mul_left _ (count.trans (Finset.card_le_card ?_)))
     intro t ht
     have h:=Finset.mem_filter.mp ht
     simpa only [outsideCount,Finset.mem_filter,min_eq_left le,max_eq_right le] using
       And.intro h.1 (away t h.2)
   rcases zfv g le opposite with ⟨xLow,yMid,yHigh⟩ |
     ⟨xLow,yMid,yHigh⟩ | ⟨xLow,xHigh,yHigh⟩
   · exact ⟨between _ zeroBand (fun _ ht=>⟨xLow.trans_le ht.1,ht.2.trans_le yMid⟩),
       outside _ twoBand (fun _ ht=>Or.inr (yHigh.trans_le ht.1))⟩
   · exact ⟨between _ oneBand (fun _ ht=>⟨xLow.trans_le ht.1,ht.2.trans_le yMid⟩),
       outside _ wrapBand (fun _ ht=>Or.inr (yHigh.trans_le ht))⟩
   · exact ⟨between _ twoBand (fun _ ht=>⟨xHigh.trans_le ht.1,ht.2.trans_le yHigh⟩),
       outside _ zeroBand (fun _ ht=>Or.inl (ht.2.trans_le xLow))⟩
 refine ⟨g,D.orderEmbOfFin_mem rfl a,D.orderEmbOfFin_mem rfl b,
   D.orderEmbOfFin_mem rfl c,D.orderEmbOfFin_mem rfl d,?_⟩
 intro x y opposite
 rcases le_total x y with forward | backward
 · exact ordered x y forward opposite
 · simpa only [betweenCount,outsideCount,min_comm y x,max_comm y x] using
     ordered y x backward (fun h=>opposite (ze7 h))
end RP
namespace RP
open RX.CellGrid RX.GridIndex RX.BoundaryTime
private lemma zaZ (g:Gates) (t:ℝ) :
   band g t=0↔g.a≤ t∧t< g.b:=by
 unfold band
 split_ifs with ha hb hc hd
 · exact iff_of_false (by decide) (fun h=>ha.not_ge h.1)
 · exact iff_of_true rfl ⟨le_of_not_gt ha,hb⟩
 · exact iff_of_false (by decide) (fun h=>hb h.2)
 · exact iff_of_false (by decide) (fun h=>hb h.2)
 · exact iff_of_false (by decide) (fun h=>hb h.2)
private lemma zaY (g:Gates) (t:ℝ) :
   band g t=1↔g.b≤ t∧t< g.c:=by
 unfold band
 split_ifs with ha hb hc hd
 · exact iff_of_false (by decide) (fun h=>(ha.trans g.ab).not_ge h.1)
 · exact iff_of_false (by decide) (fun h=>hb.not_ge h.1)
 · exact iff_of_true rfl ⟨le_of_not_gt hb,hc⟩
 · exact iff_of_false (by decide) (fun h=>hc h.2)
 · exact iff_of_false (by decide) (fun h=>hc h.2)
private lemma za6 {W:Finset Site} {x y:Site} (h:edge W x y):x≠ y:=by
 intro same
 subst y
 rcases h with ⟨_,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩
 · have wrong:=congrArg Prod.fst eq
   change x.1= x.1+1 at wrong
   omega
 · have wrong:=congrArg Prod.fst eq
   change x.1= x.1+1 at wrong
   omega
 · have wrong:=congrArg Prod.snd eq
   change x.2= x.2+1 at wrong
   omega
 · have wrong:=congrArg Prod.snd eq
   change x.2= x.2+1 at wrong
   omega
lemma zdF (W:Finset Site) (τ:Site→ℝ) (g:Gates)
   (inj:∀ x y,(∃ z,edge W x z)→(∃ z,edge W y z)→τ x=τ y→ x= y)
   (order:∀ x y,edge W x y→τ x<τ y→ gap (times W τ) (τ x) (τ y))
   (two:∀ x,(∃ y,edge W x y)→∃ u v,u≠ v∧edge W x u∧edge W x v)
   (a:times W τ g.a) (b:times W τ g.b) (c:times W τ g.c) (d:times W τ g.d) :
   ∃ p q,edge W p q∧band g (τ p)=0∧band g (τ q)=1 ∧
     ∀ x y,edge W x y→ band g (τ x)=0→ band g (τ y)=1→ x= p∧y= q:=by
 obtain ⟨q,hasQ,timeQ⟩:=b
 have aq:g.a<τ q:=timeQ.symm ▸ g.ab
 have qc:τ q< g.c:=timeQ.symm ▸ g.bc
 obtain ⟨u,v,different,qu,qv⟩:=two q hasQ
 have hasU:∃ y,edge W u y:=⟨q,zcP W q u qu⟩
 have hasV:∃ y,edge W v y:=⟨q,zcP W q v qv⟩
 have oneBefore:∃ p,edge W p q∧τ p<τ q:=by
   by_cases earlierU:τ u<τ q
   · exact ⟨u,zcP W q u qu,earlierU⟩
   by_cases earlierV:τ v<τ q
   · exact ⟨v,zcP W q v qv,earlierV⟩
   have lateU:τ q<τ u:=lt_of_le_of_ne (le_of_not_gt earlierU)
     (fun eq=>za6 qu (inj q u hasQ hasU eq))
   have lateV:τ q<τ v:=lt_of_le_of_ne (le_of_not_gt earlierV)
     (fun eq=>za6 qv (inj q v hasQ hasV eq))
   have notInterval (s r:Site) (hqr:edge W q r)
       (low:τ q<τ s) (high:τ s<τ r) (has:∃ z,edge W s z):False:=by
     rcases order q r hqr (low.trans high) with empty | outside
     · exact empty (τ s) ⟨s,has,rfl⟩ ⟨low,high⟩
     · exact outside g.a a (Or.inl aq)
   rcases lt_or_gt_of_ne (fun eq=>different (inj u v hasU hasV eq)) with uv | vu
   · exact (notInterval u v qv lateU uv hasU).elim
   · exact (notInterval v u qu lateV vu hasV).elim
 obtain ⟨p,pq,pt⟩:=oneBefore
 have straightGap {x y:Site} (xy:edge W x y) (lt:τ x<τ y) (yd:τ y< g.d) :
     ∀ t,times W τ t→¬ (τ x< t∧t<τ y) :=
   (order x y xy lt).resolve_right (fun empty=>empty g.d d (Or.inr yd))
 have knownGap:=(order p q pq pt).resolve_right (fun empty=>empty g.c c (Or.inr qc))
 have ap:g.a≤τ p:=by
   apply le_of_not_gt
   intro low
   exact knownGap g.a a ⟨low,aq⟩
 have knownP:band g (τ p)=0:=(zaZ g _).mpr ⟨ap,pt.trans_eq timeQ⟩
 have knownQ:band g (τ q)=1:=(zaY g _).mpr ⟨timeQ.ge,qc⟩
 refine ⟨p,q,pq,knownP,knownQ,?_⟩
 intro x y edgeXY first second
 obtain ⟨_,xb⟩:=(zaZ g _).mp first
 obtain ⟨by',yc⟩:=(zaY g _).mp second
 have xyGap:=straightGap edgeXY (xb.trans_le by') (yc.trans g.cd)
 have yAt:τ y= g.b:=le_antisymm (le_of_not_gt (fun after =>
   xyGap g.b ⟨q,hasQ,timeQ⟩ ⟨xb,after⟩)) by'
 have yEq:y= q:=inj y q ⟨x,zcP W x y edgeXY⟩ hasQ (yAt.trans timeQ.symm)
 refine ⟨?_,yEq⟩
 by_contra different
 have both:τ x≠τ p :=
   fun eq=>different (inj x p ⟨y,edgeXY⟩ ⟨q,pq⟩ eq)
 rcases lt_or_gt_of_ne both with left | right
 · exact xyGap (τ p) ⟨p,⟨q,pq⟩,rfl⟩ ⟨left,pt.trans_eq (timeQ.trans yAt.symm)⟩
 · exact knownGap (τ x) ⟨x,⟨y,edgeXY⟩,rfl⟩ ⟨right,xb.trans_eq timeQ.symm⟩
end RP
namespace RP
open RX.CellGrid
private def northShift:Site ≃ Site where
 toFun:=north
 invFun p:=(p.1,p.2 - 1)
 left_inv p:=by simp [north]
 right_inv p:=by simp [north]
private def eastShift:Site ≃ Site where
 toFun:=east
 invFun p:=(p.1 - 1,p.2)
 left_inv p:=by simp [east]
 right_inv p:=by simp [east]
private lemma zcH (W:Finset Site) (advance:Site ≃ Site) (f:Site→ℤ) :
   (∑ p∈W,(f p - f (advance p))) =
     ∑ p∈W,((if advance.symm p∈W then 0 else f p) -
       (if advance p∈W then 0 else f (advance p))):=by
 have reindex :
     (∑ p∈W.filter (fun p=>advance p∈W),f (advance p)) =
       ∑ p∈W.filter (fun p=>advance.symm p∈W),f p:=by
   refine Finset.sum_bij (fun p _=>advance p) ?_ ?_ ?_ ?_
   · intro p hp
     obtain ⟨here,there⟩:=Finset.mem_filter.mp hp
     exact Finset.mem_filter.mpr ⟨there,by simpa only [Equiv.symm_apply_apply] using here⟩
   · exact fun p _ q _ eq=>advance.injective eq
   · intro q hq
     obtain ⟨there,here⟩:=Finset.mem_filter.mp hq
     exact ⟨advance.symm q,Finset.mem_filter.mpr
       ⟨here,by simpa only [Equiv.apply_symm_apply] using there⟩,advance.apply_symm_apply q⟩
   · exact fun _ _=>rfl
 let interiorTerm (p:Site):=(if advance.symm p∈W then f p else 0) -
   (if advance p∈W then f (advance p) else 0)
 let boundaryTerm (p:Site):=(if advance.symm p∈W then 0 else f p) -
   (if advance p∈W then 0 else f (advance p))
 have cancel:(∑ p∈W,interiorTerm p)=0:=by
   dsimp only [interiorTerm]
   rw [Finset.sum_sub_distrib,←Finset.sum_filter,←Finset.sum_filter,reindex,sub_self]
 calc
   _=∑ p∈W,(interiorTerm p+ boundaryTerm p):=by
     apply Finset.sum_congr rfl
     intro p _
     by_cases before:advance.symm p∈W <;> by_cases after:advance p∈W <;>
       simp only [interiorTerm,boundaryTerm,before,after,if_true,if_false] <;> ring
   _= _:=by rw [Finset.sum_add_distrib,cancel,zero_add]
private lemma zcG (W:Finset Site) (advance:Site ≃ Site) (f g:Site→ℤ)
   (boundary:∀ p,¬ (p∈W↔advance.symm p∈W)→ f p= g p) :
   (∑ p∈W,(f p - f (advance p)))=∑ p∈W,(g p - g (advance p)):=by
 rw [zcH W advance f,zcH W advance g]
 apply Finset.sum_congr rfl
 intro p hp
 have entering:(if advance.symm p∈W then 0 else f p) =
     (if advance.symm p∈W then 0 else g p):=by
   by_cases before:advance.symm p∈W
   · simp [before]
   · simp only [before,if_false]
     exact boundary p (fun eq=>before (eq.mp hp))
 have leaving:(if advance p∈W then 0 else f (advance p)) =
     (if advance p∈W then 0 else g (advance p)):=by
   by_cases after:advance p∈W
   · simp [after]
   · simp only [after,if_false]
     exact boundary (advance p) (fun eq=>after (eq.mpr (by simpa only [Equiv.symm_apply_apply] using hp)))
 rw [entering,leaving]
lemma zdx (W:Finset Site) (h v h' v' φ:Site→ℤ)
   (horizontal:∀ p,¬ (p∈W↔(p.1,p.2 - 1)∈W) →
     h p - h' p=φ (east p) - φ p)
   (vertical:∀ p,¬ (p∈W↔(p.1 - 1,p.2)∈W) →
     v p - v' p=φ (north p) - φ p) :
   (∑ p∈W,(h p+ v (east p) - h (north p) - v p)) =
     ∑ p∈W,(h' p+ v' (east p) - h' (north p) - v' p):=by
 apply sub_eq_zero.mp
 calc
   _=(∑ p∈W,((h p - h' p) - (h (north p) - h' (north p)))) -
       (∑ p∈W,((v p - v' p) - (v (east p) - v' (east p)))):=by
     rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
     exact Finset.sum_congr rfl fun p _=>by ring
   _=(∑ p∈W,((φ (east p) - φ p) - (φ (east (north p)) - φ (north p)))) -
       (∑ p∈W,((φ (north p) - φ p) - (φ (north (east p)) - φ (east p)))) :=
     congrArg₂ (· - ·) (zcG W northShift _ _ horizontal)
       (zcG W eastShift _ _ vertical)
   _=0:=by
     rw [←Finset.sum_sub_distrib]
     apply Finset.sum_eq_zero
     intro p _
     rw [show east (north p)= north (east p) by rfl]
     ring
end RP
namespace RP
open RX.CellGrid RX.GridIndex
private def edgeStep (d:Bool) (x:Site):=if d then east x else north x
private def edgeBoundary (W:Finset Site) (d:Bool) (x:Site) :=
 if d then hor W x else ver W x
private lemma zfy {W:Finset Site} {d:Bool} {x:Site}
   (hx:edgeBoundary W d x):edge W x (edgeStep d x):=by
 cases d
 · exact Or.inr (Or.inr (Or.inl ⟨hx,rfl⟩))
 · exact Or.inl ⟨hx,rfl⟩
private lemma zcQ {W:Finset Site} {x y:Site} (h:edge W x y) :
   edge W y x:=by
 unfold edge at *
 tauto
private lemma zfz {d e:Bool} {x y:Site}
   (same:(x= y∧edgeStep d x= edgeStep e y) ∨
     (x= edgeStep e y∧edgeStep d x= y)):d= e∧x= y:=by
 cases d <;> cases e <;>
   simp [edgeStep,east,north,Prod.ext_iff] at same ⊢ <;> omega
private lemma zhi {α:Type} [DecidableEq α] (W:Finset α)
   {x y:α} (different:¬ (x∈W↔y∈W)) {charge:ℤ} (nonzero:charge≠0) :
   (if x∈W then charge else 0) - (if y∈W then charge else 0)≠0:=by
 by_cases hx:x∈W
 · have hy:y∉ W:=fun hy=>different (iff_of_true hx hy)
   simpa only [if_pos hx,if_neg hy,sub_zero] using nonzero
 · have hy:y∈W:=by
     by_contra no
     exact different (iff_of_false hx no)
   simpa only [if_neg hx,if_pos hy,zero_sub,neg_ne_zero] using nonzero
lemma zhj (W:Finset Site) (c:Site→ Color) (p q:Site)
   (e:edge W p q) (a:c p=0) (b:c q=1)
   (unique:∀ x y,edge W x y→ c x=0→ c y=1→ x= p∧y= q) :
   circulation W c≠0:=by
 classical
 have location:∃ d:Bool,∃ z:Site,edgeBoundary W d z ∧
     ((z= p∧edgeStep d z= q)∨(z= q∧edgeStep d z= p)):=by
   rcases e with ⟨hp,hpq⟩ | ⟨hq,hqp⟩ | ⟨hp,hpq⟩ | ⟨hq,hqp⟩
   · exact ⟨true,p,hp,Or.inl ⟨rfl,hpq.symm⟩⟩
   · exact ⟨true,q,hq,Or.inr ⟨rfl,hqp.symm⟩⟩
   · exact ⟨false,p,hp,Or.inl ⟨rfl,hpq.symm⟩⟩
   · exact ⟨false,q,hq,Or.inr ⟨rfl,hqp.symm⟩⟩
 obtain ⟨d,z,boundary,ends⟩:=location
 let δ:=jump (c z) (c (edgeStep d z))
 have δnz:δ≠0:=by
   rcases ends with ⟨start,finish⟩ | ⟨start,finish⟩
   · dsimp only [δ]
     rw [start] at finish
     rw [start,finish,a,b]
     decide
   · dsimp only [δ]
     rw [start] at finish
     rw [start,finish,b,a]
     decide
 have located {x y:Site} (edgeXY:edge W x y) (nz:jump (c x) (c y)≠0) :
     (x= p∧y= q)∨(x= q∧y= p):=by
   by_cases forward:c x=0∧c y=1
   · exact Or.inl (unique x y edgeXY forward.1 forward.2)
   by_cases backward:c x=1∧c y=0
   · exact Or.inr ((unique y x (zcQ edgeXY) backward.2 backward.1).symm)
   exact (nz (by simp only [jump,forward,backward,if_false])).elim
 have key (b':Bool) (x:Site) (bd:edgeBoundary W b' x)
     (nz:jump (c x) (c (edgeStep b' x))≠0):b'= d∧x= z:=by
   apply zfz
   rcases ends with ⟨hs,ht⟩ | ⟨hs,ht⟩ <;>
     rcases located (zfy bd) nz with ⟨hu,hv⟩ | ⟨hu,hv⟩
   · exact Or.inl ⟨hu.trans hs.symm,hv.trans ht.symm⟩
   · exact Or.inr ⟨hu.trans ht.symm,hv.trans hs.symm⟩
   · exact Or.inr ⟨hu.trans ht.symm,hv.trans hs.symm⟩
   · exact Or.inl ⟨hu.trans hs.symm,hv.trans ht.symm⟩
 let charge (e:Bool) (x:Site):=if e= d∧x= z then δ else 0
 have agreement (e:Bool) (x:Site) (bd:edgeBoundary W e x) :
     jump (c x) (c (edgeStep e x))= charge e x:=by
   by_cases onEdge:e= d∧x= z
   · rw [show charge e x=δ from if_pos onEdge,onEdge.1,onEdge.2]
   · rw [show charge e x=0 from if_neg onEdge]
     exact Classical.not_not.mp (fun nonzero=>onEdge (key e x bd nonzero))
 have flux:circulation W c=∑ x∈W,
     (charge true x+ charge false (east x) - charge true (north x) - charge false x):=by
   unfold circulation
   apply zdx W (fun x=>jump (c x) (c (east x))) (fun x=>jump (c x) (c (north x)))
     (charge true) (charge false) (fun _=>0)
   · intro x hx
     change jump (c x) (c (edgeStep true x)) - charge true x=0 - 0
     rw [agreement true x hx,sub_self,sub_self]
   · intro x hx
     change jump (c x) (c (edgeStep false x)) - charge false x=0 - 0
     rw [agreement false x hx,sub_self,sub_self]
 have eastEq (x:Site):east x= z↔x=(z.1 - 1,z.2):=by
   simp only [east,Prod.ext_iff]
   omega
 have northEq (x:Site):north x= z↔x=(z.1,z.2 - 1):=by
   simp only [north,Prod.ext_iff]
   omega
 cases d
 · have oneTerm:circulation W c =
       (if (z.1 - 1,z.2)∈W then δ else 0) - (if z∈W then δ else 0):=by
     rw [flux]
     simp only [charge,Bool.true_eq_false,false_and,if_false,true_and,zero_add,sub_zero,
       eastEq,Finset.sum_sub_distrib,Finset.sum_ite_eq']
   rw [oneTerm]
   change ver W z at boundary
   exact zhi W (fun eq=>boundary eq.symm) δnz
 · have oneTerm:circulation W c =
       (if z∈W then δ else 0) - (if (z.1,z.2 - 1)∈W then δ else 0):=by
     rw [flux]
     simp only [charge,Bool.false_eq_true,false_and,if_false,true_and,add_zero,sub_zero,
       northEq,Finset.sum_sub_distrib,Finset.sum_ite_eq']
   rw [oneTerm]
   change hor W z at boundary
   exact zhi W boundary δnz
end RP
namespace RP
open RX.Definitions RX.Regions RX.CellGrid
open RX.GridIndex RX.BoundaryTime
lemma zaw {P:Region} {γ:ℝ→ Point}
   (cont:ContinuousOn γ (Set.Icc 0 1)) (ends:γ 0=γ 1)
   (inj:Set.InjOn γ (Set.Ico 0 1)) (image:γ '' Set.Icc 0 1= frontier P)
   {a b u v:ℝ} (ha:a∈Set.Ico 0 1) (hb:b∈Set.Ico 0 1)
   (hu:u∈Set.Ico 0 1) (hv:v∈Set.Ico 0 1)
   (order:a< u∧u< b) (other:v< a∨b< v)
   {L:Region} (conn:IsPreconnected L) (sub:L⊆ frontier P)
   (first:γ a∈L) (last:γ b∈L):γ u∈L∨γ v∈L:=by
 let l:=min u v
 let r:=max u v
 let middle:Set ℝ:=Set.Icc l r
 let outer:Set ℝ:=Set.Icc 0 l∪Set.Icc r 1
 let A:=γ '' middle
 let B:=γ '' outer
 have l0:0≤ l:=le_min hu.1 hv.1
 have r1:r<1:=max_lt hu.2 hv.2
 have l_r:l≤ r:=min_le_max
 have middleSub:middle⊆ Set.Icc 0 1 :=
   fun _ ht=>⟨l0.trans ht.1,ht.2.trans r1.le⟩
 have outerSub:outer⊆ Set.Icc 0 1:=by
   rintro t (ht | ht)
   · exact ⟨ht.1,ht.2.trans (l_r.trans r1.le)⟩
   · exact ⟨(l0.trans l_r).trans ht.1,ht.2⟩
 have closedA:IsClosed A :=
   (isCompact_Icc.image_of_continuousOn (cont.mono middleSub)).isClosed
 have closedB:IsClosed B :=
   ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (cont.mono outerSub)).isClosed
 have cover:L⊆ A∪B:=by
   intro z hz
   have rim:=sub hz
   rw [←image] at rim
   obtain ⟨t,ht,rfl⟩:=rim
   by_cases hl:t≤ l
   · exact Or.inr ⟨t,Or.inl ⟨ht.1,hl⟩,rfl⟩
   · by_cases hr:r≤ t
     · exact Or.inr ⟨t,Or.inr ⟨hr,ht.2⟩,rfl⟩
     · exact Or.inl ⟨t,⟨le_of_not_ge hl,le_of_not_ge hr⟩,rfl⟩
 have touches:(L∩A).Nonempty∧(L∩B).Nonempty:=by
   rcases other with vu | uv
   · have vu':v≤ u:=(vu.trans order.1).le
     have midA:a∈middle:=by
       change min u v≤ a∧a≤ max u v
       rw [min_eq_right vu',max_eq_left vu']
       exact ⟨vu.le,order.1.le⟩
     have outB:b∈outer:=by
       refine Or.inr ⟨?_,hb.2.le⟩
       change max u v≤ b
       rw [max_eq_left vu']
       exact order.2.le
     exact ⟨⟨γ a,first,⟨a,midA,rfl⟩⟩,⟨γ b,last,⟨b,outB,rfl⟩⟩⟩
   · have uv':u≤ v:=(order.2.trans uv).le
     have midB:b∈middle:=by
       change min u v≤ b∧b≤ max u v
       rw [min_eq_left uv',max_eq_right uv']
       exact ⟨order.2.le,uv.le⟩
     have outA:a∈outer:=by
       refine Or.inl ⟨ha.1,?_⟩
       change a≤ min u v
       rw [min_eq_left uv']
       exact order.1.le
     exact ⟨⟨γ b,last,⟨b,midB,rfl⟩⟩,⟨γ a,first,⟨a,outA,rfl⟩⟩⟩
 obtain ⟨z,hz,inA,inB⟩:=isPreconnected_closed_iff.mp conn A B closedA closedB cover touches.1 touches.2
 obtain ⟨s,hs,rfl⟩:=inA
 obtain ⟨t,ht,equal⟩:=inB
 have hs':s∈Set.Ico 0 1:=⟨l0.trans hs.1,hs.2.trans_lt r1⟩
 have isMarked:s= l∨s= r:=by
   rcases (outerSub ht).2.lt_or_eq with under | lastTime
   · have same:=inj ⟨(outerSub ht).1,under⟩ hs' equal
     subst t
     rcases ht with left | right
     · exact Or.inl (le_antisymm left.2 hs.1)
     · exact Or.inr (le_antisymm hs.2 right.1)
   · have zero:(0:ℝ)∈Set.Ico 0 1:=⟨le_rfl,zero_lt_one⟩
     have eqZero:γ 0=γ s:=ends.trans (lastTime ▸ equal)
     have timeZero:=inj zero hs' eqZero
     exact Or.inl (le_antisymm (timeZero ▸ l0) hs.1)
 rcases le_total u v with uv | vu
 · rcases isMarked with atL | atR
   · exact Or.inl ((atL.trans (min_eq_left uv)) ▸ hz)
   · exact Or.inr ((atR.trans (max_eq_right uv)) ▸ hz)
 · rcases isMarked with atL | atR
   · exact Or.inr ((atL.trans (min_eq_right vu)) ▸ hz)
   · exact Or.inl ((atR.trans (max_eq_left vu)) ▸ hz)
private lemma zd3 {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   {p z:Site} (h:node f g z∈Set.uIcc (node f g p) (node f g (east p))) :
   z= p∨z= east p:=by
 rw [zdX hf] at h
 have y:z.2= p.2:=hg.injective (Set.mem_singleton_iff.mp h.2)
 have lo:p.1≤ z.1:=hf.le_iff_le.mp h.1.1
 have hi:z.1≤ p.1+1:=hf.le_iff_le.mp h.1.2
 by_cases x:z.1= p.1
 · exact Or.inl (Prod.ext x y)
 · exact Or.inr (Prod.ext (show z.1= p.1+1 by omega) y)
private lemma zh3 {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   {p z:Site} (h:node f g z∈Set.uIcc (node f g p) (node f g (north p))) :
   z= p∨z= north p:=by
 rw [zhX hg] at h
 have x:z.1= p.1:=hf.injective (Set.mem_singleton_iff.mp h.1)
 have lo:p.2≤ z.2:=hg.le_iff_le.mp h.2.1
 have hi:z.2≤ p.2+1:=hg.le_iff_le.mp h.2.2
 by_cases y:z.2= p.2
 · exact Or.inl (Prod.ext x y)
 · exact Or.inr (Prod.ext x (show z.2= p.2+1 by omega))
lemma zcL {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   {W:Finset Site} {x y z:Site} (e:edge W x y)
   (h:node f g z∈Set.uIcc (node f g x) (node f g y)):z= x∨z= y:=by
 rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
 · exact zd3 hf hg h
 · rw [Set.uIcc_comm] at h
   exact (zd3 hf hg h).symm
 · exact zh3 hf hg h
 · rw [Set.uIcc_comm] at h
   exact (zh3 hf hg h).symm
lemma zcN {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   {W:Finset Site} {x y:Site} (e:edge W x y) :
   IsPreconnected (Set.uIcc (node f g x) (node f g y)):=by
 rcases e with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
 · rw [zdX hf]
   exact isPreconnected_Icc.prod isPreconnected_singleton
 · rw [Set.uIcc_comm,zdX hf]
   exact isPreconnected_Icc.prod isPreconnected_singleton
 · rw [zhX hg]
   exact isPreconnected_singleton.prod isPreconnected_Icc
 · rw [Set.uIcc_comm,zhX hg]
   exact isPreconnected_singleton.prod isPreconnected_Icc
lemma zcR {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) {γ:ℝ→ Point}
   (cont:ContinuousOn γ (Set.Icc 0 1)) (ends:γ 0=γ 1)
   (inj:Set.InjOn γ (Set.Ico 0 1)) (image:γ '' Set.Icc 0 1= frontier (mosaic f g W))
   (τ:Site→ℝ)
   (located:∀ x,(∃ y,edge W x y)→τ x∈Set.Ico 0 1∧γ (τ x)= node f g x)
   {x y:Site} (hxy:edge W x y) (lt:τ x<τ y) :
   gap (times W τ) (τ x) (τ y):=by
 classical
 by_cases inner:∃ u,times W τ u∧(τ x< u∧u<τ y)
 · right
   intro v hv outside
   obtain ⟨u,hu,order⟩:=inner
   obtain ⟨p,hp,rfl⟩:=hu
   obtain ⟨q,hq,rfl⟩:=hv
   have atX:=located x ⟨y,hxy⟩
   have atY:=located y ⟨x,zcP W x y hxy⟩
   have atP:=located p hp
   have atQ:=located q hq
   have start:γ (τ x)∈Set.uIcc (node f g x) (node f g y):=by
     rw [atX.2]
     exact Set.left_mem_uIcc
   have stop:γ (τ y)∈Set.uIcc (node f g x) (node f g y):=by
     rw [atY.2]
     exact Set.right_mem_uIcc
   rcases zaw cont ends inj image atX.1 atY.1 atP.1 atQ.1 order outside
       (zcN hf hg hxy) (zcI hf hg hxy) start stop with inP | inQ
   · rw [atP.2] at inP
     rcases zcL hf hg hxy inP with rfl | rfl
     · exact (lt_irrefl _ order.1).elim
     · exact (lt_irrefl _ order.2).elim
   · rw [atQ.2] at inQ
     rcases zcL hf hg hxy inQ with rfl | rfl <;> rcases outside with before | after
     · exact lt_irrefl _ before
     · exact (not_lt_of_gt lt) after
     · exact (not_lt_of_gt lt) before
     · exact lt_irrefl _ after
 · exact Or.inl (fun u hu order=>inner ⟨u,hu,order⟩)
end RP
namespace RP
open RX.Definitions RX.Regions RX.CellGrid
open RX.GridIndex RX.BoundaryTime
open scoped Classical
lemma za5 {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) {γ:ℝ→ Point} (cont:ContinuousOn γ (Set.Icc 0 1))
   (ends:γ 0=γ 1) (inj:Set.InjOn γ (Set.Ico 0 1))
   (image:γ '' Set.Icc 0 1= frontier (mosaic f g W))
   (large:32≤ sides (mosaic f g W)) :
   ∃ (t:Point→ℝ) (D:Finset ℝ) (col:Point→ Color),
     (∀ p∈frontier (mosaic f g W),t p∈Set.Ico 0 1∧γ (t p)= p) ∧
     (∀ u,u∈D↔∃ z∈corners (mosaic f g W),t z.1= u) ∧
     (∀ p q,¬ near (col p) (col q) →
       sides (mosaic f g W)≤16* betweenCount D (t p) (t q) ∧
       sides (mosaic f g W)≤16* outsideCount D (t p) (t q)) ∧
     circulation W (col∘ node f g)≠0:=by
 have onTraversal (p:Point) (hp:p∈frontier (mosaic f g W)) :
     ∃ a∈Set.Ico (0:ℝ) 1,γ a= p:=by
   rw [←image] at hp
   obtain ⟨u,hu,rfl⟩:=hp
   rcases hu.2.lt_or_eq with lt | rfl
   · exact ⟨u,⟨hu.1,lt⟩,rfl⟩
   · exact ⟨0,⟨le_rfl,zero_lt_one⟩,ends⟩
 choose! t tRange tValue using onTraversal
 have tInj:Set.InjOn t (frontier (mosaic f g W)):=by
   intro p hp q hq same
   exact (tValue p hp).symm.trans ((congrArg γ same).trans (tValue q hq))
 obtain ⟨D,spec,count,occupied⟩:=zb0 hf hg W t tInj
 obtain ⟨gates,ga,gb,gc,gd,spacing⟩:=zbA D (by omega)
 let τ:=t∘ node f g
 let col:=band gates∘ t
 have rim (x:Site) (hx:∃ y,edge W x y):node f g x∈frontier (mosaic f g W) :=
   (zfb hf hg W x).mpr hx
 have located (x:Site) (hx:∃ y,edge W x y) :
     τ x∈Set.Ico 0 1∧γ (τ x)= node f g x:=⟨tRange _ (rim x hx),tValue _ (rim x hx)⟩
 have distinct (x y:Site) (hx:∃ w,edge W x w) (hy:∃ w,edge W y w)
     (eq:τ x=τ y):x= y:=by
   have same:=tInj (rim x hx) (rim y hy) eq
   exact Prod.ext (hf.injective (congrArg Prod.fst same)) (hg.injective (congrArg Prod.snd same))
 have order (x y:Site) (exy:edge W x y) (lt:τ x<τ y) :
     gap (times W τ) (τ x) (τ y) :=
   zcR hf hg W cont ends inj image τ located exy lt
 obtain ⟨p,q,edgePQ,zero,one,unique⟩ :=
   zdF W τ gates distinct order (zdR W)
     (occupied _ ga) (occupied _ gb) (occupied _ gc) (occupied _ gd)
 refine ⟨t,D,col,fun p hp=>⟨tRange p hp,tValue p hp⟩,spec,?_,?_⟩
 · intro p q apart
   obtain ⟨between,outside⟩:=spacing (t p) (t q) apart
   exact ⟨by omega,by omega⟩
 · exact zhj W (col∘ node f g) p q edgePQ zero one unique
end RP
namespace RP
open RX.Definitions RX.Regions RX.LinkChains RX.BoundaryRays
private lemma zft {a b p:ℝ}
   (hp:p∈Set.uIcc a b) (left:p≠ a) (right:p≠ b) :
   ∀ s,∃ δ:ℝ,0<δ∧∀ t∈Set.Ioo 0 δ,offset p t s∈Set.uIcc a b:=by
 have lo:min a b< p:=lt_of_le_of_ne hp.1 (min_choice a b |>.elim
   (fun h=>fun e=>left (e.symm.trans h)) (fun h=>fun e=>right (e.symm.trans h)))
 have hi:p< max a b:=lt_of_le_of_ne hp.2 (max_choice a b |>.elim
   (fun h=>fun e=>left (e.trans h)) (fun h=>fun e=>right (e.trans h)))
 intro s
 cases s
 · refine ⟨p - min a b,sub_pos.mpr lo,?_⟩
   intro t ht
   exact ⟨by simpa [offset] using (le_of_lt (by linarith only [ht.2]:min a b< p-t)),
     by simpa [offset] using (le_of_lt (by linarith only [ht.1,hi]:p-t< max a b))⟩
 · refine ⟨max a b - p,sub_pos.mpr hi,?_⟩
   intro t ht
   exact ⟨by simpa [offset] using (le_of_lt (by linarith only [ht.1,lo]:min a b< p+t)),
     by simpa [offset] using (le_of_lt (by linarith only [ht.2]:p+t< max a b))⟩
private lemma zfi {k t:ℝ} (ht:0< t) (s:Bool):offset k t s≠ k:=by
 cases s <;> simp only [offset,Bool.false_eq_true,if_false,if_true] <;> linarith
private lemma zeL {a b p:Point} (axis:aligned a b)
   (hit:p∈Set.uIcc a b) (left:p≠ a) (right:p≠ b) :
   ∃ v:Bool,(∀ s,germ (Set.uIcc a b) p v s) ∧
     ∀ s t,0< t→ ray p (!v) s t∉ Set.uIcc a b:=by
 rw [Set.uIcc_prod_eq] at hit ⊢
 rcases axis with fixed | fixed
 · have fixedP:p.1= a.1:=by simpa [←fixed] using hit.1
   have neqLeft:p.2≠ a.2:=fun eq=>left (Prod.ext fixedP eq)
   have neqRight:p.2≠ b.2:=fun eq=>right (Prod.ext (fixedP.trans fixed) eq)
   refine ⟨true,?_,?_⟩
   · intro s
     obtain ⟨δ,pos,vary⟩:=zft hit.2 neqLeft neqRight s
     exact ⟨δ,pos,fun t ht=>⟨hit.1,vary t ht⟩⟩
   · intro s t ht hr
     have h:offset p.1 t s= a.1:=by
       simpa [ray,←fixed] using hr.1
     exact zfi ht s (h.trans fixedP.symm)
 · have fixedP:p.2= a.2:=by simpa [←fixed] using hit.2
   have neqLeft:p.1≠ a.1:=fun eq=>left (Prod.ext eq fixedP)
   have neqRight:p.1≠ b.1:=fun eq=>right (Prod.ext eq (fixedP.trans fixed))
   refine ⟨false,?_,?_⟩
   · intro s
     obtain ⟨δ,pos,vary⟩:=zft hit.1 neqLeft neqRight s
     exact ⟨δ,pos,fun t ht=>⟨vary t ht,hit.2⟩⟩
   · intro s t ht hr
     have h:offset p.2 t s= a.2:=by
       simpa [ray,←fixed] using hr.2
     exact zfi ht s (h.trans fixedP.symm)
private lemma zga (p:Point) (v s:Bool) {t:ℝ} (ht:0≤ t) :
   dist (ray p v s t) p= t:=by
 obtain ⟨x,y⟩:=p
 cases v <;> cases s <;>
   simp only [ray,offset,Bool.false_eq_true,if_false,if_true,
     dist_prod_same_left,dist_prod_same_right,Real.dist_eq] <;>
   simp only [show x - t - x= -t by ring,show x+ t - x= t by ring,
     show y - t - y= -t by ring,show y+ t - y= t by ring,abs_neg,abs_of_nonneg ht]
lemma zav {l:ℕ} {x:ℕ→ Point} {p:Point}
   (axis:axisChain Set.univ l x) (simple:simpleChain l x)
   (hit:p∈trace l x) (away:p∉ vertices l x) :
   ∃ v:Bool,(∀ s,germ (trace l x) p v s) ∧
     ∀ s,∃ δ:ℝ,0<δ∧∀ t∈Set.Ioo 0 δ,ray p (!v) s t∉ trace l x:=by
 obtain ⟨i,hi,onLink⟩:=hit
 have noVertex (j:ℕ) (hj:j≤ l):p≠ x j :=
   fun eq=>away ⟨j,hj,eq.symm⟩
 have unique (j:ℕ) (hj:j< l) (meet:p∈Set.uIcc (x j) (x (j+1))):j= i:=by
   rcases lt_trichotomy j i with before | equal | after
   · exact False.elim (noVertex i hi.le (simple.2 j i before hi p meet onLink).2)
   · exact equal
   · exact False.elim (noVertex j hj.le (simple.2 i j after hj p onLink meet).2)
 let other:=(Finset.range l).erase i
 let K:Region:=⋃ j∈other,Set.uIcc (x j) (x (j+1))
 have closed:IsClosed K:=isClosed_biUnion_finset fun _ _=>by
   rw [Set.uIcc_prod_eq]
   exact isClosed_Icc.prod isClosed_Icc
 have outside:p∉ K:=by
   intro touch
   obtain ⟨j,hj,meet⟩:=Set.mem_iUnion₂.mp touch
   rw [Finset.mem_erase,Finset.mem_range] at hj
   exact hj.1 (unique j hj.2 meet)
 obtain ⟨δ,pos,disj⟩:=Metric.isOpen_iff.mp closed.isOpen_compl p outside
 obtain ⟨v,along,across⟩:=zeL (axis i hi).1 onLink
   (noVertex i hi.le) (noVertex (i+1) hi)
 refine ⟨v,?_,?_⟩
 · intro s
   obtain ⟨d,hd,contains⟩:=along s
   exact ⟨d,hd,fun t ht=>⟨i,hi,contains t ht⟩⟩
 · refine fun s=>⟨δ,pos,?_⟩
   intro t ht touch
   obtain ⟨j,hj,onJ⟩:=touch
   by_cases eq:j= i
   · subst j
     exact across s t ht.1 onJ
   · have near:ray p (!v) s t∈Metric.ball p δ:=by
       rw [Metric.mem_ball,zga p (!v) s ht.1.le]
       exact ht.2
     exact disj near (Set.mem_iUnion₂.mpr ⟨j,
       Finset.mem_erase.mpr ⟨eq,Finset.mem_range.mpr hj⟩,onJ⟩)
end RP
namespace RP
open RX.Definitions RX.Regions RX.BoundaryRays
lemma zbS {C:Region} {z:Point× Bool}
   (corner:z∈corners C) (v:Bool):∃ s,changes C z.1 v s:=by
 by_contra none
 have same (s:Bool):side C z.1 v s true↔side C z.1 v s false:=by
   by_contra difference
   exact none ⟨s,difference⟩
 have first:=same true
 have second:=same false
 simp only [corners,Set.mem_ofPred_eq] at corner
 cases v <;> simp [side] at first second <;> tauto
lemma zbU {C P:Region} {z:Point× Bool}
   (corner:z∈corners C) (sub:C⊆ P)
   (all:∀ v s,changes C z.1 v s→ changes P z.1 v s):z∈corners P:=by
 have tt:=zf3 (p:=z.1) (r:=true) (u:=true) sub
 have tf:=zf3 (p:=z.1) (r:=true) (u:=false) sub
 have ft:=zf3 (p:=z.1) (r:=false) (u:=true) sub
 have ff:=zf3 (p:=z.1) (r:=false) (u:=false) sub
 have vt:=all true true
 have vf:=all true false
 have ht:=all false true
 have hf:=all false false
 simp [changes,side] at vt vf ht hf
 clear all sub
 simp only [corners,Set.mem_ofPred_eq] at corner ⊢
 by_cases pTT:quadrant P z.1 true true <;>
   by_cases pTF:quadrant P z.1 true false <;>
   by_cases pFT:quadrant P z.1 false true <;>
   by_cases pFF:quadrant P z.1 false false <;>
   simp_all
lemma zbZ {C P:Region} {z:Point× Bool}
   (corner:z∈corners C) (sub:C⊆ P) (v:Bool)
   (line:∀ s,side P z.1 v s true∨side P z.1 v s false)
   (other:∀ s,changes C z.1 (!v) s→ changes P z.1 (!v) s) :
   z∈corners P:=by
 have tt:=zf3 (p:=z.1) (r:=true) (u:=true) sub
 have tf:=zf3 (p:=z.1) (r:=true) (u:=false) sub
 have ft:=zf3 (p:=z.1) (r:=false) (u:=true) sub
 have ff:=zf3 (p:=z.1) (r:=false) (u:=false) sub
 have lineT:=line true
 have lineF:=line false
 have otherT:=other true
 have otherF:=other false
 clear line other sub
 simp only [corners,Set.mem_ofPred_eq] at corner ⊢
 cases v <;> simp [changes,side] at lineT lineF otherT otherF <;>
   by_cases pTT:quadrant P z.1 true true <;>
   by_cases pTF:quadrant P z.1 true false <;>
   by_cases pFT:quadrant P z.1 false true <;>
   by_cases pFF:quadrant P z.1 false false <;>
   simp_all <;> tauto
end RP
namespace RP
open RX.Definitions
private lemma zdu {a b p:Point} (same:a.1= b.1) (hp:p∈Set.uIcc a b) :
   p.1= a.1:=by
 rw [Set.uIcc_prod_eq] at hp
 simpa [←same] using hp.1
private lemma zdv {a b p:Point} (same:a.2= b.2) (hp:p∈Set.uIcc a b) :
   p.2= a.2:=by
 rw [Set.uIcc_prod_eq] at hp
 simpa [←same] using hp.2
lemma zaL {a b:Point} (h:a.1= b.1∨a.2= b.2)
   {p q:Point} (hp:p∈Set.uIcc a b) (hq:q∈Set.uIcc a b) :
   (p.1= q.1∨p.2= q.2)∧Set.uIcc p q⊆ Set.uIcc a b:=by
 refine ⟨h.imp (fun same=>(zdu same hp).trans (zdu same hq).symm)
   (fun same=>(zdv same hp).trans (zdv same hq).symm),
   Set.uIcc_subset_uIcc hp hq⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.LinkChains RX.Shortcuts
open scoped Classical
lemma zhH (l:ℕ) (x:ℕ→ Point):IsCompact (trace l x):=by
 have eq:trace l x=⋃ i∈Finset.range l,Set.uIcc (x i) (x (i+1)):=by
   ext p
   constructor
   · rintro ⟨i,hi,hp⟩
     exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,hp⟩
   · intro hp
     obtain ⟨i,hi,hp⟩:=Set.mem_iUnion₂.mp hp
     exact ⟨i,Finset.mem_range.mp hi,hp⟩
 rw [eq]
 apply Finset.isCompact_biUnion
 intro i _
 rw [Set.uIcc_prod_eq]
 exact isCompact_uIcc.prod isCompact_uIcc
lemma zg9 {n:ℕ} {A:Family n} {Q:Fin n→ Box ℝ} {Z:Region}
   (compact:IsCompact Z):IsCompact (hull A Q Z):=by
 let R:=A.filter fun i=>(Z∩boxSet (Q i)).Nonempty
 have eq:hull A Q Z= Z∪⋃ i∈R,boxSet (Q i):=by
   ext p
   constructor
   · rintro ⟨q,hq,rfl | ⟨i,hi,inP,inQ⟩⟩
     · exact Or.inl hq
     · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,q,hq,inQ⟩,inP⟩)
   · rintro (hp | hp)
     · exact ⟨p,hp,Or.inl rfl⟩
     · obtain ⟨i,hi,inP⟩:=Set.mem_iUnion₂.mp hp
       obtain ⟨hiA,q,hq,inQ⟩:=Finset.mem_filter.mp hi
       exact ⟨q,hq,Or.inr ⟨i,hiA,inP,inQ⟩⟩
 rw [eq]
 exact compact.union (Finset.isCompact_biUnion R (fun _ _=>isCompact_Icc.prod isCompact_Icc))
private lemma zgl (a b:ℝ) :
   AffineMap.lineMap a b '' Set.Icc (0:ℝ) 1= Set.uIcc a b :=
 (segment_eq_image_lineMap ℝ a b).symm.trans (segment_eq_uIcc a b)
private lemma zeG (p q:Point) (t:ℝ) :
   AffineMap.lineMap p q t =
     (AffineMap.lineMap p.1 q.1 t,AffineMap.lineMap p.2 q.2 t):=by
 ext <;> simp [AffineMap.lineMap_apply_module']
private lemma zaf {p q:Point} (axis:aligned p q) :
   AffineMap.lineMap p q '' Set.Icc (0:ℝ) 1= Set.uIcc p q:=by
 apply Set.Subset.antisymm
 · rintro _ ⟨t,ht,rfl⟩
   rw [zeG,Set.uIcc_prod_eq]
   exact ⟨zgl p.1 q.1 ▸ Set.mem_image_of_mem _ ht,
     zgl p.2 q.2 ▸ Set.mem_image_of_mem _ ht⟩
 · intro z hz
   rw [Set.uIcc_prod_eq] at hz
   rcases axis with vertical | horizontal
   · have fixed:z.1= p.1:=by simpa [←vertical] using hz.1
     obtain ⟨t,ht,eq⟩:=(Set.mem_image _ _ _).mp ((zgl p.2 q.2).symm ▸ hz.2)
     refine ⟨t,ht,?_⟩
     rw [zeG]
     exact Prod.ext (by simp [←vertical,fixed]) eq
   · have fixed:z.2= p.2:=by simpa [←horizontal] using hz.2
     obtain ⟨t,ht,eq⟩:=(Set.mem_image _ _ _).mp ((zgl p.1 q.1).symm ▸ hz.1)
     refine ⟨t,ht,?_⟩
     rw [zeG]
     exact Prod.ext eq (by simp [←horizontal,fixed])
lemma zdo {H:Region} (closed:IsClosed H) {p q:Point}
   (axis:aligned p q) (out:p∉ H) (hit:q∈H) :
   ∃ u∈Set.uIcc p q,u∈H ∧
     (∀ z∈Set.uIcc p u,z∈H→ z= u)∧u∉ interior H:=by
 let line:ℝ→ Point:=AffineMap.lineMap p q
 have cont:Continuous line:=by
   change Continuous (fun t:ℝ=>AffineMap.lineMap p q t)
   simp only [AffineMap.lineMap_apply_module']
   exact (continuous_id.smul continuous_const).add continuous_const
 let E:=line ⁻¹' H
 have start:0∉ E:=by simpa [E,line] using out
 have finish:1∈E:=by simpa [E,line] using hit
 obtain ⟨t,ht,hE,before⟩:=zdn (closed.preimage cont) start zero_lt_one finish
 let u:=line t
 have hu:u∈Set.uIcc p q:=zaf axis ▸
   Set.mem_image_of_mem line (show t∈Set.Icc 0 1 from ⟨ht.1.le,ht.2⟩)
 have alignedPU:aligned p u:=(zaL axis Set.left_mem_uIcc hu).1
 refine ⟨u,hu,hE,?_,?_⟩
 · intro z hz inH
   obtain ⟨v,hv,eq⟩:=(Set.mem_image _ _ _).mp ((zaf alignedPU).symm ▸ hz)
   change AffineMap.lineMap p (AffineMap.lineMap p q t) v= z at eq
   rw [AffineMap.lineMap_lineMap_right] at eq
   have nonnegative:=mul_nonneg hv.1 ht.1.le
   have upper:=mul_le_of_le_one_left ht.1.le hv.2
   by_cases earlier:v*t< t
   · exact (before (v*t) ⟨nonnegative,earlier⟩ (show AffineMap.lineMap p q (v*t)∈H from eq.symm ▸ inH)).elim
   · have timeEq:v*t= t:=le_antisymm upper (le_of_not_gt earlier)
     rw [timeEq] at eq
     exact eq.symm
 · intro inside
   have close:t∈closure (Set.Ico (0:ℝ) t):=by
     rw [closure_Ico ht.1.ne]
     exact ⟨ht.1.le,le_rfl⟩
   have openPre:IsOpen (line ⁻¹' interior H):=isOpen_interior.preimage cont
   obtain ⟨v,hv,earlier⟩:=mem_closure_iff.mp close _ openPre (show t∈line ⁻¹' interior H from inside)
   exact before v earlier (show line v∈H from interior_subset (show line v∈interior H from hv))
lemma zd5 {n:ℕ} {A:Family n} {Q:Fin n→ Box ℝ} {Z:Region}
   (apart:(A:Set (Fin n)).PairwiseDisjoint (fun i=>boxSet (Q i)))
   {i:Fin n} (hi:i∈A) {u:Point} (hullU:u∈hull A Q Z) (inI:u∈boxSet (Q i)) :
   boxSet (Q i)⊆ hull A Q Z:=by
 obtain ⟨z,hz,rfl | ⟨j,hj,inJ,zJ⟩⟩:=hullU
 · exact fun p hp=>⟨u,hz,Or.inr ⟨i,hi,hp,inI⟩⟩
 · have eq:i= j:=by
     by_contra ne
     exact Set.disjoint_left.mp (apart hi hj ne) inI inJ
   subst j
   exact fun p hp=>⟨z,hz,Or.inr ⟨i,hi,hp,zJ⟩⟩
lemma zdr {n:ℕ} {A:Family n} {Q:Fin n→ Box ℝ} {Z:Region}
   (compact:IsCompact Z) (apart:(A:Set (Fin n)).PairwiseDisjoint (fun i=>boxSet (Q i)))
   {p q:Point} (axis:aligned p q) (out:p∉ hull A Q Z) (hit:q∈hull A Q Z) :
   ∃ u∈Set.uIcc p q,u∈hull A Q Z ∧
     (∀ z∈Set.uIcc p u,z∈hull A Q Z→ z= u) ∧
     ∀ i∈A,u∉ interior (boxSet (Q i)):=by
 obtain ⟨u,hu,inHull,first,notInterior⟩ :=
   zdo (zg9 compact).isClosed axis out hit
 refine ⟨u,hu,inHull,first,?_⟩
 intro i hi inside
 exact notInterior (interior_mono (zd5 apart hi inHull (interior_subset inside)) inside)
end RP
namespace RP
open RX.Definitions RX.Regions RX.CellGrid RX.BoundaryRays
private lemma zff {f:ℤ→ℝ} (hf:StrictMono f) (i:ℤ) (s:Bool) :
   ∃ δ>0,∀ t∈Set.Ioo 0 δ,
     offset (f i) t s∈Set.Ioo (f (if s then i else i-1)) (f ((if s then i else i-1)+1)):=by
 cases s
 · refine ⟨f i - f (i-1),sub_pos.mpr (hf (by omega)),?_⟩
   rintro t ⟨lo,hi⟩
   simp only [offset,Bool.false_eq_true,if_false,Set.mem_Ioo,sub_add_cancel]
   exact ⟨by linarith,by linarith⟩
 · refine ⟨f (i+1)-f i,sub_pos.mpr (hf (by omega)),?_⟩
   rintro t ⟨lo,hi⟩
   simp only [offset,if_true,Set.mem_Ioo]
   exact ⟨by linarith,by linarith⟩
lemma zgb {P:Region} (reg:IsRegion P) (p:Point) (v s:Bool) :
   ∃ δ>0,∀ t∈Set.Ioo 0 δ,
     (ray p v s t∈P↔side P p v s true∨side P p v s false) ∧
     (ray p v s t∈interior P↔side P p v s true∧side P p v s false) ∧
     (ray p v s t∈frontier P↔changes P p v s):=by
 obtain ⟨f,g,W,⟨i,j⟩,hf,hg,eqP,eqp⟩:=zgo reg p
 rw [←eqP,←eqp]
 let C:=mosaic f g W
 let z:=node f g (i,j)
 cases v
 · let k:=if s then i else i-1
   obtain ⟨δ,pos,near⟩:=zff hf i s
   refine ⟨δ,pos,fun t ht=>?_⟩
   have first:side C z false s true↔(k,j)∈W :=
     zbq hf hg W (i,j) s true
   have second:side C z false s false↔(k,j-1)∈W :=
     zbq hf hg W (i,j) s false
   have status:=zdY hf hg W (k,j) (near t ht)
   change ((offset (f i) t s,g j)∈C↔(k,j)∈W∨(k,j-1)∈W) ∧
     ((offset (f i) t s,g j)∈interior C↔(k,j)∈W∧(k,j-1)∈W) ∧
     ((offset (f i) t s,g j)∈frontier C↔¬ ((k,j)∈W↔(k,j-1)∈W)) at status
   change ((offset (f i) t s,g j)∈C↔side C z false s true∨side C z false s false) ∧
     ((offset (f i) t s,g j)∈interior C↔side C z false s true∧side C z false s false) ∧
     ((offset (f i) t s,g j)∈frontier C↔changes C z false s)
   simpa only [changes,first,second] using status
 · let k:=if s then j else j-1
   obtain ⟨δ,pos,near⟩:=zff hg j s
   refine ⟨δ,pos,fun t ht=>?_⟩
   have first:side C z true s true↔(i,k)∈W :=
     zbq hf hg W (i,j) true s
   have second:side C z true s false↔(i-1,k)∈W :=
     zbq hf hg W (i,j) false s
   have status:=zhY hf hg W (i,k) (near t ht)
   change ((f i,offset (g j) t s)∈C↔(i,k)∈W∨(i-1,k)∈W) ∧
     ((f i,offset (g j) t s)∈interior C↔(i,k)∈W∧(i-1,k)∈W) ∧
     ((f i,offset (g j) t s)∈frontier C↔¬ ((i,k)∈W↔(i-1,k)∈W)) at status
   change ((f i,offset (g j) t s)∈C↔side C z true s true∨side C z true s false) ∧
     ((f i,offset (g j) t s)∈interior C↔side C z true s true∧side C z true s false) ∧
     ((f i,offset (g j) t s)∈frontier C↔changes C z true s)
   simpa only [changes,first,second] using status
private lemma zdG {P:Region} {p:Point} {v s:Bool} {C:Prop} {δ:ℝ}
   (dpos:0<δ) (near:∀ t∈Set.Ioo 0 δ,ray p v s t∈P↔C) :
   germ P p v s↔C:=by
 refine ⟨?_,fun c=>⟨δ,dpos,fun t ht=>(near t ht).mpr c⟩⟩
 rintro ⟨ε,epos,visible⟩
 obtain ⟨t,tpos,td⟩:=exists_between (lt_min dpos epos)
 exact (near t ⟨tpos,td.trans_le (min_le_left _ _)⟩).mp
   (visible t ⟨tpos,td.trans_le (min_le_right _ _)⟩)
lemma zgc {P:Region} (reg:IsRegion P) (p:Point) (v s:Bool) :
   (germ P p v s↔side P p v s true∨side P p v s false) ∧
   (germ (frontier P) p v s↔changes P p v s):=by
 obtain ⟨δ,pos,near⟩:=zgb reg p v s
 exact ⟨zdG pos (fun t ht=>(near t ht).1),
   zdG pos (fun t ht=>(near t ht).2.2)⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.BoundaryRays RX.LinkChains
private lemma zch (p:Point) (v s:Bool) {t:ℝ} (ht:0≤ t) :
   dist (ray p v s t) p= t:=by
 obtain ⟨x,y⟩:=p
 cases v <;> cases s <;>
   simp only [ray,offset,Bool.false_eq_true,if_false,if_true,
     dist_prod_same_left,dist_prod_same_right,Real.dist_eq] <;>
   simp only [show x - t - x= -t by ring,show x+ t - x= t by ring,
     show y - t - y= -t by ring,show y+ t - y= t by ring,abs_neg,abs_of_nonneg ht]
private lemma zbs {O:Region} {p:Point} {v s:Bool}
   (closed:IsClosed O) (h:germ O p v s):p∈O:=by
 rw [←closed.closure_eq]
 refine Metric.mem_closure_iff.mpr fun d hd=>?_
 obtain ⟨ε,he,near⟩:=h
 obtain ⟨t,ht,room⟩:=exists_between (lt_min he hd)
 refine ⟨ray p v s t,near t ⟨ht,room.trans_le (min_le_left _ _)⟩,?_⟩
 rw [dist_comm,zch p v s ht.le]
 exact room.trans_le (min_le_right _ _)
private lemma zcg {U V:Region} {p:Point} {v s:Bool}
   (sub:U⊆ V) (h:germ U p v s):germ V p v s:=by
 obtain ⟨d,hd,near⟩:=h
 exact ⟨d,hd,fun t ht=>sub (near t ht)⟩
lemma zcf {P C O:Region} {l:ℕ} {x:ℕ→ Point}
   (parent:IsRegion P) (child:IsRegion C) (sub:C⊆ P)
   (closed:IsClosed O) (old:O⊆ frontier P)
   (axis:axisChain Set.univ l x) (simple:simpleChain l x)
   (inside:trace l x⊆ P) (front:frontier C⊆ O∪trace l x) :
   ∀ z∈corners C,z.1∈vertices l x∨(z∈corners P∧z.1∈O):=by
 intro z corner
 by_cases vertex:z.1∈vertices l x
 · exact Or.inl vertex
 right
 have inherit (v s:Bool) (change:changes C z.1 v s)
     (avoid:∃ δ:ℝ,0<δ∧∀ t∈Set.Ioo 0 δ,ray z.1 v s t∉ trace l x) :
     changes P z.1 v s∧z.1∈O:=by
   obtain ⟨d,hd,rim⟩:=(zgc child z.1 v s).2.mpr change
   obtain ⟨δ,hδ,miss⟩:=avoid
   have locallyOld:germ O z.1 v s:=by
     refine ⟨min d δ,lt_min hd hδ,fun t ht=>?_⟩
     exact (front (rim t ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩)).resolve_right
       (miss t ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩)
   exact ⟨(zgc parent z.1 v s).2.mp (zcg old locallyOld),
     zbs closed locallyOld⟩
 by_cases hit:z.1∈trace l x
 · obtain ⟨v,line,across⟩:=zav axis simple hit vertex
   have sideOccupied (s:Bool):side P z.1 v s true∨side P z.1 v s false :=
     (zgc parent z.1 v s).1.mp (zcg inside (line s))
   have other (s:Bool) (change:changes C z.1 (!v) s) :
       changes P z.1 (!v) s∧z.1∈O :=
     inherit (!v) s change (across s)
   obtain ⟨s,change⟩:=zbS corner (!v)
   exact ⟨zbZ corner sub v sideOccupied (fun s h=>(other s h).1),
     (other s change).2⟩
 · obtain ⟨δ,hδ,near⟩:=Metric.isOpen_iff.mp
     (zhH l x).isClosed.isOpen_compl z.1 hit
   have all (v s:Bool) (change:changes C z.1 v s) :
       changes P z.1 v s∧z.1∈O:=by
     refine inherit v s change ⟨δ,hδ,fun t ht=>near ?_⟩
     rw [Metric.mem_ball,zch z.1 v s ht.1.le]
     exact ht.2
   obtain ⟨s,change⟩:=zbS corner true
   exact ⟨zbU corner sub (fun v s change=>(all v s change).1),(all true s change).2⟩
end RP
namespace RP
open RX.Definitions RX.Regions
open RX.Winding RX.BoundaryTime
open scoped Classical
lemma zaV {P:Region} {p q:Point} (bal:balanced P p q) :
   ∃ (A B:Region) (t:Point→ℝ) (L H:Finset ℝ),
     IsClosed A∧IsClosed B∧A∪B= frontier P∧A∩B={p,q} ∧
     IsPreconnected A∧IsPreconnected B∧sides P≤16* L.card ∧
     sides P≤16* H.card ∧
     (∀ u∈L,∃ z∈corners P,t z.1= u∧z.1∉ A) ∧
     (∀ u∈H,∃ z∈corners P,t z.1= u∧z.1∉ B):=by
 obtain ⟨hp,hq,_,γ,t,D,cont,ends,inj,image,clock,atCorner,sizeBetween,sizeOutside⟩:=bal
 let l:=min (t p) (t q)
 let r:=max (t p) (t q)
 let A:=γ '' Set.Icc l r
 let B:=γ '' (Set.Icc 0 l∪Set.Icc r 1)
 let L:=D.filter fun u=>u< l∨r< u
 let H:=D.filter fun u=>l< u∧u< r
 have l0:0≤ l:=le_min (clock p hp).1.1 (clock q hq).1.1
 have lr:l≤ r:=min_le_max
 have r1:r<1:=max_lt (clock p hp).1.2 (clock q hq).1.2
 have subA:Set.Icc l r⊆ Set.Icc (0:ℝ) 1 :=
   fun _ h=>⟨l0.trans h.1,h.2.trans r1.le⟩
 have subLeft:Set.Icc 0 l⊆ Set.Icc (0:ℝ) 1 :=
   fun _ h=>⟨h.1,h.2.trans (lr.trans r1.le)⟩
 have subRight:Set.Icc r 1⊆ Set.Icc (0:ℝ) 1 :=
   fun _ h=>⟨(l0.trans lr).trans h.1,h.2⟩
 have subB:=Set.union_subset subLeft subRight
 have closedA:IsClosed A:=(isCompact_Icc.image_of_continuousOn (cont.mono subA)).isClosed
 have closedB:IsClosed B :=
   ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (cont.mono subB)).isClosed
 have frontA:A⊆ frontier P:=image ▸ Set.image_mono subA
 have frontB:B⊆ frontier P:=image ▸ Set.image_mono subB
 have cover:A∪B= frontier P:=by
   refine (Set.union_subset frontA frontB).antisymm ?_
   intro z hz
   rw [←image] at hz
   obtain ⟨s,hs,rfl⟩:=hz
   by_cases low:s≤ l
   · exact Or.inr ⟨s,Or.inl ⟨hs.1,low⟩,rfl⟩
   by_cases high:r≤ s
   · exact Or.inr ⟨s,Or.inr ⟨high,hs.2⟩,rfl⟩
   exact Or.inl ⟨s,⟨(lt_of_not_ge low).le,(lt_of_not_ge high).le⟩,rfl⟩
 have timeA {z:Point} (hz:z∈A):t z∈Set.Icc l r:=by
   have loc:=clock z (frontA hz)
   obtain ⟨s,hs,eq⟩:=hz
   have same:t z= s:=inj loc.1 ⟨l0.trans hs.1,hs.2.trans_lt r1⟩ (loc.2.trans eq.symm)
   exact same.symm ▸ hs
 have timeB {z:Point} (hz:z∈B):t z∈Set.Icc 0 l∪Set.Icc r 1:=by
   have loc:=clock z (frontB hz)
   obtain ⟨s,hs,eq⟩:=hz
   have range:=subB hs
   rcases range.2.lt_or_eq with before | rfl
   · have same:t z= s:=inj loc.1 ⟨range.1,before⟩ (loc.2.trans eq.symm)
     exact same.symm ▸ hs
   · have same:t z=0:=inj loc.1 ⟨le_rfl,zero_lt_one⟩
       (loc.2.trans (eq.symm.trans ends.symm))
     exact same.symm ▸ (Or.inl ⟨le_rfl,l0⟩:0∈Set.Icc 0 l∪Set.Icc r 1)
 have meet:A∩B={γ l,γ r}:=by
   ext z
   constructor
   · intro hz
     have u:=timeA hz.1
     have value:=(clock z (frontA hz.1)).2
     rcases timeB hz.2 with lo | hi
     · have same:=le_antisymm lo.2 u.1
       exact Set.mem_insert_iff.mpr (Or.inl (value.symm.trans (congrArg γ same)))
     · have same:=le_antisymm u.2 hi.1
       exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (value.symm.trans (congrArg γ same)))
   · intro hz
     rcases (Set.mem_insert_iff.mp hz) with rfl | right
     · exact ⟨⟨l,⟨le_rfl,lr⟩,rfl⟩,⟨l,Or.inl ⟨l0,le_rfl⟩,rfl⟩⟩
     · obtain rfl:=Set.mem_singleton_iff.mp right
       exact ⟨⟨r,⟨lr,le_rfl⟩,rfl⟩,⟨r,Or.inr ⟨le_rfl,r1.le⟩,rfl⟩⟩
 have pair:{γ l,γ r}=({p,q}:Region):=by
   rcases le_total (t p) (t q) with pq | qp
   · simp only [l,r,min_eq_left pq,max_eq_right pq,(clock p hp).2,(clock q hq).2]
   · simp only [l,r,min_eq_right qp,max_eq_left qp,(clock p hp).2,(clock q hq).2,Set.pair_comm q p]
 have connA:IsPreconnected A:=isPreconnected_Icc.image γ (cont.mono subA)
 have connB:IsPreconnected B:=by
   change IsPreconnected (γ '' (Set.Icc 0 l∪Set.Icc r 1))
   rw [Set.image_union]
   apply IsPreconnected.union' _ (isPreconnected_Icc.image γ (cont.mono subLeft))
     (isPreconnected_Icc.image γ (cont.mono subRight))
   exact ⟨γ 0,⟨0,⟨le_rfl,l0⟩,rfl⟩,⟨1,⟨r1.le,le_rfl⟩,ends.symm⟩⟩
 refine ⟨A,B,t,L,H,closedA,closedB,cover,meet.trans pair,connA,connB,
   sizeOutside,sizeBetween,?_,?_⟩
 · intro u hu
   obtain ⟨inD,outside⟩:=Finset.mem_filter.mp hu
   obtain ⟨z,corner,eq⟩:=(atCorner u).mp inD
   refine ⟨z,corner,eq,?_⟩
   intro hz
   have within:=timeA hz
   rw [eq] at within
   exact outside.elim (fun h=>h.not_ge within.1) (fun h=>h.not_ge within.2)
 · intro u hu
   obtain ⟨inD,within⟩:=Finset.mem_filter.mp hu
   obtain ⟨z,corner,eq⟩:=(atCorner u).mp inD
   refine ⟨z,corner,eq,?_⟩
   intro hz
   have away:=timeB hz
   rw [eq] at away
   exact away.elim (fun h=>within.1.not_ge h.2) (fun h=>within.2.not_ge h.1)
end RP
namespace RP
open RX.Definitions RX.Regions
private lemma zbW {P:Region} {p:Point} {b:Bool}
   (hz:(p,b)∈corners P):∃ r u,quadrant P p r u:=by
 by_contra no
 have empty (r u:Bool):¬ quadrant P p r u:=fun h=>no ⟨r,u,h⟩
 simp [corners,empty] at hz
private lemma zcl {P:Region} {p:Point} (hz:(p,true)∈corners P) :
   quadrant P p true true∨quadrant P p false true:=by
 simp only [corners,Set.mem_ofPred_eq,
   Bool.true_eq_false,false_and,false_or] at hz
 tauto
private lemma zck {P:Region} {p:Point} (hz:(p,true)∈corners P) :
   quadrant P p true false∨quadrant P p false false:=by
 simp only [corners,Set.mem_ofPred_eq,
   Bool.true_eq_false,false_and,false_or] at hz
 tauto
private lemma zbY {P:Region} {p:Point} {b:Bool}
   (hz:(p,b)∈corners P) :
   ∃ q:Bool× Bool,quadrant P p q.1 q.2 ∧
     (b= true→ q.2= false) ∧
     (b= false→(quadrant P p true true∨quadrant P p false true)→ q.2= true):=by
 cases b
 · by_cases upper:quadrant P p true true∨quadrant P p false true
   · rcases upper with ur | ul
     · exact ⟨(true,true),ur,by simp,fun _ _=>rfl⟩
     · exact ⟨(false,true),ul,by simp,fun _ _=>rfl⟩
   · obtain ⟨r,u,hu⟩:=zbW hz
     exact ⟨(r,u),hu,by simp,fun _ claimed=>(upper claimed).elim⟩
 · rcases zck hz with lr | ll
   · exact ⟨(true,false),lr,fun _=>rfl,by simp⟩
   · exact ⟨(false,false),ll,fun _=>rfl,by simp⟩
private lemma zgJ {P Q:Region} (regP:IsRegion P) (regQ:IsRegion Q)
   (apart:Disjoint (interior P) (interior Q)) {p:Point} {r u:Bool}
   (pOcc:quadrant P p r u) (qOcc:quadrant Q p r u):False:=by
 obtain ⟨a,aPos,nearP⟩:=zf2 regP p r u
 obtain ⟨b,bPos,nearQ⟩:=zf2 regQ p r u
 obtain ⟨t,ht,close⟩:=exists_between (lt_min aPos bPos)
 have inA:t∈Set.Ioo 0 a:=⟨ht,close.trans_le (min_le_left _ _)⟩
 have inB:t∈Set.Ioo 0 b:=⟨ht,close.trans_le (min_le_right _ _)⟩
 exact Set.disjoint_left.mp apart
   ((nearP t inA t inA).1.mpr pOcc) ((nearQ t inB t inB).1.mpr qOcc)
lemma zfA (J:Finset Region) (reg:∀ K∈J,IsRegion K)
   (apart:(J:Set Region).PairwiseDisjoint interior) (X Y:Finset ℝ)
   (support:∀ K∈J,∀ z∈corners K,z.1.1∈X∧z.1.2∈Y) :
   ∑ K∈J,sides K≤4* X.card* Y.card:=by
 classical
 let cornersOf (K:Region):Finset (Point× Bool) :=
   if hk:K∈J then (zb1 (reg K hk)).toFinset else ∅
 let F:=J.sigma cornersOf
 have member (a:Σ _:Region,Point× Bool) (ha:a∈F) :
     a.1∈J∧a.2∈corners a.1:=by
   obtain ⟨hJ,hc⟩:=Finset.mem_sigma.mp ha
   rw [show cornersOf a.1=(zb1 (reg a.1 hJ)).toFinset from dif_pos hJ] at hc
   exact ⟨hJ,(zb1 (reg a.1 hJ)).mem_toFinset.mp hc⟩
 have choices (a:Σ _:Region,Point× Bool) (ha:a∈F) :=
   zbY (member a ha).2
 choose! q occupied lower upper using choices
 let key (a:Σ _:Region,Point× Bool):=(a.2.1,q a)
 let grid:=(X ×ˢ Y) ×ˢ (Finset.univ:Finset (Bool× Bool))
 have incl:F.image key⊆ grid:=by
   intro x hx
   obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
   have data:=member a ha
   obtain ⟨xx,yy⟩:=support a.1 data.1 a.2 data.2
   exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨xx,yy⟩,Finset.mem_univ _⟩
 have inj:Set.InjOn key (F:Set (Σ _:Region,Point× Bool)):=by
   rintro ⟨P,p,b⟩ ha ⟨Q,p',b'⟩ hb eq
   have point:p= p':=congrArg Prod.fst eq
   subst p'
   have slots:q ⟨P,p,b⟩= q ⟨Q,p,b'⟩:=congrArg Prod.snd eq
   have hP:=(member ⟨P,p,b⟩ ha).1
   have hQ:=(member ⟨Q,p,b'⟩ hb).1
   have same:P= Q:=by
     by_contra ne
     have qOcc:=occupied ⟨Q,p,b'⟩ hb
     rw [←slots] at qOcc
     exact zgJ (reg P hP) (reg Q hQ) (apart hP hQ ne)
       (occupied ⟨P,p,b⟩ ha) qOcc
   subst Q
   have tags:b= b':=by
     cases b <;> cases b'
     · rfl
     · have up:=upper ⟨P,p,false⟩ ha rfl (zcl (member ⟨P,p,true⟩ hb).2)
       have down:=lower ⟨P,p,true⟩ hb rfl
       exact Bool.noConfusion (up.symm.trans ((congrArg Prod.snd slots).trans down))
     · have down:=lower ⟨P,p,true⟩ ha rfl
       have up:=upper ⟨P,p,false⟩ hb rfl (zcl (member ⟨P,p,true⟩ ha).2)
       exact Bool.noConfusion (down.symm.trans ((congrArg Prod.snd slots).trans up))
     · rfl
   subst b'
   rfl
 have total:F.card=∑ K∈J,sides K:=by
   rw [show F= J.sigma cornersOf from rfl,Finset.card_sigma]
   apply Finset.sum_congr rfl
   intro K hK
   rw [show cornersOf K=(zb1 (reg K hK)).toFinset from dif_pos hK]
   exact (Set.ncard_eq_toFinset_card _ (zb1 (reg K hK))).symm
 rw [←total,←Finset.card_image_of_injOn inj]
 calc
   _≤ grid.card:=Finset.card_le_card incl
   _= _:=by simp [grid,Finset.card_product,Fintype.card_prod,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
end RP
namespace RP
open RX.Definitions RX.Regions RX.BoundaryRays
open scoped BigOperators
private noncomputable def arcVertexSet (l:ℕ) (x:ℕ→ Point):Finset Point:=by
 classical
 exact (Finset.range (l+1)).image x
private lemma zaz {l:ℕ} {x:ℕ→ Point} {p:Point} :
   p∈arcVertexSet l x↔p∈vertices l x:=by
 classical
 simp [arcVertexSet,vertices]
private lemma zay (l:ℕ) (x:ℕ→ Point) :
   (arcVertexSet l x).card≤ l+1:=by
 classical
 exact Finset.card_image_le.trans (Finset.card_range _).le
lemma zam {C P O:Region} {l:ℕ} {x:ℕ→ Point}
   (reg:IsRegion C) (old:IsRegion P)
   (corn:∀ z∈corners C,z.1∈vertices l x∨(z∈corners P∧z.1∈O))
   (t:Point→ℝ) (lost:Finset ℝ) (loss:ℕ) (many:loss≤16* lost.card)
   (gone:∀ u∈lost,∃ z∈corners P,t z.1= u∧z.1∉ O) :
   16* sides C+ loss≤16* sides P+32*(l+1):=by
 classical
 let finC:=zb1 reg
 let finP:=zb1 old
 let E:=finP.toFinset
 let keep:=E.filter (fun z=>z.1∈O)
 let removed:=E.filter (fun z=>z.1∉ O)
 let arcSlots:=arcVertexSet l x ×ˢ (Finset.univ:Finset Bool)
 have keptOrNew:finC.toFinset⊆ arcSlots∪keep:=by
   intro z hz
   rcases corn z (finC.mem_toFinset.mp hz) with new | inherited
   · exact Finset.mem_union_left _ (Finset.mem_product.mpr
       ⟨zaz.mpr new,Finset.mem_univ _⟩)
   · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
       ⟨finP.mem_toFinset.mpr inherited.1,inherited.2⟩)
 have newSize:arcSlots.card≤2*(l+1):=by
   rw [Finset.card_product,Finset.card_univ,Fintype.card_bool,Nat.mul_comm]
   exact Nat.mul_le_mul_left 2 (zay l x)
 have sideC:sides C≤2*(l+1)+ keep.card:=by
   rw [sides,Set.ncard_eq_toFinset_card _ finC]
   exact (Finset.card_le_card keptOrNew).trans ((Finset.card_union_le _ _).trans
     (Nat.add_le_add_right newSize _))
 have lostCovered:lost⊆ removed.image (t∘ Prod.fst):=by
   intro u hu
   obtain ⟨z,zCorner,zTime,zOutside⟩:=gone u hu
   exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr
     ⟨finP.mem_toFinset.mpr zCorner,zOutside⟩,zTime⟩
 have lostSize:lost.card≤ removed.card :=
   (Finset.card_le_card lostCovered).trans Finset.card_image_le
 have split:keep.card+ removed.card= sides P:=by
   rw [sides,Set.ncard_eq_toFinset_card _ finP]
   exact Finset.card_filter_add_card_filter_not ..
 omega
lemma zan {C P O:Region} {l:ℕ} {x:ℕ→ Point}
   (reg:IsRegion C) (old:IsRegion P)
   (corn:∀ z∈corners C,z.1∈vertices l x∨(z∈corners P∧z.1∈O))
   (t:Point→ℝ) (lost:Finset ℝ) (many:sides P≤16* lost.card)
   (gone:∀ u∈lost,∃ z∈corners P,t z.1= u∧z.1∉ O) :
   16* sides C+ sides P≤16* sides P+32*(l+1) :=
 zam reg old corn t lost (sides P) many gone
lemma zas {P:Region} (reg:IsRegion P) (J:Finset Region)
   (regJ:∀ C∈J,IsRegion C) (apart:(J:Set Region).PairwiseDisjoint interior)
   {l:ℕ} {x:ℕ→ Point}
   (corn:∀ C∈J,∀ z∈corners C,z.1∈vertices l x∨z∈corners P) :
   (∑ C∈J,sides C)≤4*(sides P+(l+1))*(sides P+(l+1)):=by
 classical
 let finP:=zb1 reg
 let E:=finP.toFinset
 let nodes:=E.image Prod.fst∪arcVertexSet l x
 let X:=nodes.image Prod.fst
 let Y:=nodes.image Prod.snd
 have nodesSize:nodes.card≤ sides P+(l+1):=by
   have oldSize:E.card= sides P:=(Set.ncard_eq_toFinset_card _ finP).symm
   exact (Finset.card_union_le _ _).trans (Nat.add_le_add
     (Finset.card_image_le.trans oldSize.le) (zay l x))
 have supports:∀ C∈J,∀ z∈corners C,z.1.1∈X∧z.1.2∈Y:=by
   intro C hC z hz
   have member:z.1∈nodes:=by
     rcases corn C hC z hz with fresh | old
     · exact Finset.mem_union_right _ (zaz.mpr fresh)
     · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (finP.mem_toFinset.mpr old))
   exact ⟨Finset.mem_image_of_mem _ member,Finset.mem_image_of_mem _ member⟩
 exact (zfA J regJ apart X Y supports).trans
   (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Finset.card_image_le.trans nodesSize))
     (Finset.card_image_le.trans nodesSize))
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
open RX.GridIndex RX.IndexTree RX.GridNetwork
open RX.Spines RX.SegmentTrees RX.Shells RX.Winding
open RX.DiskCuts RX.LinkChains RX.Guides
variable {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n} {F P:Region}
 {Q:Fin n→ Box ℝ} {S:Fin n→ Segment} {T:Family n} {k:ℕ}
open RX.Shortcuts RX.Detours
variable {A:Family n} {l m:ℕ} {x y:ℕ→ Point} {p q:Point} {Z:Region}
open RX.Drawing RX.PreparedShells
variable {r s:Point} {U D H E:Family n} {K:Region}
open RX.DiskFaces RX.BoundaryRays RX.Corridors
variable {J:Finset Region}
lemma zc7 (reg:IsRegion P) (cut:arc p q m K) (ne:p≠ q)
   (inside:K⊆ P) (fa:Faces P K p q J) :
   (∑ C∈J,sides C)≤4*(sides P+(m+1))*(sides P+(m+1)) ∧
   (∀ C∈J,sides C≤ sides P+2*(m+1)) ∧
   (balanced P p q→32*(m+1)< sides P→∀ C∈J,sides C< sides P):=by
 obtain ⟨l,le,x,axis,simple,start,finish,eq⟩:=cut
 have pos:0< l:=Nat.pos_of_ne_zero fun zero =>
   ne (start.symm.trans ((congrArg x zero.symm).trans finish))
 have hit:p∈trace l x:=⟨0,pos,by rw [start]; exact Set.left_mem_uIcc⟩
 rw [Set.insert_eq_of_mem hit] at eq
 subst K
 have child (C:Region) (hc:C∈J):=(fa.disks C hc).1
 have cornersOld (C:Region) (hc:C∈J) :=
   zcf reg (child C hc) (fa.sub C hc) isClosed_frontier Set.Subset.rfl
     axis simple inside (fa.front C hc)
 refine ⟨?_,?_,?_⟩
 · have bound:=zas (x:=x) (l:=l) reg J child fa.apart
     (fun C hc z hz=>(cornersOld C hc z hz).imp_right And.left)
   exact bound.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega))
 · intro C hc
   have cost:=zam (child C hc) reg (cornersOld C hc)
     (fun _=>0) ∅ 0 (by simp) (by simp)
   omega
 · intro bal large C hc
   obtain ⟨A,B,t,L,H,a,b,both,meet,ac,bc,manyL,manyH,goneL,goneH⟩:=zaV bal
   have part:=fa.inheritSide A B a b both meet ac bc C hc
   rcases part with left | right
   · have old:A⊆ frontier P:=both ▸ Set.subset_union_left
     have corn:=zcf reg (child C hc) (fa.sub C hc) a old axis simple inside left
     have cost:=zan (child C hc) reg corn t L manyL goneL
     omega
   · have old:B⊆ frontier P:=both ▸ Set.subset_union_right
     have corn:=zcf reg (child C hc) (fa.sub C hc) b old axis simple inside right
     have cost:=zan (child C hc) reg corn t H manyH goneH
     omega
lemma zc8 {a b m N:ℕ} (pos:1≤ N) (small:a≤256*N)
   (short:m+1≤7*N) (cost:b≤4*(a+(m+1))*(a+(m+1))) :
   a+b≤300000*N^2:=by
 have sum:a+(m+1)≤263*N:=by omega
 have step:=cost.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 sum) sum)
 have first:N≤ N^2:=by
   rw [pow_two]
   exact Nat.le_mul_of_pos_right _ pos
 have eq:4*(263*N)*(263*N)=276676*N^2:=by ring
 omega
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.LinkChains
def joinChain (k:ℕ) (x y:ℕ→ Point) (i:ℕ):Point :=
 if i≤ k then x i else y (i-k)
lemma zer {k i:ℕ} {x y:ℕ→ Point} (before:i≤ k) :
   joinChain k x y i= x i:=by simp [joinChain,before]
lemma zes {k i:ℕ} {x y:ℕ→ Point} (joint:x k= y 0) (after:k≤ i) :
   joinChain k x y i= y (i-k):=by
 rcases after.eq_or_lt with same | later
 · subst i
   simpa [joinChain] using joint
 · simp [joinChain,later.not_ge]
lemma zbu {P:Region} {k l:ℕ} {x y:ℕ→ Point}
   (left:axisChain P k x) (right:axisChain P l y) (joint:x k= y 0) :
   axisChain P (k+l) (joinChain k x y):=by
 intro i hi
 by_cases before:i< k
 · rw [zer before.le,zer (show i+1≤ k by omega)]
   exact left i before
 · have atLeast:k≤ i:=le_of_not_gt before
   rw [zes joint atLeast,zes joint (by omega),
     show i+1-k= i-k+1 by omega]
   exact right (i-k) (by omega)
lemma zbv {k l:ℕ} {x y:ℕ→ Point} (joint:x k= y 0) :
   trace (k+l) (joinChain k x y)= trace k x∪trace l y:=by
 ext p
 constructor
 · rintro ⟨i,hi,hp⟩
   by_cases before:i< k
   · rw [zer before.le,zer (show i+1≤ k by omega)] at hp
     exact Or.inl ⟨i,before,hp⟩
   · have after:k≤ i:=le_of_not_gt before
     rw [zes joint after,zes joint (by omega),
       show i+1-k= i-k+1 by omega] at hp
     exact Or.inr ⟨i-k,by omega,hp⟩
 · rintro (⟨i,hi,hp⟩ | ⟨j,hj,hp⟩)
   · refine ⟨i,by omega,?_⟩
     rwa [zer hi.le,zer (show i+1≤ k by omega)]
   · refine ⟨k+j,by omega,?_⟩
     rwa [zes joint (show k≤ k+j by omega),
       zes joint (show k≤ k+j+1 by omega),
       show k+j-k= j by omega,show k+j+1-k= j+1 by omega]
lemma zgj {P:Region} {a b c:Point} {m n:ℕ}
   (u:reaches P m a b) (v:reaches P n b c):reaches P (m+n) a c:=by
 obtain ⟨k,hk,x,left,start,out⟩:=u
 obtain ⟨l,hl,y,right,into,finish⟩:=v
 have joint:x k= y 0:=out.trans into.symm
 refine ⟨k+l,Nat.add_le_add hk hl,joinChain k x y,zbu left right joint,?_,?_⟩
 · exact (zer (Nat.zero_le k)).trans start
 · rw [zes joint (Nat.le_add_right k l),show k+l-k= l by omega]
   exact finish
lemma zgg {P:Region} {a b:Point} {m:ℕ}
   (u:reaches P m a b):reaches P m b a:=by
 obtain ⟨k,hk,x,path,start,finish⟩:=u
 let rev (i:ℕ):=x (k-i)
 refine ⟨k,hk,rev,?_,by simpa [rev] using finish,by simpa [rev] using start⟩
 intro i hi
 have before:k-(i+1)< k:=by omega
 obtain ⟨axis,inside⟩:=path (k-(i+1)) before
 have index:k-(i+1)+1= k-i:=by omega
 rw [index] at axis inside
 refine ⟨axis.imp Eq.symm Eq.symm,?_⟩
 change Set.uIcc (x (k-i)) (x (k-(i+1)))⊆ P
 rw [Set.uIcc_comm]
 exact inside
lemma zge {P:Region} {B:Box ℝ} {a b:Point}
   (sub:boxSet B⊆ P) (ha:a∈boxSet B) (hb:b∈boxSet B):reaches P 2 a b:=by
 let c:Point:=(b.1,a.2)
 have hc:c∈boxSet B:=⟨hb.1,ha.2⟩
 have route {x y:Point} (hx:x∈boxSet B) (hy:y∈boxSet B) :
     Set.uIcc x y⊆ P:=by
   intro z hz
   rw [Set.uIcc_prod_eq] at hz
   exact sub ⟨Set.uIcc_subset_Icc hx.1 hy.1 hz.1,Set.uIcc_subset_Icc hx.2 hy.2 hz.2⟩
 let points (i:ℕ):=if i=0 then a else if i=1 then c else b
 refine ⟨2,le_rfl,points,?_,rfl,rfl⟩
 intro i hi
 have index:i=0∨i=1:=by omega
 rcases index with rfl | rfl
 · exact ⟨Or.inr rfl,route ha hc⟩
 · exact ⟨Or.inl rfl,route hc hb⟩
lemma zgf {P:Region} {a b:Point} {m n:ℕ}
   (u:reaches P m a b) (le:m≤ n):reaches P n a b:=by
 obtain ⟨k,hk,x,path,start,finish⟩:=u
 exact ⟨k,hk.trans le,x,path,start,finish⟩
end RP
namespace RP
open RX.Definitions RX.LinkChains
private def sublinks (m:ℕ) (y:ℕ→ Point) (n:ℕ) (x:ℕ→ Point) :=
 ∀ j< m,∃ i< n,Set.uIcc (y j) (y (j+1))⊆ Set.uIcc (x i) (x (i+1))
private lemma zhw {m n k:ℕ} {y x z:ℕ→ Point}
   (hy:sublinks m y n x) (hx:sublinks n x k z):sublinks m y k z:=by
 intro j hj
 obtain ⟨i,hi,sub⟩:=hy j hj
 obtain ⟨l,hl,cover⟩:=hx i hi
 exact ⟨l,hl,sub.trans cover⟩
private lemma zhv {P:Region} {m n:ℕ} {y x:ℕ→ Point}
   (path:axisChain P n x) (sub:sublinks m y n x):axisChain P m y:=by
 intro j hj
 obtain ⟨i,hi,link⟩:=sub j hj
 exact ⟨(zaL (path i hi).1 (link Set.left_mem_uIcc) (link Set.right_mem_uIcc)).1,
   link.trans (path i hi).2⟩
private lemma zgK {a b c p:ℝ}
   (ab:p∈Set.uIcc a b) (bc:p∈Set.uIcc b c) (ne:p≠ b) :
   c∈Set.uIcc a b∨a∈Set.uIcc b c:=by
 rcases Set.mem_uIcc.mp ab with ⟨ap,pb⟩ | ⟨bp,pa⟩ <;>
   rcases Set.mem_uIcc.mp bc with ⟨b'p,pc⟩ | ⟨cp,pb'⟩
 · exact (ne (le_antisymm pb b'p)).elim
 · rcases le_total a c with ac | ca
   · exact Or.inl (Set.mem_uIcc_of_le ac (cp.trans pb))
   · exact Or.inr (Set.mem_uIcc_of_ge ca (ap.trans pb'))
 · rcases le_total a c with ac | ca
   · exact Or.inr (Set.mem_uIcc_of_le (bp.trans pa) ac)
   · exact Or.inl (Set.mem_uIcc_of_ge (b'p.trans pc) ca)
 · exact (ne (le_antisymm pb' bp)).elim
private lemma zab {a b c p:Point} (ab:aligned a b) (bc:aligned b c)
   (hp:p∈Set.uIcc a b) (hq:p∈Set.uIcc b c) (ne:p≠ b) :
   Set.uIcc a c⊆ Set.uIcc a b∨Set.uIcc a c⊆ Set.uIcc b c:=by
 rw [Set.uIcc_prod_eq] at hp hq
 rcases ab with ab | ab <;> rcases bc with bc | bc
 · have x:p.1= b.1:=by simpa [ab] using hp.1
   have dy:p.2≠ b.2:=fun eq=>ne (Prod.ext x eq)
   rcases zgK hp.2 hq.2 dy with inner | inner
   · exact Or.inl (Set.uIcc_subset_uIcc Set.left_mem_uIcc
       (by rw [Set.uIcc_prod_eq]; exact ⟨by simp [ab,bc],inner⟩))
   · exact Or.inr (Set.uIcc_subset_uIcc
       (by rw [Set.uIcc_prod_eq]; exact ⟨by simp [ab,bc],inner⟩) Set.right_mem_uIcc)
 · have x:p.1= b.1:=by simpa [ab] using hp.1
   have y:p.2= b.2:=by simpa [bc] using hq.2
   exact (ne (Prod.ext x y)).elim
 · have x:p.1= b.1:=by simpa [bc] using hq.1
   have y:p.2= b.2:=by simpa [ab] using hp.2
   exact (ne (Prod.ext x y)).elim
 · have y:p.2= b.2:=by simpa [ab] using hp.2
   have dx:p.1≠ b.1:=fun eq=>ne (Prod.ext eq y)
   rcases zgK hp.1 hq.1 dx with inner | inner
   · exact Or.inl (Set.uIcc_subset_uIcc Set.left_mem_uIcc
       (by rw [Set.uIcc_prod_eq]; exact ⟨inner,by simp [ab,bc]⟩))
   · exact Or.inr (Set.uIcc_subset_uIcc
       (by rw [Set.uIcc_prod_eq]; exact ⟨inner,by simp [ab,bc]⟩) Set.right_mem_uIcc)
private lemma zce {m i k:ℕ} {y:ℕ→ Point}
   (separated:i+1< k) (endIn:k≤ m)
   (direct:∃ r< m,Set.uIcc (y i) (y k)⊆ Set.uIcc (y r) (y (r+1))) :
   ∃ m'< m,∃ z,z 0= y 0∧z m'= y m∧sublinks m' z m y:=by
 let skip:=k - (i+1)
 let m':=m - skip
 let z (r:ℕ):=if r≤ i then y r else y (r+skip)
 have sync:i+1+skip= k:=by dsimp [skip]; omega
 have back:m'+skip= m:=by dsimp [m']; omega
 have room:i+1≤ m':=by dsimp [m']; omega
 have smaller:m'< m:=by dsimp [m']; omega
 refine ⟨m',smaller,z,by simp [z],?_,?_⟩
 · simp only [z,if_neg (by omega:¬ m'≤ i),back]
 · intro r hr
   rcases lt_trichotomy r i with earlier | equal | later
   · refine ⟨r,hr.trans smaller,?_⟩
     simp only [z,if_pos earlier.le,if_pos (by omega:r+1≤ i)]
     exact Set.Subset.rfl
   · subst r
     simpa only [z,if_pos (le_rfl:i≤ i),if_neg (by omega:¬ i+1≤ i),sync] using direct
   · refine ⟨r+skip,by omega,?_⟩
     simp only [z,if_neg (not_le.mpr later),if_neg (by omega:¬ r+1≤ i),
       show r+1+skip= r+skip+1 by omega]
     exact Set.Subset.rfl
private lemma zcc {m i j:ℕ} {y:ℕ→ Point} {p:Point}
   (gap:i+1< j) (endIn:j< m)
   (crossI:p∈Set.uIcc (y i) (y (i+1))) (crossJ:p∈Set.uIcc (y j) (y (j+1))) :
   ∃ m'< m,∃ z,z 0= y 0∧z m'= y m∧sublinks m' z m y:=by
 let skip:=j - (i+1)
 let m':=m - skip
 let z (r:ℕ):=if r≤ i then y r else if r= i+1 then p else y (r+skip)
 have sync:i+2+skip= j+1:=by dsimp [skip]; omega
 have back:m'+skip= m:=by dsimp [m']; omega
 have room:i+2≤ m':=by dsimp [m']; omega
 have smaller:m'< m:=by dsimp [m']; omega
 refine ⟨m',smaller,z,by simp [z],?_,?_⟩
 · simp only [z,if_neg (by omega:¬ m'≤ i),if_neg (by omega:m'≠ i+1),back]
 · intro r hr
   rcases lt_trichotomy r i with earlier | equal | later
   · refine ⟨r,hr.trans smaller,?_⟩
     simp only [z,if_pos earlier.le,if_pos (by omega:r+1≤ i)]
     exact Set.Subset.rfl
   · subst r
     refine ⟨i,by omega,?_⟩
     simp only [z,if_pos (le_rfl:i≤ i),if_neg (by omega:¬ i+1≤ i)]
     exact Set.uIcc_subset_uIcc_left crossI
   · by_cases next:r= i+1
     · subst r
       refine ⟨j,endIn,?_⟩
       have index:i+1+1+skip= j+1:=by omega
       simp only [z,if_neg (by omega:¬ i+1≤ i),
         if_neg (by omega:¬ i+1+1≤ i),if_neg (by omega:i+1+1≠ i+1),index]
       exact Set.uIcc_subset_uIcc_right crossJ
     · refine ⟨r+skip,by omega,?_⟩
       simp only [z,if_neg (not_le.mpr later),if_neg next,if_neg (by omega:¬ r+1≤ i),
         if_neg (by omega:r+1≠ i+1),show r+1+skip= r+skip+1 by omega]
       exact Set.Subset.rfl
private lemma zci {m i:ℕ} {y:ℕ→ Point} (hi:i< m)
   (flat:y i= y (i+1)) :
   ∃ m'< m,∃ z,z 0= y 0∧z m'= y m∧sublinks m' z m y:=by
 by_cases last:i+1= m
 · refine ⟨i,hi,y,rfl,flat.trans (congrArg y last),?_⟩
   exact fun j hj=>⟨j,hj.trans hi,Set.Subset.rfl⟩
 · refine zce (i:=i) (k:=i+2) (by omega) (by omega) ?_
   exact ⟨i+1,by omega,by rw [flat]⟩
lemma zc2 {P:Region} {n:ℕ} {x:ℕ→ Point} (path:axisChain P n x) :
   ∃ m≤ n,∃ y,axisChain P m y∧simpleChain m y∧y 0= x 0∧y m= x n ∧
     ∀ j< m,∃ i< n,Set.uIcc (y j) (y (j+1))⊆ Set.uIcc (x i) (x (i+1)):=by
 classical
 let viable (m:ℕ):=∃ y,y 0= x 0∧y m= x n∧sublinks m y n x
 have inhabited:∃ m,viable m:=⟨n,x,rfl,rfl,fun i hi=>⟨i,hi,Set.Subset.rfl⟩⟩
 let m:=Nat.find inhabited
 obtain ⟨y,start,finish,sub⟩:=Nat.find_spec inhabited
 have minimal (l:ℕ) (small:l< m):¬ viable l :=
   fun existsY=>small.not_ge (Nat.find_min' inhabited existsY)
 have noShortcut:¬ ∃ m'< m,∃ z,z 0= y 0∧z m'= y m∧sublinks m' z m y:=by
   rintro ⟨m',smaller,z,first,last,contained⟩
   exact minimal m' smaller ⟨z,first.trans start,last.trans finish,zhw contained sub⟩
 have chain:axisChain P m y:=zhv path sub
 refine ⟨m,Nat.find_min' inhabited ⟨x,rfl,rfl,fun i hi=>⟨i,hi,Set.Subset.rfl⟩⟩,
   y,chain,⟨?_,?_⟩,start,finish,sub⟩
 · exact fun i hi eq=>noShortcut (zci hi eq)
 · intro i j ij hj p hp hq
   by_cases neighboring:j= i+1
   · subst j
     refine ⟨rfl,?_⟩
     by_contra different
     rcases zab (chain i (by omega)).1 (chain (i+1) hj).1 hp hq different with keep | keep
     · exact noShortcut (zce (i:=i) (k:=i+2) (by omega) (by omega)
         ⟨i,by omega,keep⟩)
     · exact noShortcut (zce (i:=i) (k:=i+2) (by omega) (by omega)
         ⟨i+1,hj,keep⟩)
   · exact (noShortcut (zcc (by omega) hj hp hq)).elim
end RP
namespace RP
open RX.Definitions RX.LinkChains
lemma zhh {l:ℕ} {x:ℕ→ Point} (a:simpleChain l x)
   (i:ℕ) (hi:i< l) (hit:x 0∈Set.uIcc (x i) (x (i+1))):i=0:=by
 by_contra nonzero
 have positive:0< i:=Nat.pos_of_ne_zero nonzero
 obtain ⟨first,eq⟩:=a.2 0 i positive hi (x 0) Set.left_mem_uIcc hit
 exact a.1 0 (positive.trans hi) (eq.trans (congrArg x first))
lemma zhf {l:ℕ} {x:ℕ→ Point} (a:simpleChain l x)
   (i:ℕ) (hi:i< l) (hit:x l∈Set.uIcc (x i) (x (i+1))):i+1= l:=by
 by_contra earlier
 have lastEnd:l-1+1= l:=by omega
 have lastHit:x l∈Set.uIcc (x (l-1)) (x (l-1+1)):=by
   rw [lastEnd]
   exact Set.right_mem_uIcc
 obtain ⟨_,eq⟩:=a.2 i (l-1) (by omega) (by omega) (x l) hit lastHit
 exact a.1 (l-1) (by omega) (eq.symm.trans (congrArg x lastEnd).symm)
lemma zhg {k l:ℕ} {x y:ℕ→ Point}
   (joint:x k= y 0) (a:simpleChain k x) (b:simpleChain l y)
   (only:∀ z∈trace k x,z∈trace l y→ z= x k) :
   simpleChain (k+l) (joinChain k x y):=by
 constructor
 · intro i hi
   by_cases before:i< k
   · rw [zer before.le,zer (by omega:i+1≤ k)]
     exact a.1 i before
   · have after:k≤ i:=le_of_not_gt before
     rw [zes joint after,zes joint (by omega:k≤ i+1),
       show i+1-k= i-k+1 by omega]
     exact b.1 (i-k) (by omega)
 · intro i j ij hj p hp hq
   by_cases jLeft:j< k
   · have iLeft:i< k:=ij.trans jLeft
     rw [zer iLeft.le,zer (by omega:i+1≤ k)] at hp
     rw [zer jLeft.le,zer (by omega:j+1≤ k)] at hq
     obtain ⟨neighbor,atJoint⟩:=a.2 i j ij jLeft p hp hq
     exact ⟨neighbor,atJoint.trans (zer jLeft.le).symm⟩
   · have jRight:k≤ j:=le_of_not_gt jLeft
     rw [zes joint jRight,zes joint (by omega:k≤ j+1),
       show j+1-k= j-k+1 by omega] at hq
     by_cases iLeft:i< k
     · rw [zer iLeft.le,zer (by omega:i+1≤ k)] at hp
       have pJoint:p= x k:=only p ⟨i,iLeft,hp⟩ ⟨j-k,by omega,hq⟩
       have leftEnd:i+1= k:=zhf a i iLeft (pJoint ▸ hp)
       have yHit:y 0∈Set.uIcc (y (j-k)) (y (j-k+1)):=(pJoint.trans joint) ▸ hq
       have rightStart:j-k=0:=zhh b (j-k) (by omega) yHit
       have jEq:j= k:=by omega
       exact ⟨jEq.trans leftEnd.symm,pJoint.trans
         ((congrArg x jEq).symm.trans (zer jEq.le).symm)⟩
     · have iRight:k≤ i:=le_of_not_gt iLeft
       rw [zes joint iRight,zes joint (by omega:k≤ i+1),
         show i+1-k= i-k+1 by omega] at hp
       obtain ⟨neighbor,atJoint⟩:=b.2 (i-k) (j-k) (by omega) (by omega) p hp hq
       exact ⟨by omega,atJoint.trans (zes joint jRight).symm⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open scoped Classical
private def xSide (Q:Box ℝ) (x:ℝ):=x= Q.x.lo∨x= Q.x.hi
private def ySide (Q:Box ℝ) (y:ℝ):=y= Q.y.lo∨y= Q.y.hi
private lemma zdD {Q:Box ℝ} {z:Point} :
   z∈frontier (boxSet Q)↔z∈boxSet Q∧(xSide Q z.1∨ySide Q z.2):=by
 have closed:IsClosed (boxSet Q):=isClosed_Icc.prod isClosed_Icc
 rw [frontier,closed.closure_eq]
 have inner:interior (boxSet Q)= Set.Ioo Q.x.lo Q.x.hi ×ˢ Set.Ioo Q.y.lo Q.y.hi:=by
   rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
 rw [inner]
 constructor
 · intro h
   refine ⟨h.1,?_⟩
   simp only [xSide,ySide]
   by_contra! away
   rcases away with ⟨⟨xl,xh⟩,⟨yl,yh⟩⟩
   exact h.2 ⟨⟨lt_of_le_of_ne h.1.1.1 xl.symm,lt_of_le_of_ne h.1.1.2 xh⟩,
     ⟨lt_of_le_of_ne h.1.2.1 yl.symm,lt_of_le_of_ne h.1.2.2 yh⟩⟩
 · rintro ⟨hz,side⟩
   refine ⟨hz,?_⟩
   intro hi
   rcases side with (xl | xh) | (yl | yh)
   · exact hi.1.1.ne xl.symm
   · exact hi.1.2.ne xh
   · exact hi.2.1.ne yl.symm
   · exact hi.2.2.ne yh
private lemma za0 {Q:Box ℝ} {x y:Point}
   (hx:x∈boxSet Q) (hy:y∈boxSet Q) :
   Set.uIcc x y⊆ boxSet Q:=by
 have eq:boxSet Q= Set.Icc (Q.x.lo,Q.y.lo) (Q.x.hi,Q.y.hi):=by
   ext z
   exact ⟨fun h=>⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩,
     fun h=>⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩⟩
 rw [eq] at hx hy ⊢
 exact Set.uIcc_subset_Icc hx hy
private lemma zh2 {Q:Box ℝ} {x y:Point}
   (hx:x∈boxSet Q) (hy:y∈boxSet Q) (eq:x.1= y.1) (side:xSide Q x.1) :
   Set.uIcc x y⊆ frontier (boxSet Q):=by
 intro z hz
 have bounds:min x.1 y.1≤ z.1∧z.1≤ max x.1 y.1:=⟨hz.1.1,hz.2.1⟩
 rw [←eq,min_self,max_self] at bounds
 have same:z.1= x.1:=le_antisymm bounds.2 bounds.1
 exact zdD.mpr ⟨za0 hx hy hz,Or.inl (same.symm ▸ side)⟩
private lemma zd2 {Q:Box ℝ} {x y:Point}
   (hx:x∈boxSet Q) (hy:y∈boxSet Q) (eq:x.2= y.2) (side:ySide Q x.2) :
   Set.uIcc x y⊆ frontier (boxSet Q):=by
 intro z hz
 have bounds:min x.2 y.2≤ z.2∧z.2≤ max x.2 y.2:=⟨hz.1.2,hz.2.2⟩
 rw [←eq,min_self,max_self] at bounds
 have same:z.2= x.2:=le_antisymm bounds.2 bounds.1
 exact zdD.mpr ⟨za0 hx hy hz,Or.inr (same.symm ▸ side)⟩
private lemma zfI {Q:Box ℝ} (sz:proper Q) {x:Point}
   (hx:x∈frontier (boxSet Q)) :
   ∃ z∈boxSet Q,xSide Q z.1∧ySide Q z.2 ∧
     (x.1= z.1∨x.2= z.2)∧Set.uIcc x z⊆ frontier (boxSet Q):=by
 obtain ⟨inQ,side⟩:=zdD.mp hx
 rcases side with vertical | horizontal
 · let z:Point:=(x.1,Q.y.lo)
   have hz:z∈boxSet Q:=⟨inQ.1,le_rfl,sz.2.le⟩
   exact ⟨z,hz,vertical,Or.inl rfl,Or.inl rfl,zh2 inQ hz rfl vertical⟩
 · let z:Point:=(Q.x.lo,x.2)
   have hz:z∈boxSet Q:=⟨⟨le_rfl,sz.1.le⟩,inQ.2⟩
   exact ⟨z,hz,Or.inl rfl,horizontal,Or.inr rfl,zd2 inQ hz rfl horizontal⟩
lemma zfM {Q:Box ℝ} (sz:proper Q) {p q:Point}
   (hp:p∈frontier (boxSet Q)) (hq:q∈frontier (boxSet Q)) :
   ∃ m₁ m₂ m₃:Point,
     (p.1= m₁.1∨p.2= m₁.2)∧Set.uIcc p m₁⊆ frontier (boxSet Q) ∧
     (m₁.1= m₂.1∨m₁.2= m₂.2)∧Set.uIcc m₁ m₂⊆ frontier (boxSet Q) ∧
     (m₂.1= m₃.1∨m₂.2= m₃.2)∧Set.uIcc m₂ m₃⊆ frontier (boxSet Q) ∧
     (m₃.1= q.1∨m₃.2= q.2)∧Set.uIcc m₃ q⊆ frontier (boxSet Q):=by
 obtain ⟨a,ha,ax,ay,paxis,pa⟩:=zfI sz hp
 obtain ⟨b,hb,bx,by',qaxis,qb⟩:=zfI sz hq
 let m:Point:=(b.1,a.2)
 have hm:m∈boxSet Q:=⟨hb.1,ha.2⟩
 refine ⟨a,m,b,paxis,pa,Or.inr rfl,zd2 ha hm rfl ay,
   Or.inl rfl,zh2 hm hb rfl bx,qaxis.imp Eq.symm Eq.symm,?_⟩
 rwa [Set.uIcc_comm]
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Regions
open RX.LinkChains RX.Detours
variable {p q r:Point} {m l:ℕ} {K J:Region}
lemma zao (a:arc p q m K):p∈K∧q∈K:=by
 obtain ⟨k,_,x,_,_,first,last,traceEq⟩:=a
 rw [←traceEq]
 refine ⟨Set.mem_insert _ _,?_⟩
 by_cases zero:k=0
 · exact Set.mem_insert_iff.mpr (Or.inl (last.symm.trans ((congrArg x zero).trans first)))
 · refine Set.mem_insert_of_mem _ ⟨k-1,by omega,?_⟩
   rw [show k-1+1= k by omega,last]
   exact Set.right_mem_uIcc
lemma zaq (a:arc p q m K) (le:m≤ l):arc p q l K:=by
 obtain ⟨k,hk,x,axis,simple,first,last,traceEq⟩:=a
 exact ⟨k,hk.trans le,x,axis,simple,first,last,traceEq⟩
lemma zap (a:arc p q m K) (b:arc q r l J)
   (only:∀ z∈K,z∈J→ z= q):arc p r (m+l) (K∪J):=by
 have meeting:q∈K:=(zao a).2
 obtain ⟨k,hk,x,xAxis,xSimple,xFirst,xLast,xTrace⟩:=a
 obtain ⟨j,hj,y,yAxis,ySimple,yFirst,yLast,yTrace⟩:=b
 have joint:=xLast.trans yFirst.symm
 have separated:∀ z∈trace k x,z∈trace j y→ z= x k:=by
   intro z hx hy
   exact (only z (xTrace ▸ Set.mem_insert_of_mem p hx)
     (yTrace ▸ Set.mem_insert_of_mem q hy)).trans xLast.symm
 have inFirst:q= p∨q∈trace k x:=by
   simpa only [←xTrace,Set.mem_insert_iff] using meeting
 refine ⟨k+j,Nat.add_le_add hk hj,joinChain k x y,zbu xAxis yAxis joint,
   zhg joint xSimple ySimple separated,?_,?_,?_⟩
 · exact (zer (Nat.zero_le k)).trans xFirst
 · rw [zes joint (Nat.le_add_right k j),show k+j-k= j by omega]
   exact yLast
 · rw [zbv joint,←xTrace,←yTrace]
   ext z
   simp only [Set.mem_insert_iff,Set.mem_union]
   constructor
   · tauto
   · rintro ((rfl | hx) | rfl | hy)
     · exact Or.inl rfl
     · exact Or.inr (Or.inl hx)
     · exact inFirst.imp_right Or.inl
     · exact Or.inr (Or.inr hy)
lemma zax (axis:aligned p q):arc p q 1 (Set.uIcc p q):=by
 by_cases same:p= q
 · subst q
   refine ⟨0,by decide,fun _=>p,by simp [axisChain],by simp [simpleChain],rfl,rfl,?_⟩
   simp [trace]
 · let x (i:ℕ):=if i=0 then p else q
   refine ⟨1,le_rfl,x,?_,?_,rfl,rfl,?_⟩
   · intro i hi
     have zero:i=0:=by omega
     subst i
     exact ⟨axis,Set.subset_univ _⟩
   · constructor
     · intro i hi
       have zero:i=0:=by omega
       subst i
       exact same
     · intro i j hlt hlt'
       omega
   · have traceEq:trace 1 x= Set.uIcc p q:=by
       ext z
       constructor
       · rintro ⟨i,hi,mem⟩
         have zero:i=0:=by omega
         subst i
         exact mem
       · exact fun hz=>⟨0,by decide,hz⟩
     rw [traceEq,Set.insert_eq_of_mem Set.left_mem_uIcc]
lemma zar {P:Region} (start:p∈P) (r:reaches P m p q) :
   ∃ K⊆ P,arc p q m K:=by
 obtain ⟨n,hn,x,path,first,last⟩:=r
 obtain ⟨k,hk,y,inside,simple,yFirst,yLast,_⟩:=zc2 path
 let K:=insert p (trace k y)
 refine ⟨K,?_,k,hk.trans hn,y,fun i hi=>⟨(inside i hi).1,Set.subset_univ _⟩,
   simple,yFirst.trans first,yLast.trans last,rfl⟩
 intro z hz
 rcases Set.mem_insert_iff.mp hz with rfl | ⟨i,hi,hit⟩
 · exact start
 · exact (inside i hi).2 hit
lemma zat {B:Box ℝ} (ok:proper B)
   (a:p∈frontier (boxSet B)) (b:q∈frontier (boxSet B)) :
   ∃ K⊆ frontier (boxSet B),arc p q 4 K:=by
 obtain ⟨u,v,w,puAxis,pu,uvAxis,uv,vwAxis,vw,wqAxis,wq⟩:=zfM ok a b
 apply zar a
 let x:ℕ→ Point
   | 0=>p
   | 1=>u
   | 2=>v
   | 3=>w
   | _=>q
 refine ⟨4,le_rfl,x,?_,rfl,rfl⟩
 intro i hi
 have inRange:i=0∨i=1∨i=2∨i=3:=by omega
 rcases inRange with rfl | rfl | rfl | rfl
 · exact ⟨puAxis,pu⟩
 · exact ⟨uvAxis,uv⟩
 · exact ⟨vwAxis,vw⟩
 · exact ⟨wqAxis,wq⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.Shells RX.Guides RX.DiskCuts RX.LinkChains
open RX.Shortcuts
lemma zgs {n:ℕ} {A:Family n} {Q:Fin n→ Box ℝ} {p q:Point}
   (pq:related A Q p q):related A Q q p:=by
 rcases pq with same | ⟨i,hi,hp,hq⟩
 · exact Or.inl same.symm
 · exact Or.inr ⟨i,hi,hq,hp⟩
lemma zgt {n:ℕ} {R:Fin n→ Box ℕ} {A V:Family n} {F:Region}
   {Q:Fin n→ Box ℝ} (h:ShellFamily R V F Q) (sub:A⊆ V)
   {p q r:Point} (pq:related A Q p q) (qr:related A Q q r):related A Q p r:=by
 rcases pq with rfl | ⟨i,hi,atP,atQ⟩
 · exact qr
 rcases qr with rfl | ⟨j,hj,atQ',atR⟩
 · exact Or.inr ⟨i,hi,atP,atQ⟩
 have same:i= j:=by
   by_contra diff
   exact Set.disjoint_left.mp (h.separate (sub hi) (sub hj) diff) atQ atQ'
 exact Or.inr ⟨i,hi,atP,same.symm ▸ atR⟩
private lemma zgk {x y:ℝ} {O:Set ℝ}
   (ne:x≠ y) (openO:IsOpen O) (hx:x∈O) :
   ∃ z∈Set.uIcc x y,z∈O∧z≠ x:=by
 obtain ⟨l,u,near,sub⟩:=mem_nhds_iff_exists_Ioo_subset.mp (openO.mem_nhds hx)
 rcases lt_or_gt_of_ne ne with before | after
 · obtain ⟨z,xz,endZ⟩:=exists_between (lt_min before near.2)
   have zy:=endZ.trans_le (min_le_left _ _)
   have zu:=endZ.trans_le (min_le_right _ _)
   refine ⟨z,?_,sub ⟨near.1.trans xz,zu⟩,xz.ne'⟩
   rw [Set.uIcc_of_le before.le]
   exact ⟨xz.le,zy.le⟩
 · obtain ⟨z,startZ,zx⟩:=exists_between (max_lt after near.1)
   have yz:=(le_max_left _ _).trans_lt startZ
   have lz:=(le_max_right _ _).trans_lt startZ
   refine ⟨z,?_,sub ⟨lz,zx.trans near.2⟩,zx.ne⟩
   rw [Set.uIcc_of_ge after.le]
   exact ⟨yz.le,zx.le⟩
private lemma zcW {p q:Point} {O:Region}
   (ne:p≠ q) (openO:IsOpen O) (hp:p∈O) :
   ∃ z∈Set.uIcc p q,z∈O∧z≠ p:=by
 by_cases first:p.1= q.1
 · let along (y:ℝ):Point:=(p.1,y)
   have continuous:Continuous along:=continuous_const.prodMk continuous_id
   have second:p.2≠ q.2:=fun eq=>ne (Prod.ext first eq)
   have near:p.2∈along ⁻¹' O:=hp
   obtain ⟨y,hy,held,diff⟩:=zgk second (openO.preimage continuous) near
   refine ⟨along y,?_,held,fun eq=>diff (congrArg Prod.snd eq)⟩
   rw [Set.uIcc_prod_eq]
   exact ⟨Set.left_mem_uIcc,hy⟩
 · let along (x:ℝ):Point:=(x,p.2)
   have continuous:Continuous along:=continuous_id.prodMk continuous_const
   have near:p.1∈along ⁻¹' O:=hp
   obtain ⟨x,hx,held,diff⟩:=zgk first (openO.preimage continuous) near
   refine ⟨along x,?_,held,fun eq=>diff (congrArg Prod.fst eq)⟩
   rw [Set.uIcc_prod_eq]
   exact ⟨hx,Set.left_mem_uIcc⟩
private lemma zhE {n:ℕ} {A:Family n} {Q:Fin n→ Box ℝ}
   {p q:Point} (ne:p≠ q)
   (unique:∀ z∈Set.uIcc p q,related A Q p z→ z= p) :
   ∀ i∈A,p∉ interior (boxSet (Q i)):=by
 intro i hi inside
 obtain ⟨z,on,small,diff⟩:=zcW ne isOpen_interior inside
 exact diff (unique z on (Or.inr ⟨i,hi,interior_subset inside,interior_subset small⟩))
lemma zhF {n:ℕ} {R:Fin n→ Box ℕ} {A V:Family n} {F:Region}
   {Q:Fin n→ Box ℝ} (_h:ShellFamily R V F Q) (_sub:A⊆ V) {p q:Point}
   (_axis:aligned p q) (ne:p≠ q)
   (left:∀ z∈Set.uIcc p q,related A Q p z→ z= p)
   (right:∀ z∈Set.uIcc p q,related A Q q z→ z= q):tight A Q p q:=by
 refine ⟨fun rel=>ne (left q Set.right_mem_uIcc rel).symm,left,right,fun i hi=>?_⟩
 exact ⟨zhE ne left i hi,
   zhE ne.symm (by rwa [Set.uIcc_comm]) i hi⟩
lemma zgr {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n} {F P:Region}
   {Q:Fin n→ Box ℝ} (h:ShellFamily R V F Q) {p q:Point}
   (mark:p∈marked P V Q) (rel:related (fresh V Q P) Q p q):p= q:=by
 classical
 rcases rel with same | ⟨i,hi,atP,_⟩
 · exact same
 have data:=Finset.mem_filter.mp hi
 rcases mark with rim | shell
 · exact (rim.2 (data.2 atP)).elim
 · obtain ⟨j,hj,pj⟩:=Set.mem_iUnion₂.mp shell
   obtain ⟨jV,notFresh⟩:=Finset.mem_sdiff.mp hj
   by_cases same:i= j
   · exact (notFresh (same ▸ hi)).elim
   · exact (Set.disjoint_left.mp (h.separate data.1 jV same) atP pj).elim
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.Shells RX.DiskCuts RX.Detours RX.Shortcuts RX.Drawing
open RX.LinkChains
lemma zcw {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n} {F P:Region}
   {Q:Fin n→ Box ℝ} {p q:Point}
   (h:ShellFamily R V F Q) (sub:X⊆ V) (inside:p∈P)
   (jump:related (fresh V Q P) Q p q)
   (a:∀ i∈fresh V Q P,p∉ interior (boxSet (Q i)))
   (b:∀ i∈fresh V Q P,q∉ interior (boxSet (Q i)))
   (safe:∀ i∈X,p∉ interior (boxSet (Q i))) :
   ∃ M,arc p q 4 M∧M⊆ P∧(∀ z∈M,related (fresh V Q P) Q p z) ∧
     ∀ i∈X,Disjoint M (interior (boxSet (Q i))):=by
 classical
 rcases jump with rfl | ⟨i,hi,hp,hq⟩
 · have single:arc p p 4 {p}:=by
     simpa [Set.uIcc_self] using
       zaq (zax (p:=p) (q:=p) (Or.inl rfl)) (by decide:1≤4)
   refine ⟨{p},single,Set.singleton_subset_iff.mpr inside,?_,?_⟩
   · intro z hz
     exact Or.inl (Set.mem_singleton_iff.mp hz).symm
   · intro i hi
     exact Set.disjoint_left.mpr fun z hz inj=>safe i hi ((Set.mem_singleton_iff.mp hz) ▸ inj)
 · have iV:=(Finset.mem_filter.mp hi).1
   have iInside:=(Finset.mem_filter.mp hi).2
   have pOn:p∈frontier (boxSet (Q i)):=⟨subset_closure hp,a i hi⟩
   have qOn:q∈frontier (boxSet (Q i)):=⟨subset_closure hq,b i hi⟩
   obtain ⟨M,perimeter,curve⟩:=zat (h.size i) pOn qOn
   have closed:IsClosed (boxSet (Q i)):=isClosed_Icc.prod isClosed_Icc
   have insideBox:M⊆ boxSet (Q i):=fun z hz=>closed.closure_eq ▸ (perimeter hz).1
   refine ⟨M,curve,insideBox.trans (iInside.trans interior_subset),?_,?_⟩
   · exact fun z hz=>Or.inr ⟨i,hi,hp,insideBox hz⟩
   · intro j hj
     apply Set.disjoint_left.mpr
     intro z hz inner
     by_cases same:i= j
     · subst j
       exact (perimeter hz).2 inner
     · exact Set.disjoint_left.mp (h.separate iV (sub hj) same) (insideBox hz) (interior_subset inner)
lemma zhC {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n} {F P:Region}
   {Q:Fin n→ Box ℝ} (_h:ShellFamily R V F Q) {U:Family n} {Z:Region}
   {p q r:Point} (new:through V Q p q⊆ fresh V Q P)
   (contacts:∀ i∈U,(Z∩boxSet (Q i)).Nonempty)
   (only:∀ z∈Set.uIcc p q,∀ w∈Z,related (fresh V Q P) Q z w→ z= q∧w= r) :
   Disjoint (through V Q p q) U:=by
 classical
 apply Finset.disjoint_left.mpr
 intro i throughI restI
 obtain ⟨_,⟨z,zLine,zBox⟩,_,notEnd⟩:=Finset.mem_filter.mp throughI
 obtain ⟨w,wIn,wBox⟩:=contacts i restI
 have shared:related (fresh V Q P) Q z w:=Or.inr ⟨i,new throughI,zBox,wBox⟩
 exact notEnd ((only z zLine w wIn shared).1 ▸ zBox)
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Regions
open RX.Shells RX.DiskCuts RX.Shortcuts
open RX.Drawing RX.Detours
open scoped Classical
private lemma zcx {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n}
   {F P:Region} {Q:Fin n→ Box ℝ} (h:ShellFamily R V F Q) {x y z:Point}
   (xy:related (fresh V Q P) Q x y) (yz:related (fresh V Q P) Q y z) :
   related (fresh V Q P) Q x z :=
 zgt h (Finset.filter_subset _ _) xy yz
lemma zct {n:ℕ} {R:Fin n→ Box ℕ} {V X U D H E:Family n}
   {F P K J M Z:Region} {Q:Fin n→ Box ℝ} {p q r s:Point} {a b:ℕ}
   (h:ShellFamily R V F Q)
   (left:Draw P V X Q U D p q a (Set.uIcc p q) K)
   (right:Draw P V X Q H E r s b Z J)
   (jump:related (fresh V Q P) Q q r)
   (only:∀ z∈Set.uIcc p q,∀ w∈Z,related (fresh V Q P) Q z w→ z= q∧w= r)
   (aM:arc q r 4 M) (classM:∀ z∈M,related (fresh V Q P) Q q z) :
   arc p s (a+4+b) (K∪M∪J):=by
 have front:=zap left.path aM (fun z hK hM=>left.right z hK (classM z hM))
 apply zap front right.path
 intro z hz hJ
 rcases hz with hK | hM
 · obtain ⟨x,hx,closeX⟩:=left.near hK
   obtain ⟨y,hy,closeY⟩:=right.near hJ
   have same:=(only x hx y hy (zcx h (zgs closeX) closeY)).2
   exact right.left z hJ (same ▸ zgs closeY)
 · exact right.left z hJ (zcx h (zgs jump) (classM z hM))
lemma zcv {n:ℕ} {R:Fin n→ Box ℕ} {V X U D H E:Family n}
   {F P K J M Z:Region} {Q:Fin n→ Box ℝ} {p q r s:Point} {a b:ℕ}
   (h:ShellFamily R V F Q)
   (left:Draw P V X Q U D p q a (Set.uIcc p q) K)
   (right:Draw P V X Q H E r s b Z J)
   (jump:related (fresh V Q P) Q q r)
   (only:∀ z∈Set.uIcc p q,∀ w∈Z,related (fresh V Q P) Q z w→ z= q∧w= r)
   (_aM:arc q r 4 M) (classM:∀ z∈M,related (fresh V Q P) Q q z)
   (inZ:s∈Z) (ne:¬ related (fresh V Q P) Q p q)
   (other:¬ related (fresh V Q P) Q r s) :
   (∀ z∈K∪M∪J,related (fresh V Q P) Q p z→ z= p) ∧
   (∀ z∈K∪M∪J,related (fresh V Q P) Q s z→ z= s):=by
 constructor
 · rintro z ((hK | hM) | hJ) pz
   · exact left.left z hK pz
   · exact (ne (zcx h pz (zgs (classM z hM)))).elim
   · obtain ⟨w,hw,zw⟩:=right.near hJ
     have same:=(only p Set.left_mem_uIcc w hw (zcx h pz zw)).1
     exact (ne (Or.inl same)).elim
 · rintro z ((hK | hM) | hJ) sz
   · obtain ⟨w,hw,zw⟩:=left.near hK
     have same:=(only w hw s inZ (zcx h (zgs zw) (zgs sz))).2
     exact (other (Or.inl same.symm)).elim
   · have rz:=zcx h (zgs jump) (classM z hM)
     exact (other (zcx h rz (zgs sz))).elim
   · exact right.right z hJ sz
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Regions
open RX.Shells RX.LinkChains
private lemma zhO {l r a b:ℝ}
   (inside:a∈Set.Icc l r) (outside:b∉ Set.Icc l r) (ne:a≠ b) :
   ∃ u∈Set.uIcc a b,u≠ b∧u∈Set.Icc l r∧(u= l∨u= r) ∧
     ∀ z∈Set.uIcc u b,z∈Set.Icc l r→ z= u:=by
 rcases lt_or_gt_of_ne ne with forward | backward
 · have rBefore:r< b:=lt_of_not_ge fun lt =>
     outside ⟨inside.1.trans forward.le,lt⟩
   have between:r∈Set.uIcc a b:=by
     rw [Set.uIcc_of_le forward.le]
     exact ⟨inside.2,rBefore.le⟩
   refine ⟨r,between,rBefore.ne,⟨inside.1.trans inside.2,le_rfl⟩,Or.inr rfl,?_⟩
   intro z hz inBox
   rw [Set.uIcc_of_le rBefore.le] at hz
   exact le_antisymm inBox.2 hz.1
 · have bBefore:b< l:=lt_of_not_ge fun lt =>
     outside ⟨lt,backward.le.trans inside.2⟩
   have between:l∈Set.uIcc a b:=by
     rw [Set.uIcc_comm,Set.uIcc_of_le backward.le]
     exact ⟨bBefore.le,inside.1⟩
   refine ⟨l,between,bBefore.ne.symm,⟨le_rfl,inside.1.trans inside.2⟩,Or.inl rfl,?_⟩
   intro z hz inBox
   rw [Set.uIcc_comm,Set.uIcc_of_le bBefore.le] at hz
   exact le_antisymm hz.2 inBox.1
private lemma zhN {Q:Box ℝ} {a b:Point} (axis:aligned a b) (ne:a≠ b)
   (ha:a∈boxSet Q) (hb:b∉ boxSet Q) :
   ∃ u∈Set.uIcc a b,u≠ b∧u∈boxSet Q∧u∉ interior (boxSet Q) ∧
     ∀ z∈Set.uIcc u b,z∈boxSet Q→ z= u:=by
 rcases axis with vert | horiz
 · have outside:b.2∉ Set.Icc Q.y.lo Q.y.hi:=fun h=>hb ⟨vert ▸ ha.1,h⟩
   have vertical:a.2≠ b.2:=fun eq=>ne (Prod.ext vert eq)
   obtain ⟨y,hy,yNe,yIn,side,last⟩:=zhO ha.2 outside vertical
   let u:Point:=(a.1,y)
   have link:u∈Set.uIcc a b:=by
     rw [Set.uIcc_prod_eq]
     exact ⟨by simp [←vert,u],hy⟩
   refine ⟨u,link,fun eq=>yNe (congrArg Prod.snd eq),⟨ha.1,yIn⟩,?_,?_⟩
   · rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
     intro inside
     rcases side with eq | eq
     · exact inside.2.1.ne eq.symm
     · exact inside.2.2.ne eq
   · intro z hz inside
     rw [Set.uIcc_prod_eq] at hz
     have first:z.1= a.1:=by simpa [u,←vert] using hz.1
     exact Prod.ext first (last z.2 hz.2 inside.2)
 · have outside:b.1∉ Set.Icc Q.x.lo Q.x.hi:=fun h=>hb ⟨h,horiz ▸ ha.2⟩
   have horizontal:a.1≠ b.1:=fun eq=>ne (Prod.ext eq horiz)
   obtain ⟨x,hx,xNe,xIn,side,last⟩:=zhO ha.1 outside horizontal
   let u:Point:=(x,a.2)
   have link:u∈Set.uIcc a b:=by
     rw [Set.uIcc_prod_eq]
     exact ⟨hx,by simp [←horiz,u]⟩
   refine ⟨u,link,fun eq=>xNe (congrArg Prod.fst eq),⟨xIn,ha.2⟩,?_,?_⟩
   · rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
     intro inside
     rcases side with eq | eq
     · exact inside.1.1.ne eq.symm
     · exact inside.1.2.ne eq
   · intro z hz inside
     rw [Set.uIcc_prod_eq] at hz
     have second:z.2= a.2:=by simpa [u,←horiz] using hz.2
     exact Prod.ext (last z.1 hz.1 inside.1) second
lemma zhR {n:ℕ} {R:Fin n→ Box ℕ} {V A:Family n} {F:Region}
   {Q:Fin n→ Box ℝ} (h:ShellFamily R V F Q) (sub:A⊆ V) {a b:Point}
   (axis:aligned a b) (ne:a≠ b)
   (different:∀ i∈A,a∈boxSet (Q i)→ b∉ boxSet (Q i)) :
   ∃ u∈Set.uIcc a b,u≠ b ∧
     (∀ i∈A,a∈boxSet (Q i)→ u∈boxSet (Q i)) ∧
     (u= a∨∃ i∈A,a∈boxSet (Q i)) ∧
     (∀ i∈A,u∉ interior (boxSet (Q i))) ∧
     (∀ i∈A,u∈boxSet (Q i)→∀ z∈Set.uIcc u b,z∈boxSet (Q i)→ z= u):=by
 classical
 have unique {i j:Fin n} (hi:i∈A) (hj:j∈A) {p:Point}
     (inI:p∈boxSet (Q i)) (inJ:p∈boxSet (Q j)):i= j:=by
   by_contra separate
   exact Set.disjoint_left.mp (h.separate (sub hi) (sub hj) separate) inI inJ
 by_cases start:∃ i∈A,a∈boxSet (Q i)
 · obtain ⟨i,hi,aIn⟩:=start
   obtain ⟨u,hu,notEnd,uIn,perimeter,last⟩ :=
     zhN axis ne aIn (different i hi aIn)
   refine ⟨u,hu,notEnd,?_,Or.inr ⟨i,hi,aIn⟩,?_,?_⟩
   · intro j hj atStart
     exact unique hi hj aIn atStart ▸ uIn
   · intro j hj inside
     have same:=unique hi hj uIn (interior_subset inside)
     exact perimeter (same.symm ▸ inside)
   · intro j hj contains z hz atZ
     have same:=unique hi hj uIn contains
     exact last z hz (same.symm ▸ atZ)
 · refine ⟨a,Set.left_mem_uIcc,ne,?_,Or.inl rfl,?_,?_⟩
   · exact fun _ _ inside=>inside
   · exact fun i hi inside=>start ⟨i,hi,interior_subset inside⟩
   · exact fun i hi inside _ _ _=>(start ⟨i,hi,inside⟩).elim
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Shells RX.Regions
open RX.LinkChains RX.Shortcuts
lemma zha {n:ℕ} {A:Family n} {Q:Fin n→ Box ℝ}
   {p q:Point} (h:related A Q p q):related A Q q p:=by
 rcases h with eq | ⟨i,hi,atP,atQ⟩
 · exact Or.inl eq.symm
 · exact Or.inr ⟨i,hi,atQ,atP⟩
lemma zhb {n:ℕ} {R:Fin n→ Box ℕ} {V A:Family n}
   {F:Region} {Q:Fin n→ Box ℝ} (h:ShellFamily R V F Q) (sub:A⊆ V)
   {p q r:Point} (hp:related A Q p q) (hr:related A Q q r):related A Q p r:=by
 rcases hp with rfl | ⟨i,hi,atP,atQi⟩
 · exact hr
 rcases hr with rfl | ⟨j,hj,atQj,atR⟩
 · exact Or.inr ⟨i,hi,atP,atQi⟩
 have eq:i= j:=by
   by_contra ne
   exact Set.disjoint_left.mp (h.separate (sub hi) (sub hj) ne) atQi atQj
 exact Or.inr ⟨i,hi,atP,eq.symm ▸ atR⟩
lemma zey {n:ℕ} {R:Fin n→ Box ℕ} {V A:Family n} {F P:Region}
   {Q:Fin n→ Box ℝ} (h:ShellFamily R V F Q) (sub:A⊆ V)
   {l:ℕ} {x:ℕ→ Point} (path:axisChain P l x) {u:Point}
   (hit:u∈hull A Q (trace l x)) (out:¬related A Q u (x l)) :
   ∃ i< l,∃ w∈Set.uIcc (x i) (x (i+1)),
     related A Q u w∧(∀ a∈A,w∉ interior (boxSet (Q a))) ∧
     (∀ z∈Set.uIcc w (x (i+1)),related A Q u z→ z= w) ∧
     ∀ j,i< j→ j< l→∀ z∈Set.uIcc (x j) (x (j+1)),¬related A Q u z:=by
 classical
 let hits:=(Finset.range l).filter fun i =>
   ∃ z∈Set.uIcc (x i) (x (i+1)),related A Q u z
 have hasHit:hits.Nonempty:=by
   obtain ⟨a,⟨i,hi,ha⟩,relatedA⟩:=hit
   exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,a,ha,relatedA⟩⟩
 let i:=hits.max' hasHit
 obtain ⟨iRange,a,ha,relatedA⟩:=Finset.mem_filter.mp
   (Finset.max'_mem hits hasHit)
 have hi:i< l:=Finset.mem_range.mp iRange
 have later (j:ℕ) (ij:i< j) (jl:j< l)
     (z:Point) (hz:z∈Set.uIcc (x j) (x (j+1))):¬related A Q u z:=by
   intro relatedZ
   have mem:j∈hits:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr jl,z,hz,relatedZ⟩
   exact (not_le_of_gt ij) (Finset.le_max' hits j mem)
 have endOut:¬related A Q u (x (i+1)):=by
   rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with before | last
   · exact later (i+1) (Nat.lt_succ_self i) before (x (i+1)) Set.left_mem_uIcc
   · exact (show i+1= l from last).symm ▸ out
 have ne:a≠ x (i+1):=fun eq=>endOut (eq ▸ relatedA)
 have different (j:Fin n) (hj:j∈A) (atA:a∈boxSet (Q j)) :
     x (i+1)∉ boxSet (Q j) :=
   fun atEnd=>endOut (zhb h sub relatedA
     (Or.inr ⟨j,hj,atA,atEnd⟩))
 obtain ⟨axis,interval⟩:=zaL (path i hi).1 ha Set.right_mem_uIcc
 obtain ⟨w,hw,_,retain,start,boundary,only⟩:=zhR h sub axis ne different
 have relatedW:related A Q u w:=by
   apply zhb h sub relatedA
   rcases start with eq | ⟨j,hj,atA⟩
   · exact Or.inl eq.symm
   · exact Or.inr ⟨j,hj,atA,retain j hj atA⟩
 refine ⟨i,hi,w,interval hw,relatedW,boundary,?_,later⟩
 intro z hz relatedZ
 rcases zhb h sub (zha relatedW) relatedZ
     with eq | ⟨j,hj,atW,atZ⟩
 · exact eq.symm
 · exact only j hj atW z hz atZ
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.Shells
open RX.LinkChains RX.Shortcuts
lemma zhc {n:ℕ} {R:Fin n→ Box ℕ} {V A:Family n} {F P:Region}
   {Q:Fin n→ Box ℝ} (h:ShellFamily R V F Q) (sub:A⊆ V)
   {l:ℕ} {x:ℕ→ Point} (path:axisChain P l x) {u:Point}
   (hit:u∈hull A Q (trace l x)) (out:¬ related A Q u (x l))
   (endOnly:∀ i< l,∀ z∈Set.uIcc (x i) (x (i+1)),
     related A Q (x l) z→ i+1=l∧z=x l) :
   ∃ m≤ l,∃ y,0< m∧y m= x l∧related A Q u (y 0)∧axisChain P m y ∧
     (∀ i< m,sourceLink l x (y i) (y (i+1))) ∧
     (∀ i< m,∀ z∈Set.uIcc (y i) (y (i+1)),
       related A Q (y 0) z→ i=0∧z=y 0) ∧
     (∀ i< m,∀ z∈Set.uIcc (y i) (y (i+1)),
       related A Q (y m) z→ i+1=m∧z=y m):=by
 obtain ⟨i,hi,w,hw,atW,_,firstOnly,later⟩:=zey h sub path hit out
 let m:=l-i
 let y (j:ℕ):=if j=0 then w else x (i+j)
 have total:i+m=l:=Nat.add_sub_of_le hi.le
 have positive:0< m:=Nat.sub_pos_of_lt hi
 have first:y 0=w:=if_pos rfl
 have next (j:ℕ):y (j+1)=x (i+j+1):=by
   dsimp [y]
   rw [Nat.add_assoc]
 have last:y m=x l:=by
   dsimp only [y]
   rw [if_neg positive.ne',total]
 have inherited (j:ℕ) (_hj:j< m) :
     aligned (y j) (y (j+1)) ∧
     Set.uIcc (y j) (y (j+1))⊆ Set.uIcc (x (i+j)) (x (i+j+1)):=by
   rw [next]
   by_cases zero:j=0
   · subst j
     rw [first,Nat.add_zero]
     exact zaL (path i hi).1 hw Set.right_mem_uIcc
   · have head:y j= x (i+j):=if_neg zero
     rw [head]
     exact ⟨(path (i+j) (by omega)).1,Set.Subset.rfl⟩
 refine ⟨m,Nat.sub_le _ _,y,positive,last,first.symm ▸ atW,?_,?_,?_,?_⟩
 · intro j hj
   exact ⟨(inherited j hj).1,(inherited j hj).2.trans (path (i+j) (by omega)).2⟩
 · intro j hj
   exact ⟨i+j,by omega,(inherited j hj).2⟩
 · intro j hj z hz relatedZ
   have relatedU:=zgt h sub atW (first ▸ relatedZ)
   by_cases zero:j=0
   · subst j
     rw [first,next,Nat.add_zero] at hz
     exact ⟨rfl,(firstOnly z hz relatedU).trans first.symm⟩
   · exact (later (i+j) (by omega) (by omega) z ((inherited j hj).2 hz) relatedU).elim
 · intro j hj z hz relatedZ
   have old:=endOnly (i+j) (by omega) z ((inherited j hj).2 hz) (last ▸ relatedZ)
   exact ⟨by omega,old.2.trans last.symm⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
open RX.GridIndex RX.IndexTree RX.GridNetwork
open RX.Spines RX.SegmentTrees RX.Shells RX.Winding
open RX.DiskCuts RX.LinkChains RX.Guides
variable {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n} {F P:Region}
 {Q:Fin n→ Box ℝ} {S:Fin n→ Segment} {T:Family n} {k:ℕ}
open RX.Shortcuts RX.Detours
variable {A:Family n} {l m:ℕ} {x y:ℕ→ Point} {p q:Point} {Z:Region}
lemma zgH (runs:Runs A Q l x m p q Z) :
   Z⊆ trace l x∧p∈Z∧q∈Z:=by
 induction runs with
 | last link _ =>
   obtain ⟨i,hi,sub⟩:=link
   exact ⟨fun _ hp=>⟨i,hi,sub hp⟩,Set.left_mem_uIcc,Set.right_mem_uIcc⟩
 | step link _ _ _ _ ih =>
   obtain ⟨i,hi,sub⟩:=link
   exact ⟨Set.union_subset (fun _ hp=>⟨i,hi,sub hp⟩) ih.1,
     Or.inl Set.left_mem_uIcc,Or.inr ih.2.2⟩
lemma zgG {a:ℕ} (runs:Runs A Q m y a p q Z)
   (links:∀ i< m,sourceLink l x (y i) (y (i+1))):Runs A Q l x a p q Z:=by
 have lift {u v:Point} (hit:sourceLink m y u v):sourceLink l x u v:=by
   obtain ⟨i,hi,le⟩:=hit
   obtain ⟨j,hj,sub⟩:=links i hi
   exact ⟨j,hj,le.trans sub⟩
 induction runs with
 | last link ends=>exact .last (lift link) ends
 | step link ends jump _ only ih=>exact .step (lift link) ends jump ih only
lemma zdH (h:ShellFamily R V F Q) (sub:A⊆ V)
   (path:axisChain P l x) (pos:0< l) (diff:¬ related A Q (x 0) (x l))
   (first:∀ i< l,∀ z∈Set.uIcc (x i) (x (i+1)),related A Q (x 0) z→ i=0∧z= x 0)
   (last:∀ i< l,∀ z∈Set.uIcc (x i) (x (i+1)),related A Q (x l) z→ i+1= l∧z= x l) :
   ∃ a≤ l,∃ K,Runs A Q l x a (x 0) (x l) K:=by
 induction l using Nat.strong_induction_on generalizing x with
 | h l ih =>
   cases l with
   | zero=>omega
   | succ r =>
     by_cases zero:r=0
     · subst r
       have ne:x 0≠ x 1:=fun eq=>diff (Or.inl eq)
       exact ⟨1,le_rfl,_,.last ⟨0,pos,Set.Subset.rfl⟩ (zhF h sub (path 0 pos).1 ne
         (fun z hz f=>(first 0 pos z hz f).2) (fun z hz f=>(last 0 pos z hz f).2))⟩
     let t:=fun i=>x (i+1)
     have tailPath:axisChain P r t:=fun i hi=>path (i+1) (by omega)
     have out:x 0∉ hull A Q (trace r t):=by
       rintro ⟨z,⟨i,hi,hz⟩,rel⟩
       have eq:=(first (i+1) (by omega) z hz rel).1
       omega
     have hit:x 1∈hull A Q (trace r t) :=
       ⟨x 1,⟨0,by omega,Set.left_mem_uIcc⟩,Or.inl rfl⟩
     have dis:(A:Set (Fin n)).PairwiseDisjoint (fun i=>boxSet (Q i)) :=
       fun _ hi _ hj neq=>h.separate (sub hi) (sub hj) neq
     obtain ⟨u,onLink,inHull,early,_⟩ :=
       zdr (zhH r t) dis (path 0 pos).1 out hit
     have endOut:¬ related A Q u (t r):=by
       intro same
       have eq:=(last 0 pos u onLink (zgs same)).1
       omega
     have endOnly:∀ i< r,∀ z∈Set.uIcc (t i) (t (i+1)),
         related A Q (t r) z→ i+1= r∧z= t r:=by
       intro i hi z hz rel
       obtain ⟨eq,e⟩:=last (i+1) (by omega) z hz rel
       exact ⟨by omega,e⟩
     obtain ⟨d,le,y,dpos,fin,jump,axis,links,start,endY⟩ :=
       zhc h sub tailPath inHull endOut endOnly
     have avoid:¬ related A Q (y 0) (y d):=by
       rw [fin]
       exact fun both=>endOut (zgt h sub jump both)
     obtain ⟨a,ha,K,rest⟩:=ih d (by omega) axis dpos avoid start endY
     rw [fin] at rest
     have tail:=zgG rest links
     have back:∀ i< r,sourceLink (r+1) x (t i) (t (i+1)) :=
       fun i hi=>⟨i+1,by omega,Set.Subset.rfl⟩
     obtain ⟨left,smaller⟩:=zaL (path 0 pos).1 Set.left_mem_uIcc onLink
     have ends:tight A Q (x 0) u:=by
       refine zhF h sub left (fun eq=>out (eq.symm ▸ inHull))
         (fun z hz rel=>(first 0 pos z (smaller hz) rel).2) ?_
       intro z hz rel
       obtain ⟨v,vtrace,rv⟩:=inHull
       exact early z hz ⟨v,vtrace,zgt h sub (zgs rel) rv⟩
     refine ⟨a+1,by omega,_,.step ⟨0,pos,smaller⟩ ends jump (zgG tail back) ?_⟩
     intro z hz w hw same
     have zu:=early z hz ⟨w,(zgH tail).1 hw,same⟩
     subst z
     obtain ⟨i,hi,onY⟩:=(zgH rest).1 hw
     exact ⟨rfl,(start i hi w onY (zgt h sub (zgs jump) same)).2⟩
lemma ze1 (h:ShellFamily R V F Q) (path:axisChain P l x)
   (start:x 0∈marked P V Q) (finish:x l∈marked P V Q) (ne:x 0≠ x l) :
   ∃ a≤ l,∃ K,Runs (fresh V Q P) Q l x a (x 0) (x l) K:=by
 obtain ⟨d,le,y,chain,simple,left,right,links⟩:=zc2 path
 have diff:y 0≠ y d:=by rwa [left,right]
 have pos:0< d:=Nat.pos_of_ne_zero (fun eq=>diff (congrArg y eq.symm))
 rw [←left] at start
 rw [←right] at finish
 have first (i:ℕ) (hi:i< d) (z:Point) (hz:z∈Set.uIcc (y i) (y (i+1)))
     (rel:related (fresh V Q P) Q (y 0) z):i=0∧z= y 0:=by
   have eq:=zgr h start rel
   exact ⟨zhh simple i hi (eq.symm ▸ hz),eq.symm⟩
 have last (i:ℕ) (hi:i< d) (z:Point) (hz:z∈Set.uIcc (y i) (y (i+1)))
     (rel:related (fresh V Q P) Q (y d) z):i+1= d∧z= y d:=by
   have eq:=zgr h finish rel
   exact ⟨zhf simple i hi (eq.symm ▸ hz),eq.symm⟩
 obtain ⟨a,ha,K,walk⟩:=zdH h (Finset.filter_subset _ _) chain pos
   (fun rel=>diff (zgr h start rel)) first last
 rw [left,right] at walk
 exact ⟨a,ha.trans le,K,zgG walk links⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.Shells RX.Detours
open scoped Classical
private lemma zbc (Q:Box ℝ):frontier (boxSet Q)⊆ boxSet Q:=by
 intro z hz
 have closed:IsClosed (boxSet Q):=isClosed_Icc.prod isClosed_Icc
 rw [←closed.closure_eq]
 exact hz.1
private lemma zba {Q:Box ℝ} {z w:Point}
   (hz:z∈boxSet Q) (hw:w∈boxSet Q):Set.uIcc z w⊆ boxSet Q:=by
 rw [Set.uIcc_prod_eq]
 exact fun _ h=>⟨Set.uIcc_subset_Icc hz.1 hw.1 h.1,Set.uIcc_subset_Icc hz.2 hw.2 h.2⟩
lemma zfU {n:ℕ} {R:Fin n→ Box ℕ} {V D L H:Family n}
   {F K J M:Region} {Q:Fin n→ Box ℝ} {i:Fin n} {p q u v:Point}
   (h:ShellFamily R V F Q) (sub:D⊆ through V Q p q)
   (li:i∉ L) (ri:i∉ H) (eq:insert i (L∪H)= D)
   (ls:L⊆ through V Q p u) (rs:H⊆ through V Q v q)
   (uv:u∈frontier (boxSet (Q i))) (vv:v∈frontier (boxSet (Q i)))
   (s:Set.uIcc p u⊆ Set.uIcc p q) (t:Set.uIcc v q⊆ Set.uIcc p q)
   (left:∀ z∈Set.uIcc p u,z∈boxSet (Q i)→ z= u)
   (right:∀ z∈Set.uIcc v q,z∈boxSet (Q i)→ z= v)
   (sep:∀ z∈Set.uIcc p u,∀ w∈Set.uIcc v q,Set.uIcc u v⊆ Set.uIcc z w)
   (cover:∀ z∈Set.uIcc p q,z∈Set.uIcc p u∨z∈Set.uIcc v q∨z∈interior (boxSet (Q i)))
   (mk:M⊆ frontier (boxSet (Q i)))
   (l:protects L Q p u K) (r:protects H Q v q J) :
   protects D Q p q (K∪M∪J):=by
 have liD:L⊆ D:=fun _ ha=>eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ ha)
 have riD:H⊆ D:=fun _ ha=>eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ ha)
 have iD:i∈D:=eq ▸ Finset.mem_insert_self _ _
 have memV {a:Fin n} (ha:a∈D):a∈V:=(Finset.mem_filter.mp (sub ha)).1
 have avoids_perimeter {a b:Fin n} (ha:a∈D) (hb:b∈D)
     {z:Point} (atB:z∈frontier (boxSet (Q b))):z∉ interior (boxSet (Q a)):=by
   by_cases same:a= b
   · exact same.symm ▸ atB.2
   · intro inside
     exact Set.disjoint_left.mp (h.separate (memV ha) (memV hb) same)
       (interior_subset inside) (zbc _ atB)
 have notBoth {a:Fin n} (ha:a∈D) (ne:a≠ i)
     {z w:Point} (hz:z∈Set.uIcc p u) (hw:w∈Set.uIcc v q)
     (za:z∈boxSet (Q a)) (wa:w∈boxSet (Q a)):False:=by
   have ua:=zba za wa (sep z hz w hw Set.left_mem_uIcc)
   exact Set.disjoint_left.mp (h.separate (memV ha) (memV iD) ne) ua (zbc _ uv)
 have avoidK {a:Fin n} (ha:a∈D) {z:Point} (hz:z∈K) :
     z∉ interior (boxSet (Q a)):=by
   by_cases inL:a∈L
   · exact Set.disjoint_left.mp (l.2.1 a inL) hz
   rcases l.1 hz with on | onPerimeter
   · intro inside
     have announced:a= i∨a∈H :=
       (Finset.mem_insert.mp (eq.symm ▸ ha)).imp_right
         (fun hUnion=>(Finset.mem_union.mp hUnion).resolve_left inL)
     rcases announced with rfl | inH
     · have same:=left z on (interior_subset inside)
       exact uv.2 (same ▸ inside)
     · obtain ⟨w,hw,wa⟩:=(Finset.mem_filter.mp (rs inH)).2.1
       exact notBoth ha (fun same=>ri (same ▸ inH)) on hw (interior_subset inside) wa
   · obtain ⟨b,hb,atB⟩:=Set.mem_iUnion₂.mp onPerimeter
     exact avoids_perimeter ha (liD hb) atB
 have avoidJ {a:Fin n} (ha:a∈D) {z:Point} (hz:z∈J) :
     z∉ interior (boxSet (Q a)):=by
   by_cases inH:a∈H
   · exact Set.disjoint_left.mp (r.2.1 a inH) hz
   rcases r.1 hz with on | onPerimeter
   · intro inside
     have announced:a= i∨a∈L :=
       (Finset.mem_insert.mp (eq.symm ▸ ha)).imp_right
         (fun hUnion=>(Finset.mem_union.mp hUnion).resolve_right inH)
     rcases announced with rfl | inL
     · have same:=right z on (interior_subset inside)
       exact vv.2 (same ▸ inside)
     · obtain ⟨w,hw,wa⟩:=(Finset.mem_filter.mp (ls inL)).2.1
       exact notBoth ha (fun same=>li (same ▸ inL)) hw on wa (interior_subset inside)
   · obtain ⟨b,hb,atB⟩:=Set.mem_iUnion₂.mp onPerimeter
     exact avoids_perimeter ha (riD hb) atB
 refine ⟨?_,?_,?_⟩
 · rintro z ((hz | hz) | hz)
   · rcases l.1 hz with on | perimeter
     · exact Or.inl (s on)
     · obtain ⟨b,hb,atB⟩:=Set.mem_iUnion₂.mp perimeter
       exact Or.inr (Set.mem_iUnion₂.mpr ⟨b,liD hb,atB⟩)
   · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,iD,mk hz⟩)
   · rcases r.1 hz with on | perimeter
     · exact Or.inl (t on)
     · obtain ⟨b,hb,atB⟩:=Set.mem_iUnion₂.mp perimeter
       exact Or.inr (Set.mem_iUnion₂.mpr ⟨b,riD hb,atB⟩)
 · intro a ha
   apply Set.disjoint_left.mpr
   rintro z ((hz | hz) | hz)
   · exact avoidK ha hz
   · exact avoids_perimeter ha iD (mk hz)
   · exact avoidJ ha hz
 · intro z hz outside
   rcases cover z hz with inL | inH | inner
   · exact Or.inl (Or.inl (l.2.2 z inL (fun a ha=>outside a (liD ha))))
   · exact Or.inr (r.2.2 z inH (fun a ha=>outside a (riD ha)))
   · exact (outside i iD inner).elim
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Regions
open RX.Shells RX.Detours
private lemma zhD {n:ℕ} {V:Family n} {Q:Fin n→ Box ℝ}
   {j:Fin n} {p q:Point} :
   j∈through V Q p q ↔
     j∈V∧(Set.uIcc p q∩boxSet (Q j)).Nonempty ∧
       p∉ boxSet (Q j)∧q∉ boxSet (Q j):=by
 simp [through]
private lemma zbd {B:Box ℝ} {z w:Point}
   (hz:z∈boxSet B) (hw:w∈boxSet B) :
   Set.uIcc z w⊆ boxSet B:=by
 intro k hk
 rw [Set.uIcc_prod_eq] at hk
 exact ⟨Set.uIcc_subset_Icc hz.1 hw.1 hk.1,Set.uIcc_subset_Icc hz.2 hw.2 hk.2⟩
lemma zho {n:ℕ} {R:Fin n→ Box ℕ} {V D:Family n} {F:Region}
   {Q:Fin n→ Box ℝ} {i:Fin n} {p q u v:Point}
   (h:ShellFamily R V F Q) (sub:D⊆ through V Q p q) (mem:i∈D)
   (a:u∈boxSet (Q i)) (b:v∈boxSet (Q i))
   (sep:∀ z∈Set.uIcc p u,∀ w∈Set.uIcc v q,Set.uIcc u v⊆ Set.uIcc z w)
   (cover:∀ z∈Set.uIcc p q,
     z∈Set.uIcc p u∨z∈Set.uIcc v q ∨
       (z∈Set.uIcc u v∧z∈boxSet (Q i))) :
   ∃ L H:Family n,L⊆ through V Q p u∧H⊆ through V Q v q ∧
     insert i (L∪H)= D∧i∉ L∧i∉ H∧Disjoint L H ∧
     L.card+ H.card+1= D.card:=by
 let L:=D.erase i∩through V Q p u
 let H:=D.erase i∩through V Q v q
 have iV:=(zhD.mp (sub mem)).1
 have separated {j:Fin n} (hj:j∈V) (ne:j≠ i) {z:Point}
     (atI:z∈boxSet (Q i)):z∉ boxSet (Q j) :=
   fun atJ=>Set.disjoint_left.mp (h.separate hj iV ne) atJ atI
 have leftSub:L⊆ through V Q p u:=fun _ hj=>(Finset.mem_inter.mp hj).2
 have rightSub:H⊆ through V Q v q:=fun _ hj=>(Finset.mem_inter.mp hj).2
 have leftOut:i∉ L:=fun hi=>Finset.notMem_erase i D (Finset.mem_inter.mp hi).1
 have rightOut:i∉ H:=fun hi=>Finset.notMem_erase i D (Finset.mem_inter.mp hi).1
 have apart:Disjoint L H:=by
   refine Finset.disjoint_left.mpr fun j lj rj=>?_
   obtain ⟨_,⟨z,hz,atZ⟩,_,uOut⟩:=zhD.mp (leftSub lj)
   obtain ⟨_,⟨w,hw,atW⟩,_,_⟩:=zhD.mp (rightSub rj)
   exact uOut (zbd atZ atW (sep z hz w hw Set.left_mem_uIcc))
 have union:L∪H= D.erase i:=by
   ext j
   constructor
   · intro hj
     rcases Finset.mem_union.mp hj with hl | hr
     · exact (Finset.mem_inter.mp hl).1
     · exact (Finset.mem_inter.mp hr).1
   · intro hj
     obtain ⟨ne,inD⟩:=Finset.mem_erase.mp hj
     obtain ⟨jV,⟨z,hz,atJ⟩,pOut,qOut⟩:=zhD.mp (sub inD)
     rcases cover z hz with left | right | ⟨_,atI⟩
     · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
         ⟨hj,zhD.mpr ⟨jV,⟨z,left,atJ⟩,pOut,separated jV ne a⟩⟩)
     · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
         ⟨hj,zhD.mpr ⟨jV,⟨z,right,atJ⟩,separated jV ne b,qOut⟩⟩)
     · exact (separated jV ne atI atJ).elim
 have recover:insert i (L∪H)= D:=by
   rw [union,Finset.insert_erase mem]
 have out:i∉ L∪H:=fun hi=>(Finset.mem_union.mp hi).elim leftOut rightOut
 refine ⟨L,H,leftSub,rightSub,recover,leftOut,rightOut,apart,?_⟩
 rw [←Finset.card_union_of_disjoint apart,←Finset.card_insert_of_notMem out,recover]
lemma zhp {B:Box ℝ} {p q u v:Point}
   (a:u∈boxSet B) (b:v∈boxSet B)
   (left:∀ z∈Set.uIcc p u,z∈boxSet B→ z= u)
   (right:∀ z∈Set.uIcc v q,z∈boxSet B→ z= v)
   (sep:∀ z∈Set.uIcc p u,∀ w∈Set.uIcc v q,Set.uIcc u v⊆ Set.uIcc z w) :
   ∀ z∈Set.uIcc p u,z∈Set.uIcc v q→ z= u∧z= v:=by
 intro z hz hw
 have uAt:u∈Set.uIcc z z:=sep z hz z hw Set.left_mem_uIcc
 have vAt:v∈Set.uIcc z z:=sep z hz z hw Set.right_mem_uIcc
 have uEq:u= z:=by simpa using uAt
 have vEq:v= z:=by simpa using vAt
 exact ⟨left z hz (uEq ▸ a),right z hw (vEq ▸ b)⟩
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Regions
open RX.Shells RX.Detours
private lemma zfK {B:Box ℝ}:frontier (boxSet B)⊆ boxSet B:=by
 have closed:IsClosed (boxSet B):=isClosed_Icc.prod isClosed_Icc
 exact closed.frontier_subset
private lemma zhB {n:ℕ} {V:Family n} {Q:Fin n→ Box ℝ}
   {j:Fin n} {p q:Point} (hj:j∈through V Q p q) :
   j∈V∧(Set.uIcc p q∩boxSet (Q j)).Nonempty ∧
     p∉ boxSet (Q j)∧q∉ boxSet (Q j):=by
 classical
 exact Finset.mem_filter.mp hj
private lemma zgZ {B:Box ℝ} {z w:Point}
   (hz:z∈boxSet B) (hw:w∈boxSet B) :
   Set.uIcc z w⊆ boxSet B:=by
 intro k hk
 rw [Set.uIcc_prod_eq] at hk
 exact ⟨Set.uIcc_subset_Icc hz.1 hw.1 hk.1,Set.uIcc_subset_Icc hz.2 hw.2 hk.2⟩
private lemma zfG {n:ℕ} {A:Family n} {Q:Fin n→ Box ℝ}
   {K:Region} {p q z:Point} (h:protects A Q p q K) (hz:z∈K) :
   z∈Set.uIcc p q∨∃ j∈A,z∈boxSet (Q j):=by
 rcases h.1 hz with onLink | onRim
 · exact Or.inl onLink
 · obtain ⟨j,hj⟩:=Set.mem_iUnion.mp onRim
   obtain ⟨mem,hzj⟩:=Set.mem_iUnion.mp hj
   exact Or.inr ⟨j,mem,zfK hzj⟩
lemma zfS {n:ℕ} {R:Fin n→ Box ℕ} {V D L H:Family n}
   {F K J M:Region} {Q:Fin n→ Box ℝ} {i:Fin n} {p q u v:Point} {a b:ℕ}
   (h:ShellFamily R V F Q) (sub:D⊆ through V Q p q)
   (li:i∉ L) (ri:i∉ H) (eq:insert i (L∪H)= D)
   (ls:L⊆ through V Q p u) (rs:H⊆ through V Q v q)
   (uv:u∈boxSet (Q i)) (vv:v∈boxSet (Q i))
   (left:∀ z∈Set.uIcc p u,z∈boxSet (Q i)→ z= u)
   (right:∀ z∈Set.uIcc v q,z∈boxSet (Q i)→ z= v)
   (sep:∀ z∈Set.uIcc p u,∀ w∈Set.uIcc v q,Set.uIcc u v⊆ Set.uIcc z w)
   (mk:M⊆ frontier (boxSet (Q i)))
   (l:protects L Q p u K) (r:protects H Q v q J)
   (aK:arc p u a K) (aJ:arc v q b J) (aM:arc u v 4 M) :
   arc p q (a+4+b) (K∪M∪J):=by
 have iV:i∈V:=(zhB (sub (eq ▸ Finset.mem_insert_self i (L∪H)))).1
 have leftCross {j:Fin n} (hj:j∈L) {w:Point} (hw:w∈Set.uIcc v q) :
     w∉ boxSet (Q j):=by
   intro atW
   obtain ⟨_,⟨z,hz,atZ⟩,_,uOut⟩:=zhB (ls hj)
   exact uOut (zgZ atZ atW (sep z hz w hw Set.left_mem_uIcc))
 have rightCross {j:Fin n} (hj:j∈H) {z:Point} (hz:z∈Set.uIcc p u) :
     z∉ boxSet (Q j):=by
   intro atZ
   obtain ⟨_,⟨w,hw,atW⟩,vOut,_⟩:=zhB (rs hj)
   exact vOut (zgZ atZ atW (sep z hz w hw Set.right_mem_uIcc))
 have leftJoin:∀ z∈K,z∈M→ z= u:=by
   intro z hz hm
   have atI:=zfK (mk hm)
   rcases zfG l hz with onLink | ⟨j,hj,atJ⟩
   · exact left z onLink atI
   · have ne:j≠ i:=fun e=>li (e ▸ hj)
     exact (Set.disjoint_left.mp
       (h.separate (zhB (ls hj)).1 iV ne) atJ atI).elim
 have rightJoin:∀ z∈M,z∈J→ z= v:=by
   intro z hm hz
   have atI:=zfK (mk hm)
   rcases zfG r hz with onLink | ⟨j,hj,atJ⟩
   · exact right z onLink atI
   · have ne:j≠ i:=fun e=>ri (e ▸ hj)
     exact (Set.disjoint_left.mp
       (h.separate (zhB (rs hj)).1 iV ne) atJ atI).elim
 have endJoin:∀ z∈K,z∈J→ z= v:=by
   intro z hz hw
   rcases zfG l hz with onLeft | ⟨j,hj,atJ⟩
   · rcases zfG r hw with onRight | ⟨k,hk,atK⟩
     · exact (zhp uv vv left right sep z onLeft onRight).2
     · exact (rightCross hk onLeft atK).elim
   · rcases zfG r hw with onRight | ⟨k,hk,atK⟩
     · exact (leftCross hj onRight atJ).elim
     · obtain ⟨kV,⟨w,onRight,atW⟩,_⟩:=zhB (rs hk)
       have ne:j≠ k:=fun same=>leftCross hj onRight (same.symm ▸ atW)
       exact (Set.disjoint_left.mp
         (h.separate (zhB (ls hj)).1 kV ne) atJ atK).elim
 apply zap (zap aK aM leftJoin) aJ
 intro z hz hr
 exact hz.elim (fun hl=>endJoin z hl hr) (fun hm=>rightJoin z hm hr)
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Regions RX.LinkChains
private def linePoint (d:Bool) (k t:ℝ):Point:=if d then (k,t) else (t,k)
private def acrossAxis (B:Box ℝ) (d:Bool):=if d then B.x else B.y
private def alongAxis_ProtectedSplit (B:Box ℝ) (d:Bool):=if d then B.y else B.x
private lemma zeI (d:Bool) (k:ℝ):Function.Injective (linePoint d k):=by
 cases d
 · exact fun _ _ h=>congrArg Prod.fst h
 · exact fun _ _ h=>congrArg Prod.snd h
private lemma zeJ (d:Bool) (k a b:ℝ) (z:Point) :
   z∈Set.uIcc (linePoint d k a) (linePoint d k b) ↔
     ∃ t∈Set.uIcc a b,z= linePoint d k t:=by
 rw [Set.uIcc_prod_eq]
 cases d
 · change (z.1∈Set.uIcc a b∧z.2∈Set.uIcc k k)↔_
   simp only [Set.uIcc_self,Set.mem_singleton_iff]
   exact ⟨fun hz=>⟨z.1,hz.1,Prod.ext rfl hz.2⟩,
     fun ⟨t,ht,eq⟩=>by rw [eq]; exact ⟨ht,rfl⟩⟩
 · change (z.1∈Set.uIcc k k∧z.2∈Set.uIcc a b)↔_
   simp only [Set.uIcc_self,Set.mem_singleton_iff]
   exact ⟨fun hz=>⟨z.2,hz.2,Prod.ext hz.1 rfl⟩,
     fun ⟨t,ht,eq⟩=>by rw [eq]; exact ⟨rfl,ht⟩⟩
private lemma zeE {d:Bool} {k a b t:ℝ} :
   linePoint d k t∈Set.uIcc (linePoint d k a) (linePoint d k b)↔t∈Set.uIcc a b:=by
 rw [zeJ]
 exact ⟨fun ⟨s,hs,eq⟩=>(zeI d k eq).symm ▸ hs,
   fun ht=>⟨t,ht,rfl⟩⟩
private lemma zeK (B:Box ℝ) (d:Bool) (k t:ℝ) :
   linePoint d k t∈boxSet B ↔
     k∈Set.Icc (acrossAxis B d).lo (acrossAxis B d).hi ∧
     t∈Set.Icc (alongAxis_ProtectedSplit B d).lo (alongAxis_ProtectedSplit B d).hi:=by
 cases d
 · exact and_comm
 · rfl
private lemma zeH (B:Box ℝ) (d:Bool) (k t:ℝ) :
   linePoint d k t∈interior (boxSet B) ↔
     k∈Set.Ioo (acrossAxis B d).lo (acrossAxis B d).hi ∧
     t∈Set.Ioo (alongAxis_ProtectedSplit B d).lo (alongAxis_ProtectedSplit B d).hi:=by
 rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
 cases d
 · exact and_comm
 · rfl
private def interval_split_data (l r p q u v:ℝ):Prop :=
 u∈Set.Icc l r∧v∈Set.Icc l r∧(u= l∨u= r)∧(v= l∨v= r) ∧
 Set.uIcc p u⊆ Set.uIcc p q∧Set.uIcc v q⊆ Set.uIcc p q ∧
 (∀ z∈Set.uIcc p u,z∈Set.Icc l r→ z= u) ∧
 (∀ z∈Set.uIcc v q,z∈Set.Icc l r→ z= v) ∧
 (∀ z∈Set.uIcc p u,∀ w∈Set.uIcc v q,Set.uIcc u v⊆ Set.uIcc z w) ∧
 ∀ z∈Set.uIcc p q,z∈Set.uIcc p u∨z∈Set.uIcc v q ∨
   (z∈Set.uIcc u v∧z∈Set.Icc l r)
private lemma zfu {l r p q:ℝ} (pq:p≤ q)
   (meet:(Set.uIcc p q∩Set.Icc l r).Nonempty)
   (pOut:p∉ Set.Icc l r) (qOut:q∉ Set.Icc l r) :
   interval_split_data l r p q l r:=by
 obtain ⟨t,onLink,inBox⟩:=meet
 rw [Set.uIcc_of_le pq] at onLink
 have lr:l≤ r:=inBox.1.trans inBox.2
 have pl:p< l:=lt_of_not_ge fun le=>pOut ⟨le,onLink.1.trans inBox.2⟩
 have rq:r< q:=lt_of_not_ge fun le=>qOut ⟨inBox.1.trans onLink.2,le⟩
 unfold interval_split_data
 simp only [Set.uIcc_of_le pq,Set.uIcc_of_le pl.le,Set.uIcc_of_le rq.le,Set.uIcc_of_le lr,
   true_or,or_true,true_and]
 refine ⟨⟨le_rfl,lr⟩,⟨lr,le_rfl⟩,
   Set.Icc_subset_Icc le_rfl (lr.trans rq.le),Set.Icc_subset_Icc (pl.le.trans lr) le_rfl,
   ?_,?_,?_,?_⟩
 · exact fun z hz hzBox=>le_antisymm hz.2 hzBox.1
 · exact fun z hz hzBox=>le_antisymm hzBox.2 hz.1
 · intro z hz w hw
   rw [Set.uIcc_of_le (hz.2.trans (lr.trans hw.1))]
   exact Set.Icc_subset_Icc hz.2 hw.1
 · intro z hz
   by_cases left:z≤ l
   · exact Or.inl ⟨hz.1,left⟩
   · by_cases right:r≤ z
     · exact Or.inr (Or.inl ⟨right,hz.2⟩)
     · exact Or.inr (Or.inr ⟨⟨le_of_not_ge left,le_of_not_ge right⟩,
         ⟨le_of_not_ge left,le_of_not_ge right⟩⟩)
private lemma zgL {l r p q:ℝ} (meet:(Set.uIcc p q∩Set.Icc l r).Nonempty)
   (pOut:p∉ Set.Icc l r) (qOut:q∉ Set.Icc l r) :
   ∃ u v,interval_split_data l r p q u v:=by
 rcases le_total p q with fwd | rev
 · exact ⟨l,r,zfu fwd meet pOut qOut⟩
 · have meet':(Set.uIcc q p∩Set.Icc l r).Nonempty:=by rwa [Set.uIcc_comm]
   obtain ⟨lBox,rBox,lSide,rSide,first,second,firstHit,secondHit,middle,covers⟩ :=
     zfu rev meet' qOut pOut
   refine ⟨r,l,rBox,lBox,rSide,lSide,?_,?_,?_,?_,?_,?_⟩
   · simpa only [Set.uIcc_comm p r,Set.uIcc_comm p q] using second
   · simpa only [Set.uIcc_comm l q,Set.uIcc_comm p q] using first
   · intro z hz
     exact secondHit z (Set.uIcc_comm p r ▸ hz)
   · intro z hz
     exact firstHit z (Set.uIcc_comm l q ▸ hz)
   · intro z hz w hw
     rw [Set.uIcc_comm r l,Set.uIcc_comm z w]
     exact middle w (Set.uIcc_comm l q ▸ hw) z (Set.uIcc_comm p r ▸ hz)
   · intro z hz
     rcases covers z (Set.uIcc_comm p q ▸ hz) with before | after | ⟨within,contained⟩
     · exact Or.inr (Or.inl (Set.uIcc_comm q l ▸ before))
     · exact Or.inl (Set.uIcc_comm r p ▸ after)
     · exact Or.inr (Or.inr ⟨Set.uIcc_comm l r ▸ within,contained⟩)
private lemma zeF {B:Box ℝ} {d:Bool} {k t:ℝ}
   (fixed:k∈Set.Icc (acrossAxis B d).lo (acrossAxis B d).hi)
   (vary:t∈Set.Icc (alongAxis_ProtectedSplit B d).lo (alongAxis_ProtectedSplit B d).hi)
   (side:t=(alongAxis_ProtectedSplit B d).lo∨t=(alongAxis_ProtectedSplit B d).hi) :
   linePoint d k t∈frontier (boxSet B):=by
 refine ⟨subset_closure ((zeK B d k t).mpr ⟨fixed,vary⟩),?_⟩
 intro inside
 have openAlong:=((zeH B d k t).mp inside).2
 rcases side with low | high
 · exact openAlong.1.ne low.symm
 · exact openAlong.2.ne high
private lemma zf0 {B:Box ℝ} (d:Bool) (k p q:ℝ)
   (meet:(Set.uIcc (linePoint d k p) (linePoint d k q)∩boxSet B).Nonempty)
   (a:linePoint d k p∉ boxSet B) (b:linePoint d k q∉ boxSet B) :
   ∃ u∈frontier (boxSet B),∃ v∈frontier (boxSet B),
     aligned (linePoint d k p) u∧aligned v (linePoint d k q) ∧
     Set.uIcc (linePoint d k p) u⊆ Set.uIcc (linePoint d k p) (linePoint d k q) ∧
     Set.uIcc v (linePoint d k q)⊆ Set.uIcc (linePoint d k p) (linePoint d k q) ∧
     (∀ z∈Set.uIcc (linePoint d k p) u,z∈boxSet B→ z= u) ∧
     (∀ z∈Set.uIcc v (linePoint d k q),z∈boxSet B→ z= v) ∧
     (∀ z∈Set.uIcc (linePoint d k p) u,∀ w∈Set.uIcc v (linePoint d k q),
       Set.uIcc u v⊆ Set.uIcc z w) ∧
     ∀ z∈Set.uIcc (linePoint d k p) (linePoint d k q),
       z∈Set.uIcc (linePoint d k p) u∨z∈Set.uIcc v (linePoint d k q) ∨
         (z∈Set.uIcc u v∧z∈boxSet B):=by
 obtain ⟨z,hz,shell⟩:=meet
 obtain ⟨t,onLine,rfl⟩:=(zeJ d k p q z).mp hz
 obtain ⟨fixed,along⟩:=(zeK B d k t).mp shell
 have outsideP:p∉ Set.Icc (alongAxis_ProtectedSplit B d).lo (alongAxis_ProtectedSplit B d).hi :=
   fun hp=>a ((zeK B d k p).mpr ⟨fixed,hp⟩)
 have outsideQ:q∉ Set.Icc (alongAxis_ProtectedSplit B d).lo (alongAxis_ProtectedSplit B d).hi :=
   fun hq=>b ((zeK B d k q).mpr ⟨fixed,hq⟩)
 obtain ⟨u,v,uBox,vBox,uSide,vSide,pre,post,first,last,span,parts⟩ :=
   zgL ⟨t,onLine,along⟩ outsideP outsideQ
 have lined (x y:ℝ):aligned (linePoint d k x) (linePoint d k y):=by
   cases d
   · exact Or.inr rfl
   · exact Or.inl rfl
 refine ⟨linePoint d k u,zeF fixed uBox uSide,linePoint d k v,
   zeF fixed vBox vSide,lined p u,lined v q,?_,?_,?_,?_,?_,?_⟩
 · intro z hz
   obtain ⟨x,hx,rfl⟩:=(zeJ d k p u z).mp hz
   exact zeE.mpr (pre hx)
 · intro z hz
   obtain ⟨x,hx,rfl⟩:=(zeJ d k v q z).mp hz
   exact zeE.mpr (post hx)
 · intro z hz inside
   obtain ⟨x,hx,rfl⟩:=(zeJ d k p u z).mp hz
   exact congrArg (linePoint d k) (first x hx ((zeK B d k x).mp inside).2)
 · intro z hz inside
   obtain ⟨x,hx,rfl⟩:=(zeJ d k v q z).mp hz
   exact congrArg (linePoint d k) (last x hx ((zeK B d k x).mp inside).2)
 · intro z hz w hw s hs
   obtain ⟨x,hx,rfl⟩:=(zeJ d k p u z).mp hz
   obtain ⟨y,hy,rfl⟩:=(zeJ d k v q w).mp hw
   obtain ⟨s',hs',rfl⟩:=(zeJ d k u v s).mp hs
   exact zeE.mpr (span x hx y hy hs')
 · intro z hz
   obtain ⟨x,hx,rfl⟩:=(zeJ d k p q z).mp hz
   rcases parts x hx with before | after | ⟨between,inside⟩
   · exact Or.inl (zeE.mpr before)
   · exact Or.inr (Or.inl (zeE.mpr after))
   · exact Or.inr (Or.inr ⟨zeE.mpr between,(zeK B d k x).mpr ⟨fixed,inside⟩⟩)
lemma zfZ {B:Box ℝ} {p q:Point} (axis:aligned p q)
   (meet:(Set.uIcc p q∩boxSet B).Nonempty) (a:p∉ boxSet B) (b:q∉ boxSet B) :
   ∃ u∈frontier (boxSet B),∃ v∈frontier (boxSet B),aligned p u∧aligned v q ∧
     Set.uIcc p u⊆ Set.uIcc p q∧Set.uIcc v q⊆ Set.uIcc p q ∧
     (∀ z∈Set.uIcc p u,z∈boxSet B→ z= u) ∧
     (∀ z∈Set.uIcc v q,z∈boxSet B→ z= v) ∧
     (∀ z∈Set.uIcc p u,∀ w∈Set.uIcc v q,Set.uIcc u v⊆ Set.uIcc z w) ∧
     (∀ z∈Set.uIcc p q,z∈Set.uIcc p u∨z∈Set.uIcc v q ∨
       (z∈Set.uIcc u v∧z∈boxSet B)):=by
 obtain ⟨p₁,p₂⟩:=p
 obtain ⟨q₁,q₂⟩:=q
 rcases axis with same | same
 · change p₁= q₁ at same
   subst q₁
   exact zf0 true p₁ p₂ q₂ meet a b
 · change p₂= q₂ at same
   subst q₂
   exact zf0 false p₂ p₁ q₁ meet a b
private lemma zek {l r x u v:ℝ} (xEnd:x= l∨x= r)
   (hu:u∈Set.Icc l r) (hv:v∈Set.Icc l r) (hx:x∈Set.uIcc u v) :
   x= u∨x= v:=by
 rcases le_total u v with le | le
 · rw [Set.uIcc_of_le le] at hx
   rcases xEnd with rfl | rfl
   · exact Or.inl (le_antisymm hu.1 hx.1)
   · exact Or.inr (le_antisymm hx.2 hv.2)
 · rw [Set.uIcc_comm,Set.uIcc_of_le le] at hx
   rcases xEnd with rfl | rfl
   · exact Or.inr (le_antisymm hv.1 hx.1)
   · exact Or.inl (le_antisymm hx.2 hu.2)
private lemma zfY {B:Box ℝ} (d:Bool) (k p q:ℝ)
   (meet:(Set.uIcc (linePoint d k p) (linePoint d k q)∩interior (boxSet B)).Nonempty)
   {z:Point} (onLine:z∈Set.uIcc (linePoint d k p) (linePoint d k q))
   (shell:z∈boxSet B) (outside:z∉ interior (boxSet B)) :
   ∀ u∈Set.uIcc (linePoint d k p) (linePoint d k q)∩boxSet B,
     ∀ v∈Set.uIcc (linePoint d k p) (linePoint d k q)∩boxSet B,
       z∈Set.uIcc u v→ z= u∨z= v:=by
 obtain ⟨t,tLink,tInside⟩:=meet
 obtain ⟨s,_,rfl⟩:=(zeJ d k p q t).mp tLink
 have fixed:=((zeH B d k s).mp tInside).1
 obtain ⟨x,_,rfl⟩:=(zeJ d k p q z).mp onLine
 have inBox:=((zeK B d k x).mp shell).2
 have extreme:x=(alongAxis_ProtectedSplit B d).lo∨x=(alongAxis_ProtectedSplit B d).hi:=by
   by_contra! strict
   exact outside ((zeH B d k x).mpr ⟨fixed,
     lt_of_le_of_ne inBox.1 strict.1.symm,lt_of_le_of_ne inBox.2 strict.2⟩)
 intro u hu v hv between
 obtain ⟨a,_,rfl⟩:=(zeJ d k p q u).mp hu.1
 obtain ⟨b,_,rfl⟩:=(zeJ d k p q v).mp hv.1
 exact (zek extreme ((zeK B d k a).mp hu.2).2
   ((zeK B d k b).mp hv.2).2 (zeE.mp between)).imp
   (congrArg (linePoint d k)) (congrArg (linePoint d k))
lemma zfX {B:Box ℝ} {p q:Point} (axis:aligned p q)
   (meet:(Set.uIcc p q∩interior (boxSet B)).Nonempty) {z:Point}
   (onLine:z∈Set.uIcc p q) (shell:z∈boxSet B) (outside:z∉ interior (boxSet B)) :
   ∀ u∈Set.uIcc p q∩boxSet B,∀ v∈Set.uIcc p q∩boxSet B,
     z∈Set.uIcc u v→ z= u∨z= v:=by
 obtain ⟨p₁,p₂⟩:=p
 obtain ⟨q₁,q₂⟩:=q
 rcases axis with same | same
 · change p₁= q₁ at same
   subst q₁
   exact zfY true p₁ p₂ q₂ meet onLine shell outside
 · change p₂= q₂ at same
   subst q₂
   exact zfY false p₂ p₁ q₁ meet onLine shell outside
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
open RX.GridIndex RX.IndexTree RX.GridNetwork
open RX.Spines RX.SegmentTrees RX.Shells RX.Winding
open RX.DiskCuts RX.LinkChains RX.Guides
variable {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n} {F P:Region}
 {Q:Fin n→ Box ℝ} {S:Fin n→ Segment} {T:Family n} {k:ℕ}
open RX.Shortcuts RX.Detours
variable {A:Family n} {l m:ℕ} {x y:ℕ→ Point} {p q:Point} {Z:Region}
lemma zfT (h:ShellFamily R V F Q) {D:Family n}
   (axis:aligned p q) (sub:D⊆ through V Q p q) :
   ∃ K,arc p q (1+5*D.card) K∧protects D Q p q K:=by
 suffices go:∀ d:ℕ,∀ {D:Family n} {p q:Point},D.card= d→ aligned p q →
     D⊆ through V Q p q→∃ K,arc p q (1+5*D.card) K∧protects D Q p q K from
   go _ rfl axis sub
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
   intro D p q count line incl
   by_cases some:∃ i∈D,(Set.uIcc p q∩interior (boxSet (Q i))).Nonempty
   · obtain ⟨i,mem,hit⟩:=some
     obtain ⟨_,meet,a,b⟩:=Finset.mem_filter.mp (incl mem)
     obtain ⟨u,hu,v,hv,ax,bx,s,t,left,right,sep,cover⟩:=zfZ line meet a b
     have closed:IsClosed (boxSet (Q i)):=isClosed_Icc.prod isClosed_Icc
     have ui:u∈boxSet (Q i):=closed.closure_eq ▸ hu.1
     have vi:v∈boxSet (Q i):=closed.closure_eq ▸ hv.1
     obtain ⟨L,H,ls,rs,eq,li,ri,_,sum⟩:=zho h incl mem ui vi sep cover
     obtain ⟨K,ak,lk⟩:=ih L.card (by omega) rfl ax ls
     obtain ⟨J,aj,rj⟩:=ih H.card (by omega) rfl bx rs
     obtain ⟨M,mk,am⟩:=zat (h.size i) hu hv
     have arcAll:=zfS h incl li ri eq ls rs ui vi left right sep mk lk rj ak aj am
     refine ⟨_,zaq arcAll (by omega),zfU h incl li ri eq ls rs hu hv s t
       left right sep ?_ mk lk rj⟩
     intro z hz
     rcases cover z hz with a' | b' | ⟨mid,inside⟩
     · exact Or.inl a'
     · exact Or.inr (Or.inl b')
     by_cases yes:z∈interior (boxSet (Q i))
     · exact Or.inr (Or.inr yes)
     rcases zfX line hit hz inside yes u ⟨s Set.right_mem_uIcc,ui⟩
         v ⟨t Set.left_mem_uIcc,vi⟩ mid with rfl | rfl
     · exact Or.inl Set.right_mem_uIcc
     · exact Or.inr (Or.inl Set.left_mem_uIcc)
   · exact ⟨_,zaq (zax line) (by omega),Set.subset_union_left,
       fun i hi=>Set.disjoint_left.mpr (fun z hz inside=>some ⟨i,hi,z,hz,inside⟩),
       fun _ hz _=>hz⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.Spines RX.Extensions RX.Shells RX.PreparedShells
open scoped Classical
private def alongAxis_ClosedPassage (s:Segment) (Q:Box ℝ):AxisInterval ℝ :=
 if s.vertical then Q.y else Q.x
private def crossAxis (s:Segment) (Q:Box ℝ):AxisInterval ℝ :=
 if s.vertical then Q.x else Q.y
private lemma zaj {s:Segment} {Q:Box ℝ} {x:ℝ} :
   along s x∈boxSet Q ↔
     x∈Set.Icc (alongAxis_ClosedPassage s Q).lo (alongAxis_ClosedPassage s Q).hi ∧
       s.level∈Set.Icc (crossAxis s Q).lo (crossAxis s Q).hi:=by
 cases hv:s.vertical <;> simp [along,boxSet,alongAxis_ClosedPassage,crossAxis,hv] <;> tauto
private lemma zbG {s:Segment} {Q:Box ℝ}
   (ends:along s s.lo∉ boxSet Q∧along s s.hi∉ boxSet Q)
   (meet:(points s∩boxSet Q).Nonempty) :
   s.lo<(alongAxis_ClosedPassage s Q).lo∧(alongAxis_ClosedPassage s Q).hi< s.hi:=by
 obtain ⟨p,hp,hQ⟩:=meet
 obtain ⟨x,hx,rfl⟩:=zfn hp
 obtain ⟨alongMem,crossMem⟩:=zaj.mp hQ
 constructor
 · by_contra! before
   exact ends.1 (zaj.mpr ⟨⟨before,hx.1.trans alongMem.2⟩,crossMem⟩)
 · by_contra! after
   exact ends.2 (zaj.mpr ⟨⟨alongMem.1.trans hx.2,after⟩,crossMem⟩)
lemma zbH {s:Segment} {Q:Box ℝ}
   (ends:along s s.lo∉ boxSet Q∧along s s.hi∉ boxSet Q)
   (meet:(points s∩boxSet Q).Nonempty) :
   if s.vertical then s.lo< Q.y.lo∧Q.y.hi< s.hi
   else s.lo< Q.x.lo∧Q.x.hi< s.hi:=by
 have spans:=zbG ends meet
 cases hv:s.vertical <;> simpa [hv,alongAxis_ClosedPassage] using spans
lemma zfF {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n} {F:Region}
   {Q:Fin n→ Box ℝ} (h:ShellFamily R V F Q) (b:Fin n→ Bool) (T:Family n)
   (s:Segment) (ends:∀ i∈V,along s s.lo∉ boxSet (Q i)∧along s s.hi∉ boxSet (Q i))
   (hits:(T.filter fun i=>(points s∩points (central (Q i) (h.size i) (b i))).Nonempty).card≤1) :
   Passage h b T (V.filter fun i=>(points s∩boxSet (Q i)).Nonempty) s:=by
 refine ⟨Finset.filter_subset _ _,fun i hi=>?_,?_,hits⟩
 · exact ⟨fun hit=>(Finset.mem_filter.mp hit).2,fun hit=>Finset.mem_filter.mpr ⟨hi,hit⟩⟩
 · intro i hi
   obtain ⟨mem,meet⟩:=Finset.mem_filter.mp hi
   have spans:=zbH (ends i mem) meet
   cases hv:s.vertical
   · simp only [hv,if_false,Bool.false_eq_true] at spans ⊢
     exact ⟨spans.1.le,spans.2.le⟩
   · simp only [hv,if_true] at spans ⊢
     exact ⟨spans.1.le,spans.2.le⟩
lemma zhQ {ι:Type} (V:Finset ι) (I:ι→ Set ℝ)
   (compact:∀ i∈V,IsCompact (I i)) (ord:∀ i∈V,(I i).OrdConnected)
   (apart:(V:Set ι).PairwiseDisjoint I) {l r:ℝ} (lr:l< r)
   (different:∀ i∈V,l∈I i→ r∉ I i) :
   ∃ a:ℝ,l≤ a∧a< r∧(∀ i∈V,a∉ I i) ∧
     ∀ i∈V,(l∈I i→ Disjoint (Set.Icc a r) (I i)) ∧
       (l∉ I i→ Set.Icc a r∩I i= Set.Icc l r∩I i):=by
 classical
 by_cases starts:∃ i∈V,l∈I i
 · obtain ⟨i,hi,inLeft⟩:=starts
   obtain ⟨q,inK,last⟩:=(compact i hi).exists_isGreatest ⟨l,inLeft⟩
   have qWithin:q< r:=by
     by_contra! late
     exact different i hi inLeft ((ord i hi).out inLeft inK ⟨lr.le,late⟩)
   let other:Set ℝ:=⋃ j∈V.erase i,I j
   have closed:IsClosed other:=(V.erase i).finite_toSet.isClosed_biUnion
     fun j hj=>(compact j (Finset.mem_erase.mp hj).2).isClosed
   have qFree:q∈otherᶜ:=by
     intro occurs
     obtain ⟨j,hj,inJ⟩:=Set.mem_iUnion₂.mp occurs
     obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hj
     exact Set.disjoint_left.mp (apart mem hi ne) inJ inK
   obtain ⟨u,v,hq,gap⟩:=mem_nhds_iff_exists_Ioo_subset.mp (closed.isOpen_compl.mem_nhds qFree)
   obtain ⟨a,qa,reach⟩:=exists_between (lt_min qWithin hq.2)
   have ar:a< r:=reach.trans_le (min_le_left _ _)
   have av:a< v:=reach.trans_le (min_le_right _ _)
   have excluded {x:ℝ} (after:q< x) (before:x≤ a) {j:ι}
       (hj:j∈V) (ne:j≠ i):x∉ I j:=by
     intro hx
     exact gap ⟨hq.1.trans after,before.trans_lt av⟩
       (Set.mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨ne,hj⟩,hx⟩)
   refine ⟨a,(last inLeft).trans qa.le,ar,?_,?_⟩
   · intro j hj
     by_cases eq:j= i
     · subst j
       exact fun h=>qa.not_ge (last h)
     · exact excluded qa le_rfl hj eq
   · intro j hj
     constructor
     · intro start
       have same:j= i:=by
         by_contra different
         exact Set.disjoint_left.mp (apart hj hi different) start inLeft
       subst j
       exact Set.disjoint_left.mpr (fun _ hx hI=>qa.not_ge (hx.1.trans (last hI)))
     · intro notLeft
       have ne:j≠ i:=fun eq=>notLeft (eq.symm ▸ inLeft)
       refine Set.Subset.antisymm (fun x hx=>⟨⟨(last inLeft).trans (qa.le.trans hx.1.1),hx.1.2⟩,hx.2⟩) ?_
       intro x hx
       have qx:q< x:=by
         by_contra! small
         exact Set.disjoint_left.mp (apart hj hi ne) hx.2
           ((ord i hi).out inLeft inK ⟨hx.1.1,small⟩)
       have lower:a≤ x:=by
         by_contra! tooShort
         exact excluded qx tooShort.le hj ne hx.2
       exact ⟨⟨lower,hx.1.2⟩,hx.2⟩
 · refine ⟨l,le_rfl,lr,fun i hi hit=>starts ⟨i,hi,hit⟩,?_⟩
   exact fun i hi=>⟨fun hit=>(starts ⟨i,hi,hit⟩).elim,fun _=>rfl⟩
lemma zhP {ι:Type} (V:Finset ι) (I:ι→ Set ℝ)
   (compact:∀ i∈V,IsCompact (I i)) (ord:∀ i∈V,(I i).OrdConnected)
   (apart:(V:Set ι).PairwiseDisjoint I) {l r:ℝ} (lr:l< r)
   (different:∀ i∈V,l∈I i→ r∉ I i) :
   ∃ a b:ℝ,l≤ a∧a< b∧b≤ r∧(∀ i∈V,a∉ I i∧b∉ I i) ∧
     ∀ i∈V,((l∈I i∨r∈I i)→ Disjoint (Set.Icc a b) (I i)) ∧
       (l∉ I i→ r∉ I i→ Set.Icc a b∩I i= Set.Icc l r∩I i):=by
 obtain ⟨a,la,ar,aClear,aData⟩:=zhQ V I compact ord apart lr different
 let N (i:ι):=(fun x:ℝ=>-x) '' I i
 have reflection {i:ι} {x:ℝ}:x∈N i↔ -x∈I i:=by
   constructor
   · rintro ⟨y,hy,rfl⟩
     simpa using hy
   · exact fun h=>⟨-x,h,neg_neg _⟩
 have compactN:∀ i∈V,IsCompact (N i):=fun i hi=>(compact i hi).image continuous_neg
 have ordN:∀ i∈V,(N i).OrdConnected:=by
   intro i hi
   constructor
   intro u hu v hv x hx
   exact reflection.mpr ((ord i hi).out (reflection.mp hv) (reflection.mp hu)
     ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩)
 have apartN:(V:Set ι).PairwiseDisjoint N:=by
   intro i hi j hj diff
   exact Set.disjoint_left.mpr (fun _ hx hy =>
     Set.disjoint_left.mp (apart hi hj diff) (reflection.mp hx) (reflection.mp hy))
 have endN:∀ i∈V,-r∈N i→ -a∉ N i:=by
   intro i hi _ out
   exact aClear i hi (by simpa using reflection.mp out)
 obtain ⟨q,rq,qa,qClear,qData⟩ :=
   zhQ V N compactN ordN apartN (neg_lt_neg ar) endN
 have ab:a< -q:=by linarith
 have br: -q≤ r:=by linarith
 refine ⟨a,-q,la,ab,br,fun i hi=>⟨aClear i hi,?_⟩,?_⟩
 · intro hit
   exact qClear i hi (reflection.mpr hit)
 intro i hi
 constructor
 · intro endpoint
   apply Set.disjoint_left.mpr
   intro x hx mem
   rcases endpoint with starts | stops
   · exact Set.disjoint_left.mp ((aData i hi).1 starts) ⟨hx.1,hx.2.trans br⟩ mem
   · have outside: -r∈N i:=reflection.mpr (by simpa using stops)
     exact Set.disjoint_left.mp ((qData i hi).1 outside)
       ⟨by linarith [hx.2],neg_le_neg hx.1⟩ (reflection.mpr (by simpa using mem))
 · intro noL noR
   refine Set.Subset.antisymm (fun x hx=>⟨⟨la.trans hx.1.1,hx.1.2.trans br⟩,hx.2⟩) ?_
   intro x hx
   have afterLeft:x∈Set.Icc a r∩I i:=((aData i hi).2 noL).symm ▸ hx
   have reflected: -x∈Set.Icc (-r) (-a)∩N i :=
     ⟨⟨neg_le_neg afterLeft.1.2,neg_le_neg afterLeft.1.1⟩,reflection.mpr (by simpa using hx.2)⟩
   have noR': -r∉ N i:=fun hit=>noR (by simpa using reflection.mp hit)
   have near: -x∈Set.Icc q (-a)∩N i:=((qData i hi).2 noR').symm ▸ reflected
   exact ⟨⟨afterLeft.1.1,by linarith [near.1.1]⟩,hx.2⟩
private lemma zbe {s:Segment} {Q:Box ℝ} :
   IsCompact ((along s) ⁻¹' boxSet Q)∧((along s) ⁻¹' boxSet Q).OrdConnected:=by
 by_cases level:s.level∈Set.Icc (crossAxis s Q).lo (crossAxis s Q).hi
 · have eq:(along s) ⁻¹' boxSet Q= Set.Icc (alongAxis_ClosedPassage s Q).lo (alongAxis_ClosedPassage s Q).hi:=by
     ext x
     exact ⟨fun hx=>(zaj.mp hx).1,fun hx=>zaj.mpr ⟨hx,level⟩⟩
   rw [eq]
   exact ⟨isCompact_Icc,inferInstance⟩
 · have empty:(along s) ⁻¹' boxSet Q=∅ :=
     Set.eq_empty_iff_forall_notMem.mpr (fun _ hx=>level (zaj.mp hx).2)
   rw [empty]
   exact ⟨isCompact_empty,inferInstance⟩
lemma zhS {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n} {F:Region}
   {Q:Fin n→ Box ℝ} (h:ShellFamily R V F Q) (s:Segment)
   (different:∀ i∈V,along s s.lo∈boxSet (Q i)→ along s s.hi∉ boxSet (Q i)) :
   ∃ t:Segment,t.vertical= s.vertical∧t.level= s.level∧points t⊆ points s ∧
     (∀ i∈V,along t t.lo∉ boxSet (Q i)∧along t t.hi∉ boxSet (Q i)) ∧
     ∀ i∈V,((along s s.lo∈boxSet (Q i)∨along s s.hi∈boxSet (Q i)) →
       Disjoint (points t) (boxSet (Q i))) ∧
       (along s s.lo∉ boxSet (Q i)→ along s s.hi∉ boxSet (Q i) →
         points t∩boxSet (Q i)= points s∩boxSet (Q i)):=by
 let I (i:Fin n):=(along s) ⁻¹' boxSet (Q i)
 have apart:(V:Set (Fin n)).PairwiseDisjoint I:=by
   intro i hi j hj ne
   exact Set.disjoint_left.mpr (fun _ hx hy=>Set.disjoint_left.mp (h.separate hi hj ne) hx hy)
 obtain ⟨a,b,la,ab,br,clear,test⟩:=zhP V I
   (fun _ _=>zbe.1) (fun _ _=>zbe.2) apart s.length_pos different
 let t:Segment:=⟨s.vertical,a,b,s.level,ab⟩
 have same (x:ℝ):along t x= along s x:=rfl
 have sub:points t⊆ points s:=by
   intro x hx
   obtain ⟨u,hu,rfl⟩:=zfn hx
   rw [same]
   exact zak.mpr ⟨la.trans hu.1,hu.2.trans br⟩
 refine ⟨t,rfl,rfl,sub,clear,?_⟩
 intro i hi
 constructor
 · intro endpoint
   apply Set.disjoint_left.mpr
   intro x hx hit
   obtain ⟨u,hu,rfl⟩:=zfn hx
   exact Set.disjoint_left.mp ((test i hi).1 endpoint) hu (show along s u∈_ from hit)
 · intro noL noR
   refine Set.Subset.antisymm (fun _ hp=>⟨sub hp.1,hp.2⟩) ?_
   intro x hx
   obtain ⟨u,hu,rfl⟩:=zfn hx.1
   have member:u∈Set.Icc s.lo s.hi∩I i:=⟨hu,hx.2⟩
   have inTrim:u∈Set.Icc a b∩I i:=((test i hi).2 noL noR).symm ▸ member
   refine ⟨?_,hx.2⟩
   rw [←same]
   exact zak.mpr inTrim.1
lemma zfB {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n} {F:Region}
   {Q:Fin n→ Box ℝ} (h:ShellFamily R V F Q) (b:Fin n→ Bool) (T:Family n)
   (s:Segment)
   (different:∀ i∈V,along s s.lo∈boxSet (Q i)→ along s s.hi∉ boxSet (Q i))
   (hits:(T.filter fun i=>(points s∩points (central (Q i) (h.size i) (b i))).Nonempty).card≤1) :
   let U:=V.filter fun i=>(points s∩boxSet (Q i)).Nonempty ∧
     along s s.lo∉ boxSet (Q i)∧along s s.hi∉ boxSet (Q i)
   ∃ t:Segment,t.vertical= s.vertical∧t.level= s.level∧points t⊆ points s ∧
     Passage h b T U t:=by
 classical
 intro U
 obtain ⟨t,axis,level,sub,clear,contact⟩:=zhS h s different
 have hitsTrim:(T.filter fun i=>(points t∩points (central (Q i) (h.size i) (b i))).Nonempty).card≤1:=by
   apply le_trans (Finset.card_le_card ?_) hits
   intro i hi
   obtain ⟨inT,p,hp⟩:=Finset.mem_filter.mp hi
   exact Finset.mem_filter.mpr ⟨inT,p,sub hp.1,hp.2⟩
 have same:(V.filter fun i=>(points t∩boxSet (Q i)).Nonempty)= U:=by
   ext i
   constructor
   · intro start
     obtain ⟨hi,p,hp⟩:=Finset.mem_filter.mp start
     have no (endpoint:along s s.lo∈boxSet (Q i)∨along s s.hi∈boxSet (Q i)):False :=
       Set.disjoint_left.mp ((contact i hi).1 endpoint) hp.1 hp.2
     exact Finset.mem_filter.mpr ⟨hi,⟨p,sub hp.1,hp.2⟩,fun hit=>no (Or.inl hit),fun hit=>no (Or.inr hit)⟩
   · intro keeps
     obtain ⟨hi,hit,noL,noR⟩:=Finset.mem_filter.mp keeps
     refine Finset.mem_filter.mpr ⟨hi,?_⟩
     rwa [((contact i hi).2 noL noR)]
 exact ⟨t,axis,level,sub,same ▸ zfF h b T t clear hitsTrim⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.Spines RX.Extensions RX.Shells RX.PreparedShells
open RX.LinkChains RX.GridNetwork RX.Guides RX.DiskCuts
open scoped Classical
private lemma zgC {p q:Point} (axis:aligned p q) (ne:p≠ q) :
   ∃ s:Segment,points s= Set.uIcc p q ∧
     ((along s s.lo= p∧along s s.hi= q)∨(along s s.lo= q∧along s s.hi= p)):=by
 rcases axis with sameX | sameY
 · have diff:p.2≠ q.2:=fun eq=>ne (Prod.ext sameX eq)
   let s:Segment:=⟨true,min p.2 q.2,max p.2 q.2,p.1,min_lt_max.mpr diff⟩
   refine ⟨s,?_,?_⟩
   · rw [Set.uIcc_prod_eq]
     change {p.1} ×ˢ Set.Icc (min p.2 q.2) (max p.2 q.2)= _
     rw [←sameX,Set.uIcc_self]
     rfl
   · rcases le_total p.2 q.2 with le | le
     · left
       exact ⟨Prod.ext rfl (min_eq_left le),Prod.ext sameX (max_eq_right le)⟩
     · right
       exact ⟨Prod.ext sameX (min_eq_right le),Prod.ext rfl (max_eq_left le)⟩
 · have diff:p.1≠ q.1:=fun eq=>ne (Prod.ext eq sameY)
   let s:Segment:=⟨false,min p.1 q.1,max p.1 q.1,p.2,min_lt_max.mpr diff⟩
   refine ⟨s,?_,?_⟩
   · rw [Set.uIcc_prod_eq]
     change Set.Icc (min p.1 q.1) (max p.1 q.1) ×ˢ {p.2}= _
     rw [←sameY,Set.uIcc_self]
     rfl
   · rcases le_total p.1 q.1 with le | le
     · left
       exact ⟨Prod.ext (min_eq_left le) rfl,Prod.ext (max_eq_right le) sameY⟩
     · right
       exact ⟨Prod.ext (min_eq_right le) sameY,Prod.ext (max_eq_left le) rfl⟩
private lemma zel {Q:Box ℝ} {p q:Point}
   (hp:p∈boxSet Q) (hq:q∈boxSet Q):Set.uIcc p q⊆ boxSet Q:=by
 rw [Set.uIcc_prod_eq]
 exact fun _ hx=>⟨Set.uIcc_subset_Icc hp.1 hq.1 hx.1,Set.uIcc_subset_Icc hp.2 hq.2 hx.2⟩
lemma zgE {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n} {F P:Region}
   {Q:Fin n→ Box ℝ} (h:ShellFamily R V F Q) (b:Fin n→ Bool) (T:Family n)
   {p q:Point} (axis:aligned p q) (ne:p≠ q)
   (safe:Disjoint (Set.uIcc p q \ {p,q}) (marked P V Q))
   (hits:sparse (fun i=>central (Q i) (h.size i) (b i)) T (Set.uIcc p q)) :
   let A:=V.filter fun i=>(Set.uIcc p q∩boxSet (Q i)).Nonempty ∧
     p∉ boxSet (Q i)∧q∉ boxSet (Q i)
   A⊆ fresh V Q P∧(A.Nonempty→∃ s,Passage h b T A s):=by
 intro A
 refine ⟨?_,?_⟩
 · intro i hi
   obtain ⟨inV,⟨z,hz,zi⟩,noP,noQ⟩:=Finset.mem_filter.mp hi
   by_contra old
   have zp:z≠ p:=fun eq=>noP (eq ▸ zi)
   have zq:z≠ q:=fun eq=>noQ (eq ▸ zi)
   have middle:z∈Set.uIcc p q \ {p,q}:=⟨hz,by simp [zp,zq]⟩
   have fixed:z∈marked P V Q :=
     Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_sdiff.mpr ⟨inV,old⟩,zi⟩)
   exact Set.disjoint_left.mp safe middle fixed
 intro neA
 obtain ⟨j,hj⟩:=neA
 obtain ⟨jV,⟨z,here,onJ⟩,jClear,_⟩:=Finset.mem_filter.mp hj
 obtain ⟨s,shape,ends⟩:=zgC axis ne
 have different (i:Fin n) (hi:i∈V) :
     along s s.lo∈boxSet (Q i)→ along s s.hi∉ boxSet (Q i):=by
   intro atLo atHi
   have atP:p∈boxSet (Q i):=by
     rcases ends with ⟨a,_⟩ | ⟨_,a⟩
     · exact a ▸ atLo
     · exact a ▸ atHi
   have atQ:q∈boxSet (Q i):=by
     rcases ends with ⟨_,a⟩ | ⟨a,_⟩
     · exact a ▸ atHi
     · exact a ▸ atLo
   have onI:=zel atP atQ here
   have same:i= j:=by
     by_contra distinct
     exact Set.disjoint_left.mp (h.separate hi jV distinct) onI onJ
   exact jClear (same ▸ atP)
 have sparseS:(T.filter fun i =>
     (points s∩points (central (Q i) (h.size i) (b i))).Nonempty).card≤1:=by
   rw [shape]
   exact hits
 obtain ⟨t,_,_,_,passage⟩:=zfB h b T s different sparseS
 have eq:(V.filter fun i=>(points s∩boxSet (Q i)).Nonempty ∧
     along s s.lo∉ boxSet (Q i)∧along s s.hi∉ boxSet (Q i))= A:=by
   dsimp only [A]
   rw [shape]
   rcases ends with ⟨start,stop⟩ | ⟨start,stop⟩
   · rw [start,stop]
   · rw [start,stop]
     ext i
     simp only [Finset.mem_filter]
     exact and_congr_right fun _=>and_congr_right fun _=>and_comm
 exact ⟨t,eq ▸ passage⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.Spines RX.Shells RX.PreparedShells
open RX.LinkChains RX.GridNetwork RX.Guides
open RX.DiskCuts RX.Shortcuts RX.Detours
open scoped Classical
private lemma zeS {a p q:ℝ} (hp:a≤ p) (hq:a≤ q)
   (atEnd:a∈Set.uIcc p q):a= p∨a= q:=by
 rcases Set.mem_uIcc.mp atEnd with h | h
 · exact Or.inl (le_antisymm hp h.1)
 · exact Or.inr (le_antisymm hq h.1)
private lemma zhW {a p q:ℝ} (hp:p≤ a) (hq:q≤ a)
   (atEnd:a∈Set.uIcc p q):a= p∨a= q:=by
 rcases Set.mem_uIcc.mp atEnd with h | h
 · exact Or.inr (le_antisymm h.2 hq)
 · exact Or.inl (le_antisymm h.2 hp)
private lemma zgM {a b p q z:ℝ}
   (hp:p∈Set.uIcc a b) (hq:q∈Set.uIcc a b) (hz:z∈Set.uIcc p q)
   (original:z= a∨z= b):z= p∨z= q:=by
 rcases le_total a b with forward | backward
 · rw [Set.uIcc_of_le forward] at hp hq
   rcases original with rfl | rfl
   · exact zeS hp.1 hq.1 hz
   · exact zhW hp.2 hq.2 hz
 · rw [Set.uIcc_of_ge backward] at hp hq
   rcases original with rfl | rfl
   · exact zhW hp.2 hq.2 hz
   · exact zeS hp.1 hq.1 hz
private lemma zfQ {a b z:Point} (hz:z∈Set.uIcc a b) :
   z.1∈Set.uIcc a.1 b.1∧z.2∈Set.uIcc a.2 b.2:=by
 rwa [Set.uIcc_prod_eq] at hz
private lemma zhu {a b p q:Point} (axis:aligned a b)
   (sub:Set.uIcc p q⊆ Set.uIcc a b) :
   aligned p q∧∀ z∈Set.uIcc p q,z= a∨z= b→ z= p∨z= q:=by
 have hp:=zfQ (sub Set.left_mem_uIcc)
 have hq:=zfQ (sub Set.right_mem_uIcc)
 rcases axis with upright | flat
 · have xEq {z:Point} (hz:z∈Set.uIcc a b):z.1= a.1:=by
     have left:=(zfQ hz).1
     rwa [←upright,Set.uIcc_self,Set.mem_singleton_iff] at left
   have px:=xEq (sub Set.left_mem_uIcc)
   have qx:=xEq (sub Set.right_mem_uIcc)
   refine ⟨Or.inl (px.trans qx.symm),?_⟩
   intro z hz original
   have zx:=xEq (sub hz)
   have zy:=zgM hp.2 hq.2 (zfQ hz).2
     (original.imp (congrArg Prod.snd) (congrArg Prod.snd))
   exact zy.imp (Prod.ext (zx.trans px.symm)) (Prod.ext (zx.trans qx.symm))
 · have yEq {z:Point} (hz:z∈Set.uIcc a b):z.2= a.2:=by
     have right:=(zfQ hz).2
     rwa [←flat,Set.uIcc_self,Set.mem_singleton_iff] at right
   have py:=yEq (sub Set.left_mem_uIcc)
   have qy:=yEq (sub Set.right_mem_uIcc)
   refine ⟨Or.inr (py.trans qy.symm),?_⟩
   intro z hz original
   have zy:=yEq (sub hz)
   have zx:=zgM hp.1 hq.1 (zfQ hz).1
     (original.imp (congrArg Prod.fst) (congrArg Prod.fst))
   exact zx.imp (fun eq=>Prod.ext eq (zy.trans py.symm))
     (fun eq=>Prod.ext eq (zy.trans qy.symm))
lemma zhl {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n}
   {F P:Region} {Q:Fin n→ Box ℝ} (h:ShellFamily R V F Q) (b:Fin n→ Bool)
   (T:Family n) {l:ℕ} {x:ℕ→ Point}
   (path:boundedWalk (fun i=>central (Q i) (h.size i) (b i)) T P (marked P V Q) l x)
   (start:x 0∈marked P V Q) (finish:x l∈marked P V Q)
   {p q:Point} (link:sourceLink l x p q) (ends:tight (fresh V Q P) Q p q) :
   aligned p q∧Set.uIcc p q⊆ P ∧
     (∀ z∈Set.uIcc p q,z∈marked P V Q→(z= x 0∨z= x l)∧(z= p∨z= q)) ∧
     through V Q p q⊆ fresh V Q P ∧
     ((through V Q p q).Nonempty→∃ s,Passage h b T (through V Q p q) s):=by
 obtain ⟨i,hi,sub⟩:=link
 have geo:=path.1 i hi
 have short:=path.2.1 i hi
 have ⟨axis,edgeEnd⟩:=zhu geo.1 sub
 have room:=sub.trans geo.2
 have original_end {z:Point} (hz:z∈Set.uIcc (x i) (x (i+1)))
     (fixed:z∈marked P V Q):z= x i∨z= x (i+1):=by
   by_contra! ne
   exact Set.disjoint_left.mp short.2 ⟨hz,by simp [ne.1,ne.2]⟩ fixed
 have markIff (z:Point) (hz:z∈Set.uIcc (x i) (x (i+1))) :
     z∈marked P V Q↔z= x 0∨z= x l:=by
   constructor
   · intro fixed
     have walkEnd (j:ℕ) (hj:j≤ l) (eq:z= x j):z= x 0∨z= x l:=by
       by_cases first:j=0
       · exact Or.inl (first ▸ eq)
       by_cases last:j= l
       · exact Or.inr (last ▸ eq)
       exact (path.2.2 j (by omega) (by omega) (eq ▸ fixed)).elim
     exact (original_end hz fixed).elim (walkEnd i hi.le) (walkEnd (i+1) hi)
   · rintro (rfl | rfl)
     · exact start
     · exact finish
 have fixedEnd (z:Point) (hz:z∈Set.uIcc p q) (fixed:z∈marked P V Q) :
     (z= x 0∨z= x l)∧(z= p∨z= q):=by
   exact ⟨(markIff z (sub hz)).mp fixed,edgeEnd z hz (original_end (sub hz) fixed)⟩
 have clear:Disjoint (Set.uIcc p q \ {p,q}) (marked P V Q):=by
   apply Set.disjoint_left.mpr
   intro z hz fixed
   exact hz.2 (by simpa using (fixedEnd z hz.1 fixed).2)
 have sparseSub:sparse (fun i=>central (Q i) (h.size i) (b i)) T (Set.uIcc p q):=by
   apply le_trans (Finset.card_le_card ?_) short.1
   intro k hk
   obtain ⟨inT,z,hz,rep⟩:=Finset.mem_filter.mp hk
   exact Finset.mem_filter.mpr ⟨inT,z,sub hz,rep⟩
 have ne:p≠ q:=fun eq=>ends.1 (Or.inl eq)
 exact ⟨axis,room,fixedEnd,zgE h b T axis ne clear sparseSub⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.Shells RX.Guides RX.DiskCuts RX.LinkChains
open RX.Shortcuts RX.Detours
open scoped Classical
private lemma zbE (Q:Box ℝ):IsClosed (boxSet Q) :=
 isClosed_Icc.prod isClosed_Icc
lemma zfV {n:ℕ} {R:Fin n→ Box ℕ} {V D:Family n}
   {F P K:Region} {Q:Fin n→ Box ℝ} {p q:Point}
   (h:ShellFamily R V F Q) (axis:aligned p q)
   (new:through V Q p q⊆ fresh V Q P) (sub:D⊆ through V Q p q)
   (det:protects D Q p q K) :
   K⊆ hull (fresh V Q P) Q (Set.uIcc p q) ∧
     (∀ z∈K,z∈marked P V Q→ z∈Set.uIcc p q) ∧
     (∀ i∈through V Q p q,(K∩boxSet (Q i)).Nonempty) ∧
     (∀ z∈K,z∉ Set.uIcc p q→∃ i∈D,z∈frontier (boxSet (Q i))):=by
 classical
 have off:∀ z∈K,z∉ Set.uIcc p q→∃ i∈D,z∈frontier (boxSet (Q i)):=by
   intro z hz away
   obtain ⟨i,hi,front⟩:=Set.mem_iUnion₂.mp ((det.1 hz).resolve_left away)
   exact ⟨i,hi,front⟩
 have inside:K⊆ hull (fresh V Q P) Q (Set.uIcc p q):=by
   intro z hz
   by_cases on:z∈Set.uIcc p q
   · exact ⟨z,on,Or.inl rfl⟩
   · obtain ⟨i,hi,boundary⟩:=off z hz on
     have inBox:z∈boxSet (Q i):=(zbE _).closure_eq ▸ boundary.1
     obtain ⟨y,hy,yi⟩:=(Finset.mem_filter.mp (sub hi)).2.1
     exact ⟨y,hy,Or.inr ⟨i,new (sub hi),inBox,yi⟩⟩
 refine ⟨inside,?_,?_,off⟩
 · intro z hz mark
   obtain ⟨w,hw,same⟩:=inside hz
   exact (zgr h mark same).symm ▸ hw
 · intro i hi
   obtain ⟨iV,⟨y,hy,yi⟩,notStart,_⟩:=Finset.mem_filter.mp hi
   obtain ⟨v,hv,vi,_,notInner⟩ :=
     zdo (zbE _) (zaL axis Set.left_mem_uIcc hy).1 notStart yi
   have on:v∈Set.uIcc p q:=Set.uIcc_subset_uIcc Set.left_mem_uIcc hy hv
   have out (j:Fin n) (hj:j∈D):v∉ interior (boxSet (Q j)):=by
     by_cases same:j= i
     · exact same.symm ▸ notInner
     · exact fun inside=>Set.disjoint_left.mp
         (h.separate (Finset.mem_filter.mp (sub hj)).1 iV same) (interior_subset inside) vi
   exact ⟨v,det.2.2 v on out,vi⟩
lemma zfW {n:ℕ} {R:Fin n→ Box ℕ} {V D:Family n}
   {F P K:Region} {Q:Fin n→ Box ℝ} {p q:Point}
   (h:ShellFamily R V F Q) (axis:aligned p q)
   (new:through V Q p q⊆ fresh V Q P) (sub:D⊆ through V Q p q)
   (det:protects D Q p q K) (ends:tight (fresh V Q P) Q p q) :
   (∀ z∈K,related (fresh V Q P) Q p z→ z= p) ∧
     (∀ z∈K,related (fresh V Q P) Q q z→ z= q):=by
 classical
 have off:=(zfV h axis new sub det).2.2.2
 have on {x z:Point} (hx:x∈Set.uIcc p q)
     (avoid:∀ i∈D,x∉ boxSet (Q i)) (hz:z∈K)
     (same:related (fresh V Q P) Q x z):z∈Set.uIcc p q:=by
   by_contra notOn
   rcases same with rfl | ⟨i,hi,xi,zi⟩
   · exact notOn hx
   obtain ⟨j,hj,surface⟩:=off z hz notOn
   have zj:z∈boxSet (Q j):=(zbE _).closure_eq ▸ surface.1
   have eq:i= j:=by
     by_contra ne
     exact Set.disjoint_left.mp
       (h.separate (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp (sub hj)).1 ne) zi zj
   exact avoid j hj (eq ▸ xi)
 refine ⟨?_,?_⟩
 · intro z hz same
   have keep:=on Set.left_mem_uIcc (fun i hi=>(Finset.mem_filter.mp (sub hi)).2.2.1) hz same
   exact ends.2.1 z keep same
 · intro z hz same
   have keep:=on Set.right_mem_uIcc (fun i hi=>(Finset.mem_filter.mp (sub hi)).2.2.2) hz same
   exact ends.2.2.1 z keep same
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.Spines RX.Shells RX.PreparedShells
open RX.LinkChains RX.GridNetwork RX.Guides
open RX.DiskCuts RX.Shortcuts RX.Detours RX.Drawing
open scoped Classical
private lemma zfm {B:Box ℝ} {z:Point}
   (rim:z∈frontier (boxSet B)):z∈boxSet B:=by
 have closed:IsClosed (boxSet B):=isClosed_Icc.prod isClosed_Icc
 exact closed.closure_eq ▸ rim.1
lemma zcz {n:ℕ} {R:Fin n→ Box ℕ} {V X D:Family n}
   {F P K:Region} {Q:Fin n→ Box ℝ} {l m:ℕ} {x:ℕ→ Point} {p q:Point}
   (h:ShellFamily R V F Q) (b:Fin n→ Bool) (T:Family n) (sub:X⊆ V)
   (path:boundedWalk (fun i=>central (Q i) (h.size i) (b i)) T P (marked P V Q) l x)
   (start:x 0∈freePart P X Q∩marked P V Q)
   (finish:x l∈freePart P X Q∩marked P V Q)
   (link:sourceLink l x p q) (ends:tight (fresh V Q P) Q p q)
   (protect:D⊆ through V Q p q) (geom:arc p q m K) (det:protects D Q p q K) :
   Draw P V X Q (through V Q p q) D p q m (Set.uIcc p q) K:=by
 obtain ⟨axis,room,markedEnds,freshThrough,_⟩ :=
   zhl h b T path start.2 finish.2 link ends
 obtain ⟨near,marks,hit,off⟩:=zfV h axis freshThrough protect det
 obtain ⟨left,right⟩:=zfW h axis freshThrough protect det ends
 refine ⟨geom,?_,near,marks,left,right,?_,hit⟩
 · intro z hz
   by_cases on:z∈Set.uIcc p q
   · exact room on
   obtain ⟨i,hi,rim⟩:=off z hz on
   have freshI:=(Finset.mem_filter.mp (freshThrough (protect hi))).2
   exact interior_subset (freshI (zfm rim))
 · intro i hi
   obtain ⟨inX,noLoss⟩:=Finset.mem_sdiff.mp hi
   by_cases saved:i∈D
   · exact det.2.1 i saved
   have iV:=sub inX
   have noThrough:i∉ through V Q p q:=fun inU =>
     noLoss (Finset.mem_sdiff.mpr ⟨inU,saved⟩)
   apply Set.disjoint_left.mpr
   intro z hz inner
   have inBox:=interior_subset inner
   by_cases on:z∈Set.uIcc p q
   · by_cases iFresh:i∈fresh V Q P
     · have endpoint:p∈boxSet (Q i)∨q∈boxSet (Q i):=by
         by_contra! clear
         exact noThrough (Finset.mem_filter.mpr ⟨iV,⟨z,on,inBox⟩,clear.1,clear.2⟩)
       obtain ⟨pOut,qOut⟩:=ends.2.2.2 i iFresh
       rcases endpoint with ip | iq
       · have eq:=ends.2.1 z on (Or.inr ⟨i,iFresh,ip,inBox⟩)
         exact pOut (eq ▸ inner)
       · have eq:=ends.2.2.1 z on (Or.inr ⟨i,iFresh,iq,inBox⟩)
         exact qOut (eq ▸ inner)
     · have markedZ:z∈marked P V Q :=
         Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_sdiff.mpr ⟨iV,iFresh⟩,inBox⟩)
       have endFree:z∈freePart P X Q:=by
         rcases (markedEnds z on markedZ).1 with rfl | rfl
         · exact start.1
         · exact finish.1
       exact endFree.2 (Set.mem_iUnion₂.mpr ⟨i,inX,inner⟩)
   · obtain ⟨j,hj,rim⟩:=off z hz on
     have jV:=(Finset.mem_filter.mp (protect hj)).1
     have diff:i≠ j:=fun same=>saved (same.symm ▸ hj)
     exact Set.disjoint_left.mp (h.separate iV jV diff) inBox (zfm rim)
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
open RX.GridIndex RX.IndexTree RX.GridNetwork
open RX.Spines RX.SegmentTrees RX.Shells RX.Winding
open RX.DiskCuts RX.LinkChains RX.Guides
variable {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n} {F P:Region}
 {Q:Fin n→ Box ℝ} {S:Fin n→ Segment} {T:Family n} {k:ℕ}
open RX.Shortcuts RX.Detours
variable {A:Family n} {l m:ℕ} {x y:ℕ→ Point} {p q:Point} {Z:Region}
open RX.Drawing RX.PreparedShells
variable {r s:Point} {U D H E:Family n} {K J:Region}
lemma zgF (runs:Runs A Q l x m p q Z) :
   ¬related A Q p q∧∀ i∈A,p∉ interior (boxSet (Q i))∧q∉ interior (boxSet (Q i)):=by
 induction runs with
 | last _ ends=>exact ⟨ends.1,ends.2.2.2⟩
 | step _ ends _ rest only ih =>
   have endpoint:=(zgH rest).2.2
   exact ⟨fun rel=>ends.1 (Or.inl (only _ Set.left_mem_uIcc _ endpoint rel).1),
     fun i hi=>⟨(ends.2.2.2 i hi).1,(ih.2 i hi).2⟩⟩
lemma zcu {a b:ℕ} (h:ShellFamily R V F Q) (sub:X⊆ V)
   (left:Draw P V X Q (through V Q p q) D p q a (Set.uIcc p q) K)
   (right:Draw P V X Q H E r s b Z J)
   (ends:tight (fresh V Q P) Q p q) (jump:related (fresh V Q P) Q q r)
   (rest:Runs (fresh V Q P) Q l x m r s Z)
   (only:∀ z∈Set.uIcc p q,∀ w∈Z,related (fresh V Q P) Q z w→ z= q∧w= r)
   (dis:Disjoint (through V Q p q) H) (d:D⊆ through V Q p q) (e:E⊆ H) :
   ∃ B,Draw P V X Q (through V Q p q∪H) (D∪E) p s (a+4+b) (Set.uIcc p q∪Z) B:=by
 have qK:=(zao left.path).2
 have qSafe (i:Fin n) (hi:i∈X):q∉ interior (boxSet (Q i)):=by
   intro inside
   have no:i∉ through V Q p q :=
     fun mem=>(Finset.mem_filter.mp mem).2.2.2 (interior_subset inside)
   exact Set.disjoint_left.mp (left.safe i (Finset.mem_sdiff.mpr
     ⟨hi,fun bad=>no (Finset.mem_sdiff.mp bad).1⟩)) qK inside
 obtain ⟨other,free⟩:=zgF rest
 obtain ⟨M,am,inM,cls,ms⟩:=zcw h sub (left.inside qK) jump
   (fun i hi=>(ends.2.2.2 i hi).2) (fun i hi=>(free i hi).1) qSafe
 have joined:=zct h left right jump only am cls
 obtain ⟨lft,rgt⟩:=zcv h left right jump only am cls
   (zgH rest).2.2 ends.1 other
 refine ⟨_,joined,Set.union_subset (Set.union_subset left.inside inM) right.inside,
   ?_,?_,lft,rgt,?_,?_⟩
 · rintro z ((hk | hm) | hj)
   · obtain ⟨w,hw,rel⟩:=left.near hk
     exact ⟨w,Or.inl hw,rel⟩
   · exact ⟨q,Or.inl Set.right_mem_uIcc,zgs (cls z hm)⟩
   · obtain ⟨w,hw,rel⟩:=right.near hj
     exact ⟨w,Or.inr hw,rel⟩
 · rintro z ((hk | hm) | hj) mark
   · exact Or.inl (left.marks z hk mark)
   · have eq:=zgr h mark (zgs (cls z hm))
     exact Or.inl (eq.symm ▸ Set.right_mem_uIcc)
   · exact Or.inr (right.marks z hj mark)
 · intro i hi
   have ix:=(Finset.mem_sdiff.mp hi).1
   have iL:i∈X \ (through V Q p q \ D):=by
     have cut:=(Finset.mem_sdiff.mp hi).2
     apply Finset.mem_sdiff.mpr
     refine ⟨ix,fun j=>cut ?_⟩
     obtain ⟨il,nd⟩:=Finset.mem_sdiff.mp j
     exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ il,fun u =>
       (Finset.mem_union.mp u).elim nd (fun ie=>Finset.disjoint_left.mp dis il (e ie))⟩
   have iR:i∈X \ (H \ E):=by
     have cut:=(Finset.mem_sdiff.mp hi).2
     apply Finset.mem_sdiff.mpr
     refine ⟨ix,fun j=>cut ?_⟩
     obtain ⟨ir,ne⟩:=Finset.mem_sdiff.mp j
     exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ir,fun u =>
       (Finset.mem_union.mp u).elim (fun id=>Finset.disjoint_left.mp dis (d id) ir) ne⟩
   exact Disjoint.union_left (Disjoint.union_left (left.safe i iL) (ms i ix)) (right.safe i iR)
 · intro i hi
   rcases Finset.mem_union.mp hi with il | ir
   · obtain ⟨z,zk,zi⟩:=left.hit i il
     exact ⟨z,Or.inl (Or.inl zk),zi⟩
   · obtain ⟨z,zj,zi⟩:=right.hit i ir
     exact ⟨z,Or.inr zj,zi⟩
end RP
namespace RP
open RX.Definitions RX.LinkChains
lemma zgi {P:Region} {m:ℕ} {x:ℕ→ Point}
   (chain:axisChain P m x) {z:Point} (onTrace:z∈trace m x) :
   reaches P m (x 0) z:=by
 obtain ⟨i,hi,hz⟩:=onTrace
 let walk (j:ℕ):=if j≤ i then x j else z
 refine ⟨i+1,Nat.succ_le_of_lt hi,walk,?_,if_pos (Nat.zero_le _),if_neg (by omega)⟩
 intro j hj
 have before:j≤ i:=Nat.le_of_lt_succ hj
 by_cases strict:j< i
 · change aligned (walk j) (walk (j+1))∧Set.uIcc (walk j) (walk (j+1))⊆ P
   rw [show walk j= x j from if_pos before,show walk (j+1)= x (j+1) from if_pos (by omega)]
   exact chain j (strict.trans hi)
 · have same:j= i:=by omega
   subst j
   change aligned (walk i) (walk (i+1))∧Set.uIcc (walk i) (walk (i+1))⊆ P
   rw [show walk i= x i from if_pos le_rfl,show walk (i+1)= z from if_neg (by omega)]
   have last:=chain i hi
   obtain ⟨alignment,within⟩:=zaL last.1 Set.left_mem_uIcc hz
   exact ⟨alignment,within.trans last.2⟩
end RP
namespace RP
open RX.Definitions RX.LinkChains RX.Detours
private lemma zgh {P:Region} {k:ℕ} {x:ℕ→ Point}
   (chain:axisChain P k x) {z:Point} (hit:z∈trace k x) :
   reaches P k z (x k):=by
 obtain ⟨i,hi,hz⟩:=hit
 let path (j:ℕ):=if j=0 then z else x (i+j)
 refine ⟨k-i,Nat.sub_le _ _,path,?_,rfl,?_⟩
 · intro j hj
   by_cases first:j=0
   · subst j
     obtain ⟨axis,sub⟩:=zaL (chain i hi).1 hz Set.right_mem_uIcc
     exact ⟨axis,sub.trans (chain i hi).2⟩
   · simpa only [path,if_neg first,if_neg (by omega:j+1≠0),Nat.add_assoc] using
       chain (i+j) (by omega)
 · simp only [path,if_neg (by omega:k-i≠0),show i+(k-i)= k by omega]
lemma zau {P K:Region} {p q z:Point} {m:ℕ}
   (a:arc p q m K) (sub:K⊆ P) (onArc:z∈K) :
   reaches P m p z∧reaches P m z q:=by
 obtain ⟨k,hk,x,axis,_,first,last,arcSet⟩:=a
 have inRegion:axisChain P k x:=fun i hi =>
   ⟨(axis i hi).1,fun _ hit=>sub (arcSet ▸ Set.mem_insert_of_mem p ⟨i,hi,hit⟩)⟩
 rw [←arcSet] at onArc
 rcases Set.mem_insert_iff.mp onArc with same | onTrace
 · subst z
   exact ⟨⟨0,Nat.zero_le _,fun _=>p,by simp [axisChain],rfl,rfl⟩,
     ⟨k,hk,x,inRegion,first,last⟩⟩
 · have left:=zgi inRegion onTrace
   have right:=zgh inRegion onTrace
   rw [first] at left
   rw [last] at right
   exact ⟨zgf left hk,zgf right hk⟩
private lemma zgd {P:Region} {p q:Point} {m:ℕ}
   (r:reaches P m p q) (inEnd:q∈P):p∈P:=by
 obtain ⟨k,_,x,walk,first,last⟩:=r
 by_cases zero:k=0
 · have eq:=first.symm.trans ((congrArg x zero).symm.trans last)
   exact eq.symm ▸ inEnd
 · have here:=(walk 0 (Nat.pos_of_ne_zero zero)).2 Set.left_mem_uIcc
   rwa [first] at here
lemma zal {P M B K:Region} {p q a b:Point} {l:ℕ}
   (_ab:a≠ b) (left:reaches (P∩M) 4 p a) (right:reaches (P∩M) 4 q b)
   (atA:a∈P∩M) (atB:b∈P∩M) (far:¬ reaches P 10 p q)
   (mid:arc a b l K) (inside:K⊆ B) (sub:P⊆ B)
   (only:∀ z∈K,z∈M→ z= a∨z= b) :
   ∃ J,arc p q (l+8) J∧K⊆ J∧J⊆ B∧J⊆ K∪(P∩M):=by
 obtain ⟨A,leftIn,leftArc⟩:=zar (zgd left atA) left
 obtain ⟨D,rightIn,rightArc⟩:=zar atB (zgg right)
 have aIn:a∈A:=(zao leftArc).2
 have bIn:b∈D:=(zao rightArc).1
 have apart:Disjoint A D:=by
   apply Set.disjoint_left.mpr
   intro z hz hz'
   have go:=(zau leftArc (leftIn.trans Set.inter_subset_left) hz).1
   have leave:=(zau rightArc (rightIn.trans Set.inter_subset_left) hz').2
   exact far (zgf (zgj go leave) (by decide))
 have initialJoint (z:Point) (hzA:z∈A) (hzK:z∈K):z= a:=by
   rcases only z hzK (leftIn hzA).2 with same | other
   · exact same
   · exact (Set.disjoint_left.mp apart hzA (other.symm ▸ bIn)).elim
 have finalJoint (z:Point) (hz:z∈A∪K) (hzD:z∈D):z= b:=by
   rcases hz with hx | hx
   · exact (Set.disjoint_left.mp apart hx hzD).elim
   · rcases only z hx (rightIn hzD).2 with other | same
     · exact (Set.disjoint_left.mp apart (other.symm ▸ aIn) hzD).elim
     · exact same
 have route:=zap (zap leftArc mid initialJoint) rightArc finalJoint
 refine ⟨(A∪K)∪D,zaq route (by omega),fun _ h=>Or.inl (Or.inr h),?_,?_⟩
 · exact Set.union_subset (Set.union_subset (leftIn.trans (Set.inter_subset_left.trans sub)) inside)
     (rightIn.trans (Set.inter_subset_left.trans sub))
 · exact Set.union_subset (Set.union_subset
     (leftIn.trans Set.subset_union_right) Set.subset_union_left) (rightIn.trans Set.subset_union_right)
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
open RX.GridIndex
variable {α:Type} {G:α→α→ Prop} {fixed:α→ Prop} {label c d:α→ Color}
lemma ze6 {x y:Color} (h:near x y):near y x :=
 h.elim (fun e=>Or.inl e.symm) (fun t=>Or.inr t.symm)
lemma zeu (x y:Color):jump x y= -jump y x:=by
 revert x y
 unfold jump
 decide
lemma zev (x y z:Color) :
   near x y→ near y z→ near x z→ jump x y+ jump y z= jump x z:=by
 revert x y z
 unfold near jump
 decide
private lemma zbL (sym:∀ x y,G x y→ G y x) {x y:α}
   (e:G x y) (fx:¬fixed x) (fy:¬fixed y) :
   contact G fixed x= contact G fixed y:=by
 have step {a b:α} (g:G a b) (fa:¬fixed a) (fb:¬fixed b) {p:α}
     (h:contact G fixed b p):contact G fixed a p:=by
   obtain ⟨yes,v,path,last⟩:=h
   exact ⟨yes,v,.head ⟨g,fa,fb⟩ path,last⟩
 exact funext fun _=>propext ⟨step (sym _ _ e) fy fx,step e fx fy⟩
private lemma zcn {x p:α} (e:G x p) (f:fixed p):contact G fixed x p :=
 ⟨f,x,.refl,e⟩
private lemma zdy (h:compatible G fixed label c) {x y:α}
   (walk:freeSteps G fixed x y):c x= c y:=by
 induction walk with
 | refl=>rfl
 | tail _ step ih=>exact ih.trans ((h.2 _ _ step.1).2 step.2.1 step.2.2)
private lemma zcV (h:compatible G fixed label c) {x p:α}
   (hit:contact G fixed x p):near (label p) (c x):=by
 obtain ⟨yes,y,path,last⟩:=hit
 rw [←h.1 p yes,zdy h path]
 exact ze6 (h.2 _ _ last).1
private noncomputable def colorOf (f:α→ Prop) (label:α→ Color):Color :=
 if h:∃ p,f p then label h.choose else 0
lemma zc5 (sym:∀ x y,G x y→ G y x)
   (short:∀ p q,joined G fixed p q→ near (label p) (label q)) :
   ∃ c,compatible G fixed label c:=by
 let v:=fun x=>colorOf (contact G fixed x) label
 let c:=fun x=>if fixed x then label x else v x
 have mix {x y:α} (e:G x y) (fx:¬fixed x) (fy:fixed y):near (v x) (label y):=by
   have yes:=zcn e fy
   have ne:∃ p,contact G fixed x p:=⟨y,yes⟩
   simp only [v,colorOf,dif_pos ne]
   exact short _ _ (.inr ⟨x,fx,ne.choose_spec,yes⟩)
 refine ⟨c,fun x hx=>if_pos hx,?_⟩
 intro x y e
 by_cases fx:fixed x
 · refine ⟨?_,fun h=>(h fx).elim⟩
   by_cases fy:fixed y
   · simpa [c,fx,fy] using short x y (.inl ⟨fx,fy,e⟩)
   · simpa [c,fx,fy] using ze6 (mix (sym _ _ e) fy fx)
 by_cases fy:fixed y
 · exact ⟨by simpa [c,fx,fy] using mix e fx fy,fun _ h=>(h fy).elim⟩
 have same:c x= c y:=by simp [c,fx,fy,v,zbL sym e fx fy]
 exact ⟨.inl same,fun _ _=>same⟩
private noncomputable def correction (x:α) (fixed:α→ Prop) (G:α→α→ Prop)
   (label c d:α→ Color):ℤ :=
 if fixed x then 0 else
   jump (colorOf (contact G fixed x) label) (c x) -
     jump (colorOf (contact G fixed x) label) (d x)
lemma zbw (sym:∀ x y,G x y→ G y x)
   (short:∀ p q,joined G fixed p q→ near (label p) (label q))
   (hc:compatible G fixed label c) (hd:compatible G fixed label d) :
   ∃ φ:α→ℤ,∀ x y,G x y→ jump (c x) (c y) - jump (d x) (d y)=φ y - φ x:=by
 let φ:=fun x=>correction x fixed G label c d
 have mix {x y:α} (e:G x y) (fx:fixed x) (fy:¬fixed y) :
     jump (c x) (c y) - jump (d x) (d y)=φ y - φ x:=by
   have hit:=zcn (sym _ _ e) fx
   have ne:∃ q,contact G fixed y q:=⟨x,hit⟩
   have prox:=short _ _ (.inr ⟨y,fy,ne.choose_spec,hit⟩)
   have ac:=zev _ _ _ prox (zcV hc hit) (zcV hc ne.choose_spec)
   have ad:=zev _ _ _ prox (zcV hd hit) (zcV hd ne.choose_spec)
   simp only [φ,correction,fx,fy,if_pos,if_neg,not_false_eq_true,colorOf,dif_pos ne,
     hc.1 x fx,hd.1 x fx]
   omega
 refine ⟨φ,?_⟩
 intro x y e
 by_cases fx:fixed x
 · by_cases fy:fixed y
   · simp [φ,correction,fx,fy,hc.1 x fx,hc.1 y fy,hd.1 x fx,hd.1 y fy]
   · exact mix e fx fy
 by_cases fy:fixed y
 · have rev:=mix (sym _ _ e) fy fx
   rw [zeu (c x),zeu (d x)]
   omega
 have a:=(hc.2 x y e).2 fx fy
 have b:=(hd.2 x y e).2 fx fy
 have zero (x:Color):jump x x=0:=by have:=zeu x x; omega
 simp [φ,correction,fx,fy,zbL sym e fx fy,a,b,zero]
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
open RX.GridIndex RX.IndexTree
variable {fixed:Site→ Prop} {label c d:Site→ Color} {W:Finset Site}
lemma zea (short:allShort (edge W) fixed label)
   (hc:compatible (edge W) fixed label c) (hd:compatible (edge W) fixed label d) :
   circulation W c= circulation W d:=by
 obtain ⟨φ,v⟩:=zbw (zcP W) short hc hd
 exact zdx W (fun p=>jump (c p) (c (east p))) (fun p=>jump (c p) (c (north p)))
   (fun p=>jump (d p) (d (east p))) (fun p=>jump (d p) (d (north p))) φ
   (fun p e=>v _ _ (.inl ⟨e,rfl⟩)) (fun p e=>v _ _ (.inr (.inr (.inl ⟨e,rfl⟩))))
lemma zeb {α:Type} (J:Finset α) (A:α→ Finset Site)
   (apart:(J:Set α).PairwiseDisjoint A)
   (short:allShort (skeleton J A) fixed label)
   (hc:compatible (edge (J.biUnion A)) fixed label c)
   (zero:∀ i∈J,∀ d,compatible (edge (A i)) fixed label d→ circulation (A i) d=0) :
   circulation (J.biUnion A) c=0:=by
 have sym:∀ x y,skeleton J A x y→ skeleton J A y x:=by
   rintro x y ⟨i,hi,e⟩
   exact ⟨i,hi,zcP _ _ _ e⟩
 obtain ⟨d,hd⟩:=zc5 sym short
 have sub:∀ x y,edge (J.biUnion A) x y→ skeleton J A x y:=fun _ _=>zcD J A
 have whole:compatible (edge (J.biUnion A)) fixed label d :=
   ⟨hd.1,fun _ _ e=>hd.2 _ _ (sub _ _ e)⟩
 have unique:=zea (fun x y h=>short x y (zet sub h)) hc whole
 rw [unique,zbC J A d apart]
 exact Finset.sum_eq_zero fun i hi=>zero i hi d ⟨hd.1,fun _ _ e=>hd.2 _ _ ⟨i,hi,e⟩⟩
lemma zec {L R:Finset Site} (apart:Disjoint L R)
   (short:allShort (fun p q=>edge L p q∨edge R p q) fixed label)
   (hc:compatible (edge (L∪R)) fixed label c)
   (left:∀ d,compatible (edge L) fixed label d→ circulation L d=0)
   (right:∀ d,compatible (edge R) fixed label d→ circulation R d=0) :
   circulation (L∪R) c=0:=by
 let J:=({L,R}:Finset (Finset Site))
 have union:J.biUnion id= L∪R:=by simp [J]
 rw [←union] at hc ⊢
 have dis:(J:Set (Finset Site)).PairwiseDisjoint id:=by
   intro X hx Y hy ne
   simp only [J,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx hy
   rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
   · exact (ne rfl).elim
   · exact apart
   · exact apart.symm
   · exact (ne rfl).elim
 have sub:∀ x y,skeleton J id x y→ edge L x y∨edge R x y:=by
   rintro x y ⟨S,hs,e⟩
   simp only [J,Finset.mem_insert,Finset.mem_singleton] at hs
   rcases hs with rfl | rfl
   · exact Or.inl e
   · exact Or.inr e
 apply zeb J id dis (fun x y h=>short x y (zet sub h)) hc
 intro S hs
 simp only [J,Finset.mem_insert,Finset.mem_singleton] at hs
 rcases hs with rfl | rfl
 · exact left
 · exact right
private lemma zbr (a b c d:Color) (ab:near a b) (bc:near b c)
   (cd:near c d) (da:near d a) (one:near a c∨near b d) :
   jump a b+ jump b c - jump d c - jump a d=0:=by
 rcases one with ac | bd
 · have u:=zev _ _ _ ab bc ac
   have v:=zev _ _ _ (ze6 da) (ze6 cd) ac
   omega
 · have u:=zev _ _ _ ab bd (ze6 da)
   have v:=zev _ _ _ bd (ze6 cd) bc
   omega
lemma zd8 (p:Site)
   (flat:fixed p→ fixed (east p)→ fixed (east (north p))→ fixed (north p) →
     near (label p) (label (east (north p)))∨near (label (east p)) (label (north p)))
   (short:allShort (edge {p}) fixed label)
   (hc:compatible (edge {p}) fixed label c) :
   circulation {p} c=0:=by
 have ab:edge {p} p (east p):=.inl ⟨by simp [Prod.ext_iff,hor],rfl⟩
 have bc:edge {p} (east p) (east (north p)) :=
   .inr (.inr (.inl ⟨by simp [Prod.ext_iff,ver,east],rfl⟩))
 have dc:edge {p} (north p) (east (north p)):=.inl ⟨by simp [Prod.ext_iff,hor,north],rfl⟩
 have ad:edge {p} p (north p):=.inr (.inr (.inl ⟨by simp [Prod.ext_iff,ver],rfl⟩))
 have turn {x y z:Site} (f:¬fixed x) (e:edge {p} x y) (g:edge {p} x z) :
     near (c y) (c z):=by
   by_cases a:fixed y
   · by_cases b:fixed z
     · rw [hc.1 _ a,hc.1 _ b]
       exact short y z (.inr ⟨x,f,⟨a,x,.refl,e⟩,⟨b,x,.refl,g⟩⟩)
     · rw [←(hc.2 _ _ g).2 f b]; exact ze6 (hc.2 _ _ e).1
   · rw [←(hc.2 _ _ e).2 f a]; exact (hc.2 _ _ g).1
 unfold circulation
 rw [Finset.sum_singleton]
 apply zbr _ _ _ _ (hc.2 _ _ ab).1 (hc.2 _ _ bc).1
   (ze6 (hc.2 _ _ dc).1) (ze6 (hc.2 _ _ ad).1)
 by_cases a:fixed p
 · by_cases b:fixed (east p)
   · by_cases d:fixed (north p)
     · by_cases g:fixed (east (north p))
       · rw [hc.1 _ a,hc.1 _ b,hc.1 _ g,hc.1 _ d]
         exact flat a b g d
       · exact .inr (turn g (zcP _ _ _ bc) (zcP _ _ _ dc))
     · exact .inl (turn d (zcP _ _ _ ad) dc)
   · exact .inl (turn b (zcP _ _ _ ab) bc)
 · exact .inr (turn a ab ad)
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.CellGrid RX.SegmentTrees RX.IndexTree
open scoped Classical
lemma zdm (N:Finset Region) (reg:∀ P∈N,IsRegion P) :
   ∃ (f g:ℤ→ℝ) (U:Region→ Finset Site),
     StrictMono f∧StrictMono g∧∀ P∈N,mosaic f g (U P)= P:=by
 let B:Box ℝ:=⟨⟨0,1⟩,⟨0,1⟩⟩
 have properB:proper B:=⟨zero_lt_one,zero_lt_one⟩
 obtain ⟨f,g,_,_,U,hf,hg,_,_,_,eq⟩:=zgP N properB reg
 exact ⟨f,g,U,hf,hg,fun P hP=>(eq P hP).symm⟩
private lemma zgq {k:ℕ} {P:Region} {L:Set Region}
   (tree:RegionTree k P L) :
   ∃ N:Finset Region,(∀ T∈N,IsRegion T) ∧
     ∀ (f g:ℤ→ℝ) (U:Region→ Finset Site),
       (∀ T∈N,mosaic f g (U T)= T)→ GridTree f g U k P L:=by
 induction tree with
 | leaf P reg budget =>
   refine ⟨{P},?_,fun f g U grid=>.leaf _ reg budget (grid _ (Finset.mem_singleton_self _))⟩
   intro Q hQ
   exact (Finset.mem_singleton.mp hQ).symm ▸ reg
 | split P children V reg ne cover apart budget _ ih =>
   choose N shape grid using fun Q:↥children=>ih Q Q.2
   let union:=Finset.univ.biUnion N
   have intoUnion (Q:↥children) {T:Region} (hT:T∈N Q):T∈union :=
     Finset.mem_biUnion.mpr ⟨Q,Finset.mem_univ _,hT⟩
   refine ⟨insert P union,?_,?_⟩
   · intro T hT
     rcases Finset.mem_insert.mp hT with rfl | hT
     · exact reg
     · obtain ⟨Q,_,inQ⟩:=Finset.mem_biUnion.mp hT
       exact shape Q T inQ
   · intro f g U realize
     refine .split P children V reg ne cover apart budget (realize _ (Finset.mem_insert_self _ _)) ?_
     intro Q hQ
     exact grid ⟨Q,hQ⟩ f g U (fun T hT=>realize T (Finset.mem_insert_of_mem (intoUnion ⟨Q,hQ⟩ hT)))
lemma zhJ {k:ℕ} {F:Region} {L:Set Region} (tree:RegionTree k F L)
   (extra:Finset Region) (good:∀ P∈extra,IsRegion P) :
   ∃ (f g:ℤ→ℝ) (U:Region→ Finset Site),StrictMono f∧StrictMono g ∧
     (∀ P∈extra,mosaic f g (U P)= P)∧GridTree f g U k F L:=by
 obtain ⟨N,reg,realize⟩:=zgq tree
 obtain ⟨f,g,U,hf,hg,grid⟩:=zdm (N∪extra)
   (fun P hP=>(Finset.mem_union.mp hP).elim (reg P) (good P))
 exact ⟨f,g,U,hf,hg,
   fun P hP=>grid P (Finset.mem_union_right _ hP),
   realize f g U (fun P hP=>grid P (Finset.mem_union_left _ hP))⟩
lemma zdK {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   {J:Finset Region} {P:Region} {U:Region→ Finset Site}
   (grid:mosaic f g (U P)= P) (child:∀ K∈J,mosaic f g (U K)= K)
   (cover:(⋃ K∈J,K)= P) (apart:(J:Set Region).PairwiseDisjoint interior) :
   J.biUnion U= U P∧(J:Set Region).PairwiseDisjoint U:=by
 have union:mosaic f g (J.biUnion U)=⋃ K∈J,K:=by
   ext x
   constructor
   · intro hx
     obtain ⟨p,hp,inCell⟩:=Set.mem_iUnion₂.mp hx
     obtain ⟨K,hK,inK⟩:=Finset.mem_biUnion.mp hp
     exact Set.mem_iUnion₂.mpr ⟨K,hK,child K hK ▸ Set.mem_iUnion₂.mpr ⟨p,inK,inCell⟩⟩
   · intro hx
     obtain ⟨K,hK,inK⟩:=Set.mem_iUnion₂.mp hx
     rw [←child K hK] at inK
     obtain ⟨p,hp,inCell⟩:=Set.mem_iUnion₂.mp inK
     exact Set.mem_iUnion₂.mpr ⟨p,Finset.mem_biUnion.mpr ⟨K,hK,hp⟩,inCell⟩
 have same:=union.trans (cover.trans grid.symm)
 refine ⟨Finset.Subset.antisymm ((ze4 hf hg _ _).mp same.le)
   ((ze4 hf hg _ _).mp same.symm.le),?_⟩
 intro K hK T hT different
 apply Finset.disjoint_left.mpr
 intro p hp hq
 obtain ⟨x,inside⟩:=zbg (zfR hf hg p)
 have inRegion (R:Region) (hR:R∈J) (mem:p∈U R):x∈interior R:=by
   rw [←child R hR]
   exact interior_mono (fun _ h=>Set.mem_iUnion₂.mpr ⟨p,mem,h⟩) inside
 exact Set.disjoint_left.mp (apart hK hT different) (inRegion K hK hp) (inRegion T hT hq)
end RP
namespace RP
open RX.Definitions RX.Regions RX.CellGrid
open RX.GridIndex RX.Spines RX.GridNetwork
open scoped Classical
private lemma zcS {B:Finset Site} {X Y:Finset ℤ}
   (horizontal:∀ p,hor B p→ p.2∈Y) (vertical:∀ p,ver B p→ p.1∈X)
   {u v:Site} (h:edge B u v):usesAxes X Y u v:=by
 rcases h with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩
 · exact Or.inr ⟨rfl,horizontal _ e⟩
 · exact Or.inr ⟨rfl,horizontal v e⟩
 · exact Or.inl ⟨rfl,vertical _ e⟩
 · exact Or.inl ⟨rfl,vertical v e⟩
private lemma zcM {P B:Finset Site} {X Y:Finset ℤ}
   (horizontal:∀ p,hor B p→ hor P p∨p.2∈Y)
   (vertical:∀ p,ver B p→ ver P p∨p.1∈X)
   {u v:Site} (h:edge B u v):edge P u v∨usesAxes X Y u v:=by
 rcases h with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩
 · exact (horizontal _ e).imp
     (fun old=>Or.inl ⟨old,rfl⟩) (fun axis=>Or.inr ⟨rfl,axis⟩)
 · exact (horizontal _ e).imp
     (fun old=>Or.inr (Or.inl ⟨old,rfl⟩)) (fun axis=>Or.inr ⟨rfl,axis⟩)
 · exact (vertical _ e).imp
     (fun old=>Or.inr (Or.inr (Or.inl ⟨old,rfl⟩))) (fun axis=>Or.inl ⟨rfl,axis⟩)
 · exact (vertical _ e).imp
     (fun old=>Or.inr (Or.inr (Or.inr ⟨old,rfl⟩))) (fun axis=>Or.inl ⟨rfl,axis⟩)
private lemma zaA {X Y X' Y':Finset ℤ} {u v:Site}
   (xsub:X⊆ X') (ysub:Y⊆ Y') (h:usesAxes X Y u v):usesAxes X' Y' u v :=
 h.imp (fun h=>⟨h.1,xsub h.2⟩) (fun h=>⟨h.1,ysub h.2⟩)
private lemma zcJ {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   {A B:Finset Site} (sub:B⊆ A) {u v:Site} (h:edge B u v) :
   Set.uIcc (node f g u) (node f g v)⊆ mosaic f g A:=by
 have frontierSub:frontier (mosaic f g B)⊆ mosaic f g A:=by
   have closed:=zgp (ze3 hf hg B)
   have mosaicSub:mosaic f g B⊆ mosaic f g A:=by
     intro z hz
     obtain ⟨p,hp,tile⟩:=Set.mem_iUnion₂.mp hz
     exact Set.mem_iUnion₂.mpr ⟨p,sub hp,tile⟩
   exact frontier_subset_closure.trans (closed.closure_eq.symm ▸ mosaicSub)
 rcases h with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩
 · exact ((zdZ hf hg B _).mpr e).trans frontierSub
 · rw [Set.uIcc_comm]
   exact ((zdZ hf hg B _).mpr e).trans frontierSub
 · exact ((zhZ hf hg B _).mpr e).trans frontierSub
 · rw [Set.uIcc_comm]
   exact ((zhZ hf hg B _).mpr e).trans frontierSub
lemma zez {ι:Type} {S:ι→ Segment} {T:Finset ι} {f g:ℤ→ℝ}
   {k:ℕ} {W A:Finset Site} (hf:StrictMono f) (hg:StrictMono g)
   (cost:sides (mosaic f g A)≤ k) (safe:sparse S T (mosaic f g A))
   {L R:Finset Site} (sub:L∪R⊆ W∩A)
   (axes:∃ X Y:Finset ℤ,X.card≤3∧Y.card≤3 ∧
     ∀ B∈({L,R}:Finset (Finset Site)),
       (∀ p,hor B p→ hor (W∩A) p∨p.2∈Y) ∧
       ∀ p,ver B p→ ver (W∩A) p∨p.1∈X) :
   Network f g W S T k (fun p q=>edge L p q∨edge R p q):=by
 have left:L⊆ W∩A:=fun _ hp=>sub (Finset.mem_union_left _ hp)
 have right:R⊆ W∩A:=fun _ hp=>sub (Finset.mem_union_right _ hp)
 refine ⟨fun p q h=>h.imp (zcP L p q) (zcP R p q),?_,?_⟩
 · intro p q h
   rcases h with hL | hR
   · exact ⟨L,fun _ hp=>(Finset.mem_inter.mp (left hp)).1,hL⟩
   · exact ⟨R,fun _ hp=>(Finset.mem_inter.mp (right hp)).1,hR⟩
 · obtain ⟨X,Y,nx,ny,cut⟩:=axes
   obtain ⟨X₀,Y₀,nx₀,ny₀,hor₀,ver₀⟩:=zcC hf hg A
   have support (B:Finset Site) (atLeaf:B∈({L,R}:Finset (Finset Site)))
       (inside:B⊆ A) {p q:Site} (h:edge B p q) (outside:¬ edge W p q) :
       usesAxes (X₀∪X) (Y₀∪Y) p q∧Set.uIcc (node f g p) (node f g q)⊆ mosaic f g A:=by
     refine ⟨?_,zcJ hf hg inside h⟩
     obtain ⟨horCut,verCut⟩:=cut B atLeaf
     rcases zcM horCut verCut h with original | cutEdge
     · have atA:=(zcE W A original).resolve_left outside
       exact zaA Finset.subset_union_left Finset.subset_union_left
         (zcS hor₀ ver₀ atA)
     · exact zaA Finset.subset_union_right Finset.subset_union_right cutEdge
   refine ⟨X₀∪X,Y₀∪Y,mosaic f g A,(Finset.card_union_le _ _).trans (by omega),
     (Finset.card_union_le _ _).trans (by omega),safe,?_⟩
   intro p q h outside
   rcases h with hL | hR
   · exact support L (Finset.mem_insert_self _ _) (fun _ hp=>(Finset.mem_inter.mp (left hp)).2) hL outside
   · exact support R (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
       (fun _ hp=>(Finset.mem_inter.mp (right hp)).2) hR outside
lemma zhk {ι:Type} {S:ι→ Segment} {T:Finset ι} {f g:ℤ→ℝ}
   {W A:Finset Site} (hf:StrictMono f) (hg:StrictMono g) (k:ℕ)
   (safe:sparse S T (mosaic f g A)) {p:Site} (mem:p∈W∩A) :
   Network f g W S T k (edge {p}):=by
 let X:Finset ℤ:={p.1,p.1+1}
 let Y:Finset ℤ:={p.2,p.2+1}
 have sizeX:X.card≤ k+3:=(Finset.card_insert_le _ _).trans (by simp)
 have sizeY:Y.card≤ k+3:=(Finset.card_insert_le _ _).trans (by simp)
 have horizontal (q:Site) (h:hor {p} q):q.2∈Y:=by
   simp only [hor,Finset.mem_singleton] at h
   by_cases same:q= p
   · simp [same,Y]
   · have adjacent:(q.1,q.2 - 1)= p:=of_not_not (fun no=>h (iff_of_false same no))
     have eq:q.2= p.2+1:=by have:=congrArg Prod.snd adjacent; dsimp at this; omega
     simp [Y,eq]
 have vertical (q:Site) (h:ver {p} q):q.1∈X:=by
   simp only [ver,Finset.mem_singleton] at h
   by_cases same:q= p
   · simp [same,X]
   · have adjacent:(q.1 - 1,q.2)= p:=of_not_not (fun no=>h (iff_of_false same no))
     have eq:q.1= p.1+1:=by have:=congrArg Prod.fst adjacent; dsimp at this; omega
     simp [X,eq]
 have inW:({p}:Finset Site)⊆ W:=Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp mem).1
 have inA:({p}:Finset Site)⊆ A:=Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp mem).2
 exact ⟨zcP _,fun _ _ he=>⟨{p},inW,he⟩,X,Y,mosaic f g A,sizeX,sizeY,safe,
   fun _ _ he _=>⟨zcS horizontal vertical he,zcJ hf hg inA he⟩⟩
end RP
namespace RP
open RX.CellGrid RX.GridIndex
open scoped Classical
private structure CellBox where
 left:ℤ
 right:ℤ
 bottom:ℤ
 top:ℤ
private def inCellBox (B:CellBox) (p:Site):Prop :=
 B.left≤ p.1∧p.1< B.right∧B.bottom≤ p.2∧p.2< B.top
private noncomputable def boxCells (W:Finset Site) (B:CellBox):Finset Site :=
 W.filter (inCellBox B)
private def axesAdded (W A:Finset Site) (X Y:Finset ℤ):Prop :=
 (∀ p,hor A p→ hor W p∨p.2∈Y)∧(∀ p,ver A p→ ver W p∨p.1∈X)
private lemma zdi (W:Finset Site) (test:Site→ Prop) [DecidablePred test]
   (X Y:Finset ℤ)
   (alongHor:∀ p,p.2∉ Y→(test p↔test (p.1,p.2 - 1)))
   (alongVer:∀ p,p.1∉ X→(test p↔test (p.1 - 1,p.2))) :
   axesAdded W (W.filter test) X Y:=by
 constructor
 · intro p changeEdge
   by_cases axis:p.2∈Y
   · exact Or.inr axis
   · refine Or.inl fun agree=>changeEdge ?_
     simpa only [Finset.mem_filter] using and_congr agree (alongHor p axis)
 · intro p changeEdge
   by_cases axis:p.1∈X
   · exact Or.inr axis
   · refine Or.inl fun agree=>changeEdge ?_
     simpa only [Finset.mem_filter] using and_congr agree (alongVer p axis)
private lemma za8 (W:Finset Site) (B:CellBox) :
   axesAdded W (boxCells W B) {B.left,B.right} {B.bottom,B.top}:=by
 apply zdi
 · intro p missing
   simp only [Finset.mem_insert,Finset.mem_singleton] at missing
   simp only [inCellBox]
   omega
 · intro p missing
   simp only [Finset.mem_insert,Finset.mem_singleton] at missing
   simp only [inCellBox]
   omega
private def cutCoordinate (vertical:Bool) (p:Site):ℤ :=
 if vertical then p.1 else p.2
private def beforeCut (vertical:Bool) (cut:ℤ) (p:Site):Prop :=
 cutCoordinate vertical p< cut
private lemma zcd (A:Finset Site) (vertical:Bool) (cut:ℤ) :
   let test:=beforeCut vertical cut
   let L:=A.filter test
   let R:=A.filter (fun p=>¬ test p)
   ∃ X Y:Finset ℤ,X.card≤1∧Y.card≤1 ∧
     ∀ C∈({L,R}:Finset (Finset Site)),axesAdded A C X Y:=by
 let X:Finset ℤ:=if vertical then {cut} else ∅
 let Y:Finset ℤ:=if vertical then ∅ else {cut}
 let test:=beforeCut vertical cut
 have alongH (p:Site) (hp:p.2∉ Y):test p↔test (p.1,p.2 - 1):=by
   cases vertical
   · simp [Y,test,beforeCut,cutCoordinate] at hp ⊢
     omega
   · simp [test,beforeCut,cutCoordinate]
 have alongV (p:Site) (hp:p.1∉ X):test p↔test (p.1 - 1,p.2):=by
   cases vertical
   · simp [test,beforeCut,cutCoordinate]
   · simp [X,test,beforeCut,cutCoordinate] at hp ⊢
     omega
 refine ⟨X,Y,by cases vertical <;> simp [X],by cases vertical <;> simp [Y],?_⟩
 intro C hC
 rcases Finset.mem_insert.mp hC with rfl | hC
 · exact zdi A test X Y alongH alongV
 · obtain rfl:=Finset.mem_singleton.mp hC
   exact zdi A (fun p=>¬ test p) X Y
     (fun p hp=>not_congr (alongH p hp)) (fun p hp=>not_congr (alongV p hp))
private lemma zbj (W:Finset Site) (B:CellBox) (large:1<(boxCells W B).card) :
   ∃ B₁ B₂:CellBox,
     let A:=boxCells W B
     let L:=boxCells W B₁
     let R:=boxCells W B₂
     L∪R= A∧Disjoint L R∧L.card< A.card∧R.card< A.card ∧
       ∃ X Y:Finset ℤ,X.card≤1∧Y.card≤1 ∧
         ∀ C∈({L,R}:Finset (Finset Site)),axesAdded A C X Y:=by
 let A:=boxCells W B
 obtain ⟨p,hp,q,hq,ne⟩:=Finset.one_lt_card.mp large
 have ordered :
     ∃ (vertical:Bool) (u v:Site),u∈A∧v∈A∧cutCoordinate vertical u< cutCoordinate vertical v:=by
   by_cases same:p.1= q.1
   · have other:p.2≠ q.2:=fun eq=>ne (Prod.ext same eq)
     rcases lt_or_gt_of_ne other with lt | lt
     · exact ⟨false,p,q,hp,hq,lt⟩
     · exact ⟨false,q,p,hq,hp,lt⟩
   · rcases lt_or_gt_of_ne same with lt | lt
     · exact ⟨true,p,q,hp,hq,lt⟩
     · exact ⟨true,q,p,hq,hp,lt⟩
 obtain ⟨vertical,u,v,hu,hv,lt⟩:=ordered
 let cut:=cutCoordinate vertical v
 let test:=beforeCut vertical cut
 let L:=A.filter test
 let R:=A.filter (fun p=>¬ test p)
 have cover:L∪R= A:=Finset.filter_union_filter_not_eq _ _
 have apart:Disjoint L R:=Finset.disjoint_filter_filter_not _ _ _
 have left:L.card< A.card:=Finset.card_lt_card <|
   (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
     ⟨v,hv,fun hit=>(lt_irrefl cut) (Finset.mem_filter.mp hit).2⟩
 have right:R.card< A.card:=Finset.card_lt_card <|
   (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
     ⟨u,hu,fun hit=>(Finset.mem_filter.mp hit).2 lt⟩
 have supports:=zcd A vertical cut
 have atV:inCellBox B v:=(Finset.mem_filter.mp hv).2
 cases vertical with
 | false =>
   let B₁:CellBox:={ B with top:=cut }
   let B₂:CellBox:={ B with bottom:=cut }
   have cutWithin:B.bottom≤ cut∧cut< B.top:=⟨atV.2.2.1,atV.2.2.2⟩
   have eqL:boxCells W B₁= L:=by
     ext p
     simp only [L,A,boxCells,Finset.mem_filter,inCellBox,B₁,test,beforeCut,cutCoordinate,
       Bool.false_eq_true,if_false]
     constructor
     · rintro ⟨mem,xl,xr,yl,yr⟩
       exact ⟨⟨mem,xl,xr,yl,yr.trans cutWithin.2⟩,yr⟩
     · rintro ⟨⟨mem,xl,xr,yl,_⟩,yr⟩
       exact ⟨mem,xl,xr,yl,yr⟩
   have eqR:boxCells W B₂= R:=by
     ext p
     simp only [R,A,boxCells,Finset.mem_filter,inCellBox,B₂,test,beforeCut,cutCoordinate,
       Bool.false_eq_true,if_false]
     constructor
     · rintro ⟨mem,xl,xr,yl,yr⟩
       exact ⟨⟨mem,xl,xr,cutWithin.1.trans yl,yr⟩,not_lt_of_ge yl⟩
     · rintro ⟨⟨mem,xl,xr,_,yr⟩,yl⟩
       exact ⟨mem,xl,xr,le_of_not_gt yl,yr⟩
   exact ⟨B₁,B₂,by rw [eqL,eqR]; exact ⟨cover,apart,left,right,supports⟩⟩
 | true =>
   let B₁:CellBox:={ B with right:=cut }
   let B₂:CellBox:={ B with left:=cut }
   have cutWithin:B.left≤ cut∧cut< B.right:=⟨atV.1,atV.2.1⟩
   have eqL:boxCells W B₁= L:=by
     ext p
     simp only [L,A,boxCells,Finset.mem_filter,inCellBox,B₁,test,beforeCut,cutCoordinate,
       if_true]
     constructor
     · rintro ⟨mem,xl,xr,yl,yr⟩
       exact ⟨⟨mem,xl,xr.trans cutWithin.2,yl,yr⟩,xr⟩
     · rintro ⟨⟨mem,xl,_,yl,yr⟩,xr⟩
       exact ⟨mem,xl,xr,yl,yr⟩
   have eqR:boxCells W B₂= R:=by
     ext p
     simp only [R,A,boxCells,Finset.mem_filter,inCellBox,B₂,test,beforeCut,cutCoordinate,
       if_true]
     constructor
     · rintro ⟨mem,xl,xr,yl,yr⟩
       exact ⟨⟨mem,cutWithin.1.trans xl,xr,yl,yr⟩,not_lt_of_ge xl⟩
     · rintro ⟨⟨mem,_,xr,yl,yr⟩,xl⟩
       exact ⟨mem,le_of_not_gt xl,xr,yl,yr⟩
   exact ⟨B₁,B₂,by rw [eqL,eqR]; exact ⟨cover,apart,left,right,supports⟩⟩
private lemma za9 (W:Finset Site) (nonempty:W.Nonempty) :
   ∃ B:CellBox,boxCells W B= W:=by
 obtain ⟨l,_,lowX⟩:=W.exists_min_image Prod.fst nonempty
 obtain ⟨r,_,highX⟩:=W.exists_max_image Prod.fst nonempty
 obtain ⟨b,_,lowY⟩:=W.exists_min_image Prod.snd nonempty
 obtain ⟨t,_,highY⟩:=W.exists_max_image Prod.snd nonempty
 refine ⟨⟨l.1,r.1+1,b.2,t.2+1⟩,Finset.Subset.antisymm (Finset.filter_subset _ _) ?_⟩
 intro p hp
 have xTop:p.1< r.1+1:=by have:=highX p hp; omega
 have yTop:p.2< t.2+1:=by have:=highY p hp; omega
 exact Finset.mem_filter.mpr ⟨hp,lowX p hp,xTop,lowY p hp,yTop⟩
private lemma zhT (a b:ℤ):({a,b}:Finset ℤ).card≤2 :=
 (Finset.card_insert_le _ _).trans (by simp)
private lemma za2 (W:Finset Site) (P:Finset Site→ Prop)
   (small:∀ A⊆ W,A.card≤1→ P A)
   (step:∀ A⊆ W,
     (∃ X Y:Finset ℤ,X.card≤2∧Y.card≤2∧axesAdded W A X Y) →
     ∀ L R:Finset Site,L∪R= A→ Disjoint L R →
     (∃ X Y:Finset ℤ,X.card≤1∧Y.card≤1 ∧
       ∀ B∈({L,R}:Finset (Finset Site)),axesAdded A B X Y) →
     P L→ P R→ P A):P W:=by
 by_cases ne:W.Nonempty
 · obtain ⟨B,all⟩:=za9 W ne
   have recurse (A:Finset Site):(∃ B,boxCells W B= A)→ P A:=by
     induction A using (measure Finset.card).wf.induction with
     | h A ih =>
       rintro ⟨B,rfl⟩
       have sub:boxCells W B⊆ W:=Finset.filter_subset _ _
       by_cases few:(boxCells W B).card≤1
       · exact small _ sub few
       · obtain ⟨B₁,B₂,cover,separate,left,right,cut⟩:=zbj W B (by omega)
         exact step _ sub ⟨_,_,zhT _ _,zhT _ _,za8 W B⟩
           _ _ cover separate cut (ih _ left ⟨B₁,rfl⟩) (ih _ right ⟨B₂,rfl⟩)
   exact recurse W ⟨B,all⟩
 · have empty:=Finset.not_nonempty_iff_eq_empty.mp ne
   exact small W Finset.Subset.rfl (by simp [empty])
lemma za1 (W:Finset Site) (P:Finset Site→ Prop)
   (small:∀ A⊆ W,A.card≤1→ P A)
   (step:∀ A⊆ W,∀ L R:Finset Site,L∪R= A→ Disjoint L R →
     (∃ X Y:Finset ℤ,X.card≤3∧Y.card≤3 ∧
       ∀ B∈({L,R}:Finset (Finset Site)),
         (∀ p,hor B p→ hor W p∨p.2∈Y)∧(∀ p,ver B p→ ver W p∨p.1∈X)) →
     P L→ P R→ P A):P W:=by
 apply za2 W P small
 rintro A sub ⟨X,Y,nx,ny,horizontal,vertical⟩ L R cover apart
   ⟨U,V,nu,nv,cut⟩ left right
 apply step A sub L R cover apart _ left right
 refine ⟨X∪U,Y∪V,(Finset.card_union_le _ _).trans (by omega),
   (Finset.card_union_le _ _).trans (by omega),?_⟩
 intro B hB
 obtain ⟨h,v⟩:=cut B hB
 refine ⟨fun p edge=>?_,fun p edge=>?_⟩
 · rcases h p edge with old | cutEdge
   · exact (horizontal p old).imp_right (Finset.mem_union_left _)
   · exact Or.inr (Finset.mem_union_right _ cutEdge)
 · rcases v p edge with old | cutEdge
   · exact (vertical p old).imp_right (Finset.mem_union_left _)
   · exact Or.inr (Finset.mem_union_right _ cutEdge)
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
open RX.GridIndex RX.IndexTree RX.GridNetwork
open RX.Spines RX.SegmentTrees
variable {ι:Type} {S:ι→ Segment} {T:Finset ι} {W:Finset Site} {k:ℕ}
 {f g:ℤ→ℝ} {U:Region→ Finset Site} {fixed:Site→ Prop} {label:Site→ Color}
 {F:Region} {L:Set Region}
lemma zeB (hf:StrictMono f) (hg:StrictMono g) (flat:cellClose W fixed label)
   (small:∀ G,Network f g W S T k G→ allShort G fixed label) (A:Finset Site)
   (cost:sides (mosaic f g A)≤ k) (safe:sparse S T (mosaic f g A)) :
   ∀ c,compatible (edge (W∩A)) fixed label c→ circulation (W∩A) c=0:=by
 apply za1 (W∩A) (fun B =>
   ∀ c,compatible (edge B) fixed label c→ circulation B c=0)
 · intro B sub sz
   rcases B.eq_empty_or_nonempty with rfl | ne
   · simp [circulation]
   obtain ⟨p,rfl⟩:=Finset.card_eq_one.mp (sz.antisymm (Finset.card_pos.mpr ne))
   have mem:=sub (Finset.mem_singleton_self p)
   exact fun _ hc=>zd8 p (flat p (Finset.mem_inter.mp mem).1)
     (small _ (zhk hf hg k safe mem)) hc
 · intro B sub L R eq apart axes left right c hc
   subst B
   exact zec apart (small _ (zez hf hg cost safe sub axes)) hc left right
lemma zhM (hf:StrictMono f) (hg:StrictMono g) (flat:cellClose W fixed label)
   (small:∀ G,Network f g W S T k G→ allShort G fixed label)
   (tree:GridTree f g U k F L)
   (safe:∀ i∈T,∀ x∈points (S i),∀ K∈L,x∈K→ x∈interior K)
   (leaf:∀ K∈L,sparse S T K) :
   ∀ c,compatible (edge (W∩U F)) fixed label c→ circulation (W∩U F) c=0:=by
 induction tree with
 | leaf P reg budget grid =>
   exact zeB hf hg flat small _ (by rwa [grid]) (by rw [grid]; exact leaf P rfl)
 | split P J Y reg ne cover apart budget grid below ih =>
   obtain ⟨parts,dis⟩:=zdK hf hg grid (fun Q hQ=>(zdP (below Q hQ)).2.2)
     cover apart
   have eq:W∩U P= J.biUnion (fun Q=>W∩U Q):=by
     rw [←parts]
     ext x
     simp only [Finset.mem_inter,Finset.mem_biUnion]
     exact ⟨fun ⟨hw,Q,hQ,hx⟩=>⟨Q,hQ,hw,hx⟩,fun ⟨Q,hQ,hw,hx⟩=>⟨hw,Q,hQ,hx⟩⟩
   have net:=zhq hf hg W apart below ((Nat.le_add_left _ _).trans budget) safe
   rw [eq]
   intro c hc
   apply zeb J (fun Q=>W∩U Q) _ (small _ net) hc
   · intro Q hQ
     exact ih Q hQ (fun i hi x hx K hK=>safe i hi x hx K (Set.mem_iUnion₂.mpr ⟨Q,hQ,hK⟩))
       (fun K hK=>leaf K (Set.mem_iUnion₂.mpr ⟨Q,hQ,hK⟩))
   · intro Q hQ R hR neq
     exact (dis hQ hR neq).mono Finset.inter_subset_right Finset.inter_subset_right
lemma zia (hf:StrictMono f) (hg:StrictMono g)
   (tree:GridTree f g U k F L) (leaf:ι→ Region)
   (inj:Set.InjOn leaf (T:Set ι))
   (iso:∀ i∈T,leaf i∈L∧points (S i)⊆ interior (leaf i))
   (sub:W⊆ U F) (flat:cellClose W fixed label)
   (onRim:∀ x y,edge W x y→ fixed x∧fixed y)
   (short:∀ x y,edge W x y→ near (label x) (label y))
   (degree:circulation W label≠0) :
   ∃ G,Network f g W S T k G∧¬allShort G fixed label:=by
 by_contra! small
 have safe:∀ i∈T,∀ x∈points (S i),∀ K∈L,x∈K→ x∈interior K :=
   fun i hi _ hx=>zeo (zdO tree) (iso i hi).1 ((iso i hi).2 hx)
 have single:∀ K∈L,sparse S T K:=by
   intro K hK
   have owner (i:ι) (hi:i∈T) (hit:(K∩points (S i)).Nonempty):K= leaf i:=by
     obtain ⟨x,hx,rep⟩:=hit
     by_contra other
     exact Set.disjoint_left.mp ((zhK (zdO tree)).2 hK (iso i hi).1 other)
       (safe i hi x rep K hK hx) ((iso i hi).2 rep)
   apply Finset.card_le_one_iff.mpr
   intro i j hi hj
   obtain ⟨mi,xi⟩:=Finset.mem_filter.mp hi
   obtain ⟨mj,xj⟩:=Finset.mem_filter.mp hj
   exact inj mi mj ((owner i mi xi).symm.trans (owner j mj xj))
 have zero:=zhM hf hg flat small tree safe single label
 rw [Finset.inter_eq_left.mpr sub] at zero
 exact degree (zero ⟨fun _ _=>rfl,fun x y e =>
   ⟨short x y e,fun off=>(off (onRim x y e).1).elim⟩⟩)
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open scoped Classical
private lemma zdq {P:Region} (closed:IsClosed P) {f:ℝ→ Point}
   (cont:Continuous f) {a b:ℝ} (start:f a∈P)
   (hit:∃ y∈Set.Icc a b,f y∉ P) :
   ∃ z∈Set.Icc a b,f z∈frontier P∧∀ y∈Set.Icc a z,f y∈P:=by
 let E:={y∈Set.Icc a b | f y∉ P}
 let z:=sInf E
 have ne:E.Nonempty:=hit
 have bounded:BddBelow E:=⟨a,fun _ hy=>hy.1.1⟩
 obtain ⟨y,hy⟩:=hit
 have az:a≤ z:=le_csInf ne fun _ hy=>hy.1.1
 have zb:z≤ b:=(csInf_le bounded hy).trans hy.1.2
 have out:f z∉ interior P:=by
   have avoid:E⊆ f ⁻¹' (interior P)ᶜ :=
     fun _ hy h=>hy.2 (interior_subset h)
   exact closure_minimal avoid (isOpen_interior.isClosed_compl.preimage cont)
     (csInf_mem_closure ne bounded)
 have before {t:ℝ} (atA:a≤ t) (atZ:t< z):f t∈P:=by
   by_contra outside
   have bad:t∈E:=⟨⟨atA,atZ.le.trans zb⟩,outside⟩
   exact atZ.not_ge (csInf_le bounded bad)
 have on:f z∈P:=by
   rcases az.eq_or_lt with eq | lt
   · exact eq ▸ start
   have cover:Set.Ioo a z⊆ f ⁻¹' P:=fun _ ht=>before ht.1.le ht.2
   have mem:z∈closure (Set.Ioo a z):=by
     rw [closure_Ioo lt.ne]
     exact ⟨az,le_rfl⟩
   exact closure_minimal cover (closed.preimage cont) mem
 refine ⟨z,⟨az,zb⟩,⟨subset_closure on,out⟩,fun t ht=>?_⟩
 rcases ht.2.eq_or_lt with rfl | h
 · exact on
 · exact before ht.1 h
private lemma zdt {P:Region} (closed:IsClosed P) {f:ℝ→ Point}
   (cont:Continuous f) {a b:ℝ} (start:f a∈P)
   (hit:∃ y∈Set.uIcc a b,f y∉ P) :
   ∃ z∈Set.uIcc a b,f z∈frontier P∧∀ y∈Set.uIcc a z,f y∈P:=by
 by_cases order:a≤ b
 · rw [Set.uIcc_of_le order] at hit ⊢
   obtain ⟨z,hz,on,before⟩:=zdq closed cont start hit
   exact ⟨z,hz,on,by rwa [Set.uIcc_of_le hz.1]⟩
 have ba:=(lt_of_not_ge order).le
 let g:ℝ→ Point:=fun y=>f (-y)
 have negative:∃ y∈Set.Icc (-a) (-b),g y∉ P:=by
   obtain ⟨y,hy,out⟩:=hit
   rw [Set.uIcc_of_ge ba] at hy
   exact ⟨-y,⟨neg_le_neg hy.2,neg_le_neg hy.1⟩,by simpa [g]⟩
 have begin:g (-a)∈P:=by simpa [g] using start
 obtain ⟨z,hz,on,before⟩:=zdq closed (cont.comp continuous_neg) begin negative
 have hza: -z≤ a:=neg_le.mp hz.1
 rw [Set.uIcc_of_ge ba]
 refine ⟨-z,⟨le_neg.mp hz.2,hza⟩,by simpa [g] using on,?_⟩
 rw [Set.uIcc_of_ge hza]
 intro y hy
 simpa [g] using before (-y) ⟨neg_le_neg hy.2,neg_le.mpr hy.1⟩
private def axisLine (v:Bool) (h t:ℝ):Point:=if v then (h,t) else (t,h)
private lemma zaF (v:Bool) (h:ℝ):Continuous (axisLine v h):=by
 unfold axisLine
 split <;> fun_prop
private lemma zaM (v:Bool) (h a b:ℝ) :
   Set.uIcc (axisLine v h a) (axisLine v h b)= axisLine v h '' Set.uIcc a b:=by
 wlog hab:a≤ b generalizing a b
 · rw [Set.uIcc_comm a b,Set.uIcc_comm (axisLine v h a)]
   exact this b a (lt_of_not_ge hab).le
 have axisLe:axisLine v h a≤ axisLine v h b:=by
   cases v
   · exact ⟨hab,le_rfl⟩
   · exact ⟨le_rfl,hab⟩
 rw [Set.uIcc_of_le axisLe,Set.uIcc_of_le hab]
 ext ⟨x,y⟩
 cases v
 · change ((a≤ x∧h≤ y)∧(x≤ b∧y≤ h)) ↔
     (∃ z∈Set.Icc a b,(z,h)=(x,y))
   constructor
   · rintro ⟨⟨ax,hy⟩,⟨xb,yh⟩⟩
     exact ⟨x,⟨ax,xb⟩,Prod.ext rfl (le_antisymm hy yh)⟩
   · rintro ⟨z,hz,eq⟩
     obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
     exact ⟨⟨hz.1,le_rfl⟩,⟨hz.2,le_rfl⟩⟩
 · change ((h≤ x∧a≤ y)∧(x≤ h∧y≤ b)) ↔
     (∃ z∈Set.Icc a b,(h,z)=(x,y))
   constructor
   · rintro ⟨⟨hx,ay⟩,⟨xh,yb⟩⟩
     exact ⟨y,⟨ay,yb⟩,Prod.ext (le_antisymm hx xh) rfl⟩
   · rintro ⟨z,hz,eq⟩
     obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
     exact ⟨⟨le_rfl,hz.1⟩,⟨le_rfl,hz.2⟩⟩
private lemma zdp {P:Region} (closed:IsClosed P) (v:Bool) (h:ℝ)
   {a b:ℝ} (begin:axisLine v h a∈P)
   (bad:¬ Set.uIcc (axisLine v h a) (axisLine v h b)⊆ P) :
   ∃ z∈Set.uIcc a b,axisLine v h z∈frontier P ∧
     Set.uIcc (axisLine v h a) (axisLine v h z)⊆ P:=by
 rw [zaM] at bad
 obtain ⟨x,⟨y,hy,rfl⟩,out⟩:=Set.not_subset.mp bad
 obtain ⟨z,hz,front,sub⟩:=zdt closed (zaF v h) begin ⟨y,hy,out⟩
 refine ⟨z,hz,front,?_⟩
 rw [zaM]
 rintro _ ⟨y,hy,rfl⟩
 exact sub y hy
private lemma zbf {Q:Box ℝ} {x y:Point} (hx:x∈boxSet Q) (hy:y∈boxSet Q) :
   Set.uIcc x y⊆ boxSet Q:=by
 have eq:boxSet Q= Set.Icc (Q.x.lo,Q.y.lo) (Q.x.hi,Q.y.hi):=by
   ext z
   exact ⟨fun h=>⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩,
     fun h=>⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩⟩
 rw [eq] at hx hy ⊢
 exact Set.uIcc_subset_Icc hx hy
lemma zgQ {P:Region} {Q:Box ℝ} (reg:IsRegion P)
   (contact:(boxSet Q∩frontier P).Nonempty) {p:Point} (hp:p∈P∩boxSet Q) :
   ∃ m q:Point,q∈frontier P∧q∈boxSet Q ∧
     (p.1= m.1∨p.2= m.2)∧(m.1= q.1∨m.2= q.2) ∧
     Set.uIcc p m⊆ P∩boxSet Q∧Set.uIcc m q⊆ P∩boxSet Q:=by
 obtain ⟨q,hQ,hq⟩:=contact
 have closed:=zgp reg
 let h:=axisLine false p.2
 let v:=axisLine true q.1
 have startH:h p.1= p:=rfl
 have endV:v q.2= q:=rfl
 have hbox:h q.1∈boxSet Q:=⟨hQ.1,hp.2.2⟩
 have vbox:v p.2∈boxSet Q:=hbox
 have firstBox:Set.uIcc p (h q.1)⊆ boxSet Q:=zbf hp.2 hbox
 have lastBox:Set.uIcc (v p.2) q⊆ boxSet Q:=zbf vbox hQ
 by_cases horizontal:Set.uIcc p (h q.1)⊆ P
 · have mP:v p.2∈P:=horizontal Set.right_mem_uIcc
   have first:=Set.subset_inter horizontal firstBox
   by_cases vertical:Set.uIcc (v p.2) q⊆ P
   · exact ⟨v p.2,q,hq,hQ,Or.inr rfl,Or.inl rfl,first,Set.subset_inter vertical lastBox⟩
   · have bad:¬ Set.uIcc (v p.2) (v q.2)⊆ P:=vertical
     obtain ⟨y,hy,on,sub⟩:=zdp closed true q.1 mP bad
     have inQ:v y∈boxSet Q:=lastBox (by
       rw [←endV,zaM]
       exact ⟨y,hy,rfl⟩)
     exact ⟨v p.2,v y,on,inQ,Or.inr rfl,Or.inl rfl,first,
       Set.subset_inter sub (zbf vbox inQ)⟩
 · have begin:h p.1∈P:=hp.1
   have bad:¬ Set.uIcc (h p.1) (h q.1)⊆ P:=horizontal
   obtain ⟨x,hx,on,sub⟩:=zdp closed false p.2 begin bad
   have inQ:h x∈boxSet Q:=firstBox (by
     rw [←startH,zaM]
     exact ⟨x,hx,rfl⟩)
   have stay:Set.uIcc p p⊆ P∩boxSet Q:=by simpa using hp
   exact ⟨p,h x,on,inQ,Or.inl rfl,Or.inr rfl,stay,Set.subset_inter sub (zbf hp.2 inQ)⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.LinkChains RX.Shells RX.DiskCuts RX.Guides
open scoped Classical
variable {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n} {F P:Region}
variable {Q:Fin n→ Box ℝ}
private lemma zgY (h:ShellFamily R V F Q) {i j:Fin n} (hi:i∈V)
   (hj:j∈V) {p:Point} (pi:p∈boxSet (Q i)) (pj:p∈boxSet (Q j)):i= j:=by
 by_contra diff
 exact Set.disjoint_left.mp (h.separate hi hj diff) pi pj
private lemma zhe {i:Fin n} (fit:boxSet (Q i)⊆ P) {p:Point}
   (hp:p∈boxSet (Q i)) (rim:p∈frontier P):p∈frontier (boxSet (Q i)) :=
 ⟨subset_closure hp,fun inside=>rim.2 (interior_mono fit inside)⟩
private lemma zfL (h:ShellFamily R V F Q) (sub:X⊆ V)
   {i:Fin n} (hi:i∈X) (fit:boxSet (Q i)⊆ P) {p q:Point}
   (hp:p∈frontier (boxSet (Q i))) (hq:q∈frontier (boxSet (Q i))) :
   reaches (freePart P X Q) 4 p q:=by
 have route:frontier (boxSet (Q i))⊆ freePart P X Q:=by
   intro z hz
   have closed:IsClosed (boxSet (Q i)):=isClosed_Icc.prod isClosed_Icc
   have hz':z∈boxSet (Q i):=closed.closure_eq ▸ hz.1
   refine ⟨fit hz',?_⟩
   intro hit
   obtain ⟨j,hj,inside⟩:=Set.mem_iUnion₂.mp hit
   have eq:=zgY h (sub hi) (sub hj) hz' (interior_subset inside)
   exact hz.2 (eq.symm ▸ inside)
 obtain ⟨a,b,c,paAxis,pa,abAxis,ab,bcAxis,bc,cqAxis,cq⟩:=zfM (h.size i) hp hq
 let path:ℕ→ Point
   | 0=>p
   | 1=>a
   | 2=>b
   | 3=>c
   | _=>q
 refine ⟨4,le_rfl,path,?_,rfl,rfl⟩
 intro j hj
 have cases:j=0∨j=1∨j=2∨j=3:=by omega
 rcases cases with rfl | rfl | rfl | rfl
 · exact ⟨paAxis,pa.trans route⟩
 · exact ⟨abAxis,ab.trans route⟩
 · exact ⟨bcAxis,bc.trans route⟩
 · exact ⟨cqAxis,cq.trans route⟩
lemma zfJ (h:ShellFamily R V F Q) (_reg:IsRegion P) (sub:X⊆ V)
   (fit:∀ i∈X,boxSet (Q i)⊆ P) {i:Fin n} (hi:i∈X) {p q:Point}
   (hp:p∈boxSet (Q i)∩frontier P) (hq:q∈boxSet (Q i)∩frontier P) :
   reaches (freePart P X Q) 4 p q :=
 zfL h sub hi (fit i hi) (zhe (fit i hi) hp.1 hp.2)
   (zhe (fit i hi) hq.1 hq.2)
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Regions
open RX.CellGrid RX.GridIndex RX.Shells
open RX.Guides RX.LinkChains
lemma zht {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (W:Finset Site) (p:Site) :
   boxSet (square f g p)⊆ mosaic f g W ∨
     Disjoint (boxSet (square f g p)) (interior (mosaic f g W)):=by
 by_cases member:p∈W
 · exact Or.inl (fun x hx=>Set.mem_iUnion₂.mpr ⟨p,member,hx⟩)
 · exact Or.inr (Set.disjoint_left.mpr fun x onCell inside =>
     member (zd7 hf hg inside onCell))
lemma zdT {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n} {F P:Region}
   {Q:Fin n→ Box ℝ} {y:Point→ Point} {c:Point→ Color}
   (h:ShellFamily R V F Q) (reg:IsRegion P) (sub:X⊆ V)
   (fit:∀ i∈X,boxSet (Q i)⊆ P) (guide:Guide P V X Q y)
   (short:shortRoutes P X Q c) {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (grid:∀ i∈X,∃ W,mosaic f g W= boxSet (Q i)) {p:Site}
   (cell:boxSet (square f g p)⊆ P) {u v:Point}
   (hu:u∈boxSet (square f g p)∩marked P V Q)
   (hv:v∈boxSet (square f g p)∩marked P V Q) :
   near (c (y u)) (c (y v)):=by
 have uBoundary:y u∈frontier P:=guide.target u ⟨cell hu.1,hu.2⟩
 have vBoundary:y v∈frontier P:=guide.target v ⟨cell hv.1,hv.2⟩
 by_cases shell:∃ i∈X,boxSet (square f g p)⊆ boxSet (Q i)
 · obtain ⟨i,hi,within⟩:=shell
   have uShell:y u∈boxSet (Q i):=guide.shell i hi u ⟨within hu.1,hu.2⟩
   have vShell:y v∈boxSet (Q i):=guide.shell i hi v ⟨within hv.1,hv.2⟩
   have path:=zfJ h reg sub fit hi
     (show y u∈boxSet (Q i)∩frontier P from ⟨uShell,uBoundary⟩)
     (show y v∈boxSet (Q i)∩frontier P from ⟨vShell,vBoundary⟩)
   exact short _ uBoundary _ vBoundary (zgf path (by decide))
 · have freeCell:boxSet (square f g p)⊆ freePart P X Q:=by
     intro x hx
     refine ⟨cell hx,?_⟩
     intro inShell
     obtain ⟨i,hi,inner⟩:=Set.mem_iUnion₂.mp inShell
     obtain ⟨W,eq⟩:=grid i hi
     rcases zht hf hg W p with included | avoids
     · exact shell ⟨i,hi,eq ▸ included⟩
     · exact Set.disjoint_left.mp avoids hx (eq.symm ▸ inner)
   have uLeg:=guide.approach u ⟨freeCell hu.1,hu.2⟩
   have vLeg:=guide.approach v ⟨freeCell hv.1,hv.2⟩
   have connect:=zge freeCell hu.1 hv.1
   exact short _ uBoundary _ vBoundary
     (zgj (zgj (zgg uLeg) connect) vLeg)
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.LinkChains RX.Shells RX.DiskCuts RX.Guides
open scoped Classical
variable {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n} {F P:Region}
variable {Q:Fin n→ Box ℝ}
private lemma zgI (h:ShellFamily R V F Q) {i j:Fin n} (hi:i∈V)
   (hj:j∈V) {p:Point} (pi:p∈boxSet (Q i)) (pj:p∈boxSet (Q j)):i= j:=by
 by_contra different
 exact Set.disjoint_left.mp (h.separate hi hj different) pi pj
private lemma zfl {P:Region} {Q:Box ℝ} (closed:IsClosed P)
   (hit:(P∩boxSet Q).Nonempty) (outside:¬ boxSet Q⊆ interior P) :
   (boxSet Q∩frontier P).Nonempty:=by
 by_contra no
 have cover:boxSet Q⊆ interior P∪Pᶜ:=by
   intro z hz
   by_cases inside:z∈P
   · left
     by_contra boundary
     exact no ⟨z,hz,subset_closure inside,boundary⟩
   · exact Or.inr inside
 have dis:Disjoint (interior P) Pᶜ :=
   Set.disjoint_left.mpr fun _ a b=>b (interior_subset a)
 have connected:IsPreconnected (boxSet Q):=isPreconnected_Icc.prod isPreconnected_Icc
 rcases IsPreconnected.subset_or_subset isOpen_interior closed.isOpen_compl dis cover connected
   with within | away
 · exact outside within
 · obtain ⟨z,memP,memQ⟩:=hit
   exact away memQ memP
private lemma zeW (h:ShellFamily R V F Q) (reg:IsRegion P) (sub:X⊆ V)
   (fit:∀ i∈X,boxSet (Q i)⊆ P) {i:Fin n} (hi:i∈V) (old:i∉ fresh V Q P)
   {p:Point} (mem:p∈P∩boxSet (Q i)) :
   ∃ y∈frontier P,y∈boxSet (Q i) ∧
     (p∈freePart P X Q→ reaches (freePart P X Q∩marked P V Q) 4 p y):=by
 have contact:(boxSet (Q i)∩frontier P).Nonempty :=
   zfl (zgp reg) ⟨p,mem⟩
     (fun placed=>old (Finset.mem_filter.mpr ⟨hi,placed⟩))
 obtain ⟨m,y,yRim,yBox,pmAxis,myAxis,pm,my⟩:=zgQ reg contact mem
 have markedBox:boxSet (Q i)⊆ marked P V Q:=fun z hz =>
   Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,old⟩,hz⟩)
 have safe {z:Point} (inBox:z∈boxSet (Q i))
     (own:i∉ X∨z∉ interior (boxSet (Q i))) :
     z∉⋃ j∈X,interior (boxSet (Q j)):=by
   intro forbidden
   obtain ⟨j,hj,inside⟩:=Set.mem_iUnion₂.mp forbidden
   have eq:=zgI h hi (sub hj) inBox (interior_subset inside)
   subst j
   exact own.elim (fun notCurrent=>notCurrent hj) (fun notInside=>notInside inside)
 refine ⟨y,yRim,yBox,fun pFree=>?_⟩
 by_cases current:i∈X
 · have pSide:p∈frontier (boxSet (Q i)):=⟨subset_closure mem.2,
     fun inside=>pFree.2 (Set.mem_iUnion₂.mpr ⟨i,current,inside⟩)⟩
   have ySide:y∈frontier (boxSet (Q i)) :=
     ⟨subset_closure yBox,fun inside=>yRim.2 (interior_mono (fit i current) inside)⟩
   have useSide:frontier (boxSet (Q i))⊆ freePart P X Q∩marked P V Q:=by
     intro z hz
     have closed:IsClosed (boxSet (Q i)):=isClosed_Icc.prod isClosed_Icc
     have inBox:z∈boxSet (Q i):=closed.closure_eq ▸ hz.1
     exact ⟨⟨fit i current inBox,safe inBox (Or.inr hz.2)⟩,markedBox inBox⟩
   obtain ⟨a,b,c,paAxis,pa,abAxis,ab,bcAxis,bc,cyAxis,cy⟩ :=
     zfM (h.size i) pSide ySide
   let path:ℕ→ Point
     | 0=>p
     | 1=>a
     | 2=>b
     | 3=>c
     | _=>y
   refine ⟨4,le_rfl,path,?_,rfl,rfl⟩
   intro j hj
   have cases:j=0∨j=1∨j=2∨j=3:=by omega
   rcases cases with rfl | rfl | rfl | rfl
   · exact ⟨paAxis,pa.trans useSide⟩
   · exact ⟨abAxis,ab.trans useSide⟩
   · exact ⟨bcAxis,bc.trans useSide⟩
   · exact ⟨cyAxis,cy.trans useSide⟩
 · have useShell:P∩boxSet (Q i)⊆ freePart P X Q∩marked P V Q :=
     fun _ hz=>⟨⟨hz.1,safe hz.2 (Or.inl current)⟩,markedBox hz.2⟩
   let path:ℕ→ Point
     | 0=>p
     | 1=>m
     | _=>y
   refine ⟨2,by decide,path,?_,rfl,rfl⟩
   intro j hj
   have cases:j=0∨j=1:=by omega
   rcases cases with rfl | rfl
   · exact ⟨pmAxis,pm.trans useShell⟩
   · exact ⟨myAxis,my.trans useShell⟩
lemma zeV (h:ShellFamily R V F Q) (reg:IsRegion P) (sub:X⊆ V)
   (fit:∀ i∈X,boxSet (Q i)⊆ P) :
   ∃ y,Guide P V X Q y∧∀ p∈freePart P X Q∩marked P V Q,
     reaches (freePart P X Q∩marked P V Q) 4 p (y p):=by
 have each (p:Point):∃ y:Point,
     (p∈frontier P→ y= p) ∧
     (p∈P∩marked P V Q→ y∈frontier P) ∧
     (p∈freePart P X Q∩marked P V Q→ reaches (freePart P X Q∩marked P V Q) 4 p y) ∧
     (∀ i∈X,p∈boxSet (Q i)∩marked P V Q→ y∈boxSet (Q i)):=by
   by_cases atRim:p∈frontier P
   · refine ⟨p,fun _=>rfl,fun _=>atRim,?_,fun _ _ hp=>hp.1⟩
     intro _
     exact ⟨0,by decide,fun _=>p,by simp [axisChain],rfl,rfl⟩
   by_cases domain:p∈P∩marked P V Q
   · have onShell:p∈⋃ i∈V \ fresh V Q P,boxSet (Q i):=domain.2.resolve_left atRim
     obtain ⟨i,hi,pBox⟩:=Set.mem_iUnion₂.mp onShell
     obtain ⟨iV,old⟩:=Finset.mem_sdiff.mp hi
     obtain ⟨q,qRim,qBox,route⟩:=zeW h reg sub fit iV old ⟨domain.1,pBox⟩
     refine ⟨q,fun hRim=>(atRim hRim).elim,fun _=>qRim,fun hp=>route hp.1,?_⟩
     intro j hj jp
     exact zgI h iV (sub hj) pBox jp.1 ▸ qBox
   · exact ⟨p,fun _=>rfl,fun hp=>(domain hp).elim,
       fun hp=>(domain ⟨hp.1.1,hp.2⟩).elim,fun _ _ hp=>hp.1⟩
 choose y hy using each
 refine ⟨y,⟨fun p=>(hy p).1,fun p=>(hy p).2.1,?_,
   fun i hi p=>(hy p).2.2.2 i hi⟩,fun p=>(hy p).2.2.1⟩
 intro p hp
 obtain ⟨k,hk,route,links,start,finish⟩:=(hy p).2.2.1 hp
 exact ⟨k,hk,route,fun j hj=>⟨(links j hj).1,(links j hj).2.trans Set.inter_subset_left⟩,
   start,finish⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.CellGrid RX.GridIndex RX.Shells RX.Guides
open scoped Classical
private lemma zd1 {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (p:Site) (up:Bool) :
   Set.uIcc (node f g p) (node f g (east p))⊆ boxSet (square f g (incident p true up)):=by
 rw [zdX hf]
 rintro ⟨x,y⟩ ⟨hx,hy⟩
 obtain rfl:=Set.mem_singleton_iff.mp hy
 refine ⟨hx,hg.monotone ?_,hg.monotone ?_⟩
 · change (if up then p.2 else p.2-1)≤ p.2
   split <;> omega
 · change p.2≤(if up then p.2 else p.2-1)+1
   split <;> omega
private lemma zh1 {f g:ℤ→ℝ} (hf:StrictMono f) (hg:StrictMono g)
   (p:Site) (right:Bool) :
   Set.uIcc (node f g p) (node f g (north p))⊆ boxSet (square f g (incident p right true)):=by
 rw [zhX hg]
 rintro ⟨x,y⟩ ⟨hx,hy⟩
 obtain rfl:=Set.mem_singleton_iff.mp hx
 refine ⟨⟨hf.monotone ?_,hf.monotone ?_⟩,hy⟩
 · change (if right then p.1 else p.1-1)≤ p.1
   split <;> omega
 · change p.1≤(if right then p.1 else p.1-1)+1
   split <;> omega
private lemma zcm {a b:Prop} (diff:¬ (a↔b)):a∨b:=by
 by_contra! both
 exact diff (iff_of_false both.1 both.2)
lemma zfd {A W:Finset Site} {x y:Site} {f g:ℤ→ℝ}
   (hf:StrictMono f) (hg:StrictMono g) (sub:A⊆ W) (e:edge A x y) :
   neighbor x y∧∃ p∈W,Set.uIcc (node f g x) (node f g y)⊆ boxSet (square f g p):=by
 have horizontal (p:Site) (h:hor A p) :
     ∃ q∈W,Set.uIcc (node f g p) (node f g (east p))⊆ boxSet (square f g q):=by
   rcases zcm h with up | down
   · exact ⟨p,sub up,zd1 hf hg p true⟩
   · exact ⟨(p.1,p.2-1),sub down,zd1 hf hg p false⟩
 have vertical (p:Site) (h:ver A p) :
     ∃ q∈W,Set.uIcc (node f g p) (node f g (north p))⊆ boxSet (square f g q):=by
   rcases zcm h with right | left
   · exact ⟨p,sub right,zh1 hf hg p true⟩
   · exact ⟨(p.1-1,p.2),sub left,zh1 hf hg p false⟩
 rcases e with ⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨p,rfl⟩
 · exact ⟨Or.inl rfl,horizontal x p⟩
 · exact ⟨Or.inr (Or.inr (Or.inl rfl)),by simpa only [Set.uIcc_comm] using horizontal y p⟩
 · exact ⟨Or.inr (Or.inl rfl),vertical x p⟩
 · exact ⟨Or.inr (Or.inr (Or.inr rfl)),by simpa only [Set.uIcc_comm] using vertical y p⟩
private lemma zef {A:Finset Site} {x y:Site} {f g:ℤ→ℝ}
   (hf:StrictMono f) (hg:StrictMono g) (adj:neighbor x y)
   (inner:node f g x∈interior (mosaic f g A)) :
   node f g y∈mosaic f g A:=by
 have cells:=(zdS hf hg A x).mp inner
 rcases adj with eastward | northward | westward | southward
 · subst y
   exact Set.mem_iUnion₂.mpr ⟨x,cells true true,zd1 hf hg x true Set.right_mem_uIcc⟩
 · subst y
   exact Set.mem_iUnion₂.mpr ⟨x,cells true true,zh1 hf hg x true Set.right_mem_uIcc⟩
 · subst x
   have cell:y∈A:=by
     have eq:incident (east y) false true= y:=by rw [incident,east]; simp
     exact eq ▸ cells false true
   exact Set.mem_iUnion₂.mpr ⟨y,cell,zd1 hf hg y true Set.left_mem_uIcc⟩
 · subst x
   have cell:y∈A:=by
     have eq:incident (north y) true false= y:=by rw [incident,north]; simp
     exact eq ▸ cells true false
   exact Set.mem_iUnion₂.mpr ⟨y,cell,zh1 hf hg y true Set.left_mem_uIcc⟩
lemma zdz {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n}
   {F P:Region} {Q:Fin n→ Box ℝ} {x y:Site} {f g:ℤ→ℝ}
   (hf:StrictMono f) (hg:StrictMono g) (h:ShellFamily R V F Q) (_reg:IsRegion P)
   (fit:∀ i∈X,boxSet (Q i)⊆ P) (sub:X⊆ V)
   (grid:∀ i∈X,∃ A,mosaic f g A= boxSet (Q i))
   (adj:neighbor x y) (inside:node f g x∈P)
   (mark:node f g x∈marked P V Q) (out:node f g y∉ marked P V Q) :
   node f g x∈freePart P X Q:=by
 refine ⟨inside,?_⟩
 intro occupied
 obtain ⟨i,hi,inner⟩:=Set.mem_iUnion₂.mp occupied
 have notRim:node f g x∉ frontier P :=
   fun rim=>rim.2 (interior_mono (fit i hi) inner)
 obtain ⟨j,hj,onJ⟩:=Set.mem_iUnion₂.mp (mark.resolve_left notRim)
 have jV:=(Finset.mem_sdiff.mp hj).1
 have same:i= j:=by
   by_contra diff
   exact Set.disjoint_left.mp (h.separate (sub hi) jV diff) (interior_subset inner) onJ
 subst j
 obtain ⟨A,eq⟩:=grid i hi
 rw [←eq] at inner
 have endIn:=zef hf hg adj inner
 rw [eq] at endIn
 exact out (Or.inr (Set.mem_iUnion₂.mpr ⟨i,hj,endIn⟩))
end RP
namespace RP
open RX.CellGrid RX.GridIndex
private def walksThrough {α:Type} (L:α→α→ Prop) (fixed:α→ Prop)
   (m:ℕ) (x:ℕ→α):Prop :=
 (∀ i< m,L (x i) (x (i+1)))∧∀ i,0< i→ i< m→¬fixed (x i)
private lemma zgz {α:Type} {G:α→α→ Prop} {fixed:α→ Prop}
   (sym:∀ x y,G x y→ G y x) {p q:α} (h:freeSteps G fixed p q) :
   freeSteps G fixed q p:=by
 induction h with
 | refl=>exact Relation.ReflTransGen.refl
 | tail _ edge ih =>
   exact (Relation.ReflTransGen.single ⟨sym _ _ edge.1,edge.2.2,edge.2.1⟩).trans ih
private lemma zcZ {α:Type} {G:α→α→ Prop} {fixed:α→ Prop}
   {p q:α} (startFree:¬fixed p) (h:freeSteps G fixed p q) :
   ∃ m:ℕ,∃ x:ℕ→α,x 0= p∧x m= q ∧
     (∀ i< m,G (x i) (x (i+1)))∧∀ i≤ m,¬fixed (x i):=by
 induction h with
 | refl=>exact ⟨0,fun _=>p,rfl,rfl,by simp,fun _ _=>startFree⟩
 | @tail a b _ edge ih =>
   obtain ⟨m,x,first,last,steps,free⟩:=ih
   let y (j:ℕ):=if j≤ m then x j else b
   refine ⟨m+1,y,by simpa [y] using first,by simp [y],?_,?_⟩
   · intro j hj
     by_cases previous:j< m
     · simpa only [y,if_pos previous.le,if_pos (by omega:j+1≤ m)] using steps j previous
     · have atEnd:j= m:=by omega
       subst j
       simpa only [y,if_pos (le_rfl:m≤ m),if_neg (by omega:¬ m+1≤ m),last]
         using edge.1
   · intro j hj
     by_cases old:j≤ m
     · simpa only [y,if_pos old] using free j old
     · simpa only [y,if_neg old] using edge.2.2
private lemma zc0 {α:Type} {G L:α→α→ Prop} {fixed:α→ Prop}
   (sym:∀ x y,G x y→ G y x) (base:∀ x y,G x y→ L x y)
   {p q:α} (h:joined G fixed p q) :
   ∃ m:ℕ,∃ x:ℕ→α,x 0= p∧x m= q∧walksThrough L fixed m x:=by
 rcases h with ⟨_,_,direct⟩ | ⟨root,rootFree,left,right⟩
 · let y (j:ℕ):=if j=0 then p else q
   refine ⟨1,y,rfl,rfl,⟨?_,?_⟩⟩
   · intro j hj
     have z:j=0:=by omega
     subst j
     exact base p q direct
   · intro j low high
     omega
 · obtain ⟨_,a,pa,ap⟩:=left
   obtain ⟨_,b,pb,bq⟩:=right
   have aFree:¬fixed a:=by
     cases pa with
     | refl=>exact rootFree
     | tail _ e=>exact e.2.2
   obtain ⟨m,x,first,last,steps,free⟩:=zcZ aFree ((zgz sym pa).trans pb)
   let y (j:ℕ):=if j=0 then p else if j≤ m+1 then x (j-1) else q
   refine ⟨m+2,y,by simp [y],by simp [y,show ¬ m+2≤ m+1 by omega],⟨?_,?_⟩⟩
   · intro j hj
     by_cases atFirst:j=0
     · subst j
       simpa [y,first] using base p a (sym a p ap)
     · by_cases atLast:j= m+1
       · subst j
         simpa [y,last,show ¬ m+2≤ m+1 by omega,show m+1+1= m+2 by omega]
           using base b q bq
       · have index:j-1< m:=by omega
         have nextIndex:j+1-1=(j-1)+1:=by omega
         simpa only [y,if_neg atFirst,if_neg (by omega:j+1≠0),
           if_pos (by omega:j≤ m+1),if_pos (by omega:j+1≤ m+1),nextIndex]
           using base _ _ (steps (j-1) index)
   · intro j hj small
     simpa only [y,if_neg hj.ne',if_pos (by omega:j≤ m+1)] using free (j-1) (by omega)
private lemma zgu {α:Type} {L:α→α→ Prop} {fixed:α→ Prop}
   {m a b:ℕ} {x:ℕ→α} (walk:walksThrough L fixed m x)
   (gap:a+1< b) (fits:b≤ m) (shortcut:L (x a) (x b)) :
   ∃ k< m,∃ y,y 0= x 0∧y k= x m∧walksThrough L fixed k y:=by
 let skip:=b - (a+1)
 let k:=m - skip
 let y (j:ℕ):=if j≤ a then x j else x (j+skip)
 have sync:a+1+skip= b:=by dsimp [skip]; omega
 have ends:k+skip= m:=by dsimp [k]; omega
 have room:a+1≤ k:=by dsimp [k]; omega
 have shorter:k< m:=by dsimp [k]; omega
 refine ⟨k,shorter,y,by simp [y],by simp only [y,if_neg (by omega:¬ k≤ a),ends],⟨?_,?_⟩⟩
 · intro j hj
   rcases lt_trichotomy j a with early | atA | late
   · simpa only [y,if_pos early.le,if_pos (by omega:j+1≤ a)] using walk.1 j (by omega)
   · subst j
     simpa only [y,if_pos (le_rfl:a≤ a),if_neg (by omega:¬ a+1≤ a),sync] using shortcut
   · simpa only [y,if_neg (not_le.mpr late),if_neg (by omega:¬ j+1≤ a),
       show j+1+skip= j+skip+1 by omega] using walk.1 (j+skip) (by omega)
 · intro j pos hj
   by_cases early:j≤ a
   · simpa only [y,if_pos early] using walk.2 j pos (by omega)
   · simpa only [y,if_neg early] using walk.2 (j+skip) (by omega) (by omega)
private lemma zhd {L:Site→ Site→ Prop}
   {fixed:Site→ Prop} {X Y:Finset ℤ}
   (support:∀ x y,L x y→(x.1= y.1∧x.1∈X)∨(x.2= y.2∧x.2∈Y))
   (merge:∀ x y z,L x y→ L y z→¬fixed y →
     (x.1= y.1∧y.1= z.1∨x.2= y.2∧y.2= z.2)→ L x z)
   {m:ℕ} {x:ℕ→ Site} (walk:walksThrough L fixed m x)
   (shortest:¬ ∃ k< m,∃ y,y 0= x 0∧y k= x m∧walksThrough L fixed k y) :
   Set.MapsTo x (↑(Finset.Ioo 0 m):Set ℕ) (↑(X ×ˢ Y):Set Site) ∧
     Set.InjOn x (↑(Finset.Ioo 0 m):Set ℕ):=by
 have noMerge (i:ℕ) (pos:0< i) (hi:i< m)
     (collinear:(x (i-1)).1=(x i).1∧(x i).1=(x (i+1)).1 ∨
       (x (i-1)).2=(x i).2∧(x i).2=(x (i+1)).2):False:=by
   have before:L (x (i-1)) (x i):=by
     simpa only [show i-1+1= i by omega] using walk.1 (i-1) (by omega)
   exact shortest (zgu walk (a:=i-1) (b:=i+1) (by omega) (by omega)
     (merge _ _ _ before (walk.1 i hi) (walk.2 i pos hi) collinear))
 constructor
 · intro i hi
   obtain ⟨pos,hi⟩:=Finset.mem_Ioo.mp hi
   have before:L (x (i-1)) (x i):=by
     simpa only [show i-1+1= i by omega] using walk.1 (i-1) (by omega)
   rcases support _ _ before with ⟨prev,prevIn⟩ | ⟨prev,prevIn⟩ <;>
     rcases support _ _ (walk.1 i hi) with ⟨next,nextIn⟩ | ⟨next,nextIn⟩
   · exact (noMerge i pos hi (Or.inl ⟨prev,next⟩)).elim
   · exact Finset.mem_product.mpr ⟨prev ▸ prevIn,nextIn⟩
   · exact Finset.mem_product.mpr ⟨nextIn,prev ▸ prevIn⟩
   · exact (noMerge i pos hi (Or.inr ⟨prev,next⟩)).elim
 · intro i hi j hj eq
   have repeated {u v:ℕ} (uv:u< v) (hv:v< m) (same:x u= x v):False:=by
     have leap:L (x u) (x (v+1)):=by rw [same]; exact walk.1 v hv
     exact shortest (zgu walk (a:=u) (b:=v+1) (by omega) (by omega) leap)
   rcases lt_trichotomy i j with ij | same | ji
   · exact (repeated ij (Finset.mem_Ioo.mp hj).2 eq).elim
   · exact same
   · exact (repeated ji (Finset.mem_Ioo.mp hi).2 eq.symm).elim
lemma zg7 (G:Site→ Site→ Prop) (fixed:Site→ Prop)
   (sym:∀ x y,G x y→ G y x) (X Y:Finset ℤ) (L:Site→ Site→ Prop)
   (base:∀ x y,G x y→ L x y)
   (support:∀ x y,L x y→(x.1= y.1∧x.1∈X)∨(x.2= y.2∧x.2∈Y))
   (merge:∀ x y z,L x y→ L y z→¬fixed y →
     (x.1= y.1∧y.1= z.1∨x.2= y.2∧y.2= z.2)→ L x z)
   {p q:Site} (h:joined G fixed p q) (diff:p≠ q) :
   ∃ m≤ X.card* Y.card+1,∃ x:ℕ→ Site,
     x 0= p∧x m= q∧(∀ i< m,L (x i) (x (i+1))) ∧
       ∀ i,0< i→ i< m→¬fixed (x i):=by
 classical
 let viable (m:ℕ):=∃ x,x 0= p∧x m= q∧walksThrough L fixed m x
 have existsWalk:∃ m,viable m:=zc0 sym base h
 let m:=Nat.find existsWalk
 obtain ⟨x,first,last,walk⟩:=Nat.find_spec existsWalk
 have pos:0< m:=by
   by_contra! nonpos
   have zero:m=0:=by omega
   exact diff (first.symm.trans ((congrArg x zero).symm.trans last))
 have shortest:¬ ∃ k< m,∃ y,y 0= x 0∧y k= x m∧walksThrough L fixed k y:=by
   rintro ⟨k,smaller,y,sy,ey,good⟩
   exact smaller.not_ge (Nat.find_min' existsWalk ⟨y,sy.trans first,ey.trans last,good⟩)
 obtain ⟨maps,injective⟩:=zhd support merge walk shortest
 have count:=Finset.card_le_card_of_injOn x maps injective
 rw [Nat.card_Ioo,Nat.sub_zero,Finset.card_product] at count
 exact ⟨m,by omega,x,first,last,walk.1,walk.2⟩
end RP
namespace RP
open RX.Definitions RX.Spines RX.CellGrid
open RX.GridIndex RX.GridNetwork
private def incidentFree (G:Site→ Site→ Prop) (fixed:Site→ Prop) (x y:Site) :=
 G x y∧(¬fixed x∨¬fixed y)
private lemma zeD {G:Site→ Site→ Prop} {fixed:Site→ Prop}
   {p q:Site} (h:freeSteps G fixed p q) :
   freeSteps (incidentFree G fixed) fixed p q:=by
 induction h with
 | refl=>exact Relation.ReflTransGen.refl
 | tail _ step ih=>exact ih.tail ⟨⟨step.1,Or.inl step.2.1⟩,step.2⟩
private lemma zeC {G:Site→ Site→ Prop} {fixed:Site→ Prop} {z p:Site}
   (free:¬fixed z) (h:contact G fixed z p) :
   contact (incidentFree G fixed) fixed z p:=by
 obtain ⟨fixedP,y,path,link⟩:=h
 have yFree:¬fixed y:=by
   cases path with
   | refl=>exact free
   | tail _ step=>exact step.2.2
 exact ⟨fixedP,y,zeD path,link,Or.inl yFree⟩
private lemma zaB {X Y:Finset ℤ} {x y z:Site}
   (first:usesAxes X Y x y) (second:usesAxes X Y y z)
   (line:x.1= y.1∧y.1= z.1∨x.2= y.2∧y.2= z.2) :
   usesAxes X Y x z:=by
 rcases line with ⟨xy,yz⟩ | ⟨xy,yz⟩
 · rcases first with ⟨_,inX⟩ | ⟨firstY,inY⟩
   · exact Or.inl ⟨xy.trans yz,inX⟩
   · rcases second with ⟨_,inX⟩ | ⟨secondY,_⟩
     · exact Or.inl ⟨xy.trans yz,xy.symm ▸ inX⟩
     · exact Or.inr ⟨firstY.trans secondY,inY⟩
 · rcases first with ⟨firstX,inX⟩ | ⟨_,inY⟩
   · rcases second with ⟨secondX,_⟩ | ⟨_,inY⟩
     · exact Or.inl ⟨firstX.trans secondX,inX⟩
     · exact Or.inr ⟨xy.trans yz,xy.symm ▸ inY⟩
   · exact Or.inr ⟨xy.trans yz,inY⟩
lemma ze9 {ι:Type} {S:ι→ Segment} {T:Finset ι} {f g:ℤ→ℝ}
   {k:ℕ} {W:Finset Site} {G:Site→ Site→ Prop} {fixed:Site→ Prop}
   (hf:StrictMono f) (hg:StrictMono g) (net:Network f g W S T k G)
   (boundary:∀ x y,edge W x y→ fixed x∧fixed y)
   (L:Site→ Site→ Prop)
   (merge:∀ x y z,L x y→ L y z→¬fixed y →
     (x.1= y.1∧y.1= z.1∨x.2= y.2∧y.2= z.2)→ L x z)
   (base:∀ x y,G x y→(¬fixed x∨¬fixed y)→ L x y)
   {p q:Site} (connect:∃ z,¬fixed z∧contact G fixed z p∧contact G fixed z q)
   (ne:p≠ q) :
   ∃ Z:Region,sparse S T Z∧∃ m≤(k+3)^2+1,∃ x:ℕ→ Site,
     x 0= p∧x m= q∧(∀ i< m,L (x i) (x (i+1)) ∧
       Set.uIcc (node f g (x i)) (node f g (x (i+1)))⊆ Z) ∧
       ∀ i,0< i→ i< m→¬fixed (x i):=by
 obtain ⟨X,Y,Z,xSmall,ySmall,sparseZ,supported⟩:=net.support
 let L' (x y:Site):=L x y∧usesAxes X Y x y∧Set.uIcc (node f g x) (node f g y)⊆ Z
 have sym (x y:Site) (h:incidentFree G fixed x y):incidentFree G fixed y x :=
   ⟨net.sym x y h.1,h.2.symm⟩
 have initial (x y:Site) (h:incidentFree G fixed x y):L' x y:=by
   refine ⟨base x y h.1 h.2,supported x y h.1 (fun bad=>?_)⟩
   obtain ⟨fx,fy⟩:=boundary x y bad
   exact h.2.elim (fun absent=>absent fx) (fun absent=>absent fy)
 have combine (x y z:Site) (u:L' x y) (v:L' y z) (free:¬fixed y)
     (line:x.1= y.1∧y.1= z.1∨x.2= y.2∧y.2= z.2):L' x z :=
   ⟨merge x y z u.1 v.1 free line,zaB u.2.1 v.2.1 line,
     (zeq hf hg line).trans (Set.union_subset u.2.2 v.2.2)⟩
 obtain ⟨z,free,left,right⟩:=connect
 have joinedFree:joined (incidentFree G fixed) fixed p q :=
   Or.inr ⟨z,free,zeC free left,zeC free right⟩
 obtain ⟨m,count,x,first,last,steps,middle⟩:=zg7
   (incidentFree G fixed) fixed sym X Y L' initial (fun _ _ h=>h.2.1) combine joinedFree ne
 refine ⟨Z,sparseZ,m,count.trans ?_,x,first,last,fun i hi=>⟨(steps i hi).1,(steps i hi).2.2⟩,middle⟩
 simpa only [pow_two] using Nat.add_le_add_right (Nat.mul_le_mul xSmall ySmall) 1
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.Spines
open RX.Shells RX.CellGrid RX.GridIndex RX.GridNetwork
open RX.Guides RX.LinkChains
open scoped Classical
private lemma zgA {x y:Site} (adj:neighbor x y):neighbor y x:=by
 rcases adj with e | e | e | e
 · exact Or.inr (Or.inr (Or.inl e))
 · exact Or.inr (Or.inr (Or.inr e))
 · exact Or.inl e
 · exact Or.inr (Or.inl e)
private lemma ze8 {f g:ℤ→ℝ} {x y:Site} (adj:neighbor x y) :
   aligned (node f g x) (node f g y):=by
 rcases adj with e | e | e | e
 · subst y
   exact Or.inr rfl
 · subst y
   exact Or.inl rfl
 · subst x
   exact Or.inr rfl
 · subst x
   exact Or.inl rfl
private lemma zhm {ι:Type} {S:ι→ Segment} {T:Finset ι} {A B:Region}
   (sub:A⊆ B) (bound:sparse S T B):sparse S T A:=by
 apply (Finset.card_le_card ?_).trans bound
 intro i hi
 obtain ⟨hT,p,hp⟩:=Finset.mem_filter.mp hi
 exact Finset.mem_filter.mpr ⟨hT,p,sub hp.1,hp.2⟩
lemma zc6 {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n} {F P:Region}
   {Q:Fin n→ Box ℝ} {S:Fin n→ Segment} {T:Family n} {k:ℕ}
   {f g:ℤ→ℝ} {W:Finset Site} {G:Site→ Site→ Prop} {p q:Site}
   (h:ShellFamily R V F Q) (reg:IsRegion P) (sub:X⊆ V)
   (fit:∀ i∈X,boxSet (Q i)⊆ P) (hf:StrictMono f) (hg:StrictMono g)
   (domain:mosaic f g W= P) (boxes:∀ i∈V,∃ A,mosaic f g A= boxSet (Q i))
   (net:Network f g W S T k G)
   (connect:∃ z,node f g z∉ marked P V Q ∧
     contact G (fun x=>node f g x∈marked P V Q) z p ∧
     contact G (fun x=>node f g x∈marked P V Q) z q)
   (ne:p≠ q) :
   ∃ m≤(k+3)^2+1,∃ x:ℕ→ Point,
     x 0= node f g p∧x m= node f g q ∧
     boundedWalk S T P (marked P V Q) m x ∧
     x 0∈freePart P X Q∩marked P V Q∧x m∈freePart P X Q∩marked P V Q:=by
 let fixed (x:Site):=node f g x∈marked P V Q
 let link (x y:Site):=Set.uIcc (node f g x) (node f g y)
 let L (x y:Site) :=
   aligned (node f g x) (node f g y)∧link x y⊆ P ∧
     Disjoint (link x y \ {node f g x,node f g y}) (marked P V Q) ∧
     (fixed x→ node f g x∈freePart P X Q)∧(fixed y→ node f g y∈freePart P X Q)
 have boundary (x y:Site) (e:edge W x y):fixed x∧fixed y:=by
   have inRim:link x y⊆ frontier P:=domain ▸ zdN hf hg W e
   exact ⟨Or.inl (inRim Set.left_mem_uIcc),Or.inl (inRim Set.right_mem_uIcc)⟩
 have merge (x y z:Site) (u:L x y) (v:L y z) (unmarked:¬ fixed y)
     (line:x.1= y.1∧y.1= z.1∨x.2= y.2∧y.2= z.2):L x z:=by
   have axes:aligned (node f g x) (node f g z) :=
     line.imp (fun e=>congrArg f (e.1.trans e.2)) (fun e=>congrArg g (e.1.trans e.2))
   exact ⟨axes,(zeq hf hg line).trans (Set.union_subset u.2.1 v.2.1),
     zfs hf hg line u.2.2.1 v.2.2.1 unmarked,u.2.2.2.1,v.2.2.2.2⟩
 have initial (x y:Site) (e:G x y) (clear:¬ fixed x∨¬ fixed y):L x y:=by
   obtain ⟨A,contained,incidence⟩:=net.cells x y e
   obtain ⟨adj,cell,hcell,into⟩:=zfd hf hg contained incidence
   have inside:link x y⊆ P :=
     fun _ hp=>domain ▸ Set.mem_iUnion₂.mpr ⟨cell,hcell,into hp⟩
   have grid (i:Fin n) (hi:i∈X):=boxes i (sub hi)
   refine ⟨ze8 adj,inside,zeU hf hg ⟨W,domain⟩ boxes adj clear,?_,?_⟩
   · intro mark
     exact zdz hf hg h reg fit sub grid adj (inside Set.left_mem_uIcc) mark
       (clear.resolve_left (fun bad=>bad mark))
   · intro mark
     exact zdz hf hg h reg fit sub grid (zgA adj)
       (inside Set.right_mem_uIcc) mark (clear.resolve_right (fun bad=>bad mark))
 obtain ⟨Z,zSparse,m,len,sites,first,last,links,middle⟩ :=
   ze9 hf hg net boundary L merge initial connect ne
 let walk (i:ℕ):=node f g (sites i)
 have pos:0< m:=by
   by_contra! notPos
   have zero:m=0:=by omega
   exact ne (first.symm.trans (zero ▸ last))
 obtain ⟨_,_,left,right⟩:=connect
 have startMark:fixed (sites 0):=first.symm ▸ left.1
 have endMark:fixed (sites m):=last.symm ▸ right.1
 have startFree:=(links 0 pos).1.2.2.2.1 startMark
 have endIndex:m-1+1= m:=by omega
 have endLink:=(links (m-1) (by omega)).1.2.2.2.2
 rw [endIndex] at endLink
 refine ⟨m,len,walk,congrArg (node f g) first,congrArg (node f g) last,?_,
   ⟨startFree,startMark⟩,⟨endLink endMark,endMark⟩⟩
 refine ⟨?_,?_,middle⟩
 · intro i hi
   exact ⟨(links i hi).1.1,(links i hi).1.2.1⟩
 · intro i hi
   exact ⟨zhm (links i hi).2 zSparse,(links i hi).1.2.2.1⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
open RX.GridIndex RX.IndexTree RX.GridNetwork
open RX.Spines RX.SegmentTrees RX.Shells RX.Winding
open RX.DiskCuts RX.LinkChains RX.Guides
variable {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n} {F P:Region}
 {Q:Fin n→ Box ℝ} {S:Fin n→ Segment} {T:Family n} {k:ℕ}
lemma zbB (W:Finset Site) (a b:Site→ Color)
   (agree:∀ x y,edge W x y→ a x= b x∧a y= b y) :
   circulation W a= circulation W b:=by
 unfold circulation
 apply zdx W (fun p=>jump (a p) (a (east p))) (fun p=>jump (a p) (a (north p)))
   (fun p=>jump (b p) (b (east p))) (fun p=>jump (b p) (b (north p))) (fun _=>0)
 · intro p hp
   obtain ⟨eq,eq'⟩:=agree p (east p) (Or.inl ⟨hp,rfl⟩)
   simp only [eq,eq',sub_self]
 · intro p hp
   obtain ⟨eq,eq'⟩:=agree p (north p) (Or.inr (Or.inr (Or.inl ⟨hp,rfl⟩)))
   simp only [eq,eq',sub_self]
lemma zdU (h:ShellFamily R V F Q) (reg:IsRegion P) (sub:X⊆ V)
   (fit:∀ i∈X,boxSet (Q i)⊆ P) {f g:ℤ→ℝ} {U:Region→ Finset Site}
   (hf:StrictMono f) (hg:StrictMono g) (domain:mosaic f g (U P)= P)
   (boxes:∀ i∈V,∃ A,mosaic f g A= boxSet (Q i))
   {L:Set Region} (tree:GridTree f g U k F L) (leaf:Fin n→ Region)
   (inj:Set.InjOn leaf (T:Set (Fin n)))
   (iso:∀ i∈T,leaf i∈L∧points (S i)⊆ interior (leaf i))
   (inside:P⊆ F) (col:Point→ Color) (short:shortRoutes P X Q col)
   (degree:circulation (U P) (col∘ node f g)≠0) :
   ∃ p∈frontier P,∃ q∈frontier P,¬near (col p) (col q)∧middle P V X Q S T k p q:=by
 obtain ⟨y,guide,approach⟩:=zeV h reg sub fit
 let fixed:=fun x=>node f g x∈marked P V Q
 let label:=fun x=>col (y (node f g x))
 have little {p x z:Site} (hp:p∈U P) (hx:node f g x∈boxSet (square f g p))
     (hz:node f g z∈boxSet (square f g p)) (a:fixed x) (b:fixed z) :
     near (label x) (label z):=by
   have cell:boxSet (square f g p)⊆ P:=by
     rw [←domain]
     exact fun _ hit=>Set.mem_iUnion₂.mpr ⟨p,hp,hit⟩
   exact zdT h reg sub fit guide short hf hg (fun i hi=>boxes i (sub hi))
     cell ⟨hx,a⟩ ⟨hz,b⟩
 have flat:cellClose (U P) fixed label:=by
   intro p hp a _ b _
   have h₁:=(hf (show p.1< p.1+1 by omega)).le
   have h₂:=(hg (show p.2< p.2+1 by omega)).le
   exact Or.inl (little hp ⟨⟨le_rfl,h₁⟩,le_rfl,h₂⟩ ⟨⟨h₁,le_rfl⟩,h₂,le_rfl⟩ a b)
 have direct {A:Finset Site} (subA:A⊆ U P) {x z:Site}
     (e:edge A x z) (a:fixed x) (b:fixed z):near (label x) (label z):=by
   obtain ⟨_,p,hp,span⟩:=zfd hf hg subA e
   exact little hp (span Set.left_mem_uIcc) (span Set.right_mem_uIcc) a b
 have rim (x z:Site) (e:edge (U P) x z) :
     node f g x∈frontier P∧node f g z∈frontier P:=by
   rw [←domain]
   have span:=zcI hf hg e
   exact ⟨span Set.left_mem_uIcc,span Set.right_mem_uIcc⟩
 have markedRim (x z:Site) (e:edge (U P) x z):fixed x∧fixed z :=
   ⟨Or.inl (rim x z e).1,Or.inl (rim x z e).2⟩
 have index:circulation (U P) label≠0:=by
   rw [zbB _ label (col∘ node f g) (fun x z e =>
     ⟨congrArg col (guide.onBoundary _ (rim x z e).1),
      congrArg col (guide.onBoundary _ (rim x z e).2)⟩)]
   exact degree
 have contain:U P⊆ U F:=by
   rw [←ze4 hf hg,domain,(zdP tree).2.2]
   exact inside
 obtain ⟨G,net,fail⟩:=zia hf hg tree leaf inj iso contain flat markedRim
   (fun x z e=>direct (Finset.Subset.refl _) e (markedRim x z e).1 (markedRim x z e).2) index
 unfold allShort at fail
 push Not at fail
 obtain ⟨a,b,join,far⟩:=fail
 have ne:a≠ b:=fun eq=>far (Or.inl (congrArg label eq))
 rcases join with ⟨fa,fb,e⟩ | connect
 · obtain ⟨A,sA,eA⟩:=net.cells a b e
   exact (far (direct sA eA fa fb)).elim
 obtain ⟨m,le,x,first,last,walk,hp,hq⟩:=zc6 h reg sub fit hf hg domain boxes net connect ne
 have sep:¬ near (col (y (x 0))) (col (y (x m))):=by rw [first,last]; exact far
 have p:=guide.target _ ⟨hp.1.1,hp.2⟩
 have q:=guide.target _ ⟨hq.1.1,hq.2⟩
 exact ⟨_,p,_,q,sep,m,le,x,walk,fun eq=>sep (Or.inl (congrArg (col∘ y) eq)),
   hp,hq,zgg (approach _ hp),zgg (approach _ hq),
   fun r=>sep (short _ p _ q r)⟩
lemma zib (h:ShellFamily R V F Q) (disk:IsDisk P)
   (inside:P⊆ F) (large:32≤ sides P) (sub:X⊆ V)
   (fit:∀ i∈X,boxSet (Q i)⊆ P) (isolated:isolates S T F k) :
   ∃ p q,balanced P p q∧(reaches (freePart P X Q) 10 p q∨middle P V X Q S T k p q):=by
 obtain ⟨reg,γ,cont,ends,ginj,image⟩:=disk
 obtain ⟨L,leaf,tr,inj,iso⟩:=isolated
 let N:=insert P (V.image fun i=>boxSet (Q i))
 have good (K:Region) (mem:K∈N):IsRegion K:=by
   rcases Finset.mem_insert.mp mem with rfl | hit
   · exact reg
   obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hit
   exact ⟨1,fun _=>Q i,fun _=>h.size i,by ext z; simp⟩
 obtain ⟨f,g,U,hf,hg,grid,tree⟩:=zhJ tr N good
 have domain:=grid P (Finset.mem_insert_self _ _)
 have boxes:∀ i∈V,∃ A,mosaic f g A= boxSet (Q i) :=
   fun i hi=>⟨_,grid _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))⟩
 have result:=za5 hf hg (U P) cont ends ginj (by rwa [domain]) (by rwa [domain])
 rw [domain] at result
 obtain ⟨t,D,col,loc,times,apart,degree⟩:=result
 have spaced (p:Point) (hp:p∈frontier P) (q:Point) (hq:q∈frontier P)
     (diff:¬near (col p) (col q)):balanced P p q :=
   ⟨hp,hq,fun eq=>diff (Or.inl (congrArg col eq)),γ,t,D,cont,ends,ginj,image,loc,times,
     apart p q diff⟩
 by_cases short:shortRoutes P X Q col
 · obtain ⟨p,hp,q,hq,diff,mid⟩ :=
     zdU h reg sub fit hf hg domain boxes tree leaf inj iso inside col short degree
   exact ⟨p,q,spaced p hp q hq diff,Or.inr mid⟩
 unfold shortRoutes at short
 push Not at short
 obtain ⟨p,hp,q,hq,path,diff⟩:=short
 exact ⟨p,q,spaced p hp q hq diff,Or.inl path⟩
end RP
namespace RP
open RX.Definitions
lemma zbx {n:ℕ} {H U:Family n} (G:Finset (Family n))
   (dis:(G:Set (Family n)).PairwiseDisjoint id) (all:G.biUnion id= H)
   (apart:Disjoint U H) {B:Family n→ Prop}
   (old:∀ Y∈G,B Y) (new:U.Nonempty→ B U) :
   ∃ J:Finset (Family n),(J:Set (Family n)).PairwiseDisjoint id ∧
     J.biUnion id= U∪H∧J.card≤ G.card+1∧∀ Y∈J,B Y:=by
 classical
 by_cases hit:U.Nonempty
 · refine ⟨insert U G,?_,?_,Finset.card_insert_le U G,?_⟩
   · rw [Finset.coe_insert]
     apply dis.insert
     intro Y hY _
     apply apart.mono_right
     rw [←all]
     exact Finset.subset_biUnion_of_mem id hY
   · rw [Finset.biUnion_insert,all,id_eq]
   · intro Y hY
     rcases Finset.mem_insert.mp hY with rfl | prior
     · exact new hit
     · exact old Y prior
 · have empty:U=∅:=Finset.not_nonempty_iff_eq_empty.mp hit
   exact ⟨G,dis,by simpa [empty] using all,Nat.le_succ _,old⟩
lemma zby {n:ℕ} {U:Family n} {B:Family n→ Prop}
   (new:U.Nonempty→ B U) :
   ∃ J:Finset (Family n),(J:Set (Family n)).PairwiseDisjoint id ∧
     J.biUnion id= U∧J.card≤1∧∀ Y∈J,B Y:=by
 simpa using zbx (H:=∅) (U:=U) (B:=B) ∅
   (by simp) (by simp) (by simp) (by simp) new
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
open RX.GridIndex RX.IndexTree RX.GridNetwork
open RX.Spines RX.SegmentTrees RX.Shells RX.Winding
open RX.DiskCuts RX.LinkChains RX.Guides
variable {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n} {F P:Region}
 {Q:Fin n→ Box ℝ} {S:Fin n→ Segment} {T:Family n} {k:ℕ}
open RX.Shortcuts RX.Detours
variable {A:Family n} {l m:ℕ} {x y:ℕ→ Point} {p q:Point} {Z:Region}
open RX.Drawing RX.PreparedShells
variable {r s:Point} {U D H E:Family n} {K J:Region}
lemma zcy (h:ShellFamily R V F Q) (b:Fin n→ Bool) (T:Family n)
   (sub:X⊆ V)
   (path:boundedWalk (fun i=>central (Q i) (h.size i) (b i)) T P (marked P V Q) l x)
   (start:x 0∈freePart P X Q∩marked P V Q)
   (finish:x l∈freePart P X Q∩marked P V Q)
   (runs:Runs (fresh V Q P) Q l x m p q Z) :
   ∃ (G:Finset (Family n)) (U:Family n),
     (G:Set (Family n)).PairwiseDisjoint id∧G.biUnion id= U∧G.card≤ m ∧
     U⊆ fresh V Q P∧(∀ A∈G,∃ s,Passage h b T A s) ∧
     (∀ i∈U,(Z∩boxSet (Q i)).Nonempty) ∧
     ∀ D⊆ U,∃ K,Draw P V X Q U D p q (5*m+5*D.card) Z K:=by
 induction runs with
 | @last p q link ends =>
   obtain ⟨axis,_,_,new,cross⟩:=zhl h b T path start.2 finish.2 link ends
   obtain ⟨G,dis,all,few,pass⟩:=zby (B:=fun A=>∃ s,Passage h b T A s) cross
   refine ⟨G,_,dis,all,few,new,pass,fun _ hi=>(Finset.mem_filter.mp hi).2.1,?_⟩
   intro D d
   obtain ⟨K,geom,det⟩:=zfT h axis d
   exact ⟨K,zcz h b T sub path start finish link ends d (zaq geom (by omega)) det⟩
 | @step p q r s m Z link ends jump rest only ih =>
   obtain ⟨axis,_,_,new,cross⟩:=zhl h b T path start.2 finish.2 link ends
   obtain ⟨G,H,dis,all,few,freshH,crossH,hit,draw⟩:=ih
   let A:=through V Q p q
   have apart:=zhC h new hit only
   obtain ⟨G',dis',all',few',cross'⟩:=zbx G dis all apart
     (B:=fun A=>∃ s,Passage h b T A s) crossH cross
   refine ⟨G',A∪H,dis',all',by omega,Finset.union_subset new freshH,cross',?_,?_⟩
   · intro i hi
     rcases Finset.mem_union.mp hi with a | c
     · obtain ⟨z,linkZ,shell⟩:=(Finset.mem_filter.mp a).2.1
       exact ⟨z,Or.inl linkZ,shell⟩
     · obtain ⟨z,inZ,shell⟩:=hit i c
       exact ⟨z,Or.inr inZ,shell⟩
   · intro D incl
     let L:=D∩A
     let R':=D∩H
     have dl:L⊆ A:=Finset.inter_subset_right
     have dr:R'⊆ H:=Finset.inter_subset_right
     have eq:L∪R'= D:=by
       ext i
       simp only [L,R',Finset.mem_union,Finset.mem_inter]
       exact ⟨fun hh=>hh.elim And.left And.left,fun hi =>
         (Finset.mem_union.mp (incl hi)).imp (And.intro hi) (And.intro hi)⟩
     have count:L.card+ R'.card= D.card :=
       (Finset.card_union_of_disjoint (apart.mono dl dr)).symm.trans (congrArg Finset.card eq)
     obtain ⟨K,geom,det⟩:=zfT h axis dl
     have left:=zcz h b T sub path start finish link ends dl geom det
     obtain ⟨J,right⟩:=draw R' dr
     obtain ⟨B,combined⟩:=zcu h sub left right ends jump rest only apart dl dr
     rw [eq,show 1+5*L.card+4+(5*m+5*R'.card)=5*(m+1)+5*D.card by omega] at combined
     exact ⟨B,combined⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
open RX.GridIndex RX.IndexTree RX.GridNetwork
open RX.Spines RX.SegmentTrees RX.Shells RX.Winding
open RX.DiskCuts RX.LinkChains RX.Guides
variable {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n} {F P:Region}
 {Q:Fin n→ Box ℝ} {S:Fin n→ Segment} {T:Family n} {k:ℕ}
open RX.Shortcuts RX.Detours
variable {A:Family n} {l m:ℕ} {x y:ℕ→ Point} {p q:Point} {Z:Region}
open RX.Drawing RX.PreparedShells
variable {r s:Point} {U D H E:Family n} {K J:Region}
lemma ze0 (h:ShellFamily R V F Q) (b:Fin n→ Bool) (T:Family n)
   (sub:X⊆ V)
   (mid:middle P V X Q (fun i=>central (Q i) (h.size i) (b i)) T k p q) :
   ∃ (G:Finset (Family n)) (U:Family n),
     (G:Set (Family n)).PairwiseDisjoint id∧G.biUnion id= U∧G.card≤(k+3)^2+1 ∧
     U⊆ fresh V Q P∧(∀ A∈G,∃ s,Passage h b T A s) ∧
     ∀ D⊆ U,ArcCut P X Q U D p q (5*((k+3)^2+1)+5*D.card+8):=by
 obtain ⟨l,le,x,path,ne,a,z,left,right,far⟩:=mid
 obtain ⟨m,ml,Z,runs⟩:=ze1 h path.1 a.2 z.2 ne
 obtain ⟨G,U,dis,all,few,new,cross,_,draw⟩:=zcy h b T sub path a z runs
 refine ⟨G,U,dis,all,few.trans (ml.trans le),new,cross,?_⟩
 intro D d
 obtain ⟨K,drawing⟩:=draw D d
 have only (u:Point) (mem:u∈K) (mark:u∈marked P V Q):u= x 0∨u= x l:=by
   obtain ⟨i,hi,hu⟩:=(zgH runs).1 (drawing.marks u mem mark)
   have endpt:u∈({x i,x (i+1)}:Set Point):=by
     by_contra no
     exact Set.disjoint_left.mp (path.2.1 i hi).2 ⟨hu,no⟩ mark
   rcases Set.mem_insert_iff.mp endpt with rfl' | atEnd
   · by_cases zero:i=0
     · exact Or.inl (zero ▸ rfl')
     exact (path.2.2 i (by omega) hi (rfl' ▸ mark)).elim
   have eq:=Set.mem_singleton_iff.mp atEnd
   by_cases last:i+1= l
   · exact Or.inr (last ▸ eq)
   exact (path.2.2 (i+1) (by omega) (by omega) (eq ▸ mark)).elim
 obtain ⟨J,joined,keep,inside,part⟩:=zal ne left right a z far
   drawing.path drawing.inside Set.sdiff_subset only
 refine ⟨J,zaq joined (by omega),inside,?_,?_⟩
 · intro i hi
   apply Set.disjoint_left.mpr
   intro u hj shell
   rcases part hj with inK | free
   · exact Set.disjoint_left.mp (drawing.safe i hi) inK shell
   · exact free.1.2 (Set.mem_iUnion₂.mpr ⟨i,(Finset.mem_sdiff.mp hi).1,shell⟩)
 · intro i hi
   obtain ⟨u,hk,contact⟩:=drawing.hit i hi
   exact ⟨u,keep hk,contact⟩
lemma zaW (h:ShellFamily R V F Q) (b:Fin n→ Bool) (T:Family n)
   (disk:IsDisk P) (inside:P⊆ F) (large:32≤ sides P) (sub:X⊆ V)
   (fit:∀ i∈X,boxSet (Q i)⊆ P)
   (iso:isolates (fun i=>central (Q i) (h.size i) (b i)) T F k) :
   ∃ (p q:Point) (G:Finset (Family n)) (U:Family n),balanced P p q ∧
     (G:Set (Family n)).PairwiseDisjoint id∧G.biUnion id= U∧G.card≤(k+3)^2+1 ∧
     U⊆ fresh V Q P∧(∀ A∈G,∃ s,Passage h b T A s) ∧
     ∀ D⊆ U,ArcCut P X Q U D p q (5*((k+3)^2+1)+5*D.card+8):=by
 obtain ⟨p,q,bal,path⟩:=zib h disk inside large sub fit iso
 rcases path with short | mid
 · have start:p∈freePart P X Q:=by
     refine ⟨(zgp disk.1).closure_eq ▸ bal.1.1,?_⟩
     intro hit
     obtain ⟨i,hi,pi⟩:=Set.mem_iUnion₂.mp hit
     exact bal.1.2 (interior_mono (fit i hi) pi)
   obtain ⟨K,free,walk⟩:=zar start short
   refine ⟨p,q,∅,∅,bal,by simp,by simp,by simp,by simp,by simp,?_⟩
   intro D _
   refine ⟨K,zaq walk (by omega),free.trans Set.sdiff_subset,?_,by simp⟩
   intro i hi
   exact Set.disjoint_left.mpr fun _ hz hq =>
     (free hz).2 (Set.mem_iUnion₂.mpr ⟨i,(Finset.mem_sdiff.mp hi).1,hq⟩)
 obtain ⟨G,U,plan⟩:=ze0 h b T sub mid
 exact ⟨p,q,G,U,bal,plan⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
private lemma zej {l r a b x z:ℝ} (lo:a∉ Set.Ioo l r)
   (hi:b∉ Set.Ioo l r) (hx:x∈Set.Ioo l r) (hz:z∈Set.Ioo l r) :
   x∈Set.Icc a b↔z∈Set.Icc a b:=by
 have transfer {x z:ℝ} (hx:x∈Set.Ioo l r) (hz:z∈Set.Ioo l r)
     (held:x∈Set.Icc a b):z∈Set.Icc a b:=by
   constructor
   · by_contra! above
     exact lo ⟨hz.1.trans above,held.1.trans_lt hx.2⟩
   · by_contra! below
     exact hi ⟨hx.1.trans_le held.2,below.trans hz.2⟩
 exact ⟨transfer hx hz,transfer hz hx⟩
private lemma zgN {S:Set ℝ} (closed:IsClosed S) (bounded:BddAbove S)
   {y:ℝ} (base:y∈interior S) :
   ∃ w> y,Set.Icc y w⊆ S∧w∈closure Sᶜ:=by
 obtain ⟨M,hM⟩:=bounded
 let shift (t:ℝ):=y+t
 let E:=shift ⁻¹' closure Sᶜ
 let r:=max (M-y) 0+1
 have positive:0< r:=add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
 have cShift:Continuous shift:=continuous_const.add continuous_id
 have outside:shift r∉ S:=by
   intro hit
   have lower:M< shift r:=by
     dsimp [shift,r]
     linarith [le_max_left (M-y) 0]
   exact lower.not_ge (hM hit)
 have start:0∉ E:=by
   rw [interior_eq_compl_closure_compl] at base
   simpa [E,shift] using base
 have finish:r∈E:=subset_closure outside
 obtain ⟨t,ht,top,clear⟩:=zdn (isClosed_closure.preimage cShift) start positive finish
 let w:=shift t
 have wy:y< w:=lt_add_of_pos_right _ ht.1
 have pass:Set.Ico y w⊆ S:=by
   intro z hz
   by_contra outside
   have pre:z-y∈Set.Ico (0:ℝ) t:=by
     refine ⟨sub_nonneg.mpr hz.1,?_⟩
     have upper:z< y+t:=hz.2
     linarith
   have witness:shift (z-y)= z:=by dsimp [shift]; ring
   exact clear (z-y) pre (show shift (z-y)∈closure Sᶜ from witness.symm ▸ subset_closure outside)
 have full:Set.Icc y w⊆ S:=by
   rw [←closure_Ico wy.ne]
   exact closure_minimal pass closed
 exact ⟨w,wy,full,top⟩
lemma zdw {P:Region} (reg:IsRegion P) {a d y:ℝ} (ad:a< d)
   (inside:∀ z∈Set.Ioo a d,(z,y)∈interior P) :
   ∃ b c w:ℝ,a< b∧b< c∧c< d∧y< w ∧
     (Set.Icc b c ×ˢ Set.Icc y w:Region)⊆ P ∧
     (Set.Icc b c ×ˢ ({w}:Set ℝ):Region)⊆ frontier P:=by
 have closedP:=zgp reg
 obtain ⟨k,R,_,description⟩:=reg
 let X:=Set.range (fun i:Fin k=>(R i).x.lo)∪Set.range (fun i:Fin k=>(R i).x.hi)
 let E:=X∩Set.Ioo a d
 have finiteX:X.Finite:=(Set.finite_range _).union (Set.finite_range _)
 have finiteE:E.Finite:=finiteX.subset Set.inter_subset_left
 obtain ⟨I,_,_,shape,_,cover,_⟩ :=
   zdE ad finiteE (show E⊆ Set.Ioo a d from Set.inter_subset_right)
 obtain ⟨j,hj,_⟩:=cover a ⟨le_rfl,ad.le⟩
 obtain ⟨aj,width,jd,_,_,gap⟩:=shape j hj
 have noCoord:Disjoint (Set.Ioo j.1 j.2) X:=by
   apply Set.disjoint_left.mpr
   intro t ht tx
   exact Set.disjoint_left.mp gap ht ⟨tx,aj.trans_lt ht.1,ht.2.trans_le jd⟩
 obtain ⟨b,lb,br⟩:=exists_between width
 obtain ⟨c,bc,cr⟩:=exists_between br
 have inB:b∈Set.Ioo a d:=⟨aj.trans_lt lb,br.trans_le jd⟩
 have const (z:ℝ) (hz:z∈Set.Icc b c) (v:ℝ):(z,v)∈P↔(b,v)∈P:=by
   have xz:z∈Set.Ioo j.1 j.2:=⟨lb.trans_le hz.1,hz.2.trans_lt cr⟩
   have same (i:Fin k):z∈Set.Icc (R i).x.lo (R i).x.hi ↔
       b∈Set.Icc (R i).x.lo (R i).x.hi :=
     zej
       (fun hit=>Set.disjoint_left.mp noCoord hit (Or.inl (Set.mem_range_self i)))
       (fun hit=>Set.disjoint_left.mp noCoord hit (Or.inr (Set.mem_range_self i)))
       xz ⟨lb,br⟩
   rw [description]
   constructor
   · intro hit
     obtain ⟨i,loc⟩:=Set.mem_iUnion.mp hit
     exact Set.mem_iUnion.mpr ⟨i,(same i).mp loc.1,loc.2⟩
   · intro hit
     obtain ⟨i,loc⟩:=Set.mem_iUnion.mp hit
     exact Set.mem_iUnion.mpr ⟨i,(same i).mpr loc.1,loc.2⟩
 let vertical (z v:ℝ):Point:=(z,v)
 let S:=vertical b ⁻¹' P
 have continuousLine (z:ℝ):Continuous (vertical z):=continuous_const.prodMk continuous_id
 have closedS:IsClosed S:=closedP.preimage (continuousLine b)
 have upper:BddAbove S:=by
   obtain ⟨M,hM⟩:=(Set.finite_range (fun i:Fin k=>(R i).y.hi)).bddAbove
   refine ⟨M,fun t ht=>?_⟩
   change (b,t)∈P at ht
   rw [description] at ht
   obtain ⟨i,atI⟩:=Set.mem_iUnion.mp ht
   exact atI.2.2.trans (hM (Set.mem_range_self i))
 have base:y∈interior S:=by
   have pass:vertical b ⁻¹' interior P⊆ S:=fun t ht =>
     (show (b,t)∈P from interior_subset (show (b,t)∈interior P from ht))
   exact (interior_maximal pass (isOpen_interior.preimage (continuousLine b))) (inside b inB)
 obtain ⟨w,yw,full,out⟩:=zgN closedS upper base
 refine ⟨b,c,w,inB.1,bc,cr.trans_le jd,yw,?_,?_⟩
 · rintro ⟨z,v⟩ ⟨hz,hv⟩
   exact (const z hz v).mpr (full hv)
 · rintro ⟨z,v⟩ ⟨hz,hv⟩
   have same:v= w:=Set.mem_singleton_iff.mp hv
   subst v
   have wMem:w∈S:=full ⟨yw.le,le_rfl⟩
   have maps:Set.MapsTo (vertical z) Sᶜ Pᶜ:=fun t out hit=>out ((const z hz t).mp hit)
   rw [frontier_eq_closure_inter_closure]
   exact ⟨subset_closure ((const z hz w).mpr wMem),maps.closure (continuousLine z) out⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.Shells RX.Corridors
open scoped Classical
lemma zfN
   {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n} {F P:Region} {Q:Fin n→ Box ℝ}
   (rect:∀ i,proper (R i)) (h:ShellFamily R V F Q) (reg:IsRegion P)
   (sub:X⊆ V) (fit:∀ i∈X,boxSet (Q i)⊆ P) (ne:X.Nonempty) :
   ∃ i∈X,∃ e:Corridor,room e⊆ P∧roof e⊆ frontier P ∧
     closed (R i)⊆ interior (room e) ∧
     ∀ j∈X,j≠ i→ Disjoint (room e) (boxSet (Q j)):=by
 let top (i:Fin n):=(Q i).y.hi
 obtain ⟨i,hi,highest⟩:=Finset.exists_max_image X top ne
 have lowerTop (j:Fin n) (hj:j∈X) (diff:j≠ i):top j< top i:=by
   refine lt_of_le_of_ne (highest j hj) ?_
   intro same
   have inJ:top j∈coordinates (Q j).y:=by simp [top,coordinates]
   have inI:top i∈coordinates (Q i).y:=by simp [top,coordinates]
   exact Set.disjoint_left.mp (h.y (sub hj) (sub hi) diff) inJ (same.symm ▸ inI)
 let xl:ℝ:=(R i).x.lo
 let xr:ℝ:=(R i).x.hi
 let yl:ℝ:=(R i).y.lo
 let yr:ℝ:=(R i).y.hi
 have xlr:xl≤ xr:=Nat.cast_le.mpr (rect i).1.le
 have ylr:yl≤ yr:=Nat.cast_le.mpr (rect i).2.le
 have bottom:=h.encloses i (show (xl,yl)∈closed (R i) from ⟨⟨le_rfl,xlr⟩,le_rfl,ylr⟩)
 have upper:=h.encloses i (show (xr,yr)∈closed (R i) from ⟨⟨xlr,le_rfl⟩,ylr,le_rfl⟩)
 rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc] at bottom upper
 obtain ⟨a,xa,ax⟩:=exists_between bottom.1.1
 obtain ⟨d,xd,dx⟩:=exists_between upper.1.2
 obtain ⟨u,yu,uy⟩:=exists_between bottom.2.1
 let level (j:Fin n):=if j= i then yr else top j
 have levelLow (j:Fin n) (hj:j∈X):level j< top i:=by
   by_cases eq:j= i
   · simpa only [level,eq,if_true] using upper.2.2
   · simpa only [level,eq,if_false] using lowerTop j hj eq
 obtain ⟨k,hk,highLevel⟩:=Finset.exists_max_image X level ne
 obtain ⟨v,above,vtop⟩:=exists_between (levelLow k hk)
 have yv:yr< v:=by
   have le:=(highLevel i hi).trans_lt above
   simpa only [level,if_pos rfl] using le
 have others (j:Fin n) (hj:j∈X) (diff:j≠ i):top j< v:=by
   have le:=(highLevel j hj).trans_lt above
   simpa only [level,if_neg diff] using le
 have ad:a< d:=ax.trans_le (xlr.trans xd.le)
 have uv:u< v:=uy.trans_le (ylr.trans yv.le)
 have line:∀ z∈Set.Ioo a d,(z,v)∈interior P:=by
   intro z hz
   apply interior_mono (fit i hi)
   rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
   exact ⟨⟨xa.trans hz.1,hz.2.trans dx⟩,yu.trans uv,vtop⟩
 obtain ⟨b,c,w,ab,bc,cd,vw,neckIn,roofFront⟩:=zdw reg ad line
 let e:Corridor:=⟨a,b,c,d,u,v,w,ab,bc,cd,uv,vw⟩
 have baseIn:base e⊆ boxSet (Q i):=by
   intro z hz
   exact ⟨⟨xa.le.trans hz.1.1,hz.1.2.trans dx.le⟩,
     ⟨yu.le.trans hz.2.1,hz.2.2.trans vtop.le⟩⟩
 have strict:closed (R i)⊆ interior (base e):=by
   unfold base
   rw [interior_prod_eq,interior_Icc,interior_Icc]
   intro z hz
   exact ⟨⟨ax.trans_le hz.1.1,hz.1.2.trans_lt xd⟩,uy.trans_le hz.2.1,hz.2.2.trans_lt yv⟩
 refine ⟨i,hi,e,Set.union_subset (baseIn.trans (fit i hi)) neckIn,roofFront,
   strict.trans (interior_mono Set.subset_union_left),?_⟩
 intro j hj diff
 apply Set.disjoint_left.mpr
 intro z hz inJ
 rcases hz with basePoint | neckPoint
 · exact Set.disjoint_left.mp (h.separate (sub hi) (sub hj) diff.symm) (baseIn basePoint) inJ
 · exact (others j hj diff).not_ge (neckPoint.2.1.trans inJ.2.2)
end RP
namespace RP
open RX.Definitions RX.LinkChains RX.Corridors
private lemma zgB (e:Corridor) :
   room e⊆ Set.Icc e.a e.d ×ˢ Set.Icc e.u e.w:=by
 intro z hz
 rcases hz with hb | hn
 · exact ⟨hb.1,hb.2.1,hb.2.2.trans e.vw.le⟩
 · exact ⟨⟨e.ab.le.trans hn.1.1,hn.1.2.trans e.cd.le⟩,
     e.uv.le.trans hn.2.1,hn.2.2⟩
private lemma zeh (e:Corridor) (z:Point) :
   z∈interior (room e) ↔
     (e.a< z.1∧z.1< e.d)∧(e.u< z.2∧z.2< e.w) ∧
       (z.2< e.v∨e.b< z.1∧z.1< e.c):=by
 constructor
 · intro inside
   have bound:=interior_mono (zgB e) inside
   rw [interior_prod_eq,interior_Icc,interior_Icc] at bound
   refine ⟨bound.1,bound.2,?_⟩
   by_cases low:z.2< e.v
   · exact Or.inl low
   have leftOut:(Set.Iio e.b ×ˢ Set.Ioi e.v:Region)⊆(room e)ᶜ:=by
     intro p hp atRoom
     rcases atRoom with hb | hn
     · exact (not_lt_of_ge hb.2.2) hp.2
     · exact (not_lt_of_ge hn.1.1) hp.1
   have rightOut:(Set.Ioi e.c ×ˢ Set.Ioi e.v:Region)⊆(room e)ᶜ:=by
     intro p hp atRoom
     rcases atRoom with hb | hn
     · exact (not_lt_of_ge hb.2.2) hp.2
     · exact (not_lt_of_ge hn.1.2) hp.1
   have leftIn:room e⊆(Set.Iio e.b ×ˢ Set.Ioi e.v)ᶜ:=by
     simpa using Set.compl_subset_compl.mpr leftOut
   have rightIn:room e⊆(Set.Ioi e.c ×ˢ Set.Ioi e.v)ᶜ:=by
     simpa using Set.compl_subset_compl.mpr rightOut
   have avoidsLeft:=interior_mono leftIn inside
   have avoidsRight:=interior_mono rightIn inside
   rw [interior_compl,closure_prod_eq,closure_Iio,closure_Ioi] at avoidsLeft
   rw [interior_compl,closure_prod_eq,closure_Ioi,closure_Ioi] at avoidsRight
   exact Or.inr ⟨lt_of_not_ge fun le=>avoidsLeft ⟨le,le_of_not_gt low⟩,
     lt_of_not_ge fun le=>avoidsRight ⟨le,le_of_not_gt low⟩⟩
 · rintro ⟨hx,hy,low | narrow⟩
   · have contained:(Set.Ioo e.a e.d ×ˢ Set.Ioo e.u e.v:Region)⊆ room e :=
       fun p hp=>Or.inl ⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2.1.le,hp.2.2.le⟩
     exact mem_interior_iff_mem_nhds.mpr
       (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx,hy.1,low⟩) contained)
   · have contained:(Set.Ioo e.b e.c ×ˢ Set.Ioo e.u e.w:Region)⊆ room e:=by
       intro p hp
       rcases le_total p.2 e.v with low | high
       · exact Or.inl ⟨⟨e.ab.le.trans hp.1.1.le,hp.1.2.le.trans e.cd.le⟩,hp.2.1.le,low⟩
       · exact Or.inr ⟨⟨hp.1.1.le,hp.1.2.le⟩,high,hp.2.2.le⟩
     exact mem_interior_iff_mem_nhds.mpr
       (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨narrow,hy⟩) contained)
private lemma zgO (T:ℕ→ Prop) :
   (∃ i<7,T i)↔T 0∨T 1∨T 2∨T 3∨T 4∨T 5∨T 6:=by
 constructor
 · rintro ⟨i,hi,h⟩
   have digit:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6:=by omega
   rcases digit with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
 · rintro (h | h | h | h | h | h | h)
   · exact ⟨0,by decide,h⟩
   · exact ⟨1,by decide,h⟩
   · exact ⟨2,by decide,h⟩
   · exact ⟨3,by decide,h⟩
   · exact ⟨4,by decide,h⟩
   · exact ⟨5,by decide,h⟩
   · exact ⟨6,by decide,h⟩
private lemma zh5 (e:Corridor) (z:Point) :
   z∈wall e ↔
     (z.1= e.b∧e.v≤ z.2∧z.2≤ e.w) ∨
     (z.2= e.v∧e.a≤ z.1∧z.1≤ e.b) ∨
     (z.1= e.a∧e.u≤ z.2∧z.2≤ e.v) ∨
     (z.2= e.u∧e.a≤ z.1∧z.1≤ e.d) ∨
     (z.1= e.d∧e.u≤ z.2∧z.2≤ e.v) ∨
     (z.2= e.v∧e.c≤ z.1∧z.1≤ e.d) ∨
     (z.1= e.c∧e.v≤ z.2∧z.2≤ e.w):=by
 change (∃ i<7,z∈Set.uIcc (bend e i) (bend e (i+1)))↔_
 rw [zgO]
 have ad:e.a≤ e.d:=(e.ab.trans (e.bc.trans e.cd)).le
 norm_num [bend,Set.uIcc_prod_eq,Set.uIcc_self,Set.uIcc_of_le e.vw.le,
   Set.uIcc_of_ge e.vw.le,Set.uIcc_of_le e.uv.le,Set.uIcc_of_ge e.uv.le,
   Set.uIcc_of_ge e.ab.le,Set.uIcc_of_ge e.cd.le,Set.uIcc_of_le ad,
   Set.mem_prod,Set.mem_Icc,and_comm]
lemma zb5 (e:Corridor):frontier (room e)= wall e∪roof e:=by
 have closed:IsClosed (room e) :=
   (isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc)
 ext z
 rw [frontier,closed.closure_eq,Set.mem_sdiff,Set.mem_union,zh5,zeh]
 change (_∧_)↔_∨((e.b≤ z.1∧z.1≤ e.c)∧z.2= e.w)
 constructor
 · rintro ⟨inRoom,boundary⟩
   have ⟨⟨ax,xd⟩,uy,yw⟩:=zgB e inRoom
   have ab:=e.ab
   have cd:=e.cd
   have vw:=e.vw
   by_cases atA:z.1= e.a
   · have high:z.2≤ e.v:=by
       rcases inRoom with base | neck
       · exact base.2.2
       · have bx:=neck.1.1
         linarith
     exact Or.inl (Or.inr (Or.inr (Or.inl ⟨atA,uy,high⟩)))
   by_cases atD:z.1= e.d
   · have high:z.2≤ e.v:=by
       rcases inRoom with base | neck
       · exact base.2.2
       · have xc:=neck.1.2
         linarith
     exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨atD,uy,high⟩)))))
   by_cases atU:z.2= e.u
   · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨atU,ax,xd⟩))))
   by_cases atW:z.2= e.w
   · rcases inRoom with base | neck
     · have high:=base.2.2
       linarith
     · exact Or.inr ⟨neck.1,atW⟩
   have strictX:=And.intro (lt_of_le_of_ne ax (Ne.symm atA)) (lt_of_le_of_ne xd atD)
   have strictY:=And.intro (lt_of_le_of_ne uy (Ne.symm atU)) (lt_of_le_of_ne yw atW)
   have vy:e.v≤ z.2:=le_of_not_gt fun low =>
     boundary ⟨strictX,strictY,Or.inl low⟩
   have outer:z.1≤ e.b∨e.c≤ z.1:=by
     by_contra! none
     exact boundary ⟨strictX,strictY,Or.inr none⟩
   rcases outer with bx | xc
   · by_cases atB:z.1= e.b
     · exact Or.inl (Or.inl ⟨atB,vy,yw⟩)
     · have high:z.2≤ e.v:=by
         rcases inRoom with base | neck
         · exact base.2.2
         · exact (atB (le_antisymm bx neck.1.1)).elim
       exact Or.inl (Or.inr (Or.inl ⟨le_antisymm high vy,ax,bx⟩))
   · left
     right; right; right; right; right
     by_cases atC:z.1= e.c
     · exact Or.inr ⟨atC,vy,yw⟩
     · have high:z.2≤ e.v:=by
         rcases inRoom with base | neck
         · exact base.2.2
         · exact (atC (le_antisymm neck.1.2 xc)).elim
       exact Or.inl ⟨le_antisymm high vy,xc,xd⟩
 · rintro (wall | ⟨hx,hy⟩)
   · rcases wall with ⟨hx,vy,yw⟩ | ⟨hy,ax,xb⟩ | ⟨hx,uy,yv⟩ | ⟨hy,ax,xd⟩ |
       ⟨hx,uy,yv⟩ | ⟨hy,cx,xd⟩ | ⟨hx,vy,yw⟩
     · refine ⟨Or.inr ⟨⟨hx.ge,hx.le.trans e.bc.le⟩,vy,yw⟩,?_⟩
       rintro ⟨_,_,low | ⟨bx,_⟩⟩
       · exact (not_lt_of_ge vy) low
       · exact (not_lt_of_ge hx.le) bx
     · refine ⟨Or.inl ⟨⟨ax,xb.trans (e.bc.trans e.cd).le⟩,
         e.uv.le.trans hy.ge,hy.le⟩,?_⟩
       rintro ⟨_,_,low | ⟨bx,_⟩⟩
       · exact (not_lt_of_ge hy.ge) low
       · exact (not_lt_of_ge xb) bx
     · exact ⟨Or.inl ⟨⟨hx.ge,hx.le.trans (e.ab.trans (e.bc.trans e.cd)).le⟩,uy,yv⟩,
         fun inside=>(not_lt_of_ge hx.le) inside.1.1⟩
     · exact ⟨Or.inl ⟨⟨ax,xd⟩,hy.ge,hy.le.trans e.uv.le⟩,
         fun inside=>(not_lt_of_ge hy.le) inside.2.1.1⟩
     · exact ⟨Or.inl ⟨⟨(e.ab.trans (e.bc.trans e.cd)).le.trans hx.ge,hx.le⟩,uy,yv⟩,
         fun inside=>(not_lt_of_ge hx.ge) inside.1.2⟩
     · refine ⟨Or.inl ⟨⟨(e.ab.trans e.bc).le.trans cx,xd⟩,
         e.uv.le.trans hy.ge,hy.le⟩,?_⟩
       rintro ⟨_,_,low | ⟨_,xc⟩⟩
       · exact (not_lt_of_ge hy.ge) low
       · exact (not_lt_of_ge cx) xc
     · refine ⟨Or.inr ⟨⟨e.bc.le.trans hx.ge,hx.le⟩,vy,yw⟩,?_⟩
       rintro ⟨_,_,low | ⟨_,xc⟩⟩
       · exact (not_lt_of_ge vy) low
       · exact (not_lt_of_ge hx.ge) xc
   · exact ⟨Or.inr ⟨hx,e.vw.le.trans hy.ge,hy.le⟩,
       fun inside=>(not_lt_of_ge hy.ge) inside.2.1.2⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.LinkChains
open RX.Corridors RX.Detours
private lemma zb3 (e:Corridor) (i:ℕ) (hi:i<7) :
   aligned (bend e i) (bend e (i+1)):=by
 interval_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
private lemma zb7 (e:Corridor) (i:ℕ) (hi:i<7) :
   bend e i≠ bend e (i+1):=by
 have ad:=e.ab.trans (e.bc.trans e.cd)
 interval_cases i <;> simp [bend,e.ab.ne',e.cd.ne',ad.ne,
   e.uv.ne,e.uv.ne',e.vw.ne,e.vw.ne']
private lemma zb6 (e:Corridor) (i j:ℕ) (ij:i< j) (hj:j<7)
   (p:Point) (onI:p∈Set.uIcc (bend e i) (bend e (i+1)))
   (onJ:p∈Set.uIcc (bend e j) (bend e (j+1))) :
   j= i+1∧p= bend e j:=by
 have hi:i<7:=ij.trans hj
 have ab:=e.ab
 have bc:=e.bc
 have cd:=e.cd
 have ad:=ab.trans (bc.trans cd)
 have uv:=e.uv
 have vw:=e.vw
 interval_cases i <;> interval_cases j <;>
   simp only [bend,Set.uIcc_prod_eq,Set.uIcc_self,Set.mem_prod,Set.mem_singleton_iff,
     Set.uIcc_of_ge ab.le,Set.uIcc_of_ge cd.le,
     Set.uIcc_of_le ad.le,Set.uIcc_of_le uv.le,Set.uIcc_of_ge uv.le,
     Set.uIcc_of_le vw.le,Set.uIcc_of_ge vw.le,Set.mem_Icc] at onI onJ <;>
   rcases onI with ⟨xi,yi⟩ <;> rcases onJ with ⟨xj,yj⟩
 all_goals
   first
   | exact ⟨rfl,Prod.ext (by first | assumption | linarith) (by first | assumption | linarith)⟩
   | exfalso; linarith
lemma zb9 (e:Corridor) :
   axisChain Set.univ 7 (bend e)∧simpleChain 7 (bend e):=by
 exact ⟨fun i hi=>⟨zb3 e i hi,Set.subset_univ _⟩,
   zb7 e,zb6 e⟩
lemma zb4 (e:Corridor):arc (e.b,e.w) (e.c,e.w) 7 (wall e):=by
 refine ⟨7,le_rfl,bend e,(zb9 e).1,(zb9 e).2,rfl,rfl,?_⟩
 exact Set.insert_eq_of_mem ⟨0,by decide,Set.left_mem_uIcc⟩
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Regions
open RX.Shells
lemma zg2 {n:ℕ} {R:Fin n→ Box ℕ} {V X U D:Family n}
   {F P:Region} {Q:Fin n→ Box ℝ} (h:ShellFamily R V F Q) {W cap:ℕ}
   (J:Finset Region) (ne:J.Nonempty) (sub:∀ K∈J,K⊆ P)
   (cover:∀ p∈P,∃ K∈J,p∈K)
   (apart:(J:Set Region).PairwiseDisjoint interior) (disks:∀ K∈J,IsDisk K)
   (cost:sides P+(∑ K∈J,sides K)≤ W) (small:sides P≤ cap)
   (short:∀ K∈J,sides K< sides P) (fits:∀ i∈X,boxSet (Q i)⊆ P)
   (safe:∀ i∈X \ (U \ D),∀ K∈J,
     Disjoint (interior (boxSet (Q i))) (frontier K))
   (touch:∀ i∈U,∃ p∈boxSet (Q i),∀ K∈J,p∉ interior K) :
   ∃ Y,RX.DiskCuts.Partition R Q W cap P X U D J Y:=by
 classical
 let A:=X \ (U \ D)
 let Y (K:Region):=A.filter fun i=>boxSet (Q i)⊆ K
 have all (i:Fin n) (hi:i∈A):∃ K∈J,boxSet (Q i)⊆ K:=by
   have room:(interior (boxSet (Q i))).Nonempty:=by
     rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
     exact (Set.nonempty_Ioo.mpr (h.size i).1).prod (Set.nonempty_Ioo.mpr (h.size i).2)
   have conn:IsPreconnected (interior (boxSet (Q i))):=by
     rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
     exact isPreconnected_Ioo.prod isPreconnected_Ioo
   have openCover (p:Point) (hp:p∈interior (boxSet (Q i))) :
       ∃ K∈J,p∈interior K:=by
     obtain ⟨K,hK,inK⟩:=cover p (fits i (Finset.mem_sdiff.mp hi).1 (interior_subset hp))
     refine ⟨K,hK,?_⟩
     by_contra outside
     exact Set.disjoint_left.mp (safe i hi K hK) hp ⟨subset_closure inK,outside⟩
   obtain ⟨K,⟨hK,inside⟩,_⟩:=zbJ conn room apart openCover
   refine ⟨K,hK,?_⟩
   rw [←zbh (h.size i)]
   exact closure_minimal (inside.trans interior_subset) (zgp (disks K hK).1)
 refine ⟨Y,⟨ne,sub,cover,apart,disks,cost,?_,touch,?_,?_⟩⟩
 · intro i hi
   obtain ⟨K,hK,contained⟩:=all i hi
   exact Finset.mem_biUnion.mpr ⟨K,hK,Finset.mem_filter.mpr ⟨hi,contained⟩⟩
 · intro K _ i hi
   exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1
 · intro K hK
   exact Or.inr ⟨fun i hi=>(Finset.mem_filter.mp hi).2,
     (short K hK).le.trans small,Or.inr (short K hK)⟩
lemma zg3 {n:ℕ} {R:Fin n→ Box ℕ} {V X U D:Family n}
   {F P:Region} {Q:Fin n→ Box ℝ} (h:ShellFamily R V F Q) {W cap:ℕ}
   (J:Finset Region) (ne:J.Nonempty) (sub:∀ K∈J,K⊆ P)
   (cover:∀ p∈P,∃ K∈J,p∈K)
   (apart:(J:Set Region).PairwiseDisjoint interior) (disks:∀ K∈J,IsDisk K)
   (cost:sides P+(∑ K∈J,sides K)≤ W) (small:sides P≤ cap)
   (short:∀ K∈J,sides K< sides P) (fits:∀ i∈X,boxSet (Q i)⊆ P)
   (cut:Region) (newFrontier:∀ K∈J,frontier K⊆ frontier P∪cut)
   (outside:∀ K∈J,Disjoint cut (interior K))
   (avoid:∀ i∈X \ (U \ D),Disjoint (interior (boxSet (Q i))) cut)
   (hit:∀ i∈U,(boxSet (Q i)∩cut).Nonempty) :
   ∃ Y,RX.DiskCuts.Partition R Q W cap P X U D J Y:=by
 apply zg2 h J ne sub cover apart disks cost small short fits
 · intro i hi K hK
   apply Set.disjoint_left.mpr
   intro p shell boundary
   rcases newFrontier K hK boundary with old | onCut
   · exact old.2 (interior_mono (fits i (Finset.mem_sdiff.mp hi).1) shell)
   · exact Set.disjoint_left.mp (avoid i hi) shell onCut
 · intro i hi
   obtain ⟨p,shell,onCut⟩:=hit i hi
   exact ⟨p,shell,fun K hK=>Set.disjoint_left.mp (outside K hK) onCut⟩
end RP
namespace RP
open RX.Ranking RX.Definitions
private lemma zcp {a₁ a₂ b₁ b₂:ℝ} (ha:a₁≤ a₂) (hb:b₁≤ b₂) :
   Disjoint (Set.Icc a₁ a₂) (Set.Icc b₁ b₂)↔a₂< b₁∨b₂< a₁:=by
 simp only [Set.disjoint_iff_inter_eq_empty,Set.Icc_inter_Icc,Set.Icc_eq_empty_iff,
   not_le,inf_lt_iff,lt_sup_iff,not_lt_of_ge ha,not_lt_of_ge hb,false_or,or_false]
 exact or_comm
lemma zbF (A B:Box ℕ) (ha:proper A) (hb:proper B) :
   Disjoint (closed A) (closed B)↔separatedBy (·<·) A B:=by
 have hax:(A.x.lo:ℝ)≤ A.x.hi:=Nat.cast_le.mpr ha.1.le
 have hay:(A.y.lo:ℝ)≤ A.y.hi:=Nat.cast_le.mpr ha.2.le
 have hbx:(B.x.lo:ℝ)≤ B.x.hi:=Nat.cast_le.mpr hb.1.le
 have hby:(B.y.lo:ℝ)≤ B.y.hi:=Nat.cast_le.mpr hb.2.le
 simp only [closed,separatedBy,Set.disjoint_prod,zcp hax hbx,
   zcp hay hby,Nat.cast_lt,or_assoc]
end RP
namespace RP
open Finset RX.Definitions RX.Ranking RX.Regions
open RX.Dissection RX.DynamicProgram RWt.WeightedIndependentSet
variable {n:ℕ} (B:Fin n→ Box ℕ) (W:ℕ) (F:Region)
 (w:Fin n→ℚ)
lemma zeZ {P:Region} {i:Fin n} :
   i∈inside B P↔closed (B i)⊆ interior P:=by
 classical
 simp [inside]
lemma zee {P Q:Region} (h:Q⊆ P):inside B Q⊆ inside B P:=by
 intro i hi
 exact (zeZ B).mpr (((zeZ B).mp hi).trans (interior_mono h))
lemma zed (hb:∀ i,proper (B i)) {P Q:Region}
   (h:Disjoint (interior P) (interior Q)) :
   Compatible (graph B) (inside B P) (inside B Q):=by
 have sep (i) (hi:i∈inside B P) (j) (hj:j∈inside B Q) :=
   (zbF _ _ (hb i) (hb j)).mp
     (h.mono ((zeZ B).mp hi) ((zeZ B).mp hj))
 constructor
 · apply Finset.disjoint_left.mpr
   intro i hi hj
   have no:=sep i hi i hj
   rcases no with hx | hx | hy | hy
   · exact lt_asymm hx (hb i).1
   · exact lt_asymm hx (hb i).1
   · exact lt_asymm hy (hb i).2
   · exact lt_asymm hy (hb i).2
 · exact fun i hi j hj adj=>adj.2 (sep i hi j hj)
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Regions
open RX.Shells RX.DiskCuts RX.Dissection
open scoped BigOperators
lemma zco {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n}
   {F P H K:Region} {Q:Fin n→ Box ℝ} {i:Fin n} {W cap:ℕ}
   (h:ShellFamily R V F Q) (fit:∀ j∈X,boxSet (Q j)⊆ P) (mem:i∈X)
   (enclosed:closed (R i)⊆ interior H)
   (clear:∀ j∈X,j≠ i→ Disjoint H (boxSet (Q j)))
   (wall:frontier H⊆ K∪frontier P) (inH:K⊆ H)
   (J:Finset Region) (ne:J.Nonempty) (sub:∀ C∈J,C⊆ P)
   (cover:∀ p∈P,∃ C∈J,p∈C)
   (apart:(J:Set Region).PairwiseDisjoint interior)
   (disks:∀ C∈J,IsDisk C) (conn:∀ C∈J,IsPreconnected (interior C))
   (cost:sides P+(∑ C∈J,sides C)≤ W) (lim:∀ C∈J,sides C≤ cap)
   (front:∀ C∈J,frontier C⊆ frontier P∪K)
   (avoid:∀ C∈J,Disjoint K (interior C)) (outer:Disjoint K (interior H))
   (hc:IsClosed H) (rect:∀ j,proper (R j)) :
   ∃ Y,Partition R Q W cap P X ∅ ∅ J Y:=by
 classical
 have openCover {A:Region} (inside:A⊆ interior P) (away:Disjoint A K) :
     ∀ p∈A,∃ C∈J,p∈interior C:=by
   intro p hp
   obtain ⟨C,hC,inC⟩:=cover p (interior_subset (inside hp))
   refine ⟨C,hC,?_⟩
   by_contra out
   rcases front C hC ⟨subset_closure inC,out⟩ with old | onCut
   · exact old.2 (inside hp)
   · exact Set.disjoint_left.mp away hp onCut
 have rankNonempty:(closed (R i)).Nonempty :=
   (Set.nonempty_Icc.mpr (Nat.cast_le.mpr (rect i).1.le)).prod
     (Set.nonempty_Icc.mpr (Nat.cast_le.mpr (rect i).2.le))
 have rankConn:IsPreconnected (closed (R i)):=isPreconnected_Icc.prod isPreconnected_Icc
 have rankInside:closed (R i)⊆ interior P :=
   (h.encloses i).trans (interior_mono (fit i mem))
 obtain ⟨C₀,⟨hC₀,inC₀⟩,_⟩:=zbJ rankConn rankNonempty apart
   (openCover rankInside (outer.symm.mono_left enclosed))
 have childInH:interior C₀⊆ interior H:=by
   have union:interior C₀⊆ interior H∪Hᶜ:=by
     intro p hp
     by_cases inside:p∈H
     · left
       by_contra notInterior
       rcases wall ⟨subset_closure inside,notInterior⟩ with onCut | onParent
       · exact Set.disjoint_left.mp (avoid C₀ hC₀) onCut hp
       · exact onParent.2 (interior_mono (sub C₀ hC₀) hp)
     · exact Or.inr inside
   have dis:Disjoint (interior H) Hᶜ :=
     Set.disjoint_left.mpr (fun _ hi ho=>ho (interior_subset hi))
   rcases (conn C₀ hC₀).subset_or_subset isOpen_interior hc.isOpen_compl dis union
       with within | outside
   · exact within
   · obtain ⟨p,hp⟩:=rankNonempty
     exact (outside (inC₀ hp) (interior_subset (enclosed hp))).elim
 have assignRest (j:Fin n) (hj:j∈X) (different:j≠ i) :
     ∃ C∈J,C≠ C₀∧boxSet (Q j)⊆ C:=by
   have nonempty:(interior (boxSet (Q j))).Nonempty:=by
     rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
     exact (Set.nonempty_Ioo.mpr (h.size j).1).prod (Set.nonempty_Ioo.mpr (h.size j).2)
   have connected:IsPreconnected (interior (boxSet (Q j))):=by
     rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
     exact isPreconnected_Ioo.prod isPreconnected_Ioo
   have separate:=clear j hj different
   obtain ⟨C,⟨hC,inner⟩,_⟩:=zbJ connected nonempty apart
     (openCover (interior_mono (fit j hj)) (separate.symm.mono interior_subset inH))
   have notFirst:C≠ C₀:=by
     intro eq
     obtain ⟨p,hp⟩:=nonempty
     exact Set.disjoint_left.mp separate
       (interior_subset (childInH (eq ▸ inner hp))) (interior_subset hp)
   refine ⟨C,hC,notFirst,?_⟩
   rw [←zbh (h.size j)]
   exact closure_minimal (inner.trans interior_subset) (zgp (disks C hC).1)
 let Y (C:Region):=if C= C₀ then {i} else X.filter (fun j=>j≠ i∧boxSet (Q j)⊆ C)
 refine ⟨Y,⟨ne,sub,cover,apart,disks,cost,?_,by simp,?_,?_⟩⟩
 · intro j hj
   have inX:j∈X:=by simpa using hj
   by_cases same:j= i
   · subst j
     exact Finset.mem_biUnion.mpr ⟨C₀,hC₀,by simp [Y]⟩
   · obtain ⟨C,hC,notFirst,placed⟩:=assignRest j inX same
     exact Finset.mem_biUnion.mpr ⟨C,hC,by simp [Y,notFirst,inX,same,placed]⟩
 · intro C _ j hj
   by_cases same:C= C₀
   · have eq:j= i:=by simpa [Y,same] using hj
     exact eq.symm ▸ mem
   · exact (Finset.mem_filter.mp (by simpa only [Y,if_neg same] using hj)).1
 · intro C hC
   by_cases same:C= C₀
   · subst C
     left
     have single:Y C₀={i}:=by simp [Y]
     rw [single]
     exact ⟨by simp,Finset.singleton_subset_iff.mpr ((zeZ R).mpr inC₀)⟩
   · right
     have assigned (j:Fin n) (hj:j∈Y C):j∈X∧j≠ i∧boxSet (Q j)⊆ C :=
       Finset.mem_filter.mp (by simpa only [Y,if_neg same] using hj)
     refine ⟨fun j hj=>(assigned j hj).2.2,lim C hC,Or.inl ?_⟩
     intro all
     exact (assigned i (all.symm ▸ mem)).2.1 rfl
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
open RX.GridIndex RX.IndexTree RX.GridNetwork
open RX.Spines RX.SegmentTrees RX.Shells RX.Winding
open RX.DiskCuts RX.LinkChains RX.Guides
variable {n:ℕ} {R:Fin n→ Box ℕ} {V X:Family n} {F P:Region}
 {Q:Fin n→ Box ℝ} {S:Fin n→ Segment} {T:Family n} {k:ℕ}
open RX.Shortcuts RX.Detours
variable {A:Family n} {l m:ℕ} {x y:ℕ→ Point} {p q:Point} {Z:Region}
open RX.Drawing RX.PreparedShells
variable {r s:Point} {U D H E:Family n} {K:Region}
open RX.DiskFaces RX.BoundaryRays RX.Corridors
variable {J:Finset Region}
open RX.Dissection RX.DynamicProgram  RWt.WeightedIndependentSet
variable {N:ℕ}
lemma zb8 (split:DiskSplitting) (rect:∀ i,proper (R i))
   (h:ShellFamily R V F Q) (disk:IsDisk P) (sub:X⊆ V)
   (fit:∀ i∈X,boxSet (Q i)⊆ P) (ne:X.Nonempty)
   (pos:2≤ N) (small:sides P≤224*N) :
   ∃ J Y,Partition R Q (300000*N^2) (256*N) P X ∅ ∅ J Y:=by
 obtain ⟨i,hi,e,inside,top,enclosed,clear⟩:=zfN rect h disk.1 sub fit ne
 have first:(e.b,e.w)∈frontier P:=top ⟨⟨le_rfl,e.bc.le⟩,rfl⟩
 have last:(e.c,e.w)∈frontier P:=top ⟨⟨e.bc.le,le_rfl⟩,rfl⟩
 have diff:(e.b,e.w)≠(e.c,e.w):=fun eq=>e.bc.ne (congrArg Prod.fst eq)
 have closed:IsClosed (room e) :=
   (isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc)
 have front:wall e⊆ frontier (room e):=by rw [zb5]; exact Set.subset_union_left
 have stored:wall e⊆ room e:=front.trans closed.frontier_subset
 have path:=zb4 e
 obtain ⟨J,fa⟩:=split disk first last diff path (stored.trans inside)
 obtain ⟨cost,few,_⟩:=zc7 disk.1 path diff (stored.trans inside) fa
 have limit:=zc8 (N:=N) (a:=sides P) (by omega) (by omega) (by omega) cost
 refine ⟨J,zco h fit hi enclosed clear ?_ stored J fa.ne fa.sub fa.cover fa.apart
   fa.disks fa.conn limit ?_ fa.front fa.avoid ?_ closed rect⟩
 · rw [zb5]
   exact Set.union_subset_union Set.Subset.rfl top
 · intro C hc
   have:=few C hc
   omega
 · exact Set.disjoint_left.mpr fun _ hw=>(front hw).2
lemma zaX (split:DiskSplitting) (h:ShellFamily R V F Q)
   (disk:IsDisk P) (fit:∀ i∈X,boxSet (Q i)⊆ P)
   (bal:balanced P p q) (cut:ArcCut P X Q U D p q m)
   (pos:2≤ N) (large:224*N< sides P) (cap:sides P≤256*N) (short:m+1≤7*N) :
   ∃ J Y,Partition R Q (300000*N^2) (256*N) P X U D J Y:=by
 obtain ⟨K,path,inside,avoid,hit⟩:=cut
 obtain ⟨J,fa⟩:=split disk bal.1 bal.2.1 bal.2.2.1 path inside
 obtain ⟨cost,_,drop⟩:=zc7 disk.1 path bal.2.2.1 inside fa
 have limit:=zc8 (by omega) cap short cost
 refine ⟨J,zg3 h J fa.ne fa.sub fa.cover fa.apart fa.disks limit cap
   (drop bal (by omega)) fit K fa.front fa.avoid (fun i hi=>(avoid i hi).symm) ?_⟩
 intro i hi
 rw [Set.inter_comm]
 exact hit i hi
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Regions
open RX.Shells RX.Dissection RX.DiskCuts
lemma zdB {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n} {F P:Region}
   {Q:Fin n→ Box ℝ} {W cap:ℕ} {X U D:Family n} {J:Finset Region}
   {Y:Region→ Family n} (h:ShellFamily R V F Q) (rect:∀ i,proper (R i))
   (part:RX.DiskCuts.Partition R Q W cap P X U D J Y)
   (all:fresh V Q P⊆ X) :
   (J:Set Region).PairwiseDisjoint (fresh V Q) ∧
     ∀ K∈J,fresh V Q K⊆ fresh V Q P \ U∧fresh V Q K⊆ Y K:=by
 classical
 have freshInside (K:Region):fresh V Q K⊆ inside R K:=by
   intro i hi
   have inBox:=(Finset.mem_filter.mp hi).2
   exact (zeZ R).mpr ((h.encloses i).trans
     (interior_mono (inBox.trans interior_subset)))
 have apart (K L:Region) (hK:K∈J) (hL:L∈J) (ne:K≠ L) :
     Disjoint (inside R K) (inside R L) :=
   (zed R rect (part.apart hK hL ne)).1
 refine ⟨fun K hK L hL ne=>(apart K L hK hL ne).mono (freshInside K) (freshInside L),?_⟩
 intro K hK
 have unspent:fresh V Q K⊆ fresh V Q P \ U:=by
   intro i hi
   obtain ⟨orig,shell⟩:=Finset.mem_filter.mp hi
   refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
     ⟨orig,shell.trans (interior_mono (part.sub K hK))⟩,?_⟩
   intro charged
   obtain ⟨p,inShell,avoids⟩:=part.touch i charged
   exact avoids K hK (shell inShell)
 refine ⟨unspent,?_⟩
 intro i hi
 obtain ⟨inParent,notSpent⟩:=Finset.mem_sdiff.mp (unspent hi)
 have remains:i∈X \ (U \ D) :=
   Finset.mem_sdiff.mpr ⟨all inParent,fun spent=>notSpent (Finset.mem_sdiff.mp spent).1⟩
 obtain ⟨L,hL,inL⟩:=Finset.mem_biUnion.mp (part.survive remains)
 have inSide:i∈inside R L:=by
   rcases part.next L hL with leaf | deeper
   · exact leaf.2 inL
   · exact (zeZ R).mpr ((h.encloses i).trans (interior_mono (deeper.1 i inL)))
 have same:K= L:=by
   by_contra different
   exact Finset.disjoint_left.mp (apart K L hK hL different) (freshInside K hi) inSide
 exact same.symm ▸ inL
end RP
namespace RP
open RX.Definitions
open scoped BigOperators
lemma zdC {n:ℕ} {α:Type} (J:Finset α)
   (Y Z G:α→ Family n) (X H U D:Family n) (w g:Fin n→ℚ)
   (nw:∀ i,0≤ w i) (ng:∀ i,0≤ g i)
   (survive:X \ (U \ D)⊆ J.biUnion Y)
   (drop:∑ i∈U \ D,w i≤∑ i∈U,g i)
   (inside:∀ j∈J,G j⊆ H \ U) (fresh:U⊆ H)
   (once:(J:Set α).PairwiseDisjoint G)
   (apart:(J:Set α).PairwiseDisjoint Z)
   (bound:∀ j∈J,(∑ i∈Y j,w i)≤(∑ i∈Z j,w i)+∑ i∈G j,g i) :
   (∑ i∈X,w i)≤(∑ i∈J.biUnion Z,w i)+∑ i∈H,g i:=by
 let weight (S:Family n):=∑ i∈S,w i
 let charge (S:Family n):=∑ i∈S,g i
 have weightMono:Monotone weight:=fun _ _ incl =>
   Finset.sum_le_sum_of_subset_of_nonneg incl (fun i _ _=>nw i)
 have chargeMono:Monotone charge:=fun _ _ incl =>
   Finset.sum_le_sum_of_subset_of_nonneg incl (fun i _ _=>ng i)
 have unionWeight {A B:Family n}:weight (A∪B)≤ weight A+ weight B:=by
   have count:weight (A∪B)+ weight (A∩B)= weight A+ weight B :=
     Finset.sum_union_inter (f:=w)
   have nonnegative:0≤ weight (A∩B):=Finset.sum_nonneg (fun i _=>nw i)
   exact (le_add_of_nonneg_right nonnegative).trans_eq count
 have survivors:weight (X \ (U \ D))≤∑ j∈J,weight (Y j):=by
   refine (weightMono survive).trans ?_
   have sum:=J.apply_sup_le_sum (f:=weight) (s:=Y) (by simp [weight])
     (fun {A B}=>unionWeight (A:=A) (B:=B))
   rwa [Finset.sup_eq_biUnion] at sum
 have dropped:weight (X∩(U \ D))≤ charge U :=
   (weightMono Finset.inter_subset_right).trans drop
 have partition:weight (X \ (U \ D))+ weight (X∩(U \ D))= weight X:=by
   simpa only [Finset.sdiff_inter_self_left] using
     (Finset.sum_sdiff (f:=w) (Finset.inter_subset_left:X∩(U \ D)⊆ X))
 have chargeUsed:∑ j∈J,charge (G j)≤ charge (H \ U):=by
   have sum:charge (J.biUnion G)=∑ j∈J,charge (G j) :=
     Finset.sum_biUnion (f:=g) once
   rw [←sum]
   exact chargeMono (Finset.biUnion_subset.mpr inside)
 have chargePartition:charge (H \ U)+ charge U= charge H:=Finset.sum_sdiff (f:=g) fresh
 have zSum:weight (J.biUnion Z)=∑ j∈J,weight (Z j):=Finset.sum_biUnion (f:=w) apart
 have indexed:(∑ j∈J,weight (Y j))≤ weight (J.biUnion Z)+∑ j∈J,charge (G j):=by
   have comparison :
       (∑ j∈J,weight (Y j))≤∑ j∈J,(weight (Z j)+ charge (G j)) :=
     Finset.sum_le_sum bound
   have distribute :
       (∑ j∈J,(weight (Z j)+ charge (G j))) =
         (∑ j∈J,weight (Z j))+∑ j∈J,charge (G j):=Finset.sum_add_distrib
   exact (comparison.trans_eq distribute).trans_eq (congrArg (·+∑ j∈J,charge (G j)) zSum.symm)
 have parent:weight X≤(∑ j∈J,weight (Y j))+ charge U :=
   partition ▸ add_le_add survivors dropped
 have combined:(∑ j∈J,charge (G j))+ charge U≤ charge H :=
   (add_le_add chargeUsed le_rfl).trans_eq chargePartition
 change weight X≤ weight (J.biUnion Z)+ charge H
 refine parent.trans ((add_le_add indexed le_rfl).trans ?_)
 rw [add_assoc]
 exact add_le_add le_rfl combined
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Regions
open RX.Spines RX.Shells RX.AxisWindows
open scoped Classical
private lemma zfC (s:Segment) (Q:Box ℝ) :
   (points s∩boxSet Q).Nonempty ↔
     if s.vertical then
       s.level∈Set.Icc Q.x.lo Q.x.hi∧(Set.Icc s.lo s.hi∩Set.Icc Q.y.lo Q.y.hi).Nonempty
     else
       s.level∈Set.Icc Q.y.lo Q.y.hi∧(Set.Icc s.lo s.hi∩Set.Icc Q.x.lo Q.x.hi).Nonempty:=by
 cases dir:s.vertical
 · rw [show points s= Set.Icc s.lo s.hi ×ˢ {s.level} by simp [points,dir,trace]]
   simp only [Bool.false_eq_true,if_false]
   constructor
   · rintro ⟨⟨x,y⟩,⟨alongS,level⟩,inBox⟩
     obtain rfl:=Set.mem_singleton_iff.mp level
     exact ⟨inBox.2,x,alongS,inBox.1⟩
   · rintro ⟨level,x,inS,inQ⟩
     exact ⟨(x,s.level),⟨inS,rfl⟩,inQ,level⟩
 · rw [show points s={s.level} ×ˢ Set.Icc s.lo s.hi by simp [points,dir]]
   simp only [if_true]
   constructor
   · rintro ⟨⟨x,y⟩,⟨level,alongS⟩,inBox⟩
     obtain rfl:=Set.mem_singleton_iff.mp level
     exact ⟨inBox.1,y,alongS,inBox.2⟩
   · rintro ⟨level,y,inS,inQ⟩
     exact ⟨(s.level,y),⟨rfl,inS⟩,level,inQ⟩
private lemma zcb (s:Segment) {Q:Box ℝ} (size:proper Q)
   (hit:(points s∩boxSet Q).Nonempty)
   (span:if s.vertical then s.lo≤ Q.y.lo∧Q.y.hi≤ s.hi else s.lo≤ Q.x.lo∧Q.x.hi≤ s.hi) :
   (points s∩points (central Q size (!s.vertical))).Nonempty:=by
 have level:=(zfC s Q).mp hit
 cases dir:s.vertical
 · simp only [dir,Bool.false_eq_true,if_false] at level span
   have mid:(Q.x.lo+Q.x.hi)/2∈Set.Icc Q.x.lo Q.x.hi :=
     ⟨by linarith [size.1],by linarith [size.1]⟩
   rw [show points s= Set.Icc s.lo s.hi ×ˢ {s.level} by simp [points,dir,trace]]
   have center:points (central Q size true) =
       {(Q.x.lo+Q.x.hi)/2} ×ˢ Set.Icc Q.y.lo Q.y.hi:=rfl
   rw [Bool.not_false,center]
   exact ⟨((Q.x.lo+Q.x.hi)/2,s.level),⟨⟨span.1.trans mid.1,mid.2.trans span.2⟩,rfl⟩,rfl,level.1⟩
 · simp only [dir,if_true] at level span
   have mid:(Q.y.lo+Q.y.hi)/2∈Set.Icc Q.y.lo Q.y.hi :=
     ⟨by linarith [size.2],by linarith [size.2]⟩
   rw [show points s={s.level} ×ˢ Set.Icc s.lo s.hi by simp [points,dir]]
   have center:points (central Q size false) =
       Set.Icc Q.x.lo Q.x.hi ×ˢ {(Q.y.lo+Q.y.hi)/2}:=rfl
   rw [Bool.not_true,center]
   exact ⟨(s.level,(Q.y.lo+Q.y.hi)/2),⟨rfl,⟨span.1.trans mid.1,mid.2.trans span.2⟩⟩,level.1,rfl⟩
private lemma zbK {n:ℕ} (U A:Family n) (key lo hi:Fin n→ℝ)
   {level start stop:ℝ}
   (scan:∀ i∈U,level∈Set.Icc (lo i) (hi i)∧key i∈Set.Icc start stop)
   (includeHit:∀ i∈A,level∈Set.Icc (lo i) (hi i)→ key i∈Set.Icc start stop→ i∈U) :
   consecutive (active A lo hi level false) key (U∩A):=by
 constructor
 · intro i hiU
   obtain ⟨seen,inA⟩:=Finset.mem_inter.mp hiU
   exact Finset.mem_filter.mpr ⟨inA,(scan i seen).1⟩
 · intro i hiU j hjU k hkA low high
   obtain ⟨inA,inLevel⟩:=Finset.mem_filter.mp hkA
   have startI:=(scan i (Finset.mem_inter.mp hiU).1).2.1
   have stopJ:=(scan j (Finset.mem_inter.mp hjU).1).2.2
   exact Finset.mem_inter.mpr ⟨includeHit k inA inLevel ⟨startI.trans low,high.trans stopJ⟩,inA⟩
lemma zg4 {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n} {F:Region}
   {Q:Fin n→ Box ℝ} (h:ShellFamily R V F Q) (s:Segment) (U:Family n) (sub:U⊆ V)
   (meet:∀ i∈V,i∈U↔(points s∩boxSet (Q i)).Nonempty)
   (span:∀ i∈U,if s.vertical then s.lo≤(Q i).y.lo∧(Q i).y.hi≤ s.hi
     else s.lo≤(Q i).x.lo∧(Q i).x.hi≤ s.hi) :
   (∀ i∈U,(points s∩points (central (Q i) (h.size i) (!s.vertical))).Nonempty) ∧
   ∀ A⊆ V,if s.vertical then
     consecutive (active A (fun i=>(Q i).x.lo) (fun i=>(Q i).x.hi) s.level false)
       (fun i=>(Q i).y.lo) (U∩A)
     else
     consecutive (active A (fun i=>(Q i).y.lo) (fun i=>(Q i).y.hi) s.level false)
       (fun i=>(Q i).x.lo) (U∩A):=by
 have hit (i) (hi:i∈U):=(meet i (sub hi)).mp hi
 refine ⟨fun i hi=>zcb s (h.size i) (hit i hi) (span i hi),?_⟩
 intro A subA
 cases dir:s.vertical
 · simp only [if_false,Bool.false_eq_true]
   apply zbK U A (fun i=>(Q i).x.lo) (fun i=>(Q i).y.lo)
     (fun i=>(Q i).y.hi) (start:=s.lo) (stop:=s.hi)
   · intro i hi
     have level:=(zfC s (Q i)).mp (hit i hi)
     have covered:=span i hi
     simp only [dir,Bool.false_eq_true,if_false] at level covered
     exact ⟨level.1,covered.1,(h.size i).1.le.trans covered.2⟩
   · intro i hi level atLo
     apply (meet i (subA hi)).mpr
     apply (zfC s (Q i)).mpr
     simpa only [dir,Bool.false_eq_true,if_false] using
       (show s.level∈Set.Icc (Q i).y.lo (Q i).y.hi ∧
         (Set.Icc s.lo s.hi∩Set.Icc (Q i).x.lo (Q i).x.hi).Nonempty
         from ⟨level,(Q i).x.lo,atLo,le_rfl,(h.size i).1.le⟩)
 · simp only [if_true]
   apply zbK U A (fun i=>(Q i).y.lo) (fun i=>(Q i).x.lo)
     (fun i=>(Q i).x.hi) (start:=s.lo) (stop:=s.hi)
   · intro i hi
     have level:=(zfC s (Q i)).mp (hit i hi)
     have covered:=span i hi
     simp only [dir,if_true] at level covered
     exact ⟨level.1,covered.1,(h.size i).2.le.trans covered.2⟩
   · intro i hi level atLo
     apply (meet i (subA hi)).mpr
     apply (zfC s (Q i)).mpr
     simpa only [dir,if_true] using
       (show s.level∈Set.Icc (Q i).x.lo (Q i).x.hi ∧
         (Set.Icc s.lo s.hi∩Set.Icc (Q i).y.lo (Q i).y.hi).Nonempty
         from ⟨level,(Q i).y.lo,atLo,le_rfl,(h.size i).2.le⟩)
end RP
namespace RP
open RX.Definitions RX.AxisWindows
open scoped Classical
lemma zaa {n:ℕ} (V:Family n) (lo hi:Fin n→ℝ) (x:ℝ)
   (relevant:Fin n→ Prop) (someLow:∃ j∈V,relevant j∧lo j≤ x) :
   ∃ j∈V,∃ after:Bool,relevant j ∧
     ∀ k,relevant k →
       (k∈active V lo hi x false ↔
         k∈active V lo hi (if after then hi j else lo j) after):=by
 let time (e:Fin n× Bool):=if e.2 then hi e.1 else lo e.1
 let E:=(V.product (Finset.univ:Finset Bool)).filter
   (fun e=>relevant e.1∧if e.2 then time e< x else time e≤ x)
 let rank (e:Fin n× Bool):ℝ ×ₗ Bool:=toLex (time e,e.2)
 have low_mem (k:Fin n) (hk:k∈V) (rel:relevant k) (le:lo k≤ x) :
     (k,false)∈E:=Finset.mem_filter.mpr
       ⟨Finset.mem_product.mpr ⟨hk,Finset.mem_univ _⟩,rel,le⟩
 have high_mem (k:Fin n) (hk:k∈V) (rel:relevant k) (lt:hi k< x) :
     (k,true)∈E:=Finset.mem_filter.mpr
       ⟨Finset.mem_product.mpr ⟨hk,Finset.mem_univ _⟩,rel,lt⟩
 obtain ⟨k,hk,rel,low⟩:=someLow
 obtain ⟨⟨j,after⟩,last,maximum⟩ :=
   Finset.exists_max_image E rank ⟨(k,false),low_mem k hk rel low⟩
 obtain ⟨whereLast,lastRel,lastTime⟩:=Finset.mem_filter.mp last
 let y:=time (j,after)
 have y_le:y≤ x:=by
   cases after
   · exact lastTime
   · exact (show y< x from lastTime).le
 refine ⟨j,(Finset.mem_product.mp whereLast).1,after,lastRel,?_⟩
 intro i iRel
 by_cases hv:i∈V
 · have loAgree:lo i≤ x↔lo i≤ y:=by
     refine ⟨fun le=>?_,fun le=>le.trans y_le⟩
     exact (Prod.Lex.toLex_le_toLex'.mp (maximum _ (low_mem i hv iRel le))).1
   have hiAgree:x≤ hi i↔if after then y< hi i else y≤ hi i:=by
     constructor
     · intro le
       cases after
       · exact y_le.trans le
       · exact (show y< x from lastTime).trans_le le
     · intro now
       by_contra no
       have bound:hi i≤ y∧(hi i= y→ true≤ after) :=
         Prod.Lex.toLex_le_toLex'.mp (maximum _ (high_mem i hv iRel (lt_of_not_ge no)))
       cases after
       · have equal:hi i= y:=le_antisymm bound.1 now
         exact (show ¬ true≤ false by decide) (bound.2 equal)
       · exact (not_lt_of_ge bound.1) now
   simpa only [active,Finset.mem_filter,hv,true_and,Bool.false_eq_true,if_false,y,time] using
     and_congr loAgree hiAgree
 · simp [active,hv]
lemma zic {n:ℕ} {V:Family n} {key lo hi:Fin n→ℝ} {t:ℕ}
   (ht:0< t) {W:Family n} (h:window V key lo hi t W) :
   ∃ j∈V,∃ after:Bool,straddles key W j ∧
     consecutive (active V lo hi (if after then hi j else lo j) after) key W:=by
 obtain ⟨card,x,atX⟩:=h
 have member (i:Fin n) (hiW:i∈W):straddles key W i :=
   ⟨i,hiW,i,hiW,le_rfl,le_rfl⟩
 obtain ⟨i,hiW⟩:=Finset.card_pos.mp (card.symm ▸ ht)
 have hit:=Finset.mem_filter.mp (atX.1 hiW)
 obtain ⟨j,hj,after,straddlesJ,agree⟩ :=
   zaa V lo hi x (straddles key W) ⟨i,hit.1,member i hiW,hit.2.1⟩
 refine ⟨j,hj,after,straddlesJ,?_⟩
 refine ⟨fun i hiW=>(agree i (member i hiW)).mp (atX.1 hiW),?_⟩
 intro l hl u hu k hk low high
 exact atX.2 l hl u hu k ((agree k ⟨l,hl,u,hu,low,high⟩).mpr hk) low high
end RP
namespace RP
open RX.Definitions RX.AxisWindows
open scoped Classical
private lemma zc1 {α:Type} {L R:Finset α}
   (size:L.card= R.card) (compare:L⊆ R∨R⊆ L):L= R:=by
 rcases compare with lr | rl
 · exact Finset.eq_of_subset_of_card_le lr size.ge
 · exact (Finset.eq_of_subset_of_card_le rl size.le).symm
lemma zid {n:ℕ} {A W U:Family n} {key:Fin n→ℝ} {k:Fin n}
   (hW:consecutive A key W) (hU:consecutive A key U)
   (sW:straddles key W k) (sU:straddles key U k)
   (hc:W.card= U.card) (he:earlier key W k= earlier key U k):W= U:=by
 obtain ⟨wL,hwL,wR,hwR,wBefore,wAfter⟩:=sW
 obtain ⟨uL,huL,uR,huR,uBefore,uAfter⟩:=sU
 let L (F:Family n):=F.filter (fun i=>key i< key k)
 let R (F:Family n):=F.filter (fun i=>¬ key i< key k)
 have leftComparable:L W⊆ L U∨L U⊆ L W:=by
   by_cases sub:L W⊆ L U
   · exact Or.inl sub
   · right
     obtain ⟨i,hi,outside⟩:=Finset.not_subset.mp sub
     have ⟨iw,ik⟩:=Finset.mem_filter.mp hi
     intro j hj
     have ⟨ju,jk⟩:=Finset.mem_filter.mp hj
     have ij:key i< key j:=by
       apply lt_of_not_ge
       intro ji
       have iu:=hU.2 j ju uR huR i (hW.1 iw) ji (ik.le.trans uAfter)
       exact outside (Finset.mem_filter.mpr ⟨iu,ik⟩)
     have jw:=hW.2 i iw wR hwR j (hU.1 ju) ij.le (jk.le.trans wAfter)
     exact Finset.mem_filter.mpr ⟨jw,jk⟩
 have rightComparable:R W⊆ R U∨R U⊆ R W:=by
   by_cases sub:R W⊆ R U
   · exact Or.inl sub
   · right
     obtain ⟨i,hi,outside⟩:=Finset.not_subset.mp sub
     have ⟨iw,ik⟩:=Finset.mem_filter.mp hi
     intro j hj
     have ⟨ju,jk⟩:=Finset.mem_filter.mp hj
     have ji:key j< key i:=by
       apply lt_of_not_ge
       intro ij
       have iu:=hU.2 uL huL j ju i (hW.1 iw) (uBefore.trans (le_of_not_gt ik)) ij
       exact outside (Finset.mem_filter.mpr ⟨iu,ik⟩)
     have jw:=hW.2 wL hwL i iw j (hU.1 ju) (wBefore.trans (le_of_not_gt jk)) ji.le
     exact Finset.mem_filter.mpr ⟨jw,jk⟩
 have leftCard:(L W).card=(L U).card:=he
 have rightCard:(R W).card=(R U).card:=by
   have w:(L W).card+(R W).card= W.card:=Finset.card_filter_add_card_filter_not ..
   have u:(L U).card+(R U).card= U.card:=Finset.card_filter_add_card_filter_not ..
   omega
 have leftEq:=zc1 leftCard leftComparable
 have rightEq:=zc1 rightCard rightComparable
 ext i
 by_cases before:key i< key k
 · simpa [L,before] using (Finset.ext_iff.mp leftEq i)
 · simpa [R,le_of_not_gt before] using (Finset.ext_iff.mp rightEq i)
lemma zfh {n:ℕ} {W:Family n} {key:Fin n→ℝ} {k:Fin n}
   (hs:straddles key W k):earlier key W k< W.card:=by
 obtain ⟨_,_,j,hj,_,after⟩:=hs
 let R:=W.filter (fun i=>¬ key i< key k)
 have pos:0< R.card :=
   Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,not_lt_of_ge after⟩⟩
 have total:earlier key W k+ R.card= W.card:=Finset.card_filter_add_card_filter_not ..
 omega
end RP
namespace RP
open RX.Definitions RX.AxisWindows
lemma zca {n:ℕ} (V:Family n) (key lo hi:Fin n→ℝ)
   (t:ℕ) (ht:0< t):(windows V key lo hi t).card≤2* V.card* t:=by
 classical
 let F:=windows V key lo hi t
 have contains (W:(F:Set (Family n))):window V key lo hi t W.val :=
   (Finset.mem_filter.mp W.property).2
 choose j member after straddling event using fun W=>zic ht (contains W)
 let code (W:(F:Set (Family n))):Fin n× Bool×ℕ :=
   (j W,after W,earlier key W.val (j W))
 let slots:=V ×ˢ ((Finset.univ:Finset Bool) ×ˢ Finset.range t)
 have atSlot:Set.MapsTo code (F.attach:Set (F:Set (Family n))) (slots:Set _):=by
   intro W _
   have bound:earlier key W.val (j W)< t:=by
     rw [←(contains W).1]
     exact zfh (straddling W)
   exact Finset.mem_product.mpr ⟨member W,Finset.mem_product.mpr
     ⟨Finset.mem_univ _,Finset.mem_range.mpr bound⟩⟩
 have unique:Function.Injective code:=by
   intro W U same
   have sameShell:j W= j U:=congrArg Prod.fst same
   have sameSide:after W= after U:=congrArg (fun p=>p.2.1) same
   have offsets:earlier key W.val (j W)= earlier key U.val (j W):=by
     simpa only [code,sameShell] using congrArg (fun p=>p.2.2) same
   have uStraddle:=straddling U
   have uEvent:=event U
   rw [←sameShell] at uStraddle
   rw [←sameShell,←sameSide] at uEvent
   apply Subtype.ext
   exact zid (event W) uEvent (straddling W) uStraddle
     ((contains W).1.trans (contains U).1.symm) offsets
 calc
   F.card= F.attach.card:=Finset.card_attach.symm
   _≤ slots.card:=Finset.card_le_card_of_injOn code atSlot unique.injOn
   _=2* V.card* t:=by
     simp only [slots,Finset.card_product,Finset.card_univ,Fintype.card_bool,Finset.card_range]
     ac_rfl
end RP
namespace RP
open scoped Classical
open Finset
private noncomputable def orientationMoment {n:ℕ} (W:Finset (Fin n)) (v:Bool)
   (b:Fin n→ Bool):ℝ :=
 ∏ i∈W,if b i= v then 1 / 2 else 3 / 2
private lemma zfw {n:ℕ} (W:Finset (Fin n)) (v:Bool) :
   (∑ b:Fin n→ Bool,orientationMoment W v b) =
     ((Finset.univ:Finset (Fin n→ Bool)).card:ℝ):=by
 let factor (i:Fin n) (color:Bool):ℝ :=
   if i∈W then if color= v then 1 / 2 else 3 / 2 else 1
 have total (i:Fin n):(∑ color:Bool,factor i color)=2:=by
   by_cases hi:i∈W <;> cases v <;> norm_num [factor,hi,Fintype.univ_bool]
 calc
   _=∑ b:Fin n→ Bool,∏ i:Fin n,factor i (b i) :=
     Finset.sum_congr rfl fun b _ =>
       (Fintype.prod_ite_mem W (fun i=>if b i= v then (1 / 2:ℝ) else 3 / 2)).symm
   _=∏ i:Fin n,∑ color:Bool,factor i color:=(Fintype.prod_sum factor).symm
   _=∏ _:Fin n,(2:ℝ):=Finset.prod_congr rfl (fun i _=>total i)
   _= _:=by simp
private lemma zc4:Real.exp (1 / 2)≤27 / 16:=by
 apply (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num) (by decide:(2:ℕ)≠0)).mp
 rw [←Real.exp_nat_mul,show (2:ℕ)*(1 / 2:ℝ)=1 by norm_num]
 exact Real.exp_one_lt_d9.le.trans (by norm_num)
private lemma zex {n:ℕ} (W:Finset (Fin n)) (v:Bool)
   (b:Fin n→ Bool) (rare:4*(W.filter (fun i=>b i= v)).card< W.card) :
   Real.exp ((W.card:ℝ) / 8)≤ orientationMoment W v b:=by
 let matchCount:=(W.filter (fun i=>b i= v)).card
 let others:=(W.filter (fun i=>b i≠ v)).card
 have counts:matchCount+ others= W.card :=
   Finset.card_filter_add_card_filter_not (s:=W) (fun i=>b i= v)
 have moment:orientationMoment W v b*(3:ℝ)^matchCount=(3 / 2:ℝ)^W.card:=by
   unfold orientationMoment
   rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
   change (1 / 2:ℝ)^matchCount*(3 / 2:ℝ)^others*(3:ℝ)^matchCount= _
   calc
     _=(1 / 2*3:ℝ)^matchCount*(3 / 2:ℝ)^others:=by rw [mul_pow]; exact mul_right_comm _ _ _
     _= _:=by rw [show (1 / 2*3:ℝ)=3 / 2 by norm_num,←pow_add,counts]
 have expFourth:Real.exp ((W.card:ℝ) / 8)^4= Real.exp (1 / 2)^W.card:=by
   rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
   congr 1
   push_cast
   ring
 have momentFourth :
     orientationMoment W v b ^ 4*(3:ℝ)^(4* matchCount)=((3 / 2:ℝ)^4)^W.card:=by
   calc
     _=(orientationMoment W v b*(3:ℝ)^matchCount)^4:=by
       rw [mul_pow,←pow_mul,Nat.mul_comm matchCount 4]
     _=((3 / 2:ℝ)^W.card)^4:=congrArg (fun x:ℝ=>x^4) moment
     _= _:=by rw [←pow_mul,←pow_mul,Nat.mul_comm W.card 4]
 have scaled:Real.exp (1 / 2)*3≤(3 / 2:ℝ)^4:=by
   calc
     _≤(27 / 16:ℝ)*3:=mul_le_mul_of_nonneg_right zc4 (by norm_num)
     _= _:=by norm_num
 have cmp:Real.exp ((W.card:ℝ) / 8)^4*(3:ℝ)^(4* matchCount) ≤
     orientationMoment W v b ^ 4*(3:ℝ)^(4* matchCount):=by
   rw [expFourth,momentFourth]
   calc
     _≤ Real.exp (1 / 2)^W.card*(3:ℝ)^W.card :=
       mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) rare.le) (by positivity)
     _=(Real.exp (1 / 2)*3)^W.card:=(mul_pow _ _ _).symm
     _≤ _:=pow_le_pow_left₀ (by positivity) scaled _
 have powers:=le_of_mul_le_mul_right cmp (by positivity)
 have nonnegative:0≤ orientationMoment W v b :=
   Finset.prod_nonneg fun i _=>by split <;> norm_num
 exact (pow_le_pow_iff_left₀ (Real.exp_nonneg _) nonnegative (by decide:(4:ℕ)≠0)).mp powers
lemma zfx (n:ℕ) (W:Finset (Fin n)) (v:Bool) :
   (((Finset.univ:Finset (Fin n→ Bool)).filter
     (fun b=>4*(W.filter (fun i=>b i= v)).card< W.card)).card:ℝ) ≤
     Real.exp (-(W.card:ℝ) / 8)*((Finset.univ:Finset (Fin n→ Bool)).card:ℝ):=by
 let bad:=(Finset.univ:Finset (Fin n→ Bool)).filter
   (fun b=>4*(W.filter (fun i=>b i= v)).card< W.card)
 have bound:(bad.card:ℝ)* Real.exp ((W.card:ℝ) / 8) ≤
     ((Finset.univ:Finset (Fin n→ Bool)).card:ℝ):=by
   calc
     _=∑ _∈bad,Real.exp ((W.card:ℝ) / 8):=by simp
     _≤∑ b∈bad,orientationMoment W v b :=
       Finset.sum_le_sum fun b hb=>zex W v b (Finset.mem_filter.mp hb).2
     _≤∑ b:Fin n→ Bool,orientationMoment W v b:=by
       apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
       intro b _ _
       exact Finset.prod_nonneg fun i _=>by split <;> norm_num
     _= _:=zfw W v
 have divided:=(le_div_iff₀ (Real.exp_pos _)).mpr bound
 rw [div_eq_mul_inv,←Real.exp_neg] at divided
 simpa only [neg_div,mul_comm] using divided
end RP
namespace RP
open RX.Definitions RX.ShellWindows
open scoped Classical
open Finset
private lemma zif {n:ℕ} (A:Finset (Family n)) (w:Fin n→ℝ)
   (nn:∀ W∈A,∀ i∈W,0≤ w i) :
   (∑ i∈A.biUnion id,w i)≤∑ W∈A,∑ i∈W,w i:=by
 induction A using Finset.induction_on with
 | empty=>simp
 | @insert W A hW ih =>
   rw [Finset.biUnion_insert,Finset.sum_insert hW]
   have overlap:0≤∑ i∈W∩A.biUnion id,w i :=
     Finset.sum_nonneg fun i hi=>nn W (Finset.mem_insert_self _ _) i (Finset.mem_inter.mp hi).1
   calc
     _≤(∑ i∈W∪A.biUnion id,w i)+∑ i∈W∩A.biUnion id,w i :=
       le_add_of_nonneg_right overlap
     _=(∑ i∈W,w i)+∑ i∈A.biUnion id,w i:=Finset.sum_union_inter
     _≤ _:=add_le_add le_rfl (ih fun Q hQ=>nn Q (Finset.mem_insert_of_mem hQ))
private lemma zhy {n:ℕ} (V:Family n) (A:Finset (Family n))
   (t:ℕ) (size:∀ W∈A,W⊆ V∧W.card= t) (cards:A.card≤2* V.card* t)
   (w:Fin n→ℝ) (nn:∀ i∈V,0≤ w i)
   (comp:∀ i∈V,∀ j∈V,w i≤2* w j) :
   (∑ W∈A,∑ i∈W,w i)≤4*(t:ℝ)^2*∑ i∈V,w i:=by
 let score (W:Family n):=∑ i∈W,w i
 have window (W:Family n) (hW:W∈A) :
     (V.card:ℝ)* score W≤2*(t:ℝ)* score V:=by
   obtain ⟨sub,count⟩:=size W hW
   calc
     _=∑ i∈W,∑ _j∈V,w i:=by simp [score,Finset.mul_sum,nsmul_eq_mul]
     _≤∑ _i∈W,∑ j∈V,2* w j :=
       Finset.sum_le_sum fun i hi=>Finset.sum_le_sum fun j hj=>comp i (sub hi) j hj
     _= _:=by
       rw [←Finset.mul_sum]
       simp only [Finset.sum_const,count,nsmul_eq_mul,score]
       ring
 by_cases nonempty:V.Nonempty
 · have positive:0<(V.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr nonempty
   have scoreNonneg:0≤ score V:=Finset.sum_nonneg nn
   apply le_of_mul_le_mul_left _ positive
   change (V.card:ℝ)*(∑ W∈A,score W)≤(V.card:ℝ)*(4*(t:ℝ)^2* score V)
   calc
     _=∑ W∈A,(V.card:ℝ)* score W:=Finset.mul_sum _ _ _
     _≤∑ _W∈A,2*(t:ℝ)* score V:=Finset.sum_le_sum window
     _=(A.card:ℝ)*(2*(t:ℝ)* score V):=by simp [nsmul_eq_mul]
     _≤(2*(V.card:ℝ)* t)*(2*(t:ℝ)* score V) :=
       mul_le_mul_of_nonneg_right (by exact_mod_cast cards) (by positivity)
     _= _:=by ring
 · have emptyV:=Finset.not_nonempty_iff_eq_empty.mp nonempty
   have emptyA:A=∅:=Finset.card_eq_zero.mp (by simpa [emptyV] using cards)
   simp [emptyV,emptyA]
lemma zac {n:ℕ} (V:Family n) (A:Finset (Family n)) (v:Bool) (t:ℕ)
   (size:∀ W∈A,W⊆ V∧W.card= t) (cards:A.card≤2* V.card* t)
   (w:Fin n→ℝ) (nn:∀ i∈V,0≤ w i)
   (comp:∀ i∈V,∀ j∈V,w i≤2* w j) :
   (∑ b:Fin n→ Bool,∑ i∈affected A v b,w i) ≤
     ((Finset.univ:Finset (Fin n→ Bool)).card:ℝ) *
       (4*(t:ℝ)^2* Real.exp (-(t:ℝ) / 8))*(∑ i∈V,w i):=by
 let score (W:Family n):=∑ i∈W,w i
 let total:ℝ:=(Finset.univ:Finset (Fin n→ Bool)).card
 let decay:=Real.exp (-(t:ℝ) / 8)
 have multiplicity (W:Family n) (hW:W∈A) :
     ((Finset.univ:Finset (Fin n→ Bool)).filter (fun b=>bad v b W)).card≤ decay* total:=by
   simpa only [bad,decay,total,(size W hW).2] using zfx n W v
 have estimate (W:Family n) (hW:W∈A) :
     (∑ b:Fin n→ Bool,if bad v b W then score W else 0)≤(total* decay)* score W:=by
   have nonnegative:0≤ score W:=Finset.sum_nonneg fun i hi=>nn i ((size W hW).1 hi)
   rw [←Finset.sum_filter]
   have eq:(∑ _∈(Finset.univ:Finset (Fin n→ Bool)).filter (fun b=>bad v b W),score W) =
       (((Finset.univ:Finset (Fin n→ Bool)).filter (fun b=>bad v b W)).card:ℝ)* score W:=by
     simp [nsmul_eq_mul]
   rw [eq,mul_comm total decay]
   exact mul_le_mul_of_nonneg_right (multiplicity W hW) nonnegative
 have weightBound:(∑ W∈A,score W)≤4*(t:ℝ)^2* score V :=
   zhy V A t size cards w nn comp
 have factor:0≤ total* decay :=
   mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
 calc
   _≤∑ b:Fin n→ Bool,∑ W∈A.filter (bad v b),score W :=
     Finset.sum_le_sum fun b _=>zif _ w fun W hW i hi =>
       nn i ((size W (Finset.mem_filter.mp hW).1).1 hi)
   _=∑ W∈A,∑ b:Fin n→ Bool,if bad v b W then score W else 0:=by
     simp only [Finset.sum_filter]
     exact Finset.sum_comm
   _≤∑ W∈A,(total* decay)* score W:=Finset.sum_le_sum estimate
   _=(total* decay)*(∑ W∈A,score W):=(Finset.mul_sum _ _ _).symm
   _≤(total* decay)*(4*(t:ℝ)^2* score V):=mul_le_mul_of_nonneg_left weightBound factor
   _= _:=by change _= total*(4*(t:ℝ)^2* decay)* score V; ring
end RP
namespace RP
open RX.Definitions
open scoped BigOperators
lemma zcA {n:ℕ} (w:Fin n→ℚ) :
   ∃ k:Fin n→ℤ,∀ i,0< w i→(2:ℚ)^k i≤ w i∧w i<(2:ℚ)^(k i+1):=by
 refine ⟨fun i=>Int.log 2 (w i),fun i hi=>?_⟩
 exact ⟨Int.zpow_log_le_self (by decide:1<2) hi,
   Int.lt_zpow_succ_log_self (by decide:1<2) (w i)⟩
lemma zhx {n:ℕ} (V:Family n) (k:Fin n→ℤ) (w:Fin n→ℝ) :
   ∑ j∈V.image k,∑ i∈V.filter (fun i=>k i= j),w i=∑ i∈V,w i :=
 Finset.sum_fiberwise_of_maps_to (fun _ hi=>Finset.mem_image_of_mem k hi) w
end RP
namespace RP
open RX.Definitions RX.Ranking RX.ShellWindows RX.AxisWindows
open scoped Classical
open Finset
lemma zaT {n:ℕ} (Q:Fin n→ Box ℝ) (V:Family n) (t:ℕ) (v:Bool) :
   ∀ W∈perAxis Q V t v,W⊆ V∧W.card= t:=by
 intro W hW
 cases v <;> simp only [perAxis,Bool.false_eq_true,if_false,if_true,windows] at hW
 all_goals
   obtain ⟨sub,good⟩:=Finset.mem_filter.mp hW
   exact ⟨Finset.mem_powerset.mp sub,good.1⟩
lemma zgS {n:ℕ} (Q:Fin n→ Box ℝ) (V:Family n) (t:ℕ) (v:Bool)
   (ht:0< t):(perAxis Q V t v).card≤2* V.card* t:=by
 cases v
 · simpa only [perAxis,Bool.false_eq_true,if_false] using
     zca V (fun i=>(Q i).y.lo) (fun i=>(Q i).x.lo) (fun i=>(Q i).x.hi) t ht
 · simpa only [perAxis,if_true] using
     zca V (fun i=>(Q i).x.lo) (fun i=>(Q i).y.lo) (fun i=>(Q i).y.hi) t ht
private lemma zh8 {α β:Type} [DecidableEq β] (A:Finset α)
   (E:α→ Finset β) (w:β→ℝ) (nn:∀ a∈A,∀ i∈E a,0≤ w i) :
   (∑ i∈A.biUnion E,w i)≤∑ a∈A,∑ i∈E a,w i:=by
 classical
 induction A using Finset.induction_on with
 | empty=>simp
 | @insert a A outside ih =>
   rw [Finset.biUnion_insert,Finset.sum_insert outside]
   have overlap:0≤∑ i∈E a∩A.biUnion E,w i :=
     Finset.sum_nonneg fun i hi=>nn a (Finset.mem_insert_self _ _) i (Finset.mem_inter.mp hi).1
   calc
     _≤(∑ i∈E a∪A.biUnion E,w i)+∑ i∈E a∩A.biUnion E,w i :=
       le_add_of_nonneg_right overlap
     _=(∑ i∈E a,w i)+∑ i∈A.biUnion E,w i:=Finset.sum_union_inter
     _≤ _:=add_le_add le_rfl (ih fun b hb=>nn b (Finset.mem_insert_of_mem hb))
lemma zbz {n:ℕ} (V:Family n) (Q:Fin n→ Box ℝ)
   (w:Fin n→ℚ) (k:Fin n→ℤ)
   (dy:∀ i∈V,(2:ℚ)^k i≤ w i∧w i<(2:ℚ)^(k i+1))
   (t:ℕ) (ht:0< t) (ρ:ℚ)
   (tail:8*(t:ℝ)^2* Real.exp (-(t:ℝ)/8)≤(ρ:ℝ)) :
   ∃ b:Fin n→ Bool,∑ i∈exceptional Q V t k b,w i≤ρ*∑ i∈V,w i:=by
 let wr (i:Fin n):ℝ:=w i
 let cls (j:ℤ):=V.filter (fun i=>k i= j)
 let hit (j:ℤ) (v:Bool) (b:Fin n→ Bool):=affected (perAxis Q (cls j) t v) v b
 let cost (j:ℤ) (v:Bool) (b:Fin n→ Bool):=∑ i∈hit j v b,wr i
 let score (b:Fin n→ Bool):=∑ i∈exceptional Q V t k b,wr i
 let count:ℝ:=(Finset.univ:Finset (Fin n→ Bool)).card
 let coeff:=4*(t:ℝ)^2* Real.exp (-(t:ℝ)/8)
 have nonnegative (i:Fin n) (hi:i∈V):0≤ wr i:=by
   have pos:(0:ℚ)<(2:ℚ)^k i:=by positivity
   dsimp only [wr]
   exact_mod_cast (pos.le.trans (dy i hi).1)
 have comparable (j:ℤ) (i:Fin n) (hi:i∈cls j) (i':Fin n) (hi':i'∈cls j) :
     wr i≤2* wr i':=by
   obtain ⟨inV,same⟩:=Finset.mem_filter.mp hi
   obtain ⟨inV',same'⟩:=Finset.mem_filter.mp hi'
   have upper:=(dy i inV).2
   rw [same,zpow_add_one₀ (by norm_num:(2:ℚ)≠0),mul_comm] at upper
   have lower:=(dy i' inV').1
   rw [same'] at lower
   dsimp only [wr]
   exact_mod_cast (upper.le.trans (mul_le_mul_of_nonneg_left lower (by norm_num:(0:ℚ)≤2)))
 have inside (j:ℤ) (v:Bool) (b:Fin n→ Bool):hit j v b⊆ V:=by
   intro i hi
   obtain ⟨W,hW,hiW⟩:=Finset.mem_biUnion.mp hi
   have own:=(zaT Q (cls j) t v W (Finset.mem_filter.mp hW).1).1 hiW
   exact (Finset.mem_filter.mp own).1
 have direction (j:ℤ) (v:Bool) :
     (∑ b:Fin n→ Bool,cost j v b)≤ count* coeff*(∑ i∈cls j,wr i) :=
   zac (cls j) (perAxis Q (cls j) t v) v t (zaT Q (cls j) t v)
     (zgS Q (cls j) t v ht) wr
     (fun i hi=>nonnegative i (Finset.mem_filter.mp hi).1) (comparable j)
 have cover (b:Fin n→ Bool):score b≤∑ j∈V.image k,∑ v:Bool,cost j v b:=by
   have oneClass (j:ℤ) :
       (∑ i∈Finset.univ.biUnion (fun v:Bool=>hit j v b),wr i) ≤
         ∑ v:Bool,cost j v b :=
     zh8 Finset.univ _ wr fun v _ i hi=>nonnegative i (inside j v b hi)
   change (∑ i∈(V.image k).biUnion (fun j=>Finset.univ.biUnion (fun v:Bool=>hit j v b)),wr i)
     ≤ _
   exact (zh8 _ _ wr (fun j _ i hi=>by
     obtain ⟨v,_,hv⟩:=Finset.mem_biUnion.mp hi
     exact nonnegative i (inside j v b hv))).trans (Finset.sum_le_sum fun j _=>oneClass j)
 have sumNonnegative:0≤∑ i∈V,wr i:=Finset.sum_nonneg nonnegative
 have budget:(∑ b:Fin n→ Bool,score b)≤ count*((ρ:ℝ)*∑ i∈V,wr i):=by
   calc
     _≤∑ b:Fin n→ Bool,∑ j∈V.image k,∑ v:Bool,cost j v b:=Finset.sum_le_sum fun b _=>cover b
     _=∑ j∈V.image k,∑ v:Bool,∑ b:Fin n→ Bool,cost j v b:=by
       rw [Finset.sum_comm]
       exact Finset.sum_congr rfl fun j _=>Finset.sum_comm
     _≤∑ j∈V.image k,∑ _v:Bool,count* coeff*(∑ i∈cls j,wr i) :=
       Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun v _=>direction j v
     _=∑ j∈V.image k,(count*(2* coeff))*(∑ i∈cls j,wr i):=by
       apply Finset.sum_congr rfl
       intro j _
       simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,
         Nat.cast_ofNat]
       ring
     _=(count*(2* coeff))*∑ i∈V,wr i:=by
       rw [←Finset.mul_sum,zhx V k wr]
     _≤ _:=by
       have factor:2* coeff≤(ρ:ℝ):=by
         calc
           _=8*(t:ℝ)^2* Real.exp (-(t:ℝ)/8):=by dsimp [coeff]; ring
           _≤ _:=tail
       have countNonnegative:0≤ count:=Nat.cast_nonneg _
       rw [←mul_assoc count (ρ:ℝ)]
       exact mul_le_mul_of_nonneg_right
         (mul_le_mul_of_nonneg_left factor countNonnegative) sumNonnegative
 have chosen:∃ b,score b≤(ρ:ℝ)*∑ i∈V,wr i:=by
   by_contra! no
   have strict:=Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun b _=>no b)
   exact (not_lt_of_ge budget) (by simpa only [count,Finset.sum_const,nsmul_eq_mul] using strict)
 obtain ⟨b,selected⟩:=chosen
 refine ⟨b,?_⟩
 dsimp [score,wr] at selected
 exact_mod_cast selected
end RP
namespace RP
open RX.Definitions RX.AxisWindows
private lemma zew {n:ℕ} {U:Family n} {key:Fin n→ℝ} {t:ℕ}
   (inj:Set.InjOn key (U:Set (Fin n))) (fits:t≤ U.card) :
   ∃ W⊆ U,W.card= t∧∀ i∈W,∀ j∈U \ W,key i< key j:=by
 induction t generalizing U with
 | zero=>exact ⟨∅,Finset.empty_subset _,rfl,by simp⟩
 | succ t ih =>
   obtain ⟨i,hi,least⟩:=Finset.exists_min_image U key
     (Finset.card_pos.mp (by omega))
   have sub:U.erase i⊆ U:=Finset.erase_subset _ _
   have smaller:t≤(U.erase i).card:=by rw [Finset.card_erase_of_mem hi]; omega
   obtain ⟨W,wsub,card,order⟩:=ih (inj.mono sub) smaller
   have outside:i∉ W:=fun h=>(Finset.mem_erase.mp (wsub h)).1 rfl
   refine ⟨insert i W,Finset.insert_subset hi (wsub.trans sub),
     by rw [Finset.card_insert_of_notMem outside,card],?_⟩
   intro j hj k hk
   obtain ⟨ku,kn⟩:=Finset.mem_sdiff.mp hk
   have ki:k≠ i:=fun eq=>kn (Finset.mem_insert.mpr (Or.inl eq))
   rcases Finset.mem_insert.mp hj with rfl | jw
   · exact lt_of_le_of_ne (least k ku) (fun eq=>ki (inj hi ku eq).symm)
   · exact order j jw k (Finset.mem_sdiff.mpr
       ⟨Finset.mem_erase.mpr ⟨ki,ku⟩,fun kw=>kn (Finset.mem_insert_of_mem kw)⟩)
private lemma zfP {n:ℕ} {A U W:Family n} {key:Fin n→ℝ}
   (run:consecutive A key U) (sub:W⊆ U) (order:∀ i∈W,∀ j∈U \ W,key i< key j) :
   consecutive A key W∧consecutive A key (U \ W):=by
 refine ⟨⟨sub.trans run.1,?_⟩,⟨Finset.sdiff_subset.trans run.1,?_⟩⟩
 · intro i hi j hj p hp left right
   have pu:=run.2 i (sub hi) j (sub hj) p hp left right
   by_contra pw
   exact (order j hj p (Finset.mem_sdiff.mpr ⟨pu,pw⟩)).not_ge right
 · intro i hi j hj p hp left right
   have pu:=run.2 i (Finset.sdiff_subset hi) j (Finset.sdiff_subset hj) p hp left right
   refine Finset.mem_sdiff.mpr ⟨pu,fun pw=>?_⟩
   exact (order p pw i hi).not_ge left
private lemma za3 {n:ℕ} {A U K:Family n} {key:Fin n→ℝ} {t:ℕ}
   (positive:0< t) (inj:Set.InjOn key (U:Set (Fin n))) (run:consecutive A key U)
   (windows:∀ W⊆ U,consecutive A key W→ W.card= t→ t≤4*(W∩K).card) :
   U.card≤ t+4*(U∩K).card:=by
 revert inj run windows
 induction U using Finset.strongInductionOn with
 | _ U ih =>
   intro inj run windows
   by_cases fits:t≤ U.card
   · obtain ⟨W,sub,count,order⟩:=zew inj fits
     let R:=U \ W
     have tailSub:R⊆ U:=Finset.sdiff_subset
     have split:=Finset.card_sdiff_add_card_eq_card sub
     have strict:R⊂ U:=by
       apply Finset.ssubset_iff_subset_ne.mpr
       refine ⟨tailSub,fun eq=>?_⟩
       rw [←count] at positive
       change R.card+ W.card= U.card at split
       rw [eq] at split
       omega
     obtain ⟨headRun,tailRun⟩:=zfP run sub order
     have head:=windows W sub headRun count
     have tail:=ih R strict (inj.mono tailSub) tailRun
       (fun V subset=>windows V (subset.trans tailSub))
     have elements:(U∩K) \ (W∩K)= R∩K:=by
       ext i
       simp only [R,Finset.mem_sdiff,Finset.mem_inter]
       tauto
     have both:(U∩K).card=(R∩K).card+(W∩K).card:=by
       rw [←elements]
       exact (Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter sub (Finset.Subset.refl _))).symm
     change R.card+ W.card= U.card at split
     omega
   · omega
lemma zeM {n:ℕ} {A U E H:Family n} {key:Fin n→ℝ} {t:ℕ}
   (ht:8≤ t) (inj:Set.InjOn key (U:Set (Fin n))) (run:consecutive A key U)
   (long:4*t≤ U.card) (hit:(U∩H).card≤1)
   (windows:∀ W⊆ U,consecutive A key W→ W.card= t→ t≤4*(W∩(E∪H)).card) :
   U.card≤8*(U∩E).card:=by
 have blocks:=za3 (by omega:0< t) inj run windows
 have charge:(U∩(E∪H)).card≤(U∩E).card+(U∩H).card:=by
   rw [Finset.inter_union_distrib_left]
   exact Finset.card_union_le _ _
 omega
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open scoped Classical
open RX.Spines RX.Shells RX.SegmentTrees
open RX.ShellWindows RX.AxisWindows RX.PreparedShells
variable {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n} {F:Region} {Q:Fin n→ Box ℝ}
variable {h:ShellFamily R V F Q} {w:Fin n→ℚ} {ρ:ℚ} {budget t:ℕ}
variable {k:Fin n→ℤ} {b:Fin n→ Bool} {T E U:Family n} {s:Segment}
lemma zfH (p:Prepared h w ρ budget t k b T E)
   (run:Passage h b T U s) (j:ℤ) (W:Family n) (sub:W⊆ U)
   (size:W.card= t)
   (win:W∈perAxis Q (V.filter (fun i=>k i= j)) t (!s.vertical)) :
   t≤4*(W∩(E∪(T.filter fun i =>
     (points s∩points (central (Q i) (h.size i) (b i))).Nonempty))).card:=by
 have cross:=(zg4 h s U run.sub run.meet run.span).1
 by_cases small:bad (!s.vertical) b W
 · have all:W⊆ E:=by
     intro i hi
     rw [p.errors]
     apply Finset.mem_union_right
     apply Finset.mem_biUnion.mpr
     have incl:=(zaT _ _ _ _ _ win).1
     refine ⟨j,Finset.mem_image.mpr ⟨_,(Finset.mem_filter.mp (incl hi)).1,
       (Finset.mem_filter.mp (incl hi)).2⟩,Finset.mem_biUnion.mpr ⟨!s.vertical,Finset.mem_univ _,?_⟩⟩
     exact Finset.mem_biUnion.mpr ⟨W,Finset.mem_filter.mpr ⟨win,small⟩,hi⟩
   rw [Finset.inter_eq_left.mpr (all.trans Finset.subset_union_left),size]
   omega
 · have count:t≤4*(W.filter (fun i=>b i= !s.vertical)).card:=by
     rw [←size]
     exact le_of_not_gt small
   refine count.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
   intro i hi
   obtain ⟨mem,matchbit⟩:=Finset.mem_filter.mp hi
   refine Finset.mem_inter.mpr ⟨mem,?_⟩
   by_cases iso:i∈T
   · apply Finset.mem_union_right
     exact Finset.mem_filter.mpr ⟨iso,by rw [matchbit]; exact cross i (sub mem)⟩
   · apply Finset.mem_union_left
     rw [p.errors]
     exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨run.sub (sub mem),iso⟩)
lemma zfE (p:Prepared h w ρ budget t k b T E)
   (run:Passage h b T U s) (j:ℤ) :
   let X:=U.filter fun i=>k i= j
   4*t≤ X.card→ X.card≤8*(X∩E).card:=by
 let A:=V.filter fun i=>k i= j
 have sub:A⊆ V:=Finset.filter_subset _ _
 have eq:U.filter (fun i=>k i= j)= U∩A:=by
   ext i
   simp only [A,Finset.mem_filter,Finset.mem_inter]
   exact ⟨fun h=>⟨h.1,run.sub h.1,h.2⟩,fun h=>⟨h.1,h.2.2⟩⟩
 let key:=fun i=>if s.vertical then (Q i).y.lo else (Q i).x.lo
 let act:=if s.vertical then
     active A (fun i=>(Q i).x.lo) (fun i=>(Q i).x.hi) s.level false
   else active A (fun i=>(Q i).y.lo) (fun i=>(Q i).y.hi) s.level false
 have seq:consecutive act key (U∩A):=by
   have order:=(zg4 h s U run.sub run.meet run.span).2 A sub
   cases dir:s.vertical <;> simpa [act,key,dir] using order
 have inj:Set.InjOn key (↑(U∩A):Set (Fin n)):=by
   intro i hi j hj equal
   have vi:=sub (Finset.mem_inter.mp hi).2
   have vj:=sub (Finset.mem_inter.mp hj).2
   by_contra diff
   cases dir:s.vertical
   · have e:(Q i).x.lo=(Q j).x.lo:=by simpa [key,dir] using equal
     exact Set.disjoint_left.mp (h.x vi vj diff) (show (Q i).x.lo∈_ by simp [coordinates])
       (by rw [e]; simp [coordinates])
   · have e:(Q i).y.lo=(Q j).y.lo:=by simpa [key,dir] using equal
     exact Set.disjoint_left.mp (h.y vi vj diff) (show (Q i).y.lo∈_ by simp [coordinates])
       (by rw [e]; simp [coordinates])
 dsimp only
 rw [eq]
 intro long
 apply zeM p.length inj seq long ((Finset.card_le_card Finset.inter_subset_right).trans run.hits)
 intro W hW ord size
 apply zfH p run j W (hW.trans Finset.inter_subset_left) size
 have inc:=hW.trans (Finset.inter_subset_right (s₁:=U) (s₂:=A))
 cases dir:s.vertical <;> simp [perAxis,windows] <;>
   exact ⟨inc,size,s.level,by simpa [act,key,dir] using ord⟩
end RP
namespace RP
open RX.Definitions
private lemma zcB (J:Finset ℤ) (b:ℤ)
   (bound:∀ j∈J,j≤ b) :
   ∑ j∈J,(2:ℚ) ^ (j+1)≤4*(2:ℚ) ^ b:=by
 rcases J.eq_empty_or_nonempty with empty | occupied
 · rw [empty,Finset.sum_empty]
   exact mul_nonneg (by decide) (zpow_nonneg (by decide) b)
 let j:=J.max' occupied
 have hj:j∈J:=Finset.max'_mem J occupied
 have prior (i:ℤ) (hi:i∈J.erase j):i≤ j - 1:=by
   obtain ⟨ne,inJ⟩:=Finset.mem_erase.mp hi
   have le:=Finset.le_max' J i inJ
   change i≤ j at le
   omega
 have rest:=zcB (J.erase j) (j - 1) prior
 rw [←Finset.sum_erase_add _ _ hj]
 calc
   _≤4*(2:ℚ) ^ (j - 1)+(2:ℚ) ^ (j+1):=add_le_add rest le_rfl
   _=4*(2:ℚ) ^ j:=by
     rw [zpow_sub₀ (by decide:(2:ℚ)≠0),zpow_add₀ (by decide:(2:ℚ)≠0)]
     simp only [zpow_one]
     ring
   _≤ _:=mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by decide) (bound j hj)) (by decide)
termination_by J.card
decreasing_by exact Finset.card_erase_lt_of_mem hj
lemma zg8 {n:ℕ} (L:Family n) (k:Fin n→ℤ) (w:Fin n→ℚ)
   (t:ℕ) (m:ℚ) (nn:0≤ m)
   (dy:∀ i∈L,(2:ℚ) ^ k i≤ w i∧w i<(2:ℚ) ^ (k i+1))
   (cap:∀ i∈L,w i≤ m)
   (short:∀ j∈L.image k,(L.filter fun i=>k i= j).card≤4*t) :
   ∑ i∈L,w i≤16*(t:ℚ)*m:=by
 let J:=L.image k
 have endpointBound:∑ j∈J,(2:ℚ) ^ (j+1)≤4* m:=by
   rcases J.eq_empty_or_nonempty with empty | occupied
   · rw [empty,Finset.sum_empty]
     exact mul_nonneg (by decide) nn
   let j:=J.max' occupied
   have hj:j∈J:=Finset.max'_mem J occupied
   obtain ⟨i,hi,ci⟩:=Finset.mem_image.mp hj
   have top:(2:ℚ) ^ j≤ m:=ci ▸ (dy i hi).1.trans (cap i hi)
   exact (zcB J j (fun x hx=>Finset.le_max' J x hx)).trans
     (mul_le_mul_of_nonneg_left top (by decide))
 have each (j:ℤ) (hj:j∈J) :
     ∑ i∈L.filter (fun i=>k i= j),w i≤(4*(t:ℚ))*(2:ℚ) ^ (j+1):=by
   let F:=L.filter fun i=>k i= j
   have count:(F.card:ℚ)≤4*(t:ℚ):=by exact_mod_cast short j hj
   calc
     _≤∑ _i∈F,(2:ℚ) ^ (j+1):=by
       apply Finset.sum_le_sum
       intro i hi
       obtain ⟨inL,cls⟩:=Finset.mem_filter.mp hi
       exact cls ▸ (dy i inL).2.le
     _=(F.card:ℚ)*(2:ℚ) ^ (j+1):=by simp [nsmul_eq_mul]
     _≤ _:=mul_le_mul_of_nonneg_right count (zpow_nonneg (by decide) _)
 have fibers:(∑ j∈J,∑ i∈L.filter (fun i=>k i= j),w i)=∑ i∈L,w i :=
   Finset.sum_fiberwise_of_maps_to (fun i hi=>Finset.mem_image_of_mem k hi) w
 calc
   _=∑ j∈J,∑ i∈L.filter (fun i=>k i= j),w i:=fibers.symm
   _≤∑ j∈J,(4*(t:ℚ))*(2:ℚ) ^ (j+1):=Finset.sum_le_sum each
   _=(4*(t:ℚ))*(∑ j∈J,(2:ℚ) ^ (j+1)):=(Finset.mul_sum ..).symm
   _≤(4*(t:ℚ))*(4*m) :=
     mul_le_mul_of_nonneg_left endpointBound (mul_nonneg (by decide) (Nat.cast_nonneg _))
   _= _:=by ring
end RP
namespace RP
open RX.Definitions
open scoped BigOperators
private lemma zdW {n:ℕ} (U:Family n) (w:Fin n→ℚ)
   (nn:∀ i∈U,0≤ w i) (q:ℕ) :
   ∃ D⊆ U,D.card= min q U.card∧∃ m:ℚ,0≤ m ∧
     (∀ i∈U \ D,w i≤ m)∧(∀ i∈D,m≤ w i) ∧
     (q:ℚ)*m≤∑ i∈U,w i∧(m=0∨∃ i∈U,w i= m):=by
 induction q generalizing U with
 | zero =>
   by_cases any:U.Nonempty
   · obtain ⟨j,hj,largest⟩:=U.exists_max_image w any
     refine ⟨∅,Finset.empty_subset _,by simp,w j,nn j hj,?_,by simp,?_,Or.inr ⟨j,hj,rfl⟩⟩
     · intro i hi
       exact largest i (Finset.mem_sdiff.mp hi).1
     · simpa using Finset.sum_nonneg nn
   · have empty:=Finset.not_nonempty_iff_eq_empty.mp any
     subst U
     exact ⟨∅,Finset.Subset.rfl,by simp,0,by simp⟩
 | succ q ih =>
   by_cases any:U.Nonempty
   · obtain ⟨j,hj,largest⟩:=U.exists_max_image w any
     let V:=U.erase j
     have sub:V⊆ U:=Finset.erase_subset _ _
     obtain ⟨D,inV,count,m,nonneg,left,right,cost,attained⟩:=ih V (fun i hi=>nn i (sub hi))
     have mAtJ:m≤ w j:=by
       rcases attained with rfl | ⟨i,hi,eq⟩
       · exact nn j hj
       · exact eq ▸ largest i (sub hi)
     have jOut:j∉ D:=fun hit=>Finset.notMem_erase j U (inV hit)
     refine ⟨insert j D,Finset.insert_subset hj (inV.trans sub),?_,m,nonneg,?_,?_,?_,?_⟩
     · have size:V.card+1= U.card:=Finset.card_erase_add_one hj
       rw [Finset.card_insert_of_notMem jOut,count,←size]
       omega
     · intro i hi
       obtain ⟨hi,away⟩:=Finset.mem_sdiff.mp hi
       have ne:i≠ j:=fun e=>away (Finset.mem_insert.mpr (Or.inl e))
       have no:i∉ D:=fun hit=>away (Finset.mem_insert.mpr (Or.inr hit))
       exact left i (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ne,hi⟩,no⟩)
     · intro i hi
       rcases Finset.mem_insert.mp hi with rfl | hi
       · exact mAtJ
       · exact right i hi
     · rw [Nat.cast_succ,add_mul,one_mul]
       exact (add_le_add cost mAtJ).trans_eq (Finset.sum_erase_add _ _ hj)
     · exact attained.imp id (fun ⟨i,hi,eq⟩=>⟨i,sub hi,eq⟩)
   · have empty:=Finset.not_nonempty_iff_eq_empty.mp any
     subst U
     exact ⟨∅,Finset.Subset.rfl,by simp,0,by simp⟩
lemma zdV {n:ℕ} (U:Family n) (w:Fin n→ℚ)
   (nn:∀ i∈U,0≤ w i) (q:ℕ) :
   ∃ D⊆ U,D.card≤ q∧∃ m:ℚ,0≤ m ∧
     (∀ i∈U \ D,w i≤ m)∧(∀ i∈D,m≤ w i) ∧
     (q:ℚ)*m≤∑ i∈U,w i:=by
 obtain ⟨D,sub,count,m,nonneg,left,right,cost,_⟩:=zdW U w nn q
 exact ⟨D,sub,count.le.trans (min_le_left _ _),m,nonneg,left,right,cost⟩
lemma zeN {n:ℕ} (V E:Family n) (w:Fin n→ℚ)
   (nn:∀ i∈V,0≤ w i) (comp:∀ i∈V,∀ j∈V,w i≤2* w j)
   (many:V.card≤8*(V∩E).card) :
   ∑ i∈V,w i≤16*∑ i∈V∩E,w i:=by
 let H:=V∩E
 by_cases someHit:H.Nonempty
 · obtain ⟨j,hj,lightest⟩:=H.exists_min_image w someHit
   have jV:=(Finset.mem_inter.mp hj).1
   have cards:(V.card:ℚ)≤8*(H.card:ℚ):=by exact_mod_cast many
   calc
     ∑ i∈V,w i≤∑ _i∈V,2*w j:=Finset.sum_le_sum (fun i hi=>comp i hi j jV)
     _=(V.card:ℚ)*(2*w j):=by simp [nsmul_eq_mul]
     _≤(8*(H.card:ℚ))*(2*w j) :=
       mul_le_mul_of_nonneg_right cards (mul_nonneg (by norm_num) (nn j jV))
     _=16*((H.card:ℚ)*w j):=by ring
     _=16*∑ _i∈H,w j:=by simp [nsmul_eq_mul]
     _≤ _:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi=>lightest i hi) (by norm_num)
 · have empty:=Finset.not_nonempty_iff_eq_empty.mp someHit
   have no:V=∅:=by
     change V.card≤8*H.card at many
     simpa [empty] using many
   simp [no]
end RP
namespace RP
open RX.Definitions
lemma zgD {n:ℕ} (U E D:Family n) (w:Fin n→ℚ) (k:Fin n→ℤ)
   (t:ℕ) (m:ℚ) (nn:0≤ m)
   (dy:∀ i∈U,(2:ℚ)^k i≤ w i∧w i<(2:ℚ)^(k i+1))
   (cap:∀ i∈U \ D,w i≤ m)
   (long:∀ j:ℤ,let V:=U.filter fun i=>k i= j
     4*t≤ V.card→ V.card≤8*(V∩E).card) :
   ∑ i∈U \ D,w i≤16*(∑ i∈U∩E,w i)+16*(t:ℚ)*m:=by
 classical
 let V (j:ℤ):=U.filter fun i=>k i= j
 let J:=U.image k
 let big (i:Fin n):=4*t≤(V (k i)).card
 let H:=(U \ D).filter big
 let L:=(U \ D).filter fun i=>¬ big i
 have nonneg (i:Fin n) (hi:i∈U):0≤ w i :=
   (zpow_nonneg (by decide:(0:ℚ)≤2) _).trans (dy i hi).1
 have hitSub:U∩E⊆ U:=Finset.inter_subset_left
 have hSub:H⊆ U:=(Finset.filter_subset _ _).trans Finset.sdiff_subset
 have lSub:L⊆ U:=(Finset.filter_subset _ _).trans Finset.sdiff_subset
 have shortBound:∑ i∈L,w i≤16*(t:ℚ)*m:=by
   apply zg8 L k w t m nn (fun i hi=>dy i (lSub hi))
     (fun i hi=>cap i (Finset.mem_filter.mp hi).1)
   intro j hj
   obtain ⟨i,hi,cls⟩:=Finset.mem_image.mp hj
   have small:¬ 4*t≤(V j).card:=cls ▸ (Finset.mem_filter.mp hi).2
   have subset:(L.filter fun u=>k u= j)⊆ V j:=by
     intro u hu
     obtain ⟨hl,level⟩:=Finset.mem_filter.mp hu
     exact Finset.mem_filter.mpr ⟨lSub hl,level⟩
   exact (Finset.card_le_card subset).trans (Nat.le_of_lt (lt_of_not_ge small))
 have sameClass (j:ℤ) (i:Fin n) (hi:i∈V j) (q:Fin n) (hq:q∈V j) :
     w i≤2* w q:=by
   obtain ⟨iu,ki⟩:=Finset.mem_filter.mp hi
   obtain ⟨qu,kq⟩:=Finset.mem_filter.mp hq
   calc
     w i≤(2:ℚ)^(k i+1):=(dy i iu).2.le
     _=2*(2:ℚ)^k q:=by
       rw [ki,kq,zpow_add₀ (by decide:(2:ℚ)≠0),zpow_one,mul_comm]
     _≤2* w q:=mul_le_mul_of_nonneg_left (dy q qu).1 (by decide)
 have each (j:ℤ) (_:j∈J) :
     ∑ i∈H.filter (fun i=>k i= j),w i ≤
       16*∑ i∈(U∩E).filter (fun i=>k i= j),w i:=by
   by_cases large:4*t≤(V j).card
   · have sub:(H.filter fun i=>k i= j)⊆ V j:=by
       intro i hi
       obtain ⟨ih,cls⟩:=Finset.mem_filter.mp hi
       exact Finset.mem_filter.mpr ⟨hSub ih,cls⟩
     have hitEq:V j∩E=(U∩E).filter (fun i=>k i= j):=by
       ext i
       simp only [V,Finset.mem_inter,Finset.mem_filter]
       tauto
     rw [←hitEq]
     exact (Finset.sum_le_sum_of_subset_of_nonneg sub
       (fun i hi _=>nonneg i (Finset.mem_filter.mp hi).1)).trans
       (zeN (V j) E w (fun i hi=>nonneg i (Finset.mem_filter.mp hi).1)
         (sameClass j) (long j large))
   · have empty:(H.filter fun i=>k i= j)=∅:=by
       apply Finset.eq_empty_iff_forall_notMem.mpr
       intro i hi
       obtain ⟨hH,cls⟩:=Finset.mem_filter.mp hi
       exact large (cls ▸ (Finset.mem_filter.mp hH).2)
     rw [empty,Finset.sum_empty]
     apply mul_nonneg (by decide)
     exact Finset.sum_nonneg (fun i hi=>nonneg i (hitSub (Finset.mem_filter.mp hi).1))
 have heavyBound:(∑ i∈H,w i)≤16*∑ i∈U∩E,w i:=by
   calc
     _=∑ j∈J,∑ i∈H.filter (fun i=>k i= j),w i :=
       (Finset.sum_fiberwise_of_maps_to (fun i hi=>Finset.mem_image_of_mem k (hSub hi)) w).symm
     _≤∑ j∈J,16*∑ i∈(U∩E).filter (fun i=>k i= j),w i :=
       Finset.sum_le_sum each
     _= _:=by
       rw [←Finset.mul_sum,Finset.sum_fiberwise_of_maps_to
         (fun i hi=>Finset.mem_image_of_mem k (hitSub hi))]
 calc
   _=(∑ i∈H,w i)+∑ i∈L,w i :=
     (Finset.sum_filter_add_sum_filter_not _ big w).symm
   _≤ _:=add_le_add heavyBound shortBound
end RP
namespace RP
open RX.Definitions
lemma zcj {n:ℕ} (runs:Finset (Family n)) (U E:Family n)
   (w:Fin n→ℚ) (k:Fin n→ℤ) (t B r:ℕ) (hr:0< r)
   (dy:∀ i∈U,(2:ℚ)^k i≤ w i∧w i<(2:ℚ)^(k i+1))
   (disj:(runs:Set (Family n)).PairwiseDisjoint id) (cover:runs.biUnion id= U)
   (few:runs.card≤3*B)
   (long:∀ X∈runs,∀ j:ℤ,let V:=X.filter fun i=>k i= j
     4*t≤ V.card→ V.card≤8*(V∩E).card) :
   ∃ D⊆ U,D.card≤100*B*t*r ∧
     (∀ i∈U \ D,∀ j∈D,w i≤ w j) ∧
     (∑ i∈U \ D,w i) ≤
       16*(∑ i∈U∩E,w i)+1/(2*(r:ℚ))*∑ i∈U,w i:=by
 let q:=100*B*t*r
 have nonneg (i:Fin n) (hi:i∈U):0≤ w i :=
   (zpow_nonneg (by decide:(0:ℚ)≤2) _).trans (dy i hi).1
 obtain ⟨D,sub,size,m,mNonneg,cap,heavy,paid⟩:=zdV U w nonneg q
 refine ⟨D,sub,size,fun i hi j hj=>(cap i hi).trans (heavy j hj),?_⟩
 have runSub (X:Family n) (hX:X∈runs):X⊆ U:=by
   intro i hi
   rw [←cover]
   exact Finset.mem_biUnion.mpr ⟨X,hX,hi⟩
 have each (X:Family n) (hX:X∈runs) :
     ∑ i∈X \ D,w i≤16*(∑ i∈X∩E,w i)+16*(t:ℚ)*m:=by
   apply zgD X E D w k t m mNonneg (fun i hi=>dy i (runSub X hX hi)) ?_ (long X hX)
   intro i hi
   obtain ⟨inX,outside⟩:=Finset.mem_sdiff.mp hi
   exact cap i (Finset.mem_sdiff.mpr ⟨runSub X hX inX,outside⟩)
 have remaining:runs.biUnion (fun X=>X \ D)= U \ D:=by
   rw [←cover]
   ext i
   constructor
   · intro hi
     obtain ⟨X,hX,here⟩:=Finset.mem_biUnion.mp hi
     obtain ⟨inX,outside⟩:=Finset.mem_sdiff.mp here
     exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨X,hX,inX⟩,outside⟩
   · rintro hi
     obtain ⟨here,outside⟩:=Finset.mem_sdiff.mp hi
     obtain ⟨X,hX,inX⟩:=Finset.mem_biUnion.mp here
     exact Finset.mem_biUnion.mpr ⟨X,hX,Finset.mem_sdiff.mpr ⟨inX,outside⟩⟩
 have remApart:(runs:Set (Family n)).PairwiseDisjoint (fun X=>X \ D) :=
   disj.mono (fun _=>Finset.sdiff_subset)
 have hitApart:(runs:Set (Family n)).PairwiseDisjoint (fun X=>X∩E) :=
   disj.mono (fun _=>Finset.inter_subset_left)
 have hitCost:(∑ X∈runs,∑ i∈X∩E,w i)=∑ i∈U∩E,w i:=by
   rw [←Finset.sum_biUnion (f:=w) hitApart,←Finset.biUnion_inter]
   change (∑ i∈runs.biUnion id∩E,w i)= _
   rw [cover]
 have coefficient:(2*r)*(runs.card*(16*t))≤ q:=by
   calc
     _≤(2*r)*((3*B)*(16*t)) :=
       Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ few)
     _=96*B*t*r:=by ring
     _≤ _:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
       (Nat.mul_le_mul_right _ (by decide:96≤100)))
 have coefficientQ:(2*(r:ℚ))*((runs.card:ℚ)*(16*(t:ℚ)))≤(q:ℚ):=by
   exact_mod_cast coefficient
 have rPos:(0:ℚ)< r:=Nat.cast_pos.mpr hr
 have shortPaid:(runs.card:ℚ)*(16*(t:ℚ)*m)≤1/(2*(r:ℚ))*∑ i∈U,w i:=by
   rw [div_mul_eq_mul_div,one_mul]
   apply (le_div_iff₀ (mul_pos (by decide) rPos)).mpr
   calc
     _=((2*(r:ℚ))*((runs.card:ℚ)*(16*(t:ℚ))))*m:=by ring
     _≤(q:ℚ)*m:=mul_le_mul_of_nonneg_right coefficientQ mNonneg
     _≤ _:=paid
 calc
   _=∑ X∈runs,∑ i∈X \ D,w i:=by
     rw [←Finset.sum_biUnion (f:=w) remApart,remaining]
   _≤∑ X∈runs,(16*(∑ i∈X∩E,w i)+16*(t:ℚ)*m):=Finset.sum_le_sum each
   _=16*(∑ i∈U∩E,w i)+(runs.card:ℚ)*(16*(t:ℚ)*m):=by
     rw [Finset.sum_add_distrib,←Finset.mul_sum,hitCost]
     simp [nsmul_eq_mul]
   _≤ _:=add_le_add le_rfl shortPaid
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open scoped Classical
open RX.Spines RX.Shells RX.SegmentTrees
open RX.ShellWindows RX.AxisWindows RX.PreparedShells
variable {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n} {F:Region} {Q:Fin n→ Box ℝ}
variable {h:ShellFamily R V F Q} {w:Fin n→ℚ} {ρ:ℚ} {budget t:ℕ}
variable {k:Fin n→ℤ} {b:Fin n→ Bool} {T E U:Family n} {s:Segment}
lemma zfD (p:Prepared h w ρ budget t k b T E)
   (r:ℕ) (hr:0< r) (B:ℕ) (runs:Finset (Family n))
   (disj:(runs:Set (Family n)).PairwiseDisjoint id) (cover:runs.biUnion id= U)
   (few:runs.card≤3*B) (cross:∀ X∈runs,∃ s,Passage h b T X s) :
   ∃ D⊆ U,D.card≤100*B*t*r ∧
     (∀ i∈U \ D,∀ j∈D,w i≤ w j) ∧
     (∑ i∈U \ D,w i) ≤
       16*(∑ i∈U∩E,w i)+1/(2*(r:ℚ))*∑ i∈U,w i:=by
 apply zcj runs U E w k t B r hr _ disj cover few
 · intro X hx
   obtain ⟨s,g⟩:=cross X hx
   exact zfE p g
 intro i hi
 rw [←cover] at hi
 obtain ⟨X,hx,mem⟩:=Finset.mem_biUnion.mp hi
 obtain ⟨s,g⟩:=cross X hx
 exact p.dyadic i (g.sub mem)
end RP
namespace RP
open RX.Definitions
def allowance {n:ℕ} (w:Fin n→ℚ) (E:Family n) (r:ℕ) (i:Fin n):ℚ :=
 (if i∈E then 16* w i else 0)+1 / (2*(r:ℚ))* w i
lemma zah {n:ℕ} (w:Fin n→ℚ) (E:Family n) (r:ℕ)
   (nn:∀ i,0≤ w i):∀ i,0≤ allowance w E r i:=by
 intro i
 unfold allowance
 apply add_nonneg
 · split
   · exact mul_nonneg (by norm_num) (nn i)
   · exact le_rfl
 · exact mul_nonneg (by positivity) (nn i)
lemma zai {n:ℕ} (w:Fin n→ℚ) (E:Family n) (r:ℕ) (X:Family n) :
   (∑ i∈X,allowance w E r i) =
     16*(∑ i∈X∩E,w i)+1 / (2*(r:ℚ))*∑ i∈X,w i:=by
 unfold allowance
 rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
   ←Finset.mul_sum,←Finset.mul_sum]
lemma zag {n:ℕ} (w:Fin n→ℚ) (V E:Family n) (r:ℕ) (hr:0< r)
   (small:∑ i∈E,w i≤2*(1 / (64*(r:ℚ)))*∑ i∈V,w i)
   (sub:E⊆ V) :
   (∑ i∈V,allowance w E r i)≤(1 / (r:ℚ))*∑ i∈V,w i:=by
 rw [zai,Finset.inter_eq_right.mpr sub]
 have pos:(r:ℚ)≠0:=by exact_mod_cast Nat.ne_of_gt hr
 calc
   _≤16*(2*(1 / (64*(r:ℚ)))*∑ i∈V,w i) +
       1 / (2*(r:ℚ))*∑ i∈V,w i :=
     add_le_add (mul_le_mul_of_nonneg_left small (by norm_num)) le_rfl
   _= _:=by field_simp; ring
end RP
namespace RP
open Finset RX.Definitions RX.Ranking RX.Regions
open RX.Dissection RX.DynamicProgram RWt.WeightedIndependentSet
variable {n:ℕ} (B:Fin n→ Box ℕ) (W:ℕ)
lemma zep (hb:∀ i,proper (B i)) {P:Region} {S:Family n}
   (tree:Isolates B W P S):S⊆ inside B P∧(graph B).IsIndepSet S:=by
 induction tree with
 | leaf _ _ _ _ small within =>
   exact ⟨within,fun _ hi _ hj ne=>(ne (Finset.card_le_one_iff.mp small hi hj)).elim⟩
 | split P children T _ _ sub _ apart _ _ ih =>
   refine ⟨biUnion_subset.mpr fun Q hq=>(ih Q hq).1.trans (zee B (sub Q hq)),?_⟩
   intro i hi j hj ne
   obtain ⟨Q,hq,qi⟩:=mem_biUnion.mp hi
   obtain ⟨U,hu,uj⟩:=mem_biUnion.mp hj
   by_cases same:Q= U
   · subst U
     exact (ih Q hq).2 qi uj ne
   · exact (zed B hb (apart hq hu same)).2 i ((ih Q hq).1 qi)
       j ((ih U hu).1 uj)
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
private noncomputable def ramp_BoxDisk (t:ℝ):ℝ:=min (max t 0) 1
private lemma zf6 {t:ℝ} (h:t≤0):ramp_BoxDisk t=0:=by
 rw [ramp_BoxDisk,max_eq_right h,min_eq_left zero_le_one]
private lemma zf5 {t:ℝ} (h:1≤ t):ramp_BoxDisk t=1:=by
 rw [ramp_BoxDisk,min_eq_right (h.trans (le_max_left _ _))]
private lemma zf4 {t:ℝ} (lo:0≤ t) (hi:t≤1):ramp_BoxDisk t= t:=by
 rw [ramp_BoxDisk,max_eq_left lo,min_eq_left hi]
private lemma zbM:Continuous ramp_BoxDisk :=
 (continuous_id.max continuous_const).min continuous_const
private noncomputable def squareLoop (t:ℝ):Point :=
 (ramp_BoxDisk t - ramp_BoxDisk (t-2),ramp_BoxDisk (t-1) - ramp_BoxDisk (t-3))
private lemma zbN:Continuous squareLoop:=by
 have ht (c:ℝ):Continuous (fun t:ℝ=>t-c):=continuous_id.sub continuous_const
 exact (zbM.sub (zbM.comp (ht 2))).prodMk
   ((zbM.comp (ht 1)).sub (zbM.comp (ht 3)))
private lemma zeO {t:ℝ} (lo:0≤ t) (hi:t≤1):squareLoop t=(t,0):=by
 rw [squareLoop,zf4 lo hi,zf6 (show t-2≤0 by linarith),
   zf6 (show t-1≤0 by linarith),zf6 (show t-3≤0 by linarith)]
 simp
private lemma zeQ {t:ℝ} (lo:1≤ t) (hi:t≤2):squareLoop t=(1,t-1):=by
 rw [squareLoop,zf5 lo,zf6 (show t-2≤0 by linarith),
   zf4 (show 0≤ t-1 by linarith) (show t-1≤1 by linarith),
   zf6 (show t-3≤0 by linarith)]
 simp
private lemma zeR {t:ℝ} (lo:2≤ t) (hi:t≤3):squareLoop t=(3-t,1):=by
 rw [squareLoop,zf5 (show 1≤ t by linarith),
   zf4 (show 0≤ t-2 by linarith) (show t-2≤1 by linarith),
   zf5 (show 1≤ t-1 by linarith),zf6 (show t-3≤0 by linarith)]
 exact Prod.ext (by ring) (sub_zero _)
private lemma zeP {t:ℝ} (lo:3≤ t) (hi:t≤4):squareLoop t=(0,4-t):=by
 rw [squareLoop,zf5 (show 1≤ t by linarith),zf5 (show 1≤ t-2 by linarith),
   zf5 (show 1≤ t-1 by linarith),
   zf4 (show 0≤ t-3 by linarith) (show t-3≤1 by linarith)]
 exact Prod.ext (sub_self _) (by ring)
private noncomputable def squareTime (p:Point):ℝ :=
 if p.2=0∧p.1<1 then p.1
 else if p.1=1∧p.2<1 then p.2+1
 else if p.2=1∧0< p.1 then 3-p.1
 else 4-p.2
private lemma zhG {t:ℝ} (ht:t∈Set.Ico (0:ℝ) 4) :
   squareTime (squareLoop t)= t:=by
 obtain ⟨lo,hi⟩:=ht
 by_cases first:t<1
 · rw [zeO lo first.le]
   simp [squareTime,first]
 have first':1≤ t:=le_of_not_gt first
 by_cases second:t<2
 · rw [zeQ first' second.le]
   simp [squareTime,(show t-1<1 by linarith)]
 have second':2≤ t:=le_of_not_gt second
 by_cases third:t<3
 · rw [zeR second' third.le]
   simp [squareTime,(show 0<3-t by linarith)]
 have third':3≤ t:=le_of_not_gt third
 rw [zeP third' hi.le]
 simp [squareTime,(show 4-t≠0 by linarith)]
private def unitSquare:Box ℝ:=⟨⟨0,1⟩,⟨0,1⟩⟩
private lemma zhr:squareLoop '' Set.Icc 0 4= frontier (boxSet unitSquare):=by
 change squareLoop '' Set.Icc 0 4= frontier (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)
 rw [frontier_prod_eq,isClosed_Icc.closure_eq,frontier_Icc zero_le_one]
 apply Set.Subset.antisymm
 · rintro _ ⟨t,ht,rfl⟩
   obtain ⟨lo,hi⟩:=ht
   by_cases first:t≤1
   · rw [zeO lo first]
     exact Or.inl ⟨⟨lo,first⟩,by simp⟩
   have first':1≤ t:=(lt_of_not_ge first).le
   by_cases second:t≤2
   · rw [zeQ first' second]
     exact Or.inr ⟨by simp,⟨by linarith,by linarith⟩⟩
   have second':2≤ t:=(lt_of_not_ge second).le
   by_cases third:t≤3
   · rw [zeR second' third]
     exact Or.inl ⟨⟨by linarith,by linarith⟩,by simp⟩
   · rw [zeP (lt_of_not_ge third).le hi]
     exact Or.inr ⟨by simp,⟨by linarith,by linarith⟩⟩
 · rintro ⟨x,y⟩ (⟨hx,hy⟩ | ⟨hx,hy⟩)
   · rcases Set.mem_insert_iff.mp hy with rfl | hy
     · exact ⟨x,⟨hx.1,hx.2.trans (by norm_num)⟩,zeO hx.1 hx.2⟩
     · obtain rfl:=Set.mem_singleton_iff.mp hy
       have lo:2≤3-x:=by linarith [hx.2]
       have hi:3-x≤3:=by linarith [hx.1]
       refine ⟨3-x,⟨by linarith,by linarith⟩,?_⟩
       rw [zeR lo hi]
       exact Prod.ext (by ring) rfl
   · rcases Set.mem_insert_iff.mp hx with rfl | hx
     · have lo:3≤4-y:=by linarith [hy.2]
       have hi:4-y≤4:=by linarith [hy.1]
       refine ⟨4-y,⟨by linarith,hi⟩,?_⟩
       rw [zeP lo hi]
       exact Prod.ext rfl (by ring)
     · obtain rfl:=Set.mem_singleton_iff.mp hx
       have lo:1≤ y+1:=by linarith [hy.1]
       have hi:y+1≤2:=by linarith [hy.2]
       refine ⟨y+1,⟨by linarith,by linarith⟩,?_⟩
       rw [zeQ lo hi]
       exact Prod.ext rfl (by ring)
private lemma zhV:IsDisk (boxSet unitSquare):=by
 have reg:IsRegion (boxSet unitSquare):=by
   refine ⟨1,fun _=>unitSquare,fun _=>⟨zero_lt_one,zero_lt_one⟩,?_⟩
   exact (Set.iUnion_const (ι:=Fin 1) (boxSet unitSquare)).symm
 let speed (t:ℝ):=4*t
 have timeCont:Continuous speed:=continuous_const.mul continuous_id
 refine ⟨reg,squareLoop∘ speed,(zbN.comp timeCont).continuousOn,?_,?_,?_⟩
 · change squareLoop (4*0)= squareLoop (4*1)
   rw [mul_zero,mul_one,zeO le_rfl zero_le_one,zeP (by norm_num) le_rfl]
   norm_num
 · intro t ht u hu heq
   have ht':speed t∈Set.Ico 0 4:=by
     exact ⟨by dsimp [speed]; linarith [ht.1],by dsimp [speed]; linarith [ht.2]⟩
   have hu':speed u∈Set.Ico 0 4:=by
     exact ⟨by dsimp [speed]; linarith [hu.1],by dsimp [speed]; linarith [hu.2]⟩
   have eq:=(zhG ht').symm.trans ((congrArg squareTime heq).trans (zhG hu'))
   dsimp [speed] at eq
   linarith
 · have interval:speed '' Set.Icc 0 1= Set.Icc 0 4:=by
     apply Set.Subset.antisymm
     · rintro _ ⟨t,ht,rfl⟩
       exact ⟨by dsimp [speed]; linarith [ht.1],by dsimp [speed]; linarith [ht.2]⟩
     · intro t ht
       refine ⟨t/4,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
       dsimp [speed]
       ring
   calc
     (squareLoop∘ speed) '' Set.Icc 0 1= squareLoop '' (speed '' Set.Icc 0 1) :=
       (Set.image_image squareLoop speed (Set.Icc 0 1)).symm
     _= _:=by rw [interval,zhr]
lemma zbb {B:Box ℝ} (size:proper B):IsDisk (boxSet B):=by
 let g:ℝ ≃o ℝ :=
   (OrderIso.mulRight₀ (B.x.hi-B.x.lo) (sub_pos.mpr size.1)).trans (OrderIso.addRight B.x.lo)
 let h:ℝ ≃o ℝ :=
   (OrderIso.mulRight₀ (B.y.hi-B.y.lo) (sub_pos.mpr size.2)).trans (OrderIso.addRight B.y.lo)
 have g0:g 0= B.x.lo:=by
   change 0*(B.x.hi-B.x.lo)+B.x.lo= B.x.lo
   ring
 have g1:g 1= B.x.hi:=by
   change 1*(B.x.hi-B.x.lo)+B.x.lo= B.x.hi
   ring
 have h0:h 0= B.y.lo:=by
   change 0*(B.y.hi-B.y.lo)+B.y.lo= B.y.lo
   ring
 have h1:h 1= B.y.hi:=by
   change 1*(B.y.hi-B.y.lo)+B.y.lo= B.y.hi
   ring
 have eq:axisMap g h '' boxSet unitSquare= boxSet B:=by
   rw [zaD]
   change boxSet ⟨⟨g 0,g 1⟩,⟨h 0,h 1⟩⟩= boxSet B
   rw [g0,g1,h0,h1]
 exact eq ▸ (zaH g h (boxSet unitSquare)).mpr zhV
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open scoped Classical
open RX.Spines RX.Shells RX.SegmentTrees
open RX.ShellWindows RX.AxisWindows RX.PreparedShells
variable {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n} {F:Region} {Q:Fin n→ Box ℝ}
variable {h:ShellFamily R V F Q} {w:Fin n→ℚ} {ρ:ℚ} {budget t:ℕ}
variable {k:Fin n→ℤ} {b:Fin n→ Bool} {T E U:Family n} {s:Segment}
open RX.DiskCuts RX.Dissection
variable {P:Region} {X D:Family n} {W cap B r:ℕ}
lemma zcq {K:Region} {Y:Family n} (sub:Y⊆ X)
   (size:sides K≤ cap) (lt:Y≠ X∨sides K< sides P) :
   Y.card*(cap+1)+ sides K< X.card*(cap+1)+ sides P:=by
 rcases lt with diff | less
 · have count:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,diff⟩)
   have h:=Nat.mul_le_mul_right (cap+1) (Nat.succ_le_of_lt count)
   rw [Nat.succ_mul] at h
   omega
 have h:=Nat.mul_le_mul_right (cap+1) (Finset.card_le_card sub)
 omega
private lemma zcr (disk:IsDisk P) (cost:sides P≤ W)
   (small:X.card≤1) (contained:X⊆ inside R P) (V:Family n) (Q:Fin n→ Box ℝ)
   (w g:Fin n→ℚ) (ng:∀ i,0≤ g i) :
   ∃ Z⊆ X,Isolates R W P Z ∧
     (∑ i∈X,w i)≤(∑ i∈Z,w i)+∑ i∈fresh V Q P,g i :=
 ⟨X,Finset.Subset.refl _,.leaf P X disk cost small contained,
   le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>ng i)⟩
lemma zcs (rect:∀ i,proper (R i)) (fr:IsFrame R F)
   (p:Prepared h w ρ budget t k b T E) (nn:∀ i,0≤ w i)
   (hr:0< r) (cuts:LocalCuts h b T B (100*B*t*r) W) :
   ∃ Z⊆ V,Isolates R W F Z ∧
     (∑ i∈V,w i)≤(∑ i∈Z,w i)+∑ i∈V,allowance w E r i:=by
 obtain ⟨cap,init,limit,make⟩:=cuts
 let g:=allowance w E r
 have ng:∀ i,0≤ g i:=zah w E r nn
 have go (m:ℕ) (P:Region) (X:Family n)
     (index:X.card*(cap+1)+ sides P= m)
     (disk:IsDisk P) (inF:P⊆ F) (size:sides P≤ cap)
     (sub:X⊆ V) (fits:∀ i∈X,boxSet (Q i)⊆ P) (all:fresh V Q P⊆ X) :
     ∃ Z⊆ X,Isolates R W P Z ∧
       (∑ i∈X,w i)≤(∑ i∈Z,w i)+∑ i∈fresh V Q P,g i:=by
   induction m using Nat.strong_induction_on generalizing P X with
   | h m ih =>
     by_cases small:X.card≤1
     · apply zcr disk (size.trans limit) small _ V Q w g ng
       exact fun i hi=>(zeZ R).mpr ((h.encloses i).trans (interior_mono (fits i hi)))
     obtain ⟨runs,U,disj,cover,few,freshU,cross,cut⟩ :=
       make P X disk inF size sub fits all (by omega)
     obtain ⟨D,inU,count,_,cost⟩:=zfD p r hr B runs disj cover few cross
     obtain ⟨J,Y,part⟩:=cut D inU count
     obtain ⟨once,child⟩:=zdB h rect part all
     have below (K:Region) (hk:K∈J) :
         ∃ Z⊆ Y K,Isolates R W K Z ∧
           (∑ i∈Y K,w i)≤(∑ i∈Z,w i)+∑ i∈fresh V Q K,g i:=by
       rcases part.next K hk with ⟨few,within⟩ | ⟨encl,lim,dec⟩
       · have costK:sides K≤ W :=
           (Finset.single_le_sum (f:=sides) (fun _ _=>Nat.zero_le _) hk).trans
             ((Nat.le_add_left _ _).trans part.cost)
         exact zcr (part.disks K hk) costK few within V Q w g ng
       have sm:=zcq (part.current K hk) lim dec
       rw [index] at sm
       exact ih _ sm K (Y K) rfl (part.disks K hk) ((part.sub K hk).trans inF)
         lim ((part.current K hk).trans sub) encl (child K hk).2
     choose! Z zs trees paid using below
     have separate:(J:Set Region).PairwiseDisjoint Z:=by
       intro K hk L hl ne
       exact (zed R rect (part.apart hk hl ne)).1.mono
         (zep R W rect (trees K hk)).1
         (zep R W rect (trees L hl)).1
     have amount:∑ i∈U \ D,w i≤∑ i∈U,g i:=by
       rw [show g= allowance w E r from rfl,zai]
       exact cost
     exact ⟨J.biUnion Z,Finset.biUnion_subset.mpr (fun K hk=>(zs K hk).trans (part.current K hk)),
       .split P J Z disk part.ne part.sub part.cover part.apart part.cost trees,
       zdC J Y Z (fresh V Q) X (fresh V Q P) U D w g nn ng part.survive amount
         (fun K hk=>(child K hk).1) freshU once separate paid⟩
 obtain ⟨A,sz,eq⟩:=fr.1
 have disk:IsDisk F:=eq.symm ▸ zbb sz
 have base:sides F≤ cap:=by rw [eq]; exact (zbi _).trans init
 have same:fresh V Q F= V:=Finset.filter_true_of_mem fun i _=>h.inside i
 have start:=go _ F V rfl disk Set.Subset.rfl base (Finset.Subset.refl _)
   (fun i _=>(h.inside i).trans interior_subset) same.subset
 rwa [same] at start
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open scoped Classical
open RX.Spines RX.Shells RX.SegmentTrees
open RX.ShellWindows RX.AxisWindows RX.PreparedShells
variable {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n} {F:Region} {Q:Fin n→ Box ℝ}
variable {h:ShellFamily R V F Q} {w:Fin n→ℚ} {ρ:ℚ} {budget t:ℕ}
variable {k:Fin n→ℤ} {b:Fin n→ Bool} {T E U:Family n} {s:Segment}
open RX.DiskCuts RX.Dissection
variable {P:Region} {X D:Family n} {W cap B r:ℕ}
open RX.DynamicProgram  RWt.WeightedIndependentSet
lemma zh9 {a d:ℕ} (tree:Isolates R a P X) (larger:a≤ d) :
   Isolates R d P X:=by
 induction tree with
 | leaf P X disk cost small fit =>
     exact .leaf P X disk (cost.trans larger) small fit
 | split P J Y disk ne sub cover apart budget _ ih =>
     exact .split P J Y disk ne sub cover apart (budget.trans larger) ih
end RP
namespace RP
open RX.Ranking
noncomputable def shellAxis {n:ℕ} (δ:ℝ) (i:Fin n) (I:AxisInterval ℕ):AxisInterval ℝ :=
 ⟨(I.lo:ℝ)+((i.val:ℝ) - 2*((n:ℝ)+1))*δ,
  (I.hi:ℝ)+((i.val:ℝ)+2*((n:ℝ)+1))*δ⟩
def shellCoords (J:AxisInterval ℝ):Set ℝ :=
 {J.lo,J.hi,(J.lo+J.hi)/2}
lemma zgV {n:ℕ} {δ:ℝ} (pos:0<δ) (i:Fin n) (I:AxisInterval ℕ) :
   (shellAxis δ i I).lo<(I.lo:ℝ)∧(I.hi:ℝ)<(shellAxis δ i I).hi:=by
 have rank:(i.val:ℝ)<(n:ℝ):=by exact_mod_cast i.isLt
 have size:0≤(n:ℝ):=Nat.cast_nonneg _
 have idx:0≤(i.val:ℝ):=Nat.cast_nonneg _
 have left:(i.val:ℝ) - 2*((n:ℝ)+1)<0:=by linarith
 have right:0<(i.val:ℝ)+2*((n:ℝ)+1):=by linarith
 exact ⟨add_lt_of_neg_right _ (mul_neg_of_neg_of_pos left pos),
   lt_add_of_pos_right _ (mul_pos right pos)⟩
lemma zgR {n:ℕ} {δ:ℝ} (pos:0<δ) (i:Fin n) (I:AxisInterval ℕ) :
   (I.lo:ℝ) - 4*((n:ℝ)+1)*δ<(shellAxis δ i I).lo ∧
     (shellAxis δ i I).hi<(I.hi:ℝ)+4*((n:ℝ)+1)*δ:=by
 have rank:(i.val:ℝ)<(n:ℝ):=by exact_mod_cast i.isLt
 have size:0≤(n:ℝ):=Nat.cast_nonneg _
 have idx:0≤(i.val:ℝ):=Nat.cast_nonneg _
 have left: -4*((n:ℝ)+1)<(i.val:ℝ) - 2*((n:ℝ)+1):=by linarith
 have right:(i.val:ℝ)+2*((n:ℝ)+1)<4*((n:ℝ)+1):=by linarith
 refine ⟨?_,add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right right pos)⟩
 have lower:(I.lo:ℝ)+ -4*((n:ℝ)+1)*δ<(shellAxis δ i I).lo :=
   add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right left pos)
 simpa only [neg_mul,←sub_eq_add_neg] using lower
lemma zgT {n:ℕ} {δ:ℝ} (pos:0<δ) (small:16*((n:ℝ)+1)*δ<1)
   (i j:Fin n) (I J:AxisInterval ℕ) (gap:I.hi< J.lo) :
   (shellAxis δ i I).hi<(shellAxis δ j J).lo:=by
 have integerGap:(I.hi:ℝ)+1≤(J.lo:ℝ):=by
   exact_mod_cast (Nat.succ_le_of_lt gap)
 have room:(I.hi:ℝ)+4*((n:ℝ)+1)*δ<(J.lo:ℝ) - 4*((n:ℝ)+1)*δ:=by
   nlinarith only [integerGap,small]
 exact ((zgR pos i I).2.trans room).trans (zgR pos j J).1
private inductive ShellCoordinate where
 | lower
 | upper
 | middle
private def shellBase (I:AxisInterval ℕ):ShellCoordinate→ℕ
 | .lower=>2*I.lo
 | .upper=>2*I.hi
 | .middle=>I.lo+I.hi
private noncomputable def shellOffset {n:ℕ} (i:Fin n):ShellCoordinate→ℝ
 | .lower=>(i.val:ℝ) - 2*((n:ℝ)+1)
 | .upper=>(i.val:ℝ)+2*((n:ℝ)+1)
 | .middle=>(i.val:ℝ)
private lemma zgW {n:ℕ} {δ:ℝ} {i:Fin n} {I:AxisInterval ℕ} {x:ℝ}
   (hx:x∈shellCoords (shellAxis δ i I)) :
   ∃ r:ShellCoordinate,x=(shellBase I r:ℝ)/2+ shellOffset i r*δ:=by
 rcases (Set.mem_insert_iff.mp hx) with lo | tail
 · refine ⟨.lower,lo.trans ?_⟩
   simp only [shellAxis,shellBase,shellOffset,Nat.cast_mul,Nat.cast_ofNat]
   ring
 rcases (Set.mem_insert_iff.mp tail) with hi | mid
 · refine ⟨.upper,hi.trans ?_⟩
   simp only [shellAxis,shellBase,shellOffset,Nat.cast_mul,Nat.cast_ofNat]
   ring
 · refine ⟨.middle,(Set.mem_singleton_iff.mp mid).trans ?_⟩
   simp only [shellAxis,shellBase,shellOffset,Nat.cast_add]
   ring
private lemma zg0 {n:ℕ} (i:Fin n) (r:ShellCoordinate) :
   -3*((n:ℝ)+1)< shellOffset i r∧shellOffset i r<3*((n:ℝ)+1):=by
 have rank:(i.val:ℝ)<(n:ℝ):=by exact_mod_cast i.isLt
 have size:0≤(n:ℝ):=Nat.cast_nonneg _
 have idx:0≤(i.val:ℝ):=Nat.cast_nonneg _
 cases r <;> simp only [shellOffset] <;> constructor <;> linarith
private lemma zg1 {n:ℕ} {i j:Fin n} {r t:ShellCoordinate}
   (eq:shellOffset i r= shellOffset j t):i= j:=by
 have ir:(i.val:ℝ)<(n:ℝ):=by exact_mod_cast i.isLt
 have jr:(j.val:ℝ)<(n:ℝ):=by exact_mod_cast j.isLt
 have sz:0≤(n:ℝ):=Nat.cast_nonneg _
 have ip:0≤(i.val:ℝ):=Nat.cast_nonneg _
 have jp:0≤(j.val:ℝ):=Nat.cast_nonneg _
 have eqRank:(i.val:ℝ)=(j.val:ℝ):=by
   cases r <;> cases t <;> simp only [shellOffset] at eq <;> linarith
 exact Fin.ext (by exact_mod_cast eqRank)
lemma zgU {n:ℕ} {δ:ℝ} (pos:0<δ) (small:16*((n:ℝ)+1)*δ<1)
   {i j:Fin n} (ne:i≠ j) (I J:AxisInterval ℕ) :
   Disjoint (shellCoords (shellAxis δ i I)) (shellCoords (shellAxis δ j J)):=by
 apply Set.disjoint_left.mpr
 intro x hx hy
 obtain ⟨r,eqI⟩:=zgW hx
 obtain ⟨t,eqJ⟩:=zgW hy
 let a:=shellBase I r
 let b:=shellBase J t
 let u:=shellOffset i r
 let v:=shellOffset j t
 have eq:(a:ℝ)/2+ u*δ=(b:ℝ)/2+ v*δ:=eqI.symm.trans eqJ
 have uBound: -3*((n:ℝ)+1)< u∧u<3*((n:ℝ)+1):=zg0 i r
 have vBound: -3*((n:ℝ)+1)< v∧v<3*((n:ℝ)+1):=zg0 j t
 have low: -6*((n:ℝ)+1)< u-v:=by linarith [uBound.1,vBound.2]
 have high:u-v<6*((n:ℝ)+1):=by linarith [uBound.2,vBound.1]
 have lowScaled:=mul_lt_mul_of_pos_right low pos
 have highScaled:=mul_lt_mul_of_pos_right high pos
 have ab:(a:ℝ)<(b:ℝ)+1:=by nlinarith only [eq,lowScaled,small]
 have ba:(b:ℝ)<(a:ℝ)+1:=by nlinarith only [eq,highScaled,small]
 have a_lt:a< b+1:=by exact_mod_cast ab
 have b_lt:b< a+1:=by exact_mod_cast ba
 have baseEq:a= b:=by omega
 rw [baseEq] at eq
 have sameOffset:u= v:=mul_right_cancel₀ pos.ne' (add_left_cancel eq)
 exact ne (zg1 sameOffset)
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Regions RX.Spines
open scoped Topology
noncomputable def shellBox {n:ℕ} (δ:ℝ) (R:Fin n→ Box ℕ) (i:Fin n):Box ℝ :=
 ⟨shellAxis δ i (R i).x,shellAxis δ i (R i).y⟩
private lemma zgX {n:ℕ} {B:Box ℝ} {R:Fin n→ Box ℕ}
   (size:proper B) (rectangles:∀ i,proper (R i))
   (inside:∀ i,closed (R i)⊆ interior (boxSet B)) :
   ∃ e:ℝ,0< e∧e<1∧∀ i:Fin n,
     B.x.lo<((R i).x.lo:ℝ) - e∧((R i).x.hi:ℝ)+ e< B.x.hi ∧
     B.y.lo<((R i).y.lo:ℝ) - e∧((R i).y.hi:ℝ)+ e< B.y.hi:=by
 have both (i:Fin n) :
     B.x.lo<((R i).x.lo:ℝ)∧((R i).x.hi:ℝ)< B.x.hi ∧
     B.y.lo<((R i).y.lo:ℝ)∧((R i).y.hi:ℝ)< B.y.hi:=by
   have x:((R i).x.lo:ℝ)≤(R i).x.hi :=
     Nat.cast_le.mpr (rectangles i).1.le
   have y:((R i).y.lo:ℝ)≤(R i).y.hi :=
     Nat.cast_le.mpr (rectangles i).2.le
   have low:(((R i).x.lo:ℝ),((R i).y.lo:ℝ))∈interior (boxSet B) :=
     inside i ⟨⟨le_rfl,x⟩,⟨le_rfl,y⟩⟩
   have high:(((R i).x.hi:ℝ),((R i).y.hi:ℝ))∈interior (boxSet B) :=
     inside i ⟨⟨x,le_rfl⟩,⟨y,le_rfl⟩⟩
   rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc] at low high
   exact ⟨low.1.1,high.1.2,low.2.1,high.2.2⟩
 have locally:∀ᶠ e in 𝓝[>] (0:ℝ),∀ i∈(Finset.univ:Finset (Fin n)),
     B.x.lo<((R i).x.lo:ℝ) - e∧((R i).x.hi:ℝ)+ e< B.x.hi ∧
     B.y.lo<((R i).y.lo:ℝ) - e∧((R i).y.hi:ℝ)+ e< B.y.hi:=by
   apply (Filter.eventually_all_finset (Finset.univ:Finset (Fin n))).2
   intro i _
   obtain ⟨xl,xh,yl,yh⟩:=both i
   let mx:=min (((R i).x.lo:ℝ) - B.x.lo) (B.x.hi - (R i).x.hi)
   let my:=min (((R i).y.lo:ℝ) - B.y.lo) (B.y.hi - (R i).y.hi)
   have mxPos:0< mx:=lt_min (sub_pos.mpr xl) (sub_pos.mpr xh)
   have myPos:0< my:=lt_min (sub_pos.mpr yl) (sub_pos.mpr yh)
   filter_upwards [Ioo_mem_nhdsGT (lt_min mxPos myPos)] with e near
   obtain ⟨ex,ey⟩:=lt_min_iff.mp near.2
   obtain ⟨exl,exh⟩:=lt_min_iff.mp ex
   obtain ⟨eyl,eyh⟩:=lt_min_iff.mp ey
   exact ⟨by linarith,by linarith,by linarith,by linarith⟩
 have upperPos:(0:ℝ)< min 1 (min (B.x.hi - B.x.lo) (B.y.hi - B.y.lo)) :=
   lt_min zero_lt_one (lt_min (sub_pos.mpr size.1) (sub_pos.mpr size.2))
 have short:∀ᶠ e in 𝓝[>] (0:ℝ),e∈Set.Ioo 0 (min 1 (min (B.x.hi - B.x.lo) (B.y.hi - B.y.lo))) :=
   Ioo_mem_nhdsGT upperPos
 obtain ⟨e,h,fit⟩:=(short.and locally).exists
 exact ⟨e,h.1,h.2.trans_le (min_le_left _ _),fun i=>fit i (Finset.mem_univ i)⟩
lemma zg5 {n:ℕ} {B:Box ℝ} {R:Fin n→ Box ℕ}
   (size:proper B) (rectangles:∀ i,proper (R i))
   (inside:∀ i,closed (R i)⊆ interior (boxSet B)) :
   ∃ δ:ℝ,0<δ∧16*((n:ℝ)+1)*δ<1 ∧
     ∀ i,boxSet (shellBox δ R i)⊆ openBox B:=by
 obtain ⟨e,ePos,eSmall,fit⟩:=zgX size rectangles inside
 let K:ℝ:=16*((n:ℝ)+1)
 let δ:=e / K
 have kPos:0< K:=by dsimp [K]; positivity
 have pos:0<δ:=div_pos ePos kPos
 have radius:K*δ= e:=by
   change K*(e / K)= e
   rw [mul_comm,div_mul_cancel₀ e kPos.ne']
 have small:16*((n:ℝ)+1)*δ<1:=radius.trans_lt eSmall
 have bound:4*((n:ℝ)+1)*δ≤ e:=by
   rw [←radius]
   apply mul_le_mul_of_nonneg_right _ pos.le
   dsimp [K]
   linarith [Nat.cast_nonneg (α:=ℝ) n]
 refine ⟨δ,pos,small,fun i z hz=>?_⟩
 obtain ⟨xl,xh,yl,yh⟩:=fit i
 obtain ⟨xlo,xhi⟩:=zgR pos i (R i).x
 obtain ⟨ylo,yhi⟩:=zgR pos i (R i).y
 change ((shellAxis δ i (R i).x).lo≤ z.1∧z.1≤(shellAxis δ i (R i).x).hi) ∧
   ((shellAxis δ i (R i).y).lo≤ z.2∧z.2≤(shellAxis δ i (R i).y).hi) at hz
 exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
   ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking RX.CellGrid
open scoped Classical
open RX.Shells RX.Spines
variable {n:ℕ} {V:Family n} {B:Box ℝ} {R:Fin n→ Box ℕ}
variable {Q:Fin n→ Box ℝ}
lemma zeT (size:proper B) (rect:∀ i,proper (R i))
   (inside:∀ i,closed (R i)⊆ interior (boxSet B))
   (ind:(graph R).IsIndepSet V) :
   ∃ Q,ShellFamily R V (boxSet B) Q:=by
 obtain ⟨δ,pos,small,fit⟩:=zg5 size rect inside
 let A:=shellBox δ R
 have x (i):=zgV pos i (R i).x
 have y (i):=zgV pos i (R i).y
 have sep (i j:Fin n) (h:separatedBy (·<·) (R i) (R j)) :
     separatedBy (·<·) (A i) (A j):=by
   rcases h with h | h | h | h
   · exact Or.inl (zgT pos small i j _ _ h)
   · exact Or.inr (Or.inl (zgT pos small j i _ _ h))
   · exact Or.inr (Or.inr (Or.inl (zgT pos small i j _ _ h)))
   exact Or.inr (Or.inr (Or.inr (zgT pos small j i _ _ h)))
 refine ⟨A,?_,?_,?_,?_,?_,?_⟩
 · intro i
   exact ⟨(x i).1.trans ((Nat.cast_lt.mpr (rect i).1).trans (x i).2),
     (y i).1.trans ((Nat.cast_lt.mpr (rect i).2).trans (y i).2)⟩
 · intro i
   simp only [boxSet,interior_prod_eq,interior_Icc]
   intro p hp
   exact ⟨⟨(x i).1.trans_le hp.1.1,hp.1.2.trans_lt (x i).2⟩,
     ⟨(y i).1.trans_le hp.2.1,hp.2.2.trans_lt (y i).2⟩⟩
 · intro i
   simp only [boxSet,interior_prod_eq,interior_Icc]
   exact fit i
 · intro i hi j hj ne
   have apart:separatedBy (·<·) (R i) (R j):=by
     by_contra bad
     exact ind hi hj ne ⟨ne,bad⟩
   apply Set.disjoint_left.mpr
   intro p left right
   rcases sep i j apart with h | h | h | h
   · exact (not_lt_of_ge (right.1.1.trans left.1.2)) h
   · exact (not_lt_of_ge (left.1.1.trans right.1.2)) h
   · exact (not_lt_of_ge (right.2.1.trans left.2.2)) h
   exact (not_lt_of_ge (left.2.1.trans right.2.2)) h
 · exact fun i _ j _ ne=>zgU pos small ne (R i).x (R j).x
 exact fun i _ j _ ne=>zgU pos small ne (R i).y (R j).y
lemma zbt (Q:Box ℝ) (size:proper Q) (b:Bool) :
   points (central Q size b)⊆ boxSet Q ∧
   heights (central Q size b)⊆ coordinates Q.y ∧
   heights (turn (central Q size b))⊆ coordinates Q.x:=by
 have mid (I:AxisInterval ℝ) (h:I.lo< I.hi):(I.lo+I.hi)/2∈Set.Icc I.lo I.hi :=
   ⟨by linarith,by linarith⟩
 cases b
 · refine ⟨?_,?_,?_⟩
   · intro p hp
     exact ⟨hp.1,(show p.2=(Q.y.lo+Q.y.hi)/2 from hp.2).symm ▸ mid Q.y size.2⟩
   · simp [heights,central,coordinates,Set.subset_def]
   simp [heights,turn,central,coordinates,Set.subset_def]
 refine ⟨?_,?_,?_⟩
 · intro p hp
   exact ⟨(show p.1=(Q.x.lo+Q.x.hi)/2 from hp.1).symm ▸ mid Q.x size.1,hp.2⟩
 · simp [heights,central,coordinates,Set.subset_def]
 simp [heights,turn,central,coordinates,Set.subset_def]
lemma zdA (shell:ShellFamily R V (boxSet B) Q) (b:Fin n→ Bool) :
   Free (fun i=>central (Q i) (shell.size i) (b i)) V B:=by
 have ok (i):=zbt (Q i) (shell.size i) (b i)
 refine ⟨?_,?_,?_,?_⟩
 · intro i _
   have inside:=shell.inside i
   simp only [boxSet,interior_prod_eq,interior_Icc] at inside
   exact (ok i).1.trans inside
 · intro i hi j hj ne
   exact (shell.separate hi hj ne).mono (ok i).1 (ok j).1
 · intro i hi j hj ne
   exact (shell.y hi hj ne).mono (ok i).2.1 (ok j).2.1
 intro i hi j hj ne
 exact (shell.x hi hj ne).mono (ok i).2.2 (ok j).2.2
end RP
namespace RP
lemma zie (r:ℕ) (hr:0< r) :
   ∃ t:ℕ,8≤ t∧t≤2048*(Nat.log 2 r+1) ∧
     8*(t:ℝ)^2* Real.exp (-(t:ℝ)/8)≤1/(64*(r:ℝ)):=by
 let h:=Nat.log 2 r+1
 let t:=2048*h
 have hPos:0< h:=Nat.succ_pos _
 have rBound:(r:ℝ)≤(2:ℝ)^h:=by
   exact_mod_cast (Nat.lt_pow_succ_log_self (b:=2) (by decide) r).le
 have hBound:(h:ℝ)≤(2:ℝ)^h:=by
   exact_mod_cast h.lt_two_pow_self.le
 have powerBound:(2:ℝ)^(31+(h*2+h))≤(2:ℝ)^(256*h) :=
   pow_le_pow_right₀ (by norm_num) (by omega)
 have expTwo:(2:ℝ)≤ Real.exp 1:=by
   have estimate:=Real.add_one_le_exp (1:ℝ)
   norm_num at estimate
   exact estimate
 have scale:(t:ℝ)/8=((256*h:ℕ):ℝ)*1:=by
   simp only [t,Nat.cast_mul,Nat.cast_ofNat,mul_one]
   ring
 have growth:8*(t:ℝ)^2*(64*(r:ℝ))≤ Real.exp ((t:ℝ)/8):=by
   calc
     _=(2:ℝ)^31*((h:ℝ)^2*(r:ℝ)):=by
       simp only [t,Nat.cast_mul,Nat.cast_ofNat]
       ring
     _≤(2:ℝ)^31*(((2:ℝ)^h)^2*(2:ℝ)^h):=by
       gcongr
     _=(2:ℝ)^(31+(h*2+h)):=by
       rw [pow_add (2:ℝ) 31 (h*2+h),pow_add (2:ℝ) (h*2) h,pow_mul (2:ℝ) h 2]
     _≤(2:ℝ)^(256*h):=powerBound
     _≤(Real.exp 1)^(256*h):=pow_le_pow_left₀ (by norm_num) expTwo _
     _= _:=by rw [scale,Real.exp_nat_mul]
 have denominator:0<64*(r:ℝ):=by
   exact mul_pos (by norm_num) (by exact_mod_cast hr)
 refine ⟨t,by dsimp [t]; omega,le_rfl,?_⟩
 apply (le_div_iff₀ denominator).2
 rw [show -(t:ℝ)/8= -((t:ℝ)/8) by ring,Real.exp_neg]
 calc
   _=(8*(t:ℝ)^2*(64*(r:ℝ)))*(Real.exp ((t:ℝ)/8))⁻¹:=by ring
   _≤ Real.exp ((t:ℝ)/8)*(Real.exp ((t:ℝ)/8))⁻¹ :=
     mul_le_mul_of_nonneg_right growth (by positivity)
   _=1:=mul_inv_cancel₀ (Real.exp_ne_zero _)
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open scoped Classical
open RX.Spines RX.Shells RX.SegmentTrees
open RX.ShellWindows RX.AxisWindows RX.PreparedShells
variable {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n} {F:Region} {Q:Fin n→ Box ℝ}
variable {h:ShellFamily R V F Q} {w:Fin n→ℚ} {ρ:ℚ} {budget t:ℕ}
variable {k:Fin n→ℤ} {b:Fin n→ Bool} {T E U:Family n} {s:Segment}
lemma zc3 (Q:Fin n→ Box ℝ) (V:Family n) (t:ℕ)
   (k:Fin n→ℤ) (b:Fin n→ Bool) :
   exceptional Q V t k b⊆ V:=by
 intro i hi
 obtain ⟨j,_,h⟩:=Finset.mem_biUnion.mp hi
 obtain ⟨v,_,h⟩:=Finset.mem_biUnion.mp h
 obtain ⟨W,hw,mem⟩:=Finset.mem_biUnion.mp h
 have sub:=(zaT _ _ _ _ _ (Finset.mem_filter.mp hw).1).1
 exact (Finset.mem_filter.mp (sub mem)).1
end RP
namespace RP
open scoped BigOperators
lemma zbD {ι:Type} (S:Finset ι) (w:ι→ℚ)
   (nonneg:∀ i∈S,0≤ w i) :
   ∃ D:ℕ,0< D∧∃ n:ι→ℕ,∀ i∈S,(D:ℚ)* w i=(n i:ℚ):=by
 classical
 let D:=∏ i∈S,(w i).den
 have pos:0< D:=Finset.prod_pos (fun i _=>(w i).den_pos)
 let n (i:ι):=(∏ j∈S.erase i,(w j).den)*(w i).num.toNat
 refine ⟨D,pos,n,?_⟩
 intro i hi
 have numerator:0≤(w i).num:=Rat.num_nonneg.mpr (nonneg i hi)
 have cancel:((w i).den:ℚ)* w i=((w i).num:ℚ):=by
   have denom:((w i).den:ℚ)≠0:=Nat.cast_ne_zero.mpr (w i).den_ne_zero
   calc
     _=((w i).den:ℚ)*(((w i).num:ℚ) / ((w i).den:ℚ)) :=
       congrArg (fun q:ℚ=>((w i).den:ℚ)* q) (Rat.num_div_den (w i)).symm
     _= _:=by rw [mul_comm,div_mul_cancel₀ _ denom]
 have castNumerator:((w i).num.toNat:ℚ)=((w i).num:ℚ):=by
   simpa only [Int.cast_natCast] using
     congrArg (fun k:ℤ=>(k:ℚ)) (Int.toNat_of_nonneg numerator)
 change ((∏ j∈S,(w j).den:ℕ):ℚ)* w i =
   (((∏ j∈S.erase i,(w j).den)*(w i).num.toNat:ℕ):ℚ)
 rw [←Finset.prod_erase_mul S (fun j=>(w j).den) hi,Nat.cast_mul,Nat.cast_mul,
   mul_assoc,cancel,castNumerator]
private def copy_fiber {ι:Type} (n:ι→ℕ) (i:ι):Finset (ι×ℕ) :=
 ({i}:Finset ι) ×ˢ Finset.range (n i)
noncomputable def indexed_copies {ι:Type} (S:Finset ι) (n:ι→ℕ):Finset (ι×ℕ):=by
 classical
 exact S.biUnion (copy_fiber n)
lemma zeY {ι:Type} {S:Finset ι} {n:ι→ℕ} {p:ι×ℕ} :
   p∈indexed_copies S n↔p.1∈S∧p.2< n p.1:=by
 classical
 simp only [indexed_copies,Finset.mem_biUnion,copy_fiber,Finset.mem_product,
   Finset.mem_singleton,Finset.mem_range]
 constructor
 · rintro ⟨i,hi,rfl,hk⟩
   exact ⟨hi,hk⟩
 · exact fun ⟨hi,hk⟩=>⟨p.1,hi,rfl,hk⟩
lemma zbl {ι:Type} (S:Finset ι) (n:ι→ℕ) :
   (indexed_copies S n).card=∑ i∈S,n i:=by
 classical
 have disjoint:(S:Set ι).PairwiseDisjoint (copy_fiber n):=by
   intro i _ j _ ne
   apply Finset.disjoint_left.mpr
   intro p hi hj
   have pi:=Finset.mem_singleton.mp (Finset.mem_product.mp hi).1
   have pj:=Finset.mem_singleton.mp (Finset.mem_product.mp hj).1
   exact ne (pi.symm.trans pj)
 rw [indexed_copies,Finset.card_biUnion disjoint]
 simp [copy_fiber]
private lemma zbm {ι:Type} {D:ℕ} (S:Finset ι) (n:ι→ℕ)
   (w:ι→ℚ) (scale:∀ i∈S,(D:ℚ)* w i=(n i:ℚ)) :
   ((indexed_copies S n).card:ℚ)=(D:ℚ)*∑ i∈S,w i:=by
 rw [zbl,Nat.cast_sum,Finset.mul_sum]
 exact Finset.sum_congr rfl (fun i hi=>(scale i hi).symm)
lemma zgy {ι:Type} {S:Finset ι} {n:ι→ℕ} {D:ℕ}
   {w:ι→ℚ} {T:Finset (ι×ℕ)} {ρ:ℚ} (positive:0< D)
   (scale:∀ i∈S,(D:ℚ)* w i=(n i:ℚ))
   (kept:T⊆ indexed_copies S n)
   (enough:(1 - ρ)*((indexed_copies S n).card:ℚ)≤(T.card:ℚ)) :
   ∃ R:Finset ι,R⊆ S∧(∀ i,i∈R↔∃ k,(i,k)∈T) ∧
     (∃ pick:ι→ℕ,∀ i∈R,(i,pick i)∈T) ∧
     (1 - ρ)*(∑ i∈S,w i)≤∑ i∈R,w i:=by
 classical
 let R:=T.image Prod.fst
 have represented (i:ι):i∈R↔∃ k,(i,k)∈T:=by
   constructor
   · intro hi
     obtain ⟨⟨j,k⟩,h,eq⟩:=Finset.mem_image.mp hi
     exact ⟨k,eq ▸ h⟩
   · rintro ⟨k,hk⟩
     exact Finset.mem_image.mpr ⟨(i,k),hk,rfl⟩
 have sub:R⊆ S:=by
   intro i hi
   obtain ⟨k,hk⟩:=(represented i).mp hi
   exact (zeY.mp (kept hk)).1
 have select:∃ pick:ι→ℕ,∀ i∈R,(i,pick i)∈T:=by
   let pick (i:ι):=if hi:i∈R then ((represented i).mp hi).choose else 0
   refine ⟨pick,?_⟩
   intro i hi
   simpa only [pick,dif_pos hi] using ((represented i).mp hi).choose_spec
 refine ⟨R,sub,represented,select,?_⟩
 have within:T⊆ indexed_copies R n:=by
   intro p hp
   exact zeY.mpr ⟨(represented p.1).mpr ⟨p.2,hp⟩,
     (zeY.mp (kept hp)).2⟩
 have cardBound:(T.card:ℚ)≤((indexed_copies R n).card:ℚ) :=
   Nat.cast_le.mpr (Finset.card_le_card within)
 have allScale:=zbm S n w scale
 have retainedScale:=zbm R n w (fun i hi=>scale i (sub hi))
 have pos:(0:ℚ)< D:=Nat.cast_pos.mpr positive
 refine (mul_le_mul_iff_right₀ pos).mp ?_
 rw [mul_left_comm,←allScale,←retainedScale]
 exact enough.trans cardBound
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Spines
private def projection_CopyPlacement (s:Segment) (axis:Bool):Set ℝ :=
 Set.Icc (copyEndpoint axis false s) (copyEndpoint axis true s)
private lemma zcY (s:Segment) (axis:Bool) :
   copyEndpoint axis false s≤ copyEndpoint axis true s:=by
 by_cases h:s.vertical= axis
 · simpa [copyEndpoint,h] using s.length_pos.le
 · simp [copyEndpoint,h]
private lemma zcU (s:Segment) (axis e:Bool) :
   copyEndpoint axis e s∈projection_CopyPlacement s axis:=by
 cases e
 · exact ⟨le_rfl,zcY s axis⟩
 · exact ⟨zcY s axis,le_rfl⟩
private lemma zfO (s:Segment) :
   points s= projection_CopyPlacement s false ×ˢ projection_CopyPlacement s true:=by
 cases h:s.vertical <;> simp [projection_CopyPlacement,points,copyEndpoint,h,trace,Set.Icc_self]
private def translate (s:Segment) (a:ℝ):Segment :=
 ⟨s.vertical,s.lo+ a,s.hi+ a,s.level+ a,by linarith [s.length_pos]⟩
private lemma zcX (s:Segment) (a:ℝ) (axis e:Bool) :
   copyEndpoint axis e (translate s a)= copyEndpoint axis e s+ a:=by
 cases axis <;> cases e <;> cases h:s.vertical <;> simp [copyEndpoint,translate,h]
private lemma zdl (Z:Finset ℝ) :
   ∃ δ:ℝ,0<δ∧∀ a∈Z,∀ b∈Z,a< b→δ≤ b - a:=by
 classical
 let P:=(Z ×ˢ Z).filter fun p=>p.1< p.2
 by_cases h:P.Nonempty
 · obtain ⟨p,hp,minGap⟩:=Finset.exists_min_image P (fun p=>p.2 - p.1) h
   exact ⟨p.2 - p.1,sub_pos.mpr (Finset.mem_filter.mp hp).2,fun a ha b hb ab =>
     minGap (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,ab⟩)⟩
 · exact ⟨1,zero_lt_one,fun a ha b hb ab =>
     (h ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,ab⟩⟩).elim⟩
private lemma zen {a b l u:ℝ} (ab:a≤ b) (lu:l≤ u) :
   Disjoint (Set.Icc a b) (Set.Icc l u)↔b< l∨u< a:=by
 refine ⟨fun dis=>?_,?_⟩
 · by_contra! overlap
   have first:max a l∈Set.Icc a b:=⟨le_max_left ..,max_le ab overlap.1⟩
   have second:max a l∈Set.Icc l u:=⟨le_max_right ..,max_le overlap.2 lu⟩
   exact Set.disjoint_left.mp dis first second
 · rintro (early | late)
   · exact Set.disjoint_left.mpr (fun _ hx hy=>early.not_ge (hy.1.trans hx.2))
   · exact Set.disjoint_left.mpr (fun _ hx hy=>late.not_ge (hx.1.trans hy.2))
lemma zbR {ι:Type} {S:ι→ Segment} {V:Finset ι} {B:Box ℝ}
   (free:Free S V B) (n:ι→ℕ) :
   ∃ T:ι×ℕ→ Segment,
     Free T (indexed_copies V n) B ∧
     (∀ p∈indexed_copies V n,(T p).vertical=(S p.1).vertical) ∧
     ∀ p∈indexed_copies V n,∀ q∈indexed_copies V n,∀ axis e f:Bool,
       copyEndpoint axis e (S p.1)< copyEndpoint axis f (S q.1) →
         copyEndpoint axis e (T p)< copyEndpoint axis f (T q):=by
 classical
 let coordinates:=({B.x.lo,B.x.hi,B.y.lo,B.y.hi}:Finset ℝ) ∪
   (V ×ˢ (Finset.univ:Finset (Bool× Bool))).image
     (fun p=>copyEndpoint p.2.1 p.2.2 (S p.1))
 have member (i:ι) (hi:i∈V) (a e:Bool) :
     copyEndpoint a e (S i)∈coordinates :=
   Finset.mem_union_right _ (Finset.mem_image.mpr
     ⟨(i,a,e),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩)
 obtain ⟨δ,positive,gap⟩:=zdl coordinates
 let K:=V.sup n
 let step:ℝ:=δ / ((K:ℝ)+1)
 have den:0<(K:ℝ)+1:=by positivity
 have stepPos:0< step:=div_pos positive den
 let shift (k:ℕ):ℝ:=step*(k:ℝ)
 have small (p:ι×ℕ) (hp:p∈indexed_copies V n) :
     0≤ shift p.2∧shift p.2<δ:=by
   have bound:p.2≤ K :=
     (zeY.mp hp).2.le.trans (Finset.le_sup (f:=n) (zeY.mp hp).1)
   have castBound:(p.2:ℝ)≤(K:ℝ):=Nat.cast_le.mpr bound
   refine ⟨mul_nonneg stepPos.le (Nat.cast_nonneg _),?_⟩
   calc
     shift p.2< step*((K:ℝ)+1):=mul_lt_mul_of_pos_left (by linarith) stepPos
     _=δ:=div_mul_cancel₀ _ den.ne'
 let T (p:ι×ℕ):=translate (S p.1) (shift p.2)
 have ordered (p q:ι×ℕ) (hp:p∈indexed_copies V n) (hq:q∈indexed_copies V n)
     (axis e f:Bool) (before:copyEndpoint axis e (S p.1)< copyEndpoint axis f (S q.1)) :
     copyEndpoint axis e (T p)< copyEndpoint axis f (T q):=by
   have m:=gap _ (member _ (zeY.mp hp).1 axis e)
     _ (member _ (zeY.mp hq).1 axis f) before
   have a:=(small p hp).2
   have b:=(small q hq).1
   simp only [T,zcX]
   linarith
 have endpointDistinct (p q:ι×ℕ) (hp:p∈indexed_copies V n)
     (hq:q∈indexed_copies V n) (other:p≠ q) (axis e f:Bool) :
     copyEndpoint axis e (T p)≠ copyEndpoint axis f (T q):=by
   intro clash
   rcases lt_trichotomy (copyEndpoint axis e (S p.1)) (copyEndpoint axis f (S q.1)) with h | h | h
   · exact (ordered p q hp hq axis e f h).ne clash
   · by_cases same:p.1= q.1
     · have shift_eq:shift p.2= shift q.2:=by
         simp only [T,zcX,h] at clash
         exact add_left_cancel clash
       have index:p.2= q.2:=by
         have castIndex:(p.2:ℝ)=(q.2:ℝ):=mul_left_cancel₀ stepPos.ne' shift_eq
         exact Nat.cast_injective castIndex
       exact other (Prod.ext same index)
     · have distinct:Disjoint (heights (if axis then S p.1 else turn (S p.1)))
           (heights (if axis then S q.1 else turn (S q.1))):=by
         cases axis
         · exact free.distinctX (zeY.mp hp).1 (zeY.mp hq).1 same
         · exact free.distinctY (zeY.mp hp).1 (zeY.mp hq).1 same
       exact Set.disjoint_left.mp distinct
         (zbQ axis e (S p.1))
         ((zeX _ _ _).mpr ⟨f,h.symm⟩)
   · exact (ordered q p hq hp axis f e h).ne clash.symm
 refine ⟨T,⟨?_,?_,?_,?_⟩,fun _ _=>rfl,fun p hp q hq=>ordered p q hp hq⟩
 · intro p hp z hz
   have original:=free.inside p.1 (zeY.mp hp).1
   have inOld (e:Bool):(copyEndpoint false e (S p.1),copyEndpoint true e (S p.1)) ∈
       openBox B:=original (by
     rw [zfO]
     exact ⟨zcU (S p.1) false e,zcU (S p.1) true e⟩)
   have marginX:=gap _ (member _ (zeY.mp hp).1 false true)
     B.x.hi (by simp [coordinates]) (inOld true).1.2
   have marginY:=gap _ (member _ (zeY.mp hp).1 true true)
     B.y.hi (by simp [coordinates]) (inOld true).2.2
   rw [zfO] at hz
   have xlo:=hz.1.1
   have xhi:=hz.1.2
   have ylo:=hz.2.1
   have yhi:=hz.2.2
   simp only [T,zcX] at xlo xhi ylo yhi
   have hx:=(inOld false).1.1
   have hy:=(inOld false).2.1
   have shifts:=small p hp
   exact ⟨⟨by linarith [shifts.1],by linarith [shifts.2]⟩,
     ⟨by linarith [shifts.1],by linarith [shifts.2]⟩⟩
 · intro p hp q hq other
   have transfer (axis:Bool) (d:Disjoint (projection_CopyPlacement (S p.1) axis) (projection_CopyPlacement (S q.1) axis)) :
       Disjoint (projection_CopyPlacement (T p) axis) (projection_CopyPlacement (T q) axis):=by
     have src:=(zen (zcY (S p.1) axis) (zcY (S q.1) axis)).mp d
     apply (zen (zcY (T p) axis) (zcY (T q) axis)).mpr
     exact src.imp (ordered p q hp hq axis true false) (ordered q p hq hp axis true false)
   have parallel_disjoint (axis:Bool) (pnormal:(T p).vertical≠ axis)
       (qnormal:(T q).vertical≠ axis) :
       Disjoint (projection_CopyPlacement (T p) axis) (projection_CopyPlacement (T q) axis):=by
     have neq:=endpointDistinct p q hp hq other axis false false
     have levels:(T p).level≠(T q).level:=by simpa [copyEndpoint,pnormal,qnormal] using neq
     simpa [projection_CopyPlacement,copyEndpoint,pnormal,qnormal,Set.Icc_self] using
       (Set.disjoint_singleton.mpr levels)
   change Disjoint (points (T p)) (points (T q))
   rw [zfO,zfO,Set.disjoint_prod]
   by_cases same:p.1= q.1
   · cases h:(S p.1).vertical
     · exact Or.inr (parallel_disjoint true (by simp [T,translate,h]) (by simp [T,translate,←same,h]))
     · exact Or.inl (parallel_disjoint false (by simp [T,translate,h]) (by simp [T,translate,←same,h]))
   · have src:=free.separate (zeY.mp hp).1 (zeY.mp hq).1 same
     change Disjoint (points (S p.1)) (points (S q.1)) at src
     rw [zfO,zfO,Set.disjoint_prod] at src
     exact src.imp (transfer false) (transfer true)
 · intro p hp q hq other
   apply Set.disjoint_left.mpr
   intro a ha hb
   obtain ⟨e,he⟩:=(zeX true (T p) a).mp ha
   obtain ⟨f,hf⟩:=(zeX true (T q) a).mp hb
   exact endpointDistinct p q hp hq other true e f (he.trans hf.symm)
 · intro p hp q hq other
   apply Set.disjoint_left.mpr
   intro a ha hb
   obtain ⟨e,he⟩:=(zeX false (T p) a).mp ha
   obtain ⟨f,hf⟩:=(zeX false (T q) a).mp hb
   exact endpointDistinct p q hp hq other false e f (he.trans hf.symm)
end RP
namespace RP
open RX.Definitions RX.Ranking RX.Regions RX.Spines
open RX.SegmentTrees
open scoped BigOperators
lemma zh7 {ι:Type} {B:Box ℝ} {S:ι→ Segment} {V:Finset ι}
   (size:proper B) (free:Free S V B) (w:ι→ℚ) (nonneg:∀ i∈V,0≤ w i)
   {ρ:ℚ} {W:ℕ} (unweighted:SegmentBound (ι×ℕ) B ρ W) :
   ∃ R⊆ V,(1 - ρ)*(∑ i∈V,w i)≤∑ i∈R,w i ∧
     ∃ (U:Set Region) (leaf:ι→ Region) (g h:ℝ ≃o ℝ),
       RegionTree W (boxSet B) U∧Set.InjOn leaf (R:Set ι) ∧
       axisMap g h '' boxSet B= boxSet B ∧
       ∀ i∈R,leaf i∈U∧points (S i)⊆ interior (axisMap g h '' leaf i):=by
 obtain ⟨D,positive,n,scale⟩:=zbD V w nonneg
 obtain ⟨copies,copyFree,direction,order⟩:=zbR free n
 obtain ⟨T,subT,enough,U,copyLeaf,tree,distinct,isolated⟩ :=
   unweighted copies (indexed_copies V n) copyFree
 obtain ⟨R,subR,_,⟨pick,kept⟩,weight⟩:=zgy positive scale subT enough
 let representative (i:ι):=(i,pick i)
 have inCopies (i:ι) (hi:i∈R):representative i∈indexed_copies V n:=subT (kept i hi)
 obtain ⟨g,h,_,_,_,_,frame,restored⟩ :=
   zgx (T:=copies∘ representative) size free subR
     (fun i hi=>copyFree.inside _ (inCopies i hi))
     (fun i hi=>direction _ (inCopies i hi))
     (fun i hi j hj a e f lt =>
       order _ (inCopies i hi) _ (inCopies j hj) a e f lt)
 refine ⟨R,subR,weight,U,copyLeaf∘ representative,g,h,tree,?_,frame,?_⟩
 · intro i hi j hj eq
   have same:=distinct (kept i hi) (kept j hj) eq
   exact congrArg Prod.fst same
 · intro i hi
   obtain ⟨member,contained⟩:=isolated (representative i) (kept i hi)
   refine ⟨member,?_⟩
   rw [←restored i hi,←zaJ]
   exact Set.image_mono contained
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.Spines RX.SegmentTrees
lemma zh6 {ι:Type} {B:Box ℝ} {S:ι→ Segment} {V:Finset ι}
   (size:proper B) (free:Free S V B) (w:ι→ℚ) (nonneg:∀ i∈V,0≤ w i)
   {ρ:ℚ} {W:ℕ} (unweighted:SegmentBound (ι×ℕ) B ρ W) :
   ∃ R⊆ V,(1 - ρ)*(∑ i∈V,w i)≤∑ i∈R,w i∧isolates S R (boxSet B) W:=by
 obtain ⟨R,sub,weight,U,leaf,g,h,tree,inj,frame,inside⟩ :=
   zh7 size free w nonneg unweighted
 have image:=zaU g h tree
 rw [frame] at image
 refine ⟨R,sub,weight,_,fun i=>axisMap g h '' leaf i,image,?_,?_⟩
 · intro i hi j hj same
   exact inj hi hj (Set.image_injective.mpr (axisMap g h).injective same)
 intro i hi
 exact ⟨⟨leaf i,(inside i hi).1,rfl⟩,(inside i hi).2⟩
end RP
namespace RP
open RX.Definitions RX.Regions RX.Ranking
open RX.Spines RX.SegmentTrees RX.Shells
open RX.PreparedShells RX.ShellWindows RX.DiskCuts
open RX.Dissection RX.DynamicProgram RWt.WeightedIndependentSet
open scoped Classical
lemma zde (disk_splitting:RX.DiskFaces.DiskSplitting) {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n}
   {F:Region} {Q:Fin n→ Box ℝ}
   (rect:∀ i,proper (R i)) (h:ShellFamily R V F Q) (b:Fin n→ Bool)
   (T:Family n) (k q:ℕ)
   (tree:isolates (fun i=>central (Q i) (h.size i) (b i)) T F k) :
   let B:=(k+3)^2+1
   LocalCuts h b T B q (300000*(B+q)^2):=by
 let B:=(k+3)^2+1
 let N:=B+q
 have square:9≤(k+3)^2:=Nat.pow_le_pow_left (by omega:3≤ k+3) 2
 have bigB:10≤ B:=by unfold B; omega
 have big:2≤ N:=by unfold N; omega
 have sq:N≤ N^2:=by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
 change LocalCuts h b T B q (300000*N^2)
 refine ⟨256*N,by omega,by omega,?_⟩
 intro P X disk inF cap sub fit current count
 by_cases small:sides P≤224*N
 · obtain ⟨J,Y,part⟩:=zb8 disk_splitting rect h disk sub fit
     (Finset.card_pos.mp (by omega)) big small
   refine ⟨∅,∅,by simp,by simp,by simp,by simp,by simp,?_⟩
   intro D d _
   have empty:D=∅:=Finset.Subset.antisymm d (Finset.empty_subset _)
   exact ⟨J,Y,empty.symm ▸ part⟩
 · obtain ⟨p,r,G,U,bal,dis,all,few,new,pass,draw⟩:=zaW h b T disk inF
     (by omega) sub fit tree
   refine ⟨G,U,dis,all,(by unfold B; omega),new,pass,?_⟩
   intro D d amount
   exact zaX disk_splitting h disk fit bal (draw D d) big (by omega) cap
     (by change 5*B+5*D.card+8+1≤7*N; unfold N; omega)
private lemma zdg {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n}
   {F:Region} {Q:Fin n→ Box ℝ} (r:ℕ) (hr:0< r) (h:ShellFamily R V F Q)
   (w:Fin n→ℚ) (pos:∀ i∈V,0< w i)
   (trees:∀ b:Fin n→ Bool,∃ T⊆ V,
     (1 - 1/(64*(r:ℚ)))*(∑ i∈V,w i)≤∑ i∈T,w i ∧
     isolates (fun i=>central (Q i) (h.size i) (b i)) T F (RX.FastLift.budget r)) :
   ∃ t k b T E,t≤2048*(Nat.log 2 r+1) ∧
     Prepared h w (1 / (64*(r:ℚ))) (RX.FastLift.budget r) t k b T E:=by
 obtain ⟨t,ht,le,tail⟩:=zie r hr
 obtain ⟨k,hk⟩:=zcA w
 have dy:=fun i hi=>hk i (pos i hi)
 let eps:=1 / (64*(r:ℚ))
 have tail':8*(t:ℝ)^2* Real.exp (-(t:ℝ)/8)≤(eps:ℝ):=by
   unfold eps
   push_cast
   exact tail
 obtain ⟨b,small⟩:=zbz V Q w k dy t (by omega) eps tail'
 obtain ⟨T,sub,kept,tree⟩:=trees b
 let A:=exceptional Q V t k b
 have incl:A⊆ V:=zc3 _ _ _ _ _
 refine ⟨t,k,b,T,(V \ T)∪A,le,dy,ht,sub,tree,kept,rfl,
   Finset.union_subset Finset.sdiff_subset incl,?_⟩
 have overlap:0≤∑ i∈(V \ T)∩A,w i :=
   Finset.sum_nonneg fun i hi=>(pos i (incl (Finset.mem_inter.mp hi).2)).le
 have u:(∑ i∈(V \ T)∪A,w i)+(∑ i∈(V \ T)∩A,w i) =
     (∑ i∈V \ T,w i)+∑ i∈A,w i:=Finset.sum_union_inter
 have parts:=Finset.sum_sdiff sub (f:=w)
 change (∑ i∈A,w i)≤1 / (64*(r:ℚ))*∑ i∈V,w i at small
 linarith only [u,overlap,small,kept,parts]
lemma zgv {n:ℕ} {R:Fin n→ Box ℕ} {V:Family n}
   {F:Region} {Q:Fin n→ Box ℝ} (r:ℕ) (hr:0< r) (h:ShellFamily R V F Q)
   (w:Fin n→ℚ) (pos:∀ i∈V,0< w i) (fr:IsFrame R F)
   (segments:∀ (ι:Type) (B:Box ℝ),proper B →
     SegmentBound ι B (1 / (64*(r:ℚ))) (RX.FastLift.budget r)) :
   ∃ t k b T E,t≤2048*(Nat.log 2 r+1) ∧
     Prepared h w (1 / (64*(r:ℚ))) (RX.FastLift.budget r) t k b T E:=by
 have trees (b:Fin n→ Bool):∃ T⊆ V,
     (1 - 1/(64*(r:ℚ)))*(∑ i∈V,w i)≤∑ i∈T,w i ∧
     isolates (fun i=>central (Q i) (h.size i) (b i)) T F (RX.FastLift.budget r):=by
   obtain ⟨⟨B,properB,rfl⟩,_⟩:=fr
   exact zh6 properB (zdA h b) w (fun i hi=>(pos i hi).le)
     (segments _ B properB)
 exact zdg r hr h w pos trees
lemma zdc (disk_splitting:RX.DiskFaces.DiskSplitting) (r:ℕ) (positive:0< r)
   (segments:∀ (ι:Type) (B:Box ℝ),proper B →
     SegmentBound ι B (1 / (64*(r:ℚ))) (RX.FastLift.budget r)) :
   GridDissectionBound (1 / (r:ℚ)) (RX.FastLift.width r):=by
 intro n R properR w nn F fr S ind
 let V:=S.filter fun i=>0< w i
 have sub:V⊆ S:=Finset.filter_subset _ _
 have pos:∀ i∈V,0< w i:=fun _ hi=>(Finset.mem_filter.mp hi).2
 have same:(∑ i∈V,w i)=∑ i∈S,w i:=by
   apply Finset.sum_subset sub
   intro i hi miss
   exact le_antisymm (le_of_not_gt (fun lt=>miss (Finset.mem_filter.mpr ⟨hi,lt⟩))) (nn i)
 have independent:(graph R).IsIndepSet V :=
   fun i hi j hj ne=>ind (sub hi) (sub hj) ne
 have shells:∃ Q,ShellFamily R V F Q:=by
   obtain ⟨⟨B,size,rfl⟩,inside⟩:=fr
   exact zeT size properR inside independent
 obtain ⟨Q,h⟩:=shells
 obtain ⟨t,k,b,T,E,small,p⟩:=zgv r positive h w pos fr segments
 let P:=RX.FastLift.budget r
 let B:=(P+3)^2+1
 have localStep:=zde disk_splitting properR h b T P (100*B*t*r) p.tree
 obtain ⟨Z,within,tree,paid⟩:=zcs properR fr p nn positive localStep
 refine ⟨Z,within.trans sub,?_,zh9 tree (zdd r positive t small)⟩
 have total:=zag w V E r positive p.loss p.sub
 change (1 - 1 / (r:ℚ))*(∑ i∈S,w i)≤∑ i∈Z,w i
 rw [←same]
 linarith only [paid,total]
end RP

open RX.Ranking RX.Definitions RX.Regions RX.Spines RX.SegmentTrees RX.DiskFaces
open RX.Dissection RP RWt.WeightedIndependentSet
open OMA.R_e_misr_ptas_R1_H1_R1
open scoped Classical

theorem OMA.solution : OMA.R_e_misr_ptas_R1_H1_R1.H3 := by
  intro q hq p d
  have disk_splitting : DiskSplitting := by
    intro P K a b m disk hp hq ne cut inside
    obtain ⟨n,_,x,ax,simple,l,r,rfl⟩ := cut
    have h := (cutDomains.choose_spec P).mp (d P)
    obtain ⟨⟨k,f,w,u⟩,curve⟩ := disk
    obtain ⟨J,j,s,c,r,faces,b1,b2,b3,b4⟩ := h
      ⟨⟨k,fun i => (f i).x.lo,fun i => (f i).x.hi,
      fun i => (f i).y.lo,fun i => (f i).y.hi,w,u⟩,curve⟩
      a hp b hq ne n x ax simple l r inside
    refine ⟨J,j,s,c,r,?_,b1,b2,b3,b4⟩
    intro C hC
    obtain ⟨⟨m,t,u,v,w,good,covered⟩,path⟩ := faces C hC
    exact ⟨⟨m,fun i => ⟨⟨t i,u i⟩,⟨v i,w i⟩⟩,good,covered⟩,path⟩
  have seg : ∀ (ι : Type) (B : Box ℝ), proper B →
      SegmentBound ι B (1 / (64*(q:ℚ))) (RX.FastLift.budget q) := by
    intro ι B properB S V h
    have sv := (segmentScales.choose_spec q).mp p
    obtain ⟨T,sub,w,E,f,inj,hit,tree⟩ := sv ι B.x.lo B.x.hi B.y.lo B.y.hi properB.1 properB.2
      (fun i => (S i).vertical) (fun i => (S i).lo) (fun i => (S i).hi) (fun i => (S i).level)
      (fun i => (S i).length_pos) V h.inside h.separate h.distinctY h.distinctX
    refine ⟨T,sub,w,E,f,?_,inj,hit⟩
    apply tree (RegionTree (RX.FastLift.budget q))
    · rintro P ⟨k,a,b,c,d,ok,cov⟩ lim
      exact .leaf P ⟨k,fun i => ⟨⟨a i,b i⟩,⟨c i,d i⟩⟩,ok,cov⟩ lim
    · rintro P I G ⟨k,a,b,c,d,ok,cov⟩ ne eq dis lim body
      exact .split P I G ⟨k,fun i => ⟨⟨a i,b i⟩,⟨c i,d i⟩⟩,ok,cov⟩ ne eq dis lim body
  let W := RX.FastLift.width q
  have big : 2 ≤ W :=
    (show 2 ≤ RX.FastLift.gap q from (by decide : 2 ≤ 300000).trans
      (zdb q hq).2).trans (Nat.le_pow (by decide : 0 < 130))
  refine ⟨W,big,?_⟩
  intro n x y F B h frameB J ind
  let R : Fin n → Box ℕ := fun i => ⟨⟨(x i).1,(x i).2⟩,⟨(y i).1,(y i).2⟩⟩
  have good : ∀ i, proper (R i) := h
  have fr : IsFrame R F := by
    refine ⟨⟨⟨⟨-1,2*n⟩,⟨-1,2*n⟩⟩,?_,rfl⟩,frameB⟩
    constructor <;> change (-1:ℝ) < 2*n <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
  have ok : (graph R).IsIndepSet J := by
    intro i hi j hj ne adj
    exact adj.2 ((zbF _ _ (good i) (good j)).mp (ind hi hj ne))
  obtain ⟨S,_,quality,tree⟩ := zdc disk_splitting q hq seg R good (fun _ => 1)
      (fun _ => zero_le_one) _ fr J ok
  refine ⟨S,?_,?_⟩
  · simp only [weight,Finset.sum_const,nsmul_eq_mul,mul_one] at quality
    have pos : (0:ℚ) < q := by exact_mod_cast hq
    have z := mul_le_mul_of_nonneg_left quality pos.le
    rw [← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ pos.ne'] at z
    exact_mod_cast (show (((q-1:ℕ):ℚ)*J.card ≤ (q:ℚ)*S.card) from by
      rw [Nat.cast_sub hq,Nat.cast_one];exact z)
  intro A tag c reg D leaf split
  have goodDisk (P) (e : IsDisk P) : reg P := by
    obtain ⟨⟨k,Z,sz,u⟩,γ⟩ := e
    exact ⟨⟨k,fun i => ((Z i).x.lo,(Z i).y.lo),fun i => ((Z i).x.hi,(Z i).y.hi),
      sz,by rw [u];congr 1;funext i;ext p; simp only [Set.mem_Icc,Set.mem_prod,boxSet,Prod.le_def];tauto⟩,γ⟩
  suffices aux : ∀ (P : Region) (T : Family n), Isolates R W P T → D P T from aux F S tree
  intro P T iso
  induction iso with
  | leaf P T disk cap small within =>
    exact leaf P T (goodDisk _ disk) cap small (fun i hi => (zeZ R).mp (within hi))
  | split P L T disk nz sub cover apart cap _ ih =>
    exact split P L T (goodDisk _ disk) nz sub cover apart cap ih

