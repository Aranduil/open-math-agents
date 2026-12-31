import OMAReductions.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Interior resolving sets on saturated forks

Here h = k + 1. The set A contains the tall directions and p counts
the marked tips of one direction. The first alternative in covered
distinguishes each equal-depth pair by a distant bin modulo two.
The second concerns three tall directions with both a single marked
tip and multiple marked tips among them.

H1 covers these alternatives and every height through seven.
H2 asks for the other cases at height eight and above.
-/
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1_H2_R1
open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ),
  let d := G.dist
  let h := k+1
  let side := fun (A : Finset V) a b => A.filter fun x => d a x+1=d b x
  let row := fun (R : Finset V) x => R.val.map (d x)
  let ed := fun (A : Finset V) a (W : Finset V) =>
    ∀ x∈A,∀ y∈A,d a x=d a y→ row W x=row W y→ x=y
  let tall := fun b => b∈S∧G.Adj c b∧∃ z∈side S b c,d c z=h
  let sat := fun (R : Finset V) => ∀ z∈S,d c z=h→∀ p,G.Adj p z→ d c p=k→
    ∃ v∈R,G.Adj p v∧d c v=h
  let g := fun (A : Finset V) a => a∈A∧∀ x∈A,∀ y,d a y+d y x=d a x→ y∈A
  let ht := fun (A : Finset V) a i => (∀ x∈A,d a x≤ i)∧∃ x∈A,d a x= i
  G.IsTree→2≤k→ g S c→
  (∀ A : Finset V,A.card<S.card→∀ a i,g A a→ ht A a (i+1)→
    (∃ R⊆A,ed A a R)→
    (∃ R⊆A,a ∉ R∧ed A a R∧(∃ x∈R,d a x= i+1)∧
      R.card+(i+1)≤A.card∧(i+1+1<A.card→R.card+(i+1)<A.card))∧
    ((∃ b∈A,G.Adj a b∧ht (side A a b) a (i+1)∧ht (side A b a) b i)→
      ∃ R⊆A,a ∉ R∧ed A a R∧R.card+2*(i+1)≤A.card+1))→
  (∀ x∈S,d c x≤h)→(∃ a b t,a≠b∧a≠t∧b≠t∧tall a∧tall b∧tall t)→
  (∀ R⊆S,ed S c R→ sat R)→
  (∀ b,tall b→∀ U⊆side S b c,ed (side S b c) b U→
    (∃ w∈U,k≤d c w)∧
    ∀ W⊆side S c b,ed (side S c b) c W→
    (¬sat (W∪U)∨W.card+U.card+2*h≤S.card+1)→
    ∃ a∈S,G.Adj c a∧a≠b∧
      ∀ i : ℕ,(∀ w∈side W a c∪U,d c w%2= i%2→ d c w≤ i)→
        (row (side W a c) c).count i=(row U c).count i)→
  ∀ W⊆S,ed S c W→
  (¬ ∃ x∈S,∃ y∈S,d c x=k∧d c y=k∧d x y=2*k∧
    ∀ w∈W,d c w=h→ d x w=k+h∧d y w=k+h)→
  let w := fun v => if v∈W then (1 : ZMod 2) else 0
  let A := S.filter fun b => G.Adj c b ∧ ∃ z∈S,d b z+1=h ∧ d c z=h
  let p := fun b => ((side W b c).filter fun x => d c x=h).card
  let covered := (∀ x∈S,∀ y∈S,d c x=d c y → x≠y →
    ∃ n,d x y<2*n ∧ (∑ v∈S,((if d v x=n then w v else 0)-(if d v y=n then w v else 0)))≠0) ∨
    (A.card=3 ∧ (∃ a∈A,1<p a) ∧ ∃ b∈A,p b=1)
  (k≤6 ∨ covered) →
  ∃ U⊆S,c ∉ U∧(∀ x∈S,d c x=h→(x∈U↔x∈W))∧
    (∀ x∈S,∀ y∈S,d c x≤k→ d c x=d c y→ row U x=row U y→ x=y)∧
    U.card+2*h≤S.card+1

def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ),
  let d := G.dist
  let h := k+1
  let side := fun (A : Finset V) a b => A.filter fun x => d a x+1=d b x
  let row := fun (R : Finset V) x => R.val.map (d x)
  let ed := fun (A : Finset V) a (W : Finset V) =>
    ∀ x∈A,∀ y∈A,d a x=d a y→ row W x=row W y→ x=y
  let tall := fun b => b∈S∧G.Adj c b∧∃ z∈side S b c,d c z=h
  let sat := fun (R : Finset V) => ∀ z∈S,d c z=h→∀ p,G.Adj p z→ d c p=k→
    ∃ v∈R,G.Adj p v∧d c v=h
  let g := fun (A : Finset V) a => a∈A∧∀ x∈A,∀ y,d a y+d y x=d a x→ y∈A
  let ht := fun (A : Finset V) a i => (∀ x∈A,d a x≤ i)∧∃ x∈A,d a x= i
  G.IsTree→2≤k→ g S c→
  (∀ A : Finset V,A.card<S.card→∀ a i,g A a→ ht A a (i+1)→
    (∃ R⊆A,ed A a R)→
    (∃ R⊆A,a ∉ R∧ed A a R∧(∃ x∈R,d a x= i+1)∧
      R.card+(i+1)≤A.card∧(i+1+1<A.card→R.card+(i+1)<A.card))∧
    ((∃ b∈A,G.Adj a b∧ht (side A a b) a (i+1)∧ht (side A b a) b i)→
      ∃ R⊆A,a ∉ R∧ed A a R∧R.card+2*(i+1)≤A.card+1))→
  (∀ x∈S,d c x≤h)→(∃ a b t,a≠b∧a≠t∧b≠t∧tall a∧tall b∧tall t)→
  (∀ R⊆S,ed S c R→ sat R)→
  (∀ b,tall b→∀ U⊆side S b c,ed (side S b c) b U→
    (∃ w∈U,k≤d c w)∧
    ∀ W⊆side S c b,ed (side S c b) c W→
    (¬sat (W∪U)∨W.card+U.card+2*h≤S.card+1)→
    ∃ a∈S,G.Adj c a∧a≠b∧
      ∀ i : ℕ,(∀ w∈side W a c∪U,d c w%2= i%2→ d c w≤ i)→
        (row (side W a c) c).count i=(row U c).count i)→
  ∀ W⊆S,ed S c W→
  (¬ ∃ x∈S,∃ y∈S,d c x=k∧d c y=k∧d x y=2*k∧
    ∀ w∈W,d c w=h→ d x w=k+h∧d y w=k+h)→
  let w := fun v => if v∈W then (1 : ZMod 2) else 0
  let A := S.filter fun b => G.Adj c b ∧ ∃ z∈S,d b z+1=h ∧ d c z=h
  let p := fun b => ((side W b c).filter fun x => d c x=h).card
  let covered := (∀ x∈S,∀ y∈S,d c x=d c y → x≠y →
    ∃ n,d x y<2*n ∧ (∑ v∈S,((if d v x=n then w v else 0)-(if d v y=n then w v else 0)))≠0) ∨
    (A.card=3 ∧ (∃ a∈A,1<p a) ∧ ∃ b∈A,p b=1)
  (7≤k ∧ ¬covered) →
  ∃ U⊆S,c ∉ U∧(∀ x∈S,d c x=h→(x∈U↔x∈W))∧
    (∀ x∈S,∀ y∈S,d c x≤k→ d c x=d c y→ row U x=row U y→ x=y)∧
    U.card+2*h≤S.card+1

theorem main : H1 → H2 → OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro low high V inst G S c k d h side row ed tall sat g ht T hk gs small hi three satAll arm W sw ew sh
  let w := fun v => if v∈W then (1 : ZMod 2) else 0
  let A := S.filter fun b => G.Adj c b ∧ ∃ z∈S,d b z+1=h ∧ d c z=h
  let p := fun b => ((side W b c).filter fun x => d c x=h).card
  let covered := (∀ x∈S,∀ y∈S,d c x=d c y → x≠y →
    ∃ n,d x y<2*n ∧ (∑ v∈S,((if d v x=n then w v else 0)-(if d v y=n then w v else 0)))≠0) ∨
    (A.card=3 ∧ (∃ a∈A,1<p a) ∧ ∃ b∈A,p b=1)
  by_cases q : k ≤ 6 ∨ covered
  · exact low V G S c k T hk gs small hi three satAll arm W sw ew sh q
  exact high V G S c k T hk gs small hi three satAll arm W sw ew sh
    ⟨by have n : ¬k ≤ 6 := fun j => q (.inl j); omega,fun u => q (.inr u)⟩

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1_H2_R1
