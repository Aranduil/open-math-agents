import OMAReductions.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.Field.ZMod

/-! Odd projection moments and a whole-profile Laurent-root obstruction.
Necessary conditions for actual tilings. -/
namespace OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a363381 Finset

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ P : Finset Cell, P.card = p →
    ∀ (m : Fin p → Motion) (v : Fin p → Cell),
      (∀ i, copy P (m i) (v i) ⊆ board p) →
      (∀ i j, i ≠ j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅) →
      (∀ z, z ∈ board p → ∃ i, z ∈ copy P (m i) (v i)) →
      (∀ (c u : Cell) (h : ℕ), p = 2*h+1 → 3 < p →
    let S := P.image (fun z => z-c)
    let Q : Cell → Cell := fun z => (-z.2,z.1)
    let L := S.image (fun z => z+u)
    let R := (S.image Q).image (fun z => z-u)
    let proj : ZMod p → ZMod p → Cell→ZMod p := fun a b z => a*(z.1:ZMod p)+b*(z.2:ZMod p)
    let mass : (Cell→ZMod p) → ZMod p → ℕ := fun F r => (S.filter (fun z => F z = r)).card
    Disjoint L R →
    (∀ z ∈ L∪R, -z ∈ L∪R) →
    (∀ z∈L,|z.1|≤(h:ℤ) ∧ |z.2|≤(h:ℤ)) →
    (∀ z∈R,|z.1|≤(h:ℤ) ∧ |z.2|≤(h:ℤ)) →
    (∃ i j, (m i).swap = false ∧ (m j).swap = true) →
    (∃ i j, ((m i).negx.xor (m i).negy) = false ∧ ((m j).negx.xor (m j).negy) = true) →
    (∀ a b:ZMod p, ∀ k:ℕ,k=1∨k=3∨k=5→(∑z∈S,(proj a b z)^k)=0) ∧
    (0≤u.2→u.2<u.1→3< (((range p).filter (fun r:ℕ => mass (proj 1 0) r ≠ mass (proj 1 0) (-(r:ZMod p)))).image (fun r:ℕ => (r:ZMod p)^2)).card) ∧
    (∀(K:Type) [Field K], (p:K)≠0→∀ζ:K,ζ≠0→ζ^p≠1→∃q n:Bool,
      (∑z∈S,ζ^(if n then -(if q then z.2 else z.1) else (if q then z.2 else z.1)))≠0))



def H2 : Prop :=
  ∀ p:ℕ,p.Prime→2<p → ∀ P:Finset Cell,IsPattern p P → (∀ (G:Type) [Group G] [Fintype G] [DecidableEq G] (s:G → Motion),s 1 = ⟨false,false,false⟩ → (∀ h g,s (h*g) = ⟨(s h).swap.xor (s g).swap,(s h).negx.xor (if (s h).swap then (s g).negy else (s g).negx),(s h).negy.xor (if (s h).swap then (s g).negx else (s g).negy)⟩) → ∀ (m:Fin p → G) (v:Fin p → Cell),let T (i:Fin p):=copy P (s (m i)) (v i);(∀ i,T i⊆board p) → (∀ i j,i ≠ j → T i∩T j = ∅) → (∀ z,z∈board p → ∃ i,z∈T i) → (p:ℤ)^2∣Matrix.det (fun h j:G=> ((univ.filter (fun i:Fin p=> h*m i = j)).card:ℤ))) → ¬((∃ y:ℤ,P = (range p).image (fun x:ℕ=> ((x:ℤ),y)))∨(∃ x:ℤ,P = (range p).image (fun y:ℕ=> (x,(y:ℤ))))) → ∀ (m:Fin p → Motion) (v:Fin p → Cell),let T (i:Fin p):=copy P (m i) (v i);(∀ i,T i⊆board p) → (∀ i j,i ≠ j → T i∩T j = ∅) → (∀ z,z∈board p → ∃ i,z∈T i) → (∃ i,(m i).swap = true) → (p%4 ≠ 3∨∃ i j,((m i).swap.xor (m i).negx).xor (m i).negy ≠ ((m j).swap.xor (m j).negx).xor (m j).negy) → (∀ (c u:Cell) (h:ℕ),p = 2*h+1 → u ≠ 0 → let S:=P.image (fun z=> z-c);let Q:Cell→Cell:=fun z=> (-z.2,z.1);let L:=S.image (fun z=> z+u);let R:=(S.image Q).image (fun z=> z-u);Disjoint L R → (∀ z∈L∪R,-z∈L∪R) → (∀ z∈L,|z.1| ≤ (h:ℤ)∧|z.2| ≤ (h:ℤ)) → (∀ z∈R,|z.1| ≤ (h:ℤ)∧|z.2| ≤ (h:ℤ)) → S.image (fun z=> -z) ≠ S.image Q → ((4*|u.1| < (p:ℤ)∧4*|u.2| < (p:ℤ))∧(|u.1|+2*|u.2| ≤ (h:ℤ)∧|u.2|+2*|u.1| ≤ (h:ℤ))∧((h:ℤ) < 3*max |u.1| |u.2| → p%4 = 1∧(0:Cell)∈S))∧(3 < p → (∃ i j,(m i).swap = false∧(m j).swap = true) → (∃ i j,(m i).negx.xor (m i).negy = false∧(m j).negx.xor (m j).negy = true) → (let f (a b:ZMod p) (z:Cell):=a*(z.1:ZMod p)+b*(z.2:ZMod p);let w (F:Cell→ZMod p) (r:ZMod p):=(S.filter (fun z=> F z = r)).card;(∀a b:ZMod p,∀k:ℕ,k=1∨k=3∨k=5→(∑z∈S,(f a b z)^k)=0)∧(0≤u.2→u.2<u.1→3< (((range p).filter (fun r:ℕ=>w (f 1 0) r≠w (f 1 0) (-(r:ZMod p)))).image (fun r:ℕ=>(r:ZMod p)^2)).card)∧(∀(K:Type)[Field K],(p:K)≠0→∀ζ:K,ζ≠0→ζ^p≠1→∃q n:Bool,(∑z∈S,ζ^(if n then -(if q then z.2 else z.1) else (if q then z.2 else z.1)))≠0)))) → False

theorem main : H1 → H2 → OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hi hr p hp hp2 P Pat r2 nonbar m v F D C Swap Remain OldGate
  apply hr p hp hp2 P Pat r2 nonbar m v F D C Swap Remain
  intro c u h ph nu
  dsimp only
  intro pd hc BF BG ne
  exact ⟨OldGate c u h ph nu pd hc BF BG ne, fun p3 mixs mixn=>hi p hp P Pat.1 m v F D C c u h ph p3 pd hc BF BG mixs mixn⟩
end OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
