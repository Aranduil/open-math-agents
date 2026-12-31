import OMAReductions.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1

/-!
# Stronger displacement and medium-range orbit restriction

Physical centrally invariant quarter-turn pairs of an odd-sized pattern
have a stronger mixed-coordinate displacement bound. In the medium
range they force the integral center into the pattern and the pattern
size to be 1 modulo 4. These facts are independent of a global tiling,
and apply in all orientations, including axial displacements.
The remaining branch retains the original determinant and tiling assumptions.
-/
namespace OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a363381 Finset

def H1 : Prop :=
  ∀ (S : Finset Cell) (u : Cell) (h : ℕ), u ≠ 0 → Odd S.card →
    let Q : Cell → Cell := fun z => (-z.2,z.1)
    let L := S.image (fun z => z+u)
    let R := (S.image Q).image (fun z => z-u)
    Disjoint L R →
    (∀ z∈L∪R, -z∈L∪R) →
    (∀ z∈L, |z.1|≤(h:ℤ) ∧ |z.2|≤(h:ℤ)) →
    (∀ z∈R, |z.1|≤(h:ℤ) ∧ |z.2|≤(h:ℤ)) →
    S.image (fun z => -z) ≠ S.image Q →
    (|u.1|+2*|u.2|≤(h:ℤ) ∧ |u.2|+2*|u.1|≤(h:ℤ)) ∧
    ((h:ℤ)<3*max |u.1| |u.2| → S.card%4=1 ∧ (0:Cell)∈S)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ P : Finset Cell, IsPattern p P →
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (s : G → Motion),
    s 1 = ⟨false, false, false⟩ →
    (∀ h g, s (h * g) =
      ⟨(s h).swap.xor (s g).swap,
       (s h).negx.xor (if (s h).swap then (s g).negy else (s g).negx),
       (s h).negy.xor (if (s h).swap then (s g).negx else (s g).negy)⟩) →
    ∀ (m : Fin p → G) (v : Fin p → Cell),
    (∀ i, copy P (s (m i)) (v i) ⊆ board p) →
    (∀ i j, i ≠ j → copy P (s (m i)) (v i) ∩ copy P (s (m j)) (v j) = ∅) →
    (∀ z, z ∈ board p → ∃ i, z ∈ copy P (s (m i)) (v i)) →
    (p : ℤ) ^ 2 ∣ Matrix.det (fun h j : G =>
      ((univ.filter (fun i : Fin p => h * m i = j)).card : ℤ))) →
    ¬((∃ y : ℤ, P = (range p).image (fun x : ℕ => ((x : ℤ), y))) ∨
       (∃ x : ℤ, P = (range p).image (fun y : ℕ => (x, (y : ℤ))))) →
    ∀ (m : Fin p → Motion) (v : Fin p → Cell),
      (∀ i, copy P (m i) (v i) ⊆ board p) →
      (∀ i j, i ≠ j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅) →
      (∀ z, z ∈ board p → ∃ i, z ∈ copy P (m i) (v i)) →
      (∃ i, (m i).swap = true) →
      (p % 4 ≠ 3 ∨ ∃ i j, ((m i).swap.xor (m i).negx).xor (m i).negy ≠ ((m j).swap.xor (m j).negx).xor (m j).negy)  →
      (∀ (c u : Cell) (h : ℕ), p = 2*h+1 → u ≠ 0 →
        let S := P.image (fun z => z-c)
        let Q : Cell → Cell := fun z => (-z.2,z.1)
        let L := S.image (fun z => z+u)
        let R := (S.image Q).image (fun z => z-u)
        Disjoint L R →
        (∀ z∈L∪R, -z∈L∪R) →
        (∀ z∈L, |z.1|≤(h:ℤ) ∧ |z.2|≤(h:ℤ)) →
        (∀ z∈R, |z.1|≤(h:ℤ) ∧ |z.2|≤(h:ℤ)) →
        S.image (fun z => -z) ≠ S.image Q →
        (4*|u.1| < (p : ℤ) ∧ 4*|u.2| < (p : ℤ)) ∧
        (|u.1|+2*|u.2|≤(h:ℤ) ∧ |u.2|+2*|u.1|≤(h:ℤ)) ∧
        ((h:ℤ)<3*max |u.1| |u.2| → p%4=1 ∧ (0:Cell)∈S)) → False


theorem main : H1 → H2 → OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro hi hr p hp hp2 P Pat r2 nonbar m v F D C Swap Remain OldGate
  apply hr p hp hp2 P Pat r2 nonbar m v F D C Swap Remain
  intro c u h ph nu
  dsimp only
  intro pd hc F G ne
  let S:=P.image (fun z=>z-c)
  have Sc:S.card=p:=by
    unfold S
    rw [card_image_of_injective _ (fun x y E=>sub_left_inj.mp E),Pat.1]
  have O:Odd p:=by
    rw [ph]
    exact ⟨h,by omega⟩
  have B:=hi S u h nu (Sc.symm ▸ O) pd hc F G ne
  exact ⟨OldGate c u h ph nu pd hc F G ne,B.1,fun H=>⟨Sc ▸ (B.2 H).1,(B.2 H).2⟩⟩

end OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1_H2_R1
