import OMAReductions.R_oeis_a363381_R2_H2_R1_H2_R1

/-!
# A central quarter-turn pair displacement restriction

For two disjoint translates of a pattern and its quarter-turn, centered at
opposite offsets and centrally invariant as a union inside an odd square,
a nonzero signed difference of the half-turn and quarter-turn images forces
each absolute offset coordinate to be less than one fourth the board width.
This removes the large-offset portion of the physical quarter-turn pair
search. The remaining exact swapping problem is strengthened by that bound.
-/
namespace OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a363381 Finset

/-- Independent physical result, valid without primality or a whole-board
tiling: the large-offset range forces coincidence of the signed images. -/
def H1 : Prop :=
  ∀ (S : Finset Cell) (u : Cell) (h : ℕ), u ≠ 0 →
    (((2*h+1 : ℕ) : ℤ) ≤ 4*|u.1| ∨ ((2*h+1 : ℕ) : ℤ) ≤ 4*|u.2|) →
    let Q : Cell → Cell := fun z => (-z.2,z.1)
    let L := S.image (fun z => z+u)
    let R := (S.image Q).image (fun z => z-u)
    Disjoint L R →
    (∀ z∈L∪R, -z∈L∪R) →
    (∀ z∈L, |z.1|≤(h:ℤ) ∧ |z.2|≤(h:ℤ)) →
    (∀ z∈R, |z.1|≤(h:ℤ) ∧ |z.2|≤(h:ℤ)) →
    S.image (fun z => -z) = S.image Q

/-- All source-center translations giving asymmetrical physical quarter-turn
pairs now have a strict offset bound. The original source and tiling
constraints of the exact remaining swapping problem are unchanged. -/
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
        4*|u.1| < (p : ℤ) ∧ 4*|u.2| < (p : ℤ)) → False

theorem main : H1 → H2 → OMA.R_oeis_a363381_R2_H2_R1_H2_R1.H2 := by
  intro hi hr p hp hp2 P Pat r2 nonbar m v F D C Swap Remain
  apply hr p hp hp2 P Pat r2 nonbar m v F D C Swap Remain
  intro c u h ph nu
  dsimp only
  intro pd hc F G ne
  by_contra ng
  apply ne
  apply hi (P.image (fun z => z-c)) u h nu _ pd hc F G
  rw [ph] at ng
  by_cases L : (((2*h+1 : ℕ) : ℤ) ≤ 4*|u.1|)
  · exact Or.inl L
  · right
    exact le_of_not_gt (fun R => ng ⟨lt_of_not_ge L, R⟩)

end OMA.R_oeis_a363381_R2_H2_R1_H2_R1_H2_R1
