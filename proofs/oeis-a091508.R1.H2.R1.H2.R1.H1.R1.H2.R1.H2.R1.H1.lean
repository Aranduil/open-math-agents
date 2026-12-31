import OMAReductions.R_oeis_a091508_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# A091508: the first miss of a 135-update bound in two residue classes

Credit: @yi908478-oss. Source: https://oeis.org/A091508 (Benoit Cloitre).
Sam Chapman reports numerical evidence for eventual hits much farther out.
The unrestricted bound through 11943 is in #371781. Here we restrict to the
two classes of the present step, prove the bound through 23978 and check that
23979 is the first failure of this bound in these classes.

Each of twelve blocks pairs the seeds 6q+3 and 6q+5. The kernel evaluates a
Boolean search. Its equivalence to a hit in the closed time interval is
proved for an arbitrary starting time. We index the initial value by zero,
following the statement by @JeremyDevs.
-/

open OMA.S_oeis_a091508

private def nextValue (j x : Nat) : Nat :=
  let g := Nat.gcd (j+2) x
  if g = 1 then x + (j+2) else x / g

private def visit : Nat → Nat → Nat → Bool
  | 0, _, x => x == 1
  | k + 1, j, x => x == 1 || visit k (j+1) (nextValue j x)

private def chunk (c : Nat) : Bool :=
  (List.range 333).all fun r =>
    let q := 333*c+r
    visit 135 0 (6*q+3) && visit 135 0 (6*q+5)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section0 : chunk 0 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section1 : chunk 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section2 : chunk 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section3 : chunk 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section4 : chunk 4 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section5 : chunk 5 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section6 : chunk 6 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section7 : chunk 7 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section8 : chunk 8 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section9 : chunk 9 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section10 : chunk 10 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section11 : chunk 11 = true := by decide +kernel

private theorem covers (c : Nat) (hc : c < 12) : chunk c = true := by
  match c with
  | 0 => exact section0
  | 1 => exact section1
  | 2 => exact section2
  | 3 => exact section3
  | 4 => exact section4
  | 5 => exact section5
  | 6 => exact section6
  | 7 => exact section7
  | 8 => exact section8
  | 9 => exact section9
  | 10 => exact section10
  | 11 => exact section11
  | x+12 => omega

private theorem reaches (n j k : Nat) :
    visit k j (b n j) = true ↔ ∃ i, j ≤ i ∧ i ≤ j + k ∧ b n i = 1 := by
  induction k generalizing j with
  | zero =>
    rw [visit, beq_iff_eq]
    constructor
    · exact fun h => ⟨j, Nat.le_refl _, Nat.le_refl _, h⟩
    · rintro ⟨i,hi,hu,h⟩
      have : i = j := by omega
      exact this ▸ h
  | succ k ih =>
    have step : nextValue j (b n j) = b n (j + 1) := by
      rw [b]
      rfl
    rw [visit, Bool.or_eq_true, beq_iff_eq, step, ih]
    constructor
    · rintro (h | ⟨i, h₁, h₂, hi⟩)
      · exact ⟨j, Nat.le_refl _, by omega, h⟩
      · exact ⟨i, by omega, by omega, hi⟩
    · rintro ⟨i, h₁, h₂, hi⟩
      by_cases h : i = j
      · exact Or.inl (h ▸ hi)
      · exact Or.inr ⟨i, by omega, by omega, hi⟩

private theorem upTo (m : Nat) (hm : m < 23979) (hr : m % 6 = 3 ∨ m % 6 = 5) :
    ∃ i, i ≤ 135 ∧ b m i = 1 := by
  have h := covers (m/6/333) (by omega)
  unfold chunk at h
  have ht := List.all_eq_true.mp h (m/6%333) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hv : visit 135 0 m = true := by
    have hh := Bool.and_eq_true_iff.mp ht
    rcases hr with hr | hr
    · rw [show m = 6*(333*(m/6/333)+m/6%333)+3 by omega]
      exact hh.1
    · rw [show m = 6*(333*(m/6/333)+m/6%333)+5 by omega]
      exact hh.2
  have hit : visit 135 0 (b m 0) = true := by simpa only [b] using hv
  obtain ⟨i, _, upper, endval⟩ := (reaches m 0 135).mp hit
  exact ⟨i,upper,endval⟩

private theorem sharp : ¬∃ i, i ≤ 135 ∧ b 23979 i = 1 := by
  have miss : visit 135 0 23979 = false := by decide +kernel
  rintro ⟨i,hi,h⟩
  have hh := (reaches 23979 0 135).mpr ⟨i, Nat.zero_le _, hi, h⟩
  rw [b, miss] at hh
  contradiction

theorem OMA.solution : OMA.R_oeis_a091508_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m _ hu hr
  obtain ⟨i, _, hi⟩ := upTo m (by omega) hr
  exact ⟨i, hi⟩
