import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R2_H3_R1_H2_R1_H2_R1

/-!
# A253187. Opposite residues for the ternary form on 600 < d ≤ 1200

Credit: @yi908478-oss. Source: https://oeis.org/A253187.
See @julianibarz for the squarefree reduction, @MBimrose for the residue
refinement, @walterreade for the split and #406953 for the preceding interval.

The equal-residue premise and squarefreeness are unnecessary here. Of all
25 numbers congruent to 7 modulo 24 in this interval, exactly 871 is missed.
The other 24 have primitive triples with a ≤ 17, b ≤ 19 and c ≤ 13.
Each of these bounds separately is forced, even for unrestricted triples
with the required residues, by 679, 799 and 895 respectively.
-/

namespace OMA.OppositeSix

private def form (a b c : ℕ) : ℕ := 2 * a^2 + 2 * b^2 + 3 * c^2

private def rows : List (ℕ × ℕ × ℕ) :=
  [(11, 1, 11), (5, 13, 9), (5, 7, 13), (17, 7, 1), (11, 7, 11),
   (11, 13, 7), (5, 13, 11), (5, 19, 1), (5, 19, 3), (11, 13, 9),
   (11, 7, 13), (0, 0, 0), (5, 13, 13), (17, 7, 9), (11, 13, 11),
   (11, 19, 1), (17, 13, 5), (5, 19, 9), (17, 7, 11), (17, 13, 7),
   (11, 13, 13), (11, 19, 7), (5, 19, 11), (17, 13, 9), (17, 7, 13)]

private def good (d a b c : ℕ) : Prop :=
  a % 6 = 5 ∧ b % 6 = 1 ∧ form a b c = d ∧
  a ≤ 17 ∧ b ≤ 19 ∧ c ≤ 13 ∧ Nat.gcd (Nat.gcd a b) c = 1

private instance (d a b c : ℕ) : Decidable (good d a b c) := by
  unfold good
  infer_instance

private theorem check : ∀ i : Fin 25,
    let r := rows.getD i.val (0, 0, 0)
    let d := 607 + 24 * i.val
    d ≠ 871 → good d r.1 r.2.1 r.2.2 := by
  decide +kernel

private theorem represent (d : ℕ) (lo : 600 < d) (hi : d ≤ 1200)
    (hm : d % 24 = 7) (ok : d ≠ 871) : ∃ a b c, good d a b c := by
  let i : Fin 25 := ⟨d / 24 - 25, by omega⟩
  have e : 607 + 24 * i.val = d := by dsimp [i]; omega
  have h := check i
  dsimp only at h
  rw [e] at h
  exact ⟨_, _, _, h ok⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem forced_rows : ∀ i j : Fin 4, ∀ k : Fin 21,
    let a := 6*i.val + 5
    let b := 6*j.val + 1
    let c := k.val
    let d := form a b c
    d ≠ 871 ∧ (d = 679 → a = 17) ∧ (d = 799 → b = 19) ∧ (d = 895 → c = 13) := by
  decide +kernel

private theorem forced (a b c : ℕ) (ha : a % 6 = 5) (hb : b % 6 = 1)
    (le : form a b c ≤ 1200) :
    form a b c ≠ 871 ∧ (form a b c = 679 → a = 17) ∧
    (form a b c = 799 → b = 19) ∧ (form a b c = 895 → c = 13) := by
  unfold form at le
  have ax : a < 25 := by
    by_contra! h
    have hx : 25 ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left h 2
    omega
  have bx : b < 25 := by
    by_contra! h
    have hx : 25 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h 2
    omega
  have cx : c < 21 := by
    by_contra! h
    have hx : 21 ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left h 2
    omega
  have ea : 6*(a / 6) + 5 = a := by omega
  have eb : 6*(b / 6) + 1 = b := by omega
  have h := forced_rows ⟨a/6, by omega⟩ ⟨b/6, by omega⟩ ⟨c, cx⟩
  dsimp only at h
  rw [ea, eb] at h
  exact h

private theorem classification (d : ℕ) (lo : 600 < d) (hi : d ≤ 1200)
    (hm : d % 24 = 7) :
    (∃ a b c, good d a b c) ↔ d ≠ 871 := by
  constructor
  · rintro ⟨a, b, c, ha, hb, eq, _⟩
    subst d
    exact (forced a b c ha hb hi).1
  · exact represent d lo hi hm

private theorem segment : OMA.R_OeisA253187_conjecture_1_R2_H1_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro d lo hi _ hm keep _
  have ok : d ≠ 871 := by
    rintro rfl
    exact keep (by decide)
  obtain ⟨a, b, c, ha, hb, h, _⟩ := (classification d lo hi hm).mpr ok
  exact ⟨a, b, c, ha, hb, h⟩

end OMA.OppositeSix

theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R2_H1_R2_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.OppositeSix.segment
