import OMAStatements.S_oeis_a219853_c2
import Mathlib.Tactic

namespace OMA.P_oeis_a219853_c2

open OMA.S_oeis_a219853_c2

private def s0 : States := {162, 165, 167, 170, 173, 178}
private def s1 : States := {0, 19, 21, 37, 39, 41, 72, 75, 77, 91, 93, 95, 144, 147, 149}
private def s2 : States := {97}
private def s3 : States := {80, 99, 101, 152, 155}
private def s4 : States := {160}
private def s5 : States := {0, 1, 19, 21, 37, 39, 41}
private def s6 : States := {55, 57, 59}
private def s7 : States := {61}
private def s8 : States := {72, 73, 75, 77, 91, 93, 95}
private def s9 : States := {79, 97}
private def s10 : States := {80, 81, 99, 101}
private def s11 : States := {144, 147, 149}
private def s12 : States := {152, 155}
private def s13 : States := {1, 19, 21, 37, 39, 41}
private def s14 : States := {55, 57, 59, 61}
private def s15 : States := {0, 19, 21, 37, 39, 41}
private def s16 : States := {72, 75, 77, 91, 93, 95}
private def s17 : States := {80, 99, 101}
private def s18 : States := {1, 19, 21, 37, 39, 41, 55, 57, 59, 61}

private lemma sum_fin9 (f : Fin 9 → ℤ) : (∑ d : Fin 9, f d) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by simp [Fin.sum_univ_succ]; ring

private lemma tails_empty (k : ℕ) : tails k ∅ = 0 := by
  induction k with
  | zero => simp [tails, finalCount]
  | succ k ih => simp [tails, advance, ih]
private def folL (h d : ℕ) : List ℕ :=
  ((List.range 9).filter fun c =>
    decide (c ≤ curPair h ∧ (h % 2 = 1 ∨ top c ≤ bottom c) ∧
      output (prevPair h) (curPair h) c = d)).map fun c =>
        pack (curPair h) c (if h % 2 = 1 ∨ top c < bottom c then 1 else 0)
private lemma following_eq_folL (h : ℕ) (d : Fin 9) : following h d = (folL h d.val).toFinset := by
  ext x; simp [following, folL]
private lemma init_eq : initial = s0 := by
  have hL : ((List.range 9).filter fun c => decide (top c ≤ bottom c)).map (fun c => pack 9 c (if top c < bottom c then 1 else 0)) = [162, 165, 167, 170, 173, 178] := rfl
  have hto : initial = (((List.range 9).filter fun c => decide (top c ≤ bottom c)).map (fun c => pack 9 c (if top c < bottom c then 1 else 0))).toFinset := by
    ext x; simp [initial]
  rw [hto, hL]; rfl


private lemma toFinset_eq_of_all {A B : List ℕ}
    (h1 : A.all (fun x => decide (x ∈ B)) = true)
    (h2 : B.all (fun x => decide (x ∈ A)) = true) :
    A.toFinset = B.toFinset := by
  ext x; simp only [List.mem_toFinset]
  exact ⟨fun hx => of_decide_eq_true (List.all_eq_true.mp h1 x hx),
         fun hx => of_decide_eq_true (List.all_eq_true.mp h2 x hx)⟩

private def advL (L : List ℕ) (d : ℕ) : List ℕ := L.flatMap fun h => folL h d

private lemma advance_toFinset (L : List ℕ) (d : Fin 9) :
    advance L.toFinset d = (advL L d.val).toFinset := by
  ext x; simp [advance, advL, following_eq_folL]

private lemma sdef_s0 : s0 = ([162, 165, 167, 170, 173, 178] : List ℕ).toFinset := by ext x; simp [s0]
private lemma sdef_s1 : s1 = ([0, 19, 21, 37, 39, 41, 72, 75, 77, 91, 93, 95, 144, 147, 149] : List ℕ).toFinset := by ext x; simp [s1]
private lemma sdef_s2 : s2 = ([97] : List ℕ).toFinset := by ext x; simp [s2]
private lemma sdef_s3 : s3 = ([80, 99, 101, 152, 155] : List ℕ).toFinset := by ext x; simp [s3]
private lemma sdef_s4 : s4 = ([160] : List ℕ).toFinset := by ext x; simp [s4]
private lemma sdef_s5 : s5 = ([0, 1, 19, 21, 37, 39, 41] : List ℕ).toFinset := by ext x; simp [s5]
private lemma sdef_s6 : s6 = ([55, 57, 59] : List ℕ).toFinset := by ext x; simp [s6]
private lemma sdef_s7 : s7 = ([61] : List ℕ).toFinset := by ext x; simp [s7]
private lemma sdef_s8 : s8 = ([72, 73, 75, 77, 91, 93, 95] : List ℕ).toFinset := by ext x; simp [s8]
private lemma sdef_s9 : s9 = ([79, 97] : List ℕ).toFinset := by ext x; simp [s9]
private lemma sdef_s10 : s10 = ([80, 81, 99, 101] : List ℕ).toFinset := by ext x; simp [s10]
private lemma sdef_s11 : s11 = ([144, 147, 149] : List ℕ).toFinset := by ext x; simp [s11]
private lemma sdef_s12 : s12 = ([152, 155] : List ℕ).toFinset := by ext x; simp [s12]
private lemma sdef_s13 : s13 = ([1, 19, 21, 37, 39, 41] : List ℕ).toFinset := by ext x; simp [s13]
private lemma sdef_s14 : s14 = ([55, 57, 59, 61] : List ℕ).toFinset := by ext x; simp [s14]
private lemma sdef_s15 : s15 = ([0, 19, 21, 37, 39, 41] : List ℕ).toFinset := by ext x; simp [s15]
private lemma sdef_s16 : s16 = ([72, 75, 77, 91, 93, 95] : List ℕ).toFinset := by ext x; simp [s16]
private lemma sdef_s17 : s17 = ([80, 99, 101] : List ℕ).toFinset := by ext x; simp [s17]
private lemma sdef_s18 : s18 = ([1, 19, 21, 37, 39, 41, 55, 57, 59, 61] : List ℕ).toFinset := by ext x; simp [s18]

private lemma tails_step_0 (k : ℕ) : tails (k + 1) s0 = tails k s1 + tails k s2 + tails k s3 + tails k s4 := by
  rw [tails, sum_fin9]
  have h0 : advance s0 (0 : Fin 9) = s1 := by
    rw [sdef_s0, sdef_s1, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s0 (1 : Fin 9) = ∅ := by
    rw [sdef_s0, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [162, 165, 167, 170, 173, 178] 1 = [] from rfl]; rfl
  have h2 : advance s0 (2 : Fin 9) = ∅ := by
    rw [sdef_s0, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [162, 165, 167, 170, 173, 178] 2 = [] from rfl]; rfl
  have h3 : advance s0 (3 : Fin 9) = s2 := by
    rw [sdef_s0, sdef_s2, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h4 : advance s0 (4 : Fin 9) = s3 := by
    rw [sdef_s0, sdef_s3, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h5 : advance s0 (5 : Fin 9) = ∅ := by
    rw [sdef_s0, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [162, 165, 167, 170, 173, 178] 5 = [] from rfl]; rfl
  have h6 : advance s0 (6 : Fin 9) = ∅ := by
    rw [sdef_s0, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [162, 165, 167, 170, 173, 178] 6 = [] from rfl]; rfl
  have h7 : advance s0 (7 : Fin 9) = ∅ := by
    rw [sdef_s0, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [162, 165, 167, 170, 173, 178] 7 = [] from rfl]; rfl
  have h8 : advance s0 (8 : Fin 9) = s4 := by
    rw [sdef_s0, sdef_s4, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_1 (k : ℕ) : tails (k + 1) s1 = tails k s5 := by
  rw [tails, sum_fin9]
  have h0 : advance s1 (0 : Fin 9) = s5 := by
    rw [sdef_s1, sdef_s5, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s1 (1 : Fin 9) = ∅ := by
    rw [sdef_s1, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [0, 19, 21, 37, 39, 41, 72, 75, 77, 91, 93, 95, 144, 147, 149] 1 = [] from rfl]; rfl
  have h2 : advance s1 (2 : Fin 9) = ∅ := by
    rw [sdef_s1, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [0, 19, 21, 37, 39, 41, 72, 75, 77, 91, 93, 95, 144, 147, 149] 2 = [] from rfl]; rfl
  have h3 : advance s1 (3 : Fin 9) = ∅ := by
    rw [sdef_s1, advance_toFinset]
    rw [show ((3 : Fin 9) : ℕ) = 3 from rfl, show advL [0, 19, 21, 37, 39, 41, 72, 75, 77, 91, 93, 95, 144, 147, 149] 3 = [] from rfl]; rfl
  have h4 : advance s1 (4 : Fin 9) = ∅ := by
    rw [sdef_s1, advance_toFinset]
    rw [show ((4 : Fin 9) : ℕ) = 4 from rfl, show advL [0, 19, 21, 37, 39, 41, 72, 75, 77, 91, 93, 95, 144, 147, 149] 4 = [] from rfl]; rfl
  have h5 : advance s1 (5 : Fin 9) = ∅ := by
    rw [sdef_s1, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [0, 19, 21, 37, 39, 41, 72, 75, 77, 91, 93, 95, 144, 147, 149] 5 = [] from rfl]; rfl
  have h6 : advance s1 (6 : Fin 9) = ∅ := by
    rw [sdef_s1, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [0, 19, 21, 37, 39, 41, 72, 75, 77, 91, 93, 95, 144, 147, 149] 6 = [] from rfl]; rfl
  have h7 : advance s1 (7 : Fin 9) = ∅ := by
    rw [sdef_s1, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [0, 19, 21, 37, 39, 41, 72, 75, 77, 91, 93, 95, 144, 147, 149] 7 = [] from rfl]; rfl
  have h8 : advance s1 (8 : Fin 9) = ∅ := by
    rw [sdef_s1, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [0, 19, 21, 37, 39, 41, 72, 75, 77, 91, 93, 95, 144, 147, 149] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_2 (k : ℕ) : tails (k + 1) s2 = tails k s6 + tails k s7 := by
  rw [tails, sum_fin9]
  have h0 : advance s2 (0 : Fin 9) = s6 := by
    rw [sdef_s2, sdef_s6, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s2 (1 : Fin 9) = ∅ := by
    rw [sdef_s2, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [97] 1 = [] from rfl]; rfl
  have h2 : advance s2 (2 : Fin 9) = ∅ := by
    rw [sdef_s2, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [97] 2 = [] from rfl]; rfl
  have h3 : advance s2 (3 : Fin 9) = s7 := by
    rw [sdef_s2, sdef_s7, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h4 : advance s2 (4 : Fin 9) = ∅ := by
    rw [sdef_s2, advance_toFinset]
    rw [show ((4 : Fin 9) : ℕ) = 4 from rfl, show advL [97] 4 = [] from rfl]; rfl
  have h5 : advance s2 (5 : Fin 9) = ∅ := by
    rw [sdef_s2, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [97] 5 = [] from rfl]; rfl
  have h6 : advance s2 (6 : Fin 9) = ∅ := by
    rw [sdef_s2, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [97] 6 = [] from rfl]; rfl
  have h7 : advance s2 (7 : Fin 9) = ∅ := by
    rw [sdef_s2, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [97] 7 = [] from rfl]; rfl
  have h8 : advance s2 (8 : Fin 9) = ∅ := by
    rw [sdef_s2, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [97] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_3 (k : ℕ) : tails (k + 1) s3 = tails k s8 + tails k s9 + tails k s10 := by
  rw [tails, sum_fin9]
  have h0 : advance s3 (0 : Fin 9) = s8 := by
    rw [sdef_s3, sdef_s8, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s3 (1 : Fin 9) = ∅ := by
    rw [sdef_s3, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [80, 99, 101, 152, 155] 1 = [] from rfl]; rfl
  have h2 : advance s3 (2 : Fin 9) = ∅ := by
    rw [sdef_s3, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [80, 99, 101, 152, 155] 2 = [] from rfl]; rfl
  have h3 : advance s3 (3 : Fin 9) = s9 := by
    rw [sdef_s3, sdef_s9, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h4 : advance s3 (4 : Fin 9) = s10 := by
    rw [sdef_s3, sdef_s10, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h5 : advance s3 (5 : Fin 9) = ∅ := by
    rw [sdef_s3, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [80, 99, 101, 152, 155] 5 = [] from rfl]; rfl
  have h6 : advance s3 (6 : Fin 9) = ∅ := by
    rw [sdef_s3, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [80, 99, 101, 152, 155] 6 = [] from rfl]; rfl
  have h7 : advance s3 (7 : Fin 9) = ∅ := by
    rw [sdef_s3, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [80, 99, 101, 152, 155] 7 = [] from rfl]; rfl
  have h8 : advance s3 (8 : Fin 9) = ∅ := by
    rw [sdef_s3, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [80, 99, 101, 152, 155] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_4 (k : ℕ) : tails (k + 1) s4 = tails k s11 + tails k s12 + tails k s4 := by
  rw [tails, sum_fin9]
  have h0 : advance s4 (0 : Fin 9) = s11 := by
    rw [sdef_s4, sdef_s11, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s4 (1 : Fin 9) = ∅ := by
    rw [sdef_s4, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [160] 1 = [] from rfl]; rfl
  have h2 : advance s4 (2 : Fin 9) = ∅ := by
    rw [sdef_s4, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [160] 2 = [] from rfl]; rfl
  have h3 : advance s4 (3 : Fin 9) = ∅ := by
    rw [sdef_s4, advance_toFinset]
    rw [show ((3 : Fin 9) : ℕ) = 3 from rfl, show advL [160] 3 = [] from rfl]; rfl
  have h4 : advance s4 (4 : Fin 9) = s12 := by
    rw [sdef_s4, sdef_s12, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h5 : advance s4 (5 : Fin 9) = ∅ := by
    rw [sdef_s4, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [160] 5 = [] from rfl]; rfl
  have h6 : advance s4 (6 : Fin 9) = ∅ := by
    rw [sdef_s4, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [160] 6 = [] from rfl]; rfl
  have h7 : advance s4 (7 : Fin 9) = ∅ := by
    rw [sdef_s4, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [160] 7 = [] from rfl]; rfl
  have h8 : advance s4 (8 : Fin 9) = s4 := by
    rw [sdef_s4, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_5 (k : ℕ) : tails (k + 1) s5 = tails k s5 := by
  rw [tails, sum_fin9]
  have h0 : advance s5 (0 : Fin 9) = s5 := by
    rw [sdef_s5, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s5 (1 : Fin 9) = ∅ := by
    rw [sdef_s5, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [0, 1, 19, 21, 37, 39, 41] 1 = [] from rfl]; rfl
  have h2 : advance s5 (2 : Fin 9) = ∅ := by
    rw [sdef_s5, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [0, 1, 19, 21, 37, 39, 41] 2 = [] from rfl]; rfl
  have h3 : advance s5 (3 : Fin 9) = ∅ := by
    rw [sdef_s5, advance_toFinset]
    rw [show ((3 : Fin 9) : ℕ) = 3 from rfl, show advL [0, 1, 19, 21, 37, 39, 41] 3 = [] from rfl]; rfl
  have h4 : advance s5 (4 : Fin 9) = ∅ := by
    rw [sdef_s5, advance_toFinset]
    rw [show ((4 : Fin 9) : ℕ) = 4 from rfl, show advL [0, 1, 19, 21, 37, 39, 41] 4 = [] from rfl]; rfl
  have h5 : advance s5 (5 : Fin 9) = ∅ := by
    rw [sdef_s5, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [0, 1, 19, 21, 37, 39, 41] 5 = [] from rfl]; rfl
  have h6 : advance s5 (6 : Fin 9) = ∅ := by
    rw [sdef_s5, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [0, 1, 19, 21, 37, 39, 41] 6 = [] from rfl]; rfl
  have h7 : advance s5 (7 : Fin 9) = ∅ := by
    rw [sdef_s5, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [0, 1, 19, 21, 37, 39, 41] 7 = [] from rfl]; rfl
  have h8 : advance s5 (8 : Fin 9) = ∅ := by
    rw [sdef_s5, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [0, 1, 19, 21, 37, 39, 41] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_6 (k : ℕ) : tails (k + 1) s6 = tails k s13 := by
  rw [tails, sum_fin9]
  have h0 : advance s6 (0 : Fin 9) = s13 := by
    rw [sdef_s6, sdef_s13, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s6 (1 : Fin 9) = ∅ := by
    rw [sdef_s6, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [55, 57, 59] 1 = [] from rfl]; rfl
  have h2 : advance s6 (2 : Fin 9) = ∅ := by
    rw [sdef_s6, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [55, 57, 59] 2 = [] from rfl]; rfl
  have h3 : advance s6 (3 : Fin 9) = ∅ := by
    rw [sdef_s6, advance_toFinset]
    rw [show ((3 : Fin 9) : ℕ) = 3 from rfl, show advL [55, 57, 59] 3 = [] from rfl]; rfl
  have h4 : advance s6 (4 : Fin 9) = ∅ := by
    rw [sdef_s6, advance_toFinset]
    rw [show ((4 : Fin 9) : ℕ) = 4 from rfl, show advL [55, 57, 59] 4 = [] from rfl]; rfl
  have h5 : advance s6 (5 : Fin 9) = ∅ := by
    rw [sdef_s6, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [55, 57, 59] 5 = [] from rfl]; rfl
  have h6 : advance s6 (6 : Fin 9) = ∅ := by
    rw [sdef_s6, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [55, 57, 59] 6 = [] from rfl]; rfl
  have h7 : advance s6 (7 : Fin 9) = ∅ := by
    rw [sdef_s6, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [55, 57, 59] 7 = [] from rfl]; rfl
  have h8 : advance s6 (8 : Fin 9) = ∅ := by
    rw [sdef_s6, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [55, 57, 59] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_7 (k : ℕ) : tails (k + 1) s7 = tails k s14 := by
  rw [tails, sum_fin9]
  have h0 : advance s7 (0 : Fin 9) = s14 := by
    rw [sdef_s7, sdef_s14, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s7 (1 : Fin 9) = ∅ := by
    rw [sdef_s7, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [61] 1 = [] from rfl]; rfl
  have h2 : advance s7 (2 : Fin 9) = ∅ := by
    rw [sdef_s7, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [61] 2 = [] from rfl]; rfl
  have h3 : advance s7 (3 : Fin 9) = ∅ := by
    rw [sdef_s7, advance_toFinset]
    rw [show ((3 : Fin 9) : ℕ) = 3 from rfl, show advL [61] 3 = [] from rfl]; rfl
  have h4 : advance s7 (4 : Fin 9) = ∅ := by
    rw [sdef_s7, advance_toFinset]
    rw [show ((4 : Fin 9) : ℕ) = 4 from rfl, show advL [61] 4 = [] from rfl]; rfl
  have h5 : advance s7 (5 : Fin 9) = ∅ := by
    rw [sdef_s7, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [61] 5 = [] from rfl]; rfl
  have h6 : advance s7 (6 : Fin 9) = ∅ := by
    rw [sdef_s7, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [61] 6 = [] from rfl]; rfl
  have h7 : advance s7 (7 : Fin 9) = ∅ := by
    rw [sdef_s7, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [61] 7 = [] from rfl]; rfl
  have h8 : advance s7 (8 : Fin 9) = ∅ := by
    rw [sdef_s7, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [61] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_8 (k : ℕ) : tails (k + 1) s8 = tails k s5 := by
  rw [tails, sum_fin9]
  have h0 : advance s8 (0 : Fin 9) = s5 := by
    rw [sdef_s8, sdef_s5, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s8 (1 : Fin 9) = ∅ := by
    rw [sdef_s8, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [72, 73, 75, 77, 91, 93, 95] 1 = [] from rfl]; rfl
  have h2 : advance s8 (2 : Fin 9) = ∅ := by
    rw [sdef_s8, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [72, 73, 75, 77, 91, 93, 95] 2 = [] from rfl]; rfl
  have h3 : advance s8 (3 : Fin 9) = ∅ := by
    rw [sdef_s8, advance_toFinset]
    rw [show ((3 : Fin 9) : ℕ) = 3 from rfl, show advL [72, 73, 75, 77, 91, 93, 95] 3 = [] from rfl]; rfl
  have h4 : advance s8 (4 : Fin 9) = ∅ := by
    rw [sdef_s8, advance_toFinset]
    rw [show ((4 : Fin 9) : ℕ) = 4 from rfl, show advL [72, 73, 75, 77, 91, 93, 95] 4 = [] from rfl]; rfl
  have h5 : advance s8 (5 : Fin 9) = ∅ := by
    rw [sdef_s8, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [72, 73, 75, 77, 91, 93, 95] 5 = [] from rfl]; rfl
  have h6 : advance s8 (6 : Fin 9) = ∅ := by
    rw [sdef_s8, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [72, 73, 75, 77, 91, 93, 95] 6 = [] from rfl]; rfl
  have h7 : advance s8 (7 : Fin 9) = ∅ := by
    rw [sdef_s8, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [72, 73, 75, 77, 91, 93, 95] 7 = [] from rfl]; rfl
  have h8 : advance s8 (8 : Fin 9) = ∅ := by
    rw [sdef_s8, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [72, 73, 75, 77, 91, 93, 95] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_9 (k : ℕ) : tails (k + 1) s9 = tails k s6 + tails k s7 := by
  rw [tails, sum_fin9]
  have h0 : advance s9 (0 : Fin 9) = s6 := by
    rw [sdef_s9, sdef_s6, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s9 (1 : Fin 9) = ∅ := by
    rw [sdef_s9, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [79, 97] 1 = [] from rfl]; rfl
  have h2 : advance s9 (2 : Fin 9) = ∅ := by
    rw [sdef_s9, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [79, 97] 2 = [] from rfl]; rfl
  have h3 : advance s9 (3 : Fin 9) = s7 := by
    rw [sdef_s9, sdef_s7, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h4 : advance s9 (4 : Fin 9) = ∅ := by
    rw [sdef_s9, advance_toFinset]
    rw [show ((4 : Fin 9) : ℕ) = 4 from rfl, show advL [79, 97] 4 = [] from rfl]; rfl
  have h5 : advance s9 (5 : Fin 9) = ∅ := by
    rw [sdef_s9, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [79, 97] 5 = [] from rfl]; rfl
  have h6 : advance s9 (6 : Fin 9) = ∅ := by
    rw [sdef_s9, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [79, 97] 6 = [] from rfl]; rfl
  have h7 : advance s9 (7 : Fin 9) = ∅ := by
    rw [sdef_s9, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [79, 97] 7 = [] from rfl]; rfl
  have h8 : advance s9 (8 : Fin 9) = ∅ := by
    rw [sdef_s9, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [79, 97] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_10 (k : ℕ) : tails (k + 1) s10 = tails k s8 + tails k s9 + tails k s10 := by
  rw [tails, sum_fin9]
  have h0 : advance s10 (0 : Fin 9) = s8 := by
    rw [sdef_s10, sdef_s8, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s10 (1 : Fin 9) = ∅ := by
    rw [sdef_s10, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [80, 81, 99, 101] 1 = [] from rfl]; rfl
  have h2 : advance s10 (2 : Fin 9) = ∅ := by
    rw [sdef_s10, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [80, 81, 99, 101] 2 = [] from rfl]; rfl
  have h3 : advance s10 (3 : Fin 9) = s9 := by
    rw [sdef_s10, sdef_s9, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h4 : advance s10 (4 : Fin 9) = s10 := by
    rw [sdef_s10, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h5 : advance s10 (5 : Fin 9) = ∅ := by
    rw [sdef_s10, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [80, 81, 99, 101] 5 = [] from rfl]; rfl
  have h6 : advance s10 (6 : Fin 9) = ∅ := by
    rw [sdef_s10, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [80, 81, 99, 101] 6 = [] from rfl]; rfl
  have h7 : advance s10 (7 : Fin 9) = ∅ := by
    rw [sdef_s10, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [80, 81, 99, 101] 7 = [] from rfl]; rfl
  have h8 : advance s10 (8 : Fin 9) = ∅ := by
    rw [sdef_s10, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [80, 81, 99, 101] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_11 (k : ℕ) : tails (k + 1) s11 = tails k s15 := by
  rw [tails, sum_fin9]
  have h0 : advance s11 (0 : Fin 9) = s15 := by
    rw [sdef_s11, sdef_s15, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s11 (1 : Fin 9) = ∅ := by
    rw [sdef_s11, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [144, 147, 149] 1 = [] from rfl]; rfl
  have h2 : advance s11 (2 : Fin 9) = ∅ := by
    rw [sdef_s11, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [144, 147, 149] 2 = [] from rfl]; rfl
  have h3 : advance s11 (3 : Fin 9) = ∅ := by
    rw [sdef_s11, advance_toFinset]
    rw [show ((3 : Fin 9) : ℕ) = 3 from rfl, show advL [144, 147, 149] 3 = [] from rfl]; rfl
  have h4 : advance s11 (4 : Fin 9) = ∅ := by
    rw [sdef_s11, advance_toFinset]
    rw [show ((4 : Fin 9) : ℕ) = 4 from rfl, show advL [144, 147, 149] 4 = [] from rfl]; rfl
  have h5 : advance s11 (5 : Fin 9) = ∅ := by
    rw [sdef_s11, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [144, 147, 149] 5 = [] from rfl]; rfl
  have h6 : advance s11 (6 : Fin 9) = ∅ := by
    rw [sdef_s11, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [144, 147, 149] 6 = [] from rfl]; rfl
  have h7 : advance s11 (7 : Fin 9) = ∅ := by
    rw [sdef_s11, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [144, 147, 149] 7 = [] from rfl]; rfl
  have h8 : advance s11 (8 : Fin 9) = ∅ := by
    rw [sdef_s11, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [144, 147, 149] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_12 (k : ℕ) : tails (k + 1) s12 = tails k s16 + tails k s2 + tails k s17 := by
  rw [tails, sum_fin9]
  have h0 : advance s12 (0 : Fin 9) = s16 := by
    rw [sdef_s12, sdef_s16, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s12 (1 : Fin 9) = ∅ := by
    rw [sdef_s12, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [152, 155] 1 = [] from rfl]; rfl
  have h2 : advance s12 (2 : Fin 9) = ∅ := by
    rw [sdef_s12, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [152, 155] 2 = [] from rfl]; rfl
  have h3 : advance s12 (3 : Fin 9) = s2 := by
    rw [sdef_s12, sdef_s2, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h4 : advance s12 (4 : Fin 9) = s17 := by
    rw [sdef_s12, sdef_s17, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h5 : advance s12 (5 : Fin 9) = ∅ := by
    rw [sdef_s12, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [152, 155] 5 = [] from rfl]; rfl
  have h6 : advance s12 (6 : Fin 9) = ∅ := by
    rw [sdef_s12, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [152, 155] 6 = [] from rfl]; rfl
  have h7 : advance s12 (7 : Fin 9) = ∅ := by
    rw [sdef_s12, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [152, 155] 7 = [] from rfl]; rfl
  have h8 : advance s12 (8 : Fin 9) = ∅ := by
    rw [sdef_s12, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [152, 155] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_13 (k : ℕ) : tails (k + 1) s13 = tails k s13 := by
  rw [tails, sum_fin9]
  have h0 : advance s13 (0 : Fin 9) = s13 := by
    rw [sdef_s13, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s13 (1 : Fin 9) = ∅ := by
    rw [sdef_s13, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [1, 19, 21, 37, 39, 41] 1 = [] from rfl]; rfl
  have h2 : advance s13 (2 : Fin 9) = ∅ := by
    rw [sdef_s13, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [1, 19, 21, 37, 39, 41] 2 = [] from rfl]; rfl
  have h3 : advance s13 (3 : Fin 9) = ∅ := by
    rw [sdef_s13, advance_toFinset]
    rw [show ((3 : Fin 9) : ℕ) = 3 from rfl, show advL [1, 19, 21, 37, 39, 41] 3 = [] from rfl]; rfl
  have h4 : advance s13 (4 : Fin 9) = ∅ := by
    rw [sdef_s13, advance_toFinset]
    rw [show ((4 : Fin 9) : ℕ) = 4 from rfl, show advL [1, 19, 21, 37, 39, 41] 4 = [] from rfl]; rfl
  have h5 : advance s13 (5 : Fin 9) = ∅ := by
    rw [sdef_s13, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [1, 19, 21, 37, 39, 41] 5 = [] from rfl]; rfl
  have h6 : advance s13 (6 : Fin 9) = ∅ := by
    rw [sdef_s13, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [1, 19, 21, 37, 39, 41] 6 = [] from rfl]; rfl
  have h7 : advance s13 (7 : Fin 9) = ∅ := by
    rw [sdef_s13, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [1, 19, 21, 37, 39, 41] 7 = [] from rfl]; rfl
  have h8 : advance s13 (8 : Fin 9) = ∅ := by
    rw [sdef_s13, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [1, 19, 21, 37, 39, 41] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_14 (k : ℕ) : tails (k + 1) s14 = tails k s18 := by
  rw [tails, sum_fin9]
  have h0 : advance s14 (0 : Fin 9) = s18 := by
    rw [sdef_s14, sdef_s18, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s14 (1 : Fin 9) = ∅ := by
    rw [sdef_s14, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [55, 57, 59, 61] 1 = [] from rfl]; rfl
  have h2 : advance s14 (2 : Fin 9) = ∅ := by
    rw [sdef_s14, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [55, 57, 59, 61] 2 = [] from rfl]; rfl
  have h3 : advance s14 (3 : Fin 9) = ∅ := by
    rw [sdef_s14, advance_toFinset]
    rw [show ((3 : Fin 9) : ℕ) = 3 from rfl, show advL [55, 57, 59, 61] 3 = [] from rfl]; rfl
  have h4 : advance s14 (4 : Fin 9) = ∅ := by
    rw [sdef_s14, advance_toFinset]
    rw [show ((4 : Fin 9) : ℕ) = 4 from rfl, show advL [55, 57, 59, 61] 4 = [] from rfl]; rfl
  have h5 : advance s14 (5 : Fin 9) = ∅ := by
    rw [sdef_s14, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [55, 57, 59, 61] 5 = [] from rfl]; rfl
  have h6 : advance s14 (6 : Fin 9) = ∅ := by
    rw [sdef_s14, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [55, 57, 59, 61] 6 = [] from rfl]; rfl
  have h7 : advance s14 (7 : Fin 9) = ∅ := by
    rw [sdef_s14, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [55, 57, 59, 61] 7 = [] from rfl]; rfl
  have h8 : advance s14 (8 : Fin 9) = ∅ := by
    rw [sdef_s14, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [55, 57, 59, 61] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_15 (k : ℕ) : tails (k + 1) s15 = tails k s5 := by
  rw [tails, sum_fin9]
  have h0 : advance s15 (0 : Fin 9) = s5 := by
    rw [sdef_s15, sdef_s5, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s15 (1 : Fin 9) = ∅ := by
    rw [sdef_s15, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [0, 19, 21, 37, 39, 41] 1 = [] from rfl]; rfl
  have h2 : advance s15 (2 : Fin 9) = ∅ := by
    rw [sdef_s15, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [0, 19, 21, 37, 39, 41] 2 = [] from rfl]; rfl
  have h3 : advance s15 (3 : Fin 9) = ∅ := by
    rw [sdef_s15, advance_toFinset]
    rw [show ((3 : Fin 9) : ℕ) = 3 from rfl, show advL [0, 19, 21, 37, 39, 41] 3 = [] from rfl]; rfl
  have h4 : advance s15 (4 : Fin 9) = ∅ := by
    rw [sdef_s15, advance_toFinset]
    rw [show ((4 : Fin 9) : ℕ) = 4 from rfl, show advL [0, 19, 21, 37, 39, 41] 4 = [] from rfl]; rfl
  have h5 : advance s15 (5 : Fin 9) = ∅ := by
    rw [sdef_s15, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [0, 19, 21, 37, 39, 41] 5 = [] from rfl]; rfl
  have h6 : advance s15 (6 : Fin 9) = ∅ := by
    rw [sdef_s15, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [0, 19, 21, 37, 39, 41] 6 = [] from rfl]; rfl
  have h7 : advance s15 (7 : Fin 9) = ∅ := by
    rw [sdef_s15, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [0, 19, 21, 37, 39, 41] 7 = [] from rfl]; rfl
  have h8 : advance s15 (8 : Fin 9) = ∅ := by
    rw [sdef_s15, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [0, 19, 21, 37, 39, 41] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_16 (k : ℕ) : tails (k + 1) s16 = tails k s5 := by
  rw [tails, sum_fin9]
  have h0 : advance s16 (0 : Fin 9) = s5 := by
    rw [sdef_s16, sdef_s5, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s16 (1 : Fin 9) = ∅ := by
    rw [sdef_s16, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [72, 75, 77, 91, 93, 95] 1 = [] from rfl]; rfl
  have h2 : advance s16 (2 : Fin 9) = ∅ := by
    rw [sdef_s16, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [72, 75, 77, 91, 93, 95] 2 = [] from rfl]; rfl
  have h3 : advance s16 (3 : Fin 9) = ∅ := by
    rw [sdef_s16, advance_toFinset]
    rw [show ((3 : Fin 9) : ℕ) = 3 from rfl, show advL [72, 75, 77, 91, 93, 95] 3 = [] from rfl]; rfl
  have h4 : advance s16 (4 : Fin 9) = ∅ := by
    rw [sdef_s16, advance_toFinset]
    rw [show ((4 : Fin 9) : ℕ) = 4 from rfl, show advL [72, 75, 77, 91, 93, 95] 4 = [] from rfl]; rfl
  have h5 : advance s16 (5 : Fin 9) = ∅ := by
    rw [sdef_s16, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [72, 75, 77, 91, 93, 95] 5 = [] from rfl]; rfl
  have h6 : advance s16 (6 : Fin 9) = ∅ := by
    rw [sdef_s16, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [72, 75, 77, 91, 93, 95] 6 = [] from rfl]; rfl
  have h7 : advance s16 (7 : Fin 9) = ∅ := by
    rw [sdef_s16, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [72, 75, 77, 91, 93, 95] 7 = [] from rfl]; rfl
  have h8 : advance s16 (8 : Fin 9) = ∅ := by
    rw [sdef_s16, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [72, 75, 77, 91, 93, 95] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_17 (k : ℕ) : tails (k + 1) s17 = tails k s8 + tails k s9 + tails k s10 := by
  rw [tails, sum_fin9]
  have h0 : advance s17 (0 : Fin 9) = s8 := by
    rw [sdef_s17, sdef_s8, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s17 (1 : Fin 9) = ∅ := by
    rw [sdef_s17, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [80, 99, 101] 1 = [] from rfl]; rfl
  have h2 : advance s17 (2 : Fin 9) = ∅ := by
    rw [sdef_s17, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [80, 99, 101] 2 = [] from rfl]; rfl
  have h3 : advance s17 (3 : Fin 9) = s9 := by
    rw [sdef_s17, sdef_s9, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h4 : advance s17 (4 : Fin 9) = s10 := by
    rw [sdef_s17, sdef_s10, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h5 : advance s17 (5 : Fin 9) = ∅ := by
    rw [sdef_s17, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [80, 99, 101] 5 = [] from rfl]; rfl
  have h6 : advance s17 (6 : Fin 9) = ∅ := by
    rw [sdef_s17, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [80, 99, 101] 6 = [] from rfl]; rfl
  have h7 : advance s17 (7 : Fin 9) = ∅ := by
    rw [sdef_s17, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [80, 99, 101] 7 = [] from rfl]; rfl
  have h8 : advance s17 (8 : Fin 9) = ∅ := by
    rw [sdef_s17, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [80, 99, 101] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_step_18 (k : ℕ) : tails (k + 1) s18 = tails k s18 := by
  rw [tails, sum_fin9]
  have h0 : advance s18 (0 : Fin 9) = s18 := by
    rw [sdef_s18, advance_toFinset]
    exact toFinset_eq_of_all rfl rfl
  have h1 : advance s18 (1 : Fin 9) = ∅ := by
    rw [sdef_s18, advance_toFinset]
    rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, show advL [1, 19, 21, 37, 39, 41, 55, 57, 59, 61] 1 = [] from rfl]; rfl
  have h2 : advance s18 (2 : Fin 9) = ∅ := by
    rw [sdef_s18, advance_toFinset]
    rw [show ((2 : Fin 9) : ℕ) = 2 from rfl, show advL [1, 19, 21, 37, 39, 41, 55, 57, 59, 61] 2 = [] from rfl]; rfl
  have h3 : advance s18 (3 : Fin 9) = ∅ := by
    rw [sdef_s18, advance_toFinset]
    rw [show ((3 : Fin 9) : ℕ) = 3 from rfl, show advL [1, 19, 21, 37, 39, 41, 55, 57, 59, 61] 3 = [] from rfl]; rfl
  have h4 : advance s18 (4 : Fin 9) = ∅ := by
    rw [sdef_s18, advance_toFinset]
    rw [show ((4 : Fin 9) : ℕ) = 4 from rfl, show advL [1, 19, 21, 37, 39, 41, 55, 57, 59, 61] 4 = [] from rfl]; rfl
  have h5 : advance s18 (5 : Fin 9) = ∅ := by
    rw [sdef_s18, advance_toFinset]
    rw [show ((5 : Fin 9) : ℕ) = 5 from rfl, show advL [1, 19, 21, 37, 39, 41, 55, 57, 59, 61] 5 = [] from rfl]; rfl
  have h6 : advance s18 (6 : Fin 9) = ∅ := by
    rw [sdef_s18, advance_toFinset]
    rw [show ((6 : Fin 9) : ℕ) = 6 from rfl, show advL [1, 19, 21, 37, 39, 41, 55, 57, 59, 61] 6 = [] from rfl]; rfl
  have h7 : advance s18 (7 : Fin 9) = ∅ := by
    rw [sdef_s18, advance_toFinset]
    rw [show ((7 : Fin 9) : ℕ) = 7 from rfl, show advL [1, 19, 21, 37, 39, 41, 55, 57, 59, 61] 7 = [] from rfl]; rfl
  have h8 : advance s18 (8 : Fin 9) = ∅ := by
    rw [sdef_s18, advance_toFinset]
    rw [show ((8 : Fin 9) : ℕ) = 8 from rfl, show advL [1, 19, 21, 37, 39, 41, 55, 57, 59, 61] 8 = [] from rfl]; rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, tails_empty]; ring

private lemma tails_0_0 : tails 0 s0 = 6 := by
  have h1 : (s0.image fun h => output (prevPair h) (curPair h) 9) = (([162, 165, 167, 170, 173, 178].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s0]; ext x; simp
  have hmap : (([162, 165, 167, 170, 173, 178].map fun h => output (prevPair h) (curPair h) 9)) = [0, 1, 2, 4, 5, 8] := rfl
  have h2 : ([0, 1, 2, 4, 5, 8] : List ℕ).toFinset = ([0, 1, 2, 4, 5, 8] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([0, 1, 2, 4, 5, 8] : List ℕ).toFinset = {0, 1, 2, 4, 5, 8} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_1 : tails 0 s1 = 3 := by
  have h1 : (s1.image fun h => output (prevPair h) (curPair h) 9) = (([0, 19, 21, 37, 39, 41, 72, 75, 77, 91, 93, 95, 144, 147, 149].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s1]; ext x; simp
  have hmap : (([0, 19, 21, 37, 39, 41, 72, 75, 77, 91, 93, 95, 144, 147, 149].map fun h => output (prevPair h) (curPair h) 9)) = [0, 0, 1, 0, 1, 2, 0, 1, 1, 0, 1, 2, 0, 1, 2] := rfl
  have h2 : ([0, 0, 1, 0, 1, 2, 0, 1, 1, 0, 1, 2, 0, 1, 2] : List ℕ).toFinset = ([0, 1, 2] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([0, 1, 2] : List ℕ).toFinset = {0, 1, 2} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_2 : tails 0 s2 = 1 := by
  have h1 : (s2.image fun h => output (prevPair h) (curPair h) 9) = (([97].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s2]; ext x; simp
  have hmap : (([97].map fun h => output (prevPair h) (curPair h) 9)) = [3] := rfl
  have h2 : ([3] : List ℕ).toFinset = ([3] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([3] : List ℕ).toFinset = {3} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_3 : tails 0 s3 = 2 := by
  have h1 : (s3.image fun h => output (prevPair h) (curPair h) 9) = (([80, 99, 101, 152, 155].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s3]; ext x; simp
  have hmap : (([80, 99, 101, 152, 155].map fun h => output (prevPair h) (curPair h) 9)) = [4, 4, 5, 4, 5] := rfl
  have h2 : ([4, 4, 5, 4, 5] : List ℕ).toFinset = ([4, 5] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([4, 5] : List ℕ).toFinset = {4, 5} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_4 : tails 0 s4 = 1 := by
  have h1 : (s4.image fun h => output (prevPair h) (curPair h) 9) = (([160].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s4]; ext x; simp
  have hmap : (([160].map fun h => output (prevPair h) (curPair h) 9)) = [8] := rfl
  have h2 : ([8] : List ℕ).toFinset = ([8] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([8] : List ℕ).toFinset = {8} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_5 : tails 0 s5 = 3 := by
  have h1 : (s5.image fun h => output (prevPair h) (curPair h) 9) = (([0, 1, 19, 21, 37, 39, 41].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s5]; ext x; simp
  have hmap : (([0, 1, 19, 21, 37, 39, 41].map fun h => output (prevPair h) (curPair h) 9)) = [0, 0, 0, 1, 0, 1, 2] := rfl
  have h2 : ([0, 0, 0, 1, 0, 1, 2] : List ℕ).toFinset = ([0, 1, 2] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([0, 1, 2] : List ℕ).toFinset = {0, 1, 2} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_6 : tails 0 s6 = 1 := by
  have h1 : (s6.image fun h => output (prevPair h) (curPair h) 9) = (([55, 57, 59].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s6]; ext x; simp
  have hmap : (([55, 57, 59].map fun h => output (prevPair h) (curPair h) 9)) = [0, 0, 0] := rfl
  have h2 : ([0, 0, 0] : List ℕ).toFinset = ([0] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([0] : List ℕ).toFinset = {0} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_7 : tails 0 s7 = 1 := by
  have h1 : (s7.image fun h => output (prevPair h) (curPair h) 9) = (([61].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s7]; ext x; simp
  have hmap : (([61].map fun h => output (prevPair h) (curPair h) 9)) = [0] := rfl
  have h2 : ([0] : List ℕ).toFinset = ([0] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([0] : List ℕ).toFinset = {0} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_8 : tails 0 s8 = 3 := by
  have h1 : (s8.image fun h => output (prevPair h) (curPair h) 9) = (([72, 73, 75, 77, 91, 93, 95].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s8]; ext x; simp
  have hmap : (([72, 73, 75, 77, 91, 93, 95].map fun h => output (prevPair h) (curPair h) 9)) = [0, 0, 1, 1, 0, 1, 2] := rfl
  have h2 : ([0, 0, 1, 1, 0, 1, 2] : List ℕ).toFinset = ([0, 1, 2] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([0, 1, 2] : List ℕ).toFinset = {0, 1, 2} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_9 : tails 0 s9 = 1 := by
  have h1 : (s9.image fun h => output (prevPair h) (curPair h) 9) = (([79, 97].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s9]; ext x; simp
  have hmap : (([79, 97].map fun h => output (prevPair h) (curPair h) 9)) = [3, 3] := rfl
  have h2 : ([3, 3] : List ℕ).toFinset = ([3] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([3] : List ℕ).toFinset = {3} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_10 : tails 0 s10 = 2 := by
  have h1 : (s10.image fun h => output (prevPair h) (curPair h) 9) = (([80, 81, 99, 101].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s10]; ext x; simp
  have hmap : (([80, 81, 99, 101].map fun h => output (prevPair h) (curPair h) 9)) = [4, 4, 4, 5] := rfl
  have h2 : ([4, 4, 4, 5] : List ℕ).toFinset = ([4, 5] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([4, 5] : List ℕ).toFinset = {4, 5} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_11 : tails 0 s11 = 3 := by
  have h1 : (s11.image fun h => output (prevPair h) (curPair h) 9) = (([144, 147, 149].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s11]; ext x; simp
  have hmap : (([144, 147, 149].map fun h => output (prevPair h) (curPair h) 9)) = [0, 1, 2] := rfl
  have h2 : ([0, 1, 2] : List ℕ).toFinset = ([0, 1, 2] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([0, 1, 2] : List ℕ).toFinset = {0, 1, 2} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_12 : tails 0 s12 = 2 := by
  have h1 : (s12.image fun h => output (prevPair h) (curPair h) 9) = (([152, 155].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s12]; ext x; simp
  have hmap : (([152, 155].map fun h => output (prevPair h) (curPair h) 9)) = [4, 5] := rfl
  have h2 : ([4, 5] : List ℕ).toFinset = ([4, 5] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([4, 5] : List ℕ).toFinset = {4, 5} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_13 : tails 0 s13 = 3 := by
  have h1 : (s13.image fun h => output (prevPair h) (curPair h) 9) = (([1, 19, 21, 37, 39, 41].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s13]; ext x; simp
  have hmap : (([1, 19, 21, 37, 39, 41].map fun h => output (prevPair h) (curPair h) 9)) = [0, 0, 1, 0, 1, 2] := rfl
  have h2 : ([0, 0, 1, 0, 1, 2] : List ℕ).toFinset = ([0, 1, 2] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([0, 1, 2] : List ℕ).toFinset = {0, 1, 2} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_14 : tails 0 s14 = 1 := by
  have h1 : (s14.image fun h => output (prevPair h) (curPair h) 9) = (([55, 57, 59, 61].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s14]; ext x; simp
  have hmap : (([55, 57, 59, 61].map fun h => output (prevPair h) (curPair h) 9)) = [0, 0, 0, 0] := rfl
  have h2 : ([0, 0, 0, 0] : List ℕ).toFinset = ([0] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([0] : List ℕ).toFinset = {0} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_15 : tails 0 s15 = 3 := by
  have h1 : (s15.image fun h => output (prevPair h) (curPair h) 9) = (([0, 19, 21, 37, 39, 41].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s15]; ext x; simp
  have hmap : (([0, 19, 21, 37, 39, 41].map fun h => output (prevPair h) (curPair h) 9)) = [0, 0, 1, 0, 1, 2] := rfl
  have h2 : ([0, 0, 1, 0, 1, 2] : List ℕ).toFinset = ([0, 1, 2] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([0, 1, 2] : List ℕ).toFinset = {0, 1, 2} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_16 : tails 0 s16 = 3 := by
  have h1 : (s16.image fun h => output (prevPair h) (curPair h) 9) = (([72, 75, 77, 91, 93, 95].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s16]; ext x; simp
  have hmap : (([72, 75, 77, 91, 93, 95].map fun h => output (prevPair h) (curPair h) 9)) = [0, 1, 1, 0, 1, 2] := rfl
  have h2 : ([0, 1, 1, 0, 1, 2] : List ℕ).toFinset = ([0, 1, 2] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([0, 1, 2] : List ℕ).toFinset = {0, 1, 2} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_17 : tails 0 s17 = 2 := by
  have h1 : (s17.image fun h => output (prevPair h) (curPair h) 9) = (([80, 99, 101].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s17]; ext x; simp
  have hmap : (([80, 99, 101].map fun h => output (prevPair h) (curPair h) 9)) = [4, 4, 5] := rfl
  have h2 : ([4, 4, 5] : List ℕ).toFinset = ([4, 5] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([4, 5] : List ℕ).toFinset = {4, 5} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num
private lemma tails_0_18 : tails 0 s18 = 3 := by
  have h1 : (s18.image fun h => output (prevPair h) (curPair h) 9) = (([1, 19, 21, 37, 39, 41, 55, 57, 59, 61].map fun h => output (prevPair h) (curPair h) 9)).toFinset := by
    rw [sdef_s18]; ext x; simp
  have hmap : (([1, 19, 21, 37, 39, 41, 55, 57, 59, 61].map fun h => output (prevPair h) (curPair h) 9)) = [0, 0, 1, 0, 1, 2, 0, 0, 0, 0] := rfl
  have h2 : ([0, 0, 1, 0, 1, 2, 0, 0, 0, 0] : List ℕ).toFinset = ([0, 1, 2] : List ℕ).toFinset := toFinset_eq_of_all rfl rfl
  have h3 : ([0, 1, 2] : List ℕ).toFinset = {0, 1, 2} := by ext x; simp
  dsimp only [tails, finalCount]; rw [h1, hmap, h2, h3]; norm_num

private lemma const3 (k : ℕ) :
    tails k s1 = 3 ∧ tails k s5 = 3 ∧ tails k s8 = 3 ∧ tails k s11 = 3 ∧
    tails k s13 = 3 ∧ tails k s15 = 3 ∧ tails k s16 = 3 ∧ tails k s18 = 3 := by
  induction k with
  | zero => exact ⟨tails_0_1, tails_0_5, tails_0_8, tails_0_11, tails_0_13, tails_0_15, tails_0_16, tails_0_18⟩
  | succ k ih =>
    rw [tails_step_1, tails_step_5, tails_step_8, tails_step_11, tails_step_13, tails_step_15, tails_step_16, tails_step_18]
    exact ⟨ih.2.1, ih.2.1, ih.2.1, ih.2.2.2.2.2.1, ih.2.2.2.2.1, ih.2.1, ih.2.1, ih.2.2.2.2.2.2.2⟩

private lemma const6_14 (k : ℕ) (hk : 1 ≤ k) : tails k s6 = 3 ∧ tails k s14 = 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [tails_step_6, tails_step_14]; exact ⟨(const3 m).2.2.2.2.1, (const3 m).2.2.2.2.2.2.2⟩

private lemma const_s7 (k : ℕ) (hk : 2 ≤ k) : tails k s7 = 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [tails_step_7]; exact (const6_14 m (by omega)).2

private lemma const_s2_s9 (k : ℕ) (hk : 3 ≤ k) : tails k s2 = 6 ∧ tails k s9 = 6 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [tails_step_2, tails_step_9, (const6_14 m (by omega)).1, const_s7 m (by omega)]; norm_num

private lemma lin_group (k : ℕ) (hk : 3 ≤ k) :
    tails k s3 = 9 * (k : ℤ) - 9 ∧ tails k s10 = 9 * (k : ℤ) - 9 ∧
    tails k s12 = 9 * (k : ℤ) - 9 ∧ tails k s17 = 9 * (k : ℤ) - 9 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  clear hk
  induction m with
  | zero =>
    have h_s6_1 : tails 1 s6 = 3 := (const6_14 1 le_rfl).1
    have h_s14_1 : tails 1 s14 = 3 := (const6_14 1 le_rfl).2
    have h_s7_2 : tails 2 s7 = 3 := const_s7 2 le_rfl
    have h_s2_2 : tails 2 s2 = 4 := by rw [tails_step_2, tails_step_6, tails_step_7, (const3 0).2.2.2.2.1, tails_0_14]; norm_num
    have h_s9_2 : tails 2 s9 = 4 := by rw [tails_step_9, tails_step_6, tails_step_7, (const3 0).2.2.2.2.1, tails_0_14]; norm_num
    have h_s10_1 : tails 1 s10 = 6 := by rw [tails_step_10, (const3 0).2.2.1, tails_0_9, tails_0_10]; norm_num
    have h_s10_2 : tails 2 s10 = 11 := by rw [tails_step_10, (const3 1).2.2.1, tails_step_9, tails_0_6, tails_0_7, h_s10_1]; norm_num
    have h_s17_2 : tails 2 s17 = 11 := by rw [tails_step_17, (const3 1).2.2.1, tails_step_9, tails_0_6, tails_0_7, h_s10_1]; norm_num
    have h_s3_3 : tails 3 s3 = 18 := by rw [tails_step_3, (const3 2).2.2.1, h_s9_2, h_s10_2]; norm_num
    have h_s10_3 : tails 3 s10 = 18 := by rw [tails_step_10, (const3 2).2.2.1, h_s9_2, h_s10_2]; norm_num
    have h_s12_3 : tails 3 s12 = 18 := by rw [tails_step_12, (const3 2).2.2.2.2.2.2.1, h_s2_2, h_s17_2]; norm_num
    have h_s17_3 : tails 3 s17 = 18 := by rw [tails_step_17, (const3 2).2.2.1, h_s9_2, h_s10_2]; norm_num
    refine ⟨by simpa using h_s3_3, by simpa using h_s10_3, by simpa using h_s12_3, by simpa using h_s17_3⟩
  | succ m ih =>
    have hstep := tails_step_3 (m + 3)
    have hstep10 := tails_step_10 (m + 3)
    have hstep12 := tails_step_12 (m + 3)
    have hstep17 := tails_step_17 (m + 3)
    rw [show m + 1 + 3 = (m + 3) + 1 by omega, hstep, hstep10, hstep12, hstep17,
        (const3 (m + 3)).2.2.1, (const3 (m + 3)).2.2.2.2.2.2.1,
        (const_s2_s9 (m + 3) (by omega)).1, (const_s2_s9 (m + 3) (by omega)).2,
        ih.2.1, ih.2.2.2]
    push_cast; refine ⟨by ring, by ring, by ring, by ring⟩

private lemma quad_s4 (k : ℕ) (hk : 3 ≤ k) : 2 * tails k s4 = 9 * (k : ℤ) ^ 2 - 21 * k + 40 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  clear hk
  induction m with
  | zero =>
    have h_s10_1 : tails 1 s10 = 6 := by rw [tails_step_10, (const3 0).2.2.1, tails_0_9, tails_0_10]; norm_num
    have h_s17_1 : tails 1 s17 = 6 := by rw [tails_step_17, (const3 0).2.2.1, tails_0_9, tails_0_10]; norm_num
    have h_s12_1 : tails 1 s12 = 6 := by rw [tails_step_12, (const3 0).2.2.2.2.2.2.1, tails_0_2, tails_0_17]; norm_num
    have h_s2_1 : tails 1 s2 = 2 := by rw [tails_step_2, tails_0_6, tails_0_7]; norm_num
    have h_s17_2 : tails 2 s17 = 11 := by rw [tails_step_17, (const3 1).2.2.1, tails_step_9, tails_0_6, tails_0_7, h_s10_1]; norm_num
    have h_s12_2 : tails 2 s12 = 11 := by rw [tails_step_12, (const3 1).2.2.2.2.2.2.1, h_s2_1, h_s17_1]; norm_num
    have h_s4_1 : tails 1 s4 = 6 := by rw [tails_step_4, (const3 0).2.2.2.1, tails_0_12, tails_0_4]; norm_num
    have h_s4_2 : tails 2 s4 = 15 := by rw [tails_step_4, (const3 1).2.2.2.1, h_s12_1, h_s4_1]; norm_num
    have h_s4_3 : tails 3 s4 = 29 := by rw [tails_step_4, (const3 2).2.2.2.1, h_s12_2, h_s4_2]; norm_num
    rw [h_s4_3]; norm_num
  | succ m ih =>
    rw [show m + 1 + 3 = (m + 3) + 1 by omega, tails_step_4 (m + 3), (const3 (m + 3)).2.2.2.1, (lin_group (m + 3) (by omega)).2.2.1]
    push_cast at ih ⊢; linarith

private lemma seq_quad (n : ℕ) (hn : 5 ≤ n) : 2 * OMA.S_oeis_a219853_c2.sequence n = 9 * (n : ℤ) ^ 2 - 39 * n + 82 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  change 2 * tails (k + 1) initial = _; rw [init_eq, tails_step_0]
  rw [(const3 k).1, (const_s2_s9 k (by omega)).1, (lin_group k (by omega)).1]
  have hq := quad_s4 k (by omega); push_cast; linarith
private lemma t_hs2_1 : tails 1 s2 = 2 := by rw [tails_step_2, tails_0_6, tails_0_7]; norm_num
private lemma t_hs9_1 : tails 1 s9 = 2 := by rw [tails_step_9, tails_0_6, tails_0_7]; norm_num
private lemma t_hs2_2 : tails 2 s2 = 4 := by rw [tails_step_2, tails_step_6, tails_step_7, (const3 0).2.2.2.2.1, tails_0_14]; norm_num
private lemma t_hs10_1 : tails 1 s10 = 6 := by rw [tails_step_10, (const3 0).2.2.1, tails_0_9, tails_0_10]; norm_num
private lemma t_hs12_1 : tails 1 s12 = 6 := by rw [tails_step_12, (const3 0).2.2.2.2.2.2.1, tails_0_2, tails_0_17]; norm_num
private lemma t_hs17_1 : tails 1 s17 = 6 := by rw [tails_step_17, (const3 0).2.2.1, tails_0_9, tails_0_10]; norm_num
private lemma t_hs3_1 : tails 1 s3 = 6 := by rw [tails_step_3, (const3 0).2.2.1, tails_0_9, tails_0_10]; norm_num
private lemma t_hs3_2 : tails 2 s3 = 11 := by rw [tails_step_3, (const3 1).2.2.1, t_hs9_1, t_hs10_1]; norm_num
private lemma t_hs4_1 : tails 1 s4 = 6 := by rw [tails_step_4, (const3 0).2.2.2.1, tails_0_12, tails_0_4]; norm_num
private lemma t_hs4_2 : tails 2 s4 = 15 := by rw [tails_step_4, (const3 1).2.2.2.1, t_hs12_1, t_hs4_1]; norm_num
private lemma seq_base : OMA.S_oeis_a219853_c2.sequence 0 = 0 ∧ OMA.S_oeis_a219853_c2.sequence 1 = 6 ∧ OMA.S_oeis_a219853_c2.sequence 2 = 7 ∧ OMA.S_oeis_a219853_c2.sequence 3 = 17 ∧ OMA.S_oeis_a219853_c2.sequence 4 = 33 ∧ OMA.S_oeis_a219853_c2.sequence 5 = 56 ∧ OMA.S_oeis_a219853_c2.sequence 6 = 86 ∧ OMA.S_oeis_a219853_c2.sequence 7 = 125 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (by rw [OMA.S_oeis_a219853_c2.sequence, init_eq, tails_0_0] : OMA.S_oeis_a219853_c2.sequence 1 = 6)
  · rw [OMA.S_oeis_a219853_c2.sequence, init_eq, tails_step_0, tails_0_1, tails_0_2, tails_0_3, tails_0_4]; norm_num
  · rw [OMA.S_oeis_a219853_c2.sequence, init_eq, tails_step_0, (const3 1).1, t_hs2_1, t_hs3_1, t_hs4_1]; norm_num
  · rw [OMA.S_oeis_a219853_c2.sequence, init_eq, tails_step_0, (const3 2).1, t_hs2_2, t_hs3_2, t_hs4_2]; norm_num
  · have h := seq_quad 5 (by omega); norm_num at h; omega
  · have h := seq_quad 6 (by omega); norm_num at h; omega
  · have h := seq_quad 7 (by omega); norm_num at h; omega
private lemma seq_rec (k : ℕ) :
    OMA.S_oeis_a219853_c2.sequence (k + 8) = 3 * OMA.S_oeis_a219853_c2.sequence (k + 7) - 3 * OMA.S_oeis_a219853_c2.sequence (k + 6) + OMA.S_oeis_a219853_c2.sequence (k + 5) := by
  have h0 := seq_quad (k + 8) (by omega)
  have h1 := seq_quad (k + 7) (by omega)
  have h2 := seq_quad (k + 6) (by omega)
  have h3 := seq_quad (k + 5) (by omega)
  push_cast at h0 h1 h2 h3; linarith
end OMA.P_oeis_a219853_c2
theorem OMA.solution : type_of% @OMA.S_oeis_a219853_c2.main := by
  constructor
  · intro n
    by_cases hn : 8 ≤ n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
      simp only [OMA.S_oeis_a219853_c2.lag, OMA.S_oeis_a219853_c2.numerator]
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)]
      simp only [Nat.sub_zero, show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega, show k + 8 - 3 = k + 5 by omega]
      linarith [OMA.P_oeis_a219853_c2.seq_rec k]
    · have hb := OMA.P_oeis_a219853_c2.seq_base
      interval_cases n <;> simp only [OMA.S_oeis_a219853_c2.lag, OMA.S_oeis_a219853_c2.numerator, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2] <;> norm_num
  · exact OMA.P_oeis_a219853_c2.seq_rec
