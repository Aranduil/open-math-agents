import OMAReductions.R_oeis_a210471_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Problem: oeis-a210471.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: Sudharsan Rajendiran for the statement, @tarnhold and @kimihiro64 for the
-- integer reductions and the lemma bounding an orbit after a repeat.
-- Uses: @walterreade for the split and @SultanovIlnur for cycle certificates on the lower range.
-- Source: https://oeis.org/A210471
-- Source: https://lefttosolve.com/r/164721
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/367266

open private bound_of_repeat from OMAReductions.R_oeis_a210471_R1_H2_R1

private def transition (m u : ℕ) : ℕ :=
  if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3)

-- Entry t contains two different times for the orbit with m = 311 + 2t.
private def times : List (ℕ × ℕ) :=
  [(164,416), (236,432), (5,80), (83,273), (62,565), (10,230), (17,161), (48,226),
   (7,183), (16,50), (22,57), (9,173), (100,127), (170,206), (84,112), (0,237),
   (313,373), (78,142), (490,570), (72,97), (0,120), (279,323), (15,334), (20,66),
   (372,606), (195,576), (44,112), (38,104), (70,627), (3,299), (34,285), (0,56),
   (69,95), (56,286), (231,306), (100,504), (136,240), (39,401), (0,66), (156,412),
   (0,83), (25,37), (0,232), (425,677), (146,174), (16,531), (97,185), (48,318),
   (312,375), (313,525), (59,66), (157,253), (400,695), (11,43), (54,459), (45,213),
   (16,388), (100,435), (370,482), (123,188), (23,217), (3,95), (113,293), (256,390),
   (439,628), (3,183), (345,465), (403,480), (291,312), (128,386), (139,205), (188,492),
   (414,502), (3,267), (11,52), (268,381), (0,312), (19,88), (6,169), (520,710),
   (0,108), (19,103), (261,449), (26,248), (34,204), (150,404), (68,124), (222,652),
   (518,578), (90,418), (373,403), (0,160), (9,105), (16,46), (183,398), (34,105),
   (0,120), (445,580), (47,95), (106,119), (348,601), (0,184), (6,892), (482,806),
   (106,160), (101,330), (5,289), (60,230), (40,216), (104,158), (137,429), (4,208),
   (380,520), (6,55), (49,530), (17,745), (54,130), (392,653), (0,78), (0,331),
   (89,325), (309,585), (9,117), (0,184), (194,449), (3,81), (328,568), (0,345),
   (0,130), (89,355), (14,95), (15,171), (282,537), (0,330), (6,114), (47,186),
   (77,229), (0,60), (357,574), (9,129), (93,154), (451,615), (6,126), (150,326),
   (193,344), (572,960), (5,89), (4,293), (0,88), (3,68), (203,328), (263,1115),
   (7,339), (265,628), (584,782)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem returns :
    ∀ q : Fin 155, let m := 311 + 2 * q.val; let t := times.getD q.val (0,0);
      t.1 < t.2 ∧
        (transition m)^[t.1] (5 * m + 6) = (transition m)^[t.2] (5 * m + 6) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a210471_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi hm _ _
  let q : Fin 155 := ⟨m / 2 - 155, by omega⟩
  have eq : 311 + 2 * q.val = m := by
    change 311 + 2 * (m / 2 - 155) = m
    omega
  have hit := returns q
  rw [eq] at hit
  obtain ⟨B, hb⟩ := bound_of_repeat (transition m) (5 * m + 6) _ _ hit.1 hit.2
  exact ⟨B, fun j _ => hb j⟩
