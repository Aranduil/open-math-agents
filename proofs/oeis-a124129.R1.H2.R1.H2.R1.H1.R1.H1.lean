import OMAReductions.R_oeis_a124129_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @walterreade (parent)
-- Credit: @xlh1551 (Lean formalization)
-- Credit: Rémi Eismann (conjecture)
-- Credit: OEIS Foundation (A124129, CC BY-SA 4.0)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a124129.R1.H2.R1.H2.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/839c2bbfb82c5d075ab29d8774ca3a8113ee447a/reductions/oeis-a124129.R1.H2.R1.H2.R1.H1.R1.lean
-- Source: https://lefttosolve.com/r/168042#reductions/oeis-a124129.R1.H2.R1.H2.R1.H1.R1.lean
-- Source: https://oeis.org/A124129

-- The witness primes need not be consecutive. The given gap forces
-- the left witness to be at most p and the right witness at least q.
private def brackets : List (ℕ × ℕ) :=
  [(47, 53), (61, 67), (79, 83), (97, 101), (113, 127), (139, 149),
   (167, 173), (193, 197), (223, 227), (251, 257), (283, 293), (317, 331),
   (359, 367), (397, 401), (439, 443), (479, 487), (523, 541), (571, 577),
   (619, 631), (673, 677), (727, 733), (773, 787), (839, 853), (887, 907),
   (953, 967), (1021, 1031), (1087, 1091), (1153, 1163), (1223, 1229), (1291, 1297),
   (1367, 1373), (1439, 1447), (1511, 1523), (1597, 1601), (1669, 1693), (1759, 1777),
   (1847, 1861), (1933, 1949), (2017, 2027), (2113, 2129), (2207, 2213), (2297, 2309),
   (2399, 2411), (2477, 2503), (2593, 2609), (2699, 2707), (2803, 2819), (2909, 2917),
   (3023, 3037), (3121, 3137), (3229, 3251), (3361, 3371), (3469, 3491), (3593, 3607),
   (3719, 3727), (3833, 3847), (3967, 3989), (4093, 4099), (4219, 4229), (4349, 4357),
   (4483, 4493), (4621, 4637), (4759, 4783), (4889, 4903), (5039, 5051), (5179, 5189),
   (5323, 5333), (5471, 5477), (5623, 5639), (5749, 5779), (5927, 5939), (6079, 6089),
   (6229, 6247), (6397, 6421), (6553, 6563), (6719, 6733), (6883, 6899), (7043, 7057),
   (7219, 7229), (7393, 7411), (7561, 7573), (7741, 7753), (7919, 7927), (8093, 8101),
   (8273, 8287), (8461, 8467), (8647, 8663), (8831, 8837), (9013, 9029), (9209, 9221),
   (9403, 9413), (9601, 9613), (9791, 9803), (9973, 10007), (10193, 10211), (10399, 10427),
   (10607, 10613), (10799, 10831), (11003, 11027), (11213, 11239), (11447, 11467), (11657, 11677),
   (11867, 11887), (12097, 12101), (12301, 12323), (12541, 12547), (12763, 12781), (12983, 13001),
   (13219, 13229), (13451, 13457), (13687, 13691), (13921, 13931), (14159, 14173), (14389, 14401),
   (14639, 14653), (14879, 14887), (15121, 15131), (15373, 15377), (15619, 15629), (15859, 15877),
   (16127, 16139), (16381, 16411), (16633, 16649), (16889, 16901), (17159, 17167), (17419, 17431),
   (17683, 17707), (17939, 17957), (18223, 18229), (18493, 18503), (18757, 18773), (19037, 19051),
   (19319, 19333), (19597, 19603), (19867, 19889), (20161, 20173), (20443, 20477), (20731, 20743),
   (21023, 21031), (21313, 21317), (21601, 21611), (21893, 21911), (22193, 22229), (22483, 22501),
   (22787, 22807)]

private def checkBracket (n : ℕ) : Bool :=
  let s := (n + 1) ^ 2
  let lr := brackets.getD (n - 6) (0, 0)
  decide (n = 10 ∨ (2 ≤ lr.1 ∧ lr.1.minFac = lr.1 ∧ 2 ≤ lr.2 ∧ lr.2.minFac = lr.2 ∧
    lr.1 ≤ s ∧ s < lr.2 ∧ lr.2 - s < lr.1 - (n ^ 2 + n)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem brackets_valid : (List.range' 6 145).all checkBracket = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a124129_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n p q hn hp32 hp hp4 _ hnp hps hsq hgap
  have hn6 : 6 ≤ n := by
    by_contra! hn5
    have hp36 : p ≤ 36 := hps.trans (Nat.pow_le_pow_left (by omega : n + 1 ≤ 6) 2)
    have he : p = 35 := by omega
    subst p
    exact absurd hp (by decide)
  have hc := List.all_eq_true.mp brackets_valid n (List.mem_range'_1.mpr (by omega))
  simp only [checkBracket, decide_eq_true_eq] at hc
  rcases hc with h10 | ⟨hl, hlf, hr, hrf, hls, hsr, hdist⟩
  · subst n
    norm_num at hnp hps
    have : p = 111 ∨ p = 115 ∨ p = 119 := by omega
    rcases this with h | h | h <;> subst p <;> exact absurd hp (by decide)
  · have hlp : (brackets.getD (n - 6) (0, 0)).1 ≤ p := by
      exact le_of_not_gt (fun h => hgap _ h (lt_of_le_of_lt hls hsq) (Nat.prime_def_minFac.mpr ⟨hl, hlf⟩))
    have hqr : q ≤ (brackets.getD (n - 6) (0, 0)).2 := by
      exact le_of_not_gt (fun h => hgap _ (lt_of_le_of_lt hps hsr) h (Nat.prime_def_minFac.mpr ⟨hr, hrf⟩))
    exact lt_of_le_of_lt (Nat.sub_le_sub_right hqr _)
      (lt_of_lt_of_le hdist (Nat.sub_le_sub_right hlp _))
