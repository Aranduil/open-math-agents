import OMAReductions.R_oeis_a185091_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a185091_R2_H2_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10152 : ∀ N : ℕ, 10152 ≤ N → N ≤ 10651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨10151, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10151, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10163, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10169, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10169, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10181, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10181, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10193, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10193, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10163, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10211, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10211, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10223, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10223, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10193, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10223, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10247, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10253, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10259, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10259, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10271, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10271, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10273, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10289, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10289, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10301, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10301, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10313, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10313, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10303, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10331, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10337, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10343, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10343, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10337, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10343, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10357, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10343, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10369, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10343, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10391, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10391, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10369, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10399, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10357, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10399, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10427, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10433, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10433, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10427, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10433, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10457, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10463, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10463, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10457, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10463, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10487, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10487, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10499, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10499, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10501, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10499, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10513, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10529, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10529, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10531, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10529, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10531, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10559, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10559, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10529, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10567, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10529, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10589, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10589, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10601, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10607, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10613, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10613, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10607, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10631, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10631, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10613, 17, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10652 : ∀ N : ℕ, 10652 ≤ N → N ≤ 11151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨10639, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10613, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10651, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10667, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10667, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10657, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10667, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10691, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10691, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10613, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10709, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10709, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10711, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10709, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10733, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10739, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10739, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10733, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10739, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10753, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10739, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10753, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10781, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10781, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10771, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10799, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10799, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10789, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10799, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10789, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10799, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10781, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10831, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10847, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10853, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10859, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10859, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10861, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10867, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10883, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10889, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10889, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10891, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10889, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10903, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10909, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10903, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10909, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10937, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10937, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10949, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10949, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10939, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10957, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10973, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10979, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10979, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10973, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10987, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11003, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11003, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10993, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11003, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11027, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11027, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10957, 43, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11027, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10993, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11057, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11057, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11069, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11069, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11071, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11087, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11093, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11093, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11087, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11093, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11117, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11117, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11119, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11117, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11131, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11117, 17, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11152 : ∀ N : ℕ, 11152 ≤ N → N ≤ 11651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨11131, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11159, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11159, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11171, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11177, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11177, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11171, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11177, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11171, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11197, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11213, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11213, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11171, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11213, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11159, 41, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11243, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11243, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11213, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11261, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11261, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11273, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11279, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11279, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11273, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11287, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11273, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11299, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11273, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11321, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11321, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11311, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11329, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11311, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11351, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11351, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11353, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11369, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11369, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11351, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11369, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11393, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11399, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11399, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11411, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11411, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11423, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11423, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11393, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11423, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11447, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11447, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11437, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11447, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11471, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11471, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11483, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11489, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11489, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11491, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11497, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11503, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11519, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11519, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11497, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11527, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11489, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11549, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11549, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11551, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11549, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11551, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11579, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11579, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11549, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11597, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11597, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11587, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11597, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11621, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11621, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11633, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11633, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11587, 31, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11652 : ∀ N : ℕ, 11652 ≤ N → N ≤ 12151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨11633, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11657, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11657, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11587, 43, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11657, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11681, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11681, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11579, 59, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11699, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11699, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11701, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11717, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11717, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11719, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11717, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11731, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11717, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11743, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11717, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11743, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11717, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11777, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11783, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11789, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11789, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11801, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11807, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11813, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11813, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11807, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11831, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11831, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11833, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11839, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11833, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11839, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11867, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11867, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11821, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11867, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11833, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11897, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11903, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11909, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11909, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11903, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11927, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11933, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11939, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11939, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11941, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11939, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11953, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11969, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11969, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11981, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11987, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11987, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11981, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11987, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12011, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12011, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11981, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12011, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11981, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12041, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12041, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12043, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12049, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12043, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12071, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12071, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12073, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12071, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12073, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12101, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12107, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12113, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12119, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12119, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12113, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12119, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12143, 2, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12152 : ∀ N : ℕ, 12152 ≤ N → N ≤ 12651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨12149, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12149, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12161, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12161, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12163, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12161, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12163, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12161, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12197, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12203, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12203, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12197, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12211, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12227, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12227, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12239, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12239, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12251, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12251, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12263, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12269, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12269, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12281, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12281, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12263, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12289, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12263, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12301, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12263, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12323, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12329, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12329, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12323, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12347, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12347, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12329, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12347, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12329, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12377, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12377, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12379, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12377, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12401, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12401, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12413, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12413, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12391, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12421, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12437, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12437, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12391, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12437, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12451, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12457, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12473, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12479, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12479, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12491, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12497, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12503, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12503, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12497, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12511, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12527, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12527, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12539, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12539, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12541, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12547, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12553, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12569, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12569, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12547, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12577, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12583, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12589, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12583, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12611, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12611, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12613, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12619, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12613, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12641, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12647, 2, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12652 : ∀ N : ℕ, 12652 ≤ N → N ≤ 13151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨12653, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12659, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12659, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12671, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12671, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12653, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12689, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12689, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12671, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12697, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12713, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12713, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12703, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12721, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12703, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12743, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12743, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12721, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12743, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12757, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12763, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12757, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12763, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12791, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12791, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12781, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12809, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12809, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12821, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12821, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12823, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12829, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12823, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12841, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12823, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12853, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12799, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12853, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12823, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12853, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12893, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12899, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12899, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12911, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12917, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12923, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12923, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12917, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12941, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12941, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12953, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12959, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12959, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12953, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12967, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12983, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12983, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12973, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13001, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13007, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13007, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13009, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13007, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13009, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13037, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13043, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13049, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13049, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13043, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13049, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13063, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13049, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13063, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13049, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13063, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13103, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13109, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13109, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13121, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13127, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13127, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13121, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13127, 11, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13152 : ∀ N : ℕ, 13152 ≤ N → N ≤ 13651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨13151, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13151, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13163, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13163, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13121, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13171, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13187, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13187, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13177, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13187, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13177, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13217, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13217, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13229, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13229, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13241, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13241, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13219, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13259, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13259, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13249, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13267, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13249, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13267, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13241, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13291, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13297, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13313, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13313, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13291, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13331, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13337, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13337, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13339, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13337, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13339, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13367, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13367, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13337, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13367, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13381, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13397, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13397, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13399, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13397, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13421, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13421, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13411, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13421, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13411, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13451, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13457, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13463, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13469, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13469, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13463, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13487, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13487, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13499, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13499, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13477, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13499, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13523, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13523, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13513, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13523, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13537, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13553, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13553, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13523, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13553, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13577, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13577, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13567, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13577, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13591, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13597, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13613, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13619, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13619, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13613, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13627, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13633, 7, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13652 : ∀ N : ℕ, 13652 ≤ N → N ≤ 14151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨13649, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13649, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13627, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13649, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13619, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13679, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13679, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13691, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13697, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13697, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13709, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13709, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13721, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13721, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13723, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13729, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13723, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13751, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13757, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13763, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13763, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13757, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13781, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13781, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13763, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13799, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13799, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13789, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13807, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13789, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13829, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13829, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13841, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13841, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13831, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13859, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13859, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13841, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13877, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13883, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13883, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13877, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13901, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13907, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13913, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13913, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13907, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13931, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13931, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13933, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13931, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13933, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13931, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13967, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13967, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13921, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13967, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13933, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13997, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13997, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14009, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14009, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14011, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14009, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14033, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14033, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14011, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14051, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14057, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14057, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14051, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14057, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14081, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14087, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14087, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14081, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14087, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14081, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14107, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14081, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14107, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14081, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14107, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14057, 47, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14152 : ∀ N : ℕ, 14152 ≤ N → N ≤ 14651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨14153, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14159, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14159, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14153, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14177, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14177, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14159, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14177, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14159, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14207, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14207, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14197, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14207, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14221, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14207, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14243, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14249, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14249, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14251, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14249, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14251, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14249, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14251, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14281, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14243, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14303, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14303, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14293, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14321, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14327, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14327, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14321, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14327, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14341, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14347, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14341, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14369, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14369, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14347, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14387, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14387, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14389, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14387, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14411, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14411, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14423, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14423, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14401, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14431, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14447, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14447, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14449, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14447, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14461, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14447, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14461, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14489, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14489, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14479, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14489, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14503, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14519, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14519, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14489, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14537, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14543, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14549, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14549, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14561, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14561, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14563, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14561, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14563, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14591, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14591, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14593, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14591, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14593, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14621, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14627, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14633, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14639, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14639, 5, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14652 : ∀ N : ℕ, 14652 ≤ N → N ≤ 15151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨14633, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14657, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14657, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14669, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14669, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14639, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14669, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14683, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14699, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14699, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14669, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14717, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14723, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14723, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14717, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14741, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14747, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14753, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14759, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14759, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14771, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14771, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14783, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14783, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14753, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14783, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14797, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14813, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14813, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14783, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14831, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14831, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14843, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14843, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14821, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14851, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14867, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14867, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14879, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14879, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14891, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14897, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14897, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14891, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14897, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14891, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14897, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14923, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14939, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14939, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14951, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14957, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14957, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14969, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14969, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14951, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14969, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14983, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14969, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14983, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14969, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15017, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15017, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14951, 41, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15017, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15031, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15017, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15053, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15053, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15031, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15061, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15077, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15083, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15083, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15077, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15101, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15107, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15107, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15101, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15107, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15131, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15137, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15137, 5, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15152 : ∀ N : ℕ, 15152 ≤ N → N ≤ 15651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨15149, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15149, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15161, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15161, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15173, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15173, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15131, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15173, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15187, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15193, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15199, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15193, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15199, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15227, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15233, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15233, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15227, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15241, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15227, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15263, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15269, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15269, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15271, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15287, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15287, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15299, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15299, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15289, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15307, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15313, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15329, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15329, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15331, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15329, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15331, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15359, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15359, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15361, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15377, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15383, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15383, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15377, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15401, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15401, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15413, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15413, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15391, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15413, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15427, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15443, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15443, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15413, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15461, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15467, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15473, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15473, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15467, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15473, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15497, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15497, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15467, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15497, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15511, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15527, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15527, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15497, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15527, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15551, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15551, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15541, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15569, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15569, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15581, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15581, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15583, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15581, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15583, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15601, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15607, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15601, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15629, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15629, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15641, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15647, 2, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15652 : ∀ N : ℕ, 15652 ≤ N → N ≤ 16151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨15647, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15649, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15647, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15671, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15671, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15683, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15683, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15661, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15683, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15649, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15683, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15661, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15683, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15731, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15737, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15737, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15749, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15749, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15761, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15767, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15773, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15773, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15767, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15791, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15797, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15803, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15809, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15809, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15803, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15817, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15823, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15817, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15823, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15817, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15823, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15809, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15859, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15817, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15881, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15887, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15887, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15889, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15887, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15901, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15907, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15923, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15923, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15913, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15923, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15937, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15923, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15959, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15959, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15971, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15971, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15973, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15971, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15973, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16001, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16007, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16007, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16001, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16007, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16001, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16007, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16033, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16007, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16033, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16061, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16067, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16073, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16073, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16067, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16091, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16097, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16103, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16103, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16097, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16111, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16127, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16127, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16139, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16139, 5, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16152 : ∀ N : ℕ, 16152 ≤ N → N ≤ 16651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨16141, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16139, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16141, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16139, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16141, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16139, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16187, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16193, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16193, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16187, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16193, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16217, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16223, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16229, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16229, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16231, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16229, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16253, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16253, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16231, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16253, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16267, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16273, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16267, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16273, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16301, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16301, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16231, 43, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16319, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16319, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16301, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16319, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16333, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16349, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16349, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16361, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16361, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16363, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16369, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16363, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16381, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16363, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16381, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16339, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16381, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16421, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16427, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16433, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16433, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16427, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16451, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16451, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16453, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16451, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16453, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16481, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16487, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16493, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16493, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16487, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16493, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16487, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16493, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16529, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16529, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16519, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16547, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16553, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16553, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16547, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16561, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16567, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16573, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16567, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16573, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16567, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16607, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16607, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16619, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16619, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16631, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16631, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16633, 7, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16652 : ∀ N : ℕ, 16652 ≤ N → N ≤ 17151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨16649, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16649, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16661, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16661, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16673, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16673, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16651, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16691, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16691, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16703, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16703, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16693, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16703, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16693, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16703, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16729, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16703, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16741, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16747, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16763, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16763, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16741, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16763, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16787, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16787, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16741, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16787, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16811, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16811, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16823, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16829, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16829, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16831, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16829, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16843, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16829, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16843, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16871, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16871, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16883, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16889, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16889, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16901, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16901, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16903, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16901, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16903, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16931, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16937, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16943, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16943, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16937, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16943, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16937, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16963, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16979, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16979, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16981, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16987, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16993, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16987, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16993, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17021, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17027, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17033, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17033, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17027, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17041, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17047, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17053, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17047, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17053, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17047, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17077, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17093, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17099, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17099, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17093, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17117, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17123, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17123, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17117, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17123, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17137, 7, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17152 : ∀ N : ℕ, 17152 ≤ N → N ≤ 17651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨17123, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17159, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17159, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17137, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17167, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17183, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17189, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17189, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17191, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17207, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17207, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17209, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17207, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17231, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17231, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17209, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17239, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17137, 61, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17239, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17257, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17239, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17257, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17231, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17291, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17291, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17293, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17299, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17293, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17321, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17327, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17333, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17333, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17327, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17351, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17351, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17341, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17359, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17341, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17359, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17387, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17393, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17393, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17387, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17401, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17417, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17417, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17419, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17417, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17431, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17417, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17443, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17449, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17443, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17471, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17477, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17483, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17489, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17489, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17491, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17497, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17491, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17519, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17519, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17509, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17519, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17509, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17539, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17497, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17551, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17509, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17573, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17579, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17579, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17581, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17597, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17597, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17609, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17609, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17599, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17627, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17627, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17609, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17627, 11, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17652 : ∀ N : ℕ, 17652 ≤ N → N ≤ 18151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨17609, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17657, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17657, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17669, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17669, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17681, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17681, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17683, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17681, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17683, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17681, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17707, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17713, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17729, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17729, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17707, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17747, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17747, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17749, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17747, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17761, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17747, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17783, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17789, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17789, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17791, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17807, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17807, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17789, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17807, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17789, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17837, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17837, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17839, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17837, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17851, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17837, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17863, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17837, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17863, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17891, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17891, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17903, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17909, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17909, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17921, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17921, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17923, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17939, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17939, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17929, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17957, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17957, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17959, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17957, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17981, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17987, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17987, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17989, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17987, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17989, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17987, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18013, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17987, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18013, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18041, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18047, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18047, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18059, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18059, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18061, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18077, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18077, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18089, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18089, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18059, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18097, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18059, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18119, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18119, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18131, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18131, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18143, 2, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C18152 : ∀ N : ℕ, 18152 ≤ N → N ≤ 18651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨18149, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18149, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18143, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18149, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18143, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18169, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18143, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18191, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18191, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18181, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18199, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18181, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18211, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18217, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18233, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18233, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18223, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18251, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18257, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18257, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18269, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18269, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18251, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18287, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18287, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18289, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18287, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18311, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18311, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18313, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18329, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18329, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18341, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18341, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18353, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18353, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18311, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18371, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18371, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18353, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18379, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18353, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18401, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18401, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18413, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18413, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18371, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18413, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18427, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18443, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18443, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18433, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18461, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18461, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18451, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18461, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18451, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18481, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18443, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18503, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18503, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18493, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18521, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18521, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18523, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18539, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18539, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18541, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18539, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18553, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18539, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18553, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18539, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18587, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18593, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18593, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18587, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18593, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18617, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18617, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18587, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18617, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18587, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18637, 7, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C18652 : ∀ N : ℕ, 18652 ≤ N → N ≤ 19151 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨18583, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18637, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18587, 41, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18671, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18671, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18661, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18679, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18661, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18701, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18701, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18713, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18719, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18719, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18731, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18731, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18743, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18749, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18749, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18743, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18757, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18773, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18773, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18743, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18773, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18797, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18803, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18803, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18797, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18803, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18797, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18803, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18839, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18839, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18797, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18839, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18793, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18869, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18869, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18859, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18869, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18859, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18899, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18899, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18911, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18917, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18917, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18919, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18917, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18919, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18947, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18947, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18959, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18959, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18917, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18959, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18973, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18979, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18973, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19001, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19001, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19013, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19013, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18947, 41, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19031, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19037, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19037, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19031, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19037, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19051, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19037, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19073, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19079, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19079, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19081, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19087, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19081, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19087, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19081, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19121, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19121, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19079, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19139, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19139, 5, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C19152 : ∀ N : ℕ, 19152 ≤ N → N ≤ 19651 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨19141, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19157, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19163, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19163, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19157, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19181, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19181, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19183, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19181, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19183, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19211, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19211, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19213, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19219, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19213, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19231, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19237, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19231, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19259, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19259, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19249, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19267, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19273, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19289, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19289, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19301, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19301, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19259, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19319, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19319, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19309, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19319, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19333, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19319, 17, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19333, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19319, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19333, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19373, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19379, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19379, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19391, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19391, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19403, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19403, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19381, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19421, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19427, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19433, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19433, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19427, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19441, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19457, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19463, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19469, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19469, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19471, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19477, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19483, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19489, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19483, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19501, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19507, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19501, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19507, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19501, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19541, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19541, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19553, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19559, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19559, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19571, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19577, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19583, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19583, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19577, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19583, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19597, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19603, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19609, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19603, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19609, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19603, 19, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19609, 19, ?_, ?_, ?_⟩ <;> norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C19652 : ∀ N : ℕ, 19652 ≤ N → N ≤ 20000 → Odd N → 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N
  all_goals (try norm_num at x1)
  all_goals (try exact absurd x0 (by decide))
  · refine ⟨19571, 41, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19597, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19661, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19661, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19603, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19661, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19603, 43, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19681, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19697, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19697, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19709, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19709, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19699, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19727, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19727, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19739, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19739, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19751, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19751, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19763, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19763, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19753, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19763, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19777, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19793, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19793, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19763, 23, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19801, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19763, 29, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19813, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19819, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19813, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19841, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19841, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19853, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19853, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19843, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19861, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19867, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19861, 13, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19889, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19889, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19891, 7, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19889, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19913, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19919, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19919, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19913, 11, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19937, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19937, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19949, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19949, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19961, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19961, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19973, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19979, 2, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19979, 5, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19991, 2, ?_, ?_, ?_⟩ <;> norm_num

end OMA.Sol_oeis_a185091_R2_H2_R1_H2_R1_H1

open OMA.Sol_oeis_a185091_R2_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a185091_R2_H2_R1_H2_R1.H1 := by
  intro N h1 h2 x0 x1
  by_cases c10152 : N ≤ 10651
  · exact C10152 N (by omega) c10152 x0 x1
  by_cases c10652 : N ≤ 11151
  · exact C10652 N (by omega) c10652 x0 x1
  by_cases c11152 : N ≤ 11651
  · exact C11152 N (by omega) c11152 x0 x1
  by_cases c11652 : N ≤ 12151
  · exact C11652 N (by omega) c11652 x0 x1
  by_cases c12152 : N ≤ 12651
  · exact C12152 N (by omega) c12152 x0 x1
  by_cases c12652 : N ≤ 13151
  · exact C12652 N (by omega) c12652 x0 x1
  by_cases c13152 : N ≤ 13651
  · exact C13152 N (by omega) c13152 x0 x1
  by_cases c13652 : N ≤ 14151
  · exact C13652 N (by omega) c13652 x0 x1
  by_cases c14152 : N ≤ 14651
  · exact C14152 N (by omega) c14152 x0 x1
  by_cases c14652 : N ≤ 15151
  · exact C14652 N (by omega) c14652 x0 x1
  by_cases c15152 : N ≤ 15651
  · exact C15152 N (by omega) c15152 x0 x1
  by_cases c15652 : N ≤ 16151
  · exact C15652 N (by omega) c15652 x0 x1
  by_cases c16152 : N ≤ 16651
  · exact C16152 N (by omega) c16152 x0 x1
  by_cases c16652 : N ≤ 17151
  · exact C16652 N (by omega) c16652 x0 x1
  by_cases c17152 : N ≤ 17651
  · exact C17152 N (by omega) c17152 x0 x1
  by_cases c17652 : N ≤ 18151
  · exact C17652 N (by omega) c17652 x0 x1
  by_cases c18152 : N ≤ 18651
  · exact C18152 N (by omega) c18152 x0 x1
  by_cases c18652 : N ≤ 19151
  · exact C18652 N (by omega) c18652 x0 x1
  by_cases c19152 : N ≤ 19651
  · exact C19152 N (by omega) c19152 x0 x1
  exact C19652 N (by omega) h2 x0 x1
