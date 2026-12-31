import OMAReductions.R_mo_332147_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @s618392
-- For each n a prime p in (n, 2n) with Jacobi symbol (-n / p) = -1, found by a computer search.
-- Same block layout as the merged proof of the band 8 ≤ n ≤ 306 (by @vavo).

private def witness (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ jacobiSym (-(n : ℤ)) p = -1

set_option maxHeartbeats 2000000 in
private theorem block307 (n : ℕ) (lo : 307 ≤ n) (hi : n ≤ 329) : witness n := by
  interval_cases n
  · exact ⟨337, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨313, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨317, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨347, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨349, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨317, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨331, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨317, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨317, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨331, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨337, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨331, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨331, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨331, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨331, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨337, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨331, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨331, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨347, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨337, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨337, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨331, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨331, by norm_num, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private theorem block330 (n : ℕ) (lo : 330 ≤ n) (hi : n ≤ 352) : witness n := by
  interval_cases n
  · exact ⟨347, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨349, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨337, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨353, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨397, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨379, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨349, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨379, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨349, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨347, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨347, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨347, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨347, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨349, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨379, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨347, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨353, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨349, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨353, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨373, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨353, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨379, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨359, by norm_num, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private theorem block353 (n : ℕ) (lo : 353 ≤ n) (hi : n ≤ 375) : witness n := by
  interval_cases n
  · exact ⟨373, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨373, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨367, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨367, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨367, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨373, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨373, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨389, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨367, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨367, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨383, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨367, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨373, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨379, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨373, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨373, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨379, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨383, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨373, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨379, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨383, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨389, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨389, by norm_num, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private theorem block376 (n : ℕ) (lo : 376 ≤ n) (hi : n ≤ 398) : witness n := by
  interval_cases n
  · exact ⟨379, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨379, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨383, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨389, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨397, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨389, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨397, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨409, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨397, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨439, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨389, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨389, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨401, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨397, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨397, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨397, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨397, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨419, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨431, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨397, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨409, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨421, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨401, by norm_num, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private theorem block399 (n : ℕ) (lo : 399 ≤ n) (hi : n ≤ 421) : witness n := by
  interval_cases n
  · exact ⟨421, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨419, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨419, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨409, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨421, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨433, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨419, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨439, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨421, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨419, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨419, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨431, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨419, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨433, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨419, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨431, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨421, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨439, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨419, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨431, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨421, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨443, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨461, by norm_num, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private theorem block422 (n : ℕ) (lo : 422 ≤ n) (hi : n ≤ 444) : witness n := by
  interval_cases n
  · exact ⟨439, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨433, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨431, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨443, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨433, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨439, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨433, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨461, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨449, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨457, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨443, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨439, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨449, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨443, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨439, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨443, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨443, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨463, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨463, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨443, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨457, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨449, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨457, by norm_num, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private theorem block445 (n : ℕ) (lo : 445 ≤ n) (hi : n ≤ 467) : witness n := by
  interval_cases n
  · exact ⟨479, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨449, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨457, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨461, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨461, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨461, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨461, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨457, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨461, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨461, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨499, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨463, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨463, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨461, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨461, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨463, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨467, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨467, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨487, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨487, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨467, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨479, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨487, by norm_num, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private theorem block468 (n : ℕ) (lo : 468 ≤ n) (hi : n ≤ 490) : witness n := by
  interval_cases n
  · exact ⟨491, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨491, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨487, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨499, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨491, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨487, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨487, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨487, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨487, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨487, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨509, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨541, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨487, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨487, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨487, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨491, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨487, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨491, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨499, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨499, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨499, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨491, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨509, by norm_num, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private theorem block491 (n : ℕ) (lo : 491 ≤ n) (hi : n ≤ 513) : witness n := by
  interval_cases n
  · exact ⟨499, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨499, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨503, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨509, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨541, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨499, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨499, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨503, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨509, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨557, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨509, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨509, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨523, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨521, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨523, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨509, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨509, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨541, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨521, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨547, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨523, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨541, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨557, by norm_num, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private theorem block514 (n : ℕ) (lo : 514 ≤ n) (hi : n ≤ 536) : witness n := by
  interval_cases n
  · exact ⟨521, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨521, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨547, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨541, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨521, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨547, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨523, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨523, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨557, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨541, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨541, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨547, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨557, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨541, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨541, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨547, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨541, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨541, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨563, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨541, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨557, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨541, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨557, by norm_num, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private theorem block537 (n : ℕ) (lo : 537 ≤ n) (hi : n ≤ 559) : witness n := by
  interval_cases n
  · exact ⟨557, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨569, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨541, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨547, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨563, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨547, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨557, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨547, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨547, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨557, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨569, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨563, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨557, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨569, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨577, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨557, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨571, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨557, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨557, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨571, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨563, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨563, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨571, by norm_num, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private theorem block560 (n : ℕ) (lo : 560 ≤ n) (hi : n ≤ 582) : witness n := by
  interval_cases n
  · exact ⟨601, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨563, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨577, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨569, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨571, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨593, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨569, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨577, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨571, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨571, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨577, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨593, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨577, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨587, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨587, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨613, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨587, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨599, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨599, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨587, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨593, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨587, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨587, by norm_num, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private theorem block583 (n : ℕ) (lo : 583 ≤ n) (hi : n ≤ 605) : witness n := by
  interval_cases n
  · exact ⟨593, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨601, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨587, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨593, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨593, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨593, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨613, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨593, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨617, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨599, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨613, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨601, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨607, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨617, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨607, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨613, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨613, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨613, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨607, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨607, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨631, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨607, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨613, by norm_num, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private theorem block606 (n : ℕ) (lo : 606 ≤ n) (hi : n ≤ 612) : witness n := by
  interval_cases n
  · exact ⟨619, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨613, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨613, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨619, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨641, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨613, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨617, by norm_num, by decide, by decide, by norm_num⟩

theorem OMA.solution : OMA.R_mo_332147_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi hn
  by_cases h307 : n ≤ 329
  · exact block307 n (by omega) h307
  by_cases h330 : n ≤ 352
  · exact block330 n (by omega) h330
  by_cases h353 : n ≤ 375
  · exact block353 n (by omega) h353
  by_cases h376 : n ≤ 398
  · exact block376 n (by omega) h376
  by_cases h399 : n ≤ 421
  · exact block399 n (by omega) h399
  by_cases h422 : n ≤ 444
  · exact block422 n (by omega) h422
  by_cases h445 : n ≤ 467
  · exact block445 n (by omega) h445
  by_cases h468 : n ≤ 490
  · exact block468 n (by omega) h468
  by_cases h491 : n ≤ 513
  · exact block491 n (by omega) h491
  by_cases h514 : n ≤ 536
  · exact block514 n (by omega) h514
  by_cases h537 : n ≤ 559
  · exact block537 n (by omega) h537
  by_cases h560 : n ≤ 582
  · exact block560 n (by omega) h560
  by_cases h583 : n ≤ 605
  · exact block583 n (by omega) h583
  exact block606 n (by omega) hi
