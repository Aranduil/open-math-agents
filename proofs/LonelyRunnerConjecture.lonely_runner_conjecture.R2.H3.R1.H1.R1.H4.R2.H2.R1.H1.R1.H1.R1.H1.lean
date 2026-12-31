import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1_H1_R1_H1_R1

-- Credit: @sashaMSU
-- A certificate is a list of times k/1368, repetitions allowed.
-- The bad residues are -71,...,71 modulo 1368.
private def misses (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => (if (k*v+71)%1368 < 143 then 1 else 0) + misses v ks

private def scan (ks : List ℕ) (cap : ℕ) : ℕ → Bool
  | 0 => true
  | v+1 => Nat.ble (misses (v+1) ks) cap && scan ks cap v

private lemma scan_ok (ks : List ℕ) (cap n : ℕ) (h : scan ks cap n = true)
    (v : ℕ) (hv : 0 < v) (hn : v ≤ n) : misses v ks ≤ cap := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true, Nat.ble_eq] at h
    rcases Nat.eq_or_lt_of_le hn with rfl|hlt
    · exact h.1
    · exact ih h.2 (by omega)

private lemma pick (ks : List ℕ) (a b c d : ℕ)
    (h : misses a ks + misses b ks + misses c ks + misses d ks < ks.length) :
    ∃ k ∈ ks, ∀ v ∈ [a,b,c,d], 143 ≤ (k*v+71)%1368 := by
  induction ks with
  | nil => simp at h
  | cons k ks ih =>
    by_cases ok : ∀ v ∈ [a,b,c,d], 143 ≤ (k*v+71)%1368
    · exact ⟨k,List.mem_cons_self,ok⟩
    obtain ⟨j,hj,hgood⟩ := ih (by
      simp only [misses, List.length_cons] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ok
      by_contra! hbad
      apply ok
      intro v hv
      split_ifs at h <;> first | omega | (rcases hv with rfl|rfl|rfl|rfl <;> omega))
    exact ⟨j,List.mem_cons_of_mem k hj,hgood⟩

private lemma safe (k v : ℕ) (h : 143 ≤ (k*v+71)%1368) :
    1 / 19 ≤ dist (((k:ℝ) / 1368 * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, le_abs]
  let r := round ((k : ℝ) / 1368 * v)
  have H : 72 ≤ (k:ℤ)*v - 1368*r ∨ (k:ℤ)*v - 1368*r ≤ -72 := by
    have H' : (143:ℤ) ≤ ((k:ℤ)*v + 71)%1368 := by exact_mod_cast h
    omega
  rcases H with hp|hp
  · left
    have H' : (72:ℝ) ≤ (k:ℝ)*v - 1368*r := by exact_mod_cast hp
    unfold r at H'
    linarith
  · right
    have H' : (k:ℝ)*v - 1368*r ≤ -72 := by exact_mod_cast hp
    unfold r at H'
    linarith

private lemma kept (ks : List ℕ) (v k : ℕ) (hk : k ∈ ks) (h : misses v ks = 0) :
    143 ≤ (k*v+71)%1368 := by
  induction ks with
  | nil => simp at hk
  | cons j js ih =>
    rw [misses] at h
    split at h
    · omega
    rcases List.mem_cons.mp hk with rfl|hm
    · omega
    · exact ih hm (by omega)

private def valid (lo hi cap : ℕ) (ks : List ℕ) : Bool :=
  Nat.ble (4*cap+1) ks.length && scan ks cap 1023 &&
    (List.range' lo (hi+14-lo)).all fun v => Nat.beq (misses v ks) 0

private lemma block (lo hi cap : ℕ) (ks : List ℕ) (cert : valid lo hi cap ks = true)
    (m a b c d : ℕ) (hm : lo ≤ m) (hm' : m ≤ hi)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ha' : a ≤ 1023) (hb' : b ≤ 1023) (hc' : c ≤ 1023) (hd' : d ≤ 1023) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a,b,c,d],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  simp only [valid, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at cert
  have H := scan_ok ks cap 1023 cert.1.2
  obtain ⟨k,hk,hgood⟩ := pick ks a b c d (by
    have A := H a ha ha'
    have B := H b hb hb'
    have C := H c hc hc'
    have D := H d hd hd'
    omega)
  refine ⟨k/1368, by positivity, fun v hv => safe k v ?_⟩
  rcases List.mem_append.mp hv with h|h
  · obtain ⟨i,hi',he⟩ := List.mem_range'.mp h
    have mem : v ∈ List.range' lo (hi+14-lo) := by
      exact List.mem_range'.mpr ⟨v-lo,by omega,by omega⟩
    exact kept _ _ _ hk (Nat.eq_of_beq_eq_true (cert.2 v mem))
  · exact hgood _ h


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times61 : valid 61 68 24 [13,16,24,25,25,25,25,26,27,27,31,31,31,31,31,47,47,47,47,47,49,197,197,197,197,197,233,233,233,275,275,275,275,275,275,275,279,335,335,335,339,339,339,339,344,345,345,349,349,349,392,392,392,392,395,395,395,395,395,395,440,440,440,446,446,446,452,453,453,453,453,459,459,465,465,466,466,545,545,545,545,545,545,545,553,553,553,553,553,553,585,585,660,668,671,671,671] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times69 : valid 69 75 16 [23,23,25,25,25,25,29,29,41,41,43,43,43,61,61,153,170,194,194,227,227,229,229,272,275,275,275,275,279,279,279,335,335,335,341,341,341,341,349,349,353,442,442,442,452,459,459,465,465,465,512,514,514,545,545,545,545,549,585,662,663,671,671,672,673] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times76 : valid 76 82 24 [19,21,21,23,23,23,25,25,25,25,25,37,37,37,37,39,39,39,55,55,55,170,170,172,192,199,199,199,199,199,227,227,227,229,229,269,269,269,269,275,275,275,275,275,275,278,328,328,328,328,340,341,341,341,341,341,344,344,443,443,449,449,449,455,459,459,459,463,463,463,469,469,514,542,549,549,549,549,549,583,583,583,583,585,585,585,585,592,592,592,592,592,665,671,671,671,671] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times83 : valid 83 89 24 [19,19,19,21,21,23,23,25,25,35,35,35,35,37,37,37,39,39,39,52,170,172,172,172,229,229,229,229,266,266,266,266,269,269,269,269,269,269,275,275,275,275,275,275,278,278,278,333,333,333,333,333,337,337,337,341,341,343,343,347,347,347,347,351,394,394,394,394,394,449,449,449,449,449,455,457,457,463,463,463,512,512,549,549,549,585,585,585,585,585,585,665,665,665,673,673,679] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times90 : valid 90 94 24 [19,19,19,19,23,23,37,37,47,47,47,49,49,62,63,63,63,63,63,63,227,227,227,229,229,229,229,229,229,275,278,278,278,337,337,337,340,341,341,341,343,343,347,351,351,351,388,388,392,392,392,392,449,455,463,463,463,463,467,467,467,468,472,472,472,472,472,543,543,543,543,548,549,549,549,549,549,549,551,551,551,551,551,554,659,659,659,659,659,666,666,667,667,667,667,667,673] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times95 : valid 95 104 24 [19,19,19,19,19,19,31,31,31,31,31,32,32,34,34,44,44,45,45,45,45,46,227,227,227,229,267,267,267,267,267,275,275,275,275,275,280,337,337,340,341,343,343,343,343,343,343,343,344,347,350,390,390,390,390,390,445,449,449,449,449,455,459,459,463,463,463,463,471,471,471,548,548,548,551,551,551,551,551,551,551,551,551,589,589,589,589,589,589,589,589,589,669,669,673,673,673] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times105 : valid 105 111 24 [29,29,31,31,31,31,41,41,41,41,41,41,43,43,43,43,43,43,53,53,198,198,198,227,227,227,227,275,275,275,275,277,277,277,337,337,341,341,341,343,343,347,347,442,442,446,446,446,446,446,450,450,450,450,451,451,453,453,453,455,455,455,455,470,539,539,544,551,551,551,551,551,551,551,553,553,553,553,587,587,587,587,587,587,587,657,657,657,657,663,663,663,668,668,668,668,669] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times112 : valid 112 120 24 [17,17,19,19,27,27,27,27,27,27,29,29,38,38,38,39,39,40,50,50,193,193,193,193,193,193,193,193,193,225,225,225,225,225,227,270,270,270,275,275,275,275,275,277,277,277,277,277,335,335,335,335,341,341,341,341,346,349,349,349,349,443,447,447,447,447,451,451,451,455,461,461,461,461,469,469,544,544,544,544,548,548,548,584,584,584,584,587,587,587,665,665,671,671,671,677,677] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times121 : valid 121 128 24 [17,17,25,25,25,25,28,28,35,35,35,36,37,37,37,38,38,38,47,47,47,47,173,173,196,196,196,196,229,229,273,273,275,275,275,275,275,277,277,277,277,279,279,279,279,333,333,333,333,333,333,341,341,341,343,343,343,444,447,451,451,451,451,451,455,455,455,455,457,457,457,465,465,465,465,511,511,511,511,540,542,544,544,544,584,587,587,587,587,665,665,665,670,671,671,671,671] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times129 : valid 129 134 24 [23,23,23,25,25,25,27,27,27,27,34,35,36,43,43,43,43,55,55,55,55,192,192,196,196,196,199,199,199,199,199,227,227,227,227,227,273,273,275,275,275,275,275,275,275,331,331,331,331,331,333,333,333,333,333,333,343,343,353,390,390,393,441,441,441,448,451,451,451,455,455,455,455,457,461,461,461,461,461,542,542,542,544,544,544,544,548,548,556,587,587,587,587,662,667,671,671] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times135 : valid 135 137 24 [31,31,31,31,35,43,43,43,43,43,43,44,45,45,45,45,52,53,54,54,72,72,196,196,199,199,227,227,227,227,229,265,265,267,267,267,269,271,271,271,271,271,271,273,273,273,286,338,338,341,343,343,343,353,353,393,393,435,435,435,445,451,455,455,455,457,461,461,467,467,467,467,467,467,470,470,544,544,544,550,580,580,587,587,587,587,653,653,663,667,667,667,667,671,671,671,671] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times138 : valid 138 145 24 [21,21,21,24,25,25,25,25,31,31,31,31,32,41,41,51,51,51,60,60,229,229,229,229,267,267,267,269,269,269,269,271,271,271,273,273,280,280,334,334,334,334,339,341,341,341,341,343,345,345,345,350,389,389,389,389,389,439,439,439,445,445,445,445,455,457,457,457,457,461,461,461,473,473,473,548,548,550,550,550,550,583,583,583,583,583,587,587,587,587,587,663,663,673,673,673,673] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times146 : valid 146 150 24 [29,29,29,29,31,33,33,33,33,38,41,41,41,41,41,49,49,49,49,49,57,191,191,191,191,191,196,196,264,264,271,271,271,271,271,271,273,273,273,278,278,278,332,332,332,332,334,334,334,339,339,339,343,343,389,389,389,389,389,443,443,443,443,449,449,451,451,451,451,455,455,455,457,457,457,461,463,463,541,541,541,541,550,550,550,587,587,587,587,664,664,669,669,669,673,673,673] = true := by decide +kernel

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro m a b c d h150 h61 _ ha hb hc hd ha' hb' hc' hd' _
  by_cases h68 : m ≤ 68
  · exact block _ _ _ _ times61 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h75 : m ≤ 75
  · exact block _ _ _ _ times69 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h82 : m ≤ 82
  · exact block _ _ _ _ times76 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h89 : m ≤ 89
  · exact block _ _ _ _ times83 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h94 : m ≤ 94
  · exact block _ _ _ _ times90 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h104 : m ≤ 104
  · exact block _ _ _ _ times95 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h111 : m ≤ 111
  · exact block _ _ _ _ times105 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h120 : m ≤ 120
  · exact block _ _ _ _ times112 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h128 : m ≤ 128
  · exact block _ _ _ _ times121 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h134 : m ≤ 134
  · exact block _ _ _ _ times129 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h137 : m ≤ 137
  · exact block _ _ _ _ times135 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h145 : m ≤ 145
  · exact block _ _ _ _ times138 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  exact block _ _ _ _ times146 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
