import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1_H1_R1_H1_R1

-- Credit: @sashaMSU
-- A pair (k,w) represents w+1 copies of the time k/1368.
-- The bad residues are -71,...,71 modulo 1368.
private def mass : List (ℕ × ℕ) → ℕ
  | [] => 0
  | k :: ks => k.2+1 + mass ks

private def misses (v : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | k :: ks => (if (k.1*v+71)%1368 < 143 then k.2+1 else 0) + misses v ks

private def scan (ks : List (ℕ × ℕ)) (cap : ℕ) : ℕ → Bool
  | 0 => true
  | v+1 => Nat.ble (misses (v+1) ks) cap && scan ks cap v

private lemma scan_ok (ks : List (ℕ × ℕ)) (cap n : ℕ) (h : scan ks cap n = true)
    (v : ℕ) (hv : 0 < v) (hn : v ≤ n) : misses v ks ≤ cap := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true, Nat.ble_eq] at h
    rcases Nat.eq_or_lt_of_le hn with rfl|hlt
    · exact h.1
    · exact ih h.2 (by omega)

private lemma pick (ks : List (ℕ × ℕ)) (a b c d : ℕ)
    (h : misses a ks + misses b ks + misses c ks + misses d ks < mass ks) :
    ∃ k ∈ ks, ∀ v ∈ [a,b,c,d], 143 ≤ (k.1*v+71)%1368 := by
  induction ks with
  | nil => simp [mass] at h
  | cons k ks ih =>
    by_cases ok : ∀ v ∈ [a,b,c,d], 143 ≤ (k.1*v+71)%1368
    · exact ⟨k,List.mem_cons_self,ok⟩
    obtain ⟨j,hj,hgood⟩ := ih (by
      simp only [misses, mass] at h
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

private lemma kept (ks : List (ℕ × ℕ)) (v : ℕ) (k : ℕ × ℕ) (hk : k ∈ ks) (h : misses v ks = 0) :
    143 ≤ (k.1*v+71)%1368 := by
  induction ks with
  | nil => simp at hk
  | cons j js ih =>
    rw [misses] at h
    split at h
    · omega
    rcases List.mem_cons.mp hk with rfl|hm
    · omega
    · exact ih hm (by omega)

private def valid (lo hi cap : ℕ) (ks : List (ℕ × ℕ)) : Bool :=
  Nat.ble (4*cap+1) (mass ks) && scan ks cap 1023 &&
    (List.range' lo (hi+14-lo)).all fun v => Nat.beq (misses v ks) 0

private lemma block (lo hi cap : ℕ) (ks : List (ℕ × ℕ)) (cert : valid lo hi cap ks = true)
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
  refine ⟨k.1/1368, by positivity, fun v hv => safe k.1 v ?_⟩
  rcases List.mem_append.mp hv with h|h
  · obtain ⟨i,hi',he⟩ := List.mem_range'.mp h
    have mem : v ∈ List.range' lo (hi+14-lo) := by
      exact List.mem_range'.mpr ⟨v-lo,by omega,by omega⟩
    exact kept _ _ _ hk (Nat.eq_of_beq_eq_true (cert.2 v mem))
  · exact hgood _ h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times151 : valid 151 161 22 [(19,0),(23,1),(29,1),(31,3),(37,4),(46,3),(196,1),(266,4),(271,5),(273,2),(276,1),(337,4),(339,2),(341,1),(345,0),(347,1),(389,6),(446,2),(449,3),(455,1),(457,2),(463,2),(466,0),(543,3),(587,3),(588,1),(665,1),(669,3),(673,0)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times162 : valid 162 172 32 [(19,4),(26,3),(27,1),(29,10),(35,1),(36,2),(43,1),(195,9),(196,0),(226,3),(271,7),(335,5),(337,4),(339,1),(341,2),(347,2),(349,4),(388,6),(449,5),(455,2),(457,0),(463,2),(465,6),(468,3),(545,5),(548,4),(551,7),(679,1),(683,0)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times173 : valid 173 181 32 [(17,2),(19,5),(20,0),(25,6),(41,7),(48,2),(195,4),(196,1),(197,7),(225,2),(231,2),(273,0),(276,0),(339,8),(341,4),(343,1),(445,3),(450,0),(452,1),(457,4),(462,0),(467,3),(542,2),(545,6),(551,10),(554,4),(589,9),(660,1),(667,2),(671,2),(674,0)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times182 : valid 182 189 32 [(19,1),(25,6),(31,5),(40,0),(46,3),(47,7),(195,6),(196,0),(197,7),(198,4),(225,4),(231,0),(273,0),(274,3),(277,6),(280,5),(334,0),(336,1),(339,3),(343,5),(348,0),(443,4),(445,8),(455,4),(457,0),(459,0),(469,5),(545,6),(661,0),(671,4),(676,0),(679,0)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times190 : valid 190 195 32 [(17,2),(19,3),(23,4),(25,4),(37,5),(38,0),(45,5),(174,0),(190,5),(193,9),(195,5),(196,3),(266,2),(273,2),(277,8),(338,5),(341,4),(343,3),(346,1),(446,0),(453,1),(455,2),(457,1),(459,2),(464,1),(466,0),(471,0),(541,6),(545,7),(665,3),(669,0),(675,4)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times196 : valid 196 203 32 [(17,0),(23,6),(29,0),(31,4),(37,6),(43,4),(44,1),(194,3),(195,8),(196,0),(233,4),(269,3),(273,4),(277,6),(336,2),(338,0),(341,6),(343,1),(346,2),(351,3),(448,6),(451,6),(455,2),(457,0),(468,0),(540,2),(545,8),(552,1),(659,5),(669,1),(673,4)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times204 : valid 204 210 32 [(17,4),(29,2),(34,0),(35,4),(41,6),(42,0),(48,0),(61,4),(169,6),(194,4),(195,2),(269,8),(330,1),(341,3),(343,4),(395,7),(440,4),(444,0),(453,3),(455,3),(457,2),(461,3),(470,1),(472,1),(544,4),(549,4),(553,6),(585,2),(663,2),(669,1),(673,4),(679,2)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times211 : valid 211 217 32 [(23,3),(29,6),(35,1),(41,1),(47,0),(53,7),(59,3),(195,1),(268,0),(273,5),(278,3),(335,2),(338,1),(341,2),(343,3),(349,5),(352,0),(393,7),(447,0),(449,2),(451,3),(455,5),(457,2),(461,1),(463,3),(543,2),(548,1),(549,4),(554,4),(584,5),(585,3),(664,6),(667,4),(673,0)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times218 : valid 218 222 32 [(32,2),(38,1),(39,2),(52,4),(57,1),(151,11),(153,0),(189,2),(273,2),(274,1),(278,2),(279,5),(335,1),(341,5),(343,0),(346,1),(347,7),(393,2),(443,2),(445,1),(449,0),(451,0),(461,4),(463,8),(467,4),(469,1),(544,3),(548,1),(549,2),(555,1),(661,9),(664,5),(667,2),(671,0),(677,2)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times223 : valid 223 229 32 [(25,5),(31,7),(38,0),(39,5),(44,4),(56,2),(195,1),(266,2),(272,0),(279,4),(280,3),(337,4),(340,2),(341,2),(343,1),(347,5),(353,3),(393,5),(445,2),(449,5),(451,1),(455,1),(457,2),(461,1),(463,3),(467,6),(542,4),(543,5),(549,0),(550,1),(585,0),(659,2),(665,5),(671,2)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times230 : valid 230 238 32 [(19,2),(25,0),(31,5),(36,0),(37,4),(42,2),(43,8),(195,4),(272,4),(273,1),(274,3),(281,4),(337,5),(343,7),(388,7),(392,3),(449,9),(451,3),(455,5),(457,0),(461,2),(549,4),(550,5),(585,4),(657,7),(671,5)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times239 : valid 239 248 14 [(19,2),(25,1),(29,1),(31,0),(35,2),(41,2),(195,2),(271,2),(336,2),(340,1),(341,1),(343,2),(348,0),(392,0),(444,0),(446,1),(450,0),(455,0),(457,2),(468,1),(514,0),(549,1),(551,4),(589,5),(675,0)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times249 : valid 249 254 32 [(19,3),(23,0),(25,3),(35,3),(39,3),(40,1),(45,0),(61,8),(195,3),(232,4),(271,3),(275,3),(332,0),(341,3),(343,6),(389,6),(441,4),(448,2),(453,2),(455,5),(457,2),(464,0),(471,1),(512,6),(549,3),(551,4),(553,8),(586,0),(592,6),(667,6),(669,0)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times255 : valid 255 264 32 [(19,4),(23,0),(28,2),(29,7),(33,0),(38,2),(44,3),(49,3),(172,1),(195,5),(198,0),(225,3),(231,3),(269,3),(271,7),(275,6),(335,1),(339,2),(340,0),(345,4),(349,6),(389,6),(392,4),(443,7),(448,3),(455,2),(457,5),(462,0),(512,2),(586,0),(667,4),(673,1),(675,0)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times265 : valid 265 272 32 [(23,4),(27,5),(37,5),(38,2),(47,6),(52,2),(195,6),(225,1),(226,0),(271,7),(273,0),(275,3),(277,2),(278,3),(280,3),(335,2),(339,2),(345,7),(349,6),(350,0),(392,0),(442,5),(445,6),(455,4),(457,2),(465,1),(586,2),(658,1),(665,8),(673,3),(683,0)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times273 : valid 273 280 32 [(27,3),(31,3),(32,2),(37,6),(41,4),(46,3),(193,8),(195,5),(272,1),(273,0),(274,2),(275,7),(277,5),(279,6),(338,6),(339,2),(345,3),(394,2),(444,0),(449,5),(455,1),(457,5),(463,5),(465,1),(540,0),(586,2),(661,1),(671,6),(673,5),(683,0)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times281 : valid 281 285 32 [(25,4),(27,2),(35,4),(40,0),(41,5),(49,3),(64,2),(226,0),(273,1),(275,5),(277,8),(332,0),(338,3),(339,3),(345,3),(351,2),(449,6),(455,3),(457,6),(463,4),(471,5),(508,0),(518,3),(541,6),(542,3),(586,1),(590,6),(659,1),(669,3),(671,2),(673,4)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times286 : valid 286 294 32 [(21,2),(25,2),(35,5),(39,6),(44,2),(53,5),(173,5),(226,1),(230,3),(273,3),(274,1),(275,6),(337,4),(344,0),(345,1),(347,3),(443,3),(449,3),(455,0),(461,5),(463,8),(466,1),(543,4),(544,2),(545,6),(584,1),(586,4),(662,1),(667,3),(669,1),(671,7)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times295 : valid 295 300 32 [(25,3),(33,3),(39,2),(42,2),(43,7),(47,2),(52,1),(197,7),(266,2),(273,2),(275,7),(276,3),(336,1),(339,1),(345,2),(346,1),(347,8),(448,0),(449,4),(451,2),(455,6),(461,0),(463,7),(464,1),(545,7),(553,1),(554,1),(584,3),(586,0),(658,1),(665,6),(667,4)] = true := by decide +kernel

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro m a b c d h150 h300 _ _ ha hb hc hd ha' hb' hc' hd' _
  by_cases h161 : m ≤ 161
  · exact block _ _ _ _ times151 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h172 : m ≤ 172
  · exact block _ _ _ _ times162 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h181 : m ≤ 181
  · exact block _ _ _ _ times173 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h189 : m ≤ 189
  · exact block _ _ _ _ times182 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h195 : m ≤ 195
  · exact block _ _ _ _ times190 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h203 : m ≤ 203
  · exact block _ _ _ _ times196 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h210 : m ≤ 210
  · exact block _ _ _ _ times204 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h217 : m ≤ 217
  · exact block _ _ _ _ times211 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h222 : m ≤ 222
  · exact block _ _ _ _ times218 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h229 : m ≤ 229
  · exact block _ _ _ _ times223 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h238 : m ≤ 238
  · exact block _ _ _ _ times230 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h248 : m ≤ 248
  · exact block _ _ _ _ times239 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h254 : m ≤ 254
  · exact block _ _ _ _ times249 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h264 : m ≤ 264
  · exact block _ _ _ _ times255 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h272 : m ≤ 272
  · exact block _ _ _ _ times265 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h280 : m ≤ 280
  · exact block _ _ _ _ times273 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h285 : m ≤ 285
  · exact block _ _ _ _ times281 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h294 : m ≤ 294
  · exact block _ _ _ _ times286 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  exact block _ _ _ _ times295 m a b c d (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
