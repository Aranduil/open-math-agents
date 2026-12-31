import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1_H1_R1

-- Credit: @sashaMSU
-- A pair (k,w) represents w+1 copies of the time k/1349.
-- The bad residues are -70,...,70 modulo 1349.
private def mass : List (ℕ × ℕ) → ℕ
  | [] => 0
  | k :: ks => k.2+1 + mass ks

private def misses (v : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | k :: ks => (if (k.1*v+70)%1349 < 141 then k.2+1 else 0) + misses v ks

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
    ∃ k ∈ ks, ∀ v ∈ [a,b,c,d], 141 ≤ (k.1*v+70)%1349 := by
  induction ks with
  | nil => simp [mass] at h
  | cons k ks ih =>
    by_cases ok : ∀ v ∈ [a,b,c,d], 141 ≤ (k.1*v+70)%1349
    · exact ⟨k,List.mem_cons_self,ok⟩
    obtain ⟨j,hj,hgood⟩ := ih (by
      simp only [misses, mass] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ok
      by_contra! hbad
      apply ok
      intro v hv
      split_ifs at h <;> first | omega | (rcases hv with rfl|rfl|rfl|rfl <;> omega))
    exact ⟨j,List.mem_cons_of_mem k hj,hgood⟩

private lemma safe (k v : ℕ) (h : 141 ≤ (k*v+70)%1349) :
    1 / 19 ≤ dist (((k:ℝ) / 1349 * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, le_abs]
  let r := round ((k : ℝ) / 1349 * v)
  have H : 71 ≤ (k:ℤ)*v - 1349*r ∨ (k:ℤ)*v - 1349*r ≤ -71 := by
    have H' : (141:ℤ) ≤ ((k:ℤ)*v + 70)%1349 := by exact_mod_cast h
    omega
  rcases H with hp|hp
  · left
    have H' : (71:ℝ) ≤ (k:ℝ)*v - 1349*r := by exact_mod_cast hp
    unfold r at H'
    linarith
  · right
    have H' : (k:ℝ)*v - 1349*r ≤ -71 := by exact_mod_cast hp
    unfold r at H'
    linarith

private lemma kept (ks : List (ℕ × ℕ)) (v : ℕ) (k : ℕ × ℕ) (hk : k ∈ ks) (h : misses v ks = 0) :
    141 ≤ (k.1*v+70)%1349 := by
  induction ks with
  | nil => simp at hk
  | cons j js ih =>
    rw [misses] at h
    split at h
    · omega
    rcases List.mem_cons.mp hk with rfl|hm
    · omega
    · exact ih hm (by omega)

-- Complementing the speed negates its position on the circle.
private lemma reflectGood {v w k : ℕ} (e : v+w = 1349)
    (h : 141 ≤ (k*w+70)%1349) : 141 ≤ (k*v+70)%1349 := by
  have E : k*v + k*w = k*1349 := by rw [← mul_add,e]
  omega

private def valid (lo hi cap : ℕ) (ks : List (ℕ × ℕ)) : Bool :=
  Nat.ble (4*cap+1) (mass ks) && scan ks cap 674 &&
    (List.range' lo (hi+14-lo)).all fun v => Nat.beq (misses v ks) 0

private lemma block (lo hi cap : ℕ) (ks : List (ℕ × ℕ)) (cert : valid lo hi cap ks = true)
    (m a b c d : ℕ) (hm0 : m ≤ 1017) (hm : lo ≤ min m (1336-m)) (hm' : min m (1336-m) ≤ hi)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ha' : a ≤ 1023) (hb' : b ≤ 1023) (hc' : c ≤ 1023) (hd' : d ≤ 1023) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ List.range' m 14 ++ [a,b,c,d],
      1 / 19 ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  simp only [valid, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at cert
  have H (v : ℕ) (hv : 0 < v) (hv' : v ≤ 1023) : misses v ks ≤ cap := by
    have test := scan_ok ks cap 674 cert.1.2
    by_cases small : v ≤ 674
    · exact test v hv small
    have le (l : List (ℕ × ℕ)) : misses v l ≤ misses (1349-v) l := by
      induction l with
      | nil => exact le_rfl
      | cons k ks ih =>
        rw [misses, misses]
        have := reflectGood (v := v) (w := 1349-v) (k := k.1) (by omega)
        split_ifs <;> omega
    exact (le ks).trans (test _ (by omega) (by omega))
  obtain ⟨k,hk,hgood⟩ := pick ks a b c d (by
    have A := H a ha ha'
    have B := H b hb hb'
    have C := H c hc hc'
    have D := H d hd hd'
    omega)
  refine ⟨k.1/1349, by positivity, fun v hv => safe k.1 v ?_⟩
  rcases List.mem_append.mp hv with h|h
  · obtain ⟨i,hi',he⟩ := List.mem_range'.mp h
    have good (w : ℕ) (hw : lo ≤ w) (hu : w ≤ hi+13) : 141 ≤ (k.1*w+70)%1349 := by
      have mem : w ∈ List.range' lo (hi+14-lo) :=
        List.mem_range'.mpr ⟨w-lo,by omega,by omega⟩
      exact kept _ _ _ hk (Nat.eq_of_beq_eq_true (cert.2 w mem))
    by_cases left : m ≤ 668
    · exact good v (by omega) (by omega)
    · exact reflectGood (w := 1349-v) (by omega) (good _ (by omega) (by omega))
  · exact hgood _ h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times301 : valid 301 314 20 [(23,1),(24,4),(28,2),(32,3),(41,5),(193,5),(223,1),(226,1),(266,4),(271,0),(272,4),(337,1),(339,2),(341,3),(342,6),(443,3),(456,4),(459,2),(539,0),(540,4),(541,2),(663,1),(665,0)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times315 : valid 315 326 41 [(22,5),(26,11),(27,8),(31,10),(39,2),(193,6),(266,15),(267,10),(337,2),(338,2),(339,2),(340,2),(341,3),(342,11),(343,0),(344,4),(345,2),(438,2),(442,9),(448,5),(453,3),(456,11),(540,3),(579,10),(655,0),(667,1)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times327 : valid 327 338 17 [(9,0),(13,0),(19,1),(21,0),(25,0),(26,2),(34,0),(38,1),(42,3),(193,3),(267,3),(271,1),(275,2),(300,3),(336,3),(337,0),(338,3),(384,3),(437,2),(448,1),(452,3),(457,2),(536,0),(544,2),(575,1),(666,1),(667,0),(668,0),(669,1)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times339 : valid 339 351 156 [(10,4),(14,1),(18,21),(21,10),(25,17),(29,12),(33,43),(44,36),(193,17),(268,36),(271,22),(274,17),(331,14),(332,7),(333,38),(334,8),(335,28),(337,7),(440,11),(444,33),(445,15),(448,9),(453,1),(458,41),(537,26),(540,15),(543,6),(579,61),(658,5),(664,6),(668,27)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times352 : valid 352 367 32 [(16,2),(17,1),(21,6),(24,2),(28,7),(31,6),(193,8),(194,8),(224,5),(227,2),(265,12),(268,6),(270,0),(333,5),(334,1),(335,3),(336,3),(337,2),(438,9),(443,6),(454,2),(537,4),(540,4),(666,1)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times368 : valid 368 382 23 [(12,0),(16,1),(20,1),(26,2),(27,5),(30,2),(37,4),(193,5),(194,3),(221,1),(224,1),(268,4),(273,4),(334,1),(336,2),(337,3),(342,2),(343,1),(442,0),(443,4),(454,0),(455,2),(456,5),(535,7),(540,1),(542,1),(661,2),(665,1)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times383 : valid 383 399 27 [(12,0),(18,4),(22,0),(25,4),(26,2),(29,4),(39,5),(168,3),(192,3),(193,4),(224,2),(268,0),(270,4),(335,3),(337,3),(341,4),(342,5),(440,2),(449,3),(456,7),(457,3),(538,3),(540,0),(542,7),(544,3),(660,2),(667,2)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times400 : valid 400 415 33 [(12,2),(14,1),(15,0),(18,1),(21,0),(24,2),(25,4),(28,2),(31,7),(34,1),(168,5),(192,5),(224,6),(270,5),(272,3),(274,1),(332,4),(337,5),(340,4),(341,4),(345,3),(446,0),(449,3),(459,12),(460,4),(536,5),(538,4),(540,3),(577,6),(667,1)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times416 : valid 416 430 37 [(14,3),(17,2),(23,7),(27,1),(36,7),(170,10),(223,3),(224,5),(267,4),(270,1),(272,6),(333,2),(336,0),(337,6),(387,11),(443,8),(444,3),(445,0),(448,0),(449,3),(450,1),(538,1),(540,5),(543,6),(577,11),(658,5),(661,7),(663,0),(669,2)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times431 : valid 431 444 66 [(19,10),(23,0),(26,5),(29,13),(32,5),(35,0),(38,15),(41,4),(44,5),(225,19),(267,20),(269,7),(270,5),(272,12),(330,15),(333,9),(336,2),(340,1),(343,17),(436,22),(439,1),(441,10),(443,4),(444,6),(445,4),(540,12),(660,0),(666,9),(668,4)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times445 : valid 445 457 47 [(19,12),(22,9),(25,5),(28,3),(34,4),(40,7),(225,10),(228,8),(266,12),(273,8),(331,9),(336,8),(339,11),(342,2),(345,10),(455,2),(456,0),(457,7),(458,2),(459,3),(460,0),(461,3),(540,15),(541,0),(544,6),(656,5),(665,1)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times458 : valid 458 470 28 [(7,0),(15,4),(16,3),(19,0),(21,2),(22,2),(24,1),(27,2),(33,2),(36,2),(225,4),(226,5),(227,3),(269,3),(270,4),(273,8),(329,5),(337,1),(342,6),(384,9),(451,0),(454,0),(456,7),(537,5),(540,1),(580,5),(661,2)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times471 : valid 471 482 17 [(21,3),(24,1),(26,0),(27,0),(38,4),(46,2),(225,0),(226,3),(269,0),(270,0),(274,3),(334,4),(341,2),(386,2),(438,2),(439,4),(448,0),(452,1),(505,3),(536,4),(540,0),(541,1),(657,0),(660,3),(661,2)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times483 : valid 483 496 52 [(13,3),(18,10),(20,2),(23,1),(29,12),(31,3),(34,9),(221,2),(225,7),(226,3),(269,7),(270,10),(275,10),(335,7),(337,4),(339,0),(341,9),(343,11),(386,15),(441,8),(442,3),(443,12),(461,4),(541,10),(542,6),(576,11),(667,4)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times497 : valid 497 511 17 [(22,2),(23,2),(25,1),(28,0),(30,2),(33,0),(41,3),(225,3),(268,1),(269,0),(329,2),(331,2),(333,2),(335,2),(339,0),(386,3),(443,4),(444,0),(449,1),(452,0),(458,0),(541,2),(542,3),(543,1),(578,4),(658,0),(662,0),(667,0),(670,0)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times512 : valid 512 527 58 [(17,4),(19,5),(22,9),(24,14),(27,12),(32,1),(194,5),(225,14),(267,20),(268,14),(269,2),(270,3),(271,0),(335,0),(337,3),(339,8),(342,18),(344,12),(386,14),(439,9),(444,2),(445,0),(451,5),(456,16),(578,12),(665,1),(666,3)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times528 : valid 528 542 59 [(14,2),(19,4),(21,7),(26,0),(29,16),(31,7),(36,16),(223,2),(225,3),(267,2),(268,8),(269,14),(270,1),(272,15),(273,3),(274,6),(332,5),(335,6),(340,1),(342,21),(441,13),(449,0),(451,1),(455,9),(456,15),(578,17),(659,7),(664,8)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times543 : valid 543 559 18 [(16,0),(18,1),(23,2),(25,4),(28,0),(30,1),(35,1),(223,1),(225,3),(269,1),(270,1),(271,0),(272,2),(273,2),(334,4),(337,0),(340,0),(343,1),(387,4),(442,3),(455,2),(459,3),(535,2),(536,3),(578,3),(579,3)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times560 : valid 560 571 19 [(20,0),(22,1),(32,3),(34,3),(39,2),(46,2),(227,2),(270,0),(271,0),(272,4),(334,1),(338,3),(340,0),(341,1),(344,3),(443,0),(446,2),(450,1),(451,1),(458,5),(537,4),(578,1),(579,5),(580,3),(655,0),(661,0),(662,2),(667,1)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times572 : valid 572 586 25 [(11,0),(12,1),(13,0),(20,4),(24,1),(31,3),(38,2),(225,2),(270,4),(271,4),(333,3),(337,0),(338,1),(341,3),(444,4),(451,0),(453,2),(454,0),(457,4),(506,4),(538,2),(544,6),(576,9),(577,4),(578,3),(659,3),(660,2),(667,0),(668,1)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times587 : valid 587 603 23 [(10,0),(12,0),(17,1),(19,0),(21,2),(26,4),(28,0),(30,4),(37,3),(225,2),(228,0),(266,7),(270,1),(271,3),(333,5),(338,4),(342,4),(384,2),(451,2),(456,6),(459,4),(506,4),(538,3),(539,0),(578,3),(656,0),(664,1),(666,0)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times604 : valid 604 620 111 [(14,13),(16,2),(19,17),(23,7),(25,17),(27,25),(36,22),(191,34),(225,25),(267,22),(270,27),(331,28),(336,11),(338,28),(442,25),(447,9),(448,19),(453,2),(455,7),(506,12),(539,3),(542,14),(578,29),(662,5),(664,17)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times621 : valid 621 636 59 [(12,8),(18,9),(22,4),(31,13),(35,5),(195,18),(224,12),(225,6),(267,13),(270,14),(273,8),(336,6),(339,7),(385,13),(443,4),(445,4),(452,3),(455,9),(457,9),(506,16),(536,4),(539,5),(578,10),(657,4),(658,4),(670,3)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times637 : valid 637 653 32 [(12,1),(13,1),(15,4),(22,2),(24,0),(26,3),(28,4),(34,6),(150,13),(169,6),(192,6),(224,7),(226,1),(268,8),(270,6),(335,1),(339,5),(340,3),(385,6),(439,0),(446,3),(454,5),(457,5),(459,2),(506,2),(541,0),(578,0),(668,1)] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem times654 : valid 654 668 12 [(13,0),(15,0),(21,1),(27,0),(29,1),(150,1),(168,2),(223,1),(224,0),(268,1),(272,0),(333,0),(334,1),(341,0),(342,1),(385,1),(387,1),(442,1),(448,1),(456,1),(506,2),(537,1),(541,1),(543,1),(578,2),(661,1),(664,0)] = true := by decide +kernel

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R2_H2_R1_H1_R1.H2 := by
  intro m a b c d h300 _ h1017 ha hb hc hd ha' hb' hc' hd' _
  by_cases h314 : min m (1336-m) ≤ 314
  · exact block _ _ _ _ times301 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h326 : min m (1336-m) ≤ 326
  · exact block _ _ _ _ times315 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h338 : min m (1336-m) ≤ 338
  · exact block _ _ _ _ times327 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h351 : min m (1336-m) ≤ 351
  · exact block _ _ _ _ times339 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h367 : min m (1336-m) ≤ 367
  · exact block _ _ _ _ times352 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h382 : min m (1336-m) ≤ 382
  · exact block _ _ _ _ times368 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h399 : min m (1336-m) ≤ 399
  · exact block _ _ _ _ times383 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h415 : min m (1336-m) ≤ 415
  · exact block _ _ _ _ times400 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h430 : min m (1336-m) ≤ 430
  · exact block _ _ _ _ times416 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h444 : min m (1336-m) ≤ 444
  · exact block _ _ _ _ times431 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h457 : min m (1336-m) ≤ 457
  · exact block _ _ _ _ times445 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h470 : min m (1336-m) ≤ 470
  · exact block _ _ _ _ times458 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h482 : min m (1336-m) ≤ 482
  · exact block _ _ _ _ times471 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h496 : min m (1336-m) ≤ 496
  · exact block _ _ _ _ times483 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h511 : min m (1336-m) ≤ 511
  · exact block _ _ _ _ times497 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h527 : min m (1336-m) ≤ 527
  · exact block _ _ _ _ times512 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h542 : min m (1336-m) ≤ 542
  · exact block _ _ _ _ times528 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h559 : min m (1336-m) ≤ 559
  · exact block _ _ _ _ times543 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h571 : min m (1336-m) ≤ 571
  · exact block _ _ _ _ times560 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h586 : min m (1336-m) ≤ 586
  · exact block _ _ _ _ times572 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h603 : min m (1336-m) ≤ 603
  · exact block _ _ _ _ times587 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h620 : min m (1336-m) ≤ 620
  · exact block _ _ _ _ times604 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h636 : min m (1336-m) ≤ 636
  · exact block _ _ _ _ times621 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  by_cases h653 : min m (1336-m) ≤ 653
  · exact block _ _ _ _ times637 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
  exact block _ _ _ _ times654 m a b c d h1017 (by omega) (by omega) ha hb hc hd ha' hb' hc' hd'
