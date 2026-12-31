import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1_H1_R1

private def gcdFast : ℕ → ℕ → ℕ → ℕ
  | _, a, 0 => a
  | 0, _, _ + 1 => 0
  | f + 1, a, b + 1 => gcdFast f (b + 1) (a % (b + 1))

private lemma gcdFast_eq {f a b : ℕ} (h : gcdFast f a b ≠ 0) : gcdFast f a b = Nat.gcd a b := by
  induction f generalizing a b with
  | zero =>
    cases b with
    | zero => simp [gcdFast]
    | succ b => simp [gcdFast] at h
  | succ f ih =>
    cases b with
    | zero => simp [gcdFast]
    | succ b =>
      simp only [gcdFast] at h ⊢
      rw [ih h, Nat.gcd_comm (b + 1), ← Nat.gcd_rec (b + 1) a, Nat.gcd_comm]

private def lcmStep (a b : ℕ) : ℕ :=
  let g := gcdFast 20 a b
  if g == 0 then 0 else a * b / g

private lemma lcmStep_eq {a b : ℕ} (h : lcmStep a b ≠ 0) :
    a ≠ 0 ∧ lcmStep a b = Nat.lcm a b := by
  unfold lcmStep at h ⊢
  dsimp only at h ⊢
  by_cases hg : gcdFast 20 a b = 0
  · simp [hg] at h
  · have hbeq : (gcdFast 20 a b == 0) = false := beq_false_of_ne hg
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine ⟨?_, ?_⟩
    · intro ha
      subst ha
      simp at h
    · rw [gcdFast_eq hg]
      rfl

private def lcm8Fast (n : ℕ) : ℕ :=
  lcmStep (lcmStep (lcmStep (lcmStep (lcmStep (lcmStep (lcmStep (n + 1) (n + 2)) (n + 3)) (n + 4)) (n + 5)) (n + 6)) (n + 7)) (n + 8)

private lemma lcmInterval_eight_right (n : ℕ) :
    Finset.lcmInterval n 8 =
      Nat.lcm (n + 1) (Nat.lcm (n + 2) (Nat.lcm (n + 3) (Nat.lcm (n + 4)
        (Nat.lcm (n + 5) (Nat.lcm (n + 6) (Nat.lcm (n + 7) (n + 8))))))) := by
  have hs : Finset.Ioc n (n + 8) =
      {n + 1, n + 2, n + 3, n + 4, n + 5, n + 6, n + 7, n + 8} := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
    omega
  simp only [Finset.lcmInterval, hs, Finset.lcm_insert, Finset.lcm_singleton, id, normalize_eq]
  rfl

private lemma lcmInterval_eight (n : ℕ) :
    Finset.lcmInterval n 8 =
      Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (n + 1) (n + 2)) (n + 3)) (n + 4)) (n + 5)) (n + 6)) (n + 7)) (n + 8) := by
  rw [lcmInterval_eight_right]
  simp only [Nat.lcm_assoc]

private lemma lcm8Fast_eq {n : ℕ} (h : lcm8Fast n ≠ 0) :
    lcm8Fast n = Finset.lcmInterval n 8 := by
  rw [lcmInterval_eight]
  unfold lcm8Fast at h ⊢
  obtain ⟨h7, e7⟩ := lcmStep_eq h
  obtain ⟨h6, e6⟩ := lcmStep_eq h7
  obtain ⟨h5, e5⟩ := lcmStep_eq h6
  obtain ⟨h4, e4⟩ := lcmStep_eq h5
  obtain ⟨h3, e3⟩ := lcmStep_eq h4
  obtain ⟨h2, e2⟩ := lcmStep_eq h3
  obtain ⟨_, e1⟩ := lcmStep_eq h2
  rw [e7, e6, e5, e4, e3, e2, e1]

private def mergeTwo : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, x :: xs, y :: ys =>
    if x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2) then
      x :: mergeTwo f xs (y :: ys)
    else
      y :: mergeTwo f (x :: xs) ys

private lemma mem_mergeTwo (f : ℕ) :
    ∀ xs ys : List (ℕ × ℕ), ∀ p : ℕ × ℕ,
      p ∈ mergeTwo f xs ys ↔ p ∈ xs ∨ p ∈ ys := by
  induction f with
  | zero =>
    intro xs ys p
    simp [mergeTwo]
  | succ f ih =>
    intro xs ys p
    cases xs with
    | nil => simp [mergeTwo]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeTwo]
      | cons y ys =>
        simp only [mergeTwo]
        split_ifs
        · simp only [List.mem_cons, ih xs (y :: ys) p]
          tauto
        · simp only [List.mem_cons, ih (x :: xs) ys p]
          tauto

private def mergePairs (f : ℕ) : List (List (ℕ × ℕ)) → List (List (ℕ × ℕ))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeTwo f x y :: mergePairs f rest

private lemma mem_mergePairs (f : ℕ) (ls : List (List (ℕ × ℕ))) (p : ℕ × ℕ) :
    (∃ l ∈ mergePairs f ls, p ∈ l) ↔ (∃ l ∈ ls, p ∈ l) := by
  match ls with
  | [] => simp [mergePairs]
  | [x] => simp [mergePairs]
  | x :: y :: rest =>
    simp only [mergePairs, List.mem_cons]
    have ih := mem_mergePairs f rest p
    constructor
    · rintro ⟨l, rfl | hl, hpl⟩
      · rcases (mem_mergeTwo f x y p).mp hpl with hx | hy
        · exact ⟨x, Or.inl rfl, hx⟩
        · exact ⟨y, Or.inr (Or.inl rfl), hy⟩
      · rcases ih.mp ⟨l, hl, hpl⟩ with ⟨l', hl', hpl'⟩
        exact ⟨l', Or.inr (Or.inr hl'), hpl'⟩
    · rintro ⟨l, h1 | h2 | hl, hpl⟩
      · rw [h1] at hpl
        exact ⟨mergeTwo f x y, Or.inl rfl, (mem_mergeTwo f x y p).mpr (Or.inl hpl)⟩
      · rw [h2] at hpl
        exact ⟨mergeTwo f x y, Or.inl rfl, (mem_mergeTwo f x y p).mpr (Or.inr hpl)⟩
      · rcases ih.mpr ⟨l, hl, hpl⟩ with ⟨l', hl', hpl'⟩
        exact ⟨l', Or.inr hl', hpl'⟩

private def sortPasses (f : ℕ) : ℕ → List (List (ℕ × ℕ)) → List (ℕ × ℕ)
  | _, [] => []
  | _, [x] => x
  | 0, xs => xs.flatten
  | p + 1, xs => sortPasses f p (mergePairs f xs)

private lemma mem_sortPasses (f passes : ℕ) :
    ∀ ls : List (List (ℕ × ℕ)), ∀ q : ℕ × ℕ,
      q ∈ sortPasses f passes ls ↔ ∃ l ∈ ls, q ∈ l := by
  induction passes with
  | zero =>
    intro ls q
    match ls with
    | [] => simp [sortPasses]
    | [x] => simp [sortPasses]
    | x :: y :: rest => simp [sortPasses]
  | succ p ih =>
    intro ls q
    match ls with
    | [] => simp [sortPasses]
    | [x] => simp [sortPasses]
    | x :: y :: rest =>
      simp only [sortPasses]
      rw [ih (mergePairs f (x :: y :: rest)) q, mem_mergePairs]

private def okRuns : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | v, mn, (v', i') :: rest =>
    if v' == v then
      decide (mn ≤ i' ∧ i' < mn + 8) && okRuns v mn rest
    else
      decide (v < v') && okRuns v' i' rest

private lemma okRuns_spec (L : List (ℕ × ℕ)) :
    ∀ v mn : ℕ, okRuns v mn L = true →
      (∀ p ∈ L, v ≤ p.1 ∧ (p.1 = v → mn ≤ p.2 ∧ p.2 < mn + 8)) ∧
      (∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 → p.2 < q.2 + 8 ∧ q.2 < p.2 + 8) := by
  induction L with
  | nil =>
    intro _ _ _
    simp
  | cons hd rest ih =>
    rcases hd with ⟨v', i'⟩
    intro v mn hok
    simp only [okRuns] at hok
    by_cases heq : v' = v
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hmn_le, hmn_lt⟩, hrest⟩ := hok
      obtain ⟨hbd, hpair⟩ := ih v' mn hrest
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact ⟨le_rfl, fun _ => ⟨hmn_le, hmn_lt⟩⟩
        · exact hbd p hpr
      · intro p hp q hq hpq
        rcases List.mem_cons.mp hp with rfl | hpr <;> rcases List.mem_cons.mp hq with rfl | hqr
        · omega
        · have hqbd := (hbd q hqr).2 hpq.symm
          omega
        · have hpbd := (hbd p hpr).2 hpq
          omega
        · exact hpair p hpr q hqr hpq
    · have hbeq : (v' == v) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hvlt, hrest⟩ := hok
      obtain ⟨hbd, hpair⟩ := ih v' i' hrest
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact ⟨le_of_lt hvlt, fun h => absurd h heq⟩
        · have hpbd := (hbd p hpr).1
          exact ⟨le_trans (le_of_lt hvlt) hpbd, fun h => by omega⟩
      · intro p hp q hq hpq
        rcases List.mem_cons.mp hp with rfl | hpr <;> rcases List.mem_cons.mp hq with rfl | hqr
        · omega
        · have hqbd := (hbd q hqr).2 hpq.symm
          omega
        · have hpbd := (hbd p hpr).2 hpq
          omega
        · exact hpair p hpr q hqr hpq

private def inBucket (lo hi v : ℕ) : Bool :=
  decide (lo ≤ v ∧ (hi = 0 ∨ v < hi))

private def filterRange (lo hi : ℕ) : ℕ → ℕ → List (List (ℕ × ℕ))
  | _, 0 => []
  | start, n + 1 =>
    let v := lcm8Fast start
    if inBucket lo hi v then
      [(v, start)] :: filterRange lo hi (start + 1) n
    else
      filterRange lo hi (start + 1) n

private lemma mem_filterRange (lo hi : ℕ) :
    ∀ len start x : ℕ,
      start ≤ x → x < start + len → inBucket lo hi (lcm8Fast x) = true →
        ∃ l ∈ filterRange lo hi start len, (lcm8Fast x, x) ∈ l := by
  intro len
  induction len with
  | zero =>
    intro start x h1 h2 _
    omega
  | succ len ih =>
    intro start x h1 h2 hb
    simp only [filterRange]
    by_cases hx : x = start
    · subst hx
      simp only [hb, ↓reduceIte]
      exact ⟨[(lcm8Fast x, x)], by simp, by simp⟩
    · have hih := ih (start + 1) x (by omega) (by omega) hb
      split_ifs
      · rcases hih with ⟨l, hl, hmem⟩
        exact ⟨l, List.mem_cons_of_mem _ hl, hmem⟩
      · exact hih

private def bucket301 (lo hi : ℕ) : List (ℕ × ℕ) :=
  sortPasses 80 7
    (filterRange lo hi 0 76 ++ filterRange lo hi 76 75 ++
     filterRange lo hi 151 75 ++ filterRange lo hi 226 75)

private lemma mem_bucket301 {lo hi x : ℕ} (hx : x ≤ 300) (hb : inBucket lo hi (lcm8Fast x) = true) :
    (lcm8Fast x, x) ∈ bucket301 lo hi := by
  rw [bucket301, mem_sortPasses]
  by_cases h1 : x < 76
  · rcases mem_filterRange lo hi 76 0 x (by omega) (by omega) hb with ⟨l, hl, hmem⟩
    exact ⟨l, by simp [hl], hmem⟩
  · by_cases h2 : x < 151
    · rcases mem_filterRange lo hi 75 76 x (by omega) (by omega) hb with ⟨l, hl, hmem⟩
      exact ⟨l, by simp [hl], hmem⟩
    · by_cases h3 : x < 226
      · rcases mem_filterRange lo hi 75 151 x (by omega) (by omega) hb with ⟨l, hl, hmem⟩
        exact ⟨l, by simp [hl], hmem⟩
      · rcases mem_filterRange lo hi 75 226 x (by omega) (by omega) hb with ⟨l, hl, hmem⟩
        exact ⟨l, by simp [hl], hmem⟩

private lemma bucket_pos {L : List (ℕ × ℕ)} (hok : okRuns 1 0 L = true)
    {v x : ℕ} (hx : (v, x) ∈ L) : v ≠ 0 := by
  have h := (okRuns_spec L 1 0 hok).1 (v, x) hx
  dsimp only at h
  omega

private lemma bucket_gap {L : List (ℕ × ℕ)} (hok : okRuns 1 0 L = true)
    {v m n : ℕ} (hm : (v, m) ∈ L) (hn : (v, n) ∈ L) : m < n + 8 ∧ n < m + 8 :=
  (okRuns_spec L 1 0 hok).2 (v, m) hm (v, n) hn rfl

private lemma ok_b0 : okRuns 1 0 (bucket301 0 3803928503760) = true := by decide
private lemma ok_b1 : okRuns 1 0 (bucket301 3803928503760 788233718958840) = true := by decide
private lemma ok_b2 : okRuns 1 0 (bucket301 788233718958840 20857873995078120) = true := by decide
private lemma ok_b3 : okRuns 1 0 (bucket301 20857873995078120 0) = true := by decide

private lemma lcm8Fast_pos_301 {x : ℕ} (hx : x ≤ 300) : lcm8Fast x ≠ 0 := by
  by_cases h1 : lcm8Fast x < 3803928503760
  · have hb : inBucket 0 3803928503760 (lcm8Fast x) = true := by simp [inBucket, h1]
    exact bucket_pos ok_b0 (mem_bucket301 hx hb)
  · by_cases h2 : lcm8Fast x < 788233718958840
    · have hb : inBucket 3803928503760 788233718958840 (lcm8Fast x) = true := by
        simp only [inBucket, decide_eq_true_eq]; omega
      exact bucket_pos ok_b1 (mem_bucket301 hx hb)
    · by_cases h3 : lcm8Fast x < 20857873995078120
      · have hb : inBucket 788233718958840 20857873995078120 (lcm8Fast x) = true := by
          simp only [inBucket, decide_eq_true_eq]; omega
        exact bucket_pos ok_b2 (mem_bucket301 hx hb)
      · have hb : inBucket 20857873995078120 0 (lcm8Fast x) = true := by
          simp only [inBucket, decide_eq_true_eq]; exact ⟨by omega, Or.inl trivial⟩
        exact bucket_pos ok_b3 (mem_bucket301 hx hb)

theorem OMA.solution :
    OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1_H1_R1.H2 := by
  intro m n _ hm hmn heq
  have hn : n ≤ 300 := by omega
  have hfm : lcm8Fast m = Finset.lcmInterval m 8 := lcm8Fast_eq (lcm8Fast_pos_301 hm)
  have hfn : lcm8Fast n = Finset.lcmInterval n 8 := lcm8Fast_eq (lcm8Fast_pos_301 hn)
  have hfeq : lcm8Fast m = lcm8Fast n := by rw [hfm, hfn, heq]
  by_cases h1 : lcm8Fast m < 3803928503760
  · have hbm : inBucket 0 3803928503760 (lcm8Fast m) = true := by simp [inBucket, h1]
    have hbn : inBucket 0 3803928503760 (lcm8Fast n) = true := by rw [← hfeq]; exact hbm
    have hm_mem := mem_bucket301 hm hbm
    have hn_mem := mem_bucket301 hn hbn
    rw [← hfeq] at hn_mem
    have hgap := bucket_gap ok_b0 hm_mem hn_mem
    omega
  · by_cases h2 : lcm8Fast m < 788233718958840
    · have hbm : inBucket 3803928503760 788233718958840 (lcm8Fast m) = true := by
        simp only [inBucket, decide_eq_true_eq]; omega
      have hbn : inBucket 3803928503760 788233718958840 (lcm8Fast n) = true := by rw [← hfeq]; exact hbm
      have hm_mem := mem_bucket301 hm hbm
      have hn_mem := mem_bucket301 hn hbn
      rw [← hfeq] at hn_mem
      have hgap := bucket_gap ok_b1 hm_mem hn_mem
      omega
    · by_cases h3 : lcm8Fast m < 20857873995078120
      · have hbm : inBucket 788233718958840 20857873995078120 (lcm8Fast m) = true := by
          simp only [inBucket, decide_eq_true_eq]; omega
        have hbn : inBucket 788233718958840 20857873995078120 (lcm8Fast n) = true := by rw [← hfeq]; exact hbm
        have hm_mem := mem_bucket301 hm hbm
        have hn_mem := mem_bucket301 hn hbn
        rw [← hfeq] at hn_mem
        have hgap := bucket_gap ok_b2 hm_mem hn_mem
        omega
      · have hbm : inBucket 20857873995078120 0 (lcm8Fast m) = true := by
          simp only [inBucket, decide_eq_true_eq]; exact ⟨by omega, Or.inl trivial⟩
        have hbn : inBucket 20857873995078120 0 (lcm8Fast n) = true := by rw [← hfeq]; exact hbm
        have hm_mem := mem_bucket301 hm hbm
        have hn_mem := mem_bucket301 hn hbn
        rw [← hfeq] at hn_mem
        have hgap := bucket_gap ok_b3 hm_mem hn_mem
        omega
