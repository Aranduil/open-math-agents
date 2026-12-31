import OMAStatements.S_oeis_a250340


/-!
A250340: arrays x of length 9 with entries 0..n, where every window of 6 consecutive terms has 3 terms whose
maximum is the minimum of the other 3. Only the level sets, the positions where x is below v, matter: such a
split exists exactly when some level set has fewer than 3 positions in the window and the next one more than
3 (ord). So the arrays are counted by chains of sets of positions (F, countY), one step for each value. The count
is linear in the previous one, so the recurrence only needs a finite check at the start of the chain (rec), and
the generating function follows from it.

It replaces a longer proof of the same statement in this repository. Apache License 2.0.
-/

open OMA.S_oeis_a250340 PowerSeries Finset

private abbrev R := Finset (Fin 9)
private def c (i : ℕ) (s : R) :=
  (univ.filter fun j : Fin 6 => (⟨(i + j.val) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) ∈ s).card
private def ok (s : R) := ∀ i < 4, c i s ≠ 3
private instance (s : R) : Decidable (ok s) := by unfold ok; infer_instance

-- Generate subsets by deciding membership once per position.
private def Z (g : R → ℕ) (t : R) (k : ℕ) : R → ℕ :=
  k.rec g fun i f u =>
    let j : Fin 9 := ⟨i % 9, Nat.mod_lt _ (by decide)⟩
    f u + if j ∈ t then f (insert j u) else 0

private theorem Z_eq (g : R → ℕ) (t : R) (k : ℕ) (hk : k ≤ 9) (u : R) :
    Z g t k u = ∑ s ∈ (t.filter fun i => i.val < k).powerset, g (s ∪ u) := by
  induction k generalizing u with
  | zero => simp [Z]
  | succ k ih =>
    let a : Fin 9 := ⟨k % 9,Nat.mod_lt _ (by decide)⟩
    have ha : a.val = k := Nat.mod_eq_of_lt hk
    have hj (i : Fin 9) : i = a ↔ i.val = k := by rw [Fin.ext_iff,ha]
    let b := t.filter fun i => i.val < k
    have e : (t.filter fun i => i.val < k+1) = if a ∈ t then insert a b else b := by
      split <;> ext i <;> simp only [b, mem_filter, mem_insert] <;> specialize hj i <;> grind
    change Z g t k u + (if a ∈ t then Z g t k (insert a u) else 0) = _
    have hl : k ≤ 9 := by omega
    rw [e,ih hl,ih hl]
    split
    · rw [sum_powerset_insert (show a ∉ b by simp [b,ha])]
      simp [b,union_insert,insert_union]
    · simp [b]

private noncomputable def F (n : ℕ) : R → ℕ :=
  n.rec (motive := fun _ => R → ℕ) (fun _ => 1)
    (fun _ g t => Z (fun s => if ok s then g s else 0) t 9 ∅)

private theorem F_succ (n : ℕ) (t : R) : F (n+1) t = ∑ s ∈ t.powerset.filter ok, F n s := by
  change Z (fun s => if ok s then F n s else 0) t 9 ∅ = _
  rw [Z_eq _ _ _ le_rfl, filter_true_of_mem (fun i _ => i.isLt)]
  simp [sum_filter]

-- The level v consists of the coordinates strictly below v.
private def lev {m : ℕ} (x : Fin 9 → Fin m) (v : ℕ) : R :=
  univ.filter (fun k => (x k).val < v)

private def Y (n : ℕ) (t : R) :=
  univ.filter fun x : Fin 9 → Fin (n+1) => lev x n ⊆ t ∧ ∀ v < n+1, ok (lev x v)

private lemma memY {n : ℕ} {t : R} {x : Fin 9 → Fin (n+1)} :
    x ∈ Y n t ↔ lev x n ⊆ t ∧ ∀ v < n+1, ok (lev x v) := by simp [Y]

private theorem countY (n : ℕ) (t : R) : #(Y n t) = F n t := by
  induction n generalizing t with
  | zero =>
    have e : ok ∅ := by decide +kernel
    simp [Y, lev, F, show ok ∅ from e]
  | succ n ih =>
    rw [F_succ, card_eq_sum_card_fiberwise (f := fun x => lev x (n+1))
      (t := t.powerset.filter ok) fun x hx => by
        obtain ⟨h,p⟩ := memY.mp hx
        exact mem_filter.mpr ⟨mem_powerset.mpr h,p _ (by omega)⟩]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨h,o⟩ := mem_filter.mp hs
    rw [← ih s]
    let down (x : Fin 9 → Fin (n+2)) (k : Fin 9) : Fin (n+1) := ⟨min (x k).val n,by omega⟩
    have low (x) {v : ℕ} (hv : v ≤ n) : lev (down x) v = lev x v := by
      ext k
      simp [lev,down]
      omega
    refine card_bij (fun x _ => down x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨g,rfl⟩ := mem_filter.mp hx
      refine memY.mpr ⟨?_,fun v hv => ?_⟩
      · rw [low x le_rfl]
        exact monotone_filter_right _ fun _ _ e => Nat.lt_succ_of_lt e
      · rw [low x (by omega : v ≤ n)]
        exact (memY.mp g).2 _ (by omega)
    · intro x hx y hy q
      have e := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      funext k
      have w := congrArg Fin.val (congrFun q k)
      have z := Finset.ext_iff.mp e k
      simp [lev,down] at w z
      exact Fin.ext (by omega)
    · intro y hy
      obtain ⟨g,p⟩ := memY.mp hy
      let x (k : Fin 9) := if k ∈ s then (y k).castSucc else Fin.last (n+1)
      have e : lev x (n+1) = s := by
        ext k
        by_cases hk : k ∈ s <;> simp [lev, x, hk]
        exact Nat.le_of_lt_succ (y k).isLt
      have d : down x = y := by
        funext k
        apply Fin.ext
        have z : (y k).val < n → k ∈ s := fun u => g (by simp [lev,u])
        by_cases hk : k ∈ s <;> simp [x,down,hk] at z ⊢ <;> omega
      refine ⟨x,mem_filter.mpr ⟨memY.mpr ⟨e ▸ ?_,?_⟩,e⟩,d⟩
      · exact mem_powerset.mp h
      · intro v hv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
        · rw [← low x (by omega : v ≤ n),d]
          exact p _ hv
        · rwa [e]

/-- The order statistic behind the window condition. -/
private theorem ord (f : Fin 6 → ℕ) (v : ℕ) : (∃ S ∈ (univ : Finset (Fin 6)).powersetCard 3, (∀ t ∈ S, f t ≤ v) ∧ (∃ t ∈ S, f t = v) ∧
    (∀ t ∉ S, v ≤ f t) ∧ ∃ t ∉ S, f t = v) ↔ (univ.filter (f · < v)).card < 3 ∧ 3 < (univ.filter (f · < v + 1)).card := by
  constructor
  · rintro ⟨S, hS, h1, ⟨a, ha, ea⟩, h2, b, hb, eb⟩
    rw [← (mem_powersetCard.1 hS).2]
    refine ⟨card_lt_card ⟨fun t ht => ?_, fun h => ?_⟩, card_lt_card ⟨fun t ht => ?_, fun h => hb (h ?_)⟩⟩
    · by_contra g
      have := h2 t g
      simp at ht
      omega
    · have := h ha
      simp at this
      omega
    · simpa [Nat.lt_succ_iff] using h1 t ht
    · simp [eb]
  · rintro ⟨h1, h2⟩
    obtain ⟨S, a, b, e⟩ := exists_subsuperset_card_eq
      (monotone_filter_right _ fun t _ (h : f t < v) => show f t < v + 1 by omega) h1.le h2.le
    have b' (t) (ht : t ∈ S) : f t ≤ v := by simpa [Nat.lt_succ_iff] using b ht
    have a' (t) (ht : t ∉ S) : v ≤ f t := by
      by_contra g
      exact ht (a (by simpa using g))
    refine ⟨S, mem_powersetCard.2 ⟨subset_univ _, e⟩, b', ?_, a', ?_⟩
    · by_contra! g
      exact absurd (card_le_card (s := S) (t := univ.filter (f · < v)) fun t ht => by simpa using lt_of_le_of_ne (b' t ht) (g t ht)) (by omega)
    · by_contra! g
      refine absurd (card_le_card (s := univ.filter (f · < v + 1)) (t := S) fun t ht => ?_) (e ▸ h2).not_ge
      by_contra q
      have := a' t q
      have := g t q
      simp at ht
      omega

private theorem good_iff (n : ℕ) (x : Fin 9 → Fin (n + 1)) :
    good x = true ↔ ∀ v < n + 1, ok (lev x v) := by
  have cc (i v) (hi : i < 4) : c i (lev x v) = (univ.filter fun t : Fin 6 => get x (i + t) < v).card := by
    unfold c
    refine congrArg Finset.card (filter_congr fun t _ => ?_)
    have h : i + t < 9 := by omega
    simp [OMA.S_oeis_a250340.get, h, lev, Nat.mod_eq_of_lt h]
  simp only [good,decide_eq_true_iff,ok]
  rw [forall₂_comm]
  refine forall₂_congr fun i hi => ?_
  simp_rw [cc i _ hi]
  let f (t : Fin 6) := get x (i+t)
  let d (v : ℕ) := (univ.filter (f · < v)).card
  have mono : Monotone d := fun _ _ h =>
    card_le_card (monotone_filter_right _ fun _ _ h' => lt_of_lt_of_le h' h)
  constructor
  · rintro ⟨S,hS,u,_,hu⟩ v _
    have e : d u < 3 ∧ 3 < d (u+1) := (ord f u).mp ⟨S,hS,hu⟩
    rcases le_or_gt v u with g|g
    · exact ((mono g).trans_lt e.1).ne
    · exact (e.2.trans_le (mono g)).ne'
  · intro h
    change ∀ v < n+1, d v ≠ 3 at h
    have top : d (n+1) = 6 := by
      unfold d
      rw [filter_true_of_mem,card_univ,Fintype.card_fin]
      intro t _
      unfold f OMA.S_oeis_a250340.get
      split <;> omega
    have ex : ∃ v, 3 < d v := ⟨n+1,by omega⟩
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun e => by
      have := Nat.find_spec ex
      simp [e,d] at this
    have h1 := Nat.find_min ex (m := u) (by omega)
    have h2 := Nat.find_spec ex
    have h3 : Nat.find ex ≤ n+1 := Nat.find_min' ex (by omega)
    rw [hu] at h2 h3
    have := h u (by omega)
    obtain ⟨S,hS,e⟩ := (ord f u).mpr (show d u < 3 ∧ 3 < d (u+1) from ⟨by omega,h2⟩)
    exact ⟨S,hS,u,by omega,e⟩

private theorem a_eq (n : ℕ) : a n = F n univ := by
  rw [a, ← countY]
  simp [Y, good_iff]

set_option maxHeartbeats 2000000 in
private theorem rec (n : ℕ) (t : R) : (F (n + 9) t - 9 * F (n + 8) t + 36 * F (n + 7) t - 84 * F (n + 6) t + 126 * F (n + 5) t - 126 * F (n + 4) t + 84 * F (n + 3) t - 36 * F (n + 2) t + 9 * F (n + 1) t - F n t : ℤ) = 0 := by
  induction n generalizing t with
  | zero => revert t; decide +kernel
  | succ n ih =>
    simp only [add_right_comm n 1, F_succ _ t, Nat.cast_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_eq_zero fun s hs => ?_
    exact ih s

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a250340.main := by
  constructor
  · ring_nf
    ext n
    have x (φ : PowerSeries ℚ) : coeff n (φ * X) = if 1 ≤ n then coeff (n - 1) φ else 0 := by
      simpa using coeff_mul_X_pow' φ 1 n
    simp [← map_ofNat C,x,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_eq]
    by_cases h : n < 10
    · norm_cast
      clear x
      revert n
      decide +kernel
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
      have e := rec (m+1) univ
      qify at e
      simp only [Nat.add_assoc, Nat.reduceAdd] at e
      simp (disch := omega) only [if_pos,if_neg,Nat.reduceSubDiff]
      linear_combination e
  · intro n h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have e := rec (m+1) univ
    qify at e
    simp only [a_eq, Nat.add_assoc, Nat.reduceSubDiff, Nat.reduceAdd,Int.cast_natCast] at e ⊢
    linear_combination e
