import OMAStatements.S_oeis_a250390


/-!
A250390: arrays x of length 7 with entries 0..n, where no window of 4 consecutive terms has 2 terms whose
maximum is the minimum of the other 2. Only the level sets, the positions where x is below v, matter: such a
split exists exactly when some level set has fewer than 2 positions in the window and the next one more than
2 (ord). So the arrays are counted by chains of sets of positions (F, countY), one step for each value. The count
is linear in the previous one, so the recurrence only needs a finite check at the start of the chain (rec), and
the generating function follows from it.

It replaces a longer proof of the same statement in this repository. Apache License 2.0.
-/

open OMA.S_oeis_a250390 PowerSeries Finset

private abbrev R := Finset (Fin 7)
private def c (i : ℕ) (s : R) :=
  (univ.filter fun j : Fin 4 => (⟨(i + j.val) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) ∈ s).card
private def ok (s t : R) := ∀ i < 4, ¬(c i s < 2 ∧ 2 < c i t)
private instance (s t : R) : Decidable (ok s t) := by unfold ok; infer_instance

-- Generate subsets by deciding membership once per position.
private def Z (g : R → ℕ) (t : R) (k : ℕ) : R → ℕ :=
  k.rec g fun i f u =>
    let j : Fin 7 := ⟨i % 7, Nat.mod_lt _ (by decide)⟩
    f u + if j ∈ t then f (insert j u) else 0

private theorem Z_eq (g : R → ℕ) (t : R) (k : ℕ) (hk : k ≤ 7) (u : R) :
    Z g t k u = ∑ s ∈ (t.filter fun i => i.val < k).powerset, g (s ∪ u) := by
  induction k generalizing u with
  | zero => simp [Z]
  | succ k ih =>
    let a : Fin 7 := ⟨k % 7,Nat.mod_lt _ (by decide)⟩
    have ha : a.val = k := Nat.mod_eq_of_lt hk
    have hj (i : Fin 7) : i = a ↔ i.val = k := by rw [Fin.ext_iff,ha]
    let b := t.filter fun i => i.val < k
    have e : (t.filter fun i => i.val < k+1) = if a ∈ t then insert a b else b := by
      split <;> ext i <;> simp only [b, mem_filter, mem_insert] <;> specialize hj i <;> grind
    change Z g t k u + (if a ∈ t then Z g t k (insert a u) else 0) = _
    have hl : k ≤ 7 := by omega
    rw [e,ih hl,ih hl]
    split
    · rw [sum_powerset_insert (show a ∉ b by simp [b,ha])]
      simp [b,union_insert,insert_union]
    · simp [b]

private noncomputable def F (n : ℕ) : R → ℕ :=
  n.rec (motive := fun _ => R → ℕ) (fun t => if ok ∅ t then 1 else 0)
    (fun _ g t => Z (fun s => if ok s t then g s else 0) t 7 ∅)

private theorem F_succ (n : ℕ) (t : R) : F (n+1) t = ∑ s ∈ t.powerset.filter (ok · t), F n s := by
  change Z (fun s => if ok s t then F n s else 0) t 7 ∅ = _
  rw [Z_eq _ _ _ le_rfl, filter_true_of_mem (fun i _ => i.isLt)]
  simp [sum_filter]

-- The level v consists of the coordinates strictly below v.
private def lev {m : ℕ} (x : Fin 7 → Fin m) (v : ℕ) : R :=
  univ.filter (fun k => (x k).val < v)

private def Y (n : ℕ) (t : R) :=
  univ.filter fun x : Fin 7 → Fin (n+1) => lev x n ⊆ t ∧ ok (lev x n) t ∧ ∀ v < n, ok (lev x v) (lev x (v+1))

private lemma memY {n : ℕ} {t : R} {x : Fin 7 → Fin (n+1)} :
    x ∈ Y n t ↔ lev x n ⊆ t ∧ ok (lev x n) t ∧ ∀ v < n, ok (lev x v) (lev x (v+1)) := by simp [Y]

private theorem countY (n : ℕ) (t : R) : #(Y n t) = F n t := by
  induction n generalizing t with
  | zero =>
    by_cases h : ok ∅ t <;> simp [Y, lev, F, h]
  | succ n ih =>
    rw [F_succ, card_eq_sum_card_fiberwise (f := fun x => lev x (n+1))
      (t := t.powerset.filter (ok · t)) fun x hx => by
        obtain ⟨h,p⟩ := memY.mp hx
        exact mem_filter.mpr ⟨mem_powerset.mpr h,p.1⟩]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨h,o⟩ := mem_filter.mp hs
    rw [← ih s]
    let down (x : Fin 7 → Fin (n+2)) (k : Fin 7) : Fin (n+1) := ⟨min (x k).val n,by omega⟩
    have low (x) {v : ℕ} (hv : v ≤ n) : lev (down x) v = lev x v := by
      ext k
      simp [lev,down]
      omega
    refine card_bij (fun x _ => down x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨g,rfl⟩ := mem_filter.mp hx
      refine memY.mpr ⟨?_,?_,fun v hv => ?_⟩
      · rw [low x le_rfl]
        exact monotone_filter_right _ fun _ _ e => Nat.lt_succ_of_lt e
      · rw [low x le_rfl]
        exact (memY.mp g).2.2 _ (by omega)
      · rw [low x hv.le, low x hv]
        exact (memY.mp g).2.2 _ (by omega)
    · intro x hx y hy q
      have e := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      funext k
      have w := congrArg Fin.val (congrFun q k)
      have z := Finset.ext_iff.mp e k
      simp [lev,down] at w z
      exact Fin.ext (by omega)
    · intro y hy
      obtain ⟨g,q,p⟩ := memY.mp hy
      let x (k : Fin 7) := if k ∈ s then (y k).castSucc else Fin.last (n+1)
      have e : lev x (n+1) = s := by
        ext k
        by_cases hk : k ∈ s <;> simp [lev, x, hk]
        exact Nat.le_of_lt_succ (y k).isLt
      have d : down x = y := by
        funext k
        apply Fin.ext
        have z : (y k).val < n → k ∈ s := fun u => g (by simp [lev,u])
        by_cases hk : k ∈ s <;> simp [x,down,hk] at z ⊢ <;> omega
      refine ⟨x,mem_filter.mpr ⟨memY.mpr ⟨e ▸ ?_,by rwa [e],?_⟩,e⟩,d⟩
      · exact mem_powerset.mp h
      · intro v hv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
        · rw [← low x hv.le, ← low x hv,d]
          exact p _ hv
        · rw [← low x le_rfl,d,e]
          exact q

/-- The order statistic behind the window condition. -/
private theorem ord (f : Fin 4 → ℕ) (v : ℕ) : (∃ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, (∀ t ∈ S, f t ≤ v) ∧ (∃ t ∈ S, f t = v) ∧
    (∀ t ∉ S, v ≤ f t) ∧ ∃ t ∉ S, f t = v) ↔ (Finset.univ.filter (f · < v)).card < 2 ∧ 2 < (Finset.univ.filter (f · < v + 1)).card := by
  constructor
  · rintro ⟨S, hS, h1, ⟨a, ha, ea⟩, h2, b, hb, eb⟩
    rw [← (Finset.mem_powersetCard.1 hS).2]
    refine ⟨Finset.card_lt_card ⟨fun t ht => ?_, fun h => ?_⟩, Finset.card_lt_card ⟨fun t ht => ?_, fun h => hb (h ?_)⟩⟩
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
    obtain ⟨S, a, b, e⟩ := Finset.exists_subsuperset_card_eq
      (Finset.monotone_filter_right _ fun t _ (h : f t < v) => show f t < v + 1 by omega) h1.le h2.le
    have b' (t) (ht : t ∈ S) : f t ≤ v := by simpa [Nat.lt_succ_iff] using b ht
    have a' (t) (ht : t ∉ S) : v ≤ f t := by
      by_contra g
      exact ht (a (by simpa using g))
    refine ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, e⟩, b', ?_, a', ?_⟩
    · by_contra! g
      exact absurd (Finset.card_le_card (s := S) (t := Finset.univ.filter (f · < v)) fun t ht => by simpa using lt_of_le_of_ne (b' t ht) (g t ht)) (by omega)
    · by_contra! g
      refine absurd (Finset.card_le_card (s := Finset.univ.filter (f · < v + 1)) (t := S) fun t ht => ?_) (e ▸ h2).not_ge
      by_contra q
      have := a' t q
      have := g t q
      simp at ht
      omega

private theorem good_iff (n : ℕ) (x : Fin 7 → Fin (n + 1)) :
    good x = true ↔ ∀ v < n + 1, ok (lev x v) (lev x (v + 1)) := by
  have cc (i v) (hi : i < 4) : c i (lev x v) = (Finset.univ.filter fun t : Fin 4 => get x (i + t) < v).card := by
    unfold c
    refine congrArg Finset.card (Finset.filter_congr fun t _ => ?_)
    have h : i + t < 7 := by omega
    simp [OMA.S_oeis_a250390.get, h, lev, Nat.mod_eq_of_lt h]
  have w (i) (hi : i < 4) : (∃ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∃ v < n + 1, (∀ t ∈ S, get x (i + t) ≤ v) ∧
      (∃ t ∈ S, get x (i + t) = v) ∧ (∀ t ∉ S, v ≤ get x (i + t)) ∧ (∃ t ∉ S, get x (i + t) = v)) ↔
      ∃ v < n + 1, c i (lev x v) < 2 ∧ 2 < c i (lev x (v + 1)) := by
    simp only [cc i _ hi, ← ord]
    exact ⟨fun ⟨S, h, v, hv, r⟩ => ⟨v, hv, S, h, r⟩, fun ⟨v, hv, S, h, r⟩ => ⟨S, h, v, hv, r⟩⟩
  simp only [good, decide_eq_true_iff, ok]
  exact ⟨fun h v hv i hi q => h i hi ((w i hi).2 ⟨v, hv, q⟩), fun h i hi q => by
    obtain ⟨v, hv, q⟩ := (w i hi).1 q
    exact h v hv i hi q⟩

private theorem a_eq (n : ℕ) : a n = F n univ := by
  have e (x : Fin 7 → Fin (n+1)) : lev x (n+1) = univ := by
    ext k
    simp only [lev,mem_filter,mem_univ,true_and,iff_true]
    exact (x k).isLt
  rw [a, ← countY]
  simp only [Y, good_iff,Nat.forall_lt_succ_right,e,subset_univ,true_and,and_comm]

set_option maxHeartbeats 2000000 in
private theorem rec (n : ℕ) (t : R) : (F (n + 8) t - 8 * F (n + 7) t + 28 * F (n + 6) t - 56 * F (n + 5) t + 70 * F (n + 4) t - 56 * F (n + 3) t + 28 * F (n + 2) t - 8 * F (n + 1) t + F n t : ℤ) = 0 := by
  induction n generalizing t with
  | zero => revert t; decide +kernel
  | succ n ih =>
    simp only [add_right_comm n 1, F_succ _ t, Nat.cast_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_eq_zero fun s hs => ?_
    exact ih s

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a250390.main := by
  constructor
  · ring_nf
    ext n
    have x (φ : PowerSeries ℚ) : coeff n (φ * X) = if 1 ≤ n then coeff (n - 1) φ else 0 := by
      simpa using coeff_mul_X_pow' φ 1 n
    simp [← map_ofNat C,x,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_eq]
    by_cases h : n < 9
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
