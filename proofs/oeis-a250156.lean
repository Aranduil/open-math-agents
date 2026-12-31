import OMAStatements.S_oeis_a250156


/-!
A250156: arrays x of length 8 with entries 0..n, where every window of 7 consecutive terms has 2 terms whose
maximum is the minimum of the other 5. Only the level sets, the positions where x is below v, matter: such a
split exists exactly when some level set has fewer than 2 positions in the window and the next one more than
2 (ord). So the arrays are counted by chains of sets of positions (F, card_Y), one step for each value. The count
is linear in the previous one, so the recurrence only needs a finite check at the start of the chain (rec), and
the generating function follows from it.

Adapted from the existing level-set proof. Apache License 2.0.
-/

open OMA.S_oeis_a250156 PowerSeries Finset

private def c (i s : ℕ) : ℕ := (univ.filter fun t : Fin 7 => s.testBit (i + t)).card

/-- The condition on two consecutive level sets. -/
private def ok (s t : ℕ) : Prop := ∀ i < 2, c i s ≠ 2

private instance (s t : ℕ) : Decidable (ok s t) := by
  unfold ok
  infer_instance

-- Sum over all masks and test containment by bitwise intersection.
private noncomputable def tot (n : ℕ) (f : ℕ → ℕ) : ℕ := n.rec 0 fun i a => Nat.add a (f i)

private noncomputable def F (n : ℕ) : ℕ → ℕ :=
  n.rec (fun t => if t = 0 then 1 else 0) fun _ f t =>
    tot (2^8) fun s => if s &&& t = s then if ok s t then f s else 0 else 0

private theorem F_succ (k : ℕ) (hk : k = 8) (n t : ℕ) : F (n+1) t =
    ∑ s ∈ range (2^k), if ∀ i < k, s.testBit i → t.testBit i then if ok s t then F n s else 0 else 0 := by
  have g (m : ℕ) (f : ℕ → ℕ) : tot m f = ∑ i ∈ range m, f i := by
    induction m with
    | zero => simp [tot]
    | succ m ih => rw [sum_range_succ,← ih]; rfl
  subst k
  rw [show F (n+1) t = tot (2^8) (fun s => if s &&& t = s then if ok s t then F n s else 0 else 0) from rfl,g]
  refine sum_congr rfl fun s hs => if_congr ?_ rfl rfl
  constructor
  · intro h i _ e
    have := congrArg (Nat.testBit · i) h
    simpa [e] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases u : i < 8
    · cases a : s.testBit i
      · rfl
      · simp [h i u a]
    · simp [Nat.testBit_lt_two_pow ((mem_range.1 hs).trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 u)))]

/-- The positions where x is below v. -/
private def lev (x : Fin 8 → ℕ) (v : ℕ) : ℕ := Nat.ofBits fun k => decide (x k < v)

private theorem lev_bit (x : Fin 8 → ℕ) (v : ℕ) (k : Fin 8) : (lev x v).testBit k = decide (x k < v) :=
  Nat.testBit_ofBits_lt _ _ k.2

private theorem ext {s t : ℕ} (hs : s < 2 ^ 8) (ht : t < 2 ^ 8) (h : ∀ k : Fin 8, s.testBit k = t.testBit k) : s = t :=
  Nat.eq_of_testBit_eq fun i => if hi : i < 8 then h ⟨i, hi⟩ else by
    have := Nat.pow_le_pow_right two_pos (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow (hs.trans_le this), Nat.testBit_lt_two_pow (ht.trans_le this)]

private def Y (n t : ℕ) : Finset (Fin 8 → ℕ) :=
  (Fintype.piFinset fun _ => range (n+1)).filter fun x =>
    lev x n = t ∧ ∀ i < n, ok (lev x i) (lev x (i+1))

private theorem mem (x : Fin 8 → ℕ) (n t : ℕ) : x ∈ Y n t ↔
    (∀ k, x k ≤ n) ∧ lev x n = t ∧ ∀ i < n, ok (lev x i) (lev x (i+1)) := by
  simp [Y,Nat.lt_succ_iff]

private theorem lt (x : Fin 8 → ℕ) (v : ℕ) : lev x v < 2 ^ 8 := Nat.ofBits_lt_two_pow _

-- On a fiber with fixed last two masks, truncation at n is bijective.
private theorem card_Y (n t : ℕ) (ht : t < 2 ^ 8) : (Y n t).card = F n t := by
  induction n generalizing t with
  | zero =>
    have e (x : Fin 8 → ℕ) : lev x 0 = 0 :=
      Nat.eq_of_testBit_eq fun i => by simp [lev,Nat.testBit_ofBits]
    change _ = if t=0 then 1 else 0
    split
    · subst t
      exact card_eq_one.mpr ⟨0, Finset.ext fun x => by simp [mem,e,funext_iff]⟩
    · apply card_eq_zero.mpr
      exact eq_empty_of_forall_notMem fun x h => by simp_all [mem]
  | succ n ih =>
    rw [F_succ _ rfl,card_eq_sum_card_fiberwise (f := fun x => lev x n)
      (t := range (2^8)) fun x _ => mem_range.mpr (lt _ _)]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    have sub {x} (hx : x ∈ Y (n+1) t) (e : lev x n = s) :
        (∀ k < 8, s.testBit k → t.testBit k) ∧ ok s t := by
      obtain ⟨_,a,b⟩ := (mem _ _ _).mp hx
      rw [← e,← a]
      refine ⟨fun k hk => ?_, b n (by omega)⟩
      rw [lev_bit _ _ ⟨k,hk⟩,lev_bit _ _ ⟨k,hk⟩]
      simp
      omega
    split_ifs with h o
    · rw [← ih s hs]
      let f := fun (x : Fin 8 → ℕ) k => min (x k) n
      have L (x : Fin 8 → ℕ) (i : ℕ) (hi : i ≤ n) : lev (f x) i = lev x i := by
        refine ext (lt _ _) (lt _ _) fun k => ?_
        rw [lev_bit,lev_bit,decide_eq_decide]
        unfold f
        omega
      refine card_nbij f ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx,e⟩ := mem_filter.mp hx
        refine (mem _ _ _).mpr ⟨fun k => min_le_right _ _, (L x n le_rfl).trans e, fun i hi => ?_⟩
        rw [L _ _ hi.le,L _ _ hi]
        exact ((mem _ _ _).mp hx).2.2 i (by omega)
      · intro x hx y hy e
        obtain ⟨a,b,_⟩ := (mem _ _ _).mp (mem_filter.mp hx).1
        obtain ⟨c,d,_⟩ := (mem _ _ _).mp (mem_filter.mp hy).1
        funext k
        have p := congrArg (Nat.testBit · k) (b.trans d.symm)
        rw [lev_bit,lev_bit,decide_eq_decide] at p
        have u := congrFun e k
        unfold f at u
        specialize a k
        specialize c k
        omega
      · intro y hy
        obtain ⟨a,b,d⟩ := (mem _ _ _).mp hy
        let x (k : Fin 8) := if t.testBit k then y k else n+1
        have u : f x = y := by
          funext k
          have p := h k k.2
          rw [← b,lev_bit] at p
          specialize a k
          simp [f,x] at *
          split <;> grind
        have g (i) (hi : i ≤ n) : lev x i = lev y i := by rw [← L x i hi,u]
        have top : lev x (n+1) = t := by
          refine ext (lt _ _) ht fun k => ?_
          rw [lev_bit]
          specialize a k
          cases e : t.testBit k <;> simp [x,e] <;> omega
        refine ⟨x,mem_filter.mpr ⟨(mem _ _ _).mpr ⟨?_,top,?_⟩,(g n le_rfl).trans b⟩,u⟩
        · intro k
          unfold x
          specialize a k
          split <;> omega
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
          · rw [g _ hi.le,g _ hi]
            exact d i hi
          · rwa [g _ le_rfl,b,top]
    · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx e => o (sub hx e).2)
    · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx e => h (sub hx e).1)

/-- The order statistic behind the window condition. -/
private theorem ord (f : Fin 7 → ℕ) (v : ℕ) : (∃ S ∈ (univ : Finset (Fin 7)).powersetCard 2, (∀ t ∈ S, f t ≤ v) ∧ (∃ t ∈ S, f t = v) ∧
    (∀ t ∉ S, v ≤ f t) ∧ ∃ t ∉ S, f t = v) ↔ (univ.filter (f · < v)).card < 2 ∧ 2 < (univ.filter (f · < v + 1)).card := by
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

private theorem good_iff (n : ℕ) (x : Fin 8 → Fin (n + 1)) :
    good x = true ↔ ∀ v < n + 1, ok (lev (fun k => x k) v) (lev (fun k => x k) (v + 1)) := by
  have cc (i v) (hi : i < 2) : c i (lev (fun k => x k) v) = (univ.filter fun t : Fin 7 => get x (i + t) < v).card := by
    refine congrArg _ (filter_congr fun t _ => ?_)
    have h : i + t < 8 := by omega
    rw [OMA.S_oeis_a250156.get, dif_pos h, lev_bit _ v ⟨i + t, h⟩, decide_eq_true_iff]
  have w (i) (hi : i < 2) : (∃ S ∈ (univ : Finset (Fin 7)).powersetCard 2, ∃ v < n + 1, (∀ t ∈ S, get x (i + t) ≤ v) ∧
      (∃ t ∈ S, get x (i + t) = v) ∧ (∀ t ∉ S, v ≤ get x (i + t)) ∧ (∃ t ∉ S, get x (i + t) = v)) ↔
      ∃ v < n + 1, c i (lev (fun k => x k) v) < 2 ∧ 2 < c i (lev (fun k => x k) (v + 1)) := by
    simp only [cc i _ hi, ← ord]
    exact ⟨fun ⟨S, h, v, hv, r⟩ => ⟨v, hv, S, h, r⟩, fun ⟨v, hv, S, h, r⟩ => ⟨S, h, v, hv, r⟩⟩
  have mono (i) (hi : i < 2) : Monotone fun v => c i (lev (fun k => x k) v) := by
    intro a b h
    simp only [cc i _ hi]
    exact card_le_card (monotone_filter_right _ fun _ _ p => lt_of_lt_of_le p h)
  have e0 (i) : c i (lev (fun k => (x k : ℕ)) 0) = 0 := by simp [c, lev, Nat.testBit_ofBits]
  have e1 (i) (hi : i < 2) : c i (lev (fun k => (x k : ℕ)) (n + 1)) = 7 := by
    rw [cc i _ hi, filter_true_of_mem, card_univ, Fintype.card_fin]
    intro t _
    rw [OMA.S_oeis_a250156.get]
    split_ifs <;> omega
  simp only [good, decide_eq_true_iff, ok]
  constructor
  · intro h v hv i hi
    obtain ⟨u, -, h1, h2⟩ := (w i hi).1 (h i hi)
    rcases le_or_gt v u with g | g
    · exact ((mono i hi g).trans_lt h1).ne
    · exact (h2.trans_le (mono i hi g)).ne'
  · intro h i hi
    refine (w i hi).2 ?_
    let f := fun v => c i (lev (fun k => (x k : ℕ)) v)
    have top : 2 < f (n+1) := by unfold f; rw [e1 i hi]; decide
    have ne (v) (hv : v ≤ n+1) : f v ≠ 2 := by
      rcases hv.eq_or_lt with rfl|p
      · exact top.ne'
      · exact h v p i hi
    by_contra! p
    have low (v) (hv : v ≤ n+1) : f v < 2 := by
      induction v with
      | zero => unfold f; rw [e0]; decide
      | succ v ih => exact lt_of_le_of_ne (p v hv (ih (by omega))) (ne _ hv)
    exact top.not_ge (low _ le_rfl).le

private theorem full : ∀ k : Fin 8, (255 : ℕ).testBit k = true := by decide

private theorem a_eq (n : ℕ) : a n = F (n + 1) 255 := by
  rw [← card_Y _ _ (by norm_num), a]
  norm_cast
  refine card_nbij (fun x k => (x k : ℕ)) ?_ ?_ ?_
  · intro x hx
    refine (mem _ _ _).mpr ⟨fun k => (x k).2.le,ext (lt _ _) (by norm_num) (fun k => ?_), (good_iff n x).mp (by simpa using hx)⟩
    rw [lev_bit,full,decide_eq_true (x k).2]
  · exact fun x _ y _ h => funext fun k => Fin.ext (congrFun h k)
  · intro y hy
    obtain ⟨a,_,h⟩ := (mem _ _ _).mp hy
    refine ⟨fun k => ⟨y k,?_⟩,by simpa [good_iff] using h,rfl⟩
    have e := ((mem _ _ _).mp hy).2.1
    have := full k
    rwa [← e,lev_bit,decide_eq_true_iff] at this

set_option maxHeartbeats 2000000 in
private theorem rec (n t : ℕ) (ht : t < 2 ^ 8) : (F (n + 9) t - 8 * F (n + 8) t + 28 * F (n + 7) t - 56 * F (n + 6) t + 70 * F (n + 5) t - 56 * F (n + 4) t + 28 * F (n + 3) t - 8 * F (n + 2) t + F (n + 1) t : ℤ) = 0 := by
  induction n generalizing t with
  | zero => revert t; decide +kernel
  | succ n ih =>
    simp only [add_right_comm n 1, F_succ _ rfl _ t, Nat.cast_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_eq_zero fun s hs => ?_
    split_ifs
    · exact ih s (mem_range.1 hs)
    all_goals simp

private def v : List ℤ := [0, 193, 3450, 26710, 129595, 468231, 1382188, 3522460, 8028405]

private theorem v_eq : ∀ n < 9, 0 < n → (F (n + 1) 255 : ℤ) = v[n]! := by decide +kernel

private theorem a_rec (m : ℕ) : a (m + 9) = 8 * a (m + 8) - 28 * a (m + 7) + 56 * a (m + 6) - 70 * a (m + 5) + 56 * a (m + 4) - 28 * a (m + 3) + 8 * a (m + 2) - a (m + 1) := by
  have := rec (m + 1) 255 (by norm_num)
  simp only [a_eq, Nat.add_assoc, Nat.reduceAdd] at *
  linear_combination this

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a250156.main := by
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|_|_|m) <;> simp [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow, coeff_X]
    rotate_right
    · simp [a_rec m] <;> ring
    all_goals simp (disch := omega) only [a_eq, v_eq] <;> norm_num [v]
  · intro n h
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
    exact_mod_cast a_rec m
