import OMAStatements.S_mo_369168_c2

open OMA.S_mo_369168_c2

private theorem connected {n : ℕ} {E : Finset (Fin n × Fin n)}
    (h : ∀ a b, ∃ x y, (a = x ∨ (a,x) ∈ E) ∧
      (x = y ∨ (x,y) ∈ E) ∧ (y = b ∨ (y,b) ∈ E)) : StronglyConnected E := by
  have step (a b : Fin n) (hab : a = b ∨ (a,b) ∈ E) :
      Relation.ReflTransGen (fun u v => (u,v) ∈ E) a b := by
    rcases hab with rfl | hab
    · exact .refl
    · exact .single hab
  intro a b
  obtain ⟨x,y,hax,hxy,hyb⟩ := h a b
  exact ((step _ _ hax).trans (step _ _ hxy)).trans (step _ _ hyb)

private theorem degree6 (E : Finset (Fin 6 × Fin 6))
    (h : ∀ i : Fin 2,
      (i.val + 2 ≤ dPlus E (i.val + 1) ∨ 5 - i.val ≤ dMinus E (5 - i.val)) ∧
      (i.val + 2 ≤ dMinus E (i.val + 1) ∨ 5 - i.val ≤ dPlus E (5 - i.val))) :
    NashWilliamsCondition E := by
  intro i hi hi'
  have hh := h ⟨i - 1, by omega⟩
  have ha : i - 1 + 2 = i + 1 := by omega
  have hb : i - 1 + 1 = i := by omega
  have hc : 5 - (i - 1) = 6 - i := by omega
  simpa only [ha,hb,hc] using hh

private theorem noCycle {n : ℕ} {E : Finset (Fin n × Fin n)}
    (h : ∀ f : Equiv.Perm (Fin n), ¬ ∀ i : Fin n, (f i, f (finRotate n i)) ∈ E) :
    ¬ HasHamiltonCycle E := by
  rintro ⟨f,hf,he⟩
  exact h (Equiv.ofBijective f hf) he

-- The seven-vertex graph and the family below use Peter Graham's construction,
-- Hexagon 2611.00844v1, Sections 2.1 and 2.3.
private def g7 : Finset (Fin 7 × Fin 7) :=
  {(0,1),(0,4),(1,3),(1,4),(2,1),(2,3),(2,4),(2,5),(2,6),
   (3,0),(3,1),(3,2),(3,4),(3,5),(3,6),(4,0),(4,1),(4,3),(4,5),
   (5,1),(5,3),(6,1),(6,2),(6,3),(6,4),(6,5)}

private def noWalk (start last : Fin 7) (seen : Finset (Fin 7)) : ℕ → Bool
  | 0 => decide ((last,start) ∉ g7)
  | k+1 => (List.finRange 7).all fun v =>
      decide (v ∈ seen ∨ (last,v) ∉ g7) || noWalk start v (insert v seen) k

private theorem walkStep {start last v : Fin 7} {seen : Finset (Fin 7)} {k : ℕ}
    (h : noWalk start last seen (k+1) = true)
    (he : (last,v) ∈ g7) (hv : v ∉ seen) :
    noWalk start v (insert v seen) k = true := by
  rw [noWalk, List.all_eq_true] at h
  simpa [he,hv] using h v (List.mem_finRange v)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem no7 : ¬ HasHamiltonCycle g7 := by
  rintro ⟨f,hf,he⟩
  have edge (i : Fin 7) : (f i, f (i+1)) ∈ g7 := by simpa using he i
  have ne (i j : Fin 7) (h : i ≠ j) : f i ≠ f j := fun h' => h (hf.1 h')
  have h0 : ∀ v, noWalk v v {v} 6 = true := by decide
  have h1 := walkStep (h0 (f 0)) (show (f 0,f 1) ∈ g7 from edge 0)
    (by simp [ne _ _ (by decide : (1 : Fin 7) ≠ 0)])
  have h2 := walkStep h1 (show (f 1,f 2) ∈ g7 from edge 1)
    (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne _ _ (by decide),ne _ _ (by decide)⟩)
  have h3 := walkStep h2 (show (f 2,f 3) ∈ g7 from edge 2)
    (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide)⟩)
  have h4 := walkStep h3 (show (f 3,f 4) ∈ g7 from edge 3)
    (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide)⟩)
  have h5 := walkStep h4 (show (f 4,f 5) ∈ g7 from edge 4)
    (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide)⟩)
  have h6 := walkStep h5 (show (f 5,f 6) ∈ g7 from edge 5)
    (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide)⟩)
  exact (of_decide_eq_true h6) (show (f 6,f 0) ∈ g7 from edge 6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem c7 : IsCounterexample g7 := by
  refine ⟨by decide, by decide, connected (by decide), ?_, no7⟩
  have ho : outSeq g7 = [2,2,2,4,5,5,6] := by decide
  have hi : inSeq g7 = [2,2,2,4,5,5,6] := by decide
  intro i h h'
  have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl <;> simp [dPlus, dMinus, ho, hi]

private def family (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun (a,b) =>
    a.val ≠ b.val ∧ (a.val = 0 ∨ 5 ≤ a.val ∨
      (2 ≤ a.val ∧ 2 ≤ b.val ∧ b.val ≤ 4) ∨
      (a.val = 1 ∧ (b.val = 0 ∨ b.val = 2)) ∨ (a.val = 2 ∧ b.val = 0))

private theorem arc {n : ℕ} {a b : Fin n} :
    (a,b) ∈ family n ↔
    a.val ≠ b.val ∧ (a.val = 0 ∨ 5 ≤ a.val ∨
      (2 ≤ a.val ∧ 2 ≤ b.val ∧ b.val ≤ 4) ∨
      (a.val = 1 ∧ (b.val = 0 ∨ b.val = 2)) ∨ (a.val = 2 ∧ b.val = 0)) := by
  simp [family]

private theorem seqLower {n j k : ℕ} (d : Fin n → ℕ) (B : Finset (Fin n))
    (hj : 1 ≤ j) (hjn : j ≤ n) (hB : B.card < j)
    (hd : ∀ v ∉ B, k ≤ d v) :
    k ≤ (List.insertionSort (· ≤ ·) ((List.finRange n).map d)).getD (j-1) 0 := by
  let l := List.insertionSort (· ≤ ·) ((List.finRange n).map d)
  have hl : l.length = n := by simp [l]
  have hidx : j - 1 < l.length := by omega
  change k ≤ l.getD (j-1) 0
  rw [List.getD, List.getElem?_eq_getElem hidx]
  simp only [Option.getD_some]
  by_contra! h
  let P := fun x : ℕ => decide (x < k)
  have hc : l.countP P ≤ B.card := by
    rw [(List.perm_insertionSort (· ≤ ·) _).countP_eq, List.countP_map]
    change (List.finRange n).countP (fun v => decide (d v < k)) ≤ B.card
    rw [← (List.nodup_finRange n).card_eq_countP (P := fun v => d v < k),
      List.toFinset_finRange]
    apply Finset.card_le_card
    intro v hv
    by_contra hv'
    exact (Nat.not_lt_of_ge (hd v hv')) (Finset.mem_filter.mp hv).2
  have ht : (l.take j).filter P = l.take j := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨m,hm,rfl⟩ := List.mem_iff_getElem.mp hx
    have hm' : m < l.length := by simp at hm; omega
    have hmj : m ≤ j - 1 := by simp at hm; omega
    rw [List.getElem_take]
    have hsort : l.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
    exact decide_eq_true (lt_of_le_of_lt
      (hsort.rel_get_of_le (a := ⟨m,hm'⟩) (b := ⟨j-1,hidx⟩) hmj) h)
  rw [List.countP_eq_length_filter] at hc
  have hlen := ((List.take_sublist j l).filter P).length_le
  rw [ht, List.length_take, hl, min_eq_left hjn] at hlen
  omega

private theorem cardExcept {n : ℕ} (S : Finset (Fin n)) (p : Fin n → Prop)
    [DecidablePred p] (h : ∀ v ∉ S, p v) :
    n - S.card ≤ (Finset.univ.filter p).card := by
  have hc : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin]
  rw [← hc]
  exact Finset.card_le_card fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h v (Finset.mem_sdiff.mp hv).2⟩

private theorem cFamily (n : ℕ) (hn : 8 ≤ n) : IsCounterexample (family n) := by
  let w : Fin n := ⟨0, by omega⟩
  let s : Fin n := ⟨1, by omega⟩
  let t : Fin n := ⟨2, by omega⟩
  let a : Fin n := ⟨3, by omega⟩
  let b : Fin n := ⟨4, by omega⟩
  have hw : w.val = 0 := rfl
  have hs : s.val = 1 := rfl
  have ht : t.val = 2 := rfl
  have ha : a.val = 3 := rfl
  have hb : b.val = 4 := rfl
  refine ⟨by omega, fun v hv => (arc.mp hv).1 rfl, ?_, ?_, ?_⟩
  · apply connected
    intro u v
    have hv : w = v ∨ (w,v) ∈ family n := by
      by_cases hEq : w.val = v.val
      · exact Or.inl (Fin.ext hEq)
      · exact Or.inr (arc.mpr (by omega))
    by_cases hu : u.val = 3 ∨ u.val = 4
    · exact ⟨t,w,Or.inr (arc.mpr (by omega)),Or.inr (arc.mpr (by omega)),hv⟩
    · refine ⟨w,w,?_,Or.inl rfl,hv⟩
      by_cases hEq : u.val = w.val
      · exact Or.inl (Fin.ext hEq)
      · exact Or.inr (arc.mpr (by omega))
  · let L : Finset (Fin n) := {s,t,a,b}
    have hcL : L.card = 4 := by
      simp [L, Finset.card_insert_of_notMem, Fin.ext_iff, hs, ht, ha, hb]
    have outHigh (v : Fin n) (hv : v ∉ L) : n - 1 ≤ outDeg (family n) v := by
      simp only [L, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hs, ht, ha, hb] at hv
      unfold outDeg
      simpa using cardExcept {v} (fun u => (v,u) ∈ family n) (by
        intro u hu
        simp only [Finset.mem_singleton, Fin.ext_iff] at hu
        exact arc.mpr (by omega))
    have outTwo (v x y : Fin n) (hxy : x ≠ y)
        (hx : (v,x) ∈ family n) (hy : (v,y) ∈ family n) :
        2 ≤ outDeg (family n) v := by
      unfold outDeg
      have hsub : ({x,y} : Finset (Fin n)) ⊆
          Finset.univ.filter (fun u => (v,u) ∈ family n) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> simp [hx,hy]
      simpa [Finset.card_insert_of_notMem, hxy] using Finset.card_le_card hsub
    have outMin (v : Fin n) : 2 ≤ outDeg (family n) v := by
      by_cases hv : v ∈ L
      · simp only [L, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact outTwo _ w t (by simp [Fin.ext_iff, hw, ht]) (arc.mpr (by omega)) (arc.mpr (by omega))
        · exact outTwo _ a b (by simp [Fin.ext_iff, ha, hb]) (arc.mpr (by omega)) (arc.mpr (by omega))
        · exact outTwo _ t b (by simp [Fin.ext_iff, ht, hb]) (arc.mpr (by omega)) (arc.mpr (by omega))
        · exact outTwo _ t a (by simp [Fin.ext_iff, ht, ha]) (arc.mpr (by omega)) (arc.mpr (by omega))
      · have := outHigh v hv
        omega
    have iT : n - 1 ≤ inDeg (family n) t := by
      unfold inDeg
      simpa using cardExcept {t} (fun u => (u,t) ∈ family n) (by
        intro u hu
        simp only [Finset.mem_singleton, Fin.ext_iff, ht] at hu
        exact arc.mpr (by omega))
    have iAB (v : Fin n) (hv : v.val = 3 ∨ v.val = 4) :
        n - 2 ≤ inDeg (family n) v := by
      unfold inDeg
      have hcard : ({s,v} : Finset (Fin n)).card = 2 := by
        have hne : s ≠ v := by simp [Fin.ext_iff]; omega
        simp [Finset.card_insert_of_notMem, hne]
      rw [← hcard]
      apply cardExcept
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hs] at hu
      exact arc.mpr (by omega)
    have iW : n - 3 ≤ inDeg (family n) w := by
      unfold inDeg
      have hcard : ({w,a,b} : Finset (Fin n)).card = 3 := by
        simp [Finset.card_insert_of_notMem, Fin.ext_iff, hw, ha, hb]
      rw [← hcard]
      apply cardExcept
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hw, ha, hb] at hu
      exact arc.mpr (by omega)
    have iS : n - 4 ≤ inDeg (family n) s := by
      unfold inDeg
      rw [← hcL]
      apply cardExcept
      intro u hu
      simp only [L, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hs, ht, ha, hb] at hu
      exact arc.mpr (by omega)
    have outIndex (j : ℕ) (hj : 4 < j) (hjn : j ≤ n) :
        n - 1 ≤ dPlus (family n) j :=
      seqLower _ L (by omega) hjn (hcL ▸ hj) outHigh
    have inIndex (j : ℕ) (G : Finset (Fin n)) (hG : j < G.card)
        (hj : j < n) (h : ∀ v ∈ G, n-j ≤ inDeg (family n) v) :
        n-j ≤ dMinus (family n) (n-j) := by
      apply seqLower _ (Finset.univ \ G) (by omega) (by omega)
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ G), Finset.card_fin]
        omega
      · simpa using h
    intro i hi hi'
    constructor
    · rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 4 < i by omega) with
        rfl | rfl | rfl | rfl | hgt
      · exact Or.inl (seqLower _ ∅ (by omega) (by omega) (by simp) (fun v _ => outMin v))
      · right
        apply inIndex 2 {t,a,b} (by simp [Finset.card_insert_of_notMem, Fin.ext_iff, ht, ha, hb]) (by omega)
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · omega
        all_goals exact iAB _ (by omega)
      · right
        apply inIndex 3 {w,t,a,b}
          (by simp [Finset.card_insert_of_notMem, Fin.ext_iff, hw, ht, ha, hb]) (by omega)
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact iW
        · omega
        all_goals first | have := iAB a (Or.inl ha); omega | have := iAB b (Or.inr hb); omega
      · right
        apply inIndex 4 {s,w,t,a,b}
          (by simp [Finset.card_insert_of_notMem, Fin.ext_iff, hs, hw, ht, ha, hb]) (by omega)
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact iS
        · omega
        · omega
        all_goals first | have := iAB a (Or.inl ha); omega | have := iAB b (Or.inr hb); omega
      · exact Or.inl (le_trans (by omega) (outIndex i hgt (by omega)))
    · exact Or.inr (le_trans (by omega) (outIndex (n-i) (by omega) (by omega)))
  · letI : NeZero n := ⟨by omega⟩
    rintro ⟨f,hf,hcycle⟩
    let e := Equiv.ofBijective f hf
    let succ := (e.symm.trans (finRotate n)).trans e
    have hArc (v : Fin n) : (v,succ v) ∈ family n := by
      have h' : (e (e.symm v), e (finRotate n (e.symm v))) ∈ family n := hcycle (e.symm v)
      simpa [succ] using h'
    have htOut : (succ t).val = 0 := by
      by_contra h
      let k : Fin n := e.symm s - e.symm t
      have hk : (finRotate n)^[k.val] (e.symm t) = e.symm s := by
        rw [← finCycle_eq_finRotate_iterate, finCycle_apply]
        change e.symm t + (e.symm s - e.symm t) = e.symm s
        rw [add_comm, sub_add_cancel]
      have closed (j : ℕ) :
          2 ≤ (e ((finRotate n)^[j] (e.symm t))).val ∧
          (e ((finRotate n)^[j] (e.symm t))).val ≤ 4 := by
        induction j with
        | zero => simpa using (show 2 ≤ t.val ∧ t.val ≤ 4 by omega)
        | succ j ih =>
          let v := e ((finRotate n)^[j] (e.symm t))
          have hv : 2 ≤ v.val ∧ v.val ≤ 4 := ih
          have hv' := arc.mp (hArc v)
          have hne : (succ v).val ≠ 0 := by
            intro hz
            have : v.val = 2 := by omega
            have heq : v = t := Fin.ext (this.trans ht.symm)
            exact h (heq ▸ hz)
          simpa [Function.iterate_succ_apply', succ, v] using
            (show 2 ≤ (succ v).val ∧ (succ v).val ≤ 4 by omega)
      have hh := closed k.val
      rw [hk, e.apply_symm_apply] at hh
      omega
    have hsOut : (succ s).val = 2 := by
      have hh := arc.mp (hArc s)
      have hne : (succ s).val ≠ 0 := by
        intro heq
        have hst : s = t := succ.injective (Fin.ext (heq.trans htOut.symm))
        exact (by omega : s.val ≠ t.val) (congrArg Fin.val hst)
      omega
    have hOther (v : Fin n) (hv : v.val = 3 ∨ v.val = 4) : (succ v).val ≠ 2 := by
      intro heq
      have hv' := congrArg Fin.val (succ.injective (Fin.ext (heq.trans hsOut.symm)))
      omega
    have hAB : succ a = b := by
      apply Fin.ext
      have hh := arc.mp (hArc a)
      have hn' := hOther a (Or.inl ha)
      omega
    have hBA : succ b = a := by
      apply Fin.ext
      have hh := arc.mp (hArc b)
      have hn' := hOther b (Or.inr hb)
      omega
    have hrot : finRotate n (finRotate n (e.symm a)) = e.symm a := by
      have hh' : succ (succ a) = a := by rw [hAB, hBA]
      simpa [succ] using congrArg e.symm hh'
    rw [finRotate_apply, finRotate_apply, add_assoc] at hrot
    have htwo : (1 : Fin n) + 1 = 0 := add_left_cancel (hrot.trans (add_zero _).symm)
    have hv := congrArg Fin.val htwo
    simp [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega),
      Nat.mod_eq_of_lt (show 2 < n by omega)] at hv

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_369168_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, connected (by decide), degree6 _ (by decide),
      noCycle (by decide)⟩
  · exact ⟨by decide, by decide, connected (by decide), degree6 _ (by decide),
      noCycle (by decide)⟩
  · exact ⟨by decide, by decide, connected (by decide), degree6 _ (by decide),
      noCycle (by decide)⟩
  · intro n hn
    by_cases h6 : n = 6
    · subst n
      exact ⟨g1, by exact ⟨by decide, by decide, connected (by decide), degree6 _ (by decide),
        noCycle (by decide)⟩⟩
    by_cases h7 : n = 7
    · subst n
      exact ⟨g7,c7⟩
    exact ⟨family n,cFamily n (by omega)⟩
