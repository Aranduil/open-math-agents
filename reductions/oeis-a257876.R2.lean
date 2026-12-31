import OMAStatements.S_oeis_a257876

/-!
The remaining cases are positive-value coverage and the positive-step claim for
initial values below an explicit bound. For larger starts the forced initial
descent consumes a consecutive interval of negative labels. A short interval
after that descent then has enough ascents with a fresh destination for the
specified positive step.

The state invariants are adapted from perturbedmuffin's PR #193740. The indexing
lemmas and negative-step argument build on JJYYY-JJY's public desk notes. The
large-start argument is new here.
-/

namespace OMA.R_oeis_a257876_R2

open OMA.S_oeis_a257876 Finset


private theorem step_spec (A : List ℕ) (D : List ℤ) :
    ∃ v e, step (A, D) = (v :: A, e :: D) ∧ v ∉ A ∧ e ∉ D ∧ 1 ≤ v ∧ e ≠ 0 := by
  unfold step
  simp only
  set x := A.getD 0 0
  set g := Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - x) ∉ D ∧ v ∉ A) (x - 1) with hg
  by_cases hg0 : g ≠ 0
  · rw [if_pos hg0]
    have hP := Nat.findGreatest_of_ne_zero hg.symm hg0
    have hle : g ≤ x - 1 := Nat.findGreatest_le (x - 1)
    refine ⟨g, (g : ℤ) - x, rfl, hP.2.2, hP.2.1, hP.1, ?_⟩
    omega
  · rw [if_neg hg0]
    have hne : {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ x + h ∉ A}.Nonempty := by
      refine ⟨A.sum + (D.map Int.natAbs).sum + 1, by omega, ?_, ?_⟩
      · intro hmem
        have h1 : Int.natAbs ((A.sum + (D.map Int.natAbs).sum + 1 : ℕ) : ℤ) ≤
            (D.map Int.natAbs).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hmem)
        rw [Int.natAbs_natCast] at h1
        omega
      · intro hmem
        have := List.le_sum_of_mem hmem
        omega
    have hs := Nat.sInf_mem hne
    set h := sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ x + h ∉ A}
    obtain ⟨hpos, hD, hA⟩ := hs
    refine ⟨x + h, (h : ℤ), rfl, hA, hD, by omega, by omega⟩

/-- The invariant: no repetitions, lengths `k + 1`, values `≥ 1` except the start, differences
nonzero except the start. -/
private theorem inv (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    (state a1 d1 k).1.Nodup ∧ (state a1 d1 k).2.Nodup ∧ (state a1 d1 k).1.length = k + 1 ∧
      (state a1 d1 k).2.length = k + 1 ∧ (∀ v ∈ (state a1 d1 k).1, v = a1 ∨ 1 ≤ v) ∧
      (∀ e ∈ (state a1 d1 k).2, e = d1 ∨ e ≠ 0) := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    obtain ⟨v, e, hs, hv, he, hv1, he0⟩ := step_spec (state a1 d1 k).1 (state a1 d1 k).2
    have hst : state a1 d1 (k + 1) = (v :: (state a1 d1 k).1, e :: (state a1 d1 k).2) := hs
    rw [hst]
    refine ⟨List.nodup_cons.mpr ⟨hv, h1⟩, List.nodup_cons.mpr ⟨he, h2⟩, ?_, ?_, ?_, ?_⟩
    · simp [h3]
    · simp [h4]
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr hv1
      · exact h5 w hw
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr he0
      · exact h6 w hw

private theorem fst_rev_succ (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    ∃ v, (state a1 d1 (k + 1)).1.reverse = (state a1 d1 k).1.reverse ++ [v] := by
  obtain ⟨v, e, hs, -⟩ := step_spec (state a1 d1 k).1 (state a1 d1 k).2
  have hst : state a1 d1 (k + 1) = (v :: (state a1 d1 k).1, e :: (state a1 d1 k).2) := hs
  exact ⟨v, by rw [hst, List.reverse_cons]⟩

private theorem snd_rev_succ (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    ∃ e, (state a1 d1 (k + 1)).2.reverse = (state a1 d1 k).2.reverse ++ [e] := by
  obtain ⟨v, e, hs, -⟩ := step_spec (state a1 d1 k).1 (state a1 d1 k).2
  have hst : state a1 d1 (k + 1) = (v :: (state a1 d1 k).1, e :: (state a1 d1 k).2) := hs
  exact ⟨e, by rw [hst, List.reverse_cons]⟩

private theorem fst_getD_le (a1 : ℕ) (d1 : ℤ) (k K i : ℕ) (hk : k ≤ K) (h : i < k + 1) :
    (state a1 d1 K).1.reverse.getD i 0 = (state a1 d1 k).1.reverse.getD i 0 := by
  induction K with
  | zero =>
    have : k = 0 := by omega
    rw [this]
  | succ K ih =>
    rcases Nat.lt_or_ge K k with hK | hK
    · have : k = K + 1 := by omega
      rw [this]
    · obtain ⟨v, hv⟩ := fst_rev_succ a1 d1 K
      rw [hv, List.getD_append _ _ _ _
        (by rw [List.length_reverse, (inv a1 d1 K).2.2.1]; omega), ih hK]

private theorem snd_getD_le (a1 : ℕ) (d1 : ℤ) (k K i : ℕ) (hk : k ≤ K) (h : i < k + 1) :
    (state a1 d1 K).2.reverse.getD i 0 = (state a1 d1 k).2.reverse.getD i 0 := by
  induction K with
  | zero =>
    have : k = 0 := by omega
    rw [this]
  | succ K ih =>
    rcases Nat.lt_or_ge K k with hK | hK
    · have : k = K + 1 := by omega
      rw [this]
    · obtain ⟨e, he⟩ := snd_rev_succ a1 d1 K
      rw [he, List.getD_append _ _ _ _
        (by rw [List.length_reverse, (inv a1 d1 K).2.2.2.1]; omega), ih hK]

private theorem aSeq_eq (a1 : ℕ) (d1 : ℤ) (n K : ℕ) (hK : n ≤ K) :
    aSeq a1 d1 n = (state a1 d1 K).1.reverse.getD (n - 1) 0 := by
  unfold aSeq
  rw [fst_getD_le a1 d1 n K (n - 1) hK (by omega)]

private theorem dSeq_eq (a1 : ℕ) (d1 : ℤ) (n K : ℕ) (hK : n ≤ K) :
    dSeq a1 d1 n = (state a1 d1 K).2.reverse.getD (n - 1) 0 := by
  unfold dSeq
  rw [snd_getD_le a1 d1 n K (n - 1) hK (by omega)]

private theorem a_inj (a1 : ℕ) (d1 : ℤ) : Set.InjOn (aSeq a1 d1) {n : ℕ | 1 ≤ n} := by
  intro i hi j hj h
  simp only [Set.mem_ofPred_eq] at hi hj
  set K := max i j
  rw [aSeq_eq a1 d1 i K (by omega), aSeq_eq a1 d1 j K (by omega)] at h
  have hlen : (state a1 d1 K).1.reverse.length = K + 1 := by
    rw [List.length_reverse, (inv a1 d1 K).2.2.1]
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega),
    List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at h
  have := (List.Nodup.getElem_inj_iff (List.nodup_reverse.mpr (inv a1 d1 K).1)).mp h
  omega

private theorem d_inj (a1 : ℕ) (d1 : ℤ) : Set.InjOn (dSeq a1 d1) {n : ℕ | 1 ≤ n} := by
  intro i hi j hj h
  simp only [Set.mem_ofPred_eq] at hi hj
  set K := max i j
  rw [dSeq_eq a1 d1 i K (by omega), dSeq_eq a1 d1 j K (by omega)] at h
  have hlen : (state a1 d1 K).2.reverse.length = K + 1 := by
    rw [List.length_reverse, (inv a1 d1 K).2.2.2.1]
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega),
    List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at h
  have := (List.Nodup.getElem_inj_iff (List.nodup_reverse.mpr (inv a1 d1 K).2.1)).mp h
  omega

private theorem a_mem (a1 : ℕ) (d1 : ℤ) (n : ℕ) (hn : 1 ≤ n) : aSeq a1 d1 n ∈ (state a1 d1 n).1 := by
  rw [aSeq_eq a1 d1 n n le_rfl, List.getD_eq_getElem _ _
    (by rw [List.length_reverse, (inv a1 d1 n).2.2.1]; omega)]
  exact List.mem_reverse.mp (List.getElem_mem _)

private theorem d_mem (a1 : ℕ) (d1 : ℤ) (n : ℕ) (hn : 1 ≤ n) : dSeq a1 d1 n ∈ (state a1 d1 n).2 := by
  rw [dSeq_eq a1 d1 n n le_rfl, List.getD_eq_getElem _ _
    (by rw [List.length_reverse, (inv a1 d1 n).2.2.2.1]; omega)]
  exact List.mem_reverse.mp (List.getElem_mem _)

private theorem a_maps (a1 : ℕ) (d1 : ℤ) (ha : 0 < a1) :
    Set.MapsTo (aSeq a1 d1) {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  intro n hn
  rcases (inv a1 d1 n).2.2.2.2.1 _ (a_mem a1 d1 n hn) with h | h
  · show 1 ≤ aSeq a1 d1 n
    omega
  · exact h

private theorem d_maps (a1 : ℕ) (d1 : ℤ) (hd : 0 < d1) :
    Set.MapsTo (dSeq a1 d1) {n : ℕ | 1 ≤ n} {z : ℤ | z ≠ 0} := by
  intro n hn
  rcases (inv a1 d1 n).2.2.2.2.2 _ (d_mem a1 d1 n hn) with h | h
  · show dSeq a1 d1 n ≠ 0
    omega
  · exact h

private theorem reverse_getD_last {α : Type} (l : List α) (d : α) (n : ℕ)
    (hlen : l.length = n + 1) : l.reverse.getD n d = l.getD 0 d := by
  cases l with
  | nil => simp at hlen
  | cons x t =>
    have ht : t.reverse.length = n := by
      simp only [List.length_reverse, List.length_cons] at *
      omega
    rw [List.reverse_cons, List.getD_append_right _ _ _ _ ht.le, ht, Nat.sub_self]
    simp

private theorem aSeq_head (a1 : ℕ) (d1 : ℤ) (n : ℕ) :
    aSeq a1 d1 (n + 1) = (state a1 d1 n).1.getD 0 0 := by
  change (state a1 d1 (n + 1)).1.reverse.getD n 0 = _
  rw [fst_getD_le a1 d1 n (n + 1) n (by omega) (by omega),
    reverse_getD_last _ 0 n (inv a1 d1 n).2.2.1]

private theorem dSeq_head (a1 : ℕ) (d1 : ℤ) (n : ℕ) :
    dSeq a1 d1 (n + 1) = (state a1 d1 n).2.getD 0 0 := by
  change (state a1 d1 (n + 1)).2.reverse.getD n 0 = _
  rw [snd_getD_le a1 d1 n (n + 1) n (by omega) (by omega),
    reverse_getD_last _ 0 n (inv a1 d1 n).2.2.2.1]

private theorem a_index_of_mem (a1 : ℕ) (d1 : ℤ) (n : ℕ) {v : ℕ}
    (hv : v ∈ (state a1 d1 n).1) :
    ∃ k ≤ n, (state a1 d1 k).1.getD 0 0 = v := by
  rw [← List.mem_reverse, List.mem_iff_getElem] at hv
  obtain ⟨k, hk, hv⟩ := hv
  have hkn : k ≤ n := by
    rw [List.length_reverse, (inv a1 d1 n).2.2.1] at hk
    omega
  refine ⟨k, hkn, ?_⟩
  have hget : (state a1 d1 n).1.reverse.getD k 0 = v := by
    rw [List.getD_eq_getElem _ _ hk, hv]
  rwa [fst_getD_le a1 d1 k n k hkn (by omega),
    reverse_getD_last _ 0 k (inv a1 d1 k).2.2.1] at hget

private theorem d_index_of_mem (a1 : ℕ) (d1 : ℤ) (n : ℕ) {z : ℤ}
    (hz : z ∈ (state a1 d1 n).2) :
    ∃ k ≤ n, (state a1 d1 k).2.getD 0 0 = z := by
  rw [← List.mem_reverse, List.mem_iff_getElem] at hz
  obtain ⟨k, hk, hz⟩ := hz
  have hkn : k ≤ n := by
    rw [List.length_reverse, (inv a1 d1 n).2.2.2.1] at hk
    omega
  refine ⟨k, hkn, ?_⟩
  have hget : (state a1 d1 n).2.reverse.getD k 0 = z := by
    rw [List.getD_eq_getElem _ _ hk, hz]
  rwa [snd_getD_le a1 d1 k n k hkn (by omega),
    reverse_getD_last _ 0 k (inv a1 d1 k).2.2.2.1] at hget

private theorem step_difference (A : List ℕ) (D : List ℤ) :
    ((step (A, D)).1.getD 0 0 : ℤ) - A.getD 0 0 = (step (A, D)).2.getD 0 0 := by
  unfold step
  dsimp only
  split <;> simp

private theorem signed_step_head (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    fwdDiff (1 : ℕ) (fun i => (aSeq a1 d1 (i + 1) : ℤ)) k = (state a1 d1 (k + 1)).2.getD 0 0 := by
  change (aSeq a1 d1 (k + 1 + 1) : ℤ) - aSeq a1 d1 (k + 1) = _
  rw [aSeq_head a1 d1 (k + 1), aSeq_head a1 d1 k]
  exact step_difference (state a1 d1 k).1 (state a1 d1 k).2

private theorem step_up_le_of_available (A : List ℕ) (D : List ℤ) (h : ℕ)
    (hh : 0 < h) (hA : A.getD 0 0 + h ∉ A) (hD : (h : ℤ) ∉ D)
    (hu : 0 < (step (A, D)).2.getD 0 0) : (step (A, D)).2.getD 0 0 ≤ h := by
  unfold step at *
  dsimp only at *
  let x := A.getD 0 0
  let g := Nat.findGreatest (fun w => 1 ≤ w ∧ ((w : ℤ) - x) ∉ D ∧ w ∉ A) (x - 1)
  by_cases hg : g ≠ 0
  · rw [if_pos hg] at hu
    change 0 < (g : ℤ) - x at hu
    have hle : g ≤ x - 1 := Nat.findGreatest_le (x - 1)
    omega
  · rw [if_neg hg]
    have hle : sInf {k : ℕ | 0 < k ∧ (k : ℤ) ∉ D ∧ x + k ∉ A} ≤ h :=
      Nat.sInf_le ⟨hh, hD, hA⟩
    change ((sInf {k : ℕ | 0 < k ∧ (k : ℤ) ∉ D ∧ x + k ∉ A} : ℕ) : ℤ) ≤ h
    exact_mod_cast hle

private theorem negative_coverage (a : ℕ → ℕ) (initial : ℤ)
    (ha : Function.Injective a) (hd : Function.Injective ((fwdDiff (1 : ℕ) (fun i => (a i : ℤ)))))
    (greedy_down : ∀ (n v : ℕ), 0 < v → v < a n →
      (∀ k ≤ n, a k ≠ v) → (∀ k < n, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) k ≠ (v : ℤ) - a n) →
      initial ≠ (v : ℤ) - a n → (v : ℤ) - a n ≤ (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n ∧ (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n < 0)
    (greedy_up : ∀ (n h : ℕ), 0 < h → (∀ k ≤ n, a k ≠ a n + h) →
      (∀ k < n, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) k ≠ (h : ℤ)) → initial ≠ (h : ℤ) →
      0 < (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n → (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n ≤ h)
    {r : ℕ} (hr : 0 < r) (hinit : initial ≠ -(r : ℤ)) :
    ∃ n, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n = -(r : ℤ) := by
  by_contra! hmissing
  have hfinite : {n | -(r : ℤ) ≤ (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n ∧ (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n < 0}.Finite := by
    refine ((Set.finite_Icc (-(r : ℤ)) (-1)).preimage hd.injOn).subset ?_
    intro n hn
    exact ⟨hn.1, by have := hn.2; omega⟩
  obtain ⟨N, hN⟩ := hfinite.bddAbove
  let M := max r ((Finset.range (N + 1)).sup a)
  have late_of_high {n : ℕ} (hn : M < a n) : N < n := by
    by_contra! hn'
    have hbound := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega : n < N + 1))
    exact (not_lt_of_ge (hbound.trans (le_max_right _ _))) hn
  have predecessor {n : ℕ} (hn : M < a n) : ∃ k < n, a k = a n - r := by
    by_contra! hpred
    have hm : r ≤ M := le_max_left _ _
    have hpos : 0 < a n - r := by omega
    have hlt : a n - r < a n := by omega
    have hcast : ((a n - r : ℕ) : ℤ) - a n = -(r : ℤ) := by omega
    have hne (k : ℕ) (hk : k ≤ n) : a k ≠ a n - r := by
      rcases hk.lt_or_eq with hk | rfl
      · exact hpred k hk
      · exact hlt.ne.symm
    have hstep := greedy_down n (a n - r) hpos hlt hne
      (fun k _ => hcast ▸ hmissing k) (hcast ▸ hinit)
    rw [hcast] at hstep
    exact (not_lt_of_ge (hN hstep)) (late_of_high hn)
  have fresh_multiple {n : ℕ} (hn : M < a n) :
      ∀ j k : ℕ, k ≤ n → a k ≠ a n + (j + 1) * r := by
    intro j
    induction j with
    | zero =>
      intro k hk heq
      rw [Nat.zero_add, one_mul] at heq
      have hhigh : M < a k := by omega
      obtain ⟨l, hl, hval⟩ := predecessor hhigh
      have he : a l = a n := by omega
      have := ha he
      omega
    | succ j ih =>
      intro k hk heq
      have hhigh : M < a k := heq ▸ hn.trans_le (Nat.le_add_right _ _)
      obtain ⟨l, hl, hval⟩ := predecessor hhigh
      apply ih l (hl.le.trans hk)
      rw [Nat.add_mul, one_mul] at heq
      omega
  have hsmall := (Set.finite_Iic M).preimage ha.injOn
  obtain ⟨L, hL⟩ := hsmall.bddAbove
  have high_of_late {n : ℕ} (hn : L < n) : M < a n := by
    by_contra! hmn
    exact (not_lt_of_ge (hL hmn)) hn
  let early := (Finset.range (L + 1)).sup fun n => ((fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n).natAbs
  let factor := early + initial.natAbs + 2
  let H := factor * r
  have hfactor : factor = (early + initial.natAbs + 1) + 1 := rfl
  have hH : factor ≤ H := by
    dsimp only [H]
    calc
      factor = factor * 1 := (mul_one _).symm
      _ ≤ factor * r := Nat.mul_le_mul_left _ hr
  have hHpos : 0 < H := by
    dsimp only [factor] at hH
    omega
  have hfresh (n : ℕ) (hn : L < n) (k : ℕ) (hk : k ≤ n) : a k ≠ a n + H := by
    simpa only [H, hfactor] using fresh_multiple (high_of_late hn)
      (early + initial.natAbs + 1) k hk
  have hHunused (n : ℕ) : (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n ≠ (H : ℤ) := by
    intro heq
    by_cases hn : n ≤ L
    · have hle := Finset.le_sup (f := fun k => ((fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) k).natAbs)
          (Finset.mem_range.mpr (by omega : n < L + 1))
      change ((fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n).natAbs ≤ early at hle
      rw [heq, Int.natAbs_natCast] at hle
      dsimp only [factor] at hH
      omega
    · have hlate : L < n := by omega
      have hexact : a (n + 1) = a n + H := by

        change (a (n + 1) : ℤ) - a n = (H : ℤ) at heq
        omega
      have hnext : M < a (n + 1) := by have := high_of_late hlate; omega
      obtain ⟨u, hu, he⟩ := predecessor hnext
      have hHadd : H = (early + initial.natAbs + 1) * r + r := by
        change factor * r = _
        rw [hfactor, Nat.add_mul, one_mul]
      have huval : a u = a n + (early + initial.natAbs + 1) * r := by omega
      exact fresh_multiple (high_of_late hlate) (early + initial.natAbs) u (by omega) huval
  have hfinUp : {n | 0 < (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n ∧ (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n ≤ H}.Finite := by
    refine ((Set.finite_Icc (1 : ℤ) (H : ℤ)).preimage hd.injOn).subset ?_
    intro n hn
    exact ⟨by have := hn.1; omega, hn.2⟩
  obtain ⟨K, hK⟩ := hfinUp.bddAbove
  let S := max K L + 1
  have hdesc (n : ℕ) (hn : S ≤ n) : a (n + 1) < a n := by
    by_contra! hnot
    have he : a (n + 1) ≠ a n := by
      intro he
      have := ha he
      omega
    have hpos : 0 < (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n := by change 0 < (a (n + 1) : ℤ) - a n; omega
    have hnL : L < n := by dsimp only [S] at hn; omega
    have hle := greedy_up n H hHpos (hfresh n hnL) (fun t _ => hHunused t) (by
      intro he
      have hcast := congrArg Int.natAbs he
      rw [Int.natAbs_natCast] at hcast
      omega) hpos
    have := hK ⟨hpos, hle⟩
    dsimp only [S] at hn
    omega
  have hbound (j : ℕ) : a (S + j) + j ≤ a S := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ht : a (S + (j + 1)) < a (S + j) := by
        simpa only [Nat.add_assoc] using hdesc (S + j) (Nat.le_add_right S j)
      change a (S + (j + 1)) + (j + 1) ≤ a S
      omega
  have := hbound (a S + 1)
  omega

private theorem step_down_bounds (A : List ℕ) (D : List ℤ) (v : ℕ)
    (hv : 0 < v) (hlt : v < A.getD 0 0) (hA : v ∉ A) (hD : (v : ℤ) - A.getD 0 0 ∉ D) :
    (v : ℤ) - A.getD 0 0 ≤ (step (A, D)).2.getD 0 0 ∧
    (step (A, D)).2.getD 0 0 < 0 := by
  unfold step
  dsimp only
  let x := A.getD 0 0
  let g := Nat.findGreatest (fun w => 1 ≤ w ∧ ((w : ℤ) - x) ∉ D ∧ w ∉ A) (x - 1)
  have hlt' : v ≤ x - 1 := by change v < x at hlt; omega
  have hg : v ≤ g := Nat.le_findGreatest hlt' ⟨hv, hD, hA⟩
  have hg0 : g ≠ 0 := by omega
  have hle : g ≤ x - 1 := Nat.findGreatest_le (x - 1)
  rw [if_pos hg0]
  change (v : ℤ) - x ≤ (g : ℤ) - x ∧ (g : ℤ) - x < 0
  omega

/-- All negative labels occur in the exact sequence for every start. -/
private theorem rule_one_negative_coverage (a1 : ℕ) (d1 : ℤ) {r : ℕ} (hr : 0 < r) :
    ∃ n, 1 ≤ n ∧ dSeq a1 d1 n = -(r : ℤ) := by
  by_cases hinit : d1 = -(r : ℤ)
  · exact ⟨1, by omega, (dSeq_head a1 d1 0).trans hinit⟩
  let a := fun n => aSeq a1 d1 (n + 1)
  have hdifference (i : ℕ) : (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i = dSeq a1 d1 (i + 1 + 1) :=
    (signed_step_head a1 d1 i).trans (dSeq_head a1 d1 (i + 1)).symm
  have ha : Function.Injective a := by
    intro i j he
    have hh := a_inj a1 d1 (show 1 ≤ i + 1 by omega) (show 1 ≤ j + 1 by omega) he
    omega
  have hd : Function.Injective ((fwdDiff (1 : ℕ) (fun i => (a i : ℤ)))) := by
    intro i j he
    rw [hdifference, hdifference] at he
    have hh := d_inj a1 d1 (show 1 ≤ i + 1 + 1 by omega) (show 1 ≤ j + 1 + 1 by omega) he
    omega
  have hnotD {i : ℕ} {z : ℤ} (hprev : ∀ k < i, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) k ≠ z) (hinit : d1 ≠ z) :
      z ∉ (state a1 d1 i).2 := by
    intro hm
    obtain ⟨k, hk, he⟩ := d_index_of_mem a1 d1 i hm
    cases k with
    | zero => exact hinit he
    | succ j => exact hprev j (by omega) ((signed_step_head a1 d1 j).trans he)
  have down (i v : ℕ) (hv : 0 < v) (hlt : v < a i) (hf : ∀ k ≤ i, a k ≠ v)
      (hprev : ∀ k < i, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) k ≠ (v : ℤ) - a i) (hs : d1 ≠ (v : ℤ) - a i) :
      (v : ℤ) - a i ≤ (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i ∧ (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i < 0 := by
    have hahead : a i = (state a1 d1 i).1.getD 0 0 := aSeq_head a1 d1 i
    rw [hahead] at hlt hprev hs ⊢
    rw [signed_step_head]
    apply step_down_bounds _ _ v hv hlt _ (hnotD hprev hs)
    intro hmem
    obtain ⟨k, hk, he⟩ := a_index_of_mem a1 d1 i hmem
    exact hf k hk ((aSeq_head a1 d1 k).trans he)
  have up (i h : ℕ) (hh : 0 < h) (hf : ∀ k ≤ i, a k ≠ a i + h)
      (hprev : ∀ k < i, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) k ≠ (h : ℤ)) (hs : d1 ≠ (h : ℤ))
      (hp : 0 < (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i) : (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i ≤ h := by
    rw [signed_step_head]
    apply step_up_le_of_available _ _ h hh _ (hnotD hprev hs) ((signed_step_head a1 d1 i) ▸ hp)
    intro hmem
    obtain ⟨k, hk, he⟩ := a_index_of_mem a1 d1 i hmem
    exact hf k hk ((aSeq_head a1 d1 k).trans (he.trans
      (congrArg (fun n : ℕ => n + h) (aSeq_head a1 d1 i).symm)))
  obtain ⟨i, hi⟩ := negative_coverage a d1 ha hd down up hr hinit
  exact ⟨i + 1 + 1, by omega, (hdifference i).symm.trans hi⟩

private theorem defect_sum (a : ℕ → ℕ) (h : ℕ) {j i : ℕ} (hji : j ≤ i) :
    ∑ t ∈ Ico j i, ((h : ℤ) - (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) t) =
      ((i : ℤ) - j) * h - ((a i : ℤ) - a j) := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hji]
  congr 1
  exact sum_Ico_sub (fun t => (a t : ℤ)) hji

private theorem defect_nonneg {a : ℕ → ℕ} {h j i : ℕ}
    (hb : ∀ t ∈ Ico j i, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) t ≤ h) :
    0 ≤ ∑ t ∈ Ico j i, ((h : ℤ) - (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) t) :=
  sum_nonneg fun t ht => sub_nonneg.mpr (hb t ht)

private theorem defect_bound_of_drop {a : ℕ → ℕ} {h j i t : ℕ}
    (hb : ∀ u ∈ Ico j i, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) u ≤ h) (ht : t ∈ Ico j i) :
    (h : ℤ) - (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) t ≤ ∑ u ∈ Ico j i, ((h : ℤ) - (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) u) := by
  have hs : {t} ⊆ Ico j i := singleton_subset_iff.mpr ht
  simpa using sum_le_sum_of_subset_of_nonneg hs (f := fun u => (h : ℤ) - (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) u)
    (fun u hu _ => sub_nonneg.mpr (hb u hu))

/-- After a long consecutive initial descent, a short prefix uses any prescribed
positive step no larger than the tested bound. This is a statement about the real
greedy rule through its ascent comparison and the already used negative steps. -/
private theorem window_forces_step (a : ℕ → ℕ) (h k : ℕ) (hh : 0 < h) (hk : h * h + h < k)
    (hstart : a k ≤ k + 1) (hbefore : ∀ j < k, a k + k ≤ a j)
    (hdrop : ∀ i ≥ k, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i ≤ 0 → (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i ≤ -(k : ℤ) - 1)
    (hinj : Function.Injective ((fwdDiff (1 : ℕ) (fun i => (a i : ℤ)))))
    (hcmp : ∀ i, (∀ j ≤ i, a j ≠ a i + h) → 0 < (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i → (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i ≤ h) :
    ∃ i ∈ Ico k (k + (h + 1)), (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i = h := by
  classical
  have hkZ : (h : ℤ) * h + h < k := by exact_mod_cast hk
  let I := Ico k (k + (h + 1))
  have hcap : ∀ i ∈ I, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i ≤ h := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      obtain ⟨hki, hiend⟩ := mem_Ico.mp hi
      have hist (j : ℕ) (hkj : k ≤ j) : ∀ t ∈ Ico j i, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) t ≤ h := by
        intro t ht
        obtain ⟨hjt, hti⟩ := mem_Ico.mp ht
        exact ih t hti (mem_Ico.mpr ⟨hkj.trans hjt, hti.trans hiend⟩)
      by_cases hp : 0 < (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i
      · apply hcmp i _ hp
        intro j hji
        by_cases hj : j < k
        · have hu := defect_nonneg (hist k le_rfl)
          rw [defect_sum a h hki] at hu
          have hmul : ((i : ℤ) - k) * h ≤ (h : ℤ) * h :=
            mul_le_mul_of_nonneg_right (by omega) (by positivity)
          have hsep := hbefore j hj
          omega
        · have hkj : k ≤ j := by omega
          by_cases hd : ∃ t ∈ Ico j i, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) t ≤ 0
          · obtain ⟨t, ht, hneg⟩ := hd
            have hfall := hdrop t (hkj.trans (mem_Ico.mp ht).1) hneg
            have hu := defect_bound_of_drop (hist j hkj) ht
            rw [defect_sum a h hji] at hu
            have hmul : ((i : ℤ) - j) * h ≤ (h : ℤ) * h :=
              mul_le_mul_of_nonneg_right (by omega) (by positivity)
            omega
          · push Not at hd
            have hnon : 0 ≤ ∑ t ∈ Ico j i, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) t :=
              sum_nonneg (fun t ht => (hd t ht).le)
            change 0 ≤ ∑ t ∈ Ico j i, ((a (t + 1) : ℤ) - a t) at hnon
            rw [sum_Ico_sub (fun t => (a t : ℤ)) hji] at hnon
            omega
      · omega
  by_contra! hm
  let U := I.filter fun t => 0 < (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) t
  let D := I.filter fun t => ¬ 0 < (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) t
  have hU : U.card ≤ h - 1 := by
    have hsub : U.image ((fwdDiff (1 : ℕ) (fun i => (a i : ℤ)))) ⊆ Ico 1 (h : ℤ) := by
      intro d hd
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
      obtain ⟨htI, htpos⟩ := mem_filter.mp ht
      exact mem_Ico.mpr ⟨by omega, lt_of_le_of_ne (hcap t htI) (hm t htI)⟩
    have hc := card_le_card hsub
    rw [card_image_of_injOn hinj.injOn, Int.card_Ico] at hc
    exact hc.trans_eq (show ((h : ℤ) - 1).toNat = h - 1 by omega)
  have hcard := card_filter_add_card_filter_not (s := I) (fun t => 0 < (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) t)
  change U.card + D.card = I.card at hcard
  have hI : I.card = h + 1 := by simp [I]
  have hD : 1 < D.card := by omega
  obtain ⟨u, hu, v, hv, hne⟩ := one_lt_card.mp hD
  obtain ⟨huI, huneg⟩ := mem_filter.mp hu
  obtain ⟨hvI, hvneg⟩ := mem_filter.mp hv
  have huDrop := hdrop u (mem_Ico.mp huI).1 (by omega)
  have hvDrop := hdrop v (mem_Ico.mp hvI).1 (by omega)
  have hp : {u, v} ⊆ I := by intro n hn; simp only [mem_insert, mem_singleton] at hn; rcases hn with rfl | rfl <;> assumption
  have hdef := sum_le_sum_of_subset_of_nonneg hp (f := fun t => (h : ℤ) - (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) t)
    (fun t ht _ => sub_nonneg.mpr (hcap t ht))
  have hnmem : u ∉ ({v} : Finset ℕ) := by simpa using hne
  rw [sum_insert hnmem, sum_singleton] at hdef
  change (h : ℤ) - (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) u + ((h : ℤ) - (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) v) ≤
    ∑ t ∈ Ico k (k + (h + 1)), ((h : ℤ) - (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) t) at hdef
  rw [defect_sum a h (by omega : k ≤ k + (h + 1))] at hdef
  have hprod : ((k + (h + 1) : ℕ) : ℤ) - k = (h : ℤ) + 1 := by omega
  rw [hprod, add_mul, one_mul] at hdef
  omega

private theorem tri_succ (k : ℕ) : (Nat.choose (k + 1 + 1) 2) = (Nat.choose (k + 1) 2) + (k + 1) := by
  change (Nat.succ (k + 1)).choose (Nat.succ 1) = _
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  exact Nat.add_comm ..

private theorem tri_mono : StrictMono (fun k : ℕ => (Nat.choose (k + 1) 2)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [tri_succ]
  omega

private theorem tri_ge (k : ℕ) : k ≤ (Nat.choose (k + 1) 2) := by
  induction k with
  | zero => omega
  | succ k ih => rw [tri_succ]; omega

private theorem initial_descent (a1 : ℕ) (d1 : ℤ) (hd1 : 0 ≤ d1) {j : ℕ}
    (hj : (Nat.choose (j + 1) 2) < a1) :
    let s := state a1 d1 j
    s.1.getD 0 0 = a1 - (Nat.choose (j + 1) 2) ∧
      (∀ v ∈ s.1, a1 - (Nat.choose (j + 1) 2) ≤ v) ∧
      (∀ e : ℤ, e < 0 → (e ∈ s.2 ↔ -(j : ℤ) ≤ e)) ∧
      (j = 0 ∨ s.2.getD 0 0 = -(j : ℤ)) := by
  induction j with
  | zero =>
    have ht : (Nat.choose (0 + 1) 2) = 0 := by decide
    simp only [state, List.getD_cons_zero, ht, Nat.sub_zero,
      List.mem_singleton, forall_eq, le_refl, Nat.cast_zero, neg_zero, true_or, and_true, true_and]
    intro e he
    constructor <;> intro hh <;> omega
  | succ j ih =>
    have hprev : (Nat.choose (j + 1) 2) < a1 := (tri_mono.monotone (Nat.le_succ j)).trans_lt hj
    obtain ⟨hx, hmin, hused, -⟩ := ih hprev
    let A := (state a1 d1 j).1
    let D := (state a1 d1 j).2
    let x := a1 - (Nat.choose (j + 1) 2)
    let y := a1 - (Nat.choose (j + 1 + 1) 2)
    have hxy : y + (j + 1) = x := by
      dsimp only [x, y]
      rw [tri_succ] at hj ⊢
      omega
    have hy0 : 0 < y := Nat.sub_pos_of_lt hj
    have hx' : A.getD 0 0 = x := hx
    have hyA : y ∉ A := by
      intro hy
      have := hmin y hy
      omega
    have hstep : step (A, D) = (y :: A, (-(j + 1 : ℕ) : ℤ) :: D) := by
      unfold step
      dsimp only
      rw [hx']
      let P := fun v : ℕ => 1 ≤ v ∧ ((v : ℤ) - x) ∉ D ∧ v ∉ A
      have hdiff : (y : ℤ) - x = -((j + 1 : ℕ) : ℤ) := by omega
      have hg : Nat.findGreatest P (x - 1) = y := by
        apply Nat.findGreatest_eq_iff.mpr
        refine ⟨by omega, ?_, ?_⟩
        · intro _
          refine ⟨hy0, ?_, hyA⟩
          rw [hdiff]
          intro hd
          have hh := (hused _ (by omega)).mp hd
          omega
        · intro v hv hvx hPv
          have hd : (v : ℤ) - x ∈ D := (hused _ (by omega)).mpr (by omega)
          exact hPv.2.1 hd
      rw [show Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - x) ∉ D ∧ v ∉ A) (x - 1) = y from hg,
        if_pos (ne_of_gt hy0), hdiff]
    change (step (A, D)).1.getD 0 0 = y ∧
      (∀ v ∈ (step (A, D)).1, y ≤ v) ∧
      (∀ e : ℤ, e < 0 → (e ∈ (step (A, D)).2 ↔ -((j + 1 : ℕ) : ℤ) ≤ e)) ∧
      (j + 1 = 0 ∨ (step (A, D)).2.getD 0 0 = -((j + 1 : ℕ) : ℤ))
    rw [hstep]
    refine ⟨rfl, ?_, ?_, Or.inr rfl⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact le_rfl
      · have := hmin v hv
        omega
    · intro e he
      rw [List.mem_cons, hused e he]
      omega

private theorem initial_cutoff {a1 : ℕ} (ha : 0 < a1) : ∃ k, (Nat.choose (k + 1) 2) < a1 ∧ a1 ≤ (Nat.choose (k + 1 + 1) 2) := by
  have hnon : ∃ k : ℕ, a1 ≤ (Nat.choose (k + 1 + 1) 2) := ⟨a1, (Nat.le_succ a1).trans (tri_ge (a1 + 1))⟩
  let k := Nat.find hnon
  refine ⟨k, ?_, Nat.find_spec hnon⟩
  have hmin : ∀ j < k, ¬ a1 ≤ (Nat.choose (j + 1 + 1) 2) := fun _ hj => Nat.find_min hnon hj
  cases hk : k with
  | zero => simpa using ha
  | succ i => exact lt_of_not_ge (hmin i (by omega))

/-- Every positive step `h` occurs if the initial value exceeds the triangular
number at `h*h+h+1`. The initial signed difference is any nonnegative integer. -/
private theorem positive_step_of_large_start (a1 h : ℕ) (d1 : ℤ) (hh : 0 < h) (hd1 : 0 ≤ d1)
    (hlarge : (Nat.choose (h * h + h + 1 + 1) 2) < a1) :
    ∃ n, 1 ≤ n ∧ dSeq a1 d1 n = (h : ℤ) := by
  by_contra! hm
  obtain ⟨k, hkL, hkU⟩ := initial_cutoff (by omega : 0 < a1)
  have hk : h * h + h < k := by
    by_contra! hc
    have hle := tri_mono.monotone (show k + 1 ≤ h * h + h + 1 by omega)
    omega
  let a := fun j => aSeq a1 d1 (j + 1)
  have aprefix (j : ℕ) (hj : j ≤ k) : a j = a1 - (Nat.choose (j + 1) 2) := by
    have ht : (Nat.choose (j + 1) 2) < a1 := (tri_mono.monotone hj).trans_lt hkL
    exact (aSeq_head a1 d1 j).trans (initial_descent a1 d1 hd1 ht).1
  have dprefix (q : ℕ) (hq : 0 < q) (hqk : q ≤ k) : dSeq a1 d1 (q + 1) = -(q : ℤ) := by
    rw [dSeq_head]
    exact ((initial_descent a1 d1 hd1 ((tri_mono.monotone hqk).trans_lt hkL)).2.2.2).resolve_left (by omega)
  have hdifference (i : ℕ) : (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i = dSeq a1 d1 (i + 1 + 1) :=
    (signed_step_head a1 d1 i).trans (dSeq_head a1 d1 (i + 1)).symm
  have hinj : Function.Injective ((fwdDiff (1 : ℕ) (fun i => (a i : ℤ)))) := by
    intro i j he
    rw [hdifference, hdifference] at he
    have hij := d_inj a1 d1 (show 1 ≤ i + 1 + 1 by omega) (show 1 ≤ j + 1 + 1 by omega) he
    omega
  have hstart : a k ≤ k + 1 := by
    rw [aprefix k le_rfl]
    rw [tri_succ] at hkU
    omega
  have hbefore (j : ℕ) (hj : j < k) : a k + k ≤ a j := by
    rw [aprefix k le_rfl, aprefix j hj.le]
    have htri : (Nat.choose (j + 1) 2) ≤ (Nat.choose (k - 1 + 1) 2) := tri_mono.monotone (by omega)
    have hnext : (Nat.choose (k + 1) 2) = (Nat.choose (k - 1 + 1) 2) + k := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simpa using tri_succ t
    omega
  have hdrop (i : ℕ) (hik : k ≤ i) (hneg : (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i ≤ 0) :
      (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i ≤ -(k : ℤ) - 1 := by
    have hnz : (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i ≠ 0 := by
      rw [signed_step_head]
      obtain ⟨v,e,hs,_,_,_,he⟩ := step_spec
        (state a1 d1 i).1 (state a1 d1 i).2
      change (step (state a1 d1 i)).2.getD 0 0 ≠ 0
      rw [show step (state a1 d1 i) = _ from hs]
      exact he
    by_contra! hcontra
    change (a (i + 1) : ℤ) - a i ≤ 0 at hneg
    change (a (i + 1) : ℤ) - a i ≠ 0 at hnz
    change -(k : ℤ) - 1 < (a (i + 1) : ℤ) - a i at hcontra
    let q := ((a (i + 1) : ℤ) - a i).natAbs
    have hq : 0 < q := by dsimp only [q]; omega
    have hqk : q ≤ k := by dsimp only [q]; omega
    have hqi : (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i = -(q : ℤ) := by
      change (a (i + 1) : ℤ) - a i = -(q : ℤ)
      dsimp only [q]
      omega
    have he := (hdifference i).symm.trans (hqi.trans (dprefix q hq hqk).symm)
    have hidx := d_inj a1 d1 (show 1 ≤ i + 1 + 1 by omega) (show 1 ≤ q + 1 by omega) he
    omega
  have hcmp (i : ℕ) (hf : ∀ j ≤ i, a j ≠ a i + h) (hp : 0 < (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i) :
      (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i ≤ h := by
    rw [signed_step_head]
    change (step (state a1 d1 i)).2.getD 0 0 ≤ h
    apply step_up_le_of_available _ _ h hh
    · intro hv
      obtain ⟨j, hj, hval⟩ := a_index_of_mem a1 d1 i hv
      exact hf j hj ((aSeq_head a1 d1 j).trans (hval.trans
        (congrArg (fun n : ℕ => n + h) (aSeq_head a1 d1 i).symm)))
    · intro hd
      obtain ⟨j, -, he⟩ := d_index_of_mem a1 d1 i hd
      exact hm (j + 1) (by omega) ((dSeq_head a1 d1 j).trans he)
    · exact (signed_step_head a1 d1 i) ▸ hp

  obtain ⟨i, -, hi⟩ := window_forces_step a h k hh hk hstart hbefore hdrop hinj hcmp
  exact hm (i + 1 + 1) (by omega) ((hdifference i).symm.trans hi)

section

/-- The only remaining value coverage is for strictly positive values. -/
def H1 : Prop := ∀ a1 : ℕ, ∀ d1 : ℤ, ∀ m : ℕ, 0 < m →
  ∃ n, 1 ≤ n ∧ aSeq a1 d1 n = m

/-- For a fixed positive step, only the starts below the indicated cutoff remain. -/
def H2 : Prop := ∀ a1 h : ℕ, ∀ d1 : ℤ, 0 < h → 0 ≤ d1 →
  a1 ≤ Nat.choose (h * h + h + 2) 2 →
  ∃ n, 1 ≤ n ∧ dSeq a1 d1 n = (h : ℤ)

end

private theorem values (h1 : H1) (a1 : ℕ) (d1 : ℤ) (m : ℕ) (hm : a1 = 0 ∨ 1 ≤ m) :
    ∃ n, 1 ≤ n ∧ aSeq a1 d1 n = m := by
  by_cases hzero : m = 0
  · have hseed : a1 = 0 := hm.resolve_right (by omega)
    subst m
    subst a1
    exact ⟨1, by omega, aSeq_head 0 d1 0⟩
  · exact h1 a1 d1 m (by omega)

private theorem differences (h2 : H2) (a1 : ℕ) (d1 : ℤ) (hd : 0 ≤ d1) (z : ℤ)
    (hz : d1 = 0 ∨ z ≠ 0) : ∃ n, 1 ≤ n ∧ dSeq a1 d1 n = z := by
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · obtain ⟨n, hn, hval⟩ := rule_one_negative_coverage a1 d1 (r := z.natAbs) (by omega)
    exact ⟨n, hn, hval.trans (by omega)⟩
  · have hseed : d1 = 0 := hz.resolve_right (by simp)
    exact ⟨1, by omega, (dSeq_head a1 d1 0).trans hseed⟩
  · let h := z.toNat
    have hh : 0 < h := by dsimp only [h]; omega
    have he : (h : ℤ) = z := by dsimp only [h]; omega
    rw [← he]
    by_cases hb : a1 ≤ Nat.choose (h * h + h + 2) 2
    · exact h2 a1 h d1 hh hd hb
    · exact positive_step_of_large_start a1 h d1 hh hd (lt_of_not_ge hb)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257876.main := by
  intro h1 h2
  refine ⟨⟨fun _ _ => Set.mem_univ _, a_inj 0 2, ?_⟩, fun a1 d1 => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro m _
    exact values h1 0 2 m (Or.inl rfl)
  · intro ha
    exact ⟨fun _ _ => Set.mem_univ _, a_inj a1 d1, fun m _ => values h1 a1 d1 m (Or.inl ha)⟩
  · intro ha
    exact ⟨a_maps a1 d1 ha, a_inj a1 d1, fun m hm => values h1 a1 d1 m (Or.inr hm)⟩
  · intro hd
    exact ⟨fun _ _ => Set.mem_univ _, d_inj a1 d1,
      fun z _ => differences h2 a1 d1 (by omega) z (Or.inl hd)⟩
  · intro hd
    exact ⟨d_maps a1 d1 hd, d_inj a1 d1,
      fun z hz => differences h2 a1 d1 (by omega) z (Or.inr hz)⟩

end OMA.R_oeis_a257876_R2
