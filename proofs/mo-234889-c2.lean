import OMAStatements.S_mo_234889_c2

open OMA.S_mo_234889_c2
open Finset

private theorem pref_step {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    prefixSum v (i.val + 1) = prefixSum v i.val + v i := by
  classical
  unfold prefixSum
  rw [show (univ.filter fun j : Fin n => j.val < i.val + 1) =
      insert i (univ.filter fun j : Fin n => j.val < i.val) by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    have h : j.val = i.val ↔ j = i := Fin.ext_iff.symm
    omega]
  rw [sum_insert (by simp)]
  ring

private theorem pref_mono {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Monotone (prefixSum v) := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega) (fun i _ _ => hv i)

private theorem pref_end {n : ℕ} (v : Fin n → ℝ) :
    prefixSum v n = ∑ i, v i := by
  simp [prefixSum, Fin.isLt]

private theorem telescope_fin (n : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin n, (f (i.val + 1) - f i.val)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, (f (i.val + 1) - f i.val)) + (f (n + 1) - f n) = _
    rw [ih]
    ring

private def overlap (a b c d : ℝ) := max 0 (min b d - max a c)

private theorem overlap_clamp {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    overlap a b c d = min b (max a d) - min b (max a c) := by
  unfold overlap
  grind

private theorem overlap_flip (a b c d : ℝ) :
    overlap a b c d = overlap c d a b := by
  simp [overlap, min_comm, max_comm]

private theorem overlap_shift (a b c d t : ℝ) :
    overlap a b (c+t) (d+t) = overlap (a-t) (b-t) c d := by
  unfold overlap
  grind

private theorem overlap_sum {n : ℕ} {F : ℕ → ℝ} (hF : Monotone F) (a b : ℝ)
    (hab : a ≤ b) (t : ℝ) :
    (∑ i : Fin n, overlap a b (F i.val+t) (F (i.val+1)+t)) =
      overlap a b (F 0+t) (F n+t) := by
  have hs (k : ℕ) := overlap_clamp hab (add_le_add (hF (Nat.le_succ k)) (le_refl t))
  rw [overlap_clamp hab (add_le_add (hF (Nat.zero_le n)) (le_refl t))]
  simp_rw [hs]
  exact telescope_fin n (fun k => min b (max a (F k + t)))

private theorem overlap_wrap {a b s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    overlap a b s (1+s) + overlap a b (s-1) s = b-a := by
  rw [overlap_clamp hab (by linarith), overlap_clamp hab (by linarith)]
  rw [max_eq_right (by linarith : a ≤ 1+s), min_eq_left (by linarith : b ≤ 1+s),
    max_eq_left (by linarith : s-1 ≤ a), min_eq_right hab]
  ring

private def loss {n : ℕ} (i j : Fin n) : ℝ :=
  if i < j then 2 else if i = j then 1 else 0

private def cut {n : ℕ} (k i j : Fin n) : ℝ :=
  (if i ≤ k then 1 else 0) - (if j < k then 1 else 0)

private theorem dual {n : ℕ} {p q i j : Fin n} (hpq : p ≠ q) :
    cut p i j + cut q i j ≤ loss i j := by
  unfold cut loss
  grind

private theorem cut_sum {n : ℕ} (P : Mat n) (r c : Fin n → ℝ)
    (hr : ∀ i, rowSum P i = r i) (hc : ∀ j, colSum P j = c j) (k : Fin n) :
    (∑ i, ∑ j, (cut k i j) * P i j) = -gap r c k := by
  unfold cut gap prefixSum
  simp only [sub_mul, sum_sub_distrib]
  rw [sum_comm (f := fun i j : Fin n => (if j < k then (1:ℝ) else 0) * P i j)]
  simp_rw [← mul_sum]
  change (∑ i, (if i ≤ k then (1:ℝ) else 0) * rowSum P i) -
    (∑ j, (if j < k then (1:ℝ) else 0) * colSum P j) = _
  simp_rw [hr, hc, ite_mul, one_mul, zero_mul, ← sum_filter]
  have h : (univ.filter fun i : Fin n => i ≤ k) =
      univ.filter fun i : Fin n => i.val < k.val + 1 := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Fin.le_def]
    omega
  rw [h]
  simp only [Fin.lt_def, neg_sub]

private theorem loss_sum {n : ℕ} (P : Mat n) (h : ∑ i, ∑ j, P i j = 1) :
    (∑ i, ∑ j, loss i j * P i j) = 1 - delta P := by
  rw [← h]
  unfold delta
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold loss
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt_of_gt hij, ne_of_lt hij]
    ring
  · simp
  · simp [hji, not_lt_of_gt hji, ne_of_gt hji]

private theorem overlap_cut {n : ℕ} {R C : ℕ → ℝ} (hR : Monotone R) (hC : Monotone C)
    {p q i j : Fin n} (hpq : p ≠ q) {s : ℝ}
    (hp : s ≤ R (p.val+1) - C p.val) (hq : s ≤ R (q.val+1) - C q.val)
    (ho : ∀ k : Fin n, k ≠ p → k ≠ q → R (k.val+1) - C k.val ≤ s)
    (ht : ∀ k : Fin n, s < R (k.val+1) - C k.val → k = p ∨ k = q)
    (hu : ∀ k l : Fin n, s < R (k.val+1) - C k.val →
      s < R (l.val+1) - C l.val → k = l)
    (hRi : 0 ≤ R i.val) (hCi : C (j.val+1) ≤ 1)
    (hRp : R (p.val+1) ≤ 1) (hRq : R (q.val+1) ≤ 1)
    (hCp : 0 ≤ C p.val) (hCq : 0 ≤ C q.val) (t : ℝ)
    (hshift : t = s ∨ t = s-1)
    (hpos : 0 < overlap (R i.val) (R (i.val+1)) (C j.val+t) (C (j.val+1)+t)) :
    cut p i j + cut q i j = loss i j := by
  have hx : C j.val + t < R (i.val+1) := by
    unfold overlap at hpos
    grind
  have hy : R i.val < C (j.val+1) + t := by
    unfold overlap at hpos
    grind
  have aux : ∀ {k l : Fin n}, k ≤ l → k.val ≤ l.val := fun h => h
  have aux' : ∀ {k l : Fin n}, k < l → k.val + 1 ≤ l.val := fun h => Nat.succ_le_of_lt h
  rcases hshift with he | he
  · subst t
    have nhi : ¬ i < j := by
      intro hij
      have hm := hC (aux (le_of_lt hij))
      have hn := hR (Nat.succ_le_succ (aux (le_of_lt hij)))
      exact (ne_of_lt hij) (hu i j (by linarith) (by linarith))
    have good (k : Fin n) (hk : s ≤ R (k.val+1) - C k.val) :
        ¬ (j < k ∧ k < i) := by
      intro ⟨hjk,hki⟩
      have hm := hC (aux' hjk)
      have hn := hR (aux' hki)
      linarith
    have gp := good p hp
    have gq := good q hq
    have hd : i = j → i = p ∨ i = q := by
      rintro rfl
      exact ht i (by linarith)
    unfold cut loss
    grind
  · subst t
    have good (k : Fin n) (hk : s ≤ R (k.val+1) - C k.val)
        (hr : R (k.val+1) ≤ 1) (hc : 0 ≤ C k.val) : i ≤ k ∧ k ≤ j := by
      constructor
      · by_contra! hh
        have hm := hR (aux' hh)
        linarith
      · by_contra! hh
        have hm := hC (aux' hh)
        linarith
    obtain ⟨hip,hpj⟩ := good p hp hRp hCp
    obtain ⟨hiq,hqj⟩ := good q hq hRq hCq
    have hij : i < j := by
      by_contra! hh
      exact hpq (le_antisymm (hpj.trans (hh.trans hiq)) (hqj.trans (hh.trans hip)))
    norm_num [cut, loss, hij, hip, hiq, not_lt_of_ge hpj, not_lt_of_ge hqj]

private theorem max_le_pair {n : ℕ} (hn : 2 ≤ n) (r c : Fin n → ℝ)
    {p q : Fin n} (h : p < q) : maxBound hn r c ≤ 1 + gap r c p + gap r c q := by
  unfold maxBound
  have hm : (p,q) ∈ orderedPairs n := mem_filter.mpr ⟨mem_univ _, h⟩
  exact inf'_le (fun ij : Fin n × Fin n => 1 + gap r c ij.1 + gap r c ij.2) hm

set_option maxHeartbeats 1500000 in
private theorem upper_attained {n : ℕ} (hn : 2 ≤ n) (r c : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i)
    (hr1 : ∑ i, r i = 1) (hc1 : ∑ i, c i = 1) :
    IsGreatest {x | ∃ P : Mat n, IsProbabilityMatrix P ∧
      (∀ i, rowSum P i = r i) ∧ (∀ j, colSum P j = c j) ∧ delta P = x}
      (maxBound hn r c) := by
  classical
  let R := prefixSum r
  let C := prefixSum c
  let D (i : Fin n) := R (i.val+1) - C i.val
  have hR : Monotone R := pref_mono hr
  have hC : Monotone C := pref_mono hc
  have hR0 : R 0 = 0 := by simp [R, prefixSum]
  have hC0 : C 0 = 0 := by simp [C, prefixSum]
  have hR1 : R n = 1 := (pref_end r).trans hr1
  have hC1 : C n = 1 := (pref_end c).trans hc1
  have Rlo k : 0 ≤ R k := hR0 ▸ hR (Nat.zero_le k)
  have Clo k : 0 ≤ C k := hC0 ▸ hC (Nat.zero_le k)
  have Rhi {k} (hk : k ≤ n) : R k ≤ 1 := hR1 ▸ hR hk
  have Chi {k} (hk : k ≤ n) : C k ≤ 1 := hC1 ▸ hC hk
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n-1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = n-1 at hh
    omega
  obtain ⟨p, _, hp⟩ := exists_max_image univ D ⟨a, mem_univ a⟩
  have hnq : (univ.erase p : Finset (Fin n)).Nonempty := by
    by_cases h : a = p
    · exact ⟨b, mem_erase.mpr ⟨fun he => hab (h.trans he.symm), mem_univ b⟩⟩
    · exact ⟨a, mem_erase.mpr ⟨h, mem_univ a⟩⟩
  obtain ⟨q, hqmem, hq⟩ := exists_max_image (univ.erase p) D hnq
  have hpq : p ≠ q := (mem_erase.mp hqmem).1.symm
  let s := D q
  have hp' : ∀ k, D k ≤ D p := fun k => hp k (mem_univ k)
  have hq' : ∀ k, k ≠ p → D k ≤ s := fun k hk => hq k (mem_erase.mpr ⟨hk, mem_univ k⟩)
  have hs : 0 ≤ s := by
    have ha0 : 0 ≤ D a := by change 0 ≤ R 1 - C 0; rw [hC0, sub_zero]; exact Rlo _
    have hb0 : 0 ≤ D b := by
      change 0 ≤ R (n-1+1) - C (n-1)
      rw [show n-1+1 = n by omega, hR1]
      exact sub_nonneg.mpr (Chi (by omega))
    by_cases ha : a = p
    · exact hb0.trans (hq' b (fun he => hab (ha.trans he.symm)))
    · exact ha0.trans (hq' a ha)
  have hs' : s ≤ 1 := by
    change R (q.val+1) - C q.val ≤ 1
    linarith [Rhi (Nat.succ_le_of_lt q.isLt), Clo q.val]
  let P : Mat n := fun i j =>
    overlap (R i.val) (R (i.val+1)) (C j.val+s) (C (j.val+1)+s) +
    overlap (R i.val) (R (i.val+1)) (C j.val+(s-1)) (C (j.val+1)+(s-1))
  have hrow i : rowSum P i = r i := by
    unfold rowSum P
    rw [sum_add_distrib, overlap_sum hC _ _ (hR (Nat.le_succ _)),
      overlap_sum hC _ _ (hR (Nat.le_succ _)), hC0, hC1]
    simp only [zero_add]
    rw [show 1+(s-1) = s by ring, overlap_wrap (Rlo _) (hR (Nat.le_succ _))
      (Rhi (Nat.succ_le_of_lt i.isLt)) hs hs']
    change prefixSum r (i.val+1) - prefixSum r i.val = r i
    rw [pref_step]
    ring
  have hcol j : colSum P j = c j := by
    unfold colSum P
    rw [sum_add_distrib]
    simp_rw [overlap_shift, overlap_flip (R _ - _) (R _ - _), sub_eq_add_neg]
    rw [overlap_sum hR _ _ (hC (Nat.le_succ _)), overlap_sum hR _ _ (hC (Nat.le_succ _)), hR0, hR1]
    simp only [zero_add]
    rw [show -(s + -1) = 1-s by ring, show 1 + -s = 1-s by ring,
      show -s = (1-s)-1 by ring]
    rw [add_comm, overlap_wrap (Clo _) (hC (Nat.le_succ _))
      (Chi (Nat.succ_le_of_lt j.isLt)) (by linarith) (by linarith)]
    change prefixSum c (j.val+1) - prefixSum c j.val = c j
    rw [pref_step]
    ring
  have hnon i j : 0 ≤ P i j := add_nonneg (le_max_left ..) (le_max_left ..)
  have htotal : ∑ i, ∑ j, P i j = 1 := by
    change (∑ i, rowSum P i) = 1
    simp_rw [hrow, hr1]
  have hprob : IsProbabilityMatrix P := by
    refine ⟨fun i j => ⟨hnon i j, ?_⟩, htotal⟩
    rw [← htotal]
    exact (single_le_sum (fun k _ => hnon i k) (mem_univ j)).trans
      (single_le_sum (fun k _ => sum_nonneg (fun l _ => hnon k l)) (mem_univ i))
  have hv : delta P = 1 + gap r c p + gap r c q := by
    have hh : (∑ i, ∑ j, loss i j * P i j) =
        ∑ i, ∑ j, (cut p i j + cut q i j) * P i j := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases hz : P i j = 0
      · simp [hz]
      have ha : 0 < P i j := lt_of_le_of_ne (hnon i j) (Ne.symm hz)
      have he t (ht : t = s ∨ t = s-1)
          (hx : 0 < overlap (R i.val) (R (i.val+1)) (C j.val+t) (C (j.val+1)+t)) :=
        overlap_cut hR hC hpq (hp' q) (le_refl s) (fun k hk _ => hq' k hk)
          (fun k hk => Or.inl (by by_contra h; exact (not_lt_of_ge (hq' k h)) hk))
          (fun k l hk hl => by
            have he (m) (hm : s < D m) : m = p := by
              by_contra h
              exact (not_lt_of_ge (hq' m h)) hm
            exact (he k hk).trans (he l hl).symm)
          (Rlo _) (Chi (Nat.succ_le_of_lt j.isLt)) (Rhi (Nat.succ_le_of_lt p.isLt))
          (Rhi (Nat.succ_le_of_lt q.isLt)) (Clo _) (Clo _) t ht hx
      unfold P at ha
      by_cases hspos : 0 < overlap (R i.val) (R (i.val+1)) (C j.val+s) (C (j.val+1)+s)
      · rw [he s (Or.inl rfl) hspos]
      · rw [he (s-1) (Or.inr rfl) (by linarith)]
    simp_rw [add_mul, sum_add_distrib, cut_sum P r c hrow hcol] at hh
    rw [loss_sum P htotal] at hh
    linarith
  have upper (Q : Mat n) (hQ : IsProbabilityMatrix Q)
      (hQr : ∀ i, rowSum Q i = r i) (hQc : ∀ j, colSum Q j = c j)
      (i j : Fin n) (hij : i ≠ j) : delta Q ≤ 1 + gap r c i + gap r c j := by
    have hh : (∑ a, ∑ b, (cut i a b + cut j a b) * Q a b) ≤ ∑ a, ∑ b, loss a b * Q a b :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (dual hij) (hQ.1 a b).1
    simp_rw [add_mul, sum_add_distrib, cut_sum Q r c hQr hQc] at hh
    rw [loss_sum Q hQ.2] at hh
    linarith
  have hbnd (Q : Mat n) (hQ : IsProbabilityMatrix Q)
      (hQr : ∀ i, rowSum Q i = r i) (hQc : ∀ j, colSum Q j = c j) :
      delta Q ≤ maxBound hn r c := by
    unfold maxBound
    apply le_inf'
    intro ij hij
    have h : ij.1 < ij.2 := (mem_filter.mp hij).2
    exact upper Q hQ hQr hQc ij.1 ij.2 (ne_of_lt h)
  have he : maxBound hn r c = delta P := by
    apply le_antisymm _ (hbnd P hprob hrow hcol)
    rw [hv]
    rcases lt_or_gt_of_ne hpq with h | h
    · exact max_le_pair hn r c h
    · exact (max_le_pair hn r c h).trans_eq (by ring :
        1 + gap r c q + gap r c p = 1 + gap r c p + gap r c q)
  refine ⟨⟨P, hprob, hrow, hcol, he.symm⟩, ?_⟩
  intro x hx
  obtain ⟨Q,hQ,hQr,hQc,hδ⟩ := hx
  rw [← hδ]
  exact hbnd Q hQ hQr hQc

private def tr {n : ℕ} (P : Mat n) : Mat n := fun i j => P j i

private theorem tr_prob {n : ℕ} {P : Mat n} (h : IsProbabilityMatrix P) :
    IsProbabilityMatrix (tr P) :=
  ⟨fun i j => h.1 j i, (sum_comm (f := fun i j : Fin n => P j i)).trans h.2⟩

private theorem tr_delta {n : ℕ} (P : Mat n) : delta (tr P) = -delta P := by
  unfold delta
  rw [sum_comm, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | rfl | h
  · simp [tr, h, not_lt_of_gt h]
  · simp [tr]
  · simp [tr, h, not_lt_of_gt h]

private theorem min_eq_neg_max {n : ℕ} (hn : 2 ≤ n) (r c : Fin n → ℝ) :
    minBound hn r c = -maxBound hn c r := by
  unfold minBound maxBound
  apply le_antisymm
  · apply sup'_le
    intro ij hij
    exact neg_le_neg (inf'_le (fun pq : Fin n × Fin n => 1 + gap c r pq.1 + gap c r pq.2) hij)
  · rw [neg_le]
    apply le_inf'
    intro ij hij
    have hh := le_sup' (fun pq : Fin n × Fin n => -(1 + gap c r pq.1 + gap c r pq.2)) hij
    exact (neg_le_neg hh).trans_eq (neg_neg _)

private theorem lower_attained {n : ℕ} (hn : 2 ≤ n) (r c : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i)
    (hr1 : ∑ i, r i = 1) (hc1 : ∑ i, c i = 1) :
    IsLeast {x | ∃ P : Mat n, IsProbabilityMatrix P ∧
      (∀ i, rowSum P i = r i) ∧ (∀ j, colSum P j = c j) ∧ delta P = x}
      (minBound hn r c) := by
  obtain ⟨⟨P,hP,hPr,hPc,hd⟩, hu⟩ := upper_attained hn c r hc hr hc1 hr1
  rw [min_eq_neg_max]
  refine ⟨⟨tr P, tr_prob hP, hPc, hPr, by rw [tr_delta, hd]⟩, ?_⟩
  intro x hx
  obtain ⟨Q,hQ,hQr,hQc,hδ⟩ := hx
  have hh := hu (show delta (tr Q) ∈ _ from ⟨tr Q,tr_prob hQ,hQc,hQr,rfl⟩)
  rw [tr_delta, hδ] at hh
  exact neg_le.mp hh

theorem OMA.solution : type_of% @OMA.S_mo_234889_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn r c hr hc hr1 hc1
    exact ⟨upper_attained hn r c hr hc hr1 hc1, lower_attained hn r c hr hc hr1 hc1⟩
  · intro P _
    simp [delta, Fin.sum_univ_one]
  · intro P _
    have h0 : delta P = colSum P 0 - rowSum P 0 := by
      simp [delta, colSum, rowSum, Fin.sum_univ_two] <;> ring
    have h1 : delta P = rowSum P 1 - colSum P 1 := by
      simp [delta, colSum, rowSum, Fin.sum_univ_two] <;> ring
    exact ⟨h0, h1, by rw [← h0, ← h1, min_self]⟩
