import OMAStatements.S_mo_418348_c2


namespace OMA.P_mo_418348_c2

open Filter OMA.S_mo_418348_c2

/-! ### Section 1: Basic utilities on weightSum, meanWeight, and oscillation -/

private lemma weightSum_nonneg {V : Type*} {E : V → V → Prop} {w : V → V → ℝ} {p : ℕ → V}
    (hw : ∀ x y, E x y → 0 < w x y) (hp : IsWalk E p) (n : ℕ) :
    0 ≤ weightSum w p n :=
  Finset.sum_nonneg fun i _ => le_of_lt (hw _ _ (hp i))

private lemma weightSum_mono {V : Type*} {E : V → V → Prop} {w : V → V → ℝ} {p : ℕ → V}
    (hw : ∀ x y, E x y → 0 < w x y) (hp : IsWalk E p) {a b : ℕ} (hab : a ≤ b) :
    weightSum w p a ≤ weightSum w p b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    (fun i _ _ => le_of_lt (hw _ _ (hp i)))

private lemma weightSum_add {V : Type*} (w : V → V → ℝ) (p : ℕ → V) (a b : ℕ) :
    weightSum w p (a + b) =
      weightSum w p a + ∑ j ∈ Finset.range b, w (p (a + j)) (p (a + j + 1)) := by
  unfold weightSum
  rw [Finset.sum_range_add]

private lemma weightSum_shift {V : Type*} (w : V → V → ℝ) (p : ℕ → V) (k n : ℕ) :
    weightSum w (fun i => p (i + k)) n = weightSum w p (n + k) - weightSum w p k := by
  have h := weightSum_add w p k n
  rw [Nat.add_comm k n] at h
  have hsum : (∑ j ∈ Finset.range n, w (p (k + j)) (p (k + j + 1))) =
      weightSum w (fun i => p (i + k)) n := by
    unfold weightSum
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_comm k j]
    congr 1
    rw [Nat.add_right_comm]
  linarith

private lemma tendsto_const_div_nat (c : ℝ) :
    Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma tendsto_meanWeight_shift {V : Type*} {w : V → V → ℝ} {p : ℕ → V} {L : ℝ}
    (hp : Tendsto (meanWeight w p) atTop (nhds L)) (k : ℕ) :
    Tendsto (meanWeight w (fun i => p (i + k))) atTop (nhds L) := by
  have hratio : Tendsto (fun n : ℕ => ((n + k : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + (k : ℝ) / (n : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_nat (k : ℝ))
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hn0]
  have hshift : Tendsto (fun n : ℕ => meanWeight w p (n + k)) atTop (nhds L) :=
    hp.comp (tendsto_add_atTop_nat k)
  have hcomb : Tendsto
      (fun n : ℕ => meanWeight w p (n + k) * (((n + k : ℕ) : ℝ) / (n : ℝ)) -
        weightSum w p k / (n : ℝ)) atTop (nhds (L * 1 - 0)) :=
    (hshift.mul hratio).sub (tendsto_const_div_nat _)
  rw [mul_one, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnk0 : ((n + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold meanWeight
  rw [weightSum_shift, sub_div]
  congr 1
  field_simp [hnk0]

private lemma not_convergent_of_oscillate {f : ℕ → ℝ} {L₁ L₂ : ℝ} (hneq : L₁ ≠ L₂)
    (h1 : ∀ N : ℕ, ∃ n ≥ N, |f n - L₁| < |L₁ - L₂| / 4)
    (h2 : ∀ N : ℕ, ∃ n ≥ N, |f n - L₂| < |L₁ - L₂| / 4) :
    ¬ ∃ L : ℝ, Tendsto f atTop (nhds L) := by
  rintro ⟨L, hL⟩
  set δ : ℝ := |L₁ - L₂| / 4 with hδ_def
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hneq)) (by norm_num)
  rw [Metric.tendsto_atTop] at hL
  rcases hL δ hδ with ⟨N, hN⟩
  rcases h1 N with ⟨n₁, hn₁, hf₁⟩
  rcases h2 N with ⟨n₂, hn₂, hf₂⟩
  have hd₁ : |f n₁ - L| < δ := by simpa [Real.dist_eq] using hN n₁ hn₁
  have hd₂ : |f n₂ - L| < δ := by simpa [Real.dist_eq] using hN n₂ hn₂
  have hL₁ : |L - L₁| < 2 * δ := by
    have : L - L₁ = (L - f n₁) + (f n₁ - L₁) := by ring
    rw [this]
    calc |(L - f n₁) + (f n₁ - L₁)|
        ≤ |L - f n₁| + |f n₁ - L₁| := abs_add_le _ _
      _ = |f n₁ - L| + |f n₁ - L₁| := by rw [abs_sub_comm]
      _ < δ + δ := add_lt_add hd₁ hf₁
      _ = 2 * δ := by ring
  have hL₂ : |L - L₂| < 2 * δ := by
    have : L - L₂ = (L - f n₂) + (f n₂ - L₂) := by ring
    rw [this]
    calc |(L - f n₂) + (f n₂ - L₂)|
        ≤ |L - f n₂| + |f n₂ - L₂| := abs_add_le _ _
      _ = |f n₂ - L| + |f n₂ - L₂| := by rw [abs_sub_comm]
      _ < δ + δ := add_lt_add hd₂ hf₂
      _ = 2 * δ := by ring
  have htri : |L₁ - L₂| < 4 * δ := by
    have : L₁ - L₂ = (L₁ - L) + (L - L₂) := by ring
    rw [this]
    calc |(L₁ - L) + (L - L₂)|
        ≤ |L₁ - L| + |L - L₂| := abs_add_le _ _
      _ = |L - L₁| + |L - L₂| := by rw [abs_sub_comm]
      _ < 2 * δ + 2 * δ := add_lt_add hL₁ hL₂
      _ = 4 * δ := by ring
  linarith [show 4 * δ = |L₁ - L₂| by rw [hδ_def]; ring]

private lemma not_convergent_of_sep {f : ℕ → ℝ} {a b : ℝ} (hab : a < b)
    (h1 : ∀ N : ℕ, ∃ n ≥ N, f n ≤ a)
    (h2 : ∀ N : ℕ, ∃ n ≥ N, b ≤ f n) :
    ¬ ∃ L : ℝ, Tendsto f atTop (nhds L) := by
  rintro ⟨L, hL⟩
  set ε : ℝ := (b - a) / 2 with hε_def
  have hε : 0 < ε := by linarith [hε_def]
  rw [Metric.tendsto_atTop] at hL
  rcases hL ε hε with ⟨N, hN⟩
  rcases h1 N with ⟨n₁, hn₁, hf₁⟩
  rcases h2 N with ⟨n₂, hn₂, hf₂⟩
  have hd₁ : |f n₁ - L| < ε := by simpa [Real.dist_eq] using hN n₁ hn₁
  have hd₂ : |f n₂ - L| < ε := by simpa [Real.dist_eq] using hN n₂ hn₂
  rw [abs_lt] at hd₁ hd₂
  linarith [hε_def]

/-! ### Section 2: Chunk algebra and limitWalk engine -/

private def firstOr {V : Type*} : List V → V → V
  | [], next => next
  | a :: _, _ => a

private noncomputable def chunkWeight {V : Type*} (w : V → V → ℝ) : List V → V → ℝ
  | [], _ => 0
  | a :: t, next => w a (firstOr t next) + chunkWeight w t next

private def IsChunk {V : Type*} (E : V → V → Prop) : List V → V → Prop
  | [], _ => True
  | a :: t, next => E a (firstOr t next) ∧ IsChunk E t next

private lemma firstOr_append {V : Type*} (L₁ L₂ : List V) (next : V) :
    firstOr (L₁ ++ L₂) next = firstOr L₁ (firstOr L₂ next) := by
  cases L₁ <;> rfl

private lemma firstOr_of_ne_nil {V : Type*} {L : List V} (hL : 0 < L.length) (next : V) :
    firstOr L next = L[0]'hL := by
  cases L with
  | nil => simp at hL
  | cons a t => rfl

private lemma getElem_zero_append {V : Type*} (L₁ L₂ : List V)
    (h : 0 < (L₁ ++ L₂).length) (h₂ : 0 < L₂.length) :
    (L₁ ++ L₂)[0]'h = firstOr L₁ (L₂[0]'h₂) := by
  cases L₁ <;> rfl

private lemma chunkWeight_append {V : Type*} (w : V → V → ℝ) (L₁ L₂ : List V) (next : V) :
    chunkWeight w (L₁ ++ L₂) next =
      chunkWeight w L₁ (firstOr L₂ next) + chunkWeight w L₂ next := by
  induction L₁ with
  | nil => simp [chunkWeight]
  | cons a t ih =>
    simp only [List.cons_append, chunkWeight, firstOr_append, ih, add_assoc]

private lemma isChunk_append {V : Type*} (E : V → V → Prop) (L₁ L₂ : List V) (next : V) :
    IsChunk E (L₁ ++ L₂) next ↔ IsChunk E L₁ (firstOr L₂ next) ∧ IsChunk E L₂ next := by
  induction L₁ with
  | nil => simp [IsChunk]
  | cons a t ih =>
    simp only [List.cons_append, IsChunk, firstOr_append, ih, and_assoc]

private lemma isChunk_iff_fin {V : Type*} (E : V → V → Prop) (L : List V) (next : V) :
    IsChunk E L next ↔
      ∀ i : Fin L.length,
        E (L[i.1]'i.2) (if h : i.1 + 1 < L.length then L[i.1 + 1]'h else next) := by
  induction L with
  | nil =>
    simp [IsChunk]
  | cons a t ih =>
    simp only [IsChunk, ih, List.length_cons]
    constructor
    · rintro ⟨ha, ht⟩ i
      refine Fin.cases ?_ ?_ i
      · cases t with
        | nil => simpa [firstOr] using ha
        | cons b s => simpa [firstOr] using ha
      · intro j
        have hj := ht j
        simpa using hj
    · intro hall
      refine ⟨?_, ?_⟩
      · have h0 := hall 0
        cases t with
        | nil => simpa [firstOr] using h0
        | cons b s => simpa [firstOr] using h0
      · intro j
        have hj := hall j.succ
        simpa using hj

private lemma chunkWeight_eq_sum_fin {V : Type*} (w : V → V → ℝ) (L : List V) (next : V) :
    chunkWeight w L next =
      ∑ i : Fin L.length,
        w (L[i.1]'i.2) (if h : i.1 + 1 < L.length then L[i.1 + 1]'h else next) := by
  induction L with
  | nil => simp [chunkWeight]
  | cons a t ih =>
    rw [chunkWeight, ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    congr 1
    · cases t <;> simp [firstOr]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp

private lemma isChunk_of_isCycle {V : Type*} {E : V → V → Prop} {cyc : List V}
    (hc : IsCycle E cyc) :
    ∃ h : 0 < cyc.length, IsChunk E cyc (cyc[0]'h) := by
  rcases hc with ⟨h, hE⟩
  refine ⟨h, (isChunk_iff_fin E cyc (cyc[0]'h)).2 fun i => ?_⟩
  have hi := hE i
  by_cases hlt : i.1 + 1 < cyc.length
  · rw [dif_pos hlt]
    have hmod : (i.1 + 1) % cyc.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
    simpa [hmod] using hi
  · rw [dif_neg hlt]
    have heq : i.1 + 1 = cyc.length := by omega
    have hmod : (i.1 + 1) % cyc.length = 0 := by rw [heq, Nat.mod_self]
    simpa [hmod] using hi

private lemma isCycle_of_isChunk {V : Type*} {E : V → V → Prop} {cyc : List V}
    (h : 0 < cyc.length) (hc : IsChunk E cyc (cyc[0]'h)) :
    IsCycle E cyc := by
  refine ⟨h, fun i => ?_⟩
  have hfin := (isChunk_iff_fin E cyc (cyc[0]'h)).1 hc i
  by_cases hlt : i.1 + 1 < cyc.length
  · rw [dif_pos hlt] at hfin
    have hmod : (i.1 + 1) % cyc.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
    simpa [hmod] using hfin
  · rw [dif_neg hlt] at hfin
    have heq : i.1 + 1 = cyc.length := by omega
    have hmod : (i.1 + 1) % cyc.length = 0 := by rw [heq, Nat.mod_self]
    simpa [hmod] using hfin

private lemma chunkWeight_of_isCycle {V : Type*} (w : V → V → ℝ) {cyc : List V}
    (h : 0 < cyc.length) :
    chunkWeight w cyc (cyc[0]'h) = (cyc.length : ℝ) * cycleMean w cyc := by
  rw [chunkWeight_eq_sum_fin, cycleMean, dif_pos h]
  have hne : (cyc.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel₀ _ hne]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hlt : i.1 + 1 < cyc.length
  · rw [dif_pos hlt]
    have hmod : (i.1 + 1) % cyc.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
    simp [hmod]
  · rw [dif_neg hlt]
    have heq : i.1 + 1 = cyc.length := by omega
    have hmod : (i.1 + 1) % cyc.length = 0 := by rw [heq, Nat.mod_self]
    simp [hmod]

private lemma firstOr_replicate_flatten {V : Type*} (cyc : List V) (h : 0 < cyc.length) (r : ℕ) :
    firstOr (List.replicate r cyc).flatten (cyc[0]'h) = cyc[0]'h := by
  induction r with
  | zero => rfl
  | succ r _ =>
    rw [List.replicate_succ, List.flatten_cons, firstOr_append, firstOr_of_ne_nil h]

private lemma isChunk_replicate_flatten {V : Type*} {E : V → V → Prop} {cyc : List V}
    (h : 0 < cyc.length) (hc : IsChunk E cyc (cyc[0]'h)) (r : ℕ) :
    IsChunk E (List.replicate r cyc).flatten (cyc[0]'h) := by
  induction r with
  | zero => simp [IsChunk]
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, isChunk_append, firstOr_replicate_flatten cyc h r]
    exact ⟨hc, ih⟩

private lemma chunkWeight_replicate_flatten {V : Type*} (w : V → V → ℝ) {cyc : List V}
    (h : 0 < cyc.length) (r : ℕ) :
    chunkWeight w (List.replicate r cyc).flatten (cyc[0]'h) =
      (r : ℝ) * chunkWeight w cyc (cyc[0]'h) := by
  induction r with
  | zero => simp [chunkWeight]
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, chunkWeight_append,
      firstOr_replicate_flatten cyc h r, ih]
    push_cast
    ring

private lemma firstOr_dropLast_of_finiteWalk {V : Type*} {q : List V} {u v : V}
    (hhead : q.head? = some u) (hlast : q.getLast? = some v) :
    firstOr q.dropLast v = u := by
  cases q with
  | nil => simp at hhead
  | cons a t =>
    simp at hhead
    subst hhead
    cases t with
    | nil =>
      simp at hlast
      subst hlast
      rfl
    | cons b s =>
      simp [List.dropLast, firstOr]

private lemma isChunk_dropLast_of_finiteWalk {V : Type*} {E : V → V → Prop}
    {q : List V} {v : V} (hq : IsFiniteWalk E q) (hlast : q.getLast? = some v) :
    IsChunk E q.dropLast v := by
  rcases hq with ⟨hne, hedge⟩
  rw [isChunk_iff_fin]
  intro i
  have hlen_dl : q.dropLast.length = q.length - 1 := List.length_dropLast
  have hi_q : i.1 + 1 < q.length := by omega
  have hget_i : q.dropLast[i.1]'i.2 = q[i.1]'(Nat.lt_of_succ_lt hi_q) :=
    List.getElem_dropLast i.2
  rw [hget_i]
  by_cases hlt : i.1 + 1 < q.dropLast.length
  · rw [dif_pos hlt]
    rw [List.getElem_dropLast hlt]
    exact hedge i.1 hi_q
  · rw [dif_neg hlt]
    have heq : i.1 + 1 = q.length - 1 := by omega
    have hlast_eq : q[q.length - 1]'(by omega) = v := by
      have hgl := List.getLast?_eq_some_iff.1 hlast
      rcases hgl with ⟨l, hl⟩
      have hqlen : q.length = l.length + 1 := by rw [hl]; simp
      have : q[q.length - 1]'(by omega) = (l ++ [v])[l.length]'(by simp) := by
        simp [hl]
      simpa using this
    have : q[i.1 + 1]'hi_q = v := by
      have h1 : q[i.1 + 1]'hi_q = q[q.length - 1]'(by omega) := by congr 1
      rw [h1, hlast_eq]
    rw [← this]
    exact hedge i.1 hi_q

private def segList {V : Type*} (r : ℕ → V) (a b : ℕ) : List V :=
  (List.range (b - a)).map (fun j => r (a + j))

private lemma segList_length {V : Type*} (r : ℕ → V) (a b : ℕ) :
    (segList r a b).length = b - a := by
  simp [segList]

private lemma mem_segList {V : Type*} (r : ℕ → V) (a b : ℕ) (x : V) :
    x ∈ segList r a b ↔ ∃ t, a ≤ t ∧ t < b ∧ r t = x := by
  simp only [segList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨a + j, Nat.le_add_right a j, by omega, rfl⟩
  · rintro ⟨t, hat, htb, rfl⟩
    exact ⟨t - a, by omega, by congr 1; omega⟩

private lemma nodup_segList {V : Type*} {r : ℕ → V} (hr : Function.Injective r) (a b : ℕ) :
    (segList r a b).Nodup := by
  unfold segList
  refine List.Nodup.map ?_ List.nodup_range
  intro i j hij
  exact Nat.add_left_cancel (hr hij)

private lemma firstOr_segList {V : Type*} (r : ℕ → V) {a b : ℕ} (hab : a ≤ b) :
    firstOr (segList r a b) (r b) = r a := by
  by_cases h : a = b
  · subst h
    simp [segList, firstOr]
  · have hpos : 0 < (segList r a b).length := by simp [segList]; omega
    rw [firstOr_of_ne_nil hpos]
    simp [segList]

private lemma isChunk_segList {V : Type*} {E : V → V → Prop} {r : ℕ → V}
    (hr : IsWalk E r) {a b : ℕ} (hab : a ≤ b) :
    IsChunk E (segList r a b) (r b) := by
  rw [isChunk_iff_fin]
  intro i
  have hlen : (segList r a b).length = b - a := segList_length r a b
  have hi : i.1 < b - a := by omega
  have hget : (segList r a b)[i.1]'i.2 = r (a + i.1) := by simp [segList]
  rw [hget]
  by_cases hlt : i.1 + 1 < (segList r a b).length
  · rw [dif_pos hlt]
    have hget2 : (segList r a b)[i.1 + 1]'hlt = r (a + (i.1 + 1)) := by simp [segList]
    rw [hget2, ← Nat.add_assoc]
    exact hr (a + i.1)
  · rw [dif_neg hlt]
    have heq : a + i.1 + 1 = b := by omega
    simpa [heq] using hr (a + i.1)

private lemma chunkWeight_segList {V : Type*} (w : V → V → ℝ) (r : ℕ → V)
    {a b : ℕ} (hab : a ≤ b) :
    chunkWeight w (segList r a b) (r b) = weightSum w r b - weightSum w r a := by
  rw [chunkWeight_eq_sum_fin]
  have hadd := weightSum_add w r a (b - a)
  rw [Nat.add_sub_of_le hab] at hadd
  have hsum : (∑ i : Fin (segList r a b).length,
      w ((segList r a b)[i.1]'i.2)
        (if h : i.1 + 1 < (segList r a b).length then (segList r a b)[i.1 + 1]'h else r b)) =
      ∑ j ∈ Finset.range (b - a), w (r (a + j)) (r (a + j + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hlen : (segList r a b).length = b - a := segList_length r a b
    refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun i _ => ?_
    have hget : (segList r a b)[i.1]'i.2 = r (a + i.1) := by simp [segList]
    rw [hget]
    by_cases hlt : i.1 + 1 < (segList r a b).length
    · rw [dif_pos hlt]
      have hget2 : (segList r a b)[i.1 + 1]'hlt = r (a + (i.1 + 1)) := by simp [segList]
      rw [hget2]
      simp [Nat.add_assoc]
    · rw [dif_neg hlt]
      have heq : a + i.1 + 1 = b := by omega
      simp [heq]
  linarith

private lemma sum_eq_chunkWeight_shift {V : Type*} (w : V → V → ℝ) (p : ℕ → V)
    (L : List V) (next : V) :
    ∀ a : ℕ,
      (∀ (j : ℕ) (hj : j < L.length), p (a + j) = L[j]'hj) →
      p (a + L.length) = next →
      (∑ j ∈ Finset.range L.length, w (p (a + j)) (p (a + j + 1))) = chunkWeight w L next := by
  induction L with
  | nil =>
    intro a _ _
    simp [chunkWeight]
  | cons x t ih =>
    intro a hget hnext
    rw [List.length_cons, chunkWeight, Finset.sum_range_succ']
    have h0 : p (a + 0) = x := hget 0 (by simp)
    have h1 : p (a + 0 + 1) = firstOr t next := by
      cases t with
      | nil => simpa [firstOr] using hnext
      | cons y s =>
        have hy := hget 1 (by simp)
        simpa [firstOr] using hy
    have htail :
        (∑ k ∈ Finset.range t.length, w (p (a + (k + 1))) (p (a + (k + 1) + 1))) =
        chunkWeight w t next := by
      have ih' := ih (a + 1)
        (fun j hj => by
          have := hget (j + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
        (by
          have : a + 1 + t.length = a + (t.length + 1) := by omega
          rw [this]
          exact hnext)
      rw [← ih']
      refine Finset.sum_congr rfl fun k _ => ?_
      have hidx : a + (k + 1) = a + 1 + k := by omega
      rw [hidx]
    rw [htail, h0, h1, add_comm]

private lemma weightSum_eq_chunkWeight {V : Type*} (w : V → V → ℝ) (p : ℕ → V)
    (L : List V) (next : V)
    (hget : ∀ (j : ℕ) (hj : j < L.length), p j = L[j]'hj)
    (hnext : p L.length = next) :
    weightSum w p L.length = chunkWeight w L next := by
  simpa [weightSum] using sum_eq_chunkWeight_shift w p L next 0
    (fun j hj => by simpa using hget j hj) (by simpa using hnext)

private lemma len_ge_index {V : Type*} (P : ℕ → List V)
    (hgrow : ∀ k, (P k).length < (P (k + 1)).length) (k : ℕ) :
    k ≤ (P k).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hgrow k))

private def limitWalk {V : Type*} (P : ℕ → List V)
    (hgrow : ∀ k, (P k).length < (P (k + 1)).length) (n : ℕ) : V :=
  (P (n + 1))[n]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (len_ge_index P hgrow (n + 1)))

private lemma chain_len_mono {V : Type*} {P : ℕ → List V}
    (hgrow : ∀ k, (P k).length < (P (k + 1)).length) {a b : ℕ} (hab : a ≤ b) :
    (P a).length ≤ (P b).length := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (le_of_lt (hgrow _))

private lemma chain_getElem_eq {V : Type*} {P : ℕ → List V}
    (hgrow : ∀ k, (P k).length < (P (k + 1)).length)
    (hchain : ∀ k, ∃ s : List V, P (k + 1) = P k ++ s)
    {a b : ℕ} (hab : a ≤ b) (i : ℕ) (hi : i < (P a).length) :
    (P b)[i]'(lt_of_lt_of_le hi (chain_len_mono hgrow hab)) = (P a)[i]'hi := by
  induction hab with
  | refl => rfl
  | @step m hle ih =>
    rcases hchain m with ⟨s, hs⟩
    have hm : i < (P m).length := lt_of_lt_of_le hi (chain_len_mono hgrow hle)
    have hstep : (P (m + 1))[i]'(lt_of_lt_of_le hi (chain_len_mono hgrow (Nat.le_succ_of_le hle))) =
        (P m)[i]'hm := by
      simp [hs, List.getElem_append_left hm]
    rw [hstep, ih]

private lemma limitWalk_getElem {V : Type*} {P : ℕ → List V}
    (hgrow : ∀ k, (P k).length < (P (k + 1)).length)
    (hchain : ∀ k, ∃ s : List V, P (k + 1) = P k ++ s)
    (k i : ℕ) (hi : i < (P k).length) :
    limitWalk P hgrow i = (P k)[i]'hi := by
  unfold limitWalk
  by_cases hle : i + 1 ≤ k
  · exact (chain_getElem_eq hgrow hchain hle i _).symm
  · have hle' : k ≤ i + 1 := by omega
    exact chain_getElem_eq hgrow hchain hle' i hi

private lemma limitWalk_injective {V : Type*} {P : ℕ → List V}
    (hgrow : ∀ k, (P k).length < (P (k + 1)).length)
    (hchain : ∀ k, ∃ s : List V, P (k + 1) = P k ++ s)
    (hnodup : ∀ k, (P k).Nodup) :
    Function.Injective (limitWalk P hgrow) := by
  intro i j hij
  set k := max i j + 1
  have hi : i < (P k).length :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left i j)) (len_ge_index P hgrow k)
  have hj : j < (P k).length :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right i j)) (len_ge_index P hgrow k)
  rw [limitWalk_getElem hgrow hchain k i hi, limitWalk_getElem hgrow hchain k j hj] at hij
  exact (List.Nodup.getElem_inj_iff (hnodup k)).1 hij

private lemma limitWalk_isWalk {V : Type*} {E : V → V → Prop} {P : ℕ → List V}
    (hgrow : ∀ k, (P k).length < (P (k + 1)).length)
    (hchain : ∀ k, ∃ s : List V, P (k + 1) = P k ++ s)
    (hchunk : ∀ k, ∃ next, IsChunk E (P k) next) :
    IsWalk E (limitWalk P hgrow) := by
  intro i
  set k := i + 2
  have hi1 : i + 1 < (P k).length :=
    lt_of_lt_of_le (by omega : i + 1 < k) (len_ge_index P hgrow k)
  have hi : i < (P k).length := Nat.lt_of_succ_lt hi1
  rw [limitWalk_getElem hgrow hchain k i hi, limitWalk_getElem hgrow hchain k (i + 1) hi1]
  rcases hchunk k with ⟨next, hck⟩
  have hfin := (isChunk_iff_fin E (P k) next).1 hck ⟨i, hi⟩
  simpa [dif_pos hi1] using hfin

/-! ### Section 3: Clause (1) - Parent square-subsequence equivalence -/

private lemma tendsto_nat_sqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b ^ 2, fun n hn => ?_⟩
  exact Nat.le_sqrt.2 (by simpa [sq] using hn)

private lemma clause1 :
    ∀ (V : Type*) (E : V → V → Prop) (w : V → V → ℝ) (p : ℕ → V),
      (∀ x y, E x y → 0 < w x y) → IsWalk E p →
      ∀ L : ℝ,
        Tendsto (meanWeight w p) atTop (nhds L) ↔
        Tendsto (fun k : ℕ => meanWeight w p (k ^ 2)) atTop (nhds L) := by
  intro V E w p hw hp L
  constructor
  · intro hL
    have hsq : Tendsto (fun k : ℕ => k ^ 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b, fun k hk => le_trans hk (Nat.le_self_pow (by norm_num) k)⟩
    exact hL.comp hsq
  · intro hsq
    have hsq_succ : Tendsto (fun k : ℕ => meanWeight w p ((k + 1) ^ 2)) atTop (nhds L) :=
      hsq.comp (tendsto_add_atTop_nat 1)
    have hratio1 : Tendsto (fun k : ℕ => (k : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub ((tendsto_const_div_nat 1).comp (tendsto_add_atTop_nat 1))
      rw [sub_zero] at h1
      refine h1.congr fun k => ?_
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hk1]
      ring
    have hratio2 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / (k : ℝ)) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_div_nat 1)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hk0]
    have hlow_k : Tendsto
        (fun k : ℕ => meanWeight w p (k ^ 2) * (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ 2))
        atTop (nhds L) := by
      simpa using hsq.mul (hratio1.pow 2)
    have hhigh_k : Tendsto
        (fun k : ℕ => meanWeight w p ((k + 1) ^ 2) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2))
        atTop (nhds L) := by
      simpa using hsq_succ.mul (hratio2.pow 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hlow_k.comp tendsto_nat_sqrt_atTop) (hhigh_k.comp tendsto_nat_sqrt_atTop) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [Function.comp_apply]
      set k := Nat.sqrt n
      have hk1 : 1 ≤ k := Nat.le_sqrt.2 (by omega)
      have hkn : k ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
      have hnk1 : n ≤ (k + 1) ^ 2 := by
        have hlt := Nat.lt_succ_sqrt n
        have : n < (k + 1) ^ 2 := by simpa [sq] using hlt
        omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle_w : weightSum w p (k ^ 2) ≤ weightSum w p n := weightSum_mono hw hp hkn
      have hnn_w : 0 ≤ weightSum w p (k ^ 2) := weightSum_nonneg hw hp (k ^ 2)
      have hle_r : (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnk1
      unfold meanWeight
      have hsimp : weightSum w p (k ^ 2) / ((k ^ 2 : ℕ) : ℝ) *
          ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ 2 =
          weightSum w p (k ^ 2) / (((k + 1 : ℕ) : ℝ) ^ 2) := by
        push_cast
        have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have hk10 : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hk0, hk10]
      rw [hsimp]
      calc weightSum w p (k ^ 2) / ((k + 1 : ℕ) : ℝ) ^ 2
          ≤ weightSum w p (k ^ 2) / (n : ℝ) :=
            div_le_div_of_nonneg_left hnn_w hn_pos hle_r
        _ ≤ weightSum w p n / (n : ℝ) :=
            div_le_div_of_nonneg_right hle_w (le_of_lt hn_pos)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [Function.comp_apply]
      set k := Nat.sqrt n
      have hk1 : 1 ≤ k := Nat.le_sqrt.2 (by omega)
      have hkn : k ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
      have hnk1 : n ≤ (k + 1) ^ 2 := by
        have hlt := Nat.lt_succ_sqrt n
        have : n < (k + 1) ^ 2 := by simpa [sq] using hlt
        omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle_w : weightSum w p n ≤ weightSum w p ((k + 1) ^ 2) := weightSum_mono hw hp hnk1
      have hnn_w : 0 ≤ weightSum w p ((k + 1) ^ 2) := weightSum_nonneg hw hp ((k + 1) ^ 2)
      have hle_r : (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hkn
      unfold meanWeight
      have hsimp : weightSum w p ((k + 1) ^ 2) / (((k + 1) ^ 2 : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2 =
          weightSum w p ((k + 1) ^ 2) / ((k : ℝ) ^ 2) := by
        push_cast
        have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have hk10 : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hk0, hk10]
      rw [hsimp]
      calc weightSum w p n / (n : ℝ)
          ≤ weightSum w p ((k + 1) ^ 2) / (n : ℝ) :=
            div_le_div_of_nonneg_right hle_w (le_of_lt hn_pos)
        _ ≤ weightSum w p ((k + 1) ^ 2) / (k : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left hnn_w (pow_pos hk_pos 2) hle_r

/-! ### Section 4: Clause (2) - Finite strongly connected digraph characterization -/

private lemma hasPotential_imp_allWalksConv {V : Type*} [Fintype V]
    {E : V → V → Prop} {w : V → V → ℝ}
    (hpot : ∃ μ : ℝ, HasCohomologousPotential E w μ) :
    ∀ p : ℕ → V, IsWalk E p → ∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L) := by
  rcases hpot with ⟨μ, φ, hφ⟩
  intro p hp
  refine ⟨μ, ?_⟩
  have htel : ∀ n : ℕ, weightSum w p n = (n : ℝ) * μ + φ (p n) - φ (p 0) := by
    intro n
    induction n with
    | zero => simp [weightSum]
    | succ n ih =>
      rw [weightSum, Finset.sum_range_succ]
      change weightSum w p n + w (p n) (p (n + 1)) = _
      rw [ih, hφ _ _ (hp n)]
      push_cast
      ring
  set M : ℝ := ∑ v : V, |φ v|
  have hbound : ∀ v : V, |φ v| ≤ M := fun v =>
    Finset.single_le_sum (fun x _ => abs_nonneg (φ x)) (Finset.mem_univ v)
  have hdiff : Tendsto (fun n : ℕ => meanWeight w p n - μ) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_nat (2 * M))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    unfold meanWeight
    rw [htel n]
    have hrewrite : ((n : ℝ) * μ + φ (p n) - φ (p 0)) / (n : ℝ) - μ =
        (φ (p n) - φ (p 0)) / (n : ℝ) := by
      field_simp [hn0]
      ring
    rw [hrewrite, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
    calc |φ (p n) - φ (p 0)|
        ≤ |φ (p n)| + |φ (p 0)| := abs_sub _ _
      _ ≤ M + M := add_le_add (hbound (p n)) (hbound (p 0))
      _ = 2 * M := by ring
  simpa using hdiff.add_const μ

private lemma eventually_periodic_converges {V : Type*} (w : V → V → ℝ) (p : ℕ → V)
    {N T : ℕ} (hT : 0 < T) (hper : ∀ i ≥ N, p (i + T) = p i) :
    ∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L) := by
  have hper_mul : ∀ k j : ℕ, p (N + k * T + j) = p (N + j) := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      have hidx : N + (k + 1) * T + j = (N + k * T + j) + T := by ring
      rw [hidx, hper _ (by omega), ih j]
  set S : ℝ := ∑ j ∈ Finset.range T, w (p (N + j)) (p (N + j + 1))
  set L : ℝ := S / (T : ℝ)
  set B : ℝ := ∑ j ∈ Finset.range T, |w (p (N + j)) (p (N + j + 1))|
  have hblocks : ∀ k : ℕ, weightSum w p (N + k * T) = weightSum w p N + (k : ℝ) * S := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hidx : N + (k + 1) * T = (N + k * T) + T := by ring
      rw [hidx, weightSum_add, ih]
      have hseg : (∑ j ∈ Finset.range T, w (p (N + k * T + j)) (p (N + k * T + j + 1))) = S := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 := hper_mul k j
        have h2 := hper_mul k (j + 1)
        rw [← Nat.add_assoc, ← Nat.add_assoc N j 1] at h2
        rw [h1, h2]
      rw [hseg]
      push_cast
      ring
  refine ⟨L, ?_⟩
  set C : ℝ := |weightSum w p N| + ((N : ℝ) + (T : ℝ)) * |L| + B
  have hdiff : Tendsto (fun n : ℕ => meanWeight w p n - L) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_nat C)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hN : N ≤ n := le_trans (le_max_left N 1) hn
    have h1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let q := (n - N) / T
    let r := (n - N) % T
    have hr_lt : r < T := Nat.mod_lt (n - N) hT
    have hdiv : n = N + q * T + r := by
      have hdm : T * q + r = n - N := Nat.div_add_mod (n - N) T
      rw [Nat.mul_comm] at hdm
      omega
    have hrem_bound :
        |∑ j ∈ Finset.range r, w (p (N + q * T + j)) (p (N + q * T + j + 1))| ≤ B := by
      calc |∑ j ∈ Finset.range r, w (p (N + q * T + j)) (p (N + q * T + j + 1))|
          ≤ ∑ j ∈ Finset.range r, |w (p (N + q * T + j)) (p (N + q * T + j + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range r, |w (p (N + j)) (p (N + j + 1))| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have h1 := hper_mul q j
            have h2 := hper_mul q (j + 1)
            rw [← Nat.add_assoc, ← Nat.add_assoc N j 1] at h2
            rw [h1, h2]
        _ ≤ B := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_of_lt hr_lt))
            (fun _ _ _ => abs_nonneg _)
    have hqS : (q : ℝ) * S = (n : ℝ) * L - ((N : ℝ) + (r : ℝ)) * L := by
      have hcast : (n : ℝ) = (N : ℝ) + (q : ℝ) * (T : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
      have hSL : S = (T : ℝ) * L := by
        dsimp only [L]
        field_simp [hT0]
      rw [hSL, hcast]
      ring
    have hws : weightSum w p n =
        weightSum w p N + (q : ℝ) * S +
          ∑ j ∈ Finset.range r, w (p (N + q * T + j)) (p (N + q * T + j + 1)) := by
      conv_lhs => rw [hdiv]
      rw [weightSum_add, hblocks q]
    unfold meanWeight
    have hrew : weightSum w p n / (n : ℝ) - L =
        (weightSum w p N - ((N : ℝ) + (r : ℝ)) * L +
          ∑ j ∈ Finset.range r, w (p (N + q * T + j)) (p (N + q * T + j + 1))) / (n : ℝ) := by
      rw [hws, hqS]
      field_simp [hn0]
      ring
    rw [hrew, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
    have hr_le : (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_of_lt hr_lt
    have hnr_nn : 0 ≤ (N : ℝ) + (r : ℝ) := by positivity
    calc |weightSum w p N - ((N : ℝ) + (r : ℝ)) * L +
            ∑ j ∈ Finset.range r, w (p (N + q * T + j)) (p (N + q * T + j + 1))|
        ≤ |weightSum w p N - ((N : ℝ) + (r : ℝ)) * L| +
            |∑ j ∈ Finset.range r, w (p (N + q * T + j)) (p (N + q * T + j + 1))| :=
          abs_add_le _ _
      _ ≤ (|weightSum w p N| + |((N : ℝ) + (r : ℝ)) * L|) + B :=
          add_le_add (abs_sub _ _) hrem_bound
      _ = |weightSum w p N| + ((N : ℝ) + (r : ℝ)) * |L| + B := by
          rw [abs_mul, abs_of_nonneg hnr_nn]
      _ ≤ |weightSum w p N| + ((N : ℝ) + (T : ℝ)) * |L| + B := by
          gcongr
  simpa using hdiff.add_const L

private lemma isAperiodic_of_not_convergent {V : Type*} {w : V → V → ℝ} {p : ℕ → V}
    (hnc : ¬ ∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L)) :
    IsAperiodic p := by
  intro N T hT
  by_contra h
  push Not at h
  exact hnc (eventually_periodic_converges w p hT h)

private lemma allAperiodicConv_imp_allCyclesEqual {V : Type*}
    {E : V → V → Prop} {w : V → V → ℝ}
    (hsc : IsStronglyConnected E)
    (hap : ∀ p : ℕ → V, IsWalk E p → IsAperiodic p →
      ∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L)) :
    ∃ μ : ℝ, ∀ c : List V, IsCycle E c → cycleMean w c = μ := by
  classical
  by_cases hex : ∃ c : List V, IsCycle E c
  · rcases hex with ⟨c₁, hc₁⟩
    refine ⟨cycleMean w c₁, fun c₂ hc₂ => ?_⟩
    by_contra hneq
    set μ₁ : ℝ := cycleMean w c₁
    set μ₂ : ℝ := cycleMean w c₂
    have hμ_neq : μ₁ ≠ μ₂ := Ne.symm hneq
    set δ : ℝ := |μ₁ - μ₂| / 4
    have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hμ_neq)) (by norm_num)
    rcases isChunk_of_isCycle hc₁ with ⟨hd₁, hck₁⟩
    rcases isChunk_of_isCycle hc₂ with ⟨hd₂, hck₂⟩
    set v₁ : V := c₁[0]'hd₁
    set v₂ : V := c₂[0]'hd₂
    rcases hsc v₁ v₂ with ⟨q₁₂, hq₁₂, hq₁₂_h, hq₁₂_l⟩
    rcases hsc v₂ v₁ with ⟨q₂₁, hq₂₁, hq₂₁_h, hq₂₁_l⟩
    have hfo₁₂ : firstOr q₁₂.dropLast v₂ = v₁ :=
      firstOr_dropLast_of_finiteWalk hq₁₂_h hq₁₂_l
    have hfo₂₁ : firstOr q₂₁.dropLast v₁ = v₂ :=
      firstOr_dropLast_of_finiteWalk hq₂₁_h hq₂₁_l
    have hck₁₂ : IsChunk E q₁₂.dropLast v₂ := isChunk_dropLast_of_finiteWalk hq₁₂ hq₁₂_l
    have hck₂₁ : IsChunk E q₂₁.dropLast v₁ := isChunk_dropLast_of_finiteWalk hq₂₁ hq₂₁_l
    set L₁₂ : ℕ := q₁₂.dropLast.length
    set L₂₁ : ℕ := q₂₁.dropLast.length
    set W₁₂ : ℝ := chunkWeight w q₁₂.dropLast v₂
    set W₂₁ : ℝ := chunkWeight w q₂₁.dropLast v₁
    let pickR : ℕ → ℝ → ℝ → ℕ := fun len wt mu =>
      Nat.floor (|wt - (len : ℝ) * mu| / δ) + 1
    let st : ℕ → ℕ × ℝ := Nat.rec (0, 0) fun k acc =>
      if k % 2 = 0 then
        let r := pickR (acc.1 + L₁₂) (acc.2 + W₁₂) μ₁
        (acc.1 + r * c₁.length + L₁₂, acc.2 + (r : ℝ) * ((c₁.length : ℝ) * μ₁) + W₁₂)
      else
        let r := pickR (acc.1 + L₂₁) (acc.2 + W₂₁) μ₂
        (acc.1 + r * c₂.length + L₂₁, acc.2 + (r : ℝ) * ((c₂.length : ℝ) * μ₂) + W₂₁)
    let blk : ℕ → List V := fun k =>
      if k % 2 = 0 then
        let r := pickR ((st k).1 + L₁₂) ((st k).2 + W₁₂) μ₁
        (List.replicate r c₁).flatten ++ q₁₂.dropLast
      else
        let r := pickR ((st k).1 + L₂₁) ((st k).2 + W₂₁) μ₂
        (List.replicate r c₂).flatten ++ q₂₁.dropLast
    let nxt : ℕ → V := fun k => if k % 2 = 0 then v₁ else v₂
    have hblk_pos : ∀ k, 0 < (blk k).length := by
      intro k
      dsimp only [blk]
      split_ifs
      · simp only [List.length_append, List.length_flatten, List.map_replicate,
          List.sum_replicate, smul_eq_mul]
        have hr : 1 ≤ pickR ((st k).1 + L₁₂) ((st k).2 + W₁₂) μ₁ := Nat.succ_le_succ (Nat.zero_le _)
        have hmul : 1 ≤ pickR ((st k).1 + L₁₂) ((st k).2 + W₁₂) μ₁ * c₁.length :=
          Nat.mul_pos hr hd₁
        omega
      · simp only [List.length_append, List.length_flatten, List.map_replicate,
          List.sum_replicate, smul_eq_mul]
        have hr : 1 ≤ pickR ((st k).1 + L₂₁) ((st k).2 + W₂₁) μ₂ := Nat.succ_le_succ (Nat.zero_le _)
        have hmul : 1 ≤ pickR ((st k).1 + L₂₁) ((st k).2 + W₂₁) μ₂ * c₂.length :=
          Nat.mul_pos hr hd₂
        omega
    have hfo_r1 : ∀ r, firstOr (List.replicate r c₁).flatten v₁ = v₁ :=
      firstOr_replicate_flatten c₁ hd₁
    have hfo_r2 : ∀ r, firstOr (List.replicate r c₂).flatten v₂ = v₂ :=
      firstOr_replicate_flatten c₂ hd₂
    have hcw_r1 : ∀ r,
        chunkWeight w (List.replicate r c₁).flatten v₁ = (r : ℝ) * ((c₁.length : ℝ) * μ₁) := by
      intro r
      change chunkWeight w (List.replicate r c₁).flatten (c₁[0]'hd₁) = _
      rw [chunkWeight_replicate_flatten w hd₁ r, chunkWeight_of_isCycle w hd₁]
    have hcw_r2 : ∀ r,
        chunkWeight w (List.replicate r c₂).flatten v₂ = (r : ℝ) * ((c₂.length : ℝ) * μ₂) := by
      intro r
      change chunkWeight w (List.replicate r c₂).flatten (c₂[0]'hd₂) = _
      rw [chunkWeight_replicate_flatten w hd₂ r, chunkWeight_of_isCycle w hd₂]
    have hblk_head : ∀ k, firstOr (blk k) (nxt (k + 1)) = nxt k := by
      intro k
      dsimp only [blk, nxt]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [hk, hk1, ↓reduceIte, firstOr_append, hfo₁₂, hfo_r1]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [hk, hk1, ↓reduceIte, firstOr_append, hfo₂₁, hfo_r2]
    have hblk_chunk : ∀ k, IsChunk E (blk k) (nxt (k + 1)) := by
      intro k
      dsimp only [blk, nxt]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [hk, hk1, ↓reduceIte, isChunk_append, hfo₁₂]
        exact ⟨isChunk_replicate_flatten hd₁ hck₁ _, hck₁₂⟩
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [hk, hk1, ↓reduceIte, isChunk_append, hfo₂₁]
        exact ⟨isChunk_replicate_flatten hd₂ hck₂ _, hck₂₁⟩
    let P : ℕ → List V := Nat.rec [] fun k acc => acc ++ blk k
    have hgrow : ∀ k, (P k).length < (P (k + 1)).length := by
      intro k
      change (P k).length < (P k ++ blk k).length
      rw [List.length_append]
      exact Nat.lt_add_of_pos_right (hblk_pos k)
    have hchain : ∀ k, ∃ s, P (k + 1) = P k ++ s := fun k => ⟨blk k, rfl⟩
    have hP_chunk : ∀ k, IsChunk E (P k) (nxt k) := by
      intro k
      induction k with
      | zero => simp [P, IsChunk]
      | succ k ih =>
        change IsChunk E (P k ++ blk k) (nxt (k + 1))
        rw [isChunk_append, hblk_head k]
        exact ⟨ih, hblk_chunk k⟩
    have hP_stats : ∀ k, (P k).length = (st k).1 ∧ chunkWeight w (P k) (nxt k) = (st k).2 := by
      intro k
      induction k with
      | zero => simp [P, st, chunkWeight]
      | succ k ih =>
        rcases ih with ⟨hlen, hwt⟩
        change (P k ++ blk k).length = (st (k + 1)).1 ∧
          chunkWeight w (P k ++ blk k) (nxt (k + 1)) = (st (k + 1)).2
        rw [List.length_append, chunkWeight_append, hblk_head k, hlen, hwt]
        dsimp only [blk, st, nxt]
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          simp only [hk, hk1, ↓reduceIte, List.length_append, List.length_flatten,
            List.map_replicate, List.sum_replicate, smul_eq_mul, chunkWeight_append, hfo₁₂,
            hcw_r1]
          exact ⟨by omega, by ring⟩
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp only [hk, hk1, ↓reduceIte, List.length_append, List.length_flatten,
            List.map_replicate, List.sum_replicate, smul_eq_mul, chunkWeight_append, hfo₂₁,
            hcw_r2]
          exact ⟨by omega, by ring⟩
    let p : ℕ → V := limitWalk P hgrow
    have hp_walk : IsWalk E p :=
      limitWalk_isWalk hgrow hchain (fun k => ⟨nxt k, hP_chunk k⟩)
    have hp_ws : ∀ k, weightSum w p (P k).length = (st k).2 := by
      intro k
      rw [← (hP_stats k).2]
      refine weightSum_eq_chunkWeight w p (P k) (nxt k)
        (fun j hj => limitWalk_getElem hgrow hchain k j hj) ?_
      have hlen_lt : (P k).length < (P (k + 1)).length := hgrow k
      dsimp only [p]
      rw [limitWalk_getElem hgrow hchain (k + 1) (P k).length hlen_lt]
      have hget : (P (k + 1))[(P k).length]'hlen_lt = (blk k)[0]'(hblk_pos k) := by
        change (P k ++ blk k)[(P k).length]'hlen_lt = _
        simp
      rw [hget, ← firstOr_of_ne_nil (hblk_pos k) (nxt (k + 1)), hblk_head k]
    have hclose : ∀ k,
        (k % 2 = 0 → |meanWeight w p (P (k + 1)).length - μ₁| < δ) ∧
        (k % 2 ≠ 0 → |meanWeight w p (P (k + 1)).length - μ₂| < δ) := by
      intro k
      have hlen1 := (hP_stats (k + 1)).1
      have hws1 := hp_ws (k + 1)
      have hst_step : st (k + 1) =
          if k % 2 = 0 then
            let r := pickR ((st k).1 + L₁₂) ((st k).2 + W₁₂) μ₁
            ((st k).1 + r * c₁.length + L₁₂, (st k).2 + (r : ℝ) * ((c₁.length : ℝ) * μ₁) + W₁₂)
          else
            let r := pickR ((st k).1 + L₂₁) ((st k).2 + W₂₁) μ₂
            ((st k).1 + r * c₂.length + L₂₁, (st k).2 + (r : ℝ) * ((c₂.length : ℝ) * μ₂) + W₂₁) :=
        rfl
      constructor
      · intro hk
        set r := pickR ((st k).1 + L₁₂) ((st k).2 + W₁₂) μ₁
        have hst1_eq : st (k + 1) =
            ((st k).1 + r * c₁.length + L₁₂, (st k).2 + (r : ℝ) * ((c₁.length : ℝ) * μ₁) + W₁₂) := by
          rw [hst_step, if_pos hk]
        have hst1_1 : (st (k + 1)).1 = (st k).1 + r * c₁.length + L₁₂ := congrArg Prod.fst hst1_eq
        have hst1_2 : (st (k + 1)).2 = (st k).2 + (r : ℝ) * ((c₁.length : ℝ) * μ₁) + W₁₂ :=
          congrArg Prod.snd hst1_eq
        have hden_pos : (0 : ℝ) < ((P (k + 1)).length : ℝ) := by
          exact Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (hgrow k))
        have hden0 : ((P (k + 1)).length : ℝ) ≠ 0 := ne_of_gt hden_pos
        have hden_eq : ((P (k + 1)).length : ℝ) =
            ((st k).1 : ℝ) + (r : ℝ) * (c₁.length : ℝ) + (L₁₂ : ℝ) := by
          rw [hlen1, hst1_1]; push_cast; ring
        have hrew : meanWeight w p (P (k + 1)).length - μ₁ =
            (((st k).2 + W₁₂) - (((st k).1 + L₁₂ : ℕ) : ℝ) * μ₁) / ((P (k + 1)).length : ℝ) := by
          have hnum : weightSum w p (P (k + 1)).length - ((P (k + 1)).length : ℝ) * μ₁ =
              ((st k).2 + W₁₂) - (((st k).1 + L₁₂ : ℕ) : ℝ) * μ₁ := by
            rw [hws1, hst1_2, hden_eq]; push_cast; ring
          unfold meanWeight
          rw [← hnum, sub_div, mul_div_cancel_left₀ _ hden0]
        rw [hrew, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
        have hfl : |((st k).2 + W₁₂) - (((st k).1 + L₁₂ : ℕ) : ℝ) * μ₁| / δ < (r : ℝ) := by
          have := Nat.lt_floor_add_one (|((st k).2 + W₁₂) - (((st k).1 + L₁₂ : ℕ) : ℝ) * μ₁| / δ)
          exact_mod_cast this
        have hr_le : r ≤ (P (k + 1)).length := by
          rw [hlen1, hst1_1]
          have : r ≤ r * c₁.length := Nat.le_mul_of_pos_right r hd₁
          omega
        calc |((st k).2 + W₁₂) - (((st k).1 + L₁₂ : ℕ) : ℝ) * μ₁|
            < δ * (r : ℝ) := by
              rw [div_lt_iff₀ hδ] at hfl
              linarith
          _ ≤ δ * ((P (k + 1)).length : ℝ) := by
              gcongr
      · intro hk
        set r := pickR ((st k).1 + L₂₁) ((st k).2 + W₂₁) μ₂
        have hst1_eq : st (k + 1) =
            ((st k).1 + r * c₂.length + L₂₁, (st k).2 + (r : ℝ) * ((c₂.length : ℝ) * μ₂) + W₂₁) := by
          rw [hst_step, if_neg hk]
        have hst1_1 : (st (k + 1)).1 = (st k).1 + r * c₂.length + L₂₁ := congrArg Prod.fst hst1_eq
        have hst1_2 : (st (k + 1)).2 = (st k).2 + (r : ℝ) * ((c₂.length : ℝ) * μ₂) + W₂₁ :=
          congrArg Prod.snd hst1_eq
        have hden_pos : (0 : ℝ) < ((P (k + 1)).length : ℝ) := by
          exact Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (hgrow k))
        have hden0 : ((P (k + 1)).length : ℝ) ≠ 0 := ne_of_gt hden_pos
        have hden_eq : ((P (k + 1)).length : ℝ) =
            ((st k).1 : ℝ) + (r : ℝ) * (c₂.length : ℝ) + (L₂₁ : ℝ) := by
          rw [hlen1, hst1_1]; push_cast; ring
        have hrew : meanWeight w p (P (k + 1)).length - μ₂ =
            (((st k).2 + W₂₁) - (((st k).1 + L₂₁ : ℕ) : ℝ) * μ₂) / ((P (k + 1)).length : ℝ) := by
          have hnum : weightSum w p (P (k + 1)).length - ((P (k + 1)).length : ℝ) * μ₂ =
              ((st k).2 + W₂₁) - (((st k).1 + L₂₁ : ℕ) : ℝ) * μ₂ := by
            rw [hws1, hst1_2, hden_eq]; push_cast; ring
          unfold meanWeight
          rw [← hnum, sub_div, mul_div_cancel_left₀ _ hden0]
        rw [hrew, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
        have hfl : |((st k).2 + W₂₁) - (((st k).1 + L₂₁ : ℕ) : ℝ) * μ₂| / δ < (r : ℝ) := by
          have := Nat.lt_floor_add_one (|((st k).2 + W₂₁) - (((st k).1 + L₂₁ : ℕ) : ℝ) * μ₂| / δ)
          exact_mod_cast this
        have hr_le : r ≤ (P (k + 1)).length := by
          rw [hlen1, hst1_1]
          have : r ≤ r * c₂.length := Nat.le_mul_of_pos_right r hd₂
          omega
        calc |((st k).2 + W₂₁) - (((st k).1 + L₂₁ : ℕ) : ℝ) * μ₂|
            < δ * (r : ℝ) := by
              rw [div_lt_iff₀ hδ] at hfl
              linarith
          _ ≤ δ * ((P (k + 1)).length : ℝ) := by
              gcongr
    have hnc : ¬ ∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L) := by
      refine not_convergent_of_oscillate hμ_neq ?_ ?_
      · intro N
        refine ⟨(P (2 * N + 1)).length, ?_, (hclose (2 * N)).1 (by omega)⟩
        have := len_ge_index P hgrow (2 * N + 1)
        omega
      · intro N
        refine ⟨(P (2 * N + 2)).length, ?_, (hclose (2 * N + 1)).2 (by omega)⟩
        have := len_ge_index P hgrow (2 * N + 2)
        omega
    exact hnc (hap p hp_walk (isAperiodic_of_not_convergent hnc))
  · refine ⟨0, fun c hc => (hex ⟨c, hc⟩).elim⟩

private lemma allCyclesEqual_imp_hasPotential {V : Type*}
    {E : V → V → Prop} {w : V → V → ℝ}
    (hsc : IsStronglyConnected E)
    (hcyc : ∃ μ : ℝ, ∀ c : List V, IsCycle E c → cycleMean w c = μ) :
    ∃ μ : ℝ, HasCohomologousPotential E w μ := by
  classical
  rcases hcyc with ⟨μ, hμ⟩
  by_cases hne : Nonempty V
  · rcases hne with ⟨v₀⟩
    let sw : List V → V → ℝ := fun L next => chunkWeight w L next - (L.length : ℝ) * μ
    have hsw_append : ∀ L₁ L₂ next,
        sw (L₁ ++ L₂) next = sw L₁ (firstOr L₂ next) + sw L₂ next := by
      intro L₁ L₂ next
      dsimp only [sw]
      rw [chunkWeight_append, List.length_append]
      push_cast
      ring
    have hsw_loop : ∀ (L : List V) (v : V),
        IsChunk E L v → firstOr L v = v → sw L v = 0 := by
      intro L v hck hfo
      cases L with
      | nil => simp [sw, chunkWeight]
      | cons a t =>
        have ha : a = v := hfo
        subst ha
        have hpos : 0 < (a :: t).length := by simp
        have h0 : (a :: t)[0]'hpos = a := rfl
        have hcycL : IsCycle E (a :: t) := isCycle_of_isChunk hpos (by simpa [h0] using hck)
        have hcw := chunkWeight_of_isCycle w hpos
        rw [hμ _ hcycL] at hcw
        change chunkWeight w (a :: t) ((a :: t)[0]'hpos) - ((a :: t).length : ℝ) * μ = 0
        rw [hcw]
        ring
    have hsw_indep : ∀ {v : V} {L₁ L₂ : List V},
        IsChunk E L₁ v → firstOr L₁ v = v₀ →
        IsChunk E L₂ v → firstOr L₂ v = v₀ →
        sw L₁ v = sw L₂ v := by
      intro v L₁ L₂ hck₁ hfo₁ hck₂ hfo₂
      rcases hsc v v₀ with ⟨r, hr, hr_h, hr_l⟩
      have hfoR : firstOr r.dropLast v₀ = v := firstOr_dropLast_of_finiteWalk hr_h hr_l
      have hckR : IsChunk E r.dropLast v₀ := isChunk_dropLast_of_finiteWalk hr hr_l
      have h1 : sw (L₁ ++ r.dropLast) v₀ = 0 := by
        refine hsw_loop (L₁ ++ r.dropLast) v₀ ?_ ?_
        · rw [isChunk_append, hfoR]; exact ⟨hck₁, hckR⟩
        · rw [firstOr_append, hfoR, hfo₁]
      have h2 : sw (L₂ ++ r.dropLast) v₀ = 0 := by
        refine hsw_loop (L₂ ++ r.dropLast) v₀ ?_ ?_
        · rw [isChunk_append, hfoR]; exact ⟨hck₂, hckR⟩
        · rw [firstOr_append, hfoR, hfo₂]
      rw [hsw_append, hfoR] at h1 h2
      linarith
    choose q hq hq_h hq_l using fun v : V => hsc v₀ v
    let φ : V → ℝ := fun v => sw (q v).dropLast v
    refine ⟨μ, φ, fun x y hxy => ?_⟩
    have hck_x : IsChunk E (q x).dropLast x := isChunk_dropLast_of_finiteWalk (hq x) (hq_l x)
    have hfo_x : firstOr (q x).dropLast x = v₀ :=
      firstOr_dropLast_of_finiteWalk (hq_h x) (hq_l x)
    have hck_y : IsChunk E (q y).dropLast y := isChunk_dropLast_of_finiteWalk (hq y) (hq_l y)
    have hfo_y : firstOr (q y).dropLast y = v₀ :=
      firstOr_dropLast_of_finiteWalk (hq_h y) (hq_l y)
    have hck_xy : IsChunk E ((q x).dropLast ++ [x]) y := by
      rw [isChunk_append]
      exact ⟨by simpa [firstOr] using hck_x, by simpa [IsChunk, firstOr] using hxy⟩
    have hfo_xy : firstOr ((q x).dropLast ++ [x]) y = v₀ := by
      rw [firstOr_append]
      simpa [firstOr] using hfo_x
    have heq := hsw_indep hck_y hfo_y hck_xy hfo_xy
    rw [hsw_append] at heq
    have hsingle : sw [x] y = w x y - μ := by
      simp [sw, chunkWeight, firstOr]
    have hfirst_single : firstOr [x] y = x := rfl
    rw [hfirst_single, hsingle] at heq
    change φ y = φ x + (w x y - μ) at heq
    linarith
  · refine ⟨0, fun v => (hne ⟨v⟩).elim, fun x _ _ => (hne ⟨x⟩).elim⟩

private lemma clause2 :
    ∀ (V : Type*) [Fintype V] (E : V → V → Prop) (w : V → V → ℝ),
      IsStronglyConnected E → (∀ x y, E x y → 0 < w x y) →
      let allWalksConv : Prop :=
        ∀ p : ℕ → V, IsWalk E p → ∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L)
      let allAperiodicConv : Prop :=
        ∀ p : ℕ → V, IsWalk E p → IsAperiodic p → ∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L)
      let allCyclesEqual : Prop :=
        ∃ μ : ℝ, ∀ c : List V, IsCycle E c → cycleMean w c = μ
      let hasPotential : Prop :=
        ∃ μ : ℝ, HasCohomologousPotential E w μ
      (allWalksConv ↔ allAperiodicConv) ∧
      (allAperiodicConv ↔ allCyclesEqual) ∧
      (allCyclesEqual ↔ hasPotential) := by
  intro V _ E w hsc _
  have h1 : (∃ μ : ℝ, HasCohomologousPotential E w μ) →
      (∀ p : ℕ → V, IsWalk E p → ∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L)) :=
    hasPotential_imp_allWalksConv
  have h2 : (∀ p : ℕ → V, IsWalk E p → ∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L)) →
      (∀ p : ℕ → V, IsWalk E p → IsAperiodic p →
        ∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L)) :=
    fun h p hp _ => h p hp
  have h3 : (∀ p : ℕ → V, IsWalk E p → IsAperiodic p →
        ∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L)) →
      (∃ μ : ℝ, ∀ c : List V, IsCycle E c → cycleMean w c = μ) :=
    allAperiodicConv_imp_allCyclesEqual hsc
  have h4 : (∃ μ : ℝ, ∀ c : List V, IsCycle E c → cycleMean w c = μ) →
      (∃ μ : ℝ, HasCohomologousPotential E w μ) :=
    allCyclesEqual_imp_hasPotential hsc
  exact ⟨⟨h2, fun h => h1 (h4 (h3 h))⟩, ⟨h3, fun h => h2 (h1 (h4 h))⟩,
    ⟨h4, fun h => h3 (h2 (h1 h))⟩⟩

/-! ### Section 5: Clause (3) - Empirical edge frequencies on finite digraphs -/

private lemma empFreq_nonneg {V : Type*} [DecidableEq V] (p : ℕ → V) (n : ℕ) (u v : V) :
    0 ≤ empFreq p n u v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma empFreq_le_one {V : Type*} [DecidableEq V] (p : ℕ → V) (n : ℕ) (u v : V) :
    empFreq p n u v ≤ 1 := by
  unfold empFreq
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_one hn_pos]
    have hcard : ((Finset.range n).filter (fun i => p i = u ∧ p (i + 1) = v)).card ≤ n := by
      calc ((Finset.range n).filter (fun i => p i = u ∧ p (i + 1) = v)).card
          ≤ (Finset.range n).card := Finset.card_filter_le _ _
        _ = n := Finset.card_range n
    exact_mod_cast hcard

private lemma weightSum_eq_sum_card {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (p : ℕ → V) (n : ℕ) :
    weightSum w p n =
      ∑ u : V, ∑ v : V,
        (((Finset.range n).filter (fun i => p i = u ∧ p (i + 1) = v)).card : ℝ) * w u v := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.range n) (t := (Finset.univ : Finset (V × V)))
    (g := fun i => (p i, p (i + 1))) (f := fun i => w (p i) (p (i + 1)))
    (fun _ _ => Finset.mem_univ _)
  unfold weightSum
  rw [← hfib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hfilt : (Finset.range n).filter (fun i => (p i, p (i + 1)) = (u, v)) =
      (Finset.range n).filter (fun i => p i = u ∧ p (i + 1) = v) := by
    ext i
    simp [Prod.mk.injEq]
  rw [hfilt]
  calc ∑ i ∈ (Finset.range n).filter (fun i => p i = u ∧ p (i + 1) = v), w (p i) (p (i + 1))
      = ∑ _i ∈ (Finset.range n).filter (fun i => p i = u ∧ p (i + 1) = v), w u v := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rcases (Finset.mem_filter.1 hi).2 with ⟨h1, h2⟩
        rw [h1, h2]
    _ = (((Finset.range n).filter (fun i => p i = u ∧ p (i + 1) = v)).card : ℝ) * w u v := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma meanWeight_eq_sum_empFreq {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (p : ℕ → V) (n : ℕ) :
    meanWeight w p n = ∑ u : V, ∑ v : V, empFreq p n u v * w u v := by
  unfold meanWeight empFreq
  rw [weightSum_eq_sum_card, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_div_right_comm]

private lemma sum_empFreq_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℕ → V) {n : ℕ} (hn : 1 ≤ n) :
    ∑ u : V, ∑ v : V, empFreq p n u v = 1 := by
  have h := meanWeight_eq_sum_empFreq (fun _ _ => (1 : ℝ)) p n
  have h1 : meanWeight (fun _ _ => (1 : ℝ)) p n = 1 := by
    unfold meanWeight weightSum
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hn0]
  rw [h1] at h
  simpa using h.symm

private lemma clause3b :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (E : V → V → Prop) (w : V → V → ℝ)
      (p : ℕ → V) (ν : V → V → ℝ),
      (∀ x y, E x y → 0 < w x y) → IsWalk E p →
      (∀ u v, Tendsto (fun n => empFreq p n u v) atTop (nhds (ν u v))) →
      (∀ u v, 0 ≤ ν u v) ∧
      (∑ u : V, ∑ v : V, ν u v = 1) ∧
      (∀ u v, ¬ E u v → ν u v = 0) ∧
      (∀ v : V, ∑ u : V, ν u v = ∑ u : V, ν v u) ∧
      Tendsto (meanWeight w p) atTop (nhds (∑ u : V, ∑ v : V, ν u v * w u v)) := by
  intro V _ _ E w p ν _ hp hν
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    exact ge_of_tendsto (hν u v) (Eventually.of_forall fun n => empFreq_nonneg p n u v)
  · have hsum_lim : Tendsto (fun n => ∑ u : V, ∑ v : V, empFreq p n u v) atTop
        (nhds (∑ u : V, ∑ v : V, ν u v)) :=
      tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ => hν u v
    have hsum_one : Tendsto (fun n => ∑ u : V, ∑ v : V, empFreq p n u v) atTop (nhds 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (sum_empFreq_eq_one p hn).symm
    exact tendsto_nhds_unique hsum_lim hsum_one
  · intro u v hne
    have hzero : (fun n => empFreq p n u v) = fun _ => 0 := by
      funext n
      unfold empFreq
      have hempty : (Finset.range n).filter (fun i => p i = u ∧ p (i + 1) = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro i _ ⟨rfl, rfl⟩
        exact hne (hp i)
      rw [hempty]
      simp
    have hν' := hν u v
    rw [hzero] at hν'
    exact tendsto_nhds_unique hν' tendsto_const_nhds
  · intro v
    let ind : V → ℝ := fun x => if x = v then 1 else 0
    have hin : ∀ n : ℕ, (∑ u : V, empFreq p n u v) =
        (∑ i ∈ Finset.range n, ind (p (i + 1))) / (n : ℝ) := by
      intro n
      unfold empFreq
      rw [← Finset.sum_div]
      congr 1
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.range n).filter (fun i => p (i + 1) = v))
        (t := (Finset.univ : Finset V))
        (g := fun i => p i) (f := fun _ => (1 : ℝ))
        (fun _ _ => Finset.mem_univ _)
      have hsum_ind : ∑ i ∈ Finset.range n, ind (p (i + 1)) =
          ∑ i ∈ (Finset.range n).filter (fun i => p (i + 1) = v), (1 : ℝ) := by
        simp [ind]
      rw [hsum_ind, ← hfib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfilt : ((Finset.range n).filter (fun i => p (i + 1) = v)).filter (fun i => p i = u) =
          (Finset.range n).filter (fun i => p i = u ∧ p (i + 1) = v) := by
        ext i; simp only [Finset.mem_filter]; tauto
      rw [hfilt]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hout : ∀ n : ℕ, (∑ u : V, empFreq p n v u) =
        (∑ i ∈ Finset.range n, ind (p i)) / (n : ℝ) := by
      intro n
      unfold empFreq
      rw [← Finset.sum_div]
      congr 1
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.range n).filter (fun i => p i = v))
        (t := (Finset.univ : Finset V))
        (g := fun i => p (i + 1)) (f := fun _ => (1 : ℝ))
        (fun _ _ => Finset.mem_univ _)
      have hsum_ind : ∑ i ∈ Finset.range n, ind (p i) =
          ∑ i ∈ (Finset.range n).filter (fun i => p i = v), (1 : ℝ) := by
        simp [ind]
      rw [hsum_ind, ← hfib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfilt : ((Finset.range n).filter (fun i => p i = v)).filter (fun i => p (i + 1) = u) =
          (Finset.range n).filter (fun i => p i = v ∧ p (i + 1) = u) := by
        ext i; simp only [Finset.mem_filter]; tauto
      rw [hfilt]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hdiff_lim : Tendsto
        (fun n => (∑ u : V, empFreq p n u v) - (∑ u : V, empFreq p n v u)) atTop
        (nhds ((∑ u : V, ν u v) - (∑ u : V, ν v u))) :=
      (tendsto_finsetSum _ fun u _ => hν u v).sub (tendsto_finsetSum _ fun u _ => hν v u)
    have hdiff_zero : Tendsto
        (fun n => (∑ u : V, empFreq p n u v) - (∑ u : V, empFreq p n v u)) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_div_nat 1)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hin n, hout n, ← sub_div, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun i => ind (p i)) n, Real.norm_eq_abs, abs_div,
        abs_of_pos hn_pos]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
      dsimp only [ind]
      split_ifs <;> norm_num
    exact sub_eq_zero.1 (tendsto_nhds_unique hdiff_lim hdiff_zero)
  · have hfun : meanWeight w p = fun n => ∑ u : V, ∑ v : V, empFreq p n u v * w u v :=
      funext fun n => meanWeight_eq_sum_empFreq w p n
    rw [hfun]
    exact tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ => (hν u v).mul_const _

private lemma log4_eq_of_bounds {m x : ℕ} (h1 : 4 ^ m ≤ x) (h2 : x < 4 ^ (m + 1)) :
    Nat.log 4 x = m := by
  have hx : x ≠ 0 := by
    have hpos : 0 < 4 ^ m := Nat.pow_pos (by norm_num)
    omega
  exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, hx⟩)).2 ⟨h1, h2⟩

private lemma clause3c :
    ∃ (E : Fin 2 → Fin 2 → Prop) (w : Fin 2 → Fin 2 → ℝ) (p : ℕ → Fin 2),
      IsStronglyConnected E ∧ (∀ x y, E x y → 0 < w x y) ∧
      IsWalk E p ∧ IsAperiodic p ∧
      Tendsto (meanWeight w p) atTop (nhds 1) ∧
      ∃ u v : Fin 2, ¬ ∃ f : ℝ, Tendsto (fun n => empFreq p n u v) atTop (nhds f) := by
  let E : Fin 2 → Fin 2 → Prop := fun _ _ => True
  let w : Fin 2 → Fin 2 → ℝ := fun _ _ => 1
  let p : ℕ → Fin 2 := fun i => if Nat.log 4 (i + 1) % 2 = 0 then 0 else 1
  refine ⟨E, w, p, ?_, ?_, ?_, ?_, ?_, 0, 0, ?_⟩
  · intro u v
    refine ⟨[u, v], ⟨by simp, fun _ _ => trivial⟩, rfl, rfl⟩
  · intro _ _ _; norm_num [w]
  · intro _; trivial
  · intro N T hT
    set m := max (N + 2) (T + 1)
    have hm1 : 1 ≤ m := by omega
    have h4m : m < 4 ^ m := Nat.lt_pow_self (by norm_num : 1 < 4)
    have hN4 : N + 2 < 4 ^ m := lt_of_le_of_lt (le_max_left _ _) h4m
    have hT4 : T + 1 < 4 ^ m := lt_of_le_of_lt (le_max_right _ _) h4m
    refine ⟨4 ^ m - 2, by omega, ?_⟩
    have hpow_pred : 4 ^ m = 4 * 4 ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ']
    have hpos_pred : 1 ≤ 4 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
    have hlog1 : Nat.log 4 (4 ^ m - 2 + 1) = m - 1 := by
      refine log4_eq_of_bounds (by omega) ?_
      have : (m - 1) + 1 = m := by omega
      rw [this]
      omega
    have hlog2 : Nat.log 4 (4 ^ m - 2 + T + 1) = m := by
      refine log4_eq_of_bounds (by omega) ?_
      rw [pow_succ']
      omega
    dsimp only [p]
    rw [hlog1, hlog2]
    have hpar : (m - 1) % 2 ≠ m % 2 := by omega
    by_cases h0 : m % 2 = 0
    · have h1 : (m - 1) % 2 ≠ 0 := by omega
      simp [h0, h1]
    · have h1 : (m - 1) % 2 = 0 := by omega
      simp [h0, h1]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold meanWeight weightSum
    simp [w, hn0]
  · refine not_convergent_of_sep (a := (1 : ℝ) / 3) (b := (1 : ℝ) / 2) (by norm_num) ?_ ?_
    · intro N
      set k := N
      set n := 4 ^ (2 * k + 2) - 1
      have hpow1 : 1 ≤ 4 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hpow2 : 4 ^ (2 * k + 2) = 4 * 4 ^ (2 * k + 1) := by rw [pow_succ']
      have hn_ge : N ≤ n := by
        have hlt : 2 * k + 2 < 4 ^ (2 * k + 2) := Nat.lt_pow_self (by norm_num : 1 < 4)
        omega
      refine ⟨n, hn_ge, ?_⟩
      have hsub : (Finset.range n).filter (fun i => p i = 0 ∧ p (i + 1) = 0) ⊆
          Finset.range (4 ^ (2 * k + 1) - 1) := by
        intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        rw [Finset.mem_range]
        by_contra hge
        have hlog : Nat.log 4 (i + 1) = 2 * k + 1 :=
          log4_eq_of_bounds (by omega) (by omega)
        have hpi : p i = 1 := by
          dsimp only [p]
          rw [hlog]
          simp
        have h01 : (1 : Fin 2) = 0 := hpi.symm.trans hi.2.1
        exact absurd h01 (by decide)
      have hcard : ((Finset.range n).filter (fun i => p i = 0 ∧ p (i + 1) = 0)).card ≤
          4 ^ (2 * k + 1) - 1 := by
        simpa [Finset.card_range] using Finset.card_le_card hsub
      unfold empFreq
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hn_pos]
      have hcard_r : (((Finset.range n).filter (fun i => p i = 0 ∧ p (i + 1) = 0)).card : ℝ) ≤
          ((4 ^ (2 * k + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      have hineq : 3 * (4 ^ (2 * k + 1) - 1) ≤ n := by omega
      have hineq_r : (3 : ℝ) * ((4 ^ (2 * k + 1) - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hineq
      linarith
    · intro N
      set k := N + 1
      set n := 4 ^ (2 * k + 1) - 1
      have hpow0 : 4 ≤ 4 ^ (2 * k) := by
        calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow1 : 4 ^ (2 * k + 1) = 4 * 4 ^ (2 * k) := by rw [pow_succ']
      have hn_ge : N ≤ n := by
        have hlt : 2 * k + 1 < 4 ^ (2 * k + 1) := Nat.lt_pow_self (by norm_num : 1 < 4)
        omega
      refine ⟨n, hn_ge, ?_⟩
      have hsub : Finset.Ico (4 ^ (2 * k) - 1) (4 ^ (2 * k + 1) - 2) ⊆
          (Finset.range n).filter (fun i => p i = 0 ∧ p (i + 1) = 0) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_, ?_⟩
        · have hlog : Nat.log 4 (i + 1) = 2 * k :=
            log4_eq_of_bounds (by omega) (by omega)
          dsimp only [p]
          rw [hlog]
          have : (2 * k) % 2 = 0 := by omega
          simp [this]
        · have hlog : Nat.log 4 (i + 1 + 1) = 2 * k :=
            log4_eq_of_bounds (by omega) (by omega)
          dsimp only [p]
          rw [hlog]
          have : (2 * k) % 2 = 0 := by omega
          simp [this]
      have hcard : (4 ^ (2 * k + 1) - 2) - (4 ^ (2 * k) - 1) ≤
          ((Finset.range n).filter (fun i => p i = 0 ∧ p (i + 1) = 0)).card := by
        simpa [Nat.card_Ico] using Finset.card_le_card hsub
      unfold empFreq
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [le_div_iff₀ hn_pos]
      have hcard_r : (((4 ^ (2 * k + 1) - 2) - (4 ^ (2 * k) - 1) : ℕ) : ℝ) ≤
          (((Finset.range n).filter (fun i => p i = 0 ∧ p (i + 1) = 0)).card : ℝ) := by
        exact_mod_cast hcard
      have hineq : n ≤ 2 * ((4 ^ (2 * k + 1) - 2) - (4 ^ (2 * k) - 1)) := by omega
      have hineq_r : (n : ℝ) ≤
          (2 : ℝ) * (((4 ^ (2 * k + 1) - 2) - (4 ^ (2 * k) - 1) : ℕ) : ℝ) := by
        exact_mod_cast hineq
      linarith

/-! ### Section 6: Clause (4) - Infinite-graph ray and transient-walk theorems -/

private lemma exists_ray_segment_close {V : Type*} {w : V → V → ℝ} {r : ℕ → V} {L : ℝ}
    (hr : Tendsto (meanWeight w r) atTop (nhds L))
    (a oldL : ℕ) (oldW : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, a < m ∧
      |(oldW + (weightSum w r m - weightSum w r a)) / ((oldL + (m - a) : ℕ) : ℝ) - L| < δ := by
  have hnum : Tendsto (fun m : ℕ => meanWeight w r m + (oldW - weightSum w r a) / (m : ℝ))
      atTop (nhds (L + 0)) :=
    hr.add (tendsto_const_div_nat _)
  rw [add_zero] at hnum
  have hden : Tendsto (fun m : ℕ => (1 : ℝ) + ((oldL : ℝ) - (a : ℝ)) / (m : ℝ))
      atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_nat _)
  rw [add_zero] at hden
  have hquot : Tendsto
      (fun m : ℕ => (meanWeight w r m + (oldW - weightSum w r a) / (m : ℝ)) /
        (1 + ((oldL : ℝ) - (a : ℝ)) / (m : ℝ))) atTop (nhds (L / 1)) :=
    hnum.div hden one_ne_zero
  rw [div_one] at hquot
  have htend : Tendsto
      (fun m : ℕ => (oldW + (weightSum w r m - weightSum w r a)) / ((oldL + (m - a) : ℕ) : ℝ))
      atTop (nhds L) := by
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop (a + 1)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hma : ((m - a : ℕ) : ℝ) = (m : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
    have hden_eq : ((oldL + (m - a) : ℕ) : ℝ) = (m : ℝ) * (1 + ((oldL : ℝ) - (a : ℝ)) / (m : ℝ)) := by
      push_cast
      rw [hma]
      field_simp [hm0]
      ring
    have hnum_eq : oldW + (weightSum w r m - weightSum w r a) =
        (m : ℝ) * (meanWeight w r m + (oldW - weightSum w r a) / (m : ℝ)) := by
      unfold meanWeight
      field_simp [hm0]
      ring
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hm0]
  rw [Metric.tendsto_atTop] at htend
  rcases htend δ hδ with ⟨M, hM⟩
  refine ⟨max M (a + 1), by omega, ?_⟩
  simpa [Real.dist_eq] using hM (max M (a + 1)) (le_max_left _ _)

private lemma isFiniteWalk_of_append_left {V : Type*} {E : V → V → Prop}
    {a b : List V} (h : IsFiniteWalk E (a ++ b)) (ha : a ≠ []) :
    IsFiniteWalk E a := by
  refine ⟨ha, fun i hi => ?_⟩
  have hi' : i + 1 < (a ++ b).length := by simp; omega
  have hE := h.2 i hi'
  have h1 : (a ++ b)[i]'(Nat.lt_of_succ_lt hi') = a[i]'(Nat.lt_of_succ_lt hi) :=
    List.getElem_append_left (Nat.lt_of_succ_lt hi)
  have h2 : (a ++ b)[i + 1]'hi' = a[i + 1]'hi := List.getElem_append_left hi
  rwa [h1, h2] at hE

private lemma isFiniteWalk_of_append_right {V : Type*} {E : V → V → Prop}
    {a b : List V} (h : IsFiniteWalk E (a ++ b)) (hb : b ≠ []) :
    IsFiniteWalk E b := by
  refine ⟨hb, fun i hi => ?_⟩
  have hi' : a.length + i + 1 < (a ++ b).length := by simp; omega
  have hE := h.2 (a.length + i) hi'
  have h1 : (a ++ b)[a.length + i]'(Nat.lt_of_succ_lt hi') = b[i]'(Nat.lt_of_succ_lt hi) := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    congr 1; omega
  have h2 : (a ++ b)[a.length + i + 1]'hi' = b[i + 1]'hi := by
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  rwa [h1, h2] at hE

private lemma trimBridge {V : Type*} {E : V → V → Prop} {rA rB : ℕ → V}
    (hdisj : ∀ i j, rA i ≠ rB j) :
    ∀ (n : ℕ) (q : List V), q.length ≤ n →
      IsFiniteWalk E q → q.Nodup →
      (∃ i, q.head? = some (rA i)) → (∃ j, q.getLast? = some (rB j)) →
      ∃ (q' : List V) (i_s j_e : ℕ),
        (∀ x ∈ q', x ∈ q) ∧ q'.Nodup ∧ IsFiniteWalk E q' ∧ 2 ≤ q'.length ∧
        q'.head? = some (rA i_s) ∧ q'.getLast? = some (rB j_e) ∧
        (∀ x ∈ q'.dropLast, (∃ t, rA t = x) → x = rA i_s) ∧
        (∀ x ∈ q'.dropLast, ∀ s, rB s ≠ x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro q hlen hq _ _ _
    have : q = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact (hq.1 this).elim
  | succ n ih =>
    intro q hlen hq hnd ⟨i₀, hhead⟩ ⟨j₀, hlast⟩
    cases q with
    | nil => exact (hq.1 rfl).elim
    | cons a t =>
      simp at hhead
      subst hhead
      have ht_ne : t ≠ [] := by
        intro ht
        subst ht
        simp at hlast
        exact hdisj i₀ j₀ hlast
      by_cases hA : ∃ x ∈ t, ∃ i₁, rA i₁ = x
      · rcases hA with ⟨x, hxt, i₁, rfl⟩
        rcases List.append_of_mem hxt with ⟨t₁, t₂, rfl⟩
        set q_sub := rA i₁ :: t₂
        have hsplit : rA i₀ :: (t₁ ++ rA i₁ :: t₂) = (rA i₀ :: t₁) ++ q_sub := by simp [q_sub]
        have hsub_len : q_sub.length ≤ n := by
          have : (rA i₀ :: (t₁ ++ rA i₁ :: t₂)).length = (rA i₀ :: t₁).length + q_sub.length := by
            rw [hsplit, List.length_append]
          simp at this hlen
          omega
        have hsub_walk : IsFiniteWalk E q_sub :=
          isFiniteWalk_of_append_right (hsplit ▸ hq) (by simp [q_sub])
        have hsub_nd : q_sub.Nodup := (hsplit ▸ hnd).of_append_right
        have hsub_last : q_sub.getLast? = some (rB j₀) := by
          rw [hsplit, List.getLast?_append_of_ne_nil _ (by simp [q_sub])] at hlast
          exact hlast
        rcases ih q_sub hsub_len hsub_walk hsub_nd ⟨i₁, rfl⟩ ⟨j₀, hsub_last⟩ with
          ⟨q', i_s, j_e, hmem, hrest⟩
        refine ⟨q', i_s, j_e, fun y hy => ?_, hrest⟩
        rw [hsplit]
        exact List.mem_append_right _ (hmem y hy)
      · by_cases hB : ∃ y ∈ (rA i₀ :: t).dropLast, ∃ j₁, rB j₁ = y
        · rcases hB with ⟨y, hydl, j₁, rfl⟩
          rcases List.append_of_mem hydl with ⟨u₁, u₂, hu⟩
          have hq_eq : rA i₀ :: t = (rA i₀ :: t).dropLast ++ [rB j₀] := by
            have hgl := List.dropLast_append_getLast (show rA i₀ :: t ≠ [] by simp)
            have hgetlast : (rA i₀ :: t).getLast (by simp) = rB j₀ := by
              rw [List.getLast?_eq_getLast_of_ne_nil (by simp)] at hlast
              exact Option.some.inj hlast
            rw [hgetlast] at hgl
            exact hgl.symm
          set q_sub := u₁ ++ [rB j₁]
          have hsplit : rA i₀ :: t = q_sub ++ (u₂ ++ [rB j₀]) := by
            rw [hq_eq, hu]
            simp [q_sub]
          have hsub_len : q_sub.length ≤ n := by
            have : (rA i₀ :: t).length = q_sub.length + (u₂ ++ [rB j₀]).length := by
              rw [hsplit, List.length_append]
            simp at this hlen
            omega
          have hsub_ne : q_sub ≠ [] := by simp [q_sub]
          have hsub_walk : IsFiniteWalk E q_sub :=
            isFiniteWalk_of_append_left (hsplit ▸ hq) hsub_ne
          have hsub_nd : q_sub.Nodup := (hsplit ▸ hnd).of_append_left
          have hsub_head : q_sub.head? = some (rA i₀) := by
            have : (q_sub ++ (u₂ ++ [rB j₀])).head? = q_sub.head? :=
              List.head?_append_of_ne_nil _ hsub_ne
            rw [← hsplit] at this
            simpa using this.symm
          have hsub_last : q_sub.getLast? = some (rB j₁) := by
            simp [q_sub]
          rcases ih q_sub hsub_len hsub_walk hsub_nd ⟨i₀, hsub_head⟩ ⟨j₁, hsub_last⟩ with
            ⟨q', i_s, j_e, hmem, hrest⟩
          refine ⟨q', i_s, j_e, fun z hz => ?_, hrest⟩
          rw [hsplit]
          exact List.mem_append_left _ (hmem z hz)
        · refine ⟨rA i₀ :: t, i₀, j₀, fun _ hx => hx, hnd, hq, ?_, rfl, hlast, ?_, ?_⟩
          · cases t with
            | nil => exact (ht_ne rfl).elim
            | cons _ _ => simp
          · intro x hx ⟨t', ht'⟩
            have hx_full : x ∈ rA i₀ :: t := List.dropLast_subset _ hx
            rcases List.mem_cons.1 hx_full with rfl | hxt
            · rfl
            · exact (hA ⟨x, hxt, t', ht'⟩).elim
          · intro x hx s hs
            exact hB ⟨x, hx, s, hs⟩

private structure DisjState {V : Type*} (E : V → V → Prop) (r₁ r₂ : ℕ → V) (b : Bool) where
  P : List V
  a : ℕ
  bOther : ℕ
  nodup : P.Nodup
  chunk : IsChunk E P (if b then r₂ a else r₁ a)
  disjCur : ∀ t ≥ a, (if b then r₂ t else r₁ t) ∉ P
  disjOther : ∀ s ≥ bOther, (if b then r₁ s else r₂ s) ∉ P

private lemma clause4a_disjoint {V : Type*} {E : V → V → Prop} {w : V → V → ℝ}
    (hallRay : ∀ r : ℕ → V, IsRay E r → ∃ L : ℝ, Tendsto (meanWeight w r) atTop (nhds L))
    {r₁ r₂ : ℕ → V} {L₁ L₂ : ℝ}
    (hr₁ : IsRay E r₁) (hr₂ : IsRay E r₂) (heq : DirectedHalinEquiv E r₁ r₂)
    (hL₁ : Tendsto (meanWeight w r₁) atTop (nhds L₁))
    (hL₂ : Tendsto (meanWeight w r₂) atTop (nhds L₂))
    (hdisj : ∀ i j, r₁ i ≠ r₂ j) :
    L₁ = L₂ := by
  classical
  by_contra hneq
  set δ : ℝ := |L₁ - L₂| / 4
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hneq)) (by norm_num)
  let ray : Bool → ℕ → V := fun b => if b then r₂ else r₁
  let lim : Bool → ℝ := fun b => if b then L₂ else L₁
  have hray_walk : ∀ b, IsWalk E (ray b) := fun b => by cases b <;> [exact hr₁.1; exact hr₂.1]
  have hray_inj : ∀ b, Function.Injective (ray b) := fun b => by
    cases b <;> [exact hr₁.2; exact hr₂.2]
  have hray_lim : ∀ b, Tendsto (meanWeight w (ray b)) atTop (nhds (lim b)) := fun b => by
    cases b <;> [exact hL₁; exact hL₂]
  have hray_disj : ∀ b i j, ray b i ≠ ray (!b) j := fun b i j => by
    cases b
    · exact hdisj i j
    · exact (hdisj j i).symm
  have hray_halin : ∀ b (F : Finset V), ∃ q : List V,
      IsFiniteWalk E q ∧ q.Nodup ∧ (∀ x ∈ q, x ∉ F) ∧
      (∃ i, q.head? = some (ray b i)) ∧ (∃ j, q.getLast? = some (ray (!b) j)) := fun b => by
    cases b
    · exact heq.1
    · exact heq.2
  have hstep : ∀ (b : Bool) (st : DisjState E r₁ r₂ b),
      ∃ (st' : DisjState E r₁ r₂ (!b)) (seg₁ rest : List V) (m : ℕ),
        st.a < m ∧
        0 < seg₁.length ∧
        0 < rest.length ∧
        st'.P = (st.P ++ seg₁) ++ rest ∧
        firstOr seg₁ (ray b m) = ray b st.a ∧
        firstOr rest (ray (!b) st'.a) = ray b m ∧
        |chunkWeight w (st.P ++ seg₁) (ray b m) / ((st.P ++ seg₁).length : ℝ) - lim b| < δ := by
    intro b st
    have hst_chunk : IsChunk E st.P (ray b st.a) := by
      cases b <;> exact st.chunk
    have hst_disjCur : ∀ t ≥ st.a, ray b t ∉ st.P := by
      cases b <;> exact st.disjCur
    have hst_disjOther : ∀ s ≥ st.bOther, ray (!b) s ∉ st.P := by
      cases b <;> exact st.disjOther
    rcases exists_ray_segment_close (hray_lim b) st.a st.P.length
        (chunkWeight w st.P (ray b st.a)) hδ with ⟨m, hm, hclose⟩
    set seg₁ := segList (ray b) st.a m
    set P_mid := st.P ++ seg₁
    have hseg₁_pos : 0 < seg₁.length := by simp [seg₁, segList_length]; omega
    have hseg₁_fo : firstOr seg₁ (ray b m) = ray b st.a := firstOr_segList (ray b) (le_of_lt hm)
    have hmid_chunk : IsChunk E P_mid (ray b m) := by
      rw [isChunk_append, hseg₁_fo]
      exact ⟨hst_chunk, isChunk_segList (hray_walk b) (le_of_lt hm)⟩
    have hmid_nd : P_mid.Nodup := by
      rw [List.nodup_append]
      refine ⟨st.nodup, nodup_segList (hray_inj b) st.a m, fun x hxP y hyS hxy => ?_⟩
      subst hxy
      rcases (mem_segList (ray b) st.a m x).1 hyS with ⟨t, hat, _, rfl⟩
      exact hst_disjCur t hat hxP
    have hmid_disjCur : ∀ t ≥ m, ray b t ∉ P_mid := by
      intro t ht hmem
      rcases List.mem_append.1 hmem with hP | hS
      · exact hst_disjCur t (le_trans (le_of_lt hm) ht) hP
      · rcases (mem_segList (ray b) st.a m _).1 hS with ⟨u, _, hum, hequ⟩
        have : u = t := hray_inj b hequ
        omega
    have hmid_disjOther : ∀ s ≥ st.bOther, ray (!b) s ∉ P_mid := by
      intro s hs hmem
      rcases List.mem_append.1 hmem with hP | hS
      · exact hst_disjOther s hs hP
      · rcases (mem_segList (ray b) st.a m _).1 hS with ⟨u, _, _, hequ⟩
        exact hray_disj b u s hequ
    set F : Finset V :=
      P_mid.toFinset ∪ (Finset.range m).image (ray b) ∪ (Finset.range st.bOther).image (ray (!b))
    rcases hray_halin b F with ⟨q, hq_walk, hq_nd, hq_avoid, hq_head, hq_last⟩
    rcases trimBridge (hray_disj b) q.length q le_rfl hq_walk hq_nd hq_head hq_last with
      ⟨q', i_s, j_e, hq'_sub, hq'_nd, hq'_walk, hq'_len, hq'_head, hq'_last, hq'_onlyA, hq'_noB⟩
    have hq'_avoid : ∀ x ∈ q', x ∉ F := fun x hx => hq_avoid x (hq'_sub x hx)
    have his_ge : m ≤ i_s := by
      by_contra hlt
      have hmem_q' : ray b i_s ∈ q' := List.mem_of_head? hq'_head
      have hmem_F : ray b i_s ∈ F := by
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_image.2 ⟨i_s, Finset.mem_range.2 (by omega), rfl⟩
      exact hq'_avoid _ hmem_q' hmem_F
    have hje_ge : st.bOther ≤ j_e := by
      by_contra hlt
      have hmem_q' : ray (!b) j_e ∈ q' := List.mem_of_getLast? hq'_last
      have hmem_F : ray (!b) j_e ∈ F := by
        refine Finset.mem_union_right _ ?_
        exact Finset.mem_image.2 ⟨j_e, Finset.mem_range.2 (by omega), rfl⟩
      exact hq'_avoid _ hmem_q' hmem_F
    set seg₂ := segList (ray b) m i_s
    set br := q'.dropLast
    set rest := seg₂ ++ br
    set P' := P_mid ++ rest
    have hbr_pos : 0 < br.length := by simp [br]; omega
    have hrest_pos : 0 < rest.length := by simp [rest]; omega
    have hbr_fo : firstOr br (ray (!b) j_e) = ray b i_s :=
      firstOr_dropLast_of_finiteWalk hq'_head hq'_last
    have hseg₂_fo : firstOr seg₂ (ray b i_s) = ray b m := firstOr_segList (ray b) his_ge
    have hrest_fo : firstOr rest (ray (!b) j_e) = ray b m := by
      rw [firstOr_append, hbr_fo, hseg₂_fo]
    have hP'_chunk : IsChunk E P' (ray (!b) j_e) := by
      rw [isChunk_append, hrest_fo]
      refine ⟨hmid_chunk, ?_⟩
      rw [isChunk_append, hbr_fo]
      exact ⟨isChunk_segList (hray_walk b) his_ge, isChunk_dropLast_of_finiteWalk hq'_walk hq'_last⟩
    have hbr_nd : br.Nodup := hq'_nd.sublist (List.dropLast_sublist q')
    have hP'_nd : P'.Nodup := by
      have hmid_seg₂ : (P_mid ++ seg₂).Nodup := by
        rw [List.nodup_append]
        refine ⟨hmid_nd, nodup_segList (hray_inj b) m i_s, fun x hxP y hyS hxy => ?_⟩
        subst hxy
        rcases (mem_segList (ray b) m i_s x).1 hyS with ⟨t, hmt, _, rfl⟩
        exact hmid_disjCur t hmt hxP
      have hassoc : P' = (P_mid ++ seg₂) ++ br := by simp [P', rest]
      rw [hassoc, List.nodup_append]
      refine ⟨hmid_seg₂, hbr_nd, fun x hxL y hyR hxy => ?_⟩
      subst hxy
      have hx_q' : x ∈ q' := List.dropLast_subset q' hyR
      rcases List.mem_append.1 hxL with hxMid | hxS2
      · have hxF : x ∈ F := Finset.mem_union_left _ (Finset.mem_union_left _
          (List.mem_toFinset.2 hxMid))
        exact hq'_avoid x hx_q' hxF
      · rcases (mem_segList (ray b) m i_s x).1 hxS2 with ⟨t, _, htis, rfl⟩
        have heq_t : ray b t = ray b i_s := hq'_onlyA (ray b t) hyR ⟨t, rfl⟩
        have := hray_inj b heq_t
        omega
    have hP'_disjCur : ∀ s ≥ j_e, ray (!b) s ∉ P' := by
      intro s hs hmem
      rcases List.mem_append.1 hmem with hMid | hRest
      · exact hmid_disjOther s (le_trans hje_ge hs) hMid
      · rcases List.mem_append.1 hRest with hS2 | hBr
        · rcases (mem_segList (ray b) m i_s _).1 hS2 with ⟨t, _, _, heqt⟩
          exact hray_disj b t s heqt
        · exact hq'_noB _ hBr s rfl
    have hP'_disjOther : ∀ t ≥ i_s + 1, ray b t ∉ P' := by
      intro t ht hmem
      rcases List.mem_append.1 hmem with hMid | hRest
      · exact hmid_disjCur t (by omega) hMid
      · rcases List.mem_append.1 hRest with hS2 | hBr
        · rcases (mem_segList (ray b) m i_s _).1 hS2 with ⟨u, _, huis, hequ⟩
          have := hray_inj b hequ
          omega
        · have heqt := hq'_onlyA (ray b t) hBr ⟨t, rfl⟩
          have := hray_inj b heqt
          omega
    let hst' : DisjState E r₁ r₂ (!b) :=
      { P := P'
        a := j_e
        bOther := i_s + 1
        nodup := hP'_nd
        chunk := by cases b <;> exact hP'_chunk
        disjCur := by cases b <;> exact hP'_disjCur
        disjOther := by cases b <;> exact hP'_disjOther }
    refine ⟨hst', seg₁, rest, m, hm, hseg₁_pos, hrest_pos, rfl, hseg₁_fo, hrest_fo, ?_⟩
    have hcw_mid : chunkWeight w P_mid (ray b m) =
        chunkWeight w st.P (ray b st.a) + (weightSum w (ray b) m - weightSum w (ray b) st.a) := by
      rw [chunkWeight_append, hseg₁_fo, chunkWeight_segList w (ray b) (le_of_lt hm)]
    have hlen_mid : P_mid.length = st.P.length + (m - st.a) := by
      simp [P_mid, seg₁, segList_length]
    rw [hcw_mid, hlen_mid]
    exact hclose
  let par : ℕ → Bool := fun k => decide (k % 2 = 1)
  have hpar_succ : ∀ k, par (k + 1) = !(par k) := by
    intro k
    dsimp only [par]
    by_cases h : k % 2 = 0
    · have h1 : (k + 1) % 2 = 1 := by omega
      have h0 : k % 2 ≠ 1 := by omega
      simp [h1, h0]
    · have h1 : (k + 1) % 2 ≠ 1 := by omega
      have h0 : k % 2 = 1 := by omega
      simp [h1, h0]
  let st0 : DisjState E r₁ r₂ (par 0) :=
    { P := []
      a := 0
      bOther := 0
      nodup := List.nodup_nil
      chunk := trivial
      disjCur := fun _ _ h => List.not_mem_nil h
      disjOther := fun _ _ h => List.not_mem_nil h }
  let stepFn : ∀ k, DisjState E r₁ r₂ (par k) → DisjState E r₁ r₂ (par (k + 1)) := fun k st =>
    (hpar_succ k).symm ▸ Classical.choose (hstep (par k) st)
  let seq : ∀ k, DisjState E r₁ r₂ (par k) := Nat.rec st0 stepFn
  let P : ℕ → List V := fun k => (seq k).P
  have hstep_spec : ∀ k,
      ∃ (seg₁ rest : List V) (m : ℕ),
        (seq k).a < m ∧ 0 < seg₁.length ∧ 0 < rest.length ∧
        P (k + 1) = (P k ++ seg₁) ++ rest ∧
        firstOr seg₁ (ray (par k) m) = ray (par k) (seq k).a ∧
        firstOr rest (ray (par (k + 1)) (seq (k + 1)).a) = ray (par k) m ∧
        |chunkWeight w (P k ++ seg₁) (ray (par k) m) / ((P k ++ seg₁).length : ℝ) -
          lim (par k)| < δ := by
    intro k
    have hsp := Classical.choose_spec (hstep (par k) (seq k))
    have hcast : ∀ (b' : Bool) (hb : b' = !(par k))
        (st' : DisjState E r₁ r₂ (!(par k))),
        let st'' : DisjState E r₁ r₂ b' := hb.symm ▸ st'
        st''.P = st'.P ∧ ray b' st''.a = ray (!(par k)) st'.a := by
      rintro _ rfl st'
      exact ⟨rfl, rfl⟩
    rcases hcast (par (k + 1)) (hpar_succ k) (Classical.choose (hstep (par k) (seq k))) with
      ⟨hPeq, hrayEq⟩
    rcases hsp with ⟨seg₁, rest, m, hm, hs1, hre, hP', hfo1, hfoR, hcl⟩
    refine ⟨seg₁, rest, m, hm, hs1, hre, ?_, hfo1, ?_, hcl⟩
    · change (stepFn k (seq k)).P = _; rw [hPeq]; exact hP'
    · change firstOr rest (ray (par (k + 1)) (stepFn k (seq k)).a) = _
      rw [hrayEq]; exact hfoR
  have hgrow : ∀ k, (P k).length < (P (k + 1)).length := by
    intro k
    rcases hstep_spec k with ⟨seg₁, rest, _, _, hs1, _, hP', _, _, _⟩
    rw [hP', List.length_append, List.length_append]
    omega
  have hchain : ∀ k, ∃ s, P (k + 1) = P k ++ s := by
    intro k
    rcases hstep_spec k with ⟨seg₁, rest, _, _, _, _, hP', _, _, _⟩
    exact ⟨seg₁ ++ rest, by rw [hP', List.append_assoc]⟩
  let r : ℕ → V := limitWalk P hgrow
  have hst_ck : ∀ (b : Bool) (st : DisjState E r₁ r₂ b), IsChunk E st.P (ray b st.a) := by
    intro b st; cases b <;> exact st.chunk
  have hr_ray : IsRay E r :=
    ⟨limitWalk_isWalk hgrow hchain fun k => ⟨ray (par k) (seq k).a, hst_ck (par k) (seq k)⟩,
     limitWalk_injective hgrow hchain fun k => (seq k).nodup⟩
  have hmid_close : ∀ k, ∃ n, (P k).length < n ∧ |meanWeight w r n - lim (par k)| < δ := by
    intro k
    rcases hstep_spec k with ⟨seg₁, rest, m, _, hs1, hre, hP', _, hfoR, hcl⟩
    rcases hstep_spec (k + 1) with ⟨seg₁', rest', m', _, hs1', _, hP'', hfo1', _, _⟩
    set P_mid := P k ++ seg₁
    refine ⟨P_mid.length, by simp [P_mid]; omega, ?_⟩
    have hws : weightSum w r P_mid.length = chunkWeight w P_mid (ray (par k) m) := by
      refine weightSum_eq_chunkWeight w r P_mid (ray (par k) m) ?_ ?_
      · intro j hj
        have hj' : j < (P (k + 1)).length := by rw [hP', List.length_append]; omega
        dsimp only [r]
        rw [limitWalk_getElem hgrow hchain (k + 1) j hj']
        simp [hP', List.getElem_append_left hj]
      · have hlt : P_mid.length < (P (k + 2)).length := by
          have hlen1 : (P (k + 1)).length = P_mid.length + rest.length := by
            rw [hP', List.length_append]
          have hlen2 : (P (k + 2)).length = (P (k + 1)).length + seg₁'.length + rest'.length := by
            rw [hP'', List.length_append, List.length_append]
          omega
        dsimp only [r]
        rw [limitWalk_getElem hgrow hchain (k + 2) P_mid.length hlt]
        have hP2 : P (k + 2) = P_mid ++ (rest ++ (seg₁' ++ rest')) := by
          rw [hP'', hP']
          simp [P_mid, List.append_assoc]
        have hpos_tail : 0 < (rest ++ (seg₁' ++ rest')).length := by simp; omega
        have hpos_next : 0 < (seg₁' ++ rest').length := by simp; omega
        have hget : (P (k + 2))[P_mid.length]'hlt =
            (rest ++ (seg₁' ++ rest'))[0]'hpos_tail := by
          simp [hP2]
        rw [hget, getElem_zero_append rest (seg₁' ++ rest') hpos_tail hpos_next]
        have hhead_next : (seg₁' ++ rest')[0]'hpos_next = ray (par (k + 1)) (seq (k + 1)).a := by
          rw [List.getElem_append_left hs1', ← firstOr_of_ne_nil hs1' (ray (par (k + 1)) m'), hfo1']
        rw [hhead_next, hfoR]
    unfold meanWeight
    rw [hws]
    exact hcl
  have hnc : ¬ ∃ L : ℝ, Tendsto (meanWeight w r) atTop (nhds L) := by
    refine not_convergent_of_oscillate hneq ?_ ?_
    · intro N
      rcases hmid_close (2 * N) with ⟨n, hn, hcl⟩
      have hge : N ≤ n := by
        have := len_ge_index P hgrow (2 * N)
        omega
      have hp0 : par (2 * N) = false := by simp [par]
      rw [hp0] at hcl
      exact ⟨n, hge, hcl⟩
    · intro N
      rcases hmid_close (2 * N + 1) with ⟨n, hn, hcl⟩
      have hge : N ≤ n := by
        have := len_ge_index P hgrow (2 * N + 1)
        omega
      have hp1 : par (2 * N + 1) = true := by simp [par]
      rw [hp1] at hcl
      exact ⟨n, hge, hcl⟩
  exact hnc (hallRay r hr_ray)

private lemma clause4a_finite_inter {V : Type*} {E : V → V → Prop} {w : V → V → ℝ}
    (hallRay : ∀ r : ℕ → V, IsRay E r → ∃ L : ℝ, Tendsto (meanWeight w r) atTop (nhds L))
    {r₁ r₂ : ℕ → V} {L₁ L₂ : ℝ}
    (hr₁ : IsRay E r₁) (hr₂ : IsRay E r₂) (heq : DirectedHalinEquiv E r₁ r₂)
    (hL₁ : Tendsto (meanWeight w r₁) atTop (nhds L₁))
    (hL₂ : Tendsto (meanWeight w r₂) atTop (nhds L₂))
    (hfin : (Set.range r₁ ∩ Set.range r₂).Finite) :
    L₁ = L₂ := by
  classical
  have hpre : (r₁ ⁻¹' (Set.range r₁ ∩ Set.range r₂)).Finite :=
    hfin.preimage hr₁.2.injOn
  rcases hpre.bddAbove with ⟨K, hK⟩
  let r₁' : ℕ → V := fun i => r₁ (i + (K + 1))
  have hr₁' : IsRay E r₁' :=
    ⟨fun i => by simpa [r₁', Nat.add_right_comm] using hr₁.1 (i + (K + 1)),
     fun i j hij => Nat.add_right_cancel (hr₁.2 hij)⟩
  have hL₁' : Tendsto (meanWeight w r₁') atTop (nhds L₁) :=
    tendsto_meanWeight_shift hL₁ (K + 1)
  have hdisj : ∀ i j, r₁' i ≠ r₂ j := by
    intro i j hij
    have hmem : i + (K + 1) ∈ r₁ ⁻¹' (Set.range r₁ ∩ Set.range r₂) :=
      ⟨⟨i + (K + 1), rfl⟩, ⟨j, hij.symm⟩⟩
    have hle : i + (K + 1) ≤ K := hK hmem
    omega
  have heq' : DirectedHalinEquiv E r₁' r₂ := by
    constructor
    · intro F
      set F' := F ∪ (Finset.range (K + 1)).image r₁
      rcases heq.1 F' with ⟨q, hq, hnd, havoid, ⟨i, hi⟩, ⟨j, hj⟩⟩
      have hge : K + 1 ≤ i := by
        by_contra hlt
        have hmem_q : r₁ i ∈ q := List.mem_of_head? hi
        have hmem_F' : r₁ i ∈ F' := Finset.mem_union_right _
          (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩)
        exact havoid _ hmem_q hmem_F'
      refine ⟨q, hq, hnd, fun x hx hF => havoid x hx (Finset.mem_union_left _ hF),
        ⟨i - (K + 1), ?_⟩, ⟨j, hj⟩⟩
      dsimp only [r₁']
      rwa [Nat.sub_add_cancel hge]
    · intro F
      set F' := F ∪ (Finset.range (K + 1)).image r₁
      rcases heq.2 F' with ⟨q, hq, hnd, havoid, ⟨i, hi⟩, ⟨j, hj⟩⟩
      have hge : K + 1 ≤ j := by
        by_contra hlt
        have hmem_q : r₁ j ∈ q := List.mem_of_getLast? hj
        have hmem_F' : r₁ j ∈ F' := Finset.mem_union_right _
          (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)
        exact havoid _ hmem_q hmem_F'
      refine ⟨q, hq, hnd, fun x hx hF => havoid x hx (Finset.mem_union_left _ hF),
        ⟨i, hi⟩, ⟨j - (K + 1), ?_⟩⟩
      dsimp only [r₁']
      rwa [Nat.sub_add_cancel hge]
  exact clause4a_disjoint hallRay hr₁' hr₂ heq' hL₁' hL₂ hdisj

private structure InterState {V : Type*} (E : V → V → Prop) (r₁ r₂ : ℕ → V) (b : Bool) where
  P : List V
  a : ℕ
  nodup : P.Nodup
  chunk : IsChunk E P (if b then r₂ a else r₁ a)
  disjCur : ∀ t ≥ a, (if b then r₂ t else r₁ t) ∉ P

private lemma clause4a_infinite_inter {V : Type*} {E : V → V → Prop} {w : V → V → ℝ}
    (hallRay : ∀ r : ℕ → V, IsRay E r → ∃ L : ℝ, Tendsto (meanWeight w r) atTop (nhds L))
    {r₁ r₂ : ℕ → V} {L₁ L₂ : ℝ}
    (hr₁ : IsRay E r₁) (hr₂ : IsRay E r₂)
    (hL₁ : Tendsto (meanWeight w r₁) atTop (nhds L₁))
    (hL₂ : Tendsto (meanWeight w r₂) atTop (nhds L₂))
    (hinf : (Set.range r₁ ∩ Set.range r₂).Infinite) :
    L₁ = L₂ := by
  classical
  by_contra hneq
  set δ : ℝ := |L₁ - L₂| / 4
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hneq)) (by norm_num)
  let ray : Bool → ℕ → V := fun b => if b then r₂ else r₁
  let lim : Bool → ℝ := fun b => if b then L₂ else L₁
  have hray_walk : ∀ b, IsWalk E (ray b) := fun b => by cases b <;> [exact hr₁.1; exact hr₂.1]
  have hray_inj : ∀ b, Function.Injective (ray b) := fun b => by
    cases b <;> [exact hr₁.2; exact hr₂.2]
  have hray_lim : ∀ b, Tendsto (meanWeight w (ray b)) atTop (nhds (lim b)) := fun b => by
    cases b <;> [exact hL₁; exact hL₂]
  have hray_inf : ∀ b, (Set.range (ray b) ∩ Set.range (ray (!b))).Infinite := fun b => by
    cases b
    · exact hinf
    · simpa [ray, Set.inter_comm] using hinf
  have hstep : ∀ (b : Bool) (st : InterState E r₁ r₂ b),
      ∃ (st' : InterState E r₁ r₂ (!b)) (seg₁ rest : List V) (m : ℕ),
        st.a < m ∧
        0 < seg₁.length ∧
        st'.P = (st.P ++ seg₁) ++ rest ∧
        firstOr seg₁ (ray b m) = ray b st.a ∧
        firstOr rest (ray (!b) st'.a) = ray b m ∧
        |chunkWeight w (st.P ++ seg₁) (ray b m) / ((st.P ++ seg₁).length : ℝ) - lim b| < δ := by
    intro b st
    have hst_chunk : IsChunk E st.P (ray b st.a) := by
      cases b <;> exact st.chunk
    have hst_disjCur : ∀ t ≥ st.a, ray b t ∉ st.P := by
      cases b <;> exact st.disjCur
    rcases exists_ray_segment_close (hray_lim b) st.a st.P.length
        (chunkWeight w st.P (ray b st.a)) hδ with ⟨m, hm, hclose⟩
    set seg₁ := segList (ray b) st.a m
    set P_mid := st.P ++ seg₁
    have hseg₁_pos : 0 < seg₁.length := by simp [seg₁, segList_length]; omega
    have hseg₁_fo : firstOr seg₁ (ray b m) = ray b st.a := firstOr_segList (ray b) (le_of_lt hm)
    have hmid_chunk : IsChunk E P_mid (ray b m) := by
      rw [isChunk_append, hseg₁_fo]
      exact ⟨hst_chunk, isChunk_segList (hray_walk b) (le_of_lt hm)⟩
    have hmid_nd : P_mid.Nodup := by
      rw [List.nodup_append]
      refine ⟨st.nodup, nodup_segList (hray_inj b) st.a m, fun x hxP y hyS hxy => ?_⟩
      subst hxy
      rcases (mem_segList (ray b) st.a m x).1 hyS with ⟨t, hat, _, rfl⟩
      exact hst_disjCur t hat hxP
    have hmid_disjCur : ∀ t ≥ m, ray b t ∉ P_mid := by
      intro t ht hmem
      rcases List.mem_append.1 hmem with hP | hS
      · exact hst_disjCur t (le_trans (le_of_lt hm) ht) hP
      · rcases (mem_segList (ray b) st.a m _).1 hS with ⟨u, _, hum, hequ⟩
        have := hray_inj b hequ
        omega
    have hused_fin : (ray (!b) ⁻¹' (P_mid.toFinset : Set V)).Finite :=
      (Finset.finite_toSet P_mid.toFinset).preimage (hray_inj (!b)).injOn
    rcases hused_fin.bddAbove with ⟨T0, hT0⟩
    set T := T0 + 1
    have hT_disj : ∀ s ≥ T, ray (!b) s ∉ P_mid := by
      intro s hs hmem
      have : s ∈ ray (!b) ⁻¹' (P_mid.toFinset : Set V) := by
        simpa [Set.mem_preimage] using hmem
      have hle : s ≤ T0 := hT0 this
      omega
    set Bad : Finset V := (Finset.range (m + 1)).image (ray b) ∪ (Finset.range T).image (ray (!b))
    have hdiff_inf : ((Set.range (ray b) ∩ Set.range (ray (!b))) \ (Bad : Set V)).Infinite :=
      (hray_inf b).sdiff (Finset.finite_toSet Bad)
    rcases hdiff_inf.nonempty with ⟨v₀, ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩, hv₀_bad⟩
    have hi₀_gt : m < i₀ := by
      by_contra hle
      apply hv₀_bad
      refine Finset.mem_coe.2 (Finset.mem_union_left _ ?_)
      exact Finset.mem_image.2 ⟨i₀, Finset.mem_range.2 (by omega), hi₀⟩
    have hj₀_ge : T ≤ j₀ := by
      by_contra hlt
      apply hv₀_bad
      refine Finset.mem_coe.2 (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.2 ⟨j₀, Finset.mem_range.2 (by omega), hj₀⟩
    set S_hit : Set ℕ := ray (!b) ⁻¹' (ray b '' Set.Icc m i₀)
    have hS_fin : S_hit.Finite :=
      ((Set.finite_Icc m i₀).image (ray b)).preimage (hray_inj (!b)).injOn
    have hj₀_mem : j₀ ∈ hS_fin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨i₀, ⟨le_of_lt hi₀_gt, le_rfl⟩, hi₀.trans hj₀.symm⟩
    set j₁ := hS_fin.toFinset.max' ⟨j₀, hj₀_mem⟩
    have hj₁_mem : j₁ ∈ S_hit := (Set.Finite.mem_toFinset hS_fin).1 (Finset.max'_mem _ _)
    have hj₁_ge : j₀ ≤ j₁ := Finset.le_max' _ j₀ hj₀_mem
    have hj₁_max : ∀ s ∈ S_hit, s ≤ j₁ := fun s hs =>
      Finset.le_max' _ s ((Set.Finite.mem_toFinset hS_fin).2 hs)
    rcases hj₁_mem with ⟨i₁, ⟨hmi₁, hi₁i₀⟩, heq₁⟩
    set seg₂ := segList (ray b) m i₁
    set P' := P_mid ++ seg₂
    have hseg₂_fo : firstOr seg₂ (ray (!b) j₁) = ray b m := by
      rw [← heq₁]
      exact firstOr_segList (ray b) hmi₁
    have hP'_chunk : IsChunk E P' (ray (!b) j₁) := by
      rw [isChunk_append, hseg₂_fo]
      refine ⟨hmid_chunk, ?_⟩
      rw [← heq₁]
      exact isChunk_segList (hray_walk b) hmi₁
    have hP'_nd : P'.Nodup := by
      rw [List.nodup_append]
      refine ⟨hmid_nd, nodup_segList (hray_inj b) m i₁, fun x hxP y hyS hxy => ?_⟩
      subst hxy
      rcases (mem_segList (ray b) m i₁ x).1 hyS with ⟨t, hmt, _, rfl⟩
      exact hmid_disjCur t hmt hxP
    have hP'_disjCur : ∀ s ≥ j₁, ray (!b) s ∉ P' := by
      intro s hs hmem
      rcases List.mem_append.1 hmem with hMid | hS2
      · exact hT_disj s (le_trans hj₀_ge (le_trans hj₁_ge hs)) hMid
      · rcases (mem_segList (ray b) m i₁ _).1 hS2 with ⟨t, hmt, hti₁, heqt⟩
        have hs_mem : s ∈ S_hit := ⟨t, ⟨hmt, le_trans (le_of_lt hti₁) hi₁i₀⟩, heqt⟩
        have hs_le : s ≤ j₁ := hj₁_max s hs_mem
        have hs_eq : s = j₁ := le_antisymm hs_le hs
        subst hs_eq
        have : t = i₁ := hray_inj b (heqt.trans heq₁.symm)
        omega
    let hst' : InterState E r₁ r₂ (!b) :=
      { P := P'
        a := j₁
        nodup := hP'_nd
        chunk := by cases b <;> exact hP'_chunk
        disjCur := by cases b <;> exact hP'_disjCur }
    refine ⟨hst', seg₁, seg₂, m, hm, hseg₁_pos, rfl, hseg₁_fo, hseg₂_fo, ?_⟩
    have hcw_mid : chunkWeight w P_mid (ray b m) =
        chunkWeight w st.P (ray b st.a) + (weightSum w (ray b) m - weightSum w (ray b) st.a) := by
      rw [chunkWeight_append, hseg₁_fo, chunkWeight_segList w (ray b) (le_of_lt hm)]
    have hlen_mid : P_mid.length = st.P.length + (m - st.a) := by
      simp [P_mid, seg₁, segList_length]
    rw [hcw_mid, hlen_mid]
    exact hclose
  let par : ℕ → Bool := fun k => decide (k % 2 = 1)
  have hpar_succ : ∀ k, par (k + 1) = !(par k) := by
    intro k
    dsimp only [par]
    by_cases h : k % 2 = 0
    · have h1 : (k + 1) % 2 = 1 := by omega
      have h0 : k % 2 ≠ 1 := by omega
      simp [h1, h0]
    · have h1 : (k + 1) % 2 ≠ 1 := by omega
      have h0 : k % 2 = 1 := by omega
      simp [h1, h0]
  let st0 : InterState E r₁ r₂ (par 0) :=
    { P := []
      a := 0
      nodup := List.nodup_nil
      chunk := trivial
      disjCur := fun _ _ h => List.not_mem_nil h }
  let stepFn : ∀ k, InterState E r₁ r₂ (par k) → InterState E r₁ r₂ (par (k + 1)) := fun k st =>
    (hpar_succ k).symm ▸ Classical.choose (hstep (par k) st)
  let seq : ∀ k, InterState E r₁ r₂ (par k) := Nat.rec st0 stepFn
  let P : ℕ → List V := fun k => (seq k).P
  have hstep_spec : ∀ k,
      ∃ (seg₁ rest : List V) (m : ℕ),
        (seq k).a < m ∧ 0 < seg₁.length ∧
        P (k + 1) = (P k ++ seg₁) ++ rest ∧
        firstOr seg₁ (ray (par k) m) = ray (par k) (seq k).a ∧
        firstOr rest (ray (par (k + 1)) (seq (k + 1)).a) = ray (par k) m ∧
        |chunkWeight w (P k ++ seg₁) (ray (par k) m) / ((P k ++ seg₁).length : ℝ) -
          lim (par k)| < δ := by
    intro k
    have hsp := Classical.choose_spec (hstep (par k) (seq k))
    have hcast : ∀ (b' : Bool) (hb : b' = !(par k))
        (st' : InterState E r₁ r₂ (!(par k))),
        let st'' : InterState E r₁ r₂ b' := hb.symm ▸ st'
        st''.P = st'.P ∧ ray b' st''.a = ray (!(par k)) st'.a := by
      rintro _ rfl st'
      exact ⟨rfl, rfl⟩
    rcases hcast (par (k + 1)) (hpar_succ k) (Classical.choose (hstep (par k) (seq k))) with
      ⟨hPeq, hrayEq⟩
    rcases hsp with ⟨seg₁, rest, m, hm, hs1, hP', hfo1, hfoR, hcl⟩
    refine ⟨seg₁, rest, m, hm, hs1, ?_, hfo1, ?_, hcl⟩
    · change (stepFn k (seq k)).P = _; rw [hPeq]; exact hP'
    · change firstOr rest (ray (par (k + 1)) (stepFn k (seq k)).a) = _
      rw [hrayEq]; exact hfoR
  have hgrow : ∀ k, (P k).length < (P (k + 1)).length := by
    intro k
    rcases hstep_spec k with ⟨seg₁, rest, _, _, hs1, hP', _, _, _⟩
    rw [hP', List.length_append, List.length_append]
    omega
  have hchain : ∀ k, ∃ s, P (k + 1) = P k ++ s := by
    intro k
    rcases hstep_spec k with ⟨seg₁, rest, _, _, _, hP', _, _, _⟩
    exact ⟨seg₁ ++ rest, by rw [hP', List.append_assoc]⟩
  let r : ℕ → V := limitWalk P hgrow
  have hst_ck : ∀ (b : Bool) (st : InterState E r₁ r₂ b), IsChunk E st.P (ray b st.a) := by
    intro b st; cases b <;> exact st.chunk
  have hr_ray : IsRay E r :=
    ⟨limitWalk_isWalk hgrow hchain fun k => ⟨ray (par k) (seq k).a, hst_ck (par k) (seq k)⟩,
     limitWalk_injective hgrow hchain fun k => (seq k).nodup⟩
  have hmid_close : ∀ k, ∃ n, (P k).length < n ∧ |meanWeight w r n - lim (par k)| < δ := by
    intro k
    rcases hstep_spec k with ⟨seg₁, rest, m, _, hs1, hP', _, hfoR, hcl⟩
    rcases hstep_spec (k + 1) with ⟨seg₁', rest', m', _, hs1', hP'', hfo1', _, _⟩
    set P_mid := P k ++ seg₁
    refine ⟨P_mid.length, by simp [P_mid]; omega, ?_⟩
    have hws : weightSum w r P_mid.length = chunkWeight w P_mid (ray (par k) m) := by
      refine weightSum_eq_chunkWeight w r P_mid (ray (par k) m) ?_ ?_
      · intro j hj
        have hj' : j < (P (k + 1)).length := by rw [hP', List.length_append]; omega
        dsimp only [r]
        rw [limitWalk_getElem hgrow hchain (k + 1) j hj']
        simp [hP', List.getElem_append_left hj]
      · have hlt : P_mid.length < (P (k + 2)).length := by
          have hlen1 : (P (k + 1)).length = P_mid.length + rest.length := by
            rw [hP', List.length_append]
          have hlen2 : (P (k + 2)).length = (P (k + 1)).length + seg₁'.length + rest'.length := by
            rw [hP'', List.length_append, List.length_append]
          omega
        dsimp only [r]
        rw [limitWalk_getElem hgrow hchain (k + 2) P_mid.length hlt]
        have hP2 : P (k + 2) = P_mid ++ (rest ++ (seg₁' ++ rest')) := by
          rw [hP'', hP']
          simp [P_mid, List.append_assoc]
        have hpos_tail : 0 < (rest ++ (seg₁' ++ rest')).length := by simp; omega
        have hpos_next : 0 < (seg₁' ++ rest').length := by simp; omega
        have hget : (P (k + 2))[P_mid.length]'hlt =
            (rest ++ (seg₁' ++ rest'))[0]'hpos_tail := by
          simp [hP2]
        rw [hget, getElem_zero_append rest (seg₁' ++ rest') hpos_tail hpos_next]
        have hhead_next : (seg₁' ++ rest')[0]'hpos_next = ray (par (k + 1)) (seq (k + 1)).a := by
          rw [List.getElem_append_left hs1', ← firstOr_of_ne_nil hs1' (ray (par (k + 1)) m'), hfo1']
        rw [hhead_next, hfoR]
    unfold meanWeight
    rw [hws]
    exact hcl
  have hnc : ¬ ∃ L : ℝ, Tendsto (meanWeight w r) atTop (nhds L) := by
    refine not_convergent_of_oscillate hneq ?_ ?_
    · intro N
      rcases hmid_close (2 * N) with ⟨n, hn, hcl⟩
      have hge : N ≤ n := by
        have := len_ge_index P hgrow (2 * N)
        omega
      have hp0 : par (2 * N) = false := by simp [par]
      rw [hp0] at hcl
      exact ⟨n, hge, hcl⟩
    · intro N
      rcases hmid_close (2 * N + 1) with ⟨n, hn, hcl⟩
      have hge : N ≤ n := by
        have := len_ge_index P hgrow (2 * N + 1)
        omega
      have hp1 : par (2 * N + 1) = true := by simp [par]
      rw [hp1] at hcl
      exact ⟨n, hge, hcl⟩
  exact hnc (hallRay r hr_ray)

private lemma clause4a :
    ∀ (V : Type*) (E : V → V → Prop) (w : V → V → ℝ),
      (∀ x y, E x y → 0 < w x y) →
      (∀ r : ℕ → V, IsRay E r → ∃ L : ℝ, Tendsto (meanWeight w r) atTop (nhds L)) →
      ∀ (r₁ r₂ : ℕ → V) (L₁ L₂ : ℝ),
        IsRay E r₁ → IsRay E r₂ → DirectedHalinEquiv E r₁ r₂ →
        Tendsto (meanWeight w r₁) atTop (nhds L₁) →
        Tendsto (meanWeight w r₂) atTop (nhds L₂) →
        L₁ = L₂ := by
  intro V E w _ hallRay r₁ r₂ L₁ L₂ hr₁ hr₂ heq hL₁ hL₂
  by_cases hfin : (Set.range r₁ ∩ Set.range r₂).Finite
  · exact clause4a_finite_inter hallRay hr₁ hr₂ heq hL₁ hL₂ hfin
  · exact clause4a_infinite_inter hallRay hr₁ hr₂ hL₁ hL₂ hfin

private lemma clause4b :
    ∀ (V : Type*) (E : V → V → Prop) (w : V → V → ℝ) (p : ℕ → V) (L : ℝ),
      IsWalk E p →
      Tendsto (fun i : ℕ => w (p i) (p (i + 1))) atTop (nhds L) →
      Tendsto (meanWeight w p) atTop (nhds L) := by
  intro V E w p L _ ha
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  rcases ha (ε / 2) (by linarith) with ⟨N, hN⟩
  set C : ℝ := ∑ i ∈ Finset.range N, |w (p i) (p (i + 1)) - L|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set M : ℕ := max (max N 1) (Nat.floor (2 * C / ε) + 1)
  refine ⟨M, fun n hn => ?_⟩
  have hNn : N ≤ n := le_trans (le_trans (le_max_left N 1) (le_max_left _ _)) hn
  have h1n : 1 ≤ n := le_trans (le_trans (le_max_right N 1) (le_max_left _ _)) hn
  have hCn : Nat.floor (2 * C / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  rw [Real.dist_eq]
  unfold meanWeight weightSum
  have hrew : (∑ i ∈ Finset.range n, w (p i) (p (i + 1))) / (n : ℝ) - L =
      (∑ i ∈ Finset.range n, (w (p i) (p (i + 1)) - L)) / (n : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hn0]
  rw [hrew, abs_div, abs_of_pos hn_pos]
  have hsplit : ∑ i ∈ Finset.range n, (w (p i) (p (i + 1)) - L) =
      (∑ i ∈ Finset.range N, (w (p i) (p (i + 1)) - L)) +
      (∑ j ∈ Finset.range (n - N), (w (p (N + j)) (p (N + j + 1)) - L)) := by
    have h := Finset.sum_range_add (fun i => w (p i) (p (i + 1)) - L) N (n - N)
    rw [Nat.add_sub_of_le hNn] at h
    rw [h]
  have h1_le : |∑ i ∈ Finset.range N, (w (p i) (p (i + 1)) - L)| ≤ C :=
    Finset.abs_sum_le_sum_abs _ _
  have h2_le : |∑ j ∈ Finset.range (n - N), (w (p (N + j)) (p (N + j + 1)) - L)| ≤
      ((n - N : ℕ) : ℝ) * (ε / 2) := by
    calc |∑ j ∈ Finset.range (n - N), (w (p (N + j)) (p (N + j + 1)) - L)|
        ≤ ∑ j ∈ Finset.range (n - N), |w (p (N + j)) (p (N + j + 1)) - L| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (n - N), (ε / 2) := by
          refine Finset.sum_le_sum fun j _ => le_of_lt ?_
          simpa [Real.dist_eq] using hN (N + j) (Nat.le_add_right N j)
      _ = ((n - N : ℕ) : ℝ) * (ε / 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hsub_le : ((n - N : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n N
  have hC_lt : C / (n : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hn_pos]
    have hfl : 2 * C / ε < ((Nat.floor (2 * C / ε) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one (2 * C / ε)
    have hle_n : ((Nat.floor (2 * C / ε) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hCn
    have hlt_n : 2 * C / ε < (n : ℝ) := lt_of_lt_of_le hfl hle_n
    rw [div_lt_iff₀ hε] at hlt_n
    linarith
  calc |∑ i ∈ Finset.range n, (w (p i) (p (i + 1)) - L)| / (n : ℝ)
      ≤ (C + ((n - N : ℕ) : ℝ) * (ε / 2)) / (n : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
        rw [hsplit]
        exact le_trans (abs_add_le _ _) (add_le_add h1_le h2_le)
    _ ≤ (C + (n : ℝ) * (ε / 2)) / (n : ℝ) := by
        gcongr
    _ = C / (n : ℝ) + ε / 2 := by
        field_simp [hn0]
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

private lemma clause4c :
    ∃ w₁ w₂ : ℕ → ℕ → ℝ,
      (∀ x y, y = x + 1 → 0 < w₁ x y ∧ w₁ x y ≤ 2) ∧
      (∀ x y, y = x + 1 → 0 < w₂ x y ∧ w₂ x y ≤ 2) ∧
      (∃ L : ℝ, Tendsto (meanWeight w₁ id) atTop (nhds L)) ∧
      (¬ ∃ L : ℝ, Tendsto (meanWeight w₂ id) atTop (nhds L)) := by
  let w₁ : ℕ → ℕ → ℝ := fun _ _ => 1
  let w₂ : ℕ → ℕ → ℝ := fun x _ => if Nat.log 4 (x + 1) % 2 = 0 then 1 else 2
  refine ⟨w₁, w₂, ?_, ?_, ?_, ?_⟩
  · intro _ _ _; norm_num [w₁]
  · intro x _ _; dsimp only [w₂]; split_ifs <;> norm_num
  · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold meanWeight weightSum
    simp [w₁, hn0]
  · refine not_convergent_of_sep (a := (4 : ℝ) / 3) (b := (5 : ℝ) / 3) (by norm_num) ?_ ?_
    · intro N
      set k := N
      set A := 4 ^ (2 * k)
      set n := 4 ^ (2 * k + 1) - 1
      have hA_pos : 1 ≤ A := Nat.one_le_pow _ _ (by norm_num)
      have h4A : 4 ^ (2 * k + 1) = 4 * A := by rw [pow_succ']
      have hn_ge : N ≤ n := by
        have hlt : 2 * k + 1 < 4 ^ (2 * k + 1) := Nat.lt_pow_self (by norm_num : 1 < 4)
        omega
      refine ⟨n, hn_ge, ?_⟩
      have hws : weightSum w₂ id n ≤ 2 * ((A - 1 : ℕ) : ℝ) + (3 * A : ℕ) := by
        have hsplit := weightSum_add w₂ id (A - 1) (3 * A)
        have hsum_idx : (A - 1) + 3 * A = n := by omega
        rw [hsum_idx] at hsplit
        rw [hsplit]
        refine add_le_add ?_ ?_
        · calc weightSum w₂ id (A - 1)
              ≤ ∑ _i ∈ Finset.range (A - 1), (2 : ℝ) := by
                refine Finset.sum_le_sum fun i _ => ?_
                dsimp only [w₂]; split_ifs <;> norm_num
            _ = 2 * ((A - 1 : ℕ) : ℝ) := by
                simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        · refine le_of_eq ?_
          calc ∑ j ∈ Finset.range (3 * A), w₂ (id (A - 1 + j)) (id (A - 1 + j + 1))
              = ∑ _j ∈ Finset.range (3 * A), (1 : ℝ) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [Finset.mem_range] at hj
                have hlog : Nat.log 4 (A - 1 + j + 1) = 2 * k :=
                  log4_eq_of_bounds (by omega) (by omega)
                dsimp only [w₂, id]
                rw [hlog]
                have : (2 * k) % 2 = 0 := by omega
                simp [this]
            _ = ((3 * A : ℕ) : ℝ) := by simp
      unfold meanWeight
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hn_pos]
      have hA_sub : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hA_pos
      have hn_eq : (n : ℝ) = 4 * (A : ℝ) - 1 := by
        have : n + 1 = 4 * A := by omega
        have hcast : (n : ℝ) + 1 = 4 * (A : ℝ) := by exact_mod_cast this
        linarith
      have hA_r : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_pos
      rw [hA_sub] at hws
      push_cast at hws
      linarith
    · intro N
      set k := N
      set A := 4 ^ (2 * k + 1)
      set n := 4 ^ (2 * k + 2) - 1
      have hA_pos : 1 ≤ A := Nat.one_le_pow _ _ (by norm_num)
      have h4A : 4 ^ (2 * k + 2) = 4 * A := by rw [pow_succ']
      have hn_ge : N ≤ n := by
        have hlt : 2 * k + 2 < 4 ^ (2 * k + 2) := Nat.lt_pow_self (by norm_num : 1 < 4)
        omega
      refine ⟨n, hn_ge, ?_⟩
      have hws : ((A - 1 : ℕ) : ℝ) + 2 * ((3 * A : ℕ) : ℝ) ≤ weightSum w₂ id n := by
        have hsplit := weightSum_add w₂ id (A - 1) (3 * A)
        have hsum_idx : (A - 1) + 3 * A = n := by omega
        rw [hsum_idx] at hsplit
        rw [hsplit]
        refine add_le_add ?_ ?_
        · calc ((A - 1 : ℕ) : ℝ)
              = ∑ _i ∈ Finset.range (A - 1), (1 : ℝ) := by simp
            _ ≤ weightSum w₂ id (A - 1) := by
                refine Finset.sum_le_sum fun i _ => ?_
                dsimp only [w₂]; split_ifs <;> norm_num
        · refine le_of_eq ?_
          calc 2 * ((3 * A : ℕ) : ℝ)
              = ∑ _j ∈ Finset.range (3 * A), (2 : ℝ) := by
                simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ = ∑ j ∈ Finset.range (3 * A), w₂ (id (A - 1 + j)) (id (A - 1 + j + 1)) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [Finset.mem_range] at hj
                have hlog : Nat.log 4 (A - 1 + j + 1) = 2 * k + 1 :=
                  log4_eq_of_bounds (by omega) (by omega)
                dsimp only [w₂, id]
                rw [hlog]
                simp
      unfold meanWeight
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [le_div_iff₀ hn_pos]
      have hA_sub : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hA_pos
      have hn_eq : (n : ℝ) = 4 * (A : ℝ) - 1 := by
        have : n + 1 = 4 * A := by omega
        have hcast : (n : ℝ) + 1 = 4 * (A : ℝ) := by exact_mod_cast this
        linarith
      have hA_r : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_pos
      rw [hA_sub] at hws
      push_cast at hws
      linarith


/-! ### New part 3: tail sufficiency (3a) -/

private lemma isChunk_segList_of {V : Type*} {E : V → V → Prop} {r : ℕ → V} {a b : ℕ}
    (hab : a ≤ b) (hE : ∀ i, a ≤ i → i < b → E (r i) (r (i + 1))) :
    IsChunk E (segList r a b) (r b) := by
  rw [isChunk_iff_fin]
  intro i
  have hlen : (segList r a b).length = b - a := segList_length r a b
  have hi : i.1 < b - a := by omega
  have hget : (segList r a b)[i.1]'i.2 = r (a + i.1) := by simp [segList]
  rw [hget]
  by_cases hlt : i.1 + 1 < (segList r a b).length
  · rw [dif_pos hlt]
    have hget2 : (segList r a b)[i.1 + 1]'hlt = r (a + (i.1 + 1)) := by simp [segList]
    rw [hget2, ← Nat.add_assoc]
    exact hE (a + i.1) (by omega) (by omega)
  · rw [dif_neg hlt]
    have heq : a + i.1 + 1 = b := by omega
    simpa [heq] using hE (a + i.1) (by omega) (by omega)

/-- After some time every edge that the walk uses is used infinitely often. -/
private lemma eventually_infOften {V : Type*} [Finite V] (p : ℕ → V) :
    ∃ N, ∀ i ≥ N, InfOften p (p i) (p (i + 1)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hfin : ∀ e : V × V, ∃ N, ¬ InfOften p e.1 e.2 → ∀ i ≥ N, ¬ (p i = e.1 ∧ p (i + 1) = e.2) := by
    intro e
    by_cases h : InfOften p e.1 e.2
    · exact ⟨0, fun h' => absurd h h'⟩
    · unfold InfOften at h
      push Not at h
      obtain ⟨N, hN⟩ := h
      refine ⟨N, fun _ i hi ⟨h1, h2⟩ => hN i hi h1 h2⟩
  choose Ne hNe using hfin
  refine ⟨Finset.univ.sup Ne, fun i hi => ?_⟩
  by_contra hno
  have hle : Ne (p i, p (i + 1)) ≤ i :=
    le_trans (Finset.le_sup (f := Ne) (Finset.mem_univ _)) hi
  exact hNe (p i, p (i + 1)) hno i hle ⟨rfl, rfl⟩

/-- The closed walk made of `p` on `[a, n)` followed by `p` on `[t, s)`, where `p n = p t` and
`p s = p a`, has mean `μ` when all closed walks of the tail graph do. -/
private lemma seg_cycle_balance {V : Type*} (w : V → V → ℝ) (p : ℕ → V) (μ : ℝ)
    (hcyc : ∀ c : List V, IsCycle (InfOften p) c → cycleMean w c = μ)
    {a n t s : ℕ} (han : a < n) (hts : t ≤ s) (hnt : p n = p t) (hsa : p s = p a)
    (h1 : ∀ i, a ≤ i → i < n → InfOften p (p i) (p (i + 1)))
    (h2 : ∀ i, t ≤ i → i < s → InfOften p (p i) (p (i + 1))) :
    (weightSum w p n - weightSum w p a) + (weightSum w p s - weightSum w p t) =
      μ * (((n - a : ℕ) : ℝ) + ((s - t : ℕ) : ℝ)) := by
  set cy := segList p a n ++ segList p t s with hc
  have hlen : cy.length = (n - a) + (s - t) := by simp [hc, segList_length]
  have hpos : 0 < cy.length := by omega
  have hc0 : cy[0]'(hpos) = p a := by
    have hpos1 : 0 < (segList p a n).length := by rw [segList_length]; omega
    simp only [hc]
    rw [List.getElem_append_left hpos1]
    simp [segList]
  have hchunk : IsChunk (InfOften p) cy (cy[0]'(hpos)) := by
    rw [hc0, hc, isChunk_append]
    refine ⟨?_, ?_⟩
    · rw [← hsa, firstOr_segList p hts, ← hnt]
      exact isChunk_segList_of (le_of_lt han) h1
    · rw [← hsa]
      exact isChunk_segList_of hts h2
  have hcycle := isCycle_of_isChunk hpos hchunk
  have hmean := hcyc cy hcycle
  have hw := chunkWeight_of_isCycle w hpos
  rw [hmean, hc0] at hw
  rw [hc, chunkWeight_append, ← hsa, firstOr_segList p hts, ← hnt,
    chunkWeight_segList w p (le_of_lt han), chunkWeight_segList w p hts] at hw
  rw [hw, hlen]
  push_cast
  ring

private lemma clause3a_tail :
    ∀ (V : Type*) [Fintype V] (E : V → V → Prop) (w : V → V → ℝ) (p : ℕ → V) (μ : ℝ),
        (∀ x y, E x y → 0 < w x y) → IsWalk E p →
        (∀ c : List V, IsCycle (InfOften p) c → cycleMean w c = μ) →
        Tendsto (meanWeight w p) atTop (nhds μ) := by
  intro V _ E w p μ _ _ hcyc
  classical
  obtain ⟨N, hN⟩ := eventually_infOften p
  -- `p N` is visited after every time
  have hret : ∀ t, ∃ s, t < s ∧ p s = p N := by
    intro t
    obtain ⟨i, hi, hpi, _⟩ := hN N le_rfl (t + 1)
    exact ⟨i, by omega, hpi⟩
  -- for every vertex visited after `N`, a fixed return segment to `p N`
  have hdata : ∀ u : V, ∃ ts : ℕ × ℕ, (∃ m ≥ N, p m = u) →
      N ≤ ts.1 ∧ ts.1 < ts.2 ∧ p ts.1 = u ∧ p ts.2 = p N := by
    intro u
    by_cases h : ∃ m ≥ N, p m = u
    · obtain ⟨m, hm, hpm⟩ := h
      obtain ⟨s, hs, hps⟩ := hret m
      exact ⟨(m, s), fun _ => ⟨hm, hs, hpm, hps⟩⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose ts hts using hdata
  let R : V → ℝ := fun u =>
    (weightSum w p (ts u).2 - weightSum w p (ts u).1) - μ * (((ts u).2 - (ts u).1 : ℕ) : ℝ)
  let C : ℝ := |weightSum w p N - μ * N| + ∑ u : V, |R u|
  have hkey : ∀ n, N < n →
      weightSum w p n - μ * n = (weightSum w p N - μ * N) - R (p n) := by
    intro n hn
    obtain ⟨h1, h2, h3, h4⟩ := hts (p n) ⟨n, le_of_lt hn, rfl⟩
    have hb := seg_cycle_balance w p μ hcyc hn (le_of_lt h2) h3.symm h4
      (fun i hi _ => hN i hi) (fun i hi _ => hN i (le_trans h1 hi))
    have hcast1 : ((n - N : ℕ) : ℝ) = (n : ℝ) - N := by
      rw [Nat.cast_sub (le_of_lt hn)]
    rw [hcast1] at hb
    simp only [R]
    linarith
  have hbound : ∀ n, N < n → |weightSum w p n - μ * n| ≤ C := by
    intro n hn
    rw [hkey n hn]
    calc |(weightSum w p N - μ * N) - R (p n)|
        ≤ |weightSum w p N - μ * N| + |R (p n)| := abs_sub _ _
      _ ≤ C := by
        simp only [C]
        gcongr
        exact Finset.single_le_sum (f := fun u => |R u|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ _)
  have hlim : Tendsto (fun n : ℕ => meanWeight w p n - μ) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_nat C)
    filter_upwards [eventually_gt_atTop N] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have heq : meanWeight w p n - μ = (weightSum w p n - μ * n) / n := by
      unfold meanWeight
      field_simp
    rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hn0]
    exact div_le_div_of_nonneg_right (hbound n hn) (le_of_lt hn0)
  have := hlim.add_const μ
  simpa using this

/-! ### New part 3: all positive weights at once (3a'') -/

private lemma empFreq_eq_zero_of_not_edge {V : Type*} [DecidableEq V] {E : V → V → Prop}
    {p : ℕ → V} (hp : IsWalk E p) {u v : V} (hne : ¬ E u v) (n : ℕ) :
    empFreq p n u v = 0 := by
  unfold empFreq
  have hempty : (Finset.range n).filter (fun i => p i = u ∧ p (i + 1) = v) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro i _ ⟨rfl, rfl⟩
    exact hne (hp i)
  rw [hempty]
  simp

private lemma clause3a_all :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (E : V → V → Prop) (p : ℕ → V),
        IsWalk E p →
        ((∀ w : V → V → ℝ, (∀ x y, E x y → 0 < w x y) →
            ∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L)) ↔
          ∀ u v, ∃ f : ℝ, Tendsto (fun n => empFreq p n u v) atTop (nhds f)) := by
  intro V _ _ E p hp
  constructor
  · intro hall u v
    by_cases he : E u v
    · obtain ⟨L₁, h₁⟩ := hall (fun _ _ => 1) (fun _ _ _ => one_pos)
      obtain ⟨L₂, h₂⟩ := hall (fun x y => 1 + if x = u ∧ y = v then 1 else 0)
        (fun x y _ => by positivity)
      refine ⟨L₂ - L₁, (h₂.sub h₁).congr fun n => ?_⟩
      rw [meanWeight_eq_sum_empFreq, meanWeight_eq_sum_empFreq, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      simp only [add_sub_cancel_left, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro y _ hy; simp [hy]
        · simp
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [hx]
      · simp
    · exact ⟨0, by simp [empFreq_eq_zero_of_not_edge hp he]⟩
  · intro hf w hw
    choose ν hν using hf
    exact ⟨_, ((clause3b V E w p ν hw hp hν).2.2).2.2⟩

/-! ### New part 3: cyclomatic number at most 2 (3a''') — linear algebra of circulations -/

open Classical in
private noncomputable def tailE {V : Type*} [Fintype V] (p : ℕ → V) : Finset (V × V) :=
  Finset.univ.filter fun e : V × V => InfOften p e.1 e.2

open Classical in
private noncomputable def tailV {V : Type*} [Fintype V] (p : ℕ → V) : Finset V :=
  Finset.univ.filter fun v : V => ∃ u, InfOften p u v

private lemma tailBetti_eq {V : Type*} [Fintype V] (p : ℕ → V) :
    tailBetti p = ((tailE p).card : ℤ) - (tailV p).card + 1 := rfl

private lemma mem_tailE {V : Type*} [Fintype V] {p : ℕ → V} {e : V × V} :
    e ∈ tailE p ↔ InfOften p e.1 e.2 := by
  classical
  simp [tailE]

private lemma mem_tailV {V : Type*} [Fintype V] {p : ℕ → V} {v : V} :
    v ∈ tailV p ↔ ∃ u, InfOften p u v := by
  classical
  simp [tailV]

/-- Boundary map on functions on the tail edges: inflow minus outflow. -/
private noncomputable def bdry {V : Type*} [Fintype V] [DecidableEq V] (p : ℕ → V) :
    ({e // e ∈ tailE p} → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f v := ∑ e : {e // e ∈ tailE p},
    f e * ((if e.1.2 = v then 1 else 0) - (if e.1.1 = v then 1 else 0))
  map_add' f g := by
    ext v
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    ext v
    simp [mul_assoc, Finset.mul_sum]

private lemma bdry_single {V : Type*} [Fintype V] [DecidableEq V] (p : ℕ → V)
    (e₀ : {e // e ∈ tailE p}) :
    bdry p (Pi.single e₀ 1) = Pi.single e₀.1.2 1 - Pi.single e₀.1.1 1 := by
  ext v
  simp only [bdry, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
  rw [Finset.sum_eq_single e₀]
  · simp [Pi.single_apply, eq_comm]
  · intro b _ hb
    simp [hb]
  · simp

private lemma bdry_range {V : Type*} [Fintype V] [DecidableEq V] (p : ℕ → V) :
    (tailV p).card ≤ Module.finrank ℝ (LinearMap.range (bdry p)) + 1 := by
  obtain ⟨N, hN⟩ := eventually_infOften p
  set v₀ := p (N + 1) with hv₀def
  have hv₀ : v₀ ∈ tailV p := mem_tailV.2 ⟨p N, hN N le_rfl⟩
  have hreach : ∀ k, (Pi.single (p (N + 1 + k)) (1 : ℝ) - Pi.single v₀ 1 : V → ℝ) ∈
      LinearMap.range (bdry p) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp [hv₀def]⟩
    | succ k ih =>
      have hmem : (p (N + 1 + k), p (N + 1 + k + 1)) ∈ tailE p :=
        mem_tailE.2 (hN _ (by omega))
      have h1 := bdry_single p ⟨_, hmem⟩
      have hsum := Submodule.add_mem _ ih (LinearMap.mem_range_self (bdry p) (Pi.single ⟨_, hmem⟩ 1))
      rw [h1] at hsum
      have hidx : N + 1 + (k + 1) = N + 1 + k + 1 := by omega
      rw [hidx]
      convert hsum using 1
      simp only
      abel
  let W := {v // v ∈ (tailV p).erase v₀}
  let π : (V → ℝ) →ₗ[ℝ] (W → ℝ) := LinearMap.funLeft ℝ ℝ (fun x : W => x.1)
  have hsurj : LinearMap.range (π ∘ₗ bdry p) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ W).span_eq, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have hx := x.2
    rw [Finset.mem_erase] at hx
    obtain ⟨u, hu⟩ := mem_tailV.1 hx.2
    obtain ⟨i, hi, _, hpi⟩ := hu (N + 1)
    obtain ⟨f, hf⟩ := hreach (i - N)
    refine ⟨f, ?_⟩
    rw [LinearMap.comp_apply, hf]
    have hidx : N + 1 + (i - N) = i + 1 := by omega
    rw [hidx, hpi]
    ext y
    simp only [π, LinearMap.funLeft_apply, Pi.sub_apply, Pi.basisFun_apply, Pi.single_apply]
    have hy := y.2
    rw [Finset.mem_erase] at hy
    have hne : y.1 ≠ v₀ := hy.1
    by_cases hyx : y = x
    · subst hyx; simp [hne]
    · have : y.1 ≠ x.1 := fun h => hyx (Subtype.ext h)
      simp [this, hne, hyx]
  have hcard : Module.finrank ℝ (W → ℝ) = (tailV p).card - 1 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_erase_of_mem hv₀]
  have hle : Module.finrank ℝ (LinearMap.range (π ∘ₗ bdry p)) ≤
      Module.finrank ℝ (LinearMap.range (bdry p)) := by
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  rw [hsurj, finrank_top, hcard] at hle
  omega

private lemma ker_bdry_finrank {V : Type*} [Fintype V] [DecidableEq V] (p : ℕ → V)
    (hβ : tailBetti p ≤ 2) : Module.finrank ℝ (LinearMap.ker (bdry p)) ≤ 2 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (bdry p)
  have h2 : Module.finrank ℝ ({e // e ∈ tailE p} → ℝ) = (tailE p).card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have h3 := bdry_range p
  rw [tailBetti_eq] at hβ
  omega

private def InA {V : Type*} [Fintype V] (p : ℕ → V) (ν : V → V → ℝ) : Prop :=
  (∀ u v, ¬ InfOften p u v → ν u v = 0) ∧ (∀ v, ∑ u : V, ν u v = ∑ u : V, ν v u) ∧
    ∑ u : V, ∑ v : V, ν u v = 1

private def restr {V : Type*} [Fintype V] (p : ℕ → V) (ν : V → V → ℝ) :
    {e // e ∈ tailE p} → ℝ :=
  fun e => ν e.1.1 e.1.2

private lemma sum_tail {V : Type*} [Fintype V] {p : ℕ → V} {ν : V → V → ℝ}
    (hν : ∀ u v, ¬ InfOften p u v → ν u v = 0) (h : V → V → ℝ) :
    ∑ u : V, ∑ v : V, ν u v * h u v =
      ∑ e : {e // e ∈ tailE p}, ν e.1.1 e.1.2 * h e.1.1 e.1.2 := by
  rw [← Fintype.sum_prod_type' (fun u v => ν u v * h u v)]
  have hc := Finset.sum_coe_sort (tailE p) (fun e => ν e.1 e.2 * h e.1 e.2)
  rw [hc]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  rw [hν e.1 e.2 (fun h' => he (mem_tailE.2 h')), zero_mul]

private lemma restr_mem_ker {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ → V}
    {ν : V → V → ℝ} (h : InA p ν) : restr p ν ∈ LinearMap.ker (bdry p) := by
  rw [LinearMap.mem_ker]
  ext v
  simp only [bdry, restr, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  rw [← sum_tail h.1 (fun a b => (if b = v then 1 else 0) - (if a = v then 1 else 0))]
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have h2 : (∑ x : V, ∑ y : V, if x = v then ν x y else 0) = ∑ y : V, ν v y := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [h2, h.2.1 v, sub_self]

private lemma ell_const {V : Type*} [Fintype V] [DecidableEq V] (p : ℕ → V)
    (hβ : tailBetti p ≤ 2) (w : V → V → ℝ) {ν₀ ν₁ g : V → V → ℝ}
    (h₀ : InA p ν₀) (h₁ : InA p ν₁) (hg : InA p g) (hne : ν₀ ≠ ν₁)
    (heq : ∑ u : V, ∑ v : V, ν₀ u v * w u v = ∑ u : V, ∑ v : V, ν₁ u v * w u v) :
    ∑ u : V, ∑ v : V, g u v * w u v = ∑ u : V, ∑ v : V, ν₀ u v * w u v := by
  let sigL : ({e // e ∈ tailE p} → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ e, f e
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.mul_sum] }
  let ellL : ({e // e ∈ tailE p} → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ e, f e * w e.1.1 e.1.2
      map_add' := fun f g => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.mul_sum, mul_assoc] }
  have hsig : ∀ ν, InA p ν → sigL (restr p ν) = 1 := by
    intro ν hν
    have := sum_tail hν.1 (fun _ _ => 1)
    simp only [mul_one] at this
    change ∑ e : {e // e ∈ tailE p}, ν e.1.1 e.1.2 = 1
    rw [← this, hν.2.2]
  have hell : ∀ ν, InA p ν → ellL (restr p ν) = ∑ u, ∑ v, ν u v * w u v := by
    intro ν hν
    change ∑ e : {e // e ∈ tailE p}, ν e.1.1 e.1.2 * w e.1.1 e.1.2 = _
    rw [sum_tail hν.1 w]
  set K := LinearMap.ker (bdry p) with hKdef
  set K₀ := K ⊓ LinearMap.ker sigL with hK₀def
  have hK : Module.finrank ℝ K ≤ 2 := ker_bdry_finrank p hβ
  have hlt : K₀ < K := by
    refine lt_of_le_of_ne inf_le_left fun hEq => ?_
    have hm : restr p ν₀ ∈ K₀ := hEq ▸ restr_mem_ker h₀
    have h2 := (Submodule.mem_inf.1 hm).2
    rw [LinearMap.mem_ker, hsig ν₀ h₀] at h2
    exact one_ne_zero h2
  have hK₀ : Module.finrank ℝ K₀ ≤ 1 := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have hmemK₀ : ∀ ν, InA p ν → restr p ν - restr p ν₀ ∈ K₀ := by
    intro ν hν
    refine Submodule.mem_inf.2 ⟨K.sub_mem (restr_mem_ker hν) (restr_mem_ker h₀), ?_⟩
    rw [LinearMap.mem_ker, map_sub, hsig ν hν, hsig ν₀ h₀, sub_self]
  obtain ⟨b, hb⟩ := finrank_le_one_iff.1 hK₀
  obtain ⟨c₁, hc₁⟩ := hb ⟨_, hmemK₀ ν₁ h₁⟩
  obtain ⟨c₂, hc₂⟩ := hb ⟨_, hmemK₀ g hg⟩
  have hc₁' : c₁ • (b : {e // e ∈ tailE p} → ℝ) = restr p ν₁ - restr p ν₀ :=
    congrArg Subtype.val hc₁
  have hc₂' : c₂ • (b : {e // e ∈ tailE p} → ℝ) = restr p g - restr p ν₀ :=
    congrArg Subtype.val hc₂
  have hrne : restr p ν₁ - restr p ν₀ ≠ 0 := by
    intro h0
    apply hne
    funext u v
    by_cases huv : InfOften p u v
    · have := congrFun h0 ⟨(u, v), mem_tailE.2 huv⟩
      simp only [restr, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
      exact this.symm
    · rw [h₀.1 u v huv, h₁.1 u v huv]
  have hc₁ne : c₁ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc₁'
    exact hrne hc₁'.symm
  have hellb : ellL b = 0 := by
    have h3 := congrArg ellL hc₁'
    rw [map_smul, map_sub, hell ν₁ h₁, hell ν₀ h₀, ← heq, sub_self, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left hc₁ne
  have h4 := congrArg ellL hc₂'
  rw [map_smul, map_sub, hell g hg, hell ν₀ h₀, hellb, smul_zero] at h4
  linarith

private lemma flow_diff_bound {V : Type*} [Fintype V] [DecidableEq V] (p : ℕ → V) (v : V)
    {n : ℕ} (hn : 1 ≤ n) :
    |(∑ u : V, empFreq p n u v) - (∑ u : V, empFreq p n v u)| ≤ 1 / (n : ℝ) := by
  let ind : V → ℝ := fun x => if x = v then 1 else 0
  have hin : (∑ u : V, empFreq p n u v) =
      (∑ i ∈ Finset.range n, ind (p (i + 1))) / (n : ℝ) := by
    unfold empFreq
    rw [← Finset.sum_div]
    congr 1
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.range n).filter (fun i => p (i + 1) = v))
      (t := (Finset.univ : Finset V))
      (g := fun i => p i) (f := fun _ => (1 : ℝ))
      (fun _ _ => Finset.mem_univ _)
    have hsum_ind : ∑ i ∈ Finset.range n, ind (p (i + 1)) =
        ∑ i ∈ (Finset.range n).filter (fun i => p (i + 1) = v), (1 : ℝ) := by
      simp [ind]
    rw [hsum_ind, ← hfib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hfilt : ((Finset.range n).filter (fun i => p (i + 1) = v)).filter (fun i => p i = u) =
        (Finset.range n).filter (fun i => p i = u ∧ p (i + 1) = v) := by
      ext i; simp only [Finset.mem_filter]; tauto
    rw [hfilt]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hout : (∑ u : V, empFreq p n v u) =
      (∑ i ∈ Finset.range n, ind (p i)) / (n : ℝ) := by
    unfold empFreq
    rw [← Finset.sum_div]
    congr 1
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.range n).filter (fun i => p i = v))
      (t := (Finset.univ : Finset V))
      (g := fun i => p (i + 1)) (f := fun _ => (1 : ℝ))
      (fun _ _ => Finset.mem_univ _)
    have hsum_ind : ∑ i ∈ Finset.range n, ind (p i) =
        ∑ i ∈ (Finset.range n).filter (fun i => p i = v), (1 : ℝ) := by
      simp [ind]
    rw [hsum_ind, ← hfib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hfilt : ((Finset.range n).filter (fun i => p i = v)).filter (fun i => p (i + 1) = u) =
        (Finset.range n).filter (fun i => p i = v ∧ p (i + 1) = u) := by
      ext i; simp only [Finset.mem_filter]; tauto
    rw [hfilt]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hin, hout, ← sub_div, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun i => ind (p i)) n, abs_div, abs_of_pos hn_pos]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
  dsimp only [ind]
  split_ifs <;> norm_num

private lemma cluster_in_A {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ → V}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ν : V → V → ℝ}
    (hν : ∀ u v, Tendsto (fun k => empFreq p (φ k) u v) atTop (nhds (ν u v))) : InA p ν := by
  have hφt := hφ.tendsto_atTop
  refine ⟨?_, ?_, ?_⟩
  · intro u v hne
    unfold InfOften at hne
    push Not at hne
    obtain ⟨N, hN⟩ := hne
    have hz : Tendsto (fun n => empFreq p n u v) atTop (nhds 0) := by
      refine squeeze_zero (fun n => empFreq_nonneg p n u v) (fun n => ?_)
        (tendsto_const_div_nat (N : ℝ))
      unfold empFreq
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hsub : (Finset.range n).filter (fun i => p i = u ∧ p (i + 1) = v) ⊆ Finset.range N := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_range]
        by_contra hlt
        exact hN i (by omega) hi.2.1 hi.2.2
      exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
    exact tendsto_nhds_unique (hν u v) (hz.comp hφt)
  · intro v
    have hdiff_lim : Tendsto
        (fun k => (∑ u : V, empFreq p (φ k) u v) - (∑ u : V, empFreq p (φ k) v u)) atTop
        (nhds ((∑ u : V, ν u v) - (∑ u : V, ν v u))) :=
      (tendsto_finsetSum _ fun u _ => hν u v).sub (tendsto_finsetSum _ fun u _ => hν v u)
    have hdiff_zero : Tendsto
        (fun n => (∑ u : V, empFreq p n u v) - (∑ u : V, empFreq p n v u)) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_div_nat 1)
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.norm_eq_abs]
      exact flow_diff_bound p v hn
    exact sub_eq_zero.1 (tendsto_nhds_unique hdiff_lim (hdiff_zero.comp hφt))
  · have hsum_lim : Tendsto (fun k => ∑ u : V, ∑ v : V, empFreq p (φ k) u v) atTop
        (nhds (∑ u : V, ∑ v : V, ν u v)) :=
      tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ => hν u v
    have hsum_one : Tendsto (fun n => ∑ u : V, ∑ v : V, empFreq p n u v) atTop (nhds 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (sum_empFreq_eq_one p hn).symm
    exact tendsto_nhds_unique hsum_lim (hsum_one.comp hφt)

/-! ### Edge counts of a cycle form a circulation (for clause 3a''') -/

private lemma c3_finRotate_val (n : ℕ) (i : Fin n) :
    ((finRotate n i : Fin n) : ℕ) = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with hi
    · subst hi
      simp
    · have h1 := i.isLt
      have h2 : i.val ≠ n := fun h => hi (Fin.ext (by simpa using h))
      rw [Nat.mod_eq_of_lt (by omega)]

private lemma c3_cycle_circ {V : Type*} [Fintype V] [DecidableEq V] (p : ℕ → V) (w : V → V → ℝ)
    (c : List V) (hc : IsCycle (InfOften p) c) :
    ∃ ν : V → V → ℝ, (∀ u v, ¬ InfOften p u v → ν u v = 0) ∧
      (∀ v, ∑ u : V, ν u v = ∑ u : V, ν v u) ∧ (∑ u : V, ∑ v : V, ν u v = 1) ∧
      ∑ u : V, ∑ v : V, ν u v * w u v = cycleMean w c := by
  obtain ⟨h, hE⟩ := hc
  have hL0 : (c.length : ℝ) ≠ 0 := by
    have : (0 : ℝ) < c.length := by exact_mod_cast h
    exact this.ne'
  let g : Fin c.length → V := fun i => GetElem.getElem c i.val i.isLt
  let s : Fin c.length → Fin c.length := fun i => ⟨(i.val + 1) % c.length, Nat.mod_lt _ h⟩
  have hs : ∀ i, s i = finRotate c.length i := fun i =>
    Fin.ext (by rw [c3_finRotate_val])
  have hE' : ∀ i, InfOften p (g i) (g (s i)) := fun i => hE i
  let S : V → V → ℝ := fun u v => ∑ i : Fin c.length, if g i = u ∧ g (s i) = v then (1 : ℝ) else 0
  have key : ∀ f : V → V → ℝ, ∑ u : V, ∑ v : V, S u v / c.length * f u v =
      (∑ i : Fin c.length, f (g i) (g (s i))) / c.length := by
    intro f
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    simp only [S, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ite_and]
  have hrow : ∀ v, ∑ u : V, S u v = ∑ i : Fin c.length, if g (s i) = v then (1 : ℝ) else 0 := by
    intro v
    simp only [S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ite_and]
  have hcol : ∀ v, ∑ u : V, S v u = ∑ i : Fin c.length, if g i = v then (1 : ℝ) else 0 := by
    intro v
    simp only [S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ite_and]
  refine ⟨fun u v => S u v / c.length, ?_, ?_, ?_, ?_⟩
  · intro u v hn
    rw [div_eq_zero_iff]
    left
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hn (hE' i)
  · intro v
    simp only [← Finset.sum_div, hrow, hcol]
    congr 1
    simp_rw [hs]
    exact Equiv.sum_comp (finRotate c.length) (fun j => if g j = v then (1 : ℝ) else 0)
  · have := key (fun _ _ => 1)
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [this]
    field_simp
  · rw [key w, cycleMean, dif_pos h]


private lemma clause3a_betti :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (E : V → V → Prop) (w : V → V → ℝ) (p : ℕ → V),
        (∀ x y, E x y → 0 < w x y) → IsWalk E p → tailBetti p ≤ 2 →
        ((∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L)) ↔
          ((∃ μ : ℝ, ∀ c : List V, IsCycle (InfOften p) c → cycleMean w c = μ) ∨
            ∀ u v, ∃ f : ℝ, Tendsto (fun n => empFreq p n u v) atTop (nhds f))) := by
  intro V _ _ E w p hw hp hβ
  constructor
  · rintro ⟨L, hL⟩
    by_cases hall : ∃ μ : ℝ, ∀ c : List V, IsCycle (InfOften p) c → cycleMean w c = μ
    · exact Or.inl hall
    right
    let K : Set (V × V → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    let F : ℕ → (V × V → ℝ) := fun n e => empFreq p n e.1 e.2
    have hFK : ∀ n, F n ∈ K := fun n e _ =>
      ⟨empFreq_nonneg p n e.1 e.2, empFreq_le_one p n e.1 e.2⟩
    have hclus : ∀ (φ : ℕ → ℕ) (ν : V × V → ℝ), StrictMono φ →
        Tendsto (F ∘ φ) atTop (nhds ν) →
        InA p (fun u v => ν (u, v)) ∧ ∑ u : V, ∑ v : V, ν (u, v) * w u v = L := by
      intro φ ν hφ hν
      have hco : ∀ u v, Tendsto (fun k => empFreq p (φ k) u v) atTop (nhds (ν (u, v))) :=
        fun u v => (tendsto_pi_nhds.1 hν) (u, v)
      refine ⟨cluster_in_A hφ hco, ?_⟩
      have hm : Tendsto (fun k => meanWeight w p (φ k)) atTop
          (nhds (∑ u : V, ∑ v : V, ν (u, v) * w u v)) := by
        simp_rw [meanWeight_eq_sum_empFreq]
        exact tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
          (hco u v).mul_const _
      exact tendsto_nhds_unique hm (hL.comp hφ.tendsto_atTop)
    have huniq : ∀ (φ ψ : ℕ → ℕ) (ν ν' : V × V → ℝ), StrictMono φ → StrictMono ψ →
        Tendsto (F ∘ φ) atTop (nhds ν) → Tendsto (F ∘ ψ) atTop (nhds ν') → ν = ν' := by
      intro φ ψ ν ν' hφ hψ hν hν'
      by_contra hne
      obtain ⟨hA, hL₀⟩ := hclus φ ν hφ hν
      obtain ⟨hA', hL₁⟩ := hclus ψ ν' hψ hν'
      have hne' : (fun u v => ν (u, v)) ≠ (fun u v => ν' (u, v)) := by
        intro h
        apply hne
        funext e
        exact congrFun (congrFun h e.1) e.2
      apply hall
      refine ⟨L, fun c hc => ?_⟩
      obtain ⟨g, hg₁, hg₂, hg₃, hg₄⟩ := c3_cycle_circ p w c hc
      have := ell_const p hβ w hA hA' ⟨hg₁, hg₂, hg₃⟩ hne' (hL₀.trans hL₁.symm)
      rw [← hg₄, this, hL₀]
    rcases hK.tendsto_subseq hFK with ⟨ν₀, _, φ₀, hφ₀, hν₀⟩
    have hFconv : Tendsto F atTop (nhds ν₀) := by
      by_contra hnc
      rw [Metric.tendsto_atTop] at hnc
      push Not at hnc
      rcases hnc with ⟨ε, hε, hbad⟩
      let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hbad 0)) fun _ prev =>
        Classical.choose (hbad (prev + 1))
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k => by
        have hge := (Classical.choose_spec (hbad (ψ k + 1))).1
        exact Nat.lt_of_succ_le hge
      have hψ_far : ∀ k, ε ≤ dist (F (ψ k)) ν₀ := by
        intro k
        cases k with
        | zero => exact (Classical.choose_spec (hbad 0)).2
        | succ k => exact (Classical.choose_spec (hbad (ψ k + 1))).2
      rcases hK.tendsto_subseq (fun k => hFK (ψ k)) with ⟨ν₁, _, σ, hσ, hν₁⟩
      have hν₁' : Tendsto (F ∘ (ψ ∘ σ)) atTop (nhds ν₁) := hν₁
      have heq := huniq (ψ ∘ σ) φ₀ ν₁ ν₀ (hψ_mono.comp hσ) hφ₀ hν₁' hν₀
      rw [heq] at hν₁'
      rw [Metric.tendsto_atTop] at hν₁'
      rcases hν₁' ε hε with ⟨K₀, hK₀⟩
      have hlt := hK₀ K₀ le_rfl
      have hfar := hψ_far (σ K₀)
      simp only [Function.comp] at hlt
      linarith
    intro u v
    exact ⟨ν₀ (u, v), (tendsto_pi_nhds.1 hFconv) (u, v)⟩
  · rintro (⟨μ, hμ⟩ | hf)
    · exact ⟨μ, clause3a_tail V E w p μ hw hp hμ⟩
    · exact (clause3a_all V E p hp).2 hf w hw

/-! ### Chunks with a successor vertex (clause 3a') -/

/-- First vertex of a chunk, or the successor if the chunk is empty. -/
private def c3First {V : Type*} : List V → V → V
  | [], n => n
  | a :: _, _ => a

/-- Total weight of a chunk followed by the successor vertex. -/
private noncomputable def c3Wt {V : Type*} (w : V → V → ℝ) : List V → V → ℝ
  | [], _ => 0
  | a :: t, n => w a (c3First t n) + c3Wt w t n

/-- Every step of the chunk, including the step to the successor, is an edge. -/
private def c3Ch {V : Type*} (E : V → V → Prop) : List V → V → Prop
  | [], _ => True
  | a :: t, n => E a (c3First t n) ∧ c3Ch E t n

/-- The step `u → v` occurs in the chunk followed by the successor. -/
private def c3Occ {V : Type*} (u v : V) : List V → V → Prop
  | [], _ => False
  | a :: t, n => (a = u ∧ c3First t n = v) ∨ c3Occ u v t n

private lemma c3First_eq_getD {V : Type*} (l : List V) (n : V) : c3First l n = l.getD 0 n := by
  cases l <;> rfl

private lemma c3Ch_iff {V : Type*} (E : V → V → Prop) (l : List V) (n : V) :
    c3Ch E l n ↔ ∀ j < l.length, E (l.getD j n) (l.getD (j + 1) n) := by
  induction l with
  | nil => simp [c3Ch]
  | cons a t ih =>
    simp only [c3Ch, ih, List.length_cons, c3First_eq_getD]
    constructor
    · rintro ⟨h0, ht⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j => simpa using ht j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
      simpa using h (j + 1) (by omega)

private lemma c3Wt_eq_sum {V : Type*} (w : V → V → ℝ) (l : List V) (n : V) :
    c3Wt w l n = ∑ j ∈ Finset.range l.length, w (l.getD j n) (l.getD (j + 1) n) := by
  induction l with
  | nil => simp [c3Wt]
  | cons a t ih =>
    rw [c3Wt, ih, List.length_cons, Finset.sum_range_succ', c3First_eq_getD]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

private lemma c3Occ_iff {V : Type*} (u v : V) (l : List V) (n : V) :
    c3Occ u v l n ↔ ∃ j < l.length, l.getD j n = u ∧ l.getD (j + 1) n = v := by
  induction l with
  | nil => simp [c3Occ]
  | cons a t ih =>
    simp only [c3Occ, ih, List.length_cons, c3First_eq_getD]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩)
      · exact ⟨0, by omega, by simpa using h1, by simpa using h2⟩
      · exact ⟨j + 1, by omega, by simpa using h1, by simpa using h2⟩
    · rintro ⟨j, hj, h1, h2⟩
      cases j with
      | zero => exact Or.inl ⟨by simpa using h1, by simpa using h2⟩
      | succ j => exact Or.inr ⟨j, by omega, by simpa using h1, by simpa using h2⟩

/-- `P` is a chunk from `s` whose successor is `t`. -/
private def c3CF {V : Type*} (E : V → V → Prop) (P : List V) (s t : V) : Prop :=
  c3Ch E P t ∧ c3First P t = s

private lemma c3First_append {V : Type*} (A B : List V) (t : V) :
    c3First (A ++ B) t = c3First A (c3First B t) := by
  cases A <;> rfl

private lemma c3Ch_append {V : Type*} (E : V → V → Prop) (A B : List V) (t : V) :
    c3Ch E (A ++ B) t ↔ c3Ch E A (c3First B t) ∧ c3Ch E B t := by
  induction A with
  | nil => simp [c3Ch]
  | cons a s ih => simp only [List.cons_append, c3Ch, c3First_append, ih, and_assoc]

private lemma c3Wt_append {V : Type*} (w : V → V → ℝ) (A B : List V) (t : V) :
    c3Wt w (A ++ B) t = c3Wt w A (c3First B t) + c3Wt w B t := by
  induction A with
  | nil => simp [c3Wt]
  | cons a s ih => simp only [List.cons_append, c3Wt, c3First_append, ih, add_assoc]

private lemma c3Occ_append_left {V : Type*} {u v : V} (A B : List V) (t : V)
    (h : c3Occ u v A (c3First B t)) : c3Occ u v (A ++ B) t := by
  induction A with
  | nil => simp [c3Occ] at h
  | cons a s ih =>
    simp only [List.cons_append, c3Occ, c3First_append] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (ih h)

private lemma c3Occ_append_right {V : Type*} {u v : V} (A B : List V) (t : V)
    (h : c3Occ u v B t) : c3Occ u v (A ++ B) t := by
  induction A with
  | nil => simpa using h
  | cons a s ih => exact Or.inr ih

private lemma c3CF_append {V : Type*} {E : V → V → Prop} {A B : List V} {s m t : V}
    (hA : c3CF E A s m) (hB : c3CF E B m t) : c3CF E (A ++ B) s t := by
  refine ⟨(c3Ch_append E A B t).2 ⟨?_, hB.1⟩, ?_⟩
  · rw [hB.2]; exact hA.1
  · rw [c3First_append, hB.2]; exact hA.2

private lemma c3CF_nil {V : Type*} (E : V → V → Prop) (s : V) : c3CF E [] s s :=
  ⟨trivial, rfl⟩

/-- A finite walk from `u` to `v` gives a chunk from `u` with successor `v`. -/
private lemma c3CF_of_walk {V : Type*} {E : V → V → Prop} {q : List V} {u v : V}
    (hq : IsFiniteWalk E q) (hh : q.head? = some u) (hl : q.getLast? = some v) :
    ∃ P : List V, c3CF E P u v := by
  rcases List.getLast?_eq_some_iff.1 hl with ⟨P, rfl⟩
  have hget : ∀ i, (P ++ [v]).getD i v = P.getD i v := by
    intro i
    rcases lt_trichotomy i P.length with h | h | h
    · rw [List.getD_append _ _ _ _ h]
    · subst h; simp
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
  refine ⟨P, (c3Ch_iff E P v).2 fun j hj => ?_, ?_⟩
  · have h1 := hq.2 j (by simp; omega)
    have e1 : (P ++ [v])[j]'(by simp; omega) = P.getD j v := by
      rw [← hget j, List.getD_eq_getElem]
    have e2 : (P ++ [v])[j + 1]'(by simp; omega) = P.getD (j + 1) v := by
      rw [← hget (j + 1), List.getD_eq_getElem]
    rw [e1, e2] at h1
    exact h1
  · rw [c3First_eq_getD, ← hget 0]
    cases P with
    | nil => simpa using hh
    | cons a t => simpa using hh

private lemma c3CF_path {V : Type*} {E : V → V → Prop} (hsc : IsStronglyConnected E) (u v : V) :
    ∃ P : List V, c3CF E P u v := by
  obtain ⟨q, hq, hh, hl⟩ := hsc u v
  exact c3CF_of_walk hq hh hl

/-- A closed chunk at `v₀` through every edge of a list of edges. -/
private lemma c3_tour {V : Type*} {E : V → V → Prop} (hsc : IsStronglyConnected E) (v₀ : V) :
    ∀ es : List (V × V), ∃ T : List V, c3CF E T v₀ v₀ ∧
      ∀ e ∈ es, E e.1 e.2 → c3Occ e.1 e.2 T v₀ := by
  intro es
  induction es with
  | nil => exact ⟨[], c3CF_nil E v₀, by simp⟩
  | cons e es ih =>
    obtain ⟨T, hT, hocc⟩ := ih
    by_cases he : E e.1 e.2
    · obtain ⟨P₁, hP₁⟩ := c3CF_path hsc v₀ e.1
      obtain ⟨P₂, hP₂⟩ := c3CF_path hsc e.2 v₀
      have hmid : c3CF E (e.1 :: P₂) e.1 v₀ := ⟨⟨by rw [hP₂.2]; exact he, hP₂.1⟩, rfl⟩
      have hpiece : c3CF E (P₁ ++ e.1 :: P₂) v₀ v₀ := c3CF_append hP₁ hmid
      refine ⟨T ++ (P₁ ++ e.1 :: P₂), c3CF_append hT hpiece, ?_⟩
      intro f hf hEf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact c3Occ_append_right _ _ _ (c3Occ_append_right _ _ _ (Or.inl ⟨rfl, hP₂.2⟩))
      · apply c3Occ_append_left
        rw [hpiece.2]
        exact hocc f hf hEf
    · refine ⟨T, hT, ?_⟩
      intro f hf hEf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact absurd hEf he
      · exact hocc f hf hEf

/-- A cycle as a closed chunk at its first vertex, and its weight. -/
private lemma c3_cycle {V : Type*} {E : V → V → Prop} (w : V → V → ℝ) {cy : List V}
    (hc : IsCycle E cy) {z : V} (hz : cy.head? = some z) :
    c3CF E cy z z ∧ c3Wt w cy z = (cy.length : ℝ) * cycleMean w cy := by
  obtain ⟨h, hE⟩ := hc
  have hz0 : cy[0]'h = z := by
    cases cy with
    | nil => simp at h
    | cons a t => simpa using hz
  have hnext : ∀ i : Fin cy.length,
      cy.getD (i.1 + 1) z = cy[(i.1 + 1) % cy.length]'(Nat.mod_lt _ h) := by
    intro i
    by_cases hlt : i.1 + 1 < cy.length
    · rw [List.getD_eq_getElem _ _ hlt]
      congr 1; exact (Nat.mod_eq_of_lt hlt).symm
    · have heq : i.1 + 1 = cy.length := by omega
      rw [List.getD_eq_default _ _ (by omega), ← hz0]
      congr 1; rw [heq, Nat.mod_self]
  refine ⟨⟨(c3Ch_iff E cy _).2 fun j hj => ?_, ?_⟩, ?_⟩
  · have := hE ⟨j, hj⟩
    rw [List.getD_eq_getElem _ _ hj, hnext ⟨j, hj⟩]
    exact this
  · rw [c3First_eq_getD, List.getD_eq_getElem _ _ h, hz0]
  · rw [c3Wt_eq_sum, cycleMean, dif_pos h]
    have hne : (cy.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hne, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ i.2, hnext i]

private lemma c3_rep {V : Type*} {E : V → V → Prop} (w : V → V → ℝ) {c : List V} {z : V}
    (hc : c3CF E c z z) (k : ℕ) :
    c3CF E (List.replicate k c).flatten z z ∧
      c3Wt w (List.replicate k c).flatten z = (k : ℝ) * c3Wt w c z ∧
      ((List.replicate k c).flatten).length = k * c.length := by
  induction k with
  | zero => exact ⟨c3CF_nil E z, by simp [c3Wt], by simp⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [List.replicate_succ, List.flatten_cons]
    refine ⟨c3CF_append hc h1, ?_, ?_⟩
    · rw [c3Wt_append, h1.2, h2]; push_cast; ring
    · rw [List.length_append, h3]; ring

/-! ### The walk of blocks -/

private lemma c3_divmod {L : ℕ} (hL : 0 < L) (k j : ℕ) (hj : j < L) :
    (k * L + j) / L = k ∧ (k * L + j) % L = j := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

private lemma c3_periodic_iter {V : Type*} {p : ℕ → V} {N T : ℕ}
    (h : ∀ i ≥ N, p (i + T) = p i) : ∀ m, ∀ i ≥ N, p (i + m * T) = p i := by
  intro m
  induction m with
  | zero => intro i _; simp
  | succ m ih =>
    intro i hi
    have : i + (m + 1) * T = (i + m * T) + T := by ring
    rw [this, h _ (by omega), ih i hi]

private lemma c3_sum_bound {f : ℕ → ℝ} {C : ℝ} (hf : ∀ i, |f i| ≤ C) (a r : ℕ) :
    |∑ i ∈ Finset.range r, f (a + i)| ≤ r * C := by
  calc |∑ i ∈ Finset.range r, f (a + i)| ≤ ∑ i ∈ Finset.range r, |f (a + i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range r, C := Finset.sum_le_sum fun i _ => hf _
    _ = r * C := by simp

/-- Universality from two closed chunks of one length at `v₀` that both pass every edge and
have different weights. -/
private lemma c3_of_blocks {V : Type*} [Fintype V] (E : V → V → Prop) (w : V → V → ℝ)
    (v₀ : V) (l : Bool → List V) (L : ℕ) (hL : 0 < L) (hlen : ∀ b, (l b).length = L)
    (hcf : ∀ b, c3CF E (l b) v₀ v₀) (hocc : ∀ b u v, E u v → c3Occ u v (l b) v₀)
    (hW : c3Wt w (l true) v₀ ≠ c3Wt w (l false) v₀) :
    ∃ (L : ℕ) (B : Bool → ℕ → V), 0 < L ∧
      (∀ b, B b 0 = B false 0) ∧
      (∀ b j, j + 1 < L → E (B b j) (B b (j + 1))) ∧
      (∀ b, E (B b (L - 1)) (B false 0)) ∧
      ∀ x : ℕ → Bool,
        IsWalk E (fun i => B (x (i / L)) (i % L)) ∧
        (∀ u v, E u v → InfOften (fun i => B (x (i / L)) (i % L)) u v) ∧
        (IsAperiodic (fun i => B (x (i / L)) (i % L)) ↔ IsAperiodic x) ∧
        ((∃ M : ℝ, Tendsto (meanWeight w (fun i => B (x (i / L)) (i % L))) atTop (nhds M)) ↔
          ∃ d : ℝ, Tendsto (onesDensity x) atTop (nhds d)) := by
  set B : Bool → ℕ → V := fun b j => (l b).getD j v₀ with hBdef
  have hB0 : ∀ b, B b 0 = v₀ := fun b => by
    simp only [hBdef]; rw [← c3First_eq_getD]; exact (hcf b).2
  have hBL : ∀ b, B b L = v₀ := fun b => by
    simp only [hBdef]; rw [List.getD_eq_default _ _ (by rw [hlen b])]
  have hEdge : ∀ b j, j < L → E (B b j) (B b (j + 1)) := fun b j hj =>
    (c3Ch_iff E (l b) v₀).1 (hcf b).1 j (by rw [hlen b]; exact hj)
  refine ⟨L, B, hL, fun b => by rw [hB0, hB0], fun b j hj => hEdge b j (by omega),
    fun b => ?_, ?_⟩
  · have := hEdge b (L - 1) (by omega)
    rwa [Nat.sub_add_cancel hL, hBL, ← hB0 false] at this
  intro x
  set p : ℕ → V := fun i => B (x (i / L)) (i % L) with hpdef
  have hp : ∀ k j, j < L → p (k * L + j) = B (x k) j := by
    intro k j hj
    simp only [hpdef]
    rw [(c3_divmod hL k j hj).1, (c3_divmod hL k j hj).2]
  have hp1 : ∀ k j, j < L → p (k * L + j + 1) = B (x k) (j + 1) := by
    intro k j hj
    by_cases hlt : j + 1 < L
    · rw [add_assoc, hp k (j + 1) hlt]
    · have heq : j + 1 = L := by omega
      have : k * L + j + 1 = (k + 1) * L + 0 := by rw [add_assoc, heq]; ring
      rw [this, hp (k + 1) 0 hL, hB0, heq, hBL]
  have hsplit : ∀ i, i = (i / L) * L + i % L := fun i => by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod i L).symm
  have hmodlt : ∀ i, i % L < L := fun i => Nat.mod_lt _ hL
  -- the walk
  have hwalk : IsWalk E p := by
    intro i
    rw [hsplit i, hp _ _ (hmodlt i), hp1 _ _ (hmodlt i)]
    exact hEdge _ _ (hmodlt i)
  -- the two blocks differ somewhere
  have hdiff : ∃ j < L, B true j ≠ B false j := by
    by_contra hcon
    push Not at hcon
    apply hW
    rw [c3Wt_eq_sum, c3Wt_eq_sum, hlen, hlen]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have h1 := hcon j hj'
    have h2 : B true (j + 1) = B false (j + 1) := by
      by_cases hlt : j + 1 < L
      · exact hcon _ hlt
      · have : j + 1 = L := by omega
        rw [this, hBL, hBL]
    simp only [hBdef] at h1 h2
    rw [h1, h2]
  obtain ⟨j₀, hj₀, hne₀⟩ := hdiff
  have hinj : ∀ a b : Bool, a ≠ b → B a j₀ ≠ B b j₀ := by
    intro a b hab
    cases a <;> cases b
    · exact absurd rfl hab
    · exact fun h => hne₀ h.symm
    · exact hne₀
    · exact absurd rfl hab
  refine ⟨hwalk, ?_, ?_, ?_⟩
  -- every edge infinitely often
  · intro u v huv N
    obtain ⟨j, hj, h1, h2⟩ := (c3Occ_iff u v (l (x N)) v₀).1 (hocc (x N) u v huv)
    rw [hlen] at hj
    refine ⟨N * L + j, ?_, ?_, ?_⟩
    · nlinarith
    · rw [hp _ _ hj]; exact h1
    · rw [hp1 _ _ hj]; exact h2
  -- aperiodicity
  · constructor
    · intro hpa N T hT
      obtain ⟨i, hi, hne⟩ := hpa (N * L) (T * L) (Nat.mul_pos hT hL)
      refine ⟨i / L, ?_, ?_⟩
      · exact (Nat.le_div_iff_mul_le hL).2 hi
      · intro heq
        apply hne
        have e1 : i + T * L = (i / L + T) * L + i % L := by
          conv_lhs => rw [hsplit i]
          ring
        rw [e1, hp _ _ (hmodlt i), heq]
    · intro hxa N T hT
      by_contra hcon
      push Not at hcon
      have hper := c3_periodic_iter hcon L
      obtain ⟨k, hk, hxk⟩ := hxa N T hT
      apply hinj _ _ hxk
      have hkN : k * L + j₀ ≥ N := by nlinarith
      have := hper (k * L + j₀) hkN
      have e1 : k * L + j₀ + L * T = (k + T) * L + j₀ := by ring
      rw [e1, hp _ _ hj₀, hp _ _ hj₀] at this
      exact this
  -- mean weight and density
  · set W : Bool → ℝ := fun b => c3Wt w (l b) v₀ with hWdef
    set ones : ℕ → ℝ := fun k => (((Finset.range k).filter fun m => x m = true).card : ℝ)
      with hones
    have hblock : ∀ k, ∑ j ∈ Finset.range L, w (p (k * L + j)) (p (k * L + j + 1)) = W (x k) := by
      intro k
      simp only [hWdef]
      rw [c3Wt_eq_sum, hlen]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [hp _ _ hj', hp1 _ _ hj']
    have hS : ∀ k, weightSum w p (k * L) = k * W false + (W true - W false) * ones k := by
      intro k
      induction k with
      | zero => simp [weightSum, hones]
      | succ k ih =>
        have : (k + 1) * L = k * L + L := by ring
        rw [weightSum, this, Finset.sum_range_add]
        rw [weightSum] at ih
        rw [ih, hblock k, hones]
        simp only [Finset.range_add_one, Finset.filter_insert]
        by_cases hx : x k = true
        · rw [if_pos hx, Finset.card_insert_of_notMem (by simp), hx]
          push_cast; ring
        · rw [if_neg hx]
          have : x k = false := by simpa using hx
          rw [this]; push_cast; ring
    -- bound on weights
    set C : ℝ := ∑ u : V, ∑ v : V, |w u v| with hC
    have hwC : ∀ u v, |w u v| ≤ C := by
      intro u v
      calc |w u v| ≤ ∑ v' : V, |w u v'| :=
            Finset.single_le_sum (f := fun v' => |w u v'|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ v)
        _ ≤ C := Finset.single_le_sum (f := fun u' => ∑ v' : V, |w u' v'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hwC v₀ v₀)
    have hD : W true - W false ≠ 0 := sub_ne_zero.2 hW
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    -- mean at multiples of L
    have hmeanK : ∀ k, 0 < k → meanWeight w p (k * L) =
        (W false + (W true - W false) * onesDensity x k) / L := by
      intro k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [meanWeight, hS, onesDensity]
      simp only [hones]
      push_cast
      field_simp
    -- error between n and the last multiple of L
    have herr : ∀ n, L ≤ n →
        |meanWeight w p n - meanWeight w p ((n / L) * L)| ≤ 2 * L * C / n := by
      intro n hn
      set q := n / L with hq
      set r := n % L with hr
      have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hL).2 (by simpa using hn)
      have hnq : n = q * L + r := hsplit n
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hqL0 : (0 : ℝ) < (q * L : ℕ) := by exact_mod_cast Nat.mul_pos (by omega) hL
      have hrL : (r : ℝ) ≤ L := by exact_mod_cast (hmodlt n).le
      set e := ∑ i ∈ Finset.range r, w (p (q * L + i)) (p (q * L + i + 1)) with he
      have hSn : weightSum w p n = weightSum w p (q * L) + e := by
        rw [weightSum, weightSum, he, hnq, Finset.sum_range_add]
      have he_le : |e| ≤ r * C := c3_sum_bound (f := fun i => w (p i) (p (i + 1)))
        (fun i => hwC _ _) (q * L) r
      have hSq : |weightSum w p (q * L)| ≤ (q * L : ℕ) * C := by
        have := c3_sum_bound (f := fun i => w (p i) (p (i + 1))) (fun i => hwC _ _) 0 (q * L)
        simpa [weightSum] using this
      have hnR : (n : ℝ) = (q * L : ℕ) + r := by rw [hnq]; push_cast; ring
      rw [meanWeight, meanWeight, hSn]
      have key : (weightSum w p (q * L) + e) / n - weightSum w p (q * L) / (q * L : ℕ) =
          e / n - weightSum w p (q * L) * r / ((q * L : ℕ) * n) := by
        field_simp
        rw [hnR]; ring
      rw [key]
      calc |e / n - weightSum w p (q * L) * r / ((q * L : ℕ) * n)|
          ≤ |e / n| + |weightSum w p (q * L) * r / ((q * L : ℕ) * n)| := abs_sub _ _
        _ = |e| / n + |weightSum w p (q * L)| * r / ((q * L : ℕ) * n) := by
            simp only [abs_div, abs_mul, Nat.abs_cast]
        _ ≤ r * C / n + ((q * L : ℕ) * C) * r / ((q * L : ℕ) * n) := by
            gcongr
        _ = 2 * r * C / n := by field_simp; ring
        _ ≤ 2 * L * C / n := by gcongr
    have hdivT : Tendsto (fun n => n / L) atTop atTop := Nat.tendsto_div_const_atTop hL.ne'
    have hmulT : Tendsto (fun k => k * L) atTop atTop :=
      Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by nlinarith⟩
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨(L * M - W false) / (W true - W false), ?_⟩
      have h1 : Tendsto (fun k => meanWeight w p (k * L)) atTop (nhds M) := hM.comp hmulT
      have h2 : Tendsto (fun k => (L * meanWeight w p (k * L) - W false) / (W true - W false))
          atTop (nhds ((L * M - W false) / (W true - W false))) :=
        ((h1.const_mul (L : ℝ)).sub_const _).div_const _
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      rw [hmeanK k hk]
      field_simp
      ring
    · rintro ⟨d, hd⟩
      refine ⟨(W false + (W true - W false) * d) / L, ?_⟩
      have h1 : Tendsto (fun k => meanWeight w p (k * L)) atTop
          (nhds ((W false + (W true - W false) * d) / L)) := by
        have h2 : Tendsto (fun k => (W false + (W true - W false) * onesDensity x k) / L)
            atTop (nhds ((W false + (W true - W false) * d) / L)) :=
          ((hd.const_mul _).const_add _).div_const _
        refine h2.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        rw [hmeanK k hk]
      have h3 : Tendsto (fun n => meanWeight w p ((n / L) * L)) atTop
          (nhds ((W false + (W true - W false) * d) / L)) := h1.comp hdivT
      have h4 : Tendsto (fun n : ℕ => 2 * L * C / (n : ℝ)) atTop (nhds 0) := by
        have := tendsto_const_div_atTop_nhds_zero_nat (2 * L * C)
        exact this
      have h5 : Tendsto (fun n => meanWeight w p n - meanWeight w p ((n / L) * L)) atTop
          (nhds 0) := by
        refine squeeze_zero_norm' ?_ h4
        filter_upwards [Filter.eventually_ge_atTop L] with n hn
        rw [Real.norm_eq_abs]
        exact herr n hn
      have := h3.add h5
      simpa using this

lemma clause3a1 :
    ∀ (V : Type*) [Fintype V] (E : V → V → Prop) (w : V → V → ℝ),
        IsStronglyConnected E → (∀ x y, E x y → 0 < w x y) →
        ∀ c₁ c₂ : List V, IsCycle E c₁ → IsCycle E c₂ → cycleMean w c₁ ≠ cycleMean w c₂ →
        ∃ (L : ℕ) (B : Bool → ℕ → V), 0 < L ∧
          (∀ b, B b 0 = B false 0) ∧
          (∀ b j, j + 1 < L → E (B b j) (B b (j + 1))) ∧
          (∀ b, E (B b (L - 1)) (B false 0)) ∧
          ∀ x : ℕ → Bool,
            IsWalk E (fun i => B (x (i / L)) (i % L)) ∧
            (∀ u v, E u v → InfOften (fun i => B (x (i / L)) (i % L)) u v) ∧
            (IsAperiodic (fun i => B (x (i / L)) (i % L)) ↔ IsAperiodic x) ∧
            ((∃ M : ℝ, Tendsto (meanWeight w (fun i => B (x (i / L)) (i % L))) atTop (nhds M)) ↔
              ∃ d : ℝ, Tendsto (onesDensity x) atTop (nhds d)) := by
  intro V _ E w hsc _ c₁ c₂ hc₁ hc₂ hmu
  classical
  have h₁ : 0 < c₁.length := hc₁.1
  have h₂ : 0 < c₂.length := hc₂.1
  obtain ⟨v₀, hv₀⟩ : ∃ v, c₁.head? = some v := by
    cases c₁ with
    | nil => simp at h₁
    | cons a t => exact ⟨a, rfl⟩
  obtain ⟨z, hz⟩ : ∃ v, c₂.head? = some v := by
    cases c₂ with
    | nil => simp at h₂
    | cons a t => exact ⟨a, rfl⟩
  obtain ⟨hcf₁, hw₁⟩ := c3_cycle w hc₁ hv₀
  obtain ⟨hcf₂, hw₂⟩ := c3_cycle w hc₂ hz
  obtain ⟨T, hT, hTocc⟩ := c3_tour hsc v₀ (Finset.univ : Finset (V × V)).toList
  obtain ⟨R, hR⟩ := c3CF_path hsc v₀ z
  obtain ⟨S, hS⟩ := c3CF_path hsc z v₀
  set a := c₁.length with ha
  set b := c₂.length with hb
  -- block with k₁ copies of c₁ and k₂ copies of c₂
  let blk : ℕ → ℕ → List V := fun k₁ k₂ =>
    T ++ ((List.replicate k₁ c₁).flatten ++ (R ++ ((List.replicate k₂ c₂).flatten ++ S)))
  have hblk : ∀ k₁ k₂, c3CF E (blk k₁ k₂) v₀ v₀ ∧
      c3Wt w (blk k₁ k₂) v₀ = c3Wt w T v₀ + k₁ * (a * cycleMean w c₁) + c3Wt w R z +
        k₂ * (b * cycleMean w c₂) + c3Wt w S v₀ ∧
      (blk k₁ k₂).length = T.length + k₁ * a + R.length + k₂ * b + S.length ∧
      ∀ u v, E u v → c3Occ u v (blk k₁ k₂) v₀ := by
    intro k₁ k₂
    obtain ⟨r1, rw1, rl1⟩ := c3_rep w hcf₁ k₁
    obtain ⟨r2, rw2, rl2⟩ := c3_rep w hcf₂ k₂
    have h4 : c3CF E ((List.replicate k₂ c₂).flatten ++ S) z v₀ := c3CF_append r2 hS
    have h3 : c3CF E (R ++ ((List.replicate k₂ c₂).flatten ++ S)) v₀ v₀ := c3CF_append hR h4
    have h2 : c3CF E ((List.replicate k₁ c₁).flatten ++
        (R ++ ((List.replicate k₂ c₂).flatten ++ S))) v₀ v₀ := c3CF_append r1 h3
    refine ⟨c3CF_append hT h2, ?_, ?_, ?_⟩
    · simp only [blk]
      rw [c3Wt_append, h2.2, c3Wt_append, h3.2, rw1, hw₁, c3Wt_append, h4.2, c3Wt_append,
        hS.2, rw2, hw₂]
      ring
    · simp only [blk, List.length_append, rl1, rl2]; ring
    · intro u v huv
      apply c3Occ_append_left
      rw [h2.2]
      exact hTocc (u, v) (by simp) huv
  let l : Bool → List V := fun t => if t then blk 0 a else blk b 0
  have hl : ∀ t, c3CF E (l t) v₀ v₀ ∧ (l t).length = T.length + a * b + R.length + S.length ∧
      ∀ u v, E u v → c3Occ u v (l t) v₀ := by
    intro t
    cases t
    · obtain ⟨h1, _, h3, h4⟩ := hblk b 0
      exact ⟨h1, by show (blk b 0).length = _; rw [h3]; ring, h4⟩
    · obtain ⟨h1, _, h3, h4⟩ := hblk 0 a
      exact ⟨h1, by show (blk 0 a).length = _; rw [h3]; ring, h4⟩
  have ha0 : 0 < a := h₁
  have hb0 : 0 < b := h₂
  refine c3_of_blocks E w v₀ l (T.length + a * b + R.length + S.length) (by positivity)
    (fun t => (hl t).2.1) (fun t => (hl t).1) (fun t => (hl t).2.2) ?_
  simp only [l, if_true, Bool.false_eq_true, if_false]
  rw [(hblk 0 a).2.1, (hblk b 0).2.1]
  intro heq
  apply hmu
  have hab : (0 : ℝ) < a * b := by positivity
  push_cast at heq
  have : (a : ℝ) * b * (cycleMean w c₂ - cycleMean w c₁) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hab.ne'
  · linarith

end OMA.P_mo_418348_c2

theorem OMA.solution : type_of% @OMA.S_mo_418348_c2.main :=
  ⟨OMA.P_mo_418348_c2.clause1,
   OMA.P_mo_418348_c2.clause2,
   ⟨OMA.P_mo_418348_c2.clause3a_tail, OMA.P_mo_418348_c2.clause3a1,
    OMA.P_mo_418348_c2.clause3a_all, OMA.P_mo_418348_c2.clause3a_betti,
    OMA.P_mo_418348_c2.clause3b, OMA.P_mo_418348_c2.clause3c⟩,
   ⟨OMA.P_mo_418348_c2.clause4a, OMA.P_mo_418348_c2.clause4b, OMA.P_mo_418348_c2.clause4c⟩⟩
