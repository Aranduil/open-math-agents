import OMAReductions.R_oeis_a003075_R1_H2_R1

/-!
# Zero-One Principle, mandatory adjacent comparators, and wire-deletion reduction for `OMA.R_oeis_a003075_R1_H2_R1.H1`

Strengthens `OMA.R_oeis_a003075_R1_H2_R1.H1` (`45 ≤ minSize 13`):
1. **Elimination of `sInf` (`minSize`) and reduction to the Zero-One Principle**:
   Constructs an explicit insertion sorting network `insertNet 13` proving `∃ L, IsSortingNetwork L`,
   and proves `sorting_of_zero_one` so `45 ≤ minSize 13` reduces strictly to 0/1-input
   sorting networks `L : List (Fin 13 × Fin 13)`.
2. **Mandatory adjacent comparators & wire-deletion projections**:
   Proves unconditionally that every adjacent pair `(i.castSucc, i.succ)` (`i : Fin 12`) appears in `L`
   (giving `1 ≤ deg₀(L)` and `1 ≤ deg_12(L)`), and proves that deleting wire `0` (resp. wire `12`)
   yields a 0/1-sorting network on `Fin 12` of length `L.length - deg₀(L)` (resp. `L.length - deg_12(L)`).
3. **Clean separation of the `12`-wire lower bound (`H1`) and the `6`-comparator incremental step (`H2`)**:
   * `H1`: `39 ≤ L'.length` for 0/1-sorting networks `L'` on `12` wires.
   * `H2`: `45 ≤ L.length` for 0/1-sorting networks `L` on `13` wires satisfying mandatory adjacent
     comparators and `1 ≤ deg₀(L) < 6`, `1 ≤ deg_12(L) < 6` (since `deg ≥ 6` reduces to `H1`).
-/

namespace OMA.R_oeis_a003075_R1_H2_R1_H1_R1

open OMA.S_oeis_a003075

-- 1. Zero-One Principle

private def threshold (t a : ℕ) : ℕ := if t < a then 1 else 0

private lemma threshold_monotone (t : ℕ) : Monotone (threshold t) := by
  intro a b hab
  by_cases ha : t < a
  · simp [threshold, ha, ha.trans_le hab]
  · simp [threshold, ha]

private lemma run_threshold {n : ℕ} (L : List (Fin n × Fin n)) (t : ℕ) (v : Fin n → ℕ) :
    run L (threshold t ∘ v) = threshold t ∘ run L v := by
  induction L generalizing v with
  | nil => rfl
  | cons c L ih =>
    have commute : comparator c (threshold t ∘ v) = threshold t ∘ comparator c v := by
      funext k
      simp only [comparator, Function.comp_apply]
      split_ifs
      · exact ((threshold_monotone t).map_min).symm
      · exact ((threshold_monotone t).map_max).symm
      · rfl
    change run L (comparator c (threshold t ∘ v)) = threshold t ∘ run L (comparator c v)
    rw [commute, ih]

private lemma sorting_of_zero_one {n : ℕ} (L : List (Fin n × Fin n))
    (hordered : ∀ c ∈ L, c.1 < c.2)
    (hbool : ∀ v : Fin n → ℕ, (∀ i, v i ≤ 1) → Monotone (run L v)) :
    IsSortingNetwork L := by
  refine ⟨hordered, fun v i j hij => ?_⟩
  by_contra! h
  let t := run L v j
  have hle1 : ∀ k, (threshold t ∘ v) k ≤ 1 := by
    intro k
    dsimp [threshold]
    split_ifs <;> omega
  have hb := hbool (threshold t ∘ v) hle1 hij
  rw [run_threshold] at hb
  change threshold t (run L v i) ≤ threshold t t at hb
  have ht : t < run L v i := h
  simp [threshold, ht] at hb

-- 2. Explicit insertion sorting network proving nonemptiness of sorting networks

private def insertUp (n m : ℕ) (hm : m < n) : ℕ → List (Fin n × Fin n)
  | 0 => []
  | j + 1 =>
      if hj : j < m then insertUp n m hm j ++ [(⟨j, by omega⟩, ⟨m, hm⟩)]
      else insertUp n m hm j

private lemma insertUp_ordered {n m : ℕ} (hm : m < n) :
    ∀ j : ℕ, ∀ c ∈ insertUp n m hm j, c.1 < c.2 := by
  intro j
  induction j with
  | zero => simp [insertUp]
  | succ j ih =>
    intro c hc
    dsimp only [insertUp] at hc
    split_ifs at hc with hj
    · rw [List.mem_append] at hc
      rcases hc with h1 | h2
      · exact ih c h1
      · simp only [List.mem_singleton] at h2
        rw [h2]
        exact Fin.mk_lt_mk.mpr hj
    · exact ih c hc

private lemma run_append {n : ℕ} (L1 L2 : List (Fin n × Fin n)) (v : Fin n → ℕ) :
    run (L1 ++ L2) v = run L2 (run L1 v) := by
  simp [run, List.foldl_append]

private lemma insertUp_spec {n m : ℕ} (hm : m < n) (v0 : Fin n → ℕ)
    (hsorted : ∀ a b : Fin n, a < b → b.1 < m → v0 a ≤ v0 b) :
    ∀ j : ℕ, j ≤ m →
      let w := run (insertUp n m hm j) v0
      (∀ a b : Fin n, a < b → b.1 < j → w a ≤ w b) ∧
      (∀ a : Fin n, a.1 < j → w a ≤ w ⟨m, hm⟩) ∧
      (∀ a : Fin n, j ≤ a.1 → a.1 < m → w a = v0 a ∧ ∀ b : Fin n, b.1 < j → w b ≤ w a) ∧
      (∀ a : Fin n, m < a.1 → w a = v0 a) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun a b _ hb => by omega, fun a ha => by omega, ?_, fun a _ => rfl⟩
    intro a _ _
    exact ⟨rfl, fun b hb => by omega⟩
  | succ j ih =>
    intro hj
    have hj_lt : j < m := by omega
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (by omega)
    dsimp only [insertUp]
    rw [dif_pos hj_lt, run_append]
    set w := run (insertUp n m hm j) v0
    set c : Fin n × Fin n := (⟨j, by omega⟩, ⟨m, hm⟩)
    have hrun : run [c] w = comparator c w := rfl
    rw [hrun]
    have hne_jm : c.1 ≠ c.2 := Fin.ne_of_lt (Fin.mk_lt_mk.mpr hj_lt)
    have hwc1 : comparator c w c.1 = min (w c.1) (w c.2) := by
      simp [comparator]
    have hwc2 : comparator c w c.2 = max (w c.1) (w c.2) := by
      simp [comparator, hne_jm.symm]
    have hw_other : ∀ x : Fin n, x ≠ c.1 → x ≠ c.2 → comparator c w x = w x := by
      intro x hx1 hx2
      simp [comparator, hx1, hx2]
    have hj_mem := ih3 ⟨j, by omega⟩ (le_rfl) hj_lt
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b hab hbj1
      have halt : a.1 < b.1 := Fin.lt_def.mp hab
      have hne_am : a ≠ c.2 := fun h => by rw [h] at halt; simp [c] at halt; omega
      have hne_bm : b ≠ c.2 := fun h => by
        have hb1 : b.1 < j + 1 := hbj1
        rw [h] at hb1; simp [c] at hb1; omega
      by_cases hbj : b.1 = j
      · have hbe : b = c.1 := Fin.ext hbj
        have ha_lt_j : a.1 < j := by omega
        have hne_aj : a ≠ c.1 := fun h => by rw [h] at ha_lt_j; simp [c] at ha_lt_j
        rw [hbe, hwc1, hw_other a hne_aj hne_am]
        exact le_min (hj_mem.2 a ha_lt_j) (ih2 a ha_lt_j)
      · have hbj_lt : b.1 < j := by omega
        have ha_lt_j : a.1 < j := lt_trans halt hbj_lt
        have hne_aj : a ≠ c.1 := fun h => by rw [h] at ha_lt_j; simp [c] at ha_lt_j
        have hne_bj : b ≠ c.1 := fun h => by rw [h] at hbj_lt; simp [c] at hbj_lt
        rw [hw_other a hne_aj hne_am, hw_other b hne_bj hne_bm]
        exact ih1 a b hab hbj_lt
    · intro a ha
      have hne_am : a ≠ c.2 := fun h => by rw [h] at ha; simp [c] at ha; omega
      by_cases haj : a.1 = j
      · have hae : a = c.1 := Fin.ext haj
        rw [hae, hwc1, hwc2]
        exact min_le_max
      · have ha_lt_j : a.1 < j := by omega
        have hne_aj : a ≠ c.1 := fun h => by rw [h] at ha_lt_j; simp [c] at ha_lt_j
        rw [hw_other a hne_aj hne_am, hwc2]
        exact le_trans (ih2 a ha_lt_j) (le_max_right _ _)
    · intro a ha_ge ha_lt
      have ha_ne_j : a ≠ c.1 := fun h => by rw [h] at ha_ge; simp [c] at ha_ge
      have ha_ne_m : a ≠ c.2 := fun h => by rw [h] at ha_lt; simp [c] at ha_lt
      have hwa := ih3 a (by omega) ha_lt
      rw [hw_other a ha_ne_j ha_ne_m]
      refine ⟨hwa.1, fun b hb => ?_⟩
      have hne_bm : b ≠ c.2 := fun h => by rw [h] at hb; simp [c] at hb; omega
      by_cases hbj : b.1 = j
      · have hbe : b = c.1 := Fin.ext hbj
        have hc1_val : w c.1 = v0 c.1 := hj_mem.1
        rw [hbe, hwc1, hwa.1, hc1_val]
        refine le_trans (min_le_left _ _) ?_
        exact hsorted c.1 a (Fin.mk_lt_mk.mpr (by omega)) ha_lt
      · have hb_lt_j : b.1 < j := by omega
        have hne_bj : b ≠ c.1 := fun h => by rw [h] at hb_lt_j; simp [c] at hb_lt_j
        rw [hw_other b hne_bj hne_bm]
        exact hwa.2 b hb_lt_j
    · intro a ha
      have ha_ne_j : a ≠ c.1 := fun h => by
        have ha1 : m < a.1 := ha
        rw [h] at ha1; simp [c] at ha1; omega
      have ha_ne_m : a ≠ c.2 := fun h => by rw [h] at ha; simp [c] at ha
      rw [hw_other a ha_ne_j ha_ne_m]
      exact ih4 a ha

private def insertNet (n : ℕ) : ∀ m : ℕ, m ≤ n → List (Fin n × Fin n)
  | 0, _ => []
  | m + 1, hm => insertNet n m (by omega) ++ insertUp n m (by omega) m

private lemma insertNet_ordered (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n), ∀ c ∈ insertNet n m hm, c.1 < c.2 := by
  intro m
  induction m with
  | zero => intro _ c hc; simp [insertNet] at hc
  | succ m ih =>
    intro hm c hc
    dsimp only [insertNet] at hc
    rw [List.mem_append] at hc
    rcases hc with h1 | h2
    · exact ih (by omega) c h1
    · exact insertUp_ordered (by omega) m c h2

private lemma insertNet_sorted (n : ℕ) (v : Fin n → ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n), ∀ a b : Fin n, a < b → b.1 < m →
      run (insertNet n m hm) v a ≤ run (insertNet n m hm) v b := by
  intro m
  induction m with
  | zero => intro _ a b _ hb; omega
  | succ m ih =>
    intro hm a b hab hb
    dsimp only [insertNet]
    rw [run_append]
    have hprev : ∀ x y : Fin n, x < y → y.1 < m →
        run (insertNet n m (by omega)) v x ≤ run (insertNet n m (by omega)) v y := ih (by omega)
    have hsp := insertUp_spec (by omega : m < n) (run (insertNet n m (by omega)) v) hprev m le_rfl
    by_cases hbm : b.1 = m
    · have ha_lt : a.1 < m := by have := Fin.lt_def.mp hab; omega
      have hbe : b = ⟨m, by omega⟩ := Fin.ext hbm
      rw [hbe]
      exact hsp.2.1 a ha_lt
    · exact hsp.1 a b hab (by omega)

private lemma exists_sortingNetwork (n : ℕ) :
    ∃ L : List (Fin n × Fin n), IsSortingNetwork L := by
  refine ⟨insertNet n n le_rfl, insertNet_ordered n n le_rfl, fun v a b hab => ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact insertNet_sorted n v n le_rfl a b hlt b.isLt

-- 3. Mandatory adjacent comparators

private lemma comparator_adj_invariant {n : ℕ} (i : ℕ) (hi : i + 1 < n)
    (c : Fin n × Fin n) (hc_ord : c.1 < c.2)
    (hc_ne : c ≠ (⟨i, by omega⟩, ⟨i + 1, hi⟩))
    (w : Fin n → ℕ)
    (h0 : ∀ k : Fin n, k.1 < i → w k = 0)
    (h1 : w ⟨i, by omega⟩ = 1)
    (h2 : w ⟨i + 1, hi⟩ = 0)
    (h3 : ∀ k : Fin n, i + 1 < k.1 → w k = 2) :
    (∀ k : Fin n, k.1 < i → comparator c w k = 0) ∧
    comparator c w ⟨i, by omega⟩ = 1 ∧
    comparator c w ⟨i + 1, hi⟩ = 0 ∧
    (∀ k : Fin n, i + 1 < k.1 → comparator c w k = 2) := by
  have hle_val : w c.1 ≤ w c.2 := by
    have hlt : c.1.1 < c.2.1 := Fin.lt_def.mp hc_ord
    by_cases hc1_lt : c.1.1 < i
    · rw [h0 c.1 hc1_lt]
      exact Nat.zero_le _
    · by_cases hc1_eq : c.1.1 = i
      · have hc1_fin : c.1 = ⟨i, by omega⟩ := Fin.ext hc1_eq
        have hc2_ne : c.2.1 ≠ i + 1 := by
          intro h2eq
          apply hc_ne
          exact Prod.ext hc1_fin (Fin.ext h2eq)
        have hc2_gt : i + 1 < c.2.1 := by omega
        rw [hc1_fin, h1, h3 c.2 hc2_gt]
        decide
      · by_cases hc1_eq1 : c.1.1 = i + 1
        · have hc1_fin : c.1 = ⟨i + 1, hi⟩ := Fin.ext hc1_eq1
          rw [hc1_fin, h2]
          exact Nat.zero_le _
        · have hc1_gt : i + 1 < c.1.1 := by omega
          have hc2_gt : i + 1 < c.2.1 := by omega
          rw [h3 c.1 hc1_gt, h3 c.2 hc2_gt]
  have hcomp_eq : comparator c w = w := by
    funext k
    dsimp only [comparator]
    split_ifs with hk1 hk2
    · rw [hk1, min_eq_left hle_val]
    · rw [hk2, max_eq_right hle_val]
    · rfl
  rw [hcomp_eq]
  exact ⟨h0, h1, h2, h3⟩

private lemma adjacent_mem_of_sortingNetwork {n : ℕ} {L : List (Fin n × Fin n)}
    (hL : IsSortingNetwork L) (i : ℕ) (hi : i + 1 < n) :
    (⟨i, by omega⟩, ⟨i + 1, hi⟩) ∈ L := by
  by_contra hnot
  let v0 : Fin n → ℕ := fun k =>
    if k.1 < i then 0 else if k.1 = i then 1 else if k.1 = i + 1 then 0 else 2
  have hinv : ∀ (M : List (Fin n × Fin n)), (∀ c ∈ M, c.1 < c.2) →
      (⟨i, by omega⟩, ⟨i + 1, hi⟩) ∉ M →
      ∀ w : Fin n → ℕ,
        (∀ k : Fin n, k.1 < i → w k = 0) →
        w ⟨i, by omega⟩ = 1 →
        w ⟨i + 1, hi⟩ = 0 →
        (∀ k : Fin n, i + 1 < k.1 → w k = 2) →
        run M w ⟨i, by omega⟩ = 1 ∧ run M w ⟨i + 1, hi⟩ = 0 := by
    intro M
    induction M with
    | nil =>
      intro _ _ w _ h1 h2 _
      exact ⟨h1, h2⟩
    | cons c M ih =>
      intro hord hmem w h0 h1 h2 h3
      have hne : c ≠ (⟨i, by omega⟩, ⟨i + 1, hi⟩) := fun h => hmem (h ▸ List.mem_cons_self)
      have hnext := comparator_adj_invariant i hi c (hord c List.mem_cons_self) hne w h0 h1 h2 h3
      exact ih (fun x hx => hord x (List.mem_cons_of_mem _ hx))
        (fun h => hmem (List.mem_cons_of_mem _ h)) (comparator c w)
        hnext.1 hnext.2.1 hnext.2.2.1 hnext.2.2.2
  have hv0_0 : ∀ k : Fin n, k.1 < i → v0 k = 0 := fun k hk => by dsimp [v0]; rw [if_pos hk]
  have hv0_1 : v0 ⟨i, by omega⟩ = 1 := by
    change (if i < i then 0 else if i = i then 1 else if i = i + 1 then 0 else 2) = 1
    rw [if_neg (Nat.lt_irrefl i), if_pos rfl]
  have hv0_2 : v0 ⟨i + 1, hi⟩ = 0 := by
    change (if i + 1 < i then 0 else if i + 1 = i then 1 else if i + 1 = i + 1 then 0 else 2) = 0
    rw [if_neg (Nat.not_lt_of_ge (Nat.le_succ i)), if_neg (Nat.succ_ne_self i), if_pos rfl]
  have hv0_3 : ∀ k : Fin n, i + 1 < k.1 → v0 k = 2 := fun k hk => by
    dsimp [v0]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hres := hinv L hL.1 hnot v0 hv0_0 hv0_1 hv0_2 hv0_3
  have hmono := hL.2 v0 (Fin.le_def.mpr (by simp) : (⟨i, by omega⟩ : Fin n) ≤ ⟨i + 1, hi⟩)
  omega

-- 4. Wire-0 and wire-n deletion projections

private def dropZero {n : ℕ} (L : List (Fin (n + 1) × Fin (n + 1))) : List (Fin n × Fin n) :=
  L.filterMap (fun c =>
    if h : 0 < c.1.1 ∧ 0 < c.2.1 then
      some (⟨c.1.1 - 1, by omega⟩, ⟨c.2.1 - 1, by omega⟩)
    else none)

private lemma dropZero_ordered {n : ℕ} (L : List (Fin (n + 1) × Fin (n + 1)))
    (hord : ∀ c ∈ L, c.1 < c.2) : ∀ c ∈ dropZero L, c.1 < c.2 := by
  intro c hc
  dsimp only [dropZero] at hc
  rw [List.mem_filterMap] at hc
  rcases hc with ⟨a, ha, hsome⟩
  split_ifs at hsome with hpos
  simp only [Option.some.injEq] at hsome
  rw [← hsome]
  have halt : a.1.1 < a.2.1 := Fin.lt_def.mp (hord a ha)
  exact Fin.mk_lt_mk.mpr (by omega)

private lemma dropZero_length {n : ℕ} (L : List (Fin (n + 1) × Fin (n + 1)))
    (hord : ∀ c ∈ L, c.1 < c.2) :
    (dropZero L).length + (L.filter (fun c => decide (c.1.1 = 0))).length = L.length := by
  induction L with
  | nil => simp [dropZero]
  | cons c L ih =>
    have htail := ih (fun x hx => hord x (List.mem_cons_of_mem _ hx))
    have hc_ord : c.1.1 < c.2.1 := Fin.lt_def.mp (hord c List.mem_cons_self)
    change (List.filterMap _ (c :: L)).length + (List.filter _ (c :: L)).length = L.length + 1
    rw [List.filterMap_cons, List.filter_cons]
    by_cases hc0 : c.1.1 = 0
    · have hnot : ¬ (0 < c.1.1 ∧ 0 < c.2.1) := by omega
      have hd : decide (c.1.1 = 0) = true := decide_eq_true hc0
      rw [dif_neg hnot, if_pos hd]
      change (dropZero L).length + ((L.filter (fun c => decide (c.1.1 = 0))).length + 1) = L.length + 1
      omega
    · have hpos : 0 < c.1.1 ∧ 0 < c.2.1 := by omega
      rw [dif_pos hpos, if_neg (by simp [hc0])]
      change ((dropZero L).length + 1) + (L.filter (fun c => decide (c.1.1 = 0))).length = L.length + 1
      omega

private lemma run_cons_zero {n : ℕ} (L : List (Fin (n + 1) × Fin (n + 1)))
    (hord : ∀ c ∈ L, c.1 < c.2) (w : Fin n → ℕ) :
    run L (Fin.cons 0 w) = Fin.cons 0 (run (dropZero L) w) := by
  induction L generalizing w with
  | nil => rfl
  | cons c L ih =>
    have hc_ord : c.1.1 < c.2.1 := Fin.lt_def.mp (hord c List.mem_cons_self)
    have htail := fun w' => ih (fun x hx => hord x (List.mem_cons_of_mem _ hx)) w'
    dsimp only [dropZero]
    by_cases hc0 : c.1.1 = 0
    · have hc1 : c.1 = 0 := Fin.ext hc0
      have hc2_pos : 0 < c.2.1 := by omega
      have hc2_ne : c.2 ≠ 0 := fun h => by rw [h] at hc2_pos; simp at hc2_pos
      have hcomp : comparator c (Fin.cons 0 w) = Fin.cons 0 w := by
        funext k
        dsimp only [comparator]
        split_ifs with hk1 hk2
        · rw [hk1, hc1, Fin.cons_zero, min_eq_left (Nat.zero_le _)]
        · rw [hk2, hc1, Fin.cons_zero, max_eq_right (Nat.zero_le _)]
        · rfl
      have hnot : ¬ (0 < c.1.1 ∧ 0 < c.2.1) := by omega
      change run L (comparator c (Fin.cons 0 w)) = Fin.cons 0 (run (List.filterMap _ (c :: L)) w)
      rw [hcomp, List.filterMap_cons, dif_neg hnot]
      exact htail w
    · have hpos : 0 < c.1.1 ∧ 0 < c.2.1 := by omega
      let c' : Fin n × Fin n := (⟨c.1.1 - 1, by omega⟩, ⟨c.2.1 - 1, by omega⟩)
      have hc1_eq : c.1 = c'.1.succ := Fin.ext (by simp [c']; omega)
      have hc2_eq : c.2 = c'.2.succ := Fin.ext (by simp [c']; omega)
      have hcomp : comparator c (Fin.cons 0 w) = Fin.cons 0 (comparator c' w) := by
        funext k
        cases k using Fin.cases with
        | zero =>
          have h01 : (0 : Fin (n + 1)) ≠ c.1 := by rw [hc1_eq]; exact (Fin.succ_ne_zero _).symm
          have h02 : (0 : Fin (n + 1)) ≠ c.2 := by rw [hc2_eq]; exact (Fin.succ_ne_zero _).symm
          simp [comparator, h01, h02]
        | succ j =>
          simp only [Fin.cons_succ, comparator]
          rw [hc1_eq, hc2_eq, Fin.cons_succ, Fin.cons_succ]
          by_cases hj1 : j = c'.1
          · have hj1' : j.succ = c'.1.succ := by rw [hj1]
            rw [if_pos hj1', if_pos hj1]
          · have hj1' : j.succ ≠ c'.1.succ := fun h => hj1 (Fin.succ_inj.mp h)
            rw [if_neg hj1', if_neg hj1]
            by_cases hj2 : j = c'.2
            · have hj2' : j.succ = c'.2.succ := by rw [hj2]
              rw [if_pos hj2', if_pos hj2]
            · have hj2' : j.succ ≠ c'.2.succ := fun h => hj2 (Fin.succ_inj.mp h)
              rw [if_neg hj2', if_neg hj2]
      change run L (comparator c (Fin.cons 0 w)) = Fin.cons 0 (run (List.filterMap _ (c :: L)) w)
      rw [hcomp, List.filterMap_cons, dif_pos hpos]
      exact htail (comparator c' w)

private def dropLast {n : ℕ} (L : List (Fin (n + 1) × Fin (n + 1))) : List (Fin n × Fin n) :=
  L.filterMap (fun c =>
    if h : c.1.1 < n ∧ c.2.1 < n then
      some (⟨c.1.1, h.1⟩, ⟨c.2.1, h.2⟩)
    else none)

private lemma dropLast_ordered {n : ℕ} (L : List (Fin (n + 1) × Fin (n + 1)))
    (hord : ∀ c ∈ L, c.1 < c.2) : ∀ c ∈ dropLast L, c.1 < c.2 := by
  intro c hc
  dsimp only [dropLast] at hc
  rw [List.mem_filterMap] at hc
  rcases hc with ⟨a, ha, hsome⟩
  split_ifs at hsome with hlt
  simp only [Option.some.injEq] at hsome
  rw [← hsome]
  exact Fin.mk_lt_mk.mpr (Fin.lt_def.mp (hord a ha))

private lemma dropLast_length {n : ℕ} (L : List (Fin (n + 1) × Fin (n + 1)))
    (hord : ∀ c ∈ L, c.1 < c.2) :
    (dropLast L).length + (L.filter (fun c => decide (c.2.1 = n))).length = L.length := by
  induction L with
  | nil => simp [dropLast]
  | cons c L ih =>
    have htail := ih (fun x hx => hord x (List.mem_cons_of_mem _ hx))
    have hc_ord : c.1.1 < c.2.1 := Fin.lt_def.mp (hord c List.mem_cons_self)
    have hc2_lt : c.2.1 < n + 1 := c.2.isLt
    change (List.filterMap _ (c :: L)).length + (List.filter _ (c :: L)).length = L.length + 1
    rw [List.filterMap_cons, List.filter_cons]
    by_cases hcn : c.2.1 = n
    · have hnot : ¬ (c.1.1 < n ∧ c.2.1 < n) := by omega
      have hd : decide (c.2.1 = n) = true := decide_eq_true hcn
      rw [dif_neg hnot, if_pos hd]
      change (dropLast L).length + ((L.filter (fun c => decide (c.2.1 = n))).length + 1) = L.length + 1
      omega
    · have hlt : c.1.1 < n ∧ c.2.1 < n := by omega
      have hd : decide (c.2.1 = n) = false := decide_eq_false hcn
      rw [dif_pos hlt, if_neg (by simp [hd])]
      change ((dropLast L).length + 1) + (L.filter (fun c => decide (c.2.1 = n))).length = L.length + 1
      omega

private lemma run_le_one {n : ℕ} (L : List (Fin n × Fin n)) (w : Fin n → ℕ)
    (hw : ∀ i, w i ≤ 1) : ∀ i, run L w i ≤ 1 := by
  induction L generalizing w with
  | nil => exact hw
  | cons c L ih =>
    apply ih
    intro k
    dsimp only [comparator]
    split_ifs
    · exact le_trans (min_le_left _ _) (hw _)
    · exact max_le (hw _) (hw _)
    · exact hw k

private def snocOne {n : ℕ} (w : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  fun k => if h : k.1 < n then w ⟨k.1, h⟩ else 1

private lemma snocOne_cast {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    snocOne w i.castSucc = w i := by
  dsimp [snocOne]
  rw [if_pos i.isLt]

private lemma snocOne_last {n : ℕ} (w : Fin n → ℕ) :
    snocOne w (Fin.last n) = 1 := by
  dsimp [snocOne]
  rw [dif_neg (by simp)]

private lemma run_snoc_one {n : ℕ} (L : List (Fin (n + 1) × Fin (n + 1)))
    (hord : ∀ c ∈ L, c.1 < c.2) (w : Fin n → ℕ) (hw : ∀ i, w i ≤ 1) :
    run L (snocOne w) = snocOne (run (dropLast L) w) := by
  induction L generalizing w with
  | nil => rfl
  | cons c L ih =>
    have hc_ord : c.1.1 < c.2.1 := Fin.lt_def.mp (hord c List.mem_cons_self)
    have hc2_lt : c.2.1 < n + 1 := c.2.isLt
    have htail := fun w' hw' => ih (fun x hx => hord x (List.mem_cons_of_mem _ hx)) w' hw'
    by_cases hcn : c.2.1 = n
    · have hc2 : c.2 = Fin.last n := Fin.ext hcn
      have hc1_lt : c.1.1 < n := by omega
      have hwc1_le : snocOne w c.1 ≤ 1 := by
        have hc1_eq : c.1 = (⟨c.1.1, hc1_lt⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hc1_eq, snocOne_cast]
        exact hw _
      have hcomp : comparator c (snocOne w) = snocOne w := by
        funext k
        dsimp only [comparator]
        split_ifs with hk1 hk2
        · rw [hk1, hc2, snocOne_last, min_eq_left hwc1_le]
        · rw [hk2, hc2, snocOne_last, max_eq_right hwc1_le]
        · rfl
      have hnot : ¬ (c.1.1 < n ∧ c.2.1 < n) := by omega
      change run L (comparator c (snocOne w)) = snocOne (run (List.filterMap _ (c :: L)) w)
      rw [hcomp, List.filterMap_cons, dif_neg hnot]
      exact htail w hw
    · have hlt : c.1.1 < n ∧ c.2.1 < n := by omega
      let c' : Fin n × Fin n := (⟨c.1.1, hlt.1⟩, ⟨c.2.1, hlt.2⟩)
      have hc1_eq : c.1 = c'.1.castSucc := Fin.ext rfl
      have hc2_eq : c.2 = c'.2.castSucc := Fin.ext rfl
      have hcomp : comparator c (snocOne w) = snocOne (comparator c' w) := by
        funext k
        cases k using Fin.lastCases with
        | last =>
          have hl1 : Fin.last n ≠ c.1 := by rw [hc1_eq]; exact (Fin.castSucc_lt_last _).ne'
          have hl2 : Fin.last n ≠ c.2 := by rw [hc2_eq]; exact (Fin.castSucc_lt_last _).ne'
          simp [comparator, hl1, hl2, snocOne_last]
        | cast j =>
          rw [snocOne_cast, comparator, comparator]
          rw [hc1_eq, hc2_eq, snocOne_cast, snocOne_cast, snocOne_cast]
          by_cases hj1 : j = c'.1
          · have hj1' : j.castSucc = c'.1.castSucc := by rw [hj1]
            rw [if_pos hj1', if_pos hj1]
          · have hj1' : j.castSucc ≠ c'.1.castSucc := fun h => hj1 (Fin.castSucc_inj.mp h)
            rw [if_neg hj1', if_neg hj1]
            by_cases hj2 : j = c'.2
            · have hj2' : j.castSucc = c'.2.castSucc := by rw [hj2]
              rw [if_pos hj2', if_pos hj2]
            · have hj2' : j.castSucc ≠ c'.2.castSucc := fun h => hj2 (Fin.castSucc_inj.mp h)
              rw [if_neg hj2', if_neg hj2]
      change run L (comparator c (snocOne w)) = snocOne (run (List.filterMap _ (c :: L)) w)
      rw [hcomp, List.filterMap_cons, dif_pos hlt]
      exact htail (comparator c' w) (run_le_one [c'] w hw)

-- 5. Reduced inductive hypotheses

def H1 : Prop :=
  ∀ L' : List (Fin 12 × Fin 12),
    (∀ c ∈ L', c.1 < c.2) →
    (∀ v : Fin 12 → ℕ, (∀ i, v i ≤ 1) → Monotone (run L' v)) →
    39 ≤ L'.length

def H2 : Prop :=
  ∀ L : List (Fin 13 × Fin 13),
    (∀ c ∈ L, c.1 < c.2) →
    (∀ v : Fin 13 → ℕ, (∀ i, v i ≤ 1) → Monotone (run L v)) →
    (∀ i : Fin 12, (i.castSucc, i.succ) ∈ L) →
    1 ≤ (L.filter (fun c => decide (c.1.1 = 0))).length →
    (L.filter (fun c => decide (c.1.1 = 0))).length < 6 →
    1 ≤ (L.filter (fun c => decide (c.2.1 = 12))).length →
    (L.filter (fun c => decide (c.2.1 = 12))).length < 6 →
    45 ≤ L.length

theorem main : H1 → H2 → OMA.R_oeis_a003075_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨L0, hL0⟩ := exists_sortingNetwork 13
  have hne : {s | ∃ L : List (Fin 13 × Fin 13), IsSortingNetwork L ∧ L.length = s}.Nonempty :=
    ⟨L0.length, L0, hL0, rfl⟩
  apply le_csInf hne
  rintro s ⟨L, hL, rfl⟩
  have hadj : ∀ i : Fin 12, (i.castSucc, i.succ) ∈ L := by
    intro i
    exact adjacent_mem_of_sortingNetwork hL i.1 (by omega)
  have hdeg0_ge : 1 ≤ (L.filter (fun c => decide (c.1.1 = 0))).length := by
    have hmem0 : (⟨0, by decide⟩, ⟨1, by decide⟩) ∈ L := hadj 0
    have hfilt : (⟨0, by decide⟩, ⟨1, by decide⟩) ∈ L.filter (fun c => decide (c.1.1 = 0)) :=
      List.mem_filter.mpr ⟨hmem0, by decide⟩
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem hfilt)
  have hdegn_ge : 1 ≤ (L.filter (fun c => decide (c.2.1 = 12))).length := by
    have hmemn : (⟨11, by decide⟩, ⟨12, by decide⟩) ∈ L := hadj ⟨11, by decide⟩
    have hfilt : (⟨11, by decide⟩, ⟨12, by decide⟩) ∈ L.filter (fun c => decide (c.2.1 = 12)) :=
      List.mem_filter.mpr ⟨hmemn, by decide⟩
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem hfilt)
  by_cases hdeg0_lt : (L.filter (fun c => decide (c.1.1 = 0))).length < 6
  · by_cases hdegn_lt : (L.filter (fun c => decide (c.2.1 = 12))).length < 6
    · exact h2 L hL.1 (fun v _ => hL.2 v) hadj hdeg0_ge hdeg0_lt hdegn_ge hdegn_lt
    · have hlast_mono : ∀ v : Fin 12 → ℕ, (∀ i, v i ≤ 1) → Monotone (run (dropLast L) v) := by
        intro v hv i j hij
        have hfull := hL.2 (snocOne v) (Fin.castSucc_le_castSucc_iff.mpr hij)
        rw [run_snoc_one L hL.1 v hv, snocOne_cast, snocOne_cast] at hfull
        exact hfull
      have hprev := h1 (dropLast L) (dropLast_ordered L hL.1) hlast_mono
      have hlen : (dropLast L).length + (L.filter (fun c => decide (c.2.1 = 12))).length = L.length :=
        dropLast_length L hL.1
      omega
  · have hzero_mono : ∀ v : Fin 12 → ℕ, (∀ i, v i ≤ 1) → Monotone (run (dropZero L) v) := by
      intro v _ i j hij
      have hfull := hL.2 (Fin.cons 0 v) (Fin.succ_le_succ_iff.mpr hij)
      rw [run_cons_zero L hL.1 v, Fin.cons_succ, Fin.cons_succ] at hfull
      exact hfull
    have hprev := h1 (dropZero L) (dropZero_ordered L hL.1) hzero_mono
    have hlen : (dropZero L).length + (L.filter (fun c => decide (c.1.1 = 0))).length = L.length :=
      dropZero_length L hL.1
    omega

end OMA.R_oeis_a003075_R1_H2_R1_H1_R1
