import OMAReductions.R_oeis_a286297_R1_H2_R2

-- Reduction oeis-a286297.R1.H2.R2.H1.R1 of the two-omissions rigidity step
-- Credit: @Magicalliuning
-- Liuning Peng with Antigravity (Gemini)

/-!
# Unconditional `v = 1` closure and constant-free shift-free `L¹` harmonic reduction for `R1.H2.R2.H1`

Directly reduces the already-merged two-omissions residue-rigidity step
`OMA.R_oeis_a286297_R1_H2_R2.H1` via two independent unconditional theorems:
1. `two_one_from_rigidity`: unconditionally closes `v = 1` (zero extra hypotheses).
2. `least_omission_shift_free_l1_refuted` + `flux_slope_ge_one_shift_free_l1_refuted`:
   reduces `v ≥ 2` to constant-free shift-free `H1` (`a = 1` early bound) and `H2`
   (`L¹` harmonic + upper slope `√2`), restricted strictly to `2 ≤ v`.
Both `H1` and `H2` remain OPEN. Only the merged parent `OMAReductions.R_oeis_a286297_R1_H2_R2` is imported.
-/

namespace OMA.R_oeis_a286297_R1_H2_R2_H1_R1
open Finset MeasureTheory intervalIntegral OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R2
open OMA.R_oeis_a286297_R1_H2_R2.Diag
open scoped Classical


section Sec_Kernel108

private def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | a :: l => if x == a then true else memNat x l

private lemma memNat_eq_true (x : ℕ) : ∀ l : List ℕ, memNat x l = true ↔ x ∈ l
  | [] => by simp [memNat]
  | a :: l => by
    dsimp [memNat]
    by_cases h : x = a
    · subst h; simp
    · have hbeq : (x == a) = false := beq_false_of_ne h
      rw [hbeq]; simp [h, memNat_eq_true x l]

private lemma memNat_eq_false (x : ℕ) (l : List ℕ) : memNat x l = false ↔ x ∉ l := by
  rw [← Bool.not_eq_true, memNat_eq_true]

private def nextFreeAux (c1 r1 e1 : List ℕ) (t : ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | fuel + 1, d =>
    if memNat d c1 || memNat (t + d) r1 || memNat (t + 2 * d) e1 then
      nextFreeAux c1 r1 e1 t fuel (d + 1)
    else d

private def countColl (e1 : List ℕ) (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | u :: us =>
    (if t ≤ u && u ≤ 108 && memNat u e1 then 1 else 0) + countColl e1 t us

private structure State108 where
  c1 : List ℕ
  r1 : List ℕ
  e1 : List ℕ
  r0 : List ℕ
  e0 : List ℕ
  zt : ℕ
  zd : ℕ
  t : ℕ
  bud : ℕ

private def stepOne (st : State108) : List State108 :=
  if countColl st.e1 st.t st.r1 > st.bud then []
  else
    let a := (if memNat st.t st.r1 then 1 else 0) + (if memNat st.t st.e1 then 1 else 0)
    let skipList : List State108 :=
      if a ≤ st.bud then
        [{ st with t := st.t + 1, bud := st.bud - a }]
      else []
    let fireList : List State108 :=
      if 1 ≤ a && a - 1 ≤ st.bud then
        let bud' := st.bud - (a - 1)
        let d1 := nextFreeAux st.c1 st.r1 st.e1 st.t 330 1
        let s1 : State108 :=
          { st with
            c1 := d1 :: st.c1
            r1 := (st.t + d1) :: st.r1
            e1 := (st.t + 2 * d1) :: st.e1
            t := st.t + 1
            bud := bud' }
        if st.zd < d1 && d1 - st.zd ≤ st.t - st.zt &&
            !memNat (st.t + d1) st.r0 && !memNat (st.t + 2 * d1) st.e0 then
          let d2 := nextFreeAux st.c1 st.r1 st.e1 st.t 330 (d1 + 1)
          let s2 : State108 :=
            { c1 := d2 :: st.c1
              r1 := (st.t + d2) :: st.r1
              e1 := (st.t + 2 * d2) :: st.e1
              r0 := (st.t + d1) :: st.r0
              e0 := (st.t + 2 * d1) :: st.e0
              zt := st.t
              zd := d1
              t := st.t + 1
              bud := bud' }
          [s1, s2]
        else [s1]
      else []
    skipList ++ fireList

private def stepList : List State108 → List State108
  | [] => []
  | s :: ss => stepOne s ++ stepList ss

private def stepN : ℕ → List State108 → List State108
  | 0, sts => sts
  | _ + 1, [] => []
  | n + 1, s :: ss => stepN n (stepOne s ++ stepList ss)

private def initState108 : State108 :=
  { c1 := [1], r1 := [1], e1 := [2], r0 := [0], e0 := [0], zt := 0, zd := 0, t := 1, bud := 1 }

private theorem stepN_72_empty : stepN 72 [initState108] = [] :=
  List.isEmpty_iff.mp (by decide : (stepN 72 [initState108]).isEmpty = true)

private lemma mem_stepList {s : State108} {sts : List State108} (hs : s ∈ sts)
    {s' : State108} (hs' : s' ∈ stepOne s) : s' ∈ stepList sts := by
  induction sts with
  | nil => simp at hs
  | cons a l ih =>
    dsimp [stepList]
    rw [List.mem_append]
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact Or.inl hs'
    · exact Or.inr (ih hmem)

private lemma stepN_step (n : ℕ) (sts : List State108) :
    stepN (n + 1) sts = stepN n (stepList sts) := by
  cases sts with
  | nil =>
    cases n <;> rfl
  | cons s ss =>
    rfl

private lemma nextFreeAux_spec (c1 r1 e1 : List ℕ) (t : ℕ) :
    ∀ fuel d₀ d, d₀ ≤ d → d < d₀ + fuel →
      d ∉ c1 → t + d ∉ r1 → t + 2 * d ∉ e1 →
      let d1 := nextFreeAux c1 r1 e1 t fuel d₀
      d₀ ≤ d1 ∧ d1 ≤ d ∧
      d1 ∉ c1 ∧ t + d1 ∉ r1 ∧ t + 2 * d1 ∉ e1 ∧
      ∀ k, d₀ ≤ k → k < d1 → k ∈ c1 ∨ t + k ∈ r1 ∨ t + 2 * k ∈ e1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro d₀ d h1 h2; omega
  | succ fuel ih =>
    intro d₀ d h1 h2 hc hr he
    dsimp [nextFreeAux]
    by_cases hblk : (memNat d₀ c1 || memNat (t + d₀) r1 || memNat (t + 2 * d₀) e1) = true
    · rw [if_pos hblk]
      have hor : d₀ ∈ c1 ∨ t + d₀ ∈ r1 ∨ t + 2 * d₀ ∈ e1 := by
        simp only [Bool.or_eq_true, memNat_eq_true] at hblk
        tauto
      have hne : d₀ ≠ d := by
        rintro rfl
        rcases hor with h | h | h
        · exact hc h
        · exact hr h
        · exact he h
      have hrec := ih (d₀ + 1) d (by omega) (by omega) hc hr he
      refine ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, fun k hk1 hk2 => ?_⟩
      rcases eq_or_lt_of_le hk1 with rfl | hlt
      · exact hor
      · exact hrec.2.2.2.2.2 k (by omega) hk2
    · rw [if_neg hblk]
      have hbf : (memNat d₀ c1 || memNat (t + d₀) r1 || memNat (t + 2 * d₀) e1) = false :=
        Bool.eq_false_iff.mpr hblk
      simp only [Bool.or_eq_false_iff, memNat_eq_false] at hbf
      refine ⟨le_rfl, h1, hbf.1.1, hbf.1.2, hbf.2, fun k hk1 hk2 => by omega⟩

private lemma exists_free_in_330 (c1 r1 e1 : List ℕ) (t d₀ : ℕ)
    (hc : c1.length ≤ 109) (hr : r1.length ≤ 109) (he : e1.length ≤ 109) :
    ∃ d, d₀ ≤ d ∧ d < d₀ + 330 ∧ d ∉ c1 ∧ t + d ∉ r1 ∧ t + 2 * d ∉ e1 := by
  by_contra! hall
  let S := Ico d₀ (d₀ + 330)
  let B1 := S.filter (fun d => d ∈ c1)
  let B2 := S.filter (fun d => t + d ∈ r1)
  let B3 := S.filter (fun d => t + 2 * d ∈ e1)
  have hsub : S ⊆ B1 ∪ B2 ∪ B3 := by
    intro d hd
    have h1 := (mem_Ico.mp hd).1
    have h2 := (mem_Ico.mp hd).2
    by_cases h1' : d ∈ c1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hd, h1'⟩))
    · by_cases h2' : t + d ∈ r1
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hd, h2'⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hd, hall d h1 h2 h1' h2'⟩)
  have hB1 : B1.card ≤ c1.length := by
    calc B1.card ≤ c1.toFinset.card := card_le_card (fun d hd => List.mem_toFinset.mpr (mem_filter.mp hd).2)
      _ ≤ c1.length := List.toFinset_card_le c1
  have hB2 : B2.card ≤ r1.length := by
    have hinj : Set.InjOn (fun d => t + d) (B2 : Set ℕ) := by
      intro x _ y _ hxy; dsimp at hxy; omega
    calc B2.card = (B2.image (fun d => t + d)).card := (card_image_of_injOn hinj).symm
      _ ≤ r1.toFinset.card := card_le_card (fun y hy => by
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
          exact List.mem_toFinset.mpr (mem_filter.mp hd).2)
      _ ≤ r1.length := List.toFinset_card_le r1
  have hB3 : B3.card ≤ e1.length := by
    have hinj : Set.InjOn (fun d => t + 2 * d) (B3 : Set ℕ) := by
      intro x _ y _ hxy; dsimp at hxy; omega
    calc B3.card = (B3.image (fun d => t + 2 * d)).card := (card_image_of_injOn hinj).symm
      _ ≤ e1.toFinset.card := card_le_card (fun y hy => by
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
          exact List.mem_toFinset.mpr (mem_filter.mp hd).2)
      _ ≤ e1.length := List.toFinset_card_le e1
  have hcard : 330 ≤ B1.card + B2.card + B3.card := by
    calc 330 = S.card := by dsimp [S]; rw [Nat.card_Ico]; omega
      _ ≤ (B1 ∪ B2 ∪ B3).card := card_le_card hsub
      _ ≤ (B1 ∪ B2).card + B3.card := card_union_le _ _
      _ ≤ B1.card + B2.card + B3.card := Nat.add_le_add_right (card_union_le _ _) _
  omega

private lemma countColl_le_sum (e1 : List ℕ) (t : ℕ) (f : ℕ → ℕ) :
    ∀ r1 : List ℕ, r1.Nodup →
      (∀ u ∈ r1, t ≤ u → u ≤ 108 → u ∈ e1 → 1 ≤ f u) →
      countColl e1 t r1 ≤ ∑ u ∈ (Icc t 108).filter (fun u => u ∈ r1), f u := by
  intro r1
  induction r1 with
  | nil =>
    intro _ _; simp [countColl]
  | cons a l ih =>
    intro hnd hf
    rw [List.nodup_cons] at hnd
    obtain ⟨ha, hnd'⟩ := hnd
    have hrec := ih hnd' (fun u hu => hf u (List.mem_cons_of_mem a hu))
    dsimp [countColl]
    by_cases hcond : (decide (t ≤ a) && decide (a ≤ 108) && memNat a e1) = true
    · rw [if_pos hcond]
      simp only [Bool.and_eq_true, decide_eq_true_eq, memNat_eq_true] at hcond
      obtain ⟨⟨hta, ha108⟩, hae⟩ := hcond
      have hset : (Icc t 108).filter (fun u => u ∈ a :: l) =
          insert a ((Icc t 108).filter (fun u => u ∈ l)) := by
        ext u
        simp only [mem_filter, mem_Icc, List.mem_cons, mem_insert]
        constructor
        · rintro ⟨hu, rfl | hul⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hu, hul⟩
        · rintro (rfl | ⟨hu, hul⟩)
          · exact ⟨⟨hta, ha108⟩, Or.inl rfl⟩
          · exact ⟨hu, Or.inr hul⟩
      have hnotmem : a ∉ (Icc t 108).filter (fun u => u ∈ l) := by
        simp [ha]
      rw [hset, sum_insert hnotmem]
      have hfa := hf a List.mem_cons_self hta ha108 hae
      omega
    · rw [if_neg hcond, zero_add]
      calc countColl e1 t l ≤ ∑ u ∈ (Icc t 108).filter (fun u => u ∈ l), f u := hrec
        _ ≤ ∑ u ∈ (Icc t 108).filter (fun u => u ∈ a :: l), f u := by
            apply sum_le_sum_of_subset
            intro u hu
            simp only [mem_filter, List.mem_cons] at hu ⊢
            exact ⟨hu.1, Or.inr hu.2⟩

private theorem lost_slot_ge_two_108 (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (m i_b x₀ : ℕ)
    (hib : r i_b = i_b + m)
    (hbefore : ∀ x, x < x₀ → r x ≤ x + m)
    (hover : x₀ + m < r x₀)
    (hfar : x₀ + 108 < i_b) :
    let L (x : ℕ) := if x + m < r x then (1 : ℕ) else 0
    let A (x : ℕ) := if ∃ i, i + m < r i ∧ r i = x + m then (1 : ℕ) else 0
    let B (x : ℕ) := if ∃ i, i + m < r i ∧ 2 * r i = x + 2 * m + i then (1 : ℕ) else 0
    2 ≤ ∑ t ∈ Icc 1 108, (A (x₀ + t) + B (x₀ + t) - L (x₀ + t)) := by
  intro L A B
  choose r0_seq hr0_seq using fun s => actual_left_rays s 0
  obtain ⟨u₀, hu₀_mono, hu₀_col⟩ := nonpositive_Q r0_seq hr0_seq
  have hzero_iff (s d : ℕ) : a ((s + d) * (s + d) + s) = 0 ↔ s = u₀ d := by
    constructor
    · intro hz
      have hreq := actual_left_injective (hr0_seq s).1 (by omega : s ≤ 2 * (s + d))
        ((hr0_seq s).2.trans hz.symm)
      exact projection_inj_Y r0_seq hr0_seq s (u₀ d) (Or.inl (by have := hu₀_col d; omega))
    · rintro rfl
      have h1 := hu₀_col d
      have h2 := (hr0_seq (u₀ d)).2
      rwa [← h1]
  have hzero_ge1 (s d : ℕ) (hne : s ≠ u₀ d) : 1 ≤ a ((s + d) * (s + d) + s) := by
    by_contra! h
    have hz : a ((s + d) * (s + d) + s) = 0 := by omega
    exact hne ((hzero_iff s d).mp hz)
  have hblock (x d : ℕ) (hx_lt : x < i_b) (hge1 : 1 ≤ a ((x + m + d) * (x + m + d) + x))
      (hlt : x + m + d < r x) :
      (∃ i, i < x ∧ i + m < r i ∧ r i = i + m + d) ∨
      (∃ i, i < x ∧ i + m < r i ∧ r i = x + m + d) ∨
      (∃ i, i < x ∧ i + m < r i ∧ 2 * r i = x + 2 * m + 2 * d + i) := by
    obtain ⟨i, hi, hrel⟩ := earlier_Y r hr (x + m + d) x (by omega) hlt hge1
    rcases hrel with hrow | hcol | hdiag
    · have hix : i < x := by rcases hi with h | ⟨_, h⟩ <;> omega
      exact Or.inr (Or.inl ⟨i, hix, by omega, hrow⟩)
    · by_cases hd0 : d = 0
      · have heq_ib : i = i_b :=
          projection_inj_Y r hr i i_b (Or.inl (by omega))
        subst heq_ib
        rcases hi with h | ⟨h, _⟩ <;> omega
      · have hix : i < x := by rcases hi with h | ⟨_, h⟩ <;> omega
        exact Or.inl ⟨i, hix, by omega, by omega⟩
    · have hri_lt : r i < x + m + d := by
        rcases hi with h | ⟨h, _⟩
        · exact h
        · omega
      have hix : i < x := by omega
      have hleft : i + m < r i := by omega
      exact Or.inr (Or.inr ⟨i, hix, hleft, by omega⟩)
  have hx0_lt_ib : x₀ < i_b := by omega
  have hx0_eq_u0 : x₀ = u₀ m := by
    by_contra hne
    have hge1 := hzero_ge1 x₀ m hne
    rcases hblock x₀ 0 hx0_lt_ib (by simpa using hge1) (by omega) with
      ⟨i, hix, hleft, _⟩ | ⟨i, hix, hleft, _⟩ | ⟨i, hix, hleft, _⟩ <;>
      have := hbefore i hix <;> omega
  have hrx0 : r x₀ = x₀ + m + 1 := by
    have hne1 : x₀ ≠ u₀ (m + 1) := by
      have := hu₀_mono (show m < m + 1 by omega)
      omega
    have hge1 : 1 ≤ a ((x₀ + (m + 1)) * (x₀ + (m + 1)) + x₀) := hzero_ge1 x₀ (m + 1) hne1
    have hle : r x₀ ≤ x₀ + m + 1 :=
      candidate_Y r hr x₀ m 1 hge1 (fun i hi => by have := hbefore i hi; omega)
    omega
  have hL_le_AB (x : ℕ) (hx1 : x₀ < x) (hx2 : x < i_b) : L x ≤ A x + B x := by
    by_cases hL : x + m < r x
    · have hge1 : 1 ≤ a ((x + m) * (x + m) + x) := hzero_ge1 x m (by omega)
      rcases hblock x 0 hx2 (by simpa using hge1) (by omega) with
        ⟨i, _, hleft, hcol⟩ | ⟨i, _, hleft, hrow⟩ | ⟨i, _, hleft, hdiag⟩
      · omega
      · have hA1 : A x = 1 := by dsimp [A]; rw [if_pos ⟨i, hleft, hrow⟩]
        have hL1 : L x = 1 := by dsimp [L]; rw [if_pos hL]
        omega
      · have hB1 : B x = 1 := by dsimp [B]; rw [if_pos ⟨i, hleft, by omega⟩]
        have hL1 : L x = 1 := by dsimp [L]; rw [if_pos hL]
        omega
    · have hL0 : L x = 0 := by dsimp [L]; rw [if_neg hL]
      omega
  let Valid (t : ℕ) (st : State108) : Prop :=
    st.t = t ∧ 1 ≤ t ∧ t ≤ 109 ∧
    st.c1.length ≤ t ∧ st.r1.length ≤ t ∧ st.e1.length ≤ t ∧ st.r1.Nodup ∧
    (∀ d, d ∈ st.c1 ↔ ∃ s < t, x₀ + s + m < r (x₀ + s) ∧ r (x₀ + s) = x₀ + s + m + d) ∧
    (∀ u, u ∈ st.r1 ↔ ∃ s < t, x₀ + s + m < r (x₀ + s) ∧ r (x₀ + s) = x₀ + m + u) ∧
    (∀ u, u ∈ st.e1 ↔ ∃ s < t, x₀ + s + m < r (x₀ + s) ∧ 2 * r (x₀ + s) = (x₀ + u) + 2 * m + (x₀ + s)) ∧
    (st.zt < t ∧ x₀ + st.zt = u₀ (m + st.zd)) ∧
    (∀ u ∈ st.r0, ∃ s < t, ∃ d, x₀ + s = u₀ (m + d) ∧ u = s + d) ∧
    (∀ u ∈ st.e0, ∃ s < t, ∃ d, x₀ + s = u₀ (m + d) ∧ u = s + 2 * d) ∧
    (∑ u ∈ Icc t 108, (A (x₀ + u) + B (x₀ + u) - L (x₀ + u))) ≤ st.bud
  have hstep_sound (t : ℕ) (st : State108) (hV : Valid t st) (ht108 : t ≤ 108) :
      ∃ st' ∈ stepOne st, Valid (t + 1) st' := by
    obtain ⟨hst_t, ht1, _, hcl, hrl, hel, hrnd, hc1, hr1, he1, hzd, hr0, he0, hbud⟩ := hV
    have hxt_lt : x₀ + t < i_b := by omega
    have hcoll_le : countColl st.e1 t st.r1 ≤ st.bud := by
      have h1 : countColl st.e1 t st.r1 ≤
          ∑ u ∈ (Icc t 108).filter (fun u => u ∈ st.r1), (A (x₀ + u) + B (x₀ + u) - L (x₀ + u)) := by
        apply countColl_le_sum st.e1 t (fun u => A (x₀ + u) + B (x₀ + u) - L (x₀ + u)) st.r1 hrnd
        intro u hur htu hu108 hue
        obtain ⟨s1, _, hL1, hr1_eq⟩ := (hr1 u).mp hur
        obtain ⟨s2, _, hL2, he1_eq⟩ := (he1 u).mp hue
        have hAu : A (x₀ + u) = 1 := by dsimp [A]; rw [if_pos ⟨x₀ + s1, hL1, by omega⟩]
        have hBu : B (x₀ + u) = 1 := by dsimp [B]; rw [if_pos ⟨x₀ + s2, hL2, by omega⟩]
        have hLu : L (x₀ + u) ≤ 1 := by dsimp [L]; split_ifs <;> omega
        omega
      have h2 : ∑ u ∈ (Icc t 108).filter (fun u => u ∈ st.r1), (A (x₀ + u) + B (x₀ + u) - L (x₀ + u)) ≤
          ∑ u ∈ Icc t 108, (A (x₀ + u) + B (x₀ + u) - L (x₀ + u)) :=
        sum_le_sum_of_subset (filter_subset _ _)
      omega
    have hAt_iff : (∃ i, i + m < r i ∧ r i = x₀ + t + m) ↔ t ∈ st.r1 := by
      constructor
      · rintro ⟨i, hleft, hrow⟩
        have hix : x₀ ≤ i := by by_contra! h; have := hbefore i h; omega
        exact (hr1 t).mpr ⟨i - x₀, by omega, by rwa [Nat.add_sub_of_le hix], by rw [Nat.add_sub_of_le hix]; omega⟩
      · intro htr1
        obtain ⟨s, _, hL, hrow⟩ := (hr1 t).mp htr1
        exact ⟨x₀ + s, hL, by omega⟩
    have hBt_iff : (∃ i, i + m < r i ∧ 2 * r i = (x₀ + t) + 2 * m + i) ↔ t ∈ st.e1 := by
      constructor
      · rintro ⟨i, hleft, hdiag⟩
        have hix : x₀ ≤ i := by by_contra! h; have := hbefore i h; omega
        exact (he1 t).mpr ⟨i - x₀, by omega, by rwa [Nat.add_sub_of_le hix], by rw [Nat.add_sub_of_le hix]; omega⟩
      · intro hte1
        obtain ⟨s, _, hL, hdiag⟩ := (he1 t).mp hte1
        exact ⟨x₀ + s, hL, hdiag⟩
    have ha_eq : (if memNat t st.r1 then 1 else 0) + (if memNat t st.e1 then 1 else 0) =
        A (x₀ + t) + B (x₀ + t) := by
      dsimp [A, B]
      have h1 : (if memNat t st.r1 = true then (1 : ℕ) else 0) =
          (if ∃ i, i + m < r i ∧ r i = x₀ + t + m then 1 else 0) := by
        by_cases h : t ∈ st.r1
        · rw [if_pos ((memNat_eq_true t st.r1).mpr h), if_pos (hAt_iff.mpr h)]
        · rw [if_neg (by rw [memNat_eq_true]; exact h), if_neg (mt hAt_iff.mp h)]
      have h2 : (if memNat t st.e1 = true then (1 : ℕ) else 0) =
          (if ∃ i, i + m < r i ∧ 2 * r i = (x₀ + t) + 2 * m + i then 1 else 0) := by
        by_cases h : t ∈ st.e1
        · rw [if_pos ((memNat_eq_true t st.e1).mpr h), if_pos (hBt_iff.mpr h)]
        · rw [if_neg (by rw [memNat_eq_true]; exact h), if_neg (mt hBt_iff.mp h)]
      omega
    have hsplit : ∑ u ∈ Icc t 108, (A (x₀ + u) + B (x₀ + u) - L (x₀ + u)) =
        (A (x₀ + t) + B (x₀ + t) - L (x₀ + t)) +
        ∑ u ∈ Icc (t + 1) 108, (A (x₀ + u) + B (x₀ + u) - L (x₀ + u)) := by
      have hset : Icc t 108 = insert t (Icc (t + 1) 108) := by
        ext u; simp only [mem_Icc, mem_insert]; omega
      rw [hset, sum_insert (by simp)]
    have hstep_eq : stepOne st =
        (let a := (if memNat t st.r1 then 1 else 0) + (if memNat t st.e1 then 1 else 0)
         (if a ≤ st.bud then [{ st with t := t + 1, bud := st.bud - a }] else []) ++
         (if 1 ≤ a && a - 1 ≤ st.bud then
            let bud' := st.bud - (a - 1)
            let d1 := nextFreeAux st.c1 st.r1 st.e1 t 330 1
            let s1 : State108 :=
              { c1 := d1 :: st.c1, r1 := (t + d1) :: st.r1, e1 := (t + 2 * d1) :: st.e1,
                r0 := st.r0, e0 := st.e0, zt := st.zt, zd := st.zd, t := t + 1, bud := bud' }
            if st.zd < d1 && d1 - st.zd ≤ t - st.zt &&
                !memNat (t + d1) st.r0 && !memNat (t + 2 * d1) st.e0 then
              let d2 := nextFreeAux st.c1 st.r1 st.e1 t 330 (d1 + 1)
              let s2 : State108 :=
                { c1 := d2 :: st.c1, r1 := (t + d2) :: st.r1, e1 := (t + 2 * d2) :: st.e1,
                  r0 := (t + d1) :: st.r0, e0 := (t + 2 * d1) :: st.e0,
                  zt := t, zd := d1, t := t + 1, bud := bud' }
              [s1, s2]
            else [s1]
          else [])) := by
      unfold stepOne
      rw [hst_t, if_neg (by omega)]
    rw [hstep_eq]
    by_cases hLt : x₀ + t + m < r (x₀ + t)
    · -- `L (x₀ + t) = 1`: witness lands in `fireList`
      have hL1 : L (x₀ + t) = 1 := by dsimp [L]; rw [if_pos hLt]
      have hAB_ge1 : 1 ≤ A (x₀ + t) + B (x₀ + t) := by
        have := hL_le_AB (x₀ + t) (by omega) hxt_lt; omega
      let a_val := (if memNat t st.r1 then 1 else 0) + (if memNat t st.e1 then 1 else 0)
      have ha_cond : (decide (1 ≤ a_val) && decide (a_val - 1 ≤ st.bud)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, a_val]; omega
      let dt := r (x₀ + t) - (x₀ + t + m)
      have hdt_pos : 1 ≤ dt := by omega
      have hdt_eq : r (x₀ + t) = x₀ + t + m + dt := by omega
      have hdt_c1 : dt ∉ st.c1 := by
        intro hmem; obtain ⟨s, hs, _, hreq⟩ := (hc1 dt).mp hmem
        have := projection_inj_Y r hr (x₀ + s) (x₀ + t) (Or.inl (by omega)); omega
      have hdt_r1 : t + dt ∉ st.r1 := by
        intro hmem; obtain ⟨s, hs, _, hreq⟩ := (hr1 (t + dt)).mp hmem
        have := row_inj_Y r hr (show r (x₀ + s) = r (x₀ + t) by omega); omega
      have hdt_e1 : t + 2 * dt ∉ st.e1 := by
        intro hmem; obtain ⟨s, hs, _, hdiag⟩ := (he1 (t + 2 * dt)).mp hmem
        have := projection_inj_Y r hr (x₀ + s) (x₀ + t) (Or.inr (by omega)); omega
      have hfree_lt_is_zero (d : ℕ) (hd1 : 1 ≤ d) (hdlt : d < dt)
          (hdc : d ∉ st.c1) (hdr : t + d ∉ st.r1) (hde : t + 2 * d ∉ st.e1) :
          x₀ + t = u₀ (m + d) := by
        by_contra hne
        have hge1 : 1 ≤ a ((x₀ + t + m + d) * (x₀ + t + m + d) + (x₀ + t)) := by
          have := hzero_ge1 (x₀ + t) (m + d) hne
          rwa [show x₀ + t + (m + d) = x₀ + t + m + d by omega] at this
        rcases hblock (x₀ + t) d hxt_lt hge1 (by omega) with
          ⟨i, hi_lt, hleft, hcol⟩ | ⟨i, hi_lt, hleft, hrow⟩ | ⟨i, hi_lt, hleft, hdiag⟩
        · have hix : x₀ ≤ i := by by_contra! h; have := hbefore i h; omega
          exact hdc ((hc1 d).mpr ⟨i - x₀, by omega, by rwa [Nat.add_sub_of_le hix], by rw [Nat.add_sub_of_le hix]; omega⟩)
        · have hix : x₀ ≤ i := by by_contra! h; have := hbefore i h; omega
          exact hdr ((hr1 (t + d)).mpr ⟨i - x₀, by omega, by rwa [Nat.add_sub_of_le hix], by rw [Nat.add_sub_of_le hix]; omega⟩)
        · have hix : x₀ ≤ i := by by_contra! h; have := hbefore i h; omega
          exact hde ((he1 (t + 2 * d)).mpr ⟨i - x₀, by omega, by rwa [Nat.add_sub_of_le hix], by rw [Nat.add_sub_of_le hix]; omega⟩)
      obtain ⟨df1, hdf1_ge, hdf1_lt, hdf1_c, hdf1_r, hdf1_e⟩ :=
        exists_free_in_330 st.c1 st.r1 st.e1 t 1 (by omega) (by omega) (by omega)
      have hd1_spec := nextFreeAux_spec st.c1 st.r1 st.e1 t 330 1 df1 hdf1_ge hdf1_lt hdf1_c hdf1_r hdf1_e
      let d1 := nextFreeAux st.c1 st.r1 st.e1 t 330 1
      have hd1_ge1 : 1 ≤ d1 := hd1_spec.1
      have hd1_c : d1 ∉ st.c1 := hd1_spec.2.2.1
      have hd1_r : t + d1 ∉ st.r1 := hd1_spec.2.2.2.1
      have hd1_e : t + 2 * d1 ∉ st.e1 := hd1_spec.2.2.2.2.1
      have hd1_min : ∀ k, 1 ≤ k → k < d1 → k ∈ st.c1 ∨ t + k ∈ st.r1 ∨ t + 2 * k ∈ st.e1 :=
        hd1_spec.2.2.2.2.2
      have hd1_le_dt : d1 ≤ dt := by
        by_contra! hlt
        rcases hd1_min dt hdt_pos hlt with h | h | h
        · exact hdt_c1 h
        · exact hdt_r1 h
        · exact hdt_e1 h
      have hupd_c1 (d : ℕ) : d ∈ dt :: st.c1 ↔
          ∃ s < t + 1, x₀ + s + m < r (x₀ + s) ∧ r (x₀ + s) = x₀ + s + m + d := by
        rw [List.mem_cons, hc1]; constructor
        · rintro (rfl | ⟨s, hs, hL, heq⟩)
          · exact ⟨t, by omega, hLt, hdt_eq⟩
          · exact ⟨s, by omega, hL, heq⟩
        · rintro ⟨s, hs, hL, heq⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
          · exact Or.inl (by omega)
          · exact Or.inr ⟨s, hlt, hL, heq⟩
      have hupd_r1 (u : ℕ) : u ∈ (t + dt) :: st.r1 ↔
          ∃ s < t + 1, x₀ + s + m < r (x₀ + s) ∧ r (x₀ + s) = x₀ + m + u := by
        rw [List.mem_cons, hr1]; constructor
        · rintro (rfl | ⟨s, hs, hL, heq⟩)
          · exact ⟨t, by omega, hLt, by omega⟩
          · exact ⟨s, by omega, hL, heq⟩
        · rintro ⟨s, hs, hL, heq⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
          · exact Or.inl (by omega)
          · exact Or.inr ⟨s, hlt, hL, heq⟩
      have hupd_e1 (u : ℕ) : u ∈ (t + 2 * dt) :: st.e1 ↔
          ∃ s < t + 1, x₀ + s + m < r (x₀ + s) ∧ 2 * r (x₀ + s) = (x₀ + u) + 2 * m + (x₀ + s) := by
        rw [List.mem_cons, he1]; constructor
        · rintro (rfl | ⟨s, hs, hL, heq⟩)
          · exact ⟨t, by omega, hLt, by omega⟩
          · exact ⟨s, by omega, hL, heq⟩
        · rintro ⟨s, hs, hL, heq⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
          · exact Or.inl (by omega)
          · exact Or.inr ⟨s, hlt, hL, heq⟩
      have hbud' : ∑ u ∈ Icc (t + 1) 108, (A (x₀ + u) + B (x₀ + u) - L (x₀ + u)) ≤
          st.bud - (a_val - 1) := by dsimp [a_val]; omega
      rcases eq_or_lt_of_le hd1_le_dt with hd1_eq | hd1_lt
      · -- Branch B1: `d1 = dt` → witness is `s1`
        let s1 : State108 :=
          { c1 := d1 :: st.c1, r1 := (t + d1) :: st.r1, e1 := (t + 2 * d1) :: st.e1,
            r0 := st.r0, e0 := st.e0, zt := st.zt, zd := st.zd,
            t := t + 1, bud := st.bud - (a_val - 1) }
        refine ⟨s1, ?_, ?_⟩
        · dsimp only; rw [List.mem_append]; right
          change s1 ∈ (if (decide (1 ≤ a_val) && decide (a_val - 1 ≤ st.bud)) = true then _ else [])
          rw [if_pos ha_cond]
          by_cases hcond2 : (decide (st.zd < d1) && decide (d1 - st.zd ≤ t - st.zt) &&
              !memNat (t + d1) st.r0 && !memNat (t + 2 * d1) st.e0) = true
          · rw [if_pos hcond2]; exact List.mem_cons_self
          · rw [if_neg hcond2]; exact List.mem_cons_self
        · refine ⟨rfl, by omega, by omega, by simp [s1]; omega, by simp [s1]; omega, by simp [s1]; omega,
            by dsimp [s1]; rw [hd1_eq]; exact List.nodup_cons.mpr ⟨hdt_r1, hrnd⟩,
            by dsimp [s1]; rw [hd1_eq]; exact hupd_c1,
            by dsimp [s1]; rw [hd1_eq]; exact hupd_r1,
            by dsimp [s1]; rw [hd1_eq]; exact hupd_e1,
            ⟨by dsimp [s1]; omega, hzd.2⟩,
            fun u hu => by obtain ⟨s, hs, d, h1, h2⟩ := hr0 u hu; exact ⟨s, by omega, d, h1, h2⟩,
            fun u hu => by obtain ⟨s, hs, d, h1, h2⟩ := he0 u hu; exact ⟨s, by omega, d, h1, h2⟩,
            hbud'⟩
      · -- Branch B2: `d1 < dt` → witness is `s2` with `d2 = dt`
        have hz_d1 : x₀ + t = u₀ (m + d1) := hfree_lt_is_zero d1 hd1_ge1 hd1_lt hd1_c hd1_r hd1_e
        have hzd_lt : st.zd < d1 := by
          by_contra! hle
          have hmono : u₀ (m + d1) ≤ u₀ (m + st.zd) := hu₀_mono.monotone (by omega)
          omega
        have hgap : d1 - st.zd ≤ t - st.zt := by
          have hg := stream_gap_Q hu₀_mono (show m + st.zd ≤ m + d1 by omega)
          omega
        have hr0_not : t + d1 ∉ st.r0 := by
          intro hmem; obtain ⟨s, hs, d, hsu, hrow⟩ := hr0 (t + d1) hmem
          have hrow0 : r0_seq (x₀ + s) = r0_seq (x₀ + t) := by
            rw [hsu, hz_d1, hu₀_col, hu₀_col]; omega
          have := row_inj_Y r0_seq hr0_seq hrow0; omega
        have he0_not : t + 2 * d1 ∉ st.e0 := by
          intro hmem; obtain ⟨s, hs, d, hsu, hdiag⟩ := he0 (t + 2 * d1) hmem
          have hd0 : (x₀ + s) + 2 * r0_seq (x₀ + t) = (x₀ + t) + 2 * r0_seq (x₀ + s) := by
            rw [hsu, hz_d1, hu₀_col, hu₀_col]; omega
          have := projection_inj_Y r0_seq hr0_seq (x₀ + s) (x₀ + t) (Or.inr hd0); omega
        have hB2_cond : (decide (st.zd < d1) && decide (d1 - st.zd ≤ t - st.zt) &&
            !memNat (t + d1) st.r0 && !memNat (t + 2 * d1) st.e0) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', memNat_eq_false]
          exact ⟨⟨⟨hzd_lt, hgap⟩, hr0_not⟩, he0_not⟩
        obtain ⟨df2, hdf2_ge, hdf2_lt, hdf2_c, hdf2_r, hdf2_e⟩ :=
          exists_free_in_330 st.c1 st.r1 st.e1 t (d1 + 1) (by omega) (by omega) (by omega)
        have hd2_spec := nextFreeAux_spec st.c1 st.r1 st.e1 t 330 (d1 + 1) df2 hdf2_ge hdf2_lt hdf2_c hdf2_r hdf2_e
        let d2 := nextFreeAux st.c1 st.r1 st.e1 t 330 (d1 + 1)
        have hd2_le_dt : d2 ≤ dt := by
          by_contra! hlt
          rcases hd2_spec.2.2.2.2.2 dt (by omega) hlt with h | h | h
          · exact hdt_c1 h
          · exact hdt_r1 h
          · exact hdt_e1 h
        have hd2_eq : d2 = dt := by
          rcases eq_or_lt_of_le hd2_le_dt with heq | hlt
          · exact heq
          · have hz_d2 : x₀ + t = u₀ (m + d2) :=
              hfree_lt_is_zero d2 (by have := hd2_spec.1; omega) hlt
                hd2_spec.2.2.1 hd2_spec.2.2.2.1 hd2_spec.2.2.2.2.1
            have hlt_u : u₀ (m + d1) < u₀ (m + d2) := hu₀_mono (by have := hd2_spec.1; omega)
            omega
        let s2 : State108 :=
          { c1 := d2 :: st.c1, r1 := (t + d2) :: st.r1, e1 := (t + 2 * d2) :: st.e1,
            r0 := (t + d1) :: st.r0, e0 := (t + 2 * d1) :: st.e0,
            zt := t, zd := d1, t := t + 1, bud := st.bud - (a_val - 1) }
        refine ⟨s2, ?_, ?_⟩
        · dsimp only; rw [List.mem_append]; right
          change s2 ∈ (if (decide (1 ≤ a_val) && decide (a_val - 1 ≤ st.bud)) = true then _ else [])
          rw [if_pos ha_cond]
          change s2 ∈ (if (decide (st.zd < d1) && decide (d1 - st.zd ≤ t - st.zt) &&
              !memNat (t + d1) st.r0 && !memNat (t + 2 * d1) st.e0) = true then _ else _)
          rw [if_pos hB2_cond]
          simp [s2, d2, d1, a_val]
        · refine ⟨rfl, by omega, by omega, by simp [s2]; omega, by simp [s2]; omega, by simp [s2]; omega,
            by dsimp [s2]; rw [hd2_eq]; exact List.nodup_cons.mpr ⟨hdt_r1, hrnd⟩,
            by dsimp [s2]; rw [hd2_eq]; exact hupd_c1,
            by dsimp [s2]; rw [hd2_eq]; exact hupd_r1,
            by dsimp [s2]; rw [hd2_eq]; exact hupd_e1,
            ⟨by dsimp [s2]; omega, hz_d1⟩,
            fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact ⟨t, by omega, d1, hz_d1, rfl⟩
              · obtain ⟨s, hs, d, h1, h2⟩ := hr0 u hu'; exact ⟨s, by omega, d, h1, h2⟩,
            fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact ⟨t, by omega, d1, hz_d1, rfl⟩
              · obtain ⟨s, hs, d, h1, h2⟩ := he0 u hu'; exact ⟨s, by omega, d, h1, h2⟩,
            hbud'⟩
    · -- `L (x₀ + t) = 0`: witness lands in `skipList`
      have hL0 : L (x₀ + t) = 0 := by dsimp [L]; rw [if_neg hLt]
      let a_val := (if memNat t st.r1 then 1 else 0) + (if memNat t st.e1 then 1 else 0)
      have ha_le : a_val ≤ st.bud := by dsimp [a_val]; omega
      let s0 : State108 := { st with t := t + 1, bud := st.bud - a_val }
      refine ⟨s0, ?_, ?_⟩
      · dsimp only; rw [List.mem_append]; left
        change s0 ∈ (if a_val ≤ st.bud then [s0] else [])
        rw [if_pos ha_le]; simp
      · refine ⟨rfl, by omega, by omega, by dsimp [s0]; omega, by dsimp [s0]; omega, by dsimp [s0]; omega, hrnd,
          fun d => by
            dsimp [s0]; rw [hc1]; constructor
            · rintro ⟨s, hs, h1, h2⟩; exact ⟨s, by omega, h1, h2⟩
            · rintro ⟨s, hs, h1, h2⟩
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
              · exact False.elim (hLt h1)
              · exact ⟨s, hlt, h1, h2⟩,
          fun u => by
            dsimp [s0]; rw [hr1]; constructor
            · rintro ⟨s, hs, h1, h2⟩; exact ⟨s, by omega, h1, h2⟩
            · rintro ⟨s, hs, h1, h2⟩
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
              · exact False.elim (hLt h1)
              · exact ⟨s, hlt, h1, h2⟩,
          fun u => by
            dsimp [s0]; rw [he1]; constructor
            · rintro ⟨s, hs, h1, h2⟩; exact ⟨s, by omega, h1, h2⟩
            · rintro ⟨s, hs, h1, h2⟩
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
              · exact False.elim (hLt h1)
              · exact ⟨s, hlt, h1, h2⟩,
          ⟨by dsimp [s0]; omega, hzd.2⟩,
          fun u hu => by obtain ⟨s, hs, d, h1, h2⟩ := hr0 u hu; exact ⟨s, by omega, d, h1, h2⟩,
          fun u hu => by obtain ⟨s, hs, d, h1, h2⟩ := he0 u hu; exact ⟨s, by omega, d, h1, h2⟩,
          by dsimp [s0, a_val]; omega⟩
  have hstepN_sound : ∀ n t sts, t + n ≤ 109 →
      (∃ st ∈ sts, Valid t st) → ∃ st' ∈ stepN n sts, Valid (t + n) st' := by
    intro n
    induction n with
    | zero =>
      intro t sts _ h; simpa [stepN] using h
    | succ n ih =>
      intro t sts htn ⟨st, hst, hV⟩
      obtain ⟨st1, hst1, hV1⟩ := hstep_sound t st hV (by omega)
      have hmem1 : st1 ∈ stepList sts := mem_stepList hst hst1
      rw [stepN_step]
      have hrec := ih (t + 1) (stepList sts) (by omega) ⟨st1, hmem1, hV1⟩
      rwa [show t + 1 + n = t + (n + 1) by omega] at hrec
  by_contra! hlt2
  have hinit : Valid 1 initState108 := by
    refine ⟨rfl, le_rfl, by omega, by simp [initState108], by simp [initState108],
      by simp [initState108], by simp [initState108], ?_, ?_, ?_, ?_, ?_, ?_, by dsimp [initState108]; omega⟩
    · intro d; simp only [initState108, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨0, by omega, by simp [hrx0], by simp [hrx0]⟩
      · rintro ⟨s, hs, _, hreq⟩
        have hs0 : s = 0 := by omega
        subst hs0; simp only [add_zero] at hreq; omega
    · intro u; simp only [initState108, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨0, by omega, by simp [hrx0], by simp [hrx0]⟩
      · rintro ⟨s, hs, _, hreq⟩
        have hs0 : s = 0 := by omega
        subst hs0; simp only [add_zero] at hreq; omega
    · intro u; simp only [initState108, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨0, by omega, by simp [hrx0], by simp [hrx0]; omega⟩
      · rintro ⟨s, hs, _, hdiag⟩
        have hs0 : s = 0 := by omega
        subst hs0; simp only [add_zero] at hdiag; omega
    · exact ⟨by simp [initState108], by simp [initState108, hx0_eq_u0]⟩
    · intro u hu; simp only [initState108, List.mem_singleton] at hu; subst hu
      exact ⟨0, by omega, 0, by simp [hx0_eq_u0], by omega⟩
    · intro u hu; simp only [initState108, List.mem_singleton] at hu; subst hu
      exact ⟨0, by omega, 0, by simp [hx0_eq_u0], by omega⟩
  obtain ⟨st', hmem', _⟩ := hstepN_sound 72 1 [initState108] (by omega) ⟨initState108, List.mem_cons_self, hinit⟩
  rw [stepN_72_empty] at hmem'
  simp at hmem'

private def M_val (t d : ℝ) : ℝ := t - max 0 (t - d) - max 0 (t - 2 * d)

private theorem nonpos_M_bound (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (m i_b : ℕ) (hib : r i_b = i_b + m) :
    let S := (range i_b).filter (fun i => i + m < r i)
    (∑ i ∈ S, M_val ((i_b - i : ℕ) : ℝ) ((r i - (i + m) : ℕ) : ℝ)) + (S.card : ℝ) ≤ 216 := by
  intro S
  by_cases hSne : S.Nonempty
  · let x₀ := S.min' hSne
    have hx0_mem : x₀ ∈ S := S.min'_mem hSne
    have hx0_lt : x₀ < i_b := (mem_range.mp (mem_filter.mp hx0_mem).1)
    have hover : x₀ + m < r x₀ := (mem_filter.mp hx0_mem).2
    have hbefore : ∀ x, x < x₀ → r x ≤ x + m := by
      intro x hx
      by_contra! hgt
      have hmem : x ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), hgt⟩
      have hle : x₀ ≤ x := S.min'_le x hmem
      omega
    let L (x : ℕ) : ℕ := if x + m < r x then 1 else 0
    let A (x : ℕ) : ℕ := if ∃ i, i + m < r i ∧ r i = x + m then 1 else 0
    let B (x : ℕ) : ℕ := if ∃ i, i + m < r i ∧ 2 * r i = x + 2 * m + i then 1 else 0
    choose r0_seq hr0_seq using fun s => actual_left_rays s 0
    obtain ⟨u₀, _, hu₀_col⟩ := nonpositive_Q r0_seq hr0_seq
    have hzero_iff (s d : ℕ) : a ((s + d) * (s + d) + s) = 0 ↔ s = u₀ d := by
      constructor
      · intro hz
        have hreq := actual_left_injective (hr0_seq s).1 (by omega : s ≤ 2 * (s + d))
          ((hr0_seq s).2.trans hz.symm)
        exact projection_inj_Y r0_seq hr0_seq s (u₀ d) (Or.inl (by have := hu₀_col d; omega))
      · rintro rfl
        have h1 := hu₀_col d
        have h2 := (hr0_seq (u₀ d)).2
        rwa [← h1]
    have hL_le_AB_base (x : ℕ) (hx_lt : x < i_b) (hne : x ≠ u₀ m) : L x ≤ A x + B x := by
      by_cases hL : x + m < r x
      · have hge1 : 1 ≤ a ((x + m) * (x + m) + x) := by
          by_contra! h
          exact hne ((hzero_iff x m).mp (by omega))
        obtain ⟨i, hi, hrel⟩ := earlier_Y r hr (x + m) x (by omega) hL hge1
        rcases hrel with hrow | hcol | hdiag
        · have hix : i < x := by rcases hi with h | ⟨_, h⟩ <;> omega
          have hA1 : A x = 1 := by dsimp [A]; rw [if_pos ⟨i, by omega, hrow⟩]
          have hL1 : L x = 1 := by dsimp [L]; rw [if_pos hL]
          omega
        · have heq_ib : i = i_b := projection_inj_Y r hr i i_b (Or.inl (by omega))
          subst heq_ib; rcases hi with h | ⟨h, _⟩ <;> omega
        · have hri_lt : r i < x + m := by rcases hi with h | ⟨h, _⟩ <;> omega
          have hB1 : B x = 1 := by dsimp [B]; rw [if_pos ⟨i, by omega, by omega⟩]
          have hL1 : L x = 1 := by dsimp [L]; rw [if_pos hL]
          omega
      · have hL0 : L x = 0 := by dsimp [L]; rw [if_neg hL]
        omega
    have hA0 : A x₀ = 0 := by
      dsimp [A]; rw [if_neg]; rintro ⟨i, hL, hrow⟩
      have := hbefore i (by omega); omega
    have hB0 : B x₀ = 0 := by
      dsimp [B]; rw [if_neg]; rintro ⟨i, hL, hdiag⟩
      have := hbefore i (by omega); omega
    have hx0_eq_u0 : x₀ = u₀ m := by
      by_contra hne
      have h := hL_le_AB_base x₀ hx0_lt hne
      have hL0 : L x₀ = 1 := by dsimp [L]; rw [if_pos hover]
      omega
    have hL_le_AB (x : ℕ) (hx1 : x₀ < x) (hx2 : x < i_b) : L x ≤ A x + B x :=
      hL_le_AB_base x hx2 (by omega)
    let Q (z : ℕ) : ℤ := ∑ x ∈ Icc x₀ z, ((L x : ℤ) - (A x : ℤ) - (B x : ℤ))
    have hQ0 : Q x₀ = 1 := by
      dsimp [Q]; rw [Icc_self, sum_singleton]
      have hL0 : L x₀ = 1 := by dsimp [L]; rw [if_pos hover]
      rw [hL0, hA0, hB0]; norm_num
    have hQ_anti (z : ℕ) (hz1 : x₀ ≤ z) (hz2 : z + 1 < i_b) : Q (z + 1) ≤ Q z := by
      dsimp [Q]
      have hset : Icc x₀ (z + 1) = insert (z + 1) (Icc x₀ z) := by
        ext u; simp only [mem_Icc, mem_insert]; omega
      rw [hset, sum_insert (by simp)]
      have hstep := hL_le_AB (z + 1) (by omega) hz2
      omega
    have hQ_le_one (z : ℕ) (hz1 : x₀ ≤ z) (hz2 : z < i_b) : Q z ≤ 1 := by
      induction z, hz1 using Nat.le_induction with
      | base => linarith [hQ0]
      | succ z hz ih =>
        exact (hQ_anti z hz hz2).trans (ih (by omega))
    have hQ_le_neg_one (z : ℕ) (hz1 : x₀ + 108 ≤ z) (hz2 : z < i_b) : Q z ≤ -1 := by
      have hbase : Q (x₀ + 108) ≤ -1 := by
        have hloss := lost_slot_ge_two_108 r hr m i_b x₀ hib hbefore hover (by omega)
        have hset : Icc x₀ (x₀ + 108) = insert x₀ ((Icc 1 108).image (fun t => x₀ + t)) := by
          ext u; simp only [mem_Icc, mem_insert, mem_image]
          constructor
          · intro ⟨h1, h2⟩
            rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨u - x₀, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨t, ⟨h1, h2⟩, rfl⟩) <;> omega
        dsimp [Q]
        rw [hset, sum_insert (by simp), sum_image (by intro a _ b _ h; dsimp at h; omega)]
        have hL0 : L x₀ = 1 := by dsimp [L]; rw [if_pos hover]
        have hsum_neg : ∑ t ∈ Icc 1 108, ((L (x₀ + t) : ℤ) - (A (x₀ + t) : ℤ) - (B (x₀ + t) : ℤ)) =
            - ((∑ t ∈ Icc 1 108, (A (x₀ + t) + B (x₀ + t) - L (x₀ + t)) : ℕ) : ℤ) := by
          rw [Nat.cast_sum, ← sum_neg_distrib]
          apply sum_congr rfl
          intro t ht
          have h1 := (mem_Icc.mp ht).1
          have h2 := (mem_Icc.mp ht).2
          have hle := hL_le_AB (x₀ + t) (by omega) (by omega)
          omega
        rw [hsum_neg, hL0, hA0, hB0]
        have hloss' : 2 ≤ ∑ t ∈ Icc 1 108, (A (x₀ + t) + B (x₀ + t) - L (x₀ + t)) := hloss
        omega
      induction z, hz1 using Nat.le_induction with
      | base => exact hbase
      | succ z hz ih =>
        exact (hQ_anti z (by omega) hz2).trans (ih (by omega))
    have hsumQ_ub : ∑ z ∈ Ico x₀ i_b, Q z ≤ 216 - ((i_b - x₀ : ℕ) : ℤ) := by
      by_cases hshort : i_b ≤ x₀ + 108
      · have h1 : ∑ z ∈ Ico x₀ i_b, Q z ≤ ∑ _z ∈ Ico x₀ i_b, (1 : ℤ) :=
          sum_le_sum (fun z hz => hQ_le_one z (mem_Ico.mp hz).1 (mem_Ico.mp hz).2)
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h1
        omega
      · have hpart : Ico x₀ i_b = Ico x₀ (x₀ + 108) ∪ Ico (x₀ + 108) i_b := by
          ext z; simp only [mem_Ico, mem_union]; omega
        have hdisj : Disjoint (Ico x₀ (x₀ + 108)) (Ico (x₀ + 108) i_b) := by
          rw [disjoint_left]; intro z h1 h2; simp only [mem_Ico] at h1 h2; omega
        rw [hpart, sum_union hdisj]
        have h1 : ∑ z ∈ Ico x₀ (x₀ + 108), Q z ≤ ∑ _z ∈ Ico x₀ (x₀ + 108), (1 : ℤ) :=
          sum_le_sum (fun z hz => hQ_le_one z (mem_Ico.mp hz).1 (by have := (mem_Ico.mp hz).2; omega))
        have h2 : ∑ z ∈ Ico (x₀ + 108) i_b, Q z ≤ ∑ _z ∈ Ico (x₀ + 108) i_b, (-1 : ℤ) :=
          sum_le_sum (fun z hz => hQ_le_neg_one z (mem_Ico.mp hz).1 (mem_Ico.mp hz).2)
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h1
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
        omega
    have hsumQ_swap : ∑ z ∈ Ico x₀ i_b, Q z =
        ∑ x ∈ Ico x₀ i_b, ((L x : ℤ) - (A x : ℤ) - (B x : ℤ)) * ((i_b - x : ℕ) : ℤ) := by
      dsimp [Q]
      have h1 : ∑ z ∈ Ico x₀ i_b, ∑ x ∈ Icc x₀ z, ((L x : ℤ) - (A x : ℤ) - (B x : ℤ)) =
          ∑ z ∈ Ico x₀ i_b, ∑ x ∈ Ico x₀ i_b, if x ≤ z then ((L x : ℤ) - (A x : ℤ) - (B x : ℤ)) else 0 := by
        apply sum_congr rfl; intro z hz
        rw [← sum_filter]
        apply sum_congr _ (fun _ _ => rfl)
        ext x; simp only [mem_Icc, mem_filter, mem_Ico]
        have := (mem_Ico.mp hz).2; omega
      rw [h1, sum_comm]
      apply sum_congr rfl; intro x hx
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard : ((Ico x₀ i_b).filter (fun z => x ≤ z)).card = i_b - x := by
        have hset : (Ico x₀ i_b).filter (fun z => x ≤ z) = Ico x i_b := by
          ext z; simp only [mem_filter, mem_Ico]
          have := (mem_Ico.mp hx).1; omega
        rw [hset, Nat.card_Ico]
      rw [hcard]; ring
    have hS_sub : S ⊆ Ico x₀ i_b := by
      intro i hi
      exact mem_Ico.mpr ⟨S.min'_le i hi, mem_range.mp (mem_filter.mp hi).1⟩
    have hL_sum : ∑ x ∈ Ico x₀ i_b, (L x : ℤ) * ((i_b - x : ℕ) : ℤ) =
        ∑ i ∈ S, ((i_b - i : ℕ) : ℤ) := by
      have hset : (Ico x₀ i_b).filter (fun x => x + m < r x) = S := by
        ext x; simp only [mem_filter, mem_Ico, S, mem_range]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h2, h3⟩
        · rintro ⟨h2, h3⟩
          have hmem : x ∈ S := mem_filter.mpr ⟨mem_range.mpr h2, h3⟩
          exact ⟨⟨S.min'_le x hmem, h2⟩, h3⟩
      rw [← hset, sum_filter]
      apply sum_congr rfl; intro x _; dsimp [L]; split_ifs <;> ring
    have hA_sum : ∑ x ∈ Ico x₀ i_b, (A x : ℤ) * ((i_b - x : ℕ) : ℤ) =
        ∑ i ∈ S, ((i_b - (r i - m) : ℕ) : ℤ) := by
      let f (i : ℕ) := r i - m
      have hinj : Set.InjOn f (S : Set ℕ) := by
        intro i₁ hi₁ i₂ hi₂ heq
        have h1 := (mem_filter.mp hi₁).2
        have h2 := (mem_filter.mp hi₂).2
        exact row_inj_Y r hr (by dsimp [f] at heq; omega)
      have hA_set : (Ico x₀ i_b).filter (fun x => ∃ i, i + m < r i ∧ r i = x + m) =
          (S.filter (fun i => f i < i_b)).image f := by
        ext x; simp only [mem_filter, mem_Ico, mem_image, S, mem_range]
        constructor
        · rintro ⟨⟨_, hx2⟩, i, hL, hrow⟩
          exact ⟨i, ⟨⟨by omega, hL⟩, by dsimp [f]; omega⟩, by dsimp [f]; omega⟩
        · rintro ⟨i, ⟨⟨_, hL⟩, hf⟩, rfl⟩
          have hix : x₀ ≤ i := S.min'_le i (mem_filter.mpr ⟨mem_range.mpr (by dsimp [f] at hf; omega), hL⟩)
          exact ⟨⟨by dsimp [f]; omega, hf⟩, i, hL, by dsimp [f]; omega⟩
      have h1 : ∑ x ∈ Ico x₀ i_b, (A x : ℤ) * ((i_b - x : ℕ) : ℤ) =
          ∑ x ∈ (Ico x₀ i_b).filter (fun x => ∃ i, i + m < r i ∧ r i = x + m), ((i_b - x : ℕ) : ℤ) := by
        rw [sum_filter]; apply sum_congr rfl; intro x _; dsimp [A]; split_ifs <;> ring
      rw [h1, hA_set, sum_image (fun i₁ hi₁ i₂ hi₂ h => hinj (mem_filter.mp hi₁).1 (mem_filter.mp hi₂).1 h)]
      rw [sum_filter]
      apply sum_congr rfl; intro i _
      split_ifs with hlt
      · rfl
      · have : i_b - f i = 0 := by omega
        rw [this]; rfl
    have hB_sum : ∑ x ∈ Ico x₀ i_b, (B x : ℤ) * ((i_b - x : ℕ) : ℤ) =
        ∑ i ∈ S, ((i_b - (2 * r i - 2 * m - i) : ℕ) : ℤ) := by
      let g (i : ℕ) := 2 * r i - 2 * m - i
      have hinj : Set.InjOn g (S : Set ℕ) := by
        intro i₁ hi₁ i₂ hi₂ heq
        have h1 := (mem_filter.mp hi₁).2
        have h2 := (mem_filter.mp hi₂).2
        exact projection_inj_Y r hr i₁ i₂ (Or.inr (by dsimp [g] at heq; omega))
      have hB_set : (Ico x₀ i_b).filter (fun x => ∃ i, i + m < r i ∧ 2 * r i = x + 2 * m + i) =
          (S.filter (fun i => g i < i_b)).image g := by
        ext x; simp only [mem_filter, mem_Ico, mem_image, S, mem_range]
        constructor
        · rintro ⟨⟨_, hx2⟩, i, hL, hdiag⟩
          exact ⟨i, ⟨⟨by omega, hL⟩, by dsimp [g]; omega⟩, by dsimp [g]; omega⟩
        · rintro ⟨i, ⟨⟨_, hL⟩, hg⟩, rfl⟩
          have hix : x₀ ≤ i := S.min'_le i (mem_filter.mpr ⟨mem_range.mpr (by dsimp [g] at hg; omega), hL⟩)
          exact ⟨⟨by dsimp [g]; omega, hg⟩, i, hL, by dsimp [g]; omega⟩
      have h1 : ∑ x ∈ Ico x₀ i_b, (B x : ℤ) * ((i_b - x : ℕ) : ℤ) =
          ∑ x ∈ (Ico x₀ i_b).filter (fun x => ∃ i, i + m < r i ∧ 2 * r i = x + 2 * m + i), ((i_b - x : ℕ) : ℤ) := by
        rw [sum_filter]; apply sum_congr rfl; intro x _; dsimp [B]; split_ifs <;> ring
      rw [h1, hB_set, sum_image (fun i₁ hi₁ i₂ hi₂ h => hinj (mem_filter.mp hi₁).1 (mem_filter.mp hi₂).1 h)]
      rw [sum_filter]
      apply sum_congr rfl; intro i _
      split_ifs with hlt
      · rfl
      · have : i_b - g i = 0 := by omega
        rw [this]; rfl
    have hsumQ_eq_M : ((∑ z ∈ Ico x₀ i_b, Q z : ℤ) : ℝ) =
        ∑ i ∈ S, M_val ((i_b - i : ℕ) : ℝ) ((r i - (i + m) : ℕ) : ℝ) := by
      have hZ : ∑ z ∈ Ico x₀ i_b, Q z =
          ∑ i ∈ S, (((i_b - i : ℕ) : ℤ) - ((i_b - (r i - m) : ℕ) : ℤ) - ((i_b - (2 * r i - 2 * m - i) : ℕ) : ℤ)) := by
        rw [hsumQ_swap]
        have hdist : ∑ x ∈ Ico x₀ i_b, ((L x : ℤ) - (A x : ℤ) - (B x : ℤ)) * ((i_b - x : ℕ) : ℤ) =
            (∑ x ∈ Ico x₀ i_b, (L x : ℤ) * ((i_b - x : ℕ) : ℤ)) -
            (∑ x ∈ Ico x₀ i_b, (A x : ℤ) * ((i_b - x : ℕ) : ℤ)) -
            (∑ x ∈ Ico x₀ i_b, (B x : ℤ) * ((i_b - x : ℕ) : ℤ)) := by
          simp only [sub_mul, sum_sub_distrib]
        rw [hdist, hL_sum, hA_sum, hB_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      rw [hZ]
      push_cast
      apply sum_congr rfl
      intro i hi
      have hi_lt : i < i_b := mem_range.mp (mem_filter.mp hi).1
      have hi_L : i + m < r i := (mem_filter.mp hi).2
      unfold M_val
      have hA_max : ((i_b - (r i - m) : ℕ) : ℝ) =
          max 0 (((i_b - i : ℕ) : ℝ) - ((r i - (i + m) : ℕ) : ℝ)) := by
        by_cases h : r i - m ≤ i_b
        · rw [max_eq_right]
          · have h1 : (i_b - (r i - m) : ℕ) + (r i - (i + m) : ℕ) = i_b - i := by omega
            have h1R : ((i_b - (r i - m) : ℕ) : ℝ) + ((r i - (i + m) : ℕ) : ℝ) = ((i_b - i : ℕ) : ℝ) := by
              exact_mod_cast h1
            linarith
          · have h1 : r i - (i + m) ≤ i_b - i := by omega
            have h1R : ((r i - (i + m) : ℕ) : ℝ) ≤ ((i_b - i : ℕ) : ℝ) := by exact_mod_cast h1
            linarith
        · have h0 : i_b - (r i - m) = 0 := by omega
          rw [h0, Nat.cast_zero, max_eq_left]
          have h1 : i_b - i ≤ r i - (i + m) := by omega
          have h1R : ((i_b - i : ℕ) : ℝ) ≤ ((r i - (i + m) : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
      have hB_max : ((i_b - (2 * r i - 2 * m - i) : ℕ) : ℝ) =
          max 0 (((i_b - i : ℕ) : ℝ) - 2 * ((r i - (i + m) : ℕ) : ℝ)) := by
        by_cases h : 2 * r i - 2 * m - i ≤ i_b
        · rw [max_eq_right]
          · have h1 : (i_b - (2 * r i - 2 * m - i) : ℕ) + 2 * (r i - (i + m) : ℕ) = i_b - i := by omega
            have h1R : ((i_b - (2 * r i - 2 * m - i) : ℕ) : ℝ) + 2 * ((r i - (i + m) : ℕ) : ℝ) =
                ((i_b - i : ℕ) : ℝ) := by exact_mod_cast h1
            linarith
          · have h1 : 2 * (r i - (i + m)) ≤ i_b - i := by omega
            have h1R : 2 * ((r i - (i + m) : ℕ) : ℝ) ≤ ((i_b - i : ℕ) : ℝ) := by exact_mod_cast h1
            linarith
        · have h0 : i_b - (2 * r i - 2 * m - i) = 0 := by omega
          rw [h0, Nat.cast_zero, max_eq_left]
          have h1 : i_b - i ≤ 2 * (r i - (i + m)) := by omega
          have h1R : ((i_b - i : ℕ) : ℝ) ≤ 2 * ((r i - (i + m) : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
      rw [hA_max, hB_max]
    have hScard : S.card ≤ i_b - x₀ := by
      calc S.card ≤ (Ico x₀ i_b).card := card_le_card hS_sub
        _ = i_b - x₀ := Nat.card_Ico _ _
    have hsumQ_ubR : ((∑ z ∈ Ico x₀ i_b, Q z : ℤ) : ℝ) ≤ 216 - ((i_b - x₀ : ℕ) : ℝ) := by
      exact_mod_cast hsumQ_ub
    have hScardR : (S.card : ℝ) ≤ ((i_b - x₀ : ℕ) : ℝ) := by exact_mod_cast hScard
    linarith [hsumQ_eq_M, hsumQ_ubR, hScardR]
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    rw [hSne]; norm_num

end Sec_Kernel108

section Sec_Elem

private noncomputable def s2 : ℝ := Real.sqrt 2
private noncomputable def u0 : ℝ := s2 - 1
private noncomputable def v0 : ℝ := 2 - s2

private lemma s2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma s2_pos : 0 < s2 := by unfold s2; positivity
private lemma s2_gt : (7 : ℝ) / 5 < s2 := sqrt_bounds_Q.1
private lemma s2_lt : s2 < 3 / 2 := sqrt_bounds_Q.2
private lemma u0_pos : 0 < u0 := by unfold u0; linarith [s2_gt]
private lemma v0_pos : 0 < v0 := by unfold v0; linarith [s2_lt]
private lemma u0_lt_one : u0 < 1 := by unfold u0; linarith [s2_lt]
private lemma v0_lt_one : v0 < 1 := by unfold v0; linarith [s2_gt]
private lemma u0_add_v0 : u0 + v0 = 1 := by unfold u0 v0; ring
private lemma v0_eq_s2_mul_u0 : v0 = s2 * u0 := by
  unfold u0 v0; nlinarith [s2_sq]
private lemma u0_sq_eq : u0 ^ 2 = 3 - 2 * s2 := by
  unfold u0; linear_combination s2_sq
private lemma v0_sq_eq : v0 ^ 2 = 6 - 4 * s2 := by
  unfold v0; linear_combination s2_sq
private lemma quad_cancel_1 : (v0 ^ 2 + u0 ^ 2 - 1) / (2 * s2) + u0 ^ 2 / 2 + v0 ^ 2 / 4 = 0 := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  field_simp [hs]
  unfold u0 v0
  nlinarith [s2_sq]
private lemma quad_cancel_2 : u0 ^ 2 / (2 * s2) + v0 ^ 2 / 4 - v0 / 4 = 0 := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  field_simp [hs]
  unfold u0 v0
  nlinarith [s2_sq]
private lemma quad_cancel_3 : 1 / (2 * s2) + v0 / 4 = 1 / 2 := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  field_simp [hs]
  unfold v0
  nlinarith [s2_sq]

private def tri (a b : ℝ) : ℝ := max 0 a + max 0 b - max 0 (a + b)

private lemma tri_nonneg (a b : ℝ) : 0 ≤ tri a b := by
  unfold tri
  rcases le_total 0 (a + b) with h | h
  · rw [max_eq_right h]; linarith [le_max_right (0 : ℝ) a, le_max_right (0 : ℝ) b]
  · rw [max_eq_left h]; linarith [le_max_left (0 : ℝ) a, le_max_left (0 : ℝ) b]

private lemma tri_zero_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) : tri a b = 0 := by
  unfold tri
  have hab : a + b ≤ 0 := by linarith
  simp [max_eq_left ha, max_eq_left hb, max_eq_left hab]

private lemma tri_zero_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : tri a b = 0 := by
  unfold tri
  have hab : 0 ≤ a + b := by linarith
  simp [max_eq_right ha, max_eq_right hb, max_eq_right hab]

private lemma tri_le_height (a b x y t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    tri (a * t - x) (b * t - y) ≤ |b * x - a * y| / (a + b) := by
  have hab : 0 < a + b := by linarith
  rw [le_div_iff₀ hab]
  unfold tri
  rcases le_total 0 (a * t - x) with h1 | h1 <;>
    rcases le_total 0 (b * t - y) with h2 | h2 <;>
    rcases le_total 0 ((a * t - x) + (b * t - y)) with h3 | h3
  · rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; linarith
  · rw [max_eq_right h1, max_eq_right h2, max_eq_left h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; nlinarith
  · rw [max_eq_right h1, max_eq_left h2, max_eq_right h3]
    have h4 : (a + b) * (-(b * t - y)) ≤ a * y - b * x := by nlinarith
    have h5 : a * y - b * x ≤ |b * x - a * y| := by
      rw [← abs_neg, neg_sub]; exact le_abs_self _
    linarith
  · rw [max_eq_right h1, max_eq_left h2, max_eq_left h3]
    have h4 : (a + b) * (a * t - x) ≤ a * y - b * x := by nlinarith
    have h5 : a * y - b * x ≤ |b * x - a * y| := by
      rw [← abs_neg, neg_sub]; exact le_abs_self _
    linarith
  · rw [max_eq_left h1, max_eq_right h2, max_eq_right h3]
    have h4 : (a + b) * (-(a * t - x)) ≤ b * x - a * y := by nlinarith
    linarith [le_abs_self (b * x - a * y)]
  · rw [max_eq_left h1, max_eq_right h2, max_eq_left h3]
    have h4 : (a + b) * (b * t - y) ≤ b * x - a * y := by nlinarith
    linarith [le_abs_self (b * x - a * y)]
  · rw [max_eq_left h1, max_eq_left h2, max_eq_right h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; nlinarith
  · rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; linarith

private lemma tri_support_zero {a b x y t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : t ≤ min (x / a) (y / b) ∨ max (x / a) (y / b) ≤ t) :
    tri (a * t - x) (b * t - y) = 0 := by
  rcases h with hle | hge
  · have h1 : a * t ≤ x := (le_div_iff₀ ha).mp (hle.trans (min_le_left _ _)) |> fun h => by linarith
    have h2 : b * t ≤ y := (le_div_iff₀ hb).mp (hle.trans (min_le_right _ _)) |> fun h => by linarith
    exact tri_zero_of_nonpos (by linarith) (by linarith)
  · have h1 : x ≤ a * t := (div_le_iff₀ ha).mp ((le_max_left _ _).trans hge) |> fun h => by linarith
    have h2 : y ≤ b * t := (div_le_iff₀ hb).mp ((le_max_right _ _).trans hge) |> fun h => by linarith
    exact tri_zero_of_nonneg (by linarith) (by linarith)

private lemma grid_sum_tri_le (a b x y δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ k ∈ range M, tri (a * (k * δ) - x) (b * (k * δ) - y) ≤
      (b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b) := by
  let L := min (x / a) (y / b)
  let R := max (x / a) (y / b)
  have hRL : R - L = |b * x - a * y| / (a * b) := by
    dsimp [L, R]
    rw [max_sub_min_eq_abs, abs_sub_comm]
    have h1 : x / a - y / b = (b * x - a * y) / (a * b) := by field_simp [ha.ne', hb.ne']
    rw [h1, abs_div, abs_of_pos (mul_pos ha hb)]
  let P (k : ℕ) : Prop := L < (k : ℝ) * δ ∧ (k : ℝ) * δ < R
  let S := (range M).filter P
  have hsum_eq : ∑ k ∈ range M, tri (a * (k * δ) - x) (b * (k * δ) - y) =
      ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y) := by
    rw [← sum_subset (filter_subset P (range M))]
    intro k hk hnot
    have hout : (k : ℝ) * δ ≤ L ∨ R ≤ (k : ℝ) * δ := by
      have hnp : ¬ (L < (k : ℝ) * δ ∧ (k : ℝ) * δ < R) := fun hp => hnot (mem_filter.mpr ⟨hk, hp⟩)
      push Not at hnp
      rcases le_or_gt ((k : ℝ) * δ) L with hle | hgt
      · exact Or.inl hle
      · exact Or.inr (hnp hgt)
    exact tri_support_zero ha hb hout
  have hcard : (S.card : ℝ) ≤ (R - L) / δ + 1 := by
    by_cases hne : S.Nonempty
    · let kmin := S.min' hne
      let kmax := S.max' hne
      have hmin_mem : kmin ∈ S := min'_mem S hne
      have hmax_mem : kmax ∈ S := max'_mem S hne
      have hsub : S ⊆ Icc kmin kmax := fun k hk =>
        mem_Icc.mpr ⟨min'_le S k hk, le_max' S k hk⟩
      have hcle : S.card ≤ kmax - kmin + 1 := by
        have := card_le_card hsub
        rw [Nat.card_Icc] at this
        have : kmin ≤ kmax := min'_le S kmax hmax_mem
        omega
      have hmin_p := (mem_filter.mp hmin_mem).2
      have hmax_p := (mem_filter.mp hmax_mem).2
      have hdiff : ((kmax - kmin : ℕ) : ℝ) * δ < R - L := by
        have hk : kmin ≤ kmax := min'_le S kmax hmax_mem
        rw [Nat.cast_sub hk]
        linarith [hmin_p.1, hmax_p.2]
      have hdiv : ((kmax - kmin : ℕ) : ℝ) ≤ (R - L) / δ :=
        le_of_lt ((lt_div_iff₀ hδ).mpr hdiff)
      have hcR : (S.card : ℝ) ≤ ((kmax - kmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcle
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
      have : 0 ≤ (R - L) / δ := div_nonneg (by rw [hRL]; positivity) hδ.le
      linarith
  have hbound : ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y) ≤
      (S.card : ℝ) * (|b * x - a * y| / (a + b)) := by
    calc ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y)
        ≤ ∑ _k ∈ S, (|b * x - a * y| / (a + b)) :=
          sum_le_sum (fun k _ => tri_le_height a b x y (k * δ) ha hb)
      _ = (S.card : ℝ) * (|b * x - a * y| / (a + b)) := by
          rw [sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  have hH_nn : 0 ≤ |b * x - a * y| / (a + b) := by positivity
  have h1 : δ * ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y) ≤
      δ * ((R - L) / δ + 1) * (|b * x - a * y| / (a + b)) := by
    have := mul_le_mul_of_nonneg_right hcard hH_nn
    have := hbound.trans this
    have := mul_le_mul_of_nonneg_left this hδ.le
    linarith
  have h2 : δ * ((R - L) / δ + 1) * (|b * x - a * y| / (a + b)) =
      (b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b) := by
    rw [hRL]
    have hab : a * b ≠ 0 := (mul_pos ha hb).ne'
    have hsum : a + b ≠ 0 := (by linarith : 0 < a + b).ne'
    have hsq : |b * x - a * y| * |b * x - a * y| = (b * x - a * y) ^ 2 := by
      rw [← sq, sq_abs]
    field_simp [hδ.ne', hab, hsum]
    nlinarith [hsq]
  linarith

private lemma norm_sqrt2_half_int (a b E : ℤ) :
    (1 : ℝ) / (2 * |2 * (a : ℝ) - (2 * b - 2 * E + 1) * s2|) ≤
      |((a : ℝ) + (b : ℝ) * s2) - ((E : ℝ) - 1 / 2) * s2| := by
  let p : ℤ := 2 * a
  let q : ℤ := 2 * b - 2 * E + 1
  have hnorm_int : 2 ≤ |p ^ 2 - 2 * q ^ 2| := by
    have hp4 : p ^ 2 % 4 = 0 := by
      have : p ^ 2 = 4 * a ^ 2 := by dsimp [p]; ring
      omega
    have hq4 : (2 * q ^ 2) % 4 = 2 := by
      have : 2 * q ^ 2 = 4 * (2 * (b - E) ^ 2 + 2 * (b - E)) + 2 := by dsimp [q]; ring
      omega
    have hmod : (p ^ 2 - 2 * q ^ 2) % 4 = 2 := by omega
    by_contra! hlt
    have h1 : p ^ 2 - 2 * q ^ 2 = -1 ∨ p ^ 2 - 2 * q ^ 2 = 0 ∨ p ^ 2 - 2 * q ^ 2 = 1 := by
      have := abs_lt.mp hlt; omega
    rcases h1 with h | h | h <;> omega
  have hnorm_real : (2 : ℝ) ≤ |((p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2)| := by
    exact_mod_cast hnorm_int
  have hfac : ((p : ℝ) + (q : ℝ) * s2) * ((p : ℝ) - (q : ℝ) * s2) =
      (p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 := by
    linear_combination -(q : ℝ) ^ 2 * s2_sq
  have habs_prod : |(p : ℝ) + (q : ℝ) * s2| * |(p : ℝ) - (q : ℝ) * s2| =
      |(p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2| := by
    rw [← abs_mul, hfac]
  have hconj_pos : 0 < |(p : ℝ) - (q : ℝ) * s2| := by
    by_contra! hle
    have h0 : |(p : ℝ) - (q : ℝ) * s2| = 0 := le_antisymm hle (abs_nonneg _)
    rw [h0, mul_zero] at habs_prod
    linarith
  have hrew : ((a : ℝ) + (b : ℝ) * s2) - ((E : ℝ) - 1 / 2) * s2 =
      ((p : ℝ) + (q : ℝ) * s2) / 2 := by
    dsimp [p, q]; push_cast; ring
  have hconj_eq : 2 * (a : ℝ) - (2 * (b : ℝ) - 2 * (E : ℝ) + 1) * s2 =
      (p : ℝ) - (q : ℝ) * s2 := by
    dsimp [p, q]; push_cast; ring
  rw [hrew, hconj_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  nlinarith [habs_prod, hnorm_real]

private noncomputable def FJ (z : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊z⌋₊, (z - (k : ℝ))

private lemma FJ_approx {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ FJ z - (z ^ 2 / 2 - z / 2) ∧ FJ z - (z ^ 2 / 2 - z / 2) ≤ 1 / 8 := by
  let m := ⌊z⌋₊
  let f := z - (m : ℝ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Nat.floor_le hz)
  have hf1 : f < 1 := by
    have := Nat.lt_floor_add_one z
    dsimp [f, m]; linarith
  have hsum : FJ z = (m : ℝ) * z - (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    unfold FJ
    change ∑ k ∈ Icc 1 m, (z - (k : ℝ)) = _
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have htri : ∑ k ∈ Icc 1 m, (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      clear hf0 hf1
      induction m with
      | zero => simp
      | succ n ih =>
        have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp), ih]
        push_cast; ring
    rw [htri]
  have hdiff : FJ z - (z ^ 2 / 2 - z / 2) = f * (1 - f) / 2 := by
    rw [hsum]
    have hz' : z = (m : ℝ) + f := by dsimp [f]; ring
    rw [hz']; ring
  rw [hdiff]
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (f - 1 / 2)]

private lemma FJ_eq_sum_range {z : ℝ} (hz : 0 ≤ z) {N : ℕ} (hN : ⌊z⌋₊ < N) :
    FJ z = ∑ k ∈ Ico 1 N, max 0 (z - (k : ℝ)) := by
  unfold FJ
  have hsub : Icc 1 ⌊z⌋₊ ⊆ Ico 1 N := by
    intro k hk; simp only [mem_Icc, mem_Ico] at hk ⊢; omega
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro k hk
    have hkle : (k : ℝ) ≤ z := by
      have h1 : (k : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast (mem_Icc.mp hk).2
      exact h1.trans (Nat.floor_le hz)
    exact (max_eq_right (sub_nonneg.mpr hkle)).symm
  · intro k hk hnot
    have hkgt : ⌊z⌋₊ < k := by
      simp only [mem_Ico, mem_Icc] at hk hnot; omega
    have hkz : z < (k : ℝ) := by
      have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkgt
      linarith [Nat.lt_floor_add_one z]
    exact max_eq_left (sub_nonpos.mpr hkz.le)


end Sec_Elem

section Sec_Hsum

private noncomputable def Hsum (P : ℕ → Prop) (t : ℝ) : ℝ :=
  ∑ x ∈ (range (⌊t⌋₊ + 1)).filter P, (t - (x : ℝ))

private lemma filter_congr_dec {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    @Finset.filter α P (Classical.decPred P) s = s.filter P := by
  ext x; simp

private lemma Hsum_eq_sum_range_max (P : ℕ → Prop) [DecidablePred P] {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : ⌊t⌋₊ < N) :
    Hsum P t = ∑ x ∈ (range N).filter P, max 0 (t - (x : ℝ)) := by
  unfold Hsum
  rw [filter_congr_dec]
  have hsub : (range (⌊t⌋₊ + 1)).filter P ⊆ (range N).filter P :=
    filter_subset_filter P (range_mono (by omega))
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro x hx
    have hxle : (x : ℝ) ≤ t := by
      have h1 : x ≤ ⌊t⌋₊ := by have := mem_range.mp (mem_filter.mp hx).1; omega
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le ht)
    exact (max_eq_right (sub_nonneg.mpr hxle)).symm
  · intro x hx hnot
    have hxgt : ⌊t⌋₊ < x := by
      have hxP := (mem_filter.mp hx).2
      simp only [mem_filter, mem_range, hxP, and_true] at hnot
      omega
    have hxt : t < (x : ℝ) := by
      have h1 : (⌊t⌋₊ : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hxgt
      linarith [Nat.lt_floor_add_one t]
    exact max_eq_left (sub_nonpos.mpr hxt.le)

private lemma Hsum_nat (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Hsum P (n : ℝ) = ∑ x ∈ (range n).filter P, ((n - x : ℕ) : ℝ) := by
  unfold Hsum
  rw [Nat.floor_natCast, filter_congr_dec]
  have hsub : (range n).filter P ⊆ (range (n + 1)).filter P :=
    filter_subset_filter P (range_mono (by omega))
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro x hx
    have hxn : x < n := mem_range.mp (mem_filter.mp hx).1
    rw [Nat.cast_sub hxn.le]
  · intro x hx hnot
    have hxn : x = n := by
      have h1 := mem_range.mp (mem_filter.mp hx).1
      have h2 := (mem_filter.mp hx).2
      simp only [mem_filter, mem_range, h2, and_true] at hnot
      omega
    subst hxn; simp

private lemma Hsum_interp (P : ℕ → Prop) [DecidablePred P] {t : ℝ} (_ht : 0 ≤ t) :
    Hsum P t = Hsum P (⌊t⌋₊ : ℝ) + (t - (⌊t⌋₊ : ℝ)) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) := by
  unfold Hsum
  rw [Nat.floor_natCast, filter_congr_dec]
  have hsplit : ∀ x ∈ (range (⌊t⌋₊ + 1)).filter P,
      (t - (x : ℝ)) = ((⌊t⌋₊ : ℝ) - (x : ℝ)) + (t - (⌊t⌋₊ : ℝ)) := fun x _ => by ring
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm]

private lemma Hsum_subgradient (P : ℕ → Prop) [DecidablePred P] {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    Hsum P t + (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) * (x - t) ≤ Hsum P x := by
  let N := max ⌊t⌋₊ ⌊x⌋₊ + 1
  rw [Hsum_eq_sum_range_max P ht (N := N) (by dsimp [N]; omega),
      Hsum_eq_sum_range_max P hx (N := N) (by dsimp [N]; omega)]
  have hcard : (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) * (x - t) =
      ∑ k ∈ (range N).filter P, if k ≤ ⌊t⌋₊ then (x - t) else 0 := by
    rw [← sum_filter]
    have heq : ((range N).filter P).filter (fun k => k ≤ ⌊t⌋₊) = (range (⌊t⌋₊ + 1)).filter P := by
      ext k; simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hP⟩, hk⟩; exact ⟨by omega, hP⟩
      · rintro ⟨hk, hP⟩; exact ⟨⟨by omega, hP⟩, by omega⟩
    rw [heq, sum_const, nsmul_eq_mul]
  rw [hcard, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  by_cases hk : k ≤ ⌊t⌋₊
  · rw [if_pos hk]
    have hkt : (k : ℝ) ≤ t := (Nat.cast_le.mpr hk).trans (Nat.floor_le ht)
    rw [max_eq_right (sub_nonneg.mpr hkt)]
    linarith [le_max_right (0 : ℝ) (x - (k : ℝ))]
  · rw [if_neg hk, add_zero]
    have htk : t < (k : ℝ) := by
      have : (⌊t⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show ⌊t⌋₊ + 1 ≤ k by omega)
      linarith [Nat.lt_floor_add_one t]
    rw [max_eq_left (sub_nonpos.mpr htk.le)]
    exact le_max_left 0 _

private lemma Hsum_shift_diff (P : ℕ → Prop) [DecidablePred P] {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) ≤ Hsum P (t + (d : ℝ)) - Hsum P t ∧
    Hsum P (t + (d : ℝ)) - Hsum P t ≤
      (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) + (d : ℝ) ^ 2 := by
  have htd : 0 ≤ t + (d : ℝ) := by positivity
  have hlo : (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) ≤ Hsum P (t + (d : ℝ)) - Hsum P t := by
    have := Hsum_subgradient P ht htd
    linarith
  have hhi : Hsum P (t + (d : ℝ)) - Hsum P t ≤
      (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) + (d : ℝ) ^ 2 := by
    have hsub := Hsum_subgradient P htd ht
    have hfl : ⌊t + (d : ℝ)⌋₊ = ⌊t⌋₊ + d := Nat.floor_add_natCast ht d
    have hcard_diff : ((range (⌊t⌋₊ + d + 1)).filter P).card ≤
        ((range (⌊t⌋₊ + 1)).filter P).card + d := by
      have hss : (range (⌊t⌋₊ + d + 1)).filter P ⊆
          (range (⌊t⌋₊ + 1)).filter P ∪ Ico (⌊t⌋₊ + 1) (⌊t⌋₊ + d + 1) := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
        have hklt := mem_range.mp hk1
        by_cases hle : k < ⌊t⌋₊ + 1
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hle, hk2⟩)
        · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, hklt⟩)
      have hc := (card_le_card hss).trans (card_union_le _ _)
      rw [Nat.card_Ico] at hc; omega
    have hcR : (((range (⌊t + (d : ℝ)⌋₊ + 1)).filter P).card : ℝ) ≤
        (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) + (d : ℝ) := by
      rw [hfl]; exact_mod_cast hcard_diff
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  exact ⟨hlo, hhi⟩

private lemma Hsum_nonneg (P : ℕ → Prop) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Hsum P t := by
  unfold Hsum
  apply sum_nonneg
  intro x hx
  have h1 : x ≤ ⌊t⌋₊ := by have := mem_range.mp (mem_filter.mp hx).1; omega
  linarith [(Nat.cast_le.mpr h1).trans (Nat.floor_le ht)]

private lemma Hsum_le_sq (P : ℕ → Prop) {t : ℝ} (ht : 0 ≤ t) : Hsum P t ≤ t * (t + 1) := by
  unfold Hsum
  calc ∑ x ∈ (range (⌊t⌋₊ + 1)).filter P, (t - (x : ℝ))
      ≤ ∑ _x ∈ (range (⌊t⌋₊ + 1)).filter P, t :=
        sum_le_sum (fun x _ => by linarith [Nat.cast_nonneg (α := ℝ) x])
    _ = (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) * t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) * t := by
        apply mul_le_mul_of_nonneg_right _ ht
        exact_mod_cast (card_filter_le _ _).trans (by rw [card_range])
    _ ≤ (t + 1) * t := by
        apply mul_le_mul_of_nonneg_right _ ht
        push_cast; linarith [Nat.floor_le ht]
    _ = t * (t + 1) := by ring

private lemma Hsum_nat_succ (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Hsum P ((n + 1 : ℕ) : ℝ) = Hsum P (n : ℝ) + (((range (n + 1)).filter P).card : ℝ) := by
  rw [Hsum_nat, Hsum_nat]
  have h1 : ∑ x ∈ (range (n + 1)).filter P, ((n + 1 - x : ℕ) : ℝ) =
      ∑ x ∈ (range (n + 1)).filter P, (((n - x : ℕ) : ℝ) + 1) := by
    apply sum_congr rfl
    intro x hx
    have hxn : x ≤ n := by have := mem_range.mp (mem_filter.mp hx).1; omega
    have hsub : n + 1 - x = (n - x) + 1 := by omega
    rw [hsub]; push_cast; ring
  rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hsub : (range n).filter P ⊆ (range (n + 1)).filter P :=
    filter_subset_filter P (range_mono (by omega))
  rw [← sum_subset hsub]
  intro x hx hnot
  have hxn : x = n := by
    have h1 := mem_range.mp (mem_filter.mp hx).1
    have h2 := (mem_filter.mp hx).2
    simp only [mem_filter, mem_range, h2, and_true] at hnot; omega
  subst hxn; simp

end Sec_Hsum

section Sec_Master


private lemma linear_contraction (f : ℝ → ℝ) (α ρ M B0 : ℝ)
    (hα : 0 ≤ α) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hαρ : α * ρ < 1) (_hM : 0 ≤ M) (hB0 : 0 ≤ B0)
    (hsmall : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |f t| ≤ B0)
    (hstep : ∀ t : ℝ, 1 ≤ t → |f t| ≤ α * |f (ρ * t)| + M * t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → |f t| ≤ K * (t + 1) := by
  let K := max B0 (max (α * B0 + M) (M / (1 - α * ρ)))
  have hK0 : 0 ≤ K := le_trans hB0 (le_max_left _ _)
  have hKB : B0 ≤ K := le_max_left _ _
  have hKs : α * B0 + M ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKrat : M / (1 - α * ρ) ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1m : 0 < 1 - α * ρ := by linarith
  have hKstep : α * ρ * K + M ≤ K := by
    have := (div_le_iff₀ h1m).mp hKrat
    linarith
  have hind : ∀ n : ℕ, ∀ t : ℝ, 1 ≤ t → t ≤ (1 / ρ) ^ n → |f t| ≤ K * t := by
    intro n
    induction n with
    | zero =>
      intro t ht1 htle
      have ht : t = 1 := by simp at htle; linarith
      subst ht; simpa using (hsmall 1 zero_le_one le_rfl).trans hKB
    | succ n ih =>
      intro t ht1 htle
      have hst := hstep t ht1
      by_cases hρt : 1 ≤ ρ * t
      · have hle_n : ρ * t ≤ (1 / ρ) ^ n := by
          rw [pow_succ] at htle
          have h1 : ρ * (1 / ρ) = 1 := mul_one_div_cancel hρ0.ne'
          have h2 : ρ * t ≤ ρ * ((1 / ρ) ^ n * (1 / ρ)) := mul_le_mul_of_nonneg_left htle hρ0.le
          have h3 : ρ * ((1 / ρ) ^ n * (1 / ρ)) = (1 / ρ) ^ n := by
            calc ρ * ((1 / ρ) ^ n * (1 / ρ)) = (1 / ρ) ^ n * (ρ * (1 / ρ)) := by ring
              _ = (1 / ρ) ^ n := by rw [h1, mul_one]
          linarith
        have hih := ih (ρ * t) hρt hle_n
        have hmul : α * |f (ρ * t)| ≤ α * (K * (ρ * t)) := mul_le_mul_of_nonneg_left hih hα
        have hcomb : α * (K * (ρ * t)) + M * t = (α * ρ * K + M) * t := by ring
        nlinarith [hst, hmul, hcomb, hKstep]
      · have hsm := hsmall (ρ * t) (mul_nonneg hρ0.le (by linarith)) (by linarith)
        have hmul : α * |f (ρ * t)| ≤ α * B0 := mul_le_mul_of_nonneg_left hsm hα
        have h1 : α * B0 + M * t ≤ (α * B0 + M) * t := by nlinarith [mul_nonneg hα hB0, ht1]
        nlinarith [hst, hmul, hKs, h1, ht1]
  refine ⟨K, hK0, fun t ht => ?_⟩
  by_cases ht1 : t ≤ 1
  · have := (hsmall t ht ht1).trans hKB
    nlinarith [hK0, ht]
  · push Not at ht1
    have hinv_gt : 1 < 1 / ρ := (one_lt_div hρ0).mpr hρ1
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t hinv_gt
    have hle := hind n t ht1.le hn.le
    nlinarith [hK0]

private lemma periodic_hinge_sum (U Y : ℕ → Prop) [DecidablePred U] [DecidablePred Y]
    (H d : ℕ) (hd : 0 < d) (s : ℕ → ℕ)
    (_hs_per : ∀ t, s (t % d) = s t) (hS_eq : ∑ t ∈ range d, s t = d)
    (hstep : ∀ x ≥ H, (if U (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) = s (x % d)) :
    ∃ (μ B : ℝ), 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t →
      |Hsum U (t + (d : ℝ)) + Hsum Y t - (t ^ 2 / 2 + μ * t)| ≤ B := by
  let g (k : ℕ) : ℝ :=
    (((range (k + d + 1)).filter U).card : ℝ) + (((range (k + 1)).filter Y).card : ℝ) - (k : ℝ)
  have hg_step (k : ℕ) (hk : H ≤ k) :
      g (k + 1) - g k = (s ((k + 1) % d) : ℝ) - 1 := by
    dsimp [g]
    have hU : (((range (k + 1 + d + 1)).filter U).card : ℝ) =
        (((range (k + d + 1)).filter U).card : ℝ) + (if U (k + d + 1) then (1 : ℝ) else 0) := by
      have : k + 1 + d + 1 = (k + d + 1) + 1 := by omega
      rw [this, range_add_one, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp)]; push_cast; ring
      · simp
    have hY : (((range (k + 1 + 1)).filter Y).card : ℝ) =
        (((range (k + 1)).filter Y).card : ℝ) + (if Y (k + 1) then (1 : ℝ) else 0) := by
      rw [range_add_one, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp)]; push_cast; ring
      · simp
    have hst := hstep (k + 1) (by omega)
    have hstR : (if U (k + d + 1) then (1 : ℝ) else 0) + (if Y (k + 1) then (1 : ℝ) else 0) =
        (s ((k + 1) % d) : ℝ) := by
      have h1 : k + d + 1 = k + 1 + d := by omega
      rw [h1]
      have hnat : ((if U (k + 1 + d) then (1 : ℕ) else 0) + (if Y (k + 1) then 1 else 0) : ℝ) =
          (s ((k + 1) % d) : ℝ) := by exact_mod_cast hst
      split_ifs at hnat ⊢ <;> norm_num at hnat ⊢ <;> linarith
    push_cast; linarith
  have hsum_s (a : ℕ) : ∑ r ∈ range d, (s ((a + r) % d) : ℝ) = (d : ℝ) := by
    have hbij : ∑ r ∈ range d, s ((a + r) % d) = ∑ t ∈ range d, s t := by
      refine sum_nbij (fun r => (a + r) % d) ?_ ?_ ?_ ?_
      · intro r _; exact mem_range.mpr (Nat.mod_lt _ hd)
      · intro r1 hr1 r2 hr2 heq
        have h1 := mem_range.mp hr1; have h2 := mem_range.mp hr2
        have hma := Nat.mod_lt a hd
        have hm1 : (a + r1) % d = (a % d + r1) % d := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt h1]
        have hm2 : (a + r2) % d = (a % d + r2) % d := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt h2]
        have heq' : (a % d + r1) % d = (a % d + r2) % d := by
          change (a + r1) % d = (a + r2) % d at heq
          rwa [hm1, hm2] at heq
        have hmod_if (r : ℕ) (hr : r < d) :
            (a % d + r) % d = if a % d + r < d then a % d + r else a % d + r - d := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · have hsub : a % d + r = (a % d + r - d) + d := by omega
            have hlt' : a % d + r - d < d := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
        rw [hmod_if r1 h1, hmod_if r2 h2] at heq'
        split_ifs at heq' <;> omega
      · intro t ht
        have ht' := mem_range.mp ht
        let r := (t + d - a % d) % d
        refine ⟨r, mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
        dsimp [r]
        have hma := Nat.mod_lt a hd
        rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod]
        have h1 : a % d + (t + d - a % d) = t + d := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ht']
      · intro r _; rfl
    have hnat : ∑ r ∈ range d, s ((a + r) % d) = d := hbij.trans hS_eq
    exact_mod_cast hnat
  have hg_per (k : ℕ) (hk : H ≤ k) : g (k + d) = g k := by
    have htel : ∀ m, ∑ r ∈ range m, (g (k + r + 1) - g (k + r)) = g (k + m) - g k := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih]; ring
    have hsum : ∑ r ∈ range d, (g (k + r + 1) - g (k + r)) = 0 := by
      have h1 : ∑ r ∈ range d, (g (k + r + 1) - g (k + r)) =
          ∑ r ∈ range d, ((s ((k + 1 + r) % d) : ℝ) - 1) := by
        apply sum_congr rfl; intro r _
        have := hg_step (k + r) (by omega)
        rwa [show k + r + 1 = k + 1 + r by omega] at this ⊢
      rw [h1, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, hsum_s (k + 1), sub_self]
    linarith [htel d]
  have hg_per_mul (m r : ℕ) : g (H + m * d + r) = g (H + r) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show H + (m + 1) * d + r = (H + m * d + r) + d by ring,
          hg_per _ (by omega), ih]
  let avg : ℝ := (∑ r ∈ range d, g (H + r)) / (d : ℝ)
  have hsum_blk (m : ℕ) : ∑ k ∈ range (m * d), (g (H + k) - avg) = 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show (m + 1) * d = m * d + d by ring, sum_range_add, ih, zero_add]
      have h1 : ∑ r ∈ range d, (g (H + (m * d + r)) - avg) =
          ∑ r ∈ range d, (g (H + r) - avg) := by
        apply sum_congr rfl; intro r _
        rw [show H + (m * d + r) = H + m * d + r by omega, hg_per_mul]
      rw [h1, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      dsimp [avg]
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      field_simp [hdR]; ring
  let M_g : ℝ := (∑ r ∈ range d, |g (H + r) - avg|) + (∑ k ∈ range H, |g k - avg|) + 1
  have hMg_nn : 0 ≤ M_g := by
    dsimp [M_g]; positivity
  have hsum_g_bdd (n : ℕ) : |∑ k ∈ range n, (g k - avg)| ≤ M_g := by
    by_cases hn : n ≤ H
    · calc |∑ k ∈ range n, (g k - avg)|
          ≤ ∑ k ∈ range n, |g k - avg| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ range H, |g k - avg| :=
            sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => abs_nonneg _)
        _ ≤ M_g := by dsimp [M_g]; linarith [sum_nonneg (s := range d) (fun r _ => abs_nonneg (g (H + r) - avg))]
    · push Not at hn
      let q := (n - H) / d
      let rem := (n - H) % d
      have hrem : rem < d := Nat.mod_lt _ hd
      have hn_eq : n = H + (q * d + rem) := by
        have hdiv := Nat.div_add_mod (n - H) d
        rw [mul_comm] at hdiv
        dsimp [q, rem]; omega
      rw [hn_eq, sum_range_add, sum_range_add]
      have hblk := hsum_blk q
      have htail : ∑ r ∈ range rem, (g (H + (q * d + r)) - avg) =
          ∑ r ∈ range rem, (g (H + r) - avg) := by
        apply sum_congr rfl; intro r _
        rw [show H + (q * d + r) = H + q * d + r by omega, hg_per_mul]
      rw [hblk, zero_add, htail]
      have h1 : |∑ k ∈ range H, (g k - avg)| ≤ ∑ k ∈ range H, |g k - avg| := abs_sum_le_sum_abs _ _
      have h2 : |∑ r ∈ range rem, (g (H + r) - avg)| ≤ ∑ r ∈ range d, |g (H + r) - avg| :=
        (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum_of_subset_of_nonneg (range_mono hrem.le) (fun _ _ _ => abs_nonneg _))
      have htri := abs_add_le (∑ k ∈ range H, (g k - avg)) (∑ r ∈ range rem, (g (H + r) - avg))
      dsimp [M_g]; linarith
  have hnat_eq (n : ℕ) :
      Hsum U ((n + d : ℕ) : ℝ) + Hsum Y (n : ℝ) =
        Hsum U (d : ℝ) + ∑ k ∈ range n, (g k + (k : ℝ)) := by
    induction n with
    | zero =>
      have hY0 : Hsum Y (0 : ℝ) = 0 := by
        have := Hsum_nat Y 0; simpa using this
      simp [hY0]
    | succ n ih =>
      rw [show n + 1 + d = (n + d) + 1 by omega, Hsum_nat_succ, Hsum_nat_succ, sum_range_succ]
      dsimp [g]; linarith [ih]
  have hsum_k (n : ℕ) : ∑ k ∈ range n, (k : ℝ) = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have hnat_bdd (n : ℕ) :
      |Hsum U ((n + d : ℕ) : ℝ) + Hsum Y (n : ℝ) -
        ((n : ℝ) ^ 2 / 2 + (avg - 1 / 2) * (n : ℝ))| ≤ |Hsum U (d : ℝ)| + M_g := by
    rw [hnat_eq]
    have hsplit : ∑ k ∈ range n, (g k + (k : ℝ)) =
        (∑ k ∈ range n, (g k - avg)) + avg * (n : ℝ) + ∑ k ∈ range n, (k : ℝ) := by
      have h1 : ∑ k ∈ range n, (g k + (k : ℝ)) =
          ∑ k ∈ range n, ((g k - avg) + avg + (k : ℝ)) :=
        sum_congr rfl (fun k _ => by ring)
      rw [h1, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm]
    rw [hsplit, hsum_k]
    have hrew : Hsum U (d : ℝ) + ((∑ k ∈ range n, (g k - avg)) + avg * (n : ℝ) +
        ((n : ℝ) ^ 2 / 2 - (n : ℝ) / 2)) - ((n : ℝ) ^ 2 / 2 + (avg - 1 / 2) * (n : ℝ)) =
        Hsum U (d : ℝ) + ∑ k ∈ range n, (g k - avg) := by ring
    rw [hrew]
    linarith [abs_add_le (Hsum U (d : ℝ)) (∑ k ∈ range n, (g k - avg)), hsum_g_bdd n]
  let B := |Hsum U (d : ℝ)| + 3 * M_g + 2 * |avg| + 2
  refine ⟨avg - 1 / 2, B, by dsimp [B]; positivity, fun t ht => ?_⟩
  let n := ⌊t⌋₊
  let θ := t - (n : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le ht)
  have hθ1 : θ < 1 := by dsimp [θ, n]; linarith [Nat.lt_floor_add_one t]
  have hfl : ⌊t + (d : ℝ)⌋₊ = n + d := Nat.floor_add_natCast ht d
  have hU_int := Hsum_interp U (by positivity : 0 ≤ t + (d : ℝ))
  rw [hfl] at hU_int
  have hY_int : Hsum Y t = Hsum Y (n : ℝ) + θ * (((range (n + 1)).filter Y).card : ℝ) := Hsum_interp Y ht
  have hθd : t + (d : ℝ) - ((n + d : ℕ) : ℝ) = θ := by dsimp [θ]; push_cast; ring
  rw [hθd] at hU_int
  have hcomb : Hsum U (t + (d : ℝ)) + Hsum Y t =
      (Hsum U ((n + d : ℕ) : ℝ) + Hsum Y (n : ℝ)) + θ * (g n + (n : ℝ)) := by
    rw [hU_int, hY_int]; dsimp [g]; ring
  have ht_eq : t = (n : ℝ) + θ := by dsimp [θ]; ring
  have hdiff : Hsum U (t + (d : ℝ)) + Hsum Y t - (t ^ 2 / 2 + (avg - 1 / 2) * t) =
      (Hsum U ((n + d : ℕ) : ℝ) + Hsum Y (n : ℝ) - ((n : ℝ) ^ 2 / 2 + (avg - 1 / 2) * (n : ℝ))) +
      θ * g n - θ ^ 2 / 2 - (avg - 1 / 2) * θ := by
    rw [hcomb, ht_eq]; ring
  rw [hdiff]
  have h1 := hnat_bdd n
  have h2 : |θ * g n| ≤ 2 * M_g + |avg| := by
    rw [abs_mul, abs_of_nonneg hθ0]
    have hgn : |g n| ≤ 2 * M_g + |avg| := by
      have h1' : g n - avg = (∑ k ∈ range (n + 1), (g k - avg)) - ∑ k ∈ range n, (g k - avg) := by
        rw [sum_range_succ]; ring
      have h2' : |g n - avg| ≤ 2 * M_g := by
        rw [h1']; exact (abs_sub _ _).trans (by linarith [hsum_g_bdd (n + 1), hsum_g_bdd n])
      have := abs_add_le (g n - avg) avg; simp at this; linarith
    nlinarith [abs_nonneg (g n)]
  have h3 : |θ ^ 2 / 2| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have h4 : |(avg - 1 / 2) * θ| ≤ |avg| + 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hθ0]
    have : |avg - 1 / 2| ≤ |avg| + 1 / 2 := by
      have := abs_sub avg (1 / 2 : ℝ); rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    nlinarith [abs_nonneg (avg - 1 / 2)]
  have htri1 := abs_sub ((Hsum U ((n + d : ℕ) : ℝ) + Hsum Y (n : ℝ) -
      ((n : ℝ) ^ 2 / 2 + (avg - 1 / 2) * (n : ℝ))) + θ * g n - θ ^ 2 / 2) ((avg - 1 / 2) * θ)
  have htri2 := abs_sub ((Hsum U ((n + d : ℕ) : ℝ) + Hsum Y (n : ℝ) -
      ((n : ℝ) ^ 2 / 2 + (avg - 1 / 2) * (n : ℝ))) + θ * g n) (θ ^ 2 / 2)
  have htri3 := abs_add_le (Hsum U ((n + d : ℕ) : ℝ) + Hsum Y (n : ℝ) -
      ((n : ℝ) ^ 2 / 2 + (avg - 1 / 2) * (n : ℝ))) (θ * g n)
  dsimp [B]; linarith only [htri1, htri2, htri3, h1, h2, h3, h4]

private lemma Hsum_image_eq (U P : ℕ → Prop) [DecidablePred U] [DecidablePred P] (f : ℕ → ℕ)
    (hge : ∀ i, U i → i ≤ f i)
    (hinj : ∀ i1 i2, U i1 → U i2 → f i1 = f i2 → i1 = i2)
    (hiff : ∀ x, P x ↔ ∃ i, U i ∧ f i = x)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : ⌊t⌋₊ < N) :
    Hsum P t = ∑ i ∈ (range N).filter U, max 0 (t - (f i : ℝ)) := by
  rw [Hsum_eq_sum_range_max P ht hN]
  let Q (i : ℕ) : Prop := f i < N
  let S1 := ((range N).filter U).filter Q
  have hsplit : ∑ i ∈ (range N).filter U, max 0 (t - (f i : ℝ)) =
      ∑ i ∈ S1, max 0 (t - (f i : ℝ)) := by
    rw [← sum_subset (filter_subset Q ((range N).filter U))]
    intro i hi hnot
    have hfi : N ≤ f i := by
      have : ¬ Q i := fun hq => hnot (mem_filter.mpr ⟨hi, hq⟩)
      dsimp [Q] at this; omega
    have htlt : t < (f i : ℝ) := by
      have h1 : (⌊t⌋₊ : ℝ) + 1 ≤ (f i : ℝ) := by exact_mod_cast (show ⌊t⌋₊ + 1 ≤ f i by omega)
      linarith [Nat.lt_floor_add_one t]
    exact max_eq_left (sub_nonpos.mpr htlt.le)
  rw [hsplit]
  symm
  refine sum_nbij f ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hiU, hfi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr hfi, (hiff (f i)).mpr ⟨i, (mem_filter.mp hiU).2, rfl⟩⟩
  · intro i1 hi1 i2 hi2 he
    exact hinj i1 i2 (mem_filter.mp (mem_filter.mp hi1).1).2 (mem_filter.mp (mem_filter.mp hi2).1).2 he
  · intro x hx
    obtain ⟨hxr, hPx⟩ := mem_filter.mp hx
    obtain ⟨i, hiU, hfi⟩ := (hiff x).mp hPx
    have hxN := mem_range.mp hxr
    have hfiN : f i < N := by rw [hfi]; exact hxN
    have hiN : i < N := lt_of_le_of_lt (hge i hiU) hfiN
    exact ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hiN, hiU⟩, hfiN⟩, hfi⟩
  · intro i _; rfl

private lemma FJ_eq_sum_U (U : ℕ → Prop) [DecidablePred U] (j invJ : ℕ → ℕ)
    (hj_pos : ∀ i, U i → 1 ≤ j i)
    (hj_inj : ∀ i1 i2, U i1 → U i2 → j i1 = j i2 → i1 = i2)
    (hinv : ∀ k, 1 ≤ k → U (invJ k) ∧ j (invJ k) = k)
    {t z : ℝ} (hz : 0 ≤ z) (hzt : z ≤ t) {N : ℕ}
    (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
    FJ z = ∑ i ∈ (range N).filter U, max 0 (z - (j i : ℝ)) := by
  have hfl : ⌊z⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hzt
  rw [FJ_eq_sum_range hz (N := ⌊t⌋₊ + 2) (by omega)]
  let Q (i : ℕ) : Prop := j i < ⌊t⌋₊ + 2
  let S1 := ((range N).filter U).filter Q
  have hsplit : ∑ i ∈ (range N).filter U, max 0 (z - (j i : ℝ)) =
      ∑ i ∈ S1, max 0 (z - (j i : ℝ)) := by
    rw [← sum_subset (filter_subset Q ((range N).filter U))]
    intro i hi hnot
    have hge : ⌊t⌋₊ + 2 ≤ j i := by
      have : ¬ Q i := fun hq => hnot (mem_filter.mpr ⟨hi, hq⟩)
      dsimp [Q] at this; omega
    have hzlt : z < (j i : ℝ) := by
      have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ (j i : ℝ) := by exact_mod_cast (show ⌊z⌋₊ + 1 ≤ j i by omega)
      linarith [Nat.lt_floor_add_one z]
    exact max_eq_left (sub_nonpos.mpr hzlt.le)
  rw [hsplit]
  refine sum_nbij invJ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
    have hi := hinv k hk1
    have hsup : invJ k ≤ (Icc 1 (⌊t⌋₊ + 1)).sup invJ :=
      le_sup (f := invJ) (mem_Icc.mpr ⟨hk1, by omega⟩)
    have hNlt : invJ k < N := by omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hNlt, hi.1⟩, by dsimp [Q]; omega⟩
  · intro k1 hk1 k2 hk2 he
    have h1 := hinv k1 (mem_Ico.mp hk1).1
    have h2 := hinv k2 (mem_Ico.mp hk2).1
    rw [← h1.2, ← h2.2, he]
  · intro i hi
    obtain ⟨hiU, hilt⟩ := mem_filter.mp hi
    have hUi := (mem_filter.mp hiU).2
    have hj1 : 1 ≤ j i := hj_pos i hUi
    have hi' := hinv (j i) hj1
    exact ⟨j i, mem_Ico.mpr ⟨hj1, hilt⟩, hj_inj _ _ hi'.1 hUi hi'.2⟩
  · intro k hk
    rw [(hinv k (mem_Ico.mp hk).1).2]

private lemma CA_sum_identity (U M : ℕ → Prop) [DecidablePred U] [DecidablePred M] (j invJ : ℕ → ℕ)
    (hj_pos : ∀ i, U i → 1 ≤ j i)
    (hj_inj : ∀ i1 i2, U i1 → U i2 → j i1 = j i2 → i1 = i2)
    (hinv : ∀ k, 1 ≤ k → U (invJ k) ∧ j (invJ k) = k)
    (hM_inj : ∀ i1 i2, U i1 → U i2 → i1 + j i1 = i2 + j i2 → i1 = i2)
    (hM_iff : ∀ x, M x ↔ ∃ i, U i ∧ i + j i = x)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ}
    (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
    ∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ)) =
      Hsum U (v0 * t) + FJ (u0 * t) - Hsum M t := by
  have hvt : v0 * t ≤ t := by nlinarith [v0_lt_one]
  have hut : u0 * t ≤ t := by nlinarith [u0_lt_one]
  have hN1 : ⌊v0 * t⌋₊ < N := lt_of_le_of_lt (Nat.floor_mono hvt) (by omega)
  have hN2 : ⌊t⌋₊ < N := by omega
  rw [Hsum_eq_sum_range_max U (mul_nonneg v0_pos.le ht) hN1,
      FJ_eq_sum_U U j invJ hj_pos hj_inj hinv (mul_nonneg u0_pos.le ht) hut hN,
      Hsum_image_eq U M (fun i => i + j i) (fun _ _ => by omega) hM_inj hM_iff ht hN2,
      ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  unfold tri
  have hsum : (v0 * t - (i : ℝ)) + (u0 * t - (j i : ℝ)) = t - ((i + j i : ℕ) : ℝ) := by
    push_cast; linear_combination t * u0_add_v0
  rw [hsum]

private lemma CB_sum_identity (U Y : ℕ → Prop) [DecidablePred U] [DecidablePred Y] (j invJ : ℕ → ℕ)
    (hj_pos : ∀ i, U i → 1 ≤ j i)
    (hj_inj : ∀ i1 i2, U i1 → U i2 → j i1 = j i2 → i1 = i2)
    (hinv : ∀ k, 1 ≤ k → U (invJ k) ∧ j (invJ k) = k)
    (hY_inj : ∀ i1 i2, U i1 → U i2 → i1 + 2 * j i1 = i2 + 2 * j i2 → i1 = i2)
    (hY_iff : ∀ x, Y x ↔ ∃ i, U i ∧ i + 2 * j i = x)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ}
    (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
    ∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ)) =
      Hsum U (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y t := by
  have hvt : v0 * t ≤ t := by nlinarith [v0_lt_one]
  have hut : u0 * t ≤ t := by nlinarith [u0_lt_one]
  have hN1 : ⌊u0 * t⌋₊ < N := lt_of_le_of_lt (Nat.floor_mono hut) (by omega)
  have hN2 : ⌊t⌋₊ < N := by omega
  have h2 : 2 * FJ (v0 * t / 2) = ∑ i ∈ (range N).filter U, max 0 (v0 * t - 2 * (j i : ℝ)) := by
    rw [FJ_eq_sum_U U j invJ hj_pos hj_inj hinv (div_nonneg (mul_nonneg v0_pos.le ht) (by norm_num))
        (by linarith) hN, mul_sum]
    apply sum_congr rfl; intro i _
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]; congr 1; ring
  rw [Hsum_eq_sum_range_max U (mul_nonneg u0_pos.le ht) hN1, h2,
      Hsum_image_eq U Y (fun i => i + 2 * j i) (fun _ _ => by omega) hY_inj hY_iff ht hN2,
      ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  unfold tri
  have hsum : (u0 * t - (i : ℝ)) + (v0 * t - 2 * (j i : ℝ)) = t - ((i + 2 * j i : ℕ) : ℝ) := by
    push_cast; linear_combination t * u0_add_v0
  rw [hsum]


private lemma master_alg_identity
    (d_t d_u d_v d_uu d_uv g_t g_u g_v ca_t ca_u cb_t cb_u cb_v e_t e_u e_v lam l0 d t : ℝ) :
    (ca_t + ca_u + 2 * cb_t - cb_v) - s2 * lam * t - d * (e_t - e_u - e_v) =
    (d_t - d_u - d_v - (lam * t - ca_t - cb_t)) +
    (d_u - d_uu - d_uv - (lam * (u0 * t) - ca_u - cb_u)) -
    (d_t + g_t - (l0 * t - d * e_t)) +
    (d_u + g_u - (l0 * (u0 * t) - d * e_u)) +
    (d_v + g_v - (l0 * (v0 * t) - d * e_v)) +
    (g_t - (d_u - cb_t - (v0 / 2) * t)) -
    (g_u - (d_uu - cb_u - (v0 / 2) * (u0 * t))) -
    (g_v - (d_uv - cb_v - (v0 / 2) * (v0 * t))) := by
  have h1u : 1 + u0 = s2 := by unfold u0; ring
  linear_combination (lam * t) * h1u + (l0 * t + v0 / 2 * t) * u0_add_v0

private lemma sumD_alg_id (dt du gt l0t de cb v2t : ℝ) :
    dt + du = (dt + gt - (l0t - de)) - (gt - (du - cb - v2t)) + l0t - de + cb + v2t := by ring

private lemma Hsum_discrepancy_sqrt (U : ℕ → Prop) [DecidablePred U] (K_D : ℝ) (hKD_nn : 0 ≤ K_D)
    (hKD : ∀ t : ℝ, 0 ≤ t → |Hsum U t - t ^ 2 / (2 * s2)| ≤ K_D * (t + 1)) :
    ∀ t : ℝ, 0 ≤ t →
      |(((range (⌊t⌋₊ + 1)).filter U).card : ℝ) - t / s2| ≤
        (Real.sqrt (6 * s2 * K_D) + 1) * Real.sqrt (t + 1) := by
  intro t ht
  set cnt : ℝ := (((range (⌊t⌋₊ + 1)).filter U).card : ℝ)
  set e : ℝ := cnt - t / s2
  set x : ℝ := s2 * cnt
  have hcnt_nn : 0 ≤ cnt := Nat.cast_nonneg _
  have hcnt_le : cnt ≤ t + 1 := by
    have : ((range (⌊t⌋₊ + 1)).filter U).card ≤ ⌊t⌋₊ + 1 :=
      (card_filter_le _ _).trans (by rw [card_range])
    have h1 : (((range (⌊t⌋₊ + 1)).filter U).card : ℝ) ≤ (⌊t⌋₊ : ℝ) + 1 := by exact_mod_cast this
    change (((range (⌊t⌋₊ + 1)).filter U).card : ℝ) ≤ t + 1
    linarith [Nat.floor_le ht]
  have hx_nn : 0 ≤ x := mul_nonneg s2_pos.le hcnt_nn
  have hsub : Hsum U t + cnt * (x - t) ≤ Hsum U x := Hsum_subgradient U ht hx_nn
  have hcalc : cnt * (x - t) - (x ^ 2 / (2 * s2) - t ^ 2 / (2 * s2)) = e ^ 2 / s2 := by
    have hs : s2 ≠ 0 := s2_pos.ne'
    have hxe : x = s2 * (e + t / s2) := by
      have : cnt = e + t / s2 := by simp only [e]; ring
      rw [show x = s2 * cnt from rfl, this]
    have hce : cnt = e + t / s2 := by simp only [e]; ring
    rw [hxe, hce]
    field_simp [hs]
    nlinarith [s2_sq]
  have hkey : e ^ 2 / s2 ≤ (Hsum U x - x ^ 2 / (2 * s2)) - (Hsum U t - t ^ 2 / (2 * s2)) := by
    linarith
  have hDx := (abs_le.mp (hKD x hx_nn)).2
  have hDt := (abs_le.mp (hKD t ht)).1
  have hx_le : x + t + 2 ≤ 6 * (t + 1) := by
    have : x = s2 * cnt := rfl
    nlinarith [s2_lt, hcnt_le]
  have hsq_bd : e ^ 2 ≤ (6 * s2 * K_D) * (t + 1) := by
    have h2 : e ^ 2 / s2 ≤ 6 * K_D * (t + 1) := by nlinarith
    rw [div_le_iff₀ s2_pos] at h2; linarith
  have hsqrt_le : |e| ≤ Real.sqrt (6 * s2 * K_D) * Real.sqrt (t + 1) := by
    rw [← Real.sqrt_mul (by have := s2_pos; positivity), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_bd
  nlinarith [Real.sqrt_nonneg (t + 1)]

private lemma bootstrap_analytic_core (U M Y : ℕ → Prop) [DecidablePred U] [DecidablePred M] [DecidablePred Y]
    (CA CB : ℝ → ℝ) (d : ℕ) (q : ℤ)
    (hq : 1 ≤ q) (B_F μ B_per : ℝ) (hBF_nn : 0 ≤ B_F) (hBper_nn : 0 ≤ B_per)
    (hCA_nn : ∀ t, 0 ≤ CA t) (hCB_nn : ∀ t, 0 ≤ CB t)
    (hCA_id : ∀ t, 0 ≤ t → CA t = Hsum U (v0 * t) + FJ (u0 * t) - Hsum M t)
    (hCB_id : ∀ t, 0 ≤ t → CB t = Hsum U (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y t)
    (hflux : ∀ t, 0 ≤ t → |Hsum U t - Hsum M t - Hsum Y t - (q : ℝ) * t| ≤ B_F)
    (hper : ∀ t, 0 ≤ t → |Hsum U (t + (d : ℝ)) + Hsum Y t - (t ^ 2 / 2 + μ * t)| ≤ B_per) :
    ∃ (K_A K_B K_D C_e0 C_S : ℝ),
      0 ≤ K_A ∧ 0 ≤ K_B ∧ 0 ≤ K_D ∧ 0 ≤ C_e0 ∧ 0 ≤ C_S ∧
      (∀ t, 0 ≤ t → CA t ≤ K_A * (t + 1) ∧ CB t ≤ K_B * (t + 1) ∧
        |CA t + CA (u0 * t) + 2 * CB t - CB (v0 * t) - s2 * ((q : ℝ) - 1 / 2) * t| ≤
          C_S * Real.sqrt (t + 1)) ∧
      (∀ t, 0 ≤ t →
        |Hsum U t - t ^ 2 / (2 * s2)| ≤ K_D * (t + 1) ∧
        |(((range (⌊t⌋₊ + 1)).filter U).card : ℝ) - t / s2| ≤ C_e0 * Real.sqrt (t + 1)) := by
  let D (t : ℝ) : ℝ := Hsum U t - t ^ 2 / (2 * s2)
  let G (t : ℝ) : ℝ := Hsum Y t - (v0 / 4) * t ^ 2
  let e0 (t : ℝ) : ℝ := (((range (⌊t⌋₊ + 1)).filter U).card : ℝ) - t / s2
  let lam : ℝ := (q : ℝ) - 1 / 2
  let S (t : ℝ) : ℝ := CA t + CA (u0 * t) + 2 * CB t - CB (v0 * t)
  let l0 : ℝ := μ - (d : ℝ) / s2
  let B_H : ℝ := B_per + (d : ℝ) ^ 2
  let B_S : ℝ := 2 * (B_F + 1) + 3 + 3 * B_H
  have hBH_nn : 0 ≤ B_H := by dsimp [B_H]; positivity
  have hBS_nn : 0 ≤ B_S := by dsimp [B_S]; positivity
  have hlam_nn : 0 ≤ lam := by
    have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp [lam]; linarith
  have hWD (t : ℝ) (ht : 0 ≤ t) :
      |D t - D (u0 * t) - D (v0 * t) - (lam * t - CA t - CB t)| ≤ B_F + 1 := by
    have h1 := hCA_id t ht; have h2 := hCB_id t ht
    have h3 := FJ_approx (mul_nonneg u0_pos.le ht)
    have h4 := FJ_approx (div_nonneg (mul_nonneg v0_pos.le ht) (by norm_num : (0 : ℝ) ≤ 2))
    have h5 := abs_le.mp (hflux t ht)
    have hrew : D t - D (u0 * t) - D (v0 * t) - (lam * t - CA t - CB t) =
        (Hsum U t - Hsum M t - Hsum Y t - (q : ℝ) * t) +
        (FJ (u0 * t) - ((u0 * t) ^ 2 / 2 - u0 * t / 2)) +
        2 * (FJ (v0 * t / 2) - ((v0 * t / 2) ^ 2 / 2 - (v0 * t / 2) / 2)) := by
      dsimp [D, lam]; rw [h1, h2]
      linear_combination t ^ 2 * quad_cancel_1 - (t / 2) * u0_add_v0
    rw [hrew, abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  have hGD (t : ℝ) (ht : 0 ≤ t) : |G t - (D (u0 * t) - CB t - (v0 / 2) * t)| ≤ 1 := by
    have h4 := FJ_approx (div_nonneg (mul_nonneg v0_pos.le ht) (by norm_num : (0 : ℝ) ≤ 2))
    have hrew : G t - (D (u0 * t) - CB t - (v0 / 2) * t) =
        2 * (FJ (v0 * t / 2) - ((v0 * t / 2) ^ 2 / 2 - (v0 * t / 2) / 2)) := by
      dsimp [G, D]; rw [hCB_id t ht]; linear_combination t ^ 2 * quad_cancel_2
    rw [hrew, abs_le]; constructor <;> linarith [h4.1, h4.2]
  have hHG (t : ℝ) (ht : 0 ≤ t) : |D t + G t - (l0 * t - (d : ℝ) * e0 t)| ≤ B_H := by
    have hp := abs_le.mp (hper t ht)
    have hsh := Hsum_shift_diff U ht d
    have hrew : D t + G t - (l0 * t - (d : ℝ) * e0 t) =
        (Hsum U (t + (d : ℝ)) + Hsum Y t - (t ^ 2 / 2 + μ * t)) -
        ((Hsum U (t + (d : ℝ)) - Hsum U t) - (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter U).card : ℝ)) := by
      dsimp [D, G, l0, e0]; linear_combination -t ^ 2 * quad_cancel_3
    rw [hrew, abs_le]; dsimp [B_H]; constructor <;> linarith only [hp.1, hp.2, hsh.1, hsh.2]
  have hMaster (t : ℝ) (ht : 0 ≤ t) :
      |S t - s2 * lam * t - (d : ℝ) * (e0 t - e0 (u0 * t) - e0 (v0 * t))| ≤ B_S := by
    have htu := mul_nonneg u0_pos.le ht; have htv := mul_nonneg v0_pos.le ht
    have w1 := abs_le.mp (hWD t ht); have w2 := abs_le.mp (hWD (u0 * t) htu)
    have g1 := abs_le.mp (hGD t ht); have g2 := abs_le.mp (hGD (u0 * t) htu); have g3 := abs_le.mp (hGD (v0 * t) htv)
    have hh1 := abs_le.mp (hHG t ht); have hh2 := abs_le.mp (hHG (u0 * t) htu); have hh3 := abs_le.mp (hHG (v0 * t) htv)
    have hcomm : u0 * (v0 * t) = v0 * (u0 * t) := by ring
    rw [hcomm] at g3
    have hrew := master_alg_identity (D t) (D (u0 * t)) (D (v0 * t)) (D (u0 * (u0 * t))) (D (v0 * (u0 * t)))
      (G t) (G (u0 * t)) (G (v0 * t)) (CA t) (CA (u0 * t)) (CB t) (CB (u0 * t)) (CB (v0 * t))
      (e0 t) (e0 (u0 * t)) (e0 (v0 * t)) lam l0 (d : ℝ) t
    change |(CA t + CA (u0 * t) + 2 * CB t - CB (v0 * t)) - s2 * lam * t -
        (d : ℝ) * (e0 t - e0 (u0 * t) - e0 (v0 * t))| ≤ B_S
    rw [hrew, abs_le]; dsimp [B_S]
    constructor <;> linarith only [w1.1, w1.2, w2.1, w2.2, g1.1, g1.2, g2.1, g2.2, g3.1, g3.2,
      hh1.1, hh1.2, hh2.1, hh2.2, hh3.1, hh3.2]
  have hCo (t : ℝ) (ht : 0 ≤ t) : |e0 t| ≤ t + 1 := by
    have hcard_nn : 0 ≤ (((range (⌊t⌋₊ + 1)).filter U).card : ℝ) := Nat.cast_nonneg _
    have hcard_le : (((range (⌊t⌋₊ + 1)).filter U).card : ℝ) ≤ t + 1 := by
      have : ((range (⌊t⌋₊ + 1)).filter U).card ≤ ⌊t⌋₊ + 1 :=
        (card_filter_le _ _).trans (by rw [card_range])
      have h1 : (((range (⌊t⌋₊ + 1)).filter U).card : ℝ) ≤ (⌊t⌋₊ : ℝ) + 1 := by exact_mod_cast this
      linarith [Nat.floor_le ht]
    have ht_div_nn : 0 ≤ t / s2 := div_nonneg ht s2_pos.le
    have ht_div_le : t / s2 ≤ t := by rw [div_le_iff₀ s2_pos]; nlinarith [s2_gt]
    dsimp [e0]; rw [abs_le]; constructor <;> linarith
  have hCB_lin : ∃ K_B : ℝ, 0 ≤ K_B ∧ ∀ t : ℝ, 0 ≤ t → CB t ≤ K_B * (t + 1) := by
    let M_B : ℝ := (s2 * lam + 5 * (d : ℝ) + B_S) / 2
    have hMB_nn : 0 ≤ M_B := by dsimp [M_B]; have := s2_pos; positivity
    have hCB_sm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |CB t| ≤ 5 := by
      intro t ht ht1
      rw [abs_of_nonneg (hCB_nn t), hCB_id t ht]
      have h1 := Hsum_le_sq U (mul_nonneg u0_pos.le ht)
      have h2 := Hsum_nonneg Y ht
      have h3 := (FJ_approx (div_nonneg (mul_nonneg v0_pos.le ht) (by norm_num : (0 : ℝ) ≤ 2))).2
      have hu1 : u0 * t ≤ 1 := by nlinarith only [u0_pos, u0_lt_one, ht, ht1]
      have h4 : u0 * t * (u0 * t + 1) ≤ 2 := by nlinarith only [hu1, mul_nonneg u0_pos.le ht]
      have hv1 : v0 * t / 2 ≤ 1 := by nlinarith only [v0_pos, v0_lt_one, ht, ht1]
      have h5 : (v0 * t / 2) ^ 2 / 2 - (v0 * t / 2) / 2 ≤ 1 := by
        nlinarith only [hv1, div_nonneg (mul_nonneg v0_pos.le ht) (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [h1, h2, h3, h4, h5]
    have hCB_st : ∀ t : ℝ, 1 ≤ t → |CB t| ≤ (1 / 2) * |CB (v0 * t)| + M_B * t := by
      intro t ht1
      have ht0 : 0 ≤ t := by linarith
      rw [abs_of_nonneg (hCB_nn t), abs_of_nonneg (hCB_nn (v0 * t))]
      have hm := (abs_le.mp (hMaster t ht0)).2
      have h1 := abs_le.mp (hCo t ht0)
      have h2 := abs_le.mp (hCo (u0 * t) (mul_nonneg u0_pos.le ht0))
      have h3 := abs_le.mp (hCo (v0 * t) (mul_nonneg v0_pos.le ht0))
      have htri : e0 t - e0 (u0 * t) - e0 (v0 * t) ≤ 5 * t := by
        have huv : u0 * t + v0 * t = t := by linear_combination t * u0_add_v0
        linarith only [h1.2, h2.1, h3.1, huv, ht1]
      have herr : (d : ℝ) * (e0 t - e0 (u0 * t) - e0 (v0 * t)) ≤ 5 * (d : ℝ) * t := by
        nlinarith [Nat.cast_nonneg (α := ℝ) d, htri]
      dsimp [S] at hm; dsimp [M_B]
      nlinarith only [hm, herr, hCA_nn t, hCA_nn (u0 * t), hBS_nn, ht1]
    obtain ⟨K_B, hKB_nn, hKB⟩ := linear_contraction CB (1 / 2) v0 M_B 5
      (by norm_num) v0_pos v0_lt_one (by linarith [v0_lt_one]) hMB_nn (by norm_num) hCB_sm hCB_st
    exact ⟨K_B, hKB_nn, fun t ht => (le_abs_self _).trans (hKB t ht)⟩
  obtain ⟨K_B, hKB_nn, hKB⟩ := hCB_lin
  let K_A : ℝ := s2 * lam + K_B + 5 * (d : ℝ) + B_S
  have hKA_nn : 0 ≤ K_A := by dsimp [K_A]; have := s2_pos; positivity
  have hKA (t : ℝ) (ht : 0 ≤ t) : CA t ≤ K_A * (t + 1) := by
    have hm := (abs_le.mp (hMaster t ht)).2
    have hcbv := hKB (v0 * t) (mul_nonneg v0_pos.le ht)
    have h1 := abs_le.mp (hCo t ht)
    have h2 := abs_le.mp (hCo (u0 * t) (mul_nonneg u0_pos.le ht))
    have h3 := abs_le.mp (hCo (v0 * t) (mul_nonneg v0_pos.le ht))
    have htri : e0 t - e0 (u0 * t) - e0 (v0 * t) ≤ 5 * (t + 1) := by
      have huv : u0 * t + v0 * t = t := by linear_combination t * u0_add_v0
      linarith only [h1.2, h2.1, h3.1, huv, ht]
    have herr : (d : ℝ) * (e0 t - e0 (u0 * t) - e0 (v0 * t)) ≤ 5 * (d : ℝ) * (t + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) d, htri]
    have hvt : v0 * t + 1 ≤ t + 1 := by nlinarith [v0_lt_one, ht]
    dsimp [S] at hm; dsimp [K_A]
    nlinarith only [hm, herr, hcbv, hvt, hCA_nn (u0 * t), hCB_nn t, hKB_nn, hBS_nn, s2_pos, hlam_nn, ht]
  have hD_lin : ∃ K_D : ℝ, 0 ≤ K_D ∧ ∀ t : ℝ, 0 ≤ t → |D t| ≤ K_D * (t + 1) := by
    have hD_sm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |D t| ≤ 3 := by
      intro t ht ht1
      dsimp [D]; rw [abs_le]
      have h1 := Hsum_nonneg U ht; have h2 := Hsum_le_sq U ht
      have h3 : t ^ 2 / (2 * s2) ≤ 1 := by rw [div_le_iff₀ (by linarith [s2_pos])]; nlinarith [s2_gt]
      have h4 : 0 ≤ t ^ 2 / (2 * s2) := div_nonneg (sq_nonneg t) (by linarith [s2_pos])
      constructor <;> nlinarith
    let M_D : ℝ := |l0| + 2 * (d : ℝ) + 2 * K_B + v0 / 2 + B_H + 1
    have hMD_nn : 0 ≤ M_D := by dsimp [M_D]; have := v0_pos; positivity
    have hD_st : ∀ t : ℝ, 1 ≤ t → |D t| ≤ 1 * |D (u0 * t)| + M_D * t := by
      intro t ht1
      have ht0 : 0 ≤ t := by linarith
      have hg := abs_le.mp (hGD t ht0); have hh := abs_le.mp (hHG t ht0)
      have hcb := hKB t ht0; have hcb0 := hCB_nn t; have he := abs_le.mp (hCo t ht0)
      have hsumD := sumD_alg_id (D t) (D (u0 * t)) (G t) (l0 * t) ((d : ℝ) * e0 t) (CB t) ((v0 / 2) * t)
      have hbd : |D t + D (u0 * t)| ≤ M_D * t := by
        rw [hsumD, abs_le]
        have hl0 : -(|l0| * t) ≤ l0 * t ∧ l0 * t ≤ |l0| * t :=
          ⟨by nlinarith only [neg_le_abs l0, ht0], by nlinarith only [le_abs_self l0, ht0]⟩
        have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
        have hde : -(2 * (d : ℝ) * t) ≤ (d : ℝ) * e0 t ∧ (d : ℝ) * e0 t ≤ 2 * (d : ℝ) * t :=
          ⟨by nlinarith only [he.1, ht1, hd0], by nlinarith only [he.2, ht1, hd0]⟩
        have hcb2 : CB t ≤ 2 * K_B * t := by nlinarith only [hcb, hKB_nn, ht1]
        dsimp [M_D]
        have hBHt : B_H ≤ B_H * t := by nlinarith only [hBH_nn, ht1]
        have hKBt : 0 ≤ 2 * K_B * t := by nlinarith only [hKB_nn, ht0]
        have hv0t : 0 ≤ v0 / 2 * t := by nlinarith only [v0_pos, ht0]
        constructor <;> linarith only [hg.1, hg.2, hh.1, hh.2, hcb2, hcb0, hBHt, hKBt, hv0t, hl0.1, hl0.2, hde.1, hde.2, ht1]
      have htri := abs_le.mp hbd; have hdu := abs_le.mp (le_refl |D (u0 * t)|)
      rw [one_mul, abs_le]; constructor <;> linarith only [htri.1, htri.2, hdu.1, hdu.2]
    exact linear_contraction D 1 u0 M_D 3 zero_le_one u0_pos u0_lt_one (by linarith [u0_lt_one])
      hMD_nn (by norm_num) hD_sm hD_st
  obtain ⟨K_D, hKD_nn, hKD⟩ := hD_lin
  let C_e0 : ℝ := Real.sqrt (6 * s2 * K_D) + 1
  have hCe0_nn : 0 ≤ C_e0 := by dsimp [C_e0]; positivity
  have he0_sqrt : ∀ t : ℝ, 0 ≤ t → |e0 t| ≤ C_e0 * Real.sqrt (t + 1) :=
    Hsum_discrepancy_sqrt U K_D hKD_nn hKD
  let C_S : ℝ := 3 * (d : ℝ) * C_e0 + B_S
  have hCS_nn : 0 ≤ C_S := by dsimp [C_S]; positivity
  have hS_approx (t : ℝ) (ht : 0 ≤ t) : |S t - s2 * lam * t| ≤ C_S * Real.sqrt (t + 1) := by
    have hm := abs_le.mp (hMaster t ht)
    have h1 := he0_sqrt t ht
    have h2 := he0_sqrt (u0 * t) (mul_nonneg u0_pos.le ht)
    have h3 := he0_sqrt (v0 * t) (mul_nonneg v0_pos.le ht)
    have hu_sq : Real.sqrt (u0 * t + 1) ≤ Real.sqrt (t + 1) := Real.sqrt_le_sqrt (by nlinarith [u0_lt_one])
    have hv_sq : Real.sqrt (v0 * t + 1) ≤ Real.sqrt (t + 1) := Real.sqrt_le_sqrt (by nlinarith [v0_lt_one])
    have h1sq : (1 : ℝ) ≤ Real.sqrt (t + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (t + 1) := Real.sqrt_le_sqrt (by linarith)
    have herr : |(d : ℝ) * (e0 t - e0 (u0 * t) - e0 (v0 * t))| ≤
        3 * (d : ℝ) * C_e0 * Real.sqrt (t + 1) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      have htri : |e0 t - e0 (u0 * t) - e0 (v0 * t)| ≤ |e0 t| + |e0 (u0 * t)| + |e0 (v0 * t)| := by
        linarith [abs_sub (e0 t - e0 (u0 * t)) (e0 (v0 * t)), abs_sub (e0 t) (e0 (u0 * t))]
      have hsum : |e0 t - e0 (u0 * t) - e0 (v0 * t)| ≤ 3 * C_e0 * Real.sqrt (t + 1) := by
        nlinarith only [htri, h1, h2, h3, hu_sq, hv_sq, hCe0_nn]
      have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) d)
      linarith only [hmul]
    have herr' := abs_le.mp herr
    have hBSt : B_S ≤ B_S * Real.sqrt (t + 1) := by nlinarith only [hBS_nn, h1sq]
    rw [abs_le]; dsimp [C_S]
    constructor <;> linarith only [hm.1, hm.2, herr'.1, herr'.2, hBSt]
  exact ⟨K_A, K_B, K_D, C_e0, C_S, hKA_nn, hKB_nn, hKD_nn, hCe0_nn, hCS_nn,
    fun t ht => ⟨hKA t ht, hKB t ht, hS_approx t ht⟩,
    fun t ht => ⟨hKD t ht, he0_sqrt t ht⟩⟩

end Sec_Master

section Sec_LogCostAll
open Diag MeasureTheory intervalIntegral

section Sec_LogCostElem

private noncomputable def Phi (z : ℝ) : ℝ :=
  Real.log (1 + u0 * v0 * (z - 1) ^ 2 / z)

private noncomputable def muLog : ℝ :=
  - u0 * Real.log u0 - v0 * Real.log v0

private lemma Phi_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ Phi z := by
  unfold Phi
  apply Real.log_nonneg
  have h1 : 0 ≤ u0 * v0 * (z - 1) ^ 2 / z := by
    have := u0_pos; have := v0_pos; positivity
  linarith

private lemma s2_gt_1414 : (1414 / 1000 : ℝ) < s2 := by
  have hsq : ((1414 / 1000 : ℝ)) ^ 2 < s2 ^ 2 := by rw [s2_sq]; norm_num
  nlinarith [s2_pos]

private lemma s2_lt_1415 : s2 < (1415 / 1000 : ℝ) := by
  have hsq : s2 ^ 2 < ((1415 / 1000 : ℝ)) ^ 2 := by rw [s2_sq]; norm_num
  nlinarith [s2_pos]

private lemma neg_log_u0_lt : - Real.log u0 < 89 / 100 := by
  have h1 : - Real.log u0 = Real.log (1 / u0) := by rw [one_div, Real.log_inv]
  rw [h1, Real.log_lt_iff_lt_exp (one_div_pos.mpr u0_pos)]
  have hinv : 1 / u0 = s2 + 1 := by
    rw [div_eq_iff u0_pos.ne']; unfold u0; nlinarith [s2_sq]
  rw [hinv]
  have hexp : ∑ i ∈ range 5, ((89 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (89 / 100) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 5
  have hnum : (2415 / 1000 : ℝ) < ∑ i ∈ range 5, ((89 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [s2_lt_1415]

private lemma neg_log_v0_lt : - Real.log v0 < 54 / 100 := by
  have h1 : - Real.log v0 = Real.log (1 / v0) := by rw [one_div, Real.log_inv]
  rw [h1, Real.log_lt_iff_lt_exp (one_div_pos.mpr v0_pos)]
  have hinv : 1 / v0 = 1 + s2 / 2 := by
    rw [div_eq_iff v0_pos.ne']; unfold v0; nlinarith [s2_sq]
  rw [hinv]
  have hexp : ∑ i ∈ range 4, ((54 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (54 / 100) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hnum : (1708 / 1000 : ℝ) < ∑ i ∈ range 4, ((54 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [s2_lt_1415]

private lemma muLog_div_s2_lt : muLog / s2 < 49 / 100 := by
  rw [div_lt_iff₀ s2_pos]
  have hu_ub : u0 < 415 / 1000 := by unfold u0; linarith [s2_lt_1415]
  have hv_ub : v0 < 586 / 1000 := by unfold v0; linarith [s2_gt_1414]
  have hu_log_pos : 0 < - Real.log u0 := by linarith [Real.log_neg u0_pos u0_lt_one]
  have hv_log_pos : 0 < - Real.log v0 := by linarith [Real.log_neg v0_pos v0_lt_one]
  have hmu : muLog < (415 / 1000 : ℝ) * (89 / 100) + (586 / 1000 : ℝ) * (54 / 100) := by
    unfold muLog
    have h1 : u0 * (- Real.log u0) < (415 / 1000 : ℝ) * (89 / 100) :=
      mul_lt_mul'' hu_ub neg_log_u0_lt u0_pos.le hu_log_pos.le
    have h2 : v0 * (- Real.log v0) < (586 / 1000 : ℝ) * (54 / 100) :=
      mul_lt_mul'' hv_ub neg_log_v0_lt v0_pos.le hv_log_pos.le
    linarith
  nlinarith [s2_gt_1414]

private lemma tri_div_sq_integral_ordered {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) (hxy : x / a ≤ y / b) :
    ∫ t in (x / a)..(y / b), tri (a * t - x) (b * t - y) / t ^ 2 =
      Real.log (a * (b * x / (a * y)) + b) - a * Real.log (b * x / (a * y)) := by
  have hp_pos : 0 < x / a := div_pos hx ha
  have hq_pos : 0 < y / b := div_pos hy hb
  have hm_pos : 0 < x + y := by linarith
  have hpm : x / a ≤ x + y := by
    rw [div_le_iff₀ ha]
    have h1 : x * b ≤ y * a := by
      have := (div_le_div_iff₀ ha hb).mp hxy
      linarith
    nlinarith [hab]
  have hmq : x + y ≤ y / b := by
    rw [le_div_iff₀ hb]
    have h1 : x * b ≤ y * a := by
      have := (div_le_div_iff₀ ha hb).mp hxy
      linarith
    nlinarith [hab]
  have hcont : ContinuousOn (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2)
      (Set.uIcc (x / a) (y / b)) := by
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · unfold tri
      fun_prop
    · intro t ht
      rw [Set.uIcc_of_le hxy] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hp_pos ht.1
      positivity
  have hint1 : IntervalIntegrable (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2) volume (x / a) (x + y) :=
    (hcont.mono (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by rw [Set.uIcc_of_le hxy]; exact ⟨hpm, hmq⟩))).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2) volume (x + y) (y / b) :=
    (hcont.mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hxy]; exact ⟨hpm, hmq⟩) (Set.right_mem_uIcc))).intervalIntegrable
  rw [← integral_add_adjacent_intervals hint1 hint2]
  have hpart1 : ∫ t in (x / a)..(x + y), tri (a * t - x) (b * t - y) / t ^ 2 =
      (a * Real.log (x + y) + x / (x + y)) - (a * Real.log (x / a) + a) := by
    have heq1 : Set.EqOn (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2)
        (fun t : ℝ => (a * t - x) / t ^ 2) (Set.uIcc (x / a) (x + y)) := by
      intro t ht
      rw [Set.uIcc_of_le hpm] at ht
      have h1 : 0 ≤ a * t - x := by
        have := (div_le_iff₀ ha).mp ht.1; linarith
      have h2 : b * t - y ≤ 0 := by
        have := (le_div_iff₀ hb).mp (ht.2.trans hmq); linarith
      have h3 : (a * t - x) + (b * t - y) ≤ 0 := by
        have : (a * t - x) + (b * t - y) = t - (x + y) := by linear_combination t * hab
        linarith [ht.2]
      dsimp only
      unfold tri
      rw [max_eq_right h1, max_eq_left h2, max_eq_left h3]; ring
    rw [integral_congr heq1]
    have hftc := integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => a * Real.log t + x / t)
      (f' := fun t : ℝ => (a * t - x) / t ^ 2) (a := x / a) (b := x + y)
      (fun t ht => by
        rw [Set.uIcc_of_le hpm] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hp_pos ht.1).ne'
        have hd1 : HasDerivAt (fun s : ℝ => a * Real.log s) (a * t⁻¹) t :=
          (Real.hasDerivAt_log ht0).const_mul a
        have hd2 : HasDerivAt (fun s : ℝ => x / s) (x * (-(t ^ 2)⁻¹)) t := by
          simpa only [div_eq_mul_inv] using (hasDerivAt_inv ht0).const_mul x
        exact (hd1.add hd2).congr_deriv (by field_simp [ht0]; ring))
      (by
        apply ContinuousOn.intervalIntegrable
        refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
        intro t ht; rw [Set.uIcc_of_le hpm] at ht
        have := lt_of_lt_of_le hp_pos ht.1; positivity)
    rw [hftc]
    have hxa : x / (x / a) = a := by field_simp [ha.ne', hx.ne']
    rw [hxa]
  have hpart2 : ∫ t in (x + y)..(y / b), tri (a * t - x) (b * t - y) / t ^ 2 =
      (- b - b * Real.log (y / b)) - (- y / (x + y) - b * Real.log (x + y)) := by
    have heq2 : Set.EqOn (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2)
        (fun t : ℝ => (y - b * t) / t ^ 2) (Set.uIcc (x + y) (y / b)) := by
      intro t ht
      rw [Set.uIcc_of_le hmq] at ht
      have h1 : 0 ≤ a * t - x := by
        have := (div_le_iff₀ ha).mp (hpm.trans ht.1); linarith
      have h2 : b * t - y ≤ 0 := by
        have := (le_div_iff₀ hb).mp ht.2; linarith
      have h3 : 0 ≤ (a * t - x) + (b * t - y) := by
        have : (a * t - x) + (b * t - y) = t - (x + y) := by linear_combination t * hab
        linarith [ht.1]
      dsimp only
      unfold tri
      rw [max_eq_right h1, max_eq_left h2, max_eq_right h3]; ring
    rw [integral_congr heq2]
    have hftc := integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => - y / t - b * Real.log t)
      (f' := fun t : ℝ => (y - b * t) / t ^ 2) (a := x + y) (b := y / b)
      (fun t ht => by
        rw [Set.uIcc_of_le hmq] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hm_pos ht.1).ne'
        have hd1 : HasDerivAt (fun s : ℝ => - y / s) ((-y) * (-(t ^ 2)⁻¹)) t := by
          simpa only [div_eq_mul_inv] using (hasDerivAt_inv ht0).const_mul (-y)
        have hd2 : HasDerivAt (fun s : ℝ => b * Real.log s) (b * t⁻¹) t :=
          (Real.hasDerivAt_log ht0).const_mul b
        exact (hd1.sub hd2).congr_deriv (by field_simp [ht0]))
      (by
        apply ContinuousOn.intervalIntegrable
        refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
        intro t ht; rw [Set.uIcc_of_le hmq] at ht
        have := lt_of_lt_of_le hm_pos ht.1; positivity)
    rw [hftc]
    have hyb : - y / (y / b) = - b := by field_simp [hb.ne', hy.ne']
    rw [hyb]
  rw [hpart1, hpart2]
  have hxy_cancel : x / (x + y) - a + (-b - (- y / (x + y))) = 0 := by
    have hdiv : x / (x + y) - (-y / (x + y)) = 1 := by field_simp [hm_pos.ne']; ring
    linarith [hab, hdiv]
  have hlog_lhs : (a * Real.log (x + y) + x / (x + y)) - (a * Real.log (x / a) + a) +
      ((-b - b * Real.log (y / b)) - (-y / (x + y) - b * Real.log (x + y))) =
      Real.log (x + y) - a * Real.log (x / a) - b * Real.log (y / b) := by
    have h1 : a * Real.log (x + y) + b * Real.log (x + y) = Real.log (x + y) := by
      linear_combination Real.log (x + y) * hab
    linarith
  rw [hlog_lhs]
  have hz_pos : 0 < b * x / (a * y) := by positivity
  have harg : a * (b * x / (a * y)) + b = b * (x + y) / y := by
    field_simp [ha.ne', hy.ne']
  rw [harg, Real.log_div (by positivity) hy.ne', Real.log_mul hb.ne' hm_pos.ne',
      Real.log_div hx.ne' ha.ne', Real.log_div hy.ne' hb.ne',
      Real.log_div (by positivity) (by positivity),
      Real.log_mul hb.ne' hx.ne', Real.log_mul ha.ne' hy.ne']
  linear_combination (Real.log b - Real.log y) * hab

private lemma tri_div_sq_integral_le {a b x y L R : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) (hL : 0 < L) (hLR : L ≤ R) :
    ∫ t in L..R, tri (a * t - x) (b * t - y) / t ^ 2 ≤
      Real.log (a * (b * x / (a * y)) + b) - a * Real.log (b * x / (a * y)) := by
  let p := min (x / a) (y / b)
  let q := max (x / a) (y / b)
  let L' := min L p
  let R' := max R q
  have hp_pos : 0 < p := lt_min (div_pos hx ha) (div_pos hy hb)
  have hL'_pos : 0 < L' := lt_min hL hp_pos
  have hpq : p ≤ q := min_le_max
  have hL'p : L' ≤ p := min_le_right _ _
  have hqR' : q ≤ R' := le_max_right _ _
  have hL'L : L' ≤ L := min_le_left _ _
  have hRR' : R ≤ R' := le_max_left _ _
  let f : ℝ → ℝ := fun t => tri (a * t - x) (b * t - y) / t ^ 2
  have hf_nn (t : ℝ) : 0 ≤ f t := div_nonneg (tri_nonneg _ _) (sq_nonneg _)
  have hf_cont : ContinuousOn f (Set.uIcc L' R') := by
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · unfold tri; fun_prop
    · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
      have := lt_of_lt_of_le hL'_pos ht.1; positivity
  have hint_full : IntervalIntegrable f volume L' R' := hf_cont.intervalIntegrable
  have hsub_int : ∫ t in L..R, f t ≤ ∫ t in L'..R', f t :=
    integral_mono_interval hL'L hLR hRR' (Filter.Eventually.of_forall hf_nn) hint_full
  have hf_zero_lo : ∀ t ∈ Set.uIcc L' p, f t = 0 := by
    intro t ht
    rw [Set.uIcc_of_le hL'p] at ht
    have h1 : a * t - x ≤ 0 := by
      have : t ≤ x / a := ht.2.trans (min_le_left _ _)
      linarith [(le_div_iff₀ ha).mp this]
    have h2 : b * t - y ≤ 0 := by
      have : t ≤ y / b := ht.2.trans (min_le_right _ _)
      linarith [(le_div_iff₀ hb).mp this]
    dsimp [f]; unfold tri
    rw [max_eq_left h1, max_eq_left h2, max_eq_left (by linarith)]; ring
  have hf_zero_hi : ∀ t ∈ Set.uIcc q R', f t = 0 := by
    intro t ht
    rw [Set.uIcc_of_le hqR'] at ht
    have h1 : 0 ≤ a * t - x := by
      have : x / a ≤ t := (le_max_left _ _).trans ht.1
      linarith [(div_le_iff₀ ha).mp this]
    have h2 : 0 ≤ b * t - y := by
      have : y / b ≤ t := (le_max_right _ _).trans ht.1
      linarith [(div_le_iff₀ hb).mp this]
    dsimp [f]; unfold tri
    rw [max_eq_right h1, max_eq_right h2, max_eq_right (by linarith)]; ring
  have hint1 : IntervalIntegrable f volume L' p :=
    (hf_cont.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p, hpq.trans hqR'⟩))).intervalIntegrable
  have hint2 : IntervalIntegrable f volume p q :=
    (hf_cont.mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p, hpq.trans hqR'⟩)
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p.trans hpq, hqR'⟩))).intervalIntegrable
  have hint3 : IntervalIntegrable f volume q R' :=
    (hf_cont.mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p.trans hpq, hqR'⟩) Set.right_mem_uIcc)).intervalIntegrable
  have hfull_eq : ∫ t in L'..R', f t = ∫ t in p..q, f t := by
    rw [← integral_add_adjacent_intervals (hint1.trans hint2) hint3,
        ← integral_add_adjacent_intervals hint1 hint2]
    have h01 : ∫ t in L'..p, f t = 0 := by rw [integral_congr hf_zero_lo]; simp
    have h03 : ∫ t in q..R', f t = 0 := by rw [integral_congr hf_zero_hi]; simp
    linarith
  have hpq_eq : ∫ t in p..q, f t = Real.log (a * (b * x / (a * y)) + b) - a * Real.log (b * x / (a * y)) := by
    rcases le_total (x / a) (y / b) with hle | hle
    · have hp : p = x / a := min_eq_left hle
      have hq : q = y / b := max_eq_right hle
      rw [hp, hq]
      exact tri_div_sq_integral_ordered ha hb hab hx hy hle
    · have hp : p = y / b := min_eq_right hle
      have hq : q = x / a := max_eq_left hle
      rw [hp, hq]
      have hswap : (fun t : ℝ => f t) = (fun t : ℝ => tri (b * t - y) (a * t - x) / t ^ 2) := by
        funext t; dsimp [f]; unfold tri; ring_nf
      rw [hswap, tri_div_sq_integral_ordered hb ha (by linarith) hy hx hle]
      have hz_pos : 0 < b * x / (a * y) := by positivity
      have hrec : a * y / (b * x) = (b * x / (a * y))⁻¹ := by field_simp
      rw [hrec, Real.log_inv]
      have harg : b * (b * x / (a * y))⁻¹ + a = (a * (b * x / (a * y)) + b) / (b * x / (a * y)) := by
        field_simp [hz_pos.ne']; ring
      rw [harg, Real.log_div (by positivity) hz_pos.ne']
      linear_combination Real.log (b * x / (a * y)) * hab
  exact hsub_int.trans (by rw [hfull_eq, hpq_eq])

private lemma two_tri_div_sq_integral_le {x h L R : ℝ} (hx : 0 < x) (hh : 0 < h) (hL : 0 < L) (hLR : L ≤ R) :
    ∫ t in L..R, (tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h)) / t ^ 2 ≤
      Phi (x / (s2 * h)) := by
  have hint1 : IntervalIntegrable (fun t : ℝ => tri (v0 * t - x) (u0 * t - h) / t ^ 2) volume L R := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; rw [Set.uIcc_of_le hLR] at ht; have := lt_of_lt_of_le hL ht.1; positivity
  have hint2 : IntervalIntegrable (fun t : ℝ => tri (u0 * t - x) (v0 * t - 2 * h) / t ^ 2) volume L R := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; rw [Set.uIcc_of_le hLR] at ht; have := lt_of_lt_of_le hL ht.1; positivity
  have hadd : (fun t : ℝ => (tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h)) / t ^ 2) =
      (fun t : ℝ => tri (v0 * t - x) (u0 * t - h) / t ^ 2 + tri (u0 * t - x) (v0 * t - 2 * h) / t ^ 2) := by
    funext t; ring
  rw [hadd, integral_add hint1 hint2]
  have hb1 := tri_div_sq_integral_le v0_pos u0_pos (by linarith [u0_add_v0]) hx hh hL hLR
  have hb2 := tri_div_sq_integral_le u0_pos v0_pos u0_add_v0 hx (show 0 < 2 * h by linarith) hL hLR
  have hz1 : u0 * x / (v0 * h) = x / (s2 * h) := by
    rw [v0_eq_s2_mul_u0]; field_simp [u0_pos.ne', s2_pos.ne', hh.ne']
  have hz2 : v0 * x / (u0 * (2 * h)) = x / (s2 * h) := by
    rw [v0_eq_s2_mul_u0]; field_simp [u0_pos.ne', s2_pos.ne', hh.ne']; nlinarith [s2_sq]
  rw [hz1] at hb1; rw [hz2] at hb2
  let z := x / (s2 * h)
  have hz_pos : 0 < z := by dsimp [z]; have := s2_pos; positivity
  have hprod : (v0 * z + u0) * (u0 * z + v0) / z = 1 + u0 * v0 * (z - 1) ^ 2 / z := by
    have huv : u0 ^ 2 + v0 ^ 2 = 1 - 2 * u0 * v0 := by linear_combination (u0 + v0 + 1) * u0_add_v0
    field_simp [hz_pos.ne']
    nlinarith [huv]
  have hcomb : (Real.log (v0 * z + u0) - v0 * Real.log z) + (Real.log (u0 * z + v0) - u0 * Real.log z) = Phi z := by
    unfold Phi
    rw [← hprod, Real.log_div (by have := u0_pos; have := v0_pos; positivity) hz_pos.ne',
        Real.log_mul (by have := u0_pos; have := v0_pos; positivity) (by have := u0_pos; have := v0_pos; positivity)]
    linear_combination - Real.log z * u0_add_v0
  dsimp [z] at hcomb
  linarith

private lemma two_tri_trunc_eq {x h t R : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) (hh : 0 ≤ h) (hxR : R ≤ x) :
    tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h) =
      tri (v0 * t - max R (s2 * h)) (u0 * t - h) + tri (u0 * t - max R (s2 * h)) (v0 * t - 2 * h) := by
  have hx' : R ≤ max R (s2 * h) := le_max_left _ _
  have hv1 : v0 * t - x ≤ 0 := by nlinarith [v0_lt_one]
  have hv2 : v0 * t - max R (s2 * h) ≤ 0 := by nlinarith [v0_lt_one]
  have hu1 : u0 * t - x ≤ 0 := by nlinarith [u0_lt_one]
  have hu2 : u0 * t - max R (s2 * h) ≤ 0 := by nlinarith [u0_lt_one]
  have hs1 : (v0 * t - x) + (u0 * t - h) ≤ 0 := by
    have : (v0 * t - x) + (u0 * t - h) = t - x - h := by linear_combination t * u0_add_v0
    linarith
  have hs2 : (v0 * t - max R (s2 * h)) + (u0 * t - h) ≤ 0 := by
    have : (v0 * t - max R (s2 * h)) + (u0 * t - h) = t - max R (s2 * h) - h := by linear_combination t * u0_add_v0
    linarith
  have hs3 : (u0 * t - x) + (v0 * t - 2 * h) ≤ 0 := by
    have : (u0 * t - x) + (v0 * t - 2 * h) = t - x - 2 * h := by linear_combination t * u0_add_v0
    linarith
  have hs4 : (u0 * t - max R (s2 * h)) + (v0 * t - 2 * h) ≤ 0 := by
    have : (u0 * t - max R (s2 * h)) + (v0 * t - 2 * h) = t - max R (s2 * h) - 2 * h := by linear_combination t * u0_add_v0
    linarith
  unfold tri
  rw [max_eq_left hv1, max_eq_left hv2, max_eq_left hu1, max_eq_left hu2,
      max_eq_left hs1, max_eq_left hs2, max_eq_left hs3, max_eq_left hs4]

private lemma two_tri_zero_of_ge {x h t R : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) (hx : R ≤ x) (hh : R ≤ h) :
    tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h) = 0 := by
  have h1 : v0 * t - x ≤ 0 := by nlinarith [v0_lt_one]
  have h2 : u0 * t - h ≤ 0 := by nlinarith [u0_lt_one]
  have h3 : u0 * t - x ≤ 0 := by nlinarith [u0_lt_one]
  have h4 : v0 * t - 2 * h ≤ 0 := by nlinarith [v0_lt_one]
  unfold tri
  rw [max_eq_left h1, max_eq_left h2, max_eq_left (by linarith),
      max_eq_left h3, max_eq_left h4, max_eq_left (by linarith)]; ring

private lemma Hsum_continuousOn (U : ℕ → Prop) [DecidablePred U] (R : ℝ) (_hR : 0 ≤ R) :
    ContinuousOn (Hsum U) (Set.Icc 0 R) := by
  have hcont : ContinuousOn (fun t : ℝ => ∑ x ∈ (range (⌊R⌋₊ + 1)).filter U, max 0 (t - (x : ℝ))) (Set.Icc 0 R) := by
    apply Continuous.continuousOn
    apply continuous_finsetSum; intro x _
    exact continuous_const.max (continuous_id.sub continuous_const)
  refine hcont.congr ?_
  intro t ht
  exact Hsum_eq_sum_range_max U ht.1 (Nat.lt_succ_of_le (Nat.floor_mono ht.2))

private lemma D_upper_of_cnt (U : ℕ → Prop) [DecidablePred U] (N A : ℝ) (_hN : 0 ≤ N) (_hA : 0 ≤ A)
    (hcnt : ∀ s : ℝ, 0 ≤ s → s ≤ N → (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ s / s2 + A / s2 + 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hsN : s ≤ N) :
    Hsum U s - s ^ 2 / (2 * s2) ≤ (A / s2 + 2) * s := by
  let m : ℕ := ⌊s⌋₊
  have hm_le : (m : ℝ) ≤ s := Nat.floor_le hs0
  have hnat_ub (k : ℕ) (hk : (k : ℝ) ≤ N) :
      Hsum U (k : ℝ) ≤ (k : ℝ) ^ 2 / (2 * s2) + (A / s2 + 1) * (k : ℝ) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero]
      have h0 : Hsum U 0 = 0 := by
        simpa using Hsum_nat U 0
      rw [h0]; norm_num
    | succ k ih =>
      have hk1 : (k : ℝ) ≤ N := by push_cast at hk; linarith
      have hih := ih hk1
      rw [Hsum_nat_succ]
      have hc := hcnt (k : ℝ) (Nat.cast_nonneg k) hk1
      rw [Nat.floor_natCast] at hc
      have hstep : (k : ℝ) ^ 2 / (2 * s2) + (k : ℝ) / s2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / (2 * s2) := by
        push_cast
        have : ((k : ℝ) + 1) ^ 2 / (2 * s2) - ((k : ℝ) ^ 2 / (2 * s2) + (k : ℝ) / s2) = 1 / (2 * s2) := by
          field_simp [s2_pos.ne']; ring
        have : 0 ≤ 1 / (2 * s2) := by have := s2_pos; positivity
        linarith
      push_cast at hstep ⊢
      linarith
  have hm_ub := hnat_ub m (hm_le.trans hsN)
  have hdiff : Hsum U s = Hsum U (m : ℝ) + (s - (m : ℝ)) * (((range (m + 1)).filter U).card : ℝ) := by
    rw [Hsum_eq_sum_range_max U hs0 (N := m + 1) (by dsimp [m]; omega),
        Hsum_eq_sum_range_max U (Nat.cast_nonneg m) (N := m + 1) (by rw [Nat.floor_natCast]; omega)]
    have h1 : ∑ x ∈ (range (m + 1)).filter U, max 0 (s - (x : ℝ)) =
        ∑ x ∈ (range (m + 1)).filter U, (max 0 ((m : ℝ) - (x : ℝ)) + (s - (m : ℝ))) := by
      apply sum_congr rfl; intro x hx
      have hxm : (x : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hx).1))
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  have hcm : (((range (m + 1)).filter U).card : ℝ) ≤ (m : ℝ) / s2 + A / s2 + 1 := by
    simpa [Nat.floor_natCast] using hcnt (m : ℝ) (Nat.cast_nonneg m) (hm_le.trans hsN)
  have hfm_nn : 0 ≤ s - (m : ℝ) := sub_nonneg.mpr hm_le
  have hfm_lt : s - (m : ℝ) < 1 := by linarith [Nat.lt_floor_add_one s]
  have hmul : (s - (m : ℝ)) * (((range (m + 1)).filter U).card : ℝ) ≤
      (s - (m : ℝ)) * ((m : ℝ) / s2 + A / s2 + 1) :=
    mul_le_mul_of_nonneg_left hcm hfm_nn
  have hquad : (m : ℝ) ^ 2 / (2 * s2) + (s - (m : ℝ)) * ((m : ℝ) / s2) ≤ s ^ 2 / (2 * s2) := by
    have : s ^ 2 / (2 * s2) - ((m : ℝ) ^ 2 / (2 * s2) + (s - (m : ℝ)) * ((m : ℝ) / s2)) =
        (s - (m : ℝ)) ^ 2 / (2 * s2) := by field_simp [s2_pos.ne']; ring
    have : 0 ≤ (s - (m : ℝ)) ^ 2 / (2 * s2) := by have := s2_pos; positivity
    linarith
  have hlin : (A / s2 + 1) * (m : ℝ) + (s - (m : ℝ)) * (A / s2 + 1) = (A / s2 + 1) * s := by ring
  nlinarith [hdiff, hm_ub, hmul, hquad, hlin, hs0]

private lemma D_integral_tel (U : ℕ → Prop) [DecidablePred U] (H₁ N : ℝ) (hH₁ : 1 ≤ H₁) (hHN : H₁ ≤ N)
    (A : ℝ) (hA : 0 ≤ A)
    (hcnt : ∀ s : ℝ, 0 ≤ s → s ≤ N → (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ s / s2 + A / s2 + 1) :
    let D (t : ℝ) := Hsum U t - t ^ 2 / (2 * s2)
    ∫ t in H₁..N, (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 ≤
      (muLog / s2) * A + 2 * muLog + (2 * H₁ + 4) := by
  intro D
  have hN_nn : 0 ≤ N := by linarith
  have hD_cont : ContinuousOn D (Set.Icc 0 N) :=
    (Hsum_continuousOn U N hN_nn).sub ((continuous_pow 2).div_const _).continuousOn
  have hg_cont : ContinuousOn (fun s : ℝ => D s / s ^ 2) (Set.Icc (u0 * H₁) N) := by
    refine ContinuousOn.div (hD_cont.mono (fun s hs => ⟨by nlinarith [u0_pos, hs.1], hs.2⟩))
      (continuous_pow 2).continuousOn ?_
    intro s hs; have : 0 < s := lt_of_lt_of_le (by nlinarith [u0_pos]) hs.1; positivity
  have hint_g {a b : ℝ} (ha : u0 * H₁ ≤ a) (hb : b ≤ N) (hab : a ≤ b) :
      IntervalIntegrable (fun s : ℝ => D s / s ^ 2) volume a b :=
    (hg_cont.mono (by rw [Set.uIcc_of_le hab]; exact fun s hs => ⟨ha.trans hs.1, hs.2.trans hb⟩)).intervalIntegrable
  have hscale (c : ℝ) (hc : 0 < c) :
      ∫ t in H₁..N, D (c * t) / t ^ 2 = c * ∫ s in (c * H₁)..(c * N), D s / s ^ 2 := by
    have heq : (fun t : ℝ => D (c * t) / t ^ 2) = (fun t : ℝ => c ^ 2 * (D (c * t) / (c * t) ^ 2)) := by
      funext t; field_simp [hc.ne']
    rw [heq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun s : ℝ => D s / s ^ 2) hc.ne', smul_eq_mul]
    field_simp [hc.ne']
  have hiu := hscale u0 u0_pos
  have hiv := hscale v0 v0_pos
  have hint0 : IntervalIntegrable (fun t : ℝ => D t / t ^ 2) volume H₁ N :=
    hint_g (by nlinarith [u0_lt_one]) le_rfl hHN
  have hintu : IntervalIntegrable (fun t : ℝ => D (u0 * t) / t ^ 2) volume H₁ N := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (hD_cont.comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => ⟨by nlinarith [u0_pos, ht.1, hH₁], by nlinarith [u0_lt_one, ht.1, ht.2, hH₁]⟩))
      (continuous_pow 2).continuousOn (fun t ht => by
        have ht0 : (0 : ℝ) < t := by linarith [ht.1, hH₁]
        exact pow_ne_zero 2 ht0.ne')
  have hintv : IntervalIntegrable (fun t : ℝ => D (v0 * t) / t ^ 2) volume H₁ N := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (hD_cont.comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => ⟨by nlinarith [v0_pos, ht.1, hH₁], by nlinarith [v0_lt_one, ht.1, ht.2, hH₁]⟩))
      (continuous_pow 2).continuousOn (fun t ht => by
        have ht0 : (0 : ℝ) < t := by linarith [ht.1, hH₁]
        exact pow_ne_zero 2 ht0.ne')
  have hrew : (fun t : ℝ => (D t - D (u0 * t) - D (v0 * t)) / t ^ 2) =
      (fun t : ℝ => D t / t ^ 2 - D (u0 * t) / t ^ 2 - D (v0 * t) / t ^ 2) := by
    funext t; ring
  rw [hrew, integral_sub (hint0.sub hintu) hintv, integral_sub hint0 hintu, hiu, hiv]
  have hsplit_c (c : ℝ) (hc_ge : u0 ≤ c) (hc_le : c ≤ 1) :
      ∫ s in (c * H₁)..(c * N), D s / s ^ 2 =
        (∫ s in (c * H₁)..H₁, D s / s ^ 2) + (∫ s in H₁..N, D s / s ^ 2) -
          (∫ s in (c * N)..N, D s / s ^ 2) := by
    have h1 := integral_add_adjacent_intervals (a := c * H₁) (b := H₁) (c := N)
      (hint_g (by nlinarith) (by linarith) (by nlinarith))
      (hint_g (by nlinarith [u0_lt_one]) le_rfl hHN)
    have h2 := integral_add_adjacent_intervals (a := c * H₁) (b := c * N) (c := N)
      (hint_g (by nlinarith) (by nlinarith [hc_le]) (by nlinarith [u0_pos, hc_ge]))
      (hint_g (by nlinarith [u0_pos, hc_ge, hHN]) le_rfl (by nlinarith [hc_le]))
    linarith
  rw [hsplit_c u0 le_rfl u0_lt_one.le,
      hsplit_c v0 (by unfold u0 v0; linarith [s2_lt]) v0_lt_one.le]
  have hcancel : (∫ s in H₁..N, D s / s ^ 2) -
      u0 * ((∫ s in (u0 * H₁)..H₁, D s / s ^ 2) + (∫ s in H₁..N, D s / s ^ 2) - (∫ s in (u0 * N)..N, D s / s ^ 2)) -
      v0 * ((∫ s in (v0 * H₁)..H₁, D s / s ^ 2) + (∫ s in H₁..N, D s / s ^ 2) - (∫ s in (v0 * N)..N, D s / s ^ 2)) =
      u0 * (∫ s in (u0 * N)..N, D s / s ^ 2) + v0 * (∫ s in (v0 * N)..N, D s / s ^ 2) -
      u0 * (∫ s in (u0 * H₁)..H₁, D s / s ^ 2) - v0 * (∫ s in (v0 * H₁)..H₁, D s / s ^ 2) := by
    linear_combination - (∫ s in H₁..N, D s / s ^ 2) * u0_add_v0
  rw [hcancel]
  have hup_c (c : ℝ) (hc : 0 < c) (hc_ge : u0 ≤ c) (hc_le : c ≤ 1) :
      c * (∫ s in (c * N)..N, D s / s ^ 2) ≤ (A / s2 + 2) * (- c * Real.log c) := by
    have hle : ∫ s in (c * N)..N, D s / s ^ 2 ≤ ∫ s in (c * N)..N, (A / s2 + 2) * s⁻¹ := by
      refine integral_mono_on (by nlinarith)
        (hint_g (by nlinarith [hc_ge, hHN]) le_rfl (by nlinarith))
        (by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (by nlinarith)]
          exact continuousOn_const.mul (continuousOn_inv₀.mono (fun s hs => (lt_of_lt_of_le (by nlinarith) hs.1).ne')))
        (fun s hs => ?_)
      have hs_pos : 0 < s := lt_of_lt_of_le (by nlinarith) hs.1
      have hDu := D_upper_of_cnt U N A hN_nn hA hcnt hs_pos.le hs.2
      have h1 : D s / s ^ 2 ≤ ((A / s2 + 2) * s) / s ^ 2 :=
        div_le_div_of_nonneg_right hDu (sq_nonneg s)
      have h2 : ((A / s2 + 2) * s) / s ^ 2 = (A / s2 + 2) * s⁻¹ := by field_simp [hs_pos.ne']
      linarith
    rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by nlinarith : 0 < c * N) (by linarith : 0 < N)] at hle
    have hlog : Real.log (N / (c * N)) = - Real.log c := by
      have hNpos : 0 < N := by linarith
      have : N / (c * N) = c⁻¹ := by field_simp [hc.ne', hNpos.ne']
      rw [this, Real.log_inv]
    rw [hlog] at hle
    have := mul_le_mul_of_nonneg_left hle hc.le
    linarith
  have hlo_c (c : ℝ) (hc : 0 < c) (hc_ge : u0 ≤ c) (hc_le : c ≤ 1) :
      - (c * ∫ s in (c * H₁)..H₁, D s / s ^ 2) ≤ H₁ := by
    have hge : ∫ s in (c * H₁)..H₁, (- (1 / (2 * s2)) : ℝ) ≤ ∫ s in (c * H₁)..H₁, D s / s ^ 2 := by
      refine integral_mono_on (by nlinarith)
        intervalIntegrable_const
        (hint_g (by nlinarith) (by linarith) (by nlinarith))
        (fun s hs => ?_)
      have hs_pos : 0 < s := lt_of_lt_of_le (by nlinarith) hs.1
      have hH_nn : 0 ≤ Hsum U s := Hsum_nonneg U hs_pos.le
      have hD_ge : - (s ^ 2 / (2 * s2)) ≤ D s := by dsimp [D]; linarith
      have h1 : (- (s ^ 2 / (2 * s2))) / s ^ 2 ≤ D s / s ^ 2 :=
        div_le_div_of_nonneg_right hD_ge (sq_nonneg s)
      have h2 : (- (s ^ 2 / (2 * s2))) / s ^ 2 = - (1 / (2 * s2)) := by field_simp [hs_pos.ne']
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hge
    have hmul := mul_le_mul_of_nonneg_left hge hc.le
    have h1 : c * ((H₁ - c * H₁) * (1 / (2 * s2))) ≤ H₁ := by
      have h12 : 1 / (2 * s2) ≤ 1 := by
        rw [div_le_one (by linarith [s2_pos])]; linarith [s2_gt]
      have hsub : 0 ≤ H₁ - c * H₁ := by nlinarith
      have hstep1 : (H₁ - c * H₁) * (1 / (2 * s2)) ≤ H₁ - c * H₁ := by nlinarith
      nlinarith
    linarith
  have hu_up := hup_c u0 u0_pos le_rfl u0_lt_one.le
  have hv_up := hup_c v0 v0_pos (by unfold u0 v0; linarith [s2_lt]) v0_lt_one.le
  have hu_lo := hlo_c u0 u0_pos le_rfl u0_lt_one.le
  have hv_lo := hlo_c v0 v0_pos (by unfold u0 v0; linarith [s2_lt]) v0_lt_one.le
  have hmu_eq : (A / s2 + 2) * (- u0 * Real.log u0) + (A / s2 + 2) * (- v0 * Real.log v0) =
      (muLog / s2) * A + 2 * muLog := by unfold muLog; ring
  linarith

end Sec_LogCostElem

section Sec_LogCostMain

private lemma single_omission_real_line {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    ∃ (H₁ : ℕ) (q₀ z₀ : ℤ), 1 ≤ q₀ ∧ ∀ t : ℝ, (H₁ : ℝ) ≤ t →
      Hsum U t - Hsum M t - Hsum Y t = (q₀ : ℝ) * t + (z₀ : ℝ) := by
  intro J C U M Y
  have miss (i : ℕ) : r i + C ≠ i + J := fun e =>
    mc (occurs_at_Y r hr c i (by dsimp [J, C] at e; omega))
  obtain ⟨H₁, q₀, z₀, hq₀, hex1, hline, _⟩ := single_omission_props r hr J C miss
  refine ⟨H₁, q₀, z₀, hq₀, fun t ht => ?_⟩
  have hnat (n : ℕ) (hn : H₁ ≤ n) :
      Hsum U (n : ℝ) - Hsum M (n : ℝ) - Hsum Y (n : ℝ) = (q₀ : ℝ) * (n : ℝ) + (z₀ : ℝ) := by
    have hl := hline n hn
    have hU : Hsum U (n : ℝ) = ((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [Hsum_nat]; push_cast; rfl
    have hM : Hsum M (n : ℝ) = ((∑ i ∈ range n, (if M i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) := by
      rw [Hsum_nat]; push_cast; rw [sum_filter]
    have hY : Hsum Y (n : ℝ) = ((∑ i ∈ range n, (if Y i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) := by
      rw [Hsum_nat]; push_cast; rw [sum_filter]
    have hl' : (∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ range n, if M i then ((n - i : ℕ) : ℤ) else 0) -
        (∑ i ∈ range n, if Y i then ((n - i : ℕ) : ℤ) else 0) = q₀ * n + z₀ := by
      have hl_cast : 2 * (∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
          2 * (∑ i ∈ range n, if M i then ((n - i : ℕ) : ℤ) else 0) -
          2 * (∑ i ∈ range n, if Y i then ((n - i : ℕ) : ℤ) else 0) = 2 * q₀ * n + 2 * z₀ := by
        simpa only [U, M, Y, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero] using hl
      linarith [hl_cast]
    have hlR : ((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ) : ℤ) : ℝ) -
        ((∑ i ∈ range n, (if M i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) -
        ((∑ i ∈ range n, (if Y i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) =
        (q₀ : ℝ) * (n : ℝ) + (z₀ : ℝ) := by exact_mod_cast hl'
    linarith
  let m : ℕ := ⌊t⌋₊
  have hm_ge : H₁ ≤ m := Nat.le_floor ht
  have hm_le : (m : ℝ) ≤ t := Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) H₁])
  have hlin_P (P : ℕ → Prop) [DecidablePred P] :
      Hsum P t = Hsum P (m : ℝ) + (t - (m : ℝ)) * (((range (m + 1)).filter P).card : ℝ) := by
    rw [Hsum_eq_sum_range_max P (by linarith [Nat.cast_nonneg (α := ℝ) H₁]) (N := m + 1) (by dsimp [m]; omega),
        Hsum_eq_sum_range_max P (Nat.cast_nonneg m) (N := m + 1) (by rw [Nat.floor_natCast]; omega)]
    have h1 : ∑ x ∈ (range (m + 1)).filter P, max 0 (t - (x : ℝ)) =
        ∑ x ∈ (range (m + 1)).filter P, (max 0 ((m : ℝ) - (x : ℝ)) + (t - (m : ℝ))) := by
      apply sum_congr rfl; intro x hx
      have hxm : (x : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hx).1))
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  have hslope : (((range (m + 1)).filter U).card : ℝ) - (((range (m + 1)).filter M).card : ℝ) -
      (((range (m + 1)).filter Y).card : ℝ) = (q₀ : ℝ) := by
    have h0 := hnat m hm_ge
    have h1 := hnat (m + 1) (by omega)
    rw [Hsum_nat_succ, Hsum_nat_succ, Hsum_nat_succ] at h1
    push_cast at h1; linarith
  have h0 := hnat m hm_ge
  rw [hlin_P U, hlin_P M, hlin_P Y]
  nlinarith [h0, hslope]

private theorem least_omission_log_cost {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let h (i : ℕ) := r i + C - (i + J)
    ∃ (invH : ℕ → ℕ) (K : ℝ) (H₀ : ℕ),
      (∀ k, 1 ≤ k → U (invH k) ∧ h (invH k) = k) ∧
      ∀ (N : ℕ) (A : ℝ), H₀ ≤ N → 0 ≤ A →
        (∀ s : ℝ, 0 ≤ s → s ≤ (N : ℝ) → (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ s / s2 + A / s2 + 1) →
        (1 / 2 : ℝ) * Real.log (N : ℝ) ≤
          (muLog / s2) * A +
          (∑ i ∈ (range N).filter U ∪ (Icc 1 N).image invH,
            if 1 ≤ i then
              Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ)))
            else 0) + K := by
  intro J C U h
  have hsurj (k : ℕ) : ∃ i, 1 ≤ k → U i ∧ h i = k := by
    by_cases hk : 1 ≤ k
    · obtain ⟨n, hle, hV⟩ := hleft (c - (k : ℤ)) (by omega)
      have habs := abs_le.mp hle
      let i : ℕ := (n + (c - (k : ℤ))).toNat
      have hi_int : (i : ℤ) = (n : ℤ) + (c - (k : ℤ)) := by dsimp [i]; omega
      have hi_le : i ≤ 2 * n := by omega
      have hr_eq : r i = n := by
        have ha_eq : a (n * n + i) = v := by
          have hV' := hV; unfold V at hV'
          have heq : ((n : ℤ) ^ 2 + (n : ℤ) + (c - (k : ℤ))).toNat = n * n + i := by
            rw [sq]; omega
          rw [heq] at hV'; exact hV'
        exact actual_left_injective (hr i).1 hi_le ((hr i).2.trans ha_eq.symm)
      refine ⟨i, fun _ => ⟨?_, ?_⟩⟩
      · dsimp [U, J, C]; omega
      · dsimp [h, J, C]; omega
    · exact ⟨0, fun h1 => False.elim (hk h1)⟩
  choose invH hinvH using hsurj
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  let M (x : ℕ) : Prop := ∃ i, U i ∧ r i + C = x + J
  let Y (x : ℕ) : Prop := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
  have hM_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : i₁ + h i₁ = i₂ + h i₂) : i₁ = i₂ :=
    row_inj_Y r hr (by dsimp [U, h] at h1 h2 heq; omega)
  have hM_iff (x : ℕ) : M x ↔ ∃ i, U i ∧ i + h i = x := by
    constructor <;> (rintro ⟨i, hUi, he⟩; exact ⟨i, hUi, by dsimp [U, h] at hUi he ⊢; omega⟩)
  have hY_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : i₁ + 2 * h i₁ = i₂ + 2 * h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inr (by dsimp [U, h] at h1 h2 heq; omega))
  have hY_iff (x : ℕ) : Y x ↔ ∃ i, U i ∧ i + 2 * h i = x := by
    constructor <;> (rintro ⟨i, hUi, he⟩; exact ⟨i, hUi, by dsimp [U, h] at hUi he ⊢; omega⟩)
  obtain ⟨H₁, q₀, z₀, hq₀, hline⟩ := single_omission_real_line r hr c mc
  let H₀ : ℕ := max H₁ 2
  have hH₀_ge1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (show 1 ≤ H₀ by dsimp [H₀]; omega)
  let K0 : ℝ := (1 / 2 : ℝ) * Real.log (H₀ : ℝ) + |((z₀ : ℝ))| + (2 * muLog + 2 * (H₀ : ℝ) + 4) +
    (if U 0 then 3 * (h 0 : ℝ) else 0) + 1
  refine ⟨invH, K0, H₀, hinvH, fun N A hN hA hcnt => ?_⟩
  have hHN : (H₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let N_big : ℕ := max (N + 1) ((Icc 1 (N + 1)).sup invH + 1)
  let D (t : ℝ) : ℝ := Hsum U t - t ^ 2 / (2 * s2)
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
      ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2 ≤
        (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
        (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 := by
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have ht_H1 : (H₁ : ℝ) ≤ t := le_trans (by exact_mod_cast le_max_left H₁ 2) ht.1
    have hfl_le : ⌊t⌋₊ ≤ N := by
      have : ⌊t⌋₊ ≤ ⌊(N : ℝ)⌋₊ := Nat.floor_mono ht.2
      rwa [Nat.floor_natCast] at this
    have hNbig : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invH + 1) ≤ N_big := by
      apply max_le
      · exact le_trans (by omega) (le_max_left _ _)
      · have hsup : (Icc 1 (⌊t⌋₊ + 1)).sup invH ≤ (Icc 1 (N + 1)).sup invH :=
          Finset.sup_mono (Icc_subset_Icc_right (by omega))
        exact le_trans (by omega) (le_max_right _ _)
    have hCA := CA_sum_identity U M h invH hh_pos hh_inj hinvH hM_inj hM_iff ht0 hNbig
    have hCB := CB_sum_identity U Y h invH hh_pos hh_inj hinvH hY_inj hY_iff ht0 hNbig
    have hL : Hsum U t - Hsum M t - Hsum Y t = (q₀ : ℝ) * t + (z₀ : ℝ) := hline t ht_H1
    have hFJ1 := (FJ_approx (mul_nonneg u0_pos.le ht0)).1
    have hFJ2 := (FJ_approx (div_nonneg (mul_nonneg v0_pos.le ht0) (by norm_num : (0 : ℝ) ≤ 2))).1
    have hsum_tri : (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) =
        (Hsum U (v0 * t) + FJ (u0 * t) - Hsum M t) +
        (Hsum U (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y t) := by
      rw [sum_add_distrib, hCA, hCB]
    have hq1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
    have hcore : (1 / 2 : ℝ) * t + (z₀ : ℝ) ≤
        (D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) := by
      rw [hsum_tri]; dsimp [D]
      have hquad : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
          (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) = 0 := by
        have hfac : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
            (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) =
            t ^ 2 * ((v0 ^ 2 + u0 ^ 2 - 1) / (2 * s2) + u0 ^ 2 / 2 + v0 ^ 2 / 4) := by ring
        rw [hfac, quad_cancel_1, mul_zero]
      have hlin : (u0 * t) / 2 + 2 * (v0 * t / 2 / 2) = (1 / 2 : ℝ) * t := by linear_combination (t / 2) * u0_add_v0
      nlinarith [hL, hFJ1, hFJ2, hquad, hlin, hq1, ht0]
    have hdiv := div_le_div_of_nonneg_right hcore (sq_nonneg t)
    have hsplit_rhs : ((D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 =
        (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
        (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 := add_div _ _ _
    linarith
  have hint_lhs : IntervalIntegrable (fun t : ℝ => ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_D : IntervalIntegrable (fun t : ℝ => (D t - D (u0 * t) - D (v0 * t)) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    have hDc : ContinuousOn D (Set.Icc 0 (N : ℝ)) :=
      (Hsum_continuousOn U (N : ℝ) hN_pos.le).sub ((continuous_pow 2).div_const _).continuousOn
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · refine ((hDc.mono (fun t ht => ⟨by linarith [ht.1, hH₀_pos], ht.2⟩)).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg u0_pos.le ht0, (mul_le_of_le_one_left ht0 u0_lt_one.le).trans ht.2⟩))).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg v0_pos.le ht0, (mul_le_of_le_one_left ht0 v0_lt_one.le).trans ht.2⟩))
    · intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_tr (i : ℕ) : IntervalIntegrable
      (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
        tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_sum : IntervalIntegrable (fun t : ℝ =>
      (∑ i ∈ (range N_big).filter U,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (continuousOn_finsetSum _ (fun i _ => by unfold tri; fun_prop))
      (continuous_pow 2).continuousOn (fun t ht => by have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity)
  have hint_le := integral_mono_on hHN hint_lhs (hint_D.add hint_sum) hpt
  rw [integral_add hint_D hint_sum] at hint_le
  have hlhs_eval : (1 / 2 : ℝ) * Real.log (N : ℝ) - (1 / 2 : ℝ) * Real.log (H₀ : ℝ) - |(z₀ : ℝ)| ≤
      ∫ t in (H₀ : ℝ)..(N : ℝ), ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2 := by
    have hrew : (fun t : ℝ => ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2) =
        (fun t : ℝ => (1 / 2 : ℝ) * t⁻¹ + (z₀ : ℝ) * t ^ (-2 : ℤ)) := by
      funext t; by_cases ht0 : t = 0
      · subst ht0; simp
      · rw [zpow_neg, zpow_two]; field_simp [ht0]
    rw [hrew]
    have hi1 : IntervalIntegrable (fun t : ℝ => (1 / 2 : ℝ) * t⁻¹) volume (H₀ : ℝ) (N : ℝ) := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
      exact continuousOn_const.mul (continuousOn_inv₀.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
    have hi2 : IntervalIntegrable (fun t : ℝ => (z₀ : ℝ) * t ^ (-2 : ℤ)) volume (H₀ : ℝ) (N : ℝ) := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
      exact continuousOn_const.mul (continuousOn_zpow₀ (-2) |>.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
    rw [integral_add hi1 hi2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hH₀_pos hN_pos,
        integral_zpow (Or.inr ⟨by norm_num, fun h0 => by rw [Set.uIcc_of_le hHN] at h0; linarith [h0.1, hH₀_pos]⟩)]
    have hlog : Real.log ((N : ℝ) / (H₀ : ℝ)) = Real.log (N : ℝ) - Real.log (H₀ : ℝ) :=
      Real.log_div hN_pos.ne' hH₀_pos.ne'
    have hinv_bd : (0 : ℝ) ≤ (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ ∧ (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ ≤ 1 := by
      constructor
      · have := inv_anti₀ hH₀_pos hHN; linarith
      · have h1 : (H₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH₀_ge1
        have h2 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
        linarith
    have hz_eval : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) =
        (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
      norm_num [zpow_neg_one]; ring
    rw [hlog, hz_eval]
    have hab := abs_le.mp (le_refl |(z₀ : ℝ)|)
    nlinarith [hinv_bd.1, hinv_bd.2, hab.1, hab.2]
  have hD_bd := D_integral_tel U (H₀ : ℝ) (N : ℝ) hH₀_ge1 hHN A hA hcnt
  have htri_sum_bd : ∫ t in (H₀ : ℝ)..(N : ℝ),
      (∑ i ∈ (range N_big).filter U,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 ≤
      (∑ i ∈ (range N).filter U ∪ (Icc 1 N).image invH,
        if 1 ≤ i then
          Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ)))
        else 0) + (if U 0 then 3 * (h 0 : ℝ) else 0) := by
    have hrew : (fun t : ℝ => (∑ i ∈ (range N_big).filter U,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2) =
        (fun t : ℝ => ∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2) := by
      funext t; rw [sum_div]
    rw [hrew, intervalIntegral.integral_finsetSum (fun i _ => hint_tr i)]
    let Active := (range N).filter U ∪ (Icc 1 N).image invH
    have hAct_sub : Active ⊆ (range N_big).filter U := by
      intro i hi
      rcases mem_union.mp hi with hi1 | hi2
      · exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hi1).1)
          (le_trans (by omega) (le_max_left _ _))), (mem_filter.mp hi1).2⟩
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi2
        have hk1 := (mem_Icc.mp hk).1; have hk2 := (mem_Icc.mp hk).2
        have hsup : invH k ≤ (Icc 1 (N + 1)).sup invH :=
          le_sup (f := invH) (mem_Icc.mpr ⟨hk1, by omega⟩)
        exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hsup (lt_of_lt_of_le (by omega) (le_max_right _ _))),
          (hinvH k hk1).1⟩
    have hsplit : ∑ i ∈ (range N_big).filter U,
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2 =
        ∑ i ∈ Active, ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2 := by
      rw [← sum_subset hAct_sub]
      intro i hi hnot
      have hUi : U i := (mem_filter.mp hi).2
      have hiN : N ≤ i := by
        by_contra! hlt
        exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hlt, hUi⟩))
      have hhN : N < h i := by
        by_contra! hle
        have hh1 : 1 ≤ h i := hh_pos i hUi
        have hinv_eq : invH (h i) = i := hh_inj _ _ (hinvH (h i) hh1).1 hUi (hinvH (h i) hh1).2
        exact hnot (mem_union_right _ (mem_image.mpr ⟨h i, mem_Icc.mpr ⟨hh1, hle⟩, hinv_eq⟩))
      have hzero : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2)
          (fun _ => (0 : ℝ)) (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
        intro t ht; rw [Set.uIcc_of_le hHN] at ht
        dsimp only
        rw [two_tri_zero_of_ge (by linarith [ht.1, hH₀_pos]) ht.2 (Nat.cast_le.mpr hiN) (Nat.cast_le.mpr hhN.le), zero_div]
      rw [integral_congr hzero]; simp
    rw [hsplit]
    have hterm (i : ℕ) (hi : i ∈ Active) :
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2 ≤
        (if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) +
        (if i = 0 then (if U 0 then 3 * (h 0 : ℝ) else 0) else 0) := by
      have hUi : U i := (mem_filter.mp (hAct_sub hi)).2
      have hh_posR : (0 : ℝ) < (h i : ℝ) := by exact_mod_cast (hh_pos i hUi)
      by_cases hi0 : i = 0
      · subst hi0
        simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add, hUi]
        have htri0 (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
            (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ)) +
             tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ))) / t ^ 2 ≤
            (3 * (h 0 : ℝ)) * t ^ (-2 : ℤ) := by
          have ht_pos : 0 < t := lt_of_lt_of_le hH₀_pos ht.1
          have htri_le (a b : ℝ) (ha : 0 ≤ a) : tri a b ≤ max 0 (-b) := by
            unfold tri
            rw [max_eq_right ha]
            have h1 : a + b ≤ max 0 (a + b) := le_max_right _ _
            rcases le_total 0 b with hb | hb
            · rw [max_eq_right hb, max_eq_right (by linarith)]
              linarith [le_max_left (0 : ℝ) (-b)]
            · rw [max_eq_left hb]
              linarith [le_max_right (0 : ℝ) (-b)]
          have h1 : tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ)) ≤ (h 0 : ℝ) := by
            have hv0t : 0 ≤ v0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg v0_pos.le ht_pos.le
            have hu0t : 0 ≤ u0 * t := mul_nonneg u0_pos.le ht_pos.le
            calc tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ))
                ≤ max 0 (-(u0 * t - (h 0 : ℝ))) := htri_le _ _ hv0t
              _ ≤ (h 0 : ℝ) := max_le hh_posR.le (by linarith)
          have h2 : tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ)) ≤ 2 * (h 0 : ℝ) := by
            have hu0t : 0 ≤ u0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg u0_pos.le ht_pos.le
            have hv0t : 0 ≤ v0 * t := mul_nonneg v0_pos.le ht_pos.le
            calc tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ))
                ≤ max 0 (-(v0 * t - 2 * (h 0 : ℝ))) := htri_le _ _ hu0t
              _ ≤ 2 * (h 0 : ℝ) := max_le (by linarith) (by linarith)
          have h3 : (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ)) +
              tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ))) / t ^ 2 ≤ (3 * (h 0 : ℝ)) / t ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
          have h4 : (3 * (h 0 : ℝ)) / t ^ 2 = (3 * (h 0 : ℝ)) * t ^ (-2 : ℤ) := by
            rw [zpow_neg, zpow_two]; field_simp [ht_pos.ne']
          linarith
        have hint_r : IntervalIntegrable (fun t : ℝ => (3 * (h 0 : ℝ)) * t ^ (-2 : ℤ)) volume (H₀ : ℝ) (N : ℝ) := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
          exact continuousOn_const.mul (continuousOn_zpow₀ (-2) |>.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
        have hle := integral_mono_on hHN (hint_tr 0) hint_r htri0
        rw [intervalIntegral.integral_const_mul,
            integral_zpow (Or.inr ⟨by norm_num, fun h0 => by rw [Set.uIcc_of_le hHN] at h0; linarith [h0.1, hH₀_pos]⟩)] at hle
        have heval : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) ≤ 1 := by
          have : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) =
              (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ := by norm_num [zpow_neg_one]; ring
          rw [this]
          have h1 : (H₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH₀_ge1
          have h2 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
          linarith
        nlinarith [hh_posR]
      · have hi1 : 1 ≤ i := by omega
        simp only [hi1, ↓reduceIte, hi0, add_zero]
        by_cases hleN : (i : ℝ) ≤ max (N : ℝ) (s2 * (h i : ℝ))
        · rw [min_eq_left hleN]
          exact two_tri_div_sq_integral_le (by exact_mod_cast hi1) hh_posR hH₀_pos hHN
        · push Not at hleN
          rw [min_eq_right hleN.le]
          have hiN : (N : ℝ) ≤ (i : ℝ) := le_trans (le_max_left _ _) hleN.le
          have hcongr : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
              tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2)
              (fun t : ℝ => (tri (v0 * t - max (N : ℝ) (s2 * (h i : ℝ))) (u0 * t - (h i : ℝ)) +
              tri (u0 * t - max (N : ℝ) (s2 * (h i : ℝ))) (v0 * t - 2 * (h i : ℝ))) / t ^ 2)
              (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
            intro t ht; rw [Set.uIcc_of_le hHN] at ht
            dsimp only
            rw [two_tri_trunc_eq (by linarith [ht.1, hH₀_pos]) ht.2 hh_posR.le hiN]
          rw [integral_congr hcongr]
          exact two_tri_div_sq_integral_le (lt_of_lt_of_le hN_pos (le_max_left _ _)) hh_posR hH₀_pos hHN
    have hsum := sum_le_sum hterm
    rw [sum_add_distrib] at hsum
    have h0_le : (∑ i ∈ Active, if i = 0 then (if U 0 then 3 * (h 0 : ℝ) else 0) else 0) ≤
        if U 0 then 3 * (h 0 : ℝ) else 0 := by
      rw [sum_ite_eq']
      by_cases h0 : 0 ∈ Active
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases hU0 : U 0
        · simp only [hU0, ↓reduceIte]; positivity
        · simp [hU0]
    linarith
  dsimp [K0]
  linarith [hlhs_eval, hint_le, hD_bd, htri_sum_bd]


end Sec_LogCostMain

end Sec_LogCostAll

section Sec_ShiftFreeAll
open Diag

section Sec_ShiftFreeElem

private lemma u0_mul_v0_lt_quarter : u0 * v0 < 1 / 4 := by
  have h1 : u0 * v0 = 3 * s2 - 4 := by
    unfold u0 v0; nlinarith [s2_sq]
  linarith [s2_lt_1415]

private lemma Phi_le_quad {z : ℝ} (hz : 0 < z) :
    Phi z ≤ u0 * v0 * (z - 1) ^ 2 / z := by
  unfold Phi
  have hnn : 0 ≤ u0 * v0 * (z - 1) ^ 2 / z := by
    have := u0_pos; have := v0_pos; positivity
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + u0 * v0 * (z - 1) ^ 2 / z by linarith)
  linarith

private lemma log_le_four_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hsq1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hsq1
  have hle := Real.log_le_sub_one_of_pos hsq2
  rw [Real.log_sqrt hsq1.le, Real.log_sqrt hx.le] at hle
  linarith

private lemma log_sq_le_16_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h4 := log_le_four_sqrt_sqrt hx0
  have hsq : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  nlinarith [Real.sqrt_nonneg (Real.sqrt x)]

private lemma sum_inv_sq_le (M : ℕ) :
    ∑ k ∈ Icc 2 M, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 - 1 / ((max 1 M : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hnot : m + 1 ∉ Icc 2 m := by simp
      rw [hIcc, sum_insert hnot]
      have hmax1 : max 1 m = m := max_eq_right hm1
      have hmax2 : max 1 (m + 1) = m + 1 := max_eq_right (by omega)
      rw [hmax1] at ih
      rw [hmax2]
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          field_simp [hm_pos.ne', hm1_pos.ne']; push_cast; ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (mul_pos hm_pos hm1_pos)
        push_cast; nlinarith
      linarith

private lemma sum_inv_mul_sqrt_le (M : ℕ) :
    ∑ k ∈ Icc 2 M, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
      2 - 2 / Real.sqrt ((max 1 M : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hnot : m + 1 ∉ Icc 2 m := by simp
      rw [hIcc, sum_insert hnot]
      have hmax1 : max 1 m = m := max_eq_right hm1
      have hmax2 : max 1 (m + 1) = m + 1 := max_eq_right (by omega)
      rw [hmax1] at ih
      rw [hmax2]
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hsm1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
      have hsm_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have hsq_diff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
        have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hm1_pos.le
        have h2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        push_cast at h1 ⊢; nlinarith
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
          2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        have hsum_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by linarith
        have hnum : 2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
            2 / (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
              (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by
          field_simp [hsm_pos.ne', hsm1_pos.ne', hsum_pos.ne']
          linarith [hsq_diff]
        rw [hnum]
        have hden_pos : 0 < Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by positivity
        have hden_le : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤
            2 * (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
          have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
            Real.mul_self_sqrt hm1_pos.le
          have h1 : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
            nlinarith [hsm_le, hsm1_pos, hsq1]
          have h2 : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
            linarith
          nlinarith [h1, h2, hsm_pos, hsm1_pos]
        rw [div_le_div_iff₀ (mul_pos hm1_pos hsm1_pos) hden_pos]
        linarith
      linarith

private lemma log_six_le_two : Real.log 6 ≤ 2 := by
  have h3 : Real.log 3 ≤ 6 / 5 := by
    have : (3 : ℝ) ≤ Real.exp (6 / 5) := by
      have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hexp
      linarith
    have := Real.log_le_log (by norm_num) this
    rwa [Real.log_exp] at this
  have h2 : Real.log 2 ≤ 4 / 5 := by
    have : (2 : ℝ) ≤ Real.exp (4 / 5) := by
      have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hexp
      linarith
    have := Real.log_le_log (by norm_num) this
    rwa [Real.log_exp] at this
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

end Sec_ShiftFreeElem

section Sec_ShiftFreeHelpers

private lemma shift_free_early_cnt (U : ℕ → Prop) [DecidablePred U] (h invH : ℕ → ℕ)
    (hh_pos : ∀ i, U i → 1 ≤ h i)
    (hh_inj : ∀ i₁ i₂, U i₁ → U i₂ → h i₁ = h i₂ → i₁ = i₂)
    (hinv_eq : ∀ i, U i → invH (h i) = i)
    (C₁ : ℝ) (hC₁_nn : 0 ≤ C₁)
    (hearly_k : ∀ k : ℕ, 1 ≤ k → s2 * (k : ℝ) - (invH k : ℝ) ≤ Real.log (k : ℝ) + C₁)
    (N : ℕ) (hN : max (Nat.ceil C₁ + 2) 2 ≤ N)
    (s : ℝ) (hs0 : 0 ≤ s) (hsN : s ≤ (N : ℝ)) :
    (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤
      s / s2 + (Real.log (N : ℝ) + C₁ + 2) / s2 + 1 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hC1_le_N : C₁ ≤ (N : ℝ) := by
    have h1 : C₁ ≤ (Nat.ceil C₁ : ℝ) := Nat.le_ceil C₁
    have h2 : (Nat.ceil C₁ : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
    linarith
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  let B : ℕ := ⌊(s + (Real.log (N : ℝ) + C₁ + 2)) / s2⌋₊
  have hinj : Set.InjOn h (((range (⌊s⌋₊ + 1)).filter U : Finset ℕ) : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    exact hh_inj i₁ i₂ (mem_filter.mp hi₁).2 (mem_filter.mp hi₂).2 heq
  have hmaps : (((range (⌊s⌋₊ + 1)).filter U).image h) ⊆ Icc 1 B := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    have hUi : U i := (mem_filter.mp hi).2
    have hk1 : 1 ≤ h i := hh_pos i hUi
    have hi_le_s : (i : ℝ) ≤ s := by
      have h1 : i ≤ ⌊s⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hi).1)
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le hs0)
    have he := hearly_k (h i) hk1
    rw [hinv_eq i hUi] at he
    have hk_pos : (0 : ℝ) < (h i : ℝ) := by exact_mod_cast hk1
    have hlog_le_k : Real.log (h i : ℝ) ≤ (h i : ℝ) :=
      (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
    have hu0_ge : (1 / 3 : ℝ) ≤ u0 := by unfold u0; linarith [s2_gt]
    have hk_crude : (h i : ℝ) ≤ 6 * (N : ℝ) := by
      have h1 : u0 * (h i : ℝ) ≤ (i : ℝ) + C₁ := by unfold u0; linarith
      nlinarith [hi_le_s, hsN, hC1_le_N, hu0_ge]
    have hlog_hi : Real.log (h i : ℝ) ≤ Real.log (N : ℝ) + 2 := by
      have h1 : Real.log (h i : ℝ) ≤ Real.log (6 * (N : ℝ)) :=
        Real.log_le_log hk_pos hk_crude
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      linarith [log_six_le_two]
    have hk_le_frac : (h i : ℝ) ≤ (s + (Real.log (N : ℝ) + C₁ + 2)) / s2 := by
      rw [le_div_iff₀ s2_pos]; linarith
    exact mem_Icc.mpr ⟨hk1, Nat.le_floor hk_le_frac⟩
  have hcard : ((range (⌊s⌋₊ + 1)).filter U).card ≤ B := by
    calc ((range (⌊s⌋₊ + 1)).filter U).card
        = (((range (⌊s⌋₊ + 1)).filter U).image h).card := (card_image_of_injOn hinj).symm
      _ ≤ (Icc 1 B).card := card_le_card hmaps
      _ = B := by rw [Nat.card_Icc]; omega
  have hB_le : (B : ℝ) ≤ (s + (Real.log (N : ℝ) + C₁ + 2)) / s2 :=
    Nat.floor_le (div_nonneg (by linarith) s2_pos.le)
  have hcardR : (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hcard
  have hdiv_add : (s + (Real.log (N : ℝ) + C₁ + 2)) / s2 =
      s / s2 + (Real.log (N : ℝ) + C₁ + 2) / s2 := add_div _ _ _
  linarith

private lemma early_phi_pointwise {k i : ℕ} {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hk_gt : max (Nat.ceil ((2 * (4 + C₁)) ^ 2) + 4) 4 < k)
    (hi1 : 1 ≤ i) (hi_le : (i : ℝ) ≤ s2 * (k : ℝ))
    (he_i : s2 * (k : ℝ) - (i : ℝ) ≤ Real.log (k : ℝ) + C₁) :
    Phi ((i : ℝ) / (s2 * (k : ℝ))) ≤
      12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / (k : ℝ) ^ 2 := by
  have hk_ge4 : 4 ≤ k := by omega
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge4
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ge_sq : (2 * (4 + C₁)) ^ 2 ≤ (k : ℝ) := by
    have h1 : (2 * (4 + C₁)) ^ 2 ≤ (Nat.ceil ((2 * (4 + C₁)) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((2 * (4 + C₁)) ^ 2) : ℝ) + 4 ≤ (k : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) hk_gt.le
    linarith
  have hsq_ge : 2 * (4 + C₁) ≤ Real.sqrt (k : ℝ) := by
    have hnn : 0 ≤ 2 * (4 + C₁) := by linarith
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hk_ge_sq
  have hsq4_le : Real.sqrt (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) := by
    have hge1 : 1 ≤ Real.sqrt (k : ℝ) := by nlinarith
    calc Real.sqrt (Real.sqrt (k : ℝ)) ≤ Real.sqrt (Real.sqrt (k : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt (k : ℝ) := Real.sqrt_sq (by linarith)
  have hlog_le := log_le_four_sqrt_sqrt hk_pos
  have hdev_le : Real.log (k : ℝ) + C₁ ≤ (1 / 2 : ℝ) * (k : ℝ) := by
    have hsq_mul : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
      Real.mul_self_sqrt hk_pos.le
    have h1 : Real.log (k : ℝ) + C₁ ≤ (4 + C₁) * Real.sqrt (k : ℝ) := by
      have hge1 : 1 ≤ Real.sqrt (k : ℝ) := by nlinarith
      nlinarith [hlog_le, hsq4_le, hC₁_nn]
    nlinarith [hsq_ge, hsq_mul, h1]
  have hi_ge : (1 / 2 : ℝ) * (k : ℝ) ≤ (i : ℝ) := by
    nlinarith [s2_gt, hk_pos, he_i, hdev_le]
  let z := (i : ℝ) / (s2 * (k : ℝ))
  have hz_ge : (1 / 3 : ℝ) ≤ z := by
    dsimp [z]; rw [div_le_div_iff₀ (by norm_num) (mul_pos s2_pos hk_pos)]
    nlinarith [s2_lt, hi_ge]
  have hz_pos : 0 < z := by linarith
  have hphi_q := Phi_le_quad hz_pos
  have h1mz : (z - 1) ^ 2 = (s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2) := by
    dsimp [z]
    field_simp [s2_pos.ne', hk_pos.ne']
    nlinarith [s2_sq]
  have hdev_sq : (s2 * (k : ℝ) - (i : ℝ)) ^ 2 ≤ 2 * (Real.log (k : ℝ)) ^ 2 + 2 * C₁ ^ 2 := by
    have hnn : 0 ≤ s2 * (k : ℝ) - (i : ℝ) := by linarith
    have hsq : (s2 * (k : ℝ) - (i : ℝ)) ^ 2 ≤ (Real.log (k : ℝ) + C₁) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.log (k : ℝ) - C₁)]
  have hlog_sq := log_sq_le_16_sqrt (show (1 : ℝ) ≤ (k : ℝ) by linarith)
  have huv : u0 * v0 < 1 / 4 := u0_mul_v0_lt_quarter
  have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
  have hphi_bd1 : Phi z ≤ (3 / 8 : ℝ) * (s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by
    have hprod_nn : 0 ≤ u0 * v0 * (z - 1) ^ 2 := mul_nonneg huv_nn (sq_nonneg _)
    have hdiv_le : u0 * v0 * (z - 1) ^ 2 / z ≤ 3 * u0 * v0 * (z - 1) ^ 2 := by
      rw [div_le_iff₀ hz_pos]
      have h1 : u0 * v0 * (z - 1) ^ 2 * 1 ≤ u0 * v0 * (z - 1) ^ 2 * (3 * z) :=
        mul_le_mul_of_nonneg_left (by linarith) hprod_nn
      linarith
    have hdiv_le2 : u0 * v0 * (z - 1) ^ 2 / z ≤
        3 * u0 * v0 * ((s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2)) := by
      rwa [← h1mz]
    have hsq_nn : 0 ≤ (s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by positivity
    have hrew1 : 3 * u0 * v0 * ((s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2)) =
        (3 / 2 * (u0 * v0)) * ((s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2) := by ring
    have hrew2 : (3 / 8 : ℝ) * (s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2 =
        (3 / 8 : ℝ) * ((s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2) := by ring
    have hfrac : 3 * u0 * v0 * ((s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2)) ≤
        (3 / 8 : ℝ) * (s2 * (k : ℝ) - (i : ℝ)) ^ 2 / (k : ℝ) ^ 2 := by
      rw [hrew1, hrew2]; nlinarith only [huv, hsq_nn]
    exact hphi_q.trans (hdiv_le2.trans hfrac)
  have hnum : (3 / 8 : ℝ) * (s2 * (k : ℝ) - (i : ℝ)) ^ 2 ≤
      12 * Real.sqrt (k : ℝ) + C₁ ^ 2 := by nlinarith only [hdev_sq, hlog_sq]
  have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg (k : ℝ))
  have hrhs : (12 * Real.sqrt (k : ℝ) + C₁ ^ 2) / (k : ℝ) ^ 2 =
      12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / (k : ℝ) ^ 2 := by
    have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsq_sq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    field_simp [hk_pos.ne', hsq_pos.ne']
    nlinarith only [hsq_sq]
  have _ := hi1
  linarith only [hphi_bd1, hdiv, hrhs]

private lemma shift_free_early_phi_bd (U : ℕ → Prop) [DecidablePred U] (h invH : ℕ → ℕ)
    (hh_pos : ∀ i, U i → 1 ≤ h i)
    (hh_inj : ∀ i₁ i₂, U i₁ → U i₂ → h i₁ = h i₂ → i₁ = i₂)
    (hinv_eq : ∀ i, U i → invH (h i) = i)
    (C₁ : ℝ) (hC₁_nn : 0 ≤ C₁)
    (hearly_k : ∀ k : ℕ, 1 ≤ k → s2 * (k : ℝ) - (invH k : ℝ) ≤ Real.log (k : ℝ) + C₁)
    (N : ℕ) (Early : Finset ℕ)
    (hE_U : ∀ i ∈ Early, U i) (hE_le : ∀ i ∈ Early, (i : ℝ) ≤ s2 * (h i : ℝ)) :
    let K_e := max (Nat.ceil ((2 * (4 + C₁)) ^ 2) + 4) 4
    (∑ i ∈ Early,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      (∑ k ∈ Icc 1 K_e, if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) +
        24 + C₁ ^ 2 := by
  intro K_e
  have hinj_E : Set.InjOn h (Early : Set ℕ) := fun i₁ h1 i₂ h2 heq =>
    hh_inj i₁ i₂ (hE_U i₁ h1) (hE_U i₂ h2) heq
  let E_k := Early.image h
  have hrew_E : (∑ i ∈ Early,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      ∑ k ∈ E_k, (if k ≤ K_e then (if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0)
        else 12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2)) := by
    rw [sum_image hinj_E]
    apply sum_le_sum; intro i hi
    have hUi : U i := hE_U i hi
    have hi_le : (i : ℝ) ≤ s2 * (h i : ℝ) := hE_le i hi
    have hk1 : 1 ≤ h i := hh_pos i hUi
    have hmin_eq : min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) = (i : ℝ) :=
      min_eq_left (hi_le.trans (le_max_right _ _))
    rw [hmin_eq, hinv_eq i hUi]
    by_cases hks : h i ≤ K_e
    · simp only [hks, ↓reduceIte]; exact le_rfl
    · simp only [hks, ↓reduceIte]
      by_cases hi1 : 1 ≤ i
      · simp only [hi1, ↓reduceIte]
        have he_i := hearly_k (h i) hk1
        rw [hinv_eq i hUi] at he_i
        exact early_phi_pointwise hC₁_nn (by omega) hi1 hi_le he_i
      · simp only [hi1, ↓reduceIte]; positivity
  let M_max := E_k.sup id + 2
  have hEk_sub1 : E_k.filter (fun k => k ≤ K_e) ⊆ Icc 1 K_e := by
    intro k hk
    obtain ⟨hkE, hkle⟩ := mem_filter.mp hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hkE
    exact mem_Icc.mpr ⟨hh_pos i (hE_U i hi), hkle⟩
  have hEk_sub2 : E_k.filter (fun k => ¬ (k ≤ K_e)) ⊆ Icc 2 M_max := by
    intro k hk
    obtain ⟨hkE, hkgt⟩ := mem_filter.mp hk
    have hk2 : 2 ≤ k := by dsimp [K_e] at hkgt; omega
    have hkle : k ≤ M_max := le_trans (le_sup (f := id) hkE) (by dsimp [M_max]; omega)
    exact mem_Icc.mpr ⟨hk2, hkle⟩
  have hsplit_Ek : (∑ k ∈ E_k, (if k ≤ K_e then (if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0)
        else 12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2))) =
      (∑ k ∈ E_k.filter (fun k => k ≤ K_e), if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) +
      (∑ k ∈ E_k.filter (fun k => ¬ (k ≤ K_e)), (12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2))) := by
    rw [← sum_filter_add_sum_filter_not E_k (fun k => k ≤ K_e)]
    congr 1
    · apply sum_congr rfl; intro k hk; simp [(mem_filter.mp hk).2]
    · apply sum_congr rfl; intro k hk; simp [(mem_filter.mp hk).2]
  have h1_le : (∑ k ∈ E_k.filter (fun k => k ≤ K_e), if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) ≤
      ∑ k ∈ Icc 1 K_e, if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0 := by
    apply sum_le_sum_of_subset_of_nonneg hEk_sub1
    intro k hk _
    split_ifs with h1
    · have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
      have hi1 : (0 : ℝ) < (invH k : ℝ) := by exact_mod_cast h1
      exact Phi_nonneg (div_pos hi1 (mul_pos s2_pos hk1))
    · exact le_rfl
  have h2_le : (∑ k ∈ E_k.filter (fun k => ¬ (k ≤ K_e)),
        (12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2))) ≤ 24 + C₁ ^ 2 := by
    have hsub : (∑ k ∈ E_k.filter (fun k => ¬ (k ≤ K_e)),
          (12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2))) ≤
        ∑ k ∈ Icc 2 M_max, (12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2)) :=
      sum_le_sum_of_subset_of_nonneg hEk_sub2 (fun k _ _ => by positivity)
    have hsum_rhs : ∑ k ∈ Icc 2 M_max, (12 / ((k : ℝ) * Real.sqrt (k : ℝ)) + C₁ ^ 2 / ((k : ℝ) ^ 2)) =
        (∑ k ∈ Icc 2 M_max, 12 / ((k : ℝ) * Real.sqrt (k : ℝ))) +
        (∑ k ∈ Icc 2 M_max, C₁ ^ 2 / ((k : ℝ) ^ 2)) := sum_add_distrib
    have hA_eq : ∑ k ∈ Icc 2 M_max, 12 / ((k : ℝ) * Real.sqrt (k : ℝ)) =
        12 * ∑ k ∈ Icc 2 M_max, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    have hB_eq : ∑ k ∈ Icc 2 M_max, C₁ ^ 2 / ((k : ℝ) ^ 2) =
        C₁ ^ 2 * ∑ k ∈ Icc 2 M_max, (1 : ℝ) / ((k : ℝ) ^ 2) := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    have hA_bd := sum_inv_mul_sqrt_le M_max
    have hB_bd := sum_inv_sq_le M_max
    have hA_2 : ∑ k ∈ Icc 2 M_max, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 := by
      have : 0 ≤ 2 / Real.sqrt ((max 1 M_max : ℕ) : ℝ) := by positivity
      linarith
    have hB_1 : ∑ k ∈ Icc 2 M_max, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 := by
      have : 0 ≤ 1 / ((max 1 M_max : ℕ) : ℝ) := by positivity
      linarith
    nlinarith only [hsub, hsum_rhs, hA_eq, hB_eq, hA_2, hB_1, sq_nonneg C₁]
  linarith [hrew_E, hsplit_Ek, h1_le, h2_le]


end Sec_ShiftFreeHelpers

section Sec_ShiftFreeL1Helpers

private lemma late_phi_l1_pointwise {k g xg : ℕ} {c : ℤ} {δ : ℝ}
    (hδ : 0 < δ)
    (hk_pos_n : 0 < k) (hg_pos_n : 0 < g)
    (habs_le : 20 * c.natAbs ≤ k) (hg_int : (g : ℤ) = (k : ℤ) - c)
    (hk_late : s2 * (k : ℝ) < (xg : ℝ))
    (hupper : (xg : ℝ) ≤ (1 + δ) * s2 * (g : ℝ)) :
    u0 * v0 * ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
      δ * (max 0 ((xg : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) +
        121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  have hgR : (g : ℝ) = (k : ℝ) - (c : ℝ) := by exact_mod_cast hg_int
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_n
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos_n
  have huv_lt : u0 * v0 < 1 / 4 := u0_mul_v0_lt_quarter
  have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
  have hg_le_k : (g : ℝ) ≤ (21 / 20 : ℝ) * (k : ℝ) := by
    have h1 : 20 * (c.natAbs : ℝ) ≤ (k : ℝ) := by exact_mod_cast habs_le
    have hc_ge : -(c.natAbs : ℝ) ≤ (c : ℝ) := by
      have : -(c.natAbs : ℤ) ≤ c := by omega
      exact_mod_cast this
    linarith
  have hsq_eq : ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 =
      ((xg : ℝ) - s2 * (k : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2) := by
    field_simp [s2_pos.ne', hk_pos.ne']
    nlinarith [s2_sq]
  have hshift_eq : (xg : ℝ) - s2 * (k : ℝ) = ((xg : ℝ) - s2 * (g : ℝ)) - s2 * (c : ℝ) := by
    rw [hgR]; ring
  have hdiff_pos : 0 < (xg : ℝ) - s2 * (k : ℝ) := by linarith
  by_cases hsmall : max 0 ((xg : ℝ) - s2 * (g : ℝ)) ≤ 10 * s2 * |(c : ℝ)|
  · -- Small deviation: `0 < xg - s2 * k ≤ 11 * s2 * |c|`, hence `≤ 121 * u0 * v0 * c² / k²`!
    have hle11 : (xg : ℝ) - s2 * (k : ℝ) ≤ 11 * s2 * |(c : ℝ)| := by
      have h1 : (xg : ℝ) - s2 * (g : ℝ) ≤ max 0 ((xg : ℝ) - s2 * (g : ℝ)) := le_max_right _ _
      have h2 : -(c : ℝ) ≤ |(c : ℝ)| := neg_le_abs (c : ℝ)
      nlinarith [s2_pos]
    have hsq_le : ((xg : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ 242 * (c : ℝ) ^ 2 := by
      have h1 : ((xg : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ (11 * s2 * |(c : ℝ)|) ^ 2 := by
        have hnn : 0 ≤ 11 * s2 * |(c : ℝ)| := mul_nonneg (mul_nonneg (by norm_num) s2_pos.le) (abs_nonneg _)
        nlinarith
      have h2 : (11 * s2 * |(c : ℝ)|) ^ 2 = 242 * (c : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, s2_sq, sq_abs]; ring
      linarith
    rw [hsq_eq]
    have h1 : u0 * v0 * (((xg : ℝ) - s2 * (k : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2)) ≤
        121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right hsq_le (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) ^ 2)
      have hmul := mul_le_mul_of_nonneg_left hdiv huv_nn
      have hrew : u0 * v0 * (242 * (c : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2)) =
          121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by ring
      linarith
    have hnn1 : 0 ≤ δ * (max 0 ((xg : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) := by
      have : 0 ≤ max 0 ((xg : ℝ) - s2 * (g : ℝ)) := le_max_left _ _
      positivity
    linarith
  · -- Large deviation: `10 * s2 * |c| < xg - s2 * g ≤ δ * s2 * g`!
    push Not at hsmall
    have hdg_pos : 0 < (xg : ℝ) - s2 * (g : ℝ) := by
      have hnn : 0 ≤ 10 * s2 * |(c : ℝ)| := mul_nonneg (mul_nonneg (by norm_num) s2_pos.le) (abs_nonneg _)
      by_contra! hle
      rw [max_eq_left hle] at hsmall; linarith
    have hmax_eq : max 0 ((xg : ℝ) - s2 * (g : ℝ)) = (xg : ℝ) - s2 * (g : ℝ) := max_eq_right hdg_pos.le
    rw [hmax_eq] at hsmall ⊢
    have hle_11_10 : (xg : ℝ) - s2 * (k : ℝ) ≤ (11 / 10 : ℝ) * ((xg : ℝ) - s2 * (g : ℝ)) := by
      have h2 : -(c : ℝ) ≤ |(c : ℝ)| := neg_le_abs (c : ℝ)
      nlinarith only [hshift_eq, hsmall, h2, s2_pos]
    have hdg_le_delta : (xg : ℝ) - s2 * (g : ℝ) ≤ δ * s2 * (g : ℝ) := by linarith only [hupper]
    have hdk_le_2delta : (xg : ℝ) - s2 * (k : ℝ) ≤ 2 * δ * (s2 * (k : ℝ)) := by
      have h1 : (xg : ℝ) - s2 * (k : ℝ) ≤ (11 / 10 : ℝ) * (δ * s2 * (g : ℝ)) := by
        linarith only [hle_11_10, hdg_le_delta]
      have hδs : 0 < δ * s2 := mul_pos hδ s2_pos
      have h2 : (δ * s2) * (g : ℝ) ≤ (δ * s2) * ((21 / 20 : ℝ) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hg_le_k hδs.le
      have h3 : 0 < (δ * s2) * (k : ℝ) := mul_pos hδs hk_pos
      linarith only [h1, h2, h3]
    have hratio_eq : (xg : ℝ) / (s2 * (k : ℝ)) - 1 = ((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ)) := by
      field_simp [s2_pos.ne', hk_pos.ne']
    have hratio_le : (xg : ℝ) / (s2 * (k : ℝ)) - 1 ≤ 2 * δ := by
      rw [hratio_eq, div_le_iff₀ (mul_pos s2_pos hk_pos)]
      exact hdk_le_2delta
    have hratio_nn : 0 ≤ (xg : ℝ) / (s2 * (k : ℝ)) - 1 := by
      rw [hratio_eq]; exact div_nonneg hdiff_pos.le (mul_pos s2_pos hk_pos).le
    have hsq_lin : ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
        (2 * δ) * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) := by
      have h1 : ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤ (2 * δ) * ((xg : ℝ) / (s2 * (k : ℝ)) - 1) := by
        nlinarith only [hratio_le, hratio_nn]
      rw [← hratio_eq]; exact h1
    have hstep1 : u0 * v0 * ((xg : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
        (1 / 2 : ℝ) * δ * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left hsq_lin huv_nn
      have hq_nn : 0 ≤ ((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ)) :=
        div_nonneg hdiff_pos.le (mul_pos s2_pos hk_pos).le
      have h2 : u0 * v0 * (2 * δ) ≤ (1 / 2 : ℝ) * δ := by nlinarith only [huv_lt, hδ]
      have h3 : (u0 * v0 * (2 * δ)) * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) ≤
          ((1 / 2 : ℝ) * δ) * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_right h2 hq_nn
      have hrew : u0 * v0 * ((2 * δ) * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ)))) =
          (u0 * v0 * (2 * δ)) * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) := by ring
      linarith only [h1, h3, hrew]
    have hstep2 : (1 / 2 : ℝ) * δ * (((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ))) ≤
        δ * (((xg : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) := by
      have h43 : (4 / 3 : ℝ) * (g : ℝ) ≤ s2 * (k : ℝ) := by
        have h1 : (20 / 21 : ℝ) * (g : ℝ) ≤ (k : ℝ) := by linarith only [hg_le_k]
        have h2 : (7 / 5 : ℝ) * ((20 / 21 : ℝ) * (g : ℝ)) ≤ s2 * (k : ℝ) := by
          nlinarith only [s2_gt, h1, hg_pos, hk_pos]
        linarith only [h2]
      have h43_pos : 0 < (4 / 3 : ℝ) * (g : ℝ) := mul_pos (by norm_num) hg_pos
      have hnum_le : ((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ)) ≤
          (11 / 10 : ℝ) * ((xg : ℝ) - s2 * (g : ℝ)) / ((4 / 3 : ℝ) * (g : ℝ)) := by
        have h1 : ((xg : ℝ) - s2 * (k : ℝ)) / (s2 * (k : ℝ)) ≤
            ((xg : ℝ) - s2 * (k : ℝ)) / ((4 / 3 : ℝ) * (g : ℝ)) :=
          div_le_div_of_nonneg_left hdiff_pos.le h43_pos h43
        have h2 : ((xg : ℝ) - s2 * (k : ℝ)) / ((4 / 3 : ℝ) * (g : ℝ)) ≤
            ((11 / 10 : ℝ) * ((xg : ℝ) - s2 * (g : ℝ))) / ((4 / 3 : ℝ) * (g : ℝ)) :=
          div_le_div_of_nonneg_right hle_11_10 h43_pos.le
        exact h1.trans h2
      have hmul := mul_le_mul_of_nonneg_left hnum_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hδ.le)
      have hrew : (1 / 2 : ℝ) * δ * (((11 / 10 : ℝ) * ((xg : ℝ) - s2 * (g : ℝ))) / ((4 / 3 : ℝ) * (g : ℝ))) =
          (33 / 80 : ℝ) * (δ * (((xg : ℝ) - s2 * (g : ℝ)) / (g : ℝ))) := by ring
      have hpos_r : 0 ≤ δ * (((xg : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) :=
        mul_nonneg hδ.le (div_nonneg hdg_pos.le hg_pos.le)
      linarith only [hmul, hrew, hpos_r]
    have hnn2 : 0 ≤ 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      have h121 : 0 ≤ 121 * (u0 * v0) * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) huv_nn) (sq_nonneg _)) (sq_nonneg _)
      have h121_eq : 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 =
          121 * (u0 * v0) * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by ring
      linarith only [h121, h121_eq]
    linarith only [hstep1, hstep2, hnn2]

private lemma shift_free_late_l1_bd (U : ℕ → Prop) [DecidablePred U] (h invH x : ℕ → ℕ)
    (c : ℤ) (g₀ g₁ K_sh N : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hKsh_ge : max (max (max (g₀ + c.toNat + 2) (20 * c.natAbs + 2)) (g₁ + c.toNat + 2)) 2 ≤ K_sh)
    (hh_pos : ∀ i, U i → 1 ≤ h i)
    (hh_inj : ∀ i₁ i₂, U i₁ → U i₂ → h i₁ = h i₂ → i₁ = i₂)
    (hinv_eq : ∀ i, U i → invH (h i) = i)
    (hinvH : ∀ k, 1 ≤ k → U (invH k) ∧ h (invH k) = k)
    (hshift_id : ∀ k, K_sh ≤ k →
      let g := ((k : ℤ) - c).toNat
      g₀ ≤ g ∧ 2 ≤ g ∧ g₁ ≤ g ∧ (g : ℤ) = (k : ℤ) - c ∧ invH k = x g)
    (hupper : ∀ g : ℕ, g₁ ≤ g → (x g : ℝ) ≤ (1 + δ) * s2 * (g : ℝ))
    (Late : Finset ℕ)
    (hL_sub : Late ⊆ (range N).filter U ∪ (Icc 1 N).image invH)
    (hL_U : ∀ i ∈ Late, U i) (hL_gt : ∀ i ∈ Late, s2 * (h i : ℝ) < (i : ℝ)) :
    (∑ i ∈ Late,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      (∑ k ∈ Icc 1 K_sh, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) +
        121 * u0 * v0 * (c : ℝ) ^ 2 +
        δ * ∑ g ∈ Icc g₀ (N + (-c).toNat),
          max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) := by
  have hinj_L : Set.InjOn h (Late : Set ℕ) := fun i₁ h1 i₂ h2 heq =>
    hh_inj i₁ i₂ (hL_U i₁ h1) (hL_U i₂ h2) heq
  let L_k := Late.image h
  have hLk_sub : L_k ⊆ Icc 1 N := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    have hAct_i := hL_sub hi
    have hgt := hL_gt i hi
    have hk1 : 1 ≤ h i := hh_pos i (hL_U i hi)
    have hkN : h i ≤ N := by
      rcases mem_union.mp hAct_i with hi1 | hi2
      · have hiN : (i : ℝ) < (N : ℝ) := by exact_mod_cast mem_range.mp (mem_filter.mp hi1).1
        have : (h i : ℝ) < (N : ℝ) := by nlinarith [s2_gt, hgt, hiN]
        exact_mod_cast this.le
      · obtain ⟨k', hk', heq⟩ := mem_image.mp hi2
        have : h i = k' := by rw [← heq]; exact (hinvH k' (mem_Icc.mp hk').1).2
        rw [this]; exact (mem_Icc.mp hk').2
    exact mem_Icc.mpr ⟨hk1, hkN⟩
  have hrew_L : (∑ i ∈ Late,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      ∑ k ∈ L_k, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 := by
    rw [sum_image hinj_L]
    apply sum_le_sum; intro i hi
    have hUi := hL_U i hi
    have hgt := hL_gt i hi
    have hk1 : 1 ≤ h i := hh_pos i hUi
    have hk_pos : (0 : ℝ) < (h i : ℝ) := by exact_mod_cast hk1
    rw [hinv_eq i hUi]
    split_ifs with hi1
    · let z := min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))
      have hz_ge1 : 1 ≤ z := by
        dsimp [z]; rw [one_le_div (mul_pos s2_pos hk_pos)]
        exact le_min hgt.le (le_max_right _ _)
      have hz_le : z ≤ (i : ℝ) / (s2 * (h i : ℝ)) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (mul_pos s2_pos hk_pos).le
      have hq := Phi_le_quad (show 0 < z by linarith)
      have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
      have hdiv_le : u0 * v0 * (z - 1) ^ 2 / z ≤ u0 * v0 * (z - 1) ^ 2 := by
        rw [div_le_iff₀ (show 0 < z by linarith)]
        have hprod_nn : 0 ≤ u0 * v0 * (z - 1) ^ 2 := mul_nonneg huv_nn (sq_nonneg _)
        have h1 := mul_le_mul_of_nonneg_left hz_ge1 hprod_nn
        linarith only [h1]
      have hsq_le : (z - 1) ^ 2 ≤ ((i : ℝ) / (s2 * (h i : ℝ)) - 1) ^ 2 := by
        nlinarith [hz_ge1, hz_le]
      exact hq.trans (hdiv_le.trans (mul_le_mul_of_nonneg_left hsq_le huv_nn))
    · have := u0_pos; have := v0_pos; positivity
  have hsplit_Lk : ∑ k ∈ L_k, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 =
      (∑ k ∈ L_k.filter (fun k => k ≤ K_sh), u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) +
      (∑ k ∈ L_k.filter (fun k => ¬ (k ≤ K_sh)), u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) :=
    (sum_filter_add_sum_filter_not L_k (fun k => k ≤ K_sh) _).symm
  have hL1 : ∑ k ∈ L_k.filter (fun k => k ≤ K_sh), u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
      ∑ k ∈ Icc 1 K_sh, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hLk_sub (mem_filter.mp hk).1)).1, (mem_filter.mp hk).2⟩
    · intro k _ _; have := u0_pos; have := v0_pos; positivity
  let L_big := L_k.filter (fun k => ¬ (k ≤ K_sh))
  have hL2_sub : L_big ⊆ Icc K_sh N := by
    intro k hk
    exact mem_Icc.mpr ⟨by have := (mem_filter.mp hk).2; omega, (mem_Icc.mp (hLk_sub (mem_filter.mp hk).1)).2⟩
  let shiftG (k : ℕ) : ℕ := ((k : ℤ) - c).toNat
  have hL2_term (k : ℕ) (hk : k ∈ L_big) :
      u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 ≤
        δ * (max 0 ((x (shiftG k) : ℝ) - s2 * (shiftG k : ℝ)) / (shiftG k : ℝ)) +
          121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
    have hk_ge : K_sh ≤ k := (mem_Icc.mp (hL2_sub hk)).1
    have hk_late : s2 * (k : ℝ) < (invH k : ℝ) := by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_filter.mp hk).1
      rw [hinv_eq i (hL_U i hi)]
      exact hL_gt i hi
    obtain ⟨_, hg2, hg1, hg_int, hinv_x⟩ := hshift_id k hk_ge
    rw [hinv_x] at hk_late ⊢
    have hk_pos_n : 0 < k := by
      have h2 : 2 ≤ K_sh := le_trans (le_max_right _ _) hKsh_ge
      omega
    have h20 : 20 * c.natAbs ≤ k := by
      have h1 : 20 * c.natAbs + 2 ≤ K_sh :=
        le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hKsh_ge
      omega
    exact late_phi_l1_pointwise hδ hk_pos_n (by dsimp [shiftG]; omega) h20 hg_int hk_late (hupper _ hg1)
  have hL2_sum := sum_le_sum hL2_term
  rw [sum_add_distrib] at hL2_sum
  have hinj_G : Set.InjOn shiftG (L_big : Set ℕ) := by
    intro k₁ h1 k₂ h2 heq
    have h1' := (hshift_id k₁ (mem_Icc.mp (hL2_sub h1)).1).2.2.2.1
    have h2' := (hshift_id k₂ (mem_Icc.mp (hL2_sub h2)).1).2.2.2.1
    dsimp [shiftG] at heq; omega
  have hG_sub : L_big.image shiftG ⊆ Icc g₀ (N + (-c).toNat) := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hg
    have hk_Icc := hL2_sub hk
    have hsh := hshift_id k (mem_Icc.mp hk_Icc).1
    have hkN : k ≤ N := (mem_Icc.mp hk_Icc).2
    refine mem_Icc.mpr ⟨hsh.1, ?_⟩
    dsimp [shiftG]; omega
  have hG_bd : (∑ k ∈ L_big, δ * (max 0 ((x (shiftG k) : ℝ) - s2 * (shiftG k : ℝ)) / (shiftG k : ℝ))) ≤
      δ * ∑ g ∈ Icc g₀ (N + (-c).toNat), max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) := by
    have h1 : (∑ k ∈ L_big, δ * (max 0 ((x (shiftG k) : ℝ) - s2 * (shiftG k : ℝ)) / (shiftG k : ℝ))) =
        δ * ∑ g ∈ L_big.image shiftG, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) := by
      rw [sum_image hinj_G, mul_sum]
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ hδ.le
    exact sum_le_sum_of_subset_of_nonneg hG_sub (fun g _ _ => div_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
  have hErr_sub : L_big ⊆ Icc 2 N := by
    intro k hk
    have hk_Icc := hL2_sub hk
    have h2 : 2 ≤ K_sh := le_trans (le_max_right _ _) hKsh_ge
    exact mem_Icc.mpr ⟨by have := (mem_Icc.mp hk_Icc).1; omega, (mem_Icc.mp hk_Icc).2⟩
  have hErr_bd : (∑ k ∈ L_big, 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2) ≤ 121 * u0 * v0 * (c : ℝ) ^ 2 := by
    have huv_nn : 0 ≤ 121 * u0 * v0 * (c : ℝ) ^ 2 := by
      have := u0_pos; have := v0_pos; positivity
    have hsub : (∑ k ∈ L_big, 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2) ≤
        ∑ k ∈ Icc 2 N, 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hErr_sub (fun k _ _ => by positivity)
    have hfac : ∑ k ∈ Icc 2 N, 121 * u0 * v0 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 =
        (121 * u0 * v0 * (c : ℝ) ^ 2) * ∑ k ∈ Icc 2 N, (1 : ℝ) / ((k : ℝ) ^ 2) := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    have hsq1 := sum_inv_sq_le N
    have hpos : (0 : ℝ) ≤ 1 / ((max 1 N : ℕ) : ℝ) := by positivity
    nlinarith [hsub, hfac, hsq1, hpos, huv_nn]
  linarith [hrew_L, hsplit_Lk, hL1, hL2_sum, hG_bd, hErr_bd]

end Sec_ShiftFreeL1Helpers

section Sec_ShiftFreeL1Main

private theorem least_omission_shift_free_l1_refuted {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (g₀ : ℕ) (x : ℕ → ℕ)
    (hx : ∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v)
    (C_e : ℝ) (hCe_nn : 0 ≤ C_e)
    (hearly : ∀ g : ℕ, g₀ ≤ g → 2 ≤ g →
      s2 * (g : ℝ) - (x g : ℝ) ≤ Real.log (g : ℝ) + C_e)
    (B_raw : ℝ)
    (hlate_l1 : ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
      (∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) ≤
        B_raw * Real.log (M : ℝ))
    (hupper_all : ∀ δ : ℝ, 0 < δ → ∃ g₁ : ℕ, ∀ g : ℕ, g₁ ≤ g →
      (x g : ℝ) ≤ (1 + δ) * s2 * (g : ℝ)) :
    False := by
  let B : ℝ := max B_raw 1
  have hB_ge1 : 1 ≤ B := le_max_right _ _
  have hB_ge_raw : B_raw ≤ B := le_max_left _ _
  let δ : ℝ := 1 / (500 * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g₁, hupper⟩ := hupper_all δ hδ
  let J := (-c).toNat
  let C := c.toNat
  let U (i : ℕ) := i + J < r i + C
  let h (i : ℕ) := r i + C - (i + J)
  obtain ⟨invH, K, H₀, hinvH, hlog⟩ := least_omission_log_cost r hr c mc hleft
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  have hinv_eq (i : ℕ) (hUi : U i) : invH (h i) = i :=
    hh_inj _ _ (hinvH (h i) (hh_pos i hUi)).1 hUi (hinvH (h i) (hh_pos i hUi)).2
  let K_sh : ℕ := max (max (max (g₀ + C + 2) (20 * c.natAbs + 2)) (g₁ + C + 2)) 2
  have hshift_id (k : ℕ) (hk : K_sh ≤ k) :
      let g := ((k : ℤ) - c).toNat
      g₀ ≤ g ∧ 2 ≤ g ∧ g₁ ≤ g ∧ (g : ℤ) = (k : ℤ) - c ∧ invH k = x g := by
    intro g
    have hk_ge1 : 1 ≤ k := by dsimp [K_sh] at hk; omega
    have hg_int : (g : ℤ) = (k : ℤ) - c := by dsimp [g, K_sh, C] at hk ⊢; omega
    have hg0 : g₀ ≤ g := by dsimp [K_sh, C] at hk; omega
    have hg2 : 2 ≤ g := by dsimp [K_sh, C] at hk; omega
    have hg1 : g₁ ≤ g := by dsimp [K_sh, C] at hk; omega
    have hV_eq := hx g hg0
    let n := x g + g
    have hi_le : x g ≤ 2 * n := by dsimp [n]; omega
    have ha_eq : a (n * n + x g) = v := by
      unfold V at hV_eq
      have heq_int : (n : ℤ) ^ 2 + (n : ℤ) + -(g : ℤ) = ((n * n + x g : ℕ) : ℤ) := by
        dsimp [n]; ring
      rw [heq_int, Int.toNat_natCast] at hV_eq
      exact hV_eq
    have hrx : r (x g) = n :=
      actual_left_injective (hr (x g)).1 hi_le ((hr (x g)).2.trans ha_eq.symm)
    have hUx : U (x g) := by dsimp [U, J, C]; omega
    have hhx : h (x g) = k := by dsimp [h, J, C]; omega
    have hinv_x : invH k = x g :=
      hh_inj _ _ (hinvH k hk_ge1).1 hUx ((hinvH k hk_ge1).2.trans hhx.symm)
    exact ⟨hg0, hg2, hg1, hg_int, hinv_x⟩
  let C₁ : ℝ := max (C_e + 1 + s2 * (c.natAbs : ℝ)) (s2 * (K_sh : ℝ))
  have hC₁_nn : 0 ≤ C₁ := le_trans (mul_nonneg s2_pos.le (Nat.cast_nonneg K_sh)) (le_max_right _ _)
  have hearly_k (k : ℕ) (hk : 1 ≤ k) :
      s2 * (k : ℝ) - (invH k : ℝ) ≤ Real.log (k : ℝ) + C₁ := by
    by_cases hbig : K_sh ≤ k
    · obtain ⟨hg0, hg2, _, hg_int, hinv_x⟩ := hshift_id k hbig
      have he := hearly ((k : ℤ) - c).toNat hg0 hg2
      rw [← hinv_x] at he
      have hgR : (((((k : ℤ) - c).toNat : ℕ) : ℝ)) = (k : ℝ) - (c : ℝ) := by exact_mod_cast hg_int
      have hc_le : (c : ℝ) ≤ (c.natAbs : ℝ) := by
        have h1 : (c : ℝ) ≤ ((c.natAbs : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
        simpa using h1
      have hg_le2k : ((((k : ℤ) - c).toNat : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        have : ((k : ℤ) - c).toNat ≤ 2 * k := by dsimp [K_sh] at hbig; omega
        exact_mod_cast this
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hg_pos : (0 : ℝ) < ((((k : ℤ) - c).toNat : ℕ) : ℝ) := by exact_mod_cast (show 0 < ((k : ℤ) - c).toNat by omega)
      have hlog_le : Real.log ((((k : ℤ) - c).toNat : ℕ) : ℝ) ≤ Real.log (k : ℝ) + 1 := by
        have h1 : Real.log ((((k : ℤ) - c).toNat : ℕ) : ℝ) ≤ Real.log (2 * (k : ℝ)) :=
          Real.log_le_log hg_pos hg_le2k
        rw [Real.log_mul (by norm_num) hk_pos.ne'] at h1
        have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        linarith
      have hC_le : C_e + 1 + s2 * (c.natAbs : ℝ) ≤ C₁ := le_max_left _ _
      rw [hgR] at he hlog_le
      nlinarith [s2_pos]
    · have hk_lt : (k : ℝ) ≤ (K_sh : ℝ) := by exact_mod_cast (show k ≤ K_sh by omega)
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
      have hinv_nn : (0 : ℝ) ≤ (invH k : ℝ) := Nat.cast_nonneg _
      have hC_le : s2 * (K_sh : ℝ) ≤ C₁ := le_max_right _ _
      nlinarith [s2_pos]
  let N_cnt : ℕ := max (Nat.ceil C₁ + 2) 2
  let K_e : ℕ := max (Nat.ceil ((2 * (4 + C₁)) ^ 2) + 4) 4
  let K_early_tot : ℝ := (∑ k ∈ Icc 1 K_e, if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) + 24 + C₁ ^ 2
  let K_late_err : ℝ := (∑ k ∈ Icc 1 K_sh, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) + 121 * u0 * v0 * (c : ℝ) ^ 2
  let K_tot : ℝ := (muLog / s2) * (C₁ + 2) + K_early_tot + K_late_err + K + 1 / 500
  let M_cut : ℕ := max (max (max (H₀ + J + 2) (N_cnt + J + 2)) (2 * J + 4))
    (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) + J + 2)
  obtain ⟨M, hM, hl1⟩ := hlate_l1 M_cut
  let N : ℕ := M - J
  have hN_ge_H0 : H₀ ≤ N := by dsimp [N, M_cut] at hM ⊢; omega
  have hN_ge_cnt : N_cnt ≤ N := by dsimp [N, M_cut] at hM ⊢; omega
  have hNJ_eq : N + J = M := by dsimp [N, M_cut] at hM ⊢; omega
  have hM_le_2N : (M : ℝ) ≤ 2 * (N : ℝ) := by
    have : M ≤ 2 * N := by dsimp [N, M_cut] at hM ⊢; omega
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp [N, M_cut] at hM ⊢; omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by dsimp [M_cut] at hM; omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by dsimp [N, M_cut] at hM ⊢; omega))
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have h1 : Real.log (M : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hM_pos hM_le_2N
    rw [Real.log_mul (by norm_num) hN_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith
  have hN_big : Real.exp (200 * (|K_tot| + 1)) < (N : ℝ) := by
    have h1 : Real.exp (200 * (|K_tot| + 1)) ≤ (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) : ℝ) + 2 ≤ (N : ℝ) := by
      have : Nat.ceil (Real.exp (200 * (|K_tot| + 1))) + 2 ≤ N := by dsimp [N, M_cut] at hM ⊢; omega
      exact_mod_cast this
    linarith
  have hlogN_gt : 200 * (|K_tot| + 1) < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hN_big
    rwa [Real.log_exp] at this
  have hcnt := shift_free_early_cnt U h invH hh_pos hh_inj hinv_eq C₁ hC₁_nn hearly_k N hN_ge_cnt
  have hA_nn : 0 ≤ Real.log (N : ℝ) + C₁ + 2 := by linarith
  have hmain := hlog N (Real.log (N : ℝ) + C₁ + 2) hN_ge_H0 hA_nn hcnt
  let Active := (range N).filter U ∪ (Icc 1 N).image invH
  have hAct_U (i : ℕ) (hi : i ∈ Active) : U i := by
    rcases mem_union.mp hi with hi1 | hi2
    · exact (mem_filter.mp hi1).2
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi2
      exact (hinvH k (mem_Icc.mp hk).1).1
  let Early := Active.filter (fun i : ℕ => (i : ℝ) ≤ s2 * (h i : ℝ))
  let Late := Active.filter (fun i : ℕ => ¬ ((i : ℝ) ≤ s2 * (h i : ℝ)))
  have hpart : Active = Early ∪ Late := by
    ext i; simp only [Early, Late, mem_union, mem_filter]; tauto
  have hdisj : Disjoint Early Late := by
    rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hEarly_bd := shift_free_early_phi_bd U h invH hh_pos hh_inj hinv_eq C₁ hC₁_nn hearly_k N Early
    (fun i hi => hAct_U i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)
  have hLate_bd := shift_free_late_l1_bd U h invH x c g₀ g₁ K_sh N δ hδ le_rfl
    hh_pos hh_inj hinv_eq hinvH hshift_id hupper Late (filter_subset _ _)
    (fun i hi => hAct_U i (mem_filter.mp hi).1) (fun i hi => not_le.mp (mem_filter.mp hi).2)
  have hphi_tot : (∑ i ∈ Active,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      K_early_tot + K_late_err +
        δ * ∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) := by
    rw [hpart, sum_union hdisj]
    have hNJ' : N + (-c).toNat = M := hNJ_eq
    rw [hNJ'] at hLate_bd
    dsimp [K_early_tot, K_late_err, K_e]
    linarith [hEarly_bd, hLate_bd]
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by dsimp [M_cut] at hM; omega))
  have hl1_B : δ * ∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) ≤
      (1 / 500 : ℝ) * (Real.log (N : ℝ) + 1) := by
    have h1 : B_raw * Real.log (M : ℝ) ≤ B * Real.log (M : ℝ) :=
      mul_le_mul_of_nonneg_right hB_ge_raw hlogM_nn
    have h2 : δ * ∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) ≤
        δ * (B * Real.log (M : ℝ)) :=
      mul_le_mul_of_nonneg_left (hl1.trans h1) hδ.le
    have hδB : δ * B = 1 / 500 := by
      dsimp [δ]; field_simp [(show (0 : ℝ) < B by linarith).ne']
    have h3 : δ * (B * Real.log (M : ℝ)) = (1 / 500 : ℝ) * Real.log (M : ℝ) := by
      rw [← mul_assoc, hδB]
    linarith [h2, h3, hlogM_le]
  have hmu := muLog_div_s2_lt
  have hmu_log : (muLog / s2) * Real.log (N : ℝ) ≤ (49 / 100 : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hmu.le hlogN_nn
  have hK_le : K_tot ≤ |K_tot| := le_abs_self K_tot
  have _ := hCe_nn
  dsimp [K_tot] at hlogN_gt hK_le ⊢
  linarith [hmain, hphi_tot, hl1_B, hmu_log, hlogN_gt, hK_le, abs_nonneg K_tot]

end Sec_ShiftFreeL1Main


end Sec_ShiftFreeAll


section Sec_FluxSlopeAll

section Sec_FluxSlopeHelpers

private lemma Hsum_natCast (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Hsum P (n : ℝ) = ∑ x ∈ (range n).filter P, ((n - x : ℕ) : ℝ) := by
  have h1 := Hsum_eq_sum_range_max P (Nat.cast_nonneg n) (N := n + 1) (by rw [Nat.floor_natCast]; omega)
  rw [h1]
  have hsplit : (range (n + 1)).filter P =
      if P n then insert n ((range n).filter P) else (range n).filter P := by
    rw [range_add_one, filter_insert]
  rw [hsplit]
  have hnotmem : n ∉ (range n).filter P := by simp
  have hsum_eq : ∑ x ∈ (range n).filter P, max 0 ((n : ℝ) - (x : ℝ)) =
      ∑ x ∈ (range n).filter P, ((n - x : ℕ) : ℝ) := by
    apply sum_congr rfl
    intro x hx
    have hxn : x < n := mem_range.mp (mem_filter.mp hx).1
    have hxr : (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hxn.le
    rw [max_eq_right (by linarith), Nat.cast_sub hxn.le]
  split_ifs
  · rw [sum_insert hnotmem, sub_self, max_self, zero_add, hsum_eq]
  · exact hsum_eq

private lemma Hsum_linear_interp (P : ℕ → Prop) [DecidablePred P] {t : ℝ} (ht : 0 ≤ t) :
    let n := ⌊t⌋₊
    let θ := t - (n : ℝ)
    Hsum P t = (1 - θ) * Hsum P (n : ℝ) + θ * Hsum P ((n + 1 : ℕ) : ℝ) := by
  intro n θ
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hN1 : ⌊t⌋₊ < n + 2 := by dsimp [n]; omega
  have hN2 : ⌊(n : ℝ)⌋₊ < n + 2 := by rw [Nat.floor_natCast]; omega
  have hN3 : ⌊((n + 1 : ℕ) : ℝ)⌋₊ < n + 2 := by rw [Nat.floor_natCast]; omega
  rw [Hsum_eq_sum_range_max P ht hN1,
      Hsum_eq_sum_range_max P (Nat.cast_nonneg n) hN2,
      Hsum_eq_sum_range_max P (Nat.cast_nonneg (n + 1)) hN3,
      mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have hx_lt : x < n + 2 := mem_range.mp (mem_filter.mp hx).1
  by_cases hxn : x ≤ n
  · have hxr : (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hxn
    have h1 : max 0 (t - (x : ℝ)) = t - (x : ℝ) := max_eq_right (by linarith)
    have h2 : max 0 ((n : ℝ) - (x : ℝ)) = (n : ℝ) - (x : ℝ) := max_eq_right (by linarith)
    have h3 : max 0 (((n + 1 : ℕ) : ℝ) - (x : ℝ)) = (n : ℝ) + 1 - (x : ℝ) := by
      push_cast; exact max_eq_right (by linarith)
    rw [h1, h2, h3]; dsimp [θ]; ring
  · have hxe : x = n + 1 := by omega
    subst hxe
    have h1 : max 0 (t - ((n + 1 : ℕ) : ℝ)) = 0 := by push_cast; exact max_eq_left (by linarith)
    have h2 : max 0 ((n : ℝ) - ((n + 1 : ℕ) : ℝ)) = 0 := by push_cast; exact max_eq_left (by linarith)
    have h3 : max 0 (((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) = 0 := by simp
    rw [h1, h2, h3]; ring

private lemma flux_eq_Hsum_diff {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) (n : ℕ) :
    let U₀ (i : ℕ) := i < r i
    let M₀ (x : ℕ) := ∃ i, U₀ i ∧ r i = x
    let Y₀ (x : ℕ) := ∃ i, U₀ i ∧ 2 * r i = x + i
    Hsum U₀ (n : ℝ) - Hsum M₀ (n : ℝ) - Hsum Y₀ (n : ℝ) =
      ((∑ i ∈ range n, if i < r i then
        ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0 : ℤ) : ℝ) := by
  intro U₀ M₀ Y₀
  have hU := Hsum_natCast U₀ n
  have hM : Hsum M₀ (n : ℝ) = ∑ i ∈ (range n).filter U₀, ((n - r i : ℕ) : ℝ) := by
    rw [Hsum_natCast M₀ n]
    let S := (range n).filter (fun i => U₀ i ∧ r i < n)
    have himg : S.image r = (range n).filter M₀ := by
      ext x; simp only [S, M₀, U₀, mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨i, ⟨_, hU, hlt⟩, rfl⟩; exact ⟨hlt, i, hU, rfl⟩
      · rintro ⟨hxn, i, hU, rfl⟩; exact ⟨i, ⟨by omega, hU, hxn⟩, rfl⟩
    rw [← himg, sum_image (fun i₁ _ i₂ _ h => row_inj_Y r hr h)]
    have hsub : S ⊆ (range n).filter U₀ := fun i hi => by
      obtain ⟨h1, h2, _⟩ := mem_filter.mp hi; exact mem_filter.mpr ⟨h1, h2⟩
    rw [sum_subset hsub]
    intro i hi hnot
    have h1 := mem_filter.mp hi
    have hge : n ≤ r i := by
      by_contra! hlt
      exact hnot (mem_filter.mpr ⟨h1.1, h1.2, hlt⟩)
    have : n - r i = 0 := by omega
    rw [this, Nat.cast_zero]
  have hY : Hsum Y₀ (n : ℝ) = ∑ i ∈ (range n).filter U₀, ((n - (2 * r i - i) : ℕ) : ℝ) := by
    rw [Hsum_natCast Y₀ n]
    let S := (range n).filter (fun i => U₀ i ∧ 2 * r i - i < n)
    have himg : S.image (fun i => 2 * r i - i) = (range n).filter Y₀ := by
      ext x; simp only [S, Y₀, U₀, mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨i, ⟨_, hU, hlt⟩, rfl⟩; exact ⟨hlt, i, hU, by omega⟩
      · rintro ⟨hxn, i, hU, heq⟩; exact ⟨i, ⟨by omega, hU, by omega⟩, by omega⟩
    rw [← himg, sum_image (fun i₁ hi₁ i₂ hi₂ h => by
      have h1 := (mem_filter.mp hi₁).2.1
      have h2 := (mem_filter.mp hi₂).2.1
      exact projection_inj_Y r hr i₁ i₂ (Or.inr (by omega)))]
    have hsub : S ⊆ (range n).filter U₀ := fun i hi => by
      obtain ⟨h1, h2, _⟩ := mem_filter.mp hi; exact mem_filter.mpr ⟨h1, h2⟩
    rw [sum_subset hsub]
    intro i hi hnot
    have h1 := mem_filter.mp hi
    have hge : n ≤ 2 * r i - i := by
      by_contra! hlt
      exact hnot (mem_filter.mpr ⟨h1.1, h1.2, hlt⟩)
    have : n - (2 * r i - i) = 0 := by omega
    rw [this, Nat.cast_zero]
  rw [hU, hM, hY, ← sum_sub_distrib, ← sum_sub_distrib]
  rw [Int.cast_sum, sum_filter]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp [Int.cast_sub, Int.cast_natCast]

end Sec_FluxSlopeHelpers

section Sec_FluxSlopeMain

/-- Unconditional logarithmic `Φ`-cost master bound from zero-cut flux slope `≥ 999 / 1000`
(no omitted column assumption required; only that all negative columns `-g`, `g ≥ 1`, are covered). -/
theorem flux_slope_ge_one_log_cost {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (hneg : ∀ g : ℕ, 1 ≤ g → ∃ n : ℕ, g ≤ n ∧ V n (-(g : ℤ)) = v)
    (H₁ : ℕ)
    (hF_ge : ∀ n : ℕ, H₁ ≤ n →
      (999 / 1000 : ℝ) * (n : ℝ) ≤
        ((∑ i ∈ range n, if i < r i then
          ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0 : ℤ) : ℝ)) :
    let U₀ (i : ℕ) := i < r i
    let h₀ (i : ℕ) := r i - i
    ∃ (invH : ℕ → ℕ) (K : ℝ) (H₀ : ℕ),
      (∀ k, 1 ≤ k → U₀ (invH k) ∧ h₀ (invH k) = k) ∧
      ∀ (N : ℕ) (A : ℝ), H₀ ≤ N → 0 ≤ A →
        (∀ s : ℝ, 0 ≤ s → s ≤ (N : ℝ) →
          (((range (⌊s⌋₊ + 1)).filter U₀).card : ℝ) ≤ s / s2 + A / s2 + 1) →
        (499 / 1000 : ℝ) * Real.log (N : ℝ) ≤
          (muLog / s2) * A +
          (∑ i ∈ (range N).filter U₀ ∪ (Icc 1 N).image invH,
            if 1 ≤ i then
              Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h₀ i : ℝ))) / (s2 * (h₀ i : ℝ)))
            else 0) + K := by
  intro U₀ h₀
  let M₀ (x : ℕ) := ∃ i, U₀ i ∧ r i = x
  let Y₀ (x : ℕ) := ∃ i, U₀ i ∧ 2 * r i = x + i
  have hh_pos (i : ℕ) (hi : U₀ i) : 1 ≤ h₀ i := by dsimp [U₀, h₀] at hi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : h₀ i₁ = h₀ i₂) : i₁ = i₂ := by
    dsimp [U₀, h₀] at h1 h2 heq
    exact projection_inj_Y r hr i₁ i₂ (Or.inl (by omega))
  have hinv_ex (k : ℕ) : ∃ i, 1 ≤ k → U₀ i ∧ h₀ i = k := by
    by_cases hk : 1 ≤ k
    · obtain ⟨n, hkn, hV⟩ := hneg k hk
      let i := n - k
      have hi_le : i ≤ 2 * n := by dsimp [i]; omega
      have ha_eq : a (n * n + i) = v := by
        unfold V at hV
        have heq : ((n : ℤ) ^ 2 + (n : ℤ) + -(k : ℤ)).toNat = n * n + i := by
          dsimp [i]; rw [sq]; omega
        rwa [heq] at hV
      have hr_eq : r i = n := actual_left_injective (hr i).1 hi_le ((hr i).2.trans ha_eq.symm)
      exact ⟨i, fun _ => ⟨by dsimp [U₀]; omega, by dsimp [h₀]; omega⟩⟩
    · exact ⟨0, fun h => False.elim (hk h)⟩
  choose invH hinvH using hinv_ex
  have hM_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : i₁ + h₀ i₁ = i₂ + h₀ i₂) : i₁ = i₂ := by
    dsimp [U₀, h₀] at h1 h2 heq
    exact row_inj_Y r hr (by omega)
  have hM_iff (x : ℕ) : M₀ x ↔ ∃ i, U₀ i ∧ i + h₀ i = x := by
    dsimp [M₀, U₀, h₀]; constructor <;> rintro ⟨i, h1, h2⟩ <;> exact ⟨i, h1, by omega⟩
  have hY_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : i₁ + 2 * h₀ i₁ = i₂ + 2 * h₀ i₂) : i₁ = i₂ := by
    dsimp [U₀, h₀] at h1 h2 heq
    exact projection_inj_Y r hr i₁ i₂ (Or.inr (by omega))
  have hY_iff (x : ℕ) : Y₀ x ↔ ∃ i, U₀ i ∧ i + 2 * h₀ i = x := by
    dsimp [Y₀, U₀, h₀]; constructor <;> rintro ⟨i, h1, h2⟩ <;> exact ⟨i, h1, by omega⟩
  let H₀ : ℕ := max H₁ 2
  have hH₀_ge1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (show 1 ≤ H₀ by dsimp [H₀]; omega)
  have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by linarith
  have hline_real (t : ℝ) (ht : (H₀ : ℝ) ≤ t) :
      (999 / 1000 : ℝ) * t ≤ Hsum U₀ t - Hsum M₀ t - Hsum Y₀ t := by
    have ht0 : 0 ≤ t := le_trans hH₀_pos.le ht
    let n := ⌊t⌋₊
    let θ := t - (n : ℝ)
    have hn_ge : H₁ ≤ n := by
      have h1 : (H₁ : ℝ) ≤ t := le_trans (by exact_mod_cast le_max_left H₁ 2) ht
      exact Nat.le_floor h1
    have hθ0 : 0 ≤ θ := by dsimp [θ, n]; linarith [Nat.floor_le ht0]
    have hθ1 : 0 ≤ 1 - θ := by dsimp [θ, n]; linarith [Nat.lt_floor_add_one t]
    have hU := Hsum_linear_interp U₀ ht0
    have hM := Hsum_linear_interp M₀ ht0
    have hY := Hsum_linear_interp Y₀ ht0
    have hFn := hF_ge n hn_ge
    have hFn1 := hF_ge (n + 1) (by omega)
    have hEn := flux_eq_Hsum_diff r hr n
    have hEn1 := flux_eq_Hsum_diff r hr (n + 1)
    have h1 : (999 / 1000 : ℝ) * (n : ℝ) ≤ Hsum U₀ (n : ℝ) - Hsum M₀ (n : ℝ) - Hsum Y₀ (n : ℝ) := by
      linarith [hFn, hEn]
    have h2 : (999 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤
        Hsum U₀ ((n + 1 : ℕ) : ℝ) - Hsum M₀ ((n + 1 : ℕ) : ℝ) - Hsum Y₀ ((n + 1 : ℕ) : ℝ) := by
      linarith [hFn1, hEn1]
    have hm1 := mul_le_mul_of_nonneg_left h1 hθ1
    have hm2 := mul_le_mul_of_nonneg_left h2 hθ0
    have hcomb : (1 - θ) * ((999 / 1000 : ℝ) * (n : ℝ)) + θ * ((999 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ)) =
        (999 / 1000 : ℝ) * t := by
      dsimp [θ]; push_cast; ring
    have hrhs : Hsum U₀ t - Hsum M₀ t - Hsum Y₀ t =
        (1 - θ) * (Hsum U₀ (n : ℝ) - Hsum M₀ (n : ℝ) - Hsum Y₀ (n : ℝ)) +
        θ * (Hsum U₀ ((n + 1 : ℕ) : ℝ) - Hsum M₀ ((n + 1 : ℕ) : ℝ) - Hsum Y₀ ((n + 1 : ℕ) : ℝ)) := by
      rw [hU, hM, hY]; ring
    linarith [hm1, hm2, hcomb, hrhs]
  let K0 : ℝ := (499 / 1000 : ℝ) * Real.log (H₀ : ℝ) + (2 * muLog + 2 * (H₀ : ℝ) + 4) +
    (if U₀ 0 then 3 * (h₀ 0 : ℝ) else 0) + 1
  refine ⟨invH, K0, H₀, hinvH, fun N A hHN_nat hA hcnt => ?_⟩
  have hHN : (H₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hHN_nat
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hH₀_pos hHN
  let N_big : ℕ := max (N + 1) ((Icc 1 (N + 1)).sup invH + 1)
  let D (t : ℝ) : ℝ := Hsum U₀ t - t ^ 2 / (2 * s2)
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
      ((499 / 1000 : ℝ) * t) / t ^ 2 ≤
      (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
      (∑ i ∈ (range N_big).filter U₀,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2 := by
    have ht0 : 0 ≤ t := le_trans hH₀_pos.le ht.1
    have hfl_le : ⌊t⌋₊ ≤ N := Nat.floor_le_of_le ht.2
    have hNbig : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invH + 1) ≤ N_big := by
      apply max_le
      · exact le_trans (by omega) (le_max_left _ _)
      · have hsup : (Icc 1 (⌊t⌋₊ + 1)).sup invH ≤ (Icc 1 (N + 1)).sup invH :=
          Finset.sup_mono (Icc_subset_Icc_right (by omega))
        exact le_trans (by omega) (le_max_right _ _)
    have hCA := CA_sum_identity U₀ M₀ h₀ invH hh_pos hh_inj hinvH hM_inj hM_iff ht0 hNbig
    have hCB := CB_sum_identity U₀ Y₀ h₀ invH hh_pos hh_inj hinvH hY_inj hY_iff ht0 hNbig
    have hL := hline_real t ht.1
    have hFJ1 := (FJ_approx (mul_nonneg u0_pos.le ht0)).1
    have hFJ2 := (FJ_approx (div_nonneg (mul_nonneg v0_pos.le ht0) (by norm_num : (0 : ℝ) ≤ 2))).1
    have hsum_tri : (∑ i ∈ (range N_big).filter U₀,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) =
        (Hsum U₀ (v0 * t) + FJ (u0 * t) - Hsum M₀ t) +
        (Hsum U₀ (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y₀ t) := by
      rw [sum_add_distrib, hCA, hCB]
    have hcore : (499 / 1000 : ℝ) * t ≤
        (D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U₀,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) := by
      rw [hsum_tri]; dsimp [D]
      have hquad : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
          (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) = 0 := by
        have hfac : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
            (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) =
            t ^ 2 * ((v0 ^ 2 + u0 ^ 2 - 1) / (2 * s2) + u0 ^ 2 / 2 + v0 ^ 2 / 4) := by ring
        rw [hfac, quad_cancel_1, mul_zero]
      have hlin : (u0 * t) / 2 + 2 * (v0 * t / 2 / 2) = (1 / 2 : ℝ) * t := by linear_combination (t / 2) * u0_add_v0
      nlinarith [hL, hFJ1, hFJ2, hquad, hlin, ht0]
    have hdiv := div_le_div_of_nonneg_right hcore (sq_nonneg t)
    have hsplit_rhs : ((D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U₀,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2 =
        (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
        (∑ i ∈ (range N_big).filter U₀,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2 := add_div _ _ _
    linarith
  have hint_lhs : IntervalIntegrable (fun t : ℝ => ((499 / 1000 : ℝ) * t) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_D : IntervalIntegrable (fun t : ℝ => (D t - D (u0 * t) - D (v0 * t)) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
    have hDc : ContinuousOn D (Set.Icc 0 (N : ℝ)) :=
      (Hsum_continuousOn U₀ (N : ℝ) hN_pos.le).sub ((continuous_pow 2).div_const _).continuousOn
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · refine ((hDc.mono (fun t ht => ⟨by linarith [ht.1, hH₀_pos], ht.2⟩)).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg u0_pos.le ht0, (mul_le_of_le_one_left ht0 u0_lt_one.le).trans ht.2⟩))).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg v0_pos.le ht0, (mul_le_of_le_one_left ht0 v0_lt_one.le).trans ht.2⟩))
    · intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_tr (i : ℕ) : IntervalIntegrable
      (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
        tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_sum : IntervalIntegrable (fun t : ℝ =>
      (∑ i ∈ (range N_big).filter U₀,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (continuousOn_finsetSum _ (fun i _ => by unfold tri; fun_prop))
      (continuous_pow 2).continuousOn (fun t ht => by have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity)
  have hint_le := integral_mono_on hHN hint_lhs (hint_D.add hint_sum) hpt
  rw [integral_add hint_D hint_sum] at hint_le
  have hlhs_eval : (499 / 1000 : ℝ) * Real.log (N : ℝ) - (499 / 1000 : ℝ) * Real.log (H₀ : ℝ) =
      ∫ t in (H₀ : ℝ)..(N : ℝ), ((499 / 1000 : ℝ) * t) / t ^ 2 := by
    have hrew : Set.EqOn (fun t : ℝ => ((499 / 1000 : ℝ) * t) / t ^ 2)
        (fun t : ℝ => (499 / 1000 : ℝ) * t⁻¹) (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
      intro t ht; rw [Set.uIcc_of_le hHN] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hH₀_pos ht.1
      dsimp only; field_simp [ht_pos.ne']
    rw [integral_congr hrew, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hH₀_pos hN_pos, Real.log_div hN_pos.ne' hH₀_pos.ne']
    ring
  have hD_bd := D_integral_tel U₀ (H₀ : ℝ) (N : ℝ) hH₀_ge1 hHN A hA hcnt
  have htri_sum_bd : ∫ t in (H₀ : ℝ)..(N : ℝ),
      (∑ i ∈ (range N_big).filter U₀,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2 ≤
      (∑ i ∈ (range N).filter U₀ ∪ (Icc 1 N).image invH,
        if 1 ≤ i then
          Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h₀ i : ℝ))) / (s2 * (h₀ i : ℝ)))
        else 0) + (if U₀ 0 then 3 * (h₀ 0 : ℝ) else 0) := by
    have hrew : (fun t : ℝ => (∑ i ∈ (range N_big).filter U₀,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ)))) / t ^ 2) =
        (fun t : ℝ => ∑ i ∈ (range N_big).filter U₀,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2) := by
      funext t; rw [sum_div]
    rw [hrew, intervalIntegral.integral_finsetSum (fun i _ => hint_tr i)]
    let Active := (range N).filter U₀ ∪ (Icc 1 N).image invH
    have hAct_sub : Active ⊆ (range N_big).filter U₀ := by
      intro i hi
      rcases mem_union.mp hi with hi1 | hi2
      · exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hi1).1)
          (le_trans (by omega) (le_max_left _ _))), (mem_filter.mp hi1).2⟩
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi2
        have hk1 := (mem_Icc.mp hk).1; have hk2 := (mem_Icc.mp hk).2
        have hsup : invH k ≤ (Icc 1 (N + 1)).sup invH :=
          le_sup (f := invH) (mem_Icc.mpr ⟨hk1, by omega⟩)
        exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hsup (lt_of_lt_of_le (by omega) (le_max_right _ _))),
          (hinvH k hk1).1⟩
    have hsplit : ∑ i ∈ (range N_big).filter U₀,
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2 =
        ∑ i ∈ Active, ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2 := by
      rw [← sum_subset hAct_sub]
      intro i hi hnot
      have hUi : U₀ i := (mem_filter.mp hi).2
      have hiN : N ≤ i := by
        by_contra! hlt
        exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hlt, hUi⟩))
      have hhN : N < h₀ i := by
        by_contra! hle
        have hh1 : 1 ≤ h₀ i := hh_pos i hUi
        have hinv_eq : invH (h₀ i) = i := hh_inj _ _ (hinvH (h₀ i) hh1).1 hUi (hinvH (h₀ i) hh1).2
        exact hnot (mem_union_right _ (mem_image.mpr ⟨h₀ i, mem_Icc.mpr ⟨hh1, hle⟩, hinv_eq⟩))
      have hzero : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2)
          (fun _ => (0 : ℝ)) (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
        intro t ht; rw [Set.uIcc_of_le hHN] at ht
        dsimp only
        rw [two_tri_zero_of_ge (by linarith [ht.1, hH₀_pos]) ht.2 (Nat.cast_le.mpr hiN) (Nat.cast_le.mpr hhN.le), zero_div]
      rw [integral_congr hzero]; simp
    rw [hsplit]
    have hterm (i : ℕ) (hi : i ∈ Active) :
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2 ≤
        (if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h₀ i : ℝ))) / (s2 * (h₀ i : ℝ))) else 0) +
        (if i = 0 then (if U₀ 0 then 3 * (h₀ 0 : ℝ) else 0) else 0) := by
      have hUi : U₀ i := (mem_filter.mp (hAct_sub hi)).2
      have hh_posR : (0 : ℝ) < (h₀ i : ℝ) := by exact_mod_cast (hh_pos i hUi)
      by_cases hi0 : i = 0
      · subst hi0
        simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add, hUi]
        have htri0 (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
            (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h₀ 0 : ℝ)) +
             tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h₀ 0 : ℝ))) / t ^ 2 ≤
            (3 * (h₀ 0 : ℝ)) * t ^ (-2 : ℤ) := by
          have ht_pos : 0 < t := lt_of_lt_of_le hH₀_pos ht.1
          have htri_le (a b : ℝ) (ha : 0 ≤ a) : tri a b ≤ max 0 (-b) := by
            unfold tri; rw [max_eq_right ha]
            rcases le_total 0 b with hb | hb
            · rw [max_eq_right hb, max_eq_right (by linarith)]
              linarith [le_max_left (0 : ℝ) (-b)]
            · rw [max_eq_left hb]
              linarith [le_max_right (0 : ℝ) (-b), le_max_right (0 : ℝ) (a + b)]
          have h1 : tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h₀ 0 : ℝ)) ≤ (h₀ 0 : ℝ) := by
            have hv0t : 0 ≤ v0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg v0_pos.le ht_pos.le
            have hu0t : 0 ≤ u0 * t := mul_nonneg u0_pos.le ht_pos.le
            calc tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h₀ 0 : ℝ))
                ≤ max 0 (-(u0 * t - (h₀ 0 : ℝ))) := htri_le _ _ hv0t
              _ ≤ (h₀ 0 : ℝ) := max_le hh_posR.le (by linarith)
          have h2 : tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h₀ 0 : ℝ)) ≤ 2 * (h₀ 0 : ℝ) := by
            have hu0t : 0 ≤ u0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg u0_pos.le ht_pos.le
            have hv0t : 0 ≤ v0 * t := mul_nonneg v0_pos.le ht_pos.le
            calc tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h₀ 0 : ℝ))
                ≤ max 0 (-(v0 * t - 2 * (h₀ 0 : ℝ))) := htri_le _ _ hu0t
              _ ≤ 2 * (h₀ 0 : ℝ) := max_le (by linarith) (by linarith)
          have h3 : (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h₀ 0 : ℝ)) +
              tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h₀ 0 : ℝ))) / t ^ 2 ≤ (3 * (h₀ 0 : ℝ)) / t ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
          have h4 : (3 * (h₀ 0 : ℝ)) / t ^ 2 = (3 * (h₀ 0 : ℝ)) * t ^ (-2 : ℤ) := by
            rw [zpow_neg, zpow_two]; field_simp [ht_pos.ne']
          linarith
        have hint_r : IntervalIntegrable (fun t : ℝ => (3 * (h₀ 0 : ℝ)) * t ^ (-2 : ℤ)) volume (H₀ : ℝ) (N : ℝ) := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
          exact continuousOn_const.mul (continuousOn_zpow₀ (-2) |>.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
        have hle := integral_mono_on hHN (hint_tr 0) hint_r htri0
        rw [intervalIntegral.integral_const_mul,
            integral_zpow (Or.inr ⟨by norm_num, fun h0 => by rw [Set.uIcc_of_le hHN] at h0; linarith [h0.1, hH₀_pos]⟩)] at hle
        have heval : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) ≤ 1 := by
          have : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) =
              (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ := by norm_num [zpow_neg_one]; ring
          rw [this]
          have h1 : (H₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH₀_ge1
          have h2 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
          linarith
        nlinarith [hh_posR]
      · have hi1 : 1 ≤ i := by omega
        simp only [hi1, ↓reduceIte, hi0, add_zero]
        by_cases hleN : (i : ℝ) ≤ max (N : ℝ) (s2 * (h₀ i : ℝ))
        · rw [min_eq_left hleN]
          exact two_tri_div_sq_integral_le (by exact_mod_cast hi1) hh_posR hH₀_pos hHN
        · push Not at hleN
          rw [min_eq_right hleN.le]
          have hiN : (N : ℝ) ≤ (i : ℝ) := le_trans (le_max_left _ _) hleN.le
          have hcongr : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ)) +
              tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2)
              (fun t : ℝ => (tri (v0 * t - max (N : ℝ) (s2 * (h₀ i : ℝ))) (u0 * t - (h₀ i : ℝ)) +
              tri (u0 * t - max (N : ℝ) (s2 * (h₀ i : ℝ))) (v0 * t - 2 * (h₀ i : ℝ))) / t ^ 2)
              (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
            intro t ht; rw [Set.uIcc_of_le hHN] at ht
            dsimp only
            rw [two_tri_trunc_eq (by linarith [ht.1, hH₀_pos]) ht.2 hh_posR.le hiN]
          rw [integral_congr hcongr]
          exact two_tri_div_sq_integral_le (lt_of_lt_of_le hN_pos (le_max_left _ _)) hh_posR hH₀_pos hHN
    have hsum := sum_le_sum hterm
    rw [sum_add_distrib] at hsum
    have h0_le : (∑ i ∈ Active, if i = 0 then (if U₀ 0 then 3 * (h₀ 0 : ℝ) else 0) else 0) ≤
        if U₀ 0 then 3 * (h₀ 0 : ℝ) else 0 := by
      rw [sum_ite_eq']
      by_cases h0 : 0 ∈ Active
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases hU0 : U₀ 0
        · simp only [hU0, ↓reduceIte]; positivity
        · simp [hU0]
    linarith
  dsimp [K0]
  linarith [hlhs_eval, hint_le, hD_bd, htri_sum_bd]

/-- Unconditional refutation of zero-cut flux slope `≥ 999 / 1000` (in particular `F(n)/n → q ≥ 1`)
from the constant-free shift-free `L¹` hypotheses `H1` and `H2`, with zero omitted-column assumption! -/
theorem flux_slope_ge_one_shift_free_l1_refuted {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (hneg : ∀ g : ℕ, 1 ≤ g → ∃ n : ℕ, g ≤ n ∧ V n (-(g : ℤ)) = v)
    (H₁ : ℕ)
    (hF_ge : ∀ n : ℕ, H₁ ≤ n →
      (999 / 1000 : ℝ) * (n : ℝ) ≤
        ((∑ i ∈ range n, if i < r i then
          ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0 : ℤ) : ℝ))
    (g₀ : ℕ) (x : ℕ → ℕ)
    (hx : ∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v)
    (C_e : ℝ) (hCe_nn : 0 ≤ C_e)
    (hearly : ∀ g : ℕ, g₀ ≤ g → 2 ≤ g →
      s2 * (g : ℝ) - (x g : ℝ) ≤ Real.log (g : ℝ) + C_e)
    (B_raw : ℝ)
    (hlate_l1 : ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
      (∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ)) ≤
        B_raw * Real.log (M : ℝ))
    (hupper_all : ∀ δ : ℝ, 0 < δ → ∃ g₁ : ℕ, ∀ g : ℕ, g₁ ≤ g →
      (x g : ℝ) ≤ (1 + δ) * s2 * (g : ℝ)) :
    False := by
  let B : ℝ := max B_raw 1
  have hB_ge1 : 1 ≤ B := le_max_right _ _
  have hB_ge_raw : B_raw ≤ B := le_max_left _ _
  let δ : ℝ := 1 / (500 * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g₁, hupper⟩ := hupper_all δ hδ
  let U₀ (i : ℕ) := i < r i
  let h₀ (i : ℕ) := r i - i
  obtain ⟨invH, K_log, H₀, hinvH, hlog⟩ := flux_slope_ge_one_log_cost r hr hneg H₁ hF_ge
  have hh_pos (i : ℕ) (hi : U₀ i) : 1 ≤ h₀ i := by dsimp [U₀, h₀] at hi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : h₀ i₁ = h₀ i₂) : i₁ = i₂ := by
    dsimp [U₀, h₀] at h1 h2 heq
    exact projection_inj_Y r hr i₁ i₂ (Or.inl (by omega))
  have hinv_eq (i : ℕ) (hi : U₀ i) : invH (h₀ i) = i :=
    hh_inj _ _ (hinvH (h₀ i) (hh_pos i hi)).1 hi (hinvH (h₀ i) (hh_pos i hi)).2
  let K_sh : ℕ := max (max (max (g₀ + (0 : ℤ).toNat + 2) (20 * (0 : ℤ).natAbs + 2))
    (g₁ + (0 : ℤ).toNat + 2)) 2
  have hshift_id (k : ℕ) (hk : K_sh ≤ k) :
      let g := ((k : ℤ) - (0 : ℤ)).toNat
      g₀ ≤ g ∧ 2 ≤ g ∧ g₁ ≤ g ∧ (g : ℤ) = (k : ℤ) - (0 : ℤ) ∧ invH k = x g := by
    intro g
    have hg_eq : g = k := by dsimp [g]; omega
    have hg0 : g₀ ≤ g := by dsimp [K_sh] at hk; omega
    have hg2 : 2 ≤ g := by dsimp [K_sh] at hk; omega
    have hg1 : g₁ ≤ g := by dsimp [K_sh] at hk; omega
    refine ⟨hg0, hg2, hg1, by omega, ?_⟩
    have hV := hx g hg0
    have h1 : x g ≤ 2 * (x g + g) := by omega
    have h2 : a ((x g + g) * (x g + g) + x g) = v := by
      unfold V at hV
      have heq : (((x g + g : ℕ) : ℤ) ^ 2 + ((x g + g : ℕ) : ℤ) + -(g : ℤ)).toNat =
          (x g + g) * (x g + g) + x g := by
        have hZ : (((x g + g : ℕ) : ℤ) ^ 2 + ((x g + g : ℕ) : ℤ) + -(g : ℤ)) =
            (((x g + g) * (x g + g) + x g : ℕ) : ℤ) := by push_cast; ring
        rw [hZ, Int.toNat_natCast]
      rwa [heq] at hV
    have hr_x : r (x g) = x g + g :=
      actual_left_injective (hr (x g)).1 h1 ((hr (x g)).2.trans h2.symm)
    have hUx : U₀ (x g) := by dsimp [U₀]; omega
    have hhx : h₀ (x g) = k := by dsimp [h₀]; omega
    exact hh_inj _ _ (hinvH k (by omega)).1 hUx ((hinvH k (by omega)).2.trans hhx.symm)
  let C₁ : ℝ := C_e + s2 * (K_sh : ℝ) + 1
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; have := s2_pos; positivity
  have hearly_k (k : ℕ) (hk : 1 ≤ k) :
      s2 * (k : ℝ) - (invH k : ℝ) ≤ Real.log (k : ℝ) + C₁ := by
    by_cases hbig : K_sh ≤ k
    · obtain ⟨hg0, hg2, _, _, heq_x⟩ := hshift_id k hbig
      have hgk : ((k : ℤ) - (0 : ℤ)).toNat = k := by omega
      rw [hgk] at hg0 hg2 heq_x
      rw [heq_x]
      have he := hearly k hg0 hg2
      have hK_nn : 0 ≤ s2 * (K_sh : ℝ) + 1 := by have := s2_pos; positivity
      dsimp [C₁]; linarith
    · have hk_lt : (k : ℝ) ≤ (K_sh : ℝ) := by exact_mod_cast (show k ≤ K_sh by omega)
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
      have hinv_nn : (0 : ℝ) ≤ (invH k : ℝ) := Nat.cast_nonneg _
      have hs2_mul : s2 * (k : ℝ) ≤ s2 * (K_sh : ℝ) := mul_le_mul_of_nonneg_left hk_lt s2_pos.le
      dsimp [C₁]; linarith
  let K_e : ℕ := max (Nat.ceil ((2 * (4 + C₁)) ^ 2) + 4) 4
  let K_early_tot : ℝ := (∑ k ∈ Icc 1 K_e, if 1 ≤ invH k then Phi ((invH k : ℝ) / (s2 * (k : ℝ))) else 0) + 24 + C₁ ^ 2
  let K_late_err : ℝ := (∑ k ∈ Icc 1 K_sh, u0 * v0 * ((invH k : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2) +
    121 * u0 * v0 * ((0 : ℤ) : ℝ) ^ 2
  let K_tot : ℝ := (muLog / s2) * (C₁ + 2) + K_early_tot + K_late_err + K_log
  let N_cut : ℕ := max (max H₀ (max (Nat.ceil C₁ + 2) 2))
    (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) + 2)
  obtain ⟨N, hN, hl1⟩ := hlate_l1 N_cut
  have hN_ge_H0 : H₀ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN_ge_cnt : max (Nat.ceil C₁ + 2) 2 ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp [N_cut] at hN; omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by dsimp [N_cut] at hN; omega))
  have hN_big : Real.exp (200 * (|K_tot| + 1)) < (N : ℝ) := by
    have h1 : Real.exp (200 * (|K_tot| + 1)) ≤ (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (200 * (|K_tot| + 1))) : ℝ) + 2 ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hN
    linarith
  have hlogN_gt : 200 * (|K_tot| + 1) < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hN_big
    rwa [Real.log_exp] at this
  have hcnt := shift_free_early_cnt U₀ h₀ invH hh_pos hh_inj hinv_eq C₁ hC₁_nn hearly_k N hN_ge_cnt
  have hA_nn : 0 ≤ Real.log (N : ℝ) + C₁ + 2 := by linarith
  have hmain := hlog N (Real.log (N : ℝ) + C₁ + 2) hN_ge_H0 hA_nn hcnt
  let Active := (range N).filter U₀ ∪ (Icc 1 N).image invH
  have hAct_U (i : ℕ) (hi : i ∈ Active) : U₀ i := by
    rcases mem_union.mp hi with hi1 | hi2
    · exact (mem_filter.mp hi1).2
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi2
      exact (hinvH k (mem_Icc.mp hk).1).1
  let Early := Active.filter (fun i : ℕ => (i : ℝ) ≤ s2 * (h₀ i : ℝ))
  let Late := Active.filter (fun i : ℕ => ¬ ((i : ℝ) ≤ s2 * (h₀ i : ℝ)))
  have hpart : Active = Early ∪ Late := by
    ext i; simp only [Early, Late, mem_union, mem_filter]; tauto
  have hdisj : Disjoint Early Late := by
    rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hEarly_bd := shift_free_early_phi_bd U₀ h₀ invH hh_pos hh_inj hinv_eq C₁ hC₁_nn hearly_k N Early
    (fun i hi => hAct_U i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)
  have hLate_bd := shift_free_late_l1_bd U₀ h₀ invH x (0 : ℤ) g₀ g₁ K_sh N δ hδ le_rfl
    hh_pos hh_inj hinv_eq hinvH hshift_id hupper Late (filter_subset _ _)
    (fun i hi => hAct_U i (mem_filter.mp hi).1) (fun i hi => not_le.mp (mem_filter.mp hi).2)
  have hphi_tot : (∑ i ∈ Active,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h₀ i : ℝ))) / (s2 * (h₀ i : ℝ))) else 0) ≤
      K_early_tot + K_late_err +
        δ * ∑ g ∈ Icc g₀ N, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) := by
    rw [hpart, sum_union hdisj]
    have hNJ' : N + (-(0 : ℤ)).toNat = N := by simp
    rw [hNJ'] at hLate_bd
    dsimp [K_early_tot, K_late_err, K_e]
    linarith [hEarly_bd, hLate_bd]
  have hl1_B : δ * ∑ g ∈ Icc g₀ N, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) ≤
      (1 / 500 : ℝ) * Real.log (N : ℝ) := by
    have h1 : B_raw * Real.log (N : ℝ) ≤ B * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hB_ge_raw hlogN_nn
    have h2 : δ * ∑ g ∈ Icc g₀ N, max 0 ((x g : ℝ) - s2 * (g : ℝ)) / (g : ℝ) ≤
        δ * (B * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (hl1.trans h1) hδ.le
    have hδB : δ * B = 1 / 500 := by
      dsimp [δ]; field_simp [(show (0 : ℝ) < B by linarith).ne']
    have h3 : δ * (B * Real.log (N : ℝ)) = (1 / 500 : ℝ) * Real.log (N : ℝ) := by
      rw [← mul_assoc, hδB]
    linarith [h2, h3]
  have hmu := muLog_div_s2_lt
  have hmu_log : (muLog / s2) * Real.log (N : ℝ) ≤ (49 / 100 : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hmu.le hlogN_nn
  have hK_le : K_tot ≤ |K_tot| := le_abs_self K_tot
  have _ := hCe_nn
  dsimp [K_tot] at hlogN_gt hK_le ⊢
  linarith [hmain, hphi_tot, hl1_B, hmu_log, hlogN_gt, hK_le, abs_nonneg K_tot]

end Sec_FluxSlopeMain


end Sec_FluxSlopeAll

section Sec_PendingL2

private lemma tri_future_exact {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a + b ≤ 0) :
    tri a b = b := by
  unfold tri
  rw [max_eq_left ha, max_eq_right hb, max_eq_left hab]; ring

private lemma tri_future_zero {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    tri a b = 0 := by
  unfold tri
  rw [max_eq_left ha, max_eq_left hb, max_eq_left (by linarith)]; ring

end Sec_PendingL2


section Sec_L1Helpers

private lemma grid_card_Ico_le (t0 δ L R : ℝ) (hδ : 0 < δ) (hLR : L ≤ R) (M : ℕ) :
    δ * (((range M).filter (fun m : ℕ => L ≤ t0 + (m : ℝ) * δ ∧ t0 + (m : ℝ) * δ < R)).card : ℝ) ≤
      (R - L) + δ := by
  let P (m : ℕ) : Prop := L ≤ t0 + (m : ℝ) * δ ∧ t0 + (m : ℝ) * δ < R
  let S := (range M).filter P
  change δ * (S.card : ℝ) ≤ (R - L) + δ
  by_cases hne : S.Nonempty
  · let mmin := S.min' hne
    let mmax := S.max' hne
    have hmin_mem : mmin ∈ S := min'_mem S hne
    have hmax_mem : mmax ∈ S := max'_mem S hne
    have hle_mm : mmin ≤ mmax := min'_le S mmax hmax_mem
    have hsub : S ⊆ Icc mmin mmax := fun m hm =>
      mem_Icc.mpr ⟨min'_le S m hm, le_max' S m hm⟩
    have hcle : S.card ≤ mmax - mmin + 1 := by
      have := card_le_card hsub
      rw [Nat.card_Icc] at this; omega
    have hmin_p := (mem_filter.mp hmin_mem).2
    have hmax_p := (mem_filter.mp hmax_mem).2
    have hdiff : ((mmax - mmin : ℕ) : ℝ) * δ < R - L := by
      rw [Nat.cast_sub hle_mm]
      linarith [hmin_p.1, hmax_p.2]
    have hcR : (S.card : ℝ) ≤ ((mmax - mmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcle
    have hmul : δ * (S.card : ℝ) ≤ δ * (((mmax - mmin : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hcR hδ.le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, mul_zero]
    linarith

private lemma hinge_secant_grid_le (α z t0 h δ : ℝ) (hα : 0 < α) (hh : 0 < h) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      |(max 0 (α * (t0 + (m : ℝ) * δ + h) - z) - max 0 (α * (t0 + (m : ℝ) * δ) - z)) / h -
        (if z ≤ α * (t0 + (m : ℝ) * δ) then α else 0)| ≤
      α * (h + δ) := by
  let P (m : ℕ) : Prop := z / α - h ≤ t0 + (m : ℝ) * δ ∧ t0 + (m : ℝ) * δ < z / α
  let S := (range M).filter P
  let term (m : ℕ) : ℝ :=
    |(max 0 (α * (t0 + (m : ℝ) * δ + h) - z) - max 0 (α * (t0 + (m : ℝ) * δ) - z)) / h -
      (if z ≤ α * (t0 + (m : ℝ) * δ) then α else 0)|
  have hzero : ∀ m ∈ range M, m ∉ S → term m = 0 := by
    intro m hm hnot
    have hnp : ¬ P m := fun hp => hnot (mem_filter.mpr ⟨hm, hp⟩)
    dsimp [P] at hnp
    set t := t0 + (m : ℝ) * δ
    dsimp [term]
    by_cases hle : z / α ≤ t
    · have h1 : z ≤ α * t := by linarith [(div_le_iff₀ hα).mp hle]
      have h2 : z ≤ α * (t + h) := by nlinarith [hα, hh]
      rw [max_eq_right (sub_nonneg.mpr h2), max_eq_right (sub_nonneg.mpr h1), if_pos h1]
      have hq : (α * (t + h) - z - (α * t - z)) / h = α := by field_simp [hh.ne']; ring
      rw [hq, sub_self, abs_zero]
    · push Not at hle
      have hlo : t < z / α - h := by
        by_contra! hge
        exact hnp ⟨hge, hle⟩
      have h1 : α * t < z := by linarith [(lt_div_iff₀ hα).mp hle]
      have h2 : α * (t + h) < z := by
        have : t + h < z / α := by linarith
        linarith [(lt_div_iff₀ hα).mp this]
      rw [max_eq_left (sub_nonpos.mpr h2.le), max_eq_left (sub_nonpos.mpr h1.le), if_neg (not_le.mpr h1)]
      simp
  have hle_α : ∀ m ∈ S, term m ≤ α := by
    intro m hm
    have hp := (mem_filter.mp hm).2
    set t := t0 + (m : ℝ) * δ
    have h1 : α * t < z := by linarith [(lt_div_iff₀ hα).mp hp.2]
    have h2 : α * (t + h) - z ≤ α * h := by linarith
    dsimp [term]
    rw [max_eq_left (sub_nonpos.mpr h1.le), if_neg (not_le.mpr h1), sub_zero, sub_zero]
    have hnn : 0 ≤ max 0 (α * (t + h) - z) / h := div_nonneg (le_max_left _ _) hh.le
    rw [abs_of_nonneg hnn, div_le_iff₀ hh]
    exact max_le (by positivity) h2
  have hsum_eq : ∑ m ∈ range M, term m = ∑ m ∈ S, term m :=
    (sum_subset (filter_subset P (range M)) hzero).symm
  have hsum_le : ∑ m ∈ S, term m ≤ (S.card : ℝ) * α := by
    calc ∑ m ∈ S, term m
        ≤ ∑ _m ∈ S, α := sum_le_sum hle_α
      _ = (S.card : ℝ) * α := by rw [sum_const, nsmul_eq_mul]
  have hcard := grid_card_Ico_le t0 δ (z / α - h) (z / α) hδ (by linarith) M
  have hsub : z / α - (z / α - h) = h := by ring
  rw [hsub] at hcard
  change δ * ∑ m ∈ range M, term m ≤ α * (h + δ)
  rw [hsum_eq]
  calc δ * ∑ m ∈ S, term m
      ≤ δ * ((S.card : ℝ) * α) := mul_le_mul_of_nonneg_left hsum_le hδ.le
    _ = α * (δ * (S.card : ℝ)) := by ring
    _ ≤ α * (h + δ) := mul_le_mul_of_nonneg_left hcard hα.le

private noncomputable def triSlope (a b x y t : ℝ) : ℝ :=
  (if x ≤ a * t then a else 0) + (if y ≤ b * t then b else 0) -
    (if x + y ≤ (a + b) * t then a + b else 0)

private noncomputable def triActive (a b x y t : ℝ) : ℝ :=
  if (x ≤ a * t ↔ y ≤ b * t) then 0 else 1

private lemma triActive_nonneg (a b x y t : ℝ) : 0 ≤ triActive a b x y t := by
  unfold triActive; split_ifs <;> norm_num

private lemma triActive_le_one (a b x y t : ℝ) : triActive a b x y t ≤ 1 := by
  unfold triActive; split_ifs <;> norm_num

private lemma triActive_grid_le (a b x y t0 δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M, triActive a b x y (t0 + (m : ℝ) * δ) ≤
      |b * x - a * y| / (a * b) + δ := by
  let L := min (x / a) (y / b)
  let R := max (x / a) (y / b)
  have hRL : R - L = |b * x - a * y| / (a * b) := by
    dsimp [L, R]
    rw [max_sub_min_eq_abs, abs_sub_comm]
    have h1 : x / a - y / b = (b * x - a * y) / (a * b) := by field_simp [ha.ne', hb.ne']
    rw [h1, abs_div, abs_of_pos (mul_pos ha hb)]
  let P (m : ℕ) : Prop := L ≤ t0 + (m : ℝ) * δ ∧ t0 + (m : ℝ) * δ < R
  let S := (range M).filter P
  have hle : ∑ m ∈ range M, triActive a b x y (t0 + (m : ℝ) * δ) ≤ (S.card : ℝ) := by
    have hsub : ∑ m ∈ range M, triActive a b x y (t0 + (m : ℝ) * δ) =
        ∑ m ∈ S, triActive a b x y (t0 + (m : ℝ) * δ) := by
      rw [← sum_subset (filter_subset P (range M))]
      intro m hm hnot
      have hnp : ¬ P m := fun hp => hnot (mem_filter.mpr ⟨hm, hp⟩)
      unfold triActive
      rw [if_pos]
      set t := t0 + (m : ℝ) * δ
      dsimp [P] at hnp
      by_contra hne
      have hmem : L ≤ t ∧ t < R := by
        by_cases hx : x ≤ a * t
        · have hy : ¬ (y ≤ b * t) := fun h => hne ⟨fun _ => h, fun _ => hx⟩
          push Not at hy
          have h1 : x / a ≤ t := (div_le_iff₀ ha).mpr (by linarith)
          have h2 : t < y / b := (lt_div_iff₀ hb).mpr (by linarith)
          exact ⟨(min_le_left _ _).trans h1, lt_of_lt_of_le h2 (le_max_right _ _)⟩
        · have hy : y ≤ b * t := by
            by_contra hny
            exact hne ⟨fun h => (hx h).elim, fun h => (hny h).elim⟩
          push Not at hx
          have h1 : y / b ≤ t := (div_le_iff₀ hb).mpr (by linarith)
          have h2 : t < x / a := (lt_div_iff₀ ha).mpr (by linarith)
          exact ⟨(min_le_right _ _).trans h1, lt_of_lt_of_le h2 (le_max_left _ _)⟩
      exact hnp hmem
    rw [hsub]
    calc ∑ m ∈ S, triActive a b x y (t0 + (m : ℝ) * δ)
        ≤ ∑ _m ∈ S, (1 : ℝ) := sum_le_sum (fun m _ => triActive_le_one _ _ _ _ _)
      _ = (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
  have hcard := grid_card_Ico_le t0 δ L R hδ (min_le_max) M
  rw [hRL] at hcard
  exact (mul_le_mul_of_nonneg_left hle hδ.le).trans hcard

private lemma tri_secant_wide_grid_le (a b x y t0 h δ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      |(tri (a * (t0 + (m : ℝ) * δ + h) - x) (b * (t0 + (m : ℝ) * δ + h) - y) -
        tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)) / h -
        triSlope a b x y (t0 + (m : ℝ) * δ)| ≤
      2 * (a + b) * (h + δ) := by
  have hab : 0 < a + b := by linarith
  have h1 := hinge_secant_grid_le a x t0 h δ ha hh hδ M
  have h2 := hinge_secant_grid_le b y t0 h δ hb hh hδ M
  have h3 := hinge_secant_grid_le (a + b) (x + y) t0 h δ hab hh hδ M
  have hpt : ∀ m ∈ range M,
      |(tri (a * (t0 + (m : ℝ) * δ + h) - x) (b * (t0 + (m : ℝ) * δ + h) - y) -
        tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)) / h -
        triSlope a b x y (t0 + (m : ℝ) * δ)| ≤
      |(max 0 (a * (t0 + (m : ℝ) * δ + h) - x) - max 0 (a * (t0 + (m : ℝ) * δ) - x)) / h -
        (if x ≤ a * (t0 + (m : ℝ) * δ) then a else 0)| +
      |(max 0 (b * (t0 + (m : ℝ) * δ + h) - y) - max 0 (b * (t0 + (m : ℝ) * δ) - y)) / h -
        (if y ≤ b * (t0 + (m : ℝ) * δ) then b else 0)| +
      |(max 0 ((a + b) * (t0 + (m : ℝ) * δ + h) - (x + y)) -
        max 0 ((a + b) * (t0 + (m : ℝ) * δ) - (x + y))) / h -
        (if x + y ≤ (a + b) * (t0 + (m : ℝ) * δ) then a + b else 0)| := by
    intro m _
    set t := t0 + (m : ℝ) * δ
    unfold tri triSlope
    have hs1 : (a * (t + h) - x) + (b * (t + h) - y) = (a + b) * (t + h) - (x + y) := by ring
    have hs2 : (a * t - x) + (b * t - y) = (a + b) * t - (x + y) := by ring
    rw [hs1, hs2]
    set d1 := (max 0 (a * (t + h) - x) - max 0 (a * t - x)) / h - (if x ≤ a * t then a else 0)
    set d2 := (max 0 (b * (t + h) - y) - max 0 (b * t - y)) / h - (if y ≤ b * t then b else 0)
    set d3 := (max 0 ((a + b) * (t + h) - (x + y)) - max 0 ((a + b) * t - (x + y))) / h -
      (if x + y ≤ (a + b) * t then a + b else 0)
    have heq : ((max 0 (a * (t + h) - x) + max 0 (b * (t + h) - y) -
        max 0 ((a + b) * (t + h) - (x + y))) -
        (max 0 (a * t - x) + max 0 (b * t - y) - max 0 ((a + b) * t - (x + y)))) / h -
        ((if x ≤ a * t then a else 0) + (if y ≤ b * t then b else 0) -
        (if x + y ≤ (a + b) * t then a + b else 0)) = d1 + d2 - d3 := by
      dsimp [d1, d2, d3]; ring
    rw [heq]
    have ht1 := abs_sub (d1 + d2) d3
    have ht2 := abs_add_le d1 d2
    linarith
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hδ.le
  linarith

private lemma grid_sum_tri_shift_le (a b x y t0 δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y) ≤
      (b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b) := by
  have h := grid_sum_tri_le a b (x - a * t0) (y - b * t0) δ ha hb hδ M
  have hcancel : b * (x - a * t0) - a * (y - b * t0) = b * x - a * y := by ring
  rw [hcancel] at h
  have hcong : ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y) =
      ∑ m ∈ range M, tri (a * ((m : ℝ) * δ) - (x - a * t0)) (b * ((m : ℝ) * δ) - (y - b * t0)) := by
    apply sum_congr rfl; intro m _; congr 1 <;> ring
  rw [hcong]; exact h

private lemma tri_secant_narrow_grid_le (a b x y t0 h δ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      |(tri (a * (t0 + (m : ℝ) * δ + h) - x) (b * (t0 + (m : ℝ) * δ + h) - y) -
        tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)) / h| ≤
      (2 / h) * ((b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b)) := by
  have hpt : ∀ m ∈ range M,
      |(tri (a * (t0 + (m : ℝ) * δ + h) - x) (b * (t0 + (m : ℝ) * δ + h) - y) -
        tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)) / h| ≤
      (1 / h) * (tri (a * ((t0 + h) + (m : ℝ) * δ) - x) (b * ((t0 + h) + (m : ℝ) * δ) - y) +
        tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)) := by
    intro m _
    have hnn1 := tri_nonneg (a * (t0 + (m : ℝ) * δ + h) - x) (b * (t0 + (m : ℝ) * δ + h) - y)
    have hnn2 := tri_nonneg (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)
    have hrew : t0 + (m : ℝ) * δ + h = (t0 + h) + (m : ℝ) * δ := by ring
    rw [abs_div, abs_of_pos hh, div_eq_mul_inv, mul_comm, one_div]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
    rw [← hrew]
    rw [abs_le]; constructor <;> linarith
  have h1 := grid_sum_tri_shift_le a b x y (t0 + h) δ ha hb hδ M
  have h2 := grid_sum_tri_shift_le a b x y t0 δ ha hb hδ M
  have hsum := sum_le_sum hpt
  rw [← mul_sum, sum_add_distrib] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hδ.le
  have hcalc : δ * ((1 / h) * ((∑ m ∈ range M, tri (a * ((t0 + h) + (m : ℝ) * δ) - x)
        (b * ((t0 + h) + (m : ℝ) * δ) - y)) +
        ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y))) =
      (1 / h) * ((δ * ∑ m ∈ range M, tri (a * ((t0 + h) + (m : ℝ) * δ) - x)
        (b * ((t0 + h) + (m : ℝ) * δ) - y)) +
        (δ * ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y))) := by
    ring
  rw [hcalc] at hmul
  have hadd : (1 / h) * ((δ * ∑ m ∈ range M, tri (a * ((t0 + h) + (m : ℝ) * δ) - x)
        (b * ((t0 + h) + (m : ℝ) * δ) - y)) +
        (δ * ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y))) ≤
      (2 / h) * ((b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b)) := by
    have hle := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 1 / h)
    calc (1 / h) * ((δ * ∑ m ∈ range M, tri (a * ((t0 + h) + (m : ℝ) * δ) - x)
            (b * ((t0 + h) + (m : ℝ) * δ) - y)) +
            (δ * ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)))
        ≤ (1 / h) * (((b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b)) +
            ((b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b))) := hle
      _ = (2 / h) * ((b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b)) := by ring
  exact hmul.trans hadd

private noncomputable def triSlopeA (a1 b1 : ℤ) (a b x y t : ℝ) : ℤ :=
  (if x ≤ a * t then a1 else 0) + (if y ≤ b * t then b1 else 0) -
    (if x + y ≤ (a + b) * t then a1 + b1 else 0)

private noncomputable def triSlopeB (a2 b2 : ℤ) (a b x y t : ℝ) : ℤ :=
  (if x ≤ a * t then a2 else 0) + (if y ≤ b * t then b2 else 0) -
    (if x + y ≤ (a + b) * t then a2 + b2 else 0)

private lemma triSlope_int_eq (a1 a2 b1 b2 : ℤ) (a b x y t : ℝ)
    (ha : a = (a1 : ℝ) + (a2 : ℝ) * s2) (hb : b = (b1 : ℝ) + (b2 : ℝ) * s2) :
    (triSlopeA a1 b1 a b x y t : ℝ) + (triSlopeB a2 b2 a b x y t : ℝ) * s2 =
      triSlope a b x y t := by
  unfold triSlopeA triSlopeB triSlope
  push_cast
  split_ifs <;> (try simp only [ha, hb]) <;> ring

private lemma abs_tri_ite_le (u v : ℝ) (p q r : Prop) :
    |(if p then u else 0) + (if q then v else 0) - (if r then u + v else 0)| ≤ 2 * (|u| + |v|) := by
  have h1 := abs_add_le u v
  have h2 := abs_nonneg u
  have h3 := abs_nonneg v
  split_ifs
  · rw [sub_self, abs_zero]; linarith
  · rw [sub_zero]; linarith
  · rw [add_zero, show u - (u + v) = -v by ring, abs_neg]; linarith
  · rw [add_zero, sub_zero]; linarith
  · rw [zero_add, show v - (u + v) = -u by ring, abs_neg]; linarith
  · rw [zero_add, sub_zero]; linarith
  · rw [add_zero, zero_sub, abs_neg]; linarith
  · rw [add_zero, sub_self, abs_zero]; linarith

private lemma triSlope_int_abs_le (a1 a2 b1 b2 : ℤ) (a b x y t : ℝ) :
    |(triSlopeA a1 b1 a b x y t : ℝ)| + |(triSlopeB a2 b2 a b x y t : ℝ)| ≤
      2 * (|(a1 : ℝ)| + |(b1 : ℝ)| + |(a2 : ℝ)| + |(b2 : ℝ)|) * triActive a b x y t := by
  unfold triSlopeA triSlopeB triActive
  by_cases heq : (x ≤ a * t ↔ y ≤ b * t)
  · rw [if_pos heq, mul_zero]
    by_cases hx : x ≤ a * t
    · have hy : y ≤ b * t := heq.mp hx
      have hxy : x + y ≤ (a + b) * t := by linarith
      simp only [hx, hy, hxy, ↓reduceIte, sub_self, Int.cast_zero, abs_zero, add_zero]; norm_num
    · have hy : ¬ (y ≤ b * t) := fun h => hx (heq.mpr h)
      have hxy : ¬ (x + y ≤ (a + b) * t) := by push Not at hx hy ⊢; linarith
      simp only [hx, hy, hxy, ↓reduceIte, add_zero, sub_self, Int.cast_zero, abs_zero]; norm_num
  · rw [if_neg heq, mul_one]
    have hA : |(((if x ≤ a * t then a1 else 0) + (if y ≤ b * t then b1 else 0) -
        (if x + y ≤ (a + b) * t then a1 + b1 else 0) : ℤ) : ℝ)| ≤
        2 * (|(a1 : ℝ)| + |(b1 : ℝ)|) := by
      push_cast; exact abs_tri_ite_le (a1 : ℝ) (b1 : ℝ) _ _ _
    have hB : |(((if x ≤ a * t then a2 else 0) + (if y ≤ b * t then b2 else 0) -
        (if x + y ≤ (a + b) * t then a2 + b2 else 0) : ℤ) : ℝ)| ≤
        2 * (|(a2 : ℝ)| + |(b2 : ℝ)|) := by
      push_cast; exact abs_tri_ite_le (a2 : ℝ) (b2 : ℝ) _ _ _
    linarith

private lemma cauchy_schwarz_inv {M : ℕ} (g : ℕ → ℝ) (hg : ∀ m ∈ range M, 0 < g m) :
    (M : ℝ) ^ 2 ≤ (∑ m ∈ range M, g m) * (∑ m ∈ range M, (g m)⁻¹) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range M)
    (fun m => Real.sqrt (g m)) (fun m => (Real.sqrt (g m))⁻¹)
  have hlhs : ∑ m ∈ range M, Real.sqrt (g m) * (Real.sqrt (g m))⁻¹ = (M : ℝ) := by
    have h1 : ∀ m ∈ range M, Real.sqrt (g m) * (Real.sqrt (g m))⁻¹ = 1 := fun m hm =>
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hg m hm)).ne'
    rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul, mul_one]
  have hr1 : ∑ m ∈ range M, (Real.sqrt (g m)) ^ 2 = ∑ m ∈ range M, g m :=
    sum_congr rfl (fun m hm => Real.sq_sqrt (hg m hm).le)
  have hr2 : ∑ m ∈ range M, ((Real.sqrt (g m))⁻¹) ^ 2 = ∑ m ∈ range M, (g m)⁻¹ :=
    sum_congr rfl (fun m hm => by rw [inv_pow, Real.sq_sqrt (hg m hm).le])
  rw [hlhs, hr1, hr2] at hcs
  exact hcs

private lemma sum_range_pow_two (n : ℕ) :
    ∑ k ∈ range (n + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (n + 1) - 1 := by
  induction n with
  | zero => norm_num
  | succ m ih => rw [sum_range_succ, ih, pow_succ, pow_succ]; ring

private lemma dyadic_wide_sum_le (k_lo k_hi : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    ∑ k ∈ (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ Δ), (2 : ℝ) ^ k ≤ 2 * Δ := by
  let S := (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ Δ)
  change ∑ k ∈ S, (2 : ℝ) ^ k ≤ 2 * Δ
  by_cases hne : S.Nonempty
  · let km := S.max' hne
    have hkm_mem : km ∈ S := max'_mem S hne
    have hkm_le : (2 : ℝ) ^ km ≤ Δ := (mem_filter.mp hkm_mem).2
    have hsub : S ⊆ range (km + 1) := fun k hk =>
      mem_range.mpr (Nat.lt_succ_of_le (le_max' S k hk))
    have hle1 : ∑ k ∈ S, (2 : ℝ) ^ k ≤ ∑ k ∈ range (km + 1), (2 : ℝ) ^ k :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    rw [sum_range_pow_two km, pow_succ] at hle1
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]; linarith

private lemma dyadic_inv_sum_le (k_lo k_hi : ℕ) :
    ∑ k ∈ Ico k_lo k_hi, (1 : ℝ) / (2 : ℝ) ^ k ≤ 2 / (2 : ℝ) ^ k_lo := by
  by_cases hle : k_lo ≤ k_hi
  · have hsum_geo (m : ℕ) :
        ∑ j ∈ range m, ((1 : ℝ) / 2) ^ j = 2 - 2 * ((1 : ℝ) / 2) ^ m := by
      induction m with
      | zero => norm_num
      | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
    have hshift : ∑ k ∈ Ico k_lo k_hi, (1 : ℝ) / (2 : ℝ) ^ k =
        (1 / (2 : ℝ) ^ k_lo) * ∑ j ∈ range (k_hi - k_lo), ((1 : ℝ) / 2) ^ j := by
      rw [mul_sum]
      symm
      refine sum_nbij (fun j => k_lo + j) ?_ ?_ ?_ ?_
      · intro j hj; exact mem_Ico.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩
      · intro j1 _ j2 _ he; dsimp only at he; omega
      · intro k hk; obtain ⟨h1, h2⟩ := mem_Ico.mp hk
        exact ⟨k - k_lo, mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro j _
        rw [pow_add, one_div_pow]
        field_simp
    rw [hshift, hsum_geo]
    have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (k_hi - k_lo) := by positivity
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k_lo := by positivity
    have : 2 - 2 * ((1 : ℝ) / 2) ^ (k_hi - k_lo) ≤ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1 / (2 : ℝ) ^ k_lo)
    have h2eq : (1 : ℝ) / (2 : ℝ) ^ k_lo * 2 = 2 / (2 : ℝ) ^ k_lo := by ring
    linarith
  · rw [Ico_eq_empty (by omega), sum_empty]; positivity

private lemma dyadic_narrow_sum_le (k_lo k_hi : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    ∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), Δ ^ 2 / (2 : ℝ) ^ k ≤ 2 * Δ := by
  let S := (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k)
  change ∑ k ∈ S, Δ ^ 2 / (2 : ℝ) ^ k ≤ 2 * Δ
  by_cases hne : S.Nonempty
  · let km := S.min' hne
    have hkm_mem : km ∈ S := min'_mem S hne
    have hkm_gt : Δ < (2 : ℝ) ^ km := (mem_filter.mp hkm_mem).2
    have hsub : S ⊆ Ico km k_hi := fun k hk =>
      mem_Ico.mpr ⟨min'_le S k hk, (mem_Ico.mp (mem_filter.mp hk).1).2⟩
    have hle1 : ∑ k ∈ S, (1 : ℝ) / (2 : ℝ) ^ k ≤ ∑ k ∈ Ico km k_hi, (1 : ℝ) / (2 : ℝ) ^ k :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hle2 := hle1.trans (dyadic_inv_sum_le km k_hi)
    have hrew : ∑ k ∈ S, Δ ^ 2 / (2 : ℝ) ^ k = Δ ^ 2 * ∑ k ∈ S, (1 : ℝ) / (2 : ℝ) ^ k := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    rw [hrew]
    have hmul : Δ ^ 2 * ∑ k ∈ S, (1 : ℝ) / (2 : ℝ) ^ k ≤ Δ ^ 2 * (2 / (2 : ℝ) ^ km) :=
      mul_le_mul_of_nonneg_left hle2 (sq_nonneg Δ)
    have hfin : Δ ^ 2 * (2 / (2 : ℝ) ^ km) ≤ 2 * Δ := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ km := by positivity
      rw [mul_div_assoc', div_le_iff₀ hpos]
      nlinarith only [hkm_gt, hΔ]
    exact hmul.trans hfin
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]; linarith

end Sec_L1Helpers

section Sec_BundledS

private noncomputable def S_term (x y t : ℝ) : ℝ :=
  tri (v0 * t - x) (u0 * t - y) +
  tri (v0 * (u0 * t) - x) (u0 * (u0 * t) - y) +
  2 * tri (u0 * t - x) (v0 * t - 2 * y) -
  tri (u0 * (v0 * t) - x) (v0 * (v0 * t) - 2 * y)

private noncomputable def S_slope (x y t : ℝ) : ℝ :=
  triSlope v0 u0 x y t +
  triSlope (v0 * u0) (u0 ^ 2) x y t +
  2 * triSlope u0 v0 x (2 * y) t -
  triSlope (u0 * v0) (v0 ^ 2) x (2 * y) t

private noncomputable def S_slopeA (x y t : ℝ) : ℤ :=
  triSlopeA 2 (-1) v0 u0 x y t +
  triSlopeA (-4) 3 (v0 * u0) (u0 ^ 2) x y t +
  2 * triSlopeA (-1) 2 u0 v0 x (2 * y) t -
  triSlopeA (-4) 6 (u0 * v0) (v0 ^ 2) x (2 * y) t

private noncomputable def S_slopeB (x y t : ℝ) : ℤ :=
  triSlopeB (-1) 1 v0 u0 x y t +
  triSlopeB 3 (-2) (v0 * u0) (u0 ^ 2) x y t +
  2 * triSlopeB 1 (-1) u0 v0 x (2 * y) t -
  triSlopeB 3 (-4) (u0 * v0) (v0 ^ 2) x (2 * y) t

private noncomputable def S_act (x y t : ℝ) : ℝ :=
  triActive v0 u0 x y t +
  triActive (v0 * u0) (u0 ^ 2) x y t +
  triActive u0 v0 x (2 * y) t +
  triActive (u0 * v0) (v0 ^ 2) x (2 * y) t

private lemma S_act_nonneg (x y t : ℝ) : 0 ≤ S_act x y t := by
  unfold S_act
  have h1 := triActive_nonneg v0 u0 x y t
  have h2 := triActive_nonneg (v0 * u0) (u0 ^ 2) x y t
  have h3 := triActive_nonneg u0 v0 x (2 * y) t
  have h4 := triActive_nonneg (u0 * v0) (v0 ^ 2) x (2 * y) t
  linarith

private lemma S_act_le_four (x y t : ℝ) : S_act x y t ≤ 4 := by
  unfold S_act
  have h1 := triActive_le_one v0 u0 x y t
  have h2 := triActive_le_one (v0 * u0) (u0 ^ 2) x y t
  have h3 := triActive_le_one u0 v0 x (2 * y) t
  have h4 := triActive_le_one (u0 * v0) (v0 ^ 2) x (2 * y) t
  linarith

private lemma v0_repr : v0 = ((2 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * s2 := by unfold v0; push_cast; ring
private lemma u0_repr : u0 = ((-1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * s2 := by unfold u0; push_cast; ring
private lemma v0u0_repr : v0 * u0 = ((-4 : ℤ) : ℝ) + ((3 : ℤ) : ℝ) * s2 := by
  unfold v0 u0; push_cast; nlinarith [s2_sq]
private lemma u0v0_repr : u0 * v0 = ((-4 : ℤ) : ℝ) + ((3 : ℤ) : ℝ) * s2 := by
  rw [mul_comm]; exact v0u0_repr
private lemma u0sq_repr : u0 ^ 2 = ((3 : ℤ) : ℝ) + ((-2 : ℤ) : ℝ) * s2 := by
  rw [u0_sq_eq]; push_cast; ring
private lemma v0sq_repr : v0 ^ 2 = ((6 : ℤ) : ℝ) + ((-4 : ℤ) : ℝ) * s2 := by
  rw [v0_sq_eq]; push_cast; ring

private lemma S_slope_eq_int (x y t : ℝ) :
    (S_slopeA x y t : ℝ) + (S_slopeB x y t : ℝ) * s2 = S_slope x y t := by
  have h1 := triSlope_int_eq 2 (-1) (-1) 1 v0 u0 x y t v0_repr u0_repr
  have h2 := triSlope_int_eq (-4) 3 3 (-2) (v0 * u0) (u0 ^ 2) x y t v0u0_repr u0sq_repr
  have h3 := triSlope_int_eq (-1) 1 2 (-1) u0 v0 x (2 * y) t u0_repr v0_repr
  have h4 := triSlope_int_eq (-4) 3 6 (-4) (u0 * v0) (v0 ^ 2) x (2 * y) t u0v0_repr v0sq_repr
  unfold S_slopeA S_slopeB S_slope
  push_cast
  linarith

private lemma S_slope_abs_le (x y t : ℝ) :
    |(S_slopeA x y t : ℝ)| + |(S_slopeB x y t : ℝ)| ≤ 34 * S_act x y t := by
  have h1 := triSlope_int_abs_le 2 (-1) (-1) 1 v0 u0 x y t
  have h2 := triSlope_int_abs_le (-4) 3 3 (-2) (v0 * u0) (u0 ^ 2) x y t
  have h3 := triSlope_int_abs_le (-1) 1 2 (-1) u0 v0 x (2 * y) t
  have h4 := triSlope_int_abs_le (-4) 3 6 (-4) (u0 * v0) (v0 ^ 2) x (2 * y) t
  norm_num at h1 h2 h3 h4
  unfold S_slopeA S_slopeB S_act
  push_cast
  set a1 := (triSlopeA 2 (-1) v0 u0 x y t : ℝ)
  set a2 := (triSlopeA (-4) 3 (v0 * u0) (u0 ^ 2) x y t : ℝ)
  set a3 := (triSlopeA (-1) 2 u0 v0 x (2 * y) t : ℝ)
  set a4 := (triSlopeA (-4) 6 (u0 * v0) (v0 ^ 2) x (2 * y) t : ℝ)
  set b1 := (triSlopeB (-1) 1 v0 u0 x y t : ℝ)
  set b2 := (triSlopeB 3 (-2) (v0 * u0) (u0 ^ 2) x y t : ℝ)
  set b3 := (triSlopeB 1 (-1) u0 v0 x (2 * y) t : ℝ)
  set b4 := (triSlopeB 3 (-4) (u0 * v0) (v0 ^ 2) x (2 * y) t : ℝ)
  have hA : |a1 + a2 + 2 * a3 - a4| ≤ |a1| + |a2| + 2 * |a3| + |a4| := by
    have t1 := abs_sub (a1 + a2 + 2 * a3) a4
    have t2 := abs_add_le (a1 + a2) (2 * a3)
    have t3 := abs_add_le a1 a2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t2
    linarith
  have hB : |b1 + b2 + 2 * b3 - b4| ≤ |b1| + |b2| + 2 * |b3| + |b4| := by
    have t1 := abs_sub (b1 + b2 + 2 * b3) b4
    have t2 := abs_add_le (b1 + b2) (2 * b3)
    have t3 := abs_add_le b1 b2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t2
    linarith
  have hn1 := triActive_nonneg v0 u0 x y t
  have hn2 := triActive_nonneg (v0 * u0) (u0 ^ 2) x y t
  have hn3 := triActive_nonneg u0 v0 x (2 * y) t
  have hn4 := triActive_nonneg (u0 * v0) (v0 ^ 2) x (2 * y) t
  linarith

private lemma S_act_grid_le (x y t0 δ : ℝ) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M, S_act x y (t0 + (m : ℝ) * δ) ≤ 20 * |y - x / s2| + 4 * δ := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  have hv0 : v0 ≠ 0 := v0_pos.ne'
  have hu0 : u0 ≠ 0 := u0_pos.ne'
  have h1 := triActive_grid_le v0 u0 x y t0 δ v0_pos u0_pos hδ M
  have h2 := triActive_grid_le (v0 * u0) (u0 ^ 2) x y t0 δ (mul_pos v0_pos u0_pos) (sq_pos_of_pos u0_pos) hδ M
  have h3 := triActive_grid_le u0 v0 x (2 * y) t0 δ u0_pos v0_pos hδ M
  have h4 := triActive_grid_le (u0 * v0) (v0 ^ 2) x (2 * y) t0 δ (mul_pos u0_pos v0_pos) (sq_pos_of_pos v0_pos) hδ M
  set Δ : ℝ := y - x / s2
  have hd1 : u0 * x - v0 * y = -v0 * Δ := by
    dsimp [Δ]; field_simp [hs]; rw [v0_eq_s2_mul_u0]; nlinarith [s2_sq]
  have hd2 : u0 ^ 2 * x - v0 * u0 * y = -(u0 * v0) * Δ := by
    have : u0 ^ 2 * x - v0 * u0 * y = u0 * (u0 * x - v0 * y) := by ring
    rw [this, hd1]; ring
  have hd3 : v0 * x - u0 * (2 * y) = -(2 * u0) * Δ := by
    have hvx : v0 * x = 2 * u0 * (x / s2) := by
      rw [v0_eq_s2_mul_u0]; field_simp [hs]; rw [s2_sq]; ring
    dsimp [Δ]; linarith only [hvx]
  have hd4 : v0 ^ 2 * x - u0 * v0 * (2 * y) = -(2 * u0 * v0) * Δ := by
    have : v0 ^ 2 * x - u0 * v0 * (2 * y) = v0 * (v0 * x - u0 * (2 * y)) := by ring
    rw [this, hd3]; ring
  have hb1 : |u0 * x - v0 * y| / (v0 * u0) ≤ 3 * |Δ| := by
    rw [hd1, abs_mul, abs_neg, abs_of_pos v0_pos]
    have hq : v0 * |Δ| / (v0 * u0) = (1 / u0) * |Δ| := by field_simp [hv0, hu0]
    have hinv : 1 / u0 = s2 + 1 := by rw [div_eq_iff hu0]; unfold u0; nlinarith [s2_sq]
    rw [hq, hinv]; exact mul_le_mul_of_nonneg_right (by linarith [s2_lt]) (abs_nonneg Δ)
  have hb2 : |u0 ^ 2 * x - v0 * u0 * y| / (v0 * u0 * u0 ^ 2) ≤ 6 * |Δ| := by
    rw [hd2, abs_mul, abs_neg, abs_of_pos (mul_pos u0_pos v0_pos)]
    have hq : u0 * v0 * |Δ| / (v0 * u0 * u0 ^ 2) = (1 / u0 ^ 2) * |Δ| := by field_simp [hv0, hu0]
    have hinv : 1 / u0 ^ 2 = 3 + 2 * s2 := by
      rw [div_eq_iff (sq_pos_of_pos u0_pos).ne', u0_sq_eq]; nlinarith [s2_sq]
    rw [hq, hinv]; exact mul_le_mul_of_nonneg_right (by linarith [s2_lt]) (abs_nonneg Δ)
  have hb3 : |v0 * x - u0 * (2 * y)| / (u0 * v0) ≤ 4 * |Δ| := by
    rw [hd3, abs_mul, abs_neg, abs_of_pos (by linarith [u0_pos] : 0 < 2 * u0)]
    have hq : 2 * u0 * |Δ| / (u0 * v0) = (2 / v0) * |Δ| := by field_simp [hv0, hu0]
    have hinv : 2 / v0 = 2 + s2 := by rw [div_eq_iff hv0]; unfold v0; nlinarith [s2_sq]
    rw [hq, hinv]; exact mul_le_mul_of_nonneg_right (by linarith [s2_lt]) (abs_nonneg Δ)
  have hb4 : |v0 ^ 2 * x - u0 * v0 * (2 * y)| / (u0 * v0 * v0 ^ 2) ≤ 6 * |Δ| := by
    rw [hd4, abs_mul, abs_neg, abs_of_pos (by have := u0_pos; have := v0_pos; positivity)]
    have hq : 2 * u0 * v0 * |Δ| / (u0 * v0 * v0 ^ 2) = (2 / v0 ^ 2) * |Δ| := by field_simp [hv0, hu0]
    have hinv : 2 / v0 ^ 2 = 3 + 2 * s2 := by
      rw [div_eq_iff (sq_pos_of_pos v0_pos).ne', v0_sq_eq]; nlinarith [s2_sq]
    rw [hq, hinv]; exact mul_le_mul_of_nonneg_right (by linarith [s2_lt]) (abs_nonneg Δ)
  have hsplit : δ * ∑ m ∈ range M, S_act x y (t0 + (m : ℝ) * δ) =
      (δ * ∑ m ∈ range M, triActive v0 u0 x y (t0 + (m : ℝ) * δ)) +
      (δ * ∑ m ∈ range M, triActive (v0 * u0) (u0 ^ 2) x y (t0 + (m : ℝ) * δ)) +
      (δ * ∑ m ∈ range M, triActive u0 v0 x (2 * y) (t0 + (m : ℝ) * δ)) +
      (δ * ∑ m ∈ range M, triActive (u0 * v0) (v0 ^ 2) x (2 * y) (t0 + (m : ℝ) * δ)) := by
    unfold S_act; rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]; ring
  rw [hsplit]
  have hΔ_nn : 0 ≤ |Δ| := abs_nonneg Δ
  linarith

private lemma S_secant_wide_grid_le (x y t0 h δ : ℝ) (hh : 0 < h) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      |(S_term x y (t0 + (m : ℝ) * δ + h) - S_term x y (t0 + (m : ℝ) * δ)) / h -
        S_slope x y (t0 + (m : ℝ) * δ)| ≤
      10 * (h + δ) := by
  have h1 := tri_secant_wide_grid_le v0 u0 x y t0 h δ v0_pos u0_pos hh hδ M
  have h2 := tri_secant_wide_grid_le (v0 * u0) (u0 ^ 2) x y t0 h δ (mul_pos v0_pos u0_pos) (sq_pos_of_pos u0_pos) hh hδ M
  have h3 := tri_secant_wide_grid_le u0 v0 x (2 * y) t0 h δ u0_pos v0_pos hh hδ M
  have h4 := tri_secant_wide_grid_le (u0 * v0) (v0 ^ 2) x (2 * y) t0 h δ (mul_pos u0_pos v0_pos) (sq_pos_of_pos v0_pos) hh hδ M
  have hpt : ∀ m ∈ range M,
      |(S_term x y (t0 + (m : ℝ) * δ + h) - S_term x y (t0 + (m : ℝ) * δ)) / h -
        S_slope x y (t0 + (m : ℝ) * δ)| ≤
      |(tri (v0 * (t0 + (m : ℝ) * δ + h) - x) (u0 * (t0 + (m : ℝ) * δ + h) - y) -
        tri (v0 * (t0 + (m : ℝ) * δ) - x) (u0 * (t0 + (m : ℝ) * δ) - y)) / h -
        triSlope v0 u0 x y (t0 + (m : ℝ) * δ)| +
      |(tri ((v0 * u0) * (t0 + (m : ℝ) * δ + h) - x) (u0 ^ 2 * (t0 + (m : ℝ) * δ + h) - y) -
        tri ((v0 * u0) * (t0 + (m : ℝ) * δ) - x) (u0 ^ 2 * (t0 + (m : ℝ) * δ) - y)) / h -
        triSlope (v0 * u0) (u0 ^ 2) x y (t0 + (m : ℝ) * δ)| +
      2 * |(tri (u0 * (t0 + (m : ℝ) * δ + h) - x) (v0 * (t0 + (m : ℝ) * δ + h) - 2 * y) -
        tri (u0 * (t0 + (m : ℝ) * δ) - x) (v0 * (t0 + (m : ℝ) * δ) - 2 * y)) / h -
        triSlope u0 v0 x (2 * y) (t0 + (m : ℝ) * δ)| +
      |(tri ((u0 * v0) * (t0 + (m : ℝ) * δ + h) - x) (v0 ^ 2 * (t0 + (m : ℝ) * δ + h) - 2 * y) -
        tri ((u0 * v0) * (t0 + (m : ℝ) * δ) - x) (v0 ^ 2 * (t0 + (m : ℝ) * δ) - 2 * y)) / h -
        triSlope (u0 * v0) (v0 ^ 2) x (2 * y) (t0 + (m : ℝ) * δ)| := by
    intro m _
    set t := t0 + (m : ℝ) * δ
    unfold S_term S_slope
    have r2a : v0 * (u0 * (t + h)) = (v0 * u0) * (t + h) := by ring
    have r2b : u0 * (u0 * (t + h)) = u0 ^ 2 * (t + h) := by ring
    have r2c : v0 * (u0 * t) = (v0 * u0) * t := by ring
    have r2d : u0 * (u0 * t) = u0 ^ 2 * t := by ring
    have r4a : u0 * (v0 * (t + h)) = (u0 * v0) * (t + h) := by ring
    have r4b : v0 * (v0 * (t + h)) = v0 ^ 2 * (t + h) := by ring
    have r4c : u0 * (v0 * t) = (u0 * v0) * t := by ring
    have r4d : v0 * (v0 * t) = v0 ^ 2 * t := by ring
    rw [r2a, r2b, r2c, r2d, r4a, r4b, r4c, r4d]
    set d1 := (tri (v0 * (t + h) - x) (u0 * (t + h) - y) - tri (v0 * t - x) (u0 * t - y)) / h -
      triSlope v0 u0 x y t
    set d2 := (tri ((v0 * u0) * (t + h) - x) (u0 ^ 2 * (t + h) - y) -
      tri ((v0 * u0) * t - x) (u0 ^ 2 * t - y)) / h - triSlope (v0 * u0) (u0 ^ 2) x y t
    set d3 := (tri (u0 * (t + h) - x) (v0 * (t + h) - 2 * y) -
      tri (u0 * t - x) (v0 * t - 2 * y)) / h - triSlope u0 v0 x (2 * y) t
    set d4 := (tri ((u0 * v0) * (t + h) - x) (v0 ^ 2 * (t + h) - 2 * y) -
      tri ((u0 * v0) * t - x) (v0 ^ 2 * t - 2 * y)) / h - triSlope (u0 * v0) (v0 ^ 2) x (2 * y) t
    have heq : ((tri (v0 * (t + h) - x) (u0 * (t + h) - y) +
        tri ((v0 * u0) * (t + h) - x) (u0 ^ 2 * (t + h) - y) +
        2 * tri (u0 * (t + h) - x) (v0 * (t + h) - 2 * y) -
        tri ((u0 * v0) * (t + h) - x) (v0 ^ 2 * (t + h) - 2 * y)) -
        (tri (v0 * t - x) (u0 * t - y) +
        tri ((v0 * u0) * t - x) (u0 ^ 2 * t - y) +
        2 * tri (u0 * t - x) (v0 * t - 2 * y) -
        tri ((u0 * v0) * t - x) (v0 ^ 2 * t - 2 * y))) / h -
        (triSlope v0 u0 x y t + triSlope (v0 * u0) (u0 ^ 2) x y t +
        2 * triSlope u0 v0 x (2 * y) t - triSlope (u0 * v0) (v0 ^ 2) x (2 * y) t) =
        d1 + d2 + 2 * d3 - d4 := by
      dsimp [d1, d2, d3, d4]; ring
    rw [heq]
    have t1 := abs_sub (d1 + d2 + 2 * d3) d4
    have t2 := abs_add_le (d1 + d2) (2 * d3)
    have t3 := abs_add_le d1 d2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t2
    linarith
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hδ.le
  have hcoeff : 2 * (v0 + u0) + 2 * (v0 * u0 + u0 ^ 2) + 2 * (2 * (u0 + v0)) + 2 * (u0 * v0 + v0 ^ 2) ≤ 10 := by
    have h1' : v0 + u0 = 1 := by linarith [u0_add_v0]
    have h2' : v0 * u0 + u0 ^ 2 = u0 := by linear_combination u0 * u0_add_v0
    have h4' : u0 * v0 + v0 ^ 2 = v0 := by linear_combination v0 * u0_add_v0
    rw [h1', h2', h4', u0_add_v0]; linarith [u0_add_v0]
  have hhd_nn : 0 ≤ h + δ := by linarith
  have htot : 2 * (v0 + u0) * (h + δ) + 2 * (v0 * u0 + u0 ^ 2) * (h + δ) +
      2 * (2 * (u0 + v0) * (h + δ)) + 2 * (u0 * v0 + v0 ^ 2) * (h + δ) ≤ 10 * (h + δ) := by
    nlinarith only [hcoeff, hhd_nn]
  linarith

private lemma S_narrow_alg_bound (x y δ : ℝ) (hδ : 0 < δ) :
    ((u0 * x - v0 * y) ^ 2 / (v0 * u0 * (v0 + u0)) + δ * |u0 * x - v0 * y| / (v0 + u0) ≤
      2 * (y - x / s2) ^ 2 + δ * |y - x / s2|) ∧
    ((u0 ^ 2 * x - v0 * u0 * y) ^ 2 / (v0 * u0 * u0 ^ 2 * (v0 * u0 + u0 ^ 2)) +
      δ * |u0 ^ 2 * x - v0 * u0 * y| / (v0 * u0 + u0 ^ 2) ≤ 4 * (y - x / s2) ^ 2 + δ * |y - x / s2|) ∧
    ((v0 * x - u0 * (2 * y)) ^ 2 / (u0 * v0 * (u0 + v0)) +
      δ * |v0 * x - u0 * (2 * y)| / (u0 + v0) ≤ 3 * (y - x / s2) ^ 2 + 2 * δ * |y - x / s2|) ∧
    ((v0 ^ 2 * x - u0 * v0 * (2 * y)) ^ 2 / (u0 * v0 * v0 ^ 2 * (u0 * v0 + v0 ^ 2)) +
      δ * |v0 ^ 2 * x - u0 * v0 * (2 * y)| / (u0 * v0 + v0 ^ 2) ≤ 6 * (y - x / s2) ^ 2 + 2 * δ * |y - x / s2|) := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  have hv0 : v0 ≠ 0 := v0_pos.ne'
  have hu0 : u0 ≠ 0 := u0_pos.ne'
  set Δ : ℝ := y - x / s2
  have hd1 : u0 * x - v0 * y = -v0 * Δ := by
    dsimp [Δ]; field_simp [hs]; rw [v0_eq_s2_mul_u0]; nlinarith [s2_sq]
  have hd2 : u0 ^ 2 * x - v0 * u0 * y = -(u0 * v0) * Δ := by
    have : u0 ^ 2 * x - v0 * u0 * y = u0 * (u0 * x - v0 * y) := by ring
    rw [this, hd1]; ring
  have hd3 : v0 * x - u0 * (2 * y) = -(2 * u0) * Δ := by
    have hvx : v0 * x = 2 * u0 * (x / s2) := by
      rw [v0_eq_s2_mul_u0]; field_simp [hs]; rw [s2_sq]; ring
    dsimp [Δ]; linarith only [hvx]
  have hd4 : v0 ^ 2 * x - u0 * v0 * (2 * y) = -(2 * u0 * v0) * Δ := by
    have : v0 ^ 2 * x - u0 * v0 * (2 * y) = v0 * (v0 * x - u0 * (2 * y)) := by ring
    rw [this, hd3]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hvu : v0 + u0 = 1 := by linarith [u0_add_v0]
    rw [hd1, hvu, mul_one, div_one, abs_mul, abs_neg, abs_of_pos v0_pos]
    have hq : (-v0 * Δ) ^ 2 / (v0 * u0) = s2 * Δ ^ 2 := by rw [v0_eq_s2_mul_u0]; field_simp [hv0, hu0]
    rw [hq]
    have ha := mul_le_mul_of_nonneg_right (show s2 ≤ 2 by linarith [s2_lt]) (sq_nonneg Δ)
    have hb := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg Δ) v0_lt_one.le) hδ.le
    linarith only [ha, hb]
  · have hsum : v0 * u0 + u0 ^ 2 = u0 := by linear_combination u0 * u0_add_v0
    rw [hd2, hsum, abs_mul, abs_neg, abs_of_pos (mul_pos u0_pos v0_pos)]
    have hq : (-(u0 * v0) * Δ) ^ 2 / (v0 * u0 * u0 ^ 2 * u0) = (2 + s2) * Δ ^ 2 := by
      have hu_inv : v0 / u0 ^ 2 = 2 + s2 := by
        rw [div_eq_iff (sq_pos_of_pos u0_pos).ne', u0_sq_eq]; unfold v0; nlinarith [s2_sq]
      calc (-(u0 * v0) * Δ) ^ 2 / (v0 * u0 * u0 ^ 2 * u0)
          = (v0 / u0 ^ 2) * Δ ^ 2 := by field_simp [hv0, hu0]
        _ = (2 + s2) * Δ ^ 2 := by rw [hu_inv]
    have hl : δ * (u0 * v0 * |Δ|) / u0 = δ * (v0 * |Δ|) := by field_simp [hu0]
    rw [hq, hl]
    have ha := mul_le_mul_of_nonneg_right (show 2 + s2 ≤ 4 by linarith [s2_lt]) (sq_nonneg Δ)
    have hb := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg Δ) v0_lt_one.le) hδ.le
    linarith only [ha, hb]
  · rw [hd3, u0_add_v0, mul_one, div_one, abs_mul, abs_neg, abs_of_pos (by linarith [u0_pos] : 0 < 2 * u0)]
    have hq : (-(2 * u0) * Δ) ^ 2 / (u0 * v0) = (2 * s2) * Δ ^ 2 := by
      rw [v0_eq_s2_mul_u0]; field_simp [hv0, hu0, hs]; nlinarith [s2_sq]
    rw [hq]
    have ha := mul_le_mul_of_nonneg_right (show 2 * s2 ≤ 3 by linarith [s2_lt]) (sq_nonneg Δ)
    have hb : δ * (2 * u0 * |Δ|) ≤ 2 * δ * |Δ| := by
      have h' := mul_le_mul_of_nonneg_right (show 2 * u0 ≤ 2 by linarith [u0_lt_one]) (abs_nonneg Δ)
      have h'' := mul_le_mul_of_nonneg_left h' hδ.le
      linarith only [h'']
    linarith only [ha, hb]
  · have hsum : u0 * v0 + v0 ^ 2 = v0 := by linear_combination v0 * u0_add_v0
    rw [hd4, hsum, abs_mul, abs_neg, abs_of_pos (by have := u0_pos; have := v0_pos; positivity)]
    have hq : (-(2 * u0 * v0) * Δ) ^ 2 / (u0 * v0 * v0 ^ 2 * v0) = (2 * s2 + 2) * Δ ^ 2 := by
      have hv_inv : 4 * u0 / v0 ^ 2 = 2 * s2 + 2 := by
        rw [div_eq_iff (sq_pos_of_pos v0_pos).ne', v0_sq_eq]; unfold u0; nlinarith [s2_sq]
      calc (-(2 * u0 * v0) * Δ) ^ 2 / (u0 * v0 * v0 ^ 2 * v0)
          = (4 * u0 / v0 ^ 2) * Δ ^ 2 := by field_simp [hv0, hu0]; ring
        _ = (2 * s2 + 2) * Δ ^ 2 := by rw [hv_inv]
    have hl : δ * (2 * u0 * v0 * |Δ|) / v0 = δ * (2 * u0 * |Δ|) := by field_simp [hv0]
    rw [hq, hl]
    have ha := mul_le_mul_of_nonneg_right (show 2 * s2 + 2 ≤ 6 by linarith [s2_lt]) (sq_nonneg Δ)
    have hb : δ * (2 * u0 * |Δ|) ≤ 2 * δ * |Δ| := by
      have h' := mul_le_mul_of_nonneg_right (show 2 * u0 ≤ 2 by linarith [u0_lt_one]) (abs_nonneg Δ)
      have h'' := mul_le_mul_of_nonneg_left h' hδ.le
      linarith only [h'']
    linarith only [ha, hb]

private lemma S_secant_narrow_grid_le (x y t0 h δ : ℝ) (hh : 0 < h) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      |(S_term x y (t0 + (m : ℝ) * δ + h) - S_term x y (t0 + (m : ℝ) * δ)) / h| ≤
      (40 / h) * (y - x / s2) ^ 2 + (16 * δ / h) * |y - x / s2| := by
  have h1 := tri_secant_narrow_grid_le v0 u0 x y t0 h δ v0_pos u0_pos hh hδ M
  have h2 := tri_secant_narrow_grid_le (v0 * u0) (u0 ^ 2) x y t0 h δ (mul_pos v0_pos u0_pos) (sq_pos_of_pos u0_pos) hh hδ M
  have h3 := tri_secant_narrow_grid_le u0 v0 x (2 * y) t0 h δ u0_pos v0_pos hh hδ M
  have h4 := tri_secant_narrow_grid_le (u0 * v0) (v0 ^ 2) x (2 * y) t0 h δ (mul_pos u0_pos v0_pos) (sq_pos_of_pos v0_pos) hh hδ M
  have hpt : ∀ m ∈ range M,
      |(S_term x y (t0 + (m : ℝ) * δ + h) - S_term x y (t0 + (m : ℝ) * δ)) / h| ≤
      |(tri (v0 * (t0 + (m : ℝ) * δ + h) - x) (u0 * (t0 + (m : ℝ) * δ + h) - y) -
        tri (v0 * (t0 + (m : ℝ) * δ) - x) (u0 * (t0 + (m : ℝ) * δ) - y)) / h| +
      |(tri ((v0 * u0) * (t0 + (m : ℝ) * δ + h) - x) (u0 ^ 2 * (t0 + (m : ℝ) * δ + h) - y) -
        tri ((v0 * u0) * (t0 + (m : ℝ) * δ) - x) (u0 ^ 2 * (t0 + (m : ℝ) * δ) - y)) / h| +
      2 * |(tri (u0 * (t0 + (m : ℝ) * δ + h) - x) (v0 * (t0 + (m : ℝ) * δ + h) - 2 * y) -
        tri (u0 * (t0 + (m : ℝ) * δ) - x) (v0 * (t0 + (m : ℝ) * δ) - 2 * y)) / h| +
      |(tri ((u0 * v0) * (t0 + (m : ℝ) * δ + h) - x) (v0 ^ 2 * (t0 + (m : ℝ) * δ + h) - 2 * y) -
        tri ((u0 * v0) * (t0 + (m : ℝ) * δ) - x) (v0 ^ 2 * (t0 + (m : ℝ) * δ) - 2 * y)) / h| := by
    intro m _
    set t := t0 + (m : ℝ) * δ
    unfold S_term
    have r2a : v0 * (u0 * (t + h)) = (v0 * u0) * (t + h) := by ring
    have r2b : u0 * (u0 * (t + h)) = u0 ^ 2 * (t + h) := by ring
    have r2c : v0 * (u0 * t) = (v0 * u0) * t := by ring
    have r2d : u0 * (u0 * t) = u0 ^ 2 * t := by ring
    have r4a : u0 * (v0 * (t + h)) = (u0 * v0) * (t + h) := by ring
    have r4b : v0 * (v0 * (t + h)) = v0 ^ 2 * (t + h) := by ring
    have r4c : u0 * (v0 * t) = (u0 * v0) * t := by ring
    have r4d : v0 * (v0 * t) = v0 ^ 2 * t := by ring
    rw [r2a, r2b, r2c, r2d, r4a, r4b, r4c, r4d]
    set d1 := (tri (v0 * (t + h) - x) (u0 * (t + h) - y) - tri (v0 * t - x) (u0 * t - y)) / h
    set d2 := (tri ((v0 * u0) * (t + h) - x) (u0 ^ 2 * (t + h) - y) -
      tri ((v0 * u0) * t - x) (u0 ^ 2 * t - y)) / h
    set d3 := (tri (u0 * (t + h) - x) (v0 * (t + h) - 2 * y) -
      tri (u0 * t - x) (v0 * t - 2 * y)) / h
    set d4 := (tri ((u0 * v0) * (t + h) - x) (v0 ^ 2 * (t + h) - 2 * y) -
      tri ((u0 * v0) * t - x) (v0 ^ 2 * t - 2 * y)) / h
    have heq : ((tri (v0 * (t + h) - x) (u0 * (t + h) - y) +
        tri ((v0 * u0) * (t + h) - x) (u0 ^ 2 * (t + h) - y) +
        2 * tri (u0 * (t + h) - x) (v0 * (t + h) - 2 * y) -
        tri ((u0 * v0) * (t + h) - x) (v0 ^ 2 * (t + h) - 2 * y)) -
        (tri (v0 * t - x) (u0 * t - y) +
        tri ((v0 * u0) * t - x) (u0 ^ 2 * t - y) +
        2 * tri (u0 * t - x) (v0 * t - 2 * y) -
        tri ((u0 * v0) * t - x) (v0 ^ 2 * t - 2 * y))) / h = d1 + d2 + 2 * d3 - d4 := by
      dsimp [d1, d2, d3, d4]; ring
    rw [heq]
    have t1 := abs_sub (d1 + d2 + 2 * d3) d4
    have t2 := abs_add_le (d1 + d2) (2 * d3)
    have t3 := abs_add_le d1 d2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t2
    linarith
  obtain ⟨hb1, hb2, hb3, hb4⟩ := S_narrow_alg_bound x y δ hδ
  set Δ : ℝ := y - x / s2
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hδ.le
  have h2h : (0 : ℝ) ≤ 2 / h := by positivity
  have hc1 := h1.trans (mul_le_mul_of_nonneg_left hb1 h2h)
  have hc2 := h2.trans (mul_le_mul_of_nonneg_left hb2 h2h)
  have hc3 := h3.trans (mul_le_mul_of_nonneg_left hb3 h2h)
  have hc4 := h4.trans (mul_le_mul_of_nonneg_left hb4 h2h)
  have hcomb : (2 / h) * (2 * Δ ^ 2 + δ * |Δ|) + (2 / h) * (4 * Δ ^ 2 + δ * |Δ|) +
      2 * ((2 / h) * (3 * Δ ^ 2 + 2 * δ * |Δ|)) + (2 / h) * (6 * Δ ^ 2 + 2 * δ * |Δ|) =
      (36 / h) * Δ ^ 2 + (16 * δ / h) * |Δ| := by ring
  have h36 : (36 / h) * Δ ^ 2 ≤ (40 / h) * Δ ^ 2 := by
    have : (36 : ℝ) / h ≤ 40 / h := div_le_div_of_nonneg_right (by norm_num) hh.le
    exact mul_le_mul_of_nonneg_right this (sq_nonneg Δ)
  linarith only [hmul, hc1, hc2, hc3, hc4, hcomb, h36]

end Sec_BundledS

section Sec_L1Log

private lemma dyadic_sum_powers_le (k_lo k_hi : ℕ) :
    ∑ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k_hi := by
  have hsub : Ico k_lo k_hi ⊆ range k_hi := fun k hk => mem_range.mpr (mem_Ico.mp hk).2
  have hle : ∑ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k ≤ ∑ k ∈ range k_hi, (2 : ℝ) ^ k :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hsum : ∑ k ∈ range k_hi, (2 : ℝ) ^ k = (2 : ℝ) ^ k_hi - 1 := by
    clear hsub hle
    induction k_hi with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  linarith

private lemma norm_bound_from_g (A B q : ℤ) (N_act : ℝ) (hN : 0 ≤ N_act) (hq : 1 ≤ q)
    (hAB : |(A : ℝ)| + |(B : ℝ)| ≤ 34 * N_act) :
    (210 * (N_act + (q : ℝ)))⁻¹ ≤ |((A : ℝ) + (B : ℝ) * s2) - s2 * ((q : ℝ) - 1 / 2)| := by
  have hnorm := norm_sqrt2_half_int A B q
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden_pos : 0 < 2 * |2 * (A : ℝ) - (2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2| := by
    have hnz : 2 * (A : ℝ) - (2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2 ≠ 0 := by
      intro h0
      have h4 : (2 * (A : ℝ)) ^ 2 = 2 * (2 * (B : ℝ) - 2 * (q : ℝ) + 1) ^ 2 := by
        have h5 : 2 * (A : ℝ) = (2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2 := sub_eq_zero.mp h0
        rw [h5, mul_pow, s2_sq]; ring
      have h4Z : (2 * A) ^ 2 = 2 * (2 * B - 2 * q + 1) ^ 2 := by exact_mod_cast h4
      have hmod1 : ((2 * A) ^ 2) % 4 = 0 := by
        have : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
        omega
      have hmod2 : (2 * (2 * B - 2 * q + 1) ^ 2) % 4 = 2 := by
        have : 2 * (2 * B - 2 * q + 1) ^ 2 = 4 * (2 * (B - q) ^ 2 + 2 * (B - q)) + 2 := by ring
        omega
      omega
    exact mul_pos (by norm_num) (abs_pos.mpr hnz)
  have hden_le : 2 * |2 * (A : ℝ) - (2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2| ≤ 210 * (N_act + (q : ℝ)) := by
    have ht1 := abs_sub (2 * (A : ℝ)) ((2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos s2_pos] at ht1
    have ht2 : |2 * (B : ℝ) - 2 * (q : ℝ) + 1| ≤ 2 * |(B : ℝ)| + 2 * (q : ℝ) + 1 := by
      have t1 := abs_add_le (2 * (B : ℝ) - 2 * (q : ℝ)) (1 : ℝ)
      have t2 := abs_sub (2 * (B : ℝ)) (2 * (q : ℝ))
      rw [abs_of_pos zero_lt_one] at t1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by linarith : (0 : ℝ) < q)] at t2
      linarith
    have hs3 : |2 * (B : ℝ) - 2 * (q : ℝ) + 1| * s2 ≤ (2 * |(B : ℝ)| + 2 * (q : ℝ) + 1) * (3 / 2) := by
      have hnn : 0 ≤ 2 * |(B : ℝ)| + 2 * (q : ℝ) + 1 := by positivity
      have h1 := mul_le_mul_of_nonneg_right ht2 s2_pos.le
      have h2 := mul_le_mul_of_nonneg_left s2_lt.le hnn
      linarith
    linarith [abs_nonneg (A : ℝ), abs_nonneg (B : ℝ)]
  have hinv_le : (210 * (N_act + (q : ℝ)))⁻¹ ≤
      (2 * |2 * (A : ℝ) - (2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2|)⁻¹ :=
    inv_anti₀ hden_pos hden_le
  have hcomm : ((q : ℝ) - 1 / 2) * s2 = s2 * ((q : ℝ) - 1 / 2) := by ring
  rw [one_div, hcomm] at hnorm
  exact hinv_le.trans hnorm

private lemma FutFar_S_term_zero {T i j : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht3 : t ≤ 3 * (T : ℝ)) (hi : 10 * T ≤ i) (hj : 2 * (T : ℝ) < (j : ℝ)) :
    S_term (i : ℝ) (j : ℝ) t = 0 := by
  have hiR : 10 * (T : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hut : u0 * t ≤ t := mul_le_of_le_one_left ht0 u0_lt_one.le
  have hvt : v0 * t ≤ t := mul_le_of_le_one_left ht0 v0_lt_one.le
  have hvut : v0 * (u0 * t) ≤ t := (mul_le_of_le_one_left (mul_nonneg u0_pos.le ht0) v0_lt_one.le).trans hut
  have huvt : u0 * (v0 * t) ≤ t := (mul_le_of_le_one_left (mul_nonneg v0_pos.le ht0) u0_lt_one.le).trans hvt
  have hu3 : u0 * t ≤ 2 * (T : ℝ) := by
    have hu_half : u0 ≤ 1 / 2 := by unfold u0; linarith [s2_lt]
    have h1 : u0 * t ≤ (1 / 2) * t := mul_le_mul_of_nonneg_right hu_half ht0
    linarith only [h1, ht3, hT_nn]
  have hu23 : u0 * (u0 * t) ≤ 2 * (T : ℝ) :=
    (mul_le_of_le_one_left (mul_nonneg u0_pos.le ht0) u0_lt_one.le).trans hu3
  have hv3 : v0 * t ≤ 4 * (T : ℝ) := by linarith only [hvt, ht3, hT_nn]
  have hv23 : v0 * (v0 * t) ≤ 4 * (T : ℝ) :=
    (mul_le_of_le_one_left (mul_nonneg v0_pos.le ht0) v0_lt_one.le).trans hv3
  have ht1 : tri (v0 * t - (i : ℝ)) (u0 * t - (j : ℝ)) = 0 :=
    tri_future_zero (by linarith only [hvt, ht3, hiR, hT_nn]) (by linarith only [hu3, hj])
  have ht2 : tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j : ℝ)) = 0 :=
    tri_future_zero (by linarith only [hvut, ht3, hiR, hT_nn]) (by linarith only [hu23, hj])
  have ht3' : tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j : ℝ)) = 0 :=
    tri_future_zero (by linarith only [hut, ht3, hiR, hT_nn]) (by linarith only [hv3, hj])
  have ht4 : tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j : ℝ)) = 0 :=
    tri_future_zero (by linarith only [huvt, ht3, hiR, hT_nn]) (by linarith only [hv23, hj])
  unfold S_term; rw [ht1, ht2, ht3', ht4]; ring

private lemma dyadic_k_step_bound (Past10 FutAct : Finset ℕ) (hDisj : Disjoint Past10 FutAct)
    (j : ℕ → ℕ) (q : ℤ) (hq : 1 ≤ q) (C_S T_R δ h : ℝ)
    (hT_pos : 0 < T_R) (hδ_pos : 0 < δ) (hh_pos : 0 < h) (hh_le_T : h ≤ T_R)
    (M : ℕ) (hMδ : (M : ℝ) * δ = T_R)
    (hS_approx : ∀ t : ℝ, 0 ≤ t → t ≤ 3 * T_R →
      |(∑ i ∈ Past10 ∪ FutAct, S_term (i : ℝ) (j i : ℝ) t) - s2 * ((q : ℝ) - 1 / 2) * t| ≤
        C_S * Real.sqrt (3 * T_R + 1)) :
    δ * ∑ m ∈ range M,
      (210 * ((∑ i ∈ Past10 ∪ FutAct, S_act (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) + (q : ℝ)))⁻¹ ≤
      T_R * (2 * C_S * Real.sqrt (3 * T_R + 1) / h) +
      (FutAct.card : ℝ) * (10 * (h + δ)) +
      (∑ _i ∈ Past10.filter (fun i => h ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * (h + δ)) +
      (∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < h),
        ((40 / h) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
         (16 * δ / h) * |(j i : ℝ) - (i : ℝ) / s2|)) := by
  let Act := Past10 ∪ FutAct
  let PastW := Past10.filter (fun i => h ≤ |(j i : ℝ) - (i : ℝ) / s2|)
  let PastN := Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < h)
  let Wide := FutAct ∪ PastW
  have hDisjW : Disjoint FutAct PastW := hDisj.symm.mono_right (filter_subset _ _)
  have hDisjWN : Disjoint Wide PastN := by
    rw [disjoint_union_left]
    exact ⟨hDisj.symm.mono_right (filter_subset _ _),
           disjoint_filter.mpr (fun _ _ h1 h2 => not_lt.mpr h1 h2)⟩
  have hAct_eq : Act = Wide ∪ PastN := by
    ext _i
    simp only [Act, Wide, PastW, PastN, mem_union, mem_filter]
    by_cases hlt' : |(j _i : ℝ) - (_i : ℝ) / s2| < h
    · have hnot : ¬ h ≤ |(j _i : ℝ) - (_i : ℝ) / s2| := not_le.mpr hlt'
      tauto
    · have hge' : h ≤ |(j _i : ℝ) - (_i : ℝ) / s2| := le_of_not_gt hlt'
      tauto
  have hpt : ∀ m ∈ range M,
      (210 * ((∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) + (q : ℝ)))⁻¹ ≤
        2 * C_S * Real.sqrt (3 * T_R + 1) / h +
        (∑ i ∈ Wide, |(S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ + h) -
          S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) / h -
          S_slope (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)|) +
        (∑ i ∈ PastN, |(S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ + h) -
          S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) / h|) := by
    intro m hm
    set t := T_R + (m : ℝ) * δ
    have hm_lt : (m : ℝ) < (M : ℝ) := by exact_mod_cast mem_range.mp hm
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have ht2 : t ≤ 2 * T_R := by
      have : (m : ℝ) * δ ≤ T_R := by rw [← hMδ]; exact mul_le_mul_of_nonneg_right hm_lt.le hδ_pos.le
      dsimp [t]; linarith
    have hth3 : t + h ≤ 3 * T_R := by linarith
    let A_m : ℤ := ∑ i ∈ Wide, S_slopeA (i : ℝ) (j i : ℝ) t
    let B_m : ℤ := ∑ i ∈ Wide, S_slopeB (i : ℝ) (j i : ℝ) t
    have hAB_eq : (A_m : ℝ) + (B_m : ℝ) * s2 = ∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t := by
      dsimp [A_m, B_m]; push_cast; rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => S_slope_eq_int (i : ℝ) (j i : ℝ) t)
    have hAB_bd : |(A_m : ℝ)| + |(B_m : ℝ)| ≤ 34 * ∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) t := by
      have hA : |(A_m : ℝ)| ≤ ∑ i ∈ Wide, |(S_slopeA (i : ℝ) (j i : ℝ) t : ℝ)| := by
        dsimp [A_m]; push_cast; exact abs_sum_le_sum_abs _ _
      have hB : |(B_m : ℝ)| ≤ ∑ i ∈ Wide, |(S_slopeB (i : ℝ) (j i : ℝ) t : ℝ)| := by
        dsimp [B_m]; push_cast; exact abs_sum_le_sum_abs _ _
      have hW_sub : Wide ⊆ Act := by rw [hAct_eq]; exact subset_union_left
      calc |(A_m : ℝ)| + |(B_m : ℝ)|
          ≤ ∑ i ∈ Wide, (|(S_slopeA (i : ℝ) (j i : ℝ) t : ℝ)| + |(S_slopeB (i : ℝ) (j i : ℝ) t : ℝ)|) := by
            rw [sum_add_distrib]; linarith
        _ ≤ ∑ i ∈ Wide, (34 * S_act (i : ℝ) (j i : ℝ) t) := sum_le_sum (fun i _ => S_slope_abs_le _ _ _)
        _ = 34 * ∑ i ∈ Wide, S_act (i : ℝ) (j i : ℝ) t := by rw [← mul_sum]
        _ ≤ 34 * ∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) t :=
            mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hW_sub (fun _ _ _ => S_act_nonneg _ _ _)) (by norm_num)
    have hN_nn : 0 ≤ ∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) t := sum_nonneg (fun _ _ => S_act_nonneg _ _ _)
    have hnorm := norm_bound_from_g A_m B_m q (∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) t) hN_nn hq hAB_bd
    rw [hAB_eq] at hnorm
    have hboot1 := hS_approx (t + h) (by linarith) hth3
    have hboot2 := hS_approx t ht0 (by linarith)
    have hboot_sec : |((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
        (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - s2 * ((q : ℝ) - 1 / 2)| ≤
        2 * C_S * Real.sqrt (3 * T_R + 1) / h := by
      have hrew : ((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
          (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - s2 * ((q : ℝ) - 1 / 2) =
          (((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) - s2 * ((q : ℝ) - 1 / 2) * (t + h)) -
          ((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t) - s2 * ((q : ℝ) - 1 / 2) * t)) / h := by
        field_simp [hh_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos hh_pos]
      apply div_le_div_of_nonneg_right _ hh_pos.le
      exact (abs_sub _ _).trans (by linarith)
    have hdiff_split : ((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
        (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - (∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t) =
        (∑ i ∈ Wide, ((S_term (i : ℝ) (j i : ℝ) (t + h) - S_term (i : ℝ) (j i : ℝ) t) / h -
          S_slope (i : ℝ) (j i : ℝ) t)) +
        (∑ i ∈ PastN, (S_term (i : ℝ) (j i : ℝ) (t + h) - S_term (i : ℝ) (j i : ℝ) t) / h) := by
      rw [hAct_eq, Finset.sum_union hDisjWN, Finset.sum_union hDisjWN]
      simp only [sum_sub_distrib, sub_div, add_div, sum_div]
      ring
    have hdiff_abs : |((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
        (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - (∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t)| ≤
        (∑ i ∈ Wide, |(S_term (i : ℝ) (j i : ℝ) (t + h) - S_term (i : ℝ) (j i : ℝ) t) / h -
          S_slope (i : ℝ) (j i : ℝ) t|) +
        (∑ i ∈ PastN, |(S_term (i : ℝ) (j i : ℝ) (t + h) - S_term (i : ℝ) (j i : ℝ) t) / h|) := by
      rw [hdiff_split]
      exact (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
    have htri : |(∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t) - s2 * ((q : ℝ) - 1 / 2)| ≤
        |((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
          (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - s2 * ((q : ℝ) - 1 / 2)| +
        |((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
          (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - (∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t)| := by
      have h1 := abs_sub_le (∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t)
        (((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) - (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h)
        (s2 * ((q : ℝ) - 1 / 2))
      have h2 : |(∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t) -
          ((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) - (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h| =
          |((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) - (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h -
          (∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t)| := abs_sub_comm _ _
      linarith only [h1, h2]
    linarith only [hnorm, htri, hboot_sec, hdiff_abs]
  have hsum_m := mul_le_mul_of_nonneg_left (sum_le_sum hpt) hδ_pos.le
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      mul_add, mul_add] at hsum_m
  have hboot_m : δ * ((M : ℝ) * (2 * C_S * Real.sqrt (3 * T_R + 1) / h)) =
      T_R * (2 * C_S * Real.sqrt (3 * T_R + 1) / h) := by
    rw [← mul_assoc, mul_comm δ (M : ℝ), hMδ]
  have hW_m : δ * ∑ m ∈ range M, ∑ i ∈ Wide,
        |(S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ + h) -
          S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) / h -
          S_slope (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)| ≤
      (FutAct.card : ℝ) * (10 * (h + δ)) + ∑ i ∈ PastW, 10 * (h + δ) := by
    rw [sum_comm, mul_sum]
    calc _ ≤ ∑ i ∈ Wide, (10 * (h + δ)) :=
          sum_le_sum (fun i _ => S_secant_wide_grid_le (i : ℝ) (j i : ℝ) T_R h δ hh_pos hδ_pos M)
      _ = (∑ _i ∈ FutAct, 10 * (h + δ)) + (∑ _i ∈ PastW, 10 * (h + δ)) := Finset.sum_union hDisjW
      _ = (FutAct.card : ℝ) * (10 * (h + δ)) + ∑ _i ∈ PastW, 10 * (h + δ) := by
          rw [sum_const, nsmul_eq_mul]
  have hN_m : δ * ∑ m ∈ range M, ∑ i ∈ PastN,
        |(S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ + h) -
          S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) / h| ≤
      ∑ i ∈ PastN, ((40 / h) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
        (16 * δ / h) * |(j i : ℝ) - (i : ℝ) / s2|) := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum (fun i _ => S_secant_narrow_grid_le (i : ℝ) (j i : ℝ) T_R h δ hh_pos hδ_pos M)
  linarith only [hsum_m, hboot_m, hW_m, hN_m]

private lemma dyadic_past_sum_le (Past10 : Finset ℕ) (j : ℕ → ℕ) (k_lo k_hi : ℕ) (δ : ℝ) (hδ_pos : 0 < δ) :
    (∑ k ∈ Ico k_lo k_hi,
        ∑ _i ∈ Past10.filter (fun i => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ)) ≤
      20 * (∑ i ∈ Past10, |(j i : ℝ) - (i : ℝ) / s2|) +
      10 * (Past10.card : ℝ) * ((k_hi - k_lo : ℕ) : ℝ) * δ ∧
    (∑ k ∈ Ico k_lo k_hi,
        ∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
          ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
           (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|)) ≤
      80 * (∑ i ∈ Past10, |(j i : ℝ) - (i : ℝ) / s2|) +
      16 * ((k_hi - k_lo : ℕ) : ℝ) * δ * (∑ i ∈ Past10, |(j i : ℝ) - (i : ℝ) / s2|) := by
  let L1_10 : ℝ := ∑ i ∈ Past10, |(j i : ℝ) - (i : ℝ) / s2|
  let K_dyad : ℕ := k_hi - k_lo
  constructor
  · have hswap : ∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ) =
        ∑ i ∈ Past10,
          ∑ k ∈ (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|),
            10 * ((2 : ℝ) ^ k + δ) := by
      simp only [sum_filter]; exact sum_comm
    rw [hswap]
    have hi_bd : ∀ i ∈ Past10,
        ∑ k ∈ (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ) ≤
        20 * |(j i : ℝ) - (i : ℝ) / s2| + 10 * (K_dyad : ℝ) * δ := by
      intro i _
      have hsplit : ∑ k ∈ (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|),
            10 * ((2 : ℝ) ^ k + δ) =
          10 * (∑ k ∈ (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), (2 : ℝ) ^ k) +
          10 * (((Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|)).card : ℝ) * δ := by
        have h1' : ∀ k, 10 * ((2 : ℝ) ^ k + δ) = 10 * (2 : ℝ) ^ k + 10 * δ := fun k => by ring
        simp only [h1', sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
      rw [hsplit]
      have hgeo := dyadic_wide_sum_le k_lo k_hi |(j i : ℝ) - (i : ℝ) / s2| (abs_nonneg _)
      have hcard : (((Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|)).card : ℝ) ≤ (K_dyad : ℝ) := by
        have : ((Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|)).card ≤ (Ico k_lo k_hi).card :=
          card_filter_le _ _
        rw [Nat.card_Ico] at this; exact_mod_cast this
      nlinarith only [hgeo, hcard, hδ_pos]
    calc _ ≤ ∑ i ∈ Past10, (20 * |(j i : ℝ) - (i : ℝ) / s2| + 10 * (K_dyad : ℝ) * δ) := sum_le_sum hi_bd
      _ = 20 * L1_10 + 10 * (Past10.card : ℝ) * (K_dyad : ℝ) * δ := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; dsimp [L1_10]; ring
  · have hswap : ∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
            ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
             (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|) =
        ∑ i ∈ Past10,
          ∑ k ∈ (Ico k_lo k_hi).filter (fun k => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
            ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
             (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|) := by
      simp only [sum_filter]; exact sum_comm
    rw [hswap]
    have hi_bd : ∀ i ∈ Past10,
        ∑ k ∈ (Ico k_lo k_hi).filter (fun k => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
          ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
           (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|) ≤
        80 * |(j i : ℝ) - (i : ℝ) / s2| + 16 * (K_dyad : ℝ) * δ * |(j i : ℝ) - (i : ℝ) / s2| := by
      intro i _
      set Δ := |(j i : ℝ) - (i : ℝ) / s2|
      have hsq : ((j i : ℝ) - (i : ℝ) / s2) ^ 2 = Δ ^ 2 := (sq_abs _).symm
      rw [hsq]
      have hsplit : ∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k),
            ((40 / (2 : ℝ) ^ k) * Δ ^ 2 + (16 * δ / (2 : ℝ) ^ k) * Δ) =
          40 * (∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), Δ ^ 2 / (2 : ℝ) ^ k) +
          16 * δ * Δ * (∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), (1 : ℝ) / (2 : ℝ) ^ k) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
        congr 1 <;> (apply sum_congr rfl; intro k _; ring)
      rw [hsplit]
      have hgeo := dyadic_narrow_sum_le k_lo k_hi Δ (abs_nonneg _)
      have hinv : ∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), (1 : ℝ) / (2 : ℝ) ^ k ≤ (K_dyad : ℝ) := by
        calc _ ≤ ∑ _k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), (1 : ℝ) :=
              sum_le_sum (fun k _ => div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
          _ = (((Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k)).card : ℝ) := by
              rw [sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (K_dyad : ℝ) := by
              have : ((Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k)).card ≤ (Ico k_lo k_hi).card :=
                card_filter_le _ _
              rw [Nat.card_Ico] at this; exact_mod_cast this
      have h16 : 16 * δ * Δ * ∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), (1 : ℝ) / (2 : ℝ) ^ k ≤
          16 * δ * Δ * (K_dyad : ℝ) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      linarith only [hgeo, h16]
    calc _ ≤ ∑ i ∈ Past10, (80 * |(j i : ℝ) - (i : ℝ) / s2| + 16 * (K_dyad : ℝ) * δ * |(j i : ℝ) - (i : ℝ) / s2|) :=
          sum_le_sum hi_bd
      _ = 80 * L1_10 + 16 * (K_dyad : ℝ) * δ * L1_10 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]

private lemma dyadic_err_terms_le (T L L1 L2 k_lo k_hi : ℕ) (C_S K_A FA_card δ : ℝ)
    (hCS_nn : 0 ≤ C_S) (hKA_nn : 0 ≤ K_A) (hFA_nn : 0 ≤ FA_card)
    (hT_pos : 0 < (T : ℝ)) (hT_lo : 2 ^ L ≤ T) (hT_hi : T < 2 ^ (L + 1))
    (hL1 : 2000 * (C_S + 1) ^ 2 < (2 : ℝ) ^ L1)
    (hL2 : 2000 * (18 * K_A + 1) < (2 : ℝ) ^ L2)
    (hFA : FA_card ≤ 18 * K_A)
    (hklo_ge : L + L1 ≤ k_lo * 2) (hkhi_le : k_hi + L2 ≤ L)
    (hδFA : 10 * FA_card * ((k_hi - k_lo : ℕ) : ℝ) * δ ≤ (T : ℝ)) :
    (∑ k ∈ Ico k_lo k_hi, (T : ℝ) * (2 * C_S * Real.sqrt (3 * (T : ℝ) + 1) / (2 : ℝ) ^ k)) ≤ (T : ℝ) ∧
    (∑ k ∈ Ico k_lo k_hi, FA_card * (10 * ((2 : ℝ) ^ k + δ))) ≤ 2 * (T : ℝ) := by
  constructor
  · have hpull : ∑ k ∈ Ico k_lo k_hi, (T : ℝ) * (2 * C_S * Real.sqrt (3 * (T : ℝ) + 1) / (2 : ℝ) ^ k) =
        (T : ℝ) * (2 * C_S * Real.sqrt (3 * (T : ℝ) + 1)) * ∑ k ∈ Ico k_lo k_hi, (1 : ℝ) / (2 : ℝ) ^ k := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    rw [hpull]
    have hgeo := dyadic_inv_sum_le k_lo k_hi
    have hmul := mul_le_mul_of_nonneg_left hgeo
      (mul_nonneg hT_pos.le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCS_nn) (Real.sqrt_nonneg (3 * (T : ℝ) + 1))))
    have hcs_le : 4 * C_S * Real.sqrt (3 * (T : ℝ) + 1) / (2 : ℝ) ^ k_lo ≤ 1 := by
      have hsq : (4 * C_S * Real.sqrt (3 * (T : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ k_lo) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← pow_mul]
        have h3T : 3 * (T : ℝ) + 1 ≤ 8 * (2 : ℝ) ^ L := by
          have hT_hiR : (T : ℝ) < (2 : ℝ) ^ (L + 1) := by exact_mod_cast hT_hi
          rw [pow_succ] at hT_hiR
          have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
          linarith
        have hpow_ge : (2 : ℝ) ^ L * (2 : ℝ) ^ L1 ≤ (2 : ℝ) ^ (k_lo * 2) := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hklo_ge
        have hCS_bd : 16 * C_S ^ 2 * 8 ≤ (2 : ℝ) ^ L1 := by
          have : 16 * C_S ^ 2 * 8 ≤ 2000 * (C_S + 1) ^ 2 := by nlinarith only [hCS_nn]
          linarith only [this, hL1]
        have h1' : (4 : ℝ) ^ 2 * C_S ^ 2 * (3 * (T : ℝ) + 1) ≤ (16 * C_S ^ 2 * 8) * (2 : ℝ) ^ L := by
          have := mul_le_mul_of_nonneg_left h3T (show 0 ≤ (4 : ℝ) ^ 2 * C_S ^ 2 by positivity)
          linarith
        have h2' : (16 * C_S ^ 2 * 8) * (2 : ℝ) ^ L ≤ (2 : ℝ) ^ L1 * (2 : ℝ) ^ L :=
          mul_le_mul_of_nonneg_right hCS_bd (by positivity)
        linarith only [h1', h2', hpow_ge, show (2 : ℝ) ^ L1 * (2 : ℝ) ^ L = (2 : ℝ) ^ L * (2 : ℝ) ^ L1 by ring]
      rw [div_le_one (by positivity)]
      have hnn1 : 0 ≤ 4 * C_S * Real.sqrt (3 * (T : ℝ) + 1) :=
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hCS_nn) (Real.sqrt_nonneg _)
      have hnn2 : (0 : ℝ) ≤ (2 : ℝ) ^ k_lo := by positivity
      nlinarith only [hsq, hnn1, hnn2, sq_nonneg ((2 : ℝ) ^ k_lo - 4 * C_S * Real.sqrt (3 * (T : ℝ) + 1))]
    have hrew2 : (T : ℝ) * (2 * C_S * Real.sqrt (3 * (T : ℝ) + 1)) * (2 / (2 : ℝ) ^ k_lo) =
        (T : ℝ) * (4 * C_S * Real.sqrt (3 * (T : ℝ) + 1) / (2 : ℝ) ^ k_lo) := by ring
    rw [hrew2] at hmul
    exact hmul.trans (by nlinarith only [hcs_le, hT_pos])
  · have hrew : ∑ k ∈ Ico k_lo k_hi, FA_card * (10 * ((2 : ℝ) ^ k + δ)) =
        10 * FA_card * (∑ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k) +
        10 * FA_card * ((k_hi - k_lo : ℕ) : ℝ) * δ := by
      have h1' : ∀ k ∈ Ico k_lo k_hi, FA_card * (10 * ((2 : ℝ) ^ k + δ)) =
          10 * FA_card * (2 : ℝ) ^ k + 10 * FA_card * δ := fun k _ => by ring
      rw [sum_congr rfl h1', sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    rw [hrew]
    have hA : 10 * FA_card * (∑ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k) ≤ (T : ℝ) := by
      have hpow := dyadic_sum_powers_le k_lo k_hi
      have hpow_T : (2 : ℝ) ^ k_hi * (2 : ℝ) ^ L2 ≤ (T : ℝ) := by
        have h1' : (2 : ℝ) ^ (k_hi + L2) ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hkhi_le
        have h2' : (2 : ℝ) ^ L ≤ (T : ℝ) := by exact_mod_cast hT_lo
        rw [pow_add] at h1'; linarith
      have hFA' : 10 * FA_card ≤ (2 : ℝ) ^ L2 := by
        have : 10 * FA_card ≤ 2000 * (18 * K_A + 1) := by nlinarith only [hFA, hKA_nn]
        linarith only [this, hL2]
      calc 10 * FA_card * (∑ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k)
          ≤ 10 * FA_card * (2 : ℝ) ^ k_hi := mul_le_mul_of_nonneg_left hpow (by linarith)
        _ ≤ (2 : ℝ) ^ L2 * (2 : ℝ) ^ k_hi := mul_le_mul_of_nonneg_right hFA' (by positivity)
        _ ≤ (T : ℝ) := by linarith only [hpow_T, show (2 : ℝ) ^ L2 * (2 : ℝ) ^ k_hi = (2 : ℝ) ^ k_hi * (2 : ℝ) ^ L2 by ring]
    linarith only [hA, hδFA]

end Sec_L1Log

section Sec_QuadIdentity

private def M_ker (t d : ℝ) : ℝ := t - max 0 (t - d) - max 0 (t - 2 * d)

private lemma M_ker_mono_d (t d₁ d₂ : ℝ) (h : d₁ ≤ d₂) : M_ker t d₁ ≤ M_ker t d₂ := by
  unfold M_ker
  have h1 : max 0 (t - d₂) ≤ max 0 (t - d₁) := max_le_max_left 0 (by linarith)
  have h2 : max 0 (t - 2 * d₂) ≤ max 0 (t - 2 * d₁) := max_le_max_left 0 (by linarith)
  linarith

private noncomputable def W_discr {N : ℕ} (p : ℝ) (y : Fin N → ℝ) : ℝ :=
  (1 / p) * (∑ i : Fin N, (y i) ^ 2) - (N : ℝ) * (∑ i : Fin N, y i)
    - (1 / 2) * (∑ a : Fin N, ∑ b : Fin N, |y b - y a|)
    + p * ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2

private lemma sum_abs_sub_monotone {N : ℕ} (u : Fin N → ℝ) (hu : Monotone u) :
    ∑ a : Fin N, ∑ b : Fin N, |u b - u a| =
      2 * ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * u i := by
  have h1 (a b : Fin N) : |u b - u a| =
      (if a < b then u b - u a else 0) + (if b < a then u a - u b else 0) := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · rw [if_pos hlt, if_neg (not_lt_of_gt hlt), add_zero, abs_of_nonneg (sub_nonneg.mpr (hu hlt.le))]
    · simp
    · rw [if_neg (not_lt_of_gt hgt), if_pos hgt, zero_add, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hu hgt.le))]
  have h2 : ∑ a : Fin N, ∑ b : Fin N, |u b - u a| =
      (∑ a : Fin N, ∑ b : Fin N, if a < b then u b - u a else 0) +
      (∑ a : Fin N, ∑ b : Fin N, if b < a then u a - u b else 0) := by
    simp_rw [h1, sum_add_distrib]
  have hsym : (∑ a : Fin N, ∑ b : Fin N, if b < a then u a - u b else 0) =
      (∑ a : Fin N, ∑ b : Fin N, if a < b then u b - u a else 0) := by
    rw [sum_comm]
  rw [h2, hsym, ← two_mul]
  congr 1
  have hsplit : ∑ a : Fin N, ∑ b : Fin N, (if a < b then u b - u a else 0) =
      (∑ a : Fin N, ∑ b : Fin N, if a < b then u b else 0) -
      (∑ a : Fin N, ∑ b : Fin N, if a < b then u a else 0) := by
    simp_rw [← sum_sub_distrib]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    split_ifs <;> ring
  rw [hsplit]
  have hfirst : ∑ a : Fin N, ∑ b : Fin N, (if a < b then u b else 0) =
      ∑ i : Fin N, (i : ℝ) * u i := by
    rw [sum_comm]
    apply sum_congr rfl; intro b _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : (univ.filter (fun a : Fin N => a < b)).card = b.val := by
      have hbij : (univ.filter (fun a : Fin N => a < b)).image Fin.val = range b.val := by
        ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hk; exact ⟨⟨k, lt_trans hk b.isLt⟩, hk, rfl⟩
      rw [← card_range b.val, ← hbij, card_image_of_injective _ Fin.val_injective]
    rw [hcard]
  have hsecond : ∑ a : Fin N, ∑ b : Fin N, (if a < b then u a else 0) =
      ∑ i : Fin N, ((N : ℝ) - 1 - (i : ℝ)) * u i := by
    apply sum_congr rfl; intro a _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : (univ.filter (fun b : Fin N => a < b)).card = N - 1 - a.val := by
      have hbij : (univ.filter (fun b : Fin N => a < b)).image Fin.val = Ioo a.val N := by
        ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ioo]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact ⟨hb, b.isLt⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨k, h2⟩, h1, rfl⟩
      rw [← card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ioo]; omega
    rw [hcard]
    have ha_le : a.val + 1 ≤ N := a.isLt
    have hcast : ((N - 1 - a.val : ℕ) : ℝ) = (N : ℝ) - 1 - (a.val : ℝ) := by
      have h1 : (N - 1 - a.val) + 1 + a.val = N := by omega
      have h1R : ((N - 1 - a.val : ℕ) : ℝ) + 1 + (a.val : ℝ) = (N : ℝ) := by exact_mod_cast h1
      linarith
    rw [hcast]
  rw [hfirst, hsecond, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _; ring

private lemma W_discr_eq_sorted {N : ℕ} (p : ℝ) (hp : p ≠ 0) (y : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) (hσ : Monotone (y ∘ σ)) :
    W_discr p y = (1 / p) * ∑ i : Fin N, (y (σ i) - p * ((i : ℝ) + 1 / 2)) ^ 2 := by
  let u : Fin N → ℝ := y ∘ σ
  have hsq : ∑ i : Fin N, (y i) ^ 2 = ∑ i : Fin N, (u i) ^ 2 :=
    (Equiv.sum_comp σ (fun i => (y i) ^ 2)).symm
  have hlin : ∑ i : Fin N, y i = ∑ i : Fin N, u i :=
    (Equiv.sum_comp σ y).symm
  have habs : ∑ a : Fin N, ∑ b : Fin N, |y b - y a| =
      ∑ a : Fin N, ∑ b : Fin N, |u b - u a| := by
    rw [← Equiv.sum_comp σ (fun a => ∑ b : Fin N, |y b - y a|)]
    apply sum_congr rfl; intro a _
    exact (Equiv.sum_comp σ (fun b => |y b - y (σ a)|)).symm
  have hmono := sum_abs_sub_monotone u hσ
  have hexp : ∑ i : Fin N, (u i - p * ((i : ℝ) + 1 / 2)) ^ 2 =
      (∑ i : Fin N, (u i) ^ 2) - 2 * p * (∑ i : Fin N, ((i : ℝ) + 1 / 2) * u i) +
      p ^ 2 * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) := by
    have : ∀ i : Fin N, (u i - p * ((i : ℝ) + 1 / 2)) ^ 2 =
        (u i) ^ 2 - 2 * p * (((i : ℝ) + 1 / 2) * u i) + p ^ 2 * ((i : ℝ) + 1 / 2) ^ 2 := by
      intro i; ring
    simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have hcross : (N : ℝ) * (∑ i : Fin N, u i) + ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * u i =
      2 * ∑ i : Fin N, ((i : ℝ) + 1 / 2) * u i := by
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl; intro i _; ring
  unfold W_discr
  rw [hsq, hlin, habs, hmono]
  change (1 / p) * (∑ i : Fin N, (u i) ^ 2) - (N : ℝ) * (∑ i : Fin N, u i) -
        (1 / 2) * (2 * ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * u i) +
        p * ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2 =
      (1 / p) * ∑ i : Fin N, (u i - p * ((i : ℝ) + 1 / 2)) ^ 2
  rw [hexp]
  have hp_inv : (1 / p) * p = 1 := by field_simp
  have hp_inv2 : (1 / p) * p ^ 2 = p := by field_simp
  calc (1 / p) * (∑ i : Fin N, (u i) ^ 2) - (N : ℝ) * (∑ i : Fin N, u i) -
        (1 / 2) * (2 * ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * u i) +
        p * ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2
      = (1 / p) * (∑ i : Fin N, (u i) ^ 2) -
        ((N : ℝ) * (∑ i : Fin N, u i) + ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * u i) +
        p * ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2 := by ring
    _ = (1 / p) * (∑ i : Fin N, (u i) ^ 2) - 2 * ∑ i : Fin N, ((i : ℝ) + 1 / 2) * u i +
        p * ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2 := by rw [hcross]
    _ = (1 / p) * ((∑ i : Fin N, (u i) ^ 2) - 2 * p * (∑ i : Fin N, ((i : ℝ) + 1 / 2) * u i) +
        p ^ 2 * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2)) := by field_simp

private lemma W_discr_nonneg {N : ℕ} (p : ℝ) (hp : 0 < p) (y : Fin N → ℝ) :
    0 ≤ W_discr p y := by
  rw [W_discr_eq_sorted p hp.ne' y (Tuple.sort y) (Tuple.monotone_sort y)]
  exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => sq_nonneg _))

private lemma W_discr_shift_ge {N : ℕ} (p c δ : ℝ) (hp : 0 < p) (hδ : 0 < δ) (y : Fin N → ℝ) :
    (1 - δ) * W_discr p y - (c ^ 2 / (p * δ)) * (N : ℝ) ≤ W_discr p (fun i => y i + c) := by
  let σ := Tuple.sort y
  have hσ : Monotone (y ∘ σ) := Tuple.monotone_sort y
  have hσc : Monotone ((fun i => y i + c) ∘ σ) := by
    intro a b hab
    have h1 : y (σ a) ≤ y (σ b) := hσ hab
    dsimp; linarith
  rw [W_discr_eq_sorted p hp.ne' y σ hσ, W_discr_eq_sorted p hp.ne' (fun i => y i + c) σ hσc]
  have hpt (i : Fin N) :
      (1 - δ) * (y (σ i) - p * ((i : ℝ) + 1 / 2)) ^ 2 - c ^ 2 / δ ≤
        (y (σ i) + c - p * ((i : ℝ) + 1 / 2)) ^ 2 := by
    let u := y (σ i) - p * ((i : ℝ) + 1 / 2)
    have hsq : 0 ≤ (δ * u + c) ^ 2 / δ + c ^ 2 := by positivity
    have hδne : δ ≠ 0 := hδ.ne'
    have hid : (u + c) ^ 2 - ((1 - δ) * u ^ 2 - c ^ 2 / δ) = (δ * u + c) ^ 2 / δ + c ^ 2 := by
      field_simp; ring
    have heq : y (σ i) + c - p * ((i : ℝ) + 1 / 2) = u + c := by dsimp [u]; ring
    change (1 - δ) * u ^ 2 - c ^ 2 / δ ≤ (y (σ i) + c - p * ((i : ℝ) + 1 / 2)) ^ 2
    rw [heq]; linarith
  have hsum : ∑ i : Fin N, ((1 - δ) * (y (σ i) - p * ((i : ℝ) + 1 / 2)) ^ 2 - c ^ 2 / δ) ≤
      ∑ i : Fin N, (y (σ i) + c - p * ((i : ℝ) + 1 / 2)) ^ 2 :=
    sum_le_sum (fun i _ => hpt i)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_fin, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / p by positivity)
  have hpne : p ≠ 0 := hp.ne'
  have hδne : δ ≠ 0 := hδ.ne'
  have hrew : (1 / p) * ((1 - δ) * ∑ i : Fin N, (y (σ i) - p * ((i : ℝ) + 1 / 2)) ^ 2 -
      (N : ℝ) * (c ^ 2 / δ)) =
      (1 - δ) * ((1 / p) * ∑ i : Fin N, (y (σ i) - p * ((i : ℝ) + 1 / 2)) ^ 2) -
      (c ^ 2 / (p * δ)) * (N : ℝ) := by
    generalize (∑ i : Fin N, (y (σ i) - p * ((i : ℝ) + 1 / 2)) ^ 2) = S
    field_simp
  linarith

private lemma sum_sgn_perm {N : ℕ} (x : Fin N → ℝ) (R : Equiv.Perm (Fin N)) :
    ∑ a : Fin N, ∑ b : Fin N, (x b - x a) * (if R a < R b then (1 : ℝ) else if R b < R a then -1 else 0) =
      2 * ∑ i : Fin N, x i * (2 * (R i : ℝ) - ((N : ℝ) - 1)) := by
  let sgn (a b : Fin N) : ℝ := if R a < R b then 1 else if R b < R a then -1 else 0
  have hsgn_anti (a b : Fin N) : sgn b a = - sgn a b := by
    dsimp [sgn]
    rcases lt_trichotomy (R a) (R b) with h | h | h
    · rw [if_neg (not_lt_of_gt h), if_pos h, if_pos h]
    · rw [h, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]; ring
    · rw [if_pos h, if_neg (not_lt_of_gt h), if_pos h]; ring
  have hsgn_sum (b : Fin N) : ∑ a : Fin N, sgn a b = 2 * (R b : ℝ) - ((N : ℝ) - 1) := by
    have hrew : ∑ a : Fin N, sgn a b =
        ((univ.filter (fun a : Fin N => R a < R b)).card : ℝ) -
        ((univ.filter (fun a : Fin N => R b < R a)).card : ℝ) := by
      have hpt (a : Fin N) : sgn a b =
          (if R a < R b then (1 : ℝ) else 0) - (if R b < R a then (1 : ℝ) else 0) := by
        dsimp [sgn]; rcases lt_trichotomy (R a) (R b) with h | h | h
        · rw [if_pos h, if_pos h, if_neg (not_lt_of_gt h)]; ring
        · rw [h, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]; ring
        · rw [if_neg (not_lt_of_gt h), if_pos h, if_neg (not_lt_of_gt h), if_pos h]; ring
      simp_rw [hpt, sum_sub_distrib, sum_boole]
    have hc1 : (univ.filter (fun a : Fin N => R a < R b)).card = (R b).val := by
      have hbij : (univ.filter (fun a : Fin N => R a < R b)).image (fun a => (R a).val) = range (R b).val := by
        ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hk; refine ⟨R.symm ⟨k, lt_trans hk (R b).isLt⟩, ?_, ?_⟩
          · simp [Fin.lt_def, hk]
          · simp
      have hinj : Function.Injective (fun a : Fin N => (R a).val) :=
        Fin.val_injective.comp R.injective
      rw [← card_range (R b).val, ← hbij, card_image_of_injective _ hinj]
    have hc2 : (univ.filter (fun a : Fin N => R b < R a)).card = N - 1 - (R b).val := by
      have hbij : (univ.filter (fun a : Fin N => R b < R a)).image (fun a => (R a).val) = Ioo (R b).val N := by
        ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ioo]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨ha, (R a).isLt⟩
        · rintro ⟨h1, h2⟩; refine ⟨R.symm ⟨k, h2⟩, ?_, ?_⟩
          · simp [Fin.lt_def, h1]
          · simp
      have hinj : Function.Injective (fun a : Fin N => (R a).val) :=
        Fin.val_injective.comp R.injective
      rw [← card_image_of_injective _ hinj, hbij, Nat.card_Ioo]; omega
    rw [hrew, hc1, hc2]
    have hlt : (R b).val + 1 ≤ N := (R b).isLt
    have h1 : (N - 1 - (R b).val) + 1 + (R b).val = N := by omega
    have h1R : ((N - 1 - (R b).val : ℕ) : ℝ) + 1 + ((R b).val : ℝ) = (N : ℝ) := by exact_mod_cast h1
    linarith
  have hsplit : ∑ a : Fin N, ∑ b : Fin N, (x b - x a) * sgn a b =
      (∑ a : Fin N, ∑ b : Fin N, x b * sgn a b) - (∑ a : Fin N, ∑ b : Fin N, x a * sgn a b) := by
    simp_rw [sub_mul, sum_sub_distrib]
  rw [hsplit]
  have h1 : ∑ a : Fin N, ∑ b : Fin N, x b * sgn a b =
      ∑ b : Fin N, x b * (2 * (R b : ℝ) - ((N : ℝ) - 1)) := by
    rw [sum_comm]
    apply sum_congr rfl; intro b _
    rw [← mul_sum, hsgn_sum]
  have h2 : ∑ a : Fin N, ∑ b : Fin N, x a * sgn a b =
      - ∑ a : Fin N, x a * (2 * (R a : ℝ) - ((N : ℝ) - 1)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl; intro a _
    have h3 : ∑ b : Fin N, x a * sgn a b = - (x a * ∑ b : Fin N, sgn b a) := by
      rw [mul_sum, ← sum_neg_distrib]
      apply sum_congr rfl; intro b _
      rw [hsgn_anti]; ring
    rw [h3, hsgn_sum]
  rw [h1, h2]; ring

private lemma sum_abs_perm_id {N : ℕ} (R : Equiv.Perm (Fin N)) :
    6 * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) - 3 * (N : ℝ) * (∑ i : Fin N, ((i : ℝ) + 1 / 2)) =
      (3 / 2) * ∑ a : Fin N, ∑ b : Fin N, |(R b : ℝ) - (R a : ℝ)| := by
  have habs : ∑ a : Fin N, ∑ b : Fin N, |(R b : ℝ) - (R a : ℝ)| =
      ∑ a : Fin N, ∑ b : Fin N, |(b : ℝ) - (a : ℝ)| := by
    rw [← Equiv.sum_comp R (fun a : Fin N => ∑ b : Fin N, |(b : ℝ) - (a : ℝ)|)]
    apply sum_congr rfl; intro a _
    exact (Equiv.sum_comp R (fun b : Fin N => |(b : ℝ) - (R a : ℝ)|))
  rw [habs, sum_abs_sub_monotone (fun i : Fin N => (i : ℝ)) (fun _ _ h => Nat.cast_le.mpr h)]
  have hsum_lin : ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) = 0 := by
    have h1 : ∑ i : Fin N, ((N : ℝ) - 1 - (i : ℝ)) = ∑ i : Fin N, (i : ℝ) := by
      rw [← Equiv.sum_comp (Fin.revPerm (n := N)) (fun i : Fin N => (i : ℝ))]
      apply sum_congr rfl; intro i _
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have hlt : i.val + 1 ≤ N := i.isLt
      have h : (N - (i.val + 1)) + 1 + i.val = N := by omega
      have hR : ((N - (i.val + 1) : ℕ) : ℝ) + 1 + (i.val : ℝ) = (N : ℝ) := by exact_mod_cast h
      linarith
    have h2 : ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) =
        (∑ i : Fin N, (i : ℝ)) - ∑ i : Fin N, ((N : ℝ) - 1 - (i : ℝ)) := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
    linarith
  have h3 : ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * (i : ℝ) =
      ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * ((i : ℝ) + 1 / 2) := by
    have : ∀ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * ((i : ℝ) + 1 / 2) =
        (2 * (i : ℝ) - ((N : ℝ) - 1)) * (i : ℝ) + (1 / 2) * (2 * (i : ℝ) - ((N : ℝ) - 1)) := by
      intro i; ring
    simp_rw [this, sum_add_distrib, ← mul_sum, hsum_lin]; ring
  rw [h3]
  have h4 : 6 * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) - 3 * (N : ℝ) * (∑ i : Fin N, ((i : ℝ) + 1 / 2)) =
      3 * ∑ i : Fin N, (2 * (i : ℝ) - ((N : ℝ) - 1)) * ((i : ℝ) + 1 / 2) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro i _; ring
  linarith

private theorem W_centered_identity {N : ℕ} (x : Fin N → ℝ) (hx : StrictMono x) (R : Equiv.Perm (Fin N)) :
    let s := Real.sqrt 2
    let ρ : Fin N → ℝ := fun i => (R i : ℝ) + 1 / 2
    W_discr (s + 1) (fun i => x i + ρ i) + W_discr (s + 2) (fun i => x i + 2 * ρ i) - W_discr s x =
      2 * ∑ a : Fin N, ∑ b : Fin N,
        if a < b ∧ R b < R a then M_ker (x b - x a) ((R a : ℝ) - (R b : ℝ)) else 0 := by
  intro s ρ
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hc_x2 : 1 / (s + 1) + 1 / (s + 2) - 1 / s = 0 := by
    have h1 : s + 1 ≠ 0 := by linarith
    have h2 : s + 2 ≠ 0 := by linarith
    have h3 : s ≠ 0 := hs_pos.ne'
    field_simp; nlinarith [hs2]
  have hc_xr : 2 / (s + 1) + 4 / (s + 2) = 2 := by
    have h1 : s + 1 ≠ 0 := by linarith
    have h2 : s + 2 ≠ 0 := by linarith
    field_simp; nlinarith [hs2]
  have hc_r2 : 1 / (s + 1) + 4 / (s + 2) + (s + 1) + (s + 2) - s = 6 := by
    have h1 : s + 1 ≠ 0 := by linarith
    have h2 : s + 2 ≠ 0 := by linarith
    field_simp; nlinarith [hs2]
  have hρ_sum : ∑ i : Fin N, ρ i = ∑ i : Fin N, ((i : ℝ) + 1 / 2) :=
    Equiv.sum_comp R (fun i : Fin N => (i : ℝ) + 1 / 2)
  have hρ_sq : ∑ i : Fin N, (ρ i) ^ 2 = ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2 :=
    Equiv.sum_comp R (fun i : Fin N => ((i : ℝ) + 1 / 2) ^ 2)
  have hpoly :
      (1 / (s + 1)) * (∑ i : Fin N, (x i + ρ i) ^ 2) +
      (1 / (s + 2)) * (∑ i : Fin N, (x i + 2 * ρ i) ^ 2) -
      (1 / s) * (∑ i : Fin N, (x i) ^ 2) -
      (N : ℝ) * (∑ i : Fin N, (x i + ρ i)) -
      (N : ℝ) * (∑ i : Fin N, (x i + 2 * ρ i)) +
      (N : ℝ) * (∑ i : Fin N, x i) +
      ((s + 1) + (s + 2) - s) * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) =
      (1 / 2) * (∑ a : Fin N, ∑ b : Fin N,
        (x b - x a) * (if R a < R b then (1 : ℝ) else if R b < R a then -1 else 0)) +
      (3 / 2) * (∑ a : Fin N, ∑ b : Fin N, |(R b : ℝ) - (R a : ℝ)|) := by
    have he1 : ∑ i : Fin N, (x i + ρ i) ^ 2 =
        (∑ i, (x i) ^ 2) + 2 * (∑ i, x i * ρ i) + ∑ i, (ρ i) ^ 2 := by
      have : ∀ i : Fin N, (x i + ρ i) ^ 2 = (x i) ^ 2 + 2 * (x i * ρ i) + (ρ i) ^ 2 := fun _ => by ring
      simp_rw [this, sum_add_distrib, ← mul_sum]
    have he2 : ∑ i : Fin N, (x i + 2 * ρ i) ^ 2 =
        (∑ i, (x i) ^ 2) + 4 * (∑ i, x i * ρ i) + 4 * ∑ i, (ρ i) ^ 2 := by
      have : ∀ i : Fin N, (x i + 2 * ρ i) ^ 2 = (x i) ^ 2 + 4 * (x i * ρ i) + 4 * (ρ i) ^ 2 := fun _ => by ring
      simp_rw [this, sum_add_distrib, ← mul_sum]
    have hl1 : ∑ i : Fin N, (x i + ρ i) = (∑ i, x i) + ∑ i, ρ i := sum_add_distrib
    have hl2 : ∑ i : Fin N, (x i + 2 * ρ i) = (∑ i, x i) + 2 * ∑ i, ρ i := by
      rw [sum_add_distrib, ← mul_sum]
    have hxr_comb : 2 * (∑ i : Fin N, x i * ρ i) - (N : ℝ) * (∑ i : Fin N, x i) =
        ∑ i : Fin N, x i * (2 * (R i : ℝ) - ((N : ℝ) - 1)) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro i _; dsimp [ρ]; ring
    rw [he1, he2, hl1, hl2, sum_sgn_perm x R, ← sum_abs_perm_id R]
    rw [hρ_sum, hρ_sq] at *
    have hmain : (1 / (s + 1)) * ((∑ i : Fin N, (x i) ^ 2) + 2 * (∑ i : Fin N, x i * ρ i) + ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) +
        (1 / (s + 2)) * ((∑ i : Fin N, (x i) ^ 2) + 4 * (∑ i : Fin N, x i * ρ i) + 4 * ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) -
        (1 / s) * (∑ i : Fin N, (x i) ^ 2) -
        (N : ℝ) * ((∑ i : Fin N, x i) + ∑ i : Fin N, ((i : ℝ) + 1 / 2)) -
        (N : ℝ) * ((∑ i : Fin N, x i) + 2 * ∑ i : Fin N, ((i : ℝ) + 1 / 2)) +
        (N : ℝ) * (∑ i : Fin N, x i) +
        ((s + 1) + (s + 2) - s) * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) =
        (1 / (s + 1) + 1 / (s + 2) - 1 / s) * (∑ i : Fin N, (x i) ^ 2) +
        (2 / (s + 1) + 4 / (s + 2)) * (∑ i : Fin N, x i * ρ i) - (N : ℝ) * (∑ i : Fin N, x i) +
        (1 / (s + 1) + 4 / (s + 2) + (s + 1) + (s + 2) - s) * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) -
        3 * (N : ℝ) * (∑ i : Fin N, ((i : ℝ) + 1 / 2)) := by ring
    rw [hmain, hc_x2, hc_xr, hc_r2]
    linarith [hxr_comb]
  let term (a b : Fin N) : ℝ :=
    (1 / 2) * (|x b - x a| +
      (x b - x a) * (if R a < R b then (1 : ℝ) else if R b < R a then -1 else 0) +
      3 * |(R b : ℝ) - (R a : ℝ)| -
      |(x b + ρ b) - (x a + ρ a)| -
      |(x b + 2 * ρ b) - (x a + 2 * ρ a)|)
  have hW_eq : W_discr (s + 1) (fun i => x i + ρ i) + W_discr (s + 2) (fun i => x i + 2 * ρ i) -
      W_discr s x = ∑ a : Fin N, ∑ b : Fin N, term a b := by
    have h1 : W_discr (s + 1) (fun i => x i + ρ i) + W_discr (s + 2) (fun i => x i + 2 * ρ i) -
        W_discr s x =
        ((1 / (s + 1)) * (∑ i : Fin N, (x i + ρ i) ^ 2) +
         (1 / (s + 2)) * (∑ i : Fin N, (x i + 2 * ρ i) ^ 2) -
         (1 / s) * (∑ i : Fin N, (x i) ^ 2) -
         (N : ℝ) * (∑ i : Fin N, (x i + ρ i)) -
         (N : ℝ) * (∑ i : Fin N, (x i + 2 * ρ i)) +
         (N : ℝ) * (∑ i : Fin N, x i) +
         ((s + 1) + (s + 2) - s) * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2)) +
        (1 / 2) * (∑ a : Fin N, ∑ b : Fin N, |x b - x a|) -
        (1 / 2) * (∑ a : Fin N, ∑ b : Fin N, |(x b + ρ b) - (x a + ρ a)|) -
        (1 / 2) * (∑ a : Fin N, ∑ b : Fin N, |(x b + 2 * ρ b) - (x a + 2 * ρ a)|) := by
      unfold W_discr; ring
    rw [h1, hpoly]
    simp_rw [term]
    simp only [← mul_sum, sum_add_distrib, sum_sub_distrib]
    ring
  have hterm_sym (a b : Fin N) : term b a = term a b := by
    dsimp [term]
    have h1 : |x a - x b| = |x b - x a| := abs_sub_comm _ _
    have h2 : |(R a : ℝ) - (R b : ℝ)| = |(R b : ℝ) - (R a : ℝ)| := abs_sub_comm _ _
    have h3 : |(x a + ρ a) - (x b + ρ b)| = |(x b + ρ b) - (x a + ρ a)| := abs_sub_comm _ _
    have h4 : |(x a + 2 * ρ a) - (x b + 2 * ρ b)| = |(x b + 2 * ρ b) - (x a + 2 * ρ a)| := abs_sub_comm _ _
    have h5 : (x a - x b) * (if R b < R a then (1 : ℝ) else if R a < R b then -1 else 0) =
        (x b - x a) * (if R a < R b then (1 : ℝ) else if R b < R a then -1 else 0) := by
      rcases lt_trichotomy (R a) (R b) with h | h | h
      · rw [if_neg (not_lt_of_gt h), if_pos h, if_pos h]; ring
      · rw [h, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]; ring
      · rw [if_pos h, if_neg (not_lt_of_gt h), if_pos h]; ring
    rw [h1, h2, h3, h4, h5]
  have hterm_diag (a : Fin N) : term a a = 0 := by
    dsimp [term]
    rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
    simp
  have hterm_lt (a b : Fin N) (hab : a < b) :
      term a b = if R b < R a then M_ker (x b - x a) ((R a : ℝ) - (R b : ℝ)) else 0 := by
    have ht : 0 < x b - x a := sub_pos.mpr (hx hab)
    have hne : R a ≠ R b := fun h => hab.ne (R.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `R a < R b`: non-inversion → `0`
      rw [if_neg (not_lt_of_gt hlt)]
      have hd : 0 < (R b : ℝ) - (R a : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
      dsimp [term, ρ]
      rw [if_pos hlt]
      have h1 : |x b - x a| = x b - x a := abs_of_pos ht
      have h2 : |(R b : ℝ) - (R a : ℝ)| = (R b : ℝ) - (R a : ℝ) := abs_of_pos hd
      have h3 : |(x b + ((R b : ℝ) + 1 / 2)) - (x a + ((R a : ℝ) + 1 / 2))| =
          (x b - x a) + ((R b : ℝ) - (R a : ℝ)) := by
        rw [show (x b + ((R b : ℝ) + 1 / 2)) - (x a + ((R a : ℝ) + 1 / 2)) =
            (x b - x a) + ((R b : ℝ) - (R a : ℝ)) by ring, abs_of_pos (by linarith)]
      have h4 : |(x b + 2 * ((R b : ℝ) + 1 / 2)) - (x a + 2 * ((R a : ℝ) + 1 / 2))| =
          (x b - x a) + 2 * ((R b : ℝ) - (R a : ℝ)) := by
        rw [show (x b + 2 * ((R b : ℝ) + 1 / 2)) - (x a + 2 * ((R a : ℝ) + 1 / 2)) =
            (x b - x a) + 2 * ((R b : ℝ) - (R a : ℝ)) by ring, abs_of_pos (by linarith)]
      rw [h1, h2, h3, h4]; ring
    · -- `R b < R a`: inversion → `M_ker (x b - x a) (R a - R b)`
      rw [if_pos hgt]
      have hd : 0 < (R a : ℝ) - (R b : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hgt)
      dsimp [term, ρ, M_ker]
      rw [if_neg (not_lt_of_gt hgt), if_pos hgt]
      have h1 : |x b - x a| = x b - x a := abs_of_pos ht
      have h2 : |(R b : ℝ) - (R a : ℝ)| = (R a : ℝ) - (R b : ℝ) := by
        rw [abs_sub_comm, abs_of_pos hd]
      have h3 : |(x b + ((R b : ℝ) + 1 / 2)) - (x a + ((R a : ℝ) + 1 / 2))| =
          2 * max 0 ((x b - x a) - ((R a : ℝ) - (R b : ℝ))) - ((x b - x a) - ((R a : ℝ) - (R b : ℝ))) := by
        rw [show (x b + ((R b : ℝ) + 1 / 2)) - (x a + ((R a : ℝ) + 1 / 2)) =
            (x b - x a) - ((R a : ℝ) - (R b : ℝ)) by ring]
        rcases le_total 0 ((x b - x a) - ((R a : ℝ) - (R b : ℝ))) with h | h
        · rw [abs_of_nonneg h, max_eq_right h]; ring
        · rw [abs_of_nonpos h, max_eq_left h]; ring
      have h4 : |(x b + 2 * ((R b : ℝ) + 1 / 2)) - (x a + 2 * ((R a : ℝ) + 1 / 2))| =
          2 * max 0 ((x b - x a) - 2 * ((R a : ℝ) - (R b : ℝ))) - ((x b - x a) - 2 * ((R a : ℝ) - (R b : ℝ))) := by
        rw [show (x b + 2 * ((R b : ℝ) + 1 / 2)) - (x a + 2 * ((R a : ℝ) + 1 / 2)) =
            (x b - x a) - 2 * ((R a : ℝ) - (R b : ℝ)) by ring]
        rcases le_total 0 ((x b - x a) - 2 * ((R a : ℝ) - (R b : ℝ))) with h | h
        · rw [abs_of_nonneg h, max_eq_right h]; ring
        · rw [abs_of_nonpos h, max_eq_left h]; ring
      rw [h1, h2, h3, h4]; ring
  rw [hW_eq]
  have hsplit : ∀ a b : Fin N, term a b =
      (if a < b then term a b else 0) + (if b < a then term a b else 0) := by
    intro a b; rcases lt_trichotomy a b with h | rfl | h
    · rw [if_pos h, if_neg (not_lt_of_gt h), add_zero]
    · simp [hterm_diag]
    · rw [if_neg (not_lt_of_gt h), if_pos h, zero_add]
  have hsum2 : ∑ a : Fin N, ∑ b : Fin N, term a b =
      2 * ∑ a : Fin N, ∑ b : Fin N, if a < b then term a b else 0 := by
    have hsplit_sum : ∑ a : Fin N, ∑ b : Fin N, term a b =
        (∑ a : Fin N, ∑ b : Fin N, if a < b then term a b else 0) +
        (∑ a : Fin N, ∑ b : Fin N, if b < a then term a b else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro a _
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro b _
      exact hsplit a b
    calc ∑ a : Fin N, ∑ b : Fin N, term a b
        = (∑ a : Fin N, ∑ b : Fin N, if a < b then term a b else 0) +
          (∑ a : Fin N, ∑ b : Fin N, if b < a then term a b else 0) := hsplit_sum
      _ = (∑ a : Fin N, ∑ b : Fin N, if a < b then term a b else 0) +
          (∑ a : Fin N, ∑ b : Fin N, if a < b then term a b else 0) := by
            congr 1; rw [sum_comm]
            apply sum_congr rfl; intro a _
            apply sum_congr rfl; intro b _
            split_ifs with h
            · exact hterm_sym a b
            · rfl
      _ = 2 * ∑ a : Fin N, ∑ b : Fin N, if a < b then term a b else 0 := by ring
  rw [hsum2]
  congr 1
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  by_cases hab : a < b
  · rw [if_pos hab, hterm_lt a b hab]
    by_cases hR : R b < R a
    · rw [if_pos hR, if_pos ⟨hab, hR⟩]
    · rw [if_neg hR, if_neg (fun h => hR h.2)]
  · rw [if_neg hab, if_neg (fun h => hab h.1)]

private theorem footrule_le_two_inv {N : ℕ} (R : Equiv.Perm (Fin N)) :
    ∑ i : Fin N, |(R i : ℝ) - (i : ℝ)| ≤
      2 * ((∑ a : Fin N, ∑ b : Fin N, if a < b ∧ R b < R a then (1 : ℕ) else 0 : ℕ) : ℝ) := by
  have hpt (i : Fin N) : |(R i : ℝ) - (i : ℝ)| ≤
      ((univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card : ℝ) +
      ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ) := by
    have hRi : (R i).val = (univ.filter (fun j : Fin N => R j < R i)).card := by
      have hbij : (univ.filter (fun j : Fin N => R j < R i)).image (fun j => (R j).val) = range (R i).val := by
        ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hk; refine ⟨R.symm ⟨k, lt_trans hk (R i).isLt⟩, ?_, ?_⟩
          · simp [Fin.lt_def, hk]
          · simp
      have hinj : Function.Injective (fun j : Fin N => (R j).val) := Fin.val_injective.comp R.injective
      rw [← card_range (R i).val, ← hbij, card_image_of_injective _ hinj]
    have hi : i.val = (univ.filter (fun j : Fin N => j < i)).card := by
      have hbij : (univ.filter (fun j : Fin N => j < i)).image Fin.val = range i.val := by
        ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hk; exact ⟨⟨k, lt_trans hk i.isLt⟩, hk, rfl⟩
      rw [← card_range i.val, ← hbij, card_image_of_injective _ Fin.val_injective]
    have hpart1 : (univ.filter (fun j : Fin N => R j < R i)) =
        (univ.filter (fun j : Fin N => j < i ∧ R j < R i)) ∪
        (univ.filter (fun j : Fin N => i < j ∧ R j < R i)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro hlt
        rcases lt_trichotomy j i with h | rfl | h
        · exact Or.inl ⟨h, hlt⟩
        · exact False.elim (lt_irrefl _ hlt)
        · exact Or.inr ⟨h, hlt⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    have hdisj1 : Disjoint (univ.filter (fun j : Fin N => j < i ∧ R j < R i))
        (univ.filter (fun j : Fin N => i < j ∧ R j < R i)) := by
      rw [disjoint_left]; intro j h1 h2
      simp only [mem_filter] at h1 h2; exact (lt_asymm h1.2.1 h2.2.1)
    have hpart2 : (univ.filter (fun j : Fin N => j < i)) =
        (univ.filter (fun j : Fin N => j < i ∧ R j < R i)) ∪
        (univ.filter (fun j : Fin N => j < i ∧ R i < R j)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro hlt
        have hne : R j ≠ R i := fun h => hlt.ne (R.injective h)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hlt, h⟩
        · exact Or.inr ⟨hlt, h⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj2 : Disjoint (univ.filter (fun j : Fin N => j < i ∧ R j < R i))
        (univ.filter (fun j : Fin N => j < i ∧ R i < R j)) := by
      rw [disjoint_left]; intro j h1 h2
      simp only [mem_filter] at h1 h2; exact (lt_asymm h1.2.2 h2.2.2)
    have hc1 : (R i).val = (univ.filter (fun j : Fin N => j < i ∧ R j < R i)).card +
        (univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card := by
      rw [hRi, hpart1, card_union_of_disjoint hdisj1]
    have hc2 : i.val = (univ.filter (fun j : Fin N => j < i ∧ R j < R i)).card +
        (univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card := by
      rw [hi, hpart2, card_union_of_disjoint hdisj2]
    have hdiff : (R i : ℝ) - (i : ℝ) =
        ((univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card : ℝ) -
        ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ) := by
      have h1R : ((R i).val : ℝ) = ((univ.filter (fun j : Fin N => j < i ∧ R j < R i)).card : ℝ) +
          ((univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card : ℝ) := by exact_mod_cast hc1
      have h2R : (i.val : ℝ) = ((univ.filter (fun j : Fin N => j < i ∧ R j < R i)).card : ℝ) +
          ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ) := by exact_mod_cast hc2
      linarith
    rw [hdiff]
    have ha : (0 : ℝ) ≤ ((univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card : ℝ) := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  calc ∑ i : Fin N, |(R i : ℝ) - (i : ℝ)|
      ≤ ∑ i : Fin N, (((univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card : ℝ) +
          ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ)) :=
        sum_le_sum (fun i _ => hpt i)
    _ = (∑ i : Fin N, ((univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card : ℝ)) +
        (∑ i : Fin N, ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ)) := sum_add_distrib
    _ = 2 * ((∑ a : Fin N, ∑ b : Fin N, if a < b ∧ R b < R a then (1 : ℕ) else 0 : ℕ) : ℝ) := by
        have h1 : (∑ i : Fin N, ((univ.filter (fun j : Fin N => i < j ∧ R j < R i)).card : ℝ)) =
            ((∑ a : Fin N, ∑ b : Fin N, if a < b ∧ R b < R a then (1 : ℕ) else 0 : ℕ) : ℝ) := by
          push_cast; apply sum_congr rfl; intro i _
          rw [card_eq_sum_ones, sum_filter]; push_cast; rfl
        have h2 : (∑ i : Fin N, ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ)) =
            ((∑ a : Fin N, ∑ b : Fin N, if a < b ∧ R b < R a then (1 : ℕ) else 0 : ℕ) : ℝ) := by
          push_cast
          have : ∑ i : Fin N, ((univ.filter (fun j : Fin N => j < i ∧ R i < R j)).card : ℝ) =
              ∑ i : Fin N, ∑ j : Fin N, if j < i ∧ R i < R j then (1 : ℝ) else 0 := by
            apply sum_congr rfl; intro i _
            rw [card_eq_sum_ones, sum_filter]; push_cast; rfl
          rw [this, sum_comm]
        rw [h1, h2]; ring

end Sec_QuadIdentity

section Sec_DiscreteCubic

private lemma sum_range_odd (n : ℕ) :
    ∑ m ∈ range n, (2 * (m : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma sum_half_sq (n : ℕ) :
    ∑ k ∈ range n, ((k : ℝ) + 1 / 2) ^ 2 = (n : ℝ) ^ 3 / 3 - (n : ℝ) / 12 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]; push_cast; ring

private lemma sum_Ioc_midpoint (y M : ℕ) (h : y ≤ M) :
    ∑ z ∈ Ioc y M, ((z : ℝ) - 1 / 2) = ((M : ℝ) ^ 2 - (y : ℝ) ^ 2) / 2 := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M h ih =>
    have hset : Ioc y (M + 1) = insert (M + 1) (Ioc y M) := by
      ext z; simp only [mem_Ioc, mem_insert]; omega
    rw [hset, sum_insert (by simp), ih]; push_cast; ring

private lemma sum_Ioc_midpoint_sq (K M : ℕ) (h : K ≤ M) (a : ℝ) :
    ∑ z ∈ Ioc K M, ((z : ℝ) - 1 / 2 - a) ^ 2 =
      (((M : ℝ) - a) ^ 3 - ((K : ℝ) - a) ^ 3) / 3 - ((M : ℝ) - (K : ℝ)) / 12 := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M h ih =>
    have hset : Ioc K (M + 1) = insert (M + 1) (Ioc K M) := by
      ext z; simp only [mem_Ioc, mem_insert]; omega
    rw [hset, sum_insert (by simp), ih]; push_cast; ring

private theorem discrete_cubic_identity {N M : ℕ} (p : ℝ) (hp : p ≠ 0)
    (y : Fin N → ℕ) (hy : Monotone y) (hle : ∀ i, y i ≤ M) :
    let cnt (z : ℕ) : ℕ := (univ.filter (fun i : Fin N => y i < z)).card
    ∑ z ∈ range (M + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 =
      W_discr p (fun i => (y i : ℝ)) +
      ((M : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) +
      p * (N : ℝ) / 12 - (M : ℝ) / (12 * p ^ 2) + 1 / (4 * p ^ 2) := by
  intro cnt
  have hcnt_sq (z : ℕ) : ((cnt z : ℕ) : ℝ) ^ 2 =
      ∑ i : Fin N, if y i < z then 2 * (i : ℝ) + 1 else 0 := by
    let k := cnt z
    have hset : univ.filter (fun i : Fin N => y i < z) = univ.filter (fun i : Fin N => i.val < k) := by
      have hdown : ∀ a b : Fin N, b ∈ univ.filter (fun i : Fin N => y i < z) → a ≤ b →
          a ∈ univ.filter (fun i : Fin N => y i < z) := by
        intro a b hb hab
        simp only [mem_filter, mem_univ, true_and] at hb ⊢
        exact lt_of_le_of_lt (hy hab) hb
      ext a
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro ha
        have hsub : univ.filter (fun i : Fin N => i ≤ a) ⊆ univ.filter (fun i : Fin N => y i < z) :=
          fun i hi => hdown i a (mem_filter.mpr ⟨mem_univ _, ha⟩) (mem_filter.mp hi).2
        have hc : a.val + 1 ≤ k := by
          have hcard : (univ.filter (fun i : Fin N => i ≤ a)).card = a.val + 1 := by
            have hbij : (univ.filter (fun i : Fin N => i ≤ a)).image Fin.val = range (a.val + 1) := by
              ext m; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact Nat.lt_succ_of_le hi
              · intro hm; exact ⟨⟨m, by omega⟩, Nat.le_of_lt_succ hm, rfl⟩
            rw [← card_range (a.val + 1), ← hbij, card_image_of_injective _ Fin.val_injective]
          rw [← hcard]; exact card_le_card hsub
        omega
      · intro hak
        by_contra hnot
        have hsub : univ.filter (fun i : Fin N => y i < z) ⊆ univ.filter (fun i : Fin N => i.val < a.val) := by
          intro i hi
          rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
          by_contra! hle'
          have := hdown a i hi hle'
          exact hnot (mem_filter.mp this).2
        have hc : k ≤ a.val := by
          have hcard : (univ.filter (fun i : Fin N => i.val < a.val)).card = a.val := by
            have hbij : (univ.filter (fun i : Fin N => i.val < a.val)).image Fin.val = range a.val := by
              ext m; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact hi
              · intro hm; exact ⟨⟨m, lt_trans hm a.isLt⟩, hm, rfl⟩
            calc (univ.filter (fun i : Fin N => i.val < a.val)).card
                = ((univ.filter (fun i : Fin N => i.val < a.val)).image Fin.val).card :=
                    (card_image_of_injective _ Fin.val_injective).symm
              _ = (range a.val).card := by rw [hbij]
              _ = a.val := card_range a.val
          rw [← hcard]; exact card_le_card hsub
        omega
    rw [← sum_filter, hset]
    have hbij : (univ.filter (fun i : Fin N => i.val < k)).image Fin.val = range k := by
      have hk_le : k ≤ N := by
        calc k = (univ.filter (fun i : Fin N => y i < z)).card := rfl
          _ ≤ univ.card := card_le_card (filter_subset _ _)
          _ = N := card_fin N
      ext m; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm hk_le⟩, hm, rfl⟩
    have hsum_eq : ∑ i ∈ univ.filter (fun i : Fin N => i.val < k), (2 * (i : ℝ) + 1) =
        ∑ m ∈ range k, (2 * (m : ℝ) + 1) := by
      rw [← hbij, sum_image (fun a _ b _ h => Fin.val_injective h)]
    rw [hsum_eq, sum_range_odd k]
  have hS1 : ∑ z ∈ range (M + 1), ((cnt z : ℝ) ^ 2) =
      (N : ℝ) ^ 2 * (M : ℝ) - 2 * ∑ i : Fin N, ((i : ℝ) + 1 / 2) * (y i : ℝ) := by
    simp_rw [hcnt_sq]
    rw [sum_comm]
    have hinner (i : Fin N) : ∑ z ∈ range (M + 1), (if y i < z then 2 * (i : ℝ) + 1 else 0) =
        (2 * (i : ℝ) + 1) * ((M : ℝ) - (y i : ℝ)) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard : ((range (M + 1)).filter (fun z => y i < z)).card = M - y i := by
        have hset : (range (M + 1)).filter (fun z => y i < z) = Ioc (y i) M := by
          ext z; simp only [mem_filter, mem_range, mem_Ioc]; omega
        rw [hset, Nat.card_Ioc]
      rw [hcard]
      have hcast : ((M - y i : ℕ) : ℝ) = (M : ℝ) - (y i : ℝ) := Nat.cast_sub (hle i)
      rw [hcast]; ring
    simp_rw [hinner]
    have hsum_odd : ∑ i : Fin N, (2 * (i : ℝ) + 1) = (N : ℝ) ^ 2 := by
      have hbij : (univ : Finset (Fin N)).image Fin.val = range N := by
        ext m; simp only [mem_image, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨i, rfl⟩; exact i.isLt
        · intro hm; exact ⟨⟨m, hm⟩, rfl⟩
      have : ∑ i : Fin N, (2 * (i : ℝ) + 1) = ∑ m ∈ range N, (2 * (m : ℝ) + 1) := by
        rw [← hbij, sum_image (fun a _ b _ h => Fin.val_injective h)]
      rw [this, sum_range_odd N]
    have hrew : ∑ i : Fin N, (2 * (i : ℝ) + 1) * ((M : ℝ) - (y i : ℝ)) =
        (∑ i : Fin N, (2 * (i : ℝ) + 1)) * (M : ℝ) -
        2 * ∑ i : Fin N, ((i : ℝ) + 1 / 2) * (y i : ℝ) := by
      rw [sum_mul, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro i _; ring
    rw [hrew, hsum_odd]
  have hS2 : ∑ z ∈ range (M + 1), ((z : ℝ) - 1 / 2) * (cnt z : ℝ) =
      ((N : ℝ) * (M : ℝ) ^ 2 - ∑ i : Fin N, (y i : ℝ) ^ 2) / 2 := by
    have hcnt_sum (z : ℕ) : (cnt z : ℝ) = ∑ i : Fin N, if y i < z then (1 : ℝ) else 0 := by
      dsimp [cnt]; rw [card_eq_sum_ones, sum_filter]; push_cast; rfl
    simp_rw [hcnt_sum, mul_sum]
    rw [sum_comm]
    have hinner (i : Fin N) : ∑ z ∈ range (M + 1), ((z : ℝ) - 1 / 2) * (if y i < z then (1 : ℝ) else 0) =
        ((M : ℝ) ^ 2 - (y i : ℝ) ^ 2) / 2 := by
      have h1 : ∑ z ∈ range (M + 1), ((z : ℝ) - 1 / 2) * (if y i < z then (1 : ℝ) else 0) =
          ∑ z ∈ (range (M + 1)).filter (fun z => y i < z), ((z : ℝ) - 1 / 2) := by
        rw [sum_filter]; apply sum_congr rfl; intro z _; split_ifs <;> ring
      have hset : (range (M + 1)).filter (fun z => y i < z) = Ioc (y i) M := by
        ext z; simp only [mem_filter, mem_range, mem_Ioc]; omega
      rw [h1, hset, sum_Ioc_midpoint (y i) M (hle i)]
    simp_rw [hinner]
    rw [← sum_div, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul]
  have hS3 : ∑ z ∈ range (M + 1), ((z : ℝ) - 1 / 2) ^ 2 =
      (M : ℝ) ^ 3 / 3 - (M : ℝ) / 12 + 1 / 4 := by
    rw [sum_range_succ']
    have hshift : ∑ k ∈ range M, (((k + 1 : ℕ) : ℝ) - 1 / 2) ^ 2 =
        ∑ k ∈ range M, ((k : ℝ) + 1 / 2) ^ 2 := by
      apply sum_congr rfl; intro k _; push_cast; ring
    rw [hshift, sum_half_sq]; push_cast; ring
  have hW_mon : W_discr p (fun i => (y i : ℝ)) =
      (1 / p) * (∑ i : Fin N, (y i : ℝ) ^ 2) - 2 * (∑ i : Fin N, ((i : ℝ) + 1 / 2) * (y i : ℝ)) +
      p * ((N : ℝ) ^ 3 / 3 - (N : ℝ) / 12) := by
    rw [W_discr_eq_sorted p hp (fun i => (y i : ℝ)) (Equiv.refl (Fin N)) (fun _ _ h => Nat.cast_le.mpr (hy h))]
    have hexp : ∑ i : Fin N, ((y i : ℝ) - p * ((i : ℝ) + 1 / 2)) ^ 2 =
        (∑ i : Fin N, (y i : ℝ) ^ 2) - 2 * p * (∑ i : Fin N, ((i : ℝ) + 1 / 2) * (y i : ℝ)) +
        p ^ 2 * (∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2) := by
      have : ∀ i : Fin N, ((y i : ℝ) - p * ((i : ℝ) + 1 / 2)) ^ 2 =
          (y i : ℝ) ^ 2 - 2 * p * (((i : ℝ) + 1 / 2) * (y i : ℝ)) + p ^ 2 * ((i : ℝ) + 1 / 2) ^ 2 := fun _ => by ring
      simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hsum_b : ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2 = (N : ℝ) ^ 3 / 3 - (N : ℝ) / 12 := by
      have hbij : (univ : Finset (Fin N)).image Fin.val = range N := by
        ext m; simp only [mem_image, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨i, rfl⟩; exact i.isLt
        · intro hm; exact ⟨⟨m, hm⟩, rfl⟩
      rw [show ∑ i : Fin N, ((i : ℝ) + 1 / 2) ^ 2 = ∑ m ∈ range N, ((m : ℝ) + 1 / 2) ^ 2 by
        rw [← hbij, sum_image (fun a _ b _ h => Fin.val_injective h)], sum_half_sq]
    simp only [Equiv.refl_apply]
    rw [hexp, hsum_b]; field_simp; try ring
  have hLHS : ∑ z ∈ range (M + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 =
      (∑ z ∈ range (M + 1), (cnt z : ℝ) ^ 2) -
      (2 / p) * (∑ z ∈ range (M + 1), ((z : ℝ) - 1 / 2) * (cnt z : ℝ)) +
      (1 / p ^ 2) * (∑ z ∈ range (M + 1), ((z : ℝ) - 1 / 2) ^ 2) := by
    have : ∀ z : ℕ, ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 =
        (cnt z : ℝ) ^ 2 - (2 / p) * (((z : ℝ) - 1 / 2) * (cnt z : ℝ)) +
        (1 / p ^ 2) * ((z : ℝ) - 1 / 2) ^ 2 := fun _ => by field_simp; try ring
    simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hLHS, hS1, hS2, hS3, hW_mon]
  field_simp; try ring

private theorem discrete_sum_le_W {N T : ℕ} (p : ℝ) (hp : 1 ≤ p) (y : Fin N → ℕ)
    (hT : (T : ℝ) ≤ p * (N : ℝ) + 1) :
    let cnt (z : ℕ) : ℕ := (univ.filter (fun i : Fin N => y i < z)).card
    ∑ z ∈ range T, ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 ≤
      W_discr p (fun i => (y i : ℝ)) + p * (N : ℝ) / 12 + 1 := by
  intro cnt
  let σ := Tuple.sort y
  let ys : Fin N → ℕ := y ∘ σ
  have hys_mono : Monotone ys := Tuple.monotone_sort y
  have hcnt_eq (z : ℕ) : cnt z = (univ.filter (fun i : Fin N => ys i < z)).card := by
    dsimp [cnt, ys]
    have hbij : (univ.filter (fun i : Fin N => y (σ i) < z)).image σ =
        univ.filter (fun i : Fin N => y i < z) := by
      ext j; simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hj; exact ⟨σ.symm j, by simpa using hj, by simp⟩
    rw [← hbij, card_image_of_injective _ σ.injective]
  have hW_eq : W_discr p (fun i => (y i : ℝ)) = W_discr p (fun i => (ys i : ℝ)) := by
    rw [W_discr_eq_sorted p (by linarith) (fun i => (y i : ℝ)) σ
          (fun _ _ h => Nat.cast_le.mpr (hys_mono h)),
        W_discr_eq_sorted p (by linarith) (fun i => (ys i : ℝ)) (Equiv.refl (Fin N))
          (fun _ _ h => Nat.cast_le.mpr (hys_mono h))]
    rfl
  let K : ℕ := ⌊p * (N : ℝ)⌋₊ + 1
  have hpN_nn : 0 ≤ p * (N : ℝ) := by positivity
  have hK_gt : p * (N : ℝ) < (K : ℝ) := by
    dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
  have hK_le : (K : ℝ) ≤ p * (N : ℝ) + 1 := by
    dsimp [K]; push_cast; linarith [Nat.floor_le hpN_nn]
  have hT_le_K : T ≤ K + 1 := by
    have h1 : (T : ℝ) < (K : ℝ) + 1 := by linarith
    exact_mod_cast h1.le
  let M : ℕ := max (univ.sup ys) K
  have hleM : ∀ i : Fin N, ys i ≤ M := fun i => le_trans (le_sup (mem_univ i)) (le_max_left _ _)
  have hKM : K ≤ M := le_max_right _ _
  have hid := discrete_cubic_identity p (by linarith) ys hys_mono hleM
  have hsplit : ∑ z ∈ range (M + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 =
      (∑ z ∈ range (K + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2) +
      (∑ z ∈ Ioc K M, ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2) := by
    have hpart : range (M + 1) = range (K + 1) ∪ Ioc K M := by
      ext z; simp only [mem_range, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (range (K + 1)) (Ioc K M) := by
      rw [disjoint_left]; intro z h1 h2; simp only [mem_range, mem_Ioc] at h1 h2; omega
    rw [hpart, sum_union hdisj]
  have htail : ∑ z ∈ Ioc K M, ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 ≥
      (((M : ℝ) - p * (N : ℝ)) ^ 3 - ((K : ℝ) - p * (N : ℝ)) ^ 3) / (3 * p ^ 2) -
      ((M : ℝ) - (K : ℝ)) / (12 * p ^ 2) := by
    have hpt (z : ℕ) (hz : z ∈ Ioc K M) :
        (((z : ℝ) - 1 / 2 - p * (N : ℝ)) / p) ^ 2 ≤ ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 := by
      have hzK : K + 1 ≤ z := (mem_Ioc.mp hz).1
      have hzR : (K : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hzK
      have hcnt_le : (cnt z : ℝ) ≤ (N : ℝ) := by
        have : cnt z ≤ N := by
          calc cnt z ≤ univ.card := card_le_card (filter_subset _ _)
            _ = N := card_fin N
        exact_mod_cast this
      have hpos : 0 ≤ ((z : ℝ) - 1 / 2 - p * (N : ℝ)) / p := by
        apply div_nonneg _ (by linarith); linarith
      have hle' : ((z : ℝ) - 1 / 2 - p * (N : ℝ)) / p ≤ ((z : ℝ) - 1 / 2) / p - (cnt z : ℝ) := by
        have h1 : ((z : ℝ) - 1 / 2 - p * (N : ℝ)) / p = ((z : ℝ) - 1 / 2) / p - (N : ℝ) := by
          field_simp
        linarith
      have hsq : (((z : ℝ) - 1 / 2 - p * (N : ℝ)) / p) ^ 2 ≤
          (((z : ℝ) - 1 / 2) / p - (cnt z : ℝ)) ^ 2 := by
        nlinarith [hpos, hle']
      linarith [show ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 =
          (((z : ℝ) - 1 / 2) / p - (cnt z : ℝ)) ^ 2 by ring]
    have h1 : ∑ z ∈ Ioc K M, (((z : ℝ) - 1 / 2 - p * (N : ℝ)) / p) ^ 2 ≤
        ∑ z ∈ Ioc K M, ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 :=
      sum_le_sum hpt
    have h2 : ∑ z ∈ Ioc K M, (((z : ℝ) - 1 / 2 - p * (N : ℝ)) / p) ^ 2 =
        (1 / p ^ 2) * ∑ z ∈ Ioc K M, ((z : ℝ) - 1 / 2 - p * (N : ℝ)) ^ 2 := by
      rw [mul_sum]; apply sum_congr rfl; intro z _; field_simp
    rw [h2, sum_Ioc_midpoint_sq K M hKM (p * (N : ℝ))] at h1
    have hrew : (1 / p ^ 2) * ((((M : ℝ) - p * (N : ℝ)) ^ 3 - ((K : ℝ) - p * (N : ℝ)) ^ 3) / 3 -
        ((M : ℝ) - (K : ℝ)) / 12) =
        (((M : ℝ) - p * (N : ℝ)) ^ 3 - ((K : ℝ) - p * (N : ℝ)) ^ 3) / (3 * p ^ 2) -
        ((M : ℝ) - (K : ℝ)) / (12 * p ^ 2) := by
      have hpne : p ≠ 0 := by linarith
      field_simp
    linarith
  have hK_bd : ∑ z ∈ range (K + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 ≤
      W_discr p (fun i => (ys i : ℝ)) +
      ((K : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) +
      p * (N : ℝ) / 12 - (K : ℝ) / (12 * p ^ 2) + 1 / (4 * p ^ 2) := by
    have hid' : ∑ z ∈ range (M + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 =
        W_discr p (fun i => (ys i : ℝ)) +
        ((M : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) +
        p * (N : ℝ) / 12 - (M : ℝ) / (12 * p ^ 2) + 1 / (4 * p ^ 2) := by
      simpa only [← hcnt_eq] using hid
    have hcancel : ((M : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) -
        (((M : ℝ) - p * (N : ℝ)) ^ 3 - ((K : ℝ) - p * (N : ℝ)) ^ 3) / (3 * p ^ 2) =
        ((K : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) := by ring
    have hcancel2 : - ((M : ℝ) / (12 * p ^ 2)) + ((M : ℝ) - (K : ℝ)) / (12 * p ^ 2) =
        - ((K : ℝ) / (12 * p ^ 2)) := by ring
    linarith [hid', hsplit, htail, hcancel, hcancel2]
  have hsmall : ((K : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) - (K : ℝ) / (12 * p ^ 2) + 1 / (4 * p ^ 2) ≤ 1 := by
    have hp2 : (1 : ℝ) ≤ p ^ 2 := by nlinarith
    have hcub : ((K : ℝ) - p * (N : ℝ)) ^ 3 ≤ 1 := by
      have h0 : 0 ≤ (K : ℝ) - p * (N : ℝ) := by linarith
      have h1 : (K : ℝ) - p * (N : ℝ) ≤ 1 := by linarith
      nlinarith [sq_nonneg ((K : ℝ) - p * (N : ℝ))]
    have h1 : ((K : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : 0 ≤ (K : ℝ) / (12 * p ^ 2) := by positivity
    have h3 : 1 / (4 * p ^ 2) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hsub : ∑ z ∈ range T, ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 ≤
      ∑ z ∈ range (K + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2 := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono hT_le_K)
    intro _ _ _; exact sq_nonneg _
  rw [hW_eq]
  linarith

private theorem W_le_discrete_sum {N M : ℕ} (p : ℝ) (hp : 1 ≤ p)
    (y : Fin N → ℕ) (hy : Monotone y) (hle : ∀ i, y i ≤ M) (hMpN : p * (N : ℝ) ≤ (M : ℝ)) :
    let cnt (z : ℕ) : ℕ := (univ.filter (fun i : Fin N => y i < z)).card
    W_discr p (fun i => (y i : ℝ)) ≤
      (∑ z ∈ range (M + 1), ((cnt z : ℝ) - ((z : ℝ) - 1 / 2) / p) ^ 2) + (M : ℝ) / (12 * p ^ 2) := by
  intro cnt
  have hid := discrete_cubic_identity p (by linarith) y hy hle
  have hcub : 0 ≤ ((M : ℝ) - p * (N : ℝ)) ^ 3 / (3 * p ^ 2) := by
    apply div_nonneg (pow_nonneg (by linarith) 3) (by positivity)
  have h1 : 0 ≤ p * (N : ℝ) / 12 := by positivity
  have h2 : 0 ≤ 1 / (4 * p ^ 2) := by positivity
  linarith

end Sec_DiscreteCubic


section Sec_TwoOneHelpers

private lemma sq_shift_upper (u c : ℝ) : (u + c) ^ 2 ≤ (11 / 10 : ℝ) * u ^ 2 + 11 * c ^ 2 := by
  have h : 0 ≤ (u - 10 * c) ^ 2 := sq_nonneg _
  linarith

private lemma sq_shift_lower (u c : ℝ) : (9 / 10 : ℝ) * u ^ 2 - 9 * c ^ 2 ≤ (u + c) ^ 2 := by
  have h : 0 ≤ (u + 10 * c) ^ 2 := sq_nonneg _
  linarith

private lemma sq_absorb_two (e0 e1 B : ℝ) (h : |e1 - 2 * e0| ≤ B) :
    3 * e0 ^ 2 - 3 * B ^ 2 ≤ e1 ^ 2 := by
  have hb : (e1 - 2 * e0) ^ 2 ≤ B ^ 2 := by
    have h0 : 0 ≤ B := le_trans (abs_nonneg _) h
    nlinarith [abs_le.mp h]
  have hid : e1 ^ 2 - (3 * e0 ^ 2 - 3 * (e1 - 2 * e0) ^ 2) = (e0 + 2 * (e1 - 2 * e0)) ^ 2 := by ring
  nlinarith [sq_nonneg (e0 + 2 * (e1 - 2 * e0))]

private lemma fin_l1_le_sqrt_l2 {N : ℕ} (u : Fin N → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hsq : ∑ i : Fin N, (u i) ^ 2 ≤ B ^ 2 * (N : ℝ)) :
    ∑ i : Fin N, |u i| ≤ B * (N : ℝ) := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hcs : (∑ i : Fin N, |u i|) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, (u i) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin N))) (f := fun i => |u i|)
    simp only [card_fin, sq_abs] at h1
    exact h1
  have h2 : (∑ i : Fin N, |u i|) ^ 2 ≤ (B * (N : ℝ)) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hsq hNpos.le
    nlinarith [hcs, h3]
  have hlhs : 0 ≤ ∑ i : Fin N, |u i| := sum_nonneg (fun _ _ => abs_nonneg _)
  have hrhs : 0 ≤ B * (N : ℝ) := mul_nonneg hB hNpos.le
  nlinarith [sq_nonneg (B * (N : ℝ) - ∑ i : Fin N, |u i|)]

private lemma x_approx_from_count (C_e : ℝ) (hCe : 0 ≤ C_e) (k x : ℕ)
    (h : |(k : ℝ) - (x : ℝ) / s2| ≤ C_e * Real.sqrt ((x : ℝ) + 1)) :
    |(x : ℝ) - s2 * (k : ℝ)| ≤ (s2 * C_e * (2 + 2 * C_e)) * Real.sqrt ((k : ℝ) + 1) := by
  have hs_pos : 0 < s2 := s2_pos
  have hs_lt : s2 < 3 / 2 := s2_lt
  have h1 : (x : ℝ) / s2 ≤ (k : ℝ) + C_e * Real.sqrt ((x : ℝ) + 1) := by
    linarith [(abs_le.mp h).1]
  have h2 : (x : ℝ) ≤ s2 * (k : ℝ) + s2 * C_e * Real.sqrt ((x : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left h1 hs_pos.le
    have hrew : s2 * ((x : ℝ) / s2) = (x : ℝ) := by field_simp
    nlinarith
  have hsqrt_le : s2 * C_e * Real.sqrt ((x : ℝ) + 1) ≤ ((x : ℝ) + 1) / 2 + (s2 * C_e) ^ 2 / 2 := by
    have hsq := sq_nonneg (Real.sqrt ((x : ℝ) + 1) - s2 * C_e)
    have hr := Real.sq_sqrt (show (0 : ℝ) ≤ (x : ℝ) + 1 by positivity)
    nlinarith
  have hx_ub : (x : ℝ) + 1 ≤ (2 + 2 * C_e) ^ 2 * ((k : ℝ) + 1) := by
    have h3 : (x : ℝ) + 1 ≤ 2 * s2 * (k : ℝ) + (s2 * C_e) ^ 2 + 2 := by linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hs2_sq : s2 ^ 2 = 2 := s2_sq
    nlinarith [sq_nonneg C_e, h3, hs_lt, hs2_sq, hk_nn]
  have hrt_ub : Real.sqrt ((x : ℝ) + 1) ≤ (2 + 2 * C_e) * Real.sqrt ((k : ℝ) + 1) := by
    have hle := Real.sqrt_le_sqrt hx_ub
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at hle
    exact hle
  have hdiff : |(x : ℝ) - s2 * (k : ℝ)| = s2 * |(k : ℝ) - (x : ℝ) / s2| := by
    have : (x : ℝ) - s2 * (k : ℝ) = - (s2 * ((k : ℝ) - (x : ℝ) / s2)) := by field_simp; ring
    rw [this, abs_neg, abs_mul, abs_of_pos hs_pos]
  rw [hdiff]
  calc s2 * |(k : ℝ) - (x : ℝ) / s2|
      ≤ s2 * (C_e * Real.sqrt ((x : ℝ) + 1)) := mul_le_mul_of_nonneg_left h hs_pos.le
    _ ≤ s2 * (C_e * ((2 + 2 * C_e) * Real.sqrt ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrt_ub hCe) hs_pos.le
    _ = (s2 * C_e * (2 + 2 * C_e)) * Real.sqrt ((k : ℝ) + 1) := by ring

private lemma tri_future_ge (a b m : ℝ) (ha : m ≤ -a) (hb : m ≤ b) (hm : 0 ≤ m) :
    m ≤ tri a b := by
  unfold tri
  have ha0 : max 0 a = 0 := max_eq_left (by linarith)
  have hb0 : max 0 b = b := max_eq_right (by linarith)
  rw [ha0, hb0]
  rcases le_total 0 (a + b) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

private lemma s2_lt_142 : s2 < 142 / 100 := by
  have hsq : s2 ^ 2 < (142 / 100 : ℝ) ^ 2 := by rw [s2_sq]; norm_num
  nlinarith [s2_pos]

private lemma two_one_I1_ge_3I0 (U M Y : ℕ → Prop) [DecidablePred U] [DecidablePred M] [DecidablePred Y] (K_rig : ℕ)
    (hUY : ∀ z : ℕ, |(((range z).filter U).card : ℤ) + (((range z).filter Y).card : ℤ) - z| ≤ K_rig)
    (hMY : ∀ z : ℕ, |(((range z).filter M).card : ℤ) + 2 * (((range z).filter Y).card : ℤ) - z| ≤ K_rig)
    (T : ℕ) :
    3 * (∑ z ∈ range T, ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) ^ 2) -
      27 * (K_rig : ℝ) ^ 2 * (T : ℝ) ≤
    ∑ z ∈ range T, ((((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2 := by
  have hs2_sq : s2 ^ 2 = 2 := s2_sq
  have hs_pos : 0 < s2 := s2_pos
  have hpt (z : ℕ) :
      3 * ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) ^ 2 - 27 * (K_rig : ℝ) ^ 2 ≤
        ((((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2 := by
    let e0 := (((range z).filter U).card : ℝ) - (z : ℝ) / s2
    let e1 := (((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)
    let e2 := (((range z).filter Y).card : ℝ) - (z : ℝ) / (s2 + 2)
    have hUY_R : |e0 + e2| ≤ (K_rig : ℝ) := by
      have h1 : (1 : ℝ) / s2 + 1 / (s2 + 2) = 1 := by
        have : s2 ≠ 0 := hs_pos.ne'
        have : s2 + 2 ≠ 0 := by linarith
        field_simp; nlinarith [hs2_sq]
      have h2 : e0 + e2 = ((((range z).filter U).card : ℤ) + (((range z).filter Y).card : ℤ) - (z : ℤ) : ℤ) := by
        dsimp [e0, e2]; push_cast
        have : (z : ℝ) / s2 + (z : ℝ) / (s2 + 2) = (z : ℝ) := by
          calc (z : ℝ) / s2 + (z : ℝ) / (s2 + 2) = (z : ℝ) * (1 / s2 + 1 / (s2 + 2)) := by ring
            _ = (z : ℝ) := by rw [h1, mul_one]
        linarith
      rw [h2]; exact_mod_cast hUY z
    have hMY_R : |e1 + 2 * e2| ≤ (K_rig : ℝ) := by
      have h1 : (1 : ℝ) / (s2 + 1) + 2 / (s2 + 2) = 1 := by
        have : s2 + 1 ≠ 0 := by linarith
        have : s2 + 2 ≠ 0 := by linarith
        field_simp; nlinarith [hs2_sq]
      have h2 : e1 + 2 * e2 = ((((range z).filter M).card : ℤ) + 2 * (((range z).filter Y).card : ℤ) - (z : ℤ) : ℤ) := by
        dsimp [e1, e2]; push_cast
        have : (z : ℝ) / (s2 + 1) + 2 * ((z : ℝ) / (s2 + 2)) = (z : ℝ) := by
          calc (z : ℝ) / (s2 + 1) + 2 * ((z : ℝ) / (s2 + 2)) = (z : ℝ) * (1 / (s2 + 1) + 2 / (s2 + 2)) := by ring
            _ = (z : ℝ) := by rw [h1, mul_one]
        linarith
      rw [h2]; exact_mod_cast hMY z
    have hdiff : |e1 - 2 * e0| ≤ 3 * (K_rig : ℝ) := by
      have heq : e1 - 2 * e0 = (e1 + 2 * e2) - 2 * (e0 + e2) := by ring
      rw [heq]
      calc |(e1 + 2 * e2) - 2 * (e0 + e2)|
          ≤ |e1 + 2 * e2| + |2 * (e0 + e2)| := abs_sub _ _
        _ = |e1 + 2 * e2| + 2 * |e0 + e2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (K_rig : ℝ) + 2 * (K_rig : ℝ) := by linarith
        _ = 3 * (K_rig : ℝ) := by ring
    have habs := sq_absorb_two e0 e1 (3 * (K_rig : ℝ)) hdiff
    have h27 : 3 * (3 * (K_rig : ℝ)) ^ 2 = 27 * (K_rig : ℝ) ^ 2 := by ring
    linarith
  have hsum := sum_le_sum (s := range T) (fun z _ => hpt z)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum
  linarith

private lemma two_one_enum (U : ℕ → Prop) [DecidablePred U] (C_e : ℝ) (hCe : 0 ≤ C_e)
    (hdiscr : ∀ n : ℕ, |(((range n).filter U).card : ℝ) - (n : ℝ) / s2| ≤ C_e * Real.sqrt ((n : ℝ) + 1)) :
    ∃ x : ℕ → ℕ, StrictMono x ∧ (∀ k, U (x k)) ∧ (∀ i, U i → ∃ k, x k = i) ∧
      (∀ k, ((range (x k)).filter U).card = k) ∧
      ∀ k, |(x k : ℝ) - s2 * (k : ℝ)| ≤ (s2 * C_e * (2 + 2 * C_e)) * Real.sqrt ((k : ℝ) + 1) := by
  have hU_inf : Set.Infinite {i : ℕ | U i} := by
    rw [Set.infinite_iff_exists_gt]
    intro B
    let n : ℕ := max (B + 2) (⌈(4 * C_e + 4) ^ 2 + 4 * (B : ℝ) + 10⌉₊ + 2)
    have hdis := hdiscr n
    have hcard_gt : B + 1 < ((range n).filter U).card := by
      have hn_ge : (4 * C_e + 4) ^ 2 + 4 * (B : ℝ) + 10 ≤ (n : ℝ) := by
        have h1 : ⌈(4 * C_e + 4) ^ 2 + 4 * (B : ℝ) + 10⌉₊ ≤ n := le_trans (by omega) (le_max_right _ _)
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      have hrt : C_e * Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) / 4 := by
        have hsq : (C_e * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ ((n : ℝ) / 4) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith [sq_nonneg C_e, hn_ge]
        nlinarith [mul_nonneg hCe (Real.sqrt_nonneg ((n : ℝ) + 1)),
          sq_nonneg ((n : ℝ) / 4 - C_e * Real.sqrt ((n : ℝ) + 1))]
      have hlo : (n : ℝ) / s2 - C_e * Real.sqrt ((n : ℝ) + 1) ≤ (((range n).filter U).card : ℝ) := by
        linarith [(abs_le.mp hdis).1]
      have hns : (2 / 3 : ℝ) * (n : ℝ) ≤ (n : ℝ) / s2 := by
        rw [le_div_iff₀ s2_pos]; nlinarith [s2_lt]
      have hB_lt : ((B + 1 : ℕ) : ℝ) < (((range n).filter U).card : ℝ) := by
        push_cast; nlinarith [hn_ge, hrt, hlo, hns, sq_nonneg (4 * C_e + 4)]
      exact_mod_cast hB_lt
    by_contra! hle
    have hsub : (range n).filter U ⊆ range (B + 1) := fun i hi =>
      mem_range.mpr (Nat.lt_succ_of_le (hle i (mem_filter.mp hi).2))
    have hc := card_le_card hsub
    rw [card_range] at hc
    omega
  let x : ℕ → ℕ := Nat.nth U
  have hx_mono : StrictMono x := Nat.nth_strictMono hU_inf
  have hx_U : ∀ k, U (x k) := fun k => Nat.nth_mem_of_infinite hU_inf k
  have hx_surj : ∀ i, U i → ∃ k, x k = i := fun i hi => ⟨Nat.count U i, Nat.nth_count hi⟩
  have hUcnt_x (k : ℕ) : ((range (x k)).filter U).card = k := by
    have hbij : (range k).image x = (range (x k)).filter U := by
      ext i; simp only [mem_image, mem_range, mem_filter]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨hx_mono ha, hx_U a⟩
      · rintro ⟨hi, hUi⟩
        obtain ⟨a, rfl⟩ := hx_surj i hUi
        exact ⟨a, hx_mono.lt_iff_lt.mp hi, rfl⟩
    rw [← hbij, card_image_of_injective _ hx_mono.injective, card_range]
  refine ⟨x, hx_mono, hx_U, hx_surj, hUcnt_x, fun k => ?_⟩
  have h := hdiscr (x k)
  rw [hUcnt_x k] at h
  exact x_approx_from_count C_e hCe k (x k) h

private lemma two_one_holes_bound (U : ℕ → Prop) [DecidablePred U] (j invJ x : ℕ → ℕ) (K_A C_x : ℝ)
    (hKA_nn : 0 ≤ K_A)
    (hinvJ : ∀ k, 1 ≤ k → U (invJ k) ∧ j (invJ k) = k)
    (hx_mono : StrictMono x) (hx_surj : ∀ i, U i → ∃ k, x k = i)
    (hx_approx : ∀ k, |(x k : ℝ) - s2 * (k : ℝ)| ≤ C_x * Real.sqrt ((k : ℝ) + 1))
    (hCA_bd : ∀ t : ℝ, 0 ≤ t → ∀ N : ℕ, max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N →
      (∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) ≤ K_A * (t + 1))
    (N : ℕ) (δ : ℝ) (hN1 : 1 ≤ N) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hN_big : C_x * Real.sqrt ((N : ℝ) + 1) + 2 ≤ (s2 * δ / 4) * (N : ℝ)) :
    let Holes := (Icc 1 ⌊(1 - δ) * (N : ℝ)⌋₊).filter (fun h => ∀ a : Fin N, j (x a.val) ≠ h)
    (Holes.card : ℝ) ≤ (4 * K_A / u0 + 4 * K_A) / δ := by
  intro Holes
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let t_cut : ℝ := ((1 - δ / 2) * (N : ℝ)) / u0
  have ht_pos : 0 < t_cut := by
    have h1 : 0 < 1 - δ / 2 := by linarith
    have := u0_pos; dsimp [t_cut]; positivity
  have hu0_t : u0 * t_cut = (1 - δ / 2) * (N : ℝ) := by
    dsimp [t_cut]; have := u0_pos.ne'; field_simp
  have hv0_t : v0 * t_cut = s2 * (1 - δ / 2) * (N : ℝ) := by
    rw [v0_eq_s2_mul_u0, mul_assoc, hu0_t]; ring
  let N_big : ℕ := max (⌊t_cut⌋₊ + 1) ((Icc 1 (⌊t_cut⌋₊ + 1)).sup invJ + 1)
  have hCA := hCA_bd t_cut ht_pos.le N_big le_rfl
  have hsub_img : Holes.image invJ ⊆ (range N_big).filter U := by
    intro i hi
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hi
    have hh1 : 1 ≤ h := (mem_Icc.mp (mem_filter.mp hh).1).1
    have hh2 : h ≤ ⌊(1 - δ) * (N : ℝ)⌋₊ := (mem_Icc.mp (mem_filter.mp hh).1).2
    have hh_le_t : h ≤ ⌊t_cut⌋₊ + 1 := by
      have h1 : (h : ℝ) ≤ (1 - δ) * (N : ℝ) :=
        le_trans (by exact_mod_cast hh2) (Nat.floor_le (by nlinarith))
      have h2 : (1 - δ) * (N : ℝ) ≤ t_cut := by
        dsimp [t_cut]; rw [le_div_iff₀ u0_pos]; nlinarith [u0_lt_one, u0_pos]
      have h3 : (h : ℝ) < (⌊t_cut⌋₊ + 1 : ℝ) := lt_of_le_of_lt (h1.trans h2) (Nat.lt_floor_add_one t_cut)
      exact_mod_cast h3.le
    have hlt_N : invJ h < N_big := by
      have hsup : invJ h ≤ (Icc 1 (⌊t_cut⌋₊ + 1)).sup invJ :=
        le_sup (f := invJ) (mem_Icc.mpr ⟨hh1, hh_le_t⟩)
      dsimp [N_big]; omega
    exact mem_filter.mpr ⟨mem_range.mpr hlt_N, (hinvJ h hh1).1⟩
  have hterm_ge (h : ℕ) (hh : h ∈ Holes) :
      (δ / 4) * (N : ℝ) ≤ tri (v0 * t_cut - (invJ h : ℝ)) (u0 * t_cut - (j (invJ h) : ℝ)) := by
    have hh1 : 1 ≤ h := (mem_Icc.mp (mem_filter.mp hh).1).1
    have hh2 : h ≤ ⌊(1 - δ) * (N : ℝ)⌋₊ := (mem_Icc.mp (mem_filter.mp hh).1).2
    have hnot_pre : ∀ a : Fin N, j (x a.val) ≠ h := (mem_filter.mp hh).2
    obtain ⟨hU_inv, hj_inv⟩ := hinvJ h hh1
    obtain ⟨k, hk_eq⟩ := hx_surj (invJ h) hU_inv
    have hk_ge : N ≤ k := by
      by_contra! hlt
      exact hnot_pre ⟨k, hlt⟩ (by rw [hk_eq, hj_inv])
    have hinv_ge : x N ≤ invJ h := by rw [← hk_eq]; exact hx_mono.monotone hk_ge
    have hxN_lo : s2 * (N : ℝ) - C_x * Real.sqrt ((N : ℝ) + 1) ≤ (invJ h : ℝ) := by
      have h1 := (abs_le.mp (hx_approx N)).1
      have h2 : (x N : ℝ) ≤ (invJ h : ℝ) := by exact_mod_cast hinv_ge
      linarith
    have ha_bd : (δ / 4) * (N : ℝ) ≤ - (v0 * t_cut - (invJ h : ℝ)) := by
      rw [hv0_t]
      have hs1 : (1 : ℝ) < s2 := by linarith [s2_gt]
      have hrew : s2 * (N : ℝ) - s2 * (1 - δ / 2) * (N : ℝ) = (s2 * δ / 2) * (N : ℝ) := by ring
      have h2 : (δ / 4) * (N : ℝ) ≤ (s2 * δ / 4) * (N : ℝ) := by
        have hpos : 0 < δ * (N : ℝ) := mul_pos hδ_pos hN_pos
        nlinarith [hs1]
      linarith
    have hb_bd : (δ / 4) * (N : ℝ) ≤ u0 * t_cut - (j (invJ h) : ℝ) := by
      rw [hu0_t, hj_inv]
      have hhR : (h : ℝ) ≤ (1 - δ) * (N : ℝ) :=
        le_trans (by exact_mod_cast hh2) (Nat.floor_le (by nlinarith))
      nlinarith
    exact tri_future_ge _ _ ((δ / 4) * (N : ℝ)) ha_bd hb_bd (by positivity)
  have hinv_inj : Set.InjOn invJ (Holes : Set ℕ) := by
    intro h₁ hh₁ h₂ hh₂ heq
    have h1 := (hinvJ h₁ (mem_Icc.mp (mem_filter.mp hh₁).1).1).2
    have h2 := (hinvJ h₂ (mem_Icc.mp (mem_filter.mp hh₂).1).1).2
    rw [← h1, ← h2, heq]
  have hsum_lo : (Holes.card : ℝ) * ((δ / 4) * (N : ℝ)) ≤ K_A * (t_cut + 1) := by
    calc (Holes.card : ℝ) * ((δ / 4) * (N : ℝ))
        = ∑ _h ∈ Holes, (δ / 4) * (N : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ Holes, tri (v0 * t_cut - (invJ h : ℝ)) (u0 * t_cut - (j (invJ h) : ℝ)) :=
          sum_le_sum hterm_ge
      _ = ∑ i ∈ Holes.image invJ, tri (v0 * t_cut - (i : ℝ)) (u0 * t_cut - (j i : ℝ)) :=
          (sum_image (f := fun i : ℕ => tri (v0 * t_cut - (i : ℝ)) (u0 * t_cut - (j i : ℝ))) hinv_inj).symm
      _ ≤ ∑ i ∈ (range N_big).filter U, tri (v0 * t_cut - (i : ℝ)) (u0 * t_cut - (j i : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => tri_nonneg _ _)
      _ ≤ K_A * (t_cut + 1) := hCA
  have ht_ub : t_cut + 1 ≤ (1 / u0 + 1) * (N : ℝ) := by
    dsimp [t_cut]
    have h1 : (1 - δ / 2) * (N : ℝ) / u0 ≤ (1 / u0) * (N : ℝ) := by
      rw [div_le_iff₀ u0_pos]; field_simp [u0_pos.ne']; nlinarith
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hfin : (Holes.card : ℝ) * ((δ / 4) * (N : ℝ)) ≤ K_A * ((1 / u0 + 1) * (N : ℝ)) :=
    hsum_lo.trans (mul_le_mul_of_nonneg_left ht_ub hKA_nn)
  have hdiv : (Holes.card : ℝ) * (δ / 4) ≤ K_A * (1 / u0 + 1) := by
    nlinarith [hN_pos, hfin]
  rw [le_div_iff₀ hδ_pos]
  have hrew : (4 * K_A / u0 + 4 * K_A) = 4 * (K_A * (1 / u0 + 1)) := by ring
  linarith

private lemma record_jump_prefix (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (C : ℕ) (x : ℕ → ℕ) (hx_mono : StrictMono x)
    (hx_U : ∀ k, x k < r (x k) + C)
    (hx_surj : ∀ i, i < r i + C → ∃ k, x k = i) (a_lim : ℕ) :
    let j (i : ℕ) := r i + C - i
    ∀ t : ℕ, (∀ k < t, j (x k) ≤ max a_lim C + 2 * ((range t).filter (fun k => a_lim < j (x k))).card) := by
  intro j t
  suffices h : max (max a_lim C) ((range t).sup (fun k => j (x k))) ≤
      max a_lim C + 2 * ((range t).filter (fun k => a_lim < j (x k))).card by
    intro k hk
    have h1 : j (x k) ≤ (range t).sup (fun k => j (x k)) :=
      le_sup (f := fun k => j (x k)) (mem_range.mpr hk)
    omega
  induction t with
  | zero => simp
  | succ t ih =>
    rw [range_add_one, sup_insert, filter_insert]
    have hstep : j (x t) ≤ max (max a_lim C) ((range t).sup (fun k => j (x k))) + 2 := by
      let Rprev := max (max a_lim C) ((range t).sup (fun k => j (x k)))
      have hC_le : C ≤ Rprev := le_trans (le_max_right a_lim C) (le_max_left _ _)
      let mp := Rprev - C
      have hpre : ∀ i < x t, r i ≤ i + mp := by
        intro i hi
        by_cases hU : i < r i + C
        · obtain ⟨k, rfl⟩ := hx_surj i hU
          have hkt : k < t := by
            by_contra! hle
            have := hx_mono.monotone hle; omega
          have hjk : j (x k) ≤ Rprev :=
            le_trans (le_sup (f := fun k => j (x k)) (mem_range.mpr hkt)) (le_max_right _ _)
          dsimp [j, mp] at hjk ⊢; omega
        · omega
      have hone_ge1 : 1 ≤ a ((x t + (mp + 1)) * (x t + (mp + 1)) + x t) ∨
          1 ≤ a ((x t + (mp + 2)) * (x t + (mp + 2)) + x t) := by
        by_contra! hboth
        have hz1 : a ((x t + (mp + 1)) * (x t + (mp + 1)) + x t) = 0 := by omega
        have hz2 : a ((x t + (mp + 2)) * (x t + (mp + 2)) + x t) = 0 := by omega
        have heq := actual_left_injective (by omega : x t ≤ 2 * (x t + (mp + 1)))
          (by omega : x t ≤ 2 * (x t + (mp + 2))) (hz1.trans hz2.symm)
        omega
      have hr_le : r (x t) ≤ x t + mp + 2 := by
        rcases hone_ge1 with h1 | h2
        · have := candidate_Y r hr (x t) mp 1 h1 (fun i hi => by have := hpre i hi; omega)
          omega
        · have := candidate_Y r hr (x t) mp 2 h2 (fun i hi => by have := hpre i hi; omega)
          omega
      have hhr : j (x t) ≤ Rprev + 2 := by
        dsimp only [j, mp] at hr_le ⊢
        have := hx_U t
        omega
      exact hhr
    by_cases hgt : a_lim < j (x t)
    · rw [if_pos hgt, card_insert_of_notMem (by simp)]
      have hmax : max (max a_lim C) (j (x t) ⊔ (range t).sup (fun k => j (x k))) =
          max (j (x t)) (max (max a_lim C) ((range t).sup (fun k => j (x k)))) := by omega
      omega
    · rw [if_neg hgt]
      have hle : j (x t) ≤ max a_lim C := by omega
      omega

private lemma two_one_j_upper (r : ℕ → ℕ) (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (C : ℕ) (x : ℕ → ℕ) (K_A C_x : ℝ) (hKA_nn : 0 ≤ K_A) (hCx_nn : 0 ≤ C_x)
    (hx_mono : StrictMono x) (hx_U : ∀ k, x k < r (x k) + C)
    (hx_surj : ∀ i, i < r i + C → ∃ k, x k = i)
    (hholes : ∀ (N : ℕ) (δ : ℝ), 1 ≤ N → 0 < δ → δ ≤ 1 / 2 →
      C_x * Real.sqrt ((N : ℝ) + 1) + 2 ≤ (s2 * δ / 4) * (N : ℝ) →
      (((Icc 1 ⌊(1 - δ) * (N : ℝ)⌋₊).filter (fun h => ∀ a : Fin N, r (x a.val) + C - x a.val ≠ h)).card : ℝ) ≤
        (4 * K_A / u0 + 4 * K_A) / δ) :
    ∃ C_2 : ℝ, 0 < C_2 ∧ ∀ a : ℕ, ((r (x a) + C - x a : ℕ) : ℝ) ≤ (a : ℝ) + C_2 * Real.sqrt ((a : ℝ) + 1) := by
  let j (i : ℕ) := r i + C - i
  have hj_pos (k : ℕ) : 1 ≤ j (x k) := by have := hx_U k; dsimp [j]; omega
  have hj_inj (k₁ k₂ : ℕ) (heq : j (x k₁) = j (x k₂)) : k₁ = k₂ :=
    hx_mono.injective (projection_inj_Y r hr (x k₁) (x k₂)
      (Or.inl (by have := hx_U k₁; have := hx_U k₂; dsimp [j] at heq; omega)))
  let C_hole : ℝ := 4 * K_A / u0 + 4 * K_A + 1
  have hChole_pos : 0 < C_hole := by dsimp [C_hole]; have := u0_pos; positivity
  let C_δ : ℝ := max 1 (8 * (C_x + 2) / s2)
  have hCδ_pos : 0 < C_δ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C_2 : ℝ := 2 * (C_δ + C_hole / C_δ) + (C : ℝ) + 4 * (2 * C_δ) ^ 2 + 10
  have hC2_pos : 0 < C_2 := by dsimp [C_2]; positivity
  refine ⟨C_2, hC2_pos, fun a => ?_⟩
  by_cases ha_big : (2 * C_δ) ^ 2 ≤ (a : ℝ) + 1
  · let N := a + 1
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    let δ : ℝ := C_δ / Real.sqrt (N : ℝ)
    have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hδ_pos : 0 < δ := div_pos hCδ_pos hrt_pos
    have hδ_le : δ ≤ 1 / 2 := by
      dsimp [δ]; rw [div_le_iff₀ hrt_pos]
      have h1 : 2 * C_δ ≤ Real.sqrt (N : ℝ) := by
        have := Real.sqrt_le_sqrt (show (2 * C_δ) ^ 2 ≤ (N : ℝ) by dsimp [N]; push_cast; exact ha_big)
        rwa [Real.sqrt_sq (by positivity)] at this
      linarith
    have hN_big : C_x * Real.sqrt ((N : ℝ) + 1) + 2 ≤ (s2 * δ / 4) * (N : ℝ) := by
      have hrt1 : 1 ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN1)
      have hrt_add : Real.sqrt ((N : ℝ) + 1) ≤ 2 * Real.sqrt (N : ℝ) := by
        have hsq : (N : ℝ) + 1 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hN_pos.le]
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
          linarith
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at this
      have h1 : (s2 * δ / 4) * (N : ℝ) = (s2 * C_δ / 4) * Real.sqrt (N : ℝ) := by
        dsimp [δ]; have hsq := Real.sq_sqrt hN_pos.le
        field_simp [hrt_pos.ne']; rw [hsq]
      have hCδ_ge : 8 * (C_x + 2) / s2 ≤ C_δ := le_max_right _ _
      have h2 : 2 * C_x + 4 ≤ s2 * C_δ / 4 := by
        have := (div_le_iff₀ s2_pos).mp hCδ_ge; linarith
      nlinarith [h1, h2, hrt1, hrt_add, hCx_nn]
    have hH_small := hholes N δ hN1 hδ_pos hδ_le hN_big
    have hrec := record_jump_prefix r hr C x hx_mono hx_U hx_surj a N a (by dsimp [N]; omega)
    let S_gt := (range N).filter (fun k => a < j (x k))
    let S_le := (range N).filter (fun k => j (x k) ≤ a)
    let H_all := (Icc 1 a).filter (fun h => ∀ k < N, j (x k) ≠ h)
    have hS_part : S_gt.card + S_le.card = N := by
      have hu : S_gt ∪ S_le = range N := by
        ext k; simp only [S_gt, S_le, mem_union, mem_filter, mem_range]; omega
      have hd : Disjoint S_gt S_le := by
        rw [disjoint_left]; intro k h1 h2; simp only [S_gt, S_le, mem_filter] at h1 h2; omega
      rw [← card_union_of_disjoint hd, hu, card_range]
    have hIcc_part : (S_le.image (fun k => j (x k))).card + H_all.card = a := by
      have hu : S_le.image (fun k => j (x k)) ∪ H_all = Icc 1 a := by
        ext h; simp only [S_le, H_all, mem_union, mem_image, mem_filter, mem_range, mem_Icc]
        constructor
        · rintro (⟨k, ⟨_, hle⟩, rfl⟩ | ⟨hh, _⟩)
          · exact ⟨hj_pos k, hle⟩
          · exact hh
        · intro ⟨h1, h2⟩
          by_cases hex : ∃ k < N, j (x k) = h
          · obtain ⟨k, hk, heq⟩ := hex
            exact Or.inl ⟨k, ⟨hk, by omega⟩, heq⟩
          · push Not at hex; exact Or.inr ⟨⟨h1, h2⟩, hex⟩
      have hd : Disjoint (S_le.image (fun k => j (x k))) H_all := by
        rw [disjoint_left]; intro h h1 h2
        simp only [S_le, H_all, mem_image, mem_filter, mem_range] at h1 h2
        obtain ⟨k, ⟨hk, _⟩, rfl⟩ := h1
        exact h2.2 k hk rfl
      rw [← card_union_of_disjoint hd, hu, Nat.card_Icc]; omega
    have hSle_img : (S_le.image (fun k => j (x k))).card = S_le.card :=
      card_image_of_injOn (fun k₁ _ k₂ _ heq => hj_inj k₁ k₂ heq)
    have hSgt_eq : S_gt.card = H_all.card + 1 := by omega
    let Holes := (Icc 1 ⌊(1 - δ) * (N : ℝ)⌋₊).filter (fun h => ∀ k : Fin N, j (x k.val) ≠ h)
    have hHall_le : H_all.card ≤ Holes.card + (a - ⌊(1 - δ) * (N : ℝ)⌋₊) := by
      have hsub : H_all ⊆ Holes ∪ Ioc ⌊(1 - δ) * (N : ℝ)⌋₊ a := by
        intro h hh
        have hh1 := (mem_Icc.mp (mem_filter.mp hh).1).1
        have hh2 := (mem_Icc.mp (mem_filter.mp hh).1).2
        have hnot := (mem_filter.mp hh).2
        by_cases hle : h ≤ ⌊(1 - δ) * (N : ℝ)⌋₊
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hh1, hle⟩, fun k => hnot k.val k.isLt⟩)
        · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega, hh2⟩)
      calc H_all.card ≤ (Holes ∪ Ioc ⌊(1 - δ) * (N : ℝ)⌋₊ a).card := card_le_card hsub
        _ ≤ Holes.card + (Ioc ⌊(1 - δ) * (N : ℝ)⌋₊ a).card := card_union_le _ _
        _ = Holes.card + (a - ⌊(1 - δ) * (N : ℝ)⌋₊) := by rw [Nat.card_Ioc]
    have hgap_R : ((a - ⌊(1 - δ) * (N : ℝ)⌋₊ : ℕ) : ℝ) ≤ δ * (N : ℝ) + 1 := by
      by_cases h : ⌊(1 - δ) * (N : ℝ)⌋₊ ≤ a
      · rw [Nat.cast_sub h]
        have hfl := Nat.lt_floor_add_one ((1 - δ) * (N : ℝ))
        have haN : (a : ℝ) = (N : ℝ) - 1 := by dsimp [N]; push_cast; ring
        linarith
      · have : a - ⌊(1 - δ) * (N : ℝ)⌋₊ = 0 := by omega
        rw [this, Nat.cast_zero]; positivity
    have hHoles_R : (Holes.card : ℝ) ≤ (C_hole / C_δ) * Real.sqrt (N : ℝ) := by
      calc (Holes.card : ℝ) ≤ (4 * K_A / u0 + 4 * K_A) / δ := hH_small
        _ ≤ C_hole / δ := div_le_div_of_nonneg_right (by dsimp [C_hole]; linarith) hδ_pos.le
        _ = (C_hole / C_δ) * Real.sqrt (N : ℝ) := by dsimp [δ]; field_simp [hCδ_pos.ne', hrt_pos.ne']
    have hδN : δ * (N : ℝ) = C_δ * Real.sqrt (N : ℝ) := by
      dsimp [δ]; have := Real.mul_self_sqrt hN_pos.le; field_simp [hrt_pos.ne']; nlinarith
    have hrecR : (j (x a) : ℝ) ≤ (max a C : ℝ) + 2 * ((H_all.card : ℝ) + 1) := by
      have h1 : j (x a) ≤ max a C + 2 * (H_all.card + 1) := by rw [← hSgt_eq]; exact hrec
      exact_mod_cast h1
    have hmaxR : (max a C : ℝ) ≤ (a : ℝ) + (C : ℝ) := by
      have : max a C ≤ a + C := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      exact_mod_cast this
    have hHallR : (H_all.card : ℝ) ≤ (Holes.card : ℝ) + ((a - ⌊(1 - δ) * (N : ℝ)⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast hHall_le
    have hrt1 : 1 ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN1)
    have hN_eq : Real.sqrt (N : ℝ) = Real.sqrt ((a : ℝ) + 1) := by dsimp [N]; push_cast; rfl
    rw [← hN_eq]
    dsimp [C_2]
    nlinarith [hrecR, hmaxR, hHallR, hHoles_R, hgap_R, hδN, hrt1, hCδ_pos, hChole_pos]
  · have hrec := record_jump_prefix r hr C x hx_mono hx_U hx_surj a (a + 1) a (by omega)
    have hcard : ((range (a + 1)).filter (fun k => a < j (x k))).card ≤ a + 1 := by
      calc _ ≤ (range (a + 1)).card := card_le_card (filter_subset _ _)
        _ = a + 1 := card_range _
    have h1 : j (x a) ≤ a + C + 2 * (a + 1) := by
      have : max a C ≤ a + C := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      change r (x a) + C - x a ≤ max a C + 2 * ((range (a + 1)).filter (fun k => a < r (x k) + C - x k)).card at hrec
      change r (x a) + C - x a ≤ a + C + 2 * (a + 1)
      change ((range (a + 1)).filter (fun k => a < r (x k) + C - x k)).card ≤ a + 1 at hcard
      omega
    have h1R : (j (x a) : ℝ) ≤ (a : ℝ) + (C : ℝ) + 2 * ((a : ℝ) + 1) := by exact_mod_cast h1
    have hrt1 : 1 ≤ Real.sqrt ((a : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((a : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) a])
    have ha_small : (a : ℝ) + 1 < (2 * C_δ) ^ 2 := not_le.mp ha_big
    dsimp [C_2]
    nlinarith [h1R, hrt1, ha_small, hCδ_pos, hChole_pos, div_nonneg hChole_pos.le hCδ_pos.le]

private lemma two_one_W_key_bound (r : ℕ → ℕ) (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (C : ℕ) (invJ x : ℕ → ℕ) (hx_mono : StrictMono x)
    (hx_U : ∀ k, x k < r (x k) + C)
    (hx_surj : ∀ i, i < r i + C → ∃ k, x k = i)
    (hinvJ : ∀ k, 1 ≤ k → invJ k < r (invJ k) + C ∧ r (invJ k) + C - invJ k = k)
    (N : ℕ) :
    let jx : Fin N → ℕ := fun a => r (x a.val) + C - x a.val
    let R_N : Equiv.Perm (Fin N) := (Tuple.sort jx).symm
    let InvN : ℕ := ∑ a : Fin N, ∑ b : Fin N, if a < b ∧ R_N b < R_N a then 1 else 0
    let X_pos : ℕ := (Icc 1 C).sup invJ
    let K_pos : ℝ := (C : ℝ) * (X_pos : ℝ) * ((X_pos : ℝ) + 1)
    W_discr (s2 + 1) (fun a : Fin N => (x a.val : ℝ) + ((R_N a).val : ℝ) + 1 / 2) + 2 * (InvN : ℝ) ≤
      W_discr s2 (fun a : Fin N => (x a.val : ℝ)) + 432 * (N : ℝ) + 2 * K_pos := by
  intro jx R_N InvN X_pos K_pos
  have hj_inj (i₁ i₂ : ℕ) (h1 : i₁ < r i₁ + C) (h2 : i₂ < r i₂ + C)
      (heq : r i₁ + C - i₁ = r i₂ + C - i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by omega))
  have hjx_inj : Function.Injective jx := fun a b heq =>
    Fin.ext (hx_mono.injective (hj_inj _ _ (hx_U a.val) (hx_U b.val) heq))
  have hsort_mono : StrictMono (jx ∘ Tuple.sort jx) :=
    (Tuple.monotone_sort jx).strictMono_of_injective (hjx_inj.comp (Tuple.sort jx).injective)
  have hR_lt_iff (a b : Fin N) : R_N a < R_N b ↔ jx a < jx b := by
    constructor
    · intro hlt; simpa [R_N] using hsort_mono hlt
    · intro hlt; by_contra! hle
      have := hsort_mono.monotone hle
      simp only [Function.comp_apply, R_N, Equiv.apply_symm_apply] at this; omega
  have hR_gap (a b : Fin N) (h : R_N b < R_N a) :
      (R_N a).val - (R_N b).val ≤ jx a - jx b := by
    have h1 : (R_N b).val ≤ (R_N a).val := h.le
    have h2 := stream_gap_Q (u := fun k => if hk : k < N then (jx ∘ Tuple.sort jx) ⟨k, hk⟩ else k + (univ.sup jx) + 1)
      (by
        intro u v huv
        by_cases hu : u < N <;> by_cases hv : v < N
        · dsimp only; rw [dif_pos hu, dif_pos hv]; exact hsort_mono (show (⟨u, hu⟩ : Fin N) < ⟨v, hv⟩ from huv)
        · dsimp only; rw [dif_pos hu, dif_neg hv]
          have hle : (jx ∘ Tuple.sort jx) ⟨u, hu⟩ ≤ univ.sup jx :=
            le_sup (f := jx) (mem_univ (Tuple.sort jx ⟨u, hu⟩))
          omega
        · omega
        · dsimp only; rw [dif_neg hu, dif_neg hv]; omega) h1
    rw [dif_pos (R_N b).isLt, dif_pos (R_N a).isLt] at h2
    simp only [Function.comp_apply, Fin.eta, R_N, Equiv.apply_symm_apply] at h2
    dsimp only [R_N] at h1 ⊢; omega
  let x_fin : Fin N → ℝ := fun a => (x a.val : ℝ)
  let ρ : Fin N → ℝ := fun a => ((R_N a).val : ℝ) + 1 / 2
  have hW_id := W_centered_identity x_fin (fun a b hab => Nat.cast_lt.mpr (hx_mono hab)) R_N
  have hW2_nn : 0 ≤ W_discr (s2 + 2) (fun a => x_fin a + 2 * ρ a) :=
    W_discr_nonneg (s2 + 2) (by linarith [s2_pos]) _
  have hM_inv_bound :
      (∑ a : Fin N, ∑ b : Fin N,
        if a < b ∧ R_N b < R_N a then M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) +
      (InvN : ℝ) ≤ 216 * (N : ℝ) + K_pos := by
    have hswap : (∑ a : Fin N, ∑ b : Fin N,
        if a < b ∧ R_N b < R_N a then M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) +
        (InvN : ℝ) =
        ∑ b : Fin N, ((∑ a : Fin N,
          if a < b ∧ R_N b < R_N a then M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) +
          ((univ.filter (fun a : Fin N => a < b ∧ R_N b < R_N a)).card : ℝ)) := by
      have hInv_eq : (InvN : ℝ) =
          ∑ b : Fin N, ((univ.filter (fun a : Fin N => a < b ∧ R_N b < R_N a)).card : ℝ) := by
        dsimp [InvN]; push_cast; rw [sum_comm]
        apply sum_congr rfl; intro b _
        rw [card_eq_sum_ones, sum_filter]; push_cast; rfl
      rw [hInv_eq, sum_comm, ← sum_add_distrib]
    rw [hswap]
    have hnonpos_b (b : Fin N) (hC : C ≤ jx b) :
        (∑ a : Fin N, if a < b ∧ R_N b < R_N a then
            M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) +
        ((univ.filter (fun a : Fin N => a < b ∧ R_N b < R_N a)).card : ℝ) ≤ 216 := by
      let m := jx b - C
      have hib : r (x b.val) = x b.val + m := by
        have := hx_U b.val; dsimp [m, jx] at hC ⊢; omega
      have hnb := nonpos_M_bound r hr m (x b.val) hib
      let A_b := univ.filter (fun a : Fin N => a < b ∧ R_N b < R_N a)
      let S_b := (range (x b.val)).filter (fun i => i + m < r i)
      have hbij : A_b.image (fun a : Fin N => x a.val) = S_b := by
        ext i; simp only [A_b, S_b, mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨a, ⟨hab, hRab⟩, rfl⟩
          have hjgt : jx b < jx a := (hR_lt_iff b a).mp hRab
          refine ⟨hx_mono hab, ?_⟩
          have := hx_U a.val; dsimp [m, jx] at hjgt ⊢; omega
        · rintro ⟨hi_lt, hi_m⟩
          obtain ⟨k, rfl⟩ := hx_surj i (by omega)
          have hkb : k < b.val := hx_mono.lt_iff_lt.mp hi_lt
          have hkN : k < N := lt_trans hkb b.isLt
          refine ⟨⟨k, hkN⟩, ⟨hkb, (hR_lt_iff b ⟨k, hkN⟩).mpr ?_⟩, rfl⟩
          dsimp [jx, m] at hi_m ⊢; omega
      have hcard_eq : A_b.card = S_b.card := by
        rw [← hbij, card_image_of_injective _ (fun a₁ a₂ h => Fin.ext (hx_mono.injective h))]
      have hsum_le : (∑ a : Fin N, if a < b ∧ R_N b < R_N a then
            M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) ≤
          ∑ i ∈ S_b, M_val ((x b.val - i : ℕ) : ℝ) ((r i - (i + m) : ℕ) : ℝ) := by
        rw [← sum_filter, ← hbij, sum_image (fun a₁ _ a₂ _ h => Fin.ext (hx_mono.injective h))]
        apply sum_le_sum
        intro a ha
        have hab : a < b := (mem_filter.mp ha).2.1
        have hRab : R_N b < R_N a := (mem_filter.mp ha).2.2
        have ht_eq : x_fin b - x_fin a = ((x b.val - x a.val : ℕ) : ℝ) := by
          dsimp [x_fin]; exact (Nat.cast_sub (hx_mono hab).le).symm
        have hd_le : ((R_N a).val : ℝ) - ((R_N b).val : ℝ) ≤ ((r (x a.val) - (x a.val + m) : ℕ) : ℝ) := by
          have hg := hR_gap a b hRab
          have hjgt : jx b < jx a := (hR_lt_iff b a).mp hRab
          have h1 : (R_N a).val - (R_N b).val ≤ r (x a.val) - (x a.val + m) := by
            dsimp [m, jx] at hg hjgt ⊢; have := hx_U a.val; omega
          have h2 : ((R_N a).val : ℝ) - ((R_N b).val : ℝ) = (((R_N a).val - (R_N b).val : ℕ) : ℝ) :=
            (Nat.cast_sub hRab.le).symm
          rw [h2]; exact_mod_cast h1
        rw [ht_eq]
        exact M_ker_mono_d _ _ _ hd_le
      rw [hcard_eq]; linarith [hsum_le, hnb]
    have hpos_b (b : Fin N) (hC : jx b < C) :
        (∑ a : Fin N, if a < b ∧ R_N b < R_N a then
            M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) +
        ((univ.filter (fun a : Fin N => a < b ∧ R_N b < R_N a)).card : ℝ) ≤
        (X_pos : ℝ) * ((X_pos : ℝ) + 1) := by
      have hxb_le : x b.val ≤ X_pos := by
        have h1 : 1 ≤ jx b := by have := hx_U b.val; dsimp [jx]; omega
        have heq : x b.val = invJ (jx b) :=
          hj_inj _ _ (hx_U b.val) (hinvJ (jx b) h1).1 (hinvJ (jx b) h1).2.symm
        rw [heq]
        exact le_sup (f := invJ) (mem_Icc.mpr ⟨h1, hC.le⟩)
      let A_b := univ.filter (fun a : Fin N => a < b ∧ R_N b < R_N a)
      have hAb_card : A_b.card ≤ X_pos := by
        have hsub : A_b.image (fun a : Fin N => x a.val) ⊆ range (x b.val) := by
          intro i hi; obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
          exact mem_range.mpr (hx_mono (mem_filter.mp ha).2.1)
        calc A_b.card = (A_b.image (fun a : Fin N => x a.val)).card :=
              (card_image_of_injective _ (fun a₁ a₂ h => Fin.ext (hx_mono.injective h))).symm
          _ ≤ (range (x b.val)).card := card_le_card hsub
          _ = x b.val := card_range _
          _ ≤ X_pos := hxb_le
      have hsum_le : (∑ a : Fin N, if a < b ∧ R_N b < R_N a then
            M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) ≤
          (A_b.card : ℝ) * (X_pos : ℝ) := by
        rw [← sum_filter]
        calc ∑ a ∈ A_b, M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ))
            ≤ ∑ _a ∈ A_b, (X_pos : ℝ) := by
              apply sum_le_sum; intro a _
              unfold M_ker
              have h1 : 0 ≤ max 0 (x_fin b - x_fin a - (((R_N a).val : ℝ) - ((R_N b).val : ℝ))) := le_max_left _ _
              have h2 : 0 ≤ max 0 (x_fin b - x_fin a - 2 * (((R_N a).val : ℝ) - ((R_N b).val : ℝ))) := le_max_left _ _
              have h3 : x_fin b ≤ (X_pos : ℝ) := by dsimp [x_fin]; exact_mod_cast hxb_le
              have h4 : (0 : ℝ) ≤ x_fin a := Nat.cast_nonneg _
              linarith
          _ = (A_b.card : ℝ) * (X_pos : ℝ) := by rw [sum_const, nsmul_eq_mul]
      have hAbR : (A_b.card : ℝ) ≤ (X_pos : ℝ) := by exact_mod_cast hAb_card
      nlinarith [hsum_le, hAbR, Nat.cast_nonneg (α := ℝ) X_pos]
    have hpos_card : (univ.filter (fun b : Fin N => jx b < C)).card ≤ C := by
      have hsub : (univ.filter (fun b : Fin N => jx b < C)).image jx ⊆ range C := by
        intro d hd; obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
        exact mem_range.mpr (mem_filter.mp hb).2
      calc (univ.filter (fun b : Fin N => jx b < C)).card
          = ((univ.filter (fun b : Fin N => jx b < C)).image jx).card :=
              (card_image_of_injective _ hjx_inj).symm
        _ ≤ (range C).card := card_le_card hsub
        _ = C := card_range C
    have hsplit_b : ∑ b : Fin N, ((∑ a : Fin N, if a < b ∧ R_N b < R_N a then
          M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0) +
          ((univ.filter (fun a : Fin N => a < b ∧ R_N b < R_N a)).card : ℝ)) ≤
        ∑ b : Fin N, ((216 : ℝ) + if jx b < C then (X_pos : ℝ) * ((X_pos : ℝ) + 1) else 0) := by
      apply sum_le_sum; intro b _
      by_cases hC : jx b < C
      · rw [if_pos hC]; linarith [hpos_b b hC]
      · rw [if_neg hC, add_zero]; exact hnonpos_b b (by omega)
    calc _ ≤ ∑ b : Fin N, ((216 : ℝ) + if jx b < C then (X_pos : ℝ) * ((X_pos : ℝ) + 1) else 0) := hsplit_b
      _ = 216 * (N : ℝ) + ((univ.filter (fun b : Fin N => jx b < C)).card : ℝ) * ((X_pos : ℝ) * ((X_pos : ℝ) + 1)) := by
          rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]; ring
      _ ≤ 216 * (N : ℝ) + K_pos := by
          have h1 : ((univ.filter (fun b : Fin N => jx b < C)).card : ℝ) ≤ (C : ℝ) := by exact_mod_cast hpos_card
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (X_pos : ℝ) * ((X_pos : ℝ) + 1))
          dsimp [K_pos]; linarith
  have hrew : (fun a : Fin N => (x a.val : ℝ) + ((R_N a).val : ℝ) + 1 / 2) = (fun a => x_fin a + ρ a) := by
    funext a; dsimp [x_fin, ρ]; ring
  rw [hrew]
  change W_discr (s2 + 1) (fun a => x_fin a + ρ a) + 2 * (InvN : ℝ) ≤
    W_discr s2 x_fin + 432 * (N : ℝ) + 2 * K_pos
  have hW_id' : W_discr (s2 + 1) (fun a => x_fin a + ρ a) + W_discr (s2 + 2) (fun a => x_fin a + 2 * ρ a) -
      W_discr s2 x_fin = 2 * ∑ a : Fin N, ∑ b : Fin N,
        if a < b ∧ R_N b < R_N a then M_ker (x_fin b - x_fin a) (((R_N a).val : ℝ) - ((R_N b).val : ℝ)) else 0 :=
    hW_id
  linarith

private lemma two_one_W0_ub (U : ℕ → Prop) [DecidablePred U] (x : ℕ → ℕ)
    (hx_mono : StrictMono x) (hx_U : ∀ k, U (x k)) (hx_surj : ∀ i, U i → ∃ k, x k = i)
    (N : ℕ) (hN1000 : 1000 ≤ N)
    (hx_ub : (x (N - 1) : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ)) :
    let M' : ℕ := max (x (N - 1)) ⌈s2 * (N : ℝ)⌉₊
    (M' : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) ∧
    W_discr s2 (fun a : Fin N => (x a.val : ℝ)) ≤
      (11 / 10 : ℝ) * (∑ z ∈ range (M' + 1), ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) ^ 2) + 20 * (N : ℝ) := by
  intro M'
  have hN1000R : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
  have hM'_ub : (M' : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) := by
    have h2 : (⌈s2 * (N : ℝ)⌉₊ : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) := by
      have hlt : s2 * (N : ℝ) + 1 ≤ (3 / 2 : ℝ) * (N : ℝ) := by nlinarith [s2_lt_142, hN1000R]
      linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ s2 * (N : ℝ) by have := s2_pos; positivity)]
    dsimp [M']; rw [Nat.cast_max]; exact max_le hx_ub h2
  refine ⟨hM'_ub, ?_⟩
  have hle_M' (a : Fin N) : x a.val ≤ M' :=
    le_trans (hx_mono.monotone (by omega)) (le_max_left _ _)
  have hMpN : s2 * (N : ℝ) ≤ (M' : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (le_max_right (x (N - 1)) ⌈s2 * (N : ℝ)⌉₊))
  have hW_disc := W_le_discrete_sum s2 (by linarith [s2_gt]) (fun a : Fin N => x a.val)
    (fun a b hab => hx_mono.monotone hab) hle_M' hMpN
  let cnt_x (z : ℕ) : ℕ := (univ.filter (fun a : Fin N => x a.val < z)).card
  have hpt_x (z : ℕ) (hz : z ∈ range (M' + 1)) :
      ((cnt_x z : ℝ) - ((z : ℝ) - 1 / 2) / s2) ^ 2 ≤
        ((((range z).filter U).card : ℝ) - ((z : ℝ) - 1 / 2) / s2) ^ 2 +
        if z = ⌈s2 * (N : ℝ)⌉₊ then (4 : ℝ) else 0 := by
    by_cases hzx : z ≤ x (N - 1)
    · have heq : cnt_x z = ((range z).filter U).card := by
        have hbij : (univ.filter (fun a : Fin N => x a.val < z)).image (fun a : Fin N => x a.val) =
            (range z).filter U := by
          ext i; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ⟨ha, hx_U a.val⟩
          · rintro ⟨hi, hUi⟩
            obtain ⟨k, rfl⟩ := hx_surj i hUi
            have hk_lt : k < N := by
              have h1 : x k < x (N - 1) := lt_of_lt_of_le hi hzx
              have h2 : k < N - 1 := hx_mono.lt_iff_lt.mp h1
              omega
            exact ⟨⟨k, hk_lt⟩, hi, rfl⟩
        dsimp [cnt_x]
        rw [← hbij, card_image_of_injective _ (fun a₁ a₂ h => Fin.ext (hx_mono.injective h))]
      rw [heq]; split_ifs <;> linarith
    · have hcnt_N : cnt_x z = N := by
        have hset : univ.filter (fun a : Fin N => x a.val < z) = univ := by
          ext a; simp only [mem_filter, mem_univ, true_and, iff_true]
          have : x a.val ≤ x (N - 1) := hx_mono.monotone (by omega)
          omega
        dsimp [cnt_x]; rw [hset, card_fin]
      have hU_ge_N : N ≤ ((range z).filter U).card := by
        have hsub : (range N).image x ⊆ (range z).filter U := by
          intro i hi; obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
          have hkN : k < N := mem_range.mp hk
          have : x k ≤ x (N - 1) := hx_mono.monotone (by omega)
          exact mem_filter.mpr ⟨mem_range.mpr (by omega), hx_U k⟩
        calc N = ((range N).image x).card := by rw [card_image_of_injective _ hx_mono.injective, card_range]
          _ ≤ ((range z).filter U).card := card_le_card hsub
      have hz_le_M' : z ≤ M' := Nat.lt_succ_iff.mp (mem_range.mp hz)
      have hz_le_ceil : z ≤ ⌈s2 * (N : ℝ)⌉₊ := by dsimp [M'] at hz_le_M'; omega
      by_cases htop : z = ⌈s2 * (N : ℝ)⌉₊
      · rw [if_pos htop, hcnt_N]
        have hdiff_le : |(N : ℝ) - ((z : ℝ) - 1 / 2) / s2| ≤ 2 := by
          rw [htop]
          have h1 : s2 * (N : ℝ) ≤ (⌈s2 * (N : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : (⌈s2 * (N : ℝ)⌉₊ : ℝ) < s2 * (N : ℝ) + 1 :=
            Nat.ceil_lt_add_one (by have := s2_pos; positivity)
          have hrew : (N : ℝ) - ((⌈s2 * (N : ℝ)⌉₊ : ℝ) - 1 / 2) / s2 =
              (s2 * (N : ℝ) - (⌈s2 * (N : ℝ)⌉₊ : ℝ) + 1 / 2) / s2 := by field_simp [s2_pos.ne']; ring
          rw [hrew, abs_div, abs_of_pos s2_pos, div_le_iff₀ s2_pos, abs_le]
          constructor <;> nlinarith [s2_gt]
        have hsq4 : ((N : ℝ) - ((z : ℝ) - 1 / 2) / s2) ^ 2 ≤ 4 := by nlinarith [abs_le.mp hdiff_le]
        linarith [sq_nonneg ((((range z).filter U).card : ℝ) - ((z : ℝ) - 1 / 2) / s2)]
      · rw [if_neg htop, add_zero, hcnt_N]
        have hz_le_sN : (z : ℝ) ≤ s2 * (N : ℝ) := by
          by_contra! hgt
          have h1 : ⌈s2 * (N : ℝ)⌉₊ ≤ z := Nat.ceil_le.mpr hgt.le
          omega
        have h0 : 0 ≤ (N : ℝ) - ((z : ℝ) - 1 / 2) / s2 := by
          have : ((z : ℝ) - 1 / 2) / s2 ≤ (N : ℝ) := by rw [div_le_iff₀ s2_pos]; linarith
          linarith
        have hle' : (N : ℝ) - ((z : ℝ) - 1 / 2) / s2 ≤ (((range z).filter U).card : ℝ) - ((z : ℝ) - 1 / 2) / s2 := by
          have : (N : ℝ) ≤ (((range z).filter U).card : ℝ) := by exact_mod_cast hU_ge_N
          linarith
        nlinarith
  have hsum_x1 : ∑ z ∈ range (M' + 1), ((cnt_x z : ℝ) - ((z : ℝ) - 1 / 2) / s2) ^ 2 ≤
      (∑ z ∈ range (M' + 1), ((((range z).filter U).card : ℝ) - ((z : ℝ) - 1 / 2) / s2) ^ 2) + 4 := by
    have h1 := sum_le_sum hpt_x
    rw [sum_add_distrib] at h1
    have h2 : ∑ z ∈ range (M' + 1), (if z = ⌈s2 * (N : ℝ)⌉₊ then (4 : ℝ) else 0) ≤ 4 := by
      rw [sum_ite_eq']; split_ifs <;> norm_num
    linarith
  have hshift_x : ∑ z ∈ range (M' + 1), ((((range z).filter U).card : ℝ) - ((z : ℝ) - 1 / 2) / s2) ^ 2 ≤
      (11 / 10 : ℝ) * (∑ z ∈ range (M' + 1), ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) ^ 2) +
      11 * ((M' : ℝ) + 1) := by
    have hpt (z : ℕ) : ((((range z).filter U).card : ℝ) - ((z : ℝ) - 1 / 2) / s2) ^ 2 ≤
        (11 / 10 : ℝ) * ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) ^ 2 + 11 := by
      have heq : (((range z).filter U).card : ℝ) - ((z : ℝ) - 1 / 2) / s2 =
          ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) + 1 / (2 * s2) := by field_simp [s2_pos.ne']; ring
      rw [heq]
      have hsq := sq_shift_upper ((((range z).filter U).card : ℝ) - (z : ℝ) / s2) (1 / (2 * s2))
      have hc1 : (1 / (2 * s2)) ^ 2 ≤ 1 := by
        have := s2_pos
        rw [div_pow, one_pow, div_le_one (by positivity)]; nlinarith [s2_gt]
      linarith
    have h1 := sum_le_sum (s := range (M' + 1)) (fun z _ => hpt z)
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h1
    push_cast at h1; linarith
  have hM_term : (M' : ℝ) / (12 * s2 ^ 2) ≤ (N : ℝ) / 10 := by rw [s2_sq]; linarith [hM'_ub]
  linarith [hW_disc, hsum_x1, hshift_x, hM_term, hM'_ub, hN1000R]

private lemma two_one_W1_cnt_diff (r : ℕ → ℕ) (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (C : ℕ) (invJ x : ℕ → ℕ) (C_x C_2 : ℝ) (hCx_nn : 0 ≤ C_x) (hC2_pos : 0 < C_2)
    (hx_mono : StrictMono x) (hx_U : ∀ k, x k < r (x k) + C)
    (hx_surj : ∀ i, i < r i + C → ∃ k, x k = i)
    (hinvJ : ∀ k, 1 ≤ k → invJ k < r (invJ k) + C ∧ r (invJ k) + C - invJ k = k)
    (hx_approx : ∀ k, |(x k : ℝ) - s2 * (k : ℝ)| ≤ C_x * Real.sqrt ((k : ℝ) + 1))
    (hj_ub : ∀ a : ℕ, ((r (x a) + C - x a : ℕ) : ℝ) ≤ (a : ℝ) + C_2 * Real.sqrt ((a : ℝ) + 1))
    (N M' H_10 : ℕ)
    (hM'_ub : (M' : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ))
    (hN_10 : C_x * Real.sqrt ((N : ℝ) + 1) + 2 ≤ (s2 * (1 / 10 : ℝ) / 4) * (N : ℝ))
    (hcomb_rt : (s2 * C_2 + C_x) * Real.sqrt ((N : ℝ) + 1) ≤ (1 / 10 : ℝ) * (N : ℝ))
    (hH10_sm : (H_10 : ℝ) + 5 ≤ (1 / 10 : ℝ) * (N : ℝ))
    (hHoles10 : ((Icc 1 ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊).filter
      (fun h => ∀ a : Fin N, r (x a.val) + C - x a.val ≠ h)).card ≤ H_10) :
    let jx : Fin N → ℕ := fun a => r (x a.val) + C - x a.val
    let R_N : Equiv.Perm (Fin N) := (Tuple.sort jx).symm
    let M (t : ℕ) : Prop := ∃ i, i < r i + C ∧ r i + C = t
    ∀ z ∈ range (M' + 1),
      |(((univ.filter (fun a : Fin N => x a.val + (R_N a).val < z)).card : ℝ) -
        (((range z).filter M).card : ℝ))| ≤ (H_10 : ℝ) + 1 := by
  intro jx R_N M
  have hj_inj (i₁ i₂ : ℕ) (h1 : i₁ < r i₁ + C) (h2 : i₂ < r i₂ + C)
      (heq : r i₁ + C - i₁ = r i₂ + C - i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by omega))
  have hjx_inj : Function.Injective jx := fun a b heq =>
    Fin.ext (hx_mono.injective (hj_inj _ _ (hx_U a.val) (hx_U b.val) heq))
  have hsort_mono : StrictMono (jx ∘ Tuple.sort jx) :=
    (Tuple.monotone_sort jx).strictMono_of_injective (hjx_inj.comp (Tuple.sort jx).injective)
  have hR_lt_iff (a b : Fin N) : R_N a < R_N b ↔ jx a < jx b := by
    constructor
    · intro hlt; simpa [R_N] using hsort_mono hlt
    · intro hlt; by_contra! hle
      have := hsort_mono.monotone hle
      simp only [Function.comp_apply, R_N, Equiv.apply_symm_apply] at this; omega
  let y1 : Fin N → ℕ := fun a => x a.val + (R_N a).val
  let cnt_y1 (z : ℕ) : ℕ := (univ.filter (fun a : Fin N => y1 a < z)).card
  let Holes10 := (Icc 1 ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊).filter (fun h => ∀ a : Fin N, jx a ≠ h)
  have hR_card (a : Fin N) : (R_N a).val = (univ.filter (fun b : Fin N => jx b < jx a)).card := by
    have hbij : (univ.filter (fun b : Fin N => jx b < jx a)).image (fun b => (R_N b).val) = range (R_N a).val := by
      ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact (hR_lt_iff b a).mpr hb
      · intro hk; refine ⟨R_N.symm ⟨k, lt_trans hk (R_N a).isLt⟩, ?_, ?_⟩
        · exact (hR_lt_iff _ _).mp (by simp [Fin.lt_def, hk])
        · simp
    rw [← card_range (R_N a).val, ← hbij, card_image_of_injective _ (fun b₁ b₂ h => R_N.injective (Fin.ext h))]
  have hR_le_jx (a : Fin N) : (R_N a).val ≤ jx a := by
    have hsub : (univ.filter (fun b : Fin N => jx b < jx a)).image jx ⊆ range (jx a) := by
      intro d hd; obtain ⟨b, hb, rfl⟩ := mem_image.mp hd; exact mem_range.mpr (mem_filter.mp hb).2
    calc (R_N a).val = ((univ.filter (fun b : Fin N => jx b < jx a)).image jx).card := by
          rw [hR_card a, card_image_of_injective _ hjx_inj]
      _ ≤ (range (jx a)).card := card_le_card hsub
      _ = jx a := card_range _
  have hjx_le_R (a : Fin N) (hR_sm : (R_N a).val + H_10 + 1 ≤ ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊) :
      jx a ≤ (R_N a).val + 1 + H_10 := by
    let L := min (jx a - 1) ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊
    have hsub : Icc 1 L ⊆ (univ.filter (fun b : Fin N => jx b < jx a)).image jx ∪ Holes10 := by
      intro h hh
      have h1 := (mem_Icc.mp hh).1; have h2 := (mem_Icc.mp hh).2
      by_cases hex : ∃ b : Fin N, jx b = h
      · obtain ⟨b, hbeq⟩ := hex
        refine mem_union_left _ (mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, ?_⟩, hbeq⟩)
        have hjb : jx b ≤ jx a - 1 := by rw [hbeq]; exact le_trans h2 (min_le_left _ _)
        have hUa := hx_U a.val; dsimp [jx] at hjb hUa ⊢; omega
      · push Not at hex
        exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, le_trans h2 (min_le_right _ _)⟩, hex⟩)
    have hL_le : L ≤ (R_N a).val + H_10 := by
      calc L = (Icc 1 L).card := by rw [Nat.card_Icc]; omega
        _ ≤ ((univ.filter (fun b : Fin N => jx b < jx a)).image jx ∪ Holes10).card := card_le_card hsub
        _ ≤ ((univ.filter (fun b : Fin N => jx b < jx a)).image jx).card + Holes10.card := card_union_le _ _
        _ ≤ (R_N a).val + H_10 := by
            have hH10' : Holes10.card ≤ H_10 := hHoles10
            rw [card_image_of_injective _ hjx_inj, ← hR_card a]; omega
    dsimp [L, jx] at hL_le ⊢; have := hx_U a.val; omega
  have hy1_small_R (a : Fin N) (ha : y1 a < M' + 1) :
      (R_N a).val + H_10 + 1 ≤ ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊ := by
    have h1 : (R_N a).val ≤ jx a := hR_le_jx a
    have h2 : (jx a : ℝ) ≤ (a.val : ℝ) + C_2 * Real.sqrt ((a.val : ℝ) + 1) := hj_ub a.val
    have h3 : s2 * (a.val : ℝ) - C_x * Real.sqrt ((a.val : ℝ) + 1) ≤ (x a.val : ℝ) := by
      linarith [(abs_le.mp (hx_approx a.val)).1]
    have hrt_leN : Real.sqrt ((a.val : ℝ) + 1) ≤ Real.sqrt ((N : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (Nat.add_le_add_right a.isLt.le 1))
    have h4 : (s2 + 1) * ((R_N a).val : ℝ) - (s2 * C_2 + C_x) * Real.sqrt ((N : ℝ) + 1) ≤ (y1 a : ℝ) := by
      have h1R : ((R_N a).val : ℝ) ≤ (jx a : ℝ) := by exact_mod_cast h1
      have hyR : (y1 a : ℝ) = (x a.val : ℝ) + ((R_N a).val : ℝ) := by dsimp [y1]; push_cast; rfl
      have h2' : ((R_N a).val : ℝ) ≤ (a.val : ℝ) + C_2 * Real.sqrt ((N : ℝ) + 1) := by
        nlinarith only [h1R, h2, hrt_leN, hC2_pos]
      have hs2R : s2 * ((R_N a).val : ℝ) ≤ s2 * (a.val : ℝ) + s2 * C_2 * Real.sqrt ((N : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_left h2' s2_pos.le
        linarith
      have h3' : s2 * (a.val : ℝ) - C_x * Real.sqrt ((N : ℝ) + 1) ≤ (x a.val : ℝ) := by
        nlinarith only [h3, hrt_leN, hCx_nn]
      linarith
    have hy_ub : (y1 a : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) := by
      have : y1 a ≤ M' := Nat.lt_succ_iff.mp ha
      exact le_trans (by exact_mod_cast this) hM'_ub
    have hR_le_7 : ((R_N a).val : ℝ) ≤ (7 / 10 : ℝ) * (N : ℝ) := by
      nlinarith [h4, hy_ub, hcomb_rt, s2_gt]
    have htot : (((R_N a).val + H_10 + 1 : ℕ) : ℝ) ≤ (1 - (1 / 10 : ℝ)) * (N : ℝ) - 1 := by
      push_cast; linarith [hR_le_7, hH10_sm]
    have hlt_fl : (((R_N a).val + H_10 + 1 : ℕ) : ℝ) < (⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊ : ℝ) + 1 := by
      linarith [Nat.lt_floor_add_one ((1 - (1 / 10 : ℝ)) * (N : ℝ))]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt_fl)
  intro z hz
  have hz_le : z ≤ M' := Nat.lt_succ_iff.mp (mem_range.mp hz)
  have hdir1 : ((range z).filter M).card ≤ cnt_y1 z + H_10 := by
    let M_pre := (range z).filter (fun w => ∃ a : Fin N, x a.val + jx a = w)
    let M_fut := (range z).filter (fun w => ∃ k ≥ N, x k + (r (x k) + C - x k) = w)
    have hsubM : (range z).filter M ⊆ M_pre ∪ M_fut := by
      intro w hw
      obtain ⟨i, hUi, hrow⟩ := (mem_filter.mp hw).2
      obtain ⟨k, rfl⟩ := hx_surj i hUi
      have hsum : x k + (r (x k) + C - x k) = w := by omega
      by_cases hk : k < N
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hw).1, ⟨⟨k, hk⟩, hsum⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hw).1, ⟨k, by omega, hsum⟩⟩)
    have hMpre_le : M_pre.card ≤ cnt_y1 z := by
      have hsub1 : M_pre ⊆ (univ.filter (fun a : Fin N => y1 a < z)).image (fun a => x a.val + jx a) := by
        intro w hw
        have hwz : w < z := mem_range.mp (mem_filter.mp hw).1
        obtain ⟨a, rfl⟩ := (mem_filter.mp hw).2
        refine mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        have := hR_le_jx a; dsimp [y1]; omega
      calc M_pre.card ≤ ((univ.filter (fun a : Fin N => y1 a < z)).image (fun a => x a.val + jx a)).card :=
            card_le_card hsub1
        _ ≤ (univ.filter (fun a : Fin N => y1 a < z)).card := card_image_le
    have hMfut_le : M_fut.card ≤ H_10 := by
      have hsub_fut : M_fut ⊆ Holes10.image (fun h => invJ h + h) := by
        intro w hw
        have hwz : w < z := mem_range.mp (mem_filter.mp hw).1
        obtain ⟨k, hkN, hsum⟩ := (mem_filter.mp hw).2
        let jk := r (x k) + C - x k
        have h1 : 1 ≤ jk := by have := hx_U k; dsimp [jk]; omega
        have hnot : ∀ a : Fin N, jx a ≠ jk := fun a heq => by
          have := hx_mono.injective (hj_inj _ _ (hx_U a.val) (hx_U k) heq)
          omega
        have hj_sm : jk ≤ ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊ := by
          have hxk : x N ≤ x k := hx_mono.monotone hkN
          have hxN_lo : s2 * (N : ℝ) - C_x * Real.sqrt ((N : ℝ) + 1) ≤ (x k : ℝ) := by
            have h1' := (abs_le.mp (hx_approx N)).1
            have h2' : (x N : ℝ) ≤ (x k : ℝ) := by exact_mod_cast hxk
            linarith
          have hjR : (jk : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) - (x k : ℝ) := by
            have : x k + jk ≤ M' := by dsimp [jk]; omega
            have : (x k : ℝ) + (jk : ℝ) ≤ (M' : ℝ) := by exact_mod_cast this
            linarith [hM'_ub]
          have hj_lt : (jk : ℝ) < (⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊ : ℝ) + 1 := by
            have hfl := Nat.lt_floor_add_one ((1 - (1 / 10 : ℝ)) * (N : ℝ))
            nlinarith [hxN_lo, hjR, hN_10, s2_gt, hfl]
          exact Nat.lt_succ_iff.mp (by exact_mod_cast hj_lt)
        have hinv_eq : invJ jk = x k :=
          hj_inj _ _ (hinvJ jk h1).1 (hx_U k) (hinvJ jk h1).2
        exact mem_image.mpr ⟨jk, mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, hj_sm⟩, hnot⟩, by rw [hinv_eq]; exact hsum⟩
      calc M_fut.card ≤ (Holes10.image (fun h => invJ h + h)).card := card_le_card hsub_fut
        _ ≤ Holes10.card := card_image_le
        _ ≤ H_10 := hHoles10
    calc ((range z).filter M).card ≤ (M_pre ∪ M_fut).card := card_le_card hsubM
      _ ≤ M_pre.card + M_fut.card := card_union_le _ _
      _ ≤ cnt_y1 z + H_10 := Nat.add_le_add hMpre_le hMfut_le
  have hdir2 : cnt_y1 z ≤ ((range z).filter M).card + H_10 + 1 := by
    have hsub : (univ.filter (fun a : Fin N => y1 a < z)).image (fun a => x a.val + jx a) ⊆
        (range (z + H_10 + 1)).filter M := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
      have hya : y1 a < z := (mem_filter.mp ha).2
      have hR_sm := hy1_small_R a (by omega)
      have hj_le := hjx_le_R a hR_sm
      refine mem_filter.mpr ⟨mem_range.mpr (by dsimp [y1] at hya; omega), ?_⟩
      exact ⟨x a.val, hx_U a.val, by have := hx_U a.val; dsimp [jx]; omega⟩
    have hinj : Function.Injective (fun a : Fin N => x a.val + jx a) := fun a₁ a₂ heq => by
      have h1 := hx_U a₁.val; have h2 := hx_U a₂.val
      have hr_eq : r (x a₁.val) = r (x a₂.val) := by dsimp [jx] at heq; omega
      exact Fin.ext (hx_mono.injective (row_inj_Y r hr hr_eq))
    have hcard1 : cnt_y1 z ≤ ((range (z + H_10 + 1)).filter M).card := by
      dsimp [cnt_y1]; rw [← card_image_of_injective _ hinj]; exact card_le_card hsub
    have hcard2 : ((range (z + H_10 + 1)).filter M).card ≤ ((range z).filter M).card + H_10 + 1 := by
      have hsub2 : (range (z + H_10 + 1)).filter M ⊆ (range z).filter M ∪ Ico z (z + H_10 + 1) := by
        intro w hw
        have hw1 := mem_range.mp (mem_filter.mp hw).1
        by_cases hlt : w < z
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hlt, (mem_filter.mp hw).2⟩)
        · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, hw1⟩)
      calc ((range (z + H_10 + 1)).filter M).card
          ≤ ((range z).filter M ∪ Ico z (z + H_10 + 1)).card := card_le_card hsub2
        _ ≤ ((range z).filter M).card + (Ico z (z + H_10 + 1)).card := card_union_le _ _
        _ = ((range z).filter M).card + (H_10 + 1) := by rw [Nat.card_Ico]; omega
    omega
  have h1R : (((range z).filter M).card : ℝ) ≤ (cnt_y1 z : ℝ) + (H_10 : ℝ) := by exact_mod_cast hdir1
  have h2R : (cnt_y1 z : ℝ) ≤ (((range z).filter M).card : ℝ) + (H_10 : ℝ) + 1 := by exact_mod_cast hdir2
  rw [abs_le]; constructor <;> linarith

private lemma two_one_W1_lb (r : ℕ → ℕ) (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (C : ℕ) (invJ x : ℕ → ℕ) (C_x C_2 : ℝ) (hCx_nn : 0 ≤ C_x) (hC2_pos : 0 < C_2)
    (hx_mono : StrictMono x) (hx_U : ∀ k, x k < r (x k) + C)
    (hx_surj : ∀ i, i < r i + C → ∃ k, x k = i)
    (hinvJ : ∀ k, 1 ≤ k → invJ k < r (invJ k) + C ∧ r (invJ k) + C - invJ k = k)
    (hx_approx : ∀ k, |(x k : ℝ) - s2 * (k : ℝ)| ≤ C_x * Real.sqrt ((k : ℝ) + 1))
    (hj_ub : ∀ a : ℕ, ((r (x a) + C - x a : ℕ) : ℝ) ≤ (a : ℝ) + C_2 * Real.sqrt ((a : ℝ) + 1))
    (N M' H_10 : ℕ) (hN1000 : 1000 ≤ N)
    (hM'_ub : (M' : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ))
    (hN_10 : C_x * Real.sqrt ((N : ℝ) + 1) + 2 ≤ (s2 * (1 / 10 : ℝ) / 4) * (N : ℝ))
    (hcomb_rt : (s2 * C_2 + C_x) * Real.sqrt ((N : ℝ) + 1) ≤ (1 / 10 : ℝ) * (N : ℝ))
    (hH10_sm : (H_10 : ℝ) + 5 ≤ (1 / 10 : ℝ) * (N : ℝ))
    (hHoles10 : ((Icc 1 ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊).filter
      (fun h => ∀ a : Fin N, r (x a.val) + C - x a.val ≠ h)).card ≤ H_10) :
    let jx : Fin N → ℕ := fun a => r (x a.val) + C - x a.val
    let R_N : Equiv.Perm (Fin N) := (Tuple.sort jx).symm
    let M (t : ℕ) : Prop := ∃ i, i < r i + C ∧ r i + C = t
    (81 / 100 : ℝ) * (∑ z ∈ range (M' + 1), ((((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2) -
      (17 * ((H_10 : ℝ) + 4) ^ 2 + 10) * (N : ℝ) ≤
    W_discr (s2 + 1) (fun a : Fin N => (x a.val : ℝ) + ((R_N a).val : ℝ) + 1 / 2) := by
  intro jx R_N M
  have hN1000R : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
  let y1 : Fin N → ℕ := fun a => x a.val + (R_N a).val
  have hy1_shift : (fun a : Fin N => (x a.val : ℝ) + ((R_N a).val : ℝ) + 1 / 2) =
      (fun a : Fin N => (y1 a : ℝ) + 1 / 2) := by
    funext a; dsimp [y1]; push_cast; ring
  rw [hy1_shift]
  have hsh := W_discr_shift_ge (s2 + 1) (1 / 2) (1 / 10) (by linarith [s2_pos]) (by norm_num)
    (fun a => (y1 a : ℝ))
  have hT_le : ((M' + 1 : ℕ) : ℝ) ≤ (s2 + 1) * (N : ℝ) + 1 := by
    push_cast; nlinarith [hM'_ub, s2_gt]
  have hdisc1 := discrete_sum_le_W (s2 + 1) (by linarith [s2_gt]) y1 hT_le
  have hcnt_diff := two_one_W1_cnt_diff r hr C invJ x C_x C_2 hCx_nn hC2_pos hx_mono hx_U hx_surj hinvJ
    hx_approx hj_ub N M' H_10 hM'_ub hN_10 hcomb_rt hH10_sm hHoles10
  let cnt_y1 (z : ℕ) : ℕ := (univ.filter (fun a : Fin N => y1 a < z)).card
  have hI1_cmp : (9 / 10 : ℝ) * (∑ z ∈ range (M' + 1), ((((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2) -
      9 * ((H_10 : ℝ) + 2) ^ 2 * ((M' : ℝ) + 1) ≤
      ∑ z ∈ range (M' + 1), ((cnt_y1 z : ℝ) - ((z : ℝ) - 1 / 2) / (s2 + 1)) ^ 2 := by
    have hpt (z : ℕ) (hz : z ∈ range (M' + 1)) :
        (9 / 10 : ℝ) * ((((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2 - 9 * ((H_10 : ℝ) + 2) ^ 2 ≤
          ((cnt_y1 z : ℝ) - ((z : ℝ) - 1 / 2) / (s2 + 1)) ^ 2 := by
      let u := (((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)
      let c_err := ((cnt_y1 z : ℝ) - (((range z).filter M).card : ℝ)) + 1 / (2 * (s2 + 1))
      have heq : (cnt_y1 z : ℝ) - ((z : ℝ) - 1 / 2) / (s2 + 1) = u + c_err := by
        dsimp [u, c_err]; field_simp [show s2 + 1 ≠ 0 by linarith [s2_pos]]; ring
      have hc_bd : |c_err| ≤ (H_10 : ℝ) + 2 := by
        dsimp [c_err]
        have h1 : |(cnt_y1 z : ℝ) - (((range z).filter M).card : ℝ)| ≤ (H_10 : ℝ) + 1 := hcnt_diff z hz
        have h2 : |1 / (2 * (s2 + 1))| ≤ 1 := by
          rw [abs_of_pos (by have := s2_pos; positivity), div_le_one (by linarith [s2_pos])]
          linarith [s2_gt]
        calc |(cnt_y1 z : ℝ) - (((range z).filter M).card : ℝ) + 1 / (2 * (s2 + 1))|
            ≤ |(cnt_y1 z : ℝ) - (((range z).filter M).card : ℝ)| + |1 / (2 * (s2 + 1))| := abs_add_le _ _
          _ ≤ (H_10 : ℝ) + 2 := by linarith
      have hc_sq : c_err ^ 2 ≤ ((H_10 : ℝ) + 2) ^ 2 := by
        have h0 : 0 ≤ (H_10 : ℝ) + 2 := by positivity
        have hab := abs_le.mp hc_bd
        nlinarith only [hab.1, hab.2, h0]
      have hsh' := sq_shift_lower u c_err
      rw [heq]; linarith only [hsh', hc_sq]
    have hsum := sum_le_sum hpt
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum
    push_cast at hsum; linarith
  have hsh_err : (1 / 2 : ℝ) ^ 2 / ((s2 + 1) * (1 / 10 : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ (by linarith [s2_pos])]; nlinarith [s2_gt]
  have hdisc_err : (s2 + 1) * (N : ℝ) / 12 + 1 ≤ (N : ℝ) := by nlinarith [s2_lt, hN1000R]
  have hM1 : (M' : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith [hM'_ub, hN1000R]
  have h1 : (9 / 10 : ℝ) * ((9 / 10 : ℝ) *
        (∑ z ∈ range (M' + 1), ((((range z).filter M).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2) -
      9 * ((H_10 : ℝ) + 2) ^ 2 * ((M' : ℝ) + 1)) -
      (9 / 10 : ℝ) * (N : ℝ) - 2 * (N : ℝ) ≤ W_discr (s2 + 1) (fun a => (y1 a : ℝ) + 1 / 2) := by
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
    nlinarith only [hsh, hdisc1, hI1_cmp, hsh_err, hdisc_err, hNnn]
  have hH2_le : ((H_10 : ℝ) + 2) ^ 2 ≤ ((H_10 : ℝ) + 4) ^ 2 := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) H_10]
  have hM_mul : ((H_10 : ℝ) + 2) ^ 2 * ((M' : ℝ) + 1) ≤ ((H_10 : ℝ) + 4) ^ 2 * (2 * (N : ℝ)) := by
    nlinarith only [hH2_le, hM1, sq_nonneg ((H_10 : ℝ) + 2), sq_nonneg ((H_10 : ℝ) + 4), hN1000R]
  have hM_mul2 : (9 / 10 : ℝ) * (9 * ((H_10 : ℝ) + 2) ^ 2 * ((M' : ℝ) + 1)) +
      (9 / 10 : ℝ) * (N : ℝ) + 2 * (N : ℝ) ≤ (17 * ((H_10 : ℝ) + 4) ^ 2 + 10) * (N : ℝ) := by
    nlinarith only [hM_mul, sq_nonneg ((H_10 : ℝ) + 4), hN1000R]
  linarith only [h1, hM_mul2]

private lemma two_one_absorb_energy (W0 W1 I0 I1 Inv N K_pos K_rig H_10 M1 : ℝ)
    (hI0_nn : 0 ≤ I0) (hInv_nn : 0 ≤ Inv) (hN_pos : 0 < N) (hKpos_nn : 0 ≤ K_pos)
    (hW_key : W1 + 2 * Inv ≤ W0 + 432 * N + 2 * K_pos)
    (hW0_ub : W0 ≤ (11 / 10 : ℝ) * I0 + 20 * N)
    (hW1_lb : (81 / 100 : ℝ) * I1 - (17 * (H_10 + 4) ^ 2 + 10) * N ≤ W1)
    (habs_3 : 3 * I0 - 27 * K_rig ^ 2 * M1 ≤ I1)
    (hM1 : M1 ≤ 2 * N) (hN1 : 1 ≤ N) :
    let C_lin : ℝ := 500 + 2 * K_pos + 100 * K_rig ^ 2 + 50 * (H_10 + 4) ^ 2
    W0 ≤ 3 * C_lin * N ∧ Inv ≤ C_lin * N := by
  intro C_lin
  have hClin_ge : 500 ≤ C_lin := by
    dsimp [C_lin]; nlinarith only [hKpos_nn, sq_nonneg K_rig, sq_nonneg (H_10 + 4)]
  have hKrig_mul : 27 * K_rig ^ 2 * M1 ≤ 54 * K_rig ^ 2 * N := by
    nlinarith only [hM1, sq_nonneg K_rig]
  have hKpos_mul : 2 * K_pos ≤ 2 * K_pos * N := by
    nlinarith only [hKpos_nn, hN1]
  have hcomb : (133 / 100 : ℝ) * I0 + 2 * Inv ≤ C_lin * N := by
    dsimp [C_lin]
    nlinarith only [hW_key, hW0_ub, hW1_lb, habs_3, hKrig_mul, hKpos_mul,
      sq_nonneg K_rig, sq_nonneg (H_10 + 4), hN_pos]
  constructor
  · nlinarith only [hW0_ub, hcomb, hI0_nn, hInv_nn, hClin_ge, hN_pos]
  · nlinarith only [hcomb, hI0_nn, hInv_nn]

private lemma two_one_l1_from_energy (r : ℕ → ℕ) (hr : ∀ s, s ≤ 2 * r s ∧ a (r s * r s + s) = 1)
    (C : ℕ) (x : ℕ → ℕ) (C_2 C_lin : ℝ) (H_4 N : ℕ)
    (hC2_pos : 0 < C_2) (hClin_pos : 0 < C_lin)
    (hx_mono : StrictMono x) (hx_U : ∀ k, x k < r (x k) + C)
    (hj_ub : ∀ a : ℕ, ((r (x a) + C - x a : ℕ) : ℝ) ≤ (a : ℝ) + C_2 * Real.sqrt ((a : ℝ) + 1))
    (hC2_N : C_2 * Real.sqrt ((N : ℝ) + 1) ≤ (1 / 2 : ℝ) * (N : ℝ))
    (hHoles4_le : ((Icc 1 ⌊(1 - (1 / 4 : ℝ)) * ((2 * N : ℕ) : ℝ)⌋₊).filter
      (fun h => ∀ a : Fin (2 * N), r (x a.val) + C - x a.val ≠ h)).card ≤ H_4)
    (hE_N : W_discr s2 (fun a : Fin N => (x a.val : ℝ)) ≤ 3 * C_lin * (N : ℝ))
    (hInv2 :
      let jx2 : Fin (2 * N) → ℕ := fun a => r (x a.val) + C - x a.val
      let R2 : Equiv.Perm (Fin (2 * N)) := (Tuple.sort jx2).symm
      ((∑ a : Fin (2 * N), ∑ b : Fin (2 * N), if a < b ∧ R2 b < R2 a then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
        C_lin * ((2 * N : ℕ) : ℝ)) :
    ∑ a : Fin N, |((r (x a.val) + C - x a.val : ℕ) : ℝ) - (x a.val : ℝ) / s2| ≤
      (Real.sqrt (3 * s2 * C_lin) + 2 + (H_4 : ℝ) + 4 * C_lin) * (N : ℝ) := by
  let j (i : ℕ) : ℕ := r i + C - i
  have hL1_x : ∑ a : Fin N, |(x a.val : ℝ) - s2 * (a.val : ℝ)| ≤
      (Real.sqrt (3 * s2 * C_lin) + 1) * (N : ℝ) := by
    rw [W_discr_eq_sorted s2 s2_pos.ne' (fun a : Fin N => (x a.val : ℝ)) (Equiv.refl (Fin N))
      (fun _ _ h => Nat.cast_le.mpr (hx_mono.monotone h))] at hE_N
    simp only [Equiv.refl_apply] at hE_N
    have hsq : ∑ a : Fin N, ((x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2)) ^ 2 ≤
        (Real.sqrt (3 * s2 * C_lin)) ^ 2 * (N : ℝ) := by
      rw [Real.sq_sqrt (by have := s2_pos; positivity)]
      have h1 := mul_le_mul_of_nonneg_left hE_N s2_pos.le
      have hrew : s2 * (1 / s2 * ∑ a : Fin N, ((x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2)) ^ 2) =
          ∑ a : Fin N, ((x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2)) ^ 2 := by
        rw [← mul_assoc, mul_one_div_cancel s2_pos.ne', one_mul]
      linarith
    have hl1_shift := fin_l1_le_sqrt_l2 (fun a : Fin N => (x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2))
      (Real.sqrt (3 * s2 * C_lin)) (Real.sqrt_nonneg _) hsq
    have htri : ∑ a : Fin N, |(x a.val : ℝ) - s2 * (a.val : ℝ)| ≤
        (∑ a : Fin N, |(x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2)|) + (N : ℝ) := by
      have hpt (a : Fin N) : |(x a.val : ℝ) - s2 * (a.val : ℝ)| ≤
          |(x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2)| + 1 := by
        have heq : (x a.val : ℝ) - s2 * (a.val : ℝ) =
            ((x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2)) + s2 / 2 := by ring
        rw [heq]
        have hs_half : |s2 / 2| ≤ 1 := by rw [abs_of_pos (by have := s2_pos; positivity)]; linarith [s2_lt]
        linarith [abs_add_le ((x a.val : ℝ) - s2 * ((a.val : ℝ) + 1 / 2)) (s2 / 2)]
      have hsum := sum_le_sum (s := (univ : Finset (Fin N))) (fun a _ => hpt a)
      rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, mul_one] at hsum
      exact hsum
    linarith
  have hL1_j : ∑ a : Fin N, |(j (x a.val) : ℝ) - (a.val : ℝ)| ≤
      (1 + (H_4 : ℝ) + 4 * C_lin) * (N : ℝ) := by
    let N2 := 2 * N
    let jx2 : Fin N2 → ℕ := fun a => j (x a.val)
    let R2 : Equiv.Perm (Fin N2) := (Tuple.sort jx2).symm
    have hj_inj (i₁ i₂ : ℕ) (h1 : i₁ < r i₁ + C) (h2 : i₂ < r i₂ + C) (heq : j i₁ = j i₂) : i₁ = i₂ :=
      projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [j] at heq; omega))
    have hjx2_inj : Function.Injective jx2 := fun a b heq =>
      Fin.ext (hx_mono.injective (hj_inj _ _ (hx_U a.val) (hx_U b.val) heq))
    have hsort2 : StrictMono (jx2 ∘ Tuple.sort jx2) :=
      (Tuple.monotone_sort jx2).strictMono_of_injective (hjx2_inj.comp (Tuple.sort jx2).injective)
    have hR2_lt_iff (a b : Fin N2) : R2 a < R2 b ↔ jx2 a < jx2 b := by
      constructor
      · intro hlt; simpa [R2] using hsort2 hlt
      · intro hlt; by_contra! hle
        have := hsort2.monotone hle
        simp only [Function.comp_apply, R2, Equiv.apply_symm_apply] at this; omega
    let Holes4 := (Icc 1 ⌊(1 - (1 / 4 : ℝ)) * (N2 : ℝ)⌋₊).filter (fun h => ∀ a : Fin N2, jx2 a ≠ h)
    have hpt_j (a : Fin N) :
        |(j (x a.val) : ℝ) - (a.val : ℝ)| ≤
          |(R2 ⟨a.val, by dsimp [N2]; omega⟩ : ℝ) - (a.val : ℝ)| + (1 + (H_4 : ℝ)) := by
      let a2 : Fin N2 := ⟨a.val, by dsimp [N2]; omega⟩
      have hR_card : (R2 a2).val = (univ.filter (fun b : Fin N2 => jx2 b < jx2 a2)).card := by
        have hbij : (univ.filter (fun b : Fin N2 => jx2 b < jx2 a2)).image (fun b => (R2 b).val) = range (R2 a2).val := by
          ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
          constructor
          · rintro ⟨b, hb, rfl⟩; exact (hR2_lt_iff b a2).mpr hb
          · intro hk; refine ⟨R2.symm ⟨k, lt_trans hk (R2 a2).isLt⟩, ?_, ?_⟩
            · exact (hR2_lt_iff _ _).mp (by simp [Fin.lt_def, hk])
            · simp
        rw [← card_range (R2 a2).val, ← hbij, card_image_of_injective _ (fun b₁ b₂ h => R2.injective (Fin.ext h))]
      have hR_le : (R2 a2).val ≤ jx2 a2 := by
        have hsub : (univ.filter (fun b : Fin N2 => jx2 b < jx2 a2)).image jx2 ⊆ range (jx2 a2) := by
          intro d hd; obtain ⟨b, hb, rfl⟩ := mem_image.mp hd; exact mem_range.mpr (mem_filter.mp hb).2
        calc (R2 a2).val = ((univ.filter (fun b : Fin N2 => jx2 b < jx2 a2)).image jx2).card := by
              rw [hR_card, card_image_of_injective _ hjx2_inj]
          _ ≤ (range (jx2 a2)).card := card_le_card hsub
          _ = jx2 a2 := card_range _
      have hj_le_fl : jx2 a2 ≤ ⌊(1 - (1 / 4 : ℝ)) * (N2 : ℝ)⌋₊ := by
        have h1 : (jx2 a2 : ℝ) ≤ (a.val : ℝ) + C_2 * Real.sqrt ((a.val : ℝ) + 1) := hj_ub a.val
        have h2 : Real.sqrt ((a.val : ℝ) + 1) ≤ Real.sqrt ((N : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (Nat.add_le_add_right a.isLt.le 1))
        have haN : (a.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast a.isLt.le
        have h3 : (jx2 a2 : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) := by nlinarith [h1, h2, haN, hC2_N, hC2_pos]
        have h4 : (3 / 2 : ℝ) * (N : ℝ) = (1 - (1 / 4 : ℝ)) * (N2 : ℝ) := by dsimp [N2]; push_cast; ring
        exact Nat.le_floor (by linarith)
      have hj_le_R : jx2 a2 ≤ (R2 a2).val + 1 + H_4 := by
        have hsub : Icc 1 (jx2 a2 - 1) ⊆ (univ.filter (fun b : Fin N2 => jx2 b < jx2 a2)).image jx2 ∪ Holes4 := by
          intro h hh
          have h1 := (mem_Icc.mp hh).1; have h2 := (mem_Icc.mp hh).2
          by_cases hex : ∃ b : Fin N2, jx2 b = h
          · obtain ⟨b, hbeq⟩ := hex
            refine mem_union_left _ (mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, ?_⟩, hbeq⟩)
            have hjb : jx2 b ≤ jx2 a2 - 1 := by rw [hbeq]; exact h2
            have hUa := hx_U a.val; dsimp [jx2, j, a2] at hjb hUa ⊢; omega
          · push Not at hex
            exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, by omega⟩, hex⟩)
        have hcard : jx2 a2 - 1 ≤ (R2 a2).val + H_4 := by
          calc jx2 a2 - 1 = (Icc 1 (jx2 a2 - 1)).card := by rw [Nat.card_Icc]; omega
            _ ≤ ((univ.filter (fun b : Fin N2 => jx2 b < jx2 a2)).image jx2 ∪ Holes4).card := card_le_card hsub
            _ ≤ ((univ.filter (fun b : Fin N2 => jx2 b < jx2 a2)).image jx2).card + Holes4.card := card_union_le _ _
            _ ≤ (R2 a2).val + H_4 := by
                have hH4' : Holes4.card ≤ H_4 := hHoles4_le
                rw [card_image_of_injective _ hjx2_inj, ← hR_card]; omega
        have := hx_U a.val; dsimp [jx2, j, a2] at hcard ⊢; omega
      have hdiff : |(jx2 a2 : ℝ) - ((R2 a2).val : ℝ)| ≤ 1 + (H_4 : ℝ) := by
        have h1 : ((R2 a2).val : ℝ) ≤ (jx2 a2 : ℝ) := by exact_mod_cast hR_le
        have h2 : (jx2 a2 : ℝ) ≤ ((R2 a2).val : ℝ) + 1 + (H_4 : ℝ) := by exact_mod_cast hj_le_R
        rw [abs_le]; constructor <;> linarith
      have htri : |(jx2 a2 : ℝ) - (a.val : ℝ)| ≤ |(jx2 a2 : ℝ) - ((R2 a2).val : ℝ)| + |((R2 a2).val : ℝ) - (a.val : ℝ)| := by
        have : (jx2 a2 : ℝ) - (a.val : ℝ) = ((jx2 a2 : ℝ) - ((R2 a2).val : ℝ)) + (((R2 a2).val : ℝ) - (a.val : ℝ)) := by ring
        rw [this]; exact abs_add_le _ _
      dsimp [jx2, a2] at htri hdiff ⊢; linarith
    have hfoot := footrule_le_two_inv R2
    have hsub_sum : ∑ a : Fin N, |(R2 ⟨a.val, by dsimp [N2]; omega⟩ : ℝ) - (a.val : ℝ)| ≤
        ∑ b : Fin N2, |(R2 b : ℝ) - (b.val : ℝ)| := by
      let emb : Fin N ↪ Fin N2 := ⟨fun a => ⟨a.val, by dsimp [N2]; omega⟩, fun a₁ a₂ h => Fin.ext (by simpa using h)⟩
      have h1 : ∑ a : Fin N, |(R2 ⟨a.val, by dsimp [N2]; omega⟩ : ℝ) - (a.val : ℝ)| =
          ∑ b ∈ univ.map emb, |(R2 b : ℝ) - (b.val : ℝ)| := by rw [sum_map]; rfl
      rw [h1]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
    have hsum1 := sum_le_sum (s := (univ : Finset (Fin N))) (fun a _ => hpt_j a)
    rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul] at hsum1
    have hN2R : (N2 : ℝ) = 2 * (N : ℝ) := by dsimp [N2]; push_cast; ring
    have hInv2' : ((∑ a : Fin N2, ∑ b : Fin N2, if a < b ∧ R2 b < R2 a then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
        C_lin * (N2 : ℝ) := hInv2
    rw [hN2R] at hInv2'
    linarith [hsum1, hsub_sum, hfoot, hInv2']
  have hfinal_sum : ∑ a : Fin N, |(j (x a.val) : ℝ) - (x a.val : ℝ) / s2| ≤
      (∑ a : Fin N, |(j (x a.val) : ℝ) - (a.val : ℝ)|) +
      (∑ a : Fin N, |(x a.val : ℝ) - s2 * (a.val : ℝ)|) := by
    rw [← sum_add_distrib]
    apply sum_le_sum; intro a _
    have heq : (j (x a.val) : ℝ) - (x a.val : ℝ) / s2 =
        ((j (x a.val) : ℝ) - (a.val : ℝ)) - ((x a.val : ℝ) - s2 * (a.val : ℝ)) / s2 := by
      field_simp [s2_pos.ne']; ring
    rw [heq]
    have hdiv : |((x a.val : ℝ) - s2 * (a.val : ℝ)) / s2| ≤ |(x a.val : ℝ) - s2 * (a.val : ℝ)| := by
      rw [abs_div, abs_of_pos s2_pos, div_le_iff₀ s2_pos]
      nlinarith [abs_nonneg ((x a.val : ℝ) - s2 * (a.val : ℝ)), s2_gt]
    linarith [abs_sub ((j (x a.val) : ℝ) - (a.val : ℝ)) (((x a.val : ℝ) - s2 * (a.val : ℝ)) / s2)]
  dsimp [j] at hfinal_sum hL1_j
  linarith [hfinal_sum, hL1_x, hL1_j]

end Sec_TwoOneHelpers

private lemma two_one_N0_props (x : ℕ → ℕ) (C_x C_2 : ℝ) (H_10 H_4 : ℕ)
    (hCx_nn : 0 ≤ C_x) (hC2_pos : 0 < C_2)
    (hx_approx : ∀ k, |(x k : ℝ) - s2 * (k : ℝ)| ≤ C_x * Real.sqrt ((k : ℝ) + 1)) :
    let N₀ : ℕ := max 1000
      (⌈(100 * (C_x + C_2 + 10)) ^ 2 + 100 * (H_10 : ℝ) + 100 * (H_4 : ℝ) + 100⌉₊ + 10)
    ∀ N : ℕ, N₀ ≤ N →
      C_x * Real.sqrt ((N : ℝ) + 1) + 2 ≤ (s2 * (1 / 10 : ℝ) / 4) * (N : ℝ) ∧
      C_x * Real.sqrt ((N : ℝ) + 1) + 2 ≤ (s2 * (1 / 4 : ℝ) / 4) * (N : ℝ) ∧
      (x (N - 1) : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) ∧
      (s2 * C_2 + C_x) * Real.sqrt ((N : ℝ) + 1) ≤ (1 / 10 : ℝ) * (N : ℝ) ∧
      (H_10 : ℝ) + 5 ≤ (1 / 10 : ℝ) * (N : ℝ) ∧
      C_2 * Real.sqrt ((N : ℝ) + 1) ≤ (1 / 2 : ℝ) * (N : ℝ) := by
  intro N₀ N hN
  have hN1000 : 1000 ≤ N := le_trans (le_max_left _ _) hN
  have hN1000R : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
  have hN_big : (100 * (C_x + C_2 + 10)) ^ 2 + 100 * (H_10 : ℝ) + 100 * (H_4 : ℝ) + 100 ≤ (N : ℝ) := by
    have h1 : ⌈(100 * (C_x + C_2 + 10)) ^ 2 + 100 * (H_10 : ℝ) + 100 * (H_4 : ℝ) + 100⌉₊ ≤ N :=
      le_trans (by omega) (le_trans (le_max_right _ _) hN)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hrt_le : (C_x + C_2 + 10) * Real.sqrt ((N : ℝ) + 1) ≤ (N : ℝ) / 50 := by
    have hsq : ((C_x + C_2 + 10) * Real.sqrt ((N : ℝ) + 1)) ^ 2 ≤ ((N : ℝ) / 50) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith only [hN1000R]
      have h2 : (100 * (C_x + C_2 + 10)) ^ 2 ≤ (N : ℝ) := by
        have hnn : (0 : ℝ) ≤ 100 * (H_10 : ℝ) + 100 * (H_4 : ℝ) + 100 := by positivity
        linarith only [hN_big, hnn]
      nlinarith only [sq_nonneg (C_x + C_2 + 10), h1, h2]
    nlinarith only [hsq, show 0 ≤ (C_x + C_2 + 10) * Real.sqrt ((N : ℝ) + 1) by positivity,
      show 0 ≤ (N : ℝ) / 50 by positivity,
      sq_nonneg ((N : ℝ) / 50 - (C_x + C_2 + 10) * Real.sqrt ((N : ℝ) + 1))]
  have hrt1 : 1 ≤ Real.sqrt ((N : ℝ) + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith only [hN1000R])
  have hCx_rt : C_x * Real.sqrt ((N : ℝ) + 1) ≤ (N : ℝ) / 50 := by nlinarith only [hrt_le, hC2_pos, hrt1]
  have hC2_rt : C_2 * Real.sqrt ((N : ℝ) + 1) ≤ (N : ℝ) / 50 := by nlinarith only [hrt_le, hCx_nn, hrt1]
  have hs2C2 : s2 * (C_2 * Real.sqrt ((N : ℝ) + 1)) ≤ (3 / 2 : ℝ) * ((N : ℝ) / 50) := by
    have hnn : 0 ≤ C_2 * Real.sqrt ((N : ℝ) + 1) := by positivity
    nlinarith only [hC2_rt, s2_lt, hnn]
  refine ⟨by nlinarith only [hCx_rt, hN1000R, s2_gt], by nlinarith only [hCx_rt, hN1000R, s2_gt], ?_,
    by linarith only [hCx_rt, hs2C2],
    by nlinarith only [hN_big, sq_nonneg (100 * (C_x + C_2 + 10)), Nat.cast_nonneg (α := ℝ) H_4],
    by nlinarith only [hC2_rt]⟩
  have hx1 := (abs_le.mp (hx_approx (N - 1))).2
  have hN1 : 1 ≤ N := by omega
  have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN1, Nat.cast_one]
  rw [hsub] at hx1
  have hrtm : Real.sqrt (((N : ℝ) - 1) + 1) ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith only)
  nlinarith only [hx1, hrtm, hCx_nn, s2_lt_142, hCx_rt, hN1000R]

section Sec_ShiftTransfer

private lemma Hsum_agree_eventually (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (H_eq : ℕ) (h : ∀ x ≥ H_eq, P x ↔ Q x) :
    ∃ (α B : ℝ), 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → |Hsum P t - Hsum Q t - α * t| ≤ B := by
  let α : ℝ := (((range H_eq).filter P).card : ℝ) - (((range H_eq).filter Q).card : ℝ)
  let B : ℝ := 2 * (H_eq : ℝ) * ((H_eq : ℝ) + 1) + |α| * (H_eq : ℝ) + 2 * (H_eq : ℝ) ^ 2 + 1
  refine ⟨α, B, by dsimp [B]; positivity, fun t ht => ?_⟩
  by_cases hts : t ≤ (H_eq : ℝ)
  · have hP1 := Hsum_nonneg P ht
    have hP2 := Hsum_le_sq P ht
    have hQ1 := Hsum_nonneg Q ht
    have hQ2 := Hsum_le_sq Q ht
    have h1 : t * (t + 1) ≤ (H_eq : ℝ) * ((H_eq : ℝ) + 1) := by nlinarith
    have h2 : |α * t| ≤ |α| * (H_eq : ℝ) := by
      rw [abs_mul, abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_left hts (abs_nonneg α)
    have h3 : |Hsum P t - Hsum Q t| ≤ (H_eq : ℝ) * ((H_eq : ℝ) + 1) := by
      rw [abs_le]; constructor <;> linarith
    have htri := abs_sub (Hsum P t - Hsum Q t) (α * t)
    dsimp [B]; linarith [sq_nonneg (H_eq : ℝ)]
  · push Not at hts
    let N : ℕ := ⌊t⌋₊ + 1
    have hN : ⌊t⌋₊ < N := by dsimp [N]; omega
    have hHN : H_eq ≤ N := by
      have : H_eq ≤ ⌊t⌋₊ := Nat.le_floor hts.le
      dsimp [N]; omega
    rw [Hsum_eq_sum_range_max P ht hN, Hsum_eq_sum_range_max Q ht hN]
    have hsplit (R : ℕ → Prop) [DecidablePred R] :
        ∑ x ∈ (range N).filter R, max 0 (t - (x : ℝ)) =
          (∑ x ∈ (range H_eq).filter R, max 0 (t - (x : ℝ))) +
          (∑ x ∈ (Ico H_eq N).filter R, max 0 (t - (x : ℝ))) := by
      have hu : (range N).filter R = (range H_eq).filter R ∪ (Ico H_eq N).filter R := by
        ext x; simp only [mem_filter, mem_range, mem_union, mem_Ico]
        by_cases hR : R x
        · simp [hR]; omega
        · simp [hR]
      have hd : Disjoint ((range H_eq).filter R) ((Ico H_eq N).filter R) := by
        rw [disjoint_left]; intro x h1 h2
        have := mem_range.mp (mem_filter.mp h1).1
        have := (mem_Ico.mp (mem_filter.mp h2).1).1
        omega
      rw [hu, sum_union hd]
    rw [hsplit P, hsplit Q]
    have htail : (Ico H_eq N).filter P = (Ico H_eq N).filter Q := by
      ext x; simp only [mem_filter, mem_Ico]
      constructor
      · rintro ⟨hx, hpx⟩; exact ⟨hx, (h x hx.1).mp hpx⟩
      · rintro ⟨hx, hqx⟩; exact ⟨hx, (h x hx.1).mpr hqx⟩
    rw [htail]
    have hlin (R : ℕ → Prop) [DecidablePred R] :
        ∑ x ∈ (range H_eq).filter R, max 0 (t - (x : ℝ)) =
          (((range H_eq).filter R).card : ℝ) * t - ∑ x ∈ (range H_eq).filter R, (x : ℝ) := by
      have heq : ∑ x ∈ (range H_eq).filter R, max 0 (t - (x : ℝ)) =
          ∑ x ∈ (range H_eq).filter R, (t - (x : ℝ)) := by
        apply sum_congr rfl; intro x hx
        have hxr : (x : ℝ) ≤ (H_eq : ℝ) := by exact_mod_cast (mem_range.mp (mem_filter.mp hx).1).le
        exact max_eq_right (by linarith)
      rw [heq, sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [hlin P, hlin Q]
    have hbd (R : ℕ → Prop) [DecidablePred R] :
        0 ≤ ∑ x ∈ (range H_eq).filter R, (x : ℝ) ∧
        ∑ x ∈ (range H_eq).filter R, (x : ℝ) ≤ (H_eq : ℝ) ^ 2 := by
      constructor
      · exact sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      · calc ∑ x ∈ (range H_eq).filter R, (x : ℝ)
            ≤ ∑ _x ∈ (range H_eq).filter R, (H_eq : ℝ) :=
              sum_le_sum (fun x hx => by exact_mod_cast (mem_range.mp (mem_filter.mp hx).1).le)
          _ = (((range H_eq).filter R).card : ℝ) * (H_eq : ℝ) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (H_eq : ℝ) * (H_eq : ℝ) := by
              have hc : ((range H_eq).filter R).card ≤ H_eq :=
                (card_le_card (filter_subset _ _)).trans (by rw [card_range])
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
          _ = (H_eq : ℝ) ^ 2 := by ring
    have hP := hbd P; have hQ := hbd Q
    have hdiff : (((range H_eq).filter P).card : ℝ) * t - ∑ x ∈ (range H_eq).filter P, (x : ℝ) +
        ∑ x ∈ (Ico H_eq N).filter Q, max 0 (t - (x : ℝ)) -
        ((((range H_eq).filter Q).card : ℝ) * t - ∑ x ∈ (range H_eq).filter Q, (x : ℝ) +
        ∑ x ∈ (Ico H_eq N).filter Q, max 0 (t - (x : ℝ))) - α * t =
        (∑ x ∈ (range H_eq).filter Q, (x : ℝ)) - (∑ x ∈ (range H_eq).filter P, (x : ℝ)) := by
      dsimp [α]; ring
    rw [hdiff, abs_le]
    dsimp [B]
    have h1 : 0 ≤ 2 * (H_eq : ℝ) * ((H_eq : ℝ) + 1) + |α| * (H_eq : ℝ) := by positivity
    constructor <;> nlinarith [hP.1, hP.2, hQ.1, hQ.2, h1, sq_nonneg (H_eq : ℝ)]

private lemma Hsum_shift_pred (Y : ℕ → Prop) [DecidablePred Y] (a : ℕ) :
    ∃ (α B : ℝ), 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t →
      |Hsum (fun y => Y (y + a)) t - Hsum Y (t + (a : ℝ)) - α * t| ≤ B := by
  let α : ℝ := -(((range a).filter Y).card : ℝ)
  let B : ℝ := (a : ℝ) ^ 2 + 1
  refine ⟨α, B, by dsimp [B]; positivity, fun t ht => ?_⟩
  let N : ℕ := ⌊t⌋₊ + 1
  have hN1 : ⌊t⌋₊ < N := by dsimp [N]; omega
  have hN2 : ⌊t + (a : ℝ)⌋₊ < N + a := by
    have hlt : t + (a : ℝ) < ((N + a : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one t
      dsimp [N]; push_cast; linarith
    exact (Nat.floor_lt (by positivity)).mpr hlt
  rw [Hsum_eq_sum_range_max (fun y => Y (y + a)) ht hN1,
      Hsum_eq_sum_range_max Y (by positivity) hN2]
  have hu : (range (N + a)).filter Y = (range a).filter Y ∪ (Ico a (N + a)).filter Y := by
    ext x; simp only [mem_filter, mem_range, mem_union, mem_Ico]
    by_cases hY : Y x
    · simp [hY]; omega
    · simp [hY]
  have hd : Disjoint ((range a).filter Y) ((Ico a (N + a)).filter Y) := by
    rw [disjoint_left]; intro x h1 h2
    have := mem_range.mp (mem_filter.mp h1).1
    have := (mem_Ico.mp (mem_filter.mp h2).1).1
    omega
  rw [hu, sum_union hd]
  have hbij : ∑ x ∈ (Ico a (N + a)).filter Y, max 0 (t + (a : ℝ) - (x : ℝ)) =
      ∑ y ∈ (range N).filter (fun y => Y (y + a)), max 0 (t - (y : ℝ)) := by
    have himg : ((range N).filter (fun y => Y (y + a))).image (fun y => y + a) =
        (Ico a (N + a)).filter Y := by
      ext x; simp only [mem_image, mem_filter, mem_range, mem_Ico]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, hy2⟩
      · rintro ⟨⟨hx1, hx2⟩, hxY⟩; exact ⟨x - a, ⟨by omega, by rwa [Nat.sub_add_cancel hx1]⟩, Nat.sub_add_cancel hx1⟩
    rw [← himg, sum_image (fun y1 _ y2 _ h => by omega)]
    apply sum_congr rfl; intro y _; push_cast; ring_nf
  rw [hbij]
  have hhead : ∑ x ∈ (range a).filter Y, max 0 (t + (a : ℝ) - (x : ℝ)) =
      (((range a).filter Y).card : ℝ) * t + ∑ x ∈ (range a).filter Y, ((a : ℝ) - (x : ℝ)) := by
    have heq : ∑ x ∈ (range a).filter Y, max 0 (t + (a : ℝ) - (x : ℝ)) =
        ∑ x ∈ (range a).filter Y, (t + ((a : ℝ) - (x : ℝ))) := by
      apply sum_congr rfl; intro x hx
      have hxa : (x : ℝ) ≤ (a : ℝ) := by exact_mod_cast (mem_range.mp (mem_filter.mp hx).1).le
      rw [max_eq_right (by linarith)]; ring
    rw [heq, sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [hhead]
  have hrem_nn : 0 ≤ ∑ x ∈ (range a).filter Y, ((a : ℝ) - (x : ℝ)) :=
    sum_nonneg (fun x hx => by
      have : (x : ℝ) ≤ (a : ℝ) := by exact_mod_cast (mem_range.mp (mem_filter.mp hx).1).le
      linarith)
  have hrem_ub : ∑ x ∈ (range a).filter Y, ((a : ℝ) - (x : ℝ)) ≤ (a : ℝ) ^ 2 := by
    calc ∑ x ∈ (range a).filter Y, ((a : ℝ) - (x : ℝ))
        ≤ ∑ _x ∈ (range a).filter Y, (a : ℝ) :=
          sum_le_sum (fun x _ => by linarith [Nat.cast_nonneg (α := ℝ) x])
      _ = (((range a).filter Y).card : ℝ) * (a : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (a : ℝ) * (a : ℝ) := by
          have hc : ((range a).filter Y).card ≤ a :=
            (card_le_card (filter_subset _ _)).trans (by rw [card_range])
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
      _ = (a : ℝ) ^ 2 := by ring
  have hrew : (∑ y ∈ (range N).filter (fun y => Y (y + a)), max 0 (t - (y : ℝ))) -
      ((((range a).filter Y).card : ℝ) * t + ∑ x ∈ (range a).filter Y, ((a : ℝ) - (x : ℝ)) +
      ∑ y ∈ (range N).filter (fun y => Y (y + a)), max 0 (t - (y : ℝ))) - α * t =
      - ∑ x ∈ (range a).filter Y, ((a : ℝ) - (x : ℝ)) := by
    dsimp [α]; ring
  rw [hrew, abs_neg, abs_of_nonneg hrem_nn]
  dsimp [B]; linarith

private lemma card_agree_eventually (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (H_eq : ℕ) (h : ∀ x ≥ H_eq, P x ↔ Q x) (N : ℕ) :
    |(((range N).filter P).card : ℤ) - (((range N).filter Q).card : ℤ)| ≤ (H_eq : ℤ) := by
  have h1 : ((range N).filter P).card ≤ ((range N).filter Q).card + H_eq := by
    have hsub : (range N).filter P ⊆ (range N).filter Q ∪ range H_eq := by
      intro x hx
      obtain ⟨hxN, hxP⟩ := mem_filter.mp hx
      by_cases hlt : x < H_eq
      · exact mem_union_right _ (mem_range.mpr hlt)
      · exact mem_union_left _ (mem_filter.mpr ⟨hxN, (h x (by omega)).mp hxP⟩)
    calc ((range N).filter P).card ≤ ((range N).filter Q ∪ range H_eq).card := card_le_card hsub
      _ ≤ ((range N).filter Q).card + (range H_eq).card := card_union_le _ _
      _ = ((range N).filter Q).card + H_eq := by rw [card_range]
  have h2 : ((range N).filter Q).card ≤ ((range N).filter P).card + H_eq := by
    have hsub : (range N).filter Q ⊆ (range N).filter P ∪ range H_eq := by
      intro x hx
      obtain ⟨hxN, hxQ⟩ := mem_filter.mp hx
      by_cases hlt : x < H_eq
      · exact mem_union_right _ (mem_range.mpr hlt)
      · exact mem_union_left _ (mem_filter.mpr ⟨hxN, (h x (by omega)).mpr hxQ⟩)
    calc ((range N).filter Q).card ≤ ((range N).filter P ∪ range H_eq).card := card_le_card hsub
      _ ≤ ((range N).filter P).card + (range H_eq).card := card_union_le _ _
      _ = ((range N).filter P).card + H_eq := by rw [card_range]
  rw [abs_le]; constructor <;> omega

private lemma card_shift_pred (Y : ℕ → Prop) [DecidablePred Y] (a N : ℕ) :
    |(((range N).filter (fun y => Y (y + a))).card : ℤ) - (((range N).filter Y).card : ℤ)| ≤ (a : ℤ) := by
  have hbij : ((range N).filter (fun y => Y (y + a))).card = ((Ico a (N + a)).filter Y).card := by
    have himg : ((range N).filter (fun y => Y (y + a))).image (fun y => y + a) =
        (Ico a (N + a)).filter Y := by
      ext x; simp only [mem_image, mem_filter, mem_range, mem_Ico]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, hy2⟩
      · rintro ⟨⟨hx1, hx2⟩, hxY⟩; exact ⟨x - a, ⟨by omega, by rwa [Nat.sub_add_cancel hx1]⟩, Nat.sub_add_cancel hx1⟩
    rw [← himg, card_image_of_injective _ (fun y1 y2 h => by omega)]
  rw [hbij]
  have h1 : ((Ico a (N + a)).filter Y).card ≤ ((range N).filter Y).card + a := by
    have hsub : (Ico a (N + a)).filter Y ⊆ (range N).filter Y ∪ Ico N (N + a) := by
      intro x hx
      obtain ⟨hxI, hxY⟩ := mem_filter.mp hx
      have hx1 := (mem_Ico.mp hxI).1; have hx2 := (mem_Ico.mp hxI).2
      by_cases hlt : x < N
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hlt, hxY⟩)
      · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, hx2⟩)
    calc ((Ico a (N + a)).filter Y).card ≤ ((range N).filter Y ∪ Ico N (N + a)).card := card_le_card hsub
      _ ≤ ((range N).filter Y).card + (Ico N (N + a)).card := card_union_le _ _
      _ = ((range N).filter Y).card + a := by rw [Nat.card_Ico]; omega
  have h2 : ((range N).filter Y).card ≤ ((Ico a (N + a)).filter Y).card + a := by
    have hsub : (range N).filter Y ⊆ (Ico a (N + a)).filter Y ∪ range a := by
      intro x hx
      obtain ⟨hxN, hxY⟩ := mem_filter.mp hx
      have hxn := mem_range.mp hxN
      by_cases hlt : x < a
      · exact mem_union_right _ (mem_range.mpr hlt)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hxY⟩)
    calc ((range N).filter Y).card ≤ ((Ico a (N + a)).filter Y ∪ range a).card := card_le_card hsub
      _ ≤ ((Ico a (N + a)).filter Y).card + (range a).card := card_union_le _ _
      _ = ((Ico a (N + a)).filter Y).card + a := by rw [card_range]
  rw [abs_le]; constructor <;> omega

end Sec_ShiftTransfer

section Sec_L1FromBootstrap

private lemma l1_log_lower_from_bootstrap (U : ℕ → Prop) [DecidablePred U]
    (j invJ : ℕ → ℕ) (q : ℤ) (K_A K_B C_S : ℝ)
    (hq : 1 ≤ q) (hKA_nn : 0 ≤ K_A) (hCS_nn : 0 ≤ C_S)
    (hS_bd : ∀ t : ℝ, 0 ≤ t → ∀ N : ℕ, max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N →
      (∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) ≤ K_A * (t + 1) ∧
      (∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) ≤ K_B * (t + 1) ∧
      |(∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) +
        (∑ i ∈ (range N).filter U, tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ))) +
        2 * (∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) -
        (∑ i ∈ (range N).filter U, tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j i : ℝ))) -
        s2 * ((q : ℝ) - 1 / 2) * t| ≤ C_S * Real.sqrt (t + 1)) :
    ∃ (c₁ : ℝ) (T₀ : ℕ), 0 < c₁ ∧ ∀ T : ℕ, T₀ ≤ T →
      c₁ * (Nat.log 2 T : ℝ) ≤
        (1 + (∑ i ∈ (range (10 * T)).filter U, |(j i : ℝ) - (i : ℝ) / s2|) / (T : ℝ)) ^ 2 := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let C_avg : ℝ := 210 * ((q : ℝ) + 72 * K_A + 21)
  have hCavg_pos : 0 < C_avg := by dsimp [C_avg]; positivity
  let c₁ : ℝ := 1 / (4800 * C_avg)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  obtain ⟨L1, hL1⟩ := pow_unbounded_of_one_lt (2000 * (C_S + 1) ^ 2) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨L2, hL2⟩ := pow_unbounded_of_one_lt (2000 * (18 * K_A + 1)) (by norm_num : (1 : ℝ) < 2)
  let L₀ : ℕ := max 48 (max (3 * L1 + 3) (4 * L2 + 4))
  let T₀ : ℕ := 2 ^ L₀
  refine ⟨c₁, T₀, hc₁_pos, fun T hT => ?_⟩
  let L : ℕ := Nat.log 2 T
  have hL_ge : L₀ ≤ L := by
    have h2pos : 1 < (2 : ℕ) := by norm_num
    have hlog := Nat.log_mono_right (b := 2) hT
    rwa [Nat.log_pow h2pos] at hlog
  have hL48 : 48 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hT_lo : 2 ^ L ≤ T := Nat.pow_log_le_self 2 (by
    have : 0 < 2 ^ L₀ := Nat.pos_of_ne_zero (by positivity)
    omega)
  have hT_hi : T < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
  have hT1 : 1 ≤ T := le_trans (Nat.one_le_pow L 2 (by norm_num)) hT_lo
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  let k_lo : ℕ := (2 * L) / 3 + 1
  let k_hi : ℕ := (3 * L) / 4
  have hk_le : k_lo ≤ k_hi := by dsimp [k_lo, k_hi]; omega
  have hK_dyad : (L : ℝ) / 24 ≤ ((k_hi - k_lo : ℕ) : ℝ) := by
    have hnat : L ≤ 24 * (k_hi - k_lo) := by dsimp [k_lo, k_hi]; omega
    have hR : (L : ℝ) ≤ 24 * ((k_hi - k_lo : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hk_hi_le_T : ∀ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k ≤ (T : ℝ) := by
    intro k hk
    have hkl : k ≤ L := by have := (mem_Ico.mp hk).2; dsimp [k_hi] at this; omega
    have h1 : 2 ^ k ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hkl
    have h2 : 2 ^ k ≤ T := h1.trans hT_lo
    exact_mod_cast h2
  let N : ℕ := max (10 * T + 1) ((Icc 1 (6 * T + 1)).sup invJ + 1)
  let Past10 := (range (10 * T)).filter U
  let Fut := ((range N).filter U) \ Past10
  let FutAct := Fut.filter (fun i => (j i : ℝ) ≤ 2 * (T : ℝ))
  let FutFar := Fut.filter (fun i => ¬ ((j i : ℝ) ≤ 2 * (T : ℝ)))
  let Act := Past10 ∪ FutAct
  have hPast_sub : Past10 ⊆ (range N).filter U :=
    filter_subset_filter U (range_mono (by dsimp [N]; omega))
  have hDisj : Disjoint Past10 FutAct :=
    disjoint_sdiff_self_right.mono_right (filter_subset _ _)
  have hAct_sub : Act ⊆ (range N).filter U :=
    union_subset hPast_sub ((filter_subset _ _).trans sdiff_subset)
  have hFutAct_card : (FutAct.card : ℝ) ≤ 18 * K_A := by
    have hN6 : max (⌊6 * (T : ℝ)⌋₊ + 1) ((Icc 1 (⌊6 * (T : ℝ)⌋₊ + 1)).sup invJ + 1) ≤ N := by
      have hfl : ⌊6 * (T : ℝ)⌋₊ = 6 * T := by
        have : (6 * (T : ℝ)) = ((6 * T : ℕ) : ℝ) := by push_cast; ring
        rw [this, Nat.floor_natCast]
      rw [hfl]; dsimp [N]; omega
    have hCA6 := (hS_bd (6 * (T : ℝ)) (by positivity) N hN6).1
    have hFut_sub : FutAct ⊆ (range N).filter U := (filter_subset _ _).trans sdiff_subset
    have hterm_ge : ∀ i ∈ FutAct, (2 / 5) * (T : ℝ) ≤
        tri (v0 * (6 * (T : ℝ)) - (i : ℝ)) (u0 * (6 * (T : ℝ)) - (j i : ℝ)) := by
      intro i hi
      obtain ⟨hiF, hji⟩ := mem_filter.mp hi
      obtain ⟨hiU, hiNotP⟩ := mem_sdiff.mp hiF
      have hiGe : 10 * T ≤ i := by
        by_contra hlt'
        exact hiNotP (mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hiU).2⟩)
      have hiR : 10 * (T : ℝ) ≤ (i : ℝ) := by exact_mod_cast hiGe
      have hu6 : (12 / 5) * (T : ℝ) ≤ u0 * (6 * (T : ℝ)) := by
        have hu_lo : (2 : ℝ) / 5 ≤ u0 := by unfold u0; linarith [s2_gt]
        nlinarith only [hu_lo, hT_pos]
      have hv6 : v0 * (6 * (T : ℝ)) ≤ 6 * (T : ℝ) := by nlinarith only [v0_lt_one, hT_pos]
      have htr : tri (v0 * (6 * (T : ℝ)) - (i : ℝ)) (u0 * (6 * (T : ℝ)) - (j i : ℝ)) =
          u0 * (6 * (T : ℝ)) - (j i : ℝ) :=
        tri_future_exact (by linarith only [hv6, hiR, hT_pos])
          (by linarith only [hu6, hji, hT_pos])
          (by have : v0 * (6 * (T : ℝ)) + u0 * (6 * (T : ℝ)) = 6 * (T : ℝ) := by
                linear_combination (6 * (T : ℝ)) * u0_add_v0
              linarith only [this, hiR, hT_pos, Nat.cast_nonneg (α := ℝ) (j i)])
      linarith only [htr, hu6, hji]
    have hsum_lo : (FutAct.card : ℝ) * ((2 / 5) * (T : ℝ)) ≤
        ∑ i ∈ (range N).filter U, tri (v0 * (6 * (T : ℝ)) - (i : ℝ)) (u0 * (6 * (T : ℝ)) - (j i : ℝ)) :=
      calc (FutAct.card : ℝ) * ((2 / 5) * (T : ℝ))
          = ∑ _i ∈ FutAct, ((2 / 5) * (T : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ FutAct, tri (v0 * (6 * (T : ℝ)) - (i : ℝ)) (u0 * (6 * (T : ℝ)) - (j i : ℝ)) :=
            sum_le_sum hterm_ge
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hFut_sub (fun _ _ _ => tri_nonneg _ _)
    have hTge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    nlinarith only [hsum_lo, hCA6, hKA_nn, hTge1, hT_pos]
  have hS_eq_Act (t : ℝ) (ht0 : 0 ≤ t) (ht3 : t ≤ 3 * (T : ℝ)) :
      (∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) +
      (∑ i ∈ (range N).filter U, tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ))) +
      2 * (∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) -
      (∑ i ∈ (range N).filter U, tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j i : ℝ))) =
      ∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t := by
    have h1 : (∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) +
        (∑ i ∈ (range N).filter U, tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ))) +
        2 * (∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) -
        (∑ i ∈ (range N).filter U, tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j i : ℝ))) =
        ∑ i ∈ (range N).filter U, S_term (i : ℝ) (j i : ℝ) t := by
      unfold S_term; rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    rw [h1, ← Finset.sum_sdiff hPast_sub,
        ← sum_filter_add_sum_filter_not Fut (fun i => (j i : ℝ) ≤ 2 * (T : ℝ))]
    have hFar0 : ∑ i ∈ FutFar, S_term (i : ℝ) (j i : ℝ) t = 0 := by
      apply sum_eq_zero; intro i hi
      obtain ⟨hiF, hnot⟩ := mem_filter.mp hi
      obtain ⟨hiU, hiNotP⟩ := mem_sdiff.mp hiF
      have hiGe : 10 * T ≤ i := by
        by_contra hlt'
        exact hiNotP (mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hiU).2⟩)
      exact FutFar_S_term_zero ht0 ht3 hiGe (lt_of_not_ge hnot)
    change ∑ i ∈ FutAct, S_term (i : ℝ) (j i : ℝ) t + ∑ i ∈ FutFar, S_term (i : ℝ) (j i : ℝ) t +
      ∑ i ∈ Past10, S_term (i : ℝ) (j i : ℝ) t = ∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t
    rw [hFar0, add_zero, add_comm, Finset.sum_union hDisj]
  have hS_approx_Act (t : ℝ) (ht0 : 0 ≤ t) (ht3 : t ≤ 3 * (T : ℝ)) :
      |(∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t) - s2 * ((q : ℝ) - 1 / 2) * t| ≤
        C_S * Real.sqrt (3 * (T : ℝ) + 1) := by
    have hfl : ⌊t⌋₊ ≤ 6 * T := by
      have : ⌊t⌋₊ ≤ ⌊((6 * T : ℕ) : ℝ)⌋₊ := Nat.floor_mono (by push_cast; linarith)
      rwa [Nat.floor_natCast] at this
    have hNok : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N := by
      have hsup : (Icc 1 (⌊t⌋₊ + 1)).sup invJ ≤ (Icc 1 (6 * T + 1)).sup invJ :=
        Finset.sup_mono (Icc_subset_Icc_right (by omega))
      dsimp [N]; omega
    have hb := (hS_bd t ht0 N hNok).2.2
    rw [hS_eq_Act t ht0 ht3] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hCS_nn)
  let L1_10 : ℝ := ∑ i ∈ Past10, |(j i : ℝ) - (i : ℝ) / s2|
  have hL1_nn : 0 ≤ L1_10 := sum_nonneg (fun _ _ => abs_nonneg _)
  let E : ℝ := 1 + L1_10 / (T : ℝ)
  have hE_ge1 : 1 ≤ E := by
    have hnn : 0 ≤ L1_10 / (T : ℝ) := by positivity
    dsimp [E]; linarith
  let K_dyad : ℕ := k_hi - k_lo
  let M : ℕ := max 1 (⌈1000 * ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1)⌉₊ + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  let δ : ℝ := (T : ℝ) / (M : ℝ)
  have hδ_pos : 0 < δ := div_pos hT_pos hMR_pos
  have hMδ : (M : ℝ) * δ = (T : ℝ) := mul_div_cancel₀ (T : ℝ) hMR_pos.ne'
  have hδ_tiny : δ * (((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1)) ≤ (T : ℝ) / 1000 := by
    have hM_ge : 1000 * ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1) ≤ (M : ℝ) := by
      have h1 : _ ≤ (⌈1000 * ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1)⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (⌈1000 * ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1)⌉₊ : ℝ) ≤ (M : ℝ) := by
        dsimp [M]; exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right 1 _))
      linarith
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hMR_pos (by norm_num)]
    nlinarith only [hM_ge, hT_pos]
  let g (m : ℕ) : ℝ := 210 * ((∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) + (q : ℝ))
  have hg_pos : ∀ m ∈ range M, 0 < g m := fun m _ => by
    dsimp [g]
    have hnn : 0 ≤ ∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ) :=
      sum_nonneg (fun _ _ => S_act_nonneg _ _ _)
    linarith
  have hg_sum : δ * ∑ m ∈ range M, g m ≤ C_avg * E * (T : ℝ) := by
    have hrew : δ * ∑ m ∈ range M, g m =
        210 * ((∑ i ∈ Past10, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
               (∑ i ∈ FutAct, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
               (T : ℝ) * (q : ℝ)) := by
      dsimp [g]
      rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      have hswap : ∑ m ∈ range M, ∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ) =
          (∑ i ∈ Past10, ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
          (∑ i ∈ FutAct, ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) := by
        rw [sum_comm, Finset.sum_union hDisj]
      rw [hswap]
      have hmul1 : δ * ((∑ i ∈ Past10, ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
          (∑ i ∈ FutAct, ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
          (M : ℝ) * (q : ℝ)) =
          (∑ i ∈ Past10, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
          (∑ i ∈ FutAct, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
          ((M : ℝ) * δ) * (q : ℝ) := by
        rw [mul_add, mul_add, mul_sum, mul_sum]; ring
      rw [← mul_assoc, mul_comm δ 210, mul_assoc, hmul1, hMδ]
    have hP_bd : ∑ i ∈ Past10, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ) ≤
        20 * L1_10 + (T : ℝ) := by
      calc _ ≤ ∑ i ∈ Past10, (20 * |(j i : ℝ) - (i : ℝ) / s2| + 4 * δ) :=
            sum_le_sum (fun i _ => S_act_grid_le (i : ℝ) (j i : ℝ) (T : ℝ) δ hδ_pos M)
        _ = 20 * L1_10 + 4 * (δ * (Past10.card : ℝ)) := by
            rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; dsimp [L1_10]; ring
        _ ≤ 20 * L1_10 + (T : ℝ) := by
            have h1 : (Past10.card : ℝ) ≤ ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1) := by
              have hnn : (0 : ℝ) ≤ (FutAct.card : ℝ) + L1_10 + 1 := by positivity
              have hk1 : (1 : ℝ) ≤ (K_dyad : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K_dyad]
              nlinarith only [hnn, hk1, Nat.cast_nonneg (α := ℝ) Past10.card]
            have h2 := mul_le_mul_of_nonneg_left h1 hδ_pos.le
            linarith only [h2, hδ_tiny, hT_pos]
    have hF_bd : ∑ i ∈ FutAct, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ) ≤
        72 * K_A * (T : ℝ) := by
      have h1 : ∀ i ∈ FutAct, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ) ≤ 4 * (T : ℝ) := by
        intro i _
        calc δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)
            ≤ δ * ∑ _m ∈ range M, (4 : ℝ) :=
              mul_le_mul_of_nonneg_left (sum_le_sum (fun m _ => S_act_le_four _ _ _)) hδ_pos.le
          _ = 4 * ((M : ℝ) * δ) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
          _ = 4 * (T : ℝ) := by rw [hMδ]
      calc _ ≤ ∑ _i ∈ FutAct, (4 * (T : ℝ)) := sum_le_sum h1
        _ = (FutAct.card : ℝ) * (4 * (T : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (18 * K_A) * (4 * (T : ℝ)) := mul_le_mul_of_nonneg_right hFutAct_card (by positivity)
        _ = 72 * K_A * (T : ℝ) := by ring
    rw [hrew]
    have hET : E * (T : ℝ) = (T : ℝ) + L1_10 := by dsimp [E]; field_simp [hT_pos.ne']
    have htot : 210 * (20 * L1_10 + (T : ℝ) + 72 * K_A * (T : ℝ) + (T : ℝ) * (q : ℝ)) ≤ C_avg * ((T : ℝ) + L1_10) := by
      dsimp [C_avg]
      nlinarith only [hL1_nn, hKA_nn, hqR, hT_pos]
    rw [mul_assoc, hET]
    linarith only [hP_bd, hF_bd, htot]
  have hk_bound : ∀ k ∈ Ico k_lo k_hi,
      δ * ∑ m ∈ range M, (g m)⁻¹ ≤
        (T : ℝ) * (2 * C_S * Real.sqrt (3 * (T : ℝ) + 1) / (2 : ℝ) ^ k) +
        (FutAct.card : ℝ) * (10 * ((2 : ℝ) ^ k + δ)) +
        (∑ i ∈ Past10.filter (fun i => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ)) +
        (∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
          ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
           (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|)) :=
    fun k hk => dyadic_k_step_bound Past10 FutAct hDisj j q hq C_S (T : ℝ) δ ((2 : ℝ) ^ k)
      hT_pos hδ_pos (by positivity) (hk_hi_le_T k hk) M hMδ hS_approx_Act
  have hsum_k : ((K_dyad : ℕ) : ℝ) * (δ * ∑ m ∈ range M, (g m)⁻¹) ≤ 100 * (T : ℝ) * E := by
    have h1 := sum_le_sum hk_bound
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, sum_add_distrib] at h1
    have hP_nn : (0 : ℝ) ≤ (Past10.card : ℝ) := Nat.cast_nonneg _
    have hF_nn : (0 : ℝ) ≤ (FutAct.card : ℝ) := Nat.cast_nonneg _
    have hK_nn : (0 : ℝ) ≤ (K_dyad : ℝ) := Nat.cast_nonneg _
    have hklo_ge : L + L1 ≤ k_lo * 2 := by
      have hL1_le : 3 * L1 + 3 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
      dsimp [k_lo]; omega
    have hkhi_le : k_hi + L2 ≤ L := by
      have hL2_le : 4 * L2 + 4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
      dsimp [k_hi]; omega
    have hδFA : 10 * (FutAct.card : ℝ) * (K_dyad : ℝ) * δ ≤ (T : ℝ) := by
      have h1' : (FutAct.card : ℝ) * (K_dyad : ℝ) ≤
          ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1) := by
        nlinarith only [hP_nn, hF_nn, hL1_nn, hK_nn]
      have h2' := mul_le_mul_of_nonneg_left h1' hδ_pos.le
      linarith only [h2', hδ_tiny, hT_pos]
    obtain ⟨hterm1, hterm2⟩ := dyadic_err_terms_le T L L1 L2 k_lo k_hi C_S K_A (FutAct.card : ℝ) δ
      hCS_nn hKA_nn hF_nn hT_pos hT_lo hT_hi hL1 hL2 hFutAct_card hklo_ge hkhi_le hδFA
    obtain ⟨hp3, hp4⟩ := dyadic_past_sum_le Past10 j k_lo k_hi δ hδ_pos
    have hterm3 : ∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ) ≤
        20 * L1_10 + (T : ℝ) := by
      have h1' : (Past10.card : ℝ) * (K_dyad : ℝ) ≤
          ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1) := by
        nlinarith only [hP_nn, hF_nn, hL1_nn, hK_nn]
      have h2' := mul_le_mul_of_nonneg_left h1' hδ_pos.le
      have hp3' : (∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ)) ≤
          20 * L1_10 + 10 * (Past10.card : ℝ) * (K_dyad : ℝ) * δ := hp3
      linarith only [hp3', h2', hδ_tiny, hT_pos]
    have hterm4 : ∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
            ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
             (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|) ≤
        80 * L1_10 + (T : ℝ) := by
      have h1' : L1_10 * (K_dyad : ℝ) ≤
          ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1) := by
        nlinarith only [hP_nn, hF_nn, hL1_nn, hK_nn]
      have h2' := mul_le_mul_of_nonneg_left h1' hδ_pos.le
      have hp4' : (∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
            ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
             (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|)) ≤
          80 * L1_10 + 16 * (K_dyad : ℝ) * δ * L1_10 := hp4
      linarith only [hp4', h2', hδ_tiny, hT_pos]
    have hET : (T : ℝ) * E = (T : ℝ) + L1_10 := by dsimp [E]; field_simp [hT_pos.ne']
    have htot : (T : ℝ) + 2 * (T : ℝ) + (20 * L1_10 + (T : ℝ)) + (80 * L1_10 + (T : ℝ)) ≤ 100 * ((T : ℝ) + L1_10) := by
      linarith only [hT_pos, hL1_nn]
    rw [mul_assoc, hET]
    exact h1.trans (by linarith only [hterm1, hterm2, hterm3, hterm4, htot])
  have hcs := cauchy_schwarz_inv g hg_pos
  have hTsq : (T : ℝ) ^ 2 ≤ (δ * ∑ m ∈ range M, g m) * (δ * ∑ m ∈ range M, (g m)⁻¹) := by
    have h1 : (δ * ∑ m ∈ range M, g m) * (δ * ∑ m ∈ range M, (g m)⁻¹) =
        δ ^ 2 * ((∑ m ∈ range M, g m) * (∑ m ∈ range M, (g m)⁻¹)) := by ring
    have h2 : (T : ℝ) ^ 2 = δ ^ 2 * (M : ℝ) ^ 2 := by rw [← hMδ]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hcs (sq_nonneg δ)
  have hprod : ((K_dyad : ℕ) : ℝ) * (T : ℝ) ^ 2 ≤ (C_avg * E * (T : ℝ)) * (100 * (T : ℝ) * E) := by
    have h1 : ((K_dyad : ℕ) : ℝ) * (T : ℝ) ^ 2 ≤
        (δ * ∑ m ∈ range M, g m) * (((K_dyad : ℕ) : ℝ) * (δ * ∑ m ∈ range M, (g m)⁻¹)) := by
      have hmul := mul_le_mul_of_nonneg_left hTsq (Nat.cast_nonneg (α := ℝ) K_dyad)
      linarith only [hmul]
    have h2 : (δ * ∑ m ∈ range M, g m) * (((K_dyad : ℕ) : ℝ) * (δ * ∑ m ∈ range M, (g m)⁻¹)) ≤
        (C_avg * E * (T : ℝ)) * (100 * (T : ℝ) * E) :=
      mul_le_mul hg_sum hsum_k
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hδ_pos.le (sum_nonneg (fun m hm => inv_nonneg.mpr (hg_pos m hm).le))))
        (by positivity)
    exact h1.trans h2
  have hcancel : ((K_dyad : ℕ) : ℝ) ≤ 100 * C_avg * E ^ 2 := by
    have hT2_pos : 0 < (T : ℝ) ^ 2 := sq_pos_of_pos hT_pos
    have hrew : (C_avg * E * (T : ℝ)) * (100 * (T : ℝ) * E) = (100 * C_avg * E ^ 2) * (T : ℝ) ^ 2 := by ring
    rw [hrew] at hprod
    exact le_of_mul_le_mul_right hprod hT2_pos
  have hL_bd : (L : ℝ) / 24 ≤ 100 * C_avg * E ^ 2 := hK_dyad.trans hcancel
  have hfin : c₁ * (L : ℝ) ≤ E ^ 2 := by
    dsimp [c₁]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4800 * C_avg)]
    nlinarith only [hL_bd, hCavg_pos]
  exact hfin

end Sec_L1FromBootstrap

section Sec_TwoOneRigidity

private lemma two_one_rigidity_transfer (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 1)
    (c : ℤ) (d H K : ℕ) (s : ℕ → ℕ)
    (hd : 0 < d)
    (hs_per : ∀ t, s (t % d) = s t) (hS_eq : ∑ t ∈ range d, s t = d)
    (hstep : ∀ x ≥ H,
      (if x + d < r (x + d) + c.toNat then (1 : ℕ) else 0) +
      (if ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i then 1 else 0) = s (x % d))
    (hUY : ∀ N : ℕ, |(((range N).filter (fun i => i < r i + c.toNat)).card : ℤ) +
      (((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i)).card : ℤ) - N| ≤ K)
    (hMY : ∀ N : ℕ, |(((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ r i + c.toNat = x)).card : ℤ) +
      2 * (((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i)).card : ℤ) - N| ≤ K) :
    let U₀ (i : ℕ) : Prop := i < r i
    let M₀ (x : ℕ) : Prop := ∃ i, U₀ i ∧ r i = x
    let Y₀ (x : ℕ) : Prop := ∃ i, U₀ i ∧ 2 * r i = x + i
    ∃ (K_rig d₀ : ℕ) (μ₀ B_per0 : ℝ), 0 ≤ B_per0 ∧
      (∀ z : ℕ, |(((range z).filter U₀).card : ℤ) + (((range z).filter Y₀).card : ℤ) - z| ≤ K_rig) ∧
      (∀ z : ℕ, |(((range z).filter M₀).card : ℤ) + 2 * (((range z).filter Y₀).card : ℤ) - z| ≤ K_rig) ∧
      (∀ t : ℝ, 0 ≤ t → |Hsum U₀ (t + (d₀ : ℝ)) + Hsum Y₀ t - (t ^ 2 / 2 + μ₀ * t)| ≤ B_per0) := by
  intro U₀ M₀ Y₀
  let C : ℕ := c.toNat
  let U (i : ℕ) : Prop := i < r i + C
  let M (x : ℕ) : Prop := ∃ i, U i ∧ r i + C = x
  let Y (x : ℕ) : Prop := ∃ i, U i ∧ 2 * (r i + C) = x + i
  have hex_col (t : ℕ) : ∃ B : ℕ, ∀ i : ℕ, r i ≤ i → i - r i = t → i < B ∧ r i < B ∧ 2 * r i - i < B := by
    by_cases h : ∃ i : ℕ, r i ≤ i ∧ i - r i = t
    · obtain ⟨i₀, hi0_le, hi0_eq⟩ := h
      refine ⟨max i₀ (max (r i₀) (2 * r i₀ - i₀)) + 1, fun i hle heq => ?_⟩
      have hi_eq : i = i₀ := projection_inj_Y r hr i i₀ (Or.inl (by omega))
      subst hi_eq; omega
    · exact ⟨0, fun i hle heq => False.elim (h ⟨i, hle, heq⟩)⟩
  choose B_col hB_col using hex_col
  let H_fin : ℕ := (range C).sup B_col + 1
  have hU_agree (i : ℕ) (hi : H_fin ≤ i) : U i ↔ U₀ i := by
    dsimp [U, U₀]; constructor
    · intro hlt
      by_contra! hle
      have ht : i - r i < C := by omega
      have hb := (hB_col (i - r i) i hle rfl).1
      have hsup : B_col (i - r i) ≤ (range C).sup B_col := le_sup (f := B_col) (mem_range.mpr ht)
      dsimp [H_fin] at hi; omega
    · intro hlt; omega
  have hM_agree (x : ℕ) (hx : H_fin ≤ x) : M (x + C) ↔ M₀ x := by
    dsimp [M, M₀, U, U₀]; constructor
    · rintro ⟨i, hlt, heq⟩
      refine ⟨i, ?_, by omega⟩
      by_contra! hle
      have ht : i - r i < C := by omega
      have hb := (hB_col (i - r i) i hle rfl).2.1
      have hsup : B_col (i - r i) ≤ (range C).sup B_col := le_sup (f := B_col) (mem_range.mpr ht)
      dsimp [H_fin] at hx; omega
    · rintro ⟨i, hlt, heq⟩; exact ⟨i, by omega, by omega⟩
  have hY_agree (x : ℕ) (hx : H_fin ≤ x) : Y (x + 2 * C) ↔ Y₀ x := by
    dsimp [Y, Y₀, U, U₀]; constructor
    · rintro ⟨i, hlt, heq⟩
      refine ⟨i, ?_, by omega⟩
      by_contra! hle
      have ht : i - r i < C := by omega
      have hb := (hB_col (i - r i) i hle rfl).2.2
      have hsup : B_col (i - r i) ≤ (range C).sup B_col := le_sup (f := B_col) (mem_range.mpr ht)
      have := (hr i).1
      dsimp [H_fin] at hx; omega
    · rintro ⟨i, hlt, heq⟩; exact ⟨i, by omega, by omega⟩
  let K_rig : ℕ := K + 3 * H_fin + 6 * C
  have hUY_rig (z : ℕ) : |(((range z).filter U₀).card : ℤ) + (((range z).filter Y₀).card : ℤ) - z| ≤ K_rig := by
    have h1 := hUY z
    have h2 := card_agree_eventually U U₀ H_fin hU_agree z
    have h3 := card_agree_eventually (fun x => Y (x + 2 * C)) Y₀ H_fin hY_agree z
    have h4 := card_shift_pred Y (2 * C) z
    have h1' : |(((range z).filter U).card : ℤ) + (((range z).filter Y).card : ℤ) - z| ≤ K := by
      simpa [U, Y, C] using h1
    rw [abs_le] at h1' h2 h3 h4 ⊢
    dsimp [K_rig]; constructor <;> omega
  have hMY_rig (z : ℕ) : |(((range z).filter M₀).card : ℤ) + 2 * (((range z).filter Y₀).card : ℤ) - z| ≤ K_rig := by
    have h1 := hMY z
    have h2 := card_agree_eventually (fun x => M (x + C)) M₀ H_fin hM_agree z
    have h3 := card_shift_pred M C z
    have h4 := card_agree_eventually (fun x => Y (x + 2 * C)) Y₀ H_fin hY_agree z
    have h5 := card_shift_pred Y (2 * C) z
    have h1' : |(((range z).filter M).card : ℤ) + 2 * (((range z).filter Y).card : ℤ) - z| ≤ K := by
      simpa [M, Y, U, C] using h1
    rw [abs_le] at h1' h2 h3 h4 h5 ⊢
    dsimp [K_rig]; constructor <;> omega
  obtain ⟨μ, B_per, hBper_nn, hper_UY⟩ := periodic_hinge_sum U Y H d hd s hs_per hS_eq (by simpa [U, Y, C] using hstep)
  obtain ⟨α_U, B_U, hBU_nn, hAU⟩ := Hsum_agree_eventually U U₀ H_fin hU_agree
  obtain ⟨α_Y1, B_Y1, hBY1_nn, hAY1⟩ := Hsum_agree_eventually (fun x => Y (x + 2 * C)) Y₀ H_fin hY_agree
  obtain ⟨α_Y2, B_Y2, hBY2_nn, hAY2⟩ := Hsum_shift_pred Y (2 * C)
  let d₀ : ℕ := d + 2 * C
  let μ₀ : ℝ := μ + 2 * (C : ℝ) - α_U - α_Y1 + α_Y2
  let B_per0 : ℝ := B_per + B_U + B_Y1 + B_Y2 + 2 * (C : ℝ) ^ 2 + |μ| * (2 * (C : ℝ)) + |α_U| * (d₀ : ℝ) + 1
  have hper₀ (t : ℝ) (ht : 0 ≤ t) :
      |Hsum U₀ (t + (d₀ : ℝ)) + Hsum Y₀ t - (t ^ 2 / 2 + μ₀ * t)| ≤ B_per0 := by
    have htC : 0 ≤ t + (2 * C : ℕ) := by positivity
    have h1 := hper_UY (t + ((2 * C : ℕ) : ℝ)) htC
    have h2 := hAU (t + (d₀ : ℝ)) (by positivity)
    have h3 := hAY1 t ht
    have h4 := hAY2 t ht
    have harg : t + ((2 * C : ℕ) : ℝ) + (d : ℝ) = t + (d₀ : ℝ) := by dsimp [d₀]; push_cast; ring
    rw [harg] at h1
    have hquad : (t + ((2 * C : ℕ) : ℝ)) ^ 2 / 2 + μ * (t + ((2 * C : ℕ) : ℝ)) =
        t ^ 2 / 2 + (μ + 2 * (C : ℝ)) * t + (2 * (C : ℝ) ^ 2 + μ * (2 * (C : ℝ))) := by
      push_cast; ring
    rw [hquad] at h1
    have hrew : Hsum U₀ (t + (d₀ : ℝ)) + Hsum Y₀ t - (t ^ 2 / 2 + μ₀ * t) =
        (Hsum U (t + (d₀ : ℝ)) + Hsum Y (t + ((2 * C : ℕ) : ℝ)) -
          (t ^ 2 / 2 + (μ + 2 * (C : ℝ)) * t + (2 * (C : ℝ) ^ 2 + μ * (2 * (C : ℝ))))) -
        (Hsum U (t + (d₀ : ℝ)) - Hsum U₀ (t + (d₀ : ℝ)) - α_U * (t + (d₀ : ℝ))) -
        (Hsum (fun x => Y (x + 2 * C)) t - Hsum Y₀ t - α_Y1 * t) +
        (Hsum (fun x => Y (x + 2 * C)) t - Hsum Y (t + ((2 * C : ℕ) : ℝ)) - α_Y2 * t) +
        (2 * (C : ℝ) ^ 2 + μ * (2 * (C : ℝ)) - α_U * (d₀ : ℝ)) := by
      dsimp [μ₀]; ring
    rw [hrew, abs_le]
    have ha1 := abs_le.mp h1; have ha2 := abs_le.mp h2
    have ha3 := abs_le.mp h3; have ha4 := abs_le.mp h4
    have hμb := abs_le.mp (le_of_eq (show |μ * (2 * (C : ℝ))| = |μ| * (2 * (C : ℝ)) by
      rw [abs_mul, abs_of_nonneg (a := 2 * (C : ℝ)) (by positivity)]))
    have hαb := abs_le.mp (le_of_eq (show |α_U * (d₀ : ℝ)| = |α_U| * (d₀ : ℝ) by
      rw [abs_mul, abs_of_nonneg (a := (d₀ : ℝ)) (Nat.cast_nonneg _)]))
    have hC2 : 0 ≤ (C : ℝ) ^ 2 := sq_nonneg (C : ℝ)
    dsimp [B_per0]
    constructor <;> linarith only [ha1.1, ha1.2, ha2.1, ha2.2, ha3.1, ha3.2, ha4.1, ha4.2, hμb.1, hμb.2, hαb.1, hαb.2, hC2]
  exact ⟨K_rig, d₀, μ₀, B_per0, by dsimp [B_per0]; positivity, hUY_rig, hMY_rig, hper₀⟩

private lemma two_one_rigidity_bootstrap (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 1)
    (c : ℤ) (d H K : ℕ) (s : ℕ → ℕ) (q0 : ℤ)
    (hd : 0 < d) (hq0 : 1 ≤ q0)
    (hs_per : ∀ t, s (t % d) = s t) (hS_eq : ∑ t ∈ range d, s t = d)
    (hstep : ∀ x ≥ H,
      (if x + d < r (x + d) + c.toNat then (1 : ℕ) else 0) +
      (if ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i then 1 else 0) = s (x % d))
    (hUY : ∀ N : ℕ, |(((range N).filter (fun i => i < r i + c.toNat)).card : ℤ) +
      (((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i)).card : ℤ) - N| ≤ K)
    (hMY : ∀ N : ℕ, |(((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ r i + c.toNat = x)).card : ℤ) +
      2 * (((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i)).card : ℤ) - N| ≤ K)
    (hF : ∀ n : ℕ, |((∑ i ∈ range n, if i < r i then
      ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0) : ℤ) - q0 * n| ≤ K) :
    let U₀ (i : ℕ) : Prop := i < r i
    let h₀ (i : ℕ) : ℕ := r i - i
    let M₀ (x : ℕ) : Prop := ∃ i, U₀ i ∧ r i = x
    let Y₀ (x : ℕ) : Prop := ∃ i, U₀ i ∧ 2 * r i = x + i
    ∃ (invJ : ℕ → ℕ) (K_rig : ℕ) (K_A K_B C_e' C_S : ℝ),
      0 ≤ K_A ∧ 0 ≤ K_B ∧ 0 ≤ C_e' ∧ 0 ≤ C_S ∧
      (∀ k, 1 ≤ k → U₀ (invJ k) ∧ h₀ (invJ k) = k) ∧
      (∀ z : ℕ, |(((range z).filter U₀).card : ℤ) + (((range z).filter Y₀).card : ℤ) - z| ≤ K_rig) ∧
      (∀ z : ℕ, |(((range z).filter M₀).card : ℤ) + 2 * (((range z).filter Y₀).card : ℤ) - z| ≤ K_rig) ∧
      (∀ n : ℕ, |(((range n).filter U₀).card : ℝ) - (n : ℝ) / s2| ≤ C_e' * Real.sqrt ((n : ℝ) + 1)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ N : ℕ, max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N →
        (∑ i ∈ (range N).filter U₀, tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ))) ≤ K_A * (t + 1) ∧
        (∑ i ∈ (range N).filter U₀, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) ≤ K_B * (t + 1) ∧
        |(∑ i ∈ (range N).filter U₀, tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ))) +
          (∑ i ∈ (range N).filter U₀, tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (h₀ i : ℝ))) +
          2 * (∑ i ∈ (range N).filter U₀, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) -
          (∑ i ∈ (range N).filter U₀, tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (h₀ i : ℝ))) -
          s2 * ((q0 : ℝ) - 1 / 2) * t| ≤ C_S * Real.sqrt (t + 1)) := by
  intro U₀ h₀ M₀ Y₀
  have hh_pos (i : ℕ) (hi : U₀ i) : 1 ≤ h₀ i := by dsimp [U₀, h₀] at hi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : h₀ i₁ = h₀ i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U₀, h₀] at h1 h2 heq; omega))
  have hinv_ex (k : ℕ) : ∃ i, 1 ≤ k → U₀ i ∧ h₀ i = k := by
    by_cases hk : 1 ≤ k
    · obtain ⟨n, hkn, hV⟩ := nonpositive_one_Y (-(k : ℤ)) (by omega)
      have hkn' : k ≤ n := by have := abs_le.mp hkn; omega
      let i := n - k
      have hi_le : i ≤ 2 * n := by dsimp [i]; omega
      have ha_eq : a (n * n + i) = 1 := by
        unfold V at hV
        have heq : ((n : ℤ) ^ 2 + (n : ℤ) + -(k : ℤ)).toNat = n * n + i := by
          dsimp [i]; rw [sq]; omega
        rwa [heq] at hV
      have hr_eq : r i = n := actual_left_injective (hr i).1 hi_le ((hr i).2.trans ha_eq.symm)
      exact ⟨i, fun _ => ⟨by dsimp [U₀]; omega, by dsimp [h₀]; omega⟩⟩
    · exact ⟨0, fun h => False.elim (hk h)⟩
  choose invJ hinvJ using hinv_ex
  have hM_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : i₁ + h₀ i₁ = i₂ + h₀ i₂) : i₁ = i₂ :=
    row_inj_Y r hr (by dsimp [U₀, h₀] at h1 h2 heq; omega)
  have hM_iff (x : ℕ) : M₀ x ↔ ∃ i, U₀ i ∧ i + h₀ i = x := by
    dsimp [M₀, U₀, h₀]; constructor <;> rintro ⟨i, h1, h2⟩ <;> exact ⟨i, h1, by omega⟩
  have hY_inj (i₁ i₂ : ℕ) (h1 : U₀ i₁) (h2 : U₀ i₂) (heq : i₁ + 2 * h₀ i₁ = i₂ + 2 * h₀ i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inr (by dsimp [U₀, h₀] at h1 h2 heq; omega))
  have hY_iff (x : ℕ) : Y₀ x ↔ ∃ i, U₀ i ∧ i + 2 * h₀ i = x := by
    dsimp [Y₀, U₀, h₀]; constructor <;> rintro ⟨i, h1, h2⟩ <;> exact ⟨i, h1, by omega⟩
  obtain ⟨K_rig, d₀, μ₀, B_per0, hBper0_nn, hUY_rig, hMY_rig, hper₀⟩ :=
    two_one_rigidity_transfer r hr c d H K s hd hs_per hS_eq hstep hUY hMY
  have hflux₀ (t : ℝ) (ht : 0 ≤ t) :
      |Hsum U₀ t - Hsum M₀ t - Hsum Y₀ t - (q0 : ℝ) * t| ≤ (K : ℝ) := by
    let n := ⌊t⌋₊
    let θ := t - (n : ℝ)
    have hθ0 : 0 ≤ θ := by dsimp [θ, n]; linarith [Nat.floor_le ht]
    have hθ1 : 0 ≤ 1 - θ := by dsimp [θ, n]; linarith [Nat.lt_floor_add_one t]
    have hU := Hsum_linear_interp U₀ ht
    have hM := Hsum_linear_interp M₀ ht
    have hY := Hsum_linear_interp Y₀ ht
    have hEn := flux_eq_Hsum_diff r hr n
    have hEn1 := flux_eq_Hsum_diff r hr (n + 1)
    have hFn : |(Hsum U₀ (n : ℝ) - Hsum M₀ (n : ℝ) - Hsum Y₀ (n : ℝ)) - (q0 : ℝ) * (n : ℝ)| ≤ (K : ℝ) := by
      rw [hEn]; exact_mod_cast hF n
    have hFn1 : |(Hsum U₀ ((n + 1 : ℕ) : ℝ) - Hsum M₀ ((n + 1 : ℕ) : ℝ) - Hsum Y₀ ((n + 1 : ℕ) : ℝ)) -
        (q0 : ℝ) * ((n + 1 : ℕ) : ℝ)| ≤ (K : ℝ) := by
      rw [hEn1]; exact_mod_cast hF (n + 1)
    have hrew : Hsum U₀ t - Hsum M₀ t - Hsum Y₀ t - (q0 : ℝ) * t =
        (1 - θ) * ((Hsum U₀ (n : ℝ) - Hsum M₀ (n : ℝ) - Hsum Y₀ (n : ℝ)) - (q0 : ℝ) * (n : ℝ)) +
        θ * ((Hsum U₀ ((n + 1 : ℕ) : ℝ) - Hsum M₀ ((n + 1 : ℕ) : ℝ) - Hsum Y₀ ((n + 1 : ℕ) : ℝ)) -
          (q0 : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      rw [hU, hM, hY]; dsimp [θ]; push_cast; ring
    rw [hrew, abs_le]
    have ha := abs_le.mp hFn; have hb := abs_le.mp hFn1
    constructor <;> nlinarith
  let CA (t : ℝ) : ℝ :=
    if 0 ≤ t then
      ∑ i ∈ (range (max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1))).filter U₀,
        tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ))
    else 0
  let CB (t : ℝ) : ℝ :=
    if 0 ≤ t then
      ∑ i ∈ (range (max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1))).filter U₀,
        tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))
    else 0
  have hCA_nn (t : ℝ) : 0 ≤ CA t := by
    dsimp [CA]; split_ifs
    · exact sum_nonneg (fun _ _ => tri_nonneg _ _)
    · exact le_rfl
  have hCB_nn (t : ℝ) : 0 ≤ CB t := by
    dsimp [CB]; split_ifs
    · exact sum_nonneg (fun _ _ => tri_nonneg _ _)
    · exact le_rfl
  have hCA_id (t : ℝ) (ht : 0 ≤ t) : CA t = Hsum U₀ (v0 * t) + FJ (u0 * t) - Hsum M₀ t := by
    dsimp [CA]; rw [if_pos ht]
    exact CA_sum_identity U₀ M₀ h₀ invJ hh_pos hh_inj hinvJ hM_inj hM_iff ht le_rfl
  have hCB_id (t : ℝ) (ht : 0 ≤ t) : CB t = Hsum U₀ (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y₀ t := by
    dsimp [CB]; rw [if_pos ht]
    exact CB_sum_identity U₀ Y₀ h₀ invJ hh_pos hh_inj hinvJ hY_inj hY_iff ht le_rfl
  obtain ⟨K_A, K_B, _K_D, C_e, C_S, hKA_nn, hKB_nn, _hKD_nn, hCe_nn, hCS_nn, hboot_S, hboot_D⟩ :=
    bootstrap_analytic_core U₀ M₀ Y₀ CA CB d₀ q0 hq0 (K : ℝ) μ₀ B_per0 (Nat.cast_nonneg K)
      hBper0_nn hCA_nn hCB_nn hCA_id hCB_id hflux₀ hper₀
  have hCA_eq_any (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
      (∑ i ∈ (range N).filter U₀, tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ))) = CA t := by
    rw [hCA_id t ht]; exact CA_sum_identity U₀ M₀ h₀ invJ hh_pos hh_inj hinvJ hM_inj hM_iff ht hN
  have hCB_eq_any (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
      (∑ i ∈ (range N).filter U₀, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) = CB t := by
    rw [hCB_id t ht]; exact CB_sum_identity U₀ Y₀ h₀ invJ hh_pos hh_inj hinvJ hY_inj hY_iff ht hN
  have hS_bd (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
      (∑ i ∈ (range N).filter U₀, tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ))) ≤ K_A * (t + 1) ∧
      (∑ i ∈ (range N).filter U₀, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) ≤ K_B * (t + 1) ∧
      |(∑ i ∈ (range N).filter U₀, tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ))) +
        (∑ i ∈ (range N).filter U₀, tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (h₀ i : ℝ))) +
        2 * (∑ i ∈ (range N).filter U₀, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h₀ i : ℝ))) -
        (∑ i ∈ (range N).filter U₀, tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (h₀ i : ℝ))) -
        s2 * ((q0 : ℝ) - 1 / 2) * t| ≤ C_S * Real.sqrt (t + 1) := by
    have hu_t : 0 ≤ u0 * t := mul_nonneg u0_pos.le ht
    have hv_t : 0 ≤ v0 * t := mul_nonneg v0_pos.le ht
    have hfl_u : ⌊u0 * t⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono (mul_le_of_le_one_left ht u0_lt_one.le)
    have hfl_v : ⌊v0 * t⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono (mul_le_of_le_one_left ht v0_lt_one.le)
    have hNu : max (⌊u0 * t⌋₊ + 1) ((Icc 1 (⌊u0 * t⌋₊ + 1)).sup invJ + 1) ≤ N := by
      have hs := Finset.sup_mono (f := invJ) (Icc_subset_Icc_right (a := 1) (by omega : ⌊u0 * t⌋₊ + 1 ≤ ⌊t⌋₊ + 1))
      exact le_trans (max_le (le_trans (by omega) (le_max_left _ _)) (le_trans (by omega) (le_max_right _ _))) hN
    have hNv : max (⌊v0 * t⌋₊ + 1) ((Icc 1 (⌊v0 * t⌋₊ + 1)).sup invJ + 1) ≤ N := by
      have hs := Finset.sup_mono (f := invJ) (Icc_subset_Icc_right (a := 1) (by omega : ⌊v0 * t⌋₊ + 1 ≤ ⌊t⌋₊ + 1))
      exact le_trans (max_le (le_trans (by omega) (le_max_left _ _)) (le_trans (by omega) (le_max_right _ _))) hN
    rw [hCA_eq_any t ht N hN, hCB_eq_any t ht N hN, hCA_eq_any (u0 * t) hu_t N hNu, hCB_eq_any (v0 * t) hv_t N hNv]
    exact hboot_S t ht
  have hdiscrU (n : ℕ) : |(((range n).filter U₀).card : ℝ) - (n : ℝ) / s2| ≤ (C_e + 2) * Real.sqrt ((n : ℝ) + 1) := by
    have h1 := (hboot_D (n : ℝ) (Nat.cast_nonneg n)).2
    rw [Nat.floor_natCast] at h1
    have hcard : (((range (n + 1)).filter U₀).card : ℝ) =
        (((range n).filter U₀).card : ℝ) + (if U₀ n then (1 : ℝ) else 0) := by
      rw [range_add_one, filter_insert]; split_ifs
      · rw [card_insert_of_notMem (by simp)]; push_cast; ring
      · simp
    rw [hcard] at h1
    have hrt1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hab := abs_le.mp h1
    rw [abs_le]
    split_ifs at hab <;> constructor <;> nlinarith [hrt1]
  exact ⟨invJ, K_rig, K_A, K_B, C_e + 2, C_S, hKA_nn, hKB_nn, by linarith, hCS_nn,
    hinvJ, hUY_rig, hMY_rig, hdiscrU, hS_bd⟩

/-- **UNCONDITIONAL `v = 1` CLOSURE FOR `H2R2.H1`**:
Any `v = 1` ray function `r` satisfying the residue-rigidity bundle of `R1.H2.R2.H1`
(at any positive cut `c ≥ 1`) is unconditionally impossible, with zero extra hypotheses. -/
theorem two_one_from_rigidity (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 1)
    (c : ℤ) (_hc1 : 1 ≤ c) (d H K : ℕ) (s : ℕ → ℕ) (q0 : ℤ)
    (hd : 0 < d) (hq0 : 1 ≤ q0)
    (hs_per : ∀ t, s (t % d) = s t) (hS_eq : ∑ t ∈ range d, s t = d)
    (hstep : ∀ x ≥ H,
      (if x + d < r (x + d) + c.toNat then (1 : ℕ) else 0) +
      (if ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i then 1 else 0) = s (x % d))
    (hUY : ∀ N : ℕ, |(((range N).filter (fun i => i < r i + c.toNat)).card : ℤ) +
      (((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i)).card : ℤ) - N| ≤ K)
    (hMY : ∀ N : ℕ, |(((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ r i + c.toNat = x)).card : ℤ) +
      2 * (((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i)).card : ℤ) - N| ≤ K)
    (hF : ∀ n : ℕ, |((∑ i ∈ range n, if i < r i then
      ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0) : ℤ) - q0 * n| ≤ K) :
    False := by
  let U₀ (i : ℕ) : Prop := i < r i
  let h₀ (i : ℕ) : ℕ := r i - i
  let M₀ (x : ℕ) : Prop := ∃ i, U₀ i ∧ r i = x
  let Y₀ (x : ℕ) : Prop := ∃ i, U₀ i ∧ 2 * r i = x + i
  obtain ⟨invJ, K_rig, K_A, K_B, C_e', C_S, hKA_nn, _hKB_nn, hCe'_nn, hCS_nn,
      hinvJ, hUY_rig, hMY_rig, hdiscrU, hS_bd⟩ :=
    two_one_rigidity_bootstrap r hr c d H K s q0 hd hq0 hs_per hS_eq hstep hUY hMY hF
  obtain ⟨x, hx_mono, hx_U, hx_surj, _hUcnt_x, hx_approx⟩ := two_one_enum U₀ C_e' hCe'_nn hdiscrU
  let C_x : ℝ := s2 * C_e' * (2 + 2 * C_e')
  have hCx_nn : 0 ≤ C_x := by dsimp [C_x]; have := s2_pos; positivity
  have hCA_bd (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
      (∑ i ∈ (range N).filter U₀, tri (v0 * t - (i : ℝ)) (u0 * t - (h₀ i : ℝ))) ≤ K_A * (t + 1) :=
    (hS_bd t ht N hN).1
  have hholes := two_one_holes_bound U₀ h₀ invJ x K_A C_x hKA_nn hinvJ hx_mono hx_surj hx_approx hCA_bd
  have hx_U0 : ∀ k, x k < r (x k) + 0 := fun k => by simpa [U₀] using hx_U k
  have hx_surj0 : ∀ i, i < r i + 0 → ∃ k, x k = i := fun i hi => hx_surj i (by simpa [U₀] using hi)
  have hinvJ0 : ∀ k, 1 ≤ k → invJ k < r (invJ k) + 0 ∧ r (invJ k) + 0 - invJ k = k := fun k hk => by
    simpa [U₀, h₀] using hinvJ k hk
  obtain ⟨C_2, hC2_pos, hj_ub⟩ := two_one_j_upper r hr 0 x K_A C_x hKA_nn hCx_nn hx_mono hx_U0 hx_surj0 hholes
  let H_10 : ℕ := ⌈(4 * K_A / u0 + 4 * K_A) / (1 / 10 : ℝ)⌉₊
  let H_4 : ℕ := ⌈(4 * K_A / u0 + 4 * K_A) / (1 / 4 : ℝ)⌉₊
  let X_pos : ℕ := (Icc 1 0).sup invJ
  let K_pos : ℝ := ((0 : ℕ) : ℝ) * (X_pos : ℝ) * ((X_pos : ℝ) + 1)
  have hKpos_nn : 0 ≤ K_pos := by dsimp [K_pos]; positivity
  let N₀ : ℕ := max 1000
    (⌈(100 * (C_x + C_2 + 10)) ^ 2 + 100 * (H_10 : ℝ) + 100 * (H_4 : ℝ) + 100⌉₊ + 10)
  have hN0_props := two_one_N0_props x C_x C_2 H_10 H_4 hCx_nn hC2_pos hx_approx
  let C_lin : ℝ := 500 + 2 * K_pos + 100 * (K_rig : ℝ) ^ 2 + 50 * ((H_10 : ℝ) + 4) ^ 2
  have hClin_pos : 0 < C_lin := by dsimp [C_lin]; positivity
  have hmain_energy (N : ℕ) (hN : N₀ ≤ N) :
      let jx : Fin N → ℕ := fun a => r (x a.val) + 0 - x a.val
      let R_N : Equiv.Perm (Fin N) := (Tuple.sort jx).symm
      let InvN : ℕ := ∑ a : Fin N, ∑ b : Fin N, if a < b ∧ R_N b < R_N a then 1 else 0
      W_discr s2 (fun a : Fin N => (x a.val : ℝ)) ≤ 3 * C_lin * (N : ℝ) ∧
      (InvN : ℝ) ≤ C_lin * (N : ℝ) := by
    intro jx R_N InvN
    have hN1000 : 1000 ≤ N := le_trans (le_max_left _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    obtain ⟨hN_10, _, hx_ub, hcomb_rt, hH10_sm, _⟩ := hN0_props N hN
    have hHoles10 : ((Icc 1 ⌊(1 - (1 / 10 : ℝ)) * (N : ℝ)⌋₊).filter (fun h => ∀ a : Fin N, jx a ≠ h)).card ≤ H_10 := by
      have h1 := hholes N (1 / 10) (by omega) (by norm_num) (by norm_num) hN_10
      exact_mod_cast (h1.trans (Nat.le_ceil _))
    have hW_key := two_one_W_key_bound r hr 0 invJ x hx_mono hx_U0 hx_surj0 hinvJ0 N
    obtain ⟨hM'_ub, hW0_ub⟩ := two_one_W0_ub U₀ x hx_mono hx_U hx_surj N hN1000 hx_ub
    let M' : ℕ := max (x (N - 1)) ⌈s2 * (N : ℝ)⌉₊
    have hW1_lb := two_one_W1_lb r hr 0 invJ x C_x C_2 hCx_nn hC2_pos hx_mono hx_U0 hx_surj0 hinvJ0
      hx_approx hj_ub N M' H_10 hN1000 hM'_ub hN_10 hcomb_rt hH10_sm hHoles10
    have habs_3 := two_one_I1_ge_3I0 U₀ M₀ Y₀ K_rig hUY_rig hMY_rig (M' + 1)
    have hM1 : ((M' + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have hN1000R : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
      push_cast; linarith [hM'_ub, hN1000R]
    have hI0_nn : 0 ≤ ∑ z ∈ range (M' + 1), ((((range z).filter U₀).card : ℝ) - (z : ℝ) / s2) ^ 2 :=
      sum_nonneg (fun _ _ => sq_nonneg _)
    have hInv_nn : (0 : ℝ) ≤ (InvN : ℝ) := Nat.cast_nonneg _
    have hW1_lb' : (81 / 100 : ℝ) * (∑ z ∈ range (M' + 1), ((((range z).filter M₀).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2) -
        (17 * ((H_10 : ℝ) + 4) ^ 2 + 10) * (N : ℝ) ≤
        W_discr (s2 + 1) (fun a : Fin N => (x a.val : ℝ) + ((R_N a).val : ℝ) + 1 / 2) := by
      have hMeq (z : ℕ) : (range z).filter (fun t => ∃ i, i < r i + 0 ∧ r i + 0 = t) = (range z).filter M₀ := by
        ext t; simp [M₀, U₀]
      simpa only [hMeq] using hW1_lb
    exact two_one_absorb_energy
      (W_discr s2 (fun a : Fin N => (x a.val : ℝ)))
      (W_discr (s2 + 1) (fun a : Fin N => (x a.val : ℝ) + ((R_N a).val : ℝ) + 1 / 2))
      (∑ z ∈ range (M' + 1), ((((range z).filter U₀).card : ℝ) - (z : ℝ) / s2) ^ 2)
      (∑ z ∈ range (M' + 1), ((((range z).filter M₀).card : ℝ) - (z : ℝ) / (s2 + 1)) ^ 2)
      (InvN : ℝ) (N : ℝ) K_pos (K_rig : ℝ) (H_10 : ℝ) ((M' + 1 : ℕ) : ℝ)
      hI0_nn hInv_nn hN_pos hKpos_nn hW_key hW0_ub hW1_lb' habs_3 hM1 hN1R
  obtain ⟨c₁, T₀, hc₁, hlog_lb⟩ := l1_log_lower_from_bootstrap U₀ h₀ invJ q0 K_A K_B C_S hq0 hKA_nn hCS_nn hS_bd
  let B_dev : ℝ := 10 * (Real.sqrt (3 * s2 * C_lin) + 2 + (H_4 : ℝ) + 4 * C_lin)
  have hBdev_nn : 0 ≤ B_dev := by dsimp [B_dev]; positivity
  let L₁ : ℕ := ⌈(1 + B_dev) ^ 2 / c₁⌉₊ + 1
  let T : ℕ := max (max T₀ (2 ^ L₁)) (max N₀ 1000)
  have hT_ge0 : T₀ ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT_ge2 : 2 ^ L₁ ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT_geN0 : N₀ ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 1 ≤ T := le_trans (Nat.one_le_pow L₁ 2 (by norm_num)) hT_ge2
    exact_mod_cast this
  let N : ℕ := ((range (10 * T)).filter U₀).card
  have hN_ge_N0 : N₀ ≤ N := by
    have hdis := hdiscrU (10 * T)
    have h1 := (abs_le.mp hdis).1
    obtain ⟨hN_10, _, _, _, _, _⟩ := hN0_props T hT_geN0
    have hCe_le : C_e' * Real.sqrt (((10 * T : ℕ) : ℝ) + 1) ≤ (T : ℝ) := by
      have hCx_ge : 2 * C_e' ≤ C_x := by
        dsimp [C_x]
        have h1' : 2 * C_e' ≤ 2 * s2 * C_e' := by nlinarith only [s2_gt, hCe'_nn]
        have h2' : 0 ≤ 2 * s2 * C_e' ^ 2 := by have := s2_pos; positivity
        linarith only [h1', h2']
      have hrt10 : Real.sqrt (((10 * T : ℕ) : ℝ) + 1) ≤ 4 * Real.sqrt ((T : ℝ) + 1) := by
        have hsq : ((10 * T : ℕ) : ℝ) + 1 ≤ 16 * ((T : ℝ) + 1) := by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) T]
        have hle := Real.sqrt_le_sqrt hsq
        have h16 : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), h16] at hle
        exact hle
      have h1' : C_e' * Real.sqrt (((10 * T : ℕ) : ℝ) + 1) ≤ 4 * C_e' * Real.sqrt ((T : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_left hrt10 hCe'_nn
        linarith only [this]
      have h2' : 2 * C_e' * Real.sqrt ((T : ℝ) + 1) ≤ C_x * Real.sqrt ((T : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hCx_ge (Real.sqrt_nonneg _)
      have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
      nlinarith only [hN_10, h1', h2', s2_lt, hTnn]
    have hN_R : (T : ℝ) ≤ (N : ℝ) := by
      dsimp [N]
      have h10s : (6 : ℝ) * (T : ℝ) ≤ ((10 * T : ℕ) : ℝ) / s2 := by
        rw [le_div_iff₀ s2_pos]; push_cast; nlinarith only [s2_lt, Nat.cast_nonneg (α := ℝ) T]
      linarith only [h1, hCe_le, h10s]
    exact le_trans hT_geN0 (by exact_mod_cast hN_R)
  have hN_le_10T : N ≤ 10 * T :=
    (card_le_card (filter_subset _ _)).trans (by rw [card_range])
  have hset_eq : (range (10 * T)).filter U₀ = (univ : Finset (Fin N)).image (fun a => x a.val) := by
    ext i; simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · intro ⟨hi, hUi⟩
      obtain ⟨k, rfl⟩ := hx_surj i hUi
      have hkN : k < N := by
        have hsub : (range (k + 1)).image x ⊆ (range (10 * T)).filter U₀ := by
          intro y hy; obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
          have ha' : a < k + 1 := mem_range.mp ha
          exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (hx_mono.monotone (by omega)) hi), hx_U a⟩
        have hc := card_le_card hsub
        rw [card_image_of_injective _ hx_mono.injective, card_range] at hc
        dsimp [N]; omega
      exact ⟨⟨k, hkN⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      refine ⟨?_, hx_U a.val⟩
      by_contra! hge
      have hsub : (range (10 * T)).filter U₀ ⊆ (range a.val).image x := by
        intro y hy
        obtain ⟨k, rfl⟩ := hx_surj y (mem_filter.mp hy).2
        have h1 : x k < x a.val := lt_of_lt_of_le (mem_range.mp (mem_filter.mp hy).1) hge
        exact mem_image.mpr ⟨k, mem_range.mpr (hx_mono.lt_iff_lt.mp h1), rfl⟩
      have hc := card_le_card hsub
      rw [card_image_of_injective _ hx_mono.injective, card_range] at hc
      have := a.isLt; dsimp [N] at this; omega
  obtain ⟨_, hN2_4, _, _, _, _⟩ := hN0_props (2 * N) (by omega)
  obtain ⟨_, _, _, _, _, hC2_N⟩ := hN0_props N hN_ge_N0
  have hHoles4_le : ((Icc 1 ⌊(1 - (1 / 4 : ℝ)) * ((2 * N : ℕ) : ℝ)⌋₊).filter
      (fun h => ∀ a : Fin (2 * N), r (x a.val) + 0 - x a.val ≠ h)).card ≤ H_4 := by
    have h1 := hholes (2 * N) (1 / 4) (by have : 1000 ≤ N := le_trans (le_max_left _ _) hN_ge_N0; omega)
      (by norm_num) (by norm_num) hN2_4
    exact_mod_cast (h1.trans (Nat.le_ceil _))
  have hl1 := two_one_l1_from_energy r hr 0 x C_2 C_lin H_4 N hC2_pos hClin_pos hx_mono hx_U0 hj_ub hC2_N
    hHoles4_le (hmain_energy N hN_ge_N0).1 (hmain_energy (2 * N) (by omega)).2
  have hl1_T : ∑ i ∈ (range (10 * T)).filter U₀, |(h₀ i : ℝ) - (i : ℝ) / s2| ≤ B_dev * (T : ℝ) := by
    rw [hset_eq, sum_image (fun a₁ _ a₂ _ h => Fin.ext (hx_mono.injective h))]
    have hNR : (N : ℝ) ≤ 10 * (T : ℝ) := by exact_mod_cast hN_le_10T
    have hcoef_nn : 0 ≤ Real.sqrt (3 * s2 * C_lin) + 2 + (H_4 : ℝ) + 4 * C_lin := by positivity
    dsimp [B_dev, h₀]
    simp only [add_zero] at hl1
    nlinarith only [hl1, hNR, hcoef_nn]
  have hlogT := hlog_lb T hT_ge0
  have hL_ge : L₁ ≤ Nat.log 2 T := by
    have h2 : 1 < (2 : ℕ) := by norm_num
    have h := Nat.log_mono_right (b := 2) hT_ge2
    rwa [Nat.log_pow h2] at h
  have hdiv : (∑ i ∈ (range (10 * T)).filter U₀, |(h₀ i : ℝ) - (i : ℝ) / s2|) / (T : ℝ) ≤ B_dev :=
    (div_le_iff₀ hT_pos).mpr hl1_T
  have hE_le : (1 + (∑ i ∈ (range (10 * T)).filter U₀, |(h₀ i : ℝ) - (i : ℝ) / s2|) / (T : ℝ)) ^ 2 ≤
      (1 + B_dev) ^ 2 := by
    have hnn : 0 ≤ (∑ i ∈ (range (10 * T)).filter U₀, |(h₀ i : ℝ) - (i : ℝ) / s2|) / (T : ℝ) :=
      div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) hT_pos.le
    exact sq_le_sq' (by linarith) (by linarith)
  have hbig : (1 + B_dev) ^ 2 < c₁ * (Nat.log 2 T : ℝ) := by
    have h1 : (1 + B_dev) ^ 2 / c₁ < (L₁ : ℝ) := by
      have hceil := Nat.le_ceil ((1 + B_dev) ^ 2 / c₁)
      dsimp [L₁]; push_cast; linarith
    have h2 : (L₁ : ℝ) ≤ (Nat.log 2 T : ℝ) := by exact_mod_cast hL_ge
    linarith [(div_lt_iff₀ hc₁).mp (lt_of_lt_of_le h1 h2)]
  linarith

end Sec_TwoOneRigidity


section Sec_H2R2H1Unified

/-- Hypothesis 1 (Shift-Free One-Sided Logarithmic Early Bound for `v >= 2`, `a = 1`, >8x weaker than `LRC07`):
For every `v >= 2` whose smaller values `w < v` cover every column (`v = 1` is unconditionally closed
by `two_one_from_rigidity`), there exist `g₀ : ℕ` and `C : ℝ` such that for every negative column `-g`
with `g >= g₀` and `g >= 2`, whenever `V n (-g) = v` (with `g <= n`), the left-diagonal coordinate
`n - g` satisfies `Real.sqrt 2 * g - (n - g) <= Real.log g + C`. -/
def H1 : Prop :=
  ∀ v : ℕ, 2 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∃ (g₀ : ℕ) (C : ℝ), ∀ g : ℕ, g₀ ≤ g → 2 ≤ g → ∀ n : ℕ, g ≤ n → V n (-(g : ℤ)) = v →
    Real.sqrt 2 * (g : ℝ) - ((n - g : ℕ) : ℝ) ≤ Real.log (g : ℝ) + C

/-- Hypothesis 2 (Constant-Free Shift-Free Late `L¹` Harmonic Bound + Upper Slope `√2` for `v >= 2`):
For every `v >= 2` whose smaller values `w < v` cover every column (`v = 1` is unconditionally closed
by `two_one_from_rigidity`), for every `g₀ : ℕ` and every negative-column position sequence `x : ℕ → ℕ`
with `V (x g + g) (-g) = v` for all `g >= g₀`:
1. there exists an arbitrary constant `B : ℝ` (no fixed numerical threshold) such that along
   arbitrarily large `M`, `∑_{g ∈ Icc g₀ M} max 0 (x g - √2 g) / g ≤ B * log M`, AND
2. asymptotically `∀ δ > 0, ∃ g₁, ∀ g ≥ g₁, x g ≤ (1 + δ) * √2 * g`. -/
def H2 : Prop :=
  ∀ v : ℕ, 2 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ g₀ : ℕ, ∀ x : ℕ → ℕ, (∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v) →
  (∃ B : ℝ, ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
    (∑ g ∈ Icc g₀ M, max 0 ((x g : ℝ) - Real.sqrt 2 * (g : ℝ)) / (g : ℝ)) ≤
      B * Real.log (M : ℝ)) ∧
  (∀ δ : ℝ, 0 < δ → ∃ g₁ : ℕ, ∀ g : ℕ, g₁ ≤ g →
    (x g : ℝ) ≤ (1 + δ) * Real.sqrt 2 * (g : ℝ))

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R2.H1 := by
  intro h₁ h₂ v hv1 ih c e _hce hc1 _he2 r hr
  dsimp only
  rintro ⟨H, K, s, q0, hd, hq0, _, hs_per, hS_eq, _, _, _, _, _, _, _, hstep, hUY, hMY, hTF, _⟩
  by_cases hv_one : v = 1
  · subst hv_one
    have hc1' : 1 ≤ c := hc1 rfl
    have hJ0 : (-c).toNat = 0 := by omega
    have hstep' : ∀ x ≥ H,
        (if x + (e - c).toNat < r (x + (e - c).toNat) + c.toNat then (1 : ℕ) else 0) +
        (if ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i then 1 else 0) =
        s (x % (e - c).toNat) := by
      intro x hx
      simpa [hJ0] using hstep x hx
    have hUY' : ∀ N : ℕ, |(((range N).filter (fun i => i < r i + c.toNat)).card : ℤ) +
        (((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i)).card : ℤ) - N| ≤ K := by
      intro N
      simpa [hJ0] using hUY N
    have hMY' : ∀ N : ℕ, |(((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ r i + c.toNat = x)).card : ℤ) +
        2 * (((range N).filter (fun x => ∃ i, i < r i + c.toNat ∧ 2 * (r i + c.toNat) = x + i)).card : ℤ) - N| ≤ K := by
      intro N
      simpa [hJ0] using hMY N
    exact two_one_from_rigidity r hr c hc1' (e - c).toNat H K s q0 hd hq0 hs_per hS_eq
      hstep' hUY' hMY' (fun n => (hTF n).2)
  · have hv2 : 2 ≤ v := by omega
    obtain ⟨g₁, C_raw, hearly_raw⟩ := h₁ v hv2 ih
    let C_e : ℝ := max 0 C_raw
    have hCe_nn : 0 ≤ C_e := le_max_left 0 C_raw
    by_cases hneg : ∃ t : ℤ, t < 0 ∧ ¬ ∃ n : ℕ, |t| ≤ n ∧ V n t = v
    · obtain ⟨t₀, _, ht₀_miss⟩ := hneg
      obtain ⟨c0, d0, hpartial⟩ := all_but_two_Y v
      have hleast : ∃ c_min : ℤ, (¬ ∃ n : ℕ, |c_min| ≤ n ∧ V n c_min = v) ∧
          (∀ t : ℤ, t < c_min → ∃ n : ℕ, |t| ≤ n ∧ V n t = v) := by
        by_cases hm_c0 : ∃ n : ℕ, |c0| ≤ n ∧ V n c0 = v
        · have ht_d0 : t₀ = d0 := by
            by_contra hne
            have hne_c0 : t₀ ≠ c0 := fun h => ht₀_miss (h ▸ hm_c0)
            exact ht₀_miss (hpartial t₀ hne_c0 hne)
          subst ht_d0
          refine ⟨t₀, ht₀_miss, fun t ht => ?_⟩
          by_cases htc0 : t = c0
          · exact htc0 ▸ hm_c0
          · exact hpartial t htc0 ht.ne
        · by_cases hm_d0 : ∃ n : ℕ, |d0| ≤ n ∧ V n d0 = v
          · refine ⟨c0, hm_c0, fun t ht => ?_⟩
            by_cases htd0 : t = d0
            · exact htd0 ▸ hm_d0
            · exact hpartial t ht.ne htd0
          · by_cases hle : c0 ≤ d0
            · refine ⟨c0, hm_c0, fun t ht => hpartial t ht.ne (by omega)⟩
            · refine ⟨d0, hm_d0, fun t ht => hpartial t (by omega) ht.ne⟩
      obtain ⟨c_min, mc_min, hleft⟩ := hleast
      let g₀ : ℕ := max g₁ ((-c_min).toNat + 1)
      have hx_ex (g : ℕ) : ∃ x : ℕ, g₀ ≤ g → V (x + g) (-(g : ℤ)) = v := by
        by_cases hg : g₀ ≤ g
        · have hlt_c : -(g : ℤ) < c_min := by dsimp [g₀] at hg; omega
          obtain ⟨n, hle, hV⟩ := hleft (-(g : ℤ)) hlt_c
          have hg_le_n : g ≤ n := by have habs := abs_le.mp hle; omega
          refine ⟨n - g, fun _ => ?_⟩
          rwa [Nat.sub_add_cancel hg_le_n]
        · exact ⟨0, fun h => False.elim (hg h)⟩
      choose x hx using hx_ex
      have hearly_x (g : ℕ) (hg0 : g₀ ≤ g) (hg2 : 2 ≤ g) :
          s2 * (g : ℝ) - (x g : ℝ) ≤ Real.log (g : ℝ) + C_e := by
        have hg1 : g₁ ≤ g := le_trans (le_max_left _ _) hg0
        have h1 := hearly_raw g hg1 hg2 (x g + g) (by omega) (hx g hg0)
        rw [Nat.add_sub_cancel] at h1
        have hCe : C_raw ≤ C_e := le_max_right 0 C_raw
        dsimp [s2]; linarith
      obtain ⟨⟨B, hlate_l1⟩, hupper_all⟩ := h₂ v hv2 ih g₀ x hx
      exact least_omission_shift_free_l1_refuted r hr c_min mc_min hleft g₀ x hx C_e hCe_nn
        hearly_x B hlate_l1 hupper_all
    · push Not at hneg
      have hcov_neg : ∀ g : ℕ, 1 ≤ g → ∃ n : ℕ, g ≤ n ∧ V n (-(g : ℤ)) = v := by
        intro g hg
        obtain ⟨n, hle, hV⟩ := hneg (-(g : ℤ)) (by omega)
        have hgn : g ≤ n := by have := abs_le.mp hle; omega
        exact ⟨n, hgn, hV⟩
      let g₀ : ℕ := max g₁ 1
      have hx_ex (g : ℕ) : ∃ x : ℕ, g₀ ≤ g → V (x + g) (-(g : ℤ)) = v := by
        by_cases hg : g₀ ≤ g
        · obtain ⟨n, hgn, hV⟩ := hcov_neg g (le_trans (le_max_right _ _) hg)
          refine ⟨n - g, fun _ => ?_⟩
          rwa [Nat.sub_add_cancel hgn]
        · exact ⟨0, fun h => False.elim (hg h)⟩
      choose x hx using hx_ex
      have hearly_x (g : ℕ) (hg0 : g₀ ≤ g) (hg2 : 2 ≤ g) :
          s2 * (g : ℝ) - (x g : ℝ) ≤ Real.log (g : ℝ) + C_e := by
        have hg1 : g₁ ≤ g := le_trans (le_max_left _ _) hg0
        have h1 := hearly_raw g hg1 hg2 (x g + g) (by omega) (hx g hg0)
        rw [Nat.add_sub_cancel] at h1
        have hCe : C_raw ≤ C_e := le_max_right 0 C_raw
        dsimp [s2]; linarith
      obtain ⟨⟨B, hlate_l1⟩, hupper_all⟩ := h₂ v hv2 ih g₀ x hx
      refine flux_slope_ge_one_shift_free_l1_refuted r hr hcov_neg (1000 * K + 1) ?_ g₀ x hx
        C_e hCe_nn hearly_x B hlate_l1 hupper_all
      intro n hn
      have hFn : ((q0 : ℝ) * (n : ℝ) - (K : ℝ)) ≤
          ((∑ i ∈ range n, if i < r i then
            ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0 : ℤ) : ℝ) := by
        have h1 := (abs_le.mp (hTF n).2).1
        have h1R : -((K : ℝ)) ≤ ((∑ i ∈ range n, if i < r i then
            ((n - i : ℕ) : ℤ) - ((n - r i : ℕ) : ℤ) - ((n - (2 * r i - i) : ℕ) : ℤ) else 0 : ℤ) : ℝ) -
            (q0 : ℝ) * (n : ℝ) := by exact_mod_cast h1
        linarith
      have hqR : (1 : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast hq0
      have hnR : (1000 : ℝ) * (K : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith

end Sec_H2R2H1Unified

end OMA.R_oeis_a286297_R1_H2_R2_H1_R1
