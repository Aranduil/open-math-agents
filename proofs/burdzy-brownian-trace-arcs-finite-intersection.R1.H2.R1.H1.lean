import OMAReductions.R_burdzy_brownian_trace_arcs_finite_intersection_R1_H2_R1

-- Credit: @nobody519

open OMA.S_burdzy_brownian_trace_arcs_finite_intersection
open Set Filter Topology
open scoped NNReal unitInterval

namespace BurdzyH1Proof

private def notOpp (a b : Fin 4) : Prop :=
  (a.val + 2) % 4 ≠ b.val

private instance (a b : Fin 4) : Decidable (notOpp a b) :=
  inferInstanceAs (Decidable ((a.val + 2) % 4 ≠ b.val))

private def dirStep (a b : Fin 4) : ℤ :=
  if b.val = (a.val + 1) % 4 then 1
  else if a.val = (b.val + 1) % 4 then -1
  else 0

private lemma dirStep_antisymm (a b : Fin 4) : dirStep a b = -dirStep b a := by
  revert a b; decide

private lemma dirStep_square_zero (a b c d : Fin 4)
    (hab : notOpp a b) (hac : notOpp a c) (had : notOpp a d)
    (hbc : notOpp b c) (hbd : notOpp b d) (hcd : notOpp c d) :
    dirStep a b + dirStep b c + dirStep c d + dirStep d a = 0 := by
  revert a b c d hab hac had hbc hbd hcd; decide

private def hBot (a : Fin 4) : ℤ :=
  match a with
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 0

private def hRight (a : Fin 4) : ℤ :=
  match a with
  | ⟨3, _⟩ => -1 | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0

private def hTop (a : Fin 4) : ℤ :=
  match a with
  | ⟨2, _⟩ => -2 | ⟨3, _⟩ => -1 | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0

private def hLeft (a : Fin 4) : ℤ :=
  match a with
  | ⟨1, _⟩ => -3 | ⟨2, _⟩ => -2 | ⟨3, _⟩ => -1 | ⟨0, _⟩ => 0

private lemma dirStep_eq_hBot (a b : Fin 4) (ha : a ≠ 3) (hb : b ≠ 3) (h : notOpp a b) :
    dirStep a b = hBot b - hBot a := by
  revert a b ha hb h; decide

private lemma dirStep_eq_hRight (a b : Fin 4) (ha : a ≠ 2) (hb : b ≠ 2) (h : notOpp a b) :
    dirStep a b = hRight b - hRight a := by
  revert a b ha hb h; decide

private lemma dirStep_eq_hTop (a b : Fin 4) (ha : a ≠ 1) (hb : b ≠ 1) (h : notOpp a b) :
    dirStep a b = hTop b - hTop a := by
  revert a b ha hb h; decide

private lemma dirStep_eq_hLeft (a b : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (h : notOpp a b) :
    dirStep a b = hLeft b - hLeft a := by
  revert a b ha hb h; decide

private lemma corner_cancel (a00 aN0 aNN a0N : Fin 4)
    (h00 : a00 ≠ 0 ∧ a00 ≠ 3) (hN0 : aN0 ≠ 2 ∧ aN0 ≠ 3)
    (hNN : aNN ≠ 1 ∧ aNN ≠ 2) (h0N : a0N ≠ 0 ∧ a0N ≠ 1) :
    (hBot aN0 - hBot a00) + (hRight aNN - hRight aN0) +
      (hTop a0N - hTop aNN) + (hLeft a00 - hLeft a0N) = -4 := by
  revert a00 aN0 aNN a0N h00 hN0 hNN h0N; decide

private lemma grid_telescope (N : ℕ) (L : ℕ → ℕ → Fin 4) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (dirStep (L i j) (L (i + 1) j) + dirStep (L (i + 1) j) (L (i + 1) (j + 1)) +
        dirStep (L (i + 1) (j + 1)) (L i (j + 1)) + dirStep (L i (j + 1)) (L i j))) =
    (∑ i ∈ Finset.range N, dirStep (L i 0) (L (i + 1) 0)) +
      (∑ j ∈ Finset.range N, dirStep (L N j) (L N (j + 1))) +
      (∑ i ∈ Finset.range N, dirStep (L (i + 1) N) (L i N)) +
      (∑ j ∈ Finset.range N, dirStep (L 0 (j + 1)) (L 0 j)) := by
  have h1 : ∀ i j,
      dirStep (L i j) (L (i + 1) j) + dirStep (L (i + 1) j) (L (i + 1) (j + 1)) +
        dirStep (L (i + 1) (j + 1)) (L i (j + 1)) + dirStep (L i (j + 1)) (L i j) =
      (dirStep (L i j) (L (i + 1) j) - dirStep (L i (j + 1)) (L (i + 1) (j + 1))) +
      (dirStep (L (i + 1) j) (L (i + 1) (j + 1)) - dirStep (L i j) (L i (j + 1))) := by
    intro i j
    have ha := dirStep_antisymm (L (i + 1) (j + 1)) (L i (j + 1))
    have hb := dirStep_antisymm (L i (j + 1)) (L i j)
    linarith
  simp_rw [h1, Finset.sum_add_distrib]
  have hHoriz :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (dirStep (L i j) (L (i + 1) j) - dirStep (L i (j + 1)) (L (i + 1) (j + 1)))) =
      (∑ i ∈ Finset.range N, dirStep (L i 0) (L (i + 1) 0)) +
        (∑ i ∈ Finset.range N, dirStep (L (i + 1) N) (L i N)) := by
    simp_rw [Finset.sum_range_sub' (fun j => dirStep (L _ j) (L (_ + 1) j)) N]
    rw [Finset.sum_sub_distrib]
    have hneg : ∀ i, -dirStep (L i N) (L (i + 1) N) = dirStep (L (i + 1) N) (L i N) := by
      intro i; linarith [dirStep_antisymm (L (i + 1) N) (L i N)]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hneg i
  have hVert :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (dirStep (L (i + 1) j) (L (i + 1) (j + 1)) - dirStep (L i j) (L i (j + 1)))) =
      (∑ j ∈ Finset.range N, dirStep (L N j) (L N (j + 1))) +
        (∑ j ∈ Finset.range N, dirStep (L 0 (j + 1)) (L 0 j)) := by
    rw [Finset.sum_comm]
    have hsub : ∀ j,
        (∑ i ∈ Finset.range N,
          (dirStep (L (i + 1) j) (L (i + 1) (j + 1)) - dirStep (L i j) (L i (j + 1)))) =
        dirStep (L N j) (L N (j + 1)) - dirStep (L 0 j) (L 0 (j + 1)) := fun j =>
      Finset.sum_range_sub (fun i => dirStep (L i j) (L i (j + 1))) N
    simp_rw [hsub]
    rw [Finset.sum_sub_distrib]
    have hneg : ∀ j, -dirStep (L 0 j) (L 0 (j + 1)) = dirStep (L 0 (j + 1)) (L 0 j) := by
      intro j; linarith [dirStep_antisymm (L 0 (j + 1)) (L 0 j)]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hneg j
  rw [hHoriz, hVert]
  ring

private lemma discrete_winding_contradiction (N : ℕ) (L : ℕ → ℕ → Fin 4)
    (hAdj : ∀ i j i' j', i ≤ N → j ≤ N → i' ≤ N → j' ≤ N →
      Nat.dist i i' ≤ 1 → Nat.dist j j' ≤ 1 → notOpp (L i j) (L i' j'))
    (hB : ∀ i ≤ N, L i 0 ≠ 3)
    (hR : ∀ j ≤ N, L N j ≠ 2)
    (hT : ∀ i ≤ N, L i N ≠ 1)
    (hL : ∀ j ≤ N, L 0 j ≠ 0) : False := by
  have hZero :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (dirStep (L i j) (L (i + 1) j) + dirStep (L (i + 1) j) (L (i + 1) (j + 1)) +
          dirStep (L (i + 1) (j + 1)) (L i (j + 1)) + dirStep (L i (j + 1)) (L i j))) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    apply Finset.sum_eq_zero; intro j hj
    have hi' : i < N := Finset.mem_range.mp hi
    have hj' : j < N := Finset.mem_range.mp hj
    exact dirStep_square_zero _ _ _ _
      (hAdj i j (i + 1) j (by omega) (by omega) (by omega) (by omega) (by simp [Nat.dist]) (by simp [Nat.dist]))
      (hAdj i j (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by simp [Nat.dist]) (by simp [Nat.dist]))
      (hAdj i j i (j + 1) (by omega) (by omega) (by omega) (by omega) (by simp [Nat.dist]) (by simp [Nat.dist]))
      (hAdj (i + 1) j (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by simp [Nat.dist]) (by simp [Nat.dist]))
      (hAdj (i + 1) j i (j + 1) (by omega) (by omega) (by omega) (by omega) (by simp [Nat.dist]) (by simp [Nat.dist]))
      (hAdj (i + 1) (j + 1) i (j + 1) (by omega) (by omega) (by omega) (by omega) (by simp [Nat.dist]) (by simp [Nat.dist]))
  rw [grid_telescope] at hZero
  have sB : (∑ i ∈ Finset.range N, dirStep (L i 0) (L (i + 1) 0)) = hBot (L N 0) - hBot (L 0 0) := by
    rw [← Finset.sum_range_sub (fun i => hBot (L i 0)) N]
    exact Finset.sum_congr rfl fun i hi => by
      have hi' := Finset.mem_range.mp hi
      exact dirStep_eq_hBot _ _ (hB i (by omega)) (hB (i + 1) (by omega))
        (hAdj i 0 (i + 1) 0 (by omega) (by omega) (by omega) (by omega) (by simp [Nat.dist]) (by simp [Nat.dist]))
  have sR : (∑ j ∈ Finset.range N, dirStep (L N j) (L N (j + 1))) = hRight (L N N) - hRight (L N 0) := by
    rw [← Finset.sum_range_sub (fun j => hRight (L N j)) N]
    exact Finset.sum_congr rfl fun j hj => by
      have hj' := Finset.mem_range.mp hj
      exact dirStep_eq_hRight _ _ (hR j (by omega)) (hR (j + 1) (by omega))
        (hAdj N j N (j + 1) (by omega) (by omega) (by omega) (by omega) (by simp [Nat.dist]) (by simp [Nat.dist]))
  have sT : (∑ i ∈ Finset.range N, dirStep (L (i + 1) N) (L i N)) = hTop (L 0 N) - hTop (L N N) := by
    rw [← Finset.sum_range_sub' (fun i => hTop (L i N)) N]
    exact Finset.sum_congr rfl fun i hi => by
      have hi' := Finset.mem_range.mp hi
      exact dirStep_eq_hTop _ _ (hT (i + 1) (by omega)) (hT i (by omega))
        (hAdj (i + 1) N i N (by omega) (by omega) (by omega) (by omega) (by simp [Nat.dist]) (by simp [Nat.dist]))
  have sL : (∑ j ∈ Finset.range N, dirStep (L 0 (j + 1)) (L 0 j)) = hLeft (L 0 0) - hLeft (L 0 N) := by
    rw [← Finset.sum_range_sub' (fun j => hLeft (L 0 j)) N]
    exact Finset.sum_congr rfl fun j hj => by
      have hj' := Finset.mem_range.mp hj
      exact dirStep_eq_hLeft _ _ (hL (j + 1) (by omega)) (hL j (by omega))
        (hAdj 0 (j + 1) 0 j (by omega) (by omega) (by omega) (by omega) (by simp [Nat.dist]) (by simp [Nat.dist]))
  rw [sB, sR, sT, sL] at hZero
  have hc := corner_cancel (L 0 0) (L N 0) (L N N) (L 0 N)
    ⟨hL 0 (Nat.zero_le _), hB 0 (Nat.zero_le _)⟩
    ⟨hR 0 (Nat.zero_le _), hB N le_rfl⟩
    ⟨hT N le_rfl, hR N le_rfl⟩
    ⟨hL N le_rfl, hT 0 (Nat.zero_le _)⟩
  omega

private noncomputable def labelOf (c : ℝ) (v : Plane) : Fin 4 :=
  if c ≤ v.1 then 0
  else if c ≤ v.2 then 1
  else if v.1 ≤ -c then 2
  else 3

private lemma labelOf_notOpp {c : ℝ} (hc : 0 < c) {u v : Plane}
    (hu : c ≤ max |u.1| |u.2|) (hv : c ≤ max |v.1| |v.2|)
    (hx : |u.1 - v.1| < c / 2) (hy : |u.2 - v.2| < c / 2) :
    notOpp (labelOf c u) (labelOf c v) := by
  have hx1 := (abs_lt.mp hx).1
  have hx2 := (abs_lt.mp hx).2
  have hy1 := (abs_lt.mp hy).1
  have hy2 := (abs_lt.mp hy).2
  have hle : ∀ w : Plane, c ≤ max |w.1| |w.2| →
      ¬ c ≤ w.1 → ¬ c ≤ w.2 → ¬ w.1 ≤ -c → w.2 ≤ -c := by
    intro w hw h0 h1 h2
    rcases le_max_iff.mp hw with h | h
    · rcases le_abs.mp h with h' | h'
      · exact (h0 h').elim
      · exact (h2 (by linarith)).elim
    · rcases le_abs.mp h with h' | h'
      · exact (h1 h').elim
      · linarith
  dsimp [labelOf]
  split_ifs <;>
    first
    | exact by decide
    | linarith
    | (have := hle v hv (by assumption) (by assumption) (by assumption); linarith)
    | (have := hle u hu (by assumption) (by assumption) (by assumption); linarith)

private lemma labelOf_spec {c : ℝ} {w : Plane} (hw : c ≤ max |w.1| |w.2|) :
    (labelOf c w = 0 → c ≤ w.1) ∧
    (labelOf c w = 1 → c ≤ w.2) ∧
    (labelOf c w = 2 → w.1 ≤ -c) ∧
    (labelOf c w = 3 → w.2 ≤ -c) := by
  dsimp [labelOf]
  split_ifs with h0 h1 h2
  · exact ⟨fun _ => h0, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h2,
      fun h => absurd h (by decide)⟩
  · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun _ => ?_⟩
    rcases le_max_iff.mp hw with h | h
    · rcases le_abs.mp h with h' | h'
      · exact (h0 h').elim
      · exact (h2 (by linarith)).elim
    · rcases le_abs.mp h with h' | h'
      · exact (h1 h').elim
      · linarith

private lemma rect_crossing (α β : I → Plane) (hα : Continuous α) (hβ : Continuous β)
    (hα_mem : ∀ s, (α s).1 ∈ Icc (0 : ℝ) 1 ∧ (α s).2 ∈ Icc (0 : ℝ) 1)
    (hβ_mem : ∀ t, (β t).1 ∈ Icc (0 : ℝ) 1 ∧ (β t).2 ∈ Icc (0 : ℝ) 1)
    (hα0 : (α 0).1 = 0) (hα1 : (α 1).1 = 1)
    (hβ0 : (β 0).2 = 0) (hβ1 : (β 1).2 = 1) :
    ∃ s t : I, α s = β t := by
  by_contra hno
  push Not at hno
  let f : I × I → Plane := fun p => (α p.1 - β p.2)
  have hf : Continuous f := (hα.comp continuous_fst).sub (hβ.comp continuous_snd)
  have hf_ne : ∀ p : I × I, 0 < dist (f p) 0 := fun p =>
    dist_pos.mpr (sub_ne_zero.mpr (hno p.1 p.2))
  have hcomp : IsCompact (univ : Set (I × I)) := isCompact_univ
  obtain ⟨p0, _, hp0⟩ := hcomp.exists_isMinOn ⟨(0, 0), mem_univ _⟩
    (hf.dist continuous_const).continuousOn
  set c : ℝ := dist (f p0) 0
  have hc : 0 < c := hf_ne p0
  have hfc : ∀ p : I × I, c ≤ dist (f p) 0 := fun p => hp0 (mem_univ p)
  have huc := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp huc (c / 2) (half_pos hc)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have : N = 0 := by omega
    subst this
    have : (0 : ℝ) < 1 / δ := div_pos one_pos hδ
    linarith
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hinv : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNR]
    have := (div_lt_iff₀ hδ).mp hN
    linarith
  let gridPt : ℕ → I := fun i =>
    ⟨min ((i : ℝ) / (N : ℝ)) 1,
      le_min (div_nonneg (Nat.cast_nonneg i) hNR.le) zero_le_one,
      min_le_right _ _⟩
  let L : ℕ → ℕ → Fin 4 := fun i j => labelOf c (f (gridPt i, gridPt j))
  have hnorm : ∀ p : I × I, c ≤ max |(f p).1| |(f p).2| := fun p => by
    have := hfc p
    rwa [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_zero_right, dist_zero_right] at this
  have hlab_prop : ∀ p : I × I,
      (labelOf c (f p) = 0 → c ≤ (f p).1) ∧
      (labelOf c (f p) = 1 → c ≤ (f p).2) ∧
      (labelOf c (f p) = 2 → (f p).1 ≤ -c) ∧
      (labelOf c (f p) = 3 → (f p).2 ≤ -c) := fun p => labelOf_spec (hnorm p)
  have hAdj : ∀ i j i' j', i ≤ N → j ≤ N → i' ≤ N → j' ≤ N →
      Nat.dist i i' ≤ 1 → Nat.dist j j' ≤ 1 → notOpp (L i j) (L i' j') := by
    intro i j i' j' hi hj hi' hj' hdi hdj
    have hdist_pt : ∀ a b, a ≤ N → b ≤ N → Nat.dist a b ≤ 1 →
        dist (gridPt a) (gridPt b) < δ := by
      intro a b ha hb hab
      have ha1 : (a : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNR).mpr (Nat.cast_le.mpr ha)
      have hb1 : (b : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNR).mpr (Nat.cast_le.mpr hb)
      change |(min ((a : ℝ) / N) 1) - (min ((b : ℝ) / N) 1)| < δ
      rw [min_eq_left ha1, min_eq_left hb1, ← sub_div, abs_div, abs_of_pos hNR]
      have hdiff : |(a : ℝ) - (b : ℝ)| ≤ 1 := by
        rw [abs_le]
        have : (a : ℤ) - (b : ℤ) ≤ 1 ∧ (b : ℤ) - (a : ℤ) ≤ 1 := by
          unfold Nat.dist at hab; omega
        constructor
        · exact_mod_cast (by omega : (-1 : ℤ) ≤ (a : ℤ) - (b : ℤ))
        · exact_mod_cast (by omega : (a : ℤ) - (b : ℤ) ≤ 1)
      calc |(a : ℝ) - (b : ℝ)| / (N : ℝ) ≤ 1 / (N : ℝ) :=
            div_le_div_of_nonneg_right hdiff hNR.le
        _ < δ := hinv
    have hdist_f : dist (f (gridPt i, gridPt j)) (f (gridPt i', gridPt j')) < c / 2 :=
      hδ_unif (max_lt (hdist_pt i i' hi hi' hdi) (hdist_pt j j' hj hj' hdj))
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist_f
    exact labelOf_notOpp hc (hnorm _) (hnorm _) (max_lt_iff.mp hdist_f).1 (max_lt_iff.mp hdist_f).2
  have hgrid0 : gridPt 0 = 0 := by ext; simp [gridPt]
  have hgridN : gridPt N = 1 := by ext; simp [gridPt, div_self hNR.ne']
  exact discrete_winding_contradiction N L hAdj
    (fun i _ h3 => by
      have h := (hlab_prop (gridPt i, gridPt 0)).2.2.2 h3
      rw [hgrid0] at h
      have : 0 ≤ (f (gridPt i, 0)).2 := by
        change 0 ≤ (α (gridPt i)).2 - (β 0).2
        rw [hβ0]; linarith [(hα_mem (gridPt i)).2.1]
      linarith)
    (fun j _ h2 => by
      have h := (hlab_prop (gridPt N, gridPt j)).2.2.1 h2
      rw [hgridN] at h
      have : 0 ≤ (f (1, gridPt j)).1 := by
        change 0 ≤ (α 1).1 - (β (gridPt j)).1
        rw [hα1]; linarith [(hβ_mem (gridPt j)).1.2]
      linarith)
    (fun i _ h1 => by
      have h := (hlab_prop (gridPt i, gridPt N)).2.1 h1
      rw [hgridN] at h
      have : (f (gridPt i, 1)).2 ≤ 0 := by
        change (α (gridPt i)).2 - (β 1).2 ≤ 0
        rw [hβ1]; linarith [(hα_mem (gridPt i)).2.2]
      linarith)
    (fun j _ h0 => by
      have h := (hlab_prop (gridPt 0, gridPt j)).1 h0
      rw [hgrid0] at h
      have : (f (0, gridPt j)).1 ≤ 0 := by
        change (α 0).1 - (β (gridPt j)).1 ≤ 0
        rw [hα0]; linarith [(hβ_mem (gridPt j)).1.1]
      linarith)

private lemma rect_crossing_box {x0 x1 y0 y1 : ℝ} (hx : x0 < x1) (hy : y0 < y1)
    (α β : I → Plane) (hα : Continuous α) (hβ : Continuous β)
    (hα_mem : ∀ s, (α s).1 ∈ Icc x0 x1 ∧ (α s).2 ∈ Icc y0 y1)
    (hβ_mem : ∀ t, (β t).1 ∈ Icc x0 x1 ∧ (β t).2 ∈ Icc y0 y1)
    (hα0 : (α 0).1 = x0) (hα1 : (α 1).1 = x1)
    (hβ0 : (β 0).2 = y0) (hβ1 : (β 1).2 = y1) :
    ∃ s t : I, α s = β t := by
  have hdx : 0 < x1 - x0 := sub_pos.mpr hx
  have hdy : 0 < y1 - y0 := sub_pos.mpr hy
  let φ : Plane → Plane := fun p => ((p.1 - x0) / (x1 - x0), (p.2 - y0) / (y1 - y0))
  have hφ : Continuous φ := by fun_prop
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    dsimp [φ] at h1 h2
    have e1 : p.1 - x0 = q.1 - x0 := (div_left_inj' hdx.ne').mp h1
    have e2 : p.2 - y0 = q.2 - y0 := (div_left_inj' hdy.ne').mp h2
    ext <;> linarith
  have hmem : ∀ p : Plane, p.1 ∈ Icc x0 x1 ∧ p.2 ∈ Icc y0 y1 →
      (φ p).1 ∈ Icc (0 : ℝ) 1 ∧ (φ p).2 ∈ Icc (0 : ℝ) 1 := by
    rintro p ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    refine ⟨⟨div_nonneg (by linarith) hdx.le, (div_le_one hdx).mpr (by linarith)⟩,
      ⟨div_nonneg (by linarith) hdy.le, (div_le_one hdy).mpr (by linarith)⟩⟩
  obtain ⟨s, t, hst⟩ := rect_crossing (φ ∘ α) (φ ∘ β) (hφ.comp hα) (hφ.comp hβ)
    (fun s => hmem _ (hα_mem s)) (fun t => hmem _ (hβ_mem t))
    (by simp [φ, hα0]) (by simp [φ, hα1, div_self hdx.ne'])
    (by simp [φ, hβ0]) (by simp [φ, hβ1, div_self hdy.ne'])
  exact ⟨s, t, hφ_inj hst⟩

private def rectBox (x0 x1 y0 y1 : ℝ) : Set Plane :=
  Icc x0 x1 ×ˢ Icc y0 y1

private lemma convex_rectBox (x0 x1 y0 y1 : ℝ) : Convex ℝ (rectBox x0 x1 y0 y1) :=
  (convex_Icc x0 x1).prod (convex_Icc y0 y1)

private lemma pathComponentIn_rect_ball {x0 x1 y0 y1 : ℝ} {W : Set Plane}
    (hW : IsClosed W) {z x : Plane} (hx : x ∈ pathComponentIn (rectBox x0 x1 y0 y1 \ W) z) :
    ∃ r > 0, Metric.ball x r ∩ rectBox x0 x1 y0 y1 ⊆ pathComponentIn (rectBox x0 x1 y0 y1 \ W) z := by
  have hx_mem : x ∈ rectBox x0 x1 y0 y1 \ W := pathComponentIn_subset hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW.isOpen_compl x hx_mem.2
  refine ⟨r, hr, fun y hy => ?_⟩
  have hconv : Convex ℝ (Metric.ball x r ∩ rectBox x0 x1 y0 y1) :=
    (convex_ball x r).inter (convex_rectBox x0 x1 y0 y1)
  have hsub : Metric.ball x r ∩ rectBox x0 x1 y0 y1 ⊆ rectBox x0 x1 y0 y1 \ W :=
    fun w hw => ⟨hw.2, hball hw.1⟩
  have hpc : IsPathConnected (Metric.ball x r ∩ rectBox x0 x1 y0 y1) :=
    hconv.isPathConnected ⟨x, Metric.mem_ball_self hr, hx_mem.1⟩
  have hjoin : JoinedIn (rectBox x0 x1 y0 y1 \ W) x y :=
    hpc.subset_pathComponentIn ⟨Metric.mem_ball_self hr, hx_mem.1⟩ hsub hy
  exact hx.trans hjoin

private lemma connected_subset_or_disjoint_rect_comp {x0 x1 y0 y1 : ℝ} {W C : Set Plane}
    (hW : IsClosed W) (hC : IsConnected C) (hCsub : C ⊆ rectBox x0 x1 y0 y1 \ W) {z : Plane} :
    C ⊆ pathComponentIn (rectBox x0 x1 y0 y1 \ W) z ∨
    Disjoint C (pathComponentIn (rectBox x0 x1 y0 y1 \ W) z) := by
  by_cases hne : (C ∩ pathComponentIn (rectBox x0 x1 y0 y1 \ W) z).Nonempty
  · left
    let P := pathComponentIn (rectBox x0 x1 y0 y1 \ W) z
    let U1 : Set Plane := ⋃ x, ⋃ (hx : x ∈ P), Metric.ball x (Classical.choose (pathComponentIn_rect_ball hW hx))
    let U2 : Set Plane := ⋃ x, ⋃ (hx : x ∈ (rectBox x0 x1 y0 y1 \ W) \ P),
      Metric.ball x (Classical.choose (pathComponentIn_rect_ball hW (mem_pathComponentIn_self hx.1)))
    have hU1_open : IsOpen U1 := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hU2_open : IsOpen U2 := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hU1_inter : U1 ∩ rectBox x0 x1 y0 y1 ⊆ P := by
      rintro y ⟨hy1, hyr⟩
      rcases mem_iUnion₂.mp hy1 with ⟨x, hxP, hball⟩
      exact (Classical.choose_spec (pathComponentIn_rect_ball hW hxP)).2 ⟨hball, hyr⟩
    have hU2_inter : U2 ∩ P = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hy2 hyP
      rcases mem_iUnion₂.mp hy2 with ⟨x, hx, hball⟩
      have hy_in_x : y ∈ pathComponentIn (rectBox x0 x1 y0 y1 \ W) x :=
        (Classical.choose_spec (pathComponentIn_rect_ball hW (mem_pathComponentIn_self hx.1))).2
          ⟨hball, (pathComponentIn_subset hyP).1⟩
      exact hx.2 (hyP.trans hy_in_x.symm)
    have hCcov : C ⊆ U1 ∪ U2 := by
      intro y hy
      by_cases hyP : y ∈ P
      · left
        exact mem_iUnion₂.mpr ⟨y, hyP, Metric.mem_ball_self
          (Classical.choose_spec (pathComponentIn_rect_ball hW hyP)).1⟩
      · right
        exact mem_iUnion₂.mpr ⟨y, ⟨hCsub hy, hyP⟩, Metric.mem_ball_self
          (Classical.choose_spec (pathComponentIn_rect_ball hW (mem_pathComponentIn_self (hCsub hy)))).1⟩
    have hdisj : C ∩ (U1 ∩ U2) = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hyC hy1 hy2
      have hyP : y ∈ P := hU1_inter ⟨hy1, (hCsub hyC).1⟩
      exact Set.eq_empty_iff_forall_notMem.mp hU2_inter y ⟨hy2, hyP⟩
    intro y hy
    by_contra hyP
    have hne1 : (C ∩ U1).Nonempty := by
      obtain ⟨w, hwC, hwP⟩ := hne
      exact ⟨w, hwC, mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hwP, Metric.mem_ball_self
        (Classical.choose_spec (pathComponentIn_rect_ball hW hwP)).1⟩⟩⟩
    have hne2 : (C ∩ U2).Nonempty :=
      ⟨y, hy, mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨⟨hCsub hy, hyP⟩, Metric.mem_ball_self
        (Classical.choose_spec (pathComponentIn_rect_ball hW (mem_pathComponentIn_self (hCsub hy)))).1⟩⟩⟩
    obtain ⟨w, hwC, hw1, hw2⟩ := hC.2 U1 U2 hU1_open hU2_open hCcov hne1 hne2
    exact Set.eq_empty_iff_forall_notMem.mp hdisj w ⟨hwC, hw1, hw2⟩
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)

private lemma exists_mem_W_on_segment {x0 x1 y0 y1 : ℝ} {W : Set Plane}
    (hW : IsClosed W) {z a b : Plane}
    (ha : a ∈ pathComponentIn (rectBox x0 x1 y0 y1 \ W) z)
    (hb_box : b ∈ rectBox x0 x1 y0 y1)
    (hb_notW : b ∉ W)
    (hb_not : b ∉ pathComponentIn (rectBox x0 x1 y0 y1 \ W) z) :
    ∃ t0 ∈ Ioo (0 : ℝ) 1,
      let seg : ℝ → Plane := fun t => ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)
      seg t0 ∈ W ∧ seg t0 ∈ closure (pathComponentIn (rectBox x0 x1 y0 y1 \ W) z) ∧
      ∀ t ∈ Ico (0 : ℝ) t0, seg t ∈ pathComponentIn (rectBox x0 x1 y0 y1 \ W) z := by
  let P := pathComponentIn (rectBox x0 x1 y0 y1 \ W) z
  let seg : ℝ → Plane := fun t => ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)
  have hseg_cont : Continuous seg := by fun_prop
  have hseg_box : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ rectBox x0 x1 y0 y1 := by
    intro t ht
    have ha_box := (pathComponentIn_subset ha).1
    have hconv := convex_rectBox x0 x1 y0 y1
    have hmem := hconv ha_box hb_box (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simpa [seg, Prod.smul_def, Prod.add_def, smul_eq_mul] using hmem
  let S : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ seg t ∉ P}
  have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simpa [seg] using hb_not⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set t0 : ℝ := sInf S
  have ht0_ge : 0 ≤ t0 := le_csInf ⟨1, h1S⟩ (fun t ht => ht.1.1)
  have ht0_le : t0 ≤ 1 := csInf_le hbdd h1S
  have ht0_pos : 0 < t0 := by
    obtain ⟨r, hr, hball⟩ := pathComponentIn_rect_ball hW ha
    have hcont0 : ContinuousAt seg 0 := hseg_cont.continuousAt
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont0 r hr
    have hlt : min δ 1 ≤ t0 := by
      apply le_csInf ⟨1, h1S⟩
      intro t ht
      by_contra hlt'
      push Not at hlt'
      have hdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.1]
        exact lt_of_lt_of_le hlt' (min_le_left _ _)
      have hball_t : seg t ∈ Metric.ball a r := by
        have := hδ_ball hdist
        simpa [seg, Metric.mem_ball] using this
      exact ht.2 (hball ⟨hball_t, hseg_box t ht.1⟩)
    exact lt_of_lt_of_le (lt_min hδ zero_lt_one) hlt
  have hseg_t0_not : seg t0 ∉ P := by
    intro hmem
    obtain ⟨r, hr, hball⟩ := pathComponentIn_rect_ball hW hmem
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hseg_cont.continuousAt r hr
    obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt ⟨1, h1S⟩ (lt_add_of_pos_right t0 hδ)
    have ht_ge : t0 ≤ t := csInf_le hbdd htS
    have hdist : dist t t0 < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ge)]
      linarith
    exact htS.2 (hball ⟨hδ_ball hdist, hseg_box t htS.1⟩)
  have hseg_t0_clos : seg t0 ∈ closure P := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hseg_cont.continuousAt ε hε
    let t : ℝ := max 0 (t0 - δ / 2)
    have ht_lt : t < t0 := max_lt ht0_pos (by linarith)
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht_lt.le.trans ht0_le⟩
    have htP : seg t ∈ P := by
      by_contra hnot
      exact (not_le_of_gt ht_lt) (csInf_le hbdd ⟨ht_mem, hnot⟩)
    have hdist : dist t t0 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
      have : t0 - δ / 2 ≤ t := le_max_right _ _
      linarith
    exact ⟨seg t, htP, by rw [dist_comm]; exact hδ_ball hdist⟩
  have hseg_t0_W : seg t0 ∈ W := by
    by_contra hnotW
    have hmem_box : seg t0 ∈ rectBox x0 x1 y0 y1 \ W := ⟨hseg_box t0 ⟨ht0_ge, ht0_le⟩, hnotW⟩
    obtain ⟨r, hr, hball⟩ := pathComponentIn_rect_ball hW (mem_pathComponentIn_self hmem_box)
    obtain ⟨y, hyP, hy_ball⟩ := Metric.mem_closure_iff.mp hseg_t0_clos r hr
    have hy_in : y ∈ pathComponentIn (rectBox x0 x1 y0 y1 \ W) (seg t0) :=
      hball ⟨by rwa [Metric.mem_ball, dist_comm], (pathComponentIn_subset hyP).1⟩
    exact hseg_t0_not (hyP.trans hy_in.symm)
  have ht0_lt1 : t0 < 1 := by
    by_contra hge
    have heq : t0 = 1 := le_antisymm ht0_le (not_lt.mp hge)
    rw [heq] at hseg_t0_W
    exact hb_notW (by simpa [seg] using hseg_t0_W)
  refine ⟨t0, ⟨ht0_pos, ht0_lt1⟩, hseg_t0_W, hseg_t0_clos, fun t ht => ?_⟩
  by_contra hnot
  exact (not_le_of_gt ht.2) (csInf_le hbdd ⟨⟨ht.1, ht.2.le.trans ht0_le⟩, hnot⟩)

private structure Crossing (x0 x1 y0 y1 : ℝ) where
  α : I → Plane
  hcont : Continuous α
  hmem : ∀ s : I, (α s).1 ∈ Icc x0 x1 ∧ (α s).2 ∈ Ioo y0 y1
  h0 : (α 0).1 = x0
  h1 : (α 1).1 = x1

private def Crossing.W {x0 x1 y0 y1 : ℝ} (c : Crossing x0 x1 y0 y1) : Set Plane :=
  range c.α

private lemma Crossing.isClosed_W {x0 x1 y0 y1 : ℝ} (c : Crossing x0 x1 y0 y1) :
    IsClosed c.W :=
  (isCompact_range c.hcont).isClosed

private lemma Crossing.isConnected_W {x0 x1 y0 y1 : ℝ} (c : Crossing x0 x1 y0 y1) :
    IsConnected c.W :=
  isConnected_range c.hcont

private def Crossing.Below {x0 x1 y0 y1 : ℝ} (c : Crossing x0 x1 y0 y1) : Set Plane :=
  pathComponentIn (rectBox x0 x1 y0 y1 \ c.W) (x0, y0)

private def Crossing.Above {x0 x1 y0 y1 : ℝ} (c : Crossing x0 x1 y0 y1) : Set Plane :=
  pathComponentIn (rectBox x0 x1 y0 y1 \ c.W) (x0, y1)

private lemma Crossing.bot_notMem_W {x0 x1 y0 y1 : ℝ} (c : Crossing x0 x1 y0 y1) (x : ℝ) :
    (x, y0) ∉ c.W := by
  rintro ⟨s, hs⟩
  have h2 : (c.α s).2 = y0 := congrArg Prod.snd hs
  exact (c.hmem s).2.1.ne h2.symm

private lemma Crossing.top_notMem_W {x0 x1 y0 y1 : ℝ} (c : Crossing x0 x1 y0 y1) (x : ℝ) :
    (x, y1) ∉ c.W := by
  rintro ⟨s, hs⟩
  have h2 : (c.α s).2 = y1 := congrArg Prod.snd hs
  exact (c.hmem s).2.2.ne h2

private lemma Crossing.bot_mem_Below {x0 x1 y0 y1 : ℝ} (hx : x0 < x1) (hy : y0 < y1)
    (c : Crossing x0 x1 y0 y1) {x : ℝ} (hx_mem : x ∈ Icc x0 x1) :
    (x, y0) ∈ c.Below := by
  have hseg : IsPathConnected (Icc x0 x1 ×ˢ ({y0} : Set ℝ)) :=
    ((convex_Icc x0 x1).prod (convex_singleton y0)).isPathConnected
      ⟨(x0, y0), ⟨le_rfl, hx.le⟩, mem_singleton y0⟩
  have hsub : Icc x0 x1 ×ˢ ({y0} : Set ℝ) ⊆ rectBox x0 x1 y0 y1 \ c.W := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    exact ⟨⟨hu, le_rfl, hy.le⟩, c.bot_notMem_W u⟩
  exact hseg.subset_pathComponentIn (x := (x0, y0)) ⟨⟨le_rfl, hx.le⟩, mem_singleton y0⟩ hsub
    ⟨hx_mem, mem_singleton y0⟩

private lemma Crossing.top_mem_Above {x0 x1 y0 y1 : ℝ} (hx : x0 < x1) (hy : y0 < y1)
    (c : Crossing x0 x1 y0 y1) {x : ℝ} (hx_mem : x ∈ Icc x0 x1) :
    (x, y1) ∈ c.Above := by
  have hseg : IsPathConnected (Icc x0 x1 ×ˢ ({y1} : Set ℝ)) :=
    ((convex_Icc x0 x1).prod (convex_singleton y1)).isPathConnected
      ⟨(x0, y1), ⟨le_rfl, hx.le⟩, mem_singleton y1⟩
  have hsub : Icc x0 x1 ×ˢ ({y1} : Set ℝ) ⊆ rectBox x0 x1 y0 y1 \ c.W := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    exact ⟨⟨hu, hy.le, le_rfl⟩, c.top_notMem_W u⟩
  exact hseg.subset_pathComponentIn (x := (x0, y1)) ⟨⟨le_rfl, hx.le⟩, mem_singleton y1⟩ hsub
    ⟨hx_mem, mem_singleton y1⟩

private lemma Crossing.disjoint_Below_Above {x0 x1 y0 y1 : ℝ} (hx : x0 < x1) (hy : y0 < y1)
    (c : Crossing x0 x1 y0 y1) : Disjoint c.Below c.Above := by
  rw [Set.disjoint_left]
  intro z hzB hzA
  have hjoin : JoinedIn (rectBox x0 x1 y0 y1 \ c.W) (x0, y0) (x0, y1) := hzB.trans hzA.symm
  obtain ⟨β, hβ⟩ := hjoin
  obtain ⟨s, t, hst⟩ := rect_crossing_box hx hy c.α β c.hcont β.continuous
    (fun s => ⟨(c.hmem s).1, (c.hmem s).2.1.le, (c.hmem s).2.2.le⟩)
    (fun t => (hβ t).1) c.h0 c.h1
    (by simp [β.source]) (by simp [β.target])
  exact (hβ t).2 ⟨s, hst⟩

private lemma Crossing.below_trichotomy {x0 x1 y0 y1 : ℝ} (hx : x0 < x1) (hy : y0 < y1)
    (c1 c2 : Crossing x0 x1 y0 y1) (hdisj : Disjoint c1.W c2.W) :
    c1.Below ⊂ c2.Below ∨ c2.Below ⊂ c1.Below := by
  have hsub_of_disj : ∀ a b : Crossing x0 x1 y0 y1,
      Disjoint b.W a.Below → a.Below ⊆ b.Below := by
    intro a b hdb
    have hpc : IsPathConnected a.Below :=
      isPathConnected_pathComponentIn (a.bot_mem_Below hx hy ⟨le_rfl, hx.le⟩).source_mem
    have hsub : a.Below ⊆ rectBox x0 x1 y0 y1 \ b.W := fun z hz =>
      ⟨(pathComponentIn_subset hz).1, Set.disjoint_right.mp hdb hz⟩
    exact hpc.subset_pathComponentIn (a.bot_mem_Below hx hy ⟨le_rfl, hx.le⟩) hsub
  have hne : c1.Below ≠ c2.Below := by
    intro heq
    have htop_not : (x0, y1) ∉ c1.Below :=
      Set.disjoint_right.mp (c1.disjoint_Below_Above hx hy) (c1.top_mem_Above hx hy ⟨le_rfl, hx.le⟩)
    obtain ⟨t0, _, hpW1, hpClos, _⟩ := exists_mem_W_on_segment c1.isClosed_W
      (c1.bot_mem_Below hx hy ⟨le_rfl, hx.le⟩) ⟨⟨le_rfl, hx.le⟩, hy.le, le_rfl⟩
      (c1.top_notMem_W x0) htop_not
    set p : Plane := ((1 - t0) * x0 + t0 * x0, (1 - t0) * y0 + t0 * y1)
    change p ∈ closure c1.Below at hpClos
    rw [heq] at hpClos
    have hp_box : p ∈ rectBox x0 x1 y0 y1 \ c2.W := by
      rcases hpW1 with ⟨s, hs⟩
      change c1.α s = p at hs
      refine ⟨?_, Set.disjoint_left.mp hdisj ⟨s, hs⟩⟩
      rw [← hs]
      exact ⟨(c1.hmem s).1, (c1.hmem s).2.1.le, (c1.hmem s).2.2.le⟩
    have hp_notB2 : p ∉ c2.Below := fun h => by
      rw [← heq] at h
      exact (pathComponentIn_subset h).2 hpW1
    obtain ⟨r, hr, hball⟩ := pathComponentIn_rect_ball c2.isClosed_W (mem_pathComponentIn_self hp_box)
    obtain ⟨y, hyB2, hy_ball⟩ := Metric.mem_closure_iff.mp hpClos r hr
    have hy_in : y ∈ pathComponentIn (rectBox x0 x1 y0 y1 \ c2.W) p :=
      hball ⟨by rwa [Metric.mem_ball, dist_comm], (pathComponentIn_subset hyB2).1⟩
    exact hp_notB2 (hyB2.trans hy_in.symm)
  have hW2_sub : c2.W ⊆ rectBox x0 x1 y0 y1 \ c1.W := by
    rintro p ⟨s, rfl⟩
    exact ⟨⟨(c2.hmem s).1, (c2.hmem s).2.1.le, (c2.hmem s).2.2.le⟩,
      Set.disjoint_right.mp hdisj ⟨s, rfl⟩⟩
  rcases connected_subset_or_disjoint_rect_comp c1.isClosed_W c2.isConnected_W hW2_sub
    (z := (x0, y0)) with hW2_in | hW2_out
  · right
    have hW2_disjA1 : Disjoint c2.W c1.Above :=
      Disjoint.mono_left hW2_in (c1.disjoint_Below_Above hx hy)
    have hA1_sub_A2 : c1.Above ⊆ c2.Above := by
      have hpc : IsPathConnected c1.Above :=
        isPathConnected_pathComponentIn (c1.top_mem_Above hx hy ⟨le_rfl, hx.le⟩).source_mem
      have hsub : c1.Above ⊆ rectBox x0 x1 y0 y1 \ c2.W := fun z hz =>
        ⟨(pathComponentIn_subset hz).1, Set.disjoint_right.mp hW2_disjA1 hz⟩
      exact hpc.subset_pathComponentIn (c1.top_mem_Above hx hy ⟨le_rfl, hx.le⟩) hsub
    have hbot_notA1 : (x0, y0) ∉ c1.Above :=
      Set.disjoint_left.mp (c1.disjoint_Below_Above hx hy) (c1.bot_mem_Below hx hy ⟨le_rfl, hx.le⟩)
    obtain ⟨t0, _, hpW1, hpClosA1, _⟩ := exists_mem_W_on_segment c1.isClosed_W
      (c1.top_mem_Above hx hy ⟨le_rfl, hx.le⟩) ⟨⟨le_rfl, hx.le⟩, le_rfl, hy.le⟩
      (c1.bot_notMem_W x0) hbot_notA1
    set p : Plane := ((1 - t0) * x0 + t0 * x0, (1 - t0) * y1 + t0 * y0)
    have hpClosA2 : p ∈ closure c2.Above := closure_mono hA1_sub_A2 hpClosA1
    have hp_notB2 : p ∉ c2.Below := by
      intro hpB2
      obtain ⟨r, hr, hball⟩ := pathComponentIn_rect_ball c2.isClosed_W hpB2
      obtain ⟨y, hyA2, hy_ball⟩ := Metric.mem_closure_iff.mp hpClosA2 r hr
      have hyB2 : y ∈ c2.Below :=
        hball ⟨by rwa [Metric.mem_ball, dist_comm], (pathComponentIn_subset hyA2).1⟩
      exact Set.disjoint_left.mp (c2.disjoint_Below_Above hx hy) hyB2 hyA2
    have hW1_sub : c1.W ⊆ rectBox x0 x1 y0 y1 \ c2.W := by
      rintro q ⟨s, rfl⟩
      exact ⟨⟨(c1.hmem s).1, (c1.hmem s).2.1.le, (c1.hmem s).2.2.le⟩,
        Set.disjoint_left.mp hdisj ⟨s, rfl⟩⟩
    have hW1_disjB2 : Disjoint c1.W c2.Below := by
      rcases connected_subset_or_disjoint_rect_comp c2.isClosed_W c1.isConnected_W hW1_sub
        (z := (x0, y0)) with hW1_in | hW1_out
      · exact (hp_notB2 (hW1_in hpW1)).elim
      · exact hW1_out
    exact ssubset_iff_subset_ne.mpr ⟨hsub_of_disj c2 c1 hW1_disjB2, hne.symm⟩
  · left
    exact ssubset_iff_subset_ne.mpr ⟨hsub_of_disj c1 c2 hW2_out, hne⟩

private lemma Crossing.W_subset_Below_of_ssubset {x0 x1 y0 y1 : ℝ} (hx : x0 < x1) (hy : y0 < y1)
    (c1 c2 : Crossing x0 x1 y0 y1) (hdisj : Disjoint c1.W c2.W)
    (hss : c1.Below ⊂ c2.Below) : c1.W ⊆ c2.Below := by
  have hW1_sub : c1.W ⊆ rectBox x0 x1 y0 y1 \ c2.W := by
    rintro p ⟨s, rfl⟩
    exact ⟨⟨(c1.hmem s).1, (c1.hmem s).2.1.le, (c1.hmem s).2.2.le⟩,
      Set.disjoint_left.mp hdisj ⟨s, rfl⟩⟩
  rcases connected_subset_or_disjoint_rect_comp c2.isClosed_W c1.isConnected_W hW1_sub
    (z := (x0, y0)) with h1 | h2
  · exact h1
  · exfalso
    have hpc : IsPathConnected c2.Below :=
      isPathConnected_pathComponentIn (c2.bot_mem_Below hx hy ⟨le_rfl, hx.le⟩).source_mem
    have hsub : c2.Below ⊆ rectBox x0 x1 y0 y1 \ c1.W := fun z hz =>
      ⟨(pathComponentIn_subset hz).1, Set.disjoint_right.mp h2 hz⟩
    have hle : c2.Below ⊆ c1.Below :=
      hpc.subset_pathComponentIn (c2.bot_mem_Below hx hy ⟨le_rfl, hx.le⟩) hsub
    exact hss.2 hle

private lemma exists_gap_K_point {x0 x1 y0 y1 : ℝ} (hx : x0 < x1) (hy : y0 < y1)
    {K : Set Plane} (c1 c2 : Crossing x0 x1 y0 y1)
    (hc1_U : c1.W ⊆ Kᶜ) (hc2_U : c2.W ⊆ Kᶜ)
    (hdiff : ∀ p ∈ c1.W, ∀ q ∈ c2.W, ¬ JoinedIn Kᶜ p q)
    (hss : c1.Below ⊂ c2.Below) :
    ∃ y ∈ Ioo y0 y1, ((x0 + x1) / 2, y) ∈ K ∧
      ((x0 + x1) / 2, y) ∈ c2.Below \ (c1.Below ∪ c1.W) := by
  set xm : ℝ := (x0 + x1) / 2
  have hxm_mem : xm ∈ Icc x0 x1 := ⟨by dsimp [xm]; linarith, by dsimp [xm]; linarith⟩
  have hdisj : Disjoint c1.W c2.W := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact hdiff p hp1 p hp2 (JoinedIn.refl (hc1_U hp1))
  have hW1_in_B2 : c1.W ⊆ c2.Below := c1.W_subset_Below_of_ssubset hx hy c2 hdisj hss
  have hbot_B1 : (xm, y0) ∈ c1.Below := c1.bot_mem_Below hx hy hxm_mem
  have htop_A1 : (xm, y1) ∈ c1.Above := c1.top_mem_Above hx hy hxm_mem
  have htop_notB1 : (xm, y1) ∉ c1.Below :=
    Set.disjoint_right.mp (c1.disjoint_Below_Above hx hy) htop_A1
  obtain ⟨t_hit, ht_hit, hp_hit, _, _⟩ := exists_mem_W_on_segment c1.isClosed_W hbot_B1
    ⟨hxm_mem, hy.le, le_rfl⟩ (c1.top_notMem_W xm) htop_notB1
  let S : Set ℝ := {y | y ∈ Icc y0 y1 ∧ (xm, y) ∈ c1.W}
  have hS_ne : S.Nonempty := by
    refine ⟨(1 - t_hit) * y0 + t_hit * y1, ⟨by nlinarith [ht_hit.1, ht_hit.2],
      by nlinarith [ht_hit.1, ht_hit.2]⟩, ?_⟩
    convert hp_hit using 2
    ring
  have hS_bdd : BddAbove S := ⟨y1, fun y hy => hy.1.2⟩
  set y1' : ℝ := sSup S
  have hy1'_mem : y1' ∈ S := by
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (c1.isClosed_W.preimage (continuous_const.prodMk continuous_id))
    exact hS_closed.csSup_mem hS_ne hS_bdd
  have hy1'_in_B2 : (xm, y1') ∈ c2.Below := hW1_in_B2 hy1'_mem.2
  have hy1'_lt_y1 : y1' < y1 := by
    rcases hy1'_mem.2 with ⟨s, hs⟩
    have h2 : (c1.α s).2 = y1' := congrArg Prod.snd hs
    rw [← h2]; exact (c1.hmem s).2.2
  have hy0_lt_y1' : y0 < y1' := by
    rcases hy1'_mem.2 with ⟨s, hs⟩
    have h2 : (c1.α s).2 = y1' := congrArg Prod.snd hs
    rw [← h2]; exact (c1.hmem s).2.1
  have htop_notB2 : (xm, y1) ∉ c2.Below :=
    Set.disjoint_right.mp (c2.disjoint_Below_Above hx hy) (c2.top_mem_Above hx hy hxm_mem)
  obtain ⟨t2, ht2, hp2_W2, _, hseg_B2⟩ := exists_mem_W_on_segment c2.isClosed_W hy1'_in_B2
    ⟨hxm_mem, hy.le, le_rfl⟩ (c2.top_notMem_W xm) htop_notB2
  set y2' : ℝ := (1 - t2) * y1' + t2 * y1
  have hy1'_lt_y2' : y1' < y2' := by nlinarith [ht2.1, ht2.2, hy1'_lt_y1]
  have hy2'_lt_y1 : y2' < y1 := by nlinarith [ht2.1, ht2.2, hy1'_lt_y1]
  have hp2_mem : (xm, y2') ∈ c2.W := by convert hp2_W2 using 2; ring
  have hnot_sub_U : ¬ ({xm} ×ˢ Icc y1' y2' ⊆ Kᶜ) := by
    intro hsub
    have hpc : IsPathConnected ({xm} ×ˢ Icc y1' y2') :=
      ((convex_singleton xm).prod (convex_Icc y1' y2')).isPathConnected
        ⟨(xm, y1'), mem_singleton xm, le_rfl, hy1'_lt_y2'.le⟩
    have hjoin : JoinedIn Kᶜ (xm, y1') (xm, y2') :=
      hpc.subset_pathComponentIn (x := (xm, y1')) ⟨mem_singleton xm, le_rfl, hy1'_lt_y2'.le⟩
        hsub ⟨mem_singleton xm, hy1'_lt_y2'.le, le_rfl⟩
    exact hdiff (xm, y1') hy1'_mem.2 (xm, y2') hp2_mem hjoin
  rw [Set.not_subset] at hnot_sub_U
  obtain ⟨⟨ux, uy⟩, ⟨hux, huy1, huy2⟩, huK⟩ := hnot_sub_U
  rw [mem_singleton_iff] at hux; subst hux
  rw [mem_compl_iff, not_not] at huK
  have huy1_lt : y1' < uy := lt_of_le_of_ne huy1 (fun h => by subst h; exact hc1_U hy1'_mem.2 huK)
  have huy2_lt : uy < y2' := lt_of_le_of_ne huy2 (fun h => by subst h; exact hc2_U hp2_mem huK)
  refine ⟨uy, ⟨hy0_lt_y1'.trans huy1_lt, huy2_lt.trans hy2'_lt_y1⟩, huK, ?_, ?_⟩
  · let t : ℝ := (uy - y1') / (y1 - y1')
    have ht_ge : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht_lt : t < t2 := by
      rw [div_lt_iff₀ (by linarith : 0 < y1 - y1')]
      dsimp [y2'] at huy2_lt; linarith
    have hpt := hseg_B2 t ⟨ht_ge, ht_lt⟩
    have heq_pt : ((1 - t) * (xm, y1').1 + t * (xm, y1).1,
        (1 - t) * (xm, y1').2 + t * (xm, y1).2) = (xm, uy) := by
      ext
      · dsimp only; ring
      · dsimp only [t]; field_simp [show y1 - y1' ≠ 0 by linarith]; ring
    exact heq_pt ▸ hpt
  · rintro (huB1 | huW1)
    · have hseg_noW1 : ∀ y ∈ Ioc y1' y1, (xm, y) ∉ c1.W := fun y hy_mem hW =>
        (not_le_of_gt hy_mem.1) (le_csSup hS_bdd ⟨⟨hy0_lt_y1'.le.trans hy_mem.1.le, hy_mem.2⟩, hW⟩)
      have hpc : IsPathConnected ({xm} ×ˢ Icc uy y1) :=
        ((convex_singleton xm).prod (convex_Icc uy y1)).isPathConnected
          ⟨(xm, uy), mem_singleton xm, le_rfl, (huy2_lt.trans hy2'_lt_y1).le⟩
      have hsub : {xm} ×ˢ Icc uy y1 ⊆ rectBox x0 x1 y0 y1 \ c1.W := by
        rintro ⟨a, b⟩ ⟨ha, hb1, hb2⟩
        rw [mem_singleton_iff] at ha; subst ha
        exact ⟨⟨hxm_mem, (hy0_lt_y1'.trans huy1_lt).le.trans hb1, hb2⟩,
          hseg_noW1 b ⟨huy1_lt.trans_le hb1, hb2⟩⟩
      have hjoin : JoinedIn (rectBox x0 x1 y0 y1 \ c1.W) (xm, uy) (xm, y1) :=
        hpc.subset_pathComponentIn (x := (xm, uy))
          ⟨mem_singleton xm, le_rfl, (huy2_lt.trans hy2'_lt_y1).le⟩ hsub
          ⟨mem_singleton xm, (huy2_lt.trans hy2'_lt_y1).le, le_rfl⟩
      exact htop_notB1 (huB1.trans hjoin)
    · exact (not_le_of_gt huy1_lt)
        (le_csSup hS_bdd ⟨⟨(hy0_lt_y1'.trans huy1_lt).le, (huy2_lt.trans hy2'_lt_y1).le⟩, huW1⟩)

private lemma sort_crossings {x0 x1 y0 y1 : ℝ} (hx : x0 < x1) (hy : y0 < y1)
    {M : ℕ} (c : Fin M → Crossing x0 x1 y0 y1)
    (hdisj : ∀ i j : Fin M, i ≠ j → Disjoint (c i).W (c j).W) :
    ∃ perm : Fin M → Fin M, Function.Injective perm ∧
      ∀ i j : Fin M, i < j → (c (perm i)).Below ⊂ (c (perm j)).Below := by
  let lt : Fin M → Fin M → Prop := fun i j => (c i).Below ⊂ (c j).Below
  let _ : DecidableRel lt := fun _ _ => Classical.propDecidable _
  let rank : Fin M → ℕ := fun i => (Finset.univ.filter (fun k => lt k i)).card
  have hlt_rank : ∀ i j : Fin M, lt i j → rank i < rank j := by
    intro i j hij
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun k hk => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans hij
    · have hi : i ∈ Finset.univ.filter (fun k => lt k j) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hij
      rw [← heq] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi.2 subset_rfl
  have hrank_lt : ∀ i : Fin M, rank i < M := by
    intro i
    calc rank i < (Finset.univ : Finset (Fin M)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
          have hi : i ∈ Finset.univ.filter (fun k => lt k i) := by rw [heq]; exact Finset.mem_univ i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi.2 subset_rfl
      _ = M := Fintype.card_fin M
  let rankFin : Fin M → Fin M := fun i => ⟨rank i, hrank_lt i⟩
  have hrank_inj : Function.Injective rankFin := by
    intro i j hij
    by_contra hne
    have hval : rank i = rank j := congrArg Fin.val hij
    rcases (c i).below_trichotomy hx hy (c j) (hdisj i j hne) with h1 | h2
    · exact (hlt_rank i j h1).ne hval
    · exact (hlt_rank j i h2).ne hval.symm
  have hrank_bij : Function.Bijective rankFin :=
    (Finite.injective_iff_bijective).mp hrank_inj
  let e := Equiv.ofBijective rankFin hrank_bij
  refine ⟨e.symm, e.symm.injective, fun i j hij => ?_⟩
  have hne : e.symm i ≠ e.symm j := fun h => hij.ne (e.symm.injective h)
  rcases (c (e.symm i)).below_trichotomy hx hy (c (e.symm j)) (hdisj _ _ hne) with h1 | h2
  · exact h1
  · exfalso
    have hlt := hlt_rank (e.symm j) (e.symm i) h2
    have h1' : rank (e.symm j) = j.val := congrArg Fin.val (e.apply_symm_apply j)
    have h2' : rank (e.symm i) = i.val := congrArg Fin.val (e.apply_symm_apply i)
    omega

private lemma strip_crossings_card_le {γ : ℝ≥0 → Plane} (hγ : Continuous γ)
    {x0 x1 y0 y1 : ℝ} (hx : x0 < x1) (hy : y0 < y1)
    (hK_y : ∀ t ∈ Icc (0 : ℝ≥0) 1, (γ t).2 ∈ Ioo y0 y1) :
    ∃ N : ℕ, ∀ (M : ℕ) (c : Fin M → Crossing x0 x1 y0 y1),
      (∀ i, (c i).W ⊆ (γ '' Icc 0 1)ᶜ) →
      (∀ i j, i ≠ j → ∀ p ∈ (c i).W, ∀ q ∈ (c j).W, ¬ JoinedIn (γ '' Icc 0 1)ᶜ p q) →
      M ≤ N + 1 := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hγ.continuousOn : ContinuousOn γ (Icc (0 : ℝ≥0) 1))
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc
    ((x1 - x0) / 4) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have : N = 0 := by omega
    subst this
    linarith [div_pos one_pos hδ]
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hinv : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNR]; linarith [(div_lt_iff₀ hδ).mp hN]
  refine ⟨N, fun M c hcU hdiff => ?_⟩
  by_cases hM : M ≤ 1
  · omega
  have hdisj : ∀ i j : Fin M, i ≠ j → Disjoint (c i).W (c j).W := fun i j hij => by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact hdiff i j hij p hp1 p hp2 (JoinedIn.refl (hcU i hp1))
  obtain ⟨perm, hperm_inj, hperm_mono⟩ := sort_crossings hx hy c hdisj
  let J : Fin N → Set ℝ≥0 := fun k =>
    Icc (⟨(k.val : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg _) hNR.le⟩ : ℝ≥0)
        ⟨((k.val + 1 : ℕ) : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg _) hNR.le⟩
  let Kpiece : Fin N → Set Plane := fun k => γ '' J k
  have hJ_sub : ∀ k : Fin N, J k ⊆ Icc (0 : ℝ≥0) 1 := by
    intro k t ht
    refine ⟨zero_le, ?_⟩
    have ht2 : (t : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) / (N : ℝ) := ht.2
    change (t : ℝ) ≤ 1
    exact ht2.trans ((div_le_one hNR).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt k.isLt)))
  have hK_cov : γ '' Icc (0 : ℝ≥0) 1 ⊆ ⋃ k : Fin N, Kpiece k := by
    rintro _ ⟨t, ht, rfl⟩
    let k0 : ℕ := min (N - 1) ⌊(t : ℝ) * (N : ℝ)⌋₊
    have hk0_lt : k0 < N := lt_of_le_of_lt (min_le_left _ _) (by omega)
    refine mem_iUnion.mpr ⟨⟨k0, hk0_lt⟩, t, ⟨?_, ?_⟩, rfl⟩
    · change (k0 : ℝ) / (N : ℝ) ≤ (t : ℝ)
      rw [div_le_iff₀ hNR]
      calc (k0 : ℝ) ≤ (⌊(t : ℝ) * (N : ℝ)⌋₊ : ℝ) := by exact_mod_cast min_le_right _ _
        _ ≤ (t : ℝ) * (N : ℝ) := Nat.floor_le (mul_nonneg t.2 hNR.le)
    · change (t : ℝ) ≤ ((k0 + 1 : ℕ) : ℝ) / (N : ℝ)
      rw [le_div_iff₀ hNR]
      by_cases hmin : N - 1 ≤ ⌊(t : ℝ) * (N : ℝ)⌋₊
      · have hk0_eq : k0 = N - 1 := min_eq_left hmin
        have hsucc : k0 + 1 = N := by omega
        rw [hsucc]
        have ht1 : (t : ℝ) ≤ 1 := ht.2
        nlinarith
      · have hk0_eq : k0 = ⌊(t : ℝ) * (N : ℝ)⌋₊ := min_eq_right (le_of_not_ge hmin)
        rw [hk0_eq, Nat.cast_add, Nat.cast_one]
        exact (Nat.lt_floor_add_one _).le
  have hK_conn : ∀ k : Fin N, IsConnected (Kpiece k) := fun k =>
    (isConnected_Icc (by
      change (k.val : ℝ) / (N : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) / (N : ℝ)
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k.val) hNR.le)).image
      γ hγ.continuousOn
  have hK_diam : ∀ k : Fin N, ∀ p ∈ Kpiece k, ∀ q ∈ Kpiece k, dist p q < (x1 - x0) / 4 := by
    rintro k _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    apply hδ_unif s (hJ_sub k hs) t (hJ_sub k ht)
    change |(s : ℝ) - (t : ℝ)| < δ
    have hs1 : (k.val : ℝ) / (N : ℝ) ≤ (s : ℝ) := hs.1
    have hs2 : (s : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) / (N : ℝ) := hs.2
    have ht1 : (k.val : ℝ) / (N : ℝ) ≤ (t : ℝ) := ht.1
    have ht2 : (t : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) / (N : ℝ) := ht.2
    have hdiff_le : |(s : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) := by
      rw [abs_le]
      have hsub : ((k.val + 1 : ℕ) : ℝ) / (N : ℝ) - (k.val : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        push_cast; ring
      constructor <;> linarith
    exact lt_of_le_of_lt hdiff_le hinv
  have hgap : ∀ i : Fin (M - 1), ∃ k : Fin N,
      Kpiece k ⊆ (c (perm ⟨i.val + 1, by omega⟩)).Below \
        ((c (perm ⟨i.val, by omega⟩)).Below ∪ (c (perm ⟨i.val, by omega⟩)).W) := by
    intro i
    let i0 : Fin M := ⟨i.val, by omega⟩
    let i1 : Fin M := ⟨i.val + 1, by omega⟩
    have hi01 : i0 < i1 := Nat.lt_succ_self i.val
    have hss := hperm_mono i0 i1 hi01
    have hne : perm i0 ≠ perm i1 := fun h => hi01.ne (hperm_inj h)
    obtain ⟨y, _, hyK, hyGap⟩ := exists_gap_K_point hx hy (c (perm i0)) (c (perm i1))
      (hcU (perm i0)) (hcU (perm i1)) (hdiff (perm i0) (perm i1) hne) hss
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hK_cov hyK)
    refine ⟨k, ?_⟩
    have hK_box : Kpiece k ⊆ rectBox x0 x1 y0 y1 := by
      rintro p hp
      rcases hp with ⟨t, ht, rfl⟩
      have hd := hK_diam k (γ t) ⟨t, ht, rfl⟩ ((x0 + x1) / 2, y) hk
      rw [Prod.dist_eq, Real.dist_eq] at hd
      have hxd := (max_lt_iff.mp hd).1
      have hy_ioo := hK_y t (hJ_sub k ht)
      exact ⟨⟨by linarith [(abs_lt.mp hxd).1], by linarith [(abs_lt.mp hxd).2]⟩,
        hy_ioo.1.le, hy_ioo.2.le⟩
    have hK_sub_K : Kpiece k ⊆ γ '' Icc 0 1 := fun _ ⟨t, ht, hp⟩ => ⟨t, hJ_sub k ht, hp⟩
    have hK_disj1 : Kpiece k ⊆ rectBox x0 x1 y0 y1 \ (c (perm i0)).W := fun p hp =>
      ⟨hK_box hp, fun hW => hcU (perm i0) hW (hK_sub_K hp)⟩
    have hK_disj2 : Kpiece k ⊆ rectBox x0 x1 y0 y1 \ (c (perm i1)).W := fun p hp =>
      ⟨hK_box hp, fun hW => hcU (perm i1) hW (hK_sub_K hp)⟩
    have hK_in_B1 : Kpiece k ⊆ (c (perm i1)).Below := by
      rcases connected_subset_or_disjoint_rect_comp (c (perm i1)).isClosed_W (hK_conn k)
        hK_disj2 (z := (x0, y0)) with h1 | h2
      · exact h1
      · exact (Set.disjoint_left.mp h2 hk hyGap.1).elim
    have hK_out_B0 : Disjoint (Kpiece k) (c (perm i0)).Below := by
      rcases connected_subset_or_disjoint_rect_comp (c (perm i0)).isClosed_W (hK_conn k)
        hK_disj1 (z := (x0, y0)) with h1 | h2
      · exact (hyGap.2 (Or.inl (h1 hk))).elim
      · exact h2
    intro p hp
    exact ⟨hK_in_B1 hp, fun h => h.elim (Set.disjoint_left.mp hK_out_B0 hp) (hK_disj1 hp).2⟩
  choose f hf using hgap
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hne_K : (Kpiece (f a)).Nonempty := (hK_conn (f a)).nonempty
    obtain ⟨p, hp⟩ := hne_K
    have hpa := hf a hp
    have hpb := hf b (hab ▸ hp)
    have hle : (c (perm ⟨a.val + 1, by omega⟩)).Below ⊆ (c (perm ⟨b.val, by omega⟩)).Below := by
      by_cases heq : a.val + 1 = b.val
      · have : (⟨a.val + 1, by omega⟩ : Fin M) = ⟨b.val, by omega⟩ := Fin.ext heq
        rw [this]
      · exact (hperm_mono ⟨a.val + 1, by omega⟩ ⟨b.val, by omega⟩ (by
          show a.val + 1 < b.val; omega)).1
    exact hpb.2 (Or.inl (hle hpa.1))
  have hcard : Fintype.card (Fin (M - 1)) ≤ Fintype.card (Fin N) :=
    Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin] at hcard
  omega

private lemma extract_crossing {x0 x1 y0 y1 : ℝ} (hx : x0 < x1)
    {U : Set Plane} {u v : Plane} (hp : JoinedIn U u v)
    (hsub_y : ∀ z ∈ pathComponentIn U u, z.2 ∈ Ioo y0 y1)
    (hu : u.1 ≤ x0) (hv : x1 ≤ v.1) :
    ∃ c : Crossing x0 x1 y0 y1, c.W ⊆ pathComponentIn U u := by
  obtain ⟨p, hpU⟩ := hp
  have hp_comp : ∀ s : I, p s ∈ pathComponentIn U u := fun s => by
    let f : I → I := fun t => ⟨(t : ℝ) * (s : ℝ), mul_nonneg t.2.1 s.2.1,
      mul_le_one₀ t.2.2 s.2.1 s.2.2⟩
    have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
    exact ⟨⟨⟨p ∘ f, p.continuous.comp hf⟩, by simp [f, p.source], by simp [f]⟩, fun t => hpU (f t)⟩
  let S1 : Set ℝ := {t | ∃ ht : t ∈ Icc (0 : ℝ) 1, x1 ≤ (p ⟨t, ht⟩).1}
  have h1S1 : (1 : ℝ) ∈ S1 := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    have hp1 : (p ⟨1, zero_le_one, le_rfl⟩).1 = v.1 := congrArg Prod.fst p.target
    linarith
  have hS1_bdd : BddBelow S1 := ⟨0, fun t ht => ht.1.1⟩
  set t1 : ℝ := sInf S1
  have ht1_mem : t1 ∈ Icc (0 : ℝ) 1 := ⟨le_csInf ⟨1, h1S1⟩ (fun t ht => ht.1.1), csInf_le hS1_bdd h1S1⟩
  have hS1_closed : IsClosed S1 := by
    have : S1 = (fun t : ℝ => (p ⟨max 0 (min t 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩).1) ⁻¹' Ici x1 ∩ Icc 0 1 := by
      ext t
      simp only [S1, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici]
      constructor
      · rintro ⟨ht, hle⟩
        refine ⟨?_, ht⟩
        have heq : (⟨max 0 (min t 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩ : I) = ⟨t, ht⟩ :=
          Subtype.ext (by dsimp only; rw [min_eq_left ht.2, max_eq_right ht.1])
        rwa [heq]
      · rintro ⟨hle, ht⟩
        refine ⟨ht, ?_⟩
        have heq : (⟨max 0 (min t 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩ : I) = ⟨t, ht⟩ :=
          Subtype.ext (by dsimp only; rw [min_eq_left ht.2, max_eq_right ht.1])
        rwa [← heq]
    rw [this]
    refine (isClosed_Ici.preimage ?_).inter isClosed_Icc
    exact (continuous_fst.comp p.continuous).comp
      ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)
  have ht1_S1 : t1 ∈ S1 := hS1_closed.csInf_mem ⟨1, h1S1⟩ hS1_bdd
  have ht1_pos : 0 < t1 := lt_of_le_of_ne ht1_mem.1 (fun h => by
    have heq : (⟨t1, ht1_mem⟩ : I) = 0 := Subtype.ext h.symm
    have hge : x1 ≤ (p 0).1 := by
      rcases ht1_S1 with ⟨_, hge⟩; rwa [← heq]
    have hp0 : (p 0).1 = u.1 := congrArg Prod.fst p.source
    linarith)
  have ht1_eq : (p ⟨t1, ht1_mem⟩).1 = x1 := by
    apply le_antisymm _ ht1_S1.2
    by_contra hgt
    push Not at hgt
    have hcont : ContinuousAt (fun s : I => (p s).1) ⟨t1, ht1_mem⟩ :=
      (continuous_fst.comp p.continuous).continuousAt
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont ((p ⟨t1, ht1_mem⟩).1 - x1) (by linarith)
    let t' : ℝ := max 0 (t1 - δ / 2)
    have ht'_lt : t' < t1 := max_lt ht1_pos (by linarith)
    have ht'_mem : t' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht'_lt.le.trans ht1_mem.2⟩
    have hdist : dist (⟨t', ht'_mem⟩ : I) ⟨t1, ht1_mem⟩ < δ := by
      change |t' - t1| < δ
      rw [abs_of_neg (sub_neg.mpr ht'_lt)]
      have : t1 - δ / 2 ≤ t' := le_max_right _ _
      linarith
    have hlt := hδ_lt hdist
    rw [Real.dist_eq] at hlt
    have hge : x1 ≤ (p ⟨t', ht'_mem⟩).1 := by linarith [(abs_lt.mp hlt).1]
    exact (not_le_of_gt ht'_lt) (csInf_le hS1_bdd ⟨ht'_mem, hge⟩)
  let S0 : Set ℝ := {t | ∃ ht : t ∈ Icc (0 : ℝ) t1, (p ⟨t, ht.1, ht.2.trans ht1_mem.2⟩).1 ≤ x0}
  have h0S0 : (0 : ℝ) ∈ S0 := by
    refine ⟨⟨le_rfl, ht1_mem.1⟩, ?_⟩
    have hp0 : (p ⟨0, le_rfl, ht1_mem.1.trans ht1_mem.2⟩).1 = u.1 := congrArg Prod.fst p.source
    linarith
  have hS0_bdd : BddAbove S0 := ⟨t1, fun t ht => ht.1.2⟩
  set t0 : ℝ := sSup S0
  have ht0_mem : t0 ∈ Icc (0 : ℝ) t1 := ⟨le_csSup hS0_bdd h0S0, csSup_le ⟨0, h0S0⟩ (fun t ht => ht.1.2)⟩
  have ht0_I : t0 ∈ Icc (0 : ℝ) 1 := ⟨ht0_mem.1, ht0_mem.2.trans ht1_mem.2⟩
  have hS0_closed : IsClosed S0 := by
    have : S0 = (fun t : ℝ => (p ⟨max 0 (min t 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩).1) ⁻¹' Iic x0 ∩ Icc 0 t1 := by
      ext t
      simp only [S0, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨ht, hle⟩
        refine ⟨?_, ht⟩
        have heq : (⟨max 0 (min t 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩ : I) =
            ⟨t, ht.1, ht.2.trans ht1_mem.2⟩ :=
          Subtype.ext (by dsimp only; rw [min_eq_left (ht.2.trans ht1_mem.2), max_eq_right ht.1])
        rwa [heq]
      · rintro ⟨hle, ht⟩
        refine ⟨ht, ?_⟩
        have heq : (⟨max 0 (min t 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩ : I) =
            ⟨t, ht.1, ht.2.trans ht1_mem.2⟩ :=
          Subtype.ext (by dsimp only; rw [min_eq_left (ht.2.trans ht1_mem.2), max_eq_right ht.1])
        rwa [← heq]
    rw [this]
    refine (isClosed_Iic.preimage ?_).inter isClosed_Icc
    exact (continuous_fst.comp p.continuous).comp
      ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)
  have ht0_S0 : t0 ∈ S0 := hS0_closed.csSup_mem ⟨0, h0S0⟩ hS0_bdd
  have ht0_lt_t1 : t0 < t1 := lt_of_le_of_ne ht0_mem.2 (fun h => by
    have heq : (⟨t0, ht0_I⟩ : I) = ⟨t1, ht1_mem⟩ := Subtype.ext h
    have hle : (p ⟨t1, ht1_mem⟩).1 ≤ x0 := by
      rcases ht0_S0 with ⟨_, hle⟩; rwa [← heq]
    linarith)
  have ht0_eq : (p ⟨t0, ht0_I⟩).1 = x0 := by
    apply le_antisymm ht0_S0.2
    by_contra hlt
    push Not at hlt
    have hcont : ContinuousAt (fun s : I => (p s).1) ⟨t0, ht0_I⟩ :=
      (continuous_fst.comp p.continuous).continuousAt
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont (x0 - (p ⟨t0, ht0_I⟩).1) (by linarith)
    let t' : ℝ := min t1 (t0 + δ / 2)
    have ht'_gt : t0 < t' := lt_min ht0_lt_t1 (by linarith)
    have ht'_mem : t' ∈ Icc (0 : ℝ) t1 := ⟨ht0_mem.1.trans ht'_gt.le, min_le_left _ _⟩
    have hdist : dist (⟨t', ht'_mem.1, ht'_mem.2.trans ht1_mem.2⟩ : I) ⟨t0, ht0_I⟩ < δ := by
      change |t' - t0| < δ
      rw [abs_of_pos (sub_pos.mpr ht'_gt)]
      have : t' ≤ t0 + δ / 2 := min_le_right _ _
      linarith
    have hlt' := hδ_lt hdist
    rw [Real.dist_eq] at hlt'
    have hle : (p ⟨t', ht'_mem.1, ht'_mem.2.trans ht1_mem.2⟩).1 ≤ x0 := by
      linarith [(abs_lt.mp hlt').2]
    exact (not_le_of_gt ht'_gt) (le_csSup hS0_bdd ⟨ht'_mem, hle⟩)
  let reparam : I → I := fun s =>
    ⟨(1 - (s : ℝ)) * t0 + (s : ℝ) * t1,
      by nlinarith [s.2.1, s.2.2, ht0_mem.1, ht1_mem.1],
      by nlinarith [s.2.1, s.2.2, ht0_I.2, ht1_mem.2]⟩
  have hreparam_cont : Continuous reparam := by
    apply Continuous.subtype_mk; fun_prop
  refine ⟨⟨p ∘ reparam, p.continuous.comp hreparam_cont, fun s => ⟨⟨?_, ?_⟩, hsub_y _ (hp_comp _)⟩, ?_, ?_⟩, ?_⟩
  · by_cases hs0 : (s : ℝ) = 0
    · have : reparam s = ⟨t0, ht0_I⟩ := Subtype.ext (by simp [reparam, hs0])
      simp [this, ht0_eq]
    · have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
      have hgt : t0 < (reparam s : ℝ) := by dsimp [reparam]; nlinarith [ht0_lt_t1, hs_pos]
      have hle : (reparam s : ℝ) ≤ t1 := by dsimp [reparam]; nlinarith [ht0_lt_t1, s.2.2]
      by_contra hlt_x0
      push Not at hlt_x0
      exact (not_le_of_gt hgt) (le_csSup hS0_bdd ⟨⟨ht0_mem.1.trans hgt.le, hle⟩, hlt_x0.le⟩)
  · by_cases hs1 : (s : ℝ) = 1
    · have : reparam s = ⟨t1, ht1_mem⟩ := Subtype.ext (by simp [reparam, hs1])
      simp [this, ht1_eq]
    · have hs_lt1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 hs1
      have hlt : (reparam s : ℝ) < t1 := by dsimp [reparam]; nlinarith [ht0_lt_t1, hs_lt1]
      by_contra hgt_x1
      push Not at hgt_x1
      exact (not_le_of_gt hlt) (csInf_le hS1_bdd ⟨(reparam s).2, hgt_x1.le⟩)
  · have : reparam 0 = ⟨t0, ht0_I⟩ := Subtype.ext (by simp [reparam])
    simp [this, ht0_eq]
  · have : reparam 1 = ⟨t1, ht1_mem⟩ := Subtype.ext (by simp [reparam])
    simp [this, ht1_eq]
  · rintro _ ⟨s, rfl⟩
    exact hp_comp (reparam s)

private lemma finite_strip_components {γ : ℝ≥0 → Plane} (hγ : Continuous γ)
    {x0 x1 y0 y1 : ℝ} (hx : x0 < x1) (hy : y0 < y1)
    (hK_y : ∀ t ∈ Icc (0 : ℝ≥0) 1, (γ t).2 ∈ Ioo y0 y1) :
    let U := (γ '' Icc 0 1)ᶜ
    {C : Set Plane | (∃ x ∈ U, C = pathComponentIn U x) ∧
      (∀ z ∈ C, z.2 ∈ Ioo y0 y1) ∧
      (∃ u ∈ C, u.1 ≤ x0) ∧ (∃ v ∈ C, x1 ≤ v.1)}.Finite := by
  intro U
  obtain ⟨N, hN⟩ := strip_crossings_card_le hγ hx hy hK_y
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq (N + 2)
  let e : Fin (N + 2) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  have hcross : ∀ i : Fin (N + 2), ∃ c : Crossing x0 x1 y0 y1, c.W ⊆ (e i).val := by
    intro i
    obtain ⟨⟨x, hxU, hCeq⟩, hCy, ⟨u, huC, hu1⟩, ⟨v, hvC, hv1⟩⟩ := hS_sub (e i).property
    have hu_join : JoinedIn U u v := by
      rw [hCeq] at huC hvC; exact huC.symm.trans hvC
    have hcomp_eq : pathComponentIn U u = (e i).val := by
      rw [hCeq] at huC ⊢; exact pathComponentIn_congr huC
    obtain ⟨c, hc⟩ := extract_crossing hx hu_join (fun z hz => hCy z (hcomp_eq ▸ hz)) hu1 hv1
    exact ⟨c, hc.trans hcomp_eq.subset⟩
  choose c hc using hcross
  have hle := hN (N + 2) c
    (fun i p hp => by
      obtain ⟨⟨x, _, hCeq⟩, _⟩ := hS_sub (e i).property
      have hpC : p ∈ (e i).val := hc i hp
      rw [hCeq] at hpC
      exact pathComponentIn_subset hpC)
    (fun i j hij p hp q hq hjoin => by
      obtain ⟨⟨xi, _, hCi⟩, _⟩ := hS_sub (e i).property
      obtain ⟨⟨xj, _, hCj⟩, _⟩ := hS_sub (e j).property
      have hpC : p ∈ pathComponentIn U xi := hCi ▸ hc i hp
      have hqC : q ∈ pathComponentIn U xj := hCj ▸ hc j hq
      have heq_comp : (e i).val = (e j).val := by
        rw [hCi, hCj]
        exact pathComponentIn_congr (hpC.trans (hjoin.trans hqC.symm)).symm
      exact hij (e.injective (Subtype.ext heq_comp)))
  omega

private lemma outer_box_pathConnected (R : ℝ) :
    IsPathConnected (Icc (-R) R ×ˢ Icc (-R) R)ᶜ := by
  let S : Set Plane := (Icc (-R) R ×ˢ Icc (-R) R)ᶜ
  let p0 : Plane := (R + 1, R + 1)
  have hp0 : p0 ∈ S := by
    intro h; linarith [h.1.2]
  refine ⟨p0, hp0, fun z hz => ?_⟩
  have hseg : ∀ a b : Plane,
      (∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) ∈ S) →
      JoinedIn S a b := by
    intro a b hab
    refine ⟨⟨⟨fun s => ((1 - (s : ℝ)) * a.1 + (s : ℝ) * b.1,
        (1 - (s : ℝ)) * a.2 + (s : ℝ) * b.2), by fun_prop⟩,
      by simp, by simp⟩, fun s => hab s.1 s.2⟩
  have hgt_x : ∀ a : Plane, R < a.1 → JoinedIn S p0 a := by
    intro a ha
    have h1 : JoinedIn S p0 (a.1, R + 1) := hseg _ _ fun t ht hbox => by
      have h2 : (1 - t) * (R + 1) + t * (R + 1) ≤ R := hbox.2.2
      linarith
    have h2 : JoinedIn S (a.1, R + 1) a := hseg _ _ fun t ht hbox => by
      have h1' : (1 - t) * a.1 + t * a.1 ≤ R := hbox.1.2
      linarith
    exact h1.trans h2
  have hlt_x : ∀ a : Plane, a.1 < -R → JoinedIn S p0 a := by
    intro a ha
    have h1 : JoinedIn S p0 (a.1, R + 1) := hseg _ _ fun t ht hbox => by
      have h2 : (1 - t) * (R + 1) + t * (R + 1) ≤ R := hbox.2.2
      linarith
    have h2 : JoinedIn S (a.1, R + 1) a := hseg _ _ fun t ht hbox => by
      have h1' : -R ≤ (1 - t) * a.1 + t * a.1 := hbox.1.1
      linarith
    exact h1.trans h2
  have hgt_y : ∀ a : Plane, R < a.2 → JoinedIn S p0 a := by
    intro a ha
    have h1 : JoinedIn S p0 (R + 1, a.2) := hseg _ _ fun t ht hbox => by
      have h1' : (1 - t) * (R + 1) + t * (R + 1) ≤ R := hbox.1.2
      linarith
    have h2 : JoinedIn S (R + 1, a.2) a := hseg _ _ fun t ht hbox => by
      have h2' : (1 - t) * a.2 + t * a.2 ≤ R := hbox.2.2
      linarith
    exact h1.trans h2
  have hlt_y : ∀ a : Plane, a.2 < -R → JoinedIn S p0 a := by
    intro a ha
    have h1 : JoinedIn S p0 (R + 1, a.2) := hseg _ _ fun t ht hbox => by
      have h1' : (1 - t) * (R + 1) + t * (R + 1) ≤ R := hbox.1.2
      linarith
    have h2 : JoinedIn S (R + 1, a.2) a := hseg _ _ fun t ht hbox => by
      have h2' : -R ≤ (1 - t) * a.2 + t * a.2 := hbox.2.1
      linarith
    exact h1.trans h2
  by_cases h1 : R < z.1
  · exact hgt_x z h1
  · by_cases h2 : z.1 < -R
    · exact hlt_x z h2
    · by_cases h3 : R < z.2
      · exact hgt_y z h3
      · by_cases h4 : z.2 < -R
        · exact hlt_y z h4
        · exfalso
          exact hz ⟨⟨not_lt.mp h2, not_lt.mp h1⟩, ⟨not_lt.mp h4, not_lt.mp h3⟩⟩

private lemma finite_x_span_components {γ : ℝ≥0 → Plane} (hγ : Continuous γ)
    {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hK_box : ∀ t ∈ Icc (0 : ℝ≥0) 1, (γ t).1 ∈ Icc (-R) R ∧ (γ t).2 ∈ Icc (-R) R) :
    let U := (γ '' Icc 0 1)ᶜ
    {C : Set Plane | (∃ x ∈ U, C = pathComponentIn U x) ∧
      (C ⊆ Icc (-R) R ×ˢ Icc (-R) R) ∧
      ∃ u ∈ C, ∃ v ∈ C, a ≤ |u.1 - v.1|}.Finite := by
  intro U
  let d : ℝ := a / 3
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * R / d)
  let xpt : ℕ → ℝ := fun k => -R + (k : ℝ) * d
  have hcov : {C : Set Plane | (∃ x ∈ U, C = pathComponentIn U x) ∧
      (C ⊆ Icc (-R) R ×ˢ Icc (-R) R) ∧
      ∃ u ∈ C, ∃ v ∈ C, a ≤ |u.1 - v.1|} ⊆
      ⋃ k : Fin L, {C : Set Plane | (∃ x ∈ U, C = pathComponentIn U x) ∧
        (∀ z ∈ C, z.2 ∈ Ioo (-R - 1) (R + 1)) ∧
        (∃ u ∈ C, u.1 ≤ xpt k.val) ∧ (∃ v ∈ C, xpt (k.val + 1) ≤ v.1)} := by
    rintro C ⟨hCcomp, hCbox, u, huC, v, hvC, huv⟩
    have hCy : ∀ z ∈ C, z.2 ∈ Ioo (-R - 1) (R + 1) := fun z hz =>
      ⟨by linarith [(hCbox hz).2.1], by linarith [(hCbox hz).2.2]⟩
    have hpair : ∃ u' ∈ C, ∃ v' ∈ C, u'.1 + a ≤ v'.1 := by
      rcases le_abs.mp huv with h | h
      · exact ⟨v, hvC, u, huC, by linarith⟩
      · exact ⟨u, huC, v, hvC, by linarith⟩
    obtain ⟨u', hu', v', hv', huv'⟩ := hpair
    let k0 : ℕ := ⌈(u'.1 + R) / d⌉₊
    have hk0_lt : k0 < L := by
      have hu'_le : u'.1 ≤ R - a := by linarith [(hCbox hv').1.2]
      have hdiv : (u'.1 + R) / d ≤ 2 * R / d - 3 := by
        rw [div_le_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
        dsimp [d]; linarith
      have hk0_le : (k0 : ℝ) < 2 * R / d := by
        have hceil : (k0 : ℝ) < (u'.1 + R) / d + 1 :=
          Nat.ceil_lt_add_one (div_nonneg (by linarith [(hCbox hu').1.1]) hd.le)
        linarith
      exact_mod_cast hk0_le.trans hL
    refine mem_iUnion.mpr ⟨⟨k0, hk0_lt⟩, hCcomp, hCy, ⟨u', hu', ?_⟩, ⟨v', hv', ?_⟩⟩
    · dsimp [xpt]
      have hle : (u'.1 + R) / d ≤ (k0 : ℝ) := Nat.le_ceil _
      have := (div_le_iff₀ hd).mp hle
      linarith
    · dsimp [xpt]
      have hlt : (k0 : ℝ) < (u'.1 + R) / d + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (by linarith [(hCbox hu').1.1]) hd.le)
      have hmul : (k0 : ℝ) * d < u'.1 + R + d := by
        have := (mul_lt_mul_iff_left₀ hd).mpr hlt
        rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at this
        exact this
      push_cast
      dsimp [d] at hmul ⊢
      linarith
  refine (Set.finite_iUnion fun k : Fin L => ?_).subset hcov
  exact finite_strip_components hγ (x0 := xpt k.val) (x1 := xpt (k.val + 1))
    (y0 := -R - 1) (y1 := R + 1)
    (by dsimp [xpt]; push_cast; linarith) (by linarith)
    (fun t ht => ⟨by linarith [(hK_box t ht).2.1], by linarith [(hK_box t ht).2.2]⟩)

end BurdzyH1Proof

theorem OMA.solution :
    OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1_H2_R1.H1 := by
  intro γ hγ a ha U
  have hK_comp : IsCompact (γ '' Icc (0 : ℝ≥0) 1) := isCompact_Icc.image hγ
  obtain ⟨R0, hR0⟩ := hK_comp.isBounded.subset_closedBall (0 : Plane)
  set R : ℝ := max R0 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_box : ∀ t ∈ Icc (0 : ℝ≥0) 1, (γ t).1 ∈ Icc (-R) R ∧ (γ t).2 ∈ Icc (-R) R := by
    intro t ht
    have hmem : γ t ∈ Metric.closedBall (0 : Plane) R0 := hR0 ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero,
      dist_zero_right, dist_zero_right, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_le, abs_le] at hmem
    have hRle : R0 ≤ R := le_max_left _ _
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hout_sub : (Icc (-R) R ×ˢ Icc (-R) R)ᶜ ⊆ U := by
    rintro p hp ⟨t, ht, rfl⟩
    exact hp (hK_box t ht)
  let p0 : Plane := (R + 1, R + 1)
  have hp0_out : p0 ∈ (Icc (-R) R ×ˢ Icc (-R) R)ᶜ := fun h => by linarith [h.1.2]
  have hp0_U : p0 ∈ U := hout_sub hp0_out
  let C_out : Set Plane := pathComponentIn U p0
  let Sx := {C : Set Plane | (∃ x ∈ U, C = pathComponentIn U x) ∧
    (C ⊆ Icc (-R) R ×ˢ Icc (-R) R) ∧ ∃ u ∈ C, ∃ v ∈ C, a ≤ |u.1 - v.1|}
  let Sy := {C : Set Plane | (∃ x ∈ U, C = pathComponentIn U x) ∧
    (C ⊆ Icc (-R) R ×ˢ Icc (-R) R) ∧ ∃ u ∈ C, ∃ v ∈ C, a ≤ |u.2 - v.2|}
  have hSx : Sx.Finite := BurdzyH1Proof.finite_x_span_components hγ hR ha hK_box
  have hSy : Sy.Finite := by
    let γ' : ℝ≥0 → Plane := Prod.swap ∘ γ
    have hγ' : Continuous γ' := continuous_swap.comp hγ
    have hK_box' : ∀ t ∈ Icc (0 : ℝ≥0) 1, (γ' t).1 ∈ Icc (-R) R ∧ (γ' t).2 ∈ Icc (-R) R :=
      fun t ht => ⟨(hK_box t ht).2, (hK_box t ht).1⟩
    have hfin' := BurdzyH1Proof.finite_x_span_components hγ' hR ha hK_box'
    let mapSwap : Set Plane → Set Plane := fun C => Prod.swap '' C
    have hmap_inj : Function.Injective mapSwap := by
      intro A B hAB
      change Prod.swap '' A = Prod.swap '' B at hAB
      ext p
      have h1 : Prod.swap p ∈ Prod.swap '' A ↔ Prod.swap p ∈ Prod.swap '' B := by rw [hAB]
      simpa [Prod.swap_swap] using h1
    refine (hfin'.preimage hmap_inj.injOn).subset ?_
    rintro C ⟨⟨x, hxU, rfl⟩, hCbox, u, huC, v, hvC, huv⟩
    have hUeq : (γ' '' Icc 0 1)ᶜ = Prod.swap '' U := by
      ext p
      simp only [U, γ', mem_compl_iff, mem_image, Function.comp_apply]
      constructor
      · intro hp
        refine ⟨Prod.swap p, fun ⟨t, ht, htp⟩ => hp ⟨t, ht, ?_⟩, Prod.swap_swap p⟩
        rw [htp, Prod.swap_swap]
      · rintro ⟨q, hq, rfl⟩ ⟨t, ht, htp⟩
        exact hq ⟨t, ht, by simpa [Prod.swap_swap] using congrArg Prod.swap htp⟩
    have hcomp_eq : Prod.swap '' pathComponentIn U x =
        pathComponentIn (γ' '' Icc 0 1)ᶜ (Prod.swap x) := by
      rw [hUeq]
      ext p
      constructor
      · rintro ⟨q, ⟨α, hα⟩, rfl⟩
        exact ⟨α.map continuous_swap, fun t => mem_image_of_mem _ (hα t)⟩
      · rintro ⟨α, hα⟩
        refine ⟨Prod.swap p, ⟨⟨⟨Prod.swap ∘ α, continuous_swap.comp α.continuous⟩,
            by simp [α.source], by simp [α.target]⟩, fun t => ?_⟩, Prod.swap_swap p⟩
        rcases hα t with ⟨w, hw, hwp⟩
        have : Prod.swap (α t) = w := by rw [← hwp, Prod.swap_swap]
        simpa [this] using hw
    refine ⟨⟨Prod.swap x, ?_, hcomp_eq⟩, ?_,
      Prod.swap u, mem_image_of_mem _ huC, Prod.swap v, mem_image_of_mem _ hvC, ?_⟩
    · rw [hUeq]; exact mem_image_of_mem _ hxU
    · rintro _ ⟨p, hp, rfl⟩; exact ⟨(hCbox hp).2, (hCbox hp).1⟩
    · simpa using huv
  refine ((hSx.union hSy).insert C_out).subset ?_
  rintro C ⟨⟨x, hxU, rfl⟩, u, huC, v, hvC, huv⟩
  by_cases hsub : pathComponentIn U x ⊆ Icc (-R) R ×ˢ Icc (-R) R
  · right
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, le_max_iff] at huv
    rcases huv with hx_dist | hy_dist
    · exact Or.inl ⟨⟨x, hxU, rfl⟩, hsub, u, huC, v, hvC, hx_dist⟩
    · exact Or.inr ⟨⟨x, hxU, rfl⟩, hsub, u, huC, v, hvC, hy_dist⟩
  · left
    rw [Set.not_subset] at hsub
    obtain ⟨w, hwC, hw_out⟩ := hsub
    have hjoin_out : JoinedIn (Icc (-R) R ×ˢ Icc (-R) R)ᶜ p0 w :=
      (BurdzyH1Proof.outer_box_pathConnected R).joinedIn p0 hp0_out w hw_out
    have hjoin_U : JoinedIn U p0 x := (hjoin_out.mono hout_sub).trans hwC.symm
    exact pathComponentIn_congr hjoin_U
