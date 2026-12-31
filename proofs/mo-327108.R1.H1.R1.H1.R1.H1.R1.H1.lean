import OMAReductions.R_mo_327108_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

private abbrev partCount (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

private lemma coeff_genFun_one (n : ℕ) :
    (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff n = (partCount n : ℤ) := by
  rw [Nat.Partition.coeff_genFun]
  simp [partCount]

private lemma coeff_geom_factor [TopologicalSpace ℤ] [DiscreteTopology ℤ] (i d : ℕ) :
    ((1 : ℤ⟦X⟧) + ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))).coeff d =
      if (i + 1) ∣ d then 1 else 0 := by
  have hsum : Summable (fun j : ℕ => (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) := by
    simpa only [PowerSeries.smul_eq_C_mul, map_one, one_mul] using
      Nat.Partition.summable_genFun_term (fun _ _ => (1 : ℤ)) i
  rw [map_add, hsum.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff ℤ d)]
  simp only [PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · simp only [hd0, ↓reduceIte, zero_add]
    by_cases hdvd : (i + 1) ∣ d
    · simp only [hdvd, ↓reduceIte]
      rcases hdvd with ⟨q, hq⟩
      have hqpos : 1 ≤ q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp at hq; exact absurd hq hd0
        · omega
      rw [tsum_eq_single (q - 1)]
      · have heq : (i + 1) * (q - 1 + 1) = d := by rw [Nat.sub_add_cancel hqpos, ← hq]
        simp [heq]
      · intro j hj
        have hne : d ≠ (i + 1) * (j + 1) := by
          intro heq
          rw [hq] at heq
          have : q = j + 1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) heq
          omega
        simp [hne]
    · simp only [hdvd, ↓reduceIte]
      have hzero : ∀ j : ℕ, (if d = (i + 1) * (j + 1) then (1 : ℤ) else 0) = 0 := by
        intro j
        have hne : d ≠ (i + 1) * (j + 1) := fun heq => hdvd ⟨j + 1, heq⟩
        simp [hne]
      simp [hzero]

private lemma factor_mul_eq_one [TopologicalSpace ℤ] [DiscreteTopology ℤ] (i : ℕ) :
    ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1)) *
      ((1 : ℤ⟦X⟧) + ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) = 1 := by
  ext d
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', coeff_geom_factor, coeff_geom_factor,
    PowerSeries.coeff_one]
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · simp only [hd0, ↓reduceIte]
    by_cases hle : i + 1 ≤ d
    · simp only [hle, ↓reduceIte]
      have hiff : (i + 1) ∣ d ↔ (i + 1) ∣ (d - (i + 1)) := by
        constructor
        · intro h
          exact (Nat.dvd_sub_iff_left hle (dvd_refl (i + 1))).mpr h
        · intro h
          have := dvd_add h (dvd_refl (i + 1))
          rwa [Nat.sub_add_cancel hle] at this
      by_cases hdvd : (i + 1) ∣ d
      · simp [hdvd, hiff.mp hdvd]
      · simp [hdvd, mt hiff.mpr hdvd]
    · simp only [hle, ↓reduceIte, sub_zero]
      have hndvd : ¬ (i + 1) ∣ d := by
        intro h
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) h
        omega
      simp [hndvd]

private lemma pentagonalSeries_mul_genFun :
    PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ)) = 1 := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have h1 : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1))
      (PowerSeries.pentagonalSeries ℤ) :=
    PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  have h2 : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)))
      (Nat.Partition.genFun (fun _ _ => (1 : ℤ))) := by
    simpa only [PowerSeries.smul_eq_C_mul, map_one, one_mul] using
      Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))
  have hmul := h1.mul h2
  have hconst : (fun i : ℕ =>
        ((1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1)) *
        ((1 : ℤ⟦X⟧) + ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)))) =
      fun _ => (1 : ℤ⟦X⟧) := funext factor_mul_eq_one
  rw [hconst, HasProd] at hmul
  simp only [Finset.prod_const_one] at hmul
  exact tendsto_nhds_unique hmul tendsto_const_nhds

private lemma sum_base_lt {b : ℕ} (c : ℕ → ℕ) (m : ℕ) (hc : ∀ i < m, c i < b) :
    ∑ i ∈ Finset.range m, c i * b ^ i < b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    have h2 : c m + 1 ≤ b := hc m (Nat.lt_succ_self m)
    have h3 : c m * b ^ m + b ^ m ≤ b * b ^ m := by
      calc c m * b ^ m + b ^ m = (c m + 1) * b ^ m := by ring
        _ ≤ b * b ^ m := Nat.mul_le_mul_right _ h2
    linarith

private lemma nat_eq_sum_digits {b : ℕ} (hb : 0 < b) (m : ℕ) :
    ∀ x, x < b ^ m → x = ∑ i ∈ Finset.range m, (x / b ^ i % b) * b ^ i := by
  induction m with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.lt_one_iff] at hx
    simp [hx]
  | succ m ih =>
    intro x hx
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one]
    have hdiv_lt : x / b < b ^ m := by
      rw [Nat.div_lt_iff_lt_mul hb, ← pow_succ]
      exact hx
    have hih := ih (x / b) hdiv_lt
    have hshift : ∑ k ∈ Finset.range m, (x / b ^ (k + 1) % b) * b ^ (k + 1) =
        b * ∑ k ∈ Finset.range m, ((x / b) / b ^ k % b) * b ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [hshift, ← hih]
    exact (Nat.div_add_mod x b).symm

private lemma digit_of_sum_base {b : ℕ} (hb : 0 < b) (c : ℕ → ℕ) (m : ℕ)
    (hc : ∀ i < m, c i < b) (j : ℕ) (hj : j < m) :
    (∑ i ∈ Finset.range m, c i * b ^ i) / b ^ j % b = c j := by
  have hsplit1 : Finset.range m = Finset.range (j + 1) ∪ Finset.Ico (j + 1) m := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) m) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [Finset.mem_range] at h1
    rw [Finset.mem_Ico] at h2
    omega
  rw [hsplit1, Finset.sum_union hdisj, Finset.sum_range_succ]
  set lo := ∑ i ∈ Finset.range j, c i * b ^ i
  set hi := ∑ i ∈ Finset.Ico (j + 1) m, c i * b ^ i
  have hlo : lo < b ^ j := sum_base_lt c j (fun i hi' => hc i (lt_trans hi' hj))
  have hhi_dvd : b ^ (j + 1) ∣ hi := by
    refine Finset.dvd_sum fun i hi' => ?_
    rw [Finset.mem_Ico] at hi'
    exact dvd_mul_of_dvd_right (pow_dvd_pow b hi'.1) (c i)
  rcases hhi_dvd with ⟨R, hR⟩
  have htotal : lo + c j * b ^ j + hi = lo + b ^ j * (c j + b * R) := by
    rw [hR, pow_succ]
    ring
  rw [htotal, Nat.add_mul_div_left _ _ (pow_pos hb j), Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc j hj)]

private lemma mul_sum_mod_pow {b : ℕ} (S : Finset ℕ) (q : ℕ → ℕ) (M : ℕ) :
    ((∑ a ∈ S, b ^ a) * (∑ m ∈ Finset.range M, q m * b ^ m)) % b ^ M =
      (∑ n ∈ Finset.range M, (∑ a ∈ S.filter (· ≤ n), q (n - a)) * b ^ n) % b ^ M := by
  rw [Finset.sum_mul]
  have hexp :
      ∑ a ∈ S, b ^ a * (∑ m ∈ Finset.range M, q m * b ^ m) =
      ∑ p ∈ S ×ˢ Finset.range M, q p.2 * b ^ (p.1 + p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_add]
    ring
  rw [hexp]
  set P := S ×ˢ Finset.range M
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p.1 + p.2 < M)]
  have hhi_dvd : b ^ M ∣ ∑ p ∈ P.filter (fun p => ¬ p.1 + p.2 < M), q p.2 * b ^ (p.1 + p.2) := by
    refine Finset.dvd_sum fun p hp => ?_
    have hge : M ≤ p.1 + p.2 := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    exact dvd_mul_of_dvd_right (pow_dvd_pow b hge) (q p.2)
  rcases hhi_dvd with ⟨R, hR⟩
  rw [hR, Nat.add_mul_mod_self_left]
  congr 1
  have hfib :
      ∑ p ∈ P.filter (fun p => p.1 + p.2 < M), q p.2 * b ^ (p.1 + p.2) =
      ∑ n ∈ Finset.range M, ∑ p ∈ (P.filter (fun p => p.1 + p.2 < M)).filter (fun p => p.1 + p.2 = n),
        q p.2 * b ^ (p.1 + p.2) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) _
  rw [hfib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, P, Finset.mem_product] at hp ⊢
    exact ⟨hp.1.1.1, by omega⟩
  · intro p1 hp1 p2 hp2 h1
    dsimp only at h1
    simp only [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
    exact Prod.ext h1 (by omega)
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter] at ha
    refine ⟨(a, n - a), ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, P, Finset.mem_product, Finset.mem_range] at hn ⊢
    exact ⟨⟨⟨ha.1, by omega⟩, by omega⟩, by omega⟩
  · intro p hp
    simp only [Finset.mem_filter] at hp
    have heq : p.2 = n - p.1 := by omega
    rw [hp.2, heq]

private inductive QTree where
  | leaf (v : ℕ) : QTree
  | node (l r : QTree) : QTree

private def unpackTree (w : ℕ) : ℕ → ℕ → QTree
  | 0, x => QTree.leaf (x &&& ((1 <<< w) - 1))
  | d + 1, x =>
    let half := w * 2 ^ d
    QTree.node (unpackTree w d (x &&& ((1 <<< half) - 1))) (unpackTree w d (x >>> half))

private def QTree.get : ℕ → QTree → ℕ → ℕ
  | _, QTree.leaf v, _ => v
  | d + 1, QTree.node l r, i =>
    if i < 2 ^ d then l.get d i else r.get d (i - 2 ^ d)
  | 0, QTree.node _ _, _ => 0

private def QTree.allLt (lim : ℕ) : QTree → Bool
  | QTree.leaf v => decide (v < lim)
  | QTree.node l r => l.allLt lim && r.allLt lim

private lemma and_mask_eq_mod (x m : ℕ) : x &&& ((1 <<< m) - 1) = x % 2 ^ m := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private lemma unpackTree_get (w : ℕ) :
    ∀ d x i, i < 2 ^ d → (unpackTree w d x).get d i = (x / (2 ^ w) ^ i) % 2 ^ w := by
  intro d
  induction d with
  | zero =>
    intro x i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [unpackTree, QTree.get, and_mask_eq_mod]
  | succ d ih =>
    intro x i hi
    simp only [unpackTree, QTree.get]
    split_ifs with hlt
    · rw [ih _ _ hlt, and_mask_eq_mod]
      have hpow : 2 ^ (w * 2 ^ d) = (2 ^ w) ^ i * (2 ^ w * (2 ^ w) ^ (2 ^ d - i - 1)) := by
        rw [pow_mul, ← pow_succ', ← pow_add]
        congr 1
        omega
      have hpos : 0 < (2 ^ w) ^ i := by positivity
      set M := 2 ^ (w * 2 ^ d)
      have h1 : x = x % M + (2 ^ w) ^ i * (2 ^ w * ((2 ^ w) ^ (2 ^ d - i - 1) * (x / M))) := by
        calc x = x % M + M * (x / M) := (Nat.mod_add_div x M).symm
          _ = x % M + (2 ^ w) ^ i * (2 ^ w * (2 ^ w) ^ (2 ^ d - i - 1)) * (x / M) := by rw [hpow]
          _ = x % M + (2 ^ w) ^ i * (2 ^ w * ((2 ^ w) ^ (2 ^ d - i - 1) * (x / M))) := by ring
      conv_rhs => rw [h1]
      rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left]
    · have hsub : i - 2 ^ d < 2 ^ d := by
        rw [pow_succ] at hi
        omega
      rw [ih _ _ hsub, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_mul, ← pow_add,
        Nat.add_sub_of_le (not_lt.mp hlt)]

private lemma unpackTree_allLt (w lim : ℕ) :
    ∀ d x, (unpackTree w d x).allLt lim = true →
      ∀ i < 2 ^ d, (unpackTree w d x).get d i < lim := by
  intro d
  induction d with
  | zero =>
    intro x h i hi
    simp only [unpackTree, QTree.allLt, decide_eq_true_eq, QTree.get] at h ⊢
    exact h
  | succ d ih =>
    intro x h i hi
    simp only [unpackTree, QTree.allLt, Bool.and_eq_true, QTree.get] at h ⊢
    split_ifs with hlt
    · exact ih _ h.1 i hlt
    · have hsub : i - 2 ^ d < 2 ^ d := by
        rw [pow_succ] at hi
        omega
      exact ih _ h.2 (i - 2 ^ d) hsub

private def foldPow (w : ℕ) (l : List ℕ) : ℕ :=
  l.foldl (fun acc a => acc + (1 <<< (w * a))) 0

private lemma foldPow_aux (w : ℕ) (l : List ℕ) (hl : l.Nodup) :
    ∀ init, l.foldl (fun acc a => acc + (1 <<< (w * a))) init =
      init + ∑ a ∈ l.toFinset, (2 ^ w) ^ a := by
  induction l with
  | nil =>
    intro init
    simp
  | cons x xs ih =>
    intro init
    rw [List.nodup_cons] at hl
    simp only [List.foldl_cons, List.toFinset_cons]
    rw [ih hl.2, Finset.sum_insert (by simpa using hl.1), Nat.shiftLeft_eq, one_mul, pow_mul]
    ring

private lemma foldPow_eq_sum (w : ℕ) (l : List ℕ) (hl : l.Nodup) :
    foldPow w l = ∑ a ∈ l.toFinset, (2 ^ w) ^ a := by
  simpa [foldPow] using foldPow_aux w l hl 0

private lemma q_eq_partCount_gen
    (N0 W0 D0 Q0 : ℕ) (pEven pOdd : List ℕ)
    (hW0 : 7 ≤ W0) (hND : N0 < 2 ^ D0)
    (hnodE : pEven.Nodup) (hnodO : pOdd.Nodup)
    (h0E : (0 : ℕ) ∈ pEven) (h0O : (0 : ℕ) ∉ pOdd)
    (hcardE : pEven.toFinset.card < 64) (hcardO : pOdd.toFinset.card < 64)
    (hQ_hi : Q0 >>> (W0 * (N0 + 1)) = 0)
    (hkron : ((foldPow W0 pEven * Q0) &&& ((1 <<< (W0 * (N0 + 1))) - 1)) =
      ((foldPow W0 pOdd * Q0 + 1) &&& ((1 <<< (W0 * (N0 + 1))) - 1)))
    (hallLt : (unpackTree W0 D0 Q0).allLt (1 <<< (W0 - 6)) = true)
    (hpartRec : ∀ n ≤ N0,
      ∑ a ∈ pEven.toFinset.filter (· ≤ n), partCount (n - a) =
        ∑ a ∈ pOdd.toFinset.filter (· ≤ n), partCount (n - a) + (if n = 0 then 1 else 0)) :
    ∀ n ≤ N0, (Q0 / (2 ^ W0) ^ n) % (2 ^ W0) = partCount n := by
  set B0 : ℕ := 2 ^ W0
  have hB_pos : 0 < B0 := pow_pos (by decide) W0
  have hB_eq : 64 * 2 ^ (W0 - 6) = B0 := by
    have h6 : (64 : ℕ) = 2 ^ 6 := by decide
    rw [h6, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hQ_lt : Q0 < B0 ^ (N0 + 1) := by
    rw [Nat.shiftRight_eq_div_pow, pow_mul 2 W0 (N0 + 1)] at hQ_hi
    exact (Nat.div_eq_zero_iff_lt (pow_pos hB_pos _)).mp hQ_hi
  set q : ℕ → ℕ := fun n => (Q0 / B0 ^ n) % B0
  have hq_small : ∀ n ≤ N0, q n < 2 ^ (W0 - 6) := by
    intro n hn
    have hltD : n < 2 ^ D0 := by omega
    have h1 := unpackTree_allLt W0 (1 <<< (W0 - 6)) D0 Q0 hallLt n hltD
    rw [unpackTree_get W0 D0 Q0 n hltD, Nat.shiftLeft_eq, one_mul] at h1
    exact h1
  have hQ_sum : Q0 = ∑ m ∈ Finset.range (N0 + 1), q m * B0 ^ m :=
    nat_eq_sum_digits hB_pos (N0 + 1) Q0 hQ_lt
  have hP_plus : foldPow W0 pEven = ∑ a ∈ pEven.toFinset, B0 ^ a := foldPow_eq_sum W0 pEven hnodE
  have hP_minus : foldPow W0 pOdd = ∑ a ∈ pOdd.toFinset, B0 ^ a := foldPow_eq_sum W0 pOdd hnodO
  have hkron_mod : (foldPow W0 pEven * Q0) % B0 ^ (N0 + 1) = (foldPow W0 pOdd * Q0 + 1) % B0 ^ (N0 + 1) := by
    rw [and_mask_eq_mod, and_mask_eq_mod, pow_mul 2 W0 (N0 + 1)] at hkron
    exact hkron
  set cPlus : ℕ → ℕ := fun n => ∑ a ∈ pEven.toFinset.filter (· ≤ n), q (n - a)
  set cMinus : ℕ → ℕ := fun n => (∑ a ∈ pOdd.toFinset.filter (· ≤ n), q (n - a)) + (if n = 0 then 1 else 0)
  have hcPlus_lt : ∀ n < N0 + 1, cPlus n < B0 := by
    intro n hn
    have h1 : cPlus n ≤ ∑ _a ∈ pEven.toFinset.filter (· ≤ n), 2 ^ (W0 - 6) := by
      refine Finset.sum_le_sum fun a _ => (hq_small (n - a) (by omega)).le
    have h2 : (pEven.toFinset.filter (· ≤ n)).card ≤ pEven.toFinset.card :=
      Finset.card_filter_le _ _
    simp only [Finset.sum_const, smul_eq_mul] at h1
    have h5 : (pEven.toFinset.filter (· ≤ n)).card * 2 ^ (W0 - 6) < 64 * 2 ^ (W0 - 6) :=
      Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt h2 hcardE) (by positivity)
    omega
  have hcMinus_lt : ∀ n < N0 + 1, cMinus n < B0 := by
    intro n hn
    have h1 : ∑ a ∈ pOdd.toFinset.filter (· ≤ n), q (n - a) ≤
        ∑ _a ∈ pOdd.toFinset.filter (· ≤ n), 2 ^ (W0 - 6) := by
      refine Finset.sum_le_sum fun a _ => (hq_small (n - a) (by omega)).le
    have h2 : (pOdd.toFinset.filter (· ≤ n)).card ≤ pOdd.toFinset.card :=
      Finset.card_filter_le _ _
    simp only [Finset.sum_const, smul_eq_mul] at h1
    have h5 : (pOdd.toFinset.filter (· ≤ n)).card + 1 ≤ 64 := by omega
    have h6 : 2 ≤ 2 ^ (W0 - 6) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (W0 - 6) := Nat.pow_le_pow_right (by decide) (by omega)
    have h7 : (pOdd.toFinset.filter (· ≤ n)).card * 2 ^ (W0 - 6) + 1 < 64 * 2 ^ (W0 - 6) := by
      nlinarith
    dsimp only [cMinus]
    split_ifs <;> omega
  have hLHS : (foldPow W0 pEven * Q0) % B0 ^ (N0 + 1) = ∑ n ∈ Finset.range (N0 + 1), cPlus n * B0 ^ n := by
    rw [hP_plus, hQ_sum, mul_sum_mod_pow]
    exact Nat.mod_eq_of_lt (sum_base_lt cPlus (N0 + 1) hcPlus_lt)
  have hRHS : (foldPow W0 pOdd * Q0 + 1) % B0 ^ (N0 + 1) = ∑ n ∈ Finset.range (N0 + 1), cMinus n * B0 ^ n := by
    have hadd1 : (∑ n ∈ Finset.range (N0 + 1), (∑ a ∈ pOdd.toFinset.filter (· ≤ n), q (n - a)) * B0 ^ n) + 1 =
        ∑ n ∈ Finset.range (N0 + 1), cMinus n * B0 ^ n := by
      have h0mem : (0 : ℕ) ∈ Finset.range (N0 + 1) := Finset.mem_range.mpr (Nat.succ_pos N0)
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem]
      have herase :
          ∑ n ∈ (Finset.range (N0 + 1)).erase 0, (∑ a ∈ pOdd.toFinset.filter (· ≤ n), q (n - a)) * B0 ^ n =
          ∑ n ∈ (Finset.range (N0 + 1)).erase 0, cMinus n * B0 ^ n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
        simp [cMinus, hn0]
      rw [herase]
      simp [cMinus]
      ring
    rw [Nat.add_mod, hP_minus, hQ_sum, mul_sum_mod_pow, ← Nat.add_mod, hadd1]
    exact Nat.mod_eq_of_lt (sum_base_lt cMinus (N0 + 1) hcMinus_lt)
  have hsum_eq : ∑ n ∈ Finset.range (N0 + 1), cPlus n * B0 ^ n =
      ∑ n ∈ Finset.range (N0 + 1), cMinus n * B0 ^ n := by
    rw [← hLHS, ← hRHS, hkron_mod]
  have hrec_q : ∀ n ≤ N0, cPlus n = cMinus n := by
    intro n hn
    have h1 := digit_of_sum_base hB_pos cPlus (N0 + 1) hcPlus_lt n (Nat.lt_succ_of_le hn)
    have h2 := digit_of_sum_base hB_pos cMinus (N0 + 1) hcMinus_lt n (Nat.lt_succ_of_le hn)
    rw [← h1, hsum_eq, h2]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hq_rec := hrec_q n hn
    have hp_rec := hpartRec n hn
    have h0mem : (0 : ℕ) ∈ pEven.toFinset.filter (· ≤ n) := by
      simp [h0E]
    dsimp only [cPlus, cMinus] at hq_rec
    rw [← Finset.add_sum_erase _ _ h0mem, Nat.sub_zero] at hq_rec
    rw [← Finset.add_sum_erase _ _ h0mem, Nat.sub_zero] at hp_rec
    have heven_eq :
        ∑ a ∈ (pEven.toFinset.filter (· ≤ n)).erase 0, q (n - a) =
        ∑ a ∈ (pEven.toFinset.filter (· ≤ n)).erase 0, partCount (n - a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hale : a ≤ n := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
      exact ih (n - a) (by omega) (by omega)
    have hodd_eq :
        ∑ a ∈ pOdd.toFinset.filter (· ≤ n), q (n - a) =
        ∑ a ∈ pOdd.toFinset.filter (· ≤ n), partCount (n - a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha0 : a ≠ 0 := by
        intro h0
        subst h0
        exact h0O (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
      have hale : a ≤ n := (Finset.mem_filter.mp ha).2
      exact ih (n - a) (by omega) (by omega)
    rw [heven_eq, hodd_eq] at hq_rec
    change q n = partCount n
    omega

private def checkRowAux (N0 D0 : ℕ) (T : QTree) (M : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, r, x =>
    let n := x &&& 4095
    decide (n ≤ N0) && (T.get D0 n % M == r) && checkRowAux N0 D0 T M k (r + 1) (x >>> 12)

private lemma checkRowAux_spec (N0 D0 : ℕ) (T : QTree) (M : ℕ) :
    ∀ k r x, checkRowAux N0 D0 T M k r x = true →
      ∀ j < k, let n := (x / 4096 ^ j) % 4096; n ≤ N0 ∧ T.get D0 n % M = r + j := by
  intro k
  induction k with
  | zero =>
    intro r x _ j hj
    omega
  | succ k ih =>
    intro r x h j hj
    simp only [checkRowAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases j with _ | j
    · have hmask : x &&& 4095 = x % 4096 := and_mask_eq_mod x 12
      simp only [pow_zero, Nat.div_one, Nat.add_zero]
      rw [← hmask]
      exact h.1
    · have hih := ih (r + 1) (x >>> 12) h.2 j (by omega)
      have hdiv : (x >>> 12) / 4096 ^ j = x / 4096 ^ (j + 1) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, show (2 ^ 12 : ℕ) = 4096 by decide, ← pow_succ']
      rw [hdiv] at hih
      simpa only [show r + 1 + j = r + (j + 1) by omega] using hih

private def N : ℕ := 1317
private def W : ℕ := 144
private def D : ℕ := 11

private def evenKs : List ℤ := [-28, -26, -24, -22, -20, -18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28]
private def oddKs : List ℤ := [-29, -27, -25, -23, -21, -19, -17, -15, -13, -11, -9, -7, -5, -3, -1, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29]
private def pentEven : List ℕ := [1190, 1027, 876, 737, 610, 495, 392, 301, 222, 155, 100, 57, 26, 7, 0, 5, 22, 51, 92, 145, 210, 287, 376, 477, 590, 715, 852, 1001, 1162]
private def pentOdd : List ℕ := [1276, 1107, 950, 805, 672, 551, 442, 345, 260, 187, 126, 77, 40, 15, 2, 1, 12, 35, 70, 117, 176, 247, 330, 425, 532, 651, 782, 925, 1080, 1247]

private lemma pentEven_eq_map : pentEven = evenKs.map pentagonal := by decide
private lemma pentOdd_eq_map : pentOdd = oddKs.map pentagonal := by decide
private lemma evenKs_even : ∀ k ∈ evenKs, k % 2 = 0 := by decide
private lemma oddKs_odd : ∀ k ∈ oddKs, k % 2 = 1 := by decide
private lemma pentEven_nodup : pentEven.Nodup := by decide
private lemma pentOdd_nodup : pentOdd.Nodup := by decide
private lemma pent_disjoint : ∀ a ∈ pentEven, a ∉ pentOdd := by decide
private lemma zero_mem_pentEven : (0 : ℕ) ∈ pentEven := by decide
private lemma zero_not_mem_pentOdd : (0 : ℕ) ∉ pentOdd := by decide
private lemma pentEven_card_lt : pentEven.toFinset.card < 64 := by decide
private lemma pentOdd_card_lt : pentOdd.toFinset.card < 64 := by decide

private lemma k_mem_ks (k : ℤ) (hlo : -(29 : ℤ) ≤ k) (hhi : k ≤ 29) :
    k ∈ evenKs ∨ k ∈ oddKs := by
  have hall : ∀ i ∈ List.range 59, ((i : ℤ) - 29) ∈ evenKs ∨ ((i : ℤ) - 29) ∈ oddKs := by
    decide
  have hi : (k + 29).toNat ∈ List.range 59 := by
    rw [List.mem_range]
    omega
  have h := hall (k + 29).toNat hi
  have hcast : (((k + 29).toNat : ℤ) - 29) = k := by omega
  rwa [hcast] at h

private lemma coeff_pentagonalSeries_eq (a : ℕ) (ha : a ≤ N) :
    (PowerSeries.pentagonalSeries ℤ).coeff a =
      if a ∈ pentEven then 1 else if a ∈ pentOdd then -1 else 0 := by
  by_cases he : a ∈ pentEven
  · simp only [he, ↓reduceIte]
    rw [pentEven_eq_map, List.mem_map] at he
    obtain ⟨k, hk, rfl⟩ := he
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
    have hev : Even k := Int.even_iff.mpr (evenKs_even k hk)
    simp [Int.negOnePow_even k hev]
  · simp only [he, ↓reduceIte]
    by_cases ho : a ∈ pentOdd
    · simp only [ho, ↓reduceIte]
      rw [pentOdd_eq_map, List.mem_map] at ho
      obtain ⟨k, hk, rfl⟩ := ho
      rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
      have hodd : Odd k := Int.odd_iff.mpr (oddKs_odd k hk)
      simp [Int.negOnePow_odd k hodd]
    · simp only [ho, ↓reduceIte]
      apply PowerSeries.coeff_pentagonalSeries_eq_zero
      rintro ⟨k, rfl⟩
      have h2 := two_mul_natCast_pentagonal k
      have hbd : (pentagonal k : ℤ) ≤ 1317 := by exact_mod_cast ha
      have hk_lo : -(29 : ℤ) ≤ k := by nlinarith
      have hk_hi : k ≤ 29 := by nlinarith
      rcases k_mem_ks k hk_lo hk_hi with hke | hko
      · exact he (by rw [pentEven_eq_map]; exact List.mem_map_of_mem hke)
      · exact ho (by rw [pentOdd_eq_map]; exact List.mem_map_of_mem hko)

private lemma partCount_rec (n : ℕ) (hn : n ≤ N) :
    ∑ a ∈ pentEven.toFinset.filter (· ≤ n), partCount (n - a) =
      ∑ a ∈ pentOdd.toFinset.filter (· ≤ n), partCount (n - a) + (if n = 0 then 1 else 0) := by
  have h0 := congrArg (PowerSeries.coeff n) pentagonalSeries_mul_genFun
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (PowerSeries.pentagonalSeries ℤ).coeff a *
        (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff b)] at h0
  have hrewrite :
      ∑ a ∈ Finset.range (n + 1),
        (PowerSeries.pentagonalSeries ℤ).coeff a *
          (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff (n - a) =
      (∑ a ∈ pentEven.toFinset.filter (· ≤ n), (partCount (n - a) : ℤ)) -
      (∑ a ∈ pentOdd.toFinset.filter (· ≤ n), (partCount (n - a) : ℤ)) := by
    have h1 : ∀ a ∈ Finset.range (n + 1),
        (PowerSeries.pentagonalSeries ℤ).coeff a *
          (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff (n - a) =
        (if a ∈ pentEven.toFinset then (partCount (n - a) : ℤ) else 0) -
        (if a ∈ pentOdd.toFinset then (partCount (n - a) : ℤ) else 0) := by
      intro a ha
      have han : a ≤ N := by
        rw [Finset.mem_range] at ha
        omega
      rw [coeff_genFun_one, coeff_pentagonalSeries_eq a han]
      by_cases he : a ∈ pentEven
      · have hno : a ∉ pentOdd := pent_disjoint a he
        simp [he, hno]
      · by_cases ho : a ∈ pentOdd
        · simp [he, ho]
        · simp [he, ho]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    have hfe : ∑ a ∈ Finset.range (n + 1), (if a ∈ pentEven.toFinset then (partCount (n - a) : ℤ) else 0) =
        ∑ a ∈ pentEven.toFinset.filter (· ≤ n), (partCount (n - a) : ℤ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a
      simp [Finset.mem_filter, Finset.mem_range, and_comm]
    have hfo : ∑ a ∈ Finset.range (n + 1), (if a ∈ pentOdd.toFinset then (partCount (n - a) : ℤ) else 0) =
        ∑ a ∈ pentOdd.toFinset.filter (· ≤ n), (partCount (n - a) : ℤ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a
      simp [Finset.mem_filter, Finset.mem_range, and_comm]
    rw [hfe, hfo]
  rw [hrewrite] at h0
  have hcast :
      ((∑ a ∈ pentEven.toFinset.filter (· ≤ n), partCount (n - a) : ℕ) : ℤ) =
      ((∑ a ∈ pentOdd.toFinset.filter (· ≤ n), partCount (n - a) + (if n = 0 then 1 else 0) : ℕ) : ℤ) := by
    push_cast
    split_ifs at h0 ⊢ <;> linarith
  exact_mod_cast hcast

private def Q : ℕ := 0x22e861c1bf6539c13793f46e5911ca00000021b88814710bb7ef8e788939b40d3df000002092e7c70af4db13fec49fcd11e03a2000001f7729b17fd773ca1b0eba9824b8315000001e64f98b04aa4ba8cdb6b700edf15e2000001d5c05d2165723cd94dadd04212db2e000001c5bffb5458743cf016732ddbf5e06a000001b649afcc235eac6aa8d0bb8e2eab3f000001a758df4a0e825653364752f881670c00000198e9157d39b235fbe89c828b852dc30000018af603bd0aa30a374a6648ac4fe9690000017d7b7fce21bfff061f5ec68f312c7b000001707582b17f408ab72c361314ff4f5200000163e0277d850647825e3b5c9f84cc6100000157b7aa40846e5a83cec3fa6ba7d0160000014bf866ec89d18afa41f3b31b0d8067000001409ed84c19e930a9f73b69528e6fc800000135a796ff97b63a10a140327954b1980000012b0f58830bdb5862581a14bd8ad50c00000120d2ee3c089c79fdc2e6f72e4d0a9000000116ef448f67e4b849d498a355e20df20000010d6161fea2d14c60ec877d7775e8750000010426664c844c89b2ec1fc6f8418a57000000fb3b89a8fa3fcec3326154fd39212f000000f29e1be3cacf550dfa1f5cb38e715d000000ea4b83a5f4ef499b624dc5d8f08e76000000e2413db1856f1a9b5033e4ac349274000000da7cdc27ab56e3834c415ef1b1a6b6000000d2fc05d4d823cbdeaae303a677122a000000cbbc7582ba1375fd242c76e3aed22f000000c4bbf94fe044ae39c36b70ca796d85000000bdf8720cd9fcd38b3d91946eb51211000000b76fd29ea3de5425a549b0ac085652000000b1201f66374d7898839380836807f6000000ab076dad11a5f4888a70d1458d6627000000a523e3168a3dab4d79fc8c4040742c0000009f73b515cf80220e6bcc3d5062b9b800000099f5286864b290292669fe56a21f0d00000094a69094fb2ab5ff37557fb361dd920000008f864f6e82f2ec11c9378d1bbaa15a0000008a92d49b4ffc87baa0f1e1ccafdec300000085ca9d20321f0d2fb7bff58301b7d2000000812c32ef5f36fa1a5a370aa04d21100000007cb62c7b0fc289900715f12a41caae00000078672c4baf5def63a168303f98cee0000000743de099837b71d2208faa43ab6a3f000000703902e9aba6bef468e52ab441bfef0000006c5757ae5f8e1f399d0080d5ddf81c0000006897adea4feff4ee338f3e4a68cf4800000064f8ded710678eade12beb72950cb80000006179cd8e70e9e941b5f7991e3152000000005e1966b6ae91cd5eaded9fd4b695a40000005ad6a0316422f523104b600588499500000057b078cd236dc925a8e649ea191b6200000054a5f7f9a179003e9726bd7784d65000000051b62d7e600c31bc20165e75f8a6d30000004ee03133bfe6672d64ec98eec51d5a0000004c2322be6796201be8d41d10abc97b000000497e294ceb8d33bbf76d853309689800000046f07357a4aab6ba1139950c26b06400000044793662a30fafe060637c5344c0d40000004217aec1aba91e99ff3907d1a21a290000003fcb1f5e2f6ac9cc8ce53835bb7c6f0000003d92d17f2bc2a2d448925b5e567a7d0000003b6e1492e45464a816a80d1d5d5c78000000395c3dfa66909ea3b279319cbcfdd4000000375ca8d6c839afeb7feecb885fde95000000356eb5d812647def2fe9d5fbb527d40000003391cb0dcafa06d71adb429cf18a7c00000031c553b90f3277aca5c0cb7b6664f30000003008c02031f24465c64631181ef3170000002e5b8563d15e03b8b2873c0042649a0000002cbd1d5557629e7118f1bef76bee850000002b2d064ed954d625765dbdfd7059a200000029aac30c4b2d5c8d75fdc2e062151b0000002835da85fb45c5d7ad88641430e86200000026cdd7cc4bd6a6777bf8ee1c7ed185000000257249e49fd040d8aa938f30b0df5e0000002422c3a770fd60e78003b72e156e3200000022dedb9f85b379bf55a8183ba93be000000021a62bea3ca3e3518f5c312ca77d5300000020785218e5b04859c735a3f8d959240000001f54ef131ef005537d163a0b4c47be0000001e3ba6fa2d5d7bef547ae0cbdc863a0000001d2c210d48e94748343325d19b00050000001c26078ed3f5df1d2c5d771cef0c440000001b2907aa7680a5f362fef96f35dd460000001a34d15c157da954f7aae5f9467a3c000000194917579f29959a98318a3f7849e500000018658ef1a55198c95068779a87f3f50000001789f008becb3a2ee4b1e5340c780b00000016b5f4efa98e967c87e2073cde4f2600000015e95a58271c094ae40dc3ec498db90000001523df3e8d0b24273f2b7c24d202f9000000146544d603d3f6b7b302b20401593b00000013ad4e756e152933a64762045ed46800000012fbc184f2c94fab44a944705b43d70000001250656c250c368e6638e5ef66fe9f00000011ab0380c43dc40a0c44d350873be4000000110b66f60f7b7284d2262c1b47f4f400000010715ccca7936a6ff1320cff983ea70000000fdcb3c2fabce861ba6bd7706bd9000000000f4d3c463588f2f624691a4e1993650000000ec2c863b4a47520b32e03a95f355a0000000e3d2bbaf329a7b7832abb272a86a40000000dbc3b6ff1625a3bcf43512381e7f70000000d3fce1e0fff28e325db85b779a8fe0000000cc7bbcb5be90e3629e7575234e7f90000000c53dddc46f30a45f39dc68aafcaae0000000be40f07c9d0d978a7e7300430e7110000000b782b4bebd5f1b77b734453b7b2740000000b100fe2ad1d3ec661e69c12d319be0000000aab9b374fd665aef5c3319a395c7e0000000a4aacdbfd90bb515ce6483d53663700000009ed257fc5769ace5469773be3619d0000000992e6e4f0856cfc60e0954175e5a5000000093bd3d7a8e7816efbfeb8d40d8b8f00000008e7d024f1acdab304f896d667b5590000000896c091ec3748cf1a5f9d5e50517000000008488ad368c4a553ecda4d5a7bf48200000007fd1585bf97c1762cddacc766975f00000007b44824f0559ee4dfef1d9c832f3f000000076e0b050540e50f171be8d5036073000000072a474ab811340d5e2bfd864077ee00000006e8e6e4563701c4a09acf32566c3200000006a9d482e26f1a789dc7f0a84c093f000000066cfb93719ab0eb5ef49e88ba52ec00000006324838c0e2285ecad497321b14db00000005f9a7450339710c08c8e315a97a5300000005c30633e46cf2a2eb36fca92b8b57000000058e5324bfed9c8c54485b12ea9d03000000055b7cd509a1cd6b22c02953992713000000052a729ae70f5ed2627e7d3ad9f49c00000004fb245ff741438435720289890cdf00000004cd829c47d8d1aac8bce609a9567c00000004a17e5175c80b40566dc711a1058400000004770905f83f00e56018970168ab78000000044e14c09462ca5b6d2c1a0d956b1700000004269403f8708724612d9a210a159c000000040079ca7cfa6ccf0bfa3e964d65b600000003dbb9820af81a6f584fca736075df00000003b84708256e3cd8d205b2443e8604000000039616a6157c0867c321be66b1341d00000003751d0d37a72e79e672f5cb65709000000003554f536948c0f5b31115092bb9460000000336a2ef9506f0387153163627bebf00000003190db65d50ba14252bf12f9da74100000002fc85d6e3d97dd39e7db04edbfea600000002e101d7ad1afbf689ab220537fc8900000002c678939eec92fb8ae472662912f900000002ace13719468f6525f146b71d95c90000000294333d285026821c711e0d33a7d0000000027c666ccede33876f09416c7264c7000000026572d668900f66b5af0e085557c2000000024f50d122bedf805e4a98448d48110000000239f8f88b7a7fe90ce343704174540000000225642a35d5bd543ebf66fa240db300000002118b8372c9eabe2f7663a441945100000001fe685f1e0001656bbd1c71a4c75900000001ebf4537dd3685480d4d9b636ae0200000001da293035e83d4a8976bdcbf7345e00000001c900fc4bb484ec3537907fbc0ce500000001b875f43c610557f9f66c99d5ace200000001a88288236bbe12a367af82051f7100000001992159f17af435c1498ab11054d8000000018a4d3bb2d4a35174367d54ae8aeb000000017c012de4f2d3e765f0d5b48ecce6000000016e385ddab1e127837eab77e443ae0000000160ee242e9a19eab59f310583cff300000001541e0342ca661845df473e38cb520000000147c3a5ce0db2dd6a8046343976a0000000013bdadd75a8de9aac2724f11890ac00000001305fa17372b2428d732ff88ecab700000001254e0d47cb2a3b92972dd9eec561000000011aa25f770ae5b54b8ff3aeb59917000000011058f8520709d58607472f996c2300000001066e58c9493f2701844f47ad849c00000000fcdf214a9eac45e9739a8e97b5da00000000f3a810a8a3f1cea825ff5143a20f00000000eac6030bf7320140ab655e09e30f00000000e235f0edbc1b35fa1a5d44d8309000000000d9f4ee1b20c00890997621ea9ae900000000d20028c194c3cf063c2b048d4d9700000000ca54e88367065b33a8cfc29bb59600000000c2f08d948087e6eafb673ebfcfbc00000000bbd08fdef5b6273ed393434ffbfa00000000b4f27e2f29b68c8cf2976311d92c00000000ae53fd6741906338e5e7d92e842100000000a7f2c7b9a754814eef003dc0f54d00000000a1ccabea5f881cdc5a15ba1526e5000000009bdf8c96f52de7a276f2dd384c2d0000000096295f84c2cc414377e42d7a3b7c0000000090a82cf560c1c909daf8c81be01b000000008b5a0f01031b6c16c0d47c1ff4ac00000000863d30f692f0c290292d18c5b8f300000000814fcec1510db4e132b5ef356bfc000000007c903453d16376e71237160bcf340000000077fcbd18205f6f8c43a076b6f0b6000000007393d364e4dd1539281d3f337c03000000006f53eff752f09fc8683fc03fb6e3000000006b3b9971c5441cfca5a7e7d7a4d700000000674963ded42f6a0a577d0959451d00000000637bf038c3163a103455e7ddb8b4000000005fd1ebf51dee142b00535f181454000000005c4a1094621973d805a79a4d4f060000000058e323358f055a7e83c5b47b50c900000000559bf42d7c2c0291dd035ff044b50000000052735ea1d34a64387fe33df782cf000000004f6848278eb72c29ea5c06917796000000004c79a064dce101df6212fe05b5df0000000049a660b64b07d02231380734e13c0000000046ed8bd71a49871ab1382a2204b200000000444e2d8ca316c9fbcaff51c8b0830000000041c75a54ac177b8ac9ea3c572b42000000003f582f169a7267f38d430cffe8a3000000003cffd0d7624ea9e024d786bf0b42000000003abd6c701f411c02de6ebedadf9800000000389036473d2c74c55278896cadc30000000036776a0c1ae7cabd9e82da1346010000000034724a7510c5771acbee6e23d11300000000328020ffc5d3ce95d79cfe6379c10000000030a03db3bf6a36b685477bd61b87000000002ed1f6e71747e7db8c747519fe4b000000002d14a90545366db261b0c282f180000000002b67b657e9c8dfa917320b9028a50000000029ca86d188720f0594ba678fd7c300000000283c87da1fc7b57b8666db32f79c0000000026bd2c1d8f5f3794b6875668b20800000000254beb5bbb41fbcc9c22087cf28d0000000023e8423a5d83d8f32875890d0d1d000000002291b218770ddb393a17b9572ec3000000002147c0e35132c34ddb3ff0622ecf000000002009f8ed022152814b9b2cb3a435000000001ed7e8c466c2db4d014ea415885f000000001db1230e850ac8c321ec341bd776000000001c953e614a2e07fc9e49ecb62e1e000000001b83d51f98a7943390916b863a51000000001a7c85569a59fd170df242a3aa7200000000197ef09c4b84b4792cabfb2b3a7b00000000188abbef33a766bd8f6499f5095e00000000179f8f9741cdb3cfee65f1f9d5450000000016bd1707c21a6cc093da0c79cc9b0000000015e300c262c31dfad25bf0581d43000000001510fe3b3f0345374ebfac5ed0de000000001446c3bde6e2349c333b919abb1400000000138408535af76de72203b9ca052d0000000012c885a8f3a74728c9c3a72791b0000000001213f7f82b9d08bccefa4a0846af0000000011661def45907e64fdd41b3c7e240000000010beb89ac5ab4452c7e4ff198f6f00000000101d8b4fb725ffac74a9430c0b4b000000000f825b96b6f747bf222a041d3145000000000eecf117bcad5b76603769b15ca4000000000e5d15869ac8eb6e7b9d5b11adfd000000000dd29490302a54acebe0018acd89000000000d4d3bc8445bb6f08703117b5a9b000000000cccda9808b96b1e9f8e11b14fe3000000000c51422d38af9583d39f360d1336000000000bda4569d376f2d87015086c466f000000000b67b8d469ec9ff955e9b5c0e888000000000af97288fb508877056fe3bf9233000000000a8f4a2a5be470203032e599b9d1000000000a2918d420923bfb685ebad1274a0000000009c6b90d0aeb475484852e0ed3b300000000096806b9f0fc3d2d6f00779e7de300000000090cdf111c992c2585057b6bfe4e0000000008b5208e1dec658cbdabb7f2822c000000000860aae60d383d8c68cd5f61dda200000000080f5efc37dffc19f0f4779acf8e0000000007c11ed734ef49a10a8f493295cc000000000775cd965d792847f5d7314b2c2600000000072d4f67a548276cb76d09f677930000000006e7897dd078fb21f278e9d0e0130000000006a4620702b7084f8e28fb5ee584000000000663c023a4efcfb53cead8f12a4e0000000006258bdd9e6e78f91cd781b04aa70000000005e9ae1fde6c1a9ea5327a0478820000000005b010ae333bc626b35f7da1efdf0000000005789e1d6c52df9b6d60f6464bae00000000054341cbc486e6b84e426f1ba0b200000000050fe7d991f19c2309e30f257bd30000000004de7d2239035f7f2edb34d0a5c60000000004aeef356061c980a510665124ee0000000004812c506345e7af924964ad6bc30000000004552358002223d8347d874dd00d00000000042ac3d2416bcecfed4d7641e597000000000401fde09e77826c5f45044ee8fb0000000003dac23a526a207532d5d5209f640000000003b50226e75220bb3cbbaf533001000000000390af78f38e2e19278d785780ce00000000036dbc8907b6c5577bf91b8861a200000000034c1c30cb50a815b8aa59fda2ea00000000032bc1c6469d85060bc257d59f9a00000000030ca11757ef3beaaa2ee46855270000000002eeae6552f0a29f4fc6608e766d0000000002d1de60c864aea2aa17fd867a0a0000000002b6262574ea6786fa6cf48a2bb600000000029b7b3655610faa8f3a81eb9587000000000281d379df9484d196448238a43400000000026925365de5fe9c2909df68fa03000000000251670e6cb10858e374b561d98a00000000023a8ffd9837e2f970b007ba07d6000000000224975519ed65b4fd57b0d47fc900000000020f74b8b3fcfc7f9252a94b76e40000000001fb201ba9fb8d78fa8ea0f354e40000000001e791bdd5b5dde1402d67fcef5e0000000001d4c228d71a86560bac279eaf6d0000000001c2aa2d5e46a8eadc9b640053860000000001b142e08ec56c41d1e024da5d460000000001a085997b1ac0b77b9aae603b290000000001906beeb7ba29fa85464d9daf72000000000180efb404923363f6129bd00d760000000001720af80c5cd9eed743f8073774000000000163b80238ec96ede602d5b875ae000000000155f1509bb4d446f253d017b0bf000000000148b195e9d371042fcfd343896100000000013bf3b78ae79d04f10582ea52e400000000012fb2cbba08b7497cc0aa1c42f7000000000123ea17b8360531d527ecdf6cba000000000118950e0f9e0caaa58bc468ce9300000000010daf4ce722190164580f4f9129000000000103349c657ffc65cfc5fe53fca50000000000f920ed239178330d0ec6fd23f40000000000ef7056ad15de44a90203274f160000000000e61f160f7f76f9cfe7a5b222030000000000dd298c764304467ddaf5e1685e0000000000d48c3dd42c5b55d3ab9aea07f50000000000cc43cf993f85d3f84c9feee3830000000000c44d0774b22ae9c69003de13b40000000000bca4ca228d28337beca6ed8ab10000000000b5481a448a456237f7ec36de340000000000ae341745c5cb938013544098000000000000a765fc48df8483f002d9b7a8780000000000a0db1f202a3f4c5d052d5af4aa00000000009a90ef4f8c710b64c2ab1a757c00000000009484f517b7e1506a09c71baa4000000000008eb4d08a618cf8c2618ca4469f0000000000891e38a72607f3cfb410ea0f4e000000000083befa80c9a7a87ed1db42dff700000000007e94f86a86a5e6e4bf84f82ab20000000000799e292d1e37f752ba010be04d000000000074d897436447c8989ef7a0850000000000007042601e0016f87ef4c6a64a0a00000000006bd9b36e1e95b32101e5a6f97e0000000000679cd276d5a2a33c1e99f80e8a0000000000638a0f64f9be93517423d2df8300000000005f9fccad29fe5651b4169a3b5900000000005bdc7c6fd831315de1d16add550000000000583e9fe31549adb9e92f64fd5e000000000054c4c6c1ec1b7cb2300073617e0000000000516d8ec116734486970ec6fc0d00000000004e37a308da6dc03154763084be00000000004b21bbb3dfc2e13eef21abfe220000000000482a9d52ce78871053c9a253f60000000000455118748a1f272a9a1ef7994e000000000042940932de5a4d1b5f45ff21f900000000003ff256c37307642fcbbeb0f26b00000000003d6af30cdfd79b567e7e67f68d00000000003afcda3fb8a61ba9ab22161366000000000038a712736d3b01c32f5fef0be600000000003668ab46d885c2bde6efea3a6100000000003440bd845ca799bb87124a58db0000000000322e6ac96a6875fefa2fe29b1b00000000003030dd3153e7538edd73d1d2c300000000002e4747034b8217dea8a5787a0e00000000002c70e26371119e8b309a5554f200000000002aacf106d0acba1bcb4f7c9f77000000000028fabbea373125e0c348f7707200000000002759930bc1d3de80d3ba508bc2000000000025c8cd270ef3a19fcefabaa0ac00000000002447c773f7588c681b893bde98000000000022d5e567b7f37f5e604a41d861000000000021729078750f2a597f51b2ed4f0000000000201d37e300bbf0a0b50c44eed300000000001ed55072cf0f4664417231b8a100000000001d9a544c03973982b22dc7f60600000000001c6bc2b784239834536531cbb400000000001b491ff0fdc00d5864f06de0cf00000000001a31f4f6c96da167dcb991053300000000001925cf5b9ed6c68a9a1c56a03c00000000001824411a03df792d11a4e45c970000000000172ce069689374a537c29a10dc0000000000163f4794df8f0df2a83895f8650000000000155b14d363945790ac390f580c0000000000147fea219b8dc7a0fec1725e47000000000013ad6d1d0eca121d600cd201ca000000000012e346e0bbc2486107561d8dfb0000000000122123e3043bedcd2fa4f784e100000000001166b3d4e214920c66c6869972000000000010b3a982587bf748f5f46af1ce00000000001007bab415d4d78ed9a9160f9000000000000f62a0123ae34ec1f3249a320300000000000ec415083c5ac6bb38c862def800000000000e2bd7a9d4444b36805e858a2f00000000000d99a898f91962ba0413b442a400000000000d0d4aecd0cf367565fca0726200000000000c8684199669f3aa6904ce671400000000000c051bd9690927a77837b4d90000000000000b88dc15fbb3612ac47375bffe00000000000b1190d31d79ddbb014a560c4300000000000a9f081a11dc73c02559ae0d6c00000000000a3111e5b1a27e1b80df2f48f3000000000009c7800f4ca7478be339ba80e300000000000962263c455f8b53faf86db21d00000000000900d9cc5f221097ecb2bea597000000000008a371c8b87f63c066642dd70500000000000849c6d36b34378c190afd70a1000000000007f3b317cb7f3886bd1c93614f000000000007a1123b40de1386594060edc300000000000751c14eb26e4a1cd07acf6ef4000000000007059ec08165285706a51d81c8000000000006bc8a4f0c46f2b14373714f9f0000000000067664fbb5b82b36c278608f940000000000063310fe69f4c3f6917dab3630000000000005f271b99e2834601ecd77e5af000000000005b46baec50ed71f2d1a5fa67d00000000000578e4733474af7e0284c47f350000000000053fc2a5774fde79ae706c93f600000000000508ede3085da126a0a584108c000000000004d44ebe714fd010d83aa1e1ef000000000004a1ceb5cabe7a57d363a63913000000000004715829993581ce15ca22998a00000000000442d65403d907ab63d51c217a000000000004163540613d240afb19e01093000000000003eb61c3172dc5b199f2e97b3d000000000003c24971ca42d266c811d33e030000000000039ada9bda3aaaafcfbf4caf5300000000000375044328322b4f0824f1e33900000000000350b61523ed23add0dada61170000000000032de0641d7d162827a5e872420000000000030c7420d8adee2b164d9c9379000000000002ec62d45fb942aceeeae87069000000000002cd9e9a12d8b1d8f144adb1ba000000000002b01a19f266fdf13f8858666d00000000000293c8832155cb9543e432f605000000000002789d869dd34e9c50ee9d8d690000000000025e8d522e0fccc61099997a18000000000002458c8b7f26bb450962fd53d80000000000022d904b744255e75fe282f320000000000002168e19a422f9dca3e4366071000000000002007be80345432f5a6b660b6c000000000001eb500eb8f2ff681e2d27e393000000000001d701481d9b71f2702148b573000000000001c386ace0df3b25d3ab6ca438000000000001b0d7b055cb69e0932e38c8340000000000019eec1ce3cdebdab0e849b6630000000000018dbc109afbaaf5a60175a8540000000000017d3ff9ea4e3f54db364ae3b70000000000016d7094768c2fd276246054bf0000000000015e46e6109b5512c238c48a1b0000000000014fbc3bca091007cac521f96800000000000141ca27269fb2fb4b82770b59000000000001346a7b69ebb54c784cf04eca00000000000127974aff9e1d06e6bc287fcf0000000000011b4ae4fdc3ef92c6f2f786030000000000010f7fd2bfd4824d983b0660710000000000010430d599a2264668823e6095000000000000f958e4a141f53fa6013df02d000000000000eef32a8f08730a40474a9198000000000000e4fb03b2c1523ee9d0c426b8000000000000db6bfbfd50f001ded24773e3000000000000d241cd1df6142f7227c11b93000000000000c9785cb26a2beaca31e826c0000000000000c10bba892597c7e2f78d8ee1000000000000b8f81ef514beb53eeeaedb95000000000000b139e932116e8b1c346e7b07000000000000a9cd9dd97aa4ecf05768cb2b000000000000a2afe5664b3197616eee8cbb0000000000009bdd8ac815b8a096007563c800000000000095537a045279b92281bfa1c40000000000008f0ebee570e3a0d6476de9a6000000000000890c83b7246a66fa9a99f523000000000000834a100f694e58e6c21967640000000000007dc4c7a3c309e14ae3ede5f6000000000000787a292a3af0dd80349c3e8a0000000000007367cd45aa34d207c693de070000000000006e8b657cdef9e2985b09bc2500000000000069e2bb3c3078d8161e6c9b08000000000000656baee11a4decb665b0e4b6000000000000612436cf7b127afb7b936d300000000000005d0a5e9016344a7f553426cf000000000000591c45f7fcaf9c7851945b1e0000000000005558205883dcb27f2bd48a3900000000000051bc33b774ed881974cc5a990000000000004e46d80f230068e9630dce8a0000000000004af6769618d6cf473dd9fe9200000000000047c9890e12493bcc7347897100000000000044be9919f87f08d08053fc0300000000000041d43f9a9ac07304eea87b610000000000003f092411e06f66cab93ac96a0000000000003c5bfc0c334d11786af7685800000000000039cb8a8fe3b4b0a8674abc1b00000000000037569f924adbbaea25a6358d00000000000034fc17727179f014532f0ef600000000000032bada7903756084a04fe3770000000000003091dc5d5b5471a98dc2a6b40000000000002e801bcf7246b074f7522db50000000000002c84a2068392077a2a23be820000000000002a9e825434192b8e46462d0e00000000000028ccd9bc1086b166e803023d000000000000270ece8f366add076e9fcafb0000000000002563900bfe4d895330b2f72700000000000023ca56017e563d34bf6d18b000000000000022426076bebf1da365cc98ab00000000000020caf7557ac8c04177cd2f080000000000001f636a184a5935d1f90d56890000000000001e0b0f7c11d4eadcfa7a626e0000000000001cc14534971849d2b7a7480a0000000000001b856fa41bc26d36d56225fd0000000000001a56f995de3f8c53fae1905f000000000000193553fb64324d20927670fb000000000000181ff5ac72017f4b34a403d000000000000017165b2994693c95d4e53f750000000000001618066121fe8b4a4fd2a47100000000000015247e769b98c7eafa1ec3a2000000000000143b4f8c538fab8555528c2f000000000000135c0a8f44ad343c8333287100000000000012864505029b3e8ccda87c6b00000000000011b998dbae72cf6e634c613200000000000010f5a43bdae9fd1d21e325ee000000000000103a095c4c6ab52168fbef7a0000000000000f866e57822341b6786c43ff0000000000000eda7d02f5df249414eed90a0000000000000e35e2c8012e6ec59083ac6a0000000000000d98507e57110020176fc58e0000000000000d017a480204b9dc590ecaf90000000000000c71176ed6f79772e08f181b0000000000000be6e2434e3b5cdc4da973380000000000000b6297fcb42e16c2d69bb95c0000000000000ae3f89aa3db782e0b679e7d0000000000000a6ac6c7be654277e43de16e00000000000009f6c7bd9286abd4d5736dd70000000000000987c329a8064a325472ff74000000000000091d8313a3659ca3bbbae01600000000000008b7d3c476931b38e3089215000000000000085683ae93d5db37acf1755e00000000000007f9635718969c46321cf04600000000000007a0453fe61380e73c34dbee000000000000074afdd29e7022e5feddd41500000000000006f9634c7cf512561e1b24ed00000000000006ab4dab00ae855be228f1240000000000000660969960f3e91af36a3eb00000000000000619195ec3b79aa68ec16d6c00000000000005d4b2cd2dd11565bbc1e50a0000000000000593413125c2e43397e4b0ec0000000000000554a44201ca4b0c24c2f2760000000000000518bd12da4f88536f10342e00000000000004df6e041a1452c5cfc2622e00000000000004a89ab5a5c1823c9729866d000000000000047427f994b627342954aaf10000000000000441fbc775386b91431a8ca00000000000000411fd301664e65e024036de00000000000003e41451d2725596a6595c4000000000000003b82a4d54175b9c892199c0000000000000038e293ad214b7d0aa0f5ef90000000000000365fc1fbc19d20bd481d697000000000000033f8ee4d46a31d04dd71b28000000000000031ace4cb1d9e3a250151d3800000000000002f7a7eaa5e3c77d56136f1700000000000002d60a1a02c883a5c55daba200000000000002b5e3f5bdce511f168288ad0000000000000297255069e2359819b33f670000000000000279beac87017eac63366c5d000000000000025da13522f79146efa7226e0000000000000242beb6c81f655ba732946300000000000002290998b6fa62a3def1846c000000000000021074d6678ed85cbd78574000000000000001f8f3f94f9ffc8d6ee7dca100000000000001e27b12eaef5ab51ad3c10300000000000001ccfeb702d4d69938b656ce00000000000001b873f632960b51b1b58f2f00000000000001a4d058a600c6271d3423c3000000000000019209d90fe5d67f230bb498000000000000018016dfd62a4acb85d02ca8000000000000016eee3e713cad104396314e000000000000015e872afcd2c0d024980261000000000000014ed93bf7e9e73c9aeb602b000000000000013fdc64321974623ca4b16f000000000000013188eee45a2ffad1345a9b0000000000000123d77bf379bc44d9e4c7a40000000000000116c0fc5a82fbbf817ea457000000000000010a3eaebb7688c68a0ef82500000000000000fe4a1c14bf3e33351926ab00000000000000f2dd1499df62ba45a630ae00000000000000e7f1acade29f4de5f96e5c00000000000000dd8239fe302f9988d6d04500000000000000d38950bc67172a38f98a3500000000000000ca01c0f5fc3a888aaf8e8d00000000000000c0e694085f7473881b7e8900000000000000b8330a3079b9b3c1cc9a3900000000000000afe29834628af516baf51c00000000000000a7f0e52636e9d42d20ff7300000000000000a059c83f073c34558019c500000000000000991946d0dc8e5c6b2d5cd300000000000000922b924edff6796531365f000000000000008b8d066ab903e317ef21cd00000000000000853a274641a4a4abc74faa000000000000007f2f9fb8b74715effc66c100000000000000796a3fa699bbea44ea6b010000000000000073e6fa6b70fbdab638ba3c000000000000006ea2e554bb00443c4f920500000000000000699b362d4acef7ab9b76290000000000000064cd41d8694145ccfc2a0e0000000000000060367afc0f5ee76ca2a3fd000000000000005bd470b998f5b0c1f089f20000000000000057a4cd7454d3c7a43ee85d0000000000000053a555a55e4ecf5e37c016000000000000004fd3e6bc31f702e1b9824e000000000000004c2e760b75195a5ed8aa4d0000000000000048b30fc16d6ac3ea11de4700000000000000455fd5ebab8426fb4c6ec6000000000000004232ff85701a0e3a5ede36000000000000003f2ad79058bb685c7738c2000000000000003c45bc36e5bb3f32a97b210000000000000039821df86f655df04055c00000000000000036de7ede2513f6835a2a9600000000000000345971b8b4dbe7f9493ba60000000000000031f199663ea0bf15f8b2b3000000000000002fa5a820392be9774ccc38000000000000002d745ed0f3aa89c2552120000000000000002b5c8c7061714a24f4d72200000000000000295d0d67e160907ceee953000000000000002774cafcb577313e8399050000000000000025a2bac0e255e272f37caa0000000000000023e5de0a3166f36445c49b00000000000000223d416f1350a5b743a4e80000000000000020a7fc49230c9cd0a225e3000000000000001f25303d0cb58aad6786ff000000000000001db408c79d980f7dd66997000000000000001c53bacfc5930d3b1c7eec000000000000001b03843d541bb39debfbf20000000000000019c2ab943d85cf0499936b0000000000000018907f94374941a6ef664900000000000000176c56dc7c1ad7ce7d21cc0000000000000016558f938a9b2f63c30dc900000000000000154b8f12b3506fe3cf722000000000000000144dc1954c63c63fbb9be500000000000000135b99eb6365c6059f913e000000000000001274912fc6fbf390887ce4000000000000001198268143ff3abe7df6490000000000000010c5debef3101f9a237df0000000000000000ffd44477529317231c868000000000000000f3de6baff15f974cdc380000000000000000e875ac01519431e421f7c000000000000000dd939cad94e7b92877ee3000000000000000d3321e6d099ed26876775000000000000000c94b5830321fd7a9dd604000000000000000bfd9b405e7946b70e8f5a000000000000000b6d7dc240af6ca3569f10000000000000000ae40b81149403a642d81f000000000000000a60f69ee86e88164cd5e70000000000000009e3f4bde96d8b6dc0682d00000000000000096cbed8aef256716daecb0000000000000008fb111c41c8e011f8be7f00000000000000088eaac3cc2c2f332855640000000000000008274df5e04efb842c8e480000000000000007c4bfa343df3e8d991aad000000000000000766c7672fc1c3d10eade100000000000000070d2f68f3f1b49e9ddc460000000000000006b7c43ef0267d9c1daab100000000000000066654d2d282b7b34aed7c000000000000000618b2470e366acdce333b0000000000000005ceafdd7c91dcea6a641500000000000000058822df1ba045c9a2f5b2000000000000000544e284dde845e286ce91000000000000000504c7e17f7db3c609c6750000000000000004c7adcc550b86fcf1f73c00000000000000048d70cd09feea57639957000000000000000455ef08436d4f525f4c74000000000000000421082d1dc718e15742900000000000000003ee9d637bcfba7e7cb5010000000000000003be913b1dc23767b62c4a000000000000000390c79b77e774c5b2421400000000000000036525b44048fa321dc29600000000000000033b91eeab813c4b8d8686000000000000000313f3df510786d4b74aad0000000000000002ee3438afa4bf9b6e8e220000000000000002ca3cbe4b13af151ca01b0000000000000002a7f8385c17df28a452e400000000000000028752680ca4a9819330ca00000000000000026837fc39f041bd17966600000000000000024a9686b696b4ace192f100000000000000022e5c72072d5c3cedf48300000000000000021378f793e99bed3310670000000000000001f9dc164a350c9fd5ae6e0000000000000001e17689a9463343cfe5700000000000000001ca39c135076c7c00d2b80000000000000001b417d84acdbbb7d32b4700000000000000019f038e538f5cc5e0603700000000000000018af03f4f7d71145fabd8000000000000000177d1dcb70e5228b4b3c50000000000000001659ce6adb560ec2c2eb9000000000000000154466582abafa32537b3000000000000000143c3e37c585cd827a24f0000000000000001340b66eb0aa0ab84082c000000000000000125136c7fdf8055f6069f000000000000000116d2e1e4cd34447a4a31000000000000000109412092f3029f719acd0000000000000000fc55e8e46998a6a647c10000000000000000f0095d5ef1a8f98cd2260000000000000000e453fe34f94a8c8367a50000000000000000d92ea4fa8f93cbc83a2e0000000000000000ce92808bf648222336400000000000000000c47911239deac052fbc30000000000000000badc249d6ebca19f34bf0000000000000000b1b5d2e55b598b547e3b0000000000000000a9007a8f4de26ab2f2ef0000000000000000a0b6bd9698b252d8d239000000000000000098d37e432608afcbf39800000000000000009151dc32b82f603c3fdd00000000000000008a2d31849c6afefd234c000000000000000083611026475585d2751800000000000000007ce93f3f608998139af8000000000000000076c1b8bbd631ac83776c000000000000000070e6a6f29ef437ce044b00000000000000006b546267e1e02a922790000000000000000066076fa948a13a9ae2db000000000000000060fc7d43500a5970479600000000000000005c3061ce768302244fb0000000000000000057a01a133664952ec26b00000000000000005348c743c4c6eae4c83400000000000000004f27ad4a9a900636583600000000000000004b3a312cd717d2f9b3eb0000000000000000477dd77f97f23184f567000000000000000043f042ef6a0f10237c770000000000000000408f32d903a4aa21d9a700000000000000003d5881f27e29958ba0fc00000000000000003a4a250452003a6ec8720000000000000000376229b15c8ce3c6a26e0000000000000000349eb54d42f60becffe2000000000000000031fe03c08a3c8bbdad8100000000000000002f7e6679c61ba606510700000000000000002d1e436b45f45d210b4100000000000000002adc1414af15ab43220f000000000000000028b66497f8f9d5247605000000000000000026abd2d94779b57ba50f000000000000000024bb0da923bd39c64410000000000000000022e2d3f89b80e2e288f000000000000000002121f416d299a6ac587c00000000000000001f774af798e57c24fc6f00000000000000001de1c3829abe14d7123e00000000000000001c6055eac7c7db96782100000000000000001af2070d8f7dcf9bd7fd00000000000000001995e7d998297fad33450000000000000000184b14bc9824eae31a3b00000000000000001710b517fe2665d8b685000000000000000015e5fabc1835273c503e000000000000000014ca21696d63ec2a1704000000000000000013bc6e580104f976da3c000000000000000012bc2fc43a2e14b84d45000000000000000011c8bc812cb6db4ce511000000000000000010e1739004ab27942fff00000000000000001005bbbc57430baa5ab500000000000000000f35033d1ff3f340de3200000000000000000e6ebf5a320fee52e38e00000000000000000db26c15eaa33286f3e600000000000000000cff8bdaefeff5ed35e000000000000000000c55a72dcee29334fa5700000000000000000bb44c62485b3e16d2f300000000000000000b1b0f5422e86070e70f00000000000000000a89892356e786536e80000000000000000009ff57f36d896d7fbd120000000000000000097c1eadec6be33a4a2b000000000000000008ff84c7a9d019d3a698000000000000000008893608e688fbaf547200000000000000000818e2580ce2630e8432000000000000000007ae3d86f4b8ee93be3000000000000000000748ff228ef4af7686b8000000000000000006e8e244db7494c71a640000000000000000068da5690e4b929104b4000000000000000006370a41c9f3a18804b9000000000000000005e4d59155c98d168ed700000000000000000596cf03b8d18076c35a0000000000000000054cc10aa251c28b41b40000000000000000050678bb0a6a125730f3000000000000000004c3c5ac763ce71021750000000000000000048479d9cbc6da98cbe6000000000000000004486983a2d319979dad0000000000000000040f6b1400f28674468e000000000000000003d957036f93d4edd09a000000000000000003a607bf5bc3237f1157000000000000000003755991b03846a20c2b000000000000000003472a899ab621fca19f0000000000000000031b5a656ec815367ddb000000000000000002f1ca7d9839eb16ba64000000000000000002ca5db0909d1d5526d4000000000000000002a4f84fcb731ed03d8400000000000000000281800d8d781742599a0000000000000000025fdbeba3c4ebbea99c0000000000000000023ff42af051f5c889bb00000000000000000221b23bc196cc54f35a0000000000000000020500aeebc630c3ac22000000000000000001e9cb279a50aa3b8441000000000000000001cffe4dd10c704d3896000000000000000001b787c19486067f5572000000000000000001a0560eb1a38be94e890000000000000000018a58a11ce389051942000000000000000001757fb9e21a40084ff000000000000000000161bc649da9fa9bd3930000000000000000014f006d78c19af1bd400000000000000000013d3e57a24176b975700000000000000000012c69543e6ac0d029050000000000000000011c7539c78e5cca82f80000000000000000010d567bda6a7aafac9f000000000000000000ff022368f34127870e000000000000000000f16dc74eb455bbabb2000000000000000000e48f854202bd77e0b2000000000000000000d85dfb1d9fcf8f8b1c000000000000000000ccd0407e74c74550d6000000000000000000c1dde0b1701ae8ffe7000000000000000000b77ed4ed9214397b75000000000000000000adab7ed690aeed47fc000000000000000000a45ca3447ceda227c60000000000000000009b8b654d27d6a8121d0000000000000000009331418c0594a4f6c40000000000000000008b4809a59b3055408100000000000000000083c9e0038202e798840000000000000000007cb133c6546763319300000000000000000075f8bcead47681e6f90000000000000000006f9b789fe0d7b6aabb0000000000000000006994a5cac7c6ea608700000000000000000063dfc1b7c6e9a3360a0000000000000000005e7884f481a0d064c3000000000000000000595ae05271977278e80000000000000000005482fa0f4f8883d75d0000000000000000004fed2b21a834abcbec0000000000000000004b95fca7cb07aed4eb000000000000000000477a25777224c06687000000000000000000439687cc7c8580f6710000000000000000003fe82f15418fc8f3160000000000000000003c6c4ddafe0598d21800000000000000000039203bc505ad329551000000000000000000360173b55d3357aec4000000000000000000330d91fd8843c66e07000000000000000000304252aa4fb2a1e6e60000000000000000002d9d8fe56943a9a0af0000000000000000002b1d406be24964c07400000000000000000028bf76185173d838d700000000000000000026825c7fcbb422beb5000000000000000000246437a0b8d3192e00000000000000000000226362a29bd5c00c67000000000000000000207e4ea601cb2c34fe0000000000000000001eb381a3c1187413bb0000000000000000001d01955acfc822bbad0000000000000000001b67364beee3e5ba3600000000000000000019e322c28365fc0c89000000000000000000187429e9ece2877c1800000000000000000017192aeec2c8f6bfe900000000000000000015d1142b58ca3751d8000000000000000000149ae25f020962fdcd00000000000000000013759fef828a679cc50000000000000000001260643433e21a60e5000000000000000000115a52ca5a1faa593000000000000000000010629af23a0a3776bd0000000000000000000f7876f479eda918ef0000000000000000000e9b2b8f690091a7270000000000000000000dca076bc1bd77e4a70000000000000000000d0462988d1c3e71910000000000000000000c499e0dc51be4e19d0000000000000000000b992335657920af4c0000000000000000000af2637a92277c14750000000000000000000a54d7de8a7c9f719a00000000000000000009c0009318ee8432ce0000000000000000000933649a3d9feb628500000000000000000008ae916acb206b1f8100000000000000000008311a99ba325d7e8e00000000000000000007ba9987f2cce245c5000000000000000000074aad14551f36a9c000000000000000000006e0f951c6f9431410000000000000000000067d274115bd8c0482000000000000000000061ee48e76d9c622ba00000000000000000005c5e3527bc30372f50000000000000000000571d9d64885eef8f40000000000000000000522825ae64737364c00000000000000000004d79ae3855e043e630000000000000000000490e5028c56158e85000000000000000000044e25a94bae191c00000000000000000000040f24fa372e04455900000000000000000003d3ae1d8070a74dd6000000000000000000039b8f17f6b06ae317000000000000000000036698a40ade45f62f00000000000000000003349e0cdef5f01ed50000000000000000000305750b42afa926c000000000000000000002d8f5a4871c50b8dd00000000000000000002aefa0b0e1ae8f5fb00000000000000000002875e80818b78e2170000000000000000000262013999b98648b6000000000000000000023ec24360fd8de36a000000000000000000021d8369de5d4f8b9100000000000000000001fe2820170fb4f38d00000000000000000001e0956952c250537e00000000000000000001c4b1c394399abf7d00000000000000000001aa6513340dc0eb5b0000000000000000000191988f90a58f04c6000000000000000000017a36b0c2e75588eb00000000000000000001642b1e4c2200959e000000000000000000014f629eae330b0ff9000000000000000000013bcb07e3a82c8bab00000000000000000001295330aa48ce53600000000000000000000117eae296e28b365b000000000000000000010782cce60a1d3aad00000000000000000000f80c7801ab3d462400000000000000000000e97a39b03f8e6ed800000000000000000000dbbf29e66bf1ef7a00000000000000000000cecf1830e747062800000000000000000000c29e81b03736797000000000000000000000b722879d17a7633600000000000000000000ac50e64fd172496e00000000000000000000a21fecc22fcfdb540000000000000000000098867486fdbfead2000000000000000000008f7bda2f812286e90000000000000000000086f7f61a7035a461000000000000000000007ef315a58a9fb022000000000000000000007765f4bdd6a9e3d4000000000000000000007049b7c84e6623ad000000000000000000006997e5df7341736500000000000000000000634a636027028a31000000000000000000005d5b6cc2aa16c5060000000000000000000057c591baa3790fb5000000000000000000005283b09b70312325000000000000000000004d90f1fc17849ac80000000000000000000048e8c49875bb713b000000000000000000004486d96b6804a9a70000000000000000000040671fffd636d05b000000000000000000003c85c2f4c80ccc520000000000000000000038df24b2a54e59e700000000000000000000356fdc4e28573d42000000000000000000003234b2975db9a5c7000000000000000000002f2a9f5189d67193000000000000000000002c4ec69283f31b9a00000000000000000000299e7646a95b546200000000000000000000271723d82702e1080000000000000000000024b669f6ff0e9b3500000000000000000000227a0680b25001c400000000000000000000205fd8852fb5af70000000000000000000001e65de6816a92c8b000000000000000000001c8a341c253e7dcd000000000000000000001acb1177ffe67f14000000000000000000001926c8a25d57743600000000000000000000179bc494e140b99500000000000000000000162887b3ddabbeb70000000000000000000014cbaa7a5f30b359000000000000000000001383da38e4ce6d1600000000000000000000124fd7e63e1e635c00000000000000000000112e770115dfc85d00000000000000000000101e9c81b7688b62000000000000000000000f1f3ddab6b48ba6000000000000000000000e2f60081b1df6d2000000000000000000000d4e16abd309a67d000000000000000000000c7a83371fefdc1d000000000000000000000bb3d41fdcd668ab000000000000000000000af944215c1040f7000000000000000000000a4a1987d7960a140000000000000000000009a5a5863c90fff800000000000000000000090b4395644e41af00000000000000000000087a58dc8d7bf5450000000000000000000007f253a23cb8fb37000000000000000000000772aac5604171310000000000000000000006fadd3df0af5e9400000000000000000000068a71a4f25d10bc000000000000000000000620f5c3228c54650000000000000000000005bdfe263a9a149a00000000000000000000056125bc24060de700000000000000000000050a0d740d59e9b50000000000000000000004b85be4c8f3ff9400000000000000000000046bbcf86abb647c000000000000000000000423e19c9aacf2bc0000000000000000000003e07f77958ab5880000000000000000000003a150a15d6656bd000000000000000000000366136116e8cf8600000000000000000000032e89ee1fcce3fe0000000000000000000002fa7a34de7f341b0000000000000000000002c9ad9ee1198a5700000000000000000000029bf0de4e40f37400000000000000000000027113bc470497e1000000000000000000000248e8ea3e64161400000000000000000000022345d5edbba0de000000000000000000000200027fec8197280000000000000000000001def95499f60b900000000000000000000001c0070760a26b030000000000000000000001a30a70090b47b4000000000000000000000187e46a24953be400000000000000000000016e77b64c2aee9d000000000000000000000156a8dd3c8db4080000000000000000000001405e14917b63f700000000000000000000012b7f252a45dc5f000000000000000000000117f552fe2b9977000000000000000000000105ab466b8b90e30000000000000000000000f48cf6ccf862fa0000000000000000000000e487965f9ec5b60000000000000000000000d5897f4a4b3d700000000000000000000000c78221d0bb17310000000000000000000000ba61f386733de10000000000000000000000ae1a5f8cde23f30000000000000000000000a29db7b38593ac000000000000000000000097df268629ec0800000000000000000000008dd2a222d323b70000000000000000000000846cdfe3896e2d00000000000000000000007ba348b8d6613e0000000000000000000000736bee4092a69e00000000000000000000006bbd8078e600140000000000000000000000648f441ac907a300000000000000000000005dd9097e742a76000000000000000000000057932414cbc19a000000000000000000000051b6625a882d6900000000000000000000004c3c064fdcd5bb0000000000000000000000471dbe5b803431000000000000000000000042559ea38689ec00000000000000000000003dde1ac4e4129f000000000000000000000039b1fff3b2409f000000000000000000000035cc6f6ed9a0ea00000000000000000000003228d950de1a0500000000000000000000002ec2f7aa17592800000000000000000000002b96c9edb53f19000000000000000000000028a0909f5cd498000000000000000000000025dcc94a5ea7e7000000000000000000000023482ab1b9322d000000000000000000000020dfa14185489200000000000000000000001ea04bb249634100000000000000000000001c8777e67153c000000000000000000000001a929ff3943bf8000000000000000000000018bf675f6744f70000000000000000000000170b98831e46b000000000000000000000001575221cb8339b000000000000000000000013fa1501fa740d00000000000000000000001298a1fc3c39480000000000000000000000114f17c1b02e140000000000000000000000101be112f35c9600000000000000000000000efd82f26a715700000000000000000000000df29afbd9f60e00000000000000000000000cf9ddd28cfa8d00000000000000000000000c1215ac21075500000000000000000000000b3a20ef033ec500000000000000000000000a70f0ea631153000000000000000000000009b5889f52508f00000000000000000000000906fba0855202000000000000000000000008646d010a1b6f000000000000000000000007cd0e571c49d4000000000000000000000007401ecbfdbd63000000000000000000000006bcea3db036a000000000000000000000000642c86bff69f5000000000000000000000005d11c356f6b530000000000000000000000056752ddfc97e700000000000000000000000504e363fd1eca000000000000000000000004a94ddd83ba57000000000000000000000004541ae2536f6d00000000000000000000000404dafd2efa2e000000000000000000000003bb262854d36d000000000000000000000003769b5055dc3100000000000000000000000336dfe0dcf6c8000000000000000000000002fb9f56f0115e000000000000000000000002c48adc097f370000000000000000000000029158e5e6f90400000000000000000000000261c4de371fca000000000000000000000002358ece51b0af0000000000000000000000020c7b11f12060000000000000000000000001e6520d6176c1000000000000000000000001c2dfe9ebf38e000000000000000000000001a1f45536aa2300000000000000000000000183624631be0c00000000000000000000000166ffc4880efd0000000000000000000000014ca5b50294fe000000000000000000000001342fa80d19680000000000000000000000011d7baca3c1a9000000000000000000000001086a250d9fd0000000000000000000000000f4dd9f8523e3000000000000000000000000e2bab064772f000000000000000000000000d1e7cfd30909000000000000000000000000c24d38b78151000000000000000000000000b3d4caca1bc8000000000000000000000000a669edb53a4a00000000000000000000000099f976fff2020000000000000000000000008e7190d8114a00000000000000000000000083c1a359c63d00000000000000000000000079da3e8e4df800000000000000000000000070ad06a4328b000000000000000000000000682ca0bc6d4e000000000000000000000000604ca1b434ad00000000000000000000000059017d666ba1000000000000000000000000524077b3fc510000000000000000000000004bff95eaa26f000000000000000000000000463591c2a4d800000000000000000000000040d9cca60ba70000000000000000000000003be44463c063000000000000000000000000374d881a5bf9000000000000000000000000330eae68ede30000000000000000000000002f214bc836f80000000000000000000000002b7f6a07ef8000000000000000000000000028237fe81b9f000000000000000000000000250869b7ec620000000000000000000000002229620648ea0000000000000000000000001f81fb3d05570000000000000000000000001d0e1944f0dd0000000000000000000000001ac9ebfc7df600000000000000000000000018b1e9b055af00000000000000000000000016c2ca50cf6f00000000000000000000000014f982a3a0d90000000000000000000000001353401f585700000000000000000000000011cd64be4d790000000000000000000000001065836a33bf0000000000000000000000000f195c5ba10a0000000000000000000000000de6da02b0610000000000000000000000000ccc0de0d1d70000000000000000000000000bc72dde12870000000000000000000000000ad6918d4f3600000000000000000000000009f8afdf968b000000000000000000000000092c1cc50847000000000000000000000000086f8731bafb00000000000000000000000007c1b70f186700000000000000000000000007218b877759000000000000000000000000068df93d67fa000000000000000000000000060608d466880000000000000000000000000588d56507bc00000000000000000000000005158b3a7a3700000000000000000000000004ab667b7e250000000000000000000000000449b215a2c300000000000000000000000003efc6940d97000000000000000000000000039d0932228c0000000000000000000000000350eada25fd000000000000000000000000030ae759e1d200000000000000000000000002ca8483c902000000000000000000000000028f518100470000000000000000000000000258e61069ed0000000000000000000000000226e1f1ef5500000000000000000000000001f8ec3f8ebd00000000000000000000000001ceb2ee5c2b00000000000000000000000001a7ea3e0a6c00000000000000000000000001844c4cac3d00000000000000000000000001639899b289000000000000000000000000014593a9bba3000000000000000000000000012a069a7ddc0000000000000000000000000110bed45a9500000000000000000000000000f98dace28100000000000000000000000000e4482446ae00000000000000000000000000d0c6947c7700000000000000000000000000bee478cd2300000000000000000000000000ae8027f505000000000000000000000000009f7aa458580000000000000000000000000091b75f976000000000000000000000000000851c12351700000000000000000000000000799087559b000000000000000000000000006efe7ab58a0000000000000000000000000065516b8526000000000000000000000000005c767fbf3e00000000000000000000000000545c5d2077000000000000000000000000004cf3111d5d00000000000000000000000000462bef1f00000000000000000000000000003ff97c5eaa000000000000000000000000003a4f52bb3b0000000000000000000000000035220fe14f0000000000000000000000000030673c1186000000000000000000000000002c153c1eb30000000000000000000000000028233b993f000000000000000000000000002489212c5f00000000000000000000000000213f7bc1da000000000000000000000000001e3f78ddfd000000000000000000000000001b82d44d0b000000000000000000000000001903d0366a0000000000000000000000000016bd26f96b0000000000000000000000000014aa04abf20000000000000000000000000012c5fae22100000000000000000000000000110cfb5c2f000000000000000000000000000f7b4d7091000000000000000000000000000e0d89bf00000000000000000000000000000cc0910244000000000000000000000000000b91889825000000000000000000000000000a7dd290c60000000000000000000000000009830ae67100000000000000000000000000089f009a400000000000000000000000000007cfb383e90000000000000000000000000007134e55ea00000000000000000000000000066824e6b70000000000000000000000000005ccaf029900000000000000000000000000053f87176d0000000000000000000000000004bf65b46500000000000000000000000000044b208bc80000000000000000000000000003e1a687b8000000000000000000000000000381ff0e7700000000000000000000000000032b469d070000000000000000000000000002dcae4047000000000000000000000000000295789fd8000000000000000000000000000254f9a5f000000000000000000000000000021a93eaac0000000000000000000000000001e5b87e370000000000000000000000000001b5e4ab8800000000000000000000000000018aa1dca900000000000000000000000000016383a67000000000000000000000000000014027c4c80000000000000000000000000001203464be0000000000000000000000000001035830c80000000000000000000000000000e948d4670000000000000000000000000000d1c313a40000000000000000000000000000bc897e380000000000000000000000000000a964921400000000000000000000000000009821974100000000000000000000000000008892c85000000000000000000000000000007a8e545300000000000000000000000000006dee8a7800000000000000000000000000006290fb3900000000000000000000000000005856a81f00000000000000000000000000004f233f7c000000000000000000000000000046dd4cd800000000000000000000000000003f6d8e43000000000000000000000000000038bf23e9000000000000000000000000000032bef9f400000000000000000000000000002d5bf8ac000000000000000000000000000028867fe30000000000000000000000000000243095620000000000000000000000000000204d718000000000000000000000000000001cd1aafc000000000000000000000000000019b2d14d000000000000000000000000000016e797700000000000000000000000000000146779cd0000000000000000000000000000122ae6550000000000000000000000000000102aee3600000000000000000000000000000e616ae300000000000000000000000000000cc8b8e600000000000000000000000000000b5bdb4c00000000000000000000000000000a163e33000000000000000000000000000008f3d778000000000000000000000000000007f0f1520000000000000000000000000000070a48000000000000000000000000000000063cda9b000000000000000000000000000005860718000000000000000000000000000004e3604100000000000000000000000000000452c72f000000000000000000000000000003d246e7000000000000000000000000000003602b3d000000000000000000000000000002fae095000000000000000000000000000002a1094d0000000000000000000000000000025160f90000000000000000000000000000020acfb2000000000000000000000000000001cc513d00000000000000000000000000000195062c000000000000000000000000000001641de500000000000000000000000000000138e68f00000000000000000000000000000112b967000000000000000000000000000000f108fc000000000000000000000000000000d3504a000000000000000000000000000000b91f44000000000000000000000000000000a20bd70000000000000000000000000000008dbd830000000000000000000000000000007bdff80000000000000000000000000000006c2d5c0000000000000000000000000000005e62d900000000000000000000000000000052498f00000000000000000000000000000047ac750000000000000000000000000000003e60a0000000000000000000000000000000363c290000000000000000000000000000002f1d7700000000000000000000000000000028e3890000000000000000000000000000002374400000000000000000000000000000001eb58e0000000000000000000000000000001a933e00000000000000000000000000000016f8db00000000000000000000000000000013d6bc000000000000000000000000000000111ce10000000000000000000000000000000ebf430000000000000000000000000000000cb14c0000000000000000000000000000000ae9d4000000000000000000000000000000095f0a0000000000000000000000000000000809e700000000000000000000000000000006e2cc00000000000000000000000000000005e46b0000000000000000000000000000000508cb000000000000000000000000000000044bf500000000000000000000000000000003a947000000000000000000000000000000031dc200000000000000000000000000000002a5d5000000000000000000000000000000023f4900000000000000000000000000000001e752000000000000000000000000000000019c56000000000000000000000000000000015c2e0000000000000000000000000000000125a700000000000000000000000000000000f71d00000000000000000000000000000000cfb600000000000000000000000000000000ae270000000000000000000000000000000091da0000000000000000000000000000000079d100000000000000000000000000000000659f000000000000000000000000000000005485000000000000000000000000000000004639000000000000000000000000000000003a2300000000000000000000000000000000301600000000000000000000000000000000279f00000000000000000000000000000000209d000000000000000000000000000000001aba0000000000000000000000000000000015e40000000000000000000000000000000011d5000000000000000000000000000000000e86000000000000000000000000000000000bc20000000000000000000000000000000009840000000000000000000000000000000007a60000000000000000000000000000000006270000000000000000000000000000000004e70000000000000000000000000000000003ea0000000000000000000000000000000003180000000000000000000000000000000002730000000000000000000000000000000001ea0000000000000000000000000000000001810000000000000000000000000000000001290000000000000000000000000000000000e70000000000000000000000000000000000b000000000000000000000000000000000008700000000000000000000000000000000006500000000000000000000000000000000004d00000000000000000000000000000000003800000000000000000000000000000000002a00000000000000000000000000000000001e00000000000000000000000000000000001600000000000000000000000000000000000f00000000000000000000000000000000000b000000000000000000000000000000000007000000000000000000000000000000000005000000000000000000000000000000000003000000000000000000000000000000000002000000000000000000000000000000000001000000000000000000000000000000000001

private def witnessTable : List (ℕ × ℕ) := [
  (2, 0x2),
  (3, 0x2000003),
  (5, 0x1e003002000004),
  (7, 0x49004006003002000005),
  (11, 0xca00a009005013004007003002000006),
  (13, 0xc00600d00801200502900400900300200001c),
  (17, 0xd00701300901c00601000c00a00500f00402b003002000036),
  (19, 0xb01802100701601501100602b02901b00500d00400a003002000014),
  (23, 0x801100e00a05c01203700702401603a00600b00d00c005014004030003002000020),
  (29, 0x1000b01302f06601b00803903600c01402a01600700d00a01d00602701501200501c00404b00300200001a),
  (31, 0x901c02408c05300b01e03000800f04f03601101503400701001206f00601602a00d00502100404e00300200002c),
  (37, 0x5501401704802401a00902500f00d02206d00e03200801804b00b01c01e05100701d01b04d00603a01005400503f004026003002000056),
  (41, 0x4701302a05000c06e05705902f01900907301c08501001702e05200802603f00d01601801200701d01500e00601104204c005074004035003002000023),
  (43, 0xa01205901102109e02e02900c05e0fd05c00904101a01802a01404801900805701c03201501301000701e00b02200602707d01700500e00400f00300200001b),
  (47, 0x2b04005f01000a00e01501a02105107a00f05401707701900903704201f06c04701802400803a01304904102501400703b0b403400606500b03300501d004059003002000038),
  (53, 0x5601a0150a300d09004c02601402300a02d04e01e01806501702e03704801108200900e02004702803d00c0f900802702101005900f05a00701201303300602404301c00503500405f003002000034),
  (59, 0xf01f00b02601004e04f05f02803308603c0b306b02d02500a01804d0690220140750460b002703e01200904402f0320ca01508e03900806007106500c00e01700705a02b03800605602c045005031004058003002000036),
  (61, 0x1503201c01a00b05100f01105301d01802201006b04104903c02400a03100d09705004406d01709413006207b00902602e03801603603b02c00801b03d01204b01400c00702700e0ed00601f02f05d00501900402b003002000073),
  (67, 0x5810e01602501b0bb08b03c07706d00b01506606408908c01201704906a09b0830ea01e00a02004407a08209704708a00d01c03903700901102904202107801403500801304802604f0c70330070e302b04100600c01d01f0050d000405500300200002f),
  (71, 0x7c05805909c01e03500e0280ab02103d01404702c00b03b06a02502e0b505704801709905f04202306b00a01910604e04d03a09b05200f07d06f0a900902601b02201c0550b105e00801d08403001008f0270070240110940060b708e01600500c00403900300200002b),
  (73, 0xbe0b602f02101c08f12703302303700e09501908e02c05400b03804401601307a05905804505602203203501400a04607b01d07606f05b02804908603008b00902500d01a03e0c70d60aa00804101202406401b05e00701709b0100060ac0a00c000503d00400c00300200002e),
  (79, 0x6d00c06503f01401017e09301701204905201a02205914201902b01102707d17500b04e01603e05303802812b01f0c102c0b90240ce00a03104a05812706105c0bd04603412902100903b03702909b06302604700803d03307200f03001300702e02f0ca00606804301b00504800408300300200007b),
  (83, 0x5001816606507200c18601308703309b0280b90470ae0d301c01005604c0b30710270a209a02500b03102a01200e18205101901106401401503e01e00a04007303608903901f05d04307e0e703000901a0f40f20220d00480af0080950a50fe00d02108600709904d02900600f03a06200501600407a00300200001d),
  (89, 0x2400f01e06611d0290340a901518001f00c0a40ba06f01b02002b07a01c07803006102f03109f0180b203202c04405f00b0880390100470ae06e10209c02800e01303e07200a02a04b0680820810d40270ca01a03808a00901202202601d0690630160080de02315621917d03a00706b05700d006025017035005048004014003002000019),
  (97, 0x490340120e504001702803102219c06306414604e0570a804c00f14e00c0c001e0ff0c105d04521806a04805205503e04309b03304a02903f0d704f00b02117608401f0ad08a08902703909d01405a04b00a03205603a00e01006f09603508d0160440090af08c0300500da0c90180080a305c02601902b01500709c0b202f0060ac09408b00501100400d00300200002c),
  (101, 0x2403c0a918005301103f0160810b404802206c04001301503e14601201b0740df0be00c05000f0390aa0980550c102803302007b0350441b30e30a101808e02607100b12304508702d05c07901e02a05706904904e01700a10310b0190930bd02302b00e10903602c00901013c09406205606e02500801401d02f0b206704d00708002e01a0060c40cf03700508500403200300200000d),
  (103, 0xaa00d06f0550670c704703b04f0910e40110340d302c02902e0c30600f50d503803202701300c01201605c00f14c01510d09d03901a0ca09f0a108b07e15b0770260c806800b0240730220280230bd02104d12e04205401f0de00a03d09402d06c09e04c05a05901d00e0640090d809313502a01004901b00802f05f01703c0ee1c30071070b304800601c0140360050200040df00300200004e),
  (107, 0x3e07f0ab0b502800d04c02f04008e06206806107d0140830480860431560e30210c901101a03901c05101700c04e07e06907003401d03200f04f04b05009401205401302c0890a506b03700b0dc0650d50ec0e20350330271440b106412601500a03001e01603d0820440b20580460190a40090fc00e05d05212302b0250080570c404506c01005e00701b2a804700602303f09c00504d004074003002000060),
  (109, 0x7d06b03101908b05d02200d03f06c19903501d13a0bc06d04402a08d05417905008405201f05f01402d09d01107e00c0420b502c02606303a05703204700f1750200791a005a1a502802301209700b02501304b0670600880180390cd02e01e0d105300a02b09f11701a0df09c0c503304304604a00901504016700e0bd0b205900801618811c07807003700703001001c0060cb0dd04800502100403d003002000140),
  (113, 0x3918c0270a413d1370180740b706401c00d02015301619e06608f02b03d05903c02d09d05d0b302105f0350950fd14b02305707500c0940c504005401b01103104908201e0a30b902a00f01402907307806306f00b12e0250eb0850790710830280b501201d03303a00a0e507004c01301906b0320300b404e17c0090d504103b06c0260680d200804708c0d912503802e00704208701700602407b10900505600409a00300200003f),
  (127, 0xbf08303c04507009501d01402205f04109a06e01601701f02101304e02604a0e70101812d900d1c319c12903b0a303d0200ff0460931ee01b02a0841671710fa03a0a409f03004019200c17a03607d0520a10870240ab29606f0ae1390670f304f0780530d309403e00b04205d01916301806600f1ad0250de03708f01100a03f02f0e11b61690df01c07411b07c05500906d1330380d905402301a00802e08a05707607901e00707705607f00603209000e005029004012003002000028),
  (131, 0x11608801b0220a914e01901205a0771bb02a1e50ed04008b09f04602c01d1260f90fd19d0840b904201401e00d01006e03601302009b0da06b0a203a0b307f06715c04d01604308203303102310e01a00c01711510a0350380cc0340470860ea06504414804b13405708006605e09800b06402d04536c11a01c0bd0bf03f06900f0cd02900a08510d05207c0480780110ac0530fe0e50090300d31450390d405c0e60080c20a606a0c919105800703d0d004c00607610414d00501500400e003002000049),
  (137, 0x25b00e09a01b0ba1ac0d901f0250721640a701e12b02621b0390860f502205c06c06b0fe07d0120690f305301504308402b08205000d06402c1250ca03205201003b0dc06511d0361b502302708802d03112d0c903a0130c200c0f707802809211e07f0d103c0180dd0680f01810b61a305107605d02909000b04b0340b50481d51590ae0ff0540e90b301d01600a24201900f0b10d607003504d07c08b0a600904404107703e04604a01100812e08901c02a04514f00706f09d0a00060ad0d00e800503f0040f9003002000042),
  (139, 0x4c0db10300e11406a05c0c408703f04405905f06104d0690cd07707e0d319301d04102c03406d1580ad0cc0c304b0120b204e01c02952500d08e0400e501514906508f18201001b0fb03e05e1ac02820c03504a03705404f21902200c02a0e905101303001406e12820e08c07303a0880a41cd0bf0570ba0bd02e00b15513b0310390be0490270550430180a501e13800a0671130e805d00f0ae02d20410009d01f0090161160600920c50c006b00806608301105617802b0070640360190060230200e700510500401700300200003c),
  (149, 0x1107406906307804f01c0af1101d90a001f0ad00e15d04c02303d02a04703407b1240390c909918606a0a70800401820721030563c70670680ef0660161931660c203704903b00d1140451f602403201d07d0d902201e07f0260280120580181e409d01016904a02c13400c0e413821304305517906e08a0f506002e12e05e0170770301151061371de00b05409203301a0ba0850761d60151b603502701300a02f08f11c11304d07e16b0cf0e00250140090c008d00f04819609a0ce00801903a1f005910b10c00704206d0d100607306b0440050eb00404600300200014d)
]

private def checkAll : Bool :=
  let T := unpackTree W D Q
  let Mmask := (1 <<< (W * (N + 1))) - 1
  (Q >>> (W * (N + 1)) == 0) &&
  (((foldPow W pentEven * Q) &&& Mmask) == ((foldPow W pentOdd * Q + 1) &&& Mmask)) &&
  T.allLt (1 <<< (W - 6)) &&
  (witnessTable.all fun p => checkRowAux N D T p.1 p.1 0 p.2)

set_option maxHeartbeats 4000000 in
private lemma checkAll_true : checkAll = true := by decide +kernel

private lemma all_primes_in_table :
    (List.range 151).all (fun M =>
      if 0 ≤ M && M.minFac == M && 2 ≤ M then
        witnessTable.any (fun p => p.1 == M)
      else true) = true := by
  decide +kernel

private lemma q_eq_partCount :
    ∀ n ≤ N, (Q / (2 ^ W) ^ n) % (2 ^ W) = partCount n := by
  have hchk := checkAll_true
  simp only [checkAll, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨hQ_hi, hkron⟩, hallLt⟩, _⟩ := hchk
  exact q_eq_partCount_gen N W D Q pentEven pentOdd
    (by decide) (by decide) pentEven_nodup pentOdd_nodup
    zero_mem_pentEven zero_not_mem_pentOdd pentEven_card_lt pentOdd_card_lt
    hQ_hi hkron hallLt partCount_rec

theorem OMA.solution : OMA.R_mo_327108_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro M hhi hp r hr
  have hM_in : ∃ x, (M, x) ∈ witnessTable := by
    have h1 := List.all_eq_true.mp all_primes_in_table M (List.mem_range.mpr (by omega))
    have hlo' : 0 ≤ M := (Nat.zero_le M)
    have hmf : M.minFac = M := hp.minFac_eq
    have h2 : 2 ≤ M := hp.two_le
    simp only [hlo', hmf, h2, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      List.any_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨M', x⟩, hmem, rfl⟩ := h1
    exact ⟨x, hmem⟩
  obtain ⟨x, hmem⟩ := hM_in
  have hchk := checkAll_true
  simp only [checkAll, Bool.and_eq_true] at hchk
  have hrow := List.all_eq_true.mp hchk.2 (M, x) hmem
  have hspec := checkRowAux_spec N D (unpackTree W D Q) M M 0 x hrow r hr
  dsimp only at hspec
  rw [zero_add] at hspec
  set n := (x / 4096 ^ r) % 4096
  have hltD : n < 2 ^ D := by
    have : N < 2 ^ D := by decide
    omega
  have hmod : (unpackTree W D Q).get D n % M = r := hspec.2
  rw [unpackTree_get W D Q n hltD, q_eq_partCount n hspec.1] at hmod
  exact ⟨n, hmod⟩
