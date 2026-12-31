import OMAReductions.R_finance_monotone_count_vector_blocks_R2_H2_R1
import Mathlib

/-!
# Unconditional closure of `m ≤ 4` and canonical mean/width split for `R2.H2.R1.H2`

Reduction of `finance-monotone-count-vector-blocks.R2.H2.R1.H2`.
Credit: @Magicalliuning

This reduction discharges all `m = 3` and `m = 4` instances unconditionally for arbitrary
`n ≥ 2`, `K ≥ 1`, `c ≥ K`, and nonincreasing count vectors `y_0 ≥ ⋯ ≥ y_K ≥ 0`, tightening
the row-count lower bound in `R2.H2.R1.H2` from `3 ≤ m` to `5 ≤ m`.

The `m ≤ 4` closure minimizes the sum of squared block sums `E(B) = ∑ (B i).sum ^ 2` over
all equal-size partitions of `countMultiset K y`, passing to the effective support
`K' = max(Y) ≤ K ≤ c`:
- `no_gap_step` eliminates every gap `≥ 2` in the sorted block sums, leaving only equal
  sums or the unit spread `(c - 1, c, ..., c, c + 1)`.
- For `m = 3`, two-step energy-preserving swaps force a unique triple `(u, u + 1, u + 2)`
  with `Y.count (u + 1) = Y.count (u + 2) = 1`, collapsing all remaining entries to `0`
  and yielding `c = u + 1 < u + 2 ≤ K`, contradicting `K ≤ c`.
- For `m = 4`, bridging middle blocks (`u + 1 ∈ M2` via `S_4`-symmetry, `u + 1 ∉ M2` via
  `S_3`-symmetry plus 2-for-2 swaps `{u, y + 1} ↔ {u + 2, y}`) and disjoint middle blocks
  (reducing to a unique 4-chain `(u, u + 1, u + 2, u + 3)`) exhaustively contradict `K' ≤ c`.

For the remaining `5 ≤ m` instances, monotonicity reflection proves `2 * c ≤ K * n`
(forcing `5 ≤ K` whenever `2 * n < c`) and splits the residual core into three canonical
regimes:
- `H1`: low/medium mean (`5 ≤ m`, `c ≤ 2 * n`),
- `H2`: wide high-mean core (`5 ≤ m`, `5 ≤ K`, `2 * K ≤ n`, `2 * n < c`, `2 * c ≤ K * n`),
- `H3`: narrow high-mean core (`5 ≤ m`, `5 ≤ K`, `n < 2 * K`, `2 * n < c`, `2 * c ≤ K * n`).
-/

open Finset
open OMA.S_finance_monotone_count_vector_blocks

namespace OMA.R_finance_monotone_count_vector_blocks_R2_H2_R1_H2_R1

/-- Low- and medium-mean core (`5 ≤ m`, `c ≤ 2 * n`). -/
def H1 : Prop :=
  ∀ n K m c : ℕ, 3 ≤ n → n + 5 ≤ 4 * K → 1 ≤ K → 5 ≤ m →
    m ≤ (K + 1) * (K * (K + 1) + 1) → K < c → c ≤ 2 * n →
    ∀ y : ℕ → ℕ, y 0 ≤ n * (K * (K + 1) + 1) →
      0 < y K → (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ range (K + 1), y v = n * m →
      ∑ v ∈ range (K + 1), v * y v = c * m →
      (∑ i ∈ range ((K + 1) / 2), y (2 * i + 1) / m) < K - 1 →
      (∀ v ≤ K, K + v ≤ c → m ≤ y v → v < K ∧ y v < y (v + 1) + m) →
      (¬ ∃ (r : ℕ) (x z : ℕ → ℕ), 0 < r ∧ r < m ∧
        (∀ v ≤ K, y v = x v + z v) ∧ (∀ v < K, x (v + 1) ≤ x v) ∧
        (∀ v < K, z (v + 1) ≤ z v) ∧
        ∑ v ∈ range (K + 1), x v = n * r ∧ ∑ v ∈ range (K + 1), v * x v = c * r) →
      ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
        ∑ i, blocks i = countMultiset K y

/-- Wide high-mean core (`5 ≤ m`, `5 ≤ K`, `2 * K ≤ n`, `2 * n < c`, `2 * c ≤ K * n`). -/
def H2 : Prop :=
  ∀ n K m c : ℕ, 3 ≤ n → 2 * K ≤ n → n + 5 ≤ 4 * K → 5 ≤ K → 5 ≤ m →
    m ≤ (K + 1) * (K * (K + 1) + 1) → K < c → 2 * n < c → 2 * c ≤ K * n →
    ∀ y : ℕ → ℕ, y 0 ≤ n * (K * (K + 1) + 1) →
      0 < y K → (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ range (K + 1), y v = n * m →
      ∑ v ∈ range (K + 1), v * y v = c * m →
      (∑ i ∈ range ((K + 1) / 2), y (2 * i + 1) / m) < K - 1 →
      (∀ v ≤ K, K + v ≤ c → m ≤ y v → v < K ∧ y v < y (v + 1) + m) →
      (¬ ∃ (r : ℕ) (x z : ℕ → ℕ), 0 < r ∧ r < m ∧
        (∀ v ≤ K, y v = x v + z v) ∧ (∀ v < K, x (v + 1) ≤ x v) ∧
        (∀ v < K, z (v + 1) ≤ z v) ∧
        ∑ v ∈ range (K + 1), x v = n * r ∧ ∑ v ∈ range (K + 1), v * x v = c * r) →
      ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
        ∑ i, blocks i = countMultiset K y

/-- Narrow high-mean core (`5 ≤ m`, `5 ≤ K`, `n < 2 * K`, `2 * n < c`, `2 * c ≤ K * n`). -/
def H3 : Prop :=
  ∀ n K m c : ℕ, 3 ≤ n → n < 2 * K → 5 ≤ K → 5 ≤ m →
    m ≤ (K + 1) * (K * (K + 1) + 1) → K < c → 2 * n < c → 2 * c ≤ K * n →
    ∀ y : ℕ → ℕ, y 0 ≤ n * (K * (K + 1) + 1) →
      0 < y K → (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ range (K + 1), y v = n * m →
      ∑ v ∈ range (K + 1), v * y v = c * m →
      (∑ i ∈ range ((K + 1) / 2), y (2 * i + 1) / m) < K - 1 →
      (∀ v ≤ K, K + v ≤ c → m ≤ y v → v < K ∧ y v < y (v + 1) + m) →
      (¬ ∃ (r : ℕ) (x z : ℕ → ℕ), 0 < r ∧ r < m ∧
        (∀ v ≤ K, y v = x v + z v) ∧ (∀ v < K, x (v + 1) ≤ x v) ∧
        (∀ v < K, z (v + 1) ≤ z v) ∧
        ∑ v ∈ range (K + 1), x v = n * r ∧ ∑ v ∈ range (K + 1), v * x v = c * r) →
      ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
        ∑ i, blocks i = countMultiset K y

section Impl

private abbrev Bag := Multiset ℕ





private lemma count_countMultiset {K v : ℕ} {y : ℕ → ℕ} :
    (countMultiset K y).count v = if v ≤ K then y v else 0 := by
  unfold countMultiset
  induction K with
  | zero =>
    simp [Multiset.count_replicate]
    by_cases h : v = 0 <;> simp [h, eq_comm]
  | succ K ih =>
    rw [sum_range_succ, Multiset.count_add, ih, Multiset.count_replicate]
    by_cases h1 : v ≤ K
    · have h2 : v ≤ K + 1 := by omega
      have h3 : K + 1 ≠ v := by omega
      simp [h1, h2, h3]
    · by_cases h2 : v = K + 1
      · subst h2; simp
      · have h3 : ¬ v ≤ K + 1 := by omega
        have h4 : K + 1 ≠ v := by omega
        simp [h1, h3, h4]

private lemma mem_countMultiset_le {K v : ℕ} {y : ℕ → ℕ} (hv : v ∈ countMultiset K y) : v ≤ K := by
  have hc := Multiset.count_pos.mpr hv
  rw [count_countMultiset] at hc
  split at hc <;> omega

private lemma count_mono_of_le {Y : Bag} {K : ℕ}
    (hmono : ∀ v < K, Y.count (v + 1) ≤ Y.count v)
    (hbound : ∀ x ∈ Y, x ≤ K) :
    ∀ u v, u ≤ v → v ∈ Y → u ∈ Y := by
  intro u v huv hv
  induction v, huv using Nat.le_induction with
  | base => exact hv
  | succ v _ ih =>
    have hle : v + 1 ≤ K := hbound (v + 1) hv
    have hc : 0 < Y.count (v + 1) := Multiset.count_pos.mpr hv
    have hprev : 0 < Y.count v := lt_of_lt_of_le hc (hmono v (by omega))
    exact ih (Multiset.count_pos.mp hprev)

private lemma sum_le_mul_card {B : Bag} {M : ℕ} (h : ∀ x ∈ B, x ≤ M) : B.sum ≤ M * B.card := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]
    have hx := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    omega

private lemma mul_card_le_sum {B : Bag} {M : ℕ} (h : ∀ x ∈ B, M ≤ x) : M * B.card ≤ B.sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]
    have hx := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    omega

private lemma sum_lt_mul_card {B : Bag} {M : ℕ} (h : ∀ x ∈ B, x ≤ M)
    (hlt : ∃ x ∈ B, x < M) : B.sum < M * B.card := by
  obtain ⟨x, hx, hxm⟩ := hlt
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hx
  have hr := sum_le_mul_card (fun y hy => h y (Multiset.mem_cons_of_mem hy))
  simp only [Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]
  omega

private lemma card_countMultiset (K : ℕ) (y : ℕ → ℕ) :
    (countMultiset K y).card = ∑ v ∈ range (K + 1), y v := by
  unfold countMultiset
  induction K with
  | zero => simp
  | succ K ih =>
    conv_lhs => rw [sum_range_succ]
    conv_rhs => rw [sum_range_succ]
    rw [Multiset.card_add, ih, Multiset.card_replicate]

private lemma sum_countMultiset (K : ℕ) (y : ℕ → ℕ) :
    (countMultiset K y).sum = ∑ v ∈ range (K + 1), v * y v := by
  unfold countMultiset
  induction K with
  | zero => simp
  | succ K ih =>
    conv_lhs => rw [sum_range_succ]
    conv_rhs => rw [sum_range_succ]
    rw [Multiset.sum_add, ih, Multiset.sum_replicate, smul_eq_mul, mul_comm]

private lemma deal {m n : ℕ} (s : Bag) (hc : s.card = n * m) :
    ∃ B : Fin m → Bag, (∀ i, (B i).card = n) ∧ ∑ i, B i = s := by
  induction m generalizing s with
  | zero =>
    simp only [Nat.mul_zero, Multiset.card_eq_zero] at hc
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [hc]⟩
  | succ m ih =>
    rw [Nat.mul_succ] at hc
    let a : Bag := s.toList.take n
    let b : Bag := s.toList.drop n
    have hab : a + b = s := by
      simp [a, b]
    have ha : a.card = n := by simp [a, hc]
    have hb : b.card = n * m := by
      rw [← hab, Multiset.card_add, ha] at hc; omega
    obtain ⟨B, hB, eB⟩ := ih b hb
    refine ⟨Fin.cons a B, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa
      | succ i => simpa using hB i
    · rw [Fin.sum_univ_succ]; simpa [eB] using hab

private lemma swap_pair {X Z : Bag} {v : ℕ} (hv : v ∈ X) (hw : v + 1 ∈ Z) :
    ∃ X' Z' : Bag,
      X' = (v + 1) ::ₘ X.erase v ∧
      Z' = v ::ₘ Z.erase (v + 1) ∧
      X'.card = X.card ∧ Z'.card = Z.card ∧
      X'.sum = X.sum + 1 ∧ Z'.sum + 1 = Z.sum ∧
      X' + Z' = X + Z := by
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hv
  obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem hw
  refine ⟨(v + 1) ::ₘ R, v ::ₘ T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR, Multiset.erase_cons_head]
  · rw [hT, Multiset.erase_cons_head]
  · rw [hR]; simp
  · rw [hT]; simp
  · rw [hR]; simp; omega
  · rw [hT]; simp; omega
  · rw [hR, hT, Multiset.cons_add, Multiset.add_cons, Multiset.cons_add, Multiset.add_cons]
    exact (Multiset.cons_swap v (v + 1) (R + T)).symm

/-- Core 5-line downward-induction lemma: if `H` beats `L` and no `v+1 ∈ H, v ∈ L`
crosses between the two families, then no element of `L` lies strictly below an element of `H`. -/
private lemma no_gap_step {Y H L : Bag} {K : ℕ}
    (hmono : ∀ v < K, Y.count (v + 1) ≤ Y.count v)
    (hbound : ∀ x ∈ Y, x ≤ K)
    (hcover : ∀ x, x ∈ Y → x ∈ H ∨ x ∈ L)
    (hsubH : ∀ x, x ∈ H → x ∈ Y)
    (hno : ∀ v, v + 1 ∈ H → v ∉ L)
    {v : ℕ} (hv : v ∈ H) :
    ∀ u, u < v → u ∉ L := by
  intro u huv
  have hv_pos : ∀ w, w ≤ v → w ∈ H := by
    intro w hwv
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hwv
    induction d generalizing w with
    | zero =>
      have : w = v := by omega
      subst this; exact hv
    | succ d ih =>
      have hsucc : w + 1 ∈ H := ih (w + 1) (by omega) (by omega)
      have hY : w ∈ Y := count_mono_of_le hmono hbound w (w + 1) (by omega) (hsubH _ hsucc)
      rcases hcover w hY with hH | hL
      · exact hH
      · exact (hno w hsucc hL).elim
  intro huL
  exact hno u (hv_pos (u + 1) (by omega)) huL

private lemma min_energy_two {n K c : ℕ} (Y : Bag)
    (hcard : Y.card = n * 2) (hsum : Y.sum = c * 2)
    (hbound : ∀ x ∈ Y, x ≤ K)
    (hmono : ∀ v < K, Y.count (v + 1) ≤ Y.count v) :
    ∃ A B : Bag, A.card = n ∧ B.card = n ∧ A.sum = c ∧ B.sum = c ∧ A + B = Y := by
  classical
  let P (e : ℕ) := ∃ A B : Bag, A.card = n ∧ B.card = n ∧ A + B = Y ∧ A.sum ^ 2 + B.sum ^ 2 = e
  have ex : ∃ e, P e := by
    obtain ⟨F, hF, eF⟩ := deal Y hcard
    refine ⟨_, F 0, F 1, hF 0, hF 1, ?_, rfl⟩
    simpa [Fin.sum_univ_two] using eF
  obtain ⟨A, B, hAc, hBc, hAB, hE⟩ := Nat.find_spec ex
  have best : ∀ A' B' : Bag, A'.card = n → B'.card = n → A' + B' = Y →
      A.sum ^ 2 + B.sum ^ 2 ≤ A'.sum ^ 2 + B'.sum ^ 2 := by
    intro A' B' h1 h2 h3
    rw [hE]
    exact Nat.find_min' ex ⟨A', B', h1, h2, h3, rfl⟩
  have hABsum : A.sum + B.sum = 2 * c := by
    have := congrArg Multiset.sum hAB
    rw [Multiset.sum_add, hsum] at this; omega
  have no_dec : ∀ X Z : Bag, X.card = n → Z.card = n → X + Z = Y →
      X.sum ^ 2 + Z.sum ^ 2 = A.sum ^ 2 + B.sum ^ 2 →
      X.sum + 2 ≤ Z.sum → ∀ v, v ∈ X → v + 1 ∉ Z := by
    intro X Z hXc hZc hXZ hXE hgap v hv hw
    obtain ⟨X', Z', _, _, h1, h2, hs1, hs2, htot⟩ := swap_pair hv hw
    have hb := best X' Z' (h1.trans hXc) (h2.trans hZc) (htot.trans hXZ)
    rw [← hXE] at hb
    have hZ' : Z.sum = Z'.sum + 1 := by omega
    rw [hs1, hZ'] at hb
    nlinarith
  have solve_eq : ∀ X Z : Bag, X.card = n → Z.card = n → X + Z = Y →
      X.sum ^ 2 + Z.sum ^ 2 = A.sum ^ 2 + B.sum ^ 2 → X.sum ≤ Z.sum → X.sum = c := by
    intro X Z hXc hZc hXZ hXE hle
    have hsumXZ : X.sum + Z.sum = 2 * c := by
      have := congrArg Multiset.sum hXZ
      rw [Multiset.sum_add, hsum] at this; omega
    by_contra hne
    have hgap : X.sum + 2 ≤ Z.sum := by omega
    have hno := no_dec X Z hXc hZc hXZ hXE hgap
    by_cases hz : Z.card = 0
    · have : Z = 0 := Multiset.card_eq_zero.mp hz
      subst this; simp at hgap
    obtain ⟨v, hv⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Z.card)
    have hge : ∀ w ∈ X, v ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by rw [← hXZ, Multiset.mem_add] at hx; exact hx.symm)
        (fun x hx => by rw [← hXZ, Multiset.mem_add]; exact Or.inr hx)
        (fun t ht hx => hno t hx ht) hv w hwv hw
    have hlo := mul_card_le_sum hge
    -- Actually take v = max Z!
    have hneZ : Z.toFinset.Nonempty := by
      exact ⟨v, Multiset.mem_toFinset.mpr hv⟩
    let vm := Z.toFinset.max' hneZ
    have hvm : vm ∈ Z := Multiset.mem_toFinset.mp (Finset.max'_mem _ hneZ)
    have hZle : ∀ x ∈ Z, x ≤ vm := fun x hx => Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx)
    have hXge : ∀ w ∈ X, vm ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by rw [← hXZ, Multiset.mem_add] at hx; exact hx.symm)
        (fun x hx => by rw [← hXZ, Multiset.mem_add]; exact Or.inr hx)
        (fun t ht hx => hno t hx ht) hvm w hwv hw
    have h1 := sum_le_mul_card hZle
    have h2 := mul_card_le_sum hXge
    rw [hZc] at h1; rw [hXc] at h2
    omega
  rcases le_total A.sum B.sum with h | h
  · have hA := solve_eq A B hAc hBc hAB rfl h
    exact ⟨A, B, hAc, hBc, hA, by omega, hAB⟩
  · have hB := solve_eq B A hBc hAc (add_comm B A ▸ hAB) (by omega) h
    exact ⟨B, A, hBc, hAc, hB, by omega, add_comm B A ▸ hAB⟩

private lemma max_mem_of_card_pos {B : Bag} (h : 0 < B.card) :
    ∃ M ∈ B, ∀ x ∈ B, x ≤ M := by
  classical
  obtain ⟨v, hv⟩ := Multiset.card_pos_iff_exists_mem.mp h
  have hne : B.toFinset.Nonempty := ⟨v, Multiset.mem_toFinset.mpr hv⟩
  refine ⟨B.toFinset.max' hne, Multiset.mem_toFinset.mp (Finset.max'_mem _ hne), ?_⟩
  intro x hx
  exact Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx)

private lemma sq_triple_lt {c : ℕ} (hc : 1 ≤ c) :
    c ^ 2 + c ^ 2 + c ^ 2 < (c - 1) ^ 2 + c ^ 2 + (c + 1) ^ 2 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0) with ⟨c', rfl⟩
  have hsub : c' + 1 - 1 = c' := by omega
  rw [hsub]
  nlinarith

/-- `m = 3` core contradiction: no minimal-energy triple `(S, M, A)` can have sums `(c-1, c, c+1)`. -/
private lemma no_triple_spread {n K c : ℕ} (hn : 2 ≤ n) (hcK : K ≤ c) (Y : Bag)
    (hbound : ∀ x ∈ Y, x ≤ K)
    (hmono : ∀ v < K, Y.count (v + 1) ≤ Y.count v)
    (best : ∀ X Y' Z : Bag, X.card = n → Y'.card = n → Z.card = n → X + Y' + Z = Y →
      (c - 1) ^ 2 + c ^ 2 + (c + 1) ^ 2 ≤ X.sum ^ 2 + Y'.sum ^ 2 + Z.sum ^ 2)
    (S M A : Bag) (hSc : S.card = n) (hMc : M.card = n) (hAc : A.card = n)
    (hSs : S.sum + 1 = c) (hMs : M.sum = c) (hAs : A.sum = c + 1)
    (hTot : S + M + A = Y) : False := by
  have hcp : 1 ≤ c := by omega
  have hno_step : ∀ X Y' Z : Bag, X.card = n → Y'.card = n → Z.card = n →
      X + Y' + Z = Y → X.sum + 1 = c → Y'.sum = c → Z.sum = c + 1 →
      ∀ v, v + 1 ∈ Z → v ∉ X := by
    intro X Y' Z hXc hYc hZc hXYZ hXs hYs hZs v hv hw
    obtain ⟨X', Z', _, _, h1, h2, hs1, hs2, htot⟩ := swap_pair hw hv
    have hb := best X' Y' Z' (h1.trans hXc) hYc (h2.trans hZc) (by
      calc X' + Y' + Z' = (X' + Z') + Y' := by ac_rfl
        _ = (X + Z) + Y' := by rw [htot]
        _ = X + Y' + Z := by ac_rfl
        _ = Y := hXYZ)
    have hX's : X'.sum = c := by omega
    have hZ's : Z'.sum = c := by omega
    rw [hX's, hYs, hZ's] at hb
    exact absurd hb (not_le_of_gt (sq_triple_lt hcp))
  -- Step 1: A → S forbidden.
  have hAS : ∀ v, v + 1 ∈ A → v ∉ S := hno_step S M A hSc hMc hAc hTot hSs hMs hAs
  -- Step 2: M → S exists (else downward induction from max(M ∪ A) puts S above M ∪ A).
  have hMS_ex : ∃ u, u ∈ S ∧ u + 1 ∈ M := by
    by_contra! hall
    have hno : ∀ v, v + 1 ∈ M + A → v ∉ S := by
      intro v hv
      rw [Multiset.mem_add] at hv
      rcases hv with hM | hA
      · exact fun hS => hall v hS hM
      · exact hAS v hA
    obtain ⟨vm, hvm, hmax⟩ := max_mem_of_card_pos (B := M + A) (by simp [hMc, hAc]; omega)
    have hSge : ∀ w ∈ S, vm ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by
          rw [← hTot, add_assoc, Multiset.mem_add] at hx
          exact hx.symm)
        (fun x hx => by rw [← hTot, add_assoc, Multiset.mem_add]; exact Or.inr hx)
        hno hvm w hwv hw
    have h1 := mul_card_le_sum hSge
    rw [hSc] at h1
    rw [Multiset.mem_add] at hvm
    rcases hvm with hM | hA
    · have h2 := sum_le_mul_card (B := M) (fun x hx => hmax x (Multiset.mem_add.mpr (Or.inl hx)))
      rw [hMc] at h2; omega
    · have h2 := sum_le_mul_card (B := A) (fun x hx => hmax x (Multiset.mem_add.mpr (Or.inr hx)))
      rw [hAc] at h2; omega
  -- Step 3: A → M exists (else downward induction from max A puts S ∪ M above A).
  have hAM_ex : ∃ v, v ∈ M ∧ v + 1 ∈ A := by
    by_contra! hall
    have hno : ∀ v, v + 1 ∈ A → v ∉ S + M := by
      intro v hv hSM
      rw [Multiset.mem_add] at hSM
      rcases hSM with hS | hM
      · exact hAS v hv hS
      · exact hall v hM hv
    obtain ⟨vm, hvm, hmax⟩ := max_mem_of_card_pos (B := A) (by omega)
    have hMge : ∀ w ∈ M, vm ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by
          rw [← hTot, add_comm (S + M) A, Multiset.mem_add] at hx
          exact hx)
        (fun x hx => by rw [← hTot, Multiset.mem_add]; exact Or.inr hx)
        hno hvm w hwv (Multiset.mem_add.mpr (Or.inr hw))
    have h1 := sum_le_mul_card hmax
    have h2 := mul_card_le_sum hMge
    rw [hAc] at h1; rw [hMc] at h2; omega
  obtain ⟨u, huS, hu1M⟩ := hMS_ex
  obtain ⟨v, hvM, hv1A⟩ := hAM_ex
  -- Step 4: Swap M → S at (u, u+1): forbids A → M'.
  obtain ⟨S1, M1, eS1, eM1, hS1c, hM1c, hS1s, hM1s, hSM1⟩ := swap_pair huS hu1M
  have hAM1 : ∀ w, w + 1 ∈ A → w ∉ M1 :=
    hno_step M1 S1 A (hM1c.trans hMc) (hS1c.trans hSc) hAc
      (by calc M1 + S1 + A = (S1 + M1) + A := by ac_rfl
            _ = (S + M) + A := by rw [hSM1]
            _ = Y := hTot)
      (by omega) (by omega) hAs
  -- Therefore v = u + 1, so u + 2 ∈ A.
  have hvu1 : v = u + 1 := by
    by_contra hne
    have hvM1 : v ∈ M1 := by
      rw [eM1, Multiset.mem_cons]
      right
      exact (Multiset.mem_erase_of_ne hne).mpr hvM
    exact hAM1 v hv1A hvM1
  subst hvu1
  have hu2A : u + 2 ∈ A := hv1A
  have hAM_forb : ∀ w, w + 1 ∈ A → w ∈ M → w = u + 1 := by
    intro w hwA hwM
    by_contra hne
    have hwM1 : w ∈ M1 := by
      rw [eM1, Multiset.mem_cons]; right
      exact (Multiset.mem_erase_of_ne hne).mpr hwM
    exact hAM1 w hwA hwM1
  have hu1_notA : u + 1 ∉ A := fun h => hAM1 u h (by rw [eM1]; simp)
  have hu1_notS : u + 1 ∉ S := hAS (u + 1) hu2A
  have hu1_M_one : M.count (u + 1) = 1 := by
    have hpos : 1 ≤ M.count (u + 1) := Multiset.count_pos.mpr hu1M
    by_contra hne
    have hge2 : 2 ≤ M.count (u + 1) := by omega
    have hmem : u + 1 ∈ M1 := by
      rw [eM1, Multiset.mem_cons]; right
      apply Multiset.count_pos.mp
      rw [Multiset.count_erase_self]; omega
    exact hAM1 (u + 1) hu2A hmem
  have hy_u1 : Y.count (u + 1) = 1 := by
    rw [← hTot, Multiset.count_add, Multiset.count_add,
      Multiset.count_eq_zero.mpr hu1_notS, hu1_M_one, Multiset.count_eq_zero.mpr hu1_notA]
  have hy_ge_one : ∀ w, u + 1 ≤ w → Y.count w ≤ 1 := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base => omega
    | succ w _ ih =>
      by_cases hwK : w < K
      · exact (hmono w hwK).trans ih
      · have hnot : w + 1 ∉ Y := fun hm => by have := hbound _ hm; omega
        rw [Multiset.count_eq_zero.mpr hnot]; omega
  -- Step 5: Swap A → S1 at (u+1, u+2): gives S2 (c+1), M1 (c-1), A1 (c); forbids S2 → M1.
  have hu1S1 : u + 1 ∈ S1 := by rw [eS1]; simp
  obtain ⟨S2, A1, eS2, _, hS2c, hA1c, hS2s, hA1s, hSA2⟩ := swap_pair hu1S1 hu2A
  have hS2M1 : ∀ w, w + 1 ∈ S2 → w ∉ M1 :=
    hno_step M1 A1 S2 (hM1c.trans hMc) (hA1c.trans hAc) (hS2c.trans (hS1c.trans hSc))
      (by calc M1 + A1 + S2 = (S2 + A1) + M1 := by ac_rfl
            _ = (S1 + A) + M1 := by rw [hSA2]
            _ = (S1 + M1) + A := by ac_rfl
            _ = (S + M) + A := by rw [hSM1]
            _ = Y := hTot)
      (by omega) (by omega) (by omega)
  -- Hence w ∈ M ∧ w + 1 ∈ S → w + 1 = u.
  have hSM_forb : ∀ w, w + 1 ∈ S → w ∈ M → w + 1 = u := by
    intro w hwS hwM
    by_contra hne
    have hwS2 : w + 1 ∈ S2 := by
      rw [eS2, Multiset.mem_cons]; right
      have hne1 : w + 1 ≠ u + 1 := fun h => hu1_notS (h ▸ hwS)
      exact (Multiset.mem_erase_of_ne hne1).mpr (by
        rw [eS1, Multiset.mem_cons]; right
        exact (Multiset.mem_erase_of_ne hne).mpr hwS)
    have hnw : w ≠ u + 1 := fun h => by
      have h2S : u + 2 ∈ S := by rwa [show u + 2 = w + 1 by omega]
      have hc := hy_ge_one (u + 2) (by omega)
      rw [← hTot, Multiset.count_add, Multiset.count_add] at hc
      have h1 := Multiset.count_pos.mpr h2S
      have h2 := Multiset.count_pos.mpr hu2A
      omega
    have hwM1 : w ∈ M1 := by
      rw [eM1, Multiset.mem_cons]; right
      exact (Multiset.mem_erase_of_ne hnw).mpr hwM
    exact hS2M1 w hwS2 hwM1
  -- Step 6: Swap A → M at (u+1, u+2): gives M2 (c+1), A2 (c), S (c-1); forbids M2 → S.
  obtain ⟨M2, A2, eM2, eA2, hM2c, hA2c, hM2s, hA2s, hMA2⟩ := swap_pair hu1M hu2A
  have hM2S : ∀ w, w + 1 ∈ M2 → w ∉ S :=
    hno_step S A2 M2 hSc (hA2c.trans hAc) (hM2c.trans hMc)
      (by calc S + A2 + M2 = S + (M2 + A2) := by ac_rfl
            _ = S + (M + A) := by rw [hMA2]
            _ = S + M + A := by ac_rfl
            _ = Y := hTot)
      hSs (by omega) (by omega)
  have hMS_forb : ∀ w, w + 1 ∈ M → w ∈ S → w = u := by
    intro w hwM hwS
    by_contra hne
    have hnw : w + 1 ≠ u + 1 := by omega
    have hwM2 : w + 1 ∈ M2 := by
      rw [eM2, Multiset.mem_cons]; right
      exact (Multiset.mem_erase_of_ne hnw).mpr hwM
    exact hM2S w hwM2 hwS
  -- Step 7: Swap A2 → S at (u, u+1): gives M2 (c+1), A3 (c-1), S3 (c); forbids M2 → A3.
  have hu1A2 : u + 1 ∈ A2 := by rw [eA2]; simp
  obtain ⟨S3, A3, _, eA3, hS3c, hA3c, hS3s, hA3s, hSA3⟩ := swap_pair huS hu1A2
  have hM2A3 : ∀ w, w + 1 ∈ M2 → w ∉ A3 :=
    hno_step A3 S3 M2 (hA3c.trans (hA2c.trans hAc)) (hS3c.trans hSc) (hM2c.trans hMc)
      (by calc A3 + S3 + M2 = (S3 + A3) + M2 := by ac_rfl
            _ = (S + A2) + M2 := by rw [hSA3]
            _ = S + (M2 + A2) := by ac_rfl
            _ = S + (M + A) := by rw [hMA2]
            _ = S + M + A := by ac_rfl
            _ = Y := hTot)
      (by omega) (by omega) (by omega)
  have hMA_forb : ∀ w, w + 1 ∈ M → w ∈ A → w = u ∨ w = u + 2 := by
    intro w hwM hwA
    by_contra hne
    push Not at hne
    have hw1 : w ≠ u + 1 := fun h => hu1_notA (h ▸ hwA)
    have hwM2 : w + 1 ∈ M2 := by
      rw [eM2, Multiset.mem_cons]; right
      exact (Multiset.mem_erase_of_ne (by omega)).mpr hwM
    have hwA3 : w ∈ A3 := by
      rw [eA3, Multiset.mem_cons]; right
      exact (Multiset.mem_erase_of_ne hw1).mpr (by
        rw [eA2, Multiset.mem_cons]; right
        exact (Multiset.mem_erase_of_ne hne.2).mpr hwA)
    exact hM2A3 w hwM2 hwA3
  -- Step 8: Decompose S = u ::ₘ S0, M = (u+1) ::ₘ M0, A = (u+2) ::ₘ A0.
  clear! S1 M1 S2 A1 M2 A2 S3 A3
  obtain ⟨S0, hS0_def⟩ : ∃ S0, S0 = S.erase u := ⟨_, rfl⟩
  obtain ⟨M0, hM0_def⟩ : ∃ M0, M0 = M.erase (u + 1) := ⟨_, rfl⟩
  obtain ⟨A0, hA0_def⟩ : ∃ A0, A0 = A.erase (u + 2) := ⟨_, rfl⟩
  have eS : S = u ::ₘ S0 := by rw [hS0_def]; exact (Multiset.cons_erase huS).symm
  have eM : M = (u + 1) ::ₘ M0 := by rw [hM0_def]; exact (Multiset.cons_erase hu1M).symm
  have eA : A = (u + 2) ::ₘ A0 := by rw [hA0_def]; exact (Multiset.cons_erase hu2A).symm
  have hS0c : S0.card = n - 1 := by have := congrArg Multiset.card eS; rw [Multiset.card_cons] at this; omega
  have hM0c : M0.card = n - 1 := by have := congrArg Multiset.card eM; rw [Multiset.card_cons] at this; omega
  have hA0c : A0.card = n - 1 := by have := congrArg Multiset.card eA; rw [Multiset.card_cons] at this; omega
  have hS0s : S0.sum = c - 1 - u := by have := congrArg Multiset.sum eS; rw [Multiset.sum_cons] at this; omega
  have hM0s : M0.sum = c - 1 - u := by have := congrArg Multiset.sum eM; rw [Multiset.sum_cons] at this; omega
  have hA0s : A0.sum = c - 1 - u := by have := congrArg Multiset.sum eA; rw [Multiset.sum_cons] at this; omega
  have hmemS0 : ∀ x ∈ S0, x ∈ S := fun x hx => Multiset.mem_of_mem_erase (hS0_def ▸ hx)
  have hmemM0 : ∀ x ∈ M0, x ∈ M := fun x hx => Multiset.mem_of_mem_erase (hM0_def ▸ hx)
  have hmemA0 : ∀ x ∈ A0, x ∈ A := fun x hx => Multiset.mem_of_mem_erase (hA0_def ▸ hx)
  have hno_mid : ∀ x, x ∈ S0 + M0 + A0 → x ≠ u + 1 ∧ x ≠ u + 2 := by
    intro x hx
    constructor
    · rintro rfl
      simp only [Multiset.mem_add] at hx
      rcases hx with (h | h) | h
      · exact hu1_notS (hmemS0 _ h)
      · have hc := Multiset.count_pos.mpr h
        rw [hM0_def, Multiset.count_erase_self, hu1_M_one] at hc; omega
      · exact hu1_notA (hmemA0 _ h)
    · rintro rfl
      have hc := hy_ge_one (u + 2) (by omega)
      rw [← hTot, eS, eM, eA] at hc
      simp only [Multiset.count_add, Multiset.count_cons, ite_true] at hc
      simp only [Multiset.mem_add] at hx
      rcases hx with (h | h) | h
      · have := Multiset.count_pos.mpr h; omega
      · have := Multiset.count_pos.mpr h; omega
      · have := Multiset.count_pos.mpr h; omega
  have hdisj_hi : ∀ x, u + 3 ≤ x → (x ∈ S0 → x ∉ M0 ∧ x ∉ A0) ∧ (x ∈ M0 → x ∉ A0) := by
    intro x hx
    have hc := hy_ge_one x (by omega)
    rw [← hTot, eS, eM, eA] at hc
    simp only [Multiset.count_add, Multiset.count_cons] at hc
    refine ⟨fun hS => ⟨fun hM => ?_, fun hA => ?_⟩, fun hM hA => ?_⟩
    · have := Multiset.count_pos.mpr hS; have := Multiset.count_pos.mpr hM; omega
    · have := Multiset.count_pos.mpr hS; have := Multiset.count_pos.mpr hA; omega
    · have := Multiset.count_pos.mpr hM; have := Multiset.count_pos.mpr hA; omega
  -- Helper: any x ∈ Y lies in S ∪ M ∪ A.
  have hY_cov : ∀ x, x ∈ Y → x ≤ u ∨ u + 3 ≤ x → x ∈ S ∨ x ∈ M ∨ x ∈ A := by
    intro x hx _
    rw [← hTot] at hx
    simp only [Multiset.mem_add] at hx
    rcases hx with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  -- Downward closure for A0 on [0, u]: v+1 ∈ A0, v+1 ≤ u ⇒ v ∈ A0, v ∉ S, v ∉ M.
  have hA0_down : ∀ v, v + 1 ≤ u → v + 1 ∈ A0 → v ∈ A0 ∧ v ∉ S ∧ v ∉ M := by
    intro v hvu hv
    have hvA : v + 1 ∈ A := hmemA0 _ hv
    have hnotS : v ∉ S := hAS v hvA
    have hnotM : v ∉ M := fun hM => by
      have := hAM_forb v hvA hM; omega
    have hvY : v ∈ Y := count_mono_of_le hmono hbound v (v + 1) (by omega)
      (by rw [← hTot]; simp [hvA])
    rcases hY_cov v hvY (Or.inl (by omega)) with h | h | h
    · exact (hnotS h).elim
    · exact (hnotM h).elim
    · exact ⟨by rw [hA0_def]; exact (Multiset.mem_erase_of_ne (by omega)).mpr h, hnotS, hnotM⟩
  -- Downward closure for M0 on [0, u]: v+1 ∈ M0, v+1 ≤ u ⇒ v ∈ M0, v ∉ S, v ∉ A.
  have hM0_down : ∀ v, v + 1 ≤ u → v + 1 ∈ M0 → v ∈ M0 ∧ v ∉ S ∧ v ∉ A := by
    intro v hvu hv
    have hvM : v + 1 ∈ M := hmemM0 _ hv
    have hnotS : v ∉ S := fun hS => by
      have := hMS_forb v hvM hS; omega
    have hnotA : v ∉ A := fun hA => by
      have := hMA_forb v hvM hA; omega
    have hvY : v ∈ Y := count_mono_of_le hmono hbound v (v + 1) (by omega)
      (by rw [← hTot]; simp [hvM])
    rcases hY_cov v hvY (Or.inl (by omega)) with h | h | h
    · exact (hnotS h).elim
    · exact ⟨by rw [hM0_def]; exact (Multiset.mem_erase_of_ne (by omega)).mpr h, hnotS, hnotA⟩
    · exact (hnotA h).elim
  -- Helper: exact membership of [0, u] in A0 ∪ M0 ∪ S0.
  have hzero_of_A0_lo : ∀ v ≤ u, v ∈ A0 → (∀ w < v, w ∈ A0 ∧ w ∉ S ∧ w ∉ M) := by
    intro v hvu hv w hwv
    have hwv' : w + 1 ≤ v := by omega
    clear hwv
    induction v, hwv' using Nat.le_induction with
    | base => exact hA0_down w (by omega) hv
    | succ v _ ih =>
      have ⟨hvA, _, _⟩ := hA0_down v (by omega) hv
      exact ih (by omega) hvA
  have hzero_of_M0_lo : ∀ v ≤ u, v ∈ M0 → (∀ w < v, w ∈ M0 ∧ w ∉ S ∧ w ∉ A) := by
    intro v hvu hv w hwv
    have hwv' : w + 1 ≤ v := by omega
    clear hwv
    induction v, hwv' using Nat.le_induction with
    | base => exact hM0_down w (by omega) hv
    | succ v _ ih =>
      have ⟨hvM, _, _⟩ := hM0_down v (by omega) hv
      exact ih (by omega) hvM
  -- Downward closure on [u+3, K]: v+1 ∈ M0, u+3 ≤ v ⇒ v ∈ M0 (and v ∉ S0, A0).
  have hM0_hi_down : ∀ v, u + 3 ≤ v → v + 1 ∈ M0 → v ∈ M0 := by
    intro v hv hm
    have hvM : v + 1 ∈ M := hmemM0 _ hm
    have hnotS : v ∉ S := fun hS => by have := hMS_forb v hvM hS; omega
    have hnotA : v ∉ A := fun hA => by have := hMA_forb v hvM hA; omega
    have hvY : v ∈ Y := count_mono_of_le hmono hbound v (v + 1) (by omega)
      (by rw [← hTot]; simp [hvM])
    rcases hY_cov v hvY (Or.inr hv) with h | h | h
    · exact (hnotS h).elim
    · rw [hM0_def]; exact (Multiset.mem_erase_of_ne (by omega)).mpr h
    · exact (hnotA h).elim
  -- No element of M0 in [u+3, K] when u+3 ∈ A0.
  have hno_M0_hi_of_u3A : u + 3 ∈ A0 → ∀ x ∈ M0, x ≤ u := by
    intro hu3A x hx
    by_contra! hxu
    have hx3 : u + 3 ≤ x := by
      have hm := hno_mid x (by simp [hx]); omega
    clear hxu
    induction x, hx3 using Nat.le_induction with
    | base => exact (hdisj_hi (u + 3) le_rfl).2 hx hu3A
    | succ x hxx ih => exact ih (hM0_hi_down x hxx hx)
  -- Case split on whether A0 contains any element ≤ u.
  by_cases hA_lo : ∃ v ∈ A0, v ≤ u
  · -- Subcase 1: A0 has an element ≤ u, so 0 ∈ A0.
    obtain ⟨v0, hv0A, hv0u⟩ := hA_lo
    have h0A : 0 ∈ A0 := by
      rcases Nat.eq_zero_or_pos v0 with rfl | hpos
      · exact hv0A
      · exact (hzero_of_A0_lo v0 hv0u hv0A 0 hpos).1
    -- Subcase 1a: A0 has an element ≥ u + 3.
    by_cases hA_hi : ∃ v ∈ A0, u + 3 ≤ v
    · obtain ⟨v1, hv1A, hv1_ge⟩ := hA_hi
      -- Downward induction from v1 gives u + 3 ∈ A0 (since M0, S0 cannot block A0: A → S, A → M!).
      have hA0_hi_down : ∀ w, u + 3 ≤ w → w + 1 ∈ A0 → w ∈ A0 := by
        intro w hw hm
        have hwA : w + 1 ∈ A := hmemA0 _ hm
        have hnotS : w ∉ S := hAS w hwA
        have hnotM : w ∉ M := fun hM => by have := hAM_forb w hwA hM; omega
        have hwY : w ∈ Y := count_mono_of_le hmono hbound w (w + 1) (by omega)
          (by rw [← hTot]; simp [hwA])
        rcases hY_cov w hwY (Or.inr hw) with h | h | h
        · exact (hnotS h).elim
        · exact (hnotM h).elim
        · rw [hA0_def]; exact (Multiset.mem_erase_of_ne (by omega)).mpr h
      have hA0_hi_to_u3 : ∀ v, u + 3 ≤ v → v ∈ A0 → u + 3 ∈ A0 := by
        intro v hv
        induction v, hv using Nat.le_induction with
        | base => exact id
        | succ v hvg ih => exact fun h => ih (hA0_hi_down v hvg h)
      have hu3A : u + 3 ∈ A0 := hA0_hi_to_u3 v1 hv1_ge hv1A
      have hM_le : ∀ x ∈ M0, x ≤ u := hno_M0_hi_of_u3A hu3A
      -- Every element of M0 must be 0 (else 0 ∉ A, contradicting h0A).
      have hM_zero : ∀ x ∈ M0, x = 0 := by
        intro x hx
        by_contra hne
        have hpos : 0 < x := Nat.pos_of_ne_zero hne
        exact (hzero_of_M0_lo x (hM_le x hx) hx 0 hpos).2.2 (hmemA0 0 h0A)
      have hM0_sum0 : M0.sum = 0 := by
        have := sum_le_mul_card (B := M0) (M := 0) (fun x hx => by simp [hM_zero x hx])
        simp at this; exact this
      have hA0_pos : 0 < A0.sum := by
        have := Multiset.le_sum_of_mem hu3A; omega
      omega
    · -- Subcase 1b: A0 ⊆ [0, u].
      push Not at hA_hi
      have hA0_le_u : ∀ x ∈ A0, x ≤ u := by
        intro x hx
        have hnm := hno_mid x (by simp [hx])
        have hlt := hA_hi x hx
        omega
      obtain ⟨a, haA, ha_max⟩ := max_mem_of_card_pos (B := A0) (by omega)
      have hau : a ≤ u := hA0_le_u a haA
      rcases Nat.eq_zero_or_pos a with ha0 | hapos
      · -- a = 0 ⇒ A0.sum = 0 ⇒ S0.sum = M0.sum = 0 ⇒ S = {0^(n-1), u}, M = {0^(n-1), u+1}, A = {0^(n-1), u+2}.
        have hA0_sum0 : A0.sum = 0 := by
          have := sum_le_mul_card (B := A0) (M := 0) (fun x hx => by have := ha_max x hx; omega)
          simp at this; exact this
        have hS0_zero : ∀ x ∈ S0, x = 0 := fun x hx => by
          have := Multiset.le_sum_of_mem hx; omega
        have hM0_zero : ∀ x ∈ M0, x = 0 := fun x hx => by
          have := Multiset.le_sum_of_mem hx; omega
        have hA0_zero : ∀ x ∈ A0, x = 0 := fun x hx => by
          have := ha_max x hx; omega
        have hu2K : u + 2 ≤ K := hbound (u + 2) (by rw [← hTot]; simp [hu2A])
        have hcu : c = u + 1 := by omega
        omega
      · -- a ≥ 1 ⇒ 0 ∈ A0, max A0 = a, all of S0 ≥ a ⇒ A0.sum < (n-1)*a ≤ S0.sum, contradiction!
        have hS_ge_a : ∀ x ∈ S0, a ≤ x := by
          intro x hx
          by_contra! hxa
          exact (hzero_of_A0_lo a hau haA x hxa).2.1 (hmemS0 x hx)
        have h1 := sum_lt_mul_card ha_max ⟨0, h0A, hapos⟩
        have h2 := mul_card_le_sum hS_ge_a
        rw [hA0c] at h1; rw [hS0c] at h2; omega
  · -- Subcase 2: A0 has NO element ≤ u, so A0 ⊆ [u+3, K].
    push Not at hA_lo
    have hA0_ge3 : ∀ x ∈ A0, u + 3 ≤ x := by
      intro x hx
      have hgt := hA_lo x hx
      have hnm := hno_mid x (by simp [hx])
      omega
    obtain ⟨v1, hv1A⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < A0.card)
    have hA0_hi_down : ∀ w, u + 3 ≤ w → w + 1 ∈ A0 → w ∈ A0 := by
      intro w hw hm
      have hwA : w + 1 ∈ A := hmemA0 _ hm
      have hnotS : w ∉ S := hAS w hwA
      have hnotM : w ∉ M := fun hM => by have := hAM_forb w hwA hM; omega
      have hwY : w ∈ Y := count_mono_of_le hmono hbound w (w + 1) (by omega)
        (by rw [← hTot]; simp [hwA])
      rcases hY_cov w hwY (Or.inr hw) with h | h | h
      · exact (hnotS h).elim
      · exact (hnotM h).elim
      · rw [hA0_def]; exact (Multiset.mem_erase_of_ne (by omega)).mpr h
    have hA0_hi_to_u3 : ∀ v, u + 3 ≤ v → v ∈ A0 → u + 3 ∈ A0 := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => exact id
      | succ v hvg ih => exact fun h => ih (hA0_hi_down v hvg h)
    have hu3A : u + 3 ∈ A0 := hA0_hi_to_u3 v1 (hA0_ge3 v1 hv1A) hv1A
    have hM_le : ∀ x ∈ M0, x ≤ u := hno_M0_hi_of_u3A hu3A
    have h1 := sum_le_mul_card hM_le
    have h2 := mul_card_le_sum hA0_ge3
    rw [hM0c] at h1; rw [hA0c] at h2
    have hnl : 1 ≤ n - 1 := by omega
    nlinarith

private lemma sq_swap_lt {a b : ℕ} (h : a + 2 ≤ b + 1) :
    (a + 1) ^ 2 + b ^ 2 < a ^ 2 + (b + 1) ^ 2 := by
  nlinarith

private theorem blocks_three :
    ∀ n K c : ℕ, 2 ≤ n → 1 ≤ K → K ≤ c →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ range (K + 1), y v = n * 3 →
      ∑ v ∈ range (K + 1), v * y v = c * 3 →
      ∃ B : Fin 3 → Bag, (∀ i, IsBlock n K c (B i)) ∧
        ∑ i, B i = countMultiset K y := by
  intro n K c hn _ hcK y hy mass wt
  obtain ⟨Y, hYeq⟩ : ∃ Y, Y = countMultiset K y := ⟨_, rfl⟩
  rw [← hYeq]
  have hYcard : Y.card = n * 3 := by rw [hYeq, card_countMultiset, mass]
  have hYsum : Y.sum = c * 3 := by rw [hYeq, sum_countMultiset, wt]
  have hbound : ∀ x ∈ Y, x ≤ K := fun x hx => mem_countMultiset_le (hYeq ▸ hx)
  have hmono : ∀ v < K, Y.count (v + 1) ≤ Y.count v := by
    intro v hv
    rw [hYeq, count_countMultiset, count_countMultiset, if_pos (by omega), if_pos (by omega)]
    exact hy v hv
  classical
  let P (e : ℕ) := ∃ S M A : Bag, S.card = n ∧ M.card = n ∧ A.card = n ∧
    S + M + A = Y ∧ S.sum ^ 2 + M.sum ^ 2 + A.sum ^ 2 = e
  have ex : ∃ e, P e := by
    obtain ⟨F, hF, eF⟩ := deal Y hYcard
    refine ⟨_, F 0, F 1, F 2, hF 0, hF 1, hF 2, ?_, rfl⟩
    simpa [Fin.sum_univ_three, add_assoc] using eF
  obtain ⟨S, M, A, hSc, hMc, hAc, hTot, hE⟩ := Nat.find_spec ex
  have best : ∀ X Y' Z : Bag, X.card = n → Y'.card = n → Z.card = n → X + Y' + Z = Y →
      S.sum ^ 2 + M.sum ^ 2 + A.sum ^ 2 ≤ X.sum ^ 2 + Y'.sum ^ 2 + Z.sum ^ 2 := by
    intro X Y' Z h1 h2 h3 h4
    rw [hE]
    exact Nat.find_min' ex ⟨X, Y', Z, h1, h2, h3, h4, rfl⟩
  -- Sort (S, M, A) by sum into (B0, B1, B2) with B0.sum ≤ B1.sum ≤ B2.sum.
  have hsort : ∃ B0 B1 B2 : Bag, B0.card = n ∧ B1.card = n ∧ B2.card = n ∧
      B0 + B1 + B2 = Y ∧ B0.sum ≤ B1.sum ∧ B1.sum ≤ B2.sum ∧
      B0.sum ^ 2 + B1.sum ^ 2 + B2.sum ^ 2 = S.sum ^ 2 + M.sum ^ 2 + A.sum ^ 2 := by
    rcases le_total S.sum M.sum with hSM | hMS
    · rcases le_total M.sum A.sum with hMA | hAM
      · exact ⟨S, M, A, hSc, hMc, hAc, hTot, hSM, hMA, rfl⟩
      · rcases le_total S.sum A.sum with hSA | hAS
        · exact ⟨S, A, M, hSc, hAc, hMc, by rw [← hTot]; ac_rfl, hSA, hAM, by ring⟩
        · exact ⟨A, S, M, hAc, hSc, hMc, by rw [← hTot]; ac_rfl, hAS, hSM, by ring⟩
    · rcases le_total S.sum A.sum with hSA | hAS
      · exact ⟨M, S, A, hMc, hSc, hAc, by rw [← hTot]; ac_rfl, hMS, hSA, by ring⟩
      · rcases le_total M.sum A.sum with hMA | hAM
        · exact ⟨M, A, S, hMc, hAc, hSc, by rw [← hTot]; ac_rfl, hMA, hAS, by ring⟩
        · exact ⟨A, M, S, hAc, hMc, hSc, by rw [← hTot]; ac_rfl, hAM, hMS, by ring⟩
  obtain ⟨B0, B1, B2, h0c, h1c, h2c, hBtot, h01, h12, hBE⟩ := hsort
  have hBbest : ∀ X Y' Z : Bag, X.card = n → Y'.card = n → Z.card = n → X + Y' + Z = Y →
      B0.sum ^ 2 + B1.sum ^ 2 + B2.sum ^ 2 ≤ X.sum ^ 2 + Y'.sum ^ 2 + Z.sum ^ 2 := by
    intro X Y' Z h1 h2 h3 h4; rw [hBE]; exact best X Y' Z h1 h2 h3 h4
  have hBsum : B0.sum + B1.sum + B2.sum = 3 * c := by
    have := congrArg Multiset.sum hBtot
    rw [Multiset.sum_add, Multiset.sum_add, hYsum] at this; omega
  -- Gap ≥ 2 in (B0, B1, B2) is killed immediately by no_gap_step.
  have no_gap_21 : B1.sum + 2 ≤ B2.sum → False := by
    intro hgap
    have hno : ∀ v, v + 1 ∈ B2 → v ∉ B0 + B1 := by
      intro v hv hw
      rw [Multiset.mem_add] at hw
      rcases hw with hw0 | hw1
      · obtain ⟨B0', B2', _, _, c0, c2, s0, s2, ht⟩ := swap_pair hw0 hv
        have hb := hBbest B0' B1 B2' (c0.trans h0c) h1c (c2.trans h2c)
          (by calc B0' + B1 + B2' = (B0' + B2') + B1 := by ac_rfl
                _ = (B0 + B2) + B1 := by rw [ht]
                _ = B0 + B1 + B2 := by ac_rfl
                _ = Y := hBtot)
        have h2s : B2.sum = B2'.sum + 1 := by omega
        rw [s0, h2s] at hb
        have hlt := sq_swap_lt (a := B0.sum) (b := B2'.sum) (by omega)
        linarith
      · obtain ⟨B1', B2', _, _, c1, c2, s1, s2, ht⟩ := swap_pair hw1 hv
        have hb := hBbest B0 B1' B2' h0c (c1.trans h1c) (c2.trans h2c)
          (by calc B0 + B1' + B2' = B0 + (B1' + B2') := by ac_rfl
                _ = B0 + (B1 + B2) := by rw [ht]
                _ = B0 + B1 + B2 := by ac_rfl
                _ = Y := hBtot)
        have h2s : B2.sum = B2'.sum + 1 := by omega
        rw [s1, h2s] at hb
        have hlt := sq_swap_lt (a := B1.sum) (b := B2'.sum) (by omega)
        linarith
    obtain ⟨vm, hvm, hmax⟩ := max_mem_of_card_pos (B := B2) (by omega)
    have hge : ∀ w ∈ B1, vm ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by
          rw [← hBtot, add_comm (B0 + B1) B2, Multiset.mem_add] at hx
          exact hx)
        (fun x hx => by rw [← hBtot, Multiset.mem_add]; exact Or.inr hx)
        hno hvm w hwv (Multiset.mem_add.mpr (Or.inr hw))
    have h1 := sum_le_mul_card hmax
    have h2 := mul_card_le_sum hge
    rw [h2c] at h1; rw [h1c] at h2; omega
  have no_gap_10 : B0.sum + 2 ≤ B1.sum → False := by
    intro hgap
    have hno : ∀ v, v + 1 ∈ B1 + B2 → v ∉ B0 := by
      intro v hv hw0
      rw [Multiset.mem_add] at hv
      rcases hv with hv1 | hv2
      · obtain ⟨B0', B1', _, _, c0, c1, s0, s1, ht⟩ := swap_pair hw0 hv1
        have hb := hBbest B0' B1' B2 (c0.trans h0c) (c1.trans h1c) h2c
          (by rw [ht, hBtot])
        have h1s : B1.sum = B1'.sum + 1 := by omega
        rw [s0, h1s] at hb
        have hlt := sq_swap_lt (a := B0.sum) (b := B1'.sum) (by omega)
        linarith
      · obtain ⟨B0', B2', _, _, c0, c2, s0, s2, ht⟩ := swap_pair hw0 hv2
        have hb := hBbest B0' B1 B2' (c0.trans h0c) h1c (c2.trans h2c)
          (by calc B0' + B1 + B2' = (B0' + B2') + B1 := by ac_rfl
                _ = (B0 + B2) + B1 := by rw [ht]
                _ = B0 + B1 + B2 := by ac_rfl
                _ = Y := hBtot)
        have h2s : B2.sum = B2'.sum + 1 := by omega
        rw [s0, h2s] at hb
        have hlt := sq_swap_lt (a := B0.sum) (b := B2'.sum) (by omega)
        linarith
    obtain ⟨vm, hvm, hmax⟩ := max_mem_of_card_pos (B := B1 + B2) (by simp [h1c, h2c]; omega)
    have hge : ∀ w ∈ B0, vm ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by
          rw [← hBtot, add_assoc, Multiset.mem_add] at hx
          exact hx.symm)
        (fun x hx => by rw [← hBtot, add_assoc, Multiset.mem_add]; exact Or.inr hx)
        hno hvm w hwv hw
    have h1 := mul_card_le_sum hge
    rw [h0c] at h1
    rw [Multiset.mem_add] at hvm
    rcases hvm with h1m | h2m
    · have h2 := sum_le_mul_card (B := B1) (fun x hx => hmax x (Multiset.mem_add.mpr (Or.inl hx)))
      rw [h1c] at h2; omega
    · have h2 := sum_le_mul_card (B := B2) (fun x hx => hmax x (Multiset.mem_add.mpr (Or.inr hx)))
      rw [h2c] at h2; omega
  have hg1 : B1.sum ≤ B0.sum + 1 := by by_contra h; exact no_gap_10 (by omega)
  have hg2 : B2.sum ≤ B1.sum + 1 := by by_contra h; exact no_gap_21 (by omega)
  by_cases heq : B0.sum = c ∧ B1.sum = c ∧ B2.sum = c
  · refine ⟨![B0, B1, B2], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨h0c, fun x hx => hbound x (by rw [← hBtot, add_assoc, Multiset.mem_add]; exact Or.inl (by simpa using hx)), heq.1⟩
      · exact ⟨h1c, fun x hx => hbound x (by rw [← hBtot, Multiset.mem_add]; exact Or.inl (Multiset.mem_add.mpr (Or.inr (by simpa using hx)))), heq.2.1⟩
      · exact ⟨h2c, fun x hx => hbound x (by rw [← hBtot, Multiset.mem_add]; exact Or.inr (by simpa using hx)), heq.2.2⟩
    · simpa [Fin.sum_univ_three, add_assoc] using hBtot
  · have hsp : B0.sum + 1 = c ∧ B1.sum = c ∧ B2.sum = c + 1 := by omega
    have hbb : ∀ X Y' Z : Bag, X.card = n → Y'.card = n → Z.card = n → X + Y' + Z = Y →
        (c - 1) ^ 2 + c ^ 2 + (c + 1) ^ 2 ≤ X.sum ^ 2 + Y'.sum ^ 2 + Z.sum ^ 2 := by
      intro X Y' Z h1 h2 h3 h4
      have := hBbest X Y' Z h1 h2 h3 h4
      have hb0 : B0.sum = c - 1 := by omega
      rwa [hb0, hsp.2.1, hsp.2.2] at this
    exact (no_triple_spread hn hcK Y hbound hmono hbb B0 B1 B2 h0c h1c h2c hsp.1 hsp.2.1 hsp.2.2 hBtot).elim

private theorem blocks_one :
    ∀ n K c : ℕ, 1 ≤ n → 1 ≤ K → K ≤ c →
    ∀ y : ℕ → ℕ, ∑ v ∈ range (K + 1), y v = n * 1 → ∑ v ∈ range (K + 1), v * y v = c * 1 →
      ∃ B : Fin 1 → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i = countMultiset K y := by
  intro n K c _ _ _ y mass wt
  refine ⟨fun _ => countMultiset K y, ?_, by simp⟩
  intro _
  exact ⟨by rw [card_countMultiset]; omega, fun x hx => mem_countMultiset_le hx,
    by rw [sum_countMultiset]; omega⟩

private theorem blocks_two :
    ∀ n K c : ℕ, 2 ≤ n → 1 ≤ K → K ≤ c →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ range (K + 1), y v = n * 2 → ∑ v ∈ range (K + 1), v * y v = c * 2 →
      ∃ B : Fin 2 → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i = countMultiset K y := by
  intro n K c _ _ _ y hy mass wt
  let Y := countMultiset K y
  have hbound : ∀ x ∈ Y, x ≤ K := fun x hx => mem_countMultiset_le hx
  have hmono : ∀ v < K, Y.count (v + 1) ≤ Y.count v := by
    intro v hv
    rw [count_countMultiset, count_countMultiset, if_pos (by omega), if_pos (by omega)]
    exact hy v hv
  obtain ⟨A, B, hAc, hBc, hAs, hBs, hAB⟩ := min_energy_two Y
    (by rw [card_countMultiset, mass]) (by rw [sum_countMultiset, wt]) hbound hmono
  refine ⟨![A, B], ?_, by simpa [Fin.sum_univ_two] using hAB⟩
  intro i
  fin_cases i
  · exact ⟨hAc, fun x hx => hbound x (by rw [← hAB, Multiset.mem_add]; exact Or.inl (by simpa using hx)), hAs⟩
  · exact ⟨hBc, fun x hx => hbound x (by rw [← hAB, Multiset.mem_add]; exact Or.inr (by simpa using hx)), hBs⟩

private theorem blocks_le_three :
    ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → m ≤ 3 → K ≤ c →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ range (K + 1), y v = n * m → ∑ v ∈ range (K + 1), v * y v = c * m →
      ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i = countMultiset K y := by
  intro n K m c hn hK hm hm3 hcK y hy mass wt
  interval_cases m
  · exact blocks_one n K c (by omega) hK hcK y mass wt
  · exact blocks_two n K c hn hK hcK y hy mass wt
  · exact blocks_three n K c hn hK hcK y hy mass wt


private lemma sq_swap_lt_four {a b : ℕ} (h : a + 1 ≤ b) :
    (a + 1) ^ 2 + b ^ 2 < a ^ 2 + (b + 1) ^ 2 := by nlinarith

private lemma sq_quad_lt {c : ℕ} (hc : 1 ≤ c) :
    c ^ 2 + c ^ 2 + c ^ 2 + c ^ 2 < (c - 1) ^ 2 + c ^ 2 + c ^ 2 + (c + 1) ^ 2 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0) with ⟨c', rfl⟩
  have hsub : c' + 1 - 1 = c' := by omega
  rw [hsub]
  nlinarith

private lemma count_cons_eq (a x : ℕ) (s : Bag) :
    (a ::ₘ s).count x = (if x = a then 1 else 0) + s.count x := by
  rw [Multiset.count_cons]; split_ifs <;> omega

private lemma card_cons_n {B : Bag} {a n : ℕ} (hn : 2 ≤ n) (h : B.card = n - 1) :
    (a ::ₘ B).card = n := by
  rw [Multiset.card_cons, h]; omega

private lemma sum_cons_u0 {B : Bag} {u c : ℕ} (h : B.sum + u + 1 = c) :
    (u ::ₘ B).sum + 1 = c := by
  rw [Multiset.sum_cons]; omega

private lemma sum_cons_u1 {B : Bag} {u c : ℕ} (h : B.sum + u + 1 = c) :
    ((u + 1) ::ₘ B).sum = c := by
  rw [Multiset.sum_cons]; omega

private lemma sum_cons_u2 {B : Bag} {u c : ℕ} (h : B.sum + u + 1 = c) :
    ((u + 2) ::ₘ B).sum = c + 1 := by
  rw [Multiset.sum_cons]; omega

private lemma not_mem_of_count_sum4 {s1 s2 s3 s4 : Bag} {x k y : ℕ}
    (hy : y ≤ k) (h : y = k + s1.count x + s2.count x + s3.count x + s4.count x) :
    x ∉ s1 ∧ x ∉ s2 ∧ x ∉ s3 ∧ x ∉ s4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hm <;> have := Multiset.count_pos.mpr hm <;> omega

private lemma mem_decomp4 {a b c : ℕ} {X1 X2 X3 M : Bag} {Y : Bag}
    (hTot : (a ::ₘ X1) + (b ::ₘ X2) + M + (c ::ₘ X3) = Y) (x : ℕ) :
    x ∈ Y ↔ x = a ∨ x = b ∨ x = c ∨ x ∈ X1 ∨ x ∈ X2 ∨ x ∈ X3 ∨ x ∈ M := by
  rw [← hTot]
  simp only [Multiset.mem_add, Multiset.mem_cons]
  constructor
  · rintro ((((rfl | h) | (rfl | h)) | h) | (rfl | h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · rintro (rfl | rfl | rfl | h | h | h | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr h)

private lemma mem_decomp4_cons {a b d c : ℕ} {X1 X2 X3 X4 : Bag} {Y : Bag}
    (hTot : (a ::ₘ X1) + (b ::ₘ X2) + (d ::ₘ X3) + (c ::ₘ X4) = Y) (x : ℕ) :
    x ∈ Y ↔ x = a ∨ x = b ∨ x = d ∨ x = c ∨ x ∈ X1 ∨ x ∈ X2 ∨ x ∈ X3 ∨ x ∈ X4 := by
  rw [← hTot]
  simp only [Multiset.mem_add, Multiset.mem_cons]
  constructor
  · rintro ((((rfl | h) | (rfl | h)) | (rfl | h)) | (rfl | h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · rintro (rfl | rfl | rfl | rfl | h | h | h | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr h)

private lemma perm_cons3_12 {a b c : ℕ} {X Y Z M W : Bag}
    (h : (a ::ₘ X) + (b ::ₘ Y) + M + (c ::ₘ Z) = W) :
    (a ::ₘ Y) + (b ::ₘ X) + M + (c ::ₘ Z) = W := by
  rw [← h]; simp only [← Multiset.singleton_add]; ac_rfl

private lemma perm_cons3_23 {a b c : ℕ} {X Y Z M W : Bag}
    (h : (a ::ₘ X) + (b ::ₘ Y) + M + (c ::ₘ Z) = W) :
    (a ::ₘ X) + (b ::ₘ Z) + M + (c ::ₘ Y) = W := by
  rw [← h]; simp only [← Multiset.singleton_add]; ac_rfl

private lemma perm_cons3_13 {a b c : ℕ} {X Y Z M W : Bag}
    (h : (a ::ₘ X) + (b ::ₘ Y) + M + (c ::ₘ Z) = W) :
    (a ::ₘ Z) + (b ::ₘ Y) + M + (c ::ₘ X) = W := by
  rw [← h]; simp only [← Multiset.singleton_add]; ac_rfl

private lemma perm_cons4_12 {a b d c : ℕ} {X1 X2 X3 X4 W : Bag}
    (h : (a ::ₘ X1) + (b ::ₘ X2) + (d ::ₘ X3) + (c ::ₘ X4) = W) :
    (a ::ₘ X2) + (b ::ₘ X1) + (d ::ₘ X3) + (c ::ₘ X4) = W := by
  rw [← h]; simp only [← Multiset.singleton_add]; ac_rfl

private lemma perm_cons4_13 {a b d c : ℕ} {X1 X2 X3 X4 W : Bag}
    (h : (a ::ₘ X1) + (b ::ₘ X2) + (d ::ₘ X3) + (c ::ₘ X4) = W) :
    (a ::ₘ X3) + (b ::ₘ X2) + (d ::ₘ X1) + (c ::ₘ X4) = W := by
  rw [← h]; simp only [← Multiset.singleton_add]; ac_rfl

private lemma perm_cons4_14 {a b d c : ℕ} {X1 X2 X3 X4 W : Bag}
    (h : (a ::ₘ X1) + (b ::ₘ X2) + (d ::ₘ X3) + (c ::ₘ X4) = W) :
    (a ::ₘ X4) + (b ::ₘ X2) + (d ::ₘ X3) + (c ::ₘ X1) = W := by
  rw [← h]; simp only [← Multiset.singleton_add]; ac_rfl

private lemma count_le_of_le {Y : Bag} {K : ℕ}
    (hmono : ∀ v < K, Y.count (v + 1) ≤ Y.count v)
    (hbound : ∀ x ∈ Y, x ≤ K) :
    ∀ u v, u ≤ v → Y.count v ≤ Y.count u := by
  intro u v huv
  induction v, huv using Nat.le_induction with
  | base => exact le_rfl
  | succ v _ ih =>
    by_cases hvK : v < K
    · exact le_trans (hmono v hvK) ih
    · have hnot : v + 1 ∉ Y := fun hm => by have := hbound (v + 1) hm; omega
      rw [Multiset.count_eq_zero.mpr hnot]
      exact Nat.zero_le _

private lemma mem_erase_symm {B : Bag} {a b : ℕ} (hb : b ∈ B) (ha : a ∈ B.erase b) :
    b ∈ B.erase a := by
  by_cases hab : a = b
  · subst hab; exact ha
  · exact (Multiset.mem_erase_of_ne (Ne.symm hab)).mpr hb

private lemma swap_pair2_cons {u w x y : ℕ} {X Z : Bag}
    (hx : x ∈ X) (hy : y ∈ Z) (hxy : u + x + 1 = w + y) :
    ∃ X' Z' : Bag,
      X'.card = (u ::ₘ X).card ∧ Z'.card = (w ::ₘ Z).card ∧
      X'.sum = (u ::ₘ X).sum + 1 ∧ Z'.sum + 1 = (w ::ₘ Z).sum ∧
      X' + Z' = (u ::ₘ X) + (w ::ₘ Z) := by
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hx
  obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem hy
  refine ⟨w ::ₘ y ::ₘ R, u ::ₘ x ::ₘ T, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR]; simp only [Multiset.card_cons]
  · rw [hT]; simp only [Multiset.card_cons]
  · rw [hR]; simp only [Multiset.sum_cons]; omega
  · rw [hT]; simp only [Multiset.sum_cons]; omega
  · rw [hR, hT]
    simp only [← Multiset.singleton_add]
    ac_rfl

private lemma down_closed_interval {X : Bag} {a b : ℕ}
    (hdown : ∀ w, a ≤ w → w < b → w + 1 ∈ X → w ∈ X)
    {v : ℕ} (hvX : v ∈ X) (hvb : v ≤ b) :
    ∀ w, a ≤ w → w ≤ v → w ∈ X := by
  intro w haw hwv
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hwv
  induction d generalizing w with
  | zero =>
    have : w = v := by omega
    subst this; exact hvX
  | succ d ih =>
    have hsucc : w + 1 ∈ X := ih (w + 1) (by omega) (by omega) (by omega)
    exact hdown w haw (by omega) hsucc

private lemma up_closed_interval {X : Bag} {a b : ℕ}
    (hup : ∀ w, a ≤ w → w < b → w ∈ X → w + 1 ∈ X)
    {v : ℕ} (hvX : v ∈ X) (hav : a ≤ v) :
    ∀ w, v ≤ w → w ≤ b → w ∈ X := by
  intro w hvw hwb
  induction w, hvw using Nat.le_induction with
  | base => exact hvX
  | succ w hvw' ih =>
    exact hup w (by omega) (by omega) (ih (by omega))

/-- Core contradiction for two equal-card, equal-sum positive-sum bags where `X1 ⊆ [0, u]`
is downward closed on `[0, u]` and no `w + 1 ∈ X1` has `w ∈ X2`. -/
private lemma two_disjoint_adj_bags {X1 X2 : Bag} {u : ℕ}
    (hcard : X1.card = X2.card) (hpos : 0 < X1.card)
    (hsum : X1.sum = X2.sum) (hsum_pos : 0 < X1.sum)
    (hX1_le : ∀ x ∈ X1, x ≤ u)
    (hX1_down : ∀ w < u, w + 1 ∈ X1 → w ∈ X1)
    (hno : ∀ w, w + 1 ∈ X1 → w ∉ X2) : False := by
  obtain ⟨a1, ha1, hmax1⟩ := max_mem_of_card_pos hpos
  have ha1u : a1 ≤ u := hX1_le a1 ha1
  by_cases ha0 : a1 = 0
  · subst ha0
    have := sum_le_mul_card hmax1
    simp only [Nat.zero_mul, Nat.le_zero] at this
    omega
  · have hdown : ∀ w ≤ a1, w ∈ X1 := fun w hw =>
      down_closed_interval (a := 0) (b := u) (fun t _ htu ht => hX1_down t htu ht)
        ha1 ha1u w (Nat.zero_le _) hw
    have h0 : 0 ∈ X1 := hdown 0 (Nat.zero_le _)
    have hlt : X1.sum < a1 * X1.card := sum_lt_mul_card hmax1 ⟨0, h0, by omega⟩
    have hge : ∀ x ∈ X2, a1 ≤ x := by
      intro x hx
      by_contra! hxa
      exact hno x (hdown (x + 1) (by omega)) hx
    have hle : a1 * X2.card ≤ X2.sum := mul_card_le_sum hge
    rw [← hcard, ← hsum] at hle
    omega

/-- Global 1-step prohibition for minimal-energy 4-tuples `(c - 1, c, c, c + 1)`. -/
private lemma quad_no_step {n c : ℕ} {Y : Bag} (hcp : 1 ≤ c)
    (best : ∀ X0 X1 X2 X3 : Bag, X0.card = n → X1.card = n → X2.card = n → X3.card = n →
      X0 + X1 + X2 + X3 = Y →
      (c - 1) ^ 2 + c ^ 2 + c ^ 2 + (c + 1) ^ 2 ≤
        X0.sum ^ 2 + X1.sum ^ 2 + X2.sum ^ 2 + X3.sum ^ 2)
    {B0 B1 B2 B3 : Bag}
    (h0c : B0.card = n) (h1c : B1.card = n) (h2c : B2.card = n) (h3c : B3.card = n)
    (hTot : B0 + B1 + B2 + B3 = Y)
    (h0s : B0.sum + 1 = c) (h1s : B1.sum = c) (h2s : B2.sum = c) (h3s : B3.sum = c + 1)
    {v : ℕ} (hv : v + 1 ∈ B3) (hw : v ∈ B0) : False := by
  obtain ⟨B0', B3', _, _, c0, c3, s0, s3, htot⟩ := swap_pair hw hv
  have hb := best B0' B1 B2 B3' (c0.trans h0c) h1c h2c (c3.trans h3c) (by
    calc B0' + B1 + B2 + B3' = (B0' + B3') + B1 + B2 := by ac_rfl
      _ = (B0 + B3) + B1 + B2 := by rw [htot]
      _ = B0 + B1 + B2 + B3 := by ac_rfl
      _ = Y := hTot)
  have h0' : B0'.sum = c := by omega
  have h3' : B3'.sum = c := by omega
  rw [h0', h1s, h2s, h3'] at hb
  exact absurd hb (not_le_of_gt (sq_quad_lt hcp))

/-- Global 2-for-2 cons-head swap prohibition for minimal-energy 4-tuples `(c - 1, c, c, c + 1)`. -/
private lemma quad_no_step2 {n c u : ℕ} {Y : Bag} (hcp : 1 ≤ c)
    (best : ∀ X0 X1 X2 X3 : Bag, X0.card = n → X1.card = n → X2.card = n → X3.card = n →
      X0 + X1 + X2 + X3 = Y →
      (c - 1) ^ 2 + c ^ 2 + c ^ 2 + (c + 1) ^ 2 ≤
        X0.sum ^ 2 + X1.sum ^ 2 + X2.sum ^ 2 + X3.sum ^ 2)
    {X B1 B2 Z : Bag}
    (h0c : (u ::ₘ X).card = n) (h1c : B1.card = n) (h2c : B2.card = n)
    (h3c : ((u + 2) ::ₘ Z).card = n)
    (hTot : (u ::ₘ X) + B1 + B2 + ((u + 2) ::ₘ Z) = Y)
    (h0s : (u ::ₘ X).sum + 1 = c) (h1s : B1.sum = c) (h2s : B2.sum = c)
    (h3s : ((u + 2) ::ₘ Z).sum = c + 1)
    {v : ℕ} (hx : v + 1 ∈ X) (hy : v ∈ Z) : False := by
  obtain ⟨B0', B3', c0, c3, s0, s3, htot⟩ :=
    swap_pair2_cons (u := u) (w := u + 2) hx hy (by omega)
  have hb := best B0' B1 B2 B3' (c0.trans h0c) h1c h2c (c3.trans h3c) (by
    calc B0' + B1 + B2 + B3' = (B0' + B3') + B1 + B2 := by ac_rfl
      _ = ((u ::ₘ X) + ((u + 2) ::ₘ Z)) + B1 + B2 := by rw [htot]
      _ = (u ::ₘ X) + B1 + B2 + ((u + 2) ::ₘ Z) := by ac_rfl
      _ = Y := hTot)
  have h0' : B0'.sum = c := by omega
  have h3' : B3'.sum = c := by omega
  rw [h0', h1s, h2s, h3'] at hb
  exact absurd hb (not_le_of_gt (sq_quad_lt hcp))

/-- Helper for Subcase B-IIIa when `u + 3 ∈ M2` and `Z1, Z2 ⊆ [0, u]`. -/
private lemma subcase_B_no_in_low {n K' c u : ℕ} (hn : 2 ≤ n) (hcK : K' ≤ c) {Y : Bag}
    (hbound : ∀ x ∈ Y, x ≤ K')
    (hmono : ∀ v < K', Y.count (v + 1) ≤ Y.count v)
    (hu2K : u + 2 ≤ K')
    (Z1 Z2 Z3 M2 : Bag)
    (hZ1c : Z1.card = n - 1) (hZ2c : Z2.card = n - 1) (hMc : M2.card = n)
    (hZ1s : Z1.sum + u + 1 = c) (hZ2s : Z2.sum + u + 1 = c)
    (hTot : (u ::ₘ Z1) + ((u + 1) ::ₘ Z2) + M2 + ((u + 2) ::ₘ Z3) = Y)
    (hu3M : u + 3 ∈ M2)
    (hZ12 : ∀ v, v + 1 ∈ Z1 → v ∉ Z2) (hZ21 : ∀ v, v + 1 ∈ Z2 → v ∉ Z1)
    (hZ13 : ∀ v, v + 1 ∈ Z1 → v ∉ Z3) (hZ23 : ∀ v, v + 1 ∈ Z2 → v ∉ Z3)
    (hno_in1 : ∀ v, v + 1 ∈ M2 → v ∉ Z1)
    (hno_in2 : ∀ v, v + 1 ∈ M2 → v ∉ Z2)
    (hno_in3 : ∀ v, v + 1 ∈ M2 → v ∉ Z3)
    (hZ1le : ∀ x ∈ Z1, x ≤ u) (hZ2le : ∀ x ∈ Z2, x ≤ u) : False := by
  have hYdecomp := mem_decomp4 hTot
  have hYsum_cnt : ∀ x, Y.count x =
      (if x = u then 1 else 0) + (if x = u + 1 then 1 else 0) + (if x = u + 2 then 1 else 0) +
      Z1.count x + Z2.count x + Z3.count x + M2.count x := by
    intro x; rw [← hTot]; simp only [Multiset.count_add, count_cons_eq]; ring
  by_cases hMlow : ∃ x ∈ M2, x ≤ u
  · classical
    let S_M := M2.toFinset.filter (· ≤ u)
    have hSM_ne : S_M.Nonempty := by
      obtain ⟨x, hxM, hxu⟩ := hMlow
      exact ⟨x, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hxM, hxu⟩⟩
    let b := S_M.max' hSM_ne
    have hb_mem : b ∈ S_M := Finset.max'_mem S_M hSM_ne
    have hbM : b ∈ M2 := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hb_mem).1
    have hbu : b ≤ u := (Finset.mem_filter.mp hb_mem).2
    have hb_max : ∀ x ∈ M2, x ≤ u → x ≤ b := fun x hxM hxu =>
      Finset.le_max' S_M x (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hxM, hxu⟩)
    -- `M2` is downward closed on `[0, b]`.
    have hM2_down_lo : ∀ w, 0 ≤ w → w < b → w + 1 ∈ M2 → w ∈ M2 := by
      intro w _ hwb hw1
      have hwY : w ∈ Y := count_mono_of_le hmono hbound w (w + 1) (by omega)
        ((hYdecomp _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hw1)))))))
      rcases (hYdecomp w).mp hwY with rfl | h | h | h | h | h | h
      · omega
      · omega
      · omega
      · exact (hno_in1 w hw1 h).elim
      · exact (hno_in2 w hw1 h).elim
      · exact (hno_in3 w hw1 h).elim
      · exact h
    have hM2_lo : ∀ t ≤ b, t ∈ M2 := fun t htb =>
      down_closed_interval hM2_down_lo hbM le_rfl t (Nat.zero_le _) htb
    have hno_lt_b : ∀ t < b, t ∉ Z1 ∧ t ∉ Z2 ∧ t ∉ Z3 := fun t htb =>
      have ht1M : t + 1 ∈ M2 := hM2_lo (t + 1) (by omega)
      ⟨hno_in1 t ht1M, hno_in2 t ht1M, hno_in3 t ht1M⟩
    have hZ1_down_mid : ∀ w, b + 1 ≤ w → w < u → w + 1 ∈ Z1 → w ∈ Z1 := by
      intro w hwb hwu hw1
      have hwY : w ∈ Y := count_mono_of_le hmono hbound w (w + 1) (by omega)
        ((hYdecomp _).mpr (Or.inr (Or.inr (Or.inr (Or.inl hw1)))))
      rcases (hYdecomp w).mp hwY with rfl | h | h | h | h | h | h
      · omega
      · omega
      · omega
      · exact h
      · exact (hZ12 w hw1 h).elim
      · exact (hZ13 w hw1 h).elim
      · have := hb_max w h (by omega); omega
    have hZ2_down_mid : ∀ w, b + 1 ≤ w → w < u → w + 1 ∈ Z2 → w ∈ Z2 := by
      intro w hwb hwu hw1
      have hwY : w ∈ Y := count_mono_of_le hmono hbound w (w + 1) (by omega)
        ((hYdecomp _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw1))))))
      rcases (hYdecomp w).mp hwY with rfl | h | h | h | h | h | h
      · omega
      · omega
      · omega
      · exact (hZ21 w hw1 h).elim
      · exact h
      · exact (hZ23 w hw1 h).elim
      · have := hb_max w h (by omega); omega
    obtain ⟨a1, ha1, hmax1⟩ := max_mem_of_card_pos (B := Z1) (by omega)
    obtain ⟨a2, ha2, hmax2⟩ := max_mem_of_card_pos (B := Z2) (by omega)
    have ha1u : a1 ≤ u := hZ1le a1 ha1
    have ha2u : a2 ≤ u := hZ2le a2 ha2
    have kill_hi : ∀ (Za Zb : Bag) (am : ℕ),
        Za.card = n - 1 → Zb.card = n - 1 → Za.sum = Zb.sum →
        (∀ x ∈ Za, x ≤ am) → am ∈ Za → am ≤ u → b + 2 ≤ am →
        (∀ w, b + 1 ≤ w → w < u → w + 1 ∈ Za → w ∈ Za) →
        (∀ v, v + 1 ∈ Za → v ∉ Zb) →
        (∀ t < b, t ∉ Zb) → False := by
      intro Za Zb am hca hcb hse hmaxa hama hamu hb2 hdowna hnoab hltb
      have hseg : ∀ w, b + 1 ≤ w → w ≤ am → w ∈ Za :=
        down_closed_interval hdowna hama hamu
      have hlt : Za.sum < am * Za.card :=
        sum_lt_mul_card hmaxa ⟨b + 1, hseg (b + 1) le_rfl (by omega), by omega⟩
      have hge : ∀ x ∈ Zb, am ≤ x := by
        intro x hx
        by_contra! hxa
        by_cases hxb : x < b
        · exact hltb x hxb hx
        · exact hnoab x (hseg (x + 1) (by omega) (by omega)) hx
      have hle : am * Zb.card ≤ Zb.sum := mul_card_le_sum hge
      rw [hca] at hlt; rw [hcb, ← hse] at hle; omega
    by_cases hhi1 : b + 2 ≤ a1
    · exact kill_hi Z1 Z2 a1 hZ1c hZ2c (by omega) hmax1 ha1 ha1u hhi1
        hZ1_down_mid hZ12 (fun t ht => (hno_lt_b t ht).2.1)
    · by_cases hhi2 : b + 2 ≤ a2
      · exact kill_hi Z2 Z1 a2 hZ2c hZ1c (by omega) hmax2 ha2 ha2u hhi2
          hZ2_down_mid hZ21 (fun t ht => (hno_lt_b t ht).1)
      · have hZ1_sub : ∀ x ∈ Z1, x = b ∨ x = b + 1 := fun x hx => by
          have h1 := hmax1 x hx
          have h2 : ¬ x < b := fun h => (hno_lt_b x h).1 hx
          omega
        have hZ2_sub : ∀ x ∈ Z2, x = b ∨ x = b + 1 := fun x hx => by
          have h1 := hmax2 x hx
          have h2 : ¬ x < b := fun h => (hno_lt_b x h).2.1 hx
          omega
        have hM2_cnt0 : M2.count 0 ≤ n - 1 := by
          obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hu3M
          have hne : (0 : ℕ) ≠ u + 3 := by omega
          have h1 : M2.count 0 = R.count 0 := by rw [hR, Multiset.count_cons_of_ne hne]
          have h2 : R.count 0 ≤ R.card := Multiset.count_le_card 0 R
          have h3 : R.card + 1 = M2.card := by rw [hR, Multiset.card_cons]
          omega
        by_cases hb1 : b ∈ Z1
        · have hb1_not2 : b + 1 ∉ Z2 := fun h => hZ21 b h hb1
          have hZ2_all : ∀ x ∈ Z2, x = b := fun x hx =>
            (hZ2_sub x hx).resolve_right (fun h => hb1_not2 (h ▸ hx))
          have hb2 : b ∈ Z2 := by
            obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < Z2.card by omega)
            rwa [← hZ2_all x hx]
          have hb1_not1 : b + 1 ∉ Z1 := fun h => hZ12 b h hb2
          have hZ1_all : ∀ x ∈ Z1, x = b := fun x hx =>
            (hZ1_sub x hx).resolve_right (fun h => hb1_not1 (h ▸ hx))
          by_cases hb0 : b = 0
          · have := sum_le_mul_card (M := 0) (fun x hx => by rw [hZ1_all x hx, hb0])
            simp only [Nat.zero_mul, Nat.le_zero] at this; omega
          · have h0not : 0 ∉ Z1 ∧ 0 ∉ Z2 ∧ 0 ∉ Z3 := hno_lt_b 0 (by omega)
            have hY0 : Y.count 0 = M2.count 0 := by
              rw [hYsum_cnt 0]
              simp only [show ¬ (0 = u) by omega, show ¬ (0 = u + 1) by omega,
                show ¬ (0 = u + 2) by omega, ↓reduceIte,
                Multiset.count_eq_zero.mpr h0not.1,
                Multiset.count_eq_zero.mpr h0not.2.1,
                Multiset.count_eq_zero.mpr h0not.2.2]
              omega
            have hZ1cb : Z1.count b = n - 1 := by rw [Multiset.count_eq_card.mpr (fun x hx => (hZ1_all x hx).symm), hZ1c]
            have hZ2cb : Z2.count b = n - 1 := by rw [Multiset.count_eq_card.mpr (fun x hx => (hZ2_all x hx).symm), hZ2c]
            have hYb : 2 * (n - 1) + 1 ≤ Y.count b := by
              have h1 := hYsum_cnt b
              have h3 := Multiset.count_pos.mpr hbM
              omega
            have hmono0 := count_le_of_le hmono hbound 0 b (Nat.zero_le _)
            omega
        · have hZ1_all : ∀ x ∈ Z1, x = b + 1 := fun x hx =>
            (hZ1_sub x hx).resolve_left (fun h => hb1 (h ▸ hx))
          have hb1_in1 : b + 1 ∈ Z1 := by
            obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < Z1.card by omega)
            rwa [← hZ1_all x hx]
          have hb1_le_u : b + 1 ≤ u := hZ1le (b + 1) hb1_in1
          have hb_not2 : b ∉ Z2 := hZ12 b hb1_in1
          have hZ2_all : ∀ x ∈ Z2, x = b + 1 := fun x hx =>
            (hZ2_sub x hx).resolve_left (fun h => hb_not2 (h ▸ hx))
          have h0not3 : 0 ∉ Z3 := by
            by_cases hb0 : b = 0
            · have h1 : 0 + 1 ∈ Z1 := by simpa [hb0] using hb1_in1
              exact hZ13 0 h1
            · exact (hno_lt_b 0 (by omega)).2.2
          have h0not1 : 0 ∉ Z1 := fun h => by have := hZ1_all 0 h; omega
          have h0not2 : 0 ∉ Z2 := fun h => by have := hZ2_all 0 h; omega
          have hY0 : Y.count 0 = M2.count 0 := by
            rw [hYsum_cnt 0]
            simp only [show ¬ (0 = u) by omega, show ¬ (0 = u + 1) by omega,
              show ¬ (0 = u + 2) by omega, ↓reduceIte,
              Multiset.count_eq_zero.mpr h0not1,
              Multiset.count_eq_zero.mpr h0not2,
              Multiset.count_eq_zero.mpr h0not3]
            omega
          have hZ1cb : Z1.count (b + 1) = n - 1 := by rw [Multiset.count_eq_card.mpr (fun x hx => (hZ1_all x hx).symm), hZ1c]
          have hZ2cb : Z2.count (b + 1) = n - 1 := by rw [Multiset.count_eq_card.mpr (fun x hx => (hZ2_all x hx).symm), hZ2c]
          have hYb : 2 * (n - 1) ≤ Y.count (b + 1) := by
            have h1 := hYsum_cnt (b + 1)
            omega
          have hmono0 := count_le_of_le hmono hbound 0 (b + 1) (Nat.zero_le _)
          omega
  · push Not at hMlow
    have hZ1_down : ∀ w < u, w + 1 ∈ Z1 → w ∈ Z1 := by
      intro w hwu hw1
      have hwY : w ∈ Y := count_mono_of_le hmono hbound w (w + 1) (by omega)
        ((hYdecomp _).mpr (Or.inr (Or.inr (Or.inr (Or.inl hw1)))))
      rcases (hYdecomp w).mp hwY with rfl | h | h | h | h | h | h
      · omega
      · omega
      · omega
      · exact h
      · exact (hZ12 w hw1 h).elim
      · exact (hZ13 w hw1 h).elim
      · have := hMlow w h; omega
    exact two_disjoint_adj_bags (by omega) (by omega) (by omega) (by omega) hZ1le hZ1_down hZ12

/-- Subcase B-IIIa: if `M2` has no incoming step from `{X1, X2, X3}`, contradiction. -/
private lemma subcase_B_no_in {n K' c u : ℕ} (hn : 2 ≤ n) (hcK : K' ≤ c) {Y : Bag}
    (hbound : ∀ x ∈ Y, x ≤ K')
    (hmono : ∀ v < K', Y.count (v + 1) ≤ Y.count v)
    (hu2K : u + 2 ≤ K')
    (X1 X2 X3 M2 : Bag)
    (h1c : X1.card = n - 1) (h2c : X2.card = n - 1) (h3c : X3.card = n - 1) (hMc : M2.card = n)
    (h1s : X1.sum + u + 1 = c) (h2s : X2.sum + u + 1 = c) (h3s : X3.sum + u + 1 = c)
    (hMs : M2.sum = c)
    (hTot : (u ::ₘ X1) + ((u + 1) ::ₘ X2) + M2 + ((u + 2) ::ₘ X3) = Y)
    (hcnt_u1 : Y.count (u + 1) = 1)
    (hno12 : ∀ v, v + 1 ∈ X1 → v ∉ X2) (hno21 : ∀ v, v + 1 ∈ X2 → v ∉ X1)
    (hno13 : ∀ v, v + 1 ∈ X1 → v ∉ X3) (hno31 : ∀ v, v + 1 ∈ X3 → v ∉ X1)
    (hno23 : ∀ v, v + 1 ∈ X2 → v ∉ X3) (hno32 : ∀ v, v + 1 ∈ X3 → v ∉ X2)
    (hno_in1 : ∀ v, v + 1 ∈ M2 → v ∉ X1)
    (hno_in2 : ∀ v, v + 1 ∈ M2 → v ∉ X2)
    (hno_in3 : ∀ v, v + 1 ∈ M2 → v ∉ X3) : False := by
  have hYdecomp := mem_decomp4 hTot
  have hYcnt : ∀ w, u + 1 ≤ w → Y.count w ≤ 1 := fun w hw => by
    have := count_le_of_le hmono hbound (u + 1) w hw; omega
  have hYsum_cnt : ∀ x, Y.count x =
      (if x = u then 1 else 0) + (if x = u + 1 then 1 else 0) + (if x = u + 2 then 1 else 0) +
      X1.count x + X2.count x + X3.count x + M2.count x := by
    intro x; rw [← hTot]; simp only [Multiset.count_add, count_cons_eq]; ring
  have hu1_not : u + 1 ∉ X1 ∧ u + 1 ∉ X2 ∧ u + 1 ∉ X3 ∧ u + 1 ∉ M2 := by
    have h := hYsum_cnt (u + 1)
    simp only [show ¬ (u + 1 = u) by omega, show ¬ (u + 1 = u + 2) by omega, ↓reduceIte,
      Nat.zero_add, Nat.add_zero] at h
    exact not_mem_of_count_sum4 (le_of_eq hcnt_u1) h
  have hu2_not : u + 2 ∉ X1 ∧ u + 2 ∉ X2 ∧ u + 2 ∉ X3 ∧ u + 2 ∉ M2 := by
    have h := hYsum_cnt (u + 2)
    simp only [show ¬ (u + 2 = u) by omega, show ¬ (u + 2 = u + 1) by omega, ↓reduceIte,
      Nat.zero_add] at h
    exact not_mem_of_count_sum4 (hYcnt (u + 2) (by omega)) h
  by_cases hu3M : u + 3 ∈ M2
  · have hM2_down_hi : ∀ w, u + 3 ≤ w → w < K' → w + 1 ∈ M2 → w ∈ M2 := by
      intro w hwu _ hw1
      have hwY : w ∈ Y := count_mono_of_le hmono hbound w (w + 1) (by omega)
        ((hYdecomp _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hw1)))))))
      rcases (hYdecomp w).mp hwY with rfl | h | h | h | h | h | h
      · omega
      · omega
      · omega
      · exact (hno_in1 w hw1 h).elim
      · exact (hno_in2 w hw1 h).elim
      · exact (hno_in3 w hw1 h).elim
      · exact h
    obtain ⟨m2, hm2, hm2_max⟩ := max_mem_of_card_pos (B := M2) (by omega)
    have hm2_ge : u + 3 ≤ m2 := hm2_max (u + 3) hu3M
    have hm2_le : m2 ≤ K' := hbound m2 ((hYdecomp m2).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm2)))))))
    have hM2_seg : ∀ t, u + 3 ≤ t → t ≤ m2 → t ∈ M2 :=
      down_closed_interval hM2_down_hi hm2 hm2_le
    -- Any of X1, X2, X3 intersecting `[u + 3, K']` must contain `m2 + 1`.
    have hit_m2 : ∀ (Z A B : Bag),
        (u ::ₘ Z) + ((u + 1) ::ₘ A) + M2 + ((u + 2) ::ₘ B) = Y →
        (∀ v, v + 1 ∈ Z → v ∉ A) → (∀ v, v + 1 ∈ Z → v ∉ B) →
        (∃ z ∈ Z, u + 3 ≤ z) → m2 + 1 ∈ Z := by
      intro Z A B hZtot hZA hZB ⟨z, hzZ, hzu⟩
      have hZdec := mem_decomp4 hZtot
      have hZcnt : ∀ x, Y.count x =
          (if x = u then 1 else 0) + (if x = u + 1 then 1 else 0) + (if x = u + 2 then 1 else 0) +
          Z.count x + A.count x + B.count x + M2.count x := by
        intro x; rw [← hZtot]; simp only [Multiset.count_add, count_cons_eq]; ring
      have hz_gt : m2 + 1 ≤ z := by
        by_contra! hle
        have htM : z ∈ M2 := hM2_seg z hzu (by omega)
        have hc := hZcnt z
        have hle1 := hYcnt z (by omega)
        have cZ := Multiset.count_pos.mpr hzZ
        have cM := Multiset.count_pos.mpr htM
        omega
      have hzK : z ≤ K' := hbound z ((hZdec z).mpr (Or.inr (Or.inr (Or.inr (Or.inl hzZ)))))
      have hZ_down : ∀ w, m2 + 1 ≤ w → w < K' → w + 1 ∈ Z → w ∈ Z := by
        intro w hwm _ hw1
        have hwY : w ∈ Y := count_mono_of_le hmono hbound w (w + 1) (by omega)
          ((hZdec _).mpr (Or.inr (Or.inr (Or.inr (Or.inl hw1)))))
        rcases (hZdec w).mp hwY with rfl | h | h | h | h | h | h
        · omega
        · omega
        · omega
        · exact h
        · exact (hZA w hw1 h).elim
        · exact (hZB w hw1 h).elim
        · have := hm2_max w h; omega
      exact down_closed_interval hZ_down hzZ hzK (m2 + 1) le_rfl hz_gt
    have sub_u : ∀ (Z : Bag), u + 1 ∉ Z → u + 2 ∉ Z → (¬ ∃ z ∈ Z, u + 3 ≤ z) →
        ∀ x ∈ Z, x ≤ u := by
      intro Z h1 h2 hnohi x hx
      by_contra! hxu
      have hne1 : x ≠ u + 1 := fun h => h1 (h ▸ hx)
      have hne2 : x ≠ u + 2 := fun h => h2 (h ▸ hx)
      exact hnohi ⟨x, hx, by omega⟩
    by_cases h1hi : ∃ z ∈ X1, u + 3 ≤ z
    · have hm1 : m2 + 1 ∈ X1 := hit_m2 X1 X2 X3 hTot hno12 hno13 h1hi
      have h2no : ¬ ∃ z ∈ X2, u + 3 ≤ z := fun h2hi => by
        have hm2' := hit_m2 X2 X1 X3 (perm_cons3_12 hTot) hno21 hno23 h2hi
        have hc := hYsum_cnt (m2 + 1); have hle1 := hYcnt (m2 + 1) (by omega)
        have c1 := Multiset.count_pos.mpr hm1; have c2 := Multiset.count_pos.mpr hm2'
        omega
      have h3no : ¬ ∃ z ∈ X3, u + 3 ≤ z := fun h3hi => by
        have hm3' := hit_m2 X3 X2 X1 (perm_cons3_13 hTot) hno32 hno31 h3hi
        have hc := hYsum_cnt (m2 + 1); have hle1 := hYcnt (m2 + 1) (by omega)
        have c1 := Multiset.count_pos.mpr hm1; have c3 := Multiset.count_pos.mpr hm3'
        omega
      exact subcase_B_no_in_low hn hcK hbound hmono hu2K X2 X3 X1 M2 h2c h3c hMc h2s h3s
        (perm_cons3_23 (perm_cons3_12 hTot)) hu3M hno23 hno32 hno21 hno31 hno_in2 hno_in3 hno_in1
        (sub_u X2 hu1_not.2.1 hu2_not.2.1 h2no) (sub_u X3 hu1_not.2.2.1 hu2_not.2.2.1 h3no)
    · by_cases h2hi : ∃ z ∈ X2, u + 3 ≤ z
      · have hm2' := hit_m2 X2 X1 X3 (perm_cons3_12 hTot) hno21 hno23 h2hi
        have h3no : ¬ ∃ z ∈ X3, u + 3 ≤ z := fun h3hi => by
          have hm3' := hit_m2 X3 X2 X1 (perm_cons3_13 hTot) hno32 hno31 h3hi
          have hc := hYsum_cnt (m2 + 1); have hle1 := hYcnt (m2 + 1) (by omega)
          have c2 := Multiset.count_pos.mpr hm2'; have c3 := Multiset.count_pos.mpr hm3'
          omega
        exact subcase_B_no_in_low hn hcK hbound hmono hu2K X1 X3 X2 M2 h1c h3c hMc h1s h3s
          (perm_cons3_23 hTot) hu3M hno13 hno31 hno12 hno32 hno_in1 hno_in3 hno_in2
          (sub_u X1 hu1_not.1 hu2_not.1 h1hi) (sub_u X3 hu1_not.2.2.1 hu2_not.2.2.1 h3no)
      · exact subcase_B_no_in_low hn hcK hbound hmono hu2K X1 X2 X3 M2 h1c h2c hMc h1s h2s
          hTot hu3M hno12 hno21 hno13 hno23 hno_in1 hno_in2 hno_in3
          (sub_u X1 hu1_not.1 hu2_not.1 h1hi) (sub_u X2 hu1_not.2.1 hu2_not.2.1 h2hi)
  · -- `u + 3 ∉ M2`: no step `M2 → (u::X1) + (u+1::X2) + (u+2::X3)` exists.
    have hno : ∀ v, v + 1 ∈ M2 → v ∉ (u ::ₘ X1) + ((u + 1) ::ₘ X2) + ((u + 2) ::ₘ X3) := by
      intro v hv hL
      simp only [Multiset.mem_add, Multiset.mem_cons] at hL
      rcases hL with ((rfl | h) | (rfl | h)) | (rfl | h)
      · exact hu1_not.2.2.2 hv
      · exact hno_in1 v hv h
      · exact hu2_not.2.2.2 hv
      · exact hno_in2 v hv h
      · exact hu3M hv
      · exact hno_in3 v hv h
    obtain ⟨vm, hvm, hmax⟩ := max_mem_of_card_pos (B := M2) (by omega)
    have hge : ∀ w ∈ (u ::ₘ X1), vm ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by
          rw [← hTot] at hx
          simp only [Multiset.mem_add] at hx ⊢
          rcases hx with ((h1 | h2) | hM) | h3
          · exact Or.inr (Or.inl (Or.inl h1))
          · exact Or.inr (Or.inl (Or.inr h2))
          · exact Or.inl hM
          · exact Or.inr (Or.inr h3))
        (fun x hx => by rw [← hTot]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hx))))
        hno hvm w hwv (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hw))))
    have h1 := sum_le_mul_card hmax
    have h2 := mul_card_le_sum hge
    rw [hMc] at h1
    rw [card_cons_n hn h1c, Multiset.sum_cons] at h2
    omega

/-- Subcase B-IIIb: `X ∈ In(M2)` and at least two of `{X, Z, W}` are in `Out(M2)`. -/
private lemma subcase_B_in_two_out {n K' c u : ℕ} (hn : 2 ≤ n) (hcK : K' ≤ c)
    {Y : Bag} (hK'mem : K' ∈ Y)
    (hbound : ∀ x ∈ Y, x ≤ K')
    (hmono : ∀ v < K', Y.count (v + 1) ≤ Y.count v)
    (best : ∀ X0 X1 X2 X3 : Bag, X0.card = n → X1.card = n → X2.card = n → X3.card = n →
      X0 + X1 + X2 + X3 = Y →
      (c - 1) ^ 2 + c ^ 2 + c ^ 2 + (c + 1) ^ 2 ≤
        X0.sum ^ 2 + X1.sum ^ 2 + X2.sum ^ 2 + X3.sum ^ 2)
    (hu2K : u + 2 ≤ K')
    (X Z W M2 : Bag)
    (hXc : X.card = n - 1) (hZc : Z.card = n - 1) (hWc : W.card = n - 1) (hMc : M2.card = n)
    (hXs : X.sum + u + 1 = c) (hZs : Z.sum + u + 1 = c) (hWs : W.sum + u + 1 = c)
    (hMs : M2.sum = c)
    (hTot : (u ::ₘ X) + ((u + 1) ::ₘ W) + M2 + ((u + 2) ::ₘ Z) = Y)
    (hcnt_u1 : Y.count (u + 1) = 1)
    (_hnoXZ : ∀ v, v + 1 ∈ X → v ∉ Z) (hnoZX : ∀ v, v + 1 ∈ Z → v ∉ X)
    (hnoXW : ∀ v, v + 1 ∈ X → v ∉ W) (hnoWX : ∀ v, v + 1 ∈ W → v ∉ X)
    (hnoZW : ∀ v, v + 1 ∈ Z → v ∉ W) (hnoWZ : ∀ v, v + 1 ∈ W → v ∉ Z)
    (hInX : ∃ v ∈ X, v + 1 ∈ M2)
    (hOutZ : ∃ w ∈ M2, w + 1 ∈ Z)
    (hOutOther : (∃ w ∈ M2, w + 1 ∈ X) ∨ (∃ w ∈ M2, w + 1 ∈ W)) : False := by
  have hcp : 1 ≤ c := by omega
  have hYdecomp := mem_decomp4 hTot
  have hYcnt : ∀ w, u + 1 ≤ w → Y.count w ≤ 1 := fun w hw => by
    have := count_le_of_le hmono hbound (u + 1) w hw; omega
  have hYsum_cnt : ∀ x, Y.count x =
      (if x = u then 1 else 0) + (if x = u + 1 then 1 else 0) + (if x = u + 2 then 1 else 0) +
      X.count x + Z.count x + W.count x + M2.count x := by
    intro x; rw [← hTot]; simp only [Multiset.count_add, count_cons_eq]; ring
  have hu1_not : u + 1 ∉ X ∧ u + 1 ∉ Z ∧ u + 1 ∉ W ∧ u + 1 ∉ M2 := by
    have h := hYsum_cnt (u + 1)
    simp only [show ¬ (u + 1 = u) by omega, show ¬ (u + 1 = u + 2) by omega, ↓reduceIte,
      Nat.zero_add, Nat.add_zero] at h
    exact not_mem_of_count_sum4 (le_of_eq hcnt_u1) h
  have hu2_not : u + 2 ∉ X ∧ u + 2 ∉ Z ∧ u + 2 ∉ W ∧ u + 2 ∉ M2 := by
    have h := hYsum_cnt (u + 2)
    simp only [show ¬ (u + 2 = u) by omega, show ¬ (u + 2 = u + 1) by omega, ↓reduceIte,
      Nat.zero_add] at h
    exact not_mem_of_count_sum4 (hYcnt (u + 2) (by omega)) h
  have unique_step : ∀ (A B C : Bag) (v w : ℕ),
      A.card = n - 1 → B.card = n - 1 → C.card = n - 1 →
      A.sum + u + 1 = c → B.sum + u + 1 = c → C.sum + u + 1 = c →
      (u ::ₘ A) + ((u + 1) ::ₘ C) + M2 + ((u + 2) ::ₘ B) = Y →
      (∀ t, t + 1 ∈ B → t ∉ A) → (∀ t, t + 1 ∈ C → t ∉ A) →
      v ∈ A → v + 1 ∈ M2 → w ∈ M2 → w + 1 ∈ B →
      w = v + 1 ∧ v + 2 ∈ B ∧ Y.count (v + 1) = 1 := by
    intro A B C v w hAc hBc hCc hAs hBs hCs hABC hBA hCA hvA hv1M hwM hw1B
    have huA := card_cons_n (a := u) hn hAc
    have huC := card_cons_n (a := u + 1) hn hCc
    have huB := card_cons_n (a := u + 2) hn hBc
    obtain ⟨S', M2', _, hM2'eq, cS', cM2', sS', sM2', hSM⟩ :=
      swap_pair (X := u ::ₘ A) (Z := M2) (Multiset.mem_cons_of_mem hvA) hv1M
    have hno_B : w ∉ M2' := fun hwM' =>
      quad_no_step hcp best (cM2'.trans hMc) (cS'.trans huA) huC huB
        (by calc M2' + S' + ((u + 1) ::ₘ C) + ((u + 2) ::ₘ B)
              = (S' + M2') + ((u + 1) ::ₘ C) + ((u + 2) ::ₘ B) := by ac_rfl
          _ = ((u ::ₘ A) + M2) + ((u + 1) ::ₘ C) + ((u + 2) ::ₘ B) := by rw [hSM]
          _ = (u ::ₘ A) + ((u + 1) ::ₘ C) + M2 + ((u + 2) ::ₘ B) := by ac_rfl
          _ = Y := hABC)
        (by omega) (by rw [Multiset.sum_cons] at sS'; omega)
        (sum_cons_u1 hCs) (sum_cons_u2 hBs)
        (Multiset.mem_cons_of_mem hw1B) hwM'
    have hw_not_er : w ∉ M2.erase (v + 1) := fun h =>
      hno_B (by rw [hM2'eq]; exact Multiset.mem_cons_of_mem h)
    have hweq : w = v + 1 := by
      by_contra hne
      exact hw_not_er ((Multiset.mem_erase_of_ne hne).mpr hwM)
    subst hweq
    have hM2_cnt1 : M2.count (v + 1) = 1 := by
      have hpos := Multiset.count_pos.mpr hv1M
      have her := Multiset.count_eq_zero.mpr hw_not_er
      rw [Multiset.count_erase_self] at her
      omega
    have hv1_notB : v + 1 ∉ B := fun h => hBA v h hvA
    have hv1_notC : v + 1 ∉ C := fun h => hCA v h hvA
    have hv1_notA : v + 1 ∉ A := fun h => hBA (v + 1) hw1B h
    have hv1_neu : v + 1 ≠ u := fun h => by
      have hu1B : u + 1 ∈ B := by rwa [← h]
      have hcntB := Multiset.count_pos.mpr hu1B
      have hY1 : Y.count (u + 1) =
          (u ::ₘ A).count (u + 1) + ((u + 1) ::ₘ C).count (u + 1) +
          M2.count (u + 1) + ((u + 2) ::ₘ B).count (u + 1) := by
        rw [← hABC]; simp only [Multiset.count_add]
      simp only [count_cons_eq, show ¬ (u + 1 = u) by omega,
        show ¬ (u + 1 = u + 2) by omega, ↓reduceIte] at hY1
      omega
    have hv1_neu1 : v + 1 ≠ u + 1 := fun h => hu1_not.2.2.2 (h ▸ hv1M)
    have hv1_neu2 : v + 1 ≠ u + 2 := fun h => hu2_not.2.2.2 (h ▸ hv1M)
    have hYcnt_v1 : Y.count (v + 1) = 1 := by
      have hY1 : Y.count (v + 1) =
          (u ::ₘ A).count (v + 1) + ((u + 1) ::ₘ C).count (v + 1) +
          M2.count (v + 1) + ((u + 2) ::ₘ B).count (v + 1) := by
        rw [← hABC]; simp only [Multiset.count_add]
      simp only [count_cons_eq, hv1_neu, hv1_neu1, hv1_neu2, ↓reduceIte,
        Multiset.count_eq_zero.mpr hv1_notA, Multiset.count_eq_zero.mpr hv1_notB,
        Multiset.count_eq_zero.mpr hv1_notC, hM2_cnt1] at hY1
      omega
    exact ⟨rfl, hw1B, hYcnt_v1⟩
  obtain ⟨v, hvX, hv1M⟩ := hInX
  obtain ⟨wZ, hwZM, hwZ1Z⟩ := hOutZ
  have ⟨_, hv2Z, hYv1⟩ :=
    unique_step X Z W v wZ hXc hZc hWc hXs hZs hWs hTot hnoZX hnoWX hvX hv1M hwZM hwZ1Z
  have hnoOutW : ∀ w ∈ M2, w + 1 ∉ W := by
    intro wW hwWM hwW1W
    have ⟨_, hv2W, _⟩ :=
      unique_step X W Z v wW hXc hWc hZc hXs hWs hZs (perm_cons3_23 hTot)
        hnoWX hnoZX hvX hv1M hwWM hwW1W
    have hle := count_le_of_le hmono hbound (v + 1) (v + 2) (by omega)
    have hY2 := hYsum_cnt (v + 2)
    have cZ := Multiset.count_pos.mpr hv2Z
    have cW := Multiset.count_pos.mpr hv2W
    omega
  have hOutX : ∃ w ∈ M2, w + 1 ∈ X :=
    hOutOther.resolve_right (fun ⟨w, hwM, hwW⟩ => hnoOutW w hwM hwW)
  have hnoInW : ∀ t ∈ W, t + 1 ∉ M2 := by
    intro t htW ht1M
    obtain ⟨wX, hwXM, hwX1X⟩ := hOutX
    have ⟨_, ht2X, hYt1⟩ :=
      unique_step W X Z t wX hWc hXc hZc hWs hXs hZs (perm_cons3_23 (perm_cons3_12 hTot))
        hnoXW hnoZW htW ht1M hwXM hwX1X
    have ⟨_, ht2Z, _⟩ :=
      unique_step W Z X t wZ hWc hZc hXc hWs hZs hXs (perm_cons3_12 hTot)
        hnoZW hnoXW htW ht1M hwZM hwZ1Z
    have hle := count_le_of_le hmono hbound (t + 1) (t + 2) (by omega)
    have hY2 := hYsum_cnt (t + 2)
    have cX := Multiset.count_pos.mpr ht2X
    have cZ := Multiset.count_pos.mpr ht2Z
    omega
  have hv_notW : v ∉ W := fun h => hnoInW v h hv1M
  have hW_down_lo : ∀ t < u, t + 1 ∈ W → t ∈ W := by
    intro t htu ht1
    have htY : t ∈ Y := count_mono_of_le hmono hbound t (t + 1) (by omega)
      ((hYdecomp _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht1))))))
    rcases (hYdecomp t).mp htY with rfl | h | h | h | h | h | h
    · omega
    · omega
    · omega
    · exact (hnoWX t ht1 h).elim
    · exact h
    · exact (hnoWZ t ht1 h).elim
    · exact (hnoOutW t h ht1).elim
  have hW_down_hi : ∀ t, u + 3 ≤ t → t < K' → t + 1 ∈ W → t ∈ W := by
    intro t htu _ ht1
    have htY : t ∈ Y := count_mono_of_le hmono hbound t (t + 1) (by omega)
      ((hYdecomp _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht1))))))
    rcases (hYdecomp t).mp htY with rfl | h | h | h | h | h | h
    · omega
    · omega
    · omega
    · exact (hnoWX t ht1 h).elim
    · exact h
    · exact (hnoWZ t ht1 h).elim
    · exact (hnoOutW t h ht1).elim
  have hW_up_hi : ∀ t, u + 3 ≤ t → t < K' → t ∈ W → t + 1 ∈ W := by
    intro t htu htK htW
    have ht1Y : t + 1 ∈ Y := count_mono_of_le hmono hbound (t + 1) K' (by omega) hK'mem
    rcases (hYdecomp (t + 1)).mp ht1Y with h | h | h | h | h | h | h
    · omega
    · omega
    · omega
    · exact (hnoXW t h htW).elim
    · exact h
    · exact (hnoZW t h htW).elim
    · exact (hnoInW t htW h).elim
  have hv_neu : v ≠ u := fun h => hu1_not.2.2.2 (h ▸ hv1M)
  have hv_neu1 : v ≠ u + 1 := fun h => hu1_not.1 (h ▸ hvX)
  have hv_neu2 : v ≠ u + 2 := fun h => hu2_not.1 (h ▸ hvX)
  by_cases hvu : u + 3 ≤ v
  · have hvK : v ≤ K' := hbound v ((hYdecomp v).mpr (Or.inr (Or.inr (Or.inr (Or.inl hvX)))))
    have hW_le : ∀ x ∈ W, x ≤ u := by
      intro x hxW
      by_contra! hxu
      have hx3 : u + 3 ≤ x := by
        have h1 : x ≠ u + 1 := fun h => hu1_not.2.2.1 (h ▸ hxW)
        have h2 : x ≠ u + 2 := fun h => hu2_not.2.2.1 (h ▸ hxW)
        omega
      have hxK : x ≤ K' := hbound x ((hYdecomp x).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hxW))))))
      have hu3W : u + 3 ∈ W := down_closed_interval hW_down_hi hxW hxK (u + 3) le_rfl hx3
      exact hv_notW (up_closed_interval hW_up_hi hu3W le_rfl v hvu hvK)
    exact two_disjoint_adj_bags (by omega) (by omega) (by omega) (by omega) hW_le hW_down_lo hnoWZ
  · have hv_lt_u : v < u := by omega
    have hW_up_lo : ∀ t, 0 ≤ t → t < v → t ∈ W → t + 1 ∈ W := by
      intro t _ htv htW
      have ht1Y : t + 1 ∈ Y := count_mono_of_le hmono hbound (t + 1) K' (by omega) hK'mem
      rcases (hYdecomp (t + 1)).mp ht1Y with h | h | h | h | h | h | h
      · omega
      · omega
      · omega
      · exact (hnoXW t h htW).elim
      · exact h
      · exact (hnoZW t h htW).elim
      · exact (hnoInW t htW h).elim
    have hW_ge3 : ∀ x ∈ W, u + 3 ≤ x := by
      intro x hxW
      by_contra! hxlt
      have hxu : x ≤ u := by
        have h1 : x ≠ u + 1 := fun h => hu1_not.2.2.1 (h ▸ hxW)
        have h2 : x ≠ u + 2 := fun h => hu2_not.2.2.1 (h ▸ hxW)
        omega
      by_cases hxv : x ≤ v
      · exact hv_notW (up_closed_interval hW_up_lo hxW (Nat.zero_le _) v hxv le_rfl)
      · exact hv_notW (down_closed_interval (a := 0) (b := u) (fun t _ htu ht => hW_down_lo t htu ht)
          hxW hxu v (Nat.zero_le _) (by omega))
    obtain ⟨w0, hw0W⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < W.card by omega)
    have hw0K : w0 ≤ K' := hbound w0 ((hYdecomp w0).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw0W))))))
    have hu3W : u + 3 ∈ W := down_closed_interval hW_down_hi hw0W hw0K (u + 3) le_rfl (hW_ge3 w0 hw0W)
    have hW_all_hi : ∀ t, u + 3 ≤ t → t ≤ K' → t ∈ W :=
      up_closed_interval hW_up_hi hu3W le_rfl
    have hX_le : ∀ x ∈ X, x ≤ u := by
      intro x hxX
      by_contra! hxu
      have hx3 : u + 3 ≤ x := by
        have h1 : x ≠ u + 1 := fun h => hu1_not.1 (h ▸ hxX)
        have h2 : x ≠ u + 2 := fun h => hu2_not.1 (h ▸ hxX)
        omega
      have hxK : x ≤ K' := hbound x ((hYdecomp x).mpr (Or.inr (Or.inr (Or.inr (Or.inl hxX)))))
      have hxW : x ∈ W := hW_all_hi x hx3 hxK
      have hle1 := hYcnt x (by omega)
      have hYcntx := hYsum_cnt x
      have cX := Multiset.count_pos.mpr hxX
      have cW := Multiset.count_pos.mpr hxW
      omega
    have h1 := sum_le_mul_card hX_le
    have h2 := mul_card_le_sum hW_ge3
    rw [hXc] at h1; rw [hWc] at h2
    have : u * (n - 1) < (u + 3) * (n - 1) := by nlinarith
    omega

/-- Case 1 Subcase A: `u + 1 ∈ M2` yields 4 equal-card equal-sum remainders and full `S_4`-symmetry. -/
private lemma subcase_A {n K' c u : ℕ} (hn : 2 ≤ n) (hcK : K' ≤ c) {Y : Bag}
    (hbound : ∀ x ∈ Y, x ≤ K')
    (hmono : ∀ v < K', Y.count (v + 1) ≤ Y.count v)
    (best : ∀ X0 X1 X2 X3 : Bag, X0.card = n → X1.card = n → X2.card = n → X3.card = n →
      X0 + X1 + X2 + X3 = Y →
      (c - 1) ^ 2 + c ^ 2 + c ^ 2 + (c + 1) ^ 2 ≤
        X0.sum ^ 2 + X1.sum ^ 2 + X2.sum ^ 2 + X3.sum ^ 2)
    (hu2K : u + 2 ≤ K')
    (S0 M10 M20 A0 : Bag)
    (hS0c : S0.card = n - 1) (hM10c : M10.card = n - 1)
    (hM20c : M20.card = n - 1) (hA0c : A0.card = n - 1)
    (hS0s : S0.sum + u + 1 = c) (hM10s : M10.sum + u + 1 = c)
    (hM20s : M20.sum + u + 1 = c) (hA0s : A0.sum + u + 1 = c)
    (hTot4 : (u ::ₘ S0) + ((u + 1) ::ₘ M10) + ((u + 1) ::ₘ M20) + ((u + 2) ::ₘ A0) = Y)
    (hYcnt_u1 : Y.count (u + 1) = 2) : False := by
  have hcp : 1 ≤ c := by omega
  have hYcnt_le2 : ∀ w, u + 1 ≤ w → Y.count w ≤ 2 := fun w hw => by
    have := count_le_of_le hmono hbound (u + 1) w hw; omega
  have hYsum_cnt : ∀ x, Y.count x =
      (if x = u then 1 else 0) + (if x = u + 1 then 2 else 0) + (if x = u + 2 then 1 else 0) +
      S0.count x + M10.count x + M20.count x + A0.count x := by
    intro x
    rw [← hTot4]
    simp only [Multiset.count_add, count_cons_eq]
    by_cases h1 : x = u + 1 <;> simp only [h1, ↓reduceIte] <;> ring
  have hu1_not4 : u + 1 ∉ S0 ∧ u + 1 ∉ M10 ∧ u + 1 ∉ M20 ∧ u + 1 ∉ A0 := by
    have h := hYsum_cnt (u + 1)
    simp only [show ¬ (u + 1 = u) by omega, show ¬ (u + 1 = u + 2) by omega, ↓reduceIte,
      Nat.zero_add, Nat.add_zero] at h
    exact not_mem_of_count_sum4 (le_of_eq hYcnt_u1) h
  have hno_pair : ∀ (X Y1 Y2 Z : Bag),
      X.card = n - 1 → Y1.card = n - 1 → Y2.card = n - 1 → Z.card = n - 1 →
      X.sum + u + 1 = c → Y1.sum + u + 1 = c → Y2.sum + u + 1 = c → Z.sum + u + 1 = c →
      (u ::ₘ X) + ((u + 1) ::ₘ Y1) + ((u + 1) ::ₘ Y2) + ((u + 2) ::ₘ Z) = Y →
      ∀ w, w + 1 ∈ Z → w ∉ X := by
    intro X Y1 Y2 Z hXc hY1c hY2c hZc hXs hY1s hY2s hZs hXYZ w hw1Z hwX
    exact quad_no_step hcp best
      (card_cons_n hn hXc) (card_cons_n hn hY1c)
      (card_cons_n hn hY2c) (card_cons_n hn hZc) hXYZ
      (sum_cons_u0 hXs) (sum_cons_u1 hY1s) (sum_cons_u1 hY2s) (sum_cons_u2 hZs)
      (Multiset.mem_cons_of_mem hw1Z) (Multiset.mem_cons_of_mem hwX)
  have must_hit : ∀ (X Y1 Y2 Z : Bag),
      X.card = n - 1 → Y1.card = n - 1 → Y2.card = n - 1 → Z.card = n - 1 →
      X.sum + u + 1 = c → Y1.sum + u + 1 = c → Y2.sum + u + 1 = c → Z.sum + u + 1 = c →
      (u ::ₘ X) + ((u + 1) ::ₘ Y1) + ((u + 1) ::ₘ Y2) + ((u + 2) ::ₘ Z) = Y →
      u + 1 ∉ X →
      u + 2 ∈ X ∨ u + 3 ∈ X := by
    intro X Y1 Y2 Z hXc hY1c hY2c hZc hXs hY1s hY2s hZs hXYZ hu1X
    have h3 := hno_pair Z Y1 Y2 X hZc hY1c hY2c hXc hZs hY1s hY2s hXs (perm_cons4_14 hXYZ)
    have hX1 := hno_pair Y1 Z Y2 X hY1c hZc hY2c hXc hY1s hZs hY2s hXs
      (perm_cons4_12 (perm_cons4_14 hXYZ))
    have hX2 := hno_pair Y2 Y1 Z X hY2c hY1c hZc hXc hY2s hY1s hZs hXs
      (perm_cons4_13 (perm_cons4_14 hXYZ))
    have hmem := mem_decomp4_cons hXYZ
    have hdown_lo : ∀ w < u, w + 1 ∈ X → w ∈ X := by
      intro w hwu hw1
      have hwY := count_mono_of_le hmono hbound w (w + 1) (by omega)
        ((hmem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw1))))))
      rcases (hmem w).mp hwY with rfl | h | h | h | h | h | h | h
      · omega
      · omega
      · omega
      · omega
      · exact h
      · exact (hX1 w hw1 h).elim
      · exact (hX2 w hw1 h).elim
      · exact (h3 w hw1 h).elim
    have hdown_hi : ∀ w, u + 3 ≤ w → w < K' → w + 1 ∈ X → w ∈ X := by
      intro w hwu _ hw1
      have hwY := count_mono_of_le hmono hbound w (w + 1) (by omega)
        ((hmem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw1))))))
      rcases (hmem w).mp hwY with rfl | h | h | h | h | h | h | h
      · omega
      · omega
      · omega
      · omega
      · exact h
      · exact (hX1 w hw1 h).elim
      · exact (hX2 w hw1 h).elim
      · exact (h3 w hw1 h).elim
    by_contra hno
    push Not at hno
    have hXle : ∀ x ∈ X, x ≤ u := by
      intro x hx
      by_contra! hxu
      have hx3 : u + 3 ≤ x := by
        have ha : x ≠ u + 1 := fun h => hu1X (h ▸ hx)
        have hb : x ≠ u + 2 := fun h => hno.1 (h ▸ hx)
        omega
      have hxK : x ≤ K' := hbound x ((hmem x).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))))
      exact hno.2 (down_closed_interval hdown_hi hx hxK (u + 3) le_rfl hx3)
    exact two_disjoint_adj_bags (by omega) (by omega) (by omega) (by omega) hXle hdown_lo h3
  have hS0_hit := must_hit S0 M10 M20 A0 hS0c hM10c hM20c hA0c hS0s hM10s hM20s hA0s hTot4 hu1_not4.1
  have hM10_hit := must_hit M10 S0 M20 A0 hM10c hS0c hM20c hA0c hM10s hS0s hM20s hA0s
    (perm_cons4_12 hTot4) hu1_not4.2.1
  have hM20_hit := must_hit M20 M10 S0 A0 hM20c hM10c hS0c hA0c hM20s hM10s hS0s hA0s
    (perm_cons4_13 hTot4) hu1_not4.2.2.1
  have hA0_hit := must_hit A0 M10 M20 S0 hA0c hM10c hM20c hS0c hA0s hM10s hM20s hS0s
    (perm_cons4_14 hTot4) hu1_not4.2.2.2
  have hcnt2 := hYsum_cnt (u + 2)
  have hle2 := hYcnt_le2 (u + 2) (by omega)
  simp only [show ¬ (u + 2 = u) by omega, show ¬ (u + 2 = u + 1) by omega, ↓reduceIte] at hcnt2
  have hcnt3 := hYsum_cnt (u + 3)
  have hle3 := hYcnt_le2 (u + 3) (by omega)
  simp only [show ¬ (u + 3 = u) by omega, show ¬ (u + 3 = u + 1) by omega,
    show ¬ (u + 3 = u + 2) by omega, ↓reduceIte] at hcnt3
  have hit_pos : ∀ B : Bag, u + 2 ∈ B ∨ u + 3 ∈ B → 1 ≤ B.count (u + 2) + B.count (u + 3) := by
    intro B h; rcases h with h | h <;> have := Multiset.count_pos.mpr h <;> omega
  have p1 := hit_pos S0 hS0_hit
  have p2 := hit_pos M10 hM10_hit
  have p3 := hit_pos M20 hM20_hit
  have p4 := hit_pos A0 hA0_hit
  omega

/-- Helper for Subcase B-I/II: two bags outside `Out(M2)` contradict `two_disjoint_adj_bags`. -/
private lemma subcase_B_two_not_out {n K' c u : ℕ} (hn : 2 ≤ n) (hcK : K' ≤ c) {Y : Bag}
    (hbound : ∀ x ∈ Y, x ≤ K')
    (hmono : ∀ v < K', Y.count (v + 1) ≤ Y.count v)
    (hu2K : u + 2 ≤ K')
    (X1 X2 X3 M2 : Bag)
    (h1c : X1.card = n - 1) (h2c : X2.card = n - 1)
    (h1s : X1.sum + u + 1 = c) (h2s : X2.sum + u + 1 = c)
    (h123 : (u ::ₘ X1) + ((u + 1) ::ₘ X2) + M2 + ((u + 2) ::ₘ X3) = Y)
    (hYcnt_u1 : Y.count (u + 1) = 1)
    (h12 : ∀ v, v + 1 ∈ X1 → v ∉ X2) (h21 : ∀ v, v + 1 ∈ X2 → v ∉ X1)
    (h13 : ∀ v, v + 1 ∈ X1 → v ∉ X3) (h23 : ∀ v, v + 1 ∈ X2 → v ∉ X3)
    (hnoO1 : ∀ w ∈ M2, w + 1 ∉ X1) (hnoO2 : ∀ w ∈ M2, w + 1 ∉ X2) : False := by
  have hmem := mem_decomp4 h123
  have hYcnt_le1 : ∀ w, u + 1 ≤ w → Y.count w ≤ 1 := fun w hw => by
    have := count_le_of_le hmono hbound (u + 1) w hw; omega
  have hcnt : ∀ x, Y.count x =
      (if x = u then 1 else 0) + (if x = u + 1 then 1 else 0) + (if x = u + 2 then 1 else 0) +
      X1.count x + X2.count x + X3.count x + M2.count x := by
    intro x; rw [← h123]; simp only [Multiset.count_add, count_cons_eq]; ring
  have hu1_not : u + 1 ∉ X1 ∧ u + 1 ∉ X2 ∧ u + 1 ∉ X3 ∧ u + 1 ∉ M2 := by
    have h := hcnt (u + 1)
    simp only [show ¬ (u + 1 = u) by omega, show ¬ (u + 1 = u + 2) by omega, ↓reduceIte,
      Nat.zero_add, Nat.add_zero] at h
    exact not_mem_of_count_sum4 (le_of_eq hYcnt_u1) h
  have hu2_not : u + 2 ∉ X1 ∧ u + 2 ∉ X2 ∧ u + 2 ∉ X3 ∧ u + 2 ∉ M2 := by
    have h := hcnt (u + 2)
    simp only [show ¬ (u + 2 = u) by omega, show ¬ (u + 2 = u + 1) by omega, ↓reduceIte,
      Nat.zero_add] at h
    exact not_mem_of_count_sum4 (hYcnt_le1 (u + 2) (by omega)) h
  have hdown1_lo : ∀ w < u, w + 1 ∈ X1 → w ∈ X1 := by
    intro w hwu hw1
    have hwY := count_mono_of_le hmono hbound w (w + 1) (by omega)
      ((hmem _).mpr (Or.inr (Or.inr (Or.inr (Or.inl hw1)))))
    rcases (hmem w).mp hwY with rfl | h | h | h | h | h | h
    · omega
    · omega
    · omega
    · exact h
    · exact (h12 w hw1 h).elim
    · exact (h13 w hw1 h).elim
    · exact (hnoO1 w h hw1).elim
  have hdown1_hi : ∀ w, u + 3 ≤ w → w < K' → w + 1 ∈ X1 → w ∈ X1 := by
    intro w hwu _ hw1
    have hwY := count_mono_of_le hmono hbound w (w + 1) (by omega)
      ((hmem _).mpr (Or.inr (Or.inr (Or.inr (Or.inl hw1)))))
    rcases (hmem w).mp hwY with rfl | h | h | h | h | h | h
    · omega
    · omega
    · omega
    · exact h
    · exact (h12 w hw1 h).elim
    · exact (h13 w hw1 h).elim
    · exact (hnoO1 w h hw1).elim
  have hdown2_lo : ∀ w < u, w + 1 ∈ X2 → w ∈ X2 := by
    intro w hwu hw1
    have hwY := count_mono_of_le hmono hbound w (w + 1) (by omega)
      ((hmem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw1))))))
    rcases (hmem w).mp hwY with rfl | h | h | h | h | h | h
    · omega
    · omega
    · omega
    · exact (h21 w hw1 h).elim
    · exact h
    · exact (h23 w hw1 h).elim
    · exact (hnoO2 w h hw1).elim
  have hdown2_hi : ∀ w, u + 3 ≤ w → w < K' → w + 1 ∈ X2 → w ∈ X2 := by
    intro w hwu _ hw1
    have hwY := count_mono_of_le hmono hbound w (w + 1) (by omega)
      ((hmem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw1))))))
    rcases (hmem w).mp hwY with rfl | h | h | h | h | h | h
    · omega
    · omega
    · omega
    · exact (h21 w hw1 h).elim
    · exact h
    · exact (h23 w hw1 h).elim
    · exact (hnoO2 w h hw1).elim
  by_cases hu3_1 : u + 3 ∈ X1
  · have hu3_not2 : u + 3 ∉ X2 := fun hu3_2 => by
      have h := hcnt (u + 3)
      have hle := hYcnt_le1 (u + 3) (by omega)
      have c1 := Multiset.count_pos.mpr hu3_1
      have c2 := Multiset.count_pos.mpr hu3_2
      omega
    have hX2_le : ∀ x ∈ X2, x ≤ u := fun x hx => by
      by_contra! hxu
      have hx3 : u + 3 ≤ x := by
        have h1 : x ≠ u + 1 := fun h => hu1_not.2.1 (h ▸ hx)
        have h2 : x ≠ u + 2 := fun h => hu2_not.2.1 (h ▸ hx)
        omega
      have hxK : x ≤ K' := hbound x ((hmem x).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))))
      exact hu3_not2 (down_closed_interval hdown2_hi hx hxK (u + 3) le_rfl hx3)
    exact two_disjoint_adj_bags (by omega) (by omega) (by omega) (by omega) hX2_le hdown2_lo h21
  · have hX1_le : ∀ x ∈ X1, x ≤ u := fun x hx => by
      by_contra! hxu
      have hx3 : u + 3 ≤ x := by
        have h1 : x ≠ u + 1 := fun h => hu1_not.1 (h ▸ hx)
        have h2 : x ≠ u + 2 := fun h => hu2_not.1 (h ▸ hx)
        omega
      have hxK : x ≤ K' := hbound x ((hmem x).mpr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
      exact hu3_1 (down_closed_interval hdown1_hi hx hxK (u + 3) le_rfl hx3)
    exact two_disjoint_adj_bags (by omega) (by omega) (by omega) (by omega) hX1_le hdown1_lo h12

/-- Case 1 Subcase B: `u + 1 ∉ M2` yields `Y.count (u + 1) = 1` and `S_3`-symmetry + 2-for-2 swaps. -/
private lemma subcase_B {n K' c u : ℕ} (hn : 2 ≤ n) (hcK : K' ≤ c)
    {Y : Bag} (hK'mem : K' ∈ Y)
    (hbound : ∀ x ∈ Y, x ≤ K')
    (hmono : ∀ v < K', Y.count (v + 1) ≤ Y.count v)
    (best : ∀ X0 X1 X2 X3 : Bag, X0.card = n → X1.card = n → X2.card = n → X3.card = n →
      X0 + X1 + X2 + X3 = Y →
      (c - 1) ^ 2 + c ^ 2 + c ^ 2 + (c + 1) ^ 2 ≤
        X0.sum ^ 2 + X1.sum ^ 2 + X2.sum ^ 2 + X3.sum ^ 2)
    (hu2K : u + 2 ≤ K')
    (S0 M10 A0 M2 : Bag)
    (hS0c : S0.card = n - 1) (hM10c : M10.card = n - 1) (hA0c : A0.card = n - 1) (hM2c : M2.card = n)
    (hS0s : S0.sum + u + 1 = c) (hM10s : M10.sum + u + 1 = c) (hA0s : A0.sum + u + 1 = c)
    (hM2s : M2.sum = c)
    (hTot0 : (u ::ₘ S0) + ((u + 1) ::ₘ M10) + M2 + ((u + 2) ::ₘ A0) = Y)
    (hYcnt_u1 : Y.count (u + 1) = 1) : False := by
  have hcp : 1 ≤ c := by omega
  have hno_pair3 : ∀ (X Y1 Z : Bag),
      X.card = n - 1 → Y1.card = n - 1 → Z.card = n - 1 →
      X.sum + u + 1 = c → Y1.sum + u + 1 = c → Z.sum + u + 1 = c →
      (u ::ₘ X) + ((u + 1) ::ₘ Y1) + M2 + ((u + 2) ::ₘ Z) = Y →
      (∀ w, w + 1 ∈ Z → w ∉ X) ∧ (∀ w, w + 1 ∈ X → w ∉ Z) := by
    intro X Y1 Z hXc hY1c hZc hXs hY1s hZs hXYZ
    refine ⟨fun w hw1Z hwX => quad_no_step hcp best
      (card_cons_n hn hXc) (card_cons_n hn hY1c) hM2c (card_cons_n hn hZc) hXYZ
      (sum_cons_u0 hXs) (sum_cons_u1 hY1s) hM2s (sum_cons_u2 hZs)
      (Multiset.mem_cons_of_mem hw1Z) (Multiset.mem_cons_of_mem hwX),
      fun w hw1X hwZ => quad_no_step2 hcp best
        (card_cons_n hn hXc) (card_cons_n hn hY1c) hM2c (card_cons_n hn hZc) hXYZ
        (sum_cons_u0 hXs) (sum_cons_u1 hY1s) hM2s (sum_cons_u2 hZs) hw1X hwZ⟩
  have ⟨hnoAS, hnoSA⟩ := hno_pair3 S0 M10 A0 hS0c hM10c hA0c hS0s hM10s hA0s hTot0
  have ⟨hnoMS, hnoSM⟩ := hno_pair3 S0 A0 M10 hS0c hA0c hM10c hS0s hA0s hM10s (perm_cons3_23 hTot0)
  have ⟨hnoAM, hnoMA⟩ := hno_pair3 M10 S0 A0 hM10c hS0c hA0c hM10s hS0s hA0s (perm_cons3_12 hTot0)
  by_cases hIn : (∃ v ∈ S0, v + 1 ∈ M2) ∨ (∃ v ∈ M10, v + 1 ∈ M2) ∨ (∃ v ∈ A0, v + 1 ∈ M2)
  · by_cases hOS : ∃ w ∈ M2, w + 1 ∈ S0
    · by_cases hOM : ∃ w ∈ M2, w + 1 ∈ M10
      · rcases hIn with hInS | hInM | hInA
        · exact subcase_B_in_two_out hn hcK hK'mem hbound hmono best hu2K S0 M10 A0 M2
            hS0c hM10c hA0c hM2c hS0s hM10s hA0s hM2s (perm_cons3_23 hTot0)
            hYcnt_u1 hnoSM hnoMS hnoSA hnoAS hnoMA hnoAM hInS hOM (Or.inl hOS)
        · exact subcase_B_in_two_out hn hcK hK'mem hbound hmono best hu2K M10 S0 A0 M2
            hM10c hS0c hA0c hM2c hM10s hS0s hA0s hM2s (perm_cons3_23 (perm_cons3_12 hTot0))
            hYcnt_u1 hnoMS hnoSM hnoMA hnoAM hnoSA hnoAS hInM hOS (Or.inl hOM)
        · exact subcase_B_in_two_out hn hcK hK'mem hbound hmono best hu2K A0 S0 M10 M2
            hA0c hS0c hM10c hM2c hA0s hS0s hM10s hM2s (perm_cons3_13 hTot0)
            hYcnt_u1 hnoAS hnoSA hnoAM hnoMA hnoSM hnoMS hInA hOS (Or.inr hOM)
      · push Not at hOM
        by_cases hOA : ∃ w ∈ M2, w + 1 ∈ A0
        · rcases hIn with hInS | hInM | hInA
          · exact subcase_B_in_two_out hn hcK hK'mem hbound hmono best hu2K S0 A0 M10 M2
              hS0c hA0c hM10c hM2c hS0s hA0s hM10s hM2s hTot0
              hYcnt_u1 hnoSA hnoAS hnoSM hnoMS hnoAM hnoMA hInS hOA (Or.inl hOS)
          · exact subcase_B_in_two_out hn hcK hK'mem hbound hmono best hu2K M10 S0 A0 M2
              hM10c hS0c hA0c hM2c hM10s hS0s hA0s hM2s (perm_cons3_23 (perm_cons3_12 hTot0))
              hYcnt_u1 hnoMS hnoSM hnoMA hnoAM hnoSA hnoAS hInM hOS (Or.inr hOA)
          · exact subcase_B_in_two_out hn hcK hK'mem hbound hmono best hu2K A0 S0 M10 M2
              hA0c hS0c hM10c hM2c hA0s hS0s hM10s hM2s (perm_cons3_13 hTot0)
              hYcnt_u1 hnoAS hnoSA hnoAM hnoMA hnoSM hnoMS hInA hOS (Or.inl hOA)
        · push Not at hOA
          exact subcase_B_two_not_out hn hcK hbound hmono hu2K M10 A0 S0 M2 hM10c hA0c hM10s hA0s
            (perm_cons3_23 (perm_cons3_12 hTot0)) hYcnt_u1 hnoMA hnoAM hnoMS hnoAS hOM hOA
    · push Not at hOS
      by_cases hOM : ∃ w ∈ M2, w + 1 ∈ M10
      · by_cases hOA : ∃ w ∈ M2, w + 1 ∈ A0
        · rcases hIn with hInS | hInM | hInA
          · exact subcase_B_in_two_out hn hcK hK'mem hbound hmono best hu2K S0 M10 A0 M2
              hS0c hM10c hA0c hM2c hS0s hM10s hA0s hM2s (perm_cons3_23 hTot0)
              hYcnt_u1 hnoSM hnoMS hnoSA hnoAS hnoMA hnoAM hInS hOM (Or.inr hOA)
          · exact subcase_B_in_two_out hn hcK hK'mem hbound hmono best hu2K M10 A0 S0 M2
              hM10c hA0c hS0c hM2c hM10s hA0s hS0s hM2s (perm_cons3_12 hTot0)
              hYcnt_u1 hnoMA hnoAM hnoMS hnoSM hnoAS hnoSA hInM hOA (Or.inl hOM)
          · exact subcase_B_in_two_out hn hcK hK'mem hbound hmono best hu2K A0 M10 S0 M2
              hA0c hM10c hS0c hM2c hA0s hM10s hS0s hM2s (perm_cons3_23 (perm_cons3_13 hTot0))
              hYcnt_u1 hnoAM hnoMA hnoAS hnoSA hnoMS hnoSM hInA hOM (Or.inl hOA)
        · push Not at hOA
          exact subcase_B_two_not_out hn hcK hbound hmono hu2K S0 A0 M10 M2 hS0c hA0c hS0s hA0s
            (perm_cons3_23 hTot0) hYcnt_u1 hnoSA hnoAS hnoSM hnoAM hOS hOA
      · push Not at hOM
        exact subcase_B_two_not_out hn hcK hbound hmono hu2K S0 M10 A0 M2 hS0c hM10c hS0s hM10s
          hTot0 hYcnt_u1 hnoSM hnoMS hnoSA hnoMA hOS hOM
  · push Not at hIn
    exact subcase_B_no_in hn hcK hbound hmono hu2K S0 M10 A0 M2
      hS0c hM10c hA0c hM2c hS0s hM10s hA0s hM2s hTot0 hYcnt_u1
      hnoSM hnoMS hnoSA hnoAS hnoMA hnoAM
      (fun v hv1 hv => hIn.1 v hv hv1)
      (fun v hv1 hv => hIn.2.1 v hv hv1)
      (fun v hv1 hv => hIn.2.2 v hv hv1)

/-- Case 1 (`no_quad_spread_chain`): no minimal-energy `(c - 1, c, c, c + 1)` 4-tuple has
a middle bag `M1` bridging both `S → M1` and `M1 → A`. -/
private lemma no_quad_spread_chain {n K' c : ℕ} (hn : 2 ≤ n) (hcK : K' ≤ c)
    {Y : Bag} (hK'mem : K' ∈ Y)
    (hbound : ∀ x ∈ Y, x ≤ K')
    (hmono : ∀ v < K', Y.count (v + 1) ≤ Y.count v)
    (best : ∀ X0 X1 X2 X3 : Bag, X0.card = n → X1.card = n → X2.card = n → X3.card = n →
      X0 + X1 + X2 + X3 = Y →
      (c - 1) ^ 2 + c ^ 2 + c ^ 2 + (c + 1) ^ 2 ≤
        X0.sum ^ 2 + X1.sum ^ 2 + X2.sum ^ 2 + X3.sum ^ 2)
    (S M1 M2 A : Bag)
    (hSc : S.card = n) (hM1c : M1.card = n) (hM2c : M2.card = n) (hAc : A.card = n)
    (hSs : S.sum + 1 = c) (hM1s : M1.sum = c) (hM2s : M2.sum = c) (hAs : A.sum = c + 1)
    (hTot : S + M1 + M2 + A = Y)
    {u v : ℕ} (huS : u ∈ S) (hu1M1 : u + 1 ∈ M1) (hvM1 : v ∈ M1) (hv1A : v + 1 ∈ A) : False := by
  have hcp : 1 ≤ c := by omega
  have hAS : ∀ w, w + 1 ∈ A → w ∉ S := fun w hw1 hw =>
    quad_no_step hcp best hSc hM1c hM2c hAc hTot hSs hM1s hM2s hAs hw1 hw
  obtain ⟨S1, M1', _, hM1'eq, cS1, cM1', sS1, sM1', hSM1⟩ := swap_pair huS hu1M1
  have hv_not_M1' : v ∉ M1' := fun hv' =>
    quad_no_step hcp best (cM1'.trans hM1c) (cS1.trans hSc) hM2c hAc
      (by calc M1' + S1 + M2 + A = (S1 + M1') + M2 + A := by ac_rfl
        _ = (S + M1) + M2 + A := by rw [hSM1]
        _ = S + M1 + M2 + A := by ac_rfl
        _ = Y := hTot)
      (by omega) (by omega) hM2s hAs hv1A hv'
  have hv_not_er : v ∉ M1.erase (u + 1) := fun h =>
    hv_not_M1' (by rw [hM1'eq]; exact Multiset.mem_cons_of_mem h)
  have hveq : v = u + 1 := by
    by_contra hne
    exact hv_not_er ((Multiset.mem_erase_of_ne hne).mpr hvM1)
  subst hveq
  have hM1_cnt1 : M1.count (u + 1) = 1 := by
    have hpos := Multiset.count_pos.mpr hu1M1
    have her := Multiset.count_eq_zero.mpr hv_not_er
    rw [Multiset.count_erase_self] at her
    omega
  have hu1_notA : u + 1 ∉ A := fun h => hAS u h huS
  obtain ⟨M1p, A', hM1peq, _, cM1p, cA', sM1p, sA', hM1A⟩ := swap_pair hu1M1 hv1A
  have hu1_notS : u + 1 ∉ S := fun hu1S =>
    quad_no_step hcp best hSc (cA'.trans hAc) hM2c (cM1p.trans hM1c)
      (by calc S + A' + M2 + M1p = S + (M1p + A') + M2 := by ac_rfl
        _ = S + (M1 + A) + M2 := by rw [hM1A]
        _ = S + M1 + M2 + A := by ac_rfl
        _ = Y := hTot)
      hSs (by omega) hM2s (by omega)
      (by rw [hM1peq]; exact Multiset.mem_cons_self _ _) hu1S
  obtain ⟨S0, hS0⟩ := Multiset.exists_cons_of_mem huS
  obtain ⟨M10, hM10⟩ := Multiset.exists_cons_of_mem hu1M1
  obtain ⟨A0, hA0⟩ := Multiset.exists_cons_of_mem hv1A
  have hS0c : S0.card = n - 1 := by rw [hS0, Multiset.card_cons] at hSc; omega
  have hM10c : M10.card = n - 1 := by rw [hM10, Multiset.card_cons] at hM1c; omega
  have hA0c : A0.card = n - 1 := by rw [hA0, Multiset.card_cons] at hAc; omega
  have hS0s : S0.sum + u + 1 = c := by rw [hS0, Multiset.sum_cons] at hSs; omega
  have hM10s : M10.sum + u + 1 = c := by rw [hM10, Multiset.sum_cons] at hM1s; omega
  have hA0s : A0.sum + u + 1 = c := by rw [hA0, Multiset.sum_cons] at hAs; omega
  have hu2K : u + 2 ≤ K' := hbound (u + 2) (by
    rw [← hTot]; exact Multiset.mem_add.mpr (Or.inr hv1A))
  have hTot0 : (u ::ₘ S0) + ((u + 1) ::ₘ M10) + M2 + ((u + 2) ::ₘ A0) = Y := by
    rwa [← hS0, ← hM10, ← hA0]
  by_cases hu1M2 : u + 1 ∈ M2
  · obtain ⟨S2, M2', _, hM2'eq, cS2, cM2', sS2, sM2', hSM2⟩ := swap_pair huS hu1M2
    have hu1_not_M2' : u + 1 ∉ M2' := fun hm =>
      quad_no_step hcp best (cM2'.trans hM2c) (cS2.trans hSc) hM1c hAc
        (by calc M2' + S2 + M1 + A = (S2 + M2') + M1 + A := by ac_rfl
          _ = (S + M2) + M1 + A := by rw [hSM2]
          _ = S + M1 + M2 + A := by ac_rfl
          _ = Y := hTot)
        (by omega) (by omega) hM1s hAs hv1A hm
    have hM2_cnt1 : M2.count (u + 1) = 1 := by
      have hpos := Multiset.count_pos.mpr hu1M2
      have hnot_er : u + 1 ∉ M2.erase (u + 1) := fun h =>
        hu1_not_M2' (by rw [hM2'eq]; exact Multiset.mem_cons_of_mem h)
      have her := Multiset.count_eq_zero.mpr hnot_er
      rw [Multiset.count_erase_self] at her
      omega
    obtain ⟨M20, hM20⟩ := Multiset.exists_cons_of_mem hu1M2
    have hM20c : M20.card = n - 1 := by rw [hM20, Multiset.card_cons] at hM2c; omega
    have hM20s : M20.sum + u + 1 = c := by rw [hM20, Multiset.sum_cons] at hM2s; omega
    have hTot4 : (u ::ₘ S0) + ((u + 1) ::ₘ M10) + ((u + 1) ::ₘ M20) + ((u + 2) ::ₘ A0) = Y := by
      rwa [← hM20]
    have hYcnt_u1 : Y.count (u + 1) = 2 := by
      rw [← hTot]
      simp only [Multiset.count_add, Multiset.count_eq_zero.mpr hu1_notS,
        Multiset.count_eq_zero.mpr hu1_notA, hM1_cnt1, hM2_cnt1]
    exact subcase_A hn hcK hbound hmono best hu2K S0 M10 M20 A0
      hS0c hM10c hM20c hA0c hS0s hM10s hM20s hA0s hTot4 hYcnt_u1
  · have hYcnt_u1 : Y.count (u + 1) = 1 := by
      rw [← hTot]
      simp only [Multiset.count_add, Multiset.count_eq_zero.mpr hu1_notS,
        Multiset.count_eq_zero.mpr hu1_notA, Multiset.count_eq_zero.mpr hu1M2, hM1_cnt1]
    exact subcase_B hn hcK hK'mem hbound hmono best hu2K S0 M10 A0 M2
      hS0c hM10c hA0c hM2c hS0s hM10s hA0s hM2s hTot0 hYcnt_u1

/-- Case 2 helper: given `u ∈ S, u + 1 ∈ M1`, reduce to `no_quad_spread_chain` or kill the
pure 4-chain `(u, u + 1, u + 2, u + 3)`. -/
private lemma no_quad_spread_from_M1 {n K' c : ℕ} (hn : 2 ≤ n) (hcK : K' ≤ c)
    {Y : Bag} (hK'mem : K' ∈ Y)
    (hbound : ∀ x ∈ Y, x ≤ K')
    (hmono : ∀ v < K', Y.count (v + 1) ≤ Y.count v)
    (best : ∀ X0 X1 X2 X3 : Bag, X0.card = n → X1.card = n → X2.card = n → X3.card = n →
      X0 + X1 + X2 + X3 = Y →
      (c - 1) ^ 2 + c ^ 2 + c ^ 2 + (c + 1) ^ 2 ≤
        X0.sum ^ 2 + X1.sum ^ 2 + X2.sum ^ 2 + X3.sum ^ 2)
    (S M1 M2 A : Bag)
    (hSc : S.card = n) (hM1c : M1.card = n) (hM2c : M2.card = n) (hAc : A.card = n)
    (hSs : S.sum + 1 = c) (hM1s : M1.sum = c) (hM2s : M2.sum = c) (hAs : A.sum = c + 1)
    (hTot : S + M1 + M2 + A = Y)
    {u : ℕ} (huS : u ∈ S) (hu1M1 : u + 1 ∈ M1) : False := by
  have hcp : 1 ≤ c := by omega
  have hAS : ∀ v, v + 1 ∈ A → v ∉ S := fun v hv1 hv =>
    quad_no_step hcp best hSc hM1c hM2c hAc hTot hSs hM1s hM2s hAs hv1 hv
  have hAM1 : ∀ v, v + 1 ∈ A → v ∉ M1 := fun v hv1 hv =>
    no_quad_spread_chain hn hcK hK'mem hbound hmono best S M1 M2 A
      hSc hM1c hM2c hAc hSs hM1s hM2s hAs hTot huS hu1M1 hv hv1
  have hAM2_ex : ∃ z, z ∈ M2 ∧ z + 1 ∈ A := by
    by_contra! hall
    have hno : ∀ v, v + 1 ∈ A → v ∉ S + M1 + M2 := by
      intro v hv hL
      simp only [Multiset.mem_add] at hL
      rcases hL with (hS | h1) | h2
      · exact hAS v hv hS
      · exact hAM1 v hv h1
      · exact hall v h2 hv
    obtain ⟨vm, hvm, hmax⟩ := max_mem_of_card_pos (B := A) (by omega)
    have hge : ∀ w ∈ M2, vm ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by
          rw [← hTot, add_comm (S + M1 + M2) A, Multiset.mem_add] at hx; exact hx)
        (fun x hx => by rw [← hTot, Multiset.mem_add]; exact Or.inr hx)
        hno hvm w hwv (Multiset.mem_add.mpr (Or.inr hw))
    have h1 := sum_le_mul_card hmax
    have h2 := mul_card_le_sum hge
    rw [hAc] at h1; rw [hM2c] at h2; omega
  obtain ⟨z, hzM2, hz1A⟩ := hAM2_ex
  have hM2S : ∀ v, v + 1 ∈ M2 → v ∉ S := fun v hv1 hv =>
    no_quad_spread_chain hn hcK hK'mem hbound hmono best S M2 M1 A
      hSc hM2c hM1c hAc hSs hM2s hM1s hAs
      (by rw [← hTot]; ac_rfl) hv hv1 hzM2 hz1A
  have hM1M2_ex : ∃ w, w ∈ M1 ∧ w + 1 ∈ M2 := by
    by_contra! hall
    have hno : ∀ v, v + 1 ∈ M2 + A → v ∉ S + M1 := by
      intro v hv hL
      simp only [Multiset.mem_add] at hv hL
      rcases hv with h2 | hA
      · rcases hL with hS | h1
        · exact hM2S v h2 hS
        · exact hall v h1 h2
      · rcases hL with hS | h1
        · exact hAS v hA hS
        · exact hAM1 v hA h1
    obtain ⟨vm, hvm, hmax⟩ := max_mem_of_card_pos (B := M2 + A) (by simp [hM2c, hAc]; omega)
    have hge : ∀ w ∈ S + M1, vm ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by
          rw [← hTot] at hx
          simp only [Multiset.mem_add] at hx ⊢
          rcases hx with ((hS | h1) | h2) | hA
          · exact Or.inr (Or.inl hS)
          · exact Or.inr (Or.inr h1)
          · exact Or.inl (Or.inl h2)
          · exact Or.inl (Or.inr hA))
        (fun x hx => by
          rw [← hTot]
          simp only [Multiset.mem_add] at hx ⊢
          rcases hx with h2 | hA
          · exact Or.inl (Or.inr h2)
          · exact Or.inr hA)
        hno hvm w hwv hw
    have h1 := sum_le_mul_card hmax
    have h2 := mul_card_le_sum hge
    simp only [Multiset.sum_add, Multiset.card_add, hSc, hM1c, hM2c, hAc] at h1 h2
    omega
  have hno_er_M1M2 : ∀ w, w ∈ M1.erase (u + 1) → w + 1 ∉ M2 := by
    intro w hw hw1
    obtain ⟨S1, M1', _, hM1'eq, cS1, cM1', sS1, sM1', hSM1⟩ := swap_pair huS hu1M1
    exact no_quad_spread_chain hn hcK hK'mem hbound hmono best M1' M2 S1 A
      (cM1'.trans hM1c) hM2c (cS1.trans hSc) hAc
      (by omega) hM2s (by omega) hAs
      (by calc M1' + M2 + S1 + A = (S1 + M1') + M2 + A := by ac_rfl
        _ = (S + M1) + M2 + A := by rw [hSM1]
        _ = S + M1 + M2 + A := by ac_rfl
        _ = Y := hTot)
      (by rw [hM1'eq]; exact Multiset.mem_cons_of_mem hw) hw1 hzM2 hz1A
  obtain ⟨w, hwM1, hw1M2⟩ := hM1M2_ex
  have hweq : w = u + 1 := by
    by_contra hne
    exact hno_er_M1M2 w ((Multiset.mem_erase_of_ne hne).mpr hwM1) hw1M2
  subst hweq
  have hM1_cnt1 : M1.count (u + 1) = 1 := by
    have hpos := Multiset.count_pos.mpr hu1M1
    have her := Multiset.count_eq_zero.mpr (fun h => hno_er_M1M2 (u + 1) h hw1M2)
    rw [Multiset.count_erase_self] at her
    omega
  have hno_er_M2A : ∀ t, t ∈ M2.erase (u + 2) → t + 1 ∉ A := by
    intro t ht ht1
    have htM2 : t ∈ M2 := Multiset.mem_of_mem_erase ht
    obtain ⟨M2p, A', hM2peq, _, cM2p, cA', sM2p, sA', hM2A⟩ := swap_pair htM2 ht1
    have hu2M2p : u + 2 ∈ M2p := by
      rw [hM2peq]
      exact Multiset.mem_cons_of_mem (mem_erase_symm hw1M2 ht)
    exact no_quad_spread_chain hn hcK hK'mem hbound hmono best S M1 A' M2p
      hSc hM1c (cA'.trans hAc) (cM2p.trans hM2c)
      hSs hM1s (by omega) (by omega)
      (by calc S + M1 + A' + M2p = S + M1 + (M2p + A') := by ac_rfl
        _ = S + M1 + (M2 + A) := by rw [hM2A]
        _ = S + M1 + M2 + A := by ac_rfl
        _ = Y := hTot)
      huS hu1M1 hu1M1 hu2M2p
  have hzeq : z = u + 2 := by
    by_contra hne
    exact hno_er_M2A z ((Multiset.mem_erase_of_ne hne).mpr hzM2) hz1A
  subst hzeq
  have hu1_notS : u + 1 ∉ S := hM2S (u + 1) hw1M2
  have hu1_notM2 : u + 1 ∉ M2 := fun h => hM2S u h huS
  have hu1_notA : u + 1 ∉ A := fun h => hAS u h huS
  have hYcnt_u1 : Y.count (u + 1) = 1 := by
    rw [← hTot]
    simp only [Multiset.count_add, Multiset.count_eq_zero.mpr hu1_notS,
      Multiset.count_eq_zero.mpr hu1_notM2, Multiset.count_eq_zero.mpr hu1_notA, hM1_cnt1]
  have hYcnt_le1 : ∀ t, u + 1 ≤ t → Y.count t ≤ 1 := fun t ht => by
    have := count_le_of_le hmono hbound (u + 1) t ht; omega
  obtain ⟨M20, hM20⟩ := Multiset.exists_cons_of_mem hw1M2
  obtain ⟨A0, hA0⟩ := Multiset.exists_cons_of_mem hz1A
  have hM20c : M20.card = n - 1 := by rw [hM20, Multiset.card_cons] at hM2c; omega
  have hA0c : A0.card = n - 1 := by rw [hA0, Multiset.card_cons] at hAc; omega
  have hM20s : M20.sum + u + 2 = c := by rw [hM20, Multiset.sum_cons] at hM2s; omega
  have hA0s : A0.sum + u + 2 = c := by rw [hA0, Multiset.sum_cons] at hAs; omega
  have hu3K : u + 3 ≤ K' := hbound (u + 3) (by
    rw [← hTot]; exact Multiset.mem_add.mpr (Or.inr hz1A))
  have hTot0 : S + M1 + ((u + 2) ::ₘ M20) + ((u + 3) ::ₘ A0) = Y := by
    rwa [← hM20, ← hA0]
  have hYsum_cnt : ∀ x, Y.count x =
      (if x = u + 2 then 1 else 0) + (if x = u + 3 then 1 else 0) +
      S.count x + M1.count x + M20.count x + A0.count x := by
    intro x; rw [← hTot0]; simp only [Multiset.count_add, count_cons_eq]; ring
  have hu1_not0 : u + 1 ∉ M20 ∧ u + 1 ∉ A0 := by
    refine ⟨fun h => hu1_notM2 (by rw [hM20]; exact Multiset.mem_cons_of_mem h),
      fun h => hu1_notA (by rw [hA0]; exact Multiset.mem_cons_of_mem h)⟩
  have hu2_not0 : u + 2 ∉ M20 ∧ u + 2 ∉ A0 := by
    have h := hYsum_cnt (u + 2)
    simp only [show ¬ (u + 2 = u + 3) by omega, ↓reduceIte, Nat.add_zero] at h
    have h4 := not_mem_of_count_sum4 (hYcnt_le1 (u + 2) (by omega)) h
    exact ⟨h4.2.2.1, h4.2.2.2⟩
  have hu3_not0 : u + 3 ∉ M20 ∧ u + 3 ∉ A0 := by
    have h := hYsum_cnt (u + 3)
    simp only [show ¬ (u + 3 = u + 2) by omega, ↓reduceIte, Nat.zero_add] at h
    have h4 := not_mem_of_count_sum4 (hYcnt_le1 (u + 3) (by omega)) h
    exact ⟨h4.2.2.1, h4.2.2.2⟩
  have hno_A0_M20 : ∀ t, t + 1 ∈ A0 → t ∉ M20 := fun t ht1 ht =>
    hno_er_M2A t (by rw [hM20, Multiset.erase_cons_head]; exact ht)
      (by rw [hA0]; exact Multiset.mem_cons_of_mem ht1)
  have hno_M20_A0 : ∀ t, t + 1 ∈ M20 → t ∉ A0 := by
    intro t ht1 ht
    obtain ⟨M2p, A', hM2peq, hA'eq, cM2p, cA', sM2p, sA', hM2A⟩ := swap_pair hw1M2 hz1A
    have htA' : t ∈ A' := by
      rw [hA'eq, hA0, Multiset.erase_cons_head]; exact Multiset.mem_cons_of_mem ht
    have ht1M2p : t + 1 ∈ M2p := by
      rw [hM2peq, hM20, Multiset.erase_cons_head]; exact Multiset.mem_cons_of_mem ht1
    obtain ⟨A'', M2'', hA''eq, _, cA'', cM2'', sA'', sM2'', hAM2'⟩ := swap_pair htA' ht1M2p
    have hu2A'' : u + 2 ∈ A'' := by
      rw [hA''eq]
      apply Multiset.mem_cons_of_mem
      have hne : u + 2 ≠ t := fun h => hu2_not0.2 (h ▸ ht)
      exact (Multiset.mem_erase_of_ne hne).mpr (by rw [hA'eq]; exact Multiset.mem_cons_self _ _)
    exact no_quad_spread_chain hn hcK hK'mem hbound hmono best S M1 M2'' A''
      hSc hM1c (cM2''.trans (cM2p.trans hM2c)) (cA''.trans (cA'.trans hAc))
      hSs hM1s (by omega) (by omega)
      (by calc S + M1 + M2'' + A'' = S + M1 + (A'' + M2'') := by ac_rfl
        _ = S + M1 + (A' + M2p) := by rw [hAM2']
        _ = S + M1 + (M2p + A') := by ac_rfl
        _ = S + M1 + (M2 + A) := by rw [hM2A]
        _ = S + M1 + M2 + A := by ac_rfl
        _ = Y := hTot)
      huS hu1M1 hu1M1 hu2A''
  have hno_M20_M1 : ∀ t, t + 1 ∈ M20 → t ∉ M1 := by
    intro t ht1 ht
    have hne : t ≠ u + 1 := fun h => by subst h; exact hu2_not0.1 ht1
    exact hno_er_M1M2 t ((Multiset.mem_erase_of_ne hne).mpr ht)
      (by rw [hM20]; exact Multiset.mem_cons_of_mem ht1)
  have hmemY : ∀ x, x ∈ Y ↔ x ∈ S ∨ x ∈ M1 ∨ x = u + 2 ∨ x ∈ M20 ∨ x = u + 3 ∨ x ∈ A0 := by
    intro x; rw [← hTot0]; simp only [Multiset.mem_add, Multiset.mem_cons]
    constructor
    · rintro (((h | h) | (rfl | h)) | (rfl | h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · rintro (h | h | rfl | h | rfl | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
  have hA0_down_lo : ∀ t < u, t + 1 ∈ A0 → t ∈ A0 := by
    intro t htu ht1
    have htY := count_mono_of_le hmono hbound t (t + 1) (by omega)
      ((hmemY _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht1))))))
    rcases (hmemY t).mp htY with h | h | h | h | h | h
    · exact (hAS t (by rw [hA0]; exact Multiset.mem_cons_of_mem ht1) h).elim
    · exact (hAM1 t (by rw [hA0]; exact Multiset.mem_cons_of_mem ht1) h).elim
    · omega
    · exact (hno_A0_M20 t ht1 h).elim
    · omega
    · exact h
  have hA0_down_hi : ∀ t, u + 4 ≤ t → t < K' → t + 1 ∈ A0 → t ∈ A0 := by
    intro t htu _ ht1
    have htY := count_mono_of_le hmono hbound t (t + 1) (by omega)
      ((hmemY _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht1))))))
    rcases (hmemY t).mp htY with h | h | h | h | h | h
    · exact (hAS t (by rw [hA0]; exact Multiset.mem_cons_of_mem ht1) h).elim
    · exact (hAM1 t (by rw [hA0]; exact Multiset.mem_cons_of_mem ht1) h).elim
    · omega
    · exact (hno_A0_M20 t ht1 h).elim
    · omega
    · exact h
  have hM20_down_lo : ∀ t < u, t + 1 ∈ M20 → t ∈ M20 := by
    intro t htu ht1
    have htY := count_mono_of_le hmono hbound t (t + 1) (by omega)
      ((hmemY _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ht1)))))
    rcases (hmemY t).mp htY with h | h | h | h | h | h
    · exact (hM2S t (by rw [hM20]; exact Multiset.mem_cons_of_mem ht1) h).elim
    · exact (hno_M20_M1 t ht1 h).elim
    · omega
    · exact h
    · omega
    · exact (hno_M20_A0 t ht1 h).elim
  have hM20_down_hi : ∀ t, u + 4 ≤ t → t < K' → t + 1 ∈ M20 → t ∈ M20 := by
    intro t htu _ ht1
    have htY := count_mono_of_le hmono hbound t (t + 1) (by omega)
      ((hmemY _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ht1)))))
    rcases (hmemY t).mp htY with h | h | h | h | h | h
    · exact (hM2S t (by rw [hM20]; exact Multiset.mem_cons_of_mem ht1) h).elim
    · exact (hno_M20_M1 t ht1 h).elim
    · omega
    · exact h
    · omega
    · exact (hno_M20_A0 t ht1 h).elim
  by_cases hu4A : u + 4 ∈ A0
  · have hu4_notM20 : u + 4 ∉ M20 := fun hu4M => by
      have h := hYsum_cnt (u + 4)
      have hle := hYcnt_le1 (u + 4) (by omega)
      have cA := Multiset.count_pos.mpr hu4A
      have cM := Multiset.count_pos.mpr hu4M
      omega
    have hM20_le : ∀ x ∈ M20, x ≤ u := fun x hx => by
      by_contra! hxu
      have hx4 : u + 4 ≤ x := by
        have h1 : x ≠ u + 1 := fun h => hu1_not0.1 (h ▸ hx)
        have h2 : x ≠ u + 2 := fun h => hu2_not0.1 (h ▸ hx)
        have h3 : x ≠ u + 3 := fun h => hu3_not0.1 (h ▸ hx)
        omega
      have hxK : x ≤ K' := hbound x ((hmemY x).mpr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
      exact hu4_notM20 (down_closed_interval hM20_down_hi hx hxK (u + 4) le_rfl hx4)
    exact two_disjoint_adj_bags (by omega) (by omega) (by omega) (by omega)
      hM20_le hM20_down_lo hno_M20_A0
  · have hA0_le : ∀ x ∈ A0, x ≤ u := fun x hx => by
      by_contra! hxu
      have hx4 : u + 4 ≤ x := by
        have h1 : x ≠ u + 1 := fun h => hu1_not0.2 (h ▸ hx)
        have h2 : x ≠ u + 2 := fun h => hu2_not0.2 (h ▸ hx)
        have h3 : x ≠ u + 3 := fun h => hu3_not0.2 (h ▸ hx)
        omega
      have hxK : x ≤ K' := hbound x ((hmemY x).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))))
      exact hu4A (down_closed_interval hA0_down_hi hx hxK (u + 4) le_rfl hx4)
    exact two_disjoint_adj_bags (by omega) (by omega) (by omega) (by omega)
      hA0_le hA0_down_lo hno_A0_M20

/-- `m = 4` core contradiction: no minimal-energy 4-tuple `(S, M1, M2, A)` can have sums
`(c - 1, c, c, c + 1)`. -/
private lemma no_quad_spread {n K' c : ℕ} (hn : 2 ≤ n) (hcK : K' ≤ c)
    {Y : Bag} (hK'mem : K' ∈ Y)
    (hbound : ∀ x ∈ Y, x ≤ K')
    (hmono : ∀ v < K', Y.count (v + 1) ≤ Y.count v)
    (best : ∀ X0 X1 X2 X3 : Bag, X0.card = n → X1.card = n → X2.card = n → X3.card = n →
      X0 + X1 + X2 + X3 = Y →
      (c - 1) ^ 2 + c ^ 2 + c ^ 2 + (c + 1) ^ 2 ≤
        X0.sum ^ 2 + X1.sum ^ 2 + X2.sum ^ 2 + X3.sum ^ 2)
    (S M1 M2 A : Bag)
    (hSc : S.card = n) (hM1c : M1.card = n) (hM2c : M2.card = n) (hAc : A.card = n)
    (hSs : S.sum + 1 = c) (hM1s : M1.sum = c) (hM2s : M2.sum = c) (hAs : A.sum = c + 1)
    (hTot : S + M1 + M2 + A = Y) : False := by
  have hcp : 1 ≤ c := by omega
  have hAS : ∀ v, v + 1 ∈ A → v ∉ S := fun v hv1 hv =>
    quad_no_step hcp best hSc hM1c hM2c hAc hTot hSs hM1s hM2s hAs hv1 hv
  have hMS_ex : ∃ u, u ∈ S ∧ (u + 1 ∈ M1 ∨ u + 1 ∈ M2) := by
    by_contra! hall
    have hno : ∀ v, v + 1 ∈ M1 + M2 + A → v ∉ S := by
      intro v hv hS
      simp only [Multiset.mem_add] at hv
      rcases hv with (h1 | h2) | hA
      · exact (hall v hS).1 h1
      · exact (hall v hS).2 h2
      · exact hAS v hA hS
    obtain ⟨vm, hvm, hmax⟩ := max_mem_of_card_pos (B := M1 + M2 + A) (by simp [hM1c, hM2c, hAc]; omega)
    have hSge : ∀ w ∈ S, vm ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by
          rw [← hTot] at hx
          simp only [Multiset.mem_add] at hx ⊢
          rcases hx with ((hS | h1) | h2) | hA
          · exact Or.inr hS
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inl (Or.inl (Or.inr h2))
          · exact Or.inl (Or.inr hA))
        (fun x hx => by
          rw [← hTot]
          simp only [Multiset.mem_add] at hx ⊢
          rcases hx with (h1 | h2) | hA
          · exact Or.inl (Or.inl (Or.inr h1))
          · exact Or.inl (Or.inr h2)
          · exact Or.inr hA)
        hno hvm w hwv hw
    have h1 := mul_card_le_sum hSge
    rw [hSc] at h1
    simp only [Multiset.mem_add] at hvm
    rcases hvm with (h1m | h2m) | hAm
    · have h2 := sum_le_mul_card (B := M1) (fun x hx => hmax x (by simp [hx]))
      rw [hM1c] at h2; omega
    · have h2 := sum_le_mul_card (B := M2) (fun x hx => hmax x (by simp [hx]))
      rw [hM2c] at h2; omega
    · have h2 := sum_le_mul_card (B := A) (fun x hx => hmax x (by simp [hx]))
      rw [hAc] at h2; omega
  obtain ⟨u, huS, h1 | h2⟩ := hMS_ex
  · exact no_quad_spread_from_M1 hn hcK hK'mem hbound hmono best S M1 M2 A
      hSc hM1c hM2c hAc hSs hM1s hM2s hAs hTot huS h1
  · exact no_quad_spread_from_M1 hn hcK hK'mem hbound hmono best S M2 M1 A
      hSc hM2c hM1c hAc hSs hM2s hM1s hAs
      (by rw [← hTot]; ac_rfl) huS h2

/-- Sort 4 bags into nondecreasing sum order, preserving cardinality, multiset sum, and energy. -/
private lemma sort_four {n : ℕ} {Y : Bag} (A0 A1 A2 A3 : Bag)
    (h0c : A0.card = n) (h1c : A1.card = n) (h2c : A2.card = n) (h3c : A3.card = n)
    (hTot : A0 + A1 + A2 + A3 = Y) :
    ∃ B0 B1 B2 B3 : Bag,
      B0.card = n ∧ B1.card = n ∧ B2.card = n ∧ B3.card = n ∧
      B0 + B1 + B2 + B3 = Y ∧
      B0.sum ≤ B1.sum ∧ B1.sum ≤ B2.sum ∧ B2.sum ≤ B3.sum ∧
      B0.sum ^ 2 + B1.sum ^ 2 + B2.sum ^ 2 + B3.sum ^ 2 =
        A0.sum ^ 2 + A1.sum ^ 2 + A2.sum ^ 2 + A3.sum ^ 2 := by
  have h3 : ∃ C0 C1 C2 : Bag,
      C0.card = n ∧ C1.card = n ∧ C2.card = n ∧
      C0 + C1 + C2 = A0 + A1 + A2 ∧
      C0.sum ≤ C1.sum ∧ C1.sum ≤ C2.sum ∧
      C0.sum ^ 2 + C1.sum ^ 2 + C2.sum ^ 2 = A0.sum ^ 2 + A1.sum ^ 2 + A2.sum ^ 2 := by
    rcases le_total A0.sum A1.sum with h01 | h10
    · rcases le_total A1.sum A2.sum with h12 | h21
      · exact ⟨A0, A1, A2, h0c, h1c, h2c, rfl, h01, h12, rfl⟩
      · rcases le_total A0.sum A2.sum with h02 | h20
        · exact ⟨A0, A2, A1, h0c, h2c, h1c, by ac_rfl, h02, h21, by ring⟩
        · exact ⟨A2, A0, A1, h2c, h0c, h1c, by ac_rfl, h20, h01, by ring⟩
    · rcases le_total A0.sum A2.sum with h02 | h20
      · exact ⟨A1, A0, A2, h1c, h0c, h2c, by ac_rfl, h10, h02, by ring⟩
      · rcases le_total A1.sum A2.sum with h12 | h21
        · exact ⟨A1, A2, A0, h1c, h2c, h0c, by ac_rfl, h12, h20, by ring⟩
        · exact ⟨A2, A1, A0, h2c, h1c, h0c, by ac_rfl, h21, h10, by ring⟩
  obtain ⟨C0, C1, C2, c0, c1, c2, hCtot, s01, s12, hCsq⟩ := h3
  have hY' : C0 + C1 + C2 + A3 = Y := by rw [hCtot, hTot]
  rcases le_total C2.sum A3.sum with h23 | h32
  · exact ⟨C0, C1, C2, A3, c0, c1, c2, h3c, hY', s01, s12, h23, by linarith⟩
  · rcases le_total C1.sum A3.sum with h13 | h31
    · exact ⟨C0, C1, A3, C2, c0, c1, h3c, c2, by rw [← hY']; ac_rfl, s01, h13, h32, by linarith⟩
    · rcases le_total C0.sum A3.sum with h03 | h30
      · exact ⟨C0, A3, C1, C2, c0, h3c, c1, c2, by rw [← hY']; ac_rfl, h03, h31, s12, by linarith⟩
      · exact ⟨A3, C0, C1, C2, h3c, c0, c1, c2, by rw [← hY']; ac_rfl, h30, s01, s12, by linarith⟩

/-- Unconditional Denewade 2.27 for `m = 4` (all `n ≥ 2`, `K ≥ 1`, `c ≥ K`,
and arbitrary nonincreasing count vectors). -/
private theorem blocks_four :
    ∀ n K c : ℕ, 2 ≤ n → 1 ≤ K → K ≤ c →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ range (K + 1), y v = n * 4 → ∑ v ∈ range (K + 1), v * y v = c * 4 →
      ∃ B : Fin 4 → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i = countMultiset K y := by
  intro n K c hn hK hcK y hy mass wt
  let Y := countMultiset K y
  have hYeq : Y = countMultiset K y := rfl
  have hYcard : Y.card = n * 4 := by rw [hYeq, card_countMultiset, mass]
  have hYsum : Y.sum = c * 4 := by rw [hYeq, sum_countMultiset, wt]
  have hbound : ∀ x ∈ Y, x ≤ K := fun x hx => mem_countMultiset_le (hYeq ▸ hx)
  have hmono : ∀ v < K, Y.count (v + 1) ≤ Y.count v := by
    intro v hv
    rw [hYeq, count_countMultiset, count_countMultiset, if_pos (by omega), if_pos (by omega)]
    exact hy v hv
  obtain ⟨K', hK'mem, hbound'⟩ := max_mem_of_card_pos (B := Y) (by omega)
  have hK'le : K' ≤ K := hbound K' hK'mem
  have hcK' : K' ≤ c := le_trans hK'le hcK
  have hmono' : ∀ v < K', Y.count (v + 1) ≤ Y.count v := fun v hv => hmono v (by omega)
  classical
  let P (e : ℕ) := ∃ A0 A1 A2 A3 : Bag,
    A0.card = n ∧ A1.card = n ∧ A2.card = n ∧ A3.card = n ∧
    A0 + A1 + A2 + A3 = Y ∧ A0.sum ^ 2 + A1.sum ^ 2 + A2.sum ^ 2 + A3.sum ^ 2 = e
  have ex : ∃ e, P e := by
    obtain ⟨F, hF, eF⟩ := deal Y hYcard
    refine ⟨_, F 0, F 1, F 2, F 3, hF 0, hF 1, hF 2, hF 3, ?_, rfl⟩
    simpa [Fin.sum_univ_four, add_assoc] using eF
  obtain ⟨A0, A1, A2, A3, hA0c, hA1c, hA2c, hA3c, hAtot, hE⟩ := Nat.find_spec ex
  have best : ∀ X0 X1 X2 X3 : Bag, X0.card = n → X1.card = n → X2.card = n → X3.card = n →
      X0 + X1 + X2 + X3 = Y →
      A0.sum ^ 2 + A1.sum ^ 2 + A2.sum ^ 2 + A3.sum ^ 2 ≤
        X0.sum ^ 2 + X1.sum ^ 2 + X2.sum ^ 2 + X3.sum ^ 2 := by
    intro X0 X1 X2 X3 h0 h1 h2 h3 h4
    rw [hE]
    exact Nat.find_min' ex ⟨X0, X1, X2, X3, h0, h1, h2, h3, h4, rfl⟩
  obtain ⟨B0, B1, B2, B3, h0c, h1c, h2c, h3c, hBtot, h01, h12, h23, hBsq⟩ :=
    sort_four A0 A1 A2 A3 hA0c hA1c hA2c hA3c hAtot
  have hBbest : ∀ X0 X1 X2 X3 : Bag, X0.card = n → X1.card = n → X2.card = n → X3.card = n →
      X0 + X1 + X2 + X3 = Y →
      B0.sum ^ 2 + B1.sum ^ 2 + B2.sum ^ 2 + B3.sum ^ 2 ≤
        X0.sum ^ 2 + X1.sum ^ 2 + X2.sum ^ 2 + X3.sum ^ 2 := by
    intro X0 X1 X2 X3 h0 h1 h2 h3 h4
    rw [hBsq]; exact best X0 X1 X2 X3 h0 h1 h2 h3 h4
  have hBsum : B0.sum + B1.sum + B2.sum + B3.sum = c * 4 := by
    have := congrArg Multiset.sum hBtot
    simpa [Multiset.sum_add, hYsum] using this
  have pair_no_gap : ∀ (L H O1 O2 : Bag),
      L.card = n → H.card = n → O1.card = n → O2.card = n →
      L + H + O1 + O2 = Y → L.sum + 2 ≤ H.sum →
      L.sum ^ 2 + H.sum ^ 2 + O1.sum ^ 2 + O2.sum ^ 2 =
        B0.sum ^ 2 + B1.sum ^ 2 + B2.sum ^ 2 + B3.sum ^ 2 →
      ∀ v, v + 1 ∈ H → v ∉ L := by
    intro L H O1 O2 hLc hHc h1 h2 htot hgap hsq v hv hw
    obtain ⟨L', H', _, _, cL, cH, sL, sH, hLH⟩ := swap_pair hw hv
    have hb := hBbest L' H' O1 O2 (cL.trans hLc) (cH.trans hHc) h1 h2 (by rw [hLH, htot])
    have hHs : H.sum = H'.sum + 1 := by omega
    rw [← hsq, sL, hHs] at hb
    have hlt := sq_swap_lt_four (a := L.sum) (b := H'.sum) (by omega)
    linarith
  have hg1 : B1.sum ≤ B0.sum + 1 := by
    by_contra! hgap
    have hno : ∀ v, v + 1 ∈ B1 + B2 + B3 → v ∉ B0 := by
      intro v hv hw
      simp only [Multiset.mem_add] at hv
      rcases hv with (h1 | h2) | h3
      · exact pair_no_gap B0 B1 B2 B3 h0c h1c h2c h3c hBtot (by omega) rfl v h1 hw
      · exact pair_no_gap B0 B2 B1 B3 h0c h2c h1c h3c (by rw [← hBtot]; ac_rfl)
          (by omega) (by ring) v h2 hw
      · exact pair_no_gap B0 B3 B1 B2 h0c h3c h1c h2c (by rw [← hBtot]; ac_rfl)
          (by omega) (by ring) v h3 hw
    obtain ⟨vm, hvm, hmax⟩ := max_mem_of_card_pos (B := B1 + B2 + B3) (by simp [h1c, h2c, h3c]; omega)
    have hge : ∀ w ∈ B0, vm ≤ w := fun w hw => by
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by
          rw [← hBtot] at hx
          simp only [Multiset.mem_add] at hx ⊢
          rcases hx with ((h0 | h1) | h2) | h3
          · exact Or.inr h0
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inl (Or.inl (Or.inr h2))
          · exact Or.inl (Or.inr h3))
        (fun x hx => by
          rw [← hBtot]
          simp only [Multiset.mem_add] at hx ⊢
          rcases hx with (h1 | h2) | h3
          · exact Or.inl (Or.inl (Or.inr h1))
          · exact Or.inl (Or.inr h2)
          · exact Or.inr h3)
        hno hvm w hwv hw
    have h1 := mul_card_le_sum hge; rw [h0c] at h1
    simp only [Multiset.mem_add] at hvm
    rcases hvm with (h | h) | h
    · have h2 := sum_le_mul_card (B := B1) (fun x hx => hmax x (by simp [hx]))
      rw [h1c] at h2; omega
    · have h2 := sum_le_mul_card (B := B2) (fun x hx => hmax x (by simp [hx]))
      rw [h2c] at h2; omega
    · have h2 := sum_le_mul_card (B := B3) (fun x hx => hmax x (by simp [hx]))
      rw [h3c] at h2; omega
  have hg2 : B2.sum ≤ B1.sum + 1 := by
    by_contra! hgap
    have hno : ∀ v, v + 1 ∈ B2 + B3 → v ∉ B0 + B1 := by
      intro v hv hw
      simp only [Multiset.mem_add] at hv hw
      rcases hv with h2 | h3
      · rcases hw with h0 | h1
        · exact pair_no_gap B0 B2 B1 B3 h0c h2c h1c h3c (by rw [← hBtot]; ac_rfl)
            (by omega) (by ring) v h2 h0
        · exact pair_no_gap B1 B2 B0 B3 h1c h2c h0c h3c (by rw [← hBtot]; ac_rfl)
            (by omega) (by ring) v h2 h1
      · rcases hw with h0 | h1
        · exact pair_no_gap B0 B3 B1 B2 h0c h3c h1c h2c (by rw [← hBtot]; ac_rfl)
            (by omega) (by ring) v h3 h0
        · exact pair_no_gap B1 B3 B0 B2 h1c h3c h0c h2c (by rw [← hBtot]; ac_rfl)
            (by omega) (by ring) v h3 h1
    obtain ⟨vm, hvm, hmax⟩ := max_mem_of_card_pos (B := B2 + B3) (by simp [h2c, h3c]; omega)
    have hge : ∀ w ∈ B0 + B1, vm ≤ w := fun w hw => by
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by
          rw [← hBtot] at hx
          simp only [Multiset.mem_add] at hx ⊢
          rcases hx with ((h0 | h1) | h2) | h3
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr h1)
          · exact Or.inl (Or.inl h2)
          · exact Or.inl (Or.inr h3))
        (fun x hx => by
          rw [← hBtot]
          simp only [Multiset.mem_add] at hx ⊢
          rcases hx with h2 | h3
          · exact Or.inl (Or.inr h2)
          · exact Or.inr h3)
        hno hvm w hwv hw
    have h1 := sum_le_mul_card hmax
    have h2 := mul_card_le_sum hge
    simp only [Multiset.sum_add, Multiset.card_add, h0c, h1c, h2c, h3c] at h1 h2
    omega
  have hg3 : B3.sum ≤ B2.sum + 1 := by
    by_contra! hgap
    have hno : ∀ v, v + 1 ∈ B3 → v ∉ B0 + B1 + B2 := by
      intro v hv hw
      simp only [Multiset.mem_add] at hw
      rcases hw with (h0 | h1) | h2
      · exact pair_no_gap B0 B3 B1 B2 h0c h3c h1c h2c (by rw [← hBtot]; ac_rfl)
          (by omega) (by ring) v hv h0
      · exact pair_no_gap B1 B3 B0 B2 h1c h3c h0c h2c (by rw [← hBtot]; ac_rfl)
          (by omega) (by ring) v hv h1
      · exact pair_no_gap B2 B3 B0 B1 h2c h3c h0c h1c (by rw [← hBtot]; ac_rfl)
          (by omega) (by ring) v hv h2
    obtain ⟨vm, hvm, hmax⟩ := max_mem_of_card_pos (B := B3) (by omega)
    have hge : ∀ w ∈ B2, vm ≤ w := fun w hw => by
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by
          rw [← hBtot, add_comm (B0 + B1 + B2) B3, Multiset.mem_add] at hx; exact hx)
        (fun x hx => by rw [← hBtot, Multiset.mem_add]; exact Or.inr hx)
        hno hvm w hwv (Multiset.mem_add.mpr (Or.inr hw))
    have h1 := sum_le_mul_card hmax
    have h2 := mul_card_le_sum hge
    rw [h3c] at h1; rw [h2c] at h2; omega
  by_cases heq : B0.sum = c ∧ B1.sum = c ∧ B2.sum = c ∧ B3.sum = c
  · refine ⟨![B0, B1, B2, B3], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨h0c, fun x hx => hbound x (by rw [← hBtot]; simp only [Multiset.mem_add]; exact Or.inl (Or.inl (Or.inl (by simpa using hx)))), heq.1⟩
      · exact ⟨h1c, fun x hx => hbound x (by rw [← hBtot]; simp only [Multiset.mem_add]; exact Or.inl (Or.inl (Or.inr (by simpa using hx)))), heq.2.1⟩
      · exact ⟨h2c, fun x hx => hbound x (by rw [← hBtot]; simp only [Multiset.mem_add]; exact Or.inl (Or.inr (by simpa using hx))), heq.2.2.1⟩
      · exact ⟨h3c, fun x hx => hbound x (by rw [← hBtot]; simp only [Multiset.mem_add]; exact Or.inr (by simpa using hx)), heq.2.2.2⟩
    · simpa [Fin.sum_univ_four, add_assoc] using hBtot
  · have hsp : B0.sum + 1 = c ∧ B1.sum = c ∧ B2.sum = c ∧ B3.sum = c + 1 := by omega
    have hbb : ∀ X0 X1 X2 X3 : Bag, X0.card = n → X1.card = n → X2.card = n → X3.card = n →
        X0 + X1 + X2 + X3 = Y →
        (c - 1) ^ 2 + c ^ 2 + c ^ 2 + (c + 1) ^ 2 ≤
          X0.sum ^ 2 + X1.sum ^ 2 + X2.sum ^ 2 + X3.sum ^ 2 := by
      intro X0 X1 X2 X3 h0 h1 h2 h3 h4
      have := hBbest X0 X1 X2 X3 h0 h1 h2 h3 h4
      have hb0 : B0.sum = c - 1 := by omega
      rwa [hb0, hsp.2.1, hsp.2.2.1, hsp.2.2.2] at this
    exact (no_quad_spread hn hcK' hK'mem hbound' hmono' hbb B0 B1 B2 B3
      h0c h1c h2c h3c hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2 hBtot).elim

/-- Unconditional Denewade 2.27 for all `1 ≤ m ≤ 4` (all `n ≥ 2`, `K ≥ 1`, `c ≥ K`,
and arbitrary nonincreasing count vectors). -/
private theorem blocks_le_four :
    ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → m ≤ 4 → K ≤ c →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ range (K + 1), y v = n * m → ∑ v ∈ range (K + 1), v * y v = c * m →
      ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i = countMultiset K y := by
  intro n K m c hn hK hm hm4 hcK y hy mass wt
  interval_cases m
  · exact blocks_one n K c (by omega) hK hcK y mass wt
  · exact blocks_two n K c hn hK hcK y hy mass wt
  · exact blocks_three n K c hn hK hcK y hy mass wt
  · exact blocks_four n K c hn hK hcK y hy mass wt


private lemma two_mul_c_le_K_mul_n {n K m c : ℕ} (hm : 1 ≤ m) (y : ℕ → ℕ)
    (hy : ∀ v, v < K → y (v + 1) ≤ y v)
    (mass : ∑ v ∈ range (K + 1), y v = n * m)
    (wt : ∑ v ∈ range (K + 1), v * y v = c * m) :
    2 * c ≤ K * n := by
  have down : ∀ i j, i ≤ j → j ≤ K → y j ≤ y i := by
    intro i j hij hjK
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hy j (by omega)).trans (ih (by omega))
  have hterm : ∀ v ∈ range (K + 1),
      2 * (v * y v + (K - v) * y (K - v)) ≤ K * (y v + y (K - v)) := by
    intro v hv
    have hvK : v ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hv)
    rcases le_or_gt v (K - v) with h | h
    · have hmono := down v (K - v) h (by omega)
      have hmul := Nat.mul_le_mul_left (K - 2 * v) hmono
      zify [hvK, (show 2 * v ≤ K by omega)] at hmul ⊢
      linarith
    · have hmono := down (K - v) v (by omega) hvK
      have hmul := Nat.mul_le_mul_left (2 * v - K) hmono
      zify [hvK, (show K ≤ 2 * v by omega)] at hmul ⊢
      linarith
  have hsum := Finset.sum_le_sum hterm
  have hrev_w : ∑ v ∈ range (K + 1), (K - v) * y (K - v) =
      ∑ v ∈ range (K + 1), v * y v := by
    have h := Finset.sum_range_reflect (fun v => v * y v) (K + 1)
    simpa [Nat.succ_sub_succ_eq_sub] using h
  have hrev_y : ∑ v ∈ range (K + 1), y (K - v) = ∑ v ∈ range (K + 1), y v := by
    have h := Finset.sum_range_reflect y (K + 1)
    simpa [Nat.succ_sub_succ_eq_sub] using h
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hrev_w, wt,
      ← Finset.mul_sum, Finset.sum_add_distrib, hrev_y, mass] at hsum
  have hle : 2 * c * (2 * m) ≤ K * n * (2 * m) := by linarith
  exact Nat.le_of_mul_le_mul_right hle (by omega)

end Impl

theorem main : H1 → H2 → H3 → OMA.R_finance_monotone_count_vector_blocks_R2_H2_R1.H2 := by
  intro h1 h2 h3 n K m c hn hw hK hm hmrow hslack y hhead hyK mono mass moment thin cols irr
  by_cases hm3 : m = 3
  · subst hm3
    exact blocks_three n K c (by omega) hK (by omega) y mono mass moment
  by_cases hm4 : m = 4
  · subst hm4
    exact blocks_four n K c (by omega) hK (by omega) y mono mass moment
  have hm5 : 5 ≤ m := by omega
  by_cases hc2n : c ≤ 2 * n
  · exact h1 n K m c hn hw hK hm5 hmrow hslack hc2n y hhead hyK mono mass moment thin cols irr
  have h2c : 2 * c ≤ K * n := two_mul_c_le_K_mul_n (by omega) y mono mass moment
  have hK5 : 5 ≤ K := by
    by_contra! hlt
    have hle4 : K ≤ 4 := by omega
    have := Nat.mul_le_mul_right n hle4
    omega
  by_cases h2K : 2 * K ≤ n
  · exact h2 n K m c hn h2K hw hK5 hm5 hmrow hslack (by omega) h2c
      y hhead hyK mono mass moment thin cols irr
  · exact h3 n K m c hn (by omega) hK5 hm5 hmrow hslack (by omega) h2c
      y hhead hyK mono mass moment thin cols irr

end OMA.R_finance_monotone_count_vector_blocks_R2_H2_R1_H2_R1
