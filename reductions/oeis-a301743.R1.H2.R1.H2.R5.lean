import OMAReductions.R_oeis_a301743_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
# A301743. Direct permutation reduction from positive lower prefix density and zero-ending minimal stuck sparsity

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The guarded-cut and leading-block arguments follow PR #400065 and @bjquinn (PR #385781).

Directly reduces the main open target `oeis-a301743.R1.H2.R1.H2`
(`https://lefttosolve.com/p/oeis-a301743.R1.H2.R1.H2`) to just TWO purely
combinatorial post-seed prefix-tree hypotheses — simultaneously eliminating
growth windows, `FullGrowth`, right-branching defects `R`, `S1`, and failed-shift
density `B`:

* `H1` (Positive lower prefix density):
  `∃ c, 0 < c ∧ ∀ n, 10 ^ n ≤ c * (A n).card`.
* `H2` (Zero-ending minimal stuck sparsity `S0 = o(A)`):
  `∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (S0 n).card ≤ (A n).card`.

Neither hypothesis implies the other (`P x` = "`x = 0` or leading digit ≠ 7" has
positive density `8/9` while `|S0 n| ≈ |A n| / 90`; `P x` = "all digits nonzero"
satisfies `S0 = ∅` while `|A n| ≈ 9^n` has density `0`), and both hold trivially
(`c = 1`, `S0 = ∅`) if A301743 is a permutation of `ℕ+`.
-/

namespace OMA.R_oeis_a301743_R1_H2_R1_H2_R5

open OMA.S_oeis_a301743
open scoped Classical

private theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> simp [hp]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private theorem A_succ_add_R_le (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (t : ℕ) :
    let A := fun m : ℕ => (Finset.range (10 ^ m)).filter P
    let R := fun m => (A m).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    (A (t + 1)).card + (R t).card ≤ 10 * (A t).card := by
  intro A R
  let All := A t ×ˢ Finset.range 10
  let Present := All.filter (fun p => P (10 * p.1 + p.2))
  let Missing := All.filter (fun p => ¬ P (10 * p.1 + p.2))
  have hsplit : Present.card + Missing.card = All.card :=
    card_filter_add_not All (fun p => P (10 * p.1 + p.2))
  have hAll : All.card = 10 * (A t).card := by
    dsimp only [All]
    rw [Finset.card_product, Finset.card_range, Nat.mul_comm]
  have hPres : (A (t + 1)).card ≤ Present.card := by
    have hsub : (A (t + 1)).image (fun y => (y / 10, y % 10)) ⊆ Present := by
      intro p hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      simp only [A, Finset.mem_filter, Finset.mem_range] at hy
      obtain ⟨hy_lt, hyP⟩ := hy
      have hq_lt : y / 10 < 10 ^ t := by rw [pow_succ'] at hy_lt; omega
      have hmod_lt : y % 10 < 10 := Nat.mod_lt y (by decide)
      have hy_eq : 10 * (y / 10) + y % 10 = y := Nat.div_add_mod y 10
      simp only [Present, All, A, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨hq_lt, hdiv y hyP⟩, hmod_lt⟩, by rwa [hy_eq]⟩
    have hinj : Set.InjOn (fun y => (y / 10, y % 10)) ↑(A (t + 1)) := by
      intro y1 _ y2 _ heq
      have h1 : y1 / 10 = y2 / 10 := congrArg Prod.fst heq
      have h2 : y1 % 10 = y2 % 10 := congrArg Prod.snd heq
      omega
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hMiss : (R t).card ≤ Missing.card := by
    have hsub : R t ⊆ Missing.image Prod.fst := by
      intro z hz
      simp only [R, Finset.mem_filter] at hz
      obtain ⟨hzA, c, hc10, hnot⟩ := hz
      refine Finset.mem_image.mpr ⟨(z, c), ?_, rfl⟩
      simp only [Missing, All, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hzA, hc10⟩, hnot⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

private theorem A_succ_add_ten_R_ge (P : ℕ → Prop) (t : ℕ) :
    let A := fun m : ℕ => (Finset.range (10 ^ m)).filter P
    let R := fun m => (A m).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    10 * (A t).card ≤ (A (t + 1)).card + 10 * (R t).card := by
  intro A R
  let Good := (A t).filter (fun z => ¬ ∃ c < 10, ¬ P (10 * z + c))
  have hsplit : (R t).card + Good.card = (A t).card :=
    card_filter_add_not (A t) (fun z => ∃ c < 10, ¬ P (10 * z + c))
  let Img := (Good ×ˢ Finset.range 10).image (fun p => 10 * p.1 + p.2)
  have hsub : Img ⊆ A (t + 1) := by
    intro y hy
    obtain ⟨⟨z, c⟩, hzc, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hzG, hc10⟩ := Finset.mem_product.mp hzc
    simp only [Good, A, Finset.mem_filter, Finset.mem_range] at hzG
    have hc_lt : c < 10 := Finset.mem_range.mp hc10
    have hy_lt : 10 * z + c < 10 ^ (t + 1) := by rw [pow_succ']; omega
    have hyP : P (10 * z + c) := by
      by_contra hnot
      exact hzG.2 ⟨c, hc_lt, hnot⟩
    simp only [A, Finset.mem_filter, Finset.mem_range]
    exact ⟨hy_lt, hyP⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => 10 * p.1 + p.2) ↑(Good ×ˢ Finset.range 10) := by
    intro p1 hp1 p2 hp2 heq
    have hc1 : p1.2 < 10 := Finset.mem_range.mp (Finset.mem_product.mp hp1).2
    have hc2 : p2.2 < 10 := Finset.mem_range.mp (Finset.mem_product.mp hp2).2
    dsimp only at heq
    ext <;> omega
  have hcard : 10 * Good.card ≤ (A (t + 1)).card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Nat.mul_comm] at h1
    exact h1
  omega

private theorem weighted_R_sum_add_A_le_pow (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (n : ℕ) :
    let A := fun m : ℕ => (Finset.range (10 ^ m)).filter P
    let R := fun m => (A m).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    (A n).card + ∑ t ∈ Finset.range n, 10 ^ (n - 1 - t) * (R t).card ≤ 10 ^ n := by
  intro A R
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero, pow_zero]
    exact (Finset.card_filter_le _ _).trans (by simp)
  | succ n ih =>
    have hstep := A_succ_add_R_le P hdiv n
    change (A (n + 1)).card + (R n).card ≤ 10 * (A n).card at hstep
    have h10ih := Nat.mul_le_mul_left 10 ih
    rw [Nat.mul_add, Finset.mul_sum, ← pow_succ'] at h10ih
    have hsum_eq : ∑ t ∈ Finset.range (n + 1), 10 ^ (n - t) * (R t).card =
        (∑ t ∈ Finset.range n, 10 * (10 ^ (n - 1 - t) * (R t).card)) + (R n).card := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have htn : t < n := Finset.mem_range.mp ht
      rw [← Nat.mul_assoc, ← pow_succ', show n - 1 - t + 1 = n - t by omega]
    have hsimp : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsimp, hsum_eq]
    omega

private theorem pos_density_bad_R_count_le (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10))
    {c : ℕ}
    (hdens : ∀ t, 10 ^ t ≤ c * ((Finset.range (10 ^ t)).filter P).card) (n M : ℕ) :
    let A := fun m : ℕ => (Finset.range (10 ^ m)).filter P
    let R := fun m => (A m).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    ((Finset.range n).filter (fun t => (A t).card < M * (R t).card)).card ≤ 10 * c * M := by
  intro A R
  cases n with
  | zero => simp
  | succ m =>
    let Bad := (Finset.range (m + 1)).filter (fun t => (A t).card < M * (R t).card)
    have hterm : ∀ t ∈ Bad, 10 ^ m ≤ c * M * (10 ^ (m - t) * (R t).card) := by
      intro t ht
      simp only [Bad, Finset.mem_filter, Finset.mem_range] at ht
      obtain ⟨htm, hlt⟩ := ht
      have hdt : 10 ^ t ≤ c * (A t).card := hdens t
      have h1 : 10 ^ t ≤ c * M * (R t).card := by
        calc
          10 ^ t ≤ c * (A t).card := hdt
          _ ≤ c * (M * (R t).card) := Nat.mul_le_mul_left c hlt.le
          _ = c * M * (R t).card := by ring
      calc
        10 ^ m = 10 ^ (m - t) * 10 ^ t := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ ≤ 10 ^ (m - t) * (c * M * (R t).card) := Nat.mul_le_mul_left _ h1
        _ = c * M * (10 ^ (m - t) * (R t).card) := by ring
    have hsum_bad : Bad.card * 10 ^ m ≤
        c * M * ∑ t ∈ Finset.range (m + 1), 10 ^ (m - t) * (R t).card := by
      calc
        Bad.card * 10 ^ m = ∑ _t ∈ Bad, 10 ^ m := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ t ∈ Bad, c * M * (10 ^ (m - t) * (R t).card) := Finset.sum_le_sum hterm
        _ = c * M * ∑ t ∈ Bad, 10 ^ (m - t) * (R t).card := (Finset.mul_sum _ _ _).symm
        _ ≤ c * M * ∑ t ∈ Finset.range (m + 1), 10 ^ (m - t) * (R t).card :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have hbud := weighted_R_sum_add_A_le_pow P hdiv (m + 1)
    change (A (m + 1)).card + ∑ t ∈ Finset.range (m + 1), 10 ^ (m + 1 - 1 - t) * (R t).card ≤
      10 ^ (m + 1) at hbud
    have hsimp : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsimp] at hbud
    have hsum_le : ∑ t ∈ Finset.range (m + 1), 10 ^ (m - t) * (R t).card ≤ 10 ^ (m + 1) := by
      omega
    have hprod : Bad.card * 10 ^ m ≤ (10 * c * M) * 10 ^ m := by
      calc
        Bad.card * 10 ^ m ≤ c * M * 10 ^ (m + 1) :=
          hsum_bad.trans (Nat.mul_le_mul_left _ hsum_le)
        _ = (10 * c * M) * 10 ^ m := by rw [pow_succ']; ring
    exact Nat.le_of_mul_le_mul_right hprod (Nat.pow_pos (by decide))

private theorem pos_density_implies_R_vanishing (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10))
    {c : ℕ}
    (hdens : ∀ t, 10 ^ t ≤ c * ((Finset.range (10 ^ t)).filter P).card) :
    let A := fun m : ℕ => (Finset.range (10 ^ m)).filter P
    let R := fun m => (A m).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    ∀ L, ∃ N, ∀ n ≥ N, L * (R n).card ≤ (A n).card := by
  intro A R L
  by_contra hno
  push Not at hno
  have hchain : ∀ k, ∃ n, (A n).card < L * (R n).card ∧
      ∃ S : Finset ℕ, S.card = k + 1 ∧ (∀ t ∈ S, t ≤ n) ∧
        ∀ t ∈ S, (A t).card < L * (R t).card := by
    intro k
    induction k with
    | zero =>
      obtain ⟨n0, _, hlt0⟩ := hno 0
      refine ⟨n0, hlt0, {n0}, by simp, fun t ht => by simp at ht; omega, ?_⟩
      intro t ht; simp at ht; subst ht; exact hlt0
    | succ k ih =>
      obtain ⟨n, _, S, hScard, hSle, hSprop⟩ := ih
      obtain ⟨n', _, hlt'⟩ := hno (n + 1)
      have hn'_not : n' ∉ S := fun hmem => by have := hSle n' hmem; omega
      refine ⟨n', hlt', insert n' S, by rw [Finset.card_insert_of_notMem hn'_not, hScard], ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htS
        · exact le_rfl
        · exact (hSle t htS).trans (by omega)
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htS
        · exact hlt'
        · exact hSprop t htS
  obtain ⟨n, _, S, hScard, hSle, hSprop⟩ := hchain (10 * c * L)
  have hsub : S ⊆ (Finset.range (n + 1)).filter (fun t => (A t).card < L * (R t).card) := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hSle t ht; omega), hSprop t ht⟩
  have hbd := pos_density_bad_R_count_le P hdiv hdens (n + 1) L
  change ((Finset.range (n + 1)).filter (fun t => (A t).card < L * (R t).card)).card ≤
    10 * c * L at hbd
  have hle := (Finset.card_le_card hsub).trans hbd
  omega

private theorem binom_lower (A k : ℕ) (hA : 1 ≤ A) :
    A ^ k ≤ (A - 1) ^ k + k * A ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp; omega
    | succ m =>
      have h1 : A * A ^ (m + 1) ≤ A * ((A - 1) ^ (m + 1) + (m + 1) * A ^ m) :=
        Nat.mul_le_mul_left A (by simpa using ih)
      have hAeq : A = (A - 1) + 1 := by omega
      have h2 : A * (A - 1) ^ (m + 1) = (A - 1) ^ (m + 2) + (A - 1) ^ (m + 1) := by
        conv_lhs => arg 1; rw [hAeq]
        rw [Nat.add_mul, one_mul, ← pow_succ']
      have h3 : (A - 1) ^ (m + 1) ≤ A ^ (m + 1) := Nat.pow_le_pow_left (Nat.sub_le A 1) _
      have h4 : A * ((m + 1) * A ^ m) = (m + 1) * A ^ (m + 1) := by rw [pow_succ']; ring
      have h5 : A ^ (m + 2) = A * A ^ (m + 1) := pow_succ' A (m + 1)
      have h6 : (m + 2) * A ^ (m + 1) = A ^ (m + 1) + (m + 1) * A ^ (m + 1) := by ring
      rw [Nat.mul_add, h2, h4] at h1
      change A ^ (m + 2) ≤ (A - 1) ^ (m + 2) + (m + 2) * A ^ (m + 1)
      omega

private theorem R_vanishing_implies_growth_windows (P : ℕ → Prop) (h0 : P 0)
    (hR : let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
          let R := fun t => (A t).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
          ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (R n).card ≤ (A n).card) :
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    ∀ k : ℕ, 0 < k → ∀ N, ∃ n ≥ N,
      2 * (10 ^ k * (A n).card) < 2 * (A (n + k)).card + (A n).card := by
  intro A k hk N
  let R := fun t => (A t).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
  let L := 2 * k * 10 ^ k + 1
  have hL_ge : 2 ≤ L := by
    have : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
    dsimp only [L]; nlinarith
  obtain ⟨N0, hN0⟩ := hR L
  let n := max N N0
  refine ⟨n, le_max_left N N0, ?_⟩
  have hAn_pos : 0 < (A n).card := by
    have hmem : 0 ∈ A n := by
      simp only [A, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.pow_pos (by decide), h0⟩
    exact Finset.card_pos.mpr ⟨0, hmem⟩
  have hstep : ∀ t ≥ n, 10 * (L - 1) * (A t).card ≤ L * (A (t + 1)).card := by
    intro t ht
    have hRt := hN0 t ((le_max_right N N0).trans ht)
    change L * (R t).card ≤ (A t).card at hRt
    have hsand := A_succ_add_ten_R_ge P t
    change 10 * (A t).card ≤ (A (t + 1)).card + 10 * (R t).card at hsand
    have hmul := Nat.mul_le_mul_left L hsand
    have h10L : L * (10 * (A t).card) = 10 * (L - 1) * (A t).card + 10 * (A t).card := by
      have hLeq : (L - 1) + 1 = L := by omega
      calc
        L * (10 * (A t).card) = 10 * ((L - 1) + 1) * (A t).card := by rw [hLeq]; ring
        _ = 10 * (L - 1) * (A t).card + 10 * (A t).card := by ring
    have h10R : L * (10 * (R t).card) = 10 * (L * (R t).card) := by ring
    rw [Nat.mul_add, h10L, h10R] at hmul
    omega
  have hiter : ∀ j, 10 ^ j * (L - 1) ^ j * (A n).card ≤ L ^ j * (A (n + j)).card := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := hstep (n + j) (by omega)
      calc
        10 ^ (j + 1) * (L - 1) ^ (j + 1) * (A n).card
            = (10 * (L - 1)) * (10 ^ j * (L - 1) ^ j * (A n).card) := by
              rw [pow_succ', pow_succ']; ring
        _ ≤ (10 * (L - 1)) * (L ^ j * (A (n + j)).card) := Nat.mul_le_mul_left _ ih
        _ = L ^ j * (10 * (L - 1) * (A (n + j)).card) := by ring
        _ ≤ L ^ j * (L * (A (n + j + 1)).card) := Nat.mul_le_mul_left _ hs
        _ = L ^ (j + 1) * (A (n + (j + 1))).card := by rw [pow_succ', Nat.add_assoc]; ring
  have hk_iter := hiter k
  have hbl := binom_lower L k (by omega)
  have hL_strict : 2 * k * 10 ^ k < L := by dsimp only [L]; omega
  have h2k_lt : 2 * (10 ^ k * (k * L ^ (k - 1))) < L ^ k := by
    have h1 : 2 * k * 10 ^ k * L ^ (k - 1) < L * L ^ (k - 1) :=
      Nat.mul_lt_mul_of_pos_right hL_strict (by positivity)
    have h2 : L * L ^ (k - 1) = L ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    have h3 : 2 * (10 ^ k * (k * L ^ (k - 1))) = 2 * k * 10 ^ k * L ^ (k - 1) := by ring
    omega
  have hpow_strict : 2 * (10 ^ k * L ^ k) < 2 * (10 ^ k * (L - 1) ^ k) + L ^ k := by
    have h1 := Nat.mul_le_mul_left (2 * 10 ^ k) hbl
    have h2 : 2 * 10 ^ k * L ^ k = 2 * (10 ^ k * L ^ k) := by ring
    have h3 : 2 * 10 ^ k * ((L - 1) ^ k + k * L ^ (k - 1)) =
        2 * (10 ^ k * (L - 1) ^ k) + 2 * (10 ^ k * (k * L ^ (k - 1))) := by ring
    omega
  have hmulA : (2 * (10 ^ k * L ^ k)) * (A n).card <
      (2 * (10 ^ k * (L - 1) ^ k) + L ^ k) * (A n).card :=
    Nat.mul_lt_mul_of_pos_right hpow_strict hAn_pos
  have hfinal : L ^ k * (2 * (10 ^ k * (A n).card)) <
      L ^ k * (2 * (A (n + k)).card + (A n).card) := by
    have hLHS : (2 * (10 ^ k * L ^ k)) * (A n).card =
        L ^ k * (2 * (10 ^ k * (A n).card)) := by ring
    have hRHS1 : (2 * (10 ^ k * (L - 1) ^ k) + L ^ k) * (A n).card =
        2 * (10 ^ k * (L - 1) ^ k * (A n).card) + L ^ k * (A n).card := by ring
    have hRHS2 : 2 * (L ^ k * (A (n + k)).card) + L ^ k * (A n).card =
        L ^ k * (2 * (A (n + k)).card + (A n).card) := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left hfinal

private theorem S1_step_bound_sum (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (t : ℕ) :
    let A := fun m : ℕ => (Finset.range (10 ^ m)).filter P
    let R := fun m => (A m).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    let S0 := fun m => (A m).filter (fun y => y % 10 = 0 ∧
      ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    let S1 := fun m => (A m).filter (fun y => y % 10 ≠ 0 ∧
      ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    (S1 (t + 1)).card ≤ 9 + 9 * (S0 t).card + 9 * (S1 t).card +
      81 * ∑ d ∈ Finset.Icc 1 t, (R d).card := by
  intro A R S0 S1
  let ImgBase := Finset.Ico 1 10
  let Img0 := (S0 t ×ˢ Finset.Ico 1 10).image (fun w => 10 * w.1 + w.2)
  let Img1 := (S1 t ×ˢ Finset.Ico 1 10).image (fun w => 10 * w.1 + w.2)
  let ImgR := (Finset.Icc 1 t).biUnion (fun d =>
    ((R d ×ˢ Finset.Ico 1 10) ×ˢ Finset.Ico 1 10).image
      (fun w => 10 * (10 ^ (d - 1) * w.1.2 + w.1.1 % 10 ^ (d - 1)) + w.2))
  have hsub : S1 (t + 1) ⊆ (ImgBase ∪ Img0) ∪ (Img1 ∪ ImgR) := by
    intro y hy
    obtain ⟨hyA, hy_nz, d, hdy1, hdy2, hmin⟩ := Finset.mem_filter.mp hy
    obtain ⟨hy_rng, hyP⟩ := Finset.mem_filter.mp hyA
    have hy_lt : y < 10 ^ (t + 1) := Finset.mem_range.mp hy_rng
    by_cases hd0 : d = 0
    · subst hd0
      have hy_mem : y ∈ ImgBase := by
        simp only [ImgBase, Finset.mem_Ico]
        simp only [pow_zero] at hdy1 hdy2
        exact ⟨hdy1, hdy2⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hy_mem)
    have hd_pos : 1 ≤ d := by omega
    have hd_le : d ≤ t := by
      by_contra! hgt
      have hpow : 10 ^ (t + 1) ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    let y' := y / 10
    let b := y % 10
    have hy_eq : y = 10 * y' + b := by dsimp only [y', b]; omega
    have hb1 : 1 ≤ b := by dsimp only [b]; omega
    have hb10 : b < 10 := Nat.mod_lt y (by decide)
    have hb_mem : b ∈ Finset.Ico 1 10 := Finset.mem_Ico.mpr ⟨hb1, hb10⟩
    have hy'_lt : y' < 10 ^ t := by rw [pow_succ'] at hy_lt; omega
    have hy'P : P y' := hdiv y hyP
    have hpow_d : 10 ^ d = 10 * 10 ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]
    have hpow_d1 : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [pow_succ']
    have hdy'1 : 10 ^ (d - 1) ≤ y' := by rw [hpow_d] at hdy1; omega
    have hdy'2 : y' < 10 ^ d := by rw [hpow_d1] at hdy2; omega
    by_cases hstuck : ∀ z' < y', z' % 10 ^ (d - 1) = y' % 10 ^ (d - 1) → ¬ P z'
    · have hy'A : y' ∈ A t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy'_lt, hy'P⟩
      have hy'St : ∃ d', 10 ^ d' ≤ y' ∧ y' < 10 ^ (d' + 1) ∧
          ∀ z' < y', z' % 10 ^ d' = y' % 10 ^ d' → ¬ P z' :=
        ⟨d - 1, hdy'1, by rwa [Nat.sub_add_cancel hd_pos], hstuck⟩
      by_cases hy'0 : y' % 10 = 0
      · have hmem : y' ∈ S0 t := Finset.mem_filter.mpr ⟨hy'A, hy'0, hy'St⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(y', b), Finset.mem_product.mpr ⟨hmem, hb_mem⟩, hy_eq.symm⟩))
      · have hmem : y' ∈ S1 t := Finset.mem_filter.mpr ⟨hy'A, hy'0, hy'St⟩
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(y', b), Finset.mem_product.mpr ⟨hmem, hb_mem⟩, hy_eq.symm⟩))
    · push Not at hstuck
      obtain ⟨z', hz'lt, hz'mod, hz'P⟩ := hstuck
      have hnotP : ¬ P (10 * z' + b) := by
        have hlt : 10 * z' + b < y := by omega
        have hmod : (10 * z' + b) % 10 ^ d = y % 10 ^ d := by
          have hrem_z : 10 * (z' % 10 ^ (d - 1)) + b < 10 ^ d := by
            have h1 : z' % 10 ^ (d - 1) < 10 ^ (d - 1) := Nat.mod_lt _ (by positivity)
            omega
          have hrem_y : 10 * (y' % 10 ^ (d - 1)) + b < 10 ^ d := by
            have h1 : y' % 10 ^ (d - 1) < 10 ^ (d - 1) := Nat.mod_lt _ (by positivity)
            omega
          have hdec_z : 10 * z' + b =
              10 ^ d * (z' / 10 ^ (d - 1)) + (10 * (z' % 10 ^ (d - 1)) + b) := by
            have hd' := Nat.div_add_mod z' (10 ^ (d - 1))
            rw [hpow_d]; linarith
          have hdec_y : y =
              10 ^ d * (y' / 10 ^ (d - 1)) + (10 * (y' % 10 ^ (d - 1)) + b) := by
            have hd' := Nat.div_add_mod y' (10 ^ (d - 1))
            rw [hy_eq, hpow_d]; linarith
          rw [hdec_z, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_z,
            hdec_y, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_y, hz'mod]
        exact hmin (10 * z' + b) hlt hmod
      have hz'R : z' ∈ R d := by
        simp only [R, A, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨hz'lt.trans hdy'2, hz'P⟩, b, hb10, hnotP⟩
      let c := y' / 10 ^ (d - 1)
      have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have hc10 : c < 10 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow_d]; exact hdy'2)
      have hy'_decomp : 10 ^ (d - 1) * c + z' % 10 ^ (d - 1) = y' := by
        rw [hz'mod]; exact Nat.div_add_mod y' (10 ^ (d - 1))
      refine Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩,
          Finset.mem_image.mpr ⟨((z', c), b),
            Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hz'R, Finset.mem_Ico.mpr ⟨hc1, hc10⟩⟩, hb_mem⟩,
            ?_⟩⟩))
      dsimp only
      rw [hy'_decomp, hy_eq]
  have hBase : ImgBase.card = 9 := by simp [ImgBase]
  have hImg0 : Img0.card ≤ 9 * (S0 t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Ico]; exact le_of_eq (by ring)
  have hImg1 : Img1.card ≤ 9 * (S1 t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Ico]; exact le_of_eq (by ring)
  have hImgR : ImgR.card ≤ 81 * ∑ d ∈ Finset.Icc 1 t, (R d).card := by
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Nat.card_Ico]
    have h9 : 10 - 1 = 9 := by decide
    rw [h9]
    exact le_of_eq (by ring)
  have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
  omega

private theorem id_le_pow_nine (k : ℕ) : k ≤ 9 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    have h1 : 1 ≤ 9 ^ k := Nat.one_le_pow _ _ (by decide)
    omega

private theorem sum_R_vanishing_of_R_vanishing (P : ℕ → Prop) (h0 : P 0)
    (hR : let A := fun m : ℕ => (Finset.range (10 ^ m)).filter P
          let R := fun m => (A m).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
          ∀ M, ∃ N, ∀ n ≥ N, M * (R n).card ≤ (A n).card) :
    let A := fun m : ℕ => (Finset.range (10 ^ m)).filter P
    let R := fun m => (A m).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    ∀ L, ∃ N, ∀ t ≥ N, L * ∑ d ∈ Finset.Icc 1 t, (R d).card ≤ (A t).card := by
  intro A R
  obtain ⟨N0, hN0⟩ := hR 20
  have hgrow : ∀ t ≥ N0, 9 * (A t).card ≤ (A (t + 1)).card := by
    intro t ht
    have hRt := hN0 t ht
    change 20 * (R t).card ≤ (A t).card at hRt
    have hsand := A_succ_add_ten_R_ge P t
    change 10 * (A t).card ≤ (A (t + 1)).card + 10 * (R t).card at hsand
    omega
  have hAN0_pos : 1 ≤ (A N0).card := by
    have hmem : 0 ∈ A N0 := by
      simp only [A, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.pow_pos (by decide), h0⟩
    exact Finset.card_pos.mpr ⟨0, hmem⟩
  have hpow9 : ∀ k, 9 ^ k ≤ (A (N0 + k)).card := by
    intro k
    induction k with
    | zero => simpa using hAN0_pos
    | succ k ih =>
      have hg := hgrow (N0 + k) (by omega)
      calc
        9 ^ (k + 1) = 9 * 9 ^ k := by rw [pow_succ']
        _ ≤ 9 * (A (N0 + k)).card := Nat.mul_le_mul_left 9 ih
        _ ≤ (A (N0 + (k + 1))).card := by simpa [Nat.add_assoc] using hg
  have hsumA : ∀ k, 8 * ∑ d ∈ Finset.Icc N0 (N0 + k), (A d).card ≤ 9 * (A (N0 + k)).card := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
      omega
    | succ k ih =>
      have hIcc : Finset.Icc N0 (N0 + (k + 1)) =
          insert (N0 + (k + 1)) (Finset.Icc N0 (N0 + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N0 + (k + 1) ∉ Finset.Icc N0 (N0 + k) := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot, Nat.mul_add]
      have hg := hgrow (N0 + k) (by omega)
      have hg' : 9 * (A (N0 + k)).card ≤ (A (N0 + (k + 1))).card := by
        simpa [Nat.add_assoc] using hg
      omega
  intro L
  let L' := max L 1
  obtain ⟨N1, hN1⟩ := hR (4 * L')
  let N2 := max N0 N1
  let C := ∑ d ∈ Finset.range N2, (R d).card
  refine ⟨N2 + 2 * L' * C, fun t ht => ?_⟩
  have hsub : Finset.Icc 1 t ⊆ Finset.range N2 ∪ Finset.Icc N2 t := by
    intro d hd
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_range] at hd ⊢
    omega
  have hsplit : ∑ d ∈ Finset.Icc 1 t, (R d).card ≤ C + ∑ d ∈ Finset.Icc N2 t, (R d).card := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun d => (R d).card) hsub
    have hdisj : Disjoint (Finset.range N2) (Finset.Icc N2 t) := by
      rw [Finset.disjoint_left]; intro d hd1 hd2
      simp only [Finset.mem_range, Finset.mem_Icc] at hd1 hd2; omega
    have h2 : ∑ d ∈ Finset.range N2 ∪ Finset.Icc N2 t, (R d).card =
        (∑ d ∈ Finset.range N2, (R d).card) +
        ∑ d ∈ Finset.Icc N2 t, (R d).card := Finset.sum_union hdisj
    exact h1.trans (le_of_eq h2)
  have hhead : 2 * L' * C ≤ (A t).card := by
    have htN0 : N0 ≤ t := by dsimp only [N2] at ht; omega
    have hpow := hpow9 (t - N0)
    rw [Nat.add_sub_of_le htN0] at hpow
    have hle1 : 2 * L' * C ≤ t - N0 := by dsimp only [N2] at ht; omega
    exact hle1.trans ((id_le_pow_nine (t - N0)).trans hpow)
  have htail : 2 * L' * ∑ d ∈ Finset.Icc N2 t, (R d).card ≤ (A t).card := by
    have h1 : 4 * L' * ∑ d ∈ Finset.Icc N2 t, (R d).card ≤
        ∑ d ∈ Finset.Icc N2 t, (A d).card := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d hd
      have hd1 : N1 ≤ d := (le_max_right N0 N1).trans (Finset.mem_Icc.mp hd).1
      exact hN1 d hd1
    have hsubA : Finset.Icc N2 t ⊆ Finset.Icc N0 t := by
      intro d hd
      simp only [Finset.mem_Icc] at hd ⊢
      exact ⟨(le_max_left N0 N1).trans hd.1, hd.2⟩
    have h2 := Finset.sum_le_sum_of_subset hsubA (f := fun d => (A d).card)
    have htN0 : N0 ≤ t := by dsimp only [N2] at ht; omega
    have h3 := hsumA (t - N0)
    rw [Nat.add_sub_of_le htN0] at h3
    have h4 : 8 * (4 * L' * ∑ d ∈ Finset.Icc N2 t, (R d).card) ≤
        9 * (A t).card := (Nat.mul_le_mul_left 8 (h1.trans h2)).trans h3
    have h16 : 8 * (4 * L' * ∑ d ∈ Finset.Icc N2 t, (R d).card) =
        16 * (2 * L' * ∑ d ∈ Finset.Icc N2 t, (R d).card) := by ring
    omega
  have hL_le : L ≤ L' := le_max_left L 1
  have hmul : 2 * L' * ∑ d ∈ Finset.Icc 1 t, (R d).card ≤
      2 * L' * C + 2 * L' * ∑ d ∈ Finset.Icc N2 t, (R d).card := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (2 * L') hsplit
  have h2L' : 2 * L' * ∑ d ∈ Finset.Icc 1 t, (R d).card =
      2 * (L' * ∑ d ∈ Finset.Icc 1 t, (R d).card) := by ring
  have hL'bound : L' * ∑ d ∈ Finset.Icc 1 t, (R d).card ≤ (A t).card := by omega
  exact (Nat.mul_le_mul_right _ hL_le).trans hL'bound

private theorem pow_18_le_pow_19_tail (M : ℕ) : ∃ K, ∀ k ≥ K, M * 18 ^ k ≤ 19 ^ k := by
  have hstep : 18 ^ 13 * 2 ≤ 19 ^ 13 := by decide
  have hpow : ∀ m, 2 ^ m * 18 ^ (13 * m) ≤ 19 ^ (13 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmul := Nat.mul_le_mul ih hstep
      have hL : 2 ^ m * 18 ^ (13 * m) * (18 ^ 13 * 2) = 2 ^ (m + 1) * 18 ^ (13 * (m + 1)) := by
        rw [pow_succ', Nat.mul_add, pow_add]; ring
      have hR : 19 ^ (13 * m) * 19 ^ 13 = 19 ^ (13 * (m + 1)) := by
        rw [Nat.mul_add, pow_add]
      rw [hL, hR] at hmul
      exact hmul
  have hle_two : M ≤ 2 ^ M := by
    clear * -
    induction M with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
      omega
  refine ⟨13 * M, fun k hk => ?_⟩
  let r := k - 13 * M
  have hk_eq : 13 * M + r = k := by omega
  rw [← hk_eq, pow_add, pow_add]
  have h1 : M * 18 ^ (13 * M) ≤ 19 ^ (13 * M) :=
    (Nat.mul_le_mul_right _ hle_two).trans (hpow M)
  have h2 : 18 ^ r ≤ 19 ^ r := Nat.pow_le_pow_left (by decide) r
  calc
    M * (18 ^ (13 * M) * 18 ^ r) = (M * 18 ^ (13 * M)) * 18 ^ r := by ring
    _ ≤ 19 ^ (13 * M) * 19 ^ r := Nat.mul_le_mul h1 h2

private theorem B_le_nine_mul_S0_add_S1 (P : ℕ → Prop) (n : ℕ) :
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    let B := fun t => (A t).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
    let S0 := fun t => (A t).filter (fun y => y % 10 = 0 ∧
      ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    let S1 := fun t => (A t).filter (fun y => y % 10 ≠ 0 ∧
      ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    (B n).card ≤ 9 * ((S0 n).card + (S1 n).card) := by
  intro A B S0 S1
  let St := S0 n ∪ S1 n
  have hSt_card : St.card ≤ (S0 n).card + (S1 n).card := Finset.card_union_le _ _
  let Img := (St ×ˢ Finset.Ico 1 10).image (fun w =>
    w.2 * 10 ^ ((Nat.digits 10 w.1).length - 1) + w.1 % 10 ^ ((Nat.digits 10 w.1).length - 1))
  have hsub : B n ⊆ Img := by
    intro y hy
    obtain ⟨hyA, d, hdy2, hnot⟩ := Finset.mem_filter.mp hy
    obtain ⟨hy_rng, hyP⟩ := Finset.mem_filter.mp hyA
    have hy_lt : y < 10 ^ n := Finset.mem_range.mp hy_rng
    have hdy1 : 10 ^ d ≤ y := by
      by_contra! hlt
      rw [Nat.mod_eq_of_lt hlt] at hnot
      exact hnot hyP
    have hex : ∃ z, z % 10 ^ d = y % 10 ^ d ∧ P z := ⟨y, rfl, hyP⟩
    let z0 := Nat.find hex
    have hz0_spec : z0 % 10 ^ d = y % 10 ^ d ∧ P z0 := Nat.find_spec hex
    have hz0_le : z0 ≤ y := Nat.find_min' hex ⟨rfl, hyP⟩
    have hz0_ge : 10 ^ d ≤ z0 := by
      by_contra! hlt
      rw [Nat.mod_eq_of_lt hlt] at hz0_spec
      rw [← hz0_spec.1] at hnot
      exact hnot hz0_spec.2
    have hz0_lt : z0 < 10 ^ (d + 1) := hz0_le.trans_lt hdy2
    have hz0_min : ∀ z < z0, z % 10 ^ d = z0 % 10 ^ d → ¬ P z := by
      intro z hlt hmod hzP
      exact Nat.find_min hex hlt ⟨hmod.trans hz0_spec.1, hzP⟩
    have hz0A : z0 ∈ A n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hz0_le.trans_lt hy_lt), hz0_spec.2⟩
    have hz0St : z0 ∈ St := by
      by_cases hz0_mod : z0 % 10 = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz0A, hz0_mod, d, hz0_ge, hz0_lt, hz0_min⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz0A, hz0_mod, d, hz0_ge, hz0_lt, hz0_min⟩)
    have hlen : (Nat.digits 10 z0).length = d + 1 := by
      have hle1 : (Nat.digits 10 z0).length ≤ d + 1 :=
        (Nat.digits_length_le_iff (by decide : 1 < 10) z0).mpr hz0_lt
      have hge1 : d + 1 ≤ (Nat.digits 10 z0).length := by
        by_contra! hlt
        have h1 : (Nat.digits 10 z0).length ≤ d := by omega
        have h2 : z0 < 10 ^ d := (Nat.digits_length_le_iff (by decide : 1 < 10) z0).mp h1
        omega
      omega
    let c := y / 10 ^ d
    have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have hc10 : c < 10 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← pow_succ']; exact hdy2)
    refine Finset.mem_image.mpr ⟨(z0, c), Finset.mem_product.mpr ⟨hz0St, Finset.mem_Ico.mpr ⟨hc1, hc10⟩⟩, ?_⟩
    dsimp only
    rw [hlen, Nat.add_sub_cancel, hz0_spec.1, Nat.mul_comm c]
    exact Nat.div_add_mod y (10 ^ d)
  have hImg : Img.card ≤ 9 * St.card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Ico]; exact le_of_eq (by ring)
  exact (Finset.card_le_card hsub).trans (hImg.trans (Nat.mul_le_mul_left 9 hSt_card))

private theorem S0_and_unweighted_R_implies_B_vanishing (P : ℕ → Prop) (h0 : P 0)
    (hdiv : ∀ x, P x → P (x / 10))
    (hS0 : let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
           let S0 := fun t => (A t).filter (fun y => y % 10 = 0 ∧
             ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
           ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (S0 n).card ≤ (A n).card)
    (hR : let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
          let R := fun t => (A t).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
          ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (R n).card ≤ (A n).card) :
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    let B := fun t => (A t).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
    ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (B n).card ≤ (A n).card := by
  intro A B
  let R := fun t => (A t).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
  let S0 := fun t => (A t).filter (fun y => y % 10 = 0 ∧
    ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
  let S1 := fun t => (A t).filter (fun y => y % 10 ≠ 0 ∧
    ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
  have hSumR := sum_R_vanishing_of_R_vanishing P h0 hR
  have hS1 : ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (S1 n).card ≤ (A n).card := by
    intro L
    let L' := max (2 * L) 1
    have hL' : 1 ≤ L' := le_max_right (2 * L) 1
    obtain ⟨N1, hN1⟩ := hS0 (54 * L')
    obtain ⟨N2, hN2⟩ := hSumR (486 * L')
    obtain ⟨N3, hN3⟩ := hR 20
    let N_base := max (max N1 N2) N3
    have hA_grow_base : ∀ t ≥ N_base, 19 * (A t).card ≤ 2 * (A (t + 1)).card := by
      intro t ht
      have hRt := hN3 t ((le_max_right (max N1 N2) N3).trans ht)
      change 20 * (R t).card ≤ (A t).card at hRt
      have hsand := A_succ_add_ten_R_ge P t
      change 10 * (A t).card ≤ (A (t + 1)).card + 10 * (R t).card at hsand
      omega
    have hA_base_pos : 1 ≤ (A N_base).card := by
      have hmem : 0 ∈ A N_base := by
        simp only [A, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.pow_pos (by decide), h0⟩
      exact Finset.card_pos.mpr ⟨0, hmem⟩
    have hA_ge_pow9 : ∀ k, 9 ^ k ≤ (A (N_base + k)).card := by
      intro k
      induction k with
      | zero => simpa using hA_base_pos
      | succ k ih =>
        have hg := hA_grow_base (N_base + k) (by omega)
        have h9 : 9 * (A (N_base + k)).card ≤ (A (N_base + k + 1)).card := by omega
        calc
          9 ^ (k + 1) = 9 * 9 ^ k := by rw [pow_succ']
          _ ≤ 9 * (A (N_base + k)).card := Nat.mul_le_mul_left 9 ih
          _ ≤ (A (N_base + (k + 1))).card := by simpa [Nat.add_assoc] using h9
    let N0 := N_base + 54 * L'
    have hA_ge_54 : ∀ t ≥ N0, 54 * L' ≤ (A t).card := by
      intro t ht
      have hle1 : 54 * L' ≤ t - N_base := by dsimp only [N0] at ht; omega
      have hge := hA_ge_pow9 (t - N_base)
      rw [Nat.add_sub_of_le (by dsimp only [N0] at ht; omega)] at hge
      exact hle1.trans ((id_le_pow_nine (t - N_base)).trans hge)
    have hA_grow : ∀ t ≥ N0, 19 * (A t).card ≤ 2 * (A (t + 1)).card :=
      fun t ht => hA_grow_base t (by dsimp only [N0] at ht; omega)
    have hAN0_pos : 1 ≤ (A N0).card := le_trans (by omega) (hA_ge_54 N0 le_rfl)
    have hA_19 : ∀ k, 19 ^ k ≤ 2 ^ k * (A (N0 + k)).card := by
      intro k
      induction k with
      | zero => simpa using hAN0_pos
      | succ k ih =>
        have hg := hA_grow (N0 + k) (by omega)
        calc
          19 ^ (k + 1) = 19 * 19 ^ k := by rw [pow_succ']
          _ ≤ 19 * (2 ^ k * (A (N0 + k)).card) := Nat.mul_le_mul_left 19 ih
          _ = 2 ^ k * (19 * (A (N0 + k)).card) := by ring
          _ ≤ 2 ^ k * (2 * (A (N0 + k + 1)).card) := Nat.mul_le_mul_left (2 ^ k) hg
          _ = 2 ^ (k + 1) * (A (N0 + (k + 1))).card := by rw [pow_succ', Nat.add_assoc]; ring
    have hS1_ind : ∀ k, 2 * L' * (S1 (N0 + k)).card ≤
        9 ^ k * (2 * L' * (S1 N0).card) + 2 * (A (N0 + k)).card := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        let t := N0 + k
        have hstep := S1_step_bound_sum P hdiv t
        change (S1 (t + 1)).card ≤ 9 + 9 * (S0 t).card + 9 * (S1 t).card +
          81 * ∑ d ∈ Finset.Icc 1 t, (R d).card at hstep
        have hS0t := hN1 t (by dsimp only [t, N0, N_base]; omega)
        change 54 * L' * (S0 t).card ≤ (A t).card at hS0t
        have hSumRt := hN2 t (by dsimp only [t, N0, N_base]; omega)
        change 486 * L' * ∑ d ∈ Finset.Icc 1 t, (R d).card ≤ (A t).card at hSumRt
        have hg := hA_grow t (by omega)
        have h54t := hA_ge_54 t (by omega)
        have h9_le : 3 * (2 * L' * 9) ≤ (A t).card := by omega
        have hS0_le : 3 * (2 * L' * (9 * (S0 t).card)) ≤ (A t).card := by
          have heq : 3 * (2 * L' * (9 * (S0 t).card)) = 54 * L' * (S0 t).card := by ring
          omega
        have hR_le : 3 * (2 * L' * (81 * ∑ d ∈ Finset.Icc 1 t, (R d).card)) ≤ (A t).card := by
          have heq : 3 * (2 * L' * (81 * ∑ d ∈ Finset.Icc 1 t, (R d).card)) =
              486 * L' * ∑ d ∈ Finset.Icc 1 t, (R d).card := by ring
          omega
        have hcomb : 2 * L' * (9 + 9 * (S0 t).card +
            81 * ∑ d ∈ Finset.Icc 1 t, (R d).card) ≤ (A t).card := by
          have hcd : 2 * L' * (9 + 9 * (S0 t).card +
                81 * ∑ d ∈ Finset.Icc 1 t, (R d).card) =
              2 * L' * 9 + 2 * L' * (9 * (S0 t).card) +
              2 * L' * (81 * ∑ d ∈ Finset.Icc 1 t, (R d).card) := by ring
          omega
        have hmul := Nat.mul_le_mul_left (2 * L') hstep
        have h9ih := Nat.mul_le_mul_left 9 ih
        change 9 * (2 * L' * (S1 t).card) ≤
          9 * (9 ^ k * (2 * L' * (S1 N0).card) + 2 * (A t).card) at h9ih
        have hpow9 : 9 * (9 ^ k * (2 * L' * (S1 N0).card)) =
            9 ^ (k + 1) * (2 * L' * (S1 N0).card) := by rw [pow_succ']; ring
        have h9ih_dist : 9 * (9 ^ k * (2 * L' * (S1 N0).card) + 2 * (A t).card) =
            9 ^ (k + 1) * (2 * L' * (S1 N0).card) + 18 * (A t).card := by
          rw [Nat.mul_add, hpow9]; ring
        have h19 : 19 * (A t).card ≤ 2 * (A (t + 1)).card := hg
        have heq_t : N0 + (k + 1) = t + 1 := by omega
        rw [heq_t]
        have hdist : 2 * L' * (9 + 9 * (S0 t).card + 9 * (S1 t).card +
              81 * ∑ d ∈ Finset.Icc 1 t, (R d).card) =
            9 * (2 * L' * (S1 t).card) +
            2 * L' * (9 + 9 * (S0 t).card + 81 * ∑ d ∈ Finset.Icc 1 t, (R d).card) := by ring
        omega
    let M0 := 2 * L' * (S1 N0).card
    obtain ⟨K, hK⟩ := pow_18_le_pow_19_tail M0
    refine ⟨N0 + K, fun n hn => ?_⟩
    let k := n - N0
    have hn_eq : N0 + k = n := by omega
    have hkK : K ≤ k := by omega
    rw [← hn_eq]
    have hind := hS1_ind k
    have h2k_ind := Nat.mul_le_mul_left (2 ^ k) hind
    have h18k : 2 ^ k * (9 ^ k * M0) = M0 * 18 ^ k := by
      have : 2 ^ k * 9 ^ k = 18 ^ k := by rw [← mul_pow]; rfl
      calc
        2 ^ k * (9 ^ k * M0) = M0 * (2 ^ k * 9 ^ k) := by ring
        _ = M0 * 18 ^ k := by rw [this]
    have hA19 := hA_19 k
    have hMK := hK k hkK
    have hscaled : 2 ^ k * (2 * L' * (S1 (N0 + k)).card) ≤
        2 ^ k * (3 * (A (N0 + k)).card) := by
      have hdist : 2 ^ k * (9 ^ k * M0 + 2 * (A (N0 + k)).card) =
          M0 * 18 ^ k + 2 ^ k * (2 * (A (N0 + k)).card) := by
        rw [Nat.mul_add, h18k]
      have h3 : 2 ^ k * (A (N0 + k)).card + 2 ^ k * (2 * (A (N0 + k)).card) =
          2 ^ k * (3 * (A (N0 + k)).card) := by ring
      change 2 ^ k * (2 * L' * (S1 (N0 + k)).card) ≤
        2 ^ k * (9 ^ k * M0 + 2 * (A (N0 + k)).card) at h2k_ind
      omega
    have hcancel : 2 * L' * (S1 (N0 + k)).card ≤ 3 * (A (N0 + k)).card :=
      Nat.le_of_mul_le_mul_left hscaled (by positivity)
    have h2L : 2 * L ≤ L' := le_max_left (2 * L) 1
    have h4L : 4 * L * (S1 (N0 + k)).card ≤ 2 * L' * (S1 (N0 + k)).card :=
      Nat.mul_le_mul_right _ (by omega)
    have h4L_eq : 4 * (L * (S1 (N0 + k)).card) = 4 * L * (S1 (N0 + k)).card := by ring
    omega
  intro L
  obtain ⟨N0, hN0⟩ := hS0 (18 * L)
  obtain ⟨N1, hN1⟩ := hS1 (18 * L)
  refine ⟨max N0 N1, fun n hn => ?_⟩
  have hB := B_le_nine_mul_S0_add_S1 P n
  change (B n).card ≤ 9 * ((S0 n).card + (S1 n).card) at hB
  have h0n := hN0 n ((le_max_left N0 N1).trans hn)
  change 18 * L * (S0 n).card ≤ (A n).card at h0n
  have h1n := hN1 n ((le_max_right N0 N1).trans hn)
  have hmul : 2 * (L * (B n).card) ≤ 18 * L * (S0 n).card + 18 * L * (S1 n).card := by
    have h1 := Nat.mul_le_mul_left (2 * L) hB
    have h2 : 2 * L * (9 * ((S0 n).card + (S1 n).card)) =
        18 * L * (S0 n).card + 18 * L * (S1 n).card := by ring
    have h3 : 2 * L * (B n).card = 2 * (L * (B n).card) := by ring
    omega
  omega

private theorem first_loss (P : ℕ → Prop) {n k x : ℕ} (hx : x < 10 ^ (n + k))
    (hp : P x) (hno : ¬ P (x % 10 ^ n)) :
    ∃ j < k, ∃ q < 10 ^ k, ∃ y < 10 ^ (n + k), P y ∧
      (∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d)) ∧ y + 10 ^ (n + j + 1) * q = x := by
  have hex : ∃ i, P (x % 10 ^ (n + i)) := ⟨k, by rwa [Nat.mod_eq_of_lt hx]⟩
  have hs := Nat.find_spec hex
  have hk : Nat.find hex ≤ k := Nat.find_min' hex (by rwa [Nat.mod_eq_of_lt hx])
  cases he : Nat.find hex with
  | zero => rw [he, Nat.add_zero] at hs; exact (hno hs).elim
  | succ j =>
    rw [he] at hs hk
    have hq : x / 10 ^ (n + j + 1) < 10 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [← pow_add]
      exact hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨j, by omega, _, hq, _, lt_of_le_of_lt (Nat.mod_le x _) hx, hs,
      ⟨n + j, Nat.mod_lt _ (by positivity), ?_⟩, Nat.mod_add_div _ _⟩
    rw [← Nat.add_assoc n j 1,
      Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 10 (show n + j ≤ n + j + 1 by omega))]
    exact Nat.find_min hex (show j < Nat.find hex by omega)

private theorem missing_block (P : ℕ → Prop) (n k p : ℕ) (hp : p < 10 ^ k)
    (avoid : ∀ x, P x → x / 10 ^ n ≠ p) :
    let A := fun t => (Finset.range (10 ^ t)).filter P
    let B := fun t => (A t).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
    (A (n + k)).card ≤ (10 ^ k - 1) * (A n).card + k * 10 ^ k * (B (n + k)).card := by
  intro A B
  let R := (Finset.range (10 ^ k)).erase p
  let S := (R ×ˢ A n).image (fun z => z.2 + 10 ^ n * z.1)
  let T := ((Finset.range k ×ˢ Finset.range (10 ^ k)) ×ˢ B (n + k)).image
    (fun z => z.2 + 10 ^ (n + z.1.1 + 1) * z.1.2)
  have sub : A (n + k) ⊆ S ∪ T := by
    intro x hx
    obtain ⟨hx, hpx⟩ := Finset.mem_filter.mp hx
    have hlt := Finset.mem_range.mp hx
    by_cases hy : P (x % 10 ^ n)
    · apply Finset.mem_union_left
      have hq : x / 10 ^ n < 10 ^ k := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
        rw [← pow_add, Nat.add_comm k n]; exact hlt)
      exact Finset.mem_image.mpr ⟨(x / 10 ^ n, x % 10 ^ n), Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨avoid x hpx, Finset.mem_range.mpr hq⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), hy⟩⟩,
        Nat.mod_add_div x _⟩
    · apply Finset.mem_union_right
      obtain ⟨j, hj, q, hq, y, hy', hpy, hbad, he⟩ := first_loss P hlt hpx hy
      exact Finset.mem_image.mpr ⟨((j, q), y), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hq⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy', hpy⟩, hbad⟩⟩, he⟩
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  apply Nat.add_le_add
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, show R.card = 10 ^ k - 1 by
      unfold R; rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp), Finset.card_range]]
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]

private theorem leading_block (P : ℕ → Prop) :
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    let B := fun t => (A t).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
    (∀ k : ℕ, 0 < k → ∀ N, ∃ n ≥ N,
      2 * (10 ^ k * (A n).card) < 2 * (A (n + k)).card + (A n).card) →
    (∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (B n).card ≤ (A n).card) →
    ∀ k p : ℕ, 0 < k → p < 10 ^ k → ∃ n, ∃ x, P x ∧ x / 10 ^ n = p := by
  intro A B hg hs k p hk hp
  let D := 10 ^ k
  let t := k * D
  obtain ⟨N, hN⟩ := hs ((2 * D + 1) * t)
  obtain ⟨n, hn, hg'⟩ := hg k hk N
  refine ⟨n, ?_⟩
  by_contra bad
  have bound : (A (n + k)).card ≤ (D - 1) * (A n).card + t * (B (n + k)).card :=
    missing_block P n k p hp (fun x hx eq => bad ⟨x, hx, eq⟩)
  have hpos : 0 < D := by unfold D; positivity
  have hmul : (D - 1) * (A n).card + (A n).card = D * (A n).card := by
    rw [← Nat.succ_mul, show (D - 1).succ = D by omega]
  change 2 * (D * (A n).card) < 2 * (A (n + k)).card + (A n).card at hg'
  have small : (A n).card < 2 * (t * (B (n + k)).card) := by omega
  have larger := Nat.mul_lt_mul_of_pos_left small hpos
  have final := hN (n + k) (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc 2 D, Nat.mul_assoc 2,
    Nat.mul_assoc D] at final
  rw [Nat.mul_left_comm D 2] at larger
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385781
-- Adapted from the proof of main through the local ancestors lemma.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem guarded_cut {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
    {n m d : ℕ} {u : List ℕ} (h : 12 ≤ n) (hm : 0 < m) (hd : d ≠ 0)
    (he : (Nat.digits 10 (a n)).reverse = (Nat.digits 10 m).reverse ++ d :: u) :
    ∃ i < n, a i = m := by
  let digits (x : ℕ) := (Nat.digits 10 x).reverse
  let sums (a : ℕ → ℕ) (i : ℕ) := a i + a (i+1)
  have step (a : ℕ → ℕ) (n : ℕ) : digitStr a (n+1) = digitStr a n ++ digits (a n) := by
    simp [digitStr,digits,List.range_succ]
  have pref (a : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : digitStr a n <+: digitStr a m := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k ih => exact ih.trans ⟨_,(step a (n+k)).symm⟩
  have agree {a f : ℕ → ℕ} {n : ℕ} (h : ∀ i<n, a i=f i) : digitStr a n = digitStr f n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step,step f,ih (fun i hi => h i (by omega)),h n (by omega)]
  let fib (t r k : ℕ) :=
    (Nat.rec (motive := fun _ => ℕ × ℕ) (t,r) (fun _ z => (z.2,z.1+z.2)) k).1
  have fib_pos {t r : ℕ} (ht : 0<t) (hr : 0<r) (k : ℕ) : 0 < fib t r k := by
    induction k using Nat.twoStepInduction with
    | zero => exact ht
    | one => exact hr
    | more k ih _ => change 0 < fib t r k + _; omega

  have extend (a : ℕ → ℕ) (n r : ℕ) (pos : ∀ i≤n,0<a i)
      (inj : ∀ i≤n, ∀ j≤n, a i = a j → i=j)
      (fresh : ∀ i≤n, a i<r)
      (sync : digitStr (sums a) n = digitStr a (n+1) ++ digits r) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i≤n, f i = a i) ∧ f (n+1) = r := by
    let u := fib (a n) r
    let f (i : ℕ) := if i<n then a i else u (i-n)
    have after (k : ℕ) : f (n+k) = u k := by simp [f]
    have before (i : ℕ) (hi : i≤n) : f i=a i := by
      rcases lt_or_eq_of_le hi with h|rfl
      · simp [f,h]
      · simp [f,u,fib]
    have h0 := pos n le_rfl
    have hr : 0<r := lt_trans h0 (fresh n le_rfl)
    have up : StrictMono u := strictMono_nat_of_lt_succ (by
      intro k
      cases k with
      | zero => exact fresh n le_rfl
      | succ k => change u (k+1)<u k+u (k+1); have := fib_pos h0 hr k; dsimp [u] at *; omega)
    have beyond {i j : ℕ} (hi : i≤n) (hj : n<j) : f i<f j := by
      rw [before i hi, show j=n+(j-n) by omega,after]
      exact (fresh i hi).trans_le (up.monotone (show 1≤j-n by omega))
    have fi : Function.Injective f := by
      intro i j e
      by_cases hi : i≤n <;> by_cases hj : j≤n
      · exact inj i hi j hj ((before i hi).symm.trans (e.trans (before j hj)))
      · exact False.elim ((beyond hi (by omega)).ne e)
      · exact False.elim ((beyond hj (by omega)).ne e.symm)
      · have ee : u (i-n)=u (j-n) := by simpa [f,show ¬i<n by omega,show ¬j<n by omega] using e
        have := up.injective ee
        omega
    have fp (i : ℕ) : 0<f i := by
      by_cases h : i≤n
      · rw [before i h]; exact pos i h
      · simp only [f,if_neg (show ¬i<n by omega)]; exact fib_pos h0 hr _
    have align (k : ℕ) : digitStr (sums f) (n+k) = digitStr f (n+k+2) := by
      induction k with
      | zero =>
        rw [Nat.add_zero,step f (n+1),after]
        have left := agree (a := sums f) (f := sums a) (n:=n) (fun i h => by
          simp [sums,before i (by omega),before (i+1) (by omega)])
        rw [left,sync,agree (a:=f) (f:=a) (n:=n+1) (fun i h => before i (by omega))]
        rfl
      | succ k ih =>
        change digitStr (sums f) ((n+k)+1) = digitStr f ((n+k+2)+1)
        rw [step (sums f) (n+k),step f (n+k+2),ih]
        congr 2
        change f (n+k)+f (n+(k+1)) = f (n+(k+2))
        rw [after,after,after]
    refine ⟨f,⟨fp,fi,?_⟩,before,after 1⟩
    intro N M
    have h := pref (sums f) (show M ≤ n+(N+M) by omega)
    rw [align] at h
    exact List.prefix_or_prefix_of_prefix (pref f (show N ≤ n+(N+M)+2 by omega)) h

  let compat (A B : List ℕ) : Prop := A <+: B ∨ B <+: A
  have digits_start {v : ℕ} (hv : 0<v) : ∃ h t, digits v = h::t ∧ h≠0 := by
    have hne : (Nat.digits 10 v) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hv.ne'
    have h := Nat.getLast_digit_ne_zero 10 hv.ne'
    rw [List.getLast_eq_head_reverse hne] at h
    change (digits v).head _ ≠ 0 at h
    have nz : digits v ≠ [] := fun eq => hne (List.reverse_eq_nil_iff.mp eq)
    exact ⟨(digits v).head nz,(digits v).tail,(List.cons_head_tail nz).symm,h⟩
  have cancel {A B P : List ℕ} : compat (P++A) (P++B) ↔ compat A B := by
    simp [compat]
  have mismatch {d e : ℕ} {x y : List ℕ} (hc : compat (d::x) (e::y)) : d=e := by
    rcases hc with ⟨t,h⟩|⟨t,h⟩ <;> simp_all
  have valid_cuts (f : ℕ → ℕ) (hf : Valid f) (n m : ℕ) :
      compat (digitStr f n) (digitStr (sums f) m) ∧
      (∀ t, digitStr (sums f) m ≠ digitStr f n ++ 0::t) ∧
      (∀ t, digitStr f n ≠ digitStr (sums f) m ++ 0::t) := by
    refine ⟨hf.2.2 n m,?_,?_⟩
    · intro t ht
      obtain ⟨h,r,hr,hn⟩ := digits_start (hf.1 n)
      have hc : compat (digitStr f (n+1)) (digitStr (sums f) m) := hf.2.2 _ _
      rw [step,ht,hr] at hc
      exact hn (mismatch (cancel.mp hc))
    · intro t ht
      have hpos : 0<sums f m := by dsimp [sums]; have := hf.1 m; omega
      obtain ⟨h,r,hr,hn⟩ := digits_start hpos
      have hc : compat (digitStr f n) (digitStr (sums f) (m+1)) := hf.2.2 _ _
      rw [step,ht,hr] at hc
      exact hn (mismatch (cancel.mp hc)).symm

  let put (a : ℕ → ℕ) (n m i : ℕ) := if i=n then m else a i
  have insert_at (a : ℕ → ℕ) (ha : Valid a) (n m r : ℕ)
      (hm : 0 < m) (miss : ∀ i<n, a i≠m)
      (large : ∀ i<n, a i<r) (hmr : m<r)
      (sync : digitStr (sums (put a n m)) n = digitStr (put a n m) (n+1) ++ digits r) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i<n, f i=a i) ∧ f n=m := by
    let b := put a n m
    have pre (i : ℕ) (h : i<n) : b i = a i := by simp [b,put,h.ne]
    have atn : b n=m := by simp [b,put]
    have pos (i : ℕ) (h : i≤n) : 0<b i := by
      rcases lt_or_eq_of_le h with h|rfl
      · rw [pre i h]; exact ha.1 i
      · rwa [atn]
    have fresh (i : ℕ) (h : i≤n) : b i<r := by
      rcases lt_or_eq_of_le h with h|rfl
      · rw [pre i h]; exact large i h
      · rwa [atn]
    have inj (i : ℕ) (hi : i≤n) (j : ℕ) (hj : j≤n) (e : b i=b j) : i=j := by
      rcases lt_or_eq_of_le hi with hi|rfl <;> rcases lt_or_eq_of_le hj with hj|rfl
      · exact ha.2.1 ((pre i hi).symm.trans (e.trans (pre j hj)))
      · exact False.elim (miss i hi ((pre i hi).symm.trans (e.trans atn)))
      · exact False.elim (miss j hj ((pre j hj).symm.trans (e.symm.trans atn)))
      · rfl
    obtain ⟨f,hf,hpre,_⟩ := extend b n r pos inj fresh sync
    exact ⟨f,hf,fun i hi => (hpre i hi.le).trans (pre i hi),(hpre n le_rfl).trans atn⟩

  -- Numeric dominance alone needs a tie condition on lengths.
  let safe (a : ℕ → ℕ) (n r : ℕ) : Prop :=
    digitStr (sums a) n = digitStr a (n+1) ++ digits r ∧
    (∀ i ≤ n, a i < r) ∧
    ((∀ i ≤ n, (digits (a i)).length < (digits r).length) ∨
      (digits (a n)).length = (digits r).length)

  let cut (r x : ℕ) : Prop :=
    ∃ u, digits r = digits x ++ u ∧ ∀ v, u ≠ 0::v

  have len_mono {x y : ℕ} (h : x ≤ y) : (digits x).length ≤ (digits y).length := by
    simp only [digits,List.length_reverse]
    rw [Nat.digits_length_le_iff (by decide : 1<10)]
    exact lt_of_le_of_lt h ((Nat.digits_length_le_iff (by decide : 1<10) y).mp le_rfl)

  have lt_by_len {x y : ℕ} (h : (digits x).length < (digits y).length) : x < y :=
    lt_of_not_ge (fun h' => h.not_ge (len_mono h'))

  have normal {u : List ℕ} (h : ∀ x ∈ u, x < 10) (h0 : ∀ v, u ≠ 0::v) :
      ∃ r, digits r = u := by
    refine ⟨Nat.ofDigits 10 u.reverse, ?_⟩
    unfold digits
    rw [Nat.digits_ofDigits 10 (by decide) _ (by simpa using h) ?_, List.reverse_reverse]
    intro hn
    rw [List.getLast_eq_head_reverse hn]
    cases u with
    | nil => simp at hn
    | cons x l =>
      have hx : x ≠ 0 := by rintro rfl; exact h0 l rfl
      simpa using hx

  have dig_bound (v : ℕ) : ∀ d ∈ digits v, d < 10 := by
    intro d hd
    exact Nat.digits_lt_base (by decide : 1 < 10) (by simpa [digits] using hd : d ∈ Nat.digits 10 v)

  -- A proper cut either preserves a strict length gap or creates one.
  have transition {a : ℕ → ℕ} {n r x : ℕ} (hs : safe a n r) (hp : 0 < a n)
      (hx : 0 < x) (hc : cut r x) :
      ∃ s, (∀ i ≤ n, a i < s) ∧ x < s ∧
      (((∀ i ≤ n, (digits (a i)).length < (digits s).length) ∧
         (digits x).length < (digits s).length) ∨ (digits x).length = (digits s).length) ∧
      digitStr (sums a) n ++ digits (a n + x) =
        digitStr a (n+1) ++ digits x ++ digits s := by
    obtain ⟨hs,hi,hl⟩ := hs
    obtain ⟨u,hu,hn⟩ := hc
    have hy := len_mono (Nat.le_add_left x (a n))
    have hz := len_mono (Nat.le_add_right (a n) x)
    cases u with
    | nil =>
      have hr : r = x := Nat.digits_inj_iff.mp (List.reverse_injective (by simpa [digits] using hu : (Nat.digits 10 r).reverse = (Nat.digits 10 x).reverse))
      subst x
      refine ⟨a n + r, fun i h => (hi i h).trans_le (Nat.le_add_left _ _), by omega, ?_, by rw [hs]⟩
      rcases hy.eq_or_lt with h|h
      · exact Or.inr h
      · exact Or.inl ⟨fun i h' => lt_of_le_of_lt (len_mono (hi i h').le) h,h⟩
    | cons d v =>
      obtain ⟨s,he⟩ := normal (u := (d::v) ++ digits (a n+x)) (by
        intro b hb
        rcases List.mem_append.mp hb with h|h
        · apply dig_bound r b; rw [hu]; exact List.mem_append_right _ h
        · exact dig_bound _ b h) (by
          intro w hw
          have hd := (List.cons.inj hw).1
          exact hn v (by rw [hd]))
      have h1 := congrArg List.length hu
      have h2 := congrArg List.length he
      simp only [List.length_append,List.length_cons] at h1 h2
      have hshort (i : ℕ) (h : i ≤ n) : (digits (a i)).length < (digits s).length := by
        rcases hl with l|l
        · have := l i h; omega
        · have := len_mono (hi i h).le; omega
      have hxs : (digits x).length < (digits s).length := by omega
      refine ⟨s,fun i h => lt_by_len (hshort i h),lt_by_len hxs,Or.inl ⟨hshort,hxs⟩,?_⟩
      rw [hs,hu,he]
      simp only [List.append_assoc]

  have insert_cut {a : ℕ → ℕ} {n r x : ℕ} (hv : Valid a) (hs : safe a n r)
      (hx : 0 < x) (miss : ∀ i ≤ n, a i ≠ x) (hc : cut r x) :
      ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n+1, f i = a i) ∧ f (n+1) = x := by
    obtain ⟨s,hlt,hx',_,he⟩ := transition hs (hv.1 n) hx hc
    apply insert_at a hv (n+1) x s hx (fun i h => miss i (by omega)) (fun i h => hlt i (by omega)) hx'
    have hp (i : ℕ) (h : i ≤ n) : put a (n+1) x i = a i := by
      simp [put,show i ≠ n+1 by omega]
    have hq : put a (n+1) x (n+1) = x := by simp [put]
    have l : digitStr (sums (put a (n+1) x)) n = digitStr (sums a) n :=
      agree (fun i h => by simp [sums,hp i (by omega),hp (i+1) (by omega)])
    have m : digitStr (put a (n+1) x) (n+1) = digitStr a (n+1) :=
      agree (fun i h => hp i (by omega))
    rw [step (sums _) n,step (put _ _ _) (n+1),l,m,hq,show sums (put a (n+1) x) n = a n + x by
      simp only [sums,hp n le_rfl,hq]]
    exact he

  have lex_bound {a : ℕ → ℕ} {n r x : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) (hx : 0 < x) (miss : ∀ i ≤ n, a i ≠ x) (hc : cut r x) :
      a (n+1) ≤ x := by
    obtain ⟨f,hf,he,hx'⟩ := insert_cut hv hs hx miss hc
    rw [ha (n+1)]
    exact Nat.sInf_le ⟨f,hf,he,hx'⟩

  have actual_cut {a : ℕ → ℕ} {n r : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) : cut r (a (n+1)) := by
    have hle : a (n+1) ≤ r := lex_bound ha hv hs ((hv.1 n).trans (hs.2.1 n le_rfl))
      (fun i h => (hs.2.1 i h).ne) ⟨[],by simp,by simp⟩
    have hlen := len_mono hle
    obtain ⟨hc,h0,_⟩ := valid_cuts a hv (n+1+1) n
    rw [step a (n+1),hs.1] at hc h0
    have hpre : digits (a (n+1)) <+: digits r := by
      rcases cancel.mp hc with h|⟨u,hu⟩
      · exact h
      · have ht := congrArg List.length hu
        rw [List.length_append] at ht
        have nil : u = [] := List.length_eq_zero_iff.mp (by omega)
        rw [nil,List.append_nil] at hu
        rw [hu]
    obtain ⟨u,hu⟩ := hpre
    refine ⟨u,hu.symm,fun v he => h0 v ?_⟩
    rw [← hu,he,List.append_assoc]

  have advance {a : ℕ → ℕ} {n r : ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (hs : safe a n r) : ∃ s, safe a (n+1) s := by
    obtain ⟨s,hlt,hx,hl,he⟩ := transition hs (hv.1 n) (hv.1 _) (actual_cut ha hv hs)
    refine ⟨s,?_,?_,?_⟩
    · rw [step (sums a) n,step a (n+1)]
      exact he
    · intro i hi
      rcases lt_or_eq_of_le hi with h|rfl
      · exact hlt i (by omega)
      · exact hx
    · rcases hl with ⟨hl,hl'⟩|h
      · left
        intro i hi
        rcases lt_or_eq_of_le hi with h|rfl
        · exact hl i (by omega)
        · exact hl'
      · exact Or.inr h

  -- Check the seed with the kernel, including all smaller positive candidates.
  let seed (i : ℕ) := [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0

  have seed_extend : ∃ f, Valid f ∧ ∀ i ≤ 11, f i = seed i := by
    have pos : ∀ i : Fin 12, 0 < seed i := by decide
    have inj : ∀ i j : Fin 12, seed i = seed j → i = j := by decide
    have gt : ∀ i : Fin 12, seed i < 9100 := by decide
    have sync : digitStr (sums seed) 11 = digitStr seed 12 ++ digits 9100 := by decide
    obtain ⟨f,hf,hpre,_⟩ := extend seed 11 9100 (fun i hi => pos ⟨i,by omega⟩)
      (fun i hi j hj e => congrArg Fin.val (inj ⟨i,by omega⟩ ⟨j,by omega⟩ e))
      (fun i hi => gt ⟨i,by omega⟩) sync
    exact ⟨f,hf,hpre⟩

  let fits (U V : List ℕ) : Bool :=
    (U.isPrefixOf V && (V.drop U.length).head? != some 0) ||
    (V.isPrefixOf U && (U.drop V.length).head? != some 0)

  have fits_ok (a : ℕ → ℕ) (hv : Valid a) (n m : ℕ) :
      fits (digitStr a n) (digitStr (sums a) m) = true := by
    obtain ⟨hc,h0,h1⟩ := valid_cuts a hv n m
    unfold fits
    rw [Bool.or_eq_true]
    rcases hc with ⟨t,ht⟩|⟨t,ht⟩
    · left
      rw [←ht]
      cases t with
      | nil => simp
      | cons d u =>
        have hd : d ≠ 0 := by rintro rfl; exact h0 u ht.symm
        simp [hd]
    · right
      rw [←ht]
      cases t with
      | nil => simp
      | cons d u =>
        have hd : d ≠ 0 := by rintro rfl; exact h1 u ht.symm
        simp [hd]

  let allowed (n x : ℕ) : Bool :=
    fits (digitStr (put seed n x) (n+1)) (digitStr (sums (put seed n x)) n)

  have rejected : ∀ n : Fin 12, ∀ x : Fin (seed n), 0 < (x : ℕ) →
      allowed n x = true → ∃ i : Fin n, seed i = x := by decide +kernel

  have initial {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) :
      ∀ i ≤ 11, a i = seed i := by
    obtain ⟨f,hf,hpre⟩ := seed_extend
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have high : a n ≤ seed n := by
        rw [ha n]
        exact Nat.sInf_le ⟨f,hf,fun i h => (hpre i (by omega)).trans (ih i h (by omega)).symm,hpre n hn⟩
      by_contra hne
      have low := high.lt_of_ne hne
      have he (i : ℕ) (h : i ≤ n) : put seed n (a n) i = a i := by
        rcases lt_or_eq_of_le h with h'|rfl
        · simp [put,h'.ne,ih i h' (by omega)]
        · simp [put]
      have he' : allowed n (a n) = true := by
        unfold allowed
        have hp : digitStr (put seed n (a n)) (n+1) = digitStr a (n+1) := agree (fun i h => he i (by omega))
        have hq : digitStr (sums (put seed n (a n))) n = digitStr (sums a) n := agree
          (fun i h => by simp only [sums,he i (by omega),he (i+1) (by omega)])
        rw [hp,hq]
        exact fits_ok a hv _ _
      obtain ⟨i,hi⟩ := rejected ⟨n,by omega⟩ ⟨a n,low⟩ (hv.1 n) he'
      have ilt : i.val < n := i.isLt
      have eq := hv.2.1 ((ih i.val ilt (by omega)).trans hi)
      omega

  have first_safe {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) : safe a 11 9100 := by
    have h := initial ha hv
    have sh : digitStr (sums a) 11 = digitStr (sums seed) 11 :=
      agree (fun i hi => by simp only [sums,h i (by omega),h (i+1) (by omega)])
    have th : digitStr a 12 = digitStr seed 12 := agree (fun i hi => h i (by omega))
    have hh : ∀ i : Fin 12, (digits (seed i)).length < (digits 9100).length := by decide
    have ht (i : ℕ) (hi : i ≤ 11) : (digits (a i)).length < (digits 9100).length := by
      rw [h i hi]; exact hh ⟨i,by omega⟩
    refine ⟨?_,fun i hi => lt_by_len (ht i hi),Or.inl ht⟩
    rw [sh,th]
    decide

  have safe_forever {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) (n : ℕ)
      (hn : 11 ≤ n) : ∃ r, safe a n r := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨9100,first_safe ha hv⟩
    | succ n hn ih =>
      obtain ⟨r,hr⟩ := ih
      exact advance ha hv hr

  have queue_rule {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a)
      (n : ℕ) (h : 11 ≤ n) :
      ∃ r, safe a n r ∧ cut r (a (n+1)) ∧
      ∀ x, 0 < x → cut r x → (∀ i ≤ n, a i ≠ x) →
        a (n+1) ≤ x ∧ ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n+1, f i = a i) ∧ f (n+1) = x := by
    obtain ⟨r,hr⟩ := safe_forever ha hv n h
    exact ⟨r,hr,actual_cut ha hv hr,fun x hx hc hm =>
      ⟨lex_bound ha hv hr hx hm hc, insert_cut hv hr hx hm hc⟩⟩

  change digits (a n) = digits m ++ d :: u at he
  cases n with
  | zero => omega
  | succ n =>
      obtain ⟨r,hs,⟨w,hw,_⟩,hl⟩ := queue_rule ha hv n (by omega)
      have hc : cut r m := by
        refine ⟨d :: (u ++ w),?_,by simp [hd]⟩
        rw [hw,he,List.append_assoc,List.cons_append]
      by_contra hno
      have hb := (hl m hm hc (fun i hi h' => hno ⟨i,by omega,h'⟩)).1
      have ht := len_mono hb
      rw [he,List.length_append,List.length_cons] at ht
      omega

/-- Positive lower decimal prefix density of post-seed prefixes `A n`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    ∃ c : ℕ, 0 < c ∧ ∀ n, 10 ^ n ≤ c * (A n).card

/-- Vanishing relative density of zero-ending minimal stuck post-seed prefixes `S0 = o(A)`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    let S0 := fun t => (A t).filter (fun y => y % 10 = 0 ∧
      ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (S0 n).card ≤ (A n).card

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R1.H2 := by
  intro hDens hS0 a ha hv m N hm _ miss
  let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
  have hP0 : P 0 := ⟨12, le_rfl, by simp⟩
  have hdiv : ∀ x, P x → P (x / 10) := by
    intro x hx
    by_cases hx0 : x = 0
    · simpa [hx0] using hx
    obtain ⟨j, hj, hpre⟩ := hx
    have hcons : Nat.digits 10 x = x % 10 :: Nat.digits 10 (x / 10) := by
      have eq := Nat.digits_add 10 (by decide) (x % 10) (x / 10) (Nat.mod_lt x (by decide))
        (by
          by_cases hm' : x % 10 = 0
          · right; omega
          · left; exact hm')
      rwa [Nat.mod_add_div] at eq
    refine ⟨j, hj, List.IsPrefix.trans ?_ hpre⟩
    rw [hcons, List.reverse_cons]
    exact ⟨_, rfl⟩
  obtain ⟨_, _, hlo⟩ := hDens a ha hv
  have hR' := pos_density_implies_R_vanishing P hdiv hlo
  have hgrowth := R_vanishing_implies_growth_windows P hP0 hR'
  have hsparse := S0_and_unweighted_R_implies_B_vanishing P hP0 hdiv (hS0 a ha hv) hR'
  let p := 1 + 10 * m
  let k := (Nat.digits 10 p).length
  have hpos : 0 < p := by unfold p; omega
  have hk : 0 < k := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hpos.ne')
  have hp : p < 10 ^ k := (Nat.digits_length_le_iff (by decide : 1 < 10) p).mp le_rfl
  obtain ⟨n, x, ⟨i, hi, w, hw⟩, hx⟩ := leading_block P hgrowth hsparse k p hk hp
  have hl : (Nat.digits 10 (x % 10 ^ n)).length ≤ n :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
  have hs := Nat.digits_append_zeroes_append_digits (b := 10)
    (k := n - (Nat.digits 10 (x % 10 ^ n)).length) (n := x % 10 ^ n) (by decide) hpos
  rw [Nat.add_sub_of_le hl, ← hx, Nat.mod_add_div] at hs
  have hpm : Nat.digits 10 (x / 10 ^ n) = 1 :: Nat.digits 10 m := by
    rw [hx]
    exact Nat.digits_add 10 (by decide) 1 m (by decide) (Or.inl (by decide))
  rw [hpm] at hs
  rw [← hs, List.reverse_append, List.reverse_cons, List.append_assoc, List.append_assoc] at hw
  obtain ⟨j, _, hj⟩ := guarded_cut ha hv hi (m := m) (by omega) (d := 1) (by decide) hw.symm
  exact ⟨j, le_of_not_gt (fun h => miss j h hj), a, hv, fun _ _ => rfl, hj⟩

end OMA.R_oeis_a301743_R1_H2_R1_H2_R5
