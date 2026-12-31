import OMAReductions.R_oeis_a301743_R1_H2_R4
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# A301743. Weak reverse de Bruijn deficit from right-branching richness and reduced left-prepend comparison

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The weak reverse de Bruijn deficit target is from
`OMAReductions.R_oeis_a301743_R1_H2_R4` (PR #403055), building on
@bjquinn (PR #385781).

Reduces `OMA.R_oeis_a301743_R1_H2_R4.H2` (`∀ L K, ∃ n ≥ K, ∃ M, L * (B n M).card < (A n M).card`)
into two orthogonal hypotheses via the exact 10-to-1 fiber projection of `B (n' + 1) M`:

1. `H1`: finite right-branching richness (`∀ L K, ∃ n ≥ K, ∃ N, L * ((R n N).card + 1) < (A n N).card`,
   already reduced to significant-part and trailing-zero bounds in merged PR #403421).
2. `H2`: reduced `(n')`-digit left-prepend comparison — after discarding the `d = 0`
   transition `x ↦ x / 10` (which automatically preserves `A n M` by decimal prefix closure),
   at some later cutoff `M ≥ max N 13`, the reduced left-prepend deficit `L_bad n' M`
   satisfies `(L_bad n' M).card ≤ c * ((R (n' + 1) N).card + 1)`.

Combining `(B (n' + 1) M).card ≤ 10 * (L_bad n' M).card` with monotonicity
`(A (n' + 1) N).card ≤ (A (n' + 1) M).card` yields `L * (B (n' + 1) M).card < (A (n' + 1) M).card`.
-/

namespace OMA.R_oeis_a301743_R1_H2_R4_H2_R1
open OMA.S_oeis_a301743
open scoped Classical

private theorem digits_div_ten_prefix (x : ℕ) :
    (Nat.digits 10 (x / 10)).reverse <+: (Nat.digits 10 x).reverse := by
  by_cases hx : x < 10
  · rw [Nat.div_eq_of_lt hx, Nat.digits_zero, List.reverse_nil]
    exact List.nil_prefix
  · have hpos : 0 < x := by omega
    have hdef := Nat.digits_def' (by decide : 1 < 10) hpos
    rw [hdef, List.reverse_cons]
    exact ⟨[x % 10], rfl⟩

/-- Finite right-branching richness: at arbitrarily wide samples, the observed
prefix set `A n N` dominates any multiple of `1 + (R n N).card`. -/
def H1 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0 :: v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i + 1)) n = digitStr a (n + 1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n + 1) ∧ (∀ i ≤ n, a i ≠ a (n + 1)) ∧ C r (a (n + 1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n + 1) ≤ x) →
    let P := fun (N x : ℕ) => ∃ i, 12 ≤ i ∧ i < N ∧ D x <+: D (a i)
    let A := fun n N : ℕ => (Finset.range (10^n)).filter (P N)
    let R := fun n N => (A n N).filter (fun x => ∃ d < 10, ¬ P N (10*x+d))
    ∀ L K : ℕ, ∃ n ≥ K, ∃ N : ℕ, L * ((R n N).card + 1) < (A n N).card

/-- Reduced left-prepend vs right-branching comparison on `(n')`-digit quotients. -/
def H2 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0 :: v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i + 1)) n = digitStr a (n + 1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n + 1) ∧ (∀ i ≤ n, a i ≠ a (n + 1)) ∧ C r (a (n + 1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n + 1) ≤ x) →
    let P := fun (N x : ℕ) => ∃ i, 12 ≤ i ∧ i < N ∧ D x <+: D (a i)
    let A := fun n N : ℕ => (Finset.range (10^n)).filter (P N)
    let R := fun n N => (A n N).filter (fun x => ∃ d < 10, ¬ P N (10*x+d))
    let Lbad := fun n' M => (Finset.range (10^n')).filter (fun q =>
      (∃ r < 10, 10 * q + r ∈ A (n' + 1) M) ∧
      (∃ d, 1 ≤ d ∧ d < 10 ∧ q + 10^n' * d ∉ A (n' + 1) M))
    ∃ c : ℕ, ∀ n' N : ℕ, ∃ M ≥ max N 13, (Lbad n' M).card ≤ c * ((R (n' + 1) N).card + 1)

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R4.H2 := by
  intro hrich hcmp a seed law
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let P := fun (N x : ℕ) => ∃ i, 12 ≤ i ∧ i < N ∧ D x <+: D (a i)
  let A := fun n N : ℕ => (Finset.range (10^n)).filter (P N)
  let R := fun n N => (A n N).filter (fun x => ∃ d < 10, ¬ P N (10*x+d))
  let B := fun n N => (A n N).filter (fun x => ∃ d < 10, (x + 10^n * d) / 10 ∉ A n N)
  let Lbad := fun n' M => (Finset.range (10^n')).filter (fun q =>
    (∃ r < 10, 10 * q + r ∈ A (n' + 1) M) ∧
    (∃ d, 1 ≤ d ∧ d < 10 ∧ q + 10^n' * d ∉ A (n' + 1) M))
  obtain ⟨c, hc⟩ := hcmp a seed law
  dsimp only
  intro L K
  obtain ⟨n, hn, N, hN⟩ := hrich a seed law (10 * c * L) (max K 1)
  have hn1 : 1 ≤ n := (le_max_right K 1).trans hn
  have hnK : K ≤ n := (le_max_left K 1).trans hn
  cases n with
  | zero => omega
  | succ n' =>
    obtain ⟨M, hM, hLbad⟩ := hc n' N
    have hNM : N ≤ M := (le_max_left N 13).trans hM
    refine ⟨n' + 1, hnK, M, ?_⟩
    change L * (B (n' + 1) M).card < (A (n' + 1) M).card
    have hB_sub : B (n' + 1) M ⊆
        (Lbad n' M ×ˢ Finset.range 10).image (fun z => 10 * z.1 + z.2) := by
      intro x hx
      obtain ⟨hxA, d, hd10, hnot⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx_rng, hxP⟩ := Finset.mem_filter.mp hxA
      have hx_lt : x < 10 ^ (n' + 1) := Finset.mem_range.mp hx_rng
      have hq_lt : x / 10 < 10 ^ n' := by
        rw [pow_succ'] at hx_lt
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by rw [Nat.mul_comm]; exact hx_lt)
      have hd_ne0 : d ≠ 0 := by
        intro hd0
        subst hd0
        rw [Nat.mul_zero, Nat.add_zero] at hnot
        apply hnot
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.div_le_self x 10) hx_lt), ?_⟩
        obtain ⟨i, hi12, hiM, hpre⟩ := hxP
        exact ⟨i, hi12, hiM, (digits_div_ten_prefix x).trans hpre⟩
      have hdiv_eq : (x + 10 ^ (n' + 1) * d) / 10 = x / 10 + 10 ^ n' * d := by
        have h1 : 10 ^ (n' + 1) * d = 10 * (10 ^ n' * d) := by rw [pow_succ']; ring
        rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 10)]
      rw [hdiv_eq] at hnot
      have hqL : x / 10 ∈ Lbad n' M := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt,
          ⟨x % 10, Nat.mod_lt x (by decide), by rwa [Nat.div_add_mod]⟩,
          ⟨d, by omega, hd10, hnot⟩⟩
      exact Finset.mem_image.mpr ⟨(x / 10, x % 10),
        Finset.mem_product.mpr ⟨hqL, Finset.mem_range.mpr (Nat.mod_lt x (by decide))⟩,
        Nat.div_add_mod x 10⟩
    have hB_le_10L : (B (n' + 1) M).card ≤ 10 * (Lbad n' M).card := by
      have h1 := (Finset.card_le_card hB_sub).trans Finset.card_image_le
      rw [Finset.card_product, Finset.card_range] at h1
      simpa only [Nat.mul_comm] using h1
    have hA_mono : (A (n' + 1) N).card ≤ (A (n' + 1) M).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hx_rng, i, hi12, hiN, hpre⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx_rng, i, hi12, lt_of_lt_of_le hiN hNM, hpre⟩
    have hN' : 10 * c * L * ((R (n' + 1) N).card + 1) < (A (n' + 1) N).card := hN
    have hLbad' : (Lbad n' M).card ≤ c * ((R (n' + 1) N).card + 1) := hLbad
    calc
      L * (B (n' + 1) M).card ≤ L * (10 * (Lbad n' M).card) := Nat.mul_le_mul_left L hB_le_10L
      _ ≤ L * (10 * (c * ((R (n' + 1) N).card + 1))) :=
        Nat.mul_le_mul_left L (Nat.mul_le_mul_left 10 hLbad')
      _ = 10 * c * L * ((R (n' + 1) N).card + 1) := by ring
      _ < (A (n' + 1) N).card := hN'
      _ ≤ (A (n' + 1) M).card := hA_mono

end OMA.R_oeis_a301743_R1_H2_R4_H2_R1
