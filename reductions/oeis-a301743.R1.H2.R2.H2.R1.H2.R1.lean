import OMAReductions.R_oeis_a301743_R1_H2_R2_H2_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# A301743. Reduced left-prepend deficit and eventual stabilization of right branching

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The two-direction shift comparison target is from
`OMAReductions.R_oeis_a301743_R1_H2_R2_H2_R1`, building on @bjquinn (PR #385781).

Reduces `OMA.R_oeis_a301743_R1_H2_R2_H2_R1.H2` (comparing the late reverse de Bruijn
deficit `B n M` against the earlier right-branching deficit `R n N`) to two
orthogonal components using the exact 10-to-1 fiber projection of `B (n' + 1) M`:

1. For `M ≥ 13`, the `d = 0` reverse transition `x ↦ x / 10` ALWAYS stays inside
   `A n M` (by decimal prefix closure), and for `d ∈ {1, …, 9}`, `(x + 10^(n'+1)*d) / 10
   = x / 10 + 10^n' * d` depends only on `q = x / 10 < 10^n'`. Hence
   `B 0 M = ∅` and `(B (n' + 1) M).card ≤ 10 * (L n' M).card`, where `L n' M` tracks
   missing nonzero left-prepends on `(n')`-digit quotients.
2. `H1`: same-time comparison `(L n' M).card ≤ c₁ * ((R (n' + 1) M).card + 1)`
   infinitely often at each width `n' + 1` (decoupled from any earlier time `N`).
3. `H2`: eventual non-explosion of right-branching deficit `(R n M).card ≤ c₂ * ((R n N).card + 1)`
   for all sufficiently large `M ≥ M₀` at each fixed `(n, N)` (purely about right
   extensions, with no left-prepending assumption).
-/

namespace OMA.R_oeis_a301743_R1_H2_R2_H2_R1_H2_R1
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

/-- Same-time comparison between the reduced `(n')`-digit left-prepend deficit
and the same-time right-branching deficit at width `n' + 1`. -/
def H1 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i+1)) n = digitStr a (n+1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n+1) ∧ (∀ i ≤ n, a i ≠ a (n+1)) ∧ C r (a (n+1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n+1) ≤ x) →
    let P := fun (N x : ℕ) => ∃ i, 12 ≤ i ∧ i < N ∧ D x <+: D (a i)
    let A := fun n N : ℕ => (Finset.range (10^n)).filter (P N)
    let R := fun n N => (A n N).filter (fun x => ∃ d < 10, ¬ P N (10*x+d))
    let L := fun n' M => (Finset.range (10^n')).filter (fun q =>
      (∃ r < 10, 10 * q + r ∈ A (n' + 1) M) ∧
      (∃ d, 1 ≤ d ∧ d < 10 ∧ q + 10^n' * d ∉ A (n' + 1) M))
    ∃ c₁ : ℕ, ∀ n' N₀ : ℕ, ∃ M ≥ max N₀ 13, (L n' M).card ≤ c₁ * ((R (n' + 1) M).card + 1)

/-- Eventual stabilization of the right-branching deficit at each fixed width
and starting cutoff. -/
def H2 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i+1)) n = digitStr a (n+1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n+1) ∧ (∀ i ≤ n, a i ≠ a (n+1)) ∧ C r (a (n+1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n+1) ≤ x) →
    let P := fun (N x : ℕ) => ∃ i, 12 ≤ i ∧ i < N ∧ D x <+: D (a i)
    let A := fun n N : ℕ => (Finset.range (10^n)).filter (P N)
    let R := fun n N => (A n N).filter (fun x => ∃ d < 10, ¬ P N (10*x+d))
    ∃ c₂ : ℕ, ∀ n N : ℕ, ∃ M₀ ≥ N, ∀ M ≥ M₀, (R n M).card ≤ c₂ * ((R n N).card + 1)

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R2_H2_R1.H2 := by
  intro hsame hstab a seed law
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let P := fun (N x : ℕ) => ∃ i, 12 ≤ i ∧ i < N ∧ D x <+: D (a i)
  let A := fun n N : ℕ => (Finset.range (10^n)).filter (P N)
  let R := fun n N => (A n N).filter (fun x => ∃ d < 10, ¬ P N (10*x+d))
  let B := fun n N => (A n N).filter (fun x => ∃ d < 10, (x + 10^n*d)/10 ∉ A n N)
  let L := fun n' M => (Finset.range (10^n')).filter (fun q =>
    (∃ r < 10, 10 * q + r ∈ A (n' + 1) M) ∧
    (∃ d, 1 ≤ d ∧ d < 10 ∧ q + 10^n' * d ∉ A (n' + 1) M))
  obtain ⟨c₁, hc₁⟩ := hsame a seed law
  obtain ⟨c₂, hc₂⟩ := hstab a seed law
  refine ⟨10 * c₁ * (c₂ + 1), ?_⟩
  intro n N
  cases n with
  | zero =>
    let M := max N 13
    refine ⟨M, le_max_left N 13, ?_⟩
    have hB0 : B 0 M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxA, d, hd10, hnot⟩ := Finset.mem_filter.mp hx
      have hx0 : x = 0 := by
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hxA).1
        simp at hlt; exact hlt
      have hdiv0 : (x + 10 ^ 0 * d) / 10 = 0 := by
        rw [hx0, pow_zero, Nat.zero_add, one_mul]
        exact Nat.div_eq_of_lt hd10
      rw [hdiv0] at hnot
      have h0in : 0 ∈ A 0 M := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), 12, le_rfl, ?_, ?_⟩
        · dsimp only [M]; omega
        · simp [D]
      exact hnot h0in
    change (B 0 M).card ≤ 10 * c₁ * (c₂ + 1) * ((R 0 N).card + 1)
    rw [hB0, Finset.card_empty]
    exact Nat.zero_le _
  | succ n' =>
    obtain ⟨M₀, hM₀N, hM₀⟩ := hc₂ (n' + 1) N
    obtain ⟨M, hMM₀, hL⟩ := hc₁ n' M₀
    have hMN : N ≤ M := hM₀N.trans ((le_max_left M₀ 13).trans hMM₀)
    have hM13 : 13 ≤ M := (le_max_right M₀ 13).trans hMM₀
    have hM_ge_M₀ : M₀ ≤ M := (le_max_left M₀ 13).trans hMM₀
    refine ⟨M, hMN, ?_⟩
    change (B (n' + 1) M).card ≤ 10 * c₁ * (c₂ + 1) * ((R (n' + 1) N).card + 1)
    have hB_sub : B (n' + 1) M ⊆
        (L n' M ×ˢ Finset.range 10).image (fun z => 10 * z.1 + z.2) := by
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
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.div_le_self x 10) hx_lt), ?_⟩
        obtain ⟨i, hi12, hiM, hpre⟩ := hxP
        exact ⟨i, hi12, hiM, (digits_div_ten_prefix x).trans hpre⟩
      have hdiv_eq : (x + 10 ^ (n' + 1) * d) / 10 = x / 10 + 10 ^ n' * d := by
        have h1 : 10 ^ (n' + 1) * d = 10 * (10 ^ n' * d) := by rw [pow_succ']; ring
        rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 10)]
      rw [hdiv_eq] at hnot
      have hqL : x / 10 ∈ L n' M := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt,
          ⟨x % 10, Nat.mod_lt x (by decide), by rwa [Nat.div_add_mod]⟩,
          ⟨d, by omega, hd10, hnot⟩⟩
      exact Finset.mem_image.mpr ⟨(x / 10, x % 10),
        Finset.mem_product.mpr ⟨hqL, Finset.mem_range.mpr (Nat.mod_lt x (by decide))⟩,
        Nat.div_add_mod x 10⟩
    have hB_le_10L : (B (n' + 1) M).card ≤ 10 * (L n' M).card := by
      have h1 := (Finset.card_le_card hB_sub).trans Finset.card_image_le
      rw [Finset.card_product, Finset.card_range] at h1
      simpa only [Nat.mul_comm] using h1
    have hR_le : (R (n' + 1) M).card ≤ c₂ * ((R (n' + 1) N).card + 1) := hM₀ M hM_ge_M₀
    have hL' : (L n' M).card ≤ c₁ * ((R (n' + 1) M).card + 1) := hL
    have h1 : (R (n' + 1) M).card + 1 ≤ (c₂ + 1) * ((R (n' + 1) N).card + 1) := by nlinarith
    calc
      (B (n' + 1) M).card ≤ 10 * (L n' M).card := hB_le_10L
      _ ≤ 10 * (c₁ * ((R (n' + 1) M).card + 1)) := Nat.mul_le_mul_left 10 hL'
      _ ≤ 10 * (c₁ * ((c₂ + 1) * ((R (n' + 1) N).card + 1))) :=
        Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left c₁ h1)
      _ = 10 * c₁ * (c₂ + 1) * ((R (n' + 1) N).card + 1) := by ring

end OMA.R_oeis_a301743_R1_H2_R2_H2_R1_H2_R1
