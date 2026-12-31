import OMAReductions.R_oeis_a266191_R1_H1_R1_H1_R1

/-!
# A266191. Eliminating the two-adic valuation tail via doubly-exponential odd-part sparsity

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R1_H1_R1.H2` (merged PR #400372).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.

We prove an unconditional subset-sum upper bound on two-adic valuations in A266191
without any Fourier analysis or `tBound`: for every `n ≥ 4`,
`padicValNat 2 (a n) < (Nat.log 2 n + 1) * (Nat.log 2 (c_n * c_{n-1} * c_{n-2}) + 2)`,
where `c_k = (a k).divMaxPow 2`.

Consequently, for `d ≥ 20`, any position `i < 11^d + 2` with `2^d ≤ padicValNat 2 (a (i+2))`
must lie within distance 2 of an index whose odd part is at least the doubly-exponential
threshold `2^(2^(d/2))`. Combining this with:
- `H1`: at most `3^d` distinct odd values `≥ 2^(2^(d/2))` appear in `terms (11^d)`, and
- `H2`: every odd part in `terms (11^d)` is bounded by `2^(3^d)`,
every odd ray appears at most `16 * (d + 1) * 3^d` times, yielding at most
`48 * (d + 1) * 9^d ≤ 10^d` high-valuation positions for all `d ≥ 80`.
Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open Classical

/-- Sparsity of distinct actual odd values above the doubly-exponential threshold
`2^(2^(d/2))` in `terms (11^d)`. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    ((terms (11^d)).toFinset.filter (fun x => Odd x ∧ 2^(2^(d/2)) ≤ x)).card ≤ 3^d

/-- Sub-triply-exponential envelope on odd parts appearing in `terms (11^d)`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ i : ℕ, i < 11^d + 2 →
    (a (i + 2)).divMaxPow 2 < 2^(3^d)

lemma two_mul_lt_two_pow_log_add_two (c : ℕ) :
    2 * c < 2 ^ (Nat.log 2 c + 2) := by
  have hlt : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide) c
  rw [show Nat.log 2 c + 2 = (Nat.log 2 c + 1) + 1 by omega, pow_succ]
  omega

private def blockSum (L : ℕ) (s : Finset ℕ) : ℕ :=
  ∑ i ∈ s, 2 ^ (i * L)

private lemma blockSum_step {L k : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range (k + 1)) :
    s.erase k ⊆ Finset.range k ∧
    blockSum L s = blockSum L (s.erase k) + if k ∈ s then 2 ^ (k * L) else 0 := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [Finset.mem_erase] at hi
    have hlt := Finset.mem_range.mp (hs hi.2)
    exact Finset.mem_range.mpr (by omega)
  · unfold blockSum
    by_cases hmem : k ∈ s
    · rw [if_pos hmem, add_comm, Finset.add_sum_erase s (fun i => 2 ^ (i * L)) hmem]
    · rw [if_neg hmem, add_zero, Finset.erase_eq_of_notMem hmem]

private lemma blockSum_fib_and_bound {c L : ℕ} (hgap : 2 * c < 2 ^ L)
    (hfib : IsFibbinary c) :
    ∀ k : ℕ, ∀ s : Finset ℕ, s ⊆ Finset.range k →
      2 * (blockSum L s * c) < 2 ^ (k * L) ∧ IsFibbinary (blockSum L s * c) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have hse : s = ∅ := Finset.subset_empty.mp (by simpa using hs)
    subst hse
    simp only [blockSum, Finset.sum_empty, zero_mul, mul_zero, pow_zero]
    exact ⟨by decide, by unfold IsFibbinary; decide⟩
  | succ k ih =>
    intro s hs
    obtain ⟨hs', hsp⟩ := blockSum_step (L := L) hs
    obtain ⟨ihb, ihf⟩ := ih (s.erase k) hs'
    rw [hsp, add_mul]
    by_cases hmem : k ∈ s
    · rw [if_pos hmem]
      refine ⟨?_, ?_⟩
      · calc 2 * (blockSum L (s.erase k) * c + 2 ^ (k * L) * c)
            = 2 * (blockSum L (s.erase k) * c) + 2 ^ (k * L) * (2 * c) := by ring
          _ < 2 ^ (k * L) + 2 ^ (k * L) * (2 ^ L - 1) := by
              have h1 : 2 * c ≤ 2 ^ L - 1 := by omega
              have h2 := Nat.mul_le_mul_left (2 ^ (k * L)) h1
              omega
          _ = 2 ^ ((k + 1) * L) := by
              have hpow : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
              rw [add_mul, one_mul, pow_add]
              zify [hpow]
              ring
      · exact fib_join ihf hfib ihb
    · rw [if_neg hmem, zero_mul, add_zero]
      refine ⟨?_, ihf⟩
      exact lt_of_lt_of_le ihb
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right L (by omega)))

private lemma v2_pow_bound {i : ℕ} :
    let u := (a (i + 4)).divMaxPow 2
    let P := (a (i + 3)).divMaxPow 2 * (a (i + 2)).divMaxPow 2
    let L := Nat.log 2 (u * P) + 2
    padicValNat 2 (a (i + 4)) < (Nat.log 2 (i + 4) + 1) * L := by
  intro u P L
  by_contra! hle
  set m := Nat.log 2 (i + 4) + 1
  have hu_pos : 0 < u := (core_odd (positive (i + 2))).pos
  have hc_pos : 0 < u * P :=
    Nat.mul_pos hu_pos (Nat.mul_pos (core_odd (positive (i + 1))).pos (core_odd (positive i)).pos)
  have hgap : 2 * (u * P) < 2 ^ L := two_mul_lt_two_pow_log_add_two (u * P)
  have hfib_base : IsFibbinary (u * P) := by
    have ht := core_fib (choice_spec i).2.2
    rw [core_mul (Nat.mul_pos (positive (i + 2)) (positive (i + 1))) (positive i),
      core_mul (positive (i + 2)) (positive (i + 1)), mul_assoc] at ht
    exact ht
  have hlt_pow : ∀ k : ℕ, ∀ s : Finset ℕ, s ⊆ Finset.range k → blockSum L s < 2 ^ (k * L) := by
    intro k s hs
    have h := (blockSum_fib_and_bound hgap hfib_base k s hs).1
    have h1 : blockSum L s ≤ 2 * (blockSum L s * (u * P)) := by nlinarith
    exact lt_of_le_of_lt h1 h
  have hinj_bs : ∀ k : ℕ, Set.InjOn (blockSum L) (Finset.range k).powerset := by
    intro k
    induction k with
    | zero =>
      intro s1 h1 s2 h2 _
      have hs1 := Finset.mem_powerset.mp h1
      have hs2 := Finset.mem_powerset.mp h2
      ext x
      constructor
      · intro hx; exact (Finset.notMem_empty x (by simpa using hs1 hx)).elim
      · intro hx; exact (Finset.notMem_empty x (by simpa using hs2 hx)).elim
    | succ k ih =>
      intro s1 h1 s2 h2 heq
      have hs1 := Finset.mem_powerset.mp h1
      have hs2 := Finset.mem_powerset.mp h2
      obtain ⟨hs1', hsp1⟩ := blockSum_step (L := L) hs1
      obtain ⟨hs2', hsp2⟩ := blockSum_step (L := L) hs2
      have hb1 := hlt_pow k (s1.erase k) hs1'
      have hb2 := hlt_pow k (s2.erase k) hs2'
      rw [hsp1, hsp2] at heq
      have hiff : k ∈ s1 ↔ k ∈ s2 := by
        constructor
        · intro hm1; by_contra hm2; rw [if_pos hm1, if_neg hm2] at heq; omega
        · intro hm2; by_contra hm1; rw [if_neg hm1, if_pos hm2] at heq; omega
      have herase_eq : blockSum L (s1.erase k) = blockSum L (s2.erase k) := by
        by_cases hm1 : k ∈ s1
        · have hm2 := hiff.mp hm1
          rw [if_pos hm1, if_pos hm2] at heq; omega
        · have hm2 : k ∉ s2 := fun h => hm1 (hiff.mpr h)
          rw [if_neg hm1, if_neg hm2] at heq; omega
      have hs_eq : s1.erase k = s2.erase k :=
        ih (Finset.mem_powerset.mpr hs1') (Finset.mem_powerset.mpr hs2') herase_eq
      ext x
      by_cases hxk : x = k
      · subst hxk; exact hiff
      · have := congrArg (fun t : Finset ℕ => x ∈ t) hs_eq
        simpa [Finset.mem_erase, hxk] using this
  let F : Finset (Finset ℕ) := (Finset.range m).powerset.erase ∅
  let g : Finset ℕ → ℕ := fun s => blockSum L s * u
  have hmaps : ∀ s ∈ F, g s ∈ (terms i).toFinset := by
    intro s hs
    have hs_mem := Finset.mem_erase.mp hs
    have hs_sub : s ⊆ Finset.range m := Finset.mem_powerset.mp hs_mem.2
    have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs_mem.1
    obtain ⟨j0, hj0⟩ := hs_ne
    have hbs_pos : 0 < blockSum L s := by
      have h1 : 2 ^ (j0 * L) ≤ blockSum L s :=
        Finset.single_le_sum (f := fun j => 2 ^ (j * L)) (fun _ _ => Nat.zero_le _) hj0
      exact lt_of_lt_of_le (by positivity) h1
    have hg_pos : 0 < g s := Nat.mul_pos hbs_pos hu_pos
    have hg_lt : g s < a (i + 4) := by
      have hbs_lt : blockSum L s < 2 ^ (m * L) := hlt_pow m s hs_sub
      have hpow_le : 2 ^ (m * L) ≤ 2 ^ padicValNat 2 (a (i + 4)) :=
        Nat.pow_le_pow_right (by decide) hle
      have hspec : 2 ^ padicValNat 2 (a (i + 4)) * u = a (i + 4) :=
        Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 4))
      calc g s = blockSum L s * u := rfl
        _ < 2 ^ (m * L) * u := Nat.mul_lt_mul_of_pos_right hbs_lt hu_pos
        _ ≤ 2 ^ padicValNat 2 (a (i + 4)) * u := Nat.mul_le_mul_right u hpow_le
        _ = a (i + 4) := hspec
    have hg_fib : IsFibbinary (g s * (a (i + 2) * a (i + 3))) := by
      have hfib_s := (blockSum_fib_and_bound hgap hfib_base m s hs_sub).2
      have hprod : g s * (a (i + 2) * a (i + 3)) =
          (blockSum L s * (u * P)) *
            2 ^ (padicValNat 2 (a (i + 2)) + padicValNat 2 (a (i + 3))) := by
        have h2 := Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 2))
        have h3 := Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 3))
        calc g s * (a (i + 2) * a (i + 3))
            = (blockSum L s * u) *
              ((2 ^ padicValNat 2 (a (i + 2)) * (a (i + 2)).divMaxPow 2) *
               (2 ^ padicValNat 2 (a (i + 3)) * (a (i + 3)).divMaxPow 2)) := by
                rw [h2, h3]
          _ = (blockSum L s * (u * ((a (i + 3)).divMaxPow 2 * (a (i + 2)).divMaxPow 2))) *
              (2 ^ padicValNat 2 (a (i + 2)) * 2 ^ padicValNat 2 (a (i + 3))) := by ring
          _ = (blockSum L s * (u * P)) *
              2 ^ (padicValNat 2 (a (i + 2)) + padicValNat 2 (a (i + 3))) := by
                rw [pow_add]
      rw [hprod, fib_scale]
      exact hfib_s
    refine List.mem_toFinset.mpr ?_
    by_contra hnot
    have hle_a := (winner hg_pos hnot hg_fib).2
    omega
  have hinj_g : Set.InjOn g F := by
    intro s1 h1 s2 h2 heq
    have hbs_eq : blockSum L s1 = blockSum L s2 := Nat.mul_right_cancel hu_pos heq
    exact hinj_bs m (Finset.mem_erase.mp h1).2 (Finset.mem_erase.mp h2).2 hbs_eq
  have hF_card : F.card = 2 ^ m - 1 := by
    have hemp : (∅ : Finset ℕ) ∈ (Finset.range m).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [Finset.card_erase_of_mem hemp, Finset.card_powerset, Finset.card_range]
  have hpow_gt : i + 4 < 2 ^ m := Nat.lt_pow_succ_log_self (by decide) (i + 4)
  have hcard_le : F.card ≤ i + 3 := by
    calc F.card = (F.image g).card := (Finset.card_image_of_injOn hinj_g).symm
      _ ≤ (terms i).toFinset.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ ≤ (terms i).length := List.toFinset_card_le _
      _ = i + 3 := len i
  omega

private lemma pow_two_half_strong (k : ℕ) (hk : 10 ≤ k) :
    16 * (2 * k + 2) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

private lemma sixteen_mul_le_two_pow_half (d : ℕ) (hd : 20 ≤ d) :
    16 * (d + 1) ≤ 2 ^ (d - d / 2) := by
  have hk : 10 ≤ d - d / 2 := by omega
  have h1 := pow_two_half_strong (d - d / 2) hk
  have h2 : d + 1 ≤ 2 * (d - d / 2) + 2 := by omega
  omega

private lemma nine_pow_bound (d : ℕ) (hd : 80 ≤ d) :
    48 * (d + 1) * 9 ^ d ≤ 10 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hstep : 48 * (d + 1 + 1) * 9 ^ (d + 1) ≤ 10 * (48 * (d + 1) * 9 ^ d) := by
      rw [pow_succ]
      have hlin : 9 * (d + 2) ≤ 10 * (d + 1) := by omega
      calc 48 * (d + 1 + 1) * (9 ^ d * 9)
          = 48 * (9 * (d + 2)) * 9 ^ d := by ring
        _ ≤ 48 * (10 * (d + 1)) * 9 ^ d :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 48 hlin)
        _ = 10 * (48 * (d + 1) * 9 ^ d) := by ring
    calc 48 * (d + 1 + 1) * 9 ^ (d + 1)
        ≤ 10 * (48 * (d + 1) * 9 ^ d) := hstep
      _ ≤ 10 * 10 ^ d := Nat.mul_le_mul_left 10 ih
      _ = 10 ^ (d + 1) := by rw [pow_succ']

private lemma log2_lt {x k : ℕ} (hk : 0 < k) (hx : x < 2 ^ k) : Nat.log 2 x < k := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [hk]
  · exact (Nat.log_lt_iff_lt_pow (by decide) hx0.ne').mpr hx

private lemma log_bound_eleven (d n : ℕ) (hn : n ≤ 11 ^ d + 3) :
    Nat.log 2 n + 1 ≤ 4 * d + 4 := by
  have h11 : 11 ^ d ≤ 16 ^ d := Nat.pow_le_pow_left (by decide) d
  have h16 : 16 ^ d = 2 ^ (4 * d) := by rw [pow_mul]; norm_num
  have hlt : n < 2 ^ (4 * d + 4) := by
    have h4 : 2 ^ (4 * d + 4) = 16 * 2 ^ (4 * d) := by rw [pow_add]; ring
    have hp : 1 ≤ 2 ^ (4 * d) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hlog : Nat.log 2 n < 4 * d + 4 := log2_lt (by omega) hlt
  omega

/-- Reducing `OMA.R_oeis_a266191_R1_H1_R1_H1_R1.H2` to doubly-exponential odd-value
sparsity (`H1`) and a sub-triply-exponential odd-part envelope (`H2`). -/
theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨D1, hD1⟩ ⟨D2, hD2⟩
  refine ⟨max (max D1 D2) 80, fun d hd => ?_⟩
  have hd1 : D1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd2 : D2 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd80 : 80 ≤ d := le_trans (le_max_right _ _) hd
  have hA : ((terms (11^d)).toFinset.filter (fun x => Odd x ∧ 2^(2^(d/2)) ≤ x)).card ≤ 3^d :=
    hD1 d hd1
  have hEnv : ∀ i : ℕ, i < 11^d + 2 → (a (i + 2)).divMaxPow 2 < 2^(3^d) := hD2 d hd2
  let I := Finset.range (11^d + 2)
  let T := I.filter (fun i => 2^d ≤ padicValNat 2 (a (i + 2)))
  let B := I.filter (fun j => 2^(2^(d/2)) ≤ (a (j + 2)).divMaxPow 2)
  let A := (terms (11^d)).toFinset.filter (fun x => Odd x ∧ 2^(2^(d/2)) ≤ x)
  let M := 16 * (d + 1) * 3^d
  have hv_all : ∀ j ∈ I, padicValNat 2 (a (j + 2)) < M := by
    intro j hj
    have hjlt : j < 11^d + 2 := Finset.mem_range.mp hj
    match j with
    | 0 =>
      rw [two]
      have hv2 : padicValNat 2 2 = 1 := by simp
      rw [hv2]
      have h3 : 1 ≤ 3^d := Nat.one_le_pow d 3 (by decide)
      dsimp [M]; nlinarith
    | 1 =>
      rw [show 1 + 2 = 3 by rfl, three]
      have hv3 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      rw [hv3]
      have h3 : 1 ≤ 3^d := Nat.one_le_pow d 3 (by decide)
      dsimp [M]; positivity
    | j' + 2 =>
      have hbound := v2_pow_bound (i := j')
      dsimp only at hbound
      have hlogn : Nat.log 2 (j' + 4) + 1 ≤ 4 * d + 4 :=
        log_bound_eleven d (j' + 4) (by omega)
      have hc0 : (a (j' + 4)).divMaxPow 2 < 2^(3^d) := hEnv (j' + 2) hjlt
      have hc1 : (a (j' + 3)).divMaxPow 2 < 2^(3^d) := hEnv (j' + 1) (by omega)
      have hc2 : (a (j' + 2)).divMaxPow 2 < 2^(3^d) := hEnv j' (by omega)
      have hprod_lt : (a (j' + 4)).divMaxPow 2 *
          ((a (j' + 3)).divMaxPow 2 * (a (j' + 2)).divMaxPow 2) < 2^(3 * 3^d) := by
        have h1 : (a (j' + 3)).divMaxPow 2 * (a (j' + 2)).divMaxPow 2 < 2^(3^d) * 2^(3^d) :=
          Nat.mul_lt_mul_of_lt_of_lt hc1 hc2
        have h2 : (a (j' + 4)).divMaxPow 2 *
            ((a (j' + 3)).divMaxPow 2 * (a (j' + 2)).divMaxPow 2) <
            2^(3^d) * (2^(3^d) * 2^(3^d)) :=
          Nat.mul_lt_mul_of_lt_of_lt hc0 h1
        have hpow : 2^(3^d) * (2^(3^d) * 2^(3^d)) = 2^(3 * 3^d) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        rwa [hpow] at h2
      have hlogp : Nat.log 2 ((a (j' + 4)).divMaxPow 2 *
          ((a (j' + 3)).divMaxPow 2 * (a (j' + 2)).divMaxPow 2)) < 3 * 3^d :=
        log2_lt (by positivity) hprod_lt
      have h3ge : 2 ≤ 3^d := by
        have : 3^1 ≤ 3^d := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hL : Nat.log 2 ((a (j' + 4)).divMaxPow 2 *
          ((a (j' + 3)).divMaxPow 2 * (a (j' + 2)).divMaxPow 2)) + 2 ≤ 4 * 3^d := by omega
      have hmul : (Nat.log 2 (j' + 4) + 1) *
          (Nat.log 2 ((a (j' + 4)).divMaxPow 2 *
            ((a (j' + 3)).divMaxPow 2 * (a (j' + 2)).divMaxPow 2)) + 2) ≤
          (4 * d + 4) * (4 * 3^d) :=
        Nat.mul_le_mul hlogn hL
      have hM : (4 * d + 4) * (4 * 3^d) = M := by dsimp [M]; ring
      exact lt_of_lt_of_le hbound (hmul.trans_eq hM)
  have hB_card : B.card ≤ M * 3^d := by
    have hinj : B.card ≤ (Finset.range M ×ˢ A).card := by
      apply Finset.card_le_card_of_injOn
        (fun j => (padicValNat 2 (a (j + 2)), (a (j + 2)).divMaxPow 2))
      · intro j hj
        obtain ⟨hjI, hbig⟩ := Finset.mem_filter.mp hj
        have hjlt : j < 11^d + 2 := Finset.mem_range.mp hjI
        have ho : Odd ((a (j + 2)).divMaxPow 2) := core_odd (positive j)
        have hm : (a (j + 2)).divMaxPow 2 ∈ terms (11^d) := by
          apply core_mem _ _ (padicValNat 2 (a (j + 2))) ho.pos
          rw [Nat.pow_padicValNat_mul_divMaxPow]
          exact mem_index (i := j + 1) (by omega)
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hv_all j hjI),
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm, ho, hbig⟩⟩
      · intro i _ j _ heq
        have hi := Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 2))
        have hj := Nat.pow_padicValNat_mul_divMaxPow 2 (a (j + 2))
        exact injective_shift (hi.symm.trans
          ((congrArg (fun p : ℕ × ℕ => 2 ^ p.1 * p.2) heq).trans hj))
    rw [Finset.card_product, Finset.card_range] at hinj
    exact hinj.trans (Nat.mul_le_mul_left M hA)
  have hT_sub : T ⊆ B ∪ B.image (· + 1) ∪ B.image (· + 2) := by
    intro i hi
    obtain ⟨hiI, hv⟩ := Finset.mem_filter.mp hi
    have hilt : i < 11^d + 2 := Finset.mem_range.mp hiI
    have hi2 : 2 ≤ i := by
      by_contra hlt
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [two] at hv
        have hv2 : padicValNat 2 2 = 1 := by simp
        have h2d : 2 ≤ 2^d := by
          have : 2^1 ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        omega
      · rw [show 1 + 2 = 3 by rfl, three] at hv
        have hv3 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
        have h2d : 1 ≤ 2^d := Nat.one_le_pow d 2 (by decide)
        omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi2
    have hbound := v2_pow_bound (i := k)
    dsimp only at hbound
    have hlogn : Nat.log 2 (k + 4) + 1 ≤ 4 * d + 4 :=
      log_bound_eleven d (k + 4) (by omega)
    by_contra hnot
    have hc0 : (a (k + 4)).divMaxPow 2 < 2^(2^(d/2)) := by
      by_contra! hge
      exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hiI, hge⟩)))
    have hc1 : (a (k + 3)).divMaxPow 2 < 2^(2^(d/2)) := by
      by_contra! hge
      have hmemB : k + 1 ∈ B :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
      exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k + 1, hmemB, rfl⟩)))
    have hc2 : (a (k + 2)).divMaxPow 2 < 2^(2^(d/2)) := by
      by_contra! hge
      have hmemB : k ∈ B :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
      exact hnot (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, hmemB, rfl⟩))
    have hprod_lt : (a (k + 4)).divMaxPow 2 *
        ((a (k + 3)).divMaxPow 2 * (a (k + 2)).divMaxPow 2) < 2^(3 * 2^(d/2)) := by
      have h1 := Nat.mul_lt_mul_of_lt_of_lt hc1 hc2
      have h2 := Nat.mul_lt_mul_of_lt_of_lt hc0 h1
      have hpow : 2^(2^(d/2)) * (2^(2^(d/2)) * 2^(2^(d/2))) = 2^(3 * 2^(d/2)) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      rwa [hpow] at h2
    have hlogp : Nat.log 2 ((a (k + 4)).divMaxPow 2 *
        ((a (k + 3)).divMaxPow 2 * (a (k + 2)).divMaxPow 2)) < 3 * 2^(d/2) :=
      log2_lt (by positivity) hprod_lt
    have h2half : 2 ≤ 2^(d/2) := by
      have : 2^1 ≤ 2^(d/2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hL : Nat.log 2 ((a (k + 4)).divMaxPow 2 *
        ((a (k + 3)).divMaxPow 2 * (a (k + 2)).divMaxPow 2)) + 2 ≤ 4 * 2^(d/2) := by omega
    have hmul : (Nat.log 2 (k + 4) + 1) *
        (Nat.log 2 ((a (k + 4)).divMaxPow 2 *
          ((a (k + 3)).divMaxPow 2 * (a (k + 2)).divMaxPow 2)) + 2) ≤
        16 * (d + 1) * 2^(d/2) := by
      calc (Nat.log 2 (k + 4) + 1) * _
          ≤ (4 * d + 4) * (4 * 2^(d/2)) := Nat.mul_le_mul hlogn hL
        _ = 16 * (d + 1) * 2^(d/2) := by ring
    have hhalf := sixteen_mul_le_two_pow_half d (by omega)
    have hle2d : 16 * (d + 1) * 2^(d/2) ≤ 2^d := by
      calc 16 * (d + 1) * 2^(d/2)
          ≤ 2^(d - d/2) * 2^(d/2) := Nat.mul_le_mul_right _ hhalf
        _ = 2^d := by rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self d 2)]
    rw [show k + 2 + 2 = k + 4 by omega] at hv
    omega
  have hT_card : T.card ≤ 3 * B.card := by
    calc T.card ≤ (B ∪ B.image (· + 1) ∪ B.image (· + 2)).card := Finset.card_le_card hT_sub
      _ ≤ (B ∪ B.image (· + 1)).card + (B.image (· + 2)).card := Finset.card_union_le _ _
      _ ≤ B.card + (B.image (· + 1)).card + (B.image (· + 2)).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ B.card + B.card + B.card :=
          Nat.add_le_add (Nat.add_le_add_left Finset.card_image_le _) Finset.card_image_le
      _ = 3 * B.card := by ring
  calc T.card ≤ 3 * B.card := hT_card
    _ ≤ 3 * (M * 3^d) := Nat.mul_le_mul_left 3 hB_card
    _ = 48 * (d + 1) * 9^d := by
        dsimp [M]
        have h9 : 3^d * 3^d = 9^d := by rw [← mul_pow]; norm_num
        calc 3 * (16 * (d + 1) * 3^d * 3^d)
            = 48 * (d + 1) * (3^d * 3^d) := by ring
          _ = 48 * (d + 1) * 9^d := by rw [h9]
    _ ≤ 10^d := nine_pow_bound d hd80

end OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R1
