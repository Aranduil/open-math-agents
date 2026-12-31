import OMAReductions.R_oeis_a301743_R1_H2_R1_H2_R2
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# A301743. Raw-stream disjunctivity from finite right-branching richness and reduced left-prepend comparison

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The raw-stream disjunctivity target `OMA.R_oeis_a301743_R1_H2_R1_H2_R2.H1` was
merged in PR #403423, and the reverse de Bruijn cylinder transfer follows
PR #400172 and PR #403055.

Reduces `OMA.R_oeis_a301743_R1_H2_R1_H2_R2.H1` WITHOUT assuming `FullGrowth` or
re-deriving the finite queue law:

1. Given any finite decimal word `w` (`∀ d ∈ w, d < 10`), let `q = ofDigits 10 (1 :: w).reverse`
   (`0 < q`, `D q = 1 :: w`, width `k = w.length + 1`).
2. Combining `H1` (finite right-branching richness) with `H2` (reduced left-prepend
   comparison after discarding the automatic `d = 0` shift `x ↦ x / 10`) via the
   exact 10-to-1 fiber projection `(B (n' + 1) M).card ≤ 10 * (Lbad n' M).card`
   produces `n ≥ k` and `M` with `10^k * (B n M).card < (A n M).card`.
3. The reverse de Bruijn cylinder covering lemma (`covers`) then finds `x ∈ A n M`
   with `x / 10^(n - k) = q`, yielding `w <:+: 1 :: w = D q <+: D x <+: D (a j) <:+: digitStr a (j + 1)`.
-/

namespace OMA.R_oeis_a301743_R1_H2_R1_H2_R2_H1_R1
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

private theorem transfer {b n k : ℕ} (hb : 1 < b) (hk : k < n) (S B : Finset ℕ)
    (move : ∀ x ∈ S, x ∉ B → ∀ d < b, (x + b ^ n * d) / b ∈ S)
    (p d : ℕ) (hd : d < b) :
    (S.filter (fun x => x / b ^ (n - k) = p)).card ≤ B.card +
      b * (S.filter (fun x => x / b ^ (n - (k + 1)) = p + b ^ k * d)).card := by
  let C := S.filter (fun x => x / b ^ (n - (k + 1)) = p + b ^ k * d)
  let T := (Finset.range b ×ˢ C).image (fun z => z.1 + b * z.2 - b ^ n * d)
  have sub : S.filter (fun x => x / b ^ (n - k) = p) ⊆ B ∪ T := by
    intro x hx
    obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
    by_cases hex : x ∈ B
    · exact Finset.mem_union_left _ hex
    have hx' : (x + b ^ n * d) / b ∈ C := by
      refine Finset.mem_filter.mpr ⟨move x hx hex d hd, ?_⟩
      have hn : b * b ^ (n - (k + 1)) = b ^ (n - k) := by
        rw [← pow_succ', show n - (k + 1) + 1 = n - k by omega]
      have he : b ^ n * d = b ^ (n - k) * (b ^ k * d) := by
        rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le]
      rw [Nat.div_div_eq_div_mul, hn, he, Nat.add_mul_div_left _ _ (by positivity), hp]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨((x + b ^ n * d) % b, (x + b ^ n * d) / b), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hx'⟩,
        (show (x + b ^ n * d) % b + b * ((x + b ^ n * d) / b) - b ^ n * d = x by
          rw [Nat.mod_add_div, Nat.add_sub_cancel])⟩)
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ?_ _))
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range]

private theorem cylinder_bound {b n : ℕ} (hb : 1 < b) (S B : Finset ℕ)
    (width : ∀ x ∈ S, x < b ^ n)
    (move : ∀ x ∈ S, x ∉ B → ∀ d < b, (x + b ^ n * d) / b ∈ S)
    {k p : ℕ} (hk : k ≤ n) (hp : p < b ^ k) :
    (b - 1) * S.card + B.card ≤
      b ^ k * ((b - 1) * (S.filter (fun x => x / b ^ (n - k) = p)).card + B.card) := by
  induction k generalizing p with
  | zero =>
    simp only [pow_zero] at hp
    have eq : S.filter (fun x => x / b ^ (n - 0) = p) = S := by
      apply Finset.filter_true_of_mem
      intro x hx
      rw [Nat.sub_zero, Nat.div_eq_of_lt (width x hx)]
      omega
    rw [eq, pow_zero, one_mul]
  | succ k ih =>
    have d : p / b ^ k < b := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [← pow_succ']; exact hp)
    have step := transfer hb hk (S := S) (B := B) move (p % b ^ k) _ d
    rw [Nat.mod_add_div] at step
    refine (ih (by omega) (Nat.mod_lt p (by positivity))).trans ?_
    rw [pow_succ, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have h : (b - 1) * B.card + B.card = b * B.card := by
      rw [← Nat.succ_mul, show (b - 1).succ = b by omega]
    have z := Nat.mul_le_mul_left (b - 1) step
    rw [Nat.mul_add, Nat.mul_left_comm (b - 1) b] at z
    rw [Nat.mul_add b]
    omega

private theorem covers {b n k : ℕ} (hb : 1 < b) (S B : Finset ℕ)
    (width : ∀ x ∈ S, x < b ^ n)
    (move : ∀ x ∈ S, x ∉ B → ∀ d < b, (x + b ^ n * d) / b ∈ S)
    (hk : k ≤ n) (small : b ^ k * B.card < (b - 1) * S.card + B.card)
    {p : ℕ} (hp : p < b ^ k) : ∃ x ∈ S, x / b ^ (n - k) = p := by
  have h := cylinder_bound hb S B width move hk hp
  by_contra no
  have he : S.filter (fun x => x / b ^ (n - k) = p) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun ⟨hx, hq⟩ => no ⟨x, hx, hq⟩
  rw [he, Finset.card_empty, Nat.mul_zero, Nat.zero_add] at h
  exact small.not_ge h

private theorem digitStr_succ (f : ℕ → ℕ) (n : ℕ) :
    digitStr f (n + 1) = digitStr f n ++ (Nat.digits 10 (f n)).reverse := by
  unfold digitStr
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

/-- Finite right-branching richness: at arbitrarily wide samples, the observed
post-seed prefix set `A n N` dominates any multiple of `1 + (R n N).card`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    let D := fun x : ℕ => (Nat.digits 10 x).reverse
    let P := fun (N x : ℕ) => ∃ i, 12 ≤ i ∧ i < N ∧ D x <+: D (a i)
    let A := fun n N : ℕ => (Finset.range (10 ^ n)).filter (P N)
    let R := fun n N => (A n N).filter (fun x => ∃ d < 10, ¬ P N (10 * x + d))
    ∀ L K : ℕ, ∃ n ≥ K, ∃ N : ℕ, L * ((R n N).card + 1) < (A n N).card

/-- Reduced left-prepend comparison: after discarding the automatic `d = 0` shift
`x ↦ x / 10`, at some later cutoff `M ≥ max N 13`, the `(n')`-digit reduced
left-prepend deficit `Lbad n' M` is bounded by `c * ((R (n' + 1) N).card + 1)`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    let D := fun x : ℕ => (Nat.digits 10 x).reverse
    let P := fun (N x : ℕ) => ∃ i, 12 ≤ i ∧ i < N ∧ D x <+: D (a i)
    let A := fun n N : ℕ => (Finset.range (10 ^ n)).filter (P N)
    let R := fun n N => (A n N).filter (fun x => ∃ d < 10, ¬ P N (10 * x + d))
    let Lbad := fun n' M => (Finset.range (10 ^ n')).filter (fun q =>
      (∃ r < 10, 10 * q + r ∈ A (n' + 1) M) ∧
      (∃ d, 1 ≤ d ∧ d < 10 ∧ q + 10 ^ n' * d ∉ A (n' + 1) M))
    ∃ c : ℕ, ∀ n' N : ℕ, ∃ M ≥ max N 13, (Lbad n' M).card ≤ c * ((R (n' + 1) N).card + 1)

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R1_H2_R2.H1 := by
  intro hrich hcmp a ha hv w hw
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let P := fun (N x : ℕ) => ∃ i, 12 ≤ i ∧ i < N ∧ D x <+: D (a i)
  let A := fun n N : ℕ => (Finset.range (10 ^ n)).filter (P N)
  let R := fun n N => (A n N).filter (fun x => ∃ d < 10, ¬ P N (10 * x + d))
  let B := fun n N => (A n N).filter (fun x => ∃ d < 10, (x + 10 ^ n * d) / 10 ∉ A n N)
  let Lbad := fun n' M => (Finset.range (10 ^ n')).filter (fun q =>
    (∃ r < 10, 10 * q + r ∈ A (n' + 1) M) ∧
    (∃ d, 1 ≤ d ∧ d < 10 ∧ q + 10 ^ n' * d ∉ A (n' + 1) M))
  obtain ⟨c, hc⟩ := hcmp a ha hv
  let q := Nat.ofDigits 10 (1 :: w).reverse
  have hvalid : ∀ d ∈ (1 :: w).reverse, d < 10 := by
    intro d hd
    have hd' : d ∈ 1 :: w := List.mem_reverse.mp hd
    rcases List.mem_cons.mp hd' with rfl | hmem
    · decide
    · exact hw d hmem
  have hne : (1 :: w).reverse ≠ [] := by simp
  have hlast : (1 :: w).reverse.getLast hne ≠ 0 := by rw [List.getLast_reverse]; simp
  have hdig_q : Nat.digits 10 q = (1 :: w).reverse :=
    Nat.digits_ofDigits 10 (by decide : 1 < 10) (1 :: w).reverse hvalid (fun _ => hlast)
  have hDq : D q = 1 :: w := by dsimp only [D]; rw [hdig_q, List.reverse_reverse]
  have hq_pos : 0 < q := by
    by_contra! h0
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.digits_zero] at hdig_q
    exact hne hdig_q.symm
  let k := w.length + 1
  have hq_len : (Nat.digits 10 q).length = k := by
    rw [hdig_q, List.length_reverse, List.length_cons]
  have hq_lt : q < 10 ^ k :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) q).mp (by omega)
  obtain ⟨n, hnk, N, hN⟩ := hrich a ha hv (10 * c * 10 ^ k) k
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  cases n with
  | zero => omega
  | succ n' =>
    obtain ⟨M, hM, hLbad⟩ := hc n' N
    have hNM : N ≤ M := (le_max_left N 13).trans hM
    have hB_sub : B (n' + 1) M ⊆
        (Lbad n' M ×ˢ Finset.range 10).image (fun z => 10 * z.1 + z.2) := by
      intro x hx
      simp only [B, Finset.mem_filter] at hx
      obtain ⟨hxA, d, hd10, hnot⟩ := hx
      obtain ⟨hx_rng, hxP⟩ := Finset.mem_filter.mp hxA
      have hx_lt : x < 10 ^ (n' + 1) := Finset.mem_range.mp hx_rng
      have hq'_lt : x / 10 < 10 ^ n' := by
        rw [pow_succ'] at hx_lt
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by rw [Nat.mul_comm]; exact hx_lt)
      have hd_ne0 : d ≠ 0 := by
        intro hd0
        subst hd0
        apply hnot
        have hdiv_eq : (x + 10 ^ (n' + 1) * 0) / 10 = x / 10 := by simp
        rw [hdiv_eq]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        obtain ⟨i, hi12, hiM, hpre⟩ := hxP
        exact ⟨i, hi12, hiM, (digits_div_ten_prefix x).trans hpre⟩
      have hshift_eq : (x + 10 ^ (n' + 1) * d) / 10 = x / 10 + 10 ^ n' * d := by
        have hpow : 10 ^ (n' + 1) * d = 10 * (10 ^ n' * d) := by rw [pow_succ']; ring
        rw [hpow, Nat.add_mul_div_left _ _ (by decide : 0 < 10)]
      have hx_mem : 10 * (x / 10) + x % 10 ∈ A (n' + 1) M := by
        rwa [Nat.div_add_mod x 10]
      have hq'_mem : x / 10 ∈ Lbad n' M := by
        simp only [Lbad, Finset.mem_filter, Finset.mem_range]
        refine ⟨hq'_lt, ⟨x % 10, Nat.mod_lt x (by decide), hx_mem⟩,
          ⟨d, by omega, hd10, ?_⟩⟩
        rwa [← hshift_eq]
      exact Finset.mem_image.mpr ⟨(x / 10, x % 10),
        Finset.mem_product.mpr ⟨hq'_mem, Finset.mem_range.mpr (Nat.mod_lt x (by decide))⟩,
        Nat.div_add_mod x 10⟩
    have hB_le : (B (n' + 1) M).card ≤ 10 * (Lbad n' M).card := by
      refine (Finset.card_le_card hB_sub).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_product, Finset.card_range, Nat.mul_comm]
    have hA_mono : (A (n' + 1) N).card ≤ (A (n' + 1) M).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hx_rng, i, hi12, hiN, hpre⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx_rng, i, hi12, hiN.trans_le hNM, hpre⟩
    have hLbad' : (Lbad n' M).card ≤ c * ((R (n' + 1) N).card + 1) := by
      convert hLbad using 2
    have hN' : 10 * c * 10 ^ k * ((R (n' + 1) N).card + 1) < (A (n' + 1) N).card := by
      convert hN using 2
    have hsmall : 10 ^ k * (B (n' + 1) M).card < (10 - 1) * (A (n' + 1) M).card + (B (n' + 1) M).card := by
      have h1 : 10 ^ k * (B (n' + 1) M).card ≤ 10 ^ k * (10 * (c * ((R (n' + 1) N).card + 1))) :=
        Nat.mul_le_mul_left _ (hB_le.trans (Nat.mul_le_mul_left 10 hLbad'))
      have h2 : 10 ^ k * (10 * (c * ((R (n' + 1) N).card + 1))) =
          10 * c * 10 ^ k * ((R (n' + 1) N).card + 1) := by ring
      omega
    have hmove : ∀ x ∈ A (n' + 1) M, x ∉ B (n' + 1) M →
        ∀ d < 10, (x + 10 ^ (n' + 1) * d) / 10 ∈ A (n' + 1) M := by
      intro x hx hgood d hd
      by_contra hnot
      apply hgood
      simp only [B, Finset.mem_filter]
      exact ⟨hx, d, hd, hnot⟩
    obtain ⟨x, hxA, hdiv⟩ := covers (by decide : 1 < 10) (A (n' + 1) M) (B (n' + 1) M)
      (fun _ hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1) hmove hnk hsmall hq_lt
    obtain ⟨j, _, _, hjpre⟩ := (Finset.mem_filter.mp hxA).2
    have hl : (Nat.digits 10 (x % 10 ^ (n' + 1 - k))).length ≤ n' + 1 - k :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
    have ht := Nat.digits_append_zeroes_append_digits (b := 10)
      (k := n' + 1 - k - (Nat.digits 10 (x % 10 ^ (n' + 1 - k))).length)
      (n := x % 10 ^ (n' + 1 - k)) (by decide) hq_pos
    rw [Nat.add_sub_of_le hl, ← hdiv, Nat.mod_add_div, hdiv] at ht
    have hq_pre_x : D q <+: D x := by
      refine ⟨(Nat.digits 10 (x % 10 ^ (n' + 1 - k)) ++
        List.replicate (n' + 1 - k - (Nat.digits 10 (x % 10 ^ (n' + 1 - k))).length) 0).reverse, ?_⟩
      dsimp only [D]
      rw [← List.reverse_append, ht]
    have hw_in_aj : w <:+: D (a j) := by
      obtain ⟨rest, hrest⟩ := hq_pre_x.trans hjpre
      rw [hDq] at hrest
      exact ⟨[1], rest, by rw [← hrest]; simp⟩
    refine ⟨j + 1, ?_⟩
    obtain ⟨u, v, huv⟩ := hw_in_aj
    dsimp only [D] at huv
    exact ⟨digitStr a j ++ u, v, by rw [digitStr_succ a j, ← huv]; simp [List.append_assoc]⟩

end OMA.R_oeis_a301743_R1_H2_R1_H2_R2_H1_R1
