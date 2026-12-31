import OMAStatements.S_oeis_a102379_c2
import Mathlib

/-!
* `split` undoes `merge` on partitions into odd parts (`split_merge`), and `merge` of such a partition has distinct parts
  (`merge_nodup`). By Euler's theorem (`Nat.Partition.card_odds_eq_card_distincts`) the two kinds are equally many, so `merge`
  is onto, and it undoes `split` on partitions into distinct parts (`merge_split`).
* A binary partition into odd parts is `1 + ... + 1`, and the only binary partition into distinct parts is its image. For
  `n > 1` these two are exchanged and all others are fixed, so `b n + 2` is the number `B n` of binary partitions (`b_add_two`).
* `B (2 m + 1) = B (2 m)` and `B (2 m + 2) = B (2 m + 1) + B (m + 1)`: take off a part 1, or halve all parts. This gives
  `B (2 n) = 2 a(n) + 2` by the recurrence of `a` (`B_eq`).
-/

namespace OMA.S_oeis_a102379_c2

open Finset Nat.Partition
open Multiset hiding mem_filter mem_singleton filter_filter

/-! ### Glaisher's bijection -/

private lemma fac {d : ℕ} (hd : Odd d) (i : ℕ) : (2 ^ i * d).factorization 2 = i := by
  rw [Nat.factorization_mul (by positivity) hd.pos.ne']
  simp [Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hd.not_two_dvd_nat]

private lemma split_list {d : ℕ} (hd : Odd d) (L : List ℕ) :
    split ((L.map fun i => 2 ^ i * d : List ℕ) : Multiset ℕ) = replicate (L.map fun i => 2 ^ i).sum d := by
  induction L <;> simp_all [split, fac hd, replicate_add, ← cons_coe]

private lemma split_merge {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) : split (merge s) = s := by
  rw [merge]
  conv_rhs => rw [← toFinset_sum_count_nsmul_eq s]
  refine (map_sum (⟨⟨split, rfl⟩, fun _ _ => add_bind ..⟩ : Multiset ℕ →+ Multiset ℕ) _ _).trans
    (sum_congr rfl fun d hd => ?_)
  exact (split_list (h d (mem_toFinset.1 hd)) _).trans (by simp [nsmul_singleton])

private lemma merge_nodup {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) : (merge s).Nodup := by
  replace h : ∀ d ∈ s.dedup, Odd d := fun d hd => h d (mem_dedup.1 hd)
  change (s.dedup.bind fun d => (((s.count d).bitIndices.map fun i => 2 ^ i * d : List ℕ) : Multiset ℕ)).Nodup
  refine nodup_bind.2 ⟨fun d hd => coe_nodup.2 (Nat.bitIndices_nodup.map
    ((mul_left_injective₀ (h d hd).pos.ne').comp (Nat.pow_right_injective le_rfl))),
    s.nodup_dedup.pairwise fun d hd e he hne => disjoint_left.2 fun {x} hx hx' => hne ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, -, hj⟩ := List.mem_map.1 hx'
  rw [← Nat.ordCompl_pow_mul_of_not_dvd i Nat.prime_two (h d hd).not_two_dvd_nat, ← hj,
    Nat.ordCompl_pow_mul_of_not_dvd j Nat.prime_two (h e he).not_two_dvd_nat]

private lemma merge_sum (s : Multiset ℕ) : (merge s).sum = s.sum := by
  rw [merge, sum_multiset_count s]
  exact (map_sum sumAddMonoidHom _ _).trans (sum_congr rfl fun d _ => by simp [List.sum_map_mul_right])

private lemma mem_merge {s : Multiset ℕ} {x : ℕ} (hx : x ∈ merge s) : ∃ d ∈ s, ∃ i, 2 ^ i * d = x := by
  simp [merge, mem_sum] at hx
  obtain ⟨d, hd, i, -, h⟩ := hx
  exact ⟨d, hd, i, h⟩

private lemma split_sum' (s : Multiset ℕ) : (split s).sum = s.sum := by
  simp [split, sum_bind, Nat.ordProj_mul_ordCompl_eq_self]

private lemma split_odd {s : Multiset ℕ} (h : ∀ x ∈ s, 0 < x) : ∀ y ∈ split s, Odd y := fun y hy => by
  obtain ⟨x, hx, hy⟩ := mem_bind.1 hy
  rw [eq_of_mem_replicate hy]
  exact Nat.not_even_iff_odd.1 fun e => Nat.not_dvd_ordCompl Nat.prime_two (h x hx).ne' e.two_dvd

private def mergeP {n : ℕ} (p : n.Partition) : n.Partition :=
  ⟨merge p.parts, fun hx => by
    obtain ⟨d, hd, i, rfl⟩ := mem_merge hx
    have := p.parts_pos hd
    positivity, (merge_sum _).trans p.parts_sum⟩

private def splitP {n : ℕ} (p : n.Partition) : n.Partition :=
  ⟨split p.parts, fun hx => (split_odd (fun _ h => p.parts_pos h) _ hx).pos, (split_sum' _).trans p.parts_sum⟩

private lemma merge_split {n : ℕ} (p : n.Partition) (h : p.parts.Nodup) : merge (split p.parts) = p.parts := by
  have ho : ∀ q ∈ odds n, ∀ x ∈ q.parts, Odd x := by simp [odds, restricted]
  obtain ⟨q, hq, rfl⟩ := surjOn_of_injOn_of_card_le (s := odds n) (t := distincts n) mergeP
    (fun q hq => mem_filter.2 ⟨mem_univ _, merge_nodup (ho q hq)⟩)
    (Set.LeftInvOn.injOn (f₁' := splitP) fun q hq => Nat.Partition.ext (split_merge (ho q hq)))
    (card_odds_eq_card_distincts n).ge (mem_filter.2 ⟨mem_univ _, h⟩)
  exact congrArg merge (split_merge (ho q hq))

private lemma split_of_odd {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) : split s = s := by
  refine (bind_congr fun x hx => ?_).trans ((s.bind_singleton id).trans s.map_id)
  simp [Nat.factorization_eq_zero_of_not_dvd (h x hx).not_two_dvd_nat, replicate_one]

private lemma g_odd {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) : glaisher s = merge s := if_pos h

private lemma g_nodup {n : ℕ} (p : n.Partition) (h : p.parts.Nodup) : glaisher p.parts = split p.parts := by
  rw [glaisher, if_pos h, ite_eq_right_iff]
  intro ho
  simpa only [split_of_odd ho] using merge_split p h

private lemma g_part {n : ℕ} (p : n.Partition) : ∃ q : n.Partition, q.parts = glaisher p.parts := by
  unfold glaisher
  split_ifs
  exacts [⟨mergeP p, rfl⟩, ⟨splitP p, rfl⟩, ⟨p, rfl⟩]

private lemma g_g {n : ℕ} (p : n.Partition) : glaisher (glaisher p.parts) = p.parts := by
  by_cases ho : ∀ x ∈ p.parts, Odd x
  · rw [g_odd ho]
    exact (g_nodup (mergeP p) (merge_nodup ho)).trans (split_merge ho)
  by_cases hn : p.parts.Nodup
  · rw [g_nodup p hn, g_odd (split_odd fun _ h => p.parts_pos h), merge_split p hn]
  simp [glaisher, ho, hn]

private lemma g_iff {n : ℕ} (p : n.Partition) : (∀ x ∈ p.parts, Odd x) ↔ (glaisher p.parts).Nodup := by
  refine ⟨fun ho => g_odd ho ▸ merge_nodup ho, fun h => ?_⟩
  obtain ⟨q, hq⟩ := g_part p
  rw [← g_g p, ← hq, g_nodup q (hq ▸ h)]
  exact split_odd fun _ h => q.parts_pos h

private lemma g_iff' {n : ℕ} (p : n.Partition) : p.parts.Nodup ↔ ∀ x ∈ glaisher p.parts, Odd x := by
  obtain ⟨q, hq⟩ := g_part p
  rw [← hq, g_iff q, hq, g_g]

/-! ### Binary partitions -/

private def Bin (s : Multiset ℕ) : Prop := ∀ x ∈ s, ∃ k, x = 2 ^ k

open Classical in
/-- The number of binary partitions of `n`. -/
private noncomputable def B (n : ℕ) : ℕ := #{p : n.Partition | Bin p.parts}

private def ones (n : ℕ) : n.Partition :=
  ⟨replicate n 1, fun hx => eq_of_mem_replicate hx ▸ one_pos, by simp⟩

private lemma split_bin {n : ℕ} (p : n.Partition) (h : Bin p.parts) : split p.parts = (ones n).parts := by
  have h1 : ∀ y ∈ split p.parts, y = 1 := fun y hy => by
    obtain ⟨x, hx, hy⟩ := mem_bind.1 hy
    obtain ⟨k, rfl⟩ := h x hx
    rw [eq_of_mem_replicate hy, Nat.ordCompl_self_pow Nat.prime_two]
  refine eq_replicate.2 ⟨?_, h1⟩
  have h2 := split_sum' p.parts
  rw [eq_replicate_card.2 h1] at h2
  simpa [p.parts_sum] using h2

private lemma b_add_two {n : ℕ} (hn : 1 < n) : b n + 2 = B n := by
  classical
  have ho : ∀ x ∈ (ones n).parts, Odd x := fun x hx => eq_of_mem_replicate hx ▸ odd_one
  have h1 : glaisher (ones n).parts = merge (ones n).parts := g_odd ho
  have h2 : glaisher (merge (ones n).parts) = (ones n).parts := by rw [← h1, g_g]
  have hne : ones n ≠ mergeP (ones n) := fun h =>
    hn.not_ge (List.nodup_replicate.1 (by rw [h]; exact merge_nodup ho : (ones n).parts.Nodup))
  have hE : ({p : n.Partition | Bin p.parts ∧ ¬glaisher p.parts = p.parts} : Finset _) = {ones n, mergeP (ones n)} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h, hf⟩
      by_cases ho : ∀ x ∈ p.parts, Odd x
      · exact .inl (Nat.Partition.ext ((split_of_odd ho).symm.trans (split_bin p h)))
      by_cases hd : p.parts.Nodup
      · exact .inr (Nat.Partition.ext ((merge_split p hd).symm.trans (congrArg merge (split_bin p h))))
      exact absurd (by simp [glaisher, ho, hd]) hf
    · rintro (rfl | rfl)
      · exact ⟨fun x hx => ⟨0, eq_of_mem_replicate hx⟩,
          fun h => hne (Nat.Partition.ext (h1.symm.trans h).symm)⟩
      · refine ⟨fun x hx => ?_, fun h => hne (Nat.Partition.ext (h.symm.trans h2).symm)⟩
        obtain ⟨d, hd, i, rfl⟩ := mem_merge (s := (ones n).parts) hx
        exact ⟨i, by rw [eq_of_mem_replicate hd, mul_one]⟩
  rw [B, ← card_filter_add_card_filter_not (fun p : n.Partition => glaisher p.parts = p.parts), filter_filter,
    filter_filter, hE, card_pair hne, b, Fintype.card_subtype]
  congr

private lemma b_one : b 1 = 1 := by
  have h : ∀ p : Nat.Partition 1, (∀ x ∈ p.parts, ∃ k, x = 2 ^ k) ∧ glaisher p.parts = p.parts := fun p => by
    obtain ⟨q, hq⟩ := g_part p
    exact ⟨fun x hx => ⟨0, by simpa using hx⟩, by rw [← hq, Subsingleton.elim q p]⟩
  classical
  rw [b, Fintype.card_eq_one_iff]
  exact ⟨⟨default, h _⟩, fun _ => Subsingleton.elim _ _⟩

/-! ### The recurrence -/

open Classical in
private lemma B_with (n : ℕ) : #{p : (n + 1).Partition | Bin p.parts ∧ 1 ∈ p.parts} = B n := by
  unfold B
  let e := partitionWithPartEquiv le_rfl (Nat.le_add_left 1 n)
  exact card_bij' (fun p hp => e ⟨p, (mem_filter.1 hp).2.2⟩) (fun q _ => (e.symm q).1)
    (fun p hp => mem_filter.2 ⟨mem_univ _, fun x hx => (mem_filter.1 hp).2.1 x (mem_of_mem_erase hx)⟩)
    (fun q hq => mem_filter.2 ⟨mem_univ _, forall_mem_cons.2 ⟨⟨0, rfl⟩, (mem_filter.1 hq).2⟩,
      mem_cons_self ..⟩)
    (fun p _ => congrArg Subtype.val (e.symm_apply_apply _)) (fun q _ => e.apply_symm_apply q)

private lemma bin_even {s : Multiset ℕ} (h : Bin s) (h1 : 1 ∉ s) : (s.map (· / 2)).map (2 * ·) = s := by
  rw [Multiset.map_map]
  refine (map_congr rfl fun x hx => ?_).trans s.map_id'
  obtain ⟨_ | k, rfl⟩ := h x hx
  exacts [absurd hx h1, Nat.mul_div_cancel' (dvd_pow_self _ k.succ_ne_zero)]

private lemma sum_two (s : Multiset ℕ) : (s.map (2 * ·)).sum = 2 * s.sum :=
  sum_map_mul_left.trans (by rw [map_id'])

open Classical in
private lemma B_without_odd (n : ℕ) : #{p : (2 * n + 1).Partition | Bin p.parts ∧ 1 ∉ p.parts} = 0 :=
  card_eq_zero.2 <| filter_eq_empty_iff.2 fun p _ ⟨h, h1⟩ => by
    have h2 := p.parts_sum
    rw [← bin_even h h1, sum_two] at h2
    omega

open Classical in
private lemma B_without_even (n : ℕ) : #{p : (2 * n).Partition | Bin p.parts ∧ 1 ∉ p.parts} = B n := by
  symm
  unfold B
  refine card_bij (fun p _ => ⟨p.parts.map (2 * ·), fun hx => ?_, by rw [sum_two, p.parts_sum]⟩) (fun p hp => ?_)
    (fun p _ q _ h => Nat.Partition.ext
      (map_injective (mul_right_injective₀ two_ne_zero) (congrArg Nat.Partition.parts h)))
    (fun q hq => ?_)
  · obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    have := p.parts_pos hy
    omega
  · refine mem_filter.2 ⟨mem_univ _, forall_mem_map_iff.2 fun y hy => ?_, fun hx => ?_⟩
    · obtain ⟨k, rfl⟩ := (mem_filter.1 hp).2 y hy
      exact ⟨k + 1, (pow_succ' ..).symm⟩
    · obtain ⟨y, -, h⟩ := mem_map.1 hx
      omega
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hq
    have e := bin_even h1 h2
    have m : ∀ x ∈ q.parts.map (· / 2), 2 * x ∈ q.parts := fun x hx => e ▸ mem_map_of_mem _ hx
    have hs := q.parts_sum
    rw [← e, sum_two] at hs
    refine ⟨⟨q.parts.map (· / 2), fun hx => ?_, by omega⟩, mem_filter.2 ⟨mem_univ _, fun x hx => ?_⟩,
      Nat.Partition.ext e⟩
    · have := q.parts_pos (m _ hx)
      omega
    · obtain ⟨_ | k, hk⟩ := h1 _ (m x hx)
      · omega
      · exact ⟨k, by rw [pow_succ'] at hk; omega⟩

open Classical in
private lemma B_parts (n : ℕ) :
    B n = #{p : n.Partition | Bin p.parts ∧ 1 ∈ p.parts} + #{p : n.Partition | Bin p.parts ∧ 1 ∉ p.parts} := by
  simp only [B, ← filter_filter, card_filter_add_card_filter_not]

private lemma B_odd (n : ℕ) : B (2 * n + 1) = B (2 * n) := by
  rw [B_parts, B_with, B_without_odd, add_zero]

private lemma B_even (n : ℕ) : B (2 * (n + 1)) = B (2 * n) + B (n + 1) := by
  rw [B_parts, B_without_even, ← B_odd]
  exact congrArg (· + _) (B_with (2 * n + 1))

private lemma B_zero : B 0 = 1 := by simp [B, Bin]

private lemma a_rec {n : ℕ} (h : 1 < n) : a n = a (n - 1) + a (n / 2) + 1 := by
  rw [a, dif_neg (by omega)]

private lemma a_one : a 1 = 0 := by rw [a, dif_pos le_rfl]

private lemma B_eq : ∀ n, 0 < n → B (2 * n) = 2 * a n + 2
  | 1, _ => by
    have h : B 1 = B 0 := B_odd 0
    rw [B_even]
    simp [h, B_zero, a_one]
  | m + 2, _ => by
    have h : B (m + 2) = B (2 * ((m + 2) / 2)) := by
      rcases Nat.even_or_odd' (m + 2) with ⟨c, hc | hc⟩ <;> rw [hc] <;> simp [B_odd, Nat.mul_add_div]
    rw [B_even, h, B_eq (m + 1) (by omega), B_eq ((m + 2) / 2) (by omega), a_rec (n := m + 2) (by omega)]
    simp
    omega

end OMA.S_oeis_a102379_c2

open OMA.S_oeis_a102379_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a102379_c2.main := by
  refine ⟨fun n p => ⟨g_part p, g_g p, g_iff p, g_iff' p⟩, b_one, fun n hn => ?_, ?_⟩
  · have := b_add_two (n := 2 * n) (by omega)
    have := b_add_two (n := 2 * n + 1) (by omega)
    have := B_eq n (by omega)
    have := B_odd n
    omega
  · simp [List.range_succ, a_rec, a_one]
