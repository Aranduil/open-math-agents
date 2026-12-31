import OMAReductions.R_oeis_a330996_R1
import Mathlib

/-!
# The partition identities of hypothesis H2 of reduction oeis-a330996.R1

* Convolution: every partition of `n` splits uniquely as `μ + μ + ν` with `ν` into distinct
  parts (write each multiplicity `c` as `2 * (c / 2) + c % 2`), so
  `p n = ∑ j ≤ n / 2, p j * q (n - 2 * j)`.
* Doubling: `p (j + 1) ≤ 2 * p j`, by an injection of the partitions of `j + 1` into two copies
  of the partitions of `j`: erase a part `1` if there is one, otherwise trade one part `m` for
  `m - 1` ones (the number of ones then gives back `m`).
* Positivity: the one-part partition of `n` has distinct parts.
-/

open Finset in
theorem OMA.solution : OMA.R_oeis_a330996_R1.H2 := by
  refine ⟨fun n => ?_, fun j => ?_,
    fun n => card_pos.mpr ⟨.indiscrete n, mem_filter.mpr ⟨mem_univ _, (Multiset.nodup_singleton n).filter _⟩⟩⟩
  · refine (card_bij (s := (range (n / 2 + 1)).sigma fun j =>
        (univ : Finset (Nat.Partition j)) ×ˢ Nat.Partition.distincts (n - 2 * j)) (t := univ)
      (fun a ha => (⟨a.2.1.parts + a.2.1.parts + a.2.2.parts, fun hi => ?_, ?_⟩ : Nat.Partition n))
      (fun _ _ => mem_univ _) ?_ ?_).symm.trans (by simp; rfl)
    · simp at hi
      exact hi.elim a.2.1.parts_pos a.2.2.parts_pos
    · simp [Nat.Partition.parts_sum] at ha ⊢
      omega
    · rintro ⟨j, μ, ν⟩ ha ⟨k, μ', ν'⟩ ha' h
      simp [Nat.Partition.distincts, Multiset.nodup_iff_count_le_one] at ha ha'
      have hc : μ.parts = μ'.parts ∧ ν.parts = ν'.parts := by
        simp only [Multiset.ext, ← forall_and]
        intro a
        have := ha.2 a
        have := ha'.2 a
        have e := congrArg (Multiset.count a ∘ Nat.Partition.parts) h
        simp at e
        omega
      obtain rfl : j = k := by rw [← μ.parts_sum, ← μ'.parts_sum, hc.1]
      rw [Nat.Partition.ext hc.1, Nat.Partition.ext hc.2]
    · intro b _
      let H := (b.parts.toFinsupp.mapRange (· / 2) rfl).toMultiset
      let O := (b.parts.toFinsupp.mapRange (· % 2) rfl).toMultiset
      have e : H + H + O = b.parts := by ext; simp [H, O]; omega
      have s := b.parts_sum
      simp [← e] at s
      refine ⟨⟨H.sum, ⟨H, fun hi => b.parts_pos (by simp [← e, hi]), rfl⟩,
        ⟨O, fun hi => b.parts_pos (by simp [← e, hi]), by omega⟩⟩, ?_, Nat.Partition.ext e⟩
      simp [Nat.Partition.distincts, Multiset.nodup_iff_count_le_one, O]
      exact ⟨by omega, fun a => by omega⟩
  · have key (b : Nat.Partition (j + 1)) : ∃ x : Nat.Partition j ⊕ Nat.Partition j, b.parts =
        x.elim (1 ::ₘ ·.parts) fun c => (c.parts.count 1 + 1) ::ₘ (c.parts - .replicate (c.parts.count 1) 1) := by
      have s := b.parts_sum
      by_cases h : 1 ∈ b.parts
      · obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem h
        exact ⟨.inl ⟨r, fun hi => b.parts_pos (hr ▸ Multiset.mem_cons_of_mem hi),
          by simpa [hr, add_comm 1] using s⟩, hr⟩
      · obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero (show b.parts ≠ 0 from fun e => by simp [e] at s)
        obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem hm
        have := b.parts_pos hm
        have h1 : 1 ∉ r := fun e => h (hr ▸ Multiset.mem_cons_of_mem e)
        refine ⟨.inr ⟨r + .replicate (m - 1) 1, fun hi => ?_, ?_⟩, ?_⟩
        · rcases Multiset.mem_add.mp hi with hi | hi
          · exact b.parts_pos (hr ▸ Multiset.mem_cons_of_mem hi)
          · simp [Multiset.eq_of_mem_replicate hi]
        · simp [hr] at s ⊢
          omega
        · simp [hr, h1, Nat.sub_add_cancel this]
    choose f hf using key
    simpa [OMA.S_oeis_a330996.p, two_mul] using
      Fintype.card_le_of_injective f fun b c e => Nat.Partition.ext (by rw [hf b, hf c, e])
