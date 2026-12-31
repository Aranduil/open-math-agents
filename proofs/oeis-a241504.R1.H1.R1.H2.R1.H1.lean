import OMAReductions.R_oeis_a241504_R1_H1_R1_H2_R1
import Mathlib

-- Step oeis-a241504.R1.H1.R1.H2.R1.H1, checked case by case.


open OMA.S_oeis_a241504

def enumParts : ℕ → ℕ → List (Multiset ℕ)
  | 0, _ => [0]
  | _ + 1, 0 => []
  | n + 1, k + 1 =>
      (if k + 1 ≤ n + 1 then
        (enumParts (n + 1 - (k + 1)) (k + 1)).map (fun s => (k + 1) ::ₘ s)
      else []) ++ enumParts (n + 1) k
termination_by n k => n + k

def IsValidPart (n k : ℕ) (s : Multiset ℕ) : Prop :=
  s.sum = n ∧ ∀ x ∈ s, 0 < x ∧ x ≤ k

theorem mem_enumParts : ∀ n k (s : Multiset ℕ),
    s ∈ enumParts n k ↔ IsValidPart n k s := by
  intro n k
  fun_induction enumParts n k with
  | case1 k =>
    intro s
    simp only [List.mem_singleton, IsValidPart]
    constructor
    · rintro rfl; simp
    · rintro ⟨hsum, hpos⟩
      apply Multiset.eq_zero_of_forall_notMem
      intro x hx
      have h1 := (hpos x hx).1
      have h2 : x ≤ s.sum := Multiset.le_sum_of_mem hx
      omega
  | case2 n =>
    intro s
    simp only [List.not_mem_nil, false_iff, IsValidPart]
    rintro ⟨hsum, hbound⟩
    have h0 : s = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro x hx
      have := hbound x hx
      omega
    simp [h0] at hsum
  | case3 n k ih1 ih2 =>
    intro s
    by_cases hle : k + 1 ≤ n + 1
    · simp only [List.mem_append, if_pos hle, List.mem_map, ih1, ih2, IsValidPart]
      constructor
      · rintro (⟨t, ⟨htsum, htbound⟩, rfl⟩ | ⟨hsum, hbound⟩)
        · constructor
          · simp [htsum]; omega
          · intro x hx
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · omega
            · exact htbound x hx'
        · exact ⟨hsum, fun x hx => ⟨(hbound x hx).1, by have := (hbound x hx).2; omega⟩⟩
      · rintro ⟨hsum, hbound⟩
        by_cases hmem : k + 1 ∈ s
        · left
          refine ⟨s.erase (k + 1), ⟨?_, ?_⟩, Multiset.cons_erase hmem⟩
          · have h := Multiset.sum_erase hmem
            omega
          · intro x hx
            exact hbound x (Multiset.mem_of_mem_erase hx)
        · right
          refine ⟨hsum, fun x hx => ?_⟩
          have hb := hbound x hx
          have hne : x ≠ k + 1 := fun he => hmem (he ▸ hx)
          exact ⟨hb.1, by omega⟩
    · simp only [if_neg hle, List.nil_append, ih2, IsValidPart]
      constructor
      · rintro ⟨hsum, hbound⟩
        exact ⟨hsum, fun x hx => ⟨(hbound x hx).1, by have := (hbound x hx).2; omega⟩⟩
      · rintro ⟨hsum, hbound⟩
        refine ⟨hsum, fun x hx => ?_⟩
        have hb := hbound x hx
        have hle_sum : x ≤ s.sum := Multiset.le_sum_of_mem hx
        exact ⟨hb.1, by omega⟩

theorem nodup_enumParts : ∀ n k, (enumParts n k).Nodup := by
  intro n k
  fun_induction enumParts n k with
  | case1 k => simp
  | case2 n => simp
  | case3 n k ih1 ih2 =>
    by_cases hle : k + 1 ≤ n + 1
    · rw [if_pos hle, List.nodup_append]
      refine ⟨?_, ih2, ?_⟩
      · exact ih1.map (fun a b h => by simpa using h)
      · intro a ha b hb hab
        rw [List.mem_map] at ha
        obtain ⟨t, _, rfl⟩ := ha
        have hmem : k + 1 ∈ b := by rw [← hab]; simp
        have hval := ((mem_enumParts (n + 1) k b).mp hb).2 (k + 1) hmem
        omega
    · rw [if_neg hle, List.nil_append]
      exact ih2

theorem card_partition_eq_enumParts (m : ℕ) :
    Fintype.card (Nat.Partition m) = (enumParts m m).length := by
  rw [← List.toFinset_card_of_nodup (nodup_enumParts m m)]
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun p => ⟨p.parts, by
        rw [List.mem_toFinset, mem_enumParts]
        refine ⟨p.parts_sum, fun x hx => ?_⟩
        exact ⟨p.parts_pos hx, (Multiset.le_sum_of_mem hx).trans_eq p.parts_sum⟩⟩
      invFun := fun s =>
        { parts := s.1
          parts_pos := fun hx => ((mem_enumParts m m s.1).mp (List.mem_toFinset.mp s.2)).2 _ hx |>.1
          parts_sum := ((mem_enumParts m m s.1).mp (List.mem_toFinset.mp s.2)).1 }
      left_inv := fun p => Nat.Partition.ext rfl
      right_inv := fun s => Subtype.ext rfl }

theorem enumParts_length_0 (k : ℕ) : (enumParts 0 k).length = 1 := by
  rw [enumParts]; rfl

theorem enumParts_length_succ_0 (n : ℕ) : (enumParts (n + 1) 0).length = 0 := by
  rw [enumParts]; rfl

theorem enumParts_length_succ_succ (n k : ℕ) :
    (enumParts (n + 1) (k + 1)).length =
      (if k + 1 ≤ n + 1 then (enumParts (n + 1 - (k + 1)) (k + 1)).length else 0) +
      (enumParts (n + 1) k).length := by
  rw [enumParts]
  split_ifs <;> simp

theorem part_1 : IsPartitionNumber 1 := by
  refine ⟨0, ?_⟩
  rw [card_partition_eq_enumParts, enumParts_length_0]

theorem part_2 : IsPartitionNumber 2 := by
  refine ⟨2, ?_⟩
  rw [card_partition_eq_enumParts]
  simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]

theorem part_3 : IsPartitionNumber 3 := by
  refine ⟨3, ?_⟩
  rw [card_partition_eq_enumParts]
  simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]

theorem part_5 : IsPartitionNumber 5 := by
  refine ⟨4, ?_⟩
  rw [card_partition_eq_enumParts]
  simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]

theorem part_7 : IsPartitionNumber 7 := by
  refine ⟨5, ?_⟩
  rw [card_partition_eq_enumParts]
  simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]

theorem part_11 : IsPartitionNumber 11 := by
  refine ⟨6, ?_⟩
  rw [card_partition_eq_enumParts]
  simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a241504_R1_H1_R1_H2_R1.H1 := by
  intro p h0 h1 h2 h3 h4 h5
  interval_cases p
  · exact absurd h2 (by decide : ¬ Nat.Prime 301)
  · exact absurd h2 (by decide : ¬ Nat.Prime 302)
  · exact absurd h2 (by decide : ¬ Nat.Prime 303)
  · exact absurd h2 (by decide : ¬ Nat.Prime 304)
  · exact absurd h2 (by decide : ¬ Nat.Prime 305)
  · exact absurd h2 (by decide : ¬ Nat.Prime 306)
  · exact absurd h4 (by decide : ¬ (307 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 308)
  · exact absurd h2 (by decide : ¬ Nat.Prime 309)
  · exact absurd h2 (by decide : ¬ Nat.Prime 310)
  · exact absurd h4 (by decide : ¬ (311 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 312)
  · refine ⟨15, by decide, by decide, ?_, ⟨7, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((15 : ℕ) : ZMod 313)) = 312
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 312 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 3 ∨ q = 13 := by
        have hs : Nat.primeFactors 312 = {2, 3, 13} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 314)
  · exact absurd h2 (by decide : ¬ Nat.Prime 315)
  · exact absurd h2 (by decide : ¬ Nat.Prime 316)
  · refine ⟨2, by decide, by decide, ?_, ⟨2, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((2 : ℕ) : ZMod 317)) = 316
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 316 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 79 := by
        have hs : Nat.primeFactors 316 = {2, 79} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 318)
  · exact absurd h2 (by decide : ¬ Nat.Prime 319)
  · exact absurd h2 (by decide : ¬ Nat.Prime 320)
  · exact absurd h2 (by decide : ¬ Nat.Prime 321)
  · exact absurd h2 (by decide : ¬ Nat.Prime 322)
  · exact absurd h2 (by decide : ¬ Nat.Prime 323)
  · exact absurd h2 (by decide : ¬ Nat.Prime 324)
  · exact absurd h2 (by decide : ¬ Nat.Prime 325)
  · exact absurd h2 (by decide : ¬ Nat.Prime 326)
  · exact absurd h2 (by decide : ¬ Nat.Prime 327)
  · exact absurd h2 (by decide : ¬ Nat.Prime 328)
  · exact absurd h2 (by decide : ¬ Nat.Prime 329)
  · exact absurd h2 (by decide : ¬ Nat.Prime 330)
  · exact absurd h4 (by decide : ¬ (331 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 332)
  · exact absurd h2 (by decide : ¬ Nat.Prime 333)
  · exact absurd h2 (by decide : ¬ Nat.Prime 334)
  · exact absurd h2 (by decide : ¬ Nat.Prime 335)
  · exact absurd h2 (by decide : ¬ Nat.Prime 336)
  · refine ⟨15, by decide, by decide, ?_, ⟨7, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((15 : ℕ) : ZMod 337)) = 336
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 336 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 3 ∨ q = 7 := by
        have hs : Nat.primeFactors 336 = {2, 3, 7} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 338)
  · exact absurd h2 (by decide : ¬ Nat.Prime 339)
  · exact absurd h2 (by decide : ¬ Nat.Prime 340)
  · exact absurd h2 (by decide : ¬ Nat.Prime 341)
  · exact absurd h2 (by decide : ¬ Nat.Prime 342)
  · exact absurd h2 (by decide : ¬ Nat.Prime 343)
  · exact absurd h2 (by decide : ¬ Nat.Prime 344)
  · exact absurd h2 (by decide : ¬ Nat.Prime 345)
  · exact absurd h2 (by decide : ¬ Nat.Prime 346)
  · exact absurd h4 (by decide : ¬ (347 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 348)
  · refine ⟨2, by decide, by decide, ?_, ⟨2, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((2 : ℕ) : ZMod 349)) = 348
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 348 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 3 ∨ q = 29 := by
        have hs : Nat.primeFactors 348 = {2, 3, 29} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 350)
  · exact absurd h2 (by decide : ¬ Nat.Prime 351)
  · exact absurd h2 (by decide : ¬ Nat.Prime 352)
  · refine ⟨3, by decide, by decide, ?_, ⟨3, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((3 : ℕ) : ZMod 353)) = 352
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 352 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 11 := by
        have hs : Nat.primeFactors 352 = {2, 11} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 354)
  · exact absurd h2 (by decide : ¬ Nat.Prime 355)
  · exact absurd h2 (by decide : ¬ Nat.Prime 356)
  · exact absurd h2 (by decide : ¬ Nat.Prime 357)
  · exact absurd h2 (by decide : ¬ Nat.Prime 358)
  · exact absurd h4 (by decide : ¬ (359 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 360)
  · exact absurd h2 (by decide : ¬ Nat.Prime 361)
  · exact absurd h2 (by decide : ¬ Nat.Prime 362)
  · exact absurd h2 (by decide : ¬ Nat.Prime 363)
  · exact absurd h2 (by decide : ¬ Nat.Prime 364)
  · exact absurd h2 (by decide : ¬ Nat.Prime 365)
  · exact absurd h2 (by decide : ¬ Nat.Prime 366)
  · exact absurd h4 (by decide : ¬ (367 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 368)
  · exact absurd h2 (by decide : ¬ Nat.Prime 369)
  · exact absurd h2 (by decide : ¬ Nat.Prime 370)
  · exact absurd h2 (by decide : ¬ Nat.Prime 371)
  · exact absurd h2 (by decide : ¬ Nat.Prime 372)
  · refine ⟨2, by decide, by decide, ?_, ⟨2, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((2 : ℕ) : ZMod 373)) = 372
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 372 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 3 ∨ q = 31 := by
        have hs : Nat.primeFactors 372 = {2, 3, 31} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 374)
  · exact absurd h2 (by decide : ¬ Nat.Prime 375)
  · exact absurd h2 (by decide : ¬ Nat.Prime 376)
  · exact absurd h2 (by decide : ¬ Nat.Prime 377)
  · exact absurd h2 (by decide : ¬ Nat.Prime 378)
  · exact absurd h4 (by decide : ¬ (379 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 380)
  · exact absurd h2 (by decide : ¬ Nat.Prime 381)
  · exact absurd h2 (by decide : ¬ Nat.Prime 382)
  · exact absurd h4 (by decide : ¬ (383 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 384)
  · exact absurd h2 (by decide : ¬ Nat.Prime 385)
  · exact absurd h2 (by decide : ¬ Nat.Prime 386)
  · exact absurd h2 (by decide : ¬ Nat.Prime 387)
  · exact absurd h2 (by decide : ¬ Nat.Prime 388)
  · refine ⟨2, by decide, by decide, ?_, ⟨2, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((2 : ℕ) : ZMod 389)) = 388
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 388 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 97 := by
        have hs : Nat.primeFactors 388 = {2, 97} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 390)
  · exact absurd h2 (by decide : ¬ Nat.Prime 391)
  · exact absurd h2 (by decide : ¬ Nat.Prime 392)
  · exact absurd h2 (by decide : ¬ Nat.Prime 393)
  · exact absurd h2 (by decide : ¬ Nat.Prime 394)
  · exact absurd h2 (by decide : ¬ Nat.Prime 395)
  · exact absurd h2 (by decide : ¬ Nat.Prime 396)
  · refine ⟨5, by decide, by decide, ?_, ⟨4, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((5 : ℕ) : ZMod 397)) = 396
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 396 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 3 ∨ q = 11 := by
        have hs : Nat.primeFactors 396 = {2, 3, 11} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 398)
  · exact absurd h2 (by decide : ¬ Nat.Prime 399)
  · exact absurd h2 (by decide : ¬ Nat.Prime 400)
  · refine ⟨3, by decide, by decide, ?_, ⟨3, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((3 : ℕ) : ZMod 401)) = 400
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 400 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 5 := by
        have hs : Nat.primeFactors 400 = {2, 5} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 402)
  · exact absurd h2 (by decide : ¬ Nat.Prime 403)
  · exact absurd h2 (by decide : ¬ Nat.Prime 404)
  · exact absurd h2 (by decide : ¬ Nat.Prime 405)
  · exact absurd h2 (by decide : ¬ Nat.Prime 406)
  · exact absurd h2 (by decide : ¬ Nat.Prime 407)
  · exact absurd h2 (by decide : ¬ Nat.Prime 408)
  · refine ⟨22, by decide, by decide, ?_, ⟨8, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((22 : ℕ) : ZMod 409)) = 408
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 408 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 3 ∨ q = 17 := by
        have hs : Nat.primeFactors 408 = {2, 3, 17} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 410)
  · exact absurd h2 (by decide : ¬ Nat.Prime 411)
  · exact absurd h2 (by decide : ¬ Nat.Prime 412)
  · exact absurd h2 (by decide : ¬ Nat.Prime 413)
  · exact absurd h2 (by decide : ¬ Nat.Prime 414)
  · exact absurd h2 (by decide : ¬ Nat.Prime 415)
  · exact absurd h2 (by decide : ¬ Nat.Prime 416)
  · exact absurd h2 (by decide : ¬ Nat.Prime 417)
  · exact absurd h2 (by decide : ¬ Nat.Prime 418)
  · exact absurd h4 (by decide : ¬ (419 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 420)
  · refine ⟨2, by decide, by decide, ?_, ⟨2, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((2 : ℕ) : ZMod 421)) = 420
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 420 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
        have hs : Nat.primeFactors 420 = {2, 3, 5, 7} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 422)
  · exact absurd h2 (by decide : ¬ Nat.Prime 423)
  · exact absurd h2 (by decide : ¬ Nat.Prime 424)
  · exact absurd h2 (by decide : ¬ Nat.Prime 425)
  · exact absurd h2 (by decide : ¬ Nat.Prime 426)
  · exact absurd h2 (by decide : ¬ Nat.Prime 427)
  · exact absurd h2 (by decide : ¬ Nat.Prime 428)
  · exact absurd h2 (by decide : ¬ Nat.Prime 429)
  · exact absurd h2 (by decide : ¬ Nat.Prime 430)
  · exact absurd h4 (by decide : ¬ (431 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 432)
  · refine ⟨5, by decide, by decide, ?_, ⟨4, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((5 : ℕ) : ZMod 433)) = 432
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 432 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 3 := by
        have hs : Nat.primeFactors 432 = {2, 3} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 434)
  · exact absurd h2 (by decide : ¬ Nat.Prime 435)
  · exact absurd h2 (by decide : ¬ Nat.Prime 436)
  · exact absurd h2 (by decide : ¬ Nat.Prime 437)
  · exact absurd h2 (by decide : ¬ Nat.Prime 438)
  · exact absurd h4 (by decide : ¬ (439 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 440)
  · exact absurd h2 (by decide : ¬ Nat.Prime 441)
  · exact absurd h2 (by decide : ¬ Nat.Prime 442)
  · exact absurd h4 (by decide : ¬ (443 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 444)
  · exact absurd h2 (by decide : ¬ Nat.Prime 445)
  · exact absurd h2 (by decide : ¬ Nat.Prime 446)
  · exact absurd h2 (by decide : ¬ Nat.Prime 447)
  · exact absurd h2 (by decide : ¬ Nat.Prime 448)
  · refine ⟨3, by decide, by decide, ?_, ⟨3, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((3 : ℕ) : ZMod 449)) = 448
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 448 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 7 := by
        have hs : Nat.primeFactors 448 = {2, 7} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 450)
  · exact absurd h2 (by decide : ¬ Nat.Prime 451)
  · exact absurd h2 (by decide : ¬ Nat.Prime 452)
  · exact absurd h2 (by decide : ¬ Nat.Prime 453)
  · exact absurd h2 (by decide : ¬ Nat.Prime 454)
  · exact absurd h2 (by decide : ¬ Nat.Prime 455)
  · exact absurd h2 (by decide : ¬ Nat.Prime 456)
  · refine ⟨15, by decide, by decide, ?_, ⟨7, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((15 : ℕ) : ZMod 457)) = 456
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 456 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 3 ∨ q = 19 := by
        have hs : Nat.primeFactors 456 = {2, 3, 19} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 458)
  · exact absurd h2 (by decide : ¬ Nat.Prime 459)
  · exact absurd h2 (by decide : ¬ Nat.Prime 460)
  · refine ⟨2, by decide, by decide, ?_, ⟨2, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((2 : ℕ) : ZMod 461)) = 460
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 460 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 5 ∨ q = 23 := by
        have hs : Nat.primeFactors 460 = {2, 5, 23} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 462)
  · exact absurd h4 (by decide : ¬ (463 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 464)
  · exact absurd h2 (by decide : ¬ Nat.Prime 465)
  · exact absurd h2 (by decide : ¬ Nat.Prime 466)
  · exact absurd h4 (by decide : ¬ (467 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 468)
  · exact absurd h2 (by decide : ¬ Nat.Prime 469)
  · exact absurd h2 (by decide : ¬ Nat.Prime 470)
  · exact absurd h2 (by decide : ¬ Nat.Prime 471)
  · exact absurd h2 (by decide : ¬ Nat.Prime 472)
  · exact absurd h2 (by decide : ¬ Nat.Prime 473)
  · exact absurd h2 (by decide : ¬ Nat.Prime 474)
  · exact absurd h2 (by decide : ¬ Nat.Prime 475)
  · exact absurd h2 (by decide : ¬ Nat.Prime 476)
  · exact absurd h2 (by decide : ¬ Nat.Prime 477)
  · exact absurd h2 (by decide : ¬ Nat.Prime 478)
  · exact absurd h4 (by decide : ¬ (479 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 480)
  · exact absurd h2 (by decide : ¬ Nat.Prime 481)
  · exact absurd h2 (by decide : ¬ Nat.Prime 482)
  · exact absurd h2 (by decide : ¬ Nat.Prime 483)
  · exact absurd h2 (by decide : ¬ Nat.Prime 484)
  · exact absurd h2 (by decide : ¬ Nat.Prime 485)
  · exact absurd h2 (by decide : ¬ Nat.Prime 486)
  · exact absurd h4 (by decide : ¬ (487 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 488)
  · exact absurd h2 (by decide : ¬ Nat.Prime 489)
  · exact absurd h2 (by decide : ¬ Nat.Prime 490)
  · exact absurd h4 (by decide : ¬ (491 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 492)
  · exact absurd h2 (by decide : ¬ Nat.Prime 493)
  · exact absurd h2 (by decide : ¬ Nat.Prime 494)
  · exact absurd h2 (by decide : ¬ Nat.Prime 495)
  · exact absurd h2 (by decide : ¬ Nat.Prime 496)
  · exact absurd h2 (by decide : ¬ Nat.Prime 497)
  · exact absurd h2 (by decide : ¬ Nat.Prime 498)
  · exact absurd h4 (by decide : ¬ (499 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 500)
  · exact absurd h2 (by decide : ¬ Nat.Prime 501)
  · exact absurd h2 (by decide : ¬ Nat.Prime 502)
  · exact absurd h4 (by decide : ¬ (503 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 504)
  · exact absurd h2 (by decide : ¬ Nat.Prime 505)
  · exact absurd h2 (by decide : ¬ Nat.Prime 506)
  · exact absurd h2 (by decide : ¬ Nat.Prime 507)
  · exact absurd h2 (by decide : ¬ Nat.Prime 508)
  · refine ⟨2, by decide, by decide, ?_, ⟨2, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((2 : ℕ) : ZMod 509)) = 508
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 508 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 127 := by
        have hs : Nat.primeFactors 508 = {2, 127} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 510)
  · exact absurd h2 (by decide : ¬ Nat.Prime 511)
  · exact absurd h2 (by decide : ¬ Nat.Prime 512)
  · exact absurd h2 (by decide : ¬ Nat.Prime 513)
  · exact absurd h2 (by decide : ¬ Nat.Prime 514)
  · exact absurd h2 (by decide : ¬ Nat.Prime 515)
  · exact absurd h2 (by decide : ¬ Nat.Prime 516)
  · exact absurd h2 (by decide : ¬ Nat.Prime 517)
  · exact absurd h2 (by decide : ¬ Nat.Prime 518)
  · exact absurd h2 (by decide : ¬ Nat.Prime 519)
  · exact absurd h2 (by decide : ¬ Nat.Prime 520)
  · refine ⟨3, by decide, by decide, ?_, ⟨3, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((3 : ℕ) : ZMod 521)) = 520
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 520 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 5 ∨ q = 13 := by
        have hs : Nat.primeFactors 520 = {2, 5, 13} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 522)
  · exact absurd h4 (by decide : ¬ (523 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 524)
  · exact absurd h2 (by decide : ¬ Nat.Prime 525)
  · exact absurd h2 (by decide : ¬ Nat.Prime 526)
  · exact absurd h2 (by decide : ¬ Nat.Prime 527)
  · exact absurd h2 (by decide : ¬ Nat.Prime 528)
  · exact absurd h2 (by decide : ¬ Nat.Prime 529)
  · exact absurd h2 (by decide : ¬ Nat.Prime 530)
  · exact absurd h2 (by decide : ¬ Nat.Prime 531)
  · exact absurd h2 (by decide : ¬ Nat.Prime 532)
  · exact absurd h2 (by decide : ¬ Nat.Prime 533)
  · exact absurd h2 (by decide : ¬ Nat.Prime 534)
  · exact absurd h2 (by decide : ¬ Nat.Prime 535)
  · exact absurd h2 (by decide : ¬ Nat.Prime 536)
  · exact absurd h2 (by decide : ¬ Nat.Prime 537)
  · exact absurd h2 (by decide : ¬ Nat.Prime 538)
  · exact absurd h2 (by decide : ¬ Nat.Prime 539)
  · exact absurd h2 (by decide : ¬ Nat.Prime 540)
  · refine ⟨2, by decide, by decide, ?_, ⟨2, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((2 : ℕ) : ZMod 541)) = 540
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 540 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 3 ∨ q = 5 := by
        have hs : Nat.primeFactors 540 = {2, 3, 5} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 542)
  · exact absurd h2 (by decide : ¬ Nat.Prime 543)
  · exact absurd h2 (by decide : ¬ Nat.Prime 544)
  · exact absurd h2 (by decide : ¬ Nat.Prime 545)
  · exact absurd h2 (by decide : ¬ Nat.Prime 546)
  · exact absurd h4 (by decide : ¬ (547 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 548)
  · exact absurd h2 (by decide : ¬ Nat.Prime 549)
  · exact absurd h2 (by decide : ¬ Nat.Prime 550)
  · exact absurd h2 (by decide : ¬ Nat.Prime 551)
  · exact absurd h2 (by decide : ¬ Nat.Prime 552)
  · exact absurd h2 (by decide : ¬ Nat.Prime 553)
  · exact absurd h2 (by decide : ¬ Nat.Prime 554)
  · exact absurd h2 (by decide : ¬ Nat.Prime 555)
  · exact absurd h2 (by decide : ¬ Nat.Prime 556)
  · refine ⟨2, by decide, by decide, ?_, ⟨2, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((2 : ℕ) : ZMod 557)) = 556
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 556 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 139 := by
        have hs : Nat.primeFactors 556 = {2, 139} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 558)
  · exact absurd h2 (by decide : ¬ Nat.Prime 559)
  · exact absurd h2 (by decide : ¬ Nat.Prime 560)
  · exact absurd h2 (by decide : ¬ Nat.Prime 561)
  · exact absurd h2 (by decide : ¬ Nat.Prime 562)
  · exact absurd h4 (by decide : ¬ (563 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 564)
  · exact absurd h2 (by decide : ¬ Nat.Prime 565)
  · exact absurd h2 (by decide : ¬ Nat.Prime 566)
  · exact absurd h2 (by decide : ¬ Nat.Prime 567)
  · exact absurd h2 (by decide : ¬ Nat.Prime 568)
  · refine ⟨3, by decide, by decide, ?_, ⟨3, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((3 : ℕ) : ZMod 569)) = 568
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 568 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 71 := by
        have hs : Nat.primeFactors 568 = {2, 71} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 570)
  · exact absurd h4 (by decide : ¬ (571 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 572)
  · exact absurd h2 (by decide : ¬ Nat.Prime 573)
  · exact absurd h2 (by decide : ¬ Nat.Prime 574)
  · exact absurd h2 (by decide : ¬ Nat.Prime 575)
  · exact absurd h2 (by decide : ¬ Nat.Prime 576)
  · refine ⟨5, by decide, by decide, ?_, ⟨4, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((5 : ℕ) : ZMod 577)) = 576
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 576 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 3 := by
        have hs : Nat.primeFactors 576 = {2, 3} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 578)
  · exact absurd h2 (by decide : ¬ Nat.Prime 579)
  · exact absurd h2 (by decide : ¬ Nat.Prime 580)
  · exact absurd h2 (by decide : ¬ Nat.Prime 581)
  · exact absurd h2 (by decide : ¬ Nat.Prime 582)
  · exact absurd h2 (by decide : ¬ Nat.Prime 583)
  · exact absurd h2 (by decide : ¬ Nat.Prime 584)
  · exact absurd h2 (by decide : ¬ Nat.Prime 585)
  · exact absurd h2 (by decide : ¬ Nat.Prime 586)
  · exact absurd h4 (by decide : ¬ (587 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 588)
  · exact absurd h2 (by decide : ¬ Nat.Prime 589)
  · exact absurd h2 (by decide : ¬ Nat.Prime 590)
  · exact absurd h2 (by decide : ¬ Nat.Prime 591)
  · exact absurd h2 (by decide : ¬ Nat.Prime 592)
  · refine ⟨3, by decide, by decide, ?_, ⟨3, ?_⟩⟩
    · rw [IsPrimitiveRoot.iff_orderOf]
      change orderOf (((3 : ℕ) : ZMod 593)) = 592
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
      intro q hq hd
      have hmem : q ∈ Nat.primeFactors 592 := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
      have : q = 2 ∨ q = 37 := by
        have hs : Nat.primeFactors 592 = {2, 37} := by decide +kernel
        rw [hs] at hmem
        simpa using hmem
      rcases this with rfl | rfl
      · decide +kernel
      · decide +kernel
    · rw [card_partition_eq_enumParts]
      simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]
  · exact absurd h2 (by decide : ¬ Nat.Prime 594)
  · exact absurd h2 (by decide : ¬ Nat.Prime 595)
  · exact absurd h2 (by decide : ¬ Nat.Prime 596)
  · exact absurd h2 (by decide : ¬ Nat.Prime 597)
  · exact absurd h2 (by decide : ¬ Nat.Prime 598)
  · exact absurd h4 (by decide : ¬ (599 % 4 = 1))
  · exact absurd h2 (by decide : ¬ Nat.Prime 600)
