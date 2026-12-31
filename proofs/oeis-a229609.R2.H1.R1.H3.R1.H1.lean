import OMAReductions.R_oeis_a229609_R2_H1_R1_H3_R1

namespace A229609_R2_H1
open OMA.S_oeis_a229609

private theorem forward (n : ℕ) : n ≤ step n := by
  by_cases hn : n = 0
  · exact hn ▸ Nat.zero_le _
  obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
  exact hnp.le.trans (Nat.le_findGreatest (by omega) hp)

private theorem beyond {s p : ℕ} (h : p < s) (k : ℕ) : p ≠ step^[k] s := by
  suffices s ≤ step^[k] s from (h.trans_le this).ne
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (forward _)

private theorem least_start (L : List ℕ) (a : ℕ) (ha : a.Prime)
    (fresh : ∀ s ∈ L, ∀ k : ℕ, a ≠ step^[k] s)
    (used : ∀ p : ℕ, p < a → p.Prime → ∃ s ∈ L, ∃ k : ℕ, p = step^[k] s) :
    sInf {p : ℕ | p.Prime ∧ ∀ s ∈ L, ∀ k : ℕ, p ≠ step^[k] s} = a := by
  apply IsLeast.csInf_eq
  refine ⟨⟨ha, fresh⟩, ?_⟩
  intro p hp
  by_contra! h
  obtain ⟨s, hs, k, hk⟩ := used p h hp.1
  exact hp.2 s hs k hk

private theorem s2 : step 2 = 5 := by decide
private theorem s3 : step 3 = 7 := by decide
private theorem s5 : step 5 = 13 := by decide
private theorem s7 : step 7 = 19 := by decide
private theorem s11 : step 11 = 31 := by decide
private theorem s13 : step 13 = 37 := by decide

private theorem L1 : starts 1 = [2] := by
  rw [starts, starts, least_start [] 2 (by decide) (by simp) (by
    intro p h hp
    exact (hp.two_le.not_gt h).elim)]
  rfl

private theorem L2 : starts 2 = [2, 3] := by
  rw [starts, L1, least_start [2] 3 (by decide) (by
    simp only [List.mem_singleton, forall_eq]
    rintro (_ | k)
    · decide
    · rw [Function.iterate_succ_apply, s2]
      exact beyond (by decide) k) (by
    intro p h hp
    have : p = 2 := by have := hp.two_le; omega
    exact ⟨2, by simp, 0, this⟩)]
  rfl

private theorem L3 : starts 3 = [2, 3, 11] := by
  rw [starts, L2]
  suffices h : sInf {p : ℕ | p.Prime ∧ ∀ s ∈ [2, 3], ∀ k : ℕ, p ≠ step^[k] s} = 11 by
    rw [h]; rfl
  apply least_start _ _ (by decide)
  · intro s hs k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · match k with
      | 0 | 1 => decide
      | k + 2 =>
        rw [Function.iterate_succ_apply, s2, Function.iterate_succ_apply, s5]
        exact beyond (by decide) k
    · match k with
      | 0 | 1 => decide
      | k + 2 =>
        rw [Function.iterate_succ_apply, s3, Function.iterate_succ_apply, s7]
        exact beyond (by decide) k
  · intro p h hp
    have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      revert hp
      interval_cases p <;> decide
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨2, by simp, 0, rfl⟩
    · exact ⟨3, by simp, 0, rfl⟩
    · exact ⟨2, by simp, 1, s2.symm⟩
    · exact ⟨3, by simp, 1, s3.symm⟩

private theorem L4 : starts 4 = [2, 3, 11, 17] := by
  rw [starts, L3]
  suffices h : sInf {p : ℕ | p.Prime ∧ ∀ s ∈ [2, 3, 11], ∀ k : ℕ, p ≠ step^[k] s} = 17 by
    rw [h]; rfl
  apply least_start _ _ (by decide)
  · intro s hs k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · match k with
      | 0 | 1 | 2 => decide
      | k + 3 =>
        rw [Function.iterate_succ_apply, s2, Function.iterate_succ_apply, s5,
          Function.iterate_succ_apply, s13]
        exact beyond (by decide) k
    · match k with
      | 0 | 1 => decide
      | k + 2 =>
        rw [Function.iterate_succ_apply, s3, Function.iterate_succ_apply, s7]
        exact beyond (by decide) k
    · match k with
      | 0 => decide
      | k + 1 =>
        rw [Function.iterate_succ_apply, s11]
        exact beyond (by decide) k
  · intro p h hp
    have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
      revert hp
      interval_cases p <;> decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by simp, 0, rfl⟩
    · exact ⟨3, by simp, 0, rfl⟩
    · exact ⟨2, by simp, 1, s2.symm⟩
    · exact ⟨3, by simp, 1, s3.symm⟩
    · exact ⟨11, by simp, 0, rfl⟩
    · exact ⟨2, by simp, 2, s5.symm.trans (congrArg step s2.symm)⟩

private theorem row0 : T 0 0 = 2 := by
  change (starts 1).getD 0 0 = _
  rw [L1]; rfl
private theorem row1 : T 1 0 = 3 := by
  change (starts 2).getD 1 0 = _
  rw [L2]; rfl
private theorem row2 : T 2 0 = 11 := by
  change (starts 3).getD 2 0 = _
  rw [L3]; rfl
private theorem row3 : T 3 0 = 17 := by
  change (starts 4).getD 3 0 = _
  rw [L4]; rfl

/-- Binary powering with reduction at each multiplication. -/
private def residue (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, e =>
    let x := residue n a d (e / 2)
    (x * x * (if e % 2 = 0 then 1 else a)) % n

private theorem residue_cast (n a d e : ℕ) (h : e < 2 ^ d) :
    ((residue n a d e : ℕ) : ZMod n) = (a : ZMod n) ^ e := by
  induction d generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, residue]
  | succ d ih =>
    rw [pow_succ] at h
    have he := ih (e / 2) (by omega)
    simp only [residue, ZMod.natCast_mod, Nat.cast_mul, he]
    split_ifs with hp
    · have hh : e = e / 2 + e / 2 := by omega
      simp only [Nat.cast_one, mul_one, ← pow_add, ← hh]
    · have hh : e = (e / 2 + e / 2) + 1 := by omega
      rw [← pow_add, ← pow_succ, ← hh]

private def powRem (n a e : ℕ) := residue n a (e.log2 + 1) e

private theorem powRem_cast (n a e : ℕ) :
    ((powRem n a e : ℕ) : ZMod n) = (a : ZMod n) ^ e :=
  residue_cast _ _ _ _ (Nat.lt_log2_self)

private abbrev Factors := List ({p : ℕ // p.Prime} × ℕ)

private def factorProduct (fs : Factors) : ℕ :=
  (fs.map fun f ↦ f.1.val ^ f.2).prod

private theorem factor_mem (fs : Factors) {q : ℕ} (hq : q.Prime)
    (hd : q ∣ factorProduct fs) : ∃ f ∈ fs, f.1.val = q := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons f fs ih =>
    change q ∣ f.1.val ^ f.2 * factorProduct fs at hd
    rcases hq.dvd_mul.mp hd with hf | ht
    · exact ⟨f, List.mem_cons_self, ((Nat.prime_dvd_prime_iff_eq hq f.1.property).mp
        (hq.dvd_of_dvd_pow hf)).symm⟩
    · obtain ⟨g, hg, he⟩ := ih ht
      exact ⟨g, List.mem_cons_of_mem _ hg, he⟩

private theorem lucas (n a : ℕ) (fs : Factors) (cert : factorProduct fs = n-1 ∧
    powRem n a (n-1) = 1 ∧
    fs.all (fun f ↦ powRem n a ((n-1)/f.1.val) % n != 1 % n) = true) :
    n.Prime := by
  obtain ⟨hf, h1, h2⟩ := cert
  apply lucas_primality n (a : ZMod n)
  · rw [← powRem_cast, h1, Nat.cast_one]
  · intro q hq hd he
    rw [← hf] at hd
    obtain ⟨f, hmem, rfl⟩ := factor_mem fs hq hd
    have hne := List.all_eq_true.mp h2 f hmem
    rw [← powRem_cast] at he
    have he' := (ZMod.natCast_eq_natCast_iff' (powRem n a ((n-1)/f.1.val)) 1 n).mp
      (by simpa only [Nat.cast_one] using he)
    simp [he'] at hne

private theorem advance {r k x y : ℕ} (hx : x ≤ T r k) (hy : y.Prime)
    (hg : y < 3*x) : y ≤ T r (k+1) := by
  change y ≤ step^[k+1] (start r)
  rw [Function.iterate_succ_apply']
  apply Nat.le_findGreatest _ hy
  change y ≤ 3 * T r k - 1
  omega

/-- Short primes come with Lucas certificates. Only the gaps need checking here. -/
private def shortChain (x z : ℕ) : List {p : ℕ // p.Prime} → Bool
  | [] => x == z
  | p :: rest => decide (p.val < 3*x) && shortChain p.val z rest

private theorem short_bound {r k x z : ℕ} (ps : List {p : ℕ // p.Prime})
    (h : shortChain x z ps = true) (hx : x ≤ T r k) : z ≤ T r (k+ps.length) := by
  induction ps generalizing k x with
  | nil =>
    simp [shortChain] at h
    simpa [h] using hx
  | cons p ps ih =>
    simp only [shortChain, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [Nat.add_assoc, Nat.add_comm 1] using ih h.2 (advance hx p.property h.1)

private abbrev CertifiedPrime := {p : ℕ // p.Prime}

private def small (p : ℕ) (h : p.Prime := by decide +kernel) : CertifiedPrime := ⟨p, h⟩

private def certified (p a : ℕ) (fs : Factors) (h : factorProduct fs = p-1 ∧
    powRem p a (p-1) = 1 ∧ fs.all (fun f ↦ powRem p a ((p-1)/f.1.val) % p != 1 % p) = true
    := by decide +kernel) : CertifiedPrime := ⟨p, lucas p a fs h⟩


private def p2 := small 2
private def p3 := small 3
private def p5 := small 5
private def p7 := small 7
private def p11 := small 11
private def p13 := small 13
private def p17 := small 17
private def p19 := small 19
private def p23 := small 23
private def p29 := small 29
private def p31 := small 31
private def p37 := small 37
private def p41 := small 41
private def p43 := small 43
private def p47 := small 47
private def p53 := small 53
private def p59 := small 59
private def p61 := small 61
private def p67 := small 67
private def p71 := small 71
private def p73 := small 73
private def p79 := small 79
private def p83 := small 83
private def p89 := small 89
private def p97 := small 97
private def p101 := small 101
private def p103 := small 103
private def p107 := small 107
private def p109 := small 109
private def p113 := small 113
private def p127 := small 127
private def p131 := small 131
private def p137 := small 137
private def p149 := small 149
private def p151 := small 151
private def p157 := small 157
private def p167 := small 167
private def p179 := small 179
private def p181 := small 181
private def p191 := small 191
private def p193 := small 193
private def p197 := small 197
private def p211 := small 211
private def p223 := small 223
private def p227 := small 227
private def p233 := small 233
private def p239 := small 239
private def p241 := small 241
private def p251 := small 251
private def p257 := small 257
private def p263 := small 263
private def p269 := small 269
private def p271 := small 271
private def p281 := small 281
private def p283 := small 283
private def p293 := small 293
private def p307 := small 307
private def p337 := small 337
private def p347 := small 347
private def p353 := small 353
private def p367 := small 367
private def p383 := small 383
private def p389 := small 389
private def p397 := small 397
private def p409 := small 409
private def p421 := small 421
private def p431 := small 431
private def p449 := small 449
private def p457 := small 457
private def p461 := small 461
private def p463 := small 463
private def p487 := small 487
private def p491 := small 491
private def p503 := small 503
private def p509 := small 509
private def p547 := small 547
private def p571 := small 571
private def p577 := small 577
private def p593 := small 593
private def p599 := small 599
private def p607 := small 607
private def p613 := small 613
private def p617 := small 617
private def p619 := small 619
private def p631 := small 631
private def p641 := small 641
private def p643 := small 643
private def p659 := small 659
private def p683 := small 683
private def p691 := small 691
private def p701 := small 701
private def p719 := small 719
private def p743 := small 743
private def p757 := small 757
private def p769 := small 769
private def p773 := small 773
private def p787 := small 787
private def p797 := small 797
private def p823 := small 823
private def p863 := small 863
private def p883 := small 883
private def p887 := small 887
private def p911 := small 911
private def p947 := small 947
private def p983 := small 983
private def p997 := small 997
private def p1009 := certified 1009 11 [(p2, 4), (p3, 2), (p7, 1)]
private def p1019 := certified 1019 2 [(p2, 1), (p509, 1)]
private def p1049 := certified 1049 3 [(p2, 3), (p131, 1)]
private def p1063 := certified 1063 3 [(p2, 1), (p3, 2), (p59, 1)]
private def p1163 := certified 1163 5 [(p2, 1), (p7, 1), (p83, 1)]
private def p1229 := certified 1229 2 [(p2, 2), (p307, 1)]
private def p1237 := certified 1237 2 [(p2, 2), (p3, 1), (p103, 1)]
private def p1289 := certified 1289 6 [(p2, 3), (p7, 1), (p23, 1)]
private def p1297 := certified 1297 10 [(p2, 4), (p3, 4)]
private def p1327 := certified 1327 3 [(p2, 1), (p3, 1), (p13, 1), (p17, 1)]
private def p1367 := certified 1367 5 [(p2, 1), (p683, 1)]
private def p1451 := certified 1451 2 [(p2, 1), (p5, 2), (p29, 1)]
private def p1549 := certified 1549 2 [(p2, 2), (p3, 2), (p43, 1)]
private def p1559 := certified 1559 19 [(p2, 1), (p19, 1), (p41, 1)]
private def p1567 := certified 1567 3 [(p2, 1), (p3, 3), (p29, 1)]
private def p1579 := certified 1579 3 [(p2, 1), (p3, 1), (p263, 1)]
private def p1621 := certified 1621 2 [(p2, 2), (p3, 4), (p5, 1)]
private def p1627 := certified 1627 3 [(p2, 1), (p3, 1), (p271, 1)]
private def p1699 := certified 1699 3 [(p2, 1), (p3, 1), (p283, 1)]
private def p1721 := certified 1721 3 [(p2, 3), (p5, 1), (p43, 1)]
private def p1723 := certified 1723 3 [(p2, 1), (p3, 1), (p7, 1), (p41, 1)]
private def p1759 := certified 1759 6 [(p2, 1), (p3, 1), (p293, 1)]
private def p1787 := certified 1787 2 [(p2, 1), (p19, 1), (p47, 1)]
private def p1847 := certified 1847 5 [(p2, 1), (p13, 1), (p71, 1)]
private def p1889 := certified 1889 3 [(p2, 5), (p59, 1)]
private def p1913 := certified 1913 3 [(p2, 3), (p239, 1)]
private def p1931 := certified 1931 2 [(p2, 1), (p5, 1), (p193, 1)]
private def p1933 := certified 1933 5 [(p2, 2), (p3, 1), (p7, 1), (p23, 1)]
private def p1993 := certified 1993 5 [(p2, 3), (p3, 1), (p83, 1)]
private def p1999 := certified 1999 3 [(p2, 1), (p3, 3), (p37, 1)]
private def p2039 := certified 2039 7 [(p2, 1), (p1019, 1)]
private def p2081 := certified 2081 3 [(p2, 5), (p5, 1), (p13, 1)]
private def p2087 := certified 2087 5 [(p2, 1), (p7, 1), (p149, 1)]
private def p2141 := certified 2141 2 [(p2, 2), (p5, 1), (p107, 1)]
private def p2143 := certified 2143 3 [(p2, 1), (p3, 2), (p7, 1), (p17, 1)]
private def p2153 := certified 2153 3 [(p2, 3), (p269, 1)]
private def p2161 := certified 2161 23 [(p2, 4), (p3, 3), (p5, 1)]
private def p2267 := certified 2267 2 [(p2, 1), (p11, 1), (p103, 1)]
private def p2287 := certified 2287 19 [(p2, 1), (p3, 2), (p127, 1)]
private def p2351 := certified 2351 13 [(p2, 1), (p5, 2), (p47, 1)]
private def p2357 := certified 2357 2 [(p2, 2), (p19, 1), (p31, 1)]
private def p2383 := certified 2383 5 [(p2, 1), (p3, 1), (p397, 1)]
private def p2459 := certified 2459 2 [(p2, 1), (p1229, 1)]
private def p2621 := certified 2621 2 [(p2, 2), (p5, 1), (p131, 1)]
private def p2647 := certified 2647 3 [(p2, 1), (p3, 3), (p7, 2)]
private def p2699 := certified 2699 2 [(p2, 1), (p19, 1), (p71, 1)]
private def p2719 := certified 2719 3 [(p2, 1), (p3, 2), (p151, 1)]
private def p2753 := certified 2753 3 [(p2, 6), (p43, 1)]
private def p2797 := certified 2797 2 [(p2, 2), (p3, 1), (p233, 1)]
private def p2887 := certified 2887 5 [(p2, 1), (p3, 1), (p13, 1), (p37, 1)]
private def p2903 := certified 2903 5 [(p2, 1), (p1451, 1)]
private def p3119 := certified 3119 7 [(p2, 1), (p1559, 1)]
private def p3229 := certified 3229 6 [(p2, 2), (p3, 1), (p269, 1)]
private def p3313 := certified 3313 10 [(p2, 4), (p3, 2), (p23, 1)]
private def p3469 := certified 3469 2 [(p2, 2), (p3, 1), (p17, 2)]
private def p3511 := certified 3511 7 [(p2, 1), (p3, 3), (p5, 1), (p13, 1)]
private def p3671 := certified 3671 13 [(p2, 1), (p5, 1), (p367, 1)]
private def p3767 := certified 3767 5 [(p2, 1), (p7, 1), (p269, 1)]
private def p3793 := certified 3793 5 [(p2, 4), (p3, 1), (p79, 1)]
private def p3863 := certified 3863 5 [(p2, 1), (p1931, 1)]
private def p4201 := certified 4201 11 [(p2, 3), (p3, 1), (p5, 2), (p7, 1)]
private def p4283 := certified 4283 2 [(p2, 1), (p2141, 1)]
private def p4583 := certified 4583 5 [(p2, 1), (p29, 1), (p79, 1)]
private def p4639 := certified 4639 3 [(p2, 1), (p3, 1), (p773, 1)]
private def p4703 := certified 4703 5 [(p2, 1), (p2351, 1)]
private def p4783 := certified 4783 6 [(p2, 1), (p3, 1), (p797, 1)]
private def p5003 := certified 5003 2 [(p2, 1), (p41, 1), (p61, 1)]
private def p5237 := certified 5237 3 [(p2, 2), (p7, 1), (p11, 1), (p17, 1)]
private def p5351 := certified 5351 11 [(p2, 1), (p5, 2), (p107, 1)]
private def p5477 := certified 5477 2 [(p2, 2), (p37, 2)]
private def p5737 := certified 5737 5 [(p2, 3), (p3, 1), (p239, 1)]
private def p5807 := certified 5807 5 [(p2, 1), (p2903, 1)]
private def p6197 := certified 6197 2 [(p2, 2), (p1549, 1)]
private def p6269 := certified 6269 2 [(p2, 2), (p1567, 1)]
private def p6323 := certified 6323 2 [(p2, 1), (p29, 1), (p109, 1)]
private def p6781 := certified 6781 2 [(p2, 2), (p3, 1), (p5, 1), (p113, 1)]
private def p6947 := certified 6947 2 [(p2, 1), (p23, 1), (p151, 1)]
private def p7069 := certified 7069 2 [(p2, 2), (p3, 1), (p19, 1), (p31, 1)]
private def p7489 := certified 7489 7 [(p2, 6), (p3, 2), (p13, 1)]
private def p7603 := certified 7603 2 [(p2, 1), (p3, 1), (p7, 1), (p181, 1)]
private def p7727 := certified 7727 5 [(p2, 1), (p3863, 1)]
private def p7759 := certified 7759 3 [(p2, 1), (p3, 2), (p431, 1)]
private def p8273 := certified 8273 3 [(p2, 4), (p11, 1), (p47, 1)]
private def p8447 := certified 8447 5 [(p2, 1), (p41, 1), (p103, 1)]
private def p8521 := certified 8521 13 [(p2, 3), (p3, 1), (p5, 1), (p71, 1)]
private def p8713 := certified 8713 5 [(p2, 3), (p3, 2), (p11, 2)]
private def p8731 := certified 8731 2 [(p2, 1), (p3, 2), (p5, 1), (p97, 1)]
private def p8951 := certified 8951 13 [(p2, 1), (p5, 2), (p179, 1)]
private def p9227 := certified 9227 2 [(p2, 1), (p7, 1), (p659, 1)]
private def p9431 := certified 9431 7 [(p2, 1), (p5, 1), (p23, 1), (p41, 1)]
private def p9829 := certified 9829 10 [(p2, 2), (p3, 3), (p7, 1), (p13, 1)]
private def p10289 := certified 10289 3 [(p2, 4), (p643, 1)]
private def p10723 := certified 10723 2 [(p2, 1), (p3, 1), (p1787, 1)]
private def p11621 := certified 11621 2 [(p2, 2), (p5, 1), (p7, 1), (p83, 1)]
private def p11719 := certified 11719 6 [(p2, 1), (p3, 3), (p7, 1), (p31, 1)]
private def p12539 := certified 12539 2 [(p2, 1), (p6269, 1)]
private def p12647 := certified 12647 5 [(p2, 1), (p6323, 1)]
private def p13003 := certified 13003 5 [(p2, 1), (p3, 1), (p11, 1), (p197, 1)]
private def p13177 := certified 13177 5 [(p2, 3), (p3, 3), (p61, 1)]
private def p13709 := certified 13709 2 [(p2, 2), (p23, 1), (p149, 1)]
private def p15101 := certified 15101 2 [(p2, 2), (p5, 2), (p151, 1)]
private def p15907 := certified 15907 2 [(p2, 1), (p3, 1), (p11, 1), (p241, 1)]
private def p16547 := certified 16547 2 [(p2, 1), (p8273, 1)]
private def p17351 := certified 17351 11 [(p2, 1), (p5, 2), (p347, 1)]
private def p17707 := certified 17707 3 [(p2, 1), (p3, 1), (p13, 1), (p227, 1)]
private def p17791 := certified 17791 3 [(p2, 1), (p3, 1), (p5, 1), (p593, 1)]
private def p18199 := certified 18199 11 [(p2, 1), (p3, 3), (p337, 1)]
private def p18217 := certified 18217 7 [(p2, 3), (p3, 2), (p11, 1), (p23, 1)]
private def p18461 := certified 18461 2 [(p2, 2), (p5, 1), (p13, 1), (p71, 1)]
private def p19423 := certified 19423 3 [(p2, 1), (p3, 2), (p13, 1), (p83, 1)]
private def p19553 := certified 19553 3 [(p2, 5), (p13, 1), (p47, 1)]
private def p20047 := certified 20047 3 [(p2, 1), (p3, 1), (p13, 1), (p257, 1)]
private def p21193 := certified 21193 11 [(p2, 3), (p3, 1), (p883, 1)]
private def p21701 := certified 21701 2 [(p2, 2), (p5, 2), (p7, 1), (p31, 1)]
private def p22871 := certified 22871 7 [(p2, 1), (p5, 1), (p2287, 1)]
private def p23203 := certified 23203 3 [(p2, 1), (p3, 2), (p1289, 1)]
private def p24469 := certified 24469 14 [(p2, 2), (p3, 1), (p2039, 1)]
private def p25759 := certified 25759 3 [(p2, 1), (p3, 5), (p53, 1)]
private def p27617 := certified 27617 3 [(p2, 5), (p863, 1)]
private def p27809 := certified 27809 3 [(p2, 5), (p11, 1), (p79, 1)]
private def p31121 := certified 31121 3 [(p2, 4), (p5, 1), (p389, 1)]
private def p32999 := certified 32999 7 [(p2, 1), (p7, 1), (p2357, 1)]
private def p38749 := certified 38749 2 [(p2, 2), (p3, 1), (p3229, 1)]
private def p40241 := certified 40241 3 [(p2, 4), (p5, 1), (p503, 1)]
private def p43403 := certified 43403 2 [(p2, 1), (p21701, 1)]
private def p46877 := certified 46877 2 [(p2, 2), (p11719, 1)]
private def p47351 := certified 47351 13 [(p2, 1), (p5, 2), (p947, 1)]
private def p49069 := certified 49069 2 [(p2, 2), (p3, 2), (p29, 1), (p47, 1)]
private def p56369 := certified 56369 3 [(p2, 4), (p13, 1), (p271, 1)]
private def p60317 := certified 60317 2 [(p2, 2), (p17, 1), (p887, 1)]
private def p63577 := certified 63577 5 [(p2, 3), (p3, 2), (p883, 1)]
private def p65257 := certified 65257 5 [(p2, 3), (p3, 1), (p2719, 1)]
private def p65843 := certified 65843 2 [(p2, 1), (p7, 1), (p4703, 1)]
private def p67763 := certified 67763 2 [(p2, 1), (p17, 1), (p1993, 1)]
private def p71059 := certified 71059 7 [(p2, 1), (p3, 1), (p13, 1), (p911, 1)]
private def p73043 := certified 73043 2 [(p2, 1), (p59, 1), (p619, 1)]
private def p76031 := certified 76031 7 [(p2, 1), (p5, 1), (p7603, 1)]
private def p79063 := certified 79063 5 [(p2, 1), (p3, 1), (p13177, 1)]
private def p90281 := certified 90281 3 [(p2, 3), (p5, 1), (p37, 1), (p61, 1)]
private def p95443 := certified 95443 3 [(p2, 1), (p3, 1), (p15907, 1)]
private def p102793 := certified 102793 5 [(p2, 3), (p3, 1), (p4283, 1)]
private def p107021 := certified 107021 7 [(p2, 2), (p5, 1), (p5351, 1)]
private def p108533 := certified 108533 2 [(p2, 2), (p43, 1), (p631, 1)]
private def p117163 := certified 117163 13 [(p2, 1), (p3, 2), (p23, 1), (p283, 1)]
private def p125597 := certified 125597 3 [(p2, 2), (p17, 1), (p1847, 1)]
private def p154339 := certified 154339 3 [(p2, 1), (p3, 1), (p29, 1), (p887, 1)]
private def p160637 := certified 160637 2 [(p2, 2), (p7, 1), (p5737, 1)]
private def p180563 := certified 180563 2 [(p2, 1), (p90281, 1)]
private def p181213 := certified 181213 2 [(p2, 2), (p3, 1), (p15101, 1)]
private def p190717 := certified 190717 2 [(p2, 2), (p3, 1), (p23, 1), (p691, 1)]
private def p214043 := certified 214043 2 [(p2, 1), (p107021, 1)]
private def p221941 := certified 221941 7 [(p2, 2), (p3, 4), (p5, 1), (p137, 1)]
private def p228751 := certified 228751 3 [(p2, 1), (p3, 1), (p5, 4), (p61, 1)]
private def p234781 := certified 234781 6 [(p2, 2), (p3, 1), (p5, 1), (p7, 1), (p13, 1), (p43, 1)]
private def p237271 := certified 237271 6 [(p2, 1), (p3, 1), (p5, 1), (p11, 1), (p719, 1)]
private def p248789 := certified 248789 2 [(p2, 2), (p37, 1), (p41, 2)]
private def p265007 := certified 265007 5 [(p2, 1), (p7, 1), (p23, 1), (p823, 1)]
private def p299569 := certified 299569 11 [(p2, 4), (p3, 1), (p79, 2)]
private def p304631 := certified 304631 19 [(p2, 1), (p5, 1), (p41, 1), (p743, 1)]
private def p327583 := certified 327583 3 [(p2, 1), (p3, 2), (p18199, 1)]
private def p340297 := certified 340297 5 [(p2, 3), (p3, 1), (p11, 1), (p1289, 1)]
private def p351179 := certified 351179 2 [(p2, 1), (p53, 1), (p3313, 1)]
private def p361903 := certified 361903 3 [(p2, 1), (p3, 1), (p60317, 1)]
private def p371873 := certified 371873 3 [(p2, 5), (p11621, 1)]
private def p427307 := certified 427307 2 [(p2, 1), (p11, 1), (p19423, 1)]
private def p572137 := certified 572137 5 [(p2, 3), (p3, 1), (p31, 1), (p769, 1)]
private def p633767 := certified 633767 5 [(p2, 1), (p7, 2), (p29, 1), (p223, 1)]
private def p640477 := certified 640477 2 [(p2, 2), (p3, 2), (p17791, 1)]
private def p680417 := certified 680417 3 [(p2, 5), (p11, 1), (p1933, 1)]
private def p778111 := certified 778111 11 [(p2, 1), (p3, 1), (p5, 1), (p37, 1), (p701, 1)]
private def p790241 := certified 790241 3 [(p2, 5), (p5, 1), (p11, 1), (p449, 1)]
private def p811703 := certified 811703 5 [(p2, 1), (p107, 1), (p3793, 1)]
private def p964153 := certified 964153 5 [(p2, 3), (p3, 2), (p7, 1), (p1913, 1)]
private def p984299 := certified 984299 2 [(p2, 1), (p7, 1), (p167, 1), (p421, 1)]
private def p1159421 := certified 1159421 2 [(p2, 2), (p5, 1), (p29, 1), (p1999, 1)]
private def p1431977 := certified 1431977 3 [(p2, 3), (p7, 2), (p13, 1), (p281, 1)]
private def p1613179 := certified 1613179 2 [(p2, 1), (p3, 2), (p7, 2), (p31, 1), (p59, 1)]
private def p1716401 := certified 1716401 3 [(p2, 4), (p5, 2), (p7, 1), (p613, 1)]
private def p1909951 := certified 1909951 3 [(p2, 1), (p3, 1), (p5, 2), (p7, 1), (p17, 1), (p107, 1)]
private def p1912357 := certified 1912357 2 [(p2, 2), (p3, 3), (p17707, 1)]
private def p2039929 := certified 2039929 7 [(p2, 3), (p3, 1), (p11, 1), (p7727, 1)]
private def p2430569 := certified 2430569 3 [(p2, 3), (p7, 1), (p43403, 1)]
private def p2842361 := certified 2842361 6 [(p2, 3), (p5, 1), (p71059, 1)]
private def p2858893 := certified 2858893 2 [(p2, 2), (p3, 1), (p19, 1), (p12539, 1)]
private def p3839681 := certified 3839681 6 [(p2, 6), (p5, 1), (p13, 2), (p71, 1)]
private def p3856613 := certified 3856613 2 [(p2, 2), (p964153, 1)]
private def p3989159 := certified 3989159 11 [(p2, 1), (p73, 1), (p89, 1), (p307, 1)]
private def p4023323 := certified 4023323 2 [(p2, 1), (p17, 1), (p73, 1), (p1621, 1)]
private def p4246327 := certified 4246327 5 [(p2, 1), (p3, 2), (p7, 1), (p67, 1), (p503, 1)]
private def p4861139 := certified 4861139 2 [(p2, 1), (p2430569, 1)]
private def p5149189 := certified 5149189 6 [(p2, 2), (p3, 2), (p11, 1), (p13003, 1)]
private def p6113893 := certified 6113893 2 [(p2, 2), (p3, 1), (p577, 1), (p883, 1)]
private def p6917243 := certified 6917243 2 [(p2, 1), (p53, 1), (p65257, 1)]
private def p7978319 := certified 7978319 13 [(p2, 1), (p3989159, 1)]
private def p8620211 := certified 8620211 2 [(p2, 1), (p5, 1), (p43, 1), (p20047, 1)]
private def p9052871 := certified 9052871 7 [(p2, 1), (p5, 1), (p863, 1), (p1049, 1)]
private def p9068623 := certified 9068623 3 [(p2, 1), (p3, 1), (p571, 1), (p2647, 1)]
private def p9893399 := certified 9893399 17 [(p2, 1), (p73, 1), (p67763, 1)]
private def p10873601 := certified 10873601 3 [(p2, 8), (p5, 2), (p1699, 1)]
private def p15447547 := certified 15447547 2 [(p2, 1), (p3, 2), (p29, 1), (p101, 1), (p293, 1)]
private def p15922021 := certified 15922021 7 [(p2, 2), (p3, 1), (p5, 1), (p263, 1), (p1009, 1)]
private def p15956639 := certified 15956639 17 [(p2, 1), (p7978319, 1)]
private def p17231989 := certified 17231989 2 [(p2, 2), (p3, 1), (p409, 1), (p3511, 1)]
private def p19786799 := certified 19786799 7 [(p2, 1), (p9893399, 1)]
private def p21747203 := certified 21747203 2 [(p2, 1), (p10873601, 1)]
private def p23676643 := certified 23676643 3 [(p2, 1), (p3, 2), (p11, 1), (p197, 1), (p607, 1)]
private def p24584291 := certified 24584291 2 [(p2, 1), (p5, 1), (p19, 1), (p47, 1), (p2753, 1)]
private def p25698479 := certified 25698479 7 [(p2, 1), (p13, 2), (p76031, 1)]
private def p26229631 := certified 26229631 12 [(p2, 1), (p3, 1), (p5, 1), (p7, 1), (p29, 1), (p59, 1), (p73, 1)]
private def p31913279 := certified 31913279 13 [(p2, 1), (p15956639, 1)]
private def p37037047 := certified 37037047 3 [(p2, 1), (p3, 1), (p1063, 1), (p5807, 1)]
private def p37699759 := certified 37699759 3 [(p2, 1), (p3, 2), (p457, 1), (p4583, 1)]
private def p40825021 := certified 40825021 2 [(p2, 2), (p3, 1), (p5, 1), (p680417, 1)]
private def p45839561 := certified 45839561 3 [(p2, 3), (p5, 1), (p13, 2), (p6781, 1)]
private def p46342633 := certified 46342633 15 [(p2, 3), (p3, 1), (p7, 2), (p157, 1), (p251, 1)]
private def p50726393 := certified 50726393 3 [(p2, 3), (p2267, 1), (p2797, 1)]
private def p55663067 := certified 55663067 2 [(p2, 1), (p17, 1), (p211, 1), (p7759, 1)]
private def p60058181 := certified 60058181 2 [(p2, 2), (p5, 1), (p7, 1), (p13, 1), (p32999, 1)]
private def p63826559 := certified 63826559 11 [(p2, 1), (p31913279, 1)]
private def p91364879 := certified 91364879 7 [(p2, 1), (p11, 1), (p23, 1), (p180563, 1)]
private def p94535209 := certified 94535209 7 [(p2, 3), (p3, 3), (p269, 1), (p1627, 1)]
private def p139027897 := certified 139027897 11 [(p2, 3), (p3, 2), (p7, 2), (p157, 1), (p251, 1)]
private def p150799037 := certified 150799037 2 [(p2, 2), (p37699759, 1)]
private def p217533623 := certified 217533623 5 [(p2, 1), (p19, 1), (p89, 1), (p131, 1), (p491, 1)]
private def p240956983 := certified 240956983 3 [(p2, 1), (p3, 2), (p7, 1), (p1912357, 1)]
private def p272058691 := certified 272058691 3 [(p2, 1), (p3, 1), (p5, 1), (p9068623, 1)]
private def p331213507 := certified 331213507 2 [(p2, 1), (p3, 1), (p13, 1), (p4246327, 1)]
private def p365167753 := certified 365167753 5 [(p2, 3), (p3, 1), (p17, 1), (p97, 1), (p9227, 1)]
private def p408250211 := certified 408250211 6 [(p2, 1), (p5, 1), (p40825021, 1)]
private def p417083683 := certified 417083683 5 [(p2, 1), (p3, 1), (p4201, 1), (p16547, 1)]
private def p445304537 := certified 445304537 3 [(p2, 3), (p55663067, 1)]
private def p557461711 := certified 557461711 12 [(p2, 1), (p3, 3), (p5, 1), (p13, 2), (p19, 1), (p643, 1)]
private def p719393273 := certified 719393273 3 [(p2, 3), (p13, 1), (p6917243, 1)]
private def p774493229 := certified 774493229 2 [(p2, 2), (p167, 1), (p1159421, 1)]
private def p901487593 := certified 901487593 5 [(p2, 3), (p3, 2), (p2699, 1), (p4639, 1)]
private def p906814189 := certified 906814189 2 [(p2, 2), (p3, 2), (p7, 2), (p59, 1), (p8713, 1)]
private def p959022901 := certified 959022901 2 [(p2, 2), (p3, 2), (p5, 2), (p11, 1), (p73, 1), (p1327, 1)]
private def p1136162761 := certified 1136162761 7 [(p2, 3), (p3, 1), (p5, 1), (p19, 1), (p547, 1), (p911, 1)]
private def p1251251039 := certified 1251251039 17 [(p2, 1), (p41, 1), (p193, 1), (p79063, 1)]
private def p1665157541 := certified 1665157541 2 [(p2, 2), (p5, 1), (p107, 1), (p778111, 1)]
private def p2037069757 := certified 2037069757 2 [(p2, 2), (p3, 3), (p1759, 1), (p10723, 1)]
private def p2189687629 := certified 2189687629 2 [(p2, 2), (p3, 1), (p599, 1), (p304631, 1)]
private def p2216111033 := certified 2216111033 3 [(p2, 3), (p151, 1), (p487, 1), (p3767, 1)]
private def p2268845017 := certified 2268845017 7 [(p2, 3), (p3, 1), (p94535209, 1)]
private def p3344770267 := certified 3344770267 2 [(p2, 1), (p3, 1), (p557461711, 1)]
private def p3369316931 := certified 3369316931 2 [(p2, 1), (p5, 1), (p7, 2), (p19, 1), (p361903, 1)]
private def p3753753083 := certified 3753753083 2 [(p2, 1), (p37, 1), (p50726393, 1)]
private def p4377607693 := certified 4377607693 2 [(p2, 2), (p3, 1), (p191, 1), (p1909951, 1)]
private def p5067566653 := certified 5067566653 5 [(p2, 2), (p3, 1), (p17, 1), (p31, 1), (p107, 1), (p7489, 1)]
private def p7239380933 := certified 7239380933 2 [(p2, 2), (p7, 2), (p1889, 1), (p19553, 1)]
private def p7432135699 := certified 7432135699 3 [(p2, 1), (p3, 1), (p13, 1), (p2459, 1), (p38749, 1)]
private def p9637254923 := certified 9637254923 2 [(p2, 1), (p46877, 1), (p102793, 1)]
private def p11261259239 := certified 11261259239 29 [(p2, 1), (p17, 1), (p331213507, 1)]
private def p15329384267 := certified 15329384267 2 [(p2, 1), (p7, 1), (p383, 1), (p2858893, 1)]
private def p19192086521 := certified 19192086521 6 [(p2, 3), (p5, 1), (p53, 1), (p9052871, 1)]
private def p33783777689 := certified 33783777689 3 [(p2, 3), (p18461, 1), (p228751, 1)]
private def p41548577387 := certified 41548577387 2 [(p2, 1), (p281, 1), (p631, 1), (p117163, 1)]
private def p42080716999 := certified 42080716999 3 [(p2, 1), (p3, 3), (p17, 1), (p45839561, 1)]
private def p45044467901 := certified 45044467901 7 [(p2, 2), (p5, 2), (p61, 1), (p131, 1), (p56369, 1)]
private def p52561003559 := certified 52561003559 7 [(p2, 1), (p7, 2), (p193, 1), (p757, 1), (p3671, 1)]
private def p57348059393 := certified 57348059393 3 [(p2, 8), (p13, 1), (p17231989, 1)]
private def p83764930789 := certified 83764930789 2 [(p2, 2), (p3, 4), (p7, 1), (p11, 1), (p1163, 1), (p2887, 1)]
private def p101351333063 := certified 101351333063 5 [(p2, 1), (p7, 1), (p7239380933, 1)]
private def p104552541991 := certified 104552541991 3 [(p2, 1), (p3, 3), (p5, 1), (p13, 1), (p47, 1), (p633767, 1)]
private def p163335758029 := certified 163335758029 6 [(p2, 2), (p3, 1), (p1579, 1), (p8620211, 1)]
private def p163506985379 := certified 163506985379 2 [(p2, 1), (p11, 1), (p7432135699, 1)]
private def p243317125757 := certified 243317125757 2 [(p2, 2), (p149, 1), (p408250211, 1)]
private def p304053999181 := certified 304053999181 10 [(p2, 2), (p3, 1), (p5, 1), (p5067566653, 1)]
private def p369537884741 := certified 369537884741 2 [(p2, 2), (p5, 1), (p41, 1), (p71, 1), (p463, 1), (p13709, 1)]
private def p370615833527 := certified 370615833527 5 [(p2, 1), (p8521, 1), (p21747203, 1)]
private def p443811295283 := certified 443811295283 2 [(p2, 1), (p353, 1), (p3469, 1), (p181213, 1)]
private def p464640444421 := certified 464640444421 2 [(p2, 2), (p3, 1), (p5, 1), (p107, 1), (p113, 1), (p640477, 1)]
private def p627315251947 := certified 627315251947 2 [(p2, 1), (p3, 1), (p104552541991, 1)]
private def p681615651953 := certified 681615651953 3 [(p2, 4), (p2153, 1), (p19786799, 1)]
private def p912161997541 := certified 912161997541 6 [(p2, 2), (p3, 2), (p5, 1), (p5067566653, 1)]
private def p972172655263 := certified 972172655263 6 [(p2, 1), (p3, 2), (p79, 1), (p2087, 1), (p327583, 1)]
private def p1250828438149 := certified 1250828438149 6 [(p2, 2), (p3, 2), (p19, 1), (p37, 1), (p2161, 1), (p22871, 1)]
private def p1272117649837 := certified 1272117649837 5 [(p2, 2), (p3, 1), (p11, 1), (p9637254923, 1)]
private def p1807498648481 := certified 1807498648481 3 [(p2, 5), (p5, 1), (p7, 3), (p23, 1), (p1431977, 1)]
private def p2736485992601 := certified 2736485992601 3 [(p2, 3), (p5, 2), (p97, 1), (p113, 1), (p127, 1), (p9829, 1)]
private def p4875033080087 := certified 4875033080087 5 [(p2, 1), (p13, 1), (p237271, 1), (p790241, 1)]
private def p6169963741957 := certified 6169963741957 2 [(p2, 2), (p3, 5), (p7, 1), (p906814189, 1)]
private def p7117025928359 := certified 7117025928359 7 [(p2, 1), (p79, 1), (p45044467901, 1)]
private def p8209457977789 := certified 8209457977789 2 [(p2, 2), (p3, 2), (p23, 1), (p23203, 1), (p427307, 1)]
private def p8226618322627 := certified 8226618322627 3 [(p2, 1), (p3, 2), (p11, 1), (p41548577387, 1)]
private def p24628373933333 := certified 24628373933333 2 [(p2, 2), (p13, 1), (p1297, 1), (p365167753, 1)]
private def p26354903717657 := certified 26354903717657 3 [(p2, 3), (p125597, 1), (p26229631, 1)]
private def p73885121799989 := certified 73885121799989 2 [(p2, 2), (p19, 1), (p972172655263, 1)]
private def p221655365399953 := certified 221655365399953 5 [(p2, 4), (p3, 4), (p11, 1), (p151, 1), (p641, 1), (p160637, 1)]
private def p664966096199777 := certified 664966096199777 5 [(p2, 5), (p7, 1), (p37, 1), (p89, 1), (p901487593, 1)]
private def p1994898288599297 := certified 1994898288599297 3 [(p2, 8), (p19, 1), (p25759, 1), (p15922021, 1)]
private def p5984694865788929 := certified 5984694865788929 3 [(p2, 15), (p1999, 1), (p91364879, 1)]
private def p17954084597364737 := certified 17954084597364737 3 [(p2, 11), (p2621, 1), (p3344770267, 1)]
private def p53862253792063489 := certified 53862253792063489 14 [(p2, 12), (p3, 3), (p53, 2), (p61, 1), (p2842361, 1)]
private def p161586761375997953 := certified 161586761375997953 3 [(p2, 13), (p23, 1), (p421, 1), (p2037069757, 1)]
private def p484760284127789057 := certified 484760284127789057 3 [(p2, 15), (p41, 1), (p607, 1), (p5477, 1), (p108533, 1)]
private def p1454280852383334401 := certified 1454280852383334401 3 [(p2, 17), (p5, 2), (p443811295283, 1)]
private def p4362842557147906049 := certified 4362842557147906049 3 [(p2, 17), (p7, 1), (p113, 1), (p42080716999, 1)]
private def p13088527671438082049 := certified 13088527671438082049 3 [(p2, 20), (p17351, 1), (p719393273, 1)]
private def p39265583014283837441 := certified 39265583014283837441 3 [(p2, 24), (p5, 1), (p43, 1), (p157, 1), (p1723, 1), (p40241, 1)]
private def p117796749042742460417 := certified 117796749042742460417 3 [(p2, 23), (p11, 2), (p53, 1), (p2189687629, 1)]
private def p353390247127464017921 := certified 353390247127464017921 3 [(p2, 28), (p5, 1), (p3119, 1), (p8951, 1), (p9431, 1)]
private def p1060170741381351866369 := certified 1060170741381351866369 3 [(p2, 25), (p27809, 1), (p1136162761, 1)]
private def p3180512224141941669889 := certified 3180512224141941669889 7 [(p2, 27), (p3, 1), (p17, 1), (p464640444421, 1)]
private def p9541536672424080179201 := certified 9541536672424080179201 3 [(p2, 31), (p5, 2), (p19, 1), (p43, 1), (p217533623, 1)]
private def p28624610017263650603009 := certified 28624610017263650603009 3 [(p2, 31), (p221941, 1), (p60058181, 1)]
private def p85873830051763034521601 := certified 85873830051763034521601 15 [(p2, 32), (p5, 2), (p31121, 1), (p25698479, 1)]
private def p257621490155164549513217 := certified 257621490155164549513217 3 [(p2, 35), (p13, 1), (p19, 1), (p643, 1), (p997, 1), (p47351, 1)]
private def p772864470465081331679233 := certified 772864470465081331679233 5 [(p2, 35), (p3, 1), (p11, 1), (p681615651953, 1)]
private def p2318593411394797318438913 := certified 2318593411394797318438913 3 [(p2, 36), (p31, 1), (p71, 1), (p15329384267, 1)]
private def p6955780234179925189328897 := certified 6955780234179925189328897 3 [(p2, 39), (p7, 1), (p1807498648481, 1)]
private def p20867340702534827765661697 := certified 20867340702534827765661697 7 [(p2, 41), (p3, 1), (p13, 1), (p243317125757, 1)]
private def p62602022107492333110951937 := certified 62602022107492333110951937 10 [(p2, 42), (p3, 1), (p7, 1), (p29, 1), (p97, 1), (p240956983, 1)]
private def p187806066321936039611990017 := certified 187806066321936039611990017 10 [(p2, 43), (p3, 1), (p7117025928359, 1)]
private def p563418198965799322742947841 := certified 563418198965799322742947841 3 [(p2, 44), (p5, 1), (p7, 1), (p17, 1), (p19, 1), (p59, 1), (p193, 1), (p248789, 1)]
private def p1690254596894143413810626561 := certified 1690254596894143413810626561 3 [(p2, 46), (p5, 1), (p13, 1), (p369537884741, 1)]
private def p5070763790677152585618554881 := certified 5070763790677152585618554881 13 [(p2, 48), (p3, 2), (p5, 1), (p19, 1), (p5237, 1), (p4023323, 1)]
private def p15212291372006406483928416257 := certified 15212291372006406483928416257 3 [(p2, 49), (p997, 1), (p1721, 1), (p2267, 1), (p6947, 1)]
private def p45636874115943221208073371649 := certified 45636874115943221208073371649 13 [(p2, 56), (p3, 1), (p11, 1), (p19192086521, 1)]
private def p136910622347590972843969478657 := certified 136910622347590972843969478657 3 [(p2, 52), (p617, 1), (p2081, 1), (p23676643, 1)]
private def p410731867042480184556129353729 := certified 410731867042480184556129353729 3 [(p2, 56), (p19, 1), (p49069, 1), (p6113893, 1)]
private def p1232195601124594278703889907713 := certified 1232195601124594278703889907713 3 [(p2, 55), (p307, 1), (p299569, 1), (p371873, 1)]
private def p3696586803371729194681588776961 := certified 3696586803371729194681588776961 14 [(p2, 59), (p3, 1), (p5, 1), (p265007, 1), (p1613179, 1)]
private def p11089760410109999437274035519489 := certified 11089760410109999437274035519489 14 [(p2, 62), (p3, 4), (p11, 1), (p19, 1), (p167, 1), (p293, 1), (p2903, 1)]
private def p33269281230327692468812892864513 := certified 33269281230327692468812892864513 3 [(p2, 61), (p23, 1), (p627315251947, 1)]
private def p99807843690966936505374182735873 := certified 99807843690966936505374182735873 3 [(p2, 65), (p73043, 1), (p37037047, 1)]
private def p299423531072873139400011983880193 := certified 299423531072873139400011983880193 5 [(p2, 63), (p3, 1), (p73, 1), (p983, 1), (p150799037, 1)]
private def p898270593217116008558028623183873 := certified 898270593217116008558028623183873 3 [(p2, 66), (p7, 1), (p17, 1), (p37, 1), (p53, 2), (p984299, 1)]
private def p2694811779635483825770695655161857 := certified 2694811779635483825770695655161857 3 [(p2, 68), (p109, 1), (p83764930789, 1)]
private def p8084435338904680589881010848530433 := certified 8084435338904680589881010848530433 5 [(p2, 68), (p3, 1), (p29, 1), (p154339, 1), (p2039929, 1)]
private def p24253306016695447451616733317562369 := certified 24253306016695447451616733317562369 14 [(p2, 71), (p3, 2), (p13, 1), (p31, 1), (p101, 1), (p131, 1), (p214043, 1)]
private def p72759918049831334564775239111147521 := certified 72759918049831334564775239111147521 37 [(p2, 71), (p3, 3), (p5, 1), (p103, 1), (p2216111033, 1)]
private def p218279754149307470218252366347501569 := certified 218279754149307470218252366347501569 6 [(p2, 73), (p13, 1), (p31, 1), (p57348059393, 1)]
private def p654839262447742960728408052524384257 := certified 654839262447742960728408052524384257 3 [(p2, 74), (p10289, 1), (p3369316931, 1)]
private def p1964517787339885446715352448761856001 := certified 1964517787339885446715352448761856001 11 [(p2, 77), (p3, 1), (p5, 3), (p43, 1), (p8447, 1), (p95443, 1)]
private def p5893553362004998114583229967542255617 := certified 5893553362004998114583229967542255617 3 [(p2, 78), (p7, 1), (p53, 1), (p52561003559, 1)]
private def p17680660085977819874796540055504551937 := certified 17680660085977819874796540055504551937 5 [(p2, 80), (p3, 1), (p4875033080087, 1)]
private def p53041980257893565072342337403748352001 := certified 53041980257893565072342337403748352001 11 [(p2, 81), (p3, 1), (p5, 3), (p61, 1), (p959022901, 1)]
private def p159125940773417149388351023051159109633 := certified 159125940773417149388351023051159109633 3 [(p2, 84), (p8226618322627, 1)]
private def p477377822319226279070019863613326491649 := certified 477377822319226279070019863613326491649 3 [(p2, 86), (p6169963741957, 1)]
private def p1432133466949090628187517265182866800641 := certified 1432133466949090628187517265182866800641 7 [(p2, 91), (p3, 3), (p5, 1), (p11, 1), (p101, 1), (p3856613, 1)]
private def p4296400400846343429533087760342426058753 := certified 4296400400846343429533087760342426058753 13 [(p2, 88), (p3, 1), (p7, 1), (p397, 1), (p1665157541, 1)]
private def p12889201202532531103393015034584057774081 := certified 12889201202532531103393015034584057774081 19 [(p2, 89), (p3, 1), (p5, 1), (p7, 1), (p31, 1), (p18217, 1), (p351179, 1)]
private def p38667603607563549959098697146192447406081 := certified 38667603607563549959098697146192447406081 6 [(p2, 92), (p5, 1), (p24469, 1), (p63826559, 1)]
private def p116002810822348978426453326482705183932417 := certified 116002810822348978426453326482705183932417 41 [(p2, 99), (p3, 1), (p137, 1), (p445304537, 1)]
private def p348008432465531696671274673991639023747073 := certified 348008432465531696671274673991639023747073 20 [(p2, 93), (p3, 2), (p7, 1), (p1367, 1), (p6197, 1), (p65843, 1)]
private def p1044025297395159079568252980856034087141377 := certified 1044025297395159079568252980856034087141377 3 [(p2, 95), (p26354903717657, 1)]
private def p3132075892173315715758819366747493265047553 := certified 3132075892173315715758819366747493265047553 3 [(p2, 98), (p73, 1), (p461, 1), (p863, 1), (p340297, 1)]
private def p9396227676491741921421379996059178148823041 := certified 9396227676491741921421379996059178148823041 3 [(p2, 102), (p5, 1), (p370615833527, 1)]
private def p28188683029471422812463455299973044336852993 := certified 28188683029471422812463455299973044336852993 5 [(p2, 100), (p3, 4), (p11, 2), (p2268845017, 1)]
private def p84566049088400324280787855376502669275299841 := certified 84566049088400324280787855376502669275299841 3 [(p2, 103), (p5, 1), (p11, 1), (p151, 1), (p1237, 1), (p811703, 1)]
private def p253698147264409958867821150982974065025744897 := certified 253698147264409958867821150982974065025744897 5 [(p2, 103), (p3, 2), (p17, 1), (p163506985379, 1)]
private def p761094441793016911302625110409470748938731521 := certified 761094441793016911302625110409470748938731521 13 [(p2, 105), (p3, 1), (p5, 1), (p1250828438149, 1)]
private def p2283283325374548038975864660394295957030699009 := certified 2283283325374548038975864660394295957030699009 23 [(p2, 106), (p3, 1), (p2143, 1), (p4377607693, 1)]
private def p6849849976119506505368449040416402631829749761 := certified 6849849976119506505368449040416402631829749761 14 [(p2, 109), (p3, 1), (p5, 1), (p599, 1), (p5003, 1), (p234781, 1)]
private def p20549549928313086918593167379499566052608573441 := certified 20549549928313086918593167379499566052608573441 3 [(p2, 109), (p5, 1), (p103, 1), (p12647, 1), (p4861139, 1)]
private def p61648649784855534968935628042988643904517046273 := certified 61648649784855534968935628042988643904517046273 10 [(p2, 111), (p3, 1), (p431, 1), (p4783, 1), (p3839681, 1)]
private def p184945949354190163384563109125897470729682681857 := certified 184945949354190163384563109125897470729682681857 3 [(p2, 114), (p7, 1), (p1272117649837, 1)]
private def p554837848062570490153689327377692412189048045569 := certified 554837848062570490153689327377692412189048045569 13 [(p2, 114), (p3, 1), (p7, 1), (p1272117649837, 1)]
private def p1664513544187150702400346220749195942963588366337 := certified 1664513544187150702400346220749195942963588366337 5 [(p2, 117), (p3, 2), (p19, 1), (p2383, 1), (p24584291, 1)]
private def p4993540632561285953701565547763474853008230055937 := certified 4993540632561285953701565547763474853008230055937 3 [(p2, 119), (p27617, 1), (p272058691, 1)]
private def p14980621897657937915186890783768800321349223448577 := certified 14980621897657937915186890783768800321349223448577 7 [(p2, 120), (p3, 1), (p23, 1), (p163335758029, 1)]
private def p44941865692963179921594393024323170507565427589121 := certified 44941865692963179921594393024323170507565427589121 6 [(p2, 120), (p5, 1), (p8731, 1), (p774493229, 1)]

private theorem lo2_0 : 11 ≤ T 2 0 := row2.ge

set_option maxRecDepth 10000 in
private theorem lo2_17 : 1251251039 ≤ T 2 17 :=
  short_bound [p31, p89, p263, p787, p2357, p7069, p21193, p63577, p190717, p572137, p1716401, p5149189, p15447547, p46342633, p139027897, p417083683, p1251251039]
    (by decide +kernel) lo2_0

set_option maxRecDepth 10000 in
private theorem lo2_34 : 161586761375997953 ≤ T 2 34 :=
  short_bound [p3753753083, p11261259239, p33783777689, p101351333063, p304053999181, p912161997541, p2736485992601, p8209457977789, p24628373933333, p73885121799989, p221655365399953, p664966096199777, p1994898288599297, p5984694865788929, p17954084597364737, p53862253792063489, p161586761375997953]
    (by decide +kernel) lo2_17

set_option maxRecDepth 10000 in
private theorem lo2_51 : 20867340702534827765661697 ≤ T 2 51 :=
  short_bound [p484760284127789057, p1454280852383334401, p4362842557147906049, p13088527671438082049, p39265583014283837441, p117796749042742460417, p353390247127464017921, p1060170741381351866369, p3180512224141941669889, p9541536672424080179201, p28624610017263650603009, p85873830051763034521601, p257621490155164549513217, p772864470465081331679233, p2318593411394797318438913, p6955780234179925189328897, p20867340702534827765661697]
    (by decide +kernel) lo2_34

set_option maxRecDepth 10000 in
private theorem lo2_68 : 2694811779635483825770695655161857 ≤ T 2 68 :=
  short_bound [p62602022107492333110951937, p187806066321936039611990017, p563418198965799322742947841, p1690254596894143413810626561, p5070763790677152585618554881, p15212291372006406483928416257, p45636874115943221208073371649, p136910622347590972843969478657, p410731867042480184556129353729, p1232195601124594278703889907713, p3696586803371729194681588776961, p11089760410109999437274035519489, p33269281230327692468812892864513, p99807843690966936505374182735873, p299423531072873139400011983880193, p898270593217116008558028623183873, p2694811779635483825770695655161857]
    (by decide +kernel) lo2_51

set_option maxRecDepth 10000 in
private theorem lo2_85 : 348008432465531696671274673991639023747073 ≤ T 2 85 :=
  short_bound [p8084435338904680589881010848530433, p24253306016695447451616733317562369, p72759918049831334564775239111147521, p218279754149307470218252366347501569, p654839262447742960728408052524384257, p1964517787339885446715352448761856001, p5893553362004998114583229967542255617, p17680660085977819874796540055504551937, p53041980257893565072342337403748352001, p159125940773417149388351023051159109633, p477377822319226279070019863613326491649, p1432133466949090628187517265182866800641, p4296400400846343429533087760342426058753, p12889201202532531103393015034584057774081, p38667603607563549959098697146192447406081, p116002810822348978426453326482705183932417, p348008432465531696671274673991639023747073]
    (by decide +kernel) lo2_68

set_option maxRecDepth 10000 in
private theorem lo2_102 : 44941865692963179921594393024323170507565427589121 ≤ T 2 102 :=
  short_bound [p1044025297395159079568252980856034087141377, p3132075892173315715758819366747493265047553, p9396227676491741921421379996059178148823041, p28188683029471422812463455299973044336852993, p84566049088400324280787855376502669275299841, p253698147264409958867821150982974065025744897, p761094441793016911302625110409470748938731521, p2283283325374548038975864660394295957030699009, p6849849976119506505368449040416402631829749761, p20549549928313086918593167379499566052608573441, p61648649784855534968935628042988643904517046273, p184945949354190163384563109125897470729682681857, p554837848062570490153689327377692412189048045569, p1664513544187150702400346220749195942963588366337, p4993540632561285953701565547763474853008230055937, p14980621897657937915186890783768800321349223448577, p44941865692963179921594393024323170507565427589121]
    (by decide +kernel) lo2_85

/- 指数较大时，按 32 次一组反复作模平方。 -/
private def sqSteps (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | i+1, x => sqSteps n i (Nat.mod (Nat.pow x 2) n)

private def blocks (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | i+1, x => blocks n i (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (x) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n) 2) n)

private def runSq (n a c j : ℕ) := sqSteps n (j%32) (blocks n (j/32) (powRem n a c))

private theorem sqSteps_cast (n i x : ℕ) :
    (sqSteps n i x : ZMod n) = (x : ZMod n) ^ (2^i : ℕ) := by
  induction i generalizing x with
  | zero => simp [sqSteps]
  | succ i ih =>
    rw [sqSteps, ih]
    change (((x^2 % n : ℕ) : ZMod n) ^ (2^i : ℕ)) = _
    rw [ZMod.natCast_mod, Nat.cast_pow, ← pow_mul, pow_succ']

private theorem blocks_cast (n i x : ℕ) :
    (blocks n i x : ZMod n) = (x : ZMod n) ^ (2^(32*i) : ℕ) := by
  induction i generalizing x with
  | zero => simp [blocks]
  | succ i ih =>
    change (blocks n i (sqSteps n 32 x) : ZMod n) = _
    rw [ih,sqSteps_cast,← pow_mul,← pow_add,show 32+32*i = 32*i.succ by omega]

private theorem runSq_cast (n a c j : ℕ) :
    (runSq n a c j : ZMod n) = (a : ZMod n) ^ (c*2^j) := by
  rw [runSq, sqSteps_cast, blocks_cast, powRem_cast, ← pow_mul, ← pow_mul,
    ← pow_add, show 32*(j/32)+j%32 = j by omega]

/-- A prime divisor of a composite candidate would be at most its square root.
The certified power of two divides the order of a unit modulo every such divisor. -/
private theorem proth {n c j a : ℕ} (hn : 2 < n) (ho : n % 2 = 1)
    (hs : n ≤ (2 ^ (j + 1)) ^ 2)
    (hr : runSq n a c j + 1 = n) : n.Prime := by
  by_contra hc
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd n
  have hp2 : 2 < p := by
    have h2 := hp.two_le
    by_contra! h
    have he : p = 2 := by omega
    rw [he] at hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2 < p) := ⟨hp2⟩
  have hzero : (n : ZMod n) = 0 := ZMod.natCast_self n
  have hres : (a : ZMod n) ^ (c * 2 ^ j) + 1 = 0 := by
    rw [← runSq_cast, ← Nat.cast_one, ← Nat.cast_add, hr, hzero]
  have hmap := congrArg (ZMod.castHom hd (ZMod p)) hres
  have hpow : ((a : ZMod p) ^ c) ^ (2 ^ j) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [map_add, map_pow, map_natCast, map_one, map_zero, ← pow_mul] using hmap
  have hfull : ((a : ZMod p) ^ c) ^ (2 ^ (j+1)) = 1 := by
    rw [pow_succ, pow_mul, hpow]
    norm_num
  have hunit : (a : ZMod p) ^ c ≠ 0 := by
    intro hx
    simp [hx] at hfull
  have horder := orderOf_eq_prime_pow (x := (a : ZMod p) ^ c)
    (p := 2) (hpow ▸ ZMod.neg_one_ne_one) hfull
  have hdiv := ZMod.orderOf_dvd_card_sub_one hunit
  rw [horder] at hdiv
  have hle := Nat.le_of_dvd (show 0 < p-1 by omega) hdiv
  have hmin : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  have hlt : 2 ^ (j+1) < p := by omega
  exact (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).not_ge (hmin.trans hs)

/-- 三元组 (c,j,a) 表示候选素数 c·2^(j+1)+1 及其见证 a。 -/
private def longChain (x z : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => x == z
  | (c,j,a) :: rest =>
    let n := c * 2^(j+1) + 1
    decide (n < 3*x ∧ 2 < n ∧ n % 2 = 1 ∧ n ≤ (2^(j+1))^2 ∧
      runSq n a c j + 1 = n) && longChain n z rest

private theorem long_bound {r k x z : ℕ} (ps : List (ℕ × ℕ × ℕ))
    (h : longChain x z ps = true) (hx : x ≤ T r k) : z ≤ T r (k+ps.length) := by
  induction ps generalizing k x with
  | nil =>
    simp [longChain] at h
    simpa [h] using hx
  | cons pair ps ih =>
    obtain ⟨c,j,a⟩ := pair
    simp only [longChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hg, hn, ho, hs, hr⟩, ht⟩ := h
    simpa [Nat.add_assoc, Nat.add_comm 1] using
      ih ht (advance hx (proth hn ho hs hr) hg)


set_option maxRecDepth 30000 in
private theorem lo2_127 : 1707509347771650621*2^144+1 ≤ T 2 127 :=
  long_bound
    [(1661853789978378198,105,5),(1246390342483783528,107,3),(1869585513725675195,108,3),(1402189135294256310,110,17),
     (2103283702941384445,111,3),(1577462777206038235,113,3),(1183097082904528638,115,13),(1774645624356792780,116,7),
     (1330984218267594456,118,13),(1996476327401391606,119,5),(1497357245551043649,121,5),(2246035868326565411,122,3),
     (1684526901244923948,124,5),(1263395175933692795,126,3),(1895092763900539150,127,3),(1421319572925404298,129,5),
     (2131979359388106341,130,3),(1598984519541079701,132,5),(1199238389655809762,134,3),(1798857584483714593,135,3),
     (1349143188362785923,137,5),(2023714782544178751,138,7),(1517786086908134060,140,3),(2276679130362200995,141,3),
     (1707509347771650621,143,5)]
    (by decide +kernel) lo2_102

set_option maxRecDepth 30000 in
private theorem lo2_152 : 1315814389167248061*2^184+1 ≤ T 2 152 :=
  long_bound
    [(1280632010828737938,145,5),(1920948016243106804,146,3),(1440711012182330036,148,3),(2161066518273494979,149,5),
     (1620799888705121181,151,5),(1215599916528840777,153,17),(1823399874793261134,154,5),(1367549906094945801,156,5),
     (2051324859142418608,157,3),(1538493644356813788,159,11),(1153870233267610290,161,7),(1730805349901415300,162,7),
     (1298104012426061465,164,3),(1947156018639092098,165,3),(1460367013979319061,167,3),(2190550520968978431,168,5),
     (1642912890726733805,170,3),(1232184668045050353,172,5),(1848277002067575492,173,17),(1386207751550681431,175,3),
     (2079311627326021974,176,7),(1559483720494516427,178,3),(1169612790370887311,180,3),(1754419185556330944,181,5),
     (1315814389167248061,183,5)]
    (by decide +kernel) lo2_127

set_option maxRecDepth 30000 in
private theorem lo2_177 : 2027944981969279979*2^223+1 ≤ T 2 177 :=
  long_bound
    [(1973721583750872053,184,3),(1480291187813154000,186,13),(2220436781719730967,187,5),(1665327586289798185,189,3),
     (1248995689717348567,191,3),(1873493534576022773,192,3),(1405120150932016955,194,3),(2107680226398025383,195,7),
     (1580760169798518973,197,3),(1185570127348889208,199,7),(1778355191023333709,200,3),(1333766393267500166,202,3),
     (2000649589901250228,203,13),(1500487192425937534,205,3),(2250730788638906261,206,3),(1688048091479179655,208,3),
     (1266036068609384696,210,3),(1899054102914077006,211,3),(1424290577185557745,213,3),(2136435865778336570,214,3),
     (1602326899333752425,216,3),(1201745174500314260,218,3),(1802617761750471261,219,5),(1351963321312853415,221,7),
     (2027944981969279979,222,3)]
    (by decide +kernel) lo2_152

set_option maxRecDepth 30000 in
private theorem lo2_202 : 1562743531212307452*2^263+1 ≤ T 2 202 :=
  long_bound
    [(1520958736476959921,224,3),(2281438104715439782,225,3),(1711078578536579626,227,3),(1283308933902434719,229,3),
     (1924963400853651980,230,3),(1443722550640238778,232,5),(2165583825960358140,233,13),(1624187869470268582,235,3),
     (1218140902102701262,237,3),(1827211353154051817,238,3),(1370408514865538849,240,3),(2055612772298308219,241,3),
     (1541709579223731115,243,3),(1156282184417798298,245,5),(1734423276626697446,246,3),(1300817457470023049,248,3),
     (1951226186205034500,249,7),(1463419639653775756,251,3),(2195129459480663388,252,5),(1646347094610497490,254,11),
     (1234760320957872986,256,3),(1852140481436809102,257,3),(1389105361077606816,259,5),(2083658041616410214,260,3),
     (1562743531212307452,262,5)]
    (by decide +kernel) lo2_177

set_option maxRecDepth 30000 in
private theorem lo2_227 : 1204257199312375425*2^303+1 ≤ T 2 227 :=
  long_bound
    [(1172057648409230478,264,5),(1758086472613845660,265,23),(1318564854460383921,267,5),(1977847281690575651,268,3),
     (1483385461267931444,270,3),(2225078191901896983,271,7),(1668808643926422712,273,3),(1251606482944816665,275,7),
     (1877409724417224534,276,31),(1408057293312918351,278,7),(2112085939969377232,279,3),(1584064454977032864,281,5),
     (1188048341232774630,283,11),(1782072511849161900,284,7),(1336554383886871401,286,29),(2004831575830307052,287,5),
     (1503623681872730260,289,3),(2255435522809095359,290,3),(1691576642106821505,292,11),(1268682481580116026,294,11),
     (1903023722370173958,295,11),(1427267791777630452,297,7),(2140901687666445591,298,17),(1605676265749833990,300,7),
     (1204257199312375425,302,11)]
    (by decide +kernel) lo2_202

set_option maxRecDepth 30000 in
private theorem lo2_252 : 1856012036691212629*2^342+1 ≤ T 2 252 :=
  long_bound
    [(1806385798968562993,303,3),(1354789349226422113,305,3),(2032184023839633132,306,5),(1524138017879724713,308,3),
     (2286207026819587048,309,3),(1714655270114690176,311,3),(1285991452586017404,313,5),(1928987178879025997,314,3),
     (1446740384159269431,316,5),(2170110576238903890,317,7),(1627582932179177857,319,3),(1220687199134383233,321,5),
     (1831030798701574772,322,3),(1373273099026181075,324,3),(2059909648539271473,325,5),(1544932236404453587,327,3),
     (1158699177303340158,329,5),(1738048765955010227,330,3),(1303536574466257481,332,3),(1955304861699386149,333,3),
     (1466478646274539152,335,5),(2199717969411808586,336,3),(1649788477058856356,338,3),(1237341357794141753,340,3),
     (1856012036691212629,341,3)]
    (by decide +kernel) lo2_227

set_option maxRecDepth 30000 in
private theorem lo2_277 : 1430251229683166842*2^382+1 ≤ T 2 277 :=
  long_bound
    [(1392009027518409363,343,11),(2088013541277614003,344,3),(1566010155958210430,346,3),(1174507616968657748,348,3),
     (1761761425452986587,349,3),(1321321069089739872,351,5),(1981981603634609780,352,3),(1486486202725957311,354,11),
     (2229729304088935630,355,3),(1672296978066701722,357,3),(1254222733550026215,359,13),(1881334100325039315,360,11),
     (1411000575243779285,362,3),(2116500862865668078,363,3),(1587375647149251037,365,3),(1190531735361938223,367,23),
     (1785797603042906933,368,3),(1339348202282179817,370,3),(2009022303423269676,371,5),(1506766727567452248,373,5),
     (2260150091351178299,374,3),(1695112568513383343,376,3),(1271334426385037291,378,3),(1907001639577555873,379,3),
     (1430251229683166842,381,3)]
    (by decide +kernel) lo2_252

set_option maxRecDepth 30000 in
private theorem lo2_302 : 2204316070769689041*2^421+1 ≤ T 2 302 :=
  long_bound
    [(2145376844524749632,382,3),(1609032633393562074,384,11),(1206774475045171545,386,7),(1810161712567757266,387,3),
     (1357621284425817742,389,3),(2036431926638726597,390,3),(1527323944979044803,392,5),(2290985917468567009,393,3),
     (1718239438101425022,395,5),(1288679578576068717,397,7),(1933019367864102962,398,3),(1449764525898077120,400,3),
     (2174646788847115632,401,11),(1630985091635336686,403,3),(1223238818726502369,405,5),(1834858228089753372,406,5),
     (1376143671067314918,408,5),(2064215506600972357,409,3),(1548161629950729240,411,7),(1161121222463046784,413,3),
     (1741681833694569885,414,7),(1306261375270927170,416,7),(1959392062906390609,417,3),(1469544047179792696,419,3),
     (2204316070769689041,420,5)]
    (by decide +kernel) lo2_277

set_option maxRecDepth 30000 in
private theorem lo2_327 : 1698655886116560819*2^461+1 ≤ T 2 327 :=
  long_bound
    [(1653237053077266500,422,3),(1239927789807949664,424,3),(1859891684711924412,425,13),(1394918763533943300,427,11),
     (2092378145300914838,428,3),(1569283608975685917,430,5),(1176962706731764160,432,3),(1765444060097646177,433,7),
     (1324083045073234605,435,11),(1986124567609851753,436,5),(1489593425707388612,438,3),(2234390138561082888,439,7),
     (1675792603920812134,441,3),(1256844452940609037,443,3),(1885266679410913355,444,3),(1413950009558184884,446,3),
     (2120925014337277323,447,13),(1590693760752957975,449,7),(1193020320564718347,451,5),(1789530480847077440,452,3),
     (1342147860635307954,454,5),(2013221790952961433,455,7),(1509916343214720930,457,13),(2264874514822081305,458,17),
     (1698655886116560819,460,11)]
    (by decide +kernel) lo2_302

set_option maxRecDepth 30000 in
private theorem lo2_352 : 1308991871764978605*2^501+1 ≤ T 2 352 :=
  long_bound
    [(1273991914587420602,462,3),(1910987871881130606,463,5),(1433240903910847714,465,3),(2149861355866271511,466,19),
     (1612396016899703336,468,3),(1209297012674777484,470,5),(1813945519012166103,471,11),(1360459139259124150,473,3),
     (2040688708888686171,474,13),(1530516531666514374,476,11),(2295774797499771370,477,3),(1721831098124828517,479,5),
     (1291373323593621325,481,3),(1937059985390431907,482,3),(1452794989042823859,484,11),(2179192483564235734,485,3),
     (1634394362673176740,487,3),(1225795772004882448,489,3),(1838693658007323656,490,3),(1379020243505492655,492,13),
     (2068530365258238835,493,3),(1551397773943679101,495,3),(1163548330457759017,497,3),(1745322495686638464,498,5),
     (1308991871764978605,500,11)]
    (by decide +kernel) lo2_327

set_option maxRecDepth 30000 in
private theorem lo2_377 : 2017430056730400483*2^540+1 ≤ T 2 377 :=
  long_bound
    [(1963487807647467834,501,5),(1472615855735600716,503,3),(2208923783603400905,504,3),(1656692837702550590,506,3),
     (1242519628276912761,508,5),(1863779442415369059,509,5),(1397834581811526718,511,3),(2096751872717289984,512,11),
     (1572563904537967481,514,3),(1179422928403475534,516,3),(1769134392605213242,517,3),(1326850794453909876,519,5),
     (1990276191680864759,520,3),(1492707143760648300,522,7),(2239060715640972378,523,7),(1679295536730728727,525,7),
     (1259471652548045850,527,7),(1889207478822068721,528,5),(1416905609116551522,530,5),(2125358413674826342,531,3),
     (1594018810256119518,533,5),(1195514107692089527,535,3),(1793271161538134118,536,5),(1344953371153600491,538,7),
     (2017430056730400483,539,11)]
    (by decide +kernel) lo2_352

set_option maxRecDepth 30000 in
private theorem lo2_402 : 1554640682493853281*2^580+1 ≤ T 2 402 :=
  long_bound
    [(1513072542547799998,541,3),(2269608813821699954,542,3),(1702206610366274081,544,3),(1276654957774705370,546,3),
     (1914982436662058008,547,3),(1436236827496543470,549,7),(2154355241244814386,550,11),(1615766430933610265,552,3),
     (1211824823200207626,554,7),(1817737234800311427,555,5),(1363302926100233365,557,3),(2044954389150349886,558,3),
     (1533715791862762343,560,3),(2300573687794143294,561,5),(1725430265845607382,563,5),(1294072699384205532,565,7),
     (1941109049076308225,566,3),(1455831786807230568,568,5),(2183747680210845717,569,11),(1637810760158134285,571,3),
     (1228358070118600590,573,7),(1842537105177900516,574,13),(1381902828883425284,576,3),(2072854243325137729,577,3),
     (1554640682493853281,579,5)]
    (by decide +kernel) lo2_377

set_option maxRecDepth 30000 in
private theorem lo2_427 : 1198013107617705283*2^620+1 ≤ T 2 427 :=
  long_bound
    [(1165980511870389414,581,5),(1748970767805583674,582,5),(1311728075854187211,584,5),(1967592113781280810,585,3),
     (1475694085335960298,587,3),(2213541128003940089,588,3),(1660155846002954907,590,5),(1245116884502216058,592,5),
     (1867675326753323965,593,3),(1400756495064992901,595,5),(2101134742597489218,596,5),(1575851056948116392,598,3),
     (1181888292711086531,600,3),(1772832439066629522,601,7),(1329624329299972122,603,5),(1994436493949957654,604,3),
     (1495827370462468140,606,7),(2243741055693702090,607,7),(1682805791770276515,609,7),(1262104343827707087,611,5),
     (1893156515741560496,612,3),(1419867386806170026,614,3),(2129801080209255018,615,7),(1597350810156940794,617,5),
     (1198013107617705283,619,3)]
    (by decide +kernel) lo2_402

set_option maxRecDepth 30000 in
private theorem lo2_452 : 1846388586360060990*2^659+1 ≤ T 2 452 :=
  long_bound
    [(1797019661426557773,620,5),(1347764746069918236,622,7),(2021647119104877325,623,3),(1516235339328657660,625,13),
     (2274353008992986082,626,5),(1705764756744739380,628,7),(1279323567558554349,630,5),(1918985351337831456,631,5),
     (1439239013503373167,633,3),(2158858520255059155,634,7),(1619143890191293544,636,3),(1214357917643469929,638,3),
     (1821536876465204868,639,17),(1366152657348903424,641,3),(2049228986023354644,642,5),(1536921739517515853,644,3),
     (2305382609276273779,645,3),(1729036956957204840,647,13),(1296777717717903432,649,7),(1945166576576855084,650,3),
     (1458874932432641291,652,3),(2188312398648961845,653,17),(1641234298986721288,655,3),(1230925724240040844,657,3),
     (1846388586360060990,658,17)]
    (by decide +kernel) lo2_427

set_option maxRecDepth 30000 in
private theorem lo2_477 : 1422835355541279809*2^699+1 ≤ T 2 477 :=
  long_bound
    [(1384791439770045593,660,3),(2077187159655068197,661,3),(1557890369741300988,663,7),(1168417777305975618,665,5),
     (1752626665958963051,666,3),(1314469999469221973,668,3),(1971704999203832880,669,7),(1478778749402874342,671,5),
     (2218168124104311000,672,7),(1663626093078233037,674,5),(1247719569808674773,676,3),(1871579354713012078,677,3),
     (1403684516034758976,679,5),(2105526774052138350,680,7),(1579145080539103284,682,5),(1184358810404327105,684,3),
     (1776538215606489999,685,5),(1332403661704867465,687,3),(1998605492557300818,688,5),(1498954119417975290,690,3),
     (2248431179126962141,691,3),(1686323384345221573,693,3),(1264742538258915633,695,11),(1897113807388373340,696,11),
     (1422835355541279809,698,3)]
    (by decide +kernel) lo2_452

set_option maxRecDepth 30000 in
private theorem lo2_502 : 2192886658782123687*2^738+1 ≤ T 2 502 :=
  long_bound
    [(2134253033311919571,699,5),(1600689774983939662,701,3),(1200517331237954625,703,13),(1800775996856931768,704,5),
     (1350581997642698409,706,5),(2025872996464047552,707,5),(1519404747348035290,709,3),(2279107121022052380,710,13),
     (1709330340766539254,712,3),(1281997755574904409,714,5),(1922996633362356607,715,3),(1442247475021766599,717,3),
     (2163371212532649687,718,5),(1622528409399486926,720,3),(1216896307049615136,722,13),(1825344460574422632,723,5),
     (1369008345430816893,725,5),(2053512518146225190,726,3),(1540134388609668065,728,3),(1155100791457250942,730,3),
     (1732651187185876263,731,7),(1299488390389407010,733,3),(1949232585584110430,734,3),(1461924439188082524,736,7),
     (2192886658782123687,737,7)]
    (by decide +kernel) lo2_477

set_option maxRecDepth 30000 in
private theorem lo2_527 : 1689848329793317978*2^778+1 ≤ T 2 527 :=
  long_bound
    [(1644664994086592626,739,3),(1233498745564944382,741,3),(1850248118347416375,742,11),(1387686088760561891,744,3),
     (2081529133140842800,745,3),(1561146849855632032,747,3),(1170860137391723944,749,3),(1756290206087585870,750,3),
     (1317217654565689389,752,7),(1975826481848533915,753,3),(1481869861386399763,755,3),(2222804792079599615,756,3),
     (1667103594059699094,758,5),(1250327695544774015,760,3),(1875491543317160727,761,17),(1406618657487870337,763,3),
     (2109927986231805465,764,7),(1582445989673853906,766,11),(1186834492255390175,768,3),(1780251738383084962,769,3),
     (1335188803787313645,771,7),(2002783205680970430,772,7),(1502087404260727796,774,3),(2253131106391091332,775,3),
     (1689848329793317978,777,3)]
    (by decide +kernel) lo2_502

set_option maxRecDepth 30000 in
private theorem lo2_552 : 1302204729218056065*2^818+1 ≤ T 2 552 :=
  long_bound
    [(1267386247344988452,779,5),(1901079371017481930,780,3),(1425809528263111401,782,7),(2138714292394666470,783,7),
     (1604035719295999752,785,13),(1203026789471999746,787,3),(1804540184207999000,788,3),(1353405138155999025,790,11),
     (2030107707233998077,791,5),(1522580780425497985,793,3),(2283871170638246945,794,3),(1712903377978685013,796,5),
     (1284677533484013402,798,5),(1927016300226020011,799,3),(1445262225169514889,801,5),(2167893337754271990,802,11),
     (1625920003315703783,804,3),(1219440002486777262,806,5),(1829160003730164705,807,11),(1371870002797623462,809,11),
     (2057805004196434491,810,11),(1543353753147325866,812,5),(1157515314860494325,814,3),(1736272972290741472,815,3),
     (1302204729218056065,817,7)]
    (by decide +kernel) lo2_527

set_option maxRecDepth 30000 in
private theorem lo2_577 : 2006969651537035011*2^857+1 ≤ T 2 577 :=
  long_bound
    [(1953307093827084020,818,3),(1464980320370312738,820,3),(2197470480555468750,821,7),(1648102860416601375,823,7),
     (1236077145312450712,825,3),(1854115717968676046,826,3),(1390586788476506811,828,5),(2085880182714760170,829,7),
     (1564410137036070093,831,17),(1173307602777051129,833,5),(1759961404165576530,834,7),(1319971053124181903,836,3),
     (1979956579686272595,837,7),(1484967434764704133,839,3),(2227451152147055955,840,7),(1670588364110291637,842,5),
     (1252941273082717110,844,7),(1879411909624075564,845,3),(1409558932218056350,847,3),(2114338398327083280,848,7),
     (1585753798745312427,850,5),(1189315349058984138,852,5),(1783973023588475805,853,7),(1337979767691356775,855,7),
     (2006969651537035011,856,5)]
    (by decide +kernel) lo2_552

set_option maxRecDepth 30000 in
private theorem lo2_602 : 1546579847167874430*2^897+1 ≤ T 2 602 :=
  long_bound
    [(1505227238652776234,858,3),(2257840857979164202,859,3),(1693380643484371437,861,7),(1270035482613278157,863,5),
     (1905053223919916636,864,3),(1428789917939937399,866,5),(2143184876909906076,867,5),(1607388657682429494,869,5),
     (1205541493261822011,871,5),(1808312239892732970,872,7),(1356234179919549407,874,3),(2034351269879323501,875,3),
     (1525763452409492190,877,11),(2288645178614238146,878,3),(1716483883960678295,880,3),(1287362912970508484,882,3),
     (1931044369455762592,883,3),(1448283277091820937,885,3),(2172424915637731400,886,3),(1629318686728298154,888,7),
     (1221989015046223355,890,3),(1832983522569334443,891,13),(1374737641927000498,893,3),(2062106462890500537,894,5),
     (1546579847167874430,896,7)]
    (by decide +kernel) lo2_577

set_option maxRecDepth 30000 in
private theorem lo2_627 : 1191801391632389111*2^937+1 ≤ T 2 627 :=
  long_bound
    [(1159934885375905562,898,3),(1739902328063857986,899,5),(1304926746047893045,901,3),(1957390119071839461,902,7),
     (1468042589303879550,904,7),(2202063883955819199,905,5),(1651547912966864343,907,7),(1238660934725148144,909,5),
     (1857991402087722089,910,3),(1393493551565791430,912,3),(2090240327348686953,913,5),(1567680245511514782,915,5),
     (1175760184133636028,917,5),(1763640276200453624,918,3),(1322730207150339801,920,5),(1984095310725508059,921,5),
     (1488071483044131013,923,3),(2232107224566196364,924,3),(1674080418424646859,926,5),(1255560313818484860,928,7),
     (1883340470727727165,929,3),(1412505353045795283,931,13),(2118758029568692806,932,5),(1589068522176519510,934,11),
     (1191801391632389111,936,3)]
    (by decide +kernel) lo2_602

set_option maxRecDepth 30000 in
private theorem lo2_652 : 1836815033763623928*2^976+1 ≤ T 2 652 :=
  long_bound
    [(1787702087448583648,937,3),(1340776565586437148,939,7),(2011164848379655493,940,3),(1508373636284741066,942,3),
     (2262560454427111021,943,3),(1696920340820333259,945,5),(1272690255615249891,947,5),(1909035383422874714,948,3),
     (1431776537567156030,950,3),(2147664806350733913,951,13),(1610748604763050230,953,7),(1208061453572287653,955,7),
     (1812092180358431211,956,5),(1359069135268822691,958,3),(2038603702903233900,959,11),(1528952777177425284,961,5),
     (2293429165766137872,962,5),(1720071874324603205,964,3),(1290053905743452399,966,3),(1935080858615178508,967,3),
     (1451310643961382888,969,5),(2176965965942074289,970,3),(1632724474456555578,972,5),(1224543355842416075,974,3),
     (1836815033763623928,975,11)]
    (by decide +kernel) lo2_627

set_option maxRecDepth 30000 in
private theorem lo2_677 : 1415457932818359930*2^1016+1 ≤ T 2 677 :=
  long_bound
    [(1377611275322717197,977,3),(2066416912984074917,978,3),(1549812684738055965,980,13),(1162359513553539996,982,11),
     (1743539270330309623,983,3),(1307654452747731970,985,3),(1961481679121597661,986,11),(1471111259341197911,988,3),
     (2206666889011796520,989,11),(1655000166758847325,991,3),(1241250125069135302,993,3),(1861875187603702889,994,3),
     (1396406390702777136,996,5),(2094609586054165435,997,3),(1570957189540623595,999,3),(1178217892155466867,1001,3),
     (1767326838233199864,1002,5),(1325495128674899465,1004,3),(1988242693012348989,1005,5),(1491182019759261333,1007,11),
     (2236773029638891428,1008,5),(1677579772229168139,1010,5),(1258184829171875891,1012,3),(1887277243757813692,1013,3),
     (1415457932818359930,1015,7)]
    (by decide +kernel) lo2_652

set_option maxRecDepth 30000 in
private theorem lo2_702 : 2181516508467618527*2^1055+1 ≤ T 2 702 :=
  long_bound
    [(2123186899227538569,1016,7),(1592390174420653850,1018,3),(1194292630815490280,1020,3),(1791438946223235015,1021,11),
     (1343579209667425855,1023,3),(2015368814501138120,1024,3),(1511526610875853392,1026,5),(2267289916313780047,1027,3),
     (1700467437235334628,1029,5),(1275350577926500428,1031,19),(1913025866889749364,1032,11),(1434769400167311839,1034,3),
     (2152154100250966986,1035,5),(1614115575188224843,1037,3),(1210586681391168600,1039,7),(1815880022086751775,1040,17),
     (1361910016565063205,1042,11),(2042865024847594803,1043,7),(1532148768635695519,1045,3),(2298223152953542364,1046,3),
     (1723667364715156643,1048,3),(1292750523536367050,1050,3),(1939125785304550107,1051,5),(1454344338978412509,1053,5),
     (2181516508467618527,1054,3)]
    (by decide +kernel) lo2_677

set_option maxRecDepth 30000 in
private theorem lo2_727 : 1681086440782081685*2^1095+1 ≤ T 2 727 :=
  long_bound
    [(1636137381350713835,1056,3),(1227103036013035269,1058,5),(1840654554019552881,1059,5),(1380490915514664235,1061,3),
     (2070736373271995156,1062,3),(1553052279953995941,1064,5),(1164789209965496885,1066,3),(1747183814948244573,1067,7),
     (1310387861211183253,1069,3),(1965581791816773912,1070,5),(1474186343862580274,1072,3),(2211279515793870408,1073,5),
     (1658459636845402545,1075,17),(1243844727634051894,1077,3),(1865767091451077612,1078,3),(1399325318588308176,1080,5),
     (2098987977882461889,1081,5),(1574240983411846386,1083,5),(1180680737558884618,1085,3),(1771021106338326150,1086,17),
     (1328265829753744551,1088,5),(1992398744630616267,1089,7),(1494299058472961797,1091,3),(2241448587709442504,1092,3),
     (1681086440782081685,1094,3)]
    (by decide +kernel) lo2_702

set_option maxRecDepth 30000 in
private theorem lo2_752 : 1295452778107321229*2^1135+1 ≤ T 2 752 :=
  long_bound
    [(1260814830586561245,1096,11),(1891222245879840987,1097,11),(1418416684409879746,1099,3),(2127625026614819109,1100,13),
     (1595718769961112206,1102,3),(1196789077470834146,1104,3),(1795183616206250568,1105,5),(1346387712154687488,1107,7),
     (2019581568232030848,1108,5),(1514686176174022994,1110,3),(2272029264261034390,1111,3),(1704021948195775569,1113,5),
     (1278016461146831607,1115,5),(1917024691720247184,1116,13),(1437768518790185010,1118,7),(2156652778185276771,1119,5),
     (1617489583638956788,1121,3),(1213117187729216703,1123,7),(1819675781593824984,1124,7),(1364756836195368560,1126,3),
     (2047135254293052333,1127,7),(1535351440719788797,1129,3),(2303027161079682717,1130,5),(1727270370809761808,1132,3),
     (1295452778107321229,1134,3)]
    (by decide +kernel) lo2_727

set_option maxRecDepth 30000 in
private theorem lo2_777 : 1996563483701932287*2^1174+1 ≤ T 2 777 :=
  long_bound
    [(1943179167160981516,1135,3),(1457384375370736014,1137,5),(2186076563056103979,1138,5),(1639557422292077721,1140,5),
     (1229668066719056847,1142,5),(1844502100078584970,1143,3),(1383376575058938700,1145,3),(2075064862588407015,1146,11),
     (1556298646941304653,1148,5),(1167223985205978017,1150,3),(1750835977808966590,1151,3),(1313126983356724672,1153,3),
     (1969690475035086839,1154,3),(1477267856276313950,1156,3),(2215901784414470908,1157,3),(1661926338310853068,1159,3),
     (1246444753733139633,1161,5),(1869667130599709237,1162,3),(1402250347949781708,1164,5),(2103375521924672482,1165,3),
     (1577531641443504030,1167,11),(1183148731082627997,1169,7),(1774723096623941771,1170,3),(1331042322467955386,1172,3),
     (1996563483701932287,1173,7)]
    (by decide +kernel) lo2_752

set_option maxRecDepth 30000 in
private theorem lo2_802 : 1538560807394305408*2^1214+1 ≤ T 2 802 :=
  long_bound
    [(1497422612776448883,1175,11),(2246133919164673143,1176,5),(1684600439373503789,1178,3),(1263450329530127448,1180,5),
     (1895175494295191047,1181,3),(1421381620721392932,1183,5),(2132072431082089088,1184,3),(1599054323311566620,1186,3),
     (1199290742483674475,1188,3),(1798936113725511498,1189,5),(1349202085294132045,1191,3),(2023803127941198029,1192,3),
     (1517852345955897620,1194,3),(2276778518933846410,1195,3),(1707583889200384615,1197,3),(1280687916900287898,1199,7),
     (1921031875350431834,1200,3),(1440773906512823429,1202,3),(2161160859769234488,1203,13),(1620870644826925578,1205,5),
     (1215652983620193223,1207,3),(1823479475430289791,1208,5),(1367609606572715960,1210,3),(2051414409859073926,1211,3),
     (1538560807394305408,1213,3)]
    (by decide +kernel) lo2_777

set_option maxRecDepth 30000 in
private theorem lo2_827 : 1185621883487882632*2^1254+1 ≤ T 2 827 :=
  long_bound
    [(1153920605545727895,1215,7),(1730880908318591520,1216,7),(1298160681238943324,1218,3),(1947241021858414723,1219,3),
     (1460430766393809939,1221,5),(2190646149590713154,1222,3),(1642984612193034816,1224,5),(1232238459144776076,1226,11),
     (1848357688717163217,1227,5),(1386268266537871218,1229,5),(2079402399806806454,1230,3),(1559551799855104793,1232,3),
     (1169663849891327972,1234,3),(1754495774836991481,1235,5),(1315871831127743502,1237,7),(1973807746691615145,1238,11),
     (1480355810018710695,1240,13),(2220533715028065868,1241,3),(1665400286271048145,1243,3),(1249050214703286010,1245,3),
     (1873575322054928346,1246,7),(1405181491541195351,1248,3),(2107772237311791834,1249,5),(1580829177983843755,1251,3),
     (1185621883487882632,1253,3)]
    (by decide +kernel) lo2_802

set_option maxRecDepth 30000 in
private theorem lo2_852 : 1827291120181380501*2^1293+1 ≤ T 2 852 :=
  long_bound
    [(1778432825231823891,1254,17),(1333824618923867448,1256,5),(2000736928385800974,1257,5),(1500552696289350390,1259,11),
     (2250829044434024945,1260,3),(1688121783325518326,1262,3),(1266091337494138514,1264,3),(1899137006241206257,1265,3),
     (1424352754680904377,1267,5),(2136529132021356270,1268,7),(1602396849016016054,1270,3),(1201797636762011846,1272,3),
     (1802696455143016282,1273,3),(1352022341357261460,1275,23),(2028033512035892088,1276,5),(1521025134026918231,1278,3),
     (2281537701040377340,1279,3),(1711153275780282922,1281,3),(1283364956835211980,1283,7),(1925047435252817171,1284,3),
     (1443785576439610644,1286,5),(2165678364659415472,1287,3),(1624258773494561274,1289,5),(1218194080120920682,1291,3),
     (1827291120181380501,1292,5)]
    (by decide +kernel) lo2_827

set_option maxRecDepth 30000 in
private theorem lo2_877 : 1408118762143215033*2^1333+1 ≤ T 2 877 :=
  long_bound
    [(1370468340136035129,1294,5),(2055702510204051663,1295,13),(1541776882653038497,1297,3),(1156332661989778770,1299,17),
     (1734498992984667974,1300,3),(1300874244738499979,1302,3),(1951311367107749620,1303,3),(1463483525330811717,1305,19),
     (2195225287996217234,1306,3),(1646418965997161283,1308,5),(1234814224497870861,1310,7),(1852221336746805753,1311,7),
     (1389166002560103670,1313,3),(2083749003840154809,1314,5),(1562811752880115980,1316,7),(1172108814660086801,1318,3),
     (1758163221990130125,1319,7),(1318622416492597465,1321,3),(1977933624738895017,1322,5),(1483450218554170965,1324,11),
     (2225175327831255868,1325,3),(1668881495873440930,1327,3),(1251661121905080307,1329,3),(1877491682857620237,1330,5),
     (1408118762143215033,1332,5)]
    (by decide +kernel) lo2_852

set_option maxRecDepth 30000 in
private theorem lo2_902 : 2170205312553509952*2^1372+1 ≤ T 2 902 :=
  long_bound
    [(2112178143214822017,1333,13),(1584133607411116060,1335,3),(1188100205558336820,1337,11),(1782150308337504615,1338,7),
     (1336612731253127816,1340,3),(2004919096879691305,1341,3),(1503689322659768368,1343,3),(2255533983989652251,1344,3),
     (1691650487992239131,1346,3),(1268737865994179048,1348,3),(1903106798991268344,1349,5),(1427330099243450653,1351,3),
     (2140995148865175186,1352,5),(1605746361648880121,1354,3),(1204309771236659933,1356,3),(1806464656854989445,1357,11),
     (1354848492641241900,1359,7),(2032272738961862004,1360,11),(1524204554221396440,1362,7),(2286306831332094075,1363,7),
     (1714730123499070308,1365,5),(1286047592624302677,1367,5),(1929071388936453990,1368,13),(1446803541702340421,1370,3),
     (2170205312553509952,1371,5)]
    (by decide +kernel) lo2_877

set_option maxRecDepth 30000 in
private theorem lo2_927 : 1672369982297145996*2^1412+1 ≤ T 2 927 :=
  long_bound
    [(1627653984415132003,1373,3),(1220740488311348160,1375,11),(1831110732467021433,1376,5),(1373333049350265986,1378,3),
     (2059999574025397932,1379,5),(1544999680519047724,1381,3),(1158749760389284971,1383,5),(1738124640583926111,1384,5),
     (1303593480437944152,1386,5),(1955390220656915892,1387,5),(1466542665492686698,1389,3),(2199813998239028714,1390,3),
     (1649860498679271288,1392,5),(1237395374009453012,1394,3),(1856093061014179000,1395,3),(1392069795760633287,1397,7),
     (2088104693640948966,1398,23),(1566078520230711413,1400,3),(1174558890173031791,1402,3),(1761838335259547601,1403,5),
     (1321378751444659615,1405,3),(1982068127166988724,1406,3),(1486551095375241518,1408,3),(2229826643062861407,1409,7),
     (1672369982297145996,1411,5)]
    (by decide +kernel) lo2_902

set_option maxRecDepth 30000 in
private theorem lo2_952 : 1288735835964645903*2^1452+1 ≤ T 2 952 :=
  long_bound
    [(1254277486722859207,1413,3),(1881416230084288650,1414,7),(1411062172563216480,1416,7),(2116593258844824495,1417,7),
     (1587444944133618336,1419,5),(1190583708100213344,1421,5),(1785875562150318629,1422,3),(1339406671612738860,1424,7),
     (2009110007419108249,1425,3),(1506832505564331027,1427,5),(2260248758346496538,1428,3),(1695186568759872002,1430,3),
     (1271389926569903751,1432,5),(1907084889854855377,1433,3),(1430313667391140150,1435,3),(2145470501086710219,1436,7),
     (1609102875815031380,1438,3),(1206827156861272328,1440,3),(1810240735291908045,1441,11),(1357680551468930488,1443,3),
     (2036520827203395108,1444,5),(1527390620402545134,1446,5),(2291085930603817462,1447,3),(1718314447952863054,1449,3),
     (1288735835964645903,1451,7)]
    (by decide +kernel) lo2_927

set_option maxRecDepth 30000 in
private theorem lo2_977 : 1986211272003561684*2^1491+1 ≤ T 2 977 :=
  long_bound
    [(1933103753946967599,1452,11),(1449827815460224917,1454,5),(2174741723190336690,1455,11),(1631056292392751635,1457,3),
     (1223292219294563347,1459,3),(1834938328941844763,1460,3),(1376203746706382957,1462,3),(2064305620059573762,1463,5),
     (1548229215044679709,1465,3),(1161171911283509601,1467,5),(1741757866925263791,1468,5),(1306318400193946476,1470,7),
     (1959477600290919610,1471,3),(1469608200218189338,1473,3),(2204412300327283101,1474,17),(1653309225245461926,1476,5),
     (1239981918934096271,1478,3),(1859972878401144138,1479,7),(1394979658800857757,1481,7),(2092469488201286391,1482,7),
     (1569352116150963795,1484,11),(1177014087113222535,1486,11),(1765521130669833723,1487,7),(1324140848002374472,1489,3),
     (1986211272003561684,1490,5)]
    (by decide +kernel) lo2_952

set_option maxRecDepth 30000 in
private theorem lo2_1002 : 1530583346462566395*2^1531+1 ≤ T 2 1002 :=
  long_bound
    [(1489658454002670975,1492,17),(2234487681004005777,1493,11),(1675865760753003327,1495,5),(1256899320564751422,1497,7),
     (1885348980847127019,1498,5),(1414011735635343543,1500,5),(2121017603453014627,1501,3),(1590763202589760176,1503,5),
     (1193072401942319908,1505,3),(1789608602913477401,1506,3),(1342206452185108025,1508,3),(2013309678277661902,1509,3),
     (1509982258708245631,1511,3),(2264973388062368024,1512,3),(1698730041046775241,1514,11),(1274047530785081300,1516,3),
     (1911071296177621075,1517,3),(1433303472133215532,1519,3),(2149955208199822746,1520,5),(1612466406149866820,1522,3),
     (1209349804612399553,1524,3),(1814024706918598615,1525,3),(1360518530188948633,1527,3),(2040777795283422504,1528,7),
     (1530583346462566395,1530,7)]
    (by decide +kernel) lo2_977

set_option maxRecDepth 30000 in
private theorem lo2_1027 : 1179474416186050910*2^1571+1 ≤ T 2 1027 :=
  long_bound
    [(2295875019693849238,1531,3),(1721906264770386330,1533,7),(1291429698577789527,1535,5),(1937144547866683773,1536,5),
     (1452858410900012099,1538,3),(2179287616350017782,1539,3),(1634465712262513065,1541,7),(1225849284196884586,1543,3),
     (1838773926295326575,1544,3),(1379080444721494922,1546,3),(2068620667082242075,1547,3),(1551465500311681548,1549,5),
     (1163599125233761078,1551,3),(1745398687850640818,1552,3),(1309049015887980600,1554,7),(1963573523831970180,1555,7),
     (1472680142873977557,1557,7),(2209020214310965835,1558,3),(1656765160733224226,1560,3),(1242573870549916572,1562,5),
     (1863860805824874673,1563,3),(1397895604368655347,1565,7),(2096843406552981954,1566,5),(1572632554914735500,1568,3),
     (1179474416186050910,1570,3)]
    (by decide +kernel) lo2_1002

set_option maxRecDepth 30000 in
private theorem lo2_1052 : 1817816588234313417*2^1610+1 ≤ T 2 1052 :=
  long_bound
    [(1769211624279075961,1571,3),(1326908718209305359,1573,5),(1990363077313957580,1574,3),(1492772307985467840,1576,11),
     (2239158461978201743,1577,3),(1679368846483650847,1579,3),(1259526634862737500,1581,29),(1889289952294104654,1582,5),
     (1416967464220577583,1584,5),(2125451196330865489,1585,3),(1594088397248149041,1587,5),(1195566297936109860,1589,7),
     (1793349446904164420,1590,3),(1345012085178122985,1592,11),(2017518127767183298,1593,3),(1513138595825387142,1595,5),
     (2269707893738079720,1596,7),(1702280920303559262,1598,5),(1276710690227668539,1600,7),(1915066035341502309,1601,5),
     (1436299526506126297,1603,3),(2154449289759187860,1604,7),(1615836967319390264,1606,3),(1211877725489542386,1608,5),
     (1817816588234313417,1609,13)]
    (by decide +kernel) lo2_1027

set_option maxRecDepth 30000 in
private theorem lo2_1077 : 1400817645178409104*2^1650+1 ≤ T 2 1077 :=
  long_bound
    [(1363362441175734853,1611,3),(2045043661763600915,1612,3),(1533782746322699835,1614,11),(2300674119484049508,1615,7),
     (1725505589613036609,1617,5),(1294129192209777435,1619,11),(1941193788314665976,1620,3),(1455895341235998780,1622,7),
     (2183843011853997897,1623,5),(1637882258890497915,1625,13),(1228411694167873308,1627,13),(1842617541251809725,1628,7),
     (1381963155938856156,1630,7),(2072944733908284147,1631,5),(1554708550431212253,1633,5),(1166031412823407596,1635,5),
     (1749047119235111103,1636,5),(1311785339426332904,1638,3),(1967678009139499257,1639,5),(1475758506854623119,1641,5),
     (2213637760281933365,1642,3),(1660228320211448303,1644,3),(1245171240158586066,1646,7),(1867756860237879006,1647,5),
     (1400817645178409104,1649,3)]
    (by decide +kernel) lo2_1052

set_option maxRecDepth 30000 in
private theorem lo2_1102 : 2158952765360343554*2^1689+1 ≤ T 2 1102 :=
  long_bound
    [(2101226467767613449,1650,5),(1575919850825709105,1652,11),(1181939888119281540,1654,7),(1772909832178922131,1655,3),
     (1329682374134191494,1657,5),(1994523561201286761,1658,7),(1495892670900964503,1660,5),(2243839006351445938,1661,3),
     (1682879254763583433,1663,3),(1262159441072686839,1665,5),(1893239161609030061,1666,3),(1419929371206771849,1668,23),
     (2129894056810157443,1669,3),(1597420542607618045,1671,3),(1198065406955712592,1673,3),(1797098110433568615,1674,7),
     (1347823582825175814,1676,11),(2021735374237763689,1677,3),(1516301530678322757,1679,5),(2274452296017483743,1680,3),
     (1705839222013112460,1682,17),(1279379416509833639,1684,3),(1919069124764750257,1685,3),(1439301843573562401,1687,5),
     (2158952765360343554,1688,3)]
    (by decide +kernel) lo2_1077

set_option maxRecDepth 30000 in
private theorem lo2_1127 : 1663698718780565420*2^1729+1 ≤ T 2 1127 :=
  long_bound
    [(1619214574020257525,1690,3),(1214410930515191330,1692,3),(1821616395772786950,1693,7),(1366212296829590182,1695,3),
     (2049318445244385240,1696,13),(1536988833933288806,1698,3),(2305483250899932700,1699,3),(1729112438174947527,1701,7),
     (1296834328631210436,1703,5),(1945251492946815585,1704,11),(1458938619710108801,1706,3),(2188407929565162087,1707,5),
     (1641305947173871140,1709,13),(1230979460380403043,1711,19),(1846469190570604290,1712,7),(1384851892927952537,1714,3),
     (2077277839391928567,1715,5),(1557958379543946300,1717,7),(1168468784657958978,1719,11),(1752703176986938079,1720,3),
     (1314527382740202834,1722,5),(1971791074110303798,1723,17),(1478843305582726992,1725,7),(2218264958374090236,1726,11),
     (1663698718780565420,1728,3)]
    (by decide +kernel) lo2_1102

set_option maxRecDepth 30000 in
private theorem lo2_1152 : 1282053721268014214*2^1769+1 ≤ T 2 1152 :=
  long_bound
    [(1247774039085423971,1730,3),(1871661058628135082,1731,5),(1403745793971099519,1733,5),(2105618690956648989,1734,5),
     (1579214018217485669,1736,3),(1184410513663114100,1738,3),(1776615770494669657,1739,3),(1332461827871000383,1741,3),
     (1998692741806500369,1742,5),(1499019556354874834,1744,3),(2248529334532312168,1745,3),(1686397000899234108,1747,13),
     (1264797750674425308,1749,5),(1897196626011637632,1750,5),(1422897469508728061,1752,3),(2134346204263091760,1753,7),
     (1600759653197318572,1755,3),(1200569739897988894,1757,3),(1800854609846981927,1758,3),(1350640957385236191,1760,5),
     (2025961436077853457,1761,7),(1519471077058390060,1763,3),(2279206615587583065,1764,7),(1709404961690686059,1766,5),
     (1282053721268014214,1768,3)]
    (by decide +kernel) lo2_1127

set_option maxRecDepth 30000 in
private theorem lo2_1177 : 1975912736678565735*2^1808+1 ≤ T 2 1177 :=
  long_bound
    [(1923080581902021118,1769,3),(1442310436426515061,1771,3),(2163465654639772386,1772,5),(1622599240979829282,1774,5),
     (1216949430734869403,1776,3),(1825424146102303840,1777,3),(1369068109576727650,1779,3),(2053602164365091234,1780,3),
     (1540201623273817986,1782,7),(1155151217455363034,1784,3),(1732726826183043240,1785,13),(1299545119637281938,1787,11),
     (1949317679455922546,1788,3),(1461988259591940776,1790,3),(2192982389387910451,1791,3),(1644736792040932837,1793,3),
     (1233552594030699558,1795,13),(1850328891046049018,1796,3),(1387746668284536611,1798,3),(2081620002426804325,1799,3),
     (1561215001820103133,1801,3),(1170911251365076996,1803,3),(1756366877047614269,1804,3),(1317275157785710649,1806,3),
     (1975912736678565735,1807,7)]
    (by decide +kernel) lo2_1152

set_option maxRecDepth 30000 in
theorem lo2_1202 : 1522647248785761337*2^1848+1 ≤ T 2 1202 :=
  long_bound
    [(1481934552508923448,1809,3),(2222901828763384751,1810,3),(1667176371572538366,1812,5),(1250382278679403515,1814,7),
     (1875573418019105251,1815,3),(1406680063514328853,1817,3),(2110020095271492689,1818,3),(1582515071453618985,1820,7),
     (1186886303590213650,1822,7),(1780329455385320310,1823,7),(1335247091538989937,1825,13),(2002870637308484511,1826,11),
     (1502152977981363029,1828,3),(2253229466972043747,1829,7),(1689922100229031411,1831,3),(1267441575171773427,1833,7),
     (1901162362757659817,1834,3),(1425871772068244538,1836,5),(2138807658102365469,1837,5),(1604105743576771771,1839,3),
     (1203079307682578695,1841,3),(1804618961523867797,1842,3),(1353464221142900423,1844,3),(2030196331714350028,1845,3),
     (1522647248785761337,1847,3)]
    (by decide +kernel) lo2_1177

end A229609_R2_H1

theorem OMA.solution : OMA.R_oeis_a229609_R2_H1_R1_H3_R1.H1 :=
  A229609_R2_H1.lo2_1202
