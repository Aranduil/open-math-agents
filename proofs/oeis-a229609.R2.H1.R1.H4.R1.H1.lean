import OMAReductions.R_oeis_a229609_R2_H1_R1_H4_R1

namespace A229609_R3_H1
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
private def p139 := small 139
private def p149 := small 149
private def p151 := small 151
private def p157 := small 157
private def p163 := small 163
private def p167 := small 167
private def p173 := small 173
private def p179 := small 179
private def p181 := small 181
private def p191 := small 191
private def p193 := small 193
private def p197 := small 197
private def p211 := small 211
private def p227 := small 227
private def p229 := small 229
private def p233 := small 233
private def p239 := small 239
private def p241 := small 241
private def p251 := small 251
private def p257 := small 257
private def p269 := small 269
private def p271 := small 271
private def p277 := small 277
private def p293 := small 293
private def p307 := small 307
private def p311 := small 311
private def p317 := small 317
private def p337 := small 337
private def p347 := small 347
private def p349 := small 349
private def p359 := small 359
private def p367 := small 367
private def p373 := small 373
private def p383 := small 383
private def p389 := small 389
private def p401 := small 401
private def p409 := small 409
private def p419 := small 419
private def p421 := small 421
private def p433 := small 433
private def p449 := small 449
private def p463 := small 463
private def p487 := small 487
private def p523 := small 523
private def p541 := small 541
private def p557 := small 557
private def p571 := small 571
private def p593 := small 593
private def p619 := small 619
private def p641 := small 641
private def p643 := small 643
private def p661 := small 661
private def p673 := small 673
private def p683 := small 683
private def p719 := small 719
private def p743 := small 743
private def p751 := small 751
private def p769 := small 769
private def p797 := small 797
private def p809 := small 809
private def p821 := small 821
private def p839 := small 839
private def p857 := small 857
private def p863 := small 863
private def p877 := small 877
private def p907 := small 907
private def p937 := small 937
private def p991 := small 991
private def p1009 := certified 1009 11 [(p2, 4), (p3, 2), (p7, 1)]
private def p1039 := certified 1039 3 [(p2, 1), (p3, 1), (p173, 1)]
private def p1093 := certified 1093 5 [(p2, 2), (p3, 1), (p7, 1), (p13, 1)]
private def p1103 := certified 1103 5 [(p2, 1), (p19, 1), (p29, 1)]
private def p1109 := certified 1109 2 [(p2, 2), (p277, 1)]
private def p1129 := certified 1129 11 [(p2, 3), (p3, 1), (p47, 1)]
private def p1181 := certified 1181 7 [(p2, 2), (p5, 1), (p59, 1)]
private def p1187 := certified 1187 2 [(p2, 1), (p593, 1)]
private def p1201 := certified 1201 11 [(p2, 4), (p3, 1), (p5, 2)]
private def p1213 := certified 1213 2 [(p2, 2), (p3, 1), (p101, 1)]
private def p1223 := certified 1223 5 [(p2, 1), (p13, 1), (p47, 1)]
private def p1229 := certified 1229 2 [(p2, 2), (p307, 1)]
private def p1259 := certified 1259 2 [(p2, 1), (p17, 1), (p37, 1)]
private def p1279 := certified 1279 3 [(p2, 1), (p3, 2), (p71, 1)]
private def p1367 := certified 1367 5 [(p2, 1), (p683, 1)]
private def p1439 := certified 1439 7 [(p2, 1), (p719, 1)]
private def p1481 := certified 1481 3 [(p2, 3), (p5, 1), (p37, 1)]
private def p1543 := certified 1543 5 [(p2, 1), (p3, 1), (p257, 1)]
private def p1583 := certified 1583 5 [(p2, 1), (p7, 1), (p113, 1)]
private def p1597 := certified 1597 11 [(p2, 2), (p3, 1), (p7, 1), (p19, 1)]
private def p1609 := certified 1609 7 [(p2, 3), (p3, 1), (p67, 1)]
private def p1619 := certified 1619 2 [(p2, 1), (p809, 1)]
private def p1759 := certified 1759 6 [(p2, 1), (p3, 1), (p293, 1)]
private def p1873 := certified 1873 10 [(p2, 4), (p3, 2), (p13, 1)]
private def p1877 := certified 1877 2 [(p2, 2), (p7, 1), (p67, 1)]
private def p1901 := certified 1901 2 [(p2, 2), (p5, 2), (p19, 1)]
private def p1933 := certified 1933 5 [(p2, 2), (p3, 1), (p7, 1), (p23, 1)]
private def p1993 := certified 1993 5 [(p2, 3), (p3, 1), (p83, 1)]
private def p2069 := certified 2069 2 [(p2, 2), (p11, 1), (p47, 1)]
private def p2113 := certified 2113 5 [(p2, 6), (p3, 1), (p11, 1)]
private def p2239 := certified 2239 3 [(p2, 1), (p3, 1), (p373, 1)]
private def p2267 := certified 2267 2 [(p2, 1), (p11, 1), (p103, 1)]
private def p2351 := certified 2351 13 [(p2, 1), (p5, 2), (p47, 1)]
private def p2399 := certified 2399 11 [(p2, 1), (p11, 1), (p109, 1)]
private def p2683 := certified 2683 2 [(p2, 1), (p3, 2), (p149, 1)]
private def p2689 := certified 2689 19 [(p2, 7), (p3, 1), (p7, 1)]
private def p2707 := certified 2707 2 [(p2, 1), (p3, 1), (p11, 1), (p41, 1)]
private def p2729 := certified 2729 3 [(p2, 3), (p11, 1), (p31, 1)]
private def p2789 := certified 2789 2 [(p2, 2), (p17, 1), (p41, 1)]
private def p2857 := certified 2857 11 [(p2, 3), (p3, 1), (p7, 1), (p17, 1)]
private def p3041 := certified 3041 3 [(p2, 5), (p5, 1), (p19, 1)]
private def p3121 := certified 3121 7 [(p2, 4), (p3, 1), (p5, 1), (p13, 1)]
private def p3209 := certified 3209 3 [(p2, 3), (p401, 1)]
private def p3391 := certified 3391 3 [(p2, 1), (p3, 1), (p5, 1), (p113, 1)]
private def p3617 := certified 3617 3 [(p2, 5), (p113, 1)]
private def p3637 := certified 3637 2 [(p2, 2), (p3, 2), (p101, 1)]
private def p3659 := certified 3659 2 [(p2, 1), (p31, 1), (p59, 1)]
private def p3671 := certified 3671 13 [(p2, 1), (p5, 1), (p367, 1)]
private def p3769 := certified 3769 7 [(p2, 3), (p3, 1), (p157, 1)]
private def p3847 := certified 3847 5 [(p2, 1), (p3, 1), (p641, 1)]
private def p3943 := certified 3943 3 [(p2, 1), (p3, 3), (p73, 1)]
private def p4013 := certified 4013 2 [(p2, 2), (p17, 1), (p59, 1)]
private def p4139 := certified 4139 2 [(p2, 1), (p2069, 1)]
private def p4289 := certified 4289 3 [(p2, 6), (p67, 1)]
private def p4457 := certified 4457 3 [(p2, 3), (p557, 1)]
private def p4481 := certified 4481 3 [(p2, 7), (p5, 1), (p7, 1)]
private def p4517 := certified 4517 2 [(p2, 2), (p1129, 1)]
private def p4877 := certified 4877 2 [(p2, 2), (p23, 1), (p53, 1)]
private def p5021 := certified 5021 3 [(p2, 2), (p5, 1), (p251, 1)]
private def p5231 := certified 5231 7 [(p2, 1), (p5, 1), (p523, 1)]
private def p5333 := certified 5333 2 [(p2, 2), (p31, 1), (p43, 1)]
private def p5531 := certified 5531 10 [(p2, 1), (p5, 1), (p7, 1), (p79, 1)]
private def p5851 := certified 5851 2 [(p2, 1), (p3, 2), (p5, 2), (p13, 1)]
private def p6121 := certified 6121 7 [(p2, 3), (p3, 2), (p5, 1), (p17, 1)]
private def p6173 := certified 6173 2 [(p2, 2), (p1543, 1)]
private def p6277 := certified 6277 2 [(p2, 2), (p3, 1), (p523, 1)]
private def p6679 := certified 6679 7 [(p2, 1), (p3, 2), (p7, 1), (p53, 1)]
private def p6689 := certified 6689 3 [(p2, 5), (p11, 1), (p19, 1)]
private def p6763 := certified 6763 2 [(p2, 1), (p3, 1), (p7, 2), (p23, 1)]
private def p6857 := certified 6857 3 [(p2, 3), (p857, 1)]
private def p7243 := certified 7243 2 [(p2, 1), (p3, 1), (p17, 1), (p71, 1)]
private def p7649 := certified 7649 3 [(p2, 5), (p239, 1)]
private def p7717 := certified 7717 2 [(p2, 2), (p3, 1), (p643, 1)]
private def p7753 := certified 7753 10 [(p2, 3), (p3, 1), (p17, 1), (p19, 1)]
private def p8963 := certified 8963 2 [(p2, 1), (p4481, 1)]
private def p9349 := certified 9349 2 [(p2, 2), (p3, 1), (p19, 1), (p41, 1)]
private def p9497 := certified 9497 3 [(p2, 3), (p1187, 1)]
private def p9539 := certified 9539 2 [(p2, 1), (p19, 1), (p251, 1)]
private def p9677 := certified 9677 2 [(p2, 2), (p41, 1), (p59, 1)]
private def p9941 := certified 9941 2 [(p2, 2), (p5, 1), (p7, 1), (p71, 1)]
private def p10111 := certified 10111 12 [(p2, 1), (p3, 1), (p5, 1), (p337, 1)]
private def p10391 := certified 10391 19 [(p2, 1), (p5, 1), (p1039, 1)]
private def p10463 := certified 10463 5 [(p2, 1), (p5231, 1)]
private def p10487 := certified 10487 5 [(p2, 1), (p7, 2), (p107, 1)]
private def p10667 := certified 10667 2 [(p2, 1), (p5333, 1)]
private def p10973 := certified 10973 2 [(p2, 2), (p13, 1), (p211, 1)]
private def p11933 := certified 11933 2 [(p2, 2), (p19, 1), (p157, 1)]
private def p12689 := certified 12689 3 [(p2, 4), (p13, 1), (p61, 1)]
private def p13537 := certified 13537 7 [(p2, 5), (p3, 2), (p47, 1)]
private def p14347 := certified 14347 3 [(p2, 1), (p3, 2), (p797, 1)]
private def p15077 := certified 15077 2 [(p2, 2), (p3769, 1)]
private def p17783 := certified 17783 5 [(p2, 1), (p17, 1), (p523, 1)]
private def p18523 := certified 18523 3 [(p2, 1), (p3, 3), (p7, 3)]
private def p19079 := certified 19079 7 [(p2, 1), (p9539, 1)]
private def p19309 := certified 19309 6 [(p2, 2), (p3, 1), (p1609, 1)]
private def p19423 := certified 19423 3 [(p2, 1), (p3, 2), (p13, 1), (p83, 1)]
private def p21851 := certified 21851 6 [(p2, 1), (p5, 2), (p19, 1), (p23, 1)]
private def p22369 := certified 22369 11 [(p2, 5), (p3, 1), (p233, 1)]
private def p24749 := certified 24749 2 [(p2, 2), (p23, 1), (p269, 1)]
private def p26423 := certified 26423 5 [(p2, 1), (p11, 1), (p1201, 1)]
private def p29761 := certified 29761 17 [(p2, 6), (p3, 1), (p5, 1), (p31, 1)]
private def p30977 := certified 30977 3 [(p2, 8), (p11, 2)]
private def p31013 := certified 31013 2 [(p2, 2), (p7753, 1)]
private def p32917 := certified 32917 2 [(p2, 2), (p3, 1), (p13, 1), (p211, 1)]
private def p33083 := certified 33083 2 [(p2, 1), (p7, 1), (p17, 1), (p139, 1)]
private def p33629 := certified 33629 2 [(p2, 2), (p7, 1), (p1201, 1)]
private def p36973 := certified 36973 2 [(p2, 2), (p3, 2), (p13, 1), (p79, 1)]
private def p37397 := certified 37397 2 [(p2, 2), (p9349, 1)]
private def p39857 := certified 39857 3 [(p2, 4), (p47, 1), (p53, 1)]
private def p40801 := certified 40801 13 [(p2, 5), (p3, 1), (p5, 2), (p17, 1)]
private def p43793 := certified 43793 3 [(p2, 4), (p7, 1), (p17, 1), (p23, 1)]
private def p44089 := certified 44089 13 [(p2, 3), (p3, 1), (p11, 1), (p167, 1)]
private def p44953 := certified 44953 5 [(p2, 3), (p3, 1), (p1873, 1)]
private def p45061 := certified 45061 2 [(p2, 2), (p3, 1), (p5, 1), (p751, 1)]
private def p45341 := certified 45341 2 [(p2, 2), (p5, 1), (p2267, 1)]
private def p49139 := certified 49139 2 [(p2, 1), (p79, 1), (p311, 1)]
private def p57251 := certified 57251 2 [(p2, 1), (p5, 3), (p229, 1)]
private def p60733 := certified 60733 2 [(p2, 2), (p3, 2), (p7, 1), (p241, 1)]
private def p69313 := certified 69313 10 [(p2, 6), (p3, 1), (p19, 2)]
private def p71237 := certified 71237 2 [(p2, 2), (p11, 1), (p1619, 1)]
private def p78623 := certified 78623 5 [(p2, 1), (p19, 1), (p2069, 1)]
private def p87049 := certified 87049 19 [(p2, 3), (p3, 3), (p13, 1), (p31, 1)]
private def p96137 := certified 96137 3 [(p2, 3), (p61, 1), (p197, 1)]
private def p98737 := certified 98737 5 [(p2, 4), (p3, 1), (p11, 2), (p17, 1)]
private def p102023 := certified 102023 5 [(p2, 1), (p29, 1), (p1759, 1)]
private def p104179 := certified 104179 2 [(p2, 1), (p3, 1), (p97, 1), (p179, 1)]
private def p107777 := certified 107777 3 [(p2, 8), (p421, 1)]
private def p123229 := certified 123229 6 [(p2, 2), (p3, 3), (p7, 1), (p163, 1)]
private def p149939 := certified 149939 2 [(p2, 1), (p61, 1), (p1229, 1)]
private def p166601 := certified 166601 6 [(p2, 3), (p5, 2), (p7, 2), (p17, 1)]
private def p177493 := certified 177493 11 [(p2, 2), (p3, 1), (p7, 1), (p2113, 1)]
private def p178609 := certified 178609 11 [(p2, 4), (p3, 1), (p61, 2)]
private def p206281 := certified 206281 7 [(p2, 3), (p3, 3), (p5, 1), (p191, 1)]
private def p226621 := certified 226621 7 [(p2, 2), (p3, 2), (p5, 1), (p1259, 1)]
private def p238877 := certified 238877 2 [(p2, 2), (p11, 1), (p61, 1), (p89, 1)]
private def p251051 := certified 251051 11 [(p2, 1), (p5, 2), (p5021, 1)]
private def p270167 := certified 270167 5 [(p2, 1), (p13, 1), (p10391, 1)]
private def p296201 := certified 296201 3 [(p2, 3), (p5, 2), (p1481, 1)]
private def p304537 := certified 304537 5 [(p2, 3), (p3, 1), (p12689, 1)]
private def p311677 := certified 311677 2 [(p2, 2), (p3, 1), (p19, 1), (p1367, 1)]
private def p326353 := certified 326353 7 [(p2, 4), (p3, 1), (p13, 1), (p523, 1)]
private def p334127 := certified 334127 5 [(p2, 1), (p13, 1), (p71, 1), (p181, 1)]
private def p360187 := certified 360187 2 [(p2, 1), (p3, 1), (p173, 1), (p347, 1)]
private def p417869 := certified 417869 2 [(p2, 2), (p11, 1), (p9497, 1)]
private def p427307 := certified 427307 2 [(p2, 1), (p11, 1), (p19423, 1)]
private def p484439 := certified 484439 7 [(p2, 1), (p43, 2), (p131, 1)]
private def p501029 := certified 501029 2 [(p2, 2), (p11, 1), (p59, 1), (p193, 1)]
private def p527909 := certified 527909 2 [(p2, 2), (p271, 1), (p487, 1)]
private def p605323 := certified 605323 2 [(p2, 1), (p3, 2), (p33629, 1)]
private def p620261 := certified 620261 2 [(p2, 2), (p5, 1), (p31013, 1)]
private def p746957 := certified 746957 2 [(p2, 2), (p7, 2), (p37, 1), (p103, 1)]
private def p747283 := certified 747283 2 [(p2, 1), (p3, 1), (p269, 1), (p463, 1)]
private def p772517 := certified 772517 2 [(p2, 2), (p151, 1), (p1279, 1)]
private def p779767 := certified 779767 5 [(p2, 1), (p3, 1), (p13, 2), (p769, 1)]
private def p888557 := certified 888557 2 [(p2, 2), (p17, 1), (p73, 1), (p179, 1)]
private def p943477 := certified 943477 7 [(p2, 2), (p3, 1), (p78623, 1)]
private def p968879 := certified 968879 7 [(p2, 1), (p484439, 1)]
private def p1075147 := certified 1075147 2 [(p2, 1), (p3, 1), (p29, 1), (p37, 1), (p167, 1)]
private def p1232291 := certified 1232291 2 [(p2, 1), (p5, 1), (p123229, 1)]
private def p1240523 := certified 1240523 2 [(p2, 1), (p620261, 1)]
private def p1248671 := certified 1248671 7 [(p2, 1), (p5, 1), (p23, 1), (p61, 1), (p89, 1)]
private def p1250149 := certified 1250149 2 [(p2, 2), (p3, 1), (p104179, 1)]
private def p1255333 := certified 1255333 5 [(p2, 2), (p3, 1), (p13, 2), (p619, 1)]
private def p1321951 := certified 1321951 3 [(p2, 1), (p3, 1), (p5, 2), (p7, 1), (p1259, 1)]
private def p1531379 := certified 1531379 2 [(p2, 1), (p157, 1), (p4877, 1)]
private def p2217349 := certified 2217349 2 [(p2, 2), (p3, 3), (p7, 2), (p419, 1)]
private def p2287301 := certified 2287301 2 [(p2, 2), (p5, 2), (p89, 1), (p257, 1)]
private def p2563633 := certified 2563633 5 [(p2, 4), (p3, 2), (p19, 1), (p937, 1)]
private def p2665669 := certified 2665669 2 [(p2, 2), (p3, 1), (p17, 1), (p73, 1), (p179, 1)]
private def p2687129 := certified 2687129 3 [(p2, 3), (p383, 1), (p877, 1)]
private def p2724481 := certified 2724481 13 [(p2, 7), (p3, 2), (p5, 1), (p11, 1), (p43, 1)]
private def p2735281 := certified 2735281 7 [(p2, 4), (p3, 2), (p5, 1), (p29, 1), (p131, 1)]
private def p3119069 := certified 3119069 2 [(p2, 2), (p779767, 1)]
private def p3344501 := certified 3344501 2 [(p2, 2), (p5, 3), (p6689, 1)]
private def p3408133 := certified 3408133 5 [(p2, 2), (p3, 1), (p7, 1), (p13, 1), (p3121, 1)]
private def p3993427 := certified 3993427 7 [(p2, 1), (p3, 2), (p61, 1), (p3637, 1)]
private def p4925957 := certified 4925957 2 [(p2, 2), (p7, 1), (p23, 1), (p7649, 1)]
private def p4943431 := certified 4943431 11 [(p2, 1), (p3, 4), (p5, 1), (p17, 1), (p359, 1)]
private def p5267789 := certified 5267789 2 [(p2, 2), (p19, 1), (p69313, 1)]
private def p7798489 := certified 7798489 11 [(p2, 3), (p3, 1), (p293, 1), (p1109, 1)]
private def p7859581 := certified 7859581 6 [(p2, 2), (p3, 1), (p5, 1), (p29, 1), (p4517, 1)]
private def p7996997 := certified 7996997 2 [(p2, 2), (p7, 2), (p40801, 1)]
private def p8346937 := certified 8346937 10 [(p2, 3), (p3, 1), (p13, 1), (p31, 1), (p863, 1)]
private def p9548761 := certified 9548761 22 [(p2, 3), (p3, 1), (p5, 1), (p13, 1), (p6121, 1)]
private def p10457399 := certified 10457399 7 [(p2, 1), (p7, 1), (p746957, 1)]
private def p11161559 := certified 11161559 13 [(p2, 1), (p1009, 1), (p5531, 1)]
private def p12912301 := certified 12912301 2 [(p2, 2), (p3, 2), (p5, 2), (p14347, 1)]
private def p14063251 := certified 14063251 11 [(p2, 1), (p3, 1), (p5, 3), (p17, 1), (p1103, 1)]
private def p16312931 := certified 16312931 2 [(p2, 1), (p5, 1), (p37, 1), (p44089, 1)]
private def p21439307 := certified 21439307 2 [(p2, 1), (p7, 1), (p1531379, 1)]
private def p23990969 := certified 23990969 3 [(p2, 3), (p449, 1), (p6679, 1)]
private def p25317767 := certified 25317767 17 [(p2, 1), (p19, 1), (p463, 1), (p1439, 1)]
private def p25322993 := certified 25322993 3 [(p2, 4), (p89, 1), (p17783, 1)]
private def p31587701 := certified 31587701 2 [(p2, 2), (p5, 2), (p17, 2), (p1093, 1)]
private def p32687443 := certified 32687443 3 [(p2, 1), (p3, 3), (p605323, 1)]
private def p40285787 := certified 40285787 2 [(p2, 1), (p3209, 1), (p6277, 1)]
private def p43666967 := certified 43666967 5 [(p2, 1), (p7, 1), (p3119069, 1)]
private def p45194377 := certified 45194377 5 [(p2, 3), (p3, 1), (p43, 1), (p43793, 1)]
private def p54116071 := certified 54116071 6 [(p2, 1), (p3, 1), (p5, 1), (p661, 1), (p2729, 1)]
private def p57154939 := certified 57154939 3 [(p2, 1), (p3, 1), (p239, 1), (p39857, 1)]
private def p71972891 := certified 71972891 2 [(p2, 1), (p5, 1), (p11, 1), (p73, 1), (p8963, 1)]
private def p74582971 := certified 74582971 2 [(p2, 1), (p3, 1), (p5, 1), (p7, 1), (p11, 1), (p83, 1), (p389, 1)]
private def p74631589 := certified 74631589 6 [(p2, 2), (p3, 1), (p907, 1), (p6857, 1)]
private def p79162583 := certified 79162583 5 [(p2, 1), (p79, 1), (p501029, 1)]
private def p79281641 := certified 79281641 3 [(p2, 3), (p5, 1), (p53, 1), (p37397, 1)]
private def p84379507 := certified 84379507 2 [(p2, 1), (p3, 1), (p14063251, 1)]
private def p128865131 := certified 128865131 2 [(p2, 1), (p5, 1), (p433, 1), (p29761, 1)]
private def p133938709 := certified 133938709 6 [(p2, 2), (p3, 1), (p11161559, 1)]
private def p138673057 := certified 138673057 5 [(p2, 5), (p3, 1), (p349, 1), (p4139, 1)]
private def p215918671 := certified 215918671 3 [(p2, 1), (p3, 1), (p5, 1), (p11, 1), (p73, 1), (p8963, 1)]
private def p235704109 := certified 235704109 2 [(p2, 2), (p3, 1), (p131, 1), (p149939, 1)]
private def p286462831 := certified 286462831 7 [(p2, 1), (p3, 1), (p5, 1), (p9548761, 1)]
private def p308354821 := certified 308354821 2 [(p2, 2), (p3, 1), (p5, 1), (p139, 1), (p36973, 1)]
private def p580945439 := certified 580945439 7 [(p2, 1), (p131, 1), (p2217349, 1)]
private def p645385921 := certified 645385921 7 [(p2, 6), (p3, 1), (p5, 1), (p19, 1), (p41, 1), (p863, 1)]
private def p647755991 := certified 647755991 11 [(p2, 1), (p5, 1), (p7, 2), (p1321951, 1)]
private def p685408973 := certified 685408973 2 [(p2, 2), (p41, 1), (p73, 1), (p57251, 1)]
private def p719123747 := certified 719123747 2 [(p2, 1), (p11, 1), (p32687443, 1)]
private def p832038343 := certified 832038343 3 [(p2, 1), (p3, 1), (p138673057, 1)]
private def p1015245757 := certified 1015245757 2 [(p2, 2), (p3, 2), (p7, 1), (p71, 1), (p179, 1), (p317, 1)]
private def p1214412841 := certified 1214412841 13 [(p2, 3), (p3, 2), (p5, 1), (p83, 1), (p97, 1), (p419, 1)]
private def p1904586751 := certified 1904586751 3 [(p2, 1), (p3, 3), (p5, 3), (p11, 1), (p113, 1), (p227, 1)]
private def p1943267929 := certified 1943267929 13 [(p2, 3), (p3, 1), (p7, 1), (p1597, 1), (p7243, 1)]
private def p2530677899 := certified 2530677899 2 [(p2, 1), (p7, 1), (p541, 1), (p334127, 1)]
private def p2995719187 := certified 2995719187 2 [(p2, 1), (p3, 1), (p101, 1), (p4943431, 1)]
private def p3151227889 := certified 3151227889 7 [(p2, 4), (p3, 6), (p270167, 1)]
private def p3513580397 := certified 3513580397 2 [(p2, 2), (p19, 1), (p43, 1), (p1075147, 1)]
private def p4433104649 := certified 4433104649 3 [(p2, 3), (p7, 1), (p79162583, 1)]
private def p5016022909 := certified 5016022909 10 [(p2, 2), (p3, 1), (p13, 1), (p193, 1), (p166601, 1)]
private def p5829803779 := certified 5829803779 2 [(p2, 1), (p3, 1), (p17, 1), (p57154939, 1)]
private def p6054026999 := certified 6054026999 11 [(p2, 1), (p409, 1), (p1877, 1), (p3943, 1)]
private def p8065929233 := certified 8065929233 3 [(p2, 4), (p53, 1), (p907, 1), (p10487, 1)]
private def p8133236147 := certified 8133236147 2 [(p2, 1), (p7, 1), (p580945439, 1)]
private def p12821963767 := certified 12821963767 3 [(p2, 1), (p3, 1), (p131, 1), (p16312931, 1)]
private def p16635979043 := certified 16635979043 2 [(p2, 1), (p3041, 1), (p2735281, 1)]
private def p17489411333 := certified 17489411333 2 [(p2, 2), (p5851, 1), (p747283, 1)]
private def p18347410867 := certified 18347410867 2 [(p2, 1), (p3, 1), (p41, 1), (p74582971, 1)]
private def p27651257671 := certified 27651257671 3 [(p2, 1), (p3, 1), (p5, 1), (p743, 1), (p1240523, 1)]
private def p50108599351 := certified 50108599351 3 [(p2, 1), (p3, 3), (p5, 2), (p3671, 1), (p10111, 1)]
private def p50720264003 := certified 50720264003 2 [(p2, 1), (p37, 1), (p685408973, 1)]
private def p51172075621 := certified 51172075621 11 [(p2, 2), (p3, 4), (p5, 1), (p31587701, 1)]
private def p52468233997 := certified 52468233997 5 [(p2, 2), (p3, 1), (p5851, 1), (p747283, 1)]
private def p157404701977 := certified 157404701977 5 [(p2, 3), (p3, 1), (p29, 2), (p7798489, 1)]
private def p158546740133 := certified 158546740133 2 [(p2, 2), (p11, 1), (p31, 1), (p463, 1), (p251051, 1)]
private def p399263497033 := certified 399263497033 5 [(p2, 3), (p3, 1), (p16635979043, 1)]
private def p460029238399 := certified 460029238399 3 [(p2, 1), (p3, 2), (p33083, 1), (p772517, 1)]
private def p472214105929 := certified 472214105929 7 [(p2, 3), (p3, 2), (p29, 2), (p7798489, 1)]
private def p501085993511 := certified 501085993511 11 [(p2, 1), (p5, 1), (p50108599351, 1)]
private def p540644103299 := certified 540644103299 2 [(p2, 1), (p13, 1), (p87049, 1), (p238877, 1)]
private def p1285551808813 := certified 1285551808813 2 [(p2, 2), (p3, 3), (p17, 1), (p257, 1), (p2724481, 1)]
private def p1416642317767 := certified 1416642317767 6 [(p2, 1), (p3, 2), (p13, 1), (p6054026999, 1)]
private def p1748645771603 := certified 1748645771603 2 [(p2, 1), (p177493, 1), (p4925957, 1)]
private def p2400850636307 := certified 2400850636307 2 [(p2, 1), (p17, 1), (p229, 1), (p308354821, 1)]
private def p4249926953299 := certified 4249926953299 2 [(p2, 1), (p3, 3), (p13, 1), (p6054026999, 1)]
private def p7658506367927 := certified 7658506367927 5 [(p2, 1), (p178609, 1), (p21439307, 1)]
private def p12749780859877 := certified 12749780859877 2 [(p2, 2), (p3, 2), (p45061, 1), (p7859581, 1)]
private def p20983749259237 := certified 20983749259237 2 [(p2, 2), (p3, 1), (p1748645771603, 1)]
private def p38249342579629 := certified 38249342579629 2 [(p2, 2), (p3, 3), (p45061, 1), (p7859581, 1)]
private def p114748027738849 := certified 114748027738849 11 [(p2, 5), (p3, 2), (p7, 1), (p19, 1), (p2995719187, 1)]
private def p344244083216417 := certified 344244083216417 3 [(p2, 5), (p839, 1), (p12821963767, 1)]
private def p1032732249649153 := certified 1032732249649153 15 [(p2, 12), (p3, 1), (p13, 1), (p1933, 1), (p3344501, 1)]
private def p3098196748947073 := certified 3098196748947073 5 [(p2, 7), (p3, 1), (p19, 1), (p71, 1), (p6173, 1), (p968879, 1)]
private def p9294590246837249 := certified 9294590246837249 3 [(p2, 10), (p53, 1), (p6763, 1), (p25322993, 1)]
private def p27883770740508673 := certified 27883770740508673 5 [(p2, 11), (p3, 2), (p11, 1), (p17, 1), (p179, 1), (p45194377, 1)]
private def p83651312221437953 := certified 83651312221437953 3 [(p2, 14), (p47, 1), (p107, 1), (p1015245757, 1)]
private def p250953936664231937 := certified 250953936664231937 3 [(p2, 15), (p7658506367927, 1)]
private def p752861809992073217 := certified 752861809992073217 3 [(p2, 16), (p193, 1), (p2351, 1), (p25317767, 1)]
private def p2258585429976023041 := certified 2258585429976023041 19 [(p2, 19), (p3, 2), (p5, 1), (p29, 1), (p61, 1), (p54116071, 1)]
private def p6775756289922564097 := certified 6775756289922564097 7 [(p2, 18), (p3, 1), (p19, 1), (p103, 1), (p421, 1), (p10457399, 1)]
private def p20327268869744885761 := certified 20327268869744885761 14 [(p2, 24), (p3, 1), (p5, 1), (p9677, 1), (p8346937, 1)]
private def p60981806609159159809 := certified 60981806609159159809 11 [(p2, 23), (p3, 2), (p7, 1), (p571, 1), (p4457, 1), (p45341, 1)]
private def p182945419827276152833 := certified 182945419827276152833 5 [(p2, 23), (p3, 1), (p2069, 1), (p3513580397, 1)]
private def p548836259480695996417 := certified 548836259480695996417 7 [(p2, 24), (p3, 2), (p17, 1), (p226621, 1), (p943477, 1)]
private def p1646508778440024391681 := certified 1646508778440024391681 7 [(p2, 28), (p3, 1), (p5, 1), (p43, 1), (p71, 1), (p133938709, 1)]
private def p4939526335318730997761 := certified 4939526335318730997761 3 [(p2, 31), (p5, 1), (p460029238399, 1)]
private def p14818579005937939382273 := certified 14818579005937939382273 3 [(p2, 30), (p59, 1), (p1213, 1), (p2707, 1), (p71237, 1)]
private def p44455737017752614862849 := certified 44455737017752614862849 13 [(p2, 31), (p3, 2), (p37, 1), (p557, 1), (p10463, 1), (p10667, 1)]
private def p133367211053199862530049 := certified 133367211053199862530049 7 [(p2, 33), (p3, 3), (p1039, 1), (p2683, 1), (p206281, 1)]
private def p400101633159178680795137 := certified 400101633159178680795137 3 [(p2, 35), (p127, 1), (p389, 1), (p235704109, 1)]
private def p1200304899477226804740097 := certified 1200304899477226804740097 7 [(p2, 37), (p3, 1), (p31, 1), (p157, 1), (p19309, 1), (p30977, 1)]
private def p3600914698431268097359873 := certified 3600914698431268097359873 5 [(p2, 39), (p3, 1), (p7, 1), (p17, 1), (p18347410867, 1)]
private def p10802744095265216989757441 := certified 10802744095265216989757441 7 [(p2, 39), (p5, 1), (p31, 1), (p59, 1), (p311, 1), (p373, 1), (p18523, 1)]
private def p32408232285745623190208513 := certified 32408232285745623190208513 3 [(p2, 44), (p11, 1), (p49139, 1), (p3408133, 1)]
private def p97224696857184093012492289 := certified 97224696857184093012492289 11 [(p2, 46), (p3, 3), (p51172075621, 1)]
private def p291674090571525890758410241 := certified 291674090571525890758410241 43 [(p2, 43), (p3, 1), (p5, 1), (p7717, 1), (p286462831, 1)]
private def p875022271712827249763811329 := certified 875022271712827249763811329 3 [(p2, 46), (p23, 1), (p540644103299, 1)]
private def p2625066815136863268175347713 := certified 2625066815136863268175347713 3 [(p2, 49), (p23, 1), (p643, 1), (p11933, 1), (p26423, 1)]
private def p7875200445403271455131566081 := certified 7875200445403271455131566081 3 [(p2, 52), (p5, 1), (p43, 1), (p8133236147, 1)]
private def p23625601336183918667537317889 := certified 23625601336183918667537317889 3 [(p2, 50), (p20983749259237, 1)]
private def p70876804008426781112952422401 := certified 70876804008426781112952422401 11 [(p2, 56), (p3, 2), (p5, 2), (p7, 2), (p13, 2), (p527909, 1)]
private def p212630412025190271346309857281 := certified 212630412025190271346309857281 7 [(p2, 54), (p5, 1), (p47, 1), (p673, 1), (p74631589, 1)]
private def p637891236074976338888116666369 := certified 637891236074976338888116666369 22 [(p2, 56), (p3, 1), (p97, 1), (p239, 1), (p1181, 1), (p107777, 1)]
private def p1913673708220893791398226034689 := certified 1913673708220893791398226034689 3 [(p2, 56), (p53, 1), (p501085993511, 1)]
private def p5741021124639839116884654948353 := certified 5741021124639839116884654948353 3 [(p2, 58), (p11, 1), (p31, 1), (p71, 1), (p97, 1), (p2789, 1), (p3041, 1)]
private def p17223063373897900072442586464257 := certified 17223063373897900072442586464257 5 [(p2, 59), (p3, 3), (p7, 1), (p83, 1), (p1904586751, 1)]
private def p51669190121689664992061635428353 := certified 51669190121689664992061635428353 3 [(p2, 61), (p7, 1), (p1248671, 1), (p2563633, 1)]
private def p155007570365052854075120410427393 := certified 155007570365052854075120410427393 3 [(p2, 63), (p7, 1), (p2400850636307, 1)]
private def p465022711093747386303722450583553 := certified 465022711093747386303722450583553 10 [(p2, 64), (p3, 1), (p53, 1), (p158546740133, 1)]
private def p1395068133279600398688607201656833 := certified 1395068133279600398688607201656833 3 [(p2, 67), (p7, 1), (p23, 1), (p21851, 1), (p2687129, 1)]
private def p4185204399836882734682155811602433 := certified 4185204399836882734682155811602433 3 [(p2, 69), (p53, 1), (p71, 1), (p5231, 1), (p360187, 1)]
private def p12555613199494710217166782382211073 := certified 12555613199494710217166782382211073 5 [(p2, 70), (p3, 1), (p7, 1), (p96137, 1), (p5267789, 1)]
private def p37666839598477047101776042678812673 := certified 37666839598477047101776042678812673 5 [(p2, 70), (p3, 1), (p2399, 1), (p4433104649, 1)]
private def p113000518795300095635428495381757953 := certified 113000518795300095635428495381757953 17 [(p2, 75), (p3, 1), (p24749, 1), (p40285787, 1)]
private def p339001556385692502781039221755871233 := certified 339001556385692502781039221755871233 3 [(p2, 74), (p53, 1), (p4013, 1), (p84379507, 1)]
private def p1017004669155660798398256771703504897 := certified 1017004669155660798398256771703504897 17 [(p2, 75), (p3, 3), (p821, 1), (p1214412841, 1)]
private def p3051014007465131227533485414186745857 := certified 3051014007465131227533485414186745857 3 [(p2, 77), (p43, 1), (p149, 1), (p3151227889, 1)]
private def p9153042022358974792284565538672214017 := certified 9153042022358974792284565538672214017 3 [(p2, 79), (p23, 1), (p15077, 1), (p43666967, 1)]
private def p27459126067029171806978918763615748097 := certified 27459126067029171806978918763615748097 3 [(p2, 83), (p103, 1), (p22369, 1), (p1232291, 1)]
private def p82377378201005308465202961506967224321 := certified 82377378201005308465202961506967224321 3 [(p2, 82), (p5, 1), (p1901, 1), (p4289, 1), (p417869, 1)]
private def p247132134601434650423552949560385994753 := certified 247132134601434650423552949560385994753 13 [(p2, 88), (p3, 2), (p11, 1), (p8065929233, 1)]
private def p741396403803375496241194813474983641089 := certified 741396403803375496241194813474983641089 17 [(p2, 89), (p3, 1), (p399263497033, 1)]
private def p2224189211406180554848362290798709964801 := certified 2224189211406180554848362290798709964801 29 [(p2, 86), (p3, 1), (p5, 2), (p13, 1), (p41, 1), (p719123747, 1)]
private def p6672567634199740450198440159471099445249 := certified 6672567634199740450198440159471099445249 11 [(p2, 88), (p3, 2), (p31, 1), (p37, 1), (p523, 1), (p3993427, 1)]
private def p20017702902558678814308724274410352017409 := certified 20017702902558678814308724274410352017409 3 [(p2, 89), (p83, 1), (p311677, 1), (p1250149, 1)]
private def p60053108707640755151806539485396431011841 := certified 60053108707640755151806539485396431011841 13 [(p2, 93), (p3, 1), (p5, 1), (p367, 1), (p3617, 1), (p304537, 1)]
private def p180159326122318150716248352882038520414209 := certified 180159326122318150716248352882038520414209 3 [(p2, 94), (p11, 1), (p29, 1), (p53, 1), (p59, 1), (p2689, 1), (p3391, 1)]
private def p540477978366538504295545170873749455503361 := certified 540477978366538504295545170873749455503361 19 [(p2, 98), (p3, 2), (p5, 1), (p991, 1), (p3847, 1), (p9941, 1)]
private def p1621433935095812561085950824416758256893953 := certified 1621433935095812561085950824416758256893953 10 [(p2, 98), (p3, 1), (p2857, 1), (p5851, 1), (p102023, 1)]
private def p4864301805284585469407338957096907188469761 := certified 4864301805284585469407338957096907188469761 11 [(p2, 100), (p3, 2), (p5, 1), (p17, 1), (p5016022909, 1)]
private def p14592905415845516679320533380180992994574337 := certified 14592905415845516679320533380180992994574337 3 [(p2, 99), (p101, 1), (p337, 1), (p1583, 1), (p427307, 1)]
private def p43778716247486477839252585079183859207110657 := certified 43778716247486477839252585079183859207110657 3 [(p2, 101), (p11, 1), (p61, 1), (p1993, 1), (p12912301, 1)]
private def p131336148742259144722921694992115098514882561 := certified 131336148742259144722921694992115098514882561 3 [(p2, 102), (p5, 1), (p23, 1), (p89, 1), (p2530677899, 1)]
private def p394008446224774546220404482521980504480153601 := certified 394008446224774546220404482521980504480153601 3 [(p2, 106), (p5, 2), (p7, 1), (p43, 1), (p645385921, 1)]
private def p1182025338673917990469140414157462568414740481 := certified 1182025338673917990469140414157462568414740481 6 [(p2, 107), (p5, 1), (p17, 1), (p23, 1), (p47, 1), (p79281641, 1)]
private def p3546076016016237155995227988117074052894425089 := certified 3546076016016237155995227988117074052894425089 3 [(p2, 107), (p17, 1), (p1285551808813, 1)]
private def p10638228048040436244867394082818251680158580737 := certified 10638228048040436244867394082818251680158580737 5 [(p2, 109), (p3, 4), (p17, 2), (p257, 1), (p2724481, 1)]
private def p31914684144070034803124150825623016389224693761 := certified 31914684144070034803124150825623016389224693761 3 [(p2, 111), (p5, 1), (p19079, 1), (p128865131, 1)]
private def p95744052431942701121157908853999728606719246337 := certified 95744052431942701121157908853999728606719246337 3 [(p2, 113), (p7, 1), (p1583, 1), (p832038343, 1)]
private def p287232157295360796646205592075431441150527930369 := certified 287232157295360796646205592075431441150527930369 7 [(p2, 117), (p3, 1), (p97, 1), (p109, 1), (p167, 1), (p326353, 1)]
private def p861696471886040851563748497605266079480950030337 := certified 861696471886040851563748497605266079480950030337 3 [(p2, 115), (p409, 1), (p50720264003, 1)]
private def p2585089415654093332329022466576058573291375296513 := certified 2585089415654093332329022466576058573291375296513 3 [(p2, 121), (p7, 1), (p60733, 1), (p2287301, 1)]
private def p7755268246955633857008142820363656684572724166657 := certified 7755268246955633857008142820363656684572724166657 3 [(p2, 120), (p211, 1), (p27651257671, 1)]
private def p23265804740833006257131913106331922973681023713281 := certified 23265804740833006257131913106331922973681023713281 7 [(p2, 119), (p3, 2), (p5, 1), (p59, 1), (p131, 1), (p2239, 1), (p44953, 1)]
private def p69797414222150096422502198902358519567719480688641 := certified 69797414222150096422502198902358519567719480688641 23 [(p2, 121), (p3, 1), (p5, 1), (p103, 1), (p13537, 1), (p1255333, 1)]

private theorem lo3_0 : 17 ≤ T 3 0 := row3.ge

set_option maxRecDepth 10000 in
private theorem lo3_17 : 1943267929 ≤ T 3 17 :=
  short_bound [p47, p139, p409, p1223, p3659, p10973, p32917, p98737, p296201, p888557, p2665669, p7996997, p23990969, p71972891, p215918671, p647755991, p1943267929]
    (by decide +kernel) lo3_0

set_option maxRecDepth 10000 in
private theorem lo3_34 : 250953936664231937 ≤ T 3 34 :=
  short_bound [p5829803779, p17489411333, p52468233997, p157404701977, p472214105929, p1416642317767, p4249926953299, p12749780859877, p38249342579629, p114748027738849, p344244083216417, p1032732249649153, p3098196748947073, p9294590246837249, p27883770740508673, p83651312221437953, p250953936664231937]
    (by decide +kernel) lo3_17

set_option maxRecDepth 10000 in
private theorem lo3_51 : 32408232285745623190208513 ≤ T 3 51 :=
  short_bound [p752861809992073217, p2258585429976023041, p6775756289922564097, p20327268869744885761, p60981806609159159809, p182945419827276152833, p548836259480695996417, p1646508778440024391681, p4939526335318730997761, p14818579005937939382273, p44455737017752614862849, p133367211053199862530049, p400101633159178680795137, p1200304899477226804740097, p3600914698431268097359873, p10802744095265216989757441, p32408232285745623190208513]
    (by decide +kernel) lo3_34

set_option maxRecDepth 10000 in
private theorem lo3_68 : 4185204399836882734682155811602433 ≤ T 3 68 :=
  short_bound [p97224696857184093012492289, p291674090571525890758410241, p875022271712827249763811329, p2625066815136863268175347713, p7875200445403271455131566081, p23625601336183918667537317889, p70876804008426781112952422401, p212630412025190271346309857281, p637891236074976338888116666369, p1913673708220893791398226034689, p5741021124639839116884654948353, p17223063373897900072442586464257, p51669190121689664992061635428353, p155007570365052854075120410427393, p465022711093747386303722450583553, p1395068133279600398688607201656833, p4185204399836882734682155811602433]
    (by decide +kernel) lo3_51

set_option maxRecDepth 10000 in
private theorem lo3_85 : 540477978366538504295545170873749455503361 ≤ T 3 85 :=
  short_bound [p12555613199494710217166782382211073, p37666839598477047101776042678812673, p113000518795300095635428495381757953, p339001556385692502781039221755871233, p1017004669155660798398256771703504897, p3051014007465131227533485414186745857, p9153042022358974792284565538672214017, p27459126067029171806978918763615748097, p82377378201005308465202961506967224321, p247132134601434650423552949560385994753, p741396403803375496241194813474983641089, p2224189211406180554848362290798709964801, p6672567634199740450198440159471099445249, p20017702902558678814308724274410352017409, p60053108707640755151806539485396431011841, p180159326122318150716248352882038520414209, p540477978366538504295545170873749455503361]
    (by decide +kernel) lo3_68

set_option maxRecDepth 10000 in
private theorem lo3_102 : 69797414222150096422502198902358519567719480688641 ≤ T 3 102 :=
  short_bound [p1621433935095812561085950824416758256893953, p4864301805284585469407338957096907188469761, p14592905415845516679320533380180992994574337, p43778716247486477839252585079183859207110657, p131336148742259144722921694992115098514882561, p394008446224774546220404482521980504480153601, p1182025338673917990469140414157462568414740481, p3546076016016237155995227988117074052894425089, p10638228048040436244867394082818251680158580737, p31914684144070034803124150825623016389224693761, p95744052431942701121157908853999728606719246337, p287232157295360796646205592075431441150527930369, p861696471886040851563748497605266079480950030337, p2585089415654093332329022466576058573291375296513, p7755268246955633857008142820363656684572724166657, p23265804740833006257131913106331922973681023713281, p69797414222150096422502198902358519567719480688641]
    (by decide +kernel) lo3_85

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
private theorem lo3_127 : 1325932239315912249*2^145+1 ≤ T 3 127 :=
  long_bound
    [(1290479328875888621,106,3),(1935718993313832865,107,3),(1451789244985374625,109,3),(2177683867478061905,110,3),
     (1633262900608546350,112,7),(1224947175456409749,114,5),(1837420763184614608,115,3),(1378065572388460912,117,3),
     (2067098358582691361,118,3),(1550323768937018495,120,3),(1162742826702763859,122,3),(1744114240054145653,123,3),
     (1308085680040609225,125,3),(1962128520060913749,126,5),(1471596390045685113,128,5),(2207394585068527609,129,3),
     (1655545938801395667,131,5),(1241659454101046700,133,13),(1862489181151569909,134,5),(1396866885863677413,136,5),
     (2095300328795516082,137,7),(1571475246596637033,139,7),(1178606434947477604,141,3),(1767909652421216382,142,5),
     (1325932239315912249,144,11)]
    (by decide +kernel) lo3_102

set_option maxRecDepth 30000 in
private theorem lo3_152 : 2043538703702544607*2^184+1 ≤ T 3 152 :=
  long_bound
    [(1988898358973868369,145,5),(1491673769230401145,147,3),(2237510653845601598,148,3),(1678132990384201047,150,5),
     (1258599742788150750,152,11),(1887899614182225663,153,5),(1415924710636669243,155,3),(2123887065955003806,156,5),
     (1592915299466252780,158,3),(1194686474599689360,160,11),(1792029711899534040,161,11),(1344022283924650435,163,3),
     (2016033425886975636,164,5),(1512025069415231679,166,5),(2268037604122847418,167,11),(1701028203092135445,169,7),
     (1275771152319101436,171,5),(1913656728478652100,172,11),(1435242546358989071,174,3),(2152863819538483576,175,3),
     (1614647864653862668,177,3),(1210985898490396966,179,3),(1816478847735595316,180,3),(1362359135801696480,182,3),
     (2043538703702544607,183,3)]
    (by decide +kernel) lo3_127

set_option maxRecDepth 30000 in
private theorem lo3_177 : 1574760123369812200*2^224+1 ≤ T 3 177 :=
  long_bound
    [(1532654027776908454,185,3),(2298981041665362501,186,7),(1724235781249021859,188,3),(1293176835936766370,190,3),
     (1939765253905149478,191,3),(1454823940428862054,193,3),(2182235910643292952,194,5),(1636676932982469681,196,5),
     (1227507699736852241,198,3),(1841261549605278361,199,3),(1380946162203958755,201,7),(2071419243305938050,202,11),
     (1553564432479452915,204,11),(1165173324359589497,206,3),(1747759986539384193,207,11),(1310819989904538093,209,5),
     (1966229984856807104,210,3),(1474672488642604799,212,3),(2212008732963907113,213,5),(1659006549722930310,215,11),
     (1244254912292197518,217,5),(1866382368438296250,218,11),(1399786776328722093,220,5),(2099680164493083124,221,3),
     (1574760123369812200,223,3)]
    (by decide +kernel) lo3_152

set_option maxRecDepth 30000 in
private theorem lo3_202 : 1213517239317565147*2^264+1 ≤ T 3 202 :=
  long_bound
    [(1181070092527358920,225,3),(1771605138791038340,226,3),(1328703854093278746,228,5),(1993055781139918057,229,3),
     (1494791835854938542,231,5),(2242187753782407806,232,3),(1681640815336805831,234,3),(1261230611502604220,236,3),
     (1891845917253906249,237,5),(1418884437940429645,239,3),(2128326656910644453,240,3),(1596244992682983314,242,3),
     (1197183744512237475,244,11),(1795775616768356023,245,3),(1346831712576266931,247,5),(2020247568864400326,248,5),
     (1515185676648300162,250,5),(2272778514972450195,251,7),(1704583886229337630,253,3),(1278437914672003177,255,3),
     (1917656872008004635,256,7),(1438242654006003314,258,3),(2157363981009004867,259,3),(1618022985756753612,261,7),
     (1213517239317565147,263,3)]
    (by decide +kernel) lo3_177

set_option maxRecDepth 30000 in
private theorem lo3_227 : 1870283693709072581*2^303+1 ≤ T 3 227 :=
  long_bound
    [(1820275858976347353,264,5),(1365206894232260432,266,3),(2047810341348390628,267,3),(1535857756011292950,269,7),
     (2303786634016939224,270,5),(1727839975512704418,272,5),(1295879981634528174,274,5),(1943819972451792241,275,3),
     (1457864979338844049,277,3),(2186797469008266032,278,3),(1640098101756199460,280,3),(1230073576317149382,282,5),
     (1845110364475723986,283,5),(1383832773356792910,285,11),(2075749160035189292,286,3),(1556811870026391896,288,3),
     (1167608902519793841,290,7),(1751413353779690568,291,7),(1313560015334767687,293,3),(1970340023002151495,294,3),
     (1477755017251613579,296,3),(2216632525877419903,297,3),(1662474394408064692,299,3),(1246855795806048498,301,5),
     (1870283693709072581,302,3)]
    (by decide +kernel) lo3_202

set_option maxRecDepth 30000 in
private theorem lo3_252 : 1441249032820155560*2^343+1 ≤ T 3 252 :=
  long_bound
    [(1402712770281804278,304,3),(2104069155422706364,305,3),(1578051866567029585,307,3),(1183538899925272134,309,5),
     (1775308349887907927,310,3),(1331481262415930876,312,3),(1997221893623896234,313,3),(1497916420217922012,315,5),
     (2246874630326882936,316,3),(1685155972745161974,318,5),(1263866979558871478,320,3),(1895800469338307140,321,3),
     (1421850352003730337,323,5),(2132775528005595348,324,5),(1599581646004196402,326,3),(1199686234503147293,328,3),
     (1799529351754720798,329,3),(1349647013816040520,331,3),(2024470520724060705,332,7),(1518352890543045302,334,3),
     (2277529335814567348,335,3),(1708147001860925478,337,5),(1281110251395694101,339,5),(1921665377093540849,340,3),
     (1441249032820155560,342,3)]
    (by decide +kernel) lo3_227

set_option maxRecDepth 30000 in
private theorem lo3_277 : 2221265983970181658*2^382+1 ≤ T 3 277 :=
  long_bound
    [(2161873549230233197,343,3),(1621405161922674652,345,3),(1216053871442005893,347,23),(1824080807163008828,348,3),
     (1368060605372256605,350,3),(2052090908058384906,351,5),(1539068181043788577,353,3),(1154301135782841166,355,3),
     (1731451703674261644,356,7),(1298588777755696179,358,5),(1947883166633544070,359,3),(1460912374975158034,361,3),
     (2191368562462737015,362,13),(1643526421847052723,364,5),(1232644816385289279,366,5),(1848967224577933692,367,5),
     (1386725418433450267,369,3),(2080088127650175390,370,13),(1560066095737631510,372,3),(1170049571803223529,374,5),
     (1755074357704835208,375,7),(1316305768278626367,377,7),(1974458652417939501,378,7),(1480843989313454468,380,3),
     (2221265983970181658,381,3)]
    (by decide +kernel) lo3_252

set_option maxRecDepth 30000 in
private theorem lo3_302 : 1711717565523147697*2^422+1 ≤ T 3 302 :=
  long_bound
    [(1665949487977636036,383,3),(1249462115983226817,385,11),(1874193173974840146,386,13),(1405644880481129985,388,7),
     (2108467320721694920,389,3),(1581350490541271136,391,5),(1186012867905953245,393,3),(1779019301858929731,394,17),
     (1334264476394196851,396,3),(2001396714591295150,397,3),(1501047535943471280,399,7),(2251571303915206778,400,3),
     (1688678477936405055,402,7),(1266508858452303729,404,7),(1899763287678455350,405,3),(1424822465758841205,407,13),
     (2137233698638261406,408,3),(1602925273978695944,410,3),(1202193955484021936,412,3),(1803290933226032887,413,3),
     (1352468199919524576,415,5),(2028702299879286791,416,3),(1521526724909464850,418,3),(2282290087364197120,419,3),
     (1711717565523147697,421,3)]
    (by decide +kernel) lo3_277

set_option maxRecDepth 30000 in
private theorem lo3_327 : 1319057260708414399*2^462+1 ≤ T 3 327 :=
  long_bound
    [(1283788174142360665,423,3),(1925682261213540783,424,5),(1444261695910154612,426,3),(2166392543865231907,427,3),
     (1624794407898923707,429,3),(1218595805924192133,431,7),(1827893708886288176,432,3),(1370920281664715940,434,7),
     (2056380422497073838,435,13),(1542285316872805195,437,3),(1156713987654603835,439,3),(1735070981481905651,440,3),
     (1301303236111429095,442,13),(1951954854167143015,443,3),(1463966140625357160,445,7),(2195949210938035722,446,5),
     (1646961908203526775,448,11),(1235221431152644907,450,3),(1852832146728967201,451,3),(1389624110046725053,453,3),
     (2084436165070087482,454,5),(1563327123802565576,456,3),(1172495342851924091,458,3),(1758743014277885971,459,3),
     (1319057260708414399,461,3)]
    (by decide +kernel) lo3_302

set_option maxRecDepth 30000 in
private theorem lo3_352 : 2032942924781894576*2^501+1 ≤ T 3 352 :=
  long_bound
    [(1978585891062621566,462,3),(1483939418296965773,464,3),(2225909127445448599,465,3),(1669431845584086361,467,3),
     (1252073884188064513,469,3),(1878110826282096704,470,3),(1408583119711572108,472,5),(2112874679567357989,473,3),
     (1584656009675518480,475,3),(1188492007256638315,477,3),(1782738010884957287,478,3),(1337053508163717950,480,3),
     (2005580262245576848,481,3),(1504185196684182241,483,3),(2256277795026273353,484,3),(1692208346269705010,486,3),
     (1269156259702278489,488,11),(1903734389553416940,489,7),(1427800792165062375,491,7),(2141701188247593408,492,5),
     (1606275891185695032,494,5),(1204706918389271096,496,3),(1807060377583906629,497,5),(1355295283187929735,499,3),
     (2032942924781894576,500,3)]
    (by decide +kernel) lo3_327

set_option maxRecDepth 30000 in
private theorem lo3_377 : 1566594968440250565*2^541+1 ≤ T 3 377 :=
  long_bound
    [(1524707193586420137,502,5),(2287060790379630027,503,5),(1715295592784722105,505,3),(1286471694588541561,507,3),
     (1929707541882812205,508,7),(1447280656412108879,510,3),(2170920984618163278,511,7),(1628190738463622458,513,3),
     (1221143053847716548,515,17),(1831714580771574753,516,5),(1373785935578681034,518,5),(2060678903368021321,519,3),
     (1545509177526015835,521,3),(1159131883144511667,523,5),(1738697824716767208,524,5),(1304023368537575379,526,5),
     (1956035052806362993,527,3),(1467026289604772109,529,5),(2200539434407158090,530,13),(1650404575805367908,532,3),
     (1237803431854025612,534,3),(1856705147781038293,535,3),(1392528860835778414,537,3),(2088793291253667525,538,11),
     (1566594968440250565,540,11)]
    (by decide +kernel) lo3_352

set_option maxRecDepth 30000 in
private theorem lo3_402 : 1207225134176165324*2^581+1 ≤ T 3 402 :=
  long_bound
    [(1174946226330187815,542,11),(1762419339495281487,543,5),(1321814504621460354,545,5),(1982721756932190344,546,3),
     (1487041317699142713,548,5),(2230561976548714003,549,3),(1672921482411535363,551,3),(1254691111808651040,553,17),
     (1882036667712976352,554,3),(1411527500784732219,556,13),(2117291251177098034,557,3),(1587968438382823470,559,7),
     (1190976328787117514,561,5),(1786464493180675749,562,5),(1339848369885506499,564,13),(2009772554828259747,565,7),
     (1507329416121194602,567,3),(2260994124181791614,568,3),(1695745593136343679,570,5),(1271809194852257628,572,5),
     (1907713792278386272,573,3),(1430785344208789612,575,3),(2146178016313184286,576,5),(1609633512234887697,578,5),
     (1207225134176165324,580,3)]
    (by decide +kernel) lo3_377

set_option maxRecDepth 30000 in
private theorem lo3_427 : 1860586244621589423*2^620+1 ≤ T 3 427 :=
  long_bound
    [(1810837701264247773,581,5),(1358128275948185760,583,7),(2037192413922278463,584,5),(1527894310441708815,586,7),
     (2291841465662562636,587,5),(1718881099246921894,589,3),(1289160824435191087,591,3),(1933741236652786190,592,3),
     (1450305927489589430,594,3),(2175458891234384125,595,3),(1631594168425788012,597,11),(1223695626319340926,599,3),
     (1835543439479011110,600,7),(1376657579609258199,602,5),(2064986369413886991,603,5),(1548739777060415203,605,3),
     (1161554832795311325,607,19),(1742332249192966698,608,5),(1306749186894725004,610,5),(1960123780342086877,611,3),
     (1470092835256565025,613,17),(2205139252884847484,614,3),(1653854439663635535,616,7),(1240390829747726375,618,3),
     (1860586244621589423,619,7)]
    (by decide +kernel) lo3_402

set_option maxRecDepth 30000 in
private theorem lo3_452 : 1433776134903558532*2^660+1 ≤ T 3 452 :=
  long_bound
    [(1395439683466192027,621,3),(2093159525199287930,622,3),(1569869643899465435,624,3),(1177402232924599007,626,3),
     (1766103349386898300,627,3),(1324577512040173473,629,5),(1986866268060260147,630,3),(1490149701045195036,632,5),
     (2235224551567792554,633,5),(1676418413675844210,635,19),(1257313810256882409,637,5),(1885970715385323507,638,5),
     (1414478036538992334,640,11),(2121717054808487803,641,3),(1591287791106365086,643,3),(1193465843329773813,645,5),
     (1790198764994660259,646,5),(1342649073745994868,648,5),(2013973610618991967,649,3),(1510480207964243901,651,5),
     (2265720311946365441,652,3),(1699290233959773992,654,3),(1274467675469830329,656,7),(1911701513204745493,657,3),
     (1433776134903558532,659,3)]
    (by decide +kernel) lo3_427

set_option maxRecDepth 30000 in
private theorem lo3_477 : 2209748686427686166*2^699+1 ≤ T 3 477 :=
  long_bound
    [(2150664202355337396,660,5),(1612998151766502606,662,19),(1209748613824876931,664,3),(1814622920737315347,665,13),
     (1360967190552986307,667,5),(2041450785829479455,668,3),(1531088089372109430,670,7),(2296632134058164133,671,13),
     (1722474100543623084,673,5),(1291855575407716807,675,3),(1937783363111574596,676,3),(1453337522333680814,678,3),
     (2180006283500521177,679,3),(1635004712625390805,681,3),(1226253534469043098,683,3),(1839380301703564128,684,5),
     (1379535226277672994,686,5),(2069302839416509260,687,11),(1551977129562381193,689,3),(1163982847171785675,691,13),
     (1745974270757678250,692,7),(1309480703068258659,694,5),(1964221054602387967,695,3),(1473165790951790908,697,3),
     (2209748686427686166,698,3)]
    (by decide +kernel) lo3_452

set_option maxRecDepth 30000 in
private theorem lo3_502 : 1702842284195685152*2^739+1 ≤ T 3 502 :=
  long_bound
    [(1657311514820764371,700,5),(1242983636115572990,702,3),(1864475454173359395,703,7),(1398356590630019374,705,3),
     (2097534885945028776,706,7),(1573151164458771581,708,3),(1179863373344078664,710,5),(1769795060016117420,711,7),
     (1327346295012087925,713,3),(1991019442518131831,714,3),(1493264581888597533,716,5),(2239896872832896085,717,11),
     (1679922654624671707,719,3),(1259941990968503440,721,3),(1889912986452755099,722,3),(1417434739839565751,724,3),
     (2126152109759348137,725,3),(1594614082319510757,727,5),(1195960561739632557,729,7),(1793940842609448326,730,3),
     (1345455631957085754,732,17),(2018183447935628493,733,5),(1513637585951720761,735,3),(2270456378927581049,736,3),
     (1702842284195685152,738,3)]
    (by decide +kernel) lo3_477

set_option maxRecDepth 30000 in
private theorem lo3_527 : 1312217928968400015*2^779+1 ≤ T 3 527 :=
  long_bound
    [(1277131713146763255,740,7),(1915697569720144840,741,3),(1436773177290108087,743,5),(2155159765935161586,744,5),
     (1616369824451370935,746,3),(1212277368338527473,748,5),(1818416052507791199,749,5),(1363812039380843362,751,3),
     (2045718059071264866,752,5),(1534288544303448600,754,17),(2301432816455172676,755,3),(1726074612341379058,757,3),
     (1294555959256034286,759,5),(1941833938884050841,760,5),(1456375454163038109,762,5),(2184563181244556238,763,17),
     (1638422385933416844,765,5),(1228816789450062627,767,5),(1843225184175093588,768,5),(1382418888131319941,770,3),
     (2073628332196979571,771,5),(1555221249147734505,773,13),(1166415936860800878,775,13),(1749623905291201010,776,3),
     (1312217928968400015,778,11)]
    (by decide +kernel) lo3_502

set_option maxRecDepth 30000 in
private theorem lo3_552 : 2022402085134316909*2^818+1 ≤ T 3 552 :=
  long_bound
    [(1968326893452599587,779,3),(1476245170089449523,781,5),(2214367755134174187,782,5),(1660775816350630226,784,3),
     (1245581862262972659,786,5),(1868372793394458757,787,3),(1401279595045843924,789,3),(2101919392568765711,790,3),
     (1576439544426574274,792,3),(1182329658319930239,794,5),(1773494487479895006,795,5),(1330120865609921094,797,5),
     (1995181298414880746,798,3),(1496385973811160251,800,3),(2244578960716739982,801,7),(1683434220537554221,803,3),
     (1262575665403165435,805,3),(1893863498104747715,806,3),(1420397623578560760,808,11),(2130596435367840960,809,7),
     (1597947326525880417,811,5),(1198460494894410147,813,7),(1797690742341615215,814,3),(1348268056756211406,816,5),
     (2022402085134316909,817,3)]
    (by decide +kernel) lo3_527

set_option maxRecDepth 30000 in
private theorem lo3_577 : 1558472149961809075*2^858+1 ≤ T 3 577 :=
  long_bound
    [(1516801563850737336,819,5),(2275202345776105265,820,3),(1706401759332078402,822,5),(1279801319499058793,824,3),
     (1919701979248587924,825,5),(1439776484436440902,827,3),(2159664726654660605,828,3),(1619748544990995431,830,3),
     (1214811408743246174,832,3),(1822217113114869117,833,11),(1366662834836151775,835,3),(2049994252254227549,836,3),
     (1537495689190670660,838,3),(1153121766893002961,840,3),(1729682650339503999,841,5),(1297261987754627553,843,7),
     (1945892981631941040,844,11),(1459419736223955776,846,3),(2189129604335932792,847,3),(1641847203251949448,849,3),
     (1231385402438961225,851,11),(1847078103658441611,852,5),(1385308577743831076,854,3),(2077962866615745996,855,5),
     (1558472149961809075,857,3)]
    (by decide +kernel) lo3_552

set_option maxRecDepth 30000 in
private theorem lo3_602 : 1200965653694563297*2^898+1 ≤ T 3 602 :=
  long_bound
    [(1168854112471356657,859,5),(1753281168707034968,860,3),(1314960876530276189,862,3),(1972441314795413950,863,3),
     (1479330986096560360,865,3),(2218996479144840419,866,3),(1664247359358630026,868,3),(1248185519518972077,870,5),
     (1872278279278456615,871,3),(1404208709458842448,873,3),(2106313064188262922,874,5),(1579734798141196949,876,3),
     (1184801098605897087,878,5),(1777201647908845456,879,3),(1332901235931633943,881,3),(1999351853897450882,882,3),
     (1499513890423087640,884,3),(2249270835634631052,885,7),(1686953126725973176,887,3),(1265214845044479739,889,3),
     (1897822267566719091,890,17),(1423366700675039220,892,19),(2135050051012558804,893,3),(1601287538259418855,895,3),
     (1200965653694563297,897,3)]
    (by decide +kernel) lo3_577

set_option maxRecDepth 30000 in
private theorem lo3_627 : 1850939076953484083*2^937+1 ≤ T 3 627 :=
  long_bound
    [(1801448480541844499,898,3),(1351086360406383239,900,3),(2026629540609574635,901,17),(1519972155457180821,903,5),
     (2279958233185771209,904,7),(1709968674889328322,906,5),(1282476506166996089,908,3),(1923714759250493917,909,3),
     (1442786069437869916,911,3),(2164179104156804721,912,5),(1623134328117603512,914,3),(1217350746088202336,916,3),
     (1826026119132303457,917,3),(1369519589349227091,919,5),(2054279384023840214,920,3),(1540709538017880077,922,3),
     (1155532153513409763,924,5),(1733298230270114637,925,7),(1299973672702585858,927,3),(1949960509053877931,928,3),
     (1462470381790408176,930,11),(2193705572685612006,931,5),(1645279179514208887,933,3),(1233959384635656088,935,3),
     (1850939076953484083,936,3)]
    (by decide +kernel) lo3_602

set_option maxRecDepth 30000 in
private theorem lo3_652 : 1426341984075062334*2^977+1 ≤ T 3 652 :=
  long_bound
    [(1388204307715113054,938,5),(2082306461572669182,939,5),(1561729846179501757,941,3),(1171297384634626180,943,3),
     (1756946076951939198,944,5),(1317709557713954349,946,5),(1976564336570931321,947,5),(1482423252428198235,949,7),
     (2223634878642296667,950,5),(1667726158981722345,952,13),(1250794619236291497,954,5),(1876191928854436878,955,11),
     (1407143946640827597,957,7),(2110715919961241289,958,5),(1583036939970930590,960,3),(1187277704978197796,962,3),
     (1780916557467296646,963,5),(1335687418100472049,965,3),(2003531127150707970,966,13),(1502648345363030976,968,5),
     (2253972518044544869,969,3),(1690479388533408490,971,3),(1267859541400055647,973,3),(1901789312100083126,974,3),
     (1426341984075062334,976,19)]
    (by decide +kernel) lo3_627

set_option maxRecDepth 30000 in
private theorem lo3_677 : 2198291106246181146*2^1016+1 ≤ T 3 677 :=
  long_bound
    [(2139512976112592998,977,3),(1604634732084444286,979,3),(1203476049063333045,981,17),(1805214073594999040,982,3),
     (1353910555196248151,984,3),(2030865832794372088,985,3),(1523149374595778770,987,3),(2284724061893667576,988,5),
     (1713543046420250387,990,3),(1285157284815187460,992,3),(1927735927222781055,993,7),(1445801945417084928,995,11),
     (2168702918125627230,996,11),(1626527188594220195,998,3),(1219895391445664958,1000,5),(1829843087168497378,1001,3),
     (1372382315376372780,1003,7),(2058573473064558920,1004,3),(1543930104798418730,1006,3),(1157947578598812744,1008,7),
     (1736921367898218867,1009,7),(1302691025923663356,1011,5),(1954036538885494758,1012,5),(1465527404164120955,1014,3),
     (2198291106246181146,1015,5)]
    (by decide +kernel) lo3_652

set_option maxRecDepth 30000 in
private theorem lo3_702 : 1694013021335408722*2^1056+1 ≤ T 3 702 :=
  long_bound
    [(1648718329684635670,1017,3),(1236538747263476466,1019,5),(1854808120895214696,1020,5),(1391106090671410982,1022,3),
     (2086659136007116410,1023,13),(1564994352005337235,1025,3),(1173745764004002853,1027,3),(1760618646006003858,1028,5),
     (1320463984504502855,1030,3),(1980695976756754260,1031,11),(1485521982567565000,1033,3),(2228282973851346972,1034,5),
     (1671212230388510180,1036,3),(1253409172791382482,1038,5),(1880113759187073601,1039,3),(1410085319390305150,1041,3),
     (2115127979085457647,1042,5),(1586345984314092720,1044,11),(1189759488235568976,1046,7),(1784639232353353243,1047,3),
     (1338479424265014847,1049,3),(2007719136397522167,1050,5),(1505789352298141533,1052,5),(2258684028447211969,1053,3),
     (1694013021335408722,1055,3)]
    (by decide +kernel) lo3_677

set_option maxRecDepth 30000 in
private theorem lo3_727 : 1305414059266333392*2^1096+1 ≤ T 3 727 :=
  long_bound
    [(1270509766001555932,1057,3),(1905764649002333016,1058,7),(1429323486751749653,1060,3),(2143985230127623969,1061,3),
     (1607988922595717326,1063,3),(1205991691946787627,1065,11),(1808987537920181382,1066,5),(1356740653440134858,1068,3),
     (2035110980160202083,1069,5),(1526333235120150741,1071,5),(2289499852680225353,1072,3),(1717124889510168671,1074,3),
     (1287843667132626095,1076,3),(1931765500698937615,1077,3),(1448824125524202561,1079,5),(2173236188286303426,1080,5),
     (1629927141214727475,1082,17),(1222445355911045468,1084,3),(1833668033866567845,1085,7),(1375251025399925061,1087,5),
     (2062876538099887155,1088,7),(1547157403574915106,1090,29),(1160368052681185908,1092,5),(1740552079021778535,1093,17),
     (1305414059266333392,1095,5)]
    (by decide +kernel) lo3_702

set_option maxRecDepth 30000 in
private theorem lo3_752 : 2011915899898858347*2^1135+1 ≤ T 3 752 :=
  long_bound
    [(1958121088899498263,1096,3),(1468590816674623601,1098,3),(2202886225011935106,1099,5),(1652164668758950180,1101,3),
     (1239123501569212236,1103,5),(1858685252353818135,1104,7),(1394013939265363119,1106,5),(2091020908898044536,1107,5),
     (1568265681673532142,1109,29),(1176199261255148203,1111,3),(1764298891882722224,1112,3),(1323224168912041314,1114,5),
     (1984836253368061615,1115,3),(1488627190026045937,1117,3),(2232940785039068072,1118,3),(1674705588779300823,1120,5),
     (1256029191584475561,1122,7),(1884043787376713290,1123,3),(1413032840532534823,1125,3),(2119549260798800852,1126,3),
     (1589661945599100359,1128,3),(1192246459199325099,1130,5),(1788369688798987351,1131,3),(1341277266599239648,1133,3),
     (2011915899898858347,1134,5)]
    (by decide +kernel) lo3_727

set_option maxRecDepth 30000 in
private theorem lo3_777 : 1550391448419353177*2^1175+1 ≤ T 3 777 :=
  long_bound
    [(1508936924924143680,1136,13),(2263405387386215428,1137,3),(1697554040539661515,1139,3),(1273165530404745639,1141,5),
     (1909748295607118444,1142,3),(1432311221705337224,1144,3),(2148466832558005260,1145,29),(1611350124418503667,1147,3),
     (1208512593313876627,1149,3),(1812768889970814689,1150,3),(1359576667478110739,1152,3),(2039365001217165784,1153,3),
     (1529523750912874057,1155,3),(2294285626369310469,1156,13),(1720714219776981545,1158,3),(1290535664832735441,1160,5),
     (1935803497249102980,1161,7),(1451852622936827232,1163,5),(2177778934405238600,1164,3),(1633334200803928946,1166,3),
     (1225000650602946189,1168,13),(1837500975904419064,1169,3),(1378125731928314127,1171,5),(2067188597892471155,1172,3),
     (1550391448419353177,1174,3)]
    (by decide +kernel) lo3_752

set_option maxRecDepth 30000 in
private theorem lo3_802 : 1194738628713408755*2^1215+1 ≤ T 3 802 :=
  long_bound
    [(1162793586314514698,1176,3),(1744190379471772017,1177,17),(1308142784603828622,1179,5),(1962214176905742669,1180,11),
     (1471660632679306430,1182,3),(2207490949018959015,1183,17),(1655618211764218899,1185,5),(1241713658823164023,1187,3),
     (1862570488234745874,1188,11),(1396927866176059166,1190,3),(2095391799264088561,1191,3),(1571543849448066334,1193,3),
     (1178657887086049657,1195,3),(1767986830629073790,1196,3),(1325990122971805337,1198,3),(1988985184457707608,1199,7),
     (1491738888343279974,1201,5),(2237608332514919640,1202,17),(1678206249386189610,1204,7),(1258654687039642020,1206,7),
     (1887982030559462121,1207,5),(1415986522919596432,1209,3),(2123979784379393756,1210,3),(1592984838284545299,1212,7),
     (1194738628713408755,1214,3)]
    (by decide +kernel) lo3_777

set_option maxRecDepth 30000 in
private theorem lo3_827 : 1841341929994842667*2^1254+1 ≤ T 3 827 :=
  long_bound
    [(1792107943070112655,1215,3),(1344080957302584210,1217,11),(2016121435953876026,1218,3),(1512091076965406963,1220,3),
     (2268136615448109757,1221,3),(1701102461586082116,1223,5),(1275826846189561492,1225,3),(1913740269284341137,1226,5),
     (1435305201963255678,1228,5),(2152957802944883425,1229,3),(1614718352208662422,1231,3),(1211038764156496300,1233,3),
     (1816558146234743474,1234,3),(1362418609676057375,1236,3),(2043627914514086037,1237,7),(1532720935885564482,1239,5),
     (2299081403828346206,1240,3),(1724311052871259316,1242,3),(1293233289653443553,1244,3),(1939849934480165118,1245,5),
     (1454887450860123612,1247,5),(2182331176290185348,1248,3),(1636748382217638912,1250,5),(1227561286663228590,1252,7),
     (1841341929994842667,1253,3)]
    (by decide +kernel) lo3_802

set_option maxRecDepth 30000 in
private theorem lo3_852 : 1418946379430426667*2^1294+1 ≤ T 3 852 :=
  long_bound
    [(1381006447496131333,1255,3),(2071509671244196523,1256,3),(1553632253433147114,1258,5),(1165224190074860183,1260,3),
     (1747836285112289910,1261,11),(1310877213834217341,1263,5),(1966315820751325794,1264,41),(1474736865563494271,1266,3),
     (2212105298345241268,1267,3),(1659078973758930600,1269,7),(1244309230319197147,1271,3),(1866463845478795071,1272,5),
     (1399847884109096166,1274,13),(2099771826163644081,1275,5),(1574828869622732403,1277,5),(1181121652217048511,1279,5),
     (1771682478325572540,1280,19),(1328761858744179021,1282,7),(1993142788116268405,1283,3),(1494857091087200904,1285,5),
     (2242285636630800917,1286,3),(1681714227473099591,1288,3),(1261285670604824640,1290,7),(1891928505907236780,1291,7),
     (1418946379430426667,1293,7)]
    (by decide +kernel) lo3_827

set_option maxRecDepth 30000 in
private theorem lo3_877 : 2186892933790253553*2^1333+1 ≤ T 3 877 :=
  long_bound
    [(2128419569145639270,1294,7),(1596314676859228884,1296,11),(1197236007644421507,1298,5),(1795854011466631776,1299,5),
     (1346890508599973149,1301,3),(2020335762899959262,1302,3),(1515251822174968950,1304,7),(2272877733262453414,1305,3),
     (1704658299946839778,1307,3),(1278493724960129458,1309,3),(1917740587440193959,1310,5),(1438305440580145274,1312,3),
     (2157458160870216372,1313,13),(1618093620652661737,1315,3),(1213570215489495757,1317,3),(1820355323234243384,1318,3),
     (1365266492425681986,1320,5),(2047899738638522449,1321,3),(1535924803978891821,1323,5),(2303887205968337321,1324,3),
     (1727915404476252641,1326,3),(1295936553357189279,1328,7),(1943904830035782585,1329,7),(1457928622526836213,1331,3),
     (2186892933790253553,1332,5)]
    (by decide +kernel) lo3_852

set_option maxRecDepth 30000 in
private theorem lo3_902 : 1685229538335854840*2^1373+1 ≤ T 3 902 :=
  long_bound
    [(1640169700342689621,1334,11),(1230127275257016705,1336,11),(1845190912885523934,1337,5),(1383893184664142427,1339,5),
     (2075839776996213525,1340,29),(1556879832747159479,1342,3),(1167659874560369189,1344,3),(1751489811840552463,1345,3),
     (1313617358880414231,1347,5),(1970426038320620784,1348,7),(1477819528740465434,1350,3),(2216729293110697420,1351,3),
     (1662546969833023050,1353,17),(1246910227374767287,1355,3),(1870365341062150853,1356,3),(1402774005796612871,1358,3),
     (2104161008694919137,1359,5),(1578120756521189013,1361,5),(1183590567390891466,1363,3),(1775385851086336374,1364,7),
     (1331539388314751706,1366,13),(1997309082472126483,1367,3),(1497981811854093745,1369,3),(2246972717781140091,1370,11),
     (1685229538335854840,1372,3)]
    (by decide +kernel) lo3_877

set_option maxRecDepth 30000 in
private theorem lo3_927 : 1298645467731005865*2^1413+1 ≤ T 3 927 :=
  long_bound
    [(1263922153751890712,1374,3),(1895883230627832526,1375,3),(1421912422970874078,1377,5),(2132868634456311026,1378,3),
     (1599651475842232545,1380,13),(1199738606881674225,1382,7),(1799607910322511297,1383,5),(1349705932741883343,1385,5),
     (2024558899112823947,1386,3),(1518419174334617433,1388,5),(2277628761501926070,1389,11),(1708221571126444326,1391,5),
     (1281166178344833025,1393,3),(1921749267517248282,1394,5),(1441311950637934778,1396,3),(2161967925956902135,1397,3),
     (1621475944467676425,1399,11),(1216106958350757033,1401,5),(1824160437526133352,1402,5),(1368120328144599864,1404,7),
     (2052180492216899722,1405,3),(1539135369162674611,1407,3),(1154351526872005914,1409,5),(1731527290308008624,1410,3),
     (1298645467731005865,1412,7)]
    (by decide +kernel) lo3_902

set_option maxRecDepth 30000 in
private theorem lo3_952 : 2001484085691573735*2^1452+1 ≤ T 3 952 :=
  long_bound
    [(1947968201596508755,1413,3),(1460976151197380448,1415,13),(2191464226796070309,1416,7),(1643598170097052109,1418,3),
     (1232698627572788610,1420,7),(1849047941359182580,1421,3),(1386785956019386812,1423,5),(2080178934029079219,1424,11),
     (1560134200521808514,1426,3),(1170100650391355586,1428,5),(1755150975587033038,1429,3),(1316363231690274555,1431,11),
     (1974544847535411813,1432,5),(1480908635651558834,1434,3),(2221362953477338183,1435,3),(1666022215108003410,1437,11),
     (1249516661331002220,1439,7),(1874274991996503191,1440,3),(1405706243997376902,1442,5),(2108559365996064333,1443,7),
     (1581419524497048175,1445,3),(1186064643372786003,1447,7),(1779096965059178798,1448,3),(1334322723794382752,1450,3),
     (2001484085691573735,1451,11)]
    (by decide +kernel) lo3_927

set_option maxRecDepth 30000 in
private theorem lo3_977 : 1542352645435939776*2^1492+1 ≤ T 3 977 :=
  long_bound
    [(1501113064268678848,1453,3),(2251669596403017899,1454,3),(1688752197302263178,1456,3),(1266564147976695990,1458,7),
     (1899846221965043685,1459,7),(1424884666473781650,1461,11),(2137326999710671769,1462,3),(1602995249783003490,1464,7),
     (1202246437337252546,1466,3),(1803369656005875802,1467,3),(1352527242004406344,1469,3),(2028790863006609335,1470,3),
     (1521593147254956888,1472,5),(2282389720882435327,1473,3),(1711792290661825893,1475,13),(1283844217996366908,1477,5),
     (1925766326994550199,1478,3),(1444324745245912340,1480,3),(2166487117868867995,1481,3),(1624865338401650880,1483,7),
     (1218649003801237848,1485,5),(1827973505701856535,1486,7),(1370980129276391850,1488,7),(2056470193914587679,1489,5),
     (1542352645435939776,1491,5)]
    (by decide +kernel) lo3_952

set_option maxRecDepth 30000 in
private theorem lo3_1002 : 1188543890950440018*2^1532+1 ≤ T 3 1002 :=
  long_bound
    [(1156764484076954658,1493,5),(1735146726115431621,1494,7),(1301360044586573219,1496,3),(1952040066879859395,1497,17),
     (1464030050159894176,1499,3),(2196045075239840460,1500,7),(1647033806429880179,1502,3),(1235275354822409954,1504,3),
     (1852913032233614737,1505,3),(1389684774175210162,1507,3),(2084527161262813019,1508,3),(1563395370947109176,1510,3),
     (1172546528210331360,1512,7),(1758819792315496822,1513,3),(1319114844236621728,1515,3),(1978672266354932354,1516,3),
     (1484004199766198627,1518,3),(2226006299649297927,1519,5),(1669504724736973383,1521,5),(1252128543552728718,1523,7),
     (1878192815329092275,1524,3),(1408644611496818174,1526,3),(2112966917245227198,1527,7),(1584725187933920040,1529,13),
     (1188543890950440018,1531,7)]
    (by decide +kernel) lo3_977

set_option maxRecDepth 30000 in
private theorem lo3_1027 : 1831794544387528809*2^1571+1 ≤ T 3 1027 :=
  long_bound
    [(1782815836425659264,1532,3),(1337111877319243952,1534,3),(2005667815978864746,1535,5),(1504250861984148433,1537,3),
     (2256376292976221927,1538,3),(1692282219732166373,1540,3),(1269211664799124647,1542,5),(1903817497198686546,1543,5),
     (1427863122899014794,1545,5),(2141794684348521734,1546,3),(1606346013261391194,1548,7),(1204759509946042754,1550,3),
     (1807139264919064068,1551,7),(1355354448689297455,1553,3),(2033031673033945287,1554,5),(1524773754775458681,1556,5),
     (2287160632163187390,1557,7),(1715370474122390230,1559,3),(1286527855591792530,1561,7),(1929791783387688447,1562,5),
     (1447343837540765516,1564,3),(2171015756311147975,1565,3),(1628261817233360296,1567,3),(1221196362925019209,1569,3),
     (1831794544387528809,1570,5)]
    (by decide +kernel) lo3_1002

set_option maxRecDepth 30000 in
private theorem lo3_1052 : 1411589121107109845*2^1611+1 ≤ T 3 1052 :=
  long_bound
    [(1373845908290646018,1572,5),(2060768862435968943,1573,5),(1545576646826976555,1575,7),(1159182485120232043,1577,3),
     (1738773727680346595,1578,3),(1304080295760259524,1580,19),(1956120443640387583,1581,3),(1467090332730290392,1583,3),
     (2200635499095435563,1584,3),(1650476624321576315,1586,3),(1237857468241181991,1588,5),(1856786202361772838,1589,5),
     (1392589651771329451,1591,3),(2088884477656993683,1592,5),(1566663358242744819,1594,5),(1174997518682058216,1596,5),
     (1762496278023086958,1597,5),(1321872208517315167,1599,3),(1982808312775971578,1600,3),(1487106234581978484,1602,5),
     (2230659351872967235,1603,3),(1672994513904724704,1605,5),(1254745885428542551,1607,3),(1882118828142813728,1608,3),
     (1411589121107109845,1610,3)]
    (by decide +kernel) lo3_1027

set_option maxRecDepth 30000 in
private theorem lo3_1077 : 2175553861029947077*2^1650+1 ≤ T 3 1077 :=
  long_bound
    [(2117383681660664626,1611,3),(1588037761245498319,1613,3),(1191028320934122982,1615,3),(1786542481401182771,1616,3),
     (1339906861050886950,1618,7),(2009860291576330111,1619,3),(1507395218682247413,1621,5),(2261092828023369942,1622,5),
     (1695819621017527224,1624,11),(1271864715763144587,1626,5),(1907797073644716856,1627,3),(1430847805233536913,1629,5),
     (2146271707850304485,1630,3),(1609703780887728114,1632,7),(1207277835665795526,1634,11),(1810916753498691697,1635,3),
     (1358187565124018319,1637,5),(2037281347686027189,1638,5),(1527961010764519629,1640,7),(2291941516146778399,1641,3),
     (1718956137110083287,1643,5),(1289217102832562152,1645,3),(1933825654248842954,1646,3),(1450369240686631680,1648,13),
     (2175553861029947077,1649,3)]
    (by decide +kernel) lo3_1052

set_option maxRecDepth 30000 in
private theorem lo3_1102 : 1676491597827764184*2^1690+1 ≤ T 3 1102 :=
  long_bound
    [(1631665395772459483,1651,3),(1223749046829343644,1653,5),(1835623570244015327,1654,3),(1376717677683010964,1656,3),
     (2065076516524516372,1657,3),(1548807387393386763,1659,7),(1161605540545039635,1661,13),(1742408310817559291,1662,3),
     (1306806233113169360,1664,3),(1960209349669754022,1665,41),(1470157012252313868,1667,17),(2205235518378467294,1668,3),
     (1653926638783849760,1670,3),(1240444979087887134,1672,13),(1860667468631830195,1673,3),(1395500601473872006,1675,3),
     (2093250902210807729,1676,3),(1569938176658105526,1678,13),(1177453632493576250,1680,3),(1766180448740362995,1681,7),
     (1324635336555271455,1683,7),(1986953004832906440,1684,7),(1490214753624679439,1686,3),(2235322130437019058,1687,7),
     (1676491597827764184,1689,5)]
    (by decide +kernel) lo3_1077

set_option maxRecDepth 30000 in
private theorem lo3_1127 : 1291911971444596959*2^1730+1 ≤ T 3 1127 :=
  long_bound
    [(1257368698370822847,1691,5),(1886053047556233933,1692,5),(1414539785667174896,1694,3),(2121809678500762107,1695,5),
     (1591357258875571350,1697,7),(1193517944156678451,1699,5),(1790276916235017606,1700,5),(1342707687176263122,1702,5),
     (2014061530764394672,1703,3),(1510546148073295203,1705,5),(2265819222109942670,1706,3),(1699364416582456845,1708,7),
     (1274523312436842564,1710,5),(1911784968655263811,1711,3),(1433838726491446884,1713,5),(2150758089737168556,1714,7),
     (1613068567302875958,1716,5),(1209801425477156921,1718,3),(1814702138215734282,1719,5),(1361026603661799343,1721,3),
     (2041539905492698034,1722,3),(1531154929119523250,1724,3),(2296732393679283993,1725,5),(1722549295259462983,1727,3),
     (1291911971444596959,1729,5)]
    (by decide +kernel) lo3_1102

set_option maxRecDepth 30000 in
private theorem lo3_1152 : 1991106360597856436*2^1769+1 ≤ T 3 1152 :=
  long_bound
    [(1937867957166895206,1730,7),(1453400967875170889,1732,3),(2180101451812756302,1733,7),(1635076088859567103,1735,3),
     (1226307066644674974,1737,5),(1839460599967011842,1738,3),(1379595449975258880,1740,17),(2069393174962886409,1741,5),
     (1552044881222164603,1743,3),(1164033660916621983,1745,5),(1746050491374932507,1746,3),(1309537868531199248,1748,3),
     (1964306802796798207,1749,3),(1473230102097598626,1751,5),(2209845153146397818,1752,3),(1657383864859797117,1754,5),
     (1243037898644847360,1756,13),(1864556847967270864,1757,3),(1398417635975452645,1759,3),(2097626453963178516,1760,5),
     (1573219840472381837,1762,3),(1179914880354285836,1764,3),(1769872320531428235,1765,7),(1327404240398570965,1767,3),
     (1991106360597856436,1768,3)]
    (by decide +kernel) lo3_1127

set_option maxRecDepth 30000 in
private theorem lo3_1177 : 1534355523766908389*2^1809+1 ≤ T 3 1177 :=
  long_bound
    [(1493329770448389542,1770,3),(2239994655672584208,1771,13),(1679995991754437988,1773,5),(1259996993815827061,1775,3),
     (1889995490723740409,1776,3),(1417496618042805260,1778,3),(2126244927064207650,1779,7),(1594683695298154864,1781,3),
     (1196012771473615738,1783,3),(1794019157210423438,1784,3),(1345514367907814951,1786,3),(2018271551861721391,1787,3),
     (1513703663896290379,1789,3),(2270555495844435432,1790,5),(1702916621883326165,1792,3),(1277187466412494289,1794,3),
     (1915781199618741067,1795,3),(1436835899714055010,1797,3),(2155253849571080294,1798,3),(1616440387178309669,1800,3),
     (1212330290383731816,1802,13),(1818495435575597043,1803,7),(1363871576681697442,1805,3),(2045807365022545682,1806,3),
     (1534355523766908389,1808,3)]
    (by decide +kernel) lo3_1152

set_option maxRecDepth 30000 in
theorem lo3_1202 : 1182381272995945805*2^1849+1 ≤ T 3 1202 :=
  long_bound
    [(2301533285650362094,1809,3),(1726149964237771206,1811,5),(1294612473178327992,1813,7),(1941918709767491231,1814,3),
     (1456439032325616000,1816,7),(2184658548488423578,1817,3),(1638493911366317608,1819,3),(1228870433524737985,1821,3),
     (1843305650287106699,1822,3),(1382479237715327840,1824,3),(2073718856572991695,1825,3),(1555289142429742678,1827,3),
     (1166466856822305133,1829,3),(1749700285233457314,1830,5),(1312275213925092770,1832,3),(1968412820887638915,1833,7),
     (1476309615665729085,1835,13),(2214464423498591364,1836,7),(1660848317623939755,1838,11),(1245636238217954121,1840,5),
     (1868454357326929242,1841,17),(1401340767995196388,1843,3),(2102011151992794465,1844,11),(1576508363994595772,1846,3),
     (1182381272995945805,1848,3)]
    (by decide +kernel) lo3_1177

end A229609_R3_H1

theorem OMA.solution : OMA.R_oeis_a229609_R2_H1_R1_H4_R1.H1 :=
  A229609_R3_H1.lo3_1202
