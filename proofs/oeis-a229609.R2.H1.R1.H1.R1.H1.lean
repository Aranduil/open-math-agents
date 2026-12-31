import OMAReductions.R_oeis_a229609_R2_H1_R1_H1_R1

namespace A229609_R0_H1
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
private def p127 := small 127
private def p137 := small 137
private def p139 := small 139
private def p149 := small 149
private def p151 := small 151
private def p157 := small 157
private def p163 := small 163
private def p173 := small 173
private def p179 := small 179
private def p181 := small 181
private def p191 := small 191
private def p193 := small 193
private def p199 := small 199
private def p211 := small 211
private def p223 := small 223
private def p227 := small 227
private def p229 := small 229
private def p233 := small 233
private def p239 := small 239
private def p241 := small 241
private def p251 := small 251
private def p269 := small 269
private def p271 := small 271
private def p277 := small 277
private def p281 := small 281
private def p283 := small 283
private def p293 := small 293
private def p307 := small 307
private def p311 := small 311
private def p313 := small 313
private def p317 := small 317
private def p331 := small 331
private def p337 := small 337
private def p347 := small 347
private def p349 := small 349
private def p373 := small 373
private def p383 := small 383
private def p389 := small 389
private def p397 := small 397
private def p409 := small 409
private def p433 := small 433
private def p439 := small 439
private def p443 := small 443
private def p449 := small 449
private def p461 := small 461
private def p463 := small 463
private def p487 := small 487
private def p499 := small 499
private def p503 := small 503
private def p509 := small 509
private def p521 := small 521
private def p523 := small 523
private def p541 := small 541
private def p557 := small 557
private def p587 := small 587
private def p593 := small 593
private def p599 := small 599
private def p607 := small 607
private def p619 := small 619
private def p631 := small 631
private def p653 := small 653
private def p659 := small 659
private def p677 := small 677
private def p683 := small 683
private def p701 := small 701
private def p709 := small 709
private def p751 := small 751
private def p809 := small 809
private def p811 := small 811
private def p821 := small 821
private def p823 := small 823
private def p853 := small 853
private def p911 := small 911
private def p919 := small 919
private def p947 := small 947
private def p953 := small 953
private def p971 := small 971
private def p991 := small 991
private def p1019 := certified 1019 2 [(p2, 1), (p509, 1)]
private def p1021 := certified 1021 10 [(p2, 2), (p3, 1), (p5, 1), (p17, 1)]
private def p1031 := certified 1031 14 [(p2, 1), (p5, 1), (p103, 1)]
private def p1033 := certified 1033 5 [(p2, 3), (p3, 1), (p43, 1)]
private def p1039 := certified 1039 3 [(p2, 1), (p3, 1), (p173, 1)]
private def p1063 := certified 1063 3 [(p2, 1), (p3, 2), (p59, 1)]
private def p1181 := certified 1181 7 [(p2, 2), (p5, 1), (p59, 1)]
private def p1187 := certified 1187 2 [(p2, 1), (p593, 1)]
private def p1193 := certified 1193 3 [(p2, 3), (p149, 1)]
private def p1249 := certified 1249 7 [(p2, 5), (p3, 1), (p13, 1)]
private def p1289 := certified 1289 6 [(p2, 3), (p7, 1), (p23, 1)]
private def p1307 := certified 1307 2 [(p2, 1), (p653, 1)]
private def p1319 := certified 1319 13 [(p2, 1), (p659, 1)]
private def p1409 := certified 1409 3 [(p2, 7), (p11, 1)]
private def p1423 := certified 1423 3 [(p2, 1), (p3, 2), (p79, 1)]
private def p1427 := certified 1427 2 [(p2, 1), (p23, 1), (p31, 1)]
private def p1451 := certified 1451 2 [(p2, 1), (p5, 2), (p29, 1)]
private def p1483 := certified 1483 2 [(p2, 1), (p3, 1), (p13, 1), (p19, 1)]
private def p1627 := certified 1627 3 [(p2, 1), (p3, 1), (p271, 1)]
private def p1657 := certified 1657 11 [(p2, 3), (p3, 2), (p23, 1)]
private def p1667 := certified 1667 2 [(p2, 1), (p7, 2), (p17, 1)]
private def p1669 := certified 1669 2 [(p2, 2), (p3, 1), (p139, 1)]
private def p1721 := certified 1721 3 [(p2, 3), (p5, 1), (p43, 1)]
private def p1733 := certified 1733 2 [(p2, 2), (p433, 1)]
private def p1861 := certified 1861 2 [(p2, 2), (p3, 1), (p5, 1), (p31, 1)]
private def p1867 := certified 1867 2 [(p2, 1), (p3, 1), (p311, 1)]
private def p1871 := certified 1871 14 [(p2, 1), (p5, 1), (p11, 1), (p17, 1)]
private def p1907 := certified 1907 2 [(p2, 1), (p953, 1)]
private def p1931 := certified 1931 2 [(p2, 1), (p5, 1), (p193, 1)]
private def p2029 := certified 2029 2 [(p2, 2), (p3, 1), (p13, 2)]
private def p2039 := certified 2039 7 [(p2, 1), (p1019, 1)]
private def p2083 := certified 2083 2 [(p2, 1), (p3, 1), (p347, 1)]
private def p2137 := certified 2137 10 [(p2, 3), (p3, 1), (p89, 1)]
private def p2141 := certified 2141 2 [(p2, 2), (p5, 1), (p107, 1)]
private def p2143 := certified 2143 3 [(p2, 1), (p3, 2), (p7, 1), (p17, 1)]
private def p2237 := certified 2237 2 [(p2, 2), (p13, 1), (p43, 1)]
private def p2251 := certified 2251 7 [(p2, 1), (p3, 2), (p5, 3)]
private def p2351 := certified 2351 13 [(p2, 1), (p5, 2), (p47, 1)]
private def p2371 := certified 2371 2 [(p2, 1), (p3, 1), (p5, 1), (p79, 1)]
private def p2477 := certified 2477 2 [(p2, 2), (p619, 1)]
private def p2521 := certified 2521 17 [(p2, 3), (p3, 2), (p5, 1), (p7, 1)]
private def p2657 := certified 2657 3 [(p2, 5), (p83, 1)]
private def p2659 := certified 2659 2 [(p2, 1), (p3, 1), (p443, 1)]
private def p2711 := certified 2711 7 [(p2, 1), (p5, 1), (p271, 1)]
private def p2797 := certified 2797 2 [(p2, 2), (p3, 1), (p233, 1)]
private def p2837 := certified 2837 2 [(p2, 2), (p709, 1)]
private def p2857 := certified 2857 11 [(p2, 3), (p3, 1), (p7, 1), (p17, 1)]
private def p2903 := certified 2903 5 [(p2, 1), (p1451, 1)]
private def p2917 := certified 2917 5 [(p2, 2), (p3, 6)]
private def p2971 := certified 2971 10 [(p2, 1), (p3, 3), (p5, 1), (p11, 1)]
private def p3061 := certified 3061 6 [(p2, 2), (p3, 2), (p5, 1), (p17, 1)]
private def p3137 := certified 3137 3 [(p2, 6), (p7, 2)]
private def p3517 := certified 3517 2 [(p2, 2), (p3, 1), (p293, 1)]
private def p3581 := certified 3581 2 [(p2, 2), (p5, 1), (p179, 1)]
private def p4051 := certified 4051 10 [(p2, 1), (p3, 4), (p5, 2)]
private def p4219 := certified 4219 2 [(p2, 1), (p3, 1), (p19, 1), (p37, 1)]
private def p4357 := certified 4357 2 [(p2, 2), (p3, 2), (p11, 2)]
private def p4409 := certified 4409 3 [(p2, 3), (p19, 1), (p29, 1)]
private def p4451 := certified 4451 2 [(p2, 1), (p5, 2), (p89, 1)]
private def p4483 := certified 4483 2 [(p2, 1), (p3, 3), (p83, 1)]
private def p4637 := certified 4637 2 [(p2, 2), (p19, 1), (p61, 1)]
private def p4831 := certified 4831 3 [(p2, 1), (p3, 1), (p5, 1), (p7, 1), (p23, 1)]
private def p4871 := certified 4871 11 [(p2, 1), (p5, 1), (p487, 1)]
private def p5119 := certified 5119 3 [(p2, 1), (p3, 1), (p853, 1)]
private def p5209 := certified 5209 17 [(p2, 3), (p3, 1), (p7, 1), (p31, 1)]
private def p5231 := certified 5231 7 [(p2, 1), (p5, 1), (p523, 1)]
private def p5279 := certified 5279 7 [(p2, 1), (p7, 1), (p13, 1), (p29, 1)]
private def p5591 := certified 5591 11 [(p2, 1), (p5, 1), (p13, 1), (p43, 1)]
private def p5807 := certified 5807 5 [(p2, 1), (p2903, 1)]
private def p5827 := certified 5827 2 [(p2, 1), (p3, 1), (p971, 1)]
private def p5849 := certified 5849 3 [(p2, 3), (p17, 1), (p43, 1)]
private def p6053 := certified 6053 2 [(p2, 2), (p17, 1), (p89, 1)]
private def p7069 := certified 7069 2 [(p2, 2), (p3, 1), (p19, 1), (p31, 1)]
private def p7237 := certified 7237 2 [(p2, 2), (p3, 3), (p67, 1)]
private def p7549 := certified 7549 2 [(p2, 2), (p3, 1), (p17, 1), (p37, 1)]
private def p8501 := certified 8501 7 [(p2, 2), (p5, 3), (p17, 1)]
private def p8681 := certified 8681 15 [(p2, 3), (p5, 1), (p7, 1), (p31, 1)]
private def p9397 := certified 9397 2 [(p2, 2), (p3, 4), (p29, 1)]
private def p9497 := certified 9497 3 [(p2, 3), (p1187, 1)]
private def p9941 := certified 9941 2 [(p2, 2), (p5, 1), (p7, 1), (p71, 1)]
private def p10567 := certified 10567 6 [(p2, 1), (p3, 2), (p587, 1)]
private def p10631 := certified 10631 11 [(p2, 1), (p5, 1), (p1063, 1)]
private def p11393 := certified 11393 3 [(p2, 7), (p89, 1)]
private def p11699 := certified 11699 2 [(p2, 1), (p5849, 1)]
private def p11783 := certified 11783 5 [(p2, 1), (p43, 1), (p137, 1)]
private def p12281 := certified 12281 3 [(p2, 3), (p5, 1), (p307, 1)]
private def p12689 := certified 12689 3 [(p2, 4), (p13, 1), (p61, 1)]
private def p13171 := certified 13171 11 [(p2, 1), (p3, 1), (p5, 1), (p439, 1)]
private def p13217 := certified 13217 3 [(p2, 5), (p7, 1), (p59, 1)]
private def p13411 := certified 13411 2 [(p2, 1), (p3, 2), (p5, 1), (p149, 1)]
private def p14107 := certified 14107 2 [(p2, 1), (p3, 1), (p2351, 1)]
private def p14779 := certified 14779 3 [(p2, 1), (p3, 2), (p821, 1)]
private def p15271 := certified 15271 11 [(p2, 1), (p3, 1), (p5, 1), (p509, 1)]
private def p15551 := certified 15551 7 [(p2, 1), (p5, 2), (p311, 1)]
private def p16253 := certified 16253 2 [(p2, 2), (p17, 1), (p239, 1)]
private def p16361 := certified 16361 3 [(p2, 3), (p5, 1), (p409, 1)]
private def p17497 := certified 17497 5 [(p2, 3), (p3, 7)]
private def p17713 := certified 17713 7 [(p2, 4), (p3, 3), (p41, 1)]
private def p18367 := certified 18367 3 [(p2, 1), (p3, 1), (p3061, 1)]
private def p19073 := certified 19073 3 [(p2, 7), (p149, 1)]
private def p19391 := certified 19391 11 [(p2, 1), (p5, 1), (p7, 1), (p277, 1)]
private def p19699 := certified 19699 7 [(p2, 1), (p3, 1), (p7, 2), (p67, 1)]
private def p19861 := certified 19861 11 [(p2, 2), (p3, 1), (p5, 1), (p331, 1)]
private def p21487 := certified 21487 3 [(p2, 1), (p3, 1), (p3581, 1)]
private def p21817 := certified 21817 7 [(p2, 3), (p3, 3), (p101, 1)]
private def p22453 := certified 22453 5 [(p2, 2), (p3, 1), (p1871, 1)]
private def p22787 := certified 22787 2 [(p2, 1), (p11393, 1)]
private def p24373 := certified 24373 7 [(p2, 2), (p3, 2), (p677, 1)]
private def p25471 := certified 25471 6 [(p2, 1), (p3, 2), (p5, 1), (p283, 1)]
private def p25733 := certified 25733 2 [(p2, 2), (p7, 1), (p919, 1)]
private def p26699 := certified 26699 2 [(p2, 1), (p7, 1), (p1907, 1)]
private def p28711 := certified 28711 3 [(p2, 1), (p3, 2), (p5, 1), (p11, 1), (p29, 1)]
private def p29453 := certified 29453 2 [(p2, 2), (p37, 1), (p199, 1)]
private def p30253 := certified 30253 2 [(p2, 2), (p3, 1), (p2521, 1)]
private def p30931 := certified 30931 2 [(p2, 1), (p3, 1), (p5, 1), (p1031, 1)]
private def p31751 := certified 31751 11 [(p2, 1), (p5, 3), (p127, 1)]
private def p32027 := certified 32027 2 [(p2, 1), (p67, 1), (p239, 1)]
private def p33547 := certified 33547 2 [(p2, 1), (p3, 1), (p5591, 1)]
private def p34843 := certified 34843 2 [(p2, 1), (p3, 1), (p5807, 1)]
private def p35407 := certified 35407 6 [(p2, 1), (p3, 2), (p7, 1), (p281, 1)]
private def p36721 := certified 36721 37 [(p2, 4), (p3, 3), (p5, 1), (p17, 1)]
private def p38201 := certified 38201 3 [(p2, 3), (p5, 2), (p191, 1)]
private def p38671 := certified 38671 6 [(p2, 1), (p3, 1), (p5, 1), (p1289, 1)]
private def p38783 := certified 38783 5 [(p2, 1), (p19391, 1)]
private def p40849 := certified 40849 11 [(p2, 4), (p3, 1), (p23, 1), (p37, 1)]
private def p42719 := certified 42719 19 [(p2, 1), (p13, 1), (p31, 1), (p53, 1)]
private def p43711 := certified 43711 13 [(p2, 1), (p3, 1), (p5, 1), (p31, 1), (p47, 1)]
private def p48491 := certified 48491 2 [(p2, 1), (p5, 1), (p13, 1), (p373, 1)]
private def p48799 := certified 48799 3 [(p2, 1), (p3, 2), (p2711, 1)]
private def p49121 := certified 49121 3 [(p2, 5), (p5, 1), (p307, 1)]
private def p50969 := certified 50969 3 [(p2, 3), (p23, 1), (p277, 1)]
private def p55889 := certified 55889 3 [(p2, 4), (p7, 1), (p499, 1)]
private def p57973 := certified 57973 5 [(p2, 2), (p3, 1), (p4831, 1)]
private def p64817 := certified 64817 3 [(p2, 4), (p4051, 1)]
private def p64919 := certified 64919 7 [(p2, 1), (p7, 1), (p4637, 1)]
private def p65171 := certified 65171 2 [(p2, 1), (p5, 1), (p7, 3), (p19, 1)]
private def p65183 := certified 65183 5 [(p2, 1), (p13, 1), (p23, 1), (p109, 1)]
private def p67213 := certified 67213 2 [(p2, 2), (p3, 2), (p1867, 1)]
private def p67307 := certified 67307 2 [(p2, 1), (p73, 1), (p461, 1)]
private def p76403 := certified 76403 2 [(p2, 1), (p38201, 1)]
private def p78797 := certified 78797 2 [(p2, 2), (p19699, 1)]
private def p79193 := certified 79193 3 [(p2, 3), (p19, 1), (p521, 1)]
private def p85049 := certified 85049 3 [(p2, 3), (p10631, 1)]
private def p85439 := certified 85439 7 [(p2, 1), (p42719, 1)]
private def p87751 := certified 87751 3 [(p2, 1), (p3, 3), (p5, 3), (p13, 1)]
private def p93307 := certified 93307 2 [(p2, 1), (p3, 1), (p15551, 1)]
private def p97687 := certified 97687 5 [(p2, 1), (p3, 6), (p67, 1)]
private def p98011 := certified 98011 10 [(p2, 1), (p3, 4), (p5, 1), (p11, 2)]
private def p101513 := certified 101513 3 [(p2, 3), (p12689, 1)]
private def p114599 := certified 114599 7 [(p2, 1), (p11, 1), (p5209, 1)]
private def p122489 := certified 122489 3 [(p2, 3), (p61, 1), (p251, 1)]
private def p132529 := certified 132529 13 [(p2, 4), (p3, 1), (p11, 1), (p251, 1)]
private def p140197 := certified 140197 2 [(p2, 2), (p3, 1), (p7, 1), (p1669, 1)]
private def p141629 := certified 141629 2 [(p2, 2), (p35407, 1)]
private def p165287 := certified 165287 5 [(p2, 1), (p11, 2), (p683, 1)]
private def p185869 := certified 185869 6 [(p2, 2), (p3, 3), (p1721, 1)]
private def p190507 := certified 190507 2 [(p2, 1), (p3, 1), (p31751, 1)]
private def p195121 := certified 195121 17 [(p2, 4), (p3, 2), (p5, 1), (p271, 1)]
private def p211373 := certified 211373 2 [(p2, 2), (p7, 1), (p7549, 1)]
private def p216113 := certified 216113 3 [(p2, 4), (p13, 1), (p1039, 1)]
private def p229199 := certified 229199 11 [(p2, 1), (p114599, 1)]
private def p232699 := certified 232699 3 [(p2, 1), (p3, 1), (p38783, 1)]
private def p255251 := certified 255251 2 [(p2, 1), (p5, 3), (p1021, 1)]
private def p258673 := certified 258673 10 [(p2, 4), (p3, 1), (p17, 1), (p317, 1)]
private def p272507 := certified 272507 2 [(p2, 1), (p13, 1), (p47, 1), (p223, 1)]
private def p292477 := certified 292477 2 [(p2, 2), (p3, 1), (p24373, 1)]
private def p316033 := certified 316033 5 [(p2, 7), (p3, 1), (p823, 1)]
private def p351469 := certified 351469 6 [(p2, 2), (p3, 2), (p13, 1), (p751, 1)]
private def p388903 := certified 388903 5 [(p2, 1), (p3, 1), (p64817, 1)]
private def p393587 := certified 393587 2 [(p2, 1), (p83, 1), (p2371, 1)]
private def p405541 := certified 405541 2 [(p2, 2), (p3, 3), (p5, 1), (p751, 1)]
private def p410411 := certified 410411 2 [(p2, 1), (p5, 1), (p7, 1), (p11, 1), (p13, 1), (p41, 1)]
private def p447521 := certified 447521 6 [(p2, 5), (p5, 1), (p2797, 1)]
private def p475159 := certified 475159 3 [(p2, 1), (p3, 1), (p79193, 1)]
private def p514277 := certified 514277 2 [(p2, 2), (p7, 1), (p18367, 1)]
private def p588911 := certified 588911 7 [(p2, 1), (p5, 1), (p7, 1), (p47, 1), (p179, 1)]
private def p609397 := certified 609397 2 [(p2, 2), (p3, 1), (p43, 1), (p1181, 1)]
private def p687593 := certified 687593 3 [(p2, 3), (p61, 1), (p1409, 1)]
private def p731251 := certified 731251 2 [(p2, 1), (p3, 2), (p5, 5), (p13, 1)]
private def p744179 := certified 744179 2 [(p2, 1), (p83, 1), (p4483, 1)]
private def p782053 := certified 782053 2 [(p2, 2), (p3, 1), (p65171, 1)]
private def p970061 := certified 970061 2 [(p2, 2), (p5, 1), (p7, 1), (p13, 2), (p41, 1)]
private def p991723 := certified 991723 5 [(p2, 1), (p3, 1), (p165287, 1)]
private def p1002247 := certified 1002247 3 [(p2, 1), (p3, 1), (p7, 3), (p487, 1)]
private def p1057367 := certified 1057367 5 [(p2, 1), (p17, 1), (p137, 1), (p227, 1)]
private def p1134467 := certified 1134467 2 [(p2, 1), (p229, 1), (p2477, 1)]
private def p1170727 := certified 1170727 3 [(p2, 1), (p3, 1), (p195121, 1)]
private def p1427551 := certified 1427551 11 [(p2, 1), (p3, 1), (p5, 2), (p31, 1), (p307, 1)]
private def p1431907 := certified 1431907 5 [(p2, 1), (p3, 1), (p7, 1), (p103, 1), (p331, 1)]
private def p1940123 := certified 1940123 2 [(p2, 1), (p970061, 1)]
private def p1946173 := certified 1946173 2 [(p2, 2), (p3, 1), (p157, 1), (p1033, 1)]
private def p2062759 := certified 2062759 3 [(p2, 1), (p3, 1), (p59, 1), (p5827, 1)]
private def p2175109 := certified 2175109 26 [(p2, 2), (p3, 1), (p13, 1), (p73, 1), (p191, 1)]
private def p2248591 := certified 2248591 7 [(p2, 1), (p3, 1), (p5, 1), (p17, 1), (p4409, 1)]
private def p2337217 := certified 2337217 10 [(p2, 6), (p3, 1), (p7, 1), (p37, 1), (p47, 1)]
private def p2799211 := certified 2799211 2 [(p2, 1), (p3, 1), (p5, 1), (p93307, 1)]
private def p3464407 := certified 3464407 3 [(p2, 1), (p3, 2), (p11, 1), (p17497, 1)]
private def p3528397 := certified 3528397 6 [(p2, 2), (p3, 2), (p98011, 1)]
private def p3771707 := certified 3771707 2 [(p2, 1), (p37, 1), (p50969, 1)]
private def p3889031 := certified 3889031 11 [(p2, 1), (p5, 1), (p388903, 1)]
private def p3907481 := certified 3907481 3 [(p2, 3), (p5, 1), (p97687, 1)]
private def p4685623 := certified 4685623 13 [(p2, 1), (p3, 1), (p383, 1), (p2039, 1)]
private def p5014417 := certified 5014417 10 [(p2, 4), (p3, 1), (p11, 1), (p9497, 1)]
private def p6188263 := certified 6188263 3 [(p2, 1), (p3, 1), (p19, 2), (p2857, 1)]
private def p7224109 := certified 7224109 6 [(p2, 2), (p3, 1), (p61, 1), (p71, 1), (p139, 1)]
private def p8327021 := certified 8327021 2 [(p2, 2), (p5, 1), (p13, 1), (p32027, 1)]
private def p8565307 := certified 8565307 3 [(p2, 1), (p3, 1), (p1427551, 1)]
private def p8904989 := certified 8904989 2 [(p2, 2), (p59, 1), (p97, 1), (p389, 1)]
private def p10022471 := certified 10022471 7 [(p2, 1), (p5, 1), (p1002247, 1)]
private def p10646717 := certified 10646717 2 [(p2, 2), (p41, 1), (p64919, 1)]
private def p13968607 := certified 13968607 5 [(p2, 1), (p3, 1), (p199, 1), (p11699, 1)]
private def p14625529 := certified 14625529 11 [(p2, 3), (p3, 1), (p609397, 1)]
private def p18564769 := certified 18564769 7 [(p2, 5), (p3, 3), (p21487, 1)]
private def p19049011 := certified 19049011 2 [(p2, 1), (p3, 1), (p5, 1), (p17, 1), (p41, 1), (p911, 1)]
private def p19522093 := certified 19522093 2 [(p2, 2), (p3, 1), (p311, 1), (p5231, 1)]
private def p24626471 := certified 24626471 7 [(p2, 1), (p5, 1), (p11, 1), (p19, 1), (p11783, 1)]
private def p33247037 := certified 33247037 3 [(p2, 2), (p17, 1), (p19, 1), (p25733, 1)]
private def p55694299 := certified 55694299 3 [(p2, 1), (p3, 1), (p11, 1), (p269, 1), (p3137, 1)]
private def p60134827 := certified 60134827 2 [(p2, 1), (p3, 1), (p10022471, 1)]
private def p73624723 := certified 73624723 3 [(p2, 1), (p3, 1), (p17, 1), (p433, 1), (p1667, 1)]
private def p103932211 := certified 103932211 2 [(p2, 1), (p3, 1), (p5, 1), (p3464407, 1)]
private def p117566863 := certified 117566863 3 [(p2, 1), (p3, 1), (p7, 1), (p2799211, 1)]
private def p125608627 := certified 125608627 3 [(p2, 1), (p3, 2), (p11, 1), (p13, 1), (p48799, 1)]
private def p126438517 := certified 126438517 2 [(p2, 2), (p3, 3), (p1170727, 1)]
private def p147758827 := certified 147758827 5 [(p2, 1), (p3, 1), (p24626471, 1)]
private def p157560047 := certified 157560047 5 [(p2, 1), (p7, 1), (p17, 1), (p19, 1), (p34843, 1)]
private def p167082893 := certified 167082893 2 [(p2, 2), (p103, 1), (p405541, 1)]
private def p178113359 := certified 178113359 7 [(p2, 1), (p199, 1), (p447521, 1)]
private def p187968239 := certified 187968239 7 [(p2, 1), (p229, 1), (p410411, 1)]
private def p204097771 := certified 204097771 2 [(p2, 1), (p3, 2), (p5, 1), (p101, 1), (p22453, 1)]
private def p220062697 := certified 220062697 5 [(p2, 3), (p3, 1), (p7, 1), (p181, 1), (p7237, 1)]
private def p225561887 := certified 225561887 5 [(p2, 1), (p11, 1), (p101, 1), (p101513, 1)]
private def p276181583 := certified 276181583 5 [(p2, 1), (p541, 1), (p255251, 1)]
private def p282764171 := certified 282764171 6 [(p2, 1), (p5, 1), (p13, 1), (p2175109, 1)]
private def p360808963 := certified 360808963 2 [(p2, 1), (p3, 1), (p60134827, 1)]
private def p397391587 := certified 397391587 2 [(p2, 1), (p3, 1), (p89, 1), (p744179, 1)]
private def p485616701 := certified 485616701 2 [(p2, 2), (p5, 2), (p157, 1), (p30931, 1)]
private def p489144599 := certified 489144599 11 [(p2, 1), (p31, 1), (p599, 1), (p13171, 1)]
private def p490576511 := certified 490576511 17 [(p2, 1), (p5, 1), (p227, 1), (p216113, 1)]
private def p501248653 := certified 501248653 2 [(p2, 2), (p3, 1), (p19, 1), (p311, 1), (p7069, 1)]
private def p554123827 := certified 554123827 2 [(p2, 1), (p3, 2), (p2083, 1), (p14779, 1)]
private def p589809673 := certified 589809673 5 [(p2, 3), (p3, 2), (p43, 1), (p190507, 1)]
private def p591035309 := certified 591035309 2 [(p2, 2), (p147758827, 1)]
private def p612446839 := certified 612446839 3 [(p2, 1), (p3, 1), (p349, 1), (p292477, 1)]
private def p1228888483 := certified 1228888483 3 [(p2, 1), (p3, 1), (p23, 1), (p8904989, 1)]
private def p1264028737 := certified 1264028737 5 [(p2, 6), (p3, 1), (p101, 1), (p65183, 1)]
private def p1443235853 := certified 1443235853 2 [(p2, 2), (p360808963, 1)]
private def p1450040701 := certified 1450040701 6 [(p2, 2), (p3, 1), (p5, 2), (p1657, 1), (p2917, 1)]
private def p1503745949 := certified 1503745949 2 [(p2, 2), (p17, 1), (p43, 1), (p514277, 1)]
private def p1534552511 := certified 1534552511 7 [(p2, 1), (p5, 1), (p41, 1), (p709, 1), (p5279, 1)]
private def p2055216281 := certified 2055216281 3 [(p2, 3), (p5, 1), (p13, 1), (p199, 1), (p19861, 1)]
private def p2476371431 := certified 2476371431 17 [(p2, 1), (p5, 1), (p13, 1), (p19049011, 1)]
private def p2726942213 := certified 2726942213 2 [(p2, 2), (p349, 1), (p463, 1), (p4219, 1)]
private def p2742067703 := certified 2742067703 5 [(p2, 1), (p11, 1), (p47, 1), (p1307, 1), (p2029, 1)]
private def p3383428303 := certified 3383428303 5 [(p2, 1), (p3, 2), (p187968239, 1)]
private def p4110432563 := certified 4110432563 2 [(p2, 1), (p2055216281, 1)]
private def p4511237741 := certified 4511237741 2 [(p2, 2), (p5, 1), (p225561887, 1)]
private def p5315786023 := certified 5315786023 5 [(p2, 1), (p3, 1), (p2251, 1), (p393587, 1)]
private def p6831067231 := certified 6831067231 3 [(p2, 1), (p3, 3), (p5, 1), (p13, 1), (p1946173, 1)]
private def p7536895453 := certified 7536895453 5 [(p2, 2), (p3, 4), (p19, 1), (p281, 1), (p4357, 1)]
private def p13533713213 := certified 13533713213 2 [(p2, 2), (p3383428303, 1)]
private def p14134780697 := certified 14134780697 3 [(p2, 3), (p17, 1), (p103932211, 1)]
private def p17482201237 := certified 17482201237 11 [(p2, 2), (p3, 2), (p485616701, 1)]
private def p24662595379 := certified 24662595379 3 [(p2, 1), (p3, 1), (p4110432563, 1)]
private def p40491536249 := certified 40491536249 3 [(p2, 3), (p23, 1), (p220062697, 1)]
private def p40601139629 := certified 40601139629 3 [(p2, 2), (p7, 1), (p1450040701, 1)]
private def p79995218323 := certified 79995218323 2 [(p2, 1), (p3, 1), (p59, 1), (p2657, 1), (p85049, 1)]
private def p83791438697 := certified 83791438697 3 [(p2, 3), (p7, 1), (p47, 1), (p67, 1), (p475159, 1)]
private def p96748877671 := certified 96748877671 3 [(p2, 1), (p3, 1), (p5, 1), (p97, 1), (p33247037, 1)]
private def p121803418861 := certified 121803418861 2 [(p2, 2), (p3, 1), (p5, 1), (p23, 1), (p89, 1), (p991723, 1)]
private def p131971515947 := certified 131971515947 2 [(p2, 1), (p43, 1), (p1534552511, 1)]
private def p164778335417 := certified 164778335417 3 [(p2, 3), (p43, 1), (p127, 1), (p3771707, 1)]
private def p224697730111 := certified 224697730111 6 [(p2, 1), (p3, 1), (p5, 1), (p7, 1), (p29, 1), (p2083, 1), (p17713, 1)]
private def p291586319291 := certified 291586319291 2 [(p2, 1), (p5, 1), (p7, 2), (p127, 1), (p4685623, 1)]
private def p342514261871 := certified 342514261871 11 [(p2, 1), (p5, 1), (p11, 1), (p73, 1), (p151, 1), (p163, 1), (p1733, 1)]
private def p365410256543 := certified 365410256543 5 [(p2, 1), (p67, 1), (p2726942213, 1)]
private def p864788934319 := certified 864788934319 3 [(p2, 1), (p3, 1), (p40849, 1), (p3528397, 1)]
private def p1096230769619 := certified 1096230769619 2 [(p2, 1), (p269, 1), (p1423, 1), (p1431907, 1)]
private def p1185266065327 := certified 1185266065327 3 [(p2, 1), (p3, 1), (p7, 2), (p19073, 1), (p211373, 1)]
private def p3288692308841 := certified 3288692308841 15 [(p2, 3), (p5, 1), (p53, 1), (p397, 1), (p3907481, 1)]
private def p9365065207541 := certified 9365065207541 2 [(p2, 2), (p5, 1), (p7, 1), (p61, 1), (p103, 1), (p10646717, 1)]
private def p9866076926507 := certified 9866076926507 2 [(p2, 1), (p349, 1), (p14134780697, 1)]
private def p29598230779511 := certified 29598230779511 7 [(p2, 1), (p5, 1), (p37, 1), (p79995218323, 1)]
private def p88794692338441 := certified 88794692338441 19 [(p2, 3), (p3, 1), (p5, 1), (p11, 1), (p43, 1), (p4451, 1), (p351469, 1)]
private def p266384077015201 := certified 266384077015201 19 [(p2, 5), (p3, 1), (p5, 2), (p281, 1), (p13411, 1), (p29453, 1)]
private def p799152231045601 := certified 799152231045601 14 [(p2, 5), (p3, 2), (p5, 2), (p281, 1), (p13411, 1), (p29453, 1)]
private def p2397456693133441 := certified 2397456693133441 19 [(p2, 7), (p3, 1), (p5, 1), (p9941, 1), (p125608627, 1)]
private def p7192370079391489 := certified 7192370079391489 14 [(p2, 8), (p3, 1), (p9365065207541, 1)]
private def p21577110238167041 := certified 21577110238167041 11 [(p2, 15), (p5, 1), (p19, 1), (p107, 1), (p1931, 1), (p33547, 1)]
private def p64731330714451969 := certified 64731330714451969 11 [(p2, 14), (p3, 2), (p7, 1), (p8681, 1), (p7224109, 1)]
private def p194193992143175681 := certified 194193992143175681 3 [(p2, 15), (p5, 1), (p1185266065327, 1)]
private def p582581976429330433 := certified 582581976429330433 5 [(p2, 15), (p3, 2), (p37, 1), (p41, 1), (p269, 1), (p317, 1), (p15271, 1)]
private def p1747745929286975489 := certified 1747745929286975489 3 [(p2, 16), (p13, 1), (p1057367, 1), (p1940123, 1)]
private def p5243237787859419137 := certified 5243237787859419137 3 [(p2, 18), (p811, 1), (p24662595379, 1)]
private def p15729713363577470977 := certified 15729713363577470977 5 [(p2, 22), (p3, 2), (p61, 1), (p6831067231, 1)]
private def p47189140090617069569 := certified 47189140090617069569 3 [(p2, 21), (p947, 1), (p10567, 1), (p2248591, 1)]
private def p141567420271811362817 := certified 141567420271811362817 3 [(p2, 22), (p13, 1), (p185869, 1), (p13968607, 1)]
private def p424702260815413116929 := certified 424702260815413116929 3 [(p2, 27), (p7, 1), (p19, 1), (p151, 1), (p157560047, 1)]
private def p1274106782444628738049 := certified 1274106782444628738049 7 [(p2, 27), (p3, 1), (p181, 1), (p17482201237, 1)]
private def p3822320347332275601409 := certified 3822320347332275601409 23 [(p2, 27), (p3, 1), (p37, 1), (p139, 1), (p1627, 1), (p1134467, 1)]
private def p11466961041977096798209 := certified 11466961041977096798209 31 [(p2, 29), (p3, 1), (p11, 1), (p5119, 1), (p126438517, 1)]
private def p34400883125892098818049 := certified 34400883125892098818049 3 [(p2, 32), (p23, 1), (p127, 1), (p2742067703, 1)]
private def p103202649377405713514497 := certified 103202649377405713514497 5 [(p2, 33), (p3, 1), (p13, 1), (p503, 1), (p612446839, 1)]
private def p309607948131572895449089 := certified 309607948131572895449089 31 [(p2, 34), (p3, 1), (p12281, 1), (p489144599, 1)]
private def p928823844394426628571137 := certified 928823844394426628571137 3 [(p2, 35), (p1427, 1), (p4871, 1), (p3889031, 1)]
private def p2786471533183245525975041 := certified 2786471533183245525975041 6 [(p2, 38), (p5, 1), (p269, 1), (p7536895453, 1)]
private def p8359414599534343415136257 := certified 8359414599534343415136257 3 [(p2, 38), (p258673, 1), (p117566863, 1)]
private def p25078243798585163181457409 := certified 25078243798585163181457409 3 [(p2, 40), (p38671, 1), (p589809673, 1)]
private def p75234731395710409567633409 := certified 75234731395710409567633409 3 [(p2, 42), (p31, 1), (p179, 1), (p1319, 1), (p2337217, 1)]
private def p225704194187012481447100417 := certified 225704194187012481447100417 5 [(p2, 43), (p3, 1), (p47, 1), (p232699, 1), (p782053, 1)]
private def p677112582560536067039035393 := certified 677112582560536067039035393 5 [(p2, 46), (p3, 1), (p11, 1), (p291586319291, 1)]
private def p2031337747680834144931151873 := certified 2031337747680834144931151873 3 [(p2, 47), (p11, 1), (p67213, 1), (p19522093, 1)]
private def p6094013243038983997584572417 := certified 6094013243038983997584572417 3 [(p2, 51), (p2141, 1), (p1264028737, 1)]
private def p18282039729018998700858408961 := certified 18282039729018998700858408961 21 [(p2, 50), (p3, 1), (p5, 1), (p97, 1), (p78797, 1), (p141629, 1)]
private def p54846119186970301809748344833 := certified 54846119186970301809748344833 3 [(p2, 53), (p731251, 1), (p8327021, 1)]
private def p164538357560748775842659696641 := certified 164538357560748775842659696641 13 [(p2, 53), (p3, 1), (p5, 1), (p991, 1), (p1228888483, 1)]
private def p493615072682183277133195902977 := certified 493615072682183277133195902977 3 [(p2, 54), (p13, 1), (p2237, 1), (p16253, 1), (p57973, 1)]
private def p1480845218046063442639831695361 := certified 1480845218046063442639831695361 11 [(p2, 58), (p3, 1), (p5, 1), (p342514261871, 1)]
private def p4442535654138190327919495086081 := certified 4442535654138190327919495086081 19 [(p2, 58), (p3, 2), (p5, 1), (p342514261871, 1)]
private def p13327606962398141852317837688833 := certified 13327606962398141852317837688833 5 [(p2, 62), (p3, 1), (p23, 1), (p132529, 1), (p316033, 1)]
private def p39982820887102191836584965308417 := certified 39982820887102191836584965308417 3 [(p2, 62), (p21817, 1), (p397391587, 1)]
private def p119948462661214341789386348167169 := certified 119948462661214341789386348167169 3 [(p2, 62), (p13, 1), (p109, 1), (p2143, 1), (p8565307, 1)]
private def p359845387982135004040133288656897 := certified 359845387982135004040133288656897 5 [(p2, 67), (p3, 4), (p109, 1), (p276181583, 1)]
private def p1079536163941645752149382801653761 := certified 1079536163941645752149382801653761 14 [(p2, 65), (p3, 1), (p5, 1), (p89, 1), (p127, 1), (p383, 1), (p557, 1), (p809, 1)]
private def p3238608491824605215054821633032193 := certified 3238608491824605215054821633032193 5 [(p2, 70), (p3, 2), (p349, 1), (p1483, 1), (p588911, 1)]
private def p9715825475467912687060877842579457 := certified 9715825475467912687060877842579457 3 [(p2, 71), (p55889, 1), (p73624723, 1)]
private def p29147476426357694987974654486904833 := certified 29147476426357694987974654486904833 5 [(p2, 70), (p3, 3), (p103, 1), (p607, 1), (p14625529, 1)]
private def p87442429278878287346505590595649537 := certified 87442429278878287346505590595649537 5 [(p2, 72), (p3, 1), (p7, 2), (p17, 1), (p283, 1), (p389, 1), (p67307, 1)]
private def p262327287836526247610410769947033601 := certified 262327287836526247610410769947033601 3 [(p2, 73), (p5, 2), (p11, 1), (p19, 1), (p5315786023, 1)]
private def p786981863507340341118352098009808897 := certified 786981863507340341118352098009808897 5 [(p2, 77), (p3, 1), (p701, 1), (p2476371431, 1)]
private def p2360945590521794349763878551059169281 := certified 2360945590521794349763878551059169281 19 [(p2, 76), (p3, 1), (p5, 1), (p53, 1), (p139, 1), (p282764171, 1)]
private def p7082836771532968725753218408430698497 := certified 7082836771532968725753218408430698497 5 [(p2, 78), (p3, 1), (p13217, 1), (p591035309, 1)]
private def p21248510314575634355232073613679001601 := certified 21248510314575634355232073613679001601 3 [(p2, 81), (p5, 2), (p17, 1), (p43, 1), (p47, 1), (p211, 1), (p48491, 1)]
private def p63745530943593921225538611631819325441 := certified 63745530943593921225538611631819325441 3 [(p2, 86), (p5, 1), (p164778335417, 1)]
private def p191236592830607678358591328294300286977 := certified 191236592830607678358591328294300286977 10 [(p2, 84), (p3, 1), (p67, 1), (p241, 1), (p204097771, 1)]
private def p573709778488631470911991363861676556289 := certified 573709778488631470911991363861676556289 14 [(p2, 86), (p3, 1), (p23, 1), (p29, 1), (p30253, 1), (p122489, 1)]
private def p1721129335453360269838209616301676036097 := certified 1721129335453360269838209616301676036097 5 [(p2, 86), (p3, 2), (p11, 1), (p224697730111, 1)]
private def p5163388006354123223075567956332076072961 := certified 5163388006354123223075567956332076072961 3 [(p2, 87), (p5, 1), (p11, 2), (p17, 1), (p73, 1), (p317, 1), (p140197, 1)]
private def p15490164019022910330474482372733818634241 := certified 15490164019022910330474482372733818634241 13 [(p2, 91), (p3, 1), (p5, 1), (p17, 2), (p1443235853, 1)]
private def p46470492056843425904273507908169815293953 := certified 46470492056843425904273507908169815293953 3 [(p2, 92), (p97, 1), (p96748877671, 1)]
private def p139411476170307448505749155275027603521537 := certified 139411476170307448505749155275027603521537 5 [(p2, 95), (p3, 1), (p29, 1), (p73, 1), (p554123827, 1)]
private def p418234428510565818785933276305911862788097 := certified 418234428510565818785933276305911862788097 5 [(p2, 96), (p3, 2), (p7, 1), (p83791438697, 1)]
private def p1254703285524329237243973245521536000983041 := certified 1254703285524329237243973245521536000983041 13 [(p2, 99), (p3, 1), (p5, 1), (p131971515947, 1)]
private def p3764109856556349797603924225669963773378561 := certified 3764109856556349797603924225669963773378561 23 [(p2, 97), (p3, 1), (p5, 1), (p11, 1), (p28711, 1), (p5014417, 1)]
private def p11292329569606142231775446792960617423568897 := certified 11292329569606142231775446792960617423568897 3 [(p2, 99), (p7, 1), (p43, 1), (p1193, 1), (p3517, 1), (p14107, 1)]
private def p33876988708812722267625313346575117106282497 := certified 33876988708812722267625313346575117106282497 5 [(p2, 102), (p3, 1), (p137, 1), (p149, 1), (p2971, 1), (p36721, 1)]
private def p101630966126397601983668636698877456816275457 := certified 101630966126397601983668636698877456816275457 3 [(p2, 102), (p7, 1), (p17, 1), (p29, 1), (p449, 1), (p2137, 1), (p6053, 1)]
private def p304892898378751663542126486264911517733355521 := certified 304892898378751663542126486264911517733355521 7 [(p2, 103), (p3, 1), (p5, 1), (p13, 1), (p29, 1), (p107, 1), (p1861, 1), (p26699, 1)]
private def p914678695125089524139569214226351591367114753 := certified 914678695125089524139569214226351591367114753 10 [(p2, 105), (p3, 1), (p631, 1), (p43711, 1), (p272507, 1)]
private def p2744036085371739433147672252025287952377577473 := certified 2744036085371739433147672252025287952377577473 29 [(p2, 107), (p3, 1), (p7, 1), (p19, 1), (p59, 1), (p337, 1), (p947, 1), (p2251, 1)]
private def p8232108256098505593929607779646531322073055233 := certified 8232108256098505593929607779646531322073055233 5 [(p2, 110), (p11, 1), (p1249, 1), (p9397, 1), (p49121, 1)]
private def p24696324768281237965427852562961135101313810433 := certified 24696324768281237965427852562961135101313810433 3 [(p2, 111), (p11, 1), (p864788934319, 1)]
private def p74088974304555541420634874755499962757669715969 := certified 74088974304555541420634874755499962757669715969 14 [(p2, 116), (p3, 1), (p1669, 1), (p178113359, 1)]
private def p222266922911600090112207762870344750733979549697 := certified 222266922911600090112207762870344750733979549697 3 [(p2, 113), (p7, 1), (p43, 1), (p313, 1), (p2659, 1), (p85439, 1)]
private def p666800768732775274561794705835907358633542811649 := certified 666800768732775274561794705835907358633542811649 7 [(p2, 117), (p3, 2), (p223, 1), (p22787, 1), (p87751, 1)]
private def p2000402306186612001972529546377757276181907898369 := certified 2000402306186612001972529546377757276181907898369 19 [(p2, 116), (p3, 1), (p16361, 1), (p490576511, 1)]
private def p6001206918557925240673647822565972605896570699777 := certified 6001206918557925240673647822565972605896570699777 3 [(p2, 119), (p223, 1), (p40491536249, 1)]

private theorem lo0_0 : 2 ≤ T 0 0 := row0.ge

set_option maxRecDepth 10000 in
private theorem lo0_17 : 167082893 ≤ T 0 17 :=
  short_bound [p5, p13, p37, p109, p317, p947, p2837, p8501, p25471, p76403, p229199, p687593, p2062759, p6188263, p18564769, p55694299, p167082893]
    (by decide +kernel) lo0_0

set_option maxRecDepth 10000 in
private theorem lo0_34 : 21577110238167041 ≤ T 0 34 :=
  short_bound [p501248653, p1503745949, p4511237741, p13533713213, p40601139629, p121803418861, p365410256543, p1096230769619, p3288692308841, p9866076926507, p29598230779511, p88794692338441, p266384077015201, p799152231045601, p2397456693133441, p7192370079391489, p21577110238167041]
    (by decide +kernel) lo0_17

set_option maxRecDepth 10000 in
private theorem lo0_51 : 2786471533183245525975041 ≤ T 0 51 :=
  short_bound [p64731330714451969, p194193992143175681, p582581976429330433, p1747745929286975489, p5243237787859419137, p15729713363577470977, p47189140090617069569, p141567420271811362817, p424702260815413116929, p1274106782444628738049, p3822320347332275601409, p11466961041977096798209, p34400883125892098818049, p103202649377405713514497, p309607948131572895449089, p928823844394426628571137, p2786471533183245525975041]
    (by decide +kernel) lo0_34

set_option maxRecDepth 10000 in
private theorem lo0_68 : 359845387982135004040133288656897 ≤ T 0 68 :=
  short_bound [p8359414599534343415136257, p25078243798585163181457409, p75234731395710409567633409, p225704194187012481447100417, p677112582560536067039035393, p2031337747680834144931151873, p6094013243038983997584572417, p18282039729018998700858408961, p54846119186970301809748344833, p164538357560748775842659696641, p493615072682183277133195902977, p1480845218046063442639831695361, p4442535654138190327919495086081, p13327606962398141852317837688833, p39982820887102191836584965308417, p119948462661214341789386348167169, p359845387982135004040133288656897]
    (by decide +kernel) lo0_51

set_option maxRecDepth 10000 in
private theorem lo0_85 : 46470492056843425904273507908169815293953 ≤ T 0 85 :=
  short_bound [p1079536163941645752149382801653761, p3238608491824605215054821633032193, p9715825475467912687060877842579457, p29147476426357694987974654486904833, p87442429278878287346505590595649537, p262327287836526247610410769947033601, p786981863507340341118352098009808897, p2360945590521794349763878551059169281, p7082836771532968725753218408430698497, p21248510314575634355232073613679001601, p63745530943593921225538611631819325441, p191236592830607678358591328294300286977, p573709778488631470911991363861676556289, p1721129335453360269838209616301676036097, p5163388006354123223075567956332076072961, p15490164019022910330474482372733818634241, p46470492056843425904273507908169815293953]
    (by decide +kernel) lo0_68

set_option maxRecDepth 10000 in
private theorem lo0_102 : 6001206918557925240673647822565972605896570699777 ≤ T 0 102 :=
  short_bound [p139411476170307448505749155275027603521537, p418234428510565818785933276305911862788097, p1254703285524329237243973245521536000983041, p3764109856556349797603924225669963773378561, p11292329569606142231775446792960617423568897, p33876988708812722267625313346575117106282497, p101630966126397601983668636698877456816275457, p304892898378751663542126486264911517733355521, p914678695125089524139569214226351591367114753, p2744036085371739433147672252025287952377577473, p8232108256098505593929607779646531322073055233, p24696324768281237965427852562961135101313810433, p74088974304555541420634874755499962757669715969, p222266922911600090112207762870344750733979549697, p666800768732775274561794705835907358633542811649, p2000402306186612001972529546377757276181907898369, p6001206918557925240673647822565972605896570699777]
    (by decide +kernel) lo0_85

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
private theorem lo0_127 : 1824066135813141116*2^141+1 ≤ T 0 127 :=
  long_bound
    [(1775294070822076376,102,3),(1331470553116557243,104,5),(1997205829674835822,105,3),(1497904372256126752,107,3),
     (2246856558384190095,108,11),(1685142418788142566,110,11),(1263856814091106854,112,7),(1895785221136660212,113,7),
     (1421838915852495123,115,7),(2132758373778742596,116,5),(1599568780334056931,118,3),(1199676585250542683,120,3),
     (1799514877875814023,121,5),(1349636158406860500,123,7),(2024454237610290738,124,5),(1518340678207717964,126,3),
     (2277511017311576931,127,5),(1708133262983682649,129,3),(1281099947237761971,131,5),(1921649920856642940,132,11),
     (1441237440642482136,134,11),(2161856160963723012,135,5),(1621392120722792212,137,3),(1216044090542094141,139,5),
     (1824066135813141116,140,3)]
    (by decide +kernel) lo0_102

set_option maxRecDepth 30000 in
private theorem lo0_152 : 1405633574672884761*2^181+1 ≤ T 0 152 :=
  long_bound
    [(1368049601859855777,142,5),(2052074402789783655,143,11),(1539055802092337685,145,11),(1154291851569253248,147,17),
     (1731437777353879856,148,3),(1298578333015409889,150,5),(1947867499523114800,151,3),(1460900624642336043,153,5),
     (2191350936963504056,154,3),(1643513202722627985,156,11),(1232634902041970949,158,5),(1848952353062956398,159,13),
     (1386714264797217283,161,3),(2080071397195825704,162,5),(1560053547896869266,164,5),(1170040160922651894,166,5),
     (1755060241383977836,167,3),(1316295181037983224,169,5),(1974442771556974800,170,7),(1480832078667731094,172,7),
     (2221248118001596567,173,3),(1665936088501197405,175,7),(1249452066375897837,177,11),(1874178099563846510,178,3),
     (1405633574672884761,180,5)]
    (by decide +kernel) lo0_127

set_option maxRecDepth 30000 in
private theorem lo0_177 : 2166375119251788201*2^220+1 ≤ T 0 177 :=
  long_bound
    [(2108450362009326993,181,5),(1581337771506994942,183,3),(1186003328630246130,185,7),(1779004992945369189,186,5),
     (1334253744709026761,188,3),(2001380617063540105,189,3),(1501035462797655066,191,5),(2251553194196482505,192,3),
     (1688664895647361670,194,3),(1266498671735521016,196,3),(1899748007603281483,197,3),(1424811005702461030,199,3),
     (2137216508553691475,200,3),(1602912381415268570,202,3),(1202184286061451401,204,3),(1803276429092176830,205,7),
     (1352457321819132471,207,5),(2028685982728698593,208,3),(1521514487046523929,210,5),(2282271730569785725,211,3),
     (1711703797927339210,213,3),(1283777848445504263,215,3),(1925666772668256318,216,5),(1444250079501192216,218,19),
     (2166375119251788201,219,5)]
    (by decide +kernel) lo0_152

set_option maxRecDepth 30000 in
private theorem lo0_202 : 1669418418098538417*2^260+1 ≤ T 0 202 :=
  long_bound
    [(1624781339438841055,221,3),(1218586004579130721,223,3),(1827879006868696073,224,3),(1370909255151522039,226,5),
     (2056363882727283028,227,3),(1542272912045462254,229,3),(1156704684034096516,231,3),(1735057026051144770,232,3),
     (1301292769538358540,234,7),(1951939154307537768,235,23),(1463954365730653213,237,3),(2195931548595979730,238,3),
     (1646948661446984706,240,5),(1235211496085238305,242,3),(1852817244127857448,243,3),(1389612933095893014,245,5),
     (2084419399643839502,246,3),(1563314549732879609,248,3),(1172485912299659685,250,37),(1758728868449489518,251,3),
     (1319046651337117105,253,3),(1978569977005675625,254,3),(1483927482754256523,256,5),(2225891224131384649,257,3),
     (1669418418098538417,259,5)]
    (by decide +kernel) lo0_177

set_option maxRecDepth 30000 in
private theorem lo0_227 : 1286461347307741356*2^300+1 ≤ T 0 227 :=
  long_bound
    [(1252063813573903810,261,3),(1878095720360855355,262,7),(1408571790270641484,264,11),(2112857685405962223,265,5),
     (1584643264054471620,267,7),(1188482448040853463,269,5),(1782723672061280045,270,3),(1337042754045959928,272,5),
     (2005564131068939562,273,7),(1504173098301704208,275,13),(2256259647452556269,276,3),(1692194735589417174,278,5),
     (1269146051692062870,280,7),(1903719077538094290,281,7),(1427789308153570578,283,13),(2141683962230355818,284,3),
     (1606262971672766610,286,13),(1204697228754574725,288,7),(1807045843131862074,289,5),(1355284382348896377,291,5),
     (2032926573523344563,292,3),(1524694930142508357,294,5),(2287042395213762490,295,3),(1715281796410321825,297,3),
     (1286461347307741356,299,5)]
    (by decide +kernel) lo0_202

set_option maxRecDepth 30000 in
private theorem lo0_252 : 1982705809609874364*2^339+1 ≤ T 0 252 :=
  long_bound
    [(1929692020961611895,300,3),(1447269015721208919,302,5),(2170903523581813291,303,3),(1628177642686359880,305,3),
     (1221133232014769893,307,3),(1831699848022154835,308,7),(1373774886016616052,310,5),(2060662329024923916,311,5),
     (1545496746768692892,313,11),(1159122560076519522,315,5),(1738683840114778866,316,5),(1304012880086083964,318,3),
     (1956019320129125925,319,17),(1467014490096844338,321,5),(2200521735145266395,322,3),(1650391301358949794,324,7),
     (1237793476019211806,326,3),(1856690214028817637,327,5),(1392517660521613200,329,13),(2088776490782419734,330,5),
     (1566582368086814795,332,3),(1174936776065111051,334,3),(1762405164097666575,335,7),(1321803873073249758,337,5),
     (1982705809609874364,338,5)]
    (by decide +kernel) lo0_227

set_option maxRecDepth 30000 in
private theorem lo0_277 : 1527882021363351924*2^379+1 ≤ T 0 277 :=
  long_bound
    [(1487029357207405718,340,3),(2230544035811108314,341,3),(1672908026858331225,343,7),(1254681020143748400,345,11),
     (1882021530215622582,346,5),(1411516147661716364,348,3),(2117274221492574439,349,3),(1587955666119430750,351,3),
     (1190966749589572992,353,23),(1786450124384359386,354,7),(1339837593288269469,356,7),(2009756389932404170,357,3),
     (1507317292449302706,359,5),(2260975938673954049,360,3),(1695731954005465272,362,5),(1271798965504098821,364,3),
     (1907698448256148089,365,5),(1430773836192110958,367,11),(2146160754288166353,368,5),(1609620565716124655,370,3),
     (1207215424287093375,372,29),(1810823136430639948,373,3),(1358117352322979926,375,3),(2037176028484469625,376,7),
     (1527882021363351924,378,5)]
    (by decide +kernel) lo0_252

set_option maxRecDepth 30000 in
private theorem lo0_302 : 1177392762905501381*2^419+1 ≤ T 0 302 :=
  long_bound
    [(2291823032045027680,379,3),(1718867274033770697,381,17),(1289150455525327843,383,3),(1933725683287991676,384,5),
     (1450294262465993610,386,11),(2175441393698990283,387,7),(1631581045274242708,389,3),(1223685783955681281,391,5),
     (1835528675933521916,392,3),(1376646506950140959,394,3),(2064969760425211383,395,7),(1548727320318907635,397,7),
     (1161545490239180575,399,3),(1742318235358770681,400,5),(1306738676519077950,402,7),(1960108014778616922,403,5),
     (1470081011083962579,405,5),(2205121516625943579,406,5),(1653841137469457459,408,3),(1240380853102092899,410,3),
     (1860571279653138892,411,3),(1395428459739854169,413,5),(2093142689609781210,414,7),(1569857017207335501,416,5),
     (1177392762905501381,418,3)]
    (by decide +kernel) lo0_277

set_option maxRecDepth 30000 in
private theorem lo0_327 : 1814608325458632355*2^458+1 ≤ T 0 327 :=
  long_bound
    [(1766089144358251942,419,3),(1324566858268688794,421,3),(1986850287403033157,422,3),(1490137715552274495,424,13),
     (2235206573328411688,425,3),(1676404929996308655,427,7),(1257303697497231480,429,17),(1885955546245847154,430,5),
     (1414466659684385103,432,5),(2121699989526577447,433,3),(1591274992144933006,435,3),(1193456244108699753,437,5),
     (1790184366163049324,438,3),(1342638274622286813,440,5),(2013957411933430212,441,11),(1510468058950071933,443,7),
     (2265702088425107469,444,11),(1699276566318830489,446,3),(1274457424739122793,448,3),(1911686137108684149,449,5),
     (1433764602831512856,451,5),(2150646904247269130,452,3),(1612985178185451780,454,7),(1209738883639088294,456,3),
     (1814608325458632355,457,3)]
    (by decide +kernel) lo0_302

set_option maxRecDepth 30000 in
private theorem lo0_352 : 1398345343442571175*2^498+1 ≤ T 0 352 :=
  long_bound
    [(1360956244093974256,459,3),(2041434366140960319,460,7),(1531075774605720104,462,3),(2296613661908580031,463,3),
     (1722460246431434994,465,5),(1291845184823576112,467,5),(1937767777235363883,468,5),(1453325832926522856,470,17),
     (2179988749389784270,471,3),(1634991562042337905,473,3),(1226243671531753426,475,3),(1839365507297630049,476,11),
     (1379524130473222535,478,3),(2069286195709833747,479,5),(1551964646782375147,481,3),(1163973485086781143,483,3),
     (1745960227630171601,484,3),(1309470170722628600,486,3),(1964205256083942657,487,5),(1473153942062956915,489,3),
     (2209730913094434879,490,5),(1657298184820825884,492,7),(1242973638615619407,494,5),(1864460457923428957,495,3),
     (1398345343442571175,497,3)]
    (by decide +kernel) lo0_327

set_option maxRecDepth 30000 in
private theorem lo0_377 : 2155142431668621104*2^537+1 ≤ T 0 377 :=
  long_bound
    [(2097518015163855866,498,3),(1573138511372891843,500,3),(1179853883529668771,502,3),(1769780825294503102,503,3),
     (1327335618970877230,505,3),(1991003428456315577,506,3),(1493252571342235656,508,5),(2239878857013353410,509,3),
     (1679909142760014673,511,3),(1259931857070010875,513,7),(1889897785605016299,514,5),(1417423339203761576,516,3),
     (2126135008805642323,517,3),(1594601256604231630,519,3),(1195950942453173683,521,3),(1793926413679759896,522,11),
     (1345444810259819916,524,5),(2018167215389729704,525,3),(1513625411542297173,527,19),(2270438117313445538,528,3),
     (1702828587985084119,530,5),(1277121440988812936,532,3),(1915682161483219365,533,7),(1436761621112414083,535,3),
     (2155142431668621104,536,3)]
    (by decide +kernel) lo0_352

set_option maxRecDepth 30000 in
private theorem lo0_402 : 1660762458486809991*2^577+1 ≤ T 0 402 :=
  long_bound
    [(1616356823751465491,538,3),(1212267617813598878,540,3),(1818401426720397633,541,5),(1363801070040297807,543,5),
     (2045701605060446694,544,7),(1534276203795334626,546,13),(2301414305693001736,547,3),(1726060729269751123,549,3),
     (1294545546952313310,551,7),(1941818320428469643,552,3),(1456363740321351471,554,11),(2184545610482026768,555,3),
     (1638409207861519635,557,11),(1228806905896139677,559,3),(1843210358844209325,560,7),(1382407769133156761,562,3),
     (2073611653699734921,563,5),(1555208740274801182,565,3),(1166406555206100811,567,3),(1749609832809151209,568,7),
     (1312207374606862545,570,11),(1968311061910293645,571,13),(1476233296432720125,573,7),(2214349944649080042,574,5),
     (1660762458486809991,576,5)]
    (by decide +kernel) lo0_377

set_option maxRecDepth 30000 in
private theorem lo0_427 : 1279791025869074673*2^617+1 ≤ T 0 427 :=
  long_bound
    [(1245571843865107407,578,5),(1868357765797660927,579,3),(1401268324348245628,581,3),(2101902486522368025,582,7),
     (1576426864891775841,584,5),(1182320148668831829,586,5),(1773480223003247536,587,3),(1330110167252435638,589,3),
     (1995165250878653360,590,3),(1496373938158989800,592,3),(2244560907238484242,593,3),(1683420680428862146,595,3),
     (1262565510321646320,597,7),(1893848265482469422,598,3),(1420386199111852025,600,3),(2130579298667777775,601,11),
     (1597934474000833065,603,7),(1198450855500624780,605,7),(1797676283250937056,606,7),(1348257212438202675,608,17),
     (2022385818657303955,609,3),(1516789363992977943,611,19),(2275184045989466639,612,3),(1706388034492099907,614,3),
     (1279791025869074673,616,5)]
    (by decide +kernel) lo0_402

set_option maxRecDepth 30000 in
private theorem lo0_452 : 1972425450160217637*2^656+1 ≤ T 0 452 :=
  long_bound
    [(1919686538803611928,617,3),(1439764904102708730,619,7),(2159647356154062873,620,5),(1619735517115546187,622,3),
     (1214801637836659565,624,3),(1822202456754988962,625,7),(1366651842566241712,627,3),(2049977763849362486,628,3),
     (1537483322887021734,630,5),(1153112492165266158,632,5),(1729668738247899208,633,3),(1297251553685923878,635,19),
     (1945877330528885349,636,7),(1459407997896663830,638,3),(2189111996844995626,639,3),(1641833997633746592,641,7),
     (1231375498225309831,643,3),(1847063247337964708,644,3),(1385297435503473365,646,3),(2077946153255209582,647,3),
     (1558459614941407153,649,3),(1168844711206055220,651,7),(1753267066809082626,652,5),(1314950300106811905,654,13),
     (1972425450160217637,655,5)]
    (by decide +kernel) lo0_427

set_option maxRecDepth 30000 in
private theorem lo0_477 : 1519959930097892151*2^696+1 ≤ T 0 477 :=
  long_bound
    [(1479319087620162843,657,5),(2218978631430244179,658,5),(1664233973572682918,660,3),(1248175480179511982,662,3),
     (1872263220269267902,663,3),(1404197415201950689,665,3),(2106296122802925851,666,3),(1579722092102194320,668,17),
     (1184791569076645545,670,7),(1777187353614968158,671,3),(1332890515211225847,673,11),(1999335772816838481,674,7),
     (1499501829612628566,676,5),(2249252744418942760,677,3),(1686939558314206842,679,5),(1265204668735654807,681,3),
     (1897807003103482202,682,3),(1423355252327611629,684,11),(2135032878491417169,685,5),(1601274658868562876,687,5),
     (1200955994151421687,689,3),(1801433991227132255,690,3),(1351075493420349090,692,7),(2026613240130522909,693,5),
     (1519959930097892151,695,5)]
    (by decide +kernel) lo0_452

set_option maxRecDepth 30000 in
private theorem lo0_502 : 1171287963717730990*2^736+1 ≤ T 0 502 :=
  long_bound
    [(2279939895146838194,696,3),(1709954921360128475,698,3),(1282466191020096029,700,3),(1923699286530143965,701,3),
     (1442774464897607757,703,5),(2164161697346411085,704,11),(1623121273009808205,706,7),(1217340954757356143,708,3),
     (1826011432136034063,709,5),(1369508574102025516,711,3),(2054262861153037991,712,3),(1540697145864778262,714,3),
     (1155522859398583530,716,11),(1733284289097874744,717,3),(1299963216823406028,719,7),(1949944825235108976,720,5),
     (1462458618926331546,722,7),(2193687928389497010,723,7),(1645265946292122739,725,3),(1233949459719092047,727,3),
     (1850924189578637513,728,3),(1388193142183977776,730,3),(2082289713275966625,731,7),(1561717284956974737,733,7),
     (1171287963717730990,735,3)]
    (by decide +kernel) lo0_477

set_option maxRecDepth 30000 in
private theorem lo0_527 : 1805199553993068221*2^775+1 ≤ T 0 527 :=
  long_bound
    [(1756931945576596446,736,5),(1317698959182447126,738,11),(1976548438773669916,739,3),(1482411329080252222,741,3),
     (2223616993620377687,742,3),(1667712745215282894,744,7),(1250784558911461970,746,3),(1876176838367192908,747,3),
     (1407132628775394225,749,7),(2110698943163091146,750,3),(1583024207372318355,752,11),(1187268155529238679,754,3),
     (1780902233293857028,755,3),(1335676674970392534,757,5),(2003515012455588264,758,5),(1502636259341691191,760,3),
     (2253954389012536192,761,3),(1690465791759402141,763,5),(1267849343819551417,765,3),(1901774015729326001,766,3),
     (1426330511796994221,768,5),(2139495767695491298,769,3),(1604621825771617690,771,3),(1203466369328712514,773,3),
     (1805199553993068221,774,3)]
    (by decide +kernel) lo0_502

set_option maxRecDepth 30000 in
private theorem lo0_552 : 1391094901800807797*2^815+1 ≤ T 0 552 :=
  long_bound
    [(1353899665494800810,776,3),(2030849498242200792,777,7),(1523137123681650342,779,5),(2284705685522475426,780,5),
     (1713529264141856207,782,3),(1285146948106391834,784,3),(1927720422159587643,785,5),(1445790316619690328,787,17),
     (2168685474929535443,788,3),(1626514106197149665,790,3),(1219885579647861915,792,11),(1829828369471792767,793,3),
     (1372371277103844465,795,11),(2058556915655765804,796,3),(1543917686741823840,798,7),(1157938265056367658,800,5),
     (1736907397584551050,801,3),(1302680548188413245,803,3),(1954020822282619731,804,5),(1465515616711964720,806,3),
     (2198273425067947035,807,11),(1648705068800960209,809,3),(1236528801600719665,811,3),(1854793202401078010,812,3),
     (1391094901800807797,814,3)]
    (by decide +kernel) lo0_527

set_option maxRecDepth 30000 in
private theorem lo0_577 : 2143967985739525137*2^854+1 ≤ T 0 577 :=
  long_bound
    [(2086642352701211568,815,7),(1564981764525908655,817,7),(1173736323394431270,819,11),(1760604485091646803,820,5),
     (1320453363818734922,822,3),(1980680045728102221,823,5),(1485510034296076455,825,7),(2228265051444114315,826,7),
     (1671198788583085734,828,17),(1253399091437314091,830,3),(1880098637155971051,831,5),(1410073977866978278,833,3),
     (2115110966800467281,834,3),(1586333225100350384,836,3),(1189749918825262134,838,5),(1784624878237893090,839,19),
     (1338468658678419307,841,3),(2007702988017628734,842,5),(1505777241013221215,844,3),(2258665861519831615,845,3),
     (1693999396139873707,847,3),(1270499547104905143,849,5),(1905749320657357382,850,3),(1429311990493017236,852,3),
     (2143967985739525137,853,7)]
    (by decide +kernel) lo0_552

set_option maxRecDepth 30000 in
private theorem lo0_602 : 1652151380155865662*2^894+1 ≤ T 0 602 :=
  long_bound
    [(1607975989304643637,855,3),(1205981991978482559,857,5),(1808972987967723054,858,5),(1356729740975791326,860,5),
     (2035094611463686879,861,3),(1526320958597765067,863,5),(2289481437896647308,864,5),(1717111078422485289,866,5),
     (1287833308816863539,868,3),(1931749963225294899,869,5),(1448812472418971100,871,13),(2173218708628456574,872,3),
     (1629914031471341697,874,5),(1222435523603506161,876,5),(1833653285405259208,877,3),(1375239964053944212,879,3),
     (2062859946080916149,880,3),(1547144959560686427,882,5),(1160358719670514808,884,3),(1740538079505771712,885,3),
     (1305403559629327863,887,7),(1958105339443991243,888,3),(1468579004582992926,890,11),(2202868506874488382,891,3),
     (1652151380155865662,893,3)]
    (by decide +kernel) lo0_577

set_option maxRecDepth 30000 in
private theorem lo0_627 : 1273155290147398519*2^934+1 ≤ T 0 627 :=
  long_bound
    [(1239113535116899131,895,5),(1858670302675348478,896,3),(1394002727006511209,898,3),(2091004090509766140,899,7),
     (1568253067882324368,901,5),(1176189800911743000,903,11),(1764284701367614316,904,3),(1323213526025710587,906,5),
     (1984820289038565786,907,5),(1488615216778924324,909,3),(2232922825168385825,910,3),(1674692118876289316,912,3),
     (1256019089157216984,914,5),(1884028633735825206,915,5),(1413021475301868223,917,3),(2119532212952802260,918,3),
     (1589649159714601550,920,3),(1192236869785951014,922,5),(1788355304678926498,923,3),(1341266478509194569,925,5),
     (2011899717763791636,926,7),(1508924788322843033,928,3),(2263387182484264480,929,3),(1697540386863198100,931,3),
     (1273155290147398519,933,3)]
    (by decide +kernel) lo0_602

set_option maxRecDepth 30000 in
private theorem lo0_652 : 1962198394528935833*2^973+1 ≤ T 0 652 :=
  long_bound
    [(1909732935221097434,934,3),(1432299701415822455,936,3),(2148449552123733363,937,5),(1611337164092799948,939,13),
     (1208502873069599838,941,5),(1812754309604399327,942,3),(1359565732203299078,944,3),(2039348598304948545,945,7),
     (1529511448728711250,947,3),(2294267173093066149,948,7),(1720700379819799532,950,3),(1290525284864849616,952,5),
     (1935787927297274344,953,3),(1451840945472955332,955,5),(2177761418209432809,956,7),(1633321063657074396,958,7),
     (1224990797742805473,960,5),(1837486196614207819,961,3),(1378114647460655295,963,7),(2067171971190982289,964,3),
     (1550378978393236382,966,3),(1162784233794926096,968,3),(1744176350692388838,969,5),(1308132263019290826,971,5),
     (1962198394528935833,972,3)]
    (by decide +kernel) lo0_627

set_option maxRecDepth 30000 in
private theorem lo0_677 : 1512078914994798695*2^1013+1 ≤ T 0 677 :=
  long_bound
    [(1471648795896701580,974,7),(2207473193845052317,975,3),(1655604895383788629,977,3),(1241703671537841043,979,3),
     (1862555507306761094,980,3),(1396916630480070617,982,3),(2095374945720105718,983,3),(1571531209290078994,985,3),
     (1178648406967558408,987,3),(1767972610451337524,988,3),(1325979457838502731,990,3),(1988969186757753865,991,3),
     (1491726890068313502,993,7),(2237590335102470249,994,3),(1678192751326852593,996,5),(1258644563495139416,998,3),
     (1887966845242708987,999,3),(1415975133932030745,1001,11),(2123962700898045501,1002,17),(1592972025673533918,1004,5),
     (1194729019255150274,1006,3),(1792093528882724946,1007,5),(1344070146662043634,1009,3),(2016105219993065000,1010,3),
     (1512078914994798695,1012,3)]
    (by decide +kernel) lo0_652

set_option maxRecDepth 30000 in
private theorem lo0_702 : 1165214818005564518*2^1053+1 ≤ T 0 702 :=
  long_bound
    [(2268118372492197289,1013,3),(1701088779369147525,1015,11),(1275816584526860202,1017,7),(1913724876790289621,1018,3),
     (1435293657592716948,1020,5),(2152940486389075408,1021,3),(1614705364791806490,1023,17),(1211029023593854665,1025,7),
     (1816543535390781702,1026,5),(1362407651543084781,1028,5),(2043611477314626448,1029,3),(1532708607985969702,1031,3),
     (2299062911978953286,1032,3),(1724297183984214290,1034,3),(1293222887988160445,1036,3),(1939834331982240358,1037,3),
     (1454875748986680175,1039,3),(2182313623480019900,1040,3),(1636735217610014270,1042,3),(1227551413207509878,1044,3),
     (1841327119811264605,1045,3),(1380995339858448021,1047,5),(2071493009787671360,1048,3),(1553619757340752781,1050,3),
     (1165214818005564518,1052,3)]
    (by decide +kernel) lo0_677

set_option maxRecDepth 30000 in
private theorem lo0_727 : 1795839567149067018*2^1092+1 ≤ T 0 727 :=
  long_bound
    [(1747822227008346712,1053,3),(1310866670256259758,1055,7),(1966300005384389033,1056,3),(1474725004038291636,1058,13),
     (2212087506057437395,1059,3),(1659065629543077723,1061,5),(1244299222157306991,1063,5),(1866448833235960254,1064,11),
     (1399836624926970096,1066,17),(2099754937390455105,1067,7),(1574816203042841077,1069,3),(1181112152282130331,1071,3),
     (1771668228423195434,1072,3),(1328751171317396514,1074,5),(1993126756976093446,1075,3),(1494845067732070074,1077,5),
     (2242267601598105015,1078,7),(1681700701198578744,1080,17),(1261275525898934031,1082,11),(1891913288848401046,1083,3),
     (1418934966636300459,1085,5),(2128402449954450185,1086,3),(1596301837465837551,1088,5),(1197226378099378074,1090,5),
     (1795839567149067018,1091,7)]
    (by decide +kernel) lo0_702

set_option maxRecDepth 30000 in
private theorem lo0_752 : 1383882053808014017*2^1132+1 ≤ T 0 752 :=
  long_bound
    [(1346879675361800250,1093,13),(2020319513042700056,1094,3),(1515239634782025008,1096,3),(2272859452173037138,1097,3),
     (1704644589129777775,1099,3),(1278483441847333297,1101,3),(1917725162770999785,1102,11),(1438293872078249174,1104,3),
     (2157440808117373702,1105,3),(1618080606088030266,1107,5),(1213560454566022029,1109,5),(1820340681849032421,1110,7),
     (1365255511386773975,1112,3),(2047883267080160460,1113,7),(1535912450310119991,1115,5),(2303868675465179871,1116,5),
     (1727901506598884589,1118,5),(1295926129949163408,1120,5),(1943889194923744324,1121,3),(1457916896192805790,1123,3),
     (2186875344289208675,1124,3),(1640156508216905991,1126,7),(1230117381162679319,1128,3),(1845176071744018810,1129,3),
     (1383882053808014017,1131,3)]
    (by decide +kernel) lo0_727

set_option maxRecDepth 30000 in
private theorem lo0_777 : 2132851479480643206*2^1171+1 ≤ T 0 777 :=
  long_bound
    [(2075823080712019464,1132,17),(1556867310534013881,1134,17),(1167650482900510134,1136,13),(1751475724350764718,1137,5),
     (1313606793263073276,1139,5),(1970410189894609839,1140,17),(1477807642420957347,1142,5),(2216711463631435680,1143,11),
     (1662533597723576272,1145,3),(1246900198292681503,1147,3),(1870350297439021839,1148,11),(1402762723079266319,1150,3),
     (2104144084618899151,1151,3),(1578108063464174073,1153,5),(1183581047598128766,1155,5),(1775371571397192764,1156,3),
     (1331528678547894464,1158,3),(1997293017821841643,1159,3),(1497969763366379745,1161,7),(2246954645049569421,1162,7),
     (1685215983787176224,1164,3),(1263911987840381895,1166,11),(1895867981760572397,1167,5),(1421900986320428959,1169,3),
     (2132851479480643206,1170,11)]
    (by decide +kernel) lo0_752

set_option maxRecDepth 30000 in
private theorem lo0_802 : 1643584950395584407*2^1211+1 ≤ T 0 802 :=
  long_bound
    [(1599638609610481539,1172,13),(1199728957207859777,1174,3),(1799593435811789590,1175,3),(1349695076858841909,1177,5),
     (2024542615288262550,1178,7),(1518406961466196344,1180,7),(2277610442199294462,1181,11),(1708207831649470741,1183,3),
     (1281155873737102537,1185,3),(1921733810605653200,1186,3),(1441300357954239593,1188,3),(2161950536931359049,1189,5),
     (1621462902698519193,1191,11),(1216097177023889302,1193,3),(1824145765535833952,1194,3),(1368109324151875383,1196,5),
     (2052163986227812995,1197,7),(1539122989670859183,1199,13),(1154342242253142820,1201,3),(1731513363379713704,1202,3),
     (1298635022534785251,1204,5),(1947952533802177569,1205,5),(1460964400351632283,1207,3),(2191446600527447105,1208,3),
     (1643584950395584407,1210,5)]
    (by decide +kernel) lo0_777

set_option maxRecDepth 30000 in
private theorem lo0_827 : 1266553960815241802*2^1251+1 ≤ T 0 827 :=
  long_bound
    [(1232688712796687676,1212,5),(1849033069195031434,1213,3),(1386774801896273538,1215,11),(2080162202844409809,1216,11),
     (1560121652133306900,1218,7),(1170091239099979961,1220,3),(1755136858649969008,1221,3),(1316352643987476040,1223,3),
     (1974528965981213954,1224,3),(1480896724485910134,1226,5),(2221345086728865103,1227,3),(1666008815046648207,1229,7),
     (1249506611284986151,1231,3),(1874259916927478763,1232,5),(1405694937695608937,1234,3),(2108542406543412778,1235,3),
     (1581406804907559177,1237,11),(1186055103680667553,1239,3),(1779082655521001030,1240,3),(1334311991640750567,1242,5),
     (2001467987461125807,1243,5),(1501100990595842869,1245,3),(2251651485893763834,1246,5),(1688738614420322493,1248,5),
     (1266553960815241802,1250,3)]
    (by decide +kernel) lo0_802

set_option maxRecDepth 30000 in
private theorem lo0_852 : 1952024366334923254*2^1290+1 ≤ T 0 852 :=
  long_bound
    [(1899830941222862617,1251,3),(1424873205917146749,1253,5),(2137309808875719539,1254,3),(1602982356656789609,1256,3),
     (1202236767492591557,1258,3),(1803355151238887131,1259,3),(1352516363429165248,1261,3),(2028774545143745921,1262,3),
     (1521580908857808758,1264,3),(2282371363286712939,1265,5),(1711778522465032917,1267,5),(1283833891848774564,1269,5),
     (1925750837773161840,1270,13),(1444313128329871149,1272,11),(2166469692494806549,1273,3),(1624852269371104590,1275,11),
     (1218639202028328253,1277,3),(1827958803042491714,1278,3),(1370969102281868693,1280,3),(2056453653422802573,1281,5),
     (1542340240067101863,1283,17),(1156755180050325570,1285,7),(1735132770075488304,1286,5),(1301349577556615600,1288,3),
     (1952024366334923254,1289,3)]
    (by decide +kernel) lo0_827

set_option maxRecDepth 30000 in
private theorem lo0_877 : 1504238763073553553*2^1330+1 ≤ T 0 877 :=
  long_bound
    [(1464018274751192266,1291,3),(2196027412126788384,1292,7),(1647020559095091135,1294,7),(1235265419321317731,1296,5),
     (1852898128981976355,1297,11),(1389673596736481272,1299,3),(2084510395104721871,1300,3),(1563382796328541391,1302,3),
     (1172537097246405504,1304,7),(1758805645869608242,1305,3),(1319104234402205883,1307,7),(1978656351603308750,1308,3),
     (1483992263702481227,1310,3),(2225988395553720342,1311,5),(1669491296665290130,1313,3),(1252118472498966996,1315,5),
     (1878177708748450358,1316,3),(1408633281561337166,1318,3),(2112949922342005023,1319,7),(1584712441756503033,1321,5),
     (1188534331317376695,1323,7),(1782801496976064653,1324,3),(1337101122732048471,1326,11),(2005651684098072031,1327,3),
     (1504238763073553553,1329,5)]
    (by decide +kernel) lo0_852

set_option maxRecDepth 30000 in
private theorem lo0_902 : 1159173161645269134*2^1370+1 ≤ T 0 902 :=
  long_bound
    [(2256358144610330280,1330,11),(1692268608457747139,1332,3),(1269201456343310010,1334,11),(1903802184514964871,1335,5),
     (1427851638386223550,1337,3),(2141777457579335169,1338,5),(1606333093184501088,1340,5),(1204749819888375692,1342,3),
     (1807124729832562647,1343,5),(1355343547374420937,1345,3),(2033015321061631397,1346,3),(1524761490796223186,1348,3),
     (2287142236194334645,1349,3),(1715356677145750261,1351,3),(1286517507859312510,1353,3),(1929776261788967757,1354,5),
     (1447332196341725381,1356,3),(2170998294512587795,1357,3),(1628248720884440586,1359,5),(1221186540663330349,1361,3),
     (1831779810994995296,1362,3),(1373834858246246435,1364,3),(2060752287369369648,1365,5),(1545564215527027036,1367,3),
     (1159173161645269134,1369,5)]
    (by decide +kernel) lo0_877

set_option maxRecDepth 30000 in
private theorem lo0_927 : 1786528111977638910*2^1409+1 ≤ T 0 927 :=
  long_bound
    [(1738759742467903541,1370,3),(1304069806850926095,1372,7),(1956104710276389118,1373,3),(1467078532707291361,1375,3),
     (2200617799060937019,1376,17),(1650463349295702761,1378,3),(1237847511971776785,1380,7),(1856771267957664472,1381,3),
     (1392578450968247808,1383,7),(2088867676452371213,1384,3),(1566650757339278079,1386,5),(1174988068004458064,1388,3),
     (1762482102006684939,1389,5),(1321861576505013586,1391,3),(1982792364757518545,1392,3),(1487094273568138719,1394,5),
     (2230641410352207990,1395,11),(1672981057764155490,1397,19),(1254735793323116371,1399,3),(1882103689984674494,1400,3),
     (1411577767488505722,1402,5),(2117366651232758086,1403,3),(1588024988424568444,1405,3),(1191018741318425943,1407,29),
     (1786528111977638910,1408,11)]
    (by decide +kernel) lo0_902

set_option maxRecDepth 30000 in
private theorem lo0_952 : 1376706604540549815*2^1449+1 ≤ T 0 952 :=
  long_bound
    [(1339896083983228646,1410,3),(2009844125974842951,1411,5),(1507383094481132157,1413,7),(2261074641721697841,1414,7),
     (1695805981291273331,1416,3),(1271854485968454944,1418,3),(1907781728952682248,1419,7),(1430836296714511213,1421,3),
     (2146254445071765792,1422,5),(1609690833803823801,1424,5),(1207268125352867766,1426,11),(1810902188029300726,1427,3),
     (1358176641021975123,1429,5),(2037264961532962547,1430,3),(1527948721149719564,1432,3),(2291923081724579154,1433,5),
     (1718942311293433591,1435,3),(1289206733470075144,1437,3),(1933810100205109385,1438,3),(1450357575153831845,1440,3),
     (2175536362730747242,1441,3),(1631652272048060190,1443,13),(1223739204036044733,1445,5),(1835608806054066749,1446,3),
     (1376706604540549815,1448,17)]
    (by decide +kernel) lo0_927

set_option maxRecDepth 30000 in
private theorem lo0_977 : 2121792612473925870*2^1488+1 ≤ T 0 977 :=
  long_bound
    [(2065059906810824358,1449,5),(1548794930108117443,1451,3),(1161596197581087955,1453,3),(1742394296371631634,1454,5),
     (1306795722278723190,1456,7),(1960193583418084467,1457,7),(1470145187563563076,1459,3),(2205217781345344484,1460,3),
     (1653913336009007889,1462,5),(1240435002006755618,1464,3),(1860652503010133347,1465,3),(1395489377257599282,1467,5),
     (2093234065886398395,1468,13),(1569925549414797876,1470,19),(1177444162061098095,1472,13),(1766166243091646848,1473,3),
     (1324624682318735130,1475,7),(1986937023478101611,1476,3),(1490202767608575365,1478,3),(2235304151412862462,1479,3),
     (1676478113559646737,1481,7),(1257358585169734741,1483,3),(1886037877754602094,1484,3),(1414528408315950969,1486,5),
     (2121792612473925870,1487,11)]
    (by decide +kernel) lo0_952

set_option maxRecDepth 30000 in
private theorem lo0_1002 : 1635062937702463213*2^1528+1 ≤ T 0 1002 :=
  long_bound
    [(1591344459355444117,1489,3),(1193508344516581648,1491,3),(1790262516774872274,1492,7),(1342696887581153532,1494,5),
     (2014045331371730266,1495,3),(1510533998528797360,1497,3),(2265800997793195769,1498,3),(1699350748344896658,1500,5),
     (1274513061258671280,1502,7),(1911769591888006806,1503,5),(1433827193916005007,1505,17),(2150740790874007256,1506,3),
     (1613055593155505411,1508,3),(1209791694866625822,1510,5),(1814687542299938421,1511,5),(1361015656724953650,1513,7),
     (2041523485087430099,1514,3),(1531142613815571414,1516,23),(2296713920723356374,1517,5),(1722535440542517231,1519,5),
     (1291901580406885534,1521,3),(1937852370610327914,1522,5),(1453389277957745163,1524,5),(2180083916936617644,1525,5),
     (1635062937702463213,1527,3)]
    (by decide +kernel) lo0_977

set_option maxRecDepth 30000 in
private theorem lo0_1027 : 1259986859474969980*2^1568+1 ≤ T 0 1027 :=
  long_bound
    [(1226297203276846614,1529,5),(1839445804915269341,1530,3),(1379584353686451854,1532,3),(2069376530529677175,1533,7),
     (1552032397897256938,1535,3),(1164024298422942582,1537,7),(1746036447634413797,1538,3),(1309527335725807604,1540,3),
     (1964291003588711347,1541,3),(1473218252691533025,1543,13),(2209827379037299380,1544,7),(1657370534277974450,1546,3),
     (1243027900708480010,1548,3),(1864541851062719880,1549,11),(1398406388297039235,1551,7),(2097609582445558583,1552,3),
     (1573207186834168691,1554,3),(1179905390125625790,1556,7),(1769858085188438532,1557,13),(1327393563891328683,1559,37),
     (1991090345836992971,1560,3),(1493317759377743927,1562,3),(2239976639066615211,1563,5),(1679982479299961350,1565,3),
     (1259986859474969980,1567,3)]
    (by decide +kernel) lo0_1002

set_option maxRecDepth 30000 in
private theorem lo0_1052 : 1941903090630134285*2^1607+1 ≤ T 0 1052 :=
  long_bound
    [(1889980289212454369,1568,3),(1417485216909340712,1570,3),(2126227825364011015,1571,3),(1594670869023007957,1573,3),
     (1196003151767255746,1575,3),(1794004727650882560,1576,17),(1345503545738161836,1578,17),(2018255318607242082,1579,5),
     (1513691488955430769,1581,3),(2270537233433145132,1582,5),(1702902925074858138,1584,5),(1277177193806143197,1586,5),
     (1915765790709214686,1587,5),(1436824343031909483,1589,5),(2155236514547864189,1590,3),(1616427385910897814,1592,7),
     (1212320539433173346,1594,3),(1818480809149759392,1595,5),(1363860606862319169,1597,5),(2045790910293477596,1598,3),
     (1534343182720107570,1600,11),(2301514774080161319,1601,5),(1726136080560120945,1603,11),(1294602060420090409,1605,3),
     (1941903090630134285,1606,3)]
    (by decide +kernel) lo0_1027

set_option maxRecDepth 30000 in
private theorem lo0_1077 : 1496439262457950917*2^1647+1 ≤ T 0 1077 :=
  long_bound
    [(1456427317972600365,1608,11),(2184640976958900418,1609,3),(1638480732719175156,1611,5),(1228860549539381169,1613,5),
     (1843290824309071752,1614,5),(1382468118231803316,1616,5),(2073702177347704593,1617,5),(1555276633010778192,1619,5),
     (1166457474758083300,1621,3),(1749686212137124902,1622,5),(1312264659102842736,1624,5),(1968396988654263868,1625,3),
     (1476297741490697136,1627,5),(2214446612236045601,1628,3),(1660834959177034136,1630,3),(1245626219382773439,1632,7),
     (1868439329074160140,1633,3),(1401329496805619715,1635,13),(2101994245208429048,1636,3),(1576495683906321201,1638,7),
     (1182371762929740623,1640,3),(1773557644394610072,1641,13),(1330168233295957408,1643,3),(1995252349943934795,1644,11),
     (1496439262457950917,1646,5)]
    (by decide +kernel) lo0_1052

set_option maxRecDepth 30000 in
private theorem lo0_1102 : 1153162831364077919*2^1687+1 ≤ T 0 1102 :=
  long_bound
    [(2244658893686925553,1647,3),(1683494170265193409,1649,3),(1262620627698894913,1651,3),(1893930941548342275,1652,7),
     (1420448206161256640,1654,3),(2130672309241884891,1655,5),(1598004231931413568,1657,3),(1198503173948559856,1659,3),
     (1797754760922839663,1660,3),(1348316070692129267,1662,3),(2022474106038193783,1663,3),(1516855579528645008,1665,5),
     (2275283369292967334,1666,3),(1706462526969724748,1668,3),(1279846895227293227,1670,3),(1919770342840939156,1671,3),
     (1439827757130703042,1673,3),(2159741635696054289,1674,3),(1619806226772039876,1676,5),(1214854670079029790,1678,17),
     (1822282005118544578,1679,3),(1366711503838907815,1681,3),(2050067255758361219,1682,3),(1537550441818770575,1684,3),
     (1153162831364077919,1686,3)]
    (by decide +kernel) lo0_1077

set_option maxRecDepth 30000 in
private theorem lo0_1127 : 1777264936841342965*2^1726+1 ≤ T 0 1127 :=
  long_bound
    [(1729744247046116871,1687,5),(1297308185284587432,1689,17),(1945962277926880937,1690,3),(1459471708445160600,1692,7),
     (2189207562667740849,1693,5),(1641905672000805087,1695,5),(1231429254000603648,1697,5),(1847143881000905256,1698,13),
     (1385357910750678783,1700,5),(2078036866126018035,1701,11),(1558527649594512892,1703,3),(1168895737195884202,1705,3),
     (1753343605793825601,1706,11),(1315007704345369070,1708,3),(1972511556518053549,1709,3),(1479383667388539781,1711,3),
     (2219075501082807984,1712,13),(1664306625812105655,1714,11),(1248229969359079118,1716,3),(1872344954038618380,1717,11),
     (1404258715528963420,1719,3),(2106388073293444158,1720,5),(1579791054970083081,1722,11),(1184843291227562129,1724,3),
     (1777264936841342965,1725,3)]
    (by decide +kernel) lo0_1102

set_option maxRecDepth 30000 in
private theorem lo0_1152 : 1369568360085476754*2^1766+1 ≤ T 0 1152 :=
  long_bound
    [(1332948702631006440,1727,13),(1999423053946509183,1728,5),(1499567290459881335,1730,3),(2249350935689821920,1731,23),
     (1687013201767366278,1733,5),(1265259901325524537,1735,3),(1897889851988285814,1736,13),(1423417388991211574,1738,3),
     (2135126083486817317,1739,3),(1601344562615112954,1741,5),(1201008421961334490,1743,3),(1801512632942001413,1744,3),
     (1351134474706501022,1746,3),(2026701712059751050,1747,13),(1520026284044812692,1749,7),(2280039426067218404,1750,3),
     (1710029569550411639,1752,3),(1282522177162807964,1754,3),(1923783265744211832,1755,5),(1442837449308158859,1757,5),
     (2164256173962237515,1758,3),(1623192130471677105,1760,7),(1217394097853757561,1762,7),(1826091146780635833,1763,11),
     (1369568360085476754,1765,5)]
    (by decide +kernel) lo0_1127

set_option maxRecDepth 30000 in
private theorem lo0_1177 : 2110791085858979934*2^1805+1 ≤ T 0 1177 :=
  long_bound
    [(2054352540128213052,1766,5),(1540764405096158175,1768,7),(1155573303822118454,1770,3),(1733359955733174847,1771,3),
     (1300019966799880857,1773,7),(1950029950199821179,1774,5),(1462522462649865555,1776,7),(2193783693974796039,1777,5),
     (1645337770481096883,1779,7),(1234003327860822292,1781,3),(1851004991791233215,1782,3),(1388253743843424785,1784,3),
     (2082380615765136775,1785,3),(1561785461823852535,1787,3),(1171339096367887888,1789,3),(1757008644551831462,1790,3),
     (1317756483413871801,1792,5),(1976634725120807269,1793,3),(1482476043840604725,1795,7),(2223714065760906819,1796,7),
     (1667785549320678470,1798,3),(1250839161990508809,1800,17),(1876258742985761997,1801,11),(1407194057239321497,1803,5),
     (2110791085858979934,1804,7)]
    (by decide +kernel) lo0_1152

set_option maxRecDepth 30000 in
theorem lo0_1202 : 1626585111773341274*2^1845+1 ≤ T 0 1202 :=
  long_bound
    [(1583093314394234885,1806,3),(1187319985795675839,1808,7),(1780979978693512183,1809,3),(1335734984020133911,1811,3),
     (2003602476030199286,1812,3),(1502701857022647390,1814,7),(2254052785533969676,1815,3),(1690539589150476655,1817,3),
     (1267904691862857360,1819,7),(1901857037794285923,1820,5),(1426392778345713935,1822,3),(2139589167518570400,1823,17),
     (1604691875638927537,1825,3),(1203518906729194998,1827,17),(1805278360093791851,1828,3),(1353958770070343550,1830,7),
     (2030938155105514453,1831,3),(1523203616329135609,1833,3),(2284805424493701012,1834,5),(1713604068370275411,1836,5),
     (1285203051277704716,1838,3),(1927804576916556867,1839,5),(1445853432687416502,1841,13),(2168780149031123634,1842,5),
     (1626585111773341274,1844,3)]
    (by decide +kernel) lo0_1177

end A229609_R0_H1

theorem OMA.solution : OMA.R_oeis_a229609_R2_H1_R1_H1_R1.H1 :=
  A229609_R0_H1.lo0_1202
