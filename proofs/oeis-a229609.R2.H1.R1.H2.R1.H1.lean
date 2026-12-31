import OMAReductions.R_oeis_a229609_R2_H1_R1_H2_R1

namespace A229609_R1_H1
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
private def p139 := small 139
private def p149 := small 149
private def p151 := small 151
private def p157 := small 157
private def p167 := small 167
private def p173 := small 173
private def p179 := small 179
private def p181 := small 181
private def p191 := small 191
private def p211 := small 211
private def p223 := small 223
private def p227 := small 227
private def p229 := small 229
private def p233 := small 233
private def p239 := small 239
private def p241 := small 241
private def p257 := small 257
private def p263 := small 263
private def p269 := small 269
private def p271 := small 271
private def p277 := small 277
private def p293 := small 293
private def p307 := small 307
private def p311 := small 311
private def p313 := small 313
private def p317 := small 317
private def p331 := small 331
private def p347 := small 347
private def p349 := small 349
private def p373 := small 373
private def p379 := small 379
private def p383 := small 383
private def p397 := small 397
private def p463 := small 463
private def p467 := small 467
private def p499 := small 499
private def p509 := small 509
private def p523 := small 523
private def p541 := small 541
private def p547 := small 547
private def p569 := small 569
private def p571 := small 571
private def p619 := small 619
private def p647 := small 647
private def p683 := small 683
private def p701 := small 701
private def p719 := small 719
private def p769 := small 769
private def p773 := small 773
private def p809 := small 809
private def p859 := small 859
private def p863 := small 863
private def p883 := small 883
private def p887 := small 887
private def p929 := small 929
private def p937 := small 937
private def p977 := small 977
private def p1013 := certified 1013 3 [(p2, 2), (p11, 1), (p23, 1)]
private def p1019 := certified 1019 2 [(p2, 1), (p509, 1)]
private def p1021 := certified 1021 10 [(p2, 2), (p3, 1), (p5, 1), (p17, 1)]
private def p1049 := certified 1049 3 [(p2, 3), (p131, 1)]
private def p1087 := certified 1087 3 [(p2, 1), (p3, 1), (p181, 1)]
private def p1097 := certified 1097 3 [(p2, 3), (p137, 1)]
private def p1103 := certified 1103 5 [(p2, 1), (p19, 1), (p29, 1)]
private def p1181 := certified 1181 7 [(p2, 2), (p5, 1), (p59, 1)]
private def p1277 := certified 1277 2 [(p2, 2), (p11, 1), (p29, 1)]
private def p1303 := certified 1303 6 [(p2, 1), (p3, 1), (p7, 1), (p31, 1)]
private def p1373 := certified 1373 2 [(p2, 2), (p7, 3)]
private def p1399 := certified 1399 13 [(p2, 1), (p3, 1), (p233, 1)]
private def p1409 := certified 1409 3 [(p2, 7), (p11, 1)]
private def p1439 := certified 1439 7 [(p2, 1), (p719, 1)]
private def p1481 := certified 1481 3 [(p2, 3), (p5, 1), (p37, 1)]
private def p1511 := certified 1511 11 [(p2, 1), (p5, 1), (p151, 1)]
private def p1597 := certified 1597 11 [(p2, 2), (p3, 1), (p7, 1), (p19, 1)]
private def p1609 := certified 1609 7 [(p2, 3), (p3, 1), (p67, 1)]
private def p1657 := certified 1657 11 [(p2, 3), (p3, 2), (p23, 1)]
private def p1663 := certified 1663 3 [(p2, 1), (p3, 1), (p277, 1)]
private def p1669 := certified 1669 2 [(p2, 2), (p3, 1), (p139, 1)]
private def p1709 := certified 1709 3 [(p2, 2), (p7, 1), (p61, 1)]
private def p1747 := certified 1747 2 [(p2, 1), (p3, 2), (p97, 1)]
private def p1759 := certified 1759 6 [(p2, 1), (p3, 1), (p293, 1)]
private def p1879 := certified 1879 6 [(p2, 1), (p3, 1), (p313, 1)]
private def p1901 := certified 1901 2 [(p2, 2), (p5, 2), (p19, 1)]
private def p1993 := certified 1993 5 [(p2, 3), (p3, 1), (p83, 1)]
private def p1999 := certified 1999 3 [(p2, 1), (p3, 3), (p37, 1)]
private def p2027 := certified 2027 2 [(p2, 1), (p1013, 1)]
private def p2137 := certified 2137 10 [(p2, 3), (p3, 1), (p89, 1)]
private def p2243 := certified 2243 2 [(p2, 1), (p19, 1), (p59, 1)]
private def p2333 := certified 2333 2 [(p2, 2), (p11, 1), (p53, 1)]
private def p2357 := certified 2357 2 [(p2, 2), (p19, 1), (p31, 1)]
private def p2393 := certified 2393 3 [(p2, 3), (p13, 1), (p23, 1)]
private def p2677 := certified 2677 2 [(p2, 2), (p3, 1), (p223, 1)]
private def p2689 := certified 2689 19 [(p2, 7), (p3, 1), (p7, 1)]
private def p2719 := certified 2719 3 [(p2, 1), (p3, 2), (p151, 1)]
private def p2729 := certified 2729 3 [(p2, 3), (p11, 1), (p31, 1)]
private def p2803 := certified 2803 2 [(p2, 1), (p3, 1), (p467, 1)]
private def p2819 := certified 2819 2 [(p2, 1), (p1409, 1)]
private def p2861 := certified 2861 2 [(p2, 2), (p5, 1), (p11, 1), (p13, 1)]
private def p2963 := certified 2963 2 [(p2, 1), (p1481, 1)]
private def p2969 := certified 2969 3 [(p2, 3), (p7, 1), (p53, 1)]
private def p3169 := certified 3169 7 [(p2, 5), (p3, 2), (p11, 1)]
private def p3301 := certified 3301 6 [(p2, 2), (p3, 1), (p5, 2), (p11, 1)]
private def p3319 := certified 3319 6 [(p2, 1), (p3, 1), (p7, 1), (p79, 1)]
private def p3359 := certified 3359 11 [(p2, 1), (p23, 1), (p73, 1)]
private def p3407 := certified 3407 5 [(p2, 1), (p13, 1), (p131, 1)]
private def p3491 := certified 3491 2 [(p2, 1), (p5, 1), (p349, 1)]
private def p3517 := certified 3517 2 [(p2, 2), (p3, 1), (p293, 1)]
private def p3673 := certified 3673 5 [(p2, 3), (p3, 3), (p17, 1)]
private def p3727 := certified 3727 3 [(p2, 1), (p3, 4), (p23, 1)]
private def p3803 := certified 3803 2 [(p2, 1), (p1901, 1)]
private def p3907 := certified 3907 2 [(p2, 1), (p3, 2), (p7, 1), (p31, 1)]
private def p3923 := certified 3923 2 [(p2, 1), (p37, 1), (p53, 1)]
private def p4099 := certified 4099 2 [(p2, 1), (p3, 1), (p683, 1)]
private def p4177 := certified 4177 5 [(p2, 4), (p3, 2), (p29, 1)]
private def p4217 := certified 4217 3 [(p2, 3), (p17, 1), (p31, 1)]
private def p4297 := certified 4297 5 [(p2, 3), (p3, 1), (p179, 1)]
private def p4349 := certified 4349 2 [(p2, 2), (p1087, 1)]
private def p4751 := certified 4751 19 [(p2, 1), (p5, 3), (p19, 1)]
private def p4787 := certified 4787 2 [(p2, 1), (p2393, 1)]
private def p4987 := certified 4987 2 [(p2, 1), (p3, 2), (p277, 1)]
private def p5639 := certified 5639 7 [(p2, 1), (p2819, 1)]
private def p5939 := certified 5939 2 [(p2, 1), (p2969, 1)]
private def p6143 := certified 6143 5 [(p2, 1), (p37, 1), (p83, 1)]
private def p6263 := certified 6263 5 [(p2, 1), (p31, 1), (p101, 1)]
private def p6389 := certified 6389 2 [(p2, 2), (p1597, 1)]
private def p6397 := certified 6397 2 [(p2, 2), (p3, 1), (p13, 1), (p41, 1)]
private def p6781 := certified 6781 2 [(p2, 2), (p3, 1), (p5, 1), (p113, 1)]
private def p6983 := certified 6983 5 [(p2, 1), (p3491, 1)]
private def p7121 := certified 7121 3 [(p2, 4), (p5, 1), (p89, 1)]
private def p7253 := certified 7253 2 [(p2, 2), (p7, 2), (p37, 1)]
private def p7433 := certified 7433 3 [(p2, 3), (p929, 1)]
private def p7723 := certified 7723 3 [(p2, 1), (p3, 3), (p11, 1), (p13, 1)]
private def p7741 := certified 7741 7 [(p2, 2), (p3, 2), (p5, 1), (p43, 1)]
private def p7879 := certified 7879 3 [(p2, 1), (p3, 1), (p13, 1), (p101, 1)]
private def p8123 := certified 8123 2 [(p2, 1), (p31, 1), (p131, 1)]
private def p8513 := certified 8513 5 [(p2, 6), (p7, 1), (p19, 1)]
private def p8689 := certified 8689 13 [(p2, 4), (p3, 1), (p181, 1)]
private def p8699 := certified 8699 2 [(p2, 1), (p4349, 1)]
private def p9397 := certified 9397 2 [(p2, 2), (p3, 4), (p29, 1)]
private def p9511 := certified 9511 3 [(p2, 1), (p3, 1), (p5, 1), (p317, 1)]
private def p9619 := certified 9619 2 [(p2, 1), (p3, 1), (p7, 1), (p229, 1)]
private def p10321 := certified 10321 7 [(p2, 4), (p3, 1), (p5, 1), (p43, 1)]
private def p10597 := certified 10597 5 [(p2, 2), (p3, 1), (p883, 1)]
private def p10613 := certified 10613 2 [(p2, 2), (p7, 1), (p379, 1)]
private def p12527 := certified 12527 5 [(p2, 1), (p6263, 1)]
private def p12541 := certified 12541 14 [(p2, 2), (p3, 1), (p5, 1), (p11, 1), (p19, 1)]
private def p12611 := certified 12611 2 [(p2, 1), (p5, 1), (p13, 1), (p97, 1)]
private def p12713 := certified 12713 3 [(p2, 3), (p7, 1), (p227, 1)]
private def p13217 := certified 13217 3 [(p2, 5), (p7, 1), (p59, 1)]
private def p13967 := certified 13967 5 [(p2, 1), (p6983, 1)]
private def p14149 := certified 14149 6 [(p2, 2), (p3, 3), (p131, 1)]
private def p14153 := certified 14153 3 [(p2, 3), (p29, 1), (p61, 1)]
private def p14411 := certified 14411 2 [(p2, 1), (p5, 1), (p11, 1), (p131, 1)]
private def p14767 := certified 14767 3 [(p2, 1), (p3, 1), (p23, 1), (p107, 1)]
private def p15749 := certified 15749 2 [(p2, 2), (p31, 1), (p127, 1)]
private def p17189 := certified 17189 2 [(p2, 2), (p4297, 1)]
private def p17471 := certified 17471 11 [(p2, 1), (p5, 1), (p1747, 1)]
private def p17957 := certified 17957 2 [(p2, 2), (p67, 2)]
private def p18307 := certified 18307 11 [(p2, 1), (p3, 4), (p113, 1)]
private def p18341 := certified 18341 3 [(p2, 2), (p5, 1), (p7, 1), (p131, 1)]
private def p18397 := certified 18397 6 [(p2, 2), (p3, 2), (p7, 1), (p73, 1)]
private def p18541 := certified 18541 6 [(p2, 2), (p3, 2), (p5, 1), (p103, 1)]
private def p18553 := certified 18553 5 [(p2, 3), (p3, 1), (p773, 1)]
private def p20443 := certified 20443 2 [(p2, 1), (p3, 1), (p3407, 1)]
private def p20849 := certified 20849 3 [(p2, 4), (p1303, 1)]
private def p21187 := certified 21187 2 [(p2, 1), (p3, 2), (p11, 1), (p107, 1)]
private def p21377 := certified 21377 3 [(p2, 7), (p167, 1)]
private def p21943 := certified 21943 5 [(p2, 1), (p3, 2), (p23, 1), (p53, 1)]
private def p22039 := certified 22039 6 [(p2, 1), (p3, 1), (p3673, 1)]
private def p22549 := certified 22549 2 [(p2, 2), (p3, 1), (p1879, 1)]
private def p23369 := certified 23369 3 [(p2, 3), (p23, 1), (p127, 1)]
private def p25771 := certified 25771 2 [(p2, 1), (p3, 1), (p5, 1), (p859, 1)]
private def p25819 := certified 25819 3 [(p2, 1), (p3, 1), (p13, 1), (p331, 1)]
private def p28307 := certified 28307 2 [(p2, 1), (p14153, 1)]
private def p29633 := certified 29633 3 [(p2, 6), (p463, 1)]
private def p30103 := certified 30103 3 [(p2, 1), (p3, 1), (p29, 1), (p173, 1)]
private def p31333 := certified 31333 5 [(p2, 2), (p3, 1), (p7, 1), (p373, 1)]
private def p34757 := certified 34757 2 [(p2, 2), (p8689, 1)]
private def p35401 := certified 35401 13 [(p2, 3), (p3, 1), (p5, 2), (p59, 1)]
private def p37579 := certified 37579 2 [(p2, 1), (p3, 1), (p6263, 1)]
private def p39097 := certified 39097 5 [(p2, 3), (p3, 3), (p181, 1)]
private def p39163 := certified 39163 2 [(p2, 1), (p3, 1), (p61, 1), (p107, 1)]
private def p47653 := certified 47653 13 [(p2, 2), (p3, 1), (p11, 1), (p19, 2)]
private def p48673 := certified 48673 15 [(p2, 5), (p3, 2), (p13, 2)]
private def p49787 := certified 49787 2 [(p2, 1), (p11, 1), (p31, 1), (p73, 1)]
private def p50291 := certified 50291 2 [(p2, 1), (p5, 1), (p47, 1), (p107, 1)]
private def p50387 := certified 50387 2 [(p2, 1), (p7, 1), (p59, 1), (p61, 1)]
private def p52051 := certified 52051 2 [(p2, 1), (p3, 1), (p5, 2), (p347, 1)]
private def p54167 := certified 54167 5 [(p2, 1), (p7, 1), (p53, 1), (p73, 1)]
private def p54713 := certified 54713 5 [(p2, 3), (p7, 1), (p977, 1)]
private def p59879 := certified 59879 14 [(p2, 1), (p7, 2), (p13, 1), (p47, 1)]
private def p71537 := certified 71537 3 [(p2, 4), (p17, 1), (p263, 1)]
private def p87037 := certified 87037 2 [(p2, 2), (p3, 1), (p7253, 1)]
private def p91079 := certified 91079 7 [(p2, 1), (p13, 1), (p31, 1), (p113, 1)]
private def p95791 := certified 95791 3 [(p2, 1), (p3, 1), (p5, 1), (p31, 1), (p103, 1)]
private def p107071 := certified 107071 3 [(p2, 1), (p3, 1), (p5, 1), (p43, 1), (p83, 1)]
private def p109387 := certified 109387 2 [(p2, 1), (p3, 2), (p59, 1), (p103, 1)]
private def p109843 := certified 109843 2 [(p2, 1), (p3, 1), (p18307, 1)]
private def p110419 := certified 110419 3 [(p2, 1), (p3, 1), (p7, 1), (p11, 1), (p239, 1)]
private def p112691 := certified 112691 2 [(p2, 1), (p5, 1), (p59, 1), (p191, 1)]
private def p113621 := certified 113621 11 [(p2, 2), (p5, 1), (p13, 1), (p19, 1), (p23, 1)]
private def p114377 := certified 114377 3 [(p2, 3), (p17, 1), (p29, 2)]
private def p115429 := certified 115429 2 [(p2, 2), (p3, 1), (p9619, 1)]
private def p126761 := certified 126761 3 [(p2, 3), (p5, 1), (p3169, 1)]
private def p138497 := certified 138497 3 [(p2, 8), (p541, 1)]
private def p141221 := certified 141221 2 [(p2, 2), (p5, 1), (p23, 1), (p307, 1)]
private def p169843 := certified 169843 2 [(p2, 1), (p3, 1), (p28307, 1)]
private def p172297 := certified 172297 5 [(p2, 3), (p3, 2), (p2393, 1)]
private def p224891 := certified 224891 2 [(p2, 1), (p5, 1), (p43, 1), (p523, 1)]
private def p252383 := certified 252383 5 [(p2, 1), (p13, 1), (p17, 1), (p571, 1)]
private def p274187 := certified 274187 2 [(p2, 1), (p11, 3), (p103, 1)]
private def p338033 := certified 338033 3 [(p2, 4), (p37, 1), (p571, 1)]
private def p340687 := certified 340687 3 [(p2, 1), (p3, 5), (p701, 1)]
private def p353179 := certified 353179 10 [(p2, 1), (p3, 2), (p7, 1), (p2803, 1)]
private def p357241 := certified 357241 23 [(p2, 3), (p3, 1), (p5, 1), (p13, 1), (p229, 1)]
private def p396703 := certified 396703 3 [(p2, 1), (p3, 2), (p22039, 1)]
private def p449783 := certified 449783 5 [(p2, 1), (p224891, 1)]
private def p461717 := certified 461717 2 [(p2, 2), (p115429, 1)]
private def p475243 := certified 475243 2 [(p2, 1), (p3, 1), (p103, 1), (p769, 1)]
private def p587789 := certified 587789 2 [(p2, 2), (p23, 1), (p6389, 1)]
private def p616529 := certified 616529 3 [(p2, 4), (p11, 1), (p31, 1), (p113, 1)]
private def p681727 := certified 681727 5 [(p2, 1), (p3, 1), (p113621, 1)]
private def p817721 := certified 817721 6 [(p2, 3), (p5, 1), (p20443, 1)]
private def p820837 := certified 820837 5 [(p2, 2), (p3, 2), (p151, 2)]
private def p912187 := certified 912187 5 [(p2, 1), (p3, 2), (p11, 1), (p17, 1), (p271, 1)]
private def p1014089 := certified 1014089 3 [(p2, 3), (p126761, 1)]
private def p1310063 := certified 1310063 5 [(p2, 1), (p13, 1), (p50387, 1)]
private def p1586813 := certified 1586813 2 [(p2, 2), (p396703, 1)]
private def p1617563 := certified 1617563 2 [(p2, 1), (p29, 1), (p167, 2)]
private def p1645123 := certified 1645123 2 [(p2, 1), (p3, 1), (p274187, 1)]
private def p1921253 := certified 1921253 2 [(p2, 2), (p241, 1), (p1993, 1)]
private def p1940537 := certified 1940537 3 [(p2, 3), (p13, 1), (p47, 1), (p397, 1)]
private def p1941503 := certified 1941503 5 [(p2, 1), (p17, 2), (p3359, 1)]
private def p2043959 := certified 2043959 7 [(p2, 1), (p7, 1), (p83, 1), (p1759, 1)]
private def p2171777 := certified 2171777 3 [(p2, 7), (p19, 2), (p47, 1)]
private def p2201671 := certified 2201671 30 [(p2, 1), (p3, 2), (p5, 1), (p17, 1), (p1439, 1)]
private def p2408723 := certified 2408723 2 [(p2, 1), (p307, 1), (p3923, 1)]
private def p2686559 := certified 2686559 7 [(p2, 1), (p7, 1), (p127, 1), (p1511, 1)]
private def p2924281 := certified 2924281 11 [(p2, 3), (p3, 2), (p5, 1), (p8123, 1)]
private def p3042257 := certified 3042257 3 [(p2, 4), (p7, 1), (p23, 1), (p1181, 1)]
private def p3271661 := certified 3271661 2 [(p2, 2), (p5, 1), (p7, 1), (p23369, 1)]
private def p3572411 := certified 3572411 10 [(p2, 1), (p5, 1), (p357241, 1)]
private def p3693737 := certified 3693737 3 [(p2, 3), (p461717, 1)]
private def p3800369 := certified 3800369 3 [(p2, 4), (p11, 2), (p13, 1), (p151, 1)]
private def p3896999 := certified 3896999 7 [(p2, 1), (p7, 1), (p173, 1), (p1609, 1)]
private def p4401841 := certified 4401841 7 [(p2, 4), (p3, 1), (p5, 1), (p18341, 1)]
private def p4609237 := certified 4609237 2 [(p2, 2), (p3, 1), (p101, 1), (p3803, 1)]
private def p4925023 := certified 4925023 3 [(p2, 1), (p3, 1), (p820837, 1)]
private def p5150027 := certified 5150027 6 [(p2, 1), (p7, 1), (p19, 2), (p1019, 1)]
private def p5373119 := certified 5373119 11 [(p2, 1), (p2686559, 1)]
private def p5456329 := certified 5456329 11 [(p2, 3), (p3, 1), (p61, 1), (p3727, 1)]
private def p6196703 := certified 6196703 5 [(p2, 1), (p167, 1), (p18553, 1)]
private def p6991711 := certified 6991711 6 [(p2, 1), (p3, 1), (p5, 1), (p11, 1), (p21187, 1)]
private def p7544227 := certified 7544227 3 [(p2, 1), (p3, 1), (p17, 1), (p37, 1), (p1999, 1)]
private def p7793999 := certified 7793999 11 [(p2, 1), (p3896999, 1)]
private def p9126757 := certified 9126757 2 [(p2, 2), (p3, 4), (p17, 1), (p1657, 1)]
private def p10595371 := certified 10595371 2 [(p2, 1), (p3, 1), (p5, 1), (p353179, 1)]
private def p11809913 := certified 11809913 3 [(p2, 3), (p59, 1), (p131, 1), (p191, 1)]
private def p14349661 := certified 14349661 2 [(p2, 2), (p3, 1), (p5, 1), (p13, 1), (p18397, 1)]
private def p14752477 := certified 14752477 5 [(p2, 2), (p3, 3), (p23, 1), (p5939, 1)]
private def p22016711 := certified 22016711 13 [(p2, 1), (p5, 1), (p2201671, 1)]
private def p23282929 := certified 23282929 11 [(p2, 4), (p3, 2), (p17, 1), (p9511, 1)]
private def p25629599 := certified 25629599 7 [(p2, 1), (p2677, 1), (p4787, 1)]
private def p27127277 := certified 27127277 2 [(p2, 2), (p11, 1), (p616529, 1)]
private def p27380257 := certified 27380257 10 [(p2, 5), (p3, 1), (p73, 1), (p3907, 1)]
private def p42625181 := certified 42625181 2 [(p2, 2), (p5, 1), (p13, 2), (p12611, 1)]
private def p62137241 := certified 62137241 3 [(p2, 3), (p5, 1), (p11, 1), (p141221, 1)]
private def p69592661 := certified 69592661 2 [(p2, 2), (p5, 1), (p89, 1), (p39097, 1)]
private def p82140769 := certified 82140769 11 [(p2, 5), (p3, 2), (p73, 1), (p3907, 1)]
private def p86097967 := certified 86097967 5 [(p2, 1), (p3, 1), (p14349661, 1)]
private def p86714029 := certified 86714029 7 [(p2, 2), (p3, 2), (p2408723, 1)]
private def p94763267 := certified 94763267 2 [(p2, 1), (p13, 1), (p23, 1), (p107, 1), (p1481, 1)]
private def p111777101 := certified 111777101 2 [(p2, 2), (p5, 2), (p79, 1), (p14149, 1)]
private def p118810751 := certified 118810751 11 [(p2, 1), (p5, 3), (p475243, 1)]
private def p120039239 := certified 120039239 13 [(p2, 1), (p11, 1), (p5456329, 1)]
private def p143835649 := certified 143835649 14 [(p2, 9), (p3, 1), (p11, 1), (p8513, 1)]
private def p178469243 := certified 178469243 2 [(p2, 1), (p7, 1), (p19, 1), (p331, 1), (p2027, 1)]
private def p184369481 := certified 184369481 3 [(p2, 3), (p5, 1), (p4609237, 1)]
private def p205747193 := certified 205747193 3 [(p2, 3), (p7, 1), (p17, 2), (p12713, 1)]
private def p210992189 := certified 210992189 2 [(p2, 2), (p11, 1), (p19, 1), (p252383, 1)]
private def p227135081 := certified 227135081 3 [(p2, 3), (p5, 1), (p41, 1), (p138497, 1)]
private def p235779127 := certified 235779127 3 [(p2, 1), (p3, 1), (p11, 1), (p3572411, 1)]
private def p246422303 := certified 246422303 5 [(p2, 1), (p7, 1), (p683, 1), (p25771, 1)]
private def p249114017 := certified 249114017 5 [(p2, 5), (p19, 1), (p31, 1), (p13217, 1)]
private def p263219681 := certified 263219681 6 [(p2, 5), (p5, 1), (p1645123, 1)]
private def p300059251 := certified 300059251 13 [(p2, 1), (p3, 1), (p5, 3), (p59, 1), (p6781, 1)]
private def p341090119 := certified 341090119 3 [(p2, 1), (p3, 2), (p1511, 1), (p12541, 1)]
private def p368738963 := certified 368738963 2 [(p2, 1), (p184369481, 1)]
private def p448178957 := certified 448178957 2 [(p2, 2), (p17, 1), (p61, 1), (p103, 1), (p1049, 1)]
private def p651922013 := certified 651922013 2 [(p2, 2), (p7, 1), (p23282929, 1)]
private def p739266907 := certified 739266907 2 [(p2, 1), (p3, 1), (p7, 1), (p683, 1), (p25771, 1)]
private def p1133782277 := certified 1133782277 5 [(p2, 2), (p11, 1), (p269, 1), (p95791, 1)]
private def p1341325213 := certified 1341325213 2 [(p2, 2), (p3, 1), (p111777101, 1)]
private def p1425729013 := certified 1425729013 6 [(p2, 2), (p3, 1), (p118810751, 1)]
private def p1554592981 := certified 1554592981 2 [(p2, 2), (p3, 1), (p5, 1), (p113, 1), (p167, 1), (p1373, 1)]
private def p1726027789 := certified 1726027789 2 [(p2, 2), (p3, 1), (p143835649, 1)]
private def p2184952283 := certified 2184952283 2 [(p2, 1), (p21943, 1), (p49787, 1)]
private def p2217800719 := certified 2217800719 6 [(p2, 1), (p3, 2), (p7, 1), (p683, 1), (p25771, 1)]
private def p3197944279 := certified 3197944279 3 [(p2, 1), (p3, 2), (p7879, 1), (p22549, 1)]
private def p4669395817 := certified 4669395817 5 [(p2, 3), (p3, 1), (p331, 1), (p587789, 1)]
private def p4894139923 := certified 4894139923 5 [(p2, 1), (p3, 1), (p7, 1), (p61, 1), (p257, 1), (p7433, 1)]
private def p4974130687 := certified 4974130687 3 [(p2, 1), (p3, 1), (p7, 1), (p61, 1), (p1941503, 1)]
private def p5700309599 := certified 5700309599 17 [(p2, 1), (p269, 1), (p10595371, 1)]
private def p5839081181 := certified 5839081181 2 [(p2, 2), (p5, 1), (p71, 1), (p79, 1), (p52051, 1)]
private def p6653402071 := certified 6653402071 7 [(p2, 1), (p3, 1), (p5, 1), (p7, 1), (p809, 1), (p39163, 1)]
private def p8248535699 := certified 8248535699 2 [(p2, 1), (p13, 1), (p2963, 1), (p107071, 1)]
private def p9363060643 := certified 9363060643 2 [(p2, 1), (p3, 1), (p13, 1), (p120039239, 1)]
private def p10700121547 := certified 10700121547 2 [(p2, 1), (p3, 5), (p22016711, 1)]
private def p11067366047 := certified 11067366047 5 [(p2, 1), (p11, 1), (p311, 1), (p1617563, 1)]
private def p12305139779 := certified 12305139779 2 [(p2, 1), (p211, 1), (p1669, 1), (p17471, 1)]
private def p14066309731 := certified 14066309731 11 [(p2, 1), (p3, 1), (p5, 1), (p11, 1), (p42625181, 1)]
private def p15089864129 := certified 15089864129 3 [(p2, 6), (p235779127, 1)]
private def p15545929811 := certified 15545929811 2 [(p2, 1), (p5, 1), (p1554592981, 1)]
private def p15704307953 := certified 15704307953 3 [(p2, 4), (p43, 1), (p67, 1), (p340687, 1)]
private def p16463764333 := certified 16463764333 5 [(p2, 2), (p3, 2), (p31, 1), (p14752477, 1)]
private def p19960206191 := certified 19960206191 14 [(p2, 1), (p5, 1), (p269, 1), (p2719, 1), (p2729, 1)]
private def p59880618547 := certified 59880618547 3 [(p2, 1), (p3, 1), (p7, 1), (p1425729013, 1)]
private def p83368465603 := certified 83368465603 2 [(p2, 1), (p3, 1), (p31, 1), (p137, 1), (p3271661, 1)]
private def p84042688423 := certified 84042688423 13 [(p2, 1), (p3, 1), (p7, 1), (p11, 1), (p1663, 1), (p109387, 1)]
private def p179291329961 := certified 179291329961 3 [(p2, 3), (p5, 1), (p2333, 1), (p1921253, 1)]
private def p179641855607 := certified 179641855607 5 [(p2, 1), (p109843, 1), (p817721, 1)]
private def p195765596921 := certified 195765596921 3 [(p2, 3), (p5, 1), (p4894139923, 1)]
private def p198100938583 := certified 198100938583 5 [(p2, 1), (p3, 2), (p2137, 1), (p5150027, 1)]
private def p241892759729 := certified 241892759729 3 [(p2, 4), (p41, 1), (p368738963, 1)]
private def p459992788993 := certified 459992788993 7 [(p2, 12), (p3, 2), (p11, 1), (p269, 1), (p4217, 1)]
private def p538925566799 := certified 538925566799 7 [(p2, 1), (p54713, 1), (p4925023, 1)]
private def p667890507971 := certified 667890507971 6 [(p2, 1), (p5, 1), (p7, 2), (p37, 1), (p83, 1), (p89, 1), (p4987, 1)]
private def p1265671520129 := certified 1265671520129 3 [(p2, 7), (p277, 1), (p499, 1), (p71537, 1)]
private def p1476616773487 := certified 1476616773487 5 [(p2, 1), (p3, 1), (p23, 1), (p10700121547, 1)]
private def p1616776700353 := certified 1616776700353 5 [(p2, 6), (p3, 1), (p11, 2), (p69592661, 1)]
private def p2219555049221 := certified 2219555049221 2 [(p2, 2), (p5, 1), (p9397, 1), (p11809913, 1)]
private def p4850330101033 := certified 4850330101033 10 [(p2, 3), (p3, 1), (p13, 1), (p15545929811, 1)]
private def p5184500068109 := certified 5184500068109 2 [(p2, 2), (p6143, 1), (p210992189, 1)]
private def p7000257296579 := certified 7000257296579 2 [(p2, 1), (p7, 1), (p13, 1), (p619, 1), (p62137241, 1)]
private def p10643645490343 := certified 10643645490343 5 [(p2, 1), (p3, 1), (p7121, 1), (p249114017, 1)]
private def p13470863823673 := certified 13470863823673 10 [(p2, 3), (p3, 1), (p23, 1), (p31, 1), (p863, 1), (p912187, 1)]
private def p14000514593159 := certified 14000514593159 23 [(p2, 1), (p7000257296579, 1)]
private def p14550990303053 := certified 14550990303053 2 [(p2, 2), (p7, 1), (p89, 1), (p5839081181, 1)]
private def p19441875255343 := certified 19441875255343 5 [(p2, 1), (p3, 1), (p15749, 1), (p205747193, 1)]
private def p43652970909143 := certified 43652970909143 7 [(p2, 1), (p7, 1), (p547, 1), (p5700309599, 1)]
private def p130958912727337 := certified 130958912727337 10 [(p2, 3), (p3, 1), (p1097, 1), (p4974130687, 1)]
private def p392876738181649 := certified 392876738181649 13 [(p2, 4), (p3, 5), (p7, 2), (p19, 1), (p73, 1), (p379, 1), (p3923, 1)]
private def p1178630214544129 := certified 1178630214544129 11 [(p2, 8), (p3, 1), (p59879, 1), (p25629599, 1)]
private def p3535890643631617 := certified 3535890643631617 5 [(p2, 9), (p3, 1), (p17, 1), (p29, 1), (p4669395817, 1)]
private def p10607671930878977 := certified 10607671930878977 3 [(p2, 10), (p7723, 1), (p1341325213, 1)]
private def p31823015792618497 := certified 31823015792618497 5 [(p2, 10), (p3, 1), (p37, 1), (p1103, 1), (p14767, 1), (p17189, 1)]
private def p95469047377846273 := certified 95469047377846273 7 [(p2, 13), (p3, 4), (p13, 1), (p11067366047, 1)]
private def p286407142132899841 := certified 286407142132899841 23 [(p2, 13), (p3, 1), (p5, 1), (p13, 1), (p179291329961, 1)]
private def p859221426398330881 := certified 859221426398330881 11 [(p2, 15), (p3, 2), (p5, 1), (p17, 1), (p23, 1), (p29633, 1), (p50291, 1)]
private def p2577664279193583617 := certified 2577664279193583617 3 [(p2, 18), (p1586813, 1), (p6196703, 1)]
private def p7732992837579440129 := certified 7732992837579440129 3 [(p2, 20), (p1940537, 1), (p3800369, 1)]
private def p23198978512735174657 := certified 23198978512735174657 5 [(p2, 23), (p3, 2), (p13, 1), (p647, 1), (p1709, 1), (p21377, 1)]
private def p69596935538205523969 := certified 69596935538205523969 7 [(p2, 23), (p3, 3), (p13, 1), (p647, 1), (p1709, 1), (p21377, 1)]
private def p208790806614482354177 := certified 208790806614482354177 3 [(p2, 23), (p211, 2), (p10321, 1), (p54167, 1)]
private def p626372419841727397889 := certified 626372419841727397889 6 [(p2, 27), (p7, 1), (p2861, 1), (p7741, 1), (p30103, 1)]
private def p1879117259524645322753 := certified 1879117259524645322753 3 [(p2, 27), (p14000514593159, 1)]
private def p5637351778555816574977 := certified 5637351778555816574977 15 [(p2, 28), (p3, 1), (p7, 1), (p61, 1), (p173, 1), (p94763267, 1)]
private def p16912055335653759516673 := certified 16912055335653759516673 5 [(p2, 29), (p3, 1), (p19, 1), (p67, 1), (p8248535699, 1)]
private def p50736166006899538395137 := certified 50736166006899538395137 3 [(p2, 34), (p29, 1), (p59, 1), (p1726027789, 1)]
private def p152208498020440917147649 := certified 152208498020440917147649 11 [(p2, 35), (p3, 1), (p1476616773487, 1)]
private def p456625494060343498899457 := certified 456625494060343498899457 13 [(p2, 34), (p3, 1), (p7, 1), (p1265671520129, 1)]
private def p1369876482179535848079361 := certified 1369876482179535848079361 29 [(p2, 37), (p3, 1), (p5, 1), (p179, 1), (p887, 1), (p1021, 1), (p4099, 1)]
private def p4109629446532422791331841 := certified 4109629446532422791331841 13 [(p2, 38), (p3, 5), (p5, 1), (p12305139779, 1)]
private def p12328888339585998379810817 := certified 12328888339585998379810817 3 [(p2, 39), (p269, 1), (p83368465603, 1)]
private def p36986665018747549778968577 := certified 36986665018747549778968577 3 [(p2, 40), (p67, 1), (p157, 1), (p3197944279, 1)]
private def p110959995056239350802022401 := certified 110959995056239350802022401 14 [(p2, 44), (p3, 2), (p5, 2), (p43, 1), (p651922013, 1)]
private def p332879985168471761801445377 := certified 332879985168471761801445377 3 [(p2, 44), (p19, 1), (p3319, 1), (p300059251, 1)]
private def p998639955505045849497403393 := certified 998639955505045849497403393 11 [(p2, 47), (p3, 2), (p17, 1), (p35401, 1), (p1310063, 1)]
private def p2995919866510774686353195009 := certified 2995919866510774686353195009 3 [(p2, 48), (p10643645490343, 1)]
private def p8987759599526413084548661249 := certified 8987759599526413084548661249 11 [(p2, 53), (p3, 3), (p23, 1), (p2357, 1), (p681727, 1)]
private def p26963278798542084556720177153 := certified 26963278798542084556720177153 5 [(p2, 50), (p3, 1), (p307, 1), (p383, 1), (p6397, 1), (p10613, 1)]
private def p80889836395602609772116836353 := certified 80889836395602609772116836353 5 [(p2, 56), (p3, 1), (p172297, 1), (p2171777, 1)]
private def p242669509186609670932746207233 := certified 242669509186609670932746207233 3 [(p2, 54), (p13470863823673, 1)]
private def p728008527558261760127913689089 := certified 728008527558261760127913689089 7 [(p2, 56), (p3, 1), (p17, 1), (p198100938583, 1)]
private def p2184025582673560301285096292353 := certified 2184025582673560301285096292353 3 [(p2, 57), (p17, 1), (p114377, 1), (p7793999, 1)]
private def p6552076748010160495125751398401 := certified 6552076748010160495125751398401 3 [(p2, 59), (p5, 2), (p7, 2), (p107, 1), (p86714029, 1)]
private def p19656230244021834574092702842881 := certified 19656230244021834574092702842881 26 [(p2, 60), (p3, 2), (p5, 1), (p11, 1), (p181, 1), (p10597, 1), (p17957, 1)]
private def p58968690731859130772953482919937 := certified 58968690731859130772953482919937 3 [(p2, 61), (p317, 1), (p937, 1), (p86097967, 1)]
private def p176906072195362948919003575222273 := certified 176906072195362948919003575222273 7 [(p2, 63), (p3, 1), (p5639, 1), (p1133782277, 1)]
private def p530718216584843691532035330932737 := certified 530718216584843691532035330932737 5 [(p2, 65), (p3, 2), (p31, 1), (p227, 1), (p227135081, 1)]
private def p1592154649751764062985049560055809 := certified 1592154649751764062985049560055809 13 [(p2, 67), (p3, 1), (p229, 1), (p15704307953, 1)]
private def p4776463949240239645791001686048769 := certified 4776463949240239645791001686048769 19 [(p2, 67), (p3, 1), (p13, 1), (p59, 1), (p14066309731, 1)]
private def p14329391847679840952505664691765249 := certified 14329391847679840952505664691765249 3 [(p2, 71), (p31, 1), (p195765596921, 1)]
private def p42988175542966326177032514574483457 := certified 42988175542966326177032514574483457 3 [(p2, 72), (p11, 1), (p31, 1), (p61, 1), (p13967, 1), (p31333, 1)]
private def p128964526628898978531097543723450369 := certified 128964526628898978531097543723450369 13 [(p2, 72), (p3, 1), (p11, 1), (p31, 1), (p61, 1), (p13967, 1), (p31333, 1)]
private def p386893579885908300390653400419663873 := certified 386893579885908300390653400419663873 3 [(p2, 74), (p59, 1), (p169843, 1), (p2043959, 1)]
private def p1160680739657403780251125065384460289 := certified 1160680739657403780251125065384460289 3 [(p2, 76), (p23, 1), (p667890507971, 1)]
private def p3482042218969717931250420023480549377 := certified 3482042218969717931250420023480549377 5 [(p2, 77), (p3, 1), (p509, 1), (p15089864129, 1)]
private def p10446126656904166974745349725095985153 := certified 10446126656904166974745349725095985153 10 [(p2, 79), (p3, 1), (p7, 1), (p1277, 1), (p18541, 1), (p34757, 1)]
private def p31338379970653868021984739660314705921 := certified 31338379970653868021984739660314705921 3 [(p2, 80), (p5, 1), (p5184500068109, 1)]
private def p94015139911643656575395571507996393473 := certified 94015139911643656575395571507996393473 3 [(p2, 82), (p19441875255343, 1)]
private def p282045419732672696295146587225638043649 := certified 282045419732672696295146587225638043649 3 [(p2, 83), (p347, 1), (p84042688423, 1)]
private def p846136259196828505878938966569003253761 := certified 846136259196828505878938966569003253761 11 [(p2, 85), (p3, 2), (p5, 1), (p110419, 1), (p4401841, 1)]
private def p2538408777589673119486035868901607211009 := certified 2538408777589673119486035868901607211009 7 [(p2, 90), (p3, 1), (p73, 1), (p9363060643, 1)]
private def p7615226332731262187259903508320398344193 := certified 7615226332731262187259903508320398344193 3 [(p2, 89), (p17, 1), (p109, 1), (p131, 1), (p3517, 1), (p14411, 1)]
private def p22845678998144887930227938004102679625729 := certified 22845678998144887930227938004102679625729 3 [(p2, 91), (p19, 1), (p31, 1), (p37, 1), (p8699, 1), (p48673, 1)]
private def p68537036994320773307069559027017319448577 := certified 68537036994320773307069559027017319448577 3 [(p2, 91), (p7, 1), (p11, 1), (p47653, 1), (p7544227, 1)]
private def p205611110982722159553587313307721528246273 := certified 205611110982722159553587313307721528246273 3 [(p2, 94), (p4751, 1), (p2184952283, 1)]
private def p616833332946760178776133747930879179620353 := certified 616833332946760178776133747930879179620353 3 [(p2, 97), (p17, 1), (p19, 1), (p2243, 1), (p5373119, 1)]
private def p1850499998839171342053201543066327923556353 := certified 1850499998839171342053201543066327923556353 3 [(p2, 98), (p11, 1), (p23, 1), (p3301, 1), (p6991711, 1)]
private def p5551499996517514026159604629198983770669057 := certified 5551499996517514026159604629198983770669057 5 [(p2, 98), (p3, 1), (p11, 1), (p23, 1), (p3301, 1), (p6991711, 1)]
private def p16654499989541450135726816880333855158960129 := certified 16654499989541450135726816880333855158960129 6 [(p2, 100), (p19, 1), (p37, 1), (p71, 1), (p263219681, 1)]
private def p49963499968552094322967441565116253394173953 := certified 49963499968552094322967441565116253394173953 5 [(p2, 101), (p3, 2), (p7, 1), (p19, 1), (p16463764333, 1)]
private def p149890499905481347186070829037942215140179969 := certified 149890499905481347186070829037942215140179969 13 [(p2, 102), (p3, 1), (p11, 1), (p113, 1), (p87037, 1), (p91079, 1)]
private def p449671499716053605173342192458165660833284097 := certified 449671499716053605173342192458165660833284097 3 [(p2, 104), (p11, 1), (p19, 1), (p311, 1), (p341090119, 1)]
private def p1349014499147856579375971802318137773730562049 := certified 1349014499147856579375971802318137773730562049 14 [(p2, 106), (p3, 1), (p83, 1), (p149, 1), (p448178957, 1)]
private def p4047043497441866015721208666638801752083660801 := certified 4047043497441866015721208666638801752083660801 13 [(p2, 107), (p3, 1), (p5, 2), (p17, 2), (p97, 1), (p569, 1), (p20849, 1)]
private def p12141130492325435787886796786553013678240694273 := certified 12141130492325435787886796786553013678240694273 3 [(p2, 110), (p173, 1), (p1993, 1), (p27127277, 1)]
private def p36423391476864672981201891565645635363643850753 := certified 36423391476864672981201891565645635363643850753 3 [(p2, 110), (p61, 1), (p459992788993, 1)]
private def p109270174430558970939810564610444325240709316609 := certified 109270174430558970939810564610444325240709316609 7 [(p2, 112), (p3, 1), (p29, 1), (p241892759729, 1)]
private def p327810523291245952180173303138164944526802681857 := certified 327810523291245952180173303138164944526802681857 3 [(p2, 113), (p331, 1), (p25819, 1), (p3693737, 1)]
private def p983431569872460551513320341817876331483419901953 := certified 983431569872460551513320341817876331483419901953 5 [(p2, 116), (p3, 2), (p449783, 1), (p2924281, 1)]
private def p2950294709615470889296020208886329771801106710529 := certified 2950294709615470889296020208886329771801106710529 3 [(p2, 117), (p37, 1), (p2689, 1), (p178469243, 1)]
private def p8850884128830960392437060979636482558327561125889 := certified 8850884128830960392437060979636482558327561125889 7 [(p2, 120), (p3, 1), (p2219555049221, 1)]

private theorem lo1_0 : 3 ≤ T 1 0 := row1.ge

set_option maxRecDepth 10000 in
private theorem lo1_17 : 246422303 ≤ T 1 17 :=
  short_bound [p7, p19, p53, p157, p467, p1399, p4177, p12527, p37579, p112691, p338033, p1014089, p3042257, p9126757, p27380257, p82140769, p246422303]
    (by decide +kernel) lo1_0

set_option maxRecDepth 10000 in
private theorem lo1_34 : 31823015792618497 ≤ T 1 34 :=
  short_bound [p739266907, p2217800719, p6653402071, p19960206191, p59880618547, p179641855607, p538925566799, p1616776700353, p4850330101033, p14550990303053, p43652970909143, p130958912727337, p392876738181649, p1178630214544129, p3535890643631617, p10607671930878977, p31823015792618497]
    (by decide +kernel) lo1_17

set_option maxRecDepth 10000 in
private theorem lo1_51 : 4109629446532422791331841 ≤ T 1 51 :=
  short_bound [p95469047377846273, p286407142132899841, p859221426398330881, p2577664279193583617, p7732992837579440129, p23198978512735174657, p69596935538205523969, p208790806614482354177, p626372419841727397889, p1879117259524645322753, p5637351778555816574977, p16912055335653759516673, p50736166006899538395137, p152208498020440917147649, p456625494060343498899457, p1369876482179535848079361, p4109629446532422791331841]
    (by decide +kernel) lo1_34

set_option maxRecDepth 10000 in
private theorem lo1_68 : 530718216584843691532035330932737 ≤ T 1 68 :=
  short_bound [p12328888339585998379810817, p36986665018747549778968577, p110959995056239350802022401, p332879985168471761801445377, p998639955505045849497403393, p2995919866510774686353195009, p8987759599526413084548661249, p26963278798542084556720177153, p80889836395602609772116836353, p242669509186609670932746207233, p728008527558261760127913689089, p2184025582673560301285096292353, p6552076748010160495125751398401, p19656230244021834574092702842881, p58968690731859130772953482919937, p176906072195362948919003575222273, p530718216584843691532035330932737]
    (by decide +kernel) lo1_51

set_option maxRecDepth 10000 in
private theorem lo1_85 : 68537036994320773307069559027017319448577 ≤ T 1 85 :=
  short_bound [p1592154649751764062985049560055809, p4776463949240239645791001686048769, p14329391847679840952505664691765249, p42988175542966326177032514574483457, p128964526628898978531097543723450369, p386893579885908300390653400419663873, p1160680739657403780251125065384460289, p3482042218969717931250420023480549377, p10446126656904166974745349725095985153, p31338379970653868021984739660314705921, p94015139911643656575395571507996393473, p282045419732672696295146587225638043649, p846136259196828505878938966569003253761, p2538408777589673119486035868901607211009, p7615226332731262187259903508320398344193, p22845678998144887930227938004102679625729, p68537036994320773307069559027017319448577]
    (by decide +kernel) lo1_68

set_option maxRecDepth 10000 in
private theorem lo1_102 : 8850884128830960392437060979636482558327561125889 ≤ T 1 102 :=
  short_bound [p205611110982722159553587313307721528246273, p616833332946760178776133747930879179620353, p1850499998839171342053201543066327923556353, p5551499996517514026159604629198983770669057, p16654499989541450135726816880333855158960129, p49963499968552094322967441565116253394173953, p149890499905481347186070829037942215140179969, p449671499716053605173342192458165660833284097, p1349014499147856579375971802318137773730562049, p4047043497441866015721208666638801752083660801, p12141130492325435787886796786553013678240694273, p36423391476864672981201891565645635363643850753, p109270174430558970939810564610444325240709316609, p327810523291245952180173303138164944526802681857, p983431569872460551513320341817876331483419901953, p2950294709615470889296020208886329771801106710529, p8850884128830960392437060979636482558327561125889]
    (by decide +kernel) lo1_85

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
private theorem lo1_127 : 1345112594058500625*2^142+1 ≤ T 1 127 :=
  long_bound
    [(1309146837351727030,103,3),(1963720256027590404,104,13),(1472790192020692794,106,5),(2209185288031039068,107,7),
     (1656888966023279274,109,5),(1242666724517459452,111,3),(1864000086776189175,112,19),(1398000065082141876,114,13),
     (2097000097623212760,115,13),(1572750073217409463,117,3),(1179562554913057021,119,3),(1769343832369585481,120,3),
     (1327007874277189091,122,3),(1990511811415783560,123,7),(1492883858561837607,125,7),(2239325787842756190,126,11),
     (1679494340882067035,128,3),(1259620755661550229,130,5),(1889431133492325340,131,3),(1417073350119244005,133,11),
     (2125610025178865969,134,3),(1594207518884149439,136,3),(1195655639163111879,138,5),(1793483458744667785,139,3),
     (1345112594058500625,141,7)]
    (by decide +kernel) lo1_102

set_option maxRecDepth 30000 in
private theorem lo1_152 : 2073099639099550709*2^181+1 ≤ T 1 152 :=
  long_bound
    [(2017668891087750921,142,11),(1513251668315813178,144,5),(2269877502473719732,145,3),(1702408126855289737,147,3),
     (1276806095141467287,149,7),(1915209142712200820,150,3),(1436406857034150558,152,5),(2154610285551225663,153,5),
     (1615957714163419243,155,3),(1211968285622564319,157,5),(1817952428433846407,158,3),(1363464321325384713,160,5),
     (2045196481988076973,161,3),(1533897361491057711,163,5),(2300846042236586441,164,3),(1725634531677439805,166,3),
     (1294225898758079793,168,5),(1941338848137119680,169,3),(1456004136102839638,171,3),(2184006204154259363,172,3),
     (1638004653115694514,174,5),(1228503489836770838,176,3),(1842755234755156254,177,5),(1382066426066367177,179,5),
     (2073099639099550709,180,3)]
    (by decide +kernel) lo1_127

set_option maxRecDepth 30000 in
private theorem lo1_177 : 1597539913245274233*2^221+1 ≤ T 1 177 :=
  long_bound
    [(1554824729324662940,182,3),(1166118546993497181,184,5),(1749177820490245755,185,11),(1311883365367684285,187,3),
     (1967825048051526239,188,3),(1475868786038644637,190,3),(2213803179057966931,191,3),(1660352384293475139,193,5),
     (1245264288220106230,195,3),(1867896432330159273,196,5),(1400922324247619439,198,5),(2101383486371428780,199,3),
     (1576037614778571334,201,3),(1182028211083928478,203,7),(1773042316625892690,204,11),(1329781737469419459,206,5),
     (1994672606204129151,207,5),(1496004454653096837,209,11),(2244006681979645211,210,3),(1683005011484733764,212,3),
     (1262253758613550247,214,3),(1893380637920325288,215,13),(1420035478440243882,217,13),(2130053217660365750,218,3),
     (1597539913245274233,220,5)]
    (by decide +kernel) lo1_152

set_option maxRecDepth 30000 in
private theorem lo1_202 : 1231071447931096611*2^261+1 ≤ T 1 202 :=
  long_bound
    [(1198154934933955634,222,3),(1797232402400933383,223,3),(1347924301800699613,225,3),(2021886452701049235,226,11),
     (1516414839525786831,228,5),(2274622259288680230,229,11),(1705966694466510133,231,3),(1279475020849882458,233,5),
     (1919212531274823629,234,3),(1439409398456117645,236,3),(2159114097684176388,237,5),(1619335573263132091,239,3),
     (1214501679947348967,241,13),(1821752519921023236,242,11),(1366314389940767421,244,5),(2049471584911151095,245,3),
     (1537103688683363308,247,3),(2305655533025044889,248,3),(1729241649768783402,250,5),(1296931237326587534,252,3),
     (1945396855989881238,253,5),(1459047641992410912,255,5),(2188571462988616365,256,17),(1641428597241462272,258,3),
     (1231071447931096611,260,5)]
    (by decide +kernel) lo1_177

set_option maxRecDepth 30000 in
private theorem lo1_227 : 1897338398052883207*2^300+1 ≤ T 1 227 :=
  long_bound
    [(1846607171896644604,261,3),(1384955378922483385,263,3),(2077433068383724790,264,3),(1558074801287793581,266,3),
     (1168556100965845001,268,3),(1752834151448767228,269,3),(1314625613586575325,271,17),(1971938420379862974,272,7),
     (1478953815284897181,274,11),(2218430722927345741,275,3),(1663823042195509012,277,3),(1247867281646631657,279,5),
     (1871800922469947466,280,5),(1403850691852460291,282,3),(2105776037778690321,283,5),(1579332028334017635,285,7),
     (1184499021250512948,287,11),(1776748531875769236,288,5),(1332561398906826674,290,3),(1998842098360239906,291,5),
     (1499131573770179928,293,5),(2248697360655269885,294,3),(1686523020491452208,296,3),(1264892265368588849,298,3),
     (1897338398052883207,299,3)]
    (by decide +kernel) lo1_202

set_option maxRecDepth 30000 in
private theorem lo1_252 : 1462097509765075527*2^340+1 ≤ T 1 252 :=
  long_bound
    [(1423003798539662073,301,5),(2134505697809493065,302,3),(1600879273357119780,304,7),(1200659455017839835,306,11),
     (1800989182526759731,307,3),(1350741886895069722,309,3),(2026112830342604544,310,5),(1519584622756953023,312,3),
     (2279376934135429423,313,3),(1709532700601572062,315,5),(1282149525451178898,317,5),(1923224288176768332,318,5),
     (1442418216132576060,320,13),(2163627324198864087,321,11),(1622720493149148048,323,7),(1217040369861860889,325,5),
     (1825560554792791269,326,5),(1369170416094593430,328,7),(2053755624141890133,329,5),(1540316718106417588,331,3),
     (1155237538579813099,333,3),(1732856307869719577,334,3),(1299642230902289576,336,3),(1949463346353434272,337,3),
     (1462097509765075527,339,5)]
    (by decide +kernel) lo1_227

set_option maxRecDepth 30000 in
private theorem lo1_277 : 2253397844322391337*2^379+1 ≤ T 1 277 :=
  long_bound
    [(2193146264647613204,340,3),(1644859698485709734,342,3),(1233644773864281998,344,3),(1850467160796422260,345,3),
     (1387850370597316683,347,11),(2081775555895975013,348,3),(1561331666921981225,350,3),(1170998750191485665,352,3),
     (1756498125287227807,353,3),(1317373593965420847,355,5),(1976060390948131154,356,3),(1482045293211098330,358,3),
     (2223067939816647415,359,3),(1667300954862485524,361,3),(1250475716146864050,363,11),(1875713574220296015,364,17),
     (1406785180665221760,366,11),(2110177770997832602,367,3),(1582633328248374339,369,5),(1186974996186280582,371,3),
     (1780462494279420870,372,7),(1335346870709565507,374,5),(2003020306064348050,375,3),(1502265229548261025,377,3),
     (2253397844322391337,378,3)]
    (by decide +kernel) lo1_252

set_option maxRecDepth 30000 in
private theorem lo1_302 : 1736478521741235125*2^419+1 ≤ T 1 302 :=
  long_bound
    [(1690048383241793501,380,3),(1267536287431345016,382,3),(1901304431147017440,383,7),(1425978323360263060,385,3),
     (2138967485040394265,386,3),(1604225613780295535,388,3),(1203169210335220989,390,5),(1804753815502831423,391,3),
     (1353565361627123562,393,7),(2030348042440685295,394,17),(1522761031830513924,396,7),(2284141547745770472,397,7),
     (1713106160809327713,399,7),(1284829620606995769,401,5),(1927244430910493385,402,11),(1445433323182869941,404,3),
     (2168149984774304565,405,7),(1626112488580728421,407,3),(1219584366435546087,409,7),(1829376549653318976,410,7),
     (1372032412239989201,412,3),(2058048618359983725,413,13),(1543536463769987647,415,3),(1157652347827490458,417,3),
     (1736478521741235125,418,3)]
    (by decide +kernel) lo1_277

set_option maxRecDepth 30000 in
private theorem lo1_327 : 1338138165023122304*2^459+1 ≤ T 1 327 :=
  long_bound
    [(1302358891305925556,420,3),(1953538336958888320,421,3),(1465153752719166187,423,3),(2197730629078749123,424,5),
     (1648297971809061825,426,17),(1236223478856796193,428,3),(1854335218285193860,429,3),(1390751413713895311,431,5),
     (2086127120570842869,432,7),(1564595340428132129,434,3),(1173446505321099068,436,3),(1760169757981648465,437,3),
     (1320127318486236060,439,7),(1980190977729354059,440,3),(1485143233297015260,442,7),(2227714849945522453,443,3),
     (1670786137459141773,445,5),(1253089603094356293,447,11),(1879634404641534311,448,3),(1409725803481150730,450,3),
     (2114588705221726056,451,5),(1585941528916294300,453,3),(1189456146687220227,455,5),(1784184220030830206,456,3),
     (1338138165023122304,458,3)]
    (by decide +kernel) lo1_302

set_option maxRecDepth 30000 in
private theorem lo1_352 : 2062350586284165537*2^498+1 ≤ T 1 352 :=
  long_bound
    [(2007207247534683063,459,7),(1505405435651011612,461,3),(2258108153476516922,462,3),(1693581115107387686,464,3),
     (1270185836330540756,466,3),(1905278754495811033,467,3),(1428959065871857855,469,3),(2143438598807786640,470,11),
     (1607578949105839719,472,11),(1205684211829379576,474,3),(1808526317744069352,475,5),(1356394738308051609,477,5),
     (2034592107462076871,478,3),(1525944080596557386,480,3),(2288916120894835810,481,3),(1716687090671126698,483,3),
     (1287515318003344903,485,3),(1931272977005017122,486,5),(1448454732753762833,488,3),(2172682099130644215,489,7),
     (1629511574347982958,491,17),(1222133680760987193,493,5),(1833200521141480575,494,19),(1374900390856110404,496,3),
     (2062350586284165537,497,13)]
    (by decide +kernel) lo1_327

set_option maxRecDepth 30000 in
private theorem lo1_377 : 1589256644762518347*2^538+1 ≤ T 1 377 :=
  long_bound
    [(1546762939713124147,499,3),(1160072204784842902,501,3),(1740108307177264167,502,5),(1305081230382947879,504,3),
     (1957621845574421235,505,13),(1468216384180815886,507,3),(2202324576271223481,508,5),(1651743432203417396,510,3),
     (1238807574152562740,512,3),(1858211361228843618,513,5),(1393658520921632691,515,5),(2090487781382448963,516,5),
     (1567865836036836666,518,13),(1175899377027626990,520,3),(1763849065541440273,521,3),(1322886799156080052,523,3),
     (1984330198734119541,524,5),(1488247649050589612,526,3),(2232371473575884337,527,5),(1674278605181913177,529,11),
     (1255708953886434801,531,5),(1883563430829652200,532,11),(1412672573122239102,534,5),(2119008859683357816,535,5),
     (1589256644762518347,537,23)]
    (by decide +kernel) lo1_352

set_option maxRecDepth 30000 in
private theorem lo1_402 : 1224688323953957745*2^578+1 ≤ T 1 402 :=
  long_bound
    [(1191942483571888545,539,23),(1787913725357832785,540,3),(1340935294018374486,542,7),(2011402941027561573,543,7),
     (1508552205770671069,545,3),(2262828308656005482,546,3),(1697121231492004043,548,3),(1272840923619002817,550,5),
     (1909261385428504173,551,13),(1431946039071378048,553,5),(2147919058607067057,554,5),(1610939293955300144,556,3),
     (1208204470466474616,558,7),(1812306705699711766,559,3),(1359230029274783790,561,11),(2038845043912175561,562,3),
     (1529133782934131399,564,3),(2293700674401196942,565,3),(1720275505800896686,567,3),(1290206629350672493,569,3),
     (1935309944026008620,570,3),(1451482458019506299,572,3),(2177223687029258653,573,3),(1632917765271943705,575,3),
     (1224688323953957745,577,7)]
    (by decide +kernel) lo1_377

set_option maxRecDepth 30000 in
private theorem lo1_427 : 1887500669916376383*2^617+1 ≤ T 1 427 :=
  long_bound
    [(1837032485930935800,578,11),(1377774364448201811,580,5),(2066661546672302413,581,3),(1549996160004226806,583,5),
     (1162497120003169939,585,3),(1743745680004754876,586,3),(1307809260003566013,588,5),(1961713890005348899,589,3),
     (1471285417504011495,591,7),(2206928126256016590,592,11),(1655196094692012279,594,5),(1241397071019009005,596,3),
     (1862095606528512292,597,3),(1396571704896384151,599,3),(2094857557344576014,600,3),(1571143168008431949,602,5),
     (1178357376006323475,604,7),(1767536064009484329,605,5),(1325652048007113228,607,7),(1988478072010669733,608,3),
     (1491358554008001669,610,5),(2237037831012002476,611,3),(1677778373259001632,613,7),(1258333779944251003,615,3),
     (1887500669916376383,616,5)]
    (by decide +kernel) lo1_402

set_option maxRecDepth 30000 in
private theorem lo1_452 : 1454516512181882418*2^657+1 ≤ T 1 452 :=
  long_bound
    [(1415625502437281970,618,7),(2123438253655922476,619,3),(1592578690241941624,621,3),(1194434017681456111,623,3),
     (1791651026522184074,624,3),(1343738269891637889,626,5),(2015607404837456493,627,13),(1511705553628092244,629,3),
     (2267558330442137895,630,7),(1700668747831603034,632,3),(1275501560873702109,634,5),(1913252341310552415,635,7),
     (1434939255982914094,637,3),(2152408883974370850,638,19),(1614306662980777908,640,5),(1210729997235583425,642,7),
     (1816094995853374908,643,11),(1362071246890031175,645,7),(2043106870335046281,646,7),(1532330152751284686,648,5),
     (2298495229126927012,649,3),(1723871421845194732,651,3),(1292903566383895855,653,3),(1939355349575843546,654,3),
     (1454516512181882418,656,5)]
    (by decide +kernel) lo1_427

set_option maxRecDepth 30000 in
private theorem lo1_477 : 2241713942600589982*2^696+1 ≤ T 1 477 :=
  long_bound
    [(2181774768272823145,657,3),(1636331076204617161,659,3),(1227248307153462754,661,3),(1840872460730193504,662,5),
     (1380654345547645013,664,3),(2070981518321467354,665,3),(1553236138741100461,667,3),(1164927104055825135,669,23),
     (1747390656083737545,670,13),(1310542992062802908,672,3),(1965814488094203715,673,3),(1474360866070652583,675,7),
     (2211541299105978795,676,7),(1658655974329484067,678,5),(1243991980747112885,680,3),(1865987971120669072,681,3),
     (1399490978340501795,683,11),(2099236467510751764,684,7),(1574427350633063612,686,3),(1180820512974797633,688,3),
     (1771230769462196388,689,5),(1328423077096647231,691,5),(1992634615644970691,692,3),(1494475961733727427,694,3),
     (2241713942600589982,695,3)]
    (by decide +kernel) lo1_452

set_option maxRecDepth 30000 in
private theorem lo1_502 : 1727474854483287156*2^736+1 ≤ T 1 502 :=
  long_bound
    [(1681285456950442335,697,11),(1260964092712830576,699,5),(1891446139069245305,700,3),(1418584604301933794,702,3),
     (2127876906452900592,703,5),(1595907679839674910,705,7),(1196930759879755885,707,3),(1795396139819633430,708,7),
     (1346547104864724954,710,5),(2019820657297087182,711,5),(1514865492972815350,713,3),(2272298239459222926,714,11),
     (1704223679594416998,716,5),(1278167759695811109,718,5),(1917251639543716471,719,3),(1437938729657786860,721,3),
     (2156908094486679996,722,13),(1617681070865009466,724,5),(1213260803148756861,726,7),(1819891204723135161,727,5),
     (1364918403542350983,729,5),(2047377605313525825,730,7),(1535533203985144208,732,3),(2303299805977716312,733,7),
     (1727474854483287156,735,5)]
    (by decide +kernel) lo1_477

set_option maxRecDepth 30000 in
private theorem lo1_527 : 1331199898507189375*2^776+1 ≤ T 1 527 :=
  long_bound
    [(1295606140862464854,737,5),(1943409211293697155,738,7),(1457556908470272605,740,3),(2186335362705408577,741,3),
     (1639751522029056096,743,5),(1229813641521792064,745,3),(1844720462282687697,746,5),(1383540346712015738,748,3),
     (2075310520068023604,749,5),(1556482890051017595,751,11),(1167362167538263132,753,3),(1751043251307393819,754,5),
     (1313282438480545100,756,3),(1969923657720817183,757,3),(1477442743290612057,759,5),(2216164114935917898,760,5),
     (1662123086201938040,762,3),(1246592314651453029,764,17),(1869888471977179095,765,7),(1402416353982883962,767,5),
     (2103624530974325466,768,5),(1577718398230743951,770,11),(1183288798673057805,772,7),(1774933198009586013,773,5),
     (1331199898507189375,775,3)]
    (by decide +kernel) lo1_502

set_option maxRecDepth 30000 in
private theorem lo1_552 : 2051657267469298769*2^815+1 ≤ T 1 552 :=
  long_bound
    [(1996799847760783598,776,3),(1497599885820587310,778,11),(2246399828730880956,779,5),(1684799871548160670,781,3),
     (1263599903661120480,783,11),(1895399855491680321,784,5),(1421549891618760224,786,3),(2132324837428139700,787,7),
     (1599243628071104737,789,3),(1199432721053328130,791,3),(1799149081579992074,792,3),(1349361811184993916,794,7),
     (2024042716777490836,795,3),(1518032037583117777,797,3),(2277048056374675925,798,3),(1707786042281006844,800,7),
     (1280839531710754875,802,11),(1921259297566132195,803,3),(1440944473174598569,805,3),(2161416709761897780,806,23),
     (1621062532321422680,808,3),(1215796899241066535,810,3),(1823695348861599693,811,7),(1367771511646199722,813,3),
     (2051657267469298769,814,3)]
    (by decide +kernel) lo1_527

set_option maxRecDepth 30000 in
private theorem lo1_577 : 1581016325151432809*2^855+1 ≤ T 1 577 :=
  long_bound
    [(1538742950601973968,816,5),(1154057212951479831,818,13),(1731085819427219668,819,3),(1298314364570414350,821,3),
     (1947471546855621425,822,3),(1460603660141716059,824,7),(2190905490212574049,825,3),(1643179117659430443,827,11),
     (1232384338244572584,829,5),(1848576507366858722,830,3),(1386432380525143910,832,3),(2079648570787715832,833,7),
     (1559736428090786676,835,5),(1169802321068089800,837,11),(1754703481602134499,838,5),(1316027611201600793,840,3),
     (1974041416802401110,841,7),(1480531062601800505,843,3),(2220796593902700416,844,3),(1665597445427025032,846,3),
     (1249198084070268713,848,3),(1873797126105402183,849,5),(1405347844579051578,851,7),(2108021766868577099,852,3),
     (1581016325151432809,854,3)]
    (by decide +kernel) lo1_552

set_option maxRecDepth 30000 in
private theorem lo1_602 : 1218338296570647657*2^895+1 ≤ T 1 602 :=
  long_bound
    [(1185762243863573888,856,3),(1778643365795360625,857,29),(1333982524346520321,859,5),(2000973786519780179,860,3),
     (1500730339889835119,862,3),(2251095509834752416,863,5),(1688321632376062872,865,11),(1266241224282046632,867,5),
     (1899361836423069659,868,3),(1424521377317301656,870,3),(2136782065975952461,871,3),(1602586549481963929,873,3),
     (1201939912111472466,875,5),(1802909868167208695,876,3),(1352182401125406327,878,5),(2028273601688109382,879,3),
     (1521205201266081172,881,3),(2281807801899121427,882,3),(1711355851424340689,884,3),(1283516888568255375,886,11),
     (1925275332852383050,887,3),(1443956499639286840,889,3),(2165934749458929911,890,3),(1624451062094197005,892,7),
     (1218338296570647657,894,5)]
    (by decide +kernel) lo1_577

set_option maxRecDepth 30000 in
private theorem lo1_627 : 1877713950548222170*2^934+1 ≤ T 1 627 :=
  long_bound
    [(1827507444855971052,895,5),(1370630583641977293,897,5),(2055945875462965794,898,5),(1541959406597224251,900,5),
     (1156469554947918090,902,7),(1734704332421876425,903,3),(1301028249316406830,905,3),(1951542373974609669,906,5),
     (1463656780480957070,908,3),(2195485170721435450,909,3),(1646613878041076058,911,7),(1234960408530806065,913,3),
     (1852440612796209006,914,7),(1389330459597156740,916,3),(2083995689395735008,917,5),(1562996767046801211,919,5),
     (1172247575285100150,921,29),(1758371362927649865,922,7),(1318778522195736830,924,3),(1978167783293604955,925,3),
     (1483625837470203585,927,11),(2225438756205304464,928,13),(1669079067153977754,930,5),(1251809300365481835,932,7),
     (1877713950548222170,933,3)]
    (by decide +kernel) lo1_602

set_option maxRecDepth 30000 in
private theorem lo1_652 : 1446974822185179444*2^974+1 ≤ T 1 652 :=
  long_bound
    [(1408285462911166453,935,3),(2112428194366749279,936,7),(1584321145775061564,938,5),(1188240859331295965,940,3),
     (1782361288996943004,941,5),(1336770966747707173,943,3),(2005156450121560733,944,3),(1503867337591170426,946,11),
     (2255801006386754961,947,5),(1691850754790065360,949,3),(1268888066092547067,951,5),(1903332099138819321,952,5),
     (1427499074354113530,954,13),(2141248611531169827,955,5),(1605936458648377308,957,5),(1204452343986282738,959,7),
     (1806678515979424040,960,3),(1355008886984568002,962,3),(2032513330476851926,963,3),(1524384997857638740,965,3),
     (2286577496786457725,966,3),(1714933122589843266,968,5),(1286199841942382136,970,17),(1929299762913572857,971,3),
     (1446974822185179444,973,5)]
    (by decide +kernel) lo1_627

set_option maxRecDepth 30000 in
private theorem lo1_677 : 2230090622084948564*2^1013+1 ≤ T 1 677 :=
  long_bound
    [(2170462233277768980,974,7),(1627846674958326728,976,3),(1220885006218744790,978,3),(1831327509328116787,979,3),
     (1373495631996086619,981,5),(2060243447994129791,982,3),(1545182585995597184,984,3),(1158886939496697632,986,3),
     (1738330409245046358,987,17),(1303747806933784485,989,11),(1955621710400676432,990,5),(1466716282800506949,992,11),
     (2200074424200759987,993,7),(1650055818150569890,995,3),(1237541863612926952,997,3),(1856312795419390332,998,5),
     (1392234596564542221,1000,5),(2088351894846813165,1001,17),(1566263921135109643,1003,3),(1174697940851332212,1005,13),
     (1762046911276998042,1006,5),(1321535183457748484,1008,3),(1982302775186622702,1009,13),(1486727081389965927,1011,5),
     (2230090622084948564,1012,3)]
    (by decide +kernel) lo1_652

set_option maxRecDepth 30000 in
private theorem lo1_702 : 1718517871375501380*2^1053+1 ≤ T 1 702 :=
  long_bound
    [(1672567966563711002,1014,3),(1254425974922783201,1016,3),(1881638962384174564,1017,3),(1411229221788130672,1019,3),
     (2116843832682195434,1020,3),(1587632874511646481,1022,11),(1190724655883734355,1024,3),(1786086983825601070,1025,3),
     (1339565237869200565,1027,3),(2009347856803800321,1028,5),(1507010892602850147,1030,5),(2260516338904275070,1031,3),
     (1695387254178205974,1033,5),(1271540440633654431,1035,5),(1907310660950481531,1036,5),(1430482995712860999,1038,5),
     (2145724493569291231,1039,3),(1609293370176968349,1041,5),(1206970027632725968,1043,3),(1810455041449088736,1044,5),
     (1357841281086816407,1046,3),(2036761921630224487,1047,3),(1527571441222668108,1049,5),(2291357161834002051,1050,7),
     (1718517871375501380,1052,7)]
    (by decide +kernel) lo1_677

set_option maxRecDepth 30000 in
private theorem lo1_727 : 1324297607007504989*2^1093+1 ≤ T 1 727 :=
  long_bound
    [(1288888403531625914,1054,3),(1933332605297437783,1055,3),(1449999453973078042,1057,3),(2174999180959616324,1058,3),
     (1631249385719711853,1060,5),(1223437039289783879,1062,3),(1835155558934675547,1063,5),(1376366669201006370,1065,7),
     (2064550003801508022,1066,5),(1548412502851130415,1068,7),(1161309377138347764,1070,5),(1741964065707521640,1071,13),
     (1306473049280640984,1073,5),(1959709573920960996,1074,7),(1469782180440720219,1076,11),(2204673270661079859,1077,5),
     (1653504952995809791,1079,3),(1240128714746856640,1081,3),(1860193072120283996,1082,3),(1395144804090212706,1084,5),
     (2092717206135318817,1085,3),(1569537904601488150,1087,3),(1177153428451115974,1089,3),(1765730142676673852,1090,3),
     (1324297607007504989,1092,3)]
    (by decide +kernel) lo1_702

set_option maxRecDepth 30000 in
private theorem lo1_752 : 2041019393673330910*2^1132+1 ≤ T 1 752 :=
  long_bound
    [(1986446410511256994,1093,3),(1489834807883442577,1095,3),(2234752211825163186,1096,5),(1676064158868871764,1098,5),
     (1257048119151653553,1100,5),(1885572178727480023,1101,3),(1414179134045609680,1103,3),(2121268701068413349,1104,3),
     (1590951525801309876,1106,11),(1193213644350982184,1108,3),(1789820466526472935,1109,3),(1342365349894854397,1111,3),
     (2013548024842280879,1112,3),(1510161018631710290,1114,3),(2265241527947563630,1115,3),(1698931145960672197,1117,3),
     (1274198359470503916,1119,5),(1911297539205755796,1120,5),(1433473154404316844,1122,5),(2150209731606474948,1123,7),
     (1612657298704855722,1125,13),(1209492974028641746,1127,3),(1814239461042961908,1128,5),(1360679595782220980,1130,3),
     (2041019393673330910,1131,3)]
    (by decide +kernel) lo1_727

set_option maxRecDepth 30000 in
private theorem lo1_777 : 1572818731721468122*2^1172+1 ≤ T 1 777 :=
  long_bound
    [(1530764545254998050,1133,3),(2296146817882496909,1134,3),(1722110113411872135,1136,11),(1291582585058903900,1138,3),
     (1937373877588355665,1139,3),(1453030408191266283,1141,5),(2179545612286897937,1142,3),(1634659209215173266,1144,5),
     (1225994406911378564,1146,3),(1838991610367066376,1147,5),(1379243707775299267,1149,3),(2068865561662948796,1150,3),
     (1551649171247211201,1152,5),(1163736878435407994,1154,3),(1745605317653111662,1155,3),(1309203988239833724,1157,5),
     (1963805982359749290,1158,17),(1472854486769810385,1160,11),(2209281730154715474,1161,5),(1656961297616036431,1163,3),
     (1242720973212026953,1165,3),(1864081459818039915,1166,7),(1398061094863528595,1168,3),(2097091642295292414,1169,5),
     (1572818731721468122,1171,3)]
    (by decide +kernel) lo1_752

set_option maxRecDepth 30000 in
private theorem lo1_802 : 1212021194174831110*2^1212+1 ≤ T 1 802 :=
  long_bound
    [(1179614048791100392,1173,3),(1769421073186650540,1174,13),(1327065804889987878,1176,5),(1990598707334981808,1177,5),
     (1492949030501236341,1179,5),(2239423545751853514,1180,7),(1679567659313889744,1182,5),(1259675744485417305,1184,7),
     (1889513616728125785,1185,11),(1417135212546094153,1187,3),(2125702818819141045,1188,7),(1594277114114355519,1190,5),
     (1195707835585766370,1192,17),(1793561753378649273,1193,5),(1345171315033986876,1195,5),(2017756972550979978,1196,5),
     (1513317729413234957,1198,3),(2269976594119852021,1199,3),(1702482445589888623,1201,3),(1276861834192416355,1203,3),
     (1915292751288624234,1204,11),(1436469563466467894,1206,3),(2154704345199701640,1207,11),(1616028258899775387,1209,7),
     (1212021194174831110,1211,3)]
    (by decide +kernel) lo1_777

set_option maxRecDepth 30000 in
private theorem lo1_827 : 1867977975467203334*2^1251+1 ≤ T 1 827 :=
  long_bound
    [(1818031791262246659,1212,7),(1363523843446684986,1214,17),(2045285765170027321,1215,3),(1533964323877520335,1217,3),
     (2300946485816280416,1218,3),(1725709864362210143,1220,3),(1294282398271656075,1222,11),(1941423597407484048,1223,7),
     (1456067698055612665,1225,3),(2184101547083418330,1226,7),(1638076160312563583,1228,3),(1228557120234422631,1230,7),
     (1842835680351632640,1231,11),(1382126760263724427,1233,3),(2073190140395586320,1234,3),(1554892605296688711,1236,5),
     (1166169453972515945,1238,3),(1749254180958773392,1239,3),(1311940635719079763,1241,3),(1967910953578618655,1242,3),
     (1475933215183963938,1244,5),(2213899822775945899,1245,3),(1660424867081959408,1247,3),(1245318650311469482,1249,3),
     (1867977975467203334,1250,3)]
    (by decide +kernel) lo1_802

set_option maxRecDepth 30000 in
private theorem lo1_852 : 1439472235964553666*2^1291+1 ≤ T 1 852 :=
  long_bound
    [(1400983481600402288,1252,3),(2101475222400603255,1253,11),(1576106416800451896,1255,5),(1182079812600338832,1257,11),
     (1773119718900507632,1258,3),(1329839789175379028,1260,3),(1994759683763068158,1261,5),(1496069762822301025,1263,3),
     (2244104644233451038,1264,5),(1683078483175087487,1266,3),(1262308862381315564,1268,3),(1893463293571973304,1269,5),
     (1420097470178978652,1271,5),(2130146205268467855,1272,11),(1597609653951350576,1274,3),(1198207240463512434,1276,7),
     (1797310860695268604,1277,3),(1347983145521451081,1279,5),(2021974718282176128,1280,5),(1516481038711631787,1282,5),
     (2274721558067447658,1283,11),(1706041168550585374,1285,3),(1279530876412937988,1287,11),(1919296314619405275,1288,7),
     (1439472235964553666,1290,7)]
    (by decide +kernel) lo1_827

set_option maxRecDepth 30000 in
private theorem lo1_877 : 2218527568661021970*2^1330+1 ≤ T 1 877 :=
  long_bound
    [(2159208353946830308,1291,3),(1619406265460122290,1293,11),(1214554699095090838,1295,3),(1821832048642636028,1296,3),
     (1366374036481976796,1298,11),(2049561054722964931,1299,3),(1537170791042222772,1301,7),(2305756186563333725,1302,3),
     (1729317139922500220,1304,3),(1296987854941874655,1306,13),(1945481782412811268,1307,3),(1459111336809608098,1309,3),
     (2188667005214412047,1310,3),(1641500253910808778,1312,5),(1231125190433106474,1314,5),(1846687785649659180,1315,7),
     (1385015839237243725,1317,7),(2077523758855864917,1318,5),(1558142819141898521,1320,3),(1168607114356423850,1322,3),
     (1752910671534635436,1323,5),(1314683003650976395,1325,3),(1972024505476464566,1326,3),(1479018379107348249,1328,7),
     (2218527568661021970,1329,7)]
    (by decide +kernel) lo1_852

set_option maxRecDepth 30000 in
private theorem lo1_902 : 1709607330359848983*2^1370+1 ≤ T 1 902 :=
  long_bound
    [(1663895676495764950,1331,3),(1247921757371822880,1333,7),(1871882636057734211,1334,3),(1403911977043300313,1336,3),
     (2105867965564949668,1337,3),(1579400974173710416,1339,3),(1184550730630282393,1341,3),(1776826095945423515,1342,3),
     (1332619571959067564,1344,3),(1998929357938600998,1345,5),(1499197018453950646,1347,3),(2248795527680925236,1348,3),
     (1686596645760693801,1350,7),(1264947484320519750,1352,7),(1897421226480777607,1353,3),(1423065919860582405,1355,7),
     (2134598879790872955,1356,13),(1600949159843153790,1358,7),(1200711869882365113,1360,5),(1801067804823547624,1361,3),
     (1350800853617660655,1363,11),(2026201280426490836,1364,3),(1519650960319866392,1366,3),(2279476440479799048,1367,7),
     (1709607330359848983,1369,5)]
    (by decide +kernel) lo1_877

set_option maxRecDepth 30000 in
private theorem lo1_927 : 1317431103993061654*2^1410+1 ≤ T 1 927 :=
  long_bound
    [(1282205497769886328,1371,3),(1923308246654828891,1372,3),(1442481184991121260,1374,3),(2163721777486681848,1375,17),
     (1622791333115011002,1377,7),(1217093499836256642,1379,5),(1825640249754384848,1380,3),(1369230187315788404,1382,3),
     (2053845280973682307,1383,3),(1540383960730261497,1385,7),(1155287970547695210,1387,11),(1732931955821542770,1388,13),
     (1299698966866157057,1390,3),(1949548450299235168,1391,3),(1462161337724425782,1393,7),(2193242006586638241,1394,19),
     (1644931504939977743,1396,3),(1233698628704982249,1398,5),(1850547943057472772,1399,5),(1387910957293104514,1401,3),
     (2081866435939656452,1402,3),(1561399826954741219,1404,3),(1171049870216055411,1406,19),(1756574805324083017,1407,3),
     (1317431103993061654,1409,3)]
    (by decide +kernel) lo1_902

set_option maxRecDepth 30000 in
private theorem lo1_952 : 2030436677413001198*2^1449+1 ≤ T 1 952 :=
  long_bound
    [(1976146655989591899,1410,5),(1482109991992193289,1412,7),(2223164987988289704,1413,5),(1667373740991216937,1415,3),
     (1250530305743412003,1417,5),(1875795458615117394,1418,5),(1406846593961337491,1420,3),(2110269890942006139,1421,5),
     (1582702418206504546,1423,3),(1187026813654878343,1425,3),(1780540220482316570,1426,3),(1335405165361737318,1428,5),
     (2003107748042605387,1429,3),(1502330811031953912,1431,5),(2253496216547930475,1432,23),(1690122162410947782,1434,5),
     (1267591621808210571,1436,5),(1901387432712315792,1437,7),(1426040574534236757,1439,5),(2139060861801354005,1440,3),
     (1604295646351015040,1442,3),(1203221734763261238,1444,5),(1804832602144891147,1445,3),(1353624451608668331,1447,5),
     (2030436677413001198,1448,3)]
    (by decide +kernel) lo1_927

set_option maxRecDepth 30000 in
private theorem lo1_977 : 1564663642936752008*2^1489+1 ≤ T 1 977 :=
  long_bound
    [(1522827508059750479,1450,3),(2284241262089625438,1451,7),(1713180946567218957,1453,7),(1284885709925413633,1455,3),
     (1927328564888119628,1456,3),(1445496423666089390,1458,3),(2168244635499134080,1459,3),(1626183476624350222,1461,3),
     (1219637607468262455,1463,7),(1829456411202393303,1464,5),(1372092308401794035,1466,3),(2058138462602690131,1467,3),
     (1543603846952017519,1469,3),(1157702885214012682,1471,3),(1736554327821018729,1472,7),(1302415745865763976,1474,3),
     (1953623618798645913,1475,19),(1465217714098984338,1477,5),(2197826571148475241,1478,7),(1648369928361356229,1480,7),
     (1236277446271017095,1482,3),(1854416169406525620,1483,13),(1390812127054891785,1485,7),(2086218190582336791,1486,7),
     (1564663642936752008,1488,3)]
    (by decide +kernel) lo1_952

set_option maxRecDepth 30000 in
private theorem lo1_1002 : 1205736846049952961*2^1529+1 ≤ T 1 1002 :=
  long_bound
    [(1173497732202563651,1490,3),(1760246598303843987,1491,5),(1320184948727882532,1493,11),(1980277423091822789,1494,3),
     (1485208067318865755,1496,3),(2227812100978298079,1497,5),(1670859075733722975,1499,7),(1253144306800291455,1501,7),
     (1879716460200436331,1502,3),(1409787345150324981,1504,5),(2114681017725487044,1505,5),(1586010763294114630,1507,3),
     (1189508072470585380,1509,7),(1784262108705877761,1510,13),(1338196581529408199,1512,3),(2007294872294112229,1513,3),
     (1505471154220582978,1515,3),(2258206731330873963,1516,5),(1693655048498154417,1518,5),(1270241286373614650,1520,3),
     (1905361929560420997,1521,7),(1429021447170315663,1523,17),(2143532170755473303,1524,3),(1607649128066604704,1526,3),
     (1205736846049952961,1528,5)]
    (by decide +kernel) lo1_977

set_option maxRecDepth 30000 in
private theorem lo1_1027 : 1858292481563413053*2^1568+1 ≤ T 1 1027 :=
  long_bound
    [(1808605269074928672,1529,7),(1356453951806196415,1531,3),(2034680927709293900,1532,3),(1526010695781970257,1534,5),
     (2289016043672955241,1535,3),(1716762032754714877,1537,3),(1287571524566035357,1539,3),(1931357286849052223,1540,3),
     (1448517965136789069,1542,5),(2172776947705183588,1543,3),(1629582710778887667,1545,17),(1222187033084164980,1547,13),
     (1833280549626246833,1548,3),(1374960412219685090,1550,3),(2062440618329527365,1551,7),(1546830463747145523,1553,5),
     (1160122847810359140,1555,7),(1740184271715538253,1556,3),(1305138203786653610,1558,3),(1957707305679977857,1559,3),
     (1468280479259982844,1561,3),(2202420718889974116,1562,7),(1651815539167479989,1564,3),(1238861654375609580,1566,7),
     (1858292481563413053,1567,7)]
    (by decide +kernel) lo1_1002

set_option maxRecDepth 30000 in
private theorem lo1_1052 : 1432008550766321466*2^1608+1 ≤ T 1 1052 :=
  long_bound
    [(1393719361172558937,1569,7),(2090579041758838400,1570,3),(1567934281319128179,1572,7),(1175950710989345909,1574,3),
     (1763926066484018655,1575,7),(1322944549863012937,1577,3),(1984416824794518969,1578,5),(1488312618595889021,1580,3),
     (2232468927893831685,1581,7),(1674351695920372497,1583,5),(1255763771940279343,1585,3),(1883645657910418706,1586,3),
     (1412734243432812996,1588,5),(2119101365149218964,1589,3),(1589326023861911556,1591,5),(1191994517896433419,1593,3),
     (1787991776844650016,1594,7),(1340993832633486660,1596,7),(2011490748950229949,1597,3),(1508618061712672335,1599,11),
     (2262927092569008368,1600,3),(1697195319426754436,1602,3),(1272896489570065811,1604,3),(1909344734355097227,1605,7),
     (1432008550766321466,1607,5)]
    (by decide +kernel) lo1_1027

set_option maxRecDepth 30000 in
private theorem lo1_1077 : 2207024469843008559*2^1647+1 ≤ T 1 1077 :=
  long_bound
    [(2148012826149481106,1608,3),(1611009619612110582,1610,5),(1208257214709082218,1612,5),(1812385822063623240,1613,17),
     (1359289366547717125,1615,3),(2038934049821575013,1616,3),(1529200537366181114,1618,3),(2293800806049271467,1619,5),
     (1720350604536953053,1621,3),(1290262953402714471,1623,5),(1935394430104071639,1624,7),(1451545822578053004,1626,5),
     (2177318733867079266,1627,5),(1632989050400309389,1629,3),(1224741787800231898,1631,3),(1837112681700347630,1632,3),
     (1377834511275260349,1634,5),(2066751766912890475,1635,3),(1550063825184667263,1637,5),(1162547868888500278,1639,3),
     (1743821803332748883,1640,3),(1307866352499561527,1642,3),(1961799528749341563,1643,7),(1471349646562005822,1645,7),
     (2207024469843008559,1646,5)]
    (by decide +kernel) lo1_1052

set_option maxRecDepth 30000 in
private theorem lo1_1102 : 1700742990633394239*2^1687+1 ≤ T 1 1102 :=
  long_bound
    [(1655268352382256389,1648,3),(1241451264286691306,1650,3),(1862176896430036033,1651,3),(1396632672322526965,1653,3),
     (2094949008483789947,1654,3),(1571211756362842445,1656,3),(1178408817272131445,1658,3),(1767613225908197085,1659,13),
     (1325709919431146947,1661,3),(1988564879146719720,1662,17),(1491423659360039459,1664,3),(2237135489040058194,1665,5),
     (1677851616780042970,1667,3),(1258388712585032025,1669,7),(1887583068877547862,1670,5),(1415687301658160630,1672,3),
     (2123530952487240940,1673,3),(1592648214365430390,1675,11),(1194486160774072650,1677,7),(1791729241161108279,1678,5),
     (1343796930870831113,1680,3),(2015695396306246477,1681,3),(1511771547229684122,1683,5),(2267657320844525775,1684,7),
     (1700742990633394239,1686,5)]
    (by decide +kernel) lo1_1077

set_option maxRecDepth 30000 in
private theorem lo1_1127 : 1310600203900034354*2^1727+1 ≤ T 1 1127 :=
  long_bound
    [(1275557242975045196,1688,3),(1913335864462567785,1689,7),(1435001898346925256,1691,5),(2152502847520387665,1692,7),
     (1614377135640289577,1694,3),(1210782851730216530,1696,3),(1816174277595324750,1697,7),(1362130708196493372,1699,5),
     (2043196062294739254,1700,13),(1532397046721054327,1702,3),(2298595570081581232,1703,3),(1723946677561185879,1705,5),
     (1292960008170889086,1707,5),(1939440012256332714,1708,11),(1454580009192248217,1710,5),(2181870013788372282,1711,5),
     (1636402510341278707,1713,3),(1227301882755958812,1715,5),(1840952824133938005,1716,7),(1380714618100451859,1718,5),
     (2071071927150676693,1719,3),(1553303945363006203,1721,3),(1164977959022253706,1723,3),(1747466938533379506,1724,5),
     (1310600203900034354,1726,3)]
    (by decide +kernel) lo1_1102

set_option maxRecDepth 30000 in
private theorem lo1_1152 : 2019908832695661697*2^1766+1 ≤ T 1 1152 :=
  long_bound
    [(1965900305850049963,1727,3),(1474425229387536160,1729,3),(2211637844081302934,1730,3),(1658728383060975960,1732,11),
     (1244046287295730386,1734,7),(1866069430943594830,1735,3),(1399552073207696088,1737,5),(2099328109811543909,1738,3),
     (1574496082358657855,1740,3),(1180872061768993116,1742,7),(1771308092653489455,1743,7),(1328481069490116778,1745,3),
     (1992721604235174135,1746,7),(1494541203176379894,1748,7),(2241811804764569290,1749,3),(1681358853573426958,1751,3),
     (1261019140180069834,1753,3),(1891528710270104487,1754,5),(1418646532702578111,1756,5),(2127969799053867163,1757,3),
     (1595977349290399846,1759,3),(1196983011967799868,1761,5),(1795474517951699510,1762,3),(1346605888463774481,1764,5),
     (2019908832695661697,1765,3)]
    (by decide +kernel) lo1_1127

set_option maxRecDepth 30000 in
private theorem lo1_1177 : 1556550838410043198*2^1806+1 ≤ T 1 1177 :=
  long_bound
    [(1514931624521746095,1767,13),(2272397436782616608,1768,3),(1704298077586961480,1770,3),(1278223558190220905,1772,3),
     (1917335337285331263,1773,5),(1438001502963997030,1775,3),(2157002254445995254,1776,11),(1617751690834496367,1778,5),
     (1213313768125871825,1780,3),(1819970652188807725,1781,3),(1364977989141604503,1783,7),(2047466983712406200,1784,3),
     (1535600237784303096,1786,19),(2303400356676454522,1787,3),(1727550267507340875,1789,7),(1295662700630505436,1791,3),
     (1943494050945757626,1792,5),(1457620538209317425,1794,3),(2186430807313976068,1795,3),(1639823105485481764,1797,3),
     (1229867329114110886,1799,3),(1844800993671164796,1800,5),(1383600745253373267,1802,5),(2075401117880059848,1803,11),
     (1556550838410043198,1805,3)]
    (by decide +kernel) lo1_1152

set_option maxRecDepth 30000 in
theorem lo1_1202 : 1199485082364633513*2^1846+1 ≤ T 1 1202 :=
  long_bound
    [(1167413128807532313,1807,11),(1751119693211296851,1808,5),(1313339769908472326,1810,3),(1970009654862708193,1811,3),
     (1477507241147030787,1813,7),(2216260861720545299,1814,3),(1662195646290407700,1816,7),(1246646734717805630,1818,3),
     (1869970102076708167,1819,3),(1402477576557531019,1821,3),(2103716364836295486,1822,7),(1577787273627221118,1824,5),
     (1183340455220414211,1826,11),(1775010682830620566,1827,3),(1331258012122965414,1829,5),(1996887018184448075,1830,3),
     (1497665263638334385,1832,3),(2246497895457501387,1833,7),(1684873421593124823,1835,7),(1263655066194843408,1837,5),
     (1895482599292265084,1838,3),(1421611949469196716,1840,5),(2132417924203795044,1841,5),(1599313443152845797,1843,5),
     (1199485082364633513,1845,5)]
    (by decide +kernel) lo1_1177

end A229609_R1_H1

theorem OMA.solution : OMA.R_oeis_a229609_R2_H1_R1_H2_R1.H1 :=
  A229609_R1_H1.lo1_1202
