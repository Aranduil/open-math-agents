import OMAReductions.R_oeis_a229607_R2_H1_R1_H4_R1

namespace A229607_R3_H1
open OMA.S_oeis_a229607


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

private noncomputable def nextStart (ss : List ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∀ s ∈ ss, ∀ k : ℕ, p ≠ step^[k] s}

private theorem orbit_mono (s : ℕ) (hs : s ≤ step s) :
    Monotone (fun k : ℕ ↦ step^[k] s) := by
  have hm : Monotone step := fun _ _ h ↦ Nat.findGreatest_mono_right Nat.Prime (by omega)
  apply monotone_nat_of_le_succ
  intro k
  rw [Function.iterate_succ_apply]
  exact hm.iterate k hs

private theorem next_eq (ss : List ℕ) (p cut : ℕ) (hp : p.Prime)
    (hl : ∀ x : Fin p, x.val.Prime →
      ss.any (fun s ↦ (List.range cut).any (fun k ↦ x.val == step^[k] s)) = true)
    (hu : ss.all (fun s ↦ decide (s ≤ step s ∧ p < step^[cut] s) &&
      (List.range cut).all (fun k ↦ p != step^[k] s)) = true) :
    nextStart ss = p := by
  let S : Set ℕ := {x | x.Prime ∧ ∀ s ∈ ss, ∀ k : ℕ, x ≠ step^[k] s}
  have hpS : p ∈ S := by
    refine ⟨hp, ?_⟩
    intro s hs k
    have h := List.all_eq_true.mp hu s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at h
    by_cases hk : k < cut
    · exact h.2 k (List.mem_range.mpr hk)
    · exact (h.1.2.trans_le (orbit_mono s h.1.1 (by omega : cut ≤ k))).ne
  change sInf S = p
  apply le_antisymm (Nat.sInf_le hpS)
  by_contra! hx
  have hm : sInf S ∈ S := Nat.sInf_mem ⟨p, hpS⟩
  have h := hl ⟨sInf S, hx⟩ hm.1
  simp only [List.any_eq_true, beq_iff_eq] at h
  obtain ⟨s, hs, k, _, he⟩ := h
  exact hm.2 s hs k he

private theorem starts_one : starts 1 = [2] := by
  change [] ++ [nextStart []] = _
  rw [next_eq [] 2 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

private theorem starts_two : starts 2 = [2, 11] := by
  change starts 1 ++ [nextStart (starts 1)] = _
  rw [starts_one, next_eq [2] 11 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

set_option maxRecDepth 20000 in
private theorem starts_three : starts 3 = [2, 11, 17] := by
  change starts 2 ++ [nextStart (starts 2)] = _
  rw [starts_two, next_eq [2, 11] 17 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

set_option maxRecDepth 20000 in
private theorem starts_four : starts 4 = [2, 11, 17, 29] := by
  change starts 3 ++ [nextStart (starts 3)] = _
  rw [starts_three, next_eq [2, 11, 17] 29 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rfl

private theorem advance {r k x y : ℕ} (hx : x ≤ T r k) (hy : y.Prime)
    (hg : y < 2*x) : y ≤ T r (k+1) := by
  change y ≤ step^[k+1] (start r)
  rw [Function.iterate_succ_apply']
  apply Nat.le_findGreatest _ hy
  change y ≤ 2 * T r k - 1
  omega

/-- Short primes come with Lucas certificates. Only the gaps need checking here. -/
private def shortChain (x z : ℕ) : List {p : ℕ // p.Prime} → Bool
  | [] => x == z
  | p :: rest => decide (p.val < 2*x) && shortChain p.val z rest

private theorem short_bound {r k x z : ℕ} (ps : List {p : ℕ // p.Prime})
    (h : shortChain x z ps = true) (hx : x ≤ T r k) : z ≤ T r (k+ps.length) := by
  induction ps generalizing k x with
  | nil =>
    simp [shortChain] at h
    simpa [h] using hx
  | cons p ps ih =>
    simp only [shortChain, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [Nat.add_assoc, Nat.add_comm 1] using ih h.2 (advance hx p.property h.1)

/-- Each pair encodes the candidate c * 2^(j+1) + 1 and a Proth witness.
The exponent increases by one along the list. -/
private def longChain (j x z : ℕ) : List (ℕ × ℕ) → Bool
  | [] => x == z
  | (c,a) :: rest =>
    let n := c * 2^(j+1) + 1
    decide (n < 2*x ∧ 2 < n ∧ n % 2 = 1 ∧ n ≤ (2^(j+1))^2 ∧
      runSq n a c j + 1 = n) && longChain (j+1) n z rest

private theorem long_bound {r k x z j : ℕ} (ps : List (ℕ × ℕ))
    (h : longChain j x z ps = true) (hx : x ≤ T r k) : z ≤ T r (k+ps.length) := by
  induction ps generalizing j k x with
  | nil =>
    simp [longChain] at h
    simpa [h] using hx
  | cons pair ps ih =>
    obtain ⟨c,a⟩ := pair
    simp only [longChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hg, hn, ho, hs, hr⟩, ht⟩ := h
    simpa [Nat.add_assoc, Nat.add_comm 1] using
      ih ht (advance hx (proth hn ho hs hr) hg)

private abbrev CertifiedPrime := {p : ℕ // p.Prime}

private def small (p : ℕ) (h : p.Prime := by decide +kernel) : CertifiedPrime := ⟨p, h⟩

private def certified (p a : ℕ) (fs : Factors) (h : factorProduct fs = p-1 ∧
    powRem p a (p-1) = 1 ∧ fs.all (fun f ↦ powRem p a ((p-1)/f.1.val) % p != 1 % p) = true
    := by decide +kernel) : CertifiedPrime := ⟨p, lucas p a fs h⟩

/- Lucas certificates for the first 100 steps of each chain, in increasing order
so that each factor has already been certified. -/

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
private def p163 := small 163
private def p167 := small 167
private def p173 := small 173
private def p179 := small 179
private def p181 := small 181
private def p191 := small 191
private def p193 := small 193
private def p197 := small 197
private def p199 := small 199
private def p211 := small 211
private def p229 := small 229
private def p233 := small 233
private def p239 := small 239
private def p241 := small 241
private def p251 := certified 251 6
  [(p2, 1), (p5, 3)]
private def p257 := certified 257 3
  [(p2, 8)]
private def p263 := certified 263 5
  [(p2, 1), (p131, 1)]
private def p269 := certified 269 2
  [(p2, 2), (p67, 1)]
private def p271 := certified 271 6
  [(p2, 1), (p3, 3), (p5, 1)]
private def p277 := certified 277 5
  [(p2, 2), (p3, 1), (p23, 1)]
private def p283 := certified 283 3
  [(p2, 1), (p3, 1), (p47, 1)]
private def p307 := certified 307 5
  [(p2, 1), (p3, 2), (p17, 1)]
private def p311 := certified 311 17
  [(p2, 1), (p5, 1), (p31, 1)]
private def p313 := certified 313 10
  [(p2, 3), (p3, 1), (p13, 1)]
private def p317 := certified 317 2
  [(p2, 2), (p79, 1)]
private def p353 := certified 353 3
  [(p2, 5), (p11, 1)]
private def p359 := certified 359 7
  [(p2, 1), (p179, 1)]
private def p367 := certified 367 6
  [(p2, 1), (p3, 1), (p61, 1)]
private def p373 := certified 373 2
  [(p2, 2), (p3, 1), (p31, 1)]
private def p379 := certified 379 2
  [(p2, 1), (p3, 3), (p7, 1)]
private def p383 := certified 383 5
  [(p2, 1), (p191, 1)]
private def p397 := certified 397 5
  [(p2, 2), (p3, 2), (p11, 1)]
private def p409 := certified 409 21
  [(p2, 3), (p3, 1), (p17, 1)]
private def p419 := certified 419 2
  [(p2, 1), (p11, 1), (p19, 1)]
private def p421 := certified 421 2
  [(p2, 2), (p3, 1), (p5, 1), (p7, 1)]
private def p433 := certified 433 5
  [(p2, 4), (p3, 3)]
private def p439 := certified 439 15
  [(p2, 1), (p3, 1), (p73, 1)]
private def p443 := certified 443 2
  [(p2, 1), (p13, 1), (p17, 1)]
private def p463 := certified 463 3
  [(p2, 1), (p3, 1), (p7, 1), (p11, 1)]
private def p467 := certified 467 2
  [(p2, 1), (p233, 1)]
private def p487 := certified 487 3
  [(p2, 1), (p3, 5)]
private def p491 := certified 491 2
  [(p2, 1), (p5, 1), (p7, 2)]
private def p499 := certified 499 7
  [(p2, 1), (p3, 1), (p83, 1)]
private def p503 := certified 503 5
  [(p2, 1), (p251, 1)]
private def p521 := certified 521 3
  [(p2, 3), (p5, 1), (p13, 1)]
private def p541 := certified 541 2
  [(p2, 2), (p3, 3), (p5, 1)]
private def p547 := certified 547 2
  [(p2, 1), (p3, 1), (p7, 1), (p13, 1)]
private def p557 := certified 557 2
  [(p2, 2), (p139, 1)]
private def p577 := certified 577 5
  [(p2, 6), (p3, 2)]
private def p607 := certified 607 3
  [(p2, 1), (p3, 1), (p101, 1)]
private def p641 := certified 641 3
  [(p2, 7), (p5, 1)]
private def p647 := certified 647 5
  [(p2, 1), (p17, 1), (p19, 1)]
private def p653 := certified 653 2
  [(p2, 2), (p163, 1)]
private def p659 := certified 659 2
  [(p2, 1), (p7, 1), (p47, 1)]
private def p683 := certified 683 5
  [(p2, 1), (p11, 1), (p31, 1)]
private def p719 := certified 719 11
  [(p2, 1), (p359, 1)]
private def p727 := certified 727 5
  [(p2, 1), (p3, 1), (p11, 2)]
private def p733 := certified 733 6
  [(p2, 2), (p3, 1), (p61, 1)]
private def p761 := certified 761 6
  [(p2, 3), (p5, 1), (p19, 1)]
private def p773 := certified 773 2
  [(p2, 2), (p193, 1)]
private def p787 := certified 787 2
  [(p2, 1), (p3, 1), (p131, 1)]
private def p797 := certified 797 2
  [(p2, 2), (p199, 1)]
private def p827 := certified 827 2
  [(p2, 1), (p7, 1), (p59, 1)]
private def p829 := certified 829 2
  [(p2, 2), (p3, 2), (p23, 1)]
private def p839 := certified 839 11
  [(p2, 1), (p419, 1)]
private def p853 := certified 853 2
  [(p2, 2), (p3, 1), (p71, 1)]
private def p859 := certified 859 2
  [(p2, 1), (p3, 1), (p11, 1), (p13, 1)]
private def p877 := certified 877 2
  [(p2, 2), (p3, 1), (p73, 1)]
private def p881 := certified 881 3
  [(p2, 4), (p5, 1), (p11, 1)]
private def p911 := certified 911 17
  [(p2, 1), (p5, 1), (p7, 1), (p13, 1)]
private def p919 := certified 919 7
  [(p2, 1), (p3, 3), (p17, 1)]
private def p971 := certified 971 6
  [(p2, 1), (p5, 1), (p97, 1)]
private def p977 := certified 977 3
  [(p2, 4), (p61, 1)]
private def p1009 := certified 1009 11
  [(p2, 4), (p3, 2), (p7, 1)]
private def p1013 := certified 1013 3
  [(p2, 2), (p11, 1), (p23, 1)]
private def p1033 := certified 1033 5
  [(p2, 3), (p3, 1), (p43, 1)]
private def p1039 := certified 1039 3
  [(p2, 1), (p3, 1), (p173, 1)]
private def p1069 := certified 1069 6
  [(p2, 2), (p3, 1), (p89, 1)]
private def p1097 := certified 1097 3
  [(p2, 3), (p137, 1)]
private def p1103 := certified 1103 5
  [(p2, 1), (p19, 1), (p29, 1)]
private def p1117 := certified 1117 2
  [(p2, 2), (p3, 2), (p31, 1)]
private def p1223 := certified 1223 5
  [(p2, 1), (p13, 1), (p47, 1)]
private def p1249 := certified 1249 7
  [(p2, 5), (p3, 1), (p13, 1)]
private def p1277 := certified 1277 2
  [(p2, 2), (p11, 1), (p29, 1)]
private def p1319 := certified 1319 13
  [(p2, 1), (p659, 1)]
private def p1321 := certified 1321 13
  [(p2, 3), (p3, 1), (p5, 1), (p11, 1)]
private def p1459 := certified 1459 3
  [(p2, 1), (p3, 6)]
private def p1523 := certified 1523 2
  [(p2, 1), (p761, 1)]
private def p1531 := certified 1531 2
  [(p2, 1), (p3, 2), (p5, 1), (p17, 1)]
private def p1549 := certified 1549 2
  [(p2, 2), (p3, 2), (p43, 1)]
private def p1559 := certified 1559 19
  [(p2, 1), (p19, 1), (p41, 1)]
private def p1567 := certified 1567 3
  [(p2, 1), (p3, 3), (p29, 1)]
private def p1571 := certified 1571 2
  [(p2, 1), (p5, 1), (p157, 1)]
private def p1583 := certified 1583 5
  [(p2, 1), (p7, 1), (p113, 1)]
private def p1597 := certified 1597 11
  [(p2, 2), (p3, 1), (p7, 1), (p19, 1)]
private def p1637 := certified 1637 2
  [(p2, 2), (p409, 1)]
private def p1693 := certified 1693 2
  [(p2, 2), (p3, 2), (p47, 1)]
private def p1733 := certified 1733 2
  [(p2, 2), (p433, 1)]
private def p1811 := certified 1811 6
  [(p2, 1), (p5, 1), (p181, 1)]
private def p1823 := certified 1823 5
  [(p2, 1), (p911, 1)]
private def p1831 := certified 1831 3
  [(p2, 1), (p3, 1), (p5, 1), (p61, 1)]
private def p1913 := certified 1913 3
  [(p2, 3), (p239, 1)]
private def p2027 := certified 2027 2
  [(p2, 1), (p1013, 1)]
private def p2029 := certified 2029 2
  [(p2, 2), (p3, 1), (p13, 2)]
private def p2237 := certified 2237 2
  [(p2, 2), (p13, 1), (p43, 1)]
private def p2251 := certified 2251 7
  [(p2, 1), (p3, 2), (p5, 3)]
private def p2269 := certified 2269 2
  [(p2, 2), (p3, 4), (p7, 1)]
private def p2309 := certified 2309 2
  [(p2, 2), (p577, 1)]
private def p2341 := certified 2341 7
  [(p2, 2), (p3, 2), (p5, 1), (p13, 1)]
private def p2357 := certified 2357 2
  [(p2, 2), (p19, 1), (p31, 1)]
private def p2381 := certified 2381 3
  [(p2, 2), (p5, 1), (p7, 1), (p17, 1)]
private def p2447 := certified 2447 5
  [(p2, 1), (p1223, 1)]
private def p2521 := certified 2521 17
  [(p2, 3), (p3, 2), (p5, 1), (p7, 1)]
private def p2549 := certified 2549 2
  [(p2, 2), (p7, 2), (p13, 1)]
private def p2609 := certified 2609 3
  [(p2, 4), (p163, 1)]
private def p2633 := certified 2633 3
  [(p2, 3), (p7, 1), (p47, 1)]
private def p2909 := certified 2909 2
  [(p2, 2), (p727, 1)]
private def p2927 := certified 2927 5
  [(p2, 1), (p7, 1), (p11, 1), (p19, 1)]
private def p3089 := certified 3089 3
  [(p2, 4), (p193, 1)]
private def p3119 := certified 3119 7
  [(p2, 1), (p1559, 1)]
private def p3137 := certified 3137 3
  [(p2, 6), (p7, 2)]
private def p3167 := certified 3167 5
  [(p2, 1), (p1583, 1)]
private def p3271 := certified 3271 3
  [(p2, 1), (p3, 1), (p5, 1), (p109, 1)]
private def p3331 := certified 3331 3
  [(p2, 1), (p3, 2), (p5, 1), (p37, 1)]
private def p3347 := certified 3347 2
  [(p2, 1), (p7, 1), (p239, 1)]
private def p3389 := certified 3389 3
  [(p2, 2), (p7, 1), (p11, 2)]
private def p3413 := certified 3413 2
  [(p2, 2), (p853, 1)]
private def p3433 := certified 3433 5
  [(p2, 3), (p3, 1), (p11, 1), (p13, 1)]
private def p3527 := certified 3527 5
  [(p2, 1), (p41, 1), (p43, 1)]
private def p3623 := certified 3623 5
  [(p2, 1), (p1811, 1)]
private def p3631 := certified 3631 15
  [(p2, 1), (p3, 1), (p5, 1), (p11, 2)]
private def p3739 := certified 3739 7
  [(p2, 1), (p3, 1), (p7, 1), (p89, 1)]
private def p3877 := certified 3877 2
  [(p2, 2), (p3, 1), (p17, 1), (p19, 1)]
private def p4013 := certified 4013 2
  [(p2, 2), (p17, 1), (p59, 1)]
private def p4241 := certified 4241 3
  [(p2, 4), (p5, 1), (p53, 1)]
private def p4243 := certified 4243 2
  [(p2, 1), (p3, 1), (p7, 1), (p101, 1)]
private def p4271 := certified 4271 7
  [(p2, 1), (p5, 1), (p7, 1), (p61, 1)]
private def p4691 := certified 4691 2
  [(p2, 1), (p5, 1), (p7, 1), (p67, 1)]
private def p4789 := certified 4789 2
  [(p2, 2), (p3, 2), (p7, 1), (p19, 1)]
private def p4993 := certified 4993 5
  [(p2, 7), (p3, 1), (p13, 1)]
private def p5431 := certified 5431 3
  [(p2, 1), (p3, 1), (p5, 1), (p181, 1)]
private def p5743 := certified 5743 10
  [(p2, 1), (p3, 2), (p11, 1), (p29, 1)]
private def p6073 := certified 6073 10
  [(p2, 3), (p3, 1), (p11, 1), (p23, 1)]
private def p6229 := certified 6229 2
  [(p2, 2), (p3, 2), (p173, 1)]
private def p6271 := certified 6271 11
  [(p2, 1), (p3, 1), (p5, 1), (p11, 1), (p19, 1)]
private def p6703 := certified 6703 5
  [(p2, 1), (p3, 1), (p1117, 1)]
private def p6827 := certified 6827 2
  [(p2, 1), (p3413, 1)]
private def p6871 := certified 6871 3
  [(p2, 1), (p3, 1), (p5, 1), (p229, 1)]
private def p7489 := certified 7489 7
  [(p2, 6), (p3, 2), (p13, 1)]
private def p7753 := certified 7753 10
  [(p2, 3), (p3, 1), (p17, 1), (p19, 1)]
private def p7853 := certified 7853 2
  [(p2, 2), (p13, 1), (p151, 1)]
private def p8353 := certified 8353 5
  [(p2, 5), (p3, 2), (p29, 1)]
private def p8363 := certified 8363 2
  [(p2, 1), (p37, 1), (p113, 1)]
private def p8753 := certified 8753 3
  [(p2, 4), (p547, 1)]
private def p8849 := certified 8849 3
  [(p2, 4), (p7, 1), (p79, 1)]
private def p8929 := certified 8929 11
  [(p2, 5), (p3, 2), (p31, 1)]
private def p9239 := certified 9239 19
  [(p2, 1), (p31, 1), (p149, 1)]
private def p9619 := certified 9619 2
  [(p2, 1), (p3, 1), (p7, 1), (p229, 1)]
private def p9829 := certified 9829 10
  [(p2, 2), (p3, 3), (p7, 1), (p13, 1)]
private def p10613 := certified 10613 2
  [(p2, 2), (p7, 1), (p379, 1)]
private def p11321 := certified 11321 3
  [(p2, 3), (p5, 1), (p283, 1)]
private def p11471 := certified 11471 11
  [(p2, 1), (p5, 1), (p31, 1), (p37, 1)]
private def p11579 := certified 11579 2
  [(p2, 1), (p7, 1), (p827, 1)]
private def p11593 := certified 11593 5
  [(p2, 3), (p3, 2), (p7, 1), (p23, 1)]
private def p11621 := certified 11621 2
  [(p2, 2), (p5, 1), (p7, 1), (p83, 1)]
private def p12541 := certified 12541 14
  [(p2, 2), (p3, 1), (p5, 1), (p11, 1), (p19, 1)]
private def p12583 := certified 12583 5
  [(p2, 1), (p3, 3), (p233, 1)]
private def p12821 := certified 12821 2
  [(p2, 2), (p5, 1), (p641, 1)]
private def p13613 := certified 13613 2
  [(p2, 2), (p41, 1), (p83, 1)]
private def p14143 := certified 14143 3
  [(p2, 1), (p3, 1), (p2357, 1)]
private def p14347 := certified 14347 3
  [(p2, 1), (p3, 2), (p797, 1)]
private def p14489 := certified 14489 3
  [(p2, 3), (p1811, 1)]
private def p14759 := certified 14759 17
  [(p2, 1), (p47, 1), (p157, 1)]
private def p15907 := certified 15907 2
  [(p2, 1), (p3, 1), (p11, 1), (p241, 1)]
private def p16217 := certified 16217 3
  [(p2, 3), (p2027, 1)]
private def p16931 := certified 16931 2
  [(p2, 1), (p5, 1), (p1693, 1)]
private def p17321 := certified 17321 3
  [(p2, 3), (p5, 1), (p433, 1)]
private def p18041 := certified 18041 3
  [(p2, 3), (p5, 1), (p11, 1), (p41, 1)]
private def p19001 := certified 19001 3
  [(p2, 3), (p5, 3), (p19, 1)]
private def p19993 := certified 19993 10
  [(p2, 3), (p3, 1), (p7, 2), (p17, 1)]
private def p22727 := certified 22727 5
  [(p2, 1), (p11, 1), (p1033, 1)]
private def p22943 := certified 22943 5
  [(p2, 1), (p11471, 1)]
private def p23417 := certified 23417 3
  [(p2, 3), (p2927, 1)]
private def p24917 := certified 24917 2
  [(p2, 2), (p6229, 1)]
private def p25073 := certified 25073 3
  [(p2, 4), (p1567, 1)]
private def p25219 := certified 25219 2
  [(p2, 1), (p3, 3), (p467, 1)]
private def p25447 := certified 25447 3
  [(p2, 1), (p3, 1), (p4241, 1)]
private def p25643 := certified 25643 2
  [(p2, 1), (p12821, 1)]
private def p26203 := certified 26203 3
  [(p2, 1), (p3, 1), (p11, 1), (p397, 1)]
private def p27427 := certified 27427 5
  [(p2, 1), (p3, 1), (p7, 1), (p653, 1)]
private def p28687 := certified 28687 6
  [(p2, 1), (p3, 1), (p7, 1), (p683, 1)]
private def p29207 := certified 29207 5
  [(p2, 1), (p17, 1), (p859, 1)]
private def p30389 := certified 30389 2
  [(p2, 2), (p71, 1), (p107, 1)]
private def p32467 := certified 32467 2
  [(p2, 1), (p3, 1), (p7, 1), (p773, 1)]
private def p34603 := certified 34603 2
  [(p2, 1), (p3, 1), (p73, 1), (p79, 1)]
private def p40093 := certified 40093 2
  [(p2, 2), (p3, 1), (p13, 1), (p257, 1)]
private def p41681 := certified 41681 3
  [(p2, 4), (p5, 1), (p521, 1)]
private def p47119 := certified 47119 3
  [(p2, 1), (p3, 1), (p7853, 1)]
private def p50131 := certified 50131 2
  [(p2, 1), (p3, 2), (p5, 1), (p557, 1)]
private def p59833 := certified 59833 5
  [(p2, 3), (p3, 3), (p277, 1)]
private def p60779 := certified 60779 2
  [(p2, 1), (p30389, 1)]
private def p63629 := certified 63629 2
  [(p2, 2), (p15907, 1)]
private def p67927 := certified 67927 3
  [(p2, 1), (p3, 1), (p11321, 1)]
private def p72461 := certified 72461 2
  [(p2, 2), (p5, 1), (p3623, 1)]
private def p84649 := certified 84649 13
  [(p2, 3), (p3, 1), (p3527, 1)]
private def p100237 := certified 100237 5
  [(p2, 2), (p3, 1), (p8353, 1)]
private def p108421 := certified 108421 17
  [(p2, 2), (p3, 1), (p5, 1), (p13, 1), (p139, 1)]
private def p168029 := certified 168029 2
  [(p2, 2), (p7, 1), (p17, 1), (p353, 1)]
private def p180361 := certified 180361 21
  [(p2, 3), (p3, 3), (p5, 1), (p167, 1)]
private def p193603 := certified 193603 2
  [(p2, 1), (p3, 1), (p41, 1), (p787, 1)]
private def p200467 := certified 200467 3
  [(p2, 1), (p3, 2), (p7, 1), (p37, 1), (p43, 1)]
private def p207619 := certified 207619 3
  [(p2, 1), (p3, 1), (p34603, 1)]
private def p221909 := certified 221909 2
  [(p2, 2), (p29, 1), (p1913, 1)]
private def p227653 := certified 227653 2
  [(p2, 2), (p3, 1), (p61, 1), (p311, 1)]
private def p253447 := certified 253447 3
  [(p2, 1), (p3, 1), (p53, 1), (p797, 1)]
private def p316067 := certified 316067 2
  [(p2, 1), (p23, 1), (p6871, 1)]
private def p326309 := certified 326309 2
  [(p2, 2), (p29, 2), (p97, 1)]
private def p359003 := certified 359003 2
  [(p2, 1), (p7, 1), (p25643, 1)]
private def p373231 := certified 373231 11
  [(p2, 1), (p3, 2), (p5, 1), (p11, 1), (p13, 1), (p29, 1)]
private def p400931 := certified 400931 2
  [(p2, 1), (p5, 1), (p40093, 1)]
private def p407287 := certified 407287 5
  [(p2, 1), (p3, 2), (p11, 3), (p17, 1)]
private def p417239 := certified 417239 7
  [(p2, 1), (p229, 1), (p911, 1)]
private def p447701 := certified 447701 2
  [(p2, 2), (p5, 2), (p11, 2), (p37, 1)]
private def p498857 := certified 498857 3
  [(p2, 3), (p127, 1), (p491, 1)]
private def p626011 := certified 626011 15
  [(p2, 1), (p3, 1), (p5, 1), (p7, 1), (p11, 1), (p271, 1)]
private def p700459 := certified 700459 2
  [(p2, 1), (p3, 1), (p11, 1), (p10613, 1)]
private def p718007 := certified 718007 5
  [(p2, 1), (p359003, 1)]
private def p789001 := certified 789001 13
  [(p2, 3), (p3, 1), (p5, 3), (p263, 1)]
private def p801859 := certified 801859 2
  [(p2, 1), (p3, 1), (p107, 1), (p1249, 1)]
private def p1137553 := certified 1137553 10
  [(p2, 4), (p3, 1), (p13, 1), (p1823, 1)]
private def p1166323 := certified 1166323 2
  [(p2, 1), (p3, 1), (p29, 1), (p6703, 1)]
private def p1368803 := certified 1368803 2
  [(p2, 1), (p439, 1), (p1559, 1)]
private def p1603711 := certified 1603711 3
  [(p2, 1), (p3, 2), (p5, 1), (p103, 1), (p173, 1)]
private def p1629149 := certified 1629149 2
  [(p2, 2), (p407287, 1)]
private def p1866877 := certified 1866877 2
  [(p2, 2), (p3, 1), (p11, 1), (p14143, 1)]
private def p2005489 := certified 2005489 7
  [(p2, 4), (p3, 2), (p19, 1), (p733, 1)]
private def p2501327 := certified 2501327 5
  [(p2, 1), (p167, 1), (p7489, 1)]
private def p2564719 := certified 2564719 6
  [(p2, 1), (p3, 1), (p13, 1), (p131, 1), (p251, 1)]
private def p2585971 := certified 2585971 2
  [(p2, 1), (p3, 2), (p5, 1), (p59, 1), (p487, 1)]
private def p2617301 := certified 2617301 2
  [(p2, 2), (p5, 2), (p7, 1), (p3739, 1)]
private def p2951801 := certified 2951801 3
  [(p2, 3), (p5, 2), (p14759, 1)]
private def p2976097 := certified 2976097 5
  [(p2, 5), (p3, 1), (p29, 1), (p1069, 1)]
private def p2991041 := certified 2991041 3
  [(p2, 6), (p5, 1), (p13, 1), (p719, 1)]
private def p3201047 := certified 3201047 5
  [(p2, 1), (p1097, 1), (p1459, 1)]
private def p3207397 := certified 3207397 5
  [(p2, 2), (p3, 1), (p23, 1), (p11621, 1)]
private def p3863759 := certified 3863759 7
  [(p2, 1), (p41, 1), (p47119, 1)]
private def p4308043 := certified 4308043 2
  [(p2, 1), (p3, 1), (p718007, 1)]
private def p4424939 := certified 4424939 2
  [(p2, 1), (p7, 1), (p316067, 1)]
private def p4568327 := certified 4568327 5
  [(p2, 1), (p7, 1), (p326309, 1)]
private def p4928977 := certified 4928977 10
  [(p2, 4), (p3, 2), (p13, 1), (p2633, 1)]
private def p6403979 := certified 6403979 6
  [(p2, 1), (p7, 1), (p59, 1), (p7753, 1)]
private def p6414787 := certified 6414787 2
  [(p2, 1), (p3, 2), (p7, 3), (p1039, 1)]
private def p7234093 := certified 7234093 5
  [(p2, 2), (p3, 2), (p37, 1), (p5431, 1)]
private def p7762739 := certified 7762739 2
  [(p2, 1), (p61, 1), (p63629, 1)]
private def p7935071 := certified 7935071 7
  [(p2, 1), (p5, 1), (p11, 1), (p13, 1), (p31, 1), (p179, 1)]
private def p8063411 := certified 8063411 2
  [(p2, 1), (p5, 1), (p19, 1), (p31, 1), (p37, 2)]
private def p8241113 := certified 8241113 3
  [(p2, 3), (p11, 1), (p71, 1), (p1319, 1)]
private def p8849879 := certified 8849879 11
  [(p2, 1), (p4424939, 1)]
private def p8922937 := certified 8922937 5
  [(p2, 3), (p3, 1), (p11, 1), (p73, 1), (p463, 1)]
private def p9722611 := certified 9722611 17
  [(p2, 1), (p3, 2), (p5, 1), (p59, 1), (p1831, 1)]
private def p11448839 := certified 11448839 19
  [(p2, 1), (p79, 1), (p72461, 1)]
private def p12136219 := certified 12136219 2
  [(p2, 1), (p3, 1), (p89, 1), (p22727, 1)]
private def p12829573 := certified 12829573 6
  [(p2, 2), (p3, 2), (p7, 3), (p1039, 1)]
private def p12971573 := certified 12971573 2
  [(p2, 2), (p83, 1), (p89, 1), (p439, 1)]
private def p13707437 := certified 13707437 2
  [(p2, 2), (p19, 1), (p180361, 1)]
private def p16505677 := certified 16505677 7
  [(p2, 2), (p3, 2), (p11, 1), (p41681, 1)]
private def p17903987 := certified 17903987 2
  [(p2, 1), (p2309, 1), (p3877, 1)]
private def p19715909 := certified 19715909 2
  [(p2, 2), (p4928977, 1)]
private def p25659107 := certified 25659107 2
  [(p2, 1), (p11, 1), (p1166323, 1)]
private def p28079899 := certified 28079899 11
  [(p2, 1), (p3, 1), (p7, 1), (p11, 1), (p60779, 1)]
private def p29291989 := certified 29291989 6
  [(p2, 2), (p3, 1), (p11, 1), (p221909, 1)]
private def p48327373 := certified 48327373 2
  [(p2, 2), (p3, 2), (p59, 1), (p61, 1), (p373, 1)]
private def p51318209 := certified 51318209 3
  [(p2, 6), (p607, 1), (p1321, 1)]
private def p55339663 := certified 55339663 3
  [(p2, 1), (p3, 1), (p7, 1), (p193, 1), (p6827, 1)]
private def p56423819 := certified 56423819 2
  [(p2, 1), (p11, 1), (p2564719, 1)]
private def p87338239 := certified 87338239 3
  [(p2, 1), (p3, 1), (p13, 1), (p359, 1), (p3119, 1)]
private def p95296073 := certified 95296073 3
  [(p2, 3), (p47, 1), (p253447, 1)]
private def p95504741 := certified 95504741 3
  [(p2, 2), (p5, 1), (p23, 1), (p207619, 1)]
private def p102636403 := certified 102636403 2
  [(p2, 1), (p3, 1), (p11, 1), (p89, 1), (p101, 1), (p173, 1)]
private def p102833749 := certified 102833749 2
  [(p2, 2), (p3, 2), (p17, 1), (p168029, 1)]
private def p110948921 := certified 110948921 6
  [(p2, 3), (p5, 1), (p109, 1), (p25447, 1)]
private def p143231897 := certified 143231897 3
  [(p2, 3), (p17903987, 1)]
private def p190895051 := certified 190895051 2
  [(p2, 1), (p5, 2), (p101, 1), (p103, 1), (p367, 1)]
private def p205272803 := certified 205272803 2
  [(p2, 1), (p7, 1), (p3433, 1), (p4271, 1)]
private def p316239659 := certified 316239659 2
  [(p2, 1), (p7, 1), (p53, 1), (p179, 1), (p2381, 1)]
private def p365193743 := certified 365193743 5
  [(p2, 1), (p73, 1), (p2501327, 1)]
private def p410545549 := certified 410545549 2
  [(p2, 2), (p3, 2), (p7, 1), (p1629149, 1)]
private def p580026197 := certified 580026197 2
  [(p2, 2), (p17, 1), (p311, 1), (p27427, 1)]
private def p581029433 := certified 581029433 3
  [(p2, 3), (p2237, 1), (p32467, 1)]
private def p714968399 := certified 714968399 13
  [(p2, 1), (p14347, 1), (p24917, 1)]
private def p821091083 := certified 821091083 2
  [(p2, 1), (p7, 1), (p59, 1), (p79, 1), (p12583, 1)]
private def p851558153 := certified 851558153 3
  [(p2, 3), (p17, 2), (p439, 1), (p839, 1)]
private def p918807509 := certified 918807509 2
  [(p2, 2), (p1009, 1), (p227653, 1)]
private def p1096487687 := certified 1096487687 5
  [(p2, 1), (p7, 1), (p157, 1), (p498857, 1)]
private def p1429936799 := certified 1429936799 7
  [(p2, 1), (p714968399, 1)]
private def p1642182151 := certified 1642182151 3
  [(p2, 1), (p3, 1), (p5, 2), (p7, 1), (p17, 1), (p197, 1), (p467, 1)]
private def p2411951917 := certified 2411951917 2
  [(p2, 2), (p3, 1), (p11, 1), (p269, 1), (p67927, 1)]
private def p2549126467 := certified 2549126467 5
  [(p2, 1), (p3, 2), (p31, 1), (p4568327, 1)]
private def p3284364271 := certified 3284364271 3
  [(p2, 1), (p3, 1), (p5, 1), (p11, 1), (p1733, 1), (p5743, 1)]
private def p3411672067 := certified 3411672067 3
  [(p2, 1), (p3, 2), (p11, 1), (p89, 1), (p193603, 1)]
private def p3661220977 := certified 3661220977 5
  [(p2, 4), (p3, 1), (p7, 1), (p61, 1), (p73, 1), (p2447, 1)]
private def p6120148609 := certified 6120148609 17
  [(p2, 7), (p3, 2), (p7, 2), (p108421, 1)]
private def p6568728541 := certified 6568728541 6
  [(p2, 2), (p3, 1), (p5, 1), (p11, 1), (p1733, 1), (p5743, 1)]
private def p8676398603 := certified 8676398603 2
  [(p2, 1), (p19, 1), (p53, 1), (p4308043, 1)]
private def p8941121837 := certified 8941121837 2
  [(p2, 2), (p53, 1), (p113, 1), (p373231, 1)]
private def p9266329649 := certified 9266329649 3
  [(p2, 4), (p79, 1), (p251, 1), (p29207, 1)]
private def p9985402891 := certified 9985402891 3
  [(p2, 1), (p3, 2), (p5, 1), (p110948921, 1)]
private def p13137457079 := certified 13137457079 13
  [(p2, 1), (p23, 1), (p31, 1), (p2909, 1), (p3167, 1)]
private def p16059097349 := certified 16059097349 2
  [(p2, 2), (p7, 1), (p19993, 1), (p28687, 1)]
private def p17516609423 := certified 17516609423 5
  [(p2, 1), (p13, 1), (p23, 1), (p29291989, 1)]
private def p18534354857 := certified 18534354857 3
  [(p2, 3), (p17, 1), (p73, 1), (p1866877, 1)]
private def p18614699447 := certified 18614699447 5
  [(p2, 1), (p7, 1), (p97, 1), (p13707437, 1)]
private def p19440398893 := certified 19440398893 2
  [(p2, 2), (p3, 1), (p17, 1), (p95296073, 1)]
private def p20342269517 := certified 20342269517 2
  [(p2, 2), (p19, 1), (p37, 1), (p7234093, 1)]
private def p21831137131 := certified 21831137131 2
  [(p2, 1), (p3, 1), (p5, 1), (p11, 1), (p31, 1), (p239, 1), (p8929, 1)]
private def p26274914143 := certified 26274914143 5
  [(p2, 1), (p3, 1), (p19, 1), (p13613, 1), (p16931, 1)]
private def p52549828271 := certified 52549828271 13
  [(p2, 1), (p5, 1), (p433, 1), (p12136219, 1)]
private def p61412774077 := certified 61412774077 2
  [(p2, 2), (p3, 4), (p23, 1), (p8241113, 1)]
private def p105099656539 := certified 105099656539 11
  [(p2, 1), (p3, 1), (p17516609423, 1)]
private def p134643269399 := certified 134643269399 7
  [(p2, 1), (p11, 1), (p6120148609, 1)]
private def p146076753677 := certified 146076753677 3
  [(p2, 2), (p7, 1), (p647, 1), (p8063411, 1)]
private def p147112582003 := certified 147112582003 2
  [(p2, 1), (p3, 1), (p977, 1), (p2609, 1), (p9619, 1)]
private def p184838210857 := certified 184838210857 10
  [(p2, 3), (p3, 2), (p13, 2), (p877, 1), (p17321, 1)]
private def p210199313069 := certified 210199313069 2
  [(p2, 2), (p26203, 1), (p2005489, 1)]
private def p420398626129 := certified 420398626129 7
  [(p2, 4), (p3, 1), (p13, 1), (p23, 1), (p29291989, 1)]
private def p452668972751 := certified 452668972751 7
  [(p2, 1), (p5, 3), (p313, 1), (p499, 1), (p11593, 1)]
private def p840797252159 := certified 840797252159 7
  [(p2, 1), (p2251, 1), (p9829, 1), (p19001, 1)]
private def p1418412497813 := certified 1418412497813 2
  [(p2, 2), (p971, 1), (p365193743, 1)]
private def p1681594504267 := certified 1681594504267 3
  [(p2, 1), (p3, 1), (p447701, 1), (p626011, 1)]
private def p1826036874173 := certified 1826036874173 2
  [(p2, 2), (p7, 1), (p25219, 1), (p2585971, 1)]
private def p2989501340879 := certified 2989501340879 7
  [(p2, 1), (p13, 1), (p167, 1), (p503, 1), (p1368803, 1)]
private def p3363189008519 := certified 3363189008519 7
  [(p2, 1), (p23, 1), (p383, 1), (p190895051, 1)]
private def p3986001787837 := certified 3986001787837 2
  [(p2, 2), (p3, 1), (p101, 1), (p439, 1), (p1597, 1), (p4691, 1)]
private def p4666538678441 := certified 4666538678441 3
  [(p2, 3), (p5, 1), (p137, 1), (p851558153, 1)]
private def p4850571189701 := certified 4850571189701 2
  [(p2, 2), (p5, 2), (p16217, 1), (p2991041, 1)]
private def p5249856013247 := certified 5249856013247 5
  [(p2, 1), (p13, 1), (p37, 1), (p59, 1), (p211, 1), (p283, 1), (p1549, 1)]
private def p6726378016999 := certified 6726378016999 3
  [(p2, 1), (p3, 2), (p307, 1), (p409, 1), (p2976097, 1)]
private def p7454341005823 := certified 7454341005823 3
  [(p2, 1), (p3, 2), (p491, 1), (p1069, 1), (p789001, 1)]
private def p9783822570143 := certified 9783822570143 5
  [(p2, 1), (p31, 1), (p499, 1), (p316239659, 1)]
private def p12126427974253 := certified 12126427974253 2
  [(p2, 2), (p3, 2), (p3527, 1), (p95504741, 1)]
private def p13452756033971 := certified 13452756033971 2
  [(p2, 1), (p5, 1), (p11, 1), (p311, 1), (p541, 1), (p659, 1), (p1103, 1)]
private def p13775622178751 := certified 13775622178751 11
  [(p2, 1), (p5, 4), (p19, 1), (p580026197, 1)]
private def p19567645140287 := certified 19567645140287 5
  [(p2, 1), (p9783822570143, 1)]
private def p21796870536011 := certified 21796870536011 2
  [(p2, 1), (p5, 1), (p107, 1), (p1277, 1), (p3331, 1), (p4789, 1)]
private def p26090193520367 := certified 26090193520367 5
  [(p2, 1), (p1459, 1), (p8941121837, 1)]
private def p26905512067913 := certified 26905512067913 3
  [(p2, 3), (p173, 1), (p19440398893, 1)]
private def p30749156649023 := certified 30749156649023 7
  [(p2, 1), (p7, 1), (p19, 1), (p29, 1), (p1523, 1), (p2617301, 1)]
private def p43048819308601 := certified 43048819308601 19
  [(p2, 3), (p3, 2), (p5, 2), (p7, 1), (p31, 1), (p79, 1), (p151, 1), (p9239, 1)]
private def p53811024135823 := certified 53811024135823 5
  [(p2, 1), (p3, 2), (p2989501340879, 1)]
private def p107622048271613 := certified 107622048271613 2
  [(p2, 2), (p7, 1), (p443, 1), (p8676398603, 1)]
private def p172195277234389 := certified 172195277234389 2
  [(p2, 2), (p3, 1), (p17, 1), (p89, 1), (p131, 1), (p4013, 1), (p18041, 1)]
private def p215244096543199 := certified 215244096543199 6
  [(p2, 1), (p3, 3), (p3986001787837, 1)]
private def p430488193086323 := certified 430488193086323 2
  [(p2, 1), (p7, 1), (p30749156649023, 1)]
private def p573984257447959 := certified 573984257447959 3
  [(p2, 1), (p3, 1), (p7, 1), (p23, 1), (p37, 1), (p16059097349, 1)]
private def p573984257448269 := certified 573984257448269 2
  [(p2, 2), (p317, 1), (p452668972751, 1)]
private def p860976386172547 := certified 860976386172547 3
  [(p2, 1), (p3, 1), (p7, 1), (p3201047, 1), (p6403979, 1)]
private def p860976386172629 := certified 860976386172629 2
  [(p2, 2), (p11, 1), (p19567645140287, 1)]
private def p1721952772345193 := certified 1721952772345193 3
  [(p2, 3), (p61, 1), (p6073, 1), (p581029433, 1)]
private def p3443905544690279 := certified 3443905544690279 7
  [(p2, 1), (p23, 1), (p41, 1), (p1826036874173, 1)]
private def p6887811089380477 := certified 6887811089380477 2
  [(p2, 2), (p3, 1), (p3271, 1), (p3631, 1), (p48327373, 1)]
private def p13775622178760921 := certified 13775622178760921 3
  [(p2, 3), (p5, 1), (p2341, 1), (p147112582003, 1)]
private def p27551244357521809 := certified 27551244357521809 23
  [(p2, 4), (p3, 1), (p7, 1), (p11, 1), (p7454341005823, 1)]
private def p55102488715043009 := certified 55102488715043009 3
  [(p2, 6), (p860976386172547, 1)]
private def p110204977430084161 := certified 110204977430084161 19
  [(p2, 6), (p3, 1), (p5, 1), (p13, 1), (p1137553, 1), (p7762739, 1)]
private def p220409954860162049 := certified 220409954860162049 3
  [(p2, 10), (p41, 1), (p5249856013247, 1)]
private def p440819909720321281 := certified 440819909720321281 7
  [(p2, 8), (p3, 1), (p5, 1), (p8849879, 1), (p12971573, 1)]
private def p881639819440642049 := certified 881639819440642049 3
  [(p2, 11), (p19, 2), (p107, 1), (p1249, 1), (p8922937, 1)]
private def p1763279638881283073 := certified 1763279638881283073 3
  [(p2, 10), (p11, 1), (p2549, 1), (p61412774077, 1)]
private def p3526559277762527233 := certified 3526559277762527233 5
  [(p2, 14), (p3, 1), (p37, 1), (p109, 1), (p173, 1), (p102833749, 1)]
private def p7053118555525046273 := certified 7053118555525046273 3
  [(p2, 13), (p607, 1), (p1418412497813, 1)]
private def p14106237111049420801 := certified 14106237111049420801 11
  [(p2, 15), (p3, 2), (p5, 2), (p17, 1), (p829, 1), (p2269, 1), (p59833, 1)]
private def p28212474222098546689 := certified 28212474222098546689 17
  [(p2, 15), (p3, 3), (p7, 1), (p11, 1), (p491, 1), (p1069, 1), (p789001, 1)]
private def p56424948444196667393 := certified 56424948444196667393 3
  [(p2, 15), (p79, 1), (p21796870536011, 1)]
private def p112849896888389271553 := certified 112849896888389271553 5
  [(p2, 16), (p3, 1), (p573984257448269, 1)]
private def p225699793776771858433 := certified 225699793776771858433 5
  [(p2, 19), (p3, 2), (p7, 1), (p313, 1), (p21831137131, 1)]
private def p451399587553541357569 := certified 451399587553541357569 7
  [(p2, 18), (p3, 4), (p17, 1), (p59, 1), (p383, 1), (p55339663, 1)]
private def p902799175107076423681 := certified 902799175107076423681 13
  [(p2, 19), (p3, 1), (p5, 1), (p7, 1), (p881, 1), (p18614699447, 1)]
private def p1805598350214149701633 := certified 1805598350214149701633 5
  [(p2, 22), (p3, 1), (p4243, 1), (p8753, 1), (p3863759, 1)]
private def p3611196700428293111809 := certified 3611196700428293111809 17
  [(p2, 21), (p3, 2), (p41, 1), (p4666538678441, 1)]
private def p7222393400856414257153 := certified 7222393400856414257153 3
  [(p2, 26), (p13, 1), (p37, 1), (p41, 1), (p59, 1), (p211, 1), (p283, 1), (p1549, 1)]
private def p14444786801712610410497 := certified 14444786801712610410497 3
  [(p2, 24), (p11, 1), (p13, 1), (p17, 2), (p19, 1), (p1096487687, 1)]
private def p28889573603425187266561 := certified 28889573603425187266561 11
  [(p2, 26), (p3, 1), (p5, 1), (p2951801, 1), (p9722611, 1)]
private def p57779147206849065910273 := certified 57779147206849065910273 5
  [(p2, 25), (p3, 2), (p3347, 1), (p4993, 1), (p11448839, 1)]
private def p115558294413696319881217 := certified 115558294413696319881217 5
  [(p2, 27), (p3, 2), (p17, 1), (p29, 1), (p53, 1), (p3661220977, 1)]
private def p231116588827391297585153 := certified 231116588827391297585153 3
  [(p2, 30), (p13, 1), (p11579, 1), (p1429936799, 1)]
private def p462233177654774273671169 := certified 462233177654774273671169 3
  [(p2, 28), (p7, 1), (p79, 1), (p3389, 1), (p918807509, 1)]
private def p924466355309537809924097 := certified 924466355309537809924097 3
  [(p2, 29), (p84649, 1), (p20342269517, 1)]
private def p1848932710619048776302593 := certified 1848932710619048776302593 3
  [(p2, 32), (p11, 1), (p11471, 1), (p3411672067, 1)]
private def p3697865421238028833128449 := certified 3697865421238028833128449 17
  [(p2, 33), (p7, 1), (p421, 1), (p146076753677, 1)]
private def p7395730842475911637368833 := certified 7395730842475911637368833 3
  [(p2, 33), (p11, 1), (p41, 1), (p103, 1), (p18534354857, 1)]
private def p14791461684951496857223169 := certified 14791461684951496857223169 3
  [(p2, 35), (p131, 1), (p22943, 1), (p143231897, 1)]
private def p29582923369902650117062657 := certified 29582923369902650117062657 5
  [(p2, 40), (p3, 1), (p1531, 1), (p8363, 1), (p700459, 1)]
private def p59165846739804475600404481 := certified 59165846739804475600404481 13
  [(p2, 38), (p3, 2), (p5, 1), (p41, 1), (p137, 1), (p851558153, 1)]
private def p118331693479603247484239873 := certified 118331693479603247484239873 3
  [(p2, 36), (p11, 1), (p61, 1), (p257, 1), (p9985402891, 1)]
private def p236663386959202921555689473 := certified 236663386959202921555689473 3
  [(p2, 37), (p19715909, 1), (p87338239, 1)]
private def p473326773918398696285798401 := certified 473326773918398696285798401 7
  [(p2, 38), (p3, 2), (p5, 2), (p19, 1), (p167, 1), (p2411951917, 1)]
private def p946653547836795743304155137 := certified 946653547836795743304155137 5
  [(p2, 40), (p3, 1), (p11, 1), (p26090193520367, 1)]
private def p1893307095673539809561804801 := certified 1893307095673539809561804801 6
  [(p2, 40), (p5, 2), (p7, 1), (p139, 1), (p2521, 1), (p28079899, 1)]
private def p3786614191346846522658521089 := certified 3786614191346846522658521089 13
  [(p2, 41), (p3, 1), (p3089, 1), (p23417, 1), (p7935071, 1)]
private def p7573228382693565501968220161 := certified 7573228382693565501968220161 3
  [(p2, 45), (p5, 1), (p43048819308601, 1)]
private def p15146456765386963878169018369 := certified 15146456765386963878169018369 17
  [(p2, 43), (p3, 1), (p7, 1), (p8849, 1), (p9266329649, 1)]
private def p30292913530772256498663817217 := certified 30292913530772256498663817217 3
  [(p2, 45), (p71, 1), (p12126427974253, 1)]
private def p60585827061543527834909147137 := certified 60585827061543527834909147137 5
  [(p2, 46), (p3, 1), (p29, 1), (p1637, 1), (p14489, 1), (p417239, 1)]
private def p121171654123086492719864872961 := certified 121171654123086492719864872961 3
  [(p2, 47), (p5, 1), (p172195277234389, 1)]
private def p242343308246171155852381126657 := certified 242343308246171155852381126657 5
  [(p2, 47), (p3, 1), (p573984257447959, 1)]
private def p484686616492341748754808832001 := certified 484686616492341748754808832001 15
  [(p2, 48), (p5, 3), (p13775622178751, 1)]
private def p969373232984672238510549237761 := certified 969373232984672238510549237761 3
  [(p2, 49), (p5, 1), (p71, 1), (p4850571189701, 1)]
private def p1938746465969296063325104242689 := certified 1938746465969296063325104242689 6
  [(p2, 52), (p17, 1), (p137, 1), (p184838210857, 1)]
private def p3877492931938589874850394800129 := certified 3877492931938589874850394800129 13
  [(p2, 51), (p3, 2), (p7, 2), (p29, 1), (p134643269399, 1)]
private def p7754985863877089677708242190337 := certified 7754985863877089677708242190337 5
  [(p2, 52), (p13, 2), (p89, 1), (p2029, 1), (p56423819, 1)]
private def p15509971727753981197032880078849 := certified 15509971727753981197032880078849 23
  [(p2, 53), (p3, 1), (p7, 1), (p19, 1), (p1693, 1), (p2549126467, 1)]
private def p31019943455507800264479174819841 := certified 31019943455507800264479174819841 7
  [(p2, 58), (p3, 1), (p5, 1), (p11, 1), (p43, 1), (p919, 1), (p16505677, 1)]

private theorem row3_0 : 29 ≤ T 3 0 := by
  unfold T start
  rw [starts_four]
  decide

set_option maxRecDepth 20000 in
private theorem row3_20 :
    25659107 ≤ T 3 20 :=
  short_bound
    [p53, p103, p199,
     p397, p787, p1571,
     p3137, p6271, p12541,
     p25073, p50131, p100237,
     p200467, p400931, p801859,
     p1603711, p3207397, p6414787,
     p12829573, p25659107]
    (by decide +kernel) row3_0

set_option maxRecDepth 20000 in
private theorem row3_40 :
    26905512067913 ≤ T 3 40 :=
  short_bound
    [p51318209, p102636403, p205272803,
     p410545549, p821091083, p1642182151,
     p3284364271, p6568728541, p13137457079,
     p26274914143, p52549828271, p105099656539,
     p210199313069, p420398626129, p840797252159,
     p1681594504267, p3363189008519, p6726378016999,
     p13452756033971, p26905512067913]
    (by decide +kernel) row3_20

set_option maxRecDepth 20000 in
private theorem row3_60 :
    28212474222098546689 ≤ T 3 60 :=
  short_bound
    [p53811024135823, p107622048271613, p215244096543199,
     p430488193086323, p860976386172629, p1721952772345193,
     p3443905544690279, p6887811089380477, p13775622178760921,
     p27551244357521809, p55102488715043009, p110204977430084161,
     p220409954860162049, p440819909720321281, p881639819440642049,
     p1763279638881283073, p3526559277762527233, p7053118555525046273,
     p14106237111049420801, p28212474222098546689]
    (by decide +kernel) row3_40

set_option maxRecDepth 20000 in
private theorem row3_80 :
    29582923369902650117062657 ≤ T 3 80 :=
  short_bound
    [p56424948444196667393, p112849896888389271553, p225699793776771858433,
     p451399587553541357569, p902799175107076423681, p1805598350214149701633,
     p3611196700428293111809, p7222393400856414257153, p14444786801712610410497,
     p28889573603425187266561, p57779147206849065910273, p115558294413696319881217,
     p231116588827391297585153, p462233177654774273671169, p924466355309537809924097,
     p1848932710619048776302593, p3697865421238028833128449, p7395730842475911637368833,
     p14791461684951496857223169, p29582923369902650117062657]
    (by decide +kernel) row3_60

set_option maxRecDepth 20000 in
private theorem row3_100 :
    31019943455507800264479174819841 ≤ T 3 100 :=
  short_bound
    [p59165846739804475600404481, p118331693479603247484239873, p236663386959202921555689473,
     p473326773918398696285798401, p946653547836795743304155137, p1893307095673539809561804801,
     p3786614191346846522658521089, p7573228382693565501968220161, p15146456765386963878169018369,
     p30292913530772256498663817217, p60585827061543527834909147137, p121171654123086492719864872961,
     p242343308246171155852381126657, p484686616492341748754808832001, p969373232984672238510549237761,
     p1938746465969296063325104242689, p3877492931938589874850394800129, p7754985863877089677708242190337,
     p15509971727753981197032880078849, p31019943455507800264479174819841]
    (by decide +kernel) row3_80

set_option maxRecDepth 20000 in
private theorem row3_125 :
    1040856583321158649027065159790373109761 ≤ T 3 125 :=
  long_bound (j := 54)
    [(1721952772343732, 3), (1721952772343713, 3), (1721952772343685, 19),
     (1721952772343662, 3), (1721952772343514, 5), (1721952772343475, 11),
     (1721952772343466, 5), (1721952772343463, 5), (1721952772343415, 11),
     (1721952772343407, 3), (1721952772343400, 13), (1721952772343338, 3),
     (1721952772343336, 3), (1721952772343328, 13), (1721952772343325, 7),
     (1721952772343269, 3), (1721952772343114, 3), (1721952772343107, 3),
     (1721952772343091, 5), (1721952772343064, 5), (1721952772343064, 5),
     (1721952772343011, 3), (1721952772343009, 3), (1721952772342897, 3),
     (1721952772342895, 3)]
    (by decide +kernel) row3_100

set_option maxRecDepth 20000 in
private theorem row3_150 :
    34925351446781626251471628573286174147769008129 ≤ T 3 150 :=
  long_bound (j := 79)
    [(1721952772342812, 5), (1721952772342790, 3), (1721952772342768, 3),
     (1721952772342722, 5), (1721952772342663, 3), (1721952772342643, 3),
     (1721952772342623, 5), (1721952772342505, 3), (1721952772342440, 7),
     (1721952772342334, 3), (1721952772342254, 5), (1721952772342245, 7),
     (1721952772342167, 5), (1721952772342143, 5), (1721952772342132, 3),
     (1721952772342124, 3), (1721952772342108, 3), (1721952772341993, 5),
     (1721952772341993, 5), (1721952772341986, 3), (1721952772341978, 7),
     (1721952772341953, 3), (1721952772341912, 7), (1721952772341909, 5),
     (1721952772341883, 3)]
    (by decide +kernel) row3_125

set_option maxRecDepth 20000 in
private theorem row3_175 :
    1171900330196154322558219674362959574613639915416584193 ≤ T 3 175 :=
  long_bound (j := 104)
    [(1721952772341875, 3), (1721952772341757, 3), (1721952772341725, 3),
     (1721952772341693, 17), (1721952772341684, 7), (1721952772341679, 3),
     (1721952772341674, 3), (1721952772341433, 3), (1721952772341419, 3),
     (1721952772341337, 3), (1721952772341320, 3), (1721952772341270, 17),
     (1721952772341263, 3), (1721952772341097, 3), (1721952772341027, 5),
     (1721952772340862, 5), (1721952772340843, 3), (1721952772340839, 3),
     (1721952772340799, 5), (1721952772340745, 11), (1721952772340745, 11),
     (1721952772340673, 5), (1721952772340619, 5), (1721952772340587, 3),
     (1721952772340441, 3)]
    (by decide +kernel) row3_150

set_option maxRecDepth 20000 in
private theorem row3_200 :
    39322449940314446094220564594650894826051623012428579325607937 ≤ T 3 200 :=
  long_bound (j := 129)
    [(1721952772340385, 17), (1721952772340325, 11), (1721952772340227, 3),
     (1721952772340226, 5), (1721952772340157, 19), (1721952772340082, 5),
     (1721952772340032, 3), (1721952772340019, 13), (1721952772339968, 5),
     (1721952772339847, 3), (1721952772339762, 3), (1721952772339718, 3),
     (1721952772339662, 7), (1721952772339554, 5), (1721952772339546, 3),
     (1721952772339499, 3), (1721952772339477, 3), (1721952772339469, 3),
     (1721952772339458, 7), (1721952772339404, 7), (1721952772339339, 3),
     (1721952772339319, 3), (1721952772339263, 19), (1721952772339140, 7),
     (1721952772339129, 3)]
    (by decide +kernel) row3_175

set_option maxRecDepth 20000 in
private theorem row3_225 :
    1319442472594231568065678232110668122024648944599507545780326200508417 ≤ T 3 225 :=
  long_bound (j := 154)
    [(1721952772339034, 3), (1721952772338957, 5), (1721952772338929, 3),
     (1721952772338922, 3), (1721952772338722, 3), (1721952772338640, 3),
     (1721952772338488, 3), (1721952772338408, 5), (1721952772338402, 5),
     (1721952772338400, 3), (1721952772338366, 5), (1721952772338304, 3),
     (1721952772338182, 3), (1721952772338136, 3), (1721952772338086, 3),
     (1721952772338057, 11), (1721952772338009, 5), (1721952772337992, 3),
     (1721952772337921, 3), (1721952772337893, 3), (1721952772337874, 5),
     (1721952772337763, 13), (1721952772337760, 7), (1721952772337292, 13),
     (1721952772337232, 5)]
    (by decide +kernel) row3_200

set_option maxRecDepth 20000 in
private theorem row3_250 :
    44273142724507078257906255736309920153476339709902124613419656214044150333441 ≤ T 3 250 :=
  long_bound (j := 179)
    [(1721952772337196, 5), (1721952772337061, 5), (1721952772337020, 3),
     (1721952772336931, 3), (1721952772336846, 3), (1721952772336839, 13),
     (1721952772336680, 7), (1721952772336617, 5), (1721952772336572, 5),
     (1721952772336556, 3), (1721952772336270, 3), (1721952772336154, 3),
     (1721952772336032, 5), (1721952772335858, 5), (1721952772335613, 3),
     (1721952772335521, 3), (1721952772335387, 5), (1721952772335384, 7),
     (1721952772335255, 7), (1721952772335240, 13), (1721952772335153, 7),
     (1721952772334978, 3), (1721952772334820, 11), (1721952772334652, 5),
     (1721952772334590, 3)]
    (by decide +kernel) row3_225

set_option maxRecDepth 20000 in
private theorem row3_275 :
    1485560156973861746213586376052815724752780160751752504531575593909977635359893225473 ≤ T 3 275 :=
  long_bound (j := 204)
    [(1721952772334529, 13), (1721952772334455, 3), (1721952772334450, 3),
     (1721952772334421, 5), (1721952772334346, 5), (1721952772334235, 11),
     (1721952772334144, 3), (1721952772334131, 3), (1721952772334118, 5),
     (1721952772333960, 3), (1721952772333859, 3), (1721952772333638, 7),
     (1721952772333589, 3), (1721952772333483, 3), (1721952772333337, 3),
     (1721952772333263, 7), (1721952772333209, 7), (1721952772332934, 3),
     (1721952772332662, 3), (1721952772332606, 5), (1721952772332588, 5),
     (1721952772332574, 3), (1721952772332566, 3), (1721952772332517, 3),
     (1721952772332381, 5)]
    (by decide +kernel) row3_250

set_option maxRecDepth 20000 in
private theorem row3_300 :
    49847127269030178943570959536506306726333482633519993681893630993307993149696328717763084289 ≤ T 3 300 :=
  long_bound (j := 229)
    [(1721952772332108, 5), (1721952772332045, 19), (1721952772332018, 7),
     (1721952772332008, 3), (1721952772332004, 3), (1721952772332000, 11),
     (1721952772331980, 3), (1721952772331954, 3), (1721952772331815, 3),
     (1721952772331787, 5), (1721952772331773, 3), (1721952772331723, 3),
     (1721952772331682, 19), (1721952772331492, 3), (1721952772331478, 7),
     (1721952772331439, 7), (1721952772331430, 7), (1721952772331369, 3),
     (1721952772331331, 5), (1721952772331034, 7), (1721952772330909, 3),
     (1721952772330797, 5), (1721952772330780, 3), (1721952772330583, 3),
     (1721952772330357, 3)]
    (by decide +kernel) row3_275

set_option maxRecDepth 20000 in
private theorem row3_325 :
    1672592042341992641655292163521483387851082522129999518306398090877379870854593605440359571388366849 ≤ T 3 325 :=
  long_bound (j := 254)
    [(1721952772330340, 3), (1721952772330312, 3), (1721952772330269, 7),
     (1721952772330183, 3), (1721952772330149, 5), (1721952772330116, 5),
     (1721952772330086, 5), (1721952772329810, 7), (1721952772329780, 7),
     (1721952772329771, 5), (1721952772329675, 11), (1721952772329618, 5),
     (1721952772329599, 3), (1721952772329441, 5), (1721952772329330, 11),
     (1721952772329319, 3), (1721952772329227, 3), (1721952772329117, 5),
     (1721952772329083, 3), (1721952772328944, 3), (1721952772328664, 5),
     (1721952772328647, 3), (1721952772328559, 7), (1721952772328380, 3),
     (1721952772328271, 11)]
    (by decide +kernel) row3_300

set_option maxRecDepth 20000 in
private theorem row3_350 :
    56122875948344016626719070284095132502601679114591403582794954479324429999934427671938137959633881248301057 ≤ T 3 350 :=
  long_bound (j := 279)
    [(1721952772328023, 3), (1721952772327950, 7), (1721952772327662, 19),
     (1721952772327601, 3), (1721952772327390, 3), (1721952772327215, 11),
     (1721952772327075, 3), (1721952772326879, 5), (1721952772326382, 3),
     (1721952772326129, 11), (1721952772325902, 3), (1721952772325886, 7),
     (1721952772325760, 7), (1721952772325696, 3), (1721952772325422, 3),
     (1721952772325157, 5), (1721952772325092, 3), (1721952772324800, 11),
     (1721952772324479, 5), (1721952772324325, 3), (1721952772324086, 5),
     (1721952772323869, 3), (1721952772323864, 5), (1721952772323620, 3),
     (1721952772323316, 3)]
    (by decide +kernel) row3_325

set_option maxRecDepth 20000 in
private theorem row3_375 :
    1883171224648332866913591800717271300189879097932600486555484602659450297037457861178727931342062084252742180667393 ≤ T 3 375 :=
  long_bound (j := 304)
    [(1721952772323153, 5), (1721952772322980, 3), (1721952772322739, 5),
     (1721952772322497, 3), (1721952772322340, 7), (1721952772322214, 5),
     (1721952772322000, 3), (1721952772321740, 13), (1721952772321670, 3),
     (1721952772321632, 7), (1721952772321602, 5), (1721952772321432, 3),
     (1721952772321266, 5), (1721952772321258, 3), (1721952772320981, 11),
     (1721952772320970, 3), (1721952772320585, 19), (1721952772320552, 7),
     (1721952772320140, 3), (1721952772319833, 3), (1721952772319703, 5),
     (1721952772319394, 5), (1721952772319322, 5), (1721952772318942, 3),
     (1721952772318916, 3)]
    (by decide +kernel) row3_350

set_option maxRecDepth 20000 in
private theorem row3_400 :
    63188740801675140687155133620851885742413589386527706582933327579914843768788252308402691957014164660404742659609104220161 ≤ T 3 400 :=
  long_bound (j := 329)
    [(1721952772318567, 3), (1721952772318304, 3), (1721952772318255, 3),
     (1721952772318161, 5), (1721952772318137, 7), (1721952772318121, 3),
     (1721952772317870, 13), (1721952772317843, 5), (1721952772317445, 3),
     (1721952772317165, 11), (1721952772317133, 3), (1721952772317036, 5),
     (1721952772316875, 3), (1721952772316664, 5), (1721952772316401, 3),
     (1721952772316270, 3), (1721952772316268, 5), (1721952772316039, 3),
     (1721952772315753, 3), (1721952772315661, 3), (1721952772315255, 3),
     (1721952772315104, 5), (1721952772315075, 3), (1721952772315049, 3),
     (1721952772314990, 7)]
    (by decide +kernel) row3_375

set_option maxRecDepth 20000 in
private theorem row3_425 :
    2120262306391136712976785931642699199404664388065549137588803563036754080281028585450437241356271342720930643937277361271078912001 ≤ T 3 425 :=
  long_bound (j := 354)
    [(1721952772314884, 3), (1721952772314852, 5), (1721952772314825, 11),
     (1721952772314489, 5), (1721952772314365, 3), (1721952772314328, 3),
     (1721952772314185, 3), (1721952772314120, 7), (1721952772313930, 3),
     (1721952772313832, 5), (1721952772313768, 3), (1721952772313743, 3),
     (1721952772313576, 3), (1721952772313487, 5), (1721952772313469, 11),
     (1721952772312945, 3), (1721952772312791, 7), (1721952772312546, 3),
     (1721952772312533, 5), (1721952772312417, 3), (1721952772312187, 3),
     (1721952772312026, 5), (1721952772311998, 3), (1721952772311993, 5),
     (1721952772311500, 3)]
    (by decide +kernel) row3_400

set_option maxRecDepth 20000 in
private theorem row3_450 :
    71144197381792687686397616486134100602789731221811694862311440000260469600740969054831444835442045348163836294649211768783344846178877441 ≤ T 3 450 :=
  long_bound (j := 379)
    [(1721952772311450, 13), (1721952772310561, 3), (1721952772310478, 5),
     (1721952772310397, 5), (1721952772310358, 17), (1721952772310334, 13),
     (1721952772310220, 13), (1721952772310166, 7), (1721952772309861, 3),
     (1721952772309605, 7), (1721952772309513, 3), (1721952772309392, 5),
     (1721952772309372, 3), (1721952772309278, 5), (1721952772309212, 7),
     (1721952772308800, 3), (1721952772308451, 3), (1721952772308314, 3),
     (1721952772308238, 3), (1721952772308029, 3), (1721952772307898, 11),
     (1721952772307469, 11), (1721952772307458, 3), (1721952772307439, 5),
     (1721952772307340, 11)]
    (by decide +kernel) row3_425

set_option maxRecDepth 30000 in
private theorem row3_475 : 3526559277685425919*2^418+1 ≤ T 3 475 :=
  long_bound (j := 393)
    [(3526559277685432267,3),(3526559277685432146,7),(3526559277685432096,3),(3526559277685431828,5),
     (3526559277685431385,3),(3526559277685431192,5),(3526559277685430130,11),(3526559277685430060,3),
     (3526559277685429533,5),(3526559277685429041,13),(3526559277685428793,3),(3526559277685428456,5),
     (3526559277685428427,3),(3526559277685428245,3),(3526559277685427637,5),(3526559277685426938,5),
     (3526559277685426822,3),(3526559277685426595,3),(3526559277685426527,5),(3526559277685426325,3),
     (3526559277685426260,7),(3526559277685426074,5),(3526559277685426023,11),(3526559277685425971,3),
     (3526559277685425919,3)]
    (by decide +kernel) row3_450

set_option maxRecDepth 30000 in
private theorem row3_500 : 3526559277685422582*2^443+1 ≤ T 3 500 :=
  long_bound (j := 418)
    [(3526559277685425860,3),(3526559277685425586,3),(3526559277685425413,3),(3526559277685425369,5),
     (3526559277685425111,7),(3526559277685424757,5),(3526559277685424556,5),(3526559277685424443,3),
     (3526559277685424372,3),(3526559277685424287,3),(3526559277685424103,5),(3526559277685423747,3),
     (3526559277685423686,11),(3526559277685423672,3),(3526559277685423509,11),(3526559277685423419,5),
     (3526559277685423394,3),(3526559277685423237,3),(3526559277685423179,7),(3526559277685423017,13),
     (3526559277685422951,13),(3526559277685422930,11),(3526559277685422638,3),(3526559277685422609,5),
     (3526559277685422582,5)]
    (by decide +kernel) row3_475

set_option maxRecDepth 30000 in
private theorem row3_525 : 3526559277685418502*2^468+1 ≤ T 3 525 :=
  long_bound (j := 443)
    [(3526559277685422423,7),(3526559277685422204,7),(3526559277685422157,3),(3526559277685422095,3),
     (3526559277685422027,5),(3526559277685421748,5),(3526559277685421352,7),(3526559277685421021,3),
     (3526559277685421016,5),(3526559277685420743,5),(3526559277685420663,3),(3526559277685420602,5),
     (3526559277685420567,3),(3526559277685420079,3),(3526559277685420077,7),(3526559277685420001,3),
     (3526559277685419687,5),(3526559277685419675,13),(3526559277685419594,5),(3526559277685419179,3),
     (3526559277685419111,5),(3526559277685418999,3),(3526559277685418613,5),(3526559277685418510,3),
     (3526559277685418502,5)]
    (by decide +kernel) row3_500

set_option maxRecDepth 30000 in
private theorem row3_550 : 3526559277685413818*2^493+1 ≤ T 3 550 :=
  long_bound (j := 468)
    [(3526559277685418171,3),(3526559277685418044,3),(3526559277685417650,7),(3526559277685417642,3),
     (3526559277685417518,5),(3526559277685417398,5),(3526559277685417166,3),(3526559277685417141,3),
     (3526559277685417005,7),(3526559277685416720,7),(3526559277685416587,3),(3526559277685416547,3),
     (3526559277685416495,11),(3526559277685416217,3),(3526559277685416204,5),(3526559277685416162,5),
     (3526559277685415913,5),(3526559277685415773,3),(3526559277685415444,3),(3526559277685415406,5),
     (3526559277685415000,3),(3526559277685414188,5),(3526559277685414055,3),(3526559277685414036,3),
     (3526559277685413818,3)]
    (by decide +kernel) row3_525

set_option maxRecDepth 30000 in
private theorem row3_575 : 3526559277685409370*2^518+1 ≤ T 3 575 :=
  long_bound (j := 493)
    [(3526559277685413685,3),(3526559277685413519,5),(3526559277685413367,3),(3526559277685413224,3),
     (3526559277685412964,5),(3526559277685412325,13),(3526559277685412046,5),(3526559277685411853,3),
     (3526559277685411794,5),(3526559277685411764,5),(3526559277685411542,5),(3526559277685411541,3),
     (3526559277685411527,13),(3526559277685411191,11),(3526559277685411165,3),(3526559277685410816,5),
     (3526559277685410534,5),(3526559277685410351,13),(3526559277685410031,3),(3526559277685409931,5),
     (3526559277685409635,3),(3526559277685409531,3),(3526559277685409500,3),(3526559277685409411,3),
     (3526559277685409370,11)]
    (by decide +kernel) row3_550

set_option maxRecDepth 30000 in
private theorem row3_600 : 3526559277685406664*2^543+1 ≤ T 3 600 :=
  long_bound (j := 518)
    [(3526559277685409235,7),(3526559277685409121,5),(3526559277685409066,3),(3526559277685409053,3),
     (3526559277685409004,5),(3526559277685408920,7),(3526559277685408634,3),(3526559277685408557,29),
     (3526559277685408527,5),(3526559277685408333,3),(3526559277685408320,7),(3526559277685408153,3),
     (3526559277685407885,7),(3526559277685407831,5),(3526559277685407774,11),(3526559277685407544,3),
     (3526559277685407515,3),(3526559277685407496,3),(3526559277685407464,3),(3526559277685407184,3),
     (3526559277685407161,3),(3526559277685407073,3),(3526559277685406835,13),(3526559277685406785,3),
     (3526559277685406664,5)]
    (by decide +kernel) row3_575

set_option maxRecDepth 30000 in
private theorem row3_625 : 3526559277685400356*2^568+1 ≤ T 3 625 :=
  long_bound (j := 543)
    [(3526559277685406295,23),(3526559277685406109,11),(3526559277685405788,5),(3526559277685405659,5),
     (3526559277685405476,5),(3526559277685405451,3),(3526559277685405332,13),(3526559277685405214,3),
     (3526559277685404900,7),(3526559277685404854,3),(3526559277685404750,11),(3526559277685404635,3),
     (3526559277685404391,3),(3526559277685404153,5),(3526559277685403953,3),(3526559277685403885,3),
     (3526559277685403635,3),(3526559277685403205,17),(3526559277685402917,37),(3526559277685402167,5),
     (3526559277685401700,3),(3526559277685400873,3),(3526559277685400709,5),(3526559277685400412,5),
     (3526559277685400356,3)]
    (by decide +kernel) row3_600

set_option maxRecDepth 30000 in
private theorem row3_650 : 3526559277685393611*2^593+1 ≤ T 3 650 :=
  long_bound (j := 568)
    [(3526559277685400253,5),(3526559277685400007,7),(3526559277685399682,3),(3526559277685399627,3),
     (3526559277685399403,3),(3526559277685399398,5),(3526559277685398359,3),(3526559277685397983,3),
     (3526559277685397496,5),(3526559277685397212,3),(3526559277685396965,7),(3526559277685396882,3),
     (3526559277685396728,5),(3526559277685396099,3),(3526559277685395831,17),(3526559277685395046,3),
     (3526559277685395033,5),(3526559277685394815,3),(3526559277685394511,7),(3526559277685394230,3),
     (3526559277685394120,3),(3526559277685394089,3),(3526559277685393839,5),(3526559277685393618,3),
     (3526559277685393611,5)]
    (by decide +kernel) row3_625

set_option maxRecDepth 30000 in
private theorem row3_675 : 3526559277685388052*2^618+1 ≤ T 3 675 :=
  long_bound (j := 593)
    [(3526559277685393500,7),(3526559277685393451,3),(3526559277685393072,3),(3526559277685392848,3),
     (3526559277685392712,3),(3526559277685392290,3),(3526559277685391770,3),(3526559277685391630,3),
     (3526559277685391514,5),(3526559277685391211,7),(3526559277685391073,13),(3526559277685390911,5),
     (3526559277685390873,3),(3526559277685390347,5),(3526559277685390345,3),(3526559277685390338,5),
     (3526559277685389685,3),(3526559277685389527,3),(3526559277685389292,3),(3526559277685389110,3),
     (3526559277685388752,3),(3526559277685388525,3),(3526559277685388380,3),(3526559277685388274,7),
     (3526559277685388052,11)]
    (by decide +kernel) row3_650

set_option maxRecDepth 30000 in
private theorem row3_700 : 3526559277685382391*2^643+1 ≤ T 3 700 :=
  long_bound (j := 618)
    [(3526559277685387797,5),(3526559277685387638,17),(3526559277685387496,3),(3526559277685387392,7),
     (3526559277685387040,3),(3526559277685386853,3),(3526559277685386261,5),(3526559277685386054,5),
     (3526559277685385564,3),(3526559277685385298,13),(3526559277685385103,5),(3526559277685384872,13),
     (3526559277685384481,3),(3526559277685384473,7),(3526559277685384383,5),(3526559277685384344,5),
     (3526559277685383975,11),(3526559277685383868,3),(3526559277685383695,3),(3526559277685383250,3),
     (3526559277685383216,7),(3526559277685383030,17),(3526559277685382690,3),(3526559277685382422,3),
     (3526559277685382391,11)]
    (by decide +kernel) row3_675

set_option maxRecDepth 30000 in
private theorem row3_725 : 3526559277685375723*2^668+1 ≤ T 3 725 :=
  long_bound (j := 643)
    [(3526559277685382148,11),(3526559277685381569,7),(3526559277685381564,3),(3526559277685381256,3),
     (3526559277685380937,3),(3526559277685380633,5),(3526559277685380493,3),(3526559277685379570,3),
     (3526559277685379217,5),(3526559277685378668,5),(3526559277685378440,7),(3526559277685377945,13),
     (3526559277685377868,3),(3526559277685377798,5),(3526559277685377667,3),(3526559277685377552,5),
     (3526559277685377481,3),(3526559277685377353,3),(3526559277685377312,7),(3526559277685376795,3),
     (3526559277685376305,3),(3526559277685376303,3),(3526559277685376163,5),(3526559277685375871,3),
     (3526559277685375723,3)]
    (by decide +kernel) row3_700

set_option maxRecDepth 30000 in
private theorem row3_750 : 3526559277685369773*2^693+1 ≤ T 3 750 :=
  long_bound (j := 668)
    [(3526559277685375635,7),(3526559277685375549,3),(3526559277685375091,3),(3526559277685374922,3),
     (3526559277685374888,5),(3526559277685374820,3),(3526559277685374669,5),(3526559277685374568,3),
     (3526559277685374416,3),(3526559277685374144,5),(3526559277685374036,7),(3526559277685373275,3),
     (3526559277685373213,3),(3526559277685372935,7),(3526559277685372337,3),(3526559277685372101,5),
     (3526559277685371660,13),(3526559277685371148,3),(3526559277685370697,5),(3526559277685370652,5),
     (3526559277685370525,3),(3526559277685370272,3),(3526559277685370187,5),(3526559277685369995,11),
     (3526559277685369773,5)]
    (by decide +kernel) row3_725

set_option maxRecDepth 30000 in
private theorem row3_775 : 3526559277685363609*2^718+1 ≤ T 3 775 :=
  long_bound (j := 693)
    [(3526559277685369728,5),(3526559277685369499,3),(3526559277685368913,3),(3526559277685368824,3),
     (3526559277685368210,17),(3526559277685367927,3),(3526559277685367701,3),(3526559277685367501,3),
     (3526559277685367490,13),(3526559277685367069,3),(3526559277685367062,3),(3526559277685367025,7),
     (3526559277685366647,17),(3526559277685366055,3),(3526559277685366036,3),(3526559277685365636,5),
     (3526559277685365343,3),(3526559277685365044,3),(3526559277685364961,5),(3526559277685364516,3),
     (3526559277685363858,3),(3526559277685363781,3),(3526559277685363756,3),(3526559277685363668,5),
     (3526559277685363609,3)]
    (by decide +kernel) row3_750

set_option maxRecDepth 30000 in
private theorem row3_800 : 3526559277685354586*2^743+1 ≤ T 3 800 :=
  long_bound (j := 718)
    [(3526559277685363350,7),(3526559277685362447,5),(3526559277685362375,7),(3526559277685361737,3),
     (3526559277685361657,3),(3526559277685361281,3),(3526559277685360718,3),(3526559277685360537,3),
     (3526559277685360289,3),(3526559277685359631,3),(3526559277685359314,3),(3526559277685358803,3),
     (3526559277685358397,5),(3526559277685356648,11),(3526559277685356320,3),(3526559277685356177,11),
     (3526559277685356077,3),(3526559277685355881,3),(3526559277685355793,5),(3526559277685355605,3),
     (3526559277685355519,3),(3526559277685355395,3),(3526559277685355249,3),(3526559277685354833,5),
     (3526559277685354586,3)]
    (by decide +kernel) row3_775

set_option maxRecDepth 30000 in
private theorem row3_825 : 3526559277685346256*2^768+1 ≤ T 3 825 :=
  long_bound (j := 743)
    [(3526559277685354576,3),(3526559277685353954,7),(3526559277685353624,5),(3526559277685353537,5),
     (3526559277685353387,5),(3526559277685352883,5),(3526559277685352497,3),(3526559277685351962,5),
     (3526559277685351471,3),(3526559277685351244,3),(3526559277685350927,7),(3526559277685350362,3),
     (3526559277685350018,11),(3526559277685349781,5),(3526559277685349353,3),(3526559277685349334,5),
     (3526559277685349016,5),(3526559277685348961,3),(3526559277685348219,3),(3526559277685348175,3),
     (3526559277685348008,19),(3526559277685347834,13),(3526559277685347265,3),(3526559277685346861,3),
     (3526559277685346256,5)]
    (by decide +kernel) row3_800

set_option maxRecDepth 30000 in
private theorem row3_850 : 3526559277685339425*2^793+1 ≤ T 3 850 :=
  long_bound (j := 768)
    [(3526559277685345896,5),(3526559277685345878,5),(3526559277685345722,5),(3526559277685345003,3),
     (3526559277685344764,3),(3526559277685344010,3),(3526559277685343766,7),(3526559277685343050,3),
     (3526559277685343000,3),(3526559277685342822,3),(3526559277685342791,7),(3526559277685342731,5),
     (3526559277685342401,5),(3526559277685342384,3),(3526559277685341969,5),(3526559277685341883,3),
     (3526559277685341660,11),(3526559277685341567,7),(3526559277685341542,3),(3526559277685341507,5),
     (3526559277685340498,3),(3526559277685340443,3),(3526559277685340376,7),(3526559277685340151,5),
     (3526559277685339425,11)]
    (by decide +kernel) row3_825

set_option maxRecDepth 30000 in
private theorem row3_875 : 3526559277685333924*2^818+1 ≤ T 3 875 :=
  long_bound (j := 793)
    [(3526559277685339290,7),(3526559277685339205,3),(3526559277685339131,5),(3526559277685338776,3),
     (3526559277685338717,7),(3526559277685338705,7),(3526559277685338405,11),(3526559277685338389,3),
     (3526559277685338333,5),(3526559277685338057,5),(3526559277685337590,3),(3526559277685337285,3),
     (3526559277685337008,3),(3526559277685336949,3),(3526559277685336918,3),(3526559277685336614,7),
     (3526559277685336300,3),(3526559277685336221,11),(3526559277685336035,7),(3526559277685335810,7),
     (3526559277685335802,3),(3526559277685335405,7),(3526559277685334616,5),(3526559277685334504,3),
     (3526559277685333924,3)]
    (by decide +kernel) row3_850

set_option maxRecDepth 30000 in
private theorem row3_900 : 3526559277685329089*2^843+1 ≤ T 3 900 :=
  long_bound (j := 818)
    [(3526559277685333680,11),(3526559277685333206,5),(3526559277685333098,5),(3526559277685332730,3),
     (3526559277685332665,3),(3526559277685332592,3),(3526559277685332429,7),(3526559277685332418,3),
     (3526559277685331892,5),(3526559277685331821,3),(3526559277685331756,3),(3526559277685331745,7),
     (3526559277685331580,13),(3526559277685331490,7),(3526559277685330788,5),(3526559277685330573,3),
     (3526559277685330500,13),(3526559277685330177,3),(3526559277685330091,3),(3526559277685330053,5),
     (3526559277685329984,5),(3526559277685329543,11),(3526559277685329353,3),(3526559277685329183,5),
     (3526559277685329089,3)]
    (by decide +kernel) row3_875

set_option maxRecDepth 30000 in
private theorem row3_925 : 3526559277685322548*2^868+1 ≤ T 3 925 :=
  long_bound (j := 843)
    [(3526559277685329043,3),(3526559277685328999,3),(3526559277685328809,3),(3526559277685328366,3),
     (3526559277685328283,11),(3526559277685328151,5),(3526559277685327398,5),(3526559277685327395,7),
     (3526559277685327392,5),(3526559277685327193,3),(3526559277685327192,3),(3526559277685326935,3),
     (3526559277685326882,5),(3526559277685326806,3),(3526559277685326264,5),(3526559277685326204,5),
     (3526559277685325676,5),(3526559277685325219,3),(3526559277685325104,3),(3526559277685324310,3),
     (3526559277685324305,7),(3526559277685323423,5),(3526559277685323357,11),(3526559277685322636,3),
     (3526559277685322548,3)]
    (by decide +kernel) row3_900

set_option maxRecDepth 30000 in
private theorem row3_950 : 3526559277685315169*2^893+1 ≤ T 3 950 :=
  long_bound (j := 868)
    [(3526559277685322486,3),(3526559277685322452,3),(3526559277685321956,7),(3526559277685321627,3),
     (3526559277685321521,5),(3526559277685321420,3),(3526559277685321275,11),(3526559277685321260,7),
     (3526559277685320953,3),(3526559277685320747,7),(3526559277685319901,7),(3526559277685319212,3),
     (3526559277685319196,5),(3526559277685318710,37),(3526559277685318586,3),(3526559277685318071,5),
     (3526559277685316549,3),(3526559277685316437,3),(3526559277685316361,13),(3526559277685315921,3),
     (3526559277685315829,3),(3526559277685315677,7),(3526559277685315566,7),(3526559277685315326,5),
     (3526559277685315169,3)]
    (by decide +kernel) row3_925

set_option maxRecDepth 30000 in
private theorem row3_975 : 3526559277685306632*2^918+1 ≤ T 3 975 :=
  long_bound (j := 893)
    [(3526559277685315167,7),(3526559277685314957,5),(3526559277685314301,3),(3526559277685313648,3),
     (3526559277685313389,3),(3526559277685312842,5),(3526559277685312641,5),(3526559277685312625,3),
     (3526559277685312093,3),(3526559277685311654,5),(3526559277685311652,3),(3526559277685311323,3),
     (3526559277685310973,5),(3526559277685310942,3),(3526559277685310493,7),(3526559277685309554,11),
     (3526559277685309444,3),(3526559277685309077,5),(3526559277685308946,3),(3526559277685308944,3),
     (3526559277685308937,3),(3526559277685308287,3),(3526559277685308235,3),(3526559277685307459,3),
     (3526559277685306632,13)]
    (by decide +kernel) row3_950

set_option maxRecDepth 30000 in
private theorem row3_1000 : 3526559277685295744*2^943+1 ≤ T 3 1000 :=
  long_bound (j := 918)
    [(3526559277685306445,3),(3526559277685306243,3),(3526559277685306173,5),(3526559277685306062,19),
     (3526559277685305857,3),(3526559277685305180,7),(3526559277685304669,3),(3526559277685303218,5),
     (3526559277685302890,3),(3526559277685302748,3),(3526559277685302251,3),(3526559277685301749,3),
     (3526559277685301480,3),(3526559277685300651,3),(3526559277685298781,5),(3526559277685298748,5),
     (3526559277685298444,3),(3526559277685298335,3),(3526559277685298310,7),(3526559277685298229,5),
     (3526559277685297961,3),(3526559277685297956,5),(3526559277685297275,13),(3526559277685296088,3),
     (3526559277685295744,3)]
    (by decide +kernel) row3_975

set_option maxRecDepth 30000 in
private theorem row3_1025 : 3526559277685288000*2^968+1 ≤ T 3 1025 :=
  long_bound (j := 943)
    [(3526559277685295503,3),(3526559277685295373,5),(3526559277685295283,5),(3526559277685294011,11),
     (3526559277685293676,3),(3526559277685293605,3),(3526559277685293019,3),(3526559277685292930,3),
     (3526559277685292772,5),(3526559277685292544,7),(3526559277685292418,5),(3526559277685291185,7),
     (3526559277685290711,5),(3526559277685289963,3),(3526559277685289958,5),(3526559277685289937,5),
     (3526559277685289926,3),(3526559277685289850,17),(3526559277685289742,7),(3526559277685289681,3),
     (3526559277685289248,3),(3526559277685288863,5),(3526559277685288308,5),(3526559277685288175,3),
     (3526559277685288000,3)]
    (by decide +kernel) row3_1000

set_option maxRecDepth 30000 in
private theorem row3_1050 : 3526559277685277418*2^993+1 ≤ T 3 1050 :=
  long_bound (j := 968)
    [(3526559277685287804,7),(3526559277685287793,3),(3526559277685287665,3),(3526559277685287576,5),
     (3526559277685287258,5),(3526559277685286850,37),(3526559277685286511,7),(3526559277685285863,17),
     (3526559277685285421,3),(3526559277685285152,11),(3526559277685284885,7),(3526559277685284495,7),
     (3526559277685282829,3),(3526559277685282600,3),(3526559277685282401,7),(3526559277685281247,3),
     (3526559277685280664,7),(3526559277685280484,5),(3526559277685279745,3),(3526559277685279681,3),
     (3526559277685279464,11),(3526559277685278508,3),(3526559277685277825,3),(3526559277685277602,3),
     (3526559277685277418,5)]
    (by decide +kernel) row3_1025

set_option maxRecDepth 30000 in
private theorem row3_1075 : 3526559277685270117*2^1018+1 ≤ T 3 1075 :=
  long_bound (j := 993)
    [(3526559277685277290,3),(3526559277685276800,17),(3526559277685276738,3),(3526559277685276700,3),
     (3526559277685276603,3),(3526559277685276089,5),(3526559277685275865,3),(3526559277685275734,3),
     (3526559277685275618,5),(3526559277685274646,11),(3526559277685274572,3),(3526559277685274373,5),
     (3526559277685274370,7),(3526559277685273941,11),(3526559277685273623,11),(3526559277685273556,3),
     (3526559277685273374,5),(3526559277685273181,3),(3526559277685272787,3),(3526559277685272719,3),
     (3526559277685272082,3),(3526559277685271771,3),(3526559277685271187,5),(3526559277685270695,29),
     (3526559277685270117,3)]
    (by decide +kernel) row3_1050

set_option maxRecDepth 30000 in
private theorem row3_1100 : 3526559277685259175*2^1043+1 ≤ T 3 1100 :=
  long_bound (j := 1018)
    [(3526559277685269371,3),(3526559277685269108,13),(3526559277685268523,5),(3526559277685268478,5),
     (3526559277685268349,5),(3526559277685267411,3),(3526559277685267068,5),(3526559277685265307,11),
     (3526559277685265169,5),(3526559277685264167,5),(3526559277685263704,3),(3526559277685263163,3),
     (3526559277685262487,5),(3526559277685261723,3),(3526559277685261703,3),(3526559277685260883,3),
     (3526559277685260867,5),(3526559277685260840,7),(3526559277685260734,3),(3526559277685260262,3),
     (3526559277685260207,5),(3526559277685259578,3),(3526559277685259534,3),(3526559277685259272,3),
     (3526559277685259175,7)]
    (by decide +kernel) row3_1075

set_option maxRecDepth 30000 in
private theorem row3_1125 : 3526559277685247667*2^1068+1 ≤ T 3 1125 :=
  long_bound (j := 1043)
    [(3526559277685259145,13),(3526559277685258701,5),(3526559277685258500,13),(3526559277685258395,13),
     (3526559277685258042,3),(3526559277685257489,7),(3526559277685257138,5),(3526559277685256135,3),
     (3526559277685255735,3),(3526559277685255173,5),(3526559277685254474,5),(3526559277685253357,3),
     (3526559277685251955,3),(3526559277685251233,3),(3526559277685251202,3),(3526559277685251132,5),
     (3526559277685250493,7),(3526559277685250030,3),(3526559277685249480,3),(3526559277685249167,5),
     (3526559277685248787,3),(3526559277685248551,3),(3526559277685248435,7),(3526559277685248255,7),
     (3526559277685247667,5)]
    (by decide +kernel) row3_1100

set_option maxRecDepth 30000 in
private theorem row3_1150 : 3526559277685238085*2^1093+1 ≤ T 3 1150 :=
  long_bound (j := 1068)
    [(3526559277685247144,3),(3526559277685246909,3),(3526559277685246587,5),(3526559277685245957,5),
     (3526559277685244856,5),(3526559277685244332,3),(3526559277685244105,3),(3526559277685243821,5),
     (3526559277685243773,5),(3526559277685243668,5),(3526559277685242906,17),(3526559277685242430,3),
     (3526559277685242101,3),(3526559277685241860,3),(3526559277685241775,7),(3526559277685241721,5),
     (3526559277685241660,3),(3526559277685241242,3),(3526559277685241205,7),(3526559277685240146,5),
     (3526559277685238940,7),(3526559277685238880,7),(3526559277685238879,3),(3526559277685238685,7),
     (3526559277685238085,11)]
    (by decide +kernel) row3_1125

set_option maxRecDepth 30000 in
private theorem row3_1175 : 3526559277685228162*2^1118+1 ≤ T 3 1175 :=
  long_bound (j := 1093)
    [(3526559277685237219,3),(3526559277685236326,3),(3526559277685236322,3),(3526559277685236264,7),
     (3526559277685235977,3),(3526559277685235094,5),(3526559277685234246,3),(3526559277685234040,3),
     (3526559277685232989,3),(3526559277685232834,3),(3526559277685232685,19),(3526559277685232619,11),
     (3526559277685232109,5),(3526559277685231376,3),(3526559277685231282,3),(3526559277685231245,7),
     (3526559277685231014,5),(3526559277685230786,7),(3526559277685230523,3),(3526559277685230141,5),
     (3526559277685229577,7),(3526559277685229465,3),(3526559277685229115,13),(3526559277685228376,3),
     (3526559277685228162,3)]
    (by decide +kernel) row3_1150

set_option maxRecDepth 30000 in
private theorem row3_1200 : 3526559277685218936*2^1143+1 ≤ T 3 1200 :=
  long_bound (j := 1118)
    [(3526559277685228160,3),(3526559277685228038,7),(3526559277685227728,3),(3526559277685226190,7),
     (3526559277685226189,3),(3526559277685225921,3),(3526559277685225694,3),(3526559277685225668,5),
     (3526559277685223945,3),(3526559277685223790,13),(3526559277685223603,3),(3526559277685223200,3),
     (3526559277685222725,7),(3526559277685222371,5),(3526559277685222341,5),(3526559277685222045,3),
     (3526559277685221432,5),(3526559277685220938,3),(3526559277685220628,5),(3526559277685220259,5),
     (3526559277685220042,3),(3526559277685219891,3),(3526559277685219676,3),(3526559277685219398,5),
     (3526559277685218936,11)]
    (by decide +kernel) row3_1175

set_option maxRecDepth 30000 in
private theorem row3_1225 : 3526559277685208371*2^1168+1 ≤ T 3 1225 :=
  long_bound (j := 1143)
    [(3526559277685218693,7),(3526559277685218678,5),(3526559277685218553,3),(3526559277685218471,11),
     (3526559277685218372,5),(3526559277685218243,5),(3526559277685217677,3),(3526559277685216941,11),
     (3526559277685216665,7),(3526559277685216500,11),(3526559277685216384,3),(3526559277685215809,3),
     (3526559277685215541,3),(3526559277685214778,5),(3526559277685214544,5),(3526559277685214525,3),
     (3526559277685214497,3),(3526559277685214409,7),(3526559277685212538,3),(3526559277685212485,3),
     (3526559277685212283,3),(3526559277685211226,5),(3526559277685210878,5),(3526559277685209161,3),
     (3526559277685208371,3)]
    (by decide +kernel) row3_1200

set_option maxRecDepth 30000 in
private theorem row3_1250 : 3526559277685198344*2^1193+1 ≤ T 3 1250 :=
  long_bound (j := 1168)
    [(3526559277685207274,3),(3526559277685207267,3),(3526559277685206725,3),(3526559277685206646,3),
     (3526559277685205636,3),(3526559277685205623,3),(3526559277685205541,7),(3526559277685203697,3),
     (3526559277685203171,5),(3526559277685202770,3),(3526559277685202406,7),(3526559277685202355,7),
     (3526559277685202261,3),(3526559277685202194,3),(3526559277685201139,3),(3526559277685200868,3),
     (3526559277685200704,3),(3526559277685200265,3),(3526559277685199862,5),(3526559277685199331,5),
     (3526559277685199091,5),(3526559277685198650,11),(3526559277685198491,7),(3526559277685198417,3),
     (3526559277685198344,11)]
    (by decide +kernel) row3_1225

set_option maxRecDepth 30000 in
private theorem row3_1275 : 3526559277685187350*2^1218+1 ≤ T 3 1275 :=
  long_bound (j := 1193)
    [(3526559277685197297,7),(3526559277685196597,3),(3526559277685196448,7),(3526559277685196090,3),
     (3526559277685196043,5),(3526559277685195791,7),(3526559277685195581,5),(3526559277685195409,3),
     (3526559277685194580,3),(3526559277685193760,17),(3526559277685193511,5),(3526559277685193448,5),
     (3526559277685192644,5),(3526559277685191710,3),(3526559277685191577,3),(3526559277685191408,5),
     (3526559277685191204,5),(3526559277685190960,3),(3526559277685190082,5),(3526559277685189733,3),
     (3526559277685189609,3),(3526559277685188927,5),(3526559277685188082,3),(3526559277685187435,3),
     (3526559277685187350,3)]
    (by decide +kernel) row3_1250

set_option maxRecDepth 30000 in
private theorem row3_1300 : 3526559277685174917*2^1243+1 ≤ T 3 1300 :=
  long_bound (j := 1218)
    [(3526559277685186721,3),(3526559277685186257,5),(3526559277685186064,3),(3526559277685185949,3),
     (3526559277685185770,3),(3526559277685185441,5),(3526559277685183868,3),(3526559277685183854,5),
     (3526559277685183419,5),(3526559277685183335,7),(3526559277685183268,3),(3526559277685182784,3),
     (3526559277685182677,3),(3526559277685182232,3),(3526559277685181943,5),(3526559277685181709,5),
     (3526559277685181591,3),(3526559277685181158,3),(3526559277685180695,13),(3526559277685179250,3),
     (3526559277685178550,7),(3526559277685176795,7),(3526559277685175588,3),(3526559277685175532,13),
     (3526559277685174917,5)]
    (by decide +kernel) row3_1275

set_option maxRecDepth 30000 in
private theorem row3_1325 : 3526559277685158352*2^1268+1 ≤ T 3 1325 :=
  long_bound (j := 1243)
    [(3526559277685174815,17),(3526559277685173230,3),(3526559277685172497,3),(3526559277685172484,5),
     (3526559277685172211,5),(3526559277685171488,5),(3526559277685171423,3),(3526559277685170795,7),
     (3526559277685170421,3),(3526559277685169846,3),(3526559277685168354,3),(3526559277685167782,3),
     (3526559277685166415,13),(3526559277685165418,3),(3526559277685165210,3),(3526559277685164750,7),
     (3526559277685164600,7),(3526559277685163579,3),(3526559277685162180,3),(3526559277685162136,3),
     (3526559277685160857,3),(3526559277685160220,17),(3526559277685159437,13),(3526559277685159254,5),
     (3526559277685158352,3)]
    (by decide +kernel) row3_1300

set_option maxRecDepth 30000 in
private theorem row3_1350 : 3526559277685145151*2^1293+1 ≤ T 3 1350 :=
  long_bound (j := 1268)
    [(3526559277685158281,3),(3526559277685157884,3),(3526559277685157555,3),(3526559277685156965,11),
     (3526559277685156949,3),(3526559277685156698,5),(3526559277685156251,23),(3526559277685155555,11),
     (3526559277685154825,3),(3526559277685153593,5),(3526559277685152680,3),(3526559277685152528,7),
     (3526559277685151771,3),(3526559277685150023,5),(3526559277685148741,3),(3526559277685148056,3),
     (3526559277685147821,5),(3526559277685147612,3),(3526559277685147412,3),(3526559277685146823,3),
     (3526559277685146311,3),(3526559277685145584,3),(3526559277685145471,3),(3526559277685145235,17),
     (3526559277685145151,5)]
    (by decide +kernel) row3_1325

set_option maxRecDepth 30000 in
private theorem row3_1375 : 3526559277685134342*2^1318+1 ≤ T 3 1375 :=
  long_bound (j := 1293)
    [(3526559277685145053,3),(3526559277685144980,11),(3526559277685144501,3),(3526559277685144100,3),
     (3526559277685143205,3),(3526559277685142787,5),(3526559277685142565,7),(3526559277685142070,7),
     (3526559277685141534,3),(3526559277685141061,3),(3526559277685140988,3),(3526559277685140719,3),
     (3526559277685140312,23),(3526559277685139846,3),(3526559277685139521,3),(3526559277685139469,13),
     (3526559277685139272,3),(3526559277685137576,11),(3526559277685136355,11),(3526559277685136018,3),
     (3526559277685135678,3),(3526559277685134944,3),(3526559277685134856,3),(3526559277685134689,3),
     (3526559277685134342,7)]
    (by decide +kernel) row3_1350

set_option maxRecDepth 30000 in
private theorem row3_1400 : 3526559277685119057*2^1343+1 ≤ T 3 1400 :=
  long_bound (j := 1318)
    [(3526559277685134152,3),(3526559277685133496,5),(3526559277685132098,5),(3526559277685131727,3),
     (3526559277685131272,3),(3526559277685131193,3),(3526559277685130823,5),(3526559277685129984,3),
     (3526559277685129982,3),(3526559277685129633,3),(3526559277685128948,5),(3526559277685126642,3),
     (3526559277685126515,11),(3526559277685126138,3),(3526559277685124918,3),(3526559277685124688,5),
     (3526559277685124444,3),(3526559277685124202,5),(3526559277685123536,5),(3526559277685123465,3),
     (3526559277685122035,3),(3526559277685120978,3),(3526559277685120580,3),(3526559277685119978,5),
     (3526559277685119057,5)]
    (by decide +kernel) row3_1375

set_option maxRecDepth 30000 in
private theorem row3_1425 : 3526559277685108767*2^1368+1 ≤ T 3 1425 :=
  long_bound (j := 1343)
    [(3526559277685118773,3),(3526559277685118436,5),(3526559277685118355,13),(3526559277685117731,13),
     (3526559277685117555,3),(3526559277685117359,19),(3526559277685117215,13),(3526559277685115747,3),
     (3526559277685115392,3),(3526559277685115369,3),(3526559277685115098,3),(3526559277685114875,7),
     (3526559277685114821,5),(3526559277685114479,11),(3526559277685113628,3),(3526559277685113576,7),
     (3526559277685113390,11),(3526559277685112655,11),(3526559277685112434,3),(3526559277685112261,3),
     (3526559277685111261,3),(3526559277685110636,5),(3526559277685109985,13),(3526559277685109862,5),
     (3526559277685108767,5)]
    (by decide +kernel) row3_1400

set_option maxRecDepth 30000 in
private theorem row3_1450 : 3526559277685096389*2^1393+1 ≤ T 3 1450 :=
  long_bound (j := 1368)
    [(3526559277685108266,5),(3526559277685107387,7),(3526559277685107149,3),(3526559277685106268,19),
     (3526559277685106058,5),(3526559277685106047,3),(3526559277685105640,3),(3526559277685104651,5),
     (3526559277685104603,5),(3526559277685104493,3),(3526559277685103891,3),(3526559277685103697,5),
     (3526559277685102575,13),(3526559277685102512,11),(3526559277685102395,7),(3526559277685101736,3),
     (3526559277685101053,3),(3526559277685100107,3),(3526559277685099920,13),(3526559277685099438,3),
     (3526559277685099086,5),(3526559277685098250,3),(3526559277685097807,3),(3526559277685096867,3),
     (3526559277685096389,7)]
    (by decide +kernel) row3_1425

set_option maxRecDepth 30000 in
private theorem row3_1475 : 3526559277685087162*2^1418+1 ≤ T 3 1475 :=
  long_bound (j := 1393)
    [(3526559277685096225,3),(3526559277685096221,7),(3526559277685096216,3),(3526559277685096089,7),
     (3526559277685096020,7),(3526559277685095759,5),(3526559277685095267,5),(3526559277685095230,3),
     (3526559277685095190,3),(3526559277685094109,5),(3526559277685094085,13),(3526559277685093998,5),
     (3526559277685093299,5),(3526559277685092974,3),(3526559277685092303,11),(3526559277685091766,5),
     (3526559277685090563,5),(3526559277685090359,5),(3526559277685090255,3),(3526559277685089791,3),
     (3526559277685089220,3),(3526559277685088666,3),(3526559277685088632,3),(3526559277685087190,3),
     (3526559277685087162,3)]
    (by decide +kernel) row3_1450

set_option maxRecDepth 30000 in
private theorem row3_1500 : 3526559277685076496*2^1443+1 ≤ T 3 1500 :=
  long_bound (j := 1418)
    [(3526559277685087046,3),(3526559277685086601,3),(3526559277685086548,3),(3526559277685086375,7),
     (3526559277685085565,23),(3526559277685085536,3),(3526559277685084383,5),(3526559277685084068,5),
     (3526559277685084020,11),(3526559277685083111,5),(3526559277685082825,3),(3526559277685080534,5),
     (3526559277685080471,7),(3526559277685079430,11),(3526559277685079295,37),(3526559277685079163,5),
     (3526559277685078821,11),(3526559277685078237,3),(3526559277685078059,7),(3526559277685077534,5),
     (3526559277685076699,3),(3526559277685076680,3),(3526559277685076586,5),(3526559277685076550,7),
     (3526559277685076496,19)]
    (by decide +kernel) row3_1475

set_option maxRecDepth 30000 in
private theorem row3_1525 : 3526559277685058913*2^1468+1 ≤ T 3 1525 :=
  long_bound (j := 1443)
    [(3526559277685075333,3),(3526559277685071548,3),(3526559277685071288,5),(3526559277685070346,7),
     (3526559277685069560,7),(3526559277685069455,7),(3526559277685068490,3),(3526559277685067127,5),
     (3526559277685066582,3),(3526559277685066028,3),(3526559277685065730,3),(3526559277685065522,5),
     (3526559277685065477,5),(3526559277685065399,7),(3526559277685064638,3),(3526559277685064436,11),
     (3526559277685064343,13),(3526559277685063470,7),(3526559277685063372,3),(3526559277685062815,3),
     (3526559277685061776,3),(3526559277685061606,3),(3526559277685061164,3),(3526559277685059617,3),
     (3526559277685058913,13)]
    (by decide +kernel) row3_1500

set_option maxRecDepth 30000 in
private theorem row3_1550 : 3526559277685040418*2^1493+1 ≤ T 3 1550 :=
  long_bound (j := 1468)
    [(3526559277685058705,3),(3526559277685058419,3),(3526559277685056887,3),(3526559277685056637,3),
     (3526559277685055840,3),(3526559277685053675,7),(3526559277685053294,5),(3526559277685052262,5),
     (3526559277685051425,7),(3526559277685050729,5),(3526559277685049817,5),(3526559277685049125,3),
     (3526559277685048443,5),(3526559277685047213,5),(3526559277685045425,23),(3526559277685045342,3),
     (3526559277685045316,3),(3526559277685045173,5),(3526559277685044939,5),(3526559277685042555,3),
     (3526559277685041866,3),(3526559277685041265,3),(3526559277685041195,31),(3526559277685040853,11),
     (3526559277685040418,5)]
    (by decide +kernel) row3_1525

set_option maxRecDepth 30000 in
private theorem row3_1575 : 3526559277685023888*2^1518+1 ≤ T 3 1575 :=
  long_bound (j := 1493)
    [(3526559277685040310,11),(3526559277685039979,3),(3526559277685039707,5),(3526559277685039278,5),
     (3526559277685038427,3),(3526559277685037862,5),(3526559277685037196,5),(3526559277685036733,3),
     (3526559277685036470,7),(3526559277685036149,5),(3526559277685035892,3),(3526559277685032963,5),
     (3526559277685032822,7),(3526559277685032722,3),(3526559277685030651,3),(3526559277685030205,3),
     (3526559277685030045,3),(3526559277685029944,3),(3526559277685029903,7),(3526559277685028943,5),
     (3526559277685028134,3),(3526559277685027962,5),(3526559277685026696,5),(3526559277685025196,5),
     (3526559277685023888,5)]
    (by decide +kernel) row3_1550

set_option maxRecDepth 30000 in
private theorem row3_1600 : 3526559277685007550*2^1543+1 ≤ T 3 1600 :=
  long_bound (j := 1518)
    [(3526559277685022084,3),(3526559277685021882,3),(3526559277685021541,3),(3526559277685020897,29),
     (3526559277685019984,3),(3526559277685018957,3),(3526559277685018233,5),(3526559277685017952,3),
     (3526559277685016636,3),(3526559277685016628,7),(3526559277685016610,13),(3526559277685015750,3),
     (3526559277685014830,3),(3526559277685014775,3),(3526559277685014413,3),(3526559277685014132,7),
     (3526559277685013784,5),(3526559277685013458,3),(3526559277685010604,7),(3526559277685010478,5),
     (3526559277685010316,11),(3526559277685009540,3),(3526559277685009143,5),(3526559277685007860,3),
     (3526559277685007550,11)]
    (by decide +kernel) row3_1575

set_option maxRecDepth 30000 in
private theorem row3_1625 : 3526559277684991003*2^1568+1 ≤ T 3 1625 :=
  long_bound (j := 1543)
    [(3526559277685007410,3),(3526559277685007079,7),(3526559277685006089,5),(3526559277685005585,11),
     (3526559277685004746,3),(3526559277685003298,3),(3526559277685003165,3),(3526559277685003007,3),
     (3526559277685002255,11),(3526559277685002194,3),(3526559277685001722,3),(3526559277685001544,5),
     (3526559277685000677,5),(3526559277684998361,5),(3526559277684997813,3),(3526559277684997506,7),
     (3526559277684997162,3),(3526559277684996114,7),(3526559277684995332,3),(3526559277684993462,5),
     (3526559277684993132,5),(3526559277684992336,3),(3526559277684992230,3),(3526559277684992051,3),
     (3526559277684991003,3)]
    (by decide +kernel) row3_1600

set_option maxRecDepth 30000 in
private theorem row3_1650 : 3526559277684974384*2^1593+1 ≤ T 3 1650 :=
  long_bound (j := 1568)
    [(3526559277684990470,3),(3526559277684987175,3),(3526559277684987084,5),(3526559277684987007,3),
     (3526559277684986618,3),(3526559277684984178,3),(3526559277684984165,7),(3526559277684984091,3),
     (3526559277684984045,7),(3526559277684984033,5),(3526559277684983754,5),(3526559277684982242,5),
     (3526559277684981704,3),(3526559277684981619,3),(3526559277684978590,3),(3526559277684978330,7),
     (3526559277684977694,7),(3526559277684977299,3),(3526559277684977280,7),(3526559277684976428,13),
     (3526559277684975540,7),(3526559277684975339,5),(3526559277684975291,13),(3526559277684974422,3),
     (3526559277684974384,3)]
    (by decide +kernel) row3_1625

set_option maxRecDepth 30000 in
private theorem row3_1675 : 3526559277684954288*2^1618+1 ≤ T 3 1675 :=
  long_bound (j := 1593)
    [(3526559277684973098,5),(3526559277684970310,3),(3526559277684968995,3),(3526559277684966285,11),
     (3526559277684965448,5),(3526559277684965207,3),(3526559277684964753,3),(3526559277684963981,5),
     (3526559277684963975,11),(3526559277684963864,5),(3526559277684963648,17),(3526559277684963578,3),
     (3526559277684963268,3),(3526559277684962631,13),(3526559277684962475,7),(3526559277684961764,7),
     (3526559277684961669,3),(3526559277684961460,3),(3526559277684960552,5),(3526559277684958983,5),
     (3526559277684958900,3),(3526559277684957822,5),(3526559277684957390,11),(3526559277684956618,3),
     (3526559277684954288,5)]
    (by decide +kernel) row3_1650

set_option maxRecDepth 30000 in
private theorem row3_1700 : 3526559277684939849*2^1643+1 ≤ T 3 1700 :=
  long_bound (j := 1618)
    [(3526559277684954224,3),(3526559277684953580,13),(3526559277684953234,3),(3526559277684952987,3),
     (3526559277684952694,3),(3526559277684951162,5),(3526559277684950391,5),(3526559277684950034,5),
     (3526559277684949820,3),(3526559277684949435,3),(3526559277684949145,3),(3526559277684948447,13),
     (3526559277684947967,5),(3526559277684947658,19),(3526559277684947456,3),(3526559277684946657,3),
     (3526559277684946440,17),(3526559277684945732,5),(3526559277684943791,5),(3526559277684943585,3),
     (3526559277684942524,3),(3526559277684942351,5),(3526559277684941901,5),(3526559277684941485,3),
     (3526559277684939849,5)]
    (by decide +kernel) row3_1675

set_option maxRecDepth 30000 in
private theorem row3_1725 : 3526559277684917728*2^1668+1 ≤ T 3 1725 :=
  long_bound (j := 1643)
    [(3526559277684939561,5),(3526559277684939498,5),(3526559277684938827,3),(3526559277684937977,5),
     (3526559277684936688,3),(3526559277684935753,3),(3526559277684935710,3),(3526559277684935295,7),
     (3526559277684933255,7),(3526559277684932879,3),(3526559277684931500,11),(3526559277684930491,3),
     (3526559277684929431,3),(3526559277684928988,3),(3526559277684928377,7),(3526559277684926702,3),
     (3526559277684925570,3),(3526559277684924468,5),(3526559277684923835,7),(3526559277684922364,3),
     (3526559277684921171,5),(3526559277684921111,5),(3526559277684919497,17),(3526559277684919319,3),
     (3526559277684917728,3)]
    (by decide +kernel) row3_1700

set_option maxRecDepth 30000 in
private theorem row3_1750 : 3526559277684898004*2^1693+1 ≤ T 3 1750 :=
  long_bound (j := 1668)
    [(3526559277684917394,17),(3526559277684917107,3),(3526559277684916926,7),(3526559277684916498,3),
     (3526559277684914276,3),(3526559277684913239,5),(3526559277684912257,3),(3526559277684911346,5),
     (3526559277684909840,23),(3526559277684909768,5),(3526559277684909396,11),(3526559277684908886,5),
     (3526559277684908780,3),(3526559277684907498,3),(3526559277684904802,3),(3526559277684902221,3),
     (3526559277684902154,7),(3526559277684901995,7),(3526559277684901386,13),(3526559277684900963,13),
     (3526559277684900678,5),(3526559277684900448,3),(3526559277684900141,11),(3526559277684899641,3),
     (3526559277684898004,3)]
    (by decide +kernel) row3_1725

set_option maxRecDepth 30000 in
private theorem row3_1775 : 3526559277684878995*2^1718+1 ≤ T 3 1775 :=
  long_bound (j := 1693)
    [(3526559277684897880,3),(3526559277684897165,7),(3526559277684896817,5),(3526559277684896586,5),
     (3526559277684895735,3),(3526559277684895176,11),(3526559277684894832,3),(3526559277684894264,7),
     (3526559277684893127,7),(3526559277684891759,5),(3526559277684891246,5),(3526559277684890799,7),
     (3526559277684890395,3),(3526559277684889421,3),(3526559277684887577,5),(3526559277684886151,3),
     (3526559277684885765,17),(3526559277684885539,3),(3526559277684885082,3),(3526559277684884906,3),
     (3526559277684883459,3),(3526559277684882956,3),(3526559277684880833,7),(3526559277684879771,5),
     (3526559277684878995,3)]
    (by decide +kernel) row3_1750

set_option maxRecDepth 30000 in
private theorem row3_1800 : 3526559277684863267*2^1743+1 ≤ T 3 1800 :=
  long_bound (j := 1718)
    [(3526559277684878874,5),(3526559277684878373,7),(3526559277684875331,5),(3526559277684874869,5),
     (3526559277684874775,3),(3526559277684874306,3),(3526559277684873896,3),(3526559277684873648,5),
     (3526559277684873305,3),(3526559277684873232,3),(3526559277684873011,3),(3526559277684870739,3),
     (3526559277684870444,5),(3526559277684870438,13),(3526559277684869754,11),(3526559277684869287,3),
     (3526559277684869169,5),(3526559277684868183,3),(3526559277684868128,5),(3526559277684867643,3),
     (3526559277684867342,5),(3526559277684866902,3),(3526559277684865764,7),(3526559277684864124,3),
     (3526559277684863267,3)]
    (by decide +kernel) row3_1775

set_option maxRecDepth 30000 in
private theorem row3_1825 : 3526559277684850182*2^1768+1 ≤ T 3 1825 :=
  long_bound (j := 1743)
    [(3526559277684863152,3),(3526559277684862796,3),(3526559277684862783,3),(3526559277684862739,3),
     (3526559277684862726,3),(3526559277684862559,3),(3526559277684862239,5),(3526559277684861587,3),
     (3526559277684860445,19),(3526559277684860094,7),(3526559277684859894,3),(3526559277684859302,5),
     (3526559277684858702,5),(3526559277684857528,3),(3526559277684857134,3),(3526559277684856617,5),
     (3526559277684856366,3),(3526559277684854981,3),(3526559277684854689,3),(3526559277684853910,3),
     (3526559277684853551,5),(3526559277684853478,3),(3526559277684851830,3),(3526559277684851072,3),
     (3526559277684850182,5)]
    (by decide +kernel) row3_1800

set_option maxRecDepth 30000 in
private theorem row3_1850 : 3526559277684839495*2^1793+1 ≤ T 3 1850 :=
  long_bound (j := 1768)
    [(3526559277684849956,3),(3526559277684849798,5),(3526559277684849681,7),(3526559277684849652,3),
     (3526559277684849401,3),(3526559277684849198,5),(3526559277684848327,3),(3526559277684848307,5),
     (3526559277684848003,3),(3526559277684847683,5),(3526559277684847575,17),(3526559277684847207,3),
     (3526559277684846003,5),(3526559277684845725,3),(3526559277684844620,7),(3526559277684843043,3),
     (3526559277684842996,3),(3526559277684842880,11),(3526559277684842522,3),(3526559277684842427,5),
     (3526559277684842216,3),(3526559277684842074,3),(3526559277684841154,3),(3526559277684840105,7),
     (3526559277684839495,3)]
    (by decide +kernel) row3_1825

set_option maxRecDepth 30000 in
private theorem row3_1875 : 3526559277684824560*2^1818+1 ≤ T 3 1875 :=
  long_bound (j := 1793)
    [(3526559277684839478,5),(3526559277684839394,5),(3526559277684838921,3),(3526559277684838628,3),
     (3526559277684838407,31),(3526559277684837201,7),(3526559277684836376,5),(3526559277684836076,5),
     (3526559277684835185,7),(3526559277684834849,5),(3526559277684832045,3),(3526559277684832029,7),
     (3526559277684831970,3),(3526559277684831942,5),(3526559277684831906,5),(3526559277684831855,7),
     (3526559277684830758,3),(3526559277684830025,13),(3526559277684829771,3),(3526559277684829671,5),
     (3526559277684828559,3),(3526559277684828005,3),(3526559277684826618,3),(3526559277684825819,7),
     (3526559277684824560,3)]
    (by decide +kernel) row3_1850

set_option maxRecDepth 30000 in
private theorem row3_1900 : 3526559277684811694*2^1843+1 ≤ T 3 1900 :=
  long_bound (j := 1818)
    [(3526559277684823734,5),(3526559277684823185,7),(3526559277684822860,3),(3526559277684822474,5),
     (3526559277684822404,3),(3526559277684822186,5),(3526559277684822048,5),(3526559277684821365,3),
     (3526559277684821039,3),(3526559277684820752,5),(3526559277684818231,3),(3526559277684817269,5),
     (3526559277684817250,3),(3526559277684816853,3),(3526559277684816720,7),(3526559277684816205,3),
     (3526559277684815177,3),(3526559277684813438,7),(3526559277684813420,7),(3526559277684813297,7),
     (3526559277684812990,3),(3526559277684812887,3),(3526559277684812846,3),(3526559277684812700,7),
     (3526559277684811694,3)]
    (by decide +kernel) row3_1875

set_option maxRecDepth 30000 in
private theorem row3_1925 : 3526559277684795883*2^1868+1 ≤ T 3 1925 :=
  long_bound (j := 1843)
    [(3526559277684811356,5),(3526559277684811194,11),(3526559277684811153,3),(3526559277684810180,13),
     (3526559277684809712,5),(3526559277684809591,3),(3526559277684809535,7),(3526559277684809304,5),
     (3526559277684808152,5),(3526559277684807063,5),(3526559277684805444,3),(3526559277684805184,3),
     (3526559277684804726,5),(3526559277684804369,11),(3526559277684804307,3),(3526559277684804105,7),
     (3526559277684802251,5),(3526559277684801966,5),(3526559277684800877,11),(3526559277684800646,7),
     (3526559277684799066,3),(3526559277684798431,3),(3526559277684798010,3),(3526559277684797354,3),
     (3526559277684795883,3)]
    (by decide +kernel) row3_1900

set_option maxRecDepth 30000 in
private theorem row3_1950 : 3526559277684778074*2^1893+1 ≤ T 3 1950 :=
  long_bound (j := 1868)
    [(3526559277684795804,7),(3526559277684795577,3),(3526559277684795524,3),(3526559277684795255,13),
     (3526559277684795251,3),(3526559277684795058,3),(3526559277684794939,3),(3526559277684793672,3),
     (3526559277684790833,5),(3526559277684789612,11),(3526559277684789339,5),(3526559277684789303,11),
     (3526559277684788940,17),(3526559277684788154,5),(3526559277684785055,13),(3526559277684784381,3),
     (3526559277684783764,3),(3526559277684783600,7),(3526559277684783396,11),(3526559277684782487,5),
     (3526559277684780336,5),(3526559277684780298,3),(3526559277684778794,5),(3526559277684778435,3),
     (3526559277684778074,7)]
    (by decide +kernel) row3_1925

set_option maxRecDepth 30000 in
private theorem row3_1975 : 3526559277684759727*2^1918+1 ≤ T 3 1975 :=
  long_bound (j := 1893)
    [(3526559277684777504,5),(3526559277684776127,5),(3526559277684774247,3),(3526559277684774200,3),
     (3526559277684774079,3),(3526559277684771312,5),(3526559277684769638,17),(3526559277684769593,5),
     (3526559277684768202,3),(3526559277684768192,5),(3526559277684767697,5),(3526559277684767586,5),
     (3526559277684766533,5),(3526559277684765902,3),(3526559277684764682,5),(3526559277684764670,7),
     (3526559277684764167,3),(3526559277684763680,11),(3526559277684762055,3),(3526559277684760811,3),
     (3526559277684760804,3),(3526559277684760437,5),(3526559277684760386,5),(3526559277684760028,3),
     (3526559277684759727,3)]
    (by decide +kernel) row3_1950

set_option maxRecDepth 30000 in
private theorem row3_2000 : 3526559277684741846*2^1943+1 ≤ T 3 2000 :=
  long_bound (j := 1918)
    [(3526559277684757190,3),(3526559277684757155,7),(3526559277684756623,3),(3526559277684755635,3),
     (3526559277684755054,3),(3526559277684754917,5),(3526559277684753030,11),(3526559277684751759,3),
     (3526559277684750932,3),(3526559277684750051,5),(3526559277684749859,11),(3526559277684749839,3),
     (3526559277684748650,13),(3526559277684748306,3),(3526559277684747866,3),(3526559277684747703,3),
     (3526559277684747680,3),(3526559277684747637,3),(3526559277684747035,3),(3526559277684746490,7),
     (3526559277684745625,3),(3526559277684744417,5),(3526559277684743961,5),(3526559277684742878,5),
     (3526559277684741846,11)]
    (by decide +kernel) row3_1975

set_option maxRecDepth 30000 in
private theorem row3_2025 : 3526559277684714891*2^1968+1 ≤ T 3 2025 :=
  long_bound (j := 1943)
    [(3526559277684740986,3),(3526559277684740976,5),(3526559277684740188,3),(3526559277684738666,11),
     (3526559277684738051,5),(3526559277684736356,5),(3526559277684736009,3),(3526559277684735821,3),
     (3526559277684734862,5),(3526559277684734333,3),(3526559277684733032,7),(3526559277684731964,5),
     (3526559277684730831,3),(3526559277684730599,11),(3526559277684727930,3),(3526559277684724704,5),
     (3526559277684724527,5),(3526559277684723465,7),(3526559277684722883,5),(3526559277684721182,5),
     (3526559277684720556,3),(3526559277684720324,7),(3526559277684719947,3),(3526559277684715386,11),
     (3526559277684714891,5)]
    (by decide +kernel) row3_2000

set_option maxRecDepth 30000 in
private theorem row3_2050 : 3526559277684693818*2^1993+1 ≤ T 3 2050 :=
  long_bound (j := 1968)
    [(3526559277684714396,5),(3526559277684713755,3),(3526559277684713105,3),(3526559277684712998,7),
     (3526559277684712629,7),(3526559277684712495,3),(3526559277684711827,3),(3526559277684711375,11),
     (3526559277684710783,3),(3526559277684710737,3),(3526559277684708377,3),(3526559277684706881,5),
     (3526559277684706205,3),(3526559277684704337,11),(3526559277684704150,3),(3526559277684703990,3),
     (3526559277684701066,3),(3526559277684700705,3),(3526559277684700175,3),(3526559277684699222,5),
     (3526559277684696806,3),(3526559277684696103,3),(3526559277684695514,5),(3526559277684694396,3),
     (3526559277684693818,3)]
    (by decide +kernel) row3_2025

set_option maxRecDepth 30000 in
private theorem row3_2075 : 3526559277684675640*2^2018+1 ≤ T 3 2075 :=
  long_bound (j := 1993)
    [(3526559277684693379,3),(3526559277684692852,3),(3526559277684691506,5),(3526559277684690513,5),
     (3526559277684690369,5),(3526559277684689960,3),(3526559277684688660,3),(3526559277684688478,3),
     (3526559277684688272,7),(3526559277684687051,7),(3526559277684686082,5),(3526559277684685641,5),
     (3526559277684685539,5),(3526559277684682695,19),(3526559277684682273,3),(3526559277684680930,3),
     (3526559277684680902,3),(3526559277684680096,3),(3526559277684679666,3),(3526559277684678303,5),
     (3526559277684677788,3),(3526559277684677657,3),(3526559277684677028,7),(3526559277684675684,11),
     (3526559277684675640,3)]
    (by decide +kernel) row3_2050

set_option maxRecDepth 30000 in
private theorem row3_2100 : 3526559277684658911*2^2043+1 ≤ T 3 2100 :=
  long_bound (j := 2018)
    [(3526559277684673475,3),(3526559277684671376,5),(3526559277684671235,19),(3526559277684670470,7),
     (3526559277684669672,5),(3526559277684669586,3),(3526559277684669455,3),(3526559277684669289,3),
     (3526559277684669165,29),(3526559277684668241,5),(3526559277684668079,7),(3526559277684667225,3),
     (3526559277684666434,3),(3526559277684666222,5),(3526559277684665594,3),(3526559277684665097,17),
     (3526559277684664929,5),(3526559277684664666,3),(3526559277684664214,3),(3526559277684663655,3),
     (3526559277684662792,3),(3526559277684662616,5),(3526559277684660515,3),(3526559277684659770,3),
     (3526559277684658911,13)]
    (by decide +kernel) row3_2075

set_option maxRecDepth 30000 in
private theorem row3_2125 : 3526559277684644220*2^2068+1 ≤ T 3 2125 :=
  long_bound (j := 2043)
    [(3526559277684658801,3),(3526559277684658665,11),(3526559277684658318,3),(3526559277684657785,3),
     (3526559277684657181,3),(3526559277684657053,3),(3526559277684655909,3),(3526559277684655296,17),
     (3526559277684654970,3),(3526559277684653000,3),(3526559277684652065,7),(3526559277684651917,3),
     (3526559277684651223,3),(3526559277684650718,5),(3526559277684650229,5),(3526559277684649835,3),
     (3526559277684649741,3),(3526559277684649428,5),(3526559277684648690,7),(3526559277684647627,3),
     (3526559277684646990,3),(3526559277684646943,3),(3526559277684646183,3),(3526559277684645225,7),
     (3526559277684644220,13)]
    (by decide +kernel) row3_2100

set_option maxRecDepth 30000 in
theorem row3_2150 : 3526559277684626613*2^2093+1 ≤ T 3 2150 :=
  long_bound (j := 2068)
    [(3526559277684644000,3),(3526559277684642480,11),(3526559277684642312,5),(3526559277684641391,5),
     (3526559277684640584,7),(3526559277684640345,3),(3526559277684640226,3),(3526559277684638973,11),
     (3526559277684638160,37),(3526559277684637978,3),(3526559277684637377,5),(3526559277684636375,11),
     (3526559277684636305,3),(3526559277684635587,3),(3526559277684635184,5),(3526559277684634953,13),
     (3526559277684633363,5),(3526559277684632898,5),(3526559277684631647,5),(3526559277684630013,3),
     (3526559277684629528,3),(3526559277684628185,17),(3526559277684627912,5),(3526559277684626896,3),
     (3526559277684626613,5)]
    (by decide +kernel) row3_2125

end A229607_R3_H1

theorem OMA.solution : OMA.R_oeis_a229607_R2_H1_R1_H4_R1.H1 :=
  A229607_R3_H1.row3_2150
