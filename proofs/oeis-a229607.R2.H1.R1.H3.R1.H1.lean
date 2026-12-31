import OMAReductions.R_oeis_a229607_R2_H1_R1_H3_R1

namespace A229607_R2_H1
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
private def p223 := small 223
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
private def p281 := certified 281 3
  [(p2, 3), (p5, 1), (p7, 1)]
private def p293 := certified 293 2
  [(p2, 2), (p73, 1)]
private def p307 := certified 307 5
  [(p2, 1), (p3, 2), (p17, 1)]
private def p317 := certified 317 2
  [(p2, 2), (p79, 1)]
private def p347 := certified 347 2
  [(p2, 1), (p173, 1)]
private def p349 := certified 349 2
  [(p2, 2), (p3, 1), (p29, 1)]
private def p353 := certified 353 3
  [(p2, 5), (p11, 1)]
private def p359 := certified 359 7
  [(p2, 1), (p179, 1)]
private def p367 := certified 367 6
  [(p2, 1), (p3, 1), (p61, 1)]
private def p379 := certified 379 2
  [(p2, 1), (p3, 3), (p7, 1)]
private def p383 := certified 383 5
  [(p2, 1), (p191, 1)]
private def p389 := certified 389 2
  [(p2, 2), (p97, 1)]
private def p401 := certified 401 3
  [(p2, 4), (p5, 2)]
private def p421 := certified 421 2
  [(p2, 2), (p3, 1), (p5, 1), (p7, 1)]
private def p431 := certified 431 7
  [(p2, 1), (p5, 1), (p43, 1)]
private def p433 := certified 433 5
  [(p2, 4), (p3, 3)]
private def p443 := certified 443 2
  [(p2, 1), (p13, 1), (p17, 1)]
private def p449 := certified 449 3
  [(p2, 6), (p7, 1)]
private def p467 := certified 467 2
  [(p2, 1), (p233, 1)]
private def p479 := certified 479 13
  [(p2, 1), (p239, 1)]
private def p547 := certified 547 2
  [(p2, 1), (p3, 1), (p7, 1), (p13, 1)]
private def p557 := certified 557 2
  [(p2, 2), (p139, 1)]
private def p577 := certified 577 5
  [(p2, 6), (p3, 2)]
private def p613 := certified 613 2
  [(p2, 2), (p3, 2), (p17, 1)]
private def p643 := certified 643 11
  [(p2, 1), (p3, 1), (p107, 1)]
private def p659 := certified 659 2
  [(p2, 1), (p7, 1), (p47, 1)]
private def p673 := certified 673 5
  [(p2, 5), (p3, 1), (p7, 1)]
private def p677 := certified 677 2
  [(p2, 2), (p13, 2)]
private def p683 := certified 683 5
  [(p2, 1), (p11, 1), (p31, 1)]
private def p719 := certified 719 11
  [(p2, 1), (p359, 1)]
private def p727 := certified 727 5
  [(p2, 1), (p3, 1), (p11, 2)]
private def p733 := certified 733 6
  [(p2, 2), (p3, 1), (p61, 1)]
private def p757 := certified 757 2
  [(p2, 2), (p3, 3), (p7, 1)]
private def p761 := certified 761 6
  [(p2, 3), (p5, 1), (p19, 1)]
private def p773 := certified 773 2
  [(p2, 2), (p193, 1)]
private def p797 := certified 797 2
  [(p2, 2), (p199, 1)]
private def p809 := certified 809 3
  [(p2, 3), (p101, 1)]
private def p821 := certified 821 2
  [(p2, 2), (p5, 1), (p41, 1)]
private def p827 := certified 827 2
  [(p2, 1), (p7, 1), (p59, 1)]
private def p829 := certified 829 2
  [(p2, 2), (p3, 2), (p23, 1)]
private def p853 := certified 853 2
  [(p2, 2), (p3, 1), (p71, 1)]
private def p863 := certified 863 5
  [(p2, 1), (p431, 1)]
private def p883 := certified 883 2
  [(p2, 1), (p3, 2), (p7, 2)]
private def p1021 := certified 1021 10
  [(p2, 2), (p3, 1), (p5, 1), (p17, 1)]
private def p1033 := certified 1033 5
  [(p2, 3), (p3, 1), (p43, 1)]
private def p1049 := certified 1049 3
  [(p2, 3), (p131, 1)]
private def p1069 := certified 1069 6
  [(p2, 2), (p3, 1), (p89, 1)]
private def p1171 := certified 1171 2
  [(p2, 1), (p3, 2), (p5, 1), (p13, 1)]
private def p1229 := certified 1229 2
  [(p2, 2), (p307, 1)]
private def p1277 := certified 1277 2
  [(p2, 2), (p11, 1), (p29, 1)]
private def p1367 := certified 1367 5
  [(p2, 1), (p683, 1)]
private def p1439 := certified 1439 7
  [(p2, 1), (p719, 1)]
private def p1451 := certified 1451 2
  [(p2, 1), (p5, 2), (p29, 1)]
private def p1459 := certified 1459 3
  [(p2, 1), (p3, 6)]
private def p1481 := certified 1481 3
  [(p2, 3), (p5, 1), (p37, 1)]
private def p1543 := certified 1543 5
  [(p2, 1), (p3, 1), (p257, 1)]
private def p1619 := certified 1619 2
  [(p2, 1), (p809, 1)]
private def p1709 := certified 1709 3
  [(p2, 2), (p7, 1), (p61, 1)]
private def p1759 := certified 1759 6
  [(p2, 1), (p3, 1), (p293, 1)]
private def p1811 := certified 1811 6
  [(p2, 1), (p5, 1), (p181, 1)]
private def p1889 := certified 1889 3
  [(p2, 5), (p59, 1)]
private def p2003 := certified 2003 5
  [(p2, 1), (p7, 1), (p11, 1), (p13, 1)]
private def p2113 := certified 2113 5
  [(p2, 6), (p3, 1), (p11, 1)]
private def p2203 := certified 2203 5
  [(p2, 1), (p3, 1), (p367, 1)]
private def p2357 := certified 2357 2
  [(p2, 2), (p19, 1), (p31, 1)]
private def p2371 := certified 2371 2
  [(p2, 1), (p3, 1), (p5, 1), (p79, 1)]
private def p2399 := certified 2399 11
  [(p2, 1), (p11, 1), (p109, 1)]
private def p2729 := certified 2729 3
  [(p2, 3), (p11, 1), (p31, 1)]
private def p2731 := certified 2731 3
  [(p2, 1), (p3, 1), (p5, 1), (p7, 1), (p13, 1)]
private def p2749 := certified 2749 6
  [(p2, 2), (p3, 1), (p229, 1)]
private def p2797 := certified 2797 2
  [(p2, 2), (p3, 1), (p233, 1)]
private def p2879 := certified 2879 7
  [(p2, 1), (p1439, 1)]
private def p2939 := certified 2939 2
  [(p2, 1), (p13, 1), (p113, 1)]
private def p3121 := certified 3121 7
  [(p2, 4), (p3, 1), (p5, 1), (p13, 1)]
private def p3391 := certified 3391 3
  [(p2, 1), (p3, 1), (p5, 1), (p113, 1)]
private def p3457 := certified 3457 7
  [(p2, 7), (p3, 3)]
private def p3499 := certified 3499 2
  [(p2, 1), (p3, 1), (p11, 1), (p53, 1)]
private def p3517 := certified 3517 2
  [(p2, 2), (p3, 1), (p293, 1)]
private def p3727 := certified 3727 3
  [(p2, 1), (p3, 4), (p23, 1)]
private def p3761 := certified 3761 3
  [(p2, 4), (p5, 1), (p47, 1)]
private def p3823 := certified 3823 3
  [(p2, 1), (p3, 1), (p7, 2), (p13, 1)]
private def p4111 := certified 4111 12
  [(p2, 1), (p3, 1), (p5, 1), (p137, 1)]
private def p4219 := certified 4219 2
  [(p2, 1), (p3, 1), (p19, 1), (p37, 1)]
private def p4229 := certified 4229 2
  [(p2, 2), (p7, 1), (p151, 1)]
private def p4327 := certified 4327 3
  [(p2, 1), (p3, 1), (p7, 1), (p103, 1)]
private def p4621 := certified 4621 2
  [(p2, 2), (p3, 1), (p5, 1), (p7, 1), (p11, 1)]
private def p4691 := certified 4691 2
  [(p2, 1), (p5, 1), (p7, 1), (p67, 1)]
private def p4931 := certified 4931 6
  [(p2, 1), (p5, 1), (p17, 1), (p29, 1)]
private def p5003 := certified 5003 2
  [(p2, 1), (p41, 1), (p61, 1)]
private def p5059 := certified 5059 2
  [(p2, 1), (p3, 2), (p281, 1)]
private def p5171 := certified 5171 2
  [(p2, 1), (p5, 1), (p11, 1), (p47, 1)]
private def p5417 := certified 5417 3
  [(p2, 3), (p677, 1)]
private def p5501 := certified 5501 2
  [(p2, 2), (p5, 3), (p11, 1)]
private def p6323 := certified 6323 2
  [(p2, 1), (p29, 1), (p109, 1)]
private def p6563 := certified 6563 5
  [(p2, 1), (p17, 1), (p193, 1)]
private def p6977 := certified 6977 3
  [(p2, 6), (p109, 1)]
private def p6991 := certified 6991 6
  [(p2, 1), (p3, 1), (p5, 1), (p233, 1)]
private def p7027 := certified 7027 2
  [(p2, 1), (p3, 1), (p1171, 1)]
private def p7103 := certified 7103 5
  [(p2, 1), (p53, 1), (p67, 1)]
private def p7523 := certified 7523 2
  [(p2, 1), (p3761, 1)]
private def p7841 := certified 7841 12
  [(p2, 5), (p5, 1), (p7, 2)]
private def p8623 := certified 8623 3
  [(p2, 1), (p3, 2), (p479, 1)]
private def p8737 := certified 8737 5
  [(p2, 5), (p3, 1), (p7, 1), (p13, 1)]
private def p9311 := certified 9311 7
  [(p2, 1), (p5, 1), (p7, 2), (p19, 1)]
private def p9811 := certified 9811 3
  [(p2, 1), (p3, 2), (p5, 1), (p109, 1)]
private def p10247 := certified 10247 5
  [(p2, 1), (p47, 1), (p109, 1)]
private def p10343 := certified 10343 5
  [(p2, 1), (p5171, 1)]
private def p10937 := certified 10937 3
  [(p2, 3), (p1367, 1)]
private def p11003 := certified 11003 2
  [(p2, 1), (p5501, 1)]
private def p11177 := certified 11177 3
  [(p2, 3), (p11, 1), (p127, 1)]
private def p11933 := certified 11933 2
  [(p2, 2), (p19, 1), (p157, 1)]
private def p12101 := certified 12101 3
  [(p2, 2), (p5, 2), (p11, 2)]
private def p12281 := certified 12281 3
  [(p2, 3), (p5, 1), (p307, 1)]
private def p12647 := certified 12647 5
  [(p2, 1), (p6323, 1)]
private def p13127 := certified 13127 5
  [(p2, 1), (p6563, 1)]
private def p14051 := certified 14051 2
  [(p2, 1), (p5, 2), (p281, 1)]
private def p14153 := certified 14153 3
  [(p2, 3), (p29, 1), (p61, 1)]
private def p14197 := certified 14197 11
  [(p2, 2), (p3, 1), (p7, 1), (p13, 2)]
private def p14321 := certified 14321 3
  [(p2, 4), (p5, 1), (p179, 1)]
private def p14887 := certified 14887 3
  [(p2, 1), (p3, 2), (p827, 1)]
private def p14923 := certified 14923 2
  [(p2, 1), (p3, 2), (p829, 1)]
private def p15461 := certified 15461 2
  [(p2, 2), (p5, 1), (p773, 1)]
private def p15683 := certified 15683 2
  [(p2, 1), (p7841, 1)]
private def p17053 := certified 17053 2
  [(p2, 2), (p3, 1), (p7, 2), (p29, 1)]
private def p18143 := certified 18143 5
  [(p2, 1), (p47, 1), (p193, 1)]
private def p18523 := certified 18523 3
  [(p2, 1), (p3, 3), (p7, 3)]
private def p19919 := certified 19919 7
  [(p2, 1), (p23, 1), (p433, 1)]
private def p19927 := certified 19927 6
  [(p2, 1), (p3, 5), (p41, 1)]
private def p21589 := certified 21589 2
  [(p2, 2), (p3, 1), (p7, 1), (p257, 1)]
private def p24203 := certified 24203 2
  [(p2, 1), (p12101, 1)]
private def p24391 := certified 24391 3
  [(p2, 1), (p3, 2), (p5, 1), (p271, 1)]
private def p24847 := certified 24847 3
  [(p2, 1), (p3, 1), (p41, 1), (p101, 1)]
private def p25357 := certified 25357 2
  [(p2, 2), (p3, 1), (p2113, 1)]
private def p25541 := certified 25541 2
  [(p2, 2), (p5, 1), (p1277, 1)]
private def p26029 := certified 26029 6
  [(p2, 2), (p3, 3), (p241, 1)]
private def p27431 := certified 27431 17
  [(p2, 1), (p5, 1), (p13, 1), (p211, 1)]
private def p27697 := certified 27697 5
  [(p2, 4), (p3, 1), (p577, 1)]
private def p28099 := certified 28099 2
  [(p2, 1), (p3, 2), (p7, 1), (p223, 1)]
private def p29009 := certified 29009 3
  [(p2, 4), (p7, 2), (p37, 1)]
private def p29453 := certified 29453 2
  [(p2, 2), (p37, 1), (p199, 1)]
private def p30431 := certified 30431 11
  [(p2, 1), (p5, 1), (p17, 1), (p179, 1)]
private def p32503 := certified 32503 3
  [(p2, 1), (p3, 1), (p5417, 1)]
private def p32803 := certified 32803 5
  [(p2, 1), (p3, 1), (p7, 1), (p11, 1), (p71, 1)]
private def p33911 := certified 33911 11
  [(p2, 1), (p5, 1), (p3391, 1)]
private def p34549 := certified 34549 2
  [(p2, 2), (p3, 1), (p2879, 1)]
private def p35747 := certified 35747 2
  [(p2, 1), (p61, 1), (p293, 1)]
private def p39079 := certified 39079 3
  [(p2, 1), (p3, 2), (p13, 1), (p167, 1)]
private def p39839 := certified 39839 7
  [(p2, 1), (p19919, 1)]
private def p40591 := certified 40591 13
  [(p2, 1), (p3, 2), (p5, 1), (p11, 1), (p41, 1)]
private def p41183 := certified 41183 5
  [(p2, 1), (p59, 1), (p349, 1)]
private def p45139 := certified 45139 2
  [(p2, 1), (p3, 1), (p7523, 1)]
private def p51157 := certified 51157 5
  [(p2, 2), (p3, 2), (p7, 2), (p29, 1)]
private def p51361 := certified 51361 37
  [(p2, 5), (p3, 1), (p5, 1), (p107, 1)]
private def p52051 := certified 52051 2
  [(p2, 1), (p3, 1), (p5, 2), (p347, 1)]
private def p53299 := certified 53299 2
  [(p2, 1), (p3, 4), (p7, 1), (p47, 1)]
private def p56179 := certified 56179 3
  [(p2, 1), (p3, 2), (p3121, 1)]
private def p56197 := certified 56197 13
  [(p2, 2), (p3, 2), (p7, 1), (p223, 1)]
private def p58109 := certified 58109 2
  [(p2, 2), (p73, 1), (p199, 1)]
private def p59921 := certified 59921 3
  [(p2, 4), (p5, 1), (p7, 1), (p107, 1)]
private def p68819 := certified 68819 2
  [(p2, 1), (p19, 1), (p1811, 1)]
private def p71143 := certified 71143 6
  [(p2, 1), (p3, 1), (p71, 1), (p167, 1)]
private def p74203 := certified 74203 2
  [(p2, 1), (p3, 1), (p83, 1), (p149, 1)]
private def p74903 := certified 74903 5
  [(p2, 1), (p17, 1), (p2203, 1)]
private def p80209 := certified 80209 14
  [(p2, 4), (p3, 2), (p557, 1)]
private def p85691 := certified 85691 2
  [(p2, 1), (p5, 1), (p11, 1), (p19, 1), (p41, 1)]
private def p86357 := certified 86357 2
  [(p2, 2), (p21589, 1)]
private def p88903 := certified 88903 3
  [(p2, 1), (p3, 2), (p11, 1), (p449, 1)]
private def p94777 := certified 94777 10
  [(p2, 3), (p3, 1), (p11, 1), (p359, 1)]
private def p96661 := certified 96661 7
  [(p2, 2), (p3, 3), (p5, 1), (p179, 1)]
private def p101429 := certified 101429 2
  [(p2, 2), (p25357, 1)]
private def p104971 := certified 104971 2
  [(p2, 1), (p3, 1), (p5, 1), (p3499, 1)]
private def p112363 := certified 112363 2
  [(p2, 1), (p3, 1), (p61, 1), (p307, 1)]
private def p114883 := certified 114883 2
  [(p2, 1), (p3, 1), (p41, 1), (p467, 1)]
private def p131023 := certified 131023 6
  [(p2, 1), (p3, 2), (p29, 1), (p251, 1)]
private def p137639 := certified 137639 13
  [(p2, 1), (p68819, 1)]
private def p141971 := certified 141971 2
  [(p2, 1), (p5, 1), (p14197, 1)]
private def p163409 := certified 163409 3
  [(p2, 4), (p7, 1), (p1459, 1)]
private def p195791 := certified 195791 7
  [(p2, 1), (p5, 1), (p7, 1), (p2797, 1)]
private def p202121 := certified 202121 3
  [(p2, 3), (p5, 1), (p31, 1), (p163, 1)]
private def p202859 := certified 202859 2
  [(p2, 1), (p101429, 1)]
private def p215843 := certified 215843 2
  [(p2, 1), (p11, 1), (p9811, 1)]
private def p224717 := certified 224717 2
  [(p2, 2), (p56179, 1)]
private def p258241 := certified 258241 17
  [(p2, 6), (p3, 1), (p5, 1), (p269, 1)]
private def p271289 := certified 271289 3
  [(p2, 3), (p33911, 1)]
private def p286547 := certified 286547 2
  [(p2, 1), (p13, 1), (p103, 1), (p107, 1)]
private def p300191 := certified 300191 11
  [(p2, 1), (p5, 1), (p11, 1), (p2729, 1)]
private def p411821 := certified 411821 2
  [(p2, 2), (p5, 1), (p59, 1), (p349, 1)]
private def p412619 := certified 412619 2
  [(p2, 1), (p103, 1), (p2003, 1)]
private def p414653 := certified 414653 3
  [(p2, 2), (p7, 1), (p59, 1), (p251, 1)]
private def p444553 := certified 444553 5
  [(p2, 3), (p3, 1), (p18523, 1)]
private def p449411 := certified 449411 7
  [(p2, 1), (p5, 1), (p13, 1), (p3457, 1)]
private def p449419 := certified 449419 2
  [(p2, 1), (p3, 1), (p74903, 1)]
private def p478069 := certified 478069 2
  [(p2, 2), (p3, 1), (p39839, 1)]
private def p483239 := certified 483239 7
  [(p2, 1), (p7, 2), (p4931, 1)]
private def p497141 := certified 497141 3
  [(p2, 2), (p5, 1), (p7, 1), (p53, 1), (p67, 1)]
private def p509027 := certified 509027 2
  [(p2, 1), (p7, 1), (p103, 1), (p353, 1)]
private def p524353 := certified 524353 10
  [(p2, 6), (p3, 1), (p2731, 1)]
private def p541669 := certified 541669 6
  [(p2, 2), (p3, 1), (p45139, 1)]
private def p542579 := certified 542579 2
  [(p2, 1), (p271289, 1)]
private def p700949 := certified 700949 2
  [(p2, 2), (p19, 1), (p23, 1), (p401, 1)]
private def p852239 := certified 852239 11
  [(p2, 1), (p101, 1), (p4219, 1)]
private def p898823 := certified 898823 5
  [(p2, 1), (p449411, 1)]
private def p911773 := certified 911773 5
  [(p2, 2), (p3, 2), (p19, 1), (p31, 1), (p43, 1)]
private def p981319 := certified 981319 6
  [(p2, 1), (p3, 1), (p13, 1), (p23, 1), (p547, 1)]
private def p1005931 := certified 1005931 2
  [(p2, 1), (p3, 2), (p5, 1), (p11177, 1)]
private def p1068941 := certified 1068941 7
  [(p2, 2), (p5, 1), (p19, 1), (p29, 1), (p97, 1)]
private def p1085159 := certified 1085159 11
  [(p2, 1), (p542579, 1)]
private def p1235833 := certified 1235833 5
  [(p2, 3), (p3, 1), (p13, 1), (p17, 1), (p233, 1)]
private def p1504117 := certified 1504117 7
  [(p2, 2), (p3, 3), (p19, 1), (p733, 1)]
private def p1621093 := certified 1621093 6
  [(p2, 2), (p3, 1), (p11, 1), (p12281, 1)]
private def p1778213 := certified 1778213 2
  [(p2, 2), (p444553, 1)]
private def p1797641 := certified 1797641 3
  [(p2, 3), (p5, 1), (p13, 1), (p3457, 1)]
private def p1878641 := certified 1878641 3
  [(p2, 4), (p5, 1), (p23, 1), (p1021, 1)]
private def p1912277 := certified 1912277 2
  [(p2, 2), (p478069, 1)]
private def p2145421 := certified 2145421 2
  [(p2, 2), (p3, 3), (p5, 1), (p29, 1), (p137, 1)]
private def p2922553 := certified 2922553 5
  [(p2, 3), (p3, 2), (p40591, 1)]
private def p3043783 := certified 3043783 3
  [(p2, 1), (p3, 2), (p7, 3), (p17, 1), (p29, 1)]
private def p3101509 := certified 3101509 2
  [(p2, 2), (p3, 2), (p101, 1), (p853, 1)]
private def p3109411 := certified 3109411 13
  [(p2, 1), (p3, 2), (p5, 1), (p34549, 1)]
private def p3180787 := certified 3180787 2
  [(p2, 1), (p3, 1), (p7, 2), (p31, 1), (p349, 1)]
private def p3294659 := certified 3294659 2
  [(p2, 1), (p23, 1), (p67, 1), (p1069, 1)]
private def p3474547 := certified 3474547 2
  [(p2, 1), (p3, 1), (p83, 1), (p6977, 1)]
private def p3595271 := certified 3595271 7
  [(p2, 1), (p5, 1), (p7, 1), (p51361, 1)]
private def p3602441 := certified 3602441 3
  [(p2, 3), (p5, 1), (p113, 1), (p797, 1)]
private def p3757283 := certified 3757283 2
  [(p2, 1), (p1878641, 1)]
private def p3865913 := certified 3865913 3
  [(p2, 3), (p483239, 1)]
private def p4691887 := certified 4691887 3
  [(p2, 1), (p3, 1), (p757, 1), (p1033, 1)]
private def p4731299 := certified 4731299 2
  [(p2, 1), (p11, 1), (p13, 1), (p71, 1), (p233, 1)]
private def p4943333 := certified 4943333 2
  [(p2, 2), (p1235833, 1)]
private def p5414033 := certified 5414033 3
  [(p2, 4), (p13, 1), (p26029, 1)]
private def p5562643 := certified 5562643 5
  [(p2, 1), (p3, 1), (p23, 1), (p173, 1), (p233, 1)]
private def p6012719 := certified 6012719 11
  [(p2, 1), (p73, 1), (p41183, 1)]
private def p6055169 := certified 6055169 3
  [(p2, 8), (p7, 1), (p31, 1), (p109, 1)]
private def p7190537 := certified 7190537 3
  [(p2, 3), (p23, 1), (p39079, 1)]
private def p8685857 := certified 8685857 3
  [(p2, 5), (p71, 1), (p3823, 1)]
private def p8849861 := certified 8849861 3
  [(p2, 2), (p5, 1), (p17, 1), (p26029, 1)]
private def p8943229 := certified 8943229 2
  [(p2, 2), (p3, 2), (p7, 1), (p23, 1), (p1543, 1)]
private def p9462599 := certified 9462599 11
  [(p2, 1), (p4731299, 1)]
private def p12958807 := certified 12958807 3
  [(p2, 1), (p3, 1), (p7, 1), (p31, 1), (p37, 1), (p269, 1)]
private def p13021909 := certified 13021909 2
  [(p2, 2), (p3, 1), (p1085159, 1)]
private def p14381041 := certified 14381041 23
  [(p2, 4), (p3, 1), (p5, 1), (p59921, 1)]
private def p14894801 := certified 14894801 3
  [(p2, 4), (p5, 2), (p23, 1), (p1619, 1)]
private def p17699723 := certified 17699723 2
  [(p2, 1), (p8849861, 1)]
private def p19853279 := certified 19853279 23
  [(p2, 1), (p23, 1), (p157, 1), (p2749, 1)]
private def p20299073 := certified 20299073 3
  [(p2, 6), (p29, 1), (p10937, 1)]
private def p20683937 := certified 20683937 5
  [(p2, 5), (p7, 1), (p13, 1), (p7103, 1)]
private def p23150021 := certified 23150021 2
  [(p2, 2), (p5, 1), (p97, 1), (p11933, 1)]
private def p28762081 := certified 28762081 7
  [(p2, 5), (p3, 1), (p5, 1), (p59921, 1)]
private def p30760439 := certified 30760439 13
  [(p2, 1), (p173, 1), (p88903, 1)]
private def p33645553 := certified 33645553 5
  [(p2, 4), (p3, 1), (p700949, 1)]
private def p35399447 := certified 35399447 5
  [(p2, 1), (p17699723, 1)]
private def p36328447 := certified 36328447 5
  [(p2, 1), (p3, 3), (p7, 1), (p11, 1), (p8737, 1)]
private def p38076421 := certified 38076421 2
  [(p2, 2), (p3, 1), (p5, 1), (p29, 1), (p79, 1), (p277, 1)]
private def p46223699 := certified 46223699 2
  [(p2, 1), (p23, 1), (p71, 1), (p14153, 1)]
private def p46521983 := certified 46521983 5
  [(p2, 1), (p13, 2), (p137639, 1)]
private def p57524111 := certified 57524111 21
  [(p2, 1), (p5, 1), (p7, 1), (p29, 1), (p43, 1), (p659, 1)]
private def p80033531 := certified 80033531 2
  [(p2, 1), (p5, 1), (p263, 1), (p30431, 1)]
private def p97642301 := certified 97642301 3
  [(p2, 2), (p5, 2), (p7, 2), (p19927, 1)]
private def p107700907 := certified 107700907 2
  [(p2, 1), (p3, 1), (p137, 1), (p131023, 1)]
private def p115048217 := certified 115048217 3
  [(p2, 3), (p137, 1), (p104971, 1)]
private def p117608983 := certified 117608983 5
  [(p2, 1), (p3, 1), (p23, 1), (p852239, 1)]
private def p126345829 := certified 126345829 14
  [(p2, 2), (p3, 1), (p7, 1), (p1504117, 1)]
private def p147456773 := certified 147456773 2
  [(p2, 2), (p23, 1), (p379, 1), (p4229, 1)]
private def p169652599 := certified 169652599 3
  [(p2, 1), (p3, 1), (p131, 1), (p215843, 1)]
private def p207683017 := certified 207683017 7
  [(p2, 3), (p3, 1), (p17, 1), (p509027, 1)]
private def p230096423 := certified 230096423 5
  [(p2, 1), (p19, 1), (p6055169, 1)]
private def p231954781 := certified 231954781 2
  [(p2, 2), (p3, 1), (p5, 1), (p3865913, 1)]
private def p257166451 := certified 257166451 2
  [(p2, 1), (p3, 2), (p5, 2), (p23, 1), (p24847, 1)]
private def p286481999 := certified 286481999 11
  [(p2, 1), (p11, 1), (p13021909, 1)]
private def p311169259 := certified 311169259 10
  [(p2, 1), (p3, 2), (p17, 1), (p31, 1), (p32803, 1)]
private def p369125269 := certified 369125269 2
  [(p2, 2), (p3, 1), (p30760439, 1)]
private def p405981461 := certified 405981461 2
  [(p2, 2), (p5, 1), (p20299073, 1)]
private def p412667641 := certified 412667641 37
  [(p2, 3), (p3, 2), (p5, 1), (p7, 1), (p11, 1), (p14887, 1)]
private def p460192829 := certified 460192829 2
  [(p2, 2), (p37, 1), (p3109411, 1)]
private def p572963999 := certified 572963999 11
  [(p2, 1), (p286481999, 1)]
private def p613590407 := certified 613590407 5
  [(p2, 1), (p11, 1), (p13, 1), (p2145421, 1)]
private def p920385611 := certified 920385611 2
  [(p2, 1), (p5, 1), (p17, 1), (p5414033, 1)]
private def p920385623 := certified 920385623 10
  [(p2, 1), (p13, 1), (p35399447, 1)]
private def p1747824049 := certified 1747824049 7
  [(p2, 4), (p3, 3), (p223, 1), (p18143, 1)]
private def p1840771223 := certified 1840771223 5
  [(p2, 1), (p920385611, 1)]
private def p2103738529 := certified 2103738529 11
  [(p2, 5), (p3, 1), (p73, 1), (p300191, 1)]
private def p3141582869 := certified 3141582869 2
  [(p2, 2), (p83, 1), (p9462599, 1)]
private def p3147412549 := certified 3147412549 10
  [(p2, 2), (p3, 1), (p7, 1), (p19, 1), (p37, 1), (p53299, 1)]
private def p3312923111 := certified 3312923111 7
  [(p2, 1), (p5, 1), (p7, 1), (p17, 1), (p109, 1), (p25541, 1)]
private def p3681542443 := certified 3681542443 2
  [(p2, 1), (p3, 1), (p613590407, 1)]
private def p4396404217 := certified 4396404217 5
  [(p2, 3), (p3, 1), (p113, 1), (p1621093, 1)]
private def p4897961111 := certified 4897961111 19
  [(p2, 1), (p5, 1), (p7, 3), (p59, 1), (p24203, 1)]
private def p4908723233 := certified 4908723233 3
  [(p2, 5), (p7, 1), (p73, 1), (p300191, 1)]
private def p4949810527 := certified 4949810527 3
  [(p2, 1), (p3, 1), (p41, 1), (p233, 1), (p86357, 1)]
private def p5211514201 := certified 5211514201 7
  [(p2, 3), (p3, 1), (p5, 2), (p8685857, 1)]
private def p5258223043 := certified 5258223043 2
  [(p2, 1), (p3, 1), (p47, 1), (p3727, 1), (p5003, 1)]
private def p6262291433 := certified 6262291433 3
  [(p2, 3), (p11003, 1), (p71143, 1)]
private def p6278873539 := certified 6278873539 3
  [(p2, 1), (p3, 1), (p7, 1), (p47, 1), (p3180787, 1)]
private def p7136423687 := certified 7136423687 5
  [(p2, 1), (p7, 1), (p15683, 1), (p32503, 1)]
private def p7363084853 := certified 7363084853 2
  [(p2, 2), (p23, 1), (p80033531, 1)]
private def p7363084867 := certified 7363084867 2
  [(p2, 1), (p3, 1), (p14321, 1), (p85691, 1)]
private def p7735792439 := certified 7735792439 7
  [(p2, 1), (p11, 1), (p17, 1), (p20683937, 1)]
private def p9716235677 := certified 9716235677 2
  [(p2, 2), (p7, 2), (p173, 1), (p286547, 1)]
private def p13042166779 := certified 13042166779 2
  [(p2, 1), (p3, 3), (p37, 1), (p757, 1), (p8623, 1)]
private def p14726169707 := certified 14726169707 2
  [(p2, 1), (p7363084853, 1)]
private def p20742225269 := certified 20742225269 2
  [(p2, 2), (p1049, 1), (p4943333, 1)]
private def p20886773521 := certified 20886773521 7
  [(p2, 4), (p3, 1), (p5, 1), (p613, 1), (p141971, 1)]
private def p25725556639 := certified 25725556639 3
  [(p2, 1), (p3, 3), (p2357, 1), (p202121, 1)]
private def p29452339409 := certified 29452339409 3
  [(p2, 4), (p23, 1), (p80033531, 1)]
private def p58904678813 := certified 58904678813 2
  [(p2, 2), (p7, 1), (p2103738529, 1)]
private def p63816323303 := certified 63816323303 5
  [(p2, 1), (p19, 1), (p241, 1), (p2371, 1), (p2939, 1)]
private def p78386473141 := certified 78386473141 2
  [(p2, 2), (p3, 1), (p5, 1), (p5059, 1), (p258241, 1)]
private def p93308929451 := certified 93308929451 2
  [(p2, 1), (p5, 2), (p11, 1), (p169652599, 1)]
private def p117809357593 := certified 117809357593 10
  [(p2, 3), (p3, 1), (p4908723233, 1)]
private def p160048798891 := certified 160048798891 3
  [(p2, 1), (p3, 1), (p5, 1), (p23, 1), (p231954781, 1)]
private def p171724956817 := certified 171724956817 10
  [(p2, 4), (p3, 1), (p7, 1), (p17, 1), (p31, 1), (p139, 1), (p6977, 1)]
private def p182783003279 := certified 182783003279 7
  [(p2, 1), (p29, 1), (p317, 1), (p643, 1), (p15461, 1)]
private def p235618715173 := certified 235618715173 2
  [(p2, 2), (p3, 1), (p23, 1), (p43, 1), (p19853279, 1)]
private def p235618715179 := certified 235618715179 2
  [(p2, 1), (p3, 2), (p7, 1), (p11, 1), (p29, 1), (p79, 1), (p74203, 1)]
private def p290866261999 := certified 290866261999 3
  [(p2, 1), (p3, 1), (p13, 2), (p577, 1), (p497141, 1)]
private def p314158286887 := certified 314158286887 3
  [(p2, 1), (p3, 1), (p52051, 1), (p1005931, 1)]
private def p471237430351 := certified 471237430351 3
  [(p2, 1), (p3, 1), (p5, 2), (p3141582869, 1)]
private def p942474860693 := certified 942474860693 2
  [(p2, 2), (p235618715173, 1)]
private def p1113142165297 := certified 1113142165297 10
  [(p2, 4), (p3, 1), (p7, 1), (p3312923111, 1)]
private def p1340408690711 := certified 1340408690711 17
  [(p2, 1), (p5, 1), (p131, 1), (p1889, 1), (p541669, 1)]
private def p1884949721323 := certified 1884949721323 2
  [(p2, 1), (p3, 1), (p314158286887, 1)]
private def p1884949721339 := certified 1884949721339 2
  [(p2, 1), (p97, 1), (p9716235677, 1)]
private def p2088948608899 := certified 2088948608899 10
  [(p2, 1), (p3, 1), (p195791, 1), (p1778213, 1)]
private def p2601332229949 := certified 2601332229949 2
  [(p2, 2), (p3, 1), (p353, 1), (p1481, 1), (p414653, 1)]
private def p2680817381423 := certified 2680817381423 5
  [(p2, 1), (p1340408690711, 1)]
private def p3628173899671 := certified 3628173899671 6
  [(p2, 1), (p3, 1), (p5, 1), (p23, 1), (p5258223043, 1)]
private def p3769899442667 := certified 3769899442667 2
  [(p2, 1), (p7, 1), (p43, 1), (p6262291433, 1)]
private def p3939160233923 := certified 3939160233923 2
  [(p2, 1), (p19, 2), (p37, 1), (p147456773, 1)]
private def p6186501649441 := certified 6186501649441 34
  [(p2, 5), (p3, 3), (p5, 1), (p7, 1), (p59, 1), (p97, 1), (p35747, 1)]
private def p6391352697427 := certified 6391352697427 3
  [(p2, 1), (p3, 2), (p17, 1), (p20886773521, 1)]
private def p7539798885293 := certified 7539798885293 2
  [(p2, 2), (p1884949721323, 1)]
private def p15079597770577 := certified 15079597770577 5
  [(p2, 4), (p3, 1), (p314158286887, 1)]
private def p30159195541127 := certified 30159195541127 5
  [(p2, 1), (p727, 1), (p20742225269, 1)]
private def p35744231752297 := certified 35744231752297 5
  [(p2, 3), (p3, 1), (p19, 1), (p78386473141, 1)]
private def p48254712865631 := certified 48254712865631 17
  [(p2, 1), (p5, 1), (p19, 1), (p6991, 1), (p36328447, 1)]
private def p60318391082071 := certified 60318391082071 11
  [(p2, 1), (p3, 1), (p5, 1), (p11, 1), (p182783003279, 1)]
private def p120636782164109 := certified 120636782164109 2
  [(p2, 2), (p7, 1), (p23, 1), (p31, 1), (p41, 1), (p43, 1), (p67, 1), (p51157, 1)]
private def p241273564328201 := certified 241273564328201 3
  [(p2, 3), (p5, 2), (p4691, 1), (p257166451, 1)]
private def p321698085770557 := certified 321698085770557 2
  [(p2, 2), (p3, 3), (p11, 1), (p23, 1), (p29, 1), (p405981461, 1)]
private def p321698085770603 := certified 321698085770603 2
  [(p2, 1), (p23, 1), (p4327, 1), (p17053, 1), (p94777, 1)]
private def p482547128656213 := certified 482547128656213 2
  [(p2, 2), (p3, 3), (p96661, 1), (p46223699, 1)]
private def p482547128656399 := certified 482547128656399 6
  [(p2, 1), (p3, 1), (p13, 1), (p6186501649441, 1)]
private def p965094257312621 := certified 965094257312621 2
  [(p2, 2), (p5, 1), (p48254712865631, 1)]
private def p965094257312753 := certified 965094257312753 3
  [(p2, 4), (p7, 2), (p19, 1), (p157, 1), (p412667641, 1)]
private def p1930188514625467 := certified 1930188514625467 3
  [(p2, 1), (p3, 1), (p19, 1), (p3043783, 1), (p5562643, 1)]
private def p3860377029250921 := certified 3860377029250921 23
  [(p2, 3), (p3, 2), (p5, 1), (p67, 1), (p160048798891, 1)]
private def p7720754058501833 := certified 7720754058501833 3
  [(p2, 3), (p389, 1), (p412619, 1), (p6012719, 1)]
private def p15441508117003601 := certified 15441508117003601 3
  [(p2, 4), (p5, 2), (p383, 1), (p29009, 1), (p3474547, 1)]
private def p30883016234007169 := certified 30883016234007169 26
  [(p2, 7), (p3, 1), (p7, 1), (p11, 1), (p27431, 1), (p38076421, 1)]
private def p61766032468013953 := certified 61766032468013953 5
  [(p2, 7), (p3, 1), (p13, 1), (p114883, 1), (p107700907, 1)]
private def p123532064936027521 := certified 123532064936027521 13
  [(p2, 7), (p3, 1), (p5, 1), (p1912277, 1), (p33645553, 1)]
private def p247064129872046593 := certified 247064129872046593 5
  [(p2, 9), (p3, 1), (p7, 1), (p79, 1), (p290866261999, 1)]
private def p494128259744091649 := certified 494128259744091649 11
  [(p2, 9), (p3, 1), (p13, 1), (p1068941, 1), (p23150021, 1)]
private def p988256519488161793 := certified 988256519488161793 19
  [(p2, 11), (p3, 2), (p11, 1), (p109, 1), (p673, 1), (p2399, 1), (p27697, 1)]
private def p1976513038976247809 := certified 1976513038976247809 3
  [(p2, 11), (p965094257312621, 1)]
private def p3953026077952376833 := certified 3953026077952376833 5
  [(p2, 16), (p3, 1), (p11, 1), (p37, 1), (p139, 1), (p863, 1), (p411821, 1)]
private def p7906052155904524289 := certified 7906052155904524289 3
  [(p2, 15), (p557, 1), (p9311, 1), (p46521983, 1)]
private def p15812104311807983617 := certified 15812104311807983617 10
  [(p2, 14), (p3, 1), (p17, 2), (p1113142165297, 1)]
private def p31624208623615541249 := certified 31624208623615541249 3
  [(p2, 16), (p7, 1), (p19, 1), (p3628173899671, 1)]
private def p63248417247228198913 := certified 63248417247228198913 10
  [(p2, 17), (p3, 2), (p4111, 1), (p13042166779, 1)]
private def p126496834494454300673 := certified 126496834494454300673 3
  [(p2, 18), (p482547128656213, 1)]
private def p252993668988906766337 := certified 252993668988906766337 3
  [(p2, 18), (p13, 1), (p103, 1), (p229, 1), (p3147412549, 1)]
private def p505987337977786269697 := certified 505987337977786269697 5
  [(p2, 19), (p3, 1), (p7, 1), (p13, 1), (p981319, 1), (p3602441, 1)]
private def p1011974675955556810753 := certified 1011974675955556810753 15
  [(p2, 25), (p3, 2), (p677, 1), (p4949810527, 1)]
private def p2023949351911080067073 := certified 2023949351911080067073 3
  [(p2, 25), (p163409, 1), (p369125269, 1)]
private def p4047898703822105608193 := certified 4047898703822105608193 3
  [(p2, 22), (p73, 1), (p1709, 1), (p7735792439, 1)]
private def p8095797407643900837889 := certified 8095797407643900837889 7
  [(p2, 24), (p3, 1), (p59, 1), (p13127, 1), (p207683017, 1)]
private def p16191594815287717789697 := certified 16191594815287717789697 3
  [(p2, 24), (p157, 1), (p3517, 1), (p1747824049, 1)]
private def p32383189630575402024961 := certified 32383189630575402024961 23
  [(p2, 28), (p3, 2), (p5, 1), (p2680817381423, 1)]
private def p64766379261150602723329 := certified 64766379261150602723329 7
  [(p2, 26), (p3, 1), (p19, 1), (p29, 1), (p4621, 1), (p126345829, 1)]
private def p129532758522289394286593 := certified 129532758522289394286593 3
  [(p2, 27), (p293, 1), (p761, 1), (p1481, 1), (p2922553, 1)]
private def p259065517044577714831361 := certified 259065517044577714831361 3
  [(p2, 28), (p5, 1), (p7, 1), (p11, 1), (p13, 1), (p37, 1), (p5211514201, 1)]
private def p518131034089151671566337 := certified 518131034089151671566337 13
  [(p2, 30), (p3, 1), (p7, 1), (p181, 1), (p197, 1), (p1229, 1), (p524353, 1)]
private def p1036262068178275425845249 := certified 1036262068178275425845249 3
  [(p2, 33), (p11, 1), (p12647, 1), (p14923, 1), (p58109, 1)]
private def p2072524136356406970286081 := certified 2072524136356406970286081 11
  [(p2, 31), (p3, 1), (p5, 1), (p41, 1), (p61, 1), (p25725556639, 1)]
private def p4145048272712599192207361 := certified 4145048272712599192207361 3
  [(p2, 32), (p5, 1), (p12958807, 1), (p14894801, 1)]
private def p8290096545425060945461249 := certified 8290096545425060945461249 14
  [(p2, 33), (p3, 3), (p35744231752297, 1)]
private def p16580193090849709574062081 := certified 16580193090849709574062081 7
  [(p2, 34), (p3, 1), (p5, 1), (p10247, 1), (p6278873539, 1)]
private def p33160386181697254484606977 := certified 33160386181697254484606977 5
  [(p2, 37), (p3, 1), (p11, 1), (p59, 1), (p421, 1), (p1451, 1), (p202859, 1)]
private def p66320772363387568302063617 := certified 66320772363387568302063617 3
  [(p2, 36), (p3101509, 1), (p311169259, 1)]
private def p132641544726774861726220289 := certified 132641544726774861726220289 3
  [(p2, 37), (p23, 1), (p4691887, 1), (p8943229, 1)]
private def p265283089453544225894301697 := certified 265283089453544225894301697 5
  [(p2, 38), (p3, 1), (p321698085770603, 1)]
private def p530566178907045570835120129 := certified 530566178907045570835120129 19
  [(p2, 39), (p3, 2), (p911773, 1), (p117608983, 1)]
private def p1061132357814049360228384769 := certified 1061132357814049360228384769 3
  [(p2, 40), (p10343, 1), (p93308929451, 1)]
private def p2122264715628050341945147393 := certified 2122264715628050341945147393 5
  [(p2, 41), (p3, 1), (p321698085770557, 1)]
private def p4244529431255889577657761793 := certified 4244529431255889577657761793 5
  [(p2, 42), (p3, 2), (p24391, 1), (p4396404217, 1)]
private def p8489058862511673602199257089 := certified 8489058862511673602199257089 17
  [(p2, 43), (p3, 1), (p7, 1), (p80209, 1), (p572963999, 1)]
private def p16978117725022098159189360641 := certified 16978117725022098159189360641 3
  [(p2, 46), (p5, 1), (p281, 1), (p171724956817, 1)]
private def p33956235450042050071681302529 := certified 33956235450042050071681302529 31
  [(p2, 45), (p3, 3), (p17, 1), (p19, 1), (p29453, 1), (p3757283, 1)]
private def p67912470900083959405874249729 := certified 67912470900083959405874249729 3
  [(p2, 46), (p151, 1), (p6391352697427, 1)]
private def p135824941800163415212121128961 := certified 135824941800163415212121128961 3
  [(p2, 47), (p5, 1), (p17, 1), (p37, 1), (p43, 1), (p7136423687, 1)]
private def p271649883600325423049358704641 := certified 271649883600325423049358704641 11
  [(p2, 52), (p3, 1), (p5, 1), (p821, 1), (p4897961111, 1)]
private def p543299767200593425203468435457 := certified 543299767200593425203468435457 5
  [(p2, 50), (p3, 1), (p7, 1), (p11, 1), (p2088948608899, 1)]
private def p1086599534401109163313364729857 := certified 1086599534401109163313364729857 5
  [(p2, 50), (p3, 1), (p71, 2), (p63816323303, 1)]
private def p2173199068802218326626729459713 := certified 2173199068802218326626729459713 5
  [(p2, 51), (p3, 1), (p71, 2), (p63816323303, 1)]
private def p4346398137603833170903391272961 := certified 4346398137603833170903391272961 3
  [(p2, 52), (p5, 1), (p7, 2), (p3939160233923, 1)]
private def p8692796275207161938648517050369 := certified 8692796275207161938648517050369 6
  [(p2, 53), (p7, 1), (p53, 1), (p2601332229949, 1)]
private def p17385592550414287848500015136769 := certified 17385592550414287848500015136769 7
  [(p2, 54), (p3, 1), (p3294659, 1), (p97642301, 1)]

private theorem row2_0 : 17 ≤ T 2 0 := by
  unfold T start
  rw [starts_three]
  decide

set_option maxRecDepth 20000 in
private theorem row2_20 :
    14381041 ≤ T 2 20 :=
  short_bound
    [p31, p61, p113,
     p223, p443, p883,
     p1759, p3517, p7027,
     p14051, p28099, p56197,
     p112363, p224717, p449419,
     p898823, p1797641, p3595271,
     p7190537, p14381041]
    (by decide +kernel) row2_0

set_option maxRecDepth 20000 in
private theorem row2_40 :
    15079597770577 ≤ T 2 40 :=
  short_bound
    [p28762081, p57524111, p115048217,
     p230096423, p460192829, p920385623,
     p1840771223, p3681542443, p7363084867,
     p14726169707, p29452339409, p58904678813,
     p117809357593, p235618715179, p471237430351,
     p942474860693, p1884949721339, p3769899442667,
     p7539798885293, p15079597770577]
    (by decide +kernel) row2_20

set_option maxRecDepth 20000 in
private theorem row2_60 :
    15812104311807983617 ≤ T 2 60 :=
  short_bound
    [p30159195541127, p60318391082071, p120636782164109,
     p241273564328201, p482547128656399, p965094257312753,
     p1930188514625467, p3860377029250921, p7720754058501833,
     p15441508117003601, p30883016234007169, p61766032468013953,
     p123532064936027521, p247064129872046593, p494128259744091649,
     p988256519488161793, p1976513038976247809, p3953026077952376833,
     p7906052155904524289, p15812104311807983617]
    (by decide +kernel) row2_40

set_option maxRecDepth 20000 in
private theorem row2_80 :
    16580193090849709574062081 ≤ T 2 80 :=
  short_bound
    [p31624208623615541249, p63248417247228198913, p126496834494454300673,
     p252993668988906766337, p505987337977786269697, p1011974675955556810753,
     p2023949351911080067073, p4047898703822105608193, p8095797407643900837889,
     p16191594815287717789697, p32383189630575402024961, p64766379261150602723329,
     p129532758522289394286593, p259065517044577714831361, p518131034089151671566337,
     p1036262068178275425845249, p2072524136356406970286081, p4145048272712599192207361,
     p8290096545425060945461249, p16580193090849709574062081]
    (by decide +kernel) row2_60

set_option maxRecDepth 20000 in
private theorem row2_100 :
    17385592550414287848500015136769 ≤ T 2 100 :=
  short_bound
    [p33160386181697254484606977, p66320772363387568302063617, p132641544726774861726220289,
     p265283089453544225894301697, p530566178907045570835120129, p1061132357814049360228384769,
     p2122264715628050341945147393, p4244529431255889577657761793, p8489058862511673602199257089,
     p16978117725022098159189360641, p33956235450042050071681302529, p67912470900083959405874249729,
     p135824941800163415212121128961, p271649883600325423049358704641, p543299767200593425203468435457,
     p1086599534401109163313364729857, p2173199068802218326626729459713, p4346398137603833170903391272961,
     p8692796275207161938648517050369, p17385592550414287848500015136769]
    (by decide +kernel) row2_80

set_option maxRecDepth 20000 in
private theorem row2_125 :
    583363683012116752537458620358803324929 ≤ T 2 125 :=
  long_bound (j := 54)
    [(965094257311049, 3), (965094257311048, 3), (965094257311038, 5),
     (965094257311003, 3), (965094257310981, 17), (965094257310957, 5),
     (965094257310945, 7), (965094257310943, 3), (965094257310920, 3),
     (965094257310838, 3), (965094257310821, 3), (965094257310790, 3),
     (965094257310786, 7), (965094257310775, 3), (965094257310666, 5),
     (965094257310657, 11), (965094257310620, 3), (965094257310540, 11),
     (965094257310476, 3), (965094257310457, 3), (965094257310456, 17),
     (965094257310433, 3), (965094257310378, 5), (965094257310363, 5),
     (965094257310306, 11)]
    (by decide +kernel) row2_100

set_option maxRecDepth 20000 in
private theorem row2_150 :
    19574437032881392862845299877932153188764352513 ≤ T 2 150 :=
  long_bound (j := 79)
    [(965094257310298, 3), (965094257310293, 3), (965094257310264, 5),
     (965094257310260, 3), (965094257310148, 3), (965094257310143, 3),
     (965094257310124, 3), (965094257310114, 5), (965094257309986, 3),
     (965094257309924, 3), (965094257309917, 3), (965094257309912, 3),
     (965094257309890, 3), (965094257309886, 5), (965094257309874, 5),
     (965094257309834, 3), (965094257309697, 5), (965094257309615, 3),
     (965094257309608, 3), (965094257309592, 5), (965094257309530, 3),
     (965094257309510, 3), (965094257309502, 7), (965094257309441, 3),
     (965094257309407, 3)]
    (by decide +kernel) row2_125

set_option maxRecDepth 20000 in
private theorem row2_175 :
    656809116357038099332100771390750079261574650031767553 ≤ T 2 175 :=
  long_bound (j := 104)
    [(965094257309208, 5), (965094257309194, 3), (965094257309175, 11),
     (965094257308900, 3), (965094257308880, 3), (965094257308839, 5),
     (965094257308746, 7), (965094257308677, 5), (965094257308488, 5),
     (965094257308378, 3), (965094257308290, 11), (965094257308248, 7),
     (965094257308245, 23), (965094257308173, 5), (965094257308139, 3),
     (965094257308021, 3), (965094257307980, 3), (965094257307957, 11),
     (965094257307944, 3), (965094257307940, 3), (965094257307909, 7),
     (965094257307885, 7), (965094257307851, 3), (965094257307846, 5),
     (965094257307846, 5)]
    (by decide +kernel) row2_150

set_option maxRecDepth 20000 in
private theorem row2_200 :
    22038856831740624156858123426893470080693680357510183838023681 ≤ T 2 200 :=
  long_bound (j := 129)
    [(965094257307829, 3), (965094257307819, 5), (965094257307817, 3),
     (965094257307735, 7), (965094257307588, 5), (965094257307405, 11),
     (965094257307352, 3), (965094257307335, 3), (965094257307054, 5),
     (965094257307011, 3), (965094257306955, 11), (965094257306814, 7),
     (965094257306533, 3), (965094257306459, 3), (965094257306455, 3),
     (965094257306366, 3), (965094257306335, 3), (965094257306334, 5),
     (965094257306320, 3), (965094257306264, 3), (965094257306242, 3),
     (965094257306111, 3), (965094257306091, 5), (965094257306090, 3),
     (965094257306020, 3)]
    (by decide +kernel) row2_175

set_option maxRecDepth 20000 in
private theorem row2_225 :
    739501322916453699252836978602493366721110547514961444671685256019969 ≤ T 2 225 :=
  long_bound (j := 154)
    [(965094257305877, 3), (965094257305860, 13), (965094257305838, 3),
     (965094257305803, 5), (965094257305679, 3), (965094257305653, 7),
     (965094257305614, 23), (965094257305605, 23), (965094257305515, 7),
     (965094257305297, 3), (965094257305173, 5), (965094257305150, 3),
     (965094257304989, 3), (965094257304975, 11), (965094257304765, 13),
     (965094257304709, 3), (965094257304702, 5), (965094257304645, 7),
     (965094257304551, 3), (965094257304549, 5), (965094257304510, 13),
     (965094257304145, 3), (965094257304045, 29), (965094257303878, 3),
     (965094257303511, 13)]
    (by decide +kernel) row2_200

set_option maxRecDepth 20000 in
private theorem row2_250 :
    24813546853670078159143064808325291330269731412514588591133006739355484553217 ≤ T 2 250 :=
  long_bound (j := 179)
    [(965094257303506, 3), (965094257303441, 3), (965094257303364, 5),
     (965094257303264, 3), (965094257303142, 5), (965094257302961, 3),
     (965094257302873, 3), (965094257302865, 3), (965094257302821, 5),
     (965094257302788, 5), (965094257302594, 3), (965094257302505, 3),
     (965094257302441, 3), (965094257302401, 5), (965094257302323, 5),
     (965094257302317, 5), (965094257302197, 5), (965094257302185, 7),
     (965094257302177, 3), (965094257302175, 3), (965094257302171, 3),
     (965094257302080, 13), (965094257302074, 5), (965094257302055, 3),
     (965094257301951, 5)]
    (by decide +kernel) row2_225

set_option maxRecDepth 20000 in
private theorem row2_275 :
    832604470578806163434264570450139266689266822379933949014617729675162968821931704321 ≤ T 2 275 :=
  long_bound (j := 204)
    [(965094257301938, 3), (965094257301930, 11), (965094257301930, 11),
     (965094257301903, 7), (965094257301815, 3), (965094257301738, 5),
     (965094257301666, 7), (965094257301658, 3), (965094257301539, 3),
     (965094257301505, 3), (965094257301374, 3), (965094257301331, 3),
     (965094257301308, 3), (965094257301282, 7), (965094257301149, 3),
     (965094257301148, 3), (965094257301120, 13), (965094257300982, 7),
     (965094257300915, 3), (965094257300688, 7), (965094257300664, 17),
     (965094257300475, 7), (965094257300466, 11), (965094257300377, 3),
     (965094257300235, 7)]
    (by decide +kernel) row2_250

set_option maxRecDepth 20000 in
private theorem row2_300 :
    27937570090844405324204010045412214002317005051550270080875738737004600840427603611311144961 ≤ T 2 300 :=
  long_bound (j := 229)
    [(965094257300214, 5), (965094257300157, 5), (965094257300118, 7),
     (965094257299934, 3), (965094257299890, 7), (965094257299776, 7),
     (965094257299740, 7), (965094257299221, 5), (965094257299045, 3),
     (965094257299025, 3), (965094257298867, 5), (965094257298731, 3),
     (965094257298654, 5), (965094257298539, 3), (965094257298511, 3),
     (965094257298390, 11), (965094257298162, 7), (965094257297946, 7),
     (965094257297932, 3), (965094257297879, 3), (965094257297707, 3),
     (965094257297424, 5), (965094257297203, 3), (965094257297198, 3),
     (965094257297190, 11)]
    (by decide +kernel) row2_275

set_option maxRecDepth 20000 in
private theorem row2_325 :
    937429295856272348510995771023284756100716153284127506265152927892769085033241567195699345778278401 ≤ T 2 325 :=
  long_bound (j := 254)
    [(965094257297096, 3), (965094257297002, 3), (965094257296988, 3),
     (965094257296543, 3), (965094257296496, 3), (965094257296428, 11),
     (965094257296281, 5), (965094257296257, 17), (965094257296124, 3),
     (965094257296020, 7), (965094257295971, 3), (965094257295954, 5),
     (965094257295932, 3), (965094257295735, 11), (965094257295455, 3),
     (965094257295435, 13), (965094257295336, 11), (965094257295336, 5),
     (965094257295234, 13), (965094257295208, 3), (965094257295207, 5),
     (965094257295088, 3), (965094257295053, 3), (965094257295024, 5),
     (965094257294925, 7)]
    (by decide +kernel) row2_300

set_option maxRecDepth 20000 in
private theorem row2_350 :
    31454907562530247892410363660815131650802260331785444829009135056891678170195271747218023286435471717040129 ≤ T 2 350 :=
  long_bound (j := 279)
    [(965094257294878, 3), (965094257294805, 7), (965094257294622, 11),
     (965094257294606, 3), (965094257294490, 7), (965094257294456, 3),
     (965094257294323, 3), (965094257294195, 3), (965094257293878, 7),
     (965094257293524, 7), (965094257293503, 5), (965094257293316, 3),
     (965094257293303, 3), (965094257293289, 3), (965094257293092, 17),
     (965094257292927, 5), (965094257292910, 3), (965094257292888, 5),
     (965094257292844, 3), (965094257292759, 5), (965094257292631, 3),
     (965094257292449, 3), (965094257292354, 5), (965094257292285, 19),
     (965094257292258, 7)]
    (by decide +kernel) row2_325

set_option maxRecDepth 20000 in
private theorem row2_375 :
    1055451556869577208271249455263596232101990497093388562434171363607039380206364355561376987194526138000076458426369 ≤ T 2 375 :=
  long_bound (j := 304)
    [(965094257292236, 3), (965094257292225, 7), (965094257292164, 3),
     (965094257292096, 5), (965094257291990, 3), (965094257291932, 3),
     (965094257291889, 5), (965094257291805, 7), (965094257291763, 5),
     (965094257291698, 3), (965094257291637, 5), (965094257291568, 11),
     (965094257291223, 5), (965094257290867, 3), (965094257290842, 5),
     (965094257290513, 3), (965094257290325, 3), (965094257290095, 7),
     (965094257290004, 3), (965094257289817, 3), (965094257289705, 11),
     (965094257289625, 3), (965094257289444, 5), (965094257289141, 5),
     (965094257288939, 3)]
    (by decide +kernel) row2_350

set_option maxRecDepth 20000 in
private theorem row2_400 :
    35415077494153668232519615878452374006728080176193825731785165870644110729372701306476765518643721413407314264939141529601 ≤ T 2 400 :=
  long_bound (j := 329)
    [(965094257288844, 5), (965094257288811, 7), (965094257288668, 3),
     (965094257288415, 7), (965094257288194, 3), (965094257288039, 3),
     (965094257287788, 7), (965094257287745, 3), (965094257287465, 3),
     (965094257287304, 3), (965094257287267, 3), (965094257287238, 3),
     (965094257287164, 5), (965094257286956, 3), (965094257286732, 5),
     (965094257286555, 7), (965094257286387, 11), (965094257286314, 3),
     (965094257286238, 3), (965094257285958, 5), (965094257285913, 5),
     (965094257285721, 13), (965094257285715, 11), (965094257285703, 5),
     (965094257285650, 3)]
    (by decide +kernel) row2_375

set_option maxRecDepth 20000 in
private theorem row2_425 :
    1188332809547519851880390435780407778035151200709463738531969630954676145252253088091638158510325435651510167247944852878267514881 ≤ T 2 425 :=
  long_bound (j := 354)
    [(965094257285570, 3), (965094257285565, 7), (965094257285538, 5),
     (965094257285500, 3), (965094257285040, 7), (965094257284998, 11),
     (965094257284989, 7), (965094257284720, 3), (965094257284314, 5),
     (965094257284248, 19), (965094257284164, 17), (965094257284159, 3),
     (965094257284080, 17), (965094257284051, 3), (965094257283909, 7),
     (965094257283813, 5), (965094257283806, 3), (965094257283642, 5),
     (965094257283296, 3), (965094257282922, 7), (965094257282825, 3),
     (965094257282580, 13), (965094257282423, 3), (965094257282197, 3),
     (965094257281760, 3)]
    (by decide +kernel) row2_400

set_option maxRecDepth 20000 in
private theorem row2_450 :
    39873832451193210205085668615812847399799733619359873293467961103408105361875316882240302364898927880759683038517858040143607979803934721 ≤ T 2 450 :=
  long_bound (j := 379)
    [(965094257281665, 11), (965094257281583, 3), (965094257281573, 3),
     (965094257281211, 3), (965094257281138, 3), (965094257280923, 3),
     (965094257280873, 5), (965094257280611, 3), (965094257280328, 3),
     (965094257280299, 3), (965094257280109, 3), (965094257279909, 3),
     (965094257279806, 3), (965094257279804, 3), (965094257279709, 5),
     (965094257279366, 3), (965094257279272, 3), (965094257279268, 5),
     (965094257279254, 3), (965094257279187, 5), (965094257279007, 5),
     (965094257278836, 5), (965094257278705, 3), (965094257278421, 3),
     (965094257278420, 3)]
    (by decide +kernel) row2_425

set_option maxRecDepth 30000 in
private theorem row2_475 : 1976513038906199343*2^418+1 ≤ T 2 475 :=
  long_bound (j := 393)
    [(1976513038906204147,3),(1976513038906204049,3),(1976513038906203226,3),(1976513038906202924,3),
     (1976513038906202835,7),(1976513038906202732,3),(1976513038906202731,3),(1976513038906202486,3),
     (1976513038906202452,3),(1976513038906202237,3),(1976513038906202136,5),(1976513038906201719,13),
     (1976513038906201665,7),(1976513038906201569,5),(1976513038906201287,5),(1976513038906201028,3),
     (1976513038906200979,3),(1976513038906200684,5),(1976513038906200342,5),(1976513038906200026,3),
     (1976513038906200013,3),(1976513038906199759,3),(1976513038906199620,3),(1976513038906199553,5),
     (1976513038906199343,5)]
    (by decide +kernel) row2_450

set_option maxRecDepth 30000 in
private theorem row2_500 : 1976513038906194656*2^443+1 ≤ T 2 500 :=
  long_bound (j := 418)
    [(1976513038906199336,3),(1976513038906199211,5),(1976513038906199201,3),(1976513038906199158,3),
     (1976513038906199136,11),(1976513038906198962,5),(1976513038906198766,3),(1976513038906198719,5),
     (1976513038906198701,7),(1976513038906198276,3),(1976513038906197978,5),(1976513038906197804,5),
     (1976513038906197737,3),(1976513038906197337,3),(1976513038906196928,5),(1976513038906196557,3),
     (1976513038906196492,3),(1976513038906196296,3),(1976513038906196153,3),(1976513038906196110,3),
     (1976513038906196016,7),(1976513038906195903,3),(1976513038906195511,3),(1976513038906194795,7),
     (1976513038906194656,3)]
    (by decide +kernel) row2_475

set_option maxRecDepth 30000 in
private theorem row2_525 : 1976513038906189602*2^468+1 ≤ T 2 525 :=
  long_bound (j := 443)
    [(1976513038906194481,3),(1976513038906194464,3),(1976513038906193764,3),(1976513038906193475,7),
     (1976513038906193338,3),(1976513038906193234,3),(1976513038906193232,7),(1976513038906192842,5),
     (1976513038906192450,3),(1976513038906192158,5),(1976513038906192135,3),(1976513038906191759,5),
     (1976513038906191606,5),(1976513038906191485,3),(1976513038906191337,3),(1976513038906191191,3),
     (1976513038906191148,3),(1976513038906190883,5),(1976513038906190653,3),(1976513038906190639,3),
     (1976513038906190536,3),(1976513038906189904,3),(1976513038906189803,5),(1976513038906189686,11),
     (1976513038906189602,5)]
    (by decide +kernel) row2_500

set_option maxRecDepth 30000 in
private theorem row2_550 : 1976513038906185348*2^493+1 ≤ T 2 550 :=
  long_bound (j := 468)
    [(1976513038906189488,5),(1976513038906189477,3),(1976513038906189379,3),(1976513038906189063,3),
     (1976513038906189023,5),(1976513038906189012,3),(1976513038906188969,5),(1976513038906188765,7),
     (1976513038906188758,3),(1976513038906188733,3),(1976513038906188530,3),(1976513038906188363,11),
     (1976513038906187994,7),(1976513038906187805,13),(1976513038906187765,3),(1976513038906187728,3),
     (1976513038906187721,5),(1976513038906186879,3),(1976513038906186856,3),(1976513038906186756,3),
     (1976513038906186385,3),(1976513038906186327,3),(1976513038906185977,3),(1976513038906185846,5),
     (1976513038906185348,5)]
    (by decide +kernel) row2_525

set_option maxRecDepth 30000 in
private theorem row2_575 : 1976513038906180299*2^518+1 ≤ T 2 575 :=
  long_bound (j := 493)
    [(1976513038906184688,5),(1976513038906184381,3),(1976513038906184293,3),(1976513038906183691,3),
     (1976513038906183533,5),(1976513038906183449,5),(1976513038906183393,3),(1976513038906183388,3),
     (1976513038906183303,3),(1976513038906183277,3),(1976513038906183255,3),(1976513038906182698,3),
     (1976513038906182297,7),(1976513038906182257,3),(1976513038906182151,3),(1976513038906181946,5),
     (1976513038906181925,7),(1976513038906181690,3),(1976513038906181400,19),(1976513038906181199,7),
     (1976513038906181014,3),(1976513038906180865,3),(1976513038906180786,3),(1976513038906180581,5),
     (1976513038906180299,5)]
    (by decide +kernel) row2_550

set_option maxRecDepth 30000 in
private theorem row2_600 : 1976513038906174074*2^543+1 ≤ T 2 600 :=
  long_bound (j := 518)
    [(1976513038906179944,3),(1976513038906179891,5),(1976513038906179704,3),(1976513038906179484,3),
     (1976513038906179425,3),(1976513038906178677,3),(1976513038906178580,11),(1976513038906178112,13),
     (1976513038906178052,5),(1976513038906177725,7),(1976513038906177244,3),(1976513038906176894,5),
     (1976513038906176852,5),(1976513038906176657,5),(1976513038906176620,3),(1976513038906176555,11),
     (1976513038906176399,5),(1976513038906176228,7),(1976513038906176183,5),(1976513038906175560,3),
     (1976513038906175382,5),(1976513038906174528,3),(1976513038906174326,5),(1976513038906174159,3),
     (1976513038906174074,5)]
    (by decide +kernel) row2_575

set_option maxRecDepth 30000 in
private theorem row2_625 : 1976513038906169143*2^568+1 ≤ T 2 625 :=
  long_bound (j := 543)
    [(1976513038906174047,5),(1976513038906173711,5),(1976513038906173504,5),(1976513038906173102,5),
     (1976513038906173028,3),(1976513038906172861,3),(1976513038906172397,7),(1976513038906172291,3),
     (1976513038906172277,5),(1976513038906172186,3),(1976513038906172137,3),(1976513038906171889,3),
     (1976513038906171866,5),(1976513038906171829,3),(1976513038906171173,5),(1976513038906171047,5),
     (1976513038906170363,7),(1976513038906170359,3),(1976513038906170220,3),(1976513038906170200,3),
     (1976513038906169598,7),(1976513038906169520,7),(1976513038906169449,3),(1976513038906169295,11),
     (1976513038906169143,3)]
    (by decide +kernel) row2_600

set_option maxRecDepth 30000 in
private theorem row2_650 : 1976513038906162766*2^593+1 ≤ T 2 650 :=
  long_bound (j := 568)
    [(1976513038906168823,3),(1976513038906168743,5),(1976513038906168391,3),(1976513038906167426,5),
     (1976513038906167368,3),(1976513038906167334,3),(1976513038906167080,3),(1976513038906166883,11),
     (1976513038906166466,5),(1976513038906166158,3),(1976513038906165764,5),(1976513038906165258,3),
     (1976513038906165088,3),(1976513038906164603,5),(1976513038906164569,3),(1976513038906164562,3),
     (1976513038906164501,5),(1976513038906164459,5),(1976513038906164299,3),(1976513038906164232,3),
     (1976513038906164168,5),(1976513038906163863,3),(1976513038906163825,3),(1976513038906162888,3),
     (1976513038906162766,3)]
    (by decide +kernel) row2_625

set_option maxRecDepth 30000 in
private theorem row2_675 : 1976513038906157985*2^618+1 ≤ T 2 675 :=
  long_bound (j := 593)
    [(1976513038906162510,3),(1976513038906162422,5),(1976513038906161886,3),(1976513038906161728,3),
     (1976513038906161600,11),(1976513038906161284,3),(1976513038906161268,3),(1976513038906161120,7),
     (1976513038906161039,5),(1976513038906160471,3),(1976513038906160050,3),(1976513038906159971,5),
     (1976513038906159962,7),(1976513038906159545,7),(1976513038906159482,5),(1976513038906159451,3),
     (1976513038906159234,3),(1976513038906159112,3),(1976513038906158855,7),(1976513038906158774,19),
     (1976513038906158417,17),(1976513038906158350,3),(1976513038906158073,3),(1976513038906158035,3),
     (1976513038906157985,7)]
    (by decide +kernel) row2_650

set_option maxRecDepth 30000 in
private theorem row2_700 : 1976513038906151520*2^643+1 ≤ T 2 700 :=
  long_bound (j := 618)
    [(1976513038906157966,3),(1976513038906157865,7),(1976513038906157550,13),(1976513038906157442,13),
     (1976513038906157369,3),(1976513038906156377,5),(1976513038906156028,3),(1976513038906155900,7),
     (1976513038906155626,3),(1976513038906155535,3),(1976513038906155425,3),(1976513038906155339,5),
     (1976513038906155246,13),(1976513038906154821,3),(1976513038906154199,13),(1976513038906153155,7),
     (1976513038906153115,3),(1976513038906152961,3),(1976513038906152923,3),(1976513038906152342,7),
     (1976513038906152191,3),(1976513038906152100,3),(1976513038906151921,3),(1976513038906151772,7),
     (1976513038906151520,11)]
    (by decide +kernel) row2_675

set_option maxRecDepth 30000 in
private theorem row2_725 : 1976513038906143586*2^668+1 ≤ T 2 725 :=
  long_bound (j := 643)
    [(1976513038906151337,5),(1976513038906150209,17),(1976513038906150158,5),(1976513038906149614,3),
     (1976513038906149445,3),(1976513038906149281,3),(1976513038906149199,3),(1976513038906149146,3),
     (1976513038906149013,3),(1976513038906148844,7),(1976513038906148100,13),(1976513038906147964,3),
     (1976513038906147932,5),(1976513038906146885,7),(1976513038906146804,5),(1976513038906145937,5),
     (1976513038906145658,7),(1976513038906145424,7),(1976513038906145347,3),(1976513038906145034,5),
     (1976513038906144998,13),(1976513038906144826,3),(1976513038906144392,11),(1976513038906143707,3),
     (1976513038906143586,3)]
    (by decide +kernel) row2_700

set_option maxRecDepth 30000 in
private theorem row2_750 : 1976513038906138329*2^693+1 ≤ T 2 750 :=
  long_bound (j := 668)
    [(1976513038906143563,3),(1976513038906143439,3),(1976513038906143005,3),(1976513038906142940,11),
     (1976513038906142916,5),(1976513038906142713,3),(1976513038906142409,5),(1976513038906142368,3),
     (1976513038906142103,5),(1976513038906141372,3),(1976513038906141161,7),(1976513038906141081,3),
     (1976513038906139991,5),(1976513038906139950,3),(1976513038906139852,3),(1976513038906139623,3),
     (1976513038906139600,3),(1976513038906139472,7),(1976513038906138895,3),(1976513038906138846,3),
     (1976513038906138728,5),(1976513038906138555,3),(1976513038906138479,5),(1976513038906138393,3),
     (1976513038906138329,7)]
    (by decide +kernel) row2_725

set_option maxRecDepth 30000 in
private theorem row2_775 : 1976513038906132054*2^718+1 ≤ T 2 775 :=
  long_bound (j := 693)
    [(1976513038906137843,5),(1976513038906137710,3),(1976513038906137492,5),(1976513038906137234,7),
     (1976513038906136863,3),(1976513038906136742,5),(1976513038906136626,3),(1976513038906136544,23),
     (1976513038906136515,3),(1976513038906136490,13),(1976513038906136200,3),(1976513038906135941,5),
     (1976513038906135897,3),(1976513038906135340,3),(1976513038906135177,3),(1976513038906135115,3),
     (1976513038906134613,3),(1976513038906134570,7),(1976513038906134541,3),(1976513038906134345,7),
     (1976513038906134094,3),(1976513038906132592,3),(1976513038906132402,3),(1976513038906132128,5),
     (1976513038906132054,3)]
    (by decide +kernel) row2_750

set_option maxRecDepth 30000 in
private theorem row2_800 : 1976513038906125629*2^743+1 ≤ T 2 800 :=
  long_bound (j := 718)
    [(1976513038906132002,5),(1976513038906131187,3),(1976513038906131039,7),(1976513038906130823,5),
     (1976513038906130771,3),(1976513038906130325,7),(1976513038906130321,3),(1976513038906130142,7),
     (1976513038906130022,5),(1976513038906129921,3),(1976513038906129598,3),(1976513038906129474,3),
     (1976513038906129286,3),(1976513038906129096,3),(1976513038906128548,3),(1976513038906128048,5),
     (1976513038906127792,3),(1976513038906127688,7),(1976513038906127519,3),(1976513038906127184,5),
     (1976513038906126872,5),(1976513038906126842,5),(1976513038906125801,5),(1976513038906125747,7),
     (1976513038906125629,3)]
    (by decide +kernel) row2_775

set_option maxRecDepth 30000 in
private theorem row2_825 : 1976513038906118461*2^768+1 ≤ T 2 825 :=
  long_bound (j := 743)
    [(1976513038906125553,3),(1976513038906124814,19),(1976513038906124737,3),(1976513038906124372,3),
     (1976513038906124256,5),(1976513038906124243,3),(1976513038906123965,7),(1976513038906123925,3),
     (1976513038906123846,3),(1976513038906122990,11),(1976513038906122963,5),(1976513038906122594,5),
     (1976513038906122276,5),(1976513038906122219,7),(1976513038906121379,5),(1976513038906121327,3),
     (1976513038906120701,5),(1976513038906120094,3),(1976513038906120069,3),(1976513038906119950,3),
     (1976513038906119718,3),(1976513038906119494,3),(1976513038906119072,7),(1976513038906118622,5),
     (1976513038906118461,3)]
    (by decide +kernel) row2_800

set_option maxRecDepth 30000 in
private theorem row2_850 : 1976513038906112903*2^793+1 ≤ T 2 850 :=
  long_bound (j := 768)
    [(1976513038906118123,3),(1976513038906117849,3),(1976513038906117836,7),(1976513038906117723,3),
     (1976513038906116851,3),(1976513038906116750,7),(1976513038906116684,5),(1976513038906116283,3),
     (1976513038906116270,13),(1976513038906116127,3),(1976513038906116024,5),(1976513038906116007,3),
     (1976513038906115988,5),(1976513038906115770,3),(1976513038906115696,3),(1976513038906115637,5),
     (1976513038906115549,3),(1976513038906114447,3),(1976513038906114434,5),(1976513038906114171,3),
     (1976513038906113786,5),(1976513038906113612,7),(1976513038906113197,3),(1976513038906112998,3),
     (1976513038906112903,3)]
    (by decide +kernel) row2_825

set_option maxRecDepth 30000 in
private theorem row2_875 : 1976513038906104628*2^818+1 ≤ T 2 875 :=
  long_bound (j := 793)
    [(1976513038906112088,5),(1976513038906111485,11),(1976513038906111188,13),(1976513038906111050,11),
     (1976513038906108957,3),(1976513038906108665,17),(1976513038906108633,3),(1976513038906108176,5),
     (1976513038906107619,3),(1976513038906107374,3),(1976513038906107235,3),(1976513038906106714,3),
     (1976513038906106310,7),(1976513038906106222,3),(1976513038906106182,3),(1976513038906105641,5),
     (1976513038906105470,11),(1976513038906105296,7),(1976513038906105192,3),(1976513038906105004,3),
     (1976513038906104999,5),(1976513038906104875,3),(1976513038906104798,19),(1976513038906104683,3),
     (1976513038906104628,3)]
    (by decide +kernel) row2_850

set_option maxRecDepth 30000 in
private theorem row2_900 : 1976513038906098617*2^843+1 ≤ T 2 900 :=
  long_bound (j := 818)
    [(1976513038906104416,3),(1976513038906104010,3),(1976513038906103655,37),(1976513038906103559,5),
     (1976513038906103525,3),(1976513038906103428,3),(1976513038906103016,5),(1976513038906102908,5),
     (1976513038906102787,3),(1976513038906102182,5),(1976513038906102163,3),(1976513038906101949,3),
     (1976513038906101915,7),(1976513038906101513,7),(1976513038906101234,13),(1976513038906101033,5),
     (1976513038906100835,13),(1976513038906100628,7),(1976513038906100606,3),(1976513038906099749,5),
     (1976513038906099535,3),(1976513038906099270,3),(1976513038906099016,3),(1976513038906098688,3),
     (1976513038906098617,3)]
    (by decide +kernel) row2_875

set_option maxRecDepth 30000 in
private theorem row2_925 : 1976513038906090746*2^868+1 ≤ T 2 925 :=
  long_bound (j := 843)
    [(1976513038906097515,3),(1976513038906097433,5),(1976513038906097323,3),(1976513038906096545,7),
     (1976513038906096407,5),(1976513038906096230,11),(1976513038906095709,3),(1976513038906094814,5),
     (1976513038906094382,5),(1976513038906094256,5),(1976513038906094227,3),(1976513038906094192,3),
     (1976513038906094073,17),(1976513038906093653,5),(1976513038906093543,3),(1976513038906093484,3),
     (1976513038906093200,11),(1976513038906092596,3),(1976513038906091985,23),(1976513038906091732,3),
     (1976513038906091535,13),(1976513038906091331,5),(1976513038906091133,5),(1976513038906091087,3),
     (1976513038906090746,5)]
    (by decide +kernel) row2_900

set_option maxRecDepth 30000 in
private theorem row2_950 : 1976513038906082540*2^893+1 ≤ T 2 950 :=
  long_bound (j := 868)
    [(1976513038906090649,3),(1976513038906088727,7),(1976513038906088282,3),(1976513038906088083,3),
     (1976513038906087769,3),(1976513038906087710,13),(1976513038906087656,23),(1976513038906087588,3),
     (1976513038906087304,3),(1976513038906087023,5),(1976513038906086084,5),(1976513038906085908,3),
     (1976513038906085744,3),(1976513038906084945,3),(1976513038906084679,3),(1976513038906084447,3),
     (1976513038906084193,3),(1976513038906084044,5),(1976513038906084031,3),(1976513038906083757,3),
     (1976513038906083155,3),(1976513038906083058,3),(1976513038906082832,5),(1976513038906082805,7),
     (1976513038906082540,3)]
    (by decide +kernel) row2_925

set_option maxRecDepth 30000 in
private theorem row2_975 : 1976513038906072767*2^918+1 ≤ T 2 975 :=
  long_bound (j := 893)
    [(1976513038906082497,3),(1976513038906082115,11),(1976513038906081810,3),(1976513038906081284,11),
     (1976513038906080178,3),(1976513038906079775,7),(1976513038906078810,3),(1976513038906078785,17),
     (1976513038906078584,5),(1976513038906078431,13),(1976513038906078113,11),(1976513038906077935,3),
     (1976513038906077768,5),(1976513038906077420,11),(1976513038906077168,11),(1976513038906075925,3),
     (1976513038906075737,11),(1976513038906075470,7),(1976513038906075218,11),(1976513038906074594,7),
     (1976513038906074544,3),(1976513038906073817,5),(1976513038906073805,11),(1976513038906072925,3),
     (1976513038906072767,7)]
    (by decide +kernel) row2_950

set_option maxRecDepth 30000 in
private theorem row2_1000 : 1976513038906064840*2^943+1 ≤ T 2 1000 :=
  long_bound (j := 918)
    [(1976513038906072385,3),(1976513038906072122,5),(1976513038906071633,5),(1976513038906071544,3),
     (1976513038906070696,3),(1976513038906069906,3),(1976513038906069586,3),(1976513038906069104,5),
     (1976513038906068902,3),(1976513038906068033,17),(1976513038906067855,3),(1976513038906067568,5),
     (1976513038906067555,3),(1976513038906067493,11),(1976513038906066944,11),(1976513038906066534,3),
     (1976513038906066214,3),(1976513038906066056,5),(1976513038906066038,5),(1976513038906065625,3),
     (1976513038906065327,5),(1976513038906065301,3),(1976513038906065113,3),(1976513038906064955,7),
     (1976513038906064840,3)]
    (by decide +kernel) row2_975

set_option maxRecDepth 30000 in
private theorem row2_1025 : 1976513038906055670*2^968+1 ≤ T 2 1025 :=
  long_bound (j := 943)
    [(1976513038906064590,3),(1976513038906064514,7),(1976513038906064413,3),(1976513038906063757,3),
     (1976513038906063596,5),(1976513038906063026,5),(1976513038906063000,3),(1976513038906062944,3),
     (1976513038906062678,11),(1976513038906062350,3),(1976513038906062300,13),(1976513038906060527,5),
     (1976513038906060362,5),(1976513038906059963,5),(1976513038906059750,17),(1976513038906059455,3),
     (1976513038906059045,11),(1976513038906058241,5),(1976513038906057810,3),(1976513038906057451,3),
     (1976513038906056622,3),(1976513038906056590,3),(1976513038906056534,5),(1976513038906056420,13),
     (1976513038906055670,11)]
    (by decide +kernel) row2_1000

set_option maxRecDepth 30000 in
private theorem row2_1050 : 1976513038906045509*2^993+1 ≤ T 2 1050 :=
  long_bound (j := 968)
    [(1976513038906055339,3),(1976513038906055202,13),(1976513038906055054,3),(1976513038906054372,3),
     (1976513038906053950,3),(1976513038906053558,5),(1976513038906053272,3),(1976513038906052311,3),
     (1976513038906051991,3),(1976513038906051627,3),(1976513038906051550,3),(1976513038906050750,11),
     (1976513038906050393,5),(1976513038906049712,13),(1976513038906049246,3),(1976513038906049038,3),
     (1976513038906049015,3),(1976513038906048765,3),(1976513038906048310,3),(1976513038906048123,3),
     (1976513038906047650,3),(1976513038906047583,3),(1976513038906046807,3),(1976513038906045558,3),
     (1976513038906045509,7)]
    (by decide +kernel) row2_1025

set_option maxRecDepth 30000 in
private theorem row2_1075 : 1976513038906037919*2^1018+1 ≤ T 2 1075 :=
  long_bound (j := 993)
    [(1976513038906045474,3),(1976513038906045380,11),(1976513038906045246,3),(1976513038906045235,3),
     (1976513038906045018,3),(1976513038906044557,3),(1976513038906044507,5),(1976513038906044389,3),
     (1976513038906044102,7),(1976513038906043051,3),(1976513038906042770,11),(1976513038906041746,3),
     (1976513038906041687,7),(1976513038906041444,5),(1976513038906041441,5),(1976513038906041299,3),
     (1976513038906041037,3),(1976513038906040765,3),(1976513038906040497,3),(1976513038906040226,5),
     (1976513038906040169,5),(1976513038906038324,5),(1976513038906037986,3),(1976513038906037951,3),
     (1976513038906037919,5)]
    (by decide +kernel) row2_1050

set_option maxRecDepth 30000 in
private theorem row2_1100 : 1976513038906031202*2^1043+1 ≤ T 2 1100 :=
  long_bound (j := 1018)
    [(1976513038906037780,3),(1976513038906037580,7),(1976513038906037429,3),(1976513038906037230,3),
     (1976513038906037175,7),(1976513038906036717,3),(1976513038906035335,3),(1976513038906034374,3),
     (1976513038906034265,19),(1976513038906034055,11),(1976513038906033638,5),(1976513038906033030,3),
     (1976513038906033025,3),(1976513038906032916,3),(1976513038906032330,13),(1976513038906032108,5),
     (1976513038906032020,3),(1976513038906031827,3),(1976513038906031604,31),(1976513038906031532,7),
     (1976513038906031480,3),(1976513038906031412,5),(1976513038906031354,3),(1976513038906031218,3),
     (1976513038906031202,5)]
    (by decide +kernel) row2_1075

set_option maxRecDepth 30000 in
private theorem row2_1125 : 1976513038906022086*2^1068+1 ≤ T 2 1125 :=
  long_bound (j := 1043)
    [(1976513038906030761,5),(1976513038906030664,3),(1976513038906030128,5),(1976513038906029989,3),
     (1976513038906029408,7),(1976513038906029140,3),(1976513038906029048,5),(1976513038906029027,5),
     (1976513038906028947,3),(1976513038906028621,3),(1976513038906028553,5),(1976513038906028499,5),
     (1976513038906028235,7),(1976513038906028190,7),(1976513038906028137,3),(1976513038906027871,3),
     (1976513038906027627,3),(1976513038906027166,3),(1976513038906026720,13),(1976513038906026612,5),
     (1976513038906025592,5),(1976513038906023425,3),(1976513038906022874,5),(1976513038906022417,3),
     (1976513038906022086,3)]
    (by decide +kernel) row2_1100

set_option maxRecDepth 30000 in
private theorem row2_1150 : 1976513038906013648*2^1093+1 ≤ T 2 1150 :=
  long_bound (j := 1068)
    [(1976513038906021931,3),(1976513038906021335,11),(1976513038906021254,5),(1976513038906021156,3),
     (1976513038906020783,5),(1976513038906020585,7),(1976513038906020537,5),(1976513038906020492,5),
     (1976513038906019624,3),(1976513038906019553,5),(1976513038906019427,5),(1976513038906018336,3),
     (1976513038906018241,3),(1976513038906017273,5),(1976513038906016936,3),(1976513038906016520,11),
     (1976513038906016478,5),(1976513038906016212,3),(1976513038906015692,5),(1976513038906015645,3),
     (1976513038906015356,5),(1976513038906014519,5),(1976513038906014329,3),(1976513038906014030,7),
     (1976513038906013648,3)]
    (by decide +kernel) row2_1125

set_option maxRecDepth 30000 in
private theorem row2_1175 : 1976513038906003074*2^1118+1 ≤ T 2 1175 :=
  long_bound (j := 1093)
    [(1976513038906013239,3),(1976513038906012049,3),(1976513038906011802,3),(1976513038906011558,5),
     (1976513038906011474,5),(1976513038906011047,3),(1976513038906010826,5),(1976513038906010738,3),
     (1976513038906009618,3),(1976513038906009281,11),(1976513038906009231,3),(1976513038906009031,3),
     (1976513038906008445,3),(1976513038906008326,3),(1976513038906008072,5),(1976513038906007064,7),
     (1976513038906006827,7),(1976513038906006805,3),(1976513038906006665,7),(1976513038906006356,5),
     (1976513038906005763,3),(1976513038906005510,7),(1976513038906003690,3),(1976513038906003499,3),
     (1976513038906003074,5)]
    (by decide +kernel) row2_1150

set_option maxRecDepth 30000 in
private theorem row2_1200 : 1976513038905989804*2^1143+1 ≤ T 2 1200 :=
  long_bound (j := 1118)
    [(1976513038906002060,7),(1976513038906001842,3),(1976513038906001831,3),(1976513038906001293,3),
     (1976513038906001010,7),(1976513038906000381,3),(1976513038906000074,7),(1976513038905999367,3),
     (1976513038905998312,3),(1976513038905997053,13),(1976513038905996900,7),(1976513038905996163,3),
     (1976513038905995571,7),(1976513038905994981,3),(1976513038905994973,3),(1976513038905994507,3),
     (1976513038905993702,5),(1976513038905993211,3),(1976513038905993009,7),(1976513038905992962,3),
     (1976513038905992352,5),(1976513038905991152,5),(1976513038905991053,5),(1976513038905990994,3),
     (1976513038905989804,3)]
    (by decide +kernel) row2_1175

set_option maxRecDepth 30000 in
private theorem row2_1225 : 1976513038905979260*2^1168+1 ≤ T 2 1225 :=
  long_bound (j := 1143)
    [(1976513038905989215,3),(1976513038905988695,11),(1976513038905988258,3),(1976513038905988202,3),
     (1976513038905987526,3),(1976513038905987149,3),(1976513038905986560,3),(1976513038905985859,3),
     (1976513038905985585,3),(1976513038905984714,7),(1976513038905984655,3),(1976513038905984215,3),
     (1976513038905983965,3),(1976513038905983186,3),(1976513038905983118,5),(1976513038905982826,3),
     (1976513038905982128,17),(1976513038905982119,7),(1976513038905981853,3),(1976513038905981381,7),
     (1976513038905981343,3),(1976513038905981329,3),(1976513038905981298,3),(1976513038905979689,5),
     (1976513038905979260,7)]
    (by decide +kernel) row2_1200

set_option maxRecDepth 30000 in
private theorem row2_1250 : 1976513038905961488*2^1193+1 ≤ T 2 1250 :=
  long_bound (j := 1168)
    [(1976513038905978570,7),(1976513038905978414,5),(1976513038905978057,5),(1976513038905977742,5),
     (1976513038905976974,7),(1976513038905974092,3),(1976513038905974016,31),(1976513038905973291,3),
     (1976513038905972894,11),(1976513038905972877,3),(1976513038905972417,5),(1976513038905971992,3),
     (1976513038905971036,3),(1976513038905970740,11),(1976513038905970406,3),(1976513038905970323,7),
     (1976513038905969854,3),(1976513038905969202,3),(1976513038905967941,7),(1976513038905966316,3),
     (1976513038905966173,3),(1976513038905964863,5),(1976513038905963801,7),(1976513038905961992,5),
     (1976513038905961488,5)]
    (by decide +kernel) row2_1225

set_option maxRecDepth 30000 in
private theorem row2_1275 : 1976513038905947532*2^1218+1 ≤ T 2 1275 :=
  long_bound (j := 1193)
    [(1976513038905961278,5),(1976513038905960399,5),(1976513038905960270,11),(1976513038905960245,3),
     (1976513038905959500,3),(1976513038905959180,3),(1976513038905958611,5),(1976513038905957710,3),
     (1976513038905957147,7),(1976513038905956736,11),(1976513038905956466,5),(1976513038905956061,5),
     (1976513038905955327,3),(1976513038905954917,3),(1976513038905953520,17),(1976513038905951983,3),
     (1976513038905951579,5),(1976513038905950846,3),(1976513038905950818,3),(1976513038905949943,3),
     (1976513038905949930,3),(1976513038905948270,11),(1976513038905947838,7),(1976513038905947724,11),
     (1976513038905947532,7)]
    (by decide +kernel) row2_1250

set_option maxRecDepth 30000 in
private theorem row2_1300 : 1976513038905939335*2^1243+1 ≤ T 2 1300 :=
  long_bound (j := 1218)
    [(1976513038905947150,3),(1976513038905946041,5),(1976513038905945989,3),(1976513038905945390,11),
     (1976513038905945231,17),(1976513038905945166,3),(1976513038905944964,13),(1976513038905944794,3),
     (1976513038905944645,3),(1976513038905944613,13),(1976513038905944379,7),(1976513038905944353,3),
     (1976513038905943614,5),(1976513038905942865,3),(1976513038905942719,3),(1976513038905942504,5),
     (1976513038905942281,3),(1976513038905941728,3),(1976513038905941510,3),(1976513038905941467,3),
     (1976513038905940172,3),(1976513038905940143,13),(1976513038905939971,3),(1976513038905939837,7),
     (1976513038905939335,3)]
    (by decide +kernel) row2_1275

set_option maxRecDepth 30000 in
private theorem row2_1325 : 1976513038905931266*2^1268+1 ≤ T 2 1325 :=
  long_bound (j := 1243)
    [(1976513038905939160,3),(1976513038905938976,5),(1976513038905938689,3),(1976513038905938534,3),
     (1976513038905938016,5),(1976513038905937658,3),(1976513038905937308,5),(1976513038905937142,3),
     (1976513038905935721,5),(1976513038905935705,3),(1976513038905935667,7),(1976513038905935132,3),
     (1976513038905935043,7),(1976513038905934350,11),(1976513038905934045,3),(1976513038905934005,7),
     (1976513038905933750,7),(1976513038905933135,7),(1976513038905933123,5),(1976513038905932789,3),
     (1976513038905932578,3),(1976513038905932558,3),(1976513038905932419,3),(1976513038905931521,7),
     (1976513038905931266,5)]
    (by decide +kernel) row2_1300

set_option maxRecDepth 30000 in
private theorem row2_1350 : 1976513038905923141*2^1293+1 ≤ T 2 1350 :=
  long_bound (j := 1268)
    [(1976513038905930723,5),(1976513038905930622,3),(1976513038905929586,13),(1976513038905929388,7),
     (1976513038905928775,3),(1976513038905928660,3),(1976513038905928281,13),(1976513038905927820,3),
     (1976513038905927729,7),(1976513038905927343,3),(1976513038905927114,5),(1976513038905927067,3),
     (1976513038905926679,7),(1976513038905926532,13),(1976513038905926424,5),(1976513038905926046,5),
     (1976513038905926025,7),(1976513038905925587,7),(1976513038905925265,3),(1976513038905925213,3),
     (1976513038905924851,3),(1976513038905924565,3),(1976513038905924122,3),(1976513038905923637,5),
     (1976513038905923141,3)]
    (by decide +kernel) row2_1325

set_option maxRecDepth 30000 in
private theorem row2_1375 : 1976513038905910524*2^1318+1 ≤ T 2 1375 :=
  long_bound (j := 1293)
    [(1976513038905922914,5),(1976513038905921971,3),(1976513038905921832,3),(1976513038905921303,5),
     (1976513038905920937,11),(1976513038905920904,5),(1976513038905920310,17),(1976513038905920216,3),
     (1976513038905919770,7),(1976513038905919665,11),(1976513038905918858,11),(1976513038905916940,3),
     (1976513038905916105,3),(1976513038905915999,5),(1976513038905915576,5),(1976513038905914948,3),
     (1976513038905914779,3),(1976513038905914115,7),(1976513038905913342,3),(1976513038905913214,3),
     (1976513038905911448,5),(1976513038905910734,5),(1976513038905910717,3),(1976513038905910676,3),
     (1976513038905910524,5)]
    (by decide +kernel) row2_1350

set_option maxRecDepth 30000 in
private theorem row2_1400 : 1976513038905897261*2^1343+1 ≤ T 2 1400 :=
  long_bound (j := 1318)
    [(1976513038905910410,7),(1976513038905909978,7),(1976513038905909075,17),(1976513038905908827,3),
     (1976513038905907496,3),(1976513038905907228,3),(1976513038905906710,3),(1976513038905906708,5),
     (1976513038905906585,11),(1976513038905906216,5),(1976513038905905903,3),(1976513038905904912,3),
     (1976513038905904797,5),(1976513038905904717,3),(1976513038905904605,7),(1976513038905904440,7),
     (1976513038905904430,3),(1976513038905903271,3),(1976513038905901463,3),(1976513038905900924,5),
     (1976513038905900180,13),(1976513038905899428,3),(1976513038905898154,3),(1976513038905897454,3),
     (1976513038905897261,31)]
    (by decide +kernel) row2_1375

set_option maxRecDepth 30000 in
private theorem row2_1425 : 1976513038905885246*2^1368+1 ≤ T 2 1425 :=
  long_bound (j := 1343)
    [(1976513038905896517,5),(1976513038905896084,3),(1976513038905895300,3),(1976513038905894462,5),
     (1976513038905894015,7),(1976513038905893954,3),(1976513038905893818,3),(1976513038905893765,3),
     (1976513038905893746,3),(1976513038905892631,3),(1976513038905892585,3),(1976513038905892500,11),
     (1976513038905891528,17),(1976513038905891420,17),(1976513038905890694,5),(1976513038905889775,3),
     (1976513038905889372,3),(1976513038905888405,11),(1976513038905888210,17),(1976513038905888096,11),
     (1976513038905886440,7),(1976513038905886413,5),(1976513038905886240,3),(1976513038905886229,3),
     (1976513038905885246,5)]
    (by decide +kernel) row2_1400

set_option maxRecDepth 30000 in
private theorem row2_1450 : 1976513038905870329*2^1393+1 ≤ T 2 1450 :=
  long_bound (j := 1368)
    [(1976513038905885066,5),(1976513038905884094,5),(1976513038905882806,3),(1976513038905881890,3),
     (1976513038905881258,3),(1976513038905881200,3),(1976513038905880554,5),(1976513038905879313,3),
     (1976513038905877965,17),(1976513038905877579,3),(1976513038905876572,3),(1976513038905876546,5),
     (1976513038905875601,5),(1976513038905875028,5),(1976513038905874779,5),(1976513038905874695,7),
     (1976513038905873954,7),(1976513038905873372,7),(1976513038905873144,5),(1976513038905872107,3),
     (1976513038905871814,3),(1976513038905871647,7),(1976513038905871101,11),(1976513038905870915,7),
     (1976513038905870329,3)]
    (by decide +kernel) row2_1425

set_option maxRecDepth 30000 in
private theorem row2_1475 : 1976513038905858949*2^1418+1 ≤ T 2 1475 :=
  long_bound (j := 1393)
    [(1976513038905869638,3),(1976513038905868326,11),(1976513038905868173,13),(1976513038905867863,3),
     (1976513038905866599,3),(1976513038905866414,3),(1976513038905866181,5),(1976513038905865710,7),
     (1976513038905865518,5),(1976513038905865412,3),(1976513038905864981,5),(1976513038905864285,7),
     (1976513038905863494,3),(1976513038905863385,7),(1976513038905862765,3),(1976513038905862310,3),
     (1976513038905861715,3),(1976513038905861324,5),(1976513038905861078,11),(1976513038905860984,3),
     (1976513038905860740,3),(1976513038905860477,3),(1976513038905860308,3),(1976513038905859260,7),
     (1976513038905858949,3)]
    (by decide +kernel) row2_1450

set_option maxRecDepth 30000 in
private theorem row2_1500 : 1976513038905845007*2^1443+1 ≤ T 2 1500 :=
  long_bound (j := 1418)
    [(1976513038905858635,3),(1976513038905858495,11),(1976513038905858456,5),(1976513038905857692,3),
     (1976513038905857400,17),(1976513038905856488,11),(1976513038905856098,5),(1976513038905856014,5),
     (1976513038905855822,5),(1976513038905854073,7),(1976513038905853761,5),(1976513038905853479,5),
     (1976513038905851405,3),(1976513038905850482,5),(1976513038905850263,5),(1976513038905849619,3),
     (1976513038905849080,3),(1976513038905848926,3),(1976513038905848865,7),(1976513038905848710,3),
     (1976513038905846797,3),(1976513038905846501,5),(1976513038905846419,3),(1976513038905846303,5),
     (1976513038905845007,5)]
    (by decide +kernel) row2_1475

set_option maxRecDepth 30000 in
private theorem row2_1525 : 1976513038905831696*2^1468+1 ≤ T 2 1525 :=
  long_bound (j := 1443)
    [(1976513038905844926,5),(1976513038905844893,5),(1976513038905844387,3),(1976513038905843950,3),
     (1976513038905843267,5),(1976513038905842610,7),(1976513038905842344,3),(1976513038905840522,5),
     (1976513038905839896,3),(1976513038905839006,3),(1976513038905838770,7),(1976513038905837992,3),
     (1976513038905837180,11),(1976513038905837131,3),(1976513038905837127,3),(1976513038905836150,3),
     (1976513038905836022,5),(1976513038905835844,3),(1976513038905835747,3),(1976513038905835626,11),
     (1976513038905834840,7),(1976513038905834678,5),(1976513038905834057,11),(1976513038905832245,17),
     (1976513038905831696,5)]
    (by decide +kernel) row2_1500

set_option maxRecDepth 30000 in
private theorem row2_1550 : 1976513038905820439*2^1493+1 ≤ T 2 1550 :=
  long_bound (j := 1468)
    [(1976513038905830741,3),(1976513038905829890,7),(1976513038905828600,7),(1976513038905828396,5),
     (1976513038905828228,5),(1976513038905828142,3),(1976513038905827585,3),(1976513038905827445,7),
     (1976513038905826665,7),(1976513038905826218,5),(1976513038905825821,3),(1976513038905825648,19),
     (1976513038905825099,7),(1976513038905824967,7),(1976513038905824960,3),(1976513038905824371,3),
     (1976513038905823971,5),(1976513038905823345,3),(1976513038905822872,3),(1976513038905822753,11),
     (1976513038905822494,3),(1976513038905822454,3),(1976513038905821519,3),(1976513038905820837,3),
     (1976513038905820439,3)]
    (by decide +kernel) row2_1525

set_option maxRecDepth 30000 in
private theorem row2_1575 : 1976513038905801798*2^1518+1 ≤ T 2 1575 :=
  long_bound (j := 1493)
    [(1976513038905819552,7),(1976513038905818495,3),(1976513038905816697,3),(1976513038905816525,7),
     (1976513038905816280,3),(1976513038905816119,3),(1976513038905815908,3),(1976513038905815699,3),
     (1976513038905814812,7),(1976513038905812186,3),(1976513038905810375,13),(1976513038905809760,11),
     (1976513038905809460,11),(1976513038905808299,5),(1976513038905806191,3),(1976513038905804998,3),
     (1976513038905803677,3),(1976513038905803649,5),(1976513038905803646,5),(1976513038905803483,3),
     (1976513038905802987,3),(1976513038905802740,11),(1976513038905802663,3),(1976513038905802076,3),
     (1976513038905801798,5)]
    (by decide +kernel) row2_1550

set_option maxRecDepth 30000 in
private theorem row2_1600 : 1976513038905789546*2^1543+1 ≤ T 2 1600 :=
  long_bound (j := 1518)
    [(1976513038905800651,3),(1976513038905800440,3),(1976513038905800204,3),(1976513038905800017,3),
     (1976513038905799971,7),(1976513038905799522,3),(1976513038905799316,3),(1976513038905799110,7),
     (1976513038905798075,7),(1976513038905797755,3),(1976513038905795128,3),(1976513038905794823,5),
     (1976513038905794670,7),(1976513038905794577,5),(1976513038905794538,5),(1976513038905794253,5),
     (1976513038905794109,5),(1976513038905793461,5),(1976513038905793320,7),(1976513038905792135,13),
     (1976513038905791697,5),(1976513038905790212,5),(1976513038905790091,3),(1976513038905789819,5),
     (1976513038905789546,7)]
    (by decide +kernel) row2_1575

set_option maxRecDepth 30000 in
private theorem row2_1625 : 1976513038905773896*2^1568+1 ≤ T 2 1625 :=
  long_bound (j := 1543)
    [(1976513038905788890,3),(1976513038905788840,3),(1976513038905788677,3),(1976513038905788382,5),
     (1976513038905788352,5),(1976513038905787223,3),(1976513038905785230,3),(1976513038905784880,3),
     (1976513038905783678,7),(1976513038905783590,3),(1976513038905782800,3),(1976513038905781181,3),
     (1976513038905781125,7),(1976513038905780105,19),(1976513038905779665,3),(1976513038905779324,3),
     (1976513038905778951,3),(1976513038905778946,3),(1976513038905778134,5),(1976513038905777656,3),
     (1976513038905777156,5),(1976513038905776525,3),(1976513038905775287,11),(1976513038905774359,3),
     (1976513038905773896,3)]
    (by decide +kernel) row2_1600

set_option maxRecDepth 30000 in
private theorem row2_1650 : 1976513038905754070*2^1593+1 ≤ T 2 1650 :=
  long_bound (j := 1568)
    [(1976513038905772418,3),(1976513038905771135,13),(1976513038905767060,3),(1976513038905766597,3),
     (1976513038905766391,3),(1976513038905764227,3),(1976513038905762374,3),(1976513038905760627,3),
     (1976513038905760620,11),(1976513038905760548,5),(1976513038905760301,3),(1976513038905759505,3),
     (1976513038905759155,3),(1976513038905757914,5),(1976513038905757344,5),(1976513038905756978,7),
     (1976513038905756855,13),(1976513038905756624,5),(1976513038905756591,7),(1976513038905756066,5),
     (1976513038905755375,3),(1976513038905755284,3),(1976513038905755237,3),(1976513038905754468,3),
     (1976513038905754070,3)]
    (by decide +kernel) row2_1625

set_option maxRecDepth 30000 in
private theorem row2_1675 : 1976513038905736914*2^1618+1 ≤ T 2 1675 :=
  long_bound (j := 1593)
    [(1976513038905753142,3),(1976513038905751910,3),(1976513038905751822,3),(1976513038905751674,7),
     (1976513038905751423,3),(1976513038905749481,7),(1976513038905748861,3),(1976513038905748779,19),
     (1976513038905748255,3),(1976513038905747711,31),(1976513038905746568,7),(1976513038905744720,13),
     (1976513038905744663,5),(1976513038905744357,5),(1976513038905743338,3),(1976513038905742989,7),
     (1976513038905741727,3),(1976513038905741366,7),(1976513038905739500,13),(1976513038905739130,3),
     (1976513038905738994,3),(1976513038905738141,11),(1976513038905737545,3),(1976513038905737118,5),
     (1976513038905736914,5)]
    (by decide +kernel) row2_1650

set_option maxRecDepth 30000 in
private theorem row2_1700 : 1976513038905721779*2^1643+1 ≤ T 2 1700 :=
  long_bound (j := 1618)
    [(1976513038905736829,3),(1976513038905736492,3),(1976513038905736088,3),(1976513038905734808,5),
     (1976513038905733407,5),(1976513038905733312,3),(1976513038905732876,5),(1976513038905730174,3),
     (1976513038905729837,5),(1976513038905729142,3),(1976513038905729018,5),(1976513038905728973,5),
     (1976513038905728885,3),(1976513038905728482,3),(1976513038905727443,5),(1976513038905727314,5),
     (1976513038905726704,3),(1976513038905725845,3),(1976513038905724809,11),(1976513038905724309,3),
     (1976513038905723204,5),(1976513038905722887,3),(1976513038905722808,5),(1976513038905722529,5),
     (1976513038905721779,5)]
    (by decide +kernel) row2_1675

set_option maxRecDepth 30000 in
private theorem row2_1725 : 1976513038905707850*2^1668+1 ≤ T 2 1725 :=
  long_bound (j := 1643)
    [(1976513038905721333,3),(1976513038905721314,17),(1976513038905720282,17),(1976513038905719315,3),
     (1976513038905719187,5),(1976513038905719016,5),(1976513038905718668,5),(1976513038905718139,3),
     (1976513038905718137,5),(1976513038905717698,3),(1976513038905716569,3),(1976513038905716487,5),
     (1976513038905715380,13),(1976513038905715211,3),(1976513038905714532,3),(1976513038905713549,3),
     (1976513038905712612,3),(1976513038905712601,3),(1976513038905710754,5),(1976513038905710627,3),
     (1976513038905709936,3),(1976513038905709350,7),(1976513038905709065,7),(1976513038905708657,5),
     (1976513038905707850,7)]
    (by decide +kernel) row2_1700

set_option maxRecDepth 30000 in
private theorem row2_1750 : 1976513038905695271*2^1693+1 ≤ T 2 1750 :=
  long_bound (j := 1668)
    [(1976513038905707063,3),(1976513038905706783,3),(1976513038905706467,5),(1976513038905705283,3),
     (1976513038905704720,3),(1976513038905704464,3),(1976513038905704090,3),(1976513038905701961,5),
     (1976513038905701471,3),(1976513038905701205,19),(1976513038905701075,3),(1976513038905700377,5),
     (1976513038905700068,5),(1976513038905700023,5),(1976513038905699726,7),(1976513038905699715,3),
     (1976513038905699029,3),(1976513038905698493,5),(1976513038905697235,3),(1976513038905697183,3),
     (1976513038905697041,5),(1976513038905697000,3),(1976513038905696267,5),(1976513038905696105,17),
     (1976513038905695271,5)]
    (by decide +kernel) row2_1725

set_option maxRecDepth 30000 in
private theorem row2_1775 : 1976513038905683583*2^1718+1 ≤ T 2 1775 :=
  long_bound (j := 1693)
    [(1976513038905695079,5),(1976513038905694640,3),(1976513038905694611,5),(1976513038905694526,3),
     (1976513038905693363,5),(1976513038905692694,5),(1976513038905691645,3),(1976513038905691494,7),
     (1976513038905691369,3),(1976513038905691035,7),(1976513038905690357,5),(1976513038905690026,3),
     (1976513038905689935,3),(1976513038905689466,11),(1976513038905688185,13),(1976513038905688118,3),
     (1976513038905687627,7),(1976513038905687206,3),(1976513038905686430,17),(1976513038905685283,3),
     (1976513038905685098,5),(1976513038905684924,5),(1976513038905684783,13),(1976513038905684336,5),
     (1976513038905683583,5)]
    (by decide +kernel) row2_1750

set_option maxRecDepth 30000 in
private theorem row2_1800 : 1976513038905668585*2^1743+1 ≤ T 2 1800 :=
  long_bound (j := 1718)
    [(1976513038905683121,7),(1976513038905681828,7),(1976513038905681354,7),(1976513038905680685,7),
     (1976513038905680507,3),(1976513038905678783,11),(1976513038905678123,5),(1976513038905676987,3),
     (1976513038905674859,5),(1976513038905674305,3),(1976513038905673490,3),(1976513038905673137,11),
     (1976513038905672867,5),(1976513038905672853,3),(1976513038905672281,3),(1976513038905672264,5),
     (1976513038905671504,3),(1976513038905670701,5),(1976513038905670533,5),(1976513038905670473,5),
     (1976513038905669945,11),(1976513038905669475,3),(1976513038905669416,3),(1976513038905668949,5),
     (1976513038905668585,3)]
    (by decide +kernel) row2_1775

set_option maxRecDepth 30000 in
private theorem row2_1825 : 1976513038905653205*2^1768+1 ≤ T 2 1825 :=
  long_bound (j := 1743)
    [(1976513038905667521,5),(1976513038905666071,3),(1976513038905665554,3),(1976513038905664401,7),
     (1976513038905664188,11),(1976513038905660906,5),(1976513038905660768,5),(1976513038905660146,3),
     (1976513038905659607,5),(1976513038905659475,29),(1976513038905659358,5),(1976513038905658706,3),
     (1976513038905658477,3),(1976513038905658439,3),(1976513038905657529,3),(1976513038905657215,3),
     (1976513038905657148,3),(1976513038905656843,3),(1976513038905656592,13),(1976513038905655790,3),
     (1976513038905655423,3),(1976513038905654746,3),(1976513038905653737,3),(1976513038905653666,3),
     (1976513038905653205,7)]
    (by decide +kernel) row2_1800

set_option maxRecDepth 30000 in
private theorem row2_1850 : 1976513038905638498*2^1793+1 ≤ T 2 1850 :=
  long_bound (j := 1768)
    [(1976513038905651735,31),(1976513038905651027,7),(1976513038905651024,5),(1976513038905649287,5),
     (1976513038905649286,3),(1976513038905649270,3),(1976513038905648282,5),(1976513038905647295,7),
     (1976513038905647225,3),(1976513038905646902,7),(1976513038905646374,5),(1976513038905645961,3),
     (1976513038905643458,5),(1976513038905642549,5),(1976513038905642104,3),(1976513038905642087,5),
     (1976513038905641343,5),(1976513038905641248,3),(1976513038905641190,7),(1976513038905640713,7),
     (1976513038905640556,3),(1976513038905640243,3),(1976513038905640137,5),(1976513038905639963,7),
     (1976513038905638498,3)]
    (by decide +kernel) row2_1825

set_option maxRecDepth 30000 in
private theorem row2_1875 : 1976513038905620080*2^1818+1 ≤ T 2 1875 :=
  long_bound (j := 1793)
    [(1976513038905637695,11),(1976513038905637632,5),(1976513038905637122,5),(1976513038905636590,3),
     (1976513038905635487,11),(1976513038905634595,3),(1976513038905633936,5),(1976513038905631455,11),
     (1976513038905631317,11),(1976513038905631056,7),(1976513038905630672,5),(1976513038905630263,3),
     (1976513038905629647,3),(1976513038905629264,3),(1976513038905629076,5),(1976513038905628850,3),
     (1976513038905627723,5),(1976513038905627681,7),(1976513038905627148,3),(1976513038905625089,7),
     (1976513038905624093,5),(1976513038905623522,3),(1976513038905622188,7),(1976513038905620525,3),
     (1976513038905620080,3)]
    (by decide +kernel) row2_1850

set_option maxRecDepth 30000 in
private theorem row2_1900 : 1976513038905604586*2^1843+1 ≤ T 2 1900 :=
  long_bound (j := 1818)
    [(1976513038905620055,7),(1976513038905619651,3),(1976513038905619316,3),(1976513038905618907,3),
     (1976513038905618674,3),(1976513038905617455,3),(1976513038905617430,7),(1976513038905617013,5),
     (1976513038905616325,3),(1976513038905615688,3),(1976513038905615665,3),(1976513038905610987,3),
     (1976513038905610296,11),(1976513038905610057,3),(1976513038905609810,7),(1976513038905609784,3),
     (1976513038905609191,3),(1976513038905609081,5),(1976513038905608193,5),(1976513038905607843,3),
     (1976513038905607832,3),(1976513038905605173,3),(1976513038905605060,3),(1976513038905604638,5),
     (1976513038905604586,3)]
    (by decide +kernel) row2_1875

set_option maxRecDepth 30000 in
private theorem row2_1925 : 1976513038905586570*2^1868+1 ≤ T 2 1925 :=
  long_bound (j := 1843)
    [(1976513038905603990,7),(1976513038905603933,5),(1976513038905603262,3),(1976513038905603096,7),
     (1976513038905602673,11),(1976513038905601824,11),(1976513038905600427,3),(1976513038905599486,3),
     (1976513038905598705,3),(1976513038905598148,3),(1976513038905597847,3),(1976513038905596774,3),
     (1976513038905596730,17),(1976513038905596016,5),(1976513038905593694,5),(1976513038905591714,5),
     (1976513038905591103,3),(1976513038905590106,5),(1976513038905588964,3),(1976513038905588575,3),
     (1976513038905588195,11),(1976513038905588123,5),(1976513038905587212,3),(1976513038905586596,7),
     (1976513038905586570,3)]
    (by decide +kernel) row2_1900

set_option maxRecDepth 30000 in
private theorem row2_1950 : 1976513038905571518*2^1893+1 ≤ T 2 1950 :=
  long_bound (j := 1868)
    [(1976513038905586416,5),(1976513038905585042,7),(1976513038905584102,3),(1976513038905583948,3),
     (1976513038905583806,5),(1976513038905583707,7),(1976513038905583470,7),(1976513038905582637,3),
     (1976513038905582024,7),(1976513038905581079,5),(1976513038905581057,3),(1976513038905579685,3),
     (1976513038905577734,7),(1976513038905576868,3),(1976513038905575562,5),(1976513038905575467,3),
     (1976513038905575426,3),(1976513038905574845,7),(1976513038905573681,7),(1976513038905573642,5),
     (1976513038905573434,3),(1976513038905573274,3),(1976513038905571679,3),(1976513038905571623,13),
     (1976513038905571518,5)]
    (by decide +kernel) row2_1925

set_option maxRecDepth 30000 in
private theorem row2_1975 : 1976513038905557922*2^1918+1 ≤ T 2 1975 :=
  long_bound (j := 1893)
    [(1976513038905571030,3),(1976513038905570999,5),(1976513038905570841,3),(1976513038905570143,3),
     (1976513038905569733,5),(1976513038905569225,3),(1976513038905569166,5),(1976513038905569108,3),
     (1976513038905568200,7),(1976513038905567867,5),(1976513038905567726,5),(1976513038905567681,5),
     (1976513038905566925,7),(1976513038905566906,3),(1976513038905565605,7),(1976513038905565104,11),
     (1976513038905564217,3),(1976513038905563195,3),(1976513038905563040,7),(1976513038905562941,5),
     (1976513038905561879,5),(1976513038905560972,3),(1976513038905560257,3),(1976513038905559373,3),
     (1976513038905557922,13)]
    (by decide +kernel) row2_1950

set_option maxRecDepth 30000 in
private theorem row2_2000 : 1976513038905541496*2^1943+1 ≤ T 2 2000 :=
  long_bound (j := 1918)
    [(1976513038905557900,3),(1976513038905557733,11),(1976513038905556736,3),(1976513038905556729,3),
     (1976513038905556706,3),(1976513038905556387,3),(1976513038905555170,3),(1976513038905554524,3),
     (1976513038905554301,19),(1976513038905554271,5),(1976513038905554256,5),(1976513038905553687,3),
     (1976513038905553451,3),(1976513038905553227,5),(1976513038905552603,5),(1976513038905552492,11),
     (1976513038905552021,11),(1976513038905549297,5),(1976513038905547641,5),(1976513038905546193,3),
     (1976513038905545154,5),(1976513038905545101,3),(1976513038905544631,3),(1976513038905541675,3),
     (1976513038905541496,3)]
    (by decide +kernel) row2_1975

set_option maxRecDepth 30000 in
private theorem row2_2025 : 1976513038905521760*2^1968+1 ≤ T 2 2025 :=
  long_bound (j := 1943)
    [(1976513038905540766,3),(1976513038905536723,3),(1976513038905536649,5),(1976513038905535202,3),
     (1976513038905535125,7),(1976513038905535124,3),(1976513038905534330,7),(1976513038905534135,7),
     (1976513038905533128,3),(1976513038905532878,5),(1976513038905531450,7),(1976513038905530871,7),
     (1976513038905530326,3),(1976513038905529976,3),(1976513038905528519,5),(1976513038905528015,7),
     (1976513038905527658,17),(1976513038905526611,5),(1976513038905524845,3),(1976513038905524517,5),
     (1976513038905524112,5),(1976513038905524096,3),(1976513038905522700,3),(1976513038905521885,3),
     (1976513038905521760,11)]
    (by decide +kernel) row2_2000

set_option maxRecDepth 30000 in
private theorem row2_2050 : 1976513038905503739*2^1993+1 ≤ T 2 2050 :=
  long_bound (j := 1968)
    [(1976513038905520196,3),(1976513038905520080,11),(1976513038905519971,3),(1976513038905519921,5),
     (1976513038905518948,3),(1976513038905518349,5),(1976513038905517181,3),(1976513038905515862,5),
     (1976513038905515640,7),(1976513038905515167,3),(1976513038905513696,17),(1976513038905513600,7),
     (1976513038905513431,3),(1976513038905511542,11),(1976513038905510732,5),(1976513038905509872,3),
     (1976513038905509570,3),(1976513038905509395,3),(1976513038905506942,3),(1976513038905506686,3),
     (1976513038905506279,3),(1976513038905505998,5),(1976513038905504501,7),(1976513038905504177,5),
     (1976513038905503739,19)]
    (by decide +kernel) row2_2025

set_option maxRecDepth 30000 in
private theorem row2_2075 : 1976513038905487092*2^2018+1 ≤ T 2 2075 :=
  long_bound (j := 1993)
    [(1976513038905503643,5),(1976513038905502260,7),(1976513038905500830,3),(1976513038905500354,3),
     (1976513038905499857,11),(1976513038905498660,13),(1976513038905498555,17),(1976513038905498353,3),
     (1976513038905498345,11),(1976513038905497744,3),(1976513038905496920,11),(1976513038905496596,5),
     (1976513038905494895,7),(1976513038905494346,7),(1976513038905493758,19),(1976513038905492080,3),
     (1976513038905491979,5),(1976513038905491874,5),(1976513038905491727,5),(1976513038905491201,3),
     (1976513038905490132,3),(1976513038905489359,3),(1976513038905488457,5),(1976513038905487616,3),
     (1976513038905487092,7)]
    (by decide +kernel) row2_2050

set_option maxRecDepth 30000 in
private theorem row2_2100 : 1976513038905471531*2^2043+1 ≤ T 2 2100 :=
  long_bound (j := 2018)
    [(1976513038905485747,3),(1976513038905485373,7),(1976513038905485363,3),(1976513038905485347,3),
     (1976513038905484535,3),(1976513038905484176,5),(1976513038905482918,3),(1976513038905482883,5),
     (1976513038905480902,3),(1976513038905479460,17),(1976513038905479183,3),(1976513038905478788,5),
     (1976513038905478425,7),(1976513038905478011,5),(1976513038905477090,7),(1976513038905476655,11),
     (1976513038905476132,3),(1976513038905475858,3),(1976513038905475061,3),(1976513038905475048,3),
     (1976513038905473051,3),(1976513038905473013,13),(1976513038905472724,3),(1976513038905471663,5),
     (1976513038905471531,19)]
    (by decide +kernel) row2_2075

set_option maxRecDepth 30000 in
private theorem row2_2125 : 1976513038905455170*2^2068+1 ≤ T 2 2125 :=
  long_bound (j := 2043)
    [(1976513038905471043,3),(1976513038905469964,3),(1976513038905468562,3),(1976513038905468461,3),
     (1976513038905468286,3),(1976513038905468240,7),(1976513038905467713,3),(1976513038905466797,5),
     (1976513038905466728,7),(1976513038905465800,3),(1976513038905464640,11),(1976513038905463347,5),
     (1976513038905462121,3),(1976513038905460103,3),(1976513038905459000,7),(1976513038905458316,11),
     (1976513038905457878,11),(1976513038905457529,3),(1976513038905456979,3),(1976513038905456941,3),
     (1976513038905456886,3),(1976513038905456449,3),(1976513038905456382,3),(1976513038905455906,3),
     (1976513038905455170,3)]
    (by decide +kernel) row2_2100

set_option maxRecDepth 30000 in
theorem row2_2150 : 1976513038905437753*2^2093+1 ≤ T 2 2150 :=
  long_bound (j := 2068)
    [(1976513038905455159,3),(1976513038905454920,19),(1976513038905454904,3),(1976513038905454386,5),
     (1976513038905454308,5),(1976513038905452319,5),(1976513038905451601,3),(1976513038905450951,5),
     (1976513038905449760,7),(1976513038905448914,5),(1976513038905448380,11),(1976513038905448300,3),
     (1976513038905448031,3),(1976513038905447019,3),(1976513038905446097,5),(1976513038905444973,3),
     (1976513038905444896,3),(1976513038905444792,11),(1976513038905443609,3),(1976513038905442405,3),
     (1976513038905441906,5),(1976513038905441852,7),(1976513038905441471,11),(1976513038905440097,5),
     (1976513038905437753,3)]
    (by decide +kernel) row2_2125

end A229607_R2_H1

theorem OMA.solution : OMA.R_oeis_a229607_R2_H1_R1_H3_R1.H1 :=
  A229607_R2_H1.row2_2150
