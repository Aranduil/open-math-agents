import OMAReductions.R_oeis_a229607_R2_H1_R1_H2_R1

namespace A229607_R1_H1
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
private def p199 := small 199
private def p223 := small 223
private def p229 := small 229
private def p233 := small 233
private def p241 := small 241
private def p251 := certified 251 6
  [(p2, 1), (p5, 3)]
private def p257 := certified 257 3
  [(p2, 8)]
private def p263 := certified 263 5
  [(p2, 1), (p131, 1)]
private def p269 := certified 269 2
  [(p2, 2), (p67, 1)]
private def p277 := certified 277 5
  [(p2, 2), (p3, 1), (p23, 1)]
private def p281 := certified 281 3
  [(p2, 3), (p5, 1), (p7, 1)]
private def p293 := certified 293 2
  [(p2, 2), (p73, 1)]
private def p307 := certified 307 5
  [(p2, 1), (p3, 2), (p17, 1)]
private def p311 := certified 311 17
  [(p2, 1), (p5, 1), (p31, 1)]
private def p313 := certified 313 10
  [(p2, 3), (p3, 1), (p13, 1)]
private def p317 := certified 317 2
  [(p2, 2), (p79, 1)]
private def p337 := certified 337 10
  [(p2, 4), (p3, 1), (p7, 1)]
private def p347 := certified 347 2
  [(p2, 1), (p173, 1)]
private def p353 := certified 353 3
  [(p2, 5), (p11, 1)]
private def p359 := certified 359 7
  [(p2, 1), (p179, 1)]
private def p373 := certified 373 2
  [(p2, 2), (p3, 1), (p31, 1)]
private def p379 := certified 379 2
  [(p2, 1), (p3, 3), (p7, 1)]
private def p397 := certified 397 5
  [(p2, 2), (p3, 2), (p11, 1)]
private def p409 := certified 409 21
  [(p2, 3), (p3, 1), (p17, 1)]
private def p419 := certified 419 2
  [(p2, 1), (p11, 1), (p19, 1)]
private def p431 := certified 431 7
  [(p2, 1), (p5, 1), (p43, 1)]
private def p439 := certified 439 15
  [(p2, 1), (p3, 1), (p73, 1)]
private def p461 := certified 461 2
  [(p2, 2), (p5, 1), (p23, 1)]
private def p463 := certified 463 3
  [(p2, 1), (p3, 1), (p7, 1), (p11, 1)]
private def p467 := certified 467 2
  [(p2, 1), (p233, 1)]
private def p487 := certified 487 3
  [(p2, 1), (p3, 5)]
private def p503 := certified 503 5
  [(p2, 1), (p251, 1)]
private def p521 := certified 521 3
  [(p2, 3), (p5, 1), (p13, 1)]
private def p523 := certified 523 2
  [(p2, 1), (p3, 2), (p29, 1)]
private def p541 := certified 541 2
  [(p2, 2), (p3, 3), (p5, 1)]
private def p547 := certified 547 2
  [(p2, 1), (p3, 1), (p7, 1), (p13, 1)]
private def p557 := certified 557 2
  [(p2, 2), (p139, 1)]
private def p563 := certified 563 2
  [(p2, 1), (p281, 1)]
private def p571 := certified 571 3
  [(p2, 1), (p3, 1), (p5, 1), (p19, 1)]
private def p577 := certified 577 5
  [(p2, 6), (p3, 2)]
private def p587 := certified 587 2
  [(p2, 1), (p293, 1)]
private def p593 := certified 593 3
  [(p2, 4), (p37, 1)]
private def p601 := certified 601 7
  [(p2, 3), (p3, 1), (p5, 2)]
private def p613 := certified 613 2
  [(p2, 2), (p3, 2), (p17, 1)]
private def p631 := certified 631 3
  [(p2, 1), (p3, 2), (p5, 1), (p7, 1)]
private def p641 := certified 641 3
  [(p2, 7), (p5, 1)]
private def p683 := certified 683 5
  [(p2, 1), (p11, 1), (p31, 1)]
private def p691 := certified 691 3
  [(p2, 1), (p3, 1), (p5, 1), (p23, 1)]
private def p701 := certified 701 2
  [(p2, 2), (p5, 2), (p7, 1)]
private def p727 := certified 727 5
  [(p2, 1), (p3, 1), (p11, 2)]
private def p739 := certified 739 3
  [(p2, 1), (p3, 2), (p41, 1)]
private def p757 := certified 757 2
  [(p2, 2), (p3, 3), (p7, 1)]
private def p761 := certified 761 6
  [(p2, 3), (p5, 1), (p19, 1)]
private def p773 := certified 773 2
  [(p2, 2), (p193, 1)]
private def p821 := certified 821 2
  [(p2, 2), (p5, 1), (p41, 1)]
private def p827 := certified 827 2
  [(p2, 1), (p7, 1), (p59, 1)]
private def p829 := certified 829 2
  [(p2, 2), (p3, 2), (p23, 1)]
private def p839 := certified 839 11
  [(p2, 1), (p419, 1)]
private def p907 := certified 907 2
  [(p2, 1), (p3, 1), (p151, 1)]
private def p937 := certified 937 5
  [(p2, 3), (p3, 2), (p13, 1)]
private def p947 := certified 947 2
  [(p2, 1), (p11, 1), (p43, 1)]
private def p953 := certified 953 3
  [(p2, 3), (p7, 1), (p17, 1)]
private def p977 := certified 977 3
  [(p2, 4), (p61, 1)]
private def p991 := certified 991 6
  [(p2, 1), (p3, 2), (p5, 1), (p11, 1)]
private def p1009 := certified 1009 11
  [(p2, 4), (p3, 2), (p7, 1)]
private def p1069 := certified 1069 6
  [(p2, 2), (p3, 1), (p89, 1)]
private def p1087 := certified 1087 3
  [(p2, 1), (p3, 1), (p181, 1)]
private def p1093 := certified 1093 5
  [(p2, 2), (p3, 1), (p7, 1), (p13, 1)]
private def p1123 := certified 1123 2
  [(p2, 1), (p3, 1), (p11, 1), (p17, 1)]
private def p1151 := certified 1151 17
  [(p2, 1), (p5, 2), (p23, 1)]
private def p1171 := certified 1171 2
  [(p2, 1), (p3, 2), (p5, 1), (p13, 1)]
private def p1181 := certified 1181 7
  [(p2, 2), (p5, 1), (p59, 1)]
private def p1217 := certified 1217 3
  [(p2, 6), (p19, 1)]
private def p1223 := certified 1223 5
  [(p2, 1), (p13, 1), (p47, 1)]
private def p1231 := certified 1231 3
  [(p2, 1), (p3, 1), (p5, 1), (p41, 1)]
private def p1283 := certified 1283 2
  [(p2, 1), (p641, 1)]
private def p1303 := certified 1303 6
  [(p2, 1), (p3, 1), (p7, 1), (p31, 1)]
private def p1321 := certified 1321 13
  [(p2, 3), (p3, 1), (p5, 1), (p11, 1)]
private def p1367 := certified 1367 5
  [(p2, 1), (p683, 1)]
private def p1373 := certified 1373 2
  [(p2, 2), (p7, 3)]
private def p1409 := certified 1409 3
  [(p2, 7), (p11, 1)]
private def p1429 := certified 1429 6
  [(p2, 2), (p3, 1), (p7, 1), (p17, 1)]
private def p1433 := certified 1433 3
  [(p2, 3), (p179, 1)]
private def p1447 := certified 1447 3
  [(p2, 1), (p3, 1), (p241, 1)]
private def p1451 := certified 1451 2
  [(p2, 1), (p5, 2), (p29, 1)]
private def p1543 := certified 1543 5
  [(p2, 1), (p3, 1), (p257, 1)]
private def p1559 := certified 1559 19
  [(p2, 1), (p19, 1), (p41, 1)]
private def p1931 := certified 1931 2
  [(p2, 1), (p5, 1), (p193, 1)]
private def p2003 := certified 2003 5
  [(p2, 1), (p7, 1), (p11, 1), (p13, 1)]
private def p2017 := certified 2017 5
  [(p2, 5), (p3, 2), (p7, 1)]
private def p2137 := certified 2137 10
  [(p2, 3), (p3, 1), (p89, 1)]
private def p2179 := certified 2179 7
  [(p2, 1), (p3, 2), (p11, 2)]
private def p2237 := certified 2237 2
  [(p2, 2), (p13, 1), (p43, 1)]
private def p2273 := certified 2273 3
  [(p2, 5), (p71, 1)]
private def p2287 := certified 2287 19
  [(p2, 1), (p3, 2), (p127, 1)]
private def p2293 := certified 2293 2
  [(p2, 2), (p3, 1), (p191, 1)]
private def p2297 := certified 2297 5
  [(p2, 3), (p7, 1), (p41, 1)]
private def p2347 := certified 2347 3
  [(p2, 1), (p3, 1), (p17, 1), (p23, 1)]
private def p2371 := certified 2371 2
  [(p2, 1), (p3, 1), (p5, 1), (p79, 1)]
private def p2503 := certified 2503 3
  [(p2, 1), (p3, 2), (p139, 1)]
private def p2531 := certified 2531 2
  [(p2, 1), (p5, 1), (p11, 1), (p23, 1)]
private def p2543 := certified 2543 5
  [(p2, 1), (p31, 1), (p41, 1)]
private def p2593 := certified 2593 7
  [(p2, 5), (p3, 4)]
private def p2671 := certified 2671 7
  [(p2, 1), (p3, 1), (p5, 1), (p89, 1)]
private def p2729 := certified 2729 3
  [(p2, 3), (p11, 1), (p31, 1)]
private def p2819 := certified 2819 2
  [(p2, 1), (p1409, 1)]
private def p2903 := certified 2903 5
  [(p2, 1), (p1451, 1)]
private def p2969 := certified 2969 3
  [(p2, 3), (p7, 1), (p53, 1)]
private def p3037 := certified 3037 2
  [(p2, 2), (p3, 1), (p11, 1), (p23, 1)]
private def p3049 := certified 3049 11
  [(p2, 3), (p3, 1), (p127, 1)]
private def p3191 := certified 3191 11
  [(p2, 1), (p5, 1), (p11, 1), (p29, 1)]
private def p3257 := certified 3257 3
  [(p2, 3), (p11, 1), (p37, 1)]
private def p3371 := certified 3371 2
  [(p2, 1), (p5, 1), (p337, 1)]
private def p3463 := certified 3463 3
  [(p2, 1), (p3, 1), (p577, 1)]
private def p3559 := certified 3559 3
  [(p2, 1), (p3, 1), (p593, 1)]
private def p3583 := certified 3583 3
  [(p2, 1), (p3, 2), (p199, 1)]
private def p3613 := certified 3613 2
  [(p2, 2), (p3, 1), (p7, 1), (p43, 1)]
private def p3761 := certified 3761 3
  [(p2, 4), (p5, 1), (p47, 1)]
private def p3863 := certified 3863 5
  [(p2, 1), (p1931, 1)]
private def p3911 := certified 3911 13
  [(p2, 1), (p5, 1), (p17, 1), (p23, 1)]
private def p4007 := certified 4007 5
  [(p2, 1), (p2003, 1)]
private def p4051 := certified 4051 10
  [(p2, 1), (p3, 4), (p5, 2)]
private def p4357 := certified 4357 2
  [(p2, 2), (p3, 2), (p11, 2)]
private def p4547 := certified 4547 2
  [(p2, 1), (p2273, 1)]
private def p4567 := certified 4567 3
  [(p2, 1), (p3, 1), (p761, 1)]
private def p4969 := certified 4969 11
  [(p2, 3), (p3, 3), (p23, 1)]
private def p4973 := certified 4973 2
  [(p2, 2), (p11, 1), (p113, 1)]
private def p5081 := certified 5081 3
  [(p2, 3), (p5, 1), (p127, 1)]
private def p5231 := certified 5231 7
  [(p2, 1), (p5, 1), (p523, 1)]
private def p5407 := certified 5407 3
  [(p2, 1), (p3, 1), (p17, 1), (p53, 1)]
private def p5581 := certified 5581 6
  [(p2, 2), (p3, 2), (p5, 1), (p31, 1)]
private def p5651 := certified 5651 2
  [(p2, 1), (p5, 2), (p113, 1)]
private def p5717 := certified 5717 2
  [(p2, 2), (p1429, 1)]
private def p5743 := certified 5743 10
  [(p2, 1), (p3, 2), (p11, 1), (p29, 1)]
private def p5839 := certified 5839 6
  [(p2, 1), (p3, 1), (p7, 1), (p139, 1)]
private def p6271 := certified 6271 11
  [(p2, 1), (p3, 1), (p5, 1), (p11, 1), (p19, 1)]
private def p6709 := certified 6709 2
  [(p2, 2), (p3, 1), (p13, 1), (p43, 1)]
private def p7069 := certified 7069 2
  [(p2, 2), (p3, 1), (p19, 1), (p31, 1)]
private def p7759 := certified 7759 3
  [(p2, 1), (p3, 2), (p431, 1)]
private def p7793 := certified 7793 3
  [(p2, 4), (p487, 1)]
private def p7823 := certified 7823 5
  [(p2, 1), (p3911, 1)]
private def p7883 := certified 7883 2
  [(p2, 1), (p7, 1), (p563, 1)]
private def p8069 := certified 8069 2
  [(p2, 2), (p2017, 1)]
private def p8291 := certified 8291 2
  [(p2, 1), (p5, 1), (p829, 1)]
private def p8713 := certified 8713 5
  [(p2, 3), (p3, 2), (p11, 2)]
private def p9631 := certified 9631 3
  [(p2, 1), (p3, 2), (p5, 1), (p107, 1)]
private def p10037 := certified 10037 2
  [(p2, 2), (p13, 1), (p193, 1)]
private def p10163 := certified 10163 2
  [(p2, 1), (p5081, 1)]
private def p10861 := certified 10861 2
  [(p2, 2), (p3, 1), (p5, 1), (p181, 1)]
private def p11173 := certified 11173 5
  [(p2, 2), (p3, 1), (p7, 2), (p19, 1)]
private def p11393 := certified 11393 3
  [(p2, 7), (p89, 1)]
private def p11783 := certified 11783 5
  [(p2, 1), (p43, 1), (p137, 1)]
private def p12073 := certified 12073 7
  [(p2, 3), (p3, 1), (p503, 1)]
private def p12197 := certified 12197 2
  [(p2, 2), (p3049, 1)]
private def p12619 := certified 12619 2
  [(p2, 1), (p3, 2), (p701, 1)]
private def p12697 := certified 12697 7
  [(p2, 3), (p3, 1), (p23, 2)]
private def p13001 := certified 13001 3
  [(p2, 3), (p5, 3), (p13, 1)]
private def p14011 := certified 14011 2
  [(p2, 1), (p3, 1), (p5, 1), (p467, 1)]
private def p15647 := certified 15647 5
  [(p2, 1), (p7823, 1)]
private def p15767 := certified 15767 5
  [(p2, 1), (p7883, 1)]
private def p16139 := certified 16139 2
  [(p2, 1), (p8069, 1)]
private def p16141 := certified 16141 6
  [(p2, 2), (p3, 1), (p5, 1), (p269, 1)]
private def p16633 := certified 16633 15
  [(p2, 3), (p3, 3), (p7, 1), (p11, 1)]
private def p17021 := certified 17021 2
  [(p2, 2), (p5, 1), (p23, 1), (p37, 1)]
private def p17419 := certified 17419 3
  [(p2, 1), (p3, 1), (p2903, 1)]
private def p18223 := certified 18223 3
  [(p2, 1), (p3, 1), (p3037, 1)]
private def p19717 := certified 19717 2
  [(p2, 2), (p3, 1), (p31, 1), (p53, 1)]
private def p21701 := certified 21701 2
  [(p2, 2), (p5, 2), (p7, 1), (p31, 1)]
private def p22639 := certified 22639 6
  [(p2, 1), (p3, 1), (p7, 3), (p11, 1)]
private def p22699 := certified 22699 12
  [(p2, 1), (p3, 2), (p13, 1), (p97, 1)]
private def p22787 := certified 22787 2
  [(p2, 1), (p11393, 1)]
private def p25031 := certified 25031 13
  [(p2, 1), (p5, 1), (p2503, 1)]
private def p25609 := certified 25609 7
  [(p2, 3), (p3, 1), (p11, 1), (p97, 1)]
private def p26711 := certified 26711 11
  [(p2, 1), (p5, 1), (p2671, 1)]
private def p30271 := certified 30271 3
  [(p2, 1), (p3, 1), (p5, 1), (p1009, 1)]
private def p32713 := certified 32713 5
  [(p2, 3), (p3, 1), (p29, 1), (p47, 1)]
private def p33487 := certified 33487 6
  [(p2, 1), (p3, 1), (p5581, 1)]
private def p33829 := certified 33829 2
  [(p2, 2), (p3, 1), (p2819, 1)]
private def p34819 := certified 34819 2
  [(p2, 1), (p3, 1), (p7, 1), (p829, 1)]
private def p37489 := certified 37489 19
  [(p2, 4), (p3, 1), (p11, 1), (p71, 1)]
private def p39041 := certified 39041 3
  [(p2, 7), (p5, 1), (p61, 1)]
private def p46771 := certified 46771 2
  [(p2, 1), (p3, 1), (p5, 1), (p1559, 1)]
private def p54163 := certified 54163 2
  [(p2, 1), (p3, 3), (p17, 1), (p59, 1)]
private def p54437 := certified 54437 2
  [(p2, 2), (p31, 1), (p439, 1)]
private def p55343 := certified 55343 7
  [(p2, 1), (p7, 1), (p59, 1), (p67, 1)]
private def p57329 := certified 57329 3
  [(p2, 4), (p3583, 1)]
private def p57943 := certified 57943 5
  [(p2, 1), (p3, 3), (p29, 1), (p37, 1)]
private def p65719 := certified 65719 3
  [(p2, 1), (p3, 3), (p1217, 1)]
private def p68917 := certified 68917 5
  [(p2, 2), (p3, 1), (p5743, 1)]
private def p69623 := certified 69623 5
  [(p2, 1), (p7, 1), (p4973, 1)]
private def p76163 := certified 76163 2
  [(p2, 1), (p113, 1), (p337, 1)]
private def p77849 := certified 77849 3
  [(p2, 3), (p37, 1), (p263, 1)]
private def p77951 := certified 77951 11
  [(p2, 1), (p5, 2), (p1559, 1)]
private def p78007 := certified 78007 3
  [(p2, 1), (p3, 1), (p13001, 1)]
private def p84067 := certified 84067 2
  [(p2, 1), (p3, 1), (p14011, 1)]
private def p85193 := certified 85193 3
  [(p2, 3), (p23, 1), (p463, 1)]
private def p98081 := certified 98081 6
  [(p2, 5), (p5, 1), (p613, 1)]
private def p98213 := certified 98213 2
  [(p2, 2), (p43, 1), (p571, 1)]
private def p101839 := certified 101839 15
  [(p2, 1), (p3, 1), (p11, 1), (p1543, 1)]
private def p127529 := certified 127529 3
  [(p2, 3), (p19, 1), (p839, 1)]
private def p130069 := certified 130069 2
  [(p2, 2), (p3, 2), (p3613, 1)]
private def p132949 := certified 132949 2
  [(p2, 2), (p3, 3), (p1231, 1)]
private def p139241 := certified 139241 3
  [(p2, 3), (p5, 1), (p59, 2)]
private def p151397 := certified 151397 2
  [(p2, 2), (p7, 1), (p5407, 1)]
private def p173219 := certified 173219 2
  [(p2, 1), (p257, 1), (p337, 1)]
private def p197933 := certified 197933 2
  [(p2, 2), (p7, 1), (p7069, 1)]
private def p209431 := certified 209431 6
  [(p2, 1), (p3, 2), (p5, 1), (p13, 1), (p179, 1)]
private def p218677 := certified 218677 2
  [(p2, 2), (p3, 1), (p18223, 1)]
private def p232103 := certified 232103 5
  [(p2, 1), (p13, 1), (p79, 1), (p113, 1)]
private def p249377 := certified 249377 3
  [(p2, 5), (p7793, 1)]
private def p261721 := certified 261721 7
  [(p2, 3), (p3, 2), (p5, 1), (p727, 1)]
private def p263849 := certified 263849 3
  [(p2, 3), (p13, 1), (p43, 1), (p59, 1)]
private def p273149 := certified 273149 2
  [(p2, 2), (p23, 1), (p2969, 1)]
private def p278479 := certified 278479 3
  [(p2, 1), (p3, 6), (p191, 1)]
private def p290539 := certified 290539 3
  [(p2, 1), (p3, 2), (p16141, 1)]
private def p314917 := certified 314917 5
  [(p2, 2), (p3, 1), (p7, 1), (p23, 1), (p163, 1)]
private def p342143 := certified 342143 5
  [(p2, 1), (p17, 1), (p29, 1), (p347, 1)]
private def p346439 := certified 346439 7
  [(p2, 1), (p173219, 1)]
private def p456979 := certified 456979 2
  [(p2, 1), (p3, 1), (p76163, 1)]
private def p493393 := certified 493393 5
  [(p2, 4), (p3, 1), (p19, 1), (p541, 1)]
private def p501043 := certified 501043 2
  [(p2, 1), (p3, 1), (p113, 1), (p739, 1)]
private def p556943 := certified 556943 5
  [(p2, 1), (p281, 1), (p991, 1)]
private def p556957 := certified 556957 2
  [(p2, 2), (p3, 6), (p191, 1)]
private def p662443 := certified 662443 3
  [(p2, 1), (p3, 1), (p11, 1), (p10037, 1)]
private def p715417 := certified 715417 5
  [(p2, 3), (p3, 1), (p13, 1), (p2293, 1)]
private def p728843 := certified 728843 5
  [(p2, 1), (p373, 1), (p977, 1)]
private def p762001 := certified 762001 17
  [(p2, 4), (p3, 1), (p5, 3), (p127, 1)]
private def p803939 := certified 803939 2
  [(p2, 1), (p29, 1), (p83, 1), (p167, 1)]
private def p1016689 := certified 1016689 13
  [(p2, 4), (p3, 1), (p59, 1), (p359, 1)]
private def p1113899 := certified 1113899 2
  [(p2, 1), (p521, 1), (p1069, 1)]
private def p1474313 := certified 1474313 3
  [(p2, 3), (p7, 2), (p3761, 1)]
private def p1591267 := certified 1591267 2
  [(p2, 1), (p3, 1), (p113, 1), (p2347, 1)]
private def p1595389 := certified 1595389 6
  [(p2, 2), (p3, 1), (p132949, 1)]
private def p1749089 := certified 1749089 7
  [(p2, 5), (p11, 1), (p4969, 1)]
private def p1755937 := certified 1755937 5
  [(p2, 5), (p3, 2), (p7, 1), (p13, 1), (p67, 1)]
private def p1826501 := certified 1826501 2
  [(p2, 2), (p5, 3), (p13, 1), (p281, 1)]
private def p2227789 := certified 2227789 2
  [(p2, 2), (p3, 2), (p19, 1), (p3257, 1)]
private def p2329331 := certified 2329331 2
  [(p2, 1), (p5, 1), (p109, 1), (p2137, 1)]
private def p2341243 := certified 2341243 2
  [(p2, 1), (p3, 2), (p130069, 1)]
private def p2624753 := certified 2624753 3
  [(p2, 4), (p13, 1), (p12619, 1)]
private def p2916737 := certified 2916737 3
  [(p2, 7), (p22787, 1)]
private def p2929699 := certified 2929699 2
  [(p2, 1), (p3, 2), (p47, 1), (p3463, 1)]
private def p3245401 := certified 3245401 21
  [(p2, 3), (p3, 3), (p5, 2), (p601, 1)]
private def p3677239 := certified 3677239 3
  [(p2, 1), (p3, 4), (p22699, 1)]
private def p4455569 := certified 4455569 3
  [(p2, 4), (p13, 1), (p31, 1), (p691, 1)]
private def p5010431 := certified 5010431 19
  [(p2, 1), (p5, 1), (p501043, 1)]
private def p5428289 := certified 5428289 3
  [(p2, 6), (p89, 1), (p953, 1)]
private def p5844149 := certified 5844149 2
  [(p2, 2), (p547, 1), (p2671, 1)]
private def p6789941 := certified 6789941 2
  [(p2, 2), (p5, 1), (p257, 1), (p1321, 1)]
private def p8135093 := certified 8135093 3
  [(p2, 2), (p7, 1), (p290539, 1)]
private def p8176769 := certified 8176769 3
  [(p2, 7), (p127, 1), (p503, 1)]
private def p8310293 := certified 8310293 2
  [(p2, 2), (p83, 1), (p25031, 1)]
private def p8798431 := certified 8798431 51
  [(p2, 1), (p3, 1), (p5, 1), (p313, 1), (p937, 1)]
private def p8911103 := certified 8911103 5
  [(p2, 1), (p53, 1), (p84067, 1)]
private def p9389459 := certified 9389459 2
  [(p2, 1), (p13, 1), (p19, 1), (p83, 1), (p229, 1)]
private def p11009171 := certified 11009171 2
  [(p2, 1), (p5, 1), (p19, 1), (p57943, 1)]
private def p11379521 := certified 11379521 3
  [(p2, 6), (p5, 1), (p43, 1), (p827, 1)]
private def p14047459 := certified 14047459 2
  [(p2, 1), (p3, 1), (p2341243, 1)]
private def p14262869 := certified 14262869 2
  [(p2, 2), (p109, 1), (p32713, 1)]
private def p17690521 := certified 17690521 11
  [(p2, 3), (p3, 1), (p5, 1), (p19, 1), (p7759, 1)]
private def p17822183 := certified 17822183 5
  [(p2, 1), (p7, 2), (p29, 1), (p6271, 1)]
private def p22522693 := certified 22522693 2
  [(p2, 2), (p3, 1), (p1367, 1), (p1373, 1)]
private def p22759043 := certified 22759043 2
  [(p2, 1), (p11379521, 1)]
private def p24882173 := certified 24882173 3
  [(p2, 2), (p7, 1), (p19, 1), (p46771, 1)]
private def p27454391 := certified 27454391 17
  [(p2, 1), (p5, 1), (p233, 1), (p11783, 1)]
private def p29115881 := certified 29115881 6
  [(p2, 3), (p5, 1), (p307, 1), (p2371, 1)]
private def p33550327 := certified 33550327 3
  [(p2, 1), (p3, 2), (p683, 1), (p2729, 1)]
private def p35644363 := certified 35644363 14
  [(p2, 1), (p3, 1), (p13, 1), (p456979, 1)]
private def p55395761 := certified 55395761 3
  [(p2, 4), (p5, 1), (p7, 1), (p31, 1), (p3191, 1)]
private def p62460451 := certified 62460451 11
  [(p2, 1), (p3, 3), (p5, 2), (p13, 1), (p3559, 1)]
private def p66190303 := certified 66190303 3
  [(p2, 1), (p3, 2), (p3677239, 1)]
private def p71288717 := certified 71288717 2
  [(p2, 2), (p31, 1), (p257, 1), (p2237, 1)]
private def p133928917 := certified 133928917 6
  [(p2, 2), (p3, 1), (p11, 1), (p61, 1), (p16633, 1)]
private def p139578643 := certified 139578643 3
  [(p2, 1), (p3, 2), (p7, 1), (p109, 1), (p10163, 1)]
private def p142467079 := certified 142467079 3
  [(p2, 1), (p3, 1), (p13, 1), (p1826501, 1)]
private def p142577423 := certified 142577423 5
  [(p2, 1), (p13, 1), (p43, 1), (p127529, 1)]
private def p152428343 := certified 152428343 5
  [(p2, 1), (p11, 1), (p89, 1), (p77849, 1)]
private def p199396147 := certified 199396147 2
  [(p2, 1), (p3, 1), (p19, 1), (p1749089, 1)]
private def p273498761 := certified 273498761 6
  [(p2, 3), (p5, 1), (p1171, 1), (p5839, 1)]
private def p285154817 := certified 285154817 3
  [(p2, 9), (p556943, 1)]
private def p298586077 := certified 298586077 2
  [(p2, 2), (p3, 1), (p24882173, 1)]
private def p319995469 := certified 319995469 6
  [(p2, 2), (p3, 3), (p13, 1), (p59, 1), (p3863, 1)]
private def p433601009 := certified 433601009 3
  [(p2, 4), (p179, 1), (p151397, 1)]
private def p501715673 := certified 501715673 3
  [(p2, 3), (p19, 1), (p631, 1), (p5231, 1)]
private def p558314573 := certified 558314573 2
  [(p2, 2), (p139578643, 1)]
private def p570309617 := certified 570309617 3
  [(p2, 4), (p163, 1), (p218677, 1)]
private def p642589399 := certified 642589399 3
  [(p2, 1), (p3, 2), (p11, 1), (p3245401, 1)]
private def p707136929 := certified 707136929 3
  [(p2, 5), (p29, 1), (p762001, 1)]
private def p802403633 := certified 802403633 3
  [(p2, 4), (p79, 1), (p139, 1), (p4567, 1)]
private def p803573503 := certified 803573503 3
  [(p2, 1), (p3, 1), (p133928917, 1)]
private def p1140619231 := certified 1140619231 6
  [(p2, 1), (p3, 2), (p5, 1), (p229, 1), (p55343, 1)]
private def p1363396499 := certified 1363396499 2
  [(p2, 1), (p17, 1), (p37, 1), (p97, 1), (p11173, 1)]
private def p2003903749 := certified 2003903749 6
  [(p2, 2), (p3, 2), (p7, 1), (p11, 2), (p65719, 1)]
private def p2047772231 := certified 2047772231 13
  [(p2, 1), (p5, 1), (p7, 2), (p17, 1), (p43, 1), (p5717, 1)]
private def p2281238461 := certified 2281238461 6
  [(p2, 2), (p3, 2), (p5, 1), (p229, 1), (p55343, 1)]
private def p4562476909 := certified 4562476909 17
  [(p2, 2), (p3, 1), (p11, 1), (p131, 1), (p263849, 1)]
private def p5952687833 := certified 5952687833 3
  [(p2, 3), (p7, 1), (p13, 1), (p8176769, 1)]
private def p9124953811 := certified 9124953811 3
  [(p2, 1), (p3, 1), (p5, 1), (p7, 1), (p127, 1), (p342143, 1)]
private def p9151905673 := certified 9151905673 15
  [(p2, 3), (p3, 2), (p7, 1), (p13, 2), (p139, 1), (p773, 1)]
private def p12642713101 := certified 12642713101 2
  [(p2, 2), (p3, 2), (p5, 2), (p14047459, 1)]
private def p12857176049 := certified 12857176049 3
  [(p2, 4), (p803573503, 1)]
private def p12910470043 := certified 12910470043 2
  [(p2, 1), (p3, 1), (p73, 1), (p1151, 1), (p25609, 1)]
private def p16364638163 := certified 16364638163 2
  [(p2, 1), (p131, 1), (p62460451, 1)]
private def p18249907619 := certified 18249907619 2
  [(p2, 1), (p41, 2), (p5428289, 1)]
private def p22948423669 := certified 22948423669 2
  [(p2, 2), (p3, 2), (p19, 1), (p33550327, 1)]
private def p36499815229 := certified 36499815229 2
  [(p2, 2), (p3, 1), (p12197, 1), (p249377, 1)]
private def p49101976549 := certified 49101976549 2
  [(p2, 2), (p3, 3), (p17021, 1), (p26711, 1)]
private def p57678720331 := certified 57678720331 3
  [(p2, 1), (p3, 1), (p5, 1), (p7, 1), (p11, 1), (p461, 1), (p54163, 1)]
private def p65918537521 := certified 65918537521 23
  [(p2, 4), (p3, 1), (p5, 1), (p11, 1), (p461, 1), (p54163, 1)]
private def p72999630437 := certified 72999630437 2
  [(p2, 2), (p17, 1), (p409, 1), (p2624753, 1)]
private def p111237532067 := certified 111237532067 2
  [(p2, 1), (p31, 1), (p307, 1), (p5844149, 1)]
private def p132362322353 := certified 132362322353 3
  [(p2, 4), (p13, 2), (p1447, 1), (p33829, 1)]
private def p145999260863 := certified 145999260863 5
  [(p2, 1), (p7, 1), (p13, 1), (p41, 1), (p251, 1), (p77951, 1)]
private def p147621074399 := certified 147621074399 7
  [(p2, 1), (p7, 1), (p1123, 1), (p9389459, 1)]
private def p150443515067 := certified 150443515067 2
  [(p2, 1), (p13, 2), (p41, 1), (p67, 1), (p311, 1), (p521, 1)]
private def p291998521691 := certified 291998521691 6
  [(p2, 1), (p5, 1), (p1283, 1), (p22759043, 1)]
private def p490979451881 := certified 490979451881 3
  [(p2, 3), (p5, 1), (p12073, 1), (p1016689, 1)]
private def p583997043373 := certified 583997043373 2
  [(p2, 2), (p3, 1), (p97, 1), (p501715673, 1)]
private def p1032837603439 := certified 1032837603439 6
  [(p2, 1), (p3, 1), (p397, 1), (p433601009, 1)]
private def p1167994086703 := certified 1167994086703 3
  [(p2, 1), (p3, 1), (p107, 1), (p2543, 1), (p715417, 1)]
private def p1167994086739 := certified 1167994086739 2
  [(p2, 1), (p3, 1), (p17, 1), (p173, 1), (p66190303, 1)]
private def p1215473521121 := certified 1215473521121 3
  [(p2, 5), (p5, 1), (p2593, 1), (p2929699, 1)]
private def p2076433931917 := certified 2076433931917 2
  [(p2, 2), (p3, 2), (p57678720331, 1)]
private def p2335988173433 := certified 2335988173433 3
  [(p2, 3), (p523, 1), (p558314573, 1)]
private def p3197930333641 := certified 3197930333641 11
  [(p2, 3), (p3, 1), (p5, 1), (p7, 2), (p821, 1), (p662443, 1)]
private def p4671976346861 := certified 4671976346861 2
  [(p2, 2), (p5, 1), (p19, 1), (p39041, 1), (p314917, 1)]
private def p9343952693639 := certified 9343952693639 7
  [(p2, 1), (p15647, 1), (p298586077, 1)]
private def p18687905387257 := certified 18687905387257 11
  [(p2, 3), (p3, 1), (p7, 1), (p111237532067, 1)]
private def p37375810774451 := certified 37375810774451 2
  [(p2, 1), (p5, 2), (p89, 1), (p97, 1), (p317, 1), (p273149, 1)]
private def p37375810774507 := certified 37375810774507 5
  [(p2, 1), (p3, 2), (p2076433931917, 1)]
private def p74751621548887 := certified 74751621548887 6
  [(p2, 1), (p3, 2), (p17, 1), (p19, 1), (p12857176049, 1)]
private def p74751621548993 := certified 74751621548993 3
  [(p2, 6), (p1167994086703, 1)]
private def p149503243097941 := certified 149503243097941 2
  [(p2, 2), (p3, 1), (p5, 1), (p193, 1), (p12910470043, 1)]
private def p299006486195789 := certified 299006486195789 2
  [(p2, 2), (p7, 1), (p73, 2), (p2003903749, 1)]
private def p598012972391189 := certified 598012972391189 2
  [(p2, 2), (p829, 1), (p21701, 1), (p8310293, 1)]
private def p598012972391339 := certified 598012972391339 2
  [(p2, 1), (p7, 1), (p373, 1), (p232103, 1), (p493393, 1)]
private def p598012972391533 := certified 598012972391533 7
  [(p2, 2), (p3, 1), (p41, 1), (p1215473521121, 1)]
private def p1196025944783051 := certified 1196025944783051 2
  [(p2, 1), (p5, 2), (p19, 1), (p1433, 1), (p16139, 1), (p54437, 1)]
private def p2392051889566021 := certified 2392051889566021 6
  [(p2, 2), (p3, 1), (p5, 1), (p11, 1), (p223, 1), (p587, 1), (p1223, 1), (p22639, 1)]
private def p4784103779132017 := certified 4784103779132017 5
  [(p2, 4), (p3, 2), (p2329331, 1), (p14262869, 1)]
private def p9568207558263649 := certified 9568207558263649 43
  [(p2, 5), (p3, 1), (p7, 1), (p149, 1), (p10861, 1), (p8798431, 1)]
private def p19136415116527201 := certified 19136415116527201 14
  [(p2, 5), (p3, 2), (p5, 2), (p199, 1), (p593, 1), (p22522693, 1)]
private def p38272830233048321 := certified 38272830233048321 3
  [(p2, 8), (p5, 1), (p7, 1), (p13, 1), (p241, 1), (p1363396499, 1)]
private def p76545660466095361 := certified 76545660466095361 11
  [(p2, 8), (p3, 1), (p5, 1), (p67, 1), (p463, 1), (p642589399, 1)]
private def p153091320932183297 := certified 153091320932183297 3
  [(p2, 8), (p13, 1), (p57329, 1), (p802403633, 1)]
private def p306182641864365569 := certified 306182641864365569 3
  [(p2, 9), (p598012972391339, 1)]
private def p612365283728716801 := certified 612365283728716801 11
  [(p2, 10), (p3, 1), (p5, 2), (p53, 1), (p150443515067, 1)]
private def p1224730567457433601 := certified 1224730567457433601 7
  [(p2, 11), (p3, 1), (p5, 2), (p53, 1), (p150443515067, 1)]
private def p2449461134914846721 := certified 2449461134914846721 3
  [(p2, 15), (p5, 1), (p98081, 1), (p152428343, 1)]
private def p4898922269829431297 := certified 4898922269829431297 3
  [(p2, 16), (p6789941, 1), (p11009171, 1)]
private def p9797844539658649601 := certified 9797844539658649601 3
  [(p2, 14), (p5, 2), (p7, 1), (p17, 1), (p68917, 1), (p2916737, 1)]
private def p19595689079316971521 := certified 19595689079316971521 7
  [(p2, 15), (p3, 1), (p5, 1), (p541, 1), (p2531, 1), (p29115881, 1)]
private def p39191378158631059457 := certified 39191378158631059457 3
  [(p2, 16), (p19, 1), (p47, 1), (p2297, 1), (p9631, 1), (p30271, 1)]
private def p78382756317261463553 := certified 78382756317261463553 3
  [(p2, 21), (p37375810774451, 1)]
private def p156765512634520043521 := certified 156765512634520043521 26
  [(p2, 18), (p3, 2), (p5, 1), (p7, 1), (p353, 1), (p3371, 1), (p1595389, 1)]
private def p313531025269031698433 := certified 313531025269031698433 3
  [(p2, 19), (p598012972391189, 1)]
private def p627062050538055008257 := certified 627062050538055008257 7
  [(p2, 20), (p3, 1), (p193, 1), (p1032837603439, 1)]
private def p1254124101076110016513 := certified 1254124101076110016513 7
  [(p2, 21), (p3, 1), (p193, 1), (p1032837603439, 1)]
private def p2508248202152173895681 := certified 2508248202152173895681 3
  [(p2, 23), (p5, 1), (p7, 2), (p131, 1), (p907, 1), (p1303, 1), (p7883, 1)]
private def p5016496404304339402753 := certified 5016496404304339402753 5
  [(p2, 23), (p3, 2), (p67, 1), (p197933, 1), (p5010431, 1)]
private def p10032992808608544587777 := certified 10032992808608544587777 3
  [(p2, 24), (p23, 1), (p12697, 1), (p2047772231, 1)]
private def p20065985617216149651457 := certified 20065985617216149651457 5
  [(p2, 25), (p3, 3), (p13, 1), (p209431, 1), (p8135093, 1)]
private def p40131971234431695323137 := certified 40131971234431695323137 10
  [(p2, 28), (p3, 2), (p101, 1), (p2969, 1), (p55395761, 1)]
private def p80263942468859632549889 := certified 80263942468859632549889 3
  [(p2, 30), (p74751621548887, 1)]
private def p160527884937709064552449 := certified 160527884937709064552449 11
  [(p2, 29), (p3, 1), (p7, 1), (p29, 1), (p490979451881, 1)]
private def p321055769875393969913857 := certified 321055769875393969913857 5
  [(p2, 29), (p3, 1), (p33487, 1), (p5952687833, 1)]
private def p642111539750749285122049 := certified 642111539750749285122049 34
  [(p2, 30), (p3, 1), (p11, 1), (p13, 1), (p23, 1), (p179, 1), (p313, 1), (p757, 1), (p1429, 1)]
private def p1284223079501492127793153 := certified 1284223079501492127793153 11
  [(p2, 32), (p3, 1), (p7, 4), (p19, 1), (p1373, 1), (p1591267, 1)]
private def p2568446159002894061273089 := certified 2568446159002894061273089 37
  [(p2, 32), (p3, 2), (p7, 1), (p5651, 1), (p19717, 1), (p85193, 1)]
private def p5136892318005762352742401 := certified 5136892318005762352742401 14
  [(p2, 34), (p3, 1), (p5, 2), (p113, 1), (p101839, 1), (p346439, 1)]
private def p10273784636011421626269697 := certified 10273784636011421626269697 5
  [(p2, 39), (p3, 3), (p11, 1), (p683, 1), (p1181, 1), (p78007, 1)]
private def p20547569272021709381173249 := certified 20547569272021709381173249 37
  [(p2, 35), (p3, 1), (p7, 1), (p11, 1), (p1474313, 1), (p1755937, 1)]
private def p41095138544040395105370113 := certified 41095138544040395105370113 3
  [(p2, 36), (p11, 1), (p17, 1), (p3197930333641, 1)]
private def p82190277088079003504345089 := certified 82190277088079003504345089 13
  [(p2, 38), (p3, 2), (p251, 1), (p132362322353, 1)]
private def p164380554176155533107527681 := certified 164380554176155533107527681 13
  [(p2, 38), (p3, 2), (p5, 1), (p11, 1), (p47, 1), (p98213, 1), (p261721, 1)]
private def p328761108352307767680172033 := certified 328761108352307767680172033 5
  [(p2, 39), (p3, 1), (p23, 1), (p947, 1), (p9151905673, 1)]
private def p657522216704440713011527681 := certified 657522216704440713011527681 13
  [(p2, 43), (p3, 1), (p5, 1), (p7, 2), (p11, 1), (p17, 1), (p821, 1), (p662443, 1)]
private def p1315044433408793465092833281 := certified 1315044433408793465092833281 3
  [(p2, 45), (p5, 1), (p37489, 1), (p199396147, 1)]
private def p2630088866817446192697311233 := certified 2630088866817446192697311233 11
  [(p2, 46), (p3, 1), (p157, 1), (p557, 1), (p142467079, 1)]
private def p5260177733634707667441156097 := certified 5260177733634707667441156097 5
  [(p2, 43), (p3, 1), (p13, 1), (p379, 1), (p2287, 1), (p17690521, 1)]
private def p10520355467269257005207912449 := certified 10520355467269257005207912449 7
  [(p2, 45), (p3, 1), (p17, 1), (p8291, 1), (p707136929, 1)]
private def p21040710934538197351067025409 := certified 21040710934538197351067025409 11
  [(p2, 45), (p3, 1), (p728843, 1), (p273498761, 1)]
private def p42081421869072383683715923969 := certified 42081421869072383683715923969 13
  [(p2, 50), (p3, 4), (p7, 1), (p65918537521, 1)]
private def p84162843738144345154966781953 := certified 84162843738144345154966781953 5
  [(p2, 47), (p3, 1), (p13, 1), (p937, 1), (p16364638163, 1)]
private def p168325687476277994260818558977 := certified 168325687476277994260818558977 3
  [(p2, 48), (p11, 1), (p23, 1), (p103, 1), (p22948423669, 1)]
private def p336651374952516582024897626113 := certified 336651374952516582024897626113 5
  [(p2, 49), (p3, 1), (p15767, 1), (p12642713101, 1)]
private def p673302749905002764752310501377 := certified 673302749905002764752310501377 10
  [(p2, 51), (p3, 1), (p17, 1), (p1087, 1), (p6709, 1), (p803939, 1)]
private def p1346605499809949234509278871553 := certified 1346605499809949234509278871553 3
  [(p2, 51), (p4051, 1), (p147621074399, 1)]
private def p2693210999619821907824892444673 := certified 2693210999619821907824892444673 7
  [(p2, 54), (p3, 2), (p151, 1), (p4007, 1), (p27454391, 1)]
private def p5386421999239094376495245688833 := certified 5386421999239094376495245688833 3
  [(p2, 53), (p19, 1), (p641, 1), (p49101976549, 1)]
private def p10772843998476423341936562143233 := certified 10772843998476423341936562143233 5
  [(p2, 54), (p3, 1), (p137, 1), (p4547, 1), (p319995469, 1)]

private theorem row1_0 : 11 ≤ T 1 0 := by
  unfold T start
  rw [starts_two]
  decide

set_option maxRecDepth 20000 in
private theorem row1_20 :
    8911103 ≤ T 1 20 :=
  short_bound
    [p19, p37, p73,
     p139, p277, p547,
     p1093, p2179, p4357,
     p8713, p17419, p34819,
     p69623, p139241, p278479,
     p556957, p1113899, p2227789,
     p4455569, p8911103]
    (by decide +kernel) row1_0

set_option maxRecDepth 20000 in
private theorem row1_40 :
    9343952693639 ≤ T 1 40 :=
  short_bound
    [p17822183, p35644363, p71288717,
     p142577423, p285154817, p570309617,
     p1140619231, p2281238461, p4562476909,
     p9124953811, p18249907619, p36499815229,
     p72999630437, p145999260863, p291998521691,
     p583997043373, p1167994086739, p2335988173433,
     p4671976346861, p9343952693639]
    (by decide +kernel) row1_20

set_option maxRecDepth 20000 in
private theorem row1_60 :
    9797844539658649601 ≤ T 1 60 :=
  short_bound
    [p18687905387257, p37375810774507, p74751621548993,
     p149503243097941, p299006486195789, p598012972391533,
     p1196025944783051, p2392051889566021, p4784103779132017,
     p9568207558263649, p19136415116527201, p38272830233048321,
     p76545660466095361, p153091320932183297, p306182641864365569,
     p612365283728716801, p1224730567457433601, p2449461134914846721,
     p4898922269829431297, p9797844539658649601]
    (by decide +kernel) row1_40

set_option maxRecDepth 20000 in
private theorem row1_80 :
    10273784636011421626269697 ≤ T 1 80 :=
  short_bound
    [p19595689079316971521, p39191378158631059457, p78382756317261463553,
     p156765512634520043521, p313531025269031698433, p627062050538055008257,
     p1254124101076110016513, p2508248202152173895681, p5016496404304339402753,
     p10032992808608544587777, p20065985617216149651457, p40131971234431695323137,
     p80263942468859632549889, p160527884937709064552449, p321055769875393969913857,
     p642111539750749285122049, p1284223079501492127793153, p2568446159002894061273089,
     p5136892318005762352742401, p10273784636011421626269697]
    (by decide +kernel) row1_60

set_option maxRecDepth 20000 in
private theorem row1_100 :
    10772843998476423341936562143233 ≤ T 1 100 :=
  short_bound
    [p20547569272021709381173249, p41095138544040395105370113, p82190277088079003504345089,
     p164380554176155533107527681, p328761108352307767680172033, p657522216704440713011527681,
     p1315044433408793465092833281, p2630088866817446192697311233, p5260177733634707667441156097,
     p10520355467269257005207912449, p21040710934538197351067025409, p42081421869072383683715923969,
     p84162843738144345154966781953, p168325687476277994260818558977, p336651374952516582024897626113,
     p673302749905002764752310501377, p1346605499809949234509278871553, p2693210999619821907824892444673,
     p5386421999239094376495245688833, p10772843998476423341936562143233]
    (by decide +kernel) row1_80

set_option maxRecDepth 20000 in
private theorem row1_125 :
    361476661393169116528393897219666739201 ≤ T 1 125 :=
  long_bound (j := 54)
    [(598012972390145, 3), (598012972390138, 3), (598012972390109, 3),
     (598012972390105, 3), (598012972390089, 5), (598012972390065, 11),
     (598012972390040, 3), (598012972390023, 5), (598012972390016, 3),
     (598012972389975, 7), (598012972389960, 7), (598012972389948, 5),
     (598012972389947, 3), (598012972389927, 5), (598012972389915, 7),
     (598012972389904, 3), (598012972389902, 3), (598012972389865, 3),
     (598012972389833, 3), (598012972389832, 3), (598012972389824, 3),
     (598012972389813, 7), (598012972389776, 3), (598012972389655, 3),
     (598012972389650, 3)]
    (by decide +kernel) row1_100

set_option maxRecDepth 20000 in
private theorem row1_150 :
    12129144054279333280516406752214233122076622849 ≤ T 1 150 :=
  long_bound (j := 79)
    [(598012972389633, 7), (598012972389579, 7), (598012972389565, 3),
     (598012972389564, 5), (598012972389492, 5), (598012972389435, 7),
     (598012972389328, 3), (598012972389320, 3), (598012972389145, 3),
     (598012972389024, 7), (598012972389010, 3), (598012972388964, 5),
     (598012972388958, 11), (598012972388940, 11), (598012972388917, 3),
     (598012972388754, 5), (598012972388752, 3), (598012972388676, 5),
     (598012972388673, 5), (598012972388661, 7), (598012972388532, 5),
     (598012972388523, 5), (598012972388448, 5), (598012972388435, 3),
     (598012972388428, 3)]
    (by decide +kernel) row1_125

set_option maxRecDepth 20000 in
private theorem row1_175 :
    406986539386637505106631780877289340995189733402345473 ≤ T 1 175 :=
  long_bound (j := 104)
    [(598012972388414, 3), (598012972388122, 3), (598012972388049, 5),
     (598012972388023, 3), (598012972388015, 3), (598012972387978, 3),
     (598012972387964, 3), (598012972387846, 3), (598012972387826, 3),
     (598012972387803, 5), (598012972387794, 5), (598012972387788, 11),
     (598012972387700, 3), (598012972387612, 3), (598012972387602, 5),
     (598012972387573, 3), (598012972387500, 11), (598012972387473, 5),
     (598012972387434, 5), (598012972387377, 5), (598012972387301, 3),
     (598012972387264, 3), (598012972387254, 5), (598012972387251, 5),
     (598012972387131, 5)]
    (by decide +kernel) row1_150

set_option maxRecDepth 20000 in
private theorem row1_200 :
    13656202160714056426893045643388847735774306391590821347459073 ≤ T 1 200 :=
  long_bound (j := 129)
    [(598012972387084, 3), (598012972387074, 5), (598012972386960, 7),
     (598012972386926, 3), (598012972386903, 5), (598012972386816, 13),
     (598012972386615, 7), (598012972386524, 3), (598012972386354, 5),
     (598012972386290, 3), (598012972386238, 3), (598012972386236, 3),
     (598012972386208, 3), (598012972386137, 3), (598012972386048, 7),
     (598012972385990, 3), (598012972385979, 5), (598012972385696, 3),
     (598012972385488, 3), (598012972385439, 17), (598012972385295, 7),
     (598012972385252, 3), (598012972385128, 3), (598012972385084, 3),
     (598012972384933, 3)]
    (by decide +kernel) row1_175

set_option maxRecDepth 20000 in
private theorem row1_225 :
    458226106778796532376793614725514626587760976904146291668364663193601 ≤ T 1 225 :=
  long_bound (j := 154)
    [(598012972384926, 11), (598012972384822, 3), (598012972384746, 5),
     (598012972384687, 3), (598012972384662, 5), (598012972384612, 3),
     (598012972384428, 5), (598012972384423, 3), (598012972384401, 11),
     (598012972384332, 5), (598012972384220, 3), (598012972384179, 5),
     (598012972384170, 17), (598012972384108, 3), (598012972384098, 5),
     (598012972383945, 13), (598012972383902, 3), (598012972383666, 5),
     (598012972383641, 3), (598012972383640, 3), (598012972383590, 3),
     (598012972383565, 3), (598012972383549, 7), (598012972383457, 3),
     (598012972383450, 7)]
    (by decide +kernel) row1_200

set_option maxRecDepth 20000 in
private theorem row1_250 :
    15375516740479565637081319923950365219820025165119316978272400506842049937409 ≤ T 1 250 :=
  long_bound (j := 179)
    [(598012972383292, 3), (598012972383255, 7), (598012972383238, 3),
     (598012972383179, 3), (598012972382868, 11), (598012972382855, 3),
     (598012972382805, 11), (598012972382582, 3), (598012972382562, 5),
     (598012972382541, 5), (598012972382478, 5), (598012972382289, 5),
     (598012972382142, 5), (598012972382133, 5), (598012972382097, 11),
     (598012972381949, 3), (598012972381938, 7), (598012972381721, 3),
     (598012972381680, 7), (598012972381664, 3), (598012972381645, 3),
     (598012972381574, 3), (598012972381533, 5), (598012972381481, 3),
     (598012972381338, 11)]
    (by decide +kernel) row1_225

set_option maxRecDepth 20000 in
private theorem row1_275 :
    515916730931541404324710559322583854632873922342722544807035238976737957314379644929 ≤ T 1 275 :=
  long_bound (j := 204)
    [(598012972380879, 7), (598012972380823, 3), (598012972380755, 3),
     (598012972380678, 7), (598012972380665, 3), (598012972380540, 17),
     (598012972380509, 3), (598012972380426, 5), (598012972380381, 5),
     (598012972380354, 5), (598012972380347, 3), (598012972380325, 3),
     (598012972380230, 3), (598012972380187, 3), (598012972380077, 3),
     (598012972379991, 5), (598012972379901, 5), (598012972379874, 5),
     (598012972379571, 13), (598012972379565, 7), (598012972379495, 3),
     (598012972379463, 5), (598012972379385, 7), (598012972379361, 5),
     (598012972379319, 11)]
    (by decide +kernel) row1_250

set_option maxRecDepth 20000 in
private theorem row1_300 :
    17311292865631840534445425166501323972259936125805494186743762722926874685787275081094791169 ≤ T 1 300 :=
  long_bound (j := 229)
    [(598012972379307, 11), (598012972379282, 3), (598012972379250, 7),
     (598012972379246, 3), (598012972378983, 5), (598012972378890, 11),
     (598012972378846, 3), (598012972378689, 19), (598012972378309, 3),
     (598012972378172, 3), (598012972378111, 3), (598012972377975, 17),
     (598012972377775, 3), (598012972377752, 3), (598012972377660, 11),
     (598012972377629, 3), (598012972377564, 5), (598012972377375, 7),
     (598012972377361, 3), (598012972377336, 5), (598012972377042, 13),
     (598012972376964, 5), (598012972376947, 3), (598012972376925, 17),
     (598012972376802, 7)]
    (by decide +kernel) row1_275

set_option maxRecDepth 20000 in
private theorem row1_325 :
    580870599289393547343538100022907455348761220884515558990525845635351042422061218081696858710736897 ≤ T 1 325 :=
  long_bound (j := 254)
    [(598012972376577, 5), (598012972376442, 5), (598012972376348, 3),
     (598012972376073, 5), (598012972376022, 5), (598012972375995, 7),
     (598012972375823, 3), (598012972375768, 3), (598012972375755, 11),
     (598012972375726, 3), (598012972375673, 3), (598012972375557, 7),
     (598012972375452, 5), (598012972375335, 7), (598012972375074, 7),
     (598012972375060, 3), (598012972374984, 5), (598012972374855, 11),
     (598012972374681, 5), (598012972374624, 5), (598012972374542, 3),
     (598012972374510, 13), (598012972374363, 5), (598012972374324, 5),
     (598012972374192, 5)]
    (by decide +kernel) row1_300

set_option maxRecDepth 20000 in
private theorem row1_350 :
    19490783024562804153690997527754709956366795277021162570752901263285028018297453706202202737230549941747713 ≤ T 1 350 :=
  long_bound (j := 279)
    [(598012972374127, 3), (598012972373849, 3), (598012972373845, 3),
     (598012972373762, 3), (598012972373757, 5), (598012972373489, 3),
     (598012972373457, 11), (598012972373442, 5), (598012972373388, 7),
     (598012972373220, 29), (598012972373019, 5), (598012972372929, 5),
     (598012972372636, 3), (598012972372563, 5), (598012972372365, 7),
     (598012972372254, 5), (598012972372222, 3), (598012972372095, 17),
     (598012972372030, 3), (598012972371755, 3), (598012972371703, 3),
     (598012972371549, 11), (598012972371549, 5), (598012972371501, 11),
     (598012972371357, 5)]
    (by decide +kernel) row1_325

set_option maxRecDepth 20000 in
private theorem row1_375 :
    654002153621037017824405409967116796938556227472142170898510896053223792882663549432157962932310899299998622547969 ≤ T 1 375 :=
  long_bound (j := 304)
    [(598012972371270, 7), (598012972371210, 7), (598012972371119, 3),
     (598012972371088, 3), (598012972370664, 7), (598012972370559, 5),
     (598012972370480, 3), (598012972370452, 3), (598012972370189, 3),
     (598012972369813, 3), (598012972369677, 5), (598012972369470, 17),
     (598012972369341, 5), (598012972369254, 5), (598012972369191, 7),
     (598012972369135, 3), (598012972369079, 3), (598012972369000, 3),
     (598012972368779, 3), (598012972368618, 7), (598012972368533, 3),
     (598012972368504, 5), (598012972368492, 5), (598012972368471, 5),
     (598012972368239, 3)]
    (by decide +kernel) row1_350

set_option maxRecDepth 20000 in
private theorem row1_400 :
    21944670791391232364197458762411990661632551060281147961444857963051700539050123328199820519897018665688405500647922728961 ≤ T 1 400 :=
  long_bound (j := 329)
    [(598012972367934, 5), (598012972367465, 3), (598012972367443, 3),
     (598012972367349, 13), (598012972367337, 7), (598012972367294, 3),
     (598012972367172, 5), (598012972367073, 5), (598012972367002, 3),
     (598012972366824, 5), (598012972366153, 3), (598012972366103, 3),
     (598012972365768, 5), (598012972365741, 7), (598012972365738, 41),
     (598012972365665, 3), (598012972365283, 3), (598012972365041, 3),
     (598012972365016, 3), (598012972365011, 3), (598012972364907, 7),
     (598012972364867, 3), (598012972364793, 7), (598012972364541, 5),
     (598012972364440, 3)]
    (by decide +kernel) row1_375

set_option maxRecDepth 20000 in
private theorem row1_425 :
    736340963827536651976863819770352939628727100994234116754787489869685942192832729257731212874354217889339638348604032610646097921 ≤ T 1 425 :=
  long_bound (j := 354)
    [(598012972364439, 5), (598012972364355, 13), (598012972364123, 3),
     (598012972364010, 17), (598012972363556, 3), (598012972363473, 7),
     (598012972363469, 3), (598012972363360, 3), (598012972363356, 7),
     (598012972363191, 5), (598012972363158, 5), (598012972362888, 5),
     (598012972362825, 11), (598012972362690, 7), (598012972362549, 7),
     (598012972362414, 5), (598012972362290, 3), (598012972362241, 3),
     (598012972362135, 7), (598012972361898, 5), (598012972361889, 5),
     (598012972361737, 3), (598012972361241, 5), (598012972360905, 11),
     (598012972360715, 3)]
    (by decide +kernel) row1_400

set_option maxRecDepth 20000 in
private theorem row1_450 :
    24707502799407835151710818932357097033099660815679097270548911164907471780442686269681139931231621447065505842231372828640987333806522369 ≤ T 1 450 :=
  long_bound (j := 379)
    [(598012972360698, 17), (598012972360496, 3), (598012972360459, 3),
     (598012972360344, 5), (598012972360336, 3), (598012972360215, 7),
     (598012972359909, 5), (598012972359846, 13), (598012972359747, 5),
     (598012972359516, 5), (598012972359267, 17), (598012972359237, 5),
     (598012972359058, 3), (598012972358805, 19), (598012972358458, 3),
     (598012972358312, 3), (598012972358118, 7), (598012972358114, 3),
     (598012972358010, 13), (598012972357781, 3), (598012972357687, 3),
     (598012972357671, 5), (598012972357440, 13), (598012972357019, 3),
     (598012972356898, 3)]
    (by decide +kernel) row1_425

set_option maxRecDepth 30000 in
private theorem row1_475 : 1224730567386922455*2^418+1 ≤ T 1 475 :=
  long_bound (j := 393)
    [(1224730567386926818,3),(1224730567386926792,3),(1224730567386926790,11),(1224730567386926459,3),
     (1224730567386926448,5),(1224730567386926376,11),(1224730567386926308,3),(1224730567386926124,11),
     (1224730567386925980,11),(1224730567386925865,3),(1224730567386925521,5),(1224730567386925320,23),
     (1224730567386925312,3),(1224730567386925241,3),(1224730567386924760,3),(1224730567386924564,7),
     (1224730567386924499,3),(1224730567386923804,3),(1224730567386923743,3),(1224730567386923688,5),
     (1224730567386923320,3),(1224730567386922931,3),(1224730567386922915,3),(1224730567386922569,11),
     (1224730567386922455,7)]
    (by decide +kernel) row1_450

set_option maxRecDepth 30000 in
private theorem row1_500 : 1224730567386918414*2^443+1 ≤ T 1 500 :=
  long_bound (j := 418)
    [(1224730567386921734,3),(1224730567386921460,3),(1224730567386921383,3),(1224730567386921112,3),
     (1224730567386921036,11),(1224730567386920911,3),(1224730567386920741,3),(1224730567386920668,3),
     (1224730567386920336,3),(1224730567386920308,3),(1224730567386920004,7),(1224730567386919864,3),
     (1224730567386919611,7),(1224730567386919521,5),(1224730567386919464,17),(1224730567386919407,7),
     (1224730567386919091,3),(1224730567386919056,5),(1224730567386919053,5),(1224730567386918988,3),
     (1224730567386918981,23),(1224730567386918892,3),(1224730567386918686,3),(1224730567386918540,11),
     (1224730567386918414,5)]
    (by decide +kernel) row1_475

set_option maxRecDepth 30000 in
private theorem row1_525 : 1224730567386914068*2^468+1 ≤ T 1 525 :=
  long_bound (j := 443)
    [(1224730567386918310,3),(1224730567386918276,5),(1224730567386918144,5),(1224730567386918104,3),
     (1224730567386917955,23),(1224730567386917474,3),(1224730567386917049,5),(1224730567386916940,3),
     (1224730567386916515,13),(1224730567386916271,3),(1224730567386916150,3),(1224730567386916080,7),
     (1224730567386915933,11),(1224730567386915804,11),(1224730567386915703,3),(1224730567386915500,3),
     (1224730567386915495,11),(1224730567386915471,5),(1224730567386915349,3),(1224730567386915201,11),
     (1224730567386914995,3),(1224730567386914826,5),(1224730567386914778,5),(1224730567386914741,3),
     (1224730567386914068,3)]
    (by decide +kernel) row1_500

set_option maxRecDepth 30000 in
private theorem row1_550 : 1224730567386908583*2^493+1 ≤ T 1 550 :=
  long_bound (j := 468)
    [(1224730567386913494,31),(1224730567386913414,3),(1224730567386913410,7),(1224730567386913158,17),
     (1224730567386912914,3),(1224730567386912748,3),(1224730567386912564,5),(1224730567386912126,5),
     (1224730567386911721,5),(1224730567386911407,3),(1224730567386910760,3),(1224730567386910587,5),
     (1224730567386910388,3),(1224730567386910170,11),(1224730567386909921,7),(1224730567386909798,23),
     (1224730567386909051,5),(1224730567386908964,5),(1224730567386908870,3),(1224730567386908862,5),
     (1224730567386908846,3),(1224730567386908839,3),(1224730567386908751,7),(1224730567386908610,17),
     (1224730567386908583,5)]
    (by decide +kernel) row1_525

set_option maxRecDepth 30000 in
private theorem row1_575 : 1224730567386902755*2^518+1 ≤ T 1 575 :=
  long_bound (j := 493)
    [(1224730567386908190,11),(1224730567386907859,3),(1224730567386907648,3),(1224730567386907491,5),
     (1224730567386907059,5),(1224730567386906789,5),(1224730567386906562,3),(1224730567386906290,3),
     (1224730567386906190,3),(1224730567386905667,5),(1224730567386905556,5),(1224730567386905384,3),
     (1224730567386905160,7),(1224730567386905156,3),(1224730567386905013,7),(1224730567386904739,3),
     (1224730567386904552,3),(1224730567386904002,5),(1224730567386903811,3),(1224730567386903539,3),
     (1224730567386903345,7),(1224730567386902900,3),(1224730567386902826,5),(1224730567386902780,3),
     (1224730567386902755,3)]
    (by decide +kernel) row1_550

set_option maxRecDepth 30000 in
private theorem row1_600 : 1224730567386898374*2^543+1 ≤ T 1 600 :=
  long_bound (j := 518)
    [(1224730567386902634,5),(1224730567386902560,3),(1224730567386902508,5),(1224730567386902427,7),
     (1224730567386902366,3),(1224730567386902328,7),(1224730567386902231,3),(1224730567386902088,5),
     (1224730567386901914,5),(1224730567386901845,7),(1224730567386901338,5),(1224730567386900960,7),
     (1224730567386900696,13),(1224730567386900550,3),(1224730567386900374,3),(1224730567386900373,3),
     (1224730567386899549,3),(1224730567386899460,11),(1224730567386899391,5),(1224730567386899262,13),
     (1224730567386899091,7),(1224730567386898908,11),(1224730567386898623,5),(1224730567386898593,5),
     (1224730567386898374,5)]
    (by decide +kernel) row1_575

set_option maxRecDepth 30000 in
private theorem row1_625 : 1224730567386893293*2^568+1 ≤ T 1 625 :=
  long_bound (j := 543)
    [(1224730567386897963,13),(1224730567386897584,3),(1224730567386897463,3),(1224730567386897402,5),
     (1224730567386897372,5),(1224730567386897236,3),(1224730567386897124,3),(1224730567386896417,3),
     (1224730567386896245,3),(1224730567386896093,3),(1224730567386895743,5),(1224730567386895599,5),
     (1224730567386895455,17),(1224730567386895199,3),(1224730567386895138,3),(1224730567386894804,5),
     (1224730567386894618,7),(1224730567386894506,3),(1224730567386894405,37),(1224730567386894296,3),
     (1224730567386893862,5),(1224730567386893735,3),(1224730567386893458,3),(1224730567386893346,23),
     (1224730567386893293,3)]
    (by decide +kernel) row1_600

set_option maxRecDepth 30000 in
private theorem row1_650 : 1224730567386888288*2^593+1 ≤ T 1 650 :=
  long_bound (j := 568)
    [(1224730567386892440,19),(1224730567386892182,11),(1224730567386892106,3),(1224730567386892015,3),
     (1224730567386891923,3),(1224730567386891607,3),(1224730567386891041,3),(1224730567386890952,5),
     (1224730567386890859,7),(1224730567386890719,3),(1224730567386890681,3),(1224730567386890482,3),
     (1224730567386890354,3),(1224730567386889974,5),(1224730567386889796,3),(1224730567386889731,5),
     (1224730567386889424,3),(1224730567386889233,5),(1224730567386889230,7),(1224730567386889225,3),
     (1224730567386889038,5),(1224730567386888804,5),(1224730567386888692,3),(1224730567386888360,7),
     (1224730567386888288,5)]
    (by decide +kernel) row1_625

set_option maxRecDepth 30000 in
private theorem row1_675 : 1224730567386882780*2^618+1 ≤ T 1 675 :=
  long_bound (j := 593)
    [(1224730567386888139,3),(1224730567386888092,3),(1224730567386887625,7),(1224730567386887435,3),
     (1224730567386887272,3),(1224730567386887102,3),(1224730567386886413,11),(1224730567386885686,3),
     (1224730567386885682,3),(1224730567386885539,3),(1224730567386884941,3),(1224730567386884835,7),
     (1224730567386884820,19),(1224730567386884676,7),(1224730567386884421,5),(1224730567386884399,3),
     (1224730567386884340,7),(1224730567386884091,11),(1224730567386884041,3),(1224730567386883874,3),
     (1224730567386883759,3),(1224730567386883541,3),(1224730567386883047,5),(1224730567386882975,11),
     (1224730567386882780,11)]
    (by decide +kernel) row1_650

set_option maxRecDepth 30000 in
private theorem row1_700 : 1224730567386877124*2^643+1 ≤ T 1 700 :=
  long_bound (j := 618)
    [(1224730567386882767,3),(1224730567386882472,3),(1224730567386882003,5),(1224730567386881835,11),
     (1224730567386881766,7),(1224730567386881628,17),(1224730567386881595,19),(1224730567386881460,7),
     (1224730567386881339,3),(1224730567386881043,7),(1224730567386880928,3),(1224730567386880587,7),
     (1224730567386880400,3),(1224730567386880282,3),(1224730567386880275,11),(1224730567386880024,3),
     (1224730567386879282,5),(1224730567386878650,3),(1224730567386878498,3),(1224730567386878040,13),
     (1224730567386877896,7),(1224730567386877821,5),(1224730567386877698,5),(1224730567386877245,7),
     (1224730567386877124,3)]
    (by decide +kernel) row1_675

set_option maxRecDepth 30000 in
private theorem row1_725 : 1224730567386872035*2^668+1 ≤ T 1 725 :=
  long_bound (j := 643)
    [(1224730567386876840,7),(1224730567386876833,3),(1224730567386876739,3),(1224730567386876720,13),
     (1224730567386876427,3),(1224730567386876393,5),(1224730567386876349,3),(1224730567386876257,3),
     (1224730567386876115,3),(1224730567386875430,11),(1224730567386875404,3),(1224730567386875346,11),
     (1224730567386875326,3),(1224730567386874251,5),(1224730567386874153,3),(1224730567386873099,5),
     (1224730567386872767,3),(1224730567386872676,5),(1224730567386872550,7),(1224730567386872436,7),
     (1224730567386872281,3),(1224730567386872244,11),(1224730567386872215,3),(1224730567386872126,3),
     (1224730567386872035,3)]
    (by decide +kernel) row1_700

set_option maxRecDepth 30000 in
private theorem row1_750 : 1224730567386867443*2^693+1 ≤ T 1 750 :=
  long_bound (j := 668)
    [(1224730567386871926,5),(1224730567386871834,3),(1224730567386871667,3),(1224730567386871582,3),
     (1224730567386871574,3),(1224730567386871504,3),(1224730567386871482,5),(1224730567386871288,3),
     (1224730567386871260,11),(1224730567386871225,3),(1224730567386871022,3),(1224730567386870111,5),
     (1224730567386869888,3),(1224730567386869704,3),(1224730567386869622,5),(1224730567386869398,3),
     (1224730567386869204,3),(1224730567386869190,7),(1224730567386868547,3),(1224730567386868408,3),
     (1224730567386867863,3),(1224730567386867709,3),(1224730567386867576,17),(1224730567386867477,5),
     (1224730567386867443,3)]
    (by decide +kernel) row1_725

set_option maxRecDepth 30000 in
private theorem row1_775 : 1224730567386861304*2^718+1 ≤ T 1 775 :=
  long_bound (j := 693)
    [(1224730567386867319,3),(1224730567386867009,5),(1224730567386866841,5),(1224730567386866240,3),
     (1224730567386865630,3),(1224730567386865617,5),(1224730567386865552,3),(1224730567386865520,3),
     (1224730567386865434,5),(1224730567386865250,3),(1224730567386865188,11),(1224730567386865176,5),
     (1224730567386865113,5),(1224730567386865007,3),(1224730567386864408,11),(1224730567386863903,3),
     (1224730567386863658,5),(1224730567386863576,3),(1224730567386863481,5),(1224730567386863436,5),
     (1224730567386863205,7),(1224730567386863045,3),(1224730567386861853,3),(1224730567386861693,5),
     (1224730567386861304,3)]
    (by decide +kernel) row1_750

set_option maxRecDepth 30000 in
private theorem row1_800 : 1224730567386852135*2^743+1 ≤ T 1 800 :=
  long_bound (j := 718)
    [(1224730567386861194,3),(1224730567386861091,3),(1224730567386861075,7),(1224730567386860859,5),
     (1224730567386860856,23),(1224730567386859182,5),(1224730567386858869,3),(1224730567386857994,5),
     (1224730567386857922,5),(1224730567386857841,5),(1224730567386857610,7),(1224730567386857439,5),
     (1224730567386855921,13),(1224730567386855747,5),(1224730567386855641,3),(1224730567386855585,11),
     (1224730567386855075,17),(1224730567386855022,3),(1224730567386854955,13),(1224730567386854809,3),
     (1224730567386854742,5),(1224730567386853936,3),(1224730567386853209,7),(1224730567386852612,7),
     (1224730567386852135,7)]
    (by decide +kernel) row1_775

set_option maxRecDepth 30000 in
private theorem row1_825 : 1224730567386844438*2^768+1 ≤ T 1 825 :=
  long_bound (j := 743)
    [(1224730567386851907,5),(1224730567386851736,5),(1224730567386850372,3),(1224730567386850179,5),
     (1224730567386850026,5),(1224730567386849548,3),(1224730567386849402,7),(1224730567386848976,7),
     (1224730567386848878,3),(1224730567386848859,11),(1224730567386848485,3),(1224730567386848339,3),
     (1224730567386848151,5),(1224730567386847313,3),(1224730567386847158,5),(1224730567386846741,7),
     (1224730567386846325,3),(1224730567386846123,5),(1224730567386845853,5),(1224730567386845082,5),
     (1224730567386845007,5),(1224730567386844884,7),(1224730567386844617,7),(1224730567386844584,5),
     (1224730567386844438,3)]
    (by decide +kernel) row1_800

set_option maxRecDepth 30000 in
private theorem row1_850 : 1224730567386838434*2^793+1 ≤ T 1 850 :=
  long_bound (j := 768)
    [(1224730567386844404,11),(1224730567386843952,3),(1224730567386843816,7),(1224730567386843643,3),
     (1224730567386843315,7),(1224730567386842784,5),(1224730567386842322,5),(1224730567386842260,3),
     (1224730567386842058,5),(1224730567386841642,3),(1224730567386841376,3),(1224730567386841356,5),
     (1224730567386841163,3),(1224730567386840787,3),(1224730567386840602,3),(1224730567386840396,5),
     (1224730567386840348,5),(1224730567386840298,3),(1224730567386840186,7),(1224730567386840130,3),
     (1224730567386840123,5),(1224730567386840012,7),(1224730567386839157,5),(1224730567386838578,13),
     (1224730567386838434,7)]
    (by decide +kernel) row1_825

set_option maxRecDepth 30000 in
private theorem row1_875 : 1224730567386831123*2^818+1 ≤ T 1 875 :=
  long_bound (j := 793)
    [(1224730567386837948,5),(1224730567386837330,11),(1224730567386836575,3),(1224730567386836523,5),
     (1224730567386836130,7),(1224730567386835985,3),(1224730567386835587,5),(1224730567386835560,7),
     (1224730567386835392,7),(1224730567386835212,5),(1224730567386835197,5),(1224730567386835119,7),
     (1224730567386834969,5),(1224730567386833657,3),(1224730567386833256,5),(1224730567386832829,3),
     (1224730567386832657,3),(1224730567386832386,7),(1224730567386832132,3),(1224730567386832040,3),
     (1224730567386831412,3),(1224730567386831375,7),(1224730567386831253,3),(1224730567386831240,7),
     (1224730567386831123,5)]
    (by decide +kernel) row1_850

set_option maxRecDepth 30000 in
private theorem row1_900 : 1224730567386824505*2^843+1 ≤ T 1 900 :=
  long_bound (j := 818)
    [(1224730567386830906,3),(1224730567386830631,5),(1224730567386830433,5),(1224730567386830295,13),
     (1224730567386830247,5),(1224730567386829927,3),(1224730567386829926,5),(1224730567386829675,3),
     (1224730567386829650,11),(1224730567386829473,7),(1224730567386828381,5),(1224730567386828324,5),
     (1224730567386827736,7),(1224730567386827415,17),(1224730567386827339,3),(1224730567386827142,7),
     (1224730567386827061,7),(1224730567386826677,5),(1224730567386826511,3),(1224730567386826299,5),
     (1224730567386826166,3),(1224730567386825412,3),(1224730567386824831,3),(1224730567386824565,7),
     (1224730567386824505,11)]
    (by decide +kernel) row1_875

set_option maxRecDepth 30000 in
private theorem row1_925 : 1224730567386816678*2^868+1 ≤ T 1 925 :=
  long_bound (j := 843)
    [(1224730567386824493,7),(1224730567386824343,5),(1224730567386824253,5),(1224730567386824201,3),
     (1224730567386824017,3),(1224730567386823703,3),(1224730567386823674,5),(1224730567386823451,3),
     (1224730567386823113,13),(1224730567386822651,5),(1224730567386822315,7),(1224730567386822245,3),
     (1224730567386821682,5),(1224730567386820718,3),(1224730567386820494,5),(1224730567386820125,7),
     (1224730567386819363,7),(1224730567386819260,3),(1224730567386819180,7),(1224730567386819095,3),
     (1224730567386818251,3),(1224730567386817533,5),(1224730567386817515,7),(1224730567386817047,5),
     (1224730567386816678,7)]
    (by decide +kernel) row1_900

set_option maxRecDepth 30000 in
private theorem row1_950 : 1224730567386808724*2^893+1 ≤ T 1 950 :=
  long_bound (j := 868)
    [(1224730567386816525,11),(1224730567386816259,3),(1224730567386816140,3),(1224730567386815392,3),
     (1224730567386814964,3),(1224730567386814399,3),(1224730567386814215,11),(1224730567386814146,5),
     (1224730567386814068,5),(1224730567386814012,3),(1224730567386813350,3),(1224730567386812946,5),
     (1224730567386812934,11),(1224730567386812818,3),(1224730567386811574,3),(1224730567386811501,3),
     (1224730567386810635,3),(1224730567386810607,3),(1224730567386810257,3),(1224730567386810123,11),
     (1224730567386809919,7),(1224730567386809814,5),(1224730567386809799,5),(1224730567386809697,5),
     (1224730567386808724,3)]
    (by decide +kernel) row1_925

set_option maxRecDepth 30000 in
private theorem row1_975 : 1224730567386801505*2^918+1 ≤ T 1 975 :=
  long_bound (j := 893)
    [(1224730567386807504,5),(1224730567386807411,13),(1224730567386807216,5),(1224730567386807030,7),
     (1224730567386806730,13),(1224730567386806565,7),(1224730567386806337,5),(1224730567386806324,3),
     (1224730567386806025,11),(1224730567386805664,3),(1224730567386805095,7),(1224730567386804641,3),
     (1224730567386804415,3),(1224730567386804347,3),(1224730567386804327,5),(1224730567386803096,3),
     (1224730567386802984,3),(1224730567386802655,3),(1224730567386802200,7),(1224730567386802013,3),
     (1224730567386801957,11),(1224730567386801941,3),(1224730567386801861,5),(1224730567386801570,7),
     (1224730567386801505,3)]
    (by decide +kernel) row1_950

set_option maxRecDepth 30000 in
private theorem row1_1000 : 1224730567386794367*2^943+1 ≤ T 1 1000 :=
  long_bound (j := 918)
    [(1224730567386801501,17),(1224730567386801387,5),(1224730567386801375,7),(1224730567386801355,3),
     (1224730567386801189,5),(1224730567386800985,13),(1224730567386800546,3),(1224730567386800517,7),
     (1224730567386800121,7),(1224730567386799723,3),(1224730567386799335,13),(1224730567386799140,31),
     (1224730567386798861,23),(1224730567386798697,3),(1224730567386798675,11),(1224730567386798487,3),
     (1224730567386798221,3),(1224730567386797293,3),(1224730567386796535,3),(1224730567386796264,3),
     (1224730567386796110,7),(1224730567386796083,11),(1224730567386794708,3),(1224730567386794499,5),
     (1224730567386794367,5)]
    (by decide +kernel) row1_975

set_option maxRecDepth 30000 in
private theorem row1_1025 : 1224730567386786970*2^968+1 ≤ T 1 1025 :=
  long_bound (j := 943)
    [(1224730567386794055,13),(1224730567386793673,3),(1224730567386793278,5),(1224730567386792584,3),
     (1224730567386792447,5),(1224730567386792410,3),(1224730567386792363,5),(1224730567386791831,3),
     (1224730567386791107,3),(1224730567386791003,3),(1224730567386790912,3),(1224730567386790889,3),
     (1224730567386790837,3),(1224730567386789960,41),(1224730567386789925,3),(1224730567386789726,7),
     (1224730567386789505,3),(1224730567386789180,11),(1224730567386789088,3),(1224730567386788687,3),
     (1224730567386788527,3),(1224730567386788483,3),(1224730567386787834,3),(1224730567386787206,17),
     (1224730567386786970,3)]
    (by decide +kernel) row1_1000

set_option maxRecDepth 30000 in
private theorem row1_1050 : 1224730567386781754*2^993+1 ≤ T 1 1050 :=
  long_bound (j := 968)
    [(1224730567386786929,3),(1224730567386786819,5),(1224730567386786716,3),(1224730567386786618,7),
     (1224730567386786425,3),(1224730567386786378,5),(1224730567386786146,3),(1224730567386785871,5),
     (1224730567386785703,5),(1224730567386785644,3),(1224730567386785564,3),(1224730567386785461,3),
     (1224730567386785228,3),(1224730567386785107,3),(1224730567386784467,5),(1224730567386784270,3),
     (1224730567386783665,3),(1224730567386783520,3),(1224730567386782922,5),(1224730567386782856,5),
     (1224730567386782631,5),(1224730567386782625,19),(1224730567386781992,5),(1224730567386781872,5),
     (1224730567386781754,3)]
    (by decide +kernel) row1_1025

set_option maxRecDepth 30000 in
private theorem row1_1075 : 1224730567386771957*2^1018+1 ≤ T 1 1075 :=
  long_bound (j := 993)
    [(1224730567386781657,3),(1224730567386781499,3),(1224730567386781420,3),(1224730567386781286,3),
     (1224730567386780022,3),(1224730567386779780,3),(1224730567386779245,3),(1224730567386778806,5),
     (1224730567386778618,3),(1224730567386778415,3),(1224730567386777600,17),(1224730567386777434,3),
     (1224730567386777025,3),(1224730567386776685,7),(1224730567386775860,7),(1224730567386775280,3),
     (1224730567386774708,5),(1224730567386774126,11),(1224730567386774033,11),(1224730567386773496,5),
     (1224730567386773170,3),(1224730567386772724,3),(1224730567386772516,3),(1224730567386772500,7),
     (1224730567386771957,7)]
    (by decide +kernel) row1_1050

set_option maxRecDepth 30000 in
private theorem row1_1100 : 1224730567386762771*2^1043+1 ≤ T 1 1100 :=
  long_bound (j := 1018)
    [(1224730567386771650,3),(1224730567386771187,3),(1224730567386771066,5),(1224730567386770184,5),
     (1224730567386770154,5),(1224730567386770148,11),(1224730567386770118,5),(1224730567386769968,5),
     (1224730567386768671,3),(1224730567386768117,5),(1224730567386767360,3),(1224730567386767224,3),
     (1224730567386766992,5),(1224730567386766872,5),(1224730567386766736,3),(1224730567386766507,3),
     (1224730567386766286,3),(1224730567386766276,3),(1224730567386766268,3),(1224730567386763872,11),
     (1224730567386763542,5),(1224730567386763012,3),(1224730567386762965,3),(1224730567386762792,7),
     (1224730567386762771,11)]
    (by decide +kernel) row1_1075

set_option maxRecDepth 30000 in
private theorem row1_1125 : 1224730567386750655*2^1068+1 ≤ T 1 1125 :=
  long_bound (j := 1043)
    [(1224730567386762742,3),(1224730567386761505,11),(1224730567386760729,3),(1224730567386760256,3),
     (1224730567386759327,5),(1224730567386758966,3),(1224730567386758272,3),(1224730567386757962,5),
     (1224730567386757782,5),(1224730567386754803,5),(1224730567386754612,3),(1224730567386754430,3),
     (1224730567386753910,3),(1224730567386753858,5),(1224730567386753384,5),(1224730567386753042,5),
     (1224730567386752577,5),(1224730567386752565,23),(1224730567386752548,3),(1224730567386752234,3),
     (1224730567386751725,19),(1224730567386751446,5),(1224730567386750879,5),(1224730567386750725,3),
     (1224730567386750655,3)]
    (by decide +kernel) row1_1100

set_option maxRecDepth 30000 in
private theorem row1_1150 : 1224730567386743103*2^1093+1 ≤ T 1 1150 :=
  long_bound (j := 1068)
    [(1224730567386750318,5),(1224730567386750045,11),(1224730567386749921,3),(1224730567386749718,7),
     (1224730567386749349,7),(1224730567386749347,3),(1224730567386749166,7),(1224730567386748951,3),
     (1224730567386748695,17),(1224730567386748674,5),(1224730567386748061,3),(1224730567386747727,3),
     (1224730567386747218,3),(1224730567386746979,5),(1224730567386746715,11),(1224730567386746098,3),
     (1224730567386745626,5),(1224730567386745585,3),(1224730567386745112,3),(1224730567386745083,13),
     (1224730567386744329,3),(1224730567386743905,3),(1224730567386743867,3),(1224730567386743263,3),
     (1224730567386743103,5)]
    (by decide +kernel) row1_1125

set_option maxRecDepth 30000 in
private theorem row1_1175 : 1224730567386735450*2^1118+1 ≤ T 1 1175 :=
  long_bound (j := 1093)
    [(1224730567386742893,5),(1224730567386742826,3),(1224730567386742668,19),(1224730567386742545,7),
     (1224730567386742375,3),(1224730567386742362,5),(1224730567386742035,7),(1224730567386742008,5),
     (1224730567386741202,3),(1224730567386740894,3),(1224730567386740733,7),(1224730567386740556,5),
     (1224730567386740113,3),(1224730567386739532,3),(1224730567386739392,5),(1224730567386738618,5),
     (1224730567386737563,3),(1224730567386737487,5),(1224730567386737131,3),(1224730567386736979,3),
     (1224730567386736933,3),(1224730567386736871,3),(1224730567386736473,11),(1224730567386735609,13),
     (1224730567386735450,19)]
    (by decide +kernel) row1_1150

set_option maxRecDepth 30000 in
private theorem row1_1200 : 1224730567386726909*2^1143+1 ≤ T 1 1200 :=
  long_bound (j := 1118)
    [(1224730567386735255,19),(1224730567386734868,11),(1224730567386734741,3),(1224730567386734035,3),
     (1224730567386732909,5),(1224730567386731490,7),(1224730567386731438,3),(1224730567386731320,3),
     (1224730567386731024,3),(1224730567386730911,5),(1224730567386730838,3),(1224730567386730789,3),
     (1224730567386730715,3),(1224730567386730536,5),(1224730567386730490,3),(1224730567386730089,5),
     (1224730567386729516,7),(1224730567386729061,3),(1224730567386728861,3),(1224730567386728599,3),
     (1224730567386728174,3),(1224730567386727677,5),(1224730567386727143,5),(1224730567386727003,3),
     (1224730567386726909,5)]
    (by decide +kernel) row1_1175

set_option maxRecDepth 30000 in
private theorem row1_1225 : 1224730567386714352*2^1168+1 ≤ T 1 1225 :=
  long_bound (j := 1143)
    [(1224730567386725263,3),(1224730567386724733,3),(1224730567386723763,3),(1224730567386723530,3),
     (1224730567386723286,3),(1224730567386723084,7),(1224730567386722290,3),(1224730567386721707,5),
     (1224730567386721341,5),(1224730567386721295,3),(1224730567386720870,13),(1224730567386720041,3),
     (1224730567386719853,17),(1224730567386719046,5),(1224730567386718998,5),(1224730567386718784,3),
     (1224730567386718522,3),(1224730567386718494,7),(1224730567386718407,7),(1224730567386717966,7),
     (1224730567386717960,7),(1224730567386717798,5),(1224730567386715803,5),(1224730567386715065,7),
     (1224730567386714352,3)]
    (by decide +kernel) row1_1200

set_option maxRecDepth 30000 in
private theorem row1_1250 : 1224730567386702419*2^1193+1 ≤ T 1 1250 :=
  long_bound (j := 1168)
    [(1224730567386714261,5),(1224730567386713775,17),(1224730567386713510,3),(1224730567386712906,3),
     (1224730567386712160,3),(1224730567386711592,3),(1224730567386711174,5),(1224730567386710521,3),
     (1224730567386709836,5),(1224730567386709833,5),(1224730567386709346,3),(1224730567386709207,3),
     (1224730567386708635,3),(1224730567386708529,3),(1224730567386707226,7),(1224730567386706491,5),
     (1224730567386706440,7),(1224730567386705862,3),(1224730567386705402,5),(1224730567386705202,3),
     (1224730567386703728,5),(1224730567386703689,5),(1224730567386703455,29),(1224730567386702660,13),
     (1224730567386702419,3)]
    (by decide +kernel) row1_1225

set_option maxRecDepth 30000 in
private theorem row1_1275 : 1224730567386690057*2^1218+1 ≤ T 1 1275 :=
  long_bound (j := 1193)
    [(1224730567386701238,5),(1224730567386699966,11),(1224730567386699705,7),(1224730567386699368,3),
     (1224730567386698829,5),(1224730567386698259,5),(1224730567386697980,19),(1224730567386697856,3),
     (1224730567386697039,3),(1224730567386696959,3),(1224730567386696901,3),(1224730567386695919,7),
     (1224730567386695139,5),(1224730567386693870,7),(1224730567386693640,3),(1224730567386693458,3),
     (1224730567386693067,3),(1224730567386693000,7),(1224730567386692943,11),(1224730567386692661,5),
     (1224730567386692023,3),(1224730567386691562,3),(1224730567386691491,5),(1224730567386690695,3),
     (1224730567386690057,17)]
    (by decide +kernel) row1_1250

set_option maxRecDepth 30000 in
private theorem row1_1300 : 1224730567386681321*2^1243+1 ≤ T 1 1300 :=
  long_bound (j := 1218)
    [(1224730567386688952,3),(1224730567386688888,3),(1224730567386688646,3),(1224730567386688390,3),
     (1224730567386687767,3),(1224730567386687565,3),(1224730567386687558,5),(1224730567386686944,3),
     (1224730567386686931,7),(1224730567386686245,3),(1224730567386685988,3),(1224730567386685933,3),
     (1224730567386685337,3),(1224730567386684585,7),(1224730567386684095,3),(1224730567386683565,11),
     (1224730567386683375,3),(1224730567386683227,3),(1224730567386683078,3),(1224730567386682747,3),
     (1224730567386682076,3),(1224730567386681667,3),(1224730567386681446,3),(1224730567386681339,5),
     (1224730567386681321,7)]
    (by decide +kernel) row1_1275

set_option maxRecDepth 30000 in
private theorem row1_1325 : 1224730567386669615*2^1268+1 ≤ T 1 1325 :=
  long_bound (j := 1243)
    [(1224730567386680830,3),(1224730567386680676,5),(1224730567386680244,5),(1224730567386679797,5),
     (1224730567386679146,5),(1224730567386677048,3),(1224730567386676759,3),(1224730567386676560,17),
     (1224730567386676410,11),(1224730567386676181,3),(1224730567386674664,5),(1224730567386674352,5),
     (1224730567386673083,31),(1224730567386672966,5),(1224730567386672532,3),(1224730567386671064,5),
     (1224730567386671011,3),(1224730567386670764,19),(1224730567386670719,5),(1224730567386670400,3),
     (1224730567386670026,5),(1224730567386669725,3),(1224730567386669714,5),(1224730567386669659,3),
     (1224730567386669615,13)]
    (by decide +kernel) row1_1300

set_option maxRecDepth 30000 in
private theorem row1_1350 : 1224730567386658221*2^1293+1 ≤ T 1 1350 :=
  long_bound (j := 1268)
    [(1224730567386669444,11),(1224730567386669427,3),(1224730567386668066,3),(1224730567386668007,5),
     (1224730567386667634,3),(1224730567386666817,3),(1224730567386666092,3),(1224730567386665896,3),
     (1224730567386665781,5),(1224730567386665164,3),(1224730567386663437,3),(1224730567386663031,3),
     (1224730567386662130,7),(1224730567386661839,5),(1224730567386661721,3),(1224730567386661603,3),
     (1224730567386661026,5),(1224730567386660750,7),(1224730567386660086,3),(1224730567386659685,7),
     (1224730567386659319,13),(1224730567386659124,5),(1224730567386658814,3),(1224730567386658398,7),
     (1224730567386658221,5)]
    (by decide +kernel) row1_1325

set_option maxRecDepth 30000 in
private theorem row1_1375 : 1224730567386640630*2^1318+1 ≤ T 1 1375 :=
  long_bound (j := 1293)
    [(1224730567386657748,3),(1224730567386656901,7),(1224730567386656335,3),(1224730567386655625,3),
     (1224730567386655609,3),(1224730567386655445,3),(1224730567386655201,3),(1224730567386653106,5),
     (1224730567386652459,3),(1224730567386651017,3),(1224730567386650263,3),(1224730567386649625,3),
     (1224730567386648699,5),(1224730567386648597,5),(1224730567386646992,5),(1224730567386646815,23),
     (1224730567386646399,3),(1224730567386646370,3),(1224730567386646368,7),(1224730567386646014,11),
     (1224730567386645688,3),(1224730567386644274,5),(1224730567386643975,3),(1224730567386642254,3),
     (1224730567386640630,3)]
    (by decide +kernel) row1_1350

set_option maxRecDepth 30000 in
private theorem row1_1400 : 1224730567386628761*2^1343+1 ≤ T 1 1400 :=
  long_bound (j := 1318)
    [(1224730567386640199,3),(1224730567386639027,5),(1224730567386638333,3),(1224730567386637777,3),
     (1224730567386637379,3),(1224730567386637017,5),(1224730567386636725,3),(1224730567386636319,3),
     (1224730567386635852,3),(1224730567386635617,3),(1224730567386635279,3),(1224730567386634212,7),
     (1224730567386634107,5),(1224730567386633015,7),(1224730567386632594,3),(1224730567386632139,5),
     (1224730567386631799,3),(1224730567386631306,3),(1224730567386631116,5),(1224730567386630574,3),
     (1224730567386630336,11),(1224730567386630310,3),(1224730567386629318,3),(1224730567386628957,3),
     (1224730567386628761,7)]
    (by decide +kernel) row1_1375

set_option maxRecDepth 30000 in
private theorem row1_1425 : 1224730567386618385*2^1368+1 ≤ T 1 1425 :=
  long_bound (j := 1343)
    [(1224730567386628017,5),(1224730567386627999,11),(1224730567386627217,3),(1224730567386626771,3),
     (1224730567386626482,3),(1224730567386625884,7),(1224730567386625675,3),(1224730567386625506,11),
     (1224730567386625477,3),(1224730567386624545,3),(1224730567386624375,19),(1224730567386624341,3),
     (1224730567386624268,3),(1224730567386624204,13),(1224730567386624127,3),(1224730567386623412,5),
     (1224730567386622665,11),(1224730567386622083,5),(1224730567386621708,5),(1224730567386621474,5),
     (1224730567386620266,3),(1224730567386620261,3),(1224730567386619018,3),(1224730567386619017,5),
     (1224730567386618385,3)]
    (by decide +kernel) row1_1400

set_option maxRecDepth 30000 in
private theorem row1_1450 : 1224730567386606216*2^1393+1 ≤ T 1 1450 :=
  long_bound (j := 1368)
    [(1224730567386617538,5),(1224730567386617263,3),(1224730567386615311,3),(1224730567386615240,17),
     (1224730567386614588,3),(1224730567386614178,5),(1224730567386614072,3),(1224730567386613540,3),
     (1224730567386612900,7),(1224730567386612892,3),(1224730567386611936,3),(1224730567386611862,5),
     (1224730567386611760,7),(1224730567386611362,3),(1224730567386611100,7),(1224730567386610992,5),
     (1224730567386610631,3),(1224730567386610515,23),(1224730567386610257,5),(1224730567386609276,5),
     (1224730567386608528,3),(1224730567386608353,3),(1224730567386607761,7),(1224730567386607626,5),
     (1224730567386606216,5)]
    (by decide +kernel) row1_1425

set_option maxRecDepth 30000 in
private theorem row1_1475 : 1224730567386594787*2^1418+1 ≤ T 1 1475 :=
  long_bound (j := 1393)
    [(1224730567386605803,3),(1224730567386604731,7),(1224730567386603115,3),(1224730567386602748,5),
     (1224730567386602245,3),(1224730567386601632,5),(1224730567386601200,13),(1224730567386600218,3),
     (1224730567386600034,3),(1224730567386599742,5),(1224730567386599007,5),(1224730567386598766,3),
     (1224730567386598162,3),(1224730567386598146,11),(1224730567386597430,3),(1224730567386597413,3),
     (1224730567386597019,3),(1224730567386596844,5),(1224730567386596595,7),(1224730567386596580,7),
     (1224730567386596125,3),(1224730567386596046,13),(1224730567386595963,3),(1224730567386595934,3),
     (1224730567386594787,3)]
    (by decide +kernel) row1_1450

set_option maxRecDepth 30000 in
private theorem row1_1500 : 1224730567386580541*2^1443+1 ≤ T 1 1500 :=
  long_bound (j := 1418)
    [(1224730567386594546,7),(1224730567386594162,5),(1224730567386594116,3),(1224730567386593782,3),
     (1224730567386593772,5),(1224730567386593715,11),(1224730567386593559,7),(1224730567386593518,3),
     (1224730567386592092,5),(1224730567386591552,5),(1224730567386591503,3),(1224730567386591079,3),
     (1224730567386589562,3),(1224730567386587781,5),(1224730567386587654,3),(1224730567386586225,3),
     (1224730567386586146,13),(1224730567386585450,19),(1224730567386583884,7),(1224730567386582775,3),
     (1224730567386582164,3),(1224730567386581376,5),(1224730567386581085,11),(1224730567386580957,3),
     (1224730567386580541,3)]
    (by decide +kernel) row1_1475

set_option maxRecDepth 30000 in
private theorem row1_1525 : 1224730567386568057*2^1468+1 ≤ T 1 1525 :=
  long_bound (j := 1443)
    [(1224730567386580398,11),(1224730567386579653,3),(1224730567386579489,5),(1224730567386578639,3),
     (1224730567386578112,5),(1224730567386577239,7),(1224730567386577159,3),(1224730567386576831,11),
     (1224730567386576801,5),(1224730567386575079,17),(1224730567386574438,3),(1224730567386574220,3),
     (1224730567386573387,5),(1224730567386573099,11),(1224730567386572893,3),(1224730567386571977,5),
     (1224730567386571666,3),(1224730567386571169,3),(1224730567386570874,3),(1224730567386569499,5),
     (1224730567386568935,13),(1224730567386568880,3),(1224730567386568378,3),(1224730567386568089,5),
     (1224730567386568057,3)]
    (by decide +kernel) row1_1500

set_option maxRecDepth 30000 in
private theorem row1_1550 : 1224730567386549906*2^1493+1 ≤ T 1 1550 :=
  long_bound (j := 1468)
    [(1224730567386565920,11),(1224730567386565858,3),(1224730567386565826,3),(1224730567386565417,3),
     (1224730567386565389,11),(1224730567386565387,3),(1224730567386563972,3),(1224730567386563367,5),
     (1224730567386562214,3),(1224730567386562132,3),(1224730567386561324,5),(1224730567386558811,3),
     (1224730567386558381,5),(1224730567386557035,3),(1224730567386556889,3),(1224730567386555378,17),
     (1224730567386554585,3),(1224730567386553969,3),(1224730567386553731,13),(1224730567386552432,5),
     (1224730567386551913,5),(1224730567386551725,3),(1224730567386551471,3),(1224730567386550692,5),
     (1224730567386549906,5)]
    (by decide +kernel) row1_1525

set_option maxRecDepth 30000 in
private theorem row1_1575 : 1224730567386531865*2^1518+1 ≤ T 1 1575 :=
  long_bound (j := 1493)
    [(1224730567386546889,3),(1224730567386546005,3),(1224730567386545880,7),(1224730567386545126,3),
     (1224730567386544009,3),(1224730567386543585,7),(1224730567386543435,11),(1224730567386542073,5),
     (1224730567386540822,11),(1224730567386539582,3),(1224730567386539388,11),(1224730567386538716,5),
     (1224730567386538398,5),(1224730567386538287,5),(1224730567386537775,3),(1224730567386537003,5),
     (1224730567386536482,3),(1224730567386534959,3),(1224730567386534663,11),(1224730567386534275,3),
     (1224730567386534189,5),(1224730567386533526,7),(1224730567386533440,3),(1224730567386532811,3),
     (1224730567386531865,3)]
    (by decide +kernel) row1_1550

set_option maxRecDepth 30000 in
private theorem row1_1600 : 1224730567386519689*2^1543+1 ≤ T 1 1600 :=
  long_bound (j := 1518)
    [(1224730567386531584,3),(1224730567386531561,5),(1224730567386531434,3),(1224730567386531237,11),
     (1224730567386530855,3),(1224730567386530806,3),(1224730567386529361,3),(1224730567386528084,5),
     (1224730567386527432,3),(1224730567386526492,3),(1224730567386526349,3),(1224730567386525754,3),
     (1224730567386524666,3),(1224730567386524046,5),(1224730567386524003,3),(1224730567386523915,3),
     (1224730567386522924,5),(1224730567386522553,3),(1224730567386522081,5),(1224730567386522055,3),
     (1224730567386521924,3),(1224730567386521493,11),(1224730567386521474,3),(1224730567386520288,3),
     (1224730567386519689,3)]
    (by decide +kernel) row1_1575

set_option maxRecDepth 30000 in
private theorem row1_1625 : 1224730567386513883*2^1568+1 ≤ T 1 1625 :=
  long_bound (j := 1543)
    [(1224730567386518968,3),(1224730567386518726,3),(1224730567386517972,3),(1224730567386517937,3),
     (1224730567386517573,3),(1224730567386517370,3),(1224730567386517017,7),(1224730567386516897,5),
     (1224730567386516712,3),(1224730567386516591,5),(1224730567386516304,3),(1224730567386515954,3),
     (1224730567386515566,3),(1224730567386515505,11),(1224730567386515320,3),(1224730567386515282,3),
     (1224730567386515206,3),(1224730567386515063,3),(1224730567386514917,7),(1224730567386514889,3),
     (1224730567386514521,5),(1224730567386514439,3),(1224730567386514314,5),(1224730567386514035,7),
     (1224730567386513883,3)]
    (by decide +kernel) row1_1600

set_option maxRecDepth 30000 in
private theorem row1_1650 : 1224730567386502580*2^1593+1 ≤ T 1 1650 :=
  long_bound (j := 1568)
    [(1224730567386513624,13),(1224730567386512683,3),(1224730567386512591,3),(1224730567386511866,5),
     (1224730567386511703,3),(1224730567386511342,3),(1224730567386510404,3),(1224730567386509766,5),
     (1224730567386509651,3),(1224730567386508675,3),(1224730567386507249,5),(1224730567386506517,5),
     (1224730567386506208,5),(1224730567386505479,5),(1224730567386504434,3),(1224730567386504403,3),
     (1224730567386503688,5),(1224730567386503604,5),(1224730567386503124,5),(1224730567386503091,5),
     (1224730567386502649,3),(1224730567386502605,7),(1224730567386502589,3),(1224730567386502582,3),
     (1224730567386502580,3)]
    (by decide +kernel) row1_1625

set_option maxRecDepth 30000 in
private theorem row1_1675 : 1224730567386487945*2^1618+1 ≤ T 1 1675 :=
  long_bound (j := 1593)
    [(1224730567386502339,3),(1224730567386501905,3),(1224730567386500847,5),(1224730567386500808,5),
     (1224730567386500149,3),(1224730567386499605,7),(1224730567386499041,5),(1224730567386498623,3),
     (1224730567386498520,3),(1224730567386497526,13),(1224730567386497385,7),(1224730567386496401,5),
     (1224730567386496372,3),(1224730567386495495,7),(1224730567386494227,3),(1224730567386493269,11),
     (1224730567386492883,3),(1224730567386492441,7),(1224730567386491908,3),(1224730567386491385,7),
     (1224730567386491064,5),(1224730567386490521,11),(1224730567386490462,3),(1224730567386488954,3),
     (1224730567386487945,3)]
    (by decide +kernel) row1_1650

set_option maxRecDepth 30000 in
private theorem row1_1700 : 1224730567386471929*2^1643+1 ≤ T 1 1700 :=
  long_bound (j := 1618)
    [(1224730567386487659,5),(1224730567386487627,3),(1224730567386487223,3),(1224730567386487182,11),
     (1224730567386486647,3),(1224730567386485427,5),(1224730567386484893,5),(1224730567386483507,13),
     (1224730567386483401,3),(1224730567386482841,5),(1224730567386481964,3),(1224730567386481549,3),
     (1224730567386480891,23),(1224730567386480681,5),(1224730567386477821,3),(1224730567386477117,7),
     (1224730567386477116,3),(1224730567386475273,3),(1224730567386474984,7),(1224730567386474678,5),
     (1224730567386473862,5),(1224730567386473785,3),(1224730567386473553,5),(1224730567386472167,11),
     (1224730567386471929,3)]
    (by decide +kernel) row1_1675

set_option maxRecDepth 30000 in
private theorem row1_1725 : 1224730567386453807*2^1668+1 ≤ T 1 1725 :=
  long_bound (j := 1643)
    [(1224730567386470811,5),(1224730567386470096,3),(1224730567386468993,5),(1224730567386467841,11),
     (1224730567386467337,5),(1224730567386465041,3),(1224730567386463662,29),(1224730567386462857,3),
     (1224730567386462180,13),(1224730567386462120,7),(1224730567386461745,7),(1224730567386461282,3),
     (1224730567386460821,5),(1224730567386460383,5),(1224730567386459259,3),(1224730567386459114,5),
     (1224730567386458377,3),(1224730567386458076,5),(1224730567386456450,7),(1224730567386456117,5),
     (1224730567386455976,5),(1224730567386455099,3),(1224730567386454315,3),(1224730567386454232,3),
     (1224730567386453807,5)]
    (by decide +kernel) row1_1700

set_option maxRecDepth 30000 in
private theorem row1_1750 : 1224730567386440585*2^1693+1 ≤ T 1 1750 :=
  long_bound (j := 1668)
    [(1224730567386453759,7),(1224730567386453583,3),(1224730567386451674,5),(1224730567386451432,3),
     (1224730567386451148,3),(1224730567386451135,3),(1224730567386450390,11),(1224730567386450285,13),
     (1224730567386449013,5),(1224730567386447373,3),(1224730567386445862,3),(1224730567386445506,5),
     (1224730567386445419,7),(1224730567386444714,5),(1224730567386444699,5),(1224730567386444075,7),
     (1224730567386443919,7),(1224730567386443275,3),(1224730567386443019,5),(1224730567386442663,3),
     (1224730567386442208,3),(1224730567386442050,19),(1224730567386441926,3),(1224730567386440982,5),
     (1224730567386440585,3)]
    (by decide +kernel) row1_1725

set_option maxRecDepth 30000 in
private theorem row1_1775 : 1224730567386423384*2^1718+1 ≤ T 1 1775 :=
  long_bound (j := 1693)
    [(1224730567386440334,5),(1224730567386439502,3),(1224730567386438345,7),(1224730567386438273,5),
     (1224730567386437790,13),(1224730567386436941,17),(1224730567386436701,5),(1224730567386436091,3),
     (1224730567386433552,3),(1224730567386430997,3),(1224730567386430672,3),(1224730567386430239,7),
     (1224730567386430197,11),(1224730567386429651,7),(1224730567386429082,3),(1224730567386428615,3),
     (1224730567386428517,7),(1224730567386428372,3),(1224730567386428367,5),(1224730567386427986,5),
     (1224730567386425929,3),(1224730567386425772,5),(1224730567386424296,5),(1224730567386423929,3),
     (1224730567386423384,5)]
    (by decide +kernel) row1_1750

set_option maxRecDepth 30000 in
private theorem row1_1800 : 1224730567386405846*2^1743+1 ≤ T 1 1800 :=
  long_bound (j := 1718)
    [(1224730567386422469,5),(1224730567386421951,3),(1224730567386421941,5),(1224730567386420273,5),
     (1224730567386419787,5),(1224730567386419331,5),(1224730567386418706,3),(1224730567386417817,3),
     (1224730567386417365,3),(1224730567386416500,3),(1224730567386416288,3),(1224730567386415750,3),
     (1224730567386414950,3),(1224730567386412836,5),(1224730567386412656,5),(1224730567386411279,5),
     (1224730567386410859,5),(1224730567386410811,5),(1224730567386409688,3),(1224730567386408658,3),
     (1224730567386408656,3),(1224730567386408097,3),(1224730567386407970,11),(1224730567386406263,5),
     (1224730567386405846,7)]
    (by decide +kernel) row1_1775

set_option maxRecDepth 30000 in
private theorem row1_1825 : 1224730567386390195*2^1768+1 ≤ T 1 1825 :=
  long_bound (j := 1743)
    [(1224730567386405706,3),(1224730567386404681,3),(1224730567386404457,11),(1224730567386402885,11),
     (1224730567386401883,7),(1224730567386400293,5),(1224730567386399483,5),(1224730567386399299,3),
     (1224730567386397183,3),(1224730567386397083,5),(1224730567386396643,3),(1224730567386396470,3),
     (1224730567386396130,3),(1224730567386395639,3),(1224730567386395620,3),(1224730567386395160,11),
     (1224730567386394512,5),(1224730567386394115,3),(1224730567386392838,5),(1224730567386392700,7),
     (1224730567386392671,3),(1224730567386392465,3),(1224730567386391713,5),(1224730567386391500,11),
     (1224730567386390195,47)]
    (by decide +kernel) row1_1800

set_option maxRecDepth 30000 in
private theorem row1_1850 : 1224730567386379391*2^1793+1 ≤ T 1 1850 :=
  long_bound (j := 1768)
    [(1224730567386389846,3),(1224730567386389515,3),(1224730567386389219,3),(1224730567386386740,3),
     (1224730567386386489,3),(1224730567386386464,3),(1224730567386386462,3),(1224730567386386448,11),
     (1224730567386386216,3),(1224730567386385872,7),(1224730567386385839,5),(1224730567386385738,3),
     (1224730567386385440,7),(1224730567386384907,3),(1224730567386383474,3),(1224730567386382780,3),
     (1224730567386382128,5),(1224730567386381498,5),(1224730567386381467,3),(1224730567386381322,3),
     (1224730567386380226,5),(1224730567386380154,5),(1224730567386380120,3),(1224730567386379951,3),
     (1224730567386379391,3)]
    (by decide +kernel) row1_1825

set_option maxRecDepth 30000 in
private theorem row1_1875 : 1224730567386363348*2^1818+1 ≤ T 1 1875 :=
  long_bound (j := 1793)
    [(1224730567386379005,19),(1224730567386378135,7),(1224730567386378090,7),(1224730567386377774,3),
     (1224730567386377503,3),(1224730567386377249,3),(1224730567386376095,11),(1224730567386375834,7),
     (1224730567386375658,3),(1224730567386374837,3),(1224730567386374262,5),(1224730567386373734,7),
     (1224730567386371413,3),(1224730567386371009,3),(1224730567386369793,3),(1224730567386369341,3),
     (1224730567386368154,5),(1224730567386367092,5),(1224730567386366430,3),(1224730567386365334,7),
     (1224730567386365082,7),(1224730567386364805,3),(1224730567386363468,11),(1224730567386363366,5),
     (1224730567386363348,5)]
    (by decide +kernel) row1_1850

set_option maxRecDepth 30000 in
private theorem row1_1900 : 1224730567386351764*2^1843+1 ≤ T 1 1900 :=
  long_bound (j := 1818)
    [(1224730567386363275,3),(1224730567386362997,5),(1224730567386362991,5),(1224730567386362713,3),
     (1224730567386362655,7),(1224730567386362530,3),(1224730567386360788,3),(1224730567386360619,3),
     (1224730567386360141,7),(1224730567386358792,3),(1224730567386358329,7),(1224730567386357759,5),
     (1224730567386356874,5),(1224730567386356673,11),(1224730567386356544,11),(1224730567386356199,5),
     (1224730567386355905,7),(1224730567386355713,7),(1224730567386355133,3),(1224730567386354699,5),
     (1224730567386354654,5),(1224730567386354457,3),(1224730567386354350,3),(1224730567386354313,3),
     (1224730567386351764,3)]
    (by decide +kernel) row1_1875

set_option maxRecDepth 30000 in
private theorem row1_1925 : 1224730567386333528*2^1868+1 ≤ T 1 1925 :=
  long_bound (j := 1843)
    [(1224730567386351480,11),(1224730567386349485,19),(1224730567386348958,3),(1224730567386348144,5),
     (1224730567386347262,5),(1224730567386347138,3),(1224730567386345610,3),(1224730567386344730,7),
     (1224730567386344677,3),(1224730567386342975,11),(1224730567386340494,5),(1224730567386340247,3),
     (1224730567386339831,5),(1224730567386339095,3),(1224730567386338079,5),(1224730567386337734,5),
     (1224730567386337666,3),(1224730567386337541,3),(1224730567386336709,3),(1224730567386336402,5),
     (1224730567386335661,5),(1224730567386335304,7),(1224730567386334482,7),(1224730567386333746,3),
     (1224730567386333528,7)]
    (by decide +kernel) row1_1900

set_option maxRecDepth 30000 in
private theorem row1_1950 : 1224730567386320211*2^1893+1 ≤ T 1 1950 :=
  long_bound (j := 1868)
    [(1224730567386332571,5),(1224730567386332505,7),(1224730567386332324,3),(1224730567386332170,3),
     (1224730567386331710,13),(1224730567386331264,3),(1224730567386331244,3),(1224730567386330442,3),
     (1224730567386330189,7),(1224730567386329613,5),(1224730567386328772,3),(1224730567386327952,3),
     (1224730567386327794,3),(1224730567386327747,23),(1224730567386326549,3),(1224730567386326056,3),
     (1224730567386325131,5),(1224730567386325023,5),(1224730567386324740,3),(1224730567386324520,3),
     (1224730567386324461,3),(1224730567386323188,3),(1224730567386323051,3),(1224730567386322222,3),
     (1224730567386320211,5)]
    (by decide +kernel) row1_1925

set_option maxRecDepth 30000 in
private theorem row1_1975 : 1224730567386306708*2^1918+1 ≤ T 1 1975 :=
  long_bound (j := 1893)
    [(1224730567386319674,5),(1224730567386319604,3),(1224730567386319008,17),(1224730567386318983,3),
     (1224730567386318664,3),(1224730567386318636,13),(1224730567386318091,3),(1224730567386318045,7),
     (1224730567386318039,5),(1224730567386317850,19),(1224730567386317523,11),(1224730567386316968,5),
     (1224730567386316663,3),(1224730567386315614,3),(1224730567386315330,7),(1224730567386313965,11),
     (1224730567386313089,5),(1224730567386312014,3),(1224730567386311848,3),(1224730567386311504,3),
     (1224730567386310875,7),(1224730567386310724,3),(1224730567386310510,3),(1224730567386309606,5),
     (1224730567386306708,5)]
    (by decide +kernel) row1_1950

set_option maxRecDepth 30000 in
private theorem row1_2000 : 1224730567386288414*2^1943+1 ≤ T 1 2000 :=
  long_bound (j := 1918)
    [(1224730567386306441,11),(1224730567386305610,13),(1224730567386305415,7),(1224730567386305142,17),
     (1224730567386304574,3),(1224730567386303615,7),(1224730567386300890,3),(1224730567386300448,3),
     (1224730567386300416,3),(1224730567386297756,5),(1224730567386296580,19),(1224730567386295942,3),
     (1224730567386295017,5),(1224730567386295000,3),(1224730567386294869,3),(1224730567386293494,3),
     (1224730567386292454,3),(1224730567386292213,3),(1224730567386291843,5),(1224730567386291658,3),
     (1224730567386291119,3),(1224730567386290296,3),(1224730567386290063,3),(1224730567386289695,13),
     (1224730567386288414,5)]
    (by decide +kernel) row1_1975

set_option maxRecDepth 30000 in
private theorem row1_2025 : 1224730567386270352*2^1968+1 ≤ T 1 2025 :=
  long_bound (j := 1943)
    [(1224730567386287526,5),(1224730567386287063,3),(1224730567386284367,7),(1224730567386284121,7),
     (1224730567386283680,7),(1224730567386283493,3),(1224730567386283338,5),(1224730567386282591,11),
     (1224730567386281350,3),(1224730567386280829,3),(1224730567386280393,3),(1224730567386279516,7),
     (1224730567386278856,5),(1224730567386278429,3),(1224730567386277479,5),(1224730567386277344,5),
     (1224730567386276252,5),(1224730567386275429,3),(1224730567386273732,11),(1224730567386273390,7),
     (1224730567386272622,5),(1224730567386271421,3),(1224730567386271120,3),(1224730567386271094,3),
     (1224730567386270352,3)]
    (by decide +kernel) row1_2000

set_option maxRecDepth 30000 in
private theorem row1_2050 : 1224730567386250838*2^1993+1 ≤ T 1 2050 :=
  long_bound (j := 1968)
    [(1224730567386270330,7),(1224730567386267564,5),(1224730567386267552,5),(1224730567386266955,11),
     (1224730567386266115,13),(1224730567386264790,3),(1224730567386264785,3),(1224730567386264462,5),
     (1224730567386262340,3),(1224730567386262069,3),(1224730567386262002,5),(1224730567386261741,5),
     (1224730567386260556,5),(1224730567386259845,11),(1224730567386259592,3),(1224730567386258217,3),
     (1224730567386257103,5),(1224730567386257059,3),(1224730567386256341,11),(1224730567386255528,7),
     (1224730567386254225,3),(1224730567386254109,5),(1224730567386253085,3),(1224730567386252291,5),
     (1224730567386250838,3)]
    (by decide +kernel) row1_2025

set_option maxRecDepth 30000 in
private theorem row1_2075 : 1224730567386237333*2^2018+1 ≤ T 1 2075 :=
  long_bound (j := 1993)
    [(1224730567386250309,3),(1224730567386250032,5),(1224730567386249121,3),(1224730567386249119,3),
     (1224730567386249022,3),(1224730567386248846,3),(1224730567386248701,3),(1224730567386247908,5),
     (1224730567386247804,3),(1224730567386247469,3),(1224730567386245881,3),(1224730567386245474,3),
     (1224730567386245317,3),(1224730567386245150,3),(1224730567386244228,3),(1224730567386243653,3),
     (1224730567386243379,3),(1224730567386242874,5),(1224730567386242847,5),(1224730567386241773,5),
     (1224730567386240847,3),(1224730567386239075,3),(1224730567386238680,7),(1224730567386237921,5),
     (1224730567386237333,5)]
    (by decide +kernel) row1_2050

set_option maxRecDepth 30000 in
private theorem row1_2100 : 1224730567386219764*2^2043+1 ≤ T 1 2100 :=
  long_bound (j := 2018)
    [(1224730567386236774,3),(1224730567386235707,5),(1224730567386234995,3),(1224730567386234690,7),
     (1224730567386234554,3),(1224730567386234418,3),(1224730567386233948,3),(1224730567386233700,7),
     (1224730567386232920,37),(1224730567386231511,3),(1224730567386231108,5),(1224730567386230110,3),
     (1224730567386230069,3),(1224730567386229201,3),(1224730567386228741,5),(1224730567386228073,3),
     (1224730567386225779,3),(1224730567386224892,5),(1224730567386224193,5),(1224730567386222469,3),
     (1224730567386222266,3),(1224730567386221971,3),(1224730567386221139,7),(1224730567386220237,3),
     (1224730567386219764,3)]
    (by decide +kernel) row1_2075

set_option maxRecDepth 30000 in
private theorem row1_2125 : 1224730567386203100*2^2068+1 ≤ T 1 2125 :=
  long_bound (j := 2043)
    [(1224730567386218502,5),(1224730567386217791,5),(1224730567386217284,5),(1224730567386217017,5),
     (1224730567386216373,3),(1224730567386216318,5),(1224730567386216162,7),(1224730567386214307,3),
     (1224730567386213760,3),(1224730567386213719,3),(1224730567386213253,3),(1224730567386212420,3),
     (1224730567386210925,3),(1224730567386210389,3),(1224730567386209877,11),(1224730567386209736,7),
     (1224730567386209475,7),(1224730567386209286,5),(1224730567386209050,3),(1224730567386208635,7),
     (1224730567386207885,17),(1224730567386205653,5),(1224730567386204442,3),(1224730567386203136,11),
     (1224730567386203100,7)]
    (by decide +kernel) row1_2100

set_option maxRecDepth 30000 in
theorem row1_2150 : 1224730567386184568*2^2093+1 ≤ T 1 2150 :=
  long_bound (j := 2068)
    [(1224730567386201704,3),(1224730567386201537,7),(1224730567386200744,3),(1224730567386200728,3),
     (1224730567386199599,7),(1224730567386199239,5),(1224730567386198804,5),(1224730567386197215,3),
     (1224730567386196964,3),(1224730567386196564,3),(1224730567386195444,5),(1224730567386193767,5),
     (1224730567386193256,3),(1224730567386192652,3),(1224730567386191697,5),(1224730567386190722,5),
     (1224730567386189431,3),(1224730567386189208,3),(1224730567386188730,13),(1224730567386188710,3),
     (1224730567386188546,3),(1224730567386188394,5),(1224730567386188199,5),(1224730567386185061,5),
     (1224730567386184568,3)]
    (by decide +kernel) row1_2125

end A229607_R1_H1

theorem OMA.solution : OMA.R_oeis_a229607_R2_H1_R1_H2_R1.H1 :=
  A229607_R1_H1.row1_2150
