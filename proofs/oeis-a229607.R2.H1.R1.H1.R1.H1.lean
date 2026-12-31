import OMAReductions.R_oeis_a229607_R2_H1_R1_H1_R1

namespace A229607_R0_H1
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
private def p127 := small 127
private def p131 := small 131
private def p137 := small 137
private def p139 := small 139
private def p149 := small 149
private def p151 := small 151
private def p157 := small 157
private def p163 := small 163
private def p167 := small 167
private def p179 := small 179
private def p181 := small 181
private def p193 := small 193
private def p197 := small 197
private def p199 := small 199
private def p223 := small 223
private def p227 := small 227
private def p229 := small 229
private def p233 := small 233
private def p239 := small 239
private def p241 := small 241
private def p251 := certified 251 6
  [(p2, 1), (p5, 3)]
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
private def p311 := certified 311 17
  [(p2, 1), (p5, 1), (p31, 1)]
private def p313 := certified 313 10
  [(p2, 3), (p3, 1), (p13, 1)]
private def p317 := certified 317 2
  [(p2, 2), (p79, 1)]
private def p331 := certified 331 3
  [(p2, 1), (p3, 1), (p5, 1), (p11, 1)]
private def p337 := certified 337 10
  [(p2, 4), (p3, 1), (p7, 1)]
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
private def p421 := certified 421 2
  [(p2, 2), (p3, 1), (p5, 1), (p7, 1)]
private def p431 := certified 431 7
  [(p2, 1), (p5, 1), (p43, 1)]
private def p433 := certified 433 5
  [(p2, 4), (p3, 3)]
private def p439 := certified 439 15
  [(p2, 1), (p3, 1), (p73, 1)]
private def p443 := certified 443 2
  [(p2, 1), (p13, 1), (p17, 1)]
private def p449 := certified 449 3
  [(p2, 6), (p7, 1)]
private def p461 := certified 461 2
  [(p2, 2), (p5, 1), (p23, 1)]
private def p463 := certified 463 3
  [(p2, 1), (p3, 1), (p7, 1), (p11, 1)]
private def p467 := certified 467 2
  [(p2, 1), (p233, 1)]
private def p491 := certified 491 2
  [(p2, 1), (p5, 1), (p7, 2)]
private def p509 := certified 509 2
  [(p2, 2), (p127, 1)]
private def p541 := certified 541 2
  [(p2, 2), (p3, 3), (p5, 1)]
private def p547 := certified 547 2
  [(p2, 1), (p3, 1), (p7, 1), (p13, 1)]
private def p557 := certified 557 2
  [(p2, 2), (p139, 1)]
private def p593 := certified 593 3
  [(p2, 4), (p37, 1)]
private def p599 := certified 599 7
  [(p2, 1), (p13, 1), (p23, 1)]
private def p613 := certified 613 2
  [(p2, 2), (p3, 2), (p17, 1)]
private def p617 := certified 617 3
  [(p2, 3), (p7, 1), (p11, 1)]
private def p619 := certified 619 2
  [(p2, 1), (p3, 1), (p103, 1)]
private def p631 := certified 631 3
  [(p2, 1), (p3, 2), (p5, 1), (p7, 1)]
private def p643 := certified 643 11
  [(p2, 1), (p3, 1), (p107, 1)]
private def p647 := certified 647 5
  [(p2, 1), (p17, 1), (p19, 1)]
private def p659 := certified 659 2
  [(p2, 1), (p7, 1), (p47, 1)]
private def p691 := certified 691 3
  [(p2, 1), (p3, 1), (p5, 1), (p23, 1)]
private def p727 := certified 727 5
  [(p2, 1), (p3, 1), (p11, 2)]
private def p743 := certified 743 5
  [(p2, 1), (p7, 1), (p53, 1)]
private def p751 := certified 751 3
  [(p2, 1), (p3, 1), (p5, 3)]
private def p773 := certified 773 2
  [(p2, 2), (p193, 1)]
private def p787 := certified 787 2
  [(p2, 1), (p3, 1), (p131, 1)]
private def p821 := certified 821 2
  [(p2, 2), (p5, 1), (p41, 1)]
private def p829 := certified 829 2
  [(p2, 2), (p3, 2), (p23, 1)]
private def p857 := certified 857 3
  [(p2, 3), (p107, 1)]
private def p859 := certified 859 2
  [(p2, 1), (p3, 1), (p11, 1), (p13, 1)]
private def p863 := certified 863 5
  [(p2, 1), (p431, 1)]
private def p911 := certified 911 17
  [(p2, 1), (p5, 1), (p7, 1), (p13, 1)]
private def p941 := certified 941 2
  [(p2, 2), (p5, 1), (p47, 1)]
private def p977 := certified 977 3
  [(p2, 4), (p61, 1)]
private def p997 := certified 997 7
  [(p2, 2), (p3, 1), (p83, 1)]
private def p1013 := certified 1013 3
  [(p2, 2), (p11, 1), (p23, 1)]
private def p1019 := certified 1019 2
  [(p2, 1), (p509, 1)]
private def p1021 := certified 1021 10
  [(p2, 2), (p3, 1), (p5, 1), (p17, 1)]
private def p1033 := certified 1033 5
  [(p2, 3), (p3, 1), (p43, 1)]
private def p1061 := certified 1061 2
  [(p2, 2), (p5, 1), (p53, 1)]
private def p1063 := certified 1063 3
  [(p2, 1), (p3, 2), (p59, 1)]
private def p1103 := certified 1103 5
  [(p2, 1), (p19, 1), (p29, 1)]
private def p1117 := certified 1117 2
  [(p2, 2), (p3, 2), (p31, 1)]
private def p1171 := certified 1171 2
  [(p2, 1), (p3, 2), (p5, 1), (p13, 1)]
private def p1201 := certified 1201 11
  [(p2, 4), (p3, 1), (p5, 2)]
private def p1231 := certified 1231 3
  [(p2, 1), (p3, 1), (p5, 1), (p41, 1)]
private def p1259 := certified 1259 2
  [(p2, 1), (p17, 1), (p37, 1)]
private def p1297 := certified 1297 10
  [(p2, 4), (p3, 4)]
private def p1399 := certified 1399 13
  [(p2, 1), (p3, 1), (p233, 1)]
private def p1511 := certified 1511 11
  [(p2, 1), (p5, 1), (p151, 1)]
private def p1571 := certified 1571 2
  [(p2, 1), (p5, 1), (p157, 1)]
private def p1723 := certified 1723 3
  [(p2, 1), (p3, 1), (p7, 1), (p41, 1)]
private def p1777 := certified 1777 5
  [(p2, 4), (p3, 1), (p37, 1)]
private def p1787 := certified 1787 2
  [(p2, 1), (p19, 1), (p47, 1)]
private def p1823 := certified 1823 5
  [(p2, 1), (p911, 1)]
private def p1847 := certified 1847 5
  [(p2, 1), (p13, 1), (p71, 1)]
private def p1871 := certified 1871 14
  [(p2, 1), (p5, 1), (p11, 1), (p17, 1)]
private def p1877 := certified 1877 2
  [(p2, 2), (p7, 1), (p67, 1)]
private def p1879 := certified 1879 6
  [(p2, 1), (p3, 1), (p313, 1)]
private def p1979 := certified 1979 2
  [(p2, 1), (p23, 1), (p43, 1)]
private def p2087 := certified 2087 5
  [(p2, 1), (p7, 1), (p149, 1)]
private def p2141 := certified 2141 2
  [(p2, 2), (p5, 1), (p107, 1)]
private def p2207 := certified 2207 5
  [(p2, 1), (p1103, 1)]
private def p2251 := certified 2251 7
  [(p2, 1), (p3, 2), (p5, 3)]
private def p2357 := certified 2357 2
  [(p2, 2), (p19, 1), (p31, 1)]
private def p2477 := certified 2477 2
  [(p2, 2), (p619, 1)]
private def p2503 := certified 2503 3
  [(p2, 1), (p3, 2), (p139, 1)]
private def p2591 := certified 2591 7
  [(p2, 1), (p5, 1), (p7, 1), (p37, 1)]
private def p2609 := certified 2609 3
  [(p2, 4), (p163, 1)]
private def p2699 := certified 2699 2
  [(p2, 1), (p19, 1), (p71, 1)]
private def p2801 := certified 2801 3
  [(p2, 4), (p5, 2), (p7, 1)]
private def p2909 := certified 2909 2
  [(p2, 2), (p727, 1)]
private def p3023 := certified 3023 5
  [(p2, 1), (p1511, 1)]
private def p3187 := certified 3187 2
  [(p2, 1), (p3, 3), (p59, 1)]
private def p3407 := certified 3407 5
  [(p2, 1), (p13, 1), (p131, 1)]
private def p3449 := certified 3449 3
  [(p2, 3), (p431, 1)]
private def p3539 := certified 3539 2
  [(p2, 1), (p29, 1), (p61, 1)]
private def p3593 := certified 3593 3
  [(p2, 3), (p449, 1)]
private def p3637 := certified 3637 2
  [(p2, 2), (p3, 2), (p101, 1)]
private def p3709 := certified 3709 2
  [(p2, 2), (p3, 2), (p103, 1)]
private def p3719 := certified 3719 7
  [(p2, 1), (p11, 1), (p13, 2)]
private def p3923 := certified 3923 2
  [(p2, 1), (p37, 1), (p53, 1)]
private def p3929 := certified 3929 3
  [(p2, 3), (p491, 1)]
private def p4093 := certified 4093 2
  [(p2, 2), (p3, 1), (p11, 1), (p31, 1)]
private def p4159 := certified 4159 3
  [(p2, 1), (p3, 3), (p7, 1), (p11, 1)]
private def p4229 := certified 4229 2
  [(p2, 2), (p7, 1), (p151, 1)]
private def p4447 := certified 4447 3
  [(p2, 1), (p3, 2), (p13, 1), (p19, 1)]
private def p4639 := certified 4639 3
  [(p2, 1), (p3, 1), (p773, 1)]
private def p4831 := certified 4831 3
  [(p2, 1), (p3, 1), (p5, 1), (p7, 1), (p23, 1)]
private def p4889 := certified 4889 3
  [(p2, 3), (p13, 1), (p47, 1)]
private def p5003 := certified 5003 2
  [(p2, 1), (p41, 1), (p61, 1)]
private def p5107 := certified 5107 2
  [(p2, 1), (p3, 1), (p23, 1), (p37, 1)]
private def p5113 := certified 5113 19
  [(p2, 3), (p3, 2), (p71, 1)]
private def p5189 := certified 5189 2
  [(p2, 2), (p1297, 1)]
private def p5333 := certified 5333 2
  [(p2, 2), (p31, 1), (p43, 1)]
private def p5801 := certified 5801 3
  [(p2, 3), (p5, 2), (p29, 1)]
private def p6163 := certified 6163 3
  [(p2, 1), (p3, 1), (p13, 1), (p79, 1)]
private def p7027 := certified 7027 2
  [(p2, 1), (p3, 1), (p1171, 1)]
private def p7207 := certified 7207 3
  [(p2, 1), (p3, 1), (p1201, 1)]
private def p7333 := certified 7333 6
  [(p2, 2), (p3, 1), (p13, 1), (p47, 1)]
private def p8663 := certified 8663 5
  [(p2, 1), (p61, 1), (p71, 1)]
private def p9067 := certified 9067 3
  [(p2, 1), (p3, 1), (p1511, 1)]
private def p9967 := certified 9967 3
  [(p2, 1), (p3, 1), (p11, 1), (p151, 1)]
private def p9973 := certified 9973 11
  [(p2, 2), (p3, 2), (p277, 1)]
private def p10613 := certified 10613 2
  [(p2, 2), (p7, 1), (p379, 1)]
private def p10667 := certified 10667 2
  [(p2, 1), (p5333, 1)]
private def p10939 := certified 10939 3
  [(p2, 1), (p3, 1), (p1823, 1)]
private def p11369 := certified 11369 3
  [(p2, 3), (p7, 2), (p29, 1)]
private def p11447 := certified 11447 5
  [(p2, 1), (p59, 1), (p97, 1)]
private def p14797 := certified 14797 2
  [(p2, 2), (p3, 3), (p137, 1)]
private def p15583 := certified 15583 5
  [(p2, 1), (p3, 1), (p7, 2), (p53, 1)]
private def p16823 := certified 16823 5
  [(p2, 1), (p13, 1), (p647, 1)]
private def p16871 := certified 16871 17
  [(p2, 1), (p5, 1), (p7, 1), (p241, 1)]
private def p17789 := certified 17789 2
  [(p2, 2), (p4447, 1)]
private def p19937 := certified 19937 3
  [(p2, 5), (p7, 1), (p89, 1)]
private def p20483 := certified 20483 5
  [(p2, 1), (p7, 2), (p11, 1), (p19, 1)]
private def p20747 := certified 20747 5
  [(p2, 1), (p11, 1), (p23, 1), (p41, 1)]
private def p22067 := certified 22067 2
  [(p2, 1), (p11, 1), (p17, 1), (p59, 1)]
private def p22447 := certified 22447 3
  [(p2, 1), (p3, 2), (p29, 1), (p43, 1)]
private def p25219 := certified 25219 2
  [(p2, 1), (p3, 3), (p467, 1)]
private def p28109 := certified 28109 2
  [(p2, 2), (p7027, 1)]
private def p31321 := certified 31321 7
  [(p2, 3), (p3, 3), (p5, 1), (p29, 1)]
private def p39847 := certified 39847 5
  [(p2, 1), (p3, 1), (p29, 1), (p229, 1)]
private def p39869 := certified 39869 2
  [(p2, 2), (p9967, 1)]
private def p42499 := certified 42499 2
  [(p2, 1), (p3, 3), (p787, 1)]
private def p49363 := certified 49363 2
  [(p2, 1), (p3, 1), (p19, 1), (p433, 1)]
private def p56131 := certified 56131 2
  [(p2, 1), (p3, 1), (p5, 1), (p1871, 1)]
private def p60161 := certified 60161 3
  [(p2, 8), (p5, 1), (p47, 1)]
private def p61283 := certified 61283 2
  [(p2, 1), (p13, 1), (p2357, 1)]
private def p78101 := certified 78101 2
  [(p2, 2), (p5, 2), (p11, 1), (p71, 1)]
private def p79687 := certified 79687 3
  [(p2, 1), (p3, 2), (p19, 1), (p233, 1)]
private def p79699 := certified 79699 2
  [(p2, 1), (p3, 1), (p37, 1), (p359, 1)]
private def p82913 := certified 82913 3
  [(p2, 5), (p2591, 1)]
private def p98993 := certified 98993 3
  [(p2, 4), (p23, 1), (p269, 1)]
private def p111431 := certified 111431 13
  [(p2, 1), (p5, 1), (p11, 1), (p1013, 1)]
private def p118171 := certified 118171 7
  [(p2, 1), (p3, 2), (p5, 1), (p13, 1), (p101, 1)]
private def p132403 := certified 132403 3
  [(p2, 1), (p3, 1), (p22067, 1)]
private def p143593 := certified 143593 5
  [(p2, 3), (p3, 1), (p31, 1), (p193, 1)]
private def p159389 := certified 159389 2
  [(p2, 2), (p39847, 1)]
private def p241463 := certified 241463 5
  [(p2, 1), (p13, 1), (p37, 1), (p251, 1)]
private def p286673 := certified 286673 3
  [(p2, 4), (p19, 1), (p23, 1), (p41, 1)]
private def p318749 := certified 318749 2
  [(p2, 2), (p79687, 1)]
private def p318751 := certified 318751 3
  [(p2, 1), (p3, 1), (p5, 5), (p17, 1)]
private def p321661 := certified 321661 2
  [(p2, 2), (p3, 2), (p5, 1), (p1787, 1)]
private def p341951 := certified 341951 7
  [(p2, 1), (p5, 2), (p7, 1), (p977, 1)]
private def p367121 := certified 367121 3
  [(p2, 4), (p5, 1), (p13, 1), (p353, 1)]
private def p386263 := certified 386263 5
  [(p2, 1), (p3, 3), (p23, 1), (p311, 1)]
private def p452953 := certified 452953 10
  [(p2, 3), (p3, 5), (p233, 1)]
private def p458929 := certified 458929 17
  [(p2, 4), (p3, 2), (p3187, 1)]
private def p530501 := certified 530501 2
  [(p2, 2), (p5, 3), (p1061, 1)]
private def p605257 := certified 605257 10
  [(p2, 3), (p3, 1), (p25219, 1)]
private def p627071 := certified 627071 7
  [(p2, 1), (p5, 1), (p73, 1), (p859, 1)]
private def p637499 := certified 637499 2
  [(p2, 1), (p318749, 1)]
private def p788387 := certified 788387 2
  [(p2, 1), (p19, 1), (p20747, 1)]
private def p826289 := certified 826289 3
  [(p2, 4), (p43, 1), (p1201, 1)]
private def p897497 := certified 897497 3
  [(p2, 3), (p43, 1), (p2609, 1)]
private def p1062121 := certified 1062121 19
  [(p2, 3), (p3, 1), (p5, 1), (p53, 1), (p167, 1)]
private def p1104409 := certified 1104409 7
  [(p2, 3), (p3, 3), (p5113, 1)]
private def p1274989 := certified 1274989 14
  [(p2, 2), (p3, 1), (p11, 1), (p13, 1), (p743, 1)]
private def p1337173 := certified 1337173 6
  [(p2, 2), (p3, 1), (p111431, 1)]
private def p1351061 := certified 1351061 2
  [(p2, 2), (p5, 1), (p43, 1), (p1571, 1)]
private def p1372471 := certified 1372471 3
  [(p2, 1), (p3, 1), (p5, 1), (p11, 1), (p4159, 1)]
private def p1436063 := certified 1436063 5
  [(p2, 1), (p61, 1), (p79, 1), (p149, 1)]
private def p1726943 := certified 1726943 5
  [(p2, 1), (p7, 1), (p293, 1), (p421, 1)]
private def p1936133 := certified 1936133 2
  [(p2, 2), (p11, 1), (p79, 1), (p557, 1)]
private def p2339287 := certified 2339287 11
  [(p2, 1), (p3, 1), (p43, 1), (p9067, 1)]
private def p2549951 := certified 2549951 37
  [(p2, 1), (p5, 2), (p13, 1), (p3923, 1)]
private def p2800639 := certified 2800639 3
  [(p2, 1), (p3, 2), (p19, 2), (p431, 1)]
private def p3436357 := certified 3436357 2
  [(p2, 2), (p3, 1), (p7, 1), (p11, 1), (p3719, 1)]
private def p3972091 := certified 3972091 7
  [(p2, 1), (p3, 1), (p5, 1), (p132403, 1)]
private def p4013423 := certified 4013423 5
  [(p2, 1), (p7, 1), (p286673, 1)]
private def p4045501 := certified 4045501 6
  [(p2, 2), (p3, 2), (p5, 3), (p29, 1), (p31, 1)]
private def p5099879 := certified 5099879 7
  [(p2, 1), (p7, 1), (p89, 1), (p4093, 1)]
private def p5099893 := certified 5099893 2
  [(p2, 2), (p3, 1), (p7, 1), (p109, 1), (p557, 1)]
private def p6214597 := certified 6214597 2
  [(p2, 2), (p3, 1), (p19, 1), (p97, 1), (p281, 1)]
private def p6364763 := certified 6364763 2
  [(p2, 1), (p1723, 1), (p1847, 1)]
private def p8023039 := certified 8023039 3
  [(p2, 1), (p3, 1), (p1337173, 1)]
private def p8616379 := certified 8616379 2
  [(p2, 1), (p3, 1), (p1436063, 1)]
private def p9877643 := certified 9877643 2
  [(p2, 1), (p463, 1), (p10667, 1)]
private def p10199767 := certified 10199767 3
  [(p2, 1), (p3, 1), (p859, 1), (p1979, 1)]
private def p11774627 := certified 11774627 2
  [(p2, 1), (p41, 1), (p143593, 1)]
private def p13521929 := certified 13521929 3
  [(p2, 3), (p7, 1), (p241463, 1)]
private def p16914253 := certified 16914253 2
  [(p2, 2), (p3, 1), (p17, 1), (p82913, 1)]
private def p20399531 := certified 20399531 2
  [(p2, 1), (p5, 1), (p331, 1), (p6163, 1)]
private def p21173623 := certified 21173623 3
  [(p2, 1), (p3, 1), (p691, 1), (p5107, 1)]
private def p23233597 := certified 23233597 2
  [(p2, 2), (p3, 1), (p1936133, 1)]
private def p31978103 := certified 31978103 5
  [(p2, 1), (p13, 1), (p19, 2), (p3407, 1)]
private def p37428593 := certified 37428593 3
  [(p2, 4), (p2339287, 1)]
private def p37807261 := certified 37807261 6
  [(p2, 2), (p3, 1), (p5, 1), (p149, 1), (p4229, 1)]
private def p37842577 := certified 37842577 5
  [(p2, 4), (p3, 1), (p788387, 1)]
private def p40799041 := certified 40799041 7
  [(p2, 6), (p3, 1), (p5, 1), (p42499, 1)]
private def p42798001 := certified 42798001 23
  [(p2, 4), (p3, 1), (p5, 3), (p7, 1), (p1019, 1)]
private def p49676819 := certified 49676819 2
  [(p2, 1), (p31, 1), (p223, 1), (p3593, 1)]
private def p78417893 := certified 78417893 2
  [(p2, 2), (p7, 1), (p2800639, 1)]
private def p81598067 := certified 81598067 2
  [(p2, 1), (p11, 1), (p23, 1), (p131, 1), (p1231, 1)]
private def p104055811 := certified 104055811 2
  [(p2, 1), (p3, 1), (p5, 1), (p17, 1), (p373, 1), (p547, 1)]
private def p156835787 := certified 156835787 2
  [(p2, 1), (p78417893, 1)]
private def p160146449 := certified 160146449 3
  [(p2, 4), (p7, 1), (p11, 1), (p43, 1), (p3023, 1)]
private def p163196129 := certified 163196129 3
  [(p2, 5), (p5099879, 1)]
private def p166709071 := certified 166709071 3
  [(p2, 1), (p3, 3), (p5, 1), (p11, 1), (p56131, 1)]
private def p184527613 := certified 184527613 5
  [(p2, 2), (p3, 3), (p233, 1), (p7333, 1)]
private def p190302181 := certified 190302181 2
  [(p2, 2), (p3, 1), (p5, 1), (p31, 1), (p101, 1), (p1013, 1)]
private def p193333703 := certified 193333703 5
  [(p2, 1), (p19, 1), (p181, 1), (p28109, 1)]
private def p229708343 := certified 229708343 5
  [(p2, 1), (p139, 1), (p826289, 1)]
private def p326392249 := certified 326392249 11
  [(p2, 3), (p3, 1), (p7, 1), (p13, 1), (p17, 1), (p59, 1), (p149, 1)]
private def p351949601 := certified 351949601 3
  [(p2, 5), (p5, 2), (p163, 1), (p2699, 1)]
private def p397414553 := certified 397414553 3
  [(p2, 3), (p49676819, 1)]
private def p630688787 := certified 630688787 2
  [(p2, 1), (p7, 1), (p13, 1), (p1399, 1), (p2477, 1)]
private def p652784471 := certified 652784471 11
  [(p2, 1), (p5, 1), (p13, 2), (p386263, 1)]
private def p773670461 := certified 773670461 2
  [(p2, 2), (p5, 1), (p643, 1), (p60161, 1)]
private def p826204747 := certified 826204747 2
  [(p2, 1), (p3, 1), (p31, 1), (p37, 1), (p271, 1), (p443, 1)]
private def p874560619 := certified 874560619 2
  [(p2, 1), (p3, 3), (p197, 1), (p229, 1), (p359, 1)]
private def p928404553 := certified 928404553 5
  [(p2, 3), (p3, 1), (p643, 1), (p60161, 1)]
private def p1305568919 := certified 1305568919 7
  [(p2, 1), (p23, 1), (p83, 1), (p341951, 1)]
private def p2611137817 := certified 2611137817 10
  [(p2, 3), (p3, 3), (p7, 1), (p1726943, 1)]
private def p3569833261 := certified 3569833261 2
  [(p2, 2), (p3, 2), (p5, 1), (p7, 2), (p37, 1), (p10939, 1)]
private def p5222275627 := certified 5222275627 2
  [(p2, 1), (p3, 1), (p23, 1), (p37842577, 1)]
private def p8980033963 := certified 8980033963 2
  [(p2, 1), (p3, 1), (p89, 1), (p821, 1), (p20483, 1)]
private def p10444551233 := certified 10444551233 3
  [(p2, 6), (p41, 1), (p269, 1), (p14797, 1)]
private def p20889102457 := certified 20889102457 5
  [(p2, 3), (p3, 2), (p59, 1), (p157, 1), (p31321, 1)]
private def p21552081511 := certified 21552081511 3
  [(p2, 1), (p3, 1), (p5, 1), (p179, 1), (p4013423, 1)]
private def p27852136591 := certified 27852136591 6
  [(p2, 1), (p3, 1), (p5, 1), (p928404553, 1)]
private def p33953080793 := certified 33953080793 3
  [(p2, 3), (p23, 1), (p184527613, 1)]
private def p41778204911 := certified 41778204911 14
  [(p2, 1), (p5, 1), (p13, 1), (p19, 1), (p16914253, 1)]
private def p44332519999 := certified 44332519999 11
  [(p2, 1), (p3, 1), (p13, 1), (p17, 1), (p4639, 1), (p7207, 1)]
private def p52171807073 := certified 52171807073 3
  [(p2, 5), (p7, 1), (p11, 1), (p21173623, 1)]
private def p83556409789 := certified 83556409789 2
  [(p2, 2), (p3, 3), (p773670461, 1)]
private def p84214334251 := certified 84214334251 2
  [(p2, 1), (p3, 2), (p5, 3), (p37428593, 1)]
private def p167112819547 := certified 167112819547 2
  [(p2, 1), (p3, 1), (p27852136591, 1)]
private def p175331482787 := certified 175331482787 2
  [(p2, 1), (p139, 1), (p630688787, 1)]
private def p180510049789 := certified 180510049789 10
  [(p2, 2), (p3, 1), (p53, 1), (p16823, 1), (p16871, 1)]
private def p198059637959 := certified 198059637959 7
  [(p2, 1), (p7, 1), (p13, 1), (p269, 1), (p4045501, 1)]
private def p213904408999 := certified 213904408999 6
  [(p2, 1), (p3, 1), (p7, 2), (p17, 1), (p42798001, 1)]
private def p233775310381 := certified 233775310381 6
  [(p2, 2), (p3, 1), (p5, 1), (p10613, 1), (p367121, 1)]
private def p299167005593 := certified 299167005593 5
  [(p2, 3), (p7, 1), (p13, 2), (p1777, 1), (p17789, 1)]
private def p334225639093 := certified 334225639093 6
  [(p2, 2), (p3, 1), (p27852136591, 1)]
private def p396119275919 := certified 396119275919 11
  [(p2, 1), (p198059637959, 1)]
private def p445634185417 := certified 445634185417 5
  [(p2, 3), (p3, 1), (p7, 1), (p22447, 1), (p118171, 1)]
private def p450325071577 := certified 450325071577 7
  [(p2, 3), (p3, 2), (p29, 1), (p83, 1), (p227, 1), (p11447, 1)]
private def p668451278147 := certified 668451278147 2
  [(p2, 1), (p29, 2), (p397414553, 1)]
private def p930019169561 := certified 930019169561 3
  [(p2, 3), (p5, 1), (p13, 1), (p281, 1), (p6364763, 1)]
private def p1188357827753 := certified 1188357827753 3
  [(p2, 3), (p3929, 1), (p37807261, 1)]
private def p1336902556279 := certified 1336902556279 3
  [(p2, 1), (p3, 1), (p139, 1), (p3539, 1), (p452953, 1)]
private def p1782536741651 := certified 1782536741651 6
  [(p2, 1), (p5, 2), (p7, 2), (p17, 1), (p42798001, 1)]
private def p1782536741669 := certified 1782536741669 2
  [(p2, 2), (p445634185417, 1)]
private def p2139044089991 := certified 2139044089991 7
  [(p2, 1), (p5, 1), (p213904408999, 1)]
private def p2376715655507 := certified 2376715655507 2
  [(p2, 1), (p1188357827753, 1)]
private def p2516522458799 := certified 2516522458799 13
  [(p2, 1), (p541, 1), (p3709, 1), (p627071, 1)]
private def p2673805112521 := certified 2673805112521 19
  [(p2, 3), (p3, 1), (p5, 1), (p97, 1), (p229708343, 1)]
private def p5347610225021 := certified 5347610225021 10
  [(p2, 2), (p5, 1), (p7, 1), (p239, 1), (p251, 1), (p599, 1), (p1063, 1)]
private def p10695220450027 := certified 10695220450027 2
  [(p2, 1), (p3, 1), (p7, 1), (p181, 1), (p751, 1), (p997, 1), (p1879, 1)]
private def p14260293933209 := certified 14260293933209 3
  [(p2, 3), (p1782536741651, 1)]
private def p21390440900033 := certified 21390440900033 3
  [(p2, 6), (p2087, 1), (p160146449, 1)]
private def p42780881799233 := certified 42780881799233 3
  [(p2, 6), (p605257, 1), (p1104409, 1)]
private def p42780881799841 := certified 42780881799841 14
  [(p2, 5), (p3, 1), (p5, 1), (p461, 1), (p193333703, 1)]
private def p42780881799907 := certified 42780881799907 2
  [(p2, 1), (p3, 1), (p17, 1), (p61, 1), (p857, 1), (p8023039, 1)]
private def p42780881800057 := certified 42780881800057 5
  [(p2, 3), (p3, 1), (p1782536741669, 1)]
private def p85561763600057 := certified 85561763600057 3
  [(p2, 3), (p61, 1), (p175331482787, 1)]
private def p171123527200081 := certified 171123527200081 37
  [(p2, 4), (p3, 1), (p5, 1), (p7, 1), (p13, 1), (p47, 1), (p166709071, 1)]
private def p342247054400129 := certified 342247054400129 3
  [(p2, 7), (p127, 1), (p15583, 1), (p1351061, 1)]
private def p684494108799953 := certified 684494108799953 3
  [(p2, 4), (p11, 1), (p557, 1), (p593, 1), (p11774627, 1)]
private def p1368988217599777 := certified 1368988217599777 5
  [(p2, 5), (p3, 1), (p79, 1), (p180510049789, 1)]
private def p2737976435197889 := certified 2737976435197889 3
  [(p2, 6), (p19, 1), (p23, 1), (p61, 1), (p1511, 1), (p1062121, 1)]
private def p5475952870394113 := certified 5475952870394113 11
  [(p2, 8), (p3, 3), (p2251, 1), (p351949601, 1)]
private def p10951905740778241 := certified 10951905740778241 17
  [(p2, 8), (p3, 1), (p5, 1), (p7, 1), (p43, 1), (p53, 1), (p337, 1), (p530501, 1)]
private def p21903811481556481 := certified 21903811481556481 19
  [(p2, 9), (p3, 1), (p5, 1), (p7, 1), (p43, 1), (p53, 1), (p337, 1), (p530501, 1)]
private def p43807622963104769 := certified 43807622963104769 3
  [(p2, 10), (p42780881799907, 1)]
private def p87615245926113281 := certified 87615245926113281 3
  [(p2, 13), (p5, 1), (p41, 1), (p52171807073, 1)]
private def p175230491852148737 := certified 175230491852148737 3
  [(p2, 12), (p42780881799841, 1)]
private def p350460983704158209 := certified 350460983704158209 3
  [(p2, 17), (p7, 1), (p107, 1), (p3569833261, 1)]
private def p700921967408250881 := certified 700921967408250881 3
  [(p2, 16), (p5, 1), (p2139044089991, 1)]
private def p1401843934816337921 := certified 1401843934816337921 3
  [(p2, 15), (p5, 1), (p19, 1), (p450325071577, 1)]
private def p2803687869632348161 := certified 2803687869632348161 19
  [(p2, 17), (p3, 2), (p5, 1), (p7, 1), (p11, 2), (p11369, 1), (p49363, 1)]
private def p5607375739264172033 := certified 5607375739264172033 3
  [(p2, 18), (p23, 1), (p930019169561, 1)]
private def p11214751478526509057 := certified 11214751478526509057 3
  [(p2, 18), (p11, 1), (p13, 1), (p299167005593, 1)]
private def p22429502957017890817 := certified 22429502957017890817 5
  [(p2, 21), (p3, 1), (p397, 1), (p8980033963, 1)]
private def p44859005914029490177 := certified 44859005914029490177 5
  [(p2, 21), (p3, 1), (p7, 1), (p101, 1), (p1021, 1), (p9877643, 1)]
private def p89718011828052688897 := certified 89718011828052688897 5
  [(p2, 21), (p3, 1), (p61, 1), (p233775310381, 1)]
private def p179436023656059240449 := certified 179436023656059240449 3
  [(p2, 27), (p7, 1), (p31, 1), (p229, 1), (p439, 1), (p61283, 1)]
private def p358872047312059760641 := certified 358872047312059760641 11
  [(p2, 23), (p3, 1), (p5, 1), (p7, 1), (p2141, 1), (p190302181, 1)]
private def p717744094624035635201 := certified 717744094624035635201 7
  [(p2, 26), (p5, 2), (p11, 1), (p43, 1), (p659, 1), (p1372471, 1)]
private def p1435488189247198855169 := certified 1435488189247198855169 3
  [(p2, 26), (p199, 1), (p1033, 1), (p104055811, 1)]
private def p2870976378493458186241 := certified 2870976378493458186241 21
  [(p2, 28), (p3, 1), (p5, 1), (p863, 1), (p826204747, 1)]
private def p5741952756983560929281 := certified 5741952756983560929281 3
  [(p2, 27), (p5, 1), (p7, 1), (p127, 1), (p1117, 1), (p8616379, 1)]
private def p11483905513964974374913 := certified 11483905513964974374913 5
  [(p2, 28), (p3, 1), (p14260293933209, 1)]
private def p22967811027927801266177 := certified 22967811027927801266177 3
  [(p2, 29), (p11, 1), (p4447, 1), (p874560619, 1)]
private def p45935622055812652859393 := certified 45935622055812652859393 3
  [(p2, 30), (p17, 1), (p2516522458799, 1)]
private def p91871244111575913594881 := certified 91871244111575913594881 3
  [(p2, 34), (p5, 1), (p2801, 1), (p4889, 1), (p78101, 1)]
private def p183742488222928488890369 := certified 183742488222928488890369 3
  [(p2, 34), (p127, 1), (p84214334251, 1)]
private def p367484976445685179088897 := certified 367484976445685179088897 3
  [(p2, 39), (p7, 1), (p29, 1), (p829, 1), (p3972091, 1)]
private def p734969952890270846550017 := certified 734969952890270846550017 3
  [(p2, 42), (p67, 1), (p941, 1), (p1201, 1), (p2207, 1)]
private def p1469939905779579620425729 := certified 1469939905779579620425729 11
  [(p2, 37), (p3, 2), (p13, 1), (p17, 1), (p107, 1), (p5801, 1), (p8663, 1)]
private def p2939879811556685339688961 := certified 2939879811556685339688961 7
  [(p2, 42), (p3, 5), (p5, 1), (p613, 1), (p897497, 1)]
private def p5879759623109934705541121 := certified 5879759623109934705541121 6
  [(p2, 37), (p5, 1), (p397, 1), (p21552081511, 1)]
private def p11759519246201452591316993 := certified 11759519246201452591316993 3
  [(p2, 40), (p47, 1), (p443, 1), (p5189, 1), (p98993, 1)]
private def p23519038492395208601239553 := certified 23519038492395208601239553 3
  [(p2, 40), (p23, 1), (p127, 1), (p229, 1), (p31978103, 1)]
private def p47038076984788218179223553 := certified 47038076984788218179223553 5
  [(p2, 42), (p3, 3), (p396119275919, 1)]
private def p94076153969534654916591617 := certified 94076153969534654916591617 3
  [(p2, 41), (p42780881799233, 1)]
private def p188152307938902184065761281 := certified 188152307938902184065761281 19
  [(p2, 42), (p3, 1), (p5, 1), (p458929, 1), (p6214597, 1)]
private def p376304615877751591573389313 := certified 376304615877751591573389313 7
  [(p2, 43), (p3, 2), (p109, 1), (p1877, 1), (p23233597, 1)]
private def p752609231755344853472378881 := certified 752609231755344853472378881 11
  [(p2, 46), (p3, 2), (p5, 1), (p7, 1), (p33953080793, 1)]
private def p1505218463509106410200760321 := certified 1505218463509106410200760321 7
  [(p2, 45), (p3, 2), (p5, 1), (p167, 1), (p421, 1), (p13521929, 1)]
private def p3010436927018212820401520641 := certified 3010436927018212820401520641 19
  [(p2, 46), (p3, 2), (p5, 1), (p167, 1), (p421, 1), (p13521929, 1)]
private def p6020873854035159003407843329 := certified 6020873854035159003407843329 29
  [(p2, 48), (p3, 2), (p2376715655507, 1)]
private def p12041747708046111158818570241 := certified 12041747708046111158818570241 3
  [(p2, 55), (p5, 1), (p7, 1), (p11, 1), (p41, 1), (p21173623, 1)]
private def p24083495416089407567870033921 := certified 24083495416089407567870033921 3
  [(p2, 49), (p5, 1), (p193, 1), (p44332519999, 1)]
private def p48166990832068476944869490689 := certified 48166990832068476944869490689 11
  [(p2, 50), (p3, 2), (p17, 1), (p29, 1), (p31, 2), (p2909, 1), (p3449, 1)]
private def p96333981664109932291974758401 := certified 96333981664109932291974758401 7
  [(p2, 51), (p3, 1), (p5, 2), (p3637, 1), (p156835787, 1)]
private def p192667963328219864583949516801 := certified 192667963328219864583949516801 13
  [(p2, 52), (p3, 1), (p5, 2), (p3637, 1), (p156835787, 1)]
private def p385335926656061426799199911937 := certified 385335926656061426799199911937 5
  [(p2, 53), (p3, 2), (p43, 1), (p557, 1), (p617, 1), (p321661, 1)]
private def p770671853311690508034172256257 := certified 770671853311690508034172256257 13
  [(p2, 54), (p3, 1), (p859, 1), (p4831, 1), (p3436357, 1)]

private theorem row0_0 : 2 ≤ T 0 0 := by
  unfold T start
  rw [starts_one]
  decide

set_option maxRecDepth 20000 in
private theorem row0_20 :
    637499 ≤ T 0 20 :=
  short_bound
    [p3, p5, p7,
     p13, p23, p43,
     p83, p163, p317,
     p631, p1259, p2503,
     p5003, p9973, p19937,
     p39869, p79699, p159389,
     p318751, p637499]
    (by decide +kernel) row0_0

set_option maxRecDepth 20000 in
private theorem row0_40 :
    668451278147 ≤ T 0 40 :=
  short_bound
    [p1274989, p2549951, p5099893,
     p10199767, p20399531, p40799041,
     p81598067, p163196129, p326392249,
     p652784471, p1305568919, p2611137817,
     p5222275627, p10444551233, p20889102457,
     p41778204911, p83556409789, p167112819547,
     p334225639093, p668451278147]
    (by decide +kernel) row0_20

set_option maxRecDepth 20000 in
private theorem row0_60 :
    700921967408250881 ≤ T 0 60 :=
  short_bound
    [p1336902556279, p2673805112521, p5347610225021,
     p10695220450027, p21390440900033, p42780881800057,
     p85561763600057, p171123527200081, p342247054400129,
     p684494108799953, p1368988217599777, p2737976435197889,
     p5475952870394113, p10951905740778241, p21903811481556481,
     p43807622963104769, p87615245926113281, p175230491852148737,
     p350460983704158209, p700921967408250881]
    (by decide +kernel) row0_40

set_option maxRecDepth 20000 in
private theorem row0_80 :
    734969952890270846550017 ≤ T 0 80 :=
  short_bound
    [p1401843934816337921, p2803687869632348161, p5607375739264172033,
     p11214751478526509057, p22429502957017890817, p44859005914029490177,
     p89718011828052688897, p179436023656059240449, p358872047312059760641,
     p717744094624035635201, p1435488189247198855169, p2870976378493458186241,
     p5741952756983560929281, p11483905513964974374913, p22967811027927801266177,
     p45935622055812652859393, p91871244111575913594881, p183742488222928488890369,
     p367484976445685179088897, p734969952890270846550017]
    (by decide +kernel) row0_60

set_option maxRecDepth 20000 in
private theorem row0_100 :
    770671853311690508034172256257 ≤ T 0 100 :=
  short_bound
    [p1469939905779579620425729, p2939879811556685339688961, p5879759623109934705541121,
     p11759519246201452591316993, p23519038492395208601239553, p47038076984788218179223553,
     p94076153969534654916591617, p188152307938902184065761281, p376304615877751591573389313,
     p752609231755344853472378881, p1505218463509106410200760321, p3010436927018212820401520641,
     p6020873854035159003407843329, p12041747708046111158818570241, p24083495416089407567870033921,
     p48166990832068476944869490689, p96333981664109932291974758401, p192667963328219864583949516801,
     p385335926656061426799199911937, p770671853311690508034172256257]
    (by decide +kernel) row0_80

set_option maxRecDepth 20000 in
private theorem row0_125 :
    25859456295694712210388632880478683137 ≤ T 0 125 :=
  long_bound (j := 54)
    [(42780881798804, 3), (42780881798787, 5), (42780881798753, 3),
     (42780881798733, 5), (42780881798732, 3), (42780881798718, 23),
     (42780881798685, 7), (42780881798662, 3), (42780881798564, 3),
     (42780881798515, 3), (42780881798466, 5), (42780881798433, 5),
     (42780881798381, 3), (42780881798323, 3), (42780881798294, 3),
     (42780881798244, 5), (42780881798234, 3), (42780881798170, 3),
     (42780881798124, 7), (42780881798113, 3), (42780881798082, 5),
     (42780881798062, 3), (42780881798000, 3), (42780881797965, 11),
     (42780881797922, 3)]
    (by decide +kernel) row0_100

set_option maxRecDepth 20000 in
private theorem row0_150 :
    867699367805993879448978127621226770659803137 ≤ T 0 150 :=
  long_bound (j := 79)
    [(42780881797908, 11), (42780881797869, 7), (42780881797848, 5),
     (42780881797814, 3), (42780881797698, 7), (42780881797691, 3),
     (42780881797654, 3), (42780881797640, 3), (42780881797443, 7),
     (42780881797353, 5), (42780881797297, 3), (42780881797242, 5),
     (42780881797168, 3), (42780881797158, 5), (42780881797135, 3),
     (42780881797130, 3), (42780881797113, 7), (42780881797073, 3),
     (42780881796999, 5), (42780881796996, 11), (42780881796955, 3),
     (42780881796920, 3), (42780881796747, 13), (42780881796717, 5),
     (42780881796696, 5)]
    (by decide +kernel) row0_125

set_option maxRecDepth 20000 in
private theorem row0_175 :
    29115159432770534461449912017919128261788064997703681 ≤ T 0 175 :=
  long_bound (j := 104)
    [(42780881796651, 5), (42780881796624, 5), (42780881796617, 3),
     (42780881796595, 3), (42780881796569, 3), (42780881796558, 5),
     (42780881796509, 3), (42780881796400, 3), (42780881796323, 3),
     (42780881796234, 5), (42780881796221, 3), (42780881796183, 11),
     (42780881796146, 3), (42780881796127, 3), (42780881796111, 7),
     (42780881796088, 3), (42780881796084, 11), (42780881795899, 3),
     (42780881795859, 5), (42780881795772, 5), (42780881795759, 3),
     (42780881795733, 5), (42780881795717, 3), (42780881795640, 19),
     (42780881795640, 7)]
    (by decide +kernel) row0_150

set_option maxRecDepth 20000 in
private theorem row0_200 :
    976942637310385544023786978017385019737061981012780394741761 ≤ T 0 200 :=
  long_bound (j := 129)
    [(42780881795602, 3), (42780881795574, 5), (42780881795565, 7),
     (42780881795423, 3), (42780881795323, 3), (42780881795300, 3),
     (42780881795260, 3), (42780881795141, 3), (42780881795130, 11),
     (42780881795066, 3), (42780881794911, 5), (42780881794803, 5),
     (42780881794720, 3), (42780881794641, 7), (42780881794542, 5),
     (42780881794484, 3), (42780881794434, 5), (42780881794284, 5),
     (42780881794138, 3), (42780881794119, 11), (42780881794114, 3),
     (42780881793980, 3), (42780881793810, 13), (42780881793713, 3),
     (42780881793640, 3)]
    (by decide +kernel) row0_175

set_option maxRecDepth 20000 in
private theorem row0_225 :
    32780755290215580961125368007040020366263788532950133980339829211137 ≤ T 0 225 :=
  long_bound (j := 154)
    [(42780881793566, 3), (42780881793487, 3), (42780881793416, 3),
     (42780881793400, 3), (42780881793330, 7), (42780881793013, 3),
     (42780881792931, 5), (42780881792659, 3), (42780881792627, 3),
     (42780881792608, 3), (42780881792580, 13), (42780881792562, 11),
     (42780881792537, 3), (42780881792523, 11), (42780881792516, 3),
     (42780881792370, 7), (42780881792369, 3), (42780881792340, 7),
     (42780881792328, 5), (42780881792209, 3), (42780881792156, 3),
     (42780881792121, 5), (42780881792114, 3), (42780881792044, 3),
     (42780881791922, 3)]
    (by decide +kernel) row0_200

set_option maxRecDepth 20000 in
private theorem row0_250 :
    1099939624261114619501902820357648472646401624681758181234127390777515442177 ≤ T 0 250 :=
  long_bound (j := 179)
    [(42780881791860, 7), (42780881791811, 3), (42780881791710, 11),
     (42780881791700, 3), (42780881791641, 5), (42780881791628, 3),
     (42780881791602, 13), (42780881791589, 3), (42780881791531, 3),
     (42780881791499, 3), (42780881791435, 3), (42780881791416, 11),
     (42780881791362, 5), (42780881791188, 5), (42780881791179, 5),
     (42780881791167, 5), (42780881791141, 3), (42780881791113, 5),
     (42780881791084, 3), (42780881790995, 3), (42780881790990, 13),
     (42780881790969, 11), (42780881790939, 5), (42780881790759, 5),
     (42780881790636, 5)]
    (by decide +kernel) row0_225

set_option maxRecDepth 20000 in
private theorem row0_275 :
    36907849324340831008565953379952537064911390107963612163116982176047415018479681537 ≤ T 0 275 :=
  long_bound (j := 204)
    [(42780881790213, 5), (42780881790172, 3), (42780881790131, 3),
     (42780881790120, 13), (42780881790060, 7), (42780881790040, 3),
     (42780881789976, 7), (42780881789946, 5), (42780881789901, 5),
     (42780881789832, 11), (42780881789829, 5), (42780881789826, 5),
     (42780881789688, 5), (42780881789205, 13), (42780881789205, 11),
     (42780881789085, 7), (42780881788995, 11), (42780881788888, 3),
     (42780881788575, 11), (42780881788542, 5), (42780881788491, 5),
     (42780881788450, 3), (42780881788446, 7), (42780881788327, 3),
     (42780881788278, 5)]
    (by decide +kernel) row0_250

set_option maxRecDepth 20000 in
private theorem row0_300 :
    1238421920366025985427374998379682952889261120228330457428325234334057103845677590481207297 ≤ T 0 300 :=
  long_bound (j := 229)
    [(42780881788252, 3), (42780881788206, 7), (42780881788195, 3),
     (42780881788163, 3), (42780881788114, 3), (42780881788026, 19),
     (42780881787853, 3), (42780881787843, 5), (42780881787793, 3),
     (42780881787776, 3), (42780881787756, 5), (42780881787639, 7),
     (42780881787535, 3), (42780881787479, 3), (42780881787387, 5),
     (42780881787195, 11), (42780881787180, 7), (42780881787116, 3),
     (42780881786943, 11), (42780881786918, 3), (42780881786749, 3),
     (42780881786559, 5), (42780881786542, 3), (42780881786531, 3),
     (42780881786419, 3)]
    (by decide +kernel) row0_275

set_option maxRecDepth 20000 in
private theorem row0_325 :
    41554544111144333168509161827940156854339344246290554340053784250077054456031608294534441187934209 ≤ T 0 325 :=
  long_bound (j := 254)
    [(42780881786364, 5), (42780881785947, 5), (42780881785835, 3),
     (42780881785777, 3), (42780881785691, 3), (42780881785506, 5),
     (42780881785430, 3), (42780881785228, 3), (42780881784974, 3),
     (42780881784922, 3), (42780881784789, 7), (42780881784652, 3),
     (42780881784579, 5), (42780881784526, 3), (42780881784080, 3),
     (42780881784033, 5), (42780881783996, 3), (42780881783935, 3),
     (42780881783630, 3), (42780881783599, 3), (42780881783514, 5),
     (42780881783491, 3), (42780881783330, 3), (42780881783269, 3),
     (42780881783241, 13)]
    (by decide +kernel) row0_300

set_option maxRecDepth 20000 in
private theorem row0_350 :
    1394339124562206358113721121227612156392859366657456713420621655088720789161264401975528662678609464393729 ≤ T 0 350 :=
  long_bound (j := 279)
    [(42780881783151, 5), (42780881783108, 3), (42780881782957, 3),
     (42780881782842, 5), (42780881782836, 5), (42780881782686, 5),
     (42780881782512, 7), (42780881782439, 3), (42780881782335, 7),
     (42780881782284, 7), (42780881782248, 5), (42780881782016, 3),
     (42780881781973, 3), (42780881781969, 13), (42780881781753, 5),
     (42780881781497, 3), (42780881781366, 5), (42780881781324, 23),
     (42780881781135, 7), (42780881781026, 3), (42780881780826, 5),
     (42780881780439, 13), (42780881780223, 5), (42780881780075, 3),
     (42780881779983, 13)]
    (by decide +kernel) row0_325

set_option maxRecDepth 20000 in
private theorem row0_375 :
    46786257335639462047783253518114469120825734503326589994149661176949027520737058445727404059142395483615152570369 ≤ T 0 375 :=
  long_bound (j := 304)
    [(42780881779845, 13), (42780881779668, 5), (42780881779556, 3),
     (42780881779546, 3), (42780881779409, 3), (42780881779362, 7),
     (42780881779362, 5), (42780881778960, 19), (42780881778455, 3),
     (42780881778364, 3), (42780881778345, 7), (42780881778207, 5),
     (42780881778105, 13), (42780881778084, 5), (42780881778032, 3),
     (42780881777460, 7), (42780881777420, 3), (42780881777272, 3),
     (42780881776572, 5), (42780881776531, 3), (42780881776485, 7),
     (42780881776390, 3), (42780881776374, 5), (42780881776050, 13),
     (42780881775939, 11)]
    (by decide +kernel) row0_350

set_option maxRecDepth 20000 in
private theorem row0_400 :
    1569886290204466629388855411908417217862720236918988935576945691721330486342056866144320068142754768749362179531742380033 ≤ T 0 400 :=
  long_bound (j := 329)
    [(42780881775777, 7), (42780881775512, 3), (42780881775436, 3),
     (42780881775431, 3), (42780881775328, 3), (42780881775257, 3),
     (42780881775147, 5), (42780881775056, 3), (42780881774962, 3),
     (42780881774927, 3), (42780881774836, 3), (42780881774693, 3),
     (42780881774667, 11), (42780881774561, 3), (42780881774367, 5),
     (42780881774360, 3), (42780881774344, 3), (42780881774220, 11),
     (42780881774193, 11), (42780881774136, 5), (42780881774103, 5),
     (42780881773730, 3), (42780881773641, 5), (42780881773473, 5),
     (42780881773248, 5)]
    (by decide +kernel) row0_375

set_option maxRecDepth 20000 in
private theorem row0_425 :
    52676642770159515135064889126465372798714422465421011060265686791733534334462765787029504634870458179070549026626314979602595841 ≤ T 0 425 :=
  long_bound (j := 354)
    [(42780881773179, 5), (42780881772915, 29), (42780881772849, 23),
     (42780881772825, 11), (42780881772761, 3), (42780881772730, 3),
     (42780881772666, 5), (42780881772498, 5), (42780881772420, 13),
     (42780881772382, 3), (42780881772365, 3), (42780881772358, 3),
     (42780881772270, 11), (42780881772181, 3), (42780881772158, 3),
     (42780881772129, 5), (42780881772047, 3), (42780881772028, 3),
     (42780881771930, 3), (42780881771895, 7), (42780881771589, 5),
     (42780881771563, 3), (42780881771481, 5), (42780881771455, 3),
     (42780881771430, 13)]
    (by decide +kernel) row0_400

set_option maxRecDepth 20000 in
private theorem row0_450 :
    1767534827676118618526972301271521635379249412202488575496998597225546960821145424072576163761265484787395861499368607933475056424845313 ≤ T 0 450 :=
  long_bound (j := 379)
    [(42780881771343, 11), (42780881771286, 5), (42780881771205, 19),
     (42780881770791, 7), (42780881770608, 7), (42780881770431, 5),
     (42780881770140, 7), (42780881770121, 3), (42780881770060, 3),
     (42780881769906, 5), (42780881769840, 7), (42780881769816, 7),
     (42780881769717, 5), (42780881769666, 5), (42780881769634, 3),
     (42780881769441, 7), (42780881769327, 5), (42780881769219, 7),
     (42780881769139, 3), (42780881769105, 7), (42780881768938, 3),
     (42780881768858, 3), (42780881768482, 3), (42780881768399, 3),
     (42780881767957, 3)]
    (by decide +kernel) row0_425

set_option maxRecDepth 30000 in
private theorem row0_475 : 87615245860771302*2^418+1 ≤ T 0 475 :=
  long_bound (j := 393)
    [(87615245860775532,11),(87615245860775481,11),(87615245860775403,11),(87615245860775333,3),
     (87615245860775187,13),(87615245860774727,3),(87615245860774611,5),(87615245860774295,3),
     (87615245860774179,5),(87615245860773951,13),(87615245860773802,3),(87615245860773774,23),
     (87615245860773748,3),(87615245860773686,3),(87615245860773408,23),(87615245860773341,3),
     (87615245860773145,3),(87615245860772847,5),(87615245860772575,3),(87615245860772274,7),
     (87615245860771980,11),(87615245860771776,11),(87615245860771381,3),(87615245860771358,3),
     (87615245860771302,7)]
    (by decide +kernel) row0_450

set_option maxRecDepth 30000 in
private theorem row0_500 : 87615245860765566*2^443+1 ≤ T 0 500 :=
  long_bound (j := 418)
    [(87615245860770947,3),(87615245860770610,3),(87615245860770590,3),(87615245860770499,3),
     (87615245860770227,3),(87615245860769958,7),(87615245860769703,5),(87615245860769650,3),
     (87615245860769636,3),(87615245860768707,5),(87615245860768554,7),(87615245860768408,3),
     (87615245860768025,3),(87615245860767730,3),(87615245860767725,3),(87615245860767558,5),
     (87615245860767524,3),(87615245860767270,7),(87615245860766973,5),(87615245860766923,3),
     (87615245860766789,3),(87615245860766280,19),(87615245860766019,7),(87615245860765960,3),
     (87615245860765566,11)]
    (by decide +kernel) row0_475

set_option maxRecDepth 30000 in
private theorem row0_525 : 87615245860761160*2^468+1 ≤ T 0 525 :=
  long_bound (j := 443)
    [(87615245860765390,3),(87615245860765323,5),(87615245860765099,3),(87615245860764956,3),
     (87615245860764456,5),(87615245860764198,5),(87615245860764172,3),(87615245860764134,3),
     (87615245860764078,13),(87615245860763789,3),(87615245860763770,3),(87615245860763705,3),
     (87615245860763565,19),(87615245860763235,7),(87615245860762978,3),(87615245860762859,3),
     (87615245860762033,3),(87615245860761948,5),(87615245860761928,3),(87615245860761605,3),
     (87615245860761597,5),(87615245860761558,5),(87615245860761399,5),(87615245860761296,3),
     (87615245860761160,3)]
    (by decide +kernel) row0_500

set_option maxRecDepth 30000 in
private theorem row0_550 : 87615245860756985*2^493+1 ≤ T 0 550 :=
  long_bound (j := 468)
    [(87615245860760934,7),(87615245860760904,5),(87615245860760844,5),(87615245860760473,3),
     (87615245860760396,3),(87615245860760119,3),(87615245860759964,3),(87615245860759782,5),
     (87615245860759611,5),(87615245860759573,3),(87615245860759404,5),(87615245860759353,7),
     (87615245860759049,3),(87615245860758997,3),(87615245860758569,3),(87615245860758432,5),
     (87615245860758389,3),(87615245860758124,3),(87615245860757984,3),(87615245860757916,5),
     (87615245860757616,5),(87615245860757587,3),(87615245860757517,5),(87615245860757452,3),
     (87615245860756985,3)]
    (by decide +kernel) row0_525

set_option maxRecDepth 30000 in
private theorem row0_575 : 87615245860751520*2^518+1 ≤ T 0 575 :=
  long_bound (j := 493)
    [(87615245860756965,7),(87615245860756932,5),(87615245860756606,3),(87615245860755789,7),
     (87615245860755700,3),(87615245860755362,3),(87615245860755112,3),(87615245860754885,3),
     (87615245860754472,11),(87615245860754405,3),(87615245860754311,3),(87615245860754235,7),
     (87615245860754142,11),(87615245860754057,3),(87615245860753903,3),(87615245860753725,31),
     (87615245860753684,3),(87615245860753485,11),(87615245860753255,3),(87615245860752894,7),
     (87615245860752279,5),(87615245860752245,3),(87615245860752097,3),(87615245860751529,11),
     (87615245860751520,17)]
    (by decide +kernel) row0_550

set_option maxRecDepth 30000 in
private theorem row0_600 : 87615245860745954*2^543+1 ≤ T 0 600 :=
  long_bound (j := 518)
    [(87615245860750689,5),(87615245860750678,3),(87615245860750500,7),(87615245860750459,3),
     (87615245860750302,5),(87615245860750153,3),(87615245860750049,3),(87615245860749534,5),
     (87615245860749461,3),(87615245860748907,5),(87615245860748489,3),(87615245860748455,3),
     (87615245860748265,7),(87615245860748068,3),(87615245860748061,5),(87615245860748013,5),
     (87615245860747905,7),(87615245860747513,3),(87615245860747134,7),(87615245860746822,7),
     (87615245860746731,3),(87615245860746621,5),(87615245860746443,3),(87615245860746019,3),
     (87615245860745954,3)]
    (by decide +kernel) row0_575

set_option maxRecDepth 30000 in
private theorem row0_625 : 87615245860740415*2^568+1 ≤ T 0 625 :=
  long_bound (j := 543)
    [(87615245860745727,5),(87615245860745526,5),(87615245860745494,3),(87615245860745387,3),
     (87615245860745371,3),(87615245860745324,3),(87615245860744900,3),(87615245860744842,5),
     (87615245860744435,3),(87615245860744349,3),(87615245860743582,19),(87615245860743296,3),
     (87615245860743180,7),(87615245860743006,5),(87615245860742962,3),(87615245860742636,3),
     (87615245860742386,3),(87615245860742268,5),(87615245860742142,11),(87615245860741902,5),
     (87615245860741855,3),(87615245860741563,5),(87615245860741479,5),(87615245860740782,3),
     (87615245860740415,3)]
    (by decide +kernel) row0_600

set_option maxRecDepth 30000 in
private theorem row0_650 : 87615245860734284*2^593+1 ≤ T 0 650 :=
  long_bound (j := 568)
    [(87615245860740215,3),(87615245860740057,7),(87615245860739849,3),(87615245860739598,7),
     (87615245860739466,5),(87615245860738933,3),(87615245860738799,3),(87615245860738671,5),
     (87615245860737894,19),(87615245860737870,19),(87615245860737509,3),(87615245860737217,3),
     (87615245860737144,7),(87615245860737124,3),(87615245860735755,7),(87615245860735750,3),
     (87615245860735586,3),(87615245860735395,17),(87615245860735040,3),(87615245860734856,3),
     (87615245860734704,3),(87615245860734628,3),(87615245860734617,3),(87615245860734562,3),
     (87615245860734284,3)]
    (by decide +kernel) row0_625

set_option maxRecDepth 30000 in
private theorem row0_675 : 87615245860728294*2^618+1 ≤ T 0 675 :=
  long_bound (j := 593)
    [(87615245860734109,3),(87615245860734075,7),(87615245860733101,3),(87615245860732464,11),
     (87615245860732347,7),(87615245860732191,29),(87615245860731778,3),(87615245860731555,7),
     (87615245860731507,13),(87615245860730925,11),(87615245860730902,3),(87615245860730861,3),
     (87615245860730703,5),(87615245860730691,11),(87615245860730620,3),(87615245860730591,3),
     (87615245860730452,3),(87615245860730267,3),(87615245860730137,3),(87615245860730055,7),
     (87615245860729758,5),(87615245860729571,3),(87615245860729341,5),(87615245860729125,13),
     (87615245860728294,5)]
    (by decide +kernel) row0_650

set_option maxRecDepth 30000 in
private theorem row0_700 : 87615245860721754*2^643+1 ≤ T 0 700 :=
  long_bound (j := 618)
    [(87615245860728236,3),(87615245860728208,3),(87615245860728150,7),(87615245860727845,3),
     (87615245860727367,5),(87615245860727188,3),(87615245860727016,5),(87615245860726719,5),
     (87615245860726292,3),(87615245860726110,7),(87615245860725888,5),(87615245860725600,11),
     (87615245860725576,13),(87615245860724548,3),(87615245860724183,3),(87615245860723657,3),
     (87615245860723601,3),(87615245860723215,7),(87615245860723148,3),(87615245860722847,3),
     (87615245860722725,3),(87615245860722561,5),(87615245860722300,11),(87615245860721808,5),
     (87615245860721754,5)]
    (by decide +kernel) row0_675

set_option maxRecDepth 30000 in
private theorem row0_725 : 87615245860715625*2^668+1 ≤ T 0 725 :=
  long_bound (j := 643)
    [(87615245860721701,3),(87615245860721489,3),(87615245860720788,5),(87615245860720671,13),
     (87615245860720272,5),(87615245860719968,3),(87615245860719838,3),(87615245860719830,3),
     (87615245860719775,3),(87615245860718874,7),(87615245860718319,5),(87615245860717836,7),
     (87615245860717341,5),(87615245860716890,3),(87615245860716853,3),(87615245860716696,7),
     (87615245860716687,5),(87615245860716456,5),(87615245860716387,13),(87615245860716386,3),
     (87615245860716168,11),(87615245860716149,3),(87615245860715949,5),(87615245860715850,13),
     (87615245860715625,7)]
    (by decide +kernel) row0_700

set_option maxRecDepth 30000 in
private theorem row0_750 : 87615245860708209*2^693+1 ≤ T 0 750 :=
  long_bound (j := 668)
    [(87615245860715408,3),(87615245860715235,41),(87615245860714727,3),(87615245860714677,5),
     (87615245860713788,3),(87615245860713318,5),(87615245860713317,3),(87615245860712850,11),
     (87615245860712846,3),(87615245860712547,7),(87615245860712340,7),(87615245860711908,7),
     (87615245860711625,3),(87615245860711597,3),(87615245860710899,3),(87615245860710621,5),
     (87615245860710528,5),(87615245860710520,3),(87615245860710426,7),(87615245860710087,5),
     (87615245860709780,3),(87615245860709329,3),(87615245860709250,13),(87615245860709010,7),
     (87615245860708209,17)]
    (by decide +kernel) row0_725

set_option maxRecDepth 30000 in
private theorem row0_775 : 87615245860701297*2^718+1 ≤ T 0 775 :=
  long_bound (j := 693)
    [(87615245860708038,5),(87615245860708034,3),(87615245860708015,3),(87615245860707903,5),
     (87615245860707895,3),(87615245860707642,5),(87615245860706866,3),(87615245860706808,5),
     (87615245860706655,11),(87615245860706586,7),(87615245860706332,3),(87615245860706294,3),
     (87615245860704729,5),(87615245860704515,3),(87615245860704438,7),(87615245860704176,3),
     (87615245860704109,3),(87615245860703337,5),(87615245860703026,3),(87615245860702610,3),
     (87615245860702263,5),(87615245860701755,3),(87615245860701588,7),(87615245860701483,5),
     (87615245860701297,11)]
    (by decide +kernel) row0_750

set_option maxRecDepth 30000 in
private theorem row0_800 : 87615245860694019*2^743+1 ≤ T 0 800 :=
  long_bound (j := 718)
    [(87615245860701021,7),(87615245860700890,3),(87615245860700690,3),(87615245860700523,5),
     (87615245860700259,5),(87615245860699908,7),(87615245860699784,3),(87615245860699468,3),
     (87615245860699457,3),(87615245860698927,5),(87615245860698648,5),(87615245860698645,11),
     (87615245860698557,3),(87615245860698298,3),(87615245860697729,3),(87615245860696417,3),
     (87615245860696382,3),(87615245860696245,7),(87615245860696164,11),(87615245860696144,3),
     (87615245860695891,7),(87615245860695763,3),(87615245860695378,5),(87615245860694365,3),
     (87615245860694019,5)]
    (by decide +kernel) row0_775

set_option maxRecDepth 30000 in
private theorem row0_825 : 87615245860687975*2^768+1 ≤ T 0 825 :=
  long_bound (j := 743)
    [(87615245860693665,7),(87615245860693643,3),(87615245860693533,5),(87615245860692915,19),
     (87615245860692627,5),(87615245860692530,3),(87615245860692240,7),(87615245860692101,3),
     (87615245860692021,5),(87615245860691991,5),(87615245860691919,5),(87615245860691702,3),
     (87615245860691493,19),(87615245860691478,5),(87615245860690605,7),(87615245860690559,3),
     (87615245860690491,5),(87615245860690319,3),(87615245860690147,3),(87615245860690071,7),
     (87615245860689760,3),(87615245860688183,3),(87615245860688170,3),(87615245860688094,5),
     (87615245860687975,3)]
    (by decide +kernel) row0_800

set_option maxRecDepth 30000 in
private theorem row0_850 : 87615245860680873*2^793+1 ≤ T 0 850 :=
  long_bound (j := 768)
    [(87615245860687839,29),(87615245860687245,7),(87615245860686870,7),(87615245860686702,5),
     (87615245860686606,5),(87615245860685350,3),(87615245860685309,3),(87615245860685292,5),
     (87615245860684878,5),(87615245860684767,7),(87615245860684665,7),(87615245860684311,5),
     (87615245860684260,37),(87615245860683660,17),(87615245860683321,7),(87615245860683123,7),
     (87615245860683095,3),(87615245860682857,3),(87615245860682666,3),(87615245860682512,3),
     (87615245860682334,7),(87615245860681657,3),(87615245860681637,3),(87615245860681108,3),
     (87615245860680873,5)]
    (by decide +kernel) row0_825

set_option maxRecDepth 30000 in
private theorem row0_875 : 87615245860673500*2^818+1 ≤ T 0 875 :=
  long_bound (j := 793)
    [(87615245860680675,7),(87615245860680549,5),(87615245860679802,5),(87615245860679553,5),
     (87615245860679260,3),(87615245860679186,3),(87615245860678978,3),(87615245860678925,3),
     (87615245860678360,3),(87615245860677426,7),(87615245860677330,7),(87615245860677180,7),
     (87615245860677028,3),(87615245860676976,23),(87615245860676401,3),(87615245860676121,5),
     (87615245860676077,3),(87615245860675562,3),(87615245860674246,5),(87615245860674213,5),
     (87615245860674144,5),(87615245860673766,7),(87615245860673755,3),(87615245860673711,3),
     (87615245860673500,3)]
    (by decide +kernel) row0_850

set_option maxRecDepth 30000 in
private theorem row0_900 : 87615245860665891*2^843+1 ≤ T 0 900 :=
  long_bound (j := 818)
    [(87615245860673291,3),(87615245860673283,11),(87615245860673181,5),(87615245860673032,3),
     (87615245860673006,3),(87615245860672837,3),(87615245860672506,5),(87615245860672270,3),
     (87615245860671854,3),(87615245860671715,3),(87615245860671276,5),(87615245860671159,5),
     (87615245860671089,3),(87615245860671016,3),(87615245860670480,3),(87615245860670262,11),
     (87615245860669470,7),(87615245860669032,5),(87615245860668786,5),(87615245860668289,3),
     (87615245860668207,5),(87615245860668061,3),(87615245860667048,3),(87615245860667010,7),
     (87615245860665891,7)]
    (by decide +kernel) row0_875

set_option maxRecDepth 30000 in
private theorem row0_925 : 87615245860658230*2^868+1 ≤ T 0 925 :=
  long_bound (j := 843)
    [(87615245860665738,37),(87615245860665726,5),(87615245860664928,5),(87615245860664814,5),
     (87615245860664622,5),(87615245860664576,3),(87615245860664545,3),(87615245860664447,3),
     (87615245860664317,3),(87615245860663871,3),(87615245860663258,3),(87615245860662815,3),
     (87615245860662778,3),(87615245860662089,3),(87615245860661605,3),(87615245860661471,3),
     (87615245860661208,7),(87615245860660791,5),(87615245860660399,3),(87615245860659869,3),
     (87615245860659655,3),(87615245860659599,3),(87615245860659282,7),(87615245860658579,3),
     (87615245860658230,3)]
    (by decide +kernel) row0_900

set_option maxRecDepth 30000 in
private theorem row0_950 : 87615245860648871*2^893+1 ≤ T 0 950 :=
  long_bound (j := 868)
    [(87615245860658015,3),(87615245860657872,11),(87615245860656777,5),(87615245860656075,13),
     (87615245860655879,3),(87615245860655079,5),(87615245860654115,3),(87615245860653915,7),
     (87615245860653375,11),(87615245860652755,3),(87615245860652631,7),(87615245860652337,5),
     (87615245860651995,7),(87615245860651755,11),(87615245860651574,3),(87615245860650756,5),
     (87615245860650725,3),(87615245860650708,5),(87615245860650689,3),(87615245860650607,3),
     (87615245860650255,7),(87615245860649628,5),(87615245860649277,5),(87615245860648975,3),
     (87615245860648871,3)]
    (by decide +kernel) row0_925

set_option maxRecDepth 30000 in
private theorem row0_975 : 87615245860641768*2^918+1 ≤ T 0 975 :=
  long_bound (j := 893)
    [(87615245860648777,3),(87615245860648574,3),(87615245860648086,5),(87615245860647929,3),
     (87615245860647682,3),(87615245860646966,3),(87615245860646863,3),(87615245860646775,23),
     (87615245860646172,7),(87615245860645685,3),(87615245860645510,3),(87615245860644936,5),
     (87615245860644894,5),(87615245860644699,5),(87615245860644348,13),(87615245860644275,3),
     (87615245860643782,3),(87615245860643307,5),(87615245860642687,3),(87615245860642478,3),
     (87615245860642473,5),(87615245860642467,5),(87615245860642317,5),(87615245860642098,5),
     (87615245860641768,5)]
    (by decide +kernel) row0_950

set_option maxRecDepth 30000 in
private theorem row0_1000 : 87615245860631430*2^943+1 ≤ T 0 1000 :=
  long_bound (j := 918)
    [(87615245860641702,5),(87615245860641403,3),(87615245860640891,3),(87615245860640653,3),
     (87615245860640397,5),(87615245860639996,3),(87615245860638876,5),(87615245860638682,3),
     (87615245860638626,3),(87615245860638325,3),(87615245860637730,7),(87615245860637434,3),
     (87615245860637187,5),(87615245860636872,5),(87615245860636503,5),(87615245860635564,5),
     (87615245860635339,5),(87615245860634755,3),(87615245860634690,3),(87615245860633710,13),
     (87615245860633130,3),(87615245860632960,7),(87615245860632668,3),(87615245860632577,3),
     (87615245860631430,11)]
    (by decide +kernel) row0_975

set_option maxRecDepth 30000 in
private theorem row0_1025 : 87615245860622263*2^968+1 ≤ T 0 1025 :=
  long_bound (j := 943)
    [(87615245860631358,11),(87615245860631148,5),(87615245860630423,3),(87615245860630112,3),
     (87615245860629718,3),(87615245860629110,3),(87615245860628808,5),(87615245860628319,5),
     (87615245860628058,7),(87615245860628048,3),(87615245860627383,5),(87615245860627196,3),
     (87615245860626961,3),(87615245860626816,5),(87615245860626738,5),(87615245860626204,5),
     (87615245860625943,7),(87615245860625760,17),(87615245860624827,11),(87615245860624751,3),
     (87615245860624201,3),(87615245860623630,11),(87615245860623348,5),(87615245860622654,3),
     (87615245860622263,3)]
    (by decide +kernel) row0_1000

set_option maxRecDepth 30000 in
private theorem row0_1050 : 87615245860612526*2^993+1 ≤ T 0 1050 :=
  long_bound (j := 968)
    [(87615245860621626,5),(87615245860621263,5),(87615245860620452,3),(87615245860619761,3),
     (87615245860617753,5),(87615245860617462,7),(87615245860617456,7),(87615245860617400,3),
     (87615245860617281,3),(87615245860617144,5),(87615245860616565,11),(87615245860616560,3),
     (87615245860616031,5),(87615245860615660,3),(87615245860615577,3),(87615245860615408,3),
     (87615245860615370,3),(87615245860615344,5),(87615245860615005,19),(87615245860614477,5),
     (87615245860613498,3),(87615245860612893,5),(87615245860612784,3),(87615245860612780,3),
     (87615245860612526,3)]
    (by decide +kernel) row0_1025

set_option maxRecDepth 30000 in
private theorem row0_1075 : 87615245860600257*2^1018+1 ≤ T 0 1075 :=
  long_bound (j := 993)
    [(87615245860612107,7),(87615245860611809,3),(87615245860611043,3),(87615245860610894,3),
     (87615245860609792,3),(87615245860609737,5),(87615245860609413,7),(87615245860608981,5),
     (87615245860608762,7),(87615245860608722,3),(87615245860608573,11),(87615245860608450,7),
     (87615245860608078,5),(87615245860607504,3),(87615245860606921,3),(87615245860606365,7),
     (87615245860605970,3),(87615245860604570,3),(87615245860604385,41),(87615245860604073,5),
     (87615245860603440,11),(87615245860602620,3),(87615245860601161,3),(87615245860601144,3),
     (87615245860600257,7)]
    (by decide +kernel) row0_1050

set_option maxRecDepth 30000 in
private theorem row0_1100 : 87615245860590345*2^1043+1 ≤ T 0 1100 :=
  long_bound (j := 1018)
    [(87615245860600185,11),(87615245860598866,3),(87615245860598391,5),(87615245860597725,7),
     (87615245860597677,5),(87615245860597351,3),(87615245860597004,3),(87615245860596093,5),
     (87615245860595999,3),(87615245860595170,3),(87615245860595010,7),(87615245860594905,13),
     (87615245860594641,13),(87615245860594635,11),(87615245860594409,3),(87615245860594132,3),
     (87615245860593582,5),(87615245860592497,3),(87615245860592103,5),(87615245860591864,3),
     (87615245860591784,3),(87615245860591660,3),(87615245860591400,3),(87615245860590895,3),
     (87615245860590345,11)]
    (by decide +kernel) row0_1075

set_option maxRecDepth 30000 in
private theorem row0_1125 : 87615245860579615*2^1068+1 ≤ T 0 1125 :=
  long_bound (j := 1043)
    [(87615245860589916,5),(87615245860589351,3),(87615245860589085,11),(87615245860588874,3),
     (87615245860588821,5),(87615245860588443,5),(87615245860588267,3),(87615245860588205,3),
     (87615245860587447,5),(87615245860587228,5),(87615245860586775,7),(87615245860586774,3),
     (87615245860586503,3),(87615245860585664,3),(87615245860585423,3),(87615245860584482,3),
     (87615245860584418,3),(87615245860584143,3),(87615245860583994,5),(87615245860583835,7),
     (87615245860583053,3),(87615245860582268,3),(87615245860581667,3),(87615245860580442,5),
     (87615245860579615,3)]
    (by decide +kernel) row0_1100

set_option maxRecDepth 30000 in
private theorem row0_1150 : 87615245860570814*2^1093+1 ≤ T 0 1150 :=
  long_bound (j := 1068)
    [(87615245860579203,5),(87615245860577988,5),(87615245860577810,3),(87615245860577482,3),
     (87615245860577250,7),(87615245860576659,5),(87615245860576427,3),(87615245860576360,3),
     (87615245860575834,7),(87615245860575568,3),(87615245860575056,3),(87615245860574988,11),
     (87615245860574898,5),(87615245860574404,3),(87615245860574201,3),(87615245860573963,3),
     (87615245860573808,3),(87615245860573659,5),(87615245860573535,3),(87615245860573336,3),
     (87615245860572371,3),(87615245860571844,5),(87615245860571604,5),(87615245860571188,3),
     (87615245860570814,3)]
    (by decide +kernel) row0_1125

set_option maxRecDepth 30000 in
private theorem row0_1175 : 87615245860560483*2^1118+1 ≤ T 0 1175 :=
  long_bound (j := 1093)
    [(87615245860570005,7),(87615245860569597,5),(87615245860569462,5),(87615245860569384,11),
     (87615245860569378,5),(87615245860569314,3),(87615245860568827,3),(87615245860568378,3),
     (87615245860568232,7),(87615245860568135,3),(87615245860567815,7),(87615245860567356,5),
     (87615245860566495,7),(87615245860566417,5),(87615245860566006,5),(87615245860565888,3),
     (87615245860565263,3),(87615245860564172,3),(87615245860563975,7),(87615245860563639,11),
     (87615245860563405,23),(87615245860562051,3),(87615245860561905,11),(87615245860561560,7),
     (87615245860560483,5)]
    (by decide +kernel) row0_1150

set_option maxRecDepth 30000 in
private theorem row0_1200 : 87615245860550726*2^1143+1 ≤ T 0 1200 :=
  long_bound (j := 1118)
    [(87615245860560311,3),(87615245860559916,5),(87615245860559700,7),(87615245860559655,11),
     (87615245860559337,5),(87615245860559290,3),(87615245860559288,3),(87615245860559193,5),
     (87615245860559034,5),(87615245860557712,3),(87615245860557584,3),(87615245860557124,3),
     (87615245860556477,3),(87615245860556437,3),(87615245860556298,5),(87615245860555057,3),
     (87615245860554246,7),(87615245860553988,7),(87615245860553558,3),(87615245860553335,3),
     (87615245860552547,3),(87615245860552330,3),(87615245860552095,13),(87615245860551840,7),
     (87615245860550726,3)]
    (by decide +kernel) row0_1175

set_option maxRecDepth 30000 in
private theorem row0_1225 : 87615245860540435*2^1168+1 ≤ T 0 1225 :=
  long_bound (j := 1143)
    [(87615245860550688,17),(87615245860550169,17),(87615245860550037,11),(87615245860549097,3),
     (87615245860548958,3),(87615245860548728,3),(87615245860548628,3),(87615245860548575,3),
     (87615245860547475,11),(87615245860545683,3),(87615245860545607,3),(87615245860545350,3),
     (87615245860545025,3),(87615245860544798,3),(87615245860544209,3),(87615245860543485,11),
     (87615245860543393,3),(87615245860542891,5),(87615245860542685,3),(87615245860541244,5),
     (87615245860541080,3),(87615245860540910,3),(87615245860540612,3),(87615245860540496,3),
     (87615245860540435,3)]
    (by decide +kernel) row0_1200

set_option maxRecDepth 30000 in
private theorem row0_1250 : 87615245860525991*2^1193+1 ≤ T 0 1250 :=
  long_bound (j := 1168)
    [(87615245860540371,5),(87615245860540228,3),(87615245860539489,5),(87615245860538386,3),
     (87615245860537761,5),(87615245860537459,3),(87615245860537061,3),(87615245860536430,3),
     (87615245860536249,7),(87615245860535313,5),(87615245860533771,7),(87615245860533052,3),
     (87615245860532579,3),(87615245860531519,3),(87615245860531254,5),(87615245860530900,7),
     (87615245860530855,7),(87615245860530222,7),(87615245860530054,5),(87615245860529283,11),
     (87615245860529076,5),(87615245860529022,11),(87615245860527750,37),(87615245860526041,3),
     (87615245860525991,3)]
    (by decide +kernel) row0_1225

set_option maxRecDepth 30000 in
private theorem row0_1275 : 87615245860514769*2^1218+1 ≤ T 0 1275 :=
  long_bound (j := 1193)
    [(87615245860525692,11),(87615245860525590,17),(87615245860525071,5),(87615245860524713,3),
     (87615245860524585,19),(87615245860522956,29),(87615245860522630,3),(87615245860522118,3),
     (87615245860521942,7),(87615245860521681,11),(87615245860521177,5),(87615245860520714,3),
     (87615245860520649,5),(87615245860520354,3),(87615245860520038,3),(87615245860519310,3),
     (87615245860519173,5),(87615245860519080,7),(87615245860518217,3),(87615245860517799,19),
     (87615245860517244,5),(87615245860517075,3),(87615245860516653,7),(87615245860515120,17),
     (87615245860514769,5)]
    (by decide +kernel) row0_1250

set_option maxRecDepth 30000 in
private theorem row0_1300 : 87615245860502054*2^1243+1 ≤ T 0 1300 :=
  long_bound (j := 1218)
    [(87615245860514517,5),(87615245860514248,3),(87615245860513994,3),(87615245860513992,11),
     (87615245860512416,3),(87615245860512217,3),(87615245860511910,7),(87615245860511875,3),
     (87615245860511807,3),(87615245860510998,11),(87615245860508603,3),(87615245860508452,3),
     (87615245860507460,3),(87615245860507236,5),(87615245860506873,5),(87615245860505935,3),
     (87615245860505906,3),(87615245860505877,5),(87615245860505624,3),(87615245860504377,7),
     (87615245860503737,3),(87615245860503678,7),(87615245860502634,7),(87615245860502224,3),
     (87615245860502054,3)]
    (by decide +kernel) row0_1275

set_option maxRecDepth 30000 in
private theorem row0_1325 : 87615245860490716*2^1268+1 ≤ T 0 1325 :=
  long_bound (j := 1243)
    [(87615245860500988,3),(87615245860500774,17),(87615245860500567,7),(87615245860500137,3),
     (87615245860499218,3),(87615245860498803,5),(87615245860498750,3),(87615245860498701,7),
     (87615245860498641,5),(87615245860498478,3),(87615245860498212,11),(87615245860497711,7),
     (87615245860497498,7),(87615245860497306,5),(87615245860496920,3),(87615245860496342,3),
     (87615245860495798,3),(87615245860494659,3),(87615245860494363,5),(87615245860493184,5),
     (87615245860493182,3),(87615245860492785,7),(87615245860491252,11),(87615245860491111,11),
     (87615245860490716,3)]
    (by decide +kernel) row0_1300

set_option maxRecDepth 30000 in
private theorem row0_1350 : 87615245860480830*2^1293+1 ≤ T 0 1350 :=
  long_bound (j := 1268)
    [(87615245860489403,3),(87615245860489282,3),(87615245860488731,3),(87615245860488195,11),
     (87615245860488173,3),(87615245860488003,5),(87615245860487891,3),(87615245860487776,3),
     (87615245860487358,5),(87615245860486650,7),(87615245860485956,3),(87615245860485930,13),
     (87615245860485464,3),(87615245860485013,3),(87615245860484069,3),(87615245860483521,5),
     (87615245860483388,3),(87615245860483047,11),(87615245860482954,5),(87615245860482678,7),
     (87615245860481990,3),(87615245860481350,3),(87615245860481114,3),(87615245860481053,3),
     (87615245860480830,7)]
    (by decide +kernel) row0_1325

set_option maxRecDepth 30000 in
private theorem row0_1375 : 87615245860472472*2^1318+1 ≤ T 0 1375 :=
  long_bound (j := 1293)
    [(87615245860480422,19),(87615245860480355,3),(87615245860480270,3),(87615245860479630,7),
     (87615245860478463,5),(87615245860478270,3),(87615245860478188,3),(87615245860478183,3),
     (87615245860477407,7),(87615245860477397,3),(87615245860476957,5),(87615245860476474,17),
     (87615245860476088,3),(87615245860475021,3),(87615245860474426,3),(87615245860474061,3),
     (87615245860473898,3),(87615245860473849,5),(87615245860473792,5),(87615245860473584,3),
     (87615245860473243,5),(87615245860473095,3),(87615245860472791,3),(87615245860472691,5),
     (87615245860472472,7)]
    (by decide +kernel) row0_1350

set_option maxRecDepth 30000 in
private theorem row0_1400 : 87615245860462779*2^1343+1 ≤ T 0 1400 :=
  long_bound (j := 1318)
    [(87615245860472214,5),(87615245860471858,3),(87615245860471761,5),(87615245860471452,7),
     (87615245860471401,7),(87615245860471312,3),(87615245860470716,3),(87615245860470595,3),
     (87615245860469780,3),(87615245860469295,7),(87615245860468208,3),(87615245860467624,5),
     (87615245860467474,5),(87615245860466418,17),(87615245860466106,5),(87615245860465635,7),
     (87615245860465590,13),(87615245860465558,3),(87615245860465500,11),(87615245860465227,7),
     (87615245860464534,5),(87615245860464081,5),(87615245860463049,11),(87615245860463020,3),
     (87615245860462779,5)]
    (by decide +kernel) row0_1375

set_option maxRecDepth 30000 in
private theorem row0_1425 : 87615245860451937*2^1368+1 ≤ T 0 1425 :=
  long_bound (j := 1343)
    [(87615245860462573,3),(87615245860462509,11),(87615245860461904,3),(87615245860461590,3),
     (87615245860461418,3),(87615245860461336,5),(87615245860461100,3),(87615245860461086,3),
     (87615245860460728,3),(87615245860460610,7),(87615245860459954,3),(87615245860459676,3),
     (87615245860459426,3),(87615245860458876,5),(87615245860458667,3),(87615245860458374,3),
     (87615245860458351,5),(87615245860456491,5),(87615245860456284,5),(87615245860454781,11),
     (87615245860453378,3),(87615245860452831,5),(87615245860452825,23),(87615245860452561,19),
     (87615245860451937,5)]
    (by decide +kernel) row0_1400

set_option maxRecDepth 30000 in
private theorem row0_1450 : 87615245860440834*2^1393+1 ≤ T 0 1450 :=
  long_bound (j := 1368)
    [(87615245860450868,3),(87615245860450752,7),(87615245860450271,3),(87615245860449972,5),
     (87615245860449926,3),(87615245860449513,5),(87615245860448831,3),(87615245860448695,3),
     (87615245860448570,3),(87615245860448304,5),(87615245860445711,3),(87615245860445088,7),
     (87615245860445045,3),(87615245860444549,3),(87615245860444391,3),(87615245860444080,7),
     (87615245860443746,3),(87615245860442709,5),(87615245860442592,5),(87615245860442262,5),
     (87615245860441883,3),(87615245860441644,5),(87615245860441412,3),(87615245860441141,3),
     (87615245860440834,11)]
    (by decide +kernel) row0_1425

set_option maxRecDepth 30000 in
private theorem row0_1475 : 87615245860429972*2^1418+1 ≤ T 0 1475 :=
  long_bound (j := 1393)
    [(87615245860440690,17),(87615245860439355,7),(87615245860438827,5),(87615245860438589,3),
     (87615245860438198,3),(87615245860438109,3),(87615245860437936,5),(87615245860437851,3),
     (87615245860437442,3),(87615245860436081,3),(87615245860435876,3),(87615245860435686,5),
     (87615245860435645,3),(87615245860434992,3),(87615245860434982,3),(87615245860434831,5),
     (87615245860434640,3),(87615245860434356,3),(87615245860432633,3),(87615245860432563,5),
     (87615245860432024,3),(87615245860431821,3),(87615245860430860,3),(87615245860430633,3),
     (87615245860429972,3)]
    (by decide +kernel) row0_1450

set_option maxRecDepth 30000 in
private theorem row0_1500 : 87615245860418495*2^1443+1 ≤ T 0 1500 :=
  long_bound (j := 1418)
    [(87615245860429056,17),(87615245860428720,11),(87615245860428458,3),(87615245860428094,3),
     (87615245860428080,3),(87615245860427770,3),(87615245860427384,3),(87615245860426810,3),
     (87615245860426689,5),(87615245860426645,3),(87615245860425833,3),(87615245860424859,5),
     (87615245860424621,3),(87615245860424190,7),(87615245860424181,5),(87615245860423650,7),
     (87615245860423434,5),(87615245860422090,11),(87615245860421573,3),(87615245860420062,7),
     (87615245860419654,5),(87615245860419516,5),(87615245860418844,7),(87615245860418655,7),
     (87615245860418495,3)]
    (by decide +kernel) row0_1475

set_option maxRecDepth 30000 in
private theorem row0_1525 : 87615245860406980*2^1468+1 ≤ T 0 1525 :=
  long_bound (j := 1443)
    [(87615245860418428,3),(87615245860418264,3),(87615245860417714,3),(87615245860417485,11),
     (87615245860414947,5),(87615245860414533,5),(87615245860414467,7),(87615245860413714,5),
     (87615245860413561,5),(87615245860412540,3),(87615245860412073,5),(87615245860411959,5),
     (87615245860411747,3),(87615245860411248,5),(87615245860411224,5),(87615245860410920,3),
     (87615245860410708,19),(87615245860410353,3),(87615245860409857,3),(87615245860409817,5),
     (87615245860408893,7),(87615245860408400,3),(87615245860408357,3),(87615245860408130,3),
     (87615245860406980,3)]
    (by decide +kernel) row0_1500

set_option maxRecDepth 30000 in
private theorem row0_1550 : 87615245860393790*2^1493+1 ≤ T 0 1550 :=
  long_bound (j := 1468)
    [(87615245860405983,5),(87615245860405494,5),(87615245860405295,3),(87615245860405147,3),
     (87615245860404048,5),(87615245860403982,17),(87615245860403184,5),(87615245860402125,7),
     (87615245860401810,11),(87615245860401735,11),(87615245860401641,3),(87615245860401370,3),
     (87615245860400576,3),(87615245860398480,11),(87615245860397051,3),(87615245860396996,3),
     (87615245860396479,11),(87615245860395840,7),(87615245860395831,7),(87615245860395753,13),
     (87615245860395726,5),(87615245860395532,3),(87615245860395480,17),(87615245860395232,3),
     (87615245860393790,3)]
    (by decide +kernel) row0_1525

set_option maxRecDepth 30000 in
private theorem row0_1575 : 87615245860380478*2^1518+1 ≤ T 0 1575 :=
  long_bound (j := 1493)
    [(87615245860393359,5),(87615245860392885,13),(87615245860392862,3),(87615245860392408,5),
     (87615245860392175,3),(87615245860390457,3),(87615245860389247,3),(87615245860389014,3),
     (87615245860388362,3),(87615245860387802,3),(87615245860387672,3),(87615245860387623,5),
     (87615245860387585,3),(87615245860387151,3),(87615245860386331,3),(87615245860385904,11),
     (87615245860385175,7),(87615245860384715,3),(87615245860384480,3),(87615245860383423,5),
     (87615245860382998,3),(87615245860382459,3),(87615245860382188,3),(87615245860381028,3),
     (87615245860380478,3)]
    (by decide +kernel) row0_1550

set_option maxRecDepth 30000 in
private theorem row0_1600 : 87615245860368354*2^1543+1 ≤ T 0 1600 :=
  long_bound (j := 1518)
    [(87615245860379825,3),(87615245860379040,11),(87615245860378853,3),(87615245860378009,3),
     (87615245860377582,5),(87615245860376932,3),(87615245860376858,3),(87615245860376739,5),
     (87615245860375640,3),(87615245860375056,5),(87615245860374941,3),(87615245860374613,3),
     (87615245860373196,11),(87615245860372867,3),(87615245860372466,3),(87615245860372129,3),
     (87615245860371566,3),(87615245860371360,7),(87615245860371345,11),(87615245860370703,5),
     (87615245860369745,3),(87615245860369707,5),(87615245860369004,3),(87615245860368945,7),
     (87615245860368354,5)]
    (by decide +kernel) row0_1575

set_option maxRecDepth 30000 in
private theorem row0_1625 : 87615245860351195*2^1568+1 ≤ T 0 1625 :=
  long_bound (j := 1543)
    [(87615245860368192,5),(87615245860367463,5),(87615245860367392,3),(87615245860367385,11),
     (87615245860367296,3),(87615245860367264,3),(87615245860366527,11),(87615245860364561,3),
     (87615245860364451,5),(87615245860363845,7),(87615245860363617,7),(87615245860363461,7),
     (87615245860362850,3),(87615245860362753,5),(87615245860361967,7),(87615245860359879,5),
     (87615245860358400,7),(87615245860358270,3),(87615245860357785,7),(87615245860354536,7),
     (87615245860354188,11),(87615245860353684,7),(87615245860353480,11),(87615245860351826,3),
     (87615245860351195,3)]
    (by decide +kernel) row0_1600

set_option maxRecDepth 30000 in
private theorem row0_1650 : 87615245860334414*2^1593+1 ≤ T 0 1650 :=
  long_bound (j := 1568)
    [(87615245860349886,5),(87615245860349487,11),(87615245860348397,3),(87615245860347787,3),
     (87615245860347686,3),(87615245860347487,3),(87615245860346976,7),(87615245860345446,5),
     (87615245860344674,3),(87615245860343343,5),(87615245860342982,3),(87615245860342642,3),
     (87615245860341951,5),(87615245860341628,3),(87615245860341065,3),(87615245860340397,5),
     (87615245860339458,5),(87615245860339080,19),(87615245860337886,7),(87615245860337668,3),
     (87615245860337073,5),(87615245860336939,3),(87615245860334676,7),(87615245860334571,5),
     (87615245860334414,3)]
    (by decide +kernel) row0_1625

set_option maxRecDepth 30000 in
private theorem row0_1675 : 87615245860320849*2^1618+1 ≤ T 0 1675 :=
  long_bound (j := 1593)
    [(87615245860333492,3),(87615245860332647,3),(87615245860332613,3),(87615245860329599,3),
     (87615245860329000,13),(87615245860327796,3),(87615245860327725,7),(87615245860327545,7),
     (87615245860327335,11),(87615245860326989,3),(87615245860326927,5),(87615245860326753,5),
     (87615245860326268,3),(87615245860325726,3),(87615245860325503,3),(87615245860325304,7),
     (87615245860325130,7),(87615245860324079,3),(87615245860324041,5),(87615245860323705,11),
     (87615245860323310,3),(87615245860322216,3),(87615245860321591,3),(87615245860321355,3),
     (87615245860320849,5)]
    (by decide +kernel) row0_1650

set_option maxRecDepth 30000 in
private theorem row0_1700 : 87615245860310349*2^1643+1 ≤ T 0 1700 :=
  long_bound (j := 1618)
    [(87615245860320626,3),(87615245860320061,3),(87615245860319214,7),(87615245860318213,3),
     (87615245860317515,3),(87615245860317462,5),(87615245860317071,3),(87615245860316239,3),
     (87615245860316229,5),(87615245860316097,5),(87615245860315700,3),(87615245860315179,5),
     (87615245860314720,11),(87615245860314615,7),(87615245860313826,5),(87615245860313608,3),
     (87615245860313472,5),(87615245860313368,3),(87615245860313318,3),(87615245860313314,3),
     (87615245860313000,3),(87615245860310995,3),(87615245860310751,5),(87615245860310740,3),
     (87615245860310349,5)]
    (by decide +kernel) row0_1675

set_option maxRecDepth 30000 in
private theorem row0_1725 : 87615245860291152*2^1668+1 ≤ T 0 1725 :=
  long_bound (j := 1643)
    [(87615245860308726,5),(87615245860308209,3),(87615245860307745,11),(87615245860307097,5),
     (87615245860307080,3),(87615245860306586,3),(87615245860304824,3),(87615245860304289,5),
     (87615245860304221,3),(87615245860304135,3),(87615245860303632,7),(87615245860302734,3),
     (87615245860298035,3),(87615245860296855,7),(87615245860296382,3),(87615245860295550,7),
     (87615245860295223,29),(87615245860294725,13),(87615245860294245,7),(87615245860293459,5),
     (87615245860292952,5),(87615245860292379,7),(87615245860292119,3),(87615245860291304,3),
     (87615245860291152,5)]
    (by decide +kernel) row0_1700

set_option maxRecDepth 30000 in
private theorem row0_1750 : 87615245860273908*2^1693+1 ≤ T 0 1750 :=
  long_bound (j := 1668)
    [(87615245860291016,3),(87615245860290150,19),(87615245860290101,3),(87615245860289862,5),
     (87615245860288614,17),(87615245860288164,5),(87615245860287801,13),(87615245860287775,3),
     (87615245860286943,5),(87615245860286583,5),(87615245860285565,3),(87615245860284345,11),
     (87615245860282571,3),(87615245860281105,7),(87615245860279355,3),(87615245860278466,3),
     (87615245860277678,3),(87615245860277469,5),(87615245860276835,3),(87615245860276360,3),
     (87615245860275668,3),(87615245860275145,3),(87615245860274205,7),(87615245860273972,3),
     (87615245860273908,5)]
    (by decide +kernel) row0_1725

set_option maxRecDepth 30000 in
private theorem row0_1775 : 87615245860259778*2^1718+1 ≤ T 0 1775 :=
  long_bound (j := 1693)
    [(87615245860273644,5),(87615245860273160,3),(87615245860272751,3),(87615245860272659,3),
     (87615245860272349,3),(87615245860271889,5),(87615245860271383,3),(87615245860270943,3),
     (87615245860270302,7),(87615245860270194,5),(87615245860270035,7),(87615245860269428,3),
     (87615245860268617,3),(87615245860268036,3),(87615245860266808,3),(87615245860265669,3),
     (87615245860265460,11),(87615245860265345,3),(87615245860265151,5),(87615245860264319,3),
     (87615245860264089,5),(87615245860263816,11),(87615245860262802,5),(87615245860262790,13),
     (87615245860259778,5)]
    (by decide +kernel) row0_1750

set_option maxRecDepth 30000 in
private theorem row0_1800 : 87615245860243461*2^1743+1 ≤ T 0 1800 :=
  long_bound (j := 1718)
    [(87615245860258925,3),(87615245860257333,7),(87615245860257053,3),(87615245860256475,7),
     (87615245860254231,11),(87615245860253077,3),(87615245860252071,5),(87615245860251892,3),
     (87615245860251545,3),(87615245860251373,3),(87615245860251369,7),(87615245860251178,3),
     (87615245860251054,5),(87615245860250836,3),(87615245860250718,5),(87615245860249999,3),
     (87615245860249610,3),(87615245860249218,11),(87615245860248818,3),(87615245860248213,5),
     (87615245860247931,11),(87615245860247487,5),(87615245860246770,7),(87615245860245655,3),
     (87615245860243461,11)]
    (by decide +kernel) row0_1775

set_option maxRecDepth 30000 in
private theorem row0_1825 : 87615245860233328*2^1768+1 ≤ T 0 1825 :=
  long_bound (j := 1743)
    [(87615245860242682,3),(87615245860241645,3),(87615245860241598,5),(87615245860240961,3),
     (87615245860239402,5),(87615245860239396,5),(87615245860239214,3),(87615245860238771,3),
     (87615245860238461,3),(87615245860238081,3),(87615245860237792,3),(87615245860237656,19),
     (87615245860237251,5),(87615245860236840,7),(87615245860236735,7),(87615245860236341,3),
     (87615245860236163,3),(87615245860235706,5),(87615245860234668,5),(87615245860234380,7),
     (87615245860234362,5),(87615245860233788,3),(87615245860233678,5),(87615245860233386,3),
     (87615245860233328,3)]
    (by decide +kernel) row0_1800

set_option maxRecDepth 30000 in
private theorem row0_1850 : 87615245860216239*2^1793+1 ≤ T 0 1850 :=
  long_bound (j := 1768)
    [(87615245860233279,11),(87615245860233250,3),(87615245860231461,7),(87615245860230066,5),
     (87615245860230063,5),(87615245860227750,13),(87615245860227186,7),(87615245860227051,5),
     (87615245860226751,5),(87615245860226043,5),(87615245860226042,3),(87615245860225990,3),
     (87615245860225161,5),(87615245860225147,3),(87615245860225026,7),(87615245860223665,3),
     (87615245860223109,11),(87615245860222935,7),(87615245860222769,3),(87615245860222650,11),
     (87615245860220238,5),(87615245860218850,3),(87615245860217139,5),(87615245860216381,3),
     (87615245860216239,7)]
    (by decide +kernel) row0_1825

set_option maxRecDepth 30000 in
private theorem row0_1875 : 87615245860200522*2^1818+1 ≤ T 0 1875 :=
  long_bound (j := 1793)
    [(87615245860215882,7),(87615245860214715,7),(87615245860214032,3),(87615245860212806,3),
     (87615245860212492,7),(87615245860212000,11),(87615245860211956,3),(87615245860211871,5),
     (87615245860210699,3),(87615245860209905,3),(87615245860209451,3),(87615245860208748,5),
     (87615245860207944,5),(87615245860207130,3),(87615245860206486,5),(87615245860206116,3),
     (87615245860205574,5),(87615245860205081,3),(87615245860203622,3),(87615245860203284,3),
     (87615245860202589,5),(87615245860202135,3),(87615245860201722,5),(87615245860201305,7),
     (87615245860200522,7)]
    (by decide +kernel) row0_1850

set_option maxRecDepth 30000 in
private theorem row0_1900 : 87615245860185194*2^1843+1 ≤ T 0 1900 :=
  long_bound (j := 1818)
    [(87615245860200219,5),(87615245860198720,3),(87615245860198320,7),(87615245860198249,3),
     (87615245860198154,3),(87615245860197996,5),(87615245860197986,3),(87615245860197775,3),
     (87615245860196876,3),(87615245860196262,5),(87615245860194123,5),(87615245860193665,3),
     (87615245860192952,3),(87615245860192845,7),(87615245860192656,5),(87615245860191484,3),
     (87615245860191200,3),(87615245860190623,3),(87615245860188408,5),(87615245860188223,3),
     (87615245860188012,5),(87615245860186876,3),(87615245860185878,3),(87615245860185250,3),
     (87615245860185194,3)]
    (by decide +kernel) row0_1875

set_option maxRecDepth 30000 in
private theorem row0_1925 : 87615245860175085*2^1868+1 ≤ T 0 1925 :=
  long_bound (j := 1843)
    [(87615245860184976,5),(87615245860184199,13),(87615245860183647,11),(87615245860183526,3),
     (87615245860183462,3),(87615245860183241,3),(87615245860183152,11),(87615245860183092,5),
     (87615245860183026,5),(87615245860182504,11),(87615245860182315,7),(87615245860181999,3),
     (87615245860180171,3),(87615245860179993,5),(87615245860179970,3),(87615245860177886,3),
     (87615245860177798,3),(87615245860177685,3),(87615245860177548,5),(87615245860177074,5),
     (87615245860177002,5),(87615245860176734,3),(87615245860175832,13),(87615245860175405,3),
     (87615245860175085,7)]
    (by decide +kernel) row0_1900

set_option maxRecDepth 30000 in
private theorem row0_1950 : 87615245860157913*2^1893+1 ≤ T 0 1950 :=
  long_bound (j := 1868)
    [(87615245860172769,7),(87615245860171692,17),(87615245860171434,5),(87615245860170882,5),
     (87615245860170870,7),(87615245860169362,3),(87615245860168755,23),(87615245860168360,3),
     (87615245860167626,3),(87615245860167408,5),(87615245860167015,11),(87615245860166472,5),
     (87615245860166376,5),(87615245860165965,11),(87615245860164497,3),(87615245860163673,17),
     (87615245860163351,3),(87615245860162429,3),(87615245860161609,5),(87615245860161438,7),
     (87615245860161029,3),(87615245860160718,5),(87615245860158629,3),(87615245860158067,3),
     (87615245860157913,5)]
    (by decide +kernel) row0_1925

set_option maxRecDepth 30000 in
private theorem row0_1975 : 87615245860143565*2^1918+1 ≤ T 0 1975 :=
  long_bound (j := 1893)
    [(87615245860157862,13),(87615245860155840,7),(87615245860155507,5),(87615245860154805,7),
     (87615245860154460,23),(87615245860154309,3),(87615245860154290,3),(87615245860153713,5),
     (87615245860153165,3),(87615245860151114,3),(87615245860149846,5),(87615245860149348,5),
     (87615245860148655,23),(87615245860148505,11),(87615245860148263,3),(87615245860147766,3),
     (87615245860146420,7),(87615245860145552,3),(87615245860145361,5),(87615245860145006,3),
     (87615245860144704,5),(87615245860144644,5),(87615245860144128,11),(87615245860143758,3),
     (87615245860143565,3)]
    (by decide +kernel) row0_1950

set_option maxRecDepth 30000 in
private theorem row0_2000 : 87615245860124870*2^1943+1 ≤ T 0 2000 :=
  long_bound (j := 1918)
    [(87615245860142507,3),(87615245860142068,3),(87615245860141448,3),(87615245860141258,3),
     (87615245860140887,3),(87615245860140838,3),(87615245860140279,7),(87615245860139880,11),
     (87615245860139262,5),(87615245860138972,3),(87615245860138278,5),(87615245860137622,3),
     (87615245860135106,3),(87615245860134568,3),(87615245860133345,3),(87615245860132347,19),
     (87615245860131635,3),(87615245860129828,3),(87615245860129274,3),(87615245860129048,3),
     (87615245860126877,3),(87615245860126270,3),(87615245860125435,7),(87615245860125195,7),
     (87615245860124870,3)]
    (by decide +kernel) row0_1975

set_option maxRecDepth 30000 in
private theorem row0_2025 : 87615245860110537*2^1968+1 ≤ T 0 2025 :=
  long_bound (j := 1943)
    [(87615245860124565,7),(87615245860124201,3),(87615245860124094,5),(87615245860123956,7),
     (87615245860123930,3),(87615245860123304,3),(87615245860121788,3),(87615245860121616,11),
     (87615245860119933,7),(87615245860119579,11),(87615245860119475,3),(87615245860118640,11),
     (87615245860118362,3),(87615245860118010,7),(87615245860117870,3),(87615245860117250,3),
     (87615245860115625,7),(87615245860115246,3),(87615245860115022,11),(87615245860114494,5),
     (87615245860113910,3),(87615245860112436,5),(87615245860111699,3),(87615245860111545,11),
     (87615245860110537,5)]
    (by decide +kernel) row0_2000

set_option maxRecDepth 30000 in
private theorem row0_2050 : 87615245860096133*2^1993+1 ≤ T 0 2050 :=
  long_bound (j := 1968)
    [(87615245860109484,7),(87615245860108998,5),(87615245860108097,3),(87615245860107376,3),
     (87615245860107044,3),(87615245860106574,5),(87615245860106565,7),(87615245860106005,3),
     (87615245860104389,3),(87615245860103833,3),(87615245860103660,3),(87615245860103418,7),
     (87615245860102788,5),(87615245860102170,29),(87615245860101096,7),(87615245860100856,5),
     (87615245860099503,5),(87615245860099437,7),(87615245860099361,3),(87615245860098592,3),
     (87615245860097471,3),(87615245860096794,5),(87615245860096259,3),(87615245860096162,3),
     (87615245860096133,3)]
    (by decide +kernel) row0_2025

set_option maxRecDepth 30000 in
private theorem row0_2075 : 87615245860077925*2^2018+1 ≤ T 0 2075 :=
  long_bound (j := 1993)
    [(87615245860095327,7),(87615245860094699,3),(87615245860094106,5),(87615245860093748,3),
     (87615245860092343,3),(87615245860091742,5),(87615245860091463,7),(87615245860089543,5),
     (87615245860088857,3),(87615245860088790,7),(87615245860085370,11),(87615245860084788,5),
     (87615245860083613,3),(87615245860083492,5),(87615245860083331,3),(87615245860082471,3),
     (87615245860082419,3),(87615245860080687,5),(87615245860080421,3),(87615245860079660,3),
     (87615245860078888,3),(87615245860078826,3),(87615245860078062,5),(87615245860078050,7),
     (87615245860077925,3)]
    (by decide +kernel) row0_2050

set_option maxRecDepth 30000 in
private theorem row0_2100 : 87615245860057751*2^2043+1 ≤ T 0 2100 :=
  long_bound (j := 2018)
    [(87615245860077696,7),(87615245860077315,7),(87615245860077299,3),(87615245860076293,3),
     (87615245860075530,7),(87615245860074867,5),(87615245860073184,13),(87615245860072245,13),
     (87615245860071839,3),(87615245860068630,7),(87615245860067799,7),(87615245860067415,11),
     (87615245860066505,3),(87615245860066408,3),(87615245860065735,11),(87615245860065345,7),
     (87615245860065291,11),(87615245860063762,3),(87615245860063358,3),(87615245860062855,19),
     (87615245860061481,11),(87615245860060473,7),(87615245860060349,3),(87615245860059015,11),
     (87615245860057751,3)]
    (by decide +kernel) row0_2075

set_option maxRecDepth 30000 in
private theorem row0_2125 : 87615245860040460*2^2068+1 ≤ T 0 2125 :=
  long_bound (j := 2043)
    [(87615245860055787,5),(87615245860055483,3),(87615245860055092,3),(87615245860054940,3),
     (87615245860053667,3),(87615245860053660,11),(87615245860052464,3),(87615245860052156,3),
     (87615245860051228,3),(87615245860050558,5),(87615245860050390,11),(87615245860050380,3),
     (87615245860049635,3),(87615245860049076,5),(87615245860048159,3),(87615245860047140,3),
     (87615245860046506,3),(87615245860045899,7),(87615245860045743,5),(87615245860043691,11),
     (87615245860043638,3),(87615245860043621,3),(87615245860043184,5),(87615245860042587,5),
     (87615245860040460,7)]
    (by decide +kernel) row0_2100

set_option maxRecDepth 30000 in
theorem row0_2150 : 87615245860021428*2^2093+1 ≤ T 0 2150 :=
  long_bound (j := 2068)
    [(87615245860039611,5),(87615245860039294,3),(87615245860037856,7),(87615245860036468,3),
     (87615245860036410,7),(87615245860035549,5),(87615245860035221,3),(87615245860034848,3),
     (87615245860034645,3),(87615245860033243,3),(87615245860032915,11),(87615245860032448,3),
     (87615245860031603,3),(87615245860030780,3),(87615245860030089,5),(87615245860029633,7),
     (87615245860029171,5),(87615245860029042,7),(87615245860028474,3),(87615245860026930,13),
     (87615245860024688,3),(87615245860024318,3),(87615245860022511,13),(87615245860022413,3),
     (87615245860021428,5)]
    (by decide +kernel) row0_2125

end A229607_R0_H1

theorem OMA.solution : OMA.R_oeis_a229607_R2_H1_R1_H1_R1.H1 :=
  A229607_R0_H1.row0_2150
