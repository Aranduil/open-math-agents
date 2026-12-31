import OMAStatements.S_oeis_a078671
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 16000 in
section

private def hits (p : List ℕ) (s : List ℕ) : ℕ :=
  ((List.range (s.length + 1)).filter (fun i => p.isPrefixOf (s.drop i))).length

private theorem hits_finset (p s : List ℕ) :
    hits p s = ((Finset.range (s.length + 1)).filter (fun i => p <+: s.drop i)).card := by
  unfold hits
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp [List.isPrefixOf_iff_prefix]

private theorem window_reverse (p s : List ℕ) (i : ℕ) (hi : i + p.length ≤ s.length) :
    p <+: s.reverse.drop i ↔ p.reverse <+: s.drop (s.length - (i + p.length)) := by
  rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take, List.drop_reverse, List.take_reverse]
  have he : (s.take (s.length - i)).length - p.length = s.length - (i + p.length) := by
    rw [List.length_take, min_eq_left (Nat.sub_le _ _)]
    omega
  rw [he]
  have htake : (s.take (s.length - i)).drop (s.length - (i + p.length)) =
      (s.drop (s.length - (i + p.length))).take p.length := by
    rw [List.drop_take]
    congr 1
    omega
  rw [htake]
  exact ⟨fun h => by simpa using congrArg List.reverse h, fun h => by simpa using congrArg List.reverse h⟩

private theorem hits_reverse (p s : List ℕ) : hits p s.reverse = hits p.reverse s := by
  rw [hits_finset, hits_finset]
  simp only [List.length_reverse]
  apply Finset.card_bij (fun i _ => s.length - (i + p.length))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    have hl := hi.2.length_le
    simp only [List.length_drop, List.length_reverse] at hl
    exact ⟨by omega, (window_reverse p s i (by omega)).1 hi.2⟩
  · intro i hi j hj he
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have hli := hi.2.length_le
    have hlj := hj.2.length_le
    simp only [List.length_drop, List.length_reverse] at hli hlj
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hl := hj.2.length_le
    simp only [List.length_drop, List.length_reverse] at hl
    let i := s.length - (j + p.length)
    have he : s.length - (i + p.length) = j := by dsimp [i]; omega
    have hi : i + p.length ≤ s.length := by dsimp [i]; omega
    refine ⟨i, ?_, he⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (window_reverse p s i hi).2 (he ▸ hj.2)⟩

private def scan (p : List ℕ) : List ℕ → ℕ
  | [] => if p.isPrefixOf [] then 1 else 0
  | x :: xs => (if p.isPrefixOf (x :: xs) then 1 else 0) + scan p xs

private theorem hits_eq_scan (p s : List ℕ) : hits p s = scan p s := by
  induction s with
  | nil => cases p <;> simp [hits, scan, List.range_succ]
  | cons x xs ih =>
    rw [hits, List.length_cons, List.range_succ_eq_map, List.filter_cons]
    have step : (List.filter (fun i => p.isPrefixOf (List.drop i (x :: xs)))
        (List.map Nat.succ (List.range (xs.length + 1)))).length = hits p xs := by
      rw [List.filter_map, List.length_map]
      rfl
    split <;> simp_all [scan, Nat.add_comm]

private def littleDigits (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => n % 10 :: littleDigits (n / 10) k

private theorem littleDigits_eq (n k : ℕ) (h : n < 10 ^ k) :
    littleDigits n k = Nat.digitsAppend 10 k n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [littleDigits, Nat.digitsAppend, hn]
  | succ k ih =>
    have hd : n / 10 < 10 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    rw [littleDigits, ih _ hd]
    by_cases hn : n = 0
    · subst n
      simp [Nat.digitsAppend, List.replicate_succ]
    · have he := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn
      simp only [Nat.digitsAppend, he, List.cons_append, List.length_cons, Nat.succ_sub_succ_eq_sub]

private def positions (m p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w + 1, n => (if n % m = p then 1 else 0) + positions m p w (n / 10)

private theorem scalar_iff_prefix (p : List ℕ) (hp : ∀ x ∈ p, x < 10)
    (hpv : 10 ^ (p.length - 1) ≤ Nat.ofDigits 10 p) (w n : ℕ) (hn : n < 10 ^ w) :
    n % 10 ^ p.length = Nat.ofDigits 10 p ↔ p <+: Nat.digitsAppend 10 w n := by
  let s := Nat.digitsAppend 10 w n
  have hlen : s.length = w := Nat.length_digitsAppend (by decide) w hn
  have hd : ∀ x ∈ s, x < 10 := fun x => Nat.lt_of_mem_digitsAppend (by decide) w x
  have hs : Nat.ofDigits 10 s = n := by
    simp only [s, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  change n % 10 ^ p.length = Nat.ofDigits 10 p ↔ p <+: s
  by_cases hw : p.length ≤ w
  · have hl : (s.take p.length).length = p.length := by simp [hlen, min_eq_left hw]
    rw [← hs, Nat.ofDigits_mod_pow_eq_ofDigits_take _ (by decide) _ hd, List.prefix_iff_eq_take]
    constructor
    · intro he
      exact (Nat.ofDigits_inj_of_len_eq (by decide) hl (fun x hx => hd x (List.mem_of_mem_take hx))
        hp he).symm
    · intro he
      conv_rhs => rw [he]
  · have hn' : n < 10 ^ (p.length - 1) :=
      hn.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hmod : n % 10 ^ p.length ≤ n := Nat.mod_le _ _
    exact ⟨fun he => by omega, fun h => (hw (h.length_le.trans_eq hlen)).elim⟩

private theorem positions_eq_scan (p : List ℕ) (hp : ∀ x ∈ p, x < 10)
    (hpv : 10 ^ (p.length - 1) ≤ Nat.ofDigits 10 p) (w n : ℕ) (hn : n < 10 ^ w) :
    positions (10 ^ p.length) (Nat.ofDigits 10 p) w n =
      scan p (Nat.digitsAppend 10 w n) := by
  induction w generalizing n with
  | zero =>
    have hne : p ≠ [] := by rintro rfl; simp [Nat.ofDigits] at hpv
    have hz : n = 0 := by simpa using hn
    simp [positions, scan, Nat.digitsAppend, hz, hne]
  | succ w ih =>
    have hd : n / 10 < 10 ^ w :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hn)
    have hprefix := scalar_iff_prefix p hp hpv (w + 1) n hn
    rw [← littleDigits_eq _ _ hn, littleDigits, littleDigits_eq _ _ hd] at hprefix
    rw [positions, ih _ hd, ← littleDigits_eq _ _ hn, littleDigits, littleDigits_eq _ _ hd, scan]
    simp only [List.isPrefixOf_iff_prefix, hprefix]
private theorem positions_append (m p k l n : ℕ) :
    positions m p (k + l) n =
      positions m p k n + positions m p l (n / 10 ^ k) := by
  induction k generalizing n with
  | zero => simp [positions]
  | succ k ih =>
    rw [show k + 1 + l = k + l + 1 by omega, positions, ih, positions,
      Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm 10, Nat.add_assoc]

private theorem positions_mod (m p w n : ℕ) :
    positions m p w (n % (10 ^ w * m)) = positions m p w n := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [positions, positions, Nat.mod_mul_left_mod, pow_succ, ← Nat.mul_right_comm,
      Nat.mod_mul_left_div_self, ih]

private def count (m p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | w + 1, n, acc => count m p w (n / 10) (if n % m = p then acc + 1 else acc)

private theorem count_eq (m p w n acc : ℕ) :
    count m p w n acc = acc + positions m p w n := by
  induction w generalizing n acc with
  | zero => simp [count, positions]
  | succ w ih =>
    rw [count, ih, positions]
    split <;> simp_all [Nat.add_assoc]

private def radix : ℕ → ℕ
  | 0 => 10 ^ 64
  | k + 1 => let b := radix k; b * b

private theorem radix_eq (n : ℕ) : radix n = 10 ^ (64 * 2 ^ n) := by
  induction n with
  | zero => simp only [radix, pow_zero, Nat.mul_one]
  | succ n ih =>
    rw [radix, ih, pow_succ 2 n, ← Nat.mul_assoc, pow_mul (10 : ℕ) (64 * 2 ^ n), pow_two]

private def blocks (m p : ℕ) : ℕ → ℕ → ℕ
  | 0, n => count m p 64 n 0
  | k + 1, n => blocks m p k (n % (radix k * m)) + blocks m p k (n / radix k)

private theorem blocks_eq (m p depth n : ℕ) :
    blocks m p depth n = positions m p (64 * 2 ^ depth) n := by
  induction depth generalizing n with
  | zero => simp [blocks, count_eq]
  | succ depth ih =>
    have hw : 64 * 2 ^ (depth + 1) = 64 * 2 ^ depth + 64 * 2 ^ depth := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    rw [blocks, ih, ih, hw, positions_append, radix_eq, positions_mod]
private def fermat (n : ℕ) : ℕ := ((1 : ℕ) <<< (2 ^ n)) + 1

private theorem fermat_eq (n : ℕ) : fermat n = 2 ^ (2 ^ n) + 1 := by
  simp [fermat, Nat.shiftLeft_eq]

private def powerByBits (b i : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) 1
    (fun bit _ v => v * v * (if bit then b else 1)) i

private theorem powerByBits_eq (b i : ℕ) : powerByBits b i = b ^ i := by
  induction i using Nat.binaryRec with
  | zero => simp [powerByBits]
  | bit bit n ih =>
    rw [powerByBits, Nat.binaryRec_eq bit n (Or.inl (by simp)), ← powerByBits, ih,
      Nat.bit_val, pow_add, Nat.mul_comm 2 n, pow_mul, pow_two]
    cases bit <;> simp

private def chunkPower (i : ℕ) : ℕ := powerByBits (radix 10) i

private theorem chunkPower_eq (i : ℕ) : chunkPower i = 10 ^ (65536 * i) := by
  rw [chunkPower, powerByBits_eq, radix_eq, ← pow_mul, show (64 : ℕ) * 2 ^ 10 = 65536 from rfl]

private def window (m i n : ℕ) : ℕ := n / chunkPower i % (radix 10 * m)

private def total (m p n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => total m p n i + blocks m p 10 (window m i n)

private def ss {m p n k a : ℕ} (b : ℕ) (h1 : PLift (total m p n k = a))
    (h2 : blocks m p 10 (window m k n) = b := by decide +kernel) : PLift (total m p n (k + 1) = a + b) :=
  ⟨by rw [total, h1.down, h2]⟩

private theorem total_eq (m p n i : ℕ) : total m p n i = positions m p (65536 * i) n := by
  induction i with
  | zero => simp [total, positions]
  | succ i ih =>
    rw [total, ih, blocks_eq, window, chunkPower_eq, radix_eq, positions_mod, Nat.mul_succ,
      positions_append, show (64 : ℕ) * 2 ^ 10 = 65536 from rfl]

private theorem less_decimal (a b c : ℕ) (hc : 0 < c)
    (h1 : a ≤ 93 * c) (h2 : 28 * c ≤ b) : (2 : ℕ) ^ a + 1 < 10 ^ b := by
  have hsmall : (2 : ℕ) ^ 93 < 10 ^ 28 := by decide +kernel
  have h2c : (2 : ℕ) ^ a ≤ (2 ^ 93) ^ c := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) h1
  have h10c : ((10 : ℕ) ^ 28) ^ c ≤ 10 ^ b := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) h2
  have hs : (2 : ℕ) ^ a < 10 ^ b := h2c.trans_lt ((Nat.pow_lt_pow_left hsmall hc.ne').trans_le h10c)
  have ha : Even ((2 : ℕ) ^ a) ∨ a = 0 := by
    by_cases hz : a = 0
    · exact Or.inr hz
    · exact Or.inl (even_two.pow_of_ne_zero hz)
  have hb : Even ((10 : ℕ) ^ b) := (show Even (10 : ℕ) by decide).pow_of_ne_zero (by omega)
  rcases ha with ⟨x,hx⟩ | rfl
  · obtain ⟨y,hy⟩ := hb
    omega
  · have hlarge : 10 ≤ (10 : ℕ) ^ b := Nat.le_pow (by omega)
    simp only [pow_zero]
    omega

private def chunk25_0 : PLift (blocks 100 97 10 (window 100 0 (fermat 25)) = 646) := ⟨by decide +kernel⟩

private theorem sum25_1 : total 100 97 (fermat 25) 1 = 646 := by
  rw [total, chunk25_0.down]
  rfl

private def sum25_2 : PLift (total 100 97 (fermat 25) 2 = 1291) := ss 645 ⟨sum25_1⟩

private def sum25_3 : PLift (total 100 97 (fermat 25) 3 = 1963) := ss 672 sum25_2

private def sum25_4 : PLift (total 100 97 (fermat 25) 4 = 2581) := ss 618 sum25_3

private def sum25_5 : PLift (total 100 97 (fermat 25) 5 = 3280) := ss 699 sum25_4

private def sum25_6 : PLift (total 100 97 (fermat 25) 6 = 3942) := ss 662 sum25_5

private def sum25_7 : PLift (total 100 97 (fermat 25) 7 = 4571) := ss 629 sum25_6

private def sum25_8 : PLift (total 100 97 (fermat 25) 8 = 5167) := ss 596 sum25_7

private def sum25_9 : PLift (total 100 97 (fermat 25) 9 = 5842) := ss 675 sum25_8

private def sum25_10 : PLift (total 100 97 (fermat 25) 10 = 6522) := ss 680 sum25_9

private def sum25_11 : PLift (total 100 97 (fermat 25) 11 = 7177) := ss 655 sum25_10

private def sum25_12 : PLift (total 100 97 (fermat 25) 12 = 7809) := ss 632 sum25_11

private def sum25_13 : PLift (total 100 97 (fermat 25) 13 = 8466) := ss 657 sum25_12

private def sum25_14 : PLift (total 100 97 (fermat 25) 14 = 9114) := ss 648 sum25_13

private def sum25_15 : PLift (total 100 97 (fermat 25) 15 = 9724) := ss 610 sum25_14

private def sum25_16 : PLift (total 100 97 (fermat 25) 16 = 10405) := ss 681 sum25_15

private def sum25_17 : PLift (total 100 97 (fermat 25) 17 = 11076) := ss 671 sum25_16

private def sum25_18 : PLift (total 100 97 (fermat 25) 18 = 11717) := ss 641 sum25_17

private def sum25_19 : PLift (total 100 97 (fermat 25) 19 = 12350) := ss 633 sum25_18

private def sum25_20 : PLift (total 100 97 (fermat 25) 20 = 13019) := ss 669 sum25_19

private def sum25_21 : PLift (total 100 97 (fermat 25) 21 = 13670) := ss 651 sum25_20

private def sum25_22 : PLift (total 100 97 (fermat 25) 22 = 14334) := ss 664 sum25_21

private def sum25_23 : PLift (total 100 97 (fermat 25) 23 = 14989) := ss 655 sum25_22

private def sum25_24 : PLift (total 100 97 (fermat 25) 24 = 15616) := ss 627 sum25_23

private def sum25_25 : PLift (total 100 97 (fermat 25) 25 = 16282) := ss 666 sum25_24

private def sum25_26 : PLift (total 100 97 (fermat 25) 26 = 16964) := ss 682 sum25_25

private def sum25_27 : PLift (total 100 97 (fermat 25) 27 = 17676) := ss 712 sum25_26

private def sum25_28 : PLift (total 100 97 (fermat 25) 28 = 18318) := ss 642 sum25_27

private def sum25_29 : PLift (total 100 97 (fermat 25) 29 = 18931) := ss 613 sum25_28

private def sum25_30 : PLift (total 100 97 (fermat 25) 30 = 19581) := ss 650 sum25_29

private def sum25_31 : PLift (total 100 97 (fermat 25) 31 = 20223) := ss 642 sum25_30

private def sum25_32 : PLift (total 100 97 (fermat 25) 32 = 20857) := ss 634 sum25_31

private def chunk26_0 : PLift (blocks 1000 101 10 (window 1000 0 (fermat 26)) = 60) := ⟨by decide +kernel⟩

private theorem sum26_1 : total 1000 101 (fermat 26) 1 = 60 := by
  rw [total, chunk26_0.down]
  rfl

private def sum26_2 : PLift (total 1000 101 (fermat 26) 2 = 111) := ss 51 ⟨sum26_1⟩

private def sum26_3 : PLift (total 1000 101 (fermat 26) 3 = 177) := ss 66 sum26_2

private def sum26_4 : PLift (total 1000 101 (fermat 26) 4 = 246) := ss 69 sum26_3

private def sum26_5 : PLift (total 1000 101 (fermat 26) 5 = 313) := ss 67 sum26_4

private def sum26_6 : PLift (total 1000 101 (fermat 26) 6 = 374) := ss 61 sum26_5

private def sum26_7 : PLift (total 1000 101 (fermat 26) 7 = 436) := ss 62 sum26_6

private def sum26_8 : PLift (total 1000 101 (fermat 26) 8 = 518) := ss 82 sum26_7

private def sum26_9 : PLift (total 1000 101 (fermat 26) 9 = 585) := ss 67 sum26_8

private def sum26_10 : PLift (total 1000 101 (fermat 26) 10 = 648) := ss 63 sum26_9

private def sum26_11 : PLift (total 1000 101 (fermat 26) 11 = 720) := ss 72 sum26_10

private def sum26_12 : PLift (total 1000 101 (fermat 26) 12 = 797) := ss 77 sum26_11

private def sum26_13 : PLift (total 1000 101 (fermat 26) 13 = 868) := ss 71 sum26_12

private def sum26_14 : PLift (total 1000 101 (fermat 26) 14 = 934) := ss 66 sum26_13

private def sum26_15 : PLift (total 1000 101 (fermat 26) 15 = 1002) := ss 68 sum26_14

private def sum26_16 : PLift (total 1000 101 (fermat 26) 16 = 1068) := ss 66 sum26_15

private def sum26_17 : PLift (total 1000 101 (fermat 26) 17 = 1141) := ss 73 sum26_16

private def sum26_18 : PLift (total 1000 101 (fermat 26) 18 = 1205) := ss 64 sum26_17

private def sum26_19 : PLift (total 1000 101 (fermat 26) 19 = 1281) := ss 76 sum26_18

private def sum26_20 : PLift (total 1000 101 (fermat 26) 20 = 1335) := ss 54 sum26_19

private def sum26_21 : PLift (total 1000 101 (fermat 26) 21 = 1392) := ss 57 sum26_20

private def sum26_22 : PLift (total 1000 101 (fermat 26) 22 = 1472) := ss 80 sum26_21

private def sum26_23 : PLift (total 1000 101 (fermat 26) 23 = 1541) := ss 69 sum26_22

private def sum26_24 : PLift (total 1000 101 (fermat 26) 24 = 1624) := ss 83 sum26_23

private def sum26_25 : PLift (total 1000 101 (fermat 26) 25 = 1683) := ss 59 sum26_24

private def sum26_26 : PLift (total 1000 101 (fermat 26) 26 = 1745) := ss 62 sum26_25

private def sum26_27 : PLift (total 1000 101 (fermat 26) 27 = 1800) := ss 55 sum26_26

private def sum26_28 : PLift (total 1000 101 (fermat 26) 28 = 1871) := ss 71 sum26_27

private def sum26_29 : PLift (total 1000 101 (fermat 26) 29 = 1941) := ss 70 sum26_28

private def sum26_30 : PLift (total 1000 101 (fermat 26) 30 = 2006) := ss 65 sum26_29

private def sum26_31 : PLift (total 1000 101 (fermat 26) 31 = 2083) := ss 77 sum26_30

private def sum26_32 : PLift (total 1000 101 (fermat 26) 32 = 2144) := ss 61 sum26_31

private def sum26_33 : PLift (total 1000 101 (fermat 26) 33 = 2220) := ss 76 sum26_32

private def sum26_34 : PLift (total 1000 101 (fermat 26) 34 = 2301) := ss 81 sum26_33

private def sum26_35 : PLift (total 1000 101 (fermat 26) 35 = 2360) := ss 59 sum26_34

private def sum26_36 : PLift (total 1000 101 (fermat 26) 36 = 2426) := ss 66 sum26_35

private def sum26_37 : PLift (total 1000 101 (fermat 26) 37 = 2492) := ss 66 sum26_36

private def sum26_38 : PLift (total 1000 101 (fermat 26) 38 = 2557) := ss 65 sum26_37

private def sum26_39 : PLift (total 1000 101 (fermat 26) 39 = 2636) := ss 79 sum26_38

private def sum26_40 : PLift (total 1000 101 (fermat 26) 40 = 2705) := ss 69 sum26_39

private def sum26_41 : PLift (total 1000 101 (fermat 26) 41 = 2763) := ss 58 sum26_40

private def sum26_42 : PLift (total 1000 101 (fermat 26) 42 = 2821) := ss 58 sum26_41

private def sum26_43 : PLift (total 1000 101 (fermat 26) 43 = 2897) := ss 76 sum26_42

private def sum26_44 : PLift (total 1000 101 (fermat 26) 44 = 2973) := ss 76 sum26_43

private def sum26_45 : PLift (total 1000 101 (fermat 26) 45 = 3036) := ss 63 sum26_44

private def sum26_46 : PLift (total 1000 101 (fermat 26) 46 = 3105) := ss 69 sum26_45

private def sum26_47 : PLift (total 1000 101 (fermat 26) 47 = 3173) := ss 68 sum26_46

private def sum26_48 : PLift (total 1000 101 (fermat 26) 48 = 3243) := ss 70 sum26_47

private def sum26_49 : PLift (total 1000 101 (fermat 26) 49 = 3292) := ss 49 sum26_48

private def sum26_50 : PLift (total 1000 101 (fermat 26) 50 = 3368) := ss 76 sum26_49

private def sum26_51 : PLift (total 1000 101 (fermat 26) 51 = 3428) := ss 60 sum26_50

private def sum26_52 : PLift (total 1000 101 (fermat 26) 52 = 3508) := ss 80 sum26_51

private def sum26_53 : PLift (total 1000 101 (fermat 26) 53 = 3564) := ss 56 sum26_52

private def sum26_54 : PLift (total 1000 101 (fermat 26) 54 = 3632) := ss 68 sum26_53

private def sum26_55 : PLift (total 1000 101 (fermat 26) 55 = 3711) := ss 79 sum26_54

private def sum26_56 : PLift (total 1000 101 (fermat 26) 56 = 3772) := ss 61 sum26_55

private def sum26_57 : PLift (total 1000 101 (fermat 26) 57 = 3856) := ss 84 sum26_56

private def sum26_58 : PLift (total 1000 101 (fermat 26) 58 = 3910) := ss 54 sum26_57

private def sum26_59 : PLift (total 1000 101 (fermat 26) 59 = 3965) := ss 55 sum26_58

private def sum26_60 : PLift (total 1000 101 (fermat 26) 60 = 4029) := ss 64 sum26_59

private def sum26_61 : PLift (total 1000 101 (fermat 26) 61 = 4092) := ss 63 sum26_60

private def sum26_62 : PLift (total 1000 101 (fermat 26) 62 = 4157) := ss 65 sum26_61

private def sum26_63 : PLift (total 1000 101 (fermat 26) 63 = 4241) := ss 84 sum26_62

private def sum26_64 : PLift (total 1000 101 (fermat 26) 64 = 4302) := ss 61 sum26_63

private def sum26_65 : PLift (total 1000 101 (fermat 26) 65 = 4363) := ss 61 sum26_64

private def sum26_66 : PLift (total 1000 101 (fermat 26) 66 = 4435) := ss 72 sum26_65

private def sum26_67 : PLift (total 1000 101 (fermat 26) 67 = 4504) := ss 69 sum26_66

private def sum26_68 : PLift (total 1000 101 (fermat 26) 68 = 4564) := ss 60 sum26_67

private def sum26_69 : PLift (total 1000 101 (fermat 26) 69 = 4630) := ss 66 sum26_68

private def sum26_70 : PLift (total 1000 101 (fermat 26) 70 = 4691) := ss 61 sum26_69

private def sum26_71 : PLift (total 1000 101 (fermat 26) 71 = 4756) := ss 65 sum26_70

private def sum26_72 : PLift (total 1000 101 (fermat 26) 72 = 4817) := ss 61 sum26_71

private def sum26_73 : PLift (total 1000 101 (fermat 26) 73 = 4881) := ss 64 sum26_72

private def sum26_74 : PLift (total 1000 101 (fermat 26) 74 = 4949) := ss 68 sum26_73

private def sum26_75 : PLift (total 1000 101 (fermat 26) 75 = 5006) := ss 57 sum26_74

private def sum26_76 : PLift (total 1000 101 (fermat 26) 76 = 5065) := ss 59 sum26_75

private def sum26_77 : PLift (total 1000 101 (fermat 26) 77 = 5117) := ss 52 sum26_76

private def sum26_78 : PLift (total 1000 101 (fermat 26) 78 = 5177) := ss 60 sum26_77

private def sum26_79 : PLift (total 1000 101 (fermat 26) 79 = 5233) := ss 56 sum26_78

private def sum26_80 : PLift (total 1000 101 (fermat 26) 80 = 5296) := ss 63 sum26_79

private def sum26_81 : PLift (total 1000 101 (fermat 26) 81 = 5364) := ss 68 sum26_80

private def sum26_82 : PLift (total 1000 101 (fermat 26) 82 = 5416) := ss 52 sum26_81

private def sum26_83 : PLift (total 1000 101 (fermat 26) 83 = 5489) := ss 73 sum26_82

private def sum26_84 : PLift (total 1000 101 (fermat 26) 84 = 5557) := ss 68 sum26_83

private def sum26_85 : PLift (total 1000 101 (fermat 26) 85 = 5629) := ss 72 sum26_84

private def sum26_86 : PLift (total 1000 101 (fermat 26) 86 = 5686) := ss 57 sum26_85

private def sum26_87 : PLift (total 1000 101 (fermat 26) 87 = 5759) := ss 73 sum26_86

private def sum26_88 : PLift (total 1000 101 (fermat 26) 88 = 5812) := ss 53 sum26_87

private def sum26_89 : PLift (total 1000 101 (fermat 26) 89 = 5870) := ss 58 sum26_88

private def sum26_90 : PLift (total 1000 101 (fermat 26) 90 = 5933) := ss 63 sum26_89

private def sum26_91 : PLift (total 1000 101 (fermat 26) 91 = 6001) := ss 68 sum26_90

private def sum26_92 : PLift (total 1000 101 (fermat 26) 92 = 6063) := ss 62 sum26_91

private def sum26_93 : PLift (total 1000 101 (fermat 26) 93 = 6129) := ss 66 sum26_92

private def sum26_94 : PLift (total 1000 101 (fermat 26) 94 = 6199) := ss 70 sum26_93

private def sum26_95 : PLift (total 1000 101 (fermat 26) 95 = 6260) := ss 61 sum26_94

private def sum26_96 : PLift (total 1000 101 (fermat 26) 96 = 6324) := ss 64 sum26_95

private def sum26_97 : PLift (total 1000 101 (fermat 26) 97 = 6393) := ss 69 sum26_96

private def sum26_98 : PLift (total 1000 101 (fermat 26) 98 = 6450) := ss 57 sum26_97

private def sum26_99 : PLift (total 1000 101 (fermat 26) 99 = 6509) := ss 59 sum26_98

private def sum26_100 : PLift (total 1000 101 (fermat 26) 100 = 6586) := ss 77 sum26_99

private def sum26_101 : PLift (total 1000 101 (fermat 26) 101 = 6652) := ss 66 sum26_100

private def sum26_102 : PLift (total 1000 101 (fermat 26) 102 = 6705) := ss 53 sum26_101

private def sum26_103 : PLift (total 1000 101 (fermat 26) 103 = 6776) := ss 71 sum26_102

private def sum26_104 : PLift (total 1000 101 (fermat 26) 104 = 6826) := ss 50 sum26_103

private def sum26_105 : PLift (total 1000 101 (fermat 26) 105 = 6895) := ss 69 sum26_104

private def sum26_106 : PLift (total 1000 101 (fermat 26) 106 = 6957) := ss 62 sum26_105

private def sum26_107 : PLift (total 1000 101 (fermat 26) 107 = 7030) := ss 73 sum26_106

private def sum26_108 : PLift (total 1000 101 (fermat 26) 108 = 7101) := ss 71 sum26_107

private def sum26_109 : PLift (total 1000 101 (fermat 26) 109 = 7169) := ss 68 sum26_108

private def sum26_110 : PLift (total 1000 101 (fermat 26) 110 = 7227) := ss 58 sum26_109

private def sum26_111 : PLift (total 1000 101 (fermat 26) 111 = 7295) := ss 68 sum26_110

private def sum26_112 : PLift (total 1000 101 (fermat 26) 112 = 7348) := ss 53 sum26_111

private def sum26_113 : PLift (total 1000 101 (fermat 26) 113 = 7416) := ss 68 sum26_112

private def sum26_114 : PLift (total 1000 101 (fermat 26) 114 = 7467) := ss 51 sum26_113

private def sum26_115 : PLift (total 1000 101 (fermat 26) 115 = 7538) := ss 71 sum26_114

private def sum26_116 : PLift (total 1000 101 (fermat 26) 116 = 7600) := ss 62 sum26_115

private def sum26_117 : PLift (total 1000 101 (fermat 26) 117 = 7657) := ss 57 sum26_116

private def sum26_118 : PLift (total 1000 101 (fermat 26) 118 = 7727) := ss 70 sum26_117

private def sum26_119 : PLift (total 1000 101 (fermat 26) 119 = 7796) := ss 69 sum26_118

private def sum26_120 : PLift (total 1000 101 (fermat 26) 120 = 7875) := ss 79 sum26_119

private def sum26_121 : PLift (total 1000 101 (fermat 26) 121 = 7942) := ss 67 sum26_120

private def sum26_122 : PLift (total 1000 101 (fermat 26) 122 = 8013) := ss 71 sum26_121

private def sum26_123 : PLift (total 1000 101 (fermat 26) 123 = 8085) := ss 72 sum26_122

private def sum26_124 : PLift (total 1000 101 (fermat 26) 124 = 8165) := ss 80 sum26_123

private def sum26_125 : PLift (total 1000 101 (fermat 26) 125 = 8226) := ss 61 sum26_124

private def sum26_126 : PLift (total 1000 101 (fermat 26) 126 = 8279) := ss 53 sum26_125

private def sum26_127 : PLift (total 1000 101 (fermat 26) 127 = 8355) := ss 76 sum26_126

private def sum26_128 : PLift (total 1000 101 (fermat 26) 128 = 8414) := ss 59 sum26_127

private def sum26_129 : PLift (total 1000 101 (fermat 26) 129 = 8473) := ss 59 sum26_128

private def sum26_130 : PLift (total 1000 101 (fermat 26) 130 = 8540) := ss 67 sum26_129

private def sum26_131 : PLift (total 1000 101 (fermat 26) 131 = 8611) := ss 71 sum26_130

private def sum26_132 : PLift (total 1000 101 (fermat 26) 132 = 8684) := ss 73 sum26_131

private def sum26_133 : PLift (total 1000 101 (fermat 26) 133 = 8751) := ss 67 sum26_132

private def sum26_134 : PLift (total 1000 101 (fermat 26) 134 = 8824) := ss 73 sum26_133

private def sum26_135 : PLift (total 1000 101 (fermat 26) 135 = 8882) := ss 58 sum26_134

private def sum26_136 : PLift (total 1000 101 (fermat 26) 136 = 8957) := ss 75 sum26_135

private def sum26_137 : PLift (total 1000 101 (fermat 26) 137 = 9017) := ss 60 sum26_136

private def sum26_138 : PLift (total 1000 101 (fermat 26) 138 = 9073) := ss 56 sum26_137

private def sum26_139 : PLift (total 1000 101 (fermat 26) 139 = 9138) := ss 65 sum26_138

private def sum26_140 : PLift (total 1000 101 (fermat 26) 140 = 9204) := ss 66 sum26_139

private def sum26_141 : PLift (total 1000 101 (fermat 26) 141 = 9266) := ss 62 sum26_140

private def sum26_142 : PLift (total 1000 101 (fermat 26) 142 = 9345) := ss 79 sum26_141

private def sum26_143 : PLift (total 1000 101 (fermat 26) 143 = 9401) := ss 56 sum26_142

private def sum26_144 : PLift (total 1000 101 (fermat 26) 144 = 9487) := ss 86 sum26_143

private def sum26_145 : PLift (total 1000 101 (fermat 26) 145 = 9547) := ss 60 sum26_144

private def sum26_146 : PLift (total 1000 101 (fermat 26) 146 = 9628) := ss 81 sum26_145

private def sum26_147 : PLift (total 1000 101 (fermat 26) 147 = 9703) := ss 75 sum26_146

private def sum26_148 : PLift (total 1000 101 (fermat 26) 148 = 9755) := ss 52 sum26_147

private def sum26_149 : PLift (total 1000 101 (fermat 26) 149 = 9817) := ss 62 sum26_148

private def sum26_150 : PLift (total 1000 101 (fermat 26) 150 = 9868) := ss 51 sum26_149

private def sum26_151 : PLift (total 1000 101 (fermat 26) 151 = 9926) := ss 58 sum26_150

private def sum26_152 : PLift (total 1000 101 (fermat 26) 152 = 10009) := ss 83 sum26_151

private def sum26_153 : PLift (total 1000 101 (fermat 26) 153 = 10070) := ss 61 sum26_152

private def sum26_154 : PLift (total 1000 101 (fermat 26) 154 = 10132) := ss 62 sum26_153

private def sum26_155 : PLift (total 1000 101 (fermat 26) 155 = 10198) := ss 66 sum26_154

private def sum26_156 : PLift (total 1000 101 (fermat 26) 156 = 10272) := ss 74 sum26_155

private def sum26_157 : PLift (total 1000 101 (fermat 26) 157 = 10338) := ss 66 sum26_156

private def sum26_158 : PLift (total 1000 101 (fermat 26) 158 = 10393) := ss 55 sum26_157

private def sum26_159 : PLift (total 1000 101 (fermat 26) 159 = 10461) := ss 68 sum26_158

private def sum26_160 : PLift (total 1000 101 (fermat 26) 160 = 10541) := ss 80 sum26_159

private def sum26_161 : PLift (total 1000 101 (fermat 26) 161 = 10599) := ss 58 sum26_160

private def sum26_162 : PLift (total 1000 101 (fermat 26) 162 = 10663) := ss 64 sum26_161

private def sum26_163 : PLift (total 1000 101 (fermat 26) 163 = 10731) := ss 68 sum26_162

private def sum26_164 : PLift (total 1000 101 (fermat 26) 164 = 10791) := ss 60 sum26_163

private def sum26_165 : PLift (total 1000 101 (fermat 26) 165 = 10839) := ss 48 sum26_164

private def sum26_166 : PLift (total 1000 101 (fermat 26) 166 = 10905) := ss 66 sum26_165

private def sum26_167 : PLift (total 1000 101 (fermat 26) 167 = 10974) := ss 69 sum26_166

private def sum26_168 : PLift (total 1000 101 (fermat 26) 168 = 11035) := ss 61 sum26_167

private def sum26_169 : PLift (total 1000 101 (fermat 26) 169 = 11102) := ss 67 sum26_168

private def sum26_170 : PLift (total 1000 101 (fermat 26) 170 = 11156) := ss 54 sum26_169

private def sum26_171 : PLift (total 1000 101 (fermat 26) 171 = 11218) := ss 62 sum26_170

private def sum26_172 : PLift (total 1000 101 (fermat 26) 172 = 11281) := ss 63 sum26_171

private def sum26_173 : PLift (total 1000 101 (fermat 26) 173 = 11354) := ss 73 sum26_172

private def sum26_174 : PLift (total 1000 101 (fermat 26) 174 = 11425) := ss 71 sum26_173

private def sum26_175 : PLift (total 1000 101 (fermat 26) 175 = 11494) := ss 69 sum26_174

private def sum26_176 : PLift (total 1000 101 (fermat 26) 176 = 11561) := ss 67 sum26_175

private def sum26_177 : PLift (total 1000 101 (fermat 26) 177 = 11632) := ss 71 sum26_176

private def sum26_178 : PLift (total 1000 101 (fermat 26) 178 = 11707) := ss 75 sum26_177

private def sum26_179 : PLift (total 1000 101 (fermat 26) 179 = 11782) := ss 75 sum26_178

private def sum26_180 : PLift (total 1000 101 (fermat 26) 180 = 11850) := ss 68 sum26_179

private def sum26_181 : PLift (total 1000 101 (fermat 26) 181 = 11923) := ss 73 sum26_180

private def sum26_182 : PLift (total 1000 101 (fermat 26) 182 = 11986) := ss 63 sum26_181

private def sum26_183 : PLift (total 1000 101 (fermat 26) 183 = 12052) := ss 66 sum26_182

private def sum26_184 : PLift (total 1000 101 (fermat 26) 184 = 12122) := ss 70 sum26_183

private def sum26_185 : PLift (total 1000 101 (fermat 26) 185 = 12181) := ss 59 sum26_184

private def sum26_186 : PLift (total 1000 101 (fermat 26) 186 = 12238) := ss 57 sum26_185

private def sum26_187 : PLift (total 1000 101 (fermat 26) 187 = 12295) := ss 57 sum26_186

private def sum26_188 : PLift (total 1000 101 (fermat 26) 188 = 12368) := ss 73 sum26_187

private def sum26_189 : PLift (total 1000 101 (fermat 26) 189 = 12430) := ss 62 sum26_188

private def sum26_190 : PLift (total 1000 101 (fermat 26) 190 = 12496) := ss 66 sum26_189

private def sum26_191 : PLift (total 1000 101 (fermat 26) 191 = 12565) := ss 69 sum26_190

private def sum26_192 : PLift (total 1000 101 (fermat 26) 192 = 12642) := ss 77 sum26_191

private def sum26_193 : PLift (total 1000 101 (fermat 26) 193 = 12710) := ss 68 sum26_192

private def sum26_194 : PLift (total 1000 101 (fermat 26) 194 = 12789) := ss 79 sum26_193

private def sum26_195 : PLift (total 1000 101 (fermat 26) 195 = 12856) := ss 67 sum26_194

private def sum26_196 : PLift (total 1000 101 (fermat 26) 196 = 12909) := ss 53 sum26_195

private def sum26_197 : PLift (total 1000 101 (fermat 26) 197 = 12986) := ss 77 sum26_196

private def sum26_198 : PLift (total 1000 101 (fermat 26) 198 = 13050) := ss 64 sum26_197

private def sum26_199 : PLift (total 1000 101 (fermat 26) 199 = 13113) := ss 63 sum26_198

private def sum26_200 : PLift (total 1000 101 (fermat 26) 200 = 13195) := ss 82 sum26_199

private def sum26_201 : PLift (total 1000 101 (fermat 26) 201 = 13261) := ss 66 sum26_200

private def sum26_202 : PLift (total 1000 101 (fermat 26) 202 = 13332) := ss 71 sum26_201

private def sum26_203 : PLift (total 1000 101 (fermat 26) 203 = 13408) := ss 76 sum26_202

private def sum26_204 : PLift (total 1000 101 (fermat 26) 204 = 13478) := ss 70 sum26_203

private def sum26_205 : PLift (total 1000 101 (fermat 26) 205 = 13551) := ss 73 sum26_204

private def sum26_206 : PLift (total 1000 101 (fermat 26) 206 = 13616) := ss 65 sum26_205

private def sum26_207 : PLift (total 1000 101 (fermat 26) 207 = 13686) := ss 70 sum26_206

private def sum26_208 : PLift (total 1000 101 (fermat 26) 208 = 13762) := ss 76 sum26_207

private def sum26_209 : PLift (total 1000 101 (fermat 26) 209 = 13819) := ss 57 sum26_208

private def sum26_210 : PLift (total 1000 101 (fermat 26) 210 = 13892) := ss 73 sum26_209

private def sum26_211 : PLift (total 1000 101 (fermat 26) 211 = 13948) := ss 56 sum26_210

private def sum26_212 : PLift (total 1000 101 (fermat 26) 212 = 14017) := ss 69 sum26_211

private def sum26_213 : PLift (total 1000 101 (fermat 26) 213 = 14077) := ss 60 sum26_212

private def sum26_214 : PLift (total 1000 101 (fermat 26) 214 = 14142) := ss 65 sum26_213

private def sum26_215 : PLift (total 1000 101 (fermat 26) 215 = 14206) := ss 64 sum26_214

private def sum26_216 : PLift (total 1000 101 (fermat 26) 216 = 14276) := ss 70 sum26_215

private def sum26_217 : PLift (total 1000 101 (fermat 26) 217 = 14332) := ss 56 sum26_216

private def sum26_218 : PLift (total 1000 101 (fermat 26) 218 = 14401) := ss 69 sum26_217

private def sum26_219 : PLift (total 1000 101 (fermat 26) 219 = 14469) := ss 68 sum26_218

private def sum26_220 : PLift (total 1000 101 (fermat 26) 220 = 14532) := ss 63 sum26_219

private def sum26_221 : PLift (total 1000 101 (fermat 26) 221 = 14590) := ss 58 sum26_220

private def sum26_222 : PLift (total 1000 101 (fermat 26) 222 = 14648) := ss 58 sum26_221

private def sum26_223 : PLift (total 1000 101 (fermat 26) 223 = 14725) := ss 77 sum26_222

private def sum26_224 : PLift (total 1000 101 (fermat 26) 224 = 14790) := ss 65 sum26_223

private def sum26_225 : PLift (total 1000 101 (fermat 26) 225 = 14859) := ss 69 sum26_224

private def sum26_226 : PLift (total 1000 101 (fermat 26) 226 = 14928) := ss 69 sum26_225

private def sum26_227 : PLift (total 1000 101 (fermat 26) 227 = 14987) := ss 59 sum26_226

private def sum26_228 : PLift (total 1000 101 (fermat 26) 228 = 15056) := ss 69 sum26_227

private def sum26_229 : PLift (total 1000 101 (fermat 26) 229 = 15113) := ss 57 sum26_228

private def sum26_230 : PLift (total 1000 101 (fermat 26) 230 = 15192) := ss 79 sum26_229

private def sum26_231 : PLift (total 1000 101 (fermat 26) 231 = 15269) := ss 77 sum26_230

private def sum26_232 : PLift (total 1000 101 (fermat 26) 232 = 15335) := ss 66 sum26_231

private def sum26_233 : PLift (total 1000 101 (fermat 26) 233 = 15386) := ss 51 sum26_232

private def sum26_234 : PLift (total 1000 101 (fermat 26) 234 = 15441) := ss 55 sum26_233

private def sum26_235 : PLift (total 1000 101 (fermat 26) 235 = 15508) := ss 67 sum26_234

private def sum26_236 : PLift (total 1000 101 (fermat 26) 236 = 15568) := ss 60 sum26_235

private def sum26_237 : PLift (total 1000 101 (fermat 26) 237 = 15638) := ss 70 sum26_236

private def sum26_238 : PLift (total 1000 101 (fermat 26) 238 = 15703) := ss 65 sum26_237

private def sum26_239 : PLift (total 1000 101 (fermat 26) 239 = 15764) := ss 61 sum26_238

private def sum26_240 : PLift (total 1000 101 (fermat 26) 240 = 15823) := ss 59 sum26_239

private def sum26_241 : PLift (total 1000 101 (fermat 26) 241 = 15898) := ss 75 sum26_240

private def sum26_242 : PLift (total 1000 101 (fermat 26) 242 = 15956) := ss 58 sum26_241

private def sum26_243 : PLift (total 1000 101 (fermat 26) 243 = 16026) := ss 70 sum26_242

private def sum26_244 : PLift (total 1000 101 (fermat 26) 244 = 16096) := ss 70 sum26_243

private def sum26_245 : PLift (total 1000 101 (fermat 26) 245 = 16172) := ss 76 sum26_244

private def sum26_246 : PLift (total 1000 101 (fermat 26) 246 = 16246) := ss 74 sum26_245

private def sum26_247 : PLift (total 1000 101 (fermat 26) 247 = 16321) := ss 75 sum26_246

private def sum26_248 : PLift (total 1000 101 (fermat 26) 248 = 16389) := ss 68 sum26_247

private def sum26_249 : PLift (total 1000 101 (fermat 26) 249 = 16446) := ss 57 sum26_248

private def sum26_250 : PLift (total 1000 101 (fermat 26) 250 = 16522) := ss 76 sum26_249

private def sum26_251 : PLift (total 1000 101 (fermat 26) 251 = 16600) := ss 78 sum26_250

private def sum26_252 : PLift (total 1000 101 (fermat 26) 252 = 16669) := ss 69 sum26_251

private def sum26_253 : PLift (total 1000 101 (fermat 26) 253 = 16737) := ss 68 sum26_252

private def sum26_254 : PLift (total 1000 101 (fermat 26) 254 = 16794) := ss 57 sum26_253

private def sum26_255 : PLift (total 1000 101 (fermat 26) 255 = 16846) := ss 52 sum26_254

private def sum26_256 : PLift (total 1000 101 (fermat 26) 256 = 16925) := ss 79 sum26_255

private def sum26_257 : PLift (total 1000 101 (fermat 26) 257 = 16994) := ss 69 sum26_256

private def sum26_258 : PLift (total 1000 101 (fermat 26) 258 = 17050) := ss 56 sum26_257

private def sum26_259 : PLift (total 1000 101 (fermat 26) 259 = 17126) := ss 76 sum26_258

private def sum26_260 : PLift (total 1000 101 (fermat 26) 260 = 17182) := ss 56 sum26_259

private def sum26_261 : PLift (total 1000 101 (fermat 26) 261 = 17257) := ss 75 sum26_260

private def sum26_262 : PLift (total 1000 101 (fermat 26) 262 = 17336) := ss 79 sum26_261

private def sum26_263 : PLift (total 1000 101 (fermat 26) 263 = 17392) := ss 56 sum26_262

private def sum26_264 : PLift (total 1000 101 (fermat 26) 264 = 17469) := ss 77 sum26_263

private def sum26_265 : PLift (total 1000 101 (fermat 26) 265 = 17546) := ss 77 sum26_264

private def sum26_266 : PLift (total 1000 101 (fermat 26) 266 = 17611) := ss 65 sum26_265

private def sum26_267 : PLift (total 1000 101 (fermat 26) 267 = 17672) := ss 61 sum26_266

private def sum26_268 : PLift (total 1000 101 (fermat 26) 268 = 17728) := ss 56 sum26_267

private def sum26_269 : PLift (total 1000 101 (fermat 26) 269 = 17787) := ss 59 sum26_268

private def sum26_270 : PLift (total 1000 101 (fermat 26) 270 = 17840) := ss 53 sum26_269

private def sum26_271 : PLift (total 1000 101 (fermat 26) 271 = 17909) := ss 69 sum26_270

private def sum26_272 : PLift (total 1000 101 (fermat 26) 272 = 17967) := ss 58 sum26_271

private def sum26_273 : PLift (total 1000 101 (fermat 26) 273 = 18020) := ss 53 sum26_272

private def sum26_274 : PLift (total 1000 101 (fermat 26) 274 = 18091) := ss 71 sum26_273

private def sum26_275 : PLift (total 1000 101 (fermat 26) 275 = 18153) := ss 62 sum26_274

private def sum26_276 : PLift (total 1000 101 (fermat 26) 276 = 18223) := ss 70 sum26_275

private def sum26_277 : PLift (total 1000 101 (fermat 26) 277 = 18285) := ss 62 sum26_276

private def sum26_278 : PLift (total 1000 101 (fermat 26) 278 = 18345) := ss 60 sum26_277

private def sum26_279 : PLift (total 1000 101 (fermat 26) 279 = 18412) := ss 67 sum26_278

private def sum26_280 : PLift (total 1000 101 (fermat 26) 280 = 18482) := ss 70 sum26_279

private def sum26_281 : PLift (total 1000 101 (fermat 26) 281 = 18540) := ss 58 sum26_280

private def sum26_282 : PLift (total 1000 101 (fermat 26) 282 = 18611) := ss 71 sum26_281

private def sum26_283 : PLift (total 1000 101 (fermat 26) 283 = 18675) := ss 64 sum26_282

private def sum26_284 : PLift (total 1000 101 (fermat 26) 284 = 18735) := ss 60 sum26_283

private def sum26_285 : PLift (total 1000 101 (fermat 26) 285 = 18803) := ss 68 sum26_284

private def sum26_286 : PLift (total 1000 101 (fermat 26) 286 = 18883) := ss 80 sum26_285

private def sum26_287 : PLift (total 1000 101 (fermat 26) 287 = 18952) := ss 69 sum26_286

private def sum26_288 : PLift (total 1000 101 (fermat 26) 288 = 19021) := ss 69 sum26_287

private def sum26_289 : PLift (total 1000 101 (fermat 26) 289 = 19094) := ss 73 sum26_288

private def sum26_290 : PLift (total 1000 101 (fermat 26) 290 = 19156) := ss 62 sum26_289

private def sum26_291 : PLift (total 1000 101 (fermat 26) 291 = 19228) := ss 72 sum26_290

private def sum26_292 : PLift (total 1000 101 (fermat 26) 292 = 19300) := ss 72 sum26_291

private def sum26_293 : PLift (total 1000 101 (fermat 26) 293 = 19374) := ss 74 sum26_292

private def sum26_294 : PLift (total 1000 101 (fermat 26) 294 = 19442) := ss 68 sum26_293

private def sum26_295 : PLift (total 1000 101 (fermat 26) 295 = 19499) := ss 57 sum26_294

private def sum26_296 : PLift (total 1000 101 (fermat 26) 296 = 19565) := ss 66 sum26_295

private def sum26_297 : PLift (total 1000 101 (fermat 26) 297 = 19636) := ss 71 sum26_296

private def sum26_298 : PLift (total 1000 101 (fermat 26) 298 = 19702) := ss 66 sum26_297

private def sum26_299 : PLift (total 1000 101 (fermat 26) 299 = 19769) := ss 67 sum26_298

private def sum26_300 : PLift (total 1000 101 (fermat 26) 300 = 19839) := ss 70 sum26_299

private def sum26_301 : PLift (total 1000 101 (fermat 26) 301 = 19895) := ss 56 sum26_300

private def sum26_302 : PLift (total 1000 101 (fermat 26) 302 = 19951) := ss 56 sum26_301

private def sum26_303 : PLift (total 1000 101 (fermat 26) 303 = 20029) := ss 78 sum26_302

private def sum26_304 : PLift (total 1000 101 (fermat 26) 304 = 20101) := ss 72 sum26_303

private def sum26_305 : PLift (total 1000 101 (fermat 26) 305 = 20171) := ss 70 sum26_304

private def sum26_306 : PLift (total 1000 101 (fermat 26) 306 = 20236) := ss 65 sum26_305

private def sum26_307 : PLift (total 1000 101 (fermat 26) 307 = 20303) := ss 67 sum26_306

private def sum26_308 : PLift (total 1000 101 (fermat 26) 308 = 20367) := ss 64 sum26_307

private def sum26_309 : PLift (total 1000 101 (fermat 26) 309 = 20382) := ss 15 sum26_308

private theorem positions_zero_input (m p width : ℕ) (hp : p ≠ 0) : positions m p width 0 = 0 := by
  induction width with
  | zero => rfl
  | succ k ih => simp [positions, Ne.symm hp, ih]

private theorem positions_standard_digits (p : List ℕ) (hp : ∀ x ∈ p, x < 10)
    (hpv : 10 ^ (p.length - 1) ≤ Nat.ofDigits 10 p) (w n : ℕ) (hn : n < 10 ^ w) :
    positions (10 ^ p.length) (Nat.ofDigits 10 p) w n =
      scan p (Nat.digits 10 n) := by
  let len := (Nat.digits 10 n).length
  have hn' := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 10)
  have hlen : len ≤ w := (Nat.digits_length_le_iff (by decide) _).2 hn
  have hq : n / 10 ^ len = 0 := Nat.div_eq_of_lt hn'
  have hp0 : Nat.ofDigits 10 p ≠ 0 := ne_of_gt ((by positivity : 0 < 10 ^ (p.length - 1)).trans_le hpv)
  rw [← Nat.add_sub_of_le hlen, positions_append, hq, positions_zero_input _ _ _ hp0, Nat.add_zero,
    positions_eq_scan p hp hpv len n hn']
  simp [len, Nat.digitsAppend]

private theorem term_value (n q w : ℕ) (hq : Nat.nth Nat.Prime (n - 1) = q)
    (hpv : 10 ^ ((Nat.digits 10 q).length - 1) ≤ q) (hn : fermat n < 10 ^ w) :
    OMA.S_oeis_a078671.a n = positions (10 ^ (Nat.digits 10 q).length) q w (fermat n) := by
  unfold OMA.S_oeis_a078671.a
  rw [hq, ← fermat_eq]
  change hits (Nat.digits 10 q).reverse (Nat.digits 10 (fermat n)).reverse = _
  rw [hits_reverse, List.reverse_reverse, hits_eq_scan]
  have hv : 10 ^ ((Nat.digits 10 q).length - 1) ≤ Nat.ofDigits 10 (Nat.digits 10 q) := by
    simpa only [Nat.ofDigits_digits] using hpv
  have h := positions_standard_digits (Nat.digits 10 q)
    (fun d hd => Nat.digits_lt_base (by decide) hd) hv w (fermat n) hn
  simpa only [Nat.ofDigits_digits] using h.symm

private theorem index25 : Nat.nth Nat.Prime (25 - 1) = 97 := by
  have h : Nat.count Nat.Prime 97 = 24 := by decide +kernel
  have hp : Nat.Prime 97 := by norm_num
  simpa only [h] using Nat.nth_count hp

private theorem index26 : Nat.nth Nat.Prime (26 - 1) = 101 := by
  have h : Nat.count Nat.Prime 101 = 25 := by decide +kernel
  have hp : Nat.Prime 101 := by norm_num
  simpa only [h] using Nat.nth_count hp

private theorem threshold25 : fermat 25 < 10 ^ (65536 * 155) := by
  rw [fermat_eq]
  exact less_decimal _ _ 360801 (by norm_num) (by norm_num) (by norm_num)

private theorem threshold26 : fermat 26 < 10 ^ (65536 * 309) := by
  rw [fermat_eq]
  exact less_decimal _ _ 721601 (by norm_num) (by norm_num) (by norm_num)

private theorem from_counts
    (h25 : total 100 97 (fermat 25) 32 = 20857)
    (h26 : total 1000 101 (fermat 26) 309 = 20382) :
    OMA.S_oeis_a078671.a 26 < OMA.S_oeis_a078671.a 25 := by
  have hlow := term_value 25 97 _ index25 (by exact of_decide_eq_true rfl) threshold25
  have hupp := term_value 26 101 _ index26 (by exact of_decide_eq_true rfl) threshold26
  change OMA.S_oeis_a078671.a 25 = positions 100 97 (65536 * 155) (fermat 25) at hlow
  change OMA.S_oeis_a078671.a 26 = positions 1000 101 (65536 * 309) (fermat 26) at hupp
  rw [total_eq] at h25 h26
  rw [hupp, h26, hlow, show 65536 * 155 = 65536 * 32 + 65536 * 123 by rfl, positions_append, h25]
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078671.main) := by
  intro h
  exact (not_le_of_gt (from_counts sum25_32.down sum26_309.down)) (h.1 25 (by norm_num))