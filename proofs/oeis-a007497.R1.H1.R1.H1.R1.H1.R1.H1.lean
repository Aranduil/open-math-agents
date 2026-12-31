import OMAReductions.R_oeis_a007497_R1_H1_R1_H1_R1_H1_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A007497
-- Source: https://oeis.org/A007497/b007497.txt (Charles R Greathouse IV, T. D. Noe)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405366
-- Lucas certificates adapted from our A355971 computation.
-- The initial segment to index 55 was also treated by the earlier R1.H1.R1 reduction.

namespace DivisorOrbit
open OMA.S_oeis_a007497 ArithmeticFunction Finset

/- All data are checked from the seed. A row is built from certified prime
powers using the geometric sum formula and coprime multiplication. -/
private lemma pp (p k s : ℕ) (h : p.Prime) (v : s*(p-1)+1=p^(k+1)) :
    sigma 1 (p^k) = s := by
  rw [sigma_one_apply_prime_pow h]
  have e := geom_sum_mul_add (p-1) (k+1)
  rw [Nat.sub_add_cancel h.one_lt.le] at e
  exact mul_right_cancel₀ (by have := h.two_le; omega : p-1 ≠ 0) (Nat.add_right_cancel (e.trans v.symm))

private lemma combine {x a y b : ℕ} (h : sigma 1 x = a) (g : sigma 1 y = b)
    (d : x.gcd y = 1) : sigma 1 (x*y) = a*b := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime x y from d), h, g]

private def Good (n m : ℕ) : Prop :=
  0 < m ∧ (n ≤ 55 ∨ 210 ∣ m ∨ n ≤ 92 ∧ (30 ∣ m ∨ 462 ∣ m ∨ 546 ∣ m))

private def Row (n x : ℕ) : Prop :=
  a n = x ∧ ∀ j, 1 ≤ j → j ≤ n → Good j (a j)

private lemma startRow : Row 1 2 := by
  refine ⟨rfl, ?_⟩
  intro j h e
  have : j = 1 := by omega
  subst j
  exact ⟨by decide, Or.inl (by decide)⟩

private lemma advance (n x y : ℕ) {X Y : ℕ} (prev : Row (n+1) x)
    (calcSum : sigma 1 X = Y) (hx : X=x) (hy : Y=y) (test : Good (n+2) y) : Row (n+2) y := by
  have e : a (n+2) = y := by rw [a, prev.1, ← hx, calcSum, hy]
  refine ⟨e, ?_⟩
  intro j h k
  rcases k.eq_or_lt with rfl | lt
  · rwa [e]
  · exact prev.2 j h (by omega)

private lemma findFactor (L : List ℕ) (q : ℕ) (pq : q.Prime)
    (pl : ∀ p ∈ L, Nat.Prime p) (d : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => simp at d; have := pq.two_le; omega
  | cons p L ih =>
    rw [List.prod_cons,pq.dvd_mul] at d
    rcases d with d|d
    · have := (pl p (by simp)).eq_one_or_self_of_dvd q d
      exact List.mem_cons.mpr (Or.inl (this.resolve_left pq.ne_one))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => pl r (List.mem_cons_of_mem p hr)) d))

private lemma certify (p a : ℕ) (L : List ℕ) (hp : 2 ≤ p) (sz : p < 2^64)
    (pl : ∀ q ∈ L, Nat.Prime q) (pr : L.prod = p-1)
    (test :
      let g := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f e =>
        (f (e/2) ^ 2 * (if e % 2 = 0 then 1 else a)) % p) 64
      g (p-1) = 1 ∧ (L.all fun q => g ((p-1)/q) != 1) = true) : Nat.Prime p := by
  have : NeZero p := ⟨by omega⟩
  let F : ℕ → ℕ → ℕ := fun r : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f e =>
      (f (e/2) ^ 2 * (if e % 2 = 0 then 1 else a)) % p) r
  have eq (r e : ℕ) (lt : e < 2^r) : (Nat.cast (F r e) : ZMod p) = (↑a : ZMod p)^e := by
    induction r generalizing e with
    | zero =>
      have : e = 0 := by simpa using lt
      subst e
      change (↑(1 : ℕ) : ZMod p) = _
      simp
    | succ r ih =>
      change (Nat.cast ((F r (e/2) ^ 2 * (if e % 2 = 0 then 1 else a)) % p) : ZMod p) = _
      rw [pow_succ] at lt
      rw [ZMod.natCast_mod, Nat.cast_mul,Nat.cast_pow,ih _ (by omega), ← pow_mul]
      split
      · rw [Nat.cast_one,mul_one,show e/2*2 = e by omega]
      · rw [← pow_succ,show e/2*2+1 = e by omega]
  have bound (r e : ℕ) : F r e < p := by
    cases r
    · exact hp
    · exact Nat.mod_lt _ (by omega)
  change F 64 (p-1) = 1 ∧ (L.all fun q => F 64 ((p-1)/q) != 1) = true at test
  apply lucas_primality p (↑a : ZMod p)
  · rw [← eq 64 (p-1) (by omega),test.1,Nat.cast_one]
  intro q hq d
  rw [← eq 64 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  have mem := findFactor L q hq pl (pr ▸ d)
  have ne := (List.all_eq_true.mp test.2) q mem
  intro e
  have ev := congrArg ZMod.val e
  have : Fact (1 < p) := ⟨hp⟩
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (bound _ _),ZMod.val_one] at ev
  simp [ev] at ne
private lemma consP {p : ℕ} {L : List ℕ} (a : p.Prime) (b : ∀ q ∈ L, Nat.Prime q) :
    ∀ q ∈ p::L, Nat.Prime q := by
  intro q h
  rcases List.mem_cons.mp h with rfl|h
  · exact a
  · exact b q h

private lemma nilP : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp


private lemma row1 : Row 1 2 := startRow
private lemma prime2 : Nat.Prime 2 := by norm_num
private lemma pow2E1 : sigma 1 2 = 3 := pp 2 1 _ prime2 rfl
private lemma row2 : Row 2 3 :=
  advance 0 _ 3 row1
    pow2E1 rfl rfl (by unfold Good; decide +kernel)
private lemma prime3 : Nat.Prime 3 := by norm_num
private lemma pow3E1 : sigma 1 3 = 4 := pp 3 1 _ prime3 rfl
private lemma row3 : Row 3 4 :=
  advance 1 _ 4 row2
    pow3E1 rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E2 : sigma 1 4 = 7 := pp 2 2 _ prime2 rfl
private lemma row4 : Row 4 7 :=
  advance 2 _ 7 row3
    pow2E2 rfl rfl (by unfold Good; decide +kernel)
private lemma prime7 : Nat.Prime 7 := by norm_num
private lemma pow7E1 : sigma 1 7 = 8 := pp 7 1 _ prime7 rfl
private lemma row5 : Row 5 8 :=
  advance 3 _ 8 row4
    pow7E1 rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E3 : sigma 1 8 = 15 := pp 2 3 _ prime2 rfl
private lemma row6 : Row 6 15 :=
  advance 4 _ 15 row5
    pow2E3 rfl rfl (by unfold Good; decide +kernel)
private lemma prime5 : Nat.Prime 5 := by norm_num
private lemma pow5E1 : sigma 1 5 = 6 := pp 5 1 _ prime5 rfl
private lemma row7 : Row 7 24 :=
  advance 5 _ 24 row6
    (combine pow3E1 pow5E1 rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma row8 : Row 8 60 :=
  advance 6 _ 60 row7
    (combine pow2E3 pow3E1 rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma row9 : Row 9 168 :=
  advance 7 _ 168 row8
    (combine pow2E2 (combine pow3E1 pow5E1 rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma row10 : Row 10 480 :=
  advance 8 _ 480 row9
    (combine pow2E3 (combine pow3E1 pow7E1 rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E5 : sigma 1 32 = 63 := pp 2 5 _ prime2 rfl
private lemma row11 : Row 11 1512 :=
  advance 9 _ 1512 row10
    (combine pow2E5 (combine pow3E1 pow5E1 rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E3 : sigma 1 27 = 40 := pp 3 3 _ prime3 rfl
private lemma row12 : Row 12 4800 :=
  advance 10 _ 4800 row11
    (combine pow2E3 (combine pow3E3 pow7E1 rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E6 : sigma 1 64 = 127 := pp 2 6 _ prime2 rfl
private lemma pow5E2 : sigma 1 25 = 31 := pp 5 2 _ prime5 rfl
private lemma row13 : Row 13 15748 :=
  advance 11 _ 15748 row12
    (combine pow2E6 (combine pow3E1 pow5E2 rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime31 : Nat.Prime 31 := by norm_num
private lemma pow31E1 : sigma 1 31 = 32 := pp 31 1 _ prime31 rfl
private lemma prime127 : Nat.Prime 127 := by norm_num
private lemma pow127E1 : sigma 1 127 = 128 := pp 127 1 _ prime127 rfl
private lemma row14 : Row 14 28672 :=
  advance 12 _ 28672 row13
    (combine pow2E2 (combine pow31E1 pow127E1 rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E12 : sigma 1 4096 = 8191 := pp 2 12 _ prime2 rfl
private lemma row15 : Row 15 65528 :=
  advance 13 _ 65528 row14
    (combine pow2E12 pow7E1 rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime13 : Nat.Prime 13 := by norm_num
private lemma prime8191 : Nat.Prime 8191 := by
  exact certify _ 17 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime7 (consP prime13 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow8191E1 : sigma 1 8191 = 8192 := pp 8191 1 _ prime8191 rfl
private lemma row16 : Row 16 122880 :=
  advance 14 _ 122880 row15
    (combine pow2E3 pow8191E1 rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E13 : sigma 1 8192 = 16383 := pp 2 13 _ prime2 rfl
private lemma row17 : Row 17 393192 :=
  advance 15 _ 393192 row16
    (combine pow2E13 (combine pow3E1 pow5E1 rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E2 : sigma 1 9 = 13 := pp 3 2 _ prime3 rfl
private lemma prime43 : Nat.Prime 43 := by norm_num
private lemma pow43E1 : sigma 1 43 = 44 := pp 43 1 _ prime43 rfl
private lemma row18 : Row 18 1098240 :=
  advance 16 _ 1098240 row17
    (combine (combine pow2E3 pow3E2 rfl) (combine pow43E1 pow127E1 rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E9 : sigma 1 512 = 1023 := pp 2 9 _ prime2 rfl
private lemma prime11 : Nat.Prime 11 := by norm_num
private lemma pow11E1 : sigma 1 11 = 12 := pp 11 1 _ prime11 rfl
private lemma pow13E1 : sigma 1 13 = 14 := pp 13 1 _ prime13 rfl
private lemma row19 : Row 19 4124736 :=
  advance 17 _ 4124736 row18
    (combine (combine pow2E9 pow3E1 rfl) (combine pow5E1 (combine pow11E1 pow13E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma row20 : Row 20 15605760 :=
  advance 18 _ 15605760 row19
    (combine (combine pow2E6 pow3E3 rfl) (combine pow7E1 (combine pow11E1 pow31E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma row21 : Row 21 50328576 :=
  advance 19 _ 50328576 row20
    (combine (combine pow2E13 pow3E1 rfl) (combine pow5E1 pow127E1 rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E10 : sigma 1 1024 = 2047 := pp 2 10 _ prime2 rfl
private lemma row22 : Row 22 149873152 :=
  advance 20 _ 149873152 row21
    (combine (combine pow2E10 pow3E2 rfl) (combine pow43E1 pow127E1 rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime23 : Nat.Prime 23 := by norm_num
private lemma pow23E1 : sigma 1 23 = 24 := pp 23 1 _ prime23 rfl
private lemma prime89 : Nat.Prime 89 := by norm_num
private lemma pow89E1 : sigma 1 89 = 90 := pp 89 1 _ prime89 rfl
private lemma row23 : Row 23 371226240 :=
  advance 21 _ 371226240 row22
    (combine (combine pow2E9 pow11E1 rfl) (combine pow13E1 (combine pow23E1 pow89E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E7 : sigma 1 128 = 255 := pp 2 7 _ prime2 rfl
private lemma pow3E5 : sigma 1 243 = 364 := pp 3 5 _ prime3 rfl
private lemma row24 : Row 24 1710858240 :=
  advance 22 _ 1710858240 row23
    (combine (combine pow2E7 (combine pow3E5 pow5E1 rfl) rfl) (combine pow7E1 (combine pow11E1 pow31E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime17 : Nat.Prime 17 := by norm_num
private lemma pow17E1 : sigma 1 17 = 18 := pp 17 1 _ prime17 rfl
private lemma row25 : Row 25 7926750720 :=
  advance 23 _ 7926750720 row24
    (combine (combine pow2E13 (combine pow3E3 pow5E1 rfl) rfl) (combine pow7E1 (combine pow13E1 pow17E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E4 : sigma 1 81 = 121 := pp 3 4 _ prime3 rfl
private lemma row26 : Row 26 33463001088 :=
  advance 24 _ 33463001088 row25
    (combine (combine pow2E9 (combine pow3E4 pow5E1 rfl) rfl) (combine pow7E1 (combine pow43E1 pow127E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow11E4 : sigma 1 14641 = 16105 := pp 11 4 _ prime11 rfl
private lemma row27 : Row 27 109760857440 :=
  advance 25 _ 109760857440 row26
    (combine (combine pow2E13 pow3E2 rfl) (combine pow11E4 pow31E1 rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime3221 : Nat.Prime 3221 := by
  exact certify _ 10 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime7 (consP prime23 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow3221E1 : sigma 1 3221 = 3222 := pp 3221 1 _ prime3221 rfl
private lemma row28 : Row 28 384120963072 :=
  advance 26 _ 384120963072 row27
    (combine (combine pow2E5 (combine pow3E1 pow5E1 rfl) rfl) (combine (combine pow13E1 pow43E1 rfl) (combine pow127E1 pow3221E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E14 : sigma 1 16384 = 32767 := pp 2 14 _ prime2 rfl
private lemma pow7E2 : sigma 1 49 = 57 := pp 7 2 _ prime7 rfl
private lemma prime179 : Nat.Prime 179 := by norm_num
private lemma pow179E1 : sigma 1 179 = 180 := pp 179 1 _ prime179 rfl
private lemma row29 : Row 29 1468475386560 :=
  advance 27 _ 1468475386560 row28
    (combine (combine pow2E14 pow3E5 rfl) (combine pow7E2 (combine pow11E1 pow179E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime19 : Nat.Prime 19 := by norm_num
private lemma pow19E1 : sigma 1 19 = 20 := pp 19 1 _ prime19 rfl
private lemma prime151 : Nat.Prime 151 := by norm_num
private lemma pow151E1 : sigma 1 151 = 152 := pp 151 1 _ prime151 rfl
private lemma row30 : Row 30 7157589626880 :=
  advance 28 _ 7157589626880 row29
    (combine (combine (combine pow2E6 pow3E4 rfl) (combine pow5E1 pow7E2 rfl) rfl) (combine (combine pow13E1 pow19E1 rfl) (combine pow31E1 pow151E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow11E2 : sigma 1 121 = 133 := pp 11 2 _ prime11 rfl
private lemma pow19E2 : sigma 1 361 = 381 := pp 19 2 _ prime19 rfl
private lemma row31 : Row 31 33151875434496 :=
  advance 29 _ 33151875434496 row30
    (combine (combine pow2E12 (combine pow3E2 pow5E1 rfl) rfl) (combine (combine pow7E1 pow11E2 rfl) (combine pow19E2 pow127E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E11 : sigma 1 2048 = 4095 := pp 2 11 _ prime2 rfl
private lemma row32 : Row 32 125038913126400 :=
  advance 30 _ 125038913126400 row31
    (combine (combine pow2E11 (combine pow3E2 pow7E1 rfl) rfl) (combine (combine pow13E1 pow19E1 rfl) (combine pow127E1 pow8191E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E26 : sigma 1 67108864 = 134217727 := pp 2 26 _ prime2 rfl
private lemma pow13E2 : sigma 1 169 = 183 := pp 13 2 _ prime13 rfl
private lemma row33 : Row 33 564210119465811 :=
  advance 31 _ 564210119465811 row32
    (combine (combine pow2E26 pow3E2 rfl) (combine pow5E2 (combine pow7E2 pow13E2 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime61 : Nat.Prime 61 := by norm_num
private lemma pow61E1 : sigma 1 61 = 62 := pp 61 1 _ prime61 rfl
private lemma prime73 : Nat.Prime 73 := by norm_num
private lemma pow73E1 : sigma 1 73 = 74 := pp 73 1 _ prime73 rfl
private lemma prime262657 : Nat.Prime 262657 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime19 nilP))))))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow262657E1 : sigma 1 262657 = 262658 := pp 262657 1 _ prime262657 rfl
private lemma row34 : Row 34 1122936998543360 :=
  advance 32 _ 1122936998543360 row33
    (combine (combine (combine pow3E2 pow7E1 rfl) (combine pow13E1 pow19E1 rfl) rfl) (combine (combine pow31E1 pow61E1 rfl) (combine pow73E1 pow262657E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime37 : Nat.Prime 37 := by norm_num
private lemma pow37E1 : sigma 1 37 = 38 := pp 37 1 _ prime37 rfl
private lemma prime47 : Nat.Prime 47 := by norm_num
private lemma prime11939 : Nat.Prime 11939 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime47 (consP prime127 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow11939E1 : sigma 1 11939 = 11940 := pp 11939 1 _ prime11939 rfl
private lemma row35 : Row 35 3836410773995520 :=
  advance 33 _ 3836410773995520 row34
    (combine (combine (combine pow2E14 pow5E1 rfl) (combine pow7E1 pow11E1 rfl) rfl) (combine (combine pow13E1 pow31E1 rfl) (combine pow37E1 pow11939E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E15 : sigma 1 32768 = 65535 := pp 2 15 _ prime2 rfl
private lemma prime199 : Nat.Prime 199 := by norm_num
private lemma pow199E1 : sigma 1 199 = 200 := pp 199 1 _ prime199 rfl
private lemma row36 : Row 36 17442669772800000 :=
  advance 34 _ 17442669772800000 row35
    (combine (combine (combine pow2E15 pow3E3 rfl) (combine pow5E1 pow7E2 rfl) rfl) (combine (combine pow19E1 pow31E1 rfl) (combine pow151E1 pow199E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E17 : sigma 1 131072 = 262143 := pp 2 17 _ prime2 rfl
private lemma pow5E5 : sigma 1 3125 = 3906 := pp 5 5 _ prime5 rfl
private lemma prime257 : Nat.Prime 257 := by norm_num
private lemma pow257E1 : sigma 1 257 = 258 := pp 257 1 _ prime257 rfl
private lemma row37 : Row 37 72468234713004480 :=
  advance 35 _ 72468234713004480 row36
    (combine (combine pow2E17 (combine pow3E3 pow5E5 rfl) rfl) (combine pow17E1 (combine pow19E2 pow257E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E9 : sigma 1 19683 = 29524 := pp 3 9 _ prime3 rfl
private lemma row38 : Row 38 342041941974712320 :=
  advance 36 _ 342041941974712320 row37
    (combine (combine (combine pow2E6 pow3E9 rfl) (combine pow5E1 pow7E2 rfl) rfl) (combine (combine pow19E1 pow31E1 rfl) (combine pow43E1 (combine pow73E1 pow127E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E20 : sigma 1 1048576 = 2097151 := pp 2 20 _ prime2 rfl
private lemma pow11E3 : sigma 1 1331 = 1464 := pp 11 3 _ prime11 rfl
private lemma row39 : Row 39 1444377227860869120 :=
  advance 37 _ 1444377227860869120 row38
    (combine (combine (combine pow2E20 pow3E2 rfl) (combine pow5E1 pow11E3 rfl) rfl) (combine (combine pow19E1 pow37E1 rfl) (combine pow61E1 pow127E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime337 : Nat.Prime 337 := by norm_num
private lemma pow337E1 : sigma 1 337 = 338 := pp 337 1 _ prime337 rfl
private lemma row40 : Row 40 7002758207589580800 :=
  advance 38 _ 7002758207589580800 row39
    (combine (combine (combine pow2E15 pow3E2 rfl) (combine pow5E1 (combine pow7E2 pow13E1 rfl) rfl) rfl) (combine (combine pow19E1 pow31E1 rfl) (combine pow61E1 (combine pow127E1 pow337E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E18 : sigma 1 262144 = 524287 := pp 2 18 _ prime2 rfl
private lemma pow13E3 : sigma 1 2197 = 2380 := pp 13 3 _ prime13 rfl
private lemma row41 : Row 41 36790009800671232000 :=
  advance 39 _ 36790009800671232000 row40
    (combine (combine (combine pow2E18 pow3E3 rfl) (combine pow5E2 pow7E1 rfl) rfl) (combine (combine pow13E3 pow17E1 rfl) (combine pow19E1 (combine pow31E1 pow257E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow5E3 : sigma 1 125 = 156 := pp 5 3 _ prime5 rfl
private lemma prime524287 : Nat.Prime 524287 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime7 (consP prime19 (consP prime73 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow524287E1 : sigma 1 524287 = 524288 := pp 524287 1 _ prime524287 rfl
private lemma row42 : Row 42 173883318298025656320 :=
  advance 40 _ 173883318298025656320 row41
    (combine (combine (combine pow2E17 pow3E3 rfl) (combine pow5E3 pow7E1 rfl) rfl) (combine (combine pow17E1 pow31E1 rfl) (combine pow43E1 pow524287E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E35 : sigma 1 34359738368 = 68719476735 := pp 2 35 _ prime2 rfl
private lemma pow3E6 : sigma 1 729 = 1093 := pp 3 6 _ prime3 rfl
private lemma row43 : Row 43 896421450722961945600 :=
  advance 41 _ 896421450722961945600 row42
    (combine (combine (combine pow2E35 pow3E6 rfl) (combine pow5E1 pow7E1 rfl) rfl) (combine (combine pow11E1 pow13E1 rfl) (combine pow19E1 pow73E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow37E2 : sigma 1 1369 = 1407 := pp 37 2 _ prime37 rfl
private lemma prime109 : Nat.Prime 109 := by norm_num
private lemma pow109E1 : sigma 1 109 = 110 := pp 109 1 _ prime109 rfl
private lemma prime1093 : Nat.Prime 1093 := by norm_num
private lemma pow1093E1 : sigma 1 1093 = 1094 := pp 1093 1 _ prime1093 rfl
private lemma row44 : Row 44 4619017753421360889600 :=
  advance 42 _ 4619017753421360889600 row43
    (combine (combine (combine pow2E10 pow3E5 rfl) (combine pow5E2 (combine pow7E2 pow13E1 rfl) rfl) rfl) (combine (combine pow19E1 pow37E2 rfl) (combine pow73E1 (combine pow109E1 pow1093E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E8 : sigma 1 256 = 511 := pp 2 8 _ prime2 rfl
private lemma pow7E3 : sigma 1 343 = 400 := pp 7 3 _ prime7 rfl
private lemma prime67 : Nat.Prime 67 := by norm_num
private lemma pow67E1 : sigma 1 67 = 68 := pp 67 1 _ prime67 rfl
private lemma prime547 : Nat.Prime 547 := by norm_num
private lemma pow547E1 : sigma 1 547 = 548 := pp 547 1 _ prime547 rfl
private lemma row45 : Row 45 27089563815829831680000 :=
  advance 43 _ 27089563815829831680000 row44
    (combine (combine (combine pow2E8 (combine pow3E2 pow5E2 rfl) rfl) (combine pow7E3 (combine pow11E1 pow13E1 rfl) rfl) rfl) (combine (combine pow19E1 (combine pow23E1 pow31E1 rfl) rfl) (combine (combine pow37E1 pow67E1 rfl) (combine pow89E1 pow547E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E23 : sigma 1 8388608 = 16777215 := pp 2 23 _ prime2 rfl
private lemma pow5E4 : sigma 1 625 = 781 := pp 5 4 _ prime5 rfl
private lemma prime137 : Nat.Prime 137 := by norm_num
private lemma pow137E1 : sigma 1 137 = 138 := pp 137 1 _ prime137 rfl
private lemma row46 : Row 46 148840955999138359756800 :=
  advance 44 _ 148840955999138359756800 row45
    (combine (combine (combine pow2E23 pow3E4 rfl) (combine pow5E4 (combine pow7E2 pow13E1 rfl) rfl) rfl) (combine (combine pow17E1 pow19E1 rfl) (combine pow31E1 (combine pow73E1 pow137E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime71 : Nat.Prime 71 := by norm_num
private lemma pow71E1 : sigma 1 71 = 72 := pp 71 1 _ prime71 rfl
private lemma prime241 : Nat.Prime 241 := by norm_num
private lemma pow241E1 : sigma 1 241 = 242 := pp 241 1 _ prime241 rfl
private lemma row47 : Row 47 927309974960411371929600 :=
  advance 45 _ 927309974960411371929600 row46
    (combine (combine (combine pow2E11 (combine pow3E6 pow5E2 rfl) rfl) (combine pow7E2 (combine pow11E3 pow13E1 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E1 pow23E1 rfl) rfl) (combine pow37E1 (combine pow71E1 pow241E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma row48 : Row 48 5264397716401773631503360 :=
  advance 46 _ 5264397716401773631503360 row47
    (combine (combine (combine pow2E15 pow3E9 rfl) (combine pow5E2 (combine pow7E2 pow11E2 rfl) rfl) rfl) (combine (combine pow13E1 pow19E2 rfl) (combine pow31E1 (combine pow61E1 pow1093E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow31E2 : sigma 1 961 = 993 := pp 31 2 _ prime31 rfl
private lemma row49 : Row 49 28457990750621290833838080 :=
  advance 47 _ 28457990750621290833838080 row48
    (combine (combine (combine pow2E10 (combine pow3E3 pow5E1 rfl) rfl) (combine pow7E2 (combine pow11E2 pow17E1 rfl) rfl) rfl) (combine (combine pow19E2 (combine pow31E2 pow61E1 rfl) rfl) (combine pow127E1 (combine pow257E1 pow547E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E16 : sigma 1 65536 = 131071 := pp 2 16 _ prime2 rfl
private lemma pow3E7 : sigma 1 2187 = 3280 := pp 3 7 _ prime3 rfl
private lemma prime331 : Nat.Prime 331 := by norm_num
private lemma pow331E1 : sigma 1 331 = 332 := pp 331 1 _ prime331 rfl
private lemma row50 : Row 50 140226539068438456408473600 :=
  advance 48 _ 140226539068438456408473600 row49
    (combine (combine (combine pow2E16 (combine pow3E7 pow5E1 rfl) rfl) (combine pow7E1 (combine pow19E2 pow23E1 rfl) rfl) rfl) (combine (combine pow31E1 (combine pow43E1 pow89E1 rfl) rfl) (combine pow127E1 (combine pow137E1 pow331E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E29 : sigma 1 536870912 = 1073741823 := pp 2 29 _ prime2 rfl
private lemma prime41 : Nat.Prime 41 := by norm_num
private lemma pow41E1 : sigma 1 41 = 42 := pp 41 1 _ prime41 rfl
private lemma prime83 : Nat.Prime 83 := by norm_num
private lemma pow83E1 : sigma 1 83 = 84 := pp 83 1 _ prime83 rfl
private lemma prime131071 : Nat.Prime 131071 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime17 (consP prime257 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow131071E1 : sigma 1 131071 = 131072 := pp 131071 1 _ prime131071 rfl
private lemma row51 : Row 51 620187038393672916812169216 :=
  advance 49 _ 620187038393672916812169216 row50
    (combine (combine (combine pow2E29 pow3E6 rfl) (combine pow5E2 pow11E1 rfl) rfl) (combine (combine pow23E1 pow41E1 rfl) (combine pow83E1 (combine pow127E1 pow131071E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E32 : sigma 1 4294967296 = 8589934591 := pp 2 32 _ prime2 rfl
private lemma row52 : Row 52 2470583282159478175125811200 :=
  advance 50 _ 2470583282159478175125811200 row51
    (combine (combine (combine pow2E32 pow3E6 rfl) (combine pow7E3 pow11E1 rfl) rfl) (combine (combine pow31E2 pow151E1 rfl) (combine pow331E1 pow1093E1 rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime293 : Nat.Prime 293 := by norm_num
private lemma prime599479 : Nat.Prime 599479 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime11 (consP prime31 (consP prime293 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow599479E1 : sigma 1 599479 = 599480 := pp 599479 1 _ prime599479 rfl
private lemma row53 : Row 53 11434196588075449052626944000 :=
  advance 51 _ 11434196588075449052626944000 row52
    (combine (combine (combine pow2E12 (combine pow3E2 pow5E2 rfl) rfl) (combine pow7E1 (combine pow19E1 pow23E1 rfl) rfl) rfl) (combine (combine pow83E1 (combine pow89E1 pow331E1 rfl) rfl) (combine pow547E1 (combine pow1093E1 pow599479E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E19 : sigma 1 524288 = 1048575 := pp 2 19 _ prime2 rfl
private lemma prime107 : Nat.Prime 107 := by norm_num
private lemma prime2141 : Nat.Prime 2141 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime107 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow2141E1 : sigma 1 2141 = 2142 := pp 2141 1 _ prime2141 rfl
private lemma row54 : Row 54 56339200347716343581953228800 :=
  advance 52 _ 56339200347716343581953228800 row53
    (combine (combine (combine pow2E19 pow3E4 rfl) (combine pow5E3 (combine pow7E2 pow13E1 rfl) rfl) rfl) (combine (combine pow31E1 (combine pow83E1 pow137E1 rfl) rfl) (combine pow547E1 (combine pow2141E1 pow8191E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E27 : sigma 1 134217728 = 268435455 := pp 2 27 _ prime2 rfl
private lemma row55 : Row 55 358588713274593157369036800000 :=
  advance 53 _ 358588713274593157369036800000 row54
    (combine (combine (combine pow2E27 (combine pow3E7 pow5E2 rfl) rfl) (combine pow7E3 (combine pow11E3 pow13E1 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E1 pow23E1 rfl) rfl) (combine pow31E1 (combine pow41E1 pow137E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E25 : sigma 1 33554432 = 67108863 := pp 2 25 _ prime2 rfl
private lemma prime29 : Nat.Prime 29 := by norm_num
private lemma pow29E1 : sigma 1 29 = 30 := pp 29 1 _ prime29 rfl
private lemma prime113 : Nat.Prime 113 := by norm_num
private lemma pow113E1 : sigma 1 113 = 114 := pp 113 1 _ prime113 rfl
private lemma row56 : Row 56 1887781697768354907442013798400 :=
  advance 54 _ 1887781697768354907442013798400 row55
    (combine (combine (combine pow2E25 (combine pow3E7 pow5E5 rfl) rfl) (combine pow7E2 (combine pow23E1 pow29E1 rfl) rfl) rfl) (combine (combine pow31E1 (combine pow41E1 pow43E1 rfl) rfl) (combine pow61E1 (combine pow113E1 pow127E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E8 : sigma 1 6561 = 9841 := pp 3 8 _ prime3 rfl
private lemma prime2731 : Nat.Prime 2731 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime7 (consP prime13 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow2731E1 : sigma 1 2731 = 2732 := pp 2731 1 _ prime2731 rfl
private lemma row57 : Row 57 9960039488310592183932821962752 :=
  advance 55 _ 9960039488310592183932821962752 row56
    (combine (combine (combine pow2E26 pow3E8 rfl) (combine pow5E2 (combine pow7E2 pow11E1 rfl) rfl) rfl) (combine (combine pow19E2 pow31E2 rfl) (combine pow41E1 (combine pow2731E1 pow8191E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime683 : Nat.Prime 683 := by norm_num
private lemma pow683E1 : sigma 1 683 = 684 := pp 683 1 _ prime683 rfl
private lemma prime757 : Nat.Prime 757 := by norm_num
private lemma pow757E1 : sigma 1 757 = 758 := pp 757 1 _ prime757 rfl
private lemma row58 : Row 58 41739673897808997963456671907840 :=
  advance 56 _ 41739673897808997963456671907840 row57
    (combine (combine (combine pow2E18 (combine pow3E5 pow7E2 rfl) rfl) (combine pow13E1 (combine pow19E1 pow31E1 rfl) rfl) rfl) (combine (combine pow73E1 (combine pow127E1 pow331E1 rfl) rfl) (combine pow683E1 (combine pow757E1 pow262657E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E24 : sigma 1 16777216 = 33554431 := pp 2 24 _ prime2 rfl
private lemma prime379 : Nat.Prime 379 := by norm_num
private lemma pow379E1 : sigma 1 379 = 380 := pp 379 1 _ prime379 rfl
private lemma row59 : Row 59 223095575417283665194037280768000 :=
  advance 57 _ 223095575417283665194037280768000 row58
    (combine (combine (combine pow2E24 (combine pow3E3 pow5E1 rfl) rfl) (combine pow7E2 (combine pow11E1 pow13E1 rfl) rfl) rfl) (combine (combine pow19E2 (combine pow37E1 pow83E1 rfl) rfl) (combine pow379E1 (combine pow11939E1 pow524287E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E33 : sigma 1 8589934592 = 17179869183 := pp 2 33 _ prime2 rfl
private lemma pow19E3 : sigma 1 6859 = 7240 := pp 19 3 _ prime19 rfl
private lemma prime601 : Nat.Prime 601 := by norm_num
private lemma pow601E1 : sigma 1 601 = 602 := pp 601 1 _ prime601 rfl
private lemma prime1801 : Nat.Prime 1801 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime5 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow1801E1 : sigma 1 1801 = 1802 := pp 1801 1 _ prime1801 rfl
private lemma row60 : Row 60 1074284367835781886158987329536000 :=
  advance 58 _ 1074284367835781886158987329536000 row59
    (combine (combine (combine pow2E33 pow3E6 rfl) (combine pow5E3 (combine pow7E2 pow19E3 rfl) rfl) rfl) (combine (combine pow31E1 pow127E1 rfl) (combine pow199E1 (combine pow601E1 pow1801E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E22 : sigma 1 4194304 = 8388607 := pp 2 22 _ prime2 rfl
private lemma prime53 : Nat.Prime 53 := by norm_num
private lemma pow53E1 : sigma 1 53 = 54 := pp 53 1 _ prime53 rfl
private lemma prime181 : Nat.Prime 181 := by norm_num
private lemma pow181E1 : sigma 1 181 = 182 := pp 181 1 _ prime181 rfl
private lemma prime43691 : Nat.Prime 43691 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime17 (consP prime257 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow43691E1 : sigma 1 43691 = 43692 := pp 43691 1 _ prime43691 rfl
private lemma row61 : Row 61 5717971141888917677221923205939200 :=
  advance 59 _ 5717971141888917677221923205939200 row60
    (combine (combine (combine pow2E22 (combine pow3E3 pow5E3 rfl) rfl) (combine pow7E1 (combine pow13E1 pow17E1 rfl) rfl) rfl) (combine (combine pow19E1 (combine pow43E1 pow53E1 rfl) rfl) (combine (combine pow181E1 pow1093E1 rfl) (combine pow43691E1 pow131071E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E36 : sigma 1 68719476736 = 137438953471 := pp 2 36 _ prime2 rfl
private lemma pow47E1 : sigma 1 47 = 48 := pp 47 1 _ prime47 rfl
private lemma prime97 : Nat.Prime 97 := by norm_num
private lemma prime178481 : Nat.Prime 178481 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime23 (consP prime97 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow178481E1 : sigma 1 178481 = 178482 := pp 178481 1 _ prime178481 rfl
private lemma row62 : Row 62 30218803655494600092441428173578240 :=
  advance 60 _ 30218803655494600092441428173578240 row61
    (combine (combine (combine pow2E36 pow3E7 rfl) (combine pow5E2 (combine pow7E2 pow11E2 rfl) rfl) rfl) (combine (combine pow13E2 pow47E1 rfl) (combine pow331E1 (combine pow547E1 pow178481E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime197 : Nat.Prime 197 := by norm_num
private lemma pow197E1 : sigma 1 197 = 198 := pp 197 1 _ prime197 rfl
private lemma prime223 : Nat.Prime 223 := by norm_num
private lemma pow223E1 : sigma 1 223 = 224 := pp 223 1 _ prime223 rfl
private lemma prime167 : Nat.Prime 167 := by norm_num
private lemma prime1039 : Nat.Prime 1039 := by norm_num
private lemma prime616318177 : Nat.Prime 616318177 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime37 (consP prime167 (consP prime1039 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow616318177E1 : sigma 1 616318177 = 616318178 := pp 616318177 1 _ prime616318177 rfl
private lemma row63 : Row 63 145497696961905671344186454974660608 :=
  advance 61 _ 145497696961905671344186454974660608 row62
    (combine (combine (combine pow2E13 (combine pow3E4 pow5E1 rfl) rfl) (combine (combine pow7E1 pow19E2 rfl) (combine pow31E1 pow41E1 rfl) rfl) rfl) (combine (combine pow61E1 (combine pow83E1 pow137E1 rfl) rfl) (combine (combine pow151E1 pow197E1 rfl) (combine pow223E1 pow616318177E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow7E6 : sigma 1 117649 = 137257 := pp 7 6 _ prime7 rfl
private lemma pow127E2 : sigma 1 16129 = 16257 := pp 127 2 _ prime127 rfl
private lemma prime21391 : Nat.Prime 21391 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime23 (consP prime31 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime898423 : Nat.Prime 898423 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime21391 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow898423E1 : sigma 1 898423 = 898424 := pp 898423 1 _ prime898423 rfl
private lemma row64 : Row 64 654983458925796005789166262737960960 :=
  advance 62 _ 654983458925796005789166262737960960 row63
    (combine (combine (combine pow2E24 pow3E8 rfl) (combine pow7E6 (combine pow11E3 pow19E1 rfl) rfl) rfl) (combine (combine pow23E1 pow31E1 rfl) (combine pow43E1 (combine pow127E2 pow898423E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime4733 : Nat.Prime 4733 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7 (consP prime13 (consP prime13 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow4733E1 : sigma 1 4733 = 4734 := pp 4733 1 _ prime4733 rfl
private lemma prime5419 : Nat.Prime 5419 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime7 (consP prime43 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow5419E1 : sigma 1 5419 = 5420 := pp 5419 1 _ prime5419 rfl
private lemma prime367 : Nat.Prime 367 := by norm_num
private lemma prime112303 : Nat.Prime 112303 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime17 (consP prime367 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow112303E1 : sigma 1 112303 = 112304 := pp 112303 1 _ prime112303 rfl
private lemma row65 : Row 65 2981232066934472235126534136922112000 :=
  advance 63 _ 2981232066934472235126534136922112000 row64
    (combine (combine (combine pow2E18 (combine pow3E3 pow5E1 rfl) rfl) (combine (combine pow11E1 pow13E1 rfl) (combine pow29E1 pow31E1 rfl) rfl) rfl) (combine (combine pow61E1 (combine pow601E1 pow757E1 rfl) rfl) (combine (combine pow1801E1 pow4733E1 rfl) (combine pow5419E1 pow112303E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime263 : Nat.Prime 263 := by norm_num
private lemma pow263E1 : sigma 1 263 = 264 := pp 263 1 _ prime263 rfl
private lemma prime271 : Nat.Prime 271 := by norm_num
private lemma pow271E1 : sigma 1 271 = 272 := pp 271 1 _ prime271 rfl
private lemma prime7019 : Nat.Prime 7019 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime11 (consP prime11 (consP prime29 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow7019E1 : sigma 1 7019 = 7020 := pp 7019 1 _ prime7019 rfl
private lemma row66 : Row 66 14927362976515768644164617640293171200 :=
  advance 64 _ 14927362976515768644164617640293171200 row65
    (combine (combine (combine pow2E24 (combine pow3E5 pow5E3 rfl) rfl) (combine pow7E2 (combine pow17E1 pow31E1 rfl) rfl) rfl) (combine (combine pow43E1 (combine pow53E1 pow263E1 rfl) rfl) (combine (combine pow271E1 pow379E1 rfl) (combine pow7019E1 pow524287E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E43 : sigma 1 8796093022208 = 17592186044415 := pp 2 43 _ prime2 rfl
private lemma pow3E11 : sigma 1 177147 = 265720 := pp 3 11 _ prime3 rfl
private lemma row67 : Row 67 87362100769992798170270138100424704000 :=
  advance 65 _ 87362100769992798170270138100424704000 row66
    (combine (combine (combine pow2E43 pow3E11 rfl) (combine pow5E2 (combine pow7E1 pow11E2 rfl) rfl) rfl) (combine (combine pow13E3 (combine pow17E1 pow19E2 rfl) rfl) (combine pow31E1 (combine pow601E1 pow1801E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow7E4 : sigma 1 2401 = 2801 := pp 7 4 _ prime7 rfl
private lemma pow17E2 : sigma 1 289 = 307 := pp 17 2 _ prime17 rfl
private lemma prime397 : Nat.Prime 397 := by norm_num
private lemma pow397E1 : sigma 1 397 = 398 := pp 397 1 _ prime397 rfl
private lemma prime2113 : Nat.Prime 2113 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime11 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma pow2113E1 : sigma 1 2113 = 2114 := pp 2113 1 _ prime2113 rfl
private lemma row68 : Row 68 533288365647440791984502634053841715200 :=
  advance 66 _ 533288365647440791984502634053841715200 row67
    (combine (combine (combine (combine pow2E16 pow3E4 rfl) (combine pow5E3 pow7E4 rfl) rfl) (combine (combine pow13E1 pow17E2 rfl) (combine pow19E1 pow23E1 rfl) rfl) rfl) (combine (combine (combine pow31E1 pow43E1 rfl) (combine pow53E1 pow73E1 rfl) rfl) (combine (combine pow89E1 pow127E1 rfl) (combine pow397E1 (combine pow683E1 pow2113E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime307 : Nat.Prime 307 := by norm_num
private lemma pow307E1 : sigma 1 307 = 308 := pp 307 1 _ prime307 rfl
private lemma prime2801 : Nat.Prime 2801 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime5 (consP prime7 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow2801E1 : sigma 1 2801 = 2802 := pp 2801 1 _ prime2801 rfl
private lemma row69 : Row 69 3000521048768159005141961960809562112000 :=
  advance 67 _ 3000521048768159005141961960809562112000 row68
    (combine (combine (combine pow2E29 (combine pow3E9 pow5E2 rfl) rfl) (combine pow7E2 (combine pow11E3 pow13E1 rfl) rfl) rfl) (combine (combine pow19E1 (combine pow37E1 pow151E1 rfl) rfl) (combine (combine pow199E1 pow307E1 rfl) (combine pow2801E1 pow131071E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow61E2 : sigma 1 3721 = 3783 := pp 61 2 _ prime61 rfl
private lemma prime467 : Nat.Prime 467 := by norm_num
private lemma pow467E1 : sigma 1 467 = 468 := pp 467 1 _ prime467 rfl
private lemma row70 : Row 70 16146493686041859136565055130020249600000 :=
  advance 68 _ 16146493686041859136565055130020249600000 row69
    (combine (combine (combine pow2E35 pow3E5 rfl) (combine pow5E3 (combine pow7E3 pow11E4 rfl) rfl) rfl) (combine (combine pow19E3 (combine pow31E2 pow61E2 rfl) rfl) (combine pow151E1 (combine pow331E1 pow467E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow13E5 : sigma 1 371293 = 402234 := pp 13 5 _ prime13 rfl
private lemma pow97E1 : sigma 1 97 = 98 := pp 97 1 _ prime97 rfl
private lemma row71 : Row 71 87270515279767364704934542806006024376320 :=
  advance 69 _ 87270515279767364704934542806006024376320 row70
    (combine (combine (combine pow2E18 (combine pow3E8 pow5E5 rfl) rfl) (combine (combine pow7E2 pow13E5 rfl) (combine pow19E2 pow37E1 rfl) rfl) rfl) (combine (combine pow73E1 (combine pow83E1 pow97E1 rfl) rfl) (combine (combine pow109E1 pow181E1 rfl) (combine pow331E1 pow3221E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime157 : Nat.Prime 157 := by norm_num
private lemma pow157E1 : sigma 1 157 = 158 := pp 157 1 _ prime157 rfl
private lemma row72 : Row 72 508864855287794636493460669492467786055680 :=
  advance 70 _ 508864855287794636493460669492467786055680 row71
    (combine (combine (combine (combine pow2E12 pow3E8 rfl) (combine pow5E1 pow7E6 rfl) rfl) (combine (combine pow11E1 pow13E2 rfl) (combine pow19E2 pow31E1 rfl) rfl) rfl) (combine (combine (combine pow37E1 pow61E1 rfl) (combine pow83E1 pow127E1 rfl) rfl) (combine (combine pow157E1 pow179E1 rfl) (combine pow757E1 pow524287E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E42 : sigma 1 4398046511104 = 8796093022207 := pp 2 42 _ prime2 rfl
private lemma prime79 : Nat.Prime 79 := by norm_num
private lemma pow79E1 : sigma 1 79 = 80 := pp 79 1 _ prime79 rfl
private lemma row73 : Row 73 2639956705519812910036742182202140262400000 :=
  advance 71 _ 2639956705519812910036742182202140262400000 row72
    (combine (combine (combine pow2E42 (combine pow3E7 pow5E1 rfl) rfl) (combine (combine pow7E1 pow13E1 rfl) (combine pow19E1 pow29E1 rfl) rfl) rfl) (combine (combine (combine pow31E1 pow61E1 rfl) (combine pow79E1 pow127E1 rfl) rfl) (combine (combine pow379E1 pow757E1 rfl) (combine pow4733E1 pow8191E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E46 : sigma 1 70368744177664 = 140737488355327 := pp 2 46 _ prime2 rfl
private lemma prime431 : Nat.Prime 431 := by norm_num
private lemma pow431E1 : sigma 1 431 = 432 := pp 431 1 _ prime431 rfl
private lemma prime9719 : Nat.Prime 9719 := by
  exact certify _ 17 _ (by decide) (by decide) (consP prime2 (consP prime43 (consP prime113 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow9719E1 : sigma 1 9719 = 9720 := pp 9719 1 _ prime9719 rfl
private lemma prime2713 : Nat.Prime 2713 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime113 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime2099863 : Nat.Prime 2099863 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime43 (consP prime2713 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow2099863E1 : sigma 1 2099863 = 2099864 := pp 2099863 1 _ prime2099863 rfl
private lemma row74 : Row 74 12652471279727890041827850361324160679936000 :=
  advance 72 _ 12652471279727890041827850361324160679936000 row73
    (combine (combine (combine pow2E46 (combine pow3E4 pow5E5 rfl) rfl) (combine pow7E1 (combine pow19E1 pow31E1 rfl) rfl) rfl) (combine (combine pow41E1 (combine pow263E1 pow379E1 rfl) rfl) (combine pow431E1 (combine pow9719E1 pow2099863E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E12 : sigma 1 531441 = 797161 := pp 3 12 _ prime3 rfl
private lemma prime2351 : Nat.Prime 2351 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime47 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow2351E1 : sigma 1 2351 = 2352 := pp 2351 1 _ prime2351 rfl
private lemma prime4513 : Nat.Prime 4513 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime47 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow4513E1 : sigma 1 4513 = 4514 := pp 4513 1 _ prime4513 rfl
private lemma prime569 : Nat.Prime 569 := by norm_num
private lemma prime13264529 : Nat.Prime 13264529 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime31 (consP prime47 (consP prime569 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow13264529E1 : sigma 1 13264529 = 13264530 := pp 13264529 1 _ prime13264529 rfl
private lemma row75 : Row 75 72352738303745902997511287537125484396544000 :=
  advance 73 _ 72352738303745902997511287537125484396544000 row74
    (combine (combine (combine pow2E27 (combine pow3E12 pow5E3 rfl) rfl) (combine pow7E2 (combine pow11E3 pow13E1 rfl) rfl) rfl) (combine (combine pow19E1 (combine pow31E1 pow61E1 rfl) rfl) (combine (combine pow331E1 pow2351E1 rfl) (combine pow4513E1 pow13264529E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime239 : Nat.Prime 239 := by norm_num
private lemma prime442151 : Nat.Prime 442151 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime37 (consP prime239 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow442151E1 : sigma 1 442151 = 442152 := pp 442151 1 _ prime442151 rfl
private lemma prime797161 : Nat.Prime 797161 := by
  exact certify _ 17 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime7 (consP prime13 (consP prime73 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma pow797161E1 : sigma 1 797161 = 797162 := pp 797161 1 _ prime797161 rfl
private lemma row76 : Row 76 420251011932668752543630428132061363568640000 :=
  advance 74 _ 420251011932668752543630428132061363568640000 row75
    (combine (combine (combine (combine pow2E22 pow3E6 rfl) (combine pow5E3 pow7E3 rfl) rfl) (combine (combine pow13E1 pow19E1 rfl) (combine pow29E1 pow31E1 rfl) rfl) rfl) (combine (combine (combine pow37E1 pow43E1 rfl) (combine pow61E2 pow83E1 rfl) rfl) (combine (combine pow113E1 pow127E1 rfl) (combine pow442151E1 pow797161E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime398581 : Nat.Prime 398581 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime7 (consP prime13 (consP prime73 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow398581E1 : sigma 1 398581 = 398582 := pp 398581 1 _ prime398581 rfl
private lemma row77 : Row 77 2489790363748389070501506295959724645366087680 :=
  advance 75 _ 2489790363748389070501506295959724645366087680 row76
    (combine (combine (combine pow2E32 (combine pow3E8 pow5E4 rfl) rfl) (combine (combine pow7E2 pow11E1 rfl) (combine pow13E2 pow19E2 rfl) rfl) rfl) (combine (combine pow23E1 (combine pow47E1 pow89E1 rfl) rfl) (combine (combine pow97E1 pow1093E1 rfl) (combine pow178481E1 pow398581E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime617 : Nat.Prime 617 := by norm_num
private lemma pow617E1 : sigma 1 617 = 618 := pp 617 1 _ prime617 rfl
private lemma row78 : Row 78 15291127332604948140115505283113479317749760000 :=
  advance 76 _ 15291127332604948140115505283113479317749760000 row77
    (combine (combine (combine (combine pow2E14 pow3E9 rfl) (combine pow5E1 pow7E3 rfl) rfl) (combine (combine pow11E1 pow13E1 rfl) (combine pow17E1 (combine pow19E2 pow23E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow61E1 pow71E1 rfl) (combine pow89E1 (combine pow127E1 pow151E1 rfl) rfl) rfl) (combine (combine pow197E1 pow547E1 rfl) (combine pow617E1 (combine pow757E1 pow599479E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E37 : sigma 1 137438953472 = 274877906943 := pp 2 37 _ prime2 rfl
private lemma pow3E13 : sigma 1 1594323 = 2391484 := pp 3 13 _ prime3 rfl
private lemma prime103 : Nat.Prime 103 := by norm_num
private lemma pow103E1 : sigma 1 103 = 104 := pp 103 1 _ prime103 rfl
private lemma row79 : Row 79 84139397307678466172597773508608713534996480000 :=
  advance 77 _ 84139397307678466172597773508608713534996480000 row78
    (combine (combine (combine pow2E37 (combine pow3E13 pow5E4 rfl) rfl) (combine (combine pow7E3 pow11E3 rfl) (combine pow19E1 pow31E2 rfl) rfl) rfl) (combine (combine pow61E1 (combine pow103E1 pow127E1 rfl) rfl) (combine (combine pow137E1 pow151E1 rfl) (combine pow379E1 pow2141E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime174763 : Nat.Prime 174763 := by
  exact certify _ 17 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime7 (consP prime19 (consP prime73 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow174763E1 : sigma 1 174763 = 174764 := pp 174763 1 _ prime174763 rfl
private lemma row80 : Row 80 528215424417692457729575102225280965703754579968 :=
  advance 78 _ 528215424417692457729575102225280965703754579968 row79
    (combine (combine (combine (combine pow2E29 pow3E6 rfl) (combine pow5E4 pow7E1 rfl) rfl) (combine (combine pow11E1 pow13E1 rfl) (combine pow17E1 pow19E2 rfl) rfl) rfl) (combine (combine (combine pow23E1 pow31E1 rfl) (combine pow61E1 pow71E1 rfl) rfl) (combine (combine pow331E1 pow547E1 rfl) (combine pow1093E1 (combine pow174763E1 pow524287E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E45 : sigma 1 35184372088832 = 70368744177663 := pp 2 45 _ prime2 rfl
private lemma row81 : Row 81 2208579608081802748418763130632333284349126377472 :=
  advance 79 _ 2208579608081802748418763130632333284349126377472 row80
    (combine (combine (combine pow2E45 (combine pow3E9 pow7E2 rfl) rfl) (combine (combine pow11E2 pow31E2 rfl) (combine pow71E1 pow83E1 rfl) rfl) rfl) (combine (combine pow127E1 (combine pow137E1 pow151E1 rfl) rfl) (combine (combine pow331E1 pow547E1 rfl) (combine pow1093E1 pow43691E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow331E2 : sigma 1 109561 = 109893 := pp 331 2 _ prime331 rfl
private lemma prime2796203 : Nat.Prime 2796203 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime23 (consP prime89 (consP prime683 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow2796203E1 : sigma 1 2796203 = 2796204 := pp 2796203 1 _ prime2796203 rfl
private lemma row82 : Row 82 9928645776336617913159733324345657875295906037760 :=
  advance 80 _ 9928645776336617913159733324345657875295906037760 row81
    (combine (combine (combine pow2E25 (combine pow3E8 pow7E2 rfl) rfl) (combine (combine pow11E3 pow19E3 rfl) (combine pow23E1 pow47E1 rfl) rfl) rfl) (combine (combine pow61E1 (combine pow83E1 pow137E1 rfl) rfl) (combine (combine pow331E2 pow547E1 rfl) (combine pow178481E1 pow2796203E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E10 : sigma 1 59049 = 88573 := pp 3 10 _ prime3 rfl
private lemma prime5233 : Nat.Prime 5233 := by
  exact certify _ 10 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime109 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow5233E1 : sigma 1 5233 = 5234 := pp 5233 1 _ prime5233 rfl
private lemma row83 : Row 83 54226681556346839699554988262164279656920278630400 :=
  advance 81 _ 54226681556346839699554988262164279656920278630400 row82
    (combine (combine (combine (combine pow2E22 pow3E10 rfl) (combine pow5E1 pow7E2 rfl) rfl) (combine (combine pow13E1 pow19E1 rfl) (combine pow23E1 (combine pow31E1 pow43E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow61E1 pow137E1 rfl) (combine pow151E1 (combine pow181E1 pow197E1 rfl) rfl) rfl) (combine (combine pow757E1 pow2731E1 rfl) (combine pow5233E1 (combine pow5419E1 pow8191E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E40 : sigma 1 1099511627776 = 2199023255551 := pp 2 40 _ prime2 rfl
private lemma pow23E2 : sigma 1 529 = 553 := pp 23 2 _ prime23 rfl
private lemma prime2617 : Nat.Prime 2617 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime109 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow2617E1 : sigma 1 2617 = 2618 := pp 2617 1 _ prime2617 rfl
private lemma prime3851 : Nat.Prime 3851 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime7 (consP prime11 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow3851E1 : sigma 1 3851 = 3852 := pp 3851 1 _ prime3851 rfl
private lemma row84 : Row 84 325661545717837547142147385332869909943490581626880 :=
  advance 82 _ 325661545717837547142147385332869909943490581626880 row83
    (combine (combine (combine (combine pow2E40 pow3E6 rfl) (combine pow5E2 pow7E2 rfl) rfl) (combine (combine pow11E2 pow13E1 rfl) (combine pow19E2 pow23E2 rfl) rfl) rfl) (combine (combine (combine pow31E1 pow47E1 rfl) (combine pow271E1 pow379E1 rfl) rfl) (combine (combine pow683E1 pow2617E1 rfl) (combine pow3851E1 pow178481E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow19E4 : sigma 1 130321 = 137561 := pp 19 4 _ prime19 rfl
private lemma pow107E1 : sigma 1 107 = 108 := pp 107 1 _ prime107 rfl
private lemma prime163 : Nat.Prime 163 := by norm_num
private lemma prime13367 : Nat.Prime 13367 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime41 (consP prime163 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow13367E1 : sigma 1 13367 = 13368 := pp 13367 1 _ prime13367 rfl
private lemma prime59 : Nat.Prime 59 := by norm_num
private lemma prime8501 : Nat.Prime 8501 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime5 (consP prime5 (consP prime17 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime164511353 : Nat.Prime 164511353 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime41 (consP prime59 (consP prime8501 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow164511353E1 : sigma 1 164511353 = 164511354 := pp 164511353 1 _ prime164511353 rfl
private lemma row85 : Row 85 1801650263948452422579467833345091717879097678888960 :=
  advance 83 _ 1801650263948452422579467833345091717879097678888960 row84
    (combine (combine (combine (combine pow2E22 pow3E8 rfl) (combine pow5E1 pow7E4 rfl) rfl) (combine (combine pow11E1 pow17E2 rfl) (combine pow19E4 pow31E1 rfl) rfl) rfl) (combine (combine (combine pow79E1 pow107E1 rfl) (combine pow127E1 pow151E1 rfl) rfl) (combine (combine pow197E1 pow1093E1 rfl) (combine pow13367E1 pow164511353E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E30 : sigma 1 1073741824 = 2147483647 := pp 2 30 _ prime2 rfl
private lemma prime557 : Nat.Prime 557 := by norm_num
private lemma pow557E1 : sigma 1 557 = 558 := pp 557 1 _ prime557 rfl
private lemma prime911 : Nat.Prime 911 := by norm_num
private lemma pow911E1 : sigma 1 911 = 912 := pp 911 1 _ prime911 rfl
private lemma prime15241 : Nat.Prime 15241 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime127 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow15241E1 : sigma 1 15241 = 15242 := pp 15241 1 _ prime15241 rfl
private lemma row86 : Row 86 9552655986069767048527132160342489155925887911198720 :=
  advance 84 _ 9552655986069767048527132160342489155925887911198720 row85
    (combine (combine (combine (combine pow2E30 pow3E9 rfl) (combine pow5E1 pow7E1 rfl) rfl) (combine (combine pow11E1 pow13E1 rfl) (combine pow19E1 (combine pow47E1 pow151E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow257E1 pow307E1 rfl) (combine pow547E1 pow557E1 rfl) rfl) (combine (combine pow757E1 pow911E1 rfl) (combine pow2801E1 (combine pow15241E1 pow178481E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime7621 : Nat.Prime 7621 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime127 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow7621E1 : sigma 1 7621 = 7622 := pp 7621 1 _ prime7621 rfl
private lemma prime2147483647 : Nat.Prime 2147483647 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime7 (consP prime11 (consP prime31 (consP prime151 (consP prime331 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma pow2147483647E1 : sigma 1 2147483647 = 2147483648 := pp 2147483647 1 _ prime2147483647 rfl
private lemma row87 : Row 87 51058456343914168851108525290679674649429320285552640 :=
  advance 85 _ 51058456343914168851108525290679674649429320285552640 row86
    (combine (combine (combine (combine pow2E32 pow3E9 rfl) (combine pow5E1 pow7E2 rfl) rfl) (combine (combine pow11E3 pow19E2 rfl) (combine pow31E1 pow43E1 rfl) rfl) rfl) (combine (combine (combine pow61E1 pow137E1 rfl) (combine pow151E1 pow197E1 rfl) rfl) (combine (combine pow379E1 pow467E1 rfl) (combine pow7621E1 pow2147483647E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E55 : sigma 1 36028797018963968 = 72057594037927935 := pp 2 55 _ prime2 rfl
private lemma row88 : Row 88 304564364064252485567379027836959908458640546201600000 :=
  advance 86 _ 304564364064252485567379027836959908458640546201600000 row87
    (combine (combine (combine pow2E55 (combine pow3E9 pow5E1 rfl) rfl) (combine (combine pow7E1 pow11E4 rfl) (combine pow13E1 pow19E3 rfl) rfl) rfl) (combine (combine (combine pow23E2 pow31E1 rfl) (combine pow37E1 pow61E2 rfl) rfl) (combine (combine pow89E1 pow103E1 rfl) (combine pow127E1 pow599479E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime15790321 : Nat.Prime 15790321 := by
  exact certify _ 19 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime7 (consP prime13 (consP prime241 nilP)))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow15790321E1 : sigma 1 15790321 = 15790322 := pp 15790321 1 _ prime15790321 rfl
private lemma row89 : Row 89 1987158881153433378306208618424925580004505000345600000 :=
  advance 87 _ 1987158881153433378306208618424925580004505000345600000 row88
    (combine (combine (combine (combine pow2E30 pow3E5 rfl) (combine pow5E5 pow7E3 rfl) rfl) (combine (combine pow11E2 pow13E2 rfl) (combine pow17E1 (combine pow19E1 pow29E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow43E1 pow61E1 rfl) (combine pow79E1 (combine pow97E1 pow113E1 rfl) rfl) rfl) (combine (combine pow127E1 pow181E1 rfl) (combine pow2141E1 (combine pow3221E1 pow15790321E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E31 : sigma 1 2147483648 = 4294967295 := pp 2 31 _ prime2 rfl
private lemma pow7E7 : sigma 1 823543 = 960800 := pp 7 7 _ prime7 rfl
private lemma prime1361 : Nat.Prime 1361 := by norm_num
private lemma pow1361E1 : sigma 1 1361 = 1362 := pp 1361 1 _ prime1361 rfl
private lemma prime5801 : Nat.Prime 5801 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime5 (consP prime29 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow5801E1 : sigma 1 5801 = 5802 := pp 5801 1 _ prime5801 rfl
private lemma row90 : Row 90 12130460710959442020722129881508818065379456293273600000 :=
  advance 88 _ 12130460710959442020722129881508818065379456293273600000 row89
    (combine (combine (combine pow2E31 (combine pow3E11 pow5E5 rfl) rfl) (combine (combine pow7E7 pow11E1 rfl) (combine pow13E2 pow17E1 rfl) rfl) rfl) (combine (combine pow19E2 (combine pow31E2 pow61E1 rfl) rfl) (combine (combine pow179E1 pow1361E1 rfl) (combine pow5801E1 pow2147483647E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E48 : sigma 1 281474976710656 = 562949953421311 := pp 2 48 _ prime2 rfl
private lemma prime227 : Nat.Prime 227 := by norm_num
private lemma pow227E1 : sigma 1 227 = 228 := pp 227 1 _ prime227 rfl
private lemma prime967 : Nat.Prime 967 := by norm_num
private lemma pow967E1 : sigma 1 967 = 968 := pp 967 1 _ prime967 rfl
private lemma prime1201 : Nat.Prime 1201 := by norm_num
private lemma pow1201E1 : sigma 1 1201 = 1202 := pp 1201 1 _ prime1201 rfl
private lemma prime65537 : Nat.Prime 65537 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 nilP)))))))))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow65537E1 : sigma 1 65537 = 65538 := pp 65537 1 _ prime65537 rfl
private lemma row91 : Row 91 65598389261614386312310725493251236088658686511329312768 :=
  advance 89 _ 65598389261614386312310725493251236088658686511329312768 row90
    (combine (combine (combine (combine pow2E48 pow3E13 rfl) (combine pow5E5 pow7E2 rfl) rfl) (combine (combine pow13E1 pow17E1 rfl) (combine pow31E2 pow61E1 rfl) rfl) rfl) (combine (combine (combine pow73E1 pow127E1 rfl) (combine pow227E1 pow257E1 rfl) rfl) (combine (combine pow331E1 pow967E1 rfl) (combine pow1201E1 pow65537E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime4432676798593 : Nat.Prime 4432676798593 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime7 (consP prime7 (consP prime43 (consP prime337 (consP prime5419 nilP)))))))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow4432676798593E1 : sigma 1 4432676798593 = 4432676798594 := pp 4432676798593 1 _ prime4432676798593 rfl
private lemma row92 : Row 92 296549629972783196918159691575777898127473165225383952384 :=
  advance 90 _ 296549629972783196918159691575777898127473165225383952384 row91
    (combine (combine (combine pow2E24 (combine pow3E10 pow7E2 rfl) rfl) (combine (combine pow11E3 pow19E2 rfl) (combine pow31E2 pow37E1 rfl) rfl) rfl) (combine (combine (combine pow43E1 pow83E1 rfl) (combine pow127E1 pow331E2 rfl) rfl) (combine (combine pow547E1 pow601E1 rfl) (combine pow1093E1 pow4432676798593E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime10433 : Nat.Prime 10433 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime163 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime125197 : Nat.Prime 125197 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime10433 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime751183 : Nat.Prime 751183 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime125197 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime6296415907 : Nat.Prime 6296415907 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime11 (consP prime127 (consP prime751183 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime100742654513 : Nat.Prime 100742654513 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime6296415907 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime201485309027 : Nat.Prime 201485309027 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime100742654513 nilP)) (by decide +kernel) (by decide +kernel)
private lemma pow201485309027E1 : sigma 1 201485309027 = 201485309028 := pp 201485309027 1 _ prime201485309027 rfl
private lemma row93 : Row 93 1378524269499326056170884910220790647701388238377294233600 :=
  advance 91 _ 1378524269499326056170884910220790647701388238377294233600 row92
    (combine (combine (combine (combine pow2E20 pow3E6 rfl) (combine pow7E3 pow11E2 rfl) rfl) (combine (combine pow19E2 pow23E1 rfl) (combine pow31E1 (combine pow43E1 pow61E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow127E1 pow137E1 rfl) (combine pow331E1 pow547E1 rfl) rfl) (combine (combine pow601E1 pow1801E1 rfl) (combine pow3851E1 (combine pow5233E1 pow201485309027E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E34 : sigma 1 17179869184 = 34359738367 := pp 2 34 _ prime2 rfl
private lemma prime7589 : Nat.Prime 7589 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7 (consP prime271 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow7589E1 : sigma 1 7589 = 7590 := pp 7589 1 _ prime7589 rfl
private lemma prime2212471 : Nat.Prime 2212471 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime13 (consP prime31 (consP prime61 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow2212471E1 : sigma 1 2212471 = 2212472 := pp 2212471 1 _ prime2212471 rfl
private lemma row94 : Row 94 8505149918539964188072411492599715968267449066321451417600 :=
  advance 92 _ 8505149918539964188072411492599715968267449066321451417600 row93
    (combine (combine (combine (combine pow2E34 pow3E6 rfl) (combine pow5E2 (combine pow7E4 pow11E1 rfl) rfl) rfl) (combine (combine pow17E1 pow19E1 rfl) (combine pow23E1 (combine pow31E1 pow43E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow53E1 pow83E1 rfl) (combine pow107E1 (combine pow127E2 pow137E1 rfl) rfl) rfl) (combine (combine pow337E1 pow1093E1 rfl) (combine pow2617E1 (combine pow7589E1 pow2212471E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E28 : sigma 1 268435456 = 536870911 := pp 2 28 _ prime2 rfl
private lemma pow3E14 : sigma 1 4782969 = 7174453 := pp 3 14 _ prime3 rfl
private lemma prime347 : Nat.Prime 347 := by norm_num
private lemma pow347E1 : sigma 1 347 = 348 := pp 347 1 _ prime347 rfl
private lemma prime797 : Nat.Prime 797 := by norm_num
private lemma pow797E1 : sigma 1 797 = 798 := pp 797 1 _ prime797 rfl
private lemma prime439 : Nat.Prime 439 := by norm_num
private lemma prime122921 : Nat.Prime 122921 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime7 (consP prime439 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow122921E1 : sigma 1 122921 = 122922 := pp 122921 1 _ prime122921 rfl
private lemma row95 : Row 95 51624253695179016011312337290220014196573660634742846914560 :=
  advance 93 _ 51624253695179016011312337290220014196573660634742846914560 row94
    (combine (combine (combine (combine pow2E28 pow3E14 rfl) (combine pow5E2 pow7E2 rfl) rfl) (combine (combine pow11E3 pow13E2 rfl) (combine pow17E1 (combine pow23E2 pow31E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow71E1 pow127E1 rfl) (combine pow347E1 pow547E1 rfl) rfl) (combine (combine pow797E1 pow1093E1 rfl) (combine pow2801E1 (combine pow5419E1 pow122921E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime233 : Nat.Prime 233 := by norm_num
private lemma pow233E1 : sigma 1 233 = 234 := pp 233 1 _ prime233 rfl
private lemma prime1103 : Nat.Prime 1103 := by norm_num
private lemma pow1103E1 : sigma 1 1103 = 1104 := pp 1103 1 _ prime1103 rfl
private lemma prime2089 : Nat.Prime 2089 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime29 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow2089E1 : sigma 1 2089 = 2090 := pp 2089 1 _ prime2089 rfl
private lemma prime4561 : Nat.Prime 4561 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime19 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow4561E1 : sigma 1 4561 = 4562 := pp 4561 1 _ prime4561 rfl
private lemma prime6829 : Nat.Prime 6829 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime569 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow6829E1 : sigma 1 6829 = 6830 := pp 6829 1 _ prime6829 rfl
private lemma row96 : Row 96 304134274051190618155251222417679773635636860887635066880000 :=
  advance 94 _ 304134274051190618155251222417679773635636860887635066880000 row95
    (combine (combine (combine (combine pow2E24 pow3E13 rfl) (combine pow5E1 (combine pow7E2 pow11E2 rfl) rfl) rfl) (combine (combine pow13E1 pow19E2 rfl) (combine pow29E1 (combine pow31E1 pow61E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow79E1 pow137E1 rfl) (combine pow233E1 (combine pow271E1 pow331E1 rfl) rfl) rfl) (combine (combine pow467E1 (combine pow547E1 pow1103E1 rfl) rfl) (combine pow2089E1 (combine pow4561E1 pow6829E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime2281 : Nat.Prime 2281 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime19 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow2281E1 : sigma 1 2281 = 2282 := pp 2281 1 _ prime2281 rfl
private lemma row97 : Row 97 1975739524169554718404528181357054812685323604728467161088000 :=
  advance 95 _ 1975739524169554718404528181357054812685323604728467161088000 row96
    (combine (combine (combine (combine pow2E33 pow3E11 rfl) (combine pow5E4 (combine pow7E2 pow11E1 rfl) rfl) rfl) (combine (combine pow13E3 pow17E1 rfl) (combine pow19E3 (combine pow23E2 pow31E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow83E1 pow97E1 rfl) (combine pow127E1 (combine pow137E1 pow547E1 rfl) rfl) rfl) (combine (combine pow601E1 pow683E1 rfl) (combine pow1093E1 (combine pow1801E1 pow2281E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow7E8 : sigma 1 5764801 = 6725601 := pp 7 8 _ prime7 rfl
private lemma pow163E1 : sigma 1 163 = 164 := pp 163 1 _ prime163 rfl
private lemma row98 : Row 98 13142621000243219348057447364301962739083107721445469532979200 :=
  advance 96 _ 13142621000243219348057447364301962739083107721445469532979200 row97
    (combine (combine (combine (combine pow2E35 pow3E9 rfl) (combine pow5E3 (combine pow7E8 pow11E1 rfl) rfl) rfl) (combine (combine pow13E1 pow17E2 rfl) (combine pow19E2 (combine pow23E1 pow43E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow53E1 pow71E1 rfl) (combine pow73E1 (combine pow79E1 pow137E1 rfl) rfl) rfl) (combine (combine pow163E1 pow181E1 rfl) (combine pow547E1 (combine pow43691E1 pow131071E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E16 : sigma 1 43046721 = 64570081 := pp 3 16 _ prime3 rfl
private lemma pow37E3 : sigma 1 50653 = 52060 := pp 37 3 _ prime37 rfl
private lemma prime1063 : Nat.Prime 1063 := by norm_num
private lemma pow1063E1 : sigma 1 1063 = 1064 := pp 1063 1 _ prime1063 rfl
private lemma row99 : Row 99 83757893999165692429867269621393646212998823227380727808000000 :=
  advance 97 _ 83757893999165692429867269621393646212998823227380727808000000 row98
    (combine (combine (combine (combine pow2E46 pow3E16 rfl) (combine pow5E2 pow7E3 rfl) rfl) (combine (combine pow11E4 pow13E3 rfl) (combine pow19E2 (combine pow23E1 pow37E3 rfl) rfl) rfl) rfl) (combine (combine (combine pow41E1 pow61E1 rfl) (combine pow73E1 pow109E1 rfl) rfl) (combine (combine pow127E1 pow137E1 rfl) (combine pow307E1 (combine pow331E1 pow1063E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow5E6 : sigma 1 15625 = 19531 := pp 5 6 _ prime5 rfl
private lemma prime1871 : Nat.Prime 1871 := by
  exact certify _ 14 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime11 (consP prime17 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow1871E1 : sigma 1 1871 = 1872 := pp 1871 1 _ prime1871 rfl
private lemma prime34511 : Nat.Prime 34511 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime7 (consP prime17 (consP prime29 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow34511E1 : sigma 1 34511 = 34512 := pp 34511 1 _ prime34511 rfl
private lemma row100 : Row 100 510747937937326084759783335299414109154274911201036901453660160 :=
  advance 98 _ 510747937937326084759783335299414109154274911201036901453660160 row99
    (combine (combine (combine (combine pow2E30 pow3E4 rfl) (combine pow5E6 pow7E4 rfl) rfl) (combine (combine pow11E2 pow17E1 rfl) (combine pow19E2 (combine pow23E1 pow31E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow37E1 pow83E1 rfl) (combine pow127E1 (combine pow137E1 pow1871E1 rfl) rfl) rfl) (combine (combine pow2351E1 pow3221E1 rfl) (combine pow4513E1 (combine pow34511E1 pow13264529E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime719 : Nat.Prime 719 := by norm_num
private lemma pow719E1 : sigma 1 719 = 720 := pp 719 1 _ prime719 rfl
private lemma prime19531 : Nat.Prime 19531 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime7 (consP prime31 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow19531E1 : sigma 1 19531 = 19532 := pp 19531 1 _ prime19531 rfl
private lemma row101 : Row 101 2972648508456959686477689735325484246606843303655482359755571200 :=
  advance 99 _ 2972648508456959686477689735325484246606843303655482359755571200 row100
    (combine (combine (combine (combine pow2E30 pow3E14 rfl) (combine pow5E1 pow7E4 rfl) rfl) (combine (combine pow11E2 pow13E1 rfl) (combine pow19E2 (combine pow23E1 pow37E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow61E1 pow127E1 rfl) (combine pow179E1 pow331E1 rfl) rfl) (combine (combine pow719E1 pow2801E1 rfl) (combine pow19531E1 (combine pow442151E1 pow2147483647E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E59 : sigma 1 576460752303423488 = 1152921504606846975 := pp 2 59 _ prime2 rfl
private lemma row102 : Row 102 17975898104846068557521728190196009665224229132574680049254400000 :=
  advance 100 _ 17975898104846068557521728190196009665224229132574680049254400000 row101
    (combine (combine (combine (combine pow2E59 pow3E11 rfl) (combine pow5E2 pow7E2 rfl) rfl) (combine (combine pow11E2 pow13E1 rfl) (combine pow19E3 pow23E1 rfl) rfl) rfl) (combine (combine (combine pow31E1 pow83E1 rfl) (combine pow89E1 pow127E1 rfl) rfl) (combine (combine pow257E1 pow467E1 rfl) (combine pow2801E1 (combine pow4561E1 pow2147483647E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E61 : sigma 1 2305843009213693952 = 4611686018427387903 := pp 2 61 _ prime2 rfl
private lemma pow7E5 : sigma 1 16807 = 19608 := pp 7 5 _ prime7 rfl
private lemma prime1321 : Nat.Prime 1321 := by norm_num
private lemma pow1321E1 : sigma 1 1321 = 1322 := pp 1321 1 _ prime1321 rfl
private lemma row103 : Row 103 111494468988182252580060496017705868027046055455953223817992601600 :=
  advance 101 _ 111494468988182252580060496017705868027046055455953223817992601600 row102
    (combine (combine (combine (combine pow2E61 pow3E11 rfl) (combine pow5E5 pow7E5 rfl) rfl) (combine (combine pow11E1 pow13E3 rfl) (combine pow19E2 (combine pow31E2 pow41E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow43E1 pow61E1 rfl) (combine pow73E1 pow151E1 rfl) rfl) (combine (combine pow181E1 pow331E1 rfl) (combine pow467E1 (combine pow1321E1 pow2281E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime661 : Nat.Prime 661 := by norm_num
private lemma pow661E1 : sigma 1 661 = 662 := pp 661 1 _ prime661 rfl
private lemma prime715827883 : Nat.Prime 715827883 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime11 (consP prime31 (consP prime151 (consP prime331 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow715827883E1 : sigma 1 715827883 = 715827884 := pp 715827883 1 _ prime715827883 rfl
private lemma row104 : Row 104 725183659982358803055312939254616271505017251213119841464651612160 :=
  advance 102 _ 725183659982358803055312939254616271505017251213119841464651612160 row103
    (combine (combine (combine (combine pow2E26 pow3E10 rfl) (combine pow5E2 pow7E6 rfl) rfl) (combine (combine pow11E1 pow13E3 rfl) (combine pow17E1 (combine pow19E2 pow31E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow37E1 pow43E1 rfl) (combine pow73E1 (combine pow83E1 pow127E1 rfl) rfl) rfl) (combine (combine pow163E1 pow331E1 rfl) (combine pow661E1 (combine pow715827883E1 pow2147483647E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E56 : sigma 1 72057594037927936 = 144115188075855871 := pp 2 56 _ prime2 rfl
private lemma pow59E1 : sigma 1 59 = 60 := pp 59 1 _ prime59 rfl
private lemma prime2179 : Nat.Prime 2179 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime11 (consP prime11 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime3033169 : Nat.Prime 3033169 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime29 (consP prime2179 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow3033169E1 : sigma 1 3033169 = 3033170 := pp 3033169 1 _ prime3033169 rfl
private lemma row105 : Row 105 4577037148934262369305509654688794797064213910929901409533952000000 :=
  advance 103 _ 4577037148934262369305509654688794797064213910929901409533952000000 row104
    (combine (combine (combine (combine pow2E56 pow3E6 rfl) (combine pow5E1 (combine pow7E3 pow11E1 rfl) rfl) rfl) (combine (combine pow17E1 pow19E1 rfl) (combine pow23E1 (combine pow29E1 pow31E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow37E1 pow41E1 rfl) (combine pow59E1 (combine pow73E1 pow83E1 rfl) rfl) rfl) (combine (combine pow127E1 (combine pow331E2 pow3851E1 rfl) rfl) (combine pow4733E1 (combine pow262657E1 pow3033169E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E38 : sigma 1 274877906944 = 549755813887 := pp 2 38 _ prime2 rfl
private lemma prime32377 : Nat.Prime 32377 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime19 (consP prime71 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow32377E1 : sigma 1 32377 = 32378 := pp 32377 1 _ prime32377 rfl
private lemma prime619 : Nat.Prime 619 := by norm_num
private lemma prime43331 : Nat.Prime 43331 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime7 (consP prime619 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow43331E1 : sigma 1 43331 = 43332 := pp 43331 1 _ prime43331 rfl
private lemma prime10639 : Nat.Prime 10639 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime197 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime1212847 : Nat.Prime 1212847 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime19 (consP prime10639 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow1212847E1 : sigma 1 1212847 = 1212848 := pp 1212847 1 _ prime1212847 rfl
private lemma row106 : Row 106 23956829333428239362441107440210367890660455926094777101925430067200 :=
  advance 104 _ 23956829333428239362441107440210367890660455926094777101925430067200 row105
    (combine (combine (combine (combine pow2E38 pow3E14 rfl) (combine pow5E6 pow7E5 rfl) rfl) (combine (combine pow11E1 pow19E1 rfl) (combine pow37E1 pow107E1 rfl) rfl) rfl) (combine (combine (combine pow263E1 pow1093E1 rfl) (combine pow5233E1 pow11939E1 rfl) rfl) (combine (combine pow32377E1 pow43331E1 rfl) (combine pow524287E1 pow1212847E1 rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime16189 : Nat.Prime 16189 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime19 (consP prime71 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow16189E1 : sigma 1 16189 = 16190 := pp 16189 1 _ prime16189 rfl
private lemma prime389 : Nat.Prime 389 := by norm_num
private lemma prime121369 : Nat.Prime 121369 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime13 (consP prime389 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow121369E1 : sigma 1 121369 = 121370 := pp 121369 1 _ prime121369 rfl
private lemma row107 : Row 107 151727681057328933034022604867220744896093374668662120174845952000000 :=
  advance 105 _ 151727681057328933034022604867220744896093374668662120174845952000000 row106
    (combine (combine (combine (combine pow2E43 pow3E8 rfl) (combine pow5E2 (combine pow7E4 pow11E3 rfl) rfl) rfl) (combine (combine pow13E2 pow17E1 rfl) (combine pow19E2 (combine pow23E1 pow43E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow79E1 pow157E1 rfl) (combine pow199E1 (combine pow547E1 pow2617E1 rfl) rfl) rfl) (combine (combine pow4561E1 pow8191E1 rfl) (combine pow16189E1 (combine pow19531E1 pow121369E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime229 : Nat.Prime 229 := by norm_num
private lemma pow229E1 : sigma 1 229 = 230 := pp 229 1 _ prime229 rfl
private lemma prime809 : Nat.Prime 809 := by norm_num
private lemma prime1619 : Nat.Prime 1619 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime809 nilP)) (by decide +kernel) (by decide +kernel)
private lemma pow1619E1 : sigma 1 1619 = 1620 := pp 1619 1 _ prime1619 rfl
private lemma row108 : Row 108 1010445473237147808635570262252255384545336606279560143090745344000000 :=
  advance 106 _ 1010445473237147808635570262252255384545336606279560143090745344000000 row107
    (combine (combine (combine (combine pow2E38 (combine pow3E7 pow5E6 rfl) rfl) (combine pow7E1 (combine pow11E2 pow13E1 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E1 pow23E1 rfl) rfl) (combine pow31E1 (combine pow53E1 pow61E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow79E1 (combine pow89E1 pow127E1 rfl) rfl) (combine pow137E1 (combine pow229E1 pow257E1 rfl) rfl) rfl) (combine (combine pow397E1 (combine pow683E1 pow757E1 rfl) rfl) (combine (combine pow1619E1 pow2113E1 rfl) (combine pow2281E1 pow2801E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E44 : sigma 1 17592186044416 = 35184372088831 := pp 2 44 _ prime2 rfl
private lemma pow3E18 : sigma 1 387420489 = 581130733 := pp 3 18 _ prime3 rfl
private lemma row109 : Row 109 5761989884776523223294920631784074584234313467745961682746422067200000 :=
  advance 107 _ 5761989884776523223294920631784074584234313467745961682746422067200000 row108
    (combine (combine (combine (combine pow2E44 pow3E18 rfl) (combine pow5E6 pow7E5 rfl) rfl) (combine (combine pow13E1 pow19E2 rfl) (combine pow23E2 (combine pow41E1 pow43E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow79E1 pow97E1 rfl) (combine pow151E1 (combine pow163E1 pow199E1 rfl) rfl) rfl) (combine (combine pow379E1 pow467E1 rfl) (combine pow8191E1 (combine pow19531E1 pow121369E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime631 : Nat.Prime 631 := by norm_num
private lemma pow631E1 : sigma 1 631 = 632 := pp 631 1 _ prime631 rfl
private lemma prime1597 : Nat.Prime 1597 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime7 (consP prime19 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow1597E1 : sigma 1 1597 = 1598 := pp 1597 1 _ prime1597 rfl
private lemma prime23311 : Nat.Prime 23311 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime7 (consP prime37 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow23311E1 : sigma 1 23311 = 23312 := pp 23311 1 _ prime23311 rfl
private lemma prime363889 : Nat.Prime 363889 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime7 (consP prime19 (consP prime19 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow363889E1 : sigma 1 363889 = 363890 := pp 363889 1 _ prime363889 rfl
private lemma row110 : Row 110 36221071100885470839849614827063293647160425010906253269187153625088000 :=
  advance 108 _ 36221071100885470839849614827063293647160425010906253269187153625088000 row109
    (combine (combine (combine (combine pow2E40 pow3E5 rfl) (combine pow5E5 (combine pow7E6 pow11E1 rfl) rfl) rfl) (combine (combine pow13E1 (combine pow19E4 pow31E1 rfl) rfl) (combine pow41E1 (combine pow43E1 pow53E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow73E1 pow79E1 rfl) (combine pow127E1 (combine pow151E1 pow229E1 rfl) rfl) rfl) (combine (combine pow257E1 (combine pow631E1 pow1597E1 rfl) rfl) (combine pow19531E1 (combine pow23311E1 pow363889E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow47E2 : sigma 1 2209 = 2257 := pp 47 2 _ prime47 rfl
private lemma prime827 : Nat.Prime 827 := by norm_num
private lemma prime36389 : Nat.Prime 36389 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime11 (consP prime827 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow36389E1 : sigma 1 36389 = 36390 := pp 36389 1 _ prime36389 rfl
private lemma row111 : Row 111 254902344467407305224623050997491859878915540083720658347375858810880000 :=
  advance 109 _ 254902344467407305224623050997491859878915540083720658347375858810880000 row110
    (combine (combine (combine (combine pow2E43 pow3E8 rfl) (combine pow5E3 (combine pow7E4 pow11E1 rfl) rfl) rfl) (combine (combine pow13E1 (combine pow17E1 pow19E2 rfl) rfl) (combine pow23E1 (combine pow29E1 pow31E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow37E1 pow43E1 rfl) (combine pow47E2 (combine pow79E1 pow151E1 rfl) rfl) rfl) (combine (combine pow257E1 (combine pow911E1 pow4733E1 rfl) rfl) (combine pow13367E1 (combine pow36389E1 pow164511353E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime1213 : Nat.Prime 1213 := by norm_num
private lemma pow1213E1 : sigma 1 1213 = 1214 := pp 1213 1 _ prime1213 rfl
private lemma row112 : Row 112 1605527394366150907926378176061384651161035900432057987545597336354816000 :=
  advance 110 _ 1605527394366150907926378176061384651161035900432057987545597336354816000 row111
    (combine (combine (combine (combine pow2E31 (combine pow3E16 pow5E4 rfl) rfl) (combine pow7E2 (combine pow11E1 pow13E2 rfl) rfl) rfl) (combine (combine pow19E3 (combine pow23E1 pow37E1 rfl) rfl) (combine pow43E1 (combine pow61E1 pow89E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow127E1 (combine pow257E1 pow263E1 rfl) rfl) (combine pow331E1 (combine pow397E1 pow557E1 rfl) rfl) rfl) (combine (combine pow683E1 (combine pow757E1 pow1213E1 rfl) rfl) (combine pow2113E1 (combine pow2801E1 pow15241E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime607 : Nat.Prime 607 := by norm_num
private lemma pow607E1 : sigma 1 607 = 608 := pp 607 1 _ prime607 rfl
private lemma row113 : Row 113 9580244131426064029080068182244582196894162449139344602124184767692800000 :=
  advance 111 _ 9580244131426064029080068182244582196894162449139344602124184767692800000 row112
    (combine (combine (combine (combine pow2E35 pow3E14 rfl) (combine pow5E3 (combine pow7E1 pow11E3 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E3 pow31E2 rfl) rfl) (combine pow43E1 (combine pow61E1 pow71E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow83E1 (combine pow151E1 pow181E1 rfl) rfl) (combine pow199E1 (combine pow257E1 pow379E1 rfl) rfl) rfl) (combine (combine pow467E1 (combine pow607E1 pow1871E1 rfl) rfl) (combine pow7621E1 (combine pow34511E1 pow65537E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E47 : sigma 1 140737488355328 = 281474976710655 := pp 2 47 _ prime2 rfl
private lemma pow3E19 : sigma 1 1162261467 = 1743392200 := pp 3 19 _ prime3 rfl
private lemma pow13E6 : sigma 1 4826809 = 5229043 := pp 13 6 _ prime13 rfl
private lemma row114 : Row 114 60670946204596395651388157315879440381163695602435023145582251212800000000 :=
  advance 112 _ 60670946204596395651388157315879440381163695602435023145582251212800000000 row113
    (combine (combine (combine (combine pow2E47 pow3E19 rfl) (combine pow5E5 pow7E3 rfl) rfl) (combine (combine pow11E4 pow13E6 rfl) (combine pow19E4 (combine pow31E1 pow37E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow43E1 pow61E1 rfl) (combine pow73E1 pow103E1 rfl) rfl) (combine (combine pow109E1 pow181E1 rfl) (combine pow331E2 (combine pow719E1 pow4561E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow5E8 : sigma 1 390625 = 488281 := pp 5 8 _ prime5 rfl
private lemma prime673 : Nat.Prime 673 := by norm_num
private lemma pow673E1 : sigma 1 673 = 674 := pp 673 1 _ prime673 rfl
private lemma prime1181 : Nat.Prime 1181 := by norm_num
private lemma pow1181E1 : sigma 1 1181 = 1182 := pp 1181 1 _ prime1181 rfl
private lemma prime5229043 : Nat.Prime 5229043 := by
  exact certify _ 26 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime13 (consP prime61 (consP prime157 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow5229043E1 : sigma 1 5229043 = 5229044 := pp 5229043 1 _ prime5229043 rfl
private lemma row115 : Row 115 377485269274384957857763711683684412601829193596735614277273776163913728000 :=
  advance 113 _ 377485269274384957857763711683684412601829193596735614277273776163913728000 row114
    (combine (combine (combine (combine pow2E27 pow3E8 rfl) (combine pow5E8 (combine pow7E5 pow11E4 rfl) rfl) rfl) (combine (combine pow13E3 (combine pow17E1 pow31E2 rfl) rfl) (combine pow37E1 (combine pow61E1 pow67E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow97E1 pow151E1 rfl) (combine pow241E1 (combine pow257E1 pow673E1 rfl) rfl) rfl) (combine (combine pow911E1 (combine pow1181E1 pow2281E1 rfl) rfl) (combine pow3221E1 (combine pow5233E1 pow5229043E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow19E5 : sigma 1 2476099 = 2613660 := pp 19 5 _ prime19 rfl
private lemma pow43E3 : sigma 1 79507 = 81400 := pp 43 3 _ prime43 rfl
private lemma prime829 : Nat.Prime 829 := by norm_num
private lemma pow829E1 : sigma 1 829 = 830 := pp 829 1 _ prime829 rfl
private lemma prime401 : Nat.Prime 401 := by norm_num
private lemma prime1307261 : Nat.Prime 1307261 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime163 (consP prime401 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow1307261E1 : sigma 1 1307261 = 1307262 := pp 1307261 1 _ prime1307261 rfl
private lemma row116 : Row 116 2499178362782473514271637690886464782502957604486275610962420731740160000000 :=
  advance 114 _ 2499178362782473514271637690886464782502957604486275610962420731740160000000 row115
    (combine (combine (combine (combine pow2E27 pow3E10 rfl) (combine pow5E3 (combine pow7E4 pow11E2 rfl) rfl) rfl) (combine (combine pow13E1 (combine pow17E2 pow19E5 rfl) rfl) (combine pow29E1 (combine pow31E2 pow43E3 rfl) rfl) rfl) rfl) (combine (combine (combine pow113E1 (combine pow127E1 pow163E1 rfl) rfl) (combine pow179E1 (combine pow197E1 pow331E1 rfl) rfl) rfl) (combine (combine pow337E1 (combine pow757E1 pow829E1 rfl) rfl) (combine pow2617E1 (combine pow3221E1 pow1307261E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow5E7 : sigma 1 78125 = 97656 := pp 5 7 _ prime5 rfl
private lemma pow29E2 : sigma 1 841 = 871 := pp 29 2 _ prime29 rfl
private lemma pow83E2 : sigma 1 6889 = 6973 := pp 83 2 _ prime83 rfl
private lemma row117 : Row 117 17725612112458922316733193633413800437320003823942621916664738618665861120000 :=
  advance 115 _ 17725612112458922316733193633413800437320003823942621916664738618665861120000 row116
    (combine (combine (combine (combine pow2E30 pow3E13 rfl) (combine pow5E7 (combine pow7E6 pow11E4 rfl) rfl) rfl) (combine (combine pow13E3 (combine pow17E1 pow19E2 rfl) rfl) (combine pow23E1 (combine pow29E2 pow37E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow41E1 (combine pow43E1 pow83E2 rfl) rfl) (combine pow113E1 (combine pow127E2 pow179E1 rfl) rfl) rfl) (combine (combine pow307E1 (combine pow331E1 pow379E1 rfl) rfl) (combine pow683E1 (combine pow2801E1 pow3851E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E15 : sigma 1 14348907 = 21523360 := pp 3 15 _ prime3 rfl
private lemma prime313 : Nat.Prime 313 := by norm_num
private lemma pow313E1 : sigma 1 313 = 314 := pp 313 1 _ prime313 rfl
private lemma pow367E1 : sigma 1 367 = 368 := pp 367 1 _ prime367 rfl
private lemma row118 : Row 118 112717828202873756851391360216118145756954572277717858219240352441696256000000 :=
  advance 116 _ 112717828202873756851391360216118145756954572277717858219240352441696256000000 row117
    (combine (combine (combine (combine pow2E29 pow3E15 rfl) (combine pow5E4 (combine pow7E3 pow11E2 rfl) rfl) rfl) (combine (combine pow13E2 (combine pow17E1 pow19E5 rfl) rfl) (combine pow29E1 (combine pow67E1 pow83E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow107E1 pow127E1 rfl) (combine pow313E1 (combine pow367E1 pow467E1 rfl) rfl) rfl) (combine (combine pow547E1 (combine pow1093E1 pow3221E1 rfl) rfl) (combine pow4733E1 (combine pow5419E1 pow2147483647E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E71 : sigma 1 2361183241434822606848 = 4722366482869645213695 := pp 2 71 _ prime2 rfl
private lemma pow3E17 : sigma 1 129140163 = 193710244 := pp 3 17 _ prime3 rfl
private lemma prime193 : Nat.Prime 193 := by norm_num
private lemma pow193E1 : sigma 1 193 = 194 := pp 193 1 _ prime193 rfl
private lemma row119 : Row 119 781284919536080294118570577802114402731049854443398037101707883884710985728000 :=
  advance 117 _ 781284919536080294118570577802114402731049854443398037101707883884710985728000 row118
    (combine (combine (combine (combine pow2E71 pow3E17 rfl) (combine pow5E6 (combine pow7E6 pow11E2 rfl) rfl) rfl) (combine (combine pow13E1 (combine pow17E2 pow19E1 rfl) rfl) (combine pow23E1 (combine pow31E1 pow41E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow61E1 (combine pow71E1 pow127E1 rfl) rfl) (combine pow137E1 (combine pow151E1 pow157E1 rfl) rfl) rfl) (combine (combine pow179E1 (combine pow193E1 pow263E1 rfl) rfl) (combine pow271E1 (combine pow331E1 pow547E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime433 : Nat.Prime 433 := by norm_num
private lemma pow433E1 : sigma 1 433 = 434 := pp 433 1 _ prime433 rfl
private lemma prime269 : Nat.Prime 269 := by norm_num
private lemma prime38737 : Nat.Prime 38737 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime269 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow38737E1 : sigma 1 38737 = 38738 := pp 38737 1 _ prime38737 rfl
private lemma row120 : Row 120 5586124035510750294259136437606937248727594418060917834244857729384196341760000 :=
  advance 118 _ 5586124035510750294259136437606937248727594418060917834244857729384196341760000 row119
    (combine (combine (combine (combine pow2E44 (combine pow3E11 pow5E3 rfl) rfl) (combine pow7E5 (combine pow11E1 pow13E2 rfl) rfl) rfl) (combine (combine pow17E2 (combine pow19E4 pow23E1 rfl) rfl) (combine pow29E1 (combine pow31E1 pow37E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow73E1 (combine pow79E1 pow83E1 rfl) rfl) (combine pow97E1 (combine pow109E1 pow137E1 rfl) rfl) rfl) (combine (combine pow241E1 (combine pow307E1 pow433E1 rfl) rfl) (combine (combine pow757E1 pow4733E1 rfl) (combine pow19531E1 pow38737E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow7E9 : sigma 1 40353607 = 47079208 := pp 7 9 _ prime7 rfl
private lemma pow73E2 : sigma 1 5329 = 5403 := pp 73 2 _ prime73 rfl
private lemma pow151E2 : sigma 1 22801 = 22953 := pp 151 2 _ prime151 rfl
private lemma prime461 : Nat.Prime 461 := by norm_num
private lemma prime2767 : Nat.Prime 2767 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime461 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow2767E1 : sigma 1 2767 = 2768 := pp 2767 1 _ prime2767 rfl
private lemma row121 : Row 121 37256180055564894079060139338300238404353436034630214640956946561839352774656000 :=
  advance 119 _ 37256180055564894079060139338300238404353436034630214640956946561839352774656000 row120
    (combine (combine (combine (combine pow2E38 pow3E11 rfl) (combine pow5E4 (combine pow7E9 pow11E4 rfl) rfl) rfl) (combine (combine pow13E2 (combine pow19E2 pow23E1 rfl) rfl) (combine pow31E2 (combine pow37E1 pow43E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow61E1 (combine pow67E1 pow73E2 rfl) rfl) (combine pow151E2 (combine pow257E1 pow263E1 rfl) rfl) rfl) (combine (combine pow307E1 (combine pow379E1 pow631E1 rfl) rfl) (combine pow911E1 (combine pow2767E1 pow23311E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow11E5 : sigma 1 161051 = 177156 := pp 11 5 _ prime11 rfl
private lemma pow79E2 : sigma 1 6241 = 6321 := pp 79 2 _ prime79 rfl
private lemma prime173 : Nat.Prime 173 := by norm_num
private lemma pow173E1 : sigma 1 173 = 174 := pp 173 1 _ prime173 rfl
private lemma prime191 : Nat.Prime 191 := by norm_num
private lemma pow191E1 : sigma 1 191 = 192 := pp 191 1 _ prime191 rfl
private lemma row122 : Row 122 252190177564611726157267539205122317988770155236933340950923202713525293783449600 :=
  advance 120 _ 252190177564611726157267539205122317988770155236933340950923202713525293783449600 row121
    (combine (combine (combine (combine pow2E38 (combine pow3E9 pow5E3 rfl) rfl) (combine pow7E4 (combine pow11E5 pow13E1 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E3 pow31E2 rfl) rfl) (combine pow43E1 (combine pow47E1 pow61E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow71E1 (combine pow73E1 pow79E2 rfl) rfl) (combine pow127E1 (combine pow173E1 pow191E1 rfl) rfl) rfl) (combine (combine pow331E1 (combine pow1093E1 pow1801E1 rfl) rfl) (combine (combine pow2801E1 pow3221E1 rfl) (combine pow8191E1 pow121369E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow53E2 : sigma 1 2809 = 2863 := pp 53 2 _ prime53 rfl
private lemma row123 : Row 123 1762756790240843781222607756124017473918281709342624876878776656043400232960000000 :=
  advance 121 _ 1762756790240843781222607756124017473918281709342624876878776656043400232960000000 row122
    (combine (combine (combine (combine pow2E56 (combine pow3E15 pow5E2 rfl) rfl) (combine pow7E5 (combine pow11E3 pow13E1 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E1 pow29E1 rfl) rfl) (combine pow31E1 (combine pow37E2 pow43E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow53E2 (combine pow61E1 pow79E1 rfl) rfl) (combine pow83E1 (combine pow179E1 pow181E1 rfl) rfl) rfl) (combine (combine pow229E1 (combine pow331E1 pow467E1 rfl) rfl) (combine (combine pow547E1 pow2801E1 rfl) (combine pow8191E1 pow121369E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime409 : Nat.Prime 409 := by norm_num
private lemma pow409E1 : sigma 1 409 = 410 := pp 409 1 _ prime409 rfl
private lemma row124 : Row 124 12470815411479474576096963503461673471892982144312529502523476909474665799352320000 :=
  advance 122 _ 12470815411479474576096963503461673471892982144312529502523476909474665799352320000 row123
    (combine (combine (combine (combine pow2E55 (combine pow3E12 pow5E7 rfl) rfl) (combine pow7E6 (combine pow11E1 pow13E2 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E1 pow23E1 rfl) rfl) (combine pow31E2 (combine pow41E1 pow43E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow53E1 (combine pow61E1 pow67E1 rfl) rfl) (combine pow83E1 (combine pow137E1 pow193E1 rfl) rfl) rfl) (combine (combine pow229E1 (combine pow409E1 pow467E1 rfl) rfl) (combine pow32377E1 (combine pow524287E1 pow1212847E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E50 : sigma 1 1125899906842624 = 2251799813685247 := pp 2 50 _ prime2 rfl
private lemma pow17E3 : sigma 1 4913 = 5220 := pp 17 3 _ prime17 rfl
private lemma row125 : Row 125 84310637768924287352686848260087639521823922497421413840564980577456658258591744000 :=
  advance 123 _ 84310637768924287352686848260087639521823922497421413840564980577456658258591744000 row124
    (combine (combine (combine (combine pow2E50 pow3E16 rfl) (combine pow5E4 (combine pow7E5 pow11E1 rfl) rfl) rfl) (combine (combine pow13E3 (combine pow17E3 pow23E2 rfl) rfl) (combine pow29E2 (combine pow31E1 pow41E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow43E1 pow61E1 rfl) (combine pow97E1 (combine pow113E1 pow127E1 rfl) rfl) rfl) (combine (combine pow313E1 (combine pow331E1 pow4733E1 rfl) rfl) (combine pow16189E1 (combine pow797161E1 pow15790321E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime2143 : Nat.Prime 2143 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime7 (consP prime17 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow2143E1 : sigma 1 2143 = 2144 := pp 2143 1 _ prime2143 rfl
private lemma prime11119 : Nat.Prime 11119 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime17 (consP prime109 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow11119E1 : sigma 1 11119 = 11120 := pp 11119 1 _ prime11119 rfl
private lemma row126 : Row 126 574192186428928214145314293048723862787018197515428086252848556917523682573680640000 :=
  advance 124 _ 574192186428928214145314293048723862787018197515428086252848556917523682573680640000 row125
    (combine (combine (combine (combine pow2E34 (combine pow3E8 pow5E3 rfl) rfl) (combine pow7E6 (combine pow11E2 pow13E1 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E2 pow29E1 rfl) rfl) (combine (combine pow31E1 pow43E1 rfl) (combine pow67E1 pow71E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow79E1 (combine pow83E1 pow103E1 rfl) rfl) (combine (combine pow157E1 pow263E1 rfl) (combine pow1361E1 pow1619E1 rfl) rfl) rfl) (combine (combine pow1871E1 (combine pow2143E1 pow5801E1 rfl) rfl) (combine (combine pow11119E1 pow34511E1 rfl) (combine pow131071E1 pow398581E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E69 : sigma 1 590295810358705651712 = 1180591620717411303423 := pp 2 69 _ prime2 rfl
private lemma pow13E4 : sigma 1 28561 = 30941 := pp 13 4 _ prime13 rfl
private lemma prime139 : Nat.Prime 139 := by norm_num
private lemma pow139E1 : sigma 1 139 = 140 := pp 139 1 _ prime139 rfl
private lemma row127 : Row 127 3824399270661666102735035935640257728136012143054138430787727240596162214887424000000 :=
  advance 125 _ 3824399270661666102735035935640257728136012143054138430787727240596162214887424000000 row126
    (combine (combine (combine (combine pow2E69 pow3E18 rfl) (combine pow5E4 (combine pow7E3 pow11E2 rfl) rfl) rfl) (combine (combine pow13E4 (combine pow17E2 pow19E2 rfl) rfl) (combine pow29E1 (combine pow31E1 pow67E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow71E1 pow79E1 rfl) (combine pow127E2 (combine pow139E1 pow227E1 rfl) rfl) rfl) (combine (combine pow617E1 (combine pow719E1 pow757E1 rfl) rfl) (combine pow967E1 (combine pow4733E1 pow122921E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow71E2 : sigma 1 5041 = 5113 := pp 71 2 _ prime71 rfl
private lemma prime281 : Nat.Prime 281 := by norm_num
private lemma pow281E1 : sigma 1 281 = 282 := pp 281 1 _ prime281 rfl
private lemma prime30941 : Nat.Prime 30941 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime7 (consP prime13 (consP prime17 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow30941E1 : sigma 1 30941 = 30942 := pp 30941 1 _ prime30941 rfl
private lemma prime1231 : Nat.Prime 1231 := by norm_num
private lemma prime86171 : Nat.Prime 86171 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime7 (consP prime1231 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow86171E1 : sigma 1 86171 = 86172 := pp 86171 1 _ prime86171 rfl
private lemma row128 : Row 128 22680195205247074191345375656639726116541360160602268952503717228884390032126771200000 :=
  advance 126 _ 22680195205247074191345375656639726116541360160602268952503717228884390032126771200000 row127
    (combine (combine (combine (combine pow2E34 pow3E14 rfl) (combine pow5E6 (combine pow7E2 pow11E4 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E2 pow31E1 rfl) rfl) (combine pow43E1 (combine pow71E2 pow103E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow127E2 (combine pow263E1 pow281E1 rfl) rfl) (combine pow307E1 (combine pow379E1 pow1597E1 rfl) rfl) rfl) (combine (combine pow5419E1 (combine pow6829E1 pow30941E1 rfl) rfl) (combine pow86171E1 (combine pow122921E1 pow363889E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow167E1 : sigma 1 167 = 168 := pp 167 1 _ prime167 rfl
private lemma prime5113 : Nat.Prime 5113 := by
  exact certify _ 19 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime71 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow5113E1 : sigma 1 5113 = 5114 := pp 5113 1 _ prime5113 rfl
private lemma row129 : Row 129 145227172768354006676280066673546487516146196292911974070815590733756456106345889792000 :=
  advance 127 _ 145227172768354006676280066673546487516146196292911974070815590733756456106345889792000 row128
    (combine (combine (combine (combine pow2E28 (combine pow3E14 pow5E5 rfl) rfl) (combine pow7E1 (combine pow11E5 pow13E2 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E2 pow31E1 rfl) rfl) (combine pow43E1 (combine pow47E2 pow71E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow127E2 (combine pow167E1 pow191E1 rfl) rfl) (combine pow271E1 (combine pow683E1 pow3221E1 rfl) rfl) rfl) (combine (combine pow4561E1 (combine pow5113E1 pow5419E1 rfl) rfl) (combine (combine pow6829E1 pow19531E1 rfl) (combine pow36389E1 pow122921E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E20 : sigma 1 3486784401 = 5230176601 := pp 3 20 _ prime3 rfl
private lemma prime2557 : Nat.Prime 2557 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime71 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow2557E1 : sigma 1 2557 = 2558 := pp 2557 1 _ prime2557 rfl
private lemma row130 : Row 130 933297062465800704008486530041047482775373506574632068287004956895964075120394240000000 :=
  advance 128 _ 933297062465800704008486530041047482775373506574632068287004956895964075120394240000000 row129
    (combine (combine (combine (combine pow2E42 (combine pow3E20 pow5E3 rfl) rfl) (combine pow7E3 (combine pow11E3 pow13E1 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E3 pow31E1 rfl) rfl) (combine pow37E2 (combine pow61E2 pow127E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow179E1 (combine pow233E1 pow257E1 rfl) rfl) (combine pow271E1 (combine pow683E1 pow1103E1 rfl) rfl) rfl) (combine (combine pow1213E1 (combine pow2089E1 pow2281E1 rfl) rfl) (combine (combine pow2557E1 pow4561E1 rfl) (combine pow5419E1 pow6829E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime1279 : Nat.Prime 1279 := by norm_num
private lemma pow1279E1 : sigma 1 1279 = 1280 := pp 1279 1 _ prime1279 rfl
private lemma prime368089 : Nat.Prime 368089 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime7 (consP prime7 (consP prime313 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow368089E1 : sigma 1 368089 = 368090 := pp 368089 1 _ prime368089 rfl
private lemma row131 : Row 131 6137664224618750950230942129450288672281180052735859592999882860410500266769724211200000 :=
  advance 129 _ 6137664224618750950230942129450288672281180052735859592999882860410500266769724211200000 row130
    (combine (combine (combine (combine pow2E48 (combine pow3E14 pow5E7 rfl) rfl) (combine pow7E3 (combine pow11E1 pow13E4 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E2 pow23E1 rfl) rfl) (combine pow43E1 (combine pow61E1 pow67E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow97E1 (combine pow163E1 pow181E1 rfl) rfl) (combine pow271E1 (combine pow431E1 pow607E1 rfl) rfl) rfl) (combine (combine pow683E1 (combine pow1093E1 pow1279E1 rfl) rfl) (combine (combine pow2281E1 pow9719E1 rfl) (combine pow368089E1 pow2099863E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E54 : sigma 1 18014398509481984 = 36028797018963967 := pp 2 54 _ prime2 rfl
private lemma prime36809 : Nat.Prime 36809 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime43 (consP prime107 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow36809E1 : sigma 1 36809 = 36810 := pp 36809 1 _ prime36809 rfl
private lemma row132 : Row 132 39420693768018433642637063279311236900945550378442932917544059475105862960699523999989760 :=
  advance 130 _ 39420693768018433642637063279311236900945550378442932917544059475105862960699523999989760 row131
    (combine (combine (combine (combine pow2E54 pow3E16 rfl) (combine pow5E5 (combine pow7E4 pow11E3 rfl) rfl) rfl) (combine (combine pow13E4 pow17E2 rfl) (combine pow19E2 (combine pow31E1 pow41E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow61E1 pow127E2 rfl) (combine pow163E1 (combine pow313E1 pow331E1 rfl) rfl) rfl) (combine (combine pow547E1 pow4561E1 rfl) (combine pow30941E1 (combine pow36809E1 pow4432676798593E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow31E3 : sigma 1 29791 = 30784 := pp 31 3 _ prime31 rfl
private lemma prime881 : Nat.Prime 881 := by norm_num
private lemma pow881E1 : sigma 1 881 = 882 := pp 881 1 _ prime881 rfl
private lemma prime3191 : Nat.Prime 3191 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime11 (consP prime29 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow3191E1 : sigma 1 3191 = 3192 := pp 3191 1 _ prime3191 rfl
private lemma prime201961 : Nat.Prime 201961 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime11 (consP prime17 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow201961E1 : sigma 1 201961 = 201962 := pp 201961 1 _ prime201961 rfl
private lemma row133 : Row 133 214376010332834913186472635441742961032657908101846745961001309749946715633973192556544000 :=
  advance 131 _ 214376010332834913186472635441742961032657908101846745961001309749946715633973192556544000 row132
    (combine (combine (combine (combine pow2E22 (combine pow3E12 pow5E1 rfl) rfl) (combine pow7E2 (combine pow11E1 pow23E1 rfl) rfl) rfl) (combine (combine pow31E3 (combine pow41E1 pow61E1 rfl) rfl) (combine (combine pow83E1 pow89E1 rfl) (combine pow127E1 pow137E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow157E1 (combine pow191E1 pow307E1 rfl) rfl) (combine (combine pow409E1 pow881E1 rfl) (combine pow1871E1 pow2281E1 rfl) rfl) rfl) (combine (combine pow2801E1 (combine pow3191E1 pow5419E1 rfl) rfl) (combine (combine pow30941E1 pow34511E1 rfl) (combine pow201961E1 pow201485309027E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E22 : sigma 1 31381059609 = 47071589413 := pp 3 22 _ prime3 rfl
private lemma prime100981 : Nat.Prime 100981 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime11 (consP prime17 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma pow100981E1 : sigma 1 100981 = 100982 := pp 100981 1 _ prime100981 rfl
private lemma row134 : Row 134 1394041571060645284436648720796753274146261084013770489118694530547965599756343836672000000 :=
  advance 132 _ 1394041571060645284436648720796753274146261084013770489118694530547965599756343836672000000 row133
    (combine (combine (combine (combine pow2E55 pow3E22 rfl) (combine pow5E3 (combine pow7E7 pow11E1 rfl) rfl) rfl) (combine (combine pow13E2 (combine pow19E2 pow23E1 rfl) rfl) (combine pow31E1 (combine pow37E1 pow41E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow47E1 (combine pow79E1 pow163E1 rfl) rfl) (combine pow191E1 (combine pow271E1 pow467E1 rfl) rfl) rfl) (combine (combine pow719E1 (combine pow7589E1 pow100981E1 rfl) rfl) (combine pow178481E1 (combine pow797161E1 pow2212471E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E52 : sigma 1 4503599627370496 = 9007199254740991 := pp 2 52 _ prime2 rfl
private lemma prime7213 : Nat.Prime 7213 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime601 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow7213E1 : sigma 1 7213 = 7214 := pp 7213 1 _ prime7213 rfl
private lemma prime1001523179 : Nat.Prime 1001523179 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime23 (consP prime29 (consP prime37 (consP prime103 (consP prime197 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow1001523179E1 : sigma 1 1001523179 = 1001523180 := pp 1001523179 1 _ prime1001523179 rfl
private lemma row135 : Row 135 9755594107796468859772127896493388104105750533692352295309428161788734628001873458626560000 :=
  advance 133 _ 9755594107796468859772127896493388104105750533692352295309428161788734628001873458626560000 row134
    (combine (combine (combine (combine pow2E52 (combine pow3E15 pow5E6 rfl) rfl) (combine pow7E2 (combine pow11E1 pow13E2 rfl) rfl) rfl) (combine (combine pow17E2 (combine pow19E1 pow23E1 rfl) rfl) (combine pow29E1 (combine pow41E1 pow43E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow47E1 (combine pow61E1 pow113E1 rfl) rfl) (combine pow127E2 (combine pow151E1 pow197E1 rfl) rfl) rfl) (combine (combine pow347E1 (combine pow797E1 pow1201E1 rfl) rfl) (combine (combine pow7213E1 pow398581E1 rfl) (combine pow15790321E1 pow1001523179E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime3607 : Nat.Prime 3607 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime601 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow3607E1 : sigma 1 3607 = 3608 := pp 3607 1 _ prime3607 rfl
private lemma prime6361 : Nat.Prime 6361 := by
  exact certify _ 19 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime53 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow6361E1 : sigma 1 6361 = 6362 := pp 6361 1 _ prime6361 rfl
private lemma prime131 : Nat.Prime 131 := by norm_num
private lemma prime69431 : Nat.Prime 69431 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime53 (consP prime131 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow69431E1 : sigma 1 69431 = 69432 := pp 69431 1 _ prime69431 rfl
private lemma prime6551 : Nat.Prime 6551 := by
  exact certify _ 17 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime131 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime170327 : Nat.Prime 170327 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime13 (consP prime6551 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime2384579 : Nat.Prime 2384579 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime170327 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow2384579E1 : sigma 1 2384579 = 2384580 := pp 2384579 1 _ prime2384579 rfl
private lemma prime20394401 : Nat.Prime 20394401 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime5 (consP prime13 (consP prime37 (consP prime53 nilP)))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow20394401E1 : sigma 1 20394401 = 20394402 := pp 20394401 1 _ prime20394401 rfl
private lemma row136 : Row 136 59225941506318923272032509535446322362258068509212277471955927375060277771056258744320000000 :=
  advance 134 _ 59225941506318923272032509535446322362258068509212277471955927375060277771056258744320000000 row135
    (combine (combine (combine (combine pow2E35 (combine pow3E14 pow5E4 rfl) rfl) (combine pow7E3 (combine pow11E2 pow17E2 rfl) rfl) rfl) (combine (combine pow19E5 (combine pow29E1 pow31E1 rfl) rfl) (combine pow41E1 (combine pow61E1 pow193E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow307E1 (combine pow601E1 pow617E1 rfl) rfl) (combine pow1361E1 (combine pow3607E1 pow5419E1 rfl) rfl) rfl) (combine (combine pow5801E1 (combine pow6361E1 pow19531E1 rfl) rfl) (combine pow69431E1 (combine pow2384579E1 pow20394401E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow11E7 : sigma 1 19487171 = 21435888 := pp 11 7 _ prime11 rfl
private lemma prime277 : Nat.Prime 277 := by norm_num
private lemma pow277E1 : sigma 1 277 = 278 := pp 277 1 _ prime277 rfl
private lemma prime1753 : Nat.Prime 1753 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime73 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow1753E1 : sigma 1 1753 = 1754 := pp 1753 1 _ prime1753 rfl
private lemma prime3181 : Nat.Prime 3181 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime53 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow3181E1 : sigma 1 3181 = 3182 := pp 3181 1 _ prime3181 rfl
private lemma prime3613 : Nat.Prime 3613 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime7 (consP prime43 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow3613E1 : sigma 1 3613 = 3614 := pp 3613 1 _ prime3613 rfl
private lemma row137 : Row 137 395929970015348240853843288805835073513299222761691843599026092991497481836264523030331392000 :=
  advance 135 _ 395929970015348240853843288805835073513299222761691843599026092991497481836264523030331392000 row136
    (combine (combine (combine (combine pow2E35 (combine pow3E12 pow5E7 rfl) rfl) (combine (combine pow7E9 pow11E7 rfl) (combine pow13E2 pow19E3 rfl) rfl) rfl) (combine (combine pow31E1 (combine pow37E1 pow41E1 rfl) rfl) (combine (combine pow43E1 pow71E1 rfl) (combine pow73E1 pow97E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow103E1 (combine pow109E1 pow127E1 rfl) rfl) (combine (combine pow227E1 pow257E1 rfl) (combine pow263E1 pow271E1 rfl) rfl) rfl) (combine (combine pow277E1 (combine pow307E1 pow967E1 rfl) rfl) (combine (combine pow1753E1 pow3181E1 rfl) (combine pow3613E1 pow4561E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E58 : sigma 1 288230376151711744 = 576460752303423487 := pp 2 58 _ prime2 rfl
private lemma pow43E2 : sigma 1 1849 = 1893 := pp 43 2 _ prime43 rfl
private lemma pow139E2 : sigma 1 19321 = 19461 := pp 139 2 _ prime139 rfl
private lemma prime877 : Nat.Prime 877 := by norm_num
private lemma pow877E1 : sigma 1 877 = 878 := pp 877 1 _ prime877 rfl
private lemma prime7321 : Nat.Prime 7321 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime61 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow7321E1 : sigma 1 7321 = 7322 := pp 7321 1 _ prime7321 rfl
private lemma row138 : Row 138 2579871775921962855539246330337621607266912750912751887536499761387625607901982853397741568000 :=
  advance 136 _ 2579871775921962855539246330337621607266912750912751887536499761387625607901982853397741568000 row137
    (combine (combine (combine (combine pow2E58 pow3E12 rfl) (combine pow5E3 (combine pow7E5 pow11E7 rfl) rfl) rfl) (combine (combine pow13E4 (combine pow17E1 pow19E3 rfl) rfl) (combine pow37E3 (combine pow43E2 pow61E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow73E1 pow109E1 rfl) (combine pow139E2 (combine pow181E1 pow191E1 rfl) rfl) rfl) (combine (combine pow313E1 (combine pow877E1 pow2281E1 rfl) rfl) (combine pow2801E1 (combine pow7321E1 pow797161E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow439E1 : sigma 1 439 = 440 := pp 439 1 _ prime439 rfl
private lemma prime499 : Nat.Prime 499 := by norm_num
private lemma pow499E1 : sigma 1 499 = 500 := pp 499 1 _ prime499 rfl
private lemma prime523 : Nat.Prime 523 := by norm_num
private lemma pow523E1 : sigma 1 523 = 524 := pp 523 1 _ prime523 rfl
private lemma prime179951 : Nat.Prime 179951 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime59 (consP prime61 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow179951E1 : sigma 1 179951 = 179952 := pp 179951 1 _ prime179951 rfl
private lemma prime421 : Nat.Prime 421 := by norm_num
private lemma prime8060489 : Nat.Prime 8060489 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime23 (consP prime71 (consP prime617 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime3203431780337 : Nat.Prime 3203431780337 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime59 (consP prime421 (consP prime8060489 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow3203431780337E1 : sigma 1 3203431780337 = 3203431780338 := pp 3203431780337 1 _ prime3203431780337 rfl
private lemma row139 : Row 139 15707000519595632895561496488347287810474802022986014248624729360009919490359268921573376000000 :=
  advance 137 _ 15707000519595632895561496488347287810474802022986014248624729360009919490359268921573376000000 row138
    (combine (combine (combine (combine pow2E30 (combine pow3E10 pow5E3 rfl) rfl) (combine pow7E3 (combine pow11E1 pow13E4 rfl) rfl) rfl) (combine (combine pow19E2 (combine pow37E1 pow43E1 rfl) rfl) (combine (combine pow61E1 pow97E1 rfl) (combine pow137E1 pow157E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow163E1 (combine pow181E1 pow439E1 rfl) rfl) (combine pow467E1 (combine pow499E1 pow523E1 rfl) rfl) rfl) (combine (combine pow631E1 (combine pow7321E1 pow30941E1 rfl) rfl) (combine (combine pow179951E1 pow398581E1 rfl) (combine pow797161E1 pow3203431780337E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E39 : sigma 1 549755813888 = 1099511627775 := pp 2 39 _ prime2 rfl
private lemma pow23E3 : sigma 1 12167 = 12720 := pp 23 3 _ prime23 rfl
private lemma pow131E1 : sigma 1 131 = 132 := pp 131 1 _ prime131 rfl
private lemma prime136193 : Nat.Prime 136193 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime7 (consP prime19 nilP)))))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow136193E1 : sigma 1 136193 = 136194 := pp 136193 1 _ prime136193 rfl
private lemma prime349 : Nat.Prime 349 := by norm_num
private lemma prime18149 : Nat.Prime 18149 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime13 (consP prime349 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime145193 : Nat.Prime 145193 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime18149 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow145193E1 : sigma 1 145193 = 145194 := pp 145193 1 _ prime145193 rfl
private lemma row140 : Row 140 105556097848292763791956458687487595160410106834111489277567815824495045511098020774123929600000 :=
  advance 138 _ 105556097848292763791956458687487595160410106834111489277567815824495045511098020774123929600000 row139
    (combine (combine (combine (combine pow2E39 (combine pow3E15 pow5E6 rfl) rfl) (combine pow7E4 (combine pow11E2 pow13E3 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E2 pow23E3 rfl) rfl) (combine pow31E1 (combine pow41E1 pow79E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow127E1 (combine pow131E1 pow163E1 rfl) rfl) (combine pow191E1 (combine pow523E1 pow617E1 rfl) rfl) rfl) (combine (combine pow3851E1 (combine pow30941E1 pow136193E1 rfl) rfl) (combine pow145193E1 (combine pow398581E1 pow2147483647E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E75 : sigma 1 37778931862957161709568 = 75557863725914323419135 := pp 2 75 _ prime2 rfl
private lemma pow17E4 : sigma 1 83521 = 88741 := pp 17 4 _ prime17 rfl
private lemma pow41E3 : sigma 1 68921 = 70644 := pp 41 3 _ prime41 rfl
private lemma prime3457 : Nat.Prime 3457 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 nilP)))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow3457E1 : sigma 1 3457 = 3458 := pp 3457 1 _ prime3457 rfl
private lemma prime22699 : Nat.Prime 22699 := by
  exact certify _ 12 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime13 (consP prime97 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow22699E1 : sigma 1 22699 = 22700 := pp 22699 1 _ prime22699 rfl
private lemma prime61681 : Nat.Prime 61681 := by
  exact certify _ 29 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime257 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow61681E1 : sigma 1 61681 = 61682 := pp 61681 1 _ prime61681 rfl
private lemma row141 : Row 141 658187236072319947224214497597645925070786165570225246640702585215691417980572013824359530496000 :=
  advance 139 _ 658187236072319947224214497597645925070786165570225246640702585215691417980572013824359530496000 row140
    (combine (combine (combine (combine pow2E75 pow3E18 rfl) (combine pow5E5 (combine pow7E6 pow11E2 rfl) rfl) rfl) (combine (combine pow17E4 (combine pow19E2 pow31E1 rfl) rfl) (combine pow41E3 (combine pow43E1 pow53E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow103E1 (combine pow107E1 pow127E1 rfl) rfl) (combine pow131E1 (combine pow191E1 pow193E1 rfl) rfl) rfl) (combine (combine pow617E1 (combine pow2801E1 pow3457E1 rfl) rfl) (combine pow19531E1 (combine pow22699E1 pow61681E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow29E3 : sigma 1 24389 = 25260 := pp 29 3 _ prime29 rfl
private lemma prime457 : Nat.Prime 457 := by norm_num
private lemma pow457E1 : sigma 1 457 = 458 := pp 457 1 _ prime457 rfl
private lemma prime30841 : Nat.Prime 30841 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime257 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow30841E1 : sigma 1 30841 = 30842 := pp 30841 1 _ prime30841 rfl
private lemma prime88741 : Nat.Prime 88741 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime17 (consP prime29 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow88741E1 : sigma 1 88741 = 88742 := pp 88741 1 _ prime88741 rfl
private lemma prime525313 : Nat.Prime 525313 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime19 nilP)))))))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow525313E1 : sigma 1 525313 = 525314 := pp 525313 1 _ prime525313 rfl
private lemma row142 : Row 142 4041597768496307690996733931347586745162500366629147610480946632300991193539847400267028889600000 :=
  advance 140 _ 4041597768496307690996733931347586745162500366629147610480946632300991193539847400267028889600000 row141
    (combine (combine (combine (combine pow2E40 (combine pow3E15 pow5E3 rfl) rfl) (combine pow7E4 (combine pow11E2 pow13E2 rfl) rfl) rfl) (combine (combine pow19E3 (combine pow29E3 pow31E1 rfl) rfl) (combine pow97E1 (combine pow103E1 pow127E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow227E1 (combine pow229E1 pow257E1 rfl) rfl) (combine pow457E1 (combine pow467E1 pow1597E1 rfl) rfl) rfl) (combine (combine pow4733E1 (combine pow30841E1 pow88741E1 rfl) rfl) (combine (combine pow174763E1 pow363889E1 rfl) (combine pow524287E1 pow525313E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E62 : sigma 1 4611686018427387904 = 9223372036854775807 := pp 2 62 _ prime2 rfl
private lemma pow421E1 : sigma 1 421 = 422 := pp 421 1 _ prime421 rfl
private lemma prime2203 : Nat.Prime 2203 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime367 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow2203E1 : sigma 1 2203 = 2204 := pp 2203 1 _ prime2203 rfl
private lemma prime44371 : Nat.Prime 44371 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime17 (consP prime29 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow44371E1 : sigma 1 44371 = 44372 := pp 44371 1 _ prime44371 rfl
private lemma row143 : Row 143 24925260127527794119323162678124360897092781265927027399357301813065582616590954422703379972096000 :=
  advance 141 _ 24925260127527794119323162678124360897092781265927027399357301813065582616590954422703379972096000 row142
    (combine (combine (combine (combine pow2E62 (combine pow3E9 pow5E5 rfl) rfl) (combine pow7E4 (combine pow13E3 pow17E2 rfl) rfl) rfl) (combine (combine pow19E2 (combine pow23E1 pow41E1 rfl) rfl) (combine pow43E1 (combine pow47E1 pow61E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow181E1 (combine pow193E1 pow229E1 rfl) rfl) (combine pow263E1 (combine pow421E1 pow2203E1 rfl) rfl) rfl) (combine (combine pow2801E1 (combine pow13367E1 pow36389E1 rfl) rfl) (combine (combine pow43691E1 pow44371E1 rfl) (combine pow262657E1 pow164511353E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow11E6 : sigma 1 1771561 = 1948717 := pp 11 6 _ prime11 rfl
private lemma prime211 : Nat.Prime 211 := by norm_num
private lemma pow211E1 : sigma 1 211 = 212 := pp 211 1 _ prime211 rfl
private lemma prime11093 : Nat.Prime 11093 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime47 (consP prime59 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow11093E1 : sigma 1 11093 = 11094 := pp 11093 1 _ prime11093 rfl
private lemma prime92737 : Nat.Prime 92737 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime7 (consP prime23 nilP)))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow92737E1 : sigma 1 92737 = 92738 := pp 92737 1 _ prime92737 rfl
private lemma prime1289 : Nat.Prime 1289 := by norm_num
private lemma prime649657 : Nat.Prime 649657 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime7 (consP prime1289 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow649657E1 : sigma 1 649657 = 649658 := pp 649657 1 _ prime649657 rfl
private lemma row144 : Row 144 172174694299392626327528968652657574611116741091994033466260977068285868593825427011617266073600000 :=
  advance 142 _ 172174694299392626327528968652657574611116741091994033466260977068285868593825427011617266073600000 row143
    (combine (combine (combine (combine pow2E36 (combine pow3E12 pow5E3 rfl) rfl) (combine (combine pow7E7 pow11E6 rfl) (combine pow13E1 pow17E1 rfl) rfl) rfl) (combine (combine pow19E1 (combine pow23E1 pow29E1 rfl) rfl) (combine (combine pow31E2 pow61E1 rfl) (combine pow73E1 pow97E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow127E2 (combine pow211E1 pow257E1 rfl) rfl) (combine (combine pow307E1 pow331E1 rfl) (combine pow337E1 pow467E1 rfl) rfl) rfl) (combine (combine (combine pow557E1 pow1213E1 rfl) (combine pow2801E1 pow11093E1 rfl) rfl) (combine (combine pow11939E1 pow15241E1 rfl) (combine pow92737E1 pow649657E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow43E4 : sigma 1 3418801 = 3500201 := pp 43 4 _ prime43 rfl
private lemma prime487 : Nat.Prime 487 := by norm_num
private lemma pow487E1 : sigma 1 487 = 488 := pp 487 1 _ prime487 rfl
private lemma prime521 : Nat.Prime 521 := by norm_num
private lemma pow521E1 : sigma 1 521 = 522 := pp 521 1 _ prime521 rfl
private lemma prime45319 : Nat.Prime 45319 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime13 (consP prime83 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow45319E1 : sigma 1 45319 = 45320 := pp 45319 1 _ prime45319 rfl
private lemma row145 : Row 145 1112127926070908270841824456480440007656541015493101155973406942818633725527702101357683015680000000 :=
  advance 143 _ 1112127926070908270841824456480440007656541015493101155973406942818633725527702101357683015680000000 row144
    (combine (combine (combine (combine pow2E37 (combine pow3E15 pow5E5 rfl) rfl) (combine pow7E4 (combine pow11E1 pow13E4 rfl) rfl) rfl) (combine (combine pow23E1 (combine pow29E1 pow31E2 rfl) rfl) (combine (combine pow37E1 pow43E4 rfl) (combine pow53E1 pow83E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow89E1 (combine pow199E1 pow223E1 rfl) rfl) (combine (combine pow331E1 pow467E1 rfl) (combine pow487E1 pow521E1 rfl) rfl) rfl) (combine (combine pow607E1 (combine pow1201E1 pow5419E1 rfl) rfl) (combine (combine pow7621E1 pow45319E1 rfl) (combine pow797161E1 pow616318177E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow103E2 : sigma 1 10609 = 10713 := pp 103 2 _ prime103 rfl
private lemma prime3500201 : Nat.Prime 3500201 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime5 (consP prime11 (consP prime37 (consP prime43 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma pow3500201E1 : sigma 1 3500201 = 3500202 := pp 3500201 1 _ prime3500201 rfl
private lemma row146 : Row 146 7558829131073260796420233565495337567459660659432826342775898254741299971674556361517459690645094400 :=
  advance 144 _ 7558829131073260796420233565495337567459660659432826342775898254741299971674556361517459690645094400 row145
    (combine (combine (combine (combine pow2E47 (combine pow3E17 pow5E7 rfl) rfl) (combine pow7E6 (combine pow11E1 pow13E1 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E2 pow29E1 rfl) rfl) (combine (combine pow31E1 pow37E1 rfl) (combine pow41E1 pow61E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow83E1 (combine pow103E2 pow193E1 rfl) rfl) (combine pow271E1 (combine pow331E1 pow601E1 rfl) rfl) rfl) (combine (combine pow2801E1 (combine pow30941E1 pow174763E1 rfl) rfl) (combine (combine pow398581E1 pow524287E1 rfl) (combine pow898423E1 pow3500201E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow97E2 : sigma 1 9409 = 9507 := pp 97 2 _ prime97 rfl
private lemma prime3571 : Nat.Prime 3571 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime7 (consP prime17 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow3571E1 : sigma 1 3571 = 3572 := pp 3571 1 _ prime3571 rfl
private lemma prime947 : Nat.Prime 947 := by norm_num
private lemma prime41669 : Nat.Prime 41669 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime11 (consP prime947 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime583367 : Nat.Prime 583367 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime41669 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow583367E1 : sigma 1 583367 = 583368 := pp 583367 1 _ prime583367 rfl
private lemma row147 : Row 147 47194746192020517174853879100967129990664482365556745616642365882520943441647500511634905974702080000 :=
  advance 145 _ 47194746192020517174853879100967129990664482365556745616642365882520943441647500511634905974702080000 row146
    (combine (combine (combine (combine pow2E56 (combine pow3E17 pow5E2 rfl) rfl) (combine pow7E6 (combine pow13E3 pow17E3 rfl) rfl) rfl) (combine (combine pow19E3 (combine pow29E1 pow31E1 rfl) rfl) (combine (combine pow37E1 pow43E1 rfl) (combine pow83E1 pow97E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow127E1 (combine pow191E1 pow241E1 rfl) rfl) (combine (combine pow257E1 pow313E1 rfl) (combine pow467E1 pow617E1 rfl) rfl) rfl) (combine (combine pow673E1 (combine pow757E1 pow3571E1 rfl) rfl) (combine (combine pow4733E1 pow43691E1 rfl) (combine pow112303E1 pow583367E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E53 : sigma 1 9007199254740992 = 18014398509481983 := pp 2 53 _ prime2 rfl
private lemma prime3169 : Nat.Prime 3169 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime11 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma pow3169E1 : sigma 1 3169 = 3170 := pp 3169 1 _ prime3169 rfl
private lemma row148 : Row 148 331288384364487081758365154365499219413105154204155020823596347308943196278881078401159049248768000000 :=
  advance 146 _ 331288384364487081758365154365499219413105154204155020823596347308943196278881078401159049248768000000 row147
    (combine (combine (combine (combine pow2E53 (combine pow3E14 pow5E4 rfl) rfl) (combine (combine pow7E4 pow11E4 rfl) (combine pow13E2 pow17E1 rfl) rfl) rfl) (combine (combine pow19E3 (combine pow29E2 pow31E1 rfl) rfl) (combine (combine pow37E1 pow43E1 rfl) (combine pow47E1 pow103E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow109E1 (combine pow157E1 pow181E1 rfl) rfl) (combine (combine pow223E1 pow263E1 rfl) (combine pow331E1 pow337E1 rfl) rfl) rfl) (combine (combine (combine pow379E1 pow757E1 rfl) (combine pow3169E1 pow4733E1 rfl) rfl) (combine (combine pow7019E1 pow32377E1 rfl) (combine pow524287E1 pow1212847E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E64 : sigma 1 18446744073709551616 = 36893488147419103231 := pp 2 64 _ prime2 rfl
private lemma pow13E8 : sigma 1 815730721 = 883708281 := pp 13 8 _ prime13 rfl
private lemma prime317 : Nat.Prime 317 := by norm_num
private lemma pow317E1 : sigma 1 317 = 318 := pp 317 1 _ prime317 rfl
private lemma prime87211 : Nat.Prime 87211 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime17 (consP prime19 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow87211E1 : sigma 1 87211 = 87212 := pp 87211 1 _ prime87211 rfl
private lemma row149 : Row 149 2131812792331787135886358356164707045906493811356377167338940266969475063777249590479513224122204160000 :=
  advance 147 _ 2131812792331787135886358356164707045906493811356377167338940266969475063777249590479513224122204160000 row148
    (combine (combine (combine (combine pow2E64 (combine pow3E14 pow5E6 rfl) rfl) (combine pow7E6 (combine pow11E6 pow13E8 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E3 pow61E1 rfl) rfl) (combine pow67E1 (combine pow71E1 pow73E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow79E1 (combine pow83E1 pow181E1 rfl) rfl) (combine pow263E1 (combine pow317E1 pow379E1 rfl) rfl) rfl) (combine (combine pow2801E1 (combine pow3221E1 pow4561E1 rfl) rfl) (combine pow16189E1 (combine pow87211E1 pow262657E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime991 : Nat.Prime 991 := by norm_num
private lemma prime21803 : Nat.Prime 21803 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime11 (consP prime991 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow21803E1 : sigma 1 21803 = 21804 := pp 21803 1 _ prime21803 rfl
private lemma prime733 : Nat.Prime 733 := by norm_num
private lemma prime1609669 : Nat.Prime 1609669 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime61 (consP prime733 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow1609669E1 : sigma 1 1609669 = 1609670 := pp 1609669 1 _ prime1609669 rfl
private lemma prime8620289 : Nat.Prime 8620289 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime151 (consP prime223 nilP)))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime2534364967 : Nat.Prime 2534364967 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime7 (consP prime8620289 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime145295143558111 : Nat.Prime 145295143558111 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime7 (consP prime7 (consP prime13 (consP prime2534364967 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma pow145295143558111E1 : sigma 1 145295143558111 = 145295143558112 := pp 145295143558111 1 _ prime145295143558111 rfl
private lemma row150 : Row 150 14574621451889783753957712227964867667271023016090575030343116119980274690335432435705774604288000000000 :=
  advance 148 _ 14574621451889783753957712227964867667271023016090575030343116119980274690335432435705774604288000000000 row149
    (combine (combine (combine (combine pow2E31 (combine pow3E12 pow5E4 rfl) rfl) (combine (combine pow7E2 pow11E4 rfl) (combine pow13E2 pow17E1 rfl) rfl) rfl) (combine (combine pow19E1 (combine pow29E1 pow31E2 rfl) rfl) (combine (combine pow37E1 pow43E1 rfl) (combine pow53E1 pow61E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow179E1 (combine pow181E1 pow467E1 rfl) rfl) (combine (combine pow1619E1 pow2281E1 rfl) (combine pow4561E1 pow4733E1 rfl) rfl) rfl) (combine (combine pow8191E1 (combine pow11939E1 pow19531E1 rfl) rfl) (combine (combine pow21803E1 pow45319E1 rfl) (combine pow1609669E1 pow145295143558111E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow5E9 : sigma 1 1953125 = 2441406 := pp 5 9 _ prime5 rfl
private lemma pow257E2 : sigma 1 66049 = 66307 := pp 257 2 _ prime257 rfl
private lemma prime160967 : Nat.Prime 160967 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime13 (consP prime41 (consP prime151 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow160967E1 : sigma 1 160967 = 160968 := pp 160967 1 _ prime160967 rfl
private lemma prime941 : Nat.Prime 941 := by norm_num
private lemma prime1823659 : Nat.Prime 1823659 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime17 (consP prime19 (consP prime941 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime1659529691 : Nat.Prime 1659529691 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime7 (consP prime13 (consP prime1823659 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime3319059383 : Nat.Prime 3319059383 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime1659529691 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime19914356299 : Nat.Prime 19914356299 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3319059383 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime238972275589 : Nat.Prime 238972275589 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime19914356299 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow238972275589E1 : sigma 1 238972275589 = 238972275590 := pp 238972275589 1 _ prime238972275589 rfl
private lemma row151 : Row 151 98271027036147956783511203607552375008875942988059629308135203138702622954877970102853625029905612800000 :=
  advance 149 _ 98271027036147956783511203607552375008875942988059629308135203138702622954877970102853625029905612800000 row150
    (combine (combine (combine (combine pow2E47 (combine pow3E22 pow5E9 rfl) rfl) (combine pow7E2 (combine pow11E3 pow13E2 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E4 pow23E1 rfl) rfl) (combine pow31E1 (combine pow61E1 pow71E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow79E1 (combine pow103E1 pow163E1 rfl) rfl) (combine pow199E1 (combine pow257E2 pow263E1 rfl) rfl) rfl) (combine (combine pow331E1 (combine pow2281E1 pow3221E1 rfl) rfl) (combine (combine pow65537E1 pow160967E1 rfl) (combine pow797161E1 pow238972275589E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow61E3 : sigma 1 226981 = 230764 := pp 61 3 _ prime61 rfl
private lemma prime353 : Nat.Prime 353 := by norm_num
private lemma pow353E1 : sigma 1 353 = 354 := pp 353 1 _ prime353 rfl
private lemma prime1087 : Nat.Prime 1087 := by norm_num
private lemma pow1087E1 : sigma 1 1087 = 1088 := pp 1087 1 _ prime1087 rfl
private lemma prime5367751 : Nat.Prime 5367751 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime5 (consP prime5 (consP prime17 (consP prime421 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime225445543 : Nat.Prime 225445543 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime5367751 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime23897227559 : Nat.Prime 23897227559 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime53 (consP prime225445543 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow23897227559E1 : sigma 1 23897227559 = 23897227560 := pp 23897227559 1 _ prime23897227559 rfl
private lemma row152 : Row 152 674376246388152526052819574578882781204795240983485770317991637846002525185901973347398768920407048192000 :=
  advance 150 _ 674376246388152526052819574578882781204795240983485770317991637846002525185901973347398768920407048192000 row151
    (combine (combine (combine (combine pow2E42 (combine pow3E17 pow5E5 rfl) rfl) (combine (combine pow7E2 pow11E3 rfl) (combine pow13E2 pow17E1 rfl) rfl) rfl) (combine (combine pow19E2 (combine pow31E1 pow41E1 rfl) rfl) (combine (combine pow47E1 pow61E3 rfl) (combine pow71E1 pow83E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow97E1 (combine pow151E1 pow163E1 rfl) rfl) (combine (combine pow179E1 pow241E1 rfl) (combine pow257E1 pow331E1 rfl) rfl) rfl) (combine (combine (combine pow353E1 pow521E1 rfl) (combine pow673E1 pow911E1 rfl) rfl) (combine (combine pow1087E1 pow398581E1 rfl) (combine pow1001523179E1 pow23897227559E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime311 : Nat.Prime 311 := by norm_num
private lemma pow311E1 : sigma 1 311 = 312 := pp 311 1 _ prime311 rfl
private lemma prime1861 : Nat.Prime 1861 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime31 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow1861E1 : sigma 1 1861 = 1862 := pp 1861 1 _ prime1861 rfl
private lemma prime640333 : Nat.Prime 640333 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime7 (consP prime7 (consP prime11 (consP prime11 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow640333E1 : sigma 1 640333 = 640334 := pp 640333 1 _ prime640333 rfl
private lemma row153 : Row 153 4802468902154030324380726357104079133164582405499407441241337391864280423521443665121745365997977600000000 :=
  advance 151 _ 4802468902154030324380726357104079133164582405499407441241337391864280423521443665121745365997977600000000 row152
    (combine (combine (combine (combine pow2E55 (combine pow3E22 pow5E3 rfl) rfl) (combine pow7E7 (combine pow11E2 pow13E1 rfl) rfl) rfl) (combine (combine pow17E2 (combine pow19E5 pow29E1 rfl) rfl) (combine (combine pow31E2 pow37E1 rfl) (combine pow41E1 pow43E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow59E1 (combine pow61E2 pow83E1 rfl) rfl) (combine (combine pow127E1 pow311E1 rfl) (combine pow337E1 pow431E1 rfl) rfl) rfl) (combine (combine pow617E1 (combine pow757E1 pow1861E1 rfl) rfl) (combine (combine pow9719E1 pow640333E1 rfl) (combine pow2099863E1 pow2384579E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow127E3 : sigma 1 2048383 = 2064640 := pp 127 3 _ prime127 rfl
private lemma prime2521 : Nat.Prime 2521 := by
  exact certify _ 17 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime7 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow2521E1 : sigma 1 2521 = 2522 := pp 2521 1 _ prime2521 rfl
private lemma row154 : Row 154 32204721105796625140972799924225076830257784678652613743250830968987453289302209835876628288172877414400000 :=
  advance 152 _ 32204721105796625140972799924225076830257784678652613743250830968987453289302209835876628288172877414400000 row153
    (combine (combine (combine (combine pow2E46 (combine pow3E20 pow5E8 rfl) rfl) (combine pow7E9 (combine pow11E2 pow13E6 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E3 pow29E1 rfl) rfl) (combine pow43E1 (combine pow47E1 pow61E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow97E1 (combine pow103E1 pow113E1 rfl) rfl) (combine pow127E3 (combine pow307E1 pow331E2 rfl) rfl) rfl) (combine (combine pow379E1 (combine pow1201E1 pow2521E1 rfl) rfl) (combine pow3613E1 (combine pow15790321E1 pow1001523179E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime1613 : Nat.Prime 1613 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime13 (consP prime31 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow1613E1 : sigma 1 1613 = 1614 := pp 1613 1 _ prime1613 rfl
private lemma row155 : Row 155 189534470968249140267414504717895564824366995104822855075838454532506996187259458137361402979237756928000000 :=
  advance 153 _ 189534470968249140267414504717895564824366995104822855075838454532506996187259458137361402979237756928000000 row154
    (combine (combine (combine (combine pow2E38 (combine pow3E7 pow5E5 rfl) rfl) (combine pow7E6 (combine pow11E3 pow13E4 rfl) rfl) rfl) (combine (combine pow19E4 (combine pow31E2 pow97E1 rfl) rfl) (combine (combine pow139E1 pow181E1 rfl) (combine pow191E1 pow601E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow829E1 (combine pow1093E1 pow1361E1 rfl) rfl) (combine pow1613E1 (combine pow2351E1 pow2801E1 rfl) rfl) rfl) (combine (combine pow4513E1 (combine pow5233E1 pow5801E1 rfl) rfl) (combine (combine pow368089E1 pow2384579E1 rfl) (combine pow5229043E1 pow13264529E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow269E1 : sigma 1 269 = 270 := pp 269 1 _ prime269 rfl
private lemma row156 : Row 156 1196255256556994009110414965603024894546701782786695305380477880538563430148529238653371215193922391244800000 :=
  advance 154 _ 1196255256556994009110414965603024894546701782786695305380477880538563430148529238653371215193922391244800000 row155
    (combine (combine (combine (combine pow2E37 (combine pow3E12 pow5E6 rfl) rfl) (combine (combine pow7E9 pow11E1 rfl) (combine pow13E1 pow29E1 rfl) rfl) rfl) (combine (combine (combine pow31E1 pow37E1 rfl) (combine pow41E1 pow43E1 rfl) rfl) (combine (combine pow61E2 pow79E1 rfl) (combine pow83E1 pow151E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow227E1 pow269E1 rfl) (combine pow331E1 pow467E1 rfl) rfl) (combine (combine pow547E1 pow911E1 rfl) (combine pow967E1 pow2617E1 rfl) rfl) rfl) (combine (combine (combine pow3613E1 pow4733E1 rfl) (combine pow8191E1 pow30941E1 rfl) rfl) (combine (combine pow36809E1 pow121369E1 rfl) (combine pow442151E1 pow1307261E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E25 : sigma 1 847288609443 = 1270932914164 := pp 3 25 _ prime3 rfl
private lemma pow191E2 : sigma 1 36481 = 36673 := pp 191 2 _ prime191 rfl
private lemma row157 : Row 157 8184534639359434974351398728164176664851722450236029970034228533698256361106239065537516193645470941184000000 :=
  advance 155 _ 8184534639359434974351398728164176664851722450236029970034228533698256361106239065537516193645470941184000000 row156
    (combine (combine (combine (combine pow2E64 (combine pow3E25 pow5E5 rfl) rfl) (combine pow7E4 (combine pow11E6 pow13E3 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E4 pow23E1 rfl) rfl) (combine (combine pow29E1 pow53E1 rfl) (combine pow83E1 pow89E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow97E1 (combine pow137E1 pow139E1 rfl) rfl) (combine pow191E2 (combine pow229E1 pow263E1 rfl) rfl) rfl) (combine (combine pow409E1 (combine pow683E1 pow2801E1 rfl) rfl) (combine (combine pow19531E1 pow174763E1 rfl) (combine pow524287E1 pow797161E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow398581E2 : sigma 1 158866813561 = 158867212143 := pp 398581 2 _ prime398581 rfl
private lemma row158 : Row 158 54288476419615147157907128068221877833963432132870370773637274649059748261874964905227396951923135625560064000 :=
  advance 156 _ 54288476419615147157907128068221877833963432132870370773637274649059748261874964905227396951923135625560064000 row157
    (combine (combine (combine (combine pow2E50 pow3E17 rfl) (combine pow5E6 (combine pow7E7 pow11E1 rfl) rfl) rfl) (combine (combine pow13E2 (combine pow17E1 pow19E2 rfl) rfl) (combine pow23E2 (combine pow31E3 pow41E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow43E1 (combine pow151E1 pow257E1 rfl) rfl) (combine pow467E1 (combine pow911E1 pow2801E1 rfl) rfl) rfl) (combine (combine pow8191E1 (combine pow43691E1 pow45319E1 rfl) rfl) (combine pow398581E2 (combine pow797161E1 pow145295143558111E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime1621 : Nat.Prime 1621 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime3 (consP prime5 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow1621E1 : sigma 1 1621 = 1622 := pp 1621 1 _ prime1621 rfl
private lemma prime32668561 : Nat.Prime 32668561 := by
  exact certify _ 19 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime17 (consP prime17 (consP prime157 nilP)))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow32668561E1 : sigma 1 32668561 = 32668562 := pp 32668561 1 _ prime32668561 rfl
private lemma row159 : Row 159 331365828664615278555517233757085328007413089890032031064035882309871932169184511607971337358754432344391680000 :=
  advance 157 _ 331365828664615278555517233757085328007413089890032031064035882309871932169184511607971337358754432344391680000 row158
    (combine (combine (combine (combine pow2E54 (combine pow3E13 pow5E3 rfl) rfl) (combine pow7E4 (combine pow11E3 pow13E3 rfl) rfl) rfl) (combine (combine pow19E4 (combine pow37E2 pow43E1 rfl) rfl) (combine pow61E1 (combine pow79E1 pow103E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow127E1 (combine pow331E1 pow467E1 rfl) rfl) (combine pow757E1 (combine pow1201E1 pow1621E1 rfl) rfl) rfl) (combine (combine pow2143E1 (combine pow11119E1 pow19531E1 rfl) rfl) (combine (combine pow131071E1 pow398581E1 rfl) (combine pow32668561E1 pow238972275589E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow67E2 : sigma 1 4489 = 4557 := pp 67 2 _ prime67 rfl
private lemma prime811 : Nat.Prime 811 := by norm_num
private lemma pow811E1 : sigma 1 811 = 812 := pp 811 1 _ prime811 rfl
private lemma prime19993 : Nat.Prime 19993 := by
  exact certify _ 10 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime7 (consP prime7 (consP prime17 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow19993E1 : sigma 1 19993 = 19994 := pp 19993 1 _ prime19993 rfl
private lemma row160 : Row 160 2298567700413689117723736819575296484507748955858773313874381293461593815547794069826921187960688845678182400000 :=
  advance 158 _ 2298567700413689117723736819575296484507748955858773313874381293461593815547794069826921187960688845678182400000 row159
    (combine (combine (combine (combine (combine pow2E61 pow3E6 rfl) (combine pow5E4 pow7E2 rfl) rfl) (combine (combine pow11E1 pow13E2 rfl) (combine pow17E2 pow19E3 rfl) rfl) rfl) (combine (combine (combine pow23E1 pow31E2 rfl) (combine pow43E1 pow61E1 rfl) rfl) (combine (combine pow67E2 pow83E1 rfl) (combine pow89E1 pow139E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow151E1 pow257E1 rfl) (combine pow379E1 pow547E1 rfl) rfl) (combine (combine pow601E1 pow617E1 rfl) (combine pow811E1 pow881E1 rfl) rfl) rfl) (combine (combine (combine pow911E1 pow1093E1 rfl) (combine pow2801E1 pow3191E1 rfl) rfl) (combine (combine pow3571E1 pow19993E1 rfl) (combine pow201961E1 pow23897227559E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow19E6 : sigma 1 47045881 = 49659541 := pp 19 6 _ prime19 rfl
private lemma prime769 : Nat.Prime 769 := by norm_num
private lemma pow769E1 : sigma 1 769 = 770 := pp 769 1 _ prime769 rfl
private lemma row161 : Row 161 15036079857783007973020047939730963035137587095831605556439235602426777547720065850622608854364279707291720089600 :=
  advance 159 _ 15036079857783007973020047939730963035137587095831605556439235602426777547720065850622608854364279707291720089600 row160
    (combine (combine (combine (combine pow2E45 (combine pow3E18 pow5E5 rfl) rfl) (combine pow7E9 (combine pow11E2 pow13E1 rfl) rfl) rfl) (combine (combine pow19E6 (combine pow29E1 pow31E2 rfl) rfl) (combine (combine pow43E2 pow47E1 rfl) (combine pow61E1 pow71E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow103E1 (combine pow137E1 pow181E1 rfl) rfl) (combine (combine pow307E1 pow311E1 rfl) (combine pow331E1 pow467E1 rfl) rfl) rfl) (combine (combine pow547E1 (combine pow769E1 pow1093E1 rfl) rfl) (combine (combine pow100981E1 pow640333E1 rfl) (combine pow715827883E1 pow2147483647E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E67 : sigma 1 147573952589676412928 = 295147905179352825855 := pp 2 67 _ prime2 rfl
private lemma prime701 : Nat.Prime 701 := by norm_num
private lemma pow701E1 : sigma 1 701 = 702 := pp 701 1 _ prime701 rfl
private lemma prime70841 : Nat.Prime 70841 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime7 (consP prime11 (consP prime23 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow70841E1 : sigma 1 70841 = 70842 := pp 70841 1 _ prime70841 rfl
private lemma row162 : Row 162 95562997054783817265746288941599528050373820153977512686115216225383075796346344893003124276764688001269760000000 :=
  advance 160 _ 95562997054783817265746288941599528050373820153977512686115216225383075796346344893003124276764688001269760000000 row161
    (combine (combine (combine (combine pow2E67 (combine pow3E13 pow5E2 rfl) rfl) (combine (combine pow7E7 pow11E3 rfl) (combine pow13E4 pow19E1 rfl) rfl) rfl) (combine (combine pow23E1 (combine pow31E2 pow47E1 rfl) rfl) (combine (combine pow59E1 pow83E1 rfl) (combine pow127E1 pow137E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow191E1 (combine pow331E1 pow547E1 rfl) rfl) (combine (combine pow631E1 pow701E1 rfl) (combine pow1597E1 pow2521E1 rfl) rfl) rfl) (combine (combine pow2801E1 (combine pow7213E1 pow70841E1 rfl) rfl) (combine (combine pow178481E1 pow363889E1 rfl) (combine pow2796203E1 pow3033169E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow137E2 : sigma 1 18769 = 18907 := pp 137 2 _ prime137 rfl
private lemma prime953 : Nat.Prime 953 := by norm_num
private lemma pow953E1 : sigma 1 953 = 954 := pp 953 1 _ prime953 rfl
private lemma prime5903 : Nat.Prime 5903 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime13 (consP prime227 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime11807 : Nat.Prime 11807 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime5903 nilP)) (by decide +kernel) (by decide +kernel)
private lemma pow11807E1 : sigma 1 11807 = 11808 := pp 11807 1 _ prime11807 rfl
private lemma prime26317 : Nat.Prime 26317 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime17 (consP prime43 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow26317E1 : sigma 1 26317 = 26318 := pp 26317 1 _ prime26317 rfl
private lemma row163 : Row 163 583126489241977229366649886806071621967609939637030380747803494668010396423348890454455390656488788352900792320000 :=
  advance 161 _ 583126489241977229366649886806071621967609939637030380747803494668010396423348890454455390656488788352900792320000 row162
    (combine (combine (combine (combine (combine pow2E55 pow3E16 rfl) (combine pow5E7 pow7E2 rfl) rfl) (combine (combine pow13E2 pow17E1 rfl) (combine pow23E1 pow31E1 rfl) rfl) rfl) (combine (combine (combine pow43E1 pow47E1 rfl) (combine pow61E1 pow79E1 rfl) rfl) (combine (combine pow83E1 pow97E1 rfl) (combine pow137E2 pow151E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow197E1 pow331E1 rfl) (combine pow467E1 pow547E1 rfl) rfl) (combine (combine pow953E1 pow1093E1 rfl) (combine pow1201E1 pow3607E1 rfl) rfl) rfl) (combine (combine (combine pow5419E1 pow11807E1 rfl) (combine pow26317E1 pow30941E1 rfl) rfl) (combine (combine pow36389E1 pow43331E1 rfl) (combine pow43691E1 pow131071E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E73 : sigma 1 9444732965739290427392 = 18889465931478580854783 := pp 2 73 _ prime2 rfl
private lemma pow3E24 : sigma 1 282429536481 = 423644304721 := pp 3 24 _ prime3 rfl
private lemma pow41E2 : sigma 1 1681 = 1723 := pp 41 2 _ prime41 rfl
private lemma prime13159 : Nat.Prime 13159 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime17 (consP prime43 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow13159E1 : sigma 1 13159 = 13160 := pp 13159 1 _ prime13159 rfl
private lemma row164 : Row 164 4552001718595677131815977286834225395885276917931750093909517348933701209523170903711157519005326398099359268864000 :=
  advance 162 _ 4552001718595677131815977286834225395885276917931750093909517348933701209523170903711157519005326398099359268864000 row163
    (combine (combine (combine (combine (combine pow2E73 pow3E24 rfl) (combine pow5E4 pow7E4 rfl) rfl) (combine (combine pow11E4 pow13E2 rfl) (combine pow17E1 pow19E2 rfl) rfl) rfl) (combine (combine (combine pow23E1 pow29E1 rfl) (combine pow31E1 pow37E1 rfl) rfl) (combine (combine pow41E2 pow43E1 rfl) (combine pow53E1 pow61E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow73E1 pow83E1 rfl) (combine pow113E1 pow127E1 rfl) rfl) (combine (combine pow137E1 pow157E1 rfl) (combine pow191E1 pow271E1 rfl) rfl) rfl) (combine (combine (combine pow313E1 pow331E1 rfl) (combine pow547E1 pow601E1 rfl) rfl) (combine (combine pow1213E1 pow1871E1 rfl) (combine pow13159E1 (combine pow34511E1 pow15790321E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E57 : sigma 1 144115188075855872 = 288230376151711743 := pp 2 57 _ prime2 rfl
private lemma prime1723 : Nat.Prime 1723 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime41 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow1723E1 : sigma 1 1723 = 1724 := pp 1723 1 _ prime1723 rfl
private lemma prime1777 : Nat.Prime 1777 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime37 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow1777E1 : sigma 1 1777 = 1778 := pp 1777 1 _ prime1777 rfl
private lemma prime8951 : Nat.Prime 8951 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime179 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow8951E1 : sigma 1 8951 = 8952 := pp 8951 1 _ prime8951 rfl
private lemma prime3911 : Nat.Prime 3911 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime17 (consP prime23 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime7823 : Nat.Prime 7823 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3911 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime391151 : Nat.Prime 391151 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime7823 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow391151E1 : sigma 1 391151 = 391152 := pp 391151 1 _ prime391151 rfl
private lemma prime116131 : Nat.Prime 116131 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime7 (consP prime7 (consP prime79 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime25781083 : Nat.Prime 25781083 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime37 (consP prime116131 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow25781083E1 : sigma 1 25781083 = 25781084 := pp 25781083 1 _ prime25781083 rfl
private lemma row165 : Row 165 33167664786894656994469011878309912915839818045884972257048221924447321967425562371602411307659615305417202073600000 :=
  advance 163 _ 33167664786894656994469011878309912915839818045884972257048221924447321967425562371602411307659615305417202073600000 row164
    (combine (combine (combine (combine (combine pow2E57 pow3E17 rfl) (combine pow5E3 pow7E3 rfl) rfl) (combine (combine pow11E4 pow13E1 rfl) (combine pow17E1 pow19E2 rfl) rfl) rfl) (combine (combine (combine pow23E1 pow31E1 rfl) (combine pow37E1 pow43E1 rfl) rfl) (combine (combine pow47E1 pow61E1 rfl) (combine pow71E1 pow79E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow83E1 pow127E1 rfl) (combine pow137E1 pow157E1 rfl) rfl) (combine (combine pow223E1 pow607E1 rfl) (combine pow719E1 pow1361E1 rfl) rfl) rfl) (combine (combine (combine pow1723E1 pow1777E1 rfl) (combine pow2801E1 pow3221E1 rfl) rfl) (combine (combine pow5801E1 pow8951E1 rfl) (combine pow391151E1 (combine pow25781083E1 pow616318177E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime373 : Nat.Prime 373 := by norm_num
private lemma pow373E1 : sigma 1 373 = 374 := pp 373 1 _ prime373 rfl
private lemma prime8221 : Nat.Prime 8221 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime137 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime920753 : Nat.Prime 920753 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime7 (consP prime8221 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow920753E1 : sigma 1 920753 = 920754 := pp 920753 1 _ prime920753 rfl
private lemma row166 : Row 166 221236468275498113231623523214214187861953569443970444742909163018540729849079324420947953396493225974510387200000000 :=
  advance 164 _ 221236468275498113231623523214214187861953569443970444742909163018540729849079324420947953396493225974510387200000000 row165
    (combine (combine (combine (combine pow2E75 (combine pow3E20 pow5E5 rfl) rfl) (combine (combine pow7E9 pow11E1 rfl) (combine pow13E2 pow19E3 rfl) rfl) rfl) (combine (combine pow23E1 (combine pow29E1 pow31E1 rfl) rfl) (combine (combine pow37E1 pow59E1 rfl) (combine pow79E1 pow127E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow179E1 (combine pow227E1 pow233E1 rfl) rfl) (combine (combine pow281E1 pow373E1 rfl) (combine pow431E1 pow467E1 rfl) rfl) rfl) (combine (combine (combine pow757E1 pow967E1 rfl) (combine pow1103E1 pow2089E1 rfl) rfl) (combine (combine pow3221E1 pow898423E1 rfl) (combine pow920753E1 pow3033169E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E26 : sigma 1 2541865828329 = 3812798742493 := pp 3 26 _ prime3 rfl
private lemma row167 : Row 167 1506611359443563102369471867486956879218581613236737192402226324190292397118778011198105269841238913967980544000000000 :=
  advance 165 _ 1506611359443563102369471867486956879218581613236737192402226324190292397118778011198105269841238913967980544000000000 row166
    (combine (combine (combine (combine pow2E53 (combine pow3E26 pow5E8 rfl) rfl) (combine (combine pow7E2 pow11E5 rfl) (combine pow13E3 pow17E3 rfl) rfl) rfl) (combine (combine pow19E3 (combine pow23E1 pow31E1 rfl) rfl) (combine (combine pow47E1 pow59E1 rfl) (combine pow61E1 pow179E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow181E1 (combine pow191E1 pow229E1 rfl) rfl) (combine (combine pow379E1 pow457E1 rfl) (combine pow1093E1 pow2801E1 rfl) rfl) rfl) (combine (combine pow5419E1 (combine pow43331E1 pow112303E1 rfl) rfl) (combine (combine pow174763E1 pow368089E1 rfl) (combine pow524287E1 pow525313E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E70 : sigma 1 1180591620717411303424 = 2361183241434822606847 := pp 2 70 _ prime2 rfl
private lemma prime8209 : Nat.Prime 8209 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime19 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma pow8209E1 : sigma 1 8209 = 8210 := pp 8209 1 _ prime8209 rfl
private lemma pow262657E2 : sigma 1 68988699649 = 68988962307 := pp 262657 2 _ prime262657 rfl
private lemma row168 : Row 168 9640603985631699171504456465062029154487464177678926777652410108378619464737722697842208601525269262889071411200000000 :=
  advance 166 _ 9640603985631699171504456465062029154487464177678926777652410108378619464737722697842208601525269262889071411200000000 row167
    (combine (combine (combine (combine pow2E70 (combine pow3E17 pow5E9 rfl) rfl) (combine (combine pow7E4 pow13E2 rfl) (combine pow17E1 pow19E5 rfl) rfl) rfl) (combine (combine pow23E2 (combine pow29E1 pow31E2 rfl) rfl) (combine (combine pow37E1 pow73E1 rfl) (combine pow109E1 pow157E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow181E1 (combine pow229E1 pow271E1 rfl) rfl) (combine (combine pow433E1 pow467E1 rfl) (combine pow547E1 pow757E1 rfl) rfl) rfl) (combine (combine pow829E1 (combine pow7019E1 pow8209E1 rfl) rfl) (combine (combine pow36809E1 pow43691E1 rfl) (combine pow87211E1 pow262657E2 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime821 : Nat.Prime 821 := by norm_num
private lemma pow821E1 : sigma 1 821 = 822 := pp 821 1 _ prime821 rfl
private lemma prime6091 : Nat.Prime 6091 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime7 (consP prime29 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow6091E1 : sigma 1 6091 = 6092 := pp 6091 1 _ prime6091 rfl
private lemma prime121789 : Nat.Prime 121789 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime17 (consP prime199 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow121789E1 : sigma 1 121789 = 121790 := pp 121789 1 _ prime121789 rfl
private lemma prime1609 : Nat.Prime 1609 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime67 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime228479 : Nat.Prime 228479 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime71 (consP prime1609 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow228479E1 : sigma 1 228479 = 228480 := pp 228479 1 _ prime228479 rfl
private lemma prime4273 : Nat.Prime 4273 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime89 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime17093 : Nat.Prime 17093 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime4273 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime48544121 : Nat.Prime 48544121 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime71 (consP prime17093 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow48544121E1 : sigma 1 48544121 = 48544122 := pp 48544121 1 _ prime48544121 rfl
private lemma prime7349 : Nat.Prime 7349 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime11 (consP prime167 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime212885833 : Nat.Prime 212885833 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime17 (consP prime71 (consP prime7349 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow212885833E1 : sigma 1 212885833 = 212885834 := pp 212885833 1 _ prime212885833 rfl
private lemma row169 : Row 169 67637299488644137024390102186237653316171842402336892284251932584960432415829280955486972129689761862364994469888000000 :=
  advance 167 _ 67637299488644137024390102186237653316171842402336892284251932584960432415829280955486972129689761862364994469888000000 row168
    (combine (combine (combine (combine pow2E32 (combine pow3E16 pow5E8 rfl) rfl) (combine (combine pow7E7 pow11E3 rfl) (combine pow13E4 pow17E1 rfl) rfl) rfl) (combine (combine (combine pow19E2 pow23E1 rfl) (combine pow31E2 pow37E2 rfl) rfl) (combine (combine pow61E1 pow71E1 rfl) (combine pow79E2 pow83E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow127E1 (combine pow137E1 pow331E2 rfl) rfl) (combine (combine pow379E1 pow409E1 rfl) (combine pow521E1 pow757E1 rfl) rfl) rfl) (combine (combine (combine pow821E1 pow2801E1 rfl) (combine pow6091E1 pow21803E1 rfl) rfl) (combine (combine pow121789E1 pow228479E1 rfl) (combine pow48544121E1 pow212885833E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow23E4 : sigma 1 279841 = 292561 := pp 23 4 _ prime23 rfl
private lemma prime283 : Nat.Prime 283 := by norm_num
private lemma pow283E1 : sigma 1 283 = 284 := pp 283 1 _ prime283 rfl
private lemma prime641 : Nat.Prime 641 := by norm_num
private lemma pow641E1 : sigma 1 641 = 642 := pp 641 1 _ prime641 rfl
private lemma prime761 : Nat.Prime 761 := by norm_num
private lemma prime1523 : Nat.Prime 1523 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime761 nilP)) (by decide +kernel) (by decide +kernel)
private lemma pow1523E1 : sigma 1 1523 = 1524 := pp 1523 1 _ prime1523 rfl
private lemma prime21149 : Nat.Prime 21149 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime17 (consP prime311 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow21149E1 : sigma 1 21149 = 21150 := pp 21149 1 _ prime21149 rfl
private lemma row170 : Row 170 465461770503538886424965852444827046069806102253816037780057481255312505461144750573173507649024376774747750400000000000 :=
  advance 168 _ 465461770503538886424965852444827046069806102253816037780057481255312505461144750573173507649024376774747750400000000000 row169
    (combine (combine (combine (combine (combine pow2E47 pow3E20 rfl) (combine pow5E6 pow7E8 rfl) rfl) (combine (combine pow11E1 pow17E1 rfl) (combine pow19E3 pow23E4 rfl) rfl) rfl) (combine (combine (combine pow29E1 pow31E2 rfl) (combine pow41E1 pow43E1 rfl) rfl) (combine (combine pow61E1 pow67E1 rfl) (combine pow79E1 (combine pow89E1 pow113E1 rfl) rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow127E1 pow137E1 rfl) (combine pow283E1 pow331E1 rfl) rfl) (combine (combine pow379E1 pow467E1 rfl) (combine pow641E1 pow719E1 rfl) rfl) rfl) (combine (combine (combine pow829E1 pow1201E1 rfl) (combine pow1523E1 pow1871E1 rfl) rfl) (combine (combine pow5233E1 pow21149E1 rfl) (combine pow30941E1 (combine pow34511E1 pow599479E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E29 : sigma 1 68630377364883 = 102945566047324 := pp 3 29 _ prime3 rfl
private lemma pow5E11 : sigma 1 48828125 = 61035156 := pp 5 11 _ prime5 rfl
private lemma prime292561 : Nat.Prime 292561 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime23 (consP prime53 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma pow292561E1 : sigma 1 292561 = 292562 := pp 292561 1 _ prime292561 rfl
private lemma row171 : Row 171 3309857957726206075973538800584204456042922048597717996573686822429677681024662728815564165126686908963714167629414400000 :=
  advance 169 _ 3309857957726206075973538800584204456042922048597717996573686822429677681024662728815564165126686908963714167629414400000 row170
    (combine (combine (combine (combine (combine pow2E58 pow3E29 rfl) (combine pow5E11 pow7E3 rfl) rfl) (combine (combine pow11E1 pow13E4 rfl) (combine pow17E2 pow19E3 rfl) rfl) rfl) (combine (combine (combine pow23E1 pow31E1 rfl) (combine pow37E1 pow47E1 rfl) rfl) (combine (combine pow71E1 pow83E2 rfl) (combine pow97E1 pow107E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow127E1 pow181E1 rfl) (combine pow191E1 pow241E1 rfl) rfl) (combine (combine pow257E1 pow331E1 rfl) (combine pow601E1 pow673E1 rfl) rfl) rfl) (combine (combine (combine pow719E1 pow1063E1 rfl) (combine pow1093E1 pow2141E1 rfl) rfl) (combine (combine pow2617E1 pow19531E1 rfl) (combine pow292561E1 pow368089E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E66 : sigma 1 73786976294838206464 = 147573952589676412927 := pp 2 66 _ prime2 rfl
private lemma prime1283 : Nat.Prime 1283 := by norm_num
private lemma prime7699 : Nat.Prime 7699 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime1283 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow7699E1 : sigma 1 7699 = 7700 := pp 7699 1 _ prime7699 rfl
private lemma row172 : Row 172 21606190539428519208049914142460947797411098795530317533759057428677153995306728989042890629550933863105750366578278400000 :=
  advance 170 _ 21606190539428519208049914142460947797411098795530317533759057428677153995306728989042890629550933863105750366578278400000 row171
    (combine (combine (combine (combine pow2E66 (combine pow3E16 pow5E5 rfl) rfl) (combine pow7E9 (combine pow11E5 pow13E3 rfl) rfl) rfl) (combine (combine pow17E2 (combine pow19E5 pow31E2 rfl) rfl) (combine (combine pow43E2 pow61E1 rfl) (combine pow83E1 pow181E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow257E1 (combine pow271E1 pow307E1 rfl) rfl) (combine pow337E1 (combine pow367E1 pow547E1 rfl) rfl) rfl) (combine (combine pow601E1 (combine pow4561E1 pow7699E1 rfl) rfl) (combine (combine pow30941E1 pow36809E1 rfl) (combine pow179951E1 pow3203431780337E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow7E11 : sigma 1 1977326743 = 2306881200 := pp 7 11 _ prime7 rfl
private lemma prime2677 : Nat.Prime 2677 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime223 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime193707721 : Nat.Prime 193707721 := by
  exact certify _ 59 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime67 (consP prime2677 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow193707721E1 : sigma 1 193707721 = 193707722 := pp 193707721 1 _ prime193707721 rfl
private lemma prime2551 : Nat.Prime 2551 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime5 (consP prime17 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime1423 : Nat.Prime 1423 := by norm_num
private lemma prime8539 : Nat.Prime 8539 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime1423 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime761838257287 : Nat.Prime 761838257287 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime29 (consP prime67 (consP prime2551 (consP prime8539 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow761838257287E1 : sigma 1 761838257287 = 761838257288 := pp 761838257287 1 _ prime761838257287 rfl
private lemma row173 : Row 173 148598293438045508577812287938372462793520520411845587386295615477254210435982309739846470233251392005962099368919040000000 :=
  advance 171 _ 148598293438045508577812287938372462793520520411845587386295615477254210435982309739846470233251392005962099368919040000000 row172
    (combine (combine (combine (combine pow2E39 (combine pow3E20 pow5E5 rfl) rfl) (combine (combine pow7E11 pow11E3 rfl) (combine pow13E3 pow17E2 rfl) rfl) rfl) (combine (combine pow19E1 (combine pow23E2 pow31E2 rfl) rfl) (combine (combine pow37E1 pow43E2 rfl) (combine pow127E1 pow137E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow163E1 (combine pow191E2 pow307E1 rfl) rfl) (combine (combine pow331E1 pow409E1 rfl) (combine pow631E1 pow1871E1 rfl) rfl) rfl) (combine (combine pow2281E1 (combine pow2801E1 pow34511E1 rfl) rfl) (combine (combine pow136193E1 pow145193E1 rfl) (combine pow193707721E1 pow761838257287E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime11321 : Nat.Prime 11321 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime283 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime67927 : Nat.Prime 67927 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime11321 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow67927E1 : sigma 1 67927 = 67928 := pp 67927 1 _ prime67927 rfl
private lemma prime1693 : Nat.Prime 1693 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime47 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime10159 : Nat.Prime 10159 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime1693 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime1401943 : Nat.Prime 1401943 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime23 (consP prime10159 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow1401943E1 : sigma 1 1401943 = 1401944 := pp 1401943 1 _ prime1401943 rfl
private lemma prime727 : Nat.Prime 727 := by norm_num
private lemma prime7450297 : Nat.Prime 7450297 := by
  exact certify _ 35 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime7 (consP prime61 (consP prime727 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow7450297E1 : sigma 1 7450297 = 7450298 := pp 7450297 1 _ prime7450297 rfl
private lemma row174 : Row 174 1047736251766663789144321150374834403369083216427362465250623579832072213465734876446333418051905466503768525934428160000000 :=
  advance 172 _ 1047736251766663789144321150374834403369083216427362465250623579832072213465734876446333418051905466503768525934428160000000 row173
    (combine (combine (combine (combine pow2E47 (combine pow3E14 pow5E7 rfl) rfl) (combine (combine pow7E7 pow11E2 rfl) (combine pow13E6 pow17E2 rfl) rfl) rfl) (combine (combine (combine pow19E2 pow23E1 rfl) (combine pow31E3 pow41E3 rfl) rfl) (combine (combine pow43E1 pow61E1 rfl) (combine pow79E2 pow83E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow163E1 (combine pow181E1 pow307E1 rfl) rfl) (combine (combine pow331E1 pow467E1 rfl) (combine pow631E1 pow719E1 rfl) rfl) rfl) (combine (combine (combine pow1093E1 pow3457E1 rfl) (combine pow22699E1 pow61681E1 rfl) rfl) (combine (combine pow67927E1 pow368089E1 rfl) (combine pow1401943E1 pow7450297E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow7E10 : sigma 1 282475249 = 329554457 := pp 7 10 _ prime7 rfl
private lemma pow13E7 : sigma 1 62748517 = 67977560 := pp 13 7 _ prime13 rfl
private lemma prime149 : Nat.Prime 149 := by norm_num
private lemma pow149E1 : sigma 1 149 = 150 := pp 149 1 _ prime149 rfl
private lemma prime5653 : Nat.Prime 5653 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime157 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow5653E1 : sigma 1 5653 = 5654 := pp 5653 1 _ prime5653 rfl
private lemma row175 : Row 175 7906076606368373944062309533881447669439643590609649906029295248396286269809403192382833568683106323321064679903592448000000 :=
  advance 173 _ 7906076606368373944062309533881447669439643590609649906029295248396286269809403192382833568683106323321064679903592448000000 row174
    (combine (combine (combine (combine (combine pow2E53 pow3E12 rfl) (combine pow5E7 pow7E10 rfl) rfl) (combine (combine pow11E4 pow13E7 rfl) (combine pow17E1 pow19E2 rfl) rfl) rfl) (combine (combine (combine pow23E1 pow29E2 rfl) (combine pow31E2 pow37E1 rfl) rfl) (combine (combine pow41E1 pow43E1 rfl) (combine pow79E1 (combine pow83E1 pow97E1 rfl) rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow127E1 pow149E1 rfl) (combine pow227E1 pow241E1 rfl) rfl) (combine (combine pow257E1 pow307E1 rfl) (combine pow313E1 pow547E1 rfl) rfl) rfl) (combine (combine (combine pow673E1 pow1087E1 rfl) (combine pow1201E1 pow1213E1 rfl) rfl) (combine (combine pow4561E1 pow5653E1 rfl) (combine pow30841E1 (combine pow36809E1 pow5229043E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime1123 : Nat.Prime 1123 := by norm_num
private lemma pow1123E1 : sigma 1 1123 = 1124 := pp 1123 1 _ prime1123 rfl
private lemma prime14281 : Nat.Prime 14281 := by
  exact certify _ 19 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime7 (consP prime17 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow14281E1 : sigma 1 14281 = 14282 := pp 14281 1 _ prime14281 rfl
private lemma prime13339 : Nat.Prime 13339 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime13 (consP prime19 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime293459 : Nat.Prime 293459 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime11 (consP prime13339 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow293459E1 : sigma 1 293459 = 293460 := pp 293459 1 _ prime293459 rfl
private lemma row176 : Row 176 50742571377894156396670661728209335749389795738251080341932728007092692519310790600503038990423492718866640626228356186112000 :=
  advance 174 _ 50742571377894156396670661728209335749389795738251080341932728007092692519310790600503038990423492718866640626228356186112000 row175
    (combine (combine (combine (combine pow2E53 (combine pow3E17 pow5E6 rfl) rfl) (combine (combine pow7E8 pow11E5 rfl) (combine pow13E2 pow17E2 rfl) rfl) rfl) (combine (combine (combine pow19E3 pow43E1 rfl) (combine pow67E1 pow73E1 rfl) rfl) (combine (combine pow127E1 pow137E1 rfl) (combine pow157E1 pow257E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow313E1 pow331E1 rfl) (combine pow337E1 pow409E1 rfl) rfl) (combine (combine pow601E1 pow607E1 rfl) (combine pow1123E1 pow2203E1 rfl) rfl) rfl) (combine (combine (combine pow2281E1 pow3221E1 rfl) (combine pow14281E1 pow87211E1 rfl) rfl) (combine (combine pow262657E1 pow293459E1 rfl) (combine pow797161E1 pow1307261E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow37E5 : sigma 1 69343957 = 71270178 := pp 37 5 _ prime37 rfl
private lemma row177 : Row 177 383378788466030599528415517125262745618985314248688027524012584078686939827599163962320045174491010449519259441491345408000000 :=
  advance 175 _ 383378788466030599528415517125262745618985314248688027524012584078686939827599163962320045174491010449519259441491345408000000 row176
    (combine (combine (combine (combine (combine pow2E47 pow3E15 rfl) (combine pow5E3 pow7E5 rfl) rfl) (combine (combine pow11E3 pow13E3 rfl) (combine pow17E1 pow19E6 rfl) rfl) rfl) (combine (combine (combine pow23E1 pow29E2 rfl) (combine pow37E5 pow41E1 rfl) rfl) (combine (combine pow43E2 pow61E1 rfl) (combine pow67E1 (combine pow73E2 pow79E1 rfl) rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow83E1 pow157E1 rfl) (combine pow163E1 pow179E1 rfl) rfl) (combine (combine pow181E1 pow193E1 rfl) (combine pow281E1 pow307E1 rfl) rfl) rfl) (combine (combine (combine pow683E1 pow757E1 rfl) (combine pow1063E1 pow11939E1 rfl) rfl) (combine (combine pow19531E1 pow21803E1 rfl) (combine pow87211E1 (combine pow262657E1 pow398581E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow17E5 : sigma 1 1419857 = 1508598 := pp 17 5 _ prime17 rfl
private lemma row178 : Row 178 2809701942883602903957363660627464515475995800172762033186184623517629302970056824258090618003494415683308320033628078735360000 :=
  advance 176 _ 2809701942883602903957363660627464515475995800172762033186184623517629302970056824258090618003494415683308320033628078735360000 row177
    (combine (combine (combine (combine pow2E56 (combine pow3E20 pow5E6 rfl) rfl) (combine (combine pow7E8 pow11E2 rfl) (combine pow13E4 pow17E5 rfl) rfl) rfl) (combine (combine (combine pow19E6 pow23E1 rfl) (combine pow31E2 pow41E2 rfl) rfl) (combine (combine pow43E2 pow47E1 rfl) (combine pow61E1 pow67E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow79E2 (combine pow97E2 pow193E1 rfl) rfl) (combine (combine pow199E1 pow241E1 rfl) (combine pow257E2 pow379E1 rfl) rfl) rfl) (combine (combine (combine pow617E1 pow631E1 rfl) (combine pow673E1 pow701E1 rfl) rfl) (combine (combine pow1801E1 pow11939E1 rfl) (combine pow21803E1 pow70841E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma row179 : Row 179 20250359167844271925372933101445269349338146583973412209948455130636503174731429869817686284353240702433885071175843840000000000 :=
  advance 177 _ 20250359167844271925372933101445269349338146583973412209948455130636503174731429869817686284353240702433885071175843840000000000 row178
    (combine (combine (combine (combine (combine pow2E28 pow3E19 rfl) (combine pow5E4 pow7E7 rfl) rfl) (combine (combine pow11E2 pow13E3 rfl) (combine pow17E1 (combine pow19E3 pow23E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow31E2 pow37E1 rfl) (combine pow43E1 pow53E1 rfl) rfl) (combine (combine pow61E1 pow79E2 rfl) (combine pow97E1 (combine pow103E1 pow199E1 rfl) rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow307E1 pow331E1 rfl) (combine pow337E1 pow631E1 rfl) rfl) (combine (combine pow701E1 pow1063E1 rfl) (combine pow1087E1 (combine pow1093E1 pow1723E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow3169E1 pow11807E1 rfl) (combine pow19531E1 pow30941E1 rfl) rfl) (combine (combine pow32377E1 pow70841E1 rfl) (combine pow368089E1 (combine pow524287E1 pow1212847E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E85 : sigma 1 38685626227668133590597632 = 77371252455336267181195263 := pp 2 85 _ prime2 rfl
private lemma pow5E10 : sigma 1 9765625 = 12207031 := pp 5 10 _ prime5 rfl
private lemma row180 : Row 180 139797249404933314080749389681014179483134810638067117658271884881466178804025537833070165911066558756711783765011784007680000000 :=
  advance 178 _ 139797249404933314080749389681014179483134810638067117658271884881466178804025537833070165911066558756711783765011784007680000000 row179
    (combine (combine (combine (combine pow2E85 (combine pow3E18 pow5E10 rfl) rfl) (combine (combine pow7E11 pow11E5 rfl) (combine pow13E5 pow17E3 rfl) rfl) rfl) (combine (combine (combine pow19E4 pow31E1 rfl) (combine pow41E1 pow43E1 rfl) rfl) (combine (combine pow61E1 pow71E1 rfl) (combine pow79E1 pow83E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow181E1 (combine pow191E1 pow233E1 rfl) rfl) (combine (combine pow257E1 pow317E1 rfl) (combine pow331E1 pow431E1 rfl) rfl) rfl) (combine (combine (combine pow547E1 pow1103E1 rfl) (combine pow1181E1 pow1201E1 rfl) rfl) (combine (combine pow2089E1 pow11807E1 rfl) (combine pow16189E1 pow36809E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime12207031 : Nat.Prime 12207031 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime11 (consP prime71 (consP prime521 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow12207031E1 : sigma 1 12207031 = 12207032 := pp 12207031 1 _ prime12207031 rfl
private lemma prime2932031007403 : Nat.Prime 2932031007403 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime7 (consP prime43 (consP prime127 (consP prime337 (consP prime5419 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma pow2932031007403E1 : sigma 1 2932031007403 = 2932031007404 := pp 2932031007403 1 _ prime2932031007403 rfl
private lemma row181 : Row 181 1006064280706481364667572490824925259861910624334511086841962438319903231033623045959408050478490359358923803729143529472000000000 :=
  advance 179 _ 1006064280706481364667572490824925259861910624334511086841962438319903231033623045959408050478490359358923803729143529472000000000 row180
    (combine (combine (combine (combine (combine pow2E59 pow3E25 rfl) (combine pow5E7 pow7E5 rfl) rfl) (combine (combine pow11E2 pow13E3 rfl) (combine pow19E3 pow23E1 rfl) rfl) rfl) (combine (combine (combine pow29E1 pow31E1 rfl) (combine pow37E1 pow41E1 rfl) rfl) (combine (combine pow43E2 pow53E1 rfl) (combine pow61E1 pow83E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow137E1 pow151E1 rfl) (combine pow157E1 pow181E1 rfl) rfl) (combine (combine pow197E1 pow409E1 rfl) (combine pow431E1 pow601E1 rfl) rfl) rfl) (combine (combine (combine pow911E1 pow1597E1 rfl) (combine pow1619E1 pow9719E1 rfl) rfl) (combine (combine pow363889E1 pow2099863E1 rfl) (combine pow12207031E1 pow2932031007403E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E60 : sigma 1 1152921504606846976 = 2305843009213693951 := pp 2 60 _ prime2 rfl
private lemma pow3E28 : sigma 1 22876792454961 = 34315188682441 := pp 3 28 _ prime3 rfl
private lemma prime571 : Nat.Prime 571 := by norm_num
private lemma prime9137 : Nat.Prime 9137 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime571 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow9137E1 : sigma 1 9137 = 9138 := pp 9137 1 _ prime9137 rfl
private lemma prime2991673 : Nat.Prime 2991673 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime37 (consP prime1123 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime8831418697 : Nat.Prime 8831418697 := by
  exact certify _ 15 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime41 (consP prime2991673 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow8831418697E1 : sigma 1 8831418697 = 8831418698 := pp 8831418697 1 _ prime8831418697 rfl
private lemma row182 : Row 182 7267854743989056958004208756704191168403718023495823797686959080818819227400520025053532288775304794563179088842397332589772800000 :=
  advance 180 _ 7267854743989056958004208756704191168403718023495823797686959080818819227400520025053532288775304794563179088842397332589772800000 row181
    (combine (combine (combine (combine pow2E60 (combine pow3E28 pow5E9 rfl) rfl) (combine (combine pow7E7 pow11E2 rfl) (combine pow13E4 pow17E2 rfl) rfl) rfl) (combine (combine pow19E5 (combine pow23E1 pow31E2 rfl) rfl) (combine (combine pow41E2 pow43E2 rfl) (combine pow47E1 pow61E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow79E1 (combine pow83E1 pow151E1 rfl) rfl) (combine (combine pow167E1 pow181E1 rfl) (combine pow313E1 pow331E2 rfl) rfl) rfl) (combine (combine pow631E1 (combine pow1321E1 pow9137E1 rfl) rfl) (combine (combine pow36389E1 pow398581E1 rfl) (combine pow797161E1 pow8831418697E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow761E1 : sigma 1 761 = 762 := pp 761 1 _ prime761 rfl
private lemma prime28537 : Nat.Prime 28537 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime29 (consP prime41 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow28537E1 : sigma 1 28537 = 28538 := pp 28537 1 _ prime28537 rfl
private lemma prime2213 : Nat.Prime 2213 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7 (consP prime79 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime252283 : Nat.Prime 252283 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime19 (consP prime2213 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow252283E1 : sigma 1 252283 = 252284 := pp 252283 1 _ prime252283 rfl
private lemma prime351397 : Nat.Prime 351397 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime43 (consP prime227 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime20381027 : Nat.Prime 20381027 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime29 (consP prime351397 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow20381027E1 : sigma 1 20381027 = 20381028 := pp 20381027 1 _ prime20381027 rfl
private lemma prime2305843009213693951 : Nat.Prime 2305843009213693951 := by
  exact certify _ 37 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime5 (consP prime7 (consP prime11 (consP prime13 (consP prime31 (consP prime41 (consP prime61 (consP prime151 (consP prime331 (consP prime1321 nilP)))))))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow2305843009213693951E1 : sigma 1 2305843009213693951 = 2305843009213693952 := pp 2305843009213693951 1 _ prime2305843009213693951 rfl
private lemma row183 : Row 183 47697187612417978818706280044212137239410723455261443689099888324386621683421065726413664370391888087434654081264054484175159296000 :=
  advance 181 _ 47697187612417978818706280044212137239410723455261443689099888324386621683421065726413664370391888087434654081264054484175159296000 row182
    (combine (combine (combine (combine (combine pow2E38 pow3E12 rfl) (combine pow5E5 pow7E8 rfl) rfl) (combine (combine pow11E1 pow13E2 rfl) (combine pow17E1 pow19E3 rfl) rfl) rfl) (combine (combine (combine pow23E1 pow59E1 rfl) (combine pow71E1 pow79E1 rfl) rfl) (combine (combine pow97E1 pow127E1 rfl) (combine pow157E1 pow307E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow331E1 pow521E1 rfl) (combine pow617E1 pow631E1 rfl) rfl) (combine (combine pow661E1 pow761E1 rfl) (combine pow1201E1 pow1213E1 rfl) rfl) rfl) (combine (combine (combine pow1523E1 pow1723E1 rfl) (combine pow5233E1 pow28537E1 rfl) rfl) (combine (combine pow30941E1 pow252283E1 rfl) (combine pow398581E1 (combine pow20381027E1 pow2305843009213693951E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E114 : sigma 1 20769187434139310514121985316880384 = 41538374868278621028243970633760767 := pp 2 114 _ prime2 rfl
private lemma pow79E3 : sigma 1 493039 = 499360 := pp 79 3 _ prime79 rfl
private lemma prime751 : Nat.Prime 751 := by norm_num
private lemma pow751E1 : sigma 1 751 = 752 := pp 751 1 _ prime751 rfl
private lemma prime1069 : Nat.Prime 1069 := by norm_num
private lemma pow1069E1 : sigma 1 1069 = 1070 := pp 1069 1 _ prime1069 rfl
private lemma prime16651 : Nat.Prime 16651 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime5 (consP prime37 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime99907 : Nat.Prime 99907 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime16651 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow99907E1 : sigma 1 99907 = 99908 := pp 99907 1 _ prime99907 rfl
private lemma row184 : Row 184 308910756221393327921427383159423689962895860508815849508434259350439570475031515308011818332100119782244569476685355366219776000000 :=
  advance 182 _ 308910756221393327921427383159423689962895860508815849508434259350439570475031515308011818332100119782244569476685355366219776000000 row183
    (combine (combine (combine (combine pow2E114 (combine pow3E22 pow5E3 rfl) rfl) (combine (combine pow7E5 pow11E1 rfl) (combine pow17E2 pow19E3 rfl) rfl) rfl) (combine (combine (combine pow29E1 pow31E1 rfl) (combine pow37E1 pow59E1 rfl) rfl) (combine (combine pow61E1 pow79E3 rfl) (combine pow83E1 pow103E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow127E2 pow181E1 rfl) (combine pow191E1 pow331E1 rfl) rfl) (combine (combine pow431E1 pow601E1 rfl) (combine pow607E1 pow617E1 rfl) rfl) rfl) (combine (combine (combine pow751E1 pow1063E1 rfl) (combine pow1069E1 pow2617E1 rfl) rfl) (combine (combine pow8191E1 pow99907E1 rfl) (combine pow121369E1 pow797161E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E76 : sigma 1 75557863725914323419136 = 151115727451828646838271 := pp 2 76 _ prime2 rfl
private lemma pow47E3 : sigma 1 103823 = 106080 := pp 47 3 _ prime47 rfl
private lemma prime3121 : Nat.Prime 3121 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime13 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow3121E1 : sigma 1 3121 = 3122 := pp 3121 1 _ prime3121 rfl
private lemma prime14951 : Nat.Prime 14951 := by
  exact certify _ 19 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime13 (consP prime23 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow14951E1 : sigma 1 14951 = 14952 := pp 14951 1 _ prime14951 rfl
private lemma prime24977 : Nat.Prime 24977 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime7 (consP prime223 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow24977E1 : sigma 1 24977 = 24978 := pp 24977 1 _ prime24977 rfl
private lemma prime1097 : Nat.Prime 1097 := by norm_num
private lemma prime4036961 : Nat.Prime 4036961 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime23 (consP prime1097 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma pow4036961E1 : sigma 1 4036961 = 4036962 := pp 4036961 1 _ prime4036961 rfl
private lemma prime6247 : Nat.Prime 6247 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime347 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime2473813 : Nat.Prime 2473813 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime11 (consP prime6247 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime1098372973 : Nat.Prime 1098372973 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime37 (consP prime2473813 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime2646507710984041 : Nat.Prime 2646507710984041 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime23 (consP prime97 (consP prime1098372973 nilP)))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow2646507710984041E1 : sigma 1 2646507710984041 = 2646507710984042 := pp 2646507710984041 1 _ prime2646507710984041 rfl
private lemma row185 : Row 185 2055621001788189557765596307198120468012929473665163780027810255282837412340360534138917571548519078820853056664554822428105113600000 :=
  advance 183 _ 2055621001788189557765596307198120468012929473665163780027810255282837412340360534138917571548519078820853056664554822428105113600000 row184
    (combine (combine (combine (combine pow2E76 (combine pow3E12 pow5E6 rfl) rfl) (combine pow7E5 (combine pow11E1 pow13E3 rfl) rfl) rfl) (combine (combine pow17E1 (combine pow19E4 pow31E2 rfl) rfl) (combine (combine pow43E2 pow47E3 rfl) (combine pow53E1 pow83E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow103E1 (combine pow107E1 pow181E1 rfl) rfl) (combine (combine pow229E1 pow307E1 rfl) (combine pow3121E1 pow5419E1 rfl) rfl) rfl) (combine (combine pow14951E1 (combine pow24977E1 pow178481E1 rfl) rfl) (combine (combine pow398581E1 pow4036961E1 rfl) (combine pow1001523179E1 pow2646507710984041E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow89E2 : sigma 1 7921 = 8011 := pp 89 2 _ prime89 rfl
private lemma prime8713 : Nat.Prime 8713 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime11 (consP prime11 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow8713E1 : sigma 1 8713 = 8714 := pp 8713 1 _ prime8713 rfl
private lemma prime672827 : Nat.Prime 672827 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime11 (consP prime17 (consP prime257 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow672827E1 : sigma 1 672827 = 672828 := pp 672827 1 _ prime672827 rfl
private lemma prime14015431 : Nat.Prime 14015431 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime11 (consP prime11 (consP prime11 (consP prime13 nilP)))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime151871210317 : Nat.Prime 151871210317 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime7 (consP prime43 (consP prime14015431 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow151871210317E1 : sigma 1 151871210317 = 151871210318 := pp 151871210317 1 _ prime151871210317 rfl
private lemma prime18199 : Nat.Prime 18199 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime337 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime1310329 : Nat.Prime 1310329 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime18199 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime13528921548413 : Nat.Prime 13528921548413 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime19 (consP prime73 (consP prime1861 (consP prime1310329 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime581283643249112959 : Nat.Prime 581283643249112959 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime7 (consP prime11 (consP prime31 (consP prime13528921548413 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow581283643249112959E1 : sigma 1 581283643249112959 = 581283643249112960 := pp 581283643249112959 1 _ prime581283643249112959 rfl
private lemma row186 : Row 186 13428952446746200368844279228967163919208432537846662724126010282355952375925630589335928062548372427787110822937487959130112000000000 :=
  advance 184 _ 13428952446746200368844279228967163919208432537846662724126010282355952375925630589335928062548372427787110822937487959130112000000000 row185
    (combine (combine (combine (combine pow2E38 (combine pow3E19 pow5E5 rfl) rfl) (combine (combine pow7E7 pow11E1 rfl) (combine pow13E3 pow17E3 rfl) rfl) rfl) (combine (combine pow19E2 (combine pow23E3 pow43E1 rfl) rfl) (combine (combine pow89E2 pow127E1 rfl) (combine pow151E2 pow181E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow197E1 (combine pow223E1 pow271E1 rfl) rfl) (combine (combine pow331E1 pow617E1 rfl) (combine pow631E1 pow911E1 rfl) rfl) rfl) (combine (combine pow8713E1 (combine pow19531E1 pow672827E1 rfl) rfl) (combine (combine pow797161E1 pow2384579E1 rfl) (combine pow151871210317E1 pow581283643249112959E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E65 : sigma 1 36893488147419103232 = 73786976294838206463 := pp 2 65 _ prime2 rfl
private lemma pow619E1 : sigma 1 619 = 620 := pp 619 1 _ prime619 rfl
private lemma prime4357 : Nat.Prime 4357 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime11 (consP prime11 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow4357E1 : sigma 1 4357 = 4358 := pp 4357 1 _ prime4357 rfl
private lemma prime8011 : Nat.Prime 8011 := by
  exact certify _ 14 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime89 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow8011E1 : sigma 1 8011 = 8012 := pp 8011 1 _ prime8011 rfl
private lemma prime816547 : Nat.Prime 816547 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime23 (consP prime61 (consP prime97 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime218834597 : Nat.Prime 218834597 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime67 (consP prime816547 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow218834597E1 : sigma 1 218834597 = 218834598 := pp 218834597 1 _ prime218834597 rfl
private lemma prime278639 : Nat.Prime 278639 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime127 (consP prime1097 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime3892029553 : Nat.Prime 3892029553 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime97 (consP prime278639 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma pow3892029553E1 : sigma 1 3892029553 = 3892029554 := pp 3892029553 1 _ prime3892029553 rfl
private lemma row187 : Row 187 92131238867689893690652114327726689233901900153219173188429821330987824490147355477918326891818288881688348672532732500707230351360000 :=
  advance 185 _ 92131238867689893690652114327726689233901900153219173188429821330987824490147355477918326891818288881688348672532732500707230351360000 row186
    (combine (combine (combine (combine pow2E65 (combine pow3E14 pow5E9 rfl) rfl) (combine (combine pow7E6 pow11E5 rfl) (combine pow13E3 pow17E2 rfl) rfl) rfl) (combine (combine (combine pow19E3 pow29E2 rfl) (combine pow31E1 pow53E1 rfl) rfl) (combine (combine pow61E1 pow79E2 rfl) (combine pow83E1 pow103E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow127E1 pow227E1 rfl) (combine pow257E1 pow347E1 rfl) rfl) (combine (combine pow619E1 pow1093E1 rfl) (combine pow1181E1 pow1201E1 rfl) rfl) rfl) (combine (combine (combine pow3613E1 pow4357E1 rfl) (combine pow8011E1 pow8191E1 rfl) rfl) (combine (combine pow121369E1 pow398581E1 rfl) (combine pow218834597E1 pow3892029553E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime1699 : Nat.Prime 1699 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime283 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow1699E1 : sigma 1 1699 = 1700 := pp 1699 1 _ prime1699 rfl
private lemma prime2003 : Nat.Prime 2003 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime11 (consP prime13 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow2003E1 : sigma 1 2003 = 2004 := pp 2003 1 _ prime2003 rfl
private lemma pow2179E1 : sigma 1 2179 = 2180 := pp 2179 1 _ prime2179 rfl
private lemma prime20857 : Nat.Prime 20857 := by
  exact certify _ 10 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime11 (consP prime79 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow20857E1 : sigma 1 20857 = 20858 := pp 20857 1 _ prime20857 rfl
private lemma prime2683 : Nat.Prime 2683 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime149 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime10733 : Nat.Prime 10733 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2683 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime21467 : Nat.Prime 21467 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime10733 nilP)) (by decide +kernel) (by decide +kernel)
private lemma pow21467E1 : sigma 1 21467 = 21468 := pp 21467 1 _ prime21467 rfl
private lemma prime2188993 : Nat.Prime 2188993 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime13 (consP prime877 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow2188993E1 : sigma 1 2188993 = 2188994 := pp 2188993 1 _ prime2188993 rfl
private lemma row188 : Row 188 700474465299663918497992690774753698728209840389317175589101703712620927845463165339965246302432168548575670741927098895564800000000000 :=
  advance 186 _ 700474465299663918497992690774753698728209840389317175589101703712620927845463165339965246302432168548575670741927098895564800000000000 row187
    (combine (combine (combine (combine (combine pow2E58 pow3E15 rfl) (combine pow5E4 pow7E7 rfl) rfl) (combine (combine pow11E3 pow13E4 rfl) (combine pow17E2 (combine pow19E3 pow23E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow29E2 pow31E2 rfl) (combine pow37E1 pow43E2 rfl) rfl) (combine (combine pow53E1 pow67E2 rfl) (combine pow71E1 (combine pow89E1 pow127E1 rfl) rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow139E1 pow181E1 rfl) (combine pow197E1 pow229E1 rfl) rfl) (combine (combine pow307E1 pow521E1 rfl) (combine pow547E1 (combine pow601E1 pow617E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow683E1 pow1699E1 rfl) (combine pow2003E1 (combine pow2179E1 pow4561E1 rfl) rfl) rfl) (combine (combine pow4733E1 pow20857E1 rfl) (combine pow21467E1 (combine pow599479E1 pow2188993E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E23 : sigma 1 94143178827 = 141214768240 := pp 3 23 _ prime3 rfl
private lemma prime1789 : Nat.Prime 1789 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime149 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow1789E1 : sigma 1 1789 = 1790 := pp 1789 1 _ prime1789 rfl
private lemma prime10429 : Nat.Prime 10429 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime11 (consP prime79 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow10429E1 : sigma 1 10429 = 10430 := pp 10429 1 _ prime10429 rfl
private lemma prime29581 : Nat.Prime 29581 := by
  exact certify _ 10 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime17 (consP prime29 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow29581E1 : sigma 1 29581 = 29582 := pp 29581 1 _ prime29581 rfl
private lemma row189 : Row 189 5435404357212495044441216163075961121321601615147515401354419186548019960795537979026837899093386650916537643292332369753124372480000000 :=
  advance 187 _ 5435404357212495044441216163075961121321601615147515401354419186548019960795537979026837899093386650916537643292332369753124372480000000 row188
    (combine (combine (combine (combine (combine pow2E61 pow3E23 rfl) (combine pow5E11 pow7E7 rfl) rfl) (combine (combine pow11E3 pow13E2 rfl) (combine pow17E2 (combine pow19E2 pow23E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow29E1 pow31E1 rfl) (combine pow37E1 pow41E1 rfl) rfl) (combine (combine pow43E1 pow61E1 rfl) (combine pow67E1 (combine pow71E1 pow103E1 rfl) rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow109E1 pow137E1 rfl) (combine pow167E1 pow181E1 rfl) rfl) (combine (combine pow193E1 pow263E1 rfl) (combine pow307E1 (combine pow331E1 pow631E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow1201E1 pow1789E1 rfl) (combine pow2141E1 pow2281E1 rfl) rfl) (combine (combine pow10429E1 pow29581E1 rfl) (combine pow30941E1 (combine pow179951E1 pow3203431780337E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow163E2 : sigma 1 26569 = 26733 := pp 163 2 _ prime163 rfl
private lemma pow601E2 : sigma 1 361201 = 361803 := pp 601 2 _ prime601 rfl
private lemma prime6481 : Nat.Prime 6481 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime3 (consP prime5 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow6481E1 : sigma 1 6481 = 6482 := pp 6481 1 _ prime6481 rfl
private lemma row190 : Row 190 38858687604597718297409731370943968768287683283652390812469785985384406081055377762040538123969552636924514772477488657069930184704000000 :=
  advance 188 _ 38858687604597718297409731370943968768287683283652390812469785985384406081055377762040538123969552636924514772477488657069930184704000000 row189
    (combine (combine (combine (combine pow2E65 (combine pow3E25 pow5E7 rfl) rfl) (combine (combine pow7E10 pow11E4 rfl) (combine pow13E4 pow17E2 rfl) rfl) rfl) (combine (combine (combine pow19E1 pow23E2 rfl) (combine pow31E2 pow41E1 rfl) rfl) (combine (combine pow61E2 pow73E1 rfl) (combine pow79E1 pow83E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow97E1 (combine pow127E1 pow149E1 rfl) rfl) (combine (combine pow163E2 pow179E1 rfl) (combine pow191E1 pow307E1 rfl) rfl) rfl) (combine (combine (combine pow601E2 pow1201E1 rfl) (combine pow2113E1 pow6481E1 rfl) rfl) (combine (combine pow136193E1 pow145193E1 rfl) (combine pow715827883E1 pow2147483647E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E72 : sigma 1 4722366482869645213696 = 9444732965739290427391 := pp 2 72 _ prime2 rfl
private lemma prime463 : Nat.Prime 463 := by norm_num
private lemma pow463E1 : sigma 1 463 = 464 := pp 463 1 _ prime463 rfl
private lemma prime773 : Nat.Prime 773 := by norm_num
private lemma prime9277 : Nat.Prime 9277 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime773 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow9277E1 : sigma 1 9277 = 9278 := pp 9277 1 _ prime9277 rfl
private lemma row191 : Row 191 247717507380570924640244038686476779770926767611329343361304022697731825065015325908694454258177659322023520024279643439759360000000000000 :=
  advance 189 _ 247717507380570924640244038686476779770926767611329343361304022697731825065015325908694454258177659322023520024279643439759360000000000000 row190
    (combine (combine (combine (combine (combine pow2E72 pow3E15 rfl) (combine pow5E6 pow7E11 rfl) rfl) (combine (combine pow11E1 pow13E3 rfl) (combine pow19E1 pow23E1 rfl) rfl) rfl) (combine (combine (combine pow37E1 pow59E1 rfl) (combine pow67E2 pow79E1 rfl) rfl) (combine (combine pow89E1 pow97E1 rfl) (combine pow151E1 pow307E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow313E1 pow331E1 rfl) (combine pow463E1 pow601E1 rfl) rfl) (combine (combine pow683E1 pow1123E1 rfl) (combine pow3221E1 pow3457E1 rfl) rfl) rfl) (combine (combine (combine pow9277E1 pow20857E1 rfl) (combine pow22699E1 pow30941E1 rfl) rfl) (combine (combine pow293459E1 pow398581E1 rfl) (combine pow599479E1 (combine pow797161E1 pow3033169E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow5E13 : sigma 1 1220703125 = 1525878906 := pp 5 13 _ prime5 rfl
private lemma prime4639 : Nat.Prime 4639 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime773 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow4639E1 : sigma 1 4639 = 4640 := pp 4639 1 _ prime4639 rfl
private lemma prime787 : Nat.Prime 787 := by norm_num
private lemma prime2298041 : Nat.Prime 2298041 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime73 (consP prime787 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow2298041E1 : sigma 1 2298041 = 2298042 := pp 2298041 1 _ prime2298041 rfl
private lemma prime105465631 : Nat.Prime 105465631 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime263 (consP prime13367 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime9361973132609 : Nat.Prime 9361973132609 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime19 (consP prime73 (consP prime105465631 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow9361973132609E1 : sigma 1 9361973132609 = 9361973132610 := pp 9361973132609 1 _ prime9361973132609 rfl
private lemma row192 : Row 192 1743509070236383346035292117811066755422206527803857676095126339728581841261223386432490052797035755222355219590049030859468570624000000000 :=
  advance 190 _ 1743509070236383346035292117811066755422206527803857676095126339728581841261223386432490052797035755222355219590049030859468570624000000000 row191
    (combine (combine (combine (combine (combine pow2E59 pow3E16 rfl) (combine pow5E13 pow7E10 rfl) rfl) (combine (combine pow11E1 pow13E2 rfl) (combine pow17E3 pow19E6 rfl) rfl) rfl) (combine (combine (combine pow29E1 pow31E1 rfl) (combine pow41E1 pow43E2 rfl) rfl) (combine (combine pow67E1 pow73E1 rfl) (combine pow83E1 pow157E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow179E1 pow181E1 rfl) (combine pow191E1 pow193E1 rfl) rfl) (combine (combine pow227E1 pow281E1 rfl) (combine pow439E1 pow617E1 rfl) rfl) rfl) (combine (combine (combine pow2141E1 pow4639E1 rfl) (combine pow10429E1 pow19531E1 rfl) rfl) (combine (combine pow43331E1 pow398581E1 rfl) (combine pow2298041E1 pow9361973132609E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E49 : sigma 1 562949953421312 = 1125899906842623 := pp 2 49 _ prime2 rfl
private lemma prime449 : Nat.Prime 449 := by norm_num
private lemma pow449E1 : sigma 1 449 = 450 := pp 449 1 _ prime449 rfl
private lemma prime3691 : Nat.Prime 3691 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime41 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow3691E1 : sigma 1 3691 = 3692 := pp 3691 1 _ prime3691 rfl
private lemma prime127669 : Nat.Prime 127669 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime10639 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow127669E1 : sigma 1 127669 = 127670 := pp 127669 1 _ prime127669 rfl
private lemma prime389621 : Nat.Prime 389621 := by
  exact certify _ 10 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime7 (consP prime11 (consP prime11 (consP prime23 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow389621E1 : sigma 1 389621 = 389622 := pp 389621 1 _ prime389621 rfl
private lemma row193 : Row 193 13300792329381381452644101335270455080266439556490304636760229453834874391065579574348727961754041542003958234190311227381514240000000000000 :=
  advance 191 _ 13300792329381381452644101335270455080266439556490304636760229453834874391065579574348727961754041542003958234190311227381514240000000000000 row192
    (combine (combine (combine (combine (combine pow2E49 pow3E23 rfl) (combine pow5E9 pow7E7 rfl) rfl) (combine (combine pow11E2 pow13E2 rfl) (combine pow17E3 (combine pow19E3 pow23E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow29E3 pow31E2 rfl) (combine pow37E1 pow41E1 rfl) rfl) (combine (combine pow47E1 pow61E2 rfl) (combine pow79E1 (combine pow97E1 pow103E1 rfl) rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow149E1 pow151E1 rfl) (combine pow157E1 pow257E1 rfl) rfl) (combine (combine pow331E1 pow449E1 rfl) (combine pow617E1 (combine pow631E1 pow701E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow1123E1 pow1321E1 rfl) (combine pow1871E1 (combine pow3691E1 pow19531E1 rfl) rfl) rfl) (combine (combine pow34511E1 pow70841E1 rfl) (combine pow127669E1 (combine pow293459E1 pow389621E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E68 : sigma 1 295147905179352825856 = 590295810358705651711 := pp 2 68 _ prime2 rfl
private lemma prime251 : Nat.Prime 251 := by norm_num
private lemma pow251E1 : sigma 1 251 = 252 := pp 251 1 _ prime251 rfl
private lemma prime4051 : Nat.Prime 4051 := by
  exact certify _ 10 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime5 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow4051E1 : sigma 1 4051 = 4052 := pp 4051 1 _ prime4051 rfl
private lemma prime2029 : Nat.Prime 2029 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime13 (consP prime13 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime8117 : Nat.Prime 8117 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2029 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime64937 : Nat.Prime 64937 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime8117 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow64937E1 : sigma 1 64937 = 64938 := pp 64937 1 _ prime64937 rfl
private lemma row194 : Row 194 99283253875379149338996477402787817565177246562622325530091652865502057184362592465725506602506740714764434108925009821520160454536803123200 :=
  advance 192 _ 99283253875379149338996477402787817565177246562622325530091652865502057184362592465725506602506740714764434108925009821520160454536803123200 row193
    (combine (combine (combine (combine (combine pow2E68 pow3E25 rfl) (combine pow5E13 pow7E5 rfl) rfl) (combine (combine pow11E2 pow13E6 rfl) (combine pow17E1 (combine pow19E4 pow29E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow31E1 pow41E1 rfl) (combine pow43E1 pow61E1 rfl) rfl) (combine (combine pow67E1 pow71E2 rfl) (combine pow73E2 (combine pow79E2 pow83E1 rfl) rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow97E1 pow103E1 rfl) (combine pow181E1 pow251E1 rfl) rfl) (combine (combine pow257E1 pow281E1 rfl) (combine pow331E1 (combine pow421E1 pow521E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow601E1 pow661E1 rfl) (combine pow719E1 (combine pow751E1 pow1201E1 rfl) rfl) rfl) (combine (combine pow1801E1 pow4051E1 rfl) (combine pow6481E1 (combine pow11807E1 pow64937E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow7E12 : sigma 1 13841287201 = 16148168401 := pp 7 12 _ prime7 rfl
private lemma prime1013 : Nat.Prime 1013 := by norm_num
private lemma pow1013E1 : sigma 1 1013 = 1014 := pp 1013 1 _ prime1013 rfl
private lemma prime108943 : Nat.Prime 108943 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime67 (consP prime271 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime10052678938039 : Nat.Prime 10052678938039 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime11 (consP prime23 (consP prime89 (consP prime683 (consP prime108943 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow10052678938039E1 : sigma 1 10052678938039 = 10052678938040 := pp 10052678938039 1 _ prime10052678938039 rfl
private lemma row195 : Row 195 703825730405101312604819169668015590642919893553903921443681786437868835575488859789244621892021573738837082702036260943672955520417792000000 :=
  advance 193 _ 703825730405101312604819169668015590642919893553903921443681786437868835575488859789244621892021573738837082702036260943672955520417792000000 row194
    (combine (combine (combine (combine (combine pow2E55 pow3E20 rfl) (combine pow5E2 pow7E12 rfl) rfl) (combine (combine pow11E1 pow13E2 rfl) (combine pow17E2 pow19E2 rfl) rfl) rfl) (combine (combine (combine pow29E2 pow31E1 rfl) (combine pow41E1 pow43E4 rfl) rfl) (combine (combine pow47E3 pow53E1 rfl) (combine pow79E1 pow83E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow137E1 pow151E1 rfl) (combine pow211E1 pow331E1 rfl) rfl) (combine (combine pow449E1 pow463E1 rfl) (combine pow601E1 pow911E1 rfl) rfl) rfl) (combine (combine (combine pow1013E1 pow1801E1 rfl) (combine pow5113E1 pow19531E1 rfl) rfl) (combine (combine pow178481E1 pow398581E1 rfl) (combine pow797161E1 (combine pow5229043E1 pow10052678938039E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E51 : sigma 1 2251799813685248 = 4503599627370495 := pp 2 51 _ prime2 rfl
private lemma prime853 : Nat.Prime 853 := by norm_num
private lemma pow853E1 : sigma 1 853 = 854 := pp 853 1 _ prime853 rfl
private lemma prime1151 : Nat.Prime 1151 := by norm_num
private lemma prime36833 : Nat.Prime 36833 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime1151 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma pow36833E1 : sigma 1 36833 = 36834 := pp 36833 1 _ prime36833 rfl
private lemma prime16148168401 : Nat.Prime 16148168401 := by
  exact certify _ 22 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime5 (consP prime7 (consP prime13 (consP prime19 (consP prime43 (consP prime181 nilP)))))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow16148168401E1 : sigma 1 16148168401 = 16148168402 := pp 16148168401 1 _ prime16148168401 rfl
private lemma row196 : Row 196 4739698247837396858935298744343877018618928353660853792917221840104641617013942985716519172950267461053664200740367054936898587201844019200000 :=
  advance 194 _ 4739698247837396858935298744343877018618928353660853792917221840104641617013942985716519172950267461053664200740367054936898587201844019200000 row195
    (combine (combine (combine (combine (combine pow2E51 pow3E16 rfl) (combine pow5E6 pow7E3 rfl) rfl) (combine (combine pow13E5 pow17E4 rfl) (combine pow19E5 pow23E1 rfl) rfl) rfl) (combine (combine (combine pow29E2 pow31E1 rfl) (combine pow43E2 pow53E2 rfl) rfl) (combine (combine pow61E1 pow67E1 rfl) (combine pow83E1 pow113E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow127E2 pow151E1 rfl) (combine pow197E1 pow257E1 rfl) rfl) (combine (combine pow307E1 pow421E1 rfl) (combine pow617E1 pow853E1 rfl) rfl) rfl) (combine (combine (combine pow1093E1 pow2557E1 rfl) (combine pow36833E1 pow368089E1 rfl) rfl) (combine (combine pow398581E1 pow1307261E1 rfl) (combine pow3500201E1 (combine pow15790321E1 pow16148168401E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow157E2 : sigma 1 24649 = 24807 := pp 157 2 _ prime157 rfl
private lemma prime709 : Nat.Prime 709 := by norm_num
private lemma pow709E1 : sigma 1 709 = 710 := pp 709 1 _ prime709 rfl
private lemma prime18427 : Nat.Prime 18427 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime37 (consP prime83 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime110563 : Nat.Prime 110563 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime18427 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow110563E1 : sigma 1 110563 = 110564 := pp 110563 1 _ prime110563 rfl
private lemma row197 : Row 197 33054659925320192005653563516383772110625005956551324268123835561015156086545688537344957001754512691989440499674648857988789634387148800000000 :=
  advance 195 _ 33054659925320192005653563516383772110625005956551324268123835561015156086545688537344957001754512691989440499674648857988789634387148800000000 row196
    (combine (combine (combine (combine (combine pow2E40 pow3E15 rfl) (combine pow5E5 pow7E9 rfl) rfl) (combine (combine pow11E3 pow13E1 rfl) (combine pow17E2 (combine pow19E3 pow29E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow31E1 pow43E1 rfl) (combine pow53E1 (combine pow61E2 pow67E1 rfl) rfl) rfl) (combine (combine pow103E2 pow127E1 rfl) (combine pow157E2 (combine pow211E1 pow409E1 rfl) rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow547E1 pow617E1 rfl) (combine pow631E1 (combine pow683E1 pow709E1 rfl) rfl) rfl) (combine (combine pow877E1 pow1279E1 rfl) (combine pow1361E1 (combine pow1613E1 pow1871E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow2731E1 pow5419E1 rfl) (combine pow5801E1 (combine pow8191E1 pow19531E1 rfl) rfl) rfl) (combine (combine pow34511E1 pow36809E1 rfl) (combine pow88741E1 (combine pow110563E1 pow583367E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E92 : sigma 1 4951760157141521099596496896 = 9903520314283042199192993791 := pp 2 92 _ prime2 rfl
private lemma prime8269 : Nat.Prime 8269 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime13 (consP prime53 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow8269E1 : sigma 1 8269 = 8270 := pp 8269 1 _ prime8269 rfl
private lemma row198 : Row 198 238649533463587659362625505731152984688014746051710780605301891306571372590993967479809616259113608333761047105767962245659043996672983040000000 :=
  advance 196 _ 238649533463587659362625505731152984688014746051710780605301891306571372590993967479809616259113608333761047105767962245659043996672983040000000 row197
    (combine (combine (combine (combine (combine pow2E92 pow3E22 rfl) (combine pow5E8 (combine pow7E2 pow11E2 rfl) rfl) rfl) (combine (combine pow13E2 pow17E2 rfl) (combine pow19E2 (combine pow31E1 pow41E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow53E1 pow61E1 rfl) (combine pow71E1 (combine pow79E1 pow97E1 rfl) rfl) rfl) (combine (combine pow103E1 pow109E1 rfl) (combine pow131E1 (combine pow137E1 pow181E1 rfl) rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow191E1 pow193E1 rfl) (combine pow211E1 (combine pow223E1 pow227E1 rfl) rfl) rfl) (combine (combine pow257E1 pow269E1 rfl) (combine pow271E1 (combine pow307E1 pow409E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow439E1 pow683E1 rfl) (combine pow719E1 (combine pow967E1 pow2801E1 rfl) rfl) rfl) (combine (combine pow3571E1 pow8269E1 rfl) (combine pow13367E1 (combine pow44371E1 pow164511353E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow827E1 : sigma 1 827 = 828 := pp 827 1 _ prime827 rfl
private lemma prime1277 : Nat.Prime 1277 := by norm_num
private lemma prime20261 : Nat.Prime 20261 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime1013 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime658812288653553079 : Nat.Prime 658812288653553079 := by
  exact certify _ 21 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime11 (consP prime31 (consP prime83 (consP prime151 (consP prime331 (consP prime1277 (consP prime20261 nilP)))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow658812288653553079E1 : sigma 1 658812288653553079 = 658812288653553080 := pp 658812288653553079 1 _ prime658812288653553079 rfl
private lemma row199 : Row 199 1716758740318260456464434389629954210854696087652096542201272907340235331598257523804028468745804863303969166082293944673182739441966550876160000 :=
  advance 197 _ 1716758740318260456464434389629954210854696087652096542201272907340235331598257523804028468745804863303969166082293944673182739441966550876160000 row198
    (combine (combine (combine (combine pow2E70 (combine pow3E23 pow5E7 rfl) rfl) (combine (combine pow7E8 pow11E6 rfl) (combine pow13E2 pow17E1 rfl) rfl) rfl) (combine (combine pow19E6 (combine pow23E1 pow31E2 rfl) rfl) (combine (combine pow41E1 pow43E1 rfl) (combine pow47E2 pow53E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow61E1 (combine pow97E1 pow127E1 rfl) rfl) (combine (combine pow257E1 pow307E1 rfl) (combine pow467E1 pow557E1 rfl) rfl) rfl) (combine (combine (combine pow827E1 pow829E1 rfl) (combine pow1723E1 pow11093E1 rfl) rfl) (combine (combine pow15241E1 pow1001523179E1 rfl) (combine pow2147483647E1 pow658812288653553079E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E21 : sigma 1 10460353203 = 15690529804 := pp 3 21 _ prime3 rfl
private lemma prime1907 : Nat.Prime 1907 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime953 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime3630929 : Nat.Prime 3630929 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime7 (consP prime17 (consP prime1907 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime350432068432741 : Nat.Prime 350432068432741 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime7 (consP prime23 (consP prime97 (consP prime103 (consP prime3630929 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma pow350432068432741E1 : sigma 1 350432068432741 = 350432068432742 := pp 350432068432741 1 _ prime350432068432741 rfl
private lemma row200 : Row 200 11782111056817074856248743032675177785726839981219936987891813215823712110144948884672639509280046679517844948494532084525106236850166353100800000 :=
  advance 198 _ 11782111056817074856248743032675177785726839981219936987891813215823712110144948884672639509280046679517844948494532084525106236850166353100800000 row199
    (combine (combine (combine (combine pow2E73 (combine pow3E21 pow5E4 rfl) rfl) (combine (combine pow7E6 pow11E2 rfl) (combine pow13E3 pow19E1 rfl) rfl) rfl) (combine (combine (combine pow23E1 pow31E2 rfl) (combine pow37E2 pow41E1 rfl) rfl) (combine (combine pow43E4 pow47E1 rfl) (combine pow61E2 pow73E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow83E1 (combine pow313E1 pow331E1 rfl) rfl) (combine (combine pow431E1 pow701E1 rfl) (combine pow1063E1 pow6481E1 rfl) rfl) rfl) (combine (combine (combine pow7621E1 pow45319E1 rfl) (combine pow70841E1 pow228479E1 rfl) rfl) (combine (combine pow2384579E1 pow48544121E1 rfl) (combine pow212885833E1 pow350432068432741E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime1427 : Nat.Prime 1427 := by norm_num
private lemma prime8563 : Nat.Prime 8563 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime1427 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow8563E1 : sigma 1 8563 = 8564 := pp 8563 1 _ prime8563 rfl
private lemma prime1657 : Nat.Prime 1657 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime23 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime7297429 : Nat.Prime 7297429 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime367 (consP prime1657 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime29189717 : Nat.Prime 29189717 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7297429 nilP))) (by decide +kernel) (by decide +kernel)
private lemma pow29189717E1 : sigma 1 29189717 = 29189718 := pp 29189717 1 _ prime29189717 rfl
private lemma row201 : Row 201 84144861881242513659868354527717591897437354746094463264773592198477766667281674259983931514660566173637587095549125950383913860764145182310400000 :=
  advance 199 _ 84144861881242513659868354527717591897437354746094463264773592198477766667281674259983931514660566173637587095549125950383913860764145182310400000 row200
    (combine (combine (combine (combine (combine pow2E46 pow3E18 rfl) (combine pow5E5 pow7E9 rfl) rfl) (combine (combine pow11E4 pow13E2 rfl) (combine pow17E2 (combine pow19E2 pow23E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow29E1 pow37E2 rfl) (combine pow67E2 pow71E1 rfl) rfl) (combine (combine pow83E1 pow97E1 rfl) (combine pow103E2 (combine pow113E1 pow157E1 rfl) rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow223E1 pow283E1 rfl) (combine pow331E1 pow463E1 rfl) rfl) (combine (combine pow661E1 pow701E1 rfl) (combine pow719E1 (combine pow1777E1 pow3613E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow3851E1 pow4733E1 rfl) (combine pow8563E1 pow11807E1 rfl) rfl) (combine (combine pow21149E1 pow3500201E1 rfl) (combine pow25781083E1 (combine pow29189717E1 pow616318177E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow7E14 : sigma 1 678223072849 = 791260251657 := pp 7 14 _ prime7 rfl
private lemma row202 : Row 202 578204188323611945504483116038159664416621330766998900530641376012657726232856277496235210629176387542213338941015927785484216529002529030144000000 :=
  advance 200 _ 578204188323611945504483116038159664416621330766998900530641376012657726232856277496235210629176387542213338941015927785484216529002529030144000000 row201
    (combine (combine (combine (combine (combine pow2E50 pow3E28 rfl) (combine pow5E5 pow7E14 rfl) rfl) (combine (combine pow11E1 pow13E2 rfl) (combine pow19E1 (combine pow29E2 pow31E2 rfl) rfl) rfl) rfl) (combine (combine (combine pow41E1 pow47E1 rfl) (combine pow61E1 pow67E1 rfl) rfl) (combine (combine pow71E1 pow79E2 rfl) (combine pow83E1 (combine pow107E1 pow127E2 rfl) rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow139E1 pow191E1 rfl) (combine pow199E1 pow263E1 rfl) rfl) (combine (combine pow281E1 pow307E1 rfl) (combine pow331E1 (combine pow1597E1 pow2141E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow2351E1 pow2801E1 rfl) (combine pow3221E1 (combine pow3571E1 pow4513E1 rfl) rfl) rfl) (combine (combine pow363889E1 pow583367E1 rfl) (combine pow898423E1 (combine pow920753E1 pow13264529E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow3E30 : sigma 1 205891132094649 = 308836698141973 := pp 3 30 _ prime3 rfl
private lemma pow59E2 : sigma 1 3481 = 3541 := pp 59 2 _ prime59 rfl
private lemma prime159871 : Nat.Prime 159871 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime73 (consP prime73 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow159871E1 : sigma 1 159871 = 159872 := pp 159871 1 _ prime159871 rfl
private lemma row203 : Row 203 4099304034677365944183178132353703619287121026456217323804710194663675872707155938023500373315675183834274175454207966692085042942710906880000000000 :=
  advance 201 _ 4099304034677365944183178132353703619287121026456217323804710194663675872707155938023500373315675183834274175454207966692085042942710906880000000000 row202
    (combine (combine (combine (combine (combine pow2E59 pow3E30 rfl) (combine pow5E6 pow7E11 rfl) rfl) (combine (combine pow11E2 pow13E1 rfl) (combine pow17E5 pow19E2 rfl) rfl) rfl) (combine (combine (combine pow31E3 pow37E1 rfl) (combine pow43E1 pow47E3 rfl) rfl) (combine (combine pow59E2 pow61E2 rfl) (combine pow67E1 pow83E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow103E1 pow109E1 rfl) (combine pow179E1 pow223E1 rfl) rfl) (combine (combine pow331E1 pow467E1 rfl) (combine pow2143E1 pow2801E1 rfl) rfl) rfl) (combine (combine (combine pow5419E1 pow11119E1 rfl) (combine pow28537E1 pow36389E1 rfl) rfl) (combine (combine pow112303E1 pow131071E1 rfl) (combine pow159871E1 (combine pow442151E1 pow20381027E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma pow2E86 : sigma 1 77371252455336267181195264 = 154742504910672534362390527 := pp 2 86 _ prime2 rfl
private lemma prime1249 : Nat.Prime 1249 := by norm_num
private lemma pow1249E1 : sigma 1 1249 = 1250 := pp 1249 1 _ prime1249 rfl
private lemma prime3541 : Nat.Prime 3541 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime59 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma pow3541E1 : sigma 1 3541 = 3542 := pp 3541 1 _ prime3541 rfl
private lemma prime102673 : Nat.Prime 102673 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime23 (consP prime31 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma pow102673E1 : sigma 1 102673 = 102674 := pp 102673 1 _ prime102673 rfl
private lemma prime4404047 : Nat.Prime 4404047 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime31 (consP prime251 (consP prime283 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma pow4404047E1 : sigma 1 4404047 = 4404048 := pp 4404047 1 _ prime4404047 rfl
private lemma row204 : Row 204 31003978181424388396501242775741158851510485830116225258185513776386221790160133994669035950381339797374674154242136918685599474852819265126400000000 :=
  advance 202 _ 31003978181424388396501242775741158851510485830116225258185513776386221790160133994669035950381339797374674154242136918685599474852819265126400000000 row203
    (combine (combine (combine (combine (combine pow2E86 pow3E20 rfl) (combine pow5E10 pow7E6 rfl) rfl) (combine (combine pow11E3 pow13E8 rfl) (combine pow17E3 (combine pow19E4 pow23E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow31E1 pow37E1 rfl) (combine pow41E1 pow43E1 rfl) rfl) (combine (combine pow61E1 pow67E1 rfl) (combine pow83E1 (combine pow89E1 pow97E1 rfl) rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow127E1 pow139E1 rfl) (combine pow151E1 pow181E1 rfl) rfl) (combine (combine pow271E1 pow307E1 rfl) (combine pow331E1 (combine pow467E1 pow683E1 rfl) rfl) rfl) rfl) (combine (combine (combine pow751E1 pow1213E1 rfl) (combine pow1249E1 (combine pow1321E1 pow3541E1 rfl) rfl) rfl) (combine (combine pow7019E1 pow19531E1 rfl) (combine pow99907E1 (combine pow102673E1 pow4404047E1 rfl) rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)
private lemma prime359 : Nat.Prime 359 := by norm_num
private lemma pow359E1 : sigma 1 359 = 360 := pp 359 1 _ prime359 rfl
private lemma prime4177 : Nat.Prime 4177 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime29 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow4177E1 : sigma 1 4177 = 4178 := pp 4177 1 _ prime4177 rfl
private lemma prime4217 : Nat.Prime 4217 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime17 (consP prime31 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime51871 : Nat.Prime 51871 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime7 (consP prime13 (consP prime19 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime9857737155463 : Nat.Prime 9857737155463 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime29 (consP prime37 (consP prime4217 (consP prime51871 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma pow9857737155463E1 : sigma 1 9857737155463 = 9857737155464 := pp 9857737155463 1 _ prime9857737155463 rfl
private lemma row205 : Row 205 218251291344688337095007534911885037110665802765022606148560728115443656888951336670500652969206607228386224165755988566826333918810331427110912000000 :=
  advance 203 _ 218251291344688337095007534911885037110665802765022606148560728115443656888951336670500652969206607228386224165755988566826333918810331427110912000000 row204
    (combine (combine (combine (combine (combine pow2E68 pow3E18 rfl) (combine pow5E8 pow7E9 rfl) rfl) (combine (combine pow11E5 pow13E5 rfl) (combine pow17E2 pow19E5 rfl) rfl) rfl) (combine (combine (combine pow23E1 pow29E2 rfl) (combine pow31E1 pow47E1 rfl) rfl) (combine (combine pow61E2 pow83E1 rfl) (combine pow151E1 pow233E1 rfl) rfl) rfl) rfl) (combine (combine (combine (combine pow257E1 pow359E1 rfl) (combine pow439E1 pow607E1 rfl) rfl) (combine (combine pow661E1 pow911E1 rfl) (combine pow1093E1 pow1103E1 rfl) rfl) rfl) (combine (combine (combine pow2089E1 pow4177E1 rfl) (combine pow4733E1 pow24977E1 rfl) rfl) (combine (combine pow368089E1 pow1609669E1 rfl) (combine pow12207031E1 pow9857737155463E1 rfl) rfl) rfl) rfl) rfl) rfl rfl (by unfold Good; decide +kernel)


/-- Lower bound using only a small squarefree divisor of m. -/
private lemma comparison (n m d : ℕ) (S : Finset ℕ) (c : ℝ) (pos : 0 < m)
    (hm : d ∣ m) (hs : ∀ p ∈ S, p.Prime ∧ p ∣ d)
    (hn : Real.log n < c) (h : c / 2 ≤ ∏ p ∈ S, (1 + (p : ℝ)⁻¹)) :
    (1 / 2 : ℝ) * Real.log n < ∏ p ∈ m.primeFactors, (1 + (p : ℝ)⁻¹) := by
  have sub : S ⊆ m.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hs p hp).1, dvd_trans (hs p hp).2 hm, pos.ne'⟩
  apply lt_of_lt_of_le (b := ∏ p ∈ S, (1 + (p : ℝ)⁻¹))
  · linarith only [hn, h]
  · exact Finset.prod_le_prod_of_subset_of_one_le sub (fun i _ => by positivity)
      (fun i _ _ => le_add_of_nonneg_right (by positivity))

private lemma sufficient (n m : ℕ) (lo : 55 < n) (hi : n ≤ 205) (good : Good n m) :
    (1 / 2 : ℝ) * Real.log n < ∏ p ∈ m.primeFactors, (1 + (p : ℝ)⁻¹) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rcases good with ⟨pos, old | h | ⟨small, h⟩⟩
  · omega
  · have ln : Real.log n < 5.4 := by
      have le : (n:ℝ) ≤ (2 * 3)^3 := by norm_num; exact_mod_cast (by omega : n ≤ 216)
      have hlog := Real.log_le_log np le
      rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)] at hlog
      push_cast at hlog
      linarith only [hlog, Real.log_two_lt_d9, Real.log_three_lt_d9]
    exact comparison n m 210 {2,3,5,7} 5.4 pos h (by decide) ln (by norm_num [Finset.prod_insert])
  · have ln : Real.log n < 4.7 := by
      have le : (n:ℝ) ≤ (2 * 5)^2 := by norm_num; exact_mod_cast (by omega : n ≤ 100)
      have hlog := Real.log_le_log np le
      rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)] at hlog
      push_cast at hlog
      linarith only [hlog, Real.log_two_lt_d9, Real.log_five_lt_d9]
    rcases h with h | h | h
    · exact comparison n m 30 {2,3,5} 4.7 pos h (by decide) ln (by norm_num [Finset.prod_insert])
    · exact comparison n m 462 {2,3,7,11} 4.7 pos h (by decide) ln (by norm_num [Finset.prod_insert])
    · exact comparison n m 546 {2,3,7,13} 4.7 pos h (by decide) ln (by norm_num [Finset.prod_insert])

end DivisorOrbit

theorem OMA.solution : OMA.R_oeis_a007497_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n lo hi _
  exact DivisorOrbit.sufficient n _ lo hi (DivisorOrbit.row205.2 n (by omega) hi)
