import OMAReductions.R_oeis_a088643_R1_H1_R1_H1_R1_H2_R1

-- Credit: @Falcury

/-!
### Prime-sum rows through 604

The invariant, termination argument, factorial sieve and maximality proof
are adapted from the even-row check through 302 in
https://github.com/lefttosolve2/open-math-agents/blob/dbe25efc2d6ce1d8e062cab06c38679cb580268d/proofs/oeis-a088643.R1.H1.R1.H1.R1.H1.lean
which in turn cites proofs/oeis-a088643.R1.H2.R1.H1.R1.H1.lean.

Here we verify every positive starting label through 604. To keep the
kernel computation small, high finds the top set bit by ten successive
binary decisions. The logical model of log2 uses one division per bit.
The table covers every possible sum, with each entry certified below.
OEIS A088643 reports numerical verification on a larger range.
-/

open Finset (Icc)

namespace PrimeRows604

open OMA.S_oeis_a088643 (next build row)
open OMA.R_oeis_a088643_R1_H1_R1 (next_eq_of_best)

private def primes : ℕ := 34573613022533132093117860625445820757832169259648195037287395245141046623929170551919776865573341298081032548222143257552236073235164773586787299766248825434176364671697651035820896367431925993702085203047781460133691748417331251637881647320984448315172974061638769781174693390278791649582165925182736834045797558748922323300348459470223098146917142514635516076

/-- Above 34, every composite through 1208 shares a divisor with 34 factorial. -/
private theorem prime_bit (i : ℕ) (hi : i ≤ 1208) :
    primes.testBit i = true ↔ i.Prime := by
  have cert : ∀ j : Fin 1209, primes.testBit j.val = true ↔
      if j.val ≤ 34 then j.val.Prime else j.val.Coprime (Nat.factorial 34) := by
    decide +kernel
  have h := cert ⟨i, by omega⟩
  dsimp only at h
  rw [h]
  split_ifs with small
  · rfl
  · refine ⟨fun hc => Nat.prime_def_le_sqrt.2 ⟨by omega, ?_⟩,
        fun hp => hp.coprime_factorial_of_lt (by omega)⟩
    intro d hd hle hdvd
    have hs : i.sqrt < 35 := Nat.sqrt_lt.2 (by omega)
    have hfac : d ∣ Nat.factorial 34 := Nat.dvd_factorial (by omega) (by omega)
    have := Nat.eq_one_of_dvd_coprimes hc hdvd hfac
    omega

/-- Binary search among the low 2^k positions, inspecting the upper half first. -/
private def high (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun j prev u =>
      let t := 1 <<< j
      let v := u >>> t
      if v = 0 then prev u else t + prev v) k

private theorem high_eq (k u : ℕ) (hu : u ≠ 0) (h : u.log2 < 2 ^ k) :
    high k u = u.log2 := by
  induction k generalizing u with
  | zero =>
    change 0 = u.log2
    rw [Nat.pow_zero] at h
    omega
  | succ k ih =>
    let t := 1 <<< k
    let v := u >>> t
    have ht : t = 2 ^ k := by simp [t, Nat.shiftLeft_eq]
    have hv : v = u / 2 ^ t := Nat.shiftRight_eq_div_pow _ _
    change (if v = 0 then high k u else t + high k v) = u.log2
    split_ifs with e
    · apply ih u hu
      rw [← ht, Nat.log2_lt hu]
      exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos t) (hv.symm.trans e)
    · have shift : t + v.log2 = u.log2 := by
        apply le_antisymm
        · rw [Nat.le_log2 hu, Nat.pow_add, Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).mp
            ((Nat.le_log2 e).mp le_rfl |>.trans_eq hv : 2 ^ v.log2 ≤ u / 2 ^ t)
        · apply Nat.le_of_lt_succ
          rw [Nat.log2_lt hu, Nat.succ_eq_add_one, Nat.add_assoc, Nat.pow_add, Nat.mul_comm]
          exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).mp
            (by rw [← hv]; exact Nat.lt_log2_self)
      rw [Nat.pow_succ] at h
      rw [ih v e (by omega), shift]

private def walk (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun a _ => decide (a = 0))
    (fun _ prev a x =>
      let choices := a &&& (primes >>> x)
      if choices = 0 then decide (a = 0)
      else prev (a ^^^ (1 <<< (high 10 choices))) (high 10 choices)) fuel

private theorem walk_succ (k a x : ℕ) :
    walk (k+1) a x =
      if (a &&& (primes >>> x)) = 0 then decide (a = 0)
      else let y := high 10 (a &&& (primes >>> x))
           walk k (a ^^^ (1 <<< y)) y := by rfl

private def initial (n : ℕ) : ℕ := ((1 <<< n) - 1) ^^^ 1

private def Available (n a : ℕ) (r : List ℕ) : Prop :=
  ∀ i : ℕ, a.testBit i = true ↔ 1 ≤ i ∧ i < n ∧ i ∉ r

private theorem finished {n a : ℕ} {r : List ℕ} (fuel : ℕ) (top : n ∈ r)
    (inside : ∀ i ∈ r, 1 ≤ i ∧ i ≤ n) (free : Available n a r) (ha : a = 0) :
    (build n fuel r).toFinset = Icc 1 n := by
  have used (i : ℕ) (pos : 1 ≤ i) (lt : i < n) : i ∈ r := by
    by_contra h
    have := (free i).2 ⟨pos, lt, h⟩
    simp [ha] at this
  have stop : next n r = none := by
    unfold next
    rw [List.head?_filter, List.find?_eq_none]
    intro i hi
    have lt := List.mem_range.1 (List.mem_reverse.1 hi)
    by_cases pos : 1 ≤ i
    · simp [used i pos lt]
    · simp [pos]
  have same : build n fuel r = r := by cases fuel <;> simp [build, stop]
  rw [same]
  ext i
  rw [List.mem_toFinset, Finset.mem_Icc]
  refine ⟨inside i, ?_⟩
  rintro ⟨pos, le⟩
  rcases le.eq_or_lt with rfl | lt
  · exact top
  · exact used i pos lt

private theorem sound {n : ℕ} (hn : n ≤ 604) (fuel a x : ℕ) (r : List ℕ)
    (hx : x ≤ n) (last : r.getLast! = x) (top : n ∈ r)
    (inside : ∀ i ∈ r, 1 ≤ i ∧ i ≤ n) (free : Available n a r)
    (ok : walk fuel a x = true) :
    (build n fuel r).toFinset = Icc 1 n := by
  induction fuel generalizing a x r with
  | zero =>
    change decide (a = 0) = true at ok
    exact finished 0 top inside free (of_decide_eq_true ok)
  | succ k ih =>
    let b := a &&& (primes >>> x)
    have good (i : ℕ) :
        b.testBit i = true ↔ 1 ≤ i ∧ i < n ∧ i ∉ r ∧ (i + r.getLast!).Prime := by
      unfold b
      rw [Nat.testBit_and, Bool.and_eq_true, free i, Nat.testBit_shiftRight, last]
      by_cases hi : i < n
      · rw [prime_bit (x + i) (by omega), Nat.add_comm x i]
        tauto
      · simp [hi]
    by_cases empty : b = 0
    · rw [walk_succ, if_pos empty] at ok
      exact finished (k + 1) top inside free (of_decide_eq_true ok)
    let y := b.log2
    obtain ⟨yp, yn, fresh, prime⟩ := (good y).1 (Nat.testBit_log2 empty)
    have step : next n r = some y := by
      apply next_eq_of_best yp yn fresh prime
      intro z hz zn zu zp
      have setBit := (good z).2 ⟨by omega, zn, zu, zp⟩
      have high : b < 2 ^ z := lt_of_not_ge (fun he => hz.not_ge ((Nat.le_log2 empty).2 he))
      rw [Nat.testBit_lt_two_pow high] at setBit
      contradiction
    have bound : b.log2 < 2 ^ 10 := by change y < 1024; omega
    rw [walk_succ, if_neg empty, high_eq 10 b empty bound] at ok
    rw [build, step]
    refine ih (a ^^^ (1 <<< y)) y (r ++ [y]) yn.le (by simp) (by simp [top]) ?_ ?_ ok
    · intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with old | rfl
      · exact inside i old
      · exact ⟨yp, yn.le⟩
    · intro i
      rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases eq : y = i
      · subst i
        simp [free y, yp, yn, fresh]
      · simp [free i, eq, Ne.symm eq]

/-- Separate kernel checks to bound peak memory. -/
private def checkBlock (j : ℕ) : Prop :=
  ∀ i : Fin 4, let n := 4 * j + i.val + 1
    n ≤ 604 → walk n (initial n) n = true

private theorem checked (j : ℕ) (h : checkBlock j := by unfold checkBlock; decide +kernel) :
    checkBlock j := h

private def done0 := checked 0
private def done1 := checked 1
private def done2 := checked 2
private def done3 := checked 3
private def done4 := checked 4
private def done5 := checked 5
private def done6 := checked 6
private def done7 := checked 7
private def done8 := checked 8
private def done9 := checked 9
private def done10 := checked 10
private def done11 := checked 11
private def done12 := checked 12
private def done13 := checked 13
private def done14 := checked 14
private def done15 := checked 15
private def done16 := checked 16
private def done17 := checked 17
private def done18 := checked 18
private def done19 := checked 19
private def done20 := checked 20
private def done21 := checked 21
private def done22 := checked 22
private def done23 := checked 23
private def done24 := checked 24
private def done25 := checked 25
private def done26 := checked 26
private def done27 := checked 27
private def done28 := checked 28
private def done29 := checked 29
private def done30 := checked 30
private def done31 := checked 31
private def done32 := checked 32
private def done33 := checked 33
private def done34 := checked 34
private def done35 := checked 35
private def done36 := checked 36
private def done37 := checked 37
private def done38 := checked 38
private def done39 := checked 39
private def done40 := checked 40
private def done41 := checked 41
private def done42 := checked 42
private def done43 := checked 43
private def done44 := checked 44
private def done45 := checked 45
private def done46 := checked 46
private def done47 := checked 47
private def done48 := checked 48
private def done49 := checked 49
private def done50 := checked 50
private def done51 := checked 51
private def done52 := checked 52
private def done53 := checked 53
private def done54 := checked 54
private def done55 := checked 55
private def done56 := checked 56
private def done57 := checked 57
private def done58 := checked 58
private def done59 := checked 59
private def done60 := checked 60
private def done61 := checked 61
private def done62 := checked 62
private def done63 := checked 63
private def done64 := checked 64
private def done65 := checked 65
private def done66 := checked 66
private def done67 := checked 67
private def done68 := checked 68
private def done69 := checked 69
private def done70 := checked 70
private def done71 := checked 71
private def done72 := checked 72
private def done73 := checked 73
private def done74 := checked 74
private def done75 := checked 75
private def done76 := checked 76
private def done77 := checked 77
private def done78 := checked 78
private def done79 := checked 79
private def done80 := checked 80
private def done81 := checked 81
private def done82 := checked 82
private def done83 := checked 83
private def done84 := checked 84
private def done85 := checked 85
private def done86 := checked 86
private def done87 := checked 87
private def done88 := checked 88
private def done89 := checked 89
private def done90 := checked 90
private def done91 := checked 91
private def done92 := checked 92
private def done93 := checked 93
private def done94 := checked 94
private def done95 := checked 95
private def done96 := checked 96
private def done97 := checked 97
private def done98 := checked 98
private def done99 := checked 99
private def done100 := checked 100
private def done101 := checked 101
private def done102 := checked 102
private def done103 := checked 103
private def done104 := checked 104
private def done105 := checked 105
private def done106 := checked 106
private def done107 := checked 107
private def done108 := checked 108
private def done109 := checked 109
private def done110 := checked 110
private def done111 := checked 111
private def done112 := checked 112
private def done113 := checked 113
private def done114 := checked 114
private def done115 := checked 115
private def done116 := checked 116
private def done117 := checked 117
private def done118 := checked 118
private def done119 := checked 119
private def done120 := checked 120
private def done121 := checked 121
private def done122 := checked 122
private def done123 := checked 123
private def done124 := checked 124
private def done125 := checked 125
private def done126 := checked 126
private def done127 := checked 127
private def done128 := checked 128
private def done129 := checked 129
private def done130 := checked 130
private def done131 := checked 131
private def done132 := checked 132
private def done133 := checked 133
private def done134 := checked 134
private def done135 := checked 135
private def done136 := checked 136
private def done137 := checked 137
private def done138 := checked 138
private def done139 := checked 139
private def done140 := checked 140
private def done141 := checked 141
private def done142 := checked 142
private def done143 := checked 143
private def done144 := checked 144
private def done145 := checked 145
private def done146 := checked 146
private def done147 := checked 147
private def done148 := checked 148
private def done149 := checked 149
private def done150 := checked 150

set_option maxHeartbeats 1000000 in
private theorem block (j : ℕ) (hj : j < 151) : checkBlock j := by
  interval_cases j
  exacts [done0, done1, done2, done3, done4, done5, done6, done7,
    done8, done9, done10, done11, done12, done13, done14, done15,
    done16, done17, done18, done19, done20, done21, done22, done23,
    done24, done25, done26, done27, done28, done29, done30, done31,
    done32, done33, done34, done35, done36, done37, done38, done39,
    done40, done41, done42, done43, done44, done45, done46, done47,
    done48, done49, done50, done51, done52, done53, done54, done55,
    done56, done57, done58, done59, done60, done61, done62, done63,
    done64, done65, done66, done67, done68, done69, done70, done71,
    done72, done73, done74, done75, done76, done77, done78, done79,
    done80, done81, done82, done83, done84, done85, done86, done87,
    done88, done89, done90, done91, done92, done93, done94, done95,
    done96, done97, done98, done99, done100, done101, done102, done103,
    done104, done105, done106, done107, done108, done109, done110, done111,
    done112, done113, done114, done115, done116, done117, done118, done119,
    done120, done121, done122, done123, done124, done125, done126, done127,
    done128, done129, done130, done131, done132, done133, done134, done135,
    done136, done137, done138, done139, done140, done141, done142, done143,
    done144, done145, done146, done147, done148, done149, done150]

theorem all_rows (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 604) :
    (row n).toFinset = Icc 1 n := by
  have ok := block ((n - 1) / 4) (by omega) ⟨(n - 1) % 4, by omega⟩
  dsimp only at ok
  rw [show 4 * ((n - 1) / 4) + (n - 1) % 4 + 1 = n by omega] at ok
  refine sound hi n (initial n) n [n] le_rfl (by simp) (by simp)
    (by simp; omega) ?_ (ok hi)
  intro i
  rw [initial, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  have bit : (1 : ℕ).testBit i = decide (0 = i) := by
    simpa using (Nat.testBit_two_pow (n := 0) (m := i))
  rw [bit]
  by_cases he : i = 0
  · subst i
    simp [show 0 < n by omega]
  · simp [Ne.symm he]
    omega

end PrimeRows604

theorem OMA.solution : OMA.R_oeis_a088643_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m lo hi _ _ _ _
  exact PrimeRows604.all_rows m (by omega) hi
