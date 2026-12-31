import OMAReductions.R_oeis_a111677_R1_H1_R1_H2_R1_H2_R1

-- Credit: @Falcury (AI-assisted).
-- Source: https://oeis.org/A111677
-- Original statement by Sudharsan Rajendiran.
/- For every decimal suffix m in [3,99999] coprime to ten, find TWO positive
   prefixes < m producing primes. The sharp uniform upper bounds on the
   second prefix by digit length are 3, 12, 20, 49, 60. The proof checks
   all five bounds and their sharpness with a single prime sieve. -/
namespace TwoPrefixes

def sieve (U : ℕ) : ℕ :=
    let V := (1 <<< U : ℕ) - 1
    let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
    let keep := fun d : ℕ => (List.range 49).all fun k =>
      decide (d = k+2 ∨ d % (k+2) ≠ 0)
    let strike := fun (x i : ℕ) =>
      if keep (i+2) then x ||| (stripe (i+2) ^^^ (1 <<< (i+2))) else x
    (List.range 2498).foldl strike 3 ^^^ V

/-- Bits 0 to k are cleared to enforce strict inequality k < m. -/
def row (P q k : ℕ) := (P >>> (k * q + (k+1))) <<< (k+1)

/-- The first component marks at least one hit, the second marks at least two. -/
def flags (P q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let t := flags P q n
    let x := row P q (n+1)
    (t.1 ||| x, t.2 ||| (t.1 &&& x))

def stripe (q d : ℕ) := ((1 <<< (d * ((q-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)

def check (P L q b w : ℕ) : Bool :=
  let allBits := (1 <<< q : ℕ) - 1
  let exempt := ((1 <<< L : ℕ) - 1) ||| stripe q 2 ||| stripe q 5
  ((exempt ||| (flags P q (b+1)).2) &&& allBits == allBits) &&
    !(flags P q b).2.testBit w

set_option maxRecDepth 22000 in
set_option maxHeartbeats 2500000 in
lemma verified :
    let P := sieve 6100000
    check P 3 10 2 7 = true ∧ check P 10 100 11 89 = true ∧
    check P 100 1000 19 611 = true ∧ check P 1000 10000 48 7461 = true ∧
    check P 10000 100000 59 66959 = true := by
  decide +kernel

-- Credit: @Cube-Oakley. The three sieve lemmas below are adapted from
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404475
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404290
-- The bit range and trial bound have been enlarged for this problem.
lemma stripe_bit {U d i : ℕ} (hd : 0 < d) (hi : i < U) :
    let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
    (stripe d).testBit i = true ↔ d ∣ i := by
  intro stripe
  let g := fun k : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun _ t => 2^d * t + 1) k
  have gs (k : ℕ) : g (k+1) = 2^d * g k + 1 := rfl
  have gb (k j : ℕ) : (g k).testBit j = true ↔ ∃ t < k, j = d * t := by
    induction k generalizing j with
    | zero => change (0 : ℕ).testBit j = true ↔ _; simp
    | succ k ih =>
      have h : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
      rw [gs, Nat.testBit_two_pow_mul_add _ h]
      split
      next hj =>
        rw [show (1:ℕ) = 2^0 by decide, Nat.testBit_two_pow, decide_eq_true_eq]
        constructor
        · rintro rfl
          exact ⟨0, by omega, by simp⟩
        · rintro ⟨_|t, _, ht⟩
          · simpa using ht.symm
          · rw [Nat.mul_succ] at ht
            omega
      next hj =>
        rw [ih]
        constructor
        · rintro ⟨t, ht, e⟩
          exact ⟨t+1, by omega, by rw [Nat.mul_succ]; omega⟩
        · rintro ⟨_|t, ht, e⟩
          · simp at e
            omega
          · exact ⟨t, by omega, by rw [Nat.mul_succ] at e; omega⟩
  have ge (k : ℕ) : (2^d-1) * g k + 1 = 2^(d*k) := by
    induction k with
    | zero => simp [g]
    | succ k ih =>
      rw [gs, Nat.mul_succ d k, pow_add, ← ih]
      have h : 2^d - 1 + 1 = (2:ℕ)^d := Nat.sub_add_cancel
        (Nat.succ_le_of_lt (pow_pos (by decide : (0 : ℕ) < 2) d))
      calc
        _ = ((2^d - 1) * g k) * 2^d + (2^d - 1 + 1) := by ring
        _ = _ := by rw [h]; ring
  have h : 0 < (2:ℕ)^d-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hd.ne')
  simp only [stripe, Nat.shiftLeft_eq, one_mul]
  rw [← ge, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ h]
  rw [gb ((U - 1) / d + 1) i]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr
      (by rw [Nat.mul_comm]; omega)), rfl⟩

/-- A union of masks constructed by traversing the first k indices. -/
lemma union_bit (op : ℕ → ℕ → ℕ) (i : ℕ) (Q : ℕ → Prop) (init : ℕ)
    (h : ∀ x j, (op x j).testBit i = true ↔ x.testBit i = true ∨ Q j) (k : ℕ) :
    ((List.range k).foldl op init).testBit i = true ↔
      init.testBit i = true ∨ ∃ j < k, Q j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h, ih]
    constructor
    · rintro ((h₀ | ⟨j,hj,hq⟩) | hk)
      · exact .inl h₀
      · exact .inr ⟨j, by omega, hq⟩
      · exact .inr ⟨k, by omega, hk⟩
    · rintro (h₀ | ⟨j,hj,hq⟩)
      · exact .inl (.inl h₀)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact .inl (.inr ⟨j, hlt, hq⟩)
      · exact .inr hq

/-- For an input below 2500² the possible trial divisors need only go
through 2499. Start with 0 and 1, and remove each divisor from its
own multiples before taking the union. The preliminary filter skips
composite divisors and retains every prime. -/
lemma prime_bit {U : ℕ} (hu : U ≤ 6250000) :
    let V := (1 <<< U : ℕ) - 1
    let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
    let keep := fun d : ℕ => (List.range 49).all fun k =>
      decide (d = k+2 ∨ d % (k+2) ≠ 0)
    let strike := fun (x i : ℕ) =>
      if keep (i+2) then x ||| (stripe (i+2) ^^^ (1 <<< (i+2))) else x
    let P := (List.range 2498).foldl strike 3 ^^^ V
    ∀ m < U, P.testBit m = true ↔ m.Prime := by
  intro V stripe keep strike P m hm
  have hv : V.testBit m = true := by
    simp [V, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hm]
  have safe {d : ℕ} (hp : d.Prime) : keep d = true := by
    unfold keep
    refine List.all_eq_true.mpr ?_
    intro k _
    apply decide_eq_true
    by_cases h : d = k+2
    · exact .inl h
    · apply Or.inr
      intro hdiv
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdiv) with h1 | h1
      · omega
      · exact h h1.symm
  have step (x i : ℕ) :
      (strike x i).testBit m = true ↔ x.testBit m = true ∨ keep (i+2) = true ∧ i+2 ≠ m ∧ i+2 ∣ m := by
    have hd : (stripe (i+2)).testBit m = true ↔ i+2 ∣ m := stripe_bit (by omega) hm
    unfold strike
    by_cases hk : keep (i+2) = true
    case neg => simp [hk]
    rw [if_pos hk, and_iff_right hk]
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_xor, Nat.shiftLeft_eq,
      one_mul, Nat.testBit_two_pow]
    by_cases e : i+2 = m
    · have h := hd.mpr (dvd_of_eq e)
      rw [h]
      simp [e]
    · simp [e, hd]
  have h := union_bit strike m (fun i => keep (i+2) = true ∧ i+2 ≠ m ∧ i+2 ∣ m) 3 step 2498
  have init : (3 : ℕ).testBit m = true ↔ m < 2 := by
    rw [show (3:ℕ) = 2^2-1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  rw [init] at h
  unfold P
  rw [Nat.testBit_xor, hv, Bool.xor_true, Bool.not_eq_true', ← Bool.not_eq_true, h]
  constructor
  · intro ha
    have h2 : 2 ≤ m := by omega
    by_contra hnp
    have hl := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    have hp := Nat.minFac_prime (by omega : m ≠ 1)
    have hd := hp.two_le
    have hd' : m.minFac ≤ 2499 := by nlinarith
    have hne : m.minFac ≠ m := ne_of_lt ((Nat.not_prime_iff_minFac_lt h2).mp hnp)
    apply ha
    refine .inr ⟨m.minFac-2, by omega, ?_⟩
    rw [Nat.sub_add_cancel hd]
    exact ⟨safe hp, hne, Nat.minFac_dvd m⟩
  · rintro hp (hsmall | ⟨i, _, _, he, hd⟩)
    · exact (not_lt_of_ge hp.two_le) hsmall
    · exact (Nat.prime_def_lt'.mp hp).2 (i+2) (by omega)
        (lt_of_le_of_ne (Nat.le_of_dvd hp.pos hd) he) hd


def Hit (q m k : ℕ) : Prop := k < m ∧ Nat.Prime (k * q + m)

def Two (q m b : ℕ) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ b ∧ Hit q m i ∧ Hit q m j

lemma row_ok {m q k : ℕ} (hm : m < q) (hq : q ≤ 100000) (hk : k ≤ 60) :
    (row (sieve 6100000) q k).testBit m = true ↔ Hit q m k := by
  rw [row, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight]
  unfold Hit
  by_cases h : k < m
  · have hb := Nat.mul_le_mul_right q hk
    have hu : k * q + m < 6100000 := by omega
    rw [show k * q + (k+1) + (m - (k+1)) = k * q + m by omega]
    have hp : (sieve 6100000).testBit (k * q + m) = true ↔ (k * q + m).Prime :=
      prime_bit (by decide : 6100000 ≤ 6250000) _ hu
    exact and_congr (by omega) hp
  · simp [show ¬ k+1 ≤ m by omega, h]

lemma flags_ok {m q : ℕ} (hm : m < q) (hq : q ≤ 100000) (b : ℕ) (hb : b ≤ 60) :
    let t := flags (sieve 6100000) q b
    (t.1.testBit m = true ↔ ∃ k, 1 ≤ k ∧ k ≤ b ∧ Hit q m k) ∧
    (t.2.testBit m = true ↔ Two q m b) := by
  induction b with
  | zero =>
    simp [flags, Two]
  | succ b ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    simp only [flags, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
      h₁, h₂, row_ok hm hq hb]
    constructor
    · constructor
      · rintro (⟨k, hk, hk', hit⟩ | hit)
        · exact ⟨k,hk,by omega,hit⟩
        · exact ⟨b+1,by omega,le_rfl,hit⟩
      · rintro ⟨k,hk,hk',hit⟩
        rcases Nat.eq_or_lt_of_le hk' with rfl | lt
        · exact .inr hit
        · exact .inl ⟨k,hk,by omega,hit⟩
    · constructor
      · rintro (⟨i,j,h,i_lt,le,hi,hj⟩ | ⟨⟨k,hk,kle,hit⟩,last⟩)
        · exact ⟨i,j,h,i_lt,by omega,hi,hj⟩
        · exact ⟨k,b+1,hk,by omega,le_rfl,hit,last⟩
      · rintro ⟨i,j,h,ilt,jle,hi,hj⟩
        rcases Nat.eq_or_lt_of_le jle with rfl | lt
        · exact .inr ⟨⟨i,h,by omega,hi⟩,hj⟩
        · exact .inl ⟨i,j,h,ilt,by omega,hi,hj⟩

def Sharp (L q b w : ℕ) : Prop :=
  (∀ m : ℕ, L ≤ m → m < q → ¬ 2 ∣ m → ¬ 5 ∣ m → Two q m (b+1)) ∧
    L ≤ w ∧ w < q ∧ ¬ 2 ∣ w ∧ ¬ 5 ∣ w ∧ ¬ Two q w b

lemma certify {L q b w : ℕ} (hq : q ≤ 100000) (hb : b+1 ≤ 60)
    (hw : L ≤ w ∧ w < q ∧ ¬ 2 ∣ w ∧ ¬ 5 ∣ w)
    (pass : check (sieve 6100000) L q b w = true) : Sharp L q b w := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at pass
  refine ⟨?_,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,?_⟩
  · intro m hl hm h₂ h₅
    have a := congrArg (fun z : ℕ => z.testBit m) pass.1
    have u : (stripe q 2).testBit m ≠ true := mt (stripe_bit (by decide : 0 < 2) hm).mp h₂
    have v : (stripe q 5).testBit m ≠ true := mt (stripe_bit (by decide : 0 < 5) hm).mp h₅
    apply (flags_ok hm hq _ hb).2.mp
    simpa [Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one,
      hm, Nat.not_lt_of_le hl, Bool.eq_false_iff.mpr u, Bool.eq_false_iff.mpr v] using a
  · intro h
    have e := (flags_ok hw.2.1 hq b (by omega)).2.mpr h
    exact Bool.false_ne_true (pass.2.symm.trans e)

theorem table : Sharp 3 10 2 7 ∧ Sharp 10 100 11 89 ∧ Sharp 100 1000 19 611 ∧
    Sharp 1000 10000 48 7461 ∧ Sharp 10000 100000 59 66959 := by
  obtain ⟨a,b,c,d,e⟩ := verified
  exact ⟨certify (by decide) (by decide) (by decide) a,
    certify (by decide) (by decide) (by decide) b,
    certify (by decide) (by decide) (by decide) c,
    certify (by decide) (by decide) (by decide) d,
    certify (by decide) (by decide) (by decide) e⟩

lemma specialize {d L b w m : ℕ} (ht : Sharp L (10^(d+1)) b w)
    (hb : b + 1 ≤ 60) (hl : 10^d ≤ m) (hL : L ≤ m) (hu : m < 10^(d+1))
    (h₂ : ¬ 2 ∣ m) (h₅ : ¬ 5 ∣ m) :
    Two (10 ^ (Nat.digits 10 m).length) m 60 := by
  have he : (Nat.digits 10 m).length = d+1 := Nat.le_antisymm
    ((Nat.digits_length_le_iff (by decide : 1 < 10) m).mpr hu)
    ((Nat.lt_digits_length_iff (by decide : 1 < 10) m).mpr hl)
  rw [he]
  obtain ⟨i,j,hi,hij,hj,hp,hq⟩ := ht.1 m hL hu h₂ h₅
  exact ⟨i,j,hi,hij,hj.trans hb,hp,hq⟩

theorem uniform (m : ℕ) (hl : 3 ≤ m) (hu : m < 100000) (h₂ : ¬ 2 ∣ m) (h₅ : ¬ 5 ∣ m) :
    Two (10 ^ (Nat.digits 10 m).length) m 60 := by
  obtain ⟨a,b,c,d,e⟩ := table
  by_cases h0 : m < 10
  · exact specialize (d := 0) a (by decide) (by norm_num; omega) (by omega) h0 h₂ h₅
  by_cases h1 : m < 100
  · exact specialize (d := 1) b (by decide) (by norm_num; omega) (by omega) h1 h₂ h₅
  by_cases h2 : m < 1000
  · exact specialize (d := 2) c (by decide) (by norm_num; omega) (by omega) h2 h₂ h₅
  by_cases h3 : m < 10000
  · exact specialize (d := 3) d (by decide) (by norm_num; omega) (by omega) h3 h₂ h₅
  exact specialize (d := 4) e (by decide) (by norm_num; omega) (by omega) hu h₂ h₅

open OMA.S_oeis_a111677

/-- The nonzero rows in this range even have at least two entries. -/
theorem count_ge_two (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ 50000) (h : n % 5 ≠ 3) : 2 ≤ a n := by
  obtain ⟨i,j,hi,lt,_,⟨ui,pi⟩,⟨uj,pj⟩⟩ :=
    uniform (2*n-1) (by omega) (by omega) (by omega) (by omega)
  unfold a
  apply Finset.one_lt_card.mpr
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi,ui⟩,pi⟩,
    j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,uj⟩,pj⟩, lt.ne⟩

lemma pair (m : ℕ) (hl : 3 ≤ m) (hu : m < 100000) (h₂ : ¬ 2 ∣ m) (h₅ : ¬ 5 ∣ m) :
    let q := 10 ^ (Nat.digits 10 m).length
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ % q = m ∧ p₂ % q = m ∧
      p₁ < p₂ ∧ p₂ < m * q := by
  intro q
  obtain ⟨i,j,_,lt,_,⟨_,pi⟩,⟨uj,pj⟩⟩ := uniform m hl hu h₂ h₅
  have hm : m < q := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have rem (k : ℕ) : (k*q+m) % q = m := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  refine ⟨i*q+m, j*q+m, pi, pj, rem i, rem j, ?_, ?_⟩
  · exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right lt (by omega : 0 < q)) m
  · calc
      j*q + m < j*q + q := Nat.add_lt_add_left hm _
      _ = (j+1)*q := (Nat.succ_mul j q).symm
      _ ≤ m*q := Nat.mul_le_mul_right q uj

end TwoPrefixes

theorem OMA.solution : OMA.R_oeis_a111677_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m hl hu h _
  exact TwoPrefixes.pair m (by omega) (by omega) (by omega) (by omega)

