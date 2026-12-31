import OMAReductions.R_oeis_a329073_R1_H4_R1_H2_R1_H2_R1

namespace OMA.Proof_A329073_H2_600

open Finset Nat OMA.S_oeis_a329073 OMA.R_oeis_a329073_R1 OMA.R_oeis_a329073_R1_H4_R1

private def a179524 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2

private abbrev R2 (p : ℕ) := ZMod (p * p)

private def red (p : ℕ) : R2 p →+* ZMod p :=
  ZMod.castHom (dvd_mul_right p p) _

private lemma p_sq_zero (p : ℕ) : (p : R2 p) ^ 2 = 0 := by
  rw [sq, ← Nat.cast_mul, ZMod.natCast_self]

private lemma unit_red {p : ℕ} (hp : p.Prime) {x : R2 p} (hx : red p x ≠ 0) : IsUnit x := by
  have : NeZero (p * p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right, and_self,
    Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  apply hx
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  exact hd

private lemma unit_small {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 0 < n) (hnp : n < p) :
    IsUnit (n : R2 p) := by
  apply unit_red hp
  rw [map_natCast]
  intro hz
  exact Nat.not_dvd_of_pos_of_lt hn hnp ((ZMod.natCast_eq_zero_iff n p).mp hz)

private lemma convolution (m k N : ℕ) :
    ∑ i ∈ range (N + 1), (i + m).choose m * (N - i + k).choose k =
      (N + m + k + 1).choose (m + k + 1) := by
  induction k generalizing N with
  | zero => simpa using Nat.sum_range_add_choose N m
  | succ k ih =>
    induction N with
    | zero => simp [Nat.add_assoc]
    | succ N jh =>
      rw [sum_range_succ]
      have eq (i : ℕ) (hi : i ∈ range (N + 1)) :
          (N + 1 - i + (k + 1)).choose (k + 1) =
            (N - i + (k + 1)).choose (k + 1) + (N + 1 - i + k).choose k := by
        rw [show N + 1 - i + (k + 1) = (N + 1 - i + k) + 1 by omega,
          Nat.choose_succ_succ', add_comm]
        congr 2
        simp only [mem_range] at hi
        omega
      rw [sum_congr rfl (show ∀ i ∈ range (N + 1),
          (i + m).choose m * (N + 1 - i + (k + 1)).choose (k + 1) =
            (i + m).choose m * (N - i + (k + 1)).choose (k + 1) +
            (i + m).choose m * (N + 1 - i + k).choose k from fun i hi => by rw [eq i hi, mul_add])]
      simp only [Nat.sub_self, Nat.zero_add, Nat.choose_self, mul_one]
      rw [sum_add_distrib, jh, add_assoc]
      have hh := ih (N + 1)
      rw [sum_range_succ] at hh
      simp only [Nat.sub_self, Nat.zero_add, Nat.choose_self, mul_one] at hh
      rw [hh]
      rw [show N + 1 + m + (k + 1) + 1 = (N + m + (k + 1) + 1) + 1 by omega,
        show m + (k + 1) + 1 = (m + k + 1) + 1 by omega, Nat.choose_succ_succ', add_comm]
      congr 1
      · congr 1; omega

private lemma choose_mul_factorial_prod {R : Type*} [CommRing R] {n m : ℕ} (hm : m ≤ n) :
    (m.factorial : R) * (n.choose m : R) = ∏ i ∈ range m, ((n : R) - (i : R)) := by
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
    Nat.cast_prod]
  exact prod_congr rfl fun i hi => Nat.cast_sub (by have := mem_range.mp hi; omega)

private lemma choose_reflect (p m n : ℕ) (hp : p.Prime) (hm : m < p)
    (hn : n ∈ Ico m p) (he : Even m) :
    (n.choose m : ZMod p) = ((p + m - 1 - n).choose m : ZMod p) := by
  have hn' := mem_Ico.mp hn
  have hunit : IsUnit (m.factorial : ZMod p) := by
    have h := ZMod.coe_mul_inv_eq_one m.factorial (hp.coprime_factorial_of_lt hm).symm
    exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩
  apply hunit.mul_left_cancel
  rw [choose_mul_factorial_prod hn'.1, choose_mul_factorial_prod (by omega)]
  rw [← prod_range_reflect (fun i => ((n : ZMod p) - (i : ZMod p))) m]
  have hsign : (∏ i ∈ range m, -((n : ZMod p) - (↑(m - 1 - i) : ZMod p))) =
      ∏ i ∈ range m, ((n : ZMod p) - (↑(m - 1 - i) : ZMod p)) := by
    rw [prod_neg, card_range, he.neg_one_pow, one_mul]
  rw [← hsign]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  push_cast [show i ≤ m - 1 by omega, show 1 ≤ m by omega,
    show n ≤ p + m - 1 by omega, show 1 ≤ p + m by omega]
  rw [ZMod.natCast_self]
  ring

private lemma choose_square_sum (p m : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hm : m < p)
    (he : Even m) :
    (∑ n ∈ range p, (n.choose m : R2 p) ^ 2) = ((p + m).choose (2 * m + 1) : ℕ) := by
  let b (n : ℕ) : R2 p := n.choose m
  let r (n : ℕ) := p + m - 1 - n
  have hr : ∀ n ∈ Ico m p, r n ∈ Ico m p := by
    intro n hn; simp only [mem_Ico, r] at *; omega
  have hr2 : ∀ n ∈ Ico m p, r (r n) = n := by
    intro n hn; simp only [mem_Ico, r] at *; omega
  have hsq (n : ℕ) (hn : n ∈ Ico m p) : (b n - b (r n)) ^ 2 = 0 := by
    have h := choose_reflect p m n hp hm hn he
    have hdvd : (p : ℤ) ∣ (n.choose m : ℤ) - ((r n).choose m : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      exact sub_eq_zero.mpr h
    obtain ⟨d, hd⟩ := hdvd
    have hx : b n - b (r n) = (p : R2 p) * (d : R2 p) := by
      dsimp [b]
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
        congrArg (fun x : ℤ => (x : R2 p)) hd
    rw [hx, mul_pow, p_sq_zero, zero_mul]
  have hsum : (∑ n ∈ Ico m p, b (r n) ^ 2) = ∑ n ∈ Ico m p, b n ^ 2 :=
    sum_nbij' r r hr hr hr2 hr2 (fun _ _ => rfl)
  have hb : (∑ n ∈ range p, b n ^ 2) = ∑ n ∈ Ico m p, b n ^ 2 := by
    symm
    apply sum_subset
    · intro n hn; exact mem_range.mpr (mem_Ico.mp hn).2
    · intro n hn hnm
      have h : n < m := by simpa [mem_Ico, mem_range.mp hn] using hnm
      simp [b, Nat.choose_eq_zero_of_lt h]
  have hc : (∑ n ∈ Ico m p, b n * b (r n)) = ((p + m).choose (2 * m + 1) : R2 p) := by
    rw [sum_Ico_eq_sum_range]
    have hlen : p - m = (p - m - 1) + 1 := by omega
    rw [hlen]
    have eq (i : ℕ) (hi : i ∈ range (p - m - 1 + 1)) : r (m + i) = (p - m - 1) - i + m := by
      simp only [r, mem_range] at *; omega
    rw [sum_congr rfl (fun i hi => show b (m + i) * b (r (m + i)) =
      ((m + i).choose m * (p - m - 1 - i + m).choose m : ℕ) by simp [b, eq i hi]), ← Nat.cast_sum]
    rw [show (∑ x ∈ range (p - m - 1 + 1), (m + x).choose m *
          (p - m - 1 - x + m).choose m) =
          ((p - m - 1) + m + m + 1).choose (m + m + 1) from by
      simpa only [add_comm m] using convolution m m (p - m - 1)]
    congr 2 <;> omega
  change (∑ n ∈ range p, b n ^ 2) = _
  rw [hb, ← hc]
  have ht := sum_congr rfl hsq
  simp only [sum_const_zero] at ht
  have exp (n : ℕ) : (b n - b (r n)) ^ 2 = b n ^ 2 + b (r n) ^ 2 - 2 * (b n * b (r n)) := by ring
  simp_rw [exp, sum_sub_distrib, sum_add_distrib, ← mul_sum, hsum, ← two_mul] at ht
  apply (unit_small hp (by decide : 0 < 2) hp2).mul_left_cancel
  exact sub_eq_zero.mp ht

private lemma collapse (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    (∑ n ∈ range p, (a179524 n : R2 p)) =
      ∑ k ∈ range ((p - 1) / 2 + 1), (-4 : R2 p) ^ k *
        ((2 * k).choose k : R2 p) ^ 2 * ((p + 2 * k).choose (4 * k + 1) : ℕ) := by
  let h := (p - 1) / 2 + 1
  have ha (n : ℕ) (hn : n < p) :
      (a179524 n : R2 p) =
        ∑ k ∈ range h, (-4 : R2 p) ^ k * ((2 * k).choose k : R2 p) ^ 2 *
          (n.choose (2 * k) : R2 p) ^ 2 := by
    simp only [a179524, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_ofNat, Int.cast_natCast]
    have he (k : ℕ) :
        (-4 : R2 p) ^ k * (n.choose k : R2 p) ^ 2 * ((n - k).choose k : R2 p) ^ 2 =
          (-4 : R2 p) ^ k * ((2 * k).choose k : R2 p) ^ 2 * (n.choose (2 * k) : R2 p) ^ 2 := by
      have hx := Nat.choose_mul (n := n) (k := 2 * k) (s := k) (by omega)
      rw [show 2 * k - k = k by omega] at hx
      have hx' := congrArg (fun x : ℕ => (x : R2 p)) hx
      simp only [Nat.cast_mul] at hx'
      linear_combination ((-4 : R2 p) ^ k * ((n.choose (2 * k) : R2 p) * ((2 * k).choose k : R2 p) +
        (n.choose k : R2 p) * ((n - k).choose k : R2 p))) * (-hx')
    simp_rw [he]
    rcases le_total (n + 1) h with hh | hh
    · apply sum_subset (range_mono hh)
      intro k hk hk'
      have hnk : n < 2 * k := by simp only [mem_range, not_lt] at hk'; omega
      simp [Nat.choose_eq_zero_of_lt hnk]
    · symm
      apply sum_subset (range_mono hh)
      intro k hk hk'
      have hnk : n < 2 * k := by dsimp [h] at hk'; simp only [mem_range, not_lt] at hk'; omega
      simp [Nat.choose_eq_zero_of_lt hnk]
  rw [sum_congr rfl (fun n hn => ha n (mem_range.mp hn)), sum_comm]
  apply sum_congr rfl
  intro k hk
  change k ∈ range h at hk
  rw [← mul_sum, choose_square_sum p (2 * k) hp hp2 (by
    dsimp [h] at hk; simp only [mem_range] at hk; omega) ⟨k, by omega⟩]
  congr 3
  omega

private lemma collapse_reflect {p h : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hh : p = 2 * h + 1)
    {inv4 : ℕ} (hinv4 : (-4 : R2 p) * (inv4 : R2 p) = 1) :
    (∑ n ∈ range p, (a179524 n : R2 p)) =
      (-4 : R2 p) ^ h * ∑ j ∈ range (h + 1),
        ((2 * (h - j)).choose (h - j) : R2 p) ^ 2 *
        ((p + 2 * (h - j)).choose (2 * j) : R2 p) * (inv4 : R2 p) ^ j := by
  rw [collapse p hp hp2, show (p - 1) / 2 = h by omega]
  rw [← sum_range_reflect (fun k => (-4 : R2 p) ^ k * ((2 * k).choose k : R2 p) ^ 2 *
    ((p + 2 * k).choose (4 * k + 1) : ℕ)) (h + 1), mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjh : j ≤ h := by simp only [mem_range] at hj; omega
  have hsub : h + 1 - 1 - j = h - j := by omega
  rw [hsub]
  have hch : (p + 2 * (h - j)).choose (4 * (h - j) + 1) = (p + 2 * (h - j)).choose (2 * j) := by
    rw [← Nat.choose_symm (by omega : 4 * (h - j) + 1 ≤ p + 2 * (h - j))]
    congr 1
    omega
  rw [hch]
  have hpow : (-4 : R2 p) ^ h * (inv4 : R2 p) ^ j = (-4 : R2 p) ^ (h - j) := by
    calc
      (-4 : R2 p) ^ h * (inv4 : R2 p) ^ j
          = (-4 : R2 p) ^ ((h - j) + j) * (inv4 : R2 p) ^ j := by rw [Nat.sub_add_cancel hjh]
      _ = (-4 : R2 p) ^ (h - j) * ((-4 : R2 p) * (inv4 : R2 p)) ^ j := by
          rw [pow_add, mul_assoc, ← mul_pow]
      _ = (-4 : R2 p) ^ (h - j) := by rw [hinv4, one_pow, mul_one]
  linear_combination ((2 * (h - j)).choose (h - j) : R2 p) ^ 2 *
    ((p + 2 * (h - j)).choose (2 * j) : R2 p) * (-hpow)

private lemma choose_move (u w : ℕ) :
    (u + w + 2).choose (u + 2) * ((u + 1) * (u + 2) * (u + w + 4) * (u + w + 3)) =
      (u + w + 4).choose u * ((w + 4) * (w + 3) * (w + 2) * (w + 1)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show u + 2 ≤ u + w + 2 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show u ≤ u + w + 4 by omega)
  rw [show u + w + 2 - (u + 2) = w by omega, Nat.factorial_succ, Nat.factorial_succ u] at h1
  rw [show u + w + 4 - u = w + 4 by omega, Nat.factorial_succ (w + 3), Nat.factorial_succ (w + 2),
    Nat.factorial_succ (w + 1), Nat.factorial_succ w,
    Nat.factorial_succ (u + w + 3), Nat.factorial_succ (u + w + 2), ← h1] at h2
  have he : (u + w + 2).choose (u + 2) * ((u + 1) * (u + 2) * (u + w + 4) * (u + w + 3)) *
      (u.factorial * w.factorial) =
      (u + w + 4).choose u * ((w + 4) * (w + 3) * (w + 2) * (w + 1)) * (u.factorial * w.factorial) := by
    convert h2.symm using 1 <;> ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) he

private lemma central_binom_rec (k : ℕ) :
    (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
  rw [show 2 * k - k = k by omega] at h1
  rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega,
    show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k),
    Nat.factorial_succ k] at h2
  have he : ((k + 1) * (2 * (k + 1)).choose (k + 1)) * (k.factorial * k.factorial * (k + 1)) =
      (2 * (2 * k + 1) * (2 * k).choose k) * (k.factorial * k.factorial * (k + 1)) := by
    have h2' : (2 * k + 2).choose (k + 1) * ((k + 1) * k.factorial) * ((k + 1) * k.factorial) =
        (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
      simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega] using h2
    calc ((k + 1) * (2 * (k + 1)).choose (k + 1)) * (k.factorial * k.factorial * (k + 1))
        = (2 * k + 2).choose (k + 1) * ((k + 1) * k.factorial) * ((k + 1) * k.factorial) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega]; ring
      _ = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := h2'
      _ = (2 * k + 2) * ((2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial)) := by
          rw [h1]
      _ = (2 * (2 * k + 1) * (2 * k).choose k) * (k.factorial * k.factorial * (k + 1)) := by
          ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity) he

private lemma inv_cancel_zmod {m k inv : ℕ} {a b : ZMod m}
    (hinv : (k * inv) % m = 1) (h : (k : ZMod m) * a = b) :
    a = b * (inv : ZMod m) := by
  have h1 : (k : ZMod m) * (inv : ZMod m) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, hinv, Nat.cast_one]
  calc a = a * 1 := (mul_one a).symm
    _ = a * ((k : ZMod m) * (inv : ZMod m)) := by rw [h1]
    _ = ((k : ZMod m) * a) * (inv : ZMod m) := by ring
    _ = b * (inv : ZMod m) := by rw [h]

private lemma zmod_cast_sub_mod (m a : ℕ) (hm : 0 < m) :
    (((m - a % m) : ℕ) : ZMod m) = -(a : ZMod m) := by
  have hle : a % m ≤ m := (Nat.mod_lt a hm).le
  rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

private def egcdLoop : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, _, old_t => old_t
  | fuel + 1, old_r, r, t, old_t =>
    if r == 0 then old_t
    else
      let q : ℤ := (old_r / r : ℕ)
      egcdLoop fuel r (old_r % r) (old_t - q * t) t

private def modInv (a m : ℕ) : ℕ :=
  let t := egcdLoop 40 m (a % m) 1 0
  ((t % (m : ℤ) + (m : ℤ)) % (m : ℤ)).toNat

private def prefixProds (m acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    let acc' := (acc * x) % m
    acc' :: prefixProds m acc' xs

private def batchInvAux (m : ℕ) (invProd : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ
  | [], _, acc => acc
  | [_], _, acc => invProd :: acc
  | _ :: pprev :: ps, x :: xs, acc =>
    let inv_x := (invProd * pprev) % m
    let invProd' := (invProd * x) % m
    batchInvAux m invProd' (pprev :: ps) xs (inv_x :: acc)
  | _, [], acc => acc

private def batchInv (m : ℕ) (xs : List ℕ) : List ℕ :=
  let ps := prefixProds m 1 xs
  match ps.reverse with
  | [] => []
  | prodAll :: _ =>
    let invAll := modInv prodAll m
    batchInvAux m invAll ps.reverse xs.reverse []

private structure S50St where
  v0 : ℕ
  v1 : ℕ
  t0 : ℕ
  t1 : ℕ
  qk50 : ℕ
  a50 : ℕ

private def s50Step (m qi50 k : ℕ) (s : S50St) : List ℕ → Option S50St
  | [] => some s
  | inv :: rest =>
    if (k + 2) * inv % m == 1 then
      let c1 := (2 * k + 3) % m
      let k1 := (k + 1) % m
      let v2 := (((c1 * 4 * s.v1 + m - (k1 * 12 * s.v0) % m) % m) * inv) % m
      let t2 := (((c1 * s.t1 + m - (k1 * 5 * s.t0) % m) % m) * inv) % m
      let uk := (s.v0 * ((s.t0 * s.t0) % m)) % m
      let s2 : S50St := {
        v0 := s.v1, v1 := v2, t0 := s.t1, t1 := t2,
        qk50 := (s.qk50 * qi50) % m,
        a50 := (s.a50 + uk * s.qk50) % m
      }
      s50Step m qi50 (k + 1) s2 rest
    else none

private def s50Inv (m qi50 k : ℕ) (s : S50St) : Prop :=
  (s.v0 : ZMod m) = (T k 4 1 : ZMod m) ∧
  (s.v1 : ZMod m) = (T (k + 1) 4 1 : ZMod m) ∧
  (s.t0 : ZMod m) = (T k 1 (-1) : ZMod m) ∧
  (s.t1 : ZMod m) = (T (k + 1) 1 (-1) : ZMod m) ∧
  (s.qk50 : ZMod m) = (qi50 : ZMod m) ^ k ∧
  (s.a50 : ZMod m) = ∑ j ∈ Finset.range k, (U j : ZMod m) * (qi50 : ZMod m) ^ j

private lemma s50Step_sound {m qi50 : ℕ} (hm : 0 < m) :
    ∀ (invs : List ℕ) (k : ℕ) (s s_out : S50St),
      s50Inv m qi50 k s →
      s50Step m qi50 k s invs = some s_out →
      s50Inv m qi50 (k + invs.length) s_out
  | [], k, s, s_out, hinv, hs => by
    simp only [s50Step, Option.some.injEq] at hs
    subst hs; simpa using hinv
  | inv :: rest, k, s, s_out, hinv, hs => by
    simp only [s50Step] at hs
    split_ifs at hs with hok
    simp only [beq_iff_eq] at hok
    rcases hinv with ⟨hv0, hv1, ht0, ht1, hq50, ha50⟩
    have hv2 : ((((((2 * k + 3) % m * 4 * s.v1 + m - ((k + 1) % m * 12 * s.v0) % m) % m) * inv) % m : ℕ) : ZMod m) =
        (T (k + 2) 4 1 : ZMod m) := by
      have hrec : ((k + 2 : ℕ) : ZMod m) * (T (k + 2) 4 1 : ZMod m) =
          (2 * (k : ZMod m) + 3) * 4 * (T (k + 1) 4 1 : ZMod m) -
          ((k : ZMod m) + 1) * 12 * (T k 4 1 : ZMod m) := by
        have h := congrArg (fun z : ℤ => (z : ZMod m)) (T_rec3 4 1 k)
        push_cast at h ⊢
        linear_combination h
      have hsub_le : ((k + 1) % m * 12 * s.v0) % m ≤ (2 * k + 3) % m * 4 * s.v1 + m :=
        le_trans (Nat.le_of_lt (Nat.mod_lt _ hm)) (Nat.le_add_left _ _)
      have hnum : (((((2 * k + 3) % m * 4 * s.v1 + m - ((k + 1) % m * 12 * s.v0) % m) % m : ℕ) : ZMod m)) =
          (2 * (k : ZMod m) + 3) * 4 * (T (k + 1) 4 1 : ZMod m) -
          ((k : ZMod m) + 1) * 12 * (T k 4 1 : ZMod m) := by
        rw [ZMod.natCast_mod, Nat.cast_sub hsub_le, Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        rw [ZMod.natCast_mod, ZMod.natCast_mod, hv0, hv1]
        push_cast; ring
      rw [ZMod.natCast_mod, Nat.cast_mul, hnum]
      exact (inv_cancel_zmod hok hrec).symm
    have ht2 : ((((((2 * k + 3) % m * s.t1 + m - ((k + 1) % m * 5 * s.t0) % m) % m) * inv) % m : ℕ) : ZMod m) =
        (T (k + 2) 1 (-1) : ZMod m) := by
      have hrec : ((k + 2 : ℕ) : ZMod m) * (T (k + 2) 1 (-1) : ZMod m) =
          (2 * (k : ZMod m) + 3) * (T (k + 1) 1 (-1) : ZMod m) -
          ((k : ZMod m) + 1) * 5 * (T k 1 (-1) : ZMod m) := by
        have h := congrArg (fun z : ℤ => (z : ZMod m)) (T_rec3 1 (-1) k)
        push_cast at h ⊢
        linear_combination h
      have hsub_le : ((k + 1) % m * 5 * s.t0) % m ≤ (2 * k + 3) % m * s.t1 + m :=
        le_trans (Nat.le_of_lt (Nat.mod_lt _ hm)) (Nat.le_add_left _ _)
      have hnum : (((((2 * k + 3) % m * s.t1 + m - ((k + 1) % m * 5 * s.t0) % m) % m : ℕ) : ZMod m)) =
          (2 * (k : ZMod m) + 3) * (T (k + 1) 1 (-1) : ZMod m) -
          ((k : ZMod m) + 1) * 5 * (T k 1 (-1) : ZMod m) := by
        rw [ZMod.natCast_mod, Nat.cast_sub hsub_le, Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        rw [ZMod.natCast_mod, ZMod.natCast_mod, ht0, ht1]
        push_cast; ring
      rw [ZMod.natCast_mod, Nat.cast_mul, hnum]
      exact (inv_cancel_zmod hok hrec).symm
    have huk : ((s.v0 * ((s.t0 * s.t0) % m) % m : ℕ) : ZMod m) = (U k : ZMod m) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hv0, ht0]
      simp [U, sq]
    have hq50' : (((s.qk50 * qi50) % m : ℕ) : ZMod m) = (qi50 : ZMod m) ^ (k + 1) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, hq50, pow_succ]
    have ha50' : (((s.a50 + s.v0 * (s.t0 * s.t0 % m) % m * s.qk50) % m : ℕ) : ZMod m) =
        ∑ j ∈ Finset.range (k + 1), (U j : ZMod m) * (qi50 : ZMod m) ^ j := by
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ha50, huk, hq50, Finset.sum_range_succ]
    let s2 : S50St := {
      v0 := s.v1,
      v1 := ((((2 * k + 3) % m * 4 * s.v1 + m - ((k + 1) % m * 12 * s.v0) % m) % m) * inv) % m,
      t0 := s.t1,
      t1 := ((((2 * k + 3) % m * s.t1 + m - ((k + 1) % m * 5 * s.t0) % m) % m) * inv) % m,
      qk50 := (s.qk50 * qi50) % m,
      a50 := (s.a50 + (s.v0 * ((s.t0 * s.t0) % m) % m) * s.qk50) % m
    }
    have hinv2 : s50Inv m qi50 (k + 1) s2 := ⟨hv1, hv2, ht1, ht2, hq50', ha50'⟩
    have ih := s50Step_sound hm rest (k + 1) s2 s_out hinv2 hs
    rwa [show k + (inv :: rest).length = k + 1 + rest.length by simp; omega]

private lemma s50Inv_init {m qi50 : ℕ} :
    s50Inv m qi50 0 ⟨1, 4 % m, 1, 1 % m, 1, 0⟩ := by
  refine ⟨by simp [T_zero], ?_, by simp [T_zero], ?_, by simp, by simp⟩
  · rw [T_one, ZMod.natCast_mod]; norm_num
  · rw [T_one, ZMod.natCast_mod]; norm_num

private def buildCs (m k c : ℕ) (acc : List ℕ) : List ℕ → Option (List ℕ)
  | [] => some acc
  | inv :: rest =>
    if (k + 1) * inv % m == 1 then
      let c' := ((c * (2 * (2 * k + 1))) % m * inv) % m
      buildCs m (k + 1) c' (c' :: acc) rest
    else none

private lemma buildCs_sound {m : ℕ} :
    ∀ (invs : List ℕ) (k c : ℕ) (acc out : List ℕ),
      (c : ZMod m) = ((2 * k).choose k : ZMod m) →
      acc.length = k + 1 →
      (∀ j ≤ k, (acc.getD j 0 : ZMod m) = ((2 * (k - j)).choose (k - j) : ZMod m)) →
      buildCs m k c acc invs = some out →
      out.length = k + invs.length + 1 ∧
      ∀ j ≤ k + invs.length, (out.getD j 0 : ZMod m) =
        ((2 * (k + invs.length - j)).choose (k + invs.length - j) : ZMod m)
  | [], k, c, acc, out, _, hlen, hget, hb => by
    simp only [buildCs, Option.some.injEq] at hb
    subst hb; simpa using ⟨hlen, hget⟩
  | inv :: rest, k, c, acc, out, hc, hlen, hget, hb => by
    simp only [buildCs] at hb
    split_ifs at hb with hok
    simp only [beq_iff_eq] at hok
    set c' := ((c * (2 * (2 * k + 1))) % m * inv) % m
    have hc' : (c' : ZMod m) = ((2 * (k + 1)).choose (k + 1) : ZMod m) := by
      have hrec : ((k + 1 : ℕ) : ZMod m) * ((2 * (k + 1)).choose (k + 1) : ZMod m) =
          (2 * (2 * k + 1) : ℕ) * ((2 * k).choose k : ZMod m) := by
        have := congrArg (fun x : ℕ => (x : ZMod m)) (central_binom_rec k)
        simpa [Nat.cast_mul, mul_assoc] using this
      dsimp only [c']
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hc,
        mul_comm ((2 * k).choose k : ZMod m)]
      exact (inv_cancel_zmod hok hrec).symm
    have hget' : ∀ j ≤ k + 1, ((c' :: acc).getD j 0 : ZMod m) =
        ((2 * (k + 1 - j)).choose (k + 1 - j) : ZMod m) := by
      intro j hj
      cases j with
      | zero => simpa using hc'
      | succ j =>
        simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
        exact hget j (by omega)
    have ih := buildCs_sound rest (k + 1) c' (c' :: acc) out hc' (by simp [hlen]) hget' hb
    simpa [show k + 1 + rest.length = k + (inv :: rest).length by simp; omega] using ih

private def sumDs (p m h inv4 j d pinv4 acc : ℕ) : List ℕ → List ℕ → Option ℕ
  | [], _ => some acc
  | [cj], _ =>
    let term := (((cj * cj) % m * d) % m * pinv4) % m
    some ((acc + term) % m)
  | cj :: restCs, inv :: restInvs =>
    let term := (((cj * cj) % m * d) % m * pinv4) % m
    let acc' := (acc + term) % m
    let u := 2 * j
    let w := 4 * (h - j) - 3
    let num := (((w + 4) * (w + 3)) % m * (((w + 2) * (w + 1)) % m)) % m
    let den := (((u + 1) * (u + 2)) % m * (((u + w + 4) * (u + w + 3)) % m)) % m
    if den * inv % m == 1 then
      let d' := ((d * num) % m * inv) % m
      let pinv4' := (pinv4 * inv4) % m
      sumDs p m h inv4 (j + 1) d' pinv4' acc' restCs restInvs
    else none
  | _ :: _ :: _, [] => none

private lemma sumDs_sound {p m h inv4 : ℕ} (hh : p = 2 * h + 1) :
    ∀ (cs invs : List ℕ) (j d pinv4 acc out : ℕ),
      j + cs.length = h + 1 →
      (∀ i < cs.length, (cs.getD i 0 : ZMod m) =
        ((2 * (h - (j + i))).choose (h - (j + i)) : ZMod m)) →
      (d : ZMod m) = ((p + 2 * (h - j)).choose (2 * j) : ZMod m) →
      (pinv4 : ZMod m) = (inv4 : ZMod m) ^ j →
      (acc : ZMod m) = ∑ i ∈ Finset.range j,
        ((2 * (h - i)).choose (h - i) : ZMod m) ^ 2 *
        ((p + 2 * (h - i)).choose (2 * i) : ZMod m) * (inv4 : ZMod m) ^ i →
      sumDs p m h inv4 j d pinv4 acc cs invs = some out →
      (out : ZMod m) = ∑ i ∈ Finset.range (h + 1),
        ((2 * (h - i)).choose (h - i) : ZMod m) ^ 2 *
        ((p + 2 * (h - i)).choose (2 * i) : ZMod m) * (inv4 : ZMod m) ^ i
  | [], _, j, d, pinv4, acc, out, hlen, _, _, _, hacc, hs => by
    simp only [sumDs, Option.some.injEq] at hs
    subst hs
    have hj : j = h + 1 := by simp at hlen; omega
    rwa [hj] at hacc
  | [cj], _, j, d, pinv4, acc, out, hlen, hcs, hd, hpinv4, hacc, hs => by
    simp only [sumDs, Option.some.injEq] at hs
    subst hs
    have hj : j = h := by simp at hlen; omega
    have hcj : (cj : ZMod m) = ((2 * (h - j)).choose (h - j) : ZMod m) := by
      simpa using hcs 0 (by simp)
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
      Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hacc, hcj, hd, hpinv4]
    rw [← sq, ← hj, Finset.sum_range_succ]
  | cj :: c1 :: restCs, [], _, _, _, _, _, _, _, _, _, _, hs => by
    simp [sumDs] at hs
  | cj :: c1 :: restCs, inv :: restInvs, j, d, pinv4, acc, out, hlen, hcs, hd, hpinv4, hacc, hs => by
    simp only [sumDs] at hs
    split_ifs at hs with hok
    simp only [beq_iff_eq] at hok
    have hjlt : j < h := by simp at hlen; omega
    have hcj : (cj : ZMod m) = ((2 * (h - j)).choose (h - j) : ZMod m) := by
      simpa using hcs 0 (by simp)
    set u := 2 * j
    set w := 4 * (h - j) - 3
    have huw4 : u + w + 4 = p + 2 * (h - j) := by dsimp only [u, w]; omega
    have huw2 : u + w + 2 = p + 2 * (h - (j + 1)) := by dsimp only [u, w]; omega
    have hu2 : u + 2 = 2 * (j + 1) := by dsimp only [u]; omega
    set num := (((w + 4) * (w + 3)) % m * (((w + 2) * (w + 1)) % m)) % m
    set den := (((u + 1) * (u + 2)) % m * (((u + w + 4) * (u + w + 3)) % m)) % m
    have hd' : ((((d * num) % m * inv) % m : ℕ) : ZMod m) =
        ((p + 2 * (h - (j + 1))).choose (2 * (j + 1)) : ZMod m) := by
      have hcm := congrArg (fun x : ℕ => (x : ZMod m)) (choose_move u w)
      rw [huw2, hu2, huw4] at hcm
      have hden_cast : (den : ZMod m) =
          (((u + 1) * (2 * (j + 1)) * (p + 2 * (h - j)) * (u + w + 3) : ℕ) : ZMod m) := by
        dsimp only [den]
        rw [← hu2, ← huw4, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod]
        push_cast; ring
      have hnum_cast : (num : ZMod m) =
          (((w + 4) * (w + 3) * (w + 2) * (w + 1) : ℕ) : ZMod m) := by
        dsimp only [num]
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod]
        push_cast; ring
      have hrec : (den : ZMod m) * ((p + 2 * (h - (j + 1))).choose (2 * (j + 1)) : ZMod m) =
          ((p + 2 * (h - j)).choose (2 * j) : ZMod m) * (num : ZMod m) := by
        rw [hden_cast, hnum_cast, mul_comm]
        simpa [u, Nat.cast_mul] using hcm
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hd]
      exact (inv_cancel_zmod hok hrec).symm
    have hpinv4' : (((pinv4 * inv4) % m : ℕ) : ZMod m) = (inv4 : ZMod m) ^ (j + 1) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, hpinv4, pow_succ]
    have hacc' : (((acc + (((cj * cj) % m * d) % m * pinv4) % m) % m : ℕ) : ZMod m) =
        ∑ i ∈ Finset.range (j + 1),
          ((2 * (h - i)).choose (h - i) : ZMod m) ^ 2 *
          ((p + 2 * (h - i)).choose (2 * i) : ZMod m) * (inv4 : ZMod m) ^ i := by
      rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
        Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hacc, hcj, hd, hpinv4, ← sq,
        Finset.sum_range_succ]
    have hcs' : ∀ i < (c1 :: restCs).length, ((c1 :: restCs).getD i 0 : ZMod m) =
        ((2 * (h - (j + 1 + i))).choose (h - (j + 1 + i)) : ZMod m) := by
      intro i hi
      have h1 := hcs (i + 1) (by simp at hi ⊢; omega)
      have heq : j + (i + 1) = j + 1 + i := by omega
      rw [heq] at h1
      simpa using h1
    exact sumDs_sound hh (c1 :: restCs) restInvs (j + 1)
      (((d * num) % m * inv) % m) ((pinv4 * inv4) % m)
      ((acc + (((cj * cj) % m * d) % m * pinv4) % m) % m) out
      (by simp at hlen ⊢; omega) hcs' hd' hpinv4' hacc' hs

private def powNatMod (b m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | e + 1 => (powNatMod b m e * b) % m

private lemma powNatMod_cast (b m e : ℕ) :
    (powNatMod b m e : ZMod m) = (b : ZMod m) ^ e := by
  induction e with
  | zero => simp [powNatMod, ZMod.natCast_mod]
  | succ e ih =>
    rw [powNatMod, ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ]

private def checkTransfer (p : ℕ) : Bool :=
  let m := p * p
  let h := (p - 1) / 2
  let qi50 := modInv (m - 50 % m) m
  let inv4 := modInv (m - 4 % m) m
  if ((m - 50 % m) * qi50) % m == 1 && ((m - 4 % m) * inv4) % m == 1 then
    let invs50 := batchInv m ((List.range (p - 2)).map (fun k => k + 2))
    let invsC := batchInv m ((List.range h).map (fun k => k + 1))
    let densD := (List.range h).map fun j =>
      let u := 2 * j
      let w := 4 * (h - j) - 3
      (((u + 1) * (u + 2)) % m * (((u + w + 4) * (u + w + 3)) % m)) % m
    let invsD := batchInv m densD
    if invs50.length == p - 2 && invsC.length == h then
      match s50Step m qi50 0 ⟨1, 4 % m, 1, 1 % m, 1, 0⟩ invs50 with
      | none => false
      | some s =>
        let uk0 := (s.v0 * ((s.t0 * s.t0) % m)) % m
        let uk1 := (s.v1 * ((s.t1 * s.t1) % m)) % m
        let f50 := (s.a50 + uk0 * s.qk50 + uk1 * ((s.qk50 * qi50) % m)) % m
        match buildCs m 0 1 [1] invsC with
        | none => false
        | some cs =>
          match sumDs p m h inv4 0 1 1 0 cs invsD with
          | none => false
          | some acc =>
            let rhs := (powNatMod (m - 4 % m) m h * acc) % m
            f50 == rhs
    else false
  else false

private lemma congSq_of_zmod_eq {p : ℕ} {qi50 ans : ℕ}
    (hp : p.Prime) (hp5 : 5 < p)
    (hqi50 : (-50 : ZMod (p * p)) * (qi50 : ZMod (p * p)) = 1)
    (hsum : (ans : ZMod (p * p)) = ∑ j ∈ Finset.range p, (U j : ZMod (p * p)) * (qi50 : ZMod (p * p)) ^ j)
    (hrhs : (ans : ZMod (p * p)) = (∑ n ∈ Finset.range p, a179524 n : ZMod (p * p))) :
    CongSq (S0 (-50) p) ((∑ n ∈ Finset.range p, a179524 n : ℤ) : ℚ) p := by
  set L : ℤ := ∑ k ∈ Finset.range p, U k * (-50 : ℤ) ^ (p - 1 - k)
  set R : ℤ := ∑ n ∈ Finset.range p, a179524 n
  set D : ℤ := (-50 : ℤ) ^ (p - 1)
  have hLD : (L : ZMod (p * p)) = (D : ZMod (p * p)) * (ans : ZMod (p * p)) := by
    rw [hsum, Finset.mul_sum]
    dsimp only [L, D]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkp : k ≤ p - 1 := by have := Finset.mem_range.mp hk; omega
    have hpow : (-50 : ZMod (p * p)) ^ (p - 1) =
        (-50 : ZMod (p * p)) ^ (p - 1 - k) * (-50 : ZMod (p * p)) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkp]
    calc (U k : ZMod (p * p)) * (-50 : ZMod (p * p)) ^ (p - 1 - k)
        = (U k : ZMod (p * p)) * (-50 : ZMod (p * p)) ^ (p - 1 - k) *
          ((-50 : ZMod (p * p)) * (qi50 : ZMod (p * p))) ^ k := by rw [hqi50, one_pow, mul_one]
      _ = (-50 : ZMod (p * p)) ^ (p - 1) * ((U k : ZMod (p * p)) * (qi50 : ZMod (p * p)) ^ k) := by
          rw [hpow, mul_pow]; ring
  have hzmod : ((L - R * D : ℤ) : ZMod (p * p)) = 0 := by
    rw [Int.cast_sub, sub_eq_zero, hLD, hrhs]
    dsimp only [R, D]
    push_cast; ring
  have hdvd : ((p * p : ℕ) : ℤ) ∣ L - R * D :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (L - R * D) (p * p)).mp hzmod
  rcases hdvd with ⟨q, hq⟩
  refine ⟨(q : ℚ) / (D : ℚ), ?_, ?_⟩
  · have hD0 : (D : ℚ) ≠ 0 := by
      dsimp only [D]; push_cast; exact pow_ne_zero _ (by norm_num)
    have hS0 : S0 (-50) p = (L : ℚ) / (D : ℚ) := by
      unfold S0
      rw [eq_div_iff hD0, Finset.sum_mul]
      dsimp only [L, D]; push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkp : k < p := Finset.mem_range.mp hk
      have h50 : (-50 : ℚ) ≠ 0 := by norm_num
      have hexp : p - 1 = k + (p - 1 - k) := by omega
      rw [hexp, pow_add]
      have hsub : k + (p - 1 - k) - k = p - 1 - k := by omega
      rw [hsub]; field_simp
    rw [hS0, div_sub' hD0, mul_comm (D : ℚ) (R : ℚ)]
    have hq_rat : (L : ℚ) - (R : ℚ) * (D : ℚ) = (p : ℚ) ^ 2 * (q : ℚ) := by
      have h1 : (L - R * D : ℤ) = ((p : ℤ) ^ 2) * q := by simpa [sq] using hq
      exact_mod_cast h1
    rw [hq_rat]; ring
  · have hcop50 : Nat.Coprime 50 p := by
      have hndvd : ¬ p ∣ 50 := by
        intro h
        have hfac : p ∣ 2 * 5 * 5 := h
        rcases hp.dvd_mul.mp hfac with h25 | h5
        · rcases hp.dvd_mul.mp h25 with h2 | h5'
          · have := Nat.le_of_dvd (by omega) h2; omega
          · have := Nat.le_of_dvd (by omega) h5'; omega
        · have := Nat.le_of_dvd (by omega) h5; omega
      exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hDabs : D.natAbs = 50 ^ (p - 1) := by dsimp only [D]; rw [Int.natAbs_pow]; norm_num
    have hcopD : Nat.Coprime D.natAbs p := by rw [hDabs]; exact hcop50.pow_left (p - 1)
    have hden_dvd : ((q : ℚ) / (D : ℚ)).den ∣ D.natAbs := by
      have heq : (q : ℚ) / (D : ℚ) = Rat.divInt q D := by rw [Rat.divInt_eq_div]
      rw [heq]; exact Int.natCast_dvd.mp (Rat.den_dvd q D)
    exact hcopD.coprime_dvd_left hden_dvd

private lemma checkTransfer_sound {p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hchk : checkTransfer p = true) :
    CongSq (S0 (-50) p)
      ((∑ n ∈ Finset.range p, ∑ k ∈ Finset.range (n + 1),
          (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 : ℤ) : ℚ) p := by
  unfold checkTransfer at hchk
  dsimp only at hchk
  set m := p * p
  set h := (p - 1) / 2
  set qi50 := modInv (m - 50 % m) m
  set inv4 := modInv (m - 4 % m) m
  have hm0 : 0 < m := by dsimp only [m]; nlinarith
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hh : p = 2 * h + 1 := by dsimp only [h]; omega
  by_cases hinv : ((m - 50 % m) * qi50) % m == 1 && ((m - 4 % m) * inv4) % m == 1
  · rw [if_pos hinv] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hinv
    set invs50 := batchInv m ((List.range (p - 2)).map (fun k => k + 2))
    set invsC := batchInv m ((List.range h).map (fun k => k + 1))
    set densD := (List.range h).map fun j =>
      let u := 2 * j
      let w := 4 * (h - j) - 3
      (((u + 1) * (u + 2)) % m * (((u + w + 4) * (u + w + 3)) % m)) % m
    set invsD := batchInv m densD
    by_cases hlen : invs50.length == p - 2 && invsC.length == h
    · rw [if_pos hlen] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hlen
      cases hs50 : s50Step m qi50 0 ⟨1, 4 % m, 1, 1 % m, 1, 0⟩ invs50 with
      | none => simp [hs50] at hchk
      | some s =>
        rw [hs50] at hchk; dsimp only at hchk
        cases hcs : buildCs m 0 1 [1] invsC with
        | none => simp [hcs] at hchk
        | some cs =>
          rw [hcs] at hchk; dsimp only at hchk
          cases hds : sumDs p m h inv4 0 1 1 0 cs invsD with
          | none => simp [hds] at hchk
          | some acc =>
            rw [hds] at hchk; dsimp only at hchk
            simp only [beq_iff_eq] at hchk
            have hqi50_z : (-50 : ZMod m) * (qi50 : ZMod m) = 1 := by
              have h1 : (((m - 50 % m) * qi50 : ℕ) : ZMod m) = 1 := by
                rw [← ZMod.natCast_mod, hinv.1, Nat.cast_one]
              rw [Nat.cast_mul, zmod_cast_sub_mod m 50 hm0] at h1
              simpa using h1
            have hinv4_z : (-4 : ZMod m) * (inv4 : ZMod m) = 1 := by
              have h1 : (((m - 4 % m) * inv4 : ℕ) : ZMod m) = 1 := by
                rw [← ZMod.natCast_mod, hinv.2, Nat.cast_one]
              rw [Nat.cast_mul, zmod_cast_sub_mod m 4 hm0] at h1
              simpa using h1
            have hs_inv : s50Inv m qi50 (p - 2) s := by
              have h1 := s50Step_sound hm0 invs50 0 _ s s50Inv_init hs50
              rwa [zero_add, hlen.1] at h1
            rcases hs_inv with ⟨hv0, hv1, ht0, ht1, hq50, ha50⟩
            set uk0 := (s.v0 * ((s.t0 * s.t0) % m)) % m
            set uk1 := (s.v1 * ((s.t1 * s.t1) % m)) % m
            set f50 := (s.a50 + uk0 * s.qk50 + uk1 * ((s.qk50 * qi50) % m)) % m
            have hf50 : (f50 : ZMod m) =
                ∑ j ∈ Finset.range p, (U j : ZMod m) * (qi50 : ZMod m) ^ j := by
              have huk0 : (uk0 : ZMod m) = (U (p - 2) : ZMod m) := by
                dsimp only [uk0]; rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
                  Nat.cast_mul, hv0, ht0]; simp [U, sq]
              have huk1 : (uk1 : ZMod m) = (U (p - 1) : ZMod m) := by
                have hidx : p - 2 + 1 = p - 1 := by omega
                rw [hidx] at hv1 ht1
                dsimp only [uk1]; rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
                  Nat.cast_mul, hv1, ht1]; simp [U, sq]
              have hq1 : (((s.qk50 * qi50) % m : ℕ) : ZMod m) = (qi50 : ZMod m) ^ (p - 1) := by
                rw [ZMod.natCast_mod, Nat.cast_mul, hq50, ← pow_succ,
                  show p - 2 + 1 = p - 1 by omega]
              dsimp only [f50]
              rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
                ha50, huk0, hq50, huk1, hq1]
              rw [show p = (p - 2) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
              simp [show p - 2 + 1 = p - 1 by omega]
            have hcs_inv := buildCs_sound invsC 0 1 [1] cs (by simp) rfl
              (fun j hj => by rw [show j = 0 by omega]; simp) hcs
            rw [zero_add, hlen.2] at hcs_inv
            have hacc_eq := sumDs_sound (m := m) hh cs invsD 0 1 1 0 acc
              (by omega) (fun i hi => by simpa using hcs_inv.2 i (by omega))
              (by simp) (by simp) (by simp) hds
            have hrhs_cast : (f50 : ZMod m) = (∑ n ∈ Finset.range p, a179524 n : ZMod m) := by
              rw [hchk, ZMod.natCast_mod, Nat.cast_mul, powNatMod_cast,
                zmod_cast_sub_mod m 4 hm0, hacc_eq]
              have hcol := collapse_reflect hp (by omega) hh (inv4 := inv4) hinv4_z
              rw [hcol]
              norm_num
            exact congSq_of_zmod_eq hp hp5 hqi50_z hf50 hrhs_cast
    · rw [if_neg hlen] at hchk; cases hchk
  · rw [if_neg hinv] at hchk; cases hchk

private def primes1 : List ℕ :=
  [307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397]

private def primes2 : List ℕ :=
  [401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491]

private def primes3 : List ℕ :=
  [499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]

private lemma check_primes1 : primes1.all checkTransfer = true := by decide +kernel
private lemma check_primes2 : primes2.all checkTransfer = true := by decide +kernel
private lemma check_primes3 : primes3.all checkTransfer = true := by decide +kernel

private lemma mem_primes_all (p : ℕ) (hlo : 300 < p) (hhi : p ≤ 600) (hp : p.Prime) :
    p ∈ primes1 ++ primes2 ++ primes3 := by
  have hall : ∀ n < 601, (300 < n ∧ n.Prime) → n ∈ primes1 ++ primes2 ++ primes3 := by decide +kernel
  exact hall p (by omega) ⟨hlo, hp⟩

theorem solve_H1 : OMA.R_oeis_a329073_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp hp5
  have hmem := mem_primes_all p hlo hhi hp
  have hchk : checkTransfer p = true := by
    simp only [List.mem_append] at hmem
    rcases hmem with (h1 | h2) | h3
    · exact List.all_eq_true.mp check_primes1 p h1
    · exact List.all_eq_true.mp check_primes2 p h2
    · exact List.all_eq_true.mp check_primes3 p h3
  exact checkTransfer_sound hp hp5 hchk

end OMA.Proof_A329073_H2_600

theorem OMA.solution : OMA.R_oeis_a329073_R1_H4_R1_H2_R1_H2_R1.H1 :=
  OMA.Proof_A329073_H2_600.solve_H1
