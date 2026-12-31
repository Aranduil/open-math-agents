import OMAReductions.R_oeis_a290268_R2_H1_R1_H3_R1_H2_R1

/-!
# A290268. Nonvanishing for the longer block, 301 ≤ D ≤ 600

This file adapts the interval up to D = 300 by @mjkang-estrella, including
the local scaling lemma, reversed coefficients and packed residue arithmetic.
Source: lefttosolve2/open-math-agents, commit 917f6ce8b2186d7667975ee47bbad426d4ae8b65,
proofs/oeis-a290268.R2.H1.R1.H3.R1.H1.lean.
Copyright 2026 Guillaume Baud and Left to Solve contributors, Apache License 2.0.
See also @walterreade, @drmarkolukic-afk, @i-qedaudit, @balacccpbule-ux, @7fff-zip,
and the ProveIt work of Vladimir Reshetnikov et al. on https://oeis.org/A290268.

After integral scaling at p, the selected coefficient is a coordinate of the
tensor product of the surviving linear factors, contracted by multiplication.
For p > 2s+2, all the negative roots disappear. The same t diagonal entries
now serve at every prime in a chain. Their product is a determinant, and
one gcd certifies full local rank simultaneously for all those primes.
The formal proof uses this unit condition directly. Intermediate primes
use shorter individual intervals, and the initial interval uses one scan.
The untrusted witness search need not be reproduced to verify the proof.
-/
open Finset Polynomial
namespace Wide

noncomputable def factors (R : Type) [CommRing R] (ε : R) (m : ℕ) : Polynomial R :=
  ∏ i ∈ range m, (X + C (ε * ((i:R)+1)))

noncomputable def full (R : Type) [CommRing R] (m q : ℕ) : Polynomial R :=
  factors R (-1) m * factors R 1 q

noncomputable def target (R : Type) [CommRing R] (d q : ℕ) : Polynomial R :=
  (∏ i ∈ Ico (2*d) q, (C ((i:R)+1) + X)) *
    ∏ i ∈ range (2*d), (C (((i:R)+1)^2) - X^2)

lemma target_cast (R : Type) [CommRing R] (d q : ℕ) :
    (target ℤ d q).map (Int.castRingHom R) = target R d q := by
  simp [target, Polynomial.map_prod]

lemma full_cast (R : Type) [CommRing R] (m q : ℕ) :
    (full ℤ m q).map (Int.castRingHom R) = full R m q := by
  simp [full,factors, Polynomial.map_prod]

lemma full_eq (d q : ℕ) (h : 2*d ≤ q) :
    full ℤ (2*d) q = target ℤ d q * C ((-1 : ℤ)^(2*d)) := by
  rw [full,factors,factors,target,
    ← prod_range_mul_prod_Ico (fun i => X + C ((1:ℤ)*(i+1))) h,
    ← mul_assoc, mul_comm _ (∏ i ∈ Ico _ _, _), ← prod_mul_distrib,mul_assoc,map_pow]
  simp only [one_mul,add_comm X (C _)]
  congr 1
  rw [show C (-1 : ℤ)^(2*d) = ∏ _i ∈ range (2*d), C (-1 : ℤ) by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [map_pow, map_neg, map_one]
  simp only [neg_mul,one_mul,map_neg]
  ring

lemma transfer (d q : ℕ) (h : 2*d ≤ q) (hn : (full ℤ (2*d) q).coeff (d-1) ≠ 0) :
    (target ℚ d q).coeff (d-1) ≠ 0 := by
  intro he
  rw [← target_cast, coeff_map, Int.coe_castRingHom] at he
  apply hn
  rw [full_eq _ _ h, coeff_mul_C, show (target ℤ d q).coeff (d-1) = 0 by simpa using he,
    zero_mul]

/-- Substitute pX and remove a factor p on every multiple of p. -/
def Scale (p : ℕ) (P : ℤ[X]) (Q : (ZMod p)[X]) : Prop :=
  ∃ (A : ℤ[X]) (c : ℤ) (z : ZMod p), c ≠ 0 ∧ z ≠ 0 ∧
    (∀ i : ℕ, c * A.coeff i = P.coeff i * (p:ℤ)^i) ∧
    A.map (Int.castRingHom (ZMod p)) = Q * C z

lemma factors_succ {R : Type} [CommRing R] (ε : R) (m : ℕ) :
    factors R ε (m+1) = factors R ε m * (X + C (ε * ((m:R)+1))) := prod_range_succ _ _

lemma scale_step {p : ℕ} [Fact p.Prime] {P : ℤ[X]} {Q : (ZMod p)[X]}
    (h : Scale p P Q) (ε : ℤ) (hu : (ε:ZMod p) ≠ 0) (m : ℕ) :
    Scale p (P * factors ℤ ε m) (Q * factors (ZMod p) ε (m/p)) := by
  have hp := Fact.out (p := Nat.Prime p)
  induction m with
  | zero => simpa [factors]
  | succ m ih =>
    obtain ⟨A,c,z,hc,hz,ha,he⟩ := ih
    have hZ : ((p:ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    rw [Nat.succ_div,factors_succ,← mul_assoc]
    by_cases hd : p ∣ m+1
    · rw [if_pos hd,factors_succ,← mul_assoc]
      have hm : (m:ℤ)+1 = p * (((m+1)/p : ℕ):ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd).symm
      have hk : ((m+1)/p:ℕ) = m/p + 1 := by rw [Nat.succ_div,if_pos hd]
      refine ⟨A * (X + C (ε * (((m+1)/p : ℕ):ℤ))),c*p,z,
        mul_ne_zero hc (by exact_mod_cast hp.ne_zero),hz,?_,?_⟩
      · intro i
        rw [mul_add,mul_add,coeff_add,coeff_add,coeff_mul_C,coeff_mul_C,hm]
        cases i with
        | zero =>
          rw [coeff_mul_X_zero,coeff_mul_X_zero]
          have h0 := ha 0
          rw [pow_zero,mul_one] at h0
          rw [← h0]; ring
        | succ i =>
          rw [coeff_mul_X, coeff_mul_X]
          linear_combination (p:ℤ)*ha i + (p:ℤ)*ε*(((m+1)/p : ℕ):ℤ)*ha (i+1)
      · rw [Polynomial.map_mul,he,hk]
        simp only [Polynomial.map_add,Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom,
          Int.cast_mul,Nat.cast_add,Nat.cast_one,Int.cast_add,Int.cast_one,Int.cast_natCast]
        ring
    · rw [if_neg hd,add_zero]
      have h1 : ((m:ZMod p)+1) ≠ 0 := by
        simpa only [Nat.cast_add,Nat.cast_one] using mt (ZMod.natCast_eq_zero_iff (m+1) p).mp hd
      refine ⟨A * (X * C (p:ℤ) + C (ε * ((m:ℤ)+1))),c,z*((ε:ZMod p)*(m+1)),hc,
        mul_ne_zero hz (mul_ne_zero hu h1),?_,?_⟩
      · intro i
        rw [mul_add,mul_add (P * factors ℤ ε m) X,← mul_assoc,coeff_add,coeff_add,coeff_mul_C,coeff_mul_C,coeff_mul_C]
        cases i with
        | zero =>
          rw [coeff_mul_X_zero,coeff_mul_X_zero]
          linear_combination ε*((m:ℤ)+1)*ha 0
        | succ i =>
          rw [coeff_mul_X,coeff_mul_X]
          linear_combination (p:ℤ)*ha i + ε*((m:ℤ)+1)*ha (i+1)
      · rw [Polynomial.map_mul,he]
        simp [mul_assoc]

lemma shrink (p m q s : ℕ) [Fact p.Prime]
    (h : ((full ℤ (m/p) (q/p)).coeff s : ZMod p) ≠ 0) : (full ℤ m q).coeff s ≠ 0 := by
  have h0 : Scale p 1 1 := by
    refine ⟨1,1,1,one_ne_zero,one_ne_zero,?_,by simp⟩
    intro i
    by_cases hi : i = 0
    · simp [hi]
    simp [coeff_one,hi]
  have h1 := scale_step h0 (-1) (by simp) m
  have h2 := scale_step h1 1 (by simp) q
  simp only [one_mul,Int.cast_one,Int.cast_neg] at h2
  change Scale p (full ℤ m q) (full (ZMod p) (m/p) (q/p)) at h2
  obtain ⟨A,c,z,hc,hz,ha,he⟩ := h2
  intro hzero
  have hh := ha s
  rw [hzero,zero_mul] at hh
  have hs := (mul_eq_zero.mp hh).resolve_left hc
  have ht := congrArg (fun f : (ZMod p)[X] => f.coeff s) he
  rw [coeff_map,hs,map_zero,coeff_mul_C,← full_cast,coeff_map,Int.coe_castRingHom] at ht
  exact mul_ne_zero h hz ht.symm

/-- Reversed products. The first a factors have constant coefficient -1. -/
noncomputable def rev (a b : ℕ) : ℤ[X] :=
  (∏ i ∈ range a, (C (-1) + X * C ((i:ℤ)+1))) *
  ∏ i ∈ range b, (C 1 + X * C ((i:ℤ)+1))

lemma rev_left (a b : ℕ) :
    rev (a+1) b = rev a b * (C (-1) + X * C ((a:ℤ)+1)) := by
  rw [rev,rev,prod_range_succ]
  ring

lemma rev_right (a b : ℕ) :
    rev a (b+1) = rev a b * (C 1 + X * C ((b:ℤ)+1)) := by
  rw [rev,rev,prod_range_succ,mul_assoc]

lemma degree_fact (ε : ℤ) (m : ℕ) : (factors ℤ ε m).natDegree ≤ m := by
  unfold factors
  refine (natDegree_prod_le _ _).trans ?_
  simp only [natDegree_X_add_C,sum_const,card_range,smul_eq_mul,mul_one,le_refl]

lemma rev_formula (a b : ℕ) :
    rev a b = reflect (a+b) (full ℤ a b) * C ((-1:ℤ)^a) := by
  have hx : reflect 1 (X:ℤ[X]) = 1 := by
    simp
  rw [full,reflect_mul _ _ (degree_fact _ _) (degree_fact _ _)]
  have hpos : (∏ i ∈ range b, (C 1 + X * C ((i:ℤ)+1))) = reflect b (factors ℤ 1 b) := by
    induction b with
    | zero => simp [factors,reflect_one]
    | succ n ih =>
      rw [prod_range_succ,factors_succ,reflect_mul _ _ (degree_fact _ _) (natDegree_X_add_C _).le,
        reflect_add,hx,reflect_C,ih,one_mul,map_one,pow_one,mul_comm X]
  have hneg : (∏ i ∈ range a, (C (-1) + X * C ((i:ℤ)+1))) =
      reflect a (factors ℤ (-1) a) * C ((-1:ℤ)^a) := by
    induction a with
    | zero => simp [factors,reflect_one]
    | succ n ih =>
      rw [prod_range_succ,factors_succ,reflect_mul _ _ (degree_fact _ _) (natDegree_X_add_C _).le,
        reflect_add,hx,reflect_C,ih,pow_one,pow_succ,map_mul,map_mul,map_neg,map_one]
      ring
  rw [rev,hneg,hpos]; ring

def Slim (n : ℕ) (P : ℤ[X]) := ∀ k : ℕ, (P.coeff k).natAbs ≤ (n*1024)^k

lemma slim_step {P : ℤ[X]} {n : ℕ} (h : Slim n P) (ε c : ℤ) (he : ε.natAbs = 1)
    (hc : c.natAbs ≤ 1024) : Slim (n+1) (P * (C ε + X * C c)) := by
  intro k
  rw [mul_add,← mul_assoc,coeff_add,coeff_mul_C,coeff_mul_C]
  cases k with
  | zero =>
    rw [coeff_mul_X_zero,zero_mul,add_zero,Int.natAbs_mul,he,mul_one,pow_zero]
    simpa only [pow_zero] using h 0
  | succ k =>
    rw [coeff_mul_X]
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,he,mul_one]
    refine (Nat.add_le_add (h _) (Nat.mul_le_mul (h k) hc)).trans ?_
    rw [pow_succ,pow_succ,← mul_add,add_mul,one_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k)

lemma slim_rev (a b : ℕ) (hn : a+b ≤ 1024) : Slim (a+b) (rev a b) := by
  induction a with
  | succ a ih =>
    rw [rev_left,show a+1+b=a+b+1 by omega]
    exact slim_step (ih (by omega)) _ _ (by decide) (by omega)
  | zero =>
    induction b with
    | zero =>
      intro i
      by_cases hi : i = 0 <;> simp [rev,coeff_one,hi]
    | succ b ih =>
      rw [rev_right,← add_assoc]
      exact slim_step (ih (by omega)) _ _ (by decide) (by omega)

lemma small_coeff (a b t k : ℕ) (hn : a+b ≤ 1024) (hk : k < t) :
    4 * ((rev a b).coeff k).natAbs < 2^(20*t+2) := by
  have h := slim_rev a b hn k
  have hl : (a+b)*1024 ≤ 2^20 := by omega
  have hu := Nat.pow_le_pow_left hl k
  rw [← pow_mul] at hu
  rw [pow_add, mul_comm]
  exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (h.trans hu)
    (Nat.pow_lt_pow_right (by decide) (by omega))) (by decide)

def low (P : ℤ[X]) (B k : ℕ) : ℤ := ∑ i ∈ range k, P.coeff i * (B:ℤ)^i

lemma low_bound {P : ℤ[X]} {B t : ℕ} (hB : 4 ≤ B)
    (h : ∀ i < t, 4 * (P.coeff i).natAbs < B) :
    ∀ k ≤ t, 2 * (low P B k).natAbs < B^k := by
  intro k hk
  induction k with
  | zero => simp [low]
  | succ k ih =>
    rw [low,sum_range_succ,←low]
    have h1 := Int.natAbs_add_le (low P B k) (P.coeff k * (B:ℤ)^k)
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h1
    have hm := Nat.mul_le_mul_right (B^k) (show 1+2*(P.coeff k).natAbs ≤ B by
      have := h k hk; omega)
    rw [add_mul,one_mul,mul_assoc,mul_comm B,← pow_succ] at hm
    have := ih (by omega)
    omega

lemma low_mod (P : ℤ[X]) (B k : ℕ) : eval (B:ℤ) P ≡ low P B k [ZMOD (B:ℤ)^k] := by
  have inc (j : ℕ) (hj : k ≤ j) : low P B j ≡ low P B k [ZMOD (B:ℤ)^k] := by
    induction j, hj using Nat.le_induction with
    | base => exact Int.ModEq.refl _
    | succ i hi ih =>
      rw [low,sum_range_succ,← low]
      have hx : P.coeff i * (B:ℤ)^i ≡ 0 [ZMOD (B:ℤ)^k] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _)
      simpa only [add_zero] using ih.add hx
  have he : eval (B:ℤ) P = low P B (P.natDegree+1+k) := by
    rw [eval_eq_sum_range,low,sum_range_add _ (P.natDegree+1) k]
    have hz : (∑ i ∈ range k, P.coeff (P.natDegree+1+i)*(B:ℤ)^(P.natDegree+1+i)) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
    rw [hz,add_zero]
  rw [he]
  exact inc _ (by omega)

def readDigit (v u B : ℕ) := ((v + 2^u/2) >>> u) &&& (B-1)
def magnitude (v u B : ℕ) :=
  let z := readDigit v u B
  min z (B-z)

lemma magnitude_ok {P : ℤ[X]} {w t k v : ℕ}
    (hB : 4 ≤ 2^w) (h : ∀ i < t, 4 * (P.coeff i).natAbs < 2^w)
    (hk : k < t) (he : (v:ℤ) ≡ eval (2^w:ℤ) P [ZMOD (2^w:ℤ)^t]) :
    magnitude v (w*k) (2^w) = (P.coeff k).natAbs := by
  let B : ℕ := 2^w
  let H : ℕ := B^k
  have hP : (v:ℤ) ≡ low P B (k+1) [ZMOD (B:ℤ)^(k+1)] := by
    refine Int.ModEq.trans ?_ (low_mod P B (k+1))
    apply Int.ModEq.of_dvd (pow_dvd_pow (B:ℤ) hk)
    simpa only [B,Nat.cast_pow,Nat.cast_ofNat]
  rw [low,sum_range_succ,←low,pow_succ] at hP
  have hQ : (v:ℤ) - (low P B k + P.coeff k * (H:ℤ)) ≡ 0 [ZMOD (H:ℤ)*(B:ℤ)] := by
    simp only [H,Nat.cast_pow]
    exact (Int.modEq_zero_iff_dvd.mpr (Int.modEq_iff_dvd.mp hP.symm))
  obtain ⟨q,hq⟩ := Int.modEq_zero_iff_dvd.mp hQ
  have hr : 2 * (low P B k).natAbs < H := low_bound hB h k hk.le
  have hd : (((v + H/2)/H:ℕ):ℤ) = P.coeff k + (B:ℤ)*q := by
    rw [Int.natCast_ediv, Nat.cast_add]
    have hp : 0 < (H:ℤ) := by omega
    refine ((Int.ediv_emod_unique (a := (v:ℤ) + ↑(H/2 : ℕ))
      (r := low P B k + ↑(H/2 : ℕ)) hp).mpr ⟨?_,by omega,by omega⟩).1
    linear_combination -hq
  have hz : (readDigit v (w*k) (2^w) : ℤ) = P.coeff k % (B:ℤ) := by
    rw [readDigit,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul,
      Int.natCast_emod,hd,Int.add_mul_emod_self_left]
  have ht := h k hk
  change _ < B at ht
  have hw : 4 ≤ B := hB
  unfold magnitude
  dsimp only
  by_cases hp : 0 ≤ P.coeff k
  · rw [Int.emod_eq_of_lt hp (by omega)] at hz
    omega
  · have hn : P.coeff k % (B:ℤ) = P.coeff k + B := by
      exact ((Int.ediv_emod_unique (a:=P.coeff k) (q:=-1) (r:=P.coeff k + B) (by omega : 0 < (B:ℤ))).mpr ⟨by ring,by omega,by omega⟩).2
    rw [hn] at hz
    omega
def mulPos (w mask : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => let v := mulPos w mask i
           (v + ((v*(i+1)) <<< w)) &&& mask
def mulNeg (w mask : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | i+1, z => let v := mulNeg w mask i z
              (((v*(i+1)) <<< w) - v) &&& mask

def positive (w mask j v : ℕ) := (v + ((v*(j+1)) <<< w)) &&& mask
def walk (w mask B p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, u, j, v =>
    magnitude v u B % p != 0 &&
      walk w mask B p n (u+w) (j+1) (positive w mask j v)
def testCore (s p i j t : ℕ) :=
  let a := (2*s+2)/p
  let w := 20*t+2
  let mask := 2^(w*t) - 1
  let v := mulNeg w mask a (mulPos w mask i)
  walk w mask (2^w) p (j-i) (w*(i+a-s)) i v

/- Keep the width literal across all the middle jumps to share the positive product. -/
def testInt (s p i j : ℕ) :=
  let a := (2*s+2)/p
  if a = 0 then testCore s p i j (j+a-s) else testCore s p i j 114

def Represents (w t a b v : ℕ) :=
  (v:ℤ) ≡ eval (2^w:ℤ) (rev a b) [ZMOD (2^w:ℤ)^t]

lemma chop (w t v : ℕ) :
    ((v &&& (2^(w*t)-1) : ℕ):ℤ) ≡ v [ZMOD (2^w:ℤ)^t] := by
  rw [Nat.and_two_pow_sub_one_eq_mod,Int.natCast_emod,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  exact Int.emod_emod _ _

lemma positive_rep {w t a b v : ℕ} (h : Represents w t a b v) :
    Represents w t a (b+1) (positive w (2^(w*t)-1) b v) := by
  refine (chop w t _).trans ?_
  rw [rev_right,Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,eval_mul,eval_add,eval_C,eval_mul,eval_X,eval_C]
  unfold Represents at h
  convert (h.mul_right (1+(2:ℤ)^w*((b:ℤ)+1))) using 1; ring

lemma pos_rep (w t b : ℕ) :
    Represents w t 0 b (mulPos w (2^(w*t)-1) b) := by
  induction b with
  | zero => simp [Represents, mulPos,rev]
  | succ n ih => exact positive_rep ih

lemma neg_rep (w t a b : ℕ) :
    Represents w t a b (mulNeg w (2^(w*t)-1) a (mulPos w (2^(w*t)-1) b)) := by
  induction a with
  | zero => exact pos_rep w t b
  | succ n ih =>
    unfold Represents at ih ⊢
    rw [mulNeg]
    refine (chop w t _).trans ?_
    rw [rev_left,Nat.shiftLeft_eq,Int.natCast_sub, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,eval_mul,eval_add,eval_C,eval_mul,eval_X,eval_C]
    · convert (ih.mul_right (-1+(2:ℤ)^w*((n:ℤ)+1))) using 1; ring
    · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
        (Nat.le_mul_of_pos_right _ (by positivity))

lemma walk_ok (w t p s a b v n : ℕ) (hw : w=20*t+2)
    (hs : s ≤ b+a) (ht : b+n+a-s ≤ t) (hn : b+n+a ≤ 1024)
    (hr : Represents w t a b v)
    (h : walk w (2^(w*t)-1) (2^w) p n (w*(b+a-s)) b v = true)
    (q : ℕ) (hl : b ≤ q) (hu : q < b+n) :
    ((rev a q).coeff (q+a-s)).natAbs % p ≠ 0 := by
  induction n generalizing b v with
  | zero => omega
  | succ n ih =>
    rw [walk,Bool.and_eq_true,bne_iff_ne] at h
    rcases eq_or_lt_of_le hl with rfl | hq
    · have hB : 4 ≤ 2^w := Nat.pow_le_pow_right (n:=2) (by decide) (show 2 ≤ w by omega)
      have hn' : a+b ≤ 1024 := by omega
      have hm := magnitude_ok (P:=rev a b) (t:=t) (k:=b+a-s) hB
        (by rw [hw]; exact small_coeff a b t · hn') (by omega) hr
      rw [hm] at h
      exact h.1
    · apply ih (b+1) _ (by omega) (by omega) (by omega) (positive_rep hr) _ hq (by omega)
      rw [show b+1+a-s=b+a-s+1 by omega,mul_add,mul_one]
      exact h.2

lemma unit_test (s p i j q : ℕ) [Fact p.Prime]
    (h1 : s ≤ i + (2*s+2)/p) (h2 : j + (2*s+2)/p ≤ 1024)
    (hb : (2*s+2)/p = 0 ∨ j+(2*s+2)/p ≤ s+114)
    (h3 : i ≤ q/p) (h4 : q/p < j) (h : testInt s p i j = true) :
    (full ℤ (2*s+2) q).coeff s ≠ 0 := by
  let a := (2*s+2)/p
  let t := if a = 0 then j+a-s else 114
  have hcore : testCore s p i j t = true := by
    change (if a = 0 then testCore s p i j (j+a-s) else testCore s p i j 114) = true at h
    unfold t
    split
    · rename_i ha; rw [if_pos ha] at h; exact h
    · rename_i ha; rw [if_neg ha] at h; exact h
  let w := 20*t+2
  have hr := walk_ok w t p s a i _ (j-i) rfl h1 (by unfold t a; split <;> omega)
    (by unfold a; omega) (neg_rep w t a i) hcore (q/p) h3 (by omega)
  rw [rev_formula,coeff_mul_C,coeff_reflect,revAt_le (by omega),
    show a + q/p - (q/p+a-s) = s by omega,Int.natAbs_mul,Int.natAbs_pow] at hr
  simp only [Int.natAbs_neg,Int.natAbs_one,one_pow,mul_one] at hr
  apply shrink p
  intro hz
  have he := congrArg (fun x : ZMod p => x^2) hz
  have hx (x : ℤ) : (x.natAbs:ZMod p)^2 = (x : ZMod p)^2 := by
    cases x <;> simp [Int.natAbs]
    ring
  rw [← hx,zero_pow (by decide)] at he
  exact hr (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp
    (eq_zero_of_pow_eq_zero he)))

/-- A coarse uniform endpoint for the given cutoff. -/
noncomputable def threshold (s : ℕ) :=
  2*s * max (max 3200 (2*(s+1)))
    (Nat.clog 2 ((∏ k ∈ Ico s (2*s),
      (∏ j ∈ range k, (X + C (j+1) : Polynomial ℕ)).coeff s)^3))

lemma threshold_bound (s : ℕ) (hs : s < 600) : threshold s ≤ 48000000*s := by
  let P (k : ℕ) := ∏ j ∈ range k, (X + C (j+1) : Polynomial ℕ)
  have hb (k : ℕ) (hk : k ≤ 1200) : eval 1 (P k) ≤ 2^(11*k) := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      have he : P (k+1) = P k * (X + C (k+1)) := prod_range_succ _ _
      rw [he,eval_mul,eval_add,eval_X,eval_C,mul_add 11 k,mul_one,pow_add]
      exact Nat.mul_le_mul (ih (by omega)) (by omega)
  have hc (k : ℕ) (hk : k < 1200) : (P k).coeff s ≤ 2^13200 := by
    apply le_trans _ ((hb k hk.le).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    by_cases h : s ≤ (P k).natDegree
    · rw [eval_eq_sum_range]
      simpa using (single_le_sum (f:=fun i => (P k).coeff i * (1:ℕ)^i)
        (fun i _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le h)))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Nat.zero_le _
  let N := ∏ k ∈ Ico s (2*s), (P k).coeff s
  have hN : N ≤ 2^(13200*s) := by
    calc
      _ ≤ ∏ _k ∈ Ico s (2*s), (2^13200:ℕ) := prod_le_prod' fun k hk =>
        hc k (by have := (mem_Ico.mp hk).2; omega)
      _ = _ := by rw [prod_const,Nat.card_Ico,show 2*s-s=s by omega,pow_mul]
  have hL : Nat.clog 2 (N^3) ≤ 13200*s*3 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact Nat.pow_le_pow_left hN 3
  change 2*s * max (max 3200 (2*(s+1))) (Nat.clog 2 (N^3)) ≤ _
  have := Nat.mul_le_mul_left (2*s) (show max (max 3200 (2*(s+1))) (Nat.clog 2 (N^3)) ≤ 24000000 by omega)
  omega

abbrev Jump := ℕ × ℕ × ℕ

def path (s g : ℕ) : ℕ → List Jump → Bool
  | f, [] => decide (g ≤ f)
  | f, (p,i,j)::l =>
    decide (i*p ≤ f ∧ s ≤ i+(2*s+2)/p ∧ j+(2*s+2)/p ≤ 1024 ∧
      ((2*s+2)/p = 0 ∨ j+(2*s+2)/p ≤ s+114)) &&
      testInt s p i j && path s g (j*p) l

lemma path_ok (s f g q : ℕ) (L : List Jump) (hp : ∀ x ∈ L, x.1.Prime) (h : path s g f L = true)
    (hl : f ≤ q) (hu : q < g) : (full ℤ (2*s+2) q).coeff s ≠ 0 := by
  induction L generalizing f with
  | nil => simp only [path,decide_eq_true_eq] at h; omega
  | cons x L ih =>
    obtain ⟨p,i,j⟩ := x
    have hpp : p.Prime := hp _ List.mem_cons_self
    have : Fact p.Prime := ⟨hpp⟩
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hf,h1,h2,hb⟩,ht⟩,hr⟩ := h
    by_cases hn : j*p ≤ q
    · exact ih (j*p) (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hr hn
    exact unit_test s p i j q h1 h2 hb ((Nat.le_div_iff_mul_le hpp.pos).mpr (hf.trans hl))
      ((Nat.div_lt_iff_lt_mul hpp.pos).mpr (lt_of_not_ge hn)) ht
def step (mask c z : Nat) : Nat :=
  let w := Nat.mul z (Nat.add 18889465931478580854784 c)
  Nat.add (Nat.land w mask) (Nat.land (Nat.shiftRight w 37) mask)
def mask : Nat → Nat
  | 0 => 0
  | d+1 => mask d * 18889465931478580854784 + 137438953471
def minus (m : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => step m (Nat.sub 616318177 (Nat.succ i)) (minus m i)
def skip (m : Nat) : Nat → Nat → Nat
  | 0, z => z
  | i+1, z => step m (Nat.succ i) (skip m i z)
noncomputable def scan (m shift : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun i recf j z =>
      let w := step m (Nat.sub j i) z
      Nat.ble 1 (Nat.mod (Nat.shiftRight w shift) 616318177) && recf j w)
noncomputable def row (d f : Nat) : Bool :=
  let m := mask d
  scan m (74*(d-1)) (f-2*d-2) (f-1) (skip m (2*d+1) (minus m (2*d)))

def cell (z i : ℕ) := (z >>> (74*i)) % (18889465931478580854784 : ℕ)

lemma cell_zero (z : ℕ) : cell z 0 = z % (18889465931478580854784 : ℕ) := by simp [cell]

lemma cell_succ (z i : ℕ) : cell z (i+1) = cell (z / (18889465931478580854784 : ℕ)) i := by
  unfold cell
  rw [show 74*(i+1) = 74+74*i by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow z 74]

lemma cell_mix (x c y i : ℕ)
    (h : ∀ j ≤ i, cell x j * c + cell y j < (18889465931478580854784 : ℕ)) :
    cell (x*c + y) i = cell x i*c + cell y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 (by omega)
    simp only [cell_zero] at *
    have e : (x*c + y)%(18889465931478580854784 : ℕ) = (x%(18889465931478580854784 : ℕ)*c + y%(18889465931478580854784 : ℕ))%(18889465931478580854784 : ℕ) := by
      rw [Nat.add_mod (x%(18889465931478580854784 : ℕ)*c), Nat.mod_mul_mod, Nat.mod_mod, ← Nat.add_mod]
    exact e.trans (Nat.mod_eq_of_lt h0)
  | succ i ih =>
    have h0 := h 0 (by omega)
    simp only [cell_zero] at h0
    have split : x*c+y = (x%(18889465931478580854784 : ℕ)*c + y%(18889465931478580854784 : ℕ)) + (18889465931478580854784 : ℕ) * (x/(18889465931478580854784 : ℕ)*c + y/(18889465931478580854784 : ℕ)) := by
      calc
        _ = (x%(18889465931478580854784 : ℕ)+(18889465931478580854784 : ℕ)*(x/(18889465931478580854784 : ℕ)))*c + (y%(18889465931478580854784 : ℕ)+(18889465931478580854784 : ℕ)*(y/(18889465931478580854784 : ℕ))) := by rw [Nat.mod_add_div, Nat.mod_add_div]
        _ = _ := by ring
    rw [cell_succ, split, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h0,
      zero_add, cell_succ, cell_succ]
    apply ih
    intro j hj
    rw [← cell_succ, ← cell_succ]
    exact h _ (by omega)

lemma mask_cell (d i : ℕ) (h : i < d) : cell (mask d) i = (137438953472 : ℕ)-1 := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    rw [mask, mul_comm, add_comm]
    cases i with
    | zero =>
      rw [cell_zero, Nat.add_mul_mod_self_left]
    | succ i =>
      rw [cell_succ, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by decide),
        zero_add]
      exact ih i (by omega)

lemma lo (w d i : ℕ) (h : i < d) :
    cell (w &&& mask d) i = cell w i % (137438953472 : ℕ) := by
  have hn : cell (w &&& mask d) i = cell w i &&& cell (mask d) i := by
    unfold cell
    rw [Nat.shiftRight_and_distrib]
    exact Nat.and_mod_two_pow (n := 74)
  rw [hn, mask_cell _ _ h]
  exact Nat.and_two_pow_sub_one_eq_mod _ 37

lemma hi (w d i : ℕ) (h : i < d) :
    cell ((w >>> 37) &&& mask d) i = cell w i / (137438953472 : ℕ) := by
  rw [lo _ _ _ h]
  unfold cell
  rw [← Nat.shiftRight_add, add_comm 37, Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow _ 37, Nat.mod_mod_of_dvd _ (by decide : (137438953472 : ℕ) ∣ (18889465931478580854784 : ℕ))]
  exact (Nat.mod_mul_right_div_self _ (137438953472 : ℕ) (137438953472 : ℕ)).symm

lemma fold_cell (w d i : ℕ) (h : i < d) :
    cell ((w &&& mask d) + ((w >>> 37) &&& mask d)) i = cell w i % (137438953472 : ℕ) + cell w i / (137438953472 : ℕ) := by
  have a := cell_mix (w &&& mask d) 1 ((w >>> 37) &&& mask d) i (by
    intro j hj
    rw [lo _ _ _ (by omega), hi _ _ _ (by omega)]
    have hw : cell w j < (18889465931478580854784 : ℕ) := Nat.mod_lt _ (by decide)
    omega)
  rwa [mul_one, mul_one, lo _ _ _ h, hi _ _ _ h] at a

def Packed (d z : ℕ) (P : Polynomial (ZMod 616318177)) : Prop :=
  ∀ i < d, cell z i < 2*(137438953472 : ℕ) ∧ (cell z i : (ZMod 616318177)) = P.coeff i

lemma shift_zero (z : ℕ) : cell (z * (18889465931478580854784 : ℕ)) 0 = 0 := by simp [cell_zero]
lemma shift_succ (z i : ℕ) : cell (z * (18889465931478580854784 : ℕ)) (i+1) = cell z i := by
  rw [cell_succ, Nat.mul_div_cancel _ (by decide)]

lemma extend {d z c : ℕ} {P : Polynomial (ZMod 616318177)} (hp : Packed d z P) (hc : c ≤ 616318177) :
    Packed d (step (mask d) c z) (P * (C (c : (ZMod 616318177)) + X)) := by
  intro i hi'
  let w := z * ((18889465931478580854784 : ℕ)+c)
  have hw : cell w i < (18889465931478580854784 : ℕ) := Nat.mod_lt _ (by decide)
  change cell ((w &&& mask d) + ((w >>> 37) &&& mask d)) i < _ ∧ _
  change _ ∧ ((cell ((w &&& mask d) + ((w >>> 37) &&& mask d)) i : ℕ) : ZMod 616318177) = _
  rw [fold_cell _ _ _ hi']
  constructor
  · omega
  · have foldZ : ((cell w i % (137438953472 : ℕ) + cell w i / (137438953472 : ℕ) : ℕ) : (ZMod 616318177)) = (cell w i : (ZMod 616318177)) := by
      have eq := congrArg (fun n : ℕ => (n : (ZMod 616318177))) (Nat.mod_add_div (cell w i) (137438953472 : ℕ))
      simp only [Nat.cast_add, Nat.cast_mul, show (↑(137438953472 : ℕ) : (ZMod 616318177)) = 1 by decide, one_mul] at eq
      exact_mod_cast eq
    change ((cell w i % (137438953472 : ℕ) + cell w i / (137438953472 : ℕ) : ℕ) : (ZMod 616318177)) = _
    rw [foldZ, show w = z*c + z*(18889465931478580854784 : ℕ) by dsimp [w]; ring, cell_mix, Nat.cast_add, Nat.cast_mul,
      (hp i hi').2, mul_add, coeff_add, coeff_mul_C]
    · cases i with
      | zero => rw [shift_zero, Nat.cast_zero, coeff_mul_X_zero]
      | succ i => rw [shift_succ, coeff_mul_X, (hp i (by omega)).2]
    · intro j hj
      have hx := (hp j (by omega)).1
      have hy : cell (z*(18889465931478580854784 : ℕ)) j < 2*(137438953472 : ℕ) := by
        cases j with
        | zero => rw [shift_zero]; decide
        | succ j => rw [shift_succ]; exact (hp j (by omega)).1
      have hz := Nat.mul_le_mul_left (cell z j) hc
      omega


lemma minus_ok (d n : ℕ) (hn : n ≤ 1200) :
    Packed d (minus (mask d) n) (factors (ZMod 616318177) (-1) n) := by
  induction n with
  | zero =>
    rw [minus,factors,range_zero,prod_empty]
    intro i _
    cases i with
    | zero => simp [cell_zero]
    | succ i =>
      rw [cell_succ,Nat.div_eq_of_lt (by decide : 1 < (18889465931478580854784:ℕ))]
      simp [cell, coeff_one]
  | succ n ih =>
    rw [minus,factors_succ]
    have hf := extend (c := 616318177-(n+1)) (ih (by omega)) (by omega)
    rw [Nat.cast_sub (by omega), ZMod.natCast_self,
      zero_sub, Nat.cast_add,Nat.cast_one, add_comm (C _)] at hf
    rw [neg_one_mul]
    exact hf

lemma plus_ok (d n z : ℕ) (hn : n ≤ 600000) (hp : Packed d z (factors (ZMod 616318177) (-1) (2*d))) :
    Packed d (skip (mask d) n z) (full (ZMod 616318177) (2*d) n) := by
  induction n with
  | zero => simpa only [skip,full,factors,range_zero,prod_empty,mul_one]
  | succ n ih =>
    have hf := extend (c:=n+1) (ih (by omega)) (by omega)
    rw [Nat.cast_add,Nat.cast_one, add_comm (C _)] at hf
    rw [skip,full,factors_succ,one_mul,←mul_assoc]
    exact hf

lemma mask_top (d : ℕ) : 2 * mask d < 2 ^ (74*d) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [mask, Nat.mul_succ 74 d, pow_add, show (2:ℕ)^74 = 18889465931478580854784 by decide]
    omega

lemma top_cell (d c z : ℕ) (hd : 0 < d) :
    cell (step (mask d) c z) (d-1) = step (mask d) c z >>> (74*(d-1)) := by
  apply Nat.mod_eq_of_lt
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity),
    show (18889465931478580854784 : ℕ) = 2^74 by decide, ← pow_add,
    show 74+74*(d-1) = 74*d by omega]
  refine lt_of_le_of_lt ?_ (mask_top d)
  rw [two_mul]
  exact Nat.add_le_add Nat.and_le_right Nat.and_le_right

lemma scan_step (m shift n j z : ℕ) :
    scan m shift (n+1) j z =
      (Nat.ble 1 (Nat.mod (Nat.shiftRight (step m (j-n) z) shift) 616318177) &&
        scan m shift n j (step m (j-n) z)) := rfl

lemma scan_ok (d n j z : ℕ) (hn : n+j ≤ 600000)
    (hp : Packed d z (full (ZMod 616318177) (2*d) j))
    (good : scan (mask d) (74*(d-1)) n (n+j) z = true)
    (hd : 0 < d) (q : ℕ) (h1 : j < q) (h2 : q ≤ n+j) :
    (full (ZMod 616318177) (2*d) q).coeff (d-1) ≠ 0 := by
  induction n generalizing j z with
  | zero => omega
  | succ n ih =>
    rw [scan_step, Bool.and_eq_true, show n+1+j-n = j+1 by omega, show n+1+j = n+(j+1) by omega] at good
    have next : Packed d (step (mask d) (j+1) z) (full (ZMod 616318177) (2*d) (j+1)) := by
      have hf := extend (c := j+1) hp (by omega)
      rw [Nat.cast_add,Nat.cast_one, add_comm (C _)] at hf
      rw [full,factors_succ,one_mul,←mul_assoc]
      exact hf
    rcases eq_or_lt_of_le (show j+1 ≤ q from h1) with eq | lt
    · subst q
      rw [← (next (d-1) (by omega)).2, Ne, ZMod.natCast_eq_zero_iff, top_cell _ _ _ hd]
      have ht := good.1
      intro hdvd
      have hzero : Nat.mod (Nat.shiftRight (step (mask d) (j+1) z) (74*(d-1))) 616318177 = 0 :=
        Nat.mod_eq_zero_of_dvd hdvd
      rw [hzero] at ht
      contradiction
    · exact ih (j+1) _ (by omega) next good.2 lt (by omega)

lemma direct_ok {d f q : ℕ} (h : row d f = true) (hd : d ≤ 600) (hd' : 10 ≤ d)
    (hf : f ≤ 600000) (hq : 2*d+2 ≤ q) (hq' : q < f) :
    (full ℤ (2*d) q).coeff (d-1) ≠ 0 := by
  intro he
  unfold row at h
  rw [show f-1 = f-2*d-2+(2*d+1) by omega] at h
  apply scan_ok d (f-2*d-2) (2*d+1) _ (by omega)
    (plus_ok d _ _ (by omega) (minus_ok d _ (by omega))) h (by omega) q (by omega) (by omega)
  rw [←full_cast,coeff_map,he,map_zero]

/-- Prime pool, ten-bit index, twenty-six bits per prime. -/
def primeAt (i : ℕ) : ℕ :=
  (0x44000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011000004400001100000440000110000044000011b9104aed5bd5db1e0956b98ec5aaf85169e7875a454bb6846f6b9df324e6b692197d0f86535b9b91ebbfe3c3d1f8c412c626048186cee7e10a8d98192c9dfc21797c8ab65e8663b77b4a15d56ed7730e975c334216e96cedb1aec76a4b73da0d793662ac7590a79b62331bd8118bb5e62e7572245b5ab894d63c4c35732b9d55f41353cfe3548acb7508eb8d3be9654d6de552fa4ed4a6c27d23da5347885151884ed44c13450da04f4215b750327f13f84c34f917b33d0d50cef6b693aae654e61f55386705cdd2f9736364fcd498a9341b604cc5743321559cc4679f302366cbcc7112e44d64b572572c78e04ae66892abec3ca7a0cd2915d74a11e6b277d69c9adcbd25f4d1494d91d247b7948f114f2310c948982e321b4254842bc1206513c7f09df1f230ac7a1af91ded834755d251cc3f6c70ce471ba60246c6cdf1a9324c6836d7198aedc642ad3188cfe46046f31798e8c5c89c116ae4ec58f1b115cccec557d8514f4184522bab1423c644efab7135b84c4be95f129b12c48f6a311e20bc46211911303e44367bf108557c40c9a90fe11843e45570f432a43bda370eab6d43987290e1998c374b310d8d6843525850d06acc3315250c852a431193f0c08b1c2f311f0b910dc2d5bf70b1e0ec2b99030aaf86c29e7690a4542c2846c909df23426b657097cff4253579091eaac23c37708c3fcc225feb086cd64210a2b08191041fc19307c88a41e85df077b2a41d56670730c4c1c32a106e942c1b1a4106a489c1a0cbd06627c41909af0622fe41810b105e5f5c17216905ab524163b730572f0c155e5b053cc5c1489e50508b1c13bdab04d69d412f94f04a6824123ca10478424118739044bce410d8f7042118c10316b03f805c0f906703d090c0ef59903aa9fc0e60dd03862840dd1cd036317c0d484f034166c0cc43103210440c453d0301e440bcb2b02e3fdc0b55eb02c73f40ae52d02ab9840a78bb0290ffc0a107102777b409ac61025ef44094c2102475c408efab0230b340896d1021ae8c0841490205f5407ef3501f1d5c07a04501de79c07545d01cbe3c070b7701ba05406c56501a8d740681f701984f406412d01887140602e901792f405c725016a86c058da5015c70c05565b014ee440521350141dcc04ee1d013555c04bd130129524048df3011dc4c0460990112a6c0435110107fcc040b3d00fdbbc03e30900f3de403bc4d00ea5fc03971900e141c03735d00d882c0350f500d012c032ff900c7fdc03104300c037c02f1cb00b8c0c02d47b00b18d402b84700aaa74029d3500a404402832d009d9fc026a1300977bc02520d009197c023af1008bedc0224bd00867ec020f69008142401fadd007c39c01e71b007762c01d4290072be401c1db006e41401b0590069f5c019f850065d7c018f610061e34017fcb005e10c0170d5005a65c01627d0056e240154b70053824014779005041c013ab7004d20c012e77004a2240122b300473fc0117670044794010c870041cfc010213003f3ec00f7ff003cc6400ee4f003a68400e50700381ec00dc0d0035ec400d3750033d3400cb350031cc400c347002fd7400bb9d002dfbc00b449002c2fc00ad3f002a68c00a6490028c04009fc7002728c0099910025a3c00939500242bc008dd90022c34008851002168c0082f90020194007dcb001ed3c0078d3001d9a4007415001c72c006f8f001b574006b39001a45c00670300193e40062ff001843c005f2700174f4005b6700166240057c5001582c0054530014aac00510b0013dd4004de10013154004ad500125540047e100119e40045050010e9400424300103dc003fad000f95c003d0d000ef5c003aa9000e60c00385f000dcfc003611000d3fc0033f1000cbb40031ed000c3bc002ff5000bc14002e01000b41c002c23000acfc002a65000a63c0028bb0009f8c00271700098d4002573000926c0023dd0008c9c00226300086bc0020fb0008144001faf0007c34001e71000775c001d35000728c001c130006dfc001af300069a40019db00065440018d100061540017d50005d740016db00059a40015f700055f4001505000523400141b0004ebc0013430004b7c00127900048740011c300045640010fd00042940010510003fec000fa10003d4c000f070003ac4000e570003824000dbd00035e4000d2b000338c000c9d000316c000c070002f2c000b8d0002d44000b110002b64000a9f000299c000a3100027f40009c7000262400095900024ac0008f9000232c00089b00021a400083f00020540007eb0001f0c00079d0001dcc00074b0001c9c0006fd0001bec0006f70001bc40006df0001b640006d30001b340006c50001aec0006b90001ab40006a30001a8400069d0001a1400068300019fc000679000199400065b00019540006530001934000649000191c00064100018f400062f00018ac000623000187c000617000184400060d000181c0005fb00017cc0005e7000176c0005d500017440005cf000172c0005c900016fc0005b300016b40005ab000169c00059f0001664000595000164c00058f0001604000577000159400055d000155c00055100014bc000529000149c00051b000145c000515000144400050b000142400050300013fc0004fd00013ac0004e100013540004cf00013340004c700013040004bd00012c40004a9000128c00049d000124c00048b000120400047f00011a40004630001174000455000113c000449000111400044300010fc00042d000109c000425000106c000419000103c000409000101c0003fd0000fec0003f50000fc40003e50000f7c0003d70000f440003cb0000f1c0003b90000ecc0003ad0000ea40003a10000e5c00038f0000e2c0003770000dcc0003710000db400035f0000d6c0003590000d540003470000cf400033b0000cdc0003350000cac0003290000c740003130000c140003010000be40002f50000bbc0002e70000b8c0002dd0000b5c0002cf0000b140002bd0000acc0002ab0000a940002a10000a540002930000a340002870000a0c00028100009dc00026b00009a4000265000097c000259000095c000251000092c00024100008ec00023900008cc00022d000088c00021d000082c00020900007f40001f700007cc0001eb000079c0001df000074c0001cf00007340001c900007040001bb00006dc0001b100006bc0001a5000068c000199000064400018d000061400017f00005ec00017500005bc000167000058400015d000056c000151000052c00013d00004e400013700004cc000125000046c000119000045400010f000043400010700004040000fb00003c40000ef00003a40000e5000038c0000df000034c0000c700003140000c100002fc0000b500002cc0000ad000029c0000a30000274000097000025400008b000022400008300001fc00007100001b400006b000019c0000650000184000059000014c00004f0000124000047000010c00003d00000ec00003500000bc00002b00000a4000025000007c00001d000005c000013000004400000d >>> (26*i)) % 67108864
-- As in @scsa007316's A113890 ECPP file, test one gcd against a
-- common multiple. Verify divisibility by each integer used in the test.
private def little : ℕ := 0x21cbd710f2f61e6cb5e94b0cb549b40c0
private def bank : ℕ := 0xa47399bf58fbbfc6382ca154e3e3eee980075329e4b4647cbbb2906f5273dd22e34dbcf952adcd377cf6ee618d93ab532dc1f8b5be644c0320a2ec41d96df45cc8ceb4a8810135dedc4601d148d01685d7c055abca61f8c81080d84417d90866fe4269daf531942e0a74b4a73c4ce25e9f9cf73efe9d9b4f8b519f3cf620b1de35b3faec37acd35b02e9e0281fec50e6cca6b8ada0feba8c4a9a0e0f0273a7b489c914ceb76c5830136fcf384b203e982987ae8059c951638d026e51fe5d4073538b8a01d896cbae00733e95435d631428c107419038c19bda607ce5350dd42e81f8be07674d0cc95fd6dc2a29502f3d43a9b12583dbb8a4af08623e701e37d36a8292cc79adfeba47d09d20d39823c86f1f2c018247249d54e30aece9f7775644e928e71489914f4c145a0c771ce77cd60ae48ccb0b941d9448a133879279e6ce3152196c0ac241f14f2bef5bce4c4be60811ca47535c937acdca28857518dad1294704f4a2bce5d6ca5e8dce9e1f4ff8c8964e3648b64c4af4d865529ad7556492d27c898dec9c73f4377ce9d1229e169ab2c3f63abbfca53e82845bb1618149d069c209f1de20e8f0e2bf94c93aa8e53f7fb85350018669ca151559e4805cc32e1bb0afa2f5b97223018ff5009849d3034a3d87a09a9738b326a2f3fa3b2817c7297d38cfbad47516f3ec81b71c327d7841c5a322fd3b9770cb33a962b68b1219a04095c510bec2737a5098ec00c54ed89c7d11a81d54e3b7730ec6fd87a24005762fd15b72b8de09daf77cc40538211a3bca641b31f1a97b24971eb2968ed1b3a576d1fd8d8a0572677833019d4d59450c060be6f16be3c57258e9c8e0df3abbdb6e63c5c22047548bc87f097d529da141864e2331681d0a9982d0c16f204c8688c18817ec462416a94a53efe4e8496614dcc55e6eedd4eb528ee65df761f82a479780cd0b767c600f103f80c091ce761d76e9097072a0c4a58b8ff318ed14115cdd695969455de6b103238c955bf37df6d777c7138ce3a1e3d098e71401469c456f9d0b43041f53adf68376898845b7482f5aedc333adc02a451652b9d0fb4fe38bc8913ca3e3abafae45a00eb44e6cab36305435bdd8e6b2ba27ed4cb312d0e892a901a84b6ea9499a3a9b170fe67a49090013abf2419b612b32411939438a915edb60fd73bd72075491486aea39b7e028f68b58afda7e487f6a49feb56d188dde71353221a7a00a6b58616ec4cb54cf1b3214ceada035a575a42b39d4557efdfe4178e5d80862edbec115f3f7d617564db0b16559f700aeffdb6ac65e634a4f17a24f5b05ee55702a77134b19001ae065e1a4cc5b3d70c60abaef17a852ce31731e1d52477b4203bdfafff7d2727cf26f34bcef7deeb26e021c0dd3765478c07c4309a7cc53c9c1c2ce6258e0de96fa1d79a707c9d5fe6b3cb4ee65184aaa4cb780adb7cbf076ccd32e26a2ec328e97ba8f249282e8872d43fe4042ecb97b18b204de9be59d2fabd5071b0975f0b48764b73b4a7553daa89e668822c6dbe4c0da93429d903de70e7fde4667791ef6d888fbc9507c6ec2706ada376406482d9eb2ffbdb25d3495afc4e0befb5501ce2106a44d4fc55af6015236ddf97ebf365c069b8dec7db73f70cdda33fb440f6c3afe29a01996b24aebe456d055094da9b4fcb60aa33a7602abcb2857fd8505c87b93293a1e3749ab8c6adea2c20827180cdaab4bfbdcd13099f742dbc5a444ee0cb6085a89d1cf8a778f05b82c83b44b6e078b44b9793e8dd9bfd75514705989000

set_option maxRecDepth 26000 in
set_option maxHeartbeats 2500000 in
private lemma little_ok :
    ((List.range 90).all fun i => Nat.beq (little%(i+1)) 0) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 58000000 in
private lemma bank_ok :
    ((List.range 7000).all fun i => Nat.beq (bank%(i+1)) 0) = true := by decide +kernel

private def sizeTest (n c m : ℕ) : Bool :=
  decide (1<n ∧ n ≤ c*c) && Nat.beq (n.gcd m) 1

private lemma size_ok {n c m : ℕ}
    (cover : ((List.range c).all fun i => Nat.beq (m%(i+1)) 0) = true)
    (accepted : sizeTest n c m = true) : n.Prime := by
  rw [sizeTest,Bool.and_eq_true,decide_eq_true_eq] at accepted
  obtain ⟨⟨pos,hi⟩,ok⟩ := accepted
  by_contra composite
  have b := Nat.minFac_sq_le_self (by omega : 0<n) composite
  have l : n.minFac ≤ c := by nlinarith
  have f := Nat.minFac_prime (by omega : n≠1)
  have fp := f.pos
  have good := List.all_eq_true.mp cover (n.minFac-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel f.pos] at good
  have one := Nat.dvd_gcd (Nat.minFac_dvd n)
    (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true good))
  rw [Nat.eq_of_beq_eq_true ok] at one
  exact f.not_dvd_one one

private def quick (n : ℕ) : Bool :=
  if n ≤ 90 then decide n.Prime else if n ≤ 8100 then sizeTest n 90 little
  else sizeTest n 7000 bank

private lemma quick_ok {n : ℕ} (h : quick n = true) : n.Prime := by
  unfold quick at h
  split at h
  · exact of_decide_eq_true h
  split at h
  · exact size_ok little_ok h
  · exact size_ok bank_ok h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 30000 in
lemma primes_ok : ∀ i : Fin 1024, quick (primeAt i) = true := by decide +kernel

lemma pool : ∀ i : Fin 1024, (primeAt i).Prime := fun i => quick_ok (primes_ok i)

def psOf : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,z => primeAt (z%1024) :: psOf n (z >>> 10)

lemma psOf_prime (n z : ℕ) : ∀ p ∈ psOf n z, p.Prime := by
  induction n generalizing z with
  | zero => simp [psOf]
  | succ n ih =>
    intro x hx
    rw [psOf,List.mem_cons] at hx
    rcases hx with rfl|h
    · exact pool ⟨z%1024,Nat.mod_lt _ (by decide)⟩
    exact ih _ _ h

def unpack : ℕ → ℕ → List Jump
  | 0,_ => []
  | n+1,z =>
    (primeAt (z%1024),(z >>> 10)%1024,(z >>> 20)%1024) :: unpack n (z >>> 30)

lemma primes (n z : ℕ) : ∀ x ∈ unpack n z, x.1.Prime := by
  induction n generalizing z with
  | zero => simp [unpack]
  | succ n ih =>
    intro x hx
    rw [unpack,List.mem_cons] at hx
    rcases hx with rfl|h
    · exact pool ⟨z%1024,Nat.mod_lt _ (by decide)⟩
    exact ih _ _ h

def Good (s : ℕ) := ∀ q : ℕ, 2*(s+1)+2 ≤ q → q < threshold s →
    (full ℤ (2*(s+1)) q).coeff s ≠ 0


def Cover (s f g : ℕ) := ∀ q : ℕ, f ≤ q → q < g → (full ℤ (2*s+2) q).coeff s ≠ 0

/- For p > 2s+2 there are no negative factors after scaling. All jumps
   can use the same positive product through b = s and the same t
   consecutive diagonal coefficients. Verify their simultaneous nonvanishing
   by one gcd with the product of the primes in the chain. -/

def diagonalProduct (w mask B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | n+1, u, j, v =>
    magnitude v u B * diagonalProduct w mask B n (u+w) (j+1) (positive w mask j v)

def tailProduct (s t : ℕ) : ℕ :=
  let w := 20*t+2
  let mask := 2^(w*t)-1
  diagonalProduct w mask (2^w) t 0 s (mulPos w mask s)

lemma diagonalProduct_walk (w mask B p n u j v : ℕ)
    (h : ¬ p ∣ diagonalProduct w mask B n u j v) :
    walk w mask B p n u j v = true := by
  induction n generalizing u j v with
  | zero => rfl
  | succ n ih =>
    rw [walk, Bool.and_eq_true, bne_iff_ne]
    rw [diagonalProduct] at h
    exact ⟨fun e => h (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero e) _),
      ih _ _ _ (fun d => h (dvd_mul_of_dvd_right d _))⟩

lemma tailProduct_test (s t p : ℕ) (hb : 2*s+2 < p) (h : ¬ p ∣ tailProduct s t) :
    testInt s p s (s+t) = true := by
  simp only [testInt, testCore, Nat.div_eq_of_lt hb, if_true, Nat.add_zero, Nat.add_sub_cancel_left,
    Nat.sub_self, Nat.mul_zero, mulNeg]
  exact diagonalProduct_walk _ _ _ _ _ _ _ _ h

def tailPath (s t g : ℕ) : ℕ → List ℕ → Bool
  | f, [] => decide (g ≤ f)
  | f, p::ps =>
    decide (2*s+2 < p ∧ s*p ≤ f) && tailPath s t g ((s+t)*p) ps

def tailCheck (s t f g : ℕ) (ps : List ℕ) : Bool :=
  decide (s+t ≤ 1024) && Nat.beq (Nat.gcd (tailProduct s t) ps.prod) 1 &&
    tailPath s t g f ps

lemma tail_ok {s t f g : ℕ} {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime)
    (h : tailCheck s t f g ps = true) : Cover s f g := by
  simp only [tailCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ht, hg⟩, hc⟩ := h
  have hunit : ∀ p ∈ ps, ¬ p ∣ tailProduct s t := by
    intro p hm hd
    have h1 := Nat.dvd_gcd hd (List.dvd_prod hm)
    rw [Nat.eq_of_beq_eq_true hg] at h1
    exact (hp _ hm).not_dvd_one h1
  clear hg
  intro q hl hu
  induction ps generalizing f with
  | nil => simp only [tailPath, decide_eq_true_eq] at hc; omega
  | cons p ps ih =>
    rw [tailPath, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hb, hf⟩, hnext⟩ := hc
    by_cases hn : (s+t)*p ≤ q
    · exact ih (fun r hr => hp _ (List.mem_cons_of_mem _ hr)) hnext
        (fun r hr => hunit _ (List.mem_cons_of_mem _ hr)) hn
    have hpr := hp p List.mem_cons_self
    let : Fact p.Prime := ⟨hpr⟩
    exact unit_test s p s (s+t) q (Nat.le_add_right _ _) (by rw [Nat.div_eq_of_lt hb]; omega)
      (.inl (Nat.div_eq_of_lt hb))
      ((Nat.le_div_iff_mul_le hpr.pos).mpr (hf.trans hl))
      ((Nat.div_lt_iff_lt_mul hpr.pos).mpr (lt_of_not_ge hn))
      (tailProduct_test s t p hb (hunit p List.mem_cons_self))

lemma piece (s f g n z : ℕ) (h : path s g f (unpack n z) = true) : Cover s f g :=
  fun q => path_ok s f g q _ (primes n z) h

lemma chain {s f g k : ℕ} (a : Cover s f g) (b : Cover s g k) : Cover s f k := by
  intro q hl hu
  exact (lt_or_ge q g).elim (a q hl) (fun h => b q h hu)

lemma certify (s f : ℕ) (hc : (decide (9 ≤ s ∧ s < 600 ∧ f ≤ 600000) && row (s+1) f) = true)
    (ht : Cover s f (48000000*s)) : Good s := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hl,hu,hf⟩,hd⟩ := hc
  intro q hq1 hq2
  rcases lt_or_ge q f with hq|hq
  · exact direct_ok hd (by omega) (by omega) hf hq1 hq
  rw [show 2*(s+1)=2*s+2 by omega]
  exact ht q hq (hq2.trans_le (threshold_bound _ hu))

def Band (i j : ℕ) : Prop := ∀ s : ℕ, i ≤ s → s < j → Good s

lemma mergeBand {i j k : ℕ} (a : Band i j) (b : Band j k) : Band i k := by
  intro s hlo hhi
  exact (lt_or_ge s j).elim (a s hlo) (fun h => b s h hhi)


/- Bound peak memory on hosts with many elaboration workers by checking
   consecutive rows sequentially inside each of five interval proofs. -/

set_option maxRecDepth 150000 in
set_option maxHeartbeats 1600000000 in
private theorem block300 : Band 300 360 := by
  have r300 : Good 300 :=
    certify 300 17523 (by decide +kernel)
      (chain (piece 300 17523 182100 17 0x19c4ac505a52b10d984a8335f12a0a5604a4235fd28071444a01953527061584a8136317603d815b00e58d3a03d434900e4d9240354c4c80b6057c0252f4a40b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 101 0x307c06fbbd6efba6e3b76d7b46cbb16bfae6b3ab6a7a869ba568fa26839f6779c66b9965f96653936479063b8d62f8a623876178460b815ff7e5f37b5e7785dc759d0729c46f9b96d1af6a9a567d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d023a8d4300af2749020c771ac69) (by decide +kernel)))
  have r301 : Good 301 :=
    certify 301 37719 (by decide +kernel)
      (chain (piece 301 37719 182707 7 0x19d4b0505ad2c10d974ac346052b0a5614a8236193306d4c4a419 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 104 0xc1f01beef5bbee9b8eddb5ed1b2ec5afeb9aceada9ea1a6e95a3e89a0e7d9de719ae6597e5994e4d91e428f2378ca2c89e228761884e0e826037f9f97d1ef7a9e5781db759d1731c7709bd6e1b36b9a96919f669956418b619815f1775c96d5a163579595514f529455013b4d9314b1274891d4611340cea350c02bc9d23c821d869) (by decide +kernel)))
  have r302 : Good 302 :=
    certify 302 37846 (by decide +kernel)
      (chain (piece 302 37846 183314 7 0x19e4b4505b12d10d9b4b0335fd2c0a55e4ac246312a06d424a819 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d2247519451083b4d6308af2748f208771ac69) (by decide +kernel)))
  have r303 : Good 303 :=
    certify 303 20636 (by decide +kernel)
      (chain (piece 303 20636 185739 13 0x1974b8525b52e1159e4b4356312d0a55f4b02461d2b071484ac195e129051524a4124fd28045514b40f5d56d02d424d00d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e569555414b519414f1374c92d4a12347919451083b4d6308af27490208771ac6a) (by decide +kernel)))
  have r304 : Good 304 :=
    certify 304 17818 (by decide +kernel)
      (chain (piece 304 17818 186352 16 0x6812f1456d4bc446652e0d58d4b8295852d0918e4b01b5112c0657a4d81450d2a04d454a81250129045524a00f50d270354f4c80b4a126031304b80b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d033a8d4300af27490208771ac6a) (by decide +kernel)))
  have r305 : Good 305 :=
    certify 305 14964 (by decide +kernel)
      (chain (piece 305 14964 186965 18 0x685301456e4c0446692f0d5794bc2a5892e095844bc1d5912d0657b4ac144e12b04d995bc0e6156a035344a810531290395a4c40c4f12702d955dc086297301d6257008 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed384cd2e4a52447d1a4550d3d0d931cb628c952187b1c06a) (by decide +kernel)))
  have batch300 : Band 300 306 := by
    intro s hl hu
    interval_cases s
    · exact r300
    · exact r301
    · exact r302
    · exact r303
    · exact r304
    · exact r305
  have r306 : Good 306 :=
    certify 306 18054 (by decide +kernel)
      (chain (piece 306 18054 188802 15 0x19a4c4535cd31115a24c035641300a5634bc245c5310755b4b81a62136051434b01351d2c049424ac1165d6e0317b5880b55d3c031474c80b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed374c92d4a12347919451093b8d730cb227c91210781b46b) (by decide +kernel)))
  have r307 : Good 307 :=
    certify 307 17523 (by decide +kernel)
      (chain (piece 307 17523 189419 15 0x19f4c8525c532115a34c435645310a5644c0246492f06d474bc195f564051734b413671710393c4b0115592d03d364ac0e57537031424a40b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d033a8d4300af278912147a1b86b) (by decide +kernel)))
  have r308 : Good 308 :=
    certify 308 18178 (by decide +kernel)
      (chain (piece 308 18178 190652 16 0x68933149734cc45671320dd854c82a59931095874c01d569300698b4d81450d2e04d9d5c80e4f52d0459a5d00c6056402d594f00c51d3502d2b4a80c (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d043acd4300af27891210781b46c) (by decide +kernel)))
  have r309 : Good 309 :=
    certify 309 17641 (by decide +kernel)
      (chain (piece 309 17641 194979 15 0x1a64d0545e534115a04cc36665330a5664c8246554a06d644c4196012f051584c812601730393e4d8115852d03d364b40e4fd2c035554ac0b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 111 0x307c0afdbe2f3bbae9b92dfb6ad5b42cbb1ac1af2b7acaadaa2a3a7a99a528fa2a85a027b9da719b26798a5d9625393a499123f8ea358c22b89a218721784a0d822037f9f97d1ef7a9e5781db759d1731c7709bd6e1b36b9a96919f669956418b619815f1775c96d5a163579595514f529455013b4d9314b1274891d46113410eb350c12bc9f244841e06d) (by decide +kernel)))
  have r310 : Good 310 :=
    certify 310 18054 (by decide +kernel)
      (chain (piece 310 18054 195610 16 0x69d381517a4d446699340d99b4d029555330958a4c81d5a136065865bc1452531061644c013681740393f4c8115712e03d765980b56d3c031474c80b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d043acd4300af27891210791b86d) (by decide +kernel)))
  have r311 : Good 311 :=
    certify 311 27056 (by decide +kernel)
      (chain (piece 311 27056 196241 10 0x6a136151774d846691350dd894d42a5a5340958b4cc1d5a533065834d0145053104d4d4c012 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d053acd4300af27891210791b86d) (by decide +kernel)))
  have batch306 : Band 306 312 := by
    intro s hl hu
    interval_cases s
    · exact r306
    · exact r307
    · exact r308
    · exact r309
    · exact r310
    · exact r311
  have r312 : Good 312 :=
    certify 312 18054 (by decide +kernel)
      (chain (piece 312 18054 196872 17 0x1a64dc555f137119a54d837629360a96a4d42561d590797d4d01b50d3406988540155953204d976200f65176039404c41167d6a031384c00e5893c031474c80b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d053b0d5308b027c91210791b86d) (by decide +kernel)))
  have r313 : Good 313 :=
    certify 313 17877 (by decide +kernel)
      (chain (piece 313 17877 197503 20 0x69d381557d4e04669d370dd8b4dc2a5b1360958e5601d5dd3506d4e4d41961533051404cc136617903d845dc0e505320457c5c80d65d79031865b40b5893e031495180b4f12f0313a4bc0b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d053b4d7314b4284942147a1bc6d) (by decide +kernel)))
  have r314 : Good 314 :=
    certify 314 18231 (by decide +kernel)
      (chain (piece 314 18231 198134 17 0x1a94e4555e13911da04e038669380a96d4dc2563d360756c4d8195fd3c055504d01354133049815e00e509330455e4c80f5ed6a02d3f4c40d53d3c031474d40b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d053b0d5308b027c92210791b86d) (by decide +kernel)))
  have r315 : Good 315 :=
    certify 315 20435 (by decide +kernel)
      (chain (piece 315 20435 201915 16 0x6993a159834e847685390e1954e42b5d138095904dc1d5b537065804d4155253504d514d01260d79039434d01157d4c03d564cc0e671980296353c0c (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 111 0x307c0afdbe2f3bbae9b92dfb6ad5b42cbb1ac1af2b7acaadaa2a3a7a99a528fa2a85a027b9da719b26798a5d9625393a499123f8ea358c22b89a218721784a0d822037f9f97d1ef7a9e5781db759d1731c7709bd6e1b36b9a96919f669956418b619815f1775c96d5a163579595514f529455013b4d9314b1274891d46113414ec354c22c49f244841e46e) (by decide +kernel)))
  have r316 : Good 316 :=
    certify 316 18054 (by decide +kernel)
      (chain (piece 316 18054 202556 14 0x69d3b1597d4ec486613a0e5a94e82b5d939095924e01d5bd38065894d81450d3604d7d4d01055d34039735b00b5853c031474c80b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d053b0d5308b1280922107a1bc6e) (by decide +kernel)))
  have r317 : Good 317 :=
    certify 317 18585 (by decide +kernel)
      (chain (piece 317 18585 203197 15 0x1a94f0565f93c121ad4ec386793b0a9704e82564d39075654e41a63d3a0554e4dc135f945041605140f53d3c0397d5b40b589330313e4ec0b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d053b0d630cb3284942147a1bc6e) (by decide +kernel)))
  have batch312 : Band 312 318 := by
    intro s hl hu
    interval_cases s
    · exact r312
    · exact r313
    · exact r314
    · exact r315
    · exact r316
    · exact r317
  have r318 : Good 318 :=
    certify 318 22010 (by decide +kernel)
      (chain (piece 318 22010 203838 14 0x6a93d1597f4f4486693c0e5ac4f02b5e13b095804e81f5e53a069904f0155413804d8053c104fd37045474d810649700313d4d80e (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d053b0d630cb3284942147a1bc6e) (by decide +kernel)))
  have r319 : Good 319 :=
    certify 319 16271 (by decide +kernel)
      (chain (piece 319 16271 204479 19 0x1ab4f8566013e1219c4f4396a53d0b1714f0276353f07d7f50c1a5393a0658b4e4145193904d564e01258145041604dc0f6056f02d9959c0a50d3502d5852c0a6618b021414cc0a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d053b0d630cb42889521c7b1c46e) (by decide +kernel)))
  have r320 : Good 320 :=
    certify 320 17967 (by decide +kernel)
      (chain (piece 320 17967 205760 19 0x1ae4fc566053f121984f83a6a53e0b5754f4286a145075724f01a6493c055434e81451d3a04da26000f58d4c041885e40d67d82031905c00b669800294e4f00c51d3902d5d54c0a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d23479194510a3c4d9320b829c982307f1d06f) (by decide +kernel)))
  have r321 : Good 321 :=
    certify 321 20740 (by decide +kernel)
      (chain (piece 321 20740 207687 18 0x6c94015983500486653f0e9a05142e5c53e0a5604f8256613d075695281a6553b0595c4ec135613a04962514105813903d845d00b67d9d029735c40b66d88029555500c (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 111 0x307c0afdbe2f3bbae9b92dfb6ad5b42cbb1ac1af2b7acaadaa2a3a7a99a528fa2a85a027b9da719b26798a5d9625393a499123f8ea358c22b89a218721784a0d822037f9f97d1ef7a9e5781db759d1731c7709bd6e1b36b9a96919f669956418b619815f1775c96d5a163579595514f529455013b4d9314b1274891d46113414ec358c32cca1250851e870) (by decide +kernel)))
  have r322 : Good 322 :=
    certify 322 21830 (by decide +kernel)
      (chain (piece 322 21830 210266 13 0x1b05045762941121a0500396c5400ad794fc266254107d814f81a6553c055504f0135653b049634e8105513a03d855c80b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 111 0x307c0afdbe2f3bbae9b92dfb6ad5b42cbb1ac1af2b7acaadaa2a3a7a99a528fa2a85a027b9da719b26798a5d9625393a499123f8ea358c22b89a218721784a0d822037f9f97d1ef7a9e5781db759d1731c7709bd6e1b36b9a96919f669956418b619815f1775c96d5a163579595514f529455013b4d9314b1274891d46113414ec358c32cca1250851ec71) (by decide +kernel)))
  have r323 : Good 323 :=
    certify 323 21889 (by decide +kernel)
      (chain (piece 323 21889 210919 15 0x1b25085762d42121a1504396cd410ad7a5002667d3f0756b4fc1a6bd9d04d855701558d3d0514b4f4135693c04964514105813b03d865cc0b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 111 0x307c0afdbe2f3bbae9b92dfb6ad5b42cbb1ac1af2b7acaadaa2a3a7a99a528fa2a85a027b9da719b26798a5d9625393a499123f8ea358c22b89a218721784a0d822037f9f97d1ef7a9e5781db759d1731c7709bd6e1b36b9a96919f669956418b619815f1775c96d5a163579595514f529455013b4d9314b1274891d46113414ec358c32cca1250851e871) (by decide +kernel)))
  have batch318 : Band 318 324 := by
    intro s hl hu
    interval_cases s
    · exact r318
    · exact r319
    · exact r320
    · exact r321
    · exact r322
    · exact r323
  have r324 : Good 324 :=
    certify 324 21889 (by decide +kernel)
      (chain (piece 324 21889 211572 13 0x1b350c5760543129af508396d1420ad7b50426681400756c5001a621480596a4f81369d8403d674f0105593c03d875cc0b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 111 0x307c0afdbe2f3bbae9b92dfb6ad5b42cbb1ac1af2b7acaadaa2a3a7a99a528fa2a85a027b9da719b26798a5d9625393a499123f8ea358c22b89a218721784a0d822037f9f97d1ef7a9e5781db759d1731c7709bd6e1b36b9a96919f669956418b619815f1775c96d5a163579595514f529455013b4d9314b1274891d46113414ec358c32cca1250851e871) (by decide +kernel)))
  have r325 : Good 325 :=
    certify 325 21948 (by decide +kernel)
      (chain (piece 325 21948 212225 14 0x6d14415d8a51049681430edb250c2d5fd4209da55041e5cd41069894fc165813f04da86140f5a145041604f40f5193c0397d5d00b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d053b0d6310b3284962207d1d071) (by decide +kernel)))
  have r326 : Good 326 :=
    certify 326 26070 (by decide +kernel)
      (chain (piece 326 26070 214834 13 0x1b65145863945125a9510396cd440b17950c276b1420756f5081a62d480596a500136a98603d6957c1061d830395c52810 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d053b0d6310b3284952207d1d072) (by decide +kernel)))
  have r327 : Good 327 :=
    certify 327 27255 (by decide +kernel)
      (chain (piece 327 27255 216147 11 0x1b25185963946129b3514396d1450b17a510276b543075705081a60d4105d69504136ad8703d6a56410 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d22475194510a3c4d9320b82a098230801d873) (by decide +kernel)))
  have r328 : Good 328 :=
    certify 328 31171 (by decide +kernel)
      (chain (piece 328 31171 216152 10 0x6c9471658f51c4a6d1460e5b65182c5ed4509dae5101d5c5430698c530165bd4204dac6ac0f (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515404ed364c52c49d224751844d063b4d831cb7290962207d1d072) (by decide +kernel)))
  have r329 : Good 329 :=
    certify 329 31331 (by decide +kernel)
      (chain (piece 329 31331 217469 10 0x6d148165915204a6d5470e5af51c2d5fd460a18e52c206294506d99580175d5430555750c13 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515414f1374c92d4a52447d1a4550e3d8de330ba2a89a234821e073) (by decide +kernel)))
  have batch324 : Band 324 330 := by
    intro s hl hu
    interval_cases s
    · exact r324
    · exact r325
    · exact r326
    · exact r327
    · exact r328
    · exact r329
  have r330 : Good 330 :=
    certify 330 31428 (by decide +kernel)
      (chain (piece 330 31428 222090 10 0x6e949169955244a6dd480e5b85202c5f94709db15181d5cd4506987538175a5440515251013 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515414f1374c92d4a52447d1a4550e3d8de330ba2a89a234821dc74) (by decide +kernel)))
  have r331 : Good 331 :=
    certify 331 31525 (by decide +kernel)
      (chain (piece 331 31525 222763 9 0x1bb5285a6594a129b8524396e9490b17f520276b147079795181a641450596751413 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515414f1374c92d4a52447d1a4550e3d8de334bb2ac9b234821dc74) (by decide +kernel)))
  have r332 : Good 332 :=
    certify 332 22361 (by decide +kernel)
      (chain (piece 332 22361 223436 13 0x1bd52c5a6394b12dbc5283b6c54a0b976524296a948081875201b6754e05d78518135f544045555101057d4303d905ec0b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 112 0xc1f02bf6f8bceeeba6e4b7edab56d0b2ec6b06bcadeb2ab6a8a8e9ea6694a3e8aa16809ee769c66c99e629765894e4e926448fe3a8d6308ae268861c85e128360880dfe7e5f47bdea795e076dd6745cc71dc26f5b86cdae6a5a467d9a6559062d866057c5dd725b56858d5e5655453d4a515414f1374c92d4a52447d1a4550e3d8de334bb2ac9b23c831e074) (by decide +kernel)))
  have r333 : Good 333 :=
    certify 333 22420 (by decide +kernel)
      (chain (piece 333 22420 224109 18 0x6f94c1698d5304c6e54b0f1b852c2e5dd4a0a5ac52c206294906d6352019619470595b51c146395504567580105414504556514105814403d915fc0b6ada90297e5f00b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 113 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07ade6785dc75dd2735c870dbe6e5b46bdaa695a066d966458c61d825f5785cd6e5a56457d5a5555052d465093d4e1334bd2b49d224751844d063b8d831cb82a499234821dc74) (by decide +kernel)))
  have r334 : Good 334 :=
    certify 334 22479 (by decide +kernel)
      (chain (piece 334 22479 224782 14 0x6fd4d169905344b6f94c0edb35302e5e54b0a5a35282164d4a06d9f538175e14804d805181155d46041615580f669800318e5f40b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 113 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07ade6785dc75dd2735c870dbe6e5b46bdaa695a066d966458c61d825f5785cd6e5a56457d5a5555052d465093d4e1334bd2b49d224751844d063b8d831cb82a499234821dc74) (by decide +kernel)))
  have r335 : Good 335 :=
    certify 335 17097 (by decide +kernel)
      (chain (piece 335 17097 225455 22 0x6ed4e16d965384b6e94d0f1ba5342e5e94c0a5ae52c206294b06d6652819621490596b5441362978045ac67c0f601600415051c115614f0418b5140d66d77029515100b65d870255b5500a6016f025a568407 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 113 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07ade6785dc75dd2735c870dbe6e5b46bdaa695a066d966458c61d825f5785cd6e5a56457d5a5555052d465093d4e1334bd2b49d224751844d063b8d831cb82a499234821dc74) (by decide +kernel)))
  have batch330 : Band 330 336 := by
    intro s hl hu
    interval_cases s
    · exact r330
    · exact r331
    · exact r332
    · exact r333
    · exact r334
    · exact r335
  have r336 : Good 336 :=
    certify 336 21842 (by decide +kernel)
      (chain (piece 336 21842 229488 16 0x6e54f171a153c4b6ed4e0f1bc5382e5ed4d0a5a55302163d4c0716c52c196254a0596d5281360963045b86200d53548041835680d6257f02d525180d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 113 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07ade6785dc75dd2735c870dbe6e5b46bdaa695a066d966458c61d825f5785cd6e5a56457d5a5555052d465093d4e1334bd2b49d224751844d063b8d831cb82a499234821dc76) (by decide +kernel)))
  have r337 : Good 337 :=
    certify 337 21909 (by decide +kernel)
      (chain (piece 337 21909 228149 16 0x6d950171a05404c6fd4f0f1a853c305e94e0a9be58c216394d0757b5301a55d4c0658352c175d14b04d835541159d490418459c0d54d480395c51c0d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 113 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07ade6785dc75dd2735c870dbe6e5b46bdaa695a066d966458c61d825f5785cd6e5a56457d5a5555052d465093d4e1334bd2b49d224751844d063b8d831cb82a499234821e075) (by decide +kernel)))
  have r338 : Good 338 :=
    certify 338 21976 (by decide +kernel)
      (chain (piece 338 21976 230854 14 0x6f151171a25444c701500f1be5402e5f54f0a5b2538206394e06da4538175e14c04d845281156d4a041865680d6258102d545200d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 113 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07ade6785dc75dd2735c870dbe6e5b46bdaa695a066d966458c61d825f5785cd6e5a5645855c55d525354850d3f4e9354c52d4a5244811b459113f8e8350c32d0a2254881f476) (by decide +kernel)))
  have r339 : Good 339 :=
    certify 339 22043 (by decide +kernel)
      (chain (piece 339 22043 231537 15 0x1bd5485c68d52131c15443c6a9510c17c5402a705530859858c1c6d54d061755341465976045aa6480f5d14b041875e40d67d84031625240d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 113 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368ca2d8a22387a198520f82a05801fb7d9f17b1e7789dd761d3739c9711bf6e9b56c1ab699a1671976498d621835f9795d16f5a9655815b559515314750d3f4e9354c52d4a5244811b459113f8e8350c32d0a3258881f476) (by decide +kernel)))
  have r340 : Good 340 :=
    certify 340 26228 (by decide +kernel)
      (chain (piece 340 26228 232220 11 0x1be54c5c66953135ba5483d6d1520c59c544296d550081905401b69d4e05d78534136194c0455d53010 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 113 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07ade6785dc75dd2735c870dbe6e5b46bdaa695a066d966458c61d825f5785cd6e5a5645815c55d5253548511404ed364c92e4a9254811c45d12408eb358c52d4a3258881f476) (by decide +kernel)))
  have r341 : Good 341 :=
    certify 341 26307 (by decide +kernel)
      (chain (piece 341 26307 235631 12 0x715541719b5504d6ed530f5b554c31675520a5b6544206455106d9953c185c14f055645381361d630457553410 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 114 0xc2303bfaf9bd2efbaae5b82dbb5ad1b32c7b0abdae2b3abaa9a929fa6a95a428ba1a819f2779ca6d9a26397a599524f92a459023b8da318b22788a1d8621383a09811ff7e9f57c1eb799e1771d7749cd721c36f9b96d1af6a9a56819b65991631876097d5e1735b96959160571575494d521445013b4dd334bd2b49d224791a455103e8e2344bd2b89d244851e877) (by decide +kernel)))
  have batch336 : Band 336 342 := by
    intro s hl hu
    interval_cases s
    · exact r336
    · exact r337
    · exact r338
    · exact r339
    · exact r340
    · exact r341
  have r342 : Good 342 :=
    certify 342 26386 (by decide +kernel)
      (chain (piece 342 26386 236322 14 0x719551719d5544d6f5540f5b655031621530a97c54c286b95207d845441b5b15106590540165cd4f04d88538116798e0355253810 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 114 0xc2303bfaf9bd2efbaae5b82dbb5ad1b32c7b0abdae2b3abaa9a929fa6a95a428ba1a819f2779ca6d9a26397a599524f92a459023b8da318b22788a1d8621383a09811ff7e9f57c1eb799e1771d7749cd721c36f9b96d1af6a9a56819b65991631876097d5e1735b96959160571575494d521445013b4d9324b92a4952047117449023b4d8320b82a499234821e077) (by decide +kernel)))
  have r343 : Good 343 :=
    certify 343 26465 (by decide +kernel)
      (chain (piece 343 26465 240443 13 0x1bd5585e6995613dc65543d709550c196550296b9530857c54c1d6095206988544185e9510515f540136255f0457153c10 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 113 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07ade6785dc75dd2735c870dbe6e5b46bdaa695a066d966458c61d825f5785cd6e5a5645815c55d5253548511404ed364c92e4a9254811c45d12408ec35cc62dca525c8b1fc78) (by decide +kernel)))
  have r344 : Good 344 :=
    certify 344 26544 (by decide +kernel)
      (chain (piece 344 26544 237704 12 0x725571719f55c4d6fd560f5c45583065d550a5ba550206555306d9b56818611520516054413629500456254010 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 113 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07ade6785dc75dd2735c870dbe6e5b46bdaa695a066d966458c61d825f5785cd6e5a5645815c55d5253548511404ed364c92e4a9254811c45d12408ec35cc62dca525c8b1fc77) (by decide +kernel)))
  have r345 : Good 345 :=
    certify 345 31789 (by decide +kernel)
      (chain (piece 345 31789 241845 13 0x1c05605e6b958139c355c3d715570c1995a0296095609dbf5541e5e15406dac54c175b95305161574136b59f0418b5fc11 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 114 0xc2303bfaf9bd2efbaae5b82dbb5ad1b32c7b0abdae2b3abaa9a929fa6a95a428ba1a819f2779ca6d9a26397a599524f92a459023b8da318b22788a1d8621383a09811ff7e9f57c1eb799e1771d7749cd721c36f9b96d1af6a9a56819b65991631876097d5e1735b96959160571575494d521445013c4e1344c12c4a1244811c46113418ef364c82e0a92648d20878) (by decide +kernel)))
  have r346 : Good 346 :=
    certify 346 32864 (by decide +kernel)
      (chain (piece 346 32864 242546 11 0x1c15645e6a95913dca5603d6f1580c58d56c2a70156089885581e5e55506dad550175bd54051b368010 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 114 0xc2303bfaf9bd2efbaae5b82dbb5ad1b32c7b0abdae2b3abaa9a929fa6a95a428ba1a819f2779ca6d9a26397a599524f92a459023b8da318b22788a1d8621383a09811ff7e9f57c1eb799e1771d7749cd721c36f9b96d1af6a9a56819b65991631876097d5e1735b96959160571575494d521445013c4e1344c12c4a1244811c46113418ef364c82e0a92648d20878) (by decide +kernel)))
  have r347 : Good 347 :=
    certify 347 26781 (by decide +kernel)
      (chain (piece 347 26781 243247 14 0x7095a179ab5684f72d590f5c756430615580a9bc57c2264d570797b5581b5c5560659656c165c155051b468410635550456754c10 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 114 0xc2303bfaf9bd2efbaae5b82dbb5ad1b32c7b0abdae2b3abaa9a929fa6a95a428ba1a819f2779ca6d9a26397a599524f92a459023b8da318b22788a1d8621383a09811ff7e9f57c1eb799e1771d7749cd721c36f9b96d1af6a9a56819b65991631876097d5e1735b96959160571575494d521445013c4e1344c12c4a1244811c46113418ef364c82e0a92648d20878) (by decide +kernel)))
  have batch342 : Band 342 348 := by
    intro s hl hu
    interval_cases s
    · exact r342
    · exact r343
    · exact r344
    · exact r345
    · exact r346
    · exact r347
  have r348 : Good 348 :=
    certify 348 26860 (by decide +kernel)
      (chain (piece 348 26860 243948 13 0x1c356c5e6a15b141c95683e7195a0c5885642b71588089b05841f6555706d7355c19661560597a5601364d650457855010 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 114 0xc2303bfaf9bd2efbaae5b82dbb5ad1b32c7b0abdae2b3abaa9a929fa6a95a428ba1a819f2779ca6d9a26397a599524f92a459023b8da318b22788a1d8621383a09811ff7e9f57c1eb799e1771d7749cd721c36f9b96d1af6a9a56819b65991631876097d5e1735b96959160571575494d521445013c4e1344c12c4a1244811c46113418ef364c82e8aa26c8e20c78) (by decide +kernel)))
  have r349 : Good 349 :=
    certify 349 26939 (by decide +kernel)
      (chain (piece 349 26939 244649 14 0x7155c179ad5704f7195b0f9c856c316415a0a9be57c2266159075785601b6895706180568146eda30418f5c01168d9c03d7d55410 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 114 0xc2303bfaf9bd2efbaae5b82dbb5ad1b32c7b0abdae2b3abaa9a929fa6a95a428ba1a819f2779ca6d9a26397a599524f92a459023b8da318b22788a1d8621383a09811ff7e9f57c1eb799e1771d7749cd721c36f9b96d1af6a9a56819b65991631876097d5e1735b96959160571575494e525455053c4e1344c12c4a1244811c46113418ef364c82e4aa26c8e20c78) (by decide +kernel)))
  have r350 : Good 350 :=
    certify 350 27018 (by decide +kernel)
      (chain (piece 350 27018 248150 14 0x72d5d179ab5745072d5c0f9be5703266d5b0a9c056822635680798d5641b68d64061875ac155cd5d051bf69010641560456855810 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 115 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07ade6785dc75dd2735c870dbe6e5b46bdaa695a066d966458c61d825f5785cd6e5a9655855d5655453d4a519424f93a4d9324b92a49921475194510c3d4df340bc2b89d244851e879) (by decide +kernel)))
  have r351 : Good 351 :=
    certify 351 27097 (by decide +kernel)
      (chain (piece 351 27097 248859 14 0x71d5e17db1578507355d0f9c0574326715c0a9c15cc226655b07d885841c5dd5a069925641860959051ba694106456f0458255c10 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 116 0xc2303bfaf9bd2efbaae5b82dbb5ad1b32c7b0abdae2b3abaa9a929fa6a95a428ba1a819f2779ca6d9a26397a599524f92a459023b8da318b22788a1d8621383a09811ff7e9f57c1eb799e1771d7749cd721c36f9b96d1af6a9a56819b65991631876097d5e1735b96a59561575595514f529465093e4e9364c92e4a92748d20475194510c3d4df340bc2b89d244851ec79) (by decide +kernel)))
  have r352 : Good 352 :=
    certify 352 27176 (by decide +kernel)
      (chain (piece 352 27176 249568 15 0x1ce57c5e6c55f13dca5783e72d5e0c5945742a7095c0899557c1d5f95b06da55f41862d5a05d76568146eda604192560116ad980355b56010 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 115 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07ade6785dc75dd2735c870dbe6e5b46bdaa695a066d966458c61d825f5795d16f5a9655855d5655453d4b519424f93a4d9324b92a49921475194510d3dce0344be2bca0254881f879) (by decide +kernel)))
  have r353 : Good 353 :=
    certify 353 27255 (by decide +kernel)
      (chain (piece 353 27255 250277 15 0x1cf5805e6c96013dbe57c3f7155f0cda85782a7115f089935741e6055c06da65d4186295b05970568145a55a04d955b01170d9d0355f56410 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 116 0xc2303bfaf9bd2efbaae5b82dbb5ad1b32c7b0abdae2b3abaa9a929fa6a95a428ba1a819f2779ca6d9a26397a599524f92a459023b8da318b22788a1d8621383a09811ff7e9f57c1eb799e1771d7749cd721c36f9b96d1af6a9a56819b65991631876097d5e5745bd6a59561575595514f52d4750d3f4ed374cd2f4ad2748d1f46d1744d073c0d9320b92a89c240841e879) (by decide +kernel)))
  have batch348 : Band 348 354 := by
    intro s hl hu
    interval_cases s
    · exact r348
    · exact r349
    · exact r350
    · exact r351
    · exact r352
    · exact r353
  have r354 : Good 354 :=
    certify 354 32121 (by decide +kernel)
      (chain (piece 354 32121 254526 13 0x1c9584606d961145c95803f70d600d1ac57c2a715610899a5781d5f55d06da85f41864d5c0597156c146f1a80419460c11 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 116 0xc2303bfaf9bd2efbaae5b82dbb5ad1b32c7b0abdae2b3abaa9a929fa6a95a428ba1a819f2779ca6d9a26397a599524f92a459023b8da318b22788a1d8621383a09811ff7e9f57c1eb799e1771d7749cd721c36f9b96d1af6a9a56819b65991631876097d5e9755c16c5a16357d5b559515354a51d434fd3b4dd334bd2b49d2347d1b45d1341cf0364c82e8ab270902107a) (by decide +kernel)))
  have r355 : Good 355 :=
    certify 355 20237 (by decide +kernel)
      (chain (piece 355 20237 255245 18 0x74d6217db658850749610f9cf5843165d600a9c657c226615f0757e5781b6a5750618a574165c95c051bd6a0106516c045aa5740e5c959035885bc0b6658a0296255c0b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 116 0xc2303bfaf9bd2efbaae5b82dbb5ad1b32c7b0abdae2b3abaa9a929fa6a95a428ba1a819f2779ca6d9a26397a599524f92a459023b8da318b22788a1d8621383a09811ff7e9f57c1eb799e1771d7749cd721c36f9b96d1af6a9a56819b65991631876097d5e5745bd6a59561575595514f52d4750d3f4ed374cd2f4ad2748d1f46d1744d073c0da32cbb2b09d248851ec7a) (by decide +kernel)))
  have r356 : Good 356 :=
    certify 356 20296 (by decide +kernel)
      (chain (piece 356 20296 255964 17 0x1d458c5f6dd63141d35883e719620c9a25842a72160089945801e6115f06d7057c1a6995e05dad570125d95c045975b80e6115a035895700b6d5b1025595600b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 116 0xc2303bfaf9bd2efbaae5b82dbb5ad1b32c7b0abdae2b3abaa9a929fa6a95a428ba1a819f2779ca6d9a26397a599524f92a459023b8da318b22788a1d8621383a09811ff7e9f57c1eb799e1771d7749cd721c36f9b96d1af6a9a56819b65991631876097d5e5745c16b59d625795a5555153549515414f5394d5314b52949521475194510d3dce2344be2bca02588a1fc7a) (by decide +kernel)))
  have r357 : Good 357 :=
    certify 357 20355 (by decide +kernel)
      (chain (piece 357 20355 256683 18 0x7596417db85905071d630fdd558c3268d620a9c9628226cd6107d955801b6ad5f06189578146396d049ca6d40e5d95d0459856c0e5c15b0358b5bc0b6658c029645640b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 116 0xc2303bfaf9bd2efbaae5b82dbb5ad1b32c7b0abdae2b3abaa9a929fa6a95a428ba1a819f2779ca6d9a26397a599524f92a459023b8da318b22788a1d8621383a09811ff7e9f57c1eb799e1771d7749cd721c36f9b96d1af6a9a56819b65991631876097d5e5745c16b59d625795a5555153549515414f5394d5314b52949521475194510e3e4e2344be2c0a1254881fc7a) (by decide +kernel)))
  have r358 : Good 358 :=
    certify 358 22597 (by decide +kernel)
      (chain (piece 358 22597 257402 16 0x75d6517db959450759640f9d359c3164d630b1c7588236a962075825841b6b1600618a57c1463d640497e578115c15d041855b80e6115c0358c5fc0b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 117 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07ade6785dc75dd2735c870dbe6e5b46bdaa695a066d966458c61d825f97a5d9725b56959160571585514f52d4750d3f4ed374cd2f4ad2748d1f46d1744d083c4da32cbb2b09d244851ec7a) (by decide +kernel)))
  have r359 : Good 359 :=
    certify 359 27264 (by decide +kernel)
      (chain (piece 359 27264 260993 14 0x75566181bd59851741650fdcd594336bd640a9cb58c2267563075835881b6b9610618b5b0146796d0498857c116cd9f035886000e (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 117 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07ade6785dc75dd2735c870dbe6e5b46bdab699a1671976498d621835fd7b5dd735bd6b59d6357d5b55d5353d4b51d434fd3b4dd334bd2b49d2347d1b45d13420f2368cb2ecac274912147b) (by decide +kernel)))
  have batch354 : Band 354 360 := by
    intro s hl hu
    interval_cases s
    · exact r354
    · exact r355
    · exact r356
    · exact r357
    · exact r358
    · exact r359
  exact (mergeBand (mergeBand (mergeBand batch300 batch306) (mergeBand batch312 (mergeBand batch318 batch324))) (mergeBand (mergeBand batch330 batch336) (mergeBand batch342 (mergeBand batch348 batch354))))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 1600000000 in
private theorem block360 : Band 360 420 := by
  have r360 : Good 360 :=
    certify 360 22951 (by decide +kernel)
      (chain (piece 360 22951 261720 17 0x1d659c606d967149d759840745660cdb05942a7356a0899f5901e6256306daf588186156105599580125e9600459c5b80e6116e035a06580b5995e0358e6140b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 117 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07ade6785dc75dd2735c870dbe6e5b46bdab699a1671976498d625845fd7b5dd735bd6b59d6357d5b55d5353d4b51d434fd3b4dd334bd2b49d2347d1b45d13420f2368cb2ecac274912147b) (by decide +kernel)))
  have r361 : Good 361 :=
    certify 361 27548 (by decide +kernel)
      (chain (piece 361 27548 262447 13 0x1d85a0606fd68145d259c3f741670cdb25982a6f96b08db55941d6156706db458c18619620559a5b412621610459d6100e (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 118 0xc2303bfaf9bd2efbaae5b82dbb5ad1b32c7b0abdae2b3abaa9a929fa6a95a428ba1a819f2779ca6d9a26397a599524f92a459023b8da318b22788a1d8621383a09811ff7e9f57c1eb799e1771d7749cd721c36f9b96d1af6ada66859d6659463d8b619815f5795d5715b16859160571585515053148511404f1384d1304b12849120471184510d3e0e2348bf2bca1254881f87b) (by decide +kernel)))
  have r362 : Good 362 :=
    certify 362 27761 (by decide +kernel)
      (chain (piece 362 27761 263174 15 0x1d95a4606e169149d45a041765680cdb359c2a7016608daf5981d6196506db15901861d630559b588125f176045b66980e5f1610418961c0e (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 118 0xc2303bfaf9bd2efbaae5b82dbb5ad1b32c7b0abdae2b3abaa9a929fa6a95a428ba1a819f2779ca6d9a26397a599524f92a459023b8da318b22788a1d8621383a09811ff7e9f57c1eb799e1771d7749cd721c36f9b96d1af6ada66859d6659463d8b619825f97a5d9725b569595615795a559525394a519424f93a4d9324b92a499224791a45912408ed360c82e8ac274912147b) (by decide +kernel)))
  have r363 : Good 363 :=
    certify 363 23852 (by decide +kernel)
      (chain (piece 363 23852 266079 19 0x1d95a8616f96a149d55a441769690cda95a02c7216f091a859c1f659790717f5981b5dd6606972598196896505d7a590155ed6404d845b4126216a0457d5881062961039775900d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 119 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07ade6785dc75dd2735c870dbe6e9b66c9ae6a9a56819c661936398a615815f5795d5715b56959561575595555153549515414f5394d5314b52949521475194510d3e4e3350c52d8a52608d20c7c) (by decide +kernel)))
  have r364 : Good 364 :=
    certify 364 23718 (by decide +kernel)
      (chain (piece 364 23718 266812 15 0x1da5ac617016b149dc5a8407256a0d5ba5a42b71568091b65c01d6456706db45a818639650559e590126fda80397e58c1062d6e039845880d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 121 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66898e5e9665493e4a916408ee368c62c89e228761884e0e826047fdfa7d5f07b1e878ddf76dd6749cd721c36fdbb6ddb36bdab69da26799a659926398a619825f97a5d9725b96a599625795a559525394a519424f93a4d9324b92a499224791a45912408ed360c82e8ac274912147c) (by decide +kernel)))
  have r365 : Good 365 :=
    certify 365 33731 (by decide +kernel)
      (chain (piece 365 33731 267545 12 0x75d6c189c65b0527756b101c35ac367096a0addb5a422679690798e5a01b5e568069a259c18629660559f5ec12 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 129 0x308c0efebe6f4bbeeab96e0b6ed6b46ccb1ec2af6b8aceaeaa6a4a7e9aa5690a2e86a067c9de729b66999661972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e4e3350c52d8a52608d20c7c) (by decide +kernel)))
  have batch360 : Band 360 366 := by
    intro s hl hu
    interval_cases s
    · exact r360
    · exact r361
    · exact r362
    · exact r363
    · exact r364
    · exact r365
  have r366 : Good 366 :=
    certify 366 20821 (by decide +kernel)
      (chain (piece 366 20821 270474 20 0x7716d189c75b4527656c105de5b0336e16b0a9c05a8246c96a0798f5a41b6d991061a06101763168059b164c125c96704d8859812601690459b5e00f60d6e039aa5880c5b96202dbd6ec09 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b1284912047118455113fcea358c62e0ab270912147d) (by decide +kernel)))
  have r367 : Good 367 :=
    certify 367 20868 (by decide +kernel)
      (chain (piece 367 20868 271213 22 0x7756e189c45b8537796d105df5b4336e56c0a9d65dc226b96b079915a81b6dd96061a56241764569059b35b412621670457a598107419f031ae6740b6417b031885f80b5c963031996580a5b56302dbe6f009 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e4e3350c52d8a52608d20c7d) (by decide +kernel)))
  have r368 : Good 368 :=
    certify 368 20915 (by decide +kernel)
      (chain (piece 368 20915 271952 19 0x1de5bc627156f14dd85b84276d6e0d5b45b42d7596c091b55b01e6496b06db95a81863969055a25a01260d68045be69c0d64172039af6800c5ed65035895900c5c56402dbf6f409 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e4e3350c52d8a52608d2107d) (by decide +kernel)))
  have r369 : Good 369 :=
    certify 369 21624 (by decide +kernel)
      (chain (piece 369 21624 274167 23 0x1e25c06271d7014de15bc4177d6f0d1b75b82b7456d08da15b41f6056d0758d5b01b6e96b061795ac1760577055b26081275dd003d7d5b412621690459b6100f63d82039c26840c5f1660358a5ec0c6216f02d996600a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e4e3350c52d8a52608d2107e) (by decide +kernel)))
  have r370 : Good 370 :=
    certify 370 21771 (by decide +kernel)
      (chain (piece 370 21771 274910 18 0x7897118dc85c45477170109dd5c0357096f0add25b8236c96e079945b41b6ed900619f5b0176096b055a55a8126156a045c16a40d6496e0398459c0d62d710317e5c40b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e4e3350c52dca72648d2107e) (by decide +kernel)))
  have r371 : Good 371 :=
    certify 371 18245 (by decide +kernel)
      (chain (piece 371 18245 278621 24 0x78d72191ca5c85575d7510dd45c438715700b9a15c0297756f0818d5bc1e63d6e071745b81b6f1b3061785b81a6a56d061915b0156996d049885c4116918003dcc6b80c6f5ac02d795a00d6317b031885bc0b66565029ce6f407 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e4e3350c52d8a52608d2107f) (by decide +kernel)))
  have batch366 : Band 366 372 := by
    intro s hl hu
    interval_cases s
    · exact r366
    · exact r367
    · exact r368
    · exact r369
    · exact r370
    · exact r371
  have r372 : Good 372 :=
    certify 372 20776 (by decide +kernel)
      (chain (piece 372 20776 279372 19 0x1e55cc6472d73155e35c842759720ddc25c42d7857008db55c01e6416f071755bc1b6f56e061925b41569d6c049875b0116798303d8e5b80e61171035d36680a5c56802d916200a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e4e3350c52d8a52608d2107f) (by decide +kernel)))
  have r373 : Good 373 :=
    certify 373 18860 (by decide +kernel)
      (chain (piece 373 18860 280123 25 0x1e65d06473174155d25cc44765730e1c45c82f641720a9cd5c4236957107d855c01d6457006d815c01a6ad850619b5bc166156e051a063c12709bd0418b5ec12771b5039aa5f40f6216b039815a80d6397b031885bc0b66567029d173007 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d5715b56959561575595555153549515414f5394d5314b52a499224791a4591240ced364c92e8ac274922187f) (by decide +kernel)))
  have r374 : Good 374 :=
    certify 374 20458 (by decide +kernel)
      (chain (piece 374 20458 280874 21 0x1e75d46473575155e65d04278d740d5bb5cc2d78d7208db75c81e64971071775c41b60971069ac5e8186416f059da71c116a56e049895b41167d8503d905b80e6116b035cb6700a5cd6a02d936080a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b1284912047118455113fcea358c62e0aa270912147f) (by decide +kernel)))
  have r375 : Good 375 :=
    certify 375 17917 (by decide +kernel)
      (chain (piece 375 17917 283875 26 0x79176195cb5d85678575111c05d43a73d750c1a45d02a78173089995cc1f61d72075935c81b60d72069ad5c4185fd7105d875c0156a98f049c26f01062d6f049cd6d40e6a96d03dc46940b5cd6c035cd7280a6397b031885bc0b66569029d36d407 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e8e3350c52dca72648d21080) (by decide +kernel)))
  have r376 : Good 376 :=
    certify 376 50825 (by decide +kernel)
      (chain (piece 376 50825 284632 11 0x1e55dc657157715da85dc4d781760f9d25d8346fd750adda628237097407d885cc1d6517306ddc76c16 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e8e3350c52dca72648d21080) (by decide +kernel)))
  have r377 : Good 377 :=
    certify 377 50932 (by decide +kernel)
      (chain (piece 377 50932 285389 11 0x1e75e06573578159a25e04d785770f9e15dc326cd760add65d4246bd7507d8a5d01d6557406ddd77016 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e8e3350c52dca72648d21080) (by decide +kernel)))
  have batch372 : Band 372 378 := by
    intro s hl hu
    interval_cases s
    · exact r372
    · exact r373
    · exact r374
    · exact r375
    · exact r376
    · exact r377
  have r378 : Good 378 :=
    certify 378 51039 (by decide +kernel)
      (chain (piece 378 51039 287658 11 0x1e65e46674d79159e55e04477d780e1ca5dc2f659770a9d45d82366d760819a5d41d64175071e577416 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f5394d5314b529495214751945511400eb360c82e8ac2749221881) (by decide +kernel)))
  have r379 : Good 379 :=
    certify 379 51146 (by decide +kernel)
      (chain (piece 379 51146 288419 11 0x1ec5e8657417a159e65e44472d790e5c35e4316cd780a9d05dc24685770819b5d81d64576071e677816 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e8e4350c52dca72688e21081) (by decide +kernel)))
  have r380 : Good 380 :=
    certify 380 51253 (by decide +kernel)
      (chain (piece 380 51253 292220 11 0x1ed5ec667597b159e75e8447897a0e1d05e42e655790a9d65e0236f977079985dc1c5f57706de177c16 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e8e4350c62e0ab2749221882) (by decide +kernel)))
  have r381 : Good 381 :=
    certify 381 37682 (by decide +kernel)
      (chain (piece 381 37682 292989 13 0x1ea5f0677717c159e85ec4478d7b0e1d15e82e6597a0a9d25e4246cd7907dd35dc19699770618d5e41662176055d171811 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e8e4350c62e4aa2749221882) (by decide +kernel)))
  have r382 : Good 382 :=
    certify 382 19270 (by decide +kernel)
      (chain (piece 382 19270 293758 27 0x1eb5f4677757d159ea5f0447917c0e1d25ec2e76d7a095cc5e81f75184065b55e01863977059e4774116217c051b05d81264975045a96800f719b5035925e00f60d74039c06b00b67990031cd72c0a63d720317f5c80b745ca025976100a6d99c025d975807 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e8e4350c62e0aa2749221882) (by decide +kernel)))
  have r383 : Good 383 :=
    certify 383 35708 (by decide +kernel)
      (chain (piece 383 35708 294527 16 0x7ad7e1a1d85f8577ad81115dc5f4396f57d0c9ba5f02b7897b08db15ec1f755a4065865e81b66179065a85e41863d78059e5720116a992049c571010 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e8e4350c62e0aa2749221882) (by decide +kernel)))
  have batch378 : Band 378 384 := by
    intro s hl hu
    interval_cases s
    · exact r378
    · exact r379
    · exact r380
    · exact r381
    · exact r382
    · exact r383
  have r384 : Good 384 :=
    certify 384 20445 (by decide +kernel)
      (chain (piece 384 20445 296832 30 0x7c17f19dd85fc5779d98119ed5f83c78d7d0c1ad5f42a76d7c08db25f01f75984065e8774146ad7a061885e41763d79055815e4146b19c0497b5e41366d78049945dc116ad9003d9c6280e72db8031c76b40b5e9750359a5e80c61d7302dd27300966191029c56e00961d82029b46cc09 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e8e4350c62e0aa2749221883) (by decide +kernel)))
  have r385 : Good 385 :=
    certify 385 37202 (by decide +kernel)
      (chain (piece 385 37202 297605 14 0x7c58019dd9600577a57f119de5fc397557e0c1ae5f82a7717d08db35f41f75d7b065aa5ec186257a05d915e815759ca045ac68812 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b128491204711945511400eb360c82f0af2849522883) (by decide +kernel)))
  have r386 : Good 386 :=
    certify 386 31291 (by decide +kernel)
      (chain (piece 386 31291 303782 17 0x1ed6046b79181161ee60846789800e5d65fc306c17f0a9ee5f8226d98b079915f41d6fd84065b55f0186497b0598a5ec1575dcb045ad61c12775c003d8b5e411 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e8e4350c62e0aa2749221884) (by decide +kernel)))
  have r387 : Good 387 :=
    certify 387 31374 (by decide +kernel)
      (chain (piece 387 31374 304569 17 0x1f16086a78982161ef61446799810e5d7600306c5850a9e55fc236d57f07dda5f4196b57d061935f01662d7c055d8730116b57b049cf7040f739bf0397f5e811 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e8e4350c62e0aa2749221884) (by decide +kernel)))
  have r388 : Good 388 :=
    certify 388 31457 (by decide +kernel)
      (chain (piece 388 31457 305356 15 0x1f360c6a79183161f160846789820e5d9604306c9810a9c26002570980081a55fc1d70984065b56781878d7c04d9f5f012775c0039805ec11 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e8e4350c62e0aa2749221884) (by decide +kernel)))
  have r389 : Good 389 :=
    certify 389 31540 (by decide +kernel)
      (chain (piece 389 31540 306143 16 0x7d1841a9dd610597c98311deb60c39769820c1a86082c7b98108db76041f77192065f07a41563582065b2608187098d04db15f412779c1039815f011 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3e8e4350c62e0ab2749221884) (by decide +kernel)))
  have batch384 : Band 384 390 := by
    intro s hl hu
    interval_cases s
    · exact r384
    · exact r385
    · exact r386
    · exact r387
    · exact r388
    · exact r389
  have r390 : Good 390 :=
    certify 390 31623 (by decide +kernel)
      (chain (piece 390 31623 306930 18 0x7d5851a9e6614587cd84119db6103b791830c1b460c2a78d8208db96081f779a4065866041b68184065e878c146c180061c064413755cf045b05f81277dc1039815f411 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515153549515414f5394d5314b529495214751a45912414f0368cd2f8b02889623084) (by decide +kernel)))
  have r391 : Good 391 :=
    certify 391 31706 (by decide +kernel)
      (chain (piece 391 31706 307717 16 0x7d9861a9e7618587d185119e6614397719e0c1c66102c7c58308dba60c1f77d81065b1604187058d04db16a4126197f04da2644127a5c503d8f5f811 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3ece4350c62e0ab2749321884) (by decide +kernel)))
  have r392 : Good 392 :=
    certify 392 31789 (by decide +kernel)
      (chain (piece 392 31789 312424 15 0x1f961c6c79987165f667c477a1860f5e0618336d1850bde665c2678984081f2610196d582061c264413755d1045b260012789c3039825fc11 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510d3ece4350c62e0ac2789421885) (by decide +kernel)))
  have r393 : Good 393 :=
    certify 393 31872 (by decide +kernel)
      (chain (piece 393 31872 313221 17 0x1f16206d7c188165f762c477bd870e9e5618306dd860a9f7614226f984079ce60c196cda8061ee7841367583061c3634136c585049db7440f77dc40398360011 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510e3f0e6350c62e0ab2749321885) (by decide +kernel)))
  have r394 : Good 394 :=
    certify 394 31955 (by decide +kernel)
      (chain (piece 394 31955 314018 15 0x1f26246d7c589165f9620477c5880e5e061c307cd8609dd8618207d5cb065bd6c01a6f984065b5610187118204da560812791c50398460411 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510e3f0e6350c62e0ab2749321885) (by decide +kernel)))
  have r395 : Good 395 :=
    certify 395 27023 (by decide +kernel)
      (chain (piece 395 27023 314815 16 0x7cd8a1b5ef6285a6e98a145fb624407c1890d5c86202e7ad87095cb61c2079d8506992614196d984061c4634136c583049b4604106858103dcd6ec0c (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510e3f0e6350c62e0ab2749321885) (by decide +kernel)))
  have batch390 : Band 390 396 := by
    intro s hl hu
    interval_cases s
    · exact r390
    · exact r391
    · exact r392
    · exact r393
    · exact r394
    · exact r395
  have r396 : Good 396 :=
    certify 396 32074 (by decide +kernel)
      (chain (piece 396 32074 315612 17 0x1f562c6d7c18b169bb62c517bd8a109f862836741890b9ec6202570588085f46641a69986065b76a8187c5ee04da96141866d85059ae6101369d84049b665810 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510e3f4e9358c72e4ac2789421c85) (by decide +kernel)))
  have r397 : Good 397 :=
    certify 397 27084 (by decide +kernel)
      (chain (piece 397 27084 316409 16 0x7d98c1b5f16305a7d98b121f962c3a7a98a0c1f663c2778d89081e961c1a65187065b8654187618d04db16141276dcb03da960c1068d8303dd06f00c (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510e3f4e935cc82ecae27c9522c85) (by decide +kernel)))
  have r398 : Good 398 :=
    certify 398 32074 (by decide +kernel)
      (chain (piece 398 32074 321982 15 0x1ff6346d7b58d16dfd640487f18c0edee62c307e18a09ddd628206a989079d4620196e587061c8618136a99a049ce68410635850459965810 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 136 0xc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c46114438fd3a4d631cb82ac9d24c86) (by decide +kernel)))
  have r399 : Good 399 :=
    certify 399 46782 (by decide +kernel)
      (chain (piece 399 46782 322791 12 0x8018e1b5f46385a6f98e145f2634427f18d0d9cf6442f7d58b099d462c207b1b40699b6281c6c189065ba67818 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 136 0xc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c46114438fd3a4d631cb82ac9d24c86) (by decide +kernel)))
  have r400 : Good 400 :=
    certify 400 32074 (by decide +kernel)
      (chain (piece 400 32074 324400 17 0x1fb63c6e7dd8f16e006b0487e58e0f9fe634327058d0b5e064c267798c081ed6401a6758a065bb6241868189059b2620136b197049cb6b81077dd0039a265810 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 136 0xc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c46114438fd3a4d631cb82b09e25087) (by decide +kernel)))
  have r401 : Good 401 :=
    certify 401 49894 (by decide +kernel)
      (chain (piece 401 49894 324409 11 0x1f96406f7b990171c5640537dd8f10df463c387498e0c1fc63c2778d8d081ee6381a66d8b065f17b814 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1314b529495214751945511408ee368ce2f8b02889623086) (by decide +kernel)))
  have batch396 : Band 396 402 := by
    intro s hl hu
    interval_cases s
    · exact r396
    · exact r397
    · exact r398
    · exact r399
    · exact r400
    · exact r401
  have r402 : Good 402 :=
    certify 402 50292 (by decide +kernel)
      (chain (piece 402 50292 325218 10 0x7f1911b9ee6445c71191151fa640437d9900e1d363c307f59109dda638217f1c2069d163019 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510e3f4e9358c72e0ac2789522c86) (by decide +kernel)))
  have r403 : Good 403 :=
    certify 403 50419 (by decide +kernel)
      (chain (piece 403 50419 326027 10 0x7f5921b9fb6485b7fd91126026443b7a5900c5c16402c7ed8f091cc6381f7758d0699a63419 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510e3f4e9358c72e0ac2789522c86) (by decide +kernel)))
  have r404 : Good 404 :=
    certify 404 26129 (by decide +kernel)
      (chain (piece 404 26129 327644 19 0x20064c6e7c193171c864c537ed9210df864838759910c1fa6f0287fd9f089b9640206d98f075d5638197d58c051fb7601068d8b049bd6581077dca035a56240f6b588035f07b40a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b12849120471184510e3f4e9358c72e0ac2789523087) (by decide +kernel)))
  have r405 : Good 405 :=
    certify 405 50197 (by decide +kernel)
      (chain (piece 405 50197 332505 12 0x819941bdf36505c7259414dfc64c437e5930e1d7648307f1930a1e1644216ad9007de06501a6858f065f67c414 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1314b529495214751945511408ee368ce2f8b028c9823488) (by decide +kernel)))
  have r406 : Good 406 :=
    certify 406 50298 (by decide +kernel)
      (chain (piece 406 50298 334138 11 0x205654707dd95171ca654537d5941120365038761930c2026482776d92086016e01a71990065f77c814 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1314b529495214751945511408ee368cf2f8b02909823489) (by decide +kernel)))
  have r407 : Good 407 :=
    certify 407 52324 (by decide +kernel)
      (chain (piece 407 52324 334147 10 0x801961c5fd6585c72d9614dfe654437f1950e1d96503080d9309ddc64c21809910699e67019 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1314b529495214751945511408ee368cf2f8b228c9823488) (by decide +kernel)))
  have batch402 : Band 402 408 := by
    intro s hl hu
    interval_cases s
    · exact r402
    · exact r403
    · exact r404
    · exact r405
    · exact r406
    · exact r407
  have r408 : Good 408 :=
    certify 408 50500 (by decide +kernel)
      (chain (piece 408 50500 334968 12 0x825971bdf765c5c7299715202658437f5960e1cf654316fd950b5ef6502573d94086046881a6c192065fa7d014 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1314b529495214751945511408ee368cf2f8b128c9823488) (by decide +kernel)))
  have r409 : Good 409 :=
    certify 409 50601 (by decide +kernel)
      (chain (piece 409 50601 335789 11 0x207660707ed981720865c4a7dd970f5f565833725960b9ed65427779950860564c1a68193065fb7d414 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1314b529495214751945511408ef368cf2fcb32909823488) (by decide +kernel)))
  have r410 : Good 410 :=
    certify 410 50702 (by decide +kernel)
      (chain (piece 410 50702 337430 13 0x20a664707e999175cb664558259810e0066038775970c2076582773d96089c06541f7d5ad065a06501a68594065fc7d814 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1314b52a499224791a45912414f2378d1300b529c9b24489) (by decide +kernel)))
  have r411 : Good 411 :=
    certify 411 50803 (by decide +kernel)
      (chain (piece 411 50803 339897 12 0x8259a1c6026685c7299a1560a66443805990e1d3660316d1980be0365c2577596081e46541b6d595065fe7dc14 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 138 0xc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c52d4ad2748d1f46d1744d0a3d8e3350c62e0ac27c952308a) (by decide +kernel)))
  have r412 : Good 412 :=
    certify 412 53086 (by decide +kernel)
      (chain (piece 412 53086 340724 12 0x8299b1c60266c5d7359b1560b668437ad9a0e5ea66431711990b5ee6602676198085b265c1f7a196069a368819 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515414f5394d5314b52a499224791a45912418f337cd3304b529c9b2448a) (by decide +kernel)))
  have r413 : Good 413 :=
    certify 413 31289 (by decide +kernel)
      (chain (piece 413 31289 342377 18 0x8219c1ca086705d7399c1560d66c4380d9b0e1d5668317159a0b5e1664287a199085f365c1b6e197065f6764156c196061d9654137c9e5041af65012721af041fd74c0d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515414f5394d5314b52a499224791a45912418f337cd3304b52a09b2448b) (by decide +kernel)))
  have batch408 : Band 408 414 := by
    intro s hl hu
    interval_cases s
    · exact r408
    · exact r409
    · exact r410
    · exact r411
    · exact r412
    · exact r413
  have r414 : Good 414 :=
    certify 414 31356 (by decide +kernel)
      (chain (piece 414 31356 347346 22 0x8399d1cdf96745e74d9d15a0a670457f59c0e5ed66c317199b0b5f66682578599081e76881b6d998069a5660197e1d4055de6e0146c196055b0658137cde2041ac65412725b3042017880d66596041df7500d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 138 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855e569565494e5294650d3f4ed374cd2f4ad2849120471184510f3f4ea360ca2f0af288972388c) (by decide +kernel)))
  have r415 : Good 415 :=
    certify 415 31423 (by decide +kernel)
      (chain (piece 415 31423 348185 16 0x80d9e1d6076785e7519e15a0c674457f99d0e5e3670327199c0ba0468425775af085ba668207fd99069a6664197e5a5055c065c1377195045f67540d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 138 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455093e4e9364c92e4ad2849120471184510f3f8eb360ca2f0af28c9923c8c) (by decide +kernel)))
  have r416 : Good 416 :=
    certify 416 31490 (by decide +kernel)
      (chain (piece 416 31490 354848 16 0x8419f1d20567c5e7559f15a0d678457e59e0e9f5674317219d0b5f86702578d9b082007081a7459a065fa660156c99804ddd6a81170196041df7580d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515424f93a4d9324b92b4a1244811c4611443cfe3acd8328bc2bca225c8d) (by decide +kernel)))
  have r417 : Good 417 :=
    certify 417 31557 (by decide +kernel)
      (chain (piece 417 31557 349863 19 0x212680737f5a0179cf680578459f11a0667c397c19e0c5c96782d7e99d095d96a8218019b071b566c1a82dff0560a7f4147d1a5055c0664137dde5041af6601273197041e075c0d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 138 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455093e4e9364c92e4ad2849120471184510f3f8eb360ca2f0af288972348c) (by decide +kernel)))
  have r418 : Good 418 :=
    certify 418 52217 (by decide +kernel)
      (chain (piece 418 52217 350702 12 0x84da11cdfe6845e75da115a1068045809a00e5f167c317299f0b5fb678257699d085f16a01c7459c0660781414 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 138 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455093e4e9364c92e4ad2849120471184510f3f8eb360ca2f0af288972348c) (by decide +kernel)))
  have r419 : Good 419 :=
    certify 419 51294 (by decide +kernel)
      (chain (piece 419 51294 357407 14 0x851a21d2086885e765a215a116844580da10e5d968034751a00be0867c267819e085f26741c6dd9d069ab67419821ff051f67c815 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515424f93a4d9324b92b4a1244811c4611443cfe3acd8328bc2bca225c8d) (by decide +kernel)))
  have batch414 : Band 414 420 := by
    intro s hl hu
    interval_cases s
    · exact r414
    · exact r415
    · exact r416
    · exact r417
    · exact r418
    · exact r419
  exact (mergeBand (mergeBand (mergeBand batch360 batch366) (mergeBand batch372 (mergeBand batch378 batch384))) (mergeBand (mergeBand batch390 batch396) (mergeBand batch402 (mergeBand batch408 batch414))))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 1600000000 in
private theorem block420 : Band 420 480 := by
  have r420 : Good 420 :=
    certify 420 32390 (by decide +kernel)
      (chain (piece 420 32390 358260 16 0x855a31d20a68c5e769a315a1268845815a20e5f468431705a10ba0a680257719f085fa6881b70d9e06609808147e5c0055dc67013789ad045c366810 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515424f93a4d9324b92b4a1244811c46114440fe3acd8328bc2bca225c8d) (by decide +kernel)))
  have r421 : Good 421 :=
    certify 421 31825 (by decide +kernel)
      (chain (piece 421 31825 359113 18 0x859a41d20b6905e76da415a1368c45819a30e5f568831739a20b5fe68425775a0085f469c1c73d9f0660a804147e1d7055ae678187419d051af6741378d9b045fe76c0d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515424f93a4d9324b92b4a1244811c46114440fe3acd832cbd2c0a32608d) (by decide +kernel)))
  have r422 : Good 422 :=
    certify 422 54496 (by decide +kernel)
      (chain (piece 422 54496 359966 11 0x21769474819a517dd969457841a411e15690397ada30ca0b688297a1a2091c66a821821a206db66801a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 137 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515424f93a4d9324b92b4a1244811c46114440fe3acd832cbd2c0a32608d) (by decide +kernel)))
  have r423 : Good 423 :=
    certify 423 32495 (by decide +kernel)
      (chain (piece 423 32495 360819 19 0x21569875845a6179d569857845a511e16694397b1a40ca0c6ac297e1a308dcd688207c9a106dc26841983603051f976c156c5a0061d267c147e5ef046097ac107519d046007940d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 138 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455093e4e9364cd304b129495214751b45d1342cf8390d4318b82b09f2548d) (by decide +kernel)))
  have r424 : Good 424 :=
    certify 424 32294 (by decide +kernel)
      (chain (piece 424 32294 363368 18 0x865a71d61269c5e759a715e126984785da60e5f969431805b80a60769023739a8081f973c1b7d1a20660e810147e9a0056057c0116a5a004de76a8117019e041e97880d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 138 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455093e4e9364cd304b129495214751a45912418f4384d431cba2b8a02548e) (by decide +kernel)))
  have r425 : Good 425 :=
    certify 425 52217 (by decide +kernel)
      (chain (piece 425 52217 362525 12 0x861a81d6136a05e761a815e1369c47849a70e9f569832839ab0a5f86942373da4081f468c1b711a30660f81414 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 138 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455093e4e9364cd304b129495214791a45912418f4388d431cba2b8a02548d) (by decide +kernel)))
  have batch420 : Band 420 426 := by
    intro s hl hu
    interval_cases s
    · exact r420
    · exact r421
    · exact r422
    · exact r423
    · exact r424
    · exact r425
  have r426 : Good 426 :=
    certify 426 52318 (by decide +kernel)
      (chain (piece 426 52318 365934 12 0x861a91da196a45e765a915e156a047869a80e5fb69c31811a60a5f269823715a5085fa6a01c745a40661181814 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 138 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455093e4e9364cd304b129495214791a45912418f4388d431cba2b8a02548f) (by decide +kernel)))
  have r427 : Good 427 :=
    certify 427 52419 (by decide +kernel)
      (chain (piece 427 52419 365939 12 0x82daa1e2196a860791aa1621a6a44786da90e5fc6a031815ab0a5f869c23745a6081f76941b71da50661281c14 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 138 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455093e4e9364cd304b52a4992247d1b45d1342cf9394d531cba2b8a02548e) (by decide +kernel)))
  have r428 : Good 428 :=
    certify 428 40527 (by decide +kernel)
      (chain (piece 428 40527 367652 14 0x86dab1da166ac5f781ab15e176a847871aa0e5fd6a431819a80a5ef6a02475da7081f86981b721ad065fe69016741a404e0480410 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 138 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455093e4e9364cd304b52a4992247d1b45d1342cf9394d531cba2b8a02548f) (by decide +kernel)))
  have r429 : Good 429 :=
    certify 429 39176 (by decide +kernel)
      (chain (piece 429 39176 370227 18 0x861ac1de1d6b05f785ac15e0e6ac4885dab0f2036a832755aa0ba056a427791a908a196c41b751a706614824147b1d5059e86941582dfd045b469413815f1041da76011 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 138 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455093e4e9364cd304b52a4992247d1b45d1342cf9394d531cba2b8a025490) (by decide +kernel)))
  have r430 : Good 430 :=
    certify 430 52430 (by decide +kernel)
      (chain (piece 430 52430 371090 12 0x869ad1de1e6b45f789ad15e1a6b047861ac0e9fb6ac32855db0a6086a8267b5a9086076a01b729a8065f87a816 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 138 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455093f4ed374cd304b52a4992247d1b45d1342cf9394d531cba2b8a025490) (by decide +kernel)))
  have r431 : Good 431 :=
    certify 431 19393 (by decide +kernel)
      (chain (piece 431 19393 377987 31 0x21c6b878879ae181e86b85887dad11e196b43a7f1ac0ca167cc2985dab09de76ac22851a9071c36a41a825b5059cf69c1480dfd046177cc1076da50460a7940d729b7039ff7dc0c6c5a3039bd68c0d771db02dcc6840c6c1a102e0c7e409701b9029f27a4096c99f02a007140867d9d025c470c08 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 138 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455093f4ed374cd304b52a4992247d1b45d1342cf9394d531cba2b8a025491) (by decide +kernel)))
  have batch426 : Band 426 432 := by
    intro s hl hu
    interval_cases s
    · exact r426
    · exact r427
    · exact r428
    · exact r429
    · exact r430
    · exact r431
  have r432 : Good 432 :=
    certify 432 31842 (by decide +kernel)
      (chain (piece 432 31842 378864 19 0x21d6bc7887daf181e96bc58859ae1221b6d43c80dad0cdcc6b4307fdac0a5f96b02375dab081fd6a81b731aa065fa6a016751a804e097d010771aa045c069810759c103a0b8280c (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 139 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515424fd3b4dd334c12d4a9264891f46d1845111408f0378d3308b72a49e25491) (by decide +kernel)))
  have r433 : Good 433 :=
    certify 433 27206 (by decide +kernel)
      (chain (piece 433 27206 379741 22 0x879b01e21a6c0617a1b01661f6bc48871af0f2086b832759ae0be1f6b4257adac0860a6ac1b735ab065fb6d41673da9051bb6a413829f5041dd69c116f5a7041d76ec0e811f7031b16b00e811e702dd86f80c (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 139 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515424fd3c4e5354c92f4b129495214791a45912418f4388d431cba2bca326091) (by decide +kernel)))
  have r434 : Good 434 :=
    certify 434 30879 (by decide +kernel)
      (chain (piece 434 30879 380618 19 0x21f6c478885b1181e46c459885b01221e6c03c7f9af0cdce6bc30881ae0a1ef6b422859ac071d56b0197f1bd059cf6a815715aa04e0c7d410775aa045c06b010775b3039a869c0f (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 140 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655895f56d5754d4f52d47511414f53a4d9334c12d4a9264891f46d1845111408f0378d3308b72a49d25491) (by decide +kernel)))
  have r435 : Good 435 :=
    certify 435 21457 (by decide +kernel)
      (chain (piece 435 21457 381495 29 0x21b6c87988db2185e66c85a885b11260d6c43d855b00cdcf6c030809af0a5f76bc2477dae082006b41b73dad065fe6d416719ab055c66ac13835fb041e36a4116fda8041d86dc0e7fdf7031b169c0e705a6035d06940c6d1a502e117f409711b9029f27a4096c9ac02a107cc08 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 140 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655895f56d5754d4f52d47511414f53a4d9334c12d4a9264891f46d1845111408f0380d431cba2bca326091) (by decide +kernel)))
  have r436 : Good 436 :=
    certify 436 24628 (by decide +kernel)
      (chain (piece 436 24628 382372 27 0x2226cc78879b3185eb6cc5984db212a0f6c83e845b10d5d36c431841bc0a60c6c02376daf082016d41b729ae06a056b017739b4051c66ac13835f7041df6a811701b7042067a40d739c303a0d7880c7cde002dd16e80c725ac02ddd7600a6a1a602e1283009 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 140 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655895f56d5754d4f52d47511414f53a4d9334c12d4a9264891f46d1845111408f0378d3308b72a89d25491) (by decide +kernel)))
  have r437 : Good 437 :=
    certify 437 40922 (by decide +kernel)
      (chain (piece 437 40922 383249 16 0x88db41e2256d06079db4166256cc48829b30f6146c834755b20c2056c4297fdb108ddc6c0207edaf071d86bc19801b5059cf6b4146fdac04e0e81810 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 140 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655895f56d5754d4f52d47511414f53a4dd344c52e4ad28495214791a45912418f538cd431cba2c0a326091) (by decide +kernel)))
  have batch432 : Band 432 438 := by
    intro s hl hu
    interval_cases s
    · exact r432
    · exact r433
    · exact r434
    · exact r435
    · exact r436
    · exact r437
  have r438 : Good 438 :=
    certify 438 24009 (by decide +kernel)
      (chain (piece 438 24009 385878 29 0x2276d478899b5181e86d459899b4122236d03c7b1b30d9e76cc30819d30a6046c825781b108a1b7741c791b006dd36c0197e1e405dee6b81676dad04e0f7e410785c6046137f80e7c5aa03db66b40e7d1e4031b96a40d74dba031c96b00b775da029aa6a00b85600025c77140a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 140 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655895f56d5754d4f52d47511414f53a4dd344c52e4ad28495214791a45d13430fa3a0d7320bc2bca326092) (by decide +kernel)))
  have r439 : Good 439 :=
    certify 439 41475 (by decide +kernel)
      (chain (piece 439 41475 386759 19 0x2286d8788a1b6181e96d85989db5122246d43c80db40cdd46d03081db30a6016cc23779b2081fd7581c775b106dd46c419809b5059cf6bc14705b804e1d848106c1ae04e1083410 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 141 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56a5996257d5c561545414c521455093f4f1394d5324bd2c4a5264891f46d1845111408f0378d3308b72a89d25492) (by decide +kernel)))
  have r440 : Good 440 :=
    certify 440 25228 (by decide +kernel)
      (chain (piece 440 25228 388520 26 0x891b71e6296dc617c1b7166286d848839b60f6176d434761b50c1cb6d42e84db409df16cc22879b2071dc6c81988a14051f77ac16789b005dca6c01572daf04e127ec1078dae045e96b00f805e6031f77900b755ba031fd7b80a6f1ac02ddd7700a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 141 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56a5996257d5c561545414c521455093f4f1394d5324bd2c4a52648d204751a45d13430fb3a0d7320bc2c0a326093) (by decide +kernel)))
  have r441 : Good 441 :=
    certify 441 21715 (by decide +kernel)
      (chain (piece 441 21715 391167 32 0x8a1b81e6256e0627b1b816e246dc4a855b70fa0f714367c1b60c5d76d82e83db50a1e16d424769b40860c6cc1c775ba0660d6d41673db1051c36c01384dfc041e46e01180df3039e670c0f741b7039ff7dc0c6c5ad039c76d40d7c5e702dad6b00d75dab031ba6ac0b86603025c96e40a7c9e9026177e408 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 142 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a9665895f571585515053148515424fd3c4e5364cd304b52a49d244851e46d1845111408f0378d3308b72a89d25494) (by decide +kernel)))
  have r442 : Good 442 :=
    certify 442 40211 (by decide +kernel)
      (chain (piece 442 40211 400894 17 0x2286e47b88db9195f16e45c895b812e246e03e861b70d5e56dc3082db60a6056d823759b50861573c1b795ba06a146c817731b20561b82c11701b104e147f410 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 141 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56a5996257d5c561545414c521455093f4f1394d9334c12d4a927491214791b46114445023c0de34cc22dcaa27495) (by decide +kernel)))
  have r443 : Good 443 :=
    certify 443 42028 (by decide +kernel)
      (chain (piece 443 42028 401801 16 0x8a5ba1ee246e8657c9ba172236e44c851b9102206e0377c5b80c20c6dc29801b7091dc6d82183db5071d06d41a839bd05de16cc14715b204e1585010 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 142 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a9665895f571585515053549519435013c4e5364cd304b52a49d244851e46d1845111408f137cd431cba2bca326495) (by decide +kernel)))
  have batch438 : Band 438 444 := by
    intro s hl hu
    interval_cases s
    · exact r438
    · exact r439
    · exact r440
    · exact r441
    · exact r442
    · exact r443
  have r444 : Good 444 :=
    certify 444 25192 (by decide +kernel)
      (chain (piece 444 25192 402708 29 0x22a6ec7b895bb195f46ec5c895ba132296e83e869b90d5e76e430835de0a6116e025759b808dd86dc21861b606dd96d4197f9b405dd76d014719b304e177fc1079db2045c86c410789b0039f77c40c715af035ea79c0b761ba031fd7b80a6f1b702de97800a6c1ad02e1b86009 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 142 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a9665895f571585515053549519435013c4e5364cd304b52a49d244851e46d1845111408f137cd431cba2bca326495) (by decide +kernel)))
  have r445 : Good 445 :=
    certify 445 30683 (by decide +kernel)
      (chain (piece 445 30683 403615 21 0x2276f07c8adbc195f56f05c8a5bb12e276ec3e86dba0d5e86e830839c30a6146e423725b8089d36e020831b706dda6d8197fdbd05dd76d4157e9b304a227dc0e7a9d903e047c80d759b7039ff7dc0c (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 142 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a9665895f571585515053549519435013c4e5364cd304b52a49d244851e46d1845111408f137cd431cba2bca326495) (by decide +kernel)))
  have r446 : Good 446 :=
    certify 446 40527 (by decide +kernel)
      (chain (piece 446 40527 404522 18 0x8b5bd1ee286f46578dbd17a2c6f04e8adbc0fdf66f03981dbb0ca296e829829ba08dca6e422895fa072027781b7d1b8069c66dc19801b605dd96d8147c9c804a0280410 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 143 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5725b96b5a1645855e56d5754d4f53149519435013c4e5364cd304b52b4a1254891f46d1845913430fb3a4d8330be2cca526895) (by decide +kernel)))
  have r447 : Good 447 :=
    certify 447 35855 (by decide +kernel)
      (chain (piece 447 35855 405429 17 0x22a6f87c8a1be199fc6f85c8adbd12e2a6f43e879bc0d62870c2a83dbb095ea72822851b9075f66e41a71db8066016f41775db7055d36d813779b504a247e40e (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 144 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e9775cd6f5ad68591615795c565555494f53149519435013c4e5364cd304b52a49d244851e46d1845111408f137cd431cba2c0a326495) (by decide +kernel)))
  have r448 : Good 448 :=
    certify 448 40584 (by decide +kernel)
      (chain (piece 448 40584 406336 16 0x8bdbf1ee2a6fc657e1bf1722c6f84b8adbe0fa1f6f4358a5f30aa106f029819bc0921c7181d815ba06a1472417791c4055cd6e01472db704ddf72012 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 144 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e9775cd705b1695956257d5c565555494f53149519435013c4e5364cd304b52a49d244851e46d1845111408f137cd431cba2bca326495) (by decide +kernel)))
  have r449 : Good 449 :=
    certify 449 30683 (by decide +kernel)
      (chain (piece 449 30683 407243 21 0x2317007b881c019e047005c8adbf1322f6fc3e881be0d62a7b82a82dbd0a60d6f023859bb075e26ec1b779ba0660373c177a9b9055d56e013781b7049d76dc11739b6041da70c0f741b7039ff7dc0c (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 144 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e9775cd705b1695956257d5c565555494f53149519435013c4e9374d1314b92b4a1254891f46d1845111408f137cd431cba2bca326495) (by decide +kernel)))
  have batch444 : Band 444 450 := by
    intro s hl hu
    interval_cases s
    · exact r444
    · exact r445
    · exact r446
    · exact r447
    · exact r448
    · exact r449
  have r450 : Good 450 :=
    certify 450 40843 (by decide +kernel)
      (chain (piece 450 40843 409950 16 0x8a1c11fa3370466801c11722f7004b875c00fe2a6fc367a5bf0c62173429869be091e46f42185dbc071e66ec19839c1059d36e815801cb04a0681410 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 144 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5ed785d1715b56a59d635815d569565494f53149519435013d4e9374d1314b92b4a1254891f46d1845111408f137cd431cba2bca326496) (by decide +kernel)))
  have r451 : Good 451 :=
    certify 451 30683 (by decide +kernel)
      (chain (piece 451 30683 409057 22 0x8cdc21ee167086a7e5c217e317044f8bdc11061d700387d1c00ca2f6fc2983dd308de471022781be082136f41b785bc0660678c177b5bb059cd6ec15805b9049d96e411811fd039f07500f789b7039ff7dc0c (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 144 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a9a66899e669966498e629866097e5e9775cd705b1695956257d5c565555494f53149519435013d4e9374d1314b92b4a1254891f471194551241cf5390d5320bc2c4a326495) (by decide +kernel)))
  have r452 : Good 452 :=
    certify 452 40584 (by decide +kernel)
      (chain (piece 452 40584 409964 14 0x8d1c31ee2f70c657f5c3172317084b881c20fe2c704367adc10c6237002982dbf091e56fc21869be072256f0187a1bc0560272012 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 145 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5aa699a26799a659926398b61d835fd7c5e5755c96e5ad68591615795b561555494f53149519435013d4e9374d1314b92b4a1254891f471194551241cf5390d5320bc2c0a326495) (by decide +kernel)))
  have r453 : Good 453 :=
    certify 453 31293 (by decide +kernel)
      (chain (piece 453 31293 412683 21 0x22f7107d8d1c419a037105c8cdc312e3170c3e895c20d5e670831895c10a60c70024869bf07a046fc1a81dd3061ee6f41673dbd056036ec12771bb046067fc0e731ba041df70c0f741b903a028040c (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 146 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a9a66899e66d9764d8f63189615815f97b5e1745c56d5a967591615795b561555494f53149519435013d4e9374d1314b92b4a1254891f471194551241cf5390d6320bc2c0a326496) (by decide +kernel)))
  have r454 : Good 454 :=
    certify 454 30500 (by decide +kernel)
      (chain (piece 454 30500 413594 19 0x2357147c8d9c5195ff7145c8d1c412e327103e899c30d6317142a845c2095f17042280dcc079fc7001b791bf065f76f8187a9be05605720128b20c03e1b8000e7c9ba03e117d00c (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 146 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a9a66899e66d9764d8f63189615815f97b5e1745c56d5a967591615795b561555494f53149519435013d4e9374d1314b92b4a1254891f471194551241cf5390d5320bc2c0a326496) (by decide +kernel)))
  have r455 : Good 455 :=
    certify 455 30683 (by decide +kernel)
      (chain (piece 455 30683 418145 22 0x8d9c61f6367186680dc6176377144b8d1c50fa20710368c1cb0ae2270c257c9c208a0b7101d7b1c106de5700197e1cd061fa6fc1576dbe04de770012785bd046098040e739bc041e17540f78dc503a107dc0c (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 146 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a9a66899e66d986519063189615825fd7c5e5765cd705b1695956257d5c565555494f53149519435013d4e9374d1314b92b4a1254891f4711945913434fe3b0da344c22dcaa27897) (by decide +kernel)))
  have batch450 : Band 450 456 := by
    intro s hl hu
    interval_cases s
    · exact r450
    · exact r451
    · exact r452
    · exact r453
    · exact r454
    · exact r455
  have r456 : Good 456 :=
    certify 456 30622 (by decide +kernel)
      (chain (piece 456 30622 419064 21 0x23871c7d8c1c71a1fa71c5e8c5c613e2c7184284dc60e6077143388dc40aa10710257d1c308a0c7181d815c906a12700187b1c005607720128b21e03ddd6f41182602039ce6f410789bc03e147d80c (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 147 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b5aa699a26799b661946418c625856097f5f1795d9735c16c5a56658d605755a55d545454e52d48515424fd3c4e5364cd304b52a49d244851e46d1845512420f6390d6320bc2c0a326497) (by decide +kernel)))
  have r457 : Good 457 :=
    certify 457 36565 (by decide +kernel)
      (chain (piece 457 36565 419983 19 0x2397207d8e5c819a067205d8a9c71363671c3f8b9c60de3672c2b889c5095f571022819c3079f270c1b88dcd061fa704158ba10045ed7581284a0c041d26fc12781be0460a80c0e (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 147 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b26bdac6a5a56859d669966498e62d8760d7f5f1795d9735c16c5a56658d605755a55d545454e52d48515424fd3c4e5364cd304b52a49d244851e46d1845111408f137cd431cba2bca326497) (by decide +kernel)))
  have r458 : Good 458 :=
    certify 458 43165 (by decide +kernel)
      (chain (piece 458 43165 420902 16 0x8e9c91f63a7246681dc91762b7204d8ddc80fe1d74c38825c70ca3871829849c5092277181d7b9c406e247d818825fc05e0670816775c1051fe79412 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 149 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b26bdac6a5a56859e66d98651916358a61d846057e5ed785d5725b96b5a1655895f57159559535414d52947511414f93b4e1354c92f4b129499234811d4691745111408f137cd431cba2bca326497) (by decide +kernel)))
  have r459 : Good 459 :=
    certify 459 36707 (by decide +kernel)
      (chain (piece 459 36707 426411 17 0x2387287f8ddca1a6027285e8d5c913e2f724428c1c80e1fd720328e5c70a61371824885c5079f47141b7a5c40660f70c1779dc2051ff70412789c00460c8140e (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 150 0xc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd769d674dcf72dc770dbf6f1b96d9b36c1ad6a9a768d9f67199655926398b621846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515424fd3c4e5364cd304b92b4a1254891f4711945913434fe3b0da344c22e0ad28098) (by decide +kernel)))
  have r460 : Good 460 :=
    certify 460 36778 (by decide +kernel)
      (chain (piece 460 36778 427340 18 0x8e9cb1fe3372c6a825cb17a367284f8e9ca10628724387f9c90ca3a7542981dc8095f871c22845c6075ee7181b89dc4061f0710158c613045f0720128b20c03e1b8180e (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 153 0x309c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab6a9a96a1a7699a5691a3689a16819f6799d6719b66999661976599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f27b9eb79de3781dd769d674dd0731c9715c26fdbc6e5b66cdb06b5aa69da46859e66d98655926398b621856097f5f1795d9735c16d5a967591615795b561555494f53149519435013d4e9374d1314b92b4a1254891f4711945913434fe3b0da344c22e0ae28498) (by decide +kernel)))
  have r461 : Good 461 :=
    certify 461 36778 (by decide +kernel)
      (chain (piece 461 36778 428269 21 0x236730808f9cc1a6057305e8ddcb13e3b72c418a5ca0e1f3728338a5c90aa16724257a1c808e1d7281e7e5c706e28734187e9c50563385c11729c404ded7641285610041d570c1289a0903e188180e (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x309c1b03c02fdbeaf7bd2f1bbaebba2e5b8adfb72d9b5ad3b42cdb2ac7b12c1afabbae2b5acaafab2a9a9aa3a829da6a97a5291a3a8ba2285a0a7f9f2799da739c26d9aa679926197a5b9625594a4f9324991a439023d8ea378d2318ba2b8a22588a1f8721985a138420d82a07812017f9fb7e1f57c9ef7b1e9799e3781dd769d7751d1739cb721c5709bf6f1b96d9b36c1ad6a9a7691a16799b661956498f63189619836017d5e9775d1715b96b5a1655895f57159559535414d52947511414f93b4e1354c92f4b129499234811d4691745111408f1380d431cbb2bca326498) (by decide +kernel)))
  have batch456 : Band 456 462 := by
    intro s hl hu
    interval_cases s
    · exact r456
    · exact r457
    · exact r458
    · exact r459
    · exact r460
    · exact r461
  have r462 : Good 462 :=
    certify 462 36849 (by decide +kernel)
      (chain (piece 462 36849 429198 19 0x23c7347f8edcd1a6007345f8e9cc14238730428d1cb0e1f472c338a9ca0aa12728267fdc908a1374c1d7d5c8071f471c19801c6061f3718158d223045ff720128b20c03e1b81c0e (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x309c1b03c02fdbeaf7bd2f1bbaebba2e5b8adfb72d9b5ad3b42cdb2ac7b12c1afabbae2b5acaafab2a9a9aa3a829da6a97a5291a3a8ba2285a0a7f9f2799da739c26d9aa679926197a5b9625594a4f9324991a439023d8ea378d2318ba2b8a22588a1f8721985a138420d82a07812017f9fb7e1f57c9ef7b1e9799e3781dd769d7751d1739cb721c5709bf6f1b96d9b36c1ad6a9a7691a16799b661956498f63189619836017d5e9775d1715b96b5a1655895f57159559535414d52947511414f93b4e1354c92f4b129499234811d4691745111408f1380d431cbb2bca326498) (by decide +kernel)))
  have r463 : Good 463 :=
    certify 463 36920 (by decide +kernel)
      (chain (piece 463 36920 430127 20 0x8f5ce1fe3c7386981dce17a35734508b5cd10e217343a849cc0d22173c2c8b1cb095ea7282387dc9079f87241b779cc06a1673418779c705de2718158d216045f271412799c4046118200e (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x309c1b03c02fdbeaf7bd2f1bbaebba2e5b8adfb72d9b5ad3b42cdb2ac7b12c1afabbae2b5acaafab2a9a9aa3a829da6a97a5291a3a8ba2285a0a7f9f2799da739c26d9aa679926197a5b9625594a4f9324991a439023d8ea378d2318ba2b8a22588a1f8721985a138420d82a07812017f9fb7e1f57c9ef7b1e9799e3781dd769d7751d1739cb721c5709bf6f1b96d9b36c1ad6a9a7691a16799b661956498f63189619836017d5e9775d1715b96b5a1655895f57159559535414d52947511414f93b4e1354c92f4b129499234811d4691745111408f1380d431cbb2bca326498) (by decide +kernel)))
  have r464 : Good 464 :=
    certify 464 43254 (by decide +kernel)
      (chain (piece 464 43254 434768 16 0x8fdcf2023c73c6a835cf17a36738508b9ce10e297343983dcd0ce2d7302a851cc099f072c238a1ca075f37281b8b1c8061f571c158d617045f379812 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x309c1b03c02fdbeaf7bd2f1bbaebba2e5b8adfb72d9b5ad3b42cdb2ac7b12c1afabbae2b5acaafab2a9a9aa3a829da6a97a5291a3a8ba2285a0a7f9f2799da739c26d9aa679926197a5b9625594a4f9324991a439023d8ea378d2318ba2b8a22588a1f8721985a138420d82a07812017f9fb7e1f57c9ef7b1e9799e3781dd769d7751d1739cb721c5709bf6f1b96d9b36c1ad6a9a7691a16799b661956498f63189619836017d5e9775d1715b96b5a1655895f57159559535414d52947511414f93b4e1354c92f4b129499234811d4691745111408f1380d5324bd2cca626c99) (by decide +kernel)))
  have r465 : Good 465 :=
    certify 465 37062 (by decide +kernel)
      (chain (piece 465 37062 435705 20 0x901d02023d7406a839d017a3c73c4f901cf1061573839841ce0ce2e7342a855cd099f2730238a5cb075f472c1b7c1ca06616724177b9c8051db720137c5c704a2b8340f739c6046138280e (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445023c4e0350c72ecaf28c99) (by decide +kernel)))
  have r466 : Good 466 :=
    certify 466 43432 (by decide +kernel)
      (chain (piece 466 43432 438506 16 0x8edd120a427446c855d117a3e7404f909d01063073c38811cf0ca237382a871ce095ff73422861d8076027301b7c5cb06617728177bdc9052077a012 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445023c4e0350c72ecaf28c9a) (by decide +kernel)))
  have r467 : Good 467 :=
    certify 467 44426 (by decide +kernel)
      (chain (piece 467 44426 437579 18 0x901d22063f7486b851d217a3f7444f90dd11063174038815d00ca1a73c2b89dcf095ef738238b1cd075f67341b7c9e7066247341879ddc059ef728158e61a045cd72813 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x309c1b03c02fdbeaf7bd2f1bbaebba2e5b8adfb72d9b5ad3b42cdb2ac7b12c1afabbae2b5acaafab2a9a9aa3a829da6a97a5291a3a8ba2285a0a7f9f2799da739c26d9aa679926197a5b9625594a4f9324991a439023d8ea378d2318ba2b8a22588a1f8721985a138420d82a07812017f9fb7e1f57c9ef7b1e9799e3781dd769d7751d1739cb721c5709bf6f1b96d9b36c1ad6a9a7691a16799b661956498f63189619836017d5e9775d1715b96b5a16558d605755a55d545454e52d48515424fd3c4e5364cd304b52a49d244851e46d1845512420f7398d7324bd2cca626c99) (by decide +kernel)))
  have batch462 : Band 462 468 := by
    intro s hl hu
    interval_cases s
    · exact r462
    · exact r463
    · exact r464
    · exact r465
    · exact r466
    · exact r467
  have r468 : Good 468 :=
    certify 468 37275 (by decide +kernel)
      (chain (piece 468 37275 440388 19 0x23d74c82915d31b21774c5e901d213e44748418c9dc0e207744338a1d00ae2874025805cf08a1a7381d7ddce06df37341981dcc061f972c15755cb05209728128be1003e1f8340e (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x309c1b03c02fdbeaf7bd2f1bbaebba2e5b8adfb72d9b5ad3b42cdb2ac7b12c1afabbae2b5acaafab2a9a9aa3a829da6a97a5291a3a8ba2285a0a7f9f2799da739c26d9aa679926197a5b9625594a4f9324991a439023d8ea378d2318ba2b8a22588a1f8721985a138420d82a07812017f9fb7e1f57c9ef7b1e9799e3781dd769d7751d1739cb721c5709bf6f1b96d9b36c1ad6a9a7691a16799b661956498f63189619836017d5e9775d1715b96b5a1655895f57159559535414d52947511414f93b4e1354c92f4b129499234811d469174511140cf2388d5320bd2cca626c9a) (by decide +kernel)))
  have r469 : Good 469 :=
    certify 469 37346 (by decide +kernel)
      (chain (piece 469 37346 441329 23 0x24475081909d41ae167505e905d313e4574c41865d20e614748338a5d10ae29744257add00922d73c1e7fdd206de87381a775ce0660873418779cd05de873015759cc05230870117e1cb04a308740f771ca046188380e (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445033c8e2350c72ecaf28c9a) (by decide +kernel)))
  have r470 : Good 470 :=
    certify 470 44411 (by decide +kernel)
      (chain (piece 470 44411 445090 20 0x90dd520a3c7546d851d518246750518f5d410e3074c39855d30ce347482a885d2095ec744248d5d0075f97401b799da069e973c19825f106204738177a5cd055d7734148c61d045f97cc12 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445033c8e2350c82f4b32989b) (by decide +kernel)))
  have r471 : Good 471 :=
    certify 471 36917 (by decide +kernel)
      (chain (piece 471 36917 446037 21 0x24275883901d61b61f7585f915d51424375442879d40ea1a750348e5d30aa2274c258e5d107e157441b79de3069f374019829cf061e973c167adce05233878117e9cd04a338600f8a21003a3089c0d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445033c8e2350c82f4b32989b) (by decide +kernel)))
  have r472 : Good 472 :=
    certify 472 44589 (by decide +kernel)
      (chain (piece 472 44589 446984 17 0x24675c828fdd71b62075c5f919d61424475842901d50e1ff754338d9d40aa1d75026901de07e1c7481c7bdd106a1c740187add0059ec73c148d21f045fb7d412 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4f1394d9334c12d4a927491214791b46115449083dce735cc92f4b32989b) (by decide +kernel)))
  have r473 : Good 473 :=
    certify 473 43165 (by decide +kernel)
      (chain (piece 473 43165 450769 17 0x2487608390dd81b6217605f91dd71423975c438d1d60e615758348f1d50aa24754258edd307e1874c1b7a5d206a1d744187b1d1059ed740148d62f0460a79412 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445033c8e2350c82f4b32989c) (by decide +kernel)))
  have batch468 : Band 468 474 := by
    intro s hl hu
    interval_cases s
    · exact r468
    · exact r469
    · exact r470
    · exact r471
    · exact r472
    · exact r473
  have r474 : Good 474 :=
    certify 474 46965 (by decide +kernel)
      (chain (piece 474 46965 451722 17 0x24976483911d91b61876460905d814a3a760458f1d70ee0975c3791dd60b22e77026809d508e347501d7f5d406dea74c1a879d2061e4748177b9d1055db74414 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x309c1b03c02fdbeaf7bd2f1bbaebba2e5b8adfb72d9b5ad3b42cdb2ac7b12c1afabbae2b5acaafab2a9a9aa3a829da6a97a5291a3a8ba2285a0a7f9f2799da739c26d9aa679926197a5b9625594a4f9324991a439023d8ea378d2318ba2b8a22588a1f8721985a138420d82a07812017f9fb7e1f57c9ef7b1e9799e3781dd769d7751d1739cb721c5709bf6f1b96d9b36c1ad6a9a7691a16799b661956498f63189619836017d5e9775d1715b96b5a1655895f57159559535414d52947511414f93b4e1354c92f4b129499234811d469174511140cf338cd5320bd2cca72749c) (by decide +kernel)))
  have r475 : Good 475 :=
    certify 475 30503 (by decide +kernel)
      (chain (piece 475 30503 452675 29 0x24a768838f1da1ba2276860909d914a3b76445921d80e617760348f9d70aa2675c258f5e407dfe7541d7fdd506deb7501a87dfa0620d74c177bdd2055dc748148e2220463e87410785d104a0c79c108fe27035d473c1088a0f035e47640f811de0361f8380b741cd0360c8140b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x309c1b03c02fdbeaf7bd2f1bbaebba2e5b8adfb72d9b5ad3b42cdb2ac7b12c1afabbae2b5acaafab2a9a9aa3a829da6a97a5291a3a8ba2285a0a7f9f2799da739c26d9aa679926197a5b9625594a4f9324991a439023d8ea378d2318ba2b8a22588a1f8721985a138420d82a07812017f9fb7e1f57c9ef7b1e9799e3781dd769d7751d1739cb721c5709bf6f1b96d9b36c1ad6a9a7691a16799b661956498f63189619836017d5e9775d1715b96b5a1655895f57159559535414d52947511414f93b4e1354c92f4b129499234811d4691745111410f338cd5320bd2cca72749c) (by decide +kernel)))
  have r476 : Good 476 :=
    certify 476 36515 (by decide +kernel)
      (chain (piece 476 36515 460292 23 0x24976c84921db1ba2376c6090dda14a4576844901d90e618764348fdd80aa22760269160607e227581d801d606dec7541a881fd06210814177cdd4061ef7501679dd3055dd74c148e623045ff74812835d0042248840d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x309c1b03c02fdbeaf7bd2f1bbaebba2e5b8adfb72d9b5ad3b42cdb2ac7b12c1afabbae2b5acaafab2a9a9aa3a829da6a97a5291a3a8ba2285a0a7f9f2799da739c26d9aa679926197a5b9625594a4f9324991a439023d8ea378d2318ba2b8a22588a1f8721985a138420d82a07812017f9fb7e1f57c9ef7b1e9799e3781dd769d7751d1739cb721c5709bf6f1b96d9b36c1ad6a9a7691a16799b661956498f63189619836017d5e9775d1715b96b5a1655895f57159559535414d52947511414f93b4e1354c92f4b129499234811d4691745112420f73a0d8334c02dcaa27c9d) (by decide +kernel)))
  have r477 : Good 477 :=
    certify 477 47268 (by decide +kernel)
      (chain (piece 477 47268 461259 17 0x24b7708491ddc1be2677060901db14e4c76c44909da0e60e7683590dd90ae33760257e1d808e3075c1e801d7071f47681a899d5061f0754167a1d4055de75014 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445033cce3354c82f4b329c9d) (by decide +kernel)))
  have r478 : Good 478 :=
    certify 478 47369 (by decide +kernel)
      (chain (piece 478 47369 462226 17 0x24c77484929dd1ba2577460919dc14a487704490ddb0e60f76c35911da0ae2e76826801d908e317601e825d806dee75c1a88dd6061f1758167a5d5055df75414 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445033cce3354c82f4b329c9d) (by decide +kernel)))
  have r479 : Good 479 :=
    certify 479 47470 (by decide +kernel)
      (chain (piece 479 47470 463193 17 0x24d7788492dde1ba2777860909dd14e4e774448f5dc0ea1777035915db0ae2f76c26921dc07e1a7641c7d9e1069f17601984dd7061f275c167a9d6055e075814 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445033cce3354c82f4b329c9d) (by decide +kernel)))
  have batch474 : Band 474 480 := by
    intro s hl hu
    interval_cases s
    · exact r474
    · exact r475
    · exact r476
    · exact r477
    · exact r478
    · exact r479
  exact (mergeBand (mergeBand (mergeBand batch420 batch426) (mergeBand batch432 (mergeBand batch438 batch444))) (mergeBand (mergeBand batch450 batch456) (mergeBand batch462 (mergeBand batch468 batch474))))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 1600000000 in
private theorem block480 : Band 480 540 := by
  have r480 : Good 480 :=
    certify 480 48278 (by decide +kernel)
      (chain (piece 480 48278 464160 17 0x24e77c84935df1ba2877c6090dde14e467784593ddd0e6117743591ddc0ae3676c25909de07e1c7681c7ddd9069e876419851d8061f3760168e22e049ec77814 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x309c1b03c02fdbeaf7bd2f1bbaebba2e5b8adfb72d9b5ad3b42cdb2ac7b12c1afabbae2b5acaafab2a9a9aa3a829da6a97a5291a3a8ba2285a0a7f9f2799da739c26d9aa679926197a5b9625594a4f9324991a439023d8ea378d2318ba2b8a22588a1f8721985a138420d82a07812017f9fb7e1f57c9ef7b1e9799e3781dd769d7751d1739cb721c5709bf6f1b96d9b36c1ad6a9a7691a16799b661956498f63189619836017d5e9775d1715b96b5a1655895f57159559535414d52947511414f93b4e1354c92f4b129499234811d4691745112420f73a0d8334c02dcaa27c9d) (by decide +kernel)))
  have r481 : Good 481 :=
    certify 481 47672 (by decide +kernel)
      (chain (piece 481 47672 465127 17 0x25078084939e01ba2978060929df14a4277c45921de0ea197783590ddd0b2367742692df007e0b76c1d815da06df07681a899d9061f4760167add8055e276014 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445033cce3354c82f4b329c9d) (by decide +kernel)))
  have r482 : Good 482 :=
    certify 482 47773 (by decide +kernel)
      (chain (piece 482 47773 466094 18 0x945e12124f7846e8a9e11824b78052935e01124879039865df0d6497782b89dde09e0f7cc238e5de07e1c7701c7e9db069ea76c19859da061f5764167b1d9055e376414 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445043cce3354c82f4b329c9d) (by decide +kernel)))
  have r483 : Good 483 :=
    certify 483 47874 (by decide +kernel)
      (chain (piece 483 47874 468993 19 0x25478884941e21ba2b7886091de114e5378444905e00ea1b78035929df0ae3477826811de08e3f7741d801dd071fb79c1a92a4705de67701a8a1db061f6784167d1da055e476814 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x309c1b03c02fdbeaf7bd2f1bbaebba2e5b8adfb72d9b5ad3b42cdb2ac7b12c1afabbae2b5acaafab2a9a9aa3a829da6a97a5291a3a8ba2285a0a7f9f2799da739c26d9aa679926197a5b9625594a4f9324991a439023d8ea378d2318ba2b8a22588a1f8721985a138420d82a07812017f9fb7e1f57c9ef7b1e9799e3781dd769d7751d1739cb721c5709bf6f1b96d9b36c1ad6a9a7691a16799b661956498f63189619836017d5e9775d1715b96b5a1655895f57159559535414d52947511414f93b4e1354c92f4b129499234811d4691745112420f73a0d8334c12dcaa27c9e) (by decide +kernel)))
  have r484 : Good 484 :=
    certify 484 47975 (by decide +kernel)
      (chain (piece 484 47975 469964 16 0x939e32165378c708b1e31865478852919e21164c7843a875e10d64b7802b8d5df09a4d7781f871de071fc7741a8a5dc061f776c167b9db055e576c14 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445043cce3354c82f4b329c9e) (by decide +kernel)))
  have r485 : Good 485 :=
    certify 485 36917 (by decide +kernel)
      (chain (piece 485 36917 473845 19 0x25379085955e41c22d79061955e314a5078c4492de20e61778835935e10ae2b81827845e509a0b78023905df076097781b7d1de06a2b774188b1db04e0676c12861e70423f89c0d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445043cce3354c82f8b429c9f) (by decide +kernel)))
  have batch480 : Band 480 486 := by
    intro s hl hu
    interval_cases s
    · exact r480
    · exact r481
    · exact r482
    · exact r483
    · exact r484
    · exact r485
  have r486 : Good 486 :=
    certify 486 48112 (by decide +kernel)
      (chain (piece 486 48112 474822 16 0x92de521a54794728c9e518a5579054941e41164e78c3a87de30d64979c2c8c5e20a21278424925e00760b77c1b7d5df069ef77c1986dde0622d7c013 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445043cce3354c82f4b329c9f) (by decide +kernel)))
  have r487 : Good 487 :=
    certify 487 37051 (by decide +kernel)
      (chain (piece 487 37051 475799 24 0x955e621657798708bde61865779452925e5116507903a861e40da5278c2c8b1e30a21478824929e1076047801c7f9e0069f078019942440561179018801de05a107741392a29041eb77412869e70423f8d00d77ddb042318a40d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445043cce3354c82f4b329c9f) (by decide +kernel)))
  have r488 : Good 488 :=
    certify 488 65369 (by decide +kernel)
      (chain (piece 488 65369 486536 13 0x25879c87961e71ca3579c6295de61525279845945ed0ea1e79437939e40b63d7902783de3092437881e851e106df87cc1a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354b521455093f4f1394d9334c12d4a927491214791b46115449083e0e8360ce300b72a8a2) (by decide +kernel)))
  have r489 : Good 489 :=
    certify 489 36917 (by decide +kernel)
      (chain (piece 489 36917 480687 23 0x2537a086961e81ca367a062961e71525379c45939e60ee1e7983692de50b6387f428835e409a3e78c20845e30760e7881b7e5e2069f278819879e10623177c139364b0420a7781286e020422d8900f7ede70423f89c0d (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445043cce3354c92f4b329ca0) (by decide +kernel)))
  have r490 : Good 490 :=
    certify 490 48112 (by decide +kernel)
      (chain (piece 490 48112 481670 19 0x2547a486931e91d23b7a464939e815a4d7a048929e80f62879c38945f00be377d8298ade50964f82c1f8a1e40760f78c1b7e9e3069f378c1987df2062057b0177d9e105a137c013 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x309c1b03c02fdbeaf7bd2f1bbaebba2e5b8adfb72d9b5ad3b42cdb2ac7b12c1afabbae2b5acaafab2a9a9aa3a829da6a97a5291a3a8ba2285a0a7f9f2799da739c26d9aa679926197a5b9625594a4f9324991a439023d8ea378d2318ba2b8a22588a1f8721985a138420d82a07812017f9fb7e1f57c9ef7b1e9799e3781dd769d7751d1739cb721c5709bf6f1b96d9b36c1ad6a9a7691a16799b661956498f63189619836017d5e9775d1715b96b5a1655895f57159559535414d52947511414f93b4e5364cd304b52a49d244851e46d1845512420f83a8d9344c32e0ae288a0) (by decide +kernel)))
  have r491 : Good 491 :=
    certify 491 42720 (by decide +kernel)
      (chain (piece 491 42720 486581 18 0x969ea21a5a7a8728d9ea18e587a45596de9116547a03a891e80d65479c2b8f5e609a567941f801e5076107901b7ede4069f479019881e3062337841393e2d041ef78012 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e535cca2f8b429ca1) (by decide +kernel)))
  have batch486 : Band 486 492 := by
    intro s hl hu
    interval_cases s
    · exact r486
    · exact r487
    · exact r488
    · exact r489
    · exact r490
    · exact r491
  have r492 : Good 492 :=
    certify 492 65762 (by decide +kernel)
      (chain (piece 492 65762 487572 14 0x96deb21a5b7ac728ddeb18e407a857969ea1224c7a83d8a9e90e2537a02f93e220a23379c2695de607e017981d845e506dfc7d81a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e535cca2f8b429ca1) (by decide +kernel)))
  have r493 : Good 493 :=
    certify 493 43788 (by decide +kernel)
      (chain (piece 493 43788 488563 20 0x971ec21a5c7b0728e1ec18e5a7ac55939eb11e427ac3d8adea0e2597a42e931e90a25579c20855e7076127981b7f5e606a54938167c9e60662379418805e405a1678c1394a2f041f17b012 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e535cca2f8b429ca1) (by decide +kernel)))
  have r494 : Good 494 :=
    certify 494 48112 (by decide +kernel)
      (chain (piece 494 48112 489554 20 0x971ed21e5f7b4728e5ed18e5b7b05593dec11e437b03d8b1eb0e25a7cc2e8d9ea0a61e7a4258f5f00821f7a01d831e7071ef79c1b7f9e706a5593c167c9e70662479818809e505a177c013 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e535cca2f8b429ca1) (by decide +kernel)))
  have r495 : Good 495 :=
    certify 495 65500 (by decide +kernel)
      (chain (piece 495 65500 493515 14 0x969ee2225b7b8748ddee196547b457975ed122507b43d8b5ec0e25c7ac2e8b5eb0a61f7a825955f407e0f7a41d851e806dff7d01a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a927491214791b46115449093e8ea364d130cb82b8a2) (by decide +kernel)))
  have r496 : Good 496 :=
    certify 496 48112 (by decide +kernel)
      (chain (piece 496 48112 494512 21 0x25b7bc88971ef1d2387bc6597dee15a4f7b8498edee0fe2f7b43988ded0d65a7b02b8ddeb09e177ac24935ea07a157a41c7c5e906e007a41a95e51059f47a419899e8062397f4137a5e7051fc7c013 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e6360ce300b72a8a2) (by decide +kernel)))
  have r497 : Good 497 :=
    certify 497 63558 (by decide +kernel)
      (chain (piece 497 63558 495509 16 0x971f02225e7c0748cdf019a5c7bc57969ef126587b83d8bdee0e25e7b42e8bded0a6217b025835ec08e487ac1e859ea071f27a81b805ea06a5894816 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x309c1b03c02fdbeaf7bd2f1bbaebba2e5b8adfb72d9b5ad3b42cdb2ac7b12c1afabbae2b5acaafab2a9a9aa3a829da6a97a5291a3a8ba2285a0a7f9f2799da739c26d9aa679926197a5b9625594a4f9324991a439023d8ea378d2318ba2b8a22588a1f8721985a138420d82a07812017f9fb7e1f57c9ef7b1e9799e3781dd769d7751d1739cb721c5709bf6f1b96d9b36c1ad6a9a7691a16799b661956498f63189619836017d5e9775d5725bd6c5a56658d605755a55d545454e52d48515424fd3c4e5364cd304b52a49d244851e46d1845512424fa3a8d9344c32e0af294a2) (by decide +kernel)))
  have batch492 : Band 492 498 := by
    intro s hl hu
    interval_cases s
    · exact r492
    · exact r493
    · exact r494
    · exact r495
    · exact r496
    · exact r497
  have r498 : Good 498 :=
    certify 498 63665 (by decide +kernel)
      (chain (piece 498 63665 502482 16 0x98df1226607c4748bdf119e5f7c058981f0126597bc3d8c1ef0e25a8542f8d9ee0ae3a7b427865ed092397b01f81dec076187ac1b809eb06a5a94c16 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e6360ce300b72a8a3) (by decide +kernel)))
  have r499 : Good 499 :=
    certify 499 63772 (by decide +kernel)
      (chain (piece 499 63772 503491 15 0x2647c889965f21da447c86598df115a587c448955f00f6177c039899f00d64e7bc2d911ee0a25c7b420871ed076197b01b80dec06a5b95016 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e7360ce300b72aca3) (by decide +kernel)))
  have r500 : Good 500 :=
    certify 500 63879 (by decide +kernel)
      (chain (piece 500 63879 504500 15 0x2637cc8a989f31d6407cc65991f215a537c849945f20fa3d7c438989f00ba327e8298bdef0965b7b81f825ee0761a7b41b811ed06a5c95416 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e6360ce300b72aca3) (by decide +kernel)))
  have r501 : Good 501 :=
    certify 501 67678 (by decide +kernel)
      (chain (piece 501 67678 505509 13 0x2647d08a98df41d6417d065995f315a5b7cc4895df20f63380c38865f20da597c42d919f00a2507bc218adef0761b7b81b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e6360ce300b72aca3) (by decide +kernel)))
  have r502 : Good 502 :=
    certify 502 67815 (by decide +kernel)
      (chain (piece 502 67815 506518 14 0x995f522a657d475909f5196667d056971f4122587cc3d8d1f30e2647c82e8d5f20a6277c4258e5fc086327c01e86def071f77bc1b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x309c1b03c02fdbeaf7bd2f1bbaebba2e5b8adfb72d9b5ad3b42cdb2ac7b12c1afabbae2b5acaafab2a9a9aa3a829da6a97a5291a3a8ba2285a0a7f9f2799da739c26d9aa679926197a5b9625594a4f9324991a439023d8ea378d2318ba2b8a22588a1f8721985a138420d82a07812017f9fb7e1f57c9ef7b1e9799e3781dd769d7751d1739cb721c5709bf6f1b96d9b36c1ad6a9a7691a16799b661956498f63189619836017d5e9775d1715b96b5a1655895f57159559535414d52947511414f93b4e1354c92f4b129499234811d4691745112424fa3a8d9344c32e0af290a3) (by decide +kernel)))
  have r503 : Good 503 :=
    certify 503 67952 (by decide +kernel)
      (chain (piece 503 67952 507527 14 0x999f622a667d87590df61965e7d45799df51224f7d43e905f40e2657cc2e8d9f30a6287c825921fc0822c7c41d85608072107c01b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e6360ce300b72b0a3) (by decide +kernel)))
  have batch498 : Band 498 504 := by
    intro s hl hu
    interval_cases s
    · exact r498
    · exact r499
    · exact r500
    · exact r501
    · exact r502
    · exact r503
  have r504 : Good 504 :=
    certify 504 68089 (by decide +kernel)
      (chain (piece 504 68089 510552 14 0x9a1f722e687dc758fdf719a657d8579a1f61225b7d43d8d9fc0e2528103099a0d0a6337cc27971f2082217c81d859f1071f97c41b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e6360ce300b72aca4) (by decide +kernel)))
  have r505 : Good 505 :=
    certify 505 68226 (by decide +kernel)
      (chain (piece 505 68226 511565 15 0x26a7e08b9a9f81d6467e06596df71625c7dc4a98e030fa367d83999a1f0c2497d42d92df40a25489421921f307e0e7cc1d85df5071fd7c81b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d8e7360cf300b72aca4) (by decide +kernel)))
  have r506 : Good 506 :=
    certify 506 68363 (by decide +kernel)
      (chain (piece 506 68363 515614 14 0x99df9232667e477935f919a677e057995f8126637dc3d8e5f70e2647d82f8f9f60a6257d42690e0a0864a7d01d861f3071fb7cc1b (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e6360cf300b72aca5) (by decide +kernel)))
  have r507 : Good 507 :=
    certify 507 69043 (by decide +kernel)
      (chain (piece 507 69043 516633 15 0x2687e88c99dfa1de4e7e8669a5f915e667e449965f80fa447e038995f70be3f7dc298b1f60964d7d420895f50761a7d01c7f1f806e6498c18 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e6360cf300b72aca5) (by decide +kernel)))
  have r508 : Good 508 :=
    certify 508 63500 (by decide +kernel)
      (chain (piece 508 63500 517652 13 0x2697ec8c9a1fb1de4f7ec66995fa1626c7e84996df90fa247e43a8adf90de667e02d93df70a2677fc208c1f60764d7d019 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e6360cf300b72aca5) (by decide +kernel)))
  have r509 : Good 509 :=
    certify 509 63627 (by decide +kernel)
      (chain (piece 509 63627 519689 15 0x26c7f08c9a5fc1de437f069999fb16a617ec4b969fb106477e8399adfb0c23b7e42a8f1f809e627dc2089dfa076528141999a5e059ff7d419 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e6360cf300b72aca6) (by decide +kernel)))
  have batch504 : Band 504 510 := by
    intro s hl hu
    interval_cases s
    · exact r504
    · exact r505
    · exact r506
    · exact r507
    · exact r508
    · exact r509
  have r510 : Good 510 :=
    certify 510 63754 (by decide +kernel)
      (chain (piece 510 63754 525810 15 0x2697f48d9b1fd1e2547f4679b5fc162627f04a9a5fb0fa2d7ec398a9fb0da557e82e8fa190a6407e42798df8082287e01d875f7072277d819 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e6360cf300b72aca7) (by decide +kernel)))
  have r511 : Good 511 :=
    certify 511 63881 (by decide +kernel)
      (chain (piece 511 63881 526841 16 0x9a9fe2366d7f878955fe19e6f7f458991fd12a6a7f03e89dfc0ea2f7f0379a9fb0b630830298f5fa09a587e4208a5f9076518141999a6005a017dc19 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e6360cf300b82bca7) (by decide +kernel)))
  have r512 : Good 512 :=
    certify 512 64008 (by decide +kernel)
      (chain (piece 512 64008 527872 16 0x9adff2366e7fc78955ff1a2687f8599bdfe12a6b7f43e8bdfd0e62d7f436999fc0b63180c298d1fb09a597e82088dfa07a5a8ec19849f906e217e019 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e6364d1310b82bca7) (by decide +kernel)))
  have r513 : Good 513 :=
    certify 513 64135 (by decide +kernel)
      (chain (piece 513 64135 528903 18 0x9b6002366880079946001aa6980c5b9bdff1326c7fc3f909fe0e6177f8389b5fd0be277f42a905fc09e66818208ddfb07653834197f5fa06a0a8141999a6205a027e419 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e6360cf304b82bca7) (by decide +kernel)))
  have r514 : Good 514 :=
    certify 514 64262 (by decide +kernel)
      (chain (piece 514 64262 529934 13 0x26e8048d9c6011e257804689aa00166718004a9b9ff0fa317fc3998dfe0c64c7f82a909fd09e687f0208b1fc076547e819 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e7360cf308b82bca7) (by decide +kernel)))
  have r515 : Good 515 :=
    certify 515 64389 (by decide +kernel)
      (chain (piece 515 64389 531995 16 0x9c202236728087894a021a6658045b9c20112e6c8043f912000e62c800379b9ff0b6357fc298d5fe0966d7f41f865fd076568141999a6405a047ec19 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c56556551515394b521455093f4f1394d9334c12d4a927491214791b46115449093f0eb368d3314b92bca8) (by decide +kernel)))
  have batch510 : Band 510 516 := by
    intro s hl hu
    interval_cases s
    · exact r510
    · exact r511
    · exact r512
    · exact r513
    · exact r514
    · exact r515
  have r516 : Good 516 :=
    certify 516 64516 (by decide +kernel)
      (chain (piece 516 64516 536124 15 0x27580c8d9ce031e25380c699ba0216a6a8084b9aa02102418043a9b6000c64f8002a911ff09e5b7f8218f1fe0765783c197fdfd06a0e7f019 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e7360d0308b82bca9) (by decide +kernel)))
  have r517 : Good 517 :=
    certify 517 65659 (by decide +kernel)
      (chain (piece 517 65659 537163 15 0x2768108d9d2041e254810699d2031666680c4b9ae031024a8083999a070c64c8042b92a000a2637fc218da0707a6a90019859fe06e2781419 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445093f4f1394d9334c12d4a927491214791b46115449093f0eb368d3314b92bca9) (by decide +kernel)))
  have r518 : Good 518 :=
    certify 518 68453 (by decide +kernel)
      (chain (piece 518 68453 538202 16 0x9de052366f81479972051a675810599da0412a7380c3e8da030e66880831946020aa468042784a010964b800218fa000765990c19865ff06e2886c19 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e7360d0308b82bca9) (by decide +kernel)))
  have r519 : Good 519 :=
    certify 519 65659 (by decide +kernel)
      (chain (piece 519 65659 544431 15 0x26d818919e2061ea5c8186b9d20516e758144b9c6050fe3e8103b9d6070c65780c2a91e0709e65804218fe010765a84c1980e0006a1181419 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a526491214791b46115449093f0eb368d3314b92bcaa) (by decide +kernel)))
  have r520 : Good 520 :=
    certify 520 65024 (by decide +kernel)
      (chain (piece 520 65024 545480 16 0x9e6072427881c79966071aa728185b9ce06132758143f926050e66a8d0319be040b63a810298d60309a62808208ae0207a648fc1985a0106e2a80019 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751b46115449093f0eb368d3314b92bcaa) (by decide +kernel)))
  have r521 : Good 521 :=
    certify 521 65659 (by decide +kernel)
      (chain (piece 521 65659 546529 14 0x9ea08242798207996a081aa7381c5b9de0712e7081c4093e060e66b81c3195e050aa23814298da0409a6380c208b20307a6581419 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e7360d030cb82bcaa) (by decide +kernel)))
  have batch516 : Band 516 522 := by
    intro s hl hu
    interval_cases s
    · exact r516
    · exact r517
    · exact r518
    · exact r519
    · exact r520
    · exact r521
  have r522 : Good 522 :=
    certify 522 65278 (by decide +kernel)
      (chain (piece 522 65278 547578 13 0x27b824909ee091e65b8246a9d20816e788204b9d2070fe4b81c399b2090c64e8182b93e050a2698102190e030765d80819 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e7360d0308b82bcaa) (by decide +kernel)))
  have r523 : Good 523 :=
    certify 523 65659 (by decide +kernel)
      (chain (piece 523 65659 548627 14 0x9f20a2427c828799720a1aa758245b9a209136728244298a080e66e81c3191e070b23481c298e20609a5781421912040765e81419 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e7360d0308b82bcaa) (by decide +kernel)))
  have r524 : Good 524 :=
    certify 524 65532 (by decide +kernel)
      (chain (piece 524 65532 550724 14 0x9d20b2467782c7b99e0b1b26b8385d9ce0a13e71828439a2090ea7784c31992080aa4781c289ae060863d8181e95a0406a1581019 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e8360d0308b82bcab) (by decide +kernel)))
  have r525 : Good 525 :=
    certify 525 65659 (by decide +kernel)
      (chain (piece 525 65659 557025 16 0x9f20c246798307b9a20c1b26d82c5d9c20b13e7282c439aa0a0ea2b828389ee0f0be5a824298be0809e7581c208e206076608dc1989a1506a2681419 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e8360d1310b82bcac) (by decide +kernel)))
  have r526 : Good 526 :=
    certify 526 65786 (by decide +kernel)
      (chain (piece 526 65786 558086 14 0x9f60d2467a8347b9a60d1b26e8385d9f20c13a79830429760b0ea798283196a0a0aa49824289620e08a448201f892070766181819 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e8360d0308b82bcac) (by decide +kernel)))
  have r527 : Good 527 :=
    certify 527 65913 (by decide +kernel)
      (chain (piece 527 65913 559147 16 0x9fa0e246768387c96a0e1ba3f838659ee0d15e728344a9fa0c0fa358303b8c20c0e24884c329ce0b0aa4b828289be24086478241f9c61506a2681c19 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4f1394d9334c12d4a927491214791b461154490a3f4ec370d4320be2d4ac) (by decide +kernel)))
  have batch522 : Band 522 528 := by
    intro s hl hu
    interval_cases s
    · exact r522
    · exact r523
    · exact r524
    · exact r525
    · exact r526
    · exact r527
  have r528 : Good 528 :=
    certify 528 66040 (by decide +kernel)
      (chain (piece 528 66040 560208 15 0x27f83c919f20f1ee6083c6d9fe0e1727c8384d9e20e10a608343a9f20c0c65c8302a9320b0a25a838228be0a082348241e9662406a3682019 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e8360d1310b82bcac) (by decide +kernel)))
  have r529 : Good 529 :=
    certify 529 66167 (by decide +kernel)
      (chain (piece 529 66167 561269 15 0x27c84093a0a101ee578406e906101967d83c579d20f12a808383e90a0e0e6758343197a0d0aa4d830289c60b0864b86c1d99a5106a6482419 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e8360d0308b82bcac) (by decide +kernel)))
  have r530 : Good 530 :=
    certify 530 66294 (by decide +kernel)
      (chain (piece 530 66294 563390 15 0x283844919fe111ee628546d8f6111967e84057a0a101266383c3f9520f0e676838319520e0ae36834298ce0d09e7b8402090a0b0766682819 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e8360d0308b82bcad) (by decide +kernel)))
  have r531 : Good 531 :=
    certify 531 66421 (by decide +kernel)
      (chain (piece 531 66421 567639 15 0x28384893a12121ee638486da0a11172808444d9ba1110e6d8403b9d62f0ca7783c2d91a0e0a634838279b60d0864583c1e9821506a2682c19 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e8360d0308b82bcae) (by decide +kernel)))
  have r532 : Good 532 :=
    certify 532 66548 (by decide +kernel)
      (chain (piece 532 66548 568708 15 0x28584c93a16131ee6484c6da1212172818484d9be1210e668443c9fa100ca648402b86a100aa2f85c298fa0f09e6e8382191a0d07a7183019 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445053d4e8360d0308b82bcae) (by decide +kernel)))
  have r533 : Good 533 :=
    certify 533 66675 (by decide +kernel)
      (chain (piece 533 66675 569777 16 0xa1a1424e818507c9aa141b68584c5c9fe1313a7384c4399e120f27f84c329a2110ae1b8442a8c2100a6368402796a0f08a4583c1f9e21506a2683419 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445063e0eb368d4320be2d4ae) (by decide +kernel)))
  have batch528 : Band 528 534 := by
    intro s hl hu
    interval_cases s
    · exact r528
    · exact r529
    · exact r530
    · exact r531
    · exact r532
    · exact r533
  have r534 : Good 534 :=
    certify 534 66802 (by decide +kernel)
      (chain (piece 534 66802 580458 16 0xa0215256848547f9c6151ba4785465a0e1415e7a8504a9d2130fe5984c399b2150ca758642a8e2110a63784427a02100823a83c1e9820e06a1f83819 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445063dcea368d4320be2d4af) (by decide +kernel)))
  have r535 : Good 535 :=
    certify 535 37701 (by decide +kernel)
      (chain (piece 535 37701 581545 25 0x28285895a16161fe708586f9261619684854579ee1512a758503f96a140e67c84c31992130aa32848298e21209e818442090e100766c83c199ca0d05a2d834149522304a69960108560b04a3182c119924e03a13828108d60903e1884c0e (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2706c0f00bf6fabdef4bc6eebaee8b96e2b7edcb66d6b4ed0b36cab1ec4b06beaeeb8ad6b2abeacaa6a6a8ea0a769aa5e94a468ea2e88a16829fe7c9e6769ce709b66a99e649865e96e589565293e4c9264690e408f63a8de348c62e8ae288962287e1c8661684e108360a81e04805fe7edf87d5f27bdec7a5e678de0775da75dd4745ce72dc8715c26fdbc6e5b66cdb06b5aa69da46859e66d986559263d8c6258660d805f57a5dd745c56e5ad685956257d5c5655654d505354a51d445053e4ed384d5324bd2c4a52648d204751a45d14445063dcea368d4320be2d4af) (by decide +kernel)))
  have r536 : Good 536 :=
    certify 536 49929 (by decide +kernel)
      (chain (piece 536 49929 582632 19 0x28385c95a0a172027885c6e9261719685858579f21612a728544097a150e66f850329d2140aa3384c298e61309e738b0219421207e2f8441d9b610066738881690e0e052558c412 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815d56957551515394b521455093f4f1394d9334c12d4ad284952247d1c4651644d0e400f138cd7330c02e0af) (by decide +kernel)))
  have r537 : Good 537 :=
    certify 537 49395 (by decide +kernel)
      (chain (piece 537 49395 583719 18 0xa1218256888607f9ce181be4686066a22171628385c4a9de160fe5c858399fa150c6678542a8d2140a67484c2397a1307e308481d9ba11066749001695e0f056628ac12 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815d56957551515394b521455093f4f1394d9334c12d4ad284952247d1c4651644d0e400f0388d5320be2d4af) (by decide +kernel)))
  have r538 : Good 538 :=
    certify 538 67818 (by decide +kernel)
      (chain (piece 538 67818 584806 15 0x28586495a12192027b8646e9161919a8986058a121812a7885c3f976170e680858319a2160aa35854299d62008e6d8501f9fa1206a2385819 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815d56957551515394b521455093f4f1394d9334c12d4ad284952247d1c4651644d0e400f0388d5320be2d4af) (by decide +kernel)))
  have r539 : Good 539 :=
    certify 539 66661 (by decide +kernel)
      (chain (piece 539 66661 585893 17 0x28686895a2a1a1fe778686e91a1a19a8a86458a161912a798603f97a180e68185c3197a170ae40858299da2608e3a854229321507e7f8541a89a13066779bc16 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515424fd3c4e5364cd304b52b4a12548d204751a45d14445063e0ea368d4320be2d4af) (by decide +kernel)))
  have batch534 : Band 534 540 := by
    intro s hl hu
    interval_cases s
    · exact r534
    · exact r535
    · exact r536
    · exact r537
    · exact r538
    · exact r539
  exact (mergeBand (mergeBand (mergeBand batch480 batch486) (mergeBand batch492 (mergeBand batch498 batch504))) (mergeBand (mergeBand batch510 batch516) (mergeBand batch522 (mergeBand batch528 batch534))))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 1600000000 in
private theorem block540 : Band 540 600 := by
  have r540 : Good 540 :=
    certify 540 67564 (by decide +kernel)
      (chain (piece 540 67564 586980 16 0xa221b2568b86c7f9e21b1ba4786c66a2e1a162868684a9ee190fe5f86439a0a1f0c6728602a8de170a6778b0239521c0863f8581fa021406a2585019 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515424fd3c4e5364cd304b52b4a12548d204751a45d14445063e0ea368d4320bf2d8af) (by decide +kernel)))
  have r541 : Good 541 :=
    certify 541 67691 (by decide +kernel)
      (chain (piece 541 67691 588067 16 0xa261c2568d8707f9e61c1ba8086c5ea2a1b1468986c449561a0fa4f8683999a1f0ce848642b90a180a67885c23932170824a8581d9825406a6785419 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815d56957551515394b521455093f4f1394d9334c12d4ad284952247d1c4651644d0e400f0388d5324bf2d8af) (by decide +kernel)))
  have r542 : Good 542 :=
    certify 542 119974 (by decide +kernel)
      (chain (piece 542 119974 589154 10 0xa2a1d2568e8747f9ea1d1ba818805ea121c14a8c870459ae1b0f64686c39a121a0c66d8682a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515424fd3c4e5364cd304b52b4a1254891f4711a45d14445063e0ea368d4320bf2d8af) (by decide +kernel)))
  have r543 : Good 543 :=
    certify 543 67945 (by decide +kernel)
      (chain (piece 543 67945 592413 15 0x28e87895a3e1e1fe7c8786ea0e1d17a7b87453a0a1d11e7c8703d91e1c0e67786c329f21b0aa3a868299d2190926c8641fa121706a2885c19 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515424fd3c4e5364cd304b52b4a12548d204751a45d14445063e0ea368d4320c02e0b0) (by decide +kernel)))
  have r544 : Good 544 :=
    certify 544 68072 (by decide +kernel)
      (chain (piece 544 68072 593504 15 0x28f87c95a421f1fe7d87c6ea122017a9087851a361e112638743d9221d0e6878a8319fe1c0aa3b86c299f22008e6d8681fa161806a2986019 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815d56957551515394b521455093f4f1394d9334c12d4ad284952247d1c4651644d0e400f0388d5324bf2d8b0) (by decide +kernel)))
  have r545 : Good 545 :=
    certify 545 47437 (by decide +kernel)
      (chain (piece 545 47437 595685 22 0xa4620256928807f9fa201ba8588c5ea221f14a8f87c4598e1e0fa5387839a221d0c6708742a8f21c0a67686c2495e1b082468681e88a1a076648641aa1a1705e3785c158e61604e4688c129a6620421e85412 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 178 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815d56957551515394b521455093f4f1394d9334c12d4ad284952247d1c4651644d0e400f0388d5328bf2d8b1) (by decide +kernel)))
  have batch540 : Band 540 546 := by
    intro s hl hu
    interval_cases s
    · exact r540
    · exact r541
    · exact r542
    · exact r543
    · exact r544
    · exact r545
  have r546 : Good 546 :=
    certify 546 47526 (by decide +kernel)
      (chain (piece 546 47526 598962 21 0x29288496a42212027e88470a322017a9088051a3e201126687c3d92a1f0e689878319861e0b24d874299fa2008e6d8701f8ca1b07a6e8681a8ae1a066738b0179361805623860148be1704e4885812 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515424fd3c4e5364cd304b52b4a52648d204751a45d14445063e4ea368d4320bf2d8b2) (by decide +kernel)))
  have r547 : Good 547 :=
    certify 547 80303 (by decide +kernel)
      (chain (piece 547 80303 600059 15 0x29388896a4a222027f88870a362117a9188451a4621112678803d92e200e66d87c33a421f0aa3e878299e21d09259874209221c07a6f9941a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515424fd3c4e5364cd304b52b4a52648d204751a45d14445063e4ea368d4320bf2d8b2) (by decide +kernel)))
  have r548 : Good 548 :=
    certify 548 120903 (by decide +kernel)
      (chain (piece 548 120903 604444 11 0x29288c97a56232068488c70a3e2217a8188853a4a2211a788843d932210e68c880319ce200aa3f8f429 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515424fd3c4e5364cd314b92b4a52648d204751a45d14445063e4ea368d4320bf2dcb3) (by decide +kernel)))
  have r549 : Good 549 :=
    certify 549 47793 (by decide +kernel)
      (chain (piece 549 47793 605547 22 0xa4e2425e9689081a16241c28988c5fa2a2314e9388c469ba220fa58888399c2210ce928842a902200a68287c239b21e07e6e8b41b9661d06677894179161b0562686c148ca1a04e4b88c129a6660422286412 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515424fd3c4e5364cd314b92b4a52648d204751a45d14445063e4ea368d4320bf2dcb3) (by decide +kernel)))
  have r550 : Good 550 :=
    certify 550 51798 (by decide +kernel)
      (chain (piece 550 51798 606650 22 0xa562525e9789481a02251c6908985fa4e2414a95890459d2230f64e88c39a3a220c66b8882b9322f0a68c89824956200864387c1f9be1e06e378781a8c21e066788b0179361c05627870148ce1b04e4c91812 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515424fd3c4e5364cd314b92b4a52648d204751a45d14445063e4ea368d4320bf2dcb3) (by decide +kernel)))
  have r551 : Good 551 :=
    certify 551 49751 (by decide +kernel)
      (chain (piece 551 49751 611059 21 0x29289898a563220e928987395e261a6908945ba1a2513a7e89444982240fa528903aa26230ca7a88c2b936220a6848842395e210824d8801e9622d06e5987c199e61d05e48874148d21c04e4d8bc12 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 180 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815d56957551515394b5254650d404f53a4dd344c92f4b12b4a52648d204751a45d14445073e4ea368d4320bf2dcb4) (by decide +kernel)))
  have batch546 : Band 546 552 := by
    intro s hl hu
    interval_cases s
    · exact r546
    · exact r547
    · exact r548
    · exact r549
    · exact r550
    · exact r551
  have r552 : Good 552 :=
    certify 552 48060 (by decide +kernel)
      (chain (piece 552 48060 612168 21 0x29389c98a5e2720e8789c72a622617e9389852a6226116768943d942250e690890319e2240aa4488c29a162208e4a888219162107e718801b92e200667a8b0179361e05629878148d61d04e4e87012 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515424fd3c4e5364cd314b92b4a52648d204751a45d14445063e4ea368d4320bf2dcb4) (by decide +kernel)))
  have r553 : Good 553 :=
    certify 553 40150 (by decide +kernel)
      (chain (piece 553 40150 613277 25 0x2958a098a622820e888a072962281a69389c5ba2e2713696898429be260f29789432a22250aa4589029a1a6108e8d88c2191a2207e728b41b966210667b87c178fe1f0562a87c148da2a04e889b8119162304a6986c109f25b0362a8980f (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515435013d4e9374d1324bd2c4a927491214791b461154490a3f4ed37cd4320bf2dcb4) (by decide +kernel)))
  have r554 : Good 554 :=
    certify 554 55550 (by decide +kernel)
      (chain (piece 554 55550 618818 18 0xa6e29262998a483a26291ca598a469a522816e8c8a04da5e2710a5689c3da4e260d67e8982e9be250a6808982498e240828c8ec1b9a2220667d8b017936200562b89814 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515435013d4e9374d1324bd2c4a927491214791b461154490b3f8ef388d632cc02e0b5) (by decide +kernel)))
  have r555 : Good 555 :=
    certify 555 34404 (by decide +kernel)
      (chain (piece 555 34404 619935 31 0x29c8a898a6a2a20e8a8a87296a2a1a6868a45ca6a2913a8d8a043996280f6948bc35a22270ba7189829a0a250926289420a3a6a06e398901d9c24b06a5e9541990e3b06a4d88c199fa2105e418e81591a2005237880139462304a69874109fa5d0362c8700fa1e750323d8a40d9d26102e4e8d00c (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515435013d4e9374d1324bd2c4a9274912147d1c4651644d0f408f53a4d9344c52e8b5) (by decide +kernel)))
  have r556 : Good 556 :=
    certify 556 55348 (by decide +kernel)
      (chain (piece 556 55348 621052 18 0xa762b2629c8ac83a322b1ca5b8ac69a5a2a16e8f8a84da6a2910a738a43ca32280ce898a02c962300a6958982397226082858901c962240667f8b0178de2205a4389014 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515435013d4e9374d1324bd2c4a9274912147d1c4651644d0f408f53a4d9344c52e8b5) (by decide +kernel)))
  have r557 : Good 557 :=
    certify 557 31164 (by decide +kernel)
      (chain (piece 557 31164 622169 35 0x29e8b098a762c20e8d8b072a4a2b182968ac55a6e2b11e8d8a83d95a2a0e6968a4319fa280aa488d029a4a270926489c20a422d06e478941a8de250668088c1790e2f056879e4128ba2205239888139525004a7b9d8119322304a6989810a26830362287c10a065f0362e8780fa26750323d8a40d9d26102e4e86c0c8ba1b02e599300a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515435013d4e9374d1324bd2c4a9274912147d1c4651644d0f408f53a4d9348c52e8b5) (by decide +kernel)))
  have batch552 : Band 552 558 := by
    intro s hl hu
    interval_cases s
    · exact r552
    · exact r553
    · exact r554
    · exact r555
    · exact r556
    · exact r557
  have r558 : Good 558 :=
    certify 558 44872 (by decide +kernel)
      (chain (piece 558 44872 626634 23 0x2968b49ba7e2d2128c8b4749822d1ae948b05ca762c13a908ac439a22b0f6988a835a4e2a0b6648c029a562808e5f8a020a462606e5289819a062c05e4d890158be230523a8b8139863104a799d4108be2204a688e010 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 180 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815e56d585555253d4c52546511414f93b4e1354cd314b92b4a52648d204751a45d14445063e4ea368d4320bf2dcb6) (by decide +kernel)))
  have r559 : Good 559 :=
    certify 559 55348 (by decide +kernel)
      (chain (piece 559 55348 627757 19 0x29e8b899a662e212898b8759962e1ae958b45ca7e2d13a928b04397a2c0fa5b8b03aa4a2b0ca8f8a82a92a2a0a6868a42499e29082898d41c9ae27066828dc17966250563089014 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 180 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815d56957551515394c52546511414f93b4e1354cd314b92b4a52648d204751a45d14445063e4ea368d4320bf2dcb6) (by decide +kernel)))
  have r560 : Good 560 :=
    certify 560 121325 (by decide +kernel)
      (chain (piece 560 121325 628880 12 0xa822f2669a8bc84a3a2f1d2628bc6ba5e2e172978b84fa722d10e6a8b43da6a2c0d6858d42e97a2b0aa4b8fc29 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 180 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815d56957551515394b5214550d404f53a4dd344c92f4b52b4a52648d204751a45d14445063e8eb36cd4320bf2e0b6) (by decide +kernel)))
  have r561 : Good 561 :=
    certify 561 70231 (by decide +kernel)
      (chain (piece 561 70231 645711 15 0x2998c09ea863021a9e8c07599e301ae958bc5da6a2f13e9d8b8439ae2e0f69b8bc35a662d0b6688b029a262b092698ac20a563d06e6b8a419 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 180 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815d569575555253d4c52546511424fd3c4e5364cd324bd2d4ad29499234811d4691745111418f93a8da350c82fcb8) (by decide +kernel)))
  have r562 : Good 562 :=
    certify 562 70358 (by decide +kernel)
      (chain (piece 562 70358 634498 15 0x2a38c49aa7e31212918c474992311ae998c05ca8a3013a958bc439b22f0f69c8c435a6e2e0b6698b429a2a2c0926a8b020a5a2a06e568a819 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515435013d4e9374d1324bd2d4ad29499234811d4691745111418f93a8da350c82fcb7) (by decide +kernel)))
  have r563 : Good 563 :=
    certify 563 70485 (by decide +kernel)
      (chain (piece 563 70485 635627 17 0x2a48c89aa8232212928c874a8231186948c456a7e311269c8c03ea82370da9b8bc2e9622e0aa4e8b829a4a2d08e568b4219462c07e748d41c9622b06a3d8ac19 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515435013d4e9374d1324bd2d4ad29499234811d4691745111418f93acdb350c82fcb7) (by decide +kernel)))
  have batch558 : Band 558 564 := by
    intro s hl hu
    interval_cases s
    · exact r558
    · exact r559
    · exact r560
    · exact r561
    · exact r562
    · exact r563
  have r564 : Good 564 :=
    certify 564 70612 (by decide +kernel)
      (chain (piece 564 70612 649164 16 0xa8233276a18cc86a86331d6688cc6ca76321729b8c84fa863510e738c43da7e300d68a8c02e9663d0aa5e8bc29a322e0926c8b820a3e2c072618b019 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057f5f1795d9735c16d5a967591615795b561555494f53149519445093f4f1394d9334c52e4ad29499234811d4691745111418f93acdb350c82fcb8) (by decide +kernel)))
  have r565 : Good 565 :=
    certify 565 56358 (by decide +kernel)
      (chain (piece 565 56358 650315 20 0xa8634276a38d086a8a341d6698d06ca7e33172978cc50a323311a8c8c83d97a320e6828c433a22310b66c8c029a562f08e668bc20a42560725f8b41b9662d066738ac1892e2b05a4c8b814 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515435013d4e9374d1324bd2d4ad29499234811d4691745111418f93acdc350c82fcb8) (by decide +kernel)))
  have r566 : Good 566 :=
    certify 566 56055 (by decide +kernel)
      (chain (piece 566 56055 651466 19 0x2a28d49da923521a9e8d476992351b6938d05ea723414aa18d046a36330f6a18c835a76320b64c8c42a946310a6968c02399e30082918b81c98e2e06674900189862c05a4e8ac14 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515435013d4e9374d1324bd2d4ad29499234811d4691745111418f93acdc350c82fcb8) (by decide +kernel)))
  have r567 : Good 567 :=
    certify 567 56156 (by decide +kernel)
      (chain (piece 567 56156 652617 20 0xa863627aa88d886a5e361de6c8d86da563517a9d8d452a8e3511a8e8d03da66370da968cc2f986320aa528f829a7a310926f8c420a4a350726b8bc199d638062588c8169222c056388b014 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515435013d4e9374d1324bd2d4ad29499234811d4691745111418f93acdc350c82fcb8) (by decide +kernel)))
  have r568 : Good 568 :=
    certify 568 56257 (by decide +kernel)
      (chain (piece 568 56257 653768 20 0xa9637276a68dc86a82371da668dc6da5a3617a9f8d852a923611a848d43ea9a340da928d02f98a330aa548cc29a623208e6a8f020a7e30072658c0199da5b062728b8178e62e05a508b414 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515435053e4ed384d5334c52e4ad29499234811d4691745111418fa3acdc350c82fcb8) (by decide +kernel)))
  have r569 : Good 569 :=
    certify 569 56358 (by decide +kernel)
      (chain (piece 569 56358 654919 20 0xa9a38276a78e086a86381da678e06da5e3717aa08dc52a6e3711e8f8d83ea9e370da968d42f98e340aa558d029a663308e6b8cc20a5635072588c41aa2e6c062838bc178ea2f05a518b814 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515435053e4ed384d5334c52e4ad29499234811d4691745111418fa3acdc350c82fcb8) (by decide +kernel)))
  have batch564 : Band 564 570 := by
    intro s hl hu
    interval_cases s
    · exact r564
    · exact r565
    · exact r566
    · exact r567
    · exact r568
    · exact r569
  have r570 : Good 570 :=
    certify 570 56459 (by decide +kernel)
      (chain (piece 570 56459 656070 19 0x2a78e49daa63921aa28e4769a2391b6988e05ea863814a9c8e047a42370faa48d837a7e360ba5f8d42a95a350a69b8d0239b233082958c81c9a23206678900189863005a528bc14 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515435053e4ed384d5334c52e4ad29499234811d4691745111418fa3acdc350c82fcb8) (by decide +kernel)))
  have r571 : Good 571 :=
    certify 571 56560 (by decide +kernel)
      (chain (piece 571 56560 657221 21 0x2a88e89daaa3a21a9c8e8779c63a1b6998e45ea8a3914aa78e446a1e380faa58ec37a96370ba608d82a95e360a6948d4249d234082a0a2c1ba0a350726b8c8199e24e062708c41691e300563c8c014 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 180 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815d56957551515394b5214550d414fd3c4e9374d1324bd2d4ad29499234811d469174511242cfe3c0e335ccd304b8) (by decide +kernel)))
  have r572 : Good 572 :=
    certify 572 56661 (by decide +kernel)
      (chain (piece 572 56661 658372 21 0x2a98ec9daae3b21aa58ec76aae3e18ea28e857a9e3a12a9c8e4409ce390f28c8e035a92380b6528dc2a962370a69d96823a1a360865b8d41f9fe34072578d01aa3a40062618c816922310563d8c414 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 179 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d48515435053e4ed384d5334c52e4ad29499234811e46d184551242cfe3c0e335ccd304b8) (by decide +kernel)))
  have r573 : Good 573 :=
    certify 573 56762 (by decide +kernel)
      (chain (piece 573 56762 659523 20 0xaae3c276ac8f086a9a3c1daad8ec63aa63b15a9d8ec4aa8a3a0fe568e83da82390da9d8e42e98a380aa988dc259ca3708a5a8d820a8a3506e628e419a0233062538cc16926320563e8c814 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 181 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755a55d545454e52d49519445093f4f53a4dd344c92f4b52b4a52648d204791b4651644d1040cf53a4d934cc62f0b8) (by decide +kernel)))
  have r574 : Good 574 :=
    certify 574 56863 (by decide +kernel)
      (chain (piece 574 56863 660674 20 0xab23d276ad8f486a9e3d1daae8f863ab63c15a9e8f04aa7e3b102758ec3ca863a0ce9e8e42c9aa390a69f8e0239c237082a39f41b9d2360726c8d4199ee40062618d01692a330563f8cc14 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 180 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815d56957551515394b5214550d414f93b4e1354cd314b92b4a52648d2047d1c4691745111418fa3acdc350c82fcb8) (by decide +kernel)))
  have r575 : Good 575 :=
    certify 575 56964 (by decide +kernel)
      (chain (piece 575 56964 662975 21 0x2ae8f89dabe3e21aa88f876abe4118ea08f458a823d12e9d8f0429b63c0f6a28ec36a023b0c2838e82a96e3a0a6a08e4239c6380829b9c81c9f23706e648d8199f6350624a8d41795a44056508d014 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 180 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815d56957551515394b5214550d414f93b4e1354cd314b92b4a52648d204791b4651644d10408f53a4d934cc62f0b9) (by decide +kernel)))
  have batch570 : Band 570 576 := by
    intro s hl hu
    interval_cases s
    · exact r570
    · exact r571
    · exact r572
    · exact r573
    · exact r574
    · exact r575
  have r576 : Good 576 :=
    certify 576 57065 (by decide +kernel)
      (chain (piece 576 57065 669888 22 0xaba3f27ead8fc88ab23f1de6c8fc6eaaa3e17aa88f852ab63d11a8c8f43eaae3c0dea68f02e99a3b0aa9b91025a063a08a5d8e420a72810728b9cc1b9aa380726e8dc199fa560626c8d81795e35056418d414 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 180 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815d56957551515394b5214550d414f93b4e1354cd314b92b4a52648d204791b4651645111418fa3acdc350c82fcba) (by decide +kernel)))
  have r577 : Good 577 :=
    certify 577 57166 (by decide +kernel)
      (chain (piece 577 57166 671051 20 0xabe4027eae90088ab6401de6d9006ea8e3f17eb18fc52abe3e11a8d8f83eab2610deaf8f430a163c0aa9c8ec25a3a3b086608e81fa1244072688e41aa5237062578dc1693a36056428d814 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 180 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b169599635815d56957551515394b5214550d414f93b4e1354cd314b92b4a52648d204791b4651644d11418fa3acdc350c82fcba) (by decide +kernel)))
  have r578 : Good 578 :=
    certify 578 57267 (by decide +kernel)
      (chain (piece 578 57267 672214 22 0xac64127eaf90488a92411e2789046eab24017aaa90052ac24611a968fc3e9b23f0ee9e8f833a8e3d0b26e96829a6a84096a898c24a023c08a608ec20a7a490726d8e81aa5640062618e01693e37056438dc14 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 181 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755b561555494f53149519445093f4f13a4dd344c92f4b52b4a52648d204791b4651644d11418fa3acdd350c92fcba) (by decide +kernel)))
  have r579 : Good 579 :=
    certify 579 70851 (by decide +kernel)
      (chain (piece 579 70851 673377 17 0x2b29089fac242222af908779c2421baad9045eab24114aa690447a6e400faae8fc37aa63f0ba698f82aa7e3d096798f4229863c0829f9641c9fa3b06a969cc18 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 181 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755b561555494f53149519445093f4f13a4dd344c92f4b52b4a5274912147d1c4691745111418fa3acdd350c92fcba) (by decide +kernel)))
  have r580 : Good 580 :=
    certify 580 57469 (by decide +kernel)
      (chain (piece 580 57469 674540 21 0x2b390c9faca43222a790c789ea431baaf9085eab64214ab290446a424a0fa6f9043ca8e400d29e9002d96a3f0aaa0910259ae3e08e778f420a823c0725f8f01aa6240062618e816946430564f8e414 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 181 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755b561555494f53149519445093f4f13a4dd344c92f4b52b4a5274912147d1c4691745111418fa3acdd350c92fcba) (by decide +kernel)))
  have r581 : Good 581 :=
    certify 581 57570 (by decide +kernel)
      (chain (piece 581 57570 680351 20 0xad644282b29108aab6441e27b9106eac24317aae90c52ace4211a919083eac6410deac9042e9ae400aaa1908259fe3f08a638f820a8a3d072608f41aa663b0625c8ec1694a3a056468e814 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 183 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605755b56155549505354a51d4550d414fd3c4e9374d1324bd2d4ad2949d25489204791b4651644d11418fa3acdd350c92fcbb) (by decide +kernel)))
  have batch576 : Band 576 582 := by
    intro s hl hu
    interval_cases s
    · exact r576
    · exact r577
    · exact r578
    · exact r579
    · exact r580
    · exact r581
  have r582 : Good 582 :=
    certify 582 49468 (by decide +kernel)
      (chain (piece 582 49468 681522 24 0xada45282b691489aae451e27c9146eac64417aaf91052ad64311a9390c3e9a2430f2ab90833a9e410b2ad92826a3a4008a648fc20a8e3e072628f81a9463d066a9a9816a0a630627a8f017a0e3a04e9ba281197e3904a6395011 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 183 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605795b561555494f5314951944509404f53b4e1354cd314bd2d4ad2949d25489204791b4651644d11418fa3acdd350c92fcbb) (by decide +kernel)))
  have r583 : Good 583 :=
    certify 583 57715 (by decide +kernel)
      (chain (piece 583 57715 682693 23 0x2b7918a0ad24622aaf918789f6461bab29145eac24514ab691046a52490fa6e9103cab2430cea992c2c96e420aa9c95c26a764108a6590020a924a0726e8fc1aa6e60062779ac179de3d05a548f0159223c0525494c13 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 183 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d605795b561555494f5314951944509404f53b4e1354cd314bd2d4ad2949d25489204791b4651644d11418fa3acdd350c92fcbb) (by decide +kernel)))
  have r584 : Good 584 :=
    certify 584 71190 (by decide +kernel)
      (chain (piece 584 71190 683864 19 0x2b891ca0ad64722ab091c789fa471baac9185fac246152a791848a6a450fe629143dab6440daaa9102e9ba430aaa591025a064208a6690420a96430724c9001b9ba3f066879d818 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 183 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a56658d6157d5c5655654d505354a51d4550d414fd3c4e9374d1324bd2d4ad2949d25489204791b4651644d11418fa3acdd350c92fcbb) (by decide +kernel)))
  have r585 : Good 585 :=
    certify 585 57715 (by decide +kernel)
      (chain (piece 585 57715 690885 21 0x2ba920a1aca48232b492079a02481c2b391c5fad24714ea591c48a6246102669183daba450daac9142e9be440aaa690c2598e430928390820a9a41072659041a95247066908fc189823f05a7b94c13 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 184 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b16a59d64589605795b561555494f5314951944509404f53b4e1354cd314bd2d4ad2949d25489204791b4651644d11418fa3acdd350c92fcbc) (by decide +kernel)))
  have r586 : Good 586 :=
    certify 586 75565 (by decide +kernel)
      (chain (piece 586 75565 692066 17 0x2bb924a1ace49232b592479a0a491c2b49205fad64814eb591c47a3a470feb391838aa2460c2909142aa9e4409681910229a243082a79301c9c24206a5594c19 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 184 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b16a59d64589605795b561555494f5314951944509404f53b4e1354cd314bd2d4ad2949d25489204791b4651644d11418fa3acdd350c9300bc) (by decide +kernel)))
  have r587 : Good 587 :=
    certify 587 72094 (by decide +kernel)
      (chain (piece 587 72094 693247 19 0x2bc928a1ad64a232b692879a0e4a1c2b69245fad249152b992047a3e480feb49d438aba470cea29182d9864c0aaaf91425a0a4508a6991020aa643072679381a986420668a9f818 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 184 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b16a59d64589605795b561555494f5314951944509404f53b4e1364cd314bd2d4ad2949d25489204791b4651644d11418fa3acdd350c9300bc) (by decide +kernel)))
  have batch582 : Band 582 588 := by
    intro s hl hu
    interval_cases s
    · exact r582
    · exact r583
    · exact r584
    · exact r585
    · exact r586
    · exact r587
  have r588 : Good 588 :=
    certify 588 54448 (by decide +kernel)
      (chain (piece 588 54448 694428 24 0xaf64b286b692c8ca9a4b1ee8892c72ade4a1829f92857aea4a12aaf924409a6490f6b292036abe480ba7291c2aa8a4a09a8e918229aa530826a9141fa6a8206e799781ca124406a5790c19a2e420626391016a024004ea2a4011 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 184 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b16a59d64589605795c5655654d505354a51d4550d414fd3c4e9374d1324bd2d4ad2949d2648d204791b4651644d11418fa3acdd350c9300bc) (by decide +kernel)))
  have r589 : Good 589 :=
    certify 589 57715 (by decide +kernel)
      (chain (piece 589 57715 695609 23 0x2be930a1ade4c232b893079a164c1c2b892c5fae64b14eb892847a464a0feb693c38a8a490c6979202babe4709a6e91c249e2460866c9181fa6e4506e609681a9b66a066589101a95e440668c90c189924a05a8794c13 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 184 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e1755c96f5b16a59d64589605795c5655654d505354a51d4550d414fd3c4e9374d1324bd2d4ad2949d25489204791b4651644d11418fa3acdd350c9300bc) (by decide +kernel)))
  have r590 : Good 590 :=
    certify 590 54614 (by decide +kernel)
      (chain (piece 590 54614 700330 23 0x2bf934a2af24d232b993479a024d1c6b393060afa4c156b493048a764b102bc92838ab64d0c2979242aab24809685920229b247082ac9fc1ca266306e5b9181c9aa4506a5894019a6a540627690c169fe4204ea4a4811 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 185 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057f5f1795d9735c16d5a967591625815e57159559535414e52d4951944509404f53b4e1364cd314bd2d4ad2949d2548d204791b4651644d11418fa3acdd350c9300bd) (by decide +kernel)))
  have r591 : Good 591 :=
    certify 591 57715 (by decide +kernel)
      (chain (piece 591 57715 701517 24 0xb024e28abe9388caee4e1e68193871ad24d182ad93456aca4d12ab393040af64f0e2b292c30a2a4a0aeb292426a364908a5f9202195e48082ad9541c97a4706e629181a966460668f9141896e4505e8d9a413946440525c94c13 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 185 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a967591625815e57159559535414e52d4951944509404f53b4e1364cd314bd2d4ad2949d2548d204791b4651644d11418fa3acdd350c9300bd) (by decide +kernel)))
  have r592 : Good 592 :=
    certify 592 57909 (by decide +kernel)
      (chain (piece 592 57909 706256 24 0xaf24f28ebc93c8dada4f1ee8c93c72af24e182c093855ade4e122a49343faea4c0e2af93030a5a550aab292826a3a4a08a609242196249082609241fa7e4806e6391c1a96a4706690918189724605e8e9cc1393e450566995413 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 185 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed785d5725bd6c5a967591625815e57159559535414e52d4951944509404f53b4e1364cd314bd2d4ad2949d2548d204791b4651644d11418fa3b0de350c9300be) (by decide +kernel)))
  have r593 : Good 593 :=
    certify 593 73450 (by decide +kernel)
      (chain (piece 593 73450 707449 21 0x2be940a3af650236bf9407aa1a501cabd93c60b064f156b893c48a964e0febb93c38a8a4d0c69b9302bad24b09a8f950229e64a082619701faae950729f9d41b9b2490726d9201a96e4806691a2818 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 185 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed795d9735c16d5a967591625815e57159559535414e52d4951944509404f53b4e1364cd314c12e4b12a49d2548d204791b4651644d11418fa3acdd350ca300be) (by decide +kernel)))
  have batch588 : Band 588 594 := by
    intro s hl hu
    interval_cases s
    · exact r588
    · exact r589
    · exact r590
    · exact r591
    · exact r592
    · exact r593
  have r594 : Good 594 :=
    certify 594 54946 (by decide +kernel)
      (chain (piece 594 54946 708642 26 0xafe5128ebe9448db02511ea8794472afa50182b194056a965012eb393c42a064f0f6b993836ada4e0ba799342aac24c0968a944229da4b0826292c1fa624a0726e9241a9724e06698920189a64705a5e91c159b26504e4d91c149824604ea9a5811 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 185 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed795d9735c16d5a967591625815e5715a55d545454e52d4951944509404f53b4e1364cd314bd2d4ad2949d2548d204791b4651644d11418fa3acdd350ca300be) (by decide +kernel)))
  have r595 : Good 595 :=
    certify 595 57715 (by decide +kernel)
      (chain (piece 595 57715 709835 25 0x2c0948a3afe52236c19487aa26521cab894461ae65115aa69444bad65010a839403daea4f0da9693c30a3a4e0aea893427a7e5d08a839302098e4c07ea298c1b9fe4a06a5d92819a4e660627d92417a4a8304e5e94415abe9e04a6794c13 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 186 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e5765cd705b56a59d64589605795c56957551515394b52546511425013d4ed384d9334c52f4b52b4a527495234851f4711a4611544d1141cfb3b0df350ca300be) (by decide +kernel)))
  have r596 : Good 596 :=
    certify 596 55776 (by decide +kernel)
      (chain (piece 596 55776 715796 24 0xb0e53292c394c8db0a531ea8a94c72b0252182b394856ae25212ab1944419e6510f6bb94036ace500be8093c2aace4e0968c94c22ace4c076809301b99e4b06a5e92c19a5276062b4abc159ce4a0626b92416a1a4804eaba8011 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 186 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e5765cd705b56a5a165589605795c56957551515394b52546511425013d4ed384d9344c9304b92c4a927495234851f4711a4611544d1141cfb3b0df350ca300bf) (by decide +kernel)))
  have r597 : Good 597 :=
    certify 597 58782 (by decide +kernel)
      (chain (piece 597 58782 724161 23 0x2be950a8afe54246c49507da3e541d2c194c62b0e5315aa994c4bade5210a799483eab2510e2b594430a2a500b2b193c27a864f08aaf9741da4a4d06e689301a97e4c0669592c189b24a05a879e413acaa004a6997813 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 185 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed795d9735c16d5ad69599635855f5755b561555494f5354a51d4550d414fd3c4e9374d1324c12e4b12a49d2548d2147d1c4691845513445073ecec37cd4328c0) (by decide +kernel)))
  have r598 : Good 598 :=
    certify 598 80827 (by decide +kernel)
      (chain (piece 598 80827 718198 18 0xb1655292c59548db16551ea8c95472b0e54182aa95057b1a5412ab394c419ee530f6bd94836aee510ba7c9442aaba7909aa394024a0a4f086979c41da7a4e072739a41a (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 186 0xc2b07c1301bfafbbe2f5bcaefbb2e9b9ae3b82ddb6ad7b52d1b3acbb22c5b0abfaf2b9adab3ac2adaaaa7a92a1a7a9ba6295a4a8fa3289a1a83a027d9ea779d2719ba6b9a26598a5f9725995a539424d92a47912418fa3b8e2358ca2f8b22989a238821d86a178521183a0b82205809ff7f1f97d9f37c1ed7a9e7791e1779db761d5749cf731c9719c3701bd6e9b76d1b16b9ab6a1a56899f67199659936418d62987611815f97b5e5765cd715b96b5a56658d6157d5d56d585555253d4d52947515435053f4f13a4dd344c9304b92c4a927495234851f4711a4611544d1141cfb3b0df350ca300bf) (by decide +kernel)))
  have r599 : Good 599 :=
    certify 599 56357 (by decide +kernel)
      (chain (piece 599 56357 719399 27 0x2c7958a4b1e56236c69587aa36561cac495460aae5515eb69544baaa5410e8a9503e97e540f6bf94c36ada530be849482aabe5109a9694422ac65d0769293c1b9ae4e06a6193819a624d0626393017a566604e4e930149965304eb8ad4119464b04eafa9c11 (by decide +kernel))
        (tail_ok (t:=38) (psOf_prime 187 0x30ac1f04c06febeef8bd6f2bbeecba6e6b8ee0b76dab5ed4b46ceb2ec8b16c2afebcae6b6aceb0ab6aaa9ea4a869ea6e98a5692a3e8ca2686a0e809f67a9de749c66e9ae689966297e5c9665694e509364a91e449063e8ee388d6328be2c8a62688e208761a85e148460e82e08816027fdfc7e5f67cdf07b5ea79de4785de76dd8755d273dcc725c670dc06f5ba6ddb46c5ae6ada8695a267d9c6659664d906358a61d846057e5ed795d9735c56e5ad69599635855f5755b561555494f5354a52146511425013d4ed384d9344c9304b92c4a927495234851f4711a4611544d1141cfb3b0df350ca300bf) (by decide +kernel)))
  have batch594 : Band 594 600 := by
    intro s hl hu
    interval_cases s
    · exact r594
    · exact r595
    · exact r596
    · exact r597
    · exact r598
    · exact r599
  exact (mergeBand (mergeBand (mergeBand batch540 batch546) (mergeBand batch552 (mergeBand batch558 batch564))) (mergeBand (mergeBand batch570 batch576) (mergeBand batch582 (mergeBand batch588 batch594))))

lemma allGood : Band 300 600 :=
  (mergeBand (mergeBand block300 block360) (mergeBand block420 (mergeBand block480 block540)))

end Wide

theorem OMA.solution : OMA.R_oeis_a290268_R2_H1_R1_H3_R1_H2_R1.H1 := by
  intro d q hl hu hd hq ht
  apply Wide.transfer d q (by omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  exact Wide.allGood s (by omega) (by omega) q hq ht
