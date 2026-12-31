import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

namespace AgrawalWindow140

open Polynomial AddMonoidAlgebra

private noncomputable def toAlg (m p : ℕ) : ℕ → List ℕ → AddMonoidAlgebra (ZMod m) (ZMod p)
  | _, [] => 0
  | i, c :: cs => single (i : ZMod p) (c : ZMod m) + toAlg m p (i + 1) cs

private lemma toAlg_replicate_zero (m p : ℕ) :
    ∀ i k, toAlg m p i (List.replicate k 0) = 0
  | _, 0 => rfl
  | i, k + 1 => by
    simp only [List.replicate_succ, toAlg, Nat.cast_zero, single_zero, zero_add]
    exact toAlg_replicate_zero m p (i + 1) k

private lemma toAlg_shift (m p : ℕ) :
    ∀ i u, single (1 : ZMod p) (1 : ZMod m) * toAlg m p i u = toAlg m p (i + 1) u
  | _, [] => by simp [toAlg]
  | i, c :: cs => by
    simp only [toAlg, mul_add, single_mul_single, one_mul, Nat.cast_add, Nat.cast_one]
    rw [add_comm (1 : ZMod p) (i : ZMod p), toAlg_shift m p (i + 1) cs]

private lemma toAlg_append_singleton (m p : ℕ) :
    ∀ i u (x : ℕ), toAlg m p i (u ++ [x]) =
      toAlg m p i u + single ((i + u.length : ℕ) : ZMod p) (x : ZMod m)
  | i, [], x => by simp [toAlg]
  | i, c :: cs, x => by
    simp only [List.cons_append, toAlg, List.length_cons]
    rw [toAlg_append_singleton m p (i + 1) cs x,
      show i + 1 + cs.length = i + (cs.length + 1) by omega, add_assoc]

private def splitLast : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | [x] => ([], x)
  | x :: y :: rest =>
    let r := splitLast (y :: rest)
    (x :: r.1, r.2)

private lemma splitLast_spec : ∀ v : List ℕ, v ≠ [] →
    (splitLast v).1 ++ [(splitLast v).2] = v ∧ (splitLast v).1.length + 1 = v.length
  | [], h => absurd rfl h
  | [x], _ => by simp [splitLast]
  | x :: y :: rest, _ => by
    have ih := splitLast_spec (y :: rest) (List.cons_ne_nil _ _)
    have hlen := ih.2
    simp only [splitLast, List.cons_append, List.length_cons] at hlen ⊢
    exact ⟨congrArg (x :: ·) ih.1, by omega⟩

private def rot1 (v : List ℕ) : List ℕ :=
  let r := splitLast v
  r.2 :: r.1

private lemma rot1_length (v : List ℕ) (hv : v ≠ []) : (rot1 v).length = v.length := by
  have h := (splitLast_spec v hv).2
  simp only [rot1, List.length_cons]; omega

private lemma toAlg_rot1 (m p : ℕ) (v : List ℕ) (hv : v.length = p) (hp : 0 < p) :
    toAlg m p 0 (rot1 v) = single (1 : ZMod p) (1 : ZMod m) * toAlg m p 0 v := by
  have hne : v ≠ [] := by intro h; subst h; simp at hv; omega
  obtain ⟨heapp, hlen⟩ := splitLast_spec v hne
  have hidx : (1 : ZMod p) + ((0 + (splitLast v).1.length : ℕ) : ZMod p) = 0 := by
    have h1 : 1 + (splitLast v).1.length = p := by omega
    rw [Nat.zero_add, ← Nat.cast_one (R := ZMod p), ← Nat.cast_add, h1, ZMod.natCast_self]
  calc toAlg m p 0 (rot1 v)
      = single (0 : ZMod p) ((splitLast v).2 : ZMod m) + toAlg m p 1 (splitLast v).1 := by
          simp [rot1, toAlg]
    _ = toAlg m p 1 (splitLast v).1 + single (0 : ZMod p) ((splitLast v).2 : ZMod m) := add_comm _ _
    _ = single (1 : ZMod p) (1 : ZMod m) * toAlg m p 0 (splitLast v).1 +
        single (1 : ZMod p) (1 : ZMod m) *
          single ((0 + (splitLast v).1.length : ℕ) : ZMod p) ((splitLast v).2 : ZMod m) := by
          rw [toAlg_shift, single_mul_single, one_mul, hidx]
    _ = single (1 : ZMod p) (1 : ZMod m) *
        (toAlg m p 0 (splitLast v).1 +
          single ((0 + (splitLast v).1.length : ℕ) : ZMod p) ((splitLast v).2 : ZMod m)) := by
          rw [← mul_add]
    _ = single (1 : ZMod p) (1 : ZMod m) * toAlg m p 0 ((splitLast v).1 ++ [(splitLast v).2]) := by
          rw [← toAlg_append_singleton m p 0 (splitLast v).1 (splitLast v).2]
    _ = single (1 : ZMod p) (1 : ZMod m) * toAlg m p 0 v := by rw [heapp]

private def zipAddMod (m c : ℕ) : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => ((x + c * y) % m) :: zipAddMod m c xs ys
  | _, _ => []

private lemma zipAddMod_length (m c : ℕ) :
    ∀ u v : List ℕ, u.length = v.length → (zipAddMod m c u v).length = u.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [zipAddMod, List.length_cons] at h ⊢
    exact congrArg Nat.succ (zipAddMod_length m c xs ys (by omega))
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private lemma toAlg_zipAddMod (m p c : ℕ) :
    ∀ i u v, u.length = v.length →
      toAlg m p i (zipAddMod m c u v) =
        toAlg m p i u + single (0 : ZMod p) (c : ZMod m) * toAlg m p i v
  | _, [], [], _ => by simp [zipAddMod, toAlg]
  | i, x :: xs, y :: ys, h => by
    simp only [List.length_cons] at h
    simp only [zipAddMod, toAlg, mul_add, single_mul_single, zero_add]
    rw [toAlg_zipAddMod m p c (i + 1) xs ys (by omega)]
    have hc : (((x + c * y) % m : ℕ) : ZMod m) = (x : ZMod m) + (c : ZMod m) * (y : ZMod m) := by
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    rw [hc, single_add]
    abel
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h

private def polyMulLoop (m : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ
  | [], _, acc => acc
  | c :: cs, curV, acc =>
    let acc' := if c == 0 then acc else zipAddMod m c acc curV
    polyMulLoop m cs (rot1 curV) acc'

private lemma polyMulLoop_spec (m p : ℕ) (hp : 0 < p) :
    ∀ u curV acc, curV.length = p → acc.length = p →
      (polyMulLoop m u curV acc).length = p ∧
      toAlg m p 0 (polyMulLoop m u curV acc) =
        toAlg m p 0 acc + toAlg m p 0 u * toAlg m p 0 curV
  | [], curV, acc, _, hacc => by simp [polyMulLoop, toAlg, hacc]
  | c :: cs, curV, acc, hcur, hacc => by
    have hne : curV ≠ [] := by intro h; subst h; simp at hcur; omega
    have hrot_len : (rot1 curV).length = p := by rw [rot1_length curV hne, hcur]
    have hrot_alg : toAlg m p 0 (rot1 curV) =
        single (1 : ZMod p) (1 : ZMod m) * toAlg m p 0 curV :=
      toAlg_rot1 m p curV hcur hp
    unfold polyMulLoop
    have hstep :
        let acc' := if c == 0 then acc else zipAddMod m c acc curV
        acc'.length = p ∧
        toAlg m p 0 acc' = toAlg m p 0 acc + single (0 : ZMod p) (c : ZMod m) * toAlg m p 0 curV := by
      by_cases hc : c = 0
      · subst hc; simp [hacc]
      · have hbf : (c == 0) = false := beq_false_of_ne hc
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by rw [zipAddMod_length m c acc curV (by omega), hacc],
               toAlg_zipAddMod m p c 0 acc curV (by omega)⟩
    obtain ⟨hacc'_len, hacc'_alg⟩ := hstep
    obtain ⟨hlen, halg⟩ := polyMulLoop_spec m p hp cs (rot1 curV) _ hrot_len hacc'_len
    refine ⟨hlen, ?_⟩
    rw [halg, hacc'_alg, hrot_alg]
    simp only [toAlg, Nat.cast_zero]
    rw [← toAlg_shift m p 0 cs]
    ring

private def polyMul (m p : ℕ) (u v : List ℕ) : List ℕ :=
  polyMulLoop m u v (List.replicate p 0)

private lemma polyMul_spec (m p : ℕ) (hp : 0 < p) (u v : List ℕ) (hv : v.length = p) :
    (polyMul m p u v).length = p ∧
    toAlg m p 0 (polyMul m p u v) = toAlg m p 0 u * toAlg m p 0 v := by
  obtain ⟨hlen, halg⟩ := polyMulLoop_spec m p hp u v (List.replicate p 0) hv (List.length_replicate)
  rw [toAlg_replicate_zero, zero_add] at halg
  exact ⟨hlen, halg⟩

private def polyOne (p : ℕ) : List ℕ := 1 :: List.replicate (p - 1) 0

private lemma polyOne_spec (m p : ℕ) (hp : 0 < p) :
    (polyOne p).length = p ∧ toAlg m p 0 (polyOne p) = 1 := by
  refine ⟨by simp [polyOne]; omega, ?_⟩
  simp only [polyOne, toAlg, Nat.cast_zero, Nat.cast_one, toAlg_replicate_zero, add_zero]
  rfl

private def polyPow (m p : ℕ) : ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _ => polyOne p
  | fuel + 1, base, e =>
    if e == 0 then polyOne p
    else
      let half := polyPow m p fuel (polyMul m p base base) (e / 2)
      if e % 2 == 1 then polyMul m p half base else half

private lemma polyPow_spec (m p : ℕ) (hp : 0 < p) :
    ∀ fuel base e, base.length = p → e < 2 ^ fuel →
      (polyPow m p fuel base e).length = p ∧
      toAlg m p 0 (polyPow m p fuel base e) = (toAlg m p 0 base) ^ e
  | 0, base, e, _, he => by
    have : e = 0 := by omega
    subst this
    simpa [polyPow] using polyOne_spec m p hp
  | fuel + 1, base, e, hbase, he => by
    unfold polyPow
    by_cases h0 : e = 0
    · subst h0; simpa using polyOne_spec m p hp
    · have h0f : (e == 0) = false := beq_false_of_ne h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hsq_len, hsq_alg⟩ := polyMul_spec m p hp base base hbase
      have hdiv : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      obtain ⟨hh_len, hh_alg⟩ := polyPow_spec m p hp fuel (polyMul m p base base) (e / 2) hsq_len hdiv
      rw [hsq_alg, ← sq, ← pow_mul] at hh_alg
      by_cases h1 : e % 2 = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        obtain ⟨hm_len, hm_alg⟩ := polyMul_spec m p hp _ base hbase
        refine ⟨hm_len, ?_⟩
        rw [hm_alg, hh_alg, ← pow_succ]
        congr 1; omega
      · have h1f : (e % 2 == 1) = false := beq_false_of_ne h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hh_len, ?_⟩
        rw [hh_alg]
        congr 1; omega

private lemma toAlg_coeff (m p : ℕ) :
    ∀ i v r, i + v.length ≤ p → r < p →
      (toAlg m p i v).coeff (r : ZMod p) =
        if i ≤ r ∧ r < i + v.length then (v.getD (r - i) 0 : ZMod m) else 0
  | i, [], r, _, _ => by simp [toAlg]
  | i, c :: cs, r, hlen, hr => by
    simp only [List.length_cons] at hlen ⊢
    simp only [toAlg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    rw [toAlg_coeff m p (i + 1) cs r (by omega) hr]
    have hieq : ((i : ZMod p) = (r : ZMod p)) ↔ i = r := by
      have : NeZero p := ⟨by omega⟩
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hr] at hv
        exact hv
      · intro h; subst h; rfl
    by_cases hir : i = r
    · subst hir
      simp [show ¬ (i + 1 ≤ i ∧ i < i + 1 + cs.length) by omega,
        show i ≤ i ∧ i < i + (cs.length + 1) by omega]
    · have hne : (i : ZMod p) ≠ (r : ZMod p) := mt hieq.mp hir
      simp only [hne, ↓reduceIte, zero_add]
      by_cases hrange : i + 1 ≤ r ∧ r < i + 1 + cs.length
      · have hr2 : i ≤ r ∧ r < i + (cs.length + 1) := by omega
        simp only [hrange, hr2, ↓reduceIte]
        have hsub : r - i = (r - (i + 1)) + 1 := by omega
        rw [hsub, List.getD_cons_succ]
      · have hr2 : ¬ (i ≤ r ∧ r < i + (cs.length + 1)) := by omega
        simp only [hrange, hr2, ↓reduceIte]

private def polyBase (m p : ℕ) : List ℕ := (m - 1) :: 1 :: List.replicate (p - 2) 0

private lemma polyBase_spec (m p : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    (polyBase m p).length = p ∧
    toAlg m p 0 (polyBase m p) = single (1 : ZMod p) (1 : ZMod m) - 1 := by
  refine ⟨by simp [polyBase]; omega, ?_⟩
  simp only [polyBase, toAlg, Nat.cast_zero, Nat.cast_one, toAlg_replicate_zero, add_zero]
  have hm1 : ((m - 1 : ℕ) : ZMod m) = (-1 : ZMod m) := by
    have h : ((m - 1 : ℕ) : ZMod m) + ((1 : ℕ) : ZMod m) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hm, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left (by simpa using h)
  rw [hm1]
  have h1 : (1 : AddMonoidAlgebra (ZMod m) (ZMod p)) = single (0 : ZMod p) (1 : ZMod m) := rfl
  rw [h1, sub_eq_add_neg, add_comm, ← single_neg]
  simp

private lemma not_dvd_of_polyPow (n p q k r : ℕ)
    (hp : 2 ≤ p) (hq : q.Prime) (hk : 1 ≤ k) (hn : n < 256) (hr : r < p)
    (hne : ((polyPow (q ^ k) p 8 (polyBase (q ^ k) p) n).getD r 0) % (q ^ k) ≠
      ((if r == n % p then 1 else 0) + q ^ k - (if r == 0 then 1 else 0)) % (q ^ k)) :
    ¬ (X ^ p - 1 : (ZMod (q ^ k))[X]) ∣ (X - 1) ^ n - (X ^ n - 1) := by
  set m := q ^ k
  have hm2 : 2 ≤ m := by
    have hq2 := hq.two_le
    calc 2 ≤ q := hq2
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk
  intro hdvd
  let R := AddMonoidAlgebra (ZMod m) (ZMod p)
  let a : R := single (1 : ZMod p) (1 : ZMod m)
  have hap : a ^ p = 1 := by
    change single (1 : ZMod p) (1 : ZMod m) ^ p = 1
    rw [single_pow, one_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  have hev := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap (ZMod m) R) a hdvd
    (by simp [Polynomial.eval₂_pow, hap])
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_one, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one,
    sub_eq_zero] at hev
  obtain ⟨hb_len, hb_alg⟩ := polyBase_spec m p hp (by omega)
  obtain ⟨hp_len, hp_alg⟩ := polyPow_spec m p (by omega) 8 (polyBase m p) n hb_len hn
  rw [hb_alg] at hp_alg
  have hcr := congrArg (fun u : R => u.coeff (r : ZMod p)) (hp_alg.trans hev)
  have hlhs := toAlg_coeff m p 0 (polyPow m p 8 (polyBase m p) n) r (by omega) hr
  simp only [Nat.zero_le, Nat.zero_add, hp_len, hr, and_self, ↓reduceIte, Nat.sub_zero] at hlhs
  rw [hlhs] at hcr
  haveI : NeZero p := ⟨by omega⟩
  have hrhs : (a ^ n - 1 : R).coeff (r : ZMod p) =
      (((if r == n % p then 1 else 0) + m - (if r == 0 then 1 else 0) : ℕ) : ZMod m) := by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have han : (a ^ n).coeff (r : ZMod p) = if (n : ZMod p) = (r : ZMod p) then 1 else 0 := by
      change (single (1 : ZMod p) (1 : ZMod m) ^ n).coeff (r : ZMod p) = _
      rw [single_pow, one_pow, nsmul_eq_mul, mul_one, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
    have hone : (1 : R).coeff (r : ZMod p) = if (0 : ZMod p) = (r : ZMod p) then 1 else 0 := by
      change (single (0 : ZMod p) (1 : ZMod m)).coeff (r : ZMod p) = _
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [han, hone]
    have h1 : ((n : ZMod p) = (r : ZMod p)) ↔ r = n % p := by
      rw [← ZMod.natCast_mod n p]
      have hmod : n % p < p := Nat.mod_lt n (by omega)
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt hmod, ZMod.val_natCast_of_lt hr] at hv
        exact hv.symm
      · intro h; rw [h]
    have h0 : ((0 : ZMod p) = (r : ZMod p)) ↔ r = 0 := by
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt hr] at hv
        exact hv.symm
      · intro h; rw [h, Nat.cast_zero]
    simp only [h1, h0]
    have hb1 : (if r = n % p then (1 : ZMod m) else 0) =
        ((if (r == n % p) = true then 1 else 0 : ℕ) : ZMod m) := by
      by_cases h : r = n % p <;> simp [h]
    have hb0 : (if r = 0 then (1 : ZMod m) else 0) =
        ((if (r == 0) = true then 1 else 0 : ℕ) : ZMod m) := by
      by_cases h : r = 0 <;> simp [h]
    rw [hb1, hb0]
    set a1 : ℕ := if (r == n % p) = true then 1 else 0
    set a0 : ℕ := if (r == 0) = true then 1 else 0
    have ha0 : a0 ≤ a1 + m := by
      have : a0 ≤ 1 := by simp only [a0]; split_ifs <;> omega
      omega
    symm
    apply eq_sub_of_add_eq
    rw [← Nat.cast_add, Nat.sub_add_cancel ha0, Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [hrhs] at hcr
  haveI : NeZero m := ⟨by omega⟩
  have hval := congrArg ZMod.val hcr
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  exact hne hval

private def isWitPrime : ℕ → Bool
  | 3 | 5 | 7 | 11 | 29 => true
  | _ => false

private lemma isWitPrime_prime (q : ℕ) (h : isWitPrime q = true) : q.Prime := by
  unfold isWitPrime at h
  split at h <;> first | contradiction | norm_num

private def checkRow (row : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n, p, q, k, r) := row
  (2 ≤ p) && isWitPrime q && (1 ≤ k) && (n % (q ^ k) == 0) && (n < 256) && (r < p) &&
  (((polyPow (q ^ k) p 8 (polyBase (q ^ k) p) n).getD r 0) % (q ^ k) !=
    ((if r == n % p then 1 else 0) + q ^ k - (if r == 0 then 1 else 0)) % (q ^ k))

private def rows : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (75, 7, 3, 1, 2), (75, 11, 3, 1, 0), (75, 13, 3, 1, 0), (75, 17, 3, 1, 1),
  (75, 23, 3, 1, 2), (77, 5, 7, 1, 0), (81, 7, 3, 2, 5), (81, 11, 3, 2, 5),
  (81, 13, 3, 2, 1), (81, 17, 3, 2, 3), (81, 19, 3, 2, 8), (81, 23, 3, 2, 4),
  (85, 11, 5, 1, 0), (85, 13, 5, 1, 2), (87, 5, 3, 1, 3), (87, 7, 3, 1, 0),
  (87, 13, 29, 1, 3), (87, 17, 3, 1, 3), (87, 19, 3, 1, 3), (87, 23, 3, 1, 3),
  (91, 11, 7, 1, 0), (93, 5, 3, 1, 0), (93, 7, 3, 1, 0), (93, 11, 3, 1, 1),
  (93, 13, 3, 1, 3), (93, 17, 3, 1, 3), (93, 19, 3, 1, 3), (93, 29, 3, 1, 9),
  (95, 7, 5, 1, 1), (95, 11, 5, 1, 0), (95, 13, 5, 1, 0), (95, 17, 5, 1, 0),
  (99, 13, 3, 1, 3), (99, 17, 3, 1, 1), (99, 19, 3, 1, 5), (99, 23, 3, 1, 9),
  (99, 29, 3, 1, 3), (99, 31, 3, 1, 9), (105, 11, 3, 1, 0), (105, 17, 3, 1, 0),
  (105, 19, 3, 1, 1), (105, 23, 3, 1, 3), (105, 29, 3, 1, 0), (105, 31, 3, 1, 0),
  (111, 13, 3, 1, 1), (111, 17, 3, 1, 3), (111, 19, 3, 1, 3), (111, 23, 3, 1, 3),
  (111, 29, 3, 1, 1), (111, 31, 3, 1, 3), (115, 7, 5, 1, 1), (115, 11, 5, 1, 1),
  (115, 13, 5, 1, 0), (115, 17, 5, 1, 0), (117, 5, 3, 1, 0), (117, 7, 3, 1, 1),
  (117, 11, 3, 1, 2), (117, 17, 3, 1, 2), (117, 19, 3, 1, 5), (117, 23, 3, 1, 4),
  (117, 31, 3, 1, 5), (117, 37, 3, 1, 7), (119, 11, 7, 1, 1), (119, 13, 7, 1, 4),
  (121, 7, 11, 2, 0), (123, 5, 3, 1, 0), (123, 7, 3, 1, 1), (123, 11, 3, 1, 0),
  (123, 13, 3, 1, 1), (123, 17, 3, 1, 1), (123, 19, 3, 1, 0), (123, 23, 3, 1, 1),
  (123, 29, 3, 1, 0), (123, 37, 3, 1, 0), (125, 11, 5, 2, 1), (125, 13, 5, 2, 9),
  (125, 17, 5, 2, 7), (125, 19, 5, 2, 5), (125, 23, 5, 2, 2), (129, 7, 3, 1, 0),
  (129, 11, 3, 1, 0), (129, 17, 3, 1, 0), (129, 19, 3, 1, 1), (129, 23, 3, 1, 1),
  (129, 29, 3, 1, 1), (129, 31, 3, 1, 0), (129, 37, 3, 1, 0), (129, 41, 3, 1, 2),
  (133, 5, 7, 1, 1), (133, 13, 7, 1, 1), (133, 17, 7, 1, 0), (135, 7, 3, 1, 3),
  (135, 11, 3, 1, 4), (135, 13, 3, 1, 1), (135, 19, 3, 1, 5), (135, 23, 3, 1, 4),
  (135, 29, 3, 1, 21), (135, 31, 3, 1, 15), (135, 37, 3, 1, 7), (135, 41, 3, 1, 13),
  (135, 43, 3, 1, 11)
]

private lemma rows_ok : rows.all checkRow = true := by decide +kernel

private def isPrimeLt141 (n : ℕ) : Bool :=
  (n == 2 || n == 3 || n == 5 || n == 7 || n == 11) ||
  (11 < n && n < 141 && n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0)

private lemma isPrimeLt141_iff (n : ℕ) (hn : n < 141) : isPrimeLt141 n = true ↔ n.Prime := by
  constructor
  · intro hp
    simp only [isPrimeLt141, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq, decide_eq_true_eq] at hp
    rcases hp with hsmall | ⟨⟨⟨⟨⟨⟨h11, _⟩, h2⟩, h3⟩, h5⟩, h7⟩, h11m⟩
    · rcases hsmall with (((rfl | rfl) | rfl) | rfl) | rfl <;> decide
    · by_cases hpp : n.Prime
      · exact hpp
      · exfalso
        set d := n.minFac
        have hdp : d.Prime := Nat.minFac_prime (by omega)
        have hddvd : d ∣ n := Nat.minFac_dvd n
        have hdsq : d * d ≤ n := by
          have := Nat.minFac_sq_le_self (by omega : 0 < n) hpp
          simpa [sq] using this
        have hdlt : d ≤ 11 := by nlinarith
        have hd2 : 2 ≤ d := hdp.two_le
        interval_cases d
        · exact h2 (Nat.mod_eq_zero_of_dvd hddvd)
        · exact h3 (Nat.mod_eq_zero_of_dvd hddvd)
        · exact absurd hdp (by decide)
        · exact h5 (Nat.mod_eq_zero_of_dvd hddvd)
        · exact absurd hdp (by decide)
        · exact h7 (Nat.mod_eq_zero_of_dvd hddvd)
        · exact absurd hdp (by decide)
        · exact absurd hdp (by decide)
        · exact absurd hdp (by decide)
        · exact h11m (Nat.mod_eq_zero_of_dvd hddvd)
  · intro hp
    simp only [isPrimeLt141, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq, decide_eq_true_eq]
    by_cases h11 : n ≤ 11
    · left
      have h2 := hp.two_le
      interval_cases n <;> simp_all <;> exact absurd hp (by decide)
    · right
      have aux : ∀ d, d.Prime → d < n → n % d ≠ 0 := fun d hd hlt hm => by
        have := (Nat.prime_dvd_prime_iff_eq hd hp).mp (Nat.dvd_of_mod_eq_zero hm)
        omega
      refine ⟨⟨⟨⟨⟨⟨by omega, hn⟩, aux 2 (by decide) (by omega)⟩, aux 3 (by decide) (by omega)⟩,
        aux 5 (by decide) (by omega)⟩, aux 7 (by decide) (by omega)⟩, aux 11 (by decide) (by omega)⟩

private def minFacLt141 (n : ℕ) : ℕ :=
  if n % 2 == 0 then 2
  else if n % 3 == 0 then 3
  else if n % 5 == 0 then 5
  else if n % 7 == 0 then 7
  else if n % 11 == 0 then 11
  else n

private lemma minFacLt141_le (n : ℕ) (hn : 2 ≤ n) (hlt : n < 141) :
    n.minFac = minFacLt141 n := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have h2le : 2 ≤ n.minFac := hp.two_le
  unfold minFacLt141
  by_cases h2 : n % 2 = 0
  · simp only [h2, beq_self_eq_true, ↓reduceIte]
    have hd : n.minFac ≤ 2 := Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2)
    omega
  · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
    have hne2 : n.minFac ≠ 2 := fun h => h2 (Nat.mod_eq_zero_of_dvd (h ▸ Nat.minFac_dvd n))
    by_cases h3 : n % 3 = 0
    · simp only [h3, beq_self_eq_true, ↓reduceIte]
      have hd : n.minFac ≤ 3 := Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h3)
      omega
    · simp only [beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte]
      have hne3 : n.minFac ≠ 3 := fun h => h3 (Nat.mod_eq_zero_of_dvd (h ▸ Nat.minFac_dvd n))
      by_cases h5 : n % 5 = 0
      · simp only [h5, beq_self_eq_true, ↓reduceIte]
        have hd : n.minFac ≤ 5 := Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h5)
        set d := n.minFac
        interval_cases d <;> first | omega | exact absurd hp (by decide)
      · simp only [beq_false_of_ne h5, Bool.false_eq_true, ↓reduceIte]
        have hne5 : n.minFac ≠ 5 := fun h => h5 (Nat.mod_eq_zero_of_dvd (h ▸ Nat.minFac_dvd n))
        by_cases h7 : n % 7 = 0
        · simp only [h7, beq_self_eq_true, ↓reduceIte]
          have hd : n.minFac ≤ 7 := Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h7)
          set d := n.minFac
          interval_cases d <;> first | omega | exact absurd hp (by decide)
        · simp only [beq_false_of_ne h7, Bool.false_eq_true, ↓reduceIte]
          have hne7 : n.minFac ≠ 7 := fun h => h7 (Nat.mod_eq_zero_of_dvd (h ▸ Nat.minFac_dvd n))
          by_cases h11 : n % 11 = 0
          · simp only [h11, beq_self_eq_true, ↓reduceIte]
            have hd : n.minFac ≤ 11 := Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h11)
            set d := n.minFac
            interval_cases d <;> first | omega | exact absurd hp (by decide)
          · simp only [beq_false_of_ne h11, Bool.false_eq_true, ↓reduceIte]
            have hnp : n.Prime := by
              by_cases hn11 : n ≤ 11
              · interval_cases n <;> simp_all
              · exact (isPrimeLt141_iff n hlt).mp (by
                  simp only [isPrimeLt141, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
                  right; exact ⟨⟨⟨⟨⟨⟨by omega, hlt⟩, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩)
            exact hnp.minFac_eq

private def isAdmPair (n p : ℕ) : Bool :=
  !isPrimeLt141 n && (n % 2 == 1) && (3 ≤ minFacLt141 n) &&
  isPrimeLt141 p && ((p % 6 == 1) || (p % 6 == 5)) &&
  (2 ≤ n % p) && (n % p + 2 ≤ p) && ((p + 2) * minFacLt141 n ≤ n)

private def hasPair (n p : ℕ) : Bool :=
  rows.any (fun row => row.1 == n && row.2.1 == p)

private lemma cover_ok :
    (List.range 70).all (fun i =>
      let n := i + 71
      (List.range 45).all (fun p => !isAdmPair n p || hasPair n p)) = true := by
  decide +kernel

end AgrawalWindow140

theorem OMA.solution :
    OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p hlo hhi hnpr hodd hmin hp hp6 hmod1 hmod2 hle
  have hp_lt45 : p < 45 := by
    have h1 : (p + 2) * 3 ≤ n := le_trans (Nat.mul_le_mul_left (p + 2) hmin) hle
    omega
  have hmf : n.minFac = AgrawalWindow140.minFacLt141 n :=
    AgrawalWindow140.minFacLt141_le n (by omega) (by omega)
  have hadm : AgrawalWindow140.isAdmPair n p = true := by
    unfold AgrawalWindow140.isAdmPair
    have hnp_f : AgrawalWindow140.isPrimeLt141 n = false := by
      cases h : AgrawalWindow140.isPrimeLt141 n
      · rfl
      · exact absurd ((AgrawalWindow140.isPrimeLt141_iff n (by omega)).mp h) hnpr
    have hp_t : AgrawalWindow140.isPrimeLt141 p = true :=
      (AgrawalWindow140.isPrimeLt141_iff p (by omega)).mpr hp
    have hodd_m : n % 2 = 1 := Nat.odd_iff.mp hodd
    have hp6_b : ((p % 6 == 1) || (p % 6 == 5)) = true := by
      rcases hp6 with h | h <;> simp [h]
    simp only [hnp_f, Bool.not_false, hp_t, hp6_b, hodd_m, ← hmf,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩, hmin⟩, trivial⟩, trivial⟩, hmod1⟩, hmod2⟩, hle⟩
  have h1 := List.all_eq_true.mp AgrawalWindow140.cover_ok (n - 71) (List.mem_range.mpr (by omega))
  dsimp only at h1
  have hn_eq : n - 71 + 71 = n := by omega
  rw [hn_eq] at h1
  have h2 := List.all_eq_true.mp h1 p (List.mem_range.mpr hp_lt45)
  simp only [hadm, Bool.not_true, Bool.false_or] at h2
  obtain ⟨⟨n', p', q, k, r⟩, hmem, heq⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have hrok := List.all_eq_true.mp AgrawalWindow140.rows_ok (n', p', q, k, r) hmem
  simp only [AgrawalWindow140.checkRow, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, ne_eq] at hrok
  obtain ⟨⟨⟨⟨⟨⟨hp2, hqp⟩, hk1⟩, hdvd⟩, hn256⟩, hrp⟩, hne⟩ := hrok
  exact ⟨q, k, AgrawalWindow140.isWitPrime_prime q hqp, hk1, Nat.dvd_of_mod_eq_zero hdvd,
    AgrawalWindow140.not_dvd_of_polyPow n' p' q k r hp2
      (AgrawalWindow140.isWitPrime_prime q hqp) hk1 hn256 hrp (by simpa only [beq_iff_eq] using hne)⟩
