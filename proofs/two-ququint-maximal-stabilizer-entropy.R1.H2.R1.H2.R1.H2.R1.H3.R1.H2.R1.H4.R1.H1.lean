import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

-- Credit: @doncan-orozco (sums of squares for the single shifts, their use in the 15-point checker,
-- and all certificate data below)
-- Source: https://lefttosolve.com/api/submissions/131bbeb7353dd5dd25265501 (my proof of a sibling step:
-- `shift_bound`, the bucket lemmas and `sos105_sound_free` are taken from it unchanged; the certificate data
-- below are new)
-- The lemmas on transfers between shifts are taken unchanged from my proof of
-- two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H3.R1.H4.R1.H4
-- The generic lemmas and the 15-point checker are reused from the merged proof of a sibling step:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/88021227ae8266f93f195a3cbb290311e54e42f3/proofs/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.lean
-- whose own credits are:
-- Credit: PythonProgrammer77 (15点に合わせて調整した平方和検証器の原著者)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/95f6b96ded34feae8f0fc96bc9132800390f4f41/proofs/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.lean (PR #386645)

-- Smart-turtle's separate computational result gives 7841/100000 for support size at most 15.
-- Credit: https://gist.github.com/Smart-turtle/4b0e69a4fc08476f5167f87966df57d0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/be5ccc6b1a41ea597cfc4e6171d3b39fd29ac69d/proofs/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.lean (PR #387962)
-- Credit: PythonProgrammer77 (7点支持の平方和検証器と証明書)
/-!
Each of the 19 supports has 15 points. The reused checker works with a quartic form in the squared
moduli of the amplitudes. As in my proof named above, the autocorrelation terms of all twelve shifts are
first bounded below, together with the squared moduli, by a sum of squares in the products of the
shifted amplitudes that keeps their phases (`shift_bound`). The resulting weights enter the quartic
form, which then has an exact integer sum-of-squares certificate.

Most supports go through one common theorem, `bound_of`. For `Mask13B7F3`, `Mask13B7F6`, `Mask13CFED`
and `Mask31A7F7` products of eight amplitudes that occur for several shifts are first moved between the
shifts (`shift_bound_transfer`, `moved_cancel`, `bound_ofT`).

The certificate data are packed: a table is one number whose digits, in a base that is a power of two,
are its entries (`unpackRow`, `unpackLow`, `unpackInts`, `unpackTri`, `unpackT`). Nothing is assumed
about the packing, since every check is run by the kernel on the lists the decoder returns.

To keep the check small, pairs whose coefficient vanishes are skipped, the list of weights is narrowed
before the inner loops, and each dot product of two certificate rows is read off from one
multiplication; all three are proved equal to the plain checks. Lemmas of the reused files that are not
needed here are left out.
-/
namespace SevenPointCertificate
open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators
private def pair (a b : ZMod 5) : F2 := fun i => if i = 0 then a else b
private lemma pair_eta (x : F2) : pair (x 0) (x 1) = x := by
  funext i; fin_cases i <;> rfl
private noncomputable def ac (g : F2 -> ℂ) (h : F2) : ℂ :=
  ∑ x : F2, g (x + h) * star (g x)
private noncomputable def Aval (g : F2 -> ℂ) : ℝ := ∑ x : F2, ‖g x‖ ^ 2
private noncomputable def Bval (g : F2 -> ℂ) : ℝ := ∑ x : F2, (‖g x‖ ^ 2) ^ 2
private noncomputable def extraG (g : F2 -> ℂ) : ℝ :=
  ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac g h‖ ^ 2
private def f2OfNat (n : Nat) : F2 := pair ((n / 5 : Nat) : ZMod 5) ((n % 5 : Nat) : ZMod 5)
private def natOfF2 (x : F2) : Nat := 5 * (x 0).val + (x 1).val
private lemma f2OfNat_natOfF2 (x : F2) : f2OfNat (natOfF2 x) = x := by
  have h : ∀ a b : ZMod 5, f2OfNat (5 * a.val + b.val) = pair a b := by decide
  rw [← pair_eta x]
  exact h (x 0) (x 1)
private lemma natOfF2_f2OfNat (n : Nat) (hn : n < 25) : natOfF2 (f2OfNat n) = n := by
  have h : ∀ k : Fin 25, natOfF2 (f2OfNat k.val) = k.val := by decide
  exact h ⟨n, hn⟩
private lemma natOfF2_inj : Function.Injective natOfF2 := by
  intro x y h
  have := congrArg f2OfNat h
  rwa [f2OfNat_natOfF2, f2OfNat_natOfF2] at this
private def subF2Nat (a b : Nat) : Nat :=
  5 * ((a / 5 + 5 - b / 5) % 5) + (a % 5 + 5 - b % 5) % 5
private lemma subF2Nat_spec (x y : F2) :
    subF2Nat (natOfF2 x) (natOfF2 y) = natOfF2 (x - y) := by
  have h : ∀ a b c d : ZMod 5,
      subF2Nat (5 * a.val + b.val) (5 * c.val + d.val) =
        5 * (a - c).val + (b - d).val := by decide
  exact h (x 0) (x 1) (y 0) (y 1)
private def setOfPts (pts : List Nat) : Finset F2 :=
  (pts.map f2OfNat).toFinset
private lemma mem_setOfPts_iff (pts : List Nat) (hvalid : ∀ p ∈ pts, p < 25) (x : F2) :
    x ∈ setOfPts pts ↔ natOfF2 x ∈ pts := by
  unfold setOfPts
  rw [List.mem_toFinset, List.mem_map]
  constructor
  . rintro ⟨p, hp, rfl⟩
    rwa [natOfF2_f2OfNat p (hvalid p hp)]
  . intro hx
    exact ⟨natOfF2 x, hx, f2OfNat_natOfF2 x⟩
private def getDNat : List Nat -> Nat -> Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getDNat xs n
private lemma getDNat_eq_getElem (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    getDNat xs i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
private lemma getDNat_mem (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    getDNat xs i ∈ xs := by
  rw [getDNat_eq_getElem xs i hi]
  exact List.getElem_mem hi
private lemma sum_setOfPts {M : Type*} [AddCommMonoid M] (pts : List Nat)
    (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < 25) (f : F2 -> M) :
    ∑ x ∈ setOfPts pts, f x = ∑ i ∈ Finset.range pts.length, f (f2OfNat (getDNat pts i)) := by
  have hnd_map : (pts.map f2OfNat).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnd
    have := congrArg natOfF2 hab
    rwa [natOfF2_f2OfNat a (hlt a ha), natOfF2_f2OfNat b (hlt b hb)] at this
  unfold setOfPts
  rw [List.sum_toFinset _ hnd_map, List.map_map]
  have hsum : ∀ (l : List Nat) (g : Nat -> M),
      (l.map g).sum = ∑ i ∈ Finset.range l.length, g (getDNat l i) := by
    intro l g
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
        getDNat, ih, add_comm]
  exact hsum pts (fun p => f (f2OfNat p))
private def ptsValid (pts : List Nat) : Bool :=
  pts.all (· < 25) && pts.Nodup
private lemma ptsValid_spec (pts : List Nat) (h : ptsValid pts = true) :
    (∀ p ∈ pts, p < 25) /\ pts.Nodup := by
  simp only [ptsValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h
private def pairsList (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun i => (List.range (m - i)).map fun d => (i, i + d)
private lemma mem_pairsList_iff (m : Nat) (p : Nat × Nat) :
    p ∈ pairsList m ↔ p.1 <= p.2 /\ p.2 < m := by
  unfold pairsList
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  . rintro ⟨i, hi, d, hd, heq⟩
    cases heq; omega
  . rintro ⟨h1, h2⟩
    exact ⟨p.1, by omega, p.2 - p.1, by omega, Prod.ext rfl (by dsimp; omega)⟩
private def cIntPQ (pts : List Nat) (p_num q_den : Nat) (p0 p1 q0 q1 : Nat) : Int :=
  let L : Int := 4 * (q_den : Int)
  let hit (i j k l : Nat) : Int :=
    let d1 := subF2Nat (getDNat pts i) (getDNat pts j)
    let d2 := subF2Nat (getDNat pts k) (getDNat pts l)
    if d1 != 0 && d1 == d2 then L else 0
  let ex : Int :=
    if p0 == p1 then
      if q0 == q1 then hit p0 q0 q0 p0
      else hit p0 q0 q1 p0 + hit p0 q1 q0 p0
    else
      if q0 == q1 then hit p0 q0 q0 p1 + hit p1 q0 q0 p0
      else hit p0 q0 q1 p1 + hit p0 q1 q0 p1 + hit p1 q0 q1 p0 + hit p1 q1 q0 p0
  let diag : Int :=
    if p0 == q0 && p1 == q1 then
      if p0 == p1 then (q_den : Int) - 4 * (p_num : Int)
      else -(8 * (p_num : Int))
    else 0
  ex + diag
private lemma sum_4tuple_regroup {M : Type*} [AddCommMonoid M] (m : Nat)
    (F : Nat -> Nat -> Nat -> Nat -> M) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
      F i j k l) =
    ∑ p ∈ (pairsList m).toFinset, ∑ q ∈ (pairsList m).toFinset,
      if p.1 = p.2 then
        if q.1 = q.2 then F p.1 q.1 q.1 p.1
        else F p.1 q.1 q.2 p.1 + F p.1 q.2 q.1 p.1
      else
        if q.1 = q.2 then F p.1 q.1 q.1 p.2 + F p.2 q.1 q.1 p.1
        else F p.1 q.1 q.2 p.2 + F p.1 q.2 q.1 p.2 + F p.2 q.1 q.2 p.1 + F p.2 q.2 q.1 p.1 := by

  have h2 : ∀ (G : Nat -> Nat -> M),
      (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, G a b) =
        ∑ p ∈ (pairsList m).toFinset, if p.1 = p.2 then G p.1 p.1 else G p.1 p.2 + G p.2 p.1 := by
    intro G
    have hsplit : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        G a b = (if a = b then G a a else 0) + (if a < b then G a b else 0) +
          (if b < a then G a b else 0) := by
      intro a _ b _
      rcases lt_trichotomy a b with hlt | rfl | hgt
      . simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
      . simp
      . simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
    have hL : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, G a b) =
        (∑ a ∈ Finset.range m, G a a) +
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b + G b a else 0 := by
      calc ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, G a b
          = ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
              ((if a = b then G a a else 0) + (if a < b then G a b else 0) +
               (if b < a then G a b else 0)) :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hsplit a ha b hb
        _ = (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a = b then G a a else 0) +
            (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b else 0) +
            (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if b < a then G a b else 0) := by
            simp_rw [Finset.sum_add_distrib]
        _ = (∑ a ∈ Finset.range m, G a a) +
            ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b + G b a else 0 := by
            have hd : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a = b then G a a else 0) =
                ∑ a ∈ Finset.range m, G a a := Finset.sum_congr rfl fun a ha => by simp [ha]
            have hsw : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if b < a then G a b else 0) =
                ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G b a else 0 := by
              rw [Finset.sum_comm]
            rw [hd, hsw, add_assoc]
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    have hR : (∑ p ∈ (pairsList m).toFinset, if p.1 = p.2 then G p.1 p.1 else G p.1 p.2 + G p.2 p.1) =
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          if a <= b then (if a = b then G a a else G a b + G b a) else 0 := by
      have hset : (pairsList m).toFinset =
          (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 <= p.2 := by
        ext p; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range]; omega
      rw [hset, Finset.sum_filter, Finset.sum_product]
    rw [hL, hR]
    have hsplitR : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        (if a <= b then (if a = b then G a a else G a b + G b a) else 0) =
          (if a = b then G a a else 0) + (if a < b then G a b + G b a else 0) := by
      intro a _ b _
      rcases lt_trichotomy a b with hlt | rfl | hgt
      . simp [le_of_lt hlt, ne_of_lt hlt, hlt]
      . simp
      . simp [not_le_of_gt hgt, ne_of_gt hgt, not_lt_of_gt hgt]
    have hR2 : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          if a <= b then (if a = b then G a a else G a b + G b a) else 0) =
        (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a = b then G a a else 0) +
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b + G b a else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hsplitR a ha b hb
    rw [hR2]
    congr 1
    exact (Finset.sum_congr rfl fun a ha => by simp [ha]).symm

  calc (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, F i j k l)
      = ∑ i ∈ Finset.range m, ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, F i j k l)
            = ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l :=
              Finset.sum_comm
    _ = ∑ p ∈ (pairsList m).toFinset,
          if p.1 = p.2 then ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F p.1 j k p.1
          else (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F p.1 j k p.2) +
               (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F p.2 j k p.1) :=
        h2 (fun i l => ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l)
    _ = ∑ p ∈ (pairsList m).toFinset, ∑ q ∈ (pairsList m).toFinset,
          if p.1 = p.2 then
            if q.1 = q.2 then F p.1 q.1 q.1 p.1
            else F p.1 q.1 q.2 p.1 + F p.1 q.2 q.1 p.1
          else
            if q.1 = q.2 then F p.1 q.1 q.1 p.2 + F p.2 q.1 q.1 p.1
            else F p.1 q.1 q.2 p.2 + F p.1 q.2 q.1 p.2 + F p.2 q.1 q.2 p.1 + F p.2 q.2 q.1 p.1 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.1 = p.2
        . simp only [hp, ↓reduceIte]
          exact h2 (fun j k => F p.2 j k p.2)
        . simp only [hp, ↓reduceIte]
          rw [h2 (fun j k => F p.1 j k p.2), h2 (fun j k => F p.2 j k p.1),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by
            split_ifs <;> abel
private lemma diag_dom_herm_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (R : ι -> ι -> ℝ) (hsym : ∀ p ∈ s, ∀ q ∈ s, R p q = R q p)
    (hdd : ∀ p ∈ s, ∑ q ∈ s.erase p, |R p q| <= R p p)
    (u : ι -> ℂ) :
    0 <= (∑ p ∈ s, ∑ q ∈ s, ((R p q : ℝ) : ℂ) * u p * star (u q)).re := by
  have hre : (∑ p ∈ s, ∑ q ∈ s, ((R p q : ℝ) : ℂ) * u p * star (u q)).re =
      ∑ p ∈ s, ∑ q ∈ s, R p q * (u p * star (u q)).re := by
    simp only [Complex.re_sum, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hre]
  have hterm : ∀ p ∈ s, ∀ q ∈ s,
      (if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) ≤
        R p q * (u p * star (u q)).re := by
    intro p _ q _
    by_cases hpq : p = q
    . subst hpq
      have h1 : (u p * star (u p)).re = ‖u p‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [if_pos rfl, h1]
    . simp only [hpq, ↓reduceIte]
      have h1 : |(u p * star (u q)).re| <= ‖u p‖ * ‖u q‖ := by
        calc |(u p * star (u q)).re| <= ‖u p * star (u q)‖ := Complex.abs_re_le_norm _
          _ = ‖u p‖ * ‖u q‖ := by rw [norm_mul, norm_star]
      have h2 : ‖u p‖ * ‖u q‖ <= (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖u p‖ - ‖u q‖)]
      have h3 : |R p q * (u p * star (u q)).re| <= |R p q| * ((‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (abs_nonneg _)
      have h4 := neg_abs_le (R p q * (u p * star (u q)).re)
      linarith
  have hsum_le :
      (∑ p ∈ s, ∑ q ∈ s,
        if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) ≤
      ∑ p ∈ s, ∑ q ∈ s, R p q * (u p * star (u q)).re :=
    Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hterm p hp q hq
  have hsplit :
      (∑ p ∈ s, ∑ q ∈ s,
        if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) =
      ∑ p ∈ s, (R p p - ∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 := by
    have hinner : ∀ p ∈ s,
        (∑ q ∈ s, if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) =
        R p p * ‖u p‖ ^ 2 - (1 / 2 : ℝ) * (∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 -
          (1 / 2 : ℝ) * ∑ q ∈ s.erase p, |R p q| * ‖u q‖ ^ 2 := by
      intro p hp
      rw [← Finset.add_sum_erase s _ hp]
      simp only [↓reduceIte]
      have hrest : ∑ q ∈ s.erase p,
          (if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) =
          ∑ q ∈ s.erase p, (-(1 / 2 : ℝ) * (|R p q| * ‖u p‖ ^ 2) +
            -(1 / 2 : ℝ) * (|R p q| * ‖u q‖ ^ 2)) :=
        Finset.sum_congr rfl fun q hq => by
          simp only [Ne.symm (Finset.mem_erase.mp hq).1, ↓reduceIte]; ring
      rw [hrest, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hsym_sum :
        (∑ p ∈ s, (1 / 2 : ℝ) * ∑ q ∈ s.erase p, |R p q| * ‖u q‖ ^ 2) =
          ∑ p ∈ s, (1 / 2 : ℝ) * (∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 := by
      have h1 : ∀ p ∈ s, (∑ q ∈ s.erase p, |R p q| * ‖u q‖ ^ 2) =
          ∑ q ∈ s, if p ≠ q then |R p q| * ‖u q‖ ^ 2 else 0 := by
        intro p hp
        rw [← Finset.add_sum_erase s (fun q => if p ≠ q then |R p q| * ‖u q‖ ^ 2 else 0) hp]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun q hq => by simp [Ne.symm (Finset.mem_erase.mp hq).1]
      rw [← Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∑ q ∈ s, ∑ p ∈ s, (if p ≠ q then |R p q| * ‖u q‖ ^ 2 else 0) =
          ∑ q ∈ s, (∑ p ∈ s.erase q, |R q p|) * ‖u q‖ ^ 2 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [← Finset.add_sum_erase s _ hq]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p hp => by
          have hne := (Finset.mem_erase.mp hp).1
          simp only [hne, not_false_eq_true, ↓reduceIte]
          rw [hsym p (Finset.mem_erase.mp hp).2 q hq]
      rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hsym_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hnn : 0 <= ∑ p ∈ s, (R p p - ∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 :=
    Finset.sum_nonneg fun p hp => mul_nonneg (sub_nonneg.mpr (hdd p hp)) (sq_nonneg _)
  linarith
private lemma phi_eq_cIntPQ (pts : List Nat) (p_num q_den : Nat)
    (hvalid : ptsValid pts = true)
    (g : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> g x = 0) :
    ((4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ (pairsList pts.length).toFinset, ∑ q ∈ (pairsList pts.length).toFinset,
        ((cIntPQ pts p_num q_den p.1 p.2 q.1 q.2 : ℝ) : ℂ) *
          (g (f2OfNat (getDNat pts p.1)) * g (f2OfNat (getDNat pts p.2))) *
          star (g (f2OfNat (getDNat pts q.1)) * g (f2OfNat (getDNat pts q.2))) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let m := pts.length
  let z : Nat -> ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u : Nat × Nat -> ℂ := fun p => z p.1 * z p.2
  let Pset : Finset (Nat × Nat) := (pairsList m).toFinset
  let L : Int := 4 * (q_den : Int)
  let E := setOfPts pts
  have hnorm : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := fun w => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

  have hex_eq : ((extraG g : ℝ) : ℂ) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
        if subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 ∧
           subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts k) (getDNat pts l)
        then u (i, l) * star (u (j, k)) else 0 := by
    unfold extraG
    rw [Complex.ofReal_sum]
    have hac_expand : ∀ h : F2,
        ac g h = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j) = h then
            z i * star (z j) else 0 := by
      intro h
      have h1 : ac g h = ∑ x ∈ E, g (x + h) * star (g x) := by
        unfold ac; symm
        exact Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
      have h2 : ∑ x ∈ E, g (x + h) * star (g x) =
          ∑ x ∈ E, ∑ y ∈ E, if y - x = h then g y * star (g x) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxh : x + h ∈ E
        . rw [Finset.sum_eq_single (x + h)]
          . rw [if_pos (by abel)]
          . intro y _ hy; have hne : y - x ≠ h := fun heq => hy (by rw [← heq]; abel); rw [if_neg hne]
          . intro hn; exact absurd hxh hn
        . rw [hsupp _ hxh, zero_mul]; symm
          refine Finset.sum_eq_zero fun y hy => ?_
          have hne : y - x ≠ h := fun heq => hxh (by
            have : x + h = y := by rw [← heq]; abel
            rwa [this])
          rw [if_neg hne]
      rw [h1, h2]
      dsimp only [E]
      rw [sum_setOfPts pts hnd hlt]
      simp_rw [sum_setOfPts pts hnd hlt]
      rw [Finset.sum_comm]
    have hterm_h : ∀ h ∈ Finset.univ.erase (0 : F2),
        ((‖ac g h‖ ^ 2 : ℝ) : ℂ) =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
            if f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j) = h ∧
               f2OfNat (getDNat pts k) - f2OfNat (getDNat pts l) = h
            then u (i, l) * star (u (j, k)) else 0 := by
      intro h _
      rw [hnorm, hac_expand h, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h1 : f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j) = h <;>
        by_cases h2 : f2OfNat (getDNat pts k) - f2OfNat (getDNat pts l) = h
      . rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
        dsimp only [u]; rw [star_mul, star_mul, star_star]; ring
      . rw [if_pos h1, if_neg h2, if_neg (fun hc => h2 hc.2), star_zero, mul_zero]
      . rw [if_neg h1, if_pos h2, if_neg (fun hc => h1 hc.1), zero_mul]
      . rw [if_neg h1, if_neg h2, if_neg (fun hc => h1 hc.1), zero_mul]
    rw [Finset.sum_congr rfl hterm_h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hli : getDNat pts i < 25 := hlt _ (getDNat_mem pts i (Finset.mem_range.mp hi))
    have hlj : getDNat pts j < 25 := hlt _ (getDNat_mem pts j (Finset.mem_range.mp hj))
    have hlk : getDNat pts k < 25 := hlt _ (getDNat_mem pts k (Finset.mem_range.mp hk))
    have hll : getDNat pts l < 25 := hlt _ (getDNat_mem pts l (Finset.mem_range.mp hl))
    set d1F := f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j)
    set d2F := f2OfNat (getDNat pts k) - f2OfNat (getDNat pts l)
    have hd1 : natOfF2 d1F = subF2Nat (getDNat pts i) (getDNat pts j) := by
      dsimp only [d1F]; rw [← subF2Nat_spec, natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj]
    have hd2 : natOfF2 d2F = subF2Nat (getDNat pts k) (getDNat pts l) := by
      dsimp only [d2F]; rw [← subF2Nat_spec, natOfF2_f2OfNat _ hlk, natOfF2_f2OfNat _ hll]
    have hnat0 : natOfF2 (0 : F2) = 0 := by decide
    have h0eq : d1F = 0 ↔ subF2Nat (getDNat pts i) (getDNat pts j) = 0 := by
      rw [← hd1]; constructor
      . intro h; rw [h, hnat0]
      . intro h; apply natOfF2_inj; rw [h, hnat0]
    have heq12 : d1F = d2F ↔ subF2Nat (getDNat pts i) (getDNat pts j) =
        subF2Nat (getDNat pts k) (getDNat pts l) := by
      rw [← hd1, ← hd2]; exact ⟨congrArg natOfF2, fun h => natOfF2_inj h⟩
    by_cases hnz : d1F = 0
    . have hnz' := h0eq.mp hnz
      rw [if_neg (fun hc => hc.1 hnz')]
      refine Finset.sum_eq_zero fun h hh => ?_
      have hne0 := (Finset.mem_erase.mp hh).1
      rw [if_neg (fun ⟨hc, _⟩ => hne0 (hc.symm.trans hnz))]
    . have hnz' : subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 := fun hc => hnz (h0eq.mpr hc)
      rw [Finset.sum_eq_single d1F]
      . by_cases he : d1F = d2F
        . have he' := heq12.mp he
          rw [if_pos ⟨rfl, he.symm⟩, if_pos ⟨hnz', he'⟩]
        . have he' : subF2Nat (getDNat pts i) (getDNat pts j) ≠
              subF2Nat (getDNat pts k) (getDNat pts l) := fun hc => he (heq12.mpr hc)
          rw [if_neg (fun hc => he hc.2.symm), if_neg (fun hc => he' hc.2)]
      . intro h _ hne; rw [if_neg (fun hc => hne hc.1.symm)]
      . intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hnz, Finset.mem_univ _⟩) hnot

  let hit (i j k l : Nat) : Int :=
    let d1 := subF2Nat (getDNat pts i) (getDNat pts j)
    let d2 := subF2Nat (getDNat pts k) (getDNat pts l)
    if d1 != 0 && d1 == d2 then L else 0
  have hex_reg :
      ((4 * (q_den : ℝ) * extraG g : ℝ) : ℂ) =
        ∑ p ∈ Pset, ∑ q ∈ Pset,
          (((if p.1 == p.2 then
              if q.1 == q.2 then hit p.1 q.1 q.1 p.1
              else hit p.1 q.1 q.2 p.1 + hit p.1 q.2 q.1 p.1
            else
              if q.1 == q.2 then hit p.1 q.1 q.1 p.2 + hit p.2 q.1 q.1 p.1
              else hit p.1 q.1 q.2 p.2 + hit p.1 q.2 q.1 p.2 +
                   hit p.2 q.1 q.2 p.1 + hit p.2 q.2 q.1 p.1 : Int) : ℝ) : ℂ) *
            u p * star (u q) := by
    push_cast; rw [hex_eq, Finset.mul_sum]
    have hmul4 :
        (∑ i ∈ Finset.range m, ((4 : ℂ) * (q_den : ℂ)) *
          ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
            if subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 ∧
               subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts k) (getDNat pts l)
            then u (i, l) * star (u (j, k)) else 0) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          ((hit i j k l : ℝ) : ℂ) * (u (i, l) * star (u (j, k))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [hit]
      by_cases hc : subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 ∧
          subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts k) (getDNat pts l)
      . have hb : (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
            subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]; exact hc
        rw [if_pos hc, if_pos hb]; dsimp only [L]; push_cast; ring
      . have hb : (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
            subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) = false := by
          simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]
          tauto
        rw [if_neg hc, if_neg (by rw [hb]; decide)]; simp
    rw [hmul4, sum_4tuple_regroup m]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hu_comm : ∀ a b, u (b, a) = u (a, b) := fun a b => by dsimp only [u]; ring
    rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩; dsimp only
    by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
    . subst hp; subst hq; rw [if_pos rfl, if_pos rfl, if_pos (beq_self_eq_true _), if_pos (beq_self_eq_true _)]; ring
    . subst hp
      rw [if_pos rfl, if_neg hq, if_pos (beq_self_eq_true _), if_neg (by simp [hq])]
      push_cast; rw [hu_comm q1 q0]; ring
    . subst hq
      rw [if_neg hp, if_pos rfl, if_neg (by simp [hp]), if_pos (beq_self_eq_true _)]
      push_cast; rw [hu_comm p1 p0]; ring
    . rw [if_neg hp, if_neg hq, if_neg (by simp [hp]), if_neg (by simp [hq])]
      push_cast; rw [hu_comm p1 p0, hu_comm q1 q0]; ring

  have hdiag_eq :
      (((q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ Pset, ∑ q ∈ Pset,
          (((if p.1 == q.1 && p.2 == q.2 then
              if p.1 == p.2 then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int))
            else 0 : Int) : ℝ) : ℂ) * u p * star (u q) := by
    have hdiag_sum :
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          (((if p.1 == q.1 && p.2 == q.2 then
              if p.1 == p.2 then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int))
            else 0 : Int) : ℝ) : ℂ) * u p * star (u q)) =
        ∑ p ∈ Pset,
          (((if p.1 == p.2 then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) : ℂ) *
            ((‖z p.1‖ ^ 2 * ‖z p.2‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_eq_single p]
      . simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, mul_assoc]
        congr 1; dsimp only [u]
        rw [Complex.ofReal_mul, hnorm, hnorm, star_mul]; ring
      . intro q _ hqp
        have hne : (p.1 == q.1 && p.2 == q.2) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_contra h; push Not at h; exact hqp (Prod.ext h.1.symm h.2.symm)
        simp [hne]
      . intro hnot; exact absurd hp hnot
    rw [hdiag_sum]
    have hA : Aval g = ∑ i ∈ Finset.range m, ‖z i‖ ^ 2 := by
      have hsub : ∑ x ∈ E, ‖g x‖ ^ 2 = Aval g :=
        Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
      rw [← hsub, sum_setOfPts pts hnd hlt]
    have hB : Bval g = ∑ i ∈ Finset.range m, (‖z i‖ ^ 2) ^ 2 := by
      have hsub : ∑ x ∈ E, (‖g x‖ ^ 2) ^ 2 = Bval g :=
        Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
      rw [← hsub, sum_setOfPts pts hnd hlt]
    have hset : Pset = (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 <= p.2 := by
      ext p; simp only [Pset, List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range]; omega
    rw [hset, Finset.sum_filter, Finset.sum_product]
    have hreal : (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i <= j then
            ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
              (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
          else 0 := by
      rw [hA, hB, sq, Finset.sum_mul]
      have hsq_exp : (∑ i ∈ Finset.range m, ‖z i‖ ^ 2 * ∑ j ∈ Finset.range m, ‖z j‖ ^ 2) =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖z i‖ ^ 2 * ‖z j‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hsq_exp]
      have hA2 : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖z i‖ ^ 2 * ‖z j‖ ^ 2) =
          (∑ i ∈ Finset.range m, (‖z i‖ ^ 2) ^ 2) +
          2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0 := by
        have hsp : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
            ‖z i‖ ^ 2 * ‖z j‖ ^ 2 = (if i = j then (‖z i‖ ^ 2) ^ 2 else 0) +
              (if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) +
              (if j < i then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) := by
          intro i _ j _
          rcases lt_trichotomy i j with hlt | rfl | hgt
          . simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
          . simp; ring
          . simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
        calc ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖z i‖ ^ 2 * ‖z j‖ ^ 2
            = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i = j then (‖z i‖ ^ 2) ^ 2 else 0) +
              (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) +
              (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if j < i then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) := by
              simp_rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj
          _ = _ := by
              have hd : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i = j then (‖z i‖ ^ 2) ^ 2 else 0) =
                  ∑ i ∈ Finset.range m, (‖z i‖ ^ 2) ^ 2 := Finset.sum_congr rfl fun i hi => by simp [hi]
              have hsw : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if j < i then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) =
                  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0 := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
              rw [hd, hsw]; ring
      rw [hA2]
      have hR : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i <= j then
            ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
              (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
          else 0) =
          (∑ i ∈ Finset.range m, ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2) +
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0 := by
        have hsp : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
            (if i <= j then
              ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
                (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
            else 0) =
            (if i = j then ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2 else 0) +
            (if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0) := by
          intro i _ j _
          rcases lt_trichotomy i j with hlt | rfl | hgt
          . simp only [le_of_lt hlt, ↓reduceIte, beq_iff_eq, ne_of_lt hlt, hlt, zero_add]
            push_cast; ring
          . simp only [le_refl, ↓reduceIte, beq_self_eq_true, lt_self_iff_false, add_zero]
            push_cast; ring
          . simp [not_le_of_gt hgt, ne_of_gt hgt, not_lt_of_gt hgt]
        calc _ = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
                  if i = j then ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2 else 0) +
                ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
                  if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0 := by
              simp_rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj
          _ = _ := by
              congr 1; exact Finset.sum_congr rfl fun i hi => by simp [hi]
      rw [hR, ← Finset.mul_sum]
      have hpull : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0) =
          -(8 * (p_num : ℝ)) * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hpull]; ring
    rw [hreal]; push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i <= j <;> by_cases heq : i = j <;> simp [hij, heq]
  have hadd : ((4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
      ((4 * (q_den : ℝ) * extraG g : ℝ) : ℂ) + (((q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hadd, hex_reg, hdiag_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold cIntPQ; dsimp only [hit, L]; push_cast; ring

/-! ### Certificates for a single shift

`4 X + B + 8 A²` is a Hermitian form in the products `z i * z j` (`i ≤ j`). We subtract two sums of
squares, one in the products `z i * z j` grouped by the sum of the points and one in the products
`z i * star (z j)` grouped by the difference, and check diagonal dominance of what is left. -/

private def dotZ : List Int → List Int → Int
  | a :: xs, b :: ys => a * b + dotZ xs ys
  | _, _ => 0

private lemma dotZ_eq (n : Nat) (xs ys : List Int) (hx : xs.length ≤ n) :
    dotZ xs ys = ∑ r ∈ Finset.range n, xs.getD r 0 * ys.getD r 0 := by
  induction xs generalizing ys n with
  | nil => simp [dotZ]
  | cons a xs ih =>
    cases ys with
    | nil => simp [dotZ]
    | cons b ys =>
      cases n with
      | zero => simp at hx
      | succ n =>
        rw [Finset.sum_range_succ', dotZ, ih n ys (by simpa using hx)]
        simp [add_comm]

private lemma block_gram_nonneg {ι : Type*} (s : Finset ι) (κ : ι → Nat) (a : ι → List Int)
    (N n : Nat) (hκ : ∀ p ∈ s, κ p < N) (ha : ∀ p ∈ s, (a p).length ≤ n) (u : ι → ℂ) :
    0 ≤ (∑ p ∈ s, ∑ q ∈ s,
      (((if κ p = κ q then dotZ (a p) (a q) else 0 : Int) : ℝ) : ℂ) * u p * star (u q)).re := by
  have h : (∑ p ∈ s, ∑ q ∈ s,
      (((if κ p = κ q then dotZ (a p) (a q) else 0 : Int) : ℝ) : ℂ) * u p * star (u q)) =
      ∑ c ∈ Finset.range N, ∑ r ∈ Finset.range n,
        (∑ p ∈ s, if κ p = c then (((a p).getD r 0 : Int) : ℂ) * u p else 0) *
          star (∑ p ∈ s, if κ p = c then (((a p).getD r 0 : Int) : ℂ) * u p else 0) := by
    have h1 : ∀ c ∈ Finset.range N, ∀ r ∈ Finset.range n,
        (∑ p ∈ s, if κ p = c then (((a p).getD r 0 : Int) : ℂ) * u p else 0) *
          star (∑ p ∈ s, if κ p = c then (((a p).getD r 0 : Int) : ℂ) * u p else 0) =
        ∑ p ∈ s, ∑ q ∈ s, if κ p = c then (if κ q = c then
          (((a p).getD r 0 : Int) : ℂ) * (((a q).getD r 0 : Int) : ℂ) * (u p * star (u q)) else 0)
          else 0 := by
      intro c _ r _
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      by_cases h1 : κ p = c <;> by_cases h2 : κ q = c <;> simp [h1, h2]
      ring
    rw [Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun r hr => h1 c hc r hr]
    have h2 : ∀ c ∈ Finset.range N, (∑ r ∈ Finset.range n, ∑ p ∈ s, ∑ q ∈ s,
        if κ p = c then (if κ q = c then
          (((a p).getD r 0 : Int) : ℂ) * (((a q).getD r 0 : Int) : ℂ) * (u p * star (u q)) else 0)
          else 0) = ∑ p ∈ s, ∑ q ∈ s, ∑ r ∈ Finset.range n,
        if κ p = c then (if κ q = c then
          (((a p).getD r 0 : Int) : ℂ) * (((a q).getD r 0 : Int) : ℂ) * (u p * star (u q)) else 0)
          else 0 := by
      intro c _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h2]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.sum_eq_single (κ p)]
    · by_cases e : κ p = κ q
      · rw [if_pos e, dotZ_eq n _ _ (ha p hp)]
        push_cast
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [if_pos rfl, if_pos e.symm]; ring
      · rw [if_neg e]
        simp [Ne.symm e]
    · intro c _ hc
      exact Finset.sum_eq_zero fun r _ => by rw [if_neg (Ne.symm hc)]
    · intro hn
      exact absurd (Finset.mem_range.mpr (hκ p hp)) hn
  rw [h, Complex.re_sum]
  refine Finset.sum_nonneg fun c _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private def addN (a b : Nat) : Nat :=
  5 * ((a / 5 + b / 5) % 5) + (a % 5 + b % 5) % 5
private lemma addN_lt (a b : Nat) : addN a b < 25 := by unfold addN; omega
private lemma subF2Nat_lt (a b : Nat) : subF2Nat a b < 25 := by unfold subF2Nat; omega

private def rowOf (m : Nat) (A : List (List Int)) (i j : Nat) : List Int := A.getD (m * i + j) []

/-- Coefficient of the squares in `z i * star (z j)`, before regrouping. -/
private def betaZ (pts : List Nat) (B : List (List Int)) (i j k l : Nat) : Int :=
  if subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts k) (getDNat pts l) then
    dotZ (rowOf pts.length B i j) (rowOf pts.length B k l) else 0

private def regZ (F : Nat → Nat → Nat → Nat → Int) (p0 p1 q0 q1 : Nat) : Int :=
  if p0 = p1 then
    if q0 = q1 then F p0 q0 q0 p0 else F p0 q0 q1 p0 + F p0 q1 q0 p0
  else
    if q0 = q1 then F p0 q0 q0 p1 + F p1 q0 q0 p0
    else F p0 q0 q1 p1 + F p0 q1 q0 p1 + F p1 q0 q1 p0 + F p1 q1 q0 p0

private def alphaZ (pts : List Nat) (A : List (List Int)) (p q : Nat × Nat) : Int :=
  if addN (getDNat pts p.1) (getDNat pts p.2) = addN (getDNat pts q.1) (getDNat pts q.2) then
    dotZ (rowOf pts.length A p.1 p.2) (rowOf pts.length A q.1 q.2) else 0

private def resZ (pts : List Nat) (A B : List (List Int)) (w : List Nat) (p q : Nat × Nat) : Int :=
  100000000 * (3 * cIntPQ pts 0 1 p.1 p.2 q.1 q.2 - 2 * cIntPQ pts 1 1 p.1 p.2 q.1 q.2)
    - alphaZ pts A p q - regZ (betaZ pts B) p.1 p.2 q.1 q.2
    - (if p = q then 20000 * ((w.getD (pts.length * p.1 + p.2) 0 : Nat) : Int) else 0)

private def sumL {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + sumL f xs

private lemma sumL_eq {α : Type} (f : α → Int) (l : List α) : sumL f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumL, ih]

private def shiftCheck (pts : List Nat) (A B : List (List Int)) (w : List Nat) (n : Nat) : Bool :=
  ptsValid pts && A.all (fun r => r.length ≤ n) && B.all (fun r => r.length ≤ n)

private def shiftRow (pts : List Nat) (A B : List (List Int)) (w : List Nat) (p : Nat × Nat) : Bool :=
  (pairsList pts.length).all (fun q => resZ pts A B w p q == resZ pts A B w q p) &&
  decide (sumL (fun q => if p = q then 0 else ((resZ pts A B w p q).natAbs : Int)) (pairsList pts.length) ≤
    resZ pts A B w p p)

private lemma pairsList_nodup (m : Nat) : (pairsList m).Nodup := by
  unfold pairsList
  rw [List.nodup_flatMap]
  constructor
  · intro i _
    refine List.Nodup.map ?_ List.nodup_range
    intro a b h
    have := (Prod.mk.inj h).2
    omega
  · refine List.Pairwise.imp ?_ List.nodup_range
    intro a b hab x hx hy
    simp only [List.mem_map, List.mem_range] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, h⟩ := hy
    exact hab (Prod.mk.inj h).1.symm

private lemma rowOf_length (m n : Nat) (A : List (List Int)) (h : ∀ r ∈ A, r.length ≤ n) (i j : Nat) :
    (rowOf m A i j).length ≤ n := by
  unfold rowOf
  by_cases hi : m * i + j < A.length
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; simp

theorem shift_bound (pts : List Nat) (A B : List (List Int)) (w : List Nat) (n : Nat)
    (hc : shiftCheck pts A B w n = true)
    (hr : ∀ p ∈ pairsList pts.length, shiftRow pts A B w p = true)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    ∑ p ∈ (pairsList pts.length).toFinset, ((w.getD (pts.length * p.1 + p.2) 0 : Nat) : ℝ) *
      (‖g (f2OfNat (getDNat pts p.1))‖ ^ 2 * ‖g (f2OfNat (getDNat pts p.2))‖ ^ 2) ≤
    20000 * (2 * Aval g ^ 2 + extraG g) + 5000 * Bval g := by
  simp only [shiftCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hvalid, hA⟩, hB⟩ := hc
  set m := pts.length with hm
  let z : Nat → ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u : Nat × Nat → ℂ := fun p => z p.1 * z p.2
  let s : Finset (Nat × Nat) := (pairsList m).toFinset
  let R : Nat × Nat → Nat × Nat → ℝ := fun p q => ((resZ pts A B w p q : Int) : ℝ)
  have hsym : ∀ p ∈ s, ∀ q ∈ s, R p q = R q p := by
    intro p hp q hq
    have h := hr p (List.mem_toFinset.mp hp)
    simp only [shiftRow, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    exact congrArg (fun t : Int => (t : ℝ)) (h.1 q (List.mem_toFinset.mp hq))
  have hdd : ∀ p ∈ s, ∑ q ∈ s.erase p, |R p q| ≤ R p p := by
    intro p hp
    have h := hr p (List.mem_toFinset.mp hp)
    simp only [shiftRow, Bool.and_eq_true, decide_eq_true_eq] at h
    have h2 := h.2
    rw [sumL_eq, ← List.sum_toFinset _ (pairsList_nodup _)] at h2
    have h3 : (∑ q ∈ s, if p = q then (0 : ℝ) else |R p q|) ≤ R p p := by
      have := (Int.cast_le (R := ℝ)).mpr h2
      rw [Int.cast_sum] at this
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) this
      by_cases e : p = q <;> simp [e, R, Int.natCast_natAbs]
    rw [← Finset.add_sum_erase s _ hp, if_pos rfl, zero_add] at h3
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun q hq => ?_)) h3
    rw [if_neg (Ne.symm (Finset.mem_erase.mp hq).1)]
  have hR := diag_dom_herm_nonneg s R hsym hdd u
  have h1 := block_gram_nonneg s (fun p => addN (getDNat pts p.1) (getDNat pts p.2))
    (fun p => rowOf m A p.1 p.2) 25 n (fun _ _ => addN_lt _ _)
    (fun p _ => rowOf_length m n A hA _ _) u
  have h2 := block_gram_nonneg (Finset.range m ×ˢ Finset.range m)
    (fun p => subF2Nat (getDNat pts p.1) (getDNat pts p.2))
    (fun p => rowOf m B p.1 p.2) 25 n (fun _ _ => subF2Nat_lt _ _)
    (fun p _ => rowOf_length m n B hB _ _) (fun p => z p.1 * star (z p.2))
  have h2' : (∑ p ∈ Finset.range m ×ˢ Finset.range m, ∑ q ∈ Finset.range m ×ˢ Finset.range m,
      (((if subF2Nat (getDNat pts p.1) (getDNat pts p.2) = subF2Nat (getDNat pts q.1) (getDNat pts q.2)
        then dotZ (rowOf m B p.1 p.2) (rowOf m B q.1 q.2) else 0 : Int) : ℝ) : ℂ) *
        (z p.1 * star (z p.2)) * star (z q.1 * star (z q.2))) =
      ∑ p ∈ s, ∑ q ∈ s, (((regZ (betaZ pts B) p.1 p.2 q.1 q.2 : Int) : ℝ) : ℂ) * u p * star (u q) := by
    rw [Finset.sum_product]
    have e1 : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
        (∑ q ∈ Finset.range m ×ˢ Finset.range m,
          (((if subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts q.1) (getDNat pts q.2)
            then dotZ (rowOf m B i j) (rowOf m B q.1 q.2) else 0 : Int) : ℝ) : ℂ) *
            (z i * star (z j)) * star (z q.1 * star (z q.2))) =
        ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          (((betaZ pts B i j k l : Int) : ℝ) : ℂ) * (u (i, l) * star (u (j, k))) := by
      intro i _ j _
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      dsimp only [betaZ, u]
      rw [star_mul, star_mul, star_star]
      ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => e1 i hi j hj]
    rw [sum_4tuple_regroup m]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hu : ∀ a b, u (b, a) = u (a, b) := fun a b => by dsimp only [u]; ring
    rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩; dsimp only [regZ]
    by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
    · subst hp; subst hq; simp only [if_true]; ring
    · subst hp; simp only [if_true, if_neg hq]; push_cast; rw [hu q1 q0]; ring
    · subst hq; simp only [if_true, if_neg hp]; push_cast; rw [hu p1 p0]; ring
    · simp only [if_neg hp, if_neg hq]; push_cast; rw [hu p1 p0, hu q1 q0]; ring
  rw [h2'] at h2
  have k0 := congrArg Complex.re (phi_eq_cIntPQ pts 0 1 hvalid g hsupp)
  have k1 := congrArg Complex.re (phi_eq_cIntPQ pts 1 1 hvalid g hsupp)
  rw [Complex.ofReal_re] at k0 k1
  have hw : (∑ p ∈ s, ∑ q ∈ s, (((if p = q then 20000 * ((w.getD (m * p.1 + p.2) 0 : Nat) : Int)
        else 0 : Int) : ℝ) : ℂ) * u p * star (u q)).re =
      20000 * ∑ p ∈ s, ((w.getD (m * p.1 + p.2) 0 : Nat) : ℝ) * (‖z p.1‖ ^ 2 * ‖z p.2‖ ^ 2) := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_eq_single p]
    · rw [if_pos rfl, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      dsimp only [u]; rw [norm_mul]; push_cast; ring
    · intro q _ hq; rw [if_neg (Ne.symm hq)]; simp
    · intro hn; exact absurd hp hn
  have hsplit : (∑ p ∈ s, ∑ q ∈ s, ((R p q : ℝ) : ℂ) * u p * star (u q)) =
      100000000 * (3 * (∑ p ∈ s, ∑ q ∈ s, ((cIntPQ pts 0 1 p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q))
        - 2 * (∑ p ∈ s, ∑ q ∈ s, ((cIntPQ pts 1 1 p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)))
      - (∑ p ∈ s, ∑ q ∈ s, (((alphaZ pts A p q : Int) : ℝ) : ℂ) * u p * star (u q))
      - (∑ p ∈ s, ∑ q ∈ s, (((regZ (betaZ pts B) p.1 p.2 q.1 q.2 : Int) : ℝ) : ℂ) * u p * star (u q))
      - (∑ p ∈ s, ∑ q ∈ s, (((if p = q then 20000 * ((w.getD (m * p.1 + p.2) 0 : Nat) : Int)
        else 0 : Int) : ℝ) : ℂ) * u p * star (u q)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    dsimp only [R, resZ]
    push_cast; ring
  rw [hsplit] at hR
  have h100 : ∀ x y : ℂ, (100000000 * (3 * x - 2 * y)).re = 100000000 * (3 * x.re - 2 * y.re) := by
    intro x y; simp [Complex.mul_re, Complex.sub_re]
  rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, h100, hw] at hR
  change 4 * ((1 : Nat) : ℝ) * extraG g + ((1 : Nat) : ℝ) * Bval g - 4 * ((0 : Nat) : ℝ) * Aval g ^ 2 =
    (∑ p ∈ s, ∑ q ∈ s, ((cIntPQ pts 0 1 p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re at k0
  change 4 * ((1 : Nat) : ℝ) * extraG g + ((1 : Nat) : ℝ) * Bval g - 4 * ((1 : Nat) : ℝ) * Aval g ^ 2 =
    (∑ p ∈ s, ∑ q ∈ s, ((cIntPQ pts 1 1 p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re at k1
  rw [← k0, ← k1] at hR
  change 0 ≤ (∑ p ∈ s, ∑ q ∈ s, (((alphaZ pts A p q : Int) : ℝ) : ℂ) * u p * star (u q)).re at h1
  change ∑ p ∈ s, ((w.getD (m * p.1 + p.2) 0 : Nat) : ℝ) * (‖z p.1‖ ^ 2 * ‖z p.2‖ ^ 2) ≤ _
  simp only [Nat.cast_one, Nat.cast_zero] at hR
  linarith

/-! ### Transfers between shifts

The product `u p * star (u q)` for a shift `u` is a product of eight amplitudes at the corners of a
parallelepiped, so it occurs for up to three shifts. `D` lists the multiples of such products that are
moved out of one shift; over all shifts the moved terms cancel. -/

private def dval (D : List ((Nat × Nat) × (Nat × Nat) × Int)) (p q : Nat × Nat) : Int :=
  match D with
  | [] => 0
  | e :: D' => (if (p = e.1 ∧ q = e.2.1) ∨ (p = e.2.1 ∧ q = e.1) then e.2.2 else 0) + dval D' p q

private def transferOk (m : Nat) (D : List ((Nat × Nat) × (Nat × Nat) × Int)) : Bool :=
  D.all fun e => decide (e.1 ≠ e.2.1) && decide (e.1.1 ≤ e.1.2 ∧ e.1.2 < m) &&
    decide (e.2.1.1 ≤ e.2.1.2 ∧ e.2.1.2 < m)

private lemma dval_sum (m : Nat) (D : List ((Nat × Nat) × (Nat × Nat) × Int))
    (hD : transferOk m D = true) (u : Nat × Nat → ℂ) :
    (∑ p ∈ (pairsList m).toFinset, ∑ q ∈ (pairsList m).toFinset,
      (((dval D p q : Int) : ℝ) : ℂ) * u p * star (u q)).re =
    (D.map fun e => 2 * (e.2.2 : ℝ) * (u e.1 * star (u e.2.1)).re).sum := by
  induction D with
  | nil => simp [dval]
  | cons e D' ih =>
    rcases e with ⟨a, b, c⟩
    simp only [transferOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hD
    obtain ⟨⟨⟨hab, ha⟩, hb⟩, hrest⟩ := hD
    have ha' : a ∈ (pairsList m).toFinset := List.mem_toFinset.mpr ((mem_pairsList_iff m a).2 ha)
    have hb' : b ∈ (pairsList m).toFinset := List.mem_toFinset.mpr ((mem_pairsList_iff m b).2 hb)
    rw [List.map_cons, List.sum_cons, ← ih hrest]
    have h1 : ∀ p ∈ (pairsList m).toFinset, ∀ q ∈ (pairsList m).toFinset,
        (((dval ((a, b, c) :: D') p q : Int) : ℝ) : ℂ) * u p * star (u q) =
        ((if p = a then (if q = b then ((c : ℝ) : ℂ) * u a * star (u b) else 0) else 0) +
          (if p = b then (if q = a then ((c : ℝ) : ℂ) * u b * star (u a) else 0) else 0)) +
        (((dval D' p q : Int) : ℝ) : ℂ) * u p * star (u q) := by
      intro p _ q _
      by_cases h1 : p = a <;> by_cases h2 : q = b <;> by_cases h3 : p = b <;> by_cases h4 : q = a
      all_goals first
        | (exfalso; apply hab; rw [← h1, ← h3])
        | (exfalso; apply hab; rw [← h4, ← h2])
        | (simp [dval, h1, h2, h3, h4, hab, Ne.symm hab]; try ring)
    rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => h1 p hp q hq]
    simp only [Finset.sum_add_distrib]
    have e1 : ∀ (a b : Nat × Nat) (x : ℂ), a ∈ (pairsList m).toFinset → b ∈ (pairsList m).toFinset →
        (∑ p ∈ (pairsList m).toFinset, ∑ q ∈ (pairsList m).toFinset,
          if p = a then (if q = b then x else 0) else 0) = x := by
      intro a b x ha hb
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp
      · intro q _ hq; simp [hq]
      · intro h; exact absurd hb h
      · intro p _ hp; simp [hp]
      · intro h; exact absurd ha h
    rw [e1 a b _ ha' hb', e1 b a _ hb' ha', Complex.add_re, Complex.add_re]
    congr 1
    rw [mul_assoc, mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have h3 : (u b * star (u a)).re = (u a * star (u b)).re := by
      rw [← Complex.conj_re (u a * star (u b)), ← Complex.star_def, star_mul, star_star]
    rw [h3]; ring

private def resT (pts : List Nat) (A B : List (List Int)) (w : List Nat) (M : Nat)
    (D : List ((Nat × Nat) × (Nat × Nat) × Int)) (p q : Nat × Nat) : Int :=
  5000 * (M : Int) * (3 * cIntPQ pts 0 1 p.1 p.2 q.1 q.2 - 2 * cIntPQ pts 1 1 p.1 p.2 q.1 q.2)
    - alphaZ pts A p q - regZ (betaZ pts B) p.1 p.2 q.1 q.2
    - (if p = q then (M : Int) * ((w.getD (pts.length * p.1 + p.2) 0 : Nat) : Int) else 0) - dval D p q

private def shiftRowT (pts : List Nat) (A B : List (List Int)) (w : List Nat) (M : Nat)
    (D : List ((Nat × Nat) × (Nat × Nat) × Int)) (p : Nat × Nat) : Bool :=
  (pairsList pts.length).all (fun q => resT pts A B w M D p q == resT pts A B w M D q p) &&
  decide (sumL (fun q => if p = q then 0 else ((resT pts A B w M D p q).natAbs : Int)) (pairsList pts.length) ≤
    resT pts A B w M D p p)

theorem shift_bound_transfer (pts : List Nat) (A B : List (List Int)) (w : List Nat) (n M : Nat)
    (D : List ((Nat × Nat) × (Nat × Nat) × Int))
    (hD : transferOk pts.length D = true)
    (hc : shiftCheck pts A B w n = true)
    (hr : ∀ p ∈ pairsList pts.length, shiftRowT pts A B w M D p = true)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    (M : ℝ) * ∑ p ∈ (pairsList pts.length).toFinset, ((w.getD (pts.length * p.1 + p.2) 0 : Nat) : ℝ) *
      (‖g (f2OfNat (getDNat pts p.1))‖ ^ 2 * ‖g (f2OfNat (getDNat pts p.2))‖ ^ 2) +
      (D.map fun e => 2 * (e.2.2 : ℝ) * ((g (f2OfNat (getDNat pts e.1.1)) * g (f2OfNat (getDNat pts e.1.2))) *
        star (g (f2OfNat (getDNat pts e.2.1.1)) * g (f2OfNat (getDNat pts e.2.1.2)))).re).sum ≤
    (M : ℝ) * (20000 * (2 * Aval g ^ 2 + extraG g) + 5000 * Bval g) := by
  simp only [shiftCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hvalid, hA⟩, hB⟩ := hc
  set m := pts.length with hm
  let z : Nat → ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u : Nat × Nat → ℂ := fun p => z p.1 * z p.2
  let s : Finset (Nat × Nat) := (pairsList m).toFinset
  let R : Nat × Nat → Nat × Nat → ℝ := fun p q => ((resT pts A B w M D p q : Int) : ℝ)
  have hsym : ∀ p ∈ s, ∀ q ∈ s, R p q = R q p := by
    intro p hp q hq
    have h := hr p (List.mem_toFinset.mp hp)
    simp only [shiftRowT, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    exact congrArg (fun t : Int => (t : ℝ)) (h.1 q (List.mem_toFinset.mp hq))
  have hdd : ∀ p ∈ s, ∑ q ∈ s.erase p, |R p q| ≤ R p p := by
    intro p hp
    have h := hr p (List.mem_toFinset.mp hp)
    simp only [shiftRowT, Bool.and_eq_true, decide_eq_true_eq] at h
    have h2 := h.2
    rw [sumL_eq, ← List.sum_toFinset _ (pairsList_nodup _)] at h2
    have h3 : (∑ q ∈ s, if p = q then (0 : ℝ) else |R p q|) ≤ R p p := by
      have := (Int.cast_le (R := ℝ)).mpr h2
      rw [Int.cast_sum] at this
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) this
      by_cases e : p = q <;> simp [e, R, Int.natCast_natAbs]
    rw [← Finset.add_sum_erase s _ hp, if_pos rfl, zero_add] at h3
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun q hq => ?_)) h3
    rw [if_neg (Ne.symm (Finset.mem_erase.mp hq).1)]
  have hR := diag_dom_herm_nonneg s R hsym hdd u
  have h1 := block_gram_nonneg s (fun p => addN (getDNat pts p.1) (getDNat pts p.2))
    (fun p => rowOf m A p.1 p.2) 25 n (fun _ _ => addN_lt _ _)
    (fun p _ => rowOf_length m n A hA _ _) u
  have h2 := block_gram_nonneg (Finset.range m ×ˢ Finset.range m)
    (fun p => subF2Nat (getDNat pts p.1) (getDNat pts p.2))
    (fun p => rowOf m B p.1 p.2) 25 n (fun _ _ => subF2Nat_lt _ _)
    (fun p _ => rowOf_length m n B hB _ _) (fun p => z p.1 * star (z p.2))
  have h2' : (∑ p ∈ Finset.range m ×ˢ Finset.range m, ∑ q ∈ Finset.range m ×ˢ Finset.range m,
      (((if subF2Nat (getDNat pts p.1) (getDNat pts p.2) = subF2Nat (getDNat pts q.1) (getDNat pts q.2)
        then dotZ (rowOf m B p.1 p.2) (rowOf m B q.1 q.2) else 0 : Int) : ℝ) : ℂ) *
        (z p.1 * star (z p.2)) * star (z q.1 * star (z q.2))) =
      ∑ p ∈ s, ∑ q ∈ s, (((regZ (betaZ pts B) p.1 p.2 q.1 q.2 : Int) : ℝ) : ℂ) * u p * star (u q) := by
    rw [Finset.sum_product]
    have e1 : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
        (∑ q ∈ Finset.range m ×ˢ Finset.range m,
          (((if subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts q.1) (getDNat pts q.2)
            then dotZ (rowOf m B i j) (rowOf m B q.1 q.2) else 0 : Int) : ℝ) : ℂ) *
            (z i * star (z j)) * star (z q.1 * star (z q.2))) =
        ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          (((betaZ pts B i j k l : Int) : ℝ) : ℂ) * (u (i, l) * star (u (j, k))) := by
      intro i _ j _
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      dsimp only [betaZ, u]
      rw [star_mul, star_mul, star_star]
      ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => e1 i hi j hj]
    rw [sum_4tuple_regroup m]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hu : ∀ a b, u (b, a) = u (a, b) := fun a b => by dsimp only [u]; ring
    rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩; dsimp only [regZ]
    by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
    · subst hp; subst hq; simp only [if_true]; ring
    · subst hp; simp only [if_true, if_neg hq]; push_cast; rw [hu q1 q0]; ring
    · subst hq; simp only [if_true, if_neg hp]; push_cast; rw [hu p1 p0]; ring
    · simp only [if_neg hp, if_neg hq]; push_cast; rw [hu p1 p0, hu q1 q0]; ring
  rw [h2'] at h2
  have k0 := congrArg Complex.re (phi_eq_cIntPQ pts 0 1 hvalid g hsupp)
  have k1 := congrArg Complex.re (phi_eq_cIntPQ pts 1 1 hvalid g hsupp)
  rw [Complex.ofReal_re] at k0 k1
  have hw : (∑ p ∈ s, ∑ q ∈ s, (((if p = q then (M : Int) * ((w.getD (m * p.1 + p.2) 0 : Nat) : Int)
        else 0 : Int) : ℝ) : ℂ) * u p * star (u q)).re =
      (M : ℝ) * ∑ p ∈ s, ((w.getD (m * p.1 + p.2) 0 : Nat) : ℝ) * (‖z p.1‖ ^ 2 * ‖z p.2‖ ^ 2) := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_eq_single p]
    · rw [if_pos rfl, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      dsimp only [u]; rw [norm_mul]; push_cast; ring
    · intro q _ hq; rw [if_neg (Ne.symm hq)]; simp
    · intro hn; exact absurd hp hn
  have hdv : (∑ p ∈ s, ∑ q ∈ s, (((dval D p q : Int) : ℝ) : ℂ) * u p * star (u q)).re =
      (D.map fun e => 2 * (e.2.2 : ℝ) * (u e.1 * star (u e.2.1)).re).sum := dval_sum _ D hD u
  have hsplit : (∑ p ∈ s, ∑ q ∈ s, ((R p q : ℝ) : ℂ) * u p * star (u q)) =
      (5000 * (M : ℂ)) * (3 * (∑ p ∈ s, ∑ q ∈ s, ((cIntPQ pts 0 1 p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q))
        - 2 * (∑ p ∈ s, ∑ q ∈ s, ((cIntPQ pts 1 1 p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)))
      - (∑ p ∈ s, ∑ q ∈ s, (((alphaZ pts A p q : Int) : ℝ) : ℂ) * u p * star (u q))
      - (∑ p ∈ s, ∑ q ∈ s, (((regZ (betaZ pts B) p.1 p.2 q.1 q.2 : Int) : ℝ) : ℂ) * u p * star (u q))
      - (∑ p ∈ s, ∑ q ∈ s, (((if p = q then (M : Int) * ((w.getD (m * p.1 + p.2) 0 : Nat) : Int)
        else 0 : Int) : ℝ) : ℂ) * u p * star (u q))
      - (∑ p ∈ s, ∑ q ∈ s, (((dval D p q : Int) : ℝ) : ℂ) * u p * star (u q)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    dsimp only [R, resT]
    push_cast; ring
  rw [hsplit] at hR
  have h100 : ∀ x y : ℂ, ((5000 * (M : ℂ)) * (3 * x - 2 * y)).re = 5000 * (M : ℝ) * (3 * x.re - 2 * y.re) := by
    intro x y
    have h5 : (5000 * (M : ℂ)) = ((5000 * (M : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h5, Complex.re_ofReal_mul]; simp [Complex.mul_re, Complex.sub_re]
  rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.sub_re, h100, hw, hdv] at hR
  change 4 * ((1 : Nat) : ℝ) * extraG g + ((1 : Nat) : ℝ) * Bval g - 4 * ((0 : Nat) : ℝ) * Aval g ^ 2 =
    (∑ p ∈ s, ∑ q ∈ s, ((cIntPQ pts 0 1 p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re at k0
  change 4 * ((1 : Nat) : ℝ) * extraG g + ((1 : Nat) : ℝ) * Bval g - 4 * ((1 : Nat) : ℝ) * Aval g ^ 2 =
    (∑ p ∈ s, ∑ q ∈ s, ((cIntPQ pts 1 1 p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re at k1
  rw [← k0, ← k1] at hR
  change 0 ≤ (∑ p ∈ s, ∑ q ∈ s, (((alphaZ pts A p q : Int) : ℝ) : ℂ) * u p * star (u q)).re at h1
  change (M : ℝ) * ∑ p ∈ s, ((w.getD (m * p.1 + p.2) 0 : Nat) : ℝ) * (‖z p.1‖ ^ 2 * ‖z p.2‖ ^ 2) +
    (D.map fun e => 2 * (e.2.2 : ℝ) * (u e.1 * star (u e.2.1)).re).sum ≤ _
  simp only [Nat.cast_one, Nat.cast_zero] at hR
  nlinarith [hR, h1, h2]

/-! ### Skipping the vanishing coefficients

All coefficients of a shift vanish unless the two pairs have the same sum. -/

private lemma getDNat_lt (pts : List Nat) (h : ptsValid pts = true) (i : Nat) : getDNat pts i < 25 := by
  have hv : ∀ x ∈ pts, x < 25 := (ptsValid_spec pts h).1
  clear h
  induction pts generalizing i with
  | nil => simp [getDNat]
  | cons x xs ih =>
    cases i with
    | zero => exact hv x (by simp)
    | succ i => exact ih i fun y hy => hv y (by simp [hy])

private lemma sub_eq_imp (a b c d : Nat) (ha : a < 25) (hb : b < 25) (hc : c < 25) (hd : d < 25)
    (h : subF2Nat a b = subF2Nat c d) : addN a d = addN b c ∧ addN d a = addN b c ∧
      addN a d = addN c b ∧ addN d a = addN c b := by
  unfold subF2Nat at h
  have h1 : (a / 5 + 5 - b / 5) % 5 = (c / 5 + 5 - d / 5) % 5 := by omega
  have h2 : (a % 5 + 5 - b % 5) % 5 = (c % 5 + 5 - d % 5) % 5 := by omega
  have ha1 : a / 5 < 5 := by omega
  have hb1 : b / 5 < 5 := by omega
  have hc1 : c / 5 < 5 := by omega
  have hd1 : d / 5 < 5 := by omega
  have ha2 : a % 5 < 5 := by omega
  have hb2 : b % 5 < 5 := by omega
  have hc2 : c % 5 < 5 := by omega
  have hd2 : d % 5 < 5 := by omega
  clear h
  unfold addN
  generalize a / 5 = x1 at *; generalize b / 5 = x2 at *; generalize c / 5 = x3 at *; generalize d / 5 = x4 at *
  generalize a % 5 = y1 at *; generalize b % 5 = y2 at *; generalize c % 5 = y3 at *; generalize d % 5 = y4 at *
  have e1 : (x1 + x4) % 5 = (x2 + x3) % 5 := by omega
  have e2 : (y1 + y4) % 5 = (y2 + y3) % 5 := by omega
  rw [Nat.add_comm x4 x1, Nat.add_comm y4 y1, Nat.add_comm x3 x2, Nat.add_comm y3 y2, e1, e2]
  exact ⟨rfl, rfl, rfl, rfl⟩

private def sumOf (pts : List Nat) (p : Nat × Nat) : Nat := addN (getDNat pts p.1) (getDNat pts p.2)

private lemma cIntPQ_zero (pts : List Nat) (h : ptsValid pts = true) (n m : Nat) (p q : Nat × Nat)
    (hs : sumOf pts p ≠ sumOf pts q) : cIntPQ pts n m p.1 p.2 q.1 q.2 = 0 := by
  rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩
  have g := getDNat_lt pts h
  have key : ∀ i j k l, ((i = p0 ∧ l = p1) ∨ (i = p1 ∧ l = p0)) → ((j = q0 ∧ k = q1) ∨ (j = q1 ∧ k = q0)) →
      subF2Nat (getDNat pts i) (getDNat pts j) ≠ subF2Nat (getDNat pts k) (getDNat pts l) := by
    intro i j k l h1 h2 he
    obtain ⟨a1, a2, a3, a4⟩ := sub_eq_imp _ _ _ _ (g i) (g j) (g k) (g l) he
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs a1
    · exact hs a3
    · exact hs a2
    · exact hs a4
  have hpq : (p0 == q0 && p1 == q1) = false := by
    rw [Bool.eq_false_iff]; intro hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    rcases hh with ⟨rfl, rfl⟩; exact hs rfl
  have hit : ∀ i j k l, ((i = p0 ∧ l = p1) ∨ (i = p1 ∧ l = p0)) → ((j = q0 ∧ k = q1) ∨ (j = q1 ∧ k = q0)) →
      ∀ x : Int, (if (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
        subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) = true
        then x else 0) = 0 := by
    intro i j k l h1 h2 x
    rw [beq_eq_false_iff_ne.mpr (key i j k l h1 h2), Bool.and_false]; rfl
  dsimp only [cIntPQ]
  rw [hpq]
  by_cases e1 : p0 = p1 <;> by_cases e2 : q0 = q1
  · rw [if_pos (beq_iff_eq.mpr e1), if_pos (beq_iff_eq.mpr e2), hit _ _ _ _ (by simp [e1]) (by simp [e2])]; rfl
  · rw [if_pos (beq_iff_eq.mpr e1), if_neg (by simpa using e2), hit _ _ _ _ (by simp [e1]) (by simp),
      hit _ _ _ _ (by simp [e1]) (by simp)]; rfl
  · rw [if_neg (by simpa using e1), if_pos (beq_iff_eq.mpr e2), hit _ _ _ _ (by simp) (by simp [e2]),
      hit _ _ _ _ (by simp) (by simp [e2])]; rfl
  · rw [if_neg (by simpa using e1), if_neg (by simpa using e2), hit _ _ _ _ (by simp) (by simp),
      hit _ _ _ _ (by simp) (by simp), hit _ _ _ _ (by simp) (by simp), hit _ _ _ _ (by simp) (by simp)]; rfl

private lemma regZ_zero (pts : List Nat) (h : ptsValid pts = true) (B : List (List Int)) (p q : Nat × Nat)
    (hs : sumOf pts p ≠ sumOf pts q) : regZ (betaZ pts B) p.1 p.2 q.1 q.2 = 0 := by
  rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩
  have g := getDNat_lt pts h
  have key : ∀ i j k l, ((i = p0 ∧ l = p1) ∨ (i = p1 ∧ l = p0)) → ((j = q0 ∧ k = q1) ∨ (j = q1 ∧ k = q0)) →
      betaZ pts B i j k l = 0 := by
    intro i j k l h1 h2
    refine if_neg fun he => ?_
    obtain ⟨a1, a2, a3, a4⟩ := sub_eq_imp _ _ _ _ (g i) (g j) (g k) (g l) he
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs a1
    · exact hs a3
    · exact hs a2
    · exact hs a4
  dsimp only [regZ]
  split_ifs with e1 e2 e2
  · rw [key _ _ _ _ (by simp [e1]) (by simp [e2])]
  · rw [key _ _ _ _ (by simp [e1]) (by simp), key _ _ _ _ (by simp [e1]) (by simp), add_zero]
  · rw [key _ _ _ _ (by simp) (by simp [e2]), key _ _ _ _ (by simp) (by simp [e2]), add_zero]
  · rw [key _ _ _ _ (by simp) (by simp), key _ _ _ _ (by simp) (by simp),
      key _ _ _ _ (by simp) (by simp), key _ _ _ _ (by simp) (by simp)]; rfl

private lemma resZ_zero (pts : List Nat) (h : ptsValid pts = true) (A B : List (List Int)) (w : List Nat)
    (p q : Nat × Nat) (hs : sumOf pts p ≠ sumOf pts q) : resZ pts A B w p q = 0 := by
  have hpq : p ≠ q := fun e => hs (e ▸ rfl)
  have ha : alphaZ pts A p q = 0 := if_neg hs
  rw [resZ, cIntPQ_zero pts h _ _ p q hs, cIntPQ_zero pts h _ _ p q hs, ha, regZ_zero pts h B p q hs, if_neg hpq]
  rfl

/-- The row check, restricted to the pairs with the same sum. -/
private def fastRow (pts : List Nat) (R : Nat × Nat → Nat × Nat → Int) (p : Nat × Nat) : Bool :=
  (pairsList pts.length).all (fun q => if Nat.beq (sumOf pts q) (sumOf pts p) then R p q == R q p else true) &&
  decide (sumL (fun q => if Nat.beq (sumOf pts q) (sumOf pts p) then
    (if p = q then 0 else ((R p q).natAbs : Int)) else 0) (pairsList pts.length) ≤ R p p)

private lemma fastRow_imp (pts : List Nat) (R : Nat × Nat → Nat × Nat → Int)
    (hz : ∀ p q, sumOf pts p ≠ sumOf pts q → R p q = 0) (p : Nat × Nat) (h : fastRow pts R p = true) :
    ((pairsList pts.length).all (fun q => R p q == R q p) &&
      decide (sumL (fun q => if p = q then 0 else ((R p q).natAbs : Int)) (pairsList pts.length) ≤ R p p)) = true := by
  have hb : ∀ q, sumOf pts q ≠ sumOf pts p → Nat.beq (sumOf pts q) (sumOf pts p) = false := fun q hq => by
    rw [Bool.eq_false_iff]; exact fun hh => hq (Nat.eq_of_beq_eq_true hh)
  simp only [fastRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨fun q hq => ?_, ?_⟩
  · by_cases e : sumOf pts q = sumOf pts p
    · have := h.1 q hq
      rwa [e, if_pos (Nat.beq_refl _)] at this
    · rw [hz p q (Ne.symm e), hz q p e]; rfl
  · have hf : (fun q => if p = q then 0 else ((R p q).natAbs : Int)) =
        fun q => if Nat.beq (sumOf pts q) (sumOf pts p) then
          (if p = q then 0 else ((R p q).natAbs : Int)) else 0 := by
      funext q
      by_cases e : sumOf pts q = sumOf pts p
      · rw [e, if_pos (Nat.beq_refl _)]
      · rw [hb q e, hz p q (Ne.symm e)]; simp
    rw [hf]; exact h.2

private theorem shiftRow_of_fast (pts : List Nat) (A B : List (List Int)) (w : List Nat) (n : Nat)
    (hc : shiftCheck pts A B w n = true)
    (h : (pairsList pts.length).all (fastRow pts (resZ pts A B w)) = true) :
    (pairsList pts.length).all (shiftRow pts A B w) = true := by
  have hv : ptsValid pts = true := by
    simp only [shiftCheck, Bool.and_eq_true] at hc; exact hc.1.1
  exact List.all_eq_true.mpr fun p hp =>
    fastRow_imp pts _ (resZ_zero pts hv A B w) p (List.all_eq_true.mp h p hp)

/-- `fastRow` for all pairs at once, group by group. -/
private def groupRows (pts : List Nat) (R : Nat × Nat → Nat × Nat → Int) : Bool :=
  (List.range 25).all fun s =>
    let g := (pairsList pts.length).filter fun q => Nat.beq (sumOf pts q) s
    g.all fun p => g.all (fun q => R p q == R q p) &&
      decide (sumL (fun q => if p = q then 0 else ((R p q).natAbs : Int)) g ≤ R p p)

private lemma sumL_filter {α : Type} (f : α → Int) (c : α → Bool) (l : List α) :
    sumL f (l.filter c) = sumL (fun q => if c q then f q else 0) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : c x = true
    · rw [List.filter_cons_of_pos h, sumL, sumL, ih, if_pos h]
    · rw [List.filter_cons_of_neg h, sumL, ih, if_neg h, zero_add]

private lemma fast_of_group (pts : List Nat) (R : Nat × Nat → Nat × Nat → Int)
    (h : groupRows pts R = true) : (pairsList pts.length).all (fastRow pts R) = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  have h1 := List.all_eq_true.mp h (sumOf pts p) (List.mem_range.mpr (addN_lt _ _))
  have h2 := List.all_eq_true.mp h1 p (List.mem_filter.mpr ⟨hp, Nat.beq_refl _⟩)
  rw [Bool.and_eq_true] at h2
  rw [fastRow, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun q hq => ?_, ?_⟩
  · by_cases e : Nat.beq (sumOf pts q) (sumOf pts p) = true
    · rw [if_pos e]
      exact List.all_eq_true.mp h2.1 q (List.mem_filter.mpr ⟨hq, e⟩)
    · rw [if_neg e]
  · have h3 := h2.2
    rw [sumL_filter] at h3
    exact h3

private lemma dval_zero (pts : List Nat) (D : List ((Nat × Nat) × (Nat × Nat) × Int))
    (hD : (D.all fun e => Nat.beq (sumOf pts e.1) (sumOf pts e.2.1)) = true) (p q : Nat × Nat)
    (hs : sumOf pts p ≠ sumOf pts q) : dval D p q = 0 := by
  induction D with
  | nil => rfl
  | cons e D' ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hD
    have he := Nat.eq_of_beq_eq_true hD.1
    rw [dval, ih hD.2, if_neg, add_zero]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hs he
    · exact hs he.symm

private theorem shiftRowT_of_fast (pts : List Nat) (A B : List (List Int)) (w : List Nat) (n M : Nat)
    (D : List ((Nat × Nat) × (Nat × Nat) × Int)) (hc : shiftCheck pts A B w n = true)
    (hD : (D.all fun e => Nat.beq (sumOf pts e.1) (sumOf pts e.2.1)) = true)
    (h : (pairsList pts.length).all (fastRow pts (resT pts A B w M D)) = true) :
    (pairsList pts.length).all (shiftRowT pts A B w M D) = true := by
  have hv : ptsValid pts = true := by
    simp only [shiftCheck, Bool.and_eq_true] at hc; exact hc.1.1
  refine List.all_eq_true.mpr fun p hp =>
    fastRow_imp pts _ (fun p q hs => ?_) p (List.all_eq_true.mp h p hp)
  have hpq : p ≠ q := fun e => hs (e ▸ rfl)
  have ha : alphaZ pts A p q = 0 := if_neg hs
  rw [resT, cIntPQ_zero pts hv _ _ p q hs, cIntPQ_zero pts hv _ _ p q hs, ha, regZ_zero pts hv B p q hs,
    if_neg hpq, dval_zero pts D hD p q hs]
  simp

end SevenPointCertificate

namespace PuritySupport15
open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators
private def pair (a b : ZMod 5) : F2 := fun i => if i = 0 then a else b
private lemma pair_eta (x : F2) : pair (x 0) (x 1) = x := by
  funext i; fin_cases i <;> rfl
private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 where
  toFun v := (v 0, v 1)
  invFun p := pair p.1 p.2
  left_inv v := pair_eta v
  right_inv p := by cases p; rfl
private lemma norm_omega : ‖ω‖ = 1 := by
  unfold ω
  have h : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
private lemma omega_pow_five : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]
private lemma omega_ne_one : ω ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  unfold ω at him
  have h1 : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_mul_I] at him
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero,
    zero_add, Complex.one_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith
private lemma omega_pow_mod (n : ℕ) : ω ^ (n % 5) = ω ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, omega_pow_five, one_pow, one_mul]
private lemma omega_pow_add (a b : ZMod 5) : ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [ZMod.val_add, omega_pow_mod, pow_add]
private lemma star_omega_pow (a : ZMod 5) : star (ω ^ a.val) = ω ^ (-a).val := by
  have hstar_mul : star ω * ω = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_omega]
    norm_num
  have h1 : star (ω ^ a.val) * ω ^ a.val = 1 := by
    rw [star_pow, ← mul_pow, hstar_mul, one_pow]
  have h2 : ω ^ a.val * ω ^ (-a).val = 1 := by
    rw [← omega_pow_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  calc star (ω ^ a.val)
      = star (ω ^ a.val) * (ω ^ a.val * ω ^ (-a).val) := by rw [h2, mul_one]
    _ = (star (ω ^ a.val) * ω ^ a.val) * ω ^ (-a).val := by ring
    _ = ω ^ (-a).val := by rw [h1, one_mul]
private lemma sum_omega_zmod (a : ZMod 5) :
    (∑ c : ZMod 5, ω ^ (c * a).val) = if a = 0 then (5 : ℂ) else 0 := by
  have hgeom : (1 : ℂ) + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
    have hfac : (ω - 1) * (1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4) = 0 := by
      linear_combination omega_pow_five
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega_ne_one)
  by_cases ha : a = 0
  . subst ha; simp
  . simp only [ha, ↓reduceIte]
    have hbij : (∑ c : ZMod 5, ω ^ (c * a).val) = ∑ d : ZMod 5, ω ^ d.val := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact Fintype.sum_equiv (Equiv.mulRight₀ a ha)
        (fun c => ω ^ (c * a).val) (fun d => ω ^ d.val) fun _ => rfl
    rw [hbij]
    change (∑ d : Fin 5, ω ^ d.val) = 0
    rw [Fin.sum_univ_five]
    change ω ^ (0 : ℕ) + ω ^ (1 : ℕ) + ω ^ (2 : ℕ) + ω ^ (3 : ℕ) + ω ^ (4 : ℕ) = 0
    simp only [pow_zero, pow_one]
    exact hgeom
private lemma sum_omega_F2 (z : F2) :
    (∑ v : F2, ω ^ (dot v z).val) = if z = 0 then (25 : ℂ) else 0 := by
  have hsplit :
      (∑ v : F2, ω ^ (dot v z).val) =
        (∑ a : ZMod 5, ω ^ (a * z 0).val) * (∑ b : ZMod 5, ω ^ (b * z 1).val) := by
    rw [Fintype.sum_equiv f2Equiv
      (fun v => ω ^ (dot v z).val)
      (fun p : ZMod 5 × ZMod 5 => ω ^ (p.1 * z 0).val * ω ^ (p.2 * z 1).val)]
    . rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    . intro v
      simp only [f2Equiv, Equiv.coe_fn_mk, dot, Fin.sum_univ_two, omega_pow_add]
  rw [hsplit, sum_omega_zmod, sum_omega_zmod]
  by_cases hz : z = 0
  . subst hz; norm_num
  . simp only [hz, ↓reduceIte]
    have hne : z 0 ≠ 0 \/ z 1 ≠ 0 := by
      by_contra h; push Not at h; apply hz; funext i; fin_cases i <;> [exact h.1; exact h.2]
    rcases hne with h0 | h1
    . simp [h0]
    . simp [h1]
private lemma dot_sub (v x y : F2) : dot v x + (-dot v y) = dot v (x - y) := by
  simp only [dot, Fin.sum_univ_two, Pi.sub_apply]; ring
private lemma parseval_F2 (g : F2 -> ℂ) :
    (∑ v : F2, ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2) = 25 * ∑ x : F2, ‖g x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := fun w => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; simp_rw [hnorm]
  calc (∑ v : F2, (∑ x : F2, g x * ω ^ (dot v x).val) *
          star (∑ y : F2, g y * ω ^ (dot v y).val))
      = ∑ v : F2, ∑ x : F2, ∑ y : F2, g x * star (g y) * ω ^ (dot v (x - y)).val := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [star_mul]
        calc g x * ω ^ (dot v x).val * (star (ω ^ (dot v y).val) * star (g y))
            = g x * star (g y) * (ω ^ (dot v x).val * ω ^ (-dot v y).val) := by
              rw [star_omega_pow]; ring
          _ = g x * star (g y) * ω ^ (dot v (x - y)).val := by
              rw [← omega_pow_add, dot_sub]
    _ = ∑ x : F2, ∑ y : F2, g x * star (g y) * (∑ v : F2, ω ^ (dot v (x - y)).val) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    _ = ∑ x : F2, ∑ y : F2, g x * star (g y) * (if x - y = 0 then (25 : ℂ) else 0) := by
        simp_rw [sum_omega_F2]
    _ = 25 * ∑ x : F2, g x * star (g x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        . simp [mul_comm]
        . intro y _ hne
          have hsub : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          simp [hsub]
        . intro hx; exact absurd (Finset.mem_univ x) hx
private noncomputable def W (ψ : F2 -> ℂ) (u v : F2) : ℂ :=
  ∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x
private noncomputable def P2 (ψ : F2 -> ℂ) : ℝ := ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2
private noncomputable def P4 (ψ : F2 -> ℂ) : ℝ := ∑ x : F2, (‖ψ x‖ ^ 2) ^ 4
private noncomputable def autocorr (ψ : F2 -> ℂ) (u : F2) : ℝ :=
  ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
private noncomputable def Q (ψ : F2 -> ℂ) : ℝ :=
  P2 ψ ^ 2 + 2 * ∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2
private noncomputable def gShift (ψ : F2 -> ℂ) (u : F2) : F2 -> ℂ :=
  fun x => star (ψ (x + u)) * ψ x
private noncomputable def ac (g : F2 -> ℂ) (h : F2) : ℂ :=
  ∑ x : F2, g (x + h) * star (g x)
private noncomputable def Aval (g : F2 -> ℂ) : ℝ := ∑ x : F2, ‖g x‖ ^ 2
private noncomputable def Bval (g : F2 -> ℂ) : ℝ := ∑ x : F2, (‖g x‖ ^ 2) ^ 2
private noncomputable def extraG (g : F2 -> ℂ) : ℝ :=
  ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac g h‖ ^ 2
private lemma Aval_gShift (ψ : F2 -> ℂ) (u : F2) : Aval (gShift ψ u) = autocorr ψ u := by
  unfold Aval gShift autocorr
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, norm_star, mul_pow]
private lemma autocorr_neg (ψ : F2 -> ℂ) (u : F2) : autocorr ψ (-u) = autocorr ψ u := by
  unfold autocorr
  exact Fintype.sum_equiv (Equiv.addRight (-u))
    (fun x => ‖ψ (x + -u)‖ ^ 2 * ‖ψ x‖ ^ 2)
    (fun y => ‖ψ (y + u)‖ ^ 2 * ‖ψ y‖ ^ 2) fun x => by
      change ‖ψ (x + -u)‖ ^ 2 * ‖ψ x‖ ^ 2 = ‖ψ (x + -u + u)‖ ^ 2 * ‖ψ (x + -u)‖ ^ 2
      rw [neg_add_cancel_right]; ring
private lemma sum_Bval_gShift (ψ : F2 -> ℂ) :
    (∑ u ∈ Finset.univ.erase (0 : F2), Bval (gShift ψ u)) = P2 ψ ^ 2 - P4 ψ := by
  have htot : (∑ u : F2, Bval (gShift ψ u)) = P2 ψ ^ 2 := by
    have hterm : ∀ u x : F2, (‖gShift ψ u x‖ ^ 2) ^ 2 = (‖ψ (x + u)‖ ^ 2) ^ 2 * (‖ψ x‖ ^ 2) ^ 2 := by
      intro u x; unfold gShift; rw [norm_mul, norm_star]; ring
    unfold Bval; simp_rw [hterm]; rw [Finset.sum_comm]
    calc ∑ x : F2, ∑ u : F2, (‖ψ (x + u)‖ ^ 2) ^ 2 * (‖ψ x‖ ^ 2) ^ 2
        = ∑ x : F2, (∑ u : F2, (‖ψ (x + u)‖ ^ 2) ^ 2) * (‖ψ x‖ ^ 2) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      _ = ∑ x : F2, P2 ψ * (‖ψ x‖ ^ 2) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1; unfold P2
          exact Fintype.sum_equiv (Equiv.addLeft x)
            (fun u => (‖ψ (x + u)‖ ^ 2) ^ 2) (fun y => (‖ψ y‖ ^ 2) ^ 2) fun _ => rfl
      _ = P2 ψ ^ 2 := by rw [← Finset.mul_sum]; unfold P2; ring
  have h0 : Bval (gShift ψ 0) = P4 ψ := by
    unfold Bval gShift P4
    refine Finset.sum_congr rfl fun x _ => by rw [add_zero, norm_mul, norm_star]; ring
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun u => Bval (gShift ψ u)) (Finset.mem_univ (0 : F2))
  linarith
private lemma fourier_fourth_eq_sum_ac_sq (g : F2 -> ℂ) :
    (∑ v : F2, ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 4) =
      25 * ∑ h : F2, ‖ac g h‖ ^ 2 := by
  have hsq : ∀ v : F2,
      ((‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2 : ℝ) : ℂ) =
        ∑ h : F2, ac g h * ω ^ (dot v h).val := by
    intro v
    have hnorm : ((‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2 : ℝ) : ℂ) =
        (∑ y : F2, g y * ω ^ (dot v y).val) * star (∑ x : F2, g x * ω ^ (dot v x).val) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, star_sum, Finset.sum_mul]
    calc (∑ y : F2, g y * ω ^ (dot v y).val * ∑ x : F2, star (g x * ω ^ (dot v x).val))
        = ∑ y : F2, ∑ x : F2, g y * star (g x) * ω ^ (dot v (y - x)).val := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [star_mul, star_omega_pow]
          calc g y * ω ^ (dot v y).val * (ω ^ (-dot v x).val * star (g x))
              = g y * star (g x) * (ω ^ (dot v y).val * ω ^ (-dot v x).val) := by ring
            _ = g y * star (g x) * ω ^ (dot v (y - x)).val := by
                rw [← omega_pow_add, dot_sub]
      _ = ∑ x : F2, ∑ y : F2, g y * star (g x) * ω ^ (dot v (y - x)).val := Finset.sum_comm
      _ = ∑ x : F2, ∑ h : F2, g (x + h) * star (g x) * ω ^ (dot v h).val := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact (Fintype.sum_equiv (Equiv.addLeft x)
            (fun h => g (x + h) * star (g x) * ω ^ (dot v h).val)
            (fun y => g y * star (g x) * ω ^ (dot v (y - x)).val)
            fun h => by simp [add_sub_cancel_left]).symm
      _ = ∑ h : F2, ac g h * ω ^ (dot v h).val := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => by unfold ac; rw [Finset.sum_mul]
  have h4 : ∀ v : F2,
      ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 4 =
        ‖∑ h : F2, ac g h * ω ^ (dot v h).val‖ ^ 2 := by
    intro v
    have h1 := congrArg norm (hsq v)
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
    have h2 : ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 4 =
        (‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2) ^ 2 := by ring
    rw [h2, h1]
  simp_rw [h4]
  exact parseval_F2 (ac g)
private lemma ac_zero (g : F2 -> ℂ) : ‖ac g 0‖ ^ 2 = Aval g ^ 2 := by
  have hsum : ac g 0 = ((Aval g : ℝ) : ℂ) := by
    unfold ac Aval
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_zero, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsum, Complex.norm_real,
    Real.norm_of_nonneg (show 0 <= Aval g from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
private lemma ac_gShift_zero (ψ : F2 -> ℂ) (h : F2) :
    ‖ac (gShift ψ 0) h‖ ^ 2 = autocorr ψ h ^ 2 := by
  have hsum : ac (gShift ψ 0) h = ((autocorr ψ h : ℝ) : ℂ) := by
    unfold ac gShift autocorr
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_zero, add_zero, star_mul, star_star, Complex.ofReal_mul]
    have h1 : star (ψ (x + h)) * ψ (x + h) = ((‖ψ (x + h)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2]
  rw [hsum, Complex.norm_real,
    Real.norm_of_nonneg (show 0 <= autocorr ψ h from Finset.sum_nonneg fun _ _ => by positivity)]
private lemma purity_eq_Q_add_extra (ψ : F2 -> ℂ) :
    purity ψ = Q ψ + ∑ u ∈ Finset.univ.erase (0 : F2), extraG (gShift ψ u) := by
  have hinner : ∀ u : F2,
      (∑ v : F2, ‖W ψ u v‖ ^ 4) = 25 * ∑ h : F2, ‖ac (gShift ψ u) h‖ ^ 2 := by
    intro u
    have hrew : ∀ v : F2, W ψ u v = ∑ x : F2, gShift ψ u x * ω ^ (dot v x).val := by
      intro v; unfold W gShift
      refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hrew]
    exact fourier_fourth_eq_sum_ac_sq (gShift ψ u)
  have hp : purity ψ = ∑ u : F2, ∑ h : F2, ‖ac (gShift ψ u) h‖ ^ 2 := by
    unfold purity
    change (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 4 = _
    simp_rw [hinner, ← Finset.mul_sum]; ring
  rw [hp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2))]
  have hu0 : (∑ h : F2, ‖ac (gShift ψ 0) h‖ ^ 2) =
      P2 ψ ^ 2 + ∑ h ∈ Finset.univ.erase (0 : F2), autocorr ψ h ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2))]
    simp_rw [ac_gShift_zero]
    have h0 : autocorr ψ 0 = P2 ψ := by
      unfold autocorr P2
      refine Finset.sum_congr rfl fun x _ => by rw [add_zero]; ring
    rw [h0]
  have hune : ∀ u ∈ Finset.univ.erase (0 : F2),
      (∑ h : F2, ‖ac (gShift ψ u) h‖ ^ 2) = autocorr ψ u ^ 2 + extraG (gShift ψ u) := by
    intro u _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2)), ac_zero, Aval_gShift]
    rfl
  rw [hu0, Finset.sum_congr rfl hune, Finset.sum_add_distrib]
  unfold Q; ring
private def f2OfNat (n : Nat) : F2 := pair ((n / 5 : Nat) : ZMod 5) ((n % 5 : Nat) : ZMod 5)
private def natOfF2 (x : F2) : Nat := 5 * (x 0).val + (x 1).val
private lemma natOfF2_lt (x : F2) : natOfF2 x < 25 := by
  unfold natOfF2
  have h0 : (x 0).val < 5 := ZMod.val_lt (x 0)
  have h1 : (x 1).val < 5 := ZMod.val_lt (x 1)
  omega
private lemma f2OfNat_natOfF2 (x : F2) : f2OfNat (natOfF2 x) = x := by
  have h : ∀ a b : ZMod 5, f2OfNat (5 * a.val + b.val) = pair a b := by decide
  rw [← pair_eta x]
  exact h (x 0) (x 1)
private lemma natOfF2_f2OfNat (n : Nat) (hn : n < 25) : natOfF2 (f2OfNat n) = n := by
  have h : ∀ k : Fin 25, natOfF2 (f2OfNat k.val) = k.val := by decide
  exact h ⟨n, hn⟩
private lemma natOfF2_inj : Function.Injective natOfF2 := by
  intro x y h
  have := congrArg f2OfNat h
  rwa [f2OfNat_natOfF2, f2OfNat_natOfF2] at this
private def subF2Nat (a b : Nat) : Nat :=
  5 * ((a / 5 + 5 - b / 5) % 5) + (a % 5 + 5 - b % 5) % 5
private def addF2Nat (a b : Nat) : Nat :=
  5 * ((a / 5 + b / 5) % 5) + (a % 5 + b % 5) % 5
private lemma addF2Nat_spec (x y : F2) :
    addF2Nat (natOfF2 x) (natOfF2 y) = natOfF2 (x + y) := by
  have h : ∀ a b c d : ZMod 5,
      addF2Nat (5 * a.val + b.val) (5 * c.val + d.val) =
        5 * (a + c).val + (b + d).val := by decide
  exact h (x 0) (x 1) (y 0) (y 1)
private def setOfPts (pts : List Nat) : Finset F2 :=
  (pts.map f2OfNat).toFinset
private lemma mem_setOfPts_iff (pts : List Nat) (hvalid : ∀ p ∈ pts, p < 25) (x : F2) :
    x ∈ setOfPts pts ↔ natOfF2 x ∈ pts := by
  unfold setOfPts
  rw [List.mem_toFinset, List.mem_map]
  constructor
  . rintro ⟨p, hp, rfl⟩
    rwa [natOfF2_f2OfNat p (hvalid p hp)]
  . intro hx
    exact ⟨natOfF2 x, hx, f2OfNat_natOfF2 x⟩
private def getDNat : List Nat -> Nat -> Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getDNat xs n
private lemma getDNat_eq_getElem (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    getDNat xs i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
private lemma getDNat_mem (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    getDNat xs i ∈ xs := by
  rw [getDNat_eq_getElem xs i hi]
  exact List.getElem_mem hi
private lemma sum_setOfPts {M : Type*} [AddCommMonoid M] (pts : List Nat)
    (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < 25) (f : F2 -> M) :
    ∑ x ∈ setOfPts pts, f x = ∑ i ∈ Finset.range pts.length, f (f2OfNat (getDNat pts i)) := by
  have hnd_map : (pts.map f2OfNat).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnd
    have := congrArg natOfF2 hab
    rwa [natOfF2_f2OfNat a (hlt a ha), natOfF2_f2OfNat b (hlt b hb)] at this
  unfold setOfPts
  rw [List.sum_toFinset _ hnd_map, List.map_map]
  have hsum : ∀ (l : List Nat) (g : Nat -> M),
      (l.map g).sum = ∑ i ∈ Finset.range l.length, g (getDNat l i) := by
    intro l g
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
        getDNat, ih, add_comm]
  exact hsum pts (fun p => f (f2OfNat p))
private def ptsValid (pts : List Nat) : Bool :=
  pts.all (· < 25) && pts.Nodup
private lemma ptsValid_spec (pts : List Nat) (h : ptsValid pts = true) :
    (∀ p ∈ pts, p < 25) /\ pts.Nodup := by
  simp only [ptsValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h
private def pairsList (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun i => (List.range (m - i)).map fun d => (i, i + d)
private lemma mem_pairsList_iff (m : Nat) (p : Nat × Nat) :
    p ∈ pairsList m ↔ p.1 <= p.2 /\ p.2 < m := by
  unfold pairsList
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  . rintro ⟨i, hi, d, hd, heq⟩
    cases heq; omega
  . rintro ⟨h1, h2⟩
    exact ⟨p.1, by omega, p.2 - p.1, by omega, Prod.ext rfl (by dsimp; omega)⟩
private def halfShiftsNat : List Nat := [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
private def hshiftOfDiff (d : Nat) : Nat :=
  match d with
  | 1 | 4 => 0 | 2 | 3 => 1 | 5 | 20 => 2 | 6 | 24 => 3 | 7 | 23 => 4 | 8 | 22 => 5
  | 9 | 21 => 6 | 10 | 15 => 7 | 11 | 19 => 8 | 12 | 18 => 9 | 13 | 17 => 10 | _ => 11
private lemma hshiftOfDiff_symm (a b : Nat) (ha : a < 25) (hb : b < 25) :
    hshiftOfDiff (subF2Nat a b) = hshiftOfDiff (subF2Nat b a) := by
  have h : ∀ x y : Fin 25, hshiftOfDiff (subF2Nat x.val y.val) = hshiftOfDiff (subF2Nat y.val x.val) := by decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩
private lemma hshiftOfDiff_lt (d : Nat) : hshiftOfDiff d < 12 := by
  unfold hshiftOfDiff; split <;> omega
private lemma hshiftOfDiff_spec (x y : F2) (hxy : x ≠ y) (k : Nat) (hk : k < 12) :
    hshiftOfDiff (subF2Nat (natOfF2 x) (natOfF2 y)) = k ↔
      y = x + f2OfNat (getDNat halfShiftsNat k) \/ x = y + f2OfNat (getDNat halfShiftsNat k) := by
  have h : ∀ a b : Fin 25, ∀ c : Fin 12, a ≠ b →
      ((hshiftOfDiff (subF2Nat a.val b.val) == c.val) =
       (b.val == addF2Nat a.val (getDNat halfShiftsNat c.val) ||
        a.val == addF2Nat b.val (getDNat halfShiftsNat c.val))) := by decide
  have hne : (⟨natOfF2 x, natOfF2_lt x⟩ : Fin 25) ≠ ⟨natOfF2 y, natOfF2_lt y⟩ := fun heq =>
    hxy (natOfF2_inj (Fin.mk.inj heq))
  have h0 := h ⟨natOfF2 x, natOfF2_lt x⟩ ⟨natOfF2 y, natOfF2_lt y⟩ ⟨k, hk⟩ hne
  have hk25 : getDNat halfShiftsNat k < 25 := by
    have : ∀ c : Fin 12, getDNat halfShiftsNat c.val < 25 := by decide
    exact this ⟨k, hk⟩
  have h1 : natOfF2 y = addF2Nat (natOfF2 x) (getDNat halfShiftsNat k) ↔ y = x + f2OfNat (getDNat halfShiftsNat k) := by
    have hadd : addF2Nat (natOfF2 x) (getDNat halfShiftsNat k) = natOfF2 (x + f2OfNat (getDNat halfShiftsNat k)) := by
      conv_lhs => rw [← natOfF2_f2OfNat (getDNat halfShiftsNat k) hk25]
      exact addF2Nat_spec x (f2OfNat (getDNat halfShiftsNat k))
    rw [hadd]; exact ⟨fun heq => natOfF2_inj heq, congrArg natOfF2⟩
  have h2 : natOfF2 x = addF2Nat (natOfF2 y) (getDNat halfShiftsNat k) ↔ x = y + f2OfNat (getDNat halfShiftsNat k) := by
    have hadd : addF2Nat (natOfF2 y) (getDNat halfShiftsNat k) = natOfF2 (y + f2OfNat (getDNat halfShiftsNat k)) := by
      conv_lhs => rw [← natOfF2_f2OfNat (getDNat halfShiftsNat k) hk25]
      exact addF2Nat_spec y (f2OfNat (getDNat halfShiftsNat k))
    rw [hadd]; exact ⟨fun heq => natOfF2_inj heq, congrArg natOfF2⟩
  have hiff : (hshiftOfDiff (subF2Nat (natOfF2 x) (natOfF2 y)) = k) ↔
      (natOfF2 y = addF2Nat (natOfF2 x) (getDNat halfShiftsNat k) ∨
       natOfF2 x = addF2Nat (natOfF2 y) (getDNat halfShiftsNat k)) :=
    iff_of_eq (by simpa only [beq_iff_eq, Bool.or_eq_true] using congrArg (fun b => b = true) h0)
  rw [hiff, h1, h2]
private lemma sum_erase_zero_eq_two_halfShifts (f : F2 -> ℝ) (hneg : ∀ u : F2, f (-u) = f u) :
    (∑ u ∈ Finset.univ.erase (0 : F2), f u) =
      2 * ∑ k ∈ Finset.range 12, f (f2OfNat (getDNat halfShiftsNat k)) := by
  have hsub25 : ∀ a : Fin 25, subF2Nat 0 a.val < 25 := by decide
  have hhs25 : ∀ k : Nat, k < 12 -> getDNat halfShiftsNat k < 25 := fun k hk =>
    (by decide : ∀ c : Fin 12, getDNat halfShiftsNat c.val < 25) ⟨k, hk⟩
  have hfin : ∀ g : Fin 25 -> ℝ, (∀ i : Fin 25, g ⟨subF2Nat 0 i.val, hsub25 i⟩ = g i) →
      (∑ i ∈ (Finset.univ : Finset (Fin 25)).erase ⟨0, by decide⟩, g i) =
      2 * ∑ k : Fin 12, g ⟨getDNat halfShiftsNat k.val, hhs25 k.val k.isLt⟩ := by
    intro g hg
    have h24 : ((Finset.univ : Finset (Fin 25)).erase ⟨0, by decide⟩) =
        {⟨1, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
         ⟨5, by decide⟩, ⟨20, by decide⟩, ⟨6, by decide⟩, ⟨24, by decide⟩,
         ⟨7, by decide⟩, ⟨23, by decide⟩, ⟨8, by decide⟩, ⟨22, by decide⟩,
         ⟨9, by decide⟩, ⟨21, by decide⟩, ⟨10, by decide⟩, ⟨15, by decide⟩,
         ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨12, by decide⟩, ⟨18, by decide⟩,
         ⟨13, by decide⟩, ⟨17, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩} := by decide
    have hpair : ∀ a b : Fin 25, subF2Nat 0 a.val = b.val -> g b = g a := fun a b hab => by
      have hfin_eq : (⟨subF2Nat 0 a.val, hsub25 a⟩ : Fin 25) = b := Fin.ext hab
      rw [← hfin_eq]; exact hg a
    have h4 : g ⟨4, by decide⟩ = g ⟨1, by decide⟩ := hpair ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
    have h3 : g ⟨3, by decide⟩ = g ⟨2, by decide⟩ := hpair ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
    have h20 : g ⟨20, by decide⟩ = g ⟨5, by decide⟩ := hpair ⟨5, by decide⟩ ⟨20, by decide⟩ (by decide)
    have h24' : g ⟨24, by decide⟩ = g ⟨6, by decide⟩ := hpair ⟨6, by decide⟩ ⟨24, by decide⟩ (by decide)
    have h23 : g ⟨23, by decide⟩ = g ⟨7, by decide⟩ := hpair ⟨7, by decide⟩ ⟨23, by decide⟩ (by decide)
    have h22 : g ⟨22, by decide⟩ = g ⟨8, by decide⟩ := hpair ⟨8, by decide⟩ ⟨22, by decide⟩ (by decide)
    have h21 : g ⟨21, by decide⟩ = g ⟨9, by decide⟩ := hpair ⟨9, by decide⟩ ⟨21, by decide⟩ (by decide)
    have h15 : g ⟨15, by decide⟩ = g ⟨10, by decide⟩ := hpair ⟨10, by decide⟩ ⟨15, by decide⟩ (by decide)
    have h19 : g ⟨19, by decide⟩ = g ⟨11, by decide⟩ := hpair ⟨11, by decide⟩ ⟨19, by decide⟩ (by decide)
    have h18 : g ⟨18, by decide⟩ = g ⟨12, by decide⟩ := hpair ⟨12, by decide⟩ ⟨18, by decide⟩ (by decide)
    have h17 : g ⟨17, by decide⟩ = g ⟨13, by decide⟩ := hpair ⟨13, by decide⟩ ⟨17, by decide⟩ (by decide)
    have h16 : g ⟨16, by decide⟩ = g ⟨14, by decide⟩ := hpair ⟨14, by decide⟩ ⟨16, by decide⟩ (by decide)
    rw [h24, Fin.sum_univ_def]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, List.finRange,
      List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    dsimp only [Fin.succ, Fin.val_zero, Fin.val_succ, halfShiftsNat, getDNat] at *
    linarith
  have hbij : (∑ u ∈ Finset.univ.erase (0 : F2), f u) =
      ∑ i ∈ (Finset.univ : Finset (Fin 25)).erase ⟨0, by decide⟩, f (f2OfNat i.val) := by
    refine Finset.sum_bij (fun u _ => ⟨natOfF2 u, natOfF2_lt u⟩) (fun u hu => ?_) (fun u1 _ u2 _ h => ?_)
      (fun i hi => ⟨f2OfNat i.val, ?_, ?_⟩) (fun u _ => by rw [f2OfNat_natOfF2])
    . refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hu).1 ?_, Finset.mem_univ _⟩
      apply natOfF2_inj; have h0' := Fin.mk.inj h0; exact h0'.trans (by decide : (0 : Nat) = natOfF2 0)
    . exact natOfF2_inj (Fin.mk.inj h)
    . refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hi).1 ?_, Finset.mem_univ _⟩
      apply Fin.ext; rw [← natOfF2_f2OfNat i.val i.isLt, h0]; decide
    . apply Fin.ext; exact natOfF2_f2OfNat i.val i.isLt
  rw [hbij, ← Fin.sum_univ_eq_sum_range (fun k => f (f2OfNat (getDNat halfShiftsNat k))) 12]
  refine hfin (fun i => f (f2OfNat i.val)) fun i => ?_
  have hsub : f2OfNat (subF2Nat 0 i.val) = -(f2OfNat i.val) := by
    have : ∀ a : Fin 25, f2OfNat (subF2Nat 0 a.val) = -(f2OfNat a.val) := by decide
    exact this i
  rw [hsub, hneg]
private lemma Bval_gShift_neg (ψ : F2 -> ℂ) (u : F2) :
    Bval (gShift ψ (-u)) = Bval (gShift ψ u) := by
  unfold Bval gShift
  exact Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun x => by
    change (‖star (ψ (x + -u)) * ψ x‖ ^ 2) ^ 2 = (‖star (ψ (x + -u + u)) * ψ (x + -u)‖ ^ 2) ^ 2
    rw [neg_add_cancel_right, norm_mul, norm_mul, norm_star, norm_star]; ring
private lemma extraG_gShift_neg (ψ : F2 -> ℂ) (u : F2) :
    extraG (gShift ψ (-u)) = extraG (gShift ψ u) := by
  have hrel : ∀ x : F2, gShift ψ (-u) x = star (gShift ψ u (x + -u)) := fun x => by
    unfold gShift; rw [neg_add_cancel_right, star_mul, star_star, mul_comm]
  have hac : ∀ h : F2, ‖ac (gShift ψ (-u)) h‖ ^ 2 = ‖ac (gShift ψ u) h‖ ^ 2 := fun h => by
    have hst : ac (gShift ψ (-u)) h = star (ac (gShift ψ u) h) := by
      unfold ac; rw [star_sum]
      exact Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun x => by
        change gShift ψ (-u) (x + h) * star (gShift ψ (-u) x) =
          star (gShift ψ u ((x + -u) + h) * star (gShift ψ u (x + -u)))
        rw [hrel (x + h), hrel x, star_mul, star_star, add_right_comm, mul_comm]
    rw [hst, norm_star]
  unfold extraG; exact Finset.sum_congr rfl fun h _ => hac h
private lemma purity_eq_halfShifts (ψ : F2 -> ℂ) :
    purity ψ = P4 ψ + 2 * ∑ k ∈ Finset.range 12,
      (Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
       2 * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 +
       extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) := by
  rw [purity_eq_Q_add_extra]
  unfold Q
  have hP2 : P2 ψ ^ 2 = P4 ψ + ∑ u ∈ Finset.univ.erase (0 : F2), Bval (gShift ψ u) := by
    linarith [sum_Bval_gShift ψ]
  rw [hP2]
  have hcomb :
      (∑ u ∈ Finset.univ.erase (0 : F2), Bval (gShift ψ u)) +
      2 * (∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2) +
      (∑ u ∈ Finset.univ.erase (0 : F2), extraG (gShift ψ u)) =
      ∑ u ∈ Finset.univ.erase (0 : F2), (Bval (gShift ψ u) + 2 * autocorr ψ u ^ 2 + extraG (gShift ψ u)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hneg : ∀ u : F2,
      Bval (gShift ψ (-u)) + 2 * autocorr ψ (-u) ^ 2 + extraG (gShift ψ (-u)) =
      Bval (gShift ψ u) + 2 * autocorr ψ u ^ 2 + extraG (gShift ψ u) := fun u => by
    rw [Bval_gShift_neg, autocorr_neg, extraG_gShift_neg]
  linarith [hcomb, sum_erase_zero_eq_two_halfShifts
    (fun u => Bval (gShift ψ u) + 2 * autocorr ψ u ^ 2 + extraG (gShift ψ u)) hneg]
private def mkShTbl (pts : List Nat) : List (List Nat) :=
  pts.map fun x => pts.map fun y => hshiftOfDiff (subF2Nat x y)
private lemma getSh_mkShTbl (pts : List Nat) (i j : Nat)
    (hi : i < pts.length) (hj : j < pts.length) :
    ((mkShTbl pts).getD i []).getD j 0 = hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) := by
  unfold mkShTbl
  have hi' : i < (pts.map fun x => pts.map fun y => hshiftOfDiff (subF2Nat x y)).length := by simp [hi]
  have hj' : j < (pts.map fun y => hshiftOfDiff (subF2Nat pts[i] y)).length := by simp [hj]
  rw [List.getD_eq_getElem _ _ hi', List.getElem_map, List.getD_eq_getElem _ _ hj',
    List.getElem_map, getDNat_eq_getElem pts i hi, getDNat_eq_getElem pts j hj]
private def normP (x0 x1 y0 y1 : Nat) : (Nat × Nat) × (Nat × Nat) :=
  if x0 < y0 || (x0 == y0 && x1 <= y1) then ((x0, x1), (y0, y1)) else ((y0, y1), (x0, x1))
private def merge22 (u0 u1 v0 v1 : Nat) : Nat × Nat × Nat × Nat :=
  if u0 <= v0 then
    if u1 <= v0 then (u0, u1, v0, v1)
    else if u1 <= v1 then (u0, v0, u1, v1)
    else (u0, v0, v1, u1)
  else
    if v1 <= u0 then (v0, v1, u0, u1)
    else if v1 <= u1 then (v0, u0, v1, u1)
    else (v0, u0, u1, v1)
private def quadsSet (m : Nat) : Finset (Nat × Nat × Nat × Nat) :=
  (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m).filter
    fun t => t.1 <= t.2.1 /\ t.2.1 <= t.2.2.1 /\ t.2.2.1 <= t.2.2.2
private lemma mem_quadsSet_iff (m : Nat) (t : Nat × Nat × Nat × Nat) :
    t ∈ quadsSet m ↔ t.1 <= t.2.1 /\ t.2.1 <= t.2.2.1 /\ t.2.2.1 <= t.2.2.2 /\ t.2.2.2 < m := by
  unfold quadsSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private lemma normP_eq_iff (u0 u1 v0 v1 p0 p1 q0 q1 : Nat) :
    normP u0 u1 v0 v1 = normP p0 p1 q0 q1 ↔
      ((u0 = p0 /\ u1 = p1 /\ v0 = q0 /\ v1 = q1) \/ (u0 = q0 /\ u1 = q1 /\ v0 = p0 /\ v1 = p1)) := by
  unfold normP
  by_cases h1 : u0 < v0 \/ (u0 = v0 /\ u1 <= v1) <;> by_cases h2 : p0 < q0 \/ (p0 = q0 /\ p1 <= q1)
  . have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = true := by simp [h1]
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = true := by simp [h2]
    rw [if_pos hb1, if_pos hb2]; simp only [Prod.mk.injEq]; constructor
    . intro h; left; omega
    . rintro (h | h) <;> omega
  . have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = true := by simp [h1]
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = false := by simp; omega
    rw [if_pos hb1, if_neg (by rw [hb2]; decide)]; simp only [Prod.mk.injEq]; constructor
    . intro h; right; omega
    . rintro (h | h) <;> omega
  . have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = false := by simp; omega
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = true := by simp [h2]
    rw [if_neg (by rw [hb1]; decide), if_pos hb2]; simp only [Prod.mk.injEq]; constructor
    . intro h; right; omega
    . rintro (h | h) <;> omega
  . have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = false := by simp; omega
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = false := by simp; omega
    rw [if_neg (by rw [hb1]; decide), if_neg (by rw [hb2]; decide)]; simp only [Prod.mk.injEq]; constructor
    . intro h; left; omega
    . rintro (h | h) <;> omega
private lemma merge22_m2_fiber_mem (a b c d x0 x1 y0 y1 : Nat)
    (hab : a <= b) (hbc : b <= c) (hcd : c <= d)
    (hx : x0 <= x1) (hy : y0 <= y1) :
    merge22 x0 x1 y0 y1 = (a, b, c, d) ↔
      normP x0 x1 y0 y1 = normP a b c d ∨
      normP x0 x1 y0 y1 = normP a c b d ∨
      normP x0 x1 y0 y1 = normP a d b c := by
  rw [normP_eq_iff, normP_eq_iff, normP_eq_iff]
  unfold merge22
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega
private def mkPairs2 (P : (Nat × Nat) × (Nat × Nat)) : Finset ((Nat × Nat) × (Nat × Nat)) :=
  {P, (P.2, P.1)}
private lemma normP_ord (u0 u1 v0 v1 : Nat) :
    (normP u0 u1 v0 v1).1.1 < (normP u0 u1 v0 v1).2.1 ∨
    ((normP u0 u1 v0 v1).1.1 = (normP u0 u1 v0 v1).2.1 /\ (normP u0 u1 v0 v1).1.2 <= (normP u0 u1 v0 v1).2.2) := by
  unfold normP
  by_cases h : u0 < v0 \/ (u0 = v0 /\ u1 <= v1)
  . have hb : (u0 < v0 || (u0 == v0 && u1 <= v1)) = true := by simp [h]
    rw [if_pos hb]; exact h
  . have hb : (u0 < v0 || (u0 == v0 && u1 <= v1)) = false := by simp; omega
    rw [if_neg (by rw [hb]; decide)]; dsimp only; omega
private lemma mem_mkPairs2_iff (P : (Nat × Nat) × (Nat × Nat)) (u v : Nat × Nat)
    (hord : P.1.1 < P.2.1 \/ (P.1.1 = P.2.1 /\ P.1.2 <= P.2.2)) :
    (u, v) ∈ mkPairs2 P ↔ normP u.1 u.2 v.1 v.2 = P := by
  rcases P with ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩; rcases u with ⟨x0, x1⟩; rcases v with ⟨y0, y1⟩
  dsimp only at hord ⊢
  have hnormP : normP a0 a1 b0 b1 = ((a0, a1), (b0, b1)) := by
    unfold normP; have hb : (a0 < b0 || (a0 == b0 && a1 <= b1)) = true := by simp [hord]
    rw [if_pos hb]
  simp only [mkPairs2, Finset.mem_insert, Finset.mem_singleton]
  constructor
  . rintro (h | h)
    . rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact hnormP
    . rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨e1, e2⟩; rcases Prod.mk.inj h2 with ⟨e3, e4⟩
      subst x0; subst x1; subst y0; subst y1
      unfold normP
      by_cases h1 : b0 < a0 \/ (b0 = a0 /\ b1 <= a1)
      . have e0 : a0 = b0 := by omega
        have e1 : a1 = b1 := by omega
        subst e0; subst e1; simp
      . have hb : (b0 < a0 || (b0 == a0 && b1 <= a1)) = false := by simp; omega
        rw [if_neg (by rw [hb]; decide)]
  . intro h
    unfold normP at h
    split_ifs at h
    . exact Or.inl h
    . rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Or.inr (Prod.ext h2 h1)
private lemma sum_mkPairs2 (F : (Nat × Nat) -> (Nat × Nat) -> ℝ)
    (hsym : ∀ u v, F u v = F v u) (P : (Nat × Nat) × (Nat × Nat)) :
    ∑ uv ∈ mkPairs2 P, F uv.1 uv.2 = (if P.1 = P.2 then 1 else 2) * F P.1 P.2 := by
  rcases P with ⟨u, v⟩
  by_cases huv : u = v
  . subst huv; simp [mkPairs2]
  . have hne : (u, v) ≠ (v, u) := fun h => huv (Prod.mk.inj h).1
    dsimp only [mkPairs2]
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton, if_neg huv, hsym v u]; ring
private lemma disjoint_mkPairs2 (P Q : (Nat × Nat) × (Nat × Nat))
    (hP : P.1.1 < P.2.1 \/ (P.1.1 = P.2.1 /\ P.1.2 <= P.2.2))
    (hQ : Q.1.1 < Q.2.1 \/ (Q.1.1 = Q.2.1 /\ Q.1.2 <= Q.2.2))
    (hne : P ≠ Q) : Disjoint (mkPairs2 P) (mkPairs2 Q) := by
  rw [Finset.disjoint_left]
  intro ⟨u, v⟩ hu hv
  rw [mem_mkPairs2_iff P u v hP] at hu; rw [mem_mkPairs2_iff Q u v hQ] at hv
  exact hne (hu.symm.trans hv)
private lemma normP_eq_bounds (m u0 u1 v0 v1 x0 x1 y0 y1 : Nat)
    (h : normP u0 u1 v0 v1 = normP x0 x1 y0 y1)
    (hx : x0 <= x1 /\ x1 < m) (hy : y0 <= y1 /\ y1 < m) :
    u0 <= u1 /\ u1 < m /\ v0 <= v1 /\ v1 < m := by
  rw [normP_eq_iff] at h; rcases h with h | h <;> omega
private lemma sum_union3_mkPairs2 (F : (Nat × Nat) -> (Nat × Nat) -> ℝ)
    (hsym : ∀ u v, F u v = F v u)
    (p1 p2 p3 : (Nat × Nat) × (Nat × Nat))
    (hp1o : p1.1.1 < p1.2.1 \/ (p1.1.1 = p1.2.1 /\ p1.1.2 <= p1.2.2))
    (hp2o : p2.1.1 < p2.2.1 \/ (p2.1.1 = p2.2.1 /\ p2.1.2 <= p2.2.2))
    (hp3o : p3.1.1 < p3.2.1 \/ (p3.1.1 = p3.2.1 /\ p3.1.2 <= p3.2.2)) :
    ∑ x ∈ mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3, F x.1 x.2 =
      (if p1.1 = p1.2 then 1 else 2) * F p1.1 p1.2 +
      (if p2 = p1 then 0 else (if p2.1 = p2.2 then 1 else 2) * F p2.1 p2.2) +
      (if p3 = p1 \/ p3 = p2 then 0 else (if p3.1 = p3.2 then 1 else 2) * F p3.1 p3.2) := by
  by_cases h21 : p2 = p1 <;> by_cases h31 : p3 = p1 <;> by_cases h32 : p3 = p2
  . have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 := by rw [h21, h31]; ext x; simp
    rw [hu, sum_mkPairs2 F hsym]; simp [h21, h31]
  . exact absurd (h31.trans h21.symm) h32
  . exact absurd (h32.trans h21) h31
  . have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 ∪ mkPairs2 p3 := by rw [h21]; ext x; simp
    rw [hu, Finset.sum_union (disjoint_mkPairs2 p1 p3 hp1o hp3o (Ne.symm h31)),
      sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]; simp [h21, h31]
  . exact absurd (h32.symm.trans h31) h21
  . have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 ∪ mkPairs2 p2 := by rw [h31]; ext x; simp; tauto
    rw [hu, Finset.sum_union (disjoint_mkPairs2 p1 p2 hp1o hp2o (Ne.symm h21)),
      sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]; simp [h21, h31]
  . have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 ∪ mkPairs2 p2 := by rw [h32]; ext x; simp
    rw [hu, Finset.sum_union (disjoint_mkPairs2 p1 p2 hp1o hp2o (Ne.symm h21)),
      sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]; simp [h21, h32]
  . have hd12 := disjoint_mkPairs2 p1 p2 hp1o hp2o (Ne.symm h21)
    have hd13 := disjoint_mkPairs2 p1 p3 hp1o hp3o (Ne.symm h31)
    have hd23 := disjoint_mkPairs2 p2 p3 hp2o hp3o (Ne.symm h32)
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.sum_union hd12, sum_mkPairs2 F hsym, sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]
    simp [h21, h31, h32]
private lemma sum_m2_pair_regroup_gen (m : Nat) (F : (Nat × Nat) -> (Nat × Nat) -> ℝ)
    (hsym : ∀ u v, F u v = F v u) :
    (∑ u ∈ (pairsList m).toFinset, ∑ v ∈ (pairsList m).toFinset, F u v) =
    ∑ t ∈ quadsSet m,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
      let ev (P : (Nat × Nat) × (Nat × Nat)) : ℝ :=
        (if P.1 = P.2 then 1 else 2) * F P.1 P.2
      ev p1 + (if p2 = p1 then 0 else ev p2) + (if p3 = p1 \/ p3 = p2 then 0 else ev p3) := by
  let Pm := (pairsList m).toFinset
  rw [← Finset.sum_product']
  have hmaps : ∀ uv ∈ Pm ×ˢ Pm, merge22 uv.1.1 uv.1.2 uv.2.1 uv.2.2 ∈ quadsSet m := by
    intro uv huv
    simp only [Finset.mem_product, Pm, List.mem_toFinset, mem_pairsList_iff] at huv
    rw [mem_quadsSet_iff]; unfold merge22; split_ifs <;> dsimp only <;> omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet_iff] at ht; dsimp only at ht
  rcases ht with ⟨hab, hbc, hcd, hdm⟩
  let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
  have hfib_eq : (Pm ×ˢ Pm).filter (fun uv => merge22 uv.1.1 uv.1.2 uv.2.1 uv.2.2 = (a, b, c, d)) =
      mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 := by
    ext ⟨⟨u0, u1⟩, ⟨v0, v1⟩⟩
    simp only [Finset.mem_filter, Finset.mem_product, Pm, List.mem_toFinset, mem_pairsList_iff,
      Finset.mem_union, mem_mkPairs2_iff p1 (u0, u1) (v0, v1) (normP_ord a b c d),
      mem_mkPairs2_iff p2 (u0, u1) (v0, v1) (normP_ord a c b d),
      mem_mkPairs2_iff p3 (u0, u1) (v0, v1) (normP_ord a d b c)]
    constructor
    . rintro ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hm⟩
      have hm' := (merge22_m2_fiber_mem a b c d u0 u1 v0 v1 hab hbc hcd hu1 hv1).mp hm
      tauto
    . intro hor
      have huv_in : u0 <= u1 /\ u1 < m /\ v0 <= v1 /\ v1 < m := by
        rcases hor with (h | h) | h
        . exact normP_eq_bounds m u0 u1 v0 v1 a b c d h ⟨hab, by omega⟩ ⟨hcd, hdm⟩
        . exact normP_eq_bounds m u0 u1 v0 v1 a c b d h ⟨by omega, by omega⟩ ⟨by omega, hdm⟩
        . exact normP_eq_bounds m u0 u1 v0 v1 a d b c h ⟨by omega, hdm⟩ ⟨hbc, by omega⟩
      refine ⟨⟨⟨huv_in.1, huv_in.2.1⟩, ⟨huv_in.2.2.1, huv_in.2.2.2⟩⟩, ?_⟩
      exact (merge22_m2_fiber_mem a b c d u0 u1 v0 v1 hab hbc hcd huv_in.1 huv_in.2.2.1).mpr (by tauto)
  rw [hfib_eq]
  exact sum_union3_mkPairs2 F hsym p1 p2 p3 (normP_ord a b c d) (normP_ord a c b d) (normP_ord a d b c)
private lemma normP_ordered_1 (a b c d : Nat) (hab : a <= b) (hbc : b <= c) (hcd : c <= d) :
    normP a b c d = ((a, b), (c, d)) := by
  unfold normP; have hb : (a < c || (a == c && b <= d)) = true := by
    by_cases h : a < c <;> simp [h]; omega
  rw [if_pos hb]
private lemma normP_ordered_2 (a b c d : Nat) (hab : a <= b) (hcd : c <= d) :
    normP a c b d = ((a, c), (b, d)) := by
  unfold normP; have hb : (a < b || (a == b && c <= d)) = true := by
    by_cases h : a < b <;> simp [h]; omega
  rw [if_pos hb]
private lemma normP_ordered_3 (a b c d : Nat) (hab : a <= b) :
    normP a d b c = if a = b /\ c < d then ((b, c), (a, d)) else ((a, d), (b, c)) := by
  unfold normP
  by_cases h : a = b /\ c < d
  . have hb : (a < b || (a == b && d <= c)) = false := by simp; omega
    rw [if_pos h, if_neg (by rw [hb]; decide)]
  . have hb : (a < b || (a == b && d <= c)) = true := by
      by_cases hlt : a < b <;> simp [hlt]; omega
    rw [if_neg h, if_pos hb]
private lemma multinom_coeff_eq (a b c d : Nat) (hab : a <= b) (hbc : b <= c) (hcd : c <= d) :
    let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
    let w (P : (Nat × Nat) × (Nat × Nat)) : Int :=
      (if P.1 = P.2 then 1 else 2) * (if P.1.1 = P.1.2 then 1 else 2) * (if P.2.1 = P.2.2 then 1 else 2)
    w p1 + (if p2 = p1 then 0 else w p2) + (if p3 = p1 \/ p3 = p2 then 0 else w p3) =
      if a = b then
        if b = c then (if c = d then 1 else 4) else (if c = d then 6 else 12)
      else
        if b = c then (if c = d then 4 else 12) else (if c = d then 12 else 24) := by
  dsimp only
  rw [normP_ordered_1 a b c d hab hbc hcd, normP_ordered_2 a b c d hab hcd, normP_ordered_3 a b c d hab]
  by_cases eab : a = b <;> by_cases ebc : b = c <;> by_cases ecd : c = d
  . subst eab; subst ebc; subst ecd; simp
  . subst eab; subst ebc
    have hlt : a < d := by omega
    simp [hlt, ne_of_lt hlt]
  . subst eab; subst ecd
    have hlt : a < c := by omega
    simp [ne_of_lt hlt, ne_of_gt hlt]
  . subst eab
    have h1 : a < c := by omega
    have h2 : c < d := by omega
    have h3 : a < d := by omega
    simp [h2, ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_gt h1]
  . subst ebc; subst ecd
    have h1 : a < b := by omega
    simp [ne_of_lt h1]
  . subst ebc
    have h1 : a < b := by omega
    have h2 : b < d := by omega
    have h3 : a < d := by omega
    simp [ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_gt h2]
  . subst ecd
    have h1 : a < b := by omega
    have h2 : b < c := by omega
    have h3 : a < c := by omega
    simp [ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_gt h2]
  . have h1 : a < b := by omega
    have h2 : b < c := by omega
    have h3 : c < d := by omega
    have h4 : a < c := by omega
    have h5 : b < d := by omega
    have h6 : a < d := by omega
    simp [ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_lt h4, ne_of_lt h5, ne_of_lt h6,
      ne_of_gt h2, ne_of_gt h3]
private lemma normP_prod4 (p : Nat -> ℝ) (u0 u1 v0 v1 : Nat) :
    p (normP u0 u1 v0 v1).1.1 * p (normP u0 u1 v0 v1).1.2 *
    p (normP u0 u1 v0 v1).2.1 * p (normP u0 u1 v0 v1).2.2 = p u0 * p u1 * p v0 * p v1 := by
  unfold normP; split_ifs <;> ring
private def allRangeBool : Nat -> Nat -> (Nat -> Bool) -> Bool
  | 0, _, _ => true
  | k + 1, i, f => f i && allRangeBool k (Nat.add i 1) f
private lemma allRangeBool_iff (k i : Nat) (f : Nat -> Bool) :
    allRangeBool k i f = true ↔ ∀ x, i <= x -> x < i + k -> f x = true := by
  induction k generalizing i with
  | zero => simp [allRangeBool]; omega
  | succ k ih =>
    simp only [allRangeBool, Nat.add_eq, Bool.and_eq_true, ih]
    constructor
    . rintro ⟨h0, hrest⟩ x h1 h2
      by_cases hxi : x = i
      . subst hxi; exact h0
      . exact hrest x (by omega) (by omega)
    . intro hall
      exact ⟨hall i (le_refl i) (by omega), fun x h1 h2 => hall x (by omega) (by omega)⟩
private lemma getDNat_eq_getD (l : List Nat) (i : Nat) : getDNat l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [getDNat, ih]
private lemma natBeq_eq_beq (x y : Nat) : Nat.beq x y = (x == y) := by
  have h : ∀ a b : Nat, Nat.beq a b = true ↔ a = b := by
    intro a; induction a with
    | zero => intro b; cases b <;> simp [Nat.beq]
    | succ a ih => intro b; cases b <;> simp [Nat.beq, ih]
  exact Bool.eq_iff_iff.mpr ((h x y).trans beq_iff_eq.symm)
private def getDList {α : Type} : List (List α) -> Nat -> List α
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getDList xs n
private lemma getDList_eq_getD {α : Type} (l : List (List α)) (i : Nat) :
    getDList l i = l.getD i [] := by
  induction l generalizing i with
  | nil => simp [getDList]
  | cons x xs ih => cases i <;> simp [getDList, ih]
private def getPairRow : List (Nat × List Nat) -> Nat -> Nat × List Nat
  | [], _ => (0, [])
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getPairRow xs n
private lemma getPairRow_eq_getD (l : List (Nat × List Nat)) (i : Nat) :
    getPairRow l i = l.getD i (0, []) := by
  induction l generalizing i with
  | nil => simp [getPairRow]
  | cons x xs ih => cases i <;> simp [getPairRow, ih]
private def forceList {α : Type} (xs : List α) (k : List α -> Bool) : Bool :=
  match xs with
  | [] => k []
  | h :: t => k (h :: t)
private lemma forceList_eq {α : Type} (xs : List α) (k : List α -> Bool) :
    forceList xs k = k xs := by
  cases xs <;> rfl
private def dotNatAux : List Nat -> List Nat -> Nat -> Nat
  | [], _, acc => acc
  | _, [], acc => acc
  | a :: xs, b :: ys, acc => dotNatAux xs ys (Nat.add acc (Nat.mul a b))
private lemma dotNatAux_add (xs ys : List Nat) (acc : Nat) :
    dotNatAux xs ys acc = acc + dotNatAux xs ys 0 := by
  induction xs generalizing ys acc with
  | nil => simp [dotNatAux]
  | cons a xs ih =>
    cases ys with
    | nil => simp [dotNatAux]
    | cons b ys =>
      simp only [dotNatAux, Nat.add_eq, Nat.mul_eq, zero_add]
      rw [ih ys (acc + a * b), ih ys (a * b)]; omega
private lemma dotNat_signed (u v : List Nat) (R H : Nat) (hu : u.length = R) (hv : v.length = R) :
    (∑ r ∈ Finset.range R, (((u.getD r 0 : Int) - (H : Int)) * ((v.getD r 0 : Int) - (H : Int)))) =
      ((dotNatAux u v 0 + R * (H * H) : Nat) : Int) - ((H * (u.sum + v.sum) : Nat) : Int) := by
  induction R generalizing u v with
  | zero =>
    have h1 : u = [] := List.eq_nil_of_length_eq_zero hu
    have h2 : v = [] := List.eq_nil_of_length_eq_zero hv
    subst h1; subst h2; simp [dotNatAux]
  | succ R ih =>
    cases u with
    | nil => simp at hu
    | cons a xs =>
      cases v with
      | nil => simp at hv
      | cons b ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hu hv
        rw [Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons, dotNatAux,
          Nat.add_eq, Nat.mul_eq, zero_add]
        rw [dotNatAux_add xs ys (a * b), ih xs ys hu hv]
        push_cast; ring
private def quadsSet15 : Finset (Nat × Nat × Nat × Nat) := quadsSet 15
private lemma mem_quadsSet15_iff (t : Nat × Nat × Nat × Nat) :
    t ∈ quadsSet15 ↔ t.1 <= t.2.1 /\ t.2.1 <= t.2.2.1 /\ t.2.2.1 <= t.2.2.2 /\ t.2.2.2 < 15 :=
  mem_quadsSet_iff 15 t
private def sort4 (i j l m : Nat) : Nat × Nat × Nat × Nat :=
  merge22 (min i j) (max i j) (min l m) (max l m)
private lemma sort4_prod (p : Nat -> ℝ) (i j l m : Nat) :
    let t := sort4 i j l m
    p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2 = p i * p j * p l * p m := by
  unfold sort4 merge22
  dsimp only
  by_cases hij : i <= j <;> by_cases hlm : l <= m
  . simp only [min_eq_left hij, max_eq_right hij, min_eq_left hlm, max_eq_right hlm]
    split_ifs <;> dsimp only <;> ring
  . have hml : m <= l := Nat.le_of_not_le hlm
    simp only [min_eq_left hij, max_eq_right hij, min_eq_right hml, max_eq_left hml]
    split_ifs <;> dsimp only <;> ring
  . have hji : j <= i := Nat.le_of_not_le hij
    simp only [min_eq_right hji, max_eq_left hji, min_eq_left hlm, max_eq_right hlm]
    split_ifs <;> dsimp only <;> ring
  . have hji : j <= i := Nat.le_of_not_le hij
    have hml : m <= l := Nat.le_of_not_le hlm
    simp only [min_eq_right hji, max_eq_left hji, min_eq_right hml, max_eq_left hml]
    split_ifs <;> dsimp only <;> ring
private lemma sort4_mem_quadsSet15 (i j l m : Nat)
    (hi : i < 15) (hj : j < 15) (hl : l < 15) (hm : m < 15) :
    sort4 i j l m ∈ quadsSet15 := by
  rw [mem_quadsSet15_iff]
  unfold sort4 merge22
  split_ifs <;> dsimp only <;> omega
private def evalU1N (b c d : Nat) : List (Nat × Nat × Nat × Nat) -> Nat
  | [] => 0
  | (b', c', d', w) :: rest =>
    Nat.add (if Nat.beq b' b && Nat.beq c' c && Nat.beq d' d then w else 0) (evalU1N b c d rest)
private def evalU1HitsNat (a b c d : Nat) : List (Nat × Nat × Nat × Nat × Nat) -> Nat
  | [] => 0
  | (a', b', c', d', w) :: rest =>
    (if a' = a /\ b' = b /\ c' = c /\ d' = d then w else 0) + evalU1HitsNat a b c d rest
private lemma evalU1N_filterMap (a b c d : Nat) (hits : List (Nat × Nat × Nat × Nat × Nat)) :
    evalU1N b c d (hits.filterMap fun e => if e.1 == a then some (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) else none) =
      evalU1HitsNat a b c d hits := by
  induction hits with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨a', b', c', d', w⟩
    simp only [List.filterMap_cons, evalU1HitsNat]
    by_cases ha : a' = a
    . subst ha
      simp only [beq_self_eq_true, ↓reduceIte, evalU1N, Nat.add_eq, ih]
      congr 1
      by_cases e2 : b' = b <;> by_cases e3 : c' = c <;> by_cases e4 : d' = d <;> simp [e2, e3, e4]
    . have hbf : (a' == a) = false := beq_false_of_ne ha
      simp only [hbf, ha, Bool.false_eq_true, false_and, ↓reduceIte, zero_add]
      exact ih
private def pairGRow (shX shY wK : List Nat) (mult x0 x1 y0 y1 : Nat) : Nat :=
  if Nat.beq x0 x1 || Nat.beq y0 y1 then 0
  else
    let s1 := getDNat shX x1
    let s2 := getDNat shY y1
    if Nat.beq s1 s2 then Nat.mul mult (getDNat wK s1) else 0
private def sos105D (shA shB shC wK bK : List Nat)
    (u1BkA : List (Nat × Nat × Nat × Nat))
    (la lb lc : List (Nat × List Nat)) (S2 H RH2 a b c : Nat)
    (sab : Nat) (lab : List Nat) (sbc : Nat) (lbc : List Nat)
    (sac : Nat) (lac : List Nat) (d : Nat) : Bool :=
  let g1 := pairGRow shA shC wK (if Nat.beq a d then 1 else 2) a b c d
  let g2 := if Nat.beq b c then 0 else pairGRow shA shB wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d
  let g3 := if Nat.beq a b || Nat.beq c d then 0 else pairGRow shA shB wK 2 a d b c
  let gDiag :=
    if Nat.beq a d then 10000
    else if Nat.beq a b && Nat.beq c d then getDNat bK (getDNat shA c)
    else 0
  let gU1 := evalU1N b c d u1BkA
  let multinom :=
    if Nat.beq a b then
      if Nat.beq b c then (if Nat.beq c d then 1 else 4)
      else (if Nat.beq c d then 6 else 12)
    else
      if Nat.beq b c then (if Nat.beq c d then 4 else 12)
      else (if Nat.beq c d then 12 else 24)
  let gPos := Nat.add (Nat.add (Nat.add (Nat.add g1 g2) g3) gDiag) gU1
  match getPairRow lc (Nat.sub d c) with
  | (scd, lcd) =>
    let m1 := if Nat.beq a d then 1 else 2
    let qp1 := Nat.mul m1 (Nat.add (dotNatAux lab lcd 0) RH2)
    let qn1 := Nat.mul m1 (Nat.mul H (Nat.add sab scd))
    if Nat.beq b c then
      if Nat.beq a b || Nat.beq c d then
        Nat.ble (Nat.add (Nat.mul 10000 qp1) (Nat.mul S2 (Nat.mul 784 multinom)))
                (Nat.add (Nat.mul 10000 qn1) (Nat.mul S2 gPos))
      else
        match getPairRow la (Nat.sub d a) with
        | (sad, lad) =>
          let qp3 := Nat.add qp1 (Nat.mul 2 (Nat.add (dotNatAux lad lbc 0) RH2))
          let qn3 := Nat.add qn1 (Nat.mul 2 (Nat.mul H (Nat.add sad sbc)))
          Nat.ble (Nat.add (Nat.mul 10000 qp3) (Nat.mul S2 (Nat.mul 784 multinom)))
                  (Nat.add (Nat.mul 10000 qn3) (Nat.mul S2 gPos))
    else
      match getPairRow lb (Nat.sub d b) with
      | (sbd, lbd) =>
        let m2 := if Nat.beq a b && Nat.beq c d then 1 else 2
        let qp2 := Nat.add qp1 (Nat.mul m2 (Nat.add (dotNatAux lac lbd 0) RH2))
        let qn2 := Nat.add qn1 (Nat.mul m2 (Nat.mul H (Nat.add sac sbd)))
        if Nat.beq a b || Nat.beq c d then
          Nat.ble (Nat.add (Nat.mul 10000 qp2) (Nat.mul S2 (Nat.mul 784 multinom)))
                  (Nat.add (Nat.mul 10000 qn2) (Nat.mul S2 gPos))
        else
          match getPairRow la (Nat.sub d a) with
          | (sad, lad) =>
            let qp3 := Nat.add qp2 (Nat.mul 2 (Nat.add (dotNatAux lad lbc 0) RH2))
            let qn3 := Nat.add qn2 (Nat.mul 2 (Nat.mul H (Nat.add sad sbc)))
            Nat.ble (Nat.add (Nat.mul 10000 qp3) (Nat.mul S2 (Nat.mul 784 multinom)))
                    (Nat.add (Nat.mul 10000 qn3) (Nat.mul S2 gPos))
private def s105Hoist (shTbl : List (List Nat)) (wK bK : List Nat)
    (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (S2 H RH2 : Nat) (L : List (List (Nat × List Nat))) (aLo aLen : Nat) : Bool :=
  allRangeBool aLen aLo fun a =>
    forceList (getDList u1Bks a) fun bkA =>
    forceList (getDList shTbl a) fun shA =>
    forceList (getDList L a) fun la =>
    allRangeBool (Nat.sub 15 a) a fun b =>
      forceList (getDList shTbl b) fun shB =>
      forceList (getDList L b) fun lb =>
      match getPairRow la (Nat.sub b a) with
      | (sab, lab) =>
        allRangeBool (Nat.sub 15 b) b fun c =>
          forceList (getDList shTbl c) fun shC =>
          forceList (getDList L c) fun lc =>
          match getPairRow lb (Nat.sub c b), getPairRow la (Nat.sub c a) with
          | (sbc, lbc), (sac, lac) =>
            allRangeBool (Nat.sub 15 c) c fun d =>
              sos105D shA shB shC wK bK bkA la lb lc S2 H RH2 a b c sab lab sbc lbc sac lac d
private lemma autocorr_and_Bval_on_pts15 (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 15)
    (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0)
    (k : Nat) (hk : k < 12) :
    (autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) =
      ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
        if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
          ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2 * ‖ψ (f2OfNat (getDNat pts j))‖ ^ 2 else 0) ∧
    (Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
      ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
        if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
          (‖ψ (f2OfNat (getDNat pts i))‖ ^ 2) ^ 2 * (‖ψ (f2OfNat (getDNat pts j))‖ ^ 2) ^ 2 else 0) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let u := f2OfNat (getDNat halfShiftsNat k)
  have hu_ne : u ≠ 0 := (by decide : ∀ c : Fin 12, f2OfNat (getDNat halfShiftsNat c.val) ≠ 0) ⟨k, hk⟩
  have h2u_ne : u ≠ -u :=
    (by decide : ∀ c : Fin 12, f2OfNat (getDNat halfShiftsNat c.val) ≠ -(f2OfNat (getDNat halfShiftsNat c.val))) ⟨k, hk⟩
  have hgen : ∀ (f : F2 -> ℝ), (∀ x : F2, x ∉ setOfPts pts -> f x = 0) →
      (∑ x : F2, f (x + u) * f x) =
        ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
            f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
    intro f hf
    let E := setOfPts pts
    have h1 : (∑ x : F2, f (x + u) * f x) = ∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0 := by
      have hsub : ∑ x : F2, f (x + u) * f x = ∑ x ∈ E, f (x + u) * f x := by
        symm; exact Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hf x hx]
      rw [hsub]; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxu : x + u ∈ E
      . rw [Finset.sum_eq_single (x + u)]
        . simp
        . intro y _ hy; rw [if_neg hy]
        . intro hn; exact absurd hxu hn
      . rw [hf _ hxu, zero_mul]; symm
        exact Finset.sum_eq_zero fun y hy => by rw [if_neg (fun heq => hxu (by rw [← heq]; exact hy))]
    have h2 : 2 * (∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0) =
        ∑ x ∈ E, ∑ y ∈ E, if y = x + u \/ x = y + u then f x * f y else 0 := by
      have hswap : (∑ x ∈ E, ∑ y ∈ E, if x = y + u then f x * f y else 0) =
          ∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0 := by rw [Finset.sum_comm]
      have hcomm : (∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0) =
          ∑ x ∈ E, ∑ y ∈ E, if y = x + u then f x * f y else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      have hdisj : ∀ x y : F2, (if y = x + u \/ x = y + u then f x * f y else 0) =
          (if y = x + u then f x * f y else 0) + (if x = y + u then f x * f y else 0) := by
        intro x y
        by_cases h1' : y = x + u <;> by_cases h2' : x = y + u
        . exfalso; apply h2u_ne
          have : u + u = 0 := by have := congrArg (· - x) h2'; rw [h1'] at this; simpa [add_assoc] using this.symm
          exact eq_neg_of_add_eq_zero_left this
        . rw [if_pos (Or.inl h1'), if_pos h1', if_neg h2', add_zero]
        . rw [if_pos (Or.inr h2'), if_neg h1', if_pos h2', zero_add]
        . simp only [h1', h2', or_self, ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hdisj x y]
      simp_rw [Finset.sum_add_distrib, hswap, hcomm]; ring
    have h3 : (∑ x ∈ E, ∑ y ∈ E, if y = x + u \/ x = y + u then f x * f y else 0) =
        2 * ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
            f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
      dsimp only [E]; rw [sum_setOfPts pts hnd hlt]; simp_rw [sum_setOfPts pts hnd hlt, hlen]
      have hiff : ∀ i ∈ Finset.range 15, ∀ j ∈ Finset.range 15,
          (if f2OfNat (getDNat pts j) = f2OfNat (getDNat pts i) + u ∨
              f2OfNat (getDNat pts i) = f2OfNat (getDNat pts j) + u
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) =
          (if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) +
          (if j < i /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) := by
        intro i hi j hj
        have hi15 := Finset.mem_range.mp hi; have hj15 := Finset.mem_range.mp hj
        have hli : getDNat pts i < 25 := hlt _ (getDNat_mem pts i (by omega))
        have hlj : getDNat pts j < 25 := hlt _ (getDNat_mem pts j (by omega))
        by_cases hij : i = j
        . subst hij
          have hno : ¬(f2OfNat (getDNat pts i) = f2OfNat (getDNat pts i) + u) := fun h =>
            hu_ne (by have := congrArg (· - f2OfNat (getDNat pts i)) h; simpa using this.symm)
          simp [hno]
        . have hneF : f2OfNat (getDNat pts i) ≠ f2OfNat (getDNat pts j) := fun heq => by
            have := congrArg natOfF2 heq
            rw [natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj, getDNat_eq_getElem pts i (by omega),
              getDNat_eq_getElem pts j (by omega)] at this
            exact hij ((List.Nodup.getElem_inj_iff hnd).mp this)
          have hsp := hshiftOfDiff_spec (f2OfNat (getDNat pts i)) (f2OfNat (getDNat pts j)) hneF k hk
          rw [natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj] at hsp
          rcases lt_trichotomy i j with hlt' | rfl | hgt'
          . rw [if_neg (by omega : ¬(j < i /\ _)), add_zero]
            by_cases hsh : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
            . rw [if_pos (hsp.mp hsh), if_pos ⟨hlt', hsh⟩]
            . rw [if_neg (fun hc => hsh (hsp.mpr hc)), if_neg (fun hc => hsh hc.2)]
          . exact absurd rfl hij
          . rw [if_neg (by omega : ¬(i < j /\ _)), zero_add]
            by_cases hsh : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
            . rw [if_pos (hsp.mp hsh), if_pos ⟨hgt', hsh⟩]
            . rw [if_neg (fun hc => hsh (hsp.mpr hc)), if_neg (fun hc => hsh hc.2)]
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hiff i hi j hj]
      simp_rw [Finset.sum_add_distrib]
      have hsw2 : (∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if j < i /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
          then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) =
          ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
          then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        have hli : getDNat pts i < 25 := hlt _ (getDNat_mem pts i (by have := Finset.mem_range.mp hi; omega))
        have hlj : getDNat pts j < 25 := hlt _ (getDNat_mem pts j (by have := Finset.mem_range.mp hj; omega))
        rw [hshiftOfDiff_symm _ _ hlj hli]; split_ifs <;> ring
      rw [hsw2]; ring
    linarith
  refine ⟨?_, ?_⟩
  . exact hgen (fun x => ‖ψ x‖ ^ 2) fun x hx => by simp [hsupp x hx]
  . have hB : Bval (gShift ψ u) = ∑ x : F2, (‖ψ (x + u)‖ ^ 2) ^ 2 * (‖ψ x‖ ^ 2) ^ 2 := by
      unfold Bval gShift; refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]; ring
    rw [hB]; exact hgen (fun x => (‖ψ x‖ ^ 2) ^ 2) fun x hx => by simp [hsupp x hx]
private lemma pow4_sum_eq_quadsSet15 (p : Nat -> ℝ) :
    (∑ i ∈ Finset.range 15, p i) ^ 4 =
    ∑ t ∈ quadsSet15,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      ((if Nat.beq a b then
          if Nat.beq b c then (if Nat.beq c d then 1 else 4)
          else (if Nat.beq c d then 6 else 12)
        else
          if Nat.beq b c then (if Nat.beq c d then 4 else 12)
          else (if Nat.beq c d then 12 else 24) : Nat) : ℝ) * (p a * p b * p c * p d) := by
  have hsq : (∑ i ∈ Finset.range 15, p i) ^ 2 =
      ∑ u ∈ (pairsList 15).toFinset, (if u.1 = u.2 then (1 : ℝ) else 2) * (p u.1 * p u.2) := by
    have hset : (pairsList 15).toFinset = (Finset.range 15 ×ˢ Finset.range 15).filter fun u : Nat × Nat => u.1 <= u.2 := by
      ext u; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    rw [hset, Finset.sum_filter, Finset.sum_product, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hsp : ∀ i ∈ Finset.range 15, ∀ j ∈ Finset.range 15,
        p i * p j = (if i = j then p i * p j else 0) + (if i < j then p i * p j else 0) + (if j < i then p i * p j else 0) := by
      intro i _ j _; rcases lt_trichotomy i j with h | rfl | h
      . simp [h, ne_of_lt h, not_lt_of_gt h]
      . simp
      . simp [h, ne_of_gt h, not_lt_of_gt h]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj]; simp_rw [Finset.sum_add_distrib]
    have hsw : (∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15, if j < i then p i * p j else 0) =
        ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15, if i < j then p i * p j else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    . simp [le_of_lt h, ne_of_lt h, h]; ring
    . simp
    . simp [not_le_of_gt h, ne_of_gt h, not_lt_of_gt h]
  have h4 : (∑ i ∈ Finset.range 15, p i) ^ 4 = ((∑ i ∈ Finset.range 15, p i) ^ 2) ^ 2 := by ring
  rw [h4, hsq, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [sum_m2_pair_regroup_gen 15 (fun u v => ((if u.1 = u.2 then (1 : ℝ) else 2) * (p u.1 * p u.2)) *
      ((if v.1 = v.2 then (1 : ℝ) else 2) * (p v.1 * p v.2))) (fun u v => by ring)]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet15_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, _⟩
  let w : (Nat × Nat) × (Nat × Nat) -> Int := fun P =>
    (if P.1 = P.2 then 1 else 2) * (if P.1.1 = P.1.2 then 1 else 2) * (if P.2.1 = P.2.2 then 1 else 2)
  have hw_term : ∀ u0 u1 v0 v1,
      let P := normP u0 u1 v0 v1
      (if P.1 = P.2 then (1 : ℝ) else 2) * (((if P.1.1 = P.1.2 then (1 : ℝ) else 2) * (p P.1.1 * p P.1.2)) *
        ((if P.2.1 = P.2.2 then (1 : ℝ) else 2) * (p P.2.1 * p P.2.2))) =
      (w P : ℝ) * (p u0 * p u1 * p v0 * p v1) := fun u0 u1 v0 v1 => by
    dsimp only [w]; rw [← normP_prod4 p u0 u1 v0 v1]; split_ifs <;> push_cast <;> ring
  have hmc := multinom_coeff_eq a b c d hab hbc hcd
  have hc_real : ((w (normP a b c d) +
      (if normP a c b d = normP a b c d then 0 else w (normP a c b d)) +
      (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0 else w (normP a d b c)) : Int) : ℝ) =
      ((if Nat.beq a b then if Nat.beq b c then if Nat.beq c d then 1 else 4 else if Nat.beq c d then 6 else 12
        else if Nat.beq b c then if Nat.beq c d then 4 else 12 else if Nat.beq c d then 12 else 24 : Nat) : ℝ) := by
    rw [hmc]
    by_cases e1 : a = b <;> by_cases e2 : b = c <;> by_cases e3 : c = d <;> simp [e1, e2, e3]
  dsimp only; rw [← hc_real, hw_term a b c d]
  by_cases h21 : normP a c b d = normP a b c d <;> by_cases h31 : normP a d b c = normP a b c d <;>
    by_cases h32 : normP a d b c = normP a c b d
  . simp [h21, h31]
  . exact absurd (h31.trans h21.symm) h32
  . exact absurd (h32.trans h21) h31
  . rw [hw_term a d b c]; simp only [h21, h31, or_self, ↓reduceIte, add_zero]; push_cast; ring
  . exact absurd (h32.symm.trans h31) h21
  . rw [hw_term a c b d]; simp only [h21, h31, true_or, ↓reduceIte, add_zero]; push_cast; ring
  . rw [hw_term a c b d]; simp only [h21, h32, or_true, ↓reduceIte, add_zero]; push_cast; ring
  . rw [hw_term a c b d, hw_term a d b c]; simp only [h21, h31, h32, or_self, ↓reduceIte]; push_cast; ring
private lemma ordered_pairings_sum {α : Type} [AddCommMonoid α]
    (F : (Nat × Nat) -> (Nat × Nat) -> α)
    (a b c d : Nat) (hab : a <= b) (hbc : b <= c) (hcd : c <= d) :
    (if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
      else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) +
    (if normP a c b d = normP a b c d then 0
      else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
      else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) +
    (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0
      else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
      else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) =
    (if a = d then F (a, b) (c, d) else F (a, b) (c, d) + F (a, b) (c, d)) +
      (if b = c then 0 else if a = b /\ c = d then F (a, c) (b, d) else F (a, c) (b, d) + F (a, c) (b, d)) +
      (if a = b \/ c = d then 0 else F (a, d) (b, c) + F (a, d) (b, c)) := by
  have hp1 : normP a b c d = ((a, b), (c, d)) := by
    unfold normP; rw [if_pos (by simp; omega)]
  have hp2 : normP a c b d = ((a, c), (b, d)) := by
    unfold normP; rw [if_pos (by simp; omega)]
  have h1_diag : ((a, b) = (c, d)) ↔ a = d := by simp; omega
  have h21_iff : normP a c b d = normP a b c d ↔ b = c := by rw [hp1, hp2]; simp; omega
  have h2_diag : ((a, c) = (b, d)) ↔ a = b /\ c = d := by simp
  have h3_dup : (normP a d b c = normP a b c d \/ normP a d b c = normP a c b d) ↔ a = b \/ c = d := by
    rw [normP_eq_iff, normP_eq_iff]; omega
  have ht1_eq : (if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
      else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) =
      (if a = d then F (a, b) (c, d) else F (a, b) (c, d) + F (a, b) (c, d)) := by
    rw [hp1]; simp only [h1_diag]
  have ht2_eq : (if normP a c b d = normP a b c d then 0
      else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
      else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) =
      (if b = c then 0 else if a = b /\ c = d then F (a, c) (b, d) else F (a, c) (b, d) + F (a, c) (b, d)) := by
    by_cases h : b = c
    . rw [if_pos (h21_iff.mpr h), if_pos h]
    . rw [if_neg (fun hc => h (h21_iff.mp hc)), if_neg h, hp2]; simp only [h2_diag]
  have ht3_eq : (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0
      else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
      else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) =
      (if a = b \/ c = d then 0 else F (a, d) (b, c) + F (a, d) (b, c)) := by
    by_cases h : a = b \/ c = d
    . rw [if_pos (h3_dup.mpr h), if_pos h]
    . have hab' : a < b := by omega
      have hp3 : normP a d b c = ((a, d), (b, c)) := by unfold normP; rw [if_pos (by simp; omega)]
      have hne3 : (a, d) ≠ (b, c) := by intro heq; have := (Prod.mk.inj heq).1; omega
      rw [if_neg (fun hc => h (h3_dup.mp hc)), if_neg h, hp3, if_neg hne3]
  rw [ht1_eq, ht2_eq, ht3_eq]
private lemma sos105_Ak2_reg (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 15)
    (wK : List Nat) (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0) :
    let shTbl := mkShTbl pts
    let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    (∑ k ∈ Finset.range 12, (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) =
    ∑ t ∈ quadsSet15,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let shA := getDList shTbl a; let shB := getDList shTbl b; let shC := getDList shTbl c
      let g1 := pairGRow shA shC wK (if Nat.beq a d then 1 else 2) a b c d
      let g2 := if Nat.beq b c then 0 else pairGRow shA shB wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d
      let g3 := if Nat.beq a b || Nat.beq c d then 0 else pairGRow shA shB wK 2 a d b c
      ((Nat.add (Nat.add g1 g2) g3 : Nat) : ℝ) * (p a * p b * p c * p d) := by
  intro shTbl p
  let P15 := (pairsList 15).toFinset
  have hP15 : P15 = (Finset.range 15 ×ˢ Finset.range 15).filter fun u : Nat × Nat => u.1 <= u.2 := by
    ext u; simp only [P15, List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hsh_get : ∀ i j, getDNat (getDList shTbl i) j = (shTbl.getD i []).getD j 0 := fun i j => by
    rw [getDList_eq_getD, getDNat_eq_getD]
  have hAk_P15 : ∀ k < 12, autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) =
      ∑ u ∈ P15, if u.1 ≠ u.2 /\ (shTbl.getD u.1 []).getD u.2 0 = k then p u.1 * p u.2 else 0 := by
    intro k hk
    rw [(autocorr_and_Bval_on_pts15 pts hvalid hlen ψ hsupp k hk).1, hP15, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi15 := Finset.mem_range.mp hi; have hj15 := Finset.mem_range.mp hj
    dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    . by_cases h4 : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
      . simp [hlt, le_of_lt hlt, ne_of_lt hlt, h4, p]
      . simp [hlt, le_of_lt hlt, ne_of_lt hlt, h4]
    . simp
    . simp [not_lt_of_gt hgt, not_le_of_gt hgt]
  have hstep : ∀ k ∈ Finset.range 12,
      (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 =
      ∑ u ∈ P15, ∑ v ∈ P15,
        if u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = k /\ (shTbl.getD v.1 []).getD v.2 0 = k
        then (getDNat wK k : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) else 0 := by
    intro k hk
    rw [hAk_P15 k (Finset.mem_range.mp hk), sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : u.1 ≠ u.2 /\ (shTbl.getD u.1 []).getD u.2 0 = k <;>
      by_cases hv : v.1 ≠ v.2 /\ (shTbl.getD v.1 []).getD v.2 0 = k
    . rw [if_pos hu, if_pos hv, if_pos ⟨hu.1, hv.1, hu.2, hv.2⟩]; ring
    . rw [if_pos hu, if_neg hv, mul_zero, mul_zero, if_neg (fun hc => hv ⟨hc.2.1, hc.2.2.2⟩)]
    . rw [if_neg hu, zero_mul, mul_zero, if_neg (fun hc => hu ⟨hc.1, hc.2.2.1⟩)]
    . rw [if_neg hu, zero_mul, mul_zero, if_neg (fun hc => hu ⟨hc.1, hc.2.2.1⟩)]
  have hAk2_sum :
      (∑ k ∈ Finset.range 12, (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) =
      ∑ u ∈ P15, ∑ v ∈ P15,
        (if u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
         then (getDNat wK ((shTbl.getD u.1 []).getD u.2 0) : ℝ) else 0) * (p u.1 * p u.2 * p v.1 * p v.2) := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hu15 : u.1 < 15 /\ u.2 < 15 := by simp only [P15, List.mem_toFinset, mem_pairsList_iff] at hu; omega
    have hsh_lt : (shTbl.getD u.1 []).getD u.2 0 < 12 := by
      dsimp only [shTbl]; rw [getSh_mkShTbl pts u.1 u.2 (by omega) (by omega)]; exact hshiftOfDiff_lt _
    rw [Finset.sum_eq_single ((shTbl.getD u.1 []).getD u.2 0)]
    . by_cases hc : u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
      . rw [if_pos ⟨hc.1, hc.2.1, rfl, hc.2.2.symm⟩, if_pos hc]
      . rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1.trans h.2.2.2.symm⟩), if_neg hc, zero_mul]
    . intro k _ hkne; rw [if_neg (fun h => hkne h.2.2.1.symm)]
    . intro hn; exact absurd (Finset.mem_range.mpr hsh_lt) hn
  rw [hAk2_sum, sum_m2_pair_regroup_gen 15 _ (fun u v => by
    by_cases h1 : u.1 = u.2 <;> by_cases h2 : v.1 = v.2 <;>
      by_cases h3 : (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
    . simp [h1, h2]
    . simp [h1, h2]
    . simp [h1, h2]
    . simp [h1, h2]
    . simp [h1, h2]
    . simp [h1, h2]
    . rw [h3]; simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; ring
    . rw [if_neg (fun hc => h3 hc.2.2), if_neg (fun hc => h3 hc.2.2.symm)]; ring)]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet15_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, _⟩
  let F : (Nat × Nat) -> (Nat × Nat) -> Nat := fun u v =>
    if u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
    then getDNat wK ((shTbl.getD u.1 []).getD u.2 0) else 0
  have hord := ordered_pairings_sum F a b c d hab hbc hcd
  have hpair_eq : ∀ mult x0 x1 y0 y1,
      pairGRow (getDList shTbl x0) (getDList shTbl y0) wK mult x0 x1 y0 y1 = mult * F (x0, x1) (y0, y1) := by
    intro mult x0 x1 y0 y1; unfold pairGRow; dsimp only [F]; rw [hsh_get, hsh_get]
    simp only [natBeq_eq_beq, beq_iff_eq, Nat.mul_eq]
    by_cases e1 : x0 = x1 <;> by_cases e2 : y0 = y1 <;>
      by_cases e3 : (shTbl.getD x0 []).getD x1 0 = (shTbl.getD y0 []).getD y1 0 <;> simp [e1, e2, e3]
  have hcoef : ∀ P : (Nat × Nat) × (Nat × Nat),
      (if P.1 = P.2 then (1 : ℝ) else 2) *
        ((if P.1.1 ≠ P.1.2 /\ P.2.1 ≠ P.2.2 /\ (shTbl.getD P.1.1 []).getD P.1.2 0 = (shTbl.getD P.2.1 []).getD P.2.2 0
          then (getDNat wK ((shTbl.getD P.1.1 []).getD P.1.2 0) : ℝ) else 0) *
          (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2)) =
      ((if P.1 = P.2 then F P.1 P.2 else F P.1 P.2 + F P.1 P.2 : Nat) : ℝ) *
        (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2) := by
    intro ⟨u, v⟩; dsimp only [F]
    by_cases h1 : u = v <;> by_cases h2 : u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
    . rw [if_pos h2, if_pos h2]; simp only [h1, ↓reduceIte]; ring
    . rw [if_neg h2, if_neg h2]; simp only [h1, ↓reduceIte, add_zero, zero_mul, mul_zero, Nat.cast_zero]
    . rw [if_pos h2, if_pos h2]; simp only [h1, ↓reduceIte]; push_cast; ring
    . rw [if_neg h2, if_neg h2]; simp only [h1, ↓reduceIte, add_zero, zero_mul, mul_zero, Nat.cast_zero]
  dsimp only at hord ⊢
  rw [hcoef (normP a b c d), normP_prod4 p a b c d]
  have hrhs :
      ((if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
         else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) +
        (if normP a c b d = normP a b c d then 0
         else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
         else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) +
        (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0
         else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
         else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) : Nat) =
      Nat.add (Nat.add (pairGRow (getDList shTbl a) (getDList shTbl c) wK (if Nat.beq a d then 1 else 2) a b c d)
        (if Nat.beq b c then 0 else pairGRow (getDList shTbl a) (getDList shTbl b) wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d))
        (if Nat.beq a b || Nat.beq c d then 0 else pairGRow (getDList shTbl a) (getDList shTbl b) wK 2 a d b c) := by
    rw [hord, hpair_eq, hpair_eq, hpair_eq]
    simp only [Nat.add_eq, natBeq_eq_beq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    split_ifs <;> omega
  rw [← hrhs]
  by_cases h21 : normP a c b d = normP a b c d <;> by_cases h3 : normP a d b c = normP a b c d \/ normP a d b c = normP a c b d
  . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]
  . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
  . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a c b d), normP_prod4 p a c b d]; push_cast; ring
  . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte]; rw [hcoef (normP a c b d), normP_prod4 p a c b d, hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
private lemma sos105_Diag_reg (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 15)
    (bK : List Nat) (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0) :
    let shTbl := mkShTbl pts
    let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    10000 * P4 ψ + ∑ k ∈ Finset.range 12, (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
    ∑ t ∈ quadsSet15,
      ((if Nat.beq t.1 t.2.2.2 then 10000
        else if Nat.beq t.1 t.2.1 && Nat.beq t.2.2.1 t.2.2.2 then getDNat bK (getDNat (getDList shTbl t.1) t.2.2.1)
        else 0 : Nat) : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  intro shTbl p
  have hP4_q : 10000 * P4 ψ =
      ∑ t ∈ quadsSet15, (if t.1 = t.2.1 /\ t.2.1 = t.2.2.1 /\ t.2.2.1 = t.2.2.2 then (10000 : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) else 0) := by
    have hsub : ∑ x ∈ setOfPts pts, (‖ψ x‖ ^ 2) ^ 4 = P4 ψ :=
      Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, hlen, Finset.mul_sum]; symm; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => t.1) (fun t ht => ?_) (fun t1 ht1 t2 ht2 h => ?_)
      (fun i hi => ⟨(i, i, i, i), ?_, rfl⟩) (fun t ht => ?_)
    . simp only [Finset.mem_filter, mem_quadsSet15_iff, Finset.mem_range] at ht ⊢; omega
    . simp only [Finset.mem_filter] at ht1 ht2
      rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩; dsimp only at h ht1 ht2; subst h; simp_all
    . simp only [Finset.mem_range] at hi; simp only [Finset.mem_filter, mem_quadsSet15_iff]
      exact ⟨⟨le_refl i, le_refl i, le_refl i, hi⟩, trivial, trivial, trivial⟩
    . simp only [Finset.mem_filter] at ht; rcases ht.2 with ⟨e1, e2, e3⟩; rw [← e3, ← e2, ← e1]; dsimp only [p]; ring
  have hBk_q : ∑ k ∈ Finset.range 12, (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
      ∑ t ∈ quadsSet15,
        if t.1 = t.2.1 /\ t.2.1 < t.2.2.1 /\ t.2.2.1 = t.2.2.2 then
          (getDNat bK ((shTbl.getD t.1 []).getD t.2.2.1 0) : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) else 0 := by
    have h1 : (∑ k ∈ Finset.range 12, (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) =
        ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if i < j then (getDNat bK ((shTbl.getD i []).getD j 0) : ℝ) * (p i ^ 2 * p j ^ 2) else 0 := by
      have hk_e : ∀ k ∈ Finset.range 12,
          (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
          ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
            if i < j /\ (shTbl.getD i []).getD j 0 = k then (getDNat bK k : ℝ) * (p i ^ 2 * p j ^ 2) else 0 := by
        intro k hk
        rw [(autocorr_and_Bval_on_pts15 pts hvalid hlen ψ hsupp k (Finset.mem_range.mp hk)).2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hi15 := Finset.mem_range.mp hi; have hj15 := Finset.mem_range.mp hj
        dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hk_e, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hi15 := Finset.mem_range.mp hi; have hj15 := Finset.mem_range.mp hj
      have hsh_lt : (shTbl.getD i []).getD j 0 < 12 := by
        dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]; exact hshiftOfDiff_lt _
      rw [Finset.sum_eq_single ((shTbl.getD i []).getD j 0)]
      . by_cases hij : i < j <;> simp [hij]
      . intro k _ hkne; rw [if_neg (fun h => hkne h.2.symm)]
      . intro hn; exact absurd (Finset.mem_range.mpr hsh_lt) hn
    rw [h1, ← Finset.sum_product', ← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => (t.1, t.2.2.1)) (fun t ht => ?_) (fun t1 ht1 t2 ht2 h => ?_)
      (fun ij hij => ⟨(ij.1, ij.1, ij.2, ij.2), ?_, rfl⟩) (fun t ht => ?_)
    . simp only [Finset.mem_filter, mem_quadsSet15_iff, Finset.mem_product, Finset.mem_range] at ht ⊢; omega
    . simp only [Finset.mem_filter] at ht1 ht2
      rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp_all
    . simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
      rw [mem_quadsSet15_iff]; exact ⟨⟨le_refl ij.1, le_of_lt hij.2, le_refl ij.2, hij.1.2⟩, trivial, hij.2, trivial⟩
    . simp only [Finset.mem_filter] at ht; rcases ht.2 with ⟨e1, _, e3⟩; rw [← e1, ← e3]; ring
  rw [hP4_q, hBk_q, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet15_iff] at ht; dsimp only at ht ⊢
  simp only [getDList_eq_getD, getDNat_eq_getD, natBeq_eq_beq, Bool.and_eq_true, beq_iff_eq]
  split_ifs <;> first | omega | ring
private def signedDot (L : List (List (Nat × List Nat))) (R H x0 x1 y0 y1 : Nat) : Int :=
  let rx := getPairRow (getDList L x0) (x1 - x0)
  let ry := getPairRow (getDList L y0) (y1 - y0)
  ∑ r ∈ Finset.range R, (((rx.2.getD r 0 : Int) - (H : Int)) * ((ry.2.getD r 0 : Int) - (H : Int)))
private lemma signedDot_comm (L : List (List (Nat × List Nat))) (R H x0 x1 y0 y1 : Nat) :
    signedDot L R H x0 x1 y0 y1 = signedDot L R H y0 y1 x0 x1 := by
  unfold signedDot; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
private lemma sos105_Q_nonneg_and_reg (L : List (List (Nat × List Nat))) (R H : Nat) (p : Nat -> ℝ) :
    0 <= ∑ t ∈ quadsSet15,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
      let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
      let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
      ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d) := by
  let P15 := (pairsList 15).toFinset
  have hQ_nn : 0 <= ∑ u ∈ P15, ∑ v ∈ P15,
      ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) := by
    have hgram :
        (∑ u ∈ P15, ∑ v ∈ P15,
          ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2)) =
        ∑ r ∈ Finset.range R,
          (∑ u ∈ P15, ((((getPairRow (getDList L u.1) (u.2 - u.1)).2.getD r 0 : Int) - (H : Int) : Int) : ℝ) * (p u.1 * p u.2)) ^ 2 := by
      have hdot : ∀ u ∈ P15, ∀ v ∈ P15,
          ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) =
          ∑ r ∈ Finset.range R,
            (((((getPairRow (getDList L u.1) (u.2 - u.1)).2.getD r 0 : Int) - (H : Int) : Int) : ℝ) * (p u.1 * p u.2)) *
            (((((getPairRow (getDList L v.1) (v.2 - v.1)).2.getD r 0 : Int) - (H : Int) : Int) : ℝ) * (p v.1 * p v.2)) := by
        intro u _ v _; unfold signedDot; rw [Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by push_cast; ring
      rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hdot u hu v hv]
      calc _ = ∑ u ∈ P15, ∑ r ∈ Finset.range R, ∑ v ∈ P15, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range R, ∑ u ∈ P15, ∑ v ∈ P15, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun r _ => by
            rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    rw [hgram]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ_reg :
      (∑ u ∈ P15, ∑ v ∈ P15,
        ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2)) =
      ∑ t ∈ quadsSet15,
        let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
        let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
        let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
        let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
        ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d) := by
    rw [sum_m2_pair_regroup_gen 15 _ (fun u v => by rw [signedDot_comm]; ring)]
    refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
    rw [mem_quadsSet15_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, _⟩
    let F : (Nat × Nat) -> (Nat × Nat) -> Int := fun u v => signedDot L R H u.1 u.2 v.1 v.2
    have hord := ordered_pairings_sum F a b c d hab hbc hcd
    have hcoef : ∀ P : (Nat × Nat) × (Nat × Nat),
        (if P.1 = P.2 then (1 : ℝ) else 2) * (((F P.1 P.2 : Int) : ℝ) * (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2)) =
        ((if P.1 = P.2 then F P.1 P.2 else F P.1 P.2 + F P.1 P.2 : Int) : ℝ) * (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2) := by
      intro ⟨u, v⟩; by_cases h1 : u = v <;> (simp [h1]; try ring)
    dsimp only at hord ⊢
    change (if (normP a b c d).1 = (normP a b c d).2 then (1 : ℝ) else 2) * (((F (normP a b c d).1 (normP a b c d).2 : Int) : ℝ) * (p (normP a b c d).1.1 * p (normP a b c d).1.2 * p (normP a b c d).2.1 * p (normP a b c d).2.2)) +
      (if normP a c b d = normP a b c d then 0 else (if (normP a c b d).1 = (normP a c b d).2 then (1 : ℝ) else 2) * (((F (normP a c b d).1 (normP a c b d).2 : Int) : ℝ) * (p (normP a c b d).1.1 * p (normP a c b d).1.2 * p (normP a c b d).2.1 * p (normP a c b d).2.2))) +
      (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0 else (if (normP a d b c).1 = (normP a d b c).2 then (1 : ℝ) else 2) * (((F (normP a d b c).1 (normP a d b c).2 : Int) : ℝ) * (p (normP a d b c).1.1 * p (normP a d b c).1.2 * p (normP a d b c).2.1 * p (normP a d b c).2.2))) = _
    rw [hcoef (normP a b c d), normP_prod4 p a b c d]
    have hrhs :
        ((if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
           else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) +
          (if normP a c b d = normP a b c d then 0
           else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
           else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) +
          (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0
           else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
           else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) : Int) =
        ((if a = d then 1 else 2) * signedDot L R H a b c d +
          (if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d) +
          (if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c)) := by
      rw [hord]
      by_cases ead : a = d <;> by_cases ebc : b = c <;> by_cases eab : a = b <;> by_cases ecd : c = d <;>
        simp [ead, ebc, eab, ecd, F] <;> omega
    rw [← hrhs]
    by_cases h21 : normP a c b d = normP a b c d <;> by_cases h3 : normP a d b c = normP a b c d \/ normP a d b c = normP a c b d
    . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]
    . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
    . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a c b d), normP_prod4 p a c b d]; push_cast; ring
    . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte]; rw [hcoef (normP a c b d), normP_prod4 p a c b d, hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
  rwa [← hQ_reg]
private lemma sos105D_spec (shTbl : List (List Nat)) (wK bK : List Nat)
    (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (L : List (List (Nat × List Nat))) (S2 H R a b c d : Nat)
    (hab : a <= b) (hbc : b <= c) (hcd : c <= d) (hd15 : d < 15)
    (hL : ∀ x0 < 15, ∀ x1, x0 <= x1 -> x1 < 15 →
      (getPairRow (getDList L x0) (x1 - x0)).2.length = R ∧
      (getPairRow (getDList L x0) (x1 - x0)).1 = (getPairRow (getDList L x0) (x1 - x0)).2.sum)
    (hchk :
      let la := getDList L a; let lb := getDList L b; let lc := getDList L c
      let pab := getPairRow la (b - a); let pbc := getPairRow lb (c - b); let pac := getPairRow la (c - a)
      sos105D (getDList shTbl a) (getDList shTbl b) (getDList shTbl c) wK bK (getDList u1Bks a)
        la lb lc S2 H (R * (H * H)) a b c pab.1 pab.2 pbc.1 pbc.2 pac.1 pac.2 d = true) :
    let shA := getDList shTbl a; let shB := getDList shTbl b; let shC := getDList shTbl c
    let g1 := pairGRow shA shC wK (if Nat.beq a d then 1 else 2) a b c d
    let g2 := if Nat.beq b c then 0 else pairGRow shA shB wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d
    let g3 := if Nat.beq a b || Nat.beq c d then 0 else pairGRow shA shB wK 2 a d b c
    let gDiag := if Nat.beq a d then 10000 else if Nat.beq a b && Nat.beq c d then getDNat bK (getDNat shA c) else 0
    let gU1 := evalU1N b c d (getDList u1Bks a)
    let multinom : Nat :=
      if Nat.beq a b then if Nat.beq b c then (if Nat.beq c d then 1 else 4) else (if Nat.beq c d then 6 else 12)
      else if Nat.beq b c then (if Nat.beq c d then 4 else 12) else (if Nat.beq c d then 12 else 24)
    let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
    let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
    let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
    10000 * (q1 + q2 + q3) <= (S2 : Int) * (((g1 + g2 + g3 + gDiag + gU1 : Nat) : Int) - 784 * (multinom : Int)) := by
  have hsd : ∀ x0 x1 y0 y1, x0 <= x1 -> x1 < 15 -> y0 <= y1 -> y1 < 15 →
      let rx := getPairRow (getDList L x0) (x1 - x0)
      let ry := getPairRow (getDList L y0) (y1 - y0)
      signedDot L R H x0 x1 y0 y1 =
        ((dotNatAux rx.2 ry.2 0 + R * (H * H) : Nat) : Int) - ((H * (rx.1 + ry.1) : Nat) : Int) := by
    intro x0 x1 y0 y1 hx1 hx2 hy1 hy2
    rcases hL x0 (by omega) x1 hx1 hx2 with ⟨hlx, hsx⟩
    rcases hL y0 (by omega) y1 hy1 hy2 with ⟨hly, hsy⟩
    unfold signedDot; dsimp only; rw [dotNat_signed _ _ R H hlx hly, hsx, hsy]
  have h1 := hsd a b c d hab (by omega) hcd hd15
  have h2 := hsd a c b d (by omega) (by omega) (by omega) hd15
  have h3 := hsd a d b c (by omega) hd15 hbc (by omega)
  dsimp only [sos105D] at hchk
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hchk
  set shA := getDList shTbl a
  set shB := getDList shTbl b
  set shC := getDList shTbl c
  set gPos : Nat :=
    pairGRow shA shC wK (if Nat.beq a d then 1 else 2) a b c d +
    (if Nat.beq b c then 0 else pairGRow shA shB wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d) +
    (if Nat.beq a b || Nat.beq c d then 0 else pairGRow shA shB wK 2 a d b c) +
    (if Nat.beq a d then 10000 else if Nat.beq a b && Nat.beq c d then getDNat bK (getDNat shA c) else 0) +
    evalU1N b c d (getDList u1Bks a)
  set multinom : Nat :=
    if Nat.beq a b then if Nat.beq b c then (if Nat.beq c d then 1 else 4) else (if Nat.beq c d then 6 else 12)
    else if Nat.beq b c then (if Nat.beq c d then 4 else 12) else (if Nat.beq c d then 12 else 24)
  change (match getPairRow (getDList L c) (d - c) with
    | (scd, lcd) =>
      let m1 := if Nat.beq a d then 1 else 2
      let qp1 := m1 * (dotNatAux (getPairRow (getDList L a) (b - a)).2 lcd 0 + R * (H * H))
      let qn1 := m1 * (H * ((getPairRow (getDList L a) (b - a)).1 + scd))
      if Nat.beq b c then
        if Nat.beq a b || Nat.beq c d then
          Nat.ble (10000 * qp1 + S2 * (784 * multinom)) (10000 * qn1 + S2 * gPos)
        else
          match getPairRow (getDList L a) (d - a) with
          | (sad, lad) =>
            Nat.ble (10000 * (qp1 + 2 * (dotNatAux lad (getPairRow (getDList L b) (c - b)).2 0 + R * (H * H))) + S2 * (784 * multinom))
                    (10000 * (qn1 + 2 * (H * (sad + (getPairRow (getDList L b) (c - b)).1))) + S2 * gPos)
      else
        match getPairRow (getDList L b) (d - b) with
        | (sbd, lbd) =>
          let m2 := if Nat.beq a b && Nat.beq c d then 1 else 2
          let qp2 := qp1 + m2 * (dotNatAux (getPairRow (getDList L a) (c - a)).2 lbd 0 + R * (H * H))
          let qn2 := qn1 + m2 * (H * ((getPairRow (getDList L a) (c - a)).1 + sbd))
          if Nat.beq a b || Nat.beq c d then
            Nat.ble (10000 * qp2 + S2 * (784 * multinom)) (10000 * qn2 + S2 * gPos)
          else
            match getPairRow (getDList L a) (d - a) with
            | (sad, lad) =>
              Nat.ble (10000 * (qp2 + 2 * (dotNatAux lad (getPairRow (getDList L b) (c - b)).2 0 + R * (H * H))) + S2 * (784 * multinom))
                      (10000 * (qn2 + 2 * (H * (sad + (getPairRow (getDList L b) (c - b)).1))) + S2 * gPos)) = true at hchk
  change 10000 * ((if a = d then 1 else 2) * signedDot L R H a b c d +
      (if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d) +
      (if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c)) ≤
    (S2 : Int) * ((gPos : Int) - 784 * (multinom : Int))
  simp only [natBeq_eq_beq] at hchk
  by_cases hbc_eq : b = c
  . have hbc_b : (b == c) = true := beq_iff_eq.mpr hbc_eq
    rw [if_pos hbc_b] at hchk
    by_cases h3_eq : a = b \/ c = d
    . have h3_b : (a == b || c == d) = true := by rcases h3_eq with h | h <;> simp [h]
      rw [if_pos h3_b] at hchk
      have hleI : ((_ : Nat) : Int) <= ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
      rw [if_pos hbc_eq, if_pos h3_eq, h1]
      by_cases ead : a = d
      . rw [if_pos (beq_iff_eq.mpr ead)] at hleI; rw [if_pos ead]; push_cast at hleI ⊢; linarith
      . rw [if_neg (by rw [beq_false_of_ne ead]; decide)] at hleI; rw [if_neg ead]; push_cast at hleI ⊢; linarith
    . have h1' : a ≠ b := fun h => h3_eq (Or.inl h)
      have h2' : c ≠ d := fun h => h3_eq (Or.inr h)
      have h3_b : (a == b || c == d) = false := by simp [beq_false_of_ne h1', beq_false_of_ne h2']
      rw [if_neg (by rw [h3_b]; decide)] at hchk
      have hleI : ((_ : Nat) : Int) <= ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
      have hne_ad : a ≠ d := by omega
      rw [if_neg (by rw [beq_false_of_ne hne_ad]; decide)] at hleI
      rw [if_pos hbc_eq, if_neg h3_eq, if_neg hne_ad, h1, h3]
      push_cast at hleI ⊢; linarith
  . have hbc_b : (b == c) = false := beq_false_of_ne hbc_eq
    rw [if_neg (by rw [hbc_b]; decide)] at hchk
    by_cases h3_eq : a = b \/ c = d
    . have h3_b : (a == b || c == d) = true := by rcases h3_eq with h | h <;> simp [h]
      rw [if_pos h3_b] at hchk
      have hleI : ((_ : Nat) : Int) <= ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
      have hne_ad : a ≠ d := by omega
      rw [if_neg (by rw [beq_false_of_ne hne_ad]; decide)] at hleI
      rw [if_neg hbc_eq, if_pos h3_eq, if_neg hne_ad, h1, h2]
      by_cases eab : a = b /\ c = d
      . have h12b : (a == b && c == d) = true := by simp [eab.1, eab.2]
        rw [if_pos h12b] at hleI; rw [if_pos eab]; push_cast at hleI ⊢; linarith
      . have h12b : (a == b && c == d) = false := by
          by_cases e1 : a = b
          . have e2 : c ≠ d := fun h => eab ⟨e1, h⟩; simp [e1, beq_false_of_ne e2]
          . simp [beq_false_of_ne e1]
        rw [if_neg (by rw [h12b]; decide)] at hleI; rw [if_neg eab]; push_cast at hleI ⊢; linarith
    . have h1' : a ≠ b := fun h => h3_eq (Or.inl h)
      have h2' : c ≠ d := fun h => h3_eq (Or.inr h)
      have h3_b : (a == b || c == d) = false := by simp [beq_false_of_ne h1', beq_false_of_ne h2']
      rw [if_neg (by rw [h3_b]; decide)] at hchk
      have hleI : ((_ : Nat) : Int) <= ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
      have hne_ad : a ≠ d := by omega
      have h12b : (a == b && c == d) = false := by simp [beq_false_of_ne h1']
      rw [if_neg (by rw [beq_false_of_ne hne_ad]; decide), if_neg (by rw [h12b]; decide)] at hleI
      rw [if_neg hbc_eq, if_neg h3_eq, if_neg hne_ad, if_neg (fun hc => h1' hc.1), h1, h2, h3]
      push_cast at hleI ⊢; linarith
private def freeMeta (pts : List Nat) (shTbl : List (List Nat)) (S R : Nat)
    (L : List (List (Nat × List Nat))) : Bool :=
  ptsValid pts && pts.length == 15 && S > 0 &&
  shTbl == mkShTbl pts &&
  L.length == 15 &&
  (List.range 15).all fun x0 =>
    let row := getDList L x0
    row.length == 15 - x0 &&
    row.all fun e => e.2.length == R && e.1 == e.2.sum
private lemma sos105_sound_free (pts : List Nat) (shTbl : List (List Nat))
    (wK bK : List Nat) (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (S H R : Nat) (L : List (List (Nat × List Nat)))
    (hMeta : freeMeta pts shTbl S R L = true)
    (h0 : s105Hoist shTbl wK bK u1Bks (S * S) H (R * (H * H)) L 0 2 = true)
    (h1 : s105Hoist shTbl wK bK u1Bks (S * S) H (R * (H * H)) L 2 3 = true)
    (h2 : s105Hoist shTbl wK bK u1Bks (S * S) H (R * (H * H)) L 5 10 = true)
    (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0)
    (hbound : ∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) +
      ∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
        (‖ψ (f2OfNat (getDNat pts t.1))‖ ^ 2 * ‖ψ (f2OfNat (getDNat pts t.2.1))‖ ^ 2 *
          ‖ψ (f2OfNat (getDNat pts t.2.2.1))‖ ^ 2 * ‖ψ (f2OfNat (getDNat pts t.2.2.2))‖ ^ 2) ≤
      ∑ k ∈ Finset.range 12, 20000 * (Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        2 * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 +
        extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))) :
    (49 / 625 : ℝ) <= purity ψ := by
  simp only [freeMeta, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hMeta
  rcases hMeta with ⟨⟨⟨⟨⟨hvalid, hlen⟩, hS_pos⟩, hSh⟩, hLlen⟩, hLrows⟩
  subst hSh
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  have hL_ok : ∀ x0 < 15, ∀ x1, x0 <= x1 -> x1 < 15 →
      (getPairRow (getDList L x0) (x1 - x0)).2.length = R ∧
      (getPairRow (getDList L x0) (x1 - x0)).1 = (getPairRow (getDList L x0) (x1 - x0)).2.sum := by
    intro x0 hx0 x1 hx1 hx15
    rcases hLrows x0 (List.mem_range.mpr hx0) with ⟨hrow_len, hrow_all⟩
    have hlt_row : x1 - x0 < (getDList L x0).length := by omega
    rw [getPairRow_eq_getD, List.getD_eq_getElem _ _ hlt_row]
    exact hrow_all _ (List.getElem_mem hlt_row)
  let shTbl := mkShTbl pts
  let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
  have hsum_p : ∑ i ∈ Finset.range 15, p i = 1 := by
    have hsub : ∑ x ∈ setOfPts pts, ‖ψ x‖ ^ 2 = 1 := by
      rw [← hψ]; exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, hlen]
  have hpur_lb :
      10000 * P4 ψ +
      (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) +
      (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) -
      784 * (∑ i ∈ Finset.range 15, p i) ^ 4 ≤
      10000 * (purity ψ - 49 / 625) := by
    rw [hsum_p, one_pow, mul_one, purity_eq_halfShifts ψ]
    rw [← Finset.mul_sum] at hbound
    dsimp only [p]
    linarith
  have hQ_nn := sos105_Q_nonneg_and_reg L R H p
  have hall_d : ∀ a < 15, ∀ b, a <= b -> b < 15 -> ∀ c, b <= c -> c < 15 -> ∀ d, c <= d -> d < 15 →
      let la := getDList L a; let lb := getDList L b; let lc := getDList L c
      let pab := getPairRow la (b - a); let pbc := getPairRow lb (c - b); let pac := getPairRow la (c - a)
      sos105D (getDList shTbl a) (getDList shTbl b) (getDList shTbl c) wK bK (getDList u1Bks a)
        la lb lc (S * S) H (R * (H * H)) a b c pab.1 pab.2 pbc.1 pbc.2 pac.1 pac.2 d = true := by
    intro a ha b hab hb c hbc hc d hcd hd
    have ha_ok :
        forceList (getDList u1Bks a) (fun bkA => forceList (getDList shTbl a) fun shA => forceList (getDList L a) fun la =>
          allRangeBool (Nat.sub 15 a) a fun b =>
            forceList (getDList shTbl b) fun shB => forceList (getDList L b) fun lb =>
            match getPairRow la (Nat.sub b a) with
            | (sab, lab) =>
              allRangeBool (Nat.sub 15 b) b fun c =>
                forceList (getDList shTbl c) fun shC => forceList (getDList L c) fun lc =>
                match getPairRow lb (Nat.sub c b), getPairRow la (Nat.sub c a) with
                | (sbc, lbc), (sac, lac) =>
                  allRangeBool (Nat.sub 15 c) c fun d =>
                    sos105D shA shB shC wK bK bkA la lb lc (S * S) H (R * (H * H)) a b c sab lab sbc lbc sac lac d) = true := by
      by_cases hlt2 : a < 2
      . exact (allRangeBool_iff 2 0 _).mp h0 a (Nat.zero_le _) hlt2
      . by_cases hlt5 : a < 5
        . exact (allRangeBool_iff 3 2 _).mp h1 a (by omega) hlt5
        . exact (allRangeBool_iff 10 5 _).mp h2 a (by omega) (by omega)
    simp only [forceList_eq, Nat.sub_eq] at ha_ok
    have hb_ok := (allRangeBool_iff (15 - a) a _).mp ha_ok b hab (by omega)
    have hc_ok := (allRangeBool_iff (15 - b) b _).mp hb_ok c hbc (by omega)
    exact (allRangeBool_iff (15 - c) c _).mp hc_ok d hcd (by omega)
  have hterm_le :
      10000 * (∑ t ∈ quadsSet15,
        let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
        let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
        let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
        let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
        ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d)) ≤
      ((S * S : Nat) : ℝ) *
        (10000 * P4 ψ +
         (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
           (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) +
         (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
           (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) -
         784 * (∑ i ∈ Finset.range 15, p i) ^ 4) := by
    rw [Finset.sum_add_distrib, ← add_assoc, sos105_Diag_reg pts hvalid hlen bK ψ hsupp,
      sos105_Ak2_reg pts hvalid hlen wK ψ hsupp, pow4_sum_eq_quadsSet15 p,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨a, b, c, d⟩ ht => ?_
    rw [mem_quadsSet15_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, hd15⟩
    have hd_chk := hall_d a (by omega) b hab (by omega) c hbc (by omega) d hcd hd15
    have hint := sos105D_spec shTbl wK bK u1Bks L (S * S) H R a b c d hab hbc hcd hd15 hL_ok hd_chk
    have hreal : ((_ : Int) : ℝ) <= ((_ : Int) : ℝ) := Int.cast_le.mpr hint
    have hp4_nn : 0 <= p a * p b * p c * p d := by dsimp only [p]; positivity
    have hmul := mul_le_mul_of_nonneg_right hreal hp4_nn
    dsimp only [shTbl] at hmul ⊢
    simp only [Nat.add_eq] at hmul ⊢
    push_cast at hmul ⊢; linarith
  have hS2_pos : (0 : ℝ) < ((S * S : Nat) : ℝ) := by positivity
  have h10Q_nn : 0 <= 10000 * (∑ t ∈ quadsSet15,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
      let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
      let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
      ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d)) := by linarith
  have hG_nn : 0 <= 10000 * P4 ψ +
      (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) +
      (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) -
      784 * (∑ i ∈ Finset.range 15, p i) ^ 4 :=
    nonneg_of_mul_nonneg_right (le_trans h10Q_nn hterm_le) hS2_pos
  linarith

/-! ### Products of two shifted amplitudes as entries of the buckets -/

private def bucketsOf (H : List (Nat × Nat × Nat × Nat × Nat)) : List (List (Nat × Nat × Nat × Nat)) :=
  (List.range 15).map fun a =>
    H.filterMap fun e => if e.1 == a then some (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) else none

private lemma sum_hits_list (p : Nat → ℝ) (H : List (Nat × Nat × Nat × Nat × Nat))
    (hH : ∀ e ∈ H, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15) :
    (∑ t ∈ quadsSet15, (evalU1HitsNat t.1 t.2.1 t.2.2.1 t.2.2.2 H : ℝ) *
      (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) =
    (H.map fun e => (e.2.2.2.2 : ℝ) * (p e.1 * p e.2.1 * p e.2.2.1 * p e.2.2.2.1)).sum := by
  induction H with
  | nil => simp [evalU1HitsNat]
  | cons e rest ih =>
    rcases e with ⟨a, b, c, d, w⟩
    rw [List.map_cons, List.sum_cons, ← ih fun e he => hH e (List.mem_cons_of_mem _ he)]
    have h1 := hH _ List.mem_cons_self
    dsimp only at h1 ⊢
    have h2 : ∀ t ∈ quadsSet15, (evalU1HitsNat t.1 t.2.1 t.2.2.1 t.2.2.2 ((a, b, c, d, w) :: rest) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) =
        (if t = (a, b, c, d) then (w : ℝ) * (p a * p b * p c * p d) else 0) +
        (evalU1HitsNat t.1 t.2.1 t.2.2.1 t.2.2.2 rest : ℝ) *
          (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) := by
      rintro ⟨a', b', c', d'⟩ _
      dsimp only [evalU1HitsNat]
      by_cases h : a = a' ∧ b = b' ∧ c = c' ∧ d = d'
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩
        simp only [and_self, if_true]; push_cast; ring
      · have hne : (a', b', c', d') ≠ (a, b, c, d) := fun h' => by
          simp only [Prod.mk.injEq] at h'
          exact h ⟨h'.1.symm, h'.2.1.symm, h'.2.2.1.symm, h'.2.2.2.symm⟩
        rw [if_neg h, if_neg hne]; push_cast; ring
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq' quadsSet15 (a, b, c, d),
      if_pos h1]

private lemma sum_buckets (p : Nat → ℝ) (H : List (Nat × Nat × Nat × Nat × Nat))
    (hH : ∀ e ∈ H, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15) :
    (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList (bucketsOf H) t.1) : ℝ) *
      (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) =
    (H.map fun e => (e.2.2.2.2 : ℝ) * (p e.1 * p e.2.1 * p e.2.2.1 * p e.2.2.2.1)).sum := by
  rw [← sum_hits_list p H hH]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet15_iff] at ht
  dsimp only at ht ⊢
  have ha : a < ((List.range 15).map fun a =>
      H.filterMap fun e => if e.1 == a then some (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) else none).length := by
    simp; omega
  rw [getDList_eq_getD, bucketsOf, List.getD_eq_getElem _ _ ha, List.getElem_map, List.getElem_range,
    evalU1N_filterMap]

/-- The entries of one shift: `I` lists the index pairs (point, point + shift). -/
private def shiftHits (I : List (Nat × Nat)) (w : List Nat) : List (Nat × Nat × Nat × Nat × Nat) :=
  (SevenPointCertificate.pairsList I.length).map fun q =>
    let e := I.getD q.1 (0, 0)
    let f := I.getD q.2 (0, 0)
    let t := sort4 e.1 e.2 f.1 f.2
    (t.1, t.2.1, t.2.2.1, t.2.2.2, w.getD (I.length * q.1 + q.2) 0)

private def shiftIndexOk (pts E : List Nat) (I : List (Nat × Nat)) (u : Nat) : Bool :=
  I.length == E.length &&
  (I.all fun e => decide (e.1 < 15) && decide (e.2 < 15)) &&
  ((List.range I.length).all fun i =>
    decide (f2OfNat (getDNat pts (I.getD i (0, 0)).1) = f2OfNat (getDNat E i)) &&
    decide (f2OfNat (getDNat pts (I.getD i (0, 0)).2) = f2OfNat (getDNat E i) + f2OfNat u)) &&
  ((List.range 25).all fun x =>
    E.contains x || !(pts.contains x) || !(pts.contains (natOfF2 (f2OfNat x + f2OfNat u))))

private lemma shiftHits_mem (pts E : List Nat) (I : List (Nat × Nat)) (u : Nat) (w : List Nat)
    (hI : shiftIndexOk pts E I u = true) :
    ∀ e ∈ shiftHits I w, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
  simp only [shiftIndexOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hI
  have hlt : ∀ i, (I.getD i (0, 0)).1 < 15 ∧ (I.getD i (0, 0)).2 < 15 := by
    intro i
    by_cases h : i < I.length
    · rw [List.getD_eq_getElem _ _ h]; exact hI.1.1.2 _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ (by omega)]; decide
  intro e he
  simp only [shiftHits, List.mem_map] at he
  obtain ⟨q, _, rfl⟩ := he
  exact sort4_mem_quadsSet15 _ _ _ _ (hlt _).1 (hlt _).2 (hlt _).1 (hlt _).2

private lemma point_eq (E : List Nat) (i : Nat) :
    SevenPointCertificate.f2OfNat (SevenPointCertificate.getDNat E i) = f2OfNat (getDNat E i) := by
  have h : ∀ (E : List Nat) (i : Nat), SevenPointCertificate.getDNat E i = getDNat E i := by
    intro E
    induction E with
    | nil => intro i; cases i <;> rfl
    | cons a l ih => intro i; cases i with
      | zero => rfl
      | succ i => exact ih i
  rw [h]; rfl

private lemma shiftHits_le (pts E : List Nat) (I : List (Nat × Nat)) (u : Nat)
    (A B : List (List Int)) (w : List Nat) (n : Nat)
    (hpts : ∀ x ∈ pts, x < 25) (hE : ∀ x ∈ E, x < 25)
    (hI : shiftIndexOk pts E I u = true)
    (hc : SevenPointCertificate.shiftCheck E A B w n = true)
    (hr : (SevenPointCertificate.pairsList E.length).all
      (SevenPointCertificate.shiftRow E A B w) = true)
    (ψ : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0) :
    let p : Nat → ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    ((shiftHits I w).map fun e => (e.2.2.2.2 : ℝ) * (p e.1 * p e.2.1 * p e.2.2.1 * p e.2.2.2.1)).sum ≤
      20000 * (2 * autocorr ψ (f2OfNat u) ^ 2 + extraG (gShift ψ (f2OfNat u))) +
        5000 * Bval (gShift ψ (f2OfNat u)) := by
  intro p
  simp only [shiftIndexOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', List.mem_range] at hI
  obtain ⟨⟨⟨hlen, _⟩, hidx⟩, hcov⟩ := hI
  have hg : ∀ x : F2, x ∉ SevenPointCertificate.setOfPts E → gShift ψ (f2OfNat u) x = 0 := by
    intro x hx
    have hxE : natOfF2 x ∉ E := fun h => hx ((mem_setOfPts_iff E hE x).2 h)
    unfold gShift
    rcases hcov (natOfF2 x) (natOfF2_lt x) with (h | h) | h
    · exact absurd (by simpa using h) hxE
    · have h0 : ψ x = 0 := hsupp x fun hm => by
        have := (mem_setOfPts_iff pts hpts x).1 hm
        simp_all
      rw [h0, mul_zero]
    · rw [f2OfNat_natOfF2] at h
      have h0 : ψ (x + f2OfNat u) = 0 := hsupp _ fun hm => by
        have := (mem_setOfPts_iff pts hpts _).1 hm
        simp_all
      rw [h0, star_zero, zero_mul]
  have hb := SevenPointCertificate.shift_bound E A B w n hc (List.all_eq_true.mp hr)
    (gShift ψ (f2OfNat u)) hg
  rw [← Aval_gShift ψ (f2OfNat u)]
  refine le_trans (le_of_eq ?_) hb
  rw [List.sum_toFinset _ (SevenPointCertificate.pairsList_nodup _), shiftHits, List.map_map, hlen]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  have hq' : q.1 < E.length ∧ q.2 < E.length := by
    simp only [SevenPointCertificate.pairsList, List.mem_flatMap, List.mem_map, List.mem_range] at hq
    obtain ⟨i, hi, j, hj, rfl⟩ := hq
    constructor <;> dsimp only <;> omega
  have hz : ∀ i < E.length, ‖gShift ψ (f2OfNat u) (f2OfNat (getDNat E i))‖ ^ 2 =
      p (I.getD i (0, 0)).1 * p (I.getD i (0, 0)).2 := by
    intro i hi
    have h := hidx i (by omega)
    dsimp only [p, gShift]
    rw [h.1, h.2, norm_mul, norm_star, mul_pow, mul_comm]
  have hs := sort4_prod p (I.getD q.1 (0, 0)).1 (I.getD q.1 (0, 0)).2
    (I.getD q.2 (0, 0)).1 (I.getD q.2 (0, 0)).2
  have e1 := hz q.1 hq'.1
  have e2 := hz q.2 hq'.2
  dsimp only [Function.comp] at hs ⊢
  rw [hs]
  rw [point_eq, point_eq]
  rw [e1, e2]; ring

/-! ### The moved terms cancel -/

private noncomputable def ampAt (pts : List Nat) (I : List (Nat × Nat)) (ψ : F2 → ℂ) (i : Nat) : ℂ :=
  star (ψ (f2OfNat (getDNat pts (I.getD i (0, 0)).2))) * ψ (f2OfNat (getDNat pts (I.getD i (0, 0)).1))

private noncomputable def termRe (pts : List Nat) (I : List (Nat × Nat)) (ψ : F2 → ℂ)
    (a b : Nat × Nat) : ℝ :=
  ((ampAt pts I ψ a.1 * ampAt pts I ψ a.2) * star (ampAt pts I ψ b.1 * ampAt pts I ψ b.2)).re

/-- Indices of the plain and of the conjugated amplitudes in `termRe`. -/
private def plainIx (I : List (Nat × Nat)) (a b : Nat × Nat) : List Nat :=
  [(I.getD a.1 (0, 0)).1, (I.getD a.2 (0, 0)).1, (I.getD b.1 (0, 0)).2, (I.getD b.2 (0, 0)).2]
private def conjIx (I : List (Nat × Nat)) (a b : Nat × Nat) : List Nat :=
  [(I.getD a.1 (0, 0)).2, (I.getD a.2 (0, 0)).2, (I.getD b.1 (0, 0)).1, (I.getD b.2 (0, 0)).1]

private lemma termRe_eq (pts : List Nat) (I : List (Nat × Nat)) (ψ : F2 → ℂ) (a b : Nat × Nat) :
    termRe pts I ψ a b = (((plainIx I a b).map fun i => ψ (f2OfNat (getDNat pts i))).prod *
      star ((conjIx I a b).map fun i => ψ (f2OfNat (getDNat pts i))).prod).re := by
  unfold termRe ampAt plainIx conjIx
  congr 1
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, star_mul, star_star, star_one]
  ring

private def sameCorners (I J : List (Nat × Nat)) (a b c d : Nat × Nat) : Bool :=
  ((plainIx I a b).isPerm (plainIx J c d) && (conjIx I a b).isPerm (conjIx J c d)) ||
  ((plainIx I a b).isPerm (conjIx J c d) && (conjIx I a b).isPerm (plainIx J c d))

private lemma termRe_same (pts : List Nat) (I J : List (Nat × Nat)) (ψ : F2 → ℂ) (a b c d : Nat × Nat)
    (h : sameCorners I J a b c d = true) : termRe pts I ψ a b = termRe pts J ψ c d := by
  rw [termRe_eq, termRe_eq]
  simp only [sameCorners, Bool.or_eq_true, Bool.and_eq_true, List.isPerm_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [(h1.map _).prod_eq, (h2.map _).prod_eq]
  · rw [(h1.map _).prod_eq, (h2.map _).prod_eq,
      ← Complex.conj_re (_ * star _), ← Complex.star_def, star_mul, star_star]

/-- A transfer: `c` times a product of shift number `k` is moved to an equal product of shift `l`. -/
private abbrev Transfer := Int × (Nat × (Nat × Nat) × (Nat × Nat)) × (Nat × (Nat × Nat) × (Nat × Nat))

private def movedAt (T : List Transfer) (k : Nat) : List ((Nat × Nat) × (Nat × Nat) × Int) :=
  T.flatMap fun t => (if t.2.1.1 = k then [(t.2.1.2.1, t.2.1.2.2, t.1)] else []) ++
    (if t.2.2.1 = k then [(t.2.2.2.1, t.2.2.2.2, -t.1)] else [])

private lemma moved_cancel (pts : List Nat) (Is : List (List (Nat × Nat))) (ψ : F2 → ℂ) (T : List Transfer)
    (hT : (T.all fun t => decide (t.2.1.1 < 12) && decide (t.2.2.1 < 12) &&
      sameCorners (Is.getD t.2.1.1 []) (Is.getD t.2.2.1 []) t.2.1.2.1 t.2.1.2.2 t.2.2.2.1 t.2.2.2.2) = true) :
    ∑ k ∈ Finset.range 12, ((movedAt T k).map fun e => 2 * (e.2.2 : ℝ) *
      termRe pts (Is.getD k []) ψ e.1 e.2.1).sum = 0 := by
  induction T with
  | nil => simp [movedAt]
  | cons t T' ih =>
    rcases t with ⟨c, ⟨k, a, b⟩, ⟨l, a', b'⟩⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨⟨hk, hl⟩, hs⟩, hrest⟩ := hT
    have hstep : ∀ i ∈ Finset.range 12, ((movedAt ((c, (k, a, b), (l, a', b')) :: T') i).map fun e =>
        2 * (e.2.2 : ℝ) * termRe pts (Is.getD i []) ψ e.1 e.2.1).sum =
        ((if k = i then 2 * (c : ℝ) * termRe pts (Is.getD k []) ψ a b else 0) +
          (if l = i then -(2 * (c : ℝ) * termRe pts (Is.getD l []) ψ a' b') else 0)) +
        ((movedAt T' i).map fun e => 2 * (e.2.2 : ℝ) * termRe pts (Is.getD i []) ψ e.1 e.2.1).sum := by
      intro i _
      simp only [movedAt, List.flatMap_cons, List.map_append, List.sum_append]
      congr 1
      by_cases h1 : k = i <;> by_cases h2 : l = i <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib, ih hrest,
      Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hk),
      if_pos (Finset.mem_range.mpr hl), termRe_same pts _ _ ψ a b a' b' hs]
    ring

private lemma shiftHits_le_transfer (pts E : List Nat) (I : List (Nat × Nat)) (u : Nat)
    (A B : List (List Int)) (w : List Nat) (n M : Nat)
    (D : List ((Nat × Nat) × (Nat × Nat) × Int))
    (hD : SevenPointCertificate.transferOk E.length D = true)
    (hpts : ∀ x ∈ pts, x < 25) (hE : ∀ x ∈ E, x < 25)
    (hI : shiftIndexOk pts E I u = true)
    (hc : SevenPointCertificate.shiftCheck E A B w n = true)
    (hr : (SevenPointCertificate.pairsList E.length).all
      (SevenPointCertificate.shiftRowT E A B w M D) = true)
    (ψ : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0) :
    let p : Nat → ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    (M : ℝ) * ((shiftHits I w).map fun e => (e.2.2.2.2 : ℝ) * (p e.1 * p e.2.1 * p e.2.2.1 * p e.2.2.2.1)).sum +
      (D.map fun e => 2 * (e.2.2 : ℝ) * termRe pts I ψ e.1 e.2.1).sum ≤
      (M : ℝ) * (20000 * (2 * autocorr ψ (f2OfNat u) ^ 2 + extraG (gShift ψ (f2OfNat u))) +
        5000 * Bval (gShift ψ (f2OfNat u))) := by
  intro p
  simp only [shiftIndexOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', List.mem_range] at hI
  obtain ⟨⟨⟨hlen, _⟩, hidx⟩, hcov⟩ := hI
  have hg : ∀ x : F2, x ∉ SevenPointCertificate.setOfPts E → gShift ψ (f2OfNat u) x = 0 := by
    intro x hx
    have hxE : natOfF2 x ∉ E := fun h => hx ((mem_setOfPts_iff E hE x).2 h)
    unfold gShift
    rcases hcov (natOfF2 x) (natOfF2_lt x) with (h | h) | h
    · exact absurd (by simpa using h) hxE
    · have h0 : ψ x = 0 := hsupp x fun hm => by
        have := (mem_setOfPts_iff pts hpts x).1 hm
        simp_all
      rw [h0, mul_zero]
    · rw [f2OfNat_natOfF2] at h
      have h0 : ψ (x + f2OfNat u) = 0 := hsupp _ fun hm => by
        have := (mem_setOfPts_iff pts hpts _).1 hm
        simp_all
      rw [h0, star_zero, zero_mul]
  have hb := SevenPointCertificate.shift_bound_transfer E A B w n M D hD hc (List.all_eq_true.mp hr)
    (gShift ψ (f2OfNat u)) hg
  rw [← Aval_gShift ψ (f2OfNat u)]
  have hzz : ∀ i < E.length, gShift ψ (f2OfNat u) (f2OfNat (getDNat E i)) = ampAt pts I ψ i := by
    intro i hi
    have h := hidx i (by omega)
    dsimp only [ampAt, gShift]
    rw [h.1, h.2]
  refine le_trans (le_of_eq (congrArg₂ (· + ·) (congrArg ((M : ℝ) * ·) ?_) ?_)) hb
  swap
  · refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    have hok := List.all_eq_true.mp hD e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨_, ha⟩, hb'⟩ := hok
    rw [point_eq, point_eq, point_eq, point_eq, hzz _ (by omega), hzz _ (by omega),
      hzz _ (by omega), hzz _ (by omega)]
    rfl
  rw [List.sum_toFinset _ (SevenPointCertificate.pairsList_nodup _), shiftHits, List.map_map, hlen]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  have hq' : q.1 < E.length ∧ q.2 < E.length := by
    simp only [SevenPointCertificate.pairsList, List.mem_flatMap, List.mem_map, List.mem_range] at hq
    obtain ⟨i, hi, j, hj, rfl⟩ := hq
    constructor <;> dsimp only <;> omega
  have hz : ∀ i < E.length, ‖gShift ψ (f2OfNat u) (f2OfNat (getDNat E i))‖ ^ 2 =
      p (I.getD i (0, 0)).1 * p (I.getD i (0, 0)).2 := by
    intro i hi
    have h := hidx i (by omega)
    dsimp only [p, gShift]
    rw [h.1, h.2, norm_mul, norm_star, mul_pow, mul_comm]
  have hs := sort4_prod p (I.getD q.1 (0, 0)).1 (I.getD q.1 (0, 0)).2
    (I.getD q.2 (0, 0)).1 (I.getD q.2 (0, 0)).2
  have e1 := hz q.1 hq'.1
  have e2 := hz q.2 hq'.2
  dsimp only [Function.comp] at hs ⊢
  rw [hs]
  rw [point_eq, point_eq]
  rw [e1, e2]; ring

/-- The hits with first remaining index `b`. -/
private def bkSel (b : Nat) : List (Nat × Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat)
  | [] => []
  | (b', c', d', w) :: rest => if Nat.beq b' b then (b', c', d', w) :: bkSel b rest else bkSel b rest
private def bkSel2 (c : Nat) : List (Nat × Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat)
  | [] => []
  | (b', c', d', w) :: rest => if Nat.beq c' c then (b', c', d', w) :: bkSel2 c rest else bkSel2 c rest
private lemma evalU1N_bkSel (b c d : Nat) (l : List (Nat × Nat × Nat × Nat)) :
    evalU1N b c d (bkSel b l) = evalU1N b c d l := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨b', c', d', w⟩
    by_cases h : Nat.beq b' b = true
    · simp only [bkSel, h, if_true, evalU1N, ih]
    · simp [bkSel, h, evalU1N, ih]
private lemma evalU1N_bkSel2 (b c d : Nat) (l : List (Nat × Nat × Nat × Nat)) :
    evalU1N b c d (bkSel2 c l) = evalU1N b c d l := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨b', c', d', w⟩
    by_cases h : Nat.beq c' c = true
    · simp only [bkSel2, h, if_true, evalU1N, ih]
    · simp [bkSel2, h, evalU1N, ih]
/-- `s105Hoist` with the hit list narrowed before the inner loops. -/
private def s105Narrow (shTbl : List (List Nat)) (wK bK : List Nat)
    (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (S2 H RH2 : Nat) (L : List (List (Nat × List Nat))) (aLo aLen : Nat) : Bool :=
  allRangeBool aLen aLo fun a =>
    forceList (getDList u1Bks a) fun bkA =>
    forceList (getDList shTbl a) fun shA =>
    forceList (getDList L a) fun la =>
    allRangeBool (Nat.sub 15 a) a fun b =>
      forceList (bkSel b bkA) fun bkB =>
      forceList (getDList shTbl b) fun shB =>
      forceList (getDList L b) fun lb =>
      match getPairRow la (Nat.sub b a) with
      | (sab, lab) =>
        allRangeBool (Nat.sub 15 b) b fun c =>
          forceList (bkSel2 c bkB) fun bkC =>
          forceList (getDList shTbl c) fun shC =>
          forceList (getDList L c) fun lc =>
          match getPairRow lb (Nat.sub c b), getPairRow la (Nat.sub c a) with
          | (sbc, lbc), (sac, lac) =>
            allRangeBool (Nat.sub 15 c) c fun d =>
              sos105D shA shB shC wK bK bkC la lb lc S2 H RH2 a b c sab lab sbc lbc sac lac d
private lemma s105Narrow_eq (shTbl : List (List Nat)) (wK bK : List Nat)
    (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (S2 H RH2 : Nat) (L : List (List (Nat × List Nat))) (aLo aLen : Nat) :
    s105Narrow shTbl wK bK u1Bks S2 H RH2 L aLo aLen = s105Hoist shTbl wK bK u1Bks S2 H RH2 L aLo aLen := by
  simp only [s105Narrow, s105Hoist, forceList_eq, sos105D, evalU1N_bkSel, evalU1N_bkSel2]

/-! ### Dot products by one multiplication

The digits of a row in a large base are packed into one number; the dot product of two rows is then the
middle digit of a single product. -/

private def packLo (B : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (Nat.mul B (packLo B l))
private def packHi (B : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | b :: m, acc => packHi B m (Nat.add (Nat.mul acc B) b)
private def packHiSpec (B : Nat) : List Nat → Nat
  | [] => 0
  | b :: m => b * B ^ m.length + packHiSpec B m
private lemma packHi_eq (B : Nat) (m : List Nat) (acc : Nat) :
    packHi B m acc = acc * B ^ m.length + packHiSpec B m := by
  induction m generalizing acc with
  | nil => simp [packHi, packHiSpec]
  | cons b m ih => simp only [packHi, packHiSpec, ih, List.length_cons, Nat.add_eq, Nat.mul_eq]; ring
private lemma packHiSpec_le (B K : Nat) (hB : 2 ≤ B) (m : List Nat) (hm : ∀ x ∈ m, x ≤ K) :
    B * packHiSpec B m ≤ 2 * K * B ^ m.length := by
  induction m with
  | nil => simp [packHiSpec]
  | cons b m ih =>
    have h1 := ih fun x hx => hm x (by simp [hx])
    have h2 : b * B ^ m.length ≤ K * B ^ m.length := Nat.mul_le_mul_right _ (hm b (by simp))
    simp only [packHiSpec, List.length_cons, pow_succ]
    generalize B ^ m.length = P at *
    nlinarith [Nat.mul_le_mul_left (K * P) hB, Nat.mul_le_mul_left B h2]
private lemma dotNatAux_le (K : Nat) (l m : List Nat) (hl : ∀ x ∈ l, x ≤ K) (hm : ∀ x ∈ m, x ≤ K) :
    dotNatAux l m 0 ≤ l.length * (K * K) := by
  induction l generalizing m with
  | nil => simp [dotNatAux]
  | cons a l ih =>
    cases m with
    | nil => simp [dotNatAux]
    | cons b m =>
      have h1 := ih m (fun x hx => hl x (by simp [hx])) fun x hx => hm x (by simp [hx])
      have h2 : a * b ≤ K * K := Nat.mul_le_mul (hl a (by simp)) (hm b (by simp))
      simp only [dotNatAux, Nat.add_eq, Nat.mul_eq, zero_add, List.length_cons]
      rw [dotNatAux_add]; linarith
private lemma pack_mul (B K : Nat) (hB : 2 ≤ B) (n : Nat) (l m : List Nat) (hl : l.length = n + 1)
    (hm : m.length = n + 1) (hlK : ∀ x ∈ l, x ≤ K) (hmK : ∀ x ∈ m, x ≤ K) :
    ∃ lo hi, packLo B l * packHiSpec B m = lo + B ^ n * (dotNatAux l m 0 + B * hi) ∧
      B * lo ≤ 2 * n * (K * K) * B ^ n := by
  induction n generalizing l m with
  | zero =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hm
    exact ⟨0, 0, by simp [packLo, packHiSpec, dotNatAux], by simp⟩
  | succ n ih =>
    rcases l with _ | ⟨a, l⟩
    · simp at hl
    rcases m with _ | ⟨b, m⟩
    · simp at hm
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hm
    obtain ⟨lo, hi, h1, h2⟩ := ih l m hl hm (fun x hx => hlK x (by simp [hx])) fun x hx => hmK x (by simp [hx])
    have h3 := packHiSpec_le B K hB m fun x hx => hmK x (by simp [hx])
    have ha : a ≤ K := hlK a (by simp)
    refine ⟨a * packHiSpec B m + B * lo, b * packLo B l + hi, ?_, ?_⟩
    · simp only [packLo, packHiSpec, dotNatAux, Nat.add_eq, Nat.mul_eq, zero_add]
      rw [dotNatAux_add, hm]
      have : (a + B * packLo B l) * (b * B ^ (n + 1) + packHiSpec B m) =
        a * b * B ^ (n + 1) + a * packHiSpec B m + B * packLo B l * (b * B ^ (n + 1)) +
          B * (packLo B l * packHiSpec B m) := by ring
      rw [this, h1]; ring
    · rw [hm] at h3
      have h4 : a * (B * packHiSpec B m) ≤ K * (2 * K * B ^ (n + 1)) := Nat.mul_le_mul ha h3
      have h5 := Nat.mul_le_mul_left B h2
      calc B * (a * packHiSpec B m + B * lo) = a * (B * packHiSpec B m) + B * (B * lo) := by ring
        _ ≤ K * (2 * K * B ^ (n + 1)) + B * (2 * n * (K * K) * B ^ n) := Nat.add_le_add h4 h5
        _ = 2 * (n + 1) * (K * K) * B ^ (n + 1) := by ring

/-- The dot product of two rows, read off from one product. -/
private def dotPack (B D : Nat) (l m : List Nat) : Nat :=
  Nat.mod (Nat.div (Nat.mul (packLo B l) (packHi B m 0)) D) B

private def rowGood (R K : Nat) (l : List Nat) : Prop := l = [] ∨ (l.length = R ∧ ∀ x ∈ l, x ≤ K)

private lemma dotPack_eq (B K n : Nat) (hB : 2 ≤ B) (hK : 2 * (n + 1) * (K * K) < B) (l m : List Nat)
    (hl : rowGood (n + 1) K l) (hm : rowGood (n + 1) K m) :
    dotPack B (B ^ n) l m = dotNatAux l m 0 := by
  unfold dotPack
  rw [packHi_eq, zero_mul, zero_add]
  have h0 : Nat.mod (Nat.div 0 (B ^ n)) B = 0 := by
    change 0 / B ^ n % B = 0
    rw [Nat.zero_div, Nat.zero_mod]
  rcases hl with rfl | ⟨hl, hlK⟩
  · simpa [packLo, dotNatAux] using h0
  rcases hm with rfl | ⟨hm, hmK⟩
  · cases l <;> simpa [packHiSpec, dotNatAux] using h0
  obtain ⟨lo, hi, h1, h2⟩ := pack_mul B K hB n l m hl hm hlK hmK
  have hP : 0 < B ^ n := Nat.pow_pos (by omega)
  have hlo : lo < B ^ n := by
    by_contra hc
    have h3 : B * B ^ n ≤ B * lo := Nat.mul_le_mul_left B (Nat.le_of_not_lt hc)
    have h4 : 2 * n * (K * K) * B ^ n < B * B ^ n := Nat.mul_lt_mul_of_pos_right (by nlinarith) hP
    omega
  have hd : dotNatAux l m 0 < B := by
    have := dotNatAux_le K l m hlK hmK
    rw [hl] at this; nlinarith
  change (packLo B l * packHiSpec B m) / B ^ n % B = _
  rw [h1, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hlo, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hd]

private def cellsOk (R K : Nat) (L : List (List (Nat × List Nat))) : Bool :=
  L.all fun row => row.all fun e => Nat.beq e.2.length R && e.2.all fun x => Nat.ble x K

private lemma cell_good (R K : Nat) (L : List (List (Nat × List Nat))) (h : cellsOk R K L = true)
    (a i : Nat) : rowGood R K (getPairRow (getDList L a) i).2 := by
  rw [getPairRow_eq_getD, getDList_eq_getD]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases h1 : L[a]? with _ | row
  · left; simp
  · rcases h2 : row[i]? with _ | e
    · left; simp [h2]
    · right
      have h3 := List.all_eq_true.mp (List.all_eq_true.mp h row (List.mem_of_getElem? h1)) e (List.mem_of_getElem? h2)
      simp only [Bool.and_eq_true, List.all_eq_true] at h3
      simp only [Option.getD_some, h2]
      exact ⟨Nat.eq_of_beq_eq_true h3.1, fun x hx => Nat.le_of_ble_eq_true (h3.2 x hx)⟩

private def sos105P (B D : Nat) (shA shB shC wK bK : List Nat)
    (u1BkA : List (Nat × Nat × Nat × Nat))
    (la lb lc : List (Nat × List Nat)) (S2 H RH2 a b c : Nat)
    (sab : Nat) (lab : List Nat) (sbc : Nat) (lbc : List Nat)
    (sac : Nat) (lac : List Nat) (d : Nat) : Bool :=
  let g1 := pairGRow shA shC wK (if Nat.beq a d then 1 else 2) a b c d
  let g2 := if Nat.beq b c then 0 else pairGRow shA shB wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d
  let g3 := if Nat.beq a b || Nat.beq c d then 0 else pairGRow shA shB wK 2 a d b c
  let gDiag :=
    if Nat.beq a d then 10000
    else if Nat.beq a b && Nat.beq c d then getDNat bK (getDNat shA c)
    else 0
  let gU1 := evalU1N b c d u1BkA
  let multinom :=
    if Nat.beq a b then
      if Nat.beq b c then (if Nat.beq c d then 1 else 4)
      else (if Nat.beq c d then 6 else 12)
    else
      if Nat.beq b c then (if Nat.beq c d then 4 else 12)
      else (if Nat.beq c d then 12 else 24)
  let gPos := Nat.add (Nat.add (Nat.add (Nat.add g1 g2) g3) gDiag) gU1
  match getPairRow lc (Nat.sub d c) with
  | (scd, lcd) =>
    let m1 := if Nat.beq a d then 1 else 2
    let qp1 := Nat.mul m1 (Nat.add (dotPack B D lab lcd) RH2)
    let qn1 := Nat.mul m1 (Nat.mul H (Nat.add sab scd))
    if Nat.beq b c then
      if Nat.beq a b || Nat.beq c d then
        Nat.ble (Nat.add (Nat.mul 10000 qp1) (Nat.mul S2 (Nat.mul 784 multinom)))
                (Nat.add (Nat.mul 10000 qn1) (Nat.mul S2 gPos))
      else
        match getPairRow la (Nat.sub d a) with
        | (sad, lad) =>
          let qp3 := Nat.add qp1 (Nat.mul 2 (Nat.add (dotPack B D lad lbc) RH2))
          let qn3 := Nat.add qn1 (Nat.mul 2 (Nat.mul H (Nat.add sad sbc)))
          Nat.ble (Nat.add (Nat.mul 10000 qp3) (Nat.mul S2 (Nat.mul 784 multinom)))
                  (Nat.add (Nat.mul 10000 qn3) (Nat.mul S2 gPos))
    else
      match getPairRow lb (Nat.sub d b) with
      | (sbd, lbd) =>
        let m2 := if Nat.beq a b && Nat.beq c d then 1 else 2
        let qp2 := Nat.add qp1 (Nat.mul m2 (Nat.add (dotPack B D lac lbd) RH2))
        let qn2 := Nat.add qn1 (Nat.mul m2 (Nat.mul H (Nat.add sac sbd)))
        if Nat.beq a b || Nat.beq c d then
          Nat.ble (Nat.add (Nat.mul 10000 qp2) (Nat.mul S2 (Nat.mul 784 multinom)))
                  (Nat.add (Nat.mul 10000 qn2) (Nat.mul S2 gPos))
        else
          match getPairRow la (Nat.sub d a) with
          | (sad, lad) =>
            let qp3 := Nat.add qp2 (Nat.mul 2 (Nat.add (dotPack B D lad lbc) RH2))
            let qn3 := Nat.add qn2 (Nat.mul 2 (Nat.mul H (Nat.add sad sbc)))
            Nat.ble (Nat.add (Nat.mul 10000 qp3) (Nat.mul S2 (Nat.mul 784 multinom)))
                    (Nat.add (Nat.mul 10000 qn3) (Nat.mul S2 gPos))
/-- `s105Narrow` with packed dot products. -/
private def s105Packed (B D : Nat) (shTbl : List (List Nat)) (wK bK : List Nat)
    (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (S2 H RH2 : Nat) (L : List (List (Nat × List Nat))) (aLo aLen : Nat) : Bool :=
  allRangeBool aLen aLo fun a =>
    forceList (getDList u1Bks a) fun bkA =>
    forceList (getDList shTbl a) fun shA =>
    forceList (getDList L a) fun la =>
    allRangeBool (Nat.sub 15 a) a fun b =>
      forceList (bkSel b bkA) fun bkB =>
      forceList (getDList shTbl b) fun shB =>
      forceList (getDList L b) fun lb =>
      match getPairRow la (Nat.sub b a) with
      | (sab, lab) =>
        allRangeBool (Nat.sub 15 b) b fun c =>
          forceList (bkSel2 c bkB) fun bkC =>
          forceList (getDList shTbl c) fun shC =>
          forceList (getDList L c) fun lc =>
          match getPairRow lb (Nat.sub c b), getPairRow la (Nat.sub c a) with
          | (sbc, lbc), (sac, lac) =>
            allRangeBool (Nat.sub 15 c) c fun d =>
              sos105P B D shA shB shC wK bK bkC la lb lc S2 H RH2 a b c sab lab sbc lbc sac lac d
private theorem s105Hoist_of_packed (R K B : Nat) (hR : 1 ≤ R) (hB : 2 ≤ B) (hK : 2 * R * (K * K) < B)
    (shTbl : List (List Nat)) (wK bK : List Nat) (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (S2 H RH2 : Nat) (L : List (List (Nat × List Nat))) (hL : cellsOk R K L = true) (aLo aLen : Nat)
    (h : s105Packed B (B ^ (R - 1)) shTbl wK bK u1Bks S2 H RH2 L aLo aLen = true) :
    s105Hoist shTbl wK bK u1Bks S2 H RH2 L aLo aLen = true := by
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  have hd : ∀ a i b j, dotPack B (B ^ n) (getPairRow (getDList L a) i).2 (getPairRow (getDList L b) j).2 =
      dotNatAux (getPairRow (getDList L a) i).2 (getPairRow (getDList L b) j).2 0 := fun a i b j =>
    dotPack_eq B K n hB hK _ _ (cell_good _ _ L hL a i) (cell_good _ _ L hL b j)
  rw [← s105Narrow_eq]
  simp only [s105Packed, s105Narrow, forceList_eq, sos105P, sos105D, hd] at h ⊢
  exact h

/-! ### Reading the certificate data

The entries of a table are the digits of one number in a base that is a power of two. Nothing has to be proved
about these functions: the checks below are run on the lists they return. -/

private def digitsN (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => Nat.mod n B :: digitsN B k (Nat.div n B)
private def unpackRow (B R BR : Nat) : Nat → Nat → List (Nat × List Nat)
  | 0, _ => []
  | k + 1, n => ((digitsN B R (Nat.mod n BR)).sum, digitsN B R (Nat.mod n BR)) :: unpackRow B R BR k (Nat.div n BR)
private def intsN (B H : Nat) : Nat → Nat → List Int
  | 0, _ => []
  | k + 1, n => Int.subNatNat (Nat.mod n B) H :: intsN B H k (Nat.div n B)
private def unpackInts (B H : Nat) : Nat → Nat → List (List Int)
  | 0, _ => []
  | k + 1, n => intsN B H (Nat.mod n B) (Nat.div n B) ::
      unpackInts B H k (Nat.div n (Nat.pow B (Nat.add (Nat.mod n B) 1)))
/-- Upper triangle, row by row; the entries below the diagonal are zero. -/
private def unpackTri (B m : Nat) : Nat → Nat → Nat → List Nat
  | _, 0, _ => []
  | i, k + 1, n => List.replicate i 0 ++ digitsN B (Nat.sub m i) n ++
      unpackTri B m (Nat.add i 1) k (Nat.div n (Nat.pow B (Nat.sub m i)))

/-! ### One theorem for all supports

The points shared by a shift, their positions and the list of weights are computed from the support; a support
then only needs its three tables for each shift and the matrix. -/

private abbrev ShiftData := List (List (List Int) × List (List Int) × List Nat)
private def shOf (k : Nat) : Nat := getDNat halfShiftsNat k
private def overlapOf (pts : List Nat) (u : Nat) : List Nat :=
  pts.filter fun x => pts.contains (SevenPointCertificate.addN x u)
private def indexOf (pts : List Nat) (u : Nat) : List (Nat × Nat) :=
  (overlapOf pts u).map fun x => (pts.idxOf x, pts.idxOf (SevenPointCertificate.addN x u))
private def dataAt (D : ShiftData) (k : Nat) : List (List Int) × List (List Int) × List Nat := D.getD k ([], [], [])
private def shiftOk (pts : List Nat) (D : ShiftData) (k : Nat) : Bool :=
  (overlapOf pts (shOf k)).all (fun x => decide (x < 25)) &&
  shiftIndexOk pts (overlapOf pts (shOf k)) (indexOf pts (shOf k)) (shOf k) &&
  SevenPointCertificate.shiftCheck (overlapOf pts (shOf k)) (dataAt D k).1 (dataAt D k).2.1 (dataAt D k).2.2 25 &&
  SevenPointCertificate.groupRows (overlapOf pts (shOf k))
    (SevenPointCertificate.resZ (overlapOf pts (shOf k)) (dataAt D k).1 (dataAt D k).2.1 (dataAt D k).2.2)
private def hitsAt (pts : List Nat) (D : ShiftData) (k : Nat) : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits (indexOf pts (shOf k)) (dataAt D k).2.2
private def hitsOf (pts : List Nat) (D : ShiftData) : List (Nat × Nat × Nat × Nat × Nat) :=
  hitsAt pts D 0 ++ hitsAt pts D 1 ++ hitsAt pts D 2 ++ hitsAt pts D 3 ++ hitsAt pts D 4 ++ hitsAt pts D 5 ++ hitsAt pts D 6 ++ hitsAt pts D 7 ++ hitsAt pts D 8 ++ hitsAt pts D 9 ++ hitsAt pts D 10 ++ hitsAt pts D 11
private def noW : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def allB : List Nat := [15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]
private def sliceOk (pts : List Nat) (D : ShiftData) (S H R : Nat) (L : List (List (Nat × List Nat)))
    (lo len : Nat) : Bool :=
  s105Packed (2 ^ 64) ((2 ^ 64) ^ (R - 1)) (mkShTbl pts) noW allB (bucketsOf (hitsOf pts D)) (S * S) H
    (R * (H * H)) L lo len
private def shapeOk (pts : List Nat) (S R : Nat) (L : List (List (Nat × List Nat))) : Bool :=
  freeMeta pts (mkShTbl pts) S R L && cellsOk R 4194304 L && decide (1 ≤ R) &&
    decide (2 * R * (4194304 * 4194304) < 2 ^ 64)

private lemma combineAll (B A X V : Nat → ℝ) (T : ℝ) (hT : T = V 0 + V 1 + V 2 + V 3 + V 4 + V 5 + V 6 + V 7 + V 8 + V 9 + V 10 + V 11)
    (h : ∀ k < 12, V k ≤ 20000 * (2 * A k ^ 2 + X k) + 5000 * B k) :
    ∑ k ∈ Finset.range 12, ((getDNat allB k : ℝ) * B k + (getDNat noW k : ℝ) * A k ^ 2) + T ≤
      ∑ k ∈ Finset.range 12, 20000 * (B k + 2 * A k ^ 2 + X k) := by
  have hT' : T = ∑ k ∈ Finset.range 12, V k := by
    rw [hT]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hT', ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have b : getDNat allB k = 15000 := (by decide : ∀ k < 12, getDNat allB k = 15000) k hk'
  have c : getDNat noW k = 0 := (by decide : ∀ k < 12, getDNat noW k = 0) k hk'
  have := h k hk'
  rw [b, c]; push_cast; linarith

private lemma all12 (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) : ∀ k < 12, P k := by
  intro k hk
  interval_cases k <;> assumption

private theorem bound_of (MK : Nat) (pts : List Nat) (D : ShiftData) (S H R : Nat)
    (L : List (List (Nat × List Nat)))
    (hm : ∀ i : Fin 25, MK.testBit i.val = true ↔ i.val ∈ pts)
    (hD : ∀ k < 12, shiftOk pts D k = true) (hL : shapeOk pts S R L = true)
    (h0 : sliceOk pts D S H R L 0 2 = true) (h1 : sliceOk pts D S H R L 2 3 = true)
    (h2 : sliceOk pts D S H R L 5 10 = true) (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !MK.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨hmeta, hcells⟩, hR⟩, hB⟩ := hL
  have hv : ptsValid pts = true := by
    have h := hmeta
    simp only [freeMeta, Bool.and_eq_true] at h
    exact h.1.1.1.1.1
  have hvalid : ∀ p ∈ pts, p < 25 := (ptsValid_spec pts hv).1
  have hsupport : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0 := by
    intro x hx
    have hbit : MK.testBit (natOfF2 x) = false := by
      cases h : MK.testBit (natOfF2 x) with
      | false => rfl
      | true => exact (hx ((mem_setOfPts_iff pts hvalid x).2 ((hm ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide (MK.testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free pts (mkShTbl pts) noW allB (bucketsOf (hitsOf pts D)) S H R L hmeta
    (s105Hoist_of_packed R 4194304 (2 ^ 64) hR (by norm_num) hB _ _ _ _ _ _ _ _ hcells _ _ h0)
    (s105Hoist_of_packed R 4194304 (2 ^ 64) hR (by norm_num) hB _ _ _ _ _ _ _ _ hcells _ _ h1)
    (s105Hoist_of_packed R 4194304 (2 ^ 64) hR (by norm_num) hB _ _ _ _ _ _ _ _ hcells _ _ h2)
    ψ hψ hsupport ?_
  have hS : ∀ k < 12, ((∀ x ∈ overlapOf pts (shOf k), x < 25) ∧
      shiftIndexOk pts (overlapOf pts (shOf k)) (indexOf pts (shOf k)) (shOf k) = true) ∧
      SevenPointCertificate.shiftCheck (overlapOf pts (shOf k)) (dataAt D k).1 (dataAt D k).2.1 (dataAt D k).2.2 25 = true ∧
      SevenPointCertificate.groupRows (overlapOf pts (shOf k))
        (SevenPointCertificate.resZ (overlapOf pts (shOf k)) (dataAt D k).1 (dataAt D k).2.1 (dataAt D k).2.2) = true := by
    intro k hk
    have h := hD k hk
    unfold shiftOk at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨⟨fun x hx => of_decide_eq_true (h.1.1.1 x hx), h.1.1.2⟩, h.1.2, h.2⟩
  have hmem : ∀ e ∈ hitsOf pts D, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    have g : ∀ k < 12, ∀ e ∈ hitsAt pts D k, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 :=
      fun k hk e he => shiftHits_mem pts _ _ _ _ (hS k hk).1.2 e he
    intro e he
    simp only [hitsOf, List.mem_append] at he
    rcases he with ((((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he
    · exact g 0 (by norm_num) e he
    · exact g 1 (by norm_num) e he
    · exact g 2 (by norm_num) e he
    · exact g 3 (by norm_num) e he
    · exact g 4 (by norm_num) e he
    · exact g 5 (by norm_num) e he
    · exact g 6 (by norm_num) e he
    · exact g 7 (by norm_num) e he
    · exact g 8 (by norm_num) e he
    · exact g 9 (by norm_num) e he
    · exact g 10 (by norm_num) e he
    · exact g 11 (by norm_num) e he
  refine combineAll (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => ((hitsAt pts D k).map fun e => (e.2.2.2.2 : ℝ) *
      (‖ψ (f2OfNat (getDNat pts e.1))‖ ^ 2 * ‖ψ (f2OfNat (getDNat pts e.2.1))‖ ^ 2 *
        ‖ψ (f2OfNat (getDNat pts e.2.2.1))‖ ^ 2 * ‖ψ (f2OfNat (getDNat pts e.2.2.2.1))‖ ^ 2)).sum) _ ?_ ?_
  · rw [sum_buckets (fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2) (hitsOf pts D) hmem, hitsOf]
    simp only [List.map_append, List.sum_append]
  · intro k hk
    exact shiftHits_le pts _ _ _ _ _ _ 25 hvalid (hS k hk).1.1 (hS k hk).1.2 (hS k hk).2.1
      (SevenPointCertificate.shiftRow_of_fast _ _ _ _ _ (hS k hk).2.1
        (SevenPointCertificate.fast_of_group _ _ (hS k hk).2.2)) ψ hsupport

/-- Rows of a lower triangular matrix: row `p` has `p + 1` stored entries, the others are zero (stored as `H`). -/
private def unpackLow (B R H : Nat) : Nat → Nat → Nat → List (Nat × List Nat)
  | _, 0, _ => []
  | p, k + 1, n =>
      ((digitsN B (Nat.min (Nat.add p 1) R) n ++ List.replicate (Nat.sub R (Nat.add p 1)) H).sum,
        digitsN B (Nat.min (Nat.add p 1) R) n ++ List.replicate (Nat.sub R (Nat.add p 1)) H) ::
      unpackLow B R H (Nat.add p 1) k (Nat.div n (Nat.pow B (Nat.min (Nat.add p 1) R)))

/-! ### The same with transfers between the shifts -/

private def nib (y i : Nat) : Nat := Nat.mod (Nat.div y (Nat.pow 16 i)) 16
private def unpackT (B H : Nat) : Nat → Nat → List Transfer
  | 0, _ => []
  | n + 1, x => (Int.subNatNat (Nat.mod x B) H,
      (nib (Nat.div x B) 0, (nib (Nat.div x B) 1, nib (Nat.div x B) 2), (nib (Nat.div x B) 3, nib (Nat.div x B) 4)),
      (nib (Nat.div x B) 5, (nib (Nat.div x B) 6, nib (Nat.div x B) 7), (nib (Nat.div x B) 8, nib (Nat.div x B) 9))) ::
      unpackT B H n (Nat.div x (Nat.mul B (Nat.pow 16 10)))
private def isOf (pts : List Nat) : List (List (Nat × Nat)) := (List.range 12).map fun k => indexOf pts (shOf k)
private lemma isOf_getD (pts : List Nat) (k : Nat) (hk : k < 12) :
    (isOf pts).getD k [] = indexOf pts (shOf k) := by
  interval_cases k <;> rfl
private def transfersOk (pts : List Nat) (T : List Transfer) (M : Nat) : Bool :=
  decide (0 < M) && T.all fun t => decide (t.2.1.1 < 12) && decide (t.2.2.1 < 12) &&
    sameCorners ((isOf pts).getD t.2.1.1 []) ((isOf pts).getD t.2.2.1 []) t.2.1.2.1 t.2.1.2.2 t.2.2.2.1 t.2.2.2.2
private def shiftOkT (pts : List Nat) (D : ShiftData) (T : List Transfer) (M k : Nat) : Bool :=
  (overlapOf pts (shOf k)).all (fun x => decide (x < 25)) &&
  shiftIndexOk pts (overlapOf pts (shOf k)) (indexOf pts (shOf k)) (shOf k) &&
  SevenPointCertificate.shiftCheck (overlapOf pts (shOf k)) (dataAt D k).1 (dataAt D k).2.1 (dataAt D k).2.2 25 &&
  SevenPointCertificate.transferOk (overlapOf pts (shOf k)).length (movedAt T k) &&
  ((movedAt T k).all fun e => Nat.beq (SevenPointCertificate.sumOf (overlapOf pts (shOf k)) e.1)
    (SevenPointCertificate.sumOf (overlapOf pts (shOf k)) e.2.1)) &&
  SevenPointCertificate.groupRows (overlapOf pts (shOf k))
    (SevenPointCertificate.resT (overlapOf pts (shOf k)) (dataAt D k).1 (dataAt D k).2.1 (dataAt D k).2.2 M (movedAt T k))

private lemma combineAllT (B A X V : Nat → ℝ) (W : ℝ) (t : Nat → ℝ) (M : ℝ) (hM : 0 < M)
    (ht : ∑ k ∈ Finset.range 12, t k = 0) (hW : W = V 0 + V 1 + V 2 + V 3 + V 4 + V 5 + V 6 + V 7 + V 8 + V 9 + V 10 + V 11)
    (h : ∀ k < 12, M * V k + t k ≤ M * (20000 * (2 * A k ^ 2 + X k) + 5000 * B k)) :
    ∑ k ∈ Finset.range 12, ((getDNat allB k : ℝ) * B k + (getDNat noW k : ℝ) * A k ^ 2) + W ≤
      ∑ k ∈ Finset.range 12, 20000 * (B k + 2 * A k ^ 2 + X k) := by
  have h1 := Finset.sum_le_sum fun k hk => h k (Finset.mem_range.mp hk)
  rw [Finset.sum_add_distrib, ht, add_zero, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have h2 := le_of_mul_le_mul_left h1 hM
  have hW' : W = ∑ k ∈ Finset.range 12, V k := by
    rw [hW]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hW']
  have h3 : ∑ k ∈ Finset.range 12, 20000 * (B k + 2 * A k ^ 2 + X k) =
      ∑ k ∈ Finset.range 12, ((getDNat allB k : ℝ) * B k + (getDNat noW k : ℝ) * A k ^ 2) +
        ∑ k ∈ Finset.range 12, (20000 * (2 * A k ^ 2 + X k) + 5000 * B k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [(by decide : ∀ k < 12, getDNat allB k = 15000) k hk', (by decide : ∀ k < 12, getDNat noW k = 0) k hk']
    push_cast; ring
  rw [h3]; linarith

private theorem bound_ofT (MK : Nat) (pts : List Nat) (D : ShiftData) (T : List Transfer) (M S H R : Nat)
    (L : List (List (Nat × List Nat)))
    (hm : ∀ i : Fin 25, MK.testBit i.val = true ↔ i.val ∈ pts)
    (hD : ∀ k < 12, shiftOkT pts D T M k = true) (hT : transfersOk pts T M = true) (hL : shapeOk pts S R L = true)
    (h0 : sliceOk pts D S H R L 0 2 = true) (h1 : sliceOk pts D S H R L 2 3 = true)
    (h2 : sliceOk pts D S H R L 5 10 = true) (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !MK.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨hmeta, hcells⟩, hR⟩, hB⟩ := hL
  have hv : ptsValid pts = true := by
    have h := hmeta
    simp only [freeMeta, Bool.and_eq_true] at h
    exact h.1.1.1.1.1
  have hvalid : ∀ p ∈ pts, p < 25 := (ptsValid_spec pts hv).1
  have hsupport : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0 := by
    intro x hx
    have hbit : MK.testBit (natOfF2 x) = false := by
      cases h : MK.testBit (natOfF2 x) with
      | false => rfl
      | true => exact (hx ((mem_setOfPts_iff pts hvalid x).2 ((hm ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide (MK.testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free pts (mkShTbl pts) noW allB (bucketsOf (hitsOf pts D)) S H R L hmeta
    (s105Hoist_of_packed R 4194304 (2 ^ 64) hR (by norm_num) hB _ _ _ _ _ _ _ _ hcells _ _ h0)
    (s105Hoist_of_packed R 4194304 (2 ^ 64) hR (by norm_num) hB _ _ _ _ _ _ _ _ hcells _ _ h1)
    (s105Hoist_of_packed R 4194304 (2 ^ 64) hR (by norm_num) hB _ _ _ _ _ _ _ _ hcells _ _ h2)
    ψ hψ hsupport ?_
  have hS : ∀ k < 12, ((∀ x ∈ overlapOf pts (shOf k), x < 25) ∧
      shiftIndexOk pts (overlapOf pts (shOf k)) (indexOf pts (shOf k)) (shOf k) = true) ∧
      SevenPointCertificate.shiftCheck (overlapOf pts (shOf k)) (dataAt D k).1 (dataAt D k).2.1 (dataAt D k).2.2 25 = true ∧
      SevenPointCertificate.transferOk (overlapOf pts (shOf k)).length (movedAt T k) = true ∧
      ((movedAt T k).all fun e => Nat.beq (SevenPointCertificate.sumOf (overlapOf pts (shOf k)) e.1)
        (SevenPointCertificate.sumOf (overlapOf pts (shOf k)) e.2.1)) = true ∧
      SevenPointCertificate.groupRows (overlapOf pts (shOf k))
        (SevenPointCertificate.resT (overlapOf pts (shOf k)) (dataAt D k).1 (dataAt D k).2.1 (dataAt D k).2.2 M (movedAt T k)) = true := by
    intro k hk
    have h := hD k hk
    unfold shiftOkT at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      List.all_eq_true] at h
    exact ⟨⟨fun x hx => of_decide_eq_true (h.1.1.1.1.1 x hx), h.1.1.1.1.2⟩, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  rw [transfersOk, Bool.and_eq_true, decide_eq_true_eq] at hT
  have hcancel := moved_cancel pts (isOf pts) ψ T hT.2
  have hM : (0 : ℝ) < M := by exact_mod_cast hT.1
  have hmem : ∀ e ∈ hitsOf pts D, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    have g : ∀ k < 12, ∀ e ∈ hitsAt pts D k, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 :=
      fun k hk e he => shiftHits_mem pts _ _ _ _ (hS k hk).1.2 e he
    intro e he
    simp only [hitsOf, List.mem_append] at he
    rcases he with ((((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he
    · exact g 0 (by norm_num) e he
    · exact g 1 (by norm_num) e he
    · exact g 2 (by norm_num) e he
    · exact g 3 (by norm_num) e he
    · exact g 4 (by norm_num) e he
    · exact g 5 (by norm_num) e he
    · exact g 6 (by norm_num) e he
    · exact g 7 (by norm_num) e he
    · exact g 8 (by norm_num) e he
    · exact g 9 (by norm_num) e he
    · exact g 10 (by norm_num) e he
    · exact g 11 (by norm_num) e he
  refine combineAllT (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => ((hitsAt pts D k).map fun e => (e.2.2.2.2 : ℝ) *
      (‖ψ (f2OfNat (getDNat pts e.1))‖ ^ 2 * ‖ψ (f2OfNat (getDNat pts e.2.1))‖ ^ 2 *
        ‖ψ (f2OfNat (getDNat pts e.2.2.1))‖ ^ 2 * ‖ψ (f2OfNat (getDNat pts e.2.2.2.1))‖ ^ 2)).sum) _ _ M hM hcancel ?_ ?_
  · rw [sum_buckets (fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2) (hitsOf pts D) hmem, hitsOf]
    simp only [List.map_append, List.sum_append]
  · intro k hk
    have h := shiftHits_le_transfer pts _ _ _ _ _ _ 25 M (movedAt T k) (hS k hk).2.2.1 hvalid (hS k hk).1.1
      (hS k hk).1.2 (hS k hk).2.1 (SevenPointCertificate.shiftRowT_of_fast _ _ _ _ _ _ _ (hS k hk).2.1
        (hS k hk).2.2.2.1 (SevenPointCertificate.fast_of_group _ _ (hS k hk).2.2.2.2)) ψ hsupport
    rw [← isOf_getD pts k hk] at h
    dsimp only [hitsAt]
    rw [← isOf_getD pts k hk]
    exact h


namespace Mask13ADBF
private def pts : List Nat := [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 15, 16, 17, 20]
private def D : ShiftData := [
  (unpackInts 65536 19903 81 0x51874bae0002000000000000000000000000000000004dcf4b0a0002501752c1000200000000000000000000000000004dba4db6450ba7f400044d344d5a5448adad00040000000000000000000000000000000000004da74e4c0cab00034d5056290002000000000000000000004da84cc600024dd347a2000250ed0001457c00014da84e3e3caa0003000000000000000045f600014dc04d9d000200005be900014dcd4e9e3ed900034db34d17515300030000000000004e2100014e710000000200000000484488eb00024dce4ec1584400034daa4e6847570003000000000fa900014e264e0800020000000051cd8cf0000250d13cf700024eac4e7d00024e394382000200004dd70001499f0001000039e00001447200012c09000141cd00015bed000152290001,
   unpackInts 65536 30743 81 0x781c7821786077236fbbe27700067818c7e80002782078137a44e0c1000400000000000000000000000000007848c7c80002781e78137b76e59800040000000000000000000000000000000078d312aa000277fc77cf349c000378187828dcdf0003780a7a30ea9c000377cd78fde31f000378297982dc6e00030000000000000000000000010000cd820001eafa000100007b07ec0d000278ffe7b50002000000000000782678bb7897775ae44800057825771176247aac0924000500000000761dedf30002e6eb00010000000000000000779d77246ad1e6d90004759a736f781c0ab30004000077c522fa0002e2530001000000000000000000007519665ee32b0003725476140aa9000378cbe2a800021990000100000000758509e600020000000000006c94e70b0002ec540001ed87000100000000e398000108f70001000000000000,
   unpackTri 131072 9 0 9 0xaf8ba1732bd8e341d0d1b57e4521e2763d1ad7576fca20669979a558da2ab026443f3786a95ef48ba781aaf98bc023dba659a7775b84e8cd0155e7d1208b12f5086e579b05e99bbecf7555cdd27cd91ffd4f6b9f653fb49411ce4aa65caaf86),
  (unpackInts 32768 12450 100 0x5e0cb0e9b6400030000000000000000000000000000000000c35183e2ef93ff20010000000000000000000000000000000000305c60fec1b6cd5000400000000000000000000000000000000000001850b298523e000d842b2a40004c269872c1c70006000000000000000000000000006240f76c0012f655734000985630b00ef8000d84631157c22000c00000000000000000032b00002c3cdaab80025ca73b7000130966e8a000986cba9b0004c1d9886ab720006000000000000000f6f0000b0ddacb600099162f3f0004be3da37000260dcc5ac00131376374c7b8001b0e26150cd44001800000000000000414c0002bfcc00000025ececca400134dc0002c0c209f8002639ac81180c00036140c1c5b000003000000015b100015f0400058a580016ab600058d58001630ca888001304e732600095ec0dc00004c111c388002000000003970001941c00058c0800167b60005cb780013f0a000571f8001c81c00056cf0001,
   unpackInts 65536 30837 100 0x78a77865e5010003785a77a307740003787679d3787a0cd60004787078a77c22ea810004000000000000000000000000000078797882780578787e3764020b210007787778ad0e2e0003787d789581b80b090004786b78990814000378ac79ebeaf2000378c578eb11710003794a789000000003784e77ace174000300000000000078507c110a43000378b279990f84000378530ace0002779ce33e000278a40f8900027ae7ebe80002782613a700020000000000000000000077f408e1000278e80bb0000278ca15e000027838e192000285820e1000020000000000007874781c79b7777a961b02780006000007fe0001df7000010af20001153d0001117900010c980001000000000000000000007850787f75a27b82e767000577a878507c957d4808eb000500000000e9be0001000000000000000000000000785a7258821ae5a9000479c6797b95b80cac00040000073a0001000000000000000000000000000071f08591e64700037d0c75040b7500031596000100000000000000008fc80da100020000000000007652e80a0002e35100010000000000000000e5af0001087b0001000000000000,
   unpackTri 131072 10 0 10 0x2bc0a74aaafc88ddb4d7e95f914078a1b34e46558052e179c1351db2032aad769fe2ccb3e5e2734d298c92bdb65c911ab8a15ccf47299ff36ec57d6cc28e92b1298dac1fcec0a62db3a6257b455d1635ff2a0fa38455aea764b340593e12bbf6852d31a0a533d06aa99b73b0b98404f0ae26eaafa9),
  (unpackInts 65536 16307 81 0x3e6141602d4c0003000000000000000000000000000000003fab3eaf4e6500033faf3f7d3fc743be000400000000000000000000000000003ec63bd6000241704de500023fc539140002000000000000000000000000406a453275d900033faf3f4641464c17000400003f9b3eef3623000300000000000000000000400740c2000240d243dc000200003f64443a00023e8e3ec0000200000000000000003f894635765c00033e702d8200020000402e3ef200023fd43f930f4400033ef9491a0002000000000000436600014493000100003f51000000023df000013fe640f7000243890001000000003dd2000100000ce100010000469b939b00020000494f936900020000000035800001177500013f17000153e000013eda00014fc6000144300001000046340001,
   unpackInts 65536 29924 81 0x74da74f971a2772a787ae0a9000671d0ed4d000274fd75d87458738ce39a00050000000000000000000000000000000074cc779273027615e435000574af7b8f0000000374bc74867519e26a000400000000000000000000000074eb1a0e000274e074c374e6df38000474d7ebb8000275be75fb6f9e08880004da2a00010000000000000000000074e274cb15a200037907711271aee0da000479ad0ae7000274fa732304880003730b761ae2460003719502a900020000000000000000000073fa753ae06a0003cc50000174ce73cfe7b10003793ee312000200000000000074e8734edf110003000074ba0edf0002727be1a700027775e4490002e5dd000104bd00010000000000000000000011e3000100002b7c00010f5d000100000000000000000000000071d1d8750002df4a0001e3c100010000000000000000ea06000100000000,
   unpackTri 131072 9 0 9 0xab629e78abe4235afd221579bc478e67f56b22574ccb6464a174409b02b2bf0224a736f19001cfc064cc8aea2989a4cdc67c2710b7a05ad3e055f2f8fbaa867cc19a663b182f9ea1bf1995f9142819159752fa6ca32c0799424937aab78af3a),
  (unpackInts 65536 30384 64 0x76ab768c00020000000000000000000000000000767f7672a35a0003769c74270002000000000000000000000000000076ae76f7000200000000000000000000000076c4725500020000000076aa81c20002000000000000000076a07d500002000079010001769a769c2f620003775677bd00020000000000000000727300019d4900017689a4b4000276b477a70002775a788c0002000000006e9c00010000768f0000000277da00010000000000000000749300012f1700010000000098b000017e1c000184170001742b0001,
   unpackInts 65536 30524 64 0x772f7533ef2100037736796be6d40003000000000000000000000000000077263da800027750772c1d710003771b76c37612df7e000477470a30000278b9dce700027831da220002000000000000774076f114700003773b2605000200000000e6cc00010a0800010000000000007733770715210003781a000000023a2e000177237734e0860003e4a000010000000000000000767bec5a000207f9000177321a73000202db0001000000000000000000007670059d00020000000000000000000000000000000027cc0001eb13000100000000000000000c05000100000000,
   unpackTri 131072 8 0 8 0x57e3c0c9d5f653549d527abf2277b56d8babe7ab8da76094998c020461e15f8527629e27f06ba074f252857dd74fa6a0d5206fd281cd92e5efeafc89476c57b26ae146daabe0503a30358afb1),
  (unpackInts 32768 1163 49 0x50a5bb40008290929e0004000000000000000000000004720872000822f063500040000000000000001004c0c80020000000024503d563e8000c00000000000000000083734b200008244050d0004000026d0a5d000400000002e1100020003f92000100000000000000009ac000448a00010000b49c00096ce0002919c0008000,
   unpackInts 65536 28678 49 0x701a70e9e58600036f567108de0000030000000000000000000000000000700e6dc0d77600036fe5e4c000026f08d2f2000270a606cd0002000070046fa3d4a1000300007052bd7e0002d28900010000df0300010000000100000000000073a8d79d0002c5bc00017055e4f30002dffc000100000000000000006e84d997000200000000000000000000000000000000d9e10001000000000000e1e7000100000000,
   unpackTri 131072 7 0 7 0x57e4438ad5a7b39eaa997abef65e6f4bbbc3f725586680f1860ac4352ce55eb1beadabbdc5172ed6f461357e4515428d8537138851ca9ef8f82afc8),
  (unpackInts 65536 23167 81 0x5a435b730002000000000000000000000000000000005a6b5ae46ff900035ab65a1c5540000300000000000000000000000000005a7758f500025a745a5a688e000300000000000000000000000000005a70565f000258957b7200025a8063cf00020000000000000000000000005a738d1e00025a6d560f0002578500015a775abd6f320003000000000000000000005b0564f700025a555ebf000200005aef5c2400025b7a7abb00025a395f2c000200000000000053650001608000017e1d00015a7e5a280618000300005872567a00025b3b0001000000005dbf000100007a1200015a5c572d0002575200015a51464d0002000059ae57ac0002000077ae0001000058f100015ba5000100000001533b0001582c0001a04f00015fb90001,
   unpackInts 131072 32403 81 0xfd287eab3f5d9f729d0e200053f389fb7cfd721031000200000000000000000000000000000000001f928fc92f8fc00019fb05b28600023f5d2007c2efe00033f0d9fe8820c0000300000000000000000000000000fd147ea53ee802f8800087e7e40448596800067eca3f6f1f481e1c600046d6f0000400007e803f82b9b8c00067f4c6ebb800080000000000001fc3c927a000200001fb7a025e00023fd90854400047ec13ea3bcf5800067d0e07fb000080000000000000000100587d3f40ac8585800087d6e78ac80008fd7e7d5902170000cfcde332700011fb401d600002000000000fbc27ecd05588000c000000000e9e80005d02400013fd007a440004dc0f00008400000020000000000000000000003f96823c4000400001b910000410a00001000000000000000000000000002db80001000000005e5ca00010000000000000000020338000400000000,
   unpackTri 131072 9 0 9 0xafc39fafabdb27183126a57e458516bb0f2b4057e445d3a98ed498bd56babf226633390e96baca342770eaf7eb21ecdf1eaef29f34960f56cdd5f8b934890ddf1ff2ca8714d8a088c8e815f56fcc693c7d25be4969231caf08e8cce195aaf6d),
  (unpackInts 65536 26669 64 0x68466837542000030000000000000000000000000000682b69100002000000000000000000000000000067f97301000267ac6079000267da6b6a00020000000000000000000067e160780002682867276d2ac8f10004686e6ddb000200000000000000000000687a67eb92990003681c6ebf0002682745060002000067af68ce523a00030000000000006a0d00010000000167915ff7000200005ee200010000000000006ca7000100006a54000169771974000200006357c6ca00020000000066a90001000036b6000160d7000179290001000064c5000185c10001,
   unpackInts 65536 28507 64 0x6ed76e866e500a8f00046fb16f4c71a16ec5d44f00056f836fe4044800030000000000000000000000006ff46ee90000000300007159112200020000000000000000000000006f7a6f9d0a1d00036fc16fc9d65b000300ab00016f4d6f50095700036f1e6f4e6fbfe852000400000000000000006d46712b09f30003704e6f07eba900037008643800026f270bab00027020e14b000200000000000000006fda12a900026d0307fd00026dfedb5600020af800016ae90001000000000000000000000000033b0001e9e700010000000000000000000070c8091f0002d4c90001119d00010000000000001354000100000000,
   unpackTri 131072 8 0 8 0x555054aa55f9150b99a9fabe8e82775c8ea890abf222f0f62809e8f54419533353b5a4c8cdc361de965a857e44fb5e290b4f79c1e652faac3b8afc8a883d9111f44154da9de4da1629d90a493),
  (unpackInts 32768 7434 100 0x39947538ea0a47600080000000000000000000000000000000000e4c99d000040000000000000000000000000000000000e7f255d00047628dada6fd000673c4e252f0d00060000000000000000000000000036ce7810a6680033a7aec2c0011cfa47880008e7d9d0838ce7f4400200000000000000000000000740cf1132a5000674b0dfd0a3200067484ffc9dbd000673bce8c9ff300067460eec21b900060000000000000000000dfa000000040000e531cec00047644f0380023a26741a6d980030000000000000000000775115780023f080004ea41b8c00046fe92c2000236b68a71ee3800337940004e7d13ff000400000000000389c0004f9735fa00040000e7faa7300040000eea467400046d2929b00024ca673f8001000000006b70000ab930002743e50b00023e3e63f0001227b00026b34000a16d00020000a39800100008120000c6fe00026c0c000b21c00029f9c000b913000338f400080003cc800050de8001,
   unpackInts 65536 30321 100 0x76d2754406b2000376f37608e5f60003766776c974c273b2079700057660767e767b715a80fc72920684000700000000000000000000000000007660771fe11b0003766c7660766805030004766b75f7dd1f0003764e773373ed7d6c889209320006766c75c777a3ee3c00040000000000000000000000007773e3d10002768a771815960003768c7675774be3e70004765676510dba000300000000000000000000000000007711705579a708de0004769976310b6f00037656735678e2591c0b2700050000000000000000000000000000000075940e71000270d57ee507f30003760c7799e59e0003768b77f1e450000372d17cc07c8e0a0f00047739e5580002000000000000000000007676763802180003759fe46a000278670d33000275eddb6a000274ea5cf60c4b0003000000000000000000000000da6c0001da4200016d9e066600020adc000176f20b6e0002e3ff000176a2056f00020000000000000000761d02cc0002000004d1000177a1e40f00025ab6000000020eb3000100000000000000000000dbc0000109bb00010d010001e159000105f000010000000000000ce3000100000000,
   unpackTri 131072 10 0 10 0x2bc466984afc89a54d0739573d36679243cec1d5f572c72a49cd723274acaf7c963e4dc4676bd422895fdabf2277871cf5a42e4d50a52052775575d5025e74473b1f977dcda1647ed53e657564bdb67072fd5ba55cce7468db954f894c82bb4e7aad2fe9a133cb432776f482d8a0a5188aa2b2af7e),
  (unpackInts 65536 7704 49 0x1e051816000200000000000000000000000000001dc21d924b5e0003000000000000000000001df93dc7000200001e0827b20002000000000000000000000000000000000000000000001ecb510700021dec019600021e001b690002094c00010000000000001c52000100001e2b1f49000296fd000100001e341cf2000200002522000153020001000000014dd600011ac4000100000000,
   unpackInts 65536 28760 49 0x705b6f5cd6f20003704c7197e626000370606eb9d75a0003000000000000000000007129d95700026fa91a8c000200000000000000000000000070596fd807c50003000000000000000000000000000000000000000071dfe5a900027006db9e0002704ddb08000200000000742ddc4900020000706c0da6000221dc0001d3f90001000000000000e1650001d3100001e2640001000000010000dccf000100000000,
   unpackTri 131072 7 0 7 0x57a8d37f52b11163ba3d0aba6299cd7685a4622bf2206ab370ba17af3cd95f915805c2f3d56b633573f6c57e155d7e14d7279adbc8cf8126250afc8),
  (unpackInts 32768 11127 100 0x15c2ad9f5120000c0000000000000000000000000000000002bc0626200095742bb368fe000c000000000000000000000000000001599ac485494000d5c72aac0000000d5f5ac5d5444000c00000000000000000000000000aedd5d200024fe8d8d80012be95469047800180000000000000000000000000158f13400004ae7d593b9e10006acd95fb80025670ac1161300035642b18da5a80030000000000000000000ac0d5b200025716af4400129354d2a00095a7a9e60004ac295eccd860006ab7157780020000000000000005723e96c0010000542cdaa80012b9e0002b0a55b9babb0006000146a8001000000000002c570002af6625e000254d886e40012b23652000097cd800153ba0005565bf0e0004b01400080000000b2ac000a3e90002bfc0000abe772b000090ed8001559b17d00010e210002aee9425800200000001d0180018034000400043e300020001c020001813a0007e698001545000058390001,
   unpackInts 65536 31586 100 0x7b4b7d257b640eb400047b5f7b5c7f357c3be48d00057b6a7b82115900037b617bab7b5566fc9e18e3b5000600000000000000000000000000007b657b5fe5ca00037b577b677ccded8900047bc57b507af1e90000047af47ad67c2ce87300047ce17b417dd277a7e8bb00050000000000000000000000007afcee4500027a67763f0e7c00037b717b4a799411a700047cba7bd5173a000300000000000000000000000000007af97c29e12300037b7d6228a338e93700047bba7b527b2d00000004000000000000000000000000000000007b871317000275250c86000279f97c4ce96500037c447b7a097000036482a2b0dd8f00037b52791f07f800030000000000000000000000007e2d7b07e4c70003066300017caae41a00027c3c1871000200000000000000007bab7d5fe9dc000300007b49b7b20002df1100017b0ef7230002ef350001810ae998000279f607f900027d3aea5300020000000000000000e713000100000b4400017c0013f70002f043000113510001000000000000000000007e1ef4c30002b8190001ea45000109d1000118180001000000000000e015000100000000,
   unpackTri 131072 10 0 10 0x2be727a34aebaa37a4ae815f7d44d59625497115f912d2c9c23cf266a064aeaa95164f1de8a7b1dd89d55abf160f8b3b6ba9584478a67e5387957d8ca412616129019b41ce6528cdda14457e34cf4e963925a2a3d3cb57639194a88a0162bf2345b331e797d553bb67dcf4657857dbf8e63018af76),
  (unpackInts 65536 21190 81 0x526051b652b1000300000000000000000000000000000000000052ce0001000000000000000000000000000052d5516d000253145ad8000252c953c850a7000300000000000000000000000052f44ac9000255945286000253a1591d0002523451943e6500030000000000000000000052b45b4a0002541b54cd000252c9591c000252f752a12c18000354690001000000000000000052b6000000025bb40001523e2417000252bd5573000254e8000100000000000000001f1b0001535852f4000252a2985b000252995155000256ad0001514536ee000200000000000058da000186790001516e000152f14c6b00022e4d0001506d0001535853a80002000000005477000151d100010000527300015e4700014b1400015846000114ac000152240001,
   unpackInts 65536 30594 81 0x76347384ee6300037792da760002777074db74fbdca3000400000000000000000000000000007727775a773bef790004777d77d0ed3b000377777616e9bd0003778e7737027f000300000000000000000000000076507a44dd3d000377df76ff7825789de664000575b8dfd300020000000000000000000000000000789b78d376b90eba000476dd776e7766e442000400000000000076f37809e59e0003000000000000000077f3df330002786176ebe0a800030000775ae933000277e0763400a3000300000000000000000000c642000176d9e823000277ae2f1e0002de340001773424be0002754f0000000276efe2860002000000000000e6f2000100002912000175cb0f3000021d8300010a190001000000000000000077fddf750002f0370001da740001ec5f000102d6000100000000ecf2000100000000,
   unpackTri 131072 9 0 9 0xafc18fd0abf1eaec71bb157dad436646814fa35537ce27a5b3f36d49a81abef9904f247896c14f512961eafc895c9df431bfcb4220a382deda55f91858593995b4367601c3b69926cd71d5f911a36abb5497c24d032d99c874c8f4e3222afc6),
  (unpackInts 32768 2094 81 0x27c440f1098000600000000000000000000000000000020bc23b000210422020297800300000000000000000000000000098d054200084248000000422343af00020000000000000000000000040a08410d04000c1690daa000421ec5c48002102c20a4001000000000000000000000001fb047100020f780098001086e0efcc5cc0018000000000000000000126000045ca800102ba000441d08b5bf42000c3f4af47000400000000000000020ec00080000fda8118001237a0002121800080af000220d4460800200000001587800111df8488001082664ac0008000095200021f1cf388002139600040000000358e0006005800116b800040002ad600021950000800011e600044bf8001,
   unpackInts 65536 30432 81 0x76b8764774e9d6fa000476dc77f1e57d000376e576b1d509000376e176ba76d07a07e99e00057658775b77d30224000400000000000000000000777275f7f5b6000376493e92000276f376dade72000376d876e9798eee8c000400000000000000000000000076d176b2d3d0000376fb76467587e490000474dadae00002000000000000000000000000000076b02342000276e9fa39000278287561e3730003772378d6ec28000375c879d800000003000000000000000000007584e5e90002f2b7000176a7dbe3000200000000000000000000000000002232000148cd0001d57c00017563e74b0002eca2000178f1dfed0002000000000000000079a2dadb0002000074f30fe50002768cc7170002e62b000100000000000000000000f5bc0001deb8000110400001c1490001000000000000f0f8000100000000,
   unpackTri 131072 9 0 9 0xaed4af26abea66f6505f557e1d8ce356d3660957e3cb06696df39e3b2b8abf224c951d31aa0ca581e46b2afc8997a48d02800134458821de0f95f8b3d628e8cc7dd64947521fd99d552a55f91464a92ffe36fe3f7bc55fb110c57c60d7aafc1)]
private def L : List (List (Nat × List Nat)) := [
  unpackLow 65536 48 10747 0 15 0x5ad126fc220d1945281626e52dac26b324a97df2268c205021c32486221f5ecb26562f9a7c04193416cb1cac1df0216522572a911dde232a22208b041b57112919681dc4217a18d620132bf42525213c1c87221e723327a7254d700d1f791fb520ba2ade271d229d1e6b221d87af177817fc1a8723001db428302b4b2296223a22208d801a081589209a20fd27072c131bfd23b8221e8d2b1b9b17031c47251b2bd61fd123ef221e91bc21121be62260207922552028221f91d7223e26d3202c1fcd2346221c8efd23752214221f23b4221f64c22a7c2af77bba221f674a76c42064221e8f421de4221f91eb2221580d,
  unpackLow 65536 48 10747 15 14 0x4d5d0f3e245f1d4a0bca2ada231b269d6c3604132a7021b72910250b1ec91f7c1db62e8818061c5115361e2a1f0c208e2328244e232e20051d5d4eaa1cb4298717392ba8557e14651fe5250f34ea388227f7364c2a5b38a264fe223c0fec20ff200e1e26271625452ed0214c1a182462206d5d072b6f204e27df2820224f21d922bb1d79242723882eb01eb63f7a29b246543006242777b020df19cf220e25032a062596287e2f655a921eeb1cbf18ed21ad26f8275e242223332582170725782735310830672bda7ae714da23071ed724b426d42ac22337280c2b2473c526a730ab3687110308142ca3291921fd1d32250e346d0b1a223d163e22a3172720351b231d1c2708253617141e3e228a579a18ce288429182b681ad92836286f299d1fb421b42dc63eef27252d197c091df61a6f1b38317a1b912ab31b2e1f2d6bf6160626242b26205528a42299352d3d512ed96eea272e17b822bb1d0b222a22221ca427bf2271232620ca1eb655e9285323371feb1f731d0628541bc335762d78292a289127942c2c2752894922942afc217b26c12203273483ec113730ab25b92ae1262c1f7a203521ae2bd7211d1d39214e4a802108282b231629a01e622103202f8088279b2f56295c24fe16a61cb311d62951156d19f31a271fbf1f77248114c6265920c325d81f3965534153271f1c92361d268329d4253b2fb92c0e30ad29b42c9b2cd327e546bb74ea1d2f254e5d4e1b011df02bac301b242b242327e429b4269227d42c6e29e827b14d2d762f1f5d26b16f53211b29ab29f42d882b4b2b831f5028a927572ff127ff36683801274577ee2c5a4dad2ec71fae2107206f2c222e5f289f28b3294024d532e62bee2a2328043e27,
  unpackLow 65536 48 10747 29 13 0x365b203f23552433309126ad1e8a2999269b32ae225529b623e7322c2cda28382dd22be82c57266a3a71319e2caa2a3826d2239f2ae8335531e92e0627022aff24462c1a243a8b3d1f4b28ce286e212f20f221ae4ac50f4024562b5b2ba52f4529b8314227cf15f322b61ec816c3210b2c28251b263e35ef32b83c17219e24af298125f3210725c6134229c2310e46fa2b392fc0721720ef1dc72551248d31f81ced260f29e7451725372b971d111c01268f236a1a4920b833d81f3f2e983e40203948ed10f72cff17ae26b627f91a2c29f928772ada1b26231b2ba024fe3038250e70fe1a3c20c51d162087245a34e921901f5220c1464d1cb4236d302921e4320e21641e38261c331629a923f946622e4b5b9726d72b201f9507c900003c4018e0242e2e361c5f31be0dda22ce19911b9d1dab1a86239621be270524a61ff2233f1e3a3c7b2641245d1bac2cfb1b532a872da527f62b723a1b3063438e1b7f25201bee29522bc7279921b5285c305f2bbe2f3c221f24b72975284b7fcc185e21311f6c1f1a21ff2f811ff026db1f4a49212a5e2a321fb33571316f24c329b51de43d5b1a7f45bb27702f4754f70ea62303250926362db12a5c3e053ab622f561ba27ce10491fb01ea8223f22a0225c2a6d1e13215320952e2b48232f3f1c1f273631a6366f1fb4148827442245274e262a2b0b2b091e002c8b2f4b214c2efa2ef026c52e8835c8231f23957f7f1b3519931b7824171cd92ce91fbd1f6d1fff25d73fb520cb2ed62cd41c8a290e3ca2185128451c21181e2e39236a36f279730c9d24502d4126fc2aa425fd21c514fa32d91120151d1bd91d6112ef20a627ee1b381fd022b11f4946e8173a2d5f26322f462c422d5c272f23fe2c042f8326043ab126152f421c201fc82f8b27f63a731bce319f25422c1a280a2a852b0e2bc584042e3026fe21081ecd25ac50432795152d289b39480f0b2b1e191615511b6027e5277a09bb278225d7217628231fa527d0273d29da26222e662fd028ec75d122a721aa2b6b229721c8248320ad4de81f481b6027bb1ee42573255b2b9e2ee7314a2f6c218f22e13ed826c316082a232b782e562b2a26292b332ce8287e23502be0283219db4b757786294e245951d9154f34153bf0257f1fbd3575230d301a238832d22b9c4d0e366a403331fa26a6265f283b21972a082d8633d8366729ae2a6f409d2c3e2647715c28af47e82a382d46286128d026b6296e220b2a4628d62aed2a43394c1e352c6629ea317c27bf298a29ee29072a2d2aac295628f32e4b318e28b52d474290,
  unpackLow 65536 48 10747 42 12 0x17a82a1123ab2dc530b328ad28851df527be2a44206925ae3052363c1d6543e735991d521e66327e180f242b142815f42c69208c299f066924e625d7261d2ad61ba232641fb222f8289521e52fb3261a6f3a27cb1d052cd7273b1de822382a7d2ef11c6b2dbb31882c281d0329d02306288a2cd131122c2e265c271125f21be12c0929672cda2ee23382345b444a1c8f20c7226d25692ac426f528d6209820131dd22eae2863296526a52d9480071bb823ef21ad24db1d64223f24ed29b7230f338e19842a8d215520d22c393889419313a02e6b36d422f330ac26ef3518241d258a2a00288012bc392d310f21425b8d335b2a0e2f61083305dc349f14f71c1824fc27f927dd134f361516ab1e8c17ec2056243a1d7c2c8c2e421d27226a2345336025f728e22b12312c28f52aad1cab23202ae7232c28793273321917c921e324ff281b2e161de72e5d1762293721932bdf2d021b6a241e3385251423ec362924a726af37cf267d33cc798318e316c41cc925dc20d625371f7f247d23f31ebd2ff924a3199b2722241a21032bfa2aaa2bb422371dd820ee2e3626922747336a1ba121dc1eed259223a93c6431e229fd2a442edc2d142e932c7b15d0360426d533ab2f3028c5215840b829d1299275b623031e8f24d21ff3253d1ff227fc1a08157e2ebf2c5c23b12a2823c729ee2799284d24b9218a2ba630302cad28642517351b254524451d382be01e0129df305d2ac72f043a03297e319625be2bde37152a0534574f1d26c132d87aaa1adb14f71bad1bbf1b1c2c771d782569228e244c3ad12a3e3d6125b621dd266d3588398329432ecc382d200d253926713e22306b1bd51b443115235f2a4b25f01fdc5d4926a61e5213be12da03ce36cf1e902c3d25f933751bd50fee259b1db41b6e1c8b1cd829051ffc13b8297e1cf0253a1e44477718b320f015af24f71f5c3166252139f0258e2ed22eae1e102b8b163f208e20f9334631a628c8187720a427cd2ea11cf23dfd1dc8366323632318356c29e82ffb35412f2828072190247f28702c5f20ef746c266c342d1eb6252c28682c7d27352d04284a2fe524092a5c15a6186033c11d7b344f3b2331be39e229e32edd2ece2cc738812d49251a293125721f112793753533c024761b7920040ddd188f1550234f182518811bf018921f4523fe248d270b20cf23e12dae30a929293c1c2d4a15573a6928782cf232c2229b2f8f33f927ee29b33a9131c9213e2ef43157285830382b1a33933a1337572cc51ec7291c2b0a1fea299e3f122ffb282024362b4f2c2830fe7e30235819cf254f2249241c275b353630222c4d32663427308a37633100258e32172ae230a923c737b51e0840002e4126fa2af935b1301925302ecc28902c812612349534152f881e912b9627a92bbf29ea286e2ae12b7a23d92de8440a16b8307d7f361fc1368c24fe298c2d762bfa2b1e199626aa2a3b284526af2a0e26a02f9a28381c6629da2d702684286b300326392a54270d2bca275d245d35b62d4128e9274e2a172a6f2ae92a5124452a562a193269285d29ef2b0849b3,
  unpackLow 65536 48 10747 54 11 0x37ea17b1279528c0294733e920402d0025790df81f762cb71fa21e953451241e39892e2120fa2e461d6a2f903956277b2efd2a171c0523de6b8f2e2b29e624232290100b1b2d135218571d3115e220941d8f230a23652ff71d6f228b1dce1f6738fa24bd1c20111e30361aec2d5525562a6b373d376714852be93007361a282222451d6d2b801e3b333e35512b626059202a1cc027b51601088f334121c22fb41f382141177e201931ca15a9153018cd20d223421db1271b2aff1ce81ccb27252fc73a182900331f2fc1373b2db822902def29531a5f355f30f8372507d31a19213c1b4318e9252a3c8b14dc1267278a15ef228a19202d502a3d1d531e111d2929a32cea27db249f341671d919081aa21d8727042377256f24d92509219226a82a60241c2f1930722fc3313f2792327a2cc42347340c2d66353b24aa200724f8226c2e721d1a2931449330272d631df231f85dd022b01a2e23b222ed2fdd2878324130782b1868ff23ca0db11d0a1b2e1e171f9820952a5b238622421bf4249f27e82d592cb8321727281e162d542e212df628d82ee041b925e12604184133932432334129b6270d3d281cee347023f73339480025db1d51271c2be23bc02b6a440736d4231965362685113f182f1da822a81c5c1fea254d2c271b781f66213d2acf2b7130fe2bd91d9e19da2c04246c2b25382637d320012e9a28de3b371ad723381af6363a1c9b3a8e2b8131545aae15d01a5e14b110e40b402fab16cf3165199c365021b914d213791ae81b312a841e21257716fd2199261f1f5822cb203930832b9d1f3522c82ec025cc36072dc13a3a333524292336258327e53047254c15282b222a002cb6375f25f4413f1c9b291c22bf29e534222a5223e027b4345525c6288331b124fb28642c9981b61bd41e101b9521522f9c343e1f031c4522382d6b31f22a2f1ac1310521e32647271528cc1b9a1d0e38fa12571b44387f2bd4341923bf35293c1a2d4b36302b4728bc2ad52ff4252928d872dc2a392a4d2d19268b0bf922d11298242418bc1a411e0f1ceb236c1b8b22311c6f283b22222c79282d3a771b5032441dc43a5221a029e127cb2ac4317b2c7f2cfc2ab1273f2bb3305c2ab937ee1f680b0723d51b811e6a2f23259c2e190ad92e231dcb2a5c3aa323ea2d102bab22c22d0225b82d8320887a771cb8218520912f6421962524214f15252bd528a731ed284b20f81dc52d0b153f3207280a2fd039f52759260f2e9f314316ba2d81351c1f43302428590f4a3ba33c7c2f736a9406d92d5f21f32e4b272c19a025ca121322b918021f571bb926d82472229725352b9a1fa0270b24c225aa1c1b371f288a29e02fbd2e7f2d8e25402d472500228d357f25042e4c26d42fa1337433e2254328ab27772a1b2d3e22cc23b02ad52f662c09250b3551278433f32cad2c472b2a2ecc2b6f2ab427c72b3b296325a4252127f229ec2b78431e,
  unpackLow 65536 48 10747 65 10 0x225f396229cf19b219202ba11ca8274224621d381a622e2b2b4633162a8334ba1ea43a47212b1bf630b334542ae9283925b615cd21332e312707245f2b56273034412eaf2aa12cc343132cdd2c4079c01c441f561de525212ef122de2204231f29721f7f20791f7b27b0239f306d340727dd3151357229b027a222cc3e9f1ef428c9296222380f5932f03e0b216953551f731aa11f660d8804d12fed230633ad1b9e2f5d197f123728dd15e6179a11691c0e279a1cad309a1e1e1b8c203d1fe82ef22572266230ae2df422362f2c2c0f32ad275f281b1c5b262c2cac2ab31d41203f2e7c2bd62f9d29642a85342a25a022ba26b029252e1824cd220032b733fd2b452e9e2f79235724cc28dc89531aed17bd1daf1d3f26a02ebb1e66240d22e82a5534f620362063247122fc32843af71e8a1c2d254d3280128528c622982b7b27a02bea22611b6326334b1127f520b33c8117fb2d592d022d1b295127c92c20300c2e2c2d742fe8482028192b666f1720d923171feb337e2616201a1e77222527152d692baf27d3220e260f31f91aef31602b5d18b12160267d3db72301400d28bd2d6b29f82dfe17e819b3282510ea2faf1a1636d30c38235f1cce1581241a1a5d341c20c1280029f228292b3021446c6722461ede26772463223f264429a331ab24f2200a263730af20781eeb1d3f202a30462d092b163bc73094216a2dd52ba91e82310337461e4d39ae2e9f1d0822db13292eb070390f62301729f924482235155620cf3d3324401b471ac41a2626c81d5324eb2aea30d01f4a2724217626d140c7269830a624842d0320fb1c8c21c32cef1f06384330d42bed236c09571cfe1e062afb37b536631ae8152b29f31a0a2646307425d02b3c221b111f1afd2e0f333026a128d33c952db42a8022f126a323b772b925f2283326cb27bb2c2a2c61294a2ab930421f1d2c692e4e39fb357f231b36c72fc00bd53a8e361e3645342921172d7327a824361afb25ca34042d7e2dba1d342e6d269e463b2a8e1a0b2a4930dc1c562f292635381328aa2af5278c2a462c7f276d4cb0733d1f9b2a9523811f492e4024c42b5c29e230d12c3a31963a102b651f202e0e25242ac81d953c35180f287e3250329120aa283e299f411a290926a127fc2d5232ab338721bf265d2df125e62d0e1be4280b296e33b02af22bae254f28d43c147eef1a631d3e2ee62a5134422e06326b28e726c02f362a4b26a732a2259e295019f32c4227642ed231fe2d2b31c827b51e5a2ed122662372221b2ea0262428d0309226d02b842ecf2b412cee2823205928f024162fee250c2a7727812e17256e267523524239,
  unpackLow 65536 48 10747 75 9 0x381437b22ded27b3258a2a8d235f2e1a23cf3d5c310f2d4f30e22e502b7d36812a0f24882d992f1a35ae330d332b69eb1caa270634860df70a444029190a30a922361f1f2e090fb0220d1cc120cd223b1fb11f172089236e17b82a5e1fbd2641283d1a261b9b28002c2f2c7921a82c3223080bb31f652eca2c3b26f428a125121a783132199e23a42a902cc935d2252a2d3523ac3c8e2707230121622b8436d431fe25fa23f0291c423727c026f176ba217618c51e7c29b3217329ea1bc326b42e482daa22a135682554184a2641283d3c86236732fe39d52ea431751baa33e52af731422ed11efb2ee2254830dd22c81dfb5d95226c21b224192ae63efa28353dbe36be29986104252c135c1d5a1b6c1cb31f4c1ce01a4922541e5e2603313f2373233d1b0029f41f9a2860322937371fb126ba222f2cb7350128471d2a2e56312032e326a0217135121dfb16f82728239b1faa2c7526542f422894329c2f5525e1298a37be2b3b1ffa80011e701b21170b22a61ce72b5c21501f12220e22ce2355291229f1309d2e192f7c20a925d51b242d1731da3664304029ae1cc52d962c3b28c52b95391d1f7f1d53140b15312a6e29192430741c10a42b471a5926c71f52242226971ec735d515dc19321dc920ca1da71eba310f2496223c24161c2027e4285d33a32eae29262c753582225d29ce1d7c25cb16121d543866341a2ee1211333fb2890276229ed373e34c40a192cac2c61230e1c985c9e39971f2d1d442d9e0a4f249e0f462dd91b320e28182419aa1bf928aa0b6830fa212a2d4720ec32732d3138302b071d9d2e3732481a8e2aa42f9826222f92207533f02ab53ae139601533203e311d1fef26ee142e0fa717951ee726810f0022ee218c2ebd27081479327d2ab527dd29aa24342e282940690e22241c5b40fa18e92127222636722f2a27e52ced234431d7242f26da246f27e12ea02621266128dd27de2f1c2f5320f425bf2ced338130072b2c2d97316a29042ef824ce26b724b72a3130ad323a2ade28dc29c92ccf323c28c12cb92a2629af2ac72b3b42162d383cab92ef1d2225052e4c2f47214d385e26532a672bc02ed930822cf62a4d249c215d2112274922e22a1c2bb62db82954281731812a4f33252025326d29942adb1c902f77242537b029d2345b24b42536274d2a83247028a127a4270f31a1317a231f26ed3b0b,
  unpackLow 65536 48 10747 84 8 0x38702908261437982f1e31fc3a12226c2aed28d825a136e74c563abd222b2b3933b62bdc341c183533c327c22b3325b12eff2e2624e22a402c571f57288656a019cb26c9355d2a1c2b106bcb18741f3419fa2259222e33e8352a22ec2b7e2bfd25d032fb34bb3b4b340b3e6a26a02e9f290b346e26ef29101b822d49056a2620258d2ee02ff42e18369b361533f1251f366f49b119e01ac125ea21622edc21822f2b3a622cae69db15da10ee182724ce1cdc1ee11dbf256b16b522e6215c25762af12f7d23f7307331c5449420ce2fda202d280633462bc2455529881f1722753dec31bb1c19208a272618c038432c24268d209823882a1637ad28f832992e172a8b27b83714210026b876f91ba217b61cab24bf23202afb1d09188b230918dd19a01dab277a245439a41fee2e71286729a92afb297321b5224b314c2e0521e62af4270825431c0c1e722c4f1b0565822f981912150a08a1087a310c2e502fb229f534f42dd10e1f1ff1133d1fe61a9a1ace25ff1f2e2b6233b718151eb21fc720a12d622a001e6a23771ce6201917dd2e8426522576349237791ac3309a1aad298f183133e337e92a85273c1fc72cdb2abc21b52dbe287c28be2924224728f91ecb288330ce3b1c28bb311e2bdf2dec2a4828867f5224ab292821d71db02bd72806336a34372553255823ea3ff0322e197b215f262f2cf0265030e11a1048f22f562c6f1ce52d0227f6264612f610d21393194c258d147a251f21bd1a6b23ee18f9290c2e5c296d249f27cd2e9925ae702326c81f1726b12d9b232324ec36d524402fdb245830b61d0734dd2d2616042c692712307d2f232bdf36ab372c2de42ea63446251528ec31d932053bd51ac732892c7049771feb1adf2bc833f725822fbe1fee275928bd2d422617268e2e5926c2796d244f258d2a7c2195242f262b2c261cc729872f4925db2bec215026ad2d722e9b28e81ce729cf1e8833e52ce91e8a3674288120611f66249726c022ea1f5332e122302e7d2f06293926fa2cc329393705246d27fd2e2628c72ad127cb27602d012a6529b1297225ea2885382e,
  unpackLow 65536 48 10747 92 7 0x152724962f042f313041287631492dc525351cc52a7528072d453525315528f72e0b2a9429a31a83162f366c296e2edd346023852c152d0c24281c632e852fad36f51c0e35de2a8e54e2229631ed7043206a1a31289020a5163a245723d31c5d2b2e362f27b631db1bb2370a33201b82331f1eae25e32e2123d02a5c28d42d76316330522a182dbb27e828002e252fdf305c2b54428c2f1a287a1fb62901282b297d20a8375a271321a522ae2af72cbb22b9841024eb244f2a4e1e5e1f1f2a4920de25fd23f92f042f23277221bd2d5515b62df31e5e325639a327bd25aa2fe432532702391637e326752e1e28a2101534ff25642ebf70e0087930cb1cdf2c4c226b14e22a10183c1a82131c14e61a4527b31c0222962dea2b942a2d25321b69321f38892ffb2017210e1493131c223c1ea71bec1eb12fbd40e72c55311b20271e6b31f627e739fc26df265421f32acf21591d9c368322a32e022e2a1e9e1e6c2a3f3e462c4a340223df29c028382a5a2572250572dc228b2ddd254a299d2db6162f15f421173167283222d22f552f393c702c002ab1265d268133951dd01fa83fc81f5717ff24fb1cca2d0d24ef2b152cd01ffd1f4924392c193aa8360625dd22153b4e32222a6f2f99229524f525e628ee310e2c56188650776e4425cd29903a18217a267f2bcf2f6b2e6924e02a7d3c18252428ec1d9425da1a3a1c3220921d822548220039672a0728002e4f3f4037f52b3a2ce22d5c325028882c322cd52df5230322892cb027942e2f2dd72a0432dd2b2828b148c1303529e37e35222b27032ae929612a9334912fdd22c83561265d31b432a222211669264d1d50349626ba359c30f627d12ca32f1c297327592cb125dc2f41297129a129002e7e280331892eac295529ad28c32a85274827d1282927ea2ed1285924af29fd27223e96,
  unpackLow 65536 48 10747 99 6 0x292d3ddf2a4d2e1c29d43c0522983a981dfc313c28842be427c220df185d12301b27290c24292c222d9632ed2fac27762a524c19212917542c04234841952d5034be2dbe2b636ec929661877172315dd25aa205421dc207929c31ced255123d5183e2b1c26fd2bdd289626551a2127c41824344021ac30ad3f3131821cfb360134f71e9c3a8c3b1d1d5d2e5926180ef325712ec32d5e6ae50be3279f27393765280827ba1d3114d72e47177d18961b2422c11ad022492b712e52260524f31f822bc12c742b2d2857272222732c3d256630582ce1255827152b1030352d2b275126cf2bd030892ce92d562c7e191932ec2b092bbc2bba2c452d2322541e112ac31c9946f22b252b3a28062a602c7f38fd27e429b3929b277426ae20a0222623492ddb26f12f15224229d734e22cd51e7b2fb31f0528d328b920d0380b3e0a305135d427f125c72cf831a23cb9294e27892a4d346a258f2feb75f92b3c28f71916254614ca21fd0db71dfd15f61b5a1d3b1b5e17352067218e27ce1d26253f273d1e8d1cb418582fee2f132c552ac12b7932631c1622822ddb250e25e8275a1fcf26352fed153526201e741cc428512b05169225e634b727ad283d32c132bb2d3d2fff2a782c4d2a25226a246926cd2bad29ff25e627872d063c297e551bd424ac347a238428142d7628b827032fa13232341931bb2d0a2989267f2089321724102eda3c7f329e297c28d62442244c224e2e7125332ec22a0f25b0253036e928582f2a2c56247c2490277a2ac725b223ca2781307d27d52e6928e92436245d3c3e,
  unpackLow 65536 48 10747 105 5 0x30f72cb41fa91ed133bb2279328d29192d9a2e682cd6196f297d2d1537c61da625ec1e852f4e20e2457123332b3366e71bbc277b237c1bf00a962efd1f7625fe202021542d0d0fe92c9c1476196a1d1d2c111f641c001ad62e3f1a7b1e70277d31dc333232b72fb3294d1c3023af205120a314b7206a2a7529e93adf3806341329ec366d21d4279c2b47369a2fbb25a731ec2af2124c29e06dfc3bf5289623c71f841a791f0510fc1b511cb72111215c1d0f235222a4331e21b0262921fa2bd3382b2f8c206b24af170139a12f181f56202e35d82b7d35282cfd3af9327e3f7d33841ebf458b2eb6201e22e114160aab2a921df127c605db23352a732f732bda2a052f6225f822bf255927ec2eda2ab26cbf1b841fc22e912d1c281f24162c8e372c2fee2c0029a2247d35bf1d12295e2cc029f62dcf2e9f2bce41d732dd362c2b562c672ae1281f295726a935082a1b21152c5735c5328e286c1f613123292b240025a6399f2a6522e8271c2aa42fb1281b8220266f2c59268c23c6252124b52e2d257e361628ee3013318329ef2f35332e2edc27ca19e62fe71dc1282a2dfe2d082eaf312e26d725462b6a256b28db28472b1928f22b8929ec22f129c42575327d2c7527552a38276d27b229752a9c2539298129a831af2a3b29ff283146f6,
  unpackLow 65536 48 10747 110 4 0x2ac132ba2bc228ce18321b492db02dc028ef241925532a352a2f31e22aa41ca02b23260c2d4b2b36327226131aca29d92f9e25432e9f2b382d6f1f0e18d3299b177f43222a742a851a6625902c3b2d6f212c27e07bf72c942d722108235730ed2823287f24dc287b2d112f6f393d2d5d2e483a39381236a41d0c26252d8927422c7a247d189a1e682b1827432b34254b228f277e30522ce9306c3cd2276f2c2228072a222af42ee1275927a52662287c2ab72cbf2c67275c48ee79181fd81cf328333e573445328820dd21a52c4c2f4c25fa31e427fd20641c7323af3157118324f92542241d37852c7d253a322031e836b033ba2eb927d02a3d272641b946332bbb2c22122f2c5e32102b4d219a25ab2ed328ca2633301e21182e26778d2acb2382243a27e23057384431c4282228312b942a8e3706262024ae1a9728442ef1260d2b1437cb21a4245a273225e4263d2aa728d82e6d29e92bc3305428bc296237b0288528f2280326a92ae72c862c122b842cb62f5724e421ab283a2bd33fe2,
  unpackLow 65536 48 10747 114 3 0x2acf26ed1ef524171d1523e6270b2488263f2a3e186b36171d70235e3b1e277d32e430d8325d2aad203a394d29602e9d2464322f20a02a6276051ad3321c227727e916d0124010971c191b5b23721f101b79233a1fe724ff233326c91e2026c22aac26c52ca6221e20a02362331d274b318f299f2b5729a120351ebf26d824632e3236331c523b132d3e22af23a03c513668345e2dd3382b2ca92fce2e943acb24622d451dba2dbf2b73338a2a942ef632922966234e340f2ff726d47e7f2ee822f0265932a9218c3b062ad225dd286c25ee28082eba2876297b213c2b0d306f19db1e75252c291d221d2b6532be262826c12c6825e82a9531502f9521cd283d367c2b662f5228af30b828bd29b421bd31322fb52d2433932b33286a2a3c3789,
  unpackLow 65536 48 10747 117 2 0x29d52cbb36922acb20e121932b562039340025bd2b8827fe25902c20256939c533dc303f28c12c121f1e22390fec11e1180c21c633d90cc525c9198f250d2e71215f2a2b26112b1525ae2450264b294473211bfe1aba35d12abf250f1e6e2392236a27b9309028bb3eab30b72dc7326b32f62afa2e9028fd2f8c21cc2ef12b0e291527a933652656288224bb2adf2a3928d8226a278e2dc82d952d4d2aed25c03f1e2d192536283d2b182bd02b9528d62d542ca92b483202265127a728903da8,
  unpackLow 65536 48 10747 119 1 0x2a9a228a2d372f032ea22f611d8029c93196348a32be28ff2ea221a4295c2b5b1fe227c728ef1e1a2aef24eb282f27b33190223634b12ee82f31296824921f80330c299f2bbc29e42b5c2b1d278827ea2a2226b9280d295f282928552a22439e]
private def d0 : shiftOk pts D 0 = true := by decide +kernel
private def d1 : shiftOk pts D 1 = true := by decide +kernel
private def d2 : shiftOk pts D 2 = true := by decide +kernel
private def d3 : shiftOk pts D 3 = true := by decide +kernel
private def d4 : shiftOk pts D 4 = true := by decide +kernel
private def d5 : shiftOk pts D 5 = true := by decide +kernel
private def d6 : shiftOk pts D 6 = true := by decide +kernel
private def d7 : shiftOk pts D 7 = true := by decide +kernel
private def d8 : shiftOk pts D 8 = true := by decide +kernel
private def d9 : shiftOk pts D 9 = true := by decide +kernel
private def d10 : shiftOk pts D 10 = true := by decide +kernel
private def d11 : shiftOk pts D 11 = true := by decide +kernel
private def lOk : shapeOk pts 12288 48 L = true := by decide +kernel
private def s0 : sliceOk pts D 12288 10747 48 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 12288 10747 48 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 12288 10747 48 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013adbf : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_of _ pts D _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) lOk s0 s1 s2 ψ hψ hmask
end Mask13ADBF

namespace Mask13B57F
private def pts : List Nat := [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 15, 16, 17, 20]
private def D : ShiftData := [
  (unpackInts 65536 21373 81 0x524f542a000200000000000000000000000000000000539451e80002548b5c610002000000000000000000000000000053aa53305335193d00045318525a44c48c460004000000000000000000000000000000000000536d545c00000003536f5287000200000000000000000000537a5819000253da4f2000020000000053e2536d4d9d000300000000000000004ff3000153c35a8c0002521a0001000053694c146cda0003538c5250517500030000000000006940000154b3178e00020000513d0001541f54840002533f53a24a200003536152a851940003000000001e040001538a5333000200005054000153324917000253fb518e0002532451c0000250cc5b2e000200005443000155cb000100007d8600014e43000132f500015876000152a600014c4b0001,
   unpackInts 65536 30587 81 0x776a779078ce78967a94e442000677712cc10002777776647475f959000400000000000000000000000000007779c9cb0002777f76da77a80e1f00040000000000000000000000000000000077c3e77c000277847584e4af00037772776d19d80003780478d50000000376cf73ecee47000377a2775f10f0000300000000000000000000e4750001ca5900013b1f000100007a45e42e0002776808c000020000000000007765780578037bb6e54b0005776d77e080907703095400050000000076c102f70002e9e9000100000000000000007745786c7e54e667000478127d5b68bc08d6000400006d74d54100020f0200010000000000000000000078287cbbe52d0003805b8381096f000376c609850002da3a00010000000089a408ad000200000000000078abe65b000206950001072b000100000000e4e70001092b0001000000000000,
   unpackTri 131072 9 0 9 0xafc19e8cabb02c3ab51f357e43f2f68d50daf157e24f48a6f1b3c0eea602bd564d9b2c81b23f4f2f6626cafb5ae6c46c2e3bfd7cc99c2dcd6195f6f155fabf847fc34bf931fd9a614e94d5ddb3197999bd38a37c433b2395b84da326ebaaf1d),
  (unpackInts 32768 12057 100 0x2f575fb6c39400180000000000000000000000000000000005dacba44a58b1060008bc617e980020000000000000000000000000000005f42bc599eca87c0008bd8174e00020000000000000000000000000000005c50000578aaed964f8000d7d32c2a0004bc417b2b70200060000000000000000000000315c0002bc0187a00025e4694540012ecf5d76000978d2f2057e4000c00000000000000000034e80002bcd541e00025aeeb5700012f2e583400097e3b1270004bb31344aeda0006000000000000000bde4000af727b4e0009798b1fd0004b8b03d100025d52d8a00012f3f61d2ac84001af285d5ab9200018000000000000002f00837a000939f800165cc000577ce01f0004b77966400025fccc49cecf80035e48baf569900030000000138900015dc60005b24000161d000057ec0001626ca7040012e1d670e00091a9b18c0004bb59734800200000001901800185580006eb5000100000005aa900015a68000561c80015a260005bc30001,
   unpackInts 65536 30693 100 0x779177fb75608ea1e784000577d277f377e0dd64000477e07790773004ee000477c677ff7617094e00040000000000000000000000000000000077ed769aea5f0003781f771a75dce5a4000477ca76e20b50000377a77775090b000377de77fb00000003775b769c0e29000377e177a204680003000077d47756782d76fc797972a20e3b000700007a1d82f0e852000377d777d0e74c000378050dad0002766e00c6000277440ce90002771b02730002773705200002000000000000000077ca790177c96d3c914503a300067965e2fc00027656e181000277ddced100028aade21f00027767d6f3000200000000000000000000e6ee0001ddf40001e53f0001e7a90001da920001098d00010000000000000000000077ca77eb783472c7e6180005787f77e0786e750c0a070005000000000b05000100000000000000000000000077dc779d7546e687000477cf78ae6ef20982000400000dc600010000000000000000000000000000782a79dae65b00036c5589c3082900030c7c00010000000000000000713609e000020000000000007173e68000020d0c00010000000000000000e6aa000109530001000000000000,
   unpackTri 131072 10 0 10 0x2beee4b2cafc5a803d15b95f912b8d966a4c4e15df338179d3c4d26a3c0cafa59c3b4f4de888341ce9b702bb567a0734be8f7dcc8029d9138b957e1d126630994172b9ed473b27413340257dd500fa8b3d23859fe0cd362719f377a9b54abf16853d29ea939dd1686777137339c1a4bc2a6f24aedd),
  (unpackInts 65536 15009 81 0x3a683a183a2a343e0004000000000000000000000000000000003a803afe32244ff200043a9a3a283a650003000000000000000000000000000000003aa74139000200000000000000000000000000003a443b8300023b883a6d308a000300003915388633af000300000000000000000000394d388900023a46389800023cf33b81000000033c0526a9000239ed3ae900020000000000000000396e2b7e0002398634f8000200003a2538ba00023a2f3a816a2d00033a7237f242f70003000000000000377f000132d800012a806d45000239ca761f00023a6f3ae500023aac365b00023a5b3d2900020000000000000000842a00013cb100010000347400010000471a00010000342800011a3d0001000041cc000136f70001396f000139a500014ca60001346d0001,
   unpackInts 65536 32589 81 0x7f4e7f467f4680be7ebced3b00067f5c7f3beece00037f6b82557c127f93ed87000500000000000000000000000000007f4c7f9ee06a00037f0f7e387ecb7d1eee57000580507e340fa4000380d57d3971feee22000400000000000000000000000080947e8c7fe708b000047f5acf6300027f527faf7c62082300047eded8d900027f59ee2c00027eaa19af00020000000000000000802979661f9600037dd47e5f7cd9eccb000414720001ce4100017e188d9bed9100037f68e96f00020000000000000000000080e77fe0ee5600037b8d00000002806cf24b00029216ede300020000000000007f707f4312b8000300001cc60001c6f00001805eee440002ea310001f2400001000000000000000000007e8e11f5000200000000eca800010000000000000000000000000000ec770001ed70000100000000000000001014000100000000,
   unpackTri 131072 9 0 9 0xaf3f99a52bf1a6b375b7857e44e3de6b1120a15789d11ee6a255691acf32bf16617b34bc8f704ec7e41caaec9a12fcab5e93e115489b73561095f65d4c09dd6bc8c309cd0523c9494eed15b913bad96065424a6ba32b4e9b8dcd98fa12eaf48),
  (unpackInts 65536 16619 36 0x40dc0416000240f25f680002000000000000000006ee00010000410d39720002000000000000000000000b97000100000000000000008c0c000100000000000141125d620002000098b300010000000092a1000100000000,
   unpackInts 65536 28952 36 0x7119cb650002000000000000000000000000711c711600000003d52800010000daa20001cd820001000000007117ca940002711c00310002000007ac00010000000000007133ce6e00020000d2d800010000000000000000daf50001000000000000000000000000,
   unpackTri 131072 6 0 6 0xafc89e80a8f8278c731095788519faa92f49d957e4569c71901319697a5a959ee439462dea605fd228a98afc8),
  (unpackInts 65536 14761 81 0x39b03a29000200000000000000000000000000000000398b35ff00023a233a11000200000000000000000000000000003a0a425d000239c1391d000200000000000000000000000000003c540094000239aa3969000239cd37db0002397b399139ed3eef00040000000000000000000039b439e700020000352600013a0f38b3000000033af73a6a0002000000000000000039b0777c00023c2000013912000138f3416300023a403967475200030000000000000000000038900001394e0bf8000239bd3acf00023c93000139a03a547c8900033721000100000000371400013ab949890002427c000139b73e3300023ac59f900002381900013ade3cd500023b3d000100003bb9000107bc000146fb00014b83000138c800013c0f00018b240001000039900001,
   unpackInts 131072 36938 81 0x23eb921ccff390001a410d1fd6165b0001800000000000000000000000000000000000001208c902543ed8c3f80008903847e0a4809213220470002a4171209e19510001a41e5f27a0002479988844000490b77f28800080000903f47f3a3b111db50bdc00028000120548fbb47e60a11800088fca489504d6800069076501b09aec00069048200c80009e66600016eef000040000000000000000121f8920d49d83de8800080000487023dac7962000350f483e0c00048f45471386e7c000640f6000080000000000000000241a47ca80002487008d3800048e9111d9000086ed600011616000040000000047a6a4fd60b3600030000000012092bd8500010ae70000290750cb68000800000001000000000000000000000000007ee20001000007f8c00020000000000000000000000000000012550fc1a000130608000200000000000000000000080c20000400000000,
   unpackTri 131072 9 0 9 0xafc69b85abf1a2aef113c57e46abcabf2d4a3557b4e10c668390cab90a32bf02470b1f7da16f48e7af8b4afc86521d1efecf6b7b439e4d605395f6332f19afbd5a15f87ab8d2a97be03bd5f7db5af8cf0615b644b96fa48fea36eaa7fcaafc7),
  (unpackInts 65536 30352 64 0x76a063e40002000000000000000000000000000076e377000002000000000000000000000000000077147b920002768576ba7616de660004000000000000000000000000769e78cc000274f978da000276973f0f00020000000000000000000076e175549ab7000376c571970002000076597c030002768e765056c3000300000000000000003b410001000076421a2800027ce8000100000000000073210001000000000001000077dc000172edeab000027770000100005270000180b5000100007698000100000000000095af0001,
   unpackInts 65536 33826 64 0x847c83dd8413ec310004846683d9159c0003842e8534f2cf00030000000000000000000000000000841a83b716610003844918aa000200000000000000000000000084bd89880002849b84b2d8860003840283db84c30fba0004848e7f4b00028695d3ec00020000000000000000841e84a225b80003000083fc835d10e40003094e0001833f000000020000000000000000867521fb00028279e81c000282ef1e780002eecd00017ebb000100000000000000008c3e0001000022de00011a3a000100000000000000000000849c2ad0000217200001f4a1000100000000000023ed000100000000,
   unpackTri 131072 8 0 8 0x55a8d28895f913810a55d2bf226fc33a75d677abf21c9014098bccad891145a7431cd3acc9d32cee558da57e456e028a5d2082955fd53024e3eafc495f8cc5c7065f13a1a837d791add40a35f),
  (unpackInts 65536 30559 81 0x778677d46574000300000000000000000000000000000000776977548ba90003776e775676c56fed00040000000000000000000000000000775e705c000272168020000277676f94000200000000000000000000000078b177ef39c200037766774f7767898a00040000774c78ac663600030000000000000000000076d177bbb52b000378475e570002000075ea69ee0002778e89380002000000000000000077077712000278ee7dba00020000774d76f0000276a9771f2ae5000377287a560002000000000000636d00014d5f00017ad300018ec60001783363730002774b7e01000276d87fa4000200000000785500016bd80001000076cf2c98000278c2000172d30001772200017a15000100007618000100003737000100000000000000010000f0c200010000,
   unpackInts 65536 30317 81 0x767976c176f5772c76050b2b0006766a02120002769c760d7840765ae42e0005000000000000000000000000000000007670766a75256b6208ec000575f877f66e2fe2840004765f7708e95b000300000000000000000000000076a8cdea00027669cb8f0002766a766775e407540004000076d1764f7b9a048f00040d9a0001000000000000000076b975f46be90bf400047717773929d30003784671f6e27f000376aad97f0002764c7965020d00036f24e37500020000000000000000766475801575000374ed6a5808e70003764227a70002766976220213000379f6090b000200000000000000000000757308a60002717c00000002c3bb00010ba20001e5fe000100000000000000000000749f0123000200000b3d00010b6e0001000000000000000000000000bf0200013e0c0001d8e90001000000000000000016e8000100000000,
   unpackTri 131072 9 0 9 0xaba99e1a2bc3e4da5d3695780427926ae572c655fdc2c0e6c8577fb9ff0aaeca76e12b1e9b616267e2304afaa9ed5c7b63a93137f09a1bce7a95dcb41aca0414b9c61f13854b9053492795f5fac0aac4cc4daa4e91277768ebd7fd9a968afc8),
  (unpackInts 32768 18488 100 0x48558ebd0c526c58004000000000000000000000000000000000120b2447d11000071ed230e80020000000000000000000000000000008f2129ec001472f90b92adc001c84190110c1c00180000000000000000000000000247347d69020000e3c8bfb800051fa1f94800290011fa636e00030000000000000000000000240247a700052462950800290031cba0e10003909d19ba446414200091e423d949360006000000000000000000238644a8000520b632f00028f1f191c00147268840000a48080000005212a59000020000000000000008fb71fea39080038f19168000146ae0003237e0a7000290ad08ea86800038dfc00064bbc968000400000000000893a0005c84d9ea00051f1a3f40002906521100010000904e000648e4c930005105c0008000000114dc000c7f300032424000c8539050000a82e8001995e000619e80019337201c00100000000f86c000c7e900020dfc000c6370003217c000bd5f00031d8c0008000a2c4000674d0001,
   unpackInts 65536 30705 100 0x7819779b7878e4e10004781178b8e211000377de7895753d7539e65b000577f9785077bc7791759675d7e6310007000000000000000000000000000077ea7823759a0564000477bf77a309c4000377f478090000000377ee77a57a2f733be574000577f2780177b30b8b000400000000000000000000000077b477ce0dc40003781ac2e00002790f7762774077c58428eb5a0006785a77bb7b2ee2b80004000000000000000000000000000078e9745175b5e659000477dfe6d7000277fa782a749a6e18e6440005000000000000000000000000000000007817e619000276a377dce688000377f777020e240003779de4670002782f755d76e9e6ae000478bf746fe70200030000000000000000000074fb08dc000277cb798ce64e0003e68b0001d11f000174306f92e5ba0003000000000000000000000000781c0e0a00027863ee50000273f2e6520002e66b00017abfe7870002779604d20002786de5ea0002000000000000000011f2000100000ce300016edde0190002ea06000101f1000100000000000000000000769602f10002e6990001edba0001e0110001e69300010000000000000f99000100000000,
   unpackTri 131072 10 0 10 0x2bc3e77a8afb8a240cb27d5edd387c9c3850d955f7b39038d9b6314e6f9eafc09b404eb62508737187b542beae72bd3e3fa151cdbca6d8b36ac57dd4e16e5c9d2b1a9cf8515d6719f44f057c7507be91a92e269142cf5426fd32112a7c72bf226d69232b86c1ce01a6f5b6d709c49d258e48dcaf41),
  (unpackInts 65536 15301 81 0x3b3a3bfb00020000000000000000000000000000000039d2384c00023bab3600000200000000000000000000000000003b813c4700023a4e3a7f00023bea3b5d3a364679000400000000000000000000000039b83db900023a353b8e4fbd00033be2394d00023bba3c470002000000000000000000003c023baa000200003ba03a9b01a800033b5c3b918b24000338f7000100000000000000003bb98d2300023c0c06e000023be7511d000200003c7e00013df2000100000000000000003c1b3f9a0002524400013bbb3a9400023f520001375f00013bbd3a90000200000000000000013aaa00013c743ea400023cde361f0002376200013a06500500023e2000010000000073bc0001389f0001364400013d2500014e4700013ab500017bfa000139ae00010000,
   unpackInts 131072 32382 81 0x1fa08432a00023f3e1fac8fd06d13f00021fdb5b9c800020000000000000000000000000000007e623f73a015db32000043f429f631e15800033f3c1f9fd013c802077a180014fcfe7eeb74e70000c00000000000000000000000003f681f9ae045a00033ec21fba0fad475e60b8d80014fc307c6f3e70bd1200008000000000000000000000000000000fca67df207f50000cfc547fa4418784c7400080000000000000ffc67f74754e8000c00000000000000000fe84d7080001343f400027eba3f14bda700006ddf800009f59d07980d1100018000000000000000000000fd2c590700010d47800027e5a7bef8000a23e600013ee5bc008000400003f220407800040000000000000fd32f46a0001000019f7c000147830000000047d4f721f80009bde400010000000000000000074ab00004b806000106350000414ac000171ec800040000000072ff0000400000000,
   unpackTri 131072 9 0 9 0xafc5b306abd66fa2b6a7e572358a4a516ef6b557e3cfc4663c31fb573cb2beb9b5e71d868e9e50382e0c6afb75f374be779c8938c9bebcf0a215f8352858236d405eba7d1bd1c54448ab55f919d6e9705c9ea2a2755bad8c13c5b728522afc8),
  (unpackInts 65536 11050 81 0x2afd2bad0002000000000000000000000000000000002c4529d95a0800032b1a2cc000020000000000000000000000000000312500012aaa2af14e0000032c4c2ad100020000000000000000000000002c042c4500022b082a4000022ac82ba000022bd529710002000000000000000000002bc527bd0002000000002aee2a5902e300032b212bf500020000000000000000000026160001265900012b272b1f854900032afe2d52000200000000000000002b232910000200002b2f47f0000233a100012a444cfc00022a6f5ae4000229972b53000200000000859a00012b0f285800022ae40000000200002c8f0001486a000129ec00010000000026bc000113d4000127e900012f5c0001471e0001270a00012da600012e9300012c6e0001,
   unpackInts 65536 31470 81 0x7ae17ae8f42500037ade7a7d79ca0c8600047ac7b98000027a4b7c6ae1d500037ae97afd7a5f0a0b0004000000000000000000007b36df8f00027b0677bde39400037ab97be77b15065a00047c387b8410ab00030000000000000000000000007b067abde44700037a73796317ce00037afb7c0d7a1307f0000400000000000000000000000000007afc7a8cf54700037ab0ef7c00027b717a520ec0000379f2098d00027b967b4c0b6900030000000000000000000000007b64dea600027a49e77b0002df01000100000000000000007bbb7ba6034c00030000d3f90001b24c0001e31000017b1f1263000218e300017b3006fb00020000000000000000790607e8000200007b4ef18b00027c430000000223c8000100000000000000000000e1e000010d7b0001df74000110ca000100000000000010cf000100000000,
   unpackTri 131072 9 0 9 0xafc67e41abefe707d439757e168a7290d946b057de534164d8f56f2802e2bf16634343db95952fb963af2afc8a465d66da3c1d3e06a368548595f7eb7f7899856eb260653de4d1474ad4d5f913b29a637511a26aa54a8ba4dd5121699e4afc2),
  (unpackInts 65536 17891 81 0x45c945c045cb40e6000400000000000000000000000000000000464d43440002000000000000000000000000000000004484425f3674000345b045da0002460145b945b54b6d0004000000000000000000000000000045a644c4810e0003000041ef479e00020000000000000000000045545985000245bd45e0456f000347e745903bbf000345a745c3000245b445c2485800030000000000000000442a3cd2000245a5462f000245734d0400020000463f45d02daf000343c238be00020000000000004dd40001461048fb000246683085000249030001449e00015c3b00014216000100000000000048f70001000045d74596000200002ec900010000459344a700020000456600014527000149b80001000000014178000142300001409d000145cd00010000,
   unpackInts 65536 29822 81 0x749273b6e5a100037479749d761d6e39e2c4000574bc7466dfff00037469748772b077f37cdb054a0006000000000000000000000000747572d704b70003747874ad0a5700037538e358000274657532049d000300000000000000000000000073640a3c0002743476726b1ae1a50004748c72cd79a86d2807b80005000000000000000000000000000073b6d8ad0002748374b074c40b5c000400000000000000000000000000000000775765b9e2d90003739876397b1a07760004747f73c70a0f000375c77465050c000375de6967070300030000000000000000000077f8e36b00020000e2580001e23a000175470490000278870522000274f90f4700020000000000007433096d00020000000073d501d000020000000000010000000000000000028a0001e2cd00010702000104b8000109170001000000000740000100000000,
   unpackTri 131072 9 0 9 0xaf7398672bf226aa334c957b0d03462f5d443657c54c1b26ee339b1aa222beca714534859dca51d165cecad809ce74d0fe5fe9517d9df8cc2cd5f2fd4c09624753024e1543bee6f5508155f8338fd9da6cd28e0525357f9d0e4ee8a5d10afc8),
  (unpackInts 65536 29550 64 0x736973709581000300000000000000000000000000000000736473bf73a15d1900040000000000000000000000007213732c50670003735459d60002738f792100020000000000000000000000000000731b75d800020000000000000000000077e200010000000000000000000000000000733571570002733d72c70002736572a7000272ee0000000285900001000000000000716b0001719000017394748800024d070001737cca0b0002738671f500020000000075fe0001000071970001e2bd00010bba00010000000074810001,
   unpackInts 65536 28865 64 0x70c06e83d954000370be70d67181f2ba000470846f8873661c08000470eb6fb2d2d900030000000000000000000071dcde08000270c270ad1af800036effd7f20002000000000000000000000000712270c5dcef0003700a71fe00f800030000000000000000000000000000704e7033e39d00030000710a47a000027100812e0002000000000000000000008788000100004e0800017075d840000270bd00820002718e047d0002000000000000dc5500010000703ecf1b0002efef0001000000010000000000000000714be4f100020d6f0001d09c0001d36d000100000000d9d5000100000000,
   unpackTri 131072 8 0 8 0x5074d22d552c4ecc799bf2bd72f187768d9f6fabf22b29f4c689a634af815f914b9599bc4fac65461c9e557e458afa0b5331ffd61bdd2e2812aafc8ab32d7c8eb02b32b39dd3d1dae4fe6afc3)]
private def L : List (List (Nat × List Nat)) := [
  unpackLow 131072 60 33591 0 15 0x9cf1276d4d82880de359720644e0e87fc63f0ad37f0e57076e936391a4d8dc9333f936969d5ba737845d42c1215758cc685602357d2198cc1d070a53723df10cbdfe3e092b7d971a8b7ec5bd737b820fb8d044629633131b92660f07b9f37a5d10f898e8589637479d7d916905887379c9b92320b44cd02e0d1696cdbaa5e804578a02f8e05e58013723e1b68b3e6602d311c994551b8e6263382299634dc9194ca2f971b1a8cff46983311c1bab4e6266e47c92518a6cc074674640411aa28fa726e46d3b81917910d8666a358a1a2fcdc9395a740729f240d96e6c563725cd4fcf398818fa8561b91e63e7542135fd1b91f2dfa6e1d3724659f0dc90fe17,
  unpackLow 131072 60 33591 15 14 0x35530cb5a64023e8e17e3cb0dc81cd386e1a8b8cff04b2d2d6b96f70db088137398c22cbd24568c3c4709a23a9047f755737bfa0a10ce066ff138411ec65b9a870df2b121e0e8a7fadd3f2f942644cbc18864d2e1b213f0ed3c8ec234b84cf2cc01c590e2b601a5c0b2e853363622236d4f76e75c5341f9a9de304677b1353d227cd056e8c3832469f1dd38847dd451d79f1316ef6a4923ad5b5228f73072959bce1bf1ce5c84f6c488e999f8e0f46a2840fb40718ff66f5f122bc82028ff423bfa301919400aa4e5a2537739a63ca8e2718620c293f98bb645b5f2cd61a868e1cc6b5c3fc89e854db3f13f8395620a3d01ba7b163a269ed3ce152781c35ce8dd09336e8c2e4885232aab7dc741d318f198350f5a73a242319b318f4c0a1a79b128cfa021d2a2a7164a20e58d56e7cd52b5e9a914a1f25ae735d61b338ae9c5c52329e1bf08e1107e0d2fbda007ce696834d9653195991c4a6f2a3c0c9a64d60a47901471e2015e80de611127b11a100d1ee59d22cdc9bc85092a830e3a3d1ab74c9fd63cd44c388f992c02a50f378e1be08f0305ab5250716018aba272c9314e9c995094c653b4097247b8b1d068182723baaa11ff8983f2abba113d185affb049049c4f93fba9f313a3424fd512e2823cb74b1be80ec3862f5335d1f09ee67093fb50a21b03cb5986f64276517d00cf6e409f2fcc1723d09de87fd31eda00d9048e5a0e385c9d0620f22a3d74bb698298d8629eac4041a9d410a747585406ba491d2a12882238d4b5616afb073944738c6f3cbb9279a6468d20a952e66a4553daf23d10df3c779549e0232916c7cd370a4a11a7c8e9d1206f40e59a68cd8527660358a24fe4fc8a8a1248e1a348542fed79846569f12ea664701d74ad1ee291a30795c356e1ca74f2887fed40dea1854f9347dac3f74a1bb8fc7abc96,
  unpackLow 131072 60 33591 29 13 0x60289624502f83dd12a5f8f289478672f43f7ba286d29e476383ea72887d33fa7a3749e19c2e0b0f486b49ff7a477c485c9fd63d4b16c7cf3147c77362f8d674cc325a21313b1b51cba12582a310c9e9c101746c7237f09bdfdd49e7bcd38bfa04594dd087f225fe1b03cb4ec89d0382fa16bcc9aa82c059e7994b15c50af2e39ec281d8a2388f6f4425a22e9042e9a2e4da0a47210aad05d138f81bcda25026eca303794aad2636702b34709c8711552e66f3285aa121488c844844f71a250e63ea5653d5e12de4e2c69a713f94ad33d1798ca783a04800dd44da11695a46a43f4e64247ed3631948e8866e77452b2499a649b3062ce37959ca44b020852d2c1620bc10a24ea0c371414900f158756345c71e974b48c738631a49d1311fd4a4c545e62ee1cbcdc63973b8c9fa7cf7ee86f84278a045939605f185c2b20d5d01d47d0fa7ee9aadc95b658c83d1a9d748c6dc811f37ff274ee09a4833b3d8f20bd4ccaa6387452a9e1eccd428637414921eb98d367b5678378dde818fab7031cc520a20ceaa8d8b34b297a490038400a49d610f14a610518337901dc0cc0506a9638401b514e7d464217a199d4d4e7fa4314332296e34dbd4977040b1a21915d2874ad55be20c4129168f6529a49d50908b8970f3ca2203053ea282383a20360ccddbe78cba27217b00cbca5d74392323698c8206940332237bc11dcc67323a1a1c1e500726a753c7019574b7e6709835422051101647bd630d52eeb4b45c8309343597400fe98e1ed3eb99b6feb1c84ef527de966fccb0e52f33f539faa8bb6e66253615b85b8f08a7ff545319ab38d542d6e01fb61da0cf27e72852f169f710f650690d37971a2488d9e5b3f3f92176f908d697394c991fd4d1fbea67b42d2d51492ea8762a407f9ab80e0aa77348bad9ece8ca42a0574426a56312f02a4e73d879f0c90846b26b383ba2ab67cfc65db46d7a175c9e207dd725ea0f21cd5f8544d30811a07114367a9c367919cb57b48493638d59c9e2201a6f0e43ca9f95111de8ebc3c179eb04cf7e6ab02ec49dc9cd09c6a6638d622e64c01e87b3421127520f7308d664777255d91e4b5bcd24e71be7960ae64753ceb18950ded4f4323cb11b240da7082e53aaca38d53caa7d2f558aa1a3d2cea96624a302b7c1029c66b151a7959851a80898546dd2363912727be552589bbf0fbace46aa7c29dbbccfb0eb9448dfacf18e87a83ee3d561fe751aee79ae46159eb7508f6be493cc126e8d474e745a42d92683d2b78923140b61ed30ff647f1b45dcac078fd2a8931b5489f37591aa71f443541da651f9e74104fe5a2ae10b708fde3f079d31554cc7e5b485aa478d167c927f2dbc1f5890be08aba40a0a7354df3e84293ab61f7310170b939,
  unpackLow 131072 60 33591 42 12 0x1633a716942079c05ce424811741b61b3a905bc73b85538a58c4fcd277f342a6a9b64f61e689046b124190fc66abfb33f7213fcf58c377a3b891b930e776654c2c0b1d4fcd6c899be329e21278dd7e785239c8213e90da878b03e2a9dcc103b89daaae23185ccc16c8b2037451da60dd3e742855551b05507c2821236351d6f8f5ec7f24353424638d12a85692ce029b8cc410aedb55d01d5990f2a8c1a38a99bf392bb448fe43619a35cfb4ab60c506235d6cb0c600004ef6897109a9694ac408b192fcf1d8571e1e1da5bd4acc44f96284a96a24c05276b42ee69a684e44e78033991ac218cc526c024bd5a69d4da266ddf227b1c554d18298ab54ae1869d3e3c9e4633272822cba9092a426b9a29d0e040a1b0226925754f3e26d466a319f5e0d5d293a53c069f480e42e6327510aa37d8f3a888513ce6acffcf2bb367129ab1a478e5da6c47354821ab0e676776b4cadb494d04567efc262e1fdccdf406204440821f053d648ce5555024ba5279a60204c9c2414ce3465dc0470aa53a11ce66af751221ef20ea267ba03172a5408e21855743b0299f94d7b27393459ea11858e9e766738b94f6c88fae5ac630e91f4acebd07eb93d451b0cce0b27a2a5e2497df1316a87732e059effcd91c7c8d3488a0fa8fea88749412f266accd307e492e969b200f28a7cf43da098a80f3ecb2a14dee1de592b98af543fbb9576108928a365158a93c90eb28a34429c21a053c4c7f70424bd67c0b4965ec9322620584c88c724e350a97231729a853b44479ff610718961234cf9ae013ab88b05463b211a10f2c9be9341fa6158f3509b0a2f34a25e10c90829c43a217744c68e5f7a56621a4b14c0874c93c98938013fa27dae443a2157ea4546650214997880c9945c562ed81caf0e184810a36ab1a00d1444d1c03bda1b680cb5c422334722c9190288540c5281274f4b3987d492f55249a91f52835f3deaa78f8c67a61823c192010d7918777a442ba381d1e1683cc39fe9e5810c7074c2358198c0d007491164e17d6838c6106a062bd71bab8df2e63e3401aa07891f4cc4863df8a5c4511f46336365616f892f946284385ba548d0cea6c4c3b9a23784fc964f8a409512fd56eca6fad41d522dd92eb480684369b04194b589f5f31fd1e984dc44dda0414520c1122d29c5142a02022515689863a0e31d6e8f094683e3f521b60db676972549a01caed10aa7eca3df7224fd7a187b3b35a3a3195170aa6793be6abc6cbe4a6c992d01a191d1e6c88302ec69a15508b0891737392328159149b79515c276592e8c9a13379524a0515269286b0031c404c514640f395e1a378dd328dd77d7c98a34fb728cbd35a2a7425156c5ec2343aa405905b67d5e3b88251212608877142cb283c4f3948b6f3d26213ed06bb2d7e38188f494f4f887e135a31156caee065e627271792c978a54f135471acf4cda0736443c7a2088d22c6c80361f36158c58c750c4404a502cf2d0539e48ed1b43cf15699123ea7a290574ba77744c5fa2394de546dc742ed2da1501ea8c38343f22b6d1bf863b6535d312a113e475243d529fdd51d128c283e19a102d0bf281a878899cf9d15ab3b4c3bf32d398e30688d02fb19b9a0fbbe8c9a37b221024f1908f5a4a4696b5941268e8644979f9c9145a7373475d221dd0962871f3ac71faed0dc671d650f6a1e50f8d0748c3fcca19b4f8ac80d5414e22360f26470eb41ab9f89d19a0c1fc,
  unpackLow 131072 60 33591 54 11 0x7c8042a52678528de9b86380b21fe123d87a894a359f02527fe7ab13b1dae0bcbb645cd730061d8a51bd47bc856d11f0e8e396560840be9e88d2fe873ef4c8726da9730247aa46621491d3708673a4eef1ddbd1e172a194c619d6b8bc4a894c33709530487be6cc02d7595268b4706f9532e49b56cddee6f6e37709d3ed05f68d42469aa14d8d4fc803232492040cfd6c9de943b11aafcf3fe9f8822d698db0c3fe71f54ba5a2730db6c94fb519218ceca97a7f122e93ae1d4fd705dfc39fd9cf911490a0a83f1ca8150fc186d57212b221b4f29293384a57204d4e99c9a6741879e5f9361c84dd4577d6368eb6257c42e429c4cd13e088483c59979a5059a7b30397e9d9748d5c689242e9a4aa1210a92973755a07c916e26e9f477e1fa3548d09b2e47e71dfe0f05e9ec73a7a2a4990aceab1351aa97190f9bc7f0a39129ccc8f74258072d23a28b8bd006b413b1da1bc8d788a64c24aa9cf5cf3b85d754394b56c8fd7ca2989b0596fbcb68a5c2c280b9b0ecc3a07ee941591f340dbca81ad41b2a40912bf481e645db9c17d0dc07fdb38251cc4d676685644bd59bac8c0b871c330fd1cd99550870c23252277bd1544bfcb1e859ff60eb6e69803f8c28c412c14776c33ee944a4d9ba5b9b605b97438d5c058bf39851e4815ae8952341a6a1bca4574767c1d5c1a758ad6863882e6f9cacd28507c6c3a4c19f64eb0889e5473323a292a5281554ba2a18b51cfa924f329ea6f796976692c4358a40d0d6009cbc456b20195402c78653e1f9eb253a0688073a39a54f122fc7c013cf8a3dad01267aa945b71be68ccce7fce61961cb453ba0605047fc1a981236c7ad238b29fbb6b38884582a9615738af686363333d1a408fbca7d8c31db1acd0faea925a3fe22184ce0607c4c382ea0828ffda8e2a56d7a4b34b32e9b8046db1b468c0387d874c0e1fac11b1281062f45a4b1cd85c8b3f4c6798f58f1d08f9a3c12a0b10cb4059974e571f094e0566f844ce8215d87eee843c34cd9f754fca87ea94cc4acff0f9c25af8a17d14bd0af706145318b180acd7ba739539869ffb8c0c08d8333609be74dd947cd835251edf906caa50e3c12a15d105ea75fa3550a2898f63094b831f59e0f173b6816b4de4b0c2958507d763e189c7f8d6108ada3fb2a53d51a8c7e586d472bc59ffd26cd5022fac4a06ea687a24e1298bacd74860e431ee0f24cee0c580231aa19218beb667bb35741b8d0f7e471e43c001f90d3ba48dd543161e2e955708a1c45e09f8ace01089d92c03a83f4ff005952471ea4e911bfe9a004be5ab63937e68c8b357724c9951fcba313a09a73b906d495c04e83adc74b9fe932834db20124ed4c73d39c0e2664514607edc30c115b90b79e483d31aa14954a5fc60ff375e1d8b8de8c7f832d471d718c46272cf51259fe34ce949f924255a1b7d07828372398222e5d00f67b0b71d29e548f85484a93dde1ed14d64e73bb2e281933ccecc8fd63f0e252f13b06792b49e9233e4f6ecb9a8377d97a1d0eaf359248358bd74db6692a34d019c67824ee7b7a2a981ec58bf5262292eea9ad24dc56b82033fba7b48b45e720831842684d225294363e259e57d1ea07a523c132335d021a8cd73d07a16d11600806140bf229cd0dd68c1651a11cc49742677c549629e8ed36627e9e509619144d3bc7d6c40f21dc60f35c7d3e3c41198eca598708c2eac9cc9d1962925046e59cd0ceb428f1344439fe3ef2486e1840019e020c79a656534d3a73c4f4da78133d6c1a461277477673cb6a21bd13168cfa3c8e25afd24b6790a2cd72028ce89a7b474588a4748eea86d9643b01b7211b587fbb4c7f9f855128a8096448b1bd7cf7a07eca493f9cbf92f669d1b4e1720c44ff068054358e9ff60f7b4816941a4a252503ac772f462e9ee891030c42b,
  unpackLow 131072 60 33591 65 10 0x3bd91e1c4eda87d583ac125b24e0029b013cdd98bf0f0a28a28380ca817103a083f13ab09dc611fa0ba9c46699dc5d30b894c53c3d21e8903b07b923c811e288f0ea76293f253458d0b0e8a254f4a248ad192e6395444aba46d05dab4c23d7521fa907ea801e7395a13b8d6ff40ca30372040cd85e65454bb61c33ce4208cc73459a22bd30cc799c3ff0a547d212c967340bda140d4c2c74eb4c96227092bea6d7335f59c63548667cfb3efca698cc96a4ddf52e7a5de8d3f4702e46a018e7cebbc84693aa5289710e40ba6136909c1710fca8b2c3e5620d28d0e488163f3a1578125488fdf4ce8a3e82bbec5766381d99138f24850942dffa08791c049bca48cba1e20f5f47f6631431992ce72285463e8b1a5cd1d7e7b9148b220a20e1765a6b521321834c086730841799ddb50fd09ed552559b38cfe545d06279798a4d19a8ac4c3884222e5b1d48971794f1b9c42ab4bcb31c3c23e9136fa76c449a99d468d5b44758458a93dc8c8e84c8036a4a1978cacc6d6e31521bed0dee6602c42efa28f9385497f3425818afcf2f2862d54541c3a4d2ce67a035081d4790f7277c22c01225f92362706b3248a4ddcc01e8bd74dc226d3921f058c3543e1d14ceda68d254b80b38e5075863724c1021194f94e7c4d43c2257752e58a20243aab030cf9ec7c9a75619f924fef336b937be9c950cfae76ce3c1d18784f82e63a1396f1985cf7fe8ba1440f1c550fef28b12356b26f391d1a693742691f85cebf48b613f9616bbd3526a569535ba3cd8eec89a683dfa1c098f5e4b62c3fe529ff8fde667e4527b22208dbe67d453e3d1fbecd37c5c37324f98511172a6a604f8224f314770722b46111e620fb4e77f1ab9515370d67a870046d71c40ce1b2874f3ca722a2920d877f93d19256ad7a46a01e3fa49ba151ef49f313064a362cf744cd8149e21bd8cda145da040c4a6e20de7a52b036d4148ed189e7f833d12299d4f2e0a1f73fd7201851ae86e6733b4a6bee55dc93d517d9a4878db7688523b4c19c411da23b4d313417c0cad06713939209bfc4dac47f06474917ee0db8479924109a03e4f1b254562f4ba08c553308996518b9d6253f067af0423ea01e8d8787e6e546fa651d007c691956241adf132986ac7303d1f02cff30a89145eb9392cf32c6cf4360d9517d07ae97353fe8251710cc88c654aca1d9d4cf987f6846bab6aa5229680fb60e720cc0e92c79663f4b1b62a90fa5fed34dd1e020ed8c74a746a3240b1017a7b444ca61d12101aa74ea3caea83c9094283524834181e0ed3283503e671fb2ce4cc8ac33c3c9a71d45f07bb631799a7490c5681313ef9a48a10bc49e2a4d2ca52fd639e8a9e42df200910b1caa0f453a288b12650912e365ea29f113bc9e5640b624480ff5e801f4348a5408fb9ca3f071e658404aac888b03fa61d92d1ac88841426220e611f0282e243199ebc90cb889453f559f861484e7cbf4fc0a44b0cea6962834149e76d29c083a73ed81c9490e3689233741259d9102a915039379fdd8eb3691e3439e22799241a70814046a395d0e907ad85269247e520c490c737bfa5714f98c8c0c35ac217810b40ef9e3dc227c8305127aef4479a2ae8ded28fde4463a1b44cdfe6df041e628ad0ddd095174771a293112e27c4a3e132385110d478cd36101deb11d588053382ca0edd2d9e87344b6f9dd5507a86f67451a9d1a8e7d283e636599edf4f962a1c13a8721c74efba864f513ba1220d27078f937691f798f33e8aa53f001faf4f9f871813ca19e6a90910ba58,
  unpackLow 131072 60 33591 75 9 0x44c79ccd8ec348879426f20d2523fc9ea542089ef6d4e7679573b9322964fc8275a1422123665347c84b3549aa3dfd42769982457aa4150df9c8610393b15d48e4528d8c49062888d37728d2981c90f99819548f1f0cfe9cc7514f4585932c49f2d4bc5c52ae3bba174c0c22c554434ba99ee8c4222db836851e2d9700673b24c0da4058952655d5324021814fb6e84c03fdd21808fefe958a4be41baf4aae481355c37247e0e60a61d46d3f2d0b922d68ba9559dacbbcff025499417f978f0fd446e9e2e1199f7914d497a376ef16508208699551d671eedd1ffc78c930081a2c88d3658824312930e4aac263c14f319adccd944710a2f5320928eca271834186a4e8518f67e19423324060dc3e5a463f242b74516ea767a47502cf84dd7c8f25336e20a151cf47b543eff97868a1169d664704a34e4d8a4818c4bdaa3cad626490ba4c3fad5d8c210723e4160a4ad105a6a8da3c4a20eccc0d47a8c2707208c93f886d8076979b93ceddf39fc330e18d3c90409b7f278d1f274e72e8677492a1b9f131c0940846901f5bcfbe88a6d39be17d9114e89bdc3942a24591db272f9387f21a6ce504956444ba9ec18bc08a50b46159f3093cdc612347351d564f7daabff46f320380af2691fc4a05b09dce40a98d22d2ba4524dac4a0b848459e79d2e4558ce376c985bcb4f2563c3a7b1bc84dcd09d9c3148203a8bae696d04c3026bb5028e7f6043e097ae4ffc679845349a558c7ed68013386aa39a09ac2a42d30ac95c9510dc671c359792c7cecb249e55054139811e4c8190559f1dfd0df7ca9d633d895801254a699c2add1d79a02883cfa1cd19f63d45aca45b4a5c9c128f00a620126d20d4a0b4de632135ab1a061013c876c429798698ca365c883c46a1df8f9aa9a193b70a2e790cee7950370b223f101fe8c104757a1a50c80c80e437be9fa192b6a74554d86a2a59051a6f9b471ca3644e25684d63f371d344e826af9f4a2c98bad18d8962135879f538e5d6644940721e5d8d6fc67fb37e0a197d35fe8ace4e12a53d10ad08cf54583e0bd0e4f67d273fec1e3a8f704757d47261f9d9519e6d9b4f25a2b292f7e6e7035fc9e1a0fb107cd02ea522404f64643a64985a48712cda94ac4a97a182cca1076b52be2a3775ac069f483885222f8af8881695f45291e4ead65b4d30f10e654dd965c958f0b267311bd8597c3d32969947f466dbd3fcd951c89e6454f624f79e104f64a981a3fcd1bdbcd7a062173c2f2376915026c2b3abe267ad56668c664b0fa33891f5866953c3f2575d4b8c935f51839ff3d05246bfe331699851418e93274003a11947dd6a72e3f2ba8fe9265a72fa45eca0f214ed68da64a56236b4ea305ddc44ee1f2e91fca69934bbd9f0b4d45c8de22777a1a4127c8a94d37119fb2111cc917685b94ea489d8680043b2e20264ff327c1a45bda50c8cc068200429da03f50ec88d954aa89b00d00a66f603d9ba59c0edc6934d3a10a39cd01769ece3dfda590cc15a9b2e40119ed252106895a3c5d1cf9919f45c153d4227ecd17cc7774412c210b0e22a748341dca17d8f0ea75b742a79eda563d6670740a71dd9cf46685dd41c91b1acf8048a02,
  unpackLow 131072 60 33591 84 8 0x4295a2bb8f9267dfc41a5221ed16648218422520e6d2ae07bca3ffa17aed1dce89a843b81ff612bbe9810470ea1f94ebe67b58600aa4500ebc6626c3fc81dfe9143680c72ac418e3d182a6d50472321a64f8ba64ca4d411b2d53400da842f1f1ef6557447cd62fcc532e0b68c75822ef499abcf0fe7ba145ae1b160dcd276f3405b227b92102a331429d1e0dccaf07a2e45081b8a4e66e90de3bc8a7fad27a487fb3b491c514df5c8f173bf9a23b8f49a9bdf501e9f249157886ed418421df90c0281f647d7a2ebcc4d46d802768ba168bd56a64b2b219b524ad7892f2379623b2d027149552fb093edcc8da5dc02afb1263cc63c89ab3dc99d088fd228326467ca0a15023a871e44b11c274ec2089333d839f4d0d5ea8b383f551e28d110c789b3e489d550f0aa9d4340292731d249c8a745dbb23718dd4a5bc94169a1e050d047c522f891c07ce18e73a83d5b9ceb902ce5d034544206c8f4d85a5b367ba37b5c3d278de2c59d2c60affc63da2d9899d2cb88a84a63eb99b074c1ae7ef03e341fd94fcfa78213abf9c1d10dc45f1243f9a43f0d9f887e159ca9e924d90870374f221bea11c247ded4928ad9b4d32055033b9c1cda4f59c3b50335f9d6252b4e44ab3c60a6b212cdeb988165c16acce82a8b363e159db8d3d1895d344c49870928a07dcd4d4b9c7825e1465ed30c59b984ee607a003a199d0f90a149c153d4fa3b8109828abf42209d9791464a2434c30a4c9929cc712643f81c2691dc0639e3f16a01911f1a72724c9492e2893987c8743e41ac6d04229af937339dd20eda277164cbd9c694f9b879164b181705521f696d94736aaae4c534548f38afbab1d3b608ef449fa9e3911ae0737137b01cf7e9adc735d38631aa98f38a86a5420b244212336961f44501dd59298a9e8c3f4d9f89516b472542f71269650de0577135d798a3d2ea492274a9d1b309060286493b0da5b699dd69d63320aa60bcd84c8d6e329c1f474c52a819c28ad1e0b0bbd27f678fbe9a1f5008a74f83a799d4109a2a38f44b4391204a9ea4d1a31f597dc4ccfa960d436e9b29cbe26793e40319d2f9079aa06241e69c6711d9e9a2347c81e63d164e93b43ab79c1090e04cbf148e8a05914c347c145857106290dfa573253a79605d0a308c986256a17c4d4a4a59256ac1e6451d8c6cba2b7d246fe02da7750135dac16118c68ce238d60db0ce0da32b6323a959ccdd7c589f35be1bc48f7e877d74e2a137bcf74e770b40d79e094ed0c74d541c2a8dd4e6dc82953bcd9f9e919e08baf472c9d330ef3c91533cdfaa9d0eb0a67cf2cdca3000e77e7f7133c01c6090fda90054db6a101d10747e02475c9c488d98e81834413a2050f87079054246a01e5261a86f5563022290fb207f374a3821b3cece472a63da622c44f938860c3b179f030dc0ea2be,
  unpackLow 131072 60 33591 92 7 0x3f2da2db1325e9a9b444d1ebacb57a841342a09ffa10710895c3c641e70109f6906435561657d0b1482ec4941201291d1480605269ac514e9dc6e374ad11a17cdf16916d4b5d3763cf31a7e42460d1d06cf18a51184631212c15486888d48799f1f5564a7a966939195ad0b5f4b2938ec1d61502e6aba031601bc04b62287a04dd09bd8d2cb28bd63c939bcdd6af89585412d205dd34fe923041a5231fd0458cbdc4fe8204f8cf3691a44dc6a1328aaea5b3e41868fd7cdc7082c439fe21eb8f0749f4f35ffa85dce7e860d939fb9e62e593c6cd815d1a27a92dd898043a6417434c5424a692d8915e48b6525fff2f0620d14e3be62284f679d19cce5677a4416ca1bb8f9067b10438d289acff9c795e3bc222d80e7d88d88387ea2b31240e800a3e4ba130d0a9a999642e7a3fd9164e93b83ce4acccd195a93995515a01051bcec70627791b934fee6a3d744c61f0f1128c4c6f378019568d56c588037211e2a4f4d29ddf489ba06d91f1e85ad4ad3dab1cf510714148d2a082110de6fa5435b9d850d35484fc3adb9c3751ed69a71437e1c875237c615c4c4927ae921d693973182a82b0c8f6912d4bcf99b88fe108f902b229cd14c8fe95162fa68d6c129f4851c403f208f10688ae6e44761babd0b48952344cdafa28d4c87f6b3499bb04561f8834239e1a1190f1c07dd648ca22dca8af0853046a61abacd84c80b94218a62d936309890448d2123d266279814b98226acd6887c47413e273c0f7348204552f1b650c8f8464a313e2009519ec743649a4a3734bcea53f042d7ac455521e5ab74803a38d4d6c0570430a399d58cedea15144dbac38131d6a25229b42432d268c7c1b35889f0f52b8073d747099ffa51442994470bbcdfbcd0a077f240c2292211dce83f641d3219c100e270724f0b1ae9d2d806778523b26f2904606a8c549f9ab0d14067d7828659b9d50d1c854c521aa7e74bb5c643b4f1d2c5d55b3c8ef34f1f1fc39133261d43a8320141103ab3bb462020cfd48d27769411ea02b52af079304a7c1a4e4f57c7cdf451a204f0f85a8af16a1dd251ccd5e77f739742126cf074851a4513a18f0d66894723a951f51cf594838d34321d4a9286e7e353f5b2226d0ae47f103b459f7ccd234a289377521d61150a68b63c8524020cb8e6f6440471fc792c0a751d343a9fefd16e8962237b51fd84d5f28dc85330a5b20e7c47d534850a4519066c7af945b821c70f5d885073827a21dce9a8ac4b,
  unpackLow 131072 60 33591 99 6 0x5624a1448e14477c737ad194b0f0d864f95580290a525688d4a39dd9ae30cc1c742151c426e55259e84c24be1a6dc966a48c3850b323610d6de754246c5262b5360a86ba3d1fa276105bc8b723813a326ce71e7b7f49871fc61163c8f0f462a973b1ab6c86733ed5d0f5ca3b65bdd325d9917500e47eb2410b96b44d1ea61bb45c7a042103bc895b48819e15d1fa883093fdc209dd2c1c7e8e4b6aab0792e28705740f31f0e8e0c68a4843e316294e7a683b148f296fb521e08e1040d014ac544d4678d4b3e9a2e9166c8b0c43ca9d29108cc970242e59fd59307e43843474373b92bcc75d536ff21c54ff52944947211f73eacee9cb5447a1d3bcd95e8d7049489c23d46a89913477c9aee92dfe829f30d79c3ed267e6815318823bd1456c714234e1202392ae689fb59dda5898d8727d1e33d9209f18aee72eb35fb227b113828f674c8c1db8096b28f9525809d2f8bbd8703d8df51f5613446a6f93a861adac7b0a40d62fe794c14ab006c92324a1ce70cd267f873bf61a5e0c5206350465b9be051e1c8b5c475a1ba910304722c415422728da30799a459e1b8f16d94a26a494e9d418f1c69e0944089bca11a746dc934d09e07920dea84e3e10aa150ad884a353c251c6f0e8e881c63df81c0f0fc00713c39cd1a52111c47a374e0d1d5a0ece095c1414da52611c1e91ebb1e41a760cdba6be148d21ca80fe70838335d821a61070cb0883b219f254fbaa7cba3e4718ed0ce3a83df420e1d45d1690a25740f920521101aa0224839276ad21da924245b725701155a72df3f97a7b44e0b6874f53ff23bd9081c834c455ba5f9522ac839248761d238e97470204ab7280a5281287ff48b2a0948f10e7ce9383c1d080fdded15f412f2333adc467d913aab1f894f9f26c144a402a344c6708f4f3b3822390efac85db3b5d1f31d2d1c84413cff25fa506d675623803a2fc0e89095183b4a26504ea1e8b914bafa0e61188481363b949d0d53d0286fb3dc4a0e0503ac859b47a1223b9034294d353d59f8e905267d8f3a01a159cfa3884703efc215bd100e82ba3cc62047d02b2c1c9,
  unpackLow 131072 60 33591 105 5 0x4a639d880eba451ea40919fa8ceeb27e30433923c28aef898a25393192acffb667413979267e1258e73d34bd429de912d4627d42201c2c1d27e61f52f539ffbcda4c73a645b39f77d264a9df84f5c9f11d29be971e4c7a19d0535c47f263c9a237f52adc8b854ad01f1569bd06f54336f96dccabea80b14dd49cda0fdd09d71487d1fc214156a37b45289b4bd306881343f239e0094fc088a83c2c202f93d1253383cdd212bcfa669c1f4700a45f5310c7c8032ac22a49166c77b34731a51910ff897482dfe23c38a6f69197258ca0c64cfd06fa1b0e21c764f12c755335421ca58926245482db0976849e1a5e1331e11edd4bf2e7c1c401416b78c63876703b5c1b2f514108ebc49b89f849342c95b62e501dc41181a869c403317c054f5a751c4de29b9212a12a1c1429da29ccfe667b813af79c1451594bffa377e22fc5147a59a53ca61fadcfbc47619378b9b71ced3270a330051b50d17164f9a501b9ae1d17b48520418123cf0fef696e8b71212a30fbba75f43c869bdd8d8068ec241bc213e9264e7bb744fc1ee2137a480eb456598c911f7e70ab44c39f53d2a52c36d439325c5514c2795353139fec0c7be5b334faa9cb754dea868a540998df90e5aaf3c49771cdb10c6093d928699e6a64d1091fa1f5f1ab89509eabe037cc12d88d51a3d3f1b7c95300a0348584368c9a1d0e54a89e23d3599aa4dbcc59aa46f91bbc0e8847d043f8a203acc54c77e932009f26cf2527a3a44cd254f519769914387ba720cfd247e16359020f90d26c83874361a3248e7ca6e5939a71a3b1273c8aa946901e35901f4769337422443ce0888d2f3fc4a3078fbc692a9530aa2358cb1c78f945af1f81d0aae795b441da586d09406f6b3480221fd04a4a18d,
  unpackLow 131072 60 33591 110 4 0x447ca5db50c1a4991438221545099678d54add25f04ff12775c4f0d2d065002a95843f6d964d8a2b27f1d49aa1e6f15cd89b3d310b9aee0f96c7d76448a9a07922a25cc4508c19f2cd190814f4f009db6d380cc3574c4824b2c984881fa3edbb7ab10dac7df931309fed910808d7742b7a24fe693678063a4018e40d938718c466b22c0cec9689393ea3a0e5cefb283c5510220d3cfe2a989d3d101e7f8bd86786c562c207696c1480f730cf206d1648689733ffe2329cdf1aaa66575f26c511112949c4a2c21ba4fda8814440741b4954040a0324e05234992c0ca68c3768235653d707c704fd19d4b104de74dc44a09bc610e947fd1549f5739cd17061a33bc222a74f906a980386b22cbcf5a47e4a2b019e71d3c348751440a20558d49eb0a94d5799b2516a0817c4148243090ff089ca48ad19564f57a92093cb62b204f1ea80624b049d7b523947df4544ba0aa536287b015391a78351f44912d4f32204bd14ac932546f9a3d30ff0481e5433fa3b5d1110ca5741051eadac1fa74c03d8a2199ccf3c89bf42d725018ee4086643e2b9f65d0bac84d346dc19508ec6891cc41412682d067c737a327e1d755113a938b3d6ea79d0e93091bd442a1f775162c693a3e50a2e64dc26676c465fa5805066a83533bb81d99d150a807350b29e17cf06274a739b59ff6909c08529399fa32b10de4875348649e90cf0b6bf0a,
  unpackLow 131072 60 33591 114 3 0x3bc92021115e8a16a4c1b1e13d07f29b64322b24d1547065a6c4a589e091240e6705447da6b64f818852a37971652cf65e6e5b38b119e5539bc805b3dcba68a4c5028e0b3c1e265a0ec10b1063262ae274b47a6f8ea028a3390e1726dc02ec296fcca64c42632b58146a4ba9a6c9638ec1f978ded075aa3fd49baa4d1266a0e43e41a124ec2a83043fc51e8b109307139374d9d054df8090493a0523e25267aa1c635a827ac137668dda5173a5bc53c408163476522239540663e239caa5949154eacfa4cf4998e927ca848851902b8ad188695184a09a6fa930007e874ab725640ee2e7623387e230dd421c9214485a1b870f474d1094c841eccab41480c943c1a3f7d04887bfd462ca3ba4f298793153c227b70f2cc863646a19ea54ede87fad3b2ea5a90fdea7e04339125da0f0a27f4d375227ab0e6229f75444d9fea8e2b07e4c479a1f4ccf6e66f253faf23e08eb348f90431d1da15304a9d99585f1fce5288e746a3b889f080ebe0789d3fd0a2448f1227f7945869f78d0ab2aaed,
  unpackLow 131072 60 33591 117 2 0x44419dd553b9e9c3d4deca2a1902ba67ab35509e678fc7876e141dca26d54dfe92183dce22e00e11c81072ffa1fae931aa7ae9357a22bf9283aa18136702cbb0f2d053f13234a09a13be65c7235111c8bcfa1a7dc5378ca262922b07ade42b39a57cfd7098183ad1a3fa10e468d2ab58399dfce60a6c693f5d983c0e51e6d852fb624edcef1e81d3410424f010cb48c914ca2a40d0ecce7cf23ba89ee78f86c77a243dc1a2e50f82786c3efba1720f6649142371f28885109299d64683a1aad34dc5ca8431f9f55518c0815d47bda29ad329284204298a1041223a89625552a1808feec7f233d829dc60fa7677553e68a6afcf4388f7542939d19d03a4b4fb,
  unpackLow 131072 60 33591 119 1 0x3c449ff70e594850439c72666cf72686933cd81eab10e0a886140202474ce3829af94006a7dc4ee5a718a374c9f724ca34ae08392127aa4eab28b0b49831f4e508c4713843ec9b310fdf08dcc3bd99c0550d6880bc46109b2810e188b2b4bf59df2108867ec44f049ee78fa08711b3d8e1eedd01f88577466c1d904fae0b279]
private def d0 : shiftOk pts D 0 = true := by decide +kernel
private def d1 : shiftOk pts D 1 = true := by decide +kernel
private def d2 : shiftOk pts D 2 = true := by decide +kernel
private def d3 : shiftOk pts D 3 = true := by decide +kernel
private def d4 : shiftOk pts D 4 = true := by decide +kernel
private def d5 : shiftOk pts D 5 = true := by decide +kernel
private def d6 : shiftOk pts D 6 = true := by decide +kernel
private def d7 : shiftOk pts D 7 = true := by decide +kernel
private def d8 : shiftOk pts D 8 = true := by decide +kernel
private def d9 : shiftOk pts D 9 = true := by decide +kernel
private def d10 : shiftOk pts D 10 = true := by decide +kernel
private def d11 : shiftOk pts D 11 = true := by decide +kernel
private def lOk : shapeOk pts 32768 60 L = true := by decide +kernel
private def s0 : sliceOk pts D 32768 33591 60 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 32768 33591 60 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 32768 33591 60 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013b57f : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_of _ pts D _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) lOk s0 s1 s2 ψ hψ hmask
end Mask13B57F

namespace Mask13B73F
private def pts : List Nat := [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13, 15, 16, 17, 20]
private def D : ShiftData := [
  (unpackInts 65536 22777 100 0x58c2566c440c000300000000000000000000000000000000000058f2590947540003592b5cba4b37000300000000000000000000000000000000587f58d75ae62b3a000459005ba1593f6cf40004563055ae5edf00030000000000000000000000000000000058515aae00025936583c3b57000359bf552500020000000000000000000000005f430001000058e058f477e60003592d5671000259395b9200020000000000000000000058da8c3a000259025afe00025acc000159085db40002580e12920002592656eb5a18000300000000000000005631000158794f5500020000198e000158b7000000025b3c5aef63530003590b59255579000300000000000051fd0001584c566c0002000004db000154c212ed00025a595ab0000258bc593b5fbb0003594b57a558e300030000000053e4000157521ee100025c900001058800015a4056c7000255a1416900025682557f00025acc3a1b000254d164800002000029900001792c00015492000154520001489800015281000140290001699c00014d86000147ac0001,
   unpackInts 65536 30151 100 0x75ee75a174b2789972f771cee5aa000775f57678757e0e74000474ed77167870741bd986000575c6740c7766dcc10004000000000000000000000000000077ab731d6ecbdd290004757b760b76f0dedf000473b2787b6ef8db4300040000000000000000000000000000000075e27439eba20003763f73b70000000374db760ceb7e000375af75cf11ef000376a176f0de07000375297584e79b0003772a73f3f2030003000000000000000075db75e8816670c165fcf44c000676002314000275e93ae3000275d4b8250002744edd74000273720f180002000000000000000000000e2c000130b10001472c0001b7460001de2f00017895ddf10002759a09e4000200000000000000007568757c701d7119e584000575a775987431758a071f000500000000708be2c40002e7dc0001000000000000000000008529725c64c9e23a0004764a75536c4f08e900040000768de6a70002e4b9000100000000000000000000000070d7712be56c0003733574590782000376ccd7210002df0100010000000000007089072000020000000000007936e18a000214550001d88f0001000000000000e345000106040001000000000000,
   unpackTri 131072 10 0 10 0x2a8566034ad2b989fd17e15e31553da3a7c5ead5f2b4c6da816c5b8e050cafb19411cfed646a77ceb85f22bece78812cf6aa935d38264a732be57cecc41e6e37499ca0e65e7a66fd136be57e056c62378d2eba79016770660d73ba6942f2b76a7cdd4a92876f535c28b933ac2967d4d5c67c8aabf2),
  (unpackInts 16384 9022 81 0x236a783800200000000000000000000000000008d1e2957ffcd06001000000000000000000000000000022e09271de200000048c9a207000800000000000000000000000081f00018c51e47000a2ed9bfc0028d4a204a9740030000000000000000000008d22cea000a34899bc002000226888e23be000c000000000000028ae00064f6c1e00028dfe405000800091bdf1339040038cda28d7674003000000000000008b6a408000a7c60007a3f0006487845c0028e0a2ff69300038d4e62bb1e40030000000754c001a804001a97c001000202d58fc00285d9da0000a123076c00289f9c5f0008000000208d0006a520004000cc8800151f0001908c00144c800167cc001,
   unpackInts 65536 30468 81 0x770676470bf8000377137449e420000377ca75dd77f3e95800040000000000000000000000000000000075c5e1ef0002770c76b50965000376fe770a09400003772b768b0b5b0003770d769aecac0003770d7704e48b0003000077057670773a6e2271e109420006000075c500000002775e05f10002776ce03e000276a7e8200002769807aa0002777f07ee000200000000000000000000e8530001000010e0000100000798000100000000000000007701774b77bd7e8908820005764276a96d05714408f7000500000000e7c100010000000000000000000076a877fc79a208d60004778177ee73d00a4f00040000e2d40001000000000000000000000000777d7c0907d4000371c2725d0a2600031106000100000000000071d2083b000200000000000081f409ab00020c130001000000000000087c000107a70001000000000000,
   unpackTri 131072 9 0 9 0xaf6e9dcd2bf2257f1392c57e44b536842d1f3d578dcd75e737330f4ea602befe635d383ea380cc1a6639eaf5c9ffc5017e616fcdf89bf6ce0e15d274f26917bcd5869e6d35039e72c9f655e55425c9d8d4d89ba9813522999b4f18a6bfaaeab),
  (unpackInts 32768 7808 81 0x1e903f6e62848df00040000000000000000000000000000003d807898d9c2b9000087c0503b260b0006000000000000000000000000003d209c680011e9325c20008ec51db00004000000000000000000000020356e380008f391cfe2eb4000c0001cc738e271c400180000000000000000003ce08289bbd0003398e80b00011fa43528330c0019f263d8e0008ede9d2c0004000000000000000678811b80023c6838d40010000427262400011ea62bf80008f329e1747d4000c000000000007ebc000800031580004000271000020000fb82e5a0004000000020ac00027824000961a8c760008aa70001000079e41b580020934000400000001be200044ad80010000a9f8000800000029410000800084f20004c6f0001,
   unpackInts 65536 31021 81 0x792b797078d87b13774f0c3d00067977793a77a309f70004792c79187ef6780ae76f000500000000000000000000000000007943791e15ff0003799d78e1799d74730af100057957791c086b000379507e767664e74000040000000000000000000000007926779de2810003784e71f7ead50003792c764d0db20003793f78f00b670003797ddd32000278c207a900020000000000000000757c0744000278f37acf7a020ab700040000079e00017d197530e7550003788d0dac000200000000000000000000748ae43700027bf578140fea0003783107da0002746ae74c00020000000000007795ebb600020000000009a3000176af0b3c0002e7800001e631000100000000000000000000798b1925000200000f74000100d8000100000000000000000000000000000b980001e7a00001000000000000000000000001e20f00010000,
   unpackTri 131072 9 0 9 0xad3a9d362bbf66aeb551c57e0cc39a707546b757d04e31263dd2a78973d2befe5d7135cba063cdfde57baaf659c774f2867423d4c0a070f53015919459e8db34fe565d3146cf960ed58795f913788996f4bf3e6e5d24729cb3c63326ec0af5f),
  (unpackInts 65536 30295 36 0x761cd5bf0002000076a0529a00020000000000000000000000000000000000000000000000010000000076015e7d00020000000000000000228f000100008dfd0001,
   unpackInts 32768 190 36 0x9fc27e0008000000000000000000000000014da80008000e990000800000000000000001a73ac00040000000000000000000000599200035a000008000000000000000000,
   unpackTri 131072 6 0 6 0xafc8ea602bf22c0775d8b4fb6f5303a981d4c057e47530242fb7d4495d62a1faed3bd4c09431deb9adf80a89e),
  (unpackInts 65536 26475 64 0x6774663000020000000000000000000000000000676f6db200026861610a00020000000000000000000000006745447a000267716b0a00020000000000000000000000006775ad940002000067736b840002677f68366abc00030000000000000000676865b50002747500016d3700016759676d000267715fbe00020000000000006c1f0001670d4d17000265ff00016746602e00026956000100000000000000004d0f000100003a5600010000640800016770622100020000648400010000345c000100000000000156750001b90300010000,
   unpackInts 65536 30352 64 0x76b278dd0481000376b97617e4c000030000000000000000000000000000000076787be10ede0003768d76f4e82c0003763ae0180002000073900ba3000200007668768ae5ff0003000076ad765577a3e77f00047b5f0dbb0002069d0001766bd44f00020000db3c000100000000000000000000000177031d770002770d75b1e4290003e5690001000000007658ef64000200007703e0ae000275ece03b00020000e6620001000000000000000000007685e3df0002da2c0001ed3b0001000000000000000000000000e56b000136c500010000000000000000000000000000,
   unpackTri 131072 8 0 8 0x57e14b69d5e7d29b49ad1abf2228074ac098a22be826edd2d5ba3ad4677d5e0d346a9ea84d136404b448e57e4481ff97b56442aa8ed174a7752af6bd0465092b66bf3afca5ecd4841c476afc8),
  (unpackInts 65536 30490 81 0x770f7c3e0002772b7d30000200000000000000000000000000000000772776b370bd00037719782e6ef500030000000000000000000000007715704a0002779f77b57d91000376c873c9000200000000000000000000000079ab9063000277f23cec000276df77117ee10003000077ee784576a30003000000000000000076b6742d000275a7000176a27d470002778d695400027730767b87e20003793975dd000200000000000075c200010000753e0001773090d0000278218085000274da000179460001000000000000000167ac0001a878000176ae965f000277207bba00027a6700010000777078f500020000728c00017da300018ef3000180f900016fbf0001835b00018d4f00010000720c0001,
   unpackInts 65536 29938 81 0x74ee771a733c72e80a580005751c74af75ba07eb000474ed74a2750f01630004000000000000000000000000000074e57330738404c6000474c2dafa0002760472ff0a990003743f7407007b000300000000000000000000000075167346737802610004724f71d30c7000037800713871be0765000474f106b8000274220de0000270cf0b4400020000000000000000774b74f204b7000374d476c50cb50003753a731804f100031a3e0001052b000175a72b8f00020000000000000000000073ad06cc0002737a080b000276100000000274a601ca000200000000000073a174e00a2d00030000058a0001057700017180e5840002069f0001081600010000000000000000000073d4023400020000000024ea00010000000000000000000000000aeb0001e141000101be00010000000000000000000000000000,
   unpackTri 131072 9 0 9 0xafc8a1662bd36792d331a5774ca4e69de52c8857e461e26312547f499ba2befe55c927159d1ad1cbe7e66afb39c774f442725f2ba99c234d7455f6f1f2bbfdb4b63ebdd73ca49ac3cb0d95f793e539528cf92e672524fb983c739be89b4af73),
  (unpackInts 65536 15169 81 0x3d2538c63c0a0003000000000000000000000000000000003bbd398a3b7c00033b903b0f38bb000300000000000000000000000000003b323b97536300033b383a85246800033a04250600020000000000000000000000003ac437f900023c1d391f393f00033b613d6d2dcb00033b193af937ba0003000000000000000000003b98274a00023bde10bb00023b05483800023b703b3a546d00033b943a7643940003000000000000000039403a4f00023a7c3b3600023b5f48dd00023a1f312a00023b3e28ec2e5500033a6538a6000200000000000037f0000137c900012b572f2f000237bf00013b805da70002380c0001356b00010000000000000001b36600010000445166cc00020000390476620002174b6337000200000000175f0001491d000149bb00013a990001427500015b0600011824000100003eae0001,
   unpackInts 65536 30942 81 0x77b478717a797b287a0778130a6d000778d877a279e3dc73000478c87a0e7973769571c10aa60006000000000000000000000000000078c5794178a415be000478e378a6784b7cca78330a720006775b7a51ec4800037840784376c0716c0aba0005000000000000000000000000789079c47b800f3f0004781e78cc7a8771370819000578cd7916dc63000378e4793d138400037ba1e630000278a477db72860000000400000000000000007a637bb7061900037b687a9f787d0a6000047009735f0ac200030000e2ed000179a30b2e0002000000000000000079377a700b0700037958ec0f0002796d119d00027a9e76c40ddb000371700a8c00020000000000000000000071950a80000200000b4700010a5100010a1c00010000000000000000000000000000000000000000000000000000000000007be305890002e005000113fb000100000000000000001036000100000000,
   unpackTri 131072 9 0 9 0xafa49c37abeca9ca5504754b6ce17a70b1437757cecd67e26152f0691f32bb86705f38afa9cccdc2667acafad9c15cde46984b38038de04e0115eada7cc8dfdceebb76db4c47d3f76bf055f913c11a80045a2a89854168970c4e30a54beafa1),
  (unpackInts 16384 7682 81 0x1e0078b1fad73b8004000000000000000000000000000077a61c400080000000000000000000000000000000780dc240009dfc76cdc2d000c000000000000000000001da54f71945000ddcc680c0020001e2a7591529000c000000000000000007a0df6c0009e45a730002ae50ffc0009e9e6eb245bd1700047779f7f554000300000000000000775a1edae300037232f9c000800077963f60009e197ffc9cc000dcad6af4002000000000000007d954ca0009dfdb7a000279461f70008000725000171a0001000000079f00017fd80018a5c00176b521e000ab9e00052cc0006742ce5c002000000000000016cc800100011140006022000542b0004000a8f4001809c001,
   unpackInts 65536 29928 81 0x74e975e407c700030000750b70df77a06bb9e2d6000574e374f6754375d96fa407c2000600000000000000000000000074eb74f90a08000374f474db0962000374f674f00635000374de74f2775aeda70004000000000000000000000000747502c20002000072fb774d0caa0003000000000000000000000000000078b476126f23e3b2000474d4771f721e75f407e600050000000000000000000000000000000073c46b2ae310000375277581e373000374e5750b0873000373dd745872dc078c000470d17460054a000300000000000000000000750112a8000275b90254000268a0e2b3000205290001751d0a8600027bade318000274bd046f00020000000000000522000100000214000171cf0a4d000200000001de8400010000000000000000746e00650002e3d3000100ad0001000005b90001000000000c89000100000000,
   unpackTri 131072 9 0 9 0xafba9e0e2bf23a981427f57de4dc4e811d2df75762cef726c35cfdf98022bb226509160ea4c4cf00e65d2af9e9a74d0b126b07329f9c2a564a55f7f2bf7a18d4962688593bce958b4b7155f912bbd93dcf530268bf3b899ba3d25424a20afb7),
  (unpackInts 65536 3059 64 0xbae08c2000200000000000000000000000000000bf83fae00020bee0dbd1aac00030000000000000000000000000e0418df00020be60bbb140c00030c471cd70002000000000000000000000bdf0f5c00020bfd04b1000200000000000000000000000000000edd000106ce0001000000000000000000000ca31502000200000baf083600026b22000137bf00010cee09f80002000000000e4200010bac1a5500020b630abf00020bcb68f30002413200010000000000001baf00010cd800010b0b000142f60001816500010000000000010000,
   unpackInts 65536 31035 64 0x794a79547a17e1ca0004793a795d0000000379c72d560002797a79977ed5ec0b000400000000000000000000796479bcec1e0003795a7b0beabf000378ce79447ea10c3c000400000000000000000000000077347e2d0c5b00037a3f7a31e5450003000000000000000000000000000000000000000079318f4900020000000000007a79e5e2000200000000961b000100007703e4e200021961000179500eda000200000000000079ae0fa2000200007993e21e00027fd710c20002e52e00010000000000000000ef8b000117230001e9e5000111a500010000000005db000100000000,
   unpackTri 131072 8 0 8 0x57d249a2959eb166f9579ab08315b92f179e53abf22573d3c309f7d4f67d5f913f49af9350ee2c18dbc3057dbd1f768bab3f8fb305697228c08afc8ab34cc90a96c9a7c99217ca9763f7eafc8),
  (unpackInts 16384 7396 100 0x7e1629c548800300000000000000000000000000000001ce870fc592000dcb372e5244000c0000000000000000000000000001d5c84fc002748dcae797400371d5c6e66fc003000000000000000000000000164180f80027271a470009d2062140027505bb58130003000000000000000000000884b29f0009caf7841db3000daf52c240027501d295efc003799df3f747c003000000000000000001b3e49e40022c2c0010001ce568bb9cf000c0006f41c19000800000000000000000b380001477000173a5c9a333400373a19b90009c919f3800200000000000000732a81a00080007258624000936a00055ac0005dc1633c00273c99070009f566ec800200000004ebc00177b07140009a39d56c0025fd40017458a220009ece67080026e5800165a000100000000000001b2f4001cddc00195e400169d80014f1c00140440016f0c00193cc0016234001,
   unpackInts 65536 29232 100 0x71f072cf714f6fa904f60005724e71f77481dea00004723b721e708f068a0004737170e96ed274640228000572b37173e4ee000371c8733572e57395e0da0005000000000000000000007389714b745f01f8000472116edb77bedda9000471bd71797527dee30004736d6ea3734d043300047247720472850374000400000000000000000000000072497230082d000371f071f205580003711674d2dd7600037261733065a3e3fe00040000000000000000000000000000727c6e32017b0003725771fd0284000373a97274e34c000372a16a32df96000376bae56200026dc173af01da00030000000000000000000074d273570374000300000000790edf530002747405d10002000000000000000000000000000071f104f1000272a1074e0002ddf600010000000000000000737e03fa000271fe72fbe4c00003000005ba00010740000105900001724b060f0002e1c900016eea00f800020000000000000000000074e9e20b0002000071abdc430002688adb100002029200010000000000000000000000000000000105650001dcd20001dd1900010000000000000000df68000100000000,
   unpackTri 131072 10 0 10 0x2ba0269eeae559ef54cdb55f473fada022512955f392d759ead4e3e6632eafac9564cd67e82b32a509bd82bf066fe5348495b04b68a723d2b3657e44f5ee6aad29e59ccb7504a77813df857d7d0e8e814d2d8495284dcb284b142579a2babf22651d3ffd9df64c7fe7c8f3f019dcdcf02a5a0aaf89),
  (unpackInts 32768 12433 100 0x18712fde6584d71400200000000000000000000000000000000006120c408d5c00036170b6e40010000000000000000000000000000002fc461c55e08001b0985fa6cd20001b05662cec70d46a000400000000000000000000000000000062aec400a48800358a27fe80012ee366520008000000000000000000000060808fbc00130b761b6cc086c180046866cc3e7078003604cac84001306160b6a604e1b00040000000000000000000c4e195704d000060001818b19b06b4000d8c726d51dfa000d8762fcf5e2c000c000000000000000000316962540009757a2fc00049914fba80020000c0a1841ca650006c6ec8bb00025ccac2b80010000000000015c880016266ef6000131866eb60009847a95000050768000aeb582e00008000000174a60004000000000009f3400080006128ec080010000621600049eb00010000c7a08ae000200006798000bbf300028454000c6a500026f58000ad800002dc740009bec0002b1a00008000,
   unpackInts 65536 30742 100 0x788677afdf5e0003781c77ef77e37c376f47e8100006781d77cb7dc3eaf800047812782077ee7876770d741ae6660007000000000000000000000000000078647a6380970ae3000478257851e3f5000377e97984e6f400037839785677f574d17903e58f0006781d77dc78d6e7d80004000000000000000000000000778775c00a1900037893788176ea7aa2e47a00057818778379ba7fae00ce000575947dd871f282c5e6f700050000000000000000000000000000784f781ee5a5000377add2700002773577cc65e111d000040000000000000000000000000000000076cbe0a50002776576b175a2e4de0004774173df6fc5e57d0004782d76ccdc35000377856bde0c9b000377e8787de1050003000000000000000000007bd40dd300028036e84500027748151d000279e17603e3c5000372b77ae5e59400030000000000000000000000007b17e85a00020000eb5b0001e4c400016e860e2d00026b0fe40c00027898e3e30002000000000000000077e4e3ec000200000a94000177c3e70c0002e7da00010000000100000000000000000000e3500001e1580001e7840001e3d50001eacd00010000000000000514000100000000,
   unpackTri 131072 10 0 10 0x2bd728c2cafac8fcf4ec0d5df52b669ae04d8495f5136b893c94cb7e756ea9d4979ccecce074f5c96a45fabf22759d327497e8d2a72694337a157dc4f4f284b93cc79fa94da665e3d151b57474ed026c5534db8d62551aeaeb5ca2f9ff3a8d2280b134279e8a4983e72e9401a950f497ea82b2afc8),
  (unpackInts 32768 19063 64 0x253aca8aaf36000c00000000000000000000000000000250eb3b40004000000000000000000000047637aba00080004a5392b4e7a80018000000000000000000000128ddb8c000294a7357c001000000000000000000095b9363c0010000950afd4c0014a6653c6000a4108001000000000003e4e0003299a59e800295b9b4ac0014aac957c0009b660001a6540004000000037dc0006bab8001962a00066d5da5400053074000ca2292f600080000000000132d00008000915a00040000001000000025160001,
   unpackInts 65536 34279 64 0x85ff12b8000285f68715ea0a00038603e0070002000000000000000000000000859886abfeb800038b8f00000002859f85fa15fd0003000000000000000000000000864ee84900028639864287501fd20004000000000000000000000000000086268421ed90000300000000000085c086ea0ea4000300000000000000008778edb20002d82a00010000fb41000184d3fa82000283511179000286381b2d000200000000e46b000100001d65000185c02a3e0002f1850001041200010000000000008a3614520002000027f9000100002221000100001a6f000100000000,
   unpackTri 131072 8 0 8 0x56c84abb5524b520e8cf3ab102d990ea06ac5f2bf223d1b346ea6df4f6515f6922949357c5ee285df45dd5767cb4eace27407c7cd15f862c4c6afc8ea6058f03a9815548c6e3503aa5ec2afc6)]
private def L : List (List (Nat × List Nat)) := [
  unpackLow 32768 40 5480 0 15 0x579e625ca4897c827fc569ca33963d2e2cd8b0adb91d721e043009112bfd26fc5599a9a8e7721be3d388dd8fd328fe4c7c92813412440f2a09e48da21ac2379c93211371fc453bcb0c110921fc4881658136e2976d2d471d9117213c5734ae7126721e4487ddb70e841db4416480b132329805a647cc117c2440f1c4786104022384318ada143524e04228910be171cb0469085b91ce2c40461c95912207fee3f148ec918c267847f892a121f7cce3e389be960420e2494c90f4030233c39d098512292444c87896a93596bac487d687b6df28624885fcd11a8244100b0910a899,
  unpackLow 32768 40 5480 15 14 0xc25c61a150e117846780000bad2ab02b6092694de2d28505c89090af1dda336087d10d21f5c40987e20ded28724ae8a1511af2578558531697b52e3243e89559c481e925acc99d97b22a7451b47cc1981233ecaf0b3c8f10198639008b38f491cc44ab08de11ab22643f30f6e170d279e5548acd9acf2b405cc0ae8191140285284adf12be2b627180c95971c79c03cfc91813d024785ce483e0fda28b0ad98a582c190d4e49882fd8db81ee84d28a788e99227c55f465b904c18da436c85d10da224249acb54135926e446d4a78a85f26e67e908f992b52cb458f463e93f431e8487490013422b8a53bdacd0f2e212244187dc14af370c45109b113bc6d323edc7aa074e20185938c4915211ab44240b9e8a2d274436306c110641f02485486291f722944ef495c15d948164920a0f190e27c26e908ec8b402ddc5ed1d0a154218f235f081e0e6b1c683ce099e8f3f23e6472c886a5db26c2668c91c12cd2f163f9882891032c105948bc8946c286a53b9dcb935225c2516c8b790b923b8ef00755159629245944ac594c123e61fe06950e041d964a4871411aa25c659ccc698fb0214247816b0125325de37b48b1166228624248ab216d4276855b1d100ca4224c4f9c95091c321ec48f56f91eb1297a58f49ed16272ca67604a9d144b287a5d98b24162b33a4998195b90562d6ca5ec5291bcf2a665538ae18f842a0a54ecb1195272fc85bd8ac4a44168cc532c6db2b0a26e0644cc3095d82b00561caf092e031e05060ade21202e1654f9b4c935b47284a90b9616e32aac4e68a0a95672bec598ca5e17c41a8e5968a4c1e0e,
  unpackLow 32768 40 5480 29 13 0x12ad3292701c99092fe34226fd4a5d94e51c323d60a07186e331052b0ad297ae2f8c66d5a9d924e300a3f3cb3c986e2afa44305048dbe1c1e3de886e8daf23be4500c2419a9223243b09f699332e803110acc17ec1a6a378c841189124245a20842950c36764598a6b9469253a7418935927a2ad85358d1295a728fe49d4b1e220424aa4fd5aa3921d21e24cc4c4096e922c23e648b2162822b848fc7fe8a9f1ac23c70bff983035444320b5022b02ee87cf8d1e282013fc2e844d199a231885734a8b137e242c28e05a4119c21ca3ad07400d7e21be453083f970a22804e149de18d61a7e6e10d4a9afc1fb24d60aba95f3261a4fc0b72207d23e44c30be897ad22c853b0c5c14af2df84d80c7f98ac2f984cd89f5977772783b5c90a12251ff23ed8a66123b268c42f0c7e8f561e645f9cb8699442c125cd8b239301325a5080e2b92ec613438bc927033822d26984b6092881e3a3fccc190b241edc36288c692ea1c7e3e2c9c58fa72cdc44409aa170232264fe06c4158f280c668c7a38fcc245063c88de954525ba489c7fe997927d441049409423374e5db4ac013402c56885491195bb6e584b0c8cc91a62d4c610c8c810be212c7dd4664904330ea55b470593af224e4af8a3a15dc28544c54ab610e628e24930bcb8da91b7e5db8961245a2a0c5af1aaa0ad81f284a64932123c2e9655f885094f325fa920075b1a891b185eac93e0e832be04c54cbc99a522da4d80cc1317d18545d84c39190e2b42329c9968b5f1bc837d4791107f1ecc3e24a5b974e269c41b079f91ea40de4b68c6b910b2b0ab8e868d1ac6181a4bf802111752a5428a0abd97c437304ecc98f8b6d1e5c3aac9918f3420323c3c6a50fff311043f8ad20f952b10553d06491262bd45764aa88e6f215a4028c5b950421a453b8acf18e120ca3c30caf9442280c5c98a829aa2246e539c97c962174364054970941c26b449b07ca1f8c2a4a504cc330e842ed87ca8aa617001bba5d78cb3163d311e72047b514f1286848a0c8918a030e055e8ae8159227885ffc796209871865eccaefa53f264254249e5910129023bf0a821bc72a7e53e893c9af022a45f2cc2c8fe82522554cac5139629aa6010bec14b32dc87b8093894f46eb24c94e6c958a2e2e4db0bbe973428966408a9813d424da4878cc315243e9a658099d9552247c5830a58962a2bb25c94989959a2b865298a589faf,
  unpackLow 32768 40 5480 42 12 0x29b24b1487496b82f9a65c8bbe114237165c20df2120a218e516091d936628544ba8ad8943d33a04f60aa2146c16a453f4b041518278051409e7149622cae77072095332706494c99916e430ec56d4d5992892bfe4d4c9e19a7a2ad444c4a980fed2f225254e6398775fae30d886d033e232e57c0a0719ba29004054c270c0f24dc2d8c7231105220644f886a0edb28e04c9ca01131324b862b8a1399a73096697caa7897529c24794bba11dd328c525ca57923129a45414c749170316479fca5595e433a44fec9f115252c5c5529aa28c282138402883e14b426c24764887917f2574598c98492ed3b543604a051af42f9e4e50daa8f03336250a4e6d13dc1bee60c09e2942b26c05598a820fd72f3a423123913052894c878703913e21164060a4617402c283fcc9888f7824c46490ad6951524ca5150e361337334053488671394289066f8b77185a25ae57f0db2943728005bb49579a6b29d65f10b5c943642d8564ca5837d21b9a415485795c6219e508c804936c29625c1ccf9935429ba5458ae0982731c64d8492018f7320e6b9ca3a15ae2d84795087095df25c64fc0b9f96911c065f1499bb82325fe3b508010f83263444fc8bd14df2a6046b892e11592b905140c80147d1df03b4890b0ea219ea37c8cd0971828683a5cb85152f2b1854c0be9949c29a0696c8ef13b92b025b20a6b97532a4859e1d328de622d848207e79832309c41189be10b5255254c8862961c310453e0fdd98e22f1642dc8f1a87116e45b0451010d202de415ca800a192d1c5a20ba61b27285a435c62d8a4927c244a075b0ddf216e3700ade8e2627fc454498393732f0a5164d02945d367874e86d4930917a46948a39926d2a66604073d1dbe2b9c52e49b9144722a66a0c8ff932d22ac845093f14b4288254189f015f62cf05c1dba195f623344f2479092b928526350c211937240276588481aa731ea632ca54139f318e3330a3f96732b6e415c980368b2ff659b0b95178c26fc5728b028c4e21f42aa47a6907815e43a0478716b4313c3ddc95b97812e205d20bc213da30704b78b3692d71d507cb87d2163435665cb08d411f8313047ecd6a167025845c48a4e1e222e18524caaf173d24565e60b26957131505c78a1c1e6118645fb1b7313d32e244794950177126d0529095a175f2a1a4510b1412ed2fb85b88a5a18d428586868cf913dc29824b90b209347349c5a1098815012f02533ca3613e32b5a53c8a7c948c2ab253b8b71a2d4,
  unpackLow 32768 40 5480 54 11 0x22a0651cb1994122e0e4c8ccee0fba354a5b7cd4c14722e9a69cca49141029cc52d49eb956a502a4d2c9f10cd72e145a88a8811bc2c064c0c901950e6a463bb891a12992b2645709bd11752e96362481a972a3c225308bf991591eda6090af51551253235b8e0a9b1e25c45fd068e97b5376a61e4a8093f02da05934a1e960439105215ba80f951ca044787a3905f2a42436499b8f5f32fc5838dd812cf380e476497e94cd34e2446c7eb0f4e2c0247009ec913823945f287d592141cd664fc5ac8d1820c2473910512c83428c06869e13842380454c99911f129a047b8a1612bf3a685c544868fca229c5350b6b91152a424d4888e17682d8653f89210fda2d866840aec13b9242051d48c013732f8e46709ea35db2142356c74911f523e23d14a831be129b6452862d91b02e2c51089d78ffc29bc50a0b5317e22cde435877d946129e061808c397c62d56745c9c7172323a448acaed953c17145b2ca233810132c355c80d92d4274a477483c94e024344d708e412242a0e5facd3d942f279239d8d2c16412b3e50048858f471b6a44f8a2398f121ee5f40cc5920d241e6a3c7ec8fbf24a851cd1b0934422c4d2d87931306231c4634894914627a046c09d3124d30406ba4ba3119f22744e40bf1161828746d048d093a0254e68250c396e163002c186bd83c51f0656d0dbe93a728cc4804a1187a32da030bc7db0ee21eb849b098695212b5435a09fb14a82a3c4d90e571b0e287e5050903926a27865584def18953dfe47cc7319796329a6e0c939168330be57986b6977933b69294d3d94612dbe48e09e2169722605ed5dab90662a0847b096995542d5050d8e389bf726384f30dab200f29146895011171323c861acb170fcd2d3663888f7983f49aa54b086890e01fde3774aa2129035e646a49cd956d67104dc892915321f5e51848a7129f1f5a4a949ce19e334ba5268c1411fa30b231b0c49b36e203e579c72e915f03e24c04ae889ec223c51b0d1a97be2ade496086e8a731d143fa87a10ddb2176406497511ee27e24224a0814fa324054c89c796a729dc678483798fb2b3455e496b8f192c804d0ca7298b421f66418c1111b62d363cd8c6a18d1317e50d0c22932b2c344d80a53124f2d0850a4a4e14aa2b4459d0a839d8d,
  unpackLow 32768 40 5480 65 10 0x21aa50e4beb91d32aac54f0b30950b26d05f1cbae15be38c667f8b069564257c5c3d00f91e727808b0cbe91f1828e45100c3797343f1a553cafb351b28b241d883399353ade46ec6e51281290448a8c4b09f236543bacbd18b9f355844f8d4094ad265c5f14c91144427707950640190f2ce046ec9589b382bf23790ae492f73a62553da158ce61f4a4aaca3b14052d4843d89f815b3270c5074aaf8c9622864690add99b423306ae8ad618c227d065ccf44204464ae41d47b00371229c5fc8cbe963f24d643d8b9b0c8f240e34f86b18eda1d883eac7e695c828c44434862162e16e65478a6a148c23e85f508bb9ac6344a5f9c7b012d924ee63fcaa498a7242e4520dc893dc21d660a4c3e941028da6b1c6ca957943da5394bc8b7911fe83ce493993e71c40461096414c92ab054c07c217cd1b8e440c79b931830b86e0cd9e91de39643220c4c17b823aa41b8d9892de360e4ab0a6c989d24b451ac797963b31f652389ae122529c0de8c7b810f22c624b2894b8efb2d504700bd596fb2a886500adb140d1dfe610c9129549364a591ce22191b26563714c13b6111bd054c490e94a627283b94cbc8b60174639c48301430237446e08711232255447e89b613c62f245a14d8093b52b827898a7510b030704bf89e414e4322241e06851661335275e0949116a2f346cb862e8f8a2a5c8168d4f91d93348476090e152825665ec5b5f12a828964d3ca4514164be45f5cda41db62f9045bcc32912125fc78ec5b094d022b460aca878fa230fe69bcabf948c27a05dc0c1e9886309c515875d15512d805eb894a16792d465ae4a15a859332042958bf10702e964dd8a65175928105eecc7b156938e2452899e1a3b21326014c3d16b133e64cc4b48970a2e60777ccfd9350355657b8bb097fd2fc05d5cb1494ce287a5e4ca1513923360fb84ad916c027c45ce0a8195fc2a1056d4c5c957e21ac534cde390582932686c9a810a72c7e549cac3153922c24a349d195d92cee6d94750164822c25920a7994e62d4e5614a85137d343a5658a3a9ce2,
  unpackLow 32768 40 5480 75 9 0x2c1267008b61928161c5628a1c9a4634f0272091e10eb2d104438ab5977926266248b1a92bc22bc5a90823179c230a4814f9114452a86d63083710ba2a60454ca4b164131c642bca050fa521a64becb8197552c045404a489522319e5e1097398042e664e70ad495bb30f28400a32157a2148386cc21903c1b4664b8b04b722201e3528694112326184004752955b2c824c909618ffd28e268b47c298613b622b7c8129be234f246ac8d30e3a2b9e59f896a118a271451ccce2941d231e650c8978db929844c3d2fb93a726fcc53077510e426a2417c936112e329c4148a16105b21404e24b661ad632e664605a88b4423ac5070d88113125046dc4a1d183f28527648bb892a12cfa5a28a79193435e43648ca114cc2ef24905a318da5228841d897d12e230624328944114b2bfc5260a9f945c350c560092a195c18d85fc489e96652eae5c7ce0b9bab27ae4fe8a6615c82cd256c892a948a297aa790dd7153a366247c4a5c11992b905b79a2897dc25ec47b0882937430ca535ccb2903b2fc2778cd52155e269a55ccce094b624dc46d8ac996762fd84aa495314cc4a6e4c509eb10a82cba4ec88b393b428525b18a8718206d7e3ee08449530306440bc8aa114924ee52f8a1b1380263660e47f797e0353c51f489917284d78592ca6d94df2ba052448f430ac2db05d88b129678444a46f04c30c6227724a406a98ee71d4a448887113ff249444888838fca302470ac9ae12fb39764c9084a169c270856c4d6d945a27222c80c1994582a22584887b93482fbe47fc5229d3d253e59747e7154d2262508896018d2260a4f589ee1a6019446b99d04144427625228a9f14f123184cbca7e113a235857b47b310362ee44208927133627365158c73146f2d925088ad395c9245255a8b3613c12cfa4d24a5393ae2bfe51f49c31300232c59f89eb20f8,
  unpackLow 32768 40 5480 84 8 0x305c43acc601ac72d9c41acb6515032eb45f24939166932d24f94a1914a92e0e77a088b93bc2e104cfcd9b122e25064ba0c133a68246a2d8458590681d483a7c79f90b1296858748c88dd9203269bc9488fc43be24928b221fb0272c5c48b0b8ffa2eaa5180b778e65228060dcafd92f82b2659d89ab0b2a336e42a516e932d205ec9b887d12961dbe4290a2199ec2e524060814951523b458b4ffd10e3377243ec9090d6c2ce6448cee591ea21aa488ca34950a2eb45ea4d3a967e30da4504ab295c21cce616c9201443387a57adcaf0bfa1a763b6092f1457254e532091c8def29fc5f84cd48bab21804ec0c8c187628be4be88c510582fd2549cc8b190f64aa405c68e02082158745cc8b93ce20223f3caa408fb21fa33f482f1226233e41a082690252ee047a898197a137c464887ee16f52592805086f94872b9a7920cf018ad2d966c9072e10b82dac51f85c397bc3c424744a0c13c22440611cf6511952ce6538cc509739686044e06dc121420d64cf48699292200a486c7b3968323307348985989f3df85a94d7c8d85203056a50e492b3205055e4cf48fd7342e528895710891f7a5124ae99405278e3da495a139b255cdc20958136527aa3dc49e792ee35043f106fb9333308e4facbdf131d398e463490daa9c225856546238ce9023e4498c78894720645aa4c0a981f2f004cd48bc0e7928042e188398e4923fe3c6c9c9137b32dc41749ef96eb258a550c9a0975b1cf64d9cca7123822604ef4b7b9a8b26865e20be51a2b2cfe43bc9a89816254e4b88a721250321461b4ac6981b289c5db8b9593c529885ac09bd991d248056ecadc1d46,
  unpackLow 32768 40 5480 92 7 0x2488540cb5c13e335b254e8a2896e92d9044bcc9395ee322282ec9f395a22efa5530fec13ad32d45090cf8a1f82944479899115653b265e08ad636a61d9c4bd8986141328de4354903946b26d854f0abd16de1be6677074996f92c4a415cb6592bf24265198ba498602bdc5388c2836541fa862e4b3a14ab32d4377893a0aeb20fe329078d90c421b23d0ca049303261e416c8b48f4722f44c20a7c19ef32ea5cd902e1771304a3e10c0c2feb1ed65624597937c0258397491e8a2a23a055f4c951a2a295639b88f08ee21e543efc7fc8e7423ba4020b088efc317646f4c06960233226598d5895692f9e4b789ce97ae21f66f78a711825332643e49f62015263e3884a9e15a73aac552c77719e033649ca0eb3975a2cb24c4ca85940125025bc19e092bf25184aa078b9516251a5f7c803998f290252c884692aa2572480c8019398269660ccd6595d8288e730cc1e92532ec05174e4898a52fa64b3c99c924625e45adc9c914242b5e517cc08956a43a4decc94913892b406ce0cb095082d164aecc6518c028145d90b5415ef265a5d40ef80ce728005d50aa797692d90392cb031766286460b491a93ea2f5258d8ab1139927fc506ca5912683fe2e7148ff136b219a41f0b05976d2b5a5238ca9129f2d4665dcad48e4e2cf059b4959173f26d24650a5d167221fc5e1ca7b14152422596c8d216b62b385718abd15052d845348aa9983e2e6e56889aa206a,
  unpackLow 32768 40 5480 99 6 0x2ddc5660a8e999a2c163ee09dc1b682c5e4dd4b0f8f111e424d48bc3944a257e53848c7950823d4596c63190022cf046a4f4114383006d3ec6bd1010214444949ce95d129a841209c010962ef852a4efb944131fe624093015211c8456907e7149e329e45649ce9c29284e4d7c94b931b29ac69a0ae191342b1e87f0be394a92a4c50c0a8395d62ae26581b5796d527f2541083212aa271c6300ae896a121946394bb48fa92b984548b66165d292857b0b0016bb300e57f486c16b14ef22f608e38e462b403d1cbc71356276e58c49e41841693e4490a3a983b2aee47109a3140329d44c8497510d029e264509ee16493834625cbd994e52bc85190956155a28ee67e0da012e525e24f08be916732b2248c4a8713fd2fca50e09bd92462c82e7b0822970b2ab649787e0911e2146547ca129415370e42ecb9490f528948ae0a6f953f2e004a0c93610792ef26decd66943b2d8654c494b173f30b459408819453280251549f915e029d64954a95a2a31d2257859c811f42ec6549ca6f1634237c5c4cb01951e282056a8bd58ea02afe57c88f4951325864f3ca83151d26be4a28d259688313262aca5195f62fc45584a3c135f2b905184a1b93fb283052a4b3f234c,
  unpackLow 32768 40 5480 105 5 0x2eb259bc9ab169f355e563494c91ff16563940c0c90cc27d43708b9c97b028fc53a0a51149631905b08ca590612e924afc92416be327a4fedc0f8e5d1ff44768859149d2678472c902900a387e72c8bc014d823c6604cb3a11b835285deccfd96c1273c75ccb5e15892af064f07e0167e4aca62ecb12927127dc5bd4aea932225a65364a94966c66ee425091e973925c6481c8ba959c26a05670aa5104222826c248d792dc339a5c64be1961b25144620b86952628266200db7938b24f254e0a7c0fcd2ed4673099f13382ce24e4499715222aa8eb58705970d303e3e28885900d254c6810d0f1a822b287e44bf619202e0c4e18821116a2f524a00c9113882bbe449cb9133c5201e62ecaa4197530703c74abd8ce6201636747e290fc21d845c8976173b35143d349bd13e1286a4568b7496ca27624e74a0c15282ba455a4b191004251258789031548251a45349cd144828024380afb145b31e05858a42955b2b2052a4a7314682a745590a4a97ed2786562ca2323d7,
  unpackLow 32768 40 5480 110 4 0x2e403b38d32989c244669409129190214250b89ab935824124b3889e98da2e5e6740a5e9445276a58fc85c16502eca9ea0cb592f1264a4a049cb16942c485ef9a7f10b3288845149bc10c824f65258aa61cae29483d48d0499fb27ca594cb4191e81c7c566894091252c685d78c1214132f9060c097c189631be52948b1950a2dd656c096a11b42a905484afe945a409ae0e483290082ece6380a1b90252aa6643499f9714234a6d50d30135431ce533898f920428525b9cab015e023a867107821c00269e45e0ab315cd271851f4b0197f02d28570cb5d9f171c8c6479bf092f532923ea0ac494d82c924d8ca2094af2c884f9cb7691ac2c6257849c090fb26e85470ad1966b2eaa42acc7896f0295a5724a2f14992ba65410a3e142f27d45204a87929c25085894ada2383,
  unpackLow 32768 40 5480 114 3 0x1e1c65788e8987127644814c92935d23b85480b6a9673266e626ca4c97962ce0751057a97ba4e0049808c08c791c2a3e70cba91d02eea436c9f918ed631447648f414b21a5a56a083f9409343a5f20830963437c04af89ff170226708270a08942027ca41f885b917833b867aca3e160b275e4d489cb9c5f26ba522879a95402374586cb0616d62d3256e0a65a8e31eba56619ad129b339e44d0a63977f28cc5ef89c11800273247d896a90532c8e57fcb6495a023d26350cae14012c7a44b8dcc14712cbc6344b1d92fc32844c049f2129229e24ecc933931f24fa5568bb71e58,
  unpackLow 32768 40 5480 117 2 0x21c04de4aad8ecd2470633cb38977838666afcb1b154225624af4bf7147828005430e71143d2b3c4038b2910ea295a54149b4158d32365174a8b92f62aaeead480b160a2f1442fc8cc11d52b0a47f8acf96982c9a5cd4c8c947d24a24c58b5f143c2ae45200a1f9498296e42c8b09164b22a24178b3e949334b65ea8a0e96d72aec568cadc95d22f0c53fc9ba15341fba5c64a57a284,
  unpackLow 32768 40 5480 119 1 0x2f0457a0a7094222b2a5380b4218c3261e63b8a8f0f75303c44b4b31160f23225c9cb5414a22566469cb6996a3290853d8921151c286c5510a4d15382e8c4ef8ad6111b2d6853c8aaf22fc]
private def d0 : shiftOk pts D 0 = true := by decide +kernel
private def d1 : shiftOk pts D 1 = true := by decide +kernel
private def d2 : shiftOk pts D 2 = true := by decide +kernel
private def d3 : shiftOk pts D 3 = true := by decide +kernel
private def d4 : shiftOk pts D 4 = true := by decide +kernel
private def d5 : shiftOk pts D 5 = true := by decide +kernel
private def d6 : shiftOk pts D 6 = true := by decide +kernel
private def d7 : shiftOk pts D 7 = true := by decide +kernel
private def d8 : shiftOk pts D 8 = true := by decide +kernel
private def d9 : shiftOk pts D 9 = true := by decide +kernel
private def d10 : shiftOk pts D 10 = true := by decide +kernel
private def d11 : shiftOk pts D 11 = true := by decide +kernel
private def lOk : shapeOk pts 5120 40 L = true := by decide +kernel
private def s0 : sliceOk pts D 5120 5480 40 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 5120 5480 40 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 5120 5480 40 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013b73f : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_of _ pts D _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) lOk s0 s1 s2 ψ hψ hmask
end Mask13B73F

namespace Mask13B77B
private def pts : List Nat := [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16, 17, 20]
private def D : ShiftData := [
  (unpackInts 32768 7224 81 0x38567018f16000300000000000000000000000000000038686ff00011c272e0e00080000000000000000000000000070e4eb3a132000670f0f1c800238be7194f52800300000000000000000000000dff20a9000471b1079800238d48f980011d9236ae00080000000000000000001ffc00020000e221c510000000ce3e18ac00046ffcdfd800200000000000000000008fdc0008000000071f00009c5c3ab4000800000000000761c02980023864707c0011b8d00027124e80706000066ef510980023a928f900011cd2327000080000000344c0004000202f0002864c0009c600002721b76080023dde00040000000443800041dc0001310a0004fbc0001890c0004696000100008c0c0008000,
   unpackInts 65536 32052 81 0x7d337d347d0f7c390b3c00057ca37cfb7d23e28d00047d317d1c7c930b6900047d277d7b7e40f09c00047d8919410002000000000000000000007d337bdedee50003119800017cff7d040d1400037d55ebb300020000000000000000000000007dcafa0c00027d4b7b2df59000037d6209c400027da87e18f0db00037d497d1812a700037cb70000000200000000000000007d357d2b7bbe171b000400007d327da20f7d00037d47ba7200027a59e1110002000000000000000000000000e2a000017c2609aa0002e05600010000000000007cee7a1d05af00037d6223bf00020000ba990001137f0001132400017f0ce6dd00027c6e0cb800020000000000000000000079580a9b0002000012050001e89f0001000000000000000000000000000016560001eaf800010000000000000000128100011a7700010000,
   unpackTri 131072 9 0 9 0xafb9973c2bdbaa1dd5a8457d94baf680790c7c57dfca84667a71113a7902bf1aa9c137b29516c771edca0afc39de84cb22530ae000a85068eed5f5141a4a08750ceb48b929db77424b1755f914cdb996ac2faaa9b74229a0edd0c1aaebcafc8),
  (unpackInts 65536 10501 81 0x28ef293e26aa0003000000000000000000000000000000002a5627c000022915281e00020000000000000000000000000000292027df00022835266d0002000000000000000000000000000000000000291a28d059fe000328f62ba100020000000000000000000027b4000128ce288b5e70000328e33c3f000228e3289000000003293429de1e77000300000000000000002c68000128db5d72000228de362100020000295828e90c15000329ca15fd000200000000000055040001116800012927011e00020000292e292463e0000329d0230e000228a100010000000069fc00011fbf907a000232770001297583d60002000028e82276000229242ce10002000000005b190001005800013c440001232200012f5b00016c3f0001281e000100002a650001,
   unpackInts 65536 31532 81 0x7b207b057b6a7b1b118400057b2e7b237a927a8e0ec300057b037b1814f100037b2d7c8e160000037b3f7aff7ba810a900040000000000000000000000007b2d7afddd7f00037b3c7b1d7b070f2400047b167ae57b61079c00047af57c2f108a000300007c691026000200007b277b1a7af07aeae051000500007aeae6c300027bf97bcd02fc00037a95e05800027b161e5700021a3400017b9a06a1000200000000000000007b1a3b73000200007ade7ae705630003ec6700017af3b7440002000000000000000000007b377b527a7cdc4d0004e836000178c8000000027bd413eb00020000000000007b427b0ff0d1000300000000156f0001c2b800011288000108b20001000000000000000000000000339900010000000000000000000000000000000000007a42f242000203e7000100000000000000000000e1a3000100000000,
   unpackTri 131072 9 0 9 0xafb4a2e7abf127c9151b457e453be6b20121e057d8d46be35a9171bc59d2b95e86c5069fa7c2c8e62a288ab218a1d4f02ea41d232b881bd3f255f8d9ebaa55256cfd8e1b127bc955e4bed5f90fe9096774889b4c254bc2875e539623e6eafc0),
  (unpackInts 16384 6310 100 0x628d88c641da7d0010000000000000000000000000000000061398a35fc1647001189c62e1896000c00000000000000000000000000018c0440800261819517c54003621989300080000000000000000000000006685ca600098a7626191f4c38004000189d62e18f5000c0000000000000000000018c162ddc80000d86460ec00266dd9517a000036291630000993a31500020000000000000000019b76568f5c000d81868d400200018ee79b8002604da2581f0003615570043400030000000000000066a4001000191c3d800020001002000595700000026281a0b000800000000006a1400155400015b78bdf000988161640025eb96a30009af5724000264155c800098e36594002000000000000006a5800142fc001142000164400016690ec200098a9659400268a800100019cc000602100040004fcc001676400169080014e7c00173d80015bc00015264001,
   unpackInts 65536 29676 100 0x7402735c73aa77240588000573f87344735ee517000473f875cf6986e1ca00040000000000000000000000000000000073e473c506230003740273e373c075580563000573f174a1035d000373a676de6c4de1e90004000000000000000000000000000073e673e873d07491e88700057400741f74f003aa000473d7740b7486e01d000474237584dfcd0003741172b500000003740e73fcd869000374c00a3a0002000000000000000073307528e0190003732873a7751d0583000473cbe49e0002089e0001728a0f5f000276aa6677e1b500037520dfb300020000000000000000000073ac7760083b0003737670d9045b000375d4e3d9000273b0025000026bcce22a0002000000000000745374217349e0a3000400007392ebcc0002e3cc0001771c067c0002787105bf0002029f000109b600010000000000000000000074857505066700030000000009a30001e4450001000000000000000000000000738b73b7e15200030000d7600001ed4d000100000000000000007490e38b00020000000074a006b5000205770001e2e80001000000000000000004840001e384000100000000,
   unpackTri 131072 10 0 10 0x2beea7118afc59807ce7bd5f8d38969bf649ad15f893fd89948ccbda7db8add39b9a4e4027dd5383e9e51abbd260d7445b9f52cc8be7e61150657e05106e66172697a0adcd4f6688d3b1657e2d589630575370a940cbdae76a333fe9dc5abefa711d365ca2df4df165f0739139ac74d466780eaf90),
  (unpackInts 65536 18632 49 0x48ca30bd000248c6497900020000000000000000000048819e9b000200004861393b0002000000000000000048db55270002000048e147580002000000000000000000000000000027ad000148ab448900020000000000000c380001000048dd0000000200004b7d000100004c87000145dd00010d2e000100008c56000141c700010000,
   unpackInts 65536 33299 49 0x8207ecd1000200000000000000000000000000008215820fde550003821a8219000000038215dc1900020000f4690001000000000000000081bfbe2100028206fc2e00028231060d0002d2ae00010000822125b1000200000000824220130002dbcc000104490001000000000000000081bfefec0002000005da0001000000000000000000000000b44b0001000000000000f0ee00011f5a00010000,
   unpackTri 131072 7 0 7 0x57e44ee055f8d7676b3e6ab2baff3efc2eb3bdabf22146f6d04d34af1ae15f190f3ad2e6c579e2c053a4c57d7ed12a5a9ee263b6dabf422aebcafc8),
  (unpackInts 65536 36735 64 0x8f88880600028f7b8f5c00028f7b8f80904486870004000000000000000000000000854300018f908f53c63300038f47909d000200000000000000008ef8000100008f678af300028f988e2c325e00030000000000000000935100018f46f9c9000289f5000100008f9c8db020af00030000000000008d50000000028a5300018f72720f00028ca71982000200008ec38e2a000200000000e9910001419d00016efa00018b740001746b0001000000008fc30001,
   unpackInts 65536 4547 64 0x11c2119111886a7b000411a8116e102d13908015000510fa10850002113a00000002000011d71035000211c711c2125b15ec8f120005000011d511c3116c7913000411fb11c267dd0003122212b683dc00030000108400010329000100000000000011ce128a0471797a0004000011a96509000212768cdc00021140119881280003000000000000000011ce23170002111a806400021026000162e500010000000010972cf282ea000300000000000075e300016d8d000100000000000000000000000020a200010000000000000000000000000000000027957aac0002000000000000000000008620000100000000,
   unpackTri 131072 8 0 8 0x57e442e255f916f46a60fabaea71c97481913c2bf07a96d2e1a938f587695f91d083a211dee5a702d378757e433467a8c307b09135551bba3c4afc8b66f6117250bf8047afc249dba838cafc6),
  (unpackInts 65536 25869 81 0x657f64d900020000000000000000000000000000000065435ccd000264da6526000200000000000000000000000000006522aea7000264f0656063cd0003651964b663c70003000000000000000000000000650f63d000026519648a3571000365706582000200000000000000000000000064f00ea5000263635e6400026532654244730003000065366520577000030000000000000000667c568d000200006505657e000263f03bd00002656863f9000264f1695c0002000000000000000064260001000068da0001623c0001acab00016520652d0002000000005e97000167980001620b0001651043c0000264f2644b000200000000000100000000655c00013fe50001403700015eab0001637800015f4d0001000061620001619e0001,
   unpackInts 65536 32159 81 0x7ddd7cf87cfc7d26191000057d147da1000000037da87d897de41d32000400000000000000000000000000007da07d8a7d9af13900047dab7dc1166c00037d6a7e3317bc00037d6b7d760fa900030000000000000000000000007da57d75eeef00037d787d91e72400037d677ca37e41146600047da6c82100027dde1c840002806c17c6000200000000000000007d167d45157300037d990af100027d877d8e0fff00037da3be790002097500017df4124c0002000000000000000000007fb5561e00027ecc0cca00027dbcec8e0002d31d00010000000000007e60e87a0002000013520001f47000017ed01bab0002043b0001debf0001000000000000000000007d53e32f000200004b59000104420001000000000000000000000000e6b400010182000105ce00010000000000000000f5d2000100000000,
   unpackTri 131072 9 0 9 0xafc7a9362bf198ad329a957e0576da5ed1306457e4386f69e85389ea4ebab59ee8f139faa380c5a768524af8a8c1156ffb1b633abce04ec09d55f8fb3db8c1156fbf216f31c39006338095f910f9285a84fa064eff3730acbec6f468e76afa0),
  (unpackInts 32768 8168 100 0x7fd8f3b1e4700060000000000000000000000000000000000ff19e5c36aa000cff01fba3f188900002000000000000000000000000000000207b41026c940019fce3ff871740019fb93f9000080000000000000000000000000080e505e70d900067f5cf09a0ca00067f350032250000682f8f5d1ac00006000000000000000000000020143da40008fe3a6b900047f74f2600023f407c888ab80033fa279a912580030000000000000000000670d0c600023fb04da40011e97115a0008f8117c500047ff903e9e7300000010f7a1d9600040000000000000007fa91f600020000000000000003fde7eec001204b3ff22204001800000000000cff000128ae000508101cb00047a18000a0782b120008fc72cc800047f2d0718002412400040000000385e0004dc680013f6a000508f9a7300048a4c0009f8642a4000bd3700013ff8896000100000000adb80008d7e000268200008940000275c40009ab000020000d6780014c5c0004e360001,
   unpackInts 65536 31778 100 0x7c297c1c7c7d7d1b7a707dedeb7e00077c1b7bf27ff50f6800047c347c1a7be57ccd8d99eb460006000000000000000000000000000000007c2f7ceb7c720faf00047c1f7c07797d7fd264b2e88300067c077e2a07a600037c1a7c057d0e9b9be80000057b96172d00020000000000000000000000007c1b7c857f30109600047bf87b477d0b70f6e5be00057c6c7c8b7bc5141e00047bc67c9ae24a00037c157c5ce9a500037da00beb00027c9f7cdf936ef3c4000400000000000000007cb87bde072c00037a527ef56547e71700047c247ca9ea0300037cfa8538e84300037c31c0f0000219e000017c08f111000200000000000000007bc77e4a07c8000300007c377db30d2900037cca13a300027ad46e95ee6f00039501e5ee0002000000000000000000007ce6794813900003700feba700027c68eeaf00021cb70001cae100010000000000007bda0e8b000200000000ecba00017d0001ec00027ca2e6660002e9950001ed04000100000000000000000000000000000000e655000105520001000000000000000000001925000100007dda0000000210ea0001df9600010000000000000000000019ba000100000000,
   unpackTri 131072 10 0 10 0x2bede6b3eafb29e784f8195f8eded99b85501fd5ed125b493355115645d2afac9e844c47a86a73aa08d2aabecb0a575248a7954e8d6760b48aa54614ebda5fdb2f9c9f004d6d2631f327757e2510d63fa33389cbdf5238a5984acabab9fabf227fcb51cd8b1254a5a56255fdaa21a561da1df0af9f),
  (unpackInts 65536 26296 64 0x66bd67d567830003000000000000000000000000000066ce0fb7000200000000000000000000000000006684666e686e000365edc75000026676673966fc000300000000000000000000671467720002669a66d609b2000366b9670765af0003667d66fb66d50003000000000000000066ec00000002000067a12232000266d20cc40002000000000000000066f965fd00021539000167346577000265d665c30002122d000168326739000200000000000000000000000000000000441d00010000641200010452000168f4000166090001bdb900016a5400010000641e0001,
   unpackInts 65536 32774 64 0x7f859d08000280077fa97f2b815aee80000580077fd67f6f7e3f7fd1118300060000000000000000000000007fbcc4f70002803aa43d0002804380ee82167fcd000000057f9fb7c6000200000000000000000000801e80f48153ee8200048086ab99000280cf832f7f031189000400000000000000000000000098a600017e42810aee83000380252538000280be7fb3118d0003b45000010000000000000000c3de00017fed28e30002a72b00017f9a118c00020000000000000000000000008189ee7f00021cba00011d0c0001000000000000000000000000ee820001aade0001118d000100000000000000000000,
   unpackTri 131072 8 0 8 0x57df5a4515f913872903cabf1670b9552f9c392bf1e556102e4c02a595a15f913881abf9ce13e70d33e5757dfd5a2eaeb7d4c0b59adce3fa980a0729c33d054270ed3885b01f4e153a980afb0),
  (unpackInts 65536 29500 64 0x723681ce0002735872c80002000000000000000000000000734c72bca77d000372c86cd90002734273c487c50003000000000000000000000000732772c60000000372cf718f0002000000000000000000000000000072723efc00027228a6fa0002775c0001000000000000733764fc00020000000000000000935a00010000000071ef0001733e6fc800020000000071c7c499000272bd00010000000029760001000071870001c3af0001712f0001000068ef00010000,
   unpackInts 131072 34795 64 0x86cb542880009101a878976230000c0000000000000000000000000000021e990fc624760001800010fd8881e447b3dddc000888d379f78000800000000000000000000087ff443f3ba64000687ed4418a1d305184000444073cf1c00040000000021e65112a194500018000000000000000000001108b0113000128b9c0002873c7a69000080000000043f79089c0004000043f1bab1000040000729e00005d3140001000000001e5320001000000001103e3db400012202e133e00028eca00005f1da0001447c864b80004000000000000000000000233e8000400000001775b800040000000000000a76000020000,
   unpackTri 131072 8 0 8 0x57e4712455f8d30ddaacdaa98270112ac4a6e02bf2279e135789ef05d09d5f1f582a9fb2cff5a862957ae5148ad81a624137c58c6ddffeb1c7cafc8ac23ba1269ae57893b29d3f5aac438afc8),
  (unpackInts 32768 18328 81 0x8f611f55c3e00030000000000000000000000000000008eff1dd83f080038e6efe3400100000000000000000000000000242f465000051ec0f3a80028f011c3627e0003000000000000000000000023ea457800051e5a52a00028ec91d1d92000038f2b1db60a88003000000000000000000136a000080008fa7167000100008f151c980010000000000000000000a402000639640a000051cc621900028eaecb980010000000000000000000000124a8000a76300031dc25a100028f0a000000147848f1a0008000000083e200064322ba0000519c4000c79f8d96000a3c5280800052780000a48f0002000000025ed0003128c000b07d0002bee0000afc100032c0400080008c4400062e70001,
   unpackInts 65536 29379 81 0x72ad72a772ac002b000472c873a67278df0e000472b5733d70eedf20000472cb715cdfcd000372ca726d72a2098800040000000000000000000072b9758ede520003737772fd02fa0003734d7003e05b000372d6cda00002000000000000000000000000733271d7e36e000372b472db03ea000372c573b6e47b0003729ad76a000272eb00000002700ce26700020000000000000000729b73d2058a00030000000073e7d8e500027118ddcf000200000000000000000000000073ce04a2000272c6125e0002e3dd00010000000000007159042d000272d07150e9f3000300000f4a0001e45300010eda0001d177000107e10001000000000000000000007197ef1100020000724cde560002dd23000100000000000000000000000003e50001e0150001d6dc00010000000000000000d4f6000100000000,
   unpackTri 131072 9 0 9 0xacda7c592bbce7d332ae857d7cf95269652c6a57a2cf04675d3376a9e04abf1e8e0569ac974ace02632caafc8b0f9d0a1aa615c7789ca8c51f15f8d40359cf14b09a9e69510e97cdbfcf15f912d43aa30cb91a757b29bbaa6a565466ec4afbd),
  (unpackInts 65536 25305 81 0x627b62f5624a6e2c000400000000000000000000000000000000626461e7679f0003630b62340002000000000000000000000000000062a0634a77790003636662676820000362ff6364634e5d320004000000000000000000000000000064e0658200000003000000000000000000000000000063e04e410002630f64636694000362fe62e64e290003000062d862d262b06c96000400000000000000006296622b0002000062ed638d69c200036205611fb16900036337635562f400030000000000000000620b56d9000263286fa1000261af740f0002000063b163d5747c0003628c653f000263c0689a00020000000082700001642b65460002647575fd0002000072710001624d688e00024cfa000156ac00010000731f00010000639d0001f0e70001655200016347000165f3000165c500010000,
   unpackInts 65536 28808 81 0x7087708b703501570004708f706b712c7a38720ddd840006709d70846eaf0dd4000470937097713276336924de36000600000000000000000000000070dd70486f6bdfa100040000705c6f8700670003706d70436fa474a37014dcd6000670d5702a7097e03700040000000000000000000070447130d95e0003704170b97a2e6a9bdeb000057080718770a6e02a00047051714573f26d0ddf26000500000000000000000000000070b16ffb0ad900030000714e70ebd6d90003000000000000000000000000000071d90000000271c56fd87ae6de7000046f886e477900ddb70004719bdc2b00026fef7110e11a00030000000000000000000071a3df8900026f3f002b000274b371f3e0ca000374d26d7bdd9500030000000000000000000000007740de26000205610001de8e0001e0eb000172e6ddd700027193d0d200020000000000000000000005290001e13f0001db5900010000000000000000dd5e00010000,
   unpackTri 131072 9 0 9 0xae1e9b17abf166c07366157ad56006af0b481057e44d0d2672d324da8332ba3e650d3e609a4be16ba6540afc89d28ccbf267f94ebd9a5c4dbb95eb12d03997ccdc0abc1f380999594d0e95bbf3dca9910d0ac5a4e140599998d06a27a04afc8),
  (unpackInts 65536 18541 81 0x4865487c491e000300000000000000000000000000000000483a4ad20002488a482633570003000000000000000000000000000046c24adc000200004872486948852e750004000000000000000000000000000047d548d72e48000348074b28000248ff4ff1000200000000000000000000482c486a00020000482349770002486148904523000349ea00010000000000000000487044d80002484841c20002000048616d50000200004a790001000000000000490a000148ce488d000248d8459a0002486444f900024828000000025a5f000148be00010000000044cc0001477f000143a70001487e4b96000249fb000148012bf3000247fd47fe000244030001000084c400014b4600010000481e000118d300010e5800010000000048040001,
   unpackInts 65536 30925 81 0x78cb791d08ab000378d9782e07a100037911790be3f90003000000000000000000000000000078cf781b122a000378c1791179f609f60004789179207607e52900047958787c0b66000300000000000000000000000079c10879000278b578e976e4e103000478ca129e0002000000000000000000000000000078cc7892de4f000378e97835de4d000300000000000078f8784eede50003000000000000000078a27aaf00000003773207a600027882e431000278cbc0430002790878a10945000300000000000000000000dac80001794508d10002d1df00010ceb000178dcd7b000027abddbee0002786aefbc000200000000000000c6000100000bf0000178f20eb70002f83d0001e6e9000100000000000000007b43092400020000e03100011019000107720001000000000b7a000100000000,
   unpackTri 131072 9 0 9 0xafc399dd2a85661634de75391d06ea5d6d33205786c94fa7cb549ada85babf026ab93af5a78ccfdd633d4afb99fe1d8602ad9f1f8976d5d56f95f8f3cdfa256c125272db411794ebc71595f0fa624a5e8521b6608d7661a200cef126a2aafc6)]
private def L : List (List (Nat × List Nat)) := [
  unpackLow 65536 60 22086 0 15 0xa6b5543d4eb149cb4a584d255795526c56ed4c17c3415e134d4f4a784bcfb07242a556e5afc1385038e33d064625473d44b34b6c4797515a4bcfcca44e0736d43aaf3d9a3e4e3c4f41ed49c74e2c4ca649c44bceac13542855cdb90d3b7f46fd440648d747174a0c503e4bcfd5993e9e3c634ed240af4b064fc1517147714a434bced4d4395c431c44f446b94b2349ee45df49a84bceda9a4265468e4d07412e4f2e4cfd4ba64bcfdbf642df3e954c4e4f8a4aa849584bcdd8e6443e3dc9601f415f4c1d4bcfdd634a83518a48d54be54bcfda5256d4428344814bcfb766570bbbc64bcfe428461c4bcedf594bce93b6,
  unpackLow 65536 60 22086 15 14 0x8f423b104bcb4d7b3e623c7d4c654ef753a84fca4346500a4f164d9a56f14d0955ac63bc52b55c67552e5dda5849d03a4b9c52c241b14ef34f6d8cc440204f4c3bac4b0765675a8a52c859f94ffe4a5f4e0759044c9b56c0b617520e38ba3c413c89355a356a4e6d4d5d54054f6b4d9d401293c8417f515445444caa477850b451d3588e622e4735543e546479794d2d7e6b4f48541eb742403646d44aad4f90518a4e154b4a5100940562387fbf31e0446b0ced5ed44fe45a10534b48f53bc34ba32eed4bc030b8379c41d048874e1452c3482a5b064aee4c7a428e9fe54a57602e5753561237384585436a501f483c6456506b58d15c225714bbb43e4b46184075423d47bc536e4f404bc74fe198bd3f765efa07e3632a4542640b5c6241064b1240d02aaa5679304837f140cf4649420d498c4632514848e747b5513f9ea12e4148966be3543456ee526c52995b516133b7624fcf401936aa405b3d024a25497b44f650494dd248a34cc9a1f256ea3bcb54da566d62e747674bc15a74682157695394555d5ebc5531c5ab442455c955f03dd74b3951efc01556f64bb36243455943c02d484300288545343a913dc24a904994409f45e2575e52614fdc45cc4bc18b7e47774caa548d5cd99021522452a741fd5c534db853f9630659ae4ac7c74d58d34a6349e04c41b406598d3ee4495a5b1561e253c35161526359d9560bb26147934fce4bfa4ccb523750735cbb951b76604c0152715e5c58ad59eb59c659ec513152dd5dcd5f1e5435571dcd5c497c664aaaae4c1f59aa4d975c4d5b1656ca5580542853a25a9961cc54a08026b7434f845927895153794f2b52c64f8753b257b055f854575796551c4f915bf9516653e974c6,
  unpackLow 65536 60 22086 29 13 0x7b314249352b581446dd3fd94797395b4fab540d3f9757bf577e4ba66fdb4fe56b994c8a44c151a2760d4d3f617e539451d23cd244ab489647dd5895419b4c3a5e3a5ad7501cbcc54302486549bb52de512f46af83d2529b5b993c0f4b0d4eaf4711580a4ee84c6d451952d553033e7750b467be660f895f484a6714184c648555b76063610043274ad5412231c679c3304a356941b342ed4078402958953e95450f52ce55b384d8462c54314db5753a567d4f84331f3c5b491b4fa75fd831f34aae52126dc33f8954934abc558242554dcb59bb4614658152e6474a500f5aac5c4cb226423d43514f4549664dd8588e4d1b454a4805751c5140444d434b44fc3fd855f950325af64d87480c5e713c5169934f4f4d9558464e245e7940ef57b0525c59c458706ca8813a50a8578dbf7c372235b149814b4347cd4c40467849054fc74fbe73094a57521550bc5ff5590e55914e1244205ce2586a60f85b3e55184ecc4f57584954d457825ec74f8263cb4f0c51a2587c57717c7f5ce55717ce3f41903a5b5220597b541843e04b81542c95574a5f60855f49445a533966c8582b5c103c2b5bca6515541856267561411a54605c31586359384a4942e14fe95089b4353e804b043f7d58a23fba43dc4a884ab343bb4c35569157a7831b5e3e60e6533457dc49f55a65592a5f3f54eb3d5c7ef860c1480c4793554643fc48eb69c445793e1d59843ec962b8569f7701b9ba4323503546c83a08410a715044314a8c47ba888250275d8c67934915464785f949dc513148674d7b4096466c64b65a0171343d43525f53b34cf566b96086530e692f4b7554de4a7b5b9454d0b79b43e737c44b215ff34c83903b52b55207585a5764360b5e135e446b2c59d15cb35326492655bd67d969dd61864f4d65bb8c5d5ae94e94412c519054db54595b495c896632b4b550934b2a479262b187455367570552d551c15d7563854d5d5d1b5474646d75315ffa545859b55b6b5d9748f55c0b692f5b1a585d4dae58984b7c4b03c7b144ef47f15aaa401f42ff516788893bf73f5f40b16786507046254cdb59e66b833865a51f40024a5d4a4552e65898431935a828253dd435ea3f6c4b3245a54a3649eb4c6550594fbe4d785e0c941a416353795abf60c43f7c577d54533d4659505309538b5b6f635c4b7b710c503e62de585459fb483558784e10505e4de652085e2b756c4ec6c26d4e0680745e7a5c465d69597250df5b95637e5e3553545a5a51b458a74e136e1d4c0856f44f6e540c5ac2545a58a0556b51aa5d144e7964695298526c67bc,
  unpackLow 65536 60 22086 42 12 0x600e582f4e2e530c4cd0461f4aa0620c51245cbf5baa478e57034a8d50c036fb4c7b70b14fe655b65a6b5f0a46505314688038973c6656915f2e48954b1a624f3cfd46c739ab59f7594d668165c74bbe5ada4ee55a0f4f8750204e01b8834e9d434446f04fb046004d1e3c5e68a94d7a5a0b44d746d861594346513f50f7541d5af34c9050dc54cb567e6116478b799c520c4bba5f356b1b617857ef54264ab751475ed4827d5a6d5846659e5842313a4fd857273fc5592e58cf488a629658a75f25b64a473b46d644484d6c4f93520f4ead46df4e8e6cb05a094fc8590554ff46654ab54ca846f958644f3067415eeb620652f5528e4c21540367f560aa41c658cc442f5c7d62d947f365bd4fd5590554124c8455183e2145dc48ce450b4c2262e1788354ae65d0b493328f3f5554a744774a95531156f645f14e7956af789464d8606b653b6435453b4a2156e5559e4ff8689f6c3d6a6c6cd66a9d54375b48551739bd4c91515b665c533854c851a253274e89592370a94538510850595e79579543414b7458e34760b56236b03d333b8f4fd547e74b2a486249fc4e4751004a9d5736718c504e5abc5d884cb951655e5c59196c0e69c0542e510f49c663a24ac85ce94ecb5f334ebd48bc5c514bac66de4cb556ad40e36c956a574d6153e06c1b62fd464b59c25aec485a592cbd9d40e841f151cd48ee3c37431450014d5f47da55a34e1b50c06c12498647f66d204d7450da42055f876525592266515df434d638c65d91543859b953d55c8b3d974d1c5c0c58df503158e5583456bc5d3a5bb043bd52d547835473431968a0741f52d852faae553aa937ff4c3043d64d34480148084d8e53f25da76bc34fe5451f51d854a460755408653f56d06a9f61454dc84ca4471a5b9160d7506859a145e662d856f047675eaf6e9f779344945c6b142e6d86597e602879973c1c4c2f445c29415b342c593dc53e45457f3e7648a44d0e44f03eeb555951f8745f5f364d0860cb5af5555e419f4d094e123a2554e0565b47b0639645f464ce439d4bcd4d275c6346924585604d6e3769ed32ad5b3d6a79471c4cb54e375cb67d1c54a14ac259045bc953d75817591a6e534dafb3e5513456365232553e7abe580a594b5a544d034a4443db3adb537053d14cff5edb4c3b51476a744d5355224a883d2e517f495244304ee75dc55d6c50ad56207cf853495af5559952b35e53559544f550365cf95b4ebc27433e4766410e4616540951e4369179054f294789557f618d5c2d54e5563e606861895bc9581c4d0a6c994aeb5338516b65f85a9d4faa58c6587d56f45584b26d47b25a9653aa4ed360b22a793fd52be3420b390b39134b5545af3f0b4ab45bac4fd24f2943394de46f9f46c75647579e54c64d025023540151b2657155885cfa557840d55b87958441384350510f4cd63f5a4e5763d6601e68653d754c014ec34c8d630f57b8519966ac4e615a7748d1581f5dbbbf9548fd48304a58580f51d376ae50ba49cb5c9158ab5c35567656375085466858d156e657aa621247ee573e6500565c483b47905910560552ea5e2155ef46ab590c613a576e50ef4d4b58fe58fc54ea5517507255dc5b6251b5552555c1535d6cfa,
  unpackLow 65536 60 22086 54 11 0x4c844b17543d5bd55e4455d35b805aaf5332543e5a4e515852e952f463b93e626a9356ef5eca5483597f4a4762c059bf519f619b5ceb58a0564f49e855e04c3b5ec17f4642ef5fbd4bef4ffe50315382684d553653d360b656765ac0609c548c805b563c4faac2043eb144864dda4ada5bc24b4046bb4f3b5879527b48fa4d14628c5c734af156d159375cef58725770528c527f65365f084f7455db55cf562b4ebd5e4f62a9420e65b8603e632d56a556f4588e55f651aa54d8427260897aa44bb259074aeb593151fc4e5451d94c02694365d2512051cd646c5b76c86e41ac49e846533ee9435150f8483f466854d05a9c50ff501d51f04ebe5b3b512754ae4ce856115515566053284c6d577c550b53b055b24bd3645b4d545bcb5f4e45154a4d490c4e1159b155bb4a564eff59644ccc61266e70675c84dd48345c870ac171e34bcb6177647d394f4807464a31fb49e12fdc3cba3e7b41e63de6484243ae51764ad948d0495149a954555b1162a955e65b6157d05ad045bb30a24ae64ff14f8b4ef765745efa4c874a3a49114842644d4aea6a0b486b65b153894e474de35183571b4eb1480859f860fa5ab3488449144e844e9553256a0c560949ac5128571e4c6a55275a7b806153bb5360c01e449a48004c054ee84d354e3453064c6a56745a365b444f4749d84b814f654b6d68015267581462c14ed54fac572a5f884ea2533f7dc148d6519455b75bca543a54dd401c5a6f518d5b87633b57b952e16843646c5c42534f484b5995782d525152e556695dc652695a805c5f56cc59034a2c51a854525600533bc2ca47704391567d426d48423ae563805a1b4ef758eb55b64f1d5a6b56e1571c6ca7639f522d56005bc844cc702752845203508f674e548756104c9155f9583a62dc5bb956c25b0e4afa528d52706ece5b8b5d274a15595a541248ffb5a94c6b4d325b9b522c5db63ed04a5f294f49bc37063a514a3045fa431a45124afd505e4c9748c544346646592a54bb559d4caa523a606d50af5f28489c4bd858375e895e994af961ac68e45faf542c4fd5512c297e5ef054164aa265d031e15c5c54b5569748ee53ad425c5bc457f66c3c58ac543951e25adb506d65d64622617e6ffa4f25556c6566577051f657f85a9c5ada563fbd5454ec4d1450bc5c6d657563d552e4455f6c84472a5ffa6b5b5c305511683b605b48006b27535c5f4a52cd675a54f056e3770f61e9553c368454eb666f4fb269b5511b61305494538f52015449571d57c64cdd51c4425650604cd7541b5f06539f4a535498517759e45bf65521512e4f165a855a4673445fffbf37431867d45d254f5861ac55ce51274fa25ca158ea540b47a64d964fcc5a1a46da52254bd366d94b755a346c044d53627e53e1570a562c6eee514c704d5d795cf74870517c607351d44dff53a550254d0d69cb779a4c9457864a3058e47318603d588445945ca5603154a759726197bdf541675ff75fc95c705b785f3f546d592e537d65dc5f4e5d6d5c8b4d646334648a4e0255d75d1e65a649b456c65b125c4a5c3357215a36803a4ccd41c95b81514c3cb24b6b5a113e805f415329497555da4caa49125096547d62c44fce5bdc579754bd4c69538a542b5456525884e3579ec0ca47165d9751f052e95c4b52c15284531055e261e54fc653a34609515e53c34e884ec3619d513e5e3b5db354575ab8549d47605bcb5d8e58854fc759cc51595d8953ea4ed75c0854b94eb0518f57ed5f1363f84e895a7f56d8431955db519a5d0c544353ee5abb5365582e52d3540779dd,
  unpackLow 65536 60 22086 65 10 0x5f9b54fe545b5a4a52335cd949a254bf4a6a4aa84e534bf64504521957e7708c535253a352e568044aca5ac13bc848635a014854591b53225854398a421c65a8474c5be771e760bc80ba56c07545160160865f036dc863e059414cfe44cb34246b9638573be938dd3ba23ae14d6949e83cd74eb166d55cff5b854980492f5b1b5866625c58e060be50f759e256fa41bb65a654934fe54cf15e48581b5bcd525d3676598c53374b344a4d4c575bf24c63474a490655fb62944a8a609470c66165868644a151e50f5773e74de463a94d693e6c4a51347330ff416f3bbe392944d042dd52e948e83fb353d147dc47084de85851519d51cc56bd570e51445915522152ea4ab655b25491505f54bd681f502f4b8d5bff549f4d9244195d64684d46b85b825e64710f508e4f9651cc53b73e7f56a9500f59bb4c9b5bf64fb1589a5878504a528d3f3060575d73484a49c2599c848d54e4522ac0ba4810479550fa4dc8524847664d2a5a9b5a67503354ea51e75a005422581248c9526b5be170b65c8e502b5a0e52d747785e23562a682e66f459f6576e501a51c843355a3050375586456e4f7a47754ae442e44f73521d5dd84da367883fab593165aa50184eb049a459e04c9d645bbfe74ea43363455c4317400b43bb47cd4a6c51494ec451e455cb513c5b295ab45e7755e4528659dc610e5c456c935c7156eb6acc5b525844559157495b6f4f4162687a615909622f557a5a1d644268613d554f6b4aad647662a856855bfd47184fae542b5f06463ea5ff42c84adc6e26455961654be732ed350244ef3acf38224a58456d444a4ded41d7553249fb447846f1579c4f124dd75c035d6f559159ac510b5a0a51bb4a185bd65e045e7c557a5aa864d351835e364e8641d858d958ee5acf615464fa55be542b6415486d55ec8267600e4445533149ba3efa43464f7b573a592e44b14e2955164ed05b0852975d0e61df5191525c48ee5ff25a03c3434d47528c435b50214e7d499954a75f3d5de74d3c533f5e27795e5d5149b04bac41625a1d55295d02640655a959014e4546c656b82f4b57db46805670546643196bcf57a4563157e7502b4d6652ee565a3dd44c8249464f0c4c1f3ada72ac50104fc54c4a5865612f5dcd4d0f46e8571f5162b54a49da3ff952fe3ffd5e5853824103563e51b450d152715cff4d2a54cc4a584ba3539c4b935e6f3cdf3b70575d488757573ce2531c4fa25d8059685f387c344b795a445e434d8b628b69b64cf8591f478d503e67d551e7510b4fbf4c2c5b355434561f77f87b15475753b04d585a035967579a59b54ca05071585757b2575f673fb42340be62084de2640e5f3668bb56ec4147609544845efc615d52c053a45d0a59d1543351924db943405324527d5bbf5c506e2b68de4855440f5a5d63d4533e66b54c836ce2669c493250d571b056ba5fdf4807514755445ed4580773d4551555fc43154ba07038545d56f34f5856045c6d57935887588cbcf75307528658115eb25e944d9451b359fb526553c15b365cbc5d6e5ee2548e58b54bc051c4572d540a586d58325848558d592753ef4e92543b4a62559058455bde6a8a638956785d5d5abc4b8f4cf559ef5b0a51a4582558484df84eb3568a509159994d7d4a95510068bb5d9b51ac5411541f55d44b6c57545cd47577,
  unpackLow 65536 60 22086 75 9 0x4cfb549d53eb4a8741d049d556e3641349055db253a549dd572357b660e371544c0c4b4b5c295fe364f6640e68703a6236fd5a603af54e8759155a963f7b3710593e567664144bf35b665dc3513a5dee4d854acb49e05dee58e567156dab52bb52c4b07143553ed94a734c27555a45ff4c7c487b4d5c55e76138574a564240eb4fa451a54d4c432c5fec69f04cf86be84b3659d6483e55a64ea354f342da4ded5ad76afe4e4764c961aa56bf5ab246f451fe562548bb5e155a63596458fa506f3e646cd6475d486a58c95e5a571e53794ac74d925059b8c63b053bb13dc04766410f3ebd48344c2a4765571559fb47e45ac9504f544248984d6157d660e057e35b8a5a1e64185b774efa52b346135aea469d5aa052ad58c65ebc607067074b96403559e84d49492655e3507f5ea93d2858ae55ff628b466c519e5a9049d050ca406a4821544d501245e45a3f71024ca06299b93b3a493a2852224ae1531c4fbe4dc4495d51fa5d4c56224fb955115acc59e6638455565c184d11598a550a5a355602659f4db14e9558a55b255c3a503f563c5d7650814f1274824ff652ae58b9595751f8506545d54811550646a985cb3eab5fad641f4c6c40e84d12567c3c7e45ec66324e024563450d5af7afa947833ef93f1d416f461c604255ef42ae482450e95f125ba054d45e25554a544458205e735c7857be5c755d1661a85ed356764ce55f0b4ff756185fce5130423f5a7b6d77667a5b6e491e560b419a554452a46a9756d964705e5f67bf48e9505f5bf05902471f5f2656c35c59890863b0559b44944e3d4b575e9e5e235b6457e3c4034f2759b2526956d7544d588655ed4d2056a464474d336ac25e24471651894acd51bd64095476588d601151ab5b9c5b4c469a56644c1352314ed8489057056d9c46b2474156c853b249ce53d552b5559f538b518b52a94de93ba677f84ebd6121592b4e15608c5c46573a4c45523552e7c1a145d546c74a90469050274f4e4b39488849275575660e58f8696e60ed59e563c03a984b5557a75c8e4aa6599c4de6657560715c5a5a1a598c5a7c6d395f1e4ed0567b5dff50266644441d57b154dc7e20511158064f8b41395bc06077a23b51515c785bee577c6b7f2c1041043a6d4a0f3983425c3d8341923e554e1e5a855abe49254085479a5ade55d558cb5fa75e62551e5204586e52ce60a55c29608d58d552fc526059f56cca5ab16f555a2b54b15ab35e6a585a582a46fd4be6626259c070bd54bf550f5c4556ae5c0b3b8f6ea852704aa159e34fe3516659f240885fe858c16040535f5f824ddb635c54c35a9a55be582f58a8853555cdc3e54e6858ea5b2155b5581a5d0d53255159522d50f95687555250df575656ac5c5558bf520d574a4edb5aed55b75421428a59736087572459535e1654d45a1e655355ac5cc64ecc441e4e01518c58235e5d52715ce359f5406259fc624f518758504f5b4fae5980532159a74e8d534753e45022501856af5a9275fb,
  unpackLow 65536 60 22086 84 8 0x53ac59de53774b35541f5c5451125a7367c55aed580e58b05f65610d525c4ff243f75f8958e854494b825fc449f551a1554e5acb5589476558f857a46dc061e360bf5501465c60935c997f58442e4c1b5c6e48325a27612c59d647756704b8b13cc63d8b36b24ccc40ce3bb050b24a8f6f82530345ac481b56465e5267784f53538657e3522a4e635de34ee664e5663e6554373f5ddc47ed482c482360aa5ddc5f57592361df4fc24d72641d4064598a4dae4826513b2a6f4be7504b5f6355975645610c4c9855cd51ac548250f555be501b5ed980504dae4918ad283c3248df44bf4b8a513244a241da46ae5b43594a52e9616c59505f475096596d521c594e4d71448e4eb84aba5a7b5b6f554762dc543853665c065c7051035e5e4f1551be7fd665f863ef4dff50bb4d2254195c9657174f00588a783048904d204f60513a4b98608a60434889473f604345a6567b545c67e6bd7245953fd542dc41634bca55034dcc48bb51d656624e765693575b51215e04560a581553ad5666564750a65df8551f5ddf5d0a62395a6649ba67e24b224f0f506f584952c04959654056be4cd753f94c183cd75082649c661e523a8ac54b4f5faf000066364d8866f55ada4ed337af3f3332a261293b013c7a37dd453c442452ea49745981416141e25c1056234fd84aa962365cb85b18513b4ccc60615686554c51bf56ad62404e5e61a04de44e3254c341c849a63db252e9685253755003421c57d84a944a404e0a541f571755ec4bec43ad3e5f571d4aa947d4577d7a8455305fe6591c59c06c6f45bb3c5045dc5ec95979b28f456042b0446d519a501a4d5f333856ec562a5297526e529c4b105b925e2a56345cbc58c94f8852a24ba86a1664d94c8c611d5ccd58d05fe14203669e45dc582e5c9663cd6e125ac266605a805f5d56075b2d6f46625353244bc6663b527455946dd84a664b0b500b5858572b6063541d4e8c4fad54b74e5ec427415d409c50304bf4499a4a675da34e4450e543325dab5a36549f5695529d5fc356b5582451ca59c94fee4ca35b4359a256df59e973194e2e45ad4c725ff755b65e2354254b8c414e57d5857728a5459244834e853f5c5b4a5e525e52578544094ec75511644e596f4ecf4d645e1850895b58536a5a8d562ab3664081588541394a584fa057245b1754de5702523157cb5a325c7d504d528955a9537954b25b694f824f435a0d56074aae49865adf5ace54b7527d4c244e503e5955cd4d546b0d67ca5af8600f607250e05b634f6f4be455555a2457895faf4b3e57c25804547a520852995667546455a94fc8528d52b957a259294ea651fe546c70d4,
  unpackLow 65536 60 22086 92 7 0x6190553b501e633b5b6c55ba563c435e4ef16109610b60a3589852b858b34b4456cb50503ed85f9351ed459e678d4e9c576865fb574845a45c104ebb46ec52f55260631261f049ce5c184de4739a53e74d6e5a8147436492606f534265af61c9861f502859b9c084468f4d404ae3526654fa4b1e485c5295529d5b93602361aa539c58cf5aec651a61be5f295d9858c35be85d3857ce67955e0b48ba66485ebe54ad5cf2633050495a1d60aa5f7356846c2e5b92554e5acf67686ffc50c54f74542e5ed9482bb1c13d6d60156b6353005ba5398632c72db350493b6e3473446d433f40b34af74fb358dc46f4434e5b775e7f55f95b505243557e5b45571b51614e0256c454eb4f18519d573d5cd459a852164638611458a64bd454044ae2565c5b4678bb4d2b5d226263482e539d8d4133b050bf4d804d814f8b57de6cfb59da688832e44bba57ec524e5756519654fe5f0e583f57655384612b578dc1d54db74ac946d45af14fee58216a63567747bb4ebb45db50e8535e5285580961575f7c5a6d61bd6256533456045cf25d9652c146695add50ea42fb58c762066e84457e4c055049648e51d4698b6c195a6c65c2578e3d56415259e761383baf5f3c50c05d267b2a5f82509745d0528951975bdb5b345ffa5d79bcd036df553c4c6a52695b9d4e504dce593853065bce5143520255eb57704e5559925b5f4a94437450d75f40524a51ce525c481055e66a5c584851353f787197557653e758035bff6130498f4cbb5bc44502592e4b8d5973536151cf55e459064cd347805b8b4be852d059f35c15560e537a4ce65e13522f51925c49d05c4a2a5c1b53045a7f50f6566b5f5a5dd74a864ffa4e1e5d4c44cc4c5c556559f150cf478f5e8440154ae950ed5c925b85639c73755006562752386318540f57c656e655864c3f52545981608957085b625e055ef3592d5a266f556f5354925a0360134c1669bd5a0d57274b7f4b1f5ad85c3e58295929c9aa51c95c7e50aa4fb954d6585d593e52a257d8510c54ab4da15b2e4ef645005dc95bb3664b471753ef4e034af556815d03539f61b5561755024d734f6f4a3a5a7f534e51f8592558cc5bae4c65469d51644d6f4c575394582f482d549854c14e81519951505564539a5b75530b4e2b58fa56eb588659a8531f54597388,
  unpackLow 65536 60 22086 99 6 0x4c4454d1582c50974b2d4e2154aa5d095be55e02582e67966a0654f85c7e52765207532a50bd585369396a7c66c54793368450033bfd5d6b53db4f7f48c653de5a7753475f2f5267566750185dd158716b82558e571f520e5b4451066c6653f94820bcee3c8443794f2b469749a251e5534d447d4678556a637d64b656b05efe4db95a5a4a844b9c41fb3a2a54cf608c5baa64e65c9a5cc3636b528b5197402157df543e47ed49c96130532c640951dc56504a57629e47fb493e58a94a5d5246616f6bd94cc456a7570c4ad85a50491350ac72d45f5e511c47c651cf528f5b2e55a25d235a8bc0be6b004e2747d94a7453ee554558c3537152a35efa4b7856614f4e5c4c64944c144f0d686555cb55f151a06f7d56b94b2e4ff24d315c2358a05a1445814bd451435ca156654d5b440b563648bd586c51ed49ed6b3a6bd8521b5965756a5be052ff583055ee6dac4cab4a374c9357a65c60bfcf423e4eb545b15a5d55fc4b9d455450985bec567c4aeb4f355345502a53af5b9a57a856e050d6521c4fe7599161e349075b736f4d530b535852e652c054d45b0e542e607c5e2d507b68ae4f18611b648a6840507b59804192662685bd4f064ff35927618367a6501355f5561b585f4fb25581542652d0501ec53546d548d4640c45a44c85494a4e664b5854215a1d5831526a60f95f8658df58ab55304d09554e50ef50aa5e944f2452114e37514953b76d024e135bb5590d5169577744aa5b89762f41913f544fcd45a245655265538734bd4ac757e45889654e4d9a42f86a6759405270568366d051bc51f356db500a5a745694577b79ca52cab99245ce58b054a25e45517b57fd59d35c114ecd57de4e655678561b4d2b48114cce568853aa5d8b4d655c5d59784b604c715636648753bd492b591a580459c966344f8c57e359905cc7538f433b57bf51d24d7851aa4fa04e0457d863a6545b52c3505b523d580a52da54f854b654265529561f552655dc56e37760,
  unpackLow 65536 60 22086 105 5 0x52fe569c59a5569c570654dc62415fe346f152c04826454e63435abe634d40d74e4066894ee65ed852d45b514c2649ff74b658965af567a363f751d766e44e1e5bcf563651d77b036186686e47a050184f21529166ca42075778535166a447704b0058c7b83f4c2640604ee44af145584fd74fb34bfc507546294c7855d85820529f5ae05aa76a20468c5448534d389a4e1e62155e7b5aa75b755cad50284e305aaf47694f4c4a954dac471044355f224b6d42973ba24b9c4dc748b14b8745553e73657150a04b323b8b6a7066bc598452245fe15e9156d655e146c052785644bb5249da4eb63f44489b538f4a2856465bec610c538b4f2c506558524ff752614c6a4de25f37544b519668fc56c96b1c54cd4e325dc657fb577f4e2953b8549858805b9359d364ca4f4763b457d44c064f705a8d5db84ce448ad6b296f9f55284b935ea85be7718d4ca1509c5a6a53bf585d528152da50ca48efc8db45004bd0709c44c04b6f4abf582d51b055b35c675ff562645aff5ffb4af04b6f4e4753634dda53b763e5664158244fa152ef6b4d63bb5bb753e85cf7560d63b06bdf64dd68a9511352c74700639a5cf0577e5abd56cc61e4584bb72e4c4652ff5473546152d6242c41622fdd4a373eb335d74679514f45f951fd51e65531503e4f5e50355c415b015b2b51b357bb5637530a4ca5594b54ba544464884f414f8557a0470a5a6355ca53b547e558c8573c59314be162765899429c5353506f5bf357cc4f82506258f24fdd50114f134a7f4f0555a05abd4f8e4b7d545858d949a45a9354aa55ee50c15421506a55ee5614524256325a9b51a54e0276f8,
  unpackLow 65536 60 22086 110 4 0x5ea75b435af23e70490657984c3852725c5f595d572b5afa593a45e85c745d5c647d658c4e3e520655b9531d572275665b11468c6e2d4f5861ed480652c65f504b624acf535e55f068b35ce64d095fe6650b4b854aca4be651c979b54f70526346bd59cf55ff5ddc5f5857eb498ac2bc4f4f46be4ead563653d254215d935ea35b795033615b521f561a4d6c4b1f51ba49004031636b425d55224fd9504252195f4261905bea67b350de63955469587c55e46fb16173626f465a4f6956404b5c636c6417606f5b5d6a2157d171f06e5f56b1642f4fd0517b59cc590a5bf34dd2518d5b335af350e260d4c65c453e48e861d65068514f5b6c53375bb0594b540264d960cb4f745d835c70495c467b624c587e4f154c8e55425c3b52ca59d256194c49417c5abd58dc669b600a51f4486469d6562c40515c8c72bc3e755db95f9c5d0e7735654a6001627c5ac8572a5c3850395b7263e658fe4cce56ee6cb455ed7e884e49b9714826541853eb4ffd5c7d5b594b9557a358ed611956c953b557f55cb755794eb7516b4a965def560658b8479848da4fda565e521066764cf14ed35d7d4eb755b862565334589d535a4bae52ae4c675e89578e564f5559403759835ce75aef52f150754d58567455a557234e74524c515f51a459c65847572c7307,
  unpackLow 65536 60 22086 114 3 0x4f4254ab5555595562155af2583c65c15724553e4a3a51fb5f1261715f154b135ef1460e4c673f164c0047fd593950d25b9a59815b745f6454665b576728612759b248e23e464dc24fff53c752704e694c438c9e5caa4cff4cd054cb5d37517959cf4dc94fc4526cbf194557465c4b0441aa4ba94fed472049603d5050c45b7664df5929622a596161b062936314537d4cda622357e65243619856f86ebb5927616c64bb553563f84399412b4c7b51b660a6590a48f540b252d74c3246c0684064014ebf4ab45d0d567553534ab4500e676d4d165bc45285548f4f1f59b6572557f65cc95ebe581f82515243ba48519452285c795a48563c58a34ecd5274533e53f3550d53015ee45e244d9f57694cc05fc75feb52ee56c8567350084c605c2d560756a6474e612e57fc5e576424536f5b2c520157a9522a506959dc55d4552b64a457b8499957196a67630a54494ee94ae1572557a757784f6557a551b946e44a2255cd586b6f2f,
  unpackLow 65536 60 22086 117 2 0x5512615f606f556e4ec2517059335ca55a58565a59115c1953475cbe4ec26b634f055d0b70b2669e5990524c52bf58855c4655286167700f51c3507c50f156e262e463a466474a3644d15159754253975ef45d1d4eb355173f5d4b0f5be65dfd4b32529a601858ad548dc7b645d14875420150c557e05ce35d005aca4e324eae4f104f3151224a28519d4d1751a95f99558453134a094d4e5648647d44ec54eb56af4af047bb5c7c47ec51704f215b82586861205f3453bb5c6c552e5390580e52063fe955035c965a3c53ae509f53e861da581a4e27533b54fe5874542a57205a4e566955a550495e0d52bc50646a52,
  unpackLow 65536 60 22086 119 1 0x59b0551d546d59b560ce5d83520f4c7a5dc4474a5e8b5ad54df5508c49ac4aec54755d69569e5037538e54aa5440580e60fd62905459544f5438583b631b44c7575449f552cc5a05541751f1594957c45a544eff410a57584bc85ba353ca507e5990594e51284e4e55fb51c156d74f9c56a358305a7c7177]
private def d0 : shiftOk pts D 0 = true := by decide +kernel
private def d1 : shiftOk pts D 1 = true := by decide +kernel
private def d2 : shiftOk pts D 2 = true := by decide +kernel
private def d3 : shiftOk pts D 3 = true := by decide +kernel
private def d4 : shiftOk pts D 4 = true := by decide +kernel
private def d5 : shiftOk pts D 5 = true := by decide +kernel
private def d6 : shiftOk pts D 6 = true := by decide +kernel
private def d7 : shiftOk pts D 7 = true := by decide +kernel
private def d8 : shiftOk pts D 8 = true := by decide +kernel
private def d9 : shiftOk pts D 9 = true := by decide +kernel
private def d10 : shiftOk pts D 10 = true := by decide +kernel
private def d11 : shiftOk pts D 11 = true := by decide +kernel
private def lOk : shapeOk pts 16384 60 L = true := by decide +kernel
private def s0 : sliceOk pts D 16384 22086 60 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 16384 22086 60 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 16384 22086 60 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013b77b : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_of _ pts D _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) lOk s0 s1 s2 ψ hψ hmask
end Mask13B77B

namespace Mask13B7B7
private def pts : List Nat := [0, 1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16, 17, 20]
private def D : ShiftData := [
  (unpackInts 65536 32046 81 0x7d3e7df97e950003000000000000000000000000000000007d2b7c0200027cb8784e000200000000000000000000000000007e0d770000027d73791f00027d257ac37e5e000300000000000000000000000000008091679d00027d297d1c408a00037e7a826b000200000000000000000000732300017d7e706b00027cf27d23568800037e4f82b000027d147ee5660a000300000000000000007558000100007d096c41000280aa422d0002000000000000000000007c984d610002783300015cfd00017d217d20414500037d63797b000278ad00017b5800010000000000007d363e1d000282dd00018666000175538be400027cfc000000027d9f77ee000278b600010000359200015c0600017af6000180260001343200018116000100000000770d0001,
   unpackInts 65536 31098 81 0x7972794b78ef804d01a50005798c79b178e910ee000479557b37e1bb00037962794575bce86e0004793078cc000000030000000000000000000079907a867ae876dc1170000579b379a2dcc500037a95e787000279a07c33e5f20003000000000000000000000000786c77e974c603e90004793c73bb04a100037ab8db35000274e6e84800027a9edc420002dde30001000000000000000078ef75c782dd0fdc000479983d890002d15d00017a547b0a11d30003740d1da50002000000000000000000007be97d0d131e000317610001793aad58000272cc05840002000000000000000000000000030800010000b9a70001e78b000178e512d30002000000000000000000000000000079b3314b0002f4de000100000000000000002c1a000100007f0804ef00021508000127d1000100000000000000001103000100000000,
   unpackTri 131072 9 0 9 0xafbe8e29abde290ad49db57d75265aa0e4f46c57b44d6ca6f3f126ea2202a3862e233e0eab66de8269cccafc88e365362a541d43edacb1c83a55f79920e6f79d5dae9433aec0861561f095f0b11f6b8a8d4e86d0a0e3decfea524424d00af4c),
  (unpackInts 65536 35289 81 0x895a89609ab70003000000000000000000000000000000008a3d8cdd000200000000000000000000000000000000870e808b000289e18a1f00028ab0879900020000000000000000000000008cf80001000089f290ba0002000000000000000000000000000089c589625da300038a2e685700028c728a3a84a9f06b00048d4d88b00002000000000000000073f20001931200018af258ad000289d58b52000289d388b8ac550003898a8a6595f6000300000000000000008832f26800028bda00018a1e8bdc0000000300008aab9197000292d30001000000006566000188ddd19f0002e3200001893ebbd10002875200018bf660a6000200008a108c9400020000671400017cfe0001b03d00010000587d0001b84f000199550001000086d30001,
   unpackInts 65536 32252 81 0x7db07d9be51700037e227e8f7d3f98c7ef52000578150c0a00027d817f38f03100037de77ed41c6200030000000000000000000000007c8c7f9c9aebee0d00047e227e0cc1e200037e987d367bf1903f0d1800057e00df9800027e3a553700027f8aef16000200007e427e4f82d00e00000400007d19e81400027f3e79c889d31e0f00047f698331e809000350920001d76400017d5215ed000200000000000000007e37b63c0002000000007e38bb2e00027f3c7a2812d30003000000000000000000007e467e2881151a380004887600000002947ceb360002de9300010000000000007c497fa9101a000300000000dc210001198d0001ecb40001fac4000100000000000000000000000081560802000200001a410001000000000000000000000000000016df000108f2000100000000000000000000c7c3000100000000,
   unpackTri 131072 9 0 9 0xac21a646abf224bd933ed57da4b7f25271440e57e44b71b01674e8d92922be6ea9552c3292b94e8628bf2ade486b9b3b477498e176841758a155d7f446ebec14219f09b135799eecc89cd5f5d15ec976ecdd12831d3e238e19e3006994eafa9),
  (unpackInts 32768 14768 100 0x705ce7ddb30b76700080000000000000000000000000000000001cea3cbd6514cc1800239b971fadd797d7000400000000000000000000000000000073c4e9e9ce92c690008e6f5cd72f590006e9a6013800200000000000000000000000000379966007094001ba1b71ead83c001b97d75111b5c001b9ec743cd27400180000000000000000000000e6b9cb500020000e7d1ccc37b500060001d0fbe6500040000000000000000001cc7b2b60004ed0e72780027146f2c4001391d731f5848001c0ed38fe80fc001b4816dd8f98000180000000000000031465ac200099faa6670004e8e26e000026ee6c05400100007324e910ac980037f5efec4001000000000002481800111d2000605f00016828097c00139e3727a5098001800073f8e4a80013bef000200000003bcb00032500000c7cc0002eb1130a00026cec8e4000138e70002e32c00000020000f73dce100020000c76c000b25b00025918000b7e100020000d098001838200063658001533a0005f6e0001,
   unpackInts 65536 28636 100 0x701b706f701b71696fd8669fdce200076fe870696e096df900bd00056fd371346fd275166d7ade280006000000000000000000000000000000006fdd6fc471a06e83dec800057147702b73b96e146d16dca800066fd16cef7b0804c7000471e771be74ba019100046d9a6a8369026506de9d00050000000000000000000000006fbe6eff7044734bdf7b000570887042029200036f4f71e16bf66488ddd400056fe96f6e70dd0a3400046cd9646c032400036f356e8d6af3dfc400046ec573da0615000300000000000000006f476f60052b0003701f70386cb5dd2e0004754a6c376939dec200040000749d037000026bff61b5de0d0003020c00010000000000000000704506dd000200006ed5007700026fd61df2000271496d50e53b0003782a01940002000000000000000000006f756e1971aed74500046e75e1b6000270ca6d2ede04000370d303cd00026889de1c00020000000000007256798ce8f200030000000012f20001d8d2000168bedd9b000202450001000000000000000000000000000075aae8480002000000f30001000000010000000000000000000000000000d5390001dfac0001decf00010000000000000000000011f1000100000000,
   unpackTri 131072 10 0 10 0x2be267442ae6a9a2b4d7455e7b2cc59e59ccb7d5ee33a65a022cef2a8614af7e9bc7ccca26fdb315199e2abc366b413004a5a5cd3da2f993b15576dce0136c953b07d696c8f6a5d9f663d57dbcdcee62f531909c865e1ce72a11d1e8d59abe3e67df367e9aa0cda1e489d327b9c8b586969bd8af6e),
  (unpackInts 65536 35235 49 0x897d0000000200000000000000000000000089e278d700020000000000000000000000008a50afaf0002000089a9a1d90002898e8b6e00020000000000000000a84b000188f97e82000289a47ca3000289708a3b00020000000000000000787f0001000000008ac0000100000000aa52000142a10001883b000100008ab3000194120001,
   unpackInts 32768 30694 49 0x3bfcf75e2cd6000fbf2f7fd11b4000c0000000ef98e2400013b570002000000077c11fa8000bbe900980005e0480000002f03e02d00010000000000000000a7900023ae0000f7231ab400080000000000000000007799100c000800011ef00020000000000000000000000090d000200000000000159400040000000,
   unpackTri 131072 7 0 7 0x57e43890d5f91a231ad8eabf23846b36e8a14e2beefa981c8b68e7b4e5455f8d4fabea60463ea8e4b348b57e14dde72774de59a1b3cf17ba976ae61),
  (unpackInts 65536 12033 64 0x2f482a7a000200000000000000000000000000002f1d2caa00022f2b30d900020000000000000000000000002f072ede0cca000300002f0231450002000000000000000000002f037e41000200002f4d2fba00022ec936c6000200000000000000002eed33c700022e9600012c4500012eaf366100022f4d2eda4170000300000000000000002ec36a05000200002ec600000002000000000000000039f00001000069970001000000008f3300012f04286e00020000296e0001388900015e26000134be00011b3600011f47000100002d150001,
   unpackInts 65536 1413 64 0x5a1781a0002051e0531746900030000000000000000000000000000000005dd05f000007a4900040570096b730b000300006fe10001064c04e16b6300030000050c052667e300030000055406036d870003054f08ee6d6c00030491774b0002000004f473b60002752200010000000000000000059658bd000203597687000207106f170002737d00010000000003f18291000200006b0b0001000001fa72c2000266b3000100000000000000000000056b6a4100026b9c00014b5000010000000000000000000000007dac0001755900010000000000000000000000000000,
   unpackTri 131072 8 0 8 0x57c24b2815f79285cac722bed9c9cb25d6a522abbfe73533b02a528c2f7556db5bded4144bc32bfa350d157e46537a87e7a8ce989cf5301b8d2af399a23d3afa39bb45a39b6a530b637ecafba),
  (unpackInts 32768 13037 100 0x1969b2d265a52ba0002000000000000000000000000000000000065c8c7b4d09800366bcee14001000000000000000000000000000000331064ceb98000180006886bd300010000000000000000000000000021ca00016490ceed30800036612a70800133ec64a6c0f800180000000000000000000000b350000800066ea85b40013317773e000997cb2f76744763400200000000000000000000000d008ad5000268a0a7fc00132fd6698585c001b2bc66de8e08001b34a622e00080000000000000019028001686a952800138410002cc11f18800265e05a1c00133575b3ed5d8001ae0c69de000800000000000ac00000b5240002d31800000026350731000130ea9c6c0009972b1f00004cba59608002687cd5800010000000083e000083370002b5c4ce3000265a8f094001375d000256b4000b22338ca00098ae00016cd8ccac00100005d2a000533e800129d0000680500016cd400062d0800170c800056e90001656c000508f8001,
   unpackInts 65536 31390 100 0x7a9d7bfd78abea1a00047aa57a437a3284ff058f00057a6a7b977c2fe61200047ab680d7e35e00037a7d79b07364179000040000000000000000000000007b9779d17d7f7ca30c5300057c267843e6c500037aa87b00e41e000379b97b7f7f8b76c7e57700057af31ccb000279e1db490002798d76e2063700037c787e09e87600030000000000007af37ad67851ef6800047a5f7a1578dc125f00047a947aa1dd9600037a32e91f00028183e9680002dee10001755f13d5000200000000000000007b1b7b0d7e5b78820a590005000079d984a4107400037b8cdb97000273b377b8e27d00037a34eb2b0002000000000000000000007ce07bda7b5d136a0004789dec9d0002862e0fc600027b93e4a80002ed4000010000000000007b6a7c3782b90fba000400000000ec820001ece70001e93a000101b0000100000001000000000000000000000000808276330d1b000300000000e8e7000100000000000000000000000000007bb577f90b2700037bce0b39000214820001000000000000000000000b1f00010000000082af0ce70002e5b80001000000000000000000000f030001000000000000,
   unpackTri 131072 10 0 10 0x2a1a65b56aed591d84e3755f2d3d5d9e64c94095f574754a323d16b66464a9e9ab3d4dc76aca736f7a4a32bef2289161aa9c09d063e48112e4557b64e106ba2315c5ab07cdd525b1b3a8b57d652c9e13f14b97a46ad123a5a632f1e9aca2be7a83593822a0d049ef658c91514a0134d64273aaabb8),
  (unpackInts 65536 24001 81 0x5df15dd564720003000000000000000000000000000000005e0f60b857c400035e005dc45f0b000300000000000000000000000000005ddb5c1a471600035db55ca974be00035ea851fa00020000000000000000000000005d585ec300025e92587358d200035e035d93489e00035dc45d9b63290003000000000000000000005e7875c800025d8138a800025df468f600025f295de17da900035f1a5cda550700030000000000000000580159a900025b83639400025e916bda0002604566d600025dd058cd3e660003601d57e7000200000000000064d300015fa4000159ae403b0002587900015d0754f30002631a00015f8700010000000000000001bf5c00010000638b1e60000200005e2b75e900025d2139670002000000003bca000164a700014d410001584f000162340001476e00019288000100005bfc0001,
   unpackInts 65536 29380 81 0x72a1744e715f6ea271fb7a8ee107000772d37372761a0473000472c673a3744e76b775b1045f0006000000000000000000000000000072b072f974bd030f000473c972d66d9b7238768ae0fc00067226714e070c00037480753b74d57210044f000500000000000000000000000072bb71ca75fd01b7000473d86fde728b769bdf16000572f972660000000372c171b5000e0003742a0e2a0002729d71356fc00a900004000000000000000073a4779a0a7600036e5f73b26e59e12e00046cbf6cf4042b00030000041b000172020820000200000000000000007364782a08b2000372580eaa0002733e0301000273b8745de21300036f7104a800020000000000000000000076fce13600020000001b0001e15b000104510001000000000000000000000000000000000000000000000000000000000000780906b00002068300010cd800010000000000000000026a000100000000,
   unpackTri 131072 9 0 9 0xaf329bbf2bf0264692e3056ff4e186700b2b4a57b3cef1a5d273ca49e0fabb12718b37e594cccdc366eeaaf449bc6ce23241dd36eca9bdce0055f77643cad6754cbb41c934dde6a370f515f912ff9a7965187e6f3d35dc930ac3e167dc2afbd),
  (unpackInts 32768 2301 81 0x12342454224000300000000000000000000000000000010de28d3371800312241a6c0010000000000000000000000000000000000108022084643c4e0008000000000000000000000008ba0cbe536c00188d910cd99b400180000ea821282bd00030000000000000000000213c43c800211f822af1028003000023c4b6d0b520006240c46807c9000600000000000000020772868002000000004d10e93ce06000c47d88ceccf4000c0000000000000007e2088900042e7f3ba000200001e386380002173a1c9c0010802c436000834c8b260004000000060ed00020000000099ec6a4000aec880010c94000432be9660004000000004870003ad680008000025a00046260001b8cc00040000001d2a400045e50001,
   unpackInts 65536 28923 81 0x70da70c0aca50003000070f5703d6b776d0f71e702a2000670ba71e370e171a56d2e6f62df400007000000000000000000000000709cbfd1000271086fe2a63600037101701fafe900036fd67084721e68186eb2e1b50006712072c536e9000300000000000000000000cf000001000071021a860002771116d2000200000000000000000000000070b070966b0d72c102a0000571186feb343d00036fff6efd6d406decdf000005000000000000000000000000000070ecafd40002755b6946707b02b90004717f37c80002746e66dd6e2fdf39000472a234230002000000000000000000006f2aaabf00026cac71a000000003709e9bbb000269386da0df4a0003000000000000000000000000b6c8000179ce024a0002b92000016df5dd2600022078000134ce00010000000000000000b3d1000102b000012cbb0001154c0001dfa6000100000000000000000000,
   unpackTri 131072 9 0 9 0xaf7d9b262bed3a98185314707cd9928167639a57ca4e3767929d4c09aea2bf0671a730fbba894cfc6649cafc89bbdcdcead87539429bff5114d5f492f239f6f6071e7bdf4f4d9882c7d455f9138c68ea35a49e6e63377ab225cd786498eafac),
  (unpackInts 32768 30143 49 0x3ad5f3e4000400000000000000000000007624ea027370001f7d4e1a2000800000000000000000075bba0100008000000000000000000000000007a9c0008000000000000000000000000000000000eba1d9a4001000000000003aef4be90005d65054a8002cfa00004000000000005fd00008000c750000400000010001870c0008000,
   unpackInts 65536 14260 49 0x37af37e68eaa0003386c0000000237273728364ea6e00004000000000000000000003af43a07a4f70003379365d90002000000000000000000000000000000000000381c649800020000000038559f0e000200000000619e0001000000000000000000000000382ca02200020000349aa53c000203230001000000000000000097a300015ac80001a69b000100000000acba000100000000,
   unpackTri 131072 7 0 7 0x57de43b3d5ed19ad19dde2bf226d0b5866a602abf23a981d4c0ea60753015f8b3b10cd7c506fb778f492757e4551926ea3b6c291a3c95d6b3a8afc8),
  (unpackInts 65536 23766 81 0x5cd559e90002000000000000000000000000000000005dee76f000025cde5ce354c3000300000000000000000000000000005cd561eb000200005d355d206efb000300000000000000000000000059d1583200025d3b5dd2663100035c6746e400025cd05d7d51c400030000000000000000000000005d80209d000200005da750af00025d2c5c8a65f300030000000000000000452f00015ce45b23a35b000300005c5013cd00026561000100000000000000005c3c7c95000200005b10a89e00025e046d7d00025c296a1100025dd5782400025ee8000100000000000000016070000120a70001619900015cfd858400025ee43e39000200000000000077a10001527d0001526a0001748e00014ace00015adb000180ae0001000071050001,
   unpackInts 65536 31402 81 0x7aa97c867cbf1c7c00047aad7b5282c90cd100047a9a7aea77261258000400000000000000000000000000007a85b83200027a6b7ac07a43127200047aa179bd7e04089c00047a877bcf045b00037ac37a1001780003000000000000000000007acbcfb200027b28e86c0002794d000000027ac679dc08e800030000000000000000000000007a3d7c150bef00037b647dc715e70003780c79f900c800030f80000177ea85cf090500037a801e50000200000000000000007c89793af067000300007b7315f300027a410e5f00027cf6066d0002000000000000000000000000cb7f00010e0500017b0e0f7200020000000000007ac8e03b0002beea000100000d9b00017e4112530002000015930001e328000100000000000000000000e86600010bd1000110ea000115130001000000000000000000000000,
   unpackTri 131072 9 0 9 0xafabad30abbc6723ba44955c852396912972075719d9e51ff4b3a8c9aefabad64124e1df8a10c3986449cafc89a58462f1cb1312efa73ae3e415f73666ca8e346a8282ed3db7ba88cf2095f912e45a21dd3d064d173a799ece4e322753aaa8e),
  (unpackInts 32768 15279 100 0x1db5bcfd6988000c0000000000000000000000000000000003ba977f4bba8001bba46f9079000018000000000000000000000000000003b8477faec6209a000477fcf5a96858003771eeff5e863b32000800000000000000000000000000770ee8b5d5600037770edf20011b300008e2d278340000006eba9db13d3169400010000000000000000000000076b2f7b149300030000ee39de2b2a60006ec75dcf4324000600000000000000000000003ee07ab80009decaf3c0004f015f323cea0006e6d9f0f00027958ab840013b9777a6d7dc0018000000000000003b8872560009d0eb64100040001dd443390004f7a591280020000eec5d0400020000000000032b30002f19a18b800273300005fe680017c7c8fbc0013ce19a3c0009df73d460004f91c00080000000000192e80010000c454000be0d00020001c0f800000040001e4db31c000400010e50001000178b8000b10a00022c68000aa750002c404000adab0002c5480008000,
   unpackInts 65536 29712 100 0x745c74fb7390e25100047456743173ff6f4676ed059a0006746372ff72c877b56ffc05b200060000000000000000000000000000000074e472bd735de5d60004731374ef743e7416028e000574a57290728a794364840cf10006745273e179aa03b80004741174550f6100030000000000000000000000007477736772a973b40597000573fa74127290e4bb000472cd724875e5641106b0000576a57627086400030000000000000000000000000000750f736de3ed00037371775f73a2057b000473bb76f3755108d7000471e6774465a906b4000473d901060002741d7196e49f000378b903d60002000000000000000075e270b1e4380003748c0d01000274d0767502f7000374360c46000272066f5f0c4300037a1668e905e60003000000000000000000007033e04d0002672c05820002000074afe626000270f1e1da0002000000000000000000000000e237000175c40266000275ee0fe1000205b00001e35f0001698205f00002000000000000000000007949040100020000000000010c69000100000000000000000000000000000834000103cb00010b8e000102bd00010000000000000000e33d000100000000,
   unpackTri 131072 10 0 10 0x2bc8a6e14a47d9be14b0ed5f81385c9104ccd655e2d2ecaa490cc4be67acafc89b974c332703b37f297f5abd6674815294a01bd02f2971b3e9957dfcdf0a6ae338079c4b4a6826483396857d7ca14e943bd4c094f552b2fa981019399d5abb4a55a548f3908fcc42e58912a57a9634d00a7ceaafc8),
  (unpackInts 65536 22936 64 0x598c51760002000000000000000000000000000000005b6e547700020000000000000000000000005eca672500025975a8140002598e597358a80003000000000000000000005b14000000025d243ea400025a0e566600020000000000000000000059b15a3d0002000059ae5a409163000359a1484800025d47000100000000000058964d4a000259d393620002546d00010000445700010000000000008bb800015962a1e300024b01000100004d0d00015729000159bb00010000000000000000d656000141a40001a73f0001000057240001,
   unpackInts 65536 30999 64 0x79740d060002794d78d3dbe90003000000000000000000000000000078ab7952e5a900037925c1ea0002785379c174ce000000047918d4150002000000000000000000007822e94b000279bc7a7e845de91a0004797a78991b64000300000000000000000000000079267a02d53d000377f98129f6a70003000000007eace51000020000000000000000d3bc0001775cdce10002000078d3d9c20002000000000000000000001501000178d9e9bd0002f36b0001e7cc0001e5f7000178e8068400020000000000000000e52f0001154c0001dba90001000000000000af7d00010000,
   unpackTri 131072 8 0 8 0x57774fd0d5ecb550d7782abf0edbf3876699baabf227e3f18d18552590d95f375b2ea0025901a143165cb57e43d429e9ed3a4b965c54cf2a8e8afc79f98d551eb0c50d90e6b3b948f5dbeafb3)]
private def L : List (List (Nat × List Nat)) := [
  unpackLow 32768 40 5540 0 15 0x503c65909df910824925880ad9136c27ec54ddc6a949726984d0092c28d523405681ab48c471e223b788b690e220724fec951122724b0eef47ec0bf719043f0c73990e320a03c74a2391b22720496d79f92d226b4cd307fe8fa721344278a8a90fc22ce4965de70e421f304188802117f22264a80890121124b0ed587840ead1e223fa88db18e924ca489092cbf72228e47008de90db27e0484c8e792597cfa44548409393236247e488d125b7bee47e89ec92db25c045c492cbf1c210e4fb0950128724b4fe98b9291992352496181f945b6eae4969fff130724af095c92c28c6,
  unpackLow 32768 40 5540 15 14 0xa4087d591341cf050f84ff15e32b1e61317e29a2a2e664ec4ab009bf16e41c0cbaa0c261cd23b948f3126222e24dd0aa910b620c4433953f13bb1aee598468c260f256635dc89d11bd2f0270488d199142fd4a964a44894b16ac39d47000ecc2a603e148609167235a4d60f7f17c5263a4d64ba6110d212c51589f513c422546b44d90164727f693fcb3c963e751e3a788a410c8245c5f849e6104a2018a61472fa46e00003db480107932fd436d085211b70fb63de09f88b2f19e03c609a80f1b1ffe4cc89731222287e5344a8da63a2a84520481b934d2f6e4bd89a610f025ee5c14dec13b02eea5381d938ea8200c37207f512452b563cb893d138c63f611d45b6120c06884a8cc7a968f26882c9c8c78a7e28462f4c66e0ecb243244988f8932f2634462c8e993625ad84b108ee12182c046724bf990062f3659a98e20bf4185636f47288e742104401482212301d844eaca15b13f2b463038a8e8db7227a4f54af117ab2542639c9d2927d27be51159d48eb02404707490b0f3d2b9ec5608e28eba2fea3b6c94515ef28fc5644b9e96342da2583cae714ed737e49089a0900525265415d84126b368059a4a080dd71da024607b30d371df447c0901991027d84998951123f22e649f13e20f1b30d03058d63973b31ea5da0ab214822502f1d8897104d212a559c88290582906a3588aa8ffd30405ec8aa418f42b4c54a8bfa14592e0c4fd8ba1150a7be447f4a4229ca27345c04ad3936d1efa6290ae7970c2e805d58b68120e59604dc98f3114f4e825318bdb970026145430ad6940231265378b0097172d165bd8a4e1acc,
  unpackLow 32768 40 5540 29 13 0x1c1a2b665868a570f642cce6cb093d18661f66577c6d295d026a654ecbcc8f75259c693cd311325308465d887b1765245251acadb924626a25b38b2696d32b10e9649a5916221bc51408068f4a27a64cb0a78974e20ec69546099771269449489e812dd411457c48fe97132f40380caed174c28d4429caa99a60350a514caef989f2adc5271b328e8a2488448483b94bf22fc444c8b0982b2e2852bcae5955a1a3a3fd4dd596d32cae417494aa39d39d45070b1f1f4d1c0429dc78f036128025954b08185f1c4a56083cf99030a7a247450090191f6e592483b949823e446589d29825201e33ac96e19dd240c4b307d394b928643db898a95ad2e7e69d4c3c17be27245984d4b96601b1a54dcabf18a63a125a8cd419209719a289882f0d291eda4594a68124f277a53b4fed91d12fe6500c97c17192d5848a498f95a72eaa6b30e3f932658c021e86410f250b946ca8da512b02c8e29a46098e09219a34647fb1123221c3ed094294342930454c9fd94b6443664acb2e94442a6c47c8b5c94522c0c4b38fc217f62e465424bdd13c0283c5744eb28ec92aec6eb4c7c16822a889b9899c137c67563574821131620a0614087010db23cc8b248139724281e41bca428ed823c84e643651227292456e4847979420304fe8669137522f04c609b21aff2ba66459b040bc11d8a45287e8117624384a2095e94c42524803caad904f31b25108acc0e9a343446c4b24116526fa4a1cd8b1f5d2aec6e28fda89dd1f5a50bca6c16532ae65588c9e147129a44fadc0493f52ad646e898792b5458253c0a2e17892c589e80a329473206868c87b7143338de65e18cb981332104c3ccee8bbc1a122cbca298b4719c43b1882b0f551e7e4e00868112127fa42f12948f59286250f8a1c114f2f385938c5517de2c045a74fe1141018fe67c4ec7904e41d25aa8992114729bc4fbcb7d95912b7e5531a1f93c423d842108baa5e629ea4a94f5519cc21aa7300b32140532827f40ba10f1826784c2cb2a10762da04ff8ae719e3288460fca941202711c40b07d49135219a56789cd23712e705f48883160b2c6078fcd2d9a7e29e84ddc95996172ea05c24db5120827045a54bf215a229ac5ea0b43161f31ce57044b6b86e3a9c4a9908e971729965720a2d92f6271a55aca989686266e442cae011fa3a2a5854a3395ae2c4059bcaf394ca2b9e58d8a9e967f31be53dcacca00d,
  unpackLow 32768 40 5540 42 12 0x2766497cbc81b8124185634d250f98310852f8b48117a28a27364a4e8b07345c4e24ae517b52d8879c4a889b6323fa703488f17a3323059f8bd98efa6dc24b4074d91052da04c1c81190ba2ace5e38b2f13922528402c705959523d0577cad396ea26f25f8cbed12c825c046d8b33116b2f705478577198727b85870cb3987c2f804d45b8d0e121b223a1c91e110026625170a1d937232a066f0d3016df3f1c5144a168f9d244c4dc0b6a905521403e747b31c3e216e46846e597cf2ae656406d611ab15f44b8cc9795b43cc6c6543d98f4621464a30961162d25244be49a0907e0e686100c721a5e26be58e0a868de623b45d309d917d92b565478904924c17c68c3895795171b5a37ece4f99682b4c57c4e53acaa10b62c0c699942f1ffc3b5c8740f2c2e6240107f9932326984fcccba91a3309259c0c9517c03626489860098f42f5034acc1999ca323c8f30ced15d727fa2b6090d19a92d544548d16b1391fdc2d0c61091822526410c7600ff92c9448e898e956333ee54a0b4818312eb24974be31ddd285c4360a830e2629365a307c01ac0251643bc937968a2d26594c83590f028e644ccfae1925240ed1c463990011eca4c1c89f929b1e6e4d3c9f30c9a2bc4672cc240ff32ae45cc0863142839745a8cbfb8f9f2c4060f0f62968c59a019dc6918eeb0b2862fcc88160530a83c6086e878c1e4c281461a8d831b9a3ec888210f7295a3ff487b9415182e4b2cc551439235e4184d731fcb2c5c4980b9099632e5c5878b3392902c7e5be0bbe93ee22c674d0a789a8125e4733cb05947828686208ab5198722724a14bb93af326ba42949251871393a53047759b2528d62c3484d0ec12aae5f189e21824315663a8c0c11b52cd66cf4d2296342b9e81cca3614bd1f1063a0b96958b278c5d80a9293c170d445408009001285a48b08bb964c1c4861549fc13ba2b665ce8e0192732cc652289f01aff32944f24e18984621265d74df493aa1d98484c8ef0fc9267c69c459591af2ca45de8c7e946d296cd7b4927914a1b0441d8adb12e12ba25b188e5970b32865628cfe96a41d8a4ef4b57280225544bc49bf17d925e65ebce0b99bb65006968c1097b93d2242207c28751261631f464c0f5c21ba455893b11aa26d44ac89360fda337e359091b94f2339a6c68cb894d329f04f3ce60121e2c5e594091e1616260e5a109c9930c2b105218afc95292b5e4ea8ba094ca28ba4d50b8695e82be85800b37155527145160b249ee9,
  unpackLow 32768 40 5540 54 11 0x33bc56289ab13252de86188c5a18b12c2a63a4abf9742237480b0b5a10c52a5c4924b7890002c9257ccef191d92b006c70cd5181f40224e349e33679208e3ffc74e10682ec84bb88558f6a32c068ecd1b964a1e3a2924b4d1b8d1f265128b660c012b82620c8308d5d327c6f94c82149430886cf09ba945e206e2fbcb66158c24565ab9a82123b1b9c4b1087812cc25a04f54a6415dc27b64680e2d11c730964a6cabc14a42f204b68996955e2aa64ddd1051508537625b46668d4b0aa46bc4b3e934836f02200b7c8b12220e2f9472a8fd2204640e4a38913e279649a07ee98612fe26870b648fc528b44c68be793542a2e6470c2a905b2b9c60eccac91cb32386c049318d6333723fd0d9e0c8f359c6844b87917f49c44fd095d345e249e40f8934110e2b30412494e946725745560d25958432264fb87191af62d2e60307381910408e507088e907f202c4e8cccf18d51c063ce09c38e2f298c6e50a878fb7301242b4acd90e525c0d0286f3905432b042f886713c326fe5e58a08170b2c266464ca615362efc55b4acb0fdf32ec5de8aa10ecc28d6592cd81a57b27584cc8e7992be296a4f80a029533279e5a0cb2b15e52b544be9c2690c9299044bc932122a2b924dc8ea4964731b43df0df316bf2f465a28e4117f01f185e14c501dbd29de4d808f71a0d28c2631096f14ba16de87148269765384256cc9c7944c228255b4b9d355b24484414ae1944824f240c0aac17a82e1a66a47f713791ed44cc0cee93712c926364bb91bce2bba61f4a1693642cd0544cb08198c1e6e57c0aa393171e845a509c5186a2ed05da4b2d93da4d405171b7c0e5528c852044439ad62292402c98c14d535fe6d04b3892a81ec64ba4a4b1ffa27f44be0a19168e1eb0538cedb13d4329657cc7f095702c425118a5214bc2aae50789b595e23276db048c70de31efe57f497a110b2dec4ec892491d0290a59e8b14937019184d40a31945127826e308f79ab924965284d7d99972e806318926139b361e5588ad2112d2b7e5a88aaf95c02adaeefc9809546350e6094b8298521cca6f949a594fa2b1c56b0a2c18c5305456c8a8e971e2b22452c9da978f2d8244a889e1766289c5c0097b15bb25d05914b0997d92ac64edcaa5153828865decafc2009,
  unpackLow 32768 40 5540 65 10 0x2ecc78a08dd94b124284f3c95597fe1fbc5e909d195182872507cdef99432c9a5618d3495ee2d804ec87a0925b1e3646b8d8c958135485145b980d401c562fdc84e129d2e3e48cc9c694ab2b7271d8a8613202a0e58ecbb391aa32ec48f0ac21375228a76eca6b125f2f5e5f00ae594bf2b045d94a7f95fd34ce5a04b48172e503051c0a2835512046455c9cf12c032d845c47f712df274c50b0d40176526185d789778f8f33cc5a2c7919b5e32a63830a5d1a082cc088dca2912d529083d34e8913f42f64622caaeb5971f4433c083d904125dc43847f1917129783e04a6c13ec3f544bd4e54950f2a88585cb46936924484968ad012ce34a0591cb9e9ab520d45588a4d91492a8059c887515a52c784994f2a15602c74ddf05ee0eb11da24a3c8d191ef2af4553c91d134e2d5c64c0de294692d3e5020cdb12be2b5e5438ceb249921f04b4068b17e01f1a59d0d66994e5dbe70bcb3a950f29ba23cc67e0b222a4233a86580fc7222645c08f695cf238e4504a7d91672d9a43e4bd591da356c37809d298a427d24818ae617b12b345fc8dee150723566244ebd177d21b6443cb9f1b1126968720b900f7b27b84a5891d965826d241889ffb5f51f4044e49bb15c72a3a53d867392cf26de7a38b1e976a3d1871c4801974e2ee8411cad312871a0e3f68e561a1d1b386720a0f979d2faa44fcce11640378e5118b5e92772ad8d97c78094c526224084945110c247849289641e1c286652248b1953234725bd0aee9433152056c8b41976c226e675c7b31a4227046f30e9b91992b866ac0afe13df339453c4b05131d271658589e0948822aee2f4a66941a1f744674d2b15fa2eaa5ddc79815a02972532cbcf161b321a3444ad195962ace5460b1593f12b4661dcc1b1ecb2b9264189960fd61cd85a78bdd9b8f2cf053f8abd139d4cc44d55b0391492ea24a649fa94fd30126a68a41991f2a8a6210d3a139a2abc52e087017032730505ca131334287058dc86c93c93258615c867151d23be50ccb0f96aa2a7c5020a4f94692d4e537494d20ee,
  unpackLow 32768 40 5540 75 9 0x22d0601cc4a11d942dc6b58a45989631286344bb8124f26e462a89449c932c805240b2992102dd2698ca901556291a5fb10e115832b2ed7146e08f5e21d44340a3f902829fa48b486290ee2bfc6f78f841a5519f882947fe13a821a6624ca3f942830fa3534b35958c2c989d0472a107029d84d4cb6d0e96288c6fc8c1dadbd225a28c85ec10bc239448f091e9240248e47f0a5611382a846c48b899bac43e05700a8492141d8452b47ca0e96265c40a08b616fa27084ac4cff8f862aea46e4ba91730316a4734e5a93253004d1206880e0d23584180ac4919e238244a4991925b35c47274e5014ee24f6387c823a0dd25d04b68a10146b20b266ec7a312b02c6a54acb1f0f643158459cac115e429984000b83184133824e619ed0cc7228e49a487392653270503098694b42c86561485d97e72da049c488198c5290e2550bea996f2eca63dceb7147b2926455cd9f1666299246889c09fa021b88030c6b953b297c4d24a1194e320f44c78b26b6751d685184a3093f429805548b23933423a44450cd2118726ba59a4b57981435a8552cc0a12182a064f8c9b116c32e967f4c9dc9855183c6438ad597893dac607cb1f13926f924874874126122ea4ef496596d42ebc36b0a1f10d92e584ac4ba69a372e5a57909f50fce557276f079595a9210a5c0ca791bc125c03fd89f311ea34524a78b47953c323a49bc921130d26f046119c90f392f80506c8ab909c2b10278c9ba118a38aa627082c1a3c2e264d74c8f92bc2ba42718ad2970c2cc6644087699312c225bf889ea1cd2e745874c7c12e227764968a4a17af2b0e5a889a6924c4fd450418bb11852e425494a01142227fe67a0c3c984b3048603483f104926aa58f4a8814cb26a8536cbb693102c46587ca36180820fa560c93b14b422165394a20976c28a05460b3414d42a8c5954a7da241,
  unpackLow 32768 40 5540 84 8 0x1e745ab4c3e987d21ee5c2c9d9105023da582cc711703304e329c9aa152323348ca089011f9211248acd9697bc26d654d0d4ab37c18dc2b6869113901dee4140834105b28803ea08b591fe29906060c4f96fb32fc5ac86c0934936a45cf0bad92a82b4e6280a660f9a204a4df886f96ce2f643b5490911fc2e1e376d083139c2c52d64c6920e54246a407089794762eee52e4906950a41e48798b388d3018043900a7a193324c85748af00fcf25f85864c0596a731387650b6e13bc2dda5210622164523e04cd0c4194a62ba25ae1a830ef51cc03f50840932a2f9a4c68a3895c22f26511cdf494e82f184850c1b9229385e566cac1133b2e1873f8d92960058ac25b45b790cd0a2056acc549a6c242236847b68a14235231ec7810e84230c3d34946121f22f64a3c91391ed2cc64c548b00fd22a466ea8d71921a232c6cd08f296c22a125f2cb458d6529204acc88a16bd2d127890a031d5234ae7590d9b9523290c536cc7b92d26a56570083c12cf190245d493e912811b475d4796143626b469647af986f3a204648a6018d92d2a5afce5c98881f7c4ea10d297401a005e848338ffb28f848d482c964d2dde5170a39934d2732ca3477a123f2afa498893f95c61f665efcbe9993f2f404080ed0125d1eae4a84c41238623da593c7e41ae311f45ae0e7316f64d625954cff977633862b0077c885c26fa2f3c7680fa9224c3bd8888916f2022451c9a890142e604868826176d23ec5138b2d14ef25da5ce49a3171d3126507c976163b2e5442c495c129432924be8a0592552ed46224801976a29925954a78936a2ac85928b2794e331665778a9e20e3,
  unpackLow 32768 40 5540 92 7 0x36187bb4c809727362a40f48df908c258e57d8c04971224f086808ef0e4a375e6dc899a120f27ee66908ed152d3bea477cbae173c496258189b6b54821165700a4c140939484ca893811ed31de5044b6795c32be85a9899c98b42bce4828841170433204ffca4a958d2dde59f8bc9a8b827a239f0cd18bb92e0e5238a8894cd25c65284c23161f30d04cc1c3e120d2a564a00997937030206478b4018302f4e61d525811f6281c52e0c8a28032b9a5df490b984432dc65bcd5d1a78626a5ca8b4494ee3d763d9867788d02aca3dac81f8e16243642e07ff12911f485bacb39917522f656b0c1d913729a04d00de599bf2ca427d0cd89abf28a466b8aa511f128025640c6f12ea285e66a4bee14d521028fd8d88930128bc4b30a4813f824b252d8af036fe1c9059c49809721174e3d20b3d1ac92cca7c34878994b1b568444a8f15f21d3c4e38b1b1352294e5864a8315e5266a42d8e06177b22ca5164a2e9303312651e0be6947a2b3a4f80ab995f329fadb8c93b9240368a4f3cbdc91d62af651b497694a9255e6fcce238cb5200648accf794311d726c6c8439ce022b864e4a9412352eda5678a9993fe2b9e44cc9c113d827be58f08e294d029dee60899a13892cd068d8a59198d1c8656fc95915902cfe518c82b92b82bb84ec4a62197625884a5c9aa11ac32364d24a9b16a035e266e092497812fd65400ab494ec299254ecb1f15df2dea58e8ae19ec3,
  unpackLow 32768 40 5540 99 6 0x30905198cbc933e349264f89a992b8317642a0c22100931de51b4b1616a1221854f08d413f12df6460882690d030565168f8d92be2020d82c724104724ca451c804128d1fcc4a749a00f5228ea4d00d1e187e31063bccd2417962a0054ecad79367242c4ea8e8d12db240854f4c4c93a227024c6cc1014752c7e6f0cb14151628765730b0c95d62a9e54bcb0bbab02dfc42689f014112a565950a9d136d2d0e5b10d268fe026fe50f892c151431226a748fb12d629903fc09f016312ffa78846311ae5263e77c0e36961c2c7a46ccad812226f3c4e589bb91a6304651a8803132b226251b0941164e2e0e63cc9101061288861609e4998c2af05f08a0495fc2a404af0fd99387228c4b58966118a21565e84a6995472a44551cb8515a6278ce8b492193192f8a49a88ab91d22ee45668a1f121e1b324e047e319122c706ac0a3791012de04814d0f96c4285850bcd0b137b2ef665d0b119ca12d006e54a82925e2d6a534086d948227324d08b5e903946a24a29b4390bd34e2522c91517dd28d06020c4b16142f5c4e80b1615e321a258cc8b496a922d6596491711d828684c6caa195fc281e5c688c894db281058aca84156f2af8567cb6794922cce5244b26a2ef,
  unpackLow 32768 40 5540 105 5 0x39f0746c9f593f331c62e4491b95c52a7a59b8a958ce02f425f34d1318d32eb46300b8d0ff63f8e445ca5118581f804688d2b94ef29544bddabb8ed61c0249b491010b82de4568884498212e6a66687b9159a37c0450cc2a97b3213c5ae870716ea24c85b68ca20f6327f65574a65138a2d5c7f009e314fb1d22659cd5516df2af84fc4a7a95c6706c4dc095c10c52a304dc094b9721226456ccc239bfa287054f0f43976e38046334cde986337de4c08d8992b1197e43d4d5c91711e2c4904a518f1a1fca51a0b3313862bfa54a8bfc94dd2750e36089914202ea24fd8974917f361e5828bba963027e85f08a7796d72fa43d64cf690b225385fa0a7d92812aec5df8acaa4f327164dbc96a10972e605810bdd950c280c53b8b1a158d2f7057e1d4e912729564bc090191bd2b6457cc8aa15741f4c615ca81914c2d025558aee93492c344af8862951327b64b1082414a32c5454fca7c146c2b005024be3959e287654309cc1659295a5774aaa176a300456a8a5d230d,
  unpackLow 32768 40 5540 110 4 0x1c0e36fcd95944a2c863648ce2972433f049e88d19a3e26044d3ce27147a2a885854acf92ca29fc5350a6397b02b288594aae94ff2a4e5c04b73156127185468b66b7e72a4c46b895d17a8220445a879397e92c68450099e18552df8826cc28162f1eb244dcadb1dcc282e6090b6397b323945b04ec8178438f450f890b15f431c252f8ad0154d2b26517ca4b94d324e0e7ac8e9916e237644e097e8ee82c6463b867c95bc2c766194ecf0f86391e3dac8b990922fa85d18d519a55281e7e80f1494442ccc51449df139d238e5c54a3417212bca4d44a4c974c4a2642f9a8f915e309e6bc099a18c330d26980bd9963c2fc65d7887692c62d845b0497a177b285857b8b7e962e298e5a94ab817b92c8c5ad079395cb26525a70af717142a7453a8ad11605290654ecb45227c,
  unpackLow 32768 40 5540 114 3 0x2d3048009eb9bf428d23cc8bec99a625624dc07eb944d320855f0c5a976e2b9a5864c5698ab30967fcc8b996d6231e5b98cf516662ac65178a7f1600751e4b387ed1207211c51309a515f322703780c1593b6360270746a692f924845628dcd8eec29406408d439b5623ea669ca0e199b308a6904dbd260028fa519c93311d621565018aa495cc2ba85a14acb118654d049496ee14e2293a4a1c850155828f461749a5178e2ea45cacbb197c521b655a88d610422b7a5ab4a0990f22c9a498c9c517971f785e3099193d624a65768a6f16b92aa855d4bf293821f424facb991e6e,
  unpackLow 32768 40 5540 117 2 0x215058d0b220b78216859e47fb163433984bf883c95e831885ea4bbf18972c8e5879240976c20d83cfc9348fc629f258c884915f6310453049a292f02c58d2347bd922225e44d3c9c494ab348a43e493618d026645f2cbd4953229e84f08de213c02674485084196ed2d3a44a4aef938e2af04280aed951131965ebcab795d2289a5310ae416582e085770a1814322abc4fd8a9120a2,
  unpackLow 32768 40 5540 119 1 0x33b65e40b4516d82bd2630cd97971c2e645954c03167526a84bd490a129b2d6e5678ac3991627d45258a0317162ac860c0ad994d42bfa56a0a7a15ad282e5784a5213bf241e53ecbd223f0]
private def d0 : shiftOk pts D 0 = true := by decide +kernel
private def d1 : shiftOk pts D 1 = true := by decide +kernel
private def d2 : shiftOk pts D 2 = true := by decide +kernel
private def d3 : shiftOk pts D 3 = true := by decide +kernel
private def d4 : shiftOk pts D 4 = true := by decide +kernel
private def d5 : shiftOk pts D 5 = true := by decide +kernel
private def d6 : shiftOk pts D 6 = true := by decide +kernel
private def d7 : shiftOk pts D 7 = true := by decide +kernel
private def d8 : shiftOk pts D 8 = true := by decide +kernel
private def d9 : shiftOk pts D 9 = true := by decide +kernel
private def d10 : shiftOk pts D 10 = true := by decide +kernel
private def d11 : shiftOk pts D 11 = true := by decide +kernel
private def lOk : shapeOk pts 5120 40 L = true := by decide +kernel
private def s0 : sliceOk pts D 5120 5540 40 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 5120 5540 40 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 5120 5540 40 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013b7b7 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_of _ pts D _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) lOk s0 s1 s2 ψ hψ hmask
end Mask13B7B7

namespace Mask13B7F3
private def pts : List Nat := [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 20]
private def D : ShiftData := [
  (unpackInts 524288 118173 100 0x73c84e5be1cacb000060000000000000000000000000000000000000000000e99a1d4d8268fe0000ce6c39d22a3c2920000c00000000000000000000000000000000000000e79b9d5a20000400000e6801d4f41a9be0000c00000000000000000000000000000000075ff20c978000239a12012f800011c9f04a98600008e5569c7343c90a0000c000000000000000000000000000006a0c00004fb351d046000047263ce64f8e88600006736e8e3141dffd2e7e200010e7169ccef3b9a668de800020000000000000000000000003a0be00004ea4e1a79b0000473768f103800023a9ec796145933000033a60e6f8210bb80000338f5e729987e760000300000000000000000003f30200004e5e09a1530000400000edd31ee2f0000475a9435a580002396a67273c00011cd433a9084cde00001800000000000000c15e00001778420000400001463c000026ad1c00009e7a30ab5a00008e9da05b3b000047e8c40000800000000076784f0c6000023d212000040000000013986874cf800011d8d33b1da00008f36790ce00000473854e4b9000023a8887344800011d160000020000102f0000012009a00004595f800013adb800004e90e80001377e0000047d2b800013e40a00004000000000,
   unpackInts 1048576 382725 100 0x5d7015d73b5d5775d2b35d7ae5ef1f13487000075eb6b5ddb65c525b5d09000045d5a15eb6717b5d000035d7555d2545beaeb59a5000045d67a5dac85d670190e2000045d9fb5e3ae27d22000035dc59a8c7b00002000000000000000000005cf075d3f55b557a03ef00004ab98e000015eee01e68e000025d9355d06fb13c2000035d5be5e4a617222000035da69288a70000200000000000000000000000005df3a5b8519a506000035dcbf5ad38b6ee7000035db765bbceb47ec000035ded75c4d000000000035cc895dc3f9ac62000035c588b63b60000216cf000001000000000000000000005d77b5d6145c3845c5fb5cc9118242000065d7015d5f35dcd85d14f256c30000500000000005a6e1b3a30000025c255bab5a0000200000000000000000000000005dc095ec865ea515f6d01942b000055d2e85d84c5ea3a257040000400000b9c03000015a46aa0b9f000020000000000000000000000000000005bf655c5345fa1b1bbfc000045e1d85e0a92609f00003966f0000015d9ad926f5000020000000000000005e56d26bb0000020000000000000005df2a5de11184fe000039bdfc000015c7fe0a8fe000020000000000000006035b188ee000022697100001000000000000000010ed00001b00c400001b7b86000015e685179770000200000000000000000000000000000000000000001c89b00001287af000010000000000000000000000000000001960d0000100000,
   unpackTri 131072 10 0 10 0x2bf1e3aeeafba6a5b509614fb5092c78ee563655f6ac099a924b1d766c6caf869dc1bb9d9b88363939dbb2a8ceec8f32815b4ddc9f2bbb74714565dc681ab38359759b575c816bbf3269657c3326626984b715707d2f5f2caf155035e8c2bf1e94a5737493852de7e801d78ad76f83d3da79eaafc8),
  (unpackInts 524288 118106 81 0x39c66782d40001000000000000000000000000000000000000001cd3f3624600008e8c31b8bc0000400000000000000000000000000000000000000738c1007f000023af8a6094800010000000000000000000000000000000000e2e0351a00000475d10de5ec4f720000673d90eb7f9bc880000600000000000000000000000182110000139026751f400011cdc73523000008e9a59d0d93a9c29c1ec00021cd5d39c686fc580001800000000000000000000000396927637800013b5a300002723f8edfa8000239be075008d91c800033915077408e5c3a303e00008000000000000002faaa00004e06a445c00000478c7c00009d9813790200008e9971ce814b8980000cef2f157bf000047194ced97a1dbc0000600000000000000000026c97400009e8510000276e4941af00002323ac00004f3789f58c000046a58400009bb330000200002734b0000150dc600005df0600001000000000000001ebd80000200000da5400001,
   unpackInts 1048576 366543 81 0x597a8598c7597af3d7fd00004598ed5a9355aa3b15a840000459b3c7253a00002000000000059a3759fa828015000030000000000000000000000000597e45a5bc086d6000035a2ea5a7f9159da0000359082587481a6de0000359535590b53a15e0000359ed558bda7622400003599ad27f8a0000200000597cc596a0595035904957e109bf5b0000600000593b0292c60000257d8a3ee2c00002591c97792d000025a06a02372000025a02a19592000027805e000010000000000000000000059a585969e59a34a8f3c0000459ba4597fc589d954d3e9e3e40000500000000001c4d000001000000000000000000000000059b2b599715a10daa01400004596fc5758855f809da83000040000000000000010000000000000000000000000000005a40759ad1aad850000357ff3576159da8700003753eb000010000000000000005726b9e8f9000020000000000000005a240a90ca000023c85300001000000000000000a9112000019f68700001000000000000000273eb000012b02f000010000000000000000000000000000000000000000,
   unpackTri 131072 9 0 9 0xafbbdd7d2bee67bcd43875785f0221d437536f57ddf218e7b7bbd4d8134abf07a9815264cc48ce44e0066ae7ec1d7e04ddb635382d9ca63e8215dd9b981dcdf5375e01f134199dfb414995f7b3d6dbfffe5a7ab424ce57ddc0ee48b0410afb4),
  (unpackInts 524288 200668 100 0x3123b625b0c7c85b300000040000000000000000000000000000000000000000000c40ed8768b111a4aed0000118816b0abf69fd20000c000000000000000000000000000000000000018321b1ebf7e3be0000d89db30ff43bc660000d856c325cb0000400000000000000000000000000000000060e70e4334000130f36624f0c5ea580050000461f44bcf20000130faa5ed16b6224000180000000000000000000000000000c594d92410000200000c5cd58defbf560000060000180e2b11ce65a300000c00000000000000000000000308de56a0000009972300001628acb0d6c000130f9c61a28000098ee731867000000000d87f2313aa000040000000000000000000c5ec591fe9d2e600006bf91d4727000026079e0000583fd3cfb900004c5945b74380002635f2be6140001307ef5ee5a0000800000000000000c88f80000b001300002c30c1a99c8000261468000058c67b7aa900004c2f0963f400002614ae4684400012eefe000020000000000000000000cab340000b4f14000028fafc0000b07715e3e200009821f8000162dfeb72fc00012d542000020000164ff8000182eec0000570870000123d6000005732a800016763c000059abf80001000000000123b980001,
   unpackInts 1048576 325985 100 0x4f8e44fa6a4fa4d4eac34aa449554e000064f6e94fa0d4f40c14558000044f6ee4f9a74ffdb4cf618031500005000000000000000000000000000000000000000050192511514fb2786273000044f9984f8954d2bf493d193020000054fa1a4ec1204ef1000034fa814f886164e7000034f4474fdc74f32980273000040000000000000000000000000000004fae64fcee503d60538f000044fb304f209501091d837000044feb54f4fb5071c91b3000004509164f70852388028dc000044fd0418fe8000024f4e04f7ab1176c000034f132069a200002000000000000000000004f52b50a3b030a000003505195010c8e3b9000034d51149f7d95427000034f3590c1fa000024f51e4a4b5000025062c4d8c580f4f0000314b2d00001000000000000000000004f5784f3688327c00003000004edb751711212ef0000351f080cde3000024fef18bb100000200000000010000000000000000000000000500614fd2409715000038513a000014fbe54f1838199d000030081c000014db8380d3700002000000000000000501d7051b10000200000000004eedd77617000025083518c38000024ada592f49000022021100001498c2000010000000000000000000000000000000000000000839d6000010a5000000100000000000000000000000000cc9300001000004e7937fac50000292aec00001806f500001000000000000000000000000082aae000010000000000,
   unpackTri 131072 10 0 10 0x2bb326056af40ad8fd9c8d5f6f84f69f1f47db55e9d630e8f0e5ef3a296aafa582115a47a897b541f9775abf1ef089854289034bf0a3ba1337057d8e2ba3a70b72819fcde325eeca9809c57d25f0326f015632e9a8cf473054d7238a1182bd5e81377daa92f559456bc4b07989f8edfcff11e0aaa3),
  (unpackInts 524288 315306 64 0x267d84d436000000000e67d2c9aee0000400000000000000000000000000004e0a38ebe40000800004cbcc97bf600008000000000000000000000004bd749322c0000800004cbaa94d560000a64494d82800004000000000000000000134aa19a6d800020000134b8a5e180000294cc4000040000000000000000000000051aa20000334d865e11000029b18923c5000014dbe9136ea000080000000000000000002506c8000101a6a00006623100001996c92f03400014bc519e6780000a64ed80001000011db280000c999c000020000264478000198e5400006553880001600e000006675e00001,
   unpackInts 1048576 407424 64 0x6379f9968900002000000000000000000000000000000000000000063cc5636d563a9a264490000463749636d8a16d600003634d262cc80000000003637dc77b0a0000263ebd865cb00002a0e970000188acb0000100000000006224b62fbdbad10000030000062a1263fa9a4b8e0000363c73a2a5400002632dc04abd000020000000000000000000062f40643b834ab100003a361600001637006376c1d86c000036444cb5cb40000271006000010000063d9aa76f90000200000000009f6a2000016330fb3e71000026364d244ec000020108b00001000000000000000000000000000000000001f4f90000100000000000000000000aae5c000010000063dfa3958c00002b5f1d0000100000000000000000000354c4000010000000000,
   unpackTri 131072 8 0 8 0x57e42cced5ed9a652ad012bef7a8a756f56d3aabf0f724a90869ea9632ed5f90973fe350d24929cb6caba57e44f21b592093ed9a37c02ce5ab6afc67a6bd62ad5c8cf6a3a90263ae2fe46afc7),
  (unpackInts 524288 104381 64 0xcb0098c4c0000465ec4cc020000234710657d874f00000300000000000000000000000000000d80f8000132fd8663d198a000003334624e7080001000000000000000000018fc40000200000cb0786c1400004666108bca000023260865c58000100000000000000020cd000013458f3091c0001197e03415600008cbb1171bf000046d2dcb49500002000000000000004dc8a0000200000000098da3000026171c000099dc54b24a00008d09a977250000400000000001d2000002cae740000800004db2e00004979f000010000000000b99500001,
   unpackInts 1048576 404907 64 0x62e1e62a79637cb246440000462d7f6206462ad81e7380000462da540bf00000262dc233e2600002000000000062ef862d2762a440b05a0000400000620c3622a91d98e0000362deb6374b9529f0000363c6b62a15272220000300000349bc000010000000000000000000062ebd627cb00000000030000063c529ccba000026373621ff10000236e48000010000000000000000000062fc9629d3b9bb2000031efb10000163b1e2c376000026355c852fe00002000000000060db3096720000200000000007bb0f000019e7550000123e31000010000000000000000000000000000000000000000000000000000000000000000008763000010000062b94ac66b000020000000000000000000000000b95a5000010000000000,
   unpackTri 131072 8 0 8 0x57e435fd55f9154de9bc52af9276cf81b93f882ba9b5d3d5fd9617736d4d5f8f7d79c05259ad27b37c02657e45ec7af2c74ae2b96e56e2d91b8afc8e1336ff7f2ad7a843a8b737e524700af9c),
  (unpackInts 262144 86315 81 0x557e5507d50dac0003000000000000000000000000000000000000541e136cab8650000355bdd5c3600008000000000000000000000000000000057b8953d9000080000545fd320d0000800000000000000000000000000168e4000055cb255380b0050000d586b5a430000255cf1415f82cbc0003000000000000000000000036d1d0000400000000151405ea1c00025497953af787d400030000000000000000000000147df5299000025514c4659000094a8496b3800025311d38cd0000000030000000000000000005b46c000150f048b800000979ac00005552545960000250d317f0f00009578f5f728000200000000000001760d000060960000054a65b70480002538cd4fcb000093e76000056c3d0000536f1aa19800020000000002dfa800019b8c0000124bdc00015bc780001000012e79000054faa00004000070a7c0001,
   unpackInts 1048576 389312 81 0x5f1f15f4aa5e7a91366c000045f1275f681610621376b000045edfa5f3ec5f9bb0000000004000005ec3e5ebe55f2b8901d60000400000000000000000000000005eb2760b005fedab0914000045f4015ca9f13530000035f10f5efc9aba62000035ef3a5ed245f70226ac6000045f85931f2c000025f2965e3448f3a500003609535ea00082c0000030000000000000005f7425e8b91e787000035f82a5f63609091000035f12a270af000025fd0800c1a00002000005e0078ca2300002000000000000000000005ec695f0650075500003000005fbf4155bd000025fd6019a66000025c1c01a9870000200000000000000000000000005ebf90279e0000217ab1000016040bad5b20000216ea0000010000000000000005ed2c6046aa86bf000030000000000ae1f10000110b3d000010c76c00001937130000100000000000000000000000000000000000000002aae100001000000000000000000000000007153000010000060998afc00000020031d000010000000000000000000000000a568d000010000000000,
   unpackTri 131072 9 0 9 0xafc1824f2bf0a32cafade57d42b2922aa94c0255a86bdba28f0e25257ad2b4630bb36c97b26e46cf95aa0afc8bd58e34496261225c96c0c1e655f917ab7c228703226dd70bb685c3b20215f90aaee697ae2ff275a12a407a8f4ca11fe80ae22),
  (unpackInts 524288 211363 100 0xcf315980db3546000060000000000000000000000000000000000000000001997933f056419a0000d9cce3387f66e1aacfa8000200000000000000000000000000000000000000343f26d485007e40001b3ce968094c75540001b399268f9800008000000000000000000000000000000000ceed59cf68672400006ce041999d3313400006cde8d97c12a0d400006ccd8d97a337ff800006000000000000000000000000000032f7d6a33600009a5a1a58ab00004ce7899c9b800026736ccd22250ab80003674b2cf3d1920d80003000000000000000000000000c84859e6a0000265418f8e9c00013385a9682000009a17ab289700004cc3719a7e33b2d569e200011a49e2fef3000040000000000000000000ce1f9c18b0000200000000000000000006d2c4b91b8000133b0867008c1ca80001800000000000001c816000016218c000059bc43253100004d6c740000b5280865a00000997fda61a500004d05c98f31800026481a000040000000006e67e00005968e800016492e000059e72b336b00004c7f340000b42db6af360000800000000167308d8464000100000000006e2fc0000cf30100002c067c0000aa84700002d0da80000ba6c60000200001a72f800016df78000059f1480001,
   unpackInts 1048576 396932 100 0x60e266195c6079d60cb963fdf601c51ceac0000760be460453608020780900004613cd6143b60b1166e426a9840d0bb00006000000000000000000000000000000000000000060eff60d62626c0a18d800004610ce5fecd621125ada26d24e1fe9900006619ec5e93815971000036152760e4966f286db890ad17000056102b1bef4000020000000000000000000000000000006099c617955fb2944f3d000045ff0a6249d5d55c64b911f8da000056103060fdf60f0c071eb0000460fd960cc0a540600003610b56143abaddd000035f43a022d5000026081265546675830801300004000000000000000000006121a613e4a0ab80000361ab35c3676daf71b20900004614896140340e8900003698b8703ca0aa5100003608ae474a4000020b05f000015fe1dc3a230000200000000000000000000612446029242fe00000300000614ac5fd7e0d47c0000362c58a3d74000025d71f6b5a418d0f000035e6fd1404700002000000000000000000000000060e1c61d613fb7800003634fe1ce74000025fa8bb1e5f000029a2f10000147a9a00001000000000000000626ea42288000020000000000afbef000015fe64000000000261806425fc000021ac8c000010db16000010000000000000000000000000000000000000000415020000114c070000100000000000000000000000003ee090000100000607ba4196e000020c9f700001b6aeb00001000000000000000000000000041aed000010000000000,
   unpackTri 131072 10 0 10 0x2bf1279a8ad7d64ad52e815f82a739a2106e0515e40953e8a13d1f367de8afb8895f35e5574812f0dda91abd3f7e5b38dd9dd8eccc36b63af6757ba4caa5e342cb826b5039e126e1508fa57dc6ce762d5eae8ddf9e506fdfb4249bcd74d2bf21b204caba67adb81624cf167b9db186d2ff6874afc7),
  (unpackInts 524288 218012 64 0x1a9e0b4c06679900000c000000000000000000000000000000000d3fcce748800026ac98cb954000100000000000000000000000000000d4f05b2072edc600006d6515a343800026ac52d5469ac7b80003000000000000000000000000d6f41c84c800026b08e4bc7800013592067076d1f080001b547d6ae4ae6964000180000000000000000000000000000d720a1bae80002000000000000000000000000403480000b79cc00002d48f991fc000026b4d2137b00001000006a72ecbb7400010000000000d3a55a20280002643ec000059d14344e100004ce5797cd2000023ee5e00004b1aa8000169566dbec800010000060bb0000040000000016ea18000058f4800001413b400005a20d80001677f200005a1f500001,
   unpackInts 1048576 374170 64 0x5b3162b214000025b6b85c0f35e99b5adecafbd8000055b57e5b6655b1d65c6d55e0ae16387000060000000000000000000000000000005b5d95b61faa70d000035b4c88fe0a000025bae25c8838d6cd000035b5435b6ca5afca5c16e0fa0e000055b9f80000000002000000000000000000005ae6d5a6ab59b26aee4100004000005c9048842e000025b3225a67d5dfb315eb8000040000000000000000000000000000002f946000015d1f95a8a9af9a5000035ad7a585d315f010000300000000000000000000000005b1b1ab0900000200000000001799e000010000000000000000000000000aa2570000197386000015d70c1694e0000200000000000000000000000000000058917b018e00002b00540000185c690000116aa1000010000000000000000000000000,
   unpackTri 131072 8 0 8 0x57da5d4b95f34e9a783dfabf1a6ec953d377e8abc8fa9818288e70cf53015f9111108c546494692b104ae57cdce66d85f9366c7572f14d5d38cafab7487cf3c274073635e36a57d0dd22aafbf),
  (unpackInts 1048576 323645 49 0x501624e14f20ae4000034ee384f9cd6294d000030000000000000000000000000000004eb4e560ee000020000000000000000000000000000004e47d64714000024f92d0000000002000000000000000000004f5ce43ca6000020000000000000003a349000010000000000550490000100000000004de97963de0000200000000000000061e7900001000009a8c60000100000000003ede90000100000,
   unpackInts 1048576 351029 49 0x55b8d5595900000000030000000000000000000000000000000000055a6357b5b1d23d000035552455d350bea5000035635e2d7870000200000000005509e022af0000200000000000000000000552d9020ee00002000005570623594000020000055ad06df250000200000569ff6c3be000020000008b70000013825100001000006d028000010000000000550179924e00002559f6a4a2e00002a33b900001011fd00001000000000000000000000000083579000011b86600001000000000000000734a10000100000,
   unpackTri 131072 7 0 7 0x57e4276ad4672f017b514abf23035713487a722bf2367fd9fb5e17971055432f0e97752dbbdfa5cf13faf57e46132ecbb319cc89454224f5f08afc8),
  (unpackInts 1048576 244360 64 0x3b5e941589000023bcee3bb4f44db8000030000000000000000000000000000003baa638a8d000023b9d73bcc155fec000033bc733bbbf546e5000030000000000000000000000000000003b0826555c000023ba2a3b1d1000023bd523bb94307380000300000000000000000000000003b5cc3e40a000020000041f6900001000000000000000000003c4918515a00002000003af012f17a000023bc483d141000023bbf70000000002000000000000000929180000131ab0000013a6bb000013b4b03c816000023bde45a1dc000020000000000000003e107000013b247000011f5290000152468000013433b000013fd940000100000463fa00001,
   unpackInts 1048576 340989 64 0x5375f52bfc539d1aaa2300004534815358f829240000300000000000000000000000000000000000533865388453f0421b6f0000453358529ab549e897922000045368a54824000000000352a378b12800002000000000000000000000000052e4e52a10289b500003530315476e1acbc0000352538530c1a531b000038a845000015252e53c5899b2e0000354c66030d7000020000000000000005365854cda1c2bd00003000005393da3c37000025279922d8b0000253c4d971ef000020000000000000000000000000000009f37e0000100000000000000054702160db0000200000000001e5570000153d761c81700002000000b203000010000000000000000000000000149c10000117f9c00001a2d6500001000000000000000000000000000000,
   unpackTri 131072 8 0 8 0x57e4365d15a038b13b6cca6eae03d902cacc91aaea67b96f160b6225bfd95f912411b7503cdfab3d9601f57e4374f64e0d709c80266d966f1feafc8b0b7c14ba2f8b77328ae85c7daa85aac1b),
  (unpackInts 1048576 357558 81 0x57825561e24dc7a0000300000000000000000000000000000000000000005774256e385131500003582be57484000020000000000000000000000000000000000058379571625731837ef70000456110567cc6d55e0000357833572b5572125d8b70000400000000000000000000000000000056f865664a71d0c000035736d57fcb4eca900003588ff57b855591900003574e95749b572295ae8e00004000000000000000000000000056ba254a51000020000057aa356fad66fa00000356a10576553637b00003000000000000000000000000056809596eb00002588eb709e100002575d95681665032000035547f478ee0000257c63525b00000256d2c57a6d5039b000030000000000000000000051195a88b7000020000000000553ea0000000002000000000000000000006632e000015631741ab400002513b900001403be000015713c6c6af00002564bd6f558000020000058e4f0000100000713ac00001000004c5160000152fef0000157b66000016708800001967ec0000153ba90000100000,
   unpackInts 1048576 318435 81 0x4d8e34d5454c54434e96000044cccc4d5a04e4994e9855024814d12000064db844d3574e02a4ef084846d4d88b09f6c00007000000000000000000000000000000000004da624e0f34cfa72a1a5000044d4dd4d95e4e93100000000044d7fb4e5724df594d97d4f62208edf000064dce44dd2d4f49e18a63000040000000000000000000000000000004e45c4d4e74e5d15b3b120878000054e6d84cd7c4c216848da000044e7644d1ee4f7ad4dba90a4b9000054e68a4e8af17f09000030000000000000000000000000000004d9574d8da356e7000034ecd94f0425e79a23129000044d85e4d16a01d5a000034e4be4eea94ec1b08192000044cf684d36a85e53000034ebd513c5a00002000000000000000000004df454e49d290aa00003000004e2f6063c2000024e4b3582cc197ee00003473b64bd520a2a80000300000000000000000000000004d31f2be5e00002613dc26297000024adc837d74000024d27383b9c0000200000000000000000000000000000035c520000100000160eb000018d31e00001506d70946800002000000000000000000000000000000005f8000010872e000011b5360000100000000000000000000291340000100000,
   unpackTri 131072 9 0 9 0xacc4df9fabf06941b9b1d573fc986218938b9e57acd996a72f56a1dcec1abf227add633c9caee1e4f4f96ae21ba9fbecaeebb717ec6d746bcd15f9167dca0ba4e6ce48991e90c0fe707ad5f64fa8e9bb45f60ad99777b8de5254777508cafc8),
  (unpackInts 524288 227840 81 0x37bbf6f9980000800000000000000000000000000000000000001bda5b6eaa00004ddd4dbcfd00002000000000000000000000000000000000378f36b6cc00009caea3766000004de36dbe19375334c6500001000000000000000000000000000006f2d90f6b0000136d9c6f92c8ed3c0001b75e977d3400009c042b863700004000000000000000000000001d187356df0000400001bd0637e41920360000dbcd4b79ed426fa0000dc1630000100000000000000000006e726d4d5c00013812f9daa800009bd71a776700004dbfcd6216800029888400005bc0eb838f0000400000000000000000006e9c80000b06fc00002deda5841d80002685c600004000037df6000020000000005339100002de629c53a800026e68400004000036d610000000009c930800016cef400005bc628000100000a0b0800008000000000e8e300000b634b00002e08d400008f7d80000200001afc400001,
   unpackInts 1048576 391959 81 0x5fa20a9101000025fadf5e9a876af2000035f35d0000000002000000000000000000000000000000000005fa605f645603089fc8e000045fa0f5fd150fa49000035fad45f4fb5b6bc5c38918e16000055f8ed613d7bbaef000035faf15fd8685ee40000300000000000000000000000005fd765f064a4417000035fb0c5faf75f6bdad413000045f5cb5c9895d40216e8e00004611d0b25b5000020000000000000000000000000000005fd266180d365700000360c4d5f138ad48c000035d35a5bfa3212e90000300000000005f8a3b420300002000000000000000000005e420a2997000025f727092ba000025e1ca779ff000025fb367eae40000261b4738304000020000000000000000000000000a4e92000019f2fe000015f7512b460000025f2878a6ce000020000000000000000000000000000007f2c7000010faaf000017a7eb000013b27000001a8624000015e8941377b000020000000000000000000000000270c4000011c5b000001ae4e8000018b2e50000100000000000000009eda0000100000,
   unpackTri 131072 9 0 9 0xafc7922b2bf1f868b4e0952e9a8f1deb7f3a1757e0bab1a5ee105b8c613abf174290adb98f0bc2cb66812afc4cc73e2ccde62952646f86cdf055f8fa440d47b49e662ca15c7da848ed0ed5f8f63c8a015c28f72d1db538bd5933879c770afb1)]
private def T : List Transfer := unpackT (2 ^ 38) 115850982904 168 0x8644b8743a87b2507b9d9906dd8c2a2288617f66531b6620a85d7febdc2150ee190a9dc8bca0958543b764394f885e7081d506d98c6550d325ba27641a664095e30011fc1d44299402569bc996888722b654383aea8a3215d482d54c60fc82b36c86522876217430872a16dd8c2d98c1e51d276ced6620b6520791db4cfa2d559261e5594a10d1ab95563a8694643d786ccae1946a659194818290478531a984464f5f8513c14d8699a4990778e90d88861a8492653d2013090cd469920990db1677436685a986264cb47d4fba1046e5d498ada7b91da6583a8842644b36cf4920c46a590990f86623216381a86226463a924c1149865de458c806a375364727883165d96d21b75518295182640e1b51155460a769060f757a37aa2186e16418ac103192e4450965806469bdfc1419206d9202a780d052f56481b8720614c8381b8dda159de1557371f606465729883258e4478a83909465d605936d8f500b42519738157f6249c8b9558594dc55905f1ed657381b647190000000001ce06e1c856b085228a04350a7480643908c26210d429d6014b5c8d7f9a54606557056210cff751d612a21414a63d298f87281a6370944ae068c11ca06a188153f5d12cdb7380a8700532df880d90cdc9951891d691883364372544623787d17fe118842258c5b0a62c40e5621087632312bc73665911c555184e02fa3ab458300b765134fd8d721310981d99c0e09518f8a93360653603311b270d3a1d42a65d49faa5f30295572a879428231c188cd9a115da10a17d1d2d718520a75309818e9ce45a1482a615099a2dbfbcc44517869328f4abc2d25d501e658ca3fb451656741079833290bef03dd951c69de48a0f56e3d584251a658251dc7d9ac2509469d208a897770c34547265572291f4e4cc81518951188a082b8ce908410a974061ec47169f61042a5d48aa0415f464952069522294088df1310dc590d8526f861f7b0437165371285733a94f151c515584999cd6f2a45280b5461821da6386654a02e1884add547c84c93106752031acef5b32e4c41a4c84adb9fe399953608871127210dea9e5cc40e5044a35aa39a344150766902909481e0eddd41e0e40a43f428a96325096380579eea7c9e0c9425d6009d350362d1114076380290e5de69c0cd8110dc097085250d955747986028f86ac150d0d8154dc1294642a4ec43605546024fb35c872dc80265d00980f54f76e5471788302912f241125c401e58c0a46168e5c7517078600290863a14f995cd1d58c92dfef3a1b6573476841ac53e9cd05550cdd58c5f8c53e8b87564477821a89114e48150cd995c84c71038ab25543474621aced32dd9591cc99a045c1325efe554332647117432876f3d114d5cd846b2339121a3140872612718b77c584c5021960065479995de4120b627143983fbb20d0482dca006bd5669408325163251284fc9e2d5cc945951c05334e186ed5241422701a746d5072908c554904d8144797c04231531701c285e8e91949054cd806996aea52842316325144c9392203108c5909805da02ec78d32513423129889fdec30c944d45806608d2ab695472b88201926e1bebb9c542e1c00649988a19a75635778606fdb8a374195d19de540d248d20644432986950608773e014cd0aa16500f9b1e7e703342b8493069b7a05a40cd085518c22273c620f54311664308686c1a9514c84594cc216a5f557d22317839208447161de50c8a25a0810d25c6c7c3241144620842fcba529550454d88211077e14f223114352086bf8405bd114c59508215660828843521553208573103c914844590c8211579e561425115422086b8a80c1104c29c9819e47af267a4130a75910075ec0d358c4829c981493ffad7f83120a74810511caeca1d4901955c40d08663d453250552402a53ab7fea0c941591c413588820c9423044230391ffee603108c10c9c40cf0b3e4ab6473a995103a090d23b9518ed8dcaabf9f9c86c5463b984103e419fd8954d8ae20c41a6a7b055a7160a9711039248187e10482585c19d04d37fe5412097690032ac1a63a8c502585c15c38b7535a31409758007222481b9d99d6e46001addc328cc4150651305508e2b57750541995c00f3245844031403337003ab9601930c50110540a1e8e5742b314044270057417ef0fc840088580121939b4d0210066150030add410e991cee65001c4348079021005514007c7df161e98dcad4d89deaf56f65d6372b983008b44e7ba108401104c021373b4a0252617882008a95bd4a108400cc4800ff191c200
private def L : List (List (Nat × List Nat)) := [
  unpackLow 131072 120 31117 0 15 0x9083a3c08cfc26a672a8697a88cfe2689234e69a108c8e54cdf3dfa99510c9433a772d9c1f23e443c461023cb9364cc998563129c713b88eae45f9a3250d846083143bf81f5f134e8944a4d8f33a89515ca7f87a3f2b5419286688a6b4c30224dcc89a0c52b628e91b920b8a87b632d2d19286f0ee4c3326b895a74a5fe56dd26f1191b119bc5d853250e0570a17e5b892fa897a5ccae466ab422016118c94386d6291f15080b5ec60192e1c95738d71e64a1c2151648cc34c59db35af9cb50c58064a1c64616d44c7845ddb440196104c94398a2298a18330e3b867953250e337cd986559237d51928706006bf93251992865041438e3250e3f6cc942f46d,
  unpackLow 131072 120 31117 15 14 0x3ec08acfa41b52da992d9896b273f637c714968fa6a5a8d14ca1ac44f3ac88fa3b34995351d3c84aa39159bf9113c284fd4193d55d8ca9464f5350b194b608f4695c2f5592458fa92d4ba36429b63ce61e794f2cb61dff0f274833940fc4ce00bc9640ad31e112834d21e53d040bb935f0c820a2112be39c8021ae8512f32c199a7cb1e24611329f94038bfa65d473db18e0c4f676c5d5458cb1dbce8ca6a0a922a97fd0e3a465e93b5b9b764f4206a32432142200aca4da80107f123886bfa44d23e57147ac2ed64fc82ee80d474b0fc576f274294424a7dc525c37d919c60cf48625d4b4e933f0fbc70b78215594330e09c5b2141821a0e8ba2a6fe23efb22200fcc8815d39f29ab32a33844002c8f960f8b8045622369121e7cc2ec76b69c97911a4a0d250c6286c9826cacb0112525ec0df50511c3bfd334815984a332520127ed1144cbe446c2b3a989abf4dc62829a94ca925b12e4a506757441dbd4dbd681ec34689df727072554e2d0012f9c85425f9228ee182a0b13a57c4345d95204add7339b4dfa9ad4cb9427e0e30f6944fcb91458a14300a3884e1fa8803373d1cd8a597648922d739e0f0dad265db356f40398ec264e2638a79aa7cec027cdd3a70971a0df447c8a453aa1114ecc46bfdb42896d9cd42473762b7d20a962d8a5bcf2d4b188cd0f708eaf2e7d226190328830b3bfd1e220f660800a3fc4d7884f8ce5670359a17fb654c48aeb39a8a29e54be077e52c77984511f846d473d3e1c231074881e936b050014bc9c670426cfcfff0a29a70cc39791f320d7f26f3f3d261c1b8ffe536582d4296c50fc2658e033da1a330cd316eeb249999054ddf6284127cc8af28b9d2551c31111ac50f3a67a0431b719820c8d88aab71359b619008a6b6944499cdf0d56c816438f8a04c4d89a70c338361f5fce866ad3b,
  unpackLow 131072 120 31117 29 13 0x67bb1643cb4ca642533851dcf879aa74ec5148984b4db8e5286414698b2ce2184453376a9ec70ecba75c6480a1f9d4f0da86a74bd619df4c0ec9d7e2cba935e5153e66773aa59d27e76e0543a30b496c9c976283cd2dc5154a5bb2877472f461e6ccf2d683b331b39eb54c4d256302c19101e0db4e764d45ac20bbd9cec43d71d289cf1cf3be8ddd33b619474fb4a8fc338331e549359678e43469cbeb0c37468ec2c4694ba0c1c8798f34ee961d8cf72ca424db89b95922cc6c19310a183390f3c4dff4a209c6d8ece26ddf1ccb2115110e67e903e699f5a8c652679a26911b879025662c24ad72d6d8ef38abe79ef891274aae458d2281618f38a5526a713d9518330df32d44424c99577888dc732b334f16e28f27856e431591d634f2566d3530671718ce122b87d30c429520a34c7aa844b69ab09332893f534c6c678ca432375f233c1653891d85bbe36d515d6083f24c143a5419fa1a4be4f38359b23d986b64654a3c7218ff5269a6b10564018f3cbd444e004d2c34760cf6e6f9139c6a3d55142269e94312a15c8e8e72c662e0d12438abd65c6f27f196074d83a68c61fb5156ccfb8c49dd73931efecd4e878b2412b1961908b6601a31a8988f0d938892e433e204cd7a9e7c95386da12e0d6fa6b0f48212065c98929e883d3b9d43a8aa04ebe26cc18740b3626c1b2e9f9a1a8d3e062292f5eb537cf2a6858d4208a07e105625d484d75a565103a28f9b494fc5e68a5b46958279492354e8a65f5f09341b05867e23c4818379d30895fc58a420769772493cc5376392a1e064b3307efe4081ba189021652bf3bb61ce589cd25aea371a99fe9151a7b9a363fa13d8b77066a24f99a6661333e6c2141e82dc9ce0d86a743c6f1c3c4bb647e1c32c120df0e5c67899a6571bcfcd08a664265b519904ee726c793e2da2210ca3283773010a36e909dc8f22440795b0109c0ac2063961a294a21a7f61428f1e714bec67c324021223f2a7a06378389a1c384a9c270cc34a0165b1e43c5c0e41e09ec95175478564a48a30151b74693733899e991225072462f8a28658cdb471352dd7a07a90aca60ad37f319060f09c7ef8b4ce964acc354786f435f16f98bf66e9493fd51d6c112326dcd4033a6d80b21e768c2fb0b07396a70777c2452a0dacc2007c2736eb9e454ff7e7a1f3ff424d4ce69c772d372653ab8afe87b9b3b95167f4f534edbe430babffcffca7c5c2ea011738b3c65d622f259d50d602a6f3f1a8e1a5c562ca9192351f22254ed0c87b937bb1aa011f2488ab37dfcf2e8d1526306357a9b39d74945aac377520cccfcee7e462dcca1400ee3e81853f4da28c500d862ba3a7f18aa114ea719c46431c1b8f4ca701939e59cca8df3e7ab03daa1b00d00f6c658,
  unpackLow 131072 120 31117 42 12 0x15f20668031221bbe4f272531d393224040c2ec7aa72969973592b484e4b2d061bcb8dae69ca246cf19e010518b92347ed20d90e93a75a9438d31520cfcc5fdd3731984f4b3a6521130e61c558f8b6910432119bb8921d8a20e697c19e84d211353b2b9899784b6e66fbf35c2a0280e7988eb5588c9913ca8c473253cdf1af4cdb88622b3ab49d2f077ca710d4ffe1c384b86c997c28a5aad390c2662a6470b15f2cd93e4ca5364819e28d33492a45abd9588c657a6efa48eb1e0250ab27a853d9c28a9d4578720b4a86a12ccedbd38132fc995bdca88650c7286798614ba5e627a47442a124d9286e3b33109a0dcde8e6b6c2e3e17e98b97692d7383f9d5dcfa2c6d60443d24cd10972665a3476a01ece8f65432455b1cecd08188729366645300c0907de819e70fcc50bf251e209e79ac5c64de40291b8498e3c88127075258896664cbb06f4738ba99198b906683d4143311dc8d3c6d384c3f9844cedd2756533f19fa7cf9c657732bda17ff0df44618c546b17f38ca66961d41021ef3902dc52f738cf2c048a0828cf7392aa21550ba04372339923158c75e7d6e34552d464dcac784260d91a51ccb0132d131bb987e0efca63b82eaf29008cdc071405fc320d35136469fe39279baa4cbf0909e2dd49e1ccff7a74f0445d236d90750889e4e2b2999489c84e4432ee28044f0606568310f1ba1cdea68d3d638429dc0ab3e7cc0331417c150ada808946ef957e8c8ce5b7b3564a00dcdc7b49602ab817b28bc30b0672ad8188f592f04f72479d9f7a4c8787da33d74230c910a2917a3b68a0f3cc23a671d3fd825c9cd058b9af35451ccc4e89886c74ea926d70e954718b282b996d9656e820f2a1f9e564ce7482664183aef28d5d682f836371dc30fb5a66193a9dd04889fde60ac3d7215a58b712be0438871d008e2909dd6394921284d47ab9e438f199711301c41ab5f8223f2ca41e649f3ed8972b4b46c850e2994a1c90f6ec692c413314c80f8f269ef32a7a1620e26c5a82638c95504e00ca79840241672ce16663103d309c7b8dc914793370018340e082d18e400b9f63d376297843b3fa097cd7269f1437e89c13d5be0639e432e1e7b10dc682fe40959e9d4e1d04b3c42e92623d2a5678073741272e4c308744640aaa25ecd6228b633a171dcc0e4ee82f53d359f9fcd88e707c3a88a1aa8f420b55fa865944f1cd9080fa34bf1c730b396723943f39fd24ee2c48b13af89bd09084c88973d242369907e8975e3be224988e8a06f9d36e49c3f0c4a47440487ba1890e39f3e8332e815350b502391b3c2e909eca77e3d5534a896228cac45a8936e999048c7b06efd7270a0d28fd8652b84e2c26d40f56278a12d36989e0f0d886263c9fa273d446e734e3eeb191f4f2de4c7e356f1f9d8fd008bae33c1a54ecde846ca098ea12ca0b4da4b2017b093cd0744869d02ee716adcc3ca707d30f11991cf7d853973465b52a8d6f062f43a2f95240a1b85ea437e5a2d5cc0d070b8202d20e48bd3291fd30611f3dc9fba919e359918fb8f14e62d8409a9fedcb46e715438871a238c662722032bd997351c5a848c47151b0d501086f743ddf9b3cd417951db2699add4cf0b8856f41a3a16a10aba89cc32f69bc54d5ee7a673d2917c750100786541a09fa951ba487e734c9a37b4f9e0863b4b53a06e0e4826c44417d1c0dce3206d5536831e8a4eaac851a37ca9abe8e25c7b1a3a4e191a8fd40be60,
  unpackLow 131072 120 31117 54 11 0x4d3f9ced0d4fe6f813f571a910e9966b8434031ef70f9b45e6f41689d264fbf872c642a01f72cc4826b773bcb174bd04547db447e81bd6933f27eca4bd4257a92c4261253c731dd21255446d8395a9fd9926ec6ce73de745764ba9462ef1fe714da8e6c061390bd71e448627a3f871575212987cce4eaa23dd15c90c448639536379c7d4b4f4823d3dcba46c8d0568d333a371dfc0e6d47f673da31bd18d9007059433d20d68ce2079004a019c2e8d03472a234959a8ccd10e7bc431739f4b103226bb741c59fff908b068dd42d69cdd100c643b33ff81ebb102fe74fa30f73ce189d0868821fda8e7bc9d9e67fb00001dbcc862a5fd6146c1adc4484c562f26fa13ba0928c5eec31651bb68c83877114250a5900c79a724f36779acfcc7046a6f38b715fd124ba880428309bd3ccb1c6617428025424d930844f29671acd141fa78722e3b98df530c685994aac9ca0903ce7f1746181fad4cce2712e3052a5d18e3767bcf3ff89eb94ef9072da30591cc80d0a891f23b911d1e4e79c81b157cb9c141002b537e2f3f164b8b36462ff37fb1aed4e51e84184f2318248d32c71e13ba09fa5503ba7d3338939497cdaac7e2540d51d420fc086ddd3c01923e4c60a6ec232e11ecb4eeca9a8650ce9f2ecc7d879c324c51a59cc9b87d453cbe9b00156ee76da22a0141050e8ac3892c831bda4b32a7b972fb8246050646686f3aad51d58b84657bd235a13e78d0a8660d3cbe93628cfde7b1e38f712ddd59287dad3c501d7d5103c589940851eef53ed087a43edc15dad04508ce63873283a50cc682c131daa1ef502ac67d857a80b7e0dad252054000a21510218aae7346a1b6c1339661cc3c972590ce84c81733e521c601ae807f8e38431b7c8d02280da401da048918387c7f37841e53cdcb866b8419bd0a40b9005cbf330d97339348ea74239839e739034e72623f5f9c2e0f49e90513943a111cdbc66aaa410a9f5450eb2708538579d964e512759c29dd9fa28f7fe8a24262e1ad54f8106c84494f1f8018bca805d3a9c964a8d76659943a0e19e84d5d8988930a30f510b9ae91ad4b7d9abb4ef5a86d342809e54ce512856a3d9a213aaa8066b89260898218c586a6c93fc21d7bd036a8409319aa1940fc4a8258370b1cfa0ddf07e9d327819e7d1a72855c5157240a0bc546edd3cdba46fca71075904cd19a2a513544387503b15da8980072d844c79848914304d504091939e936dc809249fb9d9689da8b5d23854a48acf376659733089a9368f886bc42dd3947f48400601832b89867172ae73223d4f1509cfadc7635449f988f50a12806841db9ecf527c8838e3a9421f48d93062bd4d8a18990e5ce50bc312ca3070f5ac995d47b8a6490fafc847e3a789c8e8dcb6715e22f51ab58d5b27ce44b2299794fefd21e0277f97f00d73821fe1dd48fcd49d225bfb29c696d48d788613c2c4f14a1cd57a78f8608398ddcb848858f2f2e20500d9e87ca527791e1f0f6a8aeb24ea4244a515b079fc3efda52d11f0a7bcf2e892349d1ace958f43ffa56454f4a7426522421e2ce57290d456149038ced867e5435602bd74c97e6eb47cf718f78aad2745619ee146444ce44dc225ff95cd0b064567e3283989d0d7106221335e352a90b868d33471c27954c8de7c023fb999bb9137cb23d3ea0a9e914b8a60c3395325050d52c825e1438a9fbcbf148c502538a3a60d4b489be47b1a41c8f466763e3afc22778c7bc57314b709ccb8c70a6cf93b2799035438a5cf03edb1e3a94d547ce53df21c78d1a5e702c3abf1f51560ad3049439429928e9e2692f3844a157cf3b082fd36fba42b0d15e8ea34148a110cbf9c72cb3a981dc050e1e7ca22f809e784fd36781e2f6e1f8592f107aa744611f670fec66c0d368ea2ccd13fa7ffa43f8a2b0d240a6b0447641c698dad46bd6404c9cd00f1de7cfa37401ae24e58a763b3407a4934dee0ad9f,
  unpackLow 131072 120 31117 65 10 0x8f233c271b560f11e886f3cd19b194f3b8851c39d215a3d007c796338eaa03f8e6a272553fe49c3a0d3c2509933dc9dd00b2d86ff545ae25198dce8759526511bb58fed66bad29a42008cc9d07661468d256b13eea903834ea1ef74ccf05659477b2285cc5b8a005497bb56eccb306574333313324df1873533c3621e0d4fae7d5038b3a41c8e7586f1fa8a99830ccba45a15390713ff8cbe27ccf2bc9a031d07d077913bb39e0b4e3d077453cc199e90ee306ed341c99d32ceab8836742919e7a8e16c760a2e839ea0d418c727f374424d5cdc0467d4411d20ca8f57283642ed81ac891b34571630fa9e5a0d32e846043a717de4f28c9ae54eb9a22e0f3ac69053effa6cecfaaa69463d729c92d49225a3f34859fd24f0da86d5322923bc8ec3e7e426c5d9bc2ce9eb70692e051397ca966649a42fa1f1e4b8a2714b45c31b124d2fc79873b871fc3ca4c67d5c41961f20cf3c2694132839da4d390290a528aba01f8f2726f1a434023c80d5b0665e33db99020f048781327029a938ba9a67ec2e5e1fc81177e83b7273b1e9e8fc3445cf2a6997f04dfe48c4c1fda25b0cf6fe75872c8e1d179b43e663e5a001339113ac82b4374b298f4fcb06a778a4a13da09bbc52f2327896a1ca770636539e0924c4a5fa644424c6a44c0e338671c358c190190756728c34721a474fe8876bd4354207ecddce8a003aeda1f8505de80fc3d599d81cdd207fbc34031902cc7346dc64f6117280cef883f24617974f10aaa85624aeeabefd1e4471cb39279ac05230a5b9e244c9a4f0852c693832f6a2038eaa89a2a3874a0950f6787dcd41aa2060d2878d6e739799feb686265a2c21d596768a9dc4c0326a414de1165453c24318a956915708b64473020b6ce3f0780c4d941e955207271ae41c316ad8ef7291f02d9118ba499d06d343ec69ace8e6ba9aa245a221095092a7027419717218d9788c274b169dca8c4868049262a9d480f24e9fa519c7ace192d8e8fa837e5163ccd1506cf4340a15d94e6da755d3f5496298cd506c353b55a43950ea4971d66001f444e05068933b7818cf4e7a949e23e3d14784e94e737249381c1d4c24e853c36429df2cebb87e613f0921e00fddc6e602834231b49d908a9032489fc290af47eb9402e17c911b7874c93db89c3e0c1708e9e476614048c2285d2035999ff98b650a862372f111a5548066ac2c09289b8923a65ed46c2172fcaed07928397ba3c4c9f80cdd335399ccf107f6c260465d18d90ec985ca336d2981d0d0ce77883670994965ac26b5d353e19fb528d277df33a09e180fd8c7ebd40c61efa8da5a6b613eab208e8f1906e993d061dc28ffd273bb44c423385299e9655438e944dd0aa877b3431498cd9287ea3c8395f1c704b07a5f3a36221fdfcf506513427352157503ec9ef058a7136cd0cc294793d4c1ad8902be6fa042db983b8ee707be43b18bf564ccfe879a3c5a1bec0eec47ca7995216698c9986176531817a6cd910aa293ba61ab40f1b689c33e021750d051467af388619d88f064672f2cf0a216500b86c553d92a0d6ce6c07b372cb824f79065c979e31119e4e0f1a8878e39932017501aa854b414223c7d273e640948001b348f3966dbc44ed1dbc4aa6e530a3be89a0acef76939f36ca1b4d65690649a247b11f5837d848fb260b155e8a8f85e0331aa1aac0b218628626f2205f4bd12ae1f43939f6a0e36e6dd44e1d9f0c0f87c70844596a0d69081a7dad39b51ebe51d5a51313d21a4a20f6768ef04cfa1b85551667dd82a65994b0fbe84ebe40eb1c714e2808f5838691e4d4ed8e867932d621d38e1423c0248cd9f058fc266003308f1f750fadc63a03dd6a07e4cda47d923fa0a510cade084123ca02cba0e5ba74b137fd1b4a4da1cc506a2e31b6012d448c9536bc1bf490ff27967428ca2410eaf690923b84a0adce9a26edc397e1ff1cddb473be3f1521aa1001e695440ca1edf9035e87893a5c264a0ff7e8504368d9a500fdc66fce46499ee58e26a968547159b418f53696512e9e24930efcc7d873a932121cf6f85ae8416e9893cde60566e40281cebcdb88710530429bfb4de9e76842f6e1fc6cea928eac,
  unpackLow 131072 120 31117 75 9 0x40c41b20904e0743a3ba69e848f5dc7d5c3916a2904f6fe76fa4721a0184ea526f7e392b996a8c0266e3547ee21d90cc108eda4f809a2513aa678c1479f9a954a92e5e604cf7242dce7c0748b3ec51c7492eb47c7e2a64239d53a3078ad3765a2cf8d5e2adc44932224f0ef865cd94790a61d4f8c4270b37181a998b6e47c5f2ed19c66d03725730336c17b491c947098347ea0b7150a4746339c0cba84b1a4482d2a021a368cce45d6e2a16a6648b26e7c55444e99f64eca877843c1d9d748fba272b9362f9ec10f2aa6ff53a5c9acf4ef7089b639591b8f8fbc06add3f129a714cda65a3443d19f968cfa0799935889e78d09c077785250960fd26ce7f9a294b98444d2a07fe043139de409f0e811b35319c6d49c0c8f2d31e61519508526bd738ec1ce58ca20871a4c801600d0bec752d70591f521056454743c0215c3ce02a7823481098e424c6a3e1424d98f36cca9457d225c09afa8dae263ce31779bce48c2486193aa69cea4e6da772937f11aed10f667d113cada0aa8df0485853836966e0de64668f35639c45cf35c5a4f456f23218ed6474d839e41cea4da288b6d44131dc950aba7951351916cdd14f86c164f4a17234f33a909f3989a227500825ef74f869e76cbffc6ba940221db69579273b2250611b409fe28b1930a69ad3d37c080bd377e19d7512b475ad3c4395c00f5b0a73d32259b1a671406465222d15e94b1da54a029eb1537117e664f73e4ba0eb4f39479e43cda9c984ee7487a139502029ce8787d5d46a21fddcda1076643c391cb9d04da80b23d2e9ee34f34e81b73fab994b5043e77ba378127868eddc7d3446cea21e10330780b35551ae3cdfd6634f3812a59d8f8ac5e0635299e044ef8678b1317022060b576451d311a183c0fb1090003a9733000bc2042bb3c8e226dcfa6e7b353f051ef6d3a8e886d3ad2212fd14d06726a92312fbcae56506f28d719ec0c1ea957e2cf11cc790ad67b7638b39f78ced5a7f7739ad1f6d4e24079d03dba9f4c10e4483433c2c9a1a0d2c872813df219ea0fdfc7f65432a97a450d7265f841ae97c3d0d1a70423ede992a4f8c6768829af1f584f5a8a55b46379d3e138f67c5d42c5a6620cd5c90c541de14cf10fa45ed338301cf64f08074be60109cc30e4fa425f3b2d1c344bf1ec9783dbaa0258ee62c052352a20d68fc5666792b759c0b8c6426b3140349e15a797c6f5e360c1ba6909f077c03b95a0638e16a7d793a409bab4eb5470d63da1a4688ead49d4e45129f458fc666d313d599b8852b7a68822f75a0200dbde870947501f0c0f882848b3f411fe5cf5fc5fe230efa57c8e880b53c4004a0fad19e483e5353a1ad1d27f68b093cdc9f4e8c588744442881d040b7f28e573f3b9cf84f20a72e834199ade0bff6a24039991ef5942f26dd230c824308f6a8602a3bcbd4f6cbfbe5f792c28960e8b57a6fe42c9aa1cecde3485ef35401ed9100a6811d3a65a0b50f4f0746239b3a0550fb9e7f06424ea2708ebb692ab42459c609012a79c3494020c08eea866973d0726324e1465ac6372ba528902a670e735671a3e100dc8152400f1b138ed7ea1c125e9a1720e07274473d4b9f7b0f73cc8352d361e530c5f079923dcf27c5547ec9ee8369799538b9d88da148291e290ea988a2c38e89b610e0d87915380d563f8afc8788544999876cf17e8e0a3c841e408f63a75843f00a303cd61e7ca739a49f658e0fe79b93b37191911cc6765f393e99370ef268f77475ea2d9cf4e28315477e98a34d64a86e842a8a19ace53492724f1622810955c827635db1fd251bd44df246df1d87cd4a272cb3e749d36d06a4714a3642183012716535449759f6c8cc4a79073e8e96f1929f68f5540822481cfdfc7fad4613a192925e86e5a3cf4a0438ec8c7dbd3a383450a8ca66bb044441bea4f54678a43cfa1d5bce5ee778b453aa2bb112527d4237571e5bd0068790c3a281e4f4d5ac719b3e1a25470f90469823a6a1e0c0f1f2879542cb23d54b47c6d49442e9d05cde047b9832011e7cd133e814235329e994fae879543d1517fe52696703b3deca0010cca677d32ccba1a1504466e5a458da20dcfa066dfd439694780f6ce6b423dcb9f584da6474c834c79d308ea3673553c609769902a0a3bb,
  unpackLow 131072 120 31117 84 8 0x3ef21de54eaae77e43d4d9f384fae07a3e39aba0790e4b47cad3ff51ffacdef26e0f3bde1ee38f49a82aa354f9b79d0ac67bad45479cd04ef3078bb3e3da1638ea1c69ae36a51ea1cdb6861f836dc1c370ceda80d637c99dbed036c6d4037f718974e5d887e334f29df3cf4fe8f3d38fb1da9cedba5de63407a18fcf9fa6ac92d169fa7d0c446b8a57f49b5cca85a54e43defb3bdcb3748d5732471f418eb3c725345d69a314eef7441e2cbc0f558a17857ba30ea952c4b19c671b2de2a433cc05a63dc3f901ece0ef846f023a5f9eb44f5f47f343e62a0d60ec4e704c393c9d910f3d47c1b3d32a1e58eaba7b4b3a589d378dc2e67604dcd1f684ab765b9934c0a719cf41a91fd328c1a1e11326747a318a23a60bc5e964f3b6da1b90cbfc57f12e6d9975d24d0616f351720fe102847ce849069fa5d573c9b8d33f21c74cb3c85e7b367c1585525484a5022ac9d33cdcce82064470a32a0ae8e75e0352b1cb95037e6dc841ec3305502ea625a985a96350bb7c57f82a5d17e54bdb0604a383a18804ed0e7f0d3bb11e3f0ed70789239e69e78cefa67c263de61ce20e7447daf3d639df10fa7874623d111dfad1224887d3a409c4f8db868c3d3ad71ee78dd667aec37c823a8517da68a53b6a9c5a4e10658494265a4d012cc688b23d621add0c04c6a9a2d5b1ae3cd0e86b2c367d1ed8ce09c59a641839cec0b8c262db48b0966e8c13a4eeb2ce222edd19027c34675d97c7cee68631929442105ccbec64954337291353ff270d23c919d450d86b425732ab9b014d42466132f3f1c70d0b20605b3d48a0d84dcfe6c2738fd9d07cf3f26e5d42319f4c4d4a86e8c439e1d4c8ed1677d4392b1eb8ce86c6b5d483d20d08af9e63c930e19ba6146e480373c5d9f384f42e647e42af21f192a3293f14bb4a4a60dac279b13aa321f80dbb072ee4400a29b8d2ec57e6444b9adc0eeb65dc32d369e3fce35a6daa404f9ad00e2bc7b083cd298f58e10c8a5751e717412058a6597272908628a6427dfc318e8326494b6585828c80df80a834488a32d7955ac9f1e615938231a564c0227c2e33139e795179285bf3d3d9e144e3ee7a0e34291e1f10baa821940ce20274ef707287376a9be3903207f5f31201ce24ddd869b942dd228b0d5587ec333c51ae1cdd0aa7c23af19a95d0c8a917c4341a3de0af106e4643a69eda4f9065bc0358513f95219e837b4df826abd243a794048e6a39a10ffa71884d379c3ad495c41e54005a0744c57a7e0b36302586cf30a659a39261f7e524c667be5f85183d8a3fe8800564698a9cd4c461512c741d08a6fca58f831381dc00b57e773e32cc9811107a077e73d259e464fe84741d3b7d20a0d028e6d4f3d681ceb1050c818a3add1d52109366d573cd81d47509f281ed369118548ecee79853d401dbf8f98e7b743a189eb24d2a27c7239eea410cec5a73d53b95a366509fc707e48491eb552abc729147a725d44f91a84163ba91f9e0dda87bc551dd9725ccee0812c43971a7b5340abde3480f9ace0a1b6b1d4469995d710eee7db035d49a780c72c60fd4a171ef58e7546b5531259cace9bbe606a30f51a211248454392f9e2097cdfcc720a3e069bf110b9c7ab83e091dc10fd36740d3eb89e3b4eb8073153dc49cfd4ecb6784b3b0e1e3a50e4872c63ae09d2cd22647185365b9c618f18e832f3f189dac518c87a3f4a46a1770ea0aaea53a5c233d4ff3490ed458b25200ef4c6397359e18f8111a2598d37d01f934e2cc957f5a34a42d5c70e73442de194b3cbbb459e227c79d38125588570386e945ccc774a61b462898be0ee6678a542b1a2420ecae79693bc51c54a7cba610d371017760dc6286733e509f810f8d474243bda1e2ccefa6738d3f671ec90fdd07c013b301ad14e98e7a8744b022df8f9a876023abe1efed0b807056393b208e0e3307c8535fb9fb70fb105c0839a71f980cca2807a36b0a2b24f9de5e3f3c8f219fceff4770e3a52a00152b9e760739b699998e632786e3e7e993e91e52757340111dca8e23e79923604a248ce4ea7ea43fc4232bcf8d66bf845ff15cfcd5ea626b44281e968e87473cb3a1e9ce30e6527dba3ffea2244e548b959,
  unpackLow 131072 120 31117 92 7 0x3d7e9e404f10677c83a9b9e7bceedc765c3ce49f6f0fbae75ed38519db0cfab87f1b3af21fe98f63c723338541fcecfd247b43399e1f924ee3a74fa37321d120efe275ca34d2177b8d77e91aa38e899a1105ce6fa332209ce0cc98283984232ae70cfed47e20403a18f1cf5364fe8392f1f941170257123b72a875d035067a33fcb151d8c5d883b530d4a0bfd17a8a1b2406199f4d0c6a63af4824a42f0d192806a3b0c3264cba1c5dbd3cfd9cffd168290122eb69f841221ebc68364d9cbc6815e5e9b2ca5157bcccee7d5c32f49c9f4f77e7d0e3cc09d7e0f87c77e83d561e5eceff677383b8c1f7f8f454753f3f0a1fe20ec52793139679ed84f2307a943c739de4509fe7e1938fa9d3cd099280f63eae9c1f4ead47c5b3e11a207ce4d47703411e9e3b4fe0278a045149afacf1946b20400e1b30cb4e46b4949279a5bd1af88c6d3bcd1d648ff907a9536999cc050694854439b599d01148a73d34490a2c08c196896d58ac1c3c53b46b35b4a6b9f1dcfc247d4c5d659cfe8d62a7bd037fa1dd0501147b5333a99faa10df28faa424e9cd94d097707c368798974ee6c628538a91f868f5d273d33b041f65cfaca784f3edb9fcf8fe467d923def9ca68e7907ea338cb9fb4cf58e7ee93c201fc80eaa08ab938bb1d889079895d63d591b6e4f74e777941991d1ccf1e481993fad1daf0f8266d6331cba085d02b2601232172160cfde87e413ba4a4f4d044c78ab351da3a79186882104c00241a90a66818b51b79d590d6808b3b32861e7612bd2abc0496aa66611a927e8e24b41998105c06ab94a8b1a5b18fe27607243f1c6b9571a6bbb3aba1f3b913548248398a9b900f6f0787f3be555d48f23c61d6376118b48f96476b73c949dc14f5f678113c881d7c4e9ba79cd3cdb1e810faf677c741ae1df00f19a780d39e49fa2cee4c7ff63c7c20f38efa86d9d3d4d1dae8f3707a6338d49c044e43e76033b6d22004f3ae85f13b159a974956062643b169bc1112f868c238369a700ffae7aa5288516354a0d47f774f241390cb79285133a4029b44de8a9a343d629ba44f91c6c1545f2978d4f90a97732b10921c503a673662d24239a0a0c2abd44069a3b110576c128426314f1cf5886fcd41199d3acc84886d83b2f1d71679be45943d819fd0d0638790c3af61edb4f4ea729d3ba01e935087879bd39a21ce38e8dc805b3ae89eda9022274a03c3f1d3c0ff22735341869b24d00b888f7385d9a794ee4e9119411b9c818ce7482c43bbf1e4f5154cb0c934aa9e148c4f47c683d049f7cc8410806c326e982091f48aee44926177690afe302f2e299f420cc4c5505273a9d7a8fec655d436889b2a52902616b2f0b1bb950e327ba32781151306aae66474b94a5940b2f884297d8d1be98f12467771ac495d9c6b8046892d4d95154bf8c5af0336c1107cbf92587f36571f57ceb8478d03cc21e150f0867db33b959ea0cf498785939661e114fd087afe3e231fbb4ee1c775e38789cf54f43a6dbb368b9ecccfb666d763bdc9dd7d0afe7d613a7f9eca8f9587bb4380d9fd18fc5283125018a38e907c887ac3a861df1ce5d26eea3fb6a4f3504187fca333f1aa7914208c85320f1edacd5cc801c381e9e0a4e70e78c34f0f1d520cb2091e63ee7a015d1a0c6c2739709d4a104fe9af83a74a2dca958a613a24e11705c67a460a117730e9c497fa5ac52ffa9b234d5f8669a3a7f98e0cde007d773cbd1e9c4f6127a573ca11e818eb867e4a3d9d9f6e8ed3673b63d0a9d94ced1273c93d5e9c904f33a782542b99d8b4e876780b44731f5f4ef00819f39dda1640e0426d993c899ded0ecd0889e3e809ed0cc438671635ff233b8c7ea6df63f1d9de10e6706f853fed1b5b4d4366cab35cc9e2b9257e7e0039c69a49ced00941e41e81f99ccbd06c0f36be23418e9127b92227c9f90d1264642b3b0f1d374e5e46276303b9d908e5ba71e0387218868f972747e37ba9f948f1487a403bfb21fc4faaca559,
  unpackLow 131072 120 31117 99 6 0x1ea7cf39079853be11e4e4f42c7a853ca69e32cf130790b3c5d9eb98efa6774d3d369f298ee4a792838e19e5d8feee748040659c030f49e76ed3d481f320ecec782d3bd29d7f914de85043b391df08e9c67f75375f9bc54ef307f7e3ba5a0885124877f84f29a6268f978659234ac1745d262075fe37f71ae58f91880534639a3da4e5d468ce390e1f6d5037489e53dc7284753b0c7ee141529cc88d28894133cec1c9f8fa9e6f862ec922ae117f8679159c595778e69ccc7640c32050cd29c720f68e0215fcb7a13b6a2d2396394c72646a8356519a78d7348111381b9dcbcf68079483c4c9dcd8f4fc7a363bde9e990f3d879203d031e778f5b875be3d3fa0b68f5167a603a931de44e938784839a8a00b0f32c819b3c4d9b654f2867fec3311a0370df206d16483d1a080ecf673783c4222f1cf3308a0c235d1e050bc107c0d3078163b4d8c092182f119e7d8ccac7f56432b9b5a1095e6d4d36ff9a640c63a74004a4998858cb906f42413520054c88cc21f2f131795cedb67aaa3cb91dff4b548650f35aba0584de7e7af136fa9e08cf34a91254bc5211890742b246393c9b9acf41c7a3630e39b79cd1ec88e53ce01e52aae2e9ba0336c1ab3cf5b479023c939e138eefa78c63e011ed78f852797f3dbd9f6a8ea96724c3db2a12f909567c8a37761abf0fde2723b3c371feb9022475b639a61a24115246e9533c1207990172783f33c115e452b24779d3b3f15344d11a73e040671d6eceb6c797a3d6da7eb0d1187a9d4b33947b500a8a1573cc729b00ad0e8f0e328c9db3d038697ed3b0599341025c70e6495e9ecd52b128d1a3f089d930ae7a74ed2f92a2794ead25ab93abb9b900ebe684534528a431cf3c8ce3e30eb98409415676c53290aacb8c73c680f2ba2ca324ab5a5d21356c0ecb0d99867283c359f3b0f3e4779f3be01ef88f4f879343f5c9e364ef7479c23bef9d90ceab47a403f509ec34eeaa78373b5e1f1d4f22c7c773bf29e7d100887dbc3f059dbd4e66c7e9346d51b0acfb4e820f462b21d98d1f4766e3e8f1d2250038797439baa1464e5d081ee2c3421d30c82665ff3677232350d56822738b41a1711d3486a13d7f99564eb84974f33f51e6d4f94a89f843faa9ee8e89a2bd4354fa41a93518846541299976d413679e742ab31bdd24d058c6350899c44d97090e33f0ca09c4d5806efc30779b390e72c711ba8bd166d8c84666c3462098ac503527c663ca01ebe4f79478333b511d5ecea407e733e291ee00fe2076233c109d644f30282b23e9f9f5c4fb22731c3d501cb8cf892837b40959cbed021480404af3a06ecf02c81c1467c15a18dfa86a1e46682436924fe6fc637311f678f9ec96cd2f989bdcd08b47431369228600bfd0622b42881af80de20805d54be25f5ca07285933a109fb44e85c66405b0f14964f746705a3f4c22360b14e681d30409ffd52c9073ba3370a5f68c3526cee351519c48ec286dde489725008f09260c736f91ce5cef96951d43189fe20f58276663c42b424676905de63dd01e874f0a678af3d0a9dc00f384786c3c3e1f88cfa7475ff3b321c728f8367a6440f09e538fe3a7d60387b1c5c8f6e279583e4a1d43103e07ea23b3c1d480f98682753db21b08ce0327c5c44669d2fcf80277d239ff9e45ce1f477c83c94a29ece7ec7abc3e2e9c564e282795136faa176cd39275c736e01d51501f27a7e31fd2218ceaf67447357a1e1d0d61883073e491cd79214c632a430799230f8206c56258f9f034e23873684c3820bc0ed08579439b79c730f4e063ec30771d6ece2ac85ae3791a027cd6de6e5734a89e4cce90caeac,
  unpackLow 131072 120 31117 105 5 0x3d521e190f39678cf3be19eb50f2fa7a7d3ddb1e538f0b076b43de39f540f5987a063ce31d288f4fc769f3ce41d800f3a67ab43d621dae4f5e070b640b59f7c4df88749e40411e930f5a48ab23c7c1eb3902b4677e35b9199bcc7ac7e17402599d74f4e0752c3daea01210a547bac3e229983d26f471173b32a4898d88c73b8401ba03f50bcc7e53374417c90f4125ba93a6e1c90d046e6fb431cd1e40d0c26662e41441bc60d7be4de139c21b42d1f1884e6478c3431cd7367b59276c168cd0d588b653ef9a21cd41a468713bc823b9108827ae4a859170fca99a71972bb81e954cea285912f709ef80f67679ed3c871e588f36278dd3d319d9c4f350780e3d089dfecf3567a573dfe1de40ff647b5e3cb69dd74f7527a1340371dcb8eafa6efd3e2b9b814f94480c53fa19d6f4f170700546391d1b8ef0272504617a1558d89654322f73a117d138666933e7b21d30da8c72554a761e010deaeb470399896a3907866d5139c29d314d9166ef132a798cb4a86a6d3f3ce02e16d03b45d8b448e1bfc167bc74a630209f01cf8f27ff41f75a54b49b5a63ed3aa497b0d12d0a27735f620138fcb68beb3303a9be141c85b5b5c6e98540e41474c4367e1a548c809276b368f99548fefa43853a2c19f1121ec7a8b3d649eb5cf2fe797d3c589e640f1b479903cca1e008ed7c783e3d0c1f5b8eca677423b8f1e3f8f4b479663a139eadcfc3a7a2a3b329ea58fdc87ac43f569ef2ce9e47acc3b3a9d384f6d06c58370921e71064682f43ee19de54ff3691b53b531ffe4d6ae62d73d2ca1124e10875003c4a1aaccea1e79e840ada5f01202a798440a49a96ced286e8f3e612033124f688d33b9224c9cc854568e50121dfc16e485d7b34a2a6060fa3c5dce2a1f1c0fcb94877054bc72d0c9150e7f6a32d41ba1cdb6a742426829d938d0ee8ae534fda0f2cda0e7f4ba54294994ac267f2668d215f20aa5e7aa93cf51e738f16678693d1d9e514f5027a9f3ccc1e9d0f38074773dc99ddc8ec9e78ec3e0f9ebd8e45c6ef83b341ee01096675fc42419f848e1ea740e3f2d1c5dd09307b2b3fda1e97cefb872da43ce9ef1900d6914540a41f64cf6107a59390b2248115ae82c53ccba13d1166281b33a531bb9d34e486c442e3a3274e2a2911740021d1c8ff8270d54ab51de95010876de454b20994f992879144441b239585880b93a649e19d13da7e0d40ada0a20d05c714149722c750e6e2697c383c1becd0fac6ac33cfe17dd5249289a741b51e534f6b476c8bb39156dccf7866f6375b16c30f62a79303c621e448f14478c83d1c1e624f2e278e23daa9dadcf5b87ac43c289f244f69a7b863bf49e4f0f9d478b13cf6a0c18ddd47cc23c1a9ecd8ecf279c93e909be38fbda75123c2c9cb50d16479ff421ca2d04ed78728732911f74ccffc6aa83e6599120ab44701b4068a2388f8d46563449a230acdf807c5138981e204d4427a0e38219c2f8f0b67b563883a11b8ef7a75a4439d1d0e0eb6a639d372820decf2867fd733309a570bfe663fb2f67213d0f25669aa3ccf9d6c503107dcb3f86969fcf46271a630519d6c8f3d47d633df09d98cf3747b6241a89c8f8e796b17e,
  unpackLow 131072 120 31117 110 4 0xf3f4794f3c999e5c0f3347a8c3ce69e208f2b8786e3cec9e7c8edec78a53ca19e284f09c79d73d701f63cf0f47afe3dae9e8d8e92277563c9d1ed60f7a475d139481e880e646766a3ea11fef0e78673aa38461e500eccc81192f0619bd11374757d2c3e9ac5d058e975b35fe9b2f0e4fc74c338b5249f0c96c6a493caa1f3ecd6eea1b442e616060ef427ac740021e76ceb8458733ebfa541504306db35a4b9f844f58aaaa4331b28ca0e0445ec53b659b668c392887131de959cd0472687936c4a3068bdf496703fdb1e4b133f074bd340e2d9ace7c66d6c289720164f1cc9eb332dc9e014e5405c07a124980b4a5947a113d079e7a0f23279653cda1e5b4f2be78ee3c7c1e4f0f42e7a0f3d1c9e218f0f678533d331ee90f32679983c7b9ebf4edf676fc3b8b1eec0ff1c79113b851d280f23e790b3c89205e100dc752a3bb49de24f036773d3fc31eb80ee267a513c8ea4034f1a681d93dcf21160ebf0744f41649f318fef0880d34f59e980ddbe7f1642a623f2ccfc6705333ff9f9810146c5904c4f23078ee545a9e39d02a6f0c1be797027ae1eb90fba4812343e21f72531d878e845cb9a6010c1e5d3b3a8896938ed6867bd38c32bd5d54dc6c969169923608eaa49451165962489e5c50ee29b018378d7b86dcc28ff98a14a45a82e029519e988f39c79da3cb49e3d4f04c78663d259eb2cf69a75be3ce91eb5cf80077bf3a7b1e0e0ef5679213e8b9e6d0f9ae7a173c879ec94fe4479c03f0f9e069019671ad38c59f05cfba077123e4b9ff4cd0e08a8137db20385116a64f23dba231e4e8326ffd3d4c9e8190c0a813c3d2723f70b5be74b53beb9ef1d15cc8c2b424e22f20d4da8b0146b99cca143a4936b49c825b79047e46b43fcf99b78c34261bf29cea7498c19c89344720a1084d7fa676b4ad8a6018b3e48b90448427098fcfe71c843769d2d4b4debcd4407d9d3b5050a7178425715ee923b8753d48dd9d860fc0e6af449daa20f55539556241a71e840f3b4793e3d011e7d8f434797e3c751e4ecf53479823c8e9e67cf35279be3c4d1e650f57e79f53c5c9e6c0f8da7a793ec81da4cf82c7cda3c8f9e9c8ecc0781e3e6e9d7d8f56e80623b481dae4f5f278fc3ca69f018ee107f4841d29b768ddd0787d41051be68f50e6ccf39259eeb4fbf07f1734ef9c945010a79d2371f1d484e0606c6d34529bc10eba282a63d53a18c0febc7fe63ff81c71907e26bef36461908ce08092234de82348d05f46f8f3803a219d0aa0774e3118a18a946c27bd342fd9dee4e9ca62863d4a12ef51bac83323a4e1c284fc3276cc3ec79c4c4e37c7d7746391bde0f35ea829,
  unpackLow 131072 120 31117 114 3 0x3cde9e6b8f33279343cea9e584f29077f23d479e12cf36479cd3bde9ee4cf23a7b503d239e470f42a79213d011ea6cf6f479743e419f278f45a7b393d721fdb5093e7cfb3ba59b4c10b6468253ef221018fcb876ad3b4f1e17cea187a2339c71df60fb966de23bcb20018f15e8b5d387818b24f1467de73b7b1ce5d2d14707c3ef61359107fc98523df91726d168281e63311241dcb9b872a03114a58b8f63a9a69372619590ca0c774d4dafa1724bbc6895741eda0a0497e8659638d49cc7cfb40788544061d750be26840848fb2a334ee4ac72e33d216fe8f1cc976731791cddcc6485c0734a1d0238b8324eb4340298280ba287c6f28e39e87cf11c7a353c789e818f4ec7a6c3ba51e480f3907a393d4a9e3a0f4b0777c3cfc1e8f8f5447b0e3c291e5a8eeae787b3b861df3cf51475413aed9df24ef6c79b73d8d205f8e6f884ff3a2e1dc34faea7b39405ba0bbce0fc7faf3f4aa3858fcbc70c73e0c9f3e0fa1e807a4023200dce3528c7241f721e48dcd67fc7435b1f600d3508e3e39f79fb64dd888f113dd71e071196a82923f79ace7cfaf24aad3f051780d1eb450d33a42a2e5cf6408b5f1d4e2089109527fa7299d9ef6081568c333dae1bcdced2e3b1c373c9bb6903c48fb738d51dc09071e81443960a0220e9a8840845689d1c13ae880b63e419c9797117471f2f039e7c0f31a79ad3cbc1e66cf35479a03ccc9e534f21a79b03ca31e370f53879a83cd01e47cf50278e93c9b9eec4f46c77ac3b219ea48ef1c77d0390e9c75cee1e7d0d40531cec0f81079de3c151d0dcf56e7bd43f979b7b8f9767d1139461ad1ce8ec8a5443029fa9ce28a84c7435c9dbb100567fbf35729c93508e0807b3b2f2664ce7be5c5c311a1fff4be2e801c3cb79ac78eb367e0d3a929bfa0d3a676412ce69c8acfba466e839159dbb91c1e78df39061ff293e18817c42c09d6a8ff50856b33709bc94f90e798d3e96a3744fed85f524b469fb1cff606c523bd3200e8e8ea77403a4d9c840fb9075c937811d1c4ded2a848,
  unpackLow 131072 120 31117 117 2 0x79983ccb1e608f26a79ea3c8f1e670f26078fd3c351ea54f27079ee3c729e364f60079633d4d1e844f45a79de3b499e13cf25277923cea9eba4f62e79603f8c1e640f9ec79d03e7e9e310e9e276823f2f1f22cfbf477273dd81d798f27084e63cad9d000f66e853b44b1a17e0e4967e9b3e8599b3cf81c8b0044642105d19467c773ed92381cc4968064313ca2a0d16c087e84b4e20a5952729b01305ba265d20f27fb323d423a3d465e5a8d4b939d88ce164875a45489ab7cd43c6fe23f469ff58fd948fae337396c9532368fb45ceaaad4ce1c878873c551e6b5249a74a2452895560da2a6d903e3da2b34eec945c926f31ca109f3e970d28661887cf32a79883c989e86cf24079d73c819e2ccf1f879f33cab9e5b8f0ca79553d0a9e304f95e79de3ccd9df20f2907ac63cc51e74cf4a676c73c421e190f6a2780e3c7f9db5cf5b8798a3d201dd2101a07da53a009c360ff2478293e0d1beb0e7927b6a3b9f9a018e65e82523d6d9ff04c546739e399b20c80d35e74aa39401c3410bc26ceb433424035073264dd3bb422eb0f85c73653b381c118e5107d242f8721658dfd0748540599f4a8ee646feb390d1d5c8ffc67f5a35f824bd93a005c1434439ff84f9ba629033d31b464d86076033f2fa18f4d51c6bb5493e9595cd4ca7cfe3d43217b8fa98747643cd1f44d06f87de938b320184e9dea5c5,
  unpackLow 131072 120 31117 119 1 0x3cc71e60cf31279803cc61e4b8f32e79543cc89e688f38879103cd39e830f46c79b63c3e9e57cf1d079413cdd1e86cf49a78ed3c179e9c4f2fe79b33b639eaf0efc27a9e3c381dbeceec2799b3da11ed38eeb478823c3b1ecd4f3be7ba43e931a40cef9a7b4e3b16203acf82683d042fc1ead104e483373c229de5503926915383f9cf18cfca81cd38f61eb84f94e72383878a0570ed9079f6380b99e34fa266f1e3d2d99c1cce58741b3dba1de2510f656fa2a3f9bd88bc4086d6337e228ad211c5da0348c9e78d1624872135d3a05b4f95a8aca48489de8ce6fe62ad372f1cf10e9ea734e4718227a4eb3474ec3a7b1f6a0f2647cb53d3c19be8f08caa43]
private def d0 : shiftOkT pts D T 2000000 0 = true := by decide +kernel
private def d1 : shiftOkT pts D T 2000000 1 = true := by decide +kernel
private def d2 : shiftOkT pts D T 2000000 2 = true := by decide +kernel
private def d3 : shiftOkT pts D T 2000000 3 = true := by decide +kernel
private def d4 : shiftOkT pts D T 2000000 4 = true := by decide +kernel
private def d5 : shiftOkT pts D T 2000000 5 = true := by decide +kernel
private def d6 : shiftOkT pts D T 2000000 6 = true := by decide +kernel
private def d7 : shiftOkT pts D T 2000000 7 = true := by decide +kernel
private def d8 : shiftOkT pts D T 2000000 8 = true := by decide +kernel
private def d9 : shiftOkT pts D T 2000000 9 = true := by decide +kernel
private def d10 : shiftOkT pts D T 2000000 10 = true := by decide +kernel
private def d11 : shiftOkT pts D T 2000000 11 = true := by decide +kernel
private def tOk : transfersOk pts T 2000000 = true := by decide +kernel
private def lOk : shapeOk pts 32768 120 L = true := by decide +kernel
private def s0 : sliceOk pts D 32768 31117 120 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 32768 31117 120 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 32768 31117 120 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013b7f3 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_ofT _ pts D T _ _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) tOk lOk s0 s1 s2 ψ hψ hmask
end Mask13B7F3

namespace Mask13B7F6
private def pts : List Nat := [1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 20]
private def D : ShiftData := [
  (unpackInts 524288 32685 81 0x1fca837b700002000000000000000000000000000000000000000f9a022dc8000107cd90caf60000800000000000000000000000000000000000000402187707000041fdb03f5611d8000006000000000000000000000000000007c0a11e6a000083f5b382b000004222446a66800020ff4c1ecf045f10836e00008000000000000000000000001ba21000010fd12998c400010000010074202f035e6000031014820aec3be9000030000000000000000000578cc000043eb6bdb3900004000003e5b03c69000041f7c036ce08c00000061fbf43fbc088b9000060000000000000084d04000044053073ca00004000003dae8833d0000427cd841f180002105081e140578d8000310a5622510000100000000000fa9c00008a57e000021fe946a75000020bdee0000440e78823c00004189400000855a5000021b6b8000080000142d000004505d00001175cc0000437d680001000000000000000000112c08000043af580001,
   unpackInts 1048576 389099 81 0x5eff05ec9b5e0b75fe915e5fe0df16000065ed085ec2ba2029000035ec7214647000025f53ea6d30000025f0a82dbe3000025ec355f7c20d7b4000035efb95efe45faad2a5d5000040000000000000005ea93600c311de9000035eee85faa12d89a0000326ef300001a04880000131593000015f6f512d3800002000000000000000000005f82b11af1000025e8c3aac98000025f25d27473000025f5fe00000000025ef4b1cf0b000026029d2848200002000000000000000000005edb15e7505f5835e77319f1a000055ec165ef205edd05ef110cf83000050000000000108980000100000000000000000000000005f1fd5fdaf5f79f19f7e000045f1cc5f0325e8840cbfe00004000002822c000010000000000000000000000000000005ffb85f37c19ee3000035f3b55ddb70cb110000305a48000010000000000000005e3870cda2000020000000000000005f7de19f03000022c17e0000100000000000000019f0f000010cd6600001000000000000000ae760000010561700001288550000100000000000000000000000000000000000,
   unpackTri 131072 9 0 9 0xafbf7eb22bec6832b11c9564bc796270fd0ff357e0b89a69ef118829c37abf16b68eea81b7833deca710cafc54593e41d15a16f7a07b7ace0795f87796d8b39d136270b8f7917b50ce1015f7acd74b9afdc8aa1605722267915f70e0b84afc4),
  (unpackInts 524288 184646 100 0x168bead1e4656080000c0000000000000000000000000000000000000000002fb065d0040000968562daf40000400000000000000000000000000000000000000000016a1e2d14b00004b4b39672000002000000000000000000000000000000000000005a2bcb5b5e6b76000035a16eacde86efd8000359f2cb2401515780003000000000000000000000000000015b5b0000159b2ab2a6c00012cc0159f100000968b7acbf85a1d0b4bd215c0800055a206b514d6aa700003000000000000000000000000000016882ad39500004b624ae6a0800025a5f0b584400012d1495b5beb76f5115e000045a266b42c1647b2f383000080000000000000000000b3b1c0000aa32900000000093e0100001594cab0c0563f2800035a0c4b20857482000035a532a354400012cf745961eb4b9567b500004000000000000002ddea00002a9fa40000ac77600002adc1594c48000256926000056e87ac9085efec0000d71f98000158690b01200001000000000049a280000ae4dd8a64e000095872800015a1a0ad29000012d2ba56d58000096a502bfb200004b5725e05180002595b6b65c800012d3e2000020000294dc0000141974000069e5a800015949a00005c127800015aca00000566ee0000151ac800004000000000,
   unpackInts 1048576 375563 100 0x5b7865b3b05b1ea5a7b7b49b7000055be775b9ce5b4e45a1e4015ee000055bb055b8532912e000035b8850e31b000025c3ef729fd000025c1395ba761ad88000030000000000000000000000000000005b9bf5bae55e6878ca6e000045bdcc5bd985a747011a1000045b8755b9675c1b2b537f000045bd415bba05b966b462c000045bb4e5b3945a1ae9a480000045b2dc1d00e000025b6d423cef00002000005b9585bc3a5b9b35bded5dcbb5bc3e1d67100007000005b5645af37ae76e000035bde25c75fbc532000035ab045a93a979bc000035c3125e66291324000035b6b75a5930e488000032dd69000018401200001000000000000000000005bcaa5bdc15c0305c0d5909eb000055bdcd5b7275c2155f52a5bdf016f9e0000600000000005a9cd135d3000025be05bd2aa0000200000000000000000000000005bd015c0d35bdab9088a000045bcc45baf05b84b59c6e1688600005000005e53d8ecd3000025acc7b6298000020000000000000000000000000000005c27a5b4e99067c000035b7425eecf5c7b016a6d00004598ce9a6000000200000000010000000000000005fba25be8116b07000030000000000000005b2e79035900002af1140000190dc8000010000000000000009047e000015acd716c5000002000000000000000b7b240000197438000012139500001000000000000000000000000000000000000000015fdc000011106000001000000000000000000000000000000000000000000000,
   unpackTri 131072 10 0 10 0x2bb01a2a4afc464ad555e15f8f80cbb1d3350c55efd0fdd63e4a8aead32eafc7e1c0b386228a33995baa7abe7e95ec901abae14e0a26fa5791657e3752eaa8231055bc84ce3de6ff77a5057dbd35ba81bb8fb99498dfb52a79ae99e5facabf1ddfd56979b730a75918900c143bc0dd7f766b20afc8),
  (unpackInts 524288 85795 81 0x29e265713c00010000000000000000000000000000000000000014e67298cc0000800000000000000000000000000000000000000a77597cb500004552e8a038800022b0a639bf800010000000000000000000000000000000000a23e9393f0000400000a9b514f0927e0a0000c0000000000000000000000013a9b000025876cba0100002299c0540acc1b0000032a90c51628000114f1c2a7f47c0c000018000000000000000000000000000257740c4b2000022a0f800004aaa4145d800004532d8b57380002285dc000040000000000000061b64000094e24217d000008ac63325fe0000451a94c408800022ab4c5c794000114d0f282189f4a400019561729724000080000000002ce060000686d7800012525600004b652800012bca6bfea4000119b320000200000000000000000004f82400008f01700002d4a8c0000800002f4f200004cba68000129f3e00004a34180001,
   unpackInts 1048576 361039 81 0x587a8584ae57a400e4e30000457d6d574e9589529cd75000045808923e510000257e5e580a29829e00003586083be75000020000000000000000000000000585185753e5762c58c5a1ce15000055781157141a7c030000357ef35836d97e8c00003585e257bb181e19000035735b992460000245215000015859f5807a9e2ed0000300000000000000057faa7daa20000257d0a57a050e07c00003595be9b9050000257f34ab25f0000293f850000156e948192a0000200000000000000000000575a7a8c230000200000577a69d94500002583b7581e81259f000037f635000010000000000000000000000000580d15804a58597258480000457baa126aa000029977b00001585d90000000002000000000000000579ad58a001cef50000300000000001592000001133b000001ace1f000017d74a0000100000000000000000000000000000059c221b2600000200000206a60000100000000000000000000000000000000000a2c4000001a9f6b00001000000000000000000000000028ddf000010000000000,
   unpackTri 131072 9 0 9 0xafc2910a2bf22739f61935730ded2a09efa69e57df539969e9720657fe22b1d758799b339fe15875f0152afc3d35e526d5ad3336549aa24df455f8b6ee8a9a5d7d226a0b30f39c31d6b015f90f96399fc66d37008ad629749be2b5e3c92afc5),
  (unpackInts 524288 14319 64 0xdf681d50d5eab0000600000000000000000000000000000000006546172bc0001000000706e0aebc000100000000000000000000000006ae60000000010000006de233a1400010380006ff000008000000000000000000023500398500004000000000033b8000020e24c14d70000200000000000000000000a3f80000419e482f2c163be0000c1d3103456000040d47999080000207930137140001000000000000000dd1c0000106f60000040000028eb1c42a0000814b58000109598000040000000002218000005d9e200001144ce00004000000000033b4000040c3780001,
   unpackInts 1048576 319091 64 0x4de684dbd384571000034da3b4de936b90a000034dba44d1d79861f000034dd932ff1200002000004de3405dfe00002000000000100000000004de2e4e09a4d6302ae6c00004000004dd704d4891ba42000034de124e0f57e10f000034e1036a4cb00002000000000000000000004dec2346950000269637000014d503197f9000024da35953f1000023538400001000004e0bd4ee212f8e00000300000000004e39d7354b000024d5f098271000020a0da000019f3de0000100000000000000000000000004f1072cb8e0000200000775ae0000100000000000000000000000000000035f530000190a4c00001000000000000000000002a8d5000010000000000,
   unpackTri 131072 8 0 8 0x57e43d8995f910db5b9d2abf0fa8b3b7ead4d8abf1f81831ef5db44efdd15f82fbf5db9fe002b77fd5c7e57dbe71cb834d88bcbd5fc716f6134afbca165492eaa9092c839ef36af3383b0afa7),
  (unpackInts 524288 76371 81 0x2506e4981400010000000000000000000000000000000000000012d010788e0000895fa12dc000004000000000000000000000000000000000253a24a846c8a9000030000000000000000000000000000000000000024e964b57e2d4c00003253ca53714000112abd241de00008988a1324b2b8fe0000c00000000000000000000000129052493a0000800001544a000024b4809215432ec000064ab14907c13a060000600000000000000000004a940c0240000226ab4000048e3c80001000004c808e796000022536e50fd8000100000000000000000001321622d12000089885c42ff000044ae88a1cb38241000064a964f9230000224be4532180001124a9279080000800000000000000528500000914e7000034f0d000008000000002500e5efd48000223e74000040000000002618c000061982800013353a00004ad798000169878000040000176a5000030d7a0000080000,
   unpackInts 1048576 321702 81 0x4f13920e8a000024e86e49fd2000020000000000000000000000000000000000000000000004e9ba4e86c09450000034e5824e77b4e5344e24701a44000054e8b8466c6000024e8b49d1f9000024e7e64e82b0730900003249c400001000004e7b44e71e4e9934d5ca72dae00005000004e7f14ee004ef790c1f7000044e82a4eed04a77c4ea4c99352000054eb1001474000024ef0514de9000024e2bf5fd3e0000299bcb00001626d5000010000000000000004eecf4e62f4d45f7274300004000004f2534e7de50d1d9716e000044e8a94ed8f0000000003507c04e50b071630000306b4e00001000000000000000000004eaef848bc000024f52d10823000025085450df59f74b0000306b46000014a1810000100000000004edc04e375754c00000300000000004f2d411247000024733d000014f7fcae6e300002a6de3000010000000000000000000000000000004dbe075cb500002000000f3fd00001000000000000000000000000000000000007b4db000010b1660000100000000000000000000000006ffbd000010000000000,
   unpackTri 131072 9 0 9 0xafc7c4a0abf1e62fda97d57e45ca026eb5442d57b8caea225f11d49ae9cabef3a651d292888f68e1ae362afb26a8d4295e2ea6f9f2a8c2d64395f77517d96e6f2b90ff56f282cab2688e55f913fa7a6f6467665a0b058153b66bd6a8a98afc8),
  (unpackInts 524288 247777 81 0x3c7d579066f7b7c0001800000000000000000000000000000000000003c3667cc0400009ea94bc2a90000400000000000000000000000000000000078d16f94940001000007972cf3850000100000000000000000000000000000e39d40000bc9317823800009e39d3dc0a00004f19f1e57700002000000000000000000000000f1ab000008000079374f16c000013c5df7c37800009e4433d8dc799acc80fc0002000000000000000000000000781c49ca7400013dba600002fa3ddf1688202000006f42e1fe130000279e68ef99c00010000000000000020c08000017c8ac00005f2af00001798d2f5bdc00013c7f878d7ae6d580001bbef78c72200009e45abc399000040000000003d5ce00002e61700000bd5b10000000009e65439411000050495800008000000000eea8c0000800003355c00004e845000017c72c0000400003d18300002e61b40000c066500002f28fc000080000,
   unpackInts 1048576 385740 81 0x5ea695e3dd00000000035e74d5e2a85ea1aa11c3000045dde304fe1000025e2795fd2c89757000035e26a5e3ac1de670000300000000000000000000000005e2665df5d2465b000035ea6206421000025e3f35e533bfd56000035e2d05e10b5e0dc5e24719855000055e2f396b2c000025e4d226eb7000025e5aa20dc4000020000000000000005e0ed5e0da5e18a1b265000045ea0d5d3e8a0ac2000035e373afedf00002121a6000015f46c86fe0000023103e00001000000000000000000005e2135f2b460209a75cb00004000005f0a19dace00002a82bc000015ef505f8181708a0000300000000000000000000000005ebc05f28cab117000035e645194e8000029cc9d000015e605bb94a000020000000000000005e08125a80000020000000000b7d560000118bed000010f807000011f8f0000010000000000000000000000000000005fb98a8c240000200000851c1000010000000000000000000000000000000000023f8100001a2511000010000000000000000000000000ab62e000010000000000,
   unpackTri 131072 9 0 9 0xafb65900abf0683a3675c57e333ed1aeeb417d57e3e5d15387743d0927eab0929ac12b637cd7bef0e2534afc3a9b9dafd22e0750909c8a328e55f8fa30db835498ba41f753939b65c798d5f8514db9c90e474e5da8b6d984d2c439acb76afc8),
  (unpackInts 262144 168045 100 0x29091a2fb6920a0000c0000000000000000000000000000000000000000a4f3a8f0ea05d80003a441e9683a5ef203b100010000000000000000000000000000000000002918ba3e9c00000000e906ba4f9a78160000e8e09a9b7400020000000000000000000000000000000284b9a3d1cf9410000e96d4a064aa73c7e94c0004a3d7a88630000a90b2a547a83d00000c0000000000000000000000000028d15a0a9800029f31c0001a3786810c0000a8f0bbc5ec0002a41ae9e15000080000000000000000000000a269e8bda4ffa400039fdbaa7ab0000aa193000069471a653c0002a419a9186c3e600003a3c1666b2000080000000000000000028ed0a94d40002a14329b4e000080000a40aeb3b10000a866aa59780002a43daa326b57cc0003a56c6c2100000800000000000009f15c00019902c0001bb74c0001945f40001a25a44c590000aa84f8cab80002a4caa90606b6a00003a971e16c900008000000002b22700006b7f700006809000006a707b9ea80002000029fe478ee40002638a00001a30d400019f100000100002a4ff00006646e00006c1b7000067d7400005abdb0000400001ba9c000100000ef4c000040000,
   unpackInts 1048576 227050 100 0x37778376b9378ec378b8367ce36cdb7be9100007376eb386f17d7ef000033771537b1b36d833bdb50375d000050000000000000000000000000000000000000000373473727c19bdc00003375083773d37a2035b22364f579c440000638b4080f150000236f8437aba3586a020e80000436fe7374948bc6f00003000000000000000000000000000000376cc377806bb4e0000337577377a236fe835e718605c0000537f863693a770c500003370ba3775738a4839e5c6825f000053733a88cec000023760a375e936c42768ac0000485e430000100000000000000000000372a71c3840000237a233540037ed07f49e000043781437a3d742b20000336d493ad4901336000033709284f5300002382133788077063000038bf1c00001000000000000000000003793972d69000020000036e346ed540000236c2c3705d375346dc7b000041ef8c000013328f0512d000020000000000000000000000000375d037bba37dfd87b22000043663d37b21799da000033823073306000023743037bce77804000033605075e360000200000000000000037b47378e3815f200003000000000038edd677b80000235f647efdb000027b286000017d11d00001000000000100000000000000000000000000000038d7c895ac000020000072e050000171d54000010000000000000000000000000000000000075344000017acd8000018950000001000000000000000000000000085990000010000000000,
   unpackTri 131072 10 0 10 0x2bf1e7608ad3c7e5a6df215f6f6658a0b7decc95f84eaaf91c9c28fb768cafc1b9465dca6a0232b61af84abe3aa99eeb98c35dd6eda432b00f957bb4d72edf9efaa4b9bd5145a87f7826f56e9d8342c99552318761dcfc6b7bf24587c622beea7feef8d0855cd40b374e94e3d8c294322a82e2afc8),
  (unpackInts 1048576 223999 64 0x371d735f46000020000000000000000000000000000000000036bbd368bf35da78c9850000436b1b3676a000020000000000000000000000000000003628044aa50000236bfa320f800002368f1369370000200000000000000000000000000000036b0d62e670000236ce53753a00002000000000000000000000000069fc7000010000036b7114dcb000020000000000000000000000000374d5000011d7180000136cc53608a2693300003000000000036c9b3658c4305600003000000000000000373570197600002000003cda4000013583da186700002446ed000010000000000000000000100000000009de680000134f04000012fa74000013748a0000100000,
   unpackInts 1048576 301057 64 0x499cf48ec78ec6700003498164911c1f99f00003496d849b4149e9e48c27000000000500000000000000000000000000000048f4f49a2a7068200003495b13e844000024946e4aead489660762e00004498ef4a5184a6d6935d4000044968c599d5000020000000000000000000000000000004a07d4942601b41000034952a496ea95a9f00003000000000000000000000000049bf098ac20000248c5b1e0bc00002498b2572700000200000601040000100000000000000000000490476d3e9000020000052e540000149fed942a60000200000000000000000000000006a75d000012179d00001488130892c000020000000000000000000000000000009392b000013ed4f00001016200000194071000010000000000000000000000000,
   unpackTri 131072 8 0 8 0x57e0916815f8f94ced137abf1e476790bdea5e2bf22dbad456cd7a141d655f911e0d868548d3b2db7aae0556552a56dfb516aae6b297ab755ecafc8b782ca94e3d7c77ace8e0e7a8a41e4afc8),
  (unpackInts 524288 197751 81 0x60f90c01000001000000000000000000000000000000000000003057f6325a00009824bb05c4618540000c000000000000000000000000000000000c10d982dc2cc3300006c2061834c8a07000006c2c117f2431c6c0000600000000000000000000000000003066a5e4be000097d1db43bf00004c1f957d26000020000000000000000000000000000186dfaf66a00004c1d7190228000260644bd2a64bbd000036109ab11b800010000000000000000000000005fd7aa872000012efb09a75c00009941a0000100000c53940000ad80500002000000000000005e42400005ff6c8000100000c3a457364000025f3f2b928c00010000060d60c5ea400010000000000c487000008000060910c1bd4000130495000000000979d08000162cccc8dc800013071800002bb43800008000089032000057e978000100000b92900000af43a0000240e140000a961000002bc6f0000080000,
   unpackInts 1048576 362007 81 0x586135876a583a4a1e0b0000458917585f6110700000300000000000000000000000000000000000000005868e581f1570bc04a56000045886c2be7500002586ca58f045759b94002000045836457d4a57cd9594901887b0000500000000000000000000000000000058a64585f45893105d670000458591586c7a6a6000003583185853e960440000300000000000000058718b4b1b00002000000000000000000000000058571102bc00002581465891d1900c000035866b1d701000025928557e6d1837e000030000000000585f158b85082ec0000300000583ca57d5307ccc000035836324d330000258705581e5a7a2e000031b5470000157c0e954c200002000000000057fda0cca40000200000000005871f9088100002110780000157058a906100002a6bd60000100000bc7ae000010000000000000000000058dfd00000000020000018bca00001582ae0db6a00002330de00001000000000000000000000000004af2000018691e000019499f000011e938000010000000000000000f2f2000010000000000,
   unpackTri 131072 9 0 9 0xafc791d7abf165b04befd57d92f5df26ccf57857e453726c042f73280bb2bf22b3c73396ac0cc6609ffdcaf8785c0f32e518d729c3bec0db5bd5f774fff8f07e9c62097f06e196e1b53255f6b816faef459d0ac58d5a956ef448e81de52afc8),
  (unpackInts 524288 237907 64 0xe757921fd8000274244e34c8000100000000000000000000000000000e8159d09d0000200000e85fddabe0000200000000000000000000000000001cfffb73a400004e8a183dfb00002743fae768daf1300003000000000000000000000000e72749dca000020000000001d1383a683000040000000000000015d3200005d0e0125a40000400001d127f465e000049a2c80000800000000000001ac7d00001000002d8fc0000ba0d47796600009cfd2b649900004f2adc0000b921b000020000000000000177186000079f4480001703b600005dd228000171ef000004000000000,
   unpackInts 1048576 271912 64 0x4263842c5c8f188000034296a8730d000024263a426d742aa180bae00004000000000000000000000000000000425ff1a4b800002425be4243807a970000343c9d7f3b50000242a384269d8106d00003425b842bd185fa50000300000000000000000000430218213000002422a98ca880000242c578b78e00002427aa3016b0000200000000000000000000000004234d04f1e00002833710000142aca911cd000028af4f0000141e2d81f670000200000000000000000000426081960600002000008dc4f000017db40000010000000000000000000000000000007cb8b0000128c24000010000000000000000ba100000118f2800001000000000000001000007d2a10000180c33000010000000000000000000000000,
   unpackTri 131072 8 0 8 0x57e44112d5f75399dd00aabeeaaac3637c7e65abccea0932b258ffdd64355f8d188a9038c96d1b72f912257e46fa3e7e11825784c6dc8233886afc0b31a58dddcf5b280b8d3a594c688aeafc8),
  (unpackInts 524288 135130 64 0x830e10e7a935e2000060000000000000000000000000000000004207a84769105c539aa00008847e50107b0cfd00006000000000000000000000000000020cfd5ea7e0000907faa04a041c680000d0b76a20fc42aca0000c0000000000000000000000020d7c3ff1600008000000000000000000000000000000000834910632800024232c7e5f00001208d200000000080000209d8426fab92780001800000000000000000000000000008d92b53228000200000848a505ad800020000000000eb0b000011ae7400005b3a40000100001044300000a172e3a8b40000905538000100000000000000208c90000272a2c0000800000000000001102d80001,
   unpackInts 1048576 332228 64 0x51268516b8517d34fb67a5f600000550f855102750ea34f327941bd00005000000000000000000000000000000000005150250f424e4789e8b10000451b0f2828000002513cb5079a50b9d90ac20000450bc5a74c70000200000000000000000000000005143f5efde0000251f21504c6a3ffd00003505ba50d6000d9100003509614f1cc983df00003000009d2fc00001000000000000000510847f6bb00002513a47515f000024fe5c00000000025112b0e0cf000024f4589186d00002000000000000000000007b552000014e6e1a26a400002000002885b0000100000000000000000000000005cfbb000010692700001a043d00001942550000100000000000000000000000009091c0000103fc10000100000000000000000000000000000000000,
   unpackTri 131072 8 0 8 0x54d6a53214f1b3acd87ff2beee2e239dc7e737abf229955504767f3639e553f59ec470aa40689f3379a5557e3c1c1269fb1fb77e8fb68c39f56afc788eaf5303a97d40c6ea6047ac6a194afbf),
  (unpackInts 262144 23848 64 0x631b144f00002167c064b6000080000000000000000000000000005d48ab1300002169dc69b3279a80003155d85ddc00008000000000000000000000017ccc000000008000017ae07d4f00008000000000000000000000016c246a56000085e7ccaf3c000200002d9b3000045e840ecd8000200000000000000000022084000118a30bdb1000083eb4000040000183f8000100000000090700000116a5c4e6e00008000014f50ff1b0000800000cfbc00010e2680001000013daf0000400000f5b00001239540001000011e6900004000017a0c0001,
   unpackInts 1048576 298647 64 0x48e7714b07000024999a8023b000020000000000000000000000000000000000048e0649ecb91c75000034862a483e0498fb03a24000040000048f2a48c70222e500003000000000000000000000000048cc0489f895f4a000034894a6ec430000249d0049049078350000300000000006974d0000100000000000000048e2784aa2000024969899cc4000024958b5dd9d0000248ee642d0c0000249410962ea000020000000000000000000080664000011da970000148e79342260000248be21b36a0000200000000000000000000000004287a0000188803000015e9bc0000190aca000014a238000000000200000000000000000000000003275300001041a700001173c500001000000000000000960d90000100000,
   unpackTri 131072 8 0 8 0x57e45ed715f8b440f93152bf1b61dd3771890e2bf22222792a4d2e54af915f459051d1add1d81fc796fdc57e3e9d1257f12680e18165dd3a664af9cdee34e66f0785d338e34d52de22382afc7)]
private def T : List Transfer := unpackT (2 ^ 38) 137743224237 152 0x7543b7642a5ac89d3045d50edd8ca66004c04d96541b66209913c2db755d88ae1952145b8e9c3d6520b66428506ab1798154c25d9461f8cbd2a188743876227640c8d0901d4465d8c5cf469e7b6886338752177098d2bd75dd0219481db77a3e2d076308551077219386095118e61e559c2ad2cb9c5563a869469a177e63d1d946a6591a88c3075237531a98446a09fff86b94d8699a49a79f9dbdef7761a84926a2e10973f0cd4699209a8e4a485346675a98626a00bb02935d046e5d498f4563f1f76573a884269bbe4a2b5dcc46a5909a6957a526a6371a862269aac7982de21ca20e45a3eccebeaa224076381664d8097bc1d20621c45a44aeaf40e416097790674de3c904151c9e20c1968c4648d7738085270796609ff405ce02218419d10a4b133768567785549670d134d91c6620c962ebe67c356473788415b05a45f24185c1e18456c7ecddc013140975806afc99fafdcc5025ce015616186fbd556065370540296cb0358dc6d8dc2576efa93596371b872059d0286a7a5d901e218d329e08fa9d33726546245ab182272e108625cc5a80637c14d84218864245fc2fe44e24c85a148919708598c85361533714c9cf0cdfa94dc5911851b21f1b3a77400a865148692faac7e144621d051d35082a1f951168421468460d906d09425de012b391200fe4372544623be0cf2da720c82258c1a26f68330583208763236dbd6421410d858cd84dd2d87cbba94106832044fd8320baa50419cc84e7ac2a46138510475113ab8d6457e511c155180f25d4a638b7300b765033d118575919a115da109ed458354e4251a6582568c5ef81c109469d208a0ecd08bbf5472655722745858269d5189511889d5a1643f82250a6481293420dc46cc501d92056e0b63e5873140773812bd4fd14155118550d84a02f76263854729885129d44c1529d0dc190d81136475df734370653702924a8f354d51c115580acec1766b35270b658283464e9ba5d49c2e1880a4b4f5ad406480887002713f9f611595cd1d58cb17f3d2c7865734879510f2ec30ca9550ce19d05197baff0075644889314f9014645950cd9da0c64b93d999055434857314c0a2a13b991cc9de48576113cb9a5433275821649fe60aad114d611c865d7509c9142508726028e4a4618c909421da445f7b8f6ff54120b6270480694761790482e0e4453ca01ba673250632502841e83fdb4c941996045fe1f55ff852404338115747ff405d08c154900fd3e54aa7b4230542811565490b0654901511c464087e3c984230632504943577435508c194dc45b26daddc63250342302941d889fc0c940d89c451be5122ad5462b993118e3d79e5ad8542e60446461363f7f5241872614beafbd6645490621a4053ad1421412140a62712847db3226085029d2405a5cfb860a425135231293fd0c12090944d520044b7617f1f523164251496bb663d3148c598e00595aa21b2d32415228019052c650d148c5148c4fa068275f652314657010000000000c9058cdc0679a06a39c425153241291ff8001f50945509c05b4a45609f22108817019ad604088088409058058b57f434e62519995016f68432abc88418c540673b7f185522105214018fc1ca3b888841184c052c9e5d14622103512014810a0e67dd58d599d4198bfaef4965746668407422f7f7e0cc865d61016380f97e53342a748306396df81eccd0adce081a69536d184453143520615bebcd3d9508554c818605fc6176432154220613c053cc488c5dca041732006d6f54338857109520f412890d484cd441854ae1dab6652142510615a683a90cd084c9041841e4812d5564154310617c3a10f1518c51084184c259cb4632215321060f4b698cd4d8850c4418498c9e183140861706a3df414728c502186002539dc5ade51308617059c06468dd544c2195c023120d0ca251305556006bfff3e698c500d0540926487764f3140332600642f49e1d905418c50117c9bc22fe41506416007e8eb1e695d58e1dd40282aba8d37536278820058868f163991ce14985e6ffd38e9764738871007dd43a966985c21d800270dba5b5b
private def L : List (List (Nat × List Nat)) := [
  unpackLow 16384 60 5102 0 15 0xbf611a5304542e30f8fc23e6d051417733335d4c8d4070e6a42a2e153ee97ae3d88fb2c794d8a3600de64148ff840c8e5942a389530c8654224cab1342cc993888cc13ff102544bd0a8c27cf00c3489c83690d162db90493618ebf406d0a8e850ae63628e2e3cd509135dd03b42f51f942a3e583454be033c8de73e50d283804e1542a3ea428fcf7a3ca514544410c243fd0a8f954f0d3eccf483e5511c3b650a8ffdcfe441fd16e443501c42a3ecc365d2c23760fab42a3e313b7cfc143b50a8f74508247550a8fc7118f42a3dbd42a2721,
  unpackLow 16384 60 5102 15 14 0x25bb47d551e3cf54a54db0c7e679d1da210d62d39e59cf431d2db50c8feb630d1c546a94285b6f4a4388526638b4d4d424d58ea5991cd4740f084fd0b8d41ecb793b79186337d1cc38e90d43cfac2429d085830b0eda419cda941a90d03ff8f633e615b4ac6969a609d50554c0f001dc4dc43a5910a3da11e556f5be74585b6c4006e343a1504244110875150ec951a500d3e1a3173568add405d15f3ce10923d197343b4515f53d91ca4da5268ddf0c183f4ca8a40051892f250a242ad161478252b55b964a2c4d0405198cca493106a51394405a3d7af742134fc768c3c34490ab3bc507244851c43f54dceaa1d06f5c9d0033d850564724e31370d0b1571b0f539488ad215cc823744dc54720e774ba51d23ebd649b964f867e6103942c13112a891161450ea30000c191e688513208e613a04ebf39d0fb635d50af3fba79653cd2cd44990d55e710e650dd12d51395d3483967b4931268df28e1130555c1388cf1d52725ae4ee93fc34ed6e9458a77e57954204c24fd054815b9547d247d624f683fb4f4643f91ddb99d27449791464a655735bd966949f957443dd01f50357e3502f61240bd08c42e92d2cd353f448191f8384d244496d921501d53c42112de3f8d6654ac2e1440d51254056f0152f92fc60c8dbe52d15544a1d3a1553b29c3f1cf0d4dfcf854520ef53872f195214f8843d90b75288f7d43dd3ac411d20456792c0464b21a3f80eb689c945658a930f44793e0524d34f53c13064d292e853513f44d65fb6,
  unpackLow 16384 60 5102 29 13 0x92d105d2e511863850f6614f0db86720ee0587ce2047c0b1c3cd54274b852f74f28fd92b8536b50e625d392d3fe36b17732f50bc462151db4dd93404b7d23535a17d6a900fb447fd1768be0fec5750e1a54c52ae4f0904f29d12dd4b1d1e04c70e5b50c5bea35f8cfc4f19288289d16341e90de46493624c5520551f5700d198e803bfd132453924137cd13c40790f74509f923e290bf607139e4cc94d43a7d3433e5d2d65c0d07b525d3b148f14dc91051c26efccae3b8567b3ced06a231cc360284c0d24a893a3160eb936f50ff59f8a7a3224b3d46e24184cc07ff51d19e840f0cd044011b934490726c84cd8400cd3958214dd51fcedb513d5d557352756288ff585e110d445d1dd56e6efa357102e3270fb33fd903643f14bb83e516c4d2d32d56b920d4f855254efd0f43c7900036094025a856634facfb7525d32c55bd3fa52010bc936d2424ad120f4b9b61a360505842ad0f943cd0c0410d07c8cf9aa95fd503a5a1906841acc6467510e265593ab46f0fb6973cf7f8b8cfb6378908a2a3507b31449821e8c7802f14d5d4ddcf624794f2a51493ab44e522f589a7964d95342499d04a5b7994e423197e88e95005f31cea5cb515339c12ef3fa1698463d26a4d2d5b55bb98254a732c42c8cda83f3d0c53c51609454d193414a30243ba1905028e6e587d7565e0cd175251908623d283643982a6624f6b48851dd58e13184c797c354f1ab85a155764b312825eeb57e4e1913752d8f4297951f153e51ca4b7936e496121b4c7127342a93a34ce518d51ca7c35c7106f32454e844bd2605cb92824c4911b50ed2d74f61677d2cd12c4924f8c9638c716bb15a0535965e36956fc3abd62b3a9117c64695653d6e3c85c3119d62c0e4a4ae172a4b553c6519f1b6398ccf82eb120f3e80ff15ad65764fa52df6dbd58457ecf2e59792a0360d99d560d26e4f68ecb47dd3293b9972d46b95ca521d4985455ac9e16528e400930746211684a468a038d105b50fd2e84d3975644916d345edb056ec53fb48c5782470246f510d31d5508e32483d1d43fe143cd0e4ecb3b34ee843950fb81c91a14c4d30c4ae51613d3d38b57e55aa508d41741dd3966dd531754395674ff51cf4a452234ac12ba51dd28d53b934058cdc89,
  unpackLow 16384 60 5102 42 12 0x5b111e64dd53764a3d1ec4df11dc3ac4e504aed20e559154c571931f56195d84e7937562ad8ff48ad56a59ad2ae38c962253c13987384d87516112640091ce4e015352aa8e8d5e172c130984952330d2d30acc7a416d2b63f3924c43f585d5aad2773b815bb478d2403aecee243ed1b12d456d05581706506580a5f3d3bb41d157559b59ae492d9a337f147a3b81b6c4370cb133213b24a2120152dd5da5d1d3f54a196924a00e89d584c53321cd6c387d01139450233c8d25b43a573945310b154dce3c3559345463d16042c164c4ab91ae39bd701507609a42d178e71513a72efd6e545e57c76bed28b6ea93715910d153aa92c53c3146132b52dd57313985439a6748174ce472cb2d48d920141590a74a450d344bdbe146c8e5350997aa55fd3e555191273f514d03b4502e51b91902650d315c4d3755d40cf25dc54557845c8f6b795c84ad8ac9392cfaa404d3ba2f3925e43d8dfd47aae3038a46641758db5446d03e49d4f3e3fd514738f962f62913f24d79736459943254451b6550110a665570244bd7e3590979744197743cf12d15595328448d5fb6978ef747cd3e5567ce02516111963fd290451daaf47394b74e69143585d4fddcb0bc83a7ce5f3b51162402d0d56c7531b495194d4dd50c351258f043c16fc4b491c54835128595533354c5b5e4379103822921d5798f2b4c75509365201f4064ba2546d139616d4293e755813e31a6949813a53e615a3d6950953a38dcf37a0eb25a85c094e7134b47e94fa62c548048f974b48890384dd13ce850934351510f6351125661758e23f552174309898303d52f558a3ef3764f2049695943b791fe3b8d28a542934b44c92ea490962fcea4e572d6911a3ba9f8549b91185e4945731e903755717db39c503360bcc99562cfc53894fbe454d69b582d6123a5580e89a9644592158e51b568151f94455c4542c5d0938a5bbd8d3454136750194565000f7a48611b7cbb91f8697dcb332452a64828ef33f6506041f1709614d3ae499cfff505da2155556af5c30c6d3c7511d611d0755e595c04e4d41946f93b25a618de483114555092fe3e591c1443d02a3bc533d4e9388a411ce1286d8d0b576d2a7537562b61d196b319d6d261b113f4f98f8f440914d33653f64698e4b449986955091cb4bd158c454cf1f7680f3d435950b3564d8e4b6126f362d486591137046f94a7cc210de2a39dfb3e790364260f1c4444e5448914412828f8b406cc7c4fdce684dcd23f4d9918b5bf99c0411539a3d816e857a54494ac8ff845dd5d834855a04be11814a2d36a4a754184578fc4440f62e4e0dbdf42ad74450dd29e66015704abd4c944e90bc48653cd430151349c12a95bbd6ca4b1d6064cb120a45f965f4e4d5a659a97cd4a9533d478952555dd43f4cd12ef469d5e14d6949c4f2df21,
  unpackLow 16384 60 5102 54 11 0x11fb57e93c4432146746a1361519169656d1364568159a64a9434628d1c04df536e34c14cc56411dc3f19adc55c187e4b9d5614f653ee578d695847952d69e11e0505d3734a0d27b43d527851e91af41e10d951c57194d1777e36a8dc131ed2583ae0dc23e0cf6b509d305547187e48713f047b50ec4cad3d761b52845705480464577852a113a48e529b58b552b3ff53064cb53f341d988b73e91ec333d537596942358f95c95d715aa51051eb497d69d37254fd4d795fc56854db5289987410f50d2e14b454044f193d5d08b463507d3b097214b1904655694c348191c169893e25f6d5112d0538b44511cb58f58924580f6849f12424415855413d31d4f456c140d13475a117c06f21e0b4ba14f86345f5f26f96fe458d24d3f80cb54fc10bb3d25435afc0f182f3883a2fb512b2d3cfb137812d43a98c6b5c351954c2d5564eb52a14fc163f4e65634413125356615e8529516d5094f975454ded6bdd20c538163453e56e84fd14436050ed5346d3d0402d3b33c4139e45653ed51390844e8527050813e34a355cc47762ed4af13e73e891f4d43cc294098d414080f7846e8ee538a1758485534c64a550f58c4f784e81323466577962bd0564af539649497b7530d4d050cd0fb5568e9f3af928f567930653a9bac4f4ce845f9d64b4c0914640bd28f36e1b8b42b8f275ce5400574cf5954014363b611f045bd5604f2d489d1f4f67386cf3340f0deb573942f4d850c94bf52e54c4d4ab4d1d61a5a91357485d28f5d052ab51dd5b755914435b5150f5a515295c150864e28ff14b8d56f5f792eb456562166c984447d93ac690137157b126f3f910476739347b9318e6468983f36a4f0942691d546b2eda3ced3393cc10153c8d6cd3cd90df50f1361711ce5e40610515acd607410d48754d0d3f50958876f7112847318f45b6549d32fd63c6eb11d34ab112361a12bf4118e1b48b0e253dad14c4945593430a8834220e0b3a895e74cc52fb8a2d0a950d100a49110b23dd1333a6c522b490cd7f56b5696540d59a57694ed42396d154ccffe4a512b24fc59b15170fcf57056e2630996b671543f52fd467433920e4b054f84aed7333b70dda3da917c5af5095527d70e5648fab501d92544ed39348a51ea364d28c5d094084ae93c05d1940e5d8f7cc521913953312e64d612894db54764f5d5c5554137457154805b490194df98b459117ae4ad928d565d92869591d32a5d34069e92644a9583738dce6846c59404900d0f4af913b479923f7f7d14f448925642d527d49cd4f444f54294d9930c4a3548fd09d2ef3ce58813af172159fcf113b28fa1620d6064f0d004448d44745f8ef13b18eb44a4551d4e2d273353153d4144dd14a612774a7191258e942160c5d8a5685a0e3dd92e43f1d47748054905f754603e2582f546d0795211441570d2b04b7d396527f61654d57be52814fe4e7d5fb4a712b44c3d25267dd037443d9ae49e1078551d0d25ab152c52d16074cc91b44bbd3064540e9f4005392489940f44e54804d012675c7d36a4a313d264d143f53b149047194684d752a64f194444e7d329515137d4ed1d5d,
  unpackLow 16384 60 5102 65 10 0x568958a55a54d152017644d613c445094b26050e0b3e4cbe348a1530576cbf15bf95c4650573747ed99f56615104ad954a53e538158754cf36011c959991b0332d4c841491ed51454725c8cda74cc970069058a04f1377d3770c7430b12743da4c0240252ef4a894c94c1543c43652d9404975c3e8556c54d52014a9d5f257e132d4a2553d475933f4a4518337a95c85a5539336413c9411d2d8579d0c54e29243506d8374b6154372dcfd056f52d631dd3fe457d0e7447517c39af690373898f24e4c6f347cd6d3c30fd94620e3f419932744f91f14ca519a4ac95f64da53ef52293a4491165055994c744a95ca54b13ca42697483e917645a2d2fd4f3536169c8d6e56c51f15168dbf4bd4d3f3498ce94ab546743e92a753b53015e319764c850ad8fed3b35ea92ff533396c28fd16a35e12013c68e023e252125c7153c4f1955760e12c155b517648495b857dd2fc40a12b84629276624531d65716b44d056ec60458e9625d55d4ecd0884c713a04db9ef452f5c9249018f04dfa5724dda13c41290a548e8c674dd477d21304023440b5c2a2938943ccb3036d122145e4f81404d86f4a2d4af4c812a547b55854a912f4535531c49b550a56f11da44453173f1d5384bf94de4f194d837957745d1198056293c54ef962c59913163ed91e0421946b4d5d72956298c95ba54b1414d4c2572697b3cf8ede5a74da039912db4024fd6c0d4b8e399ce423ff8d3e51913155dc172c4c712e9551507e46553e451658f25df971a5015121554916353014576da57b93205024465993c49ed7844fcd36d4bd99748f20fbc4ec111a3d14ed04abcb43782d0113cb903f54ad25445ed3bc418934d4d8d5af4ed124f4acb5513e9912042411fa48015885df94f245a53664028c525858f505c390e760e954758f9488529d3256720fb566c4f20457d35f4cf13fa54e1e25289577c5249329381d8b070e50da51411e05da50de4df93cf81c5a455e194b4489954d3fd91994609646bf00e8a41a10624bed0704cc917c555547f5ca960e54c925d5469561536563f5d151b6457180a60b9b3b3988d495d4532638ed4e055fd02d55853a447a0e193fa945f3e597f34174a704b9cee45b28e4e571d58f4b911194531a124c2d3925160f8c3f58fe85010e2d4c612714dad29f3d4f3a644b4f2b4ac52dc54315015328fa956d92f942597ab60bd64856818445de93d26a719de23b52fe56fd1fd5b2584b4d4136135a52d247a9672517538e5cf8e705cb9c0f81b4e825594efd432d6465ba8ef7458d1b75a80f594d5d4a84e152294d4137f50fd2a74fb10ebd1b8f8551e9286494d3234e6134254717865ba132f47553534d315da52e4e955109a194ae13f9617cd83477d10060a918a43352625ebd3574a10f804e1925651d12c5407151251b5698448d41b47f977f58d53bf522d4b550d148153292244ffd2234d114d14ee14f25009ad4,
  unpackLow 16384 60 5102 75 9 0x57352204ba95c5502943947cd3db55652f055416c34f80ed952352286ab173969a981a23416da587d8a658815b144d594e5ce95435e65b8d5b658a8537504a364ea4559ce4164a30bbc5dc107a4a648fd2d18a5b3c14b2530f10d33e510e03c294ad4ac910a5e4948547651615ba12fe4b993c53d894d1605161f37612c05c1d70d4a2d77e5884fcc549d19e3a8533c5ee927a359918155893a361bcf974a1900546b4b8f4ef4f2152958935750bd857c4e61517d8e44d114f06d7d2135ad1183483355f375cf6c466111644d917241b143250b92b65725556520552854a524c4cad3594b8557550f10cc4efd6d65d2149e53d954767ed44852b137f4565258556581f5bad8f0548d7be4a254d46ae54104acebaa6bbe23230fcffb515cc5a440c52f43004c7233cc083a80e7a3f74dbb3f354d8321528d3a4563b50895105d590f352494435f852744a7512754390ef48e1280379995b47489bf5a1d6c35821b51549989e55749293db93ca5ec1011563920336553f54fb951330e1195459d14947215754a49dfb5f352d85a3d32044732592e60bc3403ce374dd0e524040ef3474d46e53b9598479d46553b8f58564d07e4a90cd4564575c575d72b32e8d325df534953457e447e92f249091335b8566b3b51580483572e4a4d70a4cfd26c4828c2043b4e405d851cb763ce1d410156a5c794454e3964463fd5cd4e2d1bd40752ba4e3774d44c502445c912b53152185be55f753053f649ed76b596946d4c44f2847d175e458cd0a4e693646de5b76346981b476520a498d9eb7f0568143f161a4a08fff3bc120d5431afc56ad0783df90e045be91a2a20e6f32692f4440cab85e611e6461519357acfcf47a92faa3dd15647a14964d6955c4e011b54add228477d4d4530d8c841c8fd8645952d553d59549116824779724564542a4c4d4552cc52004fa118a63b5726427a22a47ee39c54997ef3db93713af8b68291160049992d156e550e76a110465f536b49f13024c5f05c45151b43f792183bc50d84fc96d943a925d52bd46b5509230432937e4d5955146952e351413a74f6140e3978b3662d12bc561520d55bd2b058051c74ead0c83344eb06b8d79260c556c5df10e05be4ef04cc5316555cb93476d3737048ea153ad50548a919b583d327519113c4619366e1b51044d55553465538e4ec56bd54fd77e4d4d5ea4f9534649292f260290bd436d7a642154045c8117f470d25f48e16be3f58e1d505115452451f53439623458149244f910b50c55e462e534154354595d6128443893714d6d2304f854684b2527e48951f1535127a4dd993f,
  unpackLow 16384 60 5102 84 8 0x4db93635da55195581275490525c5d1d5bc40e4fe85a1950c61f56255ca10fc53b4e1c4e816f95b48c184bc9a3446ad1e36aed7ce528119158e0cd26b05161449575f4ac50d75d892204d2d11073b52577f4524469511fd46b75f62df10143968e564dd113e394124058ad13e40c566c56e1234520d6df49b509c48154fb4ce8e743cf103b60314b4523d9bc49bd32e59d98255c6958a4e452a3570cd7d6085a1e4c296fa49e122b4b166aa3879c8e2524cd069f88e34fe468d2ec82ac3b108dd2638f0b3648e8148bd4a63db8e6c45650e54b4d4834ac12084c612365fd50da584120749bd42a54a56e7454d6063d593f54221ba945b13293a0957e5128fc348f14f861d968d567115538d159d7dfd2ff1c44d2b41909d44cc4bde57154b240c0f044391242587b31423c0cc12b9515547f8e874f911c63e011b4471d1c260c14ac47897574c4508e4b8d07054ed84b560cf115a9d75f4e2d4d66d7d2cd3fb8cea4ff54401d5883c455163c4a5d61358c10d24e55c055461735644d9db40e521c54f98784ac138d5070f8b4e355444d090a3cb94dbd3524dc934994ed3310fae42e0fb849593865d514624db1405435561c5d7921f5a9918643054095a54fed4c7cfb5655537651e8f3855f54645045730584cf2b4d153084d018863ec16c14e152745114eee34bd49952c647d53ed13f34a975a49a8e7d4b991cb51813b549191e547853b1d308e324aa10e9552547c4c095384ea109355f517946551965e455f7578574b45dd83f46f9449404135d5db5304598d2f14e19165497596e2e319003f71052438d0c73ac10f93d6cf4d3e7d7106094def85e139f2e2554f3d8d55f8cc912748e545ec33cde632b0ec33f18eeb3bd933a4f6131456a53c952ad5cc4c70f323fc5381447dab94a54f7a40f5522593934c5e2133443e1a622b054664e415794f8128960197253fd4bf063913e341413675a4d22745892674db95a84fcd6a53b7e61031190d35218e5a48b13964655424c6f8f513eb8fe8442da3850c94ee49392844e6d2a548697ba56e55ed541158f56711dc5c752634ec9a4145153c959f0f2159555ca66b50ee46d167c4ad922451e52a04cdd25848714c23fcd3b153a930e48bd6c7463963061098884e4153148d92b84c3d363498114946294164b1d4904e21b67,
  unpackLow 16384 60 5102 92 7 0x4ee916443b158547f15de49316bc557165347c54903f812c64f1d8cc3d98cf435e19bf38c4f686d093ca2960af95dc4f8557587ab4b0533a77655174f253425548fec49014d94f68fd634dd4025784ef957532053f3485f3368c7c4828c053f58f82420cec13b894d14dbd62d554926b4c4d62d4cbd6274ef956e56d92c752112284dc18144ee520e4c954aa65694454705846445d17c4251878708179e47fdf3d4f751fb444d768471538075993db3a318cb356122a55ddabf4ffd3f8568d34e4a2d1bc54ef95838b0f50456521434f91be4af912c404944d4ab97764c11b1d520516f56f16e948c55644d5945a4a8158d5dad3804ea93285eed4174a3d6fd58e118e460d8e84c0cd645ff54f9579d61246b58e0434e1174fc94f0423e54e4ffe16259c93c64cdd1fb51b521e50215bde01903a4160f4a40ed4dc593537b51094c9560d0a25ebd031509525b4b794615d1d3d223ecbe462dd41b5e2190154297b449794366cc58e5673da194be565d48c1c383960e773c0142a5f44af15148cd96218fb642b5378485d6af588162d37f13fe49d8f744d8917a490f33a3ed8eb23fb5659567d4586e3168c61f107b5ce90f836edc8e4f5529e4ddd4265669e46572cd4b37056fc5ec9c625e791664f9d428396d2de68b101f5fdd3772eb8f3a47b8e5d57e0d4f5ea173f5e711a44eee1614e4d0a650c4cc242890fc5a40da0482d0644b551c24a52fee49290a953a529f4cf55365cc527650298185b4d6383e31190336d2954ed956e48d902b52cd57639555885e85979587973e446d7cc4ec121e5c797e060713a04494e775620f0f4115210662125859b204d4240dc8533cf0b40bcfa94851370507d3a0506129852178384fb4e1d4d8538550913584d8d33f46d967d61812564f692c1511970c5ca8fc84f29797417d0a3473d0014801037576537d3fa92e155a567f54c909446c131d571d3e336391c961b92f74fe113648ed20d3d215b253fd3d3592d572456520547e920c48e53494bed5aa4d2d94d,
  unpackLow 16384 60 5102 99 6 0x4d414b83fe52364a7546b45a53c44e390fc4aa942845bcdb458f117958315364c953af533149f61817536b8d3335e40bad602d3bb50a54a3640d67853b54954306b554faa2e114b9377892123051d0b383ab0d9533e4d6936fcfb7422d24944b5b3e5020f714a4d14a49e15735ea526f4d0952e52d8f585e113184d38fd6634991c44c148d5ad985c51d530d55018783ef8afa6c5d5d53e593c4520116963459a2660131967d96dc5a450d159ad49f9c5d3c64f617db6f7161743d525f4b7d35843391414b4523e4e8afdf3d28f153d4119c45553ba5ef94984c9547d453cf94573121f57653975cc91f34df56cc59c8fa27f610e74af986053d8eda483d91f5d6136750e50b5569cc624335ad4646d7605c8cfb544416f350567d735213013fdd2d24108e90695d2fc450928f4df5395393533cc0990644d452ef58896655b994174f594df4598f7544d93cc56e510958452a848752b0509134a523cef856553ae39694344d350df5e51f143ce56235ee15aa3a7114d484502343e569f595d59c5e8902c804d4674b5983f401d9124d315f15b39a43d674e204cece6d48292994a798424eed6154b653ae52c55e25c9529648cd3114bf13b654d141e4ca94d94c7d5ff2cb90e652907ae4658dca46f86fc5170f0759f5084408166b4b6d62576ad50f41a4f465b80ea55079572537936338dceb15e08edd5a44f7243890494e350e45a311613c3938fd3211ad4de134f3fc11f64f09451523192e4ed144854d95434e1535351b12ea538d648548108e41892af550d3f639a153d4ae11fb4dad75b6630de642254ba39c14da446d1334e993fa4ea125c490928d6a6d5493d0145b4aad4b648ed56448993b548094c8473d3ea58955c5,
  unpackLow 16384 60 5102 105 5 0x51152135d354b0505128758653ae47b926058896254f1cfa955a16724ce125d709598c4d356f53ad56b4561d258509d81f39bce8955111705b911ad6238fab3d4153c38f91cc3b812db62d8f6952749f06425b815d1750d3dc913c40a13de7674f9c465d3084839423535140744f92bf57f53c9603d3fa4c694ed4a3cd2250dd3ed3c9529d64554f066bd17c4b0193c5554ff9452d3fe8b6d61d46751f75da8c8044198505b290ec4d1d2814625554473a4ac3cdd33838dd44e3fe8ed25fa117b498d2c94d0932a3eb954ebf9d1e24a412d94b7942951f12a446157634dd152961b92c3540522356c580a5a1d6d83c3981e6d850d951154c54db0bc84ded5c04b71c813c2cf1a644d45450211a15df95a447451fd43e13955fe4cf17edd48a59256e02a392bd5a0126c4ba5841ce10fc9366116343b121346cd33049454964974f70452930b4d7d5d3606d9d73bdce955ba545458c9424436d384554543646b564945a19473c415b0508599867a5b044f51daf4ff5833429d28754953d3582d4643ea55d545454dd46e13965f591ab5af130d4c7914359af8813ff91a041813c24c5d4c8503d32754792ee4c813ff46fd25953cd584475d5874d7954e5e7d2924ab547745093275a7948c4c957264f7d1b54e1d284553966d44e4e7554753ad4e3961345d529654a534e4b09509517d29d6e4d4c450853b650552f84cd93184f0d2454cf94b5540541a4bb609b,
  unpackLow 16384 60 5102 110 4 0x549942656053555a54f9b520574a532968e4aa921264595cf489d13654059a739d15a15ba4f864e3574459d62af43455474ea4b7c58c55eb58910bd54a12936f84a7460610e28da4efb433529f633d39e54b4ed746116ac47d4e8950892ef554f15b490105236fd0c1507533a474967f5925384602d64340b123955c56dc3b513f261cd85f493d0a0545d4db4b9d2a44cbd51957793e6510ca344d717eb4d4588d5904f394eb53a05cb8f414621ac441ecfac7ec198746b945a57e56ed5535274549939352ed4d452e970f5b1f74d4be4dcd4fdd5e141b13e651a52bf44a99c84b3918e4f1143b51514114b1128757d14992cb0de743f0c455e793ea57d8cbb3b6d328289102b3a8907c57b93e95f213b969f13d0816d07d475106745dd1ed45f9b165738f5f46c53b142491e34eed53f49652fe5355469dcfd2204b012a0465552946c953842993b954dd16554ad801484120a5dbd3b253852fc4f5139957f8f3a56d931c551d5e34e5529d68f16955778ec84334f3c3f3956939f94d04ffd3425454eab4d212c65c451bd49f16494cb928d4f55445487d5c255cd39b5cdd2265361819,
  unpackLow 16384 60 5102 114 3 0x50855c4465d11853894af563136d47992ef40e13e44a6127e4454d7f482553c62811e8527143a4df5854401916d52f93f55ed8fe94fd153543697bc49a96f659f4d573e457ad45b68d03a88f43243152f36250c354b130354b970659850bc4c5550ac324fec4814ff8536958469254375db114262e0f9e433d727580d1e559658ab56153b552d97553e4511b67d0f8742f0ed25c28e5756190314db904344d152d52ad1054f454796e3576063b11a95b41d6063c0ed04858d185bc16b44f716dd55895055c7d35673bd038405d356cbbd182539143353ad51e4f453dc49590aa46355f152e147a4ed52cf55f90fb53f52c24a9d50138bd7f94d559773f215594cdd31d4fdd71c4c6d47d5c412eb3cf141f4b3925546f526d577147f58d5257778943d44090ff4791349532124a4cad2994f89197516130e55fd878,
  unpackLow 16384 60 5102 117 2 0x4fe549055b147049350294694ee25dd93f55a8566a51891cb5c4da9c47691b94c34ebe67213ee6b750cb63b54a2383db933335a5330a0c2d3c99543489533550154494f151da62a102555312f136c53214a0100c57a9346407d1bbcb58ea23ef90003d292aa3b8113c53f938f477953f4dc56cf5341358463d5a7537d4b5454938c56292b248b14923f411384c0d5f44b7946d3fe153852cd54f4a297ce50f50b4474168e41bd6393d3d2813ced2b65d293a653a53a568e4fcb4ab939a4be13fd51094b0491d5d259f13b94bc94db51d5d33,
  unpackLow 16384 60 5102 119 1 0x4d4d2fa47e53a046bd7df52c951d4a9927252b53b04f79863439512f4a55628401581b56b557440e9416466d18f579144347d59e355d90b54bbd16f405989151454d14d9522b57cd3184bc93906e091b03e912d03e594bd50f954053e550250611de537533050d56e7]
private def d0 : shiftOkT pts D T 2000000 0 = true := by decide +kernel
private def d1 : shiftOkT pts D T 2000000 1 = true := by decide +kernel
private def d2 : shiftOkT pts D T 2000000 2 = true := by decide +kernel
private def d3 : shiftOkT pts D T 2000000 3 = true := by decide +kernel
private def d4 : shiftOkT pts D T 2000000 4 = true := by decide +kernel
private def d5 : shiftOkT pts D T 2000000 5 = true := by decide +kernel
private def d6 : shiftOkT pts D T 2000000 6 = true := by decide +kernel
private def d7 : shiftOkT pts D T 2000000 7 = true := by decide +kernel
private def d8 : shiftOkT pts D T 2000000 8 = true := by decide +kernel
private def d9 : shiftOkT pts D T 2000000 9 = true := by decide +kernel
private def d10 : shiftOkT pts D T 2000000 10 = true := by decide +kernel
private def d11 : shiftOkT pts D T 2000000 11 = true := by decide +kernel
private def tOk : transfersOk pts T 2000000 = true := by decide +kernel
private def lOk : shapeOk pts 5120 60 L = true := by decide +kernel
private def s0 : sliceOk pts D 5120 5102 60 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 5120 5102 60 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 5120 5102 60 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013b7f6 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_ofT _ pts D T _ _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) tOk lOk s0 s1 s2 ψ hψ hmask
end Mask13B7F6

namespace Mask13B7FA
private def pts : List Nat := [1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 20]
private def D : ShiftData := [
  (unpackInts 32768 8624 81 0x862000080000000000000000000000000000021b937fe00090dfa1d0000400000000000000000000000000000000010f8a3926004000c00000000000000000000004362000000123535d8a0008000218b4676859800180000000000000000004ee600050cd24f2000400010cb22a23bc8000d0dea1bb452e000c00000000000000102f000143bc979800121be2e7c00090c21e0d000486d10d320b941ba0011101a0ed43fa000c00000000000a478000a196996e00090e49454000486950e71e39000684e903e8002402e8518001225a43c200080000000a9f800040fe800100008f10000a098000271fc0009f9100028ae8feb0002000067300009547000254cc000a0d20002276c000a42e000200000000000,
   unpackInts 65536 33153 81 0x818981b5813081ae8056fcfe0006815d81781b22000381878094ebf6000381d881e017590003819781cfecdd0003816de4f7000282251e8800020000000000008183815a1f4500031f6a0001826be5e7000280a41bff0002816ae5860002d795000100000000000000007fca072f00027f850b1000028184ee220002817f243a000283c715680002f4bf00010000000000000000819b80c882ba8030f00900058189808d7f9d7d1aefe5000500000000260e000100000000000000000000821e80417ed5eff5000480b882d48117f00400040000e2c8000100000000000000000000000080c38091effd00037d58810feffe00030cae00010000000000007daceff400020000000000007efaeffa000200000001000000000000eff10001effc000100000000000010ca0001f42c0001094000010000000000000000000000000000,
   unpackTri 131072 9 0 9 0xafc6888f2bf1e9d37593a568ccd496aebb153257dfd1046a72521229c0f2bf0e825f509e9e27ce12670e2afc3aab54f3fec631383f9c2f4e1c95f8935acb485cfc767127387f9bf5ce18d5f6d2ba58cd6ca2fed361545a92fd3f84e6442afc8),
  (unpackInts 16384 11346 100 0xb21eb15a13800300000000000000000000000000000002c51c1b8002b3deda800080000000000000000000000000002c86d880002b1aadeb000aabdb3880020000000000000000000000000000b16e519000ac2e86b0002b156bb1b0ec003000000000000000000000ca40001b2e6cd016b4003b50b203000ac6eac36b1cc068004b1f6cedb0ca8120010000000000000000000002c5c90800029d40001a7eaccbae70003af56617c578003b176c5bb2c2c65b4f400500000000000000ab58001b0164f0000ac1da2d8002b71ab36000ac37b37ad7facbc004bf0649d000ab96af871e6000c00000000003870001cecc001a200001ae96c9b8b20003a694001b29ab06000abc69818002bb3800100000007f40001ca7c001b6ae341000ac48b040002ad1e49d000ac2ec4c4002aa72572000ac71c3e4002c6000010000000000664e000662000066f100071da00063800006a9a00071180006ef30004000,
   unpackInts 65536 29067 100 0x70d972b07114df800004719571bf718a703804260005719070b6e0a300037111dd9800020000718170ac7881030100040000000000000000000000007180720070e501cd0004739775646f9902520004728f72a87058def5000472d8713f71efe098000471b071a775e20000000470c2777e02ed0003d43a000100007186717571a272f1744d75f405770007000073116fb1e309000372377137e0cc0003720b727104220003721c700702a50003732a6f8c01d400037118e112000272f403340002000000000000000071767179712c717d030c000571606cfb73906d8c732f02e70006000000006fcf04e0000273f60641000200000000000000000000713872b2701b031500046f5b71bc7167707c03330005000070b00379000271b1df080002000000000000000000000000713b717e03070003729d73c6746e031d000401e600017044e125000200000000000073e971bc031d00030000000000006fe703060002df270001036b00010000000000000311000172a303260002000000000000dce5000104af000103620001000000000000000000000000000000000000df3b00010000000000000000000000000000012a00010000,
   unpackTri 131072 10 0 10 0x2be32737eafbf9d284fb515f7b36c49a1fcb9615f893ece917dcd7827078af89ea604ea66766137689bd7abf066f5f362a9b8ece222718d377c57aef243e5d9334b99bac4e28670e537da57d94dda26e4b34739ec74e38669cb3a52a07aabdbe433157a19c30d03da75d5344f9cbccf3166604afc8),
  (unpackInts 32768 8351 81 0x11d2000100000000000000000000000000000040928fa99ff80030000000000000000000000000000004162821800120df576e00090b824e800040000000000000000000000000041ec9d98001209e02700009049a29a4762000c0000000000000000002ae6000281b566100023dd45bec001209634a2000908da1990004000000000000000edd0000a31000028868000a0a340965678001800040a27e3c0010000000000012f580013ee67be0001206500020001069a178c40a000d056057500040000000000000000004d62800141e6723800120e76cb60009514000141ca838c00124f480080008000000000006c00000a2df00025608000aad20002dd780009f7e000200016168001,
   unpackInts 65536 30202 81 0x75e376fbe712000375fe75f876280d67000475f508050002761977b2ed13000300000000000000000000000075f075ee750c75e1061b0005763375fe7561dc5b000475ab760e0f2d00037631758a76a000000004771ce1aa000275e57701e608000375ed75e6e4a60003000000000000763b75dc0e2b00037659edca0002769502580002779fe4000002116300017623e3960002000000000000000075bbd75b00020000768b742ded46000300120001764b007400020000000000000000000075e77865775105c40004dbdd000174c1edb000027606da790002000000000000779f76a3094b000300000000dfef00010e900001dc680001e8080001000000000000000000000000cf6900010000dc3b00010000000000000000000000000000783109bc0002e241000100000000000000000000088e000100000000,
   unpackTri 131072 9 0 9 0xafa996092bf22918732f557c44e7f69bfb3e2e57cdc772a972d1bc5ad6dabf0f970f228194c84efd266f6afc296f0d00f673891e898c8ecee615f91414899c8d4c1239811c22a5ed586095f913eae9bc7ceb9644bf5223a3e9cede27d6eae11),
  (unpackInts 65536 24722 64 0x609c609c6064e86d00040000000000000000000000000000608658f500020000608d60dd8dd7000300000000000000000000607e5f12192700030000608d7a8900026125616200020000000000000000609960780002000000005f90b90b00020000000000000000000066650001609975990002000060a36065dbc700030000000000000000b556000160c181e100026070b6a4000200005eff000000026101000100000000715e0001cc6b00016b7b000185530001000055c000013b200001,
   unpackInts 65536 27588 64 0x6bc36d016cc80eff00046bc76be36baf6a2fd96400056bd916fc00026b4b6a6100026bcd7f5200026bc381c80002819e0001000000006c9c6e196ee619ed000400006bb17f6000026e506d7a119900036b8f6b546923f5cc0004887000010000000000006bc1943400026b206a47db0d00036c0b32a100026e2b0c7c0002697f000100006ba06be2078a0003000000000000684bd9d100027c6100011146000100000000000000000000924800010000dab000010000000000000000000000006f931c0c000207b9000100000000000000000000000100000000,
   unpackTri 131072 8 0 8 0x57e43a1f15f91cde4b3472562f11cd3ae4bb16abf0fa95d78beaa15d6e695f916beeea24728aa6c65126f57e44dd0ee7c15e5ba610ce64a94b4afc7aa51f2bb497cb5ef2dff650067036e9dd3),
  (unpackInts 65536 29007 64 0x71076e240002714c6db1000271537439790900030000000000000000000000006cfc0001714870d43ade000370f9706a00020000000000000000671a0001000071246745000271576977d2f10003000000000000000073bd000170560483000271896dd000020000717c70d92f2600030000000000006e5cef45000267cb000170fb74e70002701900000002000073e96a47000200000000195c0001c7c2000150ee00016bdb000174d30001000000006faf0001,
   unpackInts 65536 30702 64 0x77f278d877dc1a30000477f07943785f7a31e4000005785c88fb000277a28aac0002000078357a5200027804783278337b54f66300050000790576767a99e0540004785b303b0002787776f40caf000300007d7700018b5d00010000000000007881790d6c22dfeb00040000788a1a8b0002762e00000002798f76cbe682000300000000000000007824b97a0002799ae8de000285ab00012609000100000000772e8ca0e8a30003000000000000e5a7000113a40001000000000000000000000000bcf800010000000000000000000000000000000084b6e26d000200000000000000000000ea71000100000000,
   unpackTri 131072 8 0 8 0x57e441fa55f91641ea477abb967e5592b2914a2bf139f61418395afc8bbd5f91d02c9e9bd93ce62e79cb757e44261ba6651c6c96fccea9b2e06afc8b8d3dc0f255877e84a9eb4b39e82faafbd),
  (unpackInts 32768 10072 100 0x9cf542826b800060000000000000000000000000000000001395276e6316000d3a1a54400040000000000000000000000000000009d3539e22692d9800113c4272e52da000d3f0a7ee57b8000c000000000000000000000000009c0922e00024eb29de01e4800300009ea13b3a86b00060000000000000000000000276e0000000945328eb00049da4beb80024eb6b7e8001260047080008000000000000000000271f53bca5c4001a7ad4dca00093530fa0000400013a827a85718000d3d2a6394ffa000c000000000000001396a3ab000400013e021230004106c000a39c5ab2000939ac52c00049dad07800020000000000025cd0002d68c000b86100029cb911100024e7a750430000034ebab220001265b0002000000000000000117c000a4c400028a00000a97b00029c0d761800239040f0c0012e28732e0008000000058dc000509f000159620005485800164f0000542600015d4600050300001190600055e88001,
   unpackInts 65536 32091 100 0x7d7f7d807da27cb37c41ee6200067d887d708128835b10d800057dab7c6ce5160003000000000000000000000000000000007d3a7e717ced7dc8eb6200057d847f7dea0a00037eb3e2ee00027d4a7cce165a00037dd97e827f9e0f8500040000000000000000000000007d587d78eb9e00037d9e7ce57d46ec3a00047dd37d727dfc8007107e00057db77da17c9a7bfeebcb00057d627d3c7ccfe92d00047c20158e000280ad81e10d71000300000000000000007daa7cdb7d27ebc300047e6feda800027ce600000002f30d00017d2f7ce0f25a00037d03e3ff00027c33e858000200000000000000007c787d1381100a7300040000ef1f00017d077e317fe4146500047ca67bb1ebfa00037f190d170002000000000000000000007c407efc134000037ad8e6f500027d6f7dbbf2880003802781830d5f00030b0a00010000000000007d72e73b0002000000007f5a0cf700021c3a00017c7feb0f0002ec1400010e3d0001000000000000000000000000e83e00010000e92a0001e32200010000000000000000000000000000820910290002106e0001ec960001000000000000000000000e4f000100000000,
   unpackTri 131072 10 0 10 0x2bf0a5fbcafb89cc74e6d55f034ae496a74e4855f872e64a84dcd14e704eaf90999ed33be6b79334e95a9abefe5a953a3e9c0dbeeda893b393257a04df2e682f3c38918ac7e2e8b2532ff57e44ffea80fd4ab9929dd1e5648974a479ed32bf22791535e899d3d376e6cfb33e49d00cd91e6540af84),
  (unpackInts 32768 5554 100 0xad1154a33f8000c00000000000000000000000000000000015b62b305fdc8cb80042b6e55f0a60943e312a0014000000000000000000000000000000b5f1b1b000456a0ad7871d00065b2883980020000000000000000000000000015942b7058f68d980042ca45f40cf700032a3a59b4001157f289046440018000000000000000000000057c8090000238d60004acf97fe000456ac93d000228724a0800100000000000000000002bca656400113291cfa0008aa080012a046de800115b129862f3800195b5275e5ce000180000000000000015a12da4000800015b16fa2000800015d2299a0008ae213020004537c9fe80020000000000011a6000274a40008d680002677087d800239ec0004a8393fe2c50000caeb1b5900045da0000800000000001c5a8001272e0004c94800129148d3800100002b3a474400115e336960008c74800100004d7c00093e2000252b400093dd000271300008f95000383b0000800000000004a6b8001,
   unpackInts 65536 29621 100 0x73b2745c743c783c761d058100067414734373bf0800000473a972a474277967e22a00050000000000000000000000000000000073a972c47217717ae14b000572b372c66b10737d0623000572507513078f000372f6776f854fe177000473cc740d06830003000000000000000000000000737573ae0c570003744b7412748a02a200047396735772a6e33b000473b275580258000373c8748de867000373d00c3e00027520027d00020000000000000000750775ba7659e18500046e3d73db0509000373c8737f042d000378817f8de17100037448e285000273d6cd5c0002d98900010000000000000000738800950002000074457463dde6000372de03f80002763572a5e2cb00037d26e18200020000000000000000000073ed7587729b01da0004769e0545000274e4e134000274e50b860002d1880001000000000000766170fc08b600030000000008260001754ae0870002e4ad0001053b0001e2e2000100000000000000000000000004b800010000e3da00010337000100000000000000000000000000006fa10a2b00020cb3000105e80001000000000000000000000000000100000000,
   unpackTri 131072 10 0 10 0x2be2a7152af9f9feece0c15ed10a0b9ce6d2fe15f114a9b9f34cc40a7432af9e9c8f4d69a6b0f372694ea2bec6c81b3c2090a84d61e84052eab57dcce13e6ba5258c9c01d0ee270f3404157df4cf1646294ba99bb44ca1a76893cf29b55abe9699b93a639850db74a6c4949517479ca5867fd8afc4),
  (unpackInts 65536 4373 49 0x10fa1a3a000200000000000000000000000011145004000200000000000000000000000011141285000210f711490adb000300000000000000000000000011324c2700020000000000000000000010ca0f6900020000000011200000000211382aad00020000000000000000423c00018e78000158af00010000000025fa000100000263000110080001000000000f140001,
   unpackInts 65536 29826 49 0x747d747000db00037484745902be000300000000000000000000000000000000747814700002748f103000020000000000000000747e741905c60003741e000000020000748970f0e6ff00037252dd19000200000000000073e7d8fd000200000c680001110800010000000000000000ce0e000173c907d400020d29000100000000000000000000000004390001df06000100000000000000000000,
   unpackTri 131072 7 0 7 0x575abdb615f912f0dea1fabf229157a8159be52bf22ac155e9c937fd3f154ec94c09a9f6ed74a17052c7c57e44b71a870d2a0aa5024f63fa980afb8),
  (unpackInts 65536 15006 64 0x3ad4167700023aa6306d00020000000000000000000000003a9f3af710b600033a9b368300023abe3bd04e5800030000000000000000000000003a8d3ad0b0dd000339793963000200000000000000000000000000003acb6e1000023a22000000022a4500010000000000003aa24f20000200000000000000001b5a0001000000003acc00013a6430c70002000000003ba2701500021f08000100000000865d000100003212000183ec0001327200010000549700010000,
   unpackInts 65536 26394 64 0x672d82c800026733672cc3ce0003000000000000000000000000000067ee66f0c31800030000677067b964f6d0c200046741ce2400020000000000000000000066d4665dc70d00036709675567e8c9cf000466a5cf6200020000000066df68bbdab50003000000000000000000006730e1930002835500016444d4fd0002000000006702c02700020000672f000000020000bf7c0001cf99000100000000027a00010000000066fbd38100026720d4cc0002da3e0001dad800016861d811000200000000000000000000cee40001e60d0001d7410001000000000000d3b200010000,
   unpackTri 131072 8 0 8 0x57e46e8d55ce75043b419aab1a534b21c6af6dabf22742b45cb9b12d0d0558b74398a66cd2636a64b4caf51a1cac2e500f31638a60ec0926930afc880b6419da659d85c4b7f3ceaea6a56afc8),
  (unpackInts 65536 21833 81 0x553a569d0002000000000000000000000000000000005594486b0002559f55ab0002000000000000000000000000000055a45498732b0003553355a596930003552857b1000200000000000000000000000054c86ffc00025557521c00025556555927d80003554b536f55775c4000040000000000000000000055a21a0300024f1356586fd5000355554ebe0002559a4f4d0002557758b00002000000000000000000004a0d0001000000004dcf00015529638a000200000000000053630001000056cb90e70002552854b10002555e555800025b4200010000000000000000534500010000762e00014ec80001555986fe0002ad570001000000009b280001518100015024000155e8000100004e4100019c9f0001000000010000,
   unpackInts 65536 31361 81 0x7a7c7ab47bce7db310de00057a947a4777dbe04600047af179a87aa37c5a1136000500000000000000000000000000007a787970d82400037a9271fef0fb00037a7377eef93700037a96795204b300037aa47a587a1708d90004000000000000000000007aa679d079de163600047a267b320dcd000376dbea0600027afb320700020000000000000000000000007158df39000279ac0b1800027ca57f0d04e300037aa27a4d28a300037c620b390002789e1dbb0002000000000000000079ede76f0002000079a5c11100027b6a00000002e4260001000000000000000000000000112500017a9c1d4000027a4e130f0002000000000000ea6100017b140f9a00020000083e0001ddcf000106ec0001294c00010a110001000000000000000000001af90001c432000112dd000118750001000000000000000000000000,
   unpackTri 131072 9 0 9 0xafc2a1d1abf1689492def57d9cf69a400b398a578dce635fb393cf1a8aeabe868bc9217a9ab24d776784aad2ca5dd4bd9ac7f523579a44d08055f9129c0c024ccbbae23794769384329895f9150bea5895656e6c5f14a5b2664558a05a6afc8),
  (unpackInts 65536 30958 64 0x798277256d210003000000000000000000000000000078f4790c7700539f000478f5799f81c9000300000000000000000000000079297678000278fa75a6000200000000000000000000000078c28703000278cf76a489410003794f70a9000278f378eb79307e9e000400000000000000000000000078e87bf4c51b00030000000000000000000077d5828700027a938d81000278f7716d0002745457f200020000796a7742714f00030000000072d700016e110001000079457002000270ad0000000276bc000100000000a1d000016ebd00016bd2000167a5000100008e0100016b13000185b90001,
   unpackInts 65536 29876 64 0x739469ca674307e6000475077556ddca0003749d74917554721b8347e13b000600000000000000000000000074cd753e0b31000373cc6971644908d3000474d473eddde6000374da746d72ed793be366000574e17513117f00030000000000000000752306b2000200007423e3e3000274d1741d7c1cea7e000400000000000000000000778309b200026fd16e380623000375dfe1d9000277a47413e3310003745f1bc50002000000000000000075700b1400020000dca1000180e3dfe100020000000000000000000009fe00016d6407ec0002dde000010000000000000000000000000e160001059e0001e14c00010000000100000000000000000000,
   unpackTri 131072 8 0 8 0x56f949df95d87474da30d2bf22714137379c7b2bd6edf054718c52cd08515f913e9e9911cd72e527145f0577e51abeaa8522739d9cc62be85d6afc890b2cf1e2486d348ca5404db969700adae),
  (unpackInts 32768 3982 81 0x1ec440e00010000000000000000000000000000000fa11ff400087cc0fa51734000c000000000000000000000000003e8896680021f103e390ed80031f323e2941a0003000000000000000000000007bb0f20000400007be8fa30172000c00000000000000000000001f1a3ec8bd780031ef97b78001000026a400047d2915800040000000000000003998a0b00021ee2094c0010f731f9000089b1000100003ac00008000000000017d8000120485da800100001f0af0f80010fec3b34000879ac22d000441400008000000000000008c1b000240e893380023764000579580011fe243c80010fce2a4600088e5000100003f4400091a60002415c0008b380002000198c00010000000089b8001,
   unpackInts 65536 31387 81 0x7aa07afb78310ae700047aa97a900bcf0003000000000000000000000000000000007aa47a0d7d37e41100047a8d79727cb7ee65000400007ad47a6d7bee09eb00040000000000000000000000007aa77a4cf1d500037aa67ab3e43000037bc97c45d91800030000000000007abbe86800020000000000007aa67acff39400037af67b22f87a00037a9e78170b6200037a570b9a00027a74d22800027a50e60b000200000000000000007a81df7600027ad37a0708e30003799a0dd400027a6a0d4800027a677b500e49000300000000000000000000d8eb0001795d0b040002161f00010cda0001cfe000017f7dee8100020000000000000000defa000100000d4e000179200e370002e6d80001000000000000000000007c60e3fe00020b110001e3e3000100000001000000000000ee59000100000000,
   unpackTri 131072 9 0 9 0xafc69a7aabe4a6ef3420054004e9b252211bf857e4500970875460f8c9eabeee7c8d2feeb13542702a518afc596ac5db8a51051cc29657d085d5f8b38ba9f17cfaba6a47307b9aa7d4d915f6f3581a368c514ee4c73bc4a1aaca51e8d18afbd)]
private def L : List (List (Nat × List Nat)) := [
  unpackLow 16384 40 5336 0 15 0xa9ed61347394003e3925c51a12ef58a7037419cfbf5ad932748e2b2b3d2d32c4c1910bb688f293eecfd0486528456311bf48e316f3b2cbaa37fce073c2909b43e4f3d433140744dd238b2e5325b3dce20413524642991e73fd55f23bed239d274ba940c4d2544c93003cc93c45dc900b48e7654373501740211244550fab4a9132148e76963920d403d791014e8911547ad238e00cf993de914b399976f4659238d794f3d42c51ac442929948e76ce43510414c1504b48e384b4108f1d4fe1238e2852ac44f5238b53ad3c48e382c48e2434,
  unpackLow 16384 40 5336 15 14 0x218e3acd074438178d30c52464ca523d38ca675424d66259d96d354f95385b55684541d33c9a5118c40c12b05264e88494d06b8501725412987656610bd2e116424d5d53d6075192546566c5c9d4eb701d3c9b91cd3637dd0994735080460d3ef44953a7848cdbd36991b267e571542b55b14428eb54e8529160ad18147fd825b3eccb6470cee5480526d40f514c66f501653824ce3788fab39e1306365936f55417750748e7d36b10e4295d1ec388105d3a192e738ed2914b9d2e239853ce680e1a44f8d77063696cf4ecc9d7401d49534d52fe5c26cbc4d40d753b40f504de10554460f123ccd47c47817919e4940f43b51c03f4d20d3f792004f3561c516143257cd3334c82dda4691098410536a4ac117a4a15078a7816ce3c9d38a49153b2507d39456414cc466d9ddb4e8fe33e291ad4c6d2e54b9d4d65f4d1964d063024b911c556655b751e54639f155e749c54003f29581598d4175562dbc4ba9311547129850126e94ffd36f5e9d44546f55b254d564647317a959853d7522d3d84f3ae0e49153034ae91b3a534ecd49f16e8496544b4369442453d45461f57ef70b14a159dd571aef52d743e56fea721391569555057398dd63cd1cf5c4d2674eb2dc144fd0a54201275594d0ca3a264bb4f51180362d5c95f513a05c91478615d695c2416ba42d51ea59d1266534aeeb3e7ce7f48ac71f468cd2f4518eff3dc12da4d2d1933cf940245795ec8a091bc54fd5f44cf943a4e894e04f353f0577958b5119658505da0e,
  unpackLow 16384 40 5336 29 13 0x16a644991e840d53534d29907474539551ad692446d16c638542e4b0d276507949d5d6665a50c4dff594d4904b3941c5a5136d44416cb51cd77056a15754f12c9c48e141e30f5a4962451b747cd38744ad6e750296f149696694ce53b04f955a04a656d36e715a24e3d82446292b152314d067e122d53cda60bee4dff3e0cf5148711c83e5d001530914341495cd401d409601cc9b4ec142f5511553455103a52e573d3745c3861193963d2d595447d6d14cb949d042cf2d4064c6d24912de3ddcf4e37ed11b42a13114d551fc46b91cc4e5dbc55db947f4ffd1a450d8dd13e692cf65d941f23e92f53a158f97ebd5c43bd525347795884b40f764bc944f89ed15c45813ce578670e4c9119f3ec52864cdce975069414682539e5f60d06518d82047013c855f52b65154f7e45052fe72b538747054c94a214cc5fc12c84e9d5b87e2d437627917d4ceef7b3d4cdef43e92074e414ab4b5d001728142d42811b34f7552d5714f5b5f055ec576e49c5b51067452d53636893ca45b174210d15313bf515623c11e73b0ce5e41412a6418d24050393b155dd13a4b09b4457154bf33b94f455d1042587d97558d53b16a9569f386150c4c351785ef1b4b51e53d6519967e5d5de3b58aae0c3b3cec23bb122f44452cc572d1505cae1256331a11403d61b57d948658a16ad460d1e455c905b4cfe21f45714b26a2d335492132e51d969e477d7d24d0d35a4ec53f75beaf7d4c3d0dd4858d926e193b655dd1175b115e34b096015eb594a5b052f164a1349905d07a55bd7c54e797fd46655ec3bf153a613574f5d4149952994d4b6255a344616278a0d40152d4ef95a81591446cdf55f9cbc458c55823b7491c7f6108f576931b4e390a9528551a55657ac5eb6adb49551514f897e457052555aa5ea35be944e6621a7465312ab4ac553e579926158e120b4151e924e3964744695ed524115959993bb6725806cee51b1477132a4c811e35c3203e4f093a04f11671646938f4aa5582720948650098174c3d7ac4dde82c58e532c4ec5236550565355715f8b8551d342512104ff15b6745d3125b0d4af502d25753a939d5fa563b50b13db4ae13bd70bd4ae536555a62052444c81358569d39b4c3951d51e93ca53f9bc4,
  unpackLow 16384 40 5336 42 12 0x56edc435dbd5be2ac97c1580d6ce52496ba3e2176866610fb6f41b4b49f17124c5da705614ea54de564147093dc567abba4584e303cd52594bbd11b41c111845adb153c11845534195668318174d7185e6105ad445693b6413588a5f71a863410b925cf618f5c90f2955191da4e895b454695f4529d449633e99c321ce433a9508d48292a94ca552a4751152584d6d761b93aa63055ac5a9cf0c65114d560356bc5f9d9d75fd59ae57753755efd4115c7d76b54492f06005437511d530806d48dbd6d1b842310f8491931d3c454854a6d4fe57357745c2d0f2536134f4fed39b54811144d8533e72e95005305adc2ad59e85e1961c4bd085b27696db3fccfc94afedb54f60b4c3c113fe533134751e4fdf47c52cd4c756b14e7d39c59017595e5d81440e59fe5bbd0c85f458d14c7972d4c6d6f0428534a3bb90104e5e2c454115d85a5d69252a56da4fdd58b49352a4b0490893f5127441612054e28e4841152005ec0ff154896bd3f3d7125a6ce434db16a944918f958d143451d8e125c7d8b3516d50c6769362599157653fd5db578945b4dbd56346031a741b8f8747b4f8550257e05f18f3052050563ecd6da64758b2318d5e86fdd406507d54056697595368f2046d1fca3d54fce5d8926a3e0d6a1568d26d40fd983595d3bc54c52b44cb6e7044b54f63f98e1e4e916334aa93c9542d4983d7cd3b59552a95078f63523107d2ff9c9c5ea523b5a6943d3e4964c5c626ae3150f8441d08033ff91614a50ed33fa1260496d2744e753ea457db2766a927d3d0980843a19703ae57ec60317b94a414b948111f44e5152950b555c53f144552d541250593694a2d72b66212604f7d2fa5df529546853dd42ed5685975f2bc23d2da4af4db15d1d5d94bc17175fe524a7d498d848fd89f5da909b3e88fcb62415c343c166959091cd37a52c645955d6600d29934dd58f600131b550163d4d913274cd9e04bac15e3557966a402d29d58d13a549c8c775249319644d3d752095904de95db6c5d6a45c8951750a956b68aea6531f8e7643089cd5240c423ae0e744878f374d291703fa51564ecd63248594583a8557863c921f545158b4e9d4b24f290a44929582516d2e65da94bb3c994fa57495f2506d4916ecd34b4a017b251ed50451814834c294075b5d69e5035695520986b,
  unpackLow 16384 40 5336 54 11 0x54c11a85e092e953e14af4b1508a5ac55ef4c291ac7aeddbd57b1a18563141e4a75516458985c573d1e668ad70d4e6d5cd79154b9bb112073b650213ffd126501178f46615da65c535a53996de60a9af35954fa943550dc588df84684d42642e1d7553653814c491ed4ea58bc5ef92de6a3d3c054bd6ee6f0d6aeb8210543a111b6570d2b2456939e46552414ea94395eeda3e3c3d5fd58a95e2598d54952816d55b793765be53eb431d75264656184cf4e34431979e3a91492580ae5a4fe0c383ea51c43ca11d84270f9c42115c841f17bd4361a3169412664cc8f644d55780370547f5dd56ee4f50e9b3a81aaf643cf323f9cce446a516e48fd13a505d58f87311504fe927452caafa3c910933c0d2a74bb16324bd11ee6efd2f757b96ec481d1d3523166354a50074c7934741a9cf1456995653b580b544588b3c8d25968353644e016f34d9520f5cad3a051297a35b06f7d422d17b4a2d2d94ea19f147654cf51952e14ed10a54bf190b5af178e5a0d30c4ed162361b9366531564362316f5465d5474e9943650b2270683937956b1353517546d4f694dcc8fd20e4f9174c44b922c5c6d3f34cb143853f546b68490a25ecd4257465148401903f5b1136b59392d14d4d691a7acd4a59356d6499d81842493ad6cb54cb56854fe68c14d74f11502a78d3d24d01373610d47d5f091b04f955846a655c766ed63141fd4cf3a3510b5ca521457ccebc58fd54649055c539fd60b47a10bd62913464381757637939b4c916ad58c140050c5e57b7cd39463191f3488564d4c9191f48cd61267f9b434b516d938d13bd46796494e9cc9e611d75b492963a4fd13354a30e68531552555e58d856a547e4f9149660dd2a45aedbcbbef939e3bd8fe53b093b955697d33998fc95c91004602ceb044e4fc257f10e760295544655331358922b6f0e8d135a917b3898abf35fcf6b5710fbf43ed01748fd13e45f12bc495137c4e89a2a46d534c68996084b6d486419d8123b812fc4ed12a651f94384e4d5bd4ab16965b713e74bfd43a6b9d6974a7d5374d2d3f44e8536851015554ff93934f9136f55697a2,
  unpackLow 16384 40 5336 65 10 0x57edc7c49751723f40f7d622db37555d09a5b2d51a5f45d4461c54cb527a0bc59e0da5651d3105b7562957bd68359cd1967502a632cf8eb949551a5406131d47f959d51cd5b954fd563614948c4bad8015b0123d5c4927a5f856c565cd5bf57d98d03369c266c5d9a94dd8dc2427959146d12404be2d80567879a395d171401102e44ece3941193c84abd56657518914d3d6054db1139502527c3d612e155e96494e692d45a793bc65b542a514d3214ddd594530156b55596aa93e938b4cdd385583f1cc3f94d1639f918c49293124e2913b3d38fde60598825c24f6f64a12ee3d712213d495a95d694965d192c1468501a647d530604d5fb55ac0a14774e2b35c48b24f9ccb52ef0f6437b4f5844712a14cb92834f311f659093d84d696d35c4580d5d89780539d398498d03a624d5b964bd71852057406be52704ee97f3453d5fb5dba31a6d6924a57110ac4c353754f1167ec3dd3054d296024e28db0667d3ff5e5d4f95a4169147ad4465771b534f3150d449931747817ca47d11fe62718d45ab93a35c6162c4af19dc5b396e555a96f34e3d41f484d52c4c2b3283aa502e49e1178527d2d95a1d4625ebd6235bf602a6bf9304527d9dc407128c303d51547651c53448c743d1e85c42fd6654bdd62145b5bc54e056d54ee94d8883d2f14ac12fc544944639c95f6603d6b84b29be732e56ff4be129453c16dd544178148c1365555131d52d132750cd6465e7d9e4562550f449d1dd5f45449530574d59251b6525142c51fd41c5219f07cb114e257f11bb590d2bb6d154cb3d80d12461184565a0fb94b8551a4e0d611641162f45b555430c57945e7692d33dceb44800bce4940f723938d6041251ed4a011765b4d3f24d215c457e17875a2942a47654a047e935a56e159d4cc926847bd46e4ea548e60f933550d18e348193de5a5d28779c1752526953f4b214eb523d23c56313614ee534d59957784a95752,
  unpackLow 16384 40 5336 75 9 0x49cd1a367f98065b3cd096a154295490e51454d5415244dd27244e2654c4ec160951805260f074f3844f4e650653c989c641e4faf4308c63496905246812d047ad11848551a4505182d50a93e854a5be35b7596062951b3580cf1843bd56a650cf7d7a610b447693b04d2d4913dfd484382973767cd2ce59ad3c756fed854668f6d46091b43e9519548914305111469682965d54651546df95c85a8cf5d36ed27f486d0d8706d371381d3885cc53d6512d4025eb82e35198cce41647f03f50d033cc102d4324f9d4b512824d0d4f545cd12657cd60550d54cf48f952e562950d54650f6590179655a1b6157b908751fdee743e0c7a63114df4a7179668e94f43f015e952bed592ec933b3a9d1484d092b13e4939851ece235ad5a0a66450dc480552c53555265b75a4a572d55152a95b761193cd56c8f8144ad9a64a0541b68d537c4225b034f5962d66d547b4f092334ff95ca4ad716a4d557ae45191e54e2117340b9631380153171d90de505d3f1516cf584c115994ad58a2408506851dcee184f90004a218f44f993454de15b357e94b75aad6a05f415a95545619b18562a3e892b74e351433a693815b8100a3519231624532345d9c166805aa0550923c5c1542b521148c51f94c170a516d46850577e7548054dd49f4c095a5528ee194d092ba56152fb47a583951497c25b34edc538d2e82f7550d53cd9806e554ce5bc53544bddade5ae572552394b34ca95da5b469e140e89fd3af481e4968d203bed10b40a5038512d1db4ee53cf4a693bc56bd649460536a53c958058454ce4ab97eb5479333588545655713dd589948653a95cf4a993e552ad4467f714f6513d50753b13644c61542555d40e50014f7549940c53c1c93,
  unpackLow 16384 40 5336 84 8 0x562108c5949899623144453e953e3e3145e4a952625bcd1b2590d23d69293443d9d07856fd55c52f96a146b563a5af55705db55c44e57265406502642512773fd90d15271713514d16760bd9d75a10bcf53e96e5527cfe248b564750f95e17abd0cd4d393ea5234f3a4af94965f100005228ea1407c77d428cb433ac0dae45a4e8347a130951c54544b793a55acd7025360e2f52917864901790482d0144ccd86a5f79e155014f9f57aa39d5180f6047d920f34593a849715fe5e493ba579aa9d3940ea73d9925b4ba548252bd0814f993645158e695e918fb515d347609106265292d4519d518709961b4ef557450c5b5f56c96e06151649551d526670113a600154481593b1bea103f3b052e64fad35038954db42d106d66911a264254df4dd985b70cd6645b054ff5a593083c297464b194565135281379919c8b793fb540d73548f96be4c7973956a53315769364545d5255835314b58d24b489190d4e2cd824a010ad6539998587990277ad17d5f75b404080b704ab9631416946f4fa572e4999f46585d5b155b982260b960a799d59a44913e8a8ecf0b40c0f1a4c9933a41bd18046fd1fb548973540dd3094e310134e0db3f5d3540662819cd4c0992d484d243711958e51c9794493545855e68184c292cc462933a40115814e1155ca4a50a746c980146c55a94229a7d41a57116d391774b21630552d82c509d2d44425323522d37e4dd158c50cd6ee584538f525152b6c0d64f4c5d6ab501562156c540f4f1d4814e614ff55c942e554d635,
  unpackLow 16384 40 5336 92 7 0x5c45c235fb55c656115a95d714f7481523a5bb11fb65bd3d559c1ad84461dde61fd8cb3ec0ad6322d43f34ed137573aa495490b16452d0e05add3cb49f8f0b43fd30b4d8d5b5636d8ba4b1d2755dc51de5b91500605914b47456df5fd59ce625549d54fd50c5b1d4d156e931268b9692623944156bd2ea52651d057c579b5a273da431139a44e53cc50193c24d2564f559d5a551e543359e14f948897e34b21683556174461454a850e542f67754094299640497d6945bca7495d012534bb5005504d307576d56ec4391f74ad918451ad2ee4a55a4053d13e73f8195750b17854a39466301165d4c7d7d4652196763a4da444ce0216875423650d53a56156ba55ddae1473d733490127f58690fd4c26ece3dc59673ec149d744949a402551148e17ef5844fd16b096f34e31b974bc4ba52a9530057fd39b4c7d8a553d965f35411db4ce11ba55e14323cd15f55c9529c444d68f548d2f94a29a49b840f37534560453bdb7d3ea914752f933870a5759386159c48f54b638c11ae4b913ee3f551504aed1264d9551c52511d153793d567bd40752c14725e5d599586d6c74f2dd23c1ed41d4dd127058952af4dd9b1543197dd525d687598d0944cfd40f5650ed44edd32c512954a50c52b753814746d5164157ad56d515d43852d92994b7d4b148812654f2937354bd817,
  unpackLow 16384 40 5336 99 6 0x57cd3106d4996d6e011be646930f5b091ef4ded65d4f4912a891120250c8c185ff8d59525138c4bc466f4fd0bf9469cc2342090723ee0ef249550f351c14ca474d56f3f6d58160a9494547d5c44d5d0dd43211734ebd4d84d193265dd937561e551c49295443f39e715c1db1660f9408410596d492d75451456944d5d6334ba93ab4feb14850d50aa4df59f24a0d34d62fd2a45b9d4535ad536b56694876b1d5ca5b8d85f50295a8423930048193257e3cd5051bd67e4fc584b42515e553f130a530165759a14d64eb551cc17522652611195bf52da557958a44b987551f19a74c60c1f48cd84c54d4f0843c516a3c3934d4ff144146d643144659095e7d75e4b9548b524168e50954fcb775254479909d4905352460d048487d3c952e0f0451499aa4514e7d4ce13415794fe65ce932e4f2d111603d6ee518504b48956495d72a913038ebf4ef0b7548acbf14330dd23ce5150494131a48bd4f14a658a2569d4a649115d35a6567b59a16ae3f856f76324fed4e7d5af42dd2af555582f591979751b14da597513f6edd39c591542250051834e713ec54753f44f3946f54a5489570991c,
  unpackLow 16384 40 5336 105 5 0x5bd16e95c811c7445100a5015947588508c5ee5d296165f0944dcf0156f1e1260c13805e7d4a84d1145e51f91503c114745d5ead337a134c3bdcea75eb1187490d57c48855a654415de5ef944e4bf94d5606cc4d40f15dd645d3ed4d315b253751c13d492954ea10f180e4c3146015504e2d6463b194e9610143f5b098756a7561e59f144db5954cf4e2ce983774f9769c19ed5bdd82646ed47d5358fa054798e548113b84e1d2af3c4973e46857594d4a222504d7125cf550d4af55906c1951548b55f6adc507b45914104288d6f55a11a13da51ec457d02c44ad26a3ff962a6a1d44d4e9139b5b8d7b863c51f4591112560c155147512f96f1d5ba5c10fe44f3160546dd53c559d85b60db47f4321061589920549e9599426d6c73bb95a364f127e507d5c83e2964a58615964b9954847591994bf14af449d59c58e53304dd9302679d5a15a9d4204ed936854352844f694ef54155bc4e3d5874fa59dc,
  unpackLow 16384 40 5336 110 4 0x498501248612f65da5b11619d31d4d2d4b659916275121707480d3a2563d2cb44f1f573a10f706221116346184762b96093f9d944529d3a7561156f4c7718a4d556c944f94d75b9cc5e5289cab4c5517150c5cb266b577a54ed50c3f091fd5675588598161860dd2004c31537683184035a942d4e59635532160e5ea9504576938952c950c5745d1fcac99544e915a1444d34b516541043e55196edd57066e10b3608569b43699e46dd5c6747f96e537057425eba778460104352286733544a3c421cc1244c50b646511a9565160545195866ee18af607d6f369256eb5f2551457499be56694cd599d10b531d2b0580948d5f2d7624c6149d5799452686976950754dd519d4ec4d2950d4f1d60c51453be522d61350416e1,
  unpackLow 16384 40 5336 114 3 0x72650b14fd58bb590d8a95ed92fd5a2d53f5b21343462d6d9478593d4ee104741050ce8fb8ed8519983758c51934a1570d545d4a954c95a25f4d3f85bbd4a9aca51ce3f2d0a941b950254d0de149753093eccac14fd929e4e9d0944658f704ba969167a1727512d3a44a9d9196a0a69a3d5889d2dd0e9841fd2974afd44f43f123f66c518149c19c24221748528163447615e265d52e94f7192c3b057605a752a45b5d2484ca94e450854bf603544852e15044f8140f648d1cd50594d9590147f51094ae543952d53e16985645403579dced,
  unpackLow 16384 40 5336 117 2 0x400952d552d3945dc931c4f3d68168cd6ff4c3d9e757852f537d160a46ed3ab5acd6c34aea085443957d555556f55952b947e15ad4c15477bbf0fcb3f9d0ee45b129545b4fb6466d4f14e4518b55194ea543d7243ba5a7062ad295469162655a14c05315158560542b4db15cc41993d3668513c59f55ec5a455b0510d2d4510961c54115cc4ff94595651946,
  unpackLow 16384 40 5336 119 1 0x47e560e4359673513175b4a417b23ea587d61652c64dd526d47a53c752557135e3d52654c15a95c4d1e1726d15854854bb50e935853514a24fe943c586953653494e553fd7b3]
private def d0 : shiftOk pts D 0 = true := by decide +kernel
private def d1 : shiftOk pts D 1 = true := by decide +kernel
private def d2 : shiftOk pts D 2 = true := by decide +kernel
private def d3 : shiftOk pts D 3 = true := by decide +kernel
private def d4 : shiftOk pts D 4 = true := by decide +kernel
private def d5 : shiftOk pts D 5 = true := by decide +kernel
private def d6 : shiftOk pts D 6 = true := by decide +kernel
private def d7 : shiftOk pts D 7 = true := by decide +kernel
private def d8 : shiftOk pts D 8 = true := by decide +kernel
private def d9 : shiftOk pts D 9 = true := by decide +kernel
private def d10 : shiftOk pts D 10 = true := by decide +kernel
private def d11 : shiftOk pts D 11 = true := by decide +kernel
private def lOk : shapeOk pts 4096 40 L = true := by decide +kernel
private def s0 : sliceOk pts D 4096 5336 40 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 4096 5336 40 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 4096 5336 40 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013b7fa : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_of _ pts D _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) lOk s0 s1 s2 ψ hψ hmask
end Mask13B7FA

namespace Mask13BBF6
private def pts : List Nat := [1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 20]
private def D : ShiftData := [
  (unpackInts 32768 15080 100 0x1d5d3a5e00040000000000000000000000000000000001d6c38a00004e8edf0680020000000000000000000000000000000000ec45ce4bbb80006ea4dd05337d0006000000000000000000000000007432f23c001000075d6ebb61ac000376d0e8b58ef000300000000000000000000001d0641120004e7d868b80027482e8d38550003762ef9200013ad27518f945c520004000000000000000000025d4000baa437200009d800001748ee2680013ac37540f129799000475aee65de3c000300000000000000034040005d7000000004e844000ba367e180009c58bc800004ec0dd45426a0006ec59d21ba39000600000000000077e0005ccba9c30004e7f0000baf576a9dd40001bbeb75100009d87bc110004eb5de5f2fcb0006e8c5de1388e0006000000048f50002e10c000bbedb4e80009dff58950004e61c000be2e60300009eb7ad4a0004ece0000b4c600020002b518001ac7e0005948000161120005f4c000100000001d31000171020005d538001,
   unpackInts 65536 30327 100 0x76767679769474d4907b6b9ef5c50007768076ba75a67709ded10005769277c175c7099b0004768b16a2000276561658000276812aa40002769076ee7675dc7e0004766576f174fddb820004000000000000767b75517641e4540004770d75d87794ddc30004763876d3dd1d0003253d000117cc00011d1a00017623764cde2400030000000000000000767c768576307fb87247df4a000676f0762de27a0003760e7650e7ed0003780075d400000003769375d0e373000376e275e7113300037718dd370002000000000000000076370771000275f4ec6a00027832e777000278980ae500027409daa600027710dc80000200000000000000000000768e7610815471cce4ae000576aa764c794d7dba089a000500000000e74d00010000000000000000000000007565821e70d4e3c90004762976e87a2a085900040000138a0001000000000000000000000000000082337054e4920003783f7e4907ed0003da86000100000000000000007da3081d000200000000000075afe4fb0002053600010000000000000000e4e70001079e0001000000000000f48e0001ee1c0001ed45000100000000000000000000000000000000,
   unpackTri 131072 10 0 10 0x2bf19f612afa5a4ad4e8d55e1f3cfca612d17715d715eb3997e4699e6da4af8d9f975cede5fed22999ad72bedefa97359e9088cc42a72bd38e457e24a23ad57d3cb388ef4e0ca72ab35b357d853e06962744baa474ce26a6ba9350f9c32abd2e27571681a65a5385e6335577caa4ccc2421258afc5),
  (unpackInts 4096 1841 81 0x7307376c400300000000000000000000000072f7ec002752b5100200000000000000000000000000073875468c6700040000000000000000000007348860026d0740be70037256f67cd003000000000000000aeb0010005bd56800272f7a772c63200475673b7f900300000000000000073a4b300267d7195cf0037118880026e85ce8ee0037396a10020000000000000003980015e2a6500250200100000176d88000200000085b0011a100165a8e00027238d30026a9b4a0027845770026a94df002000000455001b39001cc700152f0014f6001c4c00179000168e001000,
   unpackInts 65536 29597 81 0x7399741e729ddd02000400007396730ee66e00030000739873290211000300000000000000000000736072ce0517000373ae7407020f000372be74e2e74e00037391738be60e0003738f7272042c00037331e5420002735700e30002000000000000739c739e738773f6051b0005739e738d736073fe72d60512000600000000732de322000272eb052500020000000000000000746f72f272970525000473ad74546f24739c052b000500007335df6f000273d4097f000200000000000000000000724870f70528000373dc737f7296052b000473c40a830002dbbb00010000000070ad725a052e0003000000000000740d051a00020a430001df960001000000000523000176c4050c00020000000000000603000104de0001081d0001000000000000000000000000000000000001ddec000100000000000000000000000000000000,
   unpackTri 131072 9 0 9 0xafc6a345abe3fa981386257e1cb0065f59382457e27524a52cb38409c3f2bf125f6f2d079c3d4e14a70caafc5ea604d71270b737fc9c444df055f8340cf97844d60a7fd14722a3524eba55f9143fb96074e08e891d49ec9f984df0a534eafc8),
  (unpackInts 32768 10138 81 0x4f449e253b1800300000000000000000000000000000050ac8f700010000000000000000000000000000002786477200093bca1dc000499dd3b900020000000000000000000000115a800100009e71406273200069c31389000200000000000000000009cdc000a6db3cb800093ada8bf00049c756d380024e589c14dd1800300000000000000000009f4c000a77b49d800093ef923b00049ce137e0acd0006a20948a80020000000000021fe00029d54000a73600029e8650f80020000a0d902f80024f66a664001000000009db00008be900029ee02808002465e00053f4a2c900049ec92db0002474a0004000000000000000000a82f00027874000a5580003091c0008000536e000534f0001,
   unpackInts 65536 30302 81 0x7672763d01650003765b762f75a367c0ea520005765b7700dd63000376630f1a0002764376a8e591000300000000000000000000765d7637775e042f0004764a75a464fde53d0004761d75fc736103ca0004764c75e7108f00030f2100017669dd01000276a00799000200000000000075c815fa000276cd913ae3080003764a75730b58000376e5e67f0002769fdb9d0002d335000100000000000000007621785b06060003760d7583f118000390dbe89e0002760807ee0002766bcc7600020000000000000000000075700bf80002013e000174c30ec30002121f0001000000000000000000000000cc4d0001e7d1000104520001e42200010000000000000000000000007669d36b00020000ecda00010000000000000000000000000000000000010832000100000000000000000000f982000100000000,
   unpackTri 131072 9 0 9 0xafc692b62bf224b6f2d6c57e1d325a67115dce57e2d310256f5345999562b7c26cf35011a104438627268afbc9d0e5314a679d156e9293dd6295f75210da20bd08d670bf4b0497fa596e15f91396291ce599a6e96f540d92933e27a42b4afc3),
  (unpackInts 32768 25023 64 0x30c1e15d0000000f0e4e21e0004000000000000000000000061738be4000800000000000000000000000001878f0720002000186f31990002c341879b2a58003000000000000000c39f87000010000c2af93580010000c3d76d4400100000000000000059e8000385b9c0b0002000187a74a08002c43d7e20001000000018334000e3e10003a46c000e1bebafc000b0e2e1b800057ca80008000000000031a98001bd42000706100010c7600070b28001bad800069418001,
   unpackInts 131072 35772 64 0x1172e20660001000000000000000000000000000000000022e6517688ba70b3d80011177a8bcd13b18000d175a8c62859a0000d1858443c00010680400028ca0542b80008a8c8000100000000117f5020b000122f39191e1a5f0001a2ef5deea000245ac8c7b400048b9d460cbc9fc0006000000000000000008c47796900009173a3450000122f4117a808670001848900002a98f00008000000000000000022ba1d6380002773b0000517562b480001000000002000000000000000000000461082ed80004000023358000400000000000000000000000007ed700005fccc000100000000000000000163a8000400000000,
   unpackTri 131072 8 0 8 0x57e431be55f8fa3a592622bf23a97753db90c72be7792b904c4980ed32e55e7edad2c942cfcf2e5d95f9557db65cf25e416cd07bded5fee05baafc8963af28e69ae9177b793b582365ca2acce),
  (unpackInts 32768 23879 64 0x2eaf5c830000000eec15a29000400000000000000000000005d45faba00080000000000000000000000000173c2f0e000200017566ea2d8b10007775ade58002000000000000000bae367300010000bae57cb00010000ba8370740010000000000000005ab4000378698f80002bacf61080010000bb0b71180010000000000030308001bb0f87700010994000375aedc38002baf400076ad800100016b70000def600036168000d939000384d0000da3f000368c80008000,
   unpackInts 131072 36151 64 0x468fbdb68000400000000000000000000000000000000008d3646a4236b42c020004469a235091a2d0aab0002234991af0f1820001a3a459c280002464916e18000500b20000b0f080002000000000000000008d3614b5800091ade8db77a9d0000d1cbae451000116b2c00020000469b2360dfafe00030000234ed1b24f3a00001a3751dcfc000246a1a36bc5b82000314aa800040000000046a6c1170000400000000233f1c6680002837b800051bb609b9000100000000200000000000000000000045e9bb0f0000400007ece800040000000000000000000000000807c00005a22600010000000000000000086d40000400000000,
   unpackTri 131072 8 0 8 0x57e435a1d5f4da17c8f6babf2368630b4c998d2befba92f53ff8f7f53a055f86d57fcf644f4dab697761b57e14cc2b6a054a00833645be6c24cac77ccdcca806e69f54d67b9dc05de523aafc8),
  (unpackInts 32768 11761 81 0x5bb6b7755c680030000000000000000000000000000005c3ed5000012e165b92000800000000000000000000000000b718dd600025b78b6ac00100000000000000000000000000162680015c18d7400012e385ce90220001add55c5868800018000000000000000000603c00056cf2fe300040001718b10a0004b4317cd80020000000000000000000b7a16b500026bee00056f7ae0f1836000d72d169f0004b8415600002000000000003e7e0002b6b4000ac2c00020001702b0510004b34551a00025c7eb55800100000000000142b00015c2c00000012df655c800096d8ac820004bdb400080004d7e00040002da900020f8000086260002b904000a7c200029ec4000b1c90002b2080008000,
   unpackInts 131072 33473 81 0x82c0416920efd0c5af54b0002a0c19054802a10001a0b69b1ec0002416e20ac5d7080003418320919de74000300000000000000000000020af1059e837207258001105e683f2420cbb51c000882e1123a0000905be82c841dd060500008830d77b38000906c02a8d000121575d654000200000000000008241419c04894000683504253bb97400068285416fb9e200006d80e0000a06f82b5a000211c380004000000000000000010578828409f08000c000000000000a0a41cbce0002421f0757400040000000000000000000000000214e1e85c000241763838c0004f1c600008000000000000420806348000482ad41b8becf00006000070b08000420fa00017a8480005e66a0001000000000000000000000000010523036e000100000281a000100000000000000000000000000000009d50000bdc88000200000000000000000000070ce8000400000000,
   unpackTri 131072 9 0 9 0xafb495fcabf1dfcb1272157e45d65a85552dfe555fd20d6c5b9407a9ba0abeee7c474312a8f64d9b227f4afa597afcf68aef22f9e997f5587c55f8d37e2b861485aaad99634c96cbc03415e3b2762993b5319ea245367d9689d8582331eafc8),
  (unpackInts 4096 1902 121 0x7746e269b6ca8df0050000000000000000000000000000007875a36b26d00047a78255460030000000000000000000000000007c474a31b0037c484c17300365f80000200000000000000000000000070388700275c7467f8bb500477c90b00276c76b85171600400000000000000000000076a71900000379b7d18ed00380374c72a0037a156d002997a290020000000000000000006f5a100028830016edb6a0023086ec0027b090e93666000476f70f6c3003000000000000000800750fe80034f0d290027bf001a4e8a58e20036759c600275e7a49100036967cd75800300000000000071e575002676001a72491002a3c00181534f0026f860a00277a7521fd0037357081520030000000008ed0019e5001b91e9400240d00177a7ac0027924fa0028240016fa3430027988b00020000008890018710012e500177e7480027253ff00224d0016d84e40027436b200200065d0010005fe001690001ae20019940018fa0014cd0013710011fe001000fa9001818001,
   unpackInts 65536 28413 121 0x6eb96e9f6eef701d6edb7070009100076f1b6f326f506e05000000056f016d9a6ce973fcdd5800056f2e6dd96f967065dd390005000000000000000000000000000000006efa6ed76ea26f6e003700056ef96eed6f456f8b701f006e00066f166ecf6ef16dc4dd2a00056eed6f31725700d7000470466c956bf2dd7b00046f756e396f3fddf200040000000000000000000000006ef26ec96fdb6e38dd7400056eed6f67ddb100036e9d6f1f6fed701d007100056f0a6ee56f0add1600046f0d6eaf6c56ddee00046f4a6e67dcfe00036efe6e97006a00036f1f70db00fb000300000000000000006ef06f096e23dd7e00046f9e6f3a70b100f600046e5a6fa77301009400046ed26e51ddce00036b2d7193dd6b00036d60dd6e00026ebb00a10002000000000000000000006f116f8ddd0700036f266e0f001500036fb8706400a400037241003c000270b2ddad00026cabdd770002ddc4000100000000000000000000704e6c6fdd7100036eee70a7dd3b00036df9ddc400026ed06f79dde500036d5a000100027131dd8300020000000000000000000000007256dd96000274a100a200026ee16e70dd8200036faddcf4000200f30001000000000000000000000000000000b70001dd2200017020dd3d000200770001dd7b0001000000000000000000000000000070dcdd8c00020000dd14000100a5000100000000000000000000000000000000dd8b0001ddb90001dd790001000000000000000000000000dd4f000100000000,
   unpackTri 131072 11 0 11 0x15f71388e57dacdb3a6e66afc39c38ce0167102afc19c394e5466fb9386257d04de4e729538149cbece6a15f8937659be0ce65670a737349c382bf0a736937239b70cddca713f391b9bd42bd2e70b538619c7c4e0e26f3337939c394e3795f8139999c6fcdfee712737bb9b7b4e13e72e9383f57e0cdf1270f939a39c654e1aa6deb39c29c61ce3de6edaafc5),
  (unpackInts 65536 32245 64 0x7d947d8824d600037ddc7cea00020000000000000000000000007e117cc300027e147dfdc89a00037dfc7db573fc0003000000000000000000007d4e76cd000200007df67a3c00020000000000000000000000007bad00017df97da15fe1000300007e0e7490000200000000000000007d94000000027e497f910002004300017a4300010000000000000f9a000100007e0a7f8000027d5100017d90c79100027d7c59920002000000007fe10001815000010000f21100015ecf0001000000007ba40001,
   unpackInts 65536 32413 64 0x7ecd691700027e7a7deb1dd9000300000000000000000000000000007e9f7f7a7f1a1aab00047e9c7ea87eae7d5f003400057ed37e377e451eb900047e9a82410002000000000000000000007f4e934d00027e267f847e511ce200047d557ea006d9000300000000804900010000000000007fd97f98060d000300007f03983c00027da6106200027de8080b000200000000000000007e40232800027de71dcb0002962400017ec07e3216270003000000000000000000006ac4000105c2000100007f091e0c00021bb80001000000000000000000000001100600018ff9000104e3000100000000000000000000,
   unpackTri 131072 8 0 8 0x57e45a4915f895cde86c52ba07a81b0831e78b2bf2241955efba77246aa95d4b491284bfc74561505698157e44e36abac75787e62b45d877d80afc89c13742fa2e2c8ca2e09f4672a0f1aafb6),
  (unpackInts 65536 32427 64 0x7e9c00017e8a7e97879500030000000000000000000000007ea9700b268800037eb27e28c9bc00037f137d640002000000000000000000007e937dd700027f02804a000200000000000000000000000000007ed17e7a00027e327e8efc1c00036f5d00000002000000000000000000007e619c5f00027f3c000100007dd10001751900010000000080aa000100007efb7bf500027de2f36e000200007e4d971600027e5000010000e9c500017d71000100007ef90001a0ef0001c762000100000000,
   unpackInts 65536 32865 64 0x80968016e2e600038059a1e7000200000000000000000000000000008047806e7f831d560004808690b900028029810f7fc9076f000480a1803881397fe51db4000500000000000000000000808280287e3c0191000480e98666000280a080312046000300000000850800010000000000000000000080beeeb100028006982e000280917e7a19e90003000000000000000080b280bf24db00038012f9c90002a1a500017df80a240002000000007f6f083e000200000000956a0001e1cd0001ef0900017e4806e200028edc000100000000000000000000000100001dfa0001201e000100000000000000000000,
   unpackTri 131072 8 0 8 0x57e4562095d83603087852bf07a8edd149836cabf229c9d1980856e4117d5f9121baa66757a0e37ff6984574d4dfda2f7fd1f7453bc60578ee4afc7a0f656322bc49cd7edbc6c5e560394afc8),
  (unpackInts 65536 24665 81 0x60745fff255a0003616c4ac30002000000000000000000000000000060856376000260d560c60002602d60e9000200000000000000000000000060a060db00025fda60ffa181000360905e43910d000360605f7c593a000300000000000000000000000061c81fa300025fbb75ae0002000060525c3c000200000000000000005dbe94f50002606189d800020000608060f909d8000360a922cf0002000000000000000060f5baff0002000080f600015fed60ca0002605a61db00025986000162000001000000007a62000160fb38da000200002c8600015df1000161100001639d1d9800026be20001000015c2000164320001000000015f8f00016596000142f600010000a2b500010000,
   unpackInts 65536 35167 81 0x8962894ed1470003895d88dceebf00038962897e889c87ccfbd0000500000000000000000000000000008963888c1f8d00038951894d89418b4929120005897133dd0002899c8a5787c685be1c3a00058917898588b3f7030004000000000000000000008a5f481a000289dbfe5200028909873efa0900038964f5910002000000000000000000000000892489638c8f0f730004896de1a700028937dc3f000289fe88b08bf22a4a0004848fef54000287ff88140f5b0003000000000000000088e0f03d00020000e1660001e5d9000132220001000000000000000000000000892089281b03000343280001fa260001000000000000ffc4000188902433000200008a1243d600028a570000000220410001eb8a00018b550ef30002000000000000000000000000506f00011f570001f1b900010000000000000000414900010000,
   unpackTri 131072 9 0 9 0xafc8b3002a72ea227456457e34b4424f497fc9578f4588e830f1fd98b2cabe429fa12603991bc44ca39a0afc86460ceb7e62977cd390a5d44815f7d3ea3a2b5c53767d13717d9c6b576a55c256408a25334a2a9ec366eec54a38cc6b3b8afc8),
  (unpackInts 65536 35608 49 0x8b4d8b2479d000030000000000000000000000008b398b498935420900048b6d8bb475a90003000000000000000000008ad9816e00028b158a0d815d00038afd8a408b7300030000000000000000000000000000000000000000000089e2866000028a7c8d6d00028a33617c000200008b158a417dfb0003000000000000000000008709000000020000000000008e4800017e01000173880001000061f90001000089800001,
   unpackInts 65536 26670 49 0x6838685466ba621dd99c000568296853666e65bdd3c10005000000000000000000000000677d66185fbad17f0004682729600002683066646501d17e000468e4cdc400020000000000000000680bd893000265c041a5d8ef000368130b900002669664edd98c0003ccf1000100000000000067870000000200000b1600016775d2f500020000000000000000048d00018560dbae0002285b000100000000000000000000d7860001d1ce0001d3b9000100000000000000000000,
   unpackTri 131072 7 0 7 0x55f9bacc153c93f4ea248abf12a595a2429986abf2284ff46898461527495b21a09ba85359bcdb9c755b257e45173a7d0928f6b2e8c25be6c20afbe),
  (unpackInts 65536 21141 81 0x52a15661000252a353a100020000000000000000000000000000524653e49f910003524256ca0002527452d9689b00030000000000000000000000005313547f0002526d51f78522000352a652890fe10003524352bd48ef000300000000000000000000518e89270002000052ca5faf0002527b5242a6d1000300000000000000000000000052a6492d000253151085000200005425a7700002526354eb00020000000000005263000000025d930001000052db50cc000257040001522856250002567100010000000048ab0001000052c272a900027c520001560e000154c00001538a8fb000025de9000100000e860001af41000155f3000155ed000167ad000158290001000013aa00010000,
   unpackInts 65536 28644 81 0x7035d7430002702d7012b64d00036fd6701c700d6e45e083000500000000000000000000000000006fea6fbfdf3900036fdf2a450002701370366cc8e0e800046fcfe40100026fa302ec0002000000000000000000006fa370d57b6774e7d16f00056ffe6fc36edf7155dfb5000570c0af12000270886e62df3600030000000000000000000000007063c631000270a878c174c6e53300046feeca4c00026fd8701e71c9d12a00046cc9d6660002ae3a000100000000000000007059d59600026fc6d8d70002723f71bade94000327e300016f6570c9ec8e000300000000000000000000e7d30001caf10001d0d60001000000010000000000000000000000006fde205c00027135f5240002d897000170bae77a0002d175000100000000000000000000bfad00012daa0001d8f90001d8e80001000000000000000000000000,
   unpackTri 131072 9 0 9 0xafc8a5e4abf0e92cf35de54c94c942ebf71ff757495f37e624532798d4aabf221b9f270bb4e2c8d25e856afb56e994ecda6c316c17a3c1c71dd5f2d472d8ed8536e68a9337a8b54954fe95c45614e6cbcd1dc69bf78cb0ae063c5d2a12cafc8)]
private def L : List (List (Nat × List Nat)) := [
  unpackLow 131072 60 30893 0 15 0x9b4190e110bd8846d2af8183b4ba6e64422cb9cb8d8ac5e51d230351934cc7794b2d1dc2156404e4a2c461e4a112349316584229b61873cc4d4699f31e04bd14c4c253b22e2048cd47e30401e25d016ffc97f057242caf18ef6486259aa9ab7932cc8f04473e27d218edc9c245cc72e7518efaf1f638ff1d4b174fcae6c54ed2b2a14fccc8105e8c31dee29489a3c44eb31641200caac45bf42e7597084c77d853f27e714954bf345fab2fe8158fcb0f463bfc9f917944aeb8613e307c16f3cdf0463bfcac11a488af4a64cc2e7a96efcc7818a2e32699b000ad5e5aa531dee5778b5ca58db36fa18ef7289664c32d9798ef703be543131df619a0c77ef38b,
  unpackLow 131072 60 30893 15 14 0x2ad1494be65fb30b914c5c90c4740c36ad907b0805255f230121f52cf402ae5938ab1fa3d01cc6f0731f620714e8815c7c244d982bcbc3858ec33af98795ce80452230d913139417854813a4f164e4c1ee53993750151b8c9646434428e354b0dc02671433414c190a5e6563033661c320bae6602a2a3e95d65de005a90392218adce5147427189413fe8d7044b06328596d98e56c845f3b6aa6188f7cf49552aba1b8e4ac00593233d597918c4a05a2a3d83bc5a8a782544c3f85958b4fdc66b793f0316ba8982e5a84377e9ab4cfde48fe99d5f0f09096e859fa28f5958e8b58a3fb32c639775ce68500ac315f93e94b77c54ae461995e8120a46f293495a0051279c72fe48bf20be2aa705df322a199d0cc99654553a9997860c02c6fae767e967350166818c36119fe98dcec53ea2a1e1b2210b02c40d31999d68cd8096166290494cf8cf4655833478995e0c46074fd87aba2f8cc7de760c43961c8f8cbba475836d147ea44848432f17ab0dbb8a744569926401a2fcb38474a2307e17a40f9f6f7fd53b89a6f07956931f38daa47d10dd47d6e4049a5660f8f868a232a81b2c2abe645dd2cda25794bbd665c32536374a4ecdc59d22f3c9f2c4f2a31600391c9cb59132e66b53cf21f87103f66aefa7fc18bd0fd5a6c4f32e39d746590c89512c131cc20a0e286b6394ea1a6894026a4e3b151972d0f8a931b37eed1bb4e58064cb33269e0fe69da7bf24ddcab124bde856103827a3df50e6274393baf1ee20fa608c5e373b4b72ca330546226ea50c94efde67ce39c81c2813048ada3233018dacb9232d4627b5963f8cf8e50dd26441dd24ee19176218e9980d0c4f27acb42371bf2ce7c280c737b39e1a4e4046ed839a3ce544a68686646bf81c3cd06847baf3d671d9d0eb887a5f38771d3c8ea34816b324321ef8e942bf74,
  unpackLow 131072 60 30893 29 13 0x6f91921f51b1471352c8c8c7c4dcf857006c1995b2d63d699a1409b187a11a4c758b260a96ed8ff9e6f592d6d168a8f23ab98936391ac2d1c9c503b29faa2081081e6bd530f814f2cd9d05d7d34799d46a208463203aef1931584e075e1415fa3294730297b131be96638b40e55dc4a1b9cb3cdef469ce33c42f0aceee074424ef3179e4ff2289da3524208ccd64e6f9c2bd516a90ed3e9ac797f98fd3889a4575027e59aa5cd43e60a130641a744c3bcc7f931e619fd58c2453093668903bca1f05947338019ec4b74879ab324b1a2d90fa4697120361572d42e650722c0197da4847e5ffb164701ddc78d659701998907d49f6e5c6d2fc0190fcc27c691a2ac69661ceabec5fb401915a95065c65b534d31f3c4fcb84f2e315a9aeb52d4c57c823f895b38e9a2bac141f49f4c4e61085c43efc221ad0c1864cf8d16080f47778420521ac1645cb6605c5c359c163f0b9ec5d05314c1a91164e0632948c1a0f3ccb0c7a7443a41c14d11125c7d441a9b8650e025b413802afdfd2102b73438cb9ea3106ce85553779a066a46d21efa0daf0f750b50e635b292f141c4a8e850ad445f95950c98a5b17840f96e58e9cc5d0b322210f509eb479cf3c539911d128a5b1b536b10204999243dd57ef9f3e0b1ee4cbd276f98d6c64780e9d206f96e4065c83c27287d1b988d51471a92ce020a9cacfe601734deb3f94bf665ed544721d634e82269f53798967a8d9b8b4ee425ea21b1131c467d3e941e32d065079d3333c18c48877c76363c15a23f2949c4be828c314d60cd9a87bb30c018f00c2365d123b87c161cb282c08b48131af3ccdca884b4a8aa1090ca9e7a8835899318d3acc7be763a6a8f9ce3f67cf936f020d5903506d4a3a54a077cdc5c7d8d356a1ddb8fb9d339a3a0217750de1c71e382fd995c91f9a8f963f91a7538d136786b2ef59ac8901b077c434520d8c0e5c6bacc368c217ad3e009660292a9b034f6a877612a0b990f0f3fc675131cc9d11a63c05ccb2b681a635c0e45d8441ec19084c6f27f183c832d6e139d895e04dbca68a0eed84e6431c8ac01cc504677d383f9cfd52806923333311f2e0c2974d6338a1981c4d92c85e7355d9ad20ed86e82339281a43d37e46a093dae216048e065aba4673275ed40be75ff307e22458f86662c74e4318444ce4aaaa637bd1cb49032a725da918151c8a2605a5a2efd1f6ccef9ee74b37ba2377921366c1b3f6fa159146ee6ca537ed227550294559e2f649ffa92796da7b4190a0148f30c63e73a1d9b934ee727c7aad021ae0cab0c73a73c76962218b287b353d6c1cea8df9e834e3f581ee50fd3c7b1238881d1a0e04e7c29537c9ea0cea688328380b9f158f82e74343c111ddf8dd427b13336d1dc0d0fdec3eb,
  unpackLow 131072 60 30893 42 12 0x11ba06b88419793fe8ea90489a3592202f0d25864913bbf1c1011cf67a0735959e860f2f099f437059e3a518f083a440ff199d0fc967df94f099713d1ae68e855f601a56ce85e695432829e994e43861673805156fd1862e69238fb9b4b0c01748cc230696410dd905b1229de13538b728874b431519e8d11de833a35759ba9898ea87ae2f3796e08d0f6836041079efccb706690c418badc211f10792b44ee94e51214c6fbf3c1b9bd790552941c3e0d1beb0f15e4ac531f59dd18cf7297152af31ba4ca9da799137b31dcdea7e4350521d2906f4cca0655b319016fa4a14c594731ef26c8ce4ba72b3427898c409180710630179e9f0f646711e3fc92073d123c815346fc158b0f7a08c004bb5a19bca3247ffd28d61fd41373281a06b6a23e30d6de53351cc017d61199478e83e361a1d9515e91153e30251c4ea234f59228c11a28cf6a4aac2f2416834c1c05a6b484627bece1067c8444769996ca7ce6e1c25481c1b0d7b49194274ba093cd6845d853eec9d9a4e6ce74ed3ed620034a3e658c039669ee6d2b58731964eb8dc00d5c07a8331f01eee4c2985b6e37049eb88f366a6983b7a95e08be3b5117297415f948b9c715930ef9b428c46e8d7c54b61beacb5ea86b63ebe177e8dfa6671242b99b39d165478813fa497e69294283a02ca53048cc3f46f2134eaabea10576bec6384e9d8c8b8588a513a559b214bbe67b734c001c4f0c39c7f68310420161499a661e3f531d706ac8c45b529a59874cad2e4957304ca05d14a1a8443412a1ece126a675432b561fe48c66e9a0e3d11237fcefa478ef32169cb84e0649a51365824d1924866bc0362f1fafcbb605fbc3dc59d798de58430944be9a578f378972c5126a19091cd88d383a379bdd4eab86fa3b7ca109b4c82e51bb270f1a944da88a58f3c0b94b3149ae78813040206113542605a4b061a6bcb0945326347f1e548aff279105537a2d1cfc8a70e237cb26ffceaf677f9490721c7d44aa71f333c299ba52cc4654d6d15967150762a18730769aa94c8f665202fc7d12e0ca24577431ab1845cc4c2d61f53a7164fce636544b1dc3939709dfc68793d1b1ee68b83456f53d6b169649c00575e1a6b9a0c8a2589b3a3c6c976886dba994248f10f17142b274622e25a2358a83278b8275ea5c84b7ae7e733efaa0818dde2645340d396ac4dac26a28885a998a172329c9a50ff92e04dfc2507c3889982f5250082f83bf8a4668be726a5e43079cded3d1aa2c841da97a00f65069933bf128400b64a627e38dea717cdc46712039489fb00d8046cbb3e901c728f884831738d29cb04edb674a8392dd8000a6ca58c16f7929324b634924f354d9716111429d5231dea8d09431a8e574c881e6b90a008f14382192b04d860624d37731ee992fd07f8b3ab81de1cfb8279eb55c99d680a162501f2f3f98b5ce8bc81d843039f0e4f6487a4f349499be68cfc5579236e343c8df686751403186c10b73470e734b49a87082f88d542b880d184984e3a20318617d0d41085eae34d197258ce9eaf08240d1d7490fe88094348d1a514d4e866b0383797d8cf298703839c61cb58f36c82ac3ce79f0a0fea13ed039a632544e6c27d8050469c0d4f838741b45c51c890e14e75703c2d98169227a7ad6369998efced4c5d8d34699b4a9007c956941d89b950e4a2796b356b2158cf3387b2634ee203fd06ea7cc63c6a1c6a4f58672583a11a0acd0a229b09,
  unpackLow 131072 60 30893 54 11 0x7a1a40c01d790e6367651391c2072cc3bc6e033a141eb60dc8e730948c61f550cd447a694656229c8e7da79843dd42290513da7e153e6d1f05cf3ac7a3739289cfc10fb08108468f1bd08ff2853f437c52227cffc077652e6419de4e8008c7b4000a1968b7d6bd703dd859798c5384bea240f94d2ca5ac5fd52868178d4e9d880853c6b1faa4f9647944313e96bc8ecce667937df99c99369e5cfc302420b1cd276843e47e197278f44064f544319fa18da267449471fa18b8edbc7d743bda177f9036c9e134972a04fd2ffc672d2d3313bf8f1ce7dc3381c20c4cd488a2374288a16350ca2963b35bc55a2899284e6a2a9b137b8a3ee5c2a36ef199e100568add392b9fb5ceda46b293ab69d844e82e6ccc49c6a28d93634754b2f9c9f3d4e57873fd424f1c6990596991b3b9395b0cf8528f17401c9d659223664884b8e9d86545c869a2428a9a635318c7a3d2bce1b6ecedde72ba3095987d8ce3888e34750a3f315eca71d344e918a96d77e5da1265e13890b43270bd37bc9a1a8c5406bf43ccb1d5a0da3c6df1331d1d6a8e2c4857f3ff61e1d519fc6733373a1b6b8b95c7108318c1fe9cbf6a80533beca3c40c4f679663c639da6d0d0c9cd925469ffd483346a5831e91d97d26567b1d6a3da29253c68414e39149f191021073e33f06c8bc8517241651e2f8eefcaa8e584a1d4d994f8b72466d0266716ee8a5f8630a3a781ef110aae80e145879b464fcc06ec946c6a245d0b7286cc4c4026128c4b87e3747079756502d4639d5a5d9ca14ece88bc538442366cdf2499b23cec9553d3f5c78283022171bc9a4457813e99a3494f5c87ca732aa23008b952791245ae9fb38d89684dc341c18e54e5a26ce8afeb97d38b0645d713a9c98924eb067f05313f9f610ec6475cb3ce0229ccf60c7a843569a266917e673fe42b09c608ee90787c3a3da00a4cdd29af7367b94f14d2ea832e3ab618e910edc64f66460a53dd0434703143529bf7ce7b27cec2e9e16914eb6289d52c3319980f94c6c5d7ee2a0ac1138077ee2edb9bde4def46dc7317bd30a4af7466aa2ff11bba4ef289ba532a59e5a4e5d45d15397198c59284a7cec42401baa88dd652d336b69f564d72860054853201590198772341c69c2c4fc0cc02f38c8a4c450686610639d497914aea265f3334622ef0d1787b6442c31ef45d4f86fb6221518afcd9e878333cd2b2dfcb1386a063d1398374fc807c9230f5cc9d0c602544130be97a610dca6cf43d681cef11eba7087323416fe4f3607ac13d29a48ed12f48b384f311d7e8fc8e58ac393d25fa93f1e4b2b5b252285d197e806045a418029117e95373dde21b68ec7a911e5a199cbb4e1d86a5c309a197c5256ed174139a16d809a44790a1e041f9ece93866f335cc208f902d876483c63cce2cc02a5eaf42269cd6cd34e845d3e332465cc26c943536d39df2526909aaa4a6d25a1098e88826238d1c1f4f6287c013c5d9c28d137a66253bf19d470f76eae1937e89a688b90a5bd2244ea0a98dd9e68ff2d7a1ccfcd5d8850382718a1e4e7626467419722620e6b0774d38aa98b08e0b6624d33f79dfa24a1e51913a39a7ee8ed5a8ad739a2a1b70a15c63f7301f27eb512c48b60348a1d67482b842a23e2916f6453c090ec3faa9835d12288bd52a0a8c6d0b07c4053372c1aa991218682230089944d32f894e819e419048ddc2546f295d18d24f49470e250f615290d92c7ba6389d19e44f91e75e332db9ef64f69514332af1258f0e7388c143cbd255e8d01a5ce849b41aab0cb32ab3d2d4f21604f7ec7cea3e709d11cfc20873537d718734d7ae78c3348e970d12160754140449f59115e28180477b1c3e509d86cc244311f6c4e25c7d4f4b891fab4f8147911342f1d9aceda471ea396b1fed0eafe708d335220434e7429453,
  unpackLow 131072 60 30893 65 10 0x39fa1cbe8e0ae68dd39f89dfa8e1488c4f31749cfc0c38a6c8336619ee2119e472ef3eaba7864f1b0b6ca3de121204f9926a1041b3a45f0e4de6c0b43c0a6e9cecca72c444fc9c3b92be4787a37952484c820480c93f0a97751373e42742f389d428f1387b3e4966d4adc95ee3ef22b6116210ae7e5b6d2faa9bb68f3ce8de33a6e1a8b0f074791628279d5b0cb5e7eea3eeaa5314f5b888dc36209f1151006728a2be1a3aa8f0dc94b63499211f0d2925b7340041bd64ecd4547d3e9b27584a9f256d32f3d1fc0cfc707ac445af958e5163493be37e71c800e6f4601335a4988e90398de7c317d1955cd56f3cab36b1145bcaa3465b232c899828baba6c41431a9edb1070a7c9044269c7d9066a714030db9fdd4a1b88212370121064f63642333e31a06ccf4c06d6a3ecd29da125cc7146528d1ee6cf6726890424b1694d08fc88a14cc21bb1d0e7863d33ff51de2d51549a3f351b9b958fc886e0e36be1fc828a842b4c2f650d38c6cc04c2923dc8f7f4af1e534b3d4e1a6d8d6f2806b40b31c8fcf148754c41249f9f0e4c47dc53e0f1cbd8f6fa85b734a61f3a50dcc5ceb3d9ba2240bcae65785575a00f0de24dcc22017a258c970286942a8c2bdccfa7e9b793897a246cabac8fbd4171123d89a64b89939b7163a108d06d82465207b2800001fe02aec8e75c7d60648729ff14bd4ae105e0540631284d04b67b5b397ca7c84bbb6723c3a3f984e4e17c6af83fc0a15652226766e293a1e7c1013476e942b59b15919ba8f184ab69a8d8dda0828e26f19e8ad01904e1a465ca8d4ced6874bc418a999d0ea9c7c303a129d85931fc85e9348511314dcae76003f95bc690ce0e7983468399b30d658629042511421e8b5e6333336f1cb94d7ac706e2e6822b64dd60682837659d750f82269f230e99943d31a4821c34761e0d8cd4c7ee24234159ecfaee5f423c652a2dcc4267883571525af0f534832f2cc5161549dcc8fb26d7812e50b460679c43a3955fd0cca5b4c6cab1432cd6cc7c1d3b312014d0972824a2f6fa0230e4047928386e1f328c359372a35f794ce0c5d48b4e3ee09d87cde76705232df9722d2e5c5f8a5110264e8f6726e79452e1f354cd1a5ed32b691a40948986e0b31e8a4f110e1c4c5a42a718ca9434881ff60ffa544104fe86743eb9240c0befa5ad73c561466c90d829e82c2caff74d32284df442ba7c78910c6d8c38fe9bf4cac6869de369c189a0b7527665854b14ba8d57e561b398d20534fe2670f343b021155091478733cc41f9d8e98277bf37d59d30917626718543e957e939047086451399b50f1da695e3ab99fa64f8cc8c5a37c91e55509706e543ebc98eb4f8bc7038337c1dbccbbd47b9434aa1fce4e596d2b71fc81ef64c0ce5df1385f1b360f4848c3335d71e8ecddce75bb2ea7dc084d13070013ca2a1b48f2aa76133cec9c4c4f9e66070357516d3d300a7d6743d3a3be90d5499bf40cb9c02c883c4a3322ea146b4d33e6e2544f99f474e2dc6eb0265c909807ef68db92ee81f97d15ba9ee137f9212510d3c6e9d35b0a606101aa801843ad218b8dfcea74b358ba074cd90471f72bec1c310e39a706b389a9bd768ff842c93a811c780ff62927b40da23818f18a8a76424b9ec3114da703f46f39ccecb52a8e2f3936a0b94ec4e6d9941ba1bf20d1a27dd3327e9e02ccd4676b93c8593b8d3c0a6e8b30439cbf0b9ec78644382174e10d026a86391d20724d7ec81643f8822468fe5c7b343bb1a2934f516775240351d04ce0c26ec736e49cef4e5e2a768,
  unpackLow 131072 60 30893 75 9 0x402714d94f1847d273d0021744e5e6940a44c71e0acd2589e753d459cf8d0e146bac3c859e420d3d49ef45fbc280f0e2ece5ba22fa20704f8328f8c3555a7234ec2079f54185a1324c49a9f943cfe957d488a6bf6b32ed0f61c8f565ba839048c814416a433f37710efd496345658348817720b4ee748b31361a29566847bf43dd11e785044074fe329c1cad0cefa68ee36aaa07f4a8a87046350f1cfacb22a797636a2209e0ea4c894e44d02530cf8246c0d46161364d198c4e5a482420d58e9d893383f97248f8f78e6dab343bb5db53d0a949e373da4934f454868c248913aca480042c71e010dd2876c450d630a897b54c7a6683d2c7a1c304dd56893135561c7a0f09c72973f199ef24e56a727c3e201bb18dd2aa4343f4b1f26cc90e7cf0367418230e7227b5064b42747cbc56a49717f7222007f3c87b7424528d64965a78c728de967d8e3009c3d4b008dd2ce5ccacf633aa920acb2c4573f447387e8c068e413b28d10e254a0c84526310f94c18bb7464622da21c0a4f0f495d4456ea1a48d9846db044c99aab90d84805c34ee9e3d8c6ac6291418097ac507d47c224454a17611d46bb9131791aba12292856b47c51ddccf9ba5dfc3e8e28980c9fe638d322327ac93342538139421de28d68c83984af011409354674cb3dcf97afd0bcc6c813ea7d23dc900e47e32e3c961e0e58c66d132031cc2cd0988a5a3be41d654e0a2685b451c9c16923467b3738569f83129188ad544ce1cf40c00681263a361b750dbc27dc5477c98de8d9046a9149e822484d4d679553ffc1a1bd061258b4378510e5cb7905fba444a1b1d0f4527fe75a6e9b3b4ce4a6d362a0c9ab3912887ced42049c748f75673bf3bb31e1f4e7e15c4c3a511675cdbba655f389b28dc4e5789aa043c09ccf8d6aa5aab477f9f2991a2058644540a1b9cd83a5c14291a23705c26e5dfc424aa1d4cd7084cb62fff1c7fddb8a5a266103234f4c41477b2499e99bf4d69e8853396e9f690aa0455d13d292e874d8806c2b449aa14a0780460e93d891c830c1466d1a363416004b6c262e470ab1a024f31047cc363698834f0f6693b3f7fa3870d08c9001322323c0109fa777635ad1f4e4f0de82dd436599258b62c6bb03f43a5b48e3c65f6b413e180f4d9e4a50c38fb9b424f56e8a0958109d5f8fc24785244cca16bce8806a7e4faa9bfa59df46e613fa71ce28d3ce8c894f9499ef0e426696ba11516248c1a0528c308617abcd86e71eb2d0b22c30e316805b354ba135d024e767d423da27ad11146cba362d26108ce969a07429318cb07ff245e21e22993e5057271d434261bad8c6068863237c964f8ace45cf8284aa414107845bf92fe71897cfeca3f343367219bd45826e283a9a1d040f894686433699e47109ba870d338d1b2110da26e9045d09c5e2894e5c6441831d895031281073a4920c78ef467f2d3cc69e938e7a66e873d219bfe4ed82626e3bcf29029177a82a12cac9790cf02679d042cf9be18bf5e70f23413180c15b7e719c41799cd3cef70756b38681a069422869e63811a0930b7d86f9c436d9cbf0ca78819037ee1b0acf11c6f2a3d709ba48e6806f9439cf9ce40e6148fcf,
  unpackLow 131072 60 30893 84 8 0x3b779f134ea1e7a503d8f1b450ed30771f3b25a01b4ddec5ba848d49c67ca690972025899cc410efc7f683f2b249a8cba07a183a9d196d8fcf09a4136b41ececf2e46a453f961bc60af8670603ee7c00111d728840351621d94d50aa8e038fb1914a35503bec2de08d9fc724c5e4f218c12854c34467da2c0d165fce1187aa4474396ef8eff68b3b3fa49d3acdaa884b14c681c86cdd9a9a1d39461fa2109d08d7a3f1796b90b364910359d49c908f902dbf324bc1cdf0e0f27b7e3c8497a64e89c54d93c4f1dbe4cb00c1f130e01b48ca23ec2b71e1195374a5b23048374f8f22c012c3ede31f00d7cc98624e8b2b9a94318a75a7e1845ee177ccd20e89b646c89e19cfe7e79f73ca3a0754e21a6db347279e2d4f75c8caf390198ec0c1f4905046379c2150a74b883329a1e48d46c0644d56359882908ac6eb63789a091912aa69a23f8e9617db4bc5f313177a28409d0c79d9413b1b354e0587120436d8f2c0e954607754024ebf493c658fd25369639ce5fe5eda27031768cc2cc8a67451315b6104b46d133d4d9e05cfe8688bc3883184e8ad8086074339137ecdabc6161424d1f47cf36081f03508a1d44f3e86c523853153b0d97a695943811b68c82707bfc3b4234740b40470e546a8160f0ccdc68f636aa9d938e9ec69bd3adb98705279a73b6413d9e1caa39845872a8619924cd627d3935d717c30b4a07d15492d1deecdf688c834a4813e351398733d37171c16533347c1345559c949285c6ac332419f15578f67aac2cafa4b58d34a756d46b71f0e581526ebb55d2a71f0f5626ff4313c99ec8fa185c1841862135462663ced3ee934728e92c69d6510e253f8b392a664397514b28c20c551a372a99348b4be634f88f01647ccd06503a2fda221f8fde678a2443225338ceb073c92b85a35c1080c8c9a3b869aa98f3267ca63fa11e384f4aa771e40f818db56be64bf643e89c998f38291c8320d9662cc93c8dbf285a94c5503808d4e32cb226d4ee44824b3dc12046d65806fbc426c1ac08ef2475a77a1416f80eba075ba9a9d91a78b6086481284516fb0cc5e86d42f9921decda6479093d66a194505747adf298721ca50b58589f3f0914504eafe6c9037d013790fcd87895442d9c184a76283ed249b1c4d0e89a616f5b36a0f80e276a4f0341c1a669076c54f23c6799091150c815a3e5f16654ec6e91b34177a1f84f74e5a4a51831d9acc33278fb3914570cc93425ed02f5f18e74f210717532e922d40e0f86d3a373d1e260c60e78e83d811ed650966749e38521fe95079877f840e1a89f0eeb273e146b298380c8fe7cc43c531b980d24c65e935db9ff4159428de43bc29c019354e7483404a207f50e666b0b42f621811041267df44261ebd0dd3288052e8b1900510aa6a9538341d314ff847c2b33181e158e56a9164,
  unpackLow 131072 60 30893 92 7 0x2e931f310fae8795c41a19bc84bace84183b309b26cf34895c63ceca3f10c9be68bb3b6318541031c83824e2f213c0eac4771c452727f34b188751830ba96b60d5de6eda4662202d4ffdc82ef38d12fbf96730934d246395ba10e8a6fca3fc2a341a6ece4c47278292aac92aa540e2f6e98374b25654ea5b599fc40b60a6bf23c68a0f50eaa07ca534d69d400f01a620a40291b7b923468aca2a66238dccc6262cd3cf32803917ac88aa4a0ba1bd0faee89df45029f0ccc71c6b433951b0a41069e6e9859a6a42e8c98890c640761b9a8d0aca8033fbf1a9c8e38086c2442cb30b901847c7643341c090ef2c78ae412ca140e90ca6a8339ce1fb09389c7c9b3dfe9f604fed279054a649e49cec1471003a731acdce1e8815241019e740fb9069ec33c6a1fecfdd08f6f49411b6f915067d3c45012d6c1302c76182be099d54b7fc88f842f81509cc1a2777636801748d1a7c9dbe5388a4170f1d27dee341ba41a5055e82382cff9f6010aa068bf4338a1fc4d7676c7b31c69a838d4044f673f92224a4f41e659e2eed9987d06025d8b496d17d54a99452063d4024938ff34720522622736531e8663544b520510cd5665c444c21dc1dd12078775bcba7721099e80ef52fd160d4acde57b53f501bd34b30c479c397e283b0e26e71a34b882464c86968e0633219b7b4e27655523634167d0b4305c4f840196334ead0524f402c1ea74dff486c638531dfad00c6713b2f0523ba8bc0a91134b61a36d1470e795235b0a3d8d100e55ab3de11f0e544ac78673cc4a1f7d013c766750ea9ebd8cdd4728331361af194f0475b22dd8974f0fca6623333b417c40fc44bf22362f18d30d5bc7aea34d71aa60cf326bc73f199ce88f26e851d38ea52c24bd0a881d3a5a19c0d19a07366442c9d3f8ea64920338719a2f0cc9068c4355a96e0123c07e8d494c18adc9b0c72592bfd10880e3be41343aa09772525386b3816b19476c8ee06cdb2eeda8608f5a057cd35ff943810cd060a6493b99c4517e469c6499f9cf88f34687cc28451bf94f7c46a1d32b79b1f0efb05d2e40f5a17da6aa2574b47d31c84906d67ff03e63a36dcf2ca813536a09d274f32e7c643f282230ce4907ef54623284d0ddca6c622f019b430d69060d535911c6d0b6be7bcc3a6d1c489436278d63d459b540a60682f83d949a0f12020761733ff9f574c0586c4143ef2017ce77883e53b959f690e98a6d5b37b31e27cd1f07a7b39561cea8dcc0a46e,
  unpackLow 131072 60 30893 99 6 0x473712238ef8a82a52f309fe50f14890c955b89c55d01c6959e3f0021df54a7a7d863d1c1c0388e0e7e154dfc204cce77700b81a991e1e0feba68cc364727214aac07d6628f91edc8fd427f903a4410df0be52ca622b709721cdc6e507a3fb38c14c65da3f1037b30f10898385a443585970c0d8d48cd0378e96bf0d59e7e1b3c099c78ceb7c69b6437218fb8fb6084492b1c19564b1ce702b39a2211bd029e5f4a3e1f1c411259478544266a14e8aa2e8d1a31bd2581cead0924145411bc8cdd56620b3fb9a6ac0eb2283c13cc9a56ad508e73736e709c0b0cde2b53037781ee5d079086d2400c1e050f3e077ae3e3ca4560dadb5bda360717e48e1a687624dbb96298e03c6fd92c87968490fe06a5b411e976d0c41482122b581eae8d7586e632f89a51f9548e71af3290232a8d972375d372699fbd7a2e9cfa69a031914931670dd3e17a1d4c75826f0b43772300475906a313655ada98d778794055c59d45ca1ea86624bb81bf3cad3e560136e399c88c95a789487211d028fbd65c5b35c21d8c0f108791d4054a2700e0d484cb35d29f310d1167581411c1da0cdd7e684637889cec0f7849ebc3e6498db10df2889133a026608c77e7a32369e24facea0679e13a5518b04cea472f22e9824580e66e60f334c39fcd5ce7c4c822fb79a7510a8c91af47d0207510eec7c44af36994e0f72a6dfc399e1ecb8f2668d72364b1b408ee7858d32a5118330e462830b5978a5310b79c754d30981aa64fd3aa1f345ee18a9c99de759527b19b27cb2303d4836e899b2105b85e432db48f7a8c2aa57631a7a1fbe9288067b72b271d899306c38c0385fa4504e54069b037a01c20cc68474203afb98304d462833534a5182a8feb87daa346e1d00a57fc713f42fb224a8f0ec8ad24234a0ce8ec6a700139d99f64505b86bb942f11f4ccd1826dea3c6f26ec0bf2a892833339e77cfc425ffc39801c320b4a46c9d4719a06f920ce77134f30a2698f6cc791540b81c9412bfe6ff02b6b1a54cebba805943631b964c6568cce3cac9ae44cfdc5f0837221b390e5447c873184a1718eeb889b6,
  unpackLow 131072 60 30893 105 5 0x3ab51babce3e6653438a91a45cf3aa82262d0620238b8427d0831dd1330d18c26ce8351b1e014cce48f1c47b4a0d7cfaf47fba43aaa10dcd1f4a4c928a021154edfc549a3ae7a205d5142603e3d0a22eb0c388868f415ca9e151c9a9bb53a2f8f398fd9882a04c16d1edc9a4a59a223a61ed81448e5c85309598620b9766ec83ff61d5b8ff3082ec417d23ec920d270a73f9b1354500fa3ecf3ed4200aca8767e1b2895a2db13ea4793848b19d478f4883dd2331618d9db66e8b855f301e2cce330924333269ea48d826560a4e1da2d506740523e344b342f4c17680b255bb9b0387fee77e5493a194fcc670741931d319874e9c46de67cdc15f24d92a604d32ce1e4350d0c6f6e418da4bc8ac1c809c3d281bcb88b9e6f1233e123194c66082c03d50974ccfcc46243335d22161013a75c630f41d58d0e229f032a879b270f4ba8e0841eea1af54b8c751b490f26c9cb7b2638e48e11b3a9d5207240304a9ceecd676787860c715e44c4b27f86a18b987b0d2846df72eb41ac54c90e7fe1401d20f70f18c78813cb99c8e8dd5c6a793dba1eebceb347bb43c2f16f6881bc77363aa81ad25498691cb4746a03510068895543c2956acd98a75f658921e545045e7d3a3f081ebc503ee7505322f225f0fd1aacd63a2d9e7c4e2c284963ea31ddf4fb4a6eb751121c0f4ea38871b3cd6d8548c69c651632469e3d53274810b40541be45092c86eb3d66a6e50f5b281c538ee1c678e86a799c4b5a1d28cf1da7c314129253b8dba671ea306616e88d6e874953cb51b394a9cc65c72d3723259242868d849ec1bc40f46676d6436fa1edd01a67137308fa3354c454795243e71f16cd0a485ba3d4d1b0a4f4d070e83b0b9e32cea48741737771c8b8de14a061,
  unpackLow 131072 60 30893 110 4 0x3706a429cfd7e749e3967a123cd0485730332f20be91f9e899637aa9f8c0e1e08a9c3dcf1a6f8ee0868b540639a750fee26ad157672b424baea6b54404d96904c09ead9d37e11a504bafcbd1633289c5a94c8479d2693a1ea189cc2833e314b200c4ddf07e972af3a0eb0ea04689b40031ef98eaad3ef138ce98144d51c425736c2a03fcf32479b6464a1c238f432785637f49db08eb087eaa3f4f24cc10fbab7604eb516710e2cc64d83d7c25fb1230469364ecf2d37cf3acaca334591aaf9131c890536e71bb9504048614466ea1fd8d02880f43d351fbfcee86d1901faaa0ba4aba06c3e2b519dd7117b0896f36a5a2330efd45df83f46d5588c0b469363ad29c9b0e0029c6f382a1ae25172681fc4eb8a084d58c86c2d37b7a7320fbc08f0346f497b30aad67aea2ded150f91c4a5eff31d893fe11a208b4914fa9871cac2c51b6356ba53d9361c7ba82e481d8898ad448b43b619973d25005a0736ca9a0a0e1f4948d25559e30cfe94729034bf23f9505287c18508ca2176551054df3e6c9aaf8fcf279b6363c9eea8e56a85ef33479c0f0eb087ee1369d9e65538e477d93e9d22318d4688546390b998e0ce1e742d41d91af80f6a6656331d199fc935c4765446db9d384ecf88c8035171e1fcf55a7e94334c99bc4cdd078264ccc1d884fce4a64c3adc9a670da806ad339f39f448f91e7d503b48211f8cd2ea8e2,
  unpackLow 131072 60 30893 114 3 0x466a9968ceb8877fb3c209c574ede66fe03b8ea17a4ec4e7f6344b521b0ceb3673af1928a10f13f60500f32f61ebd0f8e06078328c97b58e2ea42d7604da62bceb5a6af93d191ef80f326790740151b1cc91d2808f3c50b61252232671b45e69dbccbc427ab640dd1bd3cee6675e23b93a0fc4f9827a279b059686cc34c43aa3e2f1fbecdb8c71113c8e1802cf8cc83e044089ef00f7f4678f3fc2a3461612c75d45ac01a940d5065461247e1750cc87a8a5d377727aa4d9d67dcd3829874086c7c59ea2efba1a3511dc54fd28829b9c147703f3f3f56a9be509dc826143a316d60d4645f3e3fea1f0e4f88c90453a731c45d678c5ff539271c8ce4dec5f1235c52055cd99e79353273997c0efb47cff38671e47d149e595b39f31965d1402737634709e5ccaecc7a37219e1b734e29682f53fff9c044e32c679f3c16208951dda80a036e5a0164c7fc83033fc8a3148e4808f523c6e1b5e0ffec85c84f9b9d764e9ca709a32b21d890f15e77713ef31f88cf4d0835939941cf08ea14a5a6,
  unpackLow 131072 60 30893 117 2 0x39df21118dd6e6b4d45cb22b45225a6f7136421d4d13f4680e033a11aa68dd4e6c0548269e378fa585bca2f4ba11315af876013a9194cccc930b474354820370e3966d862ee41c76d19ee850d521ba20a8ea6273fd3d9c1d56da90872592b4519910e1da6c533d071b0b8f5507925a99e9c314e952602237bb180c4d4d66ad139749eaf8f47e714b388da13550f88769c42b6a0cf4e07871164aa81abb0b3807486342f1dff4e96e62d130a7204e4e3c67c023a419bfa0c49e792e34bd9cb05270a7d2431991b368c0cc5a5a407e9ad4d1d5e7b813bcc9e868dcb07c7849829e6ccda9473fa46109e620ef1a73a438d49cf84f202714032df9fcd0e008ba5b,
  unpackLow 131072 60 30893 119 1 0x3943a2951019c83ac3e6c1ea94e4ea7c3c3bec20378ebea700b400f18a38c87c709e3b769edf49e2c8c98363e1857cbeaa573f41529b6d0e2b262af3dfb1c9f93aac6880414c1d0c4f86c821f3e511a121036c809d42529c5c8f1e47dd24cd61ac9ccdbe5b4732379c700f5fa7eae3e93a006cf50670c03bd720574c5e0a313]
private def d0 : shiftOk pts D 0 = true := by decide +kernel
private def d1 : shiftOk pts D 1 = true := by decide +kernel
private def d2 : shiftOk pts D 2 = true := by decide +kernel
private def d3 : shiftOk pts D 3 = true := by decide +kernel
private def d4 : shiftOk pts D 4 = true := by decide +kernel
private def d5 : shiftOk pts D 5 = true := by decide +kernel
private def d6 : shiftOk pts D 6 = true := by decide +kernel
private def d7 : shiftOk pts D 7 = true := by decide +kernel
private def d8 : shiftOk pts D 8 = true := by decide +kernel
private def d9 : shiftOk pts D 9 = true := by decide +kernel
private def d10 : shiftOk pts D 10 = true := by decide +kernel
private def d11 : shiftOk pts D 11 = true := by decide +kernel
private def lOk : shapeOk pts 32768 60 L = true := by decide +kernel
private def s0 : sliceOk pts D 32768 30893 60 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 32768 30893 60 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 32768 30893 60 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013bbf6 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_of _ pts D _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) lOk s0 s1 s2 ψ hψ hmask
end Mask13BBF6

namespace Mask13CDDF
private def pts : List Nat := [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 14, 15, 16, 17, 20]
private def D : ShiftData := [
  (unpackInts 32768 5588 121 0xb8695bf2d74000c00000000000000000000000000000000000002be855e48a3000329e8595cc1980030000000000000000000000000000000000579cb2e954e2e1294a400295e32c644ca03cf80042ba46ab800100000000000000000000000000000015fb2c1455088e800042cbe55bcbc72541000800000000000000000000000000000000007f380012bf64ea800115ed2bb2581d34600042ba059217a180032b0057f86270003000000000000000000000009e20001000056bcab00ef600065544a641769000656ecae305c400065744a6c131300060000000000000000000aff949300045688c8080022bde42cc00116810b420008acd9037000464d4db280022bb05738ad700030000000000000002d1c0004aef122f00044f28452000200000004cb800012b845aa400115d529c86ec000196032a344fe4001800000000000a0e00012c831b9800115891fbc00088660001348e0004b029e1b00044aec41d80022c766014c8500032b8256eca758003000000013ec00012dea8af400115d82c2e0008b6b8001417a0004ae1a09d00045afce57800225900ef0001111736e00008a8696e8000400019bc0001255e00041ef00012fe40004f1b8001265c00049d380012ca60004ce6000127b40004c658001,
   unpackInts 65536 28835 121 0x70b470c670466ff56bdd6c84682d03e6000870af70d46fc2de0b000470bb7053714504040004709b70c26e4d6f7f7516026e00067084710772cc73d0e0cb0005000000000000000000000000000070e06fd50046000370947373dbfb000370a8704b70ae6d1603cf000571186dcb6f3c772103f0000500000000000000000000000000000000000070977025e078000370b470c47fcbdcc4000470d37069717dde19000470a1705b70a002c900047059709273b901b80004710870266df4006700046c426da2759002c6000400000000709770c3710c6b036a5566f703c90007000070ba8426dc90000370a270c7dff90003706870d90125000371ef743d034e000371056bcf02880003721174b00074000372f87275dee9000300000000000000000000701f6ee8706971a35f5100000006906ada92000270d4dbaf000272a3d89a000270ce061100026faadc410002000000000000000000000000df7a0001e12d0001de280001e2110001024500016a5202320002776b00e100020000000000000000000071496d9b6feb6d7b02620005706970467146725901e800050000000073d5012a0002008d0001000000000000000000000000684e6a9e5cdd0301000470b070b76b0b025a0004000070ca0383000202b40001000000000000000000000000000073bf6b57023a00036f64707e026800037416dd4a00020753000100000000000000006af5024d000200000000000067360291000201f10001deec0001000000000000000001eb000101fb0001000000000000,
   unpackTri 131072 11 0 11 0x15f7f3bb157d84e1e260e4af7a9ec04f83a75f2afc89c3f4f3b66227327d574dccdf679af3b8a9b034ac995f5538169a144ec1a648737c69b79abf1e6b1b33c59c00cd5c283cd329f9c37abee278931b3a9b58ce3c6942d3a579aa14d1555f853955a2514cda266d141da9747cdf8a68b1378957e0cb29a71db35719c764fe5a717b37c59c014e3f670f0afa8),
  (unpackInts 32768 12663 64 0xc6357c380020000000000000000000000000031936314c528000000400000000000000000000000000000062de35fc00131a767de000800000000000000000000000001650c000b182632aee0800180000000000000000006d9a0004000318a63a6a354001b1826338bc1c00180000000000000000000000c53580f0002640ec9824f200036314c3fd4c880030000000000000000000c599f3a000263309474001345c957400098c1ae590004000096480010000000007b0001802a00055b58001583e0005de10001,
   unpackInts 131072 34223 64 0x85aa6b02800090b5c85a073338000c00000000000000000000000000000216c5e522000242a232810000485d06ad380009089af2e900012168c0f88000242c9c4900000400000000000000000f5ac0000800000000fe9c0000c12c0000200000000000010b6485cd44eda280c32b6000542d9a176109c484df793c8001400000000000000004000000000000000010b9e950f4c1605970000885b842b021109e90c000400003c77800020000000000000000000003ec01e6502b8a000343c7a0885e4b800036e6b000040000000041a7bce2c0004000000000000102ea193d000130a580002000000000596c0002f3b200008000000000000,
   unpackTri 131072 8 0 8 0x57dd58b355f915d039637abece0c9398fbe03c2b9eddfff82869a1c4f4795f673ef19e02753027a6f270f577bdce1a139bd4c09c034d60252d4afa6cc9c35f56332717fa9b8c4f3927b3aae6b),
  (unpackInts 65536 12113 64 0x2f5a1a43000200000000000000000000000000002f8d2bde256400032f872fec000200000000000000000000000000012f37441500022f432f717e300003000000000000000000002cd5225600022f006f9300022f7223b600022f842fb500022f652f8314f400030000000000000000000000002f4e29d1000200002da300010000000040b80001225e000124ef0001300918da00020000478d00012f29389b00020000afda0001359a000104e5000100000000792d000100000000,
   unpackInts 65536 32394 64 0x7ee57e9c7d1bee6100047e927e9a7c72f02000047e50982200020000000000000000000000007e577d7ce00300037ea77d22e2c400037e857a5fef9800030000000000000000000000007e8c7edae82000037d09e4b000027e7d808ee52700037b9ce9dd0002992a000100000000000000007ea4dbf700027e8922ef00027f4df5fa0002f63b00017d923de7000200000000000000007e5700000002fadd0001eb1700011e3f0001f556000100000000000000007ebaf1220002000000001468000100000000000000000000e3130001000040710001000000000000000000000000,
   unpackTri 131072 8 0 8 0x57e44d27954332f8dacda2bf1b5f674e9e7b352bf233a08fc0fa6b7d94154dbf5e10900dd37aed1e707cb57de7437e84d73fd28bd643ba24a48aeac80a268b8769451d609ef663baea6c0afc8),
  (unpackInts 65536 28225 64 0x6e422b230002000000000000000000000000000000006e5d6e732ec200036e5c6d060002000000000000000000006e528710000200006e676f5100026e2f5c0d000200000000000000006e464ce800020000000000006e286e6d6e29511600040000000000006dce00016cde6fd603d8000300006e1865d30002843c00010000000000006ef900016e766da70002665800016e2a56f3000232570001476900016de86fe700020000188900010000000000016ee80001000079e3000100000000,
   unpackInts 65536 31546 64 0x7b323d0c00027b1a7b3d7a01000000047b2f7a0f12660003000000000000000000000000000000007b317ba2d223000300007b2ee4e000027b3e7c6101e4000300007af96390000200007b417b3c7cdc0a9f00047b36d49100027d50182600027a2419e700023a91000100007b857b5c19170003000000007b417bc216f400037b03e03f000207ea000115ab0001f1c7000100000000000000007a86e3fa00027aea08430002dfde0001049f0001000000000000000000007c00087a00025f6a0001d5c200010000000000000000000000001104000100000000000000000000000000000000,
   unpackTri 131072 8 0 8 0x57e45a6655f91125dccfbabf0a806359799932aae1e253d7410b74ad502d49c320afa1df55c2ea26d421b57e45af568bbf5ab091c9bf67e31c4afbebb5846126074150b8a98d7247688b6afc8),
  (unpackInts 65536 28054 64 0x6d7f00000002000000000000000000000000000000006db87b2400026d6d55750002000000000000000000006da569ed00026d526de0000200006ded6b03000200000000000000006e070bbe00020000728800016d8e6d9350f200036d716d368636000300000000000083b1000100006e0da2f000026ddd733b000200006c7e00010000000000006dab4323000268f6000142c300016da9700c00026f6c5dd700025be400010000073d0001a957000142e40001728600016f540001000000006bf30001,
   unpackInts 65536 31782 64 0x7c34e65400027c2f7c1c0a530003000000000000000000000000000000007c377cfb000000037d247b29e07e00037bf1152d00027c25268500027c25d43f000200007c3a7c1f7cf0f856000400007c9d7b16ed0300037c2f7ab1d9940003f0e00001d0f10001269900012e7000010000000000007ca47eebe58000037ca7ff2400027b3fe83100027b2bf31c000200000000000000000000f0be00017bcb189e0002e7230001d94f0001000000000000000000000000000012e600010000000000000000000000007e9df5fb000200000000000000000000e023000100000000,
   unpackTri 131072 8 0 8 0x57e42aae15f912ee9867d2a14f0e8d0f7298d7abec6b46b53d7b255cf04950095f66a6834079df16726be57e1d1bd6bfa5787193ec55773a30cabc5a75550ecabf751f46a118d531e2d5cafbd),
  (unpackInts 65536 28209 81 0x6e2d6e566f800003000000000000000000000000000000006e60706200026dff6f456e77000300000000000000000000000000006e0273d700026e2e6dd36b3e00036e396db2711500030000000000000000000000006e446f29175100036e43145500026e3604e700020000000000000000000000006e0975de00026e27a76600026e38191e000200006e306e9e8d17000300000000000000006e5d6eaf00026da06dd400026d256f0f00026ecbc97300026e2b67d900026eca6e060002000000000000a8850001224e000166b100016e3f6c6e00026e296e588ef600036e6e705d00026e155ebe00020000000072e600016dc700016bc900016eaaccc500026e1800017218000182ea0001692400010000235d000112ca0001c4d8000100006d3c0001e0ad00010000000000010000,
   unpackInts 65536 28553 81 0x6f276ebc6d936f306a4dde0900066f786f4e6cb871a3ddfd0005000000000000000000000000000000006fcf701f6fa06f0f70f5de1100066f7e91af00026f99af9800026e3e6a3d7028ddf800040000000000000000000000006f2e3c4a00026fe57037cd4300036fbd6f656f506feeddfa0005b24800016d427125ddd70003929b00016fa83596000200000000000070746fd16dc10df700046f63712c00026f4b6d99d70000036f68993b00026dbd6f8e6c83ea8d00046f8613fa000200000000000000006fc56e810f5800036ed5707deb5000036edcd44b00026f58d53600026d2ade17000200000000000000000000e1a900017293de0d000236850001d88c00011ea90001000000000000000000006c00000000020000de030001de11000100000000000000000000000000008d890001292c00010000000000000000115b00016ffb00010000,
   unpackTri 131072 9 0 9 0xafc19bfd2bf0a700b383757d552496bcef253b57e45a2c2ecab07a6ad6ba8e3a707138409c4bda86abb8cafc58e064dd3b35fd4ba1816f4b7e15971383d9c2ece35697fb52ca9c0c4bf6d5ee7818f95385938e25c9506881ae58cde72a4afc8),
  (unpackInts 65536 33725 64 0x84977d4b000200000000000000000000000000000000000000000000000000000000000083c3834f000283ac83a0438e00038383826b97fa00030000000000000000000083465b71000283ca878a000283b67b14000285bf848a0002000000000000000083e1835f22e60003837db94e00020000838f8568000200000000000000000000796a0001000084b0000183a65ac00002000000000000881c0001000086ae00017853000183c47dfa00023fb20001838674e100020000cfeb0001686d000185b600017f81000100000000000100000000,
   unpackInts 65536 30578 64 0x779677ca77af7802ea570005778077b41e2900030000000000000000000000000000777176b60c5e000376ca14bb00020000000000000000000000000000781177c077cce8b5000478340f9100027774777e06800003774b231d0002000000017798093f0002000000000000777a767901c50003778475bc09680003781277efe333000303c40001776e245900020000000000000000777f696900027562044200027844e4df0002e11d00011bc70001000000000000000075ba17b60002000019f700010a660001000000000000000000000c62000170bb00011a0d0001000000000000000000000000,
   unpackTri 131072 8 0 8 0x579e4af195f916eb4869f2aa0a490557d397c9abee208a1b004a54f48dcd5f9145d4b3e9cc5de736bbcb857e45929a7915799b9f39ca9ba4842acf3c4f056e323c29293a9dbcbda668410afc8),
  (unpackInts 65536 34571 81 0x873487cd0002870286dd86c280150004000000000000000000000000000086d3863912920003870787215f220003854588340002000000000000000000000000885986970002872c88b4000286fd9a18275c0003000000000000000000000000000086e68767000287118687000286fbcc8d000286ea7d7d000200000000000000008b98000186b100010000870c85f688260000000400000000000000000000876a87d50f4000038f3180dc000200006e1f00018707600400028643000100000000000000008703b2f60002878b35f20002000087c80001835b16a50002997030c2000287da00010000ccf000015211000186a900010000313700013724000100008afc000180190001,
   unpackInts 65536 30527 81 0x7718767a785d7367e3a5000577276ebd00027742773ac93500037744775576fd77ec0ff60005772a77765af60003000000000000000000007890750e7779e06b00047725766fca800003773977ca884757d750bee869000677b1779277f1043e0004000000000000000000000000773560620002777776b6c4630003752493766d506e8bd9a10005000000000000000000000000000076f20ba900020000772d562000028b89559d7c4df1b20004767c7824000000030000000000000000000076de7516eace000307fe000176d9c2e100027761cf910002000000000000000000000000d04c00015f190001a1d50001000077c7d6b10002634f5248ee0d000300000000000000000000000034baddaf0002784a13ec00025fcf00010000000000006f080001000074cddb1f0002b08c0001ddd6000116730001000000000000eb78000100000000,
   unpackTri 131072 9 0 9 0xafc89f0f2bc9e4c5132b157dc5faf2f7f5543857e4530c61b038892815f2ba6f94792b71a6303ad165384afc88e84d7b321303bec09168dbcf15f9115cb9ee1de61a01838b8395b25c1055f8b6c2f950cd73423d711299b5e849f66a992af29),
  (unpackInts 32768 6688 81 0x342467acd0a1ca350520014000000000000000000000000000000cce1b817b20000cd1399a02fee000c0000000000000000000000000000000001af3384000080000000000000000000000000062dc0009a2a43500008d341a9600040000000000000000000d859868000468a0cc49e3800066c68d018002341c27fc0011a2535bca9540018000000000000001be42a520008d7629f50004000000019fe343e674b7228004351ab0e00010000000000000001a405e840008cdb19b1bb3a000cd038cb000040000c49000133e2676400100000000ffe0000983d75f400081a480010000964c00094df00020000c470001000000000002ba900038c8400080005018000400000013c540004d0b8001,
   unpackInts 131072 35531 81 0x4566a2a691c48d79e152a8001518c6fe5c0001226a1eb280002456322b9516567cbf7afa80014000000000000000000000000045f3a23b912c617170002229b1bba000024531232ad61e62abb000222bad13b29f7b7a7f800100000000000000000000000000453da2ac0428c00034560a05e400048ac84559431580006000000000000000000000000000001156e7c64000122f6116ac8c8200000001000000000000000000000000000000000011c9cad9e0e260000d158b1a510001234ecf9c8f5270001a2a412f8608e50001a74dde83400020000000000000000000001edd80002a5a3135380008f6fa0001761e00005157aeb59000122b5915802c250001a48e865dc000200000000000008c360c0b00008000010f90000bf6840002e73d0000a2b6c17f200020000000000000000000003ce1000020ede00008b3440002e1c40000800000000205e0000b5aa800020000,
   unpackTri 131072 9 0 9 0xad2a80ed2beda5389294e57dc50b1af8ff457e57e34fcb29771d39ee7612b1a2842f3bab7ef93787d9c48ab96ad9bd5eca4f8b6eea668af46d55f8d04748f09582ba0dc33fb8a5674b1395f7d485f881657f125f60fa9de7a14ec1f15b4afc6),
  (unpackInts 65536 13300 64 0x345233cd22340003000000000000000000000000000000000000000000000000000000000000334238940002000033ec33a733e60003000000000000000000000000333f6390000233e7325e000234ea351d0002000000000000000033f22f5b0002000033ed50b9000233c531f800023287000100000000000048ec00010000344b154e000233f533ca74e800035332000131d2000100000000315700010000000134794298000234504f0e000233750001000034e7345300020000000094760001561a00010000373f0001391c000100000000,
   unpackInts 131072 33563 64 0x106161e98000120c8907301adf0001a0c65e17c000200000000000000000000000001066884c943bf02a44000884136457000090622e75900010000000000000000000000000080fd3fc3076a000068331418da0bc5e11a0004000000000000000000000000000000831a419ba0e0de8080004000000000000082eb4175bcacc000600000000000000000835e0b0c80009c35c0001000004cd80002832441bcbf7d8000682c7795380009bade00010000000010f08260300013243c000212d50000a0afdb2da000241dd38578000500ec00008000000000000000000004000000006b3f00005de5e000100000000000000000,
   unpackTri 131072 8 0 8 0x55df54dbd5f9149658d3e2bf1a75c979c1a8612bf026a275421986a4c6095f812edb89c6ca5ce6c99302657dc4cd3ea5a56042805c5890acb24afc4ea6057616d9a13f3cea4e65715f178afc8),
  (unpackInts 32768 13727 81 0xd721a2980020000000000000000000000000000000000d799adbba880006000000000000000000000000006ac4d09c00137585d280009aebb6df00040000000000000000000000358b6fbc0009b42000168e0bffc00135ab6bcf293400180000000000000000006d460004000359555ae0009ad23544347c000d9f800010000000000000006b3cdf2400132830002d6ec00000026b59207c0013ce300020000000000000000da4000b21f0002d681d1980026b40d69f80a80036d800005afb5fb000040000000000093020005da280016a6ac61400135887212000aa0f80016cbae16400100006da8d32400100000001f7f4000becc00020001d9380016e760005adc8001710c0005b790001,
   unpackInts 131072 33036 81 0x81287cb0000090286d69f00012042502a4e9ab000180000000000000000000000000000040b720321006eaf0908c6000150226397f00012042d017e12920001a019900cafb7c00018000000000000000000000000080bd41489e45c209200044052a03f4fa5013ee0002203704dd60002000000000000000000000000000000811640761fe11d0700004407d9f910392a000300000000000007e2b08a68000800000000000000000fe14b0f709bb8000d01b2e4bd00012043d046c0f6d0001a0455dd040002407c9ff6a013c000300000000000000000000033fd80002de110000a01ec34360002733a80005021c810605120000cfea6f65f0001040d00002000000000000162d617be00010f5a40002e4ff0000a07e9c9480002407d0a5980004f1400000800000000000000000348000020a7e000084b340002f7620000800000002000000000000000000000,
   unpackTri 131072 9 0 9 0xafc28db5abddeedf919db57e15224f266b30bb5526cd32a710d3aa8a16eabefa08b914b9a3fad3c4639d8afc8986ac7e7a487f0600aac2db9815f914fcfaaaedc8c666e52392b2f1ca3715f8120d77b11481b1ff2f3afca688e68c65144afc2),
  (unpackInts 65536 16060 100 0x3e353e193e4a00030000000000000000000000000000000000003ed53eae3ea763ae00043deb3ecf3ebe31a40004000000000000000000000000000000003eaf3f6f121900033efd3f3c00023ea440cb000200000000000000000000000000003f323da300023e644286329b00033ef640ca00023e753dfb37b9000300000000000000000000000000003ef0418900023eb53ed34dc400033ed63e0000023ea33e4a0002000000000000000000003cc500013f194d8a00023f722b5f00023ec23e816265000300003e9b3da900020000000000000000573800012975000100003ead3edb3e880f790004404a00013ec9390a00023ea83f1200020000000000003d7900013f746db200023e6e3e89093a00033886000141bb00013e163ca200023eb13e8b6be40003000000000000691f00013e091ed900023c9f3cd000023e6b00013d7100013edf6ef700023fa80ce600023e5e00013fdc41e200020000000000013e86000100003e9d000192190001010a00013b69000136ac0001458d00010000,
   unpackInts 65536 31192 100 0x79e77a457b627509a2de1759000679e579e1dfe6000379db79f27a02d973000479e479b978ef78ba7c2d038d000679d37a0678bf77f5770c08b3000679d779e77995e1900004000000000000000000007a2d7b8b7a7980b106b2000579ae7a20798ddc2d000479dd79e8dacc0003799777de7b7c790e102200057a2178bf797476490a56000500000000000000000000000079c578d816c8000379eeee50000279ffe49100027a3778f17ac707140004000000000000000000000000000079dc0be60002784f0000000279c47d23f47b00037b5b790c089c00037a3b79b67c02041e000479f879a4eefb0003000000000000000000007a717a337c0101c0000479fbe067000279f47a13ed2000037a5bc98300020ad0000100000000000000000000000074769d1114cd00037de1e75800027a88de240002cd050001000000000000000000000000000020160001dd620001db1f00017bb0802c0dc80003797ee1310002e29a00010000000000000000000089960f230002d5d800017bd112b10002810611ff0002dda1000100000000000000000000000007350001d25400010e0400010ddd00010000000000000000000000000000,
   unpackTri 131072 10 0 10 0x2bf0e6272ad909af3ca9895f735fbaab73d5c415e47218aae2a490de7406afc69856d0b3a7c4d06688e09abf0e86bd2f9c96113ddfe9c2b416557e3cfaca5f99239e980bcaa167601538557e44d6027a09553191a460dea6c65361b9fe9abe8a7c493fec9fc0c9475bbff4b74adbdd9e4657deafc8)]
private def L : List (List (Nat × List Nat)) := [
  unpackLow 16384 40 4616 0 15 0xb490a03440909a2968c0334eccb03864fce4bc907d39ccef03ef2ceb3a60eae31e8d2738ace103f6ccfe33d10bb3b2112b3ef256443ae57f3768ed03950f3e41e8dd13fecf244230fbd8a811604a3aa4436dcd16413d05f4c04dbb3f74fbcb98cc923664d9436d4f1c4568db24254f6f3ef6eea34a0d7f3888ece459515e3d44f693ef6e833b7ce8439811fd4ab8f823de4fbcbe4cec738b14613be510f3758fbcbf4cea4516d25f3938f453ef30f2401903a3c88f833ef663044d518c9c48fbc93629533fc8fbbbd4ced03ef30c73ef5f78,
  unpackLow 16384 40 4616 15 14 0x21ea389120046a4f2051a15a5435dbe641c5674412d34e47610af52b50733f3112d46990fd45a91f8a0e10fb54b0b513ad51d57ac10832578cd93f0d4ea2c1d7a53748e6d4ff14eb51a1299461ddef3ce6385383d07d3cb904b3849206391501d4028cba7c0ce6c3b796c8441cf3642051a6502d07a4f890904b753ea4761d023cad24a9a58f643f94ecf28b91a043610e33899b1f3ff0e4c25acfa341dd17543c94e7462928743b91a349bd3ff4ea6c313354c7f37691454518f9c3e74f1f3eddf343ae941d6310cc14200db748d14584d3d13a9a84d9d1274f483db93823000eb53ad0f625e24dab42710b383fce6b3308f4943e116042d52343c5928d50e94846ad4f3b449e7174114f0c3d80fe4421105240a10bf8034efd358cfc233450a84f154024fb8fc9846d12c91bd0f5408102640dd157419d2163e20eeb427608853e0cf23e20e834588e4044150aa228583263213bf446528ba1ccdc44c0ce6a424ce65516e1013e1d51f2eb975e426504747a4ee23f651aa482d3e145510b9a9a50aa4a2d15b3e6511387090653464db138228f33154f253b00cf334b4bf338091543f191d435211fa3f5108487e95a536c8d91457146164c108347f51f54849115542115f4f899f19efcf8553420a72f0ce9c52611b953ad247453d2d249cd2404c0d3a45d459e4a554f343e0de173f992e84570fb75f3539043390894abcfce3f02062528d19a9da521b77b11ce41f910b47f5051452128a4b651c646052c6407938445956f3,
  unpackLow 16384 40 4616 29 13 0x1177504d08246051e04470c844abceeb3bd0b654b9115e419507345c52a923857e15080ebd46f4f5b3249531456517a55690ec43f1084488514fb570dc648b90963a592a8474123d48dd2474754eeb4d492db4620e2643f14c840e0e193d55221464d41545e92ea3e6d1fc4de52d34b28be84f6d3215395c8c4a191f5afa901538d8f8f34891123d150a646853ad493d34a42413cb314d31140d8e623b950d44fe540939659474a8d17b3afcb0f41c110d588909156e51e84758dbe3560e1253328aa401ce813fbcd7540310194168fe842d168c4350e3623794da56f04054b392092c312172dd979938714a43ee54fd317cb9c3f210813d04f753db09a9336d2e74768bb137a4d6e3228e9d487957e42b8f5b375139b72e10961f955245a683d95cc511d3674eb232450872e195c4359171e32d51dd54711605164bc347dc92f257cef4418cb3e3118eff326118b40492a33b7cebe3f10d4c5898f90306cfc0409d5bd407d23858e97d94a6907237416fd55691df459527b32dd2dc53352c03f7d1ac8029397903cc9f32e8f9b390502d36f50773c50fd6402da8f473cfc848450fb3d50f7736fd1553b810db5f092ff607511a4cc52233d755a8505936b46629722b051d43afce0e3764eff4284fbe3d250703ce106e3e91d0945111af38711764d8d9ef53f520550b90c943c1171592d65d524966c38b14eb46bcf5c4c00f17438d2b646d52b84545235ac4d2bb49b8f9a36a4bde65791ba48210594184f3b461119656a12c34fa903f58b570061a0fbf41212d83caa9ca383d3f741c4abd3e7cd253fe8dfc412ce8a49a90103c092379490f1051a939b30cd05a521575b1da93615078b38426936742c581839b8faa20b4a8f4358c893538c533f3d39341e0f494e492513c590b441dd9a64a3557e44e127754a15f147b915d59d51c34bd5375593559a46090cc4af53a1569d27e3f59498493d188532116e4ba595eaaa4f814355da243811ea43f117844a921149714f74f28f0e331d08b3cbdba73f8d2cf47790cd53b51794cb903b47511f548518364b51256a3bd18f679d47946352233e6932e47950bb4c49232421111d4d850aa5d91204442cfca45d11aa46811a943ad129483513047ed19848f1997,
  unpackLow 16384 40 4616 42 12 0x5414c7e2b9d64d45013713ba501252f0f5a426514e47513223eb95492afce1d4ba8e7d37015eb32b54784cd11bf505d149432d1314828fe3a6d0cf93bfd0e53bf50893e312a55ec52e542f8b8c40a8dce3c18f434b08de93cb15b045250e55c64fdb4654f6a412d37e5e8d38359251503e2cfe040c8dd83db54959e410513a80e893c0cb9e44750834ea92133c1583a5978f8926255a35b305d55f58e36370919e2bb4e7440815543ea562d33f0f2e43310b137fd10139f893f2b6124a526ca4b3480d5f3524f5e3c3d443443110d3bb926740f9160377cfb5511501f3bb535a44213094994dfe7e951443f05584337150632313074f291bd53650f934dcf45961510f4714c8a3854ce531511db3c05237369d02c462508152253785b4124f3ed09ac4b1d442569924a4b212264fa4fea4b953e55abcdb93a9d03141853cf4e154ca511d199343d23232452b3acd8f7937a50293c24fce3c412463ba12ef38596df49dd24a4ae100b37fd3ee2330fcf4b44eb45f10ca54c99d3844f90f04534d244ee14b63fdd31647fd00591948e639ed4c03378d353a7d1363b7918b4fe4f083db0ffa3ad1341664cd8332bd54763403d1497cf94370d0752d4cf2f34793614d1506c36e8df947f0fa448dcecf387c92729b50d14bd4bef2b74bd836acec03ed92fc38b11aa3a0cdd247bd3404888f55408969b47e91114ac54704b1920041dd47d52a0f0c3ead13153754b167b8f2a35a4ec54b76c3732a50e130c8d2b3c2cfbd3800e603d04fcf41d4f3d3ef90114e20f9250f911064954903d5a2c03d5d2016104b5c37f54eb585087a4da151d5458eda46090ea41a906d47308872ca13f535a0a8134e0e7d3eacd523a51260466cde033e104f5730a9f3d419ae457cf1546b10de5a452ab4d995254ba0cee40694953a14ddc55e122335b139e2e58af027911ba4a8cf19465d3ca49f50de9bb107639c128e3b38fc43e9d1eb3ed94144954f3247f8ea15e3d33c3f6526f467d3c542f4f8f53c0dd649494af5a8908d3f7516539e9766499929e4d1cfd763e933f43fcf9d4e3502745d9b0f37d9488a32d00046650cc41f534d54cd1a04e950044c5931b595935a495905948d5309566110a43d1469587d3ad541934c567116443150c054290cc408d1934a4925c4b8d1584dbd03647b589c,
  unpackLow 16384 40 4616 54 11 0x438548d33212d056091a454ba17e36cd47860e4d2e3f7d90a5c60c7a30fd39f51911c03df113764fd12342207d62998d692f78ec6327cf994360e5539fcc784e00e014bf0dff4c098da5b20bcf346929b58642b044bcc213f692432aa15ca3e65353491901033a93ea40e11e235dd01931587102fc92d33d00c462a6ce463f7d06437794d63cb91d83a5938631e161b468d0d35098e132e654a545d4fca3e80e655710d87463d735435955d3881156480cf35457cedc3c750b1a5f121a3424be13f18f7a3db91f443890bc3bd90cc40cd3293a4512e4a2cf3d37e12685b2135a5171160596d2d94dd11fa3be525b47a56343c6cd464b8cf3f4a7d2a259093b449263e4419a47f3e8505842ad0784428bf03120f34488508c54fd0794b354ae3f9924338f51ec470cd3247b92f44771563468118f7e54ef94058f293d1d44b59c95d248a53344490dec6b291a43e1e8573c24cc536c4d7e3a0110443c0f854c9d06c5c4d1ac1f4590355f842b4b092f3383540b24bd3c723717bf40dd4bb52b919751b90fd45292f438589f038791183908a4e3accd4c2f4cddb3ba510f4944f8e42e8fac527548b4ad0e484c24f3b3e8506944bd04c470d294491cd9a5bc5135511092f3680f8b48b534445dd38d49c912d3edcd033ccd40ba910e5c35d0db73efd0ce4e84fa34244ec747d4ec538d538c67d94dc3a061732ff157f5f68bf82e2d31f49e0a614b4192341a4e616654e904f2127343a8a5924091ac32e8b6840f4ff541e91f33be513d3ffcf0f3facd9554bc9b044bd42255791f14a3d02e585d7534b911fe5290a7738253063848d7b3f70caf4da11c03cc8df43a411cd425ce6f5045304446d14fa39505642813e853e0f0a35b8b7b4d30e47453d42846d93744c350ff4cb8e5629e11fe502d10c48d4e713d9cf2e6b012ba2988de64ead46e4c051cb4694f094ecd270425d0e63bdec7446e0d424b98e8742a517d46852114dc911b45d10a3403d25445f538e505529c47e8fc94dfd4564e251c7533d1d94f28f3d4cc8f10549d17140c106f54f12fc42450e945690f94ed12bd553912543b1a89,
  unpackLow 16384 40 4616 65 10 0x40dd2723faced039f146560cd1e44290f7e56411484348dc26e84ef037d4dcc39b933651d91aa40bd3cd56a90794ddd28953491eaa4e0fc53388e7c3b4946740dd23d363ce734d753d053191b256c0e1e43111b54718c553f9d4933f14f1367a92904da0f0833b50b142790cf45c95094da50c24108c8737b14fca7e4fa73a18eac3cad1b73e1d0cf3ee148d3efd1e3429132344293833dbd27349bd0bf47352854bc50e142751965ed8fb34a8d0e045bcff14b851fb514d1d946c10a763151834276ca73b54e7c394ceb8415518540ccc85331cff05ca49ed5360f6c385928a58e95353ed5c0441355734d7125e4fe17e538154a15100eee3be913965910bd4a21dc040423b038e90204d591643894d8052e0efd44c0d42514d1292c3d3c446492ef3ef129a393d1262e1520458a8eb642d1802391d42366190ae3fcd5154370c4e3f0d2023e393ca6075045506502fa15cd75408935d3eaceed3f34ffc57ad4c8441152f435941e4a012fd51d94284149081506596262c12243a3140f3cfd566551d2ba2668e1b4cee7d24104fd43a34e0234992053214f92388d3c13f8d0df40e90ea6274fc0455537656011ae3f15f7c210122a63acb7e269d49058bcb2d4ee53ce57b4f9a57a12344428f173e3071b2b413082a6cfa930f8fa03e490bd3ee51cf4b38e6842c52375858ea940f500a41511bd4b9d0874d7d16b54d14b242d91563cf52b5591d3535185122431d6e97350f6b391d33747bd37b4b9d2354ea90d2420524848755706796d084a412922be15f53d910354308cae37a4be43ea11785cf4e473c4d4633944d7a50d135259dcf8035dd14d51d5be04fe547c419ce3548092b348f8fed50f8fb047ddd224a14fb69cf51a04435588504932e593d5944a2924c538548b560917951353d4380d2c34324f6349152ed4b4553d48e55e94c0d107435131d4ded02849bd0db4a6519943fce544c1d18a43f15c6,
  unpackLow 16384 40 4616 75 9 0x59e18d56de100024e930961a84f64a5904737553c52f911e2370da2f4c9548e37050ad462912e41f13fb4edc80628ccf3553a8cc32f40daf3128f8b33892642511777401d1283f0d19f3a256204d64cac41d53be54c50b53e214f24f4946a4dcd4b16c9d30643bceb44dfce794bad19e3b9114143cd0a37aa110041c27e03664ebe44bd1235078e193d1ce2546b123e5405180493cf3d419105f5eb170b3cfd1e0549d2435104e5839055904e1d00f5b9515e510528349e907944d5e873ed6775333104837f0f8247c4f1b4474dc3426d03739856cf4a78c6a331d0f02b5151545e16684f1507061f89b649fd5053b652124d6cef54b2d74f4ea53913c511169830d5632acc9d3a71062379cfb739ecf2a34191413f453e755c18dc4418fb7495538d430922f2c18df93cbd1e93f60f934c28f6e461c93b5d4519a4610f2637c0d6f4d2519d4efd6fa56c529c47c916e44ba97941813314e70f4c42b92e256b8bb5385cbda6ba15703eb9d2f35094f350fcbde55cd7204cb4ebe4fc13c345cd5863e20ed3576111d35e08b2289d29c389cb2e3314cdc37acf4e38b132a3968ec041ed16b5d98e3730ed1c03cbd43734f93be5740f992cbd1b93f7552338114bf2f3d0a246b11203b394d33a44dfe4ddd39248111a24a6d08b56b11409c8cd8c3d1547a4270f32368906343f4f464b1d89d3a4128448854ee4e70de546352ca3a51525373cfa74f90e51485d12d37dd2624b3d2a93ea53a953711a63f9525446b51df456104542f5dd3441d0c4a59cf883b1508140b973f49dd3224e090dc38f131449314d74c152ec4d951ee40311f44889044419928e4ee8fa955f919e412cf993fd526a45212c449e1218492cd05468131b4c857ad,
  unpackLow 16384 40 4616 84 8 0x50110315940e0f5268cd642512543630fef4204af94594a73480130e43d95312f58f7f52711ff4048d784d39117a318a30552507032bcd2b3c390b944a48ca4cc12574e9132d440937955ecf6e4ea4f2744652b85af90ed3f50d2561a946e46d90fc44bdace4e3ccf94431028443d0175be93163d8e15248ca5df3eb0ebb3c14da54741188440ceee400919831d95c13204de65150cf66005237432526c4eccd9e656d00f50cd853361956f4b54eb942c11374ee0f3d4560fdb9d74ad738a8f773744f9334e10c53f00fe14784fbe465915d39bd898482d2c4354568c4fcc0006df90f7311d05c39f920b473d28249494ea2fc117b51a1392488920433947c12790caf38f0d0631c4f0e39a90ec38c101a58e101f433d2143f6d71d3b590d33c6d3c03a1110b32994cd4c99872460177d491d2854cf96ac393562337e17a926c563547a4f8a53ad5354b78ea748a5186468914d9e215ca453cffb35610e16688b7136c4fe455d8c8b495512360fd3f8493d54b54c5358350d58930189143accbc443317853e6127e48c114d40b11f65334f2d4008eda9630eb640155264240e9134251ca5d1519645e4d843ded1b63f6d2ea427d4173734dcc5bd92a525dd0b04c2cc194ebd7033558b3351ed4924d911f540512a9588d1c54b711653dfe9d63ff910b4094eac3e8cef63f04fed4d3184d452124548753de3e9d1033e9538d46a4e404da56183e10ffa450130d3ded0004ed11bc46ed22d42cd4f6430d0c6442932344c519c488d09447d51e93fe577a,
  unpackLow 16384 40 4616 92 7 0x45812af467d3c8475937b372cdb134811115611775580964b4bd0c1349d912b50390a858a110e53511ff32191be50091b479f519d42be84a4068ef93e08fed3afd0443e450d93fc948d4b94f6a48752e54fdd23a4be915340e93c24cc8f4d47092df4e4114267412013e1d26042a8f985fb519e44a50b749451ff4a1120f45aeb783cd11b329e13154394f5744e53443e515463f8164754315e5538d34a4865d1547910463cc90c548dd1dc473d6244ba96c039251614c8d0414d88f9536e105f471d22942a11f0a2d8ef5451d02d4b90ed04ce13864cb52043d9926651251fe52290615084fab51e93135e98e21481cf7358395314a7933c3734c6c3472a6b358d0b9416cd8730bcddf3774de84488f1250910b2414947730e8f8847056f854c8aa6447d1704f98d1e539d1b23ead68b4e7d5b7319d009478532e3c1958b4e319f03d8128c472d5004dc10bb401512d4939294429dc304578f659e8109d434d448532d1bf4ac514945993264ce525b48e94d0511917846713414984f6463212aa4370fc036fd7574119136433d1f64ef52a340fd1224d2cf0b44217f74f4d3c4b04d1243a652824185434493531451c122c4661382442520f538159f47712795375037477921341412ac49593065dc1005463d1da4c7116346a90fb459d09443412a05219210414da08,
  unpackLow 16384 40 4616 99 6 0x3d19235449913134b4ebf4049280620d0384ffcb8153cd31a3f00dcf3b511c843b497b48e8b2e51411e0514131c4349e352e026233c611f73f9d05b5ed508b3c613033ca511d45fd21c48453d54a694c942a137e3f693b742b15833c092fb4470f3f48453d243d198f39d9879387d6ed44f91644db8eab3a4d2b94b892f943812deae2d2b54354f68347cf884e7531644e93ff449cf49498d0d046b8f1c4d69060438d20e531d0e747555cc4da97c16090ede4184ee64b1ea2033f0f294230d1a35c8e133df8f71425d16435e121e398cef6606d1a44b88f1b6b08f2345362263770f1646a88df26811906034b05508157d49951894bed28e57210fa492c90c29c11c833b0e242e68f9c446d0af3770fc75298ec54414dcb45ace1444e128d576551e5a58fc65448fde54f527b4a3d19144450714b1557c3f8d5f245c56076214ecc434d11f50e5169533539d4f051ec46b12d63e596fc7d22a9641390603bbd4e14aad2df40951f24e3939441a94c44d6d35251ad0ea45452aa3f153204bf92c745853fb51a101962c51223e6d30a4bb0fe046ad3534aed20047ace0c484d1f848e97f3,
  unpackLow 16384 40 4616 105 5 0x4d212a042952cb3d6ce0a4e8cfa747552ca45e95d04110be666b0f964f5130e49b525f546110a47257cb3d511ca403933b5325073a098bb83578f6d3970aac49f0f3742851f86714dd82e711743d2ce2f42c11665d2d3c540553f358591c03ba95673094e904c0ce36388557131f0f08539513d3f511f94ad4fe442f90629c54df83dbcf934e70fc33df4ee84df8f863f3c8813a3541841c528642953933a0520f46511e23edcd6a47f0d4964b92063c8d05d4024f0e436910149c104853fd3a14c7d20b3ea69dc40a133f52f8ee549b16b55a610f7424124948f151b4e5935e4b4d07845bd7904a2d2da3da8f81576552a41f9a2a469583438d183050f903b4e2cf7f46551e142fd19147291ffb21519c4b3cfa13d2d04c37792214d3d50f5c914f245190ed55155f63d112074a9936550390ed473cddf3f7d2314fe50854bd9261427d1b548ed1d3445110343ad1ee4e711e049cd0b242391e24175798,
  unpackLow 16384 40 4616 110 4 0x55554ad5421083492955b5e612bc460119141a903850b98ee475595148a50e36c019fb6530de73658ebd3fda5703af906415f0e2b40c94da3b34e08389919c54750a343f102a4b5cd4a3df553c3ce12f354f131f47b530951bd20b42351314c6131649a55e53c451973d353ea5ef8fc43e1d15c4ed12394d1d2ff4a251d745054b04aa54fc70cac0f40491573e111b357e56ec40c8a793a48ea0426da66552d0c437e118e54ccfec4b7d18d4498f573b3d3c84f298ff4469471487917750851464251197516d1d44ae5e0d3bfd12198e8f163e910a94add57d54cd1df42fd0293ac90535e355b048d513f3b70fb74e011814f950e14a3cdd146292f14ead0e146f116443b90614805178479d1cd43e529e4d2d12b3f7d74d,
  unpackLow 16384 40 4616 114 3 0x55e0ef142b13e8567136840061dc1dc50c153a0e2f3ad93c44c34b6160e9971474ce095380dbf55812113b4897c28c10492f5ce233758e4446ed0d03bdd446493cd403c0909a4c2564153fd285447d4e538c527843554d04ed124340d9157583d36032192224194f3d40fce35514dc963e0d491485d29b5a951fb43bd0a9547527e4bbd9ee47f11c89cb90503fd90ed547159c56495594fc509543f12d750050cc4b0d1dc44f11a746351ff40b553747f11de4f8508959511bb47a11544cc1288491d2424ded1bb46c91ea4ac91f647c1a84,
  unpackLow 16384 40 4616 117 2 0x65ac79832c950d55091324a5506e54d156554dd2fa4bfd3df33cd65d3d50b165640b9c2bdd22f312515840b923b46a51965058fe14d84eea8d60eab3ff54f049d4e2031a4f85366d15e4a05410522d3f74b5918647c528a46a10d546151ab4065301453d001430d4aa61dd13357a11c3526511a47a522c504922046d113154ed21f4a3117149d9119456d89a,
  unpackLow 16384 40 4616 119 1 0x369d215514922c57d92c945b12c65da94bc3cbce875900fe6494d263526d1b445ed4cd50d12914c710514e8d0223e111d350f9075486d2294db10eb4b753484a051be4445521]
private def d0 : shiftOk pts D 0 = true := by decide +kernel
private def d1 : shiftOk pts D 1 = true := by decide +kernel
private def d2 : shiftOk pts D 2 = true := by decide +kernel
private def d3 : shiftOk pts D 3 = true := by decide +kernel
private def d4 : shiftOk pts D 4 = true := by decide +kernel
private def d5 : shiftOk pts D 5 = true := by decide +kernel
private def d6 : shiftOk pts D 6 = true := by decide +kernel
private def d7 : shiftOk pts D 7 = true := by decide +kernel
private def d8 : shiftOk pts D 8 = true := by decide +kernel
private def d9 : shiftOk pts D 9 = true := by decide +kernel
private def d10 : shiftOk pts D 10 = true := by decide +kernel
private def d11 : shiftOk pts D 11 = true := by decide +kernel
private def lOk : shapeOk pts 3584 40 L = true := by decide +kernel
private def s0 : sliceOk pts D 3584 4616 40 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 3584 4616 40 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 3584 4616 40 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013cddf : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_of _ pts D _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) lOk s0 s1 s2 ψ hψ hmask
end Mask13CDDF

namespace Mask13CFED
private def pts : List Nat := [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 20]
private def D : ShiftData := [
  (unpackInts 524288 184663 100 0x16a2b2d75e00004000000000000000000000000000000000000000000168772adcf00004b48f9682380002000000000000000000000000000000000000005ae46b5c9000012cdf458ce20000969352d381562780000c0000000000000000000000000000000000000167d1800015a2e4b30c96b49800035a2a4b55016297000030000000000000000000000000000167f3acc4b00004b5d8d674e8000259eccb3f896a950000359da6afa3c00012d2f95aaeeb6214000180000000000000000000000058e1a0000568232aaad00004b391161f3851a100006b32215b2f000025a30eb81556a0fa902c00008b467d690c2d1f85b1ba00010000000000000000000131cc800015a1f324b6800012d2855eb040000963e90e77800004b308969bb2ea7500006b480568d82db0400006b4d3d67192d6ac0000600000000000000a15800000568ac864ce00004b3bf165a4000025d3060000569d32eee000004b12154459800025bc7ab236c00012cb235aeb4ab80400018000000000000000000a9ef600002ae7900000ace5800002b21440000ad65400002b0711269a0000259934b484000012c32500002000015ae1800011f2a2000057db5800014f412000054d9880001588ea000040000000005b09a0000561c600001,
   unpackInts 1048576 409821 100 0x640c46410163f93641e46332f65d1dab1c20000763fcf640766541f0cef3000046428063eb76447b646a8b6aa9000056418364398644d9845be00004640e7640a88eebb00003640839d55c000026415b220c4000026440e63e4291dff00003000000000000000635ef63f9d644e6b6100000046413963eff64e78916050000464d1191aa20000264005644b7833fd00003640878db0300002a1d98000011f94900001000000000000000000000000063ab1645429224400003644cb64452b2dea00003644786491912c2000003643ea64ab0c487900003640a363bbdc9cc400003645778535b000020000000000641586414f645cc6461e645159716c000060000063f88b4f7000002657f3000000000264680b5e340000264457c3a3400002650f19b83e000028cac50000100000000000000000000000006415e641366539c6440fa8ef7000056423164cc1653e862fb320e4d0000500000000000e52300001000000000000000000000000000000645d163a7f6423da946a00004654aa6571162d9520beb0000400000bf8e8000010000000000000000000000000000000000064b4f653cba8f6100003637646441320eba00003912dd00001000000000000000000006488a204a50000200000000000000066017a8f6000002c3b820000100000000000000000000a94720000120e3900001000000000000000b9cd100001911970000183c12000010000000000000000000000000000000000000000,
   unpackTri 131072 10 0 10 0x2bf1a5e08afc76dfebe1595f4cf51bc8b55fd8d5f85b28bc84763c8dfc5eafc5cc436d2ada9928c8d9c542bf16cf6382157e00b6a52818737b757e3471f24ca8a3bd54a64f8a67edf391257ce5356275928177b7f64dede81d93ec99c842bf072453974dd83fe76d5c70cc25ec9032a371c7a0afc1),
  (unpackInts 524288 209366 81 0x198d432f685d3a80000c000000000000000000000000000000000000000000330356e68e000080000000000000000000000000000000000000196316338500004ce95d9584397eb00006000000000000000000000000000057dec000020000198d13332667698e7b6800023376e6504ac98900001800000000000000000000000000000000197e03444800004ccdf9a77c31f6700006cc7ed98f1330f26264200010000000000000000000000003327b000000000995c7b3e9a00004cc595982f29db600006c775df9750000266912cf03db35180003000000000000000000000000cc020e33580002692400000596d53cf0e00004d41e80000b23ce0000200000000055e7a000030ad5c0000b29896b30c0000998c8b064200004c9f853b1f80002650e2ceda4000132e3d67690000080000000001355a0000541bd8000165d60000059a85000016c2f2000058981800014d28e00004000000000,
   unpackInts 1048576 407235 81 0x636a06367a6318fae1cc00004635462b38200002000006383d7fd0600002636d2134e700002636b744d6000002000000000000000000006333363b5fb50b9000036393a6299fb344200003632eb63664118f00000363785633b40b949000036330963223bac560000325373000011ccaa00001000000000000000635cf6363b633f762d7aa9c700000563794636c96437a632296af48a7eda00006000000000062e0daa59900002633dbab6440000200000000000000000000635ee62b8f62ad7aa0dc00004636996369563b0066244a9127000050000064033be9730000262eb1054280000200000000000000000000000006248962d62aa6670000362de66385d60758a8b9700004beec200001635df1cec000002000000000063cb068423a75dd0000300000000000000062adaa9a7b000020000000001ae52b000010000000000aa6bf000015fa60a80d7000020000000000000001024c00001c03410000180aae0000100000000000000000000000000000000000000004c8d900001000000000000000000000000000000a5a060000100000,
   unpackTri 131072 9 0 9 0xaf1d8ef92bceeda7aae9a57376a1ee07a9310257dfee959f24b390a988babea204d882499e57ccaf25596af68db0c36aee3d5539df99f44cbe95f839110a6fd4bebd8848bde44868bc5e95f918b5196b1cac19646531978e662d61a8a42afc8),
  (unpackInts 262144 141914 100 0x2294e89f5a287da9bf80004000000000000000000000000000000000000000022a3389b9e26316b73000048abea425d888e800030000000000000000000000000000000000008953a256ce801c00038a6322c539253400038a99e2ec70000800000000000000000000000000000009057e12390000a29da8b87e2b7f3443800048a98a28780000a2c5089c2a348b0000c00000000000000000000000000227788e434000200002277c87d4b39010000c00008a0f62d6e914b80003000000000000000000000022a1f88e1c00028cb9400018b260b06b0000a2afc8c6c800028dd8227923322800038a9d21a780000800000000000000000226c188478e9920000e2f1a8e51800028b374000189b46f3e60000a2bc48748c00028a4e261850000a20c160a8400020000000000000000000000214b700006240aa1e6400028aa162b4e0000a291a8bc2c00028ad1211220000a38a60000400000000229bf000052bfd000065cb400006162500006321cd2c00000286808000188f80000186a2c00000000a1c81000040000906500001d26e80001951180001477800001889500001d0a70000188644000100000000065fc40001,
   unpackInts 1048576 400904 100 0x61e6761be061f8e620745f9f3a5de60000661e5f6213261aef2fe690000461e2261fd961ca561ec82497b00005000000000000000000000000000000000000000061c386218061f333f7c60000461c236212461af15eebea7de2000056224c61ebca32740000361fc461d932f6a2000036207261d3f62017248cd0000400000000000000000000000000000061e346218a620ab10e0d0000461ea36216861f47bd7ac0000461b8d627c8650689a717000046204f61e64630971811d0000461e8a61edc2697100003620d82946e00002618139e74d000020000000000000000000061f2862a3f0cca300003621ef61bed413510000362150631a8a60cf0000361d98b27850000261c132081000002619e361ef823812000032a8c100001000000000000000000000000000000627cd1b3cd000026156c6223aae9d100003613974256a00002a01190000100000000000000061bac62dad45f47000030000061c2461e2d000000000361ef8617010dcdb000033e96100001026e00000162155227c8000020000000000000006224b104bc00002000000000062419b479c00002615c214dfc000026292fa53aa0000212396000011f97900001000000000000000000000000000000130990000100000c010900001a3e59000010000000000000000000000000000000000062f0b423a800002a5f36000012344700001000000000000000000000000042bab000010000000000,
   unpackTri 131072 10 0 10 0x2b72a7638afb2b8836b7795f8f59899256bf70d5f877067a48fae195cefeafafab00e0532b28fb1c4d5bdabefe87c7597a91194dcd1f5469a725615c1366898f61837f65cc4e9da3ef51a57e0ac8367b4b6b73a4544247357cf127070da2bf0679ab49baae225302b6844a02ca00a6d3d767c8ad09),
  (unpackInts 1048576 308616 81 0x4b4f74b90d00002000000000000000000000000000000000000000000000000004b4d2000010000000000000000000000000000004b55a53389000024b21648c8a000024b6a74b48d496aa000034b8864b9334c06f5b7ce000040000000000000000000000000000004b2a74a16d00002546f3000014b42f4b786715ab000034b39a4b5ab59d82000030000000000000000000046ec6000010000048c22000014b7054b2ef1171f000034b5b24b2ba76499000034b84845524000020000000000000004b8b08fea2000024a72400000000024c0939ecc4000024bdb64bfd5000024b5e34b405000024b8e7487c9000020000000000000004b958aad6d00002963140000194a13000014b290000014b4164c6da000024b442000014b50e4b56e0000200000000000128500001a90fd0000123b14000010000049bc4000014ca4e0000100000000004b6aa00001,
   unpackInts 1048576 299802 81 0x492194910f49a040f26900004493004930f4993f4966e0ec3900005491f52814f00002492016711700002490744b31c00002493fd258e400002493064923b490cb047a400004000004918d49328497bf49437883d2000054930f491a346f7160a220000449302493711a37100003493e249c9a49b601330600004490f72ebc80000229391000015f6f700001494c1494254970f871c20000400000000004a5ca4a72004395000034928b47497609a50000349511499b216414000034c1a4000012729b000010000000000000000000000000497434930e85823000030000049dc3179b90000248c7f5d633000021a79400001000000000000000000000000000000496c91949a000020f47f000014910713fcd000020000000000000004959486dd300002498f3490140000000003000005c58a0000113087000010a5d600001000000000000000000000000000000000008f2a80000100000000000000000000000000000000000000000000048c5d044310000200000000000000000000000000000007fd8000010000000000,
   unpackTri 131072 9 0 9 0xafc89d022bf22ae41528157e3d914384bb38a8539cd937f18c1bff79719aa393605d7529bfbfba915d18aae978eb840f0de0818424c4c5f21d55f90a9cd7dd83fb478ec366cfba504d1415f90f6c7525fe84e71a7377e6a9abd25be7216afc7),
  (unpackInts 524288 279266 81 0x110ece22bb5a4ae00007109062296000020000000000000000000000000000000004465288686000000001800008869f0cda000010000000000000000000000000000111bca1f79800028b76d0be4000010000088a0d132f000010000000000000000000000008855b1c4280001436fd85d5a0000a1f6080001887b311f621d7d00003885f11107e1610000030000000000000000000884cd0f53000010000088404000062860415bb0000510a7632a48000288e891016400010000000000000021fb680001880811f04800014624c00003109b1ede080002884450932c00014487b178e00000800000000000000000020b36000018e6ce000061194000010ea32000061e35d7a14000050e90216cf80002861620000400004217900003121bc0000c4ce600003547b400008000081d0e000062f3f800018803a000061b6c80001,
   unpackInts 1048576 339402 81 0x531c82af290000252e6b2bee900002000000000000000000000000000000000000000000000526e8530b552db1875300000452dfb52eac538a3a9dd20000452f0a5303252db4525dc0ab5400005263c3000015319152d52076710000352e793c1e7000020000052e9c52481532177734b000040000052f91539c2a92820000352f865271353336000000000452cde52a478daea0000352866060fd000025311381bef000022cad90000147e3b000010000000000000005239a531ea7c82b000035311e5382394ba10000352a9ca1d36000025319a542e60ee1400003527983fc00000028380100001000000000000000000005389174b0000002531d552ad7824a000003a3df100001523de9020c000020bcdb0000100000000000000000000000003fbf900001523a07fd08000025430910c40000029028e0000100000000000000000000000000000076f9b00001000000cb970000100000000000000000000000000000000000530818adb2000028931d00001000000000000000000000000094e70000010000000000,
   unpackTri 131072 9 0 9 0xafc8c842abf1e1587a97457e074332f4dae0b657e261bd5b942f3c0cdf0abeda5e952a25b1b05192f5e2eafc7acd064c4a26b10711c5765821d5f91338e8cf4e31ae7a3e8454c30f6a7c95f7b73dfe1e5e93db7ebf59bda298516f6dc04afc3),
  (unpackInts 262144 132727 81 0x819b5fefb7f1bc000300000000000000000000000000000000000080fba03c4804b0000381386079581471980f00010000000000000000000000000000000083e660a9b56a6800038175607f97ec5c00038232214b56e5b00003000000000000000000000000000818d6400b0000a02ba000000002816e115b00000a13337f5d800020000000000000000000000205a27883000020000000000000205ad8216e18e40000c0000000000000000020d857beb800028325d4fab00009ff607de6400028335e25740000800008292e1fe800008000000000000066e380001775a000017d2c0000181f32103600009f7219caf80002801f920a900009ea7c00004000000000000000001b2f60000634a300004749c00005fd0a85a44000281c7e1cd9000080000000000359000051f6e0000628fd000060a9900004000081f0800019200400017cfe400018363c0001,
   unpackInts 1048576 304118 81 0x4a4104a2824a21b49a0846adc8f86e000064a89a4a6d249fdf4aea48090b0000500000000000000000000000000000000000000004a6304a6294b45550de98e5b4000054a3f990c14000024a5182ec0c000024a62b4a7344a66a7fd9b000040000000000000000000000000000004a2b84b00f8eed9000034a7374a4fc03570000034a5d44b488502a78edad0000449b9a4a74080363000034a1300ef600000290461000014a6e41e4d70000200000000000000049f494b1f37bc7b000034a17a4a8b83a3b8000034a21b4a41d7c909000034aabd991a6000024a6764b16195a1900003031b000001000000000000000000004b19a8484b000024a3ea505250000249eb578249000024a08400a0d000024ae677f7ec0000200000000000000000000000004d48e8f8390000250d430000196ea9000018f0d800001803800000100000000000000000000000007d35f000010000000000000012da65000010000000000000000000000000000004ac8238986000027a172000011f8c0000010000000000000000000037c3c000010000000000,
   unpackTri 131072 9 0 9 0xafc29b852b8e2e0833b41577f6542e1ee332be57e04baf377f52ffec229abef2ef8372509ca5f30dacaecafb29c145d456ea8d81c6e9014c1dd5f5d201cdcf9d82ba116d7b0de9a4dfe515f9167c8c915ccfa6350723268a117240794f8afc6),
  (unpackInts 131072 90699 64 0x2c919630cae128000c0000000000000000000000000000056e82e9d40002b16b59ec00004000000000000000000000000000002cfe551d4000158b0dcb1c00020000000000000000000000000000020000af83cffc800055ec6b0c180008000000000000000000001622e41f20000ae8a60001b45ad4d4000040000000000000000000001d8b80006c2a14dc50001585c275240002b2cbdbe840004000000000000282f40001a33100006a5300001ba3900006b4633eb500015a3bad2a2000200000000195280001a45680006b02a000100005218c00020000c67300006bffc0001,
   unpackInts 1048576 259848 64 0x3f15e3f27341528a2266000043f6623f5a6141de00003000003f86f3f3176b1a70000300000000000000000000000003f4c73f9bf7f6ba000033f83940ab69d046000033f7a722a8c00002000003f4e91c04f000023eee76870f000020000000000000003f6a93f5631fb6d00003404cc3f29d027f2000033f38a87b850000241602a4b82000023f46b8554700002000000000000000000003faad1def5000023f89d8b2550000278c1f000011724e000010000000000000000000000000879740000190fa80000199a49000010000000000000000000000000000001fce100001000006ed07000010000000000000000000000000000003f24a0d5af00002204f4000010000000000000000000000000000010000000000,
   unpackTri 131072 8 0 8 0x57e32552d5f8d973fa7492b72b895cb5c2d9ceabf1f2c8db346ad7d6bfb95f91d4c0e4cc4a5fe317b2a2457e462c4757148479b486beadf67e4afc8d9066764669599f8b65055437f04a2afc7),
  (unpackInts 524288 227380 64 0x6f0f0e10b1b8b5000030000000000000000000000000000000003733d70863d893400018000000000000000000000000000000001bbdd378806db6c0000dbba01e6a900004de549bd55b78cc00006000000000000000000000001b738b7d7300004dde2a4ef3000026ff24dbd25b508800036ef34ddf81bc6c0000300000000000000000009ab1000004000037667cb37800009ba8d00000000040000000000000000000000000000000000000000001bde9cf62300004000000000373db6d6600000bdcc5000016ee2ad8b6400013a5276d6a60000bf1aa8000100000e1765bb238000200000e4ac80000875fc00002df6c80000b6b0700002769ac0000800006ea3e00005c26080001,
   unpackInts 1048576 312889 64 0x4c865a53af000024c66a4c37a4c8004c24f01058000054c4bb4c64a4c3124d43841971916f3000060000000000000000000000000000004c66b8975f000024c5d506efd000024c67b4c4ee4cb4c4ada6995c6000054c896a02ca000024c794100aa00002000000000000000000004c5104c8304be0c02722000044b9927ab5700002000004c2c04d58d4b4b892d78000040000000000000000000000000a215a00001000004c7974bfca02421000034c1e15555d92da1000031870b00001000000000000000000004c50926ef3000029e0790000108387000019f94a00001000000000000000000000000025af2000010000042d668febc000020000000000000000000000000000004bd0e01a300000200000000017bcb80000190122000010000000000000000000000000,
   unpackTri 131072 8 0 8 0x57e09463d5f911a9aa2f2abf1e69572ba690c4abf1ed9671287a4661fc855f90f1f7775bf5303a981a6c84e8dcf12d8b0b31f8903215a4f4752afc18ab9cfcb27d492f689348753023b44afc2),
  (unpackInts 262144 70614 81 0x452051a5845038000300000000000000000000000000000000000043e10fe4478248000345525134d429d0a067000100000000000000000000000000000000446e1baf000009156b45ba40002450950c8d0000800000000000000000000000000111bb44024c3cd0000d103341a2d13b90000d156042fa85e9e0000d15044358908aa0000c00000000000000000000000000114ae39e4800024712d16e800008000000000000000000000000001119d44f80000246bad25f90000911804f51c0002468ed286b0000913e84422c00024132964c400008000000000000041dfc3ec60000930ff00005028e000050e31055900002449fcdecc0000a202d000050bef000040000000011dfc0000508180000400000000589300000510a900005067e0dc800002527d8000146e60000100001182f00004000000000d69700004227b00004000000000000033a8c0001,
   unpackInts 1048576 352753 81 0x55ee0565385614d55f3304ada0000555f3055adf0000000003561d1561ba5620156b7a574789aeb200006000000000000000000000000000000000005614d56881029740000356b0f55e5856ad7047610000455fb61851b000025619456382559685610499f9f000055628a5618badc060000300000000000000000000000005684ca57b60000256011ab35e00002561d9420b00000256248561bf5679aa206a00004000000000000000000000000000000563355681802c330000356748555a0048820000355f3d067150000256832566e39b6e10000356a61568619a41e0000356ea1a6c44000020000000000000000000000000000005622049668000020bc7300001568c59b6c20000200000000000000055d5ea614b000020000056a59014bc00002551c304ce3000024cd7e0000141ff000001000000000000000001da000010000000000ae2f60000155ab80815800002057cd000019aebb00001a5750000010000000000000000000000000000000669b000011fd8a000019e76f0000100000000000000000000aeb050000100000,
   unpackTri 131072 9 0 9 0xafc67afc2b841bc42f01b57e34e31df463022857e13fe7aaeaee77e78862bf226ebd3dd1e3a8bea22067caee9e0d2b640e2fd4fc6c7100b7efd5f8affaf9cd0bf30e6b25cf727ae4b59015f8b048eba1c4a5067843182fe8f6c34c5a76caf2b),
  (unpackInts 262144 151448 64 0x9554c00000000a4fa993f12c4260000c0000000000000000000000000024bf69851c000293e064f613fefc000393d324649000080000000000000000000000946ba35150000a4e6c7368400029146e34e80000a505394e080002000000000000000000000024192000064db37cfc0000200001cfd7000040000000000000918220f550000800005a8d800010000313680000659bf0000400000000176ab00004000093f3a51270000a4cbaea04c000293f30933a0000800000000000000000250bb00004000017e0800018e4480001cb15c000183ccc0001955c40001,
   unpackInts 1048576 197975 64 0x3033b5664f00002000000000000000000000000000000000003046330de83066f8c92800004305b130a573041a7805800004304eb3060f01e7200003305b33054a00fb3000030000000000000000000000000303db0215200002311c22fadb75c8800003304345a299000020000000000000000000000000000003061d306ff8ab47000030000030039340930000230be23086a6d0cc00003308cb000000000200000000000000000000000005ee140000132e170000154e2f0000100000000003009f8d4a00000200000000002f8b96e13600002305225d65e0000266147000012fdcc70a9500002008a60000100000000000000000000902530000169347000010578e0000174fb4000010000000000000000000000000,
   unpackTri 131072 8 0 8 0x57e469fc95c15a53d57c1abf17a9512a2fc7462bf1f10658e159acbb24895b63a86dc5a3652b97337cfd757e25c04a9a4b89e6e28ddd1eeafa0afc8b5626623674a93c71ea3c62fdd4ed2afc6),
  (unpackInts 524288 188965 64 0xb936d77cc800020000000000000000000000000000000002e5e8916340000971812f1d50000400000000000000000000000000002e1645a1b80000971d68523400004b8d2574cfae3f50000600000000000000000000000170cb2fa9f00004000017073651e5000040000000000000000000000000000000005c44cbc25800014abcb00002b8cc57772800020000000000000000000af28c0000570b4b90be00004be96c0000acda600002000000000000005eb86000058bd38000100000000000000ad9b8558400000975d4c7ebc000040000000003e8ad00002000000000296f100003285c80000aeeb5000020000174ab80001,
   unpackInts 1048576 333892 64 0x516b70486900002516a551630000000000300000000000000000000000000000000000517e9047ff00002518985155f50e8c9d4ac0000451a811e97700002519d4a0297000020000000000000000000000000517eb9395400002518b2518bea43bf00003514c5510f69811900003000000000023b6c0000100000000000000051897522b0aa03e00003064070000151b9d40a6a00002518bd253ab0000250c5792e45000020000000000000000000051e8ba7344000025164e0870c000023b4c60000151c35a7f98000020000000000000000000000000000000187c0000101776000018b87700001950ed0000100000000000000000000a4a9e0000122f0800001a0fc500001a6879000010000000000000000000000000,
   unpackTri 131072 8 0 8 0x57e0bed955f7efaf76da7abf171fdb189571542bf22915f7fc57a422e5255f84dfce68e54b6ee3618e41857e440ae2cc353f44c2d7c95877de4afc8c26b4173dcfdb93c1d57b40c59e46cafc6),
  (unpackInts 1048576 322267 64 0x4eaeb4eb065a80a000034e9ab4eb6a000020000000000000000000000000000004eadf4ebe3000024eb7b4eaa315d1c000034e8c24f4865e2910000300000000000000000000000000000000000000004ec0257d6400002000000000000000000004f04e0000000002000004ea144ecf500002000004eafa4ee2900002000000000000000000004f2bba9fe800002000004e8e2000014fc1f50c28000020000000000000009e43d000014e82d000014efdd0000100000000004e968497fa00002000000000000000000005bbf8000014806800001503a6000014ea6b0000119d760000100000,
   unpackInts 1048576 374029 64 0x5b1cb5b91d958aa000035b5b65b0df5ad7b949b400004000000000000000000000000000000000005b7385b6105b56c0aece000045b47e08d29000025b1fe5b2599e50a000030000000000000000000000000000005b4511cafc000025b472ab135000025b6865b5870a134000035bc21990b1000025b6355b98430b890000310c29000010000000000000005b3971826c000025b506644e2000025b53a4ab12000021d31100001000000000000000000000000012d70000015b82d00000000025b04580236000025c23a298440000200000000000000000000000009c9cb0000148d13000016cdf0000012e040000010000000000000000000000000633d500001020cb00001a27c400001000000000000000000000000000000,
   unpackTri 131072 8 0 8 0x57e4584495f8f692f4b85a9fa63d36f5c2aa1c2b42213cd41a78225503b95f8f837761c03f1eba433287257e43ec67230357e2e5d8b0e0a9052afc867d1cbb1b276554d5d41ef2626ee6cafc8)]
private def T : List Transfer := unpackT (2 ^ 38) 142090153735 151 0x1d912dd90ea6e77dc6717532a76339a728bfe4f154c2994c669f01913fe6540966418655ba48efd98825d88616c6f2ec626541a7740898b9cb55e19442d9402204370a9b986328762274a9086ebb1d48a5d8c5d46e8707cc6620a653079b7e004ab5960a1dcc5aba0360efc6573b77506b9c2e8aeed89c6d920216893dd84d6271b76106e9b739015555ce1da0d6879fdd8088751888635a1a0649fde14c621ccd688fda8c9c5371866825a087d3f20e21c61ce09681bead6c73351863725a215187e09de1621d896893c71cac7583877325a015d5238a0c46218c96811ace43f7381876225a14f6a909591cdddd056ff6018e857761a758059a2b47a4051142d95c15e1f5284735261877824b30190e1c9c84261905603db2083072109863244fa6472e1dd002a1905168457626474009873146fc51599890d81d9a012de517382c44605436048b6e01ebbd558914dc8e9141af7315461455713b48cb3f691558550dc4e39ff2e0944471454613a80343126d4d81511c0e4a34bbf657650b99752a192294e49558ae1e50ad7dd81e546674676842ca132f09f9d482e1502169ef1c7697520b98542aba0bf536d1145e1a4ca3de7b433a7540799632909a54c049d041e60cca4344470a55472443623b43731d4b551c914dc894682b14cf548235562270c3bed6054dc6a1c88a45a0d388a852059422266352d9e854d86dde44a8a8fc16b03251b65716651158e670c946dd204b4f89923da537145571260ec9ffbb5518591184af3369b3dc7310b87504e30dabc991cc42e5d4496c1488ddb5270a53719d85adaa10149c2a18849db45964258410584204b652a72256104164c848d457e9a4783104951125deb0553e50541d9a40a4c6304520775078390293c7cde419094218dc19c0bbdc11e4250875802c5dcaeff384501d8e00a41aa2220a33603437026f90c12e3555d1e6180a439d3c4e243606538038512800e190d8195180a127566e4282008974029beac5909951c5e20c0a4b5abf96c71007963029309e1d2b145c1e1800a3af00926574833778516f4e14e5e4c5021ca00dc6736859a314087681175c9bfd474c900d0940a89a134ed832403657114aeaab138548c14cdc45164a27ecc5230652304cf575423e148c1909c44be2d5524d5462a88411c109c5d8488502e05c0cc6c849abf2140b738014869a76674c541111c05d1537789b31505413039d759a9130c54154dc04e4534de233150651402f530e61b68c541989c04f3b0799d72100331601800de21c6c840088540538ba95c0321006614016b787079cc8401544c04fbbc109ce5361788201c306be29ac8401104805ce7bc08cd876639786076d19992c9d58cd9a5419992e9e4e65833756324c9f23cd39960cdda142441b716d87564465743d53feffcb5d5911da500ad88224aa4432985940bd211b84fa1590dde101a712bb77f55433756407ec619c22dd18d1de4c17fcbcfa203342a84930b05627e1a1114d1d18c13f9e2f94b3342b8392085e287b1bd114d5cd8819be2fb488445314352088745279259508554c821ef21747164321542208771800e3488c5e0a441ab61a04556473266810a782ec54e90c8a256042af46d87845433265710ba2c47d825114d9c984129bbc86f8435213351088680d899199485094422014548ad33421324108839dd55695590550c421dde24ead546314421088331cac198c8854c8421ee9b85425362143110886474d19504825c9852a875874a1412097590093e8cf96a4c502989c4d930181e793140a6490087fa75247cc50260984e1c2c3bfa5314097480081804cd17884c2989c49e2df7d5a82130a63800d0d9a9cd750944d11c0178885b500324145231251cefd4b54c90514dc022f8634e5d3241632415e4ae6c9734c905885c000000000004251452313cfe04f5a1d09451518007d2457f0a42516226003fc608970109454c9048ee5a79449425153160083e4e545c5914a5d18a0d2285a57b6452998500e91f544881518e621002fd8a569476372899100ae95b23e65458261c002f99f71e8f
private def L : List (List (Nat × List Nat)) := [
  unpackLow 131072 120 29326 0 15 0x99229401113ea6b3a279518500bcac6012342f9b4ccc9b3286335a497cf8bb4559802f181516c3df436511dfb0e4c8a990478f2b3514204e20457ac2ed14e674c1331cee1bec9409c9c3849c8306314378910464a92cba1768a619c63573103cb1209aca4f93263814350cb547a212c471768affa64a70220c964eca48a5239285917b18c4d65d202ed16047477505212173115114c64258ab2c8f16994bb458ce025e6159b89af64fda32aa1e184b3b85da2c76412c20b65450c82f8f9cd78b06c5da2c42a1398c93fa59be3cb898bc4bb458e1f34e214874b1ba5cb62ed1635e0b2084fb32b5f1768b2274628528bb9768a43bd44862ed161c1cbb44ed6e,
  unpackLow 131072 120 29326 15 14 0x39a1019864f9f2e7f0ad0cc7424ed358cb9736cc6fe52a32fec14fd0e72c6d613fbc973dcb57e73582cdd1b1f8e574664b9c491b198afea4451339516eb9d5f2377d2c80931e4791e5c0b2b6b0e5f8a4bc6a17389e18b18d6068269364f15145ab186f1b3950c9988aaee4a5136879f74ca89074ee301b9b2e1bede713523481ba2c8bfc553f37ab1dc6ccd2041523c881933cd168805f3af49dfa4c9215b0f2644924dcac28688c33c814710ff484c8f345abd8d1d5c4848d049c153c4b29871d01da21a0d8508c57033664928d4e70e5e8c12460edd89ee649971cdf94f709cc04a2329cb16540d57935e931450f410db7855fa21069597cb6741c592be692dd4673c48f5289a90174ada44fd11ea715e0cb660494735641b8e8b25a60726eea21018bcfc54f734c51dff494de6bc32adb9c628eda6a50e35fa584c87b284bb9269d9ad109cf05c7233cc98220bd486697992e8f19899726b8b46839c508b80e73434017c2e2881364d761d0f16aa0884836a52af117de0d0e662d14595177fccf98f3cc3441a493cfb4e730b25519a358f7228d5843759602ce9ae6f22454e1b59d053b5592373294340ccba578335c0cb2a8a0e653c5301a199f8d6807df239549b1acee8a74162ec69e380e518756132a9cc5b4e33e94842c7014d72051c50423d1e19d58c3989f853555a1f54af3e5f1d3e161fa08f7006c74365d1a8629afc657c2eeb9858603844b8a299e12c24b5da60163bb419b38e02a62c33c25d41c0b7dc60d72bdf97ad105745cce376849248cb1a4e893c3e1ed69261caf3f28b0a0c049b9e7ded996313a50c46e4f8d3924957f0f55f63c32473164484c0642c73e631557485024fa2321615324f91a67e03159180a8b43c82b66c6695230d5da85423b501c5ccdac26dfa3a551c664ded671833be71ef14daf6aa60,
  unpackLow 131072 120 29326 29 13 0x629a93018bad84a8f3d521b56cd6c83f0342ff219e516cc5faa29939e8ecd85a454e32111dbb8423c70062b961f4ecfcc85b8267f69d33cad42829c30151775106c88f83401b9bd30da5b351b242c1809488b46a9a33bc16e65925655882fe79f538e2d2607e2fd49bef48570308835111d58477723c3445731b2a87cee83552a771b7a0f9fa4cd03c0b9523ca5d46c1f407019818e08a98d835e6ce3e897784bb131f515534af3e58d2368097f24c0c0c20e3fc49a9f4d3c689a535c392f64de2c6c12290110c651a6c9010216e2f7d1b93a6a8622448e26caf84874f1b651147428ec55fc2087089e06e307a231b1e930047aca4b3228a317d70c74a572a269b1a624dde4e4d7276196690ec14582b2dcb1d1e8b9e2611a370e1be64bb386b31316e107b49dbcca7229971db68ca2c6f143c6519a24d9a063358fee9027083843d7f1f0a11798c224522e2d5598060bfe64e7431c314769c8ba603121ba95b38e2ec425934c4914e8e1ca481336812be28f28e3fc73c589dad0de466f883304a618c960e6a48313518010b08e937c2c9e170ba641652122593923a4bbd24bcd23db96ad8ad5e6bdf70bb1b3490928588c3e279e10478d877a53fe71405110e444e137999ed4dba9a56ba24a31d580f89474a831481ae4cf1412f2e17ff9423c624a3bad2b01106f49db252f330d2955f4c2c070bb3ee73d1dcadd04d063a601a3148c5077434430226dcd9c499ef71f3a841c9bd2855a225526f208b7a52d40e279da84447e19e129581a6d0802c55bd1cf092ec4aa14531e2d0f17838e25254ca290fbd80ccf40629a4880a0cd48e0c7a482ac41e7fc96886cf33f471652cab0ca8a32b0923c7ce682694148df9e880c2c69fc53d5017090ca26639834db1b138b85d55ed2dea991dcb9685c16792f99e8098f8694b3a2c1ce09009c74b124fb9fa24c7e279ca365411e6d3594766b37ec1b264cb6c956d3168237d4c160794939621c2f4e3286f6134bb1e68ea7c27539279490455ecca5998339318454dda487be432f1e064f8be7e502add207f4f2e2412e4d6d9a5e8c6ac64874bd01ca791e7e48392cb9193c8ebad4f0f2b6b95b4c9b8e6653464890cc8f46aec0a3b309b84104ce6c8741829b4f0c4a877493507a13bcb7e882df1ac62e870bdb8542f48e31ca60efbe767f300ca161ce32680c4a62614560b206579d3d49923fd22faf8fb36d626d98c19e80a93c281f638e340825f64df9cc9d2bac8c90373291f4ced18862d3e6a96cfcadbe7caf3e8f1a030ca92835ea54d1d75cb43a580a2ff59fe9983f05feb4201192ccf33e67382ecf19cc8c78e7627398221ec4ef3a65e148e317188e272732041401fb3cd120728a3a7e9cb5cdf72778a3d83185bcf5a6b0f4,
  unpackLow 131072 120 29326 42 12 0x1690e810019b31d6ccc3ba66e734e390a4064c22dff3c2b92984c9b666bc4160a2a14ccac9fda42e91838cd0a465bf39b09f6aca1a06518449e9831d14c67b2839ae154fcf2a4569a30121a468c4589f8a4c229ce710fc2769662329a734db5138da28b997c04d3ae5e8c34b320eb8cba09e9b447596d28d5045aa32b2d98f48e66e8d6f2c0c90cf4bdb2830544e89a0ad33707d0f34dc1c94cd3d266c34ff79dda88f56765c2bb51f9a0fd08b0c6867e9c28c7bb66f0325989db4884f45c2c089097de8961e18c2274b8fb3887e6412f274d1511497ec6202366d15f88fff055633c1db14d08914547c34a71c2d8b49861b42c9c95be8ba90929d32d099354aed49262266f2068d2db889c52afa11484cb5a6f53037099c44fd964b5a1b1a227b88be86fed4bcf14629418e48d631a3155fcf4545d1840029fc68ac21160d2c40933ecad025e141a0293cf4d45c6c1e44e138b30a2cc45d8244c97aa060de6bac26169b2c0883259cc463b97f28a12a714d44011ad3c72d46ffd44f89d440f4e269a438f095458df9a69323b7e19700ce12763330cb11b44dc14796747212b96cf2da63a964e89c1f0e10b1c7d2f9597b50cf38644f2b7aa85d0b2b2484a61fa20b14d52c746c413c1cbbcfe0665ee4f0222e70b628615339c39cd20ff965f2433bfab390cdd068c02f83a11ad6ec263af3694982a0cfd63cd52cf594528dc1cb8a8327e18ca8fdf28c3d3ec99e288dec8598932419e1e28e0c49e13092994088eb8783832dd15a09630081ef410421984d96a78533db219715067a7e773fe3a4414c3fe790460bd11440b2d297113f639c68d14d443ef2dda8fd94edc25daa3e6792b8def284bd534318fe78be70918a39b413dc94af67a91334e97cbccca461d532e098c5e388a5b063f6513f9cc598ce6d466418080b4dc7fc032e51dd08679e5fae3f101cf58b35e5a5938b7aa944de7c47a53e401f0e8e81469f51bfc11d34eaee622226db16f08d24aa9ee2a7d9872cc00266755b591ca34f9987fe12f6898de8c00c7b0b335799080c57933c133079d9349264dc242b019ef64ea4072382bf69e884ed8841451e9fab2a4ab3274773f0b1bebcd40079433d871f74ce682a0bc30dd1253885fc8caf3e971ef3906508ed7373b45cfcab2c4f1b0b7489ed8a448607725b414ed0a8a05f3835b0197fcb67080a52eac15a55bb88bdc3387414dacb8228db23abd249e0e9b88f79505a986f8c716744a3d481b4a8f81c8996371d18ed8dde27e5f46951e9250b5e54db39aa1e5651fcc87112f7414f2d030e734c3ca31d1a52984895f385c996dcc3f279d7383b26c729bf266d0768d9f434934c44671cf19b7d8c81a879e4cda1d044da5c89b23a8521ba0df327afd4e2118af4fc6c9c8736d19c36126006c8f33bc15dccfda85d922e611bbace26e73503fc3126f8ec3678a6434518f0123d6681f3a049e464d727462b3957b7e80dc906dbc36a6158f48af2553f5491152d0e5b07a3920df9823d15ae52c13b58229a90fd24ee93fada13c9160c70e62e9397eb0a60e862a81dd989b0b44a000025ee8ca0c8c3041882ca2189289ea260072c6815840a478572c2fe3b1300eac07ef942d51c8e8dd54476c34ac9b0bd0cee5baa368095ae0f58e7fd73f7c18c88e462673e38b51eb31032466113e799e478dff86ce9493599b00e18c707032309ffb0d60c7d2535fa9d17cd1ea6daa359f19068f3a488d1,
  unpackLow 131072 120 29326 54 11 0x461515108bad075c13a7593400ee7a6f1a34111c2c4d0e4794e32da1cc914ae671a83a82228d8b2025f272b311cf2cc03e7a034b6f1a980cfeab99d3ea3a1454bf3478e74b992011cbe509c4e18d49457cebfa4a1f30429fdf8a7c86a743e811197916b65d5e3ce999148d3bc676d3e7820d04b1a73e8029f914a709e925909363094990946c5a1f3793241c4e9805f6c28ef18ae0bbd64417418e1d100e2c6765643f499570d0aa905639bc99228e3b08d192e8f9ce84d4f4a1fa346619e18e69887703fd9a6020e72269b346f41843927427d0216b48fb5d62447c6b2b1d159789a3a4dcf40a31ed4cf61836963ed79b920ef0864d2369f1eae0ef653216237092330bd3058712575976d8e102561d31b620000cb86634f39351f320b33e738639379e0fcfcf07b293fdaa8860af8c55cd304f166d4cba2635238b199b3ce836485b3098a20fccf2e773043591b4a4d64c4e23357f9e138cfb4896041b7137c0ded46aa43e9c1ca3cccbe95e72efe168d0f30e6bb64834a03e0f22c725a603f1915cd7a169fc2ce010facc0545522419122d6096666b6e4db69c288b20a5da734d91a528bdac58e123ee991f10c2c6d8127e514718d2be504d30699f308f08c68b135df1ab40c81e5b543b660f07884e663242e571b900e2ce63d92de89934d469c6e592ad61b601615e5c573005a445cd1a6771929f899a30d6de7d1d41fda65d4ff9d3e4d22011135892465a462c4795150d6b24d61350c9dde15fea76022cd22010cbe2e4dc12e2e20268e1706bba4186188fd221064832fa419378fe128a4d338e1e9e4c6e467fb3f8616f81054c6c6543b921c48c594821d3a1b1bc3d05aa7fb13fe91ab4cc7d86d8743ec17574e4ea7a3639d02f87898765ef24ca4137dd0c20ce5c327a1e02c8a1a6fd399f094868b036513847009aa8ce14ccf243ffda22e8a8e45f104d381d5b0ab2e83184555a2ef5066ea4f7433a9f274f4965488391099f113970438941259b28cf02852c42ae3ad988fa02518a330b17e3503a273f136f2a2610afa03cb91205187f90b14bab43b699ee0500a25fb85736a07f917f65a0931e717aacba265a1b2d6719540cc010a94325219a60835ca09a317b1dd00f54a6e8e2dc71a8a10ede46d4398a15f90edfa7f0d3374203b1352a744b468c9ba79043873054363a3d08f9b482ca3cf7206ecef724d95278a9ee64d2229c2738cba20f49df4739d3cc818c28c77891b82e769cc00d56072213f6129e1ce67481ac2de51e592b34042fd29d395b0cbf4874fa290a9e5cd6e6657e249749a758d008661d3696189e1072085603e86233612078a7d43dc49dd14b9126c38503019e30e602509f41111b6f4cc92740035b61fdecf0cc70632ac19dcc4e6b48aa73b5f9c5652fcc51153d6598e512978643d23e3a6ff8febc89b227349c018fec8b3cb380119e28afe0720630aca5f529e62743951879b658e3169a9d49ae190f47ae6753d42f918dad514e888e4ba31c714e59a3a4e47401bd6ccdce6ef9402921819402e547c3d301a740edaa64832c6b196c8cc0c6952452417078e8ca87fd286c92b8ce5d48ea73fd11b058fbfa7c5938241689d259283713cb51cab8eb5263a03a59a087d15974a824372aabe0a6da64c9307ca2084e8f474042a209ef650a9284c63d7a24d88bd1663552e5d16060ba1e56b3392e214d4fcb667c1269f1cc38fea2918336ec9c690c50653cc1deb20e492d9c99432c5c9b14cda7a86c27e779bf40881605f02ded12cf479c8386424b016a3ca5246044292f9487929c45c2f18bfa5d7cf63069ad40189d515069285d1333f1b298d08a7d0e24431f49ce0927ed84d9e1acf8d8286b8f33f61aee935f07db334289f018fef0695f40892082cfd1c69e83aa825c2cd26a790e384299360e1da78474ae2138d4eae0741938921bc94d3a86f5238751c1d0e4746a4b34421bac4e44090f7,
  unpackLow 131072 120 29326 65 10 0x7d5433b19c3acd3346da23a3a97fb0bac8677a3fb81cb24f3cc62603b961b790d2e8663c3ace9ee50d28e63013c4c1f3fcc89675733f489c668f65482333b6a994b0b7ac744436f9219211d3c778d3f0a9afd90c5070642d6ea0de4c89e3f3d360b1d7c9258e61e0551dbdfb0cec42a5e27f40ec58f8a2566a26b905398cbe6519a0d7110db4d8ce25231bb28ddbc70a6440632f814a60992a60cb275e19aa906ea71503ad49d854db8268f63bde1c84cd1706b1d35f59b0ec9c567a9742311e084d368856a22a320f810538a49a223e9d4250f568ecd3d8d1a218fde646ba3a209dfb4c3a8404e275326434c4dc6fbf33bb97fd0a5d25d233186999c1116e819e4e369d2ccd1ea652737739dfdcfa1652042b619b288d0cc8b1441719cc14f1e29ce358e115e3cd3eb3553265e979ccabde62a62ec39ed38af3883593ecc1adf8db4e77f939c49e4ace4406b24372fa0ee8e3b6715438511b8e0cb6a6e4443db9fe20e9fe6c9b378d9fca0e30e7bc13fac958b0f71e686837641cc490606a3c135561ba3cdf5683cd3dfc18844919c604b488b94eb4bfe26c4925dc9750cde86797f3af8134b1012e60f03cb99f21ccfe8904734f91bbc92bcc66064b6b9e84ad42a60742ea9118ace31e4579233e138a0a0a2559622319ed2cdd8c695d318a9ade8e534733e399c1b194e22e74d94248a0edd054876bf368b9dd14e0565d1d2e741ef1d07ba80c639659a7f491b871ca29c89bc80e6e089a44e129f205110e69a2609b1a40516c07482357097e987a0862c34cfd8c7d8f7ce43ce2b301f80d824e626a2a859907ce47c5f73229e15d98e96d1817094318d70a874528f246e14d589f4651cc34b29983909865fc93fac1fb50ee60853f38381c5acd6787da22f8317d48e3f06a6d2e99176acd1306fb6393b1cfc4e7066ced2d0895bb0e85a6da9418c1ca34ef8e5ce23dae206e0e94e7fd43f7495e50da4e5a0d41fc1d3c8e73a84063786a4d691b14bff731db1047ce23c629a2a9f9c6557c2284bb3a471ea84edd8689c32729d6e53f02d17331d89ddbcd24464b32a949b0ca7062652a2ae817cf8d9ec6c0342dd9dc94c9106aca352d1d704c1525e1237d41cf9ccc1666a236189c5ccedd6795c44ca9dc5ceb48619032759b6d4ceb6804d321620c450e6e7bf8376e1b6b8d4b2b26d37a70e6250c405143411b210d8a79a6a80376e17a9cdb3844163eb69c6b8ca567fa6297d9ae3ca3ba95742e129f6d0d80e60134a201ac7cb8e46463394319b52ad0a5bab2f341b300bca082df30149924937da8e1e3dfc1bbe4f0c86f9444201cf6ce4e47fa63dc69fb88bfce738150769cefcde846d654405a1e60ec1a7a633e221e305277492d92d361eb44f9a06d63289e23c84ede26fa32d9021c98ce46b17d3a631612501c267a437851c360ee2e647b23d1171e0fc94689a2ba42ffb4fb485a9742faa6834ec7c955432d31f9d0d0f46b64a35d92ea4cc8e5862442e11be0f94a92252e1e9e3490e0073ff38f49dfc0d2126b9545ec9bfbcec0269613868a1be90ce487343c5f1b104d55672f841f91d6751ba473f527999172cdd4c58c02f451b339079e786b3a77a04b0d77285da42a8239d5137075a33bb99c601b290792e4214a81f8e28a3e57339ba30b914685c334169a312ce5ea628c414ea47e8e9ce7b14355a96990f4ba77f01b06d18b4b45099bc2b491c610cf3675bd3c541fedcef3878e9418c9608d25085d8730fa98168bb3e63aa3a999cde4f010569934f51e00163029042342213629153453372a3422e14b0ca6d7b36571b628dd7e9cbd28cf1a6ecb6247b37342f13144f760712e534f98ca5182a9a3a46cf471bc9f96636905e10dd7c9072499225ca96618a98655d22ca01aea0985e743631969e3a109326b7d42e821b34faf868da391a9ce14ea6e729c387c1d48cf51a70783ca398704b9726c7b36bfa0cece4fa6a3b2fa79f31cf3368a93486d9c364d0b06f77393b9ef390d7e57264437a3534be006d9540d1a32290490628f3cbb9d71d07d8838937cc9c110f6186425517a93fc0e6806e5238fd9ee34d1407a1b3c3f9ab80d6c063bc3a431bf24e86a90f3,
  unpackLow 131072 120 29326 75 9 0x3b8e9c138dbb66fdc37f49c464f4cc6c10380c9b03cda666c903fdf1e870ef6a6988318f18408e8166ae838bf9edf8f3a467073dc323859029e7441466a134e4baf472143522154bce8da71fd42bc1f4b4dfe65e5037049e9f9033c710e2e9f1ce5cf6fa7d9a3dda9d100aab4799047891f1b50fbc74c33bd420990cd188928346040e4477b261d73d71a1940b5406f6b3a3b1d7ce39f837d23cbd90d54a00443b728ce1a6f0da0461163b6bac5c0b44263d43c5a9cb00db9a713b39b69b598e846776737349b85cf016750335c719940cd386d6738539d2b8e2467a243a319f928e052656938741ce40e0285ffe366998904b5a673ae5af494060cda256f92e3012038f3b0535235641937cc4da749c213696decd5fc70f833278c2ecf7a47a383886159a8903a7bab30c299ac8f728a87e3d8b10bc0d6a26c182b259aa10cd546b4b60081b585612473e29ab691d98aefa665e22c217c5caa7467ba2ee699e10a6c87cc63b4f9c45cddd66e0136439d59ccb3083dd3c9221040f6725de3440527570f1727c61351ea2b852f8263f738539fb4cf4e0896c3b761ca1d060c60a43c07987b4b13c7e4a459c1b5dce1bc680e35c39af54d720880e2f04268f51d5271fa403c1aff0bd28524e3d2c19d9cdf04a27e39fda16f4ed6491101ab0954c9c2506beb2cce17f8cf06e6bf42f639c94924d50f341e9c1bac853e02e7e1ad80da40944a47623219987e8b5da61fe38929eb34e63c6e9e37171ab7cca866e6d39489d388f3227dde35969e4e90b0a6a5e40f720924fd94895235d0162acab7e875335f19f8c90584770b3772226508e1a7e4c2dcc1052501fc5de740af93840b4406c0f54022157ce7caa44a434f214b8cd1887da3d2b24e8cde2069ef3ed29acd8b2d870925833b78d4d7a050662a6e0e9fcf76443572b46856d8e89a4e0e01368fe58ab4c473f242f16da89352513933ac1983c7df25e1b35ec98a7cf8ae72ce3c591cafcd2da7b8234e09de14e0fc6f6e338da009908c869f637871eef0f53c7c1338c69af8cfb8e814845bd9b6e8f4ca807d3c2d9c9d9157e7c174b111e070b09281b73ef81b9dccfa6658d3c1819764a2e04f713adaa0974fe7688773a2b960290eca6bea339a98d4481be94a943389a19904de31fc354a33f8ca1d8651b3e531aca0f9f269e148c31e7fcd18464552afa9aa64d0807446343351d98d44a67ca2c1617ad4f1ce68d93b9799ab8f6f063793e24976a8ccd476383a7b1fddcd3c26ce3371a1f37cc67e7b0039909b648a746739d320e928f8f2aa6f392aba9bd7cfb043fc140ad9c334d57a65d6331919b25076c835541fb97728dd04794b3ad21d2ecf712887530f4a30e8b4f268154a3a2b3dcb32855b527a513364dbe065da3220187486974cdd62cff0fe80e0b46bf247f31e8e8bd3e811a2d2b98e16545e5995312c144b0fd1c5ac35abb21b98ec7c7a743b129cb10de106529390b25550fd547dfa2c2c9d6e4e29e75ce3a609b644ce3291ab3ae89e18ccdc06a4838a5a456515f8a2e731b917c91187e79b13cc699d50fb3a8f2e481b140e0fa7a6c87484d23288fe5669d72718998d4e50e68f041e223a55d19e48752a991a8e8ae18609c291e242c4ddf06dd737ec9aea8c6be8e5141929fda0dee2499f3fe3a0e7cd95269a2363ecda28bf60436d2be795f54a69c826738cd20becc8f86e8f2b67191f51cfe76d7331221214b5c676e22e6d1345d11f48204384e94e60a7a0594546b29a6190a28527d428b9f554ddce44d3349aa66bcb4ee90035ab815c409e8c63383b290f7c0b2f66ebd386e1a8bcf8e84a144d5520ad8d9f4728234bea2ae1285430d9367da6bdcd7246143401d294e12e6ada2129a9932241a62534117a814f6ca14e67b525000fcd0b7f25f332b789ff2ca8ca703a409f1c30cfab26bf03bdf1d700ddfa6ca232199d5ccf08e71d234e19ae68daa480d73cbc1c410de4c729b3482a0348d6d282a143122355d1f46838138bd1e720e3627c38345c9e000c8b063ee3e789ebd8cc2e51ae2e499ba58e620657e3acb9e9e8ffda68903e0c9f3e4ae6094ba3c749c0310b60833841e39d56d0a5c654149a5142b8ec6a77de390c1b03cd8f06c103eb51a130d8d4621237599b8b0d85697b7,
  unpackLow 131072 120 29326 84 8 0x3aac9c118e4c66fee38931ce24e21271bd38601c4f8e7ca741b3ba81cd74e98e70eb384c1d4accd9072db35f51be8cc4e464b83538a0408df68750639b21ea10ff5e87a935e2977bd1a3e6dba405a17dc4c14c583c37c725fe0e5ae838730021585cd4406e5c32711bd98b7868c2a3d179c684cae2866d2acf9d05c9894768d2a769e470eae062773aab1b8a0e5d8707051959f4608e746d93415e157e47b0a702535c31a06cef9cbd344316d561477104723334997428c3904bc7342819018b0526b983b031c4bce0466f2336eb9d274e92671ed39b89d85ce70e743f3ac81c12500b2811b3dad1a8f4d6ba5f8534279bff0d28e77603d539d68cecaa76bc363a1f9b9052c8ece2b019a9f4c00852e034e89b478ae087a3940a61e1fcd1b87af723002a614b2c85c3c4094a0221276882f14ac717254d9a08ecb41121abbcf8f474792b6c9cbd10a7e4f913edf1c478ab508536790795f30c4e25bc036b8975d0c36a4a5c43ca41ab04db25baf1ab491368beb6520228e217a04cea06c153f8c96b59208a74f93ad21c5ece8427296360e9d048ea0c75613a3f9c86cdc9672e13ab09a0acf9a86fdd3c8398ea0f174714e3ee921578fe146ca1369f9f6a8fcb078803a5619820ba1e78be46de1a130cc986e46479c96f0495465f16303214e04d3a0769538a3117b9066270ae27d59762cd36c94a82fbf1cc20df8043fe420a97058a6806838380125828e59ead2b72692313062526d13281099b30ba443e4c0ef69b5ecfe5e1afc1d5993bd077542c862a1b90f00c5fe5a1f243c9bd9cced04e542f6b9dfa0e598712f3a0f9b7c8e91e73943a8e9daacde266f4f38019b6c0da1a707a3bf99a238f906777435341a83cbdee869a3eee16748e0ae91a527649ce4d0150875b3d87212f0daee819e2ac72017cd9085f0144d9a1954e14c646c36db94a38c7b075ab466e9353903705f6c4a5f1f3b8e1b665c4331717d94b6fc5dcb3bcf0ac911b84b35438d78c48ccd74586834c41bbec8d0c8387221a1e470f77a5bea3eb6a1188ee625dfe99ce9119c934269c33232135b0ae5846b2364f98b00f1c872d737d69c2e8e1ca70fb391e1ef20e50e718e3ba29977cd83a6da244cd9df08fbb28ab13e43a2d8cd5c071f33b139a664e39475db37631f52911b86b3239901fec0bcae93093f431df14d8487a26309d22e6918b08e87245ca08d5403e7fe8330b1e6b4b736b3433a481a4bccfe64e04623da4a5cafd86de136fd161a0c0e847c8366314b84c9f24eb41e1c1485965467b303b2e9acacd0887a8c3cbf23d58d05652de33059a4b8c31e6d943a519e5d64c366b7a3b1812564ed74708d39369cc40dd7870e936d61d374e4527139355b1ba88dac07c9f3b06a0f94eade67163cb29ba2d0e9a6aa538ad1a814e7fc685d478c98f15160076e03669a2874de206fc73aea9b088af4078c93edf96960becc7b9253f7227ece00e8b92302a1cde0d0f28a903910a01bcc0f85a00312b99d413b405d06464511d38b0b8744e373e9e950c8e083f8358a1c4393a3293492d0e23770f54c88683bdba68c8e8a46ce0329c99078ff6562382f5619854cdb47152292a9dbb8e80071eb3c051b8c0db64734d38a69d954f15e771637689ae2ceeac714d39429c444e2226ea8355b1ba40df0483fe3cad99fd0b99c85e03f7997c48f2ae7b673bff18d08dd1e85e23775a38dcd1ea6ac5372a23228fc3c6f2e3ee8226d5049a708b37821d100b6ec6507527817da8d1307e263e191b4d0eb78c24e2a8d9a340c1524e4b2e8a167410af693f138999b92cbbd4766948a11a220b8f89ca038b49d9c8bc486e552e8519e3acba64a0e3ca71bab8d1a076d239dd1c778dcc26ad037721d958e3566cb43d0699d38ee04772a42219b3b8eaf066b7350996c7ceb42737a37879a1e4e038628a32d0a27f4e036785f3a661b9c4e50876913e5197bc4de28833145d81aba8f8306f563d181f6fcf1667d4c398b1e534f1c266ce40a215450e2f87ada3f8f1a690da9e83c3390017598b474738046461f27913f6889f3e64977a4fbbe74534f2f12694c99278463b161b528e1686bd433711b2d8c0646b29365e9f3b0da1e8717,
  unpackLow 131072 120 29326 92 7 0x3a1b9c6fce31871a938b41cd10e81e744837d61d5bce61471443b411b828dc2874d53b229d43ce62a6e89380c9d320d4d67061395c1d68cf8727e353e369d830c7ca6c2d30731edf8e9428c243fe79f5d8d1a25d2036cd108bd28026428311a214e520f287b43b9f0d2ccb6bc4f9e35dd936086e985dc43d4f98d0cd81a59fd3bdf138994f0e84cb27ea1db28d9a43f7b380a9f954fc0e971e496a1cc24ec4a858038639e69940aa69bc351d9eb38e802836f2bcc202e4a5f8c04e2bac99f926c7060f235181a364bc66742d414e16300c22273c539451ca3ce5fc718d38579cdc0e7f87068374f1d264e45870073ac39b5c4d4c8702b3a6c1e4f4eaae69e037c61a078e4ba70f337831b554dfbe618e32b118db5128a6bea330899abcc4a67ac4450a17e80c29e7cd134dd9e808daa64fe929f6164ccd49c908d375d9825cc4b469d740a71b32cc47a91672cbe98ea0baae782636991335cfc586b093d77a34d8cb2261344dd51be88e11273063e3d1d141091cd2133ee71fb09097a795c33611d1a0d418817c4311215b8e5f2825337f519c18d0475dae327695b189ed872013b6c1d15ce552735a38951cb28e524722d398b1bd24ea44739c387c1d02ce3386e3139301d0f4e8d0758e37f09b594e5c26ff0398c9ca5cf1ac797d35121b2d0c8a8719e39519f110b3d65aff3ad6a0a88c79474773c501eb10ce06710041b59c484e7928eb74022a18c0d2b259d42e0216a28b8a46d942ca8a327ccab4804d43111b878c6c094703db327c092b4c5e9d4de21a69054626ae82b0e1b1c917d67b0b31a52d7f4b7987ee04442932acbdf49a81234522d31028a6981374499614fbfa722d2b67d6ec0af0a6da03a6c14aa0e83c71f3381f9bf1ce6e2703537d81a61cea4670c737b21e8f4d1ea6b983b3f9ec44ffb070a737f79c174ddd06d61382e9a300e62e6d7b2e60987e4b8b07e4c40bf1c06cc5ee6f0a419b9e3b4ec4c5ad5441c1c510fea8796b518997108a93281e341469e11109f661d0337794ac4fb40631945fb1e7d10180995834e81fb2501ba70f750d59b7b4c71e5faa352719460e16044f22d08a0e40e1b435b23953991953fa48da62f2728b11176ca85e369e1d600dd046dca3b711b7f0e4ea874336151d646990073d933811d670e93e731e38e11c388edfa728a3a451c0d8dcae76073a381c804e83a74f537271b3f8ebaa683f3d179eab4e9d26cc7387e19420c3c06e463812a50a0f9b46ddd3a509fa70d2226610365721c80f32e7d41371817274d4a0762c3363975c09c0c842145231e8f4da3086fa3c999c9f8e212574d2fd4a4838f67e3c144664990d8db7654f947299bbf937d85b451f171aac113fe66a313c41783901089e14410218a78e178781a863e10e2cdc0a1fe8301d17ae0835c1956296514b8c9f1c6ed52f8c95a1ca9a06518394d9d5e8ddf86f433a8c1d330f20a74e638109e09cdeda76b63fdf1cc68d15c6dd538e89db54fe087aae3b3b9be38ee366b623416a02e4d0947b152ee91bb14e2da8b622d491cb84d248859a3ce61bf18dd146c32252b9b414999c601f2eb71af20e38877592f14a1f4cde287c0c37de90e1cbd5c8ebc35af93450a11c955141df190d8aa38756250d31a89c629874f649fd179a83d9e730634a5a6b54be5e440735a81d471dfea346335d8071ec829a66d71d7f870289a62532d280a1cab8c0d4615b27b313a9d012e76ee39d41c7f4e41a741a37709cccce43e70943aef1bf30e1f874d036e59ce54de086e7f37e79cee8f16e70f23f329ea0ce36076bc37191f970deec79af2e311f22cc5ec778c34719a33cf31c6f6a3e011e41cdce28eb12b6821e90cb846b96373c9e0310d7c65922c43a09a8cec4821e3ba21b81ccecc521c29e2a007cf98e666c378b9eacd071c7e0b3e1999ba148745deb3d6d99914d2207b5636299b72ce4b070a8441a194a4dc9484fa340619e40ddc068ed40021a8c4d806639037771fdf8e8e885e2,
  unpackLow 131072 120 29326 99 6 0x1cdc0e5e671db391d9c624e560732a39b01c618e4b4714a39fc9cbc0e63672f039719b610dfb8708d37f99d638e16e706a3a299e104e8dc746d3bf69bb34ec6c69663fb49e17ce40271513ace993d0f668716835359df3cde367fc83db59cec8e88a64293cd39f46cda3a6867281e170a9232489e229d297ad8ca2c5f052f24166e521f876ce38249e2bce25c8c6035321b57073ec600c3d8e9bdf8bc2c57a4424912dc52b8ca2b843731e88d2dc08b5239d49164517365a5e2f8c14e14c8706f4f3c212d328efe34dec295f145e8b45a65fb36919f238c5bc61e83739182e4e6f47302395a9c4e8e4d672a739531cc14e5d6738739079cc4ce39272cc39d71ce64e342727d39909c9f4e4ac72e338ae1c458eaac72163df89cdd8ea20760c36241bf8cd2e0752736129e634e2ac7c4c3ae51abc8fa3c8c782f0c1cb6cfd8e81c340fb21cf8d58261b631bba27cd17e6642e41ca22a00c3068889335095de4ef2c893e4012196b8ccee630a4a131f43d10a4ac1e2ba416bb1002e62e14719193e4987e7b762ec89c518c79c61ec3823bda18f1f861dc32fa1a87d267e755236a89f0d8fd746eeb29cd94b90e7d46912322a4b29cdd5ac92b356c98788e78271cd38db9cdc0e65e731e3a2c1d20ce862713238199ca90e724713237e51cc20dee273253bcd9aa98e42a6eed37fd1d148eec86f763ab81dd88e2b46ae130631d8a4d69063f729d88f34cee06914f3a3b91e90b6b8731530b421b34e8106fe43a869492cfc2861cf20408f92d15369019299432569133861e5201993b1c704e89f149cd94cc0d7066aa92a3e1e0e4ea02cce139a89e250fe44380f49429d0190584733634d01616cb2827b98306b2341500526bc73cbea052d35427c4041b71fdf0d910611a31ac9c740dd0a635733fdccfdcd9207539344b1ce70e45872b739371cafce4ae7221399d9c9f0e472722339381cef0e7ac723039201c8c0e04872ef3add1d2f0e2e6721938af1cfb0e776760e38ba9dbd0efce6dab3a1e1c028fd0a85dd3c039b15cf6e46c7d3bf61ed88fe2e55bd32c01d9c8fdf86c7c34cb9f270f9ec79ab3159a1178ef5664d33d10962e0f7b68da82926a1900cece5f57295c25220f2487d7327cd1ada19b1e59672e5c1bdc8ceb88a59410a17d88df2c702336529fd64e17648245e87970cccd6a5b033fb29a30cff64686b2890997f8e70968332e1c99ae4bb445a1a363618240ecf674cb38719c97ce696719a38cf9c3f4e56275ec39cf1d2b0df22729939181cdf0e72271d73add9ab64defc7aa236611ca40cb5a6cb137a71c92cfbb873d83ce01da74f67c662c3a629b1d8f3de66d747de1cf40f66465a83b2c9d460d2506767432c219f0cfaa91ff35e3b25c8bb104d613c9a9fdd8d93ab6a52b7da1ea8943e904151491b714dcce5a5c3684a1b24896883b43cdf1c754fdcc53cf37382112901386d19365599ef91084610d2d1599d60fa66734448e729ec8ea5664783afa9a19cf0a499643896a06a0e5466ed43b0aa583e6014434339d81c70ce326744f398e1cd0ce20e71f339b59be08e6506f733a1e1d06ce29a72eb38741c5c8e79a73863afc1c178e9a272c43ace9bc70da066cf93ba11d308cf14759335e41de3ce9c475c932611ecc10ec477522bb99d7fce22c6eb841a01c794f3e8746a49879a3d8f854623f2997170d0fcc46c942c4a9ac20f7fc79c33af017144a7b862722c609a240fb5a6aae3ecc21468b7606c543b2418f64de0a78d03b9a99f50ec348c6044c81b5ece9e266e7441d9a158e298705d2a3c1a958d0ec8aa235fe1a3bcc78263b4333d1bf84e7388696,
  unpackLow 131072 120 29326 105 5 0x397d9c898e4bc726f39169c918e5447283395d1caf4e4c272da39391cec4e48672fc386b9d2c0e6ac717f39781c480df5675a439de1c384e7fe6fb539819c9b8e442703437081caace0a06d133c091be84f0bc7ad7308b9d054e00283d53c831c7a8fca8821532481ceb8ca1665763729992f8ed0e6c4b2f011da7d0c40728d33ba95d00e98a78d1469c1cf88e35478e94c8c1e0b900c8846145cb9c3a115827da82c3197b95210e78644751933e4b6c0b9fb2c121111cfab648fd3603973a4ebe663c61e409d14cc57a46a93116a2bc508b06872a61b959d0c3a25d263164933ccd366619624fd9f718e5ae729b39239ca18e5c6726c393f1c830e4967296397c9c7fce5b473ef38da1c8ace09071af38e41c500db82733038551c4c4ecd06a9c39cd1cbe0e5f87a573ac79de90effa74c238de98cc0d95660e332511a604ea066e173ef21e0d8f1366a7739ff1de34d9aa74573bc11fec0dc527b7938e89db9c9e926e10454c99670f3346b3d364c94730fb4e81602a9d1c5b0b73a769343d9a17510eb0817c3a6a1a21100ac77f33a4798bb12d2083a6339d98338dd103e5244e9970810ee67b5e21f23ac68bcb44de143e714a9cecb0957a321f20244bee0709293de94c70b5d655cb410712c611bfa731c393b9cb9ce3e672be39329cb64e21273c539641c9f8e5fe72de3a391c660e9c873ba385f9cdd0e9266f32395a1ccb8e676730339f21c124d6ae6d0639599c718f08c751d3a211b408db5a759935401ded8ee88792040ce1ba6cf23660a53cf41b304fed05bd03a591ada0ec1070db3ac71d71cf4f2554d282298a34f44c6c1f28cb1b05cb650615f34b01e45cd13e8ab12be91f160ea987c6239e621f19233699523240a2905586a54e22bff234613ea6976f4c77a0d94e8b07a703b669cbb118d66f173f7622e0cc52a6b6e3b55222d4f1ee73a742bb5a8e8d3e266f022dc1bad8e494732b39271cc6ce70c72b139171c614e6307253396d9cce4e4fe7271396a9c634e48072d43ad51d498e38273d93ab69bb4cebc475483aad9b5e8e29c6fd83b539e698f59a6c2c38509d6acdd206b9a37ab1c38cdd9c7ede32e59ac9cc66c7a343a17997a8f17c74b4425a9d788e2826b843eee1d22d031a6c09330623ebcfbc6a5bb39bf1bf68b74279d5452c18e48b5cc658945f097f5cf3c48f4729e5118250462837524e499bd0a32c72b935ed2001ce97a68332590b4f88f1cc7e1829de9be652a127e10332b9e5c0b1be7d2d32381e2fcf414828b3431d35ecad4c631038bc9a270e6dc72b539431c9a8e47c721239db1c914e534729239471caa0e5ea7273399f9c680e5ba736739ec1ca68e15a726d39001cb14e24a72c738549cb1ceb1c6d6e37431d164e622728b3b799ca0ceee0654a315d98f14f06e6ab8389a1b704e2cc67233250a19a4c6828a503fe41e60cd1c28112390097dbcda2869f1338c1978ced7a6c2f2f081caaccb98759637fe97ae8b018770e30739e57d0786718832711f31cf76e6af43a23172c900506724458122034fce675fc41c198068efbc621154ed193c0d1467a6b345d19d9ce9ce65b93d341c6c8be4e6d753a8f1cf88d8e896be,
  unpackLow 131072 120 29326 110 4 0xe5c4728339311ca34e496727139481c74ce54471b838bc1caa4e5da736c39719c5a4e3e072fa39779cbb4e3b8720239101bb54e1be713739681c908e36875dc39861d5a4e9186dbb3a879d508e9967b1040389c0ace71a6ff93a0999d24e74875013bf91c044dc926a7840c69aed4ed687c1243b31d2b0a4ae63783d881db9516c86757363b999893b809c49429f9067510246be43770a2f2cf1b6563433ba1f764dd4e621d356c9d48d21026db73b7698b8ceef661b5468c127e4ae1a669d34d99c440e55484156498a2160d9be5a463d6831620c68699a71677965d0d7d49d4b34589adb4d59e530294d0970f0c0a854f3396b1ca8ce52672ca39131ca48e4a6726639121c950e4de7333398a1c7e0e5a0729639641c4c8e52c724b3a3c1c9ace35873f23a499c4b0ecde735737df1dc2ce55c72be37f51bf64e69e7387386f9c06ce8aa75c63dc59dd4cf0e679e040d7218d0ce186f763e6d1d26cea40704e3d169c7f4f4de7b3933cf9bd0cdedc86b245e122b34d56a4d38352f1dd6524aaa6d04a3e9cf34f7025db740fc201e0fec0723f3fea20258e38a6e0534409b744f4767f4a43591d458db9876324fb3a3fad22da8131303517cf0f280ae16438199998be1a694f3eb2184ece2cc913e3e7516f48ec186c8c38e0a3b3103b569a133811cb70e50c72a839459cad8e4b6729239141c7e4e4fc7271398e1c704e5de725038f69ca90e23e7265398e9cbc8e330709a37d59cc20e62470ce39df9c798e44072e239601d9a4e7707697395b1b3a0fb5e6e7a387d9b764e356746632d09964cdd7275a8361f2440cda8e818b3b519ee88b5126e392d8a188fcca387425366e19098c5e060893c9819c7ceea080cf43fa27818f182445644ac162ac9c562dc747cd1fdd4ee407eaf26e31c9053a506b8927f32361d078a3f8d24ada1e70f8cc794a18529ed55054885ac876395218c64220a01ece0d9d0aa9848603358943e0b7a46d9b408c12f850ddc49712f7d9cab4e51272a6394d9c9fce4d272d539459c9cce4ac730d39141cb5ce538716c39061c940e82c73a739161d520e4e0740038bd9c6b4e5c8721d39ae1c6c0ddc8715337091d200e436711738eb1d968e390748636331d6a901e0763d3b2899884d9ce74763e0b19910c00a651440a21ce04d2b2799337f31df10e60a829334b51b544ef0074603be223df0f0ba76783244a0730b1587bf034fd19ec8faac66453c311c8b8e29882f439219dbcd19547c143cfd1b19502306c352d511e794ff0279e836c499928d5e66f61455495f9ced7c6f4337dba08e0ea946808379a99da4e5146f3141e6a9828be16a6e7,
  unpackLow 131072 120 29326 114 3 0x394f1ca58e4fa728c39431ca60e55e729c39319ca88e53072a239379ca18e48472a739311c9ace4bc72c938e61c860e4fc72f039a49c8ace5c272723a4d9c7bce43a73b4390f1cec0ea7c6f79383c1c310e51874b03a8b9c6a4ef886ec23a419a79ce39883b83f731c98cd26272dd3cf29e0f8e1ee66153919a07f8f4cc742936081cdd9049282af3b2ea3e58ddee7cf839b11b3053b2c88d94fe0a945509c66559411d1e010efac7f59445e9ebb0fb628a744dfa199d0f318509432bc9caa8fd7a7be542b79b12ce07a78ca31df9aca5034c8e0a36011944ce6867b044bcd11e7cb54867cf3eafdc204a3b25def236696cecd62661b12c3a1cabce50a72a839441c97ce516727339431c980e5147273393e1c924e460725539c19c8f4e47c72b638981c59ce28a73f139ac9ceace2a67292394b1c524e63e722c385b1ddf8e70875d53c049cbdcdbac721736dd9c73cde627b423b8ea08c0f5f46dfb3949a428cdd78642943b2a0ea8f7248ad539599ca10f49e62362ab027890d0905e7831d89f52d4e868aef32339b33899de7d693ca7a83f4f918537e3dee9ed78943050474a3f8f020d39483ea1c45246c51d8e95772a521f19d034c55ae3259995110b428b5139569bbe1266a58188dc31675c7bec208719891783ca90839b830101dcaceb2660962ea117180b4d863d02d3e1caace524728f393b1ca94e508729339179ca64e4c072e2393a1ca3ce430737d39091c958e5347214393e9c664e63e70fe39209cc70e49c727239b81c954e5cc731539ba1ca3ce19a71f139fe9cd48ea7473073a551c7d4db02715336761c570f1186b7932e319bb4dc6270e2395018478ede868d134759ccccd4026ee73a9814b9cd8f27a9635f59cb40e3366b4144181d864ffe25d9d42eea1580f9e47ff52c81a1cecf1f6751739ec1a4c8854478e535629c770f52070a33a3917b7cb0526f7c35801739d06e06e1a3e271de24c282719a4288169e9106a6a9a43019dfe8d74e66303e7ea0020f6e278cc36baa2df4f1429948,
  unpackLow 131072 120 29326 117 2 0x728f39461c9ece51a72b3393c1caa4e53e728e39421ca60e50c72cc39601c92ce5ba72ee395a1cb7ce4ac722c396c1cae4e6aa736038a51c6b8e27274a6385b9ca08eb80708f39a79d24cdf0e6d4139779ea70e622709f35e79bd0ccf8671743d339b270eb8475cb3b5f9f730e4bc74813c3119e58c064710b39ea1aa64e37c6b9a3d239d354c67a960b39c49d76499d8937335b09bab0d8d26e9325fdb2628f10a5d433950917ecf6e67b433bbc183c0f67a639849119941d2c0699522562aa8a8ed826cf942b19aa449a5a88372a3fa3498ae0284ab5a2c15310d9166a0036c921484ca166d5144b398f0cd4b932af1e7895128b2aa7c81284519e98e51e728f39411ca08e4f6727439491c9d8e518729839429cb00e4fa72a8392f1c924e4e0728739369caa0e45a727538fc9c7f8e70672b039459c7cce7e075933a121cfc0e5b66ff53aba9d25ce3a4715a36b79c374e4566eb837089c1b0df8875aa3d1f9d8a0fac477c637299937ceb22702538cb1c2c0eade6c7e348e1dd50ead4730d43391c10ce41c660b42c594a4cd9566a0342219c468c2ac622635dd9b630e8ee6896422e1c69ce06067f937621b7b5019274793c97a0218f4926ea930eb1ccbd0c64508b4b2e1adb0e6d46664474f1e77ccd4a62794acb97d68d99e6f0f42f41e170c35671f33e0b9ee58ce0e6f1935851a858f578a832,
  unpackLow 131072 120 29326 119 1 0x39479ca3ce51c7284394a1ca34e4cc727839421c9cce4e272d239471cb78e540723c395d9cc18e57e723839299c99ce5767281396e9cd90e52271e638901d2ace3a675f43a351c5b0e860726838189d244e544704e39329c988d924770038341d2c0e8ee735337ea9c1a8df0681823f801f12cdc886f25332d1b128c0c47b3f3d5c1d758de767b873187a34a0c73271cf3d7d1645d0e227b07382d1fca101f679c42e691a498faa46e142f519a260f3084dd233be21665056072ee2e299c98cee4e750a351099681025a6e5c3fdf1ece50170824d3716200f1058a683f39b91c0d8deac6064468e1f188e23e7412380c17ac4ce7c74e438811e37ce10aae34]
private def d0 : shiftOkT pts D T 2000000 0 = true := by decide +kernel
private def d1 : shiftOkT pts D T 2000000 1 = true := by decide +kernel
private def d2 : shiftOkT pts D T 2000000 2 = true := by decide +kernel
private def d3 : shiftOkT pts D T 2000000 3 = true := by decide +kernel
private def d4 : shiftOkT pts D T 2000000 4 = true := by decide +kernel
private def d5 : shiftOkT pts D T 2000000 5 = true := by decide +kernel
private def d6 : shiftOkT pts D T 2000000 6 = true := by decide +kernel
private def d7 : shiftOkT pts D T 2000000 7 = true := by decide +kernel
private def d8 : shiftOkT pts D T 2000000 8 = true := by decide +kernel
private def d9 : shiftOkT pts D T 2000000 9 = true := by decide +kernel
private def d10 : shiftOkT pts D T 2000000 10 = true := by decide +kernel
private def d11 : shiftOkT pts D T 2000000 11 = true := by decide +kernel
private def tOk : transfersOk pts T 2000000 = true := by decide +kernel
private def lOk : shapeOk pts 32768 120 L = true := by decide +kernel
private def s0 : sliceOk pts D 32768 29326 120 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 32768 29326 120 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 32768 29326 120 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013cfed : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_ofT _ pts D T _ _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) tOk lOk s0 s1 s2 ψ hψ hmask
end Mask13CFED

namespace Mask13D57F
private def pts : List Nat := [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 15, 16, 17, 20]
private def D : ShiftData := [
  (unpackInts 65536 29592 81 0x722972b000020000000000000000000000000000000073947298000272f574af00020000000000000000000000000000738473a27537ab190004739270613f5b000300000000000000000000000000000000000073c9750a0000000373767780000200000000000000000000737176ad0002745c36c600020000000073e573527670000300000000000000003575000173d470ab000200000000741473c272140003737c73fa74be000300000000000072330001738071f300020000618e0001745c777c00027407742987b40003739673ab6f5900030000000071ef000170d773f3000276340001734e000174c49a690002706e4b8b0002740f79b1000273e3874c0002000073b90001784b00010000944d00015e470001795500019dad000176680001797a0001,
   unpackInts 65536 33355 81 0x824c8245824d830081d1ec2800068249ba5f00028221820781b0ecd5000400000000000000000000000000008262baf500028248830982d617ec000400000000000000000000000000000000829124ae0002822484190ca800038266815df9bb0003830f822922270003818a831fdd120003821b82d8218900030000000000000000d83a0001d2a7000100000000000100008282e294000282391c980002000000000000824282638376821ceea20005824c824f832d75f9eeb100050000000081e31e210002e17a00010000000000000000827583438161f2e900048268842a89fff259000400008103f4b6000205a1000100000000000000000000832581b0ed2a0003841c7b8ff14b000384a80f6d0002f4c1000100000000707af0b900020000000000008137ecc00002078100010fde000100000000f2d10001ef340001000000000000,
   unpackTri 131072 9 0 9 0xafbea2a2abf0b0a0d889457e450dd287d0b98057ca577d641fd2393bb1d2beb245cf60ac8f126085e7ce8afc2969143722bcddd0959e18cb4cd5f152bbf9679daca5f6e321498f46d0839559f13c2966fd73a78e1b2cda9e3fc7efe8722af53),
  (unpackInts 16384 8806 100 0x213786f61b8000c0000000000000000000000000000000898624388f244e0010000000000000000000000000000000088de182884a0c1001000000000000000000000000000000000002292666400289fe29d1d8c003892619178ac0030000000000000000000000002279243800289b5b28000a25158f800289962548250003000000000000000000000850d901000a2214bec0028a2a45c000a24a8858002899620d885400300000000000000000000185da358000a16b846000288e2183000a2cd93700028a862b587a0003948601880fc00300000000000000443c0018c665c6000a14d00061af857000288be1fa000a1c189261a3000e22b86ea0ad000c0000001ac4000630300059fb00066bc00061d8000623688b4002887a1d4000a0c980ec002891233000080005f500019cac0018b4400188e4001962800183d400182700018e840018d1800181c0001,
   unpackInts 65536 30820 100 0x786277fb0e660003786178970e44000378787891798c0d310004786578807702e276000400000000000000000000000000007867786879c678c87c387b5614a50007784978c3778be8c80004786078e20a5a000377c1785906ad000378a276faec7100037835782f09710003785b7943f135000378ac792604c60003000000000000785e7806e810000377c57adfe74c000378f9e691000279ad0493000278f304fa00027724ebd0000278280000000200000000000000007851770b77d4757679110753000679e0e4a600027993101b000278be0ceb0002788ce5630002779207e0000200000000000000000000e5c800010e6e0001e6830001063d000109610001eb7a00010000000000000000000078487811786678a6e6df000579d1785d77fa790f09e900050000000017230001000000000000000000000000783f792f78fae6de0004782076aa79f209e8000400000686000100000000000000000000000000007914780fe6df00037b567c9609f00003dd6a0001000000000000000079d609ec00020000000000007823e6df0002130500010000000000000000e6e0000109e30001000000000000,
   unpackTri 131072 10 0 10 0x2befa89c8afc8a244d54495f9141a39907caf195f1144b698c34da325e22afbc959bcb84a6ca33ea69dc82bf1a990f285094805260e89e5388057c74bb2666a92a16a06fce60270f1387f57de5457a33cb294a9e37cb7c67107386d9c34abf129f9129588d9cccac26dc138799c33ce0ea70feafb9),
  (unpackInts 65536 17671 64 0x450944c940f0000300000000000000000000000000004508450346035487000444ff456345ff0003000000000000000000000000000044a7000100000000000000000000000044c2489f0002447845224cf50003000044ec4f3000020000000000000000455f5c6b000245fc582e0002000044643ddd00024472441d4772000300000000000000000000462583930002450d91e900020000471a000100000000000000009e71000100000000000047e3000100004f8100013d8d000100007c8d000146310001000000000001508a0001,
   unpackInts 131072 37966 64 0x4a4224ccd265024760002251e8000000024a2aa4f3526d4a7657fb18001400000000000000000000000004a3333b380004947a49bba4c204e6e0004492aa47b9208d043e000200000000000000000000000000945249fb007ec0006939715548000928a6bd5b0001252945fe400024a2ab3de000040000000000000000093474ad6098bc0006c7ec0000b5dc00002939f4f7340da80006ab9e80ef8000800000000000000000445e00010000249cc4d4e000269b0800041e3a00010000000000000000049ef0bd1800040000000006aa40002000000000000000000000000009dc000030159000080000000000000d080000400000000,
   unpackTri 131072 8 0 8 0x57c7cc5f95f86bb39d478abf227a3f3b9561582b9d25a3f2f52a2f14e34d5f5ba1d378d6e3446cdf72e0c57dcf53022eaeed7ccd8875302a430afac9dd14ef574fe30dcf9d63c55eb2f84ae14),
  (unpackInts 32768 3609 64 0x381c79b0002000000000000000000000000000000000000000000000000000000000e291bbd085c0018e150bba00087379b5e0004000000000000000000071f8e54000400000000de5196e00080000000000000006e62e10000463c000080001c7c37f6c1300031c1c2f2800100000000000043b8001000038d5f9480020000374d2b880021d500004000000000002e6c0008d2c0002d6600008e4307f60009baa80011ca037800010000ad18000749080010000000000080001e1600040000000,
   unpackInts 65536 30232 64 0x763a0783000276137503e1c6000300000000000000000000000000000000762575d908a2000375febe63000274eeeb03000200000000000076a22b0100020000761a764a1a3b00037609757276a1db73000476450b9900027615ed460002de880001ed6d00010000000000007630769010a1000375ee7644e21600037628069c0002c3aa000107d10001000000000000000075640b0700027756ee81000207de0001e72100010000000000000000000076020eb9000200001d81000100000000000000000000000000000001000000000000000000000f0f000100000000,
   unpackTri 131072 8 0 8 0x57e1ce0e55f911db4c5da2b61a3cf33b62b45dabf0258019058a89fc2b195f6d30cc92e14930a7ef13b0857e35c12fa9551eee90d8467526c68afc6c8c85aab29247852e9c9dd3362447aafc8),
  (unpackInts 65536 22087 64 0x564a56850002000000000000000000000000000055eb566e1b3f0003564c5e7000020000000000000000000000000000562a5e5e000200000000000000000000000056b956a00002000000005662540900020000000000000000564c66820002000053db0001564f161a00025628576500020000000000005c140001560e28a4000200000000565046d30002573300010000000085c30001000000000001566a4c9700020000562c4cb2000200000000000056a20001508a0001270c00014f7c00016ba50001000056ba0001,
   unpackInts 65536 30161 64 0x75cb76820834000375d375c5e30600030000000000000000000000000000000075d475a6048d000375cc754575c3d9ce0004758be19a0002758009fc000275afd8190002000075e328cf0002000075f406350002758dc2de000202e7000100000000d8510001000000000000000074957584e0620003c8e0000175b4088f0002e59900010000000075d075df0ed40003000075f516350002060500017602efe60002e85d0001000000000000000000000cd400010000000000000000000000000000000075a1000000020c5b000100000000000000000e2c000100000000,
   unpackTri 131072 8 0 8 0x57e34395d5ddb3c18c400abf22b11d30899aa6abede62e154c6c456c61115f872c5e92b0caee686bd5cae57e26df8e7fd37576bd9f4d3128cf6afc8a331d646fa8a91f648ab15159e4626afc6),
  (unpackInts 32768 15146 64 0x1da0bb2f7676000c00000000000000000000000000ed99e142c0e0006ecd5d89b9ef000600000000000000000000003c0d6c980009dd0ba068524000dd94bb58891c000c0000000000000000000000761ae6ec00100000000000000000000000ef0aa4b8002738d4fcc0013bee740400080003a98705cda0c001800000000002215800175520005e1f05a200040001c4a80018b0e00040000000000000000003adcfab4000800031e1b2b00009c5980010000000000071e200020000000800000000001d8f8001,
   unpackInts 131072 36093 64 0x8ce1467ca25a913befcb80002a33b91a088d814d63be344000a8e8604d3800080000000000000000000000000467321fcd1202f9ea000223615c1b80002467e234210222fd6e0002000000000000000000000000008cf64693000000006864c4399be99800068cec49143f30000068cf411dc000091a164fc100010000000000000000023469ead4000225978000518f6f63e0001135740002a3667daa800080000000000000000119c8fa4f000100001fe8200017d1f00005f30c000100000000000000000000000000000100ee000080000000000000000000011a522904000139d98000213a400008000000000000096f8000400000000,
   unpackTri 131072 8 0 8 0x57e3cc6e55f833d2b9dd02ba95efdd7aad6b282bf22546129359d3f524ad5ec13aec9efac3f4b3aa53bb1573375302515f46e7876e753038ff8afb3b60fc6112fcd9741e96d04577aa9a2afc7),
  (unpackInts 32768 27887 81 0x3679ed15d22c000c000000000000000000000000000003672ecb0d92597dc0026cf5d9f3b52b679df79000a00000000000000000000000000d96bb4bf5c966da0009b42767b6c4ea842001366dece3d480000c0000000000000000000000d99faa5aa2e8003d855a4c00016d53c968000b69eecdfc00e000c0000000000000000006d37c152000b6d8ea910005b3ab87a8002d905a8740010000000000000000000d9d5aa000016d61da1a000b67ce9ec0005b5c79728002d8471578001000000000000000680e00038ae8000de1a0003b1c3679e0f90007b12b6660002dd03c3ec0016ebacca800080000000d70400078110001d18c000766200010001634c4ee0002c1ae00040000000d8d6000733d0001e9080007625000100000004000697e00023e940008000,
   unpackInts 65536 29855 81 0x749e749b74a8746177957cc707d7000774e074d169ce630f08c600050000000000000000000000000000000074a074b673ea7b8b88a706d9000674af69f26dc308a5000474b9776d75bcde31000474ee750474f70ad70004000000000000000000000000748674b375d88249081500057470747c7626081e0004741d750375e1e35600046132613d08a9000375f374d6e051000374c774d6083800036dd204d6000200000000000073a77622e0680003000073d27ad88bca08e800047522754a09bb000374e974f8ddd8000375560374000200000000000000007493762100027544e1db0002773b7f09000000030000759ae7dc000200000000758e75a6e12100030000000075470880000200007ee900bd000204c300010510000100000000000000000000776fe02800020000db5a00010dd5000100000000000000000000000074d700010ac90001da5d00010000000000000000e068000100000000,
   unpackTri 131072 9 0 9 0xaf959dd7ab5c273d32cdc57d7cb19e7a873aab56d1cbb7a8bc73dce9ff2abf22555b45829bd9cf63b8156afc89a23cd06a663337019e00cfb715e594da1a6af5002e84fb2530a8f44faf95f91455ea7dacf6628e093cd793c0cff92caaeafc8),
  (unpackInts 32768 11359 100 0x2c63586ab10d68680040000000000000000000000000000000000b14d68981620006b09167c00020000000000000000000000000000005a14bac80012c0e56d4000969bace45ed4000c00000000000000000000000000b1996072e960006b12968500025980ab940012c665954b0fd4608004000000000000000000000015e129f14dba000d6882b920004b1a958716b30006b15561c2ef50006b1e560aac1200060000000000000000001579000000040001629ac55692a000d472000158d0b226a10800358da6e780010000000000000002b2b5cb0000960e79890004a548000ab625854000962dac987ab6000d71d80015b30add80010000000000000002c45a05a000965b3f070004b19d77d80020000a52110480026396000400000000001e210000ae0a00020001616ad9c00042c68000ac1b0002b5340009a780002a9dc0008000543a000574200019e4a000599a80015a1000054e080014ca200053c78001574400057f10001,
   unpackInts 65536 31276 100 0x796a2dfb00027a377a717ad5e8d300047a277a4d764b768be89600057a2679f87a1e79cb79f47d92e8d0000700000000000000000000000000007a1d79767978e3bb00047a3c7a41128400037a5c7a0cd6f700037a237a3d7a7476380ef300057a2f79dfe21100030000000000000000000000007abb7accedcd00037a677a2d1a3c000379ce79c57a177c048097e75e00067a007bc278090627000400000000000000000000000000007a0475c677d8e85100047a2779bef00c00037a6c7a3677c8751ee8520005000000000000000000000000000000007ae67b8ee0b6000374e07682e8b500037b017884000000037a227af5e541000379d77aa27c04e87000046ca30f890002000000000000000000007a15e58600027a82e4b200027999ebcb00027aa207be000278cd726ee8a2000300000000000000000000000012c9000135ab000178a7e8910002e860000179d2efa200027a15e28900027a4de16a000200000000000000007a43082900020000e25c000177edf298000210fb0001e55f0001000000000000000000000f2f0001e8b00001e2330001e2c80001e8cb0001000000000000eecf000100000000,
   unpackTri 131072 10 0 10 0x2bf16e588afc69bf7d18615f4b3844a59a4a6495f35376cb34256392721cafc693cf50592755d22bd9cf2ab0b66f68fe5c941f4e422683f412f57df4e532277544dda61d4569e83fd4b8e57e43fe52360f471da0d14cf325eff98aa9520abeee70af4a2b9c98cde0e721b2d0d9c1fc99468472af9e),
  (unpackInts 65536 25174 100 0x622162bd625b62ff0004000000000000000000000000000000000000618663a46db8000362746243625d5e3a000400000000000000000000000000000000626862740002624d65570002624d640764aa00030000000000000000000000000000631b61ec98580003631a64220002625762fc000261f062be00020000000000000000000000006280629d605100036216621b62320003626263144c720003625065610002624361f96332000300000000000000000000616b6036000263dd65760002627260bb00026264624600000003617a5ee448b4000362df676700020000000000000000638626160002613b0001623557010002000062da635091fd000361140001622d769e000200000000000000006266655d00025f084938000262e38d3700020000630f0001613050540002000000000000608000015ca80001882c000162b26466000260760001553c000165e70001626a6031000261cd00010000092b000165040001000064dc00018de4000162b1000161aa000147330001681b000161400001,
   unpackInts 65536 31574 100 0x7b1c7b4d80547847e9d700057b69798b7d1fe7a800047bd7af7d00027b577b5a7b1c7ab87c1c7d2aea14000700000000000000000000000000007b687c58075600037b307b61e18800037b6e801b78d9e97200047b587b687a727ad17873e93600067baaf07a00020000000000000000000000007b917b7e122700037b337b0ed6e500037b347bb77c517b1707a300057b0c79967c85801fe99d000500000000000000000000000000007b9a7b35d57e00037b527b73147e00037b3a7d5e7a9b126f0004000000000000000000000000000000007ffb7922e9ee0003790c7c89dfa300037d317bf9000000037a277bfb7cc1e98b00047bb47b91e5cb00037a74773fe9cb0003000000000000000000007bfc113c00027afde2f500027b12e9cb0002a6fc000177f5116f00020000000000000000000000007c73e3ec0002ed7400017f4fec310002ec2f000179fee2eb00027b98e0dc00027b4004a50002000000000000000006e800010000e9d600017f48ea0d0002e3460001e3340001000000000000000000007b30e70f0002db5f00010f43000111d70001f45f0001000000000000eca3000100000000,
   unpackTri 131072 10 0 10 0x2bf126ca0af8e9f3d4a1855f578c95a78251c815f8d37a89c97d8d2ed92cafc39c244e7c652b6d19697a32bdca2d1d25179b8b51f566d9d449f5540cc6fe968d48988471447f6969b448d57e44e1a66e753824a54c4e4be6cbf2de49395abf15f1d73f25a325c649e56c9bc5b98c1c9bfe7f92afc2),
  (unpackInts 65536 23776 64 0x5ce15cf5a16300035cd65cf471f200030000000000000000000000005ced89d400025cec76c500025ce25d3a47d00003000000000000000000005d075f79000200000000000000000000000000000000000060510001000000000000000000005c595b3500025cde5b2000025cf25d070002737000015cb6c9d90002000000000000593200015d3100015cca5a7b00025ec303050002aa5200015df65be8000200000000581a0001000057810001bb7e000100000001000000005e220001,
   unpackInts 65536 33299 64 0x82521c370002820d82c381c40936000481ef47e500028212822582182616000400000000000000000000818713880002820a81a20205000382178189d83b00030000000000000000000000008206838723ab0003820f81cfee08000300000000000000000000000000000000822ba1bc00020000822289ba000200000000000082518140000000030000000090200001a6c900018233e057000283ae2221000281940ebd0002000000000000040c0001000081f1e6e10002fcd1000114d30001000000000000000080cc075f000216bd00013a1c0001e1070001000000001e95000100000000,
   unpackTri 131072 8 0 8 0x57e444f69542effe397dfaa86752a702dab1522bf22d0e175bb9fb43f0b15f9162f6af6c4a9e382cd3cbc57e454a0627cd3be6b6ace15c612d6afc8a07e649d6c1f16167aa8ad582e2804afc2),
  (unpackInts 65536 29280 81 0x726172747e260003000000000000000000000000000000000000725175c900020000000000000000000000000000725871868c3800030000725c72376ff96d080004000000000000000000000000000072456bbd000000030000728b75940002000000000000000000006e7c27c60002726571e6000272597239740656bd000471bf6ed00002728372ae825400030000000000000000727273374e2d0003000073b684d10002000072cb80b6000271d87d8000020000000000008921000172136ce4000287fb000172e670ff0002824e00016064000173876833000200000000000071310001726b72f30002726d71d700020000747900010000711800010000000071c90001710800016db4000100007613000100003b0b0001716c0001,
   unpackInts 65536 31226 81 0x7a17e30800027a177a017a5875390d2000057a06b541000279f77a037a7979a70bc000050000000000000000000000007a257b2ae62f000379f0791beb5b0003bbff00017a0079c4e3c7000300000000000000000000000079b5e4fe000279ea7a335e310ecb00047a027a4378680cd900040000000000000000000000000000eba7000179ff7a83e3eb0003000000000000000000000000000000007a505b7d12bd0003799c77850e8800037a127a4c15e7000379ff7a1edd5e0003794b0cc40002000000000000000000005c700e2d00027a3621c800027998f2d600020c2b00017883e46800020b0000017adbe2b900020000000000007842e52d00020000f30500017990000000027a11eccb0002ed2300010000000000000000da5f000121c00001ed3c000107550001f4c3000100000000e699000100000000,
   unpackTri 131072 9 0 9 0xae01a3bdabe8668793edc57aa69f15105b422857d33c72b39e92e009796ab212569145779bf3514567b94ae3199e3d0d5e624348459ed34c2b95cdf19368b244b00655fd548eb890506795f85711d955a4b1f626fb564e8ccd4f6ea6d38afc4),
  (unpackInts 65536 28380 64 0x6efa6ee984e7000300000000000000000000000000006e9e523500026eda6ecd58e700030000000000000000000000006ea5431400026ec96e1c27620003000000000000000000000000000000006ee06e450002000000000000000000006cfc000100000000000000000000000000006eca68c1000200006ea16a5400026e5f084000026f22cc9200026e966faa0002000000006c3400016ea66cdc00026ee470b30002cce400010c7700010000000000006d7200016fe600016fd7000150ae00010000000100006e5300010000,
   unpackInts 131072 32711 64 0x1ff48fd96ed4400019fec8ff727f7302b800010ffb07fb3401bb773800087fc13fc4060f80006000000000000000000000402e399fc00047f647e5180008ff96802969248000c00000000000000000000000003fc2ae66000047ff03fe2374a40006000000000000000000000000000000ff7e7f7200000000cff8c8468000100000fffe8eaa000100000000000000000000011f10000143df8000400007ff70eea000098c3000013f8dba00800040000000000000fea405f6000100000fd68eb91000120021f31600020f670000400000000000000002016000017a3980005be9c00016dc280004000000000dc88000400000000,
   unpackTri 131072 8 0 8 0x54c6cc31d5336fca086242bf22c7290d32d4fa2bf2296fd7d9cb290c0f0d5f915976cabb525aa9b65612957e2cffb22dd15c55b1c8d60062d9cafc8933dd7fb2d1ffc63f9bb7d50d60012afc8)]
private def L : List (List (Nat × List Nat)) := [
  unpackLow 65536 60 20096 0 15 0xa0d7482a598d530a43ef488d46134cf44ab6bb934f4e4e2f3f6142664408cc2a40654a75313435b933df3a0b41f93b6d440052083ce93ed744099ea23a3dafc339853bb839fb3d4440da521c50853fb63f624408a4fb4d874546b25338363fa33f794e854330419d3e55440ad6df379334523eaf4077421e4578453742fa3f624408d9093cc53e4e386a413e4a62489c3e573e684408ce7a385a3ef4465c43df424344e942c94409dafa39653c2c4d94445942da45544408dce33f0f410946bc454e43164408d28e4e64448b43f941db4408a6183c5f5001b3a04408b4c9af394a3d440adb9d42434409d77844078bef,
  unpackLow 65536 60 20096 15 14 0x74b744d638084eb7310f41bd5813446e4ff24a154d4a3f4b400e40b754c1521a54c557bd4c4f4b0a51bd5379c73f3dbd45aa44d841bd4680484c946f457e3c4a4c8f315f67d3430239c845413b474cde4ee43b5f5856453065434564a7dc3b633e9d3d8a3769426547e538204a5145ea503996cf467b476567284c3350de3e99502d5643437342b0528a56275924488f770b51e24710ab14379f42d440243dde4bb63f3f466f4f049e0d53cf76fd40a5087e4a492f1d408849664bc8373e45a92804530b3e5b31ec47053c8c428d3b2646bc457f4cba4be949e0515ca24328143bdc4859564d4ced3c5e3d97484d44d03f4e9eb24b9c3f2533733e343d51395f44c84133502c559544c140ef4f0592844580022162d415904f914ee355e338ce521e302737432ff537a43aa34247463941833f6453fd59a93fc6439e51308e814438463f4e2b41d938e451f347c64d314bf46e5a4628b79e38cc3dde44bf399341b845be4bd0485f46bc476eb8c454eb183c58bb518f52753e3636e72c094f0b47a7387f38ff37683df14a7c4a2c4e8949e63e14432e41c37482569f3c7045354cf54e5088b751ef515c5d9d46cc4afa520f4c494a07caa24a54478744843ec546c2c08357b9565261a33a54397c27773a1248e73bb6465d3cc0416c4d68454944e255563e794121498097dd750e4452470f4f5a57a458415d8e52c84b32481a4dcd55654d4a4f577a8caa7b423b4c9d9ea5335f53fd53df56da5b7d42a74c7b49a5542f596056624fd567f379cfac77479236d191264bbe51d95554446b570954ab56df4f554686502e4eb07b3f53254ee7b7d7489b7f6147f3498f467b48e44e5d4d26488e4cdc51334eeb4eaf3fe854694c216cdb,
  unpackLow 65536 60 20096 29 13 0x72513f5b5d0537613f86426a550a498e38d34acd56aa486f4d8d4f8955794ee646e7448540627154a51e45471f715a8c5945505d41b53c7e232f4a2f4d1f3228396d3cb3384d45374a7c4a1d3df0438646674da474893d1f3bc4377d4ab746dc476e591f5ceb478e62a73f7648b03c806af644af59fd5e0a40c55330572e4d22422659343dd14b8655614fc4538d6c544e86483ab2573baa3f973ce347b44866433240355298782140b75b564af03f7d53744ac049de539851bc58bf5ad565b44bf974d158cc77fa4d4703d454212bb44b454c554b5a44d14ec12a9f4e5236282dd74198434647bf3cd239b838334a7e40044e604c46742554ad428938af32e63f30492c49fc52683edc4d524d4750e432bd21b458605a3543f64f1048a545ba507b50ca5093463a78a061be4876463faf7b3c743eb0505d43b24ab741a83fda3a3247b07cb1452f3e0a3f374507515438f355874df150183cb7523437434273394a5ab3482a63024501517054a944bf5228464d4a5b5b4a4ea94f78b9b742283d1f425948984c3b55f637e2439d44c46df14d69461e3f9c416f39603e3f45e64b8e49a8657e52994b334e1a49384afa495b4f0455104940480d483d487b4d1950d06c984ec24b4fbf723b303deb3d3f4ea84b1a4255454c4f3a7d29486043bd4df44adc3ba45d95577845814df34e6c8ccd3e68410d5152484651e3478e36d74790485c4570a9a0447c418e38c93bbc3e0039393ca8412748025c4d43ea40fe41018a54525441bc54c33feb3a675f183b4749cd570c3cf13ac14c984be14a47495d515b3fd73d5a45445d264d2b3f7451a751764e9d4b1956e6b7a4403d41bf4f5640a95062463d96a654eb4bb4531f4dc74d9b4377483f2f40420a5a2352b157c44c48a3ad5a015580518248e538ab2fa23df73a74343f3b3740ef4160466c4a5351ba567f3ada44d14029707b52154d4147c543ed4750431a50d84d8b42f941df4cfa493f49eb544d4f965aeb4456498d50905c955d224a9e49874cc0cdef2f193fb5479842a840fc49e242fc81073a7948934dd5599a4a0749c2489e51ac51214d824e49511d72ff6016373054ba63b74d9b4ecf4fa64abd4ed8512449ca46ed4c664e7f778bb2564d2e3e038a004d6949b54a8550b562cb569a5f8756685fb65bd1563f5d7f41f0618a43174fed569b47916a514e0b55af46a547bc52bd51ec77d5511a4c8db4bb58ea721f3f1855cd4d15512447f94edb454a4fa43f174dfc4435581745836b384c3f4dcb4702528757c84dff4bb9503e54724e1c57ea50c04b164a81629a,
  unpackLow 65536 60 20096 42 12 0x5ef933d4490d482f4b4e4cf1524243544463523c48fc4e26445a47444fcd4c844b3e4e044394423346fe73ab5a5d4edc399d470b40544bd545254db643c045ab4ff34f1849165bc9408c63cb4ce14b264dd65268603a4fae4bb74f45c1ec3eb43d2b497b3b954a4b44c244cf6baf436e481450324dac40e84d47578948a742b9583a4fb1438751254ab74cce3fee46b94e73446b4b9e5a9f462349fc4f5a50484b227a9651e677ca4474050662fb22615675591166844ca94de6251a4bb146e4367a3b97354042f9419c4592371a47e745454adb420c623637ac421d4dc14afb4e384e9857d54aec4776425c522751f24b2e5768478f585f5a245b3a3c974ef33fc24b82481644c055a145834f213b5a50634c465d83440a494f45bf4ab15eb4422e4bcd41ad5cd1567ebd8838e63af63c12452d4da5399b4ff93f054030706347113ff24afe55f94cef362a51384d534ec958744d2440dd53d24c7b42544fdf44ee635b4f19411653c24e4a771451db47847a3e19ab358c43a946704bbc449c482047a6416d4770934f3add4cac3ac53465335338153df13f8d45784e6f4630457a5350679d3ccf4d634b174966429e486d4fd24f4745a940684d1142204b075b275a1c48864e014a3f5bbf5ad7550e59325b1460314ca08919528c082968081da5420c53525eee357d3a61354141d62e1c36c4465547214e9041b1439347ab4c17498e41e84dde5eaf5654426249dd53094ac144e045c1524b4a944bd740864146535950245ae64ff350bd48324c58642165694cb74c0353f554f658844d4d4ab052094f844fa45504460b551e51f180553c90c6593a95413f354040fa4246487c459642e947c24f7166ff519a4df44b3c4db23d53506058b05488670163c147e542154a0555f54e6b467c46633f3c44e72f6636e2458b43cd46fa442d4cba4f903d854c795935423a5b594dca4d844cef5b7e5532bef93914332932a6432b54d046a540ff3f714ff768794adb4dd256b6474752402fcc4a2352064dff4e224db749a5435145263c874a93496b4ec34e305041527957344f9c4de55833639d5c9843554a4049b04cd872414e95541c4ba84ce050cc5c7855184c99ca6a3ff53ce349d03f7c4fec775a56b85a6445224b805d023e424d405e8d595651b34ece4d6a5aa348a65c344292574651ad3d78475d4ab952be42b95621549a4da2682441355a8d4e834db851cb59ff50d24da54f0956b7c1153c063e52493e460e40a33dd747ee6eea42d5470f7152418366973cb242444b6c5c584dd04b1f4d1850264c90529d61705c5c42d24b624e3f47f96d3aa63730d123a756124f49496443fb47f728624100430d2b7d3a1843893e483f4e42c74f65413a49593e564d986bb2422d541c54bd588f4aef5b9450d749993a144e54475b2fea51e7547342bb45175082540b53e853b3545f55ae516a540152684cf961744c9e4a6b57ec4abe56f551674d3e45994ae057c64c2b756a2b3660d6b897502573ad47aa5a9a4e86564b4a2d527350494a374a654a8d5b2544615b7349a0530e52564cc746b050715105501d4320507b46704dea4abe616752dc4de055be41ed498d525152d552ac51654f594ee75273465154f5644e,
  unpackLow 65536 60 20096 54 11 0x44bd47ce52c74a7253314bc9500e3cba674248033c7353305496477042b14110496b45ab4b88588a54466712487252e94c584daa64bd4a3942274b914bca435b44f858e7312f33113c5a4b8d41905ae39fbd538d51985b853cdf3fbd339f3e1543c336db32c83db33ccc404142a345d55d0435de43c940604b16480b48cd5acb4d304d05508b45db41395a2853bf48355d4441bd4ce93d8a4a69523c52324ee545f155f55d4c3b8c484d470851e85a3847484e8944d352573da5440f42b0417b4b33458f51e950bc4b92464e49074da4536b4bc04e27683c4e6c4d5dc3203f1438a73a5744e0529e4e4b496b3c7b57874f24578339f650a24dad4e0147ab544f42e95ea1518f4f4b5157587f47e5527350b64ca84aca4d5f480d43564a0f557e60b947f241fd55154bff4c0a47d648d151e455604fb1825c3049368e485e450b51cf433b4e1453ac46d4513ca86440433b1835d93bb136c63b5b420d3c594cb24a0c484442504202533f551444fe5ebe4fcb533d4b2356c85bc440ef4e7a54c0501a499b54a94a6756254a983edf54784b404a3644c74a9d58834c205fdf4cfb589a4f0941c4634d5c2b445b5a765833509a6b4b5024482d502b3f56455d525a53f951b147835a74433ac328438739503f4540da4696502b50b846db40f144df519d46045399480f46f239a24cba4ba1477e506945496071445f41d8462051be50dc53c248b958c34e235cd15a1c4f2849a84b7b53de41b052f94b86514a44104a476ff34d2862d660765576515637334c74448a55025d045a6d4e564d454e517b154ebc4a17af5d3d05483d3aa84bf34c9a47f94049509f63895a7c4ccf4c903e6e45714dfd5d092da55ada575837fd4b2e55464924501754d34dda4d79477949b64afe67dc4ee957d053e5502341a7571a4c58570e4f214a4b46a83b8978732b3349a143b060c74f3a41323dd4379a4ab941a6a1da42133ae13b62391242293d1f3f2d3f6a515e52bc427247264c5451bd47cd496557185f2454ba5771449147995c3a4f6351ad5fab472f4f07473c4965505c3f1a76303feb486a443650f45508480e484841e7464f5792653e54c157e266855bec8a853a740d305d642e864fc148fa4bcd43424197276049bf48c03c3545283c80471d4130453c4470521046584c7f4c615da7496e4c29565b569f412957c5377a40964bfd4cf745af5cd950533b45555b52d8526b59315a476341525c462a4dc16d3f65424c62660251cb47b33ba25d8f34ec4c8b4d2254fa4a5b4405a54e48da51d757503d1742222853443640c1388e389f38de3d0649a6484a47a1579b442443843b045b434c774ddb5b405162512f58624dca4536542f4f8a47296a1248404c4766755eb252ed4d4b40aa53073bd4541f3e864468535f52a543655dd657e75e7a55173c3c41e16541a5595cbb1e8c4c1e54a350c54b84385934fc3c363fb9336c39c441183c7741044d954a32464c46073fb2513b65e04bcd49fd4f794f2a5ab24f7a44fd52fc5f10567b50d34edb4b49440b4f3635ac55fc45b756803e626e7649645ce550e53a2552f75d55478441734eea3b4648f6440c4cb247f7449e3fc63f9344863a3a4e074c9e4d465b7c52f74f5d4bd0550fbcda3c593bd54e6f422d4c143f9955764c6852c954874cdc557f539e4ab74e3a52e34be04e8b5d6f50bb485d4e3c4b9c494753be53a049e1467d54c5539c54335958402a496740a04c624607499247a54ca345d64c9e4e044dad5079694f50844b0b47924d984e2147514c1d501a501250394b7a58914783504a7177,
  unpackLow 65536 60 20096 65 10 0x52b84cb34fb850ce4921540141f454d3563b497f4f3254f94cb64f1a4eb03cb847b04f5b59615b65546944e34a654fdf49ab5c7c565d4b6561b185094cb73de2548479025ef657295bf34a9f5669536f4d3c500c4bc841f24e0855755cf64c807d5d4f4551eca853405f483840c249b1520d3dd94cfd4b1744444fc8567845d44a0d572e4f0549204cf34f9f4b8050c049404cac5240438d5300461f56234ba557a34924619c4def59784a864339503d4bf043af51ba4e0c2def461a3442447e3a25488e4c22509f3b735815387048604be73bd44b5860b0451a46c1bce044103013377046563ad5461749b84bef50a454015417529443884e0f52e63c9c53b751fe3e7854755c613e1048cc518c47eb4a9956e64c593bef4fe7579a536a4a89483848854269407240a54a4043ac5c4d57de473d6eff53a27d5452f40000560322cc43f94c405979444c4a6f27c95039473b2ac43c363ea8481441a13ceb4a7e4b0b4ac74bb8455949ad4ca0366e56c74309499455e83f2b574951083a855f3139023bff497e3da1444b4ff757b6510d48633e2b564a4b8051d74ec45cb7420f3c1d61df507440dc49b15de4503855f4674d4de95a454abf533b459757e34d1d47685b0f50e947f27dc851db5369acf43de544c143bf3c6251c63adf424546404a09570555d43f4d464c56204a6f4bc44f2c458a4c1954445d6950fe56955ecc46bf4c5b3e0557cb6ae9600542a449f5570950147c9856894be95b7a4ca44030425050d1320237864c873c0c47584ff6a59b532056504b3045bf4175306e39953c6f37e4395343ba3dda42ed415f4e3b60953cd144d341534cd94fc655cc634b4ccb4da9506c5bf655024e484ffe519059724f78440b53e84590596d5c85474858544b9a4d2b35225330466c3832514f46204ba03ad04d06660f5c7466d0219c555b6dc3a5834fdf2fe94d134c764e0a59733b234c0442353f4c355e37813ae83bbe43bb470959d847c948793e5d42c5545049f85551480b5b4f4a294a20543f48f9448a4ba040974cd852e1512f4ff4471d4e6141d843034a9251ad45e857204c234e64519d50c04c1f408550c3420358535964513b5309466e4e2a520164bf4e1d40ad4e81461554487def48275b235825445649fc430d537451b3b98c43e3395948d9461438c04f853be551cb561f4d22480a670f4c0354f6603152fc371f4d2460f84e2954aa61de5aad4e245ac93e645b6b56bb559e48d545fd599c51b25f834d79526743e04e60474f4df45070591b518e49726323491c7e24735e40b9531464ad53144335530e4e5d4de84936498b536e44844b7876a8a5843cc04f2f4eb94a7f528349324e394ecf4cad4e9c428350295515525c60d24a794da451615aca3dce50e057f856d74b505f4b4f3f49d3497043e751c24fd454cc5a0048ae42e552be50635622529f5ed150a75d1e53f65d294d635c854a504e1360584c0c56de5693523b483d44c74d5c4a9b79424352592bc98e494b501b501a4c144c594b4649d04c9e47264e27494f51d952414c294cec4cdc4b56562c40c049db4f0b40244c774dca584149ce4c9450213db24dcf51c0451352194bd74f6446704a4e47164fa55006533d4ffc47c349704ecc666151d24a5e52eb443e4e2f48235196545e51ff4bd0595f4b084de349c67388,
  unpackLow 65536 60 20096 75 9 0x520a5209522a4c66499d4c6f43b553cc44be4da046a6577d4af749e850b7433b4185441748654a1554b354f150f3437b5db54ed4523f527e4e194d5d49dc60a25ef550367f37575a7c12469e114d596c25e44a14575a3b0741a3442235bb4cba3fca34c343d23f3a48843d11478915d14fc144e7725e4d223fbf67e3446a4abf5494546c482559ba57454a1c4e37577b4b3b5a0c522734174b4d69f9504534d665644a7d40b0435560dd57324e9a5364340755143adf645e4f7f558473df5a3e786e4bd10f7b46982f2d4c9b504b4fbd4810483e26403a3f389c3b7f41563f5050d63e5d44df41b14851428c4dad3e295b7757924ad4470144564b44528d597746aa4e1e4fc15ae63a5f51d952da3d334e8e4f5c59004e923b323fae4a474d58552457fd4eca4d045150452c495338d14123751a46b63e9a557b4b524abb42154c07401f4cfa50aa41644e7b4f3c50e2778b4da245f4b46d39e73ca341f94e8346254ae3479d4ddd4bc646634fcb4fa448fe4da2454250d25a5f3b13573e4d1a505540134f2a564c4c505ccd3e8e55cb386648914a1859745e735ae7531f3c965e33610f53e95d505182540e4f01585c3e93762c442052df412748ef610a5d4153665a0550417606444db10832cb3c4f3bf947943e5554b1531a37c03ff545a057ed4e6758064e1c48025029448e481b5bdd41e541274f9853ca53f84d3b5cfe3ad031b3512955e94d274c905916417143e055994b586ba949bc57c4416b476c5153424151f1494a433a3d375a7f4b324b574eab50ea5a7f4f6e5cde52206453571e473849cf5067ba813c593d7d41eb44ce4885473c430d492236f846d958b15ef251d5560450675ed16b2c4bea4b12559450ba4aa44f0751fb4fe34c9857964a9a44125ad43c55428d658850a653303bed3a4d50855d2259e743264d9b459f38d25d593ac13cdd4d943bc841f93de93a1550a84ab44a27634948fd5086490f535aaeb343074dee417b4a874934561d586b3f3d518653ec4ad64ba54ad3429354c845154fb444514d5544b14cd456a05aa846545241506347b06b605c3a63524ad24b7663a4505f551e51f03fec30c950e15b445a4b4dd1442c4107435244b2add94c3a4f825fa04a463924206a4b754bb734c1390534dd34fd451945494a5956cf466d431f47d24345455d5a7b44f357f251b34f8951d24c4c5d4d576b40f04f6d52c93db64f52458a56d7482e425862456014463a50193dbf3f93470e52fe62ff441f4d075bee48df3ff7484e4a784bf94d3c4b0f5444511689d053822fa547794ccd4fda48a25aa95cd843ba562d4705452d4ca44da76ca0ac51425d54b14e3754494cfd459f5502498a4cb444b845574868522854f54aed4f8d4aee4d00563e4f4b4750484f4e0c48c03ec751b64fdd4a813abb437848c6469e67c044d849313fe5476b41044d9746e051b73cf350d74582517445be534e4bd94bbd508546dd4e2751dd482151f54aef508a4b125606474750a85b44,
  unpackLow 65536 60 20096 84 8 0x5d6253d1477d57ab4c9b4b03538a566f4d4964d054dc4c344ed85029472c503646be52d9550b4d50478c41513f0642d146434b37441f596a341936d0501850ef5ebc54b5496f82612bd54fe442614e6f50133b172f4e65724e1749c59c3f4e9a3f59337d3e134496404142b2404d4fe9735247ed428e4b5f50285383416e5a8d526d50f94eb44e47523249fa48895e02508953a151d748a756454ef542624c224ea25527539853f057df56364e3b4b475b0242844a0e534c59f74c8d54c34b944a076707473940ce4f6c3f554b46505f42004feb4b2d654f428bcc373bb541483b5832f44a1659e2530f43d5469d4cda4f3b4d173da0617841465aed5e4d5c292f9963de4c8b4f5554e049a14d57519b43194f544aec440445ff43ad490555cb5398461143eb409e57284fa754ca61d83cd34cbe4a94877f3000336a4d3d484853dd48a839a55a8653c5493a95e63db94c2438b2387934b83caa3f5c3d574ba552944372445e4d924e834fb84516542d4d114d434b0a541548a44e915593525e5f2448a8536b3b97570855d3471658df4ed5536168363c6147d94b4d47a8521b4f114e733a7153683238502830ac399341754797424b5ce23e874133550b528356a444c74c10590149e54e5dc64c3d913cb337f7448d54b44a9e46f245e24ff74d87485f4bea4d645e7d4e3053824b8b4c8a4fae4fbe5519486e5a9e507051ba52fd47cd440d40315d795ec54b7250b748805fb3491f55994d833f2541e25b1a53ae394257e428d064715abf4cb232d056294506474f44013e8a51946f17656f523b45ae55674f3b4c16b2cb3ff842bb3ccb423749f042dc54ce528d4c9f561b57754e6535e44bb05c273b494c9a494f5701433940f451954a5c4b9e609b55bc61af5d074a2256ca5e7d4bfa712957a44cc3482c4d0e3dbd40965cc333d841e345993bcd4cab4e42a0d4413e5c63650648ac46d72e1950df4480354137e43c60410d4bed463057a9509d4ac94018404e4a224c55566d48f846454e684ea84f59532e52284d2644884d1b460855505f36469b4be35f5a56365f483c765262406c434655104972485e4c8d5b7a505c4e53921b620c3def3e2b45bf5dc395af44e32371430f572a548e39ca4bce35453ce749023775404f356c3ede438f40fc444737054e73448c52714dc34f2b54f042b94dd24a15497e45594f774c094f9353954af846d14b455111515840e8488c563a418e47b4473f4dc952a94102499a4fd3501455d8590e40744f163f21530346c041dd574f49474d194eee4e5c4be53b4c6bda4a0e4b034c844ed54b6f4a024ab14a8850cd4e7450cb4e8b45a54dc95c51,
  unpackLow 65536 60 20096 92 7 0x522b56a242375602519d4c6b4c274dc645de4d375803521f426a4deb572143a45a8053e363895f09509a43b94e2350f93f4f5ff2510c3d1a3d87655b542348fe4020673b5ff34c7a506a3fc9577c4a96538a479050664cc450574f5e505648db6a5a50194953ba553c6b43274952462149bb477d44d04736515148194eca55ce491b54384fc64e1b54f04d814d04646c677646204d8a56fc46fb42465566585a59ce4daa5b6843f945a944ee3c9051624e8e45644066496559fa592a47df45b44af46f36a36b57c81950507e4f265bef4f7347f32e0e41d049ec27a32b163e6837624b253e1158aa4cdf4921449750de4c80393e45f561a05e2c5557501658ce662e581751174fb14e4051923b62499a56f958eb4bf05fe4477c5a2d5349505656544e6544255d5950724767472a61ea3e16444d57e234c439d6532c404d3e7a43b848a74c483086398e5543557051cb579c4adc4c3b4be25c8eb72e401045e14aba3844492b42b54a8751ef595b490a56124748501e3d77468c5618480e517d5c96534447b84ea95088544f56e54dbd3bea685043e63e544d0950b14a9b4df14ee04a7a4bae478559b447624d58596c531b578952c1701c4f084c003af83e483feb72424ecf554548e2486b49654e3d55ab5232bcc9523e4cd444cb46ba521447445d05523857f242ea4bf4541c56c34772539a3cf34180518e487b4d5c4e874deb53d75ca456b4393132f24581664743cb3ad250074f644f604a385ba260554fe03b8351034e17638c45f8529c4d435c005d38533870674ff9553f600238e8590d54ab5573487e43dc5035490784d235bb465fad3150dc43854c5b593b4bb14bed4d434c3449d1529955e34dd4454d342753f65325336c56545901543d428c47a13c1a492961ce50d54b364bca521773ce4b5e51ed52a341d2452d352c38e848a454214b684efc462880f15a7c55f04e185114538054b6580d4a4950424d274b0a4f914eb43c7a6f8faa5543e43d984f10520f49c248b945994c3c4b6154b54ba053404b275768455349cf4e584e4544cf483143bf3cc554b24454438e4b24554850744e56474c551155b54b03471747a24ca34bf94a7e42d648204cfe4b3d50d64b2e514049785cef4d8a4d4b4b514a1b515e4b114e56535c540d4fc153e950304a444bb575fc,
  unpackLow 65536 60 20096 99 6 0x53d96693465154434f074e6858215c6e3e5f3d4c486c42ae3ad05a52552b595e487261b94c4045624549570561bf47c350c14413452b50966230473e51f94fe14d304b9d400b87353ff541ce4a42379e56a33a92332042c8457047e598374fb847422e35371d3a2d38733f173c7c599e3be950bf49a346f14d9938794a434b0449b04fa85edb3c3052b15dc0478f439a521c4af55d57544552a3433a4a50468759e64fee51ec551f4ee83df45d03453146e04e4c44984dc153b04c0d591f5cb04e845021517f5d1a4b8844844ec6456551e769bb4f0a57a948ed47254cdf558252db4c21c9d95163473748ee3fe94662523440b95a0c44c4488d52534fdb3fe850003a1a5799459057974db74d1b53294fc23efb5cb44a315815654a4a954a72555e4b046f1f5b7945bc4b7e4cf9477b4d704fc83b0e4db844bc4d584dd94fb19e0546be4d74745343e83e6829d741da3dc037d141fa46993fa45266450b43387fd33d8448d6413e4c9f50fe52e042b4447f547946c35fb0590b507554965a59615558a8673f5a5c4b98408f51dc5e4c4b944efd4a8a43785f2d512e413b54343c516113481139e343ad503e5ab34ce346183b71503c4ff4536b5dc63eff584c46f24e58567151bf4cbd5622499c5270c5e73d243b133c4640a857cd458847c442c548f4548e489949b8568c47bc4c7c5e054e69500e4c704228535149b44bf04832605848fc4fe53efc52f9445769573bda4b8541e73da96d03528248d462e94b67459642ef4f643d97633c42435a2847ac7e5a77105358510453604eb1684861dd474d436144164b554ee24f834be370c29fc54481451548b14f74503748e853b74d0f533b4800444d4508494158f54c40455249f1488b510b415a3db147bf47da49e84912533545f94c3a41ef4a134eac53255fab48e0481840bd50ff488f4a754505501344315169475c5611459d67684ea747d53f2b553450e148b3471d4f264bfb4d654e0a4dbc4a014d2d5af7,
  unpackLow 65536 60 20096 105 5 0x4b98557c3f474f13500f531955294a694bd0527e48ff59254f635d72556443314bd24c603c854efe3b0b53154d3d384161c65a1062aa5d8a447947c34a0a63294df256ca78505bbf7c93479d0e105be81ae74e6c5a06544e4aef35af24c541f839c734873da043b84aad432e487c4a154c0048364de04def57bc562d4bad57414c8e47324a5a616955c3597b545448974635559b3f78514357f84b0e58475d004ccb5d8551ed4a5450c041e34ddf58755b144e62438d49594e3d488053d346cd389246435948517b4f8454ab40b93f9a42714b2c511d4b804a8f4f43509f54fec7633ce042f243c0437147f64ddc459f429e4fdf5c9c51df4e3249d94d0551694617523e41005822646f3985509e44e542df4ac264eb53da5ecc44dd453938d84c984daa3e444f715ed04a0743524372668345ce4eba3e203fcf72279e035ed120de54df441d4cf3381248df34a03eaf442c33e437a04630393a420f53fe550f40e744813d9e60494c173942534852235ec453ee4fcb572f4eea54d85690480e4efa5070430350ee53284b4551b846c75c05435f547d50a6581d636541fd57d14ebb3cc3538c5a1c34d754834f032b423930496a401a39a84804480a3f02394e376155b15194406151374df4442a50584d18be7341794caa4d6746e950f5424b56b04afd464952b853c553d34d904b864ee2484e588a4b71553447aa578c47a45a7059454bca4b5d478d4e29468452dd555e471041c344ec486850b4550b45014f4548b14dbc4b644ef3465c523041314da746e7486247f8704f54c14583572d50a448234a07452e4f884d5e4bf84b3f57bd490d50015b84,
  unpackLow 65536 60 20096 110 4 0x43853ebf56b2464d48fc5c5354114aeb4758485a567b414c58275d5e46294d0d4db24838508539364bd54e5355535f6654f5476a51d24d8f4383514f5887468254515361500c5eb051bd447454d45cc650a046ce5a003d5652606921507b486343e1532752d950b257c05236bf8a52f04723405b37134656586b604f515251aa623f4f3d59ee3fbb3fe7261242f94eaf377253bd49704d73390f55dc432a47dc54075f675f9b4529396f5a464f1a5c65684d542b5d5d56134aa65d123f03652055a35957528c407553d06151675135ec4f414a8654255e3050f645ec4bad4b2b509c4f184c21548660a5a7484ae443d153ac603650684a4f4e644e4b4e7d578d4d2950a9434a403b5f864d6a5d8a52d64e6f4cc05b225c6f4c87410342955edc326137ab4b4c52e63c92564b57be463f4c904a5550c55f7c62f9534b5aec558955bf5fbb587e68d34c9e50ab4d12459653cf579f540f4b404750618851726f0642b44a21b73f511350524cd74bb74d6a4d6d46024d324c5850ea575b51f352e7416550874d0a5db250de57b6492f49e05b4e4e79487556c94cd660a758ac41764ce443a74bb0564255c14aeb4e64479d4c8d46f752f4466153534ace4c6e54da664651274d9b5623474249544f63528451794bd74fe54c6d49fd517a538c6ae8,
  unpackLow 65536 60 20096 114 3 0x551a4ab94b8f506a4be34fc1449751e64d9545ca4c684ace501b4a1355a440c74ab943c842cc4f174c6c5deb5541527459db544b688e475c50bb584052854dee53c553b333ac41f24be257674e5b5b18b4c54ce558cb51d04a7733792ab04b723ea92f8e3bae3eef41eb491345e34a2c54cb441d45493c8653c7541a56b85600467147c748604f835393512445a939c452cb49b142675b4145664745600f4ff047fe396250ad5be55a634195578f5dc146cc5207537055384d833b254dca43df63214ae4548d544050e35a7547be5eaa4ec7573e51e43da356be568156804e914b6956a249ba886c44ac4bbeb2ed45ff43f756db57bf46c352ca468a4a9e40ba51fe538157ab530a43c0510c47984f3459a457a04bee51ad3fe952dd48bd4e13477555355432503850bd552a5c624dbe51673ecc500149a75096475450a043864fd94b89528c48ad650d4a594f5144da4f1050a94c5e4c654b484c274ee1499c4d4b4c3d4cd56a79,
  unpackLow 65536 60 20096 117 2 0x4d9e47395f4f47904ca942fb48ae4ddf47bd51d5501d475f64aa41355bd364cf5c8040d35b024b7e49fa5fa550af43a25d8548463c5b47d7510f4e0550984a953b8237525470581551b14446564b4a1256824f424ae8575549dc4fc7528f473a530757de4c99501aba95392b3efa3e5a36fb4ec73a274b5a4c794d744d2e44454f9e506a53464b7e4dd94f5556084d1542fd59295435505057f6587340f94e8a4bc448ee43b2571a4d8d5ab1523043c54887508f640f4815590c5a685105482e5698415d5aa850974f274870506256005e6a45544c1051634cdd4eef51ff47aa559354b54d9c4cee561c4b3c51a6649d,
  unpackLow 65536 60 20096 119 1 0x4d23500a4fdd49f94cd04dd14817584f547f556e528a56273ff84ff94de757144f14538b3c0e4e6547d3435f4b2462974c3057044d2445fb51354c0a49233eab4a1040f24f6b45715002430e52604d3f4c364f11450145ce61234be64a724cd44e0a4f554f7f486c4dbb4b924b494ee7568f47fb4bf86746]
private def d0 : shiftOk pts D 0 = true := by decide +kernel
private def d1 : shiftOk pts D 1 = true := by decide +kernel
private def d2 : shiftOk pts D 2 = true := by decide +kernel
private def d3 : shiftOk pts D 3 = true := by decide +kernel
private def d4 : shiftOk pts D 4 = true := by decide +kernel
private def d5 : shiftOk pts D 5 = true := by decide +kernel
private def d6 : shiftOk pts D 6 = true := by decide +kernel
private def d7 : shiftOk pts D 7 = true := by decide +kernel
private def d8 : shiftOk pts D 8 = true := by decide +kernel
private def d9 : shiftOk pts D 9 = true := by decide +kernel
private def d10 : shiftOk pts D 10 = true := by decide +kernel
private def d11 : shiftOk pts D 11 = true := by decide +kernel
private def lOk : shapeOk pts 16384 60 L = true := by decide +kernel
private def s0 : sliceOk pts D 16384 20096 60 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 16384 20096 60 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 16384 20096 60 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013d57f : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_of _ pts D _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) lOk s0 s1 s2 ψ hψ hmask
end Mask13D57F

namespace Mask13D5FD
private def pts : List Nat := [0, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 16, 17, 20]
private def D : ShiftData := [
  (unpackInts 65536 28559 81 0x6f3c6f700002000000000000000000000000000000006fa06ef500026f846fe078cf000300000000000000000000000000006f956fde00026ede683600026fb370dc000200000000000000000000000077ab00016fd866c40002000000000000000000000000000069c10001700071510002701166bb00026f5c6fbb00026fa56fee65600003000000000000000065fa000100006fb66e113a540003721d4a4f00026f426f33000200000000000000006e2b00016ec94a7c00026f5400016fdf00016ea981a900026f1c6f2e35940003000000000000439300016ffc6c0c00025d4000018f8a00016e55518e00026f856f3100020000716f6def000200006e25000100006b4f000100000001726900016c5800016e8900017186000170630001,
   unpackInts 65536 35210 81 0x898c8bd6894289b4f8aa0005899689738abd1ccd0004893489aaf5da000389ac89bb2030000387b98ad82729000300000000000000000000897b3227000288070feb0002891efc02000289781593000200000000000000000000000088758a451962000389838a30889211ef0004895d885bf4ac000300000001897728a10002898987aaf91a000300000000000000008c6189688a78f52500048993c63000028a4d87f512e800038920ee550002000000000000000000000000892f88dff77400038b3e2e6700028768250e0002e4d100010000000000000000000000003f470001163900010f30000187a61e7e0002f2b80001000000000000000000008aaaf8380002c21d00018791f8900002279a0001000000000000000000000000f7d100010d770001f70300010000000000000000000000000000,
   unpackTri 131072 9 0 9 0xafc69b4e2baba7ac1724e57e0cf6f62cc933b757e4518fe59f71c9ea0362b9ceaf3f289e8ec1e4f4a7432afc8a1004d629c5392090b31858c7d5f911e28ace7d60fa8b3b47e69543cdfbd5f670fab9daccd4a66ae369ff8a7feaf127210afc5),
  (unpackInts 65536 18397 81 0x4789473b4cbc00030000000000000000000000000000000047ea43fb00020000000000000000000000000000000048543fbb117b0003000047eb479a00020000000000000000000000000000481946865f19000347e446c3799c000347b64753000200000000000000000000000047966fd50002000047e13d52000247b347355815000300000000000000004886000148254dc6000246507188000247ce456e00024519000147a24819441a000300000000000085c700014aa9378500023f8c0001481e455f00020000470d4175841e000300000000000046ee0001397900014777700000024a154d43000244d668a5000200003d80000000020000000064c800016ccd00014ee70001678c00014daf00014f050001000049cf000140220001,
   unpackInts 131072 34879 81 0x110d0878344d603e7c00088858443221e6dd36c0004441ba2101126ce9f3000222154793400024419a20c110e4115c00020000000000000000000001107688764472a2449e6b200054420220b5ec860003442021d70372e00034425a11a838d800031fbd80005108c892f14e78000d118e88d67f480000c000000000000217c848fe000243503bea400048867413dc15d4000688bb7cf2000090faadc0c0001225b42a40000200000000000000000444ca27e11576ef5f00020000109eaf130000121aa4343600024380a24a4468c0003000000000000000000000222fdc25200024473000000004f7fd0000875a8000200000000000010f7486ea7f528000c000000000bce8000435c2000174fa00005a5b6000100000000000000000000000001b9a200010000413b800020000000000000000000000000000010e22f8d8000108770000200000000000000000000077dd0000400000000,
   unpackTri 131072 9 0 9 0xaf778d232bf2268e141e857e3d6a3265c535a057e362e0652554bd3a58aab1a23fa73f4b7ab1484dadee8af96ae36635ce5d19478f7391c0d615f910dbeaff7598ee71fd270a9dd2cd6e15f9143da880bca9d28ab94238acf152ebe64caaf02),
  (unpackInts 65536 31756 81 0x7ba27b647d230003000000000000000000000000000000007c2d7bba7b0f78b700047c037c337bd278c7000400000000000000000000000000007be27cdb887700037c237d1d68d3000300000000000000000000000000007bcb7f0e745b00037d1a7c667ce6728800047b927c1579c900037c507be576f90003000000000000000000007d9e690b00027d3678ad000200007aaf7e576fe300037aba7b44000200000000000000007c697dc16e6100037ad170d400027be97c0900027c8880b600027c677aeb7f5500037cb67cb5767e0003000000000000000000007b91758c0002000060df0000000200000000000000007a01000175c800017cca00017a907fd4000200007ce0936e00028de8260200020000000073050001818900017e8e00016c230001907c000176cc0001000069e4000177880001,
   unpackInts 65536 29030 81 0x713f71336fcf70e7736adf9d0006714970277105e1350004716c71056f587260701d03460006000000000000000000000000000071c071537043e1cc00047222719d70227225751edfda00066edc719cdd4400037197727874447a0802c20005000000000000000000000000716d70a2728fe482000471076f627182745cde0c000571457175717b0000000400007253741b72cd03fb00047205719d72b103550004000000000000000071ee7128dfa6000373d273637835df2f0004710e72a70818000370eedff50002752971f102ff0003728a032e000200000000000000007140715dddbb00030000724a742de1af000371887379039400036a6502ad00020000000000000000000073fc0611000270b8deb700027c43df1c0002dda40001dec000010000000000000000000000000000076a00010448000100000000000000000000000072a6dc5c0002e01a0001033800010000000000000000dfe4000100000000,
   unpackTri 131072 9 0 9 0xafc19c802be8a656f2e4457e44e2366e612b0b57b94d24a7f233d7c9b942befe6985355a98114e5e27cbcaf5d9f63ceec3a86346c9832a504d15f9144e79de94ed76702733429a61dc7995f9136d59c7cce64a6a9d34f79c674e1ee7c1aaf84),
  (unpackInts 65536 23773 49 0x5d0057ad00020000000000000000000000005cf85d45c21900035cc4522b000200000000000000005d3cdbdb000200005cff36ae000200000000000043ba00010000000149ab00015ce5567d000200005cf55c5600020000cae9000100005197000100005c89000100000000,
   unpackInts 65536 28492 49 0x6f466e3102c900036fab380400026fc634610002000000006f5fc8f8000200006f5c482000026faf70cbd44500030000000030b900010000000000006f517110e63300036f05d55c00026ff80000000235cf000100000000000000004f4f0001de5c000112420001000000000000000000007350d71100020000000000000000000000000000e4ef00010000000000000000ba97000100000000,
   unpackTri 131072 7 0 7 0x57e45b74d5f913e04e08dabdbb5b4352374e472b93f50a10650a7b56d3f15f91cca8b32e4c5e26caf4ab657e34e6eb4543a8d1b2f9e30ba473cafc8),
  (unpackInts 32768 5908 81 0xb9b9642000400000000000000000000000000000063d878e00022e265e1c001000000000000000000000000000b8c96baaf5a000cb431884000467d4c5d000200000000000000000000000b94a6232784000cb8d0f800004000000000000000000000000002d288410001000017be0004b8b16e72ab2000cb1a16201d44000c000000000000000cbb14ce00040000bf300012e7f0198001179f30020008b83153a00040000000000030080004b802fe600045bc8b6c00022cfe52ac00117232faa0008715000131c24df80010000000061300009873000325f000096d900025b4dbc600022e066a7800121f90002000000014b900020000000983800026b3000097830002d0dc000800021ca00049fb8001,
   unpackInts 65536 31457 81 0x7add7ae20a1500037ad77c287e54eb3000040000000000000000000000000000000000007a96ee4e00027ae07a5c7aa4eb6d00047ae07b267baee78d00047ade7bf6ea4400037b740eaa0002000000007ac87ae57a51e7c60004000079c979b7e07700037ae47ae27f8c000000047ae07ade7b1d13520004116200017addcfda00027c07e793000200000000000000007aea7a55f14b000300007bad79b2e6f500037ae57a9611f700037ae076090c3b0003d098000100000000000000007ac77cb3e68400037576175900027d34e69c00027b5fe59c0002e7940001000000007a21ec45000200000000dfc20001ebc0000179f704fc0002eb7700010000000000000000000000007a8ae6c000020000008a0001000000000000000000000000000000001365000100000000000000000000ebd60001e4fc00010000,
   unpackTri 131072 9 0 9 0xafc59883abf19fb6b3ced57d1746d252f350a057e45d5c265391197909babb627abd3d94a5bbc693a80c8afba993e4b8268c933f20aac8545dd5f2515269f6955f368fb7329f98c1cf9215f914b98e6f6cf5ea6f1d42ee8bfacc5ba884cafa7),
  (unpackInts 32768 10438 100 0x5206a2c17ba00030000000000000000000000000000000000a06d33daa350006a27146aa8fd610a0010000000000000000000000000000001476a9c3089e000d45fa8dc516ca2d000227d8513cc78800180000000000000000000000000146ba6e00004a3314653c7000060001474a8eb5544000c000000000000000000000051789dec7ff000350928ce8001291d72f00009469253a0004a6b5429a9cc000600000000000000000013a72a7908bc000d31b37980004a2d574380020000a48d5b5000252a8a84594180030000000000000004640000591a00015656000545ba7580004a329688800250e4a57c001298b5130000800000000000afe8000ba3300029d02d8800020000a124000aa1d2a2800093c90e690004a49cd5a8002000000000002c650002ae34000a726657c0008000000100007a38000a98457e200094b22d7c00040000000000067c80006a6880015810000551f80016fe600054ef000126d400052f60001,
   unpackInts 65536 31197 100 0x79d879a877dd75337a21e9ff000679e579c97e5e732ae877000579ec7911000000030000000000000000000000000000000079d3794d7ea876a4e970000579d77ab87962e952000479417c0f79690a5f00047a047c53774ce8ee0004000000000000000000000000000079d879a97b460b33000479d279867bec0c8b0004784b7c9f7774e5dc00047a5877650c5c00037f107678e78d000378ec78277a2c1146000479ec22a100020000000000000000791e7972e77b00037981e3f300027a67159b00020cd40001788d0e0200027a6279b8024000037a4d0f5f0002000000000000000079f27a277b920ce400047e5975dae583000379e579c3ec53000375bce91b000279f97a550a5100037452e78d0002000000000000000000007b87052d00027737e65200027a83e5cb0002e8e30001e4070001060b00010000000000000000000079b87ae80513000379cf7a4807fa00030000e5b00001e92500010000000000000000000000007bfe1297000200000e060001098b000100000000000000000000000000007aa40f4e0002e4700001138400010000000000000000115700010738000100000000,
   unpackTri 131072 10 0 10 0x2bcd666baaf0193264d3dd5d69169b98624dfdd5f773bb39a95ce0967588afbe94a8ccf267da944b19e4eaba22882527e79d8d550367f6d266c57e2cff3264b519d89e49cb43272311d3a569f4ff92662f48939f41483667f472d62a604abdf286bb4eabb8e04131a6aaf36f0a2f8cb1fe7b1eafac),
  (unpackInts 16384 8469 81 0x21e17b66074000c00000000000000000000000000021138321eea622c004833a0b580f604a0010000000000000000000000000851a0b8270400386aa2346f7c00383c24b788340030000000000000000000007f19b3e000a9ac8f44002825e16e000a03985f1d7b000c00000000000000000858606f9be00038131b8d0009fbb6fd4002867db8700080000000000000000083edf0b000800000000007ea1d3f000a11672d40020000000000203000061a20005be7000620465f00027e628b0000a08889b400272b0001000000000000000000001000298200060b578300020001d5b80b800200022430005f970005c4b0005f5b0005eb400042150005e1a0005ee10004000,
   unpackInts 65536 31025 81 0x7937790f78e97adc78d0e7fa0006797c78937771771fe7f200050000000000000000000000000000000079517a8e785a836de742000579977a03749ce7950004791c7906e9510003792d792b108600030000000000000000000000007a5a79688295e6e70004798d7925e28600037933791e7882e60500047bcd7738e76c00030000786be1dc00027503e753000200000000000078777a200c630003000078277f94e7bd0003000078f4e8d90002793f14910002000000000000000078dd79ee0a0c000379057848f0600003790478c9dcda00037d71ebeb0002f4ae0001000000007952091f000200000000e5a400017773e80500027a57e6f10002e7610001e7b900010000000000000000000078c2147c00020d7f0001f3b50001000000000000000000000000000000000001dc1e000104cd00010000000000000000000000000000,
   unpackTri 131072 9 0 9 0xafb39b4e2bf06615337ef57cc4e33a6ee1398557cc54ac666d9465d9e662bf22230148859e92ccff26cceaf889ca94e16e717737098f12cf8b15f0d149eea6071af7a98154b39baf54bb95f2d577693a8520de6a412bf79720500ae315eafc8),
  (unpackInts 8192 1481 100 0xd62587388800c0000000000000000000000000000068933215019a000432096b0074003000000000000000000000000002bc1a2ce7c0032ef97ee9420032e0175cbe6003000000000000000000000005e92911a2c0065df2c167c80065c02a292280065852cf10040060000000000000000000182a0a40022fbac400045d83244b600065d52b436c00065f1255000800000000000000006fb21c80080000002a90ae40040002b09799138003000000000000029692b40045e37c30008a505960011624f1000231f34b800400021d98ec00400000000014fc0013638004ae4cb40011d140025b40e400088b73d90011eb4f3c0020000000001066000b40000257a385800a08800100000040005de6e78008d4c0013f70a580040000540005524001462000537e001c668004190001d8900041ce001b020004734001,
   unpackInts 65536 29986 100 0x753e751a7555e3210004752474a7752c7464746ae39d000674b5754b750c771d768a771906ad00070000000000000000000000000000000074ed748a76d0e449000474ef74b9763fe48200047537752f75017aa8748704760006763075590422000375157587752ee401000400000000000000000000000079c6742d739e7485e3a100057545761ce0e9000375040cf00002756c7743770a75de06af000500000000000000000000000000007582762ddff50003752675adf6f80003756d730c748fe3940004755b18cc000275b6e53a0002743f74e374bc06ad000475c675c7e06400030000000000000000726873530b7d000372007645df8c000375c2e76a0002737a7374e49f000374f675abe04200030947000100000000000000000000754101c8000274e6f2af00027325d2ee000274cfe6b2000279c4748306b00003000000000000000000000000e0400001e5a6000171fae3a10002e4610001736de3540002000000010000000000000000000075b7e1d000020000e47d0001765909120002e4990001000000000000000000000000e5500001e3960001e188000106a5000100000000000000000d8a000100000000,
   unpackTri 131072 10 0 10 0x2befa7270af619c394cef55f8d386e985f4e07d5f77400e98bfcf76e83b8afc39fe64c52a9390fcd8a2e0abeae709f362e9c3cce20a85e52a6e57de4d83672892483b3cb4b57610d541c957e44d2527d2d35af993ecd492c82d31df9ec62be5a70813e0b9c2f4e16a7a732f599943d2c4e6096afb7),
  (unpackInts 65536 30784 64 0x783e7613779675530004000000000000000000000000000075296e2387040003783f781c77fb7b83000400000000000000000000000078887676000277fb76b20002000000000000000000000000781378f27e07000379427f687826000378ec77ea0002783178777809000300000000000000007a6b7c5600027ce47cdb0002795172e60002789679cb6b27000373297cd8000200000000000077bc000171360001000078467d8a00027300000100000000000000000000905f0000000200000000771b87470002000000007fc900016ca600017d39000178f900018b74000179000001000079610001,
   unpackInts 65536 28803 64 0x706b6fcc72536e220213000570a87042dc06000370897095745670f574c7df3800060000000000000000000000006fea70c8da0700036fed720f7439021800047058732e771d778cde6c00057081705f00b3000300000000000000000000708570fbd79900037076713f066c000372ca6d9b716ee41d000400000000000000000000000071ac73ef02170003704bdc73000273340000000268a36c3ddefd0003722cde630002000000000000000070f1df2e00026efed9e700026aa901d0000202370001000000000000000000000000e1040001deef00016f3903c8000200000000000000000000df5f000102480001df0100010864000100000000000000000000,
   unpackTri 131072 8 0 8 0x57cb4d1215f4540c1a319abf226e0337cca65babf1e73cf384aa225cd9195e5939079a0b4a60a7e8737a057e44e2ba7acf1433994fd1a33a3acafc89c3ecdafa9355377c995d4caea6ee0afc2),
  (unpackInts 32768 13883 81 0x6cd2d99db7000030000000000000000000000000000000000000000000000000000000000000000cb06b9280026c24dae2d9b80036d06d685c24800300000000000000000000001afa37730004d425bd500026e1cf4a400135c66d90b7ac00180000000000000000006d64e33000136736f16000000180006d1ed5dc0013a6d0002000000000000000db71856e98f0006da51c0b80020000db18abb80020000d49400080000000000184d80016330c67c001368b63120009ae92eb00004e814000b6c6be9a000800000000000e5ac000b5200002d1cc000b5846d720009a7f9a0d0004df90000b0c0da820008000000020680005b4600010000d490000cfb80002b378000afa1000200021660001,
   unpackInts 65536 31820 81 0x7c537cc47bfd1a0f000400007c467c637fd4ee4f000400000000000000000000000000007c657cfa16d800037c807c537b730f0900047cac18d200027c117c6d7ccc1e5f00040000000000000000000000007add040100027cde7b9b7c46eb7500047c4a7fac0e30000300000000000000000000000000007cc87cdc0bdc00037c537cc57bd5f12700040000000000007c8e7c90e8df0003000000000000000000007c3c7ccce5cc000300007d487d3d12a000037d157be2e4c400030000000000007c41799e0dcc000300007c5a29b000027ccc06f900028011e8470002000000017f2d055200027bce141e00027cb7ee5000020000000000000dae0001000027d900017c85f79d00020d77000111cf00010000000000000000794312050002e75f0001ea8d00010b8b0001e4180001000000000ff2000100000000,
   unpackTri 131072 9 0 9 0xafc6ac9babf238d753f7857dbcb8be77c31adf5771cf71660d3369399742be3a4dd763c69cb5460d270baafc3874ac7b9a93152d9ea30bd9f2d5f917955890acdde6872bca909241c43f15f912f7c9c92cc81295a73d769f194f7ae881cadc1),
  (unpackInts 32768 10845 81 0x53eaa4d93d200030000000000000000000000000000000000b1a95578002000000000000000000000000002990517aa39c0018000549eaa91579a65a000800000000000000000000002b3957ae000946f2c131b96000d585b5300004a94961200020000000000000000000ae9d04780025250a2840012aa359f0b4f8001a9195008000953faa64551ead400020000000000000002825515800080002a23544ece94001a958573a00094b3a35d0004a51955580020000000000029f90002a8ce6a380025210000552e357b0004a8e552fa2bc0006aa40000aa5a5344000800000007d84000400027560002aa4c58180024c6c00050af0001619400055ee000100019b040008000000200000002dd000031460000ad0e0002000145a0001,
   unpackInts 65536 29979 81 0x74d175cf034e00037505756773ca779fe32700057504753f73910d3600047525750f712d77606c1106c80006000000000000000000000000751c753fe31f000375361575000275f574c106420003751a76bc01ba00037545747d08a000030000000000000000000074b3e304000274fb751677a8e39c0004751873ba75796b6606ac000576ce0747000200000000000000000000000075f906430002751a753374c20a0700047371752b6d3b00000004000000000000000000000000000075907dc6e34b00037098074b000273c777d50662000374d908a400026afa0779000200000000000000000000dcde00017d5de340000200007581756e09c000030000000000000000000000000fcb000105ec0001e3f50001756a03b9000206e600010cf6000100000000000000000a5c00010000049600010000038c000100000000000000000000,
   unpackTri 131072 9 0 9 0xafaa977cabee6731f39d357c852a12aa41389b57decd98e6ecf38299bb0abf1272f92a519b26d07ce6f76afc2a09c4ba06749522cd9cb1d2bc15f8b322098194e4aa7aa9377c9bc5d43515f7fa6108ddc753025f5f3e01e5cd4d9b685caafbe),
  (unpackInts 65536 4600 49 0x12251eb7000200000000000000000000000011ff119772c00003123e16550002000000000000000000000000125b000000020000000000000000000009300001126708600002000011ee163b00020000000000000c56000100001bd4000100000000000000000000000011b78cd500023e1e00010000000000000000000000003785000176f8000100000000,
   unpackInts 65536 30430 49 0x76d3763608e5000376dc749a0722000376db75dd05700003768738f10002000000000000000076da59670002743902910002764f135d000200000000000000000000764f108600027681c5ed0002000076e3bb7700020000000000000000000000010000000000000000000000000000ccb900010000559800010f900001000000000000000000000f790001309b0001000000000000c43a00010000,
   unpackTri 131072 7 0 7 0x56d93082d5f1334e1e2c02bf225e1f2657a7562be2f467f5603c1bfc7f915f91c694a61344e17779b766657e452fa72b1f9884e159548af104cafc8)]
private def L : List (List (Nat × List Nat)) := [
  unpackLow 65536 48 13106 0 15 0x6f2d29a631d128a82b1c27f136fb2e8e28802c2d804c24973ad82afd2b568b53216a26351b4718e421fa252a272a26d72935274736d42a182b557bb52c1a720b1ed3237f228e296c2870240e26703369269f2b567bad2f2c2f5276b823cd24e3269c29212c612d86299d2b559ae71a291ea22307234f2b7b29242af933cb28622b57972a1d8f239d2710266a2c522ab32ffd2c142b55982320ce27ec288a21cd27cc26402a072b579baf295527e226c52b9326302c332b569e54266d265d2bd1345627882b579d482d1a2d7e2f1828cd2b54991c2c6426962f922b5599d72e3f270c2b55747a893f2b539a512b556146,
  unpackLow 65536 48 13106 15 14 0x56312428273c2c45206624c1433a3add324f331b301d3baf2c4043164068312c3fe938fd2c13359e2f8c2dae8891271c26a92c042e55296d2ca7610e28f032d72fb7365c3787245f38bf3cd0315b2f553056365427a133f64164642b24d737ba74ec295e277d288b29c42db52f1c2b532ea169f9246d23c0405022db3140234000002b362fc229bc237c2989135025fb30d2219523ca21db25e43140266a25022b0422062e0836675c773ec41c4110d014a62d332e182292274b224a250635d2483c305d283b31c576162bec2c892ff6371f2ccd28d92cd62f332fb5723624ac2d5e22e4293e2b50296c22c118822ad13a9939b72e3131672fe979c124fe24c02e16234f36e62d7b36ab2b0e327765802f6037bc3959331a37fe295e241334c22e5d38082f185e7432f834eb804625632997296927db34962f1228ca2a2f6bae3189344f2fa02e782f723e5c31de320479f71a1a2c951fff1b921ba92342246626fc21f9270442fe27522ec8635d28b42fa029973b5e23b71eb22c1f367d3b1b379e357e326932d035e530b18c1339332db633c4267729ef6867288a2c382ea63d4129363c9a32d12fa02bb52ec62aa53249302c320429fa8c162b3a2b00335534627e7829b4349d2c3b24cc18010e5b2fcd14ce1c021fff27682b9929b8279c27fb2f3941822225318b6a5a2d0634ee2dad418833e23ad630063108361e32a283b82e2c2b8b2d89292d2e38292422606fcf1eca3387342f2f442e173384375934f73971324f319e2ff833bc346856a37e3f3575684b24af371731e33ad32fbb3598395033282bc035cb31152f8989ae307231152dfa5780347530d12f09299032cc34933513353e2b773a9a3222366d2a52315648db,
  unpackLow 65536 48 13106 29 13 0x424f2fea21ed2391239831ed39632bce1d8a56271efe2def31bf3d602b532e3f32083a0027bb2b8c35463d3731b039892a9236552a2a2fbf2c0526ce32933d1827d62f1c79d6298a26c226ae2cb71b4f33ef1ec44ea933f0381e50d01ced2fad269d35aa238e23aa3995227f22de29a15d692e3121ca23b92d752e3831ff02c23c4830912b262f0f28a816cd24a13e4023d820da277a23db2f0e29e22bbf2c402823323c2620497824e43b082f973e45367f29f6364d27b431af37b837312fc62f3c3b58579d2f3e21f935972adb361330a32a561fcb33d833ab3c12336938b6345f858121731f4e28861fbb35ed29742e132fe531714a2d1e9828562db5314033a436ad369037e13a6629e04165426222e53545370350ba40143a16338d2c202fca369c36c529d67ca21fdd2ae61ff91f901e1d28ae268d22e52a22298535712bab343457ac3d102f75259634692e3b2f24396c1aaa28e037ae6067202f1678323e3a6f2a60271106244217355f36a434ee1c03159332ae1eb51fed3a8b310d28572fff2c0d287c2a7e31f526502d9f517d30192bc6339d2710319b3a9f36f129ab2b4f32a0381327942ab8378f2a5328b8388031952a27331c3294314d394d5ba12ff789cc22a82a6829a123f32e042d1c223336f526b62c1b5a5c31b320f223ac2bd81a6b392037f932e73c2836c73ed52c2e21b830f322ae3c672211330226f422fb4470393d31233cbd2fda78071e713194253526522864307f35c325473db958403aa846ac32db1d5d2e3838053107386d30262f993427370d27e33f593525268a2ec530b9312b43ec3409348c31063319290e33c82e3e30ab2cdf8d182d6e250c34ce39c45d88246d3cc02c7f2d5f3a32216e1a3b3c633c793e0c4005329e38a064a137f329202f8d180a1d16101a20271d191a581f8425c4263d21df2a9d20092152365f25182e715fd8291f338923953c6339941d622a1b3d86369526cb3b1a44eb21e84c0043c031b5234c3ad3329e4b0a3a732ddf2dc3272374fc2a17288328f0293b27f12935337f579131a12b8a3fe72e072efe348f2577262636f93584235c41711f363f992f3d42fb48a42afd2b943e9630502c622da636967ed9284b29b42b822a7e30e032e656473c122e84257f247b36962d5e37cd3f442b5531ca338f431c33af465c24a137ea373430d82c7938253b46341025de354433c9327883b00ea645a537f650792e923c122bc635dd2e8e3583255c333e3d672c70361633d735f843f736662b322acd2b0a330c30b333d631c93250381a3110310637aa2c9a3e28,
  unpackLow 65536 48 13106 42 12 0x33d538893c8643e4446a3094386939493c093f3a39b037b6203d35b535d822612e813fbf2e3645c22ced29ea48553c873a65331c35c136b269ef30503308382a1d531b340f91349529fd168e21d925372cbe22892961297d29f540a0260c397933cb3b6c29211f304917364d389a3b2a2b3045193084345745cc3a192bb435ef2dcd329838c8278f2aab30a33a394b9c2fdc25fd1c7f2b8e353622702bcf2b7823b84267382c34e62df33a147e0e27492ad12e712a3f2bd526e932d92c1c32d1299e3c1b30eb2c0626242a1239dd40c834f834d12d72286a3a1227a136ef38b73c382aa335a93a4e394b3a6c33d83622372159ef30c13f4a31071de32f2d415432c43b4172691cf32d741fd31e0d198d2816261c29d9245a284a347d3055336a2e8d2be1212b2b3523a3336f324737c047ba27313b9b32e029053e3139f12e53258c315425ec367336fe27532bf530a63bf31e4d2bea28243bb429872ab22ef23d7f32fb36fb42bf36237fab1d051d1725ff292229b428062d1036b62aca2652394d3c8434863d042984351b272240782faf2b622de73e3f335f2f03323d26ed36d836de298e2ea034222e8621962e4b4eb82fc43c0d4dae37bc30022e723c2c37fa3b44371e2bb75aa530db3b79791f2c272ad4292a215c294a3204271c29d33ace17903581309b28952a4c2fd82a9934a435f9353e35bc31502b9b2feb36703044210145c33303337e32512bae4b83395059ca2c6a2ea72b502ecb441c371231492e946dfc21a02d3619fc1d4223062bd5262d276c29ab2ac73f321f772afa36a4336028e338382d25263929a43c5732743a524e1b35f22dd22ce8323c33e02fba31182c30244844116573280d1c453dc52c0f26872c5803ad404530712ded32ae201911652db32c481a022d33257920493203281a26232b1820eb2dc42fdc4cf045c42c3434b5294d427625af22e82e7f272e339233df33664e5525be2c01329326762fc1353f240647ae3a862ea3296731d52c24658641e7299b3f7a28e913d515a92c2f24961626234229b325652af92af12efc271a3ef02ad6280039b32fab2ef1318d3f222f503c2837cf2088209f310445b8338a522b322831e5372a37c530712a9c2f2a2c802c6a368c2f5f3b7a260a5c64280a39702f5041a12ac244c240942b7c2f8728a27cc4262832c3296d2d8c39f92e8f27c2444532a3336a3a01219635433b1e3208224f461d25653f7c30e349792db63c303e4c3549238b37ea33b2243337ec466e2816305f280d2ff33b96420832e92e532d86376134ae3119347834eb85ea27193a8029bb2db52c0723cc3bac369f2f25278d303a31842d433a0b2d533ab23743339e2d343f952e683ba82ddd43642a7140f92c532e28472f2bb7312731693b0a28e2329832a636133a6735d035363068331d2ef9337e8eba29fa274a2a132b28271e46522f7031b42c672a6c315140c7345f362a2d6c34823d2d32423862291932ec27fc33292e692da532f93b6e326d2dfb2f4f289c29333c0c2ec5323b35a92e3b2fb42ef2302434802ec8318033d4316833ed33cb4889,
  unpackLow 65536 48 13106 54 11 0x3a8e3762305c2bf72eb3394f2eed2b67337a31bb2ec637032f3628833e3a2e7f2ef728ec35f43816484632b433b11f4a463c3b482f5a399037f728b328ac334a26e62ea5377f35e95c1d34603b6d7a7c2db62def2c562ccb32623316242b35fb333232682dd32720459930f02be22df42b662fd3332a2a9c40043f9531df391b33db2cf5411e2aed2c3337273a4e537f2a882a88278a25da33a723553578288b2c4e4b1c32d834eb3e6e2c0c77301ee328ae264621f526cd28ae32182bda2ee434f039852500398b306429293be33f9a3caf35b54c673f8e29f32c022ad8320427f12aa52c4412b434e549dd286d1ac42cad2c912a3d266102863196377430d12cc930680d812c5b276d19ff25e42d4c27ad2d4c2f612456289622df2d6138f73a3f3c4242a227a628d81fac36a038d33b1a279b2ba333732bdd2a922b5930fd3a25352e367f3334453735483741327e4f2231162ffc3ad937ce2d3725a036eb327f302e2bf7348256f93157374b795c276b25ff2bc62c3c2b212d152b6e2d372f143a8327442ad92b023397315337ce3cb431f82949336d2a7c3aa25cc52e3725b02c4827743ffc248722e93b713e58397a29cf284b387e68f23e58237a2b4431b41fe910d7272b212a1e57220f258727bd285628e325de2c5b42b2243a2e9d39b03daa3782444d2e8337fb46952e3c36de3ea04bcf25773fa5332234042f6f48622e382e4b43543a5324a83b4531962b7d34eb450f3e172f1128192beb2ccf41fd3c8f31cf355536cf30872c212eb22f3780612aab29112f6034662b4426cd2da4288a37cb32a3332132de3c5d3bc5291033f73d2222ce3c063299461e2b822a1e39c7289e36431f273db634512faa2ed038582aa649072d3b2ab9297133d930d44cf0337c33a63a7229142cac364e31e12a8f344d82512bd62bde38ce3acb3db0368d3a9d5a632abd379626d73f1932f33eae12ea319d34572678266f1eb52b3224c2293e3ca039673077261f3a842805419b351b36f22bcd33a04811356f2f8731b62c46341a2a8935f237e53d5e336130b430df2ebc346a4950777d308631991e493c1e3a0632513230337730d437a23a28365626cb2fda2b252ec62efc2a0324432e0e3cce437530e83637400a2e3531d82cd52d1039bb2e13525329762de325042d652ebe2aa73a2333c3424a38c933743407323439304a14835834f736e52987392735862e5538b233d72c98366b3d1d3389410a377b2d9a35753d24352140fe439625301fe8294125d33ac3302f370e2a4837d8314f2f22350442e432ce34ac38ee2baa327b314930ca2fa82efe327531252e108837335a2d6124f72f752ac3337e33e937752f8325dd2c942b7d355730962dda377935ef2a242ed4346135be3cba331e30da2ba8360f2b533395265139c539d62f82348032003bc843322c03332e31fc2b3836a232623468336d3066332431b42fed39832d0b4981,
  unpackLow 65536 48 13106 65 10 0x34063f2235662d4e2fc12df72efd3ab13a1a32604cf144b1315f3337379b34df2b7438f240ab0fac314554dd296218e32ea425fa2173266104503c03354d26382d9c1821171e263635a81e082b6728f22b5d358629b22e3a2579298b309031a72402373632df3cde3ab930c0396741472e172ee54179328836222d9928c5285429fc34e028dc17c54a4a57002826250224e6362b281b21e406a43f542deb2b8c1ed723dc11cf21fa237a267d2a97318c29ae37c429d42aaf2e972b2b2e75323123a534e22beb27f6447f2ff1331d2e682a60334f2c0b315f27e32ede39102da92d4b2e0d33b236b533ce2e2b3d562a9f374f35c737c02b39391a3bb0320435e2354632c734c236bd6a612c87382b7f1322581fe026e229a22bce29fc29a62ca42586312525cb34ba30cb28334771357a36f72ac92e323a42306925753a48277c2ea9308c2f84268f2cd735c326532af43c3a30d62cc628a136162f881f893265450a34f53ad75d372fc5787024d020812d5525792f3e288f29373b6c2d75326935b62d423d73406a36883e7337e32d3635333a502c7d28262f793fc934dd4d9a2eac42ae29fc2dcb363437ff336c2ec73a4a27bb3c97315835de42ab38f5302232a2438530bb3d2c2b9b300235af329f810826d8250a26aa2bb31eb9361b274d340137f3323e2c41383337942f49310e39dc2d9032ad3187301b38e23d742b562f3f4216303344e8397548b82273466b305c30d547f5317931fc254c35eb314730ed366d347c387b39652d942f642d9f32fc2f6d883928152ec225e2304033dd2a904ada32dd2f082db63695300539e1236836f81d8f3db72da246764384302537643f4634cb3f0e1c34307643602dff3ac03aad313e3fac604e2f97257632d123d618660df83b9a256c1b8324ad244e2a3528cf2bc12c512ae845792d4d2bdf53da2591370b39e128762b3c235132d83b07480d3123375a2ca6255b29d72a42388c2482236a3fa03a743a51391d43f425e23b0421b73d4439ee4b62577d271235392c0430562b97345d481d33113bc130b6359f323e34b62fa14b0874652eff3f683e4636ee49c4267d3c6e2eb13ee03a1140a81d2d391b39682bc83b0331d93219397139bc35db2a5a24522354256529d8385b2c3039112dec29e9347442962e7941ea2c3b31e235b338af3a903163289a2b9632dd2e17809e254f30a93289357e2926374d2d3734eb37ee29c82dd92e652ca237da2a352c5b34d428402af636402cbd3591398a31a42a903eb3303540b02f7f3b73357d27e42e44346b3ded3efc336a2c3c2f872b8a328433c52d5730102c8830772e4033d9311e336f4083,
  unpackLow 65536 48 13106 75 9 0x369539762e582f4635e737d439fc33c03b932db83a20270d3a922d9e33a63191386f37873a3239c7331e3d6c36ea641535fc2c7031a825a82b192bd21fa425f12ca73c2f38a72e9c3021343981b523dc2a8f286a1fcd2dd52a642e7a31e0420c36b630962eb0284337e241a634cf2f4c38b34285284a3207349335882c762c37381b3d8f2db82bea3a0132a6314827c648a03b68422b346937632f40365a2b493ac726a932c63d445b8e2f01369478dd281521c422e231862947225827772bbe34c732eb2aa32daf314c2ced37bb321c2e382f51397e364430ce295c293b37ab30573d2c34b225483b153e523d7b2c222abc399e31142f0c39d42ef81fb7376837062d562bba3d9c2f118d3922b9232f30b522332f3f2b6a23613909286f249432d740aa2db02e86294c1d553797380723a92aeb2f4d40262f28341e248048b831722dc42ad32aa440262bfd2a2a38ef34b65463332b22013bad2e7c4ed8365f3753315b6e98204f2c271fec24d822cd1f9e27c428ba2ec826f43dde2b1d31e03cbc3edb30f431b22ece3cef34ff2f9a2f1130c8394c29c240c92afb35362b4e3b52304036d34a822a092e263d7c2a34217f3d7b3f3839f734e22d1743cc283d36353ad335bb62c23678322d2c982f3129a17be02359277d2a8d27a729c3363c2dbe2c62317e2e9131a2303f34dc31163eab236d2d10325c2fee4f723d7b3be92b111df42e6736492e88497725cd2f0929971de42eab41e83ea2277f31d535df38aa4bd4365c29a12e2e33a32bf433ff29de327c29587be62d1c30812ed62df0368e2f6346aa32ac294535353a1939883ba62bba26383fe136d1363630f74ef933cd3e91385c3a3a2f3e312836093304397e1edb3955334c310d57c6332a27442a6b3c0e3b3639e336282ee82f0c2f527a2d2b5227eb2bb22cd2248432c628da39af2fed3fd548023e5d301d318f34fb368b402e45534b9c37682a2a477e4415388d41be4a872d2b2ad32a792bdd29462566329a337a2d9832ba3189319857e62a973ed534342c87399131fd3b252d4c2936307532652dea838d2b3b343627ef2ece335030dc33d43f153456269c30652df8329838ab39102f2e37c425852a4331352b5b2c983ce6274523c93545315e3ed6266b303a2d752a3c385e2bb237543f27318834f434d13501329c2ee02d7e309d30b135d7327a33c0343233fd3a7e,
  unpackLow 65536 48 13106 84 8 0x32e13aaa394b29462ec54ae140633cdb38943198384d29a02e044a5c283341da335139872eff29823cfb2d6d323c3fb93c2956832b9b362e28902cfe36d54149341f27286fdf1c3c2d8d229d1d3c24f8232727ee27e2283d288d44a42ac6340f1f383383294e3c24349c2c533c712e1138c92b1c371f36fa2ec82d2a3cd82b1a2ee6339f30e625b53583309e29c2301d44e92bc22c5d2ab8387c379e2bfb3c44428b3a4639ca5004376687fb221e21f32376246f2dea2d7e23a833662ac22f752e0b27582c6926712e6d2c523ddd2f8f3f2e2cfa37e7398036062daf1abb345535dd3753348d3e2b3f0237762f5037693a3651332d7c1f073927337841a33e75301434366f8f1da73ccb19b617401bb128c524a1282f2cb32d22498125fa333b25da32c4374728964353386f31e03f55284e353133d036f34616356924d5282a2faf3373331632043c59396d3df96099239827ef2de73097258e25cd24951fbe24c03aaf32f13f7f36e52ee3804024712c782b30207929ec2d713421285a302324c9362d2a143a732e20339d3998324826ad304739f730ea32ae31f434d22f6e3e66393b384c3a1031a035ef522e2eb72c4d1b252be539e02e562f22325c2483284630ec4dd22e74235637c533ab425538af36a488552b112e002d1b2ca7341a28f849b63f2826823b1336d62bd7423235a431f930c02be92f372c9b4aaf2784348e27b93298329d114022113f4137ae3cb331e9392c417f65c13b152e0b28d8184c2852109522ce217e1f6e1fad20d61fe524ab28d82699277631f53119329e334427ef41ca32bb3adf3bfd45702db833512b6c26362a45291d312337c73f113b0b3c2c395251f932d63dc03cfa285338103d9645142bd63261229436ee2e5544cc41d325a22af839293648325a2cab2c1f83eb234322942cb221e1315d33563dd4299d29182ce72d673261271326b73237334d2c8f2e9b2f79334136bb314034653d0a3339251130722cab265b2a68327a307e315d357934aa31712c442b1d3b5e39ae330b376f286b2bf2381832ce31d835fc333a30f334953e562f2b3f17,
  unpackLow 65536 48 13106 92 7 0x3bbc3a31188021812aea343a358733cc3440391e32832df82aef2565330f2f723ca837c6376e36e23ceb2ced29792f284414383146b5223b3bc6314f2643307728f0262d3a4f3d6c549a3199386a79492b9c268c280937c830842c2d2b8325e5374b3b713df535b92ce72fee41c426ed3dfd3564366031e8330d2a163c02249f4e4628362fe83aea321726883e3d2df323d63c53479c3bf63277244237bb265f46123f6929f22f3d3bad2f37327f2b0b36b87a8224d52a852c542b79271b2d182fd534d9284d3e552fe330212e862b2d2e0c2fc039a833ab25953eb83cfa28f8337437e9326f352b4adb34c432933a1f2f3e31874d613a5c31ea25c544641e53299b2c1b3a2d346d3b2f338238ed2e7f3c8532f18e4a2a6634c8332f2e0b25d6378324b03e3836ba41133cc232ff3e2a31932dcc4859394f2b0336cf388637cf1b981fe62ea732be2e5834bb33cc2d72308445e526f43e143d3432962b862cf6371a52d2331d30c92ebf336031ec3b76356d36183bf081af2fd338c92a5338bf2fbf2d3c3a7d3260336f388832db2c46483f28d62c31312f36f5230424743824324b490b39b2297e271a28232be42ea4241329112c142aa1402a3b2f464d49071e4434da335a39193c8d2ae02bd328ab1d862fa83183381e7cdb2bd725c73360456639eb32ca3bfd3930346c2e5f2c953a30410a291c2d9937af2d8f339b37753a842bfd31672a7c3d753acf34bc40ad3306346c1b3b2c543d1536bf519b370d422726653369330231993aec36613ab533753750367c36fb2d084e6c80643685295b2ff92d512dc4357a2c7a29ab35cf32fe33112f58337f2ba33a9021c82e9134c82e713a8c342a327920082fbf36503be2285b381537b8276832572e243d70366539f9305233ba315e339e2c4e30283060336c33fd325c2ced364e37534070,
  unpackLow 65536 48 13106 99 6 0x3290394843f028672ec423df3e1141e725812f6233052d0335183f9a398c335222ab2f6429542c4f43c530ac2e6d3fa639315ab6327623a32da030433956467a3a74326072a82b202cfb1efc1fba25a229c12c942a5e287f29e83d0a2a583636354a3854296534cc2b0d29e135512e5f3db92cd133833262406b38bd2bb834a829af28b338a441fc2c47404c34f52acf28f82ece380b3bb23ac528f42c48304738b246f9318436ed2e2c2f292b6d387c30c027362d4f8a08319b3a5a29223b142f712dfa2b5f2c34335639ae3a2639c931db2e11278944a037b24892548a2bde36433d68363c469720af262543dd335a43b53e932f1e37ea57d32c64278328141c7e16430c3f29fc19db1d14279626c633282b0e244726c232344abf2d5a2d5f31f432e63645359024b02df434482cb43d5e30f9319a271733403a293508624f290d444235873a1833c526f0379733be1f243199445d39f32f9454d030652edf35ac3bdc30b73a852ea033a82fc631e575aa24c4286525512c951d7f3790314a2a6a2ae725fa3a723406333d40292fb4325f366733002c6f3baf206839dc2d0f2e8a25982f0d2d123467324e22c433c92e8725982ba3286e34e72f3e36863a103da029873c7740a139463214322b34a0382a312732fe344631dd56f984e236802e22273f311936fe3df634fb291d2d11294a2e8b2ada3382278935bc22412eed3c47383925f932ea36ef23fd3afb32c531732cb5310530dd302434732dbd3248399533bb324e2cf9346b30772f8d2ef330f3322234993485345d31b931af41f6,
  unpackLow 65536 48 13106 105 5 0x30663ae02aef279e332723b82a2935563d3048dd4c3b45a142211b202e9a38482c3c2f6d32d32ac83dbc5af8290e238d28522f0029bd360b0782434f338926e3341517d713b32d6e36ad1b93268f250427492f3c29e62d1230f423eb2a0b2dc23a6a316e2ff1347028d931d3317736f249672a553183340629b645a52b0b4ced33a13a2d4090358735d231a4334135442400328639e93232285c40e9308042a521733b182e8436f9340433e02f5f30da84e22c9f2b672ba92677266f35d7287e386d2a5c4b212f2b35b6255e3bae37bc2d573910335c2d812d6d29852c48320331ad29c5361a40f932ec2c2b3721234e38c845f043b43125380b38f830962bd835543f1831a23563392a35b436432f90359992802cd3325a2cc12be62f2f3ba4292b3c6b23fe37c3360e2bfa36b82d94319031902e48330230213a1f3cc31be536813aa9344d37e934383afd309a3bba3e0c358350d522fb31ab21494248201230332791342c2ff1361d340d328f2ffd3e5331568ca63308350925e2322e2d4f380e2be83641339336c438fe2e0931152df62e7b2bce34572aa04192221c313d34642d183a032bf63b8b284e3d192c8b353c3403327137f42b2026d130f12fdd403f36ef28853641306b2b6b2fb42c352cdf2d3e336c2f2e33ba371635033350,
  unpackLow 65536 48 13106 110 4 0x29c72a4339a0423d36ce32e12ee831c537a8297b3a152a73341d41c93b2c2cb6337328162e2f350a26e2402136ee2f7e2ff137863dda4ac9305e300c2fb8334235cf4f78369436d8205b32222f9b41cd31652f412907850a2d1a35272b542ac54c0330da3ada3640355139372716238b2f1c3d65233b39a52f24204c39ad1e3330502b9e2dc6393135a03e872d57402b330b2b58292e393434ab449a4ed82c362c34285b33d032bc2ffc39a831cd373a373838c7315a34e33197591c7684327038df3f7d3dfe330430f9519c37582ee5302b3d2b3a472cc5348f2e66328741a4366b499736d61c18270922c5221c2f78396a36b61c4c366f2f9638103afe542c21734a882def315d2c383780356f3695224a35d83f182bf26fa32d922cc42ce232992fce31262ceb3b9e329d2e0f31802eb6346036be322641da37712b5433d53f482d3a383b390032e22d5c36de301c3412293838b32cf134983d072ab9423d3ea02d6a30952a233278340d311e30a02dbf3240363035583187328e35f34876,
  unpackLow 65536 48 13106 114 3 0x3b1328a435814c0237ec2f00332634f632192d1131c7354d34fa33764eee33cc348e28ba2cb330c825b91e4a3fdd37093a8230fb2ad841b86ca53fbd32c22f581f9b1969159e291e19171d1325de295a23c72ab52e4f271e231233ed23d02f9a28ca45bd4d5038ef297b40053dd4328b316538a12f58366532d81e58299049ce3643413536362828250535332f08303e3b17263b278436063d2933d73eda47093b4e30e430ab2998337e35fa384831522c3e32c13789360284132e252c002fcb369f342b2d8130383a753f3d24da30f62d3f32e9302330153781385a3647283436ac36df332b310735e8331d2cf32f0824332ea437052c3e370135832d5138c4488a2bf037b532d92b7a2fe232e832803812342d31d832e734ae3022310d4480,
  unpackLow 65536 48 13106 117 2 0x30c126e63cfc225c2b8e35da37202b1c2f36296f268434a22f0f2ded2e6e4a0f39b92fb621593a712ad230d935c62a432f44255e38dc3d5731564b7430d2420e2bde3a9430e630c32c49300f37da2e14802425c42bb9253a26e9253130b324733b0530bd34782bc933cc2fbc26f5389926fe2dc432fe36312ed23af624b9344230aa35b9359639e130f4276d362d392f36ed319d34d435f3274635282e50371842502fdc2f8c33192f0b33c82ed533432eac358e38a02fb032d22e6234ad4934,
  unpackLow 65536 48 13106 119 1 0x2dbf285c26a72e2e35172bdc2cc62f1024a133372e242aba33f236672dcd2c173bec35913aa72d4235eb27c130e12f143009330c38543a7c2e362c52305832f53a722f3e2da03111351435c82fd82d8b35ad304136e732ff32653792326e4b0c]
private def d0 : shiftOk pts D 0 = true := by decide +kernel
private def d1 : shiftOk pts D 1 = true := by decide +kernel
private def d2 : shiftOk pts D 2 = true := by decide +kernel
private def d3 : shiftOk pts D 3 = true := by decide +kernel
private def d4 : shiftOk pts D 4 = true := by decide +kernel
private def d5 : shiftOk pts D 5 = true := by decide +kernel
private def d6 : shiftOk pts D 6 = true := by decide +kernel
private def d7 : shiftOk pts D 7 = true := by decide +kernel
private def d8 : shiftOk pts D 8 = true := by decide +kernel
private def d9 : shiftOk pts D 9 = true := by decide +kernel
private def d10 : shiftOk pts D 10 = true := by decide +kernel
private def d11 : shiftOk pts D 11 = true := by decide +kernel
private def lOk : shapeOk pts 12288 48 L = true := by decide +kernel
private def s0 : sliceOk pts D 12288 13106 48 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 12288 13106 48 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 12288 13106 48 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013d5fd : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_of _ pts D _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) lOk s0 s1 s2 ψ hψ hmask
end Mask13D5FD

namespace Mask13DF7A
private def pts : List Nat := [1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20]
private def D : ShiftData := [
  (unpackInts 65536 25493 81 0x635a64b7000200000000000000000000000000000000639162e30002000000000000000000000000000000006387640b000200006755656b0002000000000000000000000000000064136414a9320003641c63b96310095b000400000000000000000000000063ca89ee00026412000163ac6393641b0003638a64bd000263af63d6530900030000000000000000649239310002633869b400026399637e684c0003638762c4000263a663dd635778d80004639463bf6d4e00030000000000006b75000163df00010000633063c1bbe40003632a68ab0002637563c5000200000000000067440001000000016383ccd5000200006041000163ad63ca000262e095670002000000008fa10001682200016764000163f300018712000164f6000162a90001000070b60001,
   unpackInts 65536 29603 81 0x73a973b573cc7106dda70005738f73987398d598000473ae73b073a773d90cb1000573a47024736772cf6e51e0c8000673e2739772ec0750000473ae73fad46b0003736673911af000030000000000006f26738d71f3648ee4b9000573d67d600002741b740374d5022b0004733f0d82000273cd724a00000003000000000000000000000000000073e4743d04bd0003746d74418268e18e00047e08000100d50001000000007393698e0002000073d0732671efd284000473e0737bd14800030000728d77a2fbb200037348d3a500020000000074307157e4860003000000007d76dd8800027347f32a000273e71693000274040bc500020000000000000000000000007195e34200020000e3a80001000000000000000000000000000000000687000100000000000000000000dcaa0001692200010000d597000102f60001e94300010000000000000000000000000000,
   unpackTri 131072 9 0 9 0xafc3a2652bf22b3d92dda57c7534672aff6b3c57e44a3a65fd7318db0bb2b10e4f0b4ebf9b84d91f27c5aae8fae074a6426e9770ea821f4d4d95f916fddaae651641cf2765bea3c76ce315f91196691b14af6abd873a879a0dcf16eb3dead91),
  (unpackInts 65536 4151 81 0x10431120138e000300000000000000000000000000000000000009ba00010000000000000000000000000000102c0e3a000210480f460002101b07f000020000000000000000000000001064162400020fde015c00020000000000000000000000000000045a00011069101103780003104b0f6200000003104b0dcb00021047100a1c3b00030000000000000000287d0001000010460a6b000210460cf7000210240d600002104210cb185a00030000000000000efa00010c3300010b080001105a07670002104a0e9500021005115600020d550001000000000e73000110b191b5000213c53a4100020fd30001000010310eec0002109c1e2e000200000000075500011ac700015e15000121ed00011de9000100000fab000114860001118d0001,
   unpackInts 65536 29133 81 0x71e572bc6530df0e000471cc72a07a07e271000471c1720b70fde011000471c372b67167022a0004000071c37219d92b0003000000000000000071c271c071886f7002010005000071fa70e9d623000371e87ac7e4020003729c7977e3970003000071a73aa2000200000000000071e47277710a05ba00046ad9ddcf000271d072eb02370003662fda0200023aac0001741e702801b800030000719c074d000200000000ea5f000171ce7237de770003710d043b000271000000000271f0d7bc0002000000000000000000000e3f0001000071f6dbf50002da28000100000000000000000000000072536fd501310003077c0001716ce0d1000200000000000000007100057c000200000000e7480001eef30001e77100010000000000000000000000000000000004dd00010000000000000000000000000cd200010000,
   unpackTri 131072 9 0 9 0xaf9f9cf52bcf662d534ae5773ce2a281773f3b57e44cd9ea3973b6e8d4c2b7b79a6b2cc39a764f5daab90aeeba5facb8328f593a119f43cc96d5f5923907f0e65c3a5def4481a205c86555f913bd4d62eb98ee977546f39b7f43112a3f8afc1),
  (unpackInts 32768 10147 100 0x4f449fb5547800300000000000000000000000000000000009dcd3b3323f00069ead6f400020000000000000000000000000000004efa9b1000100004f3ca6900010000000000000000000000000013aca7d000049d30000a7e9460400093aea6d100040000000000000000000000398c00029e9d3d2a7da3a3c00113d123fe00049e5d4ea8002507ea1295e68003000000000000000000090e8000a7ac49f400093dca75b00049e712ca13d400069c553d727e71d52001142ba69c00040000000000000009fbc000a9b000029b3400000024b8800053d8a80b679c000d3d427d0274c000d3c1279d327a000c000000000009b90000a7f92e1200093978af200049ff2b8f8002504a91dc001286c57240009382a883000400000000000529800045228001a90600053e4aa1900049ed141400024f8800053f780014cfeb6d8001269d0002000045e00014c6800051ca80012c2800057548001518a000400025d9000200014b50001,
   unpackInts 65536 33646 100 0x836f81748213f5c300048377838e0000000383d582d482ac81b8144e00058383837d83cbebc30004832882ff8364eff900048344d2d7000200000000000000000000836d830f843b870df0b80005836d839081590fe10004823982f6ed31000383b6839983048572f21c00058347821483c112ca0004837983c01dc20003838f8343f3bd0003840c82f4ebc60003000000000000842b828b8115f3380004846f8324179b0003820b830981991b800004835d833f83aef40e0004e3150001841019a30002ea5e0001000000000000000082978504f0920003833a21b20002845182981595000381b7f5240002e35a0001841ee68300020000000000000000000000000000827d127c00028256f332000282ecf6e700020000000000000000834e81ca1a8b0003000083e38538f0b2000383b414880002ee6400010e0400010000000000000000850aefd5000200000000ec2600011ad00001112f0001f3c900010000000000000000000000000000f8b000010000100e00010000000000000000000000000000000081a510720002f83c0001000000000000000000000000195c000100000000,
   unpackTri 131072 10 0 10 0x2beae57ceaf467bd0ceec15f7536a194e4cd1b15f89454fa2104fefe785aaf8b9ee54df2e94d555649ff3abf0b080f32428f204e8ee78c936c4568fccca299cd5518892b4c54a6e3d485e57e44a94650832bb3af724d352849d48a792212bf0e33c34959a67454c8652df244296d7512ca56f2afbb),
  (unpackInts 32768 16455 100 0x80950112027396a00080000000000000000000000000000000002024c04e83a8000e00a41040004000000000000000000000000000001017a05900028422ff900010000000000000000000000000000004048959a000a007beeb00040002042000100000000000000000000000000407f7f94000a01cc0865d28000e027c00a968c000e03b40017d00000c0000000000000000003c7e7ad6000a02d407a0004f9decd2800280a8000601f40a382de000df9b3e620004000000000000000f345f9a80028184ae7c0013edd0003021a093800280a0ff359118003808d0161fef3bc000090531f278002000000000000000bcce000607280015dd400060133fc27a1a000dfb2436645be000dead80017e0cd764001000000010334000bfe99a54000940480017fca3fd800140047d50000a04ebfc000052aa8000c01484e2000a0a780010001090c000b50c00020000000add10002feb4000c101000308dc000bd41000200020080001,
   unpackInts 65536 29858 100 0x747577f77b21e5c1000473f70163000274a3752bdb490003000000000000000000000000000000000000000074ec744f74eb7538e3e20005749b74bd75717568e3f60005749e74d4739de6550004749f745d72c808480004741ce1cb0002780d7a94e0170003000074a574a17591de8700040000743d74da74ec73a674ede4b90006749e748f74fce231000474f9741be45f0003744574d474efe3cf00047402751c7461e00e000474370aeb000274c2106e00020000747d74e174e96cebe18e0005000000007465732de30d000374e774c4deba000373ef74620583000374927516e185000374e9e963000220e800010bc500010000000000000000752974a978f0e43c00040000000074cee29000027337e2de00020000000100000000000000000000756b7ae0e32700030000738902280002e1e70001df4a00010000000000007851e2e500020000000075796dd2e274000374f6e0c80002752fdfce0002ea6300010000000000006bdde1e50002e308000100000000e3eb0001e57d000109f9000100000000000000000000000000000000e3c30001e6880001000000000000000000000000000000000000,
   unpackTri 131072 10 0 10 0x2bcae607aafc5955e5149d5f914c729e0cccfa55f8b47ff9b28cdc566e36afbb932b4d85e594b44ac9a87abede85f329cb9b414daaa6cc337a057dbc8d0e659f41059c8f4eb3e5b0f39a8572ed0c7e742b3e29842f4e81e59f73da89b14abf125d4b3eba8faa5da9a72593be9a0d64c66a6d58afc7),
  (unpackInts 32768 27832 64 0x6cd1df70000b67168380005b28367c735b000600000000000000000000006eea0003b2537790002d917bc8800100000000000000067e40002000365e6a160005b87765fbf670007b3fecdb8002000000000006dc80000000b5118001d93fa0c80016cbfd6d0000b661e88d000400000000000e2440004eb60001db6a000765cf3950005ab18000ed9c0002000000000270003c56c0008000cea200079800001000000036e70001,
   unpackInts 65536 31757 64 0x7c407c137b5f13ca00047c0478297f15ed8e00047c0f7c2d2503000300007bcd36d3000200007c0c7c117c260b4400040000795f7c92eeca00037b7b112000027c4c7cfd184a00033f8f0001000000000000000000007bf97c8b1739000300007d53000c00027cf5eb0600020000000000000000000000007c3c24f400020ad200017b0309ff0002000000007bc0000000027c117b21fccf00030000e4f3000122f800010781000100000000000000000000000015270001000000000000000000000000000000007b03ea6a000200000000000000000000eaa7000100000000,
   unpackTri 131072 8 0 8 0x57e44c7b55f91497b95f02bcd65f114256a946abed2e6f3555887d6b98d9564f3d6fd2e8c3e8ee73d47ad57e465ca30883371698045bc7e9a6aafc89ef0751e7a9812dd993304e0ae71a8afc3),
  (unpackInts 65536 36252 81 0x8da68d9d8df388af0004000000000000000000000000000000008da58d958f0c783700048da18d9d8d629641000400000000000000000000000000008dd68dda9cbb00038d9b8bba93c600038da58c26904a00030000000000000000000000008dad8dfba1fb00038d4f8ddc8a4100038d738de98d8800030000000000000000000000008d818d6500028ddf8b4600028d1d8d729842000300008e048d68000200000000000000000000000000008dce8c29000000038c08934638dd0003000000000000000088c89f4f000287289a2700028e1889a100028e70920a00028e188e2a8a30000300008f9c88be00020000000091870001768a0001701100018de18cfc00028d5d9f2c000200008c90b19800028d60000100008c750001978500018ecb00018f3e00010000f7190001c57600018f1900010000,
   unpackInts 65536 29208 81 0x72147140732c72747245710802ec000771fa73b0733b798403bd0005723071be730b03e000040000000000000000000000000000726470f6722868777d230555000671ff745f749a046d000471d672840424000372277192704bd98e000471e6746d739e76d6043f00050000000000000000000071e6725c71c701cf000473b573cb04a30003730f724672dbde3c00046feb71a66dce868704bb0005732571b35102015c00047115045d0002000000000000000072b957107b23036000040000724c7157dbcb000371e17170e1f600037156623b016000037161dd79000200000000000000000000000072a2e45d00028132704a0000000309aa0001000000000000000000006ff76ec60379000372711ad2000200007dd104720002000000000000716d079800020000000067a801d60002041400010550000105cd00010000000000000000000000000e800001db230001df4400010000000000000000000000000000,
   unpackTri 131072 9 0 9 0xaf77984f2bb4a6a5b3a0957d4ccfae74ff335c57e45049673d939dc96b7abf1692514bb19f8535022f0baafc89a644dd726b994576a1b2cdfa95ed53d159be946376691529a6b9a0c85d15f8d477f9d76cea5a5db32b2aa326c4792ab82afc8),
  (unpackInts 32768 15407 81 0xf201e1435e20006000000000000000000000000000000f091e16bfe94ec60011e173c25779f0b58002000000000000000000000000001e30bd70b400000de37bc3187d6000de563db26f32000c000000000000000000000078f4fe3c0013aaf6df600080003be28eb000080000000000000000003c05866c0009f5437120004f1614bd80020000f0e60b62ffb00060000000000000000001bbf00010000f1b1df570d600060001dff38040004000000000007a120005e01b7a50004ef434a380020000e215d8d800292ae00000013c7677de0008000000079d40005473000159780005bb580017b773df0001000074cae93000140b300020001f740001aa880005e4200017dea0005e268001eff00005e85800175960005e6c8001,
   unpackInts 65536 30610 81 0x7793773e77a877507a70e6530006777a77fe78956cc3e62f0005000000000000000000000000000000007783772a77c38700e39a000577df772c110b0003788278036455e42a00047772779877fde608000477a17803e10400030000000000000000000077d1d9f900027742756a9271e47b00047789779f7888e6520004777676ec12680003776f6db4e4ff000377add900000200000000000000000000773d0000000277707c7beb6e0003000077a07773e9c900036ff4e41e00020000000000000000778d77b5de740003000079e772d0e7250003774808870002e560000100000000000000000000d51a000102de00011161000177c5dfff000200000000000077a3e669000200000000749ee10c00027d62ef2a0002e4b10001e6cf00010000000000000000000000000000e3530001e27b000100000000000000000000dbb200010000,
   unpackTri 131072 9 0 9 0xaf4498f4abcd2566b3b8857bcf526a9ba358ce5717cf23271452f23ea602b60e74d738489bdebe9069a86af8da493d18a66f6d289f9ba6cd0bd5f8f3c5398cccdcafa8eb303a9335d18915f0740089d3256cf25b5736e990a8c74eea8ccafc5),
  (unpackInts 65536 31479 49 0x7ba06cf300020000000000000000000000007afb7ac3403d00037b14800c0002000000000000000000007af38a3400027b023cc7000200000000000000000000417500010000000000000000000000007ad27a8800027b2c71d000027c012ec400027a76138800020000000000000000000000010000aa45000100000000000073fe0001000018fc00018b51000100008d1c00010000,
   unpackInts 32768 30962 49 0x1e397c75f59b3c120013c70f897f610573c00200000000000000000000001e3bbc7933080007e2abd4e12f60007e3dbc7730ff00060000000000000000003c73f6c90620000fcae75810005e5607ae0002000065300008000000000000000000e70a0007dd788a50004000000000000001e4747360002ef02000000105a000020000000000000000000000169d000208440008000000000000000000,
   unpackTri 131072 7 0 7 0x56a04faad5ee553ebb2572bf226aa14f959168abf226671916ac520d2f2d5f912a86899a518337035438157e4561723fb759dce879465f3a110afc8),
  (unpackInts 4096 1561 100 0x57d66a6a400300000000000000000000000000064686254c0036186566704c700400000000000000000000000061b657912a910046165d488300353a48042c0030000000000000000000006a061162a0035925b048b00363064a94b0035705f03b200300000000000000000050933e0026255fa7530035a47dd00261d6130a20035ec9220020000000000000005ed5c20026074b00026624c70026881360023a13b52b100369d6430020000000000005ed63a00200000061a71b00200000088a9930020000000008fa001533441002518001aa70015b62a00026c76b40026b010e0020000000006bf00139f0015eb14d002ba10015619db0020000011550016be3e70023bd0010006a30012f900157a0014c400121b00132f00100046100144c00156b001,
   unpackInts 65536 32668 100 0x7f9e7e1f8094816bee1600057fbc7f707ec8f14100047f9e7f8f807e806a8155820711160007000000000000000000000000000000007f997fb4803ff12500047f998075809682a9ee0f00057f9b7f7deb0400037fe37ff8802c7e727fc7113100068000156b00020000000000000000000000007f9a7f3d80e6f124000480d080d67f7d7fdf114700057fcd7fde82f50dcb00047f557e43f76f000300000000000000000000000000007f097e3feb3100037ddc7f6c7fa6ee1d00047fa68316000000037f10d9370002805280fa7d8c112000047f34eaea0002804c7f3e140600030000000000000000000000007f59f0f300027f587fd5eb0c00038199839df40500037c3f8068111b0003000000000000800e812beb56000300007f837ead0b8300037fc8e57300028124ee110002eaee0001e54c00010000000000007e1a16530002000000008029f8140002f302000181771ff7000207b100010cb9000182fe147100020000000000000000000012d100010000ee1e000180cc11210002f15700010000000000000000000000007fe6eaeb0002eb10000114510001110a00010000000000000000f15a000100000000,
   unpackTri 131072 10 0 10 0x2bf1270b6afbf97864bea55f5f38409c354be655f634074a0884e3668060afa89c254e28e5d8938179feeabf16a0c944688e79410928dab283657c5c724a577b4194b6d9cc0a69ff31aa457e44e1b270d12ee29c025033a701f2a009e972bece81e741449c1f5055a4da94135afce4bc76829cafc6),
  (unpackInts 131072 27146 49 0x1a960cf8c000200000000000000000000000000d4286a0f5eaa8000cd5ba698548868000c00000000000000000000069ff33ce00008d41c43c400011a928d78e000200000000000000000000000004000000000000000000000000000001a018000200001a878000400000000000000000d7260001352eb3eb400046b98805900008c6420001000000000cd1e000100002f938000200006c180000400000000,
   unpackInts 65536 19544 49 0x4c544c6f4c08c5f100044cac4d1199a3000300004c4f4c1e4a39b5e7000400000000000000004af649c3abb700034cc6af9300024c7c060c0002000000000000000000004c4d4c04b4aa000300004c35517500024c234a1f000200000000000000000000000052200001000000004b6dc23c0002000000004879000100004826bfc100028c2200010000000000000000bc66000100000001a9df000100000000000000000000,
   unpackTri 131072 7 0 7 0x57db2fab5388f8830a6bb2bef289a356b5a4b9abf228c21956f916bec3415f912a08d051540b9645dd3f257e4627f6c99179caea294e5ca680eafc8),
  (unpackInts 32768 4204 81 0x10321e644e24001800000000000000000000000000000106a1d9c2dac001906f20de3fa88188004000000000000000000000000000ff0235200088430dd700043ef07fe80020000000000000000000000084210223498000c83c103d1900000c83490890d22000c8329076210633d0002000000000000000000020cc8da0001000020c44484000000320444ab800110142006000800000000000000081e0d6700044010613800220b6496c0010fc02e9a00080000ebc193a00080000000000020d40009321000241b480d80021c9e0004000122b3288000859c0001000000008c380011ea400040000fbf0002ab78000916d000241844c000020000000000000003078000487f80011bcc00040000000827800046938001,
   unpackInts 65536 29828 81 0x74a0745874777629e2fc000573af745700000003748674c47501720474a0e2fb0006000000000000000000000000000074837470db3b00037492747075f6e3040004748b748a0295000374d174d572907300e307000500000000000000000000000073ee74f675e0dfab0004747e756302fc0003757705fa000200000000000000000000000000007470748ce5e8000374f57a0ce2c80003744175547180e2ca00047507749ce0a6000377b6034600027496dfe40002000000000000000074c2e6e9000274ac08c00002748bd86c000274d6e02c00027306770de2c9000300000000000000000000791ee2ec00020ea000010000e2f20001728ce2f90002e1b200010000000000000000e7e800010000e322000109530001e63d000100000000000000000000740be3f50002e8680001000009010001000000000000e1da000100000000,
   unpackTri 131072 9 0 9 0xafa19c132bf124de34d9e57e2cdcd67075408057cfcf2365d312c4a980c2bf1a71bb381b9c24ce06e5a7eaf8d9be44e1b2785738e7a00ccdd9d5ed7381ca0d4cbcd67e234c05a7ecca6c55f9128d6ea605000260f14051ea604eeee2e8cafa4),
  (unpackInts 65536 20021 64 0x4e794f88000200000000000000000000000000004e234def864400034e384e31453c000300000000000000000000000000004e524e4d00020000000000000000000000004e38509900024df64f9500024e114cd4bce40003000000000000000000004da1000100004e6f4dd000000003000000000000000000004d42735c00024d9216fc00024e2f4fe7000200004e474af300024cc55ffa000200000000286b0001511b00014e6848b200025168000150e700014dcc2b7600025ec900010000521b00014d3c00010000a7b0000111bd00014f70000100000000,
   unpackInts 131072 35162 64 0x11298893f448c3e2ac0008894d44baa2a1c36fa000444b7225e1145eedd9000200000000000000000000000000895244763a4880006895674e000009124087b97a868000d12b689eb4427863dc00080000000000000000000000000000011038dc3e000100000000000000000000000000896744fb40ddc0006898645b4871a80006891e44c63d45c0006000044c6bbe9000040000000000000000089f47ef68000911301fa800010000113d0896612cd8000c00000000000000000000089d6798a800084fca00017b7e0000514401f8000013a678000200000000000000000f0660000b86b00002f5a80000800000002000000000000000000000,
   unpackTri 131072 8 0 8 0x57dfc37a15d7d3a3cafa8abf22a6c75dc69bf2abf229da1403fc339457815f9143b386015f2fa799526a855daca2728a6b5dbda004d16966c62ac40b85a4fa5dc68b6e41d2f856ca299a8afc8)]
private def L : List (List (Nat × List Nat)) := [
  unpackLow 32768 40 5387 0 15 0x727a345885f933812c428545d08dc01bc244c48110d5e32b23d808e1b3fd2f62561474d90ce1f48cb387e710221ed23fb47a213482386cbcc99e100724aec2947358e7b207e40e88e5150a2240470d8031292619239806f20ede1fe446ac95612b9249e4711fe00df61c1a3bcc8000f1523bc4c18a6b91662386fb5c8060d4919ca45007fb8e5c28664edc8e24154202646f479a8f1e25ce49148ac11c4812e4b8077911732532549486e91c2816c486c83491a61fa84bcc8e1c20522c041b0b638f2f2387030c89290871ecc471207298321d2a47157f338872386fdfc8e1a83e,
  unpackLow 32768 40 5387 15 14 0x8b0c7ad16fa19a255dc99a10131fec48d093ca0d61dc64f6088591922e324ddc94012c62e3c50c0a7f36cd220e46089e913ec1eae5cc52f3943c2d92713c89a8e7811f43eb47fc13de26d448fcbe694211fcc4d74d31933169f842d88b30e4023b64af46f60fd4276e3a2534d950031184e54bc9a77d22ba283c56d8ea9119a40582328ebf1e984e0c6ff0bde1a8041ec7858fcc245a3f94bde9044269c90b49aa88e3303e3d04c861760346e2e189a197e72a928e409a390da65fe36cc72b1058230a43b885811302a904c0c858a93027585ad0608973024d05174b4711b22b8c573c9578d9a41904fd99ac15f123b0393082f926123fe46c88f812b548a85668c49973a38d63508c9894b131a25824e4494082fc649409b895e76c5c4f607058f311fc444b491e0d9250083a78a709a3a310839d48f114c92db66838b2197da6c7e370c6708fd021d0446c79c12932f3c402c968b3022d463ad48b28d5a12ee40c413a8e9f183c430c8c512261d9637a070c0f6b1f70481ca4591e027c499604d51a3129844a7083fb1c11d2452eca0c0b5d1534389093f9046253a605c8cd18f222d23d2177c159a25563bc48341289210a68fcb5d906125de4b4091093ab2a8cdb18a1492e21e905e6560b9176260a417c90d13d82974475c8f418af2a0a5995a90913e1f6449f072392b02e3ea87469d8a8324ac6c5c9f5122b2b104e50bae15532626d6688e88eb62ca648c8c783d0a1e4a37449bc117029cc450494b90e524623cf8b81950c25f44cb08e9164f48b857648b694d8274e50cc9bb961c29125244b7a93d728dc55b8a2e9f68,
  unpackLow 32768 40 5387 29 13 0x193a1ffe4b70848967b26184724b5f944c3314455493a0cb233cc36e090d126b22b63a706b01525236e6b0488318322d7247f885f909428c259e0ab915e2274c4fe0b8d38381e5a49a878d0f982bb04ffd05b172c29f046c85f613281e6c39f4da6973830d0622893716dd0d7a94309ae0efd223019804398cbf0b6443a070c143c184435c06aa8ed61b6648587df159b2a0c4480afc955b1b665b2c93f15071f9c636093018f1341441cc94c8fa0204a4ecca6316e334544394b4e973f33083d909ae18032a3262289f495f870a632f07e0925d1c4e3a187af0f0d2c0e44d48f2212f23263dd8b161a062fd644e076c95a4229c6cd0b8395401a6e6444add9b2e28744148e190ea9243a49f4aab94d83664539cb4a922023404dd5c72119d20cc4d489479a1e19344bc4c7994d22a8a45cc7300b792a4e35ccad4935c262246c4b1613b721ce5b38d90933b1b3a4fd8c2318cb249e5944b67a916229e5410ca3b5a225b04090732132229544a8090411ab33a841788308ee234a84d3874392e829ec50089849933220a4684c5891363b8c5e18cf50c9b2536616ca759aef31c66901a948d691e2e42f88d8116522204f84b578ff21c8c8844846916a24ee6b7475d957337086ec5013921639f26054b132af237425284635158a13804f2016291871e9053948360eb21baa2ef47118c871e5644b886a11f32abc84d0a1116b6257a6c30b1c90ca42b64910ca8215b32925ddc3bb97a812f05118b6e9074311847d4ba00eac3b6652418a791b01d9a4b94830133c233e4ba48b0923948465b4c8169573240e3a24a230e9f2c8841c0bf819c7290c485913292d32d5041b898912fb28de5fd89be91912756509471514ae27f0d44c696903e23f257413300d632e983b846700dfa35383fe06a99b2a1f8c56486fa94d118307680a1b13bc31f85a407cc149b2ab656c0c3a115e2ad04ce8a12b289256a3f28987a35420864514a99198b2f7857a8b8f0f4f1eb84da8cbc95ab33a687e862f0d3423d06578ad793f82a904948bad965c28e6de4496714f52a6a4948db321a63128393ca6e13d2307c69e8a6b96ce291683687e6141121c446b06d4306f158e59848698b3815483e48893954127b03cf07d817da1f5848b90f8967b2d904b98a3a0de32a5a5078ac2114028a4524ca14945439de58ac9eb11b92c6e53f89ea162e2a8e591cb39137327604dc0a819ac4,
  unpackLow 32768 40 5387 42 12 0x365c4851037976c2f4c53489400f9f224e4664ba214762e186f8cb9d93ff24d26458a0b907d28c65c8ca6c15ba26fe57acf5aa0f3310e3f2091433a11d8e3bec6f594c3262251f08c7998e263c4dc4ac3166933664ceca89134222b2531896c1a3731d275dc7c99ed921b052857081773231c36006d60ce124b204245a38e6a1a6240f87b70f91219a37247ac8e65254a49408db96b11f9646e4bcb8e9d24125284c1e971a310a53b085798c12b784d64a5118c22a703b1c7ce97a62230546cd1610e12da6638cbb8143449d647d9bb88e5720922fb069411b51e9640808e790c3223a6898f4c1d212e7461f4c2b11503c1843d8a2713661a805cf874b93da1cd25c30b8f93ee212641d4c5c95932eb25e189f7a7182c045570944b26921f0492c8398df222404240abb8f8422fa43f0bd70d1530585348b2220b3172a387cae18d4223e87f547cc90ff235e5f8084a905b1e38368cebd917d311c64b0cff0b791ff24d788b0945b23e256dc99c966963cc49008f28e1031ec3ce0b7092752a0466dca3f90252fa46004a8f1c5a2ab85548a3e12ec2a6843bc97797872a38630905e909b105e44f4b2d1768284a6570a7095ea30743ed9b6f10cd260c4ccca22199a277c5cd89431c6431f8504cd340faf230c4d04b5412a529546158d2c94803d682b5882d15f61b9e68d065e8e922090ba8c38c1313228630444e00eb326ae37d4b2912471f0e6ab07320ebd2d526d7893c18ce30c06890bbc13762bce43fc94295392ff03bfcbe29b572bca4530bea14ec4f4a39e4a46121e30d6594cb0f18002cce4a489fa91d9221472a89fc374921dc4a448f48ecf1c2e5eac7bf9318213868305cb0ec22cce3ba48bf953f3064238073b92aa379a691c59f90ec2ac45c00bc23085225a3440aeb8dd42104354887a11791a8c429ca2b130a1efa549c8f9928924603798845a009227862788a41d1d29f65ffcb1498aa2b6a45b8c7f91631bf25110c230ed627224fe0a08137121365128c14150b23ec4eb8caa938e2c8a4b3085f18b22878a6c1a0092f229e06714b4d123d24d85e6c98896842fa2485ca8d92ee242a4994bc9944c2ca6646047e14873a5e54e8c1eb21d228c23107510ae82124368c74c92071c4238389af8e9421ce4bf48d892642e0e4ddc88b133e266644e0a4795f331505bb8df312802e1e4fecadd10493862508c9f6951b26de4280ab2934e3b14498490e97962d5e531c9bf14dd29905750a9f94c2292649c8bad9aed,
  unpackLow 32768 40 5387 54 11 0x31104b40a50960e29766358b5b126819ea531880b90da304a5ee8c311ac4281e52a081097572f1231e4bbf92bb2c34616ca3191a541145915a9b0f751c8c41608e00f4318043e30ae5939d295e45a8e751185283877a8c3716fc253258688ac959f3a4250a8da41c2e279054647771b1f21264b30b079201251452fcbe418004596441994e8e3b1ea64a247fa916f2bac602870c949128d444fcc2313422fe645047510e2d2d2c3eb0b1497d727524a18bd017a622f64ed0caf8aeb286a3eb4a68189b304a6650a2622bf34944d708e8385e201a46d88990f11220c55048f213cc2a706f18b0390eb251e5d18eb81375221a50d0b499994342845d0a338f3f2c0047c0b9d925c337843f894b14e424c84f48d3016972fc8495ca6515317572499c7bb121327c65b0c92a1081311e48dcc8518fb27d23e78ba91166269665887ef13d81dea682462c94a3320240c0c33119f270e96ccabe17122816535ccc415f2257e5934bd9934d24eecfa098a119e1d7e43c49f790593d7a79d479917342fa2445caed940833f07034bd611fc2e4e377097898c722025bc0cb220121ee44b487dc96991cb2ca1898d110b21ae35087ce0ebf20fc4574a071398221267ec8d4944224f45fc06d50fd52d6c526cb9899fc22f24adc9f50d6c21d85614a7d9ab127ba3ef8ad9142e35f053446ea96b026da3f98ae5a18f1ea45740b0a14cd21764d6c99135221aac592491b95f91ac84fb0840985b2f0c4a248c39a6918c84eb09f30b291fa455d4639096a30e619348b70d7c26404fa4afd8f81265e5c5cc1a8e49286e4dc8ab9148024d8452895b14fb638451d47c3912222e640a8acd9e8422724a9897a9e041e0e66e8bd29b6e28b44f90c3015c92eb864e48d6149b2b684f4c98c1430267c4a44afb94e829444600af796fb2b885880ac394942c2295e5ae612a919c024843f51bc132e25ca47649bd8270873f893419dc36c642986f715f130da8a1c571101e216c4ba8b1e92c827e6439498491f52e6c48a08341677297e564c9c214c023807e1180790bf2b6e64dca69117d20d45cf8af4936a29845f0ca20177423485120ae012a8306c5f8c9f295fd27264054b42113d3f784fbca0618ce293648848f9923e25de5cb0ad193ec2d5a483cab81ace,
  unpackLow 32768 40 5387 65 10 0x20ba57c4c5c164f33601844aa4132428de5ca4a3f96e21d302eacc6b17ea274464286f618972c0073648cc0eed30be45f4a7414c93c30cb245e7919f26aa38b4836103d2aca52148938ec425606f80c979adf2d1e76c101212d73b80358869818002330693c6d3136327fa6768bc7111f29e839108b2178e33d65f40dd41b4030f44a08ac3915e6e10400476a926023f64594ad613d228fa60d4b348ee53b5264489d71b9d2f7267ccd869bb51c44429cd4e12521d2c742ca731593340c5ec894e94cf278e576ca9e952e2d52df6c7b4120220924af87b110e82a2665b87e492fc1e445e10d3e9c632d7654a883890f11d545938b2c1a9f303e71789c49e2828fe3cb57629bac120c3b2080a0baf2c18046861b0b681bf84c608a60ed121ca43448a992fc21924aa483594bf369c4244692124b32703eb4ce513d32a6e4ff0d35988b2fa64e60b1c1ed82e345d6cb632423278a5a78c4c96661bbcc21c51e9cda199e2fb86198c7f29043c149eb90c029f04264adf160f2de84730a59158926e25b78c1616dc1fb65a086f383ab3006651c3ad0f5821ea14908a28ebc2b723838c8d91da2c06666cbe712d414d067289c1134c27bc56c099392025a6834c4b1f909f2f624ed088b94842b0049a4d8917fe236c4ca0a8913ca2a106b64c0893da2d7c585cc5c12be297e9414c8b94e924ce5448afa152834e05030aad8f4925a0ef2882c0f621cb23890a6315c728185b70d44904a277e38f888714c03d3460889e012a229785d40c5c9b7a1e804ebcc1814c42b965a4c8eb158224fc56e188b9226271c4354b1093ef27c647859281294216a4a14b27965f30a0658c9720e770a406e50b768f5b32b8644c698154f2614379cd3a95aa329e456065795c72cca58fcce0b0251f4c2860739090125ba3abc63d184b1e463f4c8b58f3d228643708e30fa42fde6a28a1614e12bb4585084091ae29c0474cd5993a532cc4d70b4f8d602fa8614c8cf170223ba6a8ca2712ac33864ce0b8f14b623824764ac394da2b3a4e209e5955130685fec96f97c8,
  unpackLow 32768 40 5387 75 9 0x24e06a10a0515f8327259aca7c18b7287a642c90d94742d0456789cc9543308444d0bd70f7029cc4dbc7f398412894537caf015a7221859b8b901641756e3ce883612c61f844fd8879185d29565b9cb9c90a73ac235a4883124425464d44ae48bc020e84d34ee011b91fa069bc77e946a2c7e664081d118037304d609d6946536b8d2ec65f8c9f2294404c99d10ac245c7ae896a91c72c2265e0b36988c376a596ca1e9317348244cc9ce17783c0c6690a4997ed20ac51d57041a831fa244fc7ff09861532000089891f422d041487e70d6c1fa43e3c7608f782bac4a6c90916ac263a4b7889b90ca25ce4da4a939b812a744b40a238c3c305e82d4bbe160b1f88468860d197a282a4814b6512a626d652489cf1471456e4431a520fd6235e3ce88ad0fac1cac48ec92695c1362e5b3c9c118f92be44d84ff4180c361042c4a5910c833d44598bd4966c27e64d4caee8e9143ec4d5040f933e2cf652a4bd1167031c44c2095e93be23c25468b04b4ba22504348b2413a02b125e14abf99ef29b2462cd4a1246216667f89ef1a971e0e6484ad397b92cd6520c9e00913232894aca40133f1d16543cb0f932230e44df4a6a929b2936d1848071075270848d091d99d22e5a69389719b13285e50e873f13423cda7114a8b189f2d805574860926a217633f4a17163530fa62bcfa50fe427285164f6117802a9a5ff09bb13f2295a4cddbf191ef271c5028a4e8e4c2d8e4b98baa148320784b54ae112012a9a49d0bd194a62d28859493b192f32f86120b0d97d4216a5ff89cd128d263cccfc65c11301a6434cc589102c221c3cbc92d129218ac62ec9348ce62c723a1891b935d292c62a8b6f13c32f344b44c161aac23204d58a2e934e265a53b0a4e941b27f054dcb92927341d450349f015a02bf04abc97c13a22a9c4da4a1b933829b44724ad79ac8,
  unpackLow 32768 40 5387 84 8 0x2a3c5b78e931278309867a0b7a10de2b5a47e88c5150a23945e089a60f632a025600d7c12da1f36442caa2181c253e5fb0a962b3434c44da0a4cb63f1eb23fcc7d0116e23a4520494a9601280c48d8ad91047307a5e009a417bd34da68ecbcb14de2ba658648be922e25de4cacd8c146d2a824fbcc19159f1cb85354bfa95a833fa5904b7b96382be45345f0b920926a256bc9f197e535c664808a598c92e925290b6998c638024b1084418f0365e602ca2c98682f0a4ee4a6a21ae1a706ee4cf392552db2d19c7488ff119703d9c53a102b22b63cd499a93ac22b64624a16953c33743d2ca681c182922411095e16502ede42bce2794bc35644fbc85e9598270057148e41709529050e49540ee01ea648249cb1aea29ee420c961180825a05aa495bb3671ea83d2876c9708329e3f14c0e1a5e25fc5e40b3b1a8b3daa5a64a5390612ef64d08c2707f7279c45e847d972b31264ad0bbcb182221a22947200feb21e83aec8140f6e21cc4bc88cb8ecd244e5a405fa145c237c4d8492998351b823ee051a99af28607cbc9ba977234f45068c45134f2b9a58289068ff523ec448890c137d2224441c8dd1af92c105098a3c14192e8c561c93097ca2b328865abf9808159a5610d0f92ad219a5f1c88b905640fe345c9b9147b23243a28a4e1311202847e44dd10e22b345c54e2caf8022482ba8693132c17dc36e87fc8f1023ec480890991e6247e5a9891e91832fe0515c8b815962ce050a8e1e8e0821044d28bcc188224ca5660adb94e222d26984893133b26be48a0ab8143e368a4c44ab294ba2e8048908d612c928a04c74b2c945b2eca5298b179aec,
  unpackLow 32768 40 5387 92 7 0x2586545ca718c821f5257d4a7796cb25da5b5cbb91808369256e496395d831ee4bd8dc8134636103804ab3187427766524f7a9238342652109fc958972c047007dd14e3237e5ddc7ae193a370c70a49ea9e882c2c4808845923226d669a4d3a1369279256f0a961b68304c4fc8b861a6517d453aca1c1865201ac86c5d191a125e6350c6e310742730401497315ff27d2751878598f0329a36b08c816ab3bd24924af6173620724bb07e090fc29543c44a7b10f021cc4b04c35180b31a0545c6d71a922bda48908411a4b35744f909de92ee278e56c4baf3b21203a36e0aeb10d82cc23358aa8109e265c3e9071d185a230a576c77b8f5d1efe62704ad0c4e1dc634a47ef0b4a29a23a48c8d0ec7219e5cd0b5d10b1189e5bc0bef13de24944f7492594106a783e0c88513651e2a3b84c1d18ca2186650caa19a0120446720a6719d3268e5a00aac101727465ad8aac15fc367c48e0a2c142e1d7454a89de132723a04e44a7c96f22a98544c90214b228f49a65b70949425be5014c3793e71e4288c092198283a485be0a2611ec27944618f2c986c2b1a51307a9122831526584c7db1e0288020448860dba25b6324464c1000217643f47f7105b29ae54047180ee92d745a28c9d940b20384a08c231453236c5d589d9986a28763f20ca5976d2b026374a56914e1e4447609da925e394849d09991973244a49dc981940c2b1654ccbcb94172be44604b3d17df,
  unpackLow 32768 40 5387 99 6 0x1bae6de8c9f17d32fac41e4b209f792c643380bdc11c625b04a1cdcf94721d107e3c8b3997c2a66697893313b22cc25924b2791cb3534d4147ad912b257446bc90492412c625b148e19524211a3b0cc1415ee32305244c7914de2bc865048d0106e27c83cb091898962a084facb0898263c605b54a6c14972a985418a661490281e534095b16722802509094a39581c8a2e1caae17a82ece3be886f0fed300c58989c195ad17a24518955901d2a9e6ad08a990a2271a46286f28d5e2e1837f4a2f92ac27bc648cb54918424ec513c98314c6293e5680ac3953d704446849090e9e3b0e52e0ce10d943d6a3460a8d19a124ea591479a1d3626925d247b617f52c124f18c8d8ae81de2a67898d9b4433624e74a1a98ab2b4a527cc3711122972c31499c9427250c60108b2174221564d1867113752b843310965175a357e5be081b9b89278e447caea9110310a622099d92ab2ba236ecde713c422de458497a144f31524694a4393be26cc605c81a96882b7ea94d8f190a9252258b890192502b3a5094c15934921064e1ce4b977825584a8cb9c91ae255c4774912994228764e00a9c14303c844aacb1c97a621c6474499e14e42700558ca6e930427244f40ad31aa0,
  unpackLow 32768 40 5387 105 5 0x241e6e54a8213b1242a72f0ba191a3251a4cfcae3919c358869b8ac79e651a9a48745a1199729224ed09ba91d728de5728b91943140ba46319d38fae1e94426c7a790e224285608a4a151135dc5c249f8127537b25470857166e193a72309251a6b1c5a702c96b94f8267e5474a8d8f272d4a8f8c974169f1e7c4f0494d9569241e52ecc6b96432c04d0ec99b10b41bfa3fd4a3f9a201efa5f8c9aa9188279a59f0a5c12f7362261a89f4172f2e8a6574abe93ae33ea4ddcaab98bc2a3e636cbab90ba1c64471cd58136b34d45314a2e97342b3048fdeb0929f2cb474488b497a93a046074a49175223746e788b09326387074ec955959f3e025658cb593322b9a45eccc69f6723526520b7694f728dcd820708944d27ba38085fa8e06257e449c8b893972692444cace11202be252c0a56911c288462ecb5395702816570097493fe25b836bc95e92da2d286914a6f15e92a2857289a1908940d04b28aea958822e84a2ca01141e247a4e38aa3918123d453a4a3b18f6,
  unpackLow 32768 40 5387 110 4 0x34ce652895891ca37d040c8cb31fa53aba4b34a3a136028384c14e0e1ccb3d984254a10146e3da429dc878917d2a064b4ca5896e424de480c95194e021e65b3ca32b51b1f7843f897a902124fc43cc8c420771a94619c9a1a3c7172e524c94915562a665128cde92a128e877b4b5891eb2cfe62f0b74957b288052a4cb11125256e5090a71179d281c48dcb2416762c529ddd9d792eb18cc5378e2296cb27766ae8a451014375a4cb4a970e9027fa3d5cc3e9cf7374456785758fa4385066fcd51aff52606222c81090451b4a2f147ff0dee1ef43c98a4a8f912adc4ad89d1125d2a963c5892710d627845cd0bf70fed2c40476c997132922aa4eb8b2193ce30a05580b1996c0267e481c99594982c7655acb3f15102f4651bc9069568294e5810a81149f290054b4b7a2239,
  unpackLow 32768 40 5387 114 3 0x2ef244ccb7f14c728543c08d0012e01fd06568b5c891033424f3046e957028be5850bc814702fca3910c0f979c2d6a5cccaea901a0efa6180d22987527f26830a7d94116d164f8896f908129ba7d6cbb61234225c5edcb2e17a9395840ccd308aa01e784340dd293402c6a501441b0f5e32dc424d2e4a62826a2272c4c7870b26f2300068592a5220e4c1c8ea90cb1c984cc48a790a72a6a512cc1f188d2236544899190ca1bf84090de197c81fdc50389cf10302afa52f8a4197f827865600ba1144d2c7e53b4cab156c271e51aca7d92c128325124a1d95cf28a853d4ab31e0e,
  unpackLow 32768 40 5387 117 2 0x39b24e58725124021d047b0835139d2bf658dc89d1b7322fa7bb09f2103d2f7c5828c9499742a2c8a64bba92ac26384d34a1110d52d305d80bf116c32abcd7d476712fa1f145ffc82494ca248e6494a37910b18fa4df8c7213b7267052e8b5899af2424365cb1896fb2cf256d09d097d42968538884a931b37f05608a55973723b85200a2996672672587cb8412b82d464650af017c5,
  unpackLow 32768 40 5387 119 1 0x2db8524c9599364260065708fd94882c464cf4d2812c22ab23bc8bfe13bf2f1a5408b1716782dee5df4a3691403d444e08aac1a1925084c8ca099291292855b8b2c11af2b22432cc011a49]
private def d0 : shiftOk pts D 0 = true := by decide +kernel
private def d1 : shiftOk pts D 1 = true := by decide +kernel
private def d2 : shiftOk pts D 2 = true := by decide +kernel
private def d3 : shiftOk pts D 3 = true := by decide +kernel
private def d4 : shiftOk pts D 4 = true := by decide +kernel
private def d5 : shiftOk pts D 5 = true := by decide +kernel
private def d6 : shiftOk pts D 6 = true := by decide +kernel
private def d7 : shiftOk pts D 7 = true := by decide +kernel
private def d8 : shiftOk pts D 8 = true := by decide +kernel
private def d9 : shiftOk pts D 9 = true := by decide +kernel
private def d10 : shiftOk pts D 10 = true := by decide +kernel
private def d11 : shiftOk pts D 11 = true := by decide +kernel
private def lOk : shapeOk pts 5120 40 L = true := by decide +kernel
private def s0 : sliceOk pts D 5120 5387 40 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 5120 5387 40 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 5120 5387 40 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013df7a : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_of _ pts D _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) lOk s0 s1 s2 ψ hψ hmask
end Mask13DF7A

namespace Mask13EEF9
private def pts : List Nat := [0, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 20]
private def D : ShiftData := [
  (unpackInts 65536 26134 100 0x66105eff0002000000000000000000000000000000000000000067575eff00020000000000000000000000000000000065fc654b000266a6597c00026f0e67ec000200000000000000000000000000005b4e0001660e6810000266e2771d0002662f66695ba6000300000000000000000000000066416ea0000265320001666c5fef000265fa0001660f661d7196000300000000000000000000682e98e7000257650001668a6393367200030000660c65d464e065b05032000565e766555d3d000300000000000000007bba0001673030c3000266cd64743fc6000365506466657c4ffb000400006624676800026524634a5d7b00030000000000003280000193fc0001647e664f44690003659939330002656640b90002665a6e210002663d5b7800026c5900010000000014d0000165a8028e0002674d3f1f000263b9387b000273a800016678672e000266ee00016641655f00025bcd000100000000000115cd00013cd0000153c600012fec00015ebc0001640600016761000100006e2c0001,
   unpackInts 65536 29712 100 0x73fd73c1736774356f4be73200067405731471eb73bbe45e00056edb6ec67312df850004740871c8728c757cdb8e000574207349dec4000373f0732f75fad6a2000473dc73f47559d3b300040000000000000000738372e57499e38c0004751574d878f2dc9e000472e0751b7578061a0004742e71dfd65f0003752874fe0ad60003714c753bce3d00030000000000000000000072557637758d7423e0fe00050000743676de08c200036dc375dbdf060003741b739dcda300037737d35a0002720ecf060002000000000000000000007342e710000273887328e38900037262e0a3000274bb0ab60002dc0f0001000000007654748e78ace412000474400b5e00020000739c73c9e45e0003ea8e00016f7a09cb0002da9700017393de9e00020000000000000000000000000000000005850001751ddc7e00020000000000000000000011ac0001000076026dfde2b900037d37de0f0002e2de0001000000000000000000006e3be1fb000200000000e3e10001e16800017422923d0002000000010000000000000000000000000000e7ee0001e5fa00019255000100000000000000000000000000000000,
   unpackTri 131072 10 0 10 0x2bc8e558eaf1d999ccce655d693ebda4394e4195cc54a989cf3ccd5690e2ae1490f1d58da48412b769692abb16a4ab22949775cbd7a421158cf575b4f65aa3275f7c9203cc83271ab360957a35d22153054cf095fbd2f5e70a343db9a592b9b5527f7683aa7d518163bb748739bc44eec251d0aef1),
  (unpackInts 65536 23184 64 0x5a8a5675000200000000000000000000000000000000000000000000000000000000000000005abc5bf8170b0003000000000000000000000000591b524f00025a45468500025aad75ca00025b323c7d000200000000000000008df2000159e95af85bc102830004000059e0550e000200000000000000002f1b0001596063930002540b000159fc59b53acd00035a93467a00025a6959cc775d000300000000325c0001000058a7000000026154000158fda2f400025ac64a380002000000002a240001342f00012a23000180b2000100006adf000100005b410001,
   unpackInts 65536 32997 64 0x8141803e831be30e00048078810f80b21a6b000480c081c17fdf1edf00048111e5e5000280ee8245f3950003811c1f980002000000000000819d7e4b0002000000007ff1813b14ce000380a782237efe00000004e631000100000000000081ad83ae8c9e1e66000481c0817201650003814980d9eae3000300001d6c0001000087b68bc41b1300030000000080871a450002873211a200028398f098000281eef302000200000000000000000000863b1a1700020000e5f400010000000000000000000000001e7200011d0d000100000000000000007dce0001000000001be30001ebea00010000000000000000000000000000,
   unpackTri 131072 8 0 8 0x57c8565615f914e54cd222bf22b1ab48cba69b290c660c371798254536295f91142e9f10d119a51b547f05293d1b82000d6bb59a2f6460aaa86afc8920f4fa3270291b70a903546faa450afc5),
  (unpackInts 65536 31965 81 0x7d247d24770174ae0004000000000000000000000000000000007cd77c917d8d6600824b00057ce77cfd7b3c7352000400000000000000000000000000007d02750e00027cda7c31000200000000000000000000000000007d3c7ca16dba00037ca97e06845f00037cdc814900027c837cec80ef0003000000000000000000007f5470b700027c7d7de200027e6764fa28a300037c6f828f0002000000000000000000007e6800018211000100007d0d7a4d00027bb17d3f00009af0000400000000000000007dfd8ef500027eb483ea000272e9000179266a3200027ca27ab400027ce47dfb00027d81703b7f7a0003000000007d4b00017af100013024947500027753000100007847256100027ca277bf0002000000007adf00016688000179ab000188570001783c000185b900016746000176d8000184d40001,
   unpackInts 65536 30301 81 0x76267628758c78487a52863708bc000774d27740765ae50900047653761182a77f17079500050000000000000000000000000000770a75e87608daae0004763676aa796579d674590838000676a4759b76f8de0c000473cb79d5dcb70003759a80dc73700a050004000000000000000000007609771b775808990004764b6be8000275cc79587beb7bcb00000005769876576fcfe07700040000749b77a9e3da00030000000000000000768972bbe2050003778d7418e75f00037a2e7c127936080700047703e45100027a1978b908b300037119dd2a000200000000000000000000000079287848002b0003744ee5cb0002df6800010000000000000000000077437bf90fbd00036bf60001720ae0c800026a8608d1000200000000000072150f52000200000000dfb20001854e08620002dc770001e5670001000000000000000000000000000008ae00010798000100000000000000000000081800010000,
   unpackTri 131072 9 0 9 0xae7a982baba4a6e4b53eb57e44c73670c93a4257c852c9e963b71349fe7abf228ef54e1290444c46e0326afc89a91cf12285a73392a645d36055b454f4e9b70e0912733521c9b88ed19995f913ab498a74ec6e71b9357da145cc45e7148aef7),
  (unpackInts 32768 22929 81 0x1668acc9000200000000000000000000000000000000000002dac800100000000000000000000002ca1e4be0005660ac3f8002b31d889c0015952b174f78c0018000000000000000000b2676d2800161e200020002ce3dfcb0005663ecd4d98eb4cd40a0002800000000000000625d0003713c000dd7f000364b2cfbda5a7ca20012ca4602b00056496c364563000600000000000b1f60ffc0015a650ffa000ad8a5f5b2254000ecc85bff00040002d23bed5000572db19f8002000000030878001b6de2f68001056400035e4b3978002b42f2b68001556600020000000000003ec00071ad0001000000064bf0001cb400005cf4000100013f140008000,
   unpackInts 65536 32123 81 0x7cb27dec7da6db5900047d457e09830ee71000047d747d93799af27d00047d4d34e600027dc57d45c619000300007d7c7d1c7e34ebb7000400007df07dda7da0691910bf00057dc48017f29a00037db576ece5ed00037ce67ad27ed9197700047d26cc06000200007e1dc86800027d937bb475840eb50004000000007f017e3e15c400037da8131700027f4f7b86eafb0003bf8a0001ccd700012f26000100000000000000007cf87eb4e9cb000300007a2ce64b0002805c1e44000279feed6c0002000000000000000000007cd5ebd1000211310001eb5600017a20e97700020000000000007ca969a7000000030000000013e20001ea800001dc740001000000000000000000000000000061090f75000200000000000000000000000000000000000000000000000000000000000000000dac0001ebd500010000,
   unpackTri 131072 9 0 9 0xafc89c99abf226da9381757ded896a4a214a1452fad16728f5b43dd9f082ba8648a3547c9d7dbf28a70b6aa8b99cacc256b2a547ea9f534f3715ce79087c3b04a5bebc5b37809e32cbdc95f91727ec5d4c7e1661c73d7caa3bcd2f26f4aafc8),
  (unpackInts 32768 5493 81 0x30cc5ee8001000000000000000000000000000000000000000000000000000000000000000000005f6400080000000000000000000000000000015d9189a0008ae917cf000455d0aa596b428ce817000280000000000000000003cce4afc001154232c6000800000012ab077d800115b031b8b00000180000000000000010e700025284000940a00025520ca080022a045fa89f830440008556880d2e4f00060000000000027625f0b1fc000323dbb07c00112ede8f0000800015180a860008ab895790004490c805000200000003aa3000142000004b2ee6e100046108894800228840004a740730000400000000000d5b60007456000137600004761000125020004d0e800100006e280008000,
   unpackInts 65536 29519 81 0x72a873007886735de10b0005000071f808dc00027345740e7196de300004719273837defdb440004731e739faa1b000372c7bdfa000273292792000200000000000073687393745408f80004734e72d577f400760004723f7325d3a2000329b900017403bec800020000736a6bf56948e2db0004736b736672a505680004000072db7384078600037300709cd227000372fa715600000003bf3700010000b87400010000000000000000739a712d079d0003000008a2000177960a4b0002709009050002000000000000000000006e926497f46000037dccddd10002004000016ed5d370000200000000000074f304b0000200000000db7b0001d1d4000102ca00010000000000000000000000000000617ce07000020000000000000000000000000000000000000000000000000000000000000000e3790001024b00010000,
   unpackTri 131072 9 0 9 0xaf9a9d21abf2267033a1057e450ebe85d53ff7571bd057a56e15b9e9fa72a47a91575df5953dcdf89e644a781afa4cbc8e2eb743169f62527615e8b17ddc5105ff6e8e052b46afe44e0fd5f912df8be0b65c2e86f15e179933ccede6190afc8),
  (unpackInts 32768 5153 81 0xa1214f828b470dc002000000000000000000000000000000141d2850541d3a41ce8000a5090a0e11cb379600100000000000000000000000000054bc701a6e700064f90c151a7a00064e68a0a1c8d000600000000000000000000001413194e0008a4d0e9a00044ef89a7800200000000000000000000000a2414b600045820ccf80021e0848b40011c41271d9ac4001800000000000000000043d494d8001138940a00008947275f00044decb048002289e4a0400113d92b5c802ca5f0004000000000000c6100024d20000960000020000885ff849f24000ca52163f0004000000000002b6e00049f900012f3c0006d7eb33e00040000a179e2e000400030ad800200000000d90000144dc0004bf60001311c0004b5c000143d00004e3a000127780004b3b0001,
   unpackInts 65536 30078 81 0x7591758f752c74cd735082f0083c0007758773746d5477ae075600057684783579b1075800040000000000000000000000000000750774d86ea96f3f76b4078800067523766476f510aa000475997606744e0a13000472126b4e720d08540004748378c00d8600030000000000000000000075357367752be63d00047594758774980ce90004745f71ac72ae81c107f4000577327696043c0003767174c809790003721177ad07830003000000000000000074b8534b000276716ca20f060003711d6faf7993000000040000741b04fb000278130ce400020000000000000000706d749ae0b70003000073687967012a000376ab06f70002705b07fc0002000000000000000000007648db1d00027b23064d000282aa078c00020f83000100000000000000000000000050a9000105ea00010d140001063b0001000000000000000000000000e12f000106d3000106a300010000000000000000000000000000,
   unpackTri 131072 9 0 9 0xaeee99eeabbd266e5381f576ece19aa45b31f857e45226e8131485ab6d4abf22697b38ad9a14d351e826eadeaa76d528ee60eb232989e4541fd5f91492a9b25cfce3102727499a65dc7655f9137599a6a4e61664e138469aaecd2028098afb4),
  (unpackInts 32768 15659 100 0x3d1c78ed52c80018000000000000000000000000000000000799cf63df09be69b5000015e743ce792be000c000000000000000000000000000001ea8e86c0004f409dca800272390034001000000000000000000000000001e8a3b620004f3d1fb100020000ed9de3c800200000000000000000000001cf0800179f50e500013d39801c0009e315ff90004f37a03aa801000600000000000000000020da800175d6e65c0015ea90002f669ce980027c3cf295fcbf1ec0008f201e10c96b0006000000000000000ff05d11800265860005eb4570d0004fe08000bd238b24000a0da8d9f0004f3fddb30002000000000003e6f77640009a6480017a1e0005cfa4c7f0004f4f777800026e220005e07becdc03e000e447800100000001dec0001ba320005ed2e2cf0005eab0000bceda37e0009e93bf590004f0d5e8c0002cee400061f100010000fe94000cbcc00020000000e0590002eb78000d3530002ef6c000bf4f00020001c9c8001,
   unpackInts 65536 31933 100 0x7ca07bf27eb67668f51900057d487cf68120101300047db57ba47be911390004000000000000000000000000000000007c9d7f4598a3e68a00047c587d267c2ce74100047d557d5a0f580003795a829810dd00037ca97a01ded500037c8f7c43052d0003000000000000000000007d157c767cc47c9704de000578bd7b907b69e4ae00047cb37e817d89e5a800047c337cca7f71149400047a50856bee1d00037b13eb2000027c352252000200000000000000007c227e4110e100037e6e7eb7e73900037dcf7c20ef4500037db57d0ee318000322be00017d281735000276e812de0002000000000000000077ec7a3782b817180004000000007da2e7ed000272d9e599000281b513da0002000000000000000000007cb98114e12f00037ef07e380aad0003e84d00017ec412f6000205ef00010000000000007fe30ee10002000000007fa6f608000298cfede40002e0a60001da5c0001000000000000e09700010000000000001c7d00017ebaede40002e8cc00010f71000100000000000000000000000000000000e89100010e160001000000000000000000000000000000010000,
   unpackTri 131072 10 0 10 0x2a2be1f64addd92b44ed855eed40b4a1b9c73495f7744b19d845286e6092a9e6a3accfbe672e1436095f8ab7563fc15818a09a4b3067279362857de5920a39bd2f2da5be4d5ae5b4d089f570f4fd0a5d9526989e544f0fe812f26c1a3a4abcce7fb135479e1ad03ca8d593f31aa7a4c3021b2caf94),
  (unpackInts 32768 8429 81 0x41688020bcb000300000000000000000000000000000040ba95a9ad1800341c2872d05539f05058001400000000000000000000000000815d00c2d397de2001109e21a560b8000d04f20625018000c000000000000000000000041b8d5a40010000000082ace210002000000000000000000083510338002000000010f28c2d000489409e3000200000000000000045d4bbb00011fe8500800090040fc40004bcd800080004640b3480010000000000000000000497600050663880000478b27d55d4d0006842000000024cd09aec0010000000000000000ccc000387637f3800211b80004000379100026b0400080005d180004c00800154640004000438c0002d0c000080002be200055898001,
   unpackInts 131072 35340 81 0x4503a0560e9d487407c99800151408897c45f9232f5f12400050000000000000000000000000000000000494828ae111a6f87a0002227a9dad6000244983b4ec000489c04795242d9ef2800040000000000000000000000000114668a6b45e801f780008893d46a9c608c00068ddd43fcbdd0000068c0028f300009148c4cb7000123fd91bc8f76c0001928f00002000000000000113128a87439d8c1e0000889e372ab000090dec856916090000d16e8dede0001227e914db0250000195c4000020000000000000000086f13f938000000068b1573e8800091ac22e610001227059b5e000246abbdbd40004000000000000000000000648b800060388000140cc3e2a4000510e80000bd3b00002000000000000000000000415a8c35000040000027500005dd960001000000000000000000000000000000f71f0000be0e000020000000000000000000820000b9c6800020000,
   unpackTri 131072 9 0 9 0xaea69507a9c5255872cda579066d06acb4fbca57bfecde2ada4d22db433ab62a7471399f9c0a59dd9be5aade775fa50a2f58515c318cbb64ff95decf1e0a96ae7da1e5b161a08ea5d9e715e953a169c2e4e78637398ad8993bb8a72c8baae75),
  (unpackInts 65536 30505 81 0x771d76f6785b00030000000000000000000000000000000076a279b561bc0003771b772d77927b985cf6000500000000000000000000000000007743773f73855bac0004750f752168000003763777347e960003000000000000000000000000770dabc400020000000077847d1700020000000000000000000076676ee7000277d37c7c000279618d920002773c74b8000278746f0200020000000000000000785674c9000200000000773eac93000200007dbf000100000000000000000000752f000176c6988a000276974ffe0002792a75442bc300037667659f00020000000083f900017ec80001705300010000706866eb0002adba0001000072c20001000000000000a7e100010000000100005e0d0001b13c00017fad000172530001,
   unpackInts 131072 34758 81 0x43e2272c11872988e7b98800150f468b68419426518346a0005000000000000000000000000000000000039292156ce388f674000221d24582a00024554211f147761d44000221dcdd5340002000000000000000000000000010fde894f43b080000000889f941d33d3bc0006888943ca853000006888a11b88000912748ee00d268000d0c40bfca0001301f8000200000000000000000000045e7a1ef05ba6000343a3a1f94220a0003439e0dbc8000498f30dac000080000000043c8b8e5c00040000454c2486d17ff1b600002227256ac8000241f2bdbc8000488000819000085eac00010000000010bae868c6d608000c0000000016ff0000567620001467a8ae58000412bf0000bbd840002000000000000000000000402bc5dc0000400007aa08000431c20001000000000000000000000000000000037b0000892bc000200000000000000000ddc80000b87c000020000,
   unpackTri 131072 9 0 9 0xafc29336a9aea59bf28b95787e2096d244e8c157a9ce66271db3573b461abb9ee11757bb95b2560197860af3992b952d6aa7ad5eb5d335c92c157ab39399b4c4e84e40793262caf8b2f6d5f0af4bbab88e38ad96b31db9afc6d2b92d784af7a),
  (unpackInts 65536 22343 64 0x58d4530500020000000000000000000000000000585e2cb6000257605ce10002000000000000000000000000576079820002573e579e561cb29e0004571f590d00020000000000000000000057a756ff80e500035667867f000255f42e600002578f5a6355cd00030000000000000000263500015a3200000002000000000000000000000000864d0001000009340001000000000000000000000000000058ee040400021dee000155eadaea000245fe000100000000000009d60001000076e300014eed0001d437000100000000,
   unpackInts 65536 13848 64 0x34e433f633be9f8b000436273603323495640004361935b6360a36b094cf0005000000000000000000000000359f35c8770900033805357993af000334ea50e100023599363f3682a6dc000400000000000000000000329a33d6a4d8000333fc35a0a0b6000335c22dbf00020000000000000000000000003014b7040002379da34e000233a700680002356186ce000200000001000000000000000000000000346f1b0800028bbe000100000000000037708bff000200001a9000010000b271000139f8a33000025275000100000000000000008a2d0001a6bb00012d090001a8ba000100000000000000000000,
   unpackTri 131072 8 0 8 0x57c24bc3d5ec1515099f92bef697794808910b2be7f20f169eda1983fe295f915a8c98fd6174e781b764557e443b56787171aec2d73dbab8e70afc8992de1bba59197492e539433c2f482afc8),
  (unpackInts 65536 35321 49 0x89f184b3000200000000000000000000000000008a5a8a33890961da0004000000000000000000008a3189a532360003000089f18f4a0002000000000000000000000000898e302a000200000000000000002e5c00010000000000000000000000008e81e024000200000000893b00000002999b00010000000000000000d9ff00015bbf00010419000100000000,
   unpackInts 65536 28776 49 0x726613ea0002706b6ee3aed300036ea96f646c5b044f00046f39565500020000000000000000128000016ff0c17500027248c37f00020000000000000000000070b97b2400026edb73d104b000030000000000000000000000006e57b955000200006ed56d910002000000000000000000006d3d00010000808e0001c2b70001751200000002000000000000000001bc0001c2ae000153e4000100000000c1c700010000,
   unpackTri 131072 7 0 7 0x57b659cc9364f4042b1efabdaa7dd780a9b6032bf22c12f7c55a0066427d5f91721abf044caf5c223d17d57e44dfe2fc37785ddca13bd5afffeafc8),
  (unpackInts 65536 34288 64 0x862c85f08a400003000000000000000000000000000085a6aa7c00028602860700020000000000000000000000008647a586000285b285d3848838b1000485e78622000200000000000000000000860f859a5d54000385315b43000285dd6bd10002866c86c487a0000300000000000000004ae700010000868843210002000000000000000000006a2c00014b0e000100000000000000000000000000008641470f00020000aec300018336000000028783000100000000000000004d990001aa2b000185af000119db000100000000,
   unpackInts 65536 29687 64 0x735a7a157254d403000474937122754ee1ba000473fe74bd73e3797814bf000500000000000000000000000073b1728bccf7000376a5744ede300003734975a2780c0ab300047422a6f7000200000000000000000000773478bad80b000373b43d8a000275967957011000030000000000000000000000006faeef44000275c7e7d0000274373e4f0002732bc76c00023ce00001000000000000000072b7d1e100020000741f55cc0002c678000100000000000000000000571100010000f5e100013eeb00017b490a12000200000000000000000000e564000100000001a9b30001000000000000d47f00010000,
   unpackTri 131072 8 0 8 0x57c4d34315f8f2da291762bf1e96572ce9a5b12beef029546a9bad9447a95f9173bfc3894ad6a51d963d557e43f2defc3b4487cd47bbc17940cafc898094a27b0e516ac7e48ccfcd6baf2afc8)]
private def L : List (List (Nat × List Nat)) := [
  unpackLow 32768 40 6333 0 15 0x67726a54b5b13bf2f2e52c4d041b56321a5e30c05c19825725a84a66368e25ca78fca2a3c8e173c3b2487a13b029d64c1ca4c14ce299eeb10cb1b79d1ba42e2085c922228d2545cb1994ab28285331be491d520e65e31e55108821d0499494a940b24fa53324a60f451cde3f248d3948528384ce090e157d299b2354771929f22883ea499e159f297c52aca67c8b920d841789599159209e4c44a1414cd92d24378a4b93f51eec53889cf14cd9608465495c123822864b14a67cb2126724e34a751566299d2ca0a2b95212bb6533a5da92b8262c53325f01387299b3078a672fc6,
  unpackLow 32768 40 6333 15 14 0xad4c98d8bc135384458c839c3e267c62fcb8339d730c04c24be00dcc21e44ad48d50d48189053cc8ba149725a84b8ca6213cf29f043e56aa99d5269e7df8aaa127d1bd64f28ebf930a26e05668b711b09305c8790c91966d30b8fba0920100d22804878b7c147626e0542969791f61f9e6a94c16215712b02adc0001c2d20e654b8bea0d0516564f246368d751c3635f89b290af2ae44f249ed12d92d4cb4c48c213a6328c4638aff14e9337266f0c5411962db07914cdd1c37306309186a491b028b25130a5294182e6c547cd1b2e8532fc5d5875c9eeb2dac3a20f1314782f4c51f8bec9dac2a085a94d76be4e23f0436c888120929605940a799384559c45acf401c2e36066a14b0899f52fc65974a3f168860a26080bc79b6c817643b89e193c933ac5d189b815564c6e5bb8cd212a935944824c3414a43be4a6d4b7b22d3305d017c6cc90ef248c50a08b70fc6299c53f0b3eb94124722db012795fe273449d8cf70ac631044634474931e1d743a9ca1491e31e1455f4bdf926a2f60bf98a9a146630003e688c7958828a24cb8df81af13420683cbbd18d031990cb8a401a1c2e566651c138fa52b8e7a60dad137b3a2a56d09b6173e2c6e4d64b583bec226a59f4a7f0d1425224eda0e915b62e7a533096994f0209e2fe86588c0027c44ca892992a926c448a473d12342562ac548d7119534ac6034bd81a242d345f34d0116c4389111fc99a93272a0058dcc6fb92029965648f49931534e25b009db18be241e523cde799d93246f6d4a1a17df57306384cb31b922a585cf0c8a178433f65788d049a332d7c62ccbed2437,
  unpackLow 32768 40 6333 29 13 0x183a3b50674ca4818a4294c802499291c233785e2cb9514e123907214af895f8339a533cbb6abea1bb84024e149b3139345e24b729b8928b04760ab393b47c324cd4873902d29b85d18c911183305c5b64aa31064301466e93f220e028625aa4b5894da434860c875d9a1e2b82c40ca078f8e0c103970d26131f315e353954f916c122648c4758122023264778ada965c278e45d0a489be9287066bca441a0631885ae8aa39ad038685dfcbaf1abd38927e98acf976f406a5b4ccd71671382a6bccd75196b3bd08fe8cd2a09728dd102c5e40eac250a482ca38139325a25bf8a20208a38cc6f94987148d29be45089d5a590322a6ca0c34256d261c5cc0ea892302252596498b18db39625194ba5998929da6194d9bbdb919b838d46741496280c4a80a75941128ec5508e959921323c600d014178a26e45ca49cc97f12cb05994a1896323c104d74d4096c030126f10ee299e028e4512ce0c98e65ed26108ba3985980a848808bd91e32b704d289f69a3b40fc7b6cbd0959e2d9064f0e19124023fc712cb77971940ec74e8ce91a873ae05228c631c7f35566320b4d169a4d4067ee1280e741d1843949a913c626ae608094814e7286a7fd11730fef30b65418a8c145d377e7a24e9e958126dc5ff4ef034ab204a35d002516fe226a46309cb0e1d282650645408eb6211849848e592c326545658b0713e02fa08290c1292c732b250c4db092ac48126190b4c22912af653ecb6e9990395a64bccab99602aa479dcdeb9c812f366060c9743f81fa03db493b928421583c14b3213a74ce04f70c9e91072986572ca45139a2d2e4fe4a2017023aae72ccd871d5a32b04a30a04264e3a8c4ed47449c6530426a48d0c98952e0e58b61cd97a92cc66e011fa18f7244256309031bd324468b10b7e9e263bfa310c7ae166f6e485f487bc9e420ff850487b817101e4631b09e40f8426be51c8b6495fc28a65fac9ffaa76351c5888e6e95df363444a0cf898662e985f347b1a11e3122a1bc998164c2d4a6b24bab96ef2b846c58c55987337350bb8b089342275e60449ce23cd36dc64c0e89171d37225078bb696612e908bec7239afe370e56e88cc1dc82f365fb4cd4162e317e6fb8dac1e98307f1790956950c29f261713d8986d2d9e6458d011f032f366ef4bb898ea36ae5aa4cd418ef3bde5eecbd6994723c662fcc7495f2396e53f0c0c18be2f105f98cc923ba,
  unpackLow 32768 40 6333 42 12 0x3d4073ece529f71342453f8fa59b081c722fc0d4212e432c453249d31716320473dcd2e19592f6e5e88a2f1840275054e0a4693cd4dfc72b8cff1772802c4e6cad1134426f45ce8a1e947e2a8a45f0b81202c36de6104b05949231be59a0a3a1d6d35107768d0f90e325387b0d98f0a7c1d46043cac19c5332d663347b50f0f29a42b247460f8319e248149ec15ca261649c092016d7442657b4dd99e092dd07764d04990a3d8466c4b369ae04f1c3f54a559d092cb2540c60d173240b839147d613e928b85e60ba1999521025a24eb73e0a2282443495a147527ec5d20add8fab342461c89a799e821648404d6a94981cae5e589b81523345c5c5cea612ba40f04ba0b5794083e425bece22975f250666089f1105052246540af217e07c3044f4abc940e27ac4a7cbc5971c2de092cce7c0e401d4c2f0cc33225c3ca46b08d6320f234d28194b7395f7420064f08b7198248264700ba31b892c284940ccb9d062b6c5ef4c5e95312fceef1c73191ad2c3c59c8a7995f12b6e6dd4d23947f46725118c0c167d38925c10e1795d4342c5e050e99ac9363483b45d712eb2544dfc8d5c94d5380444d8b9a93a522d2242862a10b626904bd8887148125784678997111c3eba70bcc44167330a862ed43e1fa82be26508c5992072ece7e30e2999523d3065e4caf23d52d5260e4b5598481a787a00ba0271230725464b4996622e0e53b4c2ebfed27364e74c129c4d2ad656410a495b941ce4da8cf61a7c3ae051cc8739bc91aee504514396731e324098b6817b432005578c7c168d24668a19327971130e8622c90d195835485d48ae996f77e2254d0a699e852a6c70907470de629b66640c7b959739e26e950598cfe21b87c4c9a99867241671e0c06953f32906f80bf72d86217253a0d69181933ec5f24acc1cff2cce5864b4e97452eaee92495f174322202ec4a4f185c37204ef4c2a169f244280b856e9a242a58747897aa52221c45ca0def273426b269c89cb1cf432643894a921cbe22485ea4e0598f13d8a6ca4bbe931533725ef1f7d95ea37345fac6ec0c4d4ca48988d729dec356276a8ff813e824fe70c8b2994d23fb856ccd39197b330c6954966270d30ea7b9cc1e8d7737967b48b921d272a1e6160d8a153e2ceef5a4b40945831706800d7498c42c5680ac9539a1232385514d6695d2255a5e208bc9a173320657cc2c18f1346c5f98d011350489263c0caf9a242bfc581cc25992a33486344ba49a422fd065c0c8ca362,
  unpackLow 32768 40 6333 54 11 0x4a7e50cce699f2527247e24c8c232231286384c8a98b2581a3cecd05266525d255305f218de2d5236a898f910e25ee5c24bde17ac2c82643ccf9b85420744424af9124728606580aff14623238609cd7c266f35da51f0f9219c232c43cc903e13912df84afc97ca160257244608809eb7344a4c68e7b9e5531127340b831c8630d4602ccacbf0f20f44b7c7f093a4210c3bacb6512623a2a64bcaf81e6e3998553ceb997a32bfc4dd89a615453afa5ff89ae1527383e54e49051b3b2abc5098ad097962dfe5bd8ad312135bd66758bc7943c7fa44a3ca288f8c2b8257809f3928722b846bcc931ae432906aa4a410f45311c5bb4b6718e244425e90b9c9629313a3f9cda71b9537a66e10ba21055347666e4a772d9d37d6fed481d8c91225e53ecaa813db296e62789d8977326c86eb8c9192cb3ea649a8b5799f730ba62b8d46196a2f961da135a15f635206df46ba8de028b2ce287ec0abe36184918d73119124862d4446292b827284f14a9412a922fe620cac713e620165b7d21b91b9251e3d44b5a98a42b727ef0efd9b072a26717c63118093384726c883113436da593160c95e9287456f8c0296e92e9a61a4c649883321c5f81e1a92e327c85938bee169324d25de11e815fa35925090b9a1e8434527ec4bf99822312a50b0d429673214e6caccb81eb535785e78e161735330e8ca513c9c7a2cf4591cbba983936926278a7517f2874055348e5195c313a7820ac691e114f66cc0f7e24172dac4cbcc4914f52d248f3526297813f4a87e89f1191246964a28b09179638d4596cccd1f4738dc5a20ad919312c40faa89e214412e0c4f30b5e13b72be2612cf518f1637907c688ad0ff11de08c24798952231866e74bb7215b29705f6ce6a970d33de61f095519673c304784c2a1dc527645320ddd9adc3f2066f8bd51915353a650214116472efa8ba48b5185735f69658d251b153960808cc8a118522126d54a4394902f6c47bccf89eca26ea769516faaaf276e61dccf51821304a5500b641a682d8c6d18a6d163830b6f7cc8b0965141b8640c8ad97f533546754bc1176c2ec866d4bb61ba725c25c80b461c373a0e7d88ae61b692a9a5ae4d6f18ef39c6677caac9c9e30405d34be896d42dcc56ccc4097b032905698bc72575,
  unpackLow 32768 40 6333 65 10 0x339c5840baf9e7429364b94adb9b6e2c046200d5a17bb35e48310fd2146836a46d01a6212f512c20be8bc1963c26044e7c7bd92c322d22fbc91d0f7b1f5e3d28890124a284867a0a09169640ba62d0f4698e1239a78bd06c93482c285b44d3691c13b525cc890b98392c226f808c292182ed456f08be17402d4260349fe114853106290a79148d83164ba89e0154428e4591098793d9282e750cf01a0402fbc5f64abe90e62ed46d3cc9a1df221046580aec9cd92ec63ca0d1094e22a486ad8ee091782cd0598cdc4a599388105b07098fa8205e4f48984930e27e05a88b2112ec33106024c961ed039f26d58e6a16ee2fa67170a9614be356e6428c60963d3862801ca19965e23fe60d4c0a967f2d5a868d4da180645c8539dfc890ae19c4527092311b726b646f0b6918ce276e6d8c9871a182b7a6898c729e2632305c60bfa9b152cb86598a769b5a3516819cf6613b6375c684cc2099af34265418baba47338f45ac8c9719fc332e640a26c956a335a50f4a04918d27aa7200f6491332fd653990131c5e303261dc7b19b6d25dc52c4eb414a3344665f0bd31e57280252c4c19934428266ce8bd298062d3469f0c4197d0317e6a44c50473925c86018a699cd543ba80f0cad19322f22639099599d02a345de0d261b95353c7b995ee1ad625885d64bf69aef55e243f90bd9fbb43d842a4e5f94162eea63b0c4196b52cece4e08e414f9282a47f0b2414352f084dccfbb997138da3f74a9621d32f06431cd1e156e38ae3b68d83964f3ee66da49ce1ffc3178e1309ea985e2f3c6478d2014d2309222185710d2e1e384c28852935b22565b38b2610b8319242807b58aea50f47170d061e641f268970c581bfd2ca06d88b5c973437245360db39d322c865a4c88c99f133905970d219b612daa63dcceb1b7136ae6748c93152f2f346baa12416ea3086600471a9a482bd8562cb9c12e83b425fa501d9dc42ee66ae8c1f98b62c467244bbd1831369e7068c8e1ada380c7590b0f16872dc664c8c20189732a2572cbe299cb2e5c5d98cbb2498,
  unpackLow 32768 40 6333 75 9 0x2af67264d37a24831746d5c9ed14a12a8c64d8bae98cb30f46e10f8e98322fd0491cf0d950135806e88bc996e436d06298dc52a9736bf049c74f0fbb22964348b6a15a12bc2625ca2914132df05298ab9180731526de8b2091af390c60acb451d3936825c98fc00c543b1288788d99d4936c65b1cf8a1a4c38b063a4ea3993941aa633a0fa0e4921b833c88ef11d525be53d8b5196b81f525500d93a02425206f14bac96a934ac6ce0dd79d2f2f2271bcdc6117f36ca82dda458cd7225612347d31be721fa6ef45eb15c21e96251877f1158295040f0879147226f84e3ca80152040b66324e4ca07b31b6681cd481aae378e699cb9b95024372347ca1aa47e25aa51384f3194a41d03470ad1937821e458bcb46a1ba226e4a7cc74b996222e3a6c87111e426a660c8a1a15363afc55b0f951ce74270594cba796a0316e6324c6d1cce2aec73c4fe298262bec4eb08af931425b668d49df9fcd23169000e5493b0317262b4c62988c31bc6b88c6d9b5f85a246049dd94a43b6257207e09378202c3d7cc849ad339c862f0a249b1943e26facef0991e22d45ae8ca31c733e1e5510f3f19b82dd2711d25192a52b446298b9914ce30c2fdd48ae923b24e64b6cb4115151f586b58ca7177630dc4bacb24a12e3c3c672cc931ca12abc5e80c281c062c6c57b4a0411b7350c5d551b095d2252e6b08b22968322a667f8d831546321266da38c138d236e58a8a3b954f22468648d62970c339a501cdea16641fd87548a9c9be43700849cae414e631024ec0a5926e22796548100d906d35146f2c94b0fe82f6e59e4d0b19322a9c6270a35c0c82aac5eec9ab15b43ba67448cbb197b2ae4678094e1f2c337c6104fe51bba2b6e5b8c99f9bb12dce5674d9c18bb2be06228d7c962d450a663ce4c1aa938f451ccc0a16622d805e70bd29823345863ccc4aa1c6,
  unpackLow 32768 40 6333 84 8 0x36987a58e6f19db2c46709cf089b1b28b876acbcb18812d865d8cb491f1f437041ccdd296fb3a3e66ccbee150c2fb44c6096b93485e6c5c48cce173b7a304148a699371310855fc90b157f27b45ce8faa17ec359050a8fbc971a2d8c6f3cf0c991b2f766eb0972194732bc6910c259b6242565d20d221e1d293a52bcb9c1a6f2ad4612cc96163c2cd65ca62611524297a4c78a0f990f35927694cfb974237ac4f8cc23967b295e566cb0c1c652ab06a9ca0599032c0a71dceaea131379c6950f0698b622d07f10b531c89364e63e0c6b9a80331a685cc2bc62b24025d24b4316a73e7a42e948e972436fe5268dee188b26b85c6cc439cd92f9466f8baf168729c077d8b02146f1f765b94e9d99fa29827b9504898d021c0661cba21a843a0c6d50ba9985582c0603cb139a1f31c06b4c79c0f9c408e83d90e70db147b881e4d68095c301840087e793971d426eb88b7969338d05bd8d4b290f2aea66b891f963c38fa56b8b2f16b52e28716cb06957e2f4ce02cbb516f831ec5a848529d983810768cec616de265067f86bca64224e26e80d42115029044c8ce029a2735aa6e88b6b18c43f1832d8b97174a2ddc60e4ca91d5131545928c7b96563506607619a9108354a62a0764138d2c0c8a5cb7e14d54a025b8ceb712b238847b44b9b15aa2ae45bc89b21bd83398642d08da403292a5088f2997e83a9853c093816ac2d705a30c6816fa3458fcbca0a92fb31145c14a211e0f25a066d095e16a238a66210dbe9aa72db262d09da18b33f8e5894a3994092be8630c9329afe37d877dcc019604302c5fa0c13187a30ae6778ca89a9e316a5ea4d3124b1,
  unpackLow 32768 40 6333 92 7 0x2bb66550e74994f33fc6010cd41162321a7b6898093a344a45804ba61606356049d0b72170521ca5fe0d241a9536f07154deaa4fb2d19089c6d78c8b25284d24a68135c253857289ca172136de84fcdf0116c3316582915c99853d524ca0f9b178330a86724c451b072fda85dcde89b2f2d566334c02124e281e5614ab19a2b35166850da69c6c30406348c34c5712a6660ace221abb2ff670ad5fb98304aac679cf4c94202b3c3e10b931e2c216c7668fce19ca2750524cab09c052d22635c98ba0e933468f08e35942423f2645cb6e9bb835425b24c8697517d3c5fe8a819d4e3f9a72c4c00172c32c04a809c01fba26405524df6a2732a6861c0e28996040de6e84df79904677e46a8bee2541369a6a80d591667346e6304acd958b2886e7d888515b225a44264a668ffd27ec74787211ecc30b86568bd59b951ffc84aca8f1dba39485d98c6195df324e5c84d9199492b42725cdb095c7301876e4c141ae7240665c4d949aa73ac26828a28178b39cc69ba39a95091d005be4a5317cb37086c39076924f309a9088b0b96e229de5108ae513c81efa5870b2d1c863bf656c84fb969333fc5a149509b75396a55f0c5e169b2f08706cc1e94c530b4688a12494ca395c39409639b11291c58acaa895bb34b662d8b8a15b8271a6530a5b1bd5306e65a4b3e92c12d26624cccc1c583dd06944a82982d2db25f18cd6183a32946934be69aa733805ba4c2fa3bd,
  unpackLow 32768 40 6333 99 6 0x24066a5cd391d1738b46758c8c9ab838e26278d5596d931d07fbcdac16ca2a985f7994e117f1d1a06e8ccd9a67285e51c084b93ca267426e47088ee91dbc3db87c0139925e85daca1d99863dec7dd0cc613a72e7e6474a0b97d526584f14f2b23a3380a661519b93923f9e7cc0d511e97390e5a0cd881ba92afc8b54e029a5127ba63bcb1b9a3134d915689cd8fc021944dccb4615772f7648010e41880387631e0a7fa3c72a025378a23986f424a2b80d2ba06b3a9a7b60860967a2d5ed4ac9508ee340ec65d0af7118e21d82c185c990d828e2503894f11902018818cb6614b329b6705910b9abf3b824e30cdc9c8f4480664cdce98123c1a65b47d1160a32b46200ce595763ec4668556e98522f1466d098018c2303e5c2cd1a172934025e9e154941e21f25eecd631c943efe562863c979e2f246d70b4a8f5c2f7c7434adb0e1728666d40a871458204656989c30ec0373a618cc97aba5281e514116e9cdb32c056b4ace16ba2b6a5538c179b6b2f80f36497091b537244f38b691896281483d8a2116d433aa507ced41b672de86b0ca9f1adf2f805fc0ad12085366a617cbb5145f36c05490dcb1ca335025764b3415b92c985bdcc7f98e431ac5de8bb323d0,
  unpackLow 32768 40 6333 105 5 0x2d6e6a44f601c232d385b4cdd19b1639505ddcce192e545bc508ce9d9e9b32b2571cb9f964a3bd65c8cbf0196d372e7090a0b96ca28e66824e78c37024163ba89041520230a5488a6016173e2a514d079949636828ce48461dd72cec53c0a5b173a34185b5d00a1bf7436e8f6492f1d914a0cce40d67929931605d8cc3814cf21c222482670ebe1f7c2d689a5121a25be5594b71935a2e6448d90169b2b1f02435ccb69d8325fe7888d5c18e0310452249ba930d2f22672cc1b1dcb32d464351d21bb9269a7778a8a17e8325452e4cea18d12e9473de399128d230651b49f216992a206994eaa945c2d605cecf4c1c29313c7694b171bd938c863f08b01cd22b0c7654c5f21c127d268d0a048fdb29de72648dc16c93c725e04cdb19f72d487760c0b449b284867a89ff1be438346ae0c5d20c335d655a8b0c94ea3658543907a1b9a28547170a8596eb2cc658fcb9d1ca72fe863f4b0d1b0548726410b1a1b072fec58fcbea970f315a5c20c1398812cb25ef0c88a08e,
  unpackLow 32768 40 6333 110 4 0x34a0501d2cd8b8a3e4869bc86b95a72e6a440ca9f15bd29245558b06936527885b80c1212bb303e6190e2018cd325ca17cd7d18e025866738c801b0936f66764b9319f97dbe4c44be815d42eca54f8790150a45b6540c98f1af91a9a8420a80194d2ea67af0cc81cf119945484cdf24c5297a5b947f695f13e402fecc6a968425c6618ce4219493c2267e4d9498513574619df661645294876987cf935d2e448d18e039643395e91fd04e85be39c84d90c6214cf31546e74e381403318e72d4d5bad8f3856331d095926734f86c189b9184d2a2c50acc699f673e26cfc899c14ee2a6a743cbb89d5021106964bba953441dc46f8d8a1bcf24086184bdf1cc036785d5cb1719fa2ec25bf4aa4986f404e6480d9e17f12960605cc79178835f66478c02985c32c06840d32a16b,
  unpackLow 32768 40 6333 114 3 0x3e2c55848270eeb3e946c20bd321042a4c5e290c91b1830ee85a11009e3441184b310971b4454245c387d21a573b726270e1993e926e07260c7499a633a0ef44a8e13e526ce56049a7936d28ce8cc45cd9f3836ac75c4eca95e53a226c44c1788df30ea5a6cc10158d18d04e30e3a9925314c75513661c5024a04298d1c1857347c5a0cbbc995a2b6c6c8cd44163734a6f76099e1ab32dda6520897987f248e62b09c49b5334b04a2c9d19b772fdc54e8c8b99293b865dd0c441a5e2b225dc8a8e9921390a5264ad416ac38006b9cd629a042b4e62e0d2519d337825fc0d85a54c,
  unpackLow 32768 40 6333 117 2 0x29a8360cbee1570420c531cc3c1e9c322e52ac3ea1f5427543c48bcc1bdc3682a1b875d97cd32c2cb5cc9394152d16289cb26945520e437004b912b226e05bec7c612b627ec51c49c79ae838745cccaec9d1122125f04cae17de37687880bb217e82d5458b4d2e9c3a3e744a5cc2e95de27e87260a5815f13c6e7d48ab3963e302662dccea18b02df86734d5f98eb2dfc66c0d2a22f1,
  unpackLow 32768 40 6333 119 1 0x36046334c171cde2d9a6958b5510b8366e49e8f0e98ca36ac6a30ac518c83bda5cccb9698f8312a66c8ba414f03e745974ed0975232b45a18cee17692e7660a8ced9830330061e8d3fa6de]
private def d0 : shiftOk pts D 0 = true := by decide +kernel
private def d1 : shiftOk pts D 1 = true := by decide +kernel
private def d2 : shiftOk pts D 2 = true := by decide +kernel
private def d3 : shiftOk pts D 3 = true := by decide +kernel
private def d4 : shiftOk pts D 4 = true := by decide +kernel
private def d5 : shiftOk pts D 5 = true := by decide +kernel
private def d6 : shiftOk pts D 6 = true := by decide +kernel
private def d7 : shiftOk pts D 7 = true := by decide +kernel
private def d8 : shiftOk pts D 8 = true := by decide +kernel
private def d9 : shiftOk pts D 9 = true := by decide +kernel
private def d10 : shiftOk pts D 10 = true := by decide +kernel
private def d11 : shiftOk pts D 11 = true := by decide +kernel
private def lOk : shapeOk pts 6144 40 L = true := by decide +kernel
private def s0 : sliceOk pts D 6144 6333 40 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 6144 6333 40 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 6144 6333 40 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013eef9 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_of _ pts D _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) lOk s0 s1 s2 ψ hψ hmask
end Mask13EEF9

namespace Mask31A7F7
private def pts : List Nat := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 20, 21]
private def D : ShiftData := [
  (unpackInts 524288 284440 100 0x22bb24713d0000400000000000000000000000000000000000000000022bcc467fc8a32c000000002456d28b07315c3e0cb1000040000000000000000000000000000000000000089fc913d1c00014572b718520000a2b99c58d08221c0000c0000000000000000000000000000000011560e23ea800020000114de626e0d3fc60000715f06290a4402a000060000000000000000000000000000459be8be5800008000044078895440000a2f66c52e53c8040000e2bd74546e899f80000c0000000000000000000000044d75897d40000a298f43f5600005126e5612b800028bdd31c228000145694817460000a2d0cd320300004000000000000000000113b522fc5ca4e50000715caa0e8c000028dc6c00005b62d80001c47ec000064aa8000016ddba0000400000000000000e126c00008000088ab3172a9571e800038b20714de572b2800038aecb17bbd8e9f000038b3ab151b608e6000038ab8918d699af5000038a18200004000000000927b60000400004509f9a6f40000a2d5924dbb00005171ed61150000289890b9afc0001454207565e0000a28ec47dc9000051e3ac00008000095058000062f72000014d8c600005a194800015e83a000056ac20000173d1800006282180001899ec000064a0680001,
   unpackInts 1048576 387860 100 0x5eac55ec425f14c605950000000005000000000000000000000000000000000000000000000000005eaea5f8a32a154000035ec7e0956a000025ec457c508000025eb045ec36b1824000035e9e45f0ef91c63000030000000000000005ebedb263a0000200000000005ee835edc95fe5b5e35563a9b636dda20da000075eb0c5ec55601ae5e1445f8719689e0000600000000005e3795ef6160b840cc7f000045e6975f417a5266000035e9ac5e90a5efa00d3bd000047dddf000010000000000000005ebd55edfb5f3c05dec85c91ca5aa1000065e8115dfb8600675c92297b1d00005000005e3835f86f15c60000035e1ee5e2f4a2800000035f247a85f10000209fdb00001000000000000000000005f28b5fa995a6a459b03a1b0a000055d4b3601425ce7597afa00004a67d5000015ec655f24260e9d2009f000045e0aba553c000025f1482b82e00002000005facc5ce6e9a8a2000030000000000000005f8f258e76599209f37c00004a49f2000015f2e6604ce07586000035eff960c391bb02000035f2658bab5000020000064ee262be1a3c840000360cea98e72000020000000000000006175c1c0cc000026021b0b9e80000260dd60055f000020c9cf00001b48890000100000000000000000000000000000000000000001779000001379a20000100000000000000000000000009c1f400001000005fc99a392d00002030ed000019140c000010000000000000000000000000a3c8e000010000000000,
   unpackTri 131072 10 0 10 0x2bec4218caf4b77985d3095e4fb4df73034de155f6ae9a6dbffdb975fa58afc4bf70bcfbe948369f69fbd2a69723537ecf9b3a57a129dc949d754703c945c694e1998a7ec7ce267cb383e57e34b847455b30158da2cfbd5928aeec2ac732be89818580f96e3ec6476423d2e76563fce1467272af4e),
  (unpackInts 1048576 263297 81 0x411063fa784065e336430000400000000000000000000000000000000000000003fc493fe2b3f8fb5038000004402e93ff13429eb00003000000000000000000000000000000000003f35b3eecf000023fce54075740ff346cf1000043fcf2415cb439950000300000000000000000000000000000040e573fba551c8600003402fc41937000023fd0d3ed772d29300003406ff3fdcc4cf8f0000300000000000000000000000003b571000013f78d2b453000023f4da5c71d00002427b0000013f68743139000020000000000000008f3b1000013ff1a3f70a56585000033fbac40b623bf6d00003403b23f9db52c040000340739404784c79d0000340199400c43ff9e0000300000000000000074ca1000013f6ac50b77000023fdb951c6700002402b33bb8d000023f7ef515610000240a1f3cb5c000020000041cc941852000020000000000000013a9bf0000156b62000013b2ca000014ca50000015a43900001408f9000010000000000,
   unpackInts 1048576 320468 81 0x4e3fe4dd444eba881235000044dca84d4974f01b248e9000044d70b4e90c4e0ff1cb6a000044e25c4e4844e41f0066b000044e56d4fbb74e3f598cdf0000400000000000000000000000004e4ec4dcf84dc5b4eb1250a6d9c62b000064e32a4e1e04e6384fb494c2c4429cf098b60000700000000004dd8f4ed2e1e5ed000034e4194e3ef0027e000034eb504dc7382136000030000000000000004e2b14e41b4c7c0501a297b9b000054e31f4ea1c4ed414dea24e7d80771400006000004ed7980667000024dbb44df2815322000034f6c14e4f9a3e1e00003000000000000000000004dfe34edd94c2ae9b58b000044d68a4d12e4fc365315307b1d000054ec08a64ba000024e7a721768000024d32a0000000002000004f6234c6e246e300dbd000004000000000000000503bd4bd939c5410000303d4e0000184fe3000014dc0218dea00002000004cd039e60c000024da044f7690af750000300000000000000015902000019fe50000011db80000010000000000000000000000000000000000048ec308b1c0000200000000000000000000000000000000000000000000009add00001000000000000000000000000000000a0bff000010000000000,
   unpackTri 131072 9 0 9 0xafc8bfec2a9373787041357cc611666ac1222857afc38de80e3306e82dbaa9fe3cf9017098f3c5afa18e8af808440de6af0352cb788d3a5adf15f917a68820b5805324bd68f67cec4d55d5f4f4d59bdd134f7e168d7266b8be3d6a67572afc8),
  (unpackInts 262144 152059 121 0x968be4ddfdc4a400030000000000000000000000000000000000000000000009456a6a238e83c0003948465414938a3394e000100000000000000000000000000000000000000000943e681210000a4ae1965ea4838ba3980004971de4fbf8751c0003000000000000000000000000000000000000911b6532a65b5c0003938825ea88d29c000394f2a6afb813fc000392e9a4f5392391bacf000100000000000000000000000000000000974d5f40d0000a506a8d6d000000000e51fc97991d4ec50c7c000494596475e8dc0dcb62000125d0c96b2e5f5b787d8000400000000000000000000000000093c9a5e8250ea00003943ba538685a5000039491a54560000a5662941a800029873e33810000a5ae6927e8000200000000000000000000002695b772851eff0000e4dee7d3b8a6850000e521093efa46d70000e4bd19796511040000e47e693a46630d0000c00009ab8247300000800000000000000000269614f8fc0002b0bc8000196d82f291000080000000024c257b15c0002965ae471d0000a4dad85df400020000000000000260a0000066d8398c2c00028f85c00019276f40850000a7d91000062fc522d0c0002725000001861bdda390000a4d73851e4000200000000094ab4000193e9e330f0000bab8c00006346395cbc0002b569c0001936bc00017d9fc0001892c5ae9b0000a1e3d000064a3f8da74000200002701500005d3c50000672a300007862d00006799c00004000065e4400014bbec00019f1300001808e40001a1cb00001,
   unpackInts 1048576 414530 121 0x65335650de64cb8664fa8a2a6000056533c652ae650446617f6451655e35a89fd0000764f5b6553b6458d665655dbd2b292a00006655d264aa9609df792378805f0000500000000000000000000000000000000000000006536f6579165ba4675f1a63fe0000564b28650c863d2e65ca86cc56a7130000066567064b806336165fa4644f1b59d900006000000000000000000000000000000000000000000000652d164f70660238b727000046576a6521a6520463b84a994300005653a663a9966243b200100004651fd6262870af98967900004000000000000000000000000000000000000000065ad8672e8639615febea8eac000056575064b7a0f62700003654df64fd563e2b6788bb3eaa0000500000000000000000000000000000000000000000000064d79634e7b69f00000366d6c63da55b346a8aed0000463d2e6c02b913f30000364f7b662d1b9f290000364cec6524865ed7c252f0000469d9b6119c6ba06b255200004647b1000000000266e66c4d6800002000000000000000000000000065efa65f8a6550babb0e000046466b65f8e60e5bb7bf40000462d1ab09b80000264e5e652d4ae154000036522d65688c053d00003676ab642dbb387c0000300000000000000064fba6617065b6a18e9b000040000065ed860629b29320000365ceba83420000264c5067b5da652800003677be68be3ac76800003a9a030000167a5aa8e2500002bfd910000165700c544e000020000000000000000000064f03654ca140dd00003000000000061ba0a7f2c00002ad7ea00001691569213100002089940000100000000000000000000000006500b65a9a88845000036590d0c61f000025740ea302b00002af8b70000167088b21f10000297985000010000000000000000edd3000010000000000665538be2800002a951500001a95db00001c26ff00001b4acd00001000000000000000863d700001000000000000000,
   unpackTri 131072 11 0 11 0x14a6da7c95476cdf1e8e00af698519d11eb47ecacd6cf13b4db260233af157101eef95105136271b3bed0d5f86b6c37982e94d5f88f3c118aff2bebe63153cd2621a299632737309487e52bd5e84b3295ec91dad1cdd24cda399f9fbeacd5e9751328fc3c0df702dab65d8d2052211b99bab8957d6cf26e74eeb7c67cd1c3c064d672954d312b480345baaf6b),
  (unpackInts 524288 158655 100 0x131d4a5ca729a4e0000c0000000000000000000000000000000000000000002700e4ff4a000093cfda5c6600004000000000000000000000000000000000000009a9f940499e729000069a1c1173a000024d6929ac61251a00003000000000000000000000000000000000266e54d8cd0afbc0001a70904a8c40000937cb26dcd5333c58a7c0002265164db329d9dc0001800000000000000000000000000009b2f94a6798c10000069a0cd366ca2535000069e67d18c5800025173e9b85c0001000000000000000000000000000009c85937ff299ac000069fdb937fe980d0000069a9ed3794273ef000069c930c015800024fef460020000126af44a4780000800000000000000000013a15aa25a0000487cf80000a6d69000028628c0000a6cec4f3ac00009306c33549000049931d36b88000200000000000000000004d34099ac80001000000000200001a17e800014cb3a911c4000126d724cfb6000093b772459800004000000000277af000029e19d38998000250fc600005019b8000149abe0000524290000154b045d400000123e03000029f9a506030000200000a756c0000a8ae5000029c34c0000a49f300002adffc00008000043310000050efd800015360c000051ba600001,
   unpackInts 524288 328412 100 0x4fc54a1cb73376c1c5200004a04853de568688ce97121c2a0001682cbcf998a0ff54735ca6128000500000000000000000000000000000000000000a012741742864e50e3abb1ea2ac1c0003515939efc44b04c000180000000000000000000000000000000000000000009f8293ff3e7f8653d0a25594000167f62d0ad2a2e1650098000250f7ba033614a6000018000000000000000000000000000000000000050647a03eb3b1d85ece80004a0acb3f41682120bd14000094323291a48f21600007451d4183c80002a1af139fdbb2c7800039c40a69b7c0001016210000339d73abe280002000000000000004f7aba06a542d0853a280004a22a33e956cfcf8b173000093eb2a8c4b1567b00007407de84dc0d971000073e622766a1e0930000748dc87afa000029fa3ea0e10000100000000000000000005083a1d22c0000a881f578940cf980000e84604fb6f1dad60000e848a145c1000042fa180000cf10d4d5b40000b8eec800010000000000000000000a0fa7438cc000000003000000000275680fd89000042ac0c0000b5ead000020000000000000000000000027ca2cf26c17d860000e892d05349000055f1909cca800021119a000048fc08000100000000000000008bd000020000000004fb9b0f3d400008f78a000011c36c00004c01e8000100000000000000077990000200000000000000,
   unpackTri 131072 10 0 10 0x294ea27b4afb9a7854c08d5f45473dac7e53c555f8502aed334576627722afc8a55b6653a38a334809721abeca77439b86d7c8524466a45427857e35343e6d058cfc88d65763a419d021257ca56a56593555d5d1c0d0d52915cfcbc9de2aba4309ff4593b6b15d73303175f7d9356c6f064fe0af6d),
  (unpackInts 524288 263867 64 0x1ffd1c110a000000000e035d4191600004000000000000000000000000000041a30820a635d6400018000000000000000000000000000000002043b4275c8a6780000c00004063882ad800009fac5c083c00004000000000000000000000002055e8000181cc6f98140001405bb7c77a0000a03ffb63a100004000000000000000000000001ce0100001821b22fff00001418788d63200009fef2413ae0000400000000049c7300002fd5e00000800007adc80000607433fdb4000047a9140000c0ab27f34800008000000000000001bd7000008000084ce200005e62800001916d400006040a80001,
   unpackInts 1048576 308526 64 0x4b45b3ab320000200000000000000000000000000000000000000004aa3f4a69e07a97000034b5d54b4704b6cd0987a00004000004b5371c0180000238077000014b5b019df300002177260000100000000004b5534a5df4c8fd85e3c000044b51b4aa7686b7e000034a95f4afd6106d6000034b1c14c500106f9000030000016b92000010000000000000004d5e102da5000024b09a88d53000024a33c0be83000024bef0109700000288eb500001000000000000000000004a0484cf238621c000030000000000000000000100000000000000000000000004b4ca4aee08af7f000034c537861c2000020680f00001000000000000000829240000100000000004ae218d259000020ee60000010000000000000008c1a800001000000000000000,
   unpackTri 131072 8 0 8 0x57e450ebd5f7927679f58abf22f26746e6b21fabefab0dbd4bfb07f4a16d58c11ad5c5b158669fd6d61f357dfcdabf91076315a8515c2da553eafc1ae8de1276d11f63b2a58e58c2a8908afc7),
  (unpackInts 524288 221998 64 0x36c4e6da3e000000001b63ca6c84e0000800000000000000000000000000006c758cab4dc7a48000300000d8691b9e280002000000000000000000000000d7119ae14b45520000600001b2c031d1900004d8b8580d200002000000000000000000000000d0bc80000b64d565e2800009bc4b86d1d00004d313dbfdd00002000000000000000000049044000046f23800016c130d0af8000135a776a06a00009b34db8519000040000000000000085738000040000368cd00002d8f81b40a000026f38000005bb0ab59c50000400001efdf0000100000d30840000800006ff9c00005b0618000167e1c00005ab5d80001,
   unpackInts 1048576 299105 64 0x491cb837890000200000000000000000000000000000000000000004907c48eac48e9691d1c000044905b48d0f49a3600dea00004492aa5e93200002484a771062000020000089b1700001706ca000010000000000492154937c4c19e73d3e00004491c148aa007dc700003499d64914b074e40000348fc944b809027c0000300000621410000100000000000000045a348f182000024ae7b0872d0000248c3c816d2000024890500d9b0000200000000010000000000000000000048beb4a3af768fa00003000000000091ea8000010000000000000000000000000498cc46c4e0fb04000034c3457a28c000020539d000010000000000000007a024000010000000000483610c8ce0000273a56000010000000000000000d81d00001000000000000000,
   unpackTri 131072 8 0 8 0x57e4412215f8fa139938d2befb801b2a23cbe2aba424c09c565a4a13a77d5f3926a4cb06447ee97b790b157d0cf8879f372e58b63fe187ad194afb9cb9e52ed7a95d2a0eb0496153ab974afc2),
  (unpackInts 524288 71623 81 0x487088a298000200000000000000000000000000000000000000236063fe780001116be22e0a00008000000000000000000000000000000000426e472148000200000463f48cf000002000000000000000000000000000008b4215dbbb3d2e0000c8bb99194f1f8b20000c8d8790e0fce1080000c000000000000000000000000000022a5844e808d5980003225d846ae451a580003230e4471694d768000300000498000000800000000000000000010bbf6106e00008000012bf60000246818975e8000222908459980001117b422f840000800000000000000000008d67a8eed00004000008c9c12c2600004495bc000091874130f6000088d8c8fd59000040000000002dc75000024e5f871a80000222a400000478810000125d7c0000496b7b6848000044405c000091a78225ce00008000010d60000031b360000092ecd00002000007bdd80001208640000499e6800010000000005198f80001,
   unpackInts 1048576 344365 81 0x53a8a54663537d289dd500004544245479b54946543c30ce2700005000000000000000000000000000000000000000053ecc5427253e03555ff9c15000005000000000000000000000000000000000000000000000000005437153f8614a8e000030000000000000000000053fe04bab200002541609113e00002000000000000000548335406655c8f07a70000045432a545a09ac72000035439e913a400002545aa52601532c58d16b0000453b070ab860000253f9a0e60000002000005448f5565f54f94a3f6d00004000005469699bb000002546aa55a93a1674000035352153de20b077000035427354131000000000382bad000015565e96451000024d9860000100000000000000054f655407ea8fbd00003000000000054be400125000029b1c00000117de20000100000000000000000000533fb5285f89ba00000352fcca49f600002559c709e13000020e4aa000011292b0000100000000009fb810000100000000005300d896e300002913620000108e3e0000195bd700001000000000084bf400001000000000000000,
   unpackTri 131072 9 0 9 0xafc4baebabf1e5c9b2ac857e3c97b2b568e4ef57e4491b267a73dca81c2abf06dbb7451ae9a9454d66b80afc776c1c758abbf330e18858399995f6106109a57d20a6b40525d4761fdd9415f8d5a415f3051d8ad436ed00c388c0006dacea581),
  (unpackInts 1048576 254298 64 0x3e6103e03400000000033dee93e56d3cb0a000030000000000000000000000000000003d4ac3dc83000023e5fb3de157aa45000030000000000000000000000000000003e61a80c4e000023e1da3e3ee3f8ad000033d9bd3c6f27ae43000033e2a73e23c3f88a00003000000000000000000003cdb8793f1000023f45e3bc0f000023e4f53f00786871000033e57a3dd833ddf2000033e23b3e62b4015c00003000000000000000000003ecb17dd8500002000003e1923ea497e1bc000033dfcb04059000023f93000001000000000076839000013e24b40068000023ee1c7d60d000023ec5b3cf83000023d2ce3ea6e00002806eb000013ddc53ec8300002000007a648000013fbe600001051d6000013d305000013d1f20000181757000013a204000013b78200001,
   unpackInts 524288 229448 64 0x1bb7f374b510c400000dbf3e38602708dad9bd9a68bf0d300000ce0a15be7c0547700006df419bdad045fb00006000000000000000000000001c027b7581a97520000dc4de37bda6dfa8d895387cd800057012adf40dc0d8353a76db14b9723daeb8000700000000000000000000000000001b90a82b0700004e1bac0000000026fe6ae1875a5b6381fa60185f425c000338c490b29a0000800000000000000000000000390586ab1cd88778fc90000470584ddbf3a8bf80003708dedd7d9bc0e33325f7d660001400000000000000000000000000006f7bf4f1e4000135ecc67251c85b00001b0f1468d0897ef7dea2800046d63ac001be1810000301f220000400000000000000000000d64800010a6c400005b9fb70f9e00004be857ed1000002000000000000000000000000c61038f7200002b0bf000007817100001e4f9200007f29e000010000000000000000000,
   unpackTri 131072 8 0 8 0x57e44303d5f6d6a8fa0c6abf21dd596a357f23abeda15373c8b60f6599315f4b3a4e761dcd8d5a8594d0557dac08526708fe159e6a595adc776afc39da25b535f4c132bc98a83adb2c9e4af8e),
  (unpackInts 524288 321323 81 0x4e8c6a0fb2000080000000000000000000000000000000000000000004e5209d2877afd8000180000000000000000000000000000000026eb84dc6700005391d6c8e3000029ce733fb980001000000000000000000000000000015fa340000cefbd9cb240000a6f324ede9290860000e71ab4f73c000040000000000000000000000027065b02b3000053b09c0000ce5019b22aab9180001ceffe9e27efd96c0001ce8219cf6738905dd7f0000400000000000000000009d323051c800014e5dfa296a0000a7177502994c79a0000e74b6cd9f60000536a3a60c78000200000000000000000009a72a9959c0001466e8000020000275f526f90000053abbb3216800029caf13933000014df5c0000200000000015b7d0000321ab40000e7c42000032e8580000cf5d800002000000000000000000000000000000000a2200000066065000011ceb80000688f30000100000000067c5b80001,
   unpackInts 1048576 406105 81 0x6327b634b0b82b30000362a3f62ec663dba5ef1a0a82400005634316225260fd4601fab06440000563279632216259164e5c9fa2c00005000000000000000000000000000000633779a9ed0000263846628b35ee2200000000046318462ed52fae800003000000000000000000000000000000000006360da3d8300002639d9617a562d07ac1770000462ff76e519000026328862e2562f6ea4b2b00004000000000000000000000000000000644626b5580e30a0000362c4e648bcafa470000363e6a329fd000020000000000000000000000000000000000061f3e62031ad3f10000367dc21184000002647c6a057e0000262d5762ef1c11bb0000364be9af7f6000026308c626fd2b005000030000000000000000000000000071ff00001632602b32a000026286d27ee7000022cc0d00001000000000000000bae2c000010000062a38b2ee200002637bf45ff90000246d9800001a34ad00001ac2100000129332000010000000000000000000000000b28430000124f3a00001abd43000016c8df000010000000000000000000000000,
   unpackTri 131072 9 0 9 0xafa473f029c4da5576c2f57dac373d2408dd9957df4fabefbe8fcd66f47290fa1fed6d2ccdca453a64112afc89688dc6c68fe35483738ab61f95f8b510ea65d444d6cceb59f25fa2410a55f910653aaff49e97a340b34174016e2ae162eafbd),
  (unpackInts 1048576 253970 49 0x3d9b73ee4c000020000000000000000000000000000003d5d73e15a70bc2000030000000000000000000000000000003d49c3d05a00002000003e5103203800002000000000000000000003e5553b00500002000003e07240193000023d7d63dbcd00002000000000000000000003e2b1043e300002000003d5340000100000000000000020685000013f39e00001000003d78389d8f00002000003cc600000100000000003dfd6000019215300001000000000000001349e30000100000,
   unpackInts 1048576 301587 49 0x495fa41b450000249d5963eb0000024938949bfc85085000030000000000000000000000000497ca490e327eb10000349c2248894485f804d660000400000000000000000000000000000049b981b4890000249b58900fc0000249445496bf000000000300000000000000000000000000000048f0d2b646000024ac53044b10000249b22986c00000200000000000000000000414fb000010000008e2700001984ea000010000000000000000000013dcc00001255fa000017204800001851db0000100000000000000000000,
   unpackTri 131072 7 0 7 0x57e05f9615f91be0ed7bfaac46c1a13996c71c2bf1612a3676c9919752f15f912eaf84ee48c65f48fd27b57ddea6b73e9879279b9655b16e642afc8),
  (unpackInts 524288 120132 64 0xe60f9cb4ca852c0000ce8b61e3d900004000000000000000000000000000000000391b0784c400011d5773619200008000000000000000000000001d9483b99c00008ea551d88a0000471e50e4db1ff95000067737101160000200000000000000000003944c7e71400011d3de08c0c0000800001c867c47d600008f41f000010000000000000000000000027505caa430000239bbc7489400011bee30000275700e5fb00002000000000000001a95c000020000000001dfdd0000200000e994000013e6540000400001ff7f000020000320478000100000734900000951db0000229ad0000080000,
   unpackInts 1048576 325894 64 0x4fa9fa77c5000024fec5500384ece783a96000044faa75005a4eb5e947db000040000000000000000000000000000004fa89620df000024f2af4ff816f5bf00003000000000000000000000000000000000005055267302000024f5184e3a09864d000034f55e00000000020000000000000000000000000000005077f4e99d7b9a5000034fcd34f77115934000034fa084fe0e3fa4f000034d765949c5000024ffbe7982e000029106500001000000000000000a2466000014fe9015cdd0000269d66000014e90541b3400002796ef00001000000000000000000004ec28811b9000024fd45608f80000213e20000016152e0000142a87000010000000000000000000000000672520000187121000010baff000010000000000000000000000000,
   unpackTri 131072 8 0 8 0x57e41d3995f817bc8e4c12be72720fb39ce1162be0f35cd33ee9370be5f95f79b23bcc97c1536ccfcf49157e457f2794d5cf4ae636d9db30896afaae1265bf2933ed3862df0ff244b9210afc8),
  (unpackInts 524288 200827 64 0x1893b349c200004000000000000000000000000000000000625c4cf57800013127762c420000800000000000000000000000000006348cbbff40001322073ddba0000987f330f21000040000000000000000000000012faf8000100000c41e823d40000261d46c773800010000000000000000000316066942a00009884c31313181b00000c0000312fb5e32d379980001800000000000000000030c9b363020000800002f63d8c142000098551b15a4000040000184c48000100000000000000000005c7a80000400000000000002d13940000b2285000020000285d5000016ffe000005566e800016f3d400004000032e190000200000feed80001,
   unpackInts 1048576 309550 64 0x4b9554ba9374c43000034b9d84bc824bb3b2a4ad000044aa8b4d22b938c9000030000000000000000000000000000004b3cd75994000024ba3b4b752292eb00003000000000000000000000000000000000004bbce75d4a000024b8ba4c0e800000000034b88c4ad1820560000030000000000000000000000000000004ba046f26a000024af6a0b6a50000200000000004bb3e4bc638ba3d0000300000000000000000000744ea000014baaa92cfe000024c5afa1aea000024ac6723852000024c3fa87a7e0000200000000000000000000000004a90e29d98000029eb91000017276f000016a27400001014b600001000000000000000000002afa900001a0e4400001224c5000018afce0000100000000000000000000,
   unpackTri 131072 8 0 8 0x57ae6738d5f8db04dc80cabf1e4dbfadfeac992bf0a9ba5a7f18ccbe3f595f919063af39623ae9bb19e6157e33c8cb4661b5da8ffa37ebba8caafbdc8813928f374f4f8e70e26bd5ba980a620)]
private def T : List Transfer := unpackT (2 ^ 38) 108603662529 181 0x150c6d548296be6356247643a66329668712c971990a994c64bdae3c6cf442096530867b883bc75504699042077b55106a77428763274c71ce9549d48a19485d0f84769df7522b7421735b8f0ba4d5482d5081cda1712c79732078644667037c35b1dd86191c9962bf98b7753627664166ebf51fd919946d95c18d0a4ca2d77311b764357741955f8d0d42999c15d256df24174326753346e5eb8c8f5cc021d9091443ca223a752267432469293f3594c502599c52a9e2a053544638769537ae9376b16190226590dbd436662f7421a843080fe63f60bdd086a5d50d7b96912854261866933732aaf5d61518d5118cda5c19dc4d82108765256c7cc2c7e608422590cda726cc714743259433369a897ededcc46a5948d42459879b75214852236fab877af221421d244dea12256af55615546136bc1d46cf5520e1dd44dd468d09ef6300b865139758b275150dc2d4a06104ed717074370b76313a2aedce2ecc941d9a00df017171d642707760037fa2492cfa1081a5400e216fa451c7786387a625e38b92ccd90c2a61548f3cbb5c2f63109a755227d8d554e9114a21a90a4cb1b112f33417769424f699c9fc990c1e6590933d3cf39b63107974424f5cb19a890d4619a8ca4e430120f7640b75833992ed616c9d902dd28c83765e973f7650a658367ad050f455d942a164c8ac288c7ab876069983268843aad08c906195ccde806d183f32418648328d068414fd51cea214c90a380aa58753069533264e4e61ab595025d208e60d02927c6540975a2203688a864cc906991c8d3e56fe7523241a658223c201359fa61c4ea9c89698006785658489761384e7714e5996122a188a6416e062043519775222f429573b588429d941161677e1026210a965220efd79cf25920a22108a54896e9a05271a63818000000000149c6a18c8981afcfa1975215953136d0d4bb95dd485690c897bae56c5f94213a522258527b8dc5d941d920594c9387c79765078491259c3ada56221c0ea5c49897e8ebdb547378760384a1ad01e951cde61849239da6a5555748a76129db355684151851558493ee0efc0154728537175dc4f7cebd51ca21d049fa39eee3e7200ba641231b2a0f41d0982d4dc60e2be7c6954260b763124a489222b1d041a14c0e47c1cb17b741069431256ce22ca55d04121080db00e15182741049521244ea887215dd42e12808acf69d9d531407669024e2a1d9c319901dd24093290a39d988616a98026d2bf583a844c1d91c093e83b841844637976024e42770cf90d85ddd00930c25c71161007964024d617d17ca14c59d04162049b2a8485316a53025c6c079c2d49c2d45c1d5aff233195270b86102144d6d82221045a90409bd3f37455416077600250504dc9690d4590d4492e0f1ae0543516768219f690d68994d0511208515ff5612b53415534135f2a43aee54d0554e08513db3e5f743523534223474aedcb50d48d96046adfb5124853426435248afa264ca94d099d20458524fb2d343525338114e3908a9b4cc84949c462132e073a33216426117effebe0e0cc854c9444f6215bace332147241152c908766ccc84d88c45f997160985240677801797c4679d5094110940dc6d6fc76d42504548015e7eba0c3d0941549008fb39851a2425056380161a4bd817488c1145c0542d3c8a9d223034160178c46ae35488c08c5406316a61e4d223067140185899794f488c1584c04f6e0519f06372a526197d8d73cd0d8dcaa6194140eaeb1416372b837284ffe5c1fc18dcae61d012149d3ead55641657407329cc80e1d94c5dd501ec8e00251754317644077290a5731518c555cc1f80023c8a776316473080ab023075114c5518c1f9a27167e66751765307461fc920d95d05990c1efd971ccf74331754307d3eb69bc189c5e60cc1f000ff33f647316533072fbccb89595d2e0dc095dcbead506574b879200e0af3f2790d4ae21081013e38909837069622052208c51e1da161ca04af2c02b9e5768588491059b40bed658d4a221c423ff1e76ac32102327016e858dde1cc840909c414591def963210672601650d803b7cc8418c984169a40c3aa3210562501253cab4c20c8415c9441ac0a1361f32104524013837b9507cc841189041c429197ce32103423016144e5f578c840d48c41fb4b6c6ef728169380383107e121dca05a4c84115193b1c8829139511069e9ab43c595d1dc600a0e06465ed65747839004b3f8a2f8e629ca66000a03c4503931002327002e136a0a884481585c01436194cda31006726004d772a895844811458017095c5da2310056250052df5835c44480d05401a1f12222031004524005d4377933444808c5000bfad8c44f42517883008699c752c4c400d08c01b76c90a2911206713004763497481c601a8e40a73b034dcc71806972001c674f36da0640e4a84a60e47189d819039410032862192ee4680a4c000a10cc7efd
private def L : List (List (Nat × List Nat)) := [
  unpackLow 32768 60 6555 0 15 0x65ce5e94aa09e52287456f1ca014992aec4e3ca731a312c9854b4b2a34e62cfc71a8b0614c72d20507cb8e99f070185d4caf217782caaf94c93c0eeb223449988f0137524de51b4b8e13d329225955ac515ce6c1443448ba14f92ade4df0ba694902cdc59562bc921e26564ea4a6b15be28505da8a9116d92cab0c00a4d140e28a051d8b5318ee29f05becb2a44352bf4506ca7115f5338e58c0b7f16548d8a516ca4117752d165854b5296548a045884afc19582dae55acb2a435927d057ecbe6164c2cab123ccdd95792b7c5951b1c98d87392595623a96032cab0d2cb2aacce,
  unpackLow 32768 60 6555 15 14 0xb708d629bac2db25b10c2718402a4a61d11b899bf2dde7824c0599f457485b8cedf17152d5c54eca939982369cd6b0aea96d92cc8635d4d2191128865f08ab715962b547c04d6d0cd42b2840e8e031abd319e68b900797582e2072c4e42987874864790d2419e02e6c4f713b29b5f2f3e68387cf96c7312639d0b2513c828c25220c5a1da732927d0cc5bbc512dc45540a7314322b7e6b00b6918493452bdf82a708ae317a38d8ce29c312f6e5c38c931797266a3f28b5711a82744468897413122d5e4d50a8a94462c485358b0fbdb42aa06c70e6a1b212dce767cbda129633146030b3b8ab7214445b88390ffe234a4f149d9979539e64dc4bd49535650c545c884979b264267bcde99fe4387c5388b1b34702e3648b896195182eae51f4a0e166e2cd859fcae594ec5fa86bdcb70974a2d6c5b8c9fe98aa3c3465c8dae9a092f866a34ba5bc77266647c8bec16882b4259bca72adca24e062589bd1a453f7c60b4d119e8135006468bf8196e31f0667defe96f2213a5a74a5395572b4cd710dbc15c530366d30d7416d2368c6a3cb491993365c63dcca39a3074e24b44b8d96c3297a61418cf93db2bd07c0cc9c14514ca46510e951a8c32dc66b0b2e983734d2e220b8015ce2e80599d834179237c060cd22f1aa132dc7640ae197bb755a5cc0aee16482e9e60f8be215082f38cd8c9f1082e404859c8bd319412ee06400c42984230cc6940e1d193e6e9a5888e51b2252eee6694c92967e36386d30c20965638585f50d0a16dd52f462f5bf397074e4e63c8b21183037126204d0d195b34c66bdcc401ac335147748c84a587,
  unpackLow 32768 60 6555 29 13 0x50e25274ab391641a465810b421af932f45820ba31b8738885a5cf5a9eed316a6db0e629a2c23fa9abccd298b3312e62e0dc59bca3062546c9ef1a8732ec6004d1a97ca71d45e58b4015302ece571d21b19222bf851d8aea967737ee5a94fd09d572d9c6034f679c832f745140d4a167b3f8665f4ae992a4303c65950519c162fcc64e0cb5973f3468781cbee977c7e1451fcb4c97a42fe04e0cb8f28712f42852cc1897af246a6358a6c96c52e945c98bcc96d0348a8b30060952c36a63dd0e5f17a62ace7b10c13148328103b1457d95d62044497cb3217d72de44e98b6492dc26b26938d9727672cae75d4e8012a333ba67e090394d024a06788e9da0c42c52d418afb13cf3a8a6e08cbb98e429cc585cc928b742a4036b880c11632f1854f4ad914a42a125814cd817752b5067896cc17f6344862dca6310f9383a77b4b8b0e4f28723facf8304d321a64ce493d9705311474f09ff981e2a3255d8b928c8615e2418cea5959028765914af517ec2c4a54dcb1598b04b3e5394b8719e02ca84a04dad941f2e2a559ccdc19be33986d6ccff9813319468e8baf8e7d242e4b90cb811bf38c26691ec813122ee65614d3093b82e307104b9e15ce3228b414a9b1bfb2f747340d1b97842dd073a4c399a6d32045edccf72356222e5534fa19b6c34fe6d54f5e1d4739346820c1e15fb2ca65e95cfa9aac2d2a54889e798732cbaa2a4ada96e12ca05628dcb9b273e1e7ebcdc095433fb06764be1a35d385e6934c8195f731d0711cf8c1832335a641cd1716f72f926461fd391c9350252e8a579689551a5e64c8f1d083d0a7ee4e051412334c644ceb097993b545e250e9916d28306978d0818184b865a4cf2617312a3269bcb2a981735cce118ba0151d2e34526d4a69a79232c6078d3897a02d92694cd41188734c0770526f988642787688cf816ff4d2e5730c599cbe2c406099bdd971d29084e34bcb1ab029dc58a0952260e2f3e5334efc9cac357068bccc49855498c5dc8b3e9d7a32fe54249391b41341e7308d701df13286649ca613cad25f84ba4a3395cf2f725c2cbdc2a8433d86cc4fa014562d725ce4b5e1c5d395a6facc739b31525a60ccbdc9b223e245f90e339ab42ba06170c7297782eb65a18b5aba0f2f965bc92f419fd27da63c8c109a442ea861d4d0f17f53a266584dce97e63fe65f30c1e1c2b3130665cbe99b1534106610cc8174d37946330c8ca2c2,
  unpackLow 32768 60 6555 42 12 0xef1979c2cee5d6cdb4973136765a8ceb89326334c5ecccd218a2332c7514c2613733ac27358cf31614391a6de4e6413fa2e325410cc51a9a334e8400be517282ada5494c9a12b92cd670d502519403c1664fcd4216d47f90531c9829930367450a09e195a547246448a5e1511365a4ba8c4a9a0d33f05a04d251b2f2ed86b2cd0e15593c284da4fa89dc03d588838c8f15302cba7380bb59ad2342e5640e501f0426d46f2d56b930233b05b752f817f7324c74ccb99172b6a965150a06162b295c6aecae893582c1c818cdcf18123586618ce9c95963cde52a4b201f5137aa68bcf0195a750447080bd31987302a43c8c3095792bda53a4a251a7a335870a8e091d4537dc5b28ce412512c8c5610b9e90cc35a4717de29141529dc6260c9193ea33a85f18c3715a236509150c17184b2e445770eba14ca30723690c8e9dde321a5d28f0296312d1e7d2c9851b7232de5bc8dd09af32aec7a9c831163853144cd4e5716423274659cd211ad630ec5980a29350a23e84390aa195792aa863bca3815432a005a20d9f17c84af656fce7f1ccd2c5668b4a6f13372152438ca8914692f166904bf41827260869b0b5216b52d3a72d0afe94b4354c67cd907972f228e57c892d992b36328d08df29b5a3336c474c3f8f9426ca490c96a13e531c258bcaf894ea28b45bb9032965032364e84c66982d27d4783cc551da2280e9048d5a957c333c5a8c8be180d30e2786cb7b96533676a6c03868df62d5c4b38c719a662d065a44e939a68253e449c57593a51c3e48f497d15582c4055649f214852e506254a38a1b62a7c5514c94182b3c5e4958dc49ca730ec7d24cf314392dbc7e9ce8a9aba2a1262490df98d433be5b04cc315aa279a6948fa6a7652d5064a4e4c9d2d3cce7b64c961a26324c6470c77983b318a68e5c9015192cae5f1499b1fc133366cccaa9989a3a905758eb11b84293e61d4b829a3136127154e8718162a245fa083017ec2e847200c3498a226927a6cdd29c162ee87284fd824f737945d68cc2155e379f0a10a37157e2a185f8ca3c15af32da626d201160736167108da49ad83046598cbf2988d4a284f38a859ae632946c3c8f7a23030a07414c9599242c8473849320e1a3c066950bc597c935406b98dc798a431726754cb6176174f25a10c3295ef29085bb4c849686479e73b0e8f1b5a432c5cb8aba161f29b44f94c7f17662b447ac4f601a3c380282b4c911c9337de5cc8c7c9f452f544b5cc6f9a2233da60a8d48164e30826e3cb6c998d2dc65e25f1413f12d545900a1f94c03430892cceb9678333e66e8adb17bd316c71cd01b9cc22ed2589cbf297a02f689844fa419b42af26818da29b9a47ba6c2478e10f52ac854b88c2193c381a68a0ca998de3ba2655cb7cb98628f87ae8d1a14a82ab286e8ba197b0330e7a9cf739ab1333262d4c721ab634b05b5d0b8980e34306820cd19aaf33846178d9d163b35106578cc81b5439386508ef719952bf86d9ccb31980326664ecd9515df311e6634cbfa29c,
  unpackLow 32768 60 6555 54 11 0x1a0930c4626cdd919a233e669d4de497093cae8340b6e9f20381a607cc2915d12a0e5360ddd1de936f26a5cc4196413fe65778ebf9bf2345662b4ca419362eca42c0b52a8bf2f0e61e8c8e14f13696683ce3318b534685bb5ac396741de445c8954137f2a605174a3f94612c1c5c50c12952132186bb8b3316d927985ac0b9a151c36d875ccb1c158833b4600cca61caf351063a490f187d28ac6e050591ae53c7a75b8bcd0f76362c689cf0119344a847710c091dc72a7c6170c7b1ad4325873c891396b236b26010ca6a4772f38e10cb04930b2b364e74c3017b12faa6688ee21ab837267490b479a4b32a26d70ebc989f371664e4e5b9556305266b0ae81986321a6930e4a1ab22f4ea560d829a892e6c65048889b6b31f845fc77b98b42aa0859035d1257243c4a98de99a5f329c5704e289799370854185668ebe210850f896f956b30cc5770b2312522874597cc481a7e35786b78d9715ea2eec6e34d8c961131dc4dbcaf397c42a64755894d1946319c5db09f795d72baa5078c5e9fb334b26ed4ca50e9a3b446bdca7694c3353e6470aa31b1a30945f40bf394ae2ed2623cd5e1bfe3a327facd35a6292ccae2209a192ec2b2a54c8ba41945280e5cc0d9a976232c858a0c1093a12ca46cdcb5a9cb734b263f0a8f989e3f527e70e409b6635cc5b28b33a26535505150bd61c1827a66f80d939fb52d207188eba1a6f2fde5dc49c89522522c5bbcf2816402eda817487d977b2e1476b4b8c9c862fde57e8ad238092c0e4b48a8f14d926a060e4cf41c5d34d857a0d7418df39a6643ce641b27331e612cdfa9a7b35ce656cce01d582cf28d18fbc9ac33e60840ca0b15f1317a5614aa49a21260e6354e6d193e32085b30d77972d322e6838c40246e30bc7210c55171134c49328d76a0cb31c46180b9e158130d66a05c111cc927c258bca281a0b321c6844e03153c35f2513cd80997e30a06ed0bba98c634107290be39b8629d077dceb0158d353e5814b3a1ad6395857e90121b4433528ec0abe93a540587c68b19995130185cc0b4498ac2db2838caf4197937b66d04dbc9a13360863a8c2916eb32d85be16759a516aac5878ee6168634645d90cdb1c9434886e50ad5970930505f98a40212a2be86750dbd93332b326ae8eaf13913e045c6ccaa97ef402e7d0d115138135224340ebd1f4932367184dfe14af38cc57754d81a06313c6ff0d0a174532f87304c0717242cbc55dcd6217a427c4dca4c7d12b1385c6c30de11a593d026ffcbda16682e767184bf099072d2e5a34ac99ae2264e6590f0a16a939085c40d1d167f387a7b3cef51dbd2c906af0991927f2da85eacc94133d2d7270ecbba2647375e4eccd521a682c7269b0cf498cf33586b6cd141a2832ec6125d8f991b2bd67f3cbfa17a428f05d14ba21b2039766788b071c3f2c5054dcf6e98013dd66e64bb49b452ecc5884a909ac9323664b4f6299e1362a6ac8cd01bb135ca73dce8013253332574ccd1965f46a06374d391d41335e6f58d86170432b86340cd799f032069b60cc1bae235e47898ce9146a31e463f0e091d2437467050cc91afc3a567304b751b762c4668f8c3215ba2f5c6d04c241bc32f705df8c7397c729686710bb619a330ee6320dda961f36785d94e5019873e346420ba797852d9266b0cb89a76341862a4cc198a23a426948baba1f0,
  unpackLow 32768 60 6555 65 10 0x2eac6308de8961a28d8573cb4f1cb423d46820bfd969e32a65fc8aa4196739c4708ccd310da2d526774df79dd53900527103b9bf224686b90d32164d2b5e8504e4b95ce331e6020cf59b972c487848c0899823f126a0cd2d1db74b945e3dc9e12f924fa5fa8b81170233826688bd99a02371e6ca8ccd1ac42f0870f0e5c1d1934dc63a4e349aa739b67278ada983a3a585f1ce019f6c431c5b611a31c3c388e6c2ccb29540318662b8b211543243e503d1be80002b8c5794943184c3528600ca7998ab2ccc4ff490f8b511fd43ba4a7893f629dc5688bed96362d325f4cc66966538d46ad8dbe98672b4e60b8d4d9a3927c0687ca5d990326166e90e08995d2e385a88ca0978d2fbe5d009db97a43704623ccf19cc628b46be8a631fe42fe273f4b6a13c834847604bc4170128326148ba69c713de66378ed197be3be05569d7a138d218e4e64add175b323c5b88c4b1b65330c66a8c879750311e6640dc79c84340a7a050f218033e407320b0f19d2299a582492b111a2e605198c7b98812f007104b539824348c7068aad9a43340455d0b541aac598064fca8296bf29965fb0c529e6034ea517495732de2f5042447f895002fc24dc4a1796bb2b665534a9d950332826474cc79969307e66fcdbe175532fa8474b5a98f52ed0585cf389b3f37d857bcbcda24b338e6c74e10149d2748758caca9aed367a58390421c32374c794488999fa33e63b4d1c4123f2eb864d8b241876385068a0ddd1dfa2e185fd8c5b9a733500eb089a3161428105ec0b6e14b132a46aacb3c17ba3afc588cb7c1895384057c8dd39602316250a0e159b3e29184bdd0681b3d28e45e1c8891b4636c05ef8b7818e1332c6c40b1414802db06084e80172533467054cd11b3d35e2775cd8b1de53c068eccc3d19c33bc055bcbf439d228bc5440ae417682f8c5dbcaba98843d046f74cd81d11370e62f0d9e9f67336e4c3cb161e9e2c3a665cc881b5635fc5a50d0a187a412c6364d9418c7394a5ce4852198b36ea7320eff172738e25ca8b2e1dbf39b66c78d7998ee39946f1134513bf28a87d68e9618f826106154d25171a30cc6690be29935353ee544c2a97ac34226a1110d99973514668ce84999d39606c6ca661aa1295c6934b7b9f1333ca7e109d2168030be6d48f9f9c363b346af8c5315e53e2277f8c9999a2380260f8f67a13c2eb462d8cfb96de3dc25c852a915f627469004fd61ba22af262d4bdc975b305c5de0b8b96283decdedca6d984035fc6478d0899ab38b0610cd8c94f22cc8675ce7399fe37325584c5e96ee337666748581be8351c6c14b6d90ac32d4723cceb128536546468fd394e935fe6814fe11ceb29e46850ebb1c852ab868a4e12222e2c606150f1d1a703a5e7b58ca518e130225fd0c4697033e946175d3d14ac2ca86278b1399fa348c738caea98d5392466d0cae19d835b069d8cca956d352e62fcc2f17af306c64f8c2918ed327c7974ece9b613a9c639ce5e9a0f31026464a6c98912ab06ebcd2718d535e66648e849aa537045bfca791925352468c0c4418bc329264acc83995d37c66a7cc3e23e2,
  unpackLow 32768 60 6555 75 9 0x339e6614f37179f397c6f38c1b183435e8666cd5594662d9669a49869e352f32526905e9b0f3f3a5d291d59c3933926164c3a9c6e396c4738c5c960533d27b2534084942a345b4899f18702f845d04a55a1ff2ba454f89f08a172716445091b122f29c04f48a1414602e3e5480c2d152c328a6990ab998c1388e68d0b109d4f321a52d0e471ae03a306208dbd95e638f84e48ccd96bf339c8238dbe1c1d395c57fcb1198f124e45b18bb99b0e30707e98c23b874274a6164e939cdb2f826328c48914f37544180b180c7026d240909c6130d23125b989ac95c738ae582cb3199a6363c6968b7d192d3a885dd8dc51b2c2e38653cfad17d73ebc69d4bf399cf210c5bf4c8017e82fa867a4b8e917d295a64f0be81a9338186564c0f9bcc2a544eaca591c835a2648208b394fc23e06020c2ca0f231a85f1886331702c4845709c4146d2cfe50a8c6417742a7257c4b6498df31366ba0de9992735d26090cd09b1c339458f0ab81c892c846b28bae99db3c30513cc4d195f33d668a8cd620292e6263b8ceb99212e3e645ca0599a129f85d9ca64987f32e86c28dd0179b30626778b6c96ee333663d0b6a9b7b2f2efd28ae39736275a55709a796a9328c591c9c8165433186500f2b99a930226948d27983036da8468ad09baf29ec62f0bed9b693c8c7978fc49d8736824b151ae9cf72f506dcca9994ed30646358def1b08410066dcc311bec2d1662b4b44a20033d26c4cb1b936935e86c20b951fc64b445d9cd13198e2ea25b09eb5151e33385a80b2e170035fa659ce709c3132387234ea31ee62f9a6b3ccaf190f3316646cd6f140b33cc64c0c51178e325e766ca2c9aa1386c5c08c8895fe41b07d80c1a18af360a689cccc9a202d586818b0c19f238e86504bc7972a2eee6974dae19f83892668cc83182f82e650b4a0696de30404d84aa39872364e6d80f0517cf316c63e8ef51c2431ac7e84c6d98cc27c86df8c5f9a2b307265eceba178c2c5e5dd8f2a16d539a6546cb831bee2dee8560b1f149649985b6ccb51b723baa8524c879c683a2a69552621a7b32967a84ddf975e2be669d8c1d18a42d94618ca911b672fb0e7a0c4f190c39bc67acba09b3231e063d4c8d97da30685db8ffe9dd13aa86d68b671cbb340e6f68b37a24f42504f40c6f18803cc263e4b591af834f862e0d5012503ac85174f041ced316e83e8d9295fe2e3682d8a7a1fd72fec7688f851d4f2f086b41029173e32806170d8719d3588c63e9b8c18912f165f7cc8199f92dfc680cc4a941636986bc4dd89a7a317a6774c721c5630c08000b9b1b242dd25be0ab61b7e2e7c6f1cdda981536046448fcc9b4a306269bccc31970329468f0ece16da393a6b4cf749a9436106aa4c2397fb2cd464c8c5697ea32de6034ca716aa35826318b2fa08b,
  unpackLow 32768 60 6555 84 8 0x34226ebcb2397af2d2c69d8cf31cfd32085bf4d4696ac39645fa0e3817472eae651ccfb9e5f3686a418b401ec63c0440fcc541aab1aa2505cc839cd837fa6ed47c92e6730465a8ce5ea03d2bca723cc74943e386635c8bbd8d2921264024a39964128e855b09ae15753b5a56bcbb2968937726028d371d7c34aa77c4d6b183e45b479d4ccc9aee31b26ce4b5c190c2d726654f919c4c3a065ff8d74a5f330946184d86184420266d3cbf2994f2a8c52c4a45173d39006870dd999822d8a59ac9bc95952a9061049ed1b343302f4509b3983d2d625a00a2e97ef30a85908a771d8f36dc6368c5c1b8d3ede6b70d2da21c3d3a4ffcbcf1d902b8a5238eff96a62cf065f0b9f183935d07188d02228d219c525cd991f7737a070a4b289a9c393e4800acd96f2336468d8f8f92d130d47558a781926314e534cbaf19333b8cdf5894d9aa323f04d1cb3a963932ea52aca281b00347c62c4c651c2638d25d04db49792310a5bf4f901a18338653a0e7a949636a8582d2f21ac323d674aca8615983ca25054e061721276677a90cf9d4a40806ad0ba6b1093d8058d8d139f1c2bd2600099914d335de4ce0c3c898e21b24c8898c136b2b684d5ca6797d7344a4cfcb411d8e2ec6639885a9bc92eba6530a5919d234924c3c7b81c4533206858e659b38344a6a290ad191529a08c24ba3175c2b5268c094c1ade32e24c58c399e5933d886d13649600214e60689d49c9043c44830bc49b822e7c7398e19a23e38f85d3c9fb93932c566894bc4b1fb3f9657e8cf098ad31d66954db81831374c6090d9594cf35b463f8cb2187d332c6cb4cae9a2636a87104de79c8930e86284c4c9779421a5270eff1cb941225608fc89b312f9e536cd7e18502e707954e1598dd28ea7118f2f1bb831b25ad4ff8188035da696cd0118fc35610240b4f97642ec654b496997c42d4a65c4c8c978132b45728d9e182c29fe8175066145534ce6490f631451314a4d9ca0f1b3e31e05bdcaa918192aea81c8dd7142635226eb4be61be933805278cde1c50243c5a0c9069aca31288544cd9a27626a85eac7c097d9453c6e18c41162b35f071d4d4e9abd47c67329c089397314465d4c0c18f92e8467e4b7198be2b126318c241acc370269a0bc69a293a426914b8c1894363a4c84a959716313e67d4eb79c3c37a26fc8b6018e32df28174a76177f341e7b0cd2b99a035126aa4dc197b039566928a1719172ff662f8b3d96a530426320c3f19a235486914be09b7a,
  unpackLow 32768 60 6555 92 7 0x31ca6710d1b997a348e5460b2b981c2e3450d8e0613d5296e6d24dda9ab6326833b4ce69c8234ba6b18aef2164337655a4b9498c62d485330b109a5a36265f50cb698d7310a6354f0416602d5a4b10b52181f3a706c6cbfe9bf833def17ca7e16e62bbe5174b23979129a05934bc51fa033906608c8a19f2321067ecc2999e831786bc4f1915fe39e071e4c3e1acf2cea6648b6794332efe5a08c551af92e805e34a9618c1384672bcb57990f2cb04a98ae11bab52e2592081b196632e06fa8ae39cc931be519cc0e38692b96434c9b0144229ba4a449bd143f2cd85404a33192833ae6be0be31a5e34a0643cca918b62f185c04d8c9b59384e63a8dcd98113a7e63d0cee97b82ee688c8bd59aac387c4dc0d799c552304601cd00191f351068a8c4037882f72637cd849f492e9a6a60dd6180e35244610c850ae626b641a4a0d121a25e25830abe96343c62400c8a5978c35fe6590d2c19e2404c7584c5a9f28359a57ecd1e1b8b311e6498e1218d424bc5e68e129af246da6c9d1f9989535526664d9c99853b1a6698cd393a8288c5c111d584ec3206705082695a134a260f487a990d23dc56c088f8a8d28104b189fd13fb23385584bec143a2edc5754b799c5c2fa661ecd6318892dc87410e4e1a8b39b46da8fc396e6362a77d4a271af82ad068c8ccf964a2c74758c9e61d752b3a6e60c9c1b49394e5bc4a8697633a9c8bf4f02982b2d765308b6b1ea128a28300b909bfb2f229468f229691360a57b0c143c9a2d104e20aa896252c4053a0d6a97e233025c38cd01dd630b863e4abd952330a8679882118af2e224f68daa194c36dc6cf0f2a9c0f317444ccc7597b02eb68700b409adf30de769cf60999d40a86100bae986d39065eb8d48a10b30e05f84c0293972c9c72e0d181760379662f8b8597e0353e5ea1cf7929e37ce58b095214c13202650ccae16a332ce7100cbd9944341c6ffcd591b3134e46694c6198d137f67b54d2a9a732b446ad8d9915282a5877d4dd0191a39b85d1ce8d17b22be46e90b4d18e82d0a583ceea13e333187324db49b063c4859a4cdc9980323e6cd0c61984635d46040ccb970b31a86f28c0d1e5e,
  unpackLow 32768 60 6555 99 6 0x34f071fcdcd97ea303e660cf441d33317867fcd9819643696586cb5798c132ae77ecafa99dc35425d150121bd736ae6430b11122a32b85de8d4c95a1325c57192ec858925345d90690167632fc689c9809d942e94544c7e80cde1f984b7894d124b2a7655a0ae5970827365a34c4c997e2b6063e8efa144d2eac4c7cd52164e36087aecabf154b2af26c8cc27a3112baa7500ae7905536448658b8417d72b9c8cd10281a03284466ecc76167431f072b0b21172e38646310c859863253a5c1cc3e98c334b07144ab4961d42ee5badc7513d625a05be8a471a392db05e0cd051a122f545e38b099d4c29ea6078ba696c232a064d8b7018a534f26fbcbae9e323b806474e6a15b43de45160e269a88328c8248958a0e926407328daf97e63ec67448a8b950e32765fb4e6a27f732d0766499392da351c76f90439b312758694cbb7985c36ea64a5b24938423f85edce2796db2f486230d6496ab305e67d8c5b1d0932aa6374e6818e62f066a38efc1dd93712740cb4b1a86300e6aacf5018322c385414b6e1b712d04533ca47a58237c08c9ccac98c02f7e6900bd415eb3b265660f1b973327ac8c813711a0d3a225a7ca6b15462bd65904dd7b7a02f325264ae599ff35426378dc418aa32587554d441dbb35a46e74e769b9c346a7b18c969c442b7667fcc42180c36be7450c4019263c145134da09b3c368078fce2a97d2398056c4e6d9b0630105efce6717a935085c9d526195728067078d1918502fe06e58d2097ea36ba5ee8e1b1b1f38c70170bbc973f32a665d0b899bea31887310c1798ef309c633cd5899bd39986f88d8e1255372c68f8bc2189c2ae462fce6f98192fda8038d2b9a9632865dd8af898d52e1a6370c2719c22efe643ce6c169e2e1867a0e0c96b5397a5e6cdab99a836ae623cc1e19c23100623cc3f172634006860c952261,
  unpackLow 32768 60 6555 105 5 0x38566f70bd519ef2d4c5faccf4236e39326818b629a3f2e666330d0a16a538145728e2d979038be521cc10248d3a806d14f24186c264866d0b02181029f44ef0db91a0a3c4457851ff9474371e56a4a7a93152de45bbc99c9c562830e5b0a781df231d85238b181a1b2fcc4dfcb5c1e24336a64e8b5c9a1b378a69f0c959a7b2f0c613cdd31ade3a525eece50948723787534ba197743e6888dcbd119bf3da647310df20d928bc671cd1d1d5636dc660895930672a686058e1c267e42727670de0201c3dae560893a8b9822ae4a68a5591e827a85c60c7e16b12f724b2898c99672fc26740bc298ac34b059fcb8c19262f305f28eaa19d337926584e09160837b46d4cdfe9a5d34486c94f499bc738a467b8f2b178d37e871dcbd61ba23aa060e8b849ba634729b84b6c95d036205dfcbcc15173c6e6630e0d1c6134a85ed8d4e19fb7d28502c9d697e429b4645caf518b8381669dcee318333c1668c0d0c9b5f2ddc5e28fbe9e49315663e0b4e9f7a37cc6600cb6a1fd35da58b8c6b9a1530805bd4e5098b133587020d1f9c1a3898636ce7d1a3f3b7469f91c1969739d85b80f189de233e06ef0cc818082f0662d8e4b9b67338109a8bac97c82c625f2caf317e635526814e6c1aa73cee6934d101664311e59ccaf19a5f359254f8a73976937a06454cf69a642d706154993988634626274ce6194d34106bf0cf0982e2b186fd0a58966b30827300d30192631aa62b4b2d99c02fba4cc8c1999c639725e74b8b9ae530466270c4c97713a706fd8b891abe,
  unpackLow 32768 60 6555 110 4 0x333e6218c611bcc31086634b9f16693b0472a4a531a9730d66cd0c2818793e1e7458e2e18302ed65b40e7319852f788a30d8b9c472bdc5ef8bb2174e49ca6ab8d5b97c138507090bea2647374e5898cea1869350a5890da69a202d306eb8ca397f537f46179dc612de33267244a6e940a2ffe6394c35977f385a7068b22960f39545680d4c995236d06200d459e1a35ee6608a9f940b30666e70f2d1963296637b0a1d98653d964648f2315d12d5664cccd417022de8569cb251cbe31046450f46983237bc727d46899833448657cbad98432abe6748eaf37e2353e4c58b0f956e362065d8dff9a0433e66c1cd8295692f50700cf48965035b2679cb1517a331a674c8aab9d793f085904ab218ee3dd06274ec6943f3aa456ecf12177933fa5b84da59d692a4a6e50add933934ba92a0a96a57a31ea6174cf29a53311872d8c77185f33805f4cfbb1a614b346199beb962932d86700b5919cc2b90637cc5998a5337a609cac2993c376071ecb959d4032367fdcdca1b8433186354c1018f02c0077d4c5a9a4838a86cbcc5e17ce33046220b7398192f585a98f35187c2a266f1ccb9984d3c4c6f2cbe918f4334c60d4be917f735e6636cc3f1a4231346478d2a225a,
  unpackLow 32768 60 6555 114 3 0x2d9e5894ba317852e5862e0ca498f33e207864eca1a7231207770f031efd33545ef8c581560291276710619449246e7bc4bef954d30865c8cdd82310358861c8c9f978e315662e0cda16e24440621cab596eb2c305d0d11e188243705dc4b2d18d72a646638ce036c240d05c8cb099784332866f0e5619202eca6518d7217942c606d84d17948230bc6650d2319d431005b20eb5993b2c4258e0c24965239867370be31a8339726184c32194f2b58664ceed1dad33d66644c639b553cc67cd4e2818d132ea9a48ca49843316e6804c05bf1b2b005a9894a1596328e6188b85144e306865ecd319aca31a0718cc50193d384a6194b121805364069d8c3e989237187124bfc1a152c4a5e2c9521aef357a7948d2c1b873f1e6898c2b96e32d026bd0c8d987c35ce5ff4d32180d39f85f54c35959d395862ecc3d977e394c5a60b4f17e832206db8c7798ce34366980d0521ff,
  unpackLow 32768 60 6555 117 2 0x31487084a849bb83c4a5b94cde98af33d854e491c244c2e4c61b1031988f2f2278d0ab49dd22bb07c60ba795cf2e4064d4d4c176f2efc84acd1919022c3071710131a7b2bcc7260bca9c7f33444c7ce23a3482f5265d0d7b9efb329a7208ca51b8030f66b8ccd317b54d3c631dc2f983239426540ca69b072f4a6c38d51988a32f466b8b7618f837e46568c0c9aeb3afa6448da69c1e2ec46b14c3c145038e2582cbff9c4e347c58a4d5d1ac834d06d14cea969b375c65c112f9a402fe46e2cc149a343a8c60c8c371a693a40614cc79196237865bd0cb2994331286880d68225c,
  unpackLow 32768 60 6555 119 1 0x33f660d0d221ceb39647430c85943e39fc6588c269cb5343069e0d2598f635806ed0c681b16311a5538c209935316265ecbe51a693b166898afc18fc30867174c3c9bae30fc5cb4dff962335cc6930d019516371c59fcb6a17d43c9a5a6ccc1994733b45f40ce318b62b9a6560d57a26a]
private def d0 : shiftOkT pts D T 2000000 0 = true := by decide +kernel
private def d1 : shiftOkT pts D T 2000000 1 = true := by decide +kernel
private def d2 : shiftOkT pts D T 2000000 2 = true := by decide +kernel
private def d3 : shiftOkT pts D T 2000000 3 = true := by decide +kernel
private def d4 : shiftOkT pts D T 2000000 4 = true := by decide +kernel
private def d5 : shiftOkT pts D T 2000000 5 = true := by decide +kernel
private def d6 : shiftOkT pts D T 2000000 6 = true := by decide +kernel
private def d7 : shiftOkT pts D T 2000000 7 = true := by decide +kernel
private def d8 : shiftOkT pts D T 2000000 8 = true := by decide +kernel
private def d9 : shiftOkT pts D T 2000000 9 = true := by decide +kernel
private def d10 : shiftOkT pts D T 2000000 10 = true := by decide +kernel
private def d11 : shiftOkT pts D T 2000000 11 = true := by decide +kernel
private def tOk : transfersOk pts T 2000000 = true := by decide +kernel
private def lOk : shapeOk pts 5120 60 L = true := by decide +kernel
private def s0 : sliceOk pts D 5120 6555 60 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 5120 6555 60 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 5120 6555 60 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x031a7f7 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_ofT _ pts D T _ _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) tOk lOk s0 s1 s2 ψ hψ hmask
end Mask31A7F7

namespace Mask31D57F
private def pts : List Nat := [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 15, 16, 20, 21]
private def D : ShiftData := [
  (unpackInts 65536 21799 81 0x552f54720002000000000000000000000000000000005530549c2f80000354fd55d50002000000000000000000000000000055364b680002537c58c100000003551f52f3000200000000000000000000000054e755de5285a0b20004555a52b6000255496c960002548140e0000200000000000000000000000070c2000100004f2c0001551b546d641b000300000000000000005beb00010000000000005525558064830003553d54c544030003000000000000000000000000000054be268f00025570540980490003549856733524000300000000000000002c4500010000532a834b000255bc2941000255ad6889000255d96be10002000054310001481900010000523000014506000179a20001875800013ab200015b820001,
   unpackInts 131072 34363 81 0x218950c68f0c20001a19690cecf63c00018000000000000000000000000000000000219810c5ceb140001a18890c3284c810420001000000000000000000000000000000000010ce287d111830000d0c9c866303ae0000d0cdcf359000121955cbf40002432eb5590000485f570df00009097415c0000100000000000004332bc7cc0004861a5f6c000090cc200df000121a4427180002432fbb290000420920000b6e60000200000000000010c788643433b21fb9e23e0005431ea18dd10e67f500c718001400000000000000005b93c000100000000000000000432c21dc90f68f0ee00022191d078e94f50d94000100000bfad0000ba4cc0002000000000000000000000430ba2671d6d4000340eb28494330c00036e1e800060a0a00010000000011dde18b000010000000000000459e3cdbc0004f8bc0000838c80002000000003cd500002187700008000000000000,
   unpackTri 131072 9 0 9 0xafc698ababf1665eaf58b57db3a67aa06b4fb45541541dadb6f06b79fe22b3a5db11753a9e2c6aee67edeac02d54155d82bed0f11a8f9ecac8545437610837ddbc9258cd1ee0933ad32ed52512ce88d11da63a9cc7390e94bdc4ee265a2af3f),
  (unpackInts 65536 23920 81 0x5d5a5d1100025ddb5ce1724a00030000000000000000000000005d95000100005d745d6c798b00035da15d6c499e0003000000000000000000005c1dc27c00025d77c5d500025d5e5f0800025c7061bb00025d715d235cca000300000000000000005d542b9900025d01bb4100025d7810c900025d6f9f6000025d8f5d725fcf00035d895bf55de40003000000000000b90700015e0502aa0002606900015da35c1a00025f645ba000025d6b5c5d5f0e00035d6c5e7e5b6e000300000000c33c0001b9ea0001979100015ab100015a245f1a00025c915f1d00025d1a5b7700025b6c5d5900020000000000011be200015b3500011e9b00015ff000015b5a00016218000162f800015f490001,
   unpackInts 65536 29592 81 0x739c739c73af737f71fef90100067397770d831016c400047374729b0b820003735568ff0002736767d0000273718ecd000273f85fe800027344205b000200000000738e730a11ae00036f6f60921115000363100001268a0001688f0001690500019f0e0001000000000000736a7383728e70a872fae85b000672fb06b1000273ab197f0002731c00000002743a0a9d0002739dbdf90002000000000000000005e70001cdb9000109f100011e570001101d0001000000000000000000007380737b739873dc051a00057390738a736e719de206000500000000000000000000000000000000739573f073840515000473bf7439763de21b000400000000000000000000000000000000742e73d30519000371c16f80e21a0003000000000000000071eee2170002000000000000744c051e0002000000000000000005210001e2070001000000000000,
   unpackTri 131072 9 0 9 0xafc878732bf22c6795a06551a5283ea75b1bff555f5425a8b813ce79d3e2bf13665b181690d14d47a70caafbeaff2da6da533345d69c40ce1795f6d4b24b2ed471b2ef3b38409c23ce1995f710c4cc2c863776471538789c4a4df96703aafbb),
  (unpackInts 65536 28863 81 0x71dc6ffd00020000000000000000000000000000000070cd70c903d4000370ac6f4e6edd00030000000000000000000000000000000070d370dac73c00030000000000000000000000000000712ce8c1000270fa72fb70de000371027183116a000370c770fd709400030000000000000000000070de072200026ee47074000270b37144700c0489000470d870bb71230003716571b4000200000000000000006fc96f5f029900036f4f7023000270c470cb098700036f696e970002719f71e300026fe5705600020000000000000000000000000000000000006fce3936000200000000000070fc165600026f7b000170da17230002ceb2000104f80001000000000000000000016f1a0001118100016b23000171d6000170130001000010ba0001702c0001,
   unpackInts 65536 28670 81 0x700b6fe64839000370016feb7068700070256f6402ff000770276f8a443500037083701a57f500030000000000000000000000006fe46f1f41ec00036feb70756fb86fa26e65018700066ff46f4b6d366f19700fde89000600000000000000000000000000006fa33ddd00026f4d3b7000026f515d4300020000000000000000000000000000707f6fce70436eae01800005708f71af70216e8ede770005000000000000000000000000000000006f8a6f076eab01800004702215af0002701470e084c700037118703c6d40de78000470ad8fac0002706e6c54de75000300000000000000006fffbfad00026f5b4eac00027213748701700003bc68000100002b60000100000000000000006fba1ee100020000712f000000023bd100016d8cea8a000250160001000000000000000041590001447400010195000186ff0001de7d0001000000001b3c000100000000,
   unpackTri 131072 9 0 9 0xafc194532bed6795b59d257e440f6e70e7403e57e34fa4a70551b7c9c392bf0a591b3857a3efce18670d4afc3c5017530330f7d4c0b62de0de910913430a4a1c51b2c1dd5e3a98ebe02215f9119c49c55d676e702138659bfc5e32e85c0afc5),
  (unpackInts 32768 10162 100 0x27a84f86775000180000000000000000000000000000000004ec4833400127e04f5680a400180000000000000000000000000000028c64d58da78001a6224b9000093d9a7c24edc9c895e800050000000000000000000000000027a9503097ce7d7800400009ee53c5a7235f4800113dfa9245f4e000c000000000000000000000050c6901c001273949a95b34001a70200029f0543080024f709e68daf000300000000000000000009e7540356f300069e3516500024f0cee4000127c53c1a000800027e35cba00080000000000000013f227ac00049e057cb80024f6ea48c00127593c14000902a80014f429d580000003511ea468001000000000001445951f00049c18000800000009dbc7608002000090ca79780024efe00040000000667200040000a3900030788000a39d0002edb4000a7567d7a00096ea00015182c74c0010000536000042c800013990000471880014f9400059338001561c0006c578001506000054660001,
   unpackInts 65536 29553 100 0x73727348d5f700037343735275d0e1ee000473707344736074c5e2610005736e73337140000000040000000000000000000000000000737e74ebe05a0003735871ec01220003737a7375739974ccdfaa000500000000000000000000000000000000736e74b17437856de00b000572ace1be0002734473226614e0b70004735572ece70400030000000000000000000000000000000072af731787e2df04000473b27311e2620003735573d7762de76c0004727b6d2de0ba000372cadd3500020000000000007390d21b00020000737d737ae70500037378730b750a718adf05000571450bb800027370c96a000273487603e05100036756e0c40002db3600010000000000000000737475410a1c000373d574a8773fe5c20004739683d1e02f000372fad9da00027629e34c000209490001000000000000000000007390d3c00002758f675ce4b800038e1dde4c0002cc3800016aecde800002dba400010000000000000000000074090d9800020000df4a0001f1720001e269000100000000000000000000000000760001e53b0001e2c60001e39200010000000000000000e929000100000000,
   unpackTri 131072 10 0 10 0x2ba1eafc4af0b9ac44f33d5f1922ac96bc4e3255de129ed9124ce406c40eadd48ea552a6e69233a1194e1abcd2690143b494de4d8027fab328457df5adbe823349c6943cd0c0e5a8b49e457e3cf8aa130d2c00994a5d7b269f327c6a7beab9c65deb272e99244f4ea79db4d089cac4128a570aafc3),
  (unpackInts 32768 13062 64 0xcbe19ef80020000000000000000000000000000000000000000000000000000000000006614cb08061000365c6c0e00010000000000000000000667e0000001338c4fda0009c5e80010000000000000000000c0b01ef800266169b4c001000065ed218c001330162560008000000000000001982bbde00051c14000800065ce3c1000132620002000000038700002c078000800065b0cc3c00100006470d8040012263000200000000000549400049040001675a0005603000102dc000593a8001,
   unpackInts 131072 31697 64 0x3e60c3f2c00047bc372d800008000000000000000000000000000001ef781b4a000200000000000000000000000000000000003de61ef60048e00033de79edb4f74a0d6f00021ee4432de0002068c00004f86c298900013bc4800021e25000080000000000003daa9ed7c1bc000033e0782bc000047bd23dd5866c00006000009488000400007bd23e473a3cc000600003de28693c00047b9c045900008f7280d6100011ef589d220002066c80004000000000000000021ce00001000006260000240d200008000000000000000000000f714f4050001040d4000200000000800000000000070b10000400000000,
   unpackTri 131072 8 0 8 0x57e2af1d15f9145478c84abeb212cb62db8ba02bf23705f450b9c64cd9cd5f77ba8a9b1054ef2740f4a7357e35596f502d37d498d2cac7182e8ac3ca043c4216fa374b8e9c4fd404df8a2afc6),
  (unpackInts 65536 29920 49 0x74a7821700020000751374cb0002000000000000000074e1ab670002750f00000002000074aa759700020000000000006943000174bf843c000200000000501000010000000084d60001000000007fd10001748878e2000200000000000000005838000100000000a6a1000176fc0001,
   unpackInts 131072 40364 49 0x27689c8b400024ec841970000400000000000000000000000000000000000000000000000000000000000276ad3b6d0c4c0001c491000029d67149480008000032e7000080000000000004f0b3e73400049da381e6800093bd50c3400012779847a8000279bc8000400000000000038f4800020000844d8000400000001000000000000000004ee08e6dc0004fe6e0000800000000000011d18000400000000,
   unpackTri 131072 7 0 7 0x57e4653395f91463bea602bf1e398d25e79c0d2bf1a29fd737e935f5a0693cdd3f1e4b44c9bf69b6b958d57e4573aba981ca3d9c2f4587e6a58afb8),
  (unpackInts 32768 7390 100 0xe629d082c1e000c00000000000000000000000000000000000003afe7af8b1f0003000000000000000000000000000000389c66fc0011cb7398e7210b60800439d27084e9a99fc3c7e0014000000000000000000000000007438d5d00023a6072fceadadeb000872ace4a9cd03ac00010e6a1d0040fa000c0000000000000000000000391c59f00011c6f3ae028d0001a11a4d0a0008e451c74000474b8da89d4f00060000000000000000000ea0945700047380e7134dc00067504e588b92000675c925c800239c079940011b73000200000000000000073aaa78000237f080300011d1f3e2e0008e8012b900047388cba00023bf60c9400100000000000000000003256000492a800100000004ea81ae94470000ce5c9c2f0004724912e80023a906254001000000000000e5315bf000490f40009c3300025fac0009e2200026d41b0b8002a39e0004eb580010000300c000a1a6000254dc0009a9600027fe4000b5ac00020000dec000128c80004d468001,
   unpackInts 65536 29953 100 0x750c74c4de5b0003744c748c07e4000375540102000200000000000000000000000000000000750574ef751273c37569e3bd000674ff74fa7610764206930005000000000000000000000000000000000000752875bb75a96e9b7bf4e2f3000674e7735f74980683000474fd756271bb760906a1000574e97509750a06cc000400000000000000000000000000007548756a71c8779ee35a0005753874e375b87825068e000575177559746d08e40004763176f2065f0003752b731d758a08dd000474e1750303dc0003000076b9067f00020000000000007461733477bc04d20004000074c572dd7698e3a4000474ff760272d1087e000473f47397017a00037315752d06820003755c09e900020000000000000000745dd9a20002745411d30002717d778ce58a0003751c079a00020c5d00017560042c000200000000755b75ca081700030000000074807d2d0000000374e3185c000273d4e10400021c620001e29d000106a5000100000000000000000000760f0a85000200007b89045800020805000106980001000000000000000000000000e8a50001059b00010980000106b90001000000000000000002b5000100000000,
   unpackTri 131072 10 0 10 0x2bcbe8d5caf289e1bcdd195f4128769a70ce36d5f37d43999f6cdc12714cafbc9bbecea4a69a337ab99be2bf0240b131a69c9c4f73e79834aa257e45c0e67591376d96ab4de32ada9244557c54c6fa781f38029f804f69264c55eb28fdbabf1a648740869c29cc34a537f33a79fb34b612514cafb6),
  (unpackInts 65536 29944 100 0x718b742a0002000000000000000000000000000000000000753f4bdc000274fd73b0746d746e00040000000000000000000000000000000074a8755066d90003750b7474b263000370fb76720002000000000000000000000000000074aea1b9000275307474808a000374f574ab858200037574756f757c6fc00004000000000000000000000000746e9be6000275e276d77841000374e6750274803ea30004735e777787ad000374d3754c754d727500040000000000000000000074fa75db000274af74d637dd0003751678cc000274d874048d650003760b3e400002749c6a2900020000000000000000751f38fe0002789c7b0d00027426ab3c0002755373587cc3000372c6719e74770003a44e000174377764000200000000000073e97588000200006e4d735c00020000000072a5473c000200000000000000000000797a000100009cdf00014d83000100007cfc00010000000174ab696000020000a337000185bd00014ba6000173d30001807a00018c5700014af5000166960001703d000177d80001,
   unpackInts 131072 31696 100 0x7bc83def1f11da5cc00043ded1ef58f7527da63c9f39758000c7bd13ddc1ef4cf77c07fe00029ef24f68276b33ad337f98000a000000000000000000000000000000f7747b203e2c1f1b1b4bc00053de21eea0ff5276e8750d80014f7dc7bf23df69f130fc9678ab06e30001c0000000000000000000000000000000000f7f67c91770a8000cf8567baa3dc604ff800087bf43dee1ef5cfa4677bd077e00018f95a80403f3436a200008000000000000000000000000000000f70c7fcc3e9e3aa3c00087bcf3dec1eac9d32800043e0e1f078f8f675e4070d800140000000000000000000000000000000000fabc7b993ed03705000087e523c293a8b000067abc3d6f3d6b800067c1523c880008f7527abd3bcf83260000879f13c20034a000067a576fba0000800000000000000000f634dd2900011ef34ace200023e839fbb5ec4400033dcc1eeb8365800033de59f049b05000033b848344000040000000000000000000003db40000000047b361bbb80008e9cae9f400010f2bc00027ca97e6e000089cf600013d153a35c0004000000000000000007bdb665800008000012240000950e00002fc8f00008000000000000000000000000110af0000bbfcc0002ea7c0000ba97c00020e8a0000800000000000073fa8000400000000,
   unpackTri 131072 10 0 10 0x2be7abc0eafbfa116cc7fd5f170f679b694a8655ed5404c9cac493ea65e0afb09be5c9752797532db9bdaab922731536d09dedce5a670cb3ec057d8e86d5ff29b9d39e47c5a7f500d108757e45174780d90095e02f677822a2f981f68f0ab83a1973345c91374ef8668f7563591204f199718eafac),
  (unpackInts 32768 7939 81 0x1f903d02897c0018000000000000000000000000000001e35322e0008000000000000000000000000000000f429f2c0000000cfac20f600047ba1069000200000000000000000000000fa59b6f00047bf4f451f9692f20010f4d97f100047eb0e048002000000000000000000066dc0009f0b3c340008f931e30d638000cfac9b0800047d58eae80020000000000000003bbed8e80011ecb44420008d5980013d647c76d8c80033e56a29c0011f30290e0008000000000007130000abc400027acef3080023d9e78f8001000039220004000000000008cc0000ff9f000200000001d4700020000f812a24000476b400080004f7a0004000000002d00004bff80013b4e00078498001364e00052460001,
   unpackInts 65536 30915 81 0x78cd78d377d50aed000478c67880e447000378c778ef78bd778a0eba000578cb788678177936e36b000500000000000000000000000078d17898d6ae000378b9c394000278ae791f7bfa00b900047890793377b009ae0004000000000000000000000000786477e716c80003785bea630002789877e17a2fe0d800040000000000000000000000000000000078d677dd0eb600037a4d7808e7ae0003797276c3058c000378c4789de51900030000000000007906dd1d00020000e422000177590231000278f007e5000277ffb7ec000279b5eae70002000000000000000000007bde1c390002c665000177bc089800020a02000178dfcdeb0002b65600010000000000000000e3e00001000000000c9e0001d97000010000000000000000000078c1ecd500020ba50001e278000100000001000000000000e167000100000000,
   unpackTri 131072 9 0 9 0xaf9d9cee2bf2268eb63cb57ded1296ec05593657d450b1a3852e559a9d22befa4e1f36a9a4e7c5a427ff8ae5d9bd25d75ae1a3373a9062d9bbd5f91d48663c9d747a558f31a6c3cdd01355f833b5da2dcc68566697a10c99d53cdb65038af62),
  (unpackInts 65536 28745 64 0x703e7000708500030000000000000000000000000000704e150700020000000000000000000000000000702d700271360003704416460002703c6f3b6fed000300000000000000000000719570670002700470e7d7fd0003704e70966f92000370706e106f40000300000000000000007026701d00026ffd185c00027072701c00026e0b72ea0002705f70e6000200000000000021e200010000702f9bf10002094c0001000000010000000000006f720001a14a00016fb000016fc1000175eb0001709ed55c0002713500010000000000000000000000000000000096e80001,
   unpackInts 65536 28286 64 0x6e903aad00026ef96ea96fd3000000046e836e8a6ee36ec36d5bdcf700060000000000000000000000006e7d112c00026ed54f0600026e8984ef00020000000000000000000000006e366e696ee0000000046f9e6e116e786d89dcfb000500000000000000000000000000006e126e86000200036e13725500026ed46ea16d10dcf700046e1412f600026eb66a42dcf000030000000000000000290d00016f930000000200004bac00016c7dec7900027fb1000100000000000014fa000100000003000171820001dcfe000100000000000000006ecccd6f0002000014e20001000000000000c5f4000100000000,
   unpackTri 131072 8 0 8 0x57e351f215f91386f7ec8abf0a70f93e679c3aabeca70c16b589c39ce1595f89768c84c66e2429994f5a457e44e1ff6bc938729c3fce039d6d0afc3ea605b7dfa9816982ea605cb5ac2be9caf),
  (unpackInts 65536 20938 64 0x51c75166517000030000000000000000000000000000522b5bfd5246000351cc51ce5c060003000000000000000000000000000000005208506e000200000000000000000000519a64ab000251ce51da51612e76000444ac9c81000251f9533844160003000000000000000051e051813ef200035229464c000200004e094e7300025589527300020000000000002df0000151ac00010000524100017129000151523c280002000000000000000098260001000049d200010000000000000000b9b5000100000000000000000000000154f10001,
   unpackInts 65536 30123 64 0x75dc75e2594c0ded00040000752e752e77417657e426000500000000000000000000000075aac5c200027434746b52700b7e000475e874c875d4e3d2000400000000000000000000000000007557f1f900020000000000000000000000000000759e55c20ec6000375717654dfb7000375c011e2000275bb7609ed4c00037621e422000200000000000000003a7d11630002d7b1000175cd10b4000200000001e1920001000000000000000075da0d65000200000486000175dae5670002d7c900010000000000000000bf990001ea78000123e70001d9bd0001000000001192000100000000,
   unpackTri 131072 8 0 8 0x57e34fd555cdfd4c0c152abf0667cd2485c58bab55e67ff37bb877bcff795f2d13109fdb7530289911a9854e34c38e69e51a28aaa6563c69326afc893103d3caa9231d91a922551fe724cafa6),
  (unpackInts 65536 22442 64 0x57a058fd0002000000000000000000000000000057ae57ad18ce000357ba58d80002000000000000000000000000000057ce54370002000000000000000000000000000057a506e700025791566535530003571e569e00020000000000000000574f4690000257975c15000257ad57c000025773a7d0000257cc481300020000000000005e7400010000d80a00010000000057a458890002000000005ad4000158d90001574e50b40002000058c9000100004b96000100005a3c0001566900010000033e0001561d00010000000158d700010000,
   unpackInts 65536 28291 64 0x6e946eafdd0f00036e8f6e2a046a00036e7b7157e47800030000000000000000000000006e76cae900026e45c66400026e8a6ec06df8d7b300040000000000000000000000006eb2a68900026e7d6fa0d514000300000000000000000000000000006e1d000000026fded60700026e7f018d00026e77c0a300026eb06e4ad93e00030000000000000000ad1a00016ea9db3400020bf600010000beab000100000000000000006e79d6eb00020000dcec00016f68e28d0002024a00010000000000000000d2680001bc880001d65f0001f149000100000000e36c000100000000,
   unpackTri 131072 8 0 8 0x57e1416f95f8544a9b3a7abf2245191e68ceb9abf0e7e5f46dea709b98c95955d428c141407369723a29b57e2ce25650bd3e359e644f60e9270ade8c35fd2a9df3b32330ac32b0db6aa00afc8)]
private def L : List (List (Nat × List Nat)) := [
  unpackLow 262144 48 74321 0 15 0xc5814e22e42cf1344627fc0d33730080c6d83a649003846b5d23ab3d72cdd793e1966fbc51c7115be4097d1e0c43b2926803db96c8e63d141071e403fcfb183e16a600a3ff3eb9dd2afb4e0823551cd6de2f3a52da041de4ba0d3c4dcf873a17e51f5841a4aafca3437ce4a833df533d83cae5090237408f851c89c4b8fa33c30ed7839068d9203b24ce1b03cd090f933e1a347b62ea8cf4a33f274ec0a4dda4fa733bbe0cd873e1a7299539364dadc40f14d8ba40f30fc9e40bb4f84bd5204ca5c371f10d5d34eed16ce3c254f865d16c0e69741a1cfba039d6504f03e1d73a7d4aa4938573cc48dbba3e1628ffc5442510e5ac908f85fae436b1113b598f86ad0448ea6a3e19f43ad3e17e1808,
  unpackLow 262144 48 74321 15 14 0x208013de0518d24414102ea47358ec9b4aa8dae174f75cbfb444c30f65b3a4a107f57adb56e304f989112d4552916274535d2a1ca2e18f9483ee3903b645695362289d60a27838cd4a97d42f0d22e33d28112633c37910964c1a1698048ab8f9a648ced69f748d2106683f5e541444559ab3f13cb9d363242a90e1303c124f45d8680d158b2cd591fa055f8928b1547b9274f3ef34cf483f174f20a4586d24ab33739779d437152180ab450de0d4799cd769474d1213e4090ce62b429c675c739a522ef6343146af13fb7950ac3b2e11bd94b224c65b292b0e0a33a989105a32194eff639c7527243af94ee8e2adb5346d3997913b04dcce988e05bbd44fb1c91517b235bc8f22f4b535360a44060d63542f2cd6db40320d9b23176520cf34400e8b5405f50e204f5b4f7ac37304c6fcb0d5cd1211b848de573c318edbc3c3011ded2a528bb394413ce17530c4cd1e02e5a8d6de43880f7113f5a1674d56254e0243cd45597f7619d1f3e4da816b02419b0c6894c17cf6494c80501c95c3bd1089b99a8d64b350a132363e17cf78c4c7e936193fb48d88438c72dc3f25db0eaf556c010b1654540eb922b07975d12af74f1d435034bb442726cec0a3c054dd0957b79114c41428f09742f89ed8a56ead2e8a321a8f4fa4a1f107897c8f120be5105500f3421b4fc5a484291623b4b9d3be94485934693e7a8de878537d576544e8123e94baa6cf6b3d7b505b7473f4b1fd33874ebae407f91de73ece505625c93cde593c7b93a277f7f9687639df0c7973e568daba5cc1d49c7489ed10a549cb8ccb04960527d13f20976c5b410d085a54a5e602e3493cfbfe4fa0d218e6309d2eee42469331048a0903a9405d50b2b569516ec2b7cfcfa3b44bae160d4869d1eaa3b52968ba5378d178450f9d2d3f4aa04eda44b1b9f0304d8550926b0c7d198e787a5053d460651c4d3689d31ed49e3d345a4782115424981d154043fc928f7464ada101,
  unpackLow 262144 48 74321 29 13 0x62e38fa0a432c91b98496850a7f4fbf141843d6a11ae5463a9106a41af4d86173e34e1f42e9d473f83dea90ed63be98f9c443cdcc3f6626b593f5522b10d464cce554b64a05108793e0a0fe6b410a69ab140f50fc3a4a4ccf5723ff64f0226b0507db531990d2764f438cec849850c305358a0c02b5d1a970eb65cc4e0a54d685531f47f151b0241c4672a8376ecf50e4c4c5066e4e584d3582ebb4fc1653578d901305ccee82359b8e08044150f45e21a8d080b3dd89229f37855bf353ddbcb68a3bce105e2327910a0c4b5614ef2436c9216e3a27d26a346701de2a461a24795417708bee53a596be52bc8935d44b598f4031c6c8dfed41a754fb53227cee8a3214107f13fc64f6d44783520c43b0d4d2715e2b1abbc4c0f0e6d848c21462243d4d3802309b4ff8f39da5355556d415f1b43cb103a83fdf934b749221486a4274942f556e4926d24f379096248454fc7e5146944edbe0c4afc43aeccc20e3fd58eb7e46de505d83b760c55f78170d4393cb19032e31d21350a42c85002e364a5213833924cdf83bb78d9ec3bf4d26a53cb0107b7517f1420a495b11f1847110e6cb4beb527013f8c5205fb402cc5be378d8e6cc41fd8f0be4aaa8cff83ecd1010779770ee44439454ef5322acd68f3aa8d43e932d00df415d0ad32584b9f521aa3bd6521853e08d1d184bf04ecb933ae504cd450a53d404060df65d46aa92546b7080d174445950314455653f183a26104d93ee9dbee73a2490a4c4cced31d153c653f3e4f92d16db4d70ce25e8f82c0abf41bfc7c0a462c929ad30274f1a13f38505792f86533ea3fbd0ed1e30cc4a4473a70cca773af80b5fe4f93529773bccce6303a61df9a1499a907a957428ef3752e3cb09f509e124eb2642cfd2d50574e6ef3fd0533a71b0051b1e6124d51a24b31920c72d99cea9d48cfd2ed1478c91a6848096ba12510ad2ffb53708cb6937818ab8a7adb0f0a64c7d164803e37d19f2360fca74147ef8f9314a8c919684c86136e06a1b5228e4de5d43c456c6aa2443679cfd264b12caacd38304e7de37600ef873ecd92dda39808e5e83a76918fa79855494a2cbccb8eb40f5d344d3bf19347d49be8d38e372115a514aab10ef4492a142311d9690be449428d17f4df14e52d42b6cf58b51bd2bf0b38a94ed6e4a900b8d34455d134f3d699ff5e4230ce1575b5dca69451aad28cf514013ce93e49d38a73f3b57e7e6175573434922929bc3f0914a0e5aa3d30004fed90bb849968ff68532d5033b4712d9158afcece0ed47ba9d93b35bd1338d512d527fc419313a434601d17474076137273a4a571b33c271b517404590b1029cd912d54df89376249bb5222f47c89131353badeda9507092505a9eed4bb56f2651a7d4caf9327143a0d13c346d654f8e47d3120244c1055af6502b8f48a57bed27655109cff923e9193ecd49c911d384dd2125d540341220e48cf91b474da31a206,
  unpackLow 262144 48 74321 42 12 0x166b647180c0e03e02cec9b54a4917f956eecb1a53a548e4725629d1a323cc48fbbe37acd2356570cd52544620cd4013c3612b2b36c75142a6703e9fc74134118634f774f6294ae090f24231c901b335c7d23dd23e08bc622784cf2683b974f9934bd291a003ebacd9d0352b4fe1832a7d5a8840d992d94424d0c5f04988d729b4e7890da34dd6d4c753b66cfeeb4bc3d486241574e19c44121233e459790c284a47ccf764a2111c1e3e06d276c4594d0afe414195e394b4c11b52543556270447054f2546cd72c583fab8f69b31278b37e4d7810e203e04532bb4e594e69344bad2f0f5137974f436f59215836c050e883a3b93bdb48f192f4b4f93cc6fb3fcfcf7ca492955c2453395667d50aece8c6568f122ae3cab12fb053cd8d50a37df513dd505bcfdd35b21d2aa949e72e2982ce04df8b49684fb73533b4da4b3f43ce63c5a1b12b484a16cd92952108fc733512521e5457611d5956de9666b46f858b02427cd09054da014351496253f434a12110434b020cabd9e9b017f5451746836585f54560401f111a54153940272e3a10a6440254e91327cc890963c124be1d416fcd44e4be81646236d78cd03418c8d48f49a2941564e90d01e23b5614d3749179678a5688501a842ce4ee5c387c0c73c3dee519cc408b95ae34855963544eef1a5cf55f6ac1a744408760d58329712647c71543b4c720bf4f32e68ce1041e855ae62a60ce40336170fe9740b34e11537118debe3e3e8f537542594de755f911f3c3d239165c56ff0fa6655c08faa03166d39be4aa05063a300252ba7451dd4a76529a105b64e2999c4b404a543a54cdf933a46adbd18b5513a94451329b8d4a747f7d1ade523c541a063508f4f0c230cc6a451588ff08439a0e7d74ca5d12673bbccc663481f140153e0e93aca4bfd137ef59940fcb64419513ce61ef934f33f74cffd743b24f68f60921556a4231d034b58dfcab5432e2136713edacfcfb34bfcf0262e8bc9a38480e914634eb9139f445c4ccfdc3cff1005356392c1f234ce4ae133715d1e1b47b38e8703cb54cbea4192546814a5811c753f26d2fdd4ed5111f145d2939a447f312ebf45cf107e24ace921224960cf7a046dad6ef34fcb15456572d53bd94a6c1188847fe9436649adcdab74367d43884c731358d968853e24594b925a64030550434842531a1ba10d214a3c2f8f5a33d78927715c5d0d51e5a3c4c5bf4b2a5276367f2526615049d2fec4950cdb01584313fd853bc8d1b92a8b93923501d93b744c154f673397d4f98d56240feee1f7312a413794101823fa0529544dde90b2a4c360d5ea3cf31103fb168cef992f0690a1f37b453aea3ef5136d76b5dcd08250b3d1e482fb849c814d0b919254941133f84f77539673d0d4c6aa5f135a8ab5828846f434b55198031fc9372570f7649c145f5d4c23505a907c455ed50d6d2823d40293421906fc3d258e9412ef71335749548de9350384f1d33ef04cec92d9c98b442afa8d15d450ed2ef037cf51bff3cc8172af596ccc6b553eb13edf5cba12ce436b192bf447041517559e95717b4be9529814cf150eb15413cdb8654f6d408f502cd38093b1c4d901514f948c7491a0ff8347bd92e986b228eaff511fed9f130a0d6a595492d42514b8e524c548da121fb4eb516abe50720f8e44e83ce66b5481d1131480112043392e112524a8f8d1904e6d91ae75470d48364e6390d514677111044bb09272b319b93b8647c692b9e4c0510aa948598f12f4d255028152f356601,
  unpackLow 262144 48 74321 54 11 0x3fe993f284879506554c7d0f3295c2392c9e6031d159751c15318b52998d71447d0d4bb34c87d2bc93da4511b54d56502cf47018db7d33ed4c54b5025cfcc43532955514227cc44d49315269932b19432c46fd920c24441d4511bcc18f38c4b4ad0da93b6d11e9f42d5d1516452294ab6621d169b62d44157965ac58f3d44b59d0b81400a9297f43c693eaf416312bd847b1d1cff40401169f4116d040b468c0e4363f615019a432c921524eda4db01499b13b2f5396ac2e33c7751b64428a0a7b523d20dbff2ef44d1b33b934fcf4414a52c0a417b5245f4577d0c345677933c84b6214adc3af511a613c7611cdf45049440761e70e89552da122e253df56bba49bb13c825714129dc3280e6d0613de90fa61eac4fe703b58cecf7457850a50404d0b3cf356d906874fcc0bbcd33c310dc13b7f0e2643f43916b541b4cef1a3d890da2c43ff9526a49efd2e1a4a4113deb52db5297747da4fadb42bed064f46f21144b520dcfe6a38f88f687522e51e6155f59512948bd9414152181dbb04fab16c6c49b74d1db30d90ea1137e1d2f843efd1e5d23f5dabd703438cbced45681063134fc4f34d57e78efd63e6f4fb7263e5965e34f6d91cbe44200c38b2f980d5a74eb450a6462c1527ec3e3bd6370485ad3bf337628ec6553ec11cde4cf42086146c40cdca4bd85355f512b128924fb58f3dd3107905d13e69511ec41a1915f46228cf33e468c689f0326bcfec241229032547f20f0d9427f914db542350a9b482d105b25c1d147c143c89252051bf9162e445f523e745b255ddd449311a9f3d5b17f0748b597ea344325533e3ebce1d2d000011539131e4fba0417b5001841e0135053ad20c40251214ee6c2c168c8c92fc74e5153e9a8e6c8373591fb441bf0f83b374050bee35cfcd0b93cc353f33450dd52f95aeb10fdf588713e734a644e86e35e44da5e304852d1b39538f50149f251e803f5b1060473ee5291392a3110eb189190b7f5fe54fdc5528292fe0341a0a192322c4ce2b52e4ccb1d3466cf31a4ff7d0f7c3df950f0753e14d9e33a55d41114ed893c5f42c713c42403e104f13d9653b0f3fac53524484655331339a510596c70958f85915d3a913e604c810418791f42496bcca613aebce6c6419a94a3660f891eb24dec90ab540ca6d8f846bc49e5647c7cd38b38ef0b9fc38490e2f43f044de4d4d03501dc467191bbc58a1d270e34bed684a3305d20c14ab6d67ca293293f323e735566342a913f7036938fdd248df15a57566e0ff8c44b14b9ac4d56902c03d8d15cc3a9ae4e4de43651372b461d147f92b4449ad547ce8e02b3b984ba693da0cca773c364e2993c8952ea64f484ce3c3a520f9b53de95162358ccce48b428d130a146dc10989473d0e0c54be08ddb6484e5506f4ba7ce4d54a768e83036598f7206d818d0d1360e4de0240c70e3174305d549f439b93649682357bbd4df8cedb15633512a05383116724326927054c776b2d03c831155947a84e9bb3ec44fc7d43f6d1575439bd0a4b556514f6b3d3bd3a04459213b5d506a12a314bedd0f924e8d92b4d42b0515a553ee506193f8ccfc1a3c7a10ecb4a8994147495f129963ecd501d5434354a65683d511304ccd51f834a90515614a38d219148a890d1a452b908dd4fd112b284a6559b87,
  unpackLow 262144 48 74321 65 10 0x56ce13b934ea00effa49170e2954225d534a4dd84f46e4831508fb405c905984a8dcfed45afb9254d4e9091ba4547655ad85201d4e534aca972a94f71526c54f5091ca93f85d271348dbd11664974d98703a9eee85c33edce1453e1a8e67336db0f37c4ae2cde8a3eff4cb9b5b5cd185b390f4ee884ad0966c95c554eb3d511411c5a4ae81b8a239270edac562350aa43e38932b654cdd151d46be9446343f9916ec4ad31049f4ab7d385e48d0d3e7a3e89cf807445b9150f48eb9165b77d71396b43676ba36392dce967367811b6d37e3119783f8ed20ee4cfecf3544b1992eb448180f46545d0d30894fa518d67424ad284340ead31ec47c7110cb370e918284b609132e66a40e5e472041226f9d4ed13c31935931b84d42501f0468bd3a3322674a12f44f50e770435c8c3663f148e56946218e8ea37558e44543254ee1749a4d5a7a4b4a51f3d4a4310b95489f901da4f6154b4c468c12ef74831d7e6e3f079514449f39439e3dee0cfcc5ae84fb893ea2da57a46660bf2d3bc490ba54b980c3b34b9950f752481d17d8361cd1bcd4f9154e457af7502d34c466a24c39514fb1f3e1d0f506547f4eba73f4593d0951348ffe5519e0f88f445952b883aeb104bc45dc9224547b6ce1af45df1369e74f3cfedf5042d4a913caf93c1e3f08cf5764b610f3bb40f18f56047c0d443e6232143ed44e612a084e36abf933bdb4f7d64c618aec8386f0da5535a80dbc737650ee6c46ed0d66a41cb136394dd7d5df23698511303f51176d0625d17ba920874bf6433e0d53ce4bb112cca3e018dd284eb6591db5a16937d14b95d359e4d05ce9024a5999c03a0d191e773642928be48891423e3f618b26942dbceec33f2206f3d3c788bf9d3d458d5e93d2d51cd13957cf9dd41518f4624a53d2e4b54d58fa2147dd525813fab8dc50506ad33d54ed80e40453a49049d50385331f4fa594a9d40cdd53134f68d4bcc493b556a25492d351f4cc1d40703616d273340648d9bd450e92fa76ee2110b3654a5151643718fffb46959109ab2da90ee141c60f4733ac14d5093a59934aa5bd3d51645b1e55e564c315540335b55636055618da963ef88ec66541f4e42762619301f4146150e546e551a7b44619089c4da68e79f41e2ccef5412b94b9f4524108da411f915433c69d542b3f8c1216145bf119f93f8a1281944b6cfdfc62e32e613434492d02391c10eee3bc2d0b6d458dd70504520d230f554a104ea4d03903c1405d0fb792f01d1e9041b0935f43de50f8693b5351b664564d12174227104fd45ad11a8b45c51119148e79ab333d4f9200d41b2902dc47b2d44cb4572d2a5f448d509414afed6e44485ed2705bb38d10693d99538863b18d5d1655b0918b53e43d39cb5320923d2467a5331c4b64542ba45a5d1f7e3c9c5362c42ae110444415527504222924ff49a9d401348279431636b711566466051662607712bfd543ed2e90415e12ad944c1920904826d215545b6128e04773d22f243471a71f,
  unpackLow 262144 48 74321 75 9 0x3db4d6ce45d6c11b3244444ef1a3a6e8c70c4420cfbb858309429446d292520406c53fe83e598d1b04c6e8d5934747d96273aad519d5553994cf25727cd17e5d6a0de8f3122914e34bcc108b64184957be6ced4f65248c62929a38580e02c418792769385550e433d484fff34fe2d23004a5dd1ba94abbd38235377d35815c2c8fac04c46d3b195f671393036d79005261e211839552b520cf445c5039976d9126c6a4954ee1f1600d0da45a0292a12494d55caa3d30cad493c8dce2f64a370d3e73c0f8e1f8426ccea2e40cd12f10492acdeab3dc7d4eb25ba61458a47bb1229239150e9753aec902374134122ba508493d8442b1d5b9d45d4d31024288cc5e4527592ce244771a4f6420bcd6e144c5519b64bb44f6c25d5810a7d3aa60f7894001501fa46ce53e586994d198a47f4ec57034cc0f3903ae1523d247110f3613eee50aea46ca1044a46c3d142d462ed3f385460135923e9c4eb9a4ec2d3f7736fcd0a01465614fd944bacf6ec4814176295fca8fde447281257b4b7393bca42e6d0b8656c491c5d2c288e1254cd8d1a0f4312186a8456bad634295f8ca0f3e250f9443d7ecfb553c3ecf21243508fed1515912082501f93d1a60cf52def42f291210527f0dac2542ed15df530651ce13e525563a5413d3785442811cb7561950f1e4a1ad1b79379b4b6e55017d0e892cc39454642138dfe946b3d55604ca1538146329d070e429792183baec0dbe234718e741423e511ae47874f85f444bd13af5e13914974904ce32858d7d22a2534f97e792a0ace49d51e5d4af657bd516775a2a950204c664bead549b0ffed21d08ccf542544ad1a427891fa33be313d43625a9791e56ab8d0f9399bd29fa4fe3d23c24666917e93f30eb0c049fd4beb44be2cc08341174c9ee3c59942b63da652fa23def5295c36091608e5d77d3d0f493dd29534e68926366477d15cd35f093efa457b9082d40c50f92651720d9594254ce078430053c2b600ad206b574d927e04863abb6d3f3b97f0f4bf88b30430714d47833778e2553b26cf6d650b30e976409191b444f9d8ef4f51e40aeb750c2132b243e093cc12e8814c9c42758e96a480f15f1f3a8e91d2c4798d467d3b79537084456d416a4a520f7a946c210397423e518cb4ca09780479a14ff16378f515723f2fd58ca41799451a3b6252e4c3fa7d0dcc4e25521fb574b2c138412f138e33fe55227641aad767545c50f535467c510d6467f1172d40789292e3d82132544385937a2480a50def52e291edb49c853db043f61229f49da17e1942ded456b3ee0d1d615da8d06f15d9ed292b46380ff5e3f83d26e14b8c922594dd2915dc49c5d176f4843512c049f8d898d,
  unpackLow 262144 48 74321 84 8 0x55fe152d73fb5952c1332ad63a15392d27594a064ff8c43014dfae4d1f125854c509316f3d740e93d54a993b814bbe4efd44dc0d65c143990f36a47bf105844e03919a6547c0e9cb4594d1e9650f4934104ac19354ebfb10bb5f3ac64f21c36c7d5b8f3f031067541821406b4979925ee35f8921a74e524fb0f52f3cf10855e353acf4cce1044564aa900083f1c12d664be9d57bb5abb4fe3952c416a013caee411f0c41923f826a2963ed47b311edb3401d29f8499acc51845ca51dca3e6f8dbbd36f38eeaf41aa8dd293e7d12f09845f50d1c38478e632496ad077b415b4bec73e5bd037c435b8e4a439588da3857ba96e1470118c80743e3d262d4f55137ba548f96cca3453cd55433abe00600f6c100761cfd9766153789207d3af9cf1aa44114ad8d49798c2af29234c836342c90a7b34234e4f6331891cc2527e4ef7243a28ff684e1b4d5ce40cb8fc914aa9541593dcbd44126192953c1454e935ba5970ce79e3f62cd37347614e6e83206d2b8545828eb794049946bf41c8905754a47d13a54a25519cb48ae53d07500291bc3413ed92c84252914ccbc8f8dbf73cba4cad243438f8f446370e3db3b8f90d0a3273d140b5ae10f4bc41199a27e69c59446e4a234f6e54673539ff5a7ed28304c52913b24fa755fd93924124bc75a8d31442b1c89d2d40379807245f7152073c4c91d90619f51a57511150a96319d50e354598cfa8d4bc895b7c43e3a84413f35935e03f1d0ee543c1a0cc0847df10b1649fe154c14dcf13d7d2c3310ba349b3d30bc48f14e694460c51de74cde567174958957f13e6f11f863a718aa315ef5523e244e9119214a2e94f584a57d2f684da7106b84de72c5ec3e5113a236cad0b43c339e1157e336dd17dc38b78e29646504f67b3b038ca885977144c4367d5402752e7d1c844b415670c4f09d1f6b37e490b654f05942e943968ab873ac6196f0636110e062f118c49e437ecbf2845d2960ada28a5007d4f42d474e47a2949a641cc86c1044ec8e90d4a30ca9fe321d8cc0c3ec78efe83df18dae738f4113723db80ef8945f8d22694bcc94779458c4d430469c8febe499651eec49749340736ef5223b42c856f463bf2917943e48d27383c23933fa4951ceeb14737980093d7c90f51422a50c4d40e49176f5d66cf9403f4f52bc3478fd196246d74f131443c521d8496d936ed4541528ed434a55047,
  unpackLow 262144 48 74321 92 7 0x547d9029f5162d457847ea0f9874f7b8f49950005446e3eb59353544f9cf8364408910bf44145293747e514e2465085342f629051bb3a0dd4e1be1c7cd3dd053f19089f47355524f33ff0a70f4eb18dfd738cc8bfeb3e6f4f68a4f248d2422e96cf46154dacedfd3deb92f8d4b5f1731843ca10cf740694ac774c8d127e033bf530094d3cda4f84715131b741de51efd2fb44c3024d8a0a09d400dd64e147040d9224d81d12294945d23b44b275038b37a34f2a942ef52572419b92e31633e91c094807eb3a334728f4d5418655504432fcf78e3b578d4624cb79362e51c8d0f7547cd50c494bda1503d3ed4ce76950f651ee8391817b3249805147956a58dfb43c3889fd861a4cf1383b3e8f3b43f55ce90543b6961093958927965e12992bc4d414fcb048fd912a450b4d0db940b910d0948992c23d433b0feca53030e97b3b728dc6c4aa052c216ddcd159142915436e4eb24ec6248079090d449391bb74a49cff325275972114b5b169365fb0d1a8e4ce5d658351781312844bccf1e547665a6665521d67b13d881240c45c19171870a091da444d452acb488e91b07469b51ee7b2a8d127742d8907433f1694ddb4aa61083847b09096053b4d404c4cf6135b55155d29883ff351ccb42b9533264aa6529dd533811c4c4de190d4c491a5331d4d5e12c4f49659135b4b448fc0244f7d16b33f8557d103fcad26e945b2535224d3a92b6847b9513103b5c113f54da69d8a4377d528b0bd0ed03244f9a54be941ec14d3d46d84a9ff536ad51d436f6d0a985f481324c4461d545540f0cfac258735027c3aa51d26437d3d3e6038ff12cec507d8d952541ed14ca5ddd1410c6d175358b3f0390ae54accd98fa4faf91d694981915513ad1540b24da5510525fad6b9e44810549f93cddd148640b291d4a4c7892f9a3da9d1f4c469d11f883e9913e893bc293a82496d4e36f453e508db3f0d5163d470fd555f416e11c544589138504687d115b3f35519fe45de8e5755c8fd0989537f92ca2450d523e9484051538492511cbb466c503f44bce50dd54c39db52f,
  unpackLow 262144 48 74321 99 6 0x3e70d0647487fd8b9143add586a4b1f0cf59398b143a44e90513af47011630362a10feb63d091154558d4916e33aa8108ce50f75540555fa5d84d4fb0d59764b931252b395fd4da137dc5477455079392c3fb72cf163b9bce51d56f651399335c50af0463a50cba3c798e3553599d0d7931a9d2abe50a4110be516012239346a5629150a392c184971d1bd34bf056b324a4811271480c90f184b7d96cdf3147a36f9081cd0cdd1c7195ca05e4e114264af08d7c02cff49e9f3826d1bc940980b4802fb94c2753cf7cd8293f12d548e393b4d2573f21ce1244cdcd3f4c41ac9125434cb5061650c9d5ee64d13d2b6d548988ce84253513ac4277172aa32d81636a5525d69f3437dcf69752acd0f913de90f96145a355d7d5191cf21641e693dd554482aa482d8c8d83e6492cec2d32e40dbf43de40f95e45958ec1768584f75d40c8d2df64917d055747d1d05303e880e2fe49559284c5732d01fb4f8fd4fbf5013535c73778d3b2461064e95e445d102b14280cdde838cf139b83b434f936533e10fb54805d47e6498111e9b49ccd3bc23f3c8fc8750c952c2c49e4d19bace6a8dead472812a0c3400d3f9e4c14531cd5354921cb4cc7520d34a8ed72bb3c820f14356c2d1af43f6ad09175d48908ab4a3c123e143495041554955206b4d264cf35454c4e22c4a4a95b4d47d250e1c4b2cdc8aa5cb14ad903ce3d1db32b7bd7d392677914cb459f93ba63ec3524cf55d9d028e64e62c88645e6d2c28419710f9251fe92461470910bd4429c105194db5d612651ec11d9a467b4e66d4744535da46440e60b3f4291994435213c6b51470d7b14220d254b4c781250847be0fcb945e611e3968acce9a2527ed1ce742045135a412c5059a44168f4743acbd0b174bb4926b84d1191d62,
  unpackLow 262144 48 74321 105 5 0x41d1128dd4301d33144a8c93d35407a538d43fea126b74606105d25431544bc2fa692ed74ce0d18622b3d8ba6739cd8a5013aed9365f4a0d4ce6e49fad17ce4b129194c37fd9129e3da590eb44ae4d2d3d437f53bd0b5e60f96436718e9193f5912f323aca511dc370a52e8d55b810b60424dd0d8a464e8ee6c5844956945845920463ba68d5cd5b60552c74f051597652514856533d2979694793927338111504628f51107752950d2c8c57844dec1505752dea45dac8a4048d50cfcb435b8cff03b904ecf44fb24eb873873d175461b40c1463df9530bd4b2712c2d350a584ce3fb014676491b954142515912d731b955cb13dd551ec5404190158386414b564a9815dbf39ebcf18e523951abd448f56619af4fcccb7438f578e540d8d6c3438e24aafb47a60e72241750a531335e0d461429dcfd7c3fdf127114ce1cfe4f413910da34e8d53cbb41b0cd55540e5d6b71501212aeb4b410f3ad3b1f183c8524ed2ae749b3d630a5e0453e1b422f8d840694bd06cf434fcb4293ef1cf4d9421b8fa992fac0e88357f798f215033113c9520a4f920394551e6248ac11d3f3d87696b239e1155a0387dcf5732f60cd1b73d995051c3ef55081f4e690df4b46ddd2c994aa49537d4359941a344d0d0ef05695d03aa455753f6a500c916c847bb54fab3dc4d096545061385644c3cfac7424f8ff5948374f2d858fe105764a0914bd044de51a4649c9100fd4d35114e747361616b4df3116c6418b1999e,
  unpackLow 262144 48 74321 110 4 0x53ddd4fe7542ad05614c9497c4349ad55912454e4aa0f52ff116614cc15951e4004d11e34fc3d48154245d206458e4116a43f448e1aa457b959c631054e60324bb51c9059c1584294ef2d29984bd8d2c6a46354f9ce4a05937144c2a6b8cb3fb5903963732cf98d41524c8784166563115a00d2b863dcc59eb94c59d26b74cadd438246dc5184f52014c6a950291085a52edd153c42ce980254d150f23950c2179be4f17d10d257dad5ac2417e8c85848928e6a63b5ad32357bd6103124139134db44b29418b45cbd1c29ae30150bf434c502173a8e942bf321690a32484d942786c0d557c3405a9205d5339524974bf7cfbc959b611f303a5d11f254d2057b054fff0bf814703929e0455bd44355831d259e5323516d74be855f8c447dd29ad44df949a74e72d30b843b3123d0491c93b6745a51270e48e09e167533e90ed8b98b8c40f4d081218c3ff712f3250ed8e87342118f74f400b0ff3a3a7b503a536e3509704f074e9ff3796d555444d2d1a47487c522354302d089d466f139d543e650143447cd13a751f18fa1153a0505e9477f90fa639d8121b449c5941034a49d19a0491e5564640f911f164692986de,
  unpackLow 262144 48 74321 114 3 0x4610d12834c018ec424914146564be84d5e85a6e16a27403e119a549c712c854caf9206e4c46926c4494c9676f3f3f532e0537f533a647978fe994da6573484303947194ca5d2efd417292cc4894d959304f3010d854681d1cf245aa52389ab5c4fd013f49104c93c88cf9154cc9d5a6a55ad52bb936444de2d4b5f133b75a5451fbd5093900bc34860df5056e4963134e615847249e65536b3b10d122b3dc5cb0dd42efd1b70404791599607914333495f1203d3d066b3654a7a8be624f21cbd1033604c04b37d05042e36e090b2f52f0ce1783cf61254144b4d38984d34d4f834f979382d4a0213db849f6936495421938503e44d44d54c23912f8496ecf5e34e5a10f86497052911411c50ae745da537e34799928d04478923ff534acef6b6bf850d104641cf3113f61125dd46c8d132444c54f22f4c91ce8bb3e7ed16ec4fe3d6f6a,
  unpackLow 262144 48 74321 117 2 0x489e8fc80414e51c005012d31013425d2b725c9ed1ebf42dad3974487510f8a504e1337339fd52f6e4f9711ab341e7952b9496b51885405dcdcbc529ad1b5d4e7e9054c54689b9b841c111f4d3bd090e0c48e913e454cb392c84473f920ea51b75d657545390c65b7954fe8047a791fd948b692a1c552c0ea823b500f29a41ff922195340d019346d0d3d07567151d444a305378c42d890dcb430f11e3a484f920644a2d121b74c4b53a0f2ec7144494640cff7e5c9a913e03d8691ac1483e90fee45d5917c0436891c964cfb11f2442e2509c949c799d1b,
  unpackLow 262144 48 74321 119 1 0x41f1cf69d4a2e119cd4a2310001479094d7c38a854b34435b139a13eced414e4c34d1104467d50b1846e110e97455ed481e494a50ccc46f394b6c413991874457813a4251990eaec679c519174747ceeb63b4e528c648e992ba3474b11e494e921275445ecd0b204b7658d0f]
private def d0 : shiftOk pts D 0 = true := by decide +kernel
private def d1 : shiftOk pts D 1 = true := by decide +kernel
private def d2 : shiftOk pts D 2 = true := by decide +kernel
private def d3 : shiftOk pts D 3 = true := by decide +kernel
private def d4 : shiftOk pts D 4 = true := by decide +kernel
private def d5 : shiftOk pts D 5 = true := by decide +kernel
private def d6 : shiftOk pts D 6 = true := by decide +kernel
private def d7 : shiftOk pts D 7 = true := by decide +kernel
private def d8 : shiftOk pts D 8 = true := by decide +kernel
private def d9 : shiftOk pts D 9 = true := by decide +kernel
private def d10 : shiftOk pts D 10 = true := by decide +kernel
private def d11 : shiftOk pts D 11 = true := by decide +kernel
private def lOk : shapeOk pts 65536 48 L = true := by decide +kernel
private def s0 : sliceOk pts D 65536 74321 48 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 65536 74321 48 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 65536 74321 48 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x031d57f : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_of _ pts D _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) lOk s0 s1 s2 ψ hψ hmask
end Mask31D57F

namespace Mask31F5BD
private def pts : List Nat := [0, 2, 3, 4, 5, 7, 8, 10, 12, 13, 14, 15, 16, 20, 21]
private def D : ShiftData := [
  (unpackInts 65536 19775 81 0x4ae64e120002000000000000000000000000000000004d454d46292d00034e804c7c000200000000000000000000000000004d4769db00024a6a503a00024d2048cb000200000000000000000000000000004fb442e800024d284dca202a00034d744f7200020000000000000000000000004d4e6b4500024a69000100004dd651c3000200000000000000004d65844f00024db20ede000200004fd700014d2e62b700024c1a4b3a000200000000000044a4000167e6000100004d5a3a4e00024d3d4d620000000300004c0a0001000000003799000100003a3700014d73249900024d4328f1000256b900017b2600014d6a4b8f0002000032200001000005460001287700014afa000167d200014dde000100004ea20001,
   unpackInts 65536 33378 81 0x8265810417350003825d825bf2ee000380b184b1848a0d620004832681ed82381b7800040000000000000000000000008249c9bd00028267827b05140003825d826cdf9b000380858068180000030000000000000000000000008209826181b6f10a0004827d3172000282af00000002829482710d23000381ddedfe000281c07d6b0cfd0003000000000000000082b3824df0c20003cc290001827083b314780003825c1bc20002d68500010000000000000000000081961430000280190b6600027faa2de300021a5c00017cd619f7000200000000000000000000827bfa4e000282542ccf000213a600012c4f00011370000100000000000000000000818bef05000230200001fb7900010f910001000000000000000000000000f2c300012b3000011a6f00010000000000000000000000000000,
   unpackTri 131072 9 0 9 0xafb398842bf025043935b57c2c957614a71df957db534aeb3f180ca9c67abe0a43f711fa7d93e3bf666d2afb6ba7bcb86a4995357d698a472ad5f85130f96014ef86718d6864baeec8ac95f7b6a00a538386d2d19d4a2d975fdf8866632afc1),
  (unpackInts 65536 20113 64 0x4f1a54970002000000000000000000000000000000000000566900010000000000000000000000004df59f6000024e9a374900024dc34dcc000200000000000000003a20000100005a6a00014e864ee5625400034ea24e014f7b593c0004000000000000529300014e704f58bf8600034f0f74e8000200004eef51a700020000000000004f30bc7c000200004e8f034900024f2d8dae000200004d0f50460002000000007490000100000001b978000152a10001574300010000000053530001,
   unpackInts 65536 30121 64 0x760536740002000075dd74ba7573e21c0004758f0d9c000275b67601da360003000075a38a35000200000000759975fd76b877740cc20005000075b1755ee04600030000763fc453000275cb84cf0002759c7575768c01c2000400000000766ee734000274c37e85debf0003818400018c1e0001d45e00010000000000000000000081a8e64500020000755c00000002000000000000754e758a097200030000dcd900010b9e0001def7000100000000000000000000000034fe0001000000000000000000000000000000007a890c6a00020000000000000000000001c0000100000000,
   unpackTri 131072 8 0 8 0x57e4684915f9128caa3eaabbfa7c63812894642bf0e89a34342a24ace7655c9b532098b5f0086612f4c5557e44e85b0b1385c0d0e0d13433e4eafc8de6e60b319f4b2355a2eb4a31e8d52af7d),
  (unpackInts 32768 16165 100 0x3f217ef30bd0001800000000000000000000000000000000067f8ed980013f287e06d2800018000000000000000000000000000003f817fb505766b000047f0cf9e40013fb78013002deac36fb000a000000000000000000000000007d80ff09e612a9b000906ea3f280027e0efcc9bcb4ff90008fd62164800200000000000000000000001fb8c09000040001f76401eb76c000df903f2b1a80000e07580010000000000000000001032c000bfaef1540009f87bef30004feca1140002861f117eb9f80030000000000000000000ff3e0083f0100060001f0250d50004fa1e55380027e58ed240013f197c3a000a05e410d000400000000000ce3e00040003f594a500009d3500017da8000605d3ba94102000df56c972000509b000080000001083000080000003138c000bf590002ed3d2af80020000fc251e1800268b5529c0010000000122c000080009be0000629e00019726000571b80018dfe0005e3c800185000005ed00001,
   unpackInts 65536 29772 100 0x1c250001742c744f75e178f27474860307cc00077436740573f872ede295000500000000000000000000000000000000745374251fa300037442c7c5000273ae7a427da5e910000474710b290002751be5170002000000000000000000000000746275b67902734d855008600006743476b27447727ddbc5000572eb784b8631e6e5000474d66f436ba7e2db00040000000000000000000000000000744e746773d10b110004743d745d741a02fc000475dc75e877d07cc8052e0005732974f875c5db38000477cf79eae7d000036eb368a9e2810003897edb330002000000000000000073d007a800020000717177d570b700000004d0910001742e74b208470003756b74c5e72a0003000000000000000000007417747877bae4f500041399000176c7714e0d770003748b744101ff00037696e29e000200000000000074977639e01b00030000000073c2070f000273e8018800027e23074c00020ad1000175d1ea9a0002dc91000100000000000000000000093a0001000003800001ddf70001e82b00010000000000000000000000007599e59d0002044f000101e20001e34b00010000000000000000e04f000100000000,
   unpackTri 131072 10 0 10 0x2be5edf04ae5b9b87de3fd5db3338cbd3fcdd1d5f35476f9253d047e4e46afbd95e6c739e50a530479ad62bf2271c131e5997cccf727f79321f57d7cc77a432540efa668c9ccaa1af3aa357d24c7222593287994b157c469a69228c9d4babf2266152d309a1fcdaaa7ad329d79d50cfd4e6070afbf),
  (unpackInts 8192 6538 64 0x3317970e48611c008000000000000000000000032f3985d39000f2d371ac58800c0000000000000000000c06d870005999c9d67d00079a5aeed0200060000000000000000cb1dc28004000000666ab3e0020000000000000cb6e0f80054a2b97800b34de0cc38000c001973f978008000000000643a9120020000003d1046000100032c98a40010000000fc0000800000158e0008002e2a001b6e800400177e0008000003e7a00080036e00010000003254001,
   unpackInts 65536 28658 64 0x6feb71677699726d01b600056ff76ef66e1975bede9200056fe96ff100590003000000000000000000000000712674c3723a019f00046fe90cc400026f6a6d1f7261de6d0004e8b9000100000000000000000000000074106e9401bb00037010d13a0002000071976c44de69000300000000701ce63300020000d4f100016fdf6fea00000003704502e80002dbcd0001683ede9000020000000000000000eaed000100007128016d000202f00001000000000000000000006f9902ef000202940001001700010000000000000000000000000000017f0001de730001000000000000000000000000,
   unpackTri 131072 8 0 8 0x57d0ce2155f61376e9c472bcde6a8356d790e0abe566eab37f29c5dd48bd5ebd3c538d0456e765c91132957e24cd7fa981d4c09e2df5302791eafb09c454c05a70133fd99c2acee97a980afc5),
  (unpackInts 32768 16971 81 0x8892eff80010000000000000000000000000000004263849f6f8c001c2c88a2c000800000000000000000000000001088e1108000000709166da00027c160004000000000000000000000090a40006132c2173068000c00042a494a600080000000000000000000000848b0a4edc5000394ec0006120778b000509421c6800200000000000000084eb98cc0010000d89800064a38001828b29d800144538240000800000000000f4621b3800284eae9c80010000000109c683f000284954d7000146c60002000000000006f240006aac800171120004000426f36c2000a12f2057000504600008000987e0004000465100033974000aeb5000200001f08001c5a800062c10001,
   unpackInts 65536 32710 81 0x7fc47fd321f300037fc780cb7da00a3300047f80811aec8e000300000000000000000000000000007fe48018ef28000381097d9016bb0003000000000000000000000000000000007fb8000000027fe82c7400027fc47fe4801bed8700047fe67fbe0a9500037fd4ecf600027fc9d6d9000200000000000000007fd7802f7f76ea5b0004302500017fc18062fcbc00037fe1d9090002800fef4000027ea917880002eefe00010000000000000623000100007f678037f26c00037fd7de6c0002d6d700010bc0000100000000000000007fc77f07eb6600037f76180400027f9d8079ef090003dd380001d6620001000000007ecdf0d9000200000000805fec7700028064f4440002f0190001f9d900010000000000000000000000000000182f0001e8c7000100000000000000000000dbaf00010000,
   unpackTri 131072 9 0 9 0xaf38add72beb5d6f5344657c64f326617f03c65779d26925c817b088f842bf0ac669287191fbe0bda2cfeafb5b24edcfc649e90cde973f4f2fd5f0b33418a43cddfedb172c7f9bc7cbb095f854a20a3cf5cdfa679f5d2a9b253d4b6b622afa5),
  (unpackInts 65536 17602 81 0x44a9491e00020000000000000000000000000000000000004531496c0002000000000000000000000000000044f445088515000344ac2f3600024463435f00020000000000000000000000002a4b0001452888ac000244c044b82b030003449746850002000000000000000000004452397e000244c651ad00024b6e0001000043e247cc0002000000000000000044c02f5000023f554358000200005593000144bb44686d840003449b4416000200000000000044970e51000250db000143f86f72000200000000449f7093000240f1000100000000000000003b7d00013a510001815a0001451772c300022898000144f84631000200004d8500010000000100006fd600015edb000100004ac40001582b0001438e0001,
   unpackInts 65536 32753 81 0x7ff98138000000037fde7fcb79b1f65700047fe98019ed300003000000000000000000000000000080847fa8edc900037eb87968e9e00003000000000000000000000000000000007f2527eb00027ff07fade5b000037ff5807c7e00125100048013d5ec00027ff5e0e900027b00e6e3000200000000000000007fef7fd280f6e51c00047f8efb6c0002f2f900018016cbe500027ce6ea820002de260001eeca000100000000000080057ef72a94000380627ef7113d00037fc18158f8e700037faad9fd0002ef030001cdc0000100000000000000007fd1e77e00027f0810aa000282ecf1f80002121000017f8b39ef0002000000000000000000007f96115d00020000efcd0001fc7f000100000000000000000000000011a1000137830001eafb000100000000000000000602000100000000,
   unpackTri 131072 9 0 9 0xaf88819a2be01d7b3345b57e04cc0e12ff691357ded86166aad4faba8dd2be9e61e986da9d6fc37d6c464afc58a226508ebd932b609bef4cba95f2f3496871656d2b1306ea708d92cb8515f81909d82c9d33265705643d971ac57ea6854afc3),
  (unpackInts 16384 4699 64 0x4d8d12c000800000000000000000000000000012a4436d4bc000c000000000000000000000000485d26c23a000348913043d2400300000000000000000125e00000024dcd31600091ab4a69214000d2614ab91714dd40040000000000000000011cf6cb8002470932b14c000345f1411000927d40fc0020000000000124d709c00200000001b34001000124d5020002000000000011813c880026f2000141d8001434c001000167e00040001d7c001000000096440010000237000400064f4001,
   unpackInts 65536 32963 64 0x80b31b380002802220e8000280a67f0211e5000300000000000000000000000080be80f681547d0c125f0005808f80ab825d7e5bef3f0005000000000000000000000000000080ff81ee7ce1124e00047f337f688154ef38000400000000000000000000000000007f4380aa1218000380d7803d130e00037f287f92ef4600037eae129500028091116900027ca6ef1d000200000000000000007e35127f00021927000112c8000100000000000000000000000080ec11c9000280c10844000212630001ef3b000100000000000000001b030001136000010c3000010000000100000000000000000000,
   unpackTri 131072 8 0 8 0x57dfd43115f575f229bb72be9a661f385f9c2e2befa6c1537a99b244df995f7138b1ea607530271f5d4c057df46b9e715337679c28ce403a980af8f9d05c9b3601113495a5abccf12a076af2b),
  (unpackInts 4096 1133 64 0x4484da45f00300000000000000000000042b49a8ad00347a5168060030000000000000000004fc58e00246b4f0335eee00447748051f00300000000000000041e70831d0034810a80025277280024a89fd0020000000000000000000000004b555f0020000000000000000000004c50070023d5bc3002000000000000000000c200015f145f00243626200200000000157a001805001b1c001e0f001f0000118a001aaa001,
   unpackInts 65536 30688 64 0x77dc77f576806f1ee637000577f277e5783e7b48e69800050000000000000000000000000000781b78717461e632000477fa788a7804e68000040000000000000000000000000000795b7cdde6b20003000077e1f3ba00027803d811000277a678fee61f00037bdbe6010002000000000000000077d4e0b7000277dc040b00026e06e64a000200000000000000000000777f76dd08fd000377d376a4e7160003000000000001e0a10001000000000000000077800a4d00020000dc420001ebaa0001000000000000000000007724e5d00002e6820001e60100010000000009e10001e6eb000100000000,
   unpackTri 131072 8 0 8 0x57e34dea95f3937a99bae2bf12725f37e79b8cabd87a981d4c0ea60753015f891cd0a425441a2901f3717578ad4f1252475e5094814d6a67606afb89be9ce5f671f936e19c584d5f273d8af45),
  (unpackInts 65536 29663 64 0x73d0475b0002746773db0002000000000000000000000000000073ee4ce6000273c5793a000200000000000000000000000073da73a574670a1d000473d97e500002742172fe0002000000000000000073867440055c0003000072e5182b000274092a04000200000000000000007bcc00012bb3000176accd1f0002000000000000000000007f1200015cca000174235db300028a9b00010000000073f46bcc000200006e5300010000000045f000017075000100000001522e00010000,
   unpackInts 65536 29598 64 0x73c4862d000276f1763a7715e465000473067273741d758600000005000000000000000000000000741c7569df66000373707393cf3b000373ad747373ad08b10004000000000000000000000000000000000000746173d00c140003754a7033e030000300000000741cdfdc00020000873b0001734e09f800027485e0e2000273987d15000200000000000000000000734dc89e000273dddbc500027427ac2b0002aa7200017e12000100000000000000007149dd6100020000e0420001db85000100000000000000000000de310001d7b7000101740001000000000000000000000000,
   unpackTri 131072 8 0 8 0x57e46dbe15f8d31919648abda65326da229eb02bf1270d14265b48be28055f91ad77c856dbabe8bc3784457e44f042877b45399aa65279a8b02aef0aa0d4b7b27b5fb897d5d4ca38e69aaafc8),
  (unpackInts 65536 13152 100 0x333a333a278000030000000000000000000000000000000000003318329e7b4d0003336f3239000200000000000000000000000000000000333733ee00023381355631b427ec04bf00050000000000000000000000000000000033db330e304114f40004336235fd0002361529e3000232b43452405300030000000000000000000000003398492f00023389395f000233b433ec128e000333902ef7321a41e400043369339031f8369b000400000000000000000000372a000133b52d64000236bb256959ef0003335532e189e9000333c032c9000233943068000200000000000000002ac94ffc000233b054a8000234f12c630002338031024d68000333ae1d0f0002329159700002331b31e7234800030000000000002d8c00012ffa55330002000032c830bf000232a300013024000000022e3b000100000000000040b50001333600012c6a00011cb500013c910001368500015052000133180747000237f10001000029d600010000838f00012f9a0001000000002d0800019192000100001f290001,
   unpackInts 65536 31511 100 0x7b157b177e4a1a7500047b2c7b1e7ba87893f24200057b207afd7ce7826ee80800057b2d7a1c7b8b7a96856b7f5f0a0b00077aee7b207b3a8051185000050000000000000000000000007b1dbe5700027b487b497ea4deca00047b257a28777ce90b00047ac37ae17baf7cd5887507d7000600000000000000000000000000007b0d7aed085c00037b657b027b6a0d9200047b3f7e0cddab00037a3f7a3d8549086c000400000000000000000000000000007ad37987927ae6ff00047ad87b8a1b7e00037b9b78f78daa62ca13270005000000000000000000000000000000008030067300027c5f80aeea36000379637e8ae92c00037c56893c7236107000047aa6f06400020000000000000000000000007c26756ade1500037b1ba1530002795eea23000279937ef9000000038dac671c126500037dd317920002000000000000000000007fdcee4800028e8be94b00027bfbc42d00027bc009030002dd5900018b01123f00020244000100000000000000000e7b00010000e8ab000105080001e76f000109400001000000000000000000007a3207880002b77e0001f57c0001dd7f00019f780001000000000000192c000100000000,
   unpackTri 131072 10 0 10 0x2b7e235b4afc38f715f5015f91301daaa1cac0d5b3b29769cae4b5aa6b66af9daba9c9fbe8524ffe893212beaa66f747af9537cd6ba5fc744535635cb6ea94c144ce8ce54e5c740312a4657e44e31a44ad3ddf9423cf9de6d7b29ba926e2bdff49c51500833df0e8249411297c7ec3a1be539eaa8a),
  (unpackInts 32768 13356 100 0xd059a5cb4e065e2957c0028000000000000000000000000000000000684cd2bcca1000368d4d1b1a0eb45e0008000000000000000000000000000000cf899995b730006d0d9ab0000269aed9d4001000000000000000000000000001a1b31ab0004d0a19fe50120006d06da15a4593d86001000000000000000000000000000d2dd9a89aea0006cef974f294d0006d2699c666c90006cfb56968002690cd09941a800300000000000000000009e4510c8002688a6c9800133cf629c0009a28b0a40004da89afcb4f9336800119b82a660004000000000000000cecf0b1000267f80005a1e31c70004d44d8f38f2f0006d0b9d86000269d9aac400134f962aa0008000000000007784000b5cc7a7a0009d380001681af7780011a7f0002d47d05980026cd40005779000100000001899800100000003d49000185280005cee8001000000019dc42630004000171f80015e94000400000010000e420000b0ba0002455c000cc790003bc500008000,
   unpackInts 65536 30449 100 0x76dc764177bf80140768000576ee770373678019dba20005775e78a07b04839904ad000576fa76ae76d4770b76a18a91e1c60007000000000000000000000000000076e076e97678e7b0000476cf77ff74d4e7ee000477c9753f724d09100004773f771777ce789e737de7c1000676de76db7a30e39c0004000000000000000000000000773a7739dbd30003773475d8dbbb000377bd78b580ed106b000476db77a177ec6576e9620005000000000000000000000000000076d47714e79d0003773c730f801beced0004770d234d0002774f77ffe455000376d2e05e00027763792d6b50e0a500040000000000000000000077477c670a57000372f475e7dc9f00037db07465e733000376cb23ad0002752f73f0021300038ce6e17d000200000000000000000000768ddc6a00028392097c00022bf500017562e4e8000272d2107a0002000000000000000000000000e8c700017fd8ef7c0002771bdbdf000208470001e32e00017b4fe57700020000000000000000000076e8e9bd00020000c6d10001e6f7000100000001000000000000000000000000de450001e8810001e75600011c7c00010000000000000000e580000100000000,
   unpackTri 131072 10 0 10 0x2b3c2564eafc39efd4c8115f692b3d93a6d25915f91358a9bfacc79e633eadef9b84ca682998d21239a252ba2e67f33d75948cda6669f2b2ae357d54c6827b6337a39d2d4a95e68f32ed057b560bde683d1faa83855e55f18b919be9608ab4c25e7132bfa494d0fbe4aed39c8a1684c2ee3f56afc8),
  (unpackInts 65536 28229 64 0x6e1bbdb000026c926dff00020000000000000000000000006f86bfc300026e6489960002712d6b0100020000000000000000000000006e356e5f6e6d000000046e488cec00026ef37025000200000000000000006e536e75012c0003000000006e406e2736550003000000000000000000006e537c1800026e0356ac00027f600001842f00016e4b642f000200000000661f00013c5c000100000000734a0001869200010000000000000000c4100001b6b3000172c70001000000fc00010000,
   unpackInts 65536 28588 64 0x6fc36059000200006f616f5170acdba800040000000000000000000000006f9e706ede6c00036f8a7008c60200036f7e6faa7044e05100040000000000000000000000006fb76ed703aa00036ee46dae6f27000000040000000000000000000000000000615900016d1d7296062a0003707972eae0d600036fb565ec0002000000000000000000006f6006fa00026fe2d67400026fc3ae600002059500016c1f066b00027205dab70002000000000000709bd97300020000b2c40001658c00010237000100000000000000000000c0460001dc0d0001000000000000d8a8000100000000,
   unpackTri 131072 8 0 8 0x57e4604095f7d7fb89717abe227ef4d9b199b1abee678c932549a886a83d5f9144afa22b4eb8a84a5424b573c6691767153b659858534d27beaafc8c0cbcf99aed119061d114d1eb277beafc8)]
private def L : List (List (Nat × List Nat)) := [
  unpackLow 32768 40 6606 0 15 0x8f225240b831732192e409c8070f96299640fc9bd1389379e47ccaef3b982f827bc4b3312b22c2c53a4cea99bb7cfa4ae4dfe94682bbeea80e3c3b1d1f5c3d9895295ed2b1450bcc4516d62c845779c6715f331125d760bf1384282e4d50a2c9a37306e577a52b8f35228a4d4899d1084263a4d3c89618ab2bbf28b08d4121923e25538bfc94bd31584de0aee4d491f344c34b4e94a431766a9894895df9668406c9ab17af2816549cb7615df991e48949ab94bc2c245810aef4bae28e6501cb3096f72bbd3028aaf9ac62978577e7da168b261c577deaabf3e2bbd3734aefb0d7,
  unpackLow 32768 40 6606 15 14 0xb4fcc3f1960340c4d1cc309ab73c90eb78e63947c324442e49248ad127da6d8ccab0f671b1852a47181612272445f4c1c96072d2e7c3560c90553bde57007968dfc32f25b04d18182731fe5c44c9f176131ba60f4e6599f9353a5bd8d88199d855e536494c97e02cd466097fc168d3fd282d072f892c01f8564ca2f220520e256f841116632eda357066114f0248c558890914a42bac5ebc96914ce2aa8bc9ca411a1236ee7ec4a8f1c98227c5af4d321afc35084b3cc91195137525ebe1da15ad2f4058c0ae795b23b565430874ad0c2e9e5030b24979d305867f4a9196de35b06244f811d3241d06468bc3c4361f345c18b271282332c7a18a650fe7720c6d10560823e27bc39e8c059545234c3398e1210e818d03a04a2b137b30b4578cc6f958d26c855f0b229ba55c426c1cc8d961338fc61d486994f02dfe65a8da3b8632fd65758c123e9b28305790bc796ba303a593ced4acdc31066640e85905034bc62ace051d912e946d2cb2bc7141dd03b1c9948f8d235a576ccf7937427a7082891f124f38ba43909de8b37312058b882a0e9320205994a2794b428ac55c0c6319ec293857818929d3e23826020e6b99e44cde5d08cff198d26c059dcbe4969b30e10490b831a282d1c4efa00d96e93986503cea117923f203110caf9a7133ee7ec1d8394952d6c44189ec181d318edc74c7f11bc37c26088e8617c9313880b0d3a1bab3088643514016705b450480e4833a21bc263b0d8997fc2d4a6914d3297c238ba62f0eb218ba8d08671c91a17ce5958621ce0819c92c326938ca1990837b86904c3116e4394a7cd0c68a3cd,
  unpackLow 32768 40 6606 29 13 0x1ae122f25d5cd4a93e5376c3490d5718fb358a71e8bb4a59829f674108cf141e25b8780ca2119ec2eee91a08f8a02d330058f0d561a8f31a65b3cc309a9a32f30a34b4416451d1e67c0b801d5a4322786d3230d3537ac67190d4189c347e728cf5997954ff66c50af39863415c6cf4d8a26f146806e58d3899152d984340bd519ae331a61acafc19947e4e5c48a949846328c605095e1e072b6c6b00b83194b34ea6c9884792df2a4e55b0d5598fe324047b8a131ad038d46a1cbbb9dff2ac86df0ec999bd355a7820ced9a7137cc5e9a29f1299327859607db13d1287c6330bd49f112f0e4f9cdaa98ee22724d4894e9987255a5f44be0176e2b60620cb45230640845784d7b93ad2b1a5ae0ee996062c786cb8bd6184c84d641688e4161226645ac4c9b1a2c25f63d092131b063a4658809821219367c5eac84d957b30fc7e08c481a425ac866906ed807321965eacded93851ddc1e6cd86999223a02e1c64190342fde4be0cae92082e606be4a3e1c7e429860a48ff200d296e6114e881a1932f66ae0d579926468062811fa1e5334a64740c4b98d519e85e4cedf210934f8c3f8be099c134a0f49c9b81545299462d89ad17d932be93e4ee0125f34e4693cdbe17413018630cea221de34725c188ae165e34424dd90742045383a6ca0d1e98734d9a5de20e614ae276c6850a61121535284a94ce5155f2f96a7b503d94f243a64630b121ee92c9c5d70c1012e92ec8582c726170d393c5ef8d531c9e286e6b910311d32434a5e60f50c133242a6100a4592e02a845454abd192f4df274fc78914d62d7c6874a16149033ce63149f0163138fa5a24fd497652e12563cd0f14fe473c307cfc71b172bf65db4a971b7137fb07f8bb1973d2f8464fd3979932330037009131a0334925724c5f15d136f243bcdc893b32e7442b0aa418db81d44084aee97f020a8482c9f291e529704dbcbd717983e8e4690b9d33ac349c763cb4d1ecd2afa655ce6594942d887c14e389ea91d505198c111e0935b87630ed7918b3c6c5f38c3e9cef33e70b68a8911472742605ca09af45275a68110771c4d32ca7d2cd96156638266ca49c4215d1e34b524fb2980429186474a8199d9332e77e8d791560331e8019d1988f04f0e755d35e174b27fa50f4b709ca231966ffcbbf99623ae262ecfb41ce7384e6b94a2b1bfb2c8e5c58d369857353c5f68b749a5d2ec45decd5f24c3,
  unpackLow 32768 40 6606 42 12 0x363c6d284f7a45e27fa75e0bb69daf3a28650d18895e544f282148dd20201b5e60b8ec719271d06846896c99352b1a5dc51e6168b2cae63d4bb418873ca30e5c97895e626d67ec0af799f838dc6204d061235325636d102827243ae45a207b910a92d2474e493a1c1434f67270b1c9ae928385db4afa9a473798feb085096de3bf436546cf161b1b2c56f8bc814c9300e6810ade9ca135aa713d1a1166c25908b8491823023afc6938fca19d837ec5288d509a823fe07d213f797c7222a7ec8d1617b931e26948ebd905f3f6c6a29eef112a1ed65404a6814252a1c6d9ca378ed12d2a6c68a00991737367278b751b9927187028cc5993e351e71e06909db1381a5b64b681b86434a66090559a912eb05d64d149f093e65202075a9346218c4d64a311289294c6258a1299ad31d65c54c919cfb36b857a4f0297d334326408eba9caa37a076dc8f21704384a898c9a91cc235a44c48c3e12983abc79fce8c9aa157526244fb89b93933e4eb49ef9b7329b057f8b051af833d487c50dda123447a538cbf999ba3e6477a0bee967c2d5864f122f977339044d0cb949b39318245c0bf9a01f32946b84e102fa538b0f8b079c8c94292c604875513792c305f88a629727487a74c51519b35301a6ba0e7399aa3782703cca4137a294a6430adb956038a481b17c516bb358675f4bab183e352258fd0a48ef52f7a6cb1c619113259644d0b390f2e2b665340b7e0dd52cba3f789a099cf37466b14c881dde39da4dd4a8e19023866962cb5928fb51846fb06858000368c5c94faa192b36600cf4a69956829022d347e711eb2a76339cbaa94d12a3c6050a10194d2c268520b09927327b868a0f0718d62e3066185de8af83d007cd8cb2123228d0805ca4a994a2b0aa4b8ac217fe2eb8f558a2f196a237041106de13682b2049cca661871262875b4af6178e26ee7d88dd2285b221c41450b79a4735524dfcb5f9cb72a746878e2c99be25a0542cbc915a235649aacd68a1c827e8475057390a136f06888e45170c3560ff90b951acd24f65a94b20198631de5d7cbba9d1b39fc6294f2f19462ab870d4e939c583cea565cecd96722fc652c8bfcc3be318a6020c3810c928ca1a10c4e9cf124ee26508769a1621c2347c92612c7319e6d2893f965a33385390db718473c2071d0879948f250257a8edc1b1325f247f8d44972533c26b14bb417f5368468e08d019d836646c10cd797da32526280c11980d32da6ddcdcf951d32346760f7b1e4c,
  unpackLow 32768 40 6606 54 11 0x345673e0e90a5db43ec7644a5c1f3a23e272f4f1b15b127fc59bc7379ce2482a55f8a5a1ede33845798db51f4f383e6928c73226d3e55112c98c92f5224e5198a3715092bb66e50ac5181f272c4784bdd16c734225730af220b2253a731cd4f1c102f027988df71f2944508a34ed19c5c26944830ab1972b2cb27208f579a9a5442621cd5e1e38871055f8b9b14602bae4c00c039cf32a9a5cbcd5d99c8444462fcd5d91ad38745630f1d9b134b5288f8fae21b173605fec61203bc35ee52d0c2a199331e83198f5016112b6a2d0c8d192322216545caff11ca2a026e588bd98b033c45328b6da4803a2a5fd8d98988535e86e292de9a5332187e9481a9c5433ae92950e518542ca25c049498d6d3472786cd86147e4d9c65c0c279b6e82be5a78832937135a25cbcba61a072a6867d4b2f9b4122425d250891f93265a4a98552871526e05cd4b4f15a731805f48cd4194835ca6e948a89adf34950254a8d16293c8234d49e190241e804edc934933929fa5d9cb8a9aca30069de8fb41b8722887e7ca2e9fcb296c5bfcd4b9a7a23a6b008c0b20441ff67f04a60191739e29c9d0b71ac83d924ce0d4292b71f386474ca51662394ef318b4d141c2c7469a0abb0eff27087a887fb9dc233da55108811fa529b673649f81f8a57aa3cb4f8a99a71b5e4d1d174133c34883d5d1e492813d00664c8a518682c2260ccc369b3236086589f35963f21e84344aa416bf37204a68b8219152c18546d18c8ee625244c60e6922e424b48014d548e912c984e98f0e167538926684dff98f82c5865e90cb176936586c9ca88960030146c84d26408e2bf463d899d90682ae67538b9e97ae385a5428f251af53bc8343cd1ea24c449c6f6498c18da426c7260d041cdf30265d3d4c197a036568044d231bb42aac68c50e41cda33a86d78c9919cd3efaaa3e24c99c7290e5dc8cd395b5337e8004c8d9cf333b0692cdc69b992ffe46490789c06283244e8b329764334e7295066914d22086c28baf1bc341185aecd509585347267c0d9a1a8333d0b8922501767491e7fb8c7e163036225f30cdd966d3a947054ace18c0342c6ac0e0a15772a126f6caef183a34c66010f6119d72af462e4dd91ad335b26b90c79177335f86678c3618e335fe6b08bd526ca,
  unpackLow 32768 40 6606 65 10 0x39524d60d689aa1439c5920d1b987f33404d34f2814f62ddcafe8b999b705b08479865f82631eca586ce4b8f10282629a8ac4181b24703780b429349265a50949fd972137c05540b299e4f348677350ad1c0935509f00c1797a136a8643cae697ad33a65e28e7992bb299c803cc2d14b63e0e52fcca11b2c3cd45c64cf01e7f3c9a5188a49c1bb20d4572496993512e944514ca193e5356659a0e229fb8464e5db8d59942346086ca8c9b98032cd669b4d3096cc2a8e6700bd11b4136ce50611b19b9b32f86844bd9a51f32bb077c7fd8f7227b258a492613ec30ce5528a7114133e845c090c50e7235605f4ccff97ee33047674b7c17244c125634ce99452298674753c496bd3d7a70345d898052ff253d0e979a0c369e68d9dad10511e9a500894692a4285e6bd0ad216af32de5f4cc641f4f20748630960978e263a46bcf859c614f8c6c3cf98992a38324ded0619ab92e584a0cc3516b9367c71c89b9abbd321e7a90d9897173412635a07a1b4a2cc457dc9951cd53292766460996b2362e52f0ae01cc6373c6308e0e1ce736626424f708d0e3d0654dce133e3f233c78f9012941c2de425d8db9162e30bc34108f817582a844e30ab513553128644499514693aea60e0b99921137246ae12a11b66205e5650aed9fee1c40597086614c53c9c51b510d188e4b786c04a759a343f345594fa9947d388a66b09291860309a5fcccc7c0f22bcc5f50ba212033ad67770b1da33824aa84209a427d03be27694d60973636228118ae821ff1c5259c8c4696e6344a8da89d8190c340052450d316ec30f464d4cb116f6388f0c2c9ff146329685f44c6c185833a23230b73992430887e30e8f99ad2d40abf4bda1ea83f245fb0eb51e5638ac68c8d2c19292bc67084be0ab7a278e72c8d8410991be66facdc99c2a3fba65f0d599bac751e42bcd2c9a1c2f626aa4cf7954b2af25b1cb8a98a133ec6a3cd7b20872ebe5c90d151d4431707a30bb9184331c66d28cae1e1b4a986234d96196f35486544b55979f31965d40c48977c2e546cf8cffa6c8,
  unpackLow 32768 40 6606 75 9 0x40e88618bd11e8832e0744cd5c1604410262f4c959aa82ec25ec8f8a1c982b0858d0c6113cd3fdc7aece649c3b35585824c759bc845945db4cdc42b426684730b2093eb34188e1094511103da44f250399590360252c0bc197de3a027edca3618c5340e7054cbb15d42ddc81a946e185e2e1a6378a4815623a5861f4d21167c30006a49fe090c822d650ac935962c23645b28a2e15703b1e8384f0d135a34246918e1f9c48332a7e28c7319c520ba4db093798e932e47bad12514d62b04712880a9ccb291e57a0cb21994378e6125f2a0fdf24864124a3e94c622a658a8c22118737a64830ebe9e50331c7b40c7819f03aee5240b64179f1f62721cf2e182024b86748b1e95e6392e6978e409df831f6667ce2a9c2739ce6310d44442e26405100b6813ba2c5e5eb0aa616123b3a66787ce1d5635fc55a0a5d9bb82f626604d38a08e2d762f80c809802268c688cb163b2c2b946f99169130a22e423e08121c782cbe30f490113ac29ca480cb20975d2a306ad09f793d62fac6534ad3193a3c186210ce39ad02b0468b8bcea6b832aa70e8bbf9ba42d005768f951916495a55e072d9bc5330e66b917a1c9844ce5720a3a18c027e86958c8dc279284a6590b619a4a2c6863a8c341f0a337664a4e8aa35235245b9c9880bef35c6649d0bc121a385051f0c829b7b37146ae8b909ca635a30528b9f197b3ad834f885d900626be51f099e145a2d4474249b298692eb479550649e183ca05b2ca389b9836bc745d09c14d141026d98d7815292be039b0a881a1336066708e0f109d34b86e04eca1ba0330c67e4fff196f3048672a3ac95cc35105b44a821d732e5e72b4bbb164324466b98c6e964f36b25b011481c3125d66058e5c1bdb2e9a6490e629760328c5fd8cec1a63484666d4c031b1a2a346644c0d97ba358e6118c29986834ea65fcc13a34d,
  unpackLow 32768 40 6606 84 8 0x362a62c11c5a046337e50acce412b4316835b8ab111e43d8a6340aaa1c6069867ce864b05c3360851f4c95984628721aa891d1238291e39b88f7929527746710cae16ae3056635ca561bb62fc67ac4e229c7d30ea5add03a1aed30547c14cb217fa3fba61a0c1c9a6a38527a449879c66342e6528aff8bcc33706da0a201996561a6890efd9b3989d84cf092a1a6f37245fecba4993034345770745a31237cc58a8a3c1dbc279a7748cf41d8827e4571100d180136248bacb06bf7429a05280ef6905c31a22964b9b99012814374894018c220b44c98a66161e365e7178aab97f93c346abcda5189053ce45f918818992fec4ce0dfb1e442bc268f0b799811359470490771a9b29c04ff0f0e958b417471192d713e837146b0cc1d9a552c507624d83440b2b4a5df4a65163934d06cb110c997039966b24bab933d3cac9980da9a10441a8588c74f99c42dbc6a08edf17521e6650d4c95b4373b5a74488f912b53fda4fecae89546296e6994be0993c71323dacd8791ba2b7e761cf1a1a0a30d45ad4abf9e903db24da8d9220a92d246050e6994023e0456e9164974534e8722cf2a9409329670f0dd4983331286628b621bc333ea5ce4c8d181f3714af5a27a96d02c003f3cf9c94c925426a28d0f20253122723cb34237247bc5c3ccb81cbb3c7c6a84ec898dd3aa27a1143c98e12a0873690ca9b7a2b926f28c0f9a8039a66790e06190f368ecf7dcc21dfd38de7be0b208f6838fe66f4e3514362d466dd902517633212691ce6e990a28f07404db5981d34b25bb4d7f1b642c106274b1e1b5b360867e4bdf973030e06dfcc19173c2c4461c0de92509,
  unpackLow 32768 40 6606 92 7 0x2a2a61c8ba41dc73c2e72b4cad0fb054e0722097397841b6a5268e431c152f784afc82e1b5d2fb04854b1a994722b86fc4cc79ec832710b90a5d8f552ca86428ba314e22dbc6178bf7978d2e4645a50389886380263644cd1eaa3ac87e60dd915a7342e6d1485719fd35226df177497ca3328820c90d98c12da25a94c8597cd366c5e69da2933e1f6c46f08fd178125586e50a7499922fe07118dbc9c6d29d67a753be21123476528c9d60401323c7f60b2193be26806fa47951ccb29ca6a788e91a464632d640aa191cc3a98495c9d2912a1c565984d4c951732009a20a8b9d5c3c4e7e10c199c911a884b84ba72154334681a8b02165433568ba4c4b19d8373654ac9a79a5a3cd099a0a831b1f2b3e59c8d579ef039d65e88e1f1bcd33890b5caeb178a294c429ce8e1f84365e7b5cc9d97682c80600116d93fa492a3948d58a5d242446a10c869bda373268ccbd91b4a3636550d185133d2fac846cf1b9c48283c6c0503399d836646b68c6b9d2032b8a88224d187838a66030d1e1c8b39647890da09bcb2eb88b6cc611e1e40a662706e2962b2e0c53fce4295541e8a60d8accb3842a60632c8149e222c2a56a4be89875387a6238bac9b777a6a457cd6796983a505fe8d68136938185e60b9d148726666aa127c187c2c5a4eb8ca520f02d6a6a18b8797a73bcc633cc6e9aa33b646ba0cef984c2fb65ff0b2017cb309665c4be894c2313e57f0e2b1e28,
  unpackLow 32768 40 6606 99 6 0x3ef04360cd2153e34de702098917e33bca5860a8f8ddf404c6928e6b1889269c7b953309822524a70608e31916395e513ce0e17fe35625fd1f208f162412422c8ae94922c0e588cc8d93312c44612ce79a0ac3d3078a0db9109048de6634e901ea92d606878d520fcf22706f0c9ae94bc35705aa90f19b722dee6cace2c1e7440c65620e7fc15522aa5c4ca8214c22f446ecc7f51947326a7238d889fa52fa26124ae499e03cf87914a7c9e3f2bfe8978dfe1c5d361a773ccc219d344caa440a471f1a32f069fccaa983c21be64c0d5896873b511134baf966327be61b8c46987f330e4340da2170425ce7ff8cdc186d46de6c48caf95593e0a5ae49649ac92b8a6ff0c909bba297e641cc1213e937aa620487f26e738d85ffcc7518932ca0695e23e1a3f2a8a4c9cd6897043f1c348913b928d2d0891611311c321ef0aa64c14a08e482c4348d249b3a1f6c6e40eaf92c6334666a4dafa47223de5ac91711255300e633ca11152a357c69ccca7941d7a1e6c30cdb17a3350e6aecc43936330906988db81427345a48b0f4f9cae37405e34bc59eb630345c90e411c2739925898d7f9a3f3a3e6dd8a7916eb25de76bcc8f9a783b2e6620c4918ac33286ae8bc325c3,
  unpackLow 32768 40 6606 105 5 0x37525658b959b5435ee52dce4f1cf94686705479d9f4131946234f2e9b54396a7eccd3f96a22a8665b4c461d0038126754c7e1abe3b3869f4c6dc44f1ef45ef4cdf14ec304873aca6495b535e055509fb9f2d4776614cf8893a833924424d70170c406293e4f8225ed5c8268b468182613b8a649cc9c1c342b921d80992918c214034609488ef52b9840b4a9c955e26384d4cace17ad35d87cb4fe1974045586acc89ba1e737946730d99196033a683d10921826359255d0ec81ec646d25448e031c721d667c58b03993b337e60e8d719a4d3e3a5ee233919252aee4a38b901c6a39b26654799a27b39606ac0bfd19b9303a61490329db030885d0d0fb8be642f44af0c73402a27de7b20e0f0dc83498396ce7393012aa23fa0a41945a24584be49879208435c6654a1197ad1cac71e8b5013753c0864a8c8e1f57363e72dceff17cd31fc714cd9117852c2e63b0e8917593a386344e029a8442d65bb0c5820882f5c6040bca990633706d24b4718a435ac770cc75a02b,
  unpackLow 32768 40 6606 110 4 0x1edc72b0b33a1f139da39dcd9f180332fc7798d7a9d872dc85f18ded194830286760c693e062cc48894e5293cf28422ccce161810257c3ad49c9969d26c03cccbb2136c2b185178ba5971331b063a4d3916a739ca80b116e197f24ac6018e301fec25405bb8c4a999c32805b78d5199f638c069045b3176032625dc92021696434a5e74ac097a7286c7118d0dc26a2cda6eacb8e15b52cd873a8ffa9dc02ab47d5cabb97da2e60799088b161b44fc404492c1566269a6bed05594f72a0258b8c5d31d62e664e98c21175921ee5a78967973840725f00bc21d64792e5084d5195cd3d727160f15944c25d26c10d721c8232766e80f589c6329565920f84a0032ae46f64b2a99952f806158eae9a58403e64b4cd696ed292669e0ce8979337ac5f1ccb4993031be716cc31a3d0,
  unpackLow 32768 40 6606 114 3 0x405261accd891552f266594f381ca7259061a0c181e7831e263f0cf397d232e25f04ed798a43afa7958b7395723c505c0d2fc157a3f16685098718f9364a69f4c86c92c22f6642493b136a26ea5f4c7409ad925525c891939c8e233449f05f68ec42e865970c299a3229085608d08977e35625b34cd297e532a6f854b6315a3309a45a4898911424b854c0ab7903828446a1ca5396432c4868f4bcf185f33705c14a37159833565be50d319f9271e5674cf81d0c32b05938dd217762edc7ef0cb498473c766a14a1e979d32ec6c18cdf9aa432bc6050c961b4a37ee61d0d3ca75b,
  unpackLow 32768 40 6606 117 2 0x29c27c24f5d176536b86c50aea11fd2c7a604cb47206239ba60ccd5c1e9f1f486748e25159625647ecca91adac2c0a6c18cd99ddf25546344bb6155a38525b70cb11bc07fe43f70e3012ca408a65f4ca995ad2b6672c0c9b12fe370e6f58e6b970626f853d4d331e5932e66a54e1299d23ba46938da09d6e45c26250cb218f92f6a66f0bb8189d38566738d1d982a344681a8bf423dc,
  unpackLow 32768 40 6606 119 1 0x2a667240c6c130c32ee688d0a19d9e313c7374e3716252dd46050f769a522d686e4cd33181838605274e249e8e46485a88c219c3626e06444c411839391c6880cd397e630fc7a90b74a060]
private def d0 : shiftOk pts D 0 = true := by decide +kernel
private def d1 : shiftOk pts D 1 = true := by decide +kernel
private def d2 : shiftOk pts D 2 = true := by decide +kernel
private def d3 : shiftOk pts D 3 = true := by decide +kernel
private def d4 : shiftOk pts D 4 = true := by decide +kernel
private def d5 : shiftOk pts D 5 = true := by decide +kernel
private def d6 : shiftOk pts D 6 = true := by decide +kernel
private def d7 : shiftOk pts D 7 = true := by decide +kernel
private def d8 : shiftOk pts D 8 = true := by decide +kernel
private def d9 : shiftOk pts D 9 = true := by decide +kernel
private def d10 : shiftOk pts D 10 = true := by decide +kernel
private def d11 : shiftOk pts D 11 = true := by decide +kernel
private def lOk : shapeOk pts 6144 40 L = true := by decide +kernel
private def s0 : sliceOk pts D 6144 6606 40 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 6144 6606 40 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 6144 6606 40 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x031f5bd : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_of _ pts D _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) lOk s0 s1 s2 ψ hψ hmask
end Mask31F5BD

namespace Mask32E7ED
private def pts : List Nat := [0, 2, 3, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 20, 21]
private def D : ShiftData := [
  (unpackInts 32768 11366 81 0x2d2d5c5cd9280018000000000000000000000000000002c5f59860008000000000000000000000000000001646af450004b1a58ce0002000000000000000000000000002c793c3a000962841ec0004b1421138002572cb89121180030000000000000000000000243d80015888a4200012c2b5f36be6c001ac645862b7c591600040000000000000000000a86c000a99f849a000967a298b782e000d632ac1659370cf8002310d5e3caa940018000000000000003e500002b0995a3800258fab49213700035a78a5c40012d2865cc00094162ac50004000000000005548000671a80014e54000400000013f3400055e0b7eb0004aeb15d600020000cdc0000bd7b00031a6c00080000000ab3c000b26d000200015318001,
   unpackInts 65536 30141 81 0x75617a2b058f000376217323052f00030000000000000000000000000000000075c576077656732b7293dce3000675c575bb0877000375a17ded00000003761d75f873ede7c1000475b774ac01bd000375ef75f6e33e0003730d0a0c000200000000000074f6e6f70002759902270002768308a00002754073f7e5b0000371ff06d40002799d08b300020000000000000000760d760573a673bee1f00005747a751275da73a5078500050000000073dae10f000200000000000000000000749a743577ebe5c6000474e275a56dc80800000400000ee600010b2a00010000000000000000000071537245e2a2000379516bd70742000308c700010a800001000000007252069300020000000000006f4ee5710002de1f0001000000000000e32b00010718000100000000000007810001e737000100000000000000000000000000000000,
   unpackTri 131072 9 0 9 0xae7a99b42bf2264cb4bff57e47488e6bf32a95576df530230b729969f42abd3e86bb2e3c9b0dcd79e5a92af5ca0c64918e688b30339cd44f0095f07d4c09d9c4a1ee763b1ed09a7fccb2d5f872f4a9e3bcce52828f4d609e5f52346726aafba),
  (unpackInts 16384 8063 81 0x1eb17fa56ae000c0000000000000000000000000001f627f340027eae24c000800000000000000000000000000000007e0df667fca3d20010000000000000000000000000000261500025ef000df3e7d45fa17ebc0040000000000000000000008165ead0009f117b82ae0000dfca7a22707000dfbf8872734000c00000000000002f5000040007bda21b0009e1084140028205db4f2a40036a85f52000800000000000001f758684002bd380017fba53d0009ebc00063abe2dc002afc000100000008528001e5ac0017d99d3f0009c4409240028824b240009f32d1d80027dca0cb00080000001f8e000709200078de000627800060fc00056450004b690005f540004000,
   unpackInts 65536 30503 81 0x74ac7a1079b2084b00040000000079cf7742e0f90003000076df7b8e072d0003000000000000000076f877d50b1300037732770310bf0003772376fe0eb60003751e77fb09670003775c76abe6de0003782109c000027754e68d000200000000000075f4747675a16e7f08a60005797177d076467a0d76c4e59800060000000076fc06170002722506dc0002000000000000000077c573a779170896000477547723781a784de54b00050000780c0000000276a0eeb6000200000000000000000000736b731c08df0003769f76b97570e4950004053f00017859054a00020000000075f67972e4960003000000000000705108b70002e01e000109d200010000000008e900017a73e5e60002000000000000098000010c240001e8cd0001000000000000000000000000000000000bb80001000000000000000000000000e06e00010000,
   unpackTri 131072 9 0 9 0xaec59b952beb7a9813f3a57c4753029d07298e57e2d154e923736c39ba8abbb3a3173a829da3ce5865b7aaf799a00cd3be6bf7372e9db54bea95b972f609976cc43a27e92947a10c4eb455f9141039914cab223b532ebf9d53cf3fe8dc0afc8),
  (unpackInts 16384 4519 81 0x4accff95b480030000000000000000000000000000467d11a495800347451ac481d35f001000000000000000000000000047311768c40003487917f0fb1ccd00111ac3fa8d5c000c0000000000000000000014acc0780020000000469901a6a94003000000000000000000ef08b9c0023dcde8400091482fa400228600010000000000000000011ad23ed810000c7eb084400247c8cf600080003eb5ea600093fa3538002000000000015fa0004aaf000642b00051e1517000247012bb00091c241d00020000000000000000005e0000511200051ea81a00024df40010105f76000971400040004cd8001aa3800100000010000e2f0005bf2000668f0004000490c001,
   unpackInts 65536 29199 81 0x71d071f77380743173d0dfe7000671207122708a7688e085000500000000000000000000000000000000726b7005719171b5e0f6000500007409748b002600036f426ea27c08e025000400000000000000000000000073b07161de93000371f8723974ede2ab000470da74e27201df5d0004719d028b0002721171f506ca00036ea67a5fe03e0003000000000000000071d1711500000003000073dfe1070002724e767fe3280003000071c300a400020000000000000000000074e672cddb510003dcbd0001721073cde44a000375f5e0a200020000000075d7080d0002721d7049df840003000075bee263000273a3e1de000274d9e10a0002df4e0001014c00010000000000000000000003cb00010000dc890001071f00010000000000000000000000007028dafb0002e0050001e0c900010000000000000000e653000100000000,
   unpackTri 131072 9 0 9 0xaf629d15abef268bd333f57c0722ffa9813dfb575acb0c258b531e596be2bf226d1b33c69db4d12e67242af769ddf4c576625936fda367ccc315f9143a2a12fcfec2618740469a53ccb315ecb39ef97efcd14fa9812d889ad0c88828f96afc4),
  (unpackInts 32768 7472 81 0x1da73ec45b040018000000000000000000000000000001d2c3934747d78a80043a8075c4efa1fbe00080000000000000000000000000038e074399d900033a567148c08800339f0759d3f9000300000000000000000000000e7ca09b1c00000ce971f76000476f59ca800200000000000000000000000d6e8f8900047dfa20000023d8057b00011c6300000008e7e9da6445c000c000000000000000e801675000400000001f88679a00080001e1636d60008000000000006ecc000ba8200024ecc0009d2d32b60008ec896c700047921dd780020000000000018d800025d04000b23c00026fa0000b15d000273a9021000244002fa40011a38000200000000000929a000501c0001000047d000090bc00020000b1c0001,
   unpackInts 65536 28125 81 0x6df76e366cc96ebd6f0bdd9400066e516aa06fec6e0ddc8b0005000000000000000000000000000000006e4b6de570bd6fbdda9400056de16de40000000369da730b6e5cdc2d00046d946afedbb500030000000000000000000000006d986d2cdc8800036c9e71666e45da3400046dc26e286e08dbdd00046da502230002713d7003dc82000300006a93dc1600020000000000006eed6caddc3000036db46d99da4300036fd36e45db7900036e5c6d77dd0c00036dcc6bacddd6000370c8dbb2000200000000000000006d5fdb7a00026df7dc9900026fe0dd8f00020000019d0001000000000000000000006af9dda30002d7a700016bfcdd8c0002db8e0001dc47000100000000000000000000dc1c00010000dacb0001dc0d00010000000000000000000000006c43dc700002d9ef000100000000000000000000db2c000100000000,
   unpackTri 131072 9 0 9 0xaf2e986c2beba62853cf45725cd7fa745f318c57e44df0a4a2b3d9d9700abdca7c5b3a349cef4dede75e8afba9d5acb6c67e193ab99ba14a3355f913c9f9c714c8aa6cf92fc9a2b04d4355f533f41ea606ef5a682bd4c099b6ce74e706eaf27),
  (unpackInts 16384 6464 100 0x1e1550000020000000000000000000000000000000191c61f44e7000d94e5ad0002000000000000000000000000000064bd98c7d100036515a7a887800365b19a9000800000000000000000000000064ed95da958003690d48f0009989656968f000d60b493c00200000000000000000000061e11410009a18650c000000d87717e80020001904651c00200000000000000000197b29e8002618d6eb9fe8003454c00167d400165719b982840036249c040008000000000000018e971c000265f53f30008000197c0016b3400165059ccaa8800370fdc7a0008000000000000019142ba400253a8001662238e00098c6c4940025ff5b8d000991855bc002730800100000000b1000100019fba3b000266c80016ec000157d000168a2a20000994659ac00252ac00100017fb000551c0005dbf000645400066030004000ae3000101d000198f40015674001,
   unpackInts 65536 29579 100 0x732174ee7523e5c8000473af731274530593000473ef73e4741cdfc9000400000000000000000000000000000000735a739271a603e800047329731374ec06590004000000000000000000000000000000000000000073cc748c714504650004737b72b677c80b67000473db7381730b731704ba00057287751b095d000373cc73d9e6bd0003731671e00486000300000000738572e3765fe39a000400007441739d753c0484000473077376726d07910004739173d071e1078f00047413729f0118000370eb0775000273f70405000272460c5a000201e2000100000000000075f677dae34b000374347543dc5600037182735605b4000372fa776504bf000373a2718504c1000375a9e4570002066100010000000000000000742be0b7000273fe737b01c7000370fa00f300027303745a042c000300000001dcfc000100000000000000000000706804e800027011029000027681007d000274b405ba0002050a0001000000000000000000000000dd520001000005b2000106330001000000000000000000000000000076ade0a900020bae00010a70000100000000000000000000e352000100000000,
   unpackTri 131072 10 0 10 0x2bc8250acafb29cbd4d0995f8f3b089de5ccf415e0f4b99939b4c71a6dd6afc79784ce56691c53f7c99f02beb6537546149bc74eb969039385057c3ce97a6ba1442795db4cbce5df737c157cfccf4a776d27bd9f8f4dd5a58e12d8ba2b6abe06954b47209b57ccfde6afd35f993744b3c67418af9c),
  (unpackInts 16384 7631 81 0x1ddd7ea5df2000c0000000000000000000000000001dee790dd57c6b40047671e39793223a00100000000000000000000000007325d67c9b000376a1a25644c0037761d364f8000300000000000000000000078314ed00080000001e1968e40020000000000000000012154c5c00265fc4700009d557fbc0020001e18766e154000c00000000000001e9889a0a3e000dddb68fc0027d055bf0009ce6d300002893ced20008000000000000020e4000526c0006fad0005d95854000276bee2e0009d7c8398002593800100000007ed00016aa80016264001d1a40017f640017779d6c000a0792b040020000000000000000000017aac001000183200040005f740014800001,
   unpackInts 65536 29405 81 0x7321737474686f3b6d27e2bd000672df72cb74937948045d000500000000000000000000000000000000723870ee79287daddff4000572ba74f3065900036ffd765d704f048b000472e972d6026b000300000000000000000000000072fb741a6fc207b50004716076c4772fdfc00004731d73070146000374f573ec0435000371e80000000200000bce000100000000000072f47217080b0003733d79e903a4000372be08ad000272c276b207df0003720374a001e20003788d04b70002000000000000000076330153000275327b16e1fc0003013a00010000743400e6000200000000000000000000717c037400027670dbae0002771504550002dffe000104de00010000000000000000000002bd0001000001da0001034b00010000000000000000000000007bc20264000206830001000000000000000000000854000100000000,
   unpackTri 131072 9 0 9 0xafbb976d2be1664d739e6574152f227bef41a157cecd73660473c75a157abe72529732be975dcbc0a58eaafc89e17ce0de67b5444299294d6e15e1d31399aa4cae0676fb2f66a3fa4bc555f913e7aea6072582629bd4c09bde50de662b6adfd),
  (unpackInts 16384 7770 81 0x7e6df595f5c003000000000000000000000000000078c1eba8bc00037955e347829bd500100000000000000000000000007c557b805a40037982005c1c800379522e97ee00030000000000000000000007899f6ca8b000399727f80009ea185980027f221400008000000000000000007b012a0000a096b78000278f55720009bb476cd65d000c0000000000000000086e604500080000000000795977d0009ee97068002000000000000000001b260005e8f7188002696c6790009e58613800280b00010000000a86000151a00015fd400178d684500099c20005b9e00060c5cfc4002000000081c40010000001ac0c0014cd4001a484001000000045780018738001,
   unpackInts 65536 29816 81 0x747d740776e7777176ef06a80006767a73af77417240e35600050000000000000000000000000000000074df723c710b6c8605aa0005756b771675ece2cc0004760b767c041600030000000000000000000000000000755f73276ca40755000474737480736be31c000473ef7c73e1f1000374747401dccd0003734e0490000277e07586e27c00037b89e2e4000200000000000000000000748175670b7d0003748f71dce8070003737c70e20539000372b2e2d7000200000000750374dae3650003000074907411e519000375c5e320000271790aa000027523000000020000000000007735e0b5000200000000717fe3520002e3d900010000e28e00010866000100000000000000000000df8f00010000078b0001e6c600010000000000000000000000006fede55e0002071b0001e2db00010000000000000000dfef000100000000,
   unpackTri 131072 9 0 9 0xaf349cecabec257c9325657be4d8ee6d9d3b5957d24dc165fb537079b2a2bf23a91bd4c09d444fac6638aafb49cd04fd069291479e983d4db855f793b1c961eccfa250f344f79aeecefa55f913b98967e4de6e6921259fea60503b65e5aaf9f),
  (unpackInts 16384 7555 81 0x1d8f739d7e6000c000000000000000000000000000000075fdde17701dbd001000000000000000000000000075697990009d7392b800200000000000000000000000000007649ded000000377a1c700009da8756ddb47ef40040000000000000000000007529e0bad7c003796992a0009d6c8cd97aa000ddc57e0d2ad000c00000000000001d7c6b540026bc800175ce0890009d40e1b00027224ed40008000000000000016ee9ebc0028c95b72000ae4d0005bdd850000274e5bcce39c003a7e0001739571d0008000000236500040006e66f5a00080006930001784b1d700080007a2800100000002d540012e50001b5f800187c800170fc001b59000177e00015aa4001,
   unpackInts 65536 28754 81 0x702f735be1f80003000070cc6b97e0a8000300000000000000000000000070d76efae2d8000370546f136de070b401e00005703b6f83715f714479cc01e20006000000000000000000000000000070517000e03000036fac705c6cf3e0c1000470746fea71287588060600057079717adc6d00030000000000000000000000006f886e7c6d7f021e00046fb26e8000f70003716271647afa03a400040000000000000000000000000000708bde7800026ba26b60015c000370cdda8d0002722b718403b0000373b9dc640002e500000100000000000000007100dec2000272b9e17d00026ff16dc8e0460003000078c402900002000000000000000000006b52decb0002723a01f80002deba0001dae00001dafc00017027031c000200000000000000000000dad8000101d500010000000100520001000000000000da5d00010000,
   unpackTri 131072 9 0 9 0xaf5eea602bf0e5db52c2f57e4753025ab9348c57da4cbba69f332899c24ab8e67e072667a1d24b2d66d58afc8e96f4e4ae77113bdc96744da915e813846a1b5cfbf2782b442995b8ce0dd5f8743819a204bc9661cf3d609a1bcd656899eaf2c),
  (unpackInts 32768 6153 81 0x2fc2fa9000118d530987424001800000000000000000000000000bc81b8e0f38000cbef97cb31eae76c00217d633fc6ff400180000000000000000000000603016e00022e525f3800118423b0887f000197e5311e6198a73800400000000000000000006038ab5800222a40004bed1942000460d8d22000200000000000000000006018e1d000217dc0000001000000005e00e03800232cc43880010000000000007db800134f4579000118813446250800195f6702a000a0d6000100005fc4c07181d000600000001cf80002564454b00022a2e0004bb59f5c000409b40008000495a0005072800100002a00000800031980004000278c00025ab8000800035fa0004c780001,
   unpackInts 65536 29327 81 0x729c72b3e1b2000372907473e35c00037581738d0000000372c1723a6fdc6e1d747adb180006000000000000000000000000727e72f66ea179db0435000571f3719c72066eefe04c0005726272740bad0003000000000000000000000000000073ca6e047bd404b10004726b725872db009300047194716f04660003758872e06fa7e1bd0004000000000000000000000000000000006f04712e03e9000374417147e16300037245085e000200000000000071eae5c100020000727d727b0297000379bee410000202960001730e0750000204db0001000000000000000000000000703906eb00027497735f040b00037263045000027047e0450002000000000000000000007863042c0002de180001724003c4000203ce0001dfe8000100000000000000000000de4a0001019e000103e9000104f20001000000000000000000000000,
   unpackTri 131072 9 0 9 0xafc891c92bdca5c6f295457c349b9a74cd373457d25218a995f2e6c95692bf2274f3cb799cb1f53026820af199c24ce9e666e32aa48c7f753015f8b37509aac4ee566d852e48a02fcd92d5d8b2f1e9c04cebc688d13e709c29502ee8026afc4),
  (unpackInts 16384 7569 81 0x1d787805704000c0000000000000000000000000001e20cd5800200000000000000000000000000007629e6483bcce40011e257c20e38000de0371720d7000c000000000000000000002902751000275a62110009cc65f55647000dd767479df17ec40040000000000000000021e90005d886778002779195c0009e269618002000000000000000001b0b81b8002664c0017065c65b4b00039620000000bb2e0005f117f95bf3000c0000000000ad9efcc0009da6a0a400200000007525a9d00080007cb15830008000000000069874690009baf0004000805502400080005dd400181d40010002dfe000674c000605400051170004b6b00060200004000a030001622c001,
   unpackInts 65536 29704 81 0x7455739505bb000373f476826bd377f905c70005743573fd7462720a6b3fe1790006747a743908d0000300000000000000000000000073ec740ee0ad000373b578e0e695000373c4748775897314ddf100050000000000000000000000000000762f6c537a9806090004743a73d07341036d000474a073376fbce332000474a97689e1e00003000000000000000000000000744e0000000271236fd2054f000300007364de35000271f77099e2f000030000000000000000000073bde8320002741a74710314000374eadf950002e1f200016e0ae14a00027272024f000200000000000000000000dce10001781e05cf00020000e204000100000000000000000000739f71fb043800036fdc093d0002760a074a000204cf000104b000010000000000000000000007a500010526000104e80001e1c50001000000000000000000000000,
   unpackTri 131072 9 0 9 0xaf3999782bf2268933a9d57cf4e2de5873376557db5056e89e5323593ccabf2276992ef899934adf23994afa4e7054e1e67473d4c098a9f53015dd53d5797cb4d81288e53e49a4054d0bd5f5733e89abc4ea026a3335e49c77d0a2e79f2af73),
  (unpackInts 32768 8234 81 0x201e40507f950e40004000000000000000000000000000000000080ad02d9ee80006000000000000000000000000003f727ea000000030000809900820583f440010000000000000000000000042f06154001202e519400090141c0d000400000000000000000000001f6040fa4b6c001800040bc5cf4f61000341cc841c001201f429c797c00180000000000000021853dea0008b55ccb400047c911020002407c5f8c00120a3465ed80c0019f8f302a0008000000000008368000a051243600086fe0001405c5768001217536140008d1c8001000000000000000146c0004000230e566800092ea000100007e107f700023794000400014be0002000154680012988000530d000117540004de980012e6a00051e38001,
   unpackInts 65536 30310 81 0x758c74a372057206e4df000576dd745f03c500037685766076f073a57ccfe5a2000600000000000000000000000000007655754307620003766972cce381000300000000000000000000000000007673e7b80002775277db728ce4c0000476c975d276967d06e38e0005766877d9e4f000030000000000000000000000007600763e7893049a000475b076d60b5800037747753a785de17b00040000000000000000000000000000741f7174e4eb000376bd0976000276410bde000275167a5ae3b200037c80e37b0002000000000000000000007636e543000276ac7be306610003717de5110002000000017765e640000200000000000000000000742c0933000278a1075700020c0d000107b0000174fee4c60002e23e00010000000000000000df490001e4be000108910001e6220001e6dd000100000000000000000000,
   unpackTri 131072 9 0 9 0xafbbea602bf025579d4c057e24aec66c0d302857e44cdda786d379a9773abee277d9ba339dcd504a66390aeed90a6cc83e682b40899e3d4dbe55f9143fb98d84e3267c67431199df4e2a95f11373a9d2bcce36625b3b2999244da428dcaaf9c),
  (unpackInts 32 0 25 0x0,
   unpackInts 32 0 25 0x0,
   unpackTri 131072 5 0 5 0x2bf23a980afc8ea60753015f91d4c0ea60753015f91d4c0ea6075303a980afc8)]
private def L : List (List (Nat × List Nat)) := [
  unpackLow 65536 40 16717 0 15 0x8c503f6842643bfe3f1039893f2989b034fc3543358c38a93d94387739708727318a3ad43d4440823dfd39ff38ef3e223fc48ee8414e372f396d86b440f9445388042cac31db35b93bc73f703dc938b93853396e8e7c3e5d40f2880835443bc032dd33d335ea3dc03712396ca85b26c02caf32e235d934b1375b37743ba2337f396e9efd2ef730c0334f3160387a3408450a38db396da1132dac354235a037a33567445637c9396da5362db7345234073bb041cb34af396eab00324335a737d237e534ac3972a3e0350138d141aa374e3969a84a381e3b0c38113970a7e63f1e368f396d786896c9396da524396e6f60,
  unpackLow 65536 40 16717 15 14 0x6b143d2247433a2034a142e63b93415b5772476f4e793b793ed8409b3ebd3aaa43aa437442523bf83cc53f0b3e2e452996773822413f3af03b7c712d4141368f37b73ac846e64deb40eb408d3552318b3d443db544a93d95471b3fd73d4f43d33ee1464f3f2895af32bb3a2c3c5b391a3e4669023b402f173d6b43674165297d349b4348430040a3444a39c5390542d2503142153f23936f32be356835f63bce385042f439753bcf6e2a4e8003dc2fb7440342383cf834743eb91f662e543c982ec846923344287e2fd5350f2d343bfe316d3be13a1837f83bb93e8b6c3f0000391d3edf3332394e3da13e8d1a88280a338b34fd347b39592b48325a33903293382534c53d7438e0409f35d64643875f34e146e4416d2b53375839b5220f325f3ace3a953c0935ab2b8b2f4333b134903a3934ca36963f6842c33a1d3aa26485477d42ba33ae404d439c41b93e914692462651673cc045238d9e2ea8307534443169387937293f633c6e3cf971813cb945b03c1128a0417e3a41467a3f3e3ac9461e4278448b41ff43c646be9120369f3ed8303b3a2143ab6e8f37ba4eed3e2b40073d343cf94a9c43cc3d053d5b3fad43ec4205409347fa9839359d49e93a7f43b6694043b743ff3c323a923fe766f93d903e1b3ce5424246a33d313b973ca4408c8ac93b893a5f3df872204863398d406268543a5a36d7422e3bd53f5843838b8d2ed3375135d73a033c533b463c5e763843ca3ed33f1746db43c0374c3cc843bd461647b695a644a639ca389d40ea37a33fa491272c2538223445400249702deb2c672fa837cc34c136b3374940223fbe3a13405563583e103e3d414240a940d53cb33bab3ece3efe3ef03e5d421240c13ffc5ea9,
  unpackLow 65536 40 16717 29 13 0x3de44e3c3f9649a73d8a3a8c39f642c74fe74f1b2c8b3349350230974ac7427c42d244b9504e3aa93c783f16340241a23e9a3f8442f82c7e48824557434e44ae4710400296e73a773d83444936de3d3243a83f5c43f047a035443bde544c3a8247244ccd39bb507636024e8d4080305b407f494034ea41e73fc14ceb51ce3c9641172eea4414498d387b3f0b3c843c6a48e795073a3b2d18358941403a4e3b20429039e2412637f240003f673e7841cf469e3fe147262f8f3be727e02fc235e880842e2a401d45383b03273d432d1e922c4f42d938e538193f8c24b732eb3665322838db32773be1357d42453916434b5b7a264f423d44353ebf3879446d37883aaa3fa955b4397739e441694e2e4746586145a5340348b0425b40db41e536bd38d33d514e6d30ef449d90f831d737b638d332a03d9733214aee34e43f9654db37e84a23507c37334773458c3e38426a326838f24ddc385834aa84d4349e3d353a56303a3af142081c732968390a34d2372640fd2ca436572f12386d36d3362237c937793b453b0d48c1488b3302461b44fd37ea398f3cda44f03bbe3b9e4fa13b4e446740c94426425c29803e153d9b43864351485a42ea3d9043c853aa3e063f1990cc33f936c838013fa836a63bcc38ee338b4fe636de3aae33f537ee41633fac4638433249385601569606183326479f3aab378d38ef3e921dbe379f3f69309e3fb4457229e431252db934d33a2533703e823e7e40213a02365b5af9436d448d3a7b43ea3c384ab34d6642e0353a3b523c8b41e1389f5fc037e04332483941cd3f4f39ab44d534783f493ada44b544344668446647e5950e38a33aea3e613f2a5f934775466d3a1e34843c8d43bd51583f114d5a46cd49bc47f845c666854ee845ce35b934fc4637609f3e023fa33c0c405a4303372c3bcd40be3c7b8c4744b336d34b04572144ea3e5242fd40c447de38f83c27408a3bb83e563bfd3f623c2359e0403b405b40896ecc41a840a63c2c40953eed426085be32c7349237eb395d35e13c253a735c413eff3f3f41853b3c3d063cd730443b5e41b7421941b1386844b55906429640d12e504ac244b239cd41cf3f6f463b4b6a96da391e33353feb3b533c6b40f564d92b933eb14ffc341f388d3a963df73e4a5e3f2f483cb73f152af03fd243a8402f541e3ec547543fcc423e3aee41e53f2c8a8d382d3267484333fc3ede4e06404840fe40eb436644b0423341ae3d8341634529431940674252635d40f23c153d6a3f1c3f0f3f553cda3d833fdb420f3f953f9941523f605a95,
  unpackLow 65536 40 16717 42 12 0x39143afc3ffb3bc43579532536b940124261353f39fd30c3430e38183dce3e613fc336973d604fad4677371b39533d8842f03ebc4d50457941ffa0c62d682e6032a23f33347033ba32c9369e381439593c4f447033693759473844c949b5348c38f75aee5764556a419e507f46d93aae484d40f8439540262f124a893e533f5a36153cc63ab43c6a5c2347fb42548e5235c136cf36c23407381c35693aae421a387338154bda49074332471331b85265369e477838d1421d3d273a064a8a5b5d02033837308642c1392e393f485f1c20390635822ead338b480627cc32142cab309f34be347d3d6d3c903c8539172daa3e5047b64ce242af1c29466440023658414d35fa4baf4ee6522d4ab92a48435d40c331f839fa2f0c381840be3b5441283da24a2b3cff3a05574f4338415b91262e1f322c36c4341539b949ff38be3f21480041fb4a9d3b97495a4d513ef344b04ddc4b4f41ab44a837eb461e42a34b0441d146283fdf459f3cbc3f1e3c59440c48d07ae93a0b499436a543013bb346c892a63357368436733ab9354f41063ac23e6048dc419d35e135c627cb3ea434bf4a4a3b013787477038d13572382b4081416f4aad378937c84cd654d26242398b3d91310449143a0241963c1c40bf409a4bd08efc3dea37743626457d35a6441c3f1944473b4955654329424e49b43d5442e03c74401743ea2e884ebf45543b124185354532b63d6b5e733f013c393d3e38df3c9c64423bb742a53e2a4b5840d4401e3c3d409340ba8e293aad396740c34d90510f42353c814f343ba23f403fb842163d963b3a409f4f1d5172420f42213fe14249452435ca512152f7483e8e902de135af3213401d3d3f370225052fe331162ca235c936ed3c38442c339231eb2f3839625c6a3e9d637438e3595d448b46e7301a563949f834f332894a4f3e5f3cd8452335bc33b03c7439df2f383fb63c5530a843a03d863cb64939469e492a486141a744753ecb3ca45d41894e3a0f4958457b464b4e6547ad38bc464e48a235144f1747c23a76420943793e5b438d428e502d36d03c1341ea3b7d418642fb3e583cec35654a2945584d313e873dcd471d41a64496467946d56002969b38e74a853a3532a4360247f749ac541b3cc3356540bf4bc337ec417a2dcc2fc82db73b48493e375e2fe84a9f4d303b8d86542f4338ef38f036ab425a2d272a0c2df0327833c531cd408138fc369d37323a573f0b38933ea448f246553e2b37ff3db239c43b7b441d3c3b46a843ca49ec3afe401c45464b6449f84706490437fd3f8650274c4b3e99387b3c203c323fad40d439d944043afc3f3e3f8a4bf23fe4574d,
  unpackLow 65536 40 16717 54 11 0x404242a53fa9450e2a6c4fb64b7b37d3367e3ccd4cc151b74bb84a223acc3a783d3a37144621342437973a7443bf42043b563f593cad47eb67e246c8413e92d9345e3b09362336583cf852a533063e9b3f9b3e413f573a723c475e4344bf53cd4c0f35aa2efb31e83a3e3beb407047c8854c429842593a582d632dbe332621ed316836683b4f471530382b5e2957343d367337f2321a37d73b613a7b4318394051472e6541b5430d45dc44e448013d0f3ea941424e8d4614309048a4323549f17eee3f7b529e4af73fd3321142ec1e8538d9392030f4437030542b5a2d0c307532d5365b36bc3368373334c53d9c28de39fc3b5f4bcf3b0943d44fbb36d736863c403ed63c7532e63ec73b2c3ffb4ace40b735ce40f647e9362f344f41c042874379485946da423944cfa51831292df5388839bb36f839a53ab740602fa741a8539a37213f3753fa45ef3a973e513b653c0d387132b534a3427b39d34af446e748b74b48404c425c55f3456c48913ddb44653a864ba542dd69003e3e445943e146e997f035f03a8734fd461f36e639194c764e293518336034fd34693ba449ef439f4a7f364c44bd484f34e73833360b37904a0358ce45a9443a403c15793dbd4423376d3de83c02398540ff4531457241d6433f899630753bf335e43c3e383e2c4538024212380b39f4312b480c5881452357394de94392373b40ff4898493043873e20302641d53e8e59c242cc4053471673383e5c42b23eb63f3c3eb1416380b6350e38353a573a4030ed387b3a1028194114511e4e85508b380945de3e6b36c249763d964a38482b2c9744ae391c41ce4f1441a13a275770332d45973b7b3532412f36a448ec3e4c49143ee7480041fd41cf40703f7c446a4a4f945f426c551a43ef373749e45a082c2b3c2f54783f9f36844b9d4636561745a03f4b5245463d30bb3c06346841503b644e8c437a38c13ee934fc3f0f400c568f439645c3439141ac4d124302470c55d098153caa3f5e3c0c3ac9463242493bc549ec37304a9a49233707346a404b404d413a3c493fa742aa2a4b47a941ce44dd427a8fa32b2239353137304d37e82ca030cd3622336131e63a1737643be03eb53887403140b645e54f363cde413f436f41403dbf48693a4c50833f2448794ea746fe3d67420d3c4442e2403c4ac93c0c38af4275516a41234a383ea1412c3a1f4306397740d23ee73f683ec93666481641db5518,
  unpackLow 65536 40 16717 65 10 0x4e30430b3ea136944a263eef41c056d9375939a44b9c2e95415f3f63394b309381902db54294482c2c6d2fa940a61fd731ad33fb3cb62fd23a6626b537f635453936349034d6395f3af43d3e38793b8044883f3b39da455a4cd835da351a310d3d8843b63e84386938b5405662cb60d109893f70389c3ae9367438d749551bc73b0535ac2dfd3c274b8e250b308a329139fe373439ac3db940642f983e493acf2f8f574c3fa9539d3a5b4b8c39b34bea48b74504476a3edd3a445075405d37fb434e413e422b2b8b3da735af42154578511e3ceb3a37480957e03b373deb8d8235dc34c538c03ed638b54ec0359031233c813b3536864c1741f0523d3b973dd9380d2464442b44393f1c464b49e3431b44bb5dd94d7d37f83060467845b8446e3e77442f451460013e503b648f272bcb33ad3747381a39843d693def3d2c3f594164353242382f3b3a19369a3a1b4a1b45a94b49418347d94973483b42413651388d3a5357a533fc391a2bfd424c482a41593fa660913f894e5e38ec42703ae644eb3ded908037b8349f329c3f343bea3e0c3bce3f70473c44b541933b374442448234ff3222511a469347b538844596415740c941ac593941e6455b3178406c3c4b413047003e0048fc41c63cad3ec53f9845eb40d8937435a83a4a3c4643c2481c44f84056483242c73a2e3d0940b055b84a0c3eac4a2c3edc3303397736313d864219439e416b392c4b0354043fbd43e13442452d4a003b6e40eb3e2d401b475b923d36cb338d3d44472738a43a764b9348093b2d4186401731a7547940b238fc3c3144113a9c4aaf42de45e8445445bc35633ccb399f49f03b5143804310359140fc38ee3f584deb505f49064087449e4516439544fb41885c4f95d73cc633c3359d3cda46fc4887340b3e1b2bf62f3543274035336f4ec94af13dc23c0044193a353f0248c2412747fd3b5c8d3930173a683b524b4d3d482a08280b2d3c3597388a362634253bbe430e38a7410645f4418842673e9e401045e3434841313ece416d4272451241d0419e4533414342fd407c40ef460c46e93f0b436342e0617644043ee53ba540c0405b3f3c3d983db73fd13f0b3d1b3e78417242755dc4,
  unpackLow 65536 40 16717 75 9 0x288844214c1a486b3f434b5433674c6636893c65358b43994bd84042472e597000e9368b401b38fe38783f4d4f5a1a2032423b963adb33343f0d28d5309f2d6e311632c835cc3782344d3c2142d738bd43c9556a42de3231491b47c0392348874f0c45083efb442430913ab03dd445373d4850834b854a11301030df49894c363822480d409b6646444f4a899528338431ea338b356d3cdc398537c43a7947513cd23f2c40573f78317e532e42142d753cfb3d673d7b3a1243fb35a7405142913d8135ae3e1f409c39c93bc640d73d4a43d93ced51fe339147c5a3862e3e3169379c336a344f37c73adf3a67352d3bb04ed233094e1d54744a2e34e33cfa42f349394d175071561c30ff3f1240145a4e091136454b6b465a3f9637f1500d221a3b933cd02a0c37483a782ead3187363f3165353936d234ec3a7839ee361927103cf0374049243ece37593f9d43a3434a3b3240903bb145703c0f3ec730ea422243d42d19430e4fd44a9650053a2d400847013795433565cc3fd940d8446242c4435740e7450095123a473d7c3c4535013d8239b52aa7490e448a42b34b7a4659416149cf46a1404f47054fbb3c963c5e427b544727e746cd69c336b3435b364b38a33e1061dc3dce3e9c3ca642f7407e437d3c493e593d08892d42ed368b3cb84ee84d3751cf368738a3400c314e3cb03c224d703470418d44a438e748f62fac3ff645b944e7326b5a873e8425fe3c783ff4372b3f5f3a1b3f9f3fd247224089483c40248f4834e233a133b637c6394746e64ea34cc54f5747e846ca306c3b8833cc47ba5d9a2f0b35ed4d8a477544a7444950fd4956392041684e9244678675272542183e2843d53cd22fd124722c0936dc3c0f39a4403b3c7347d738c9492a4a45431e3851423f42d13e2649fa40423f2048db365d42263e913982494836d6417149be3d0e30f13951467b461540745b7f46903e523f313db43bf03d833c163a753e7d3c2745c441a4437841f448de,
  unpackLow 65536 40 16717 84 8 0x375a59f231ad28aa567c4409377b3294456560cb4a024ef636413bca4bbb410c3e2c497048f248ca322747913f4d430e31f23ada3f8e5e62417446a286fe39d4322832dd331238113c943f473a3545f43303369c478b470f3731448f3f23380d3fd334473b8539833d8f357f4151450440633b74359243203d11435e426f3b6f43503e164b3542c044469ffb2957305f304f33383a7b3c84358b3cc7321039f75190542f40fa2bc24e9b3d88383b480a4ac93d572ee341c02b8e3a5a419d449f3bc75f734b074e69378139d945a545373e584acd3bc45dd43e844c53880c319e2e473609331e37493d6c47ac391640073db431dc46d032213e0c51ae3c094ecd4a473c4e3b062f333cf1402440624def8c3036e146984584399f2cd4345920023a632a812e23487532a226ef2b1f37153b573a11324432853b3f34ef3e8e340a47c439d23e563c87447b45f43ec140f23cda4750476a40a8456c3c8340743f283ef6474f47073e714b11496038a638b842a54079734839b840bd3c933e0d44bf3b2f3aac35663e129a9645303bcd37653c633f1844bf3bfd3cdb34304584618847833bf23c3c3d7945d03bc74ac8384d3dc93923377c44703abd4c973dca43b53f3a7ab0418d485134a13ed43dd7482180d336fd3523394a376c38f23bb73b4343b3419f44ca42dc396d3b92404d37f94451397335c6586f471c472e2c5342e4434c4e30309963963d1542c33c6f3f9340863c564d2942f541eb381e3b4a430444c7417a429d944f344437883dbb43a3478d36a143724b2242363f3948423c164b8d46b3464b41be45f53e603db93ff343803a873b22343a457e3c0340f745e857e641f54105384235f83e334b023caf3de13e8b3fb8410d3dbf401c3eb25472,
  unpackLow 65536 40 16717 92 7 0x42203e284e83397c4be43f3949564b0151923b3745d039cb48bc4532300e485a86bc394b4b99410535843e13372a1dee3aaf3c4c2f673d403a75257e2c8733c62e34380a37c334f43e9430803cab3f18411a4cc3491d3d87394845ce35fe36e83db63f23480540a545ef52df47273e7243d63d433789307c36f539d4495841c443e44daa450d3f695a873f1943cd94dd2f7d39d838b0391839724ad637dc3ac641ad411837e23fab373431bf346545963e0a4d0b3ad84076454834c948664e73416c48c7564e3190439a42152b9a3f383b5141ab5a95405b42893de23a5f420c3d2e3cbf928d3532332829433ed345a0448d46cb492f481738f439c65de449353f943f773a1941552de349ce40aa33913e8540f444c645b25e1738e84eea3e2d34ea40bf59d529f53990428d43fe4401391d3ae1452b411b8ea53b36382a46943943523849584b7f3b3f3f543d6e2958432947fe487c3527460f3f233b5a3e3d40573b9638ce4e8047b446fe3e958d2a2cda41fc352c427b3de225ee2f1b2cba358d364039bf32f03b4851f034983fc439013c86477b42844aac3e1052e340ae346139123fec44d640ae3e113e98483244503dab3c1b40d548763d7341e4421041753da743764ac8460c45cd414b40a8427341fb457a3cda3c24553d9683386b40e8433a366a419e4088443a3c5e48c73f223d8943fd3e4d413744f546123d813fb6448b3fd5423f465641bd3f9941b45f7a3ee43a703ef63d7641443d543e283d993fcd3fc2403d40a4475040d95c0a,
  unpackLow 65536 40 16717 99 6 0x53c93be839fc376649a340313a033c4d53cc3bb53bd2476b42e84634463245943f96611f4b3e421630423d3d4d1d446836a048f840e451ed3b11456c8fb235cf3148301032ec3d3c3c7a40603b4d434f4aa83db0400747a14eed4645407d35b841b24f4f4109406b36fb2ea151d854f202ff2e2740703a2e44de4172417b19f6384d375c31df47e83fd825d92fb13259377333d0365d3cef376956b1329f369448bc47fd420636f13f3f4884446a4c2b36b43c9d49ac491535fb36d93d8e3a4a3c6f3ff74517487837b0539a499943473623664d3f923b1a35e63cd33ff94955916f30803713344d3b6137293dda47ea5be03b0e3d642f5642af3d8c303e3ee8394f50ab49ff3e5d46c8440c4c4a253b41584e6e3f453f6447023bd52de93b1442cd3e9a48323a094cf23fbb41e23b4f430a3d7c90ce3666304a43d43b6c32c037443243402648fd3e3c31794cda30043c9a38d84a4638dc56b8395e46be28b13b7d481b43fe49a13ba947f03c67892e2cd836a6294f432d41072ba729f13022354234f03585375e44563e543742424f421143df3dd14322424b44083e7e41e3440c3eff42d04404421b45a3442c420644303e7f40213f75459f408d43e042906202407439ed458240b441dc3dd03ce6405a3dd841fb3eae419343663f775c4d,
  unpackLow 65536 40 16717 105 5 0x426a329649ac4dc34ceb4588352e493f3142454a36a041ba35903a6a4b185c6c08eb3bbe36e73a94308839a04c3e23f53e693d5f0f763fcf45ec308d362c34bd366a3f5a3ede395457ce36e93ae530b03f55439439d93f3d38464e73329a4f6849033bbc43c0300946ad402e3c4949297e842a5055d148933ffe2a29406629a332df11db3705351e32b3310a3cef3cea52d532ae2eb33af93a813a7d3e73376f3a1a3e672f133873379c4d213942463551cc4171337c3dec4327469244412f1c3c2937cb32bf42bb4ae84968366b3cfa436244a340cd42b12ea447b4459a3d1e3d8fa10436e433e33aba46553e6a33033bc33e313f7f509a36e844983ce03d034e143eb4385d4c8b4f8740c74a124da5488843203918543e3fd34bdf38433e8943213f7a47493d1d4577464b3fba43594604403147849ce8393b37473e113c6843774b953c623f1c418a3f754c25446c388f37f4431a46af379d3e10403f3d2942c44be63d9342d5469148674d6f3efe5bb73dd9439136db356f39ce3998409e3dd03dba436a3f9f3a0a3fd33f1f4165,
  unpackLow 65536 40 16717 110 4 0x43af2ee831c533103ce15590549e3b90459445a442e63b0147fd2cdc2a463de33c21447d3ad53f0647e349d845df4262430d44b246fb3fe040a83bc63ea1451c3f393ea8436498ef358536e03fd73a2f346540684fcb4dd436c43bfd38a948b73b055b483d5137f745e134a0361b27ef3aa552554abc49225b5c3aca316c371f37a0428357bd3dfc39e63eb040bf42bc40973f5b31f3437991b53b4d44c94493416542034b3743366de02b684e6746613dc83ec54dcb4e484a2432333fd94e4f494f379039ae39d0472c4560429049413c6d3f273c913c273bc750c74198488e416f42144462427644ef53da98ee3e0d3cb148a4361b408342883c2e3e9b41563a18452733a343303bf646643a033c3a3f0742043d8f4929333947bf4d123ed8572f3c8043084c283d5b3c1b373f41a0401f3b62431a3f78432b4c6b42344aed,
  unpackLow 65536 40 16717 114 3 0x24c92b4e5fa93103466541a64c713d1a47853cab46fe3e8a2cce3c2e3eff43743bd14c862c4840793e8140a13738454d3a6656c142d3490b38183daf415547878fc139a73ca1384c359f4b0d399641f24c054f98540b4c1247b944b03cb647c4302c479d521935ca3ff249fa4c044a7745f646564ab447dc3f894957510641733f354e6745a947dc406544843dd03ab2440a9b223d323c523ef7457635663f003ef73e254131462836dd3e703f4a3a954cf8397346b047654f77497d440248fc421f40b1444850c3433f3adf43b544744fc339aa3b4637c549113c9b47d53ea3454541743fda3a3a41633ebd43ca555b,
  unpackLow 65536 40 16717 117 2 0x4c2c4d664b1543bb4bf1458a4421361136413d9343143ec441f145af3c2f3f863f274f4c47002f26583156563ac7959d2f11326a35a73d233a3d32ff255d2c3f335534c930213a0c36e64051377b3ef83b6e3c2c3479370d385d43b63ebf47c63dbf351846c244e13ada48c938a33ced40583b0844884aa947f9470d41e43fb650cc4a5a378738024c0f3bc0413638bd37f041e240f03cae443a472f41bb4e3b,
  unpackLow 65536 40 16717 119 1 0x490a48fa3a4d45e933843cf9487e47634557451f41d1413c3c2b47464c1f4aaa40bd3f16391c42473e993a02445944d358a536bd49034c9e3cec3c373cd8409d45b93d9a3f2a40923dd1380842a44ce8]
private def d0 : shiftOk pts D 0 = true := by decide +kernel
private def d1 : shiftOk pts D 1 = true := by decide +kernel
private def d2 : shiftOk pts D 2 = true := by decide +kernel
private def d3 : shiftOk pts D 3 = true := by decide +kernel
private def d4 : shiftOk pts D 4 = true := by decide +kernel
private def d5 : shiftOk pts D 5 = true := by decide +kernel
private def d6 : shiftOk pts D 6 = true := by decide +kernel
private def d7 : shiftOk pts D 7 = true := by decide +kernel
private def d8 : shiftOk pts D 8 = true := by decide +kernel
private def d9 : shiftOk pts D 9 = true := by decide +kernel
private def d10 : shiftOk pts D 10 = true := by decide +kernel
private def d11 : shiftOk pts D 11 = true := by decide +kernel
private def lOk : shapeOk pts 12288 40 L = true := by decide +kernel
private def s0 : sliceOk pts D 12288 16717 40 L 0 2 = true := by decide +kernel
private def s1 : sliceOk pts D 12288 16717 40 L 2 3 = true := by decide +kernel
private def s2 : sliceOk pts D 12288 16717 40 L 5 10 = true := by decide +kernel
theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x032e7ed : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ :=
  bound_of _ pts D _ _ _ L (by decide) (all12 _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11) lOk s0 s1 s2 ψ hψ hmask
end Mask32E7ED

end PuritySupport15

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro ψ hψ ⟨m, hm, hmask⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PuritySupport15.Mask13ADBF.bound ψ hψ hmask
  · exact PuritySupport15.Mask13B57F.bound ψ hψ hmask
  · exact PuritySupport15.Mask13B73F.bound ψ hψ hmask
  · exact PuritySupport15.Mask13B77B.bound ψ hψ hmask
  · exact PuritySupport15.Mask13B7B7.bound ψ hψ hmask
  · exact PuritySupport15.Mask13B7F3.bound ψ hψ hmask
  · exact PuritySupport15.Mask13B7F6.bound ψ hψ hmask
  · exact PuritySupport15.Mask13B7FA.bound ψ hψ hmask
  · exact PuritySupport15.Mask13BBF6.bound ψ hψ hmask
  · exact PuritySupport15.Mask13CDDF.bound ψ hψ hmask
  · exact PuritySupport15.Mask13CFED.bound ψ hψ hmask
  · exact PuritySupport15.Mask13D57F.bound ψ hψ hmask
  · exact PuritySupport15.Mask13D5FD.bound ψ hψ hmask
  · exact PuritySupport15.Mask13DF7A.bound ψ hψ hmask
  · exact PuritySupport15.Mask13EEF9.bound ψ hψ hmask
  · exact PuritySupport15.Mask31A7F7.bound ψ hψ hmask
  · exact PuritySupport15.Mask31D57F.bound ψ hψ hmask
  · exact PuritySupport15.Mask31F5BD.bound ψ hψ hmask
  · exact PuritySupport15.Mask32E7ED.bound ψ hψ hmask
