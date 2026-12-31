import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1

-- Credit: @doncan-orozco (sums of squares for the single shifts, their use in the 15-point checker,
-- and all certificate data below)
-- Source: https://lefttosolve.com/api/submissions/131bbeb7353dd5dd25265501 (my proof of a sibling step:
-- `shift_bound`, the bucket lemmas and `sos105_sound_free` are taken from it unchanged; the certificate data
-- below are new)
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
Each support has 15 points. The reused checker works with a quartic form in the squared moduli of the
amplitudes. As in my proof named above, the autocorrelation terms of some of the twelve shifts
are first bounded below, together with the squared moduli, by a sum of squares in the products of the
shifted amplitudes that keeps their phases (`shift_bound`). The resulting weights enter the quartic form,
which then has an exact integer sum-of-squares certificate. For one support (`Mask13AFCF`) this
is not enough: there, products of eight amplitudes that occur for several shifts are first moved between
the shifts (`shift_bound_transfer`, `moved_cancel`). To keep the check small, pairs whose coefficient
vanishes are skipped, the list of weights is narrowed before the inner loops, and each dot product of two
certificate rows is read off from one multiplication; all three are proved equal to the plain checks.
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
private lemma extraG_nonneg (g : F2 -> ℂ) : 0 <= extraG g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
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
private def evalSp (xs : List (Nat × Int)) (k : Nat) : Int :=
  xs.foldl (fun acc p => if p.1 == k then acc + p.2 else acc) 0
private lemma evalSp_foldl_shift (xs : List (Nat × Int)) (k : Nat) (init : Int) :
    xs.foldl (fun acc p => if p.1 == k then acc + p.2 else acc) init =
      init + evalSp xs k := by
  unfold evalSp
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons]
    by_cases h : a.1 = k
    . simp only [h, beq_self_eq_true, ↓reduceIte, zero_add]
      rw [ih (init + a.2), ih a.2]; ring
    . have hb : (a.1 == k) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih init
private lemma evalSp_cons (a : Nat × Int) (xs : List (Nat × Int)) (k : Nat) :
    evalSp (a :: xs) k = (if a.1 = k then a.2 else 0) + evalSp xs k := by
  unfold evalSp; simp only [List.foldl_cons]
  by_cases h : a.1 = k
  . simp only [h, beq_self_eq_true, ↓reduceIte, zero_add]
    exact evalSp_foldl_shift xs k a.2
  . have hb : (a.1 == k) = false := beq_false_of_ne h
    simp only [hb, Bool.false_eq_true, ↓reduceIte, h, zero_add]
private lemma maxKeySp_spec (xs : List (Nat × Int)) :
    ∀ p ∈ xs, p.1 < xs.foldl (fun acc q => max acc (q.1 + 1)) 0 := by
  have hgen : ∀ (l : List (Nat × Int)) (init : Nat),
      init <= l.foldl (fun acc q => max acc (q.1 + 1)) init ∧
      ∀ p ∈ l, p.1 < l.foldl (fun acc q => max acc (q.1 + 1)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons a l ih =>
      intro init; have h1 := ih (max init (a.1 + 1))
      refine ⟨le_trans (le_max_left _ _) h1.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      . exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) h1.1)
      . exact h1.2 p hm
  exact (hgen xs 0).2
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
private lemma pair_add (a b c d : ZMod 5) :
    pair a b + pair c d = pair (a + c) (b + d) := by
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
private def affMap (a b c d tx ty : ZMod 5) (x : F2) : F2 :=
  pair (a * x 0 + b * x 1 + tx) (c * x 0 + d * x 1 + ty)
private lemma affMap_add_sub (a b c d tx ty : ZMod 5) (x u : F2) :
    affMap a b c d tx ty (x + u) =
      affMap a b c d tx ty x + affMap a b c d 0 0 u := by
  funext i; fin_cases i <;> simp [affMap, pair] <;> ring
private def affEquiv (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) : F2 ≃ F2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let detInv := (a * d - b * c)⁻¹
  refine
    { toFun := affMap a b c d tx ty
      invFun := fun y =>
        affMap (d * detInv) (-b * detInv) (-c * detInv) (a * detInv)
          (-(d * detInv * tx + (-b * detInv) * ty))
          (-((-c * detInv) * tx + a * detInv * ty)) y
      left_inv := fun x => ?_
      right_inv := fun y => ?_ }
  . have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
    funext i; fin_cases i
    . change d * detInv * (a * x 0 + b * x 1 + tx) + -b * detInv * (c * x 0 + d * x 1 + ty) +
          -(d * detInv * tx + -b * detInv * ty) = x 0
      linear_combination x 0 * hinv
    . change -c * detInv * (a * x 0 + b * x 1 + tx) + a * detInv * (c * x 0 + d * x 1 + ty) +
          -(-c * detInv * tx + a * detInv * ty) = x 1
      linear_combination x 1 * hinv
  . have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
    funext i; fin_cases i
    . change a * (d * detInv * y 0 + -b * detInv * y 1 + -(d * detInv * tx + -b * detInv * ty)) +
          b * (-c * detInv * y 0 + a * detInv * y 1 + -(-c * detInv * tx + a * detInv * ty)) +
          tx = y 0
      linear_combination (y 0 - tx) * hinv
    . change c * (d * detInv * y 0 + -b * detInv * y 1 + -(d * detInv * tx + -b * detInv * ty)) +
          d * (-c * detInv * y 0 + a * detInv * y 1 + -(-c * detInv * tx + a * detInv * ty)) +
          ty = y 1
      linear_combination (y 1 - ty) * hinv
private lemma isNormalized_comp_aff (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    IsNormalized (fun x => ψ (affMap a b c d tx ty x)) := by
  unfold IsNormalized at hψ ⊢
  rw [← hψ]
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖ψ (affMap a b c d tx ty x)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl
private lemma ac_comp_aff (g : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (h : F2) :
    ac (fun x => g (affMap a b c d tx ty x)) h = ac g (affMap a b c d 0 0 h) := by
  unfold ac
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => g (affMap a b c d tx ty (x + h)) * star (g (affMap a b c d tx ty x)))
    (fun y => g (y + affMap a b c d 0 0 h) * star (g y))
    fun x => by simp only [affEquiv, Equiv.coe_fn_mk, affMap_add_sub]
private lemma Aval_comp_aff (g : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Aval (fun x => g (affMap a b c d tx ty x)) = Aval g :=
  Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖g (affMap a b c d tx ty x)‖ ^ 2) (fun y => ‖g y‖ ^ 2) fun _ => rfl
private lemma affMap_lin_zero (a b c d : ZMod 5) : affMap a b c d 0 0 0 = 0 := by
  funext i; fin_cases i <;> simp [affMap, pair]
private lemma extraG_comp_aff (g : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    extraG (fun x => g (affMap a b c d tx ty x)) = extraG g := by
  have htot : (∑ h : F2, ‖ac (fun x => g (affMap a b c d tx ty x)) h‖ ^ 2) =
      ∑ h : F2, ‖ac g h‖ ^ 2 := by
    simp_rw [ac_comp_aff g a b c d tx ty hdet]
    exact Fintype.sum_equiv (affEquiv a b c d 0 0 hdet)
      (fun h => ‖ac g (affMap a b c d 0 0 h)‖ ^ 2) (fun h => ‖ac g h‖ ^ 2) fun _ => rfl
  have h1 := Finset.add_sum_erase Finset.univ
    (fun h => ‖ac (fun x => g (affMap a b c d tx ty x)) h‖ ^ 2) (Finset.mem_univ (0 : F2))
  have h2 := Finset.add_sum_erase Finset.univ (fun h => ‖ac g h‖ ^ 2) (Finset.mem_univ (0 : F2))
  have h0 : ‖ac (fun x => g (affMap a b c d tx ty x)) 0‖ ^ 2 = ‖ac g 0‖ ^ 2 := by
    rw [ac_zero, ac_zero, Aval_comp_aff g a b c d tx ty hdet]
  unfold extraG; linarith
private lemma P2_comp_aff (ψ : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    P2 (fun x => ψ (affMap a b c d tx ty x)) = P2 ψ :=
  Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => (‖ψ (affMap a b c d tx ty x)‖ ^ 2) ^ 2) (fun y => (‖ψ y‖ ^ 2) ^ 2) fun _ => rfl
private lemma autocorr_comp_aff (ψ : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (u : F2) :
    autocorr (fun x => ψ (affMap a b c d tx ty x)) u = autocorr ψ (affMap a b c d 0 0 u) := by
  unfold autocorr
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖ψ (affMap a b c d tx ty (x + u))‖ ^ 2 * ‖ψ (affMap a b c d tx ty x)‖ ^ 2)
    (fun y => ‖ψ (y + affMap a b c d 0 0 u)‖ ^ 2 * ‖ψ y‖ ^ 2)
    fun x => by simp only [affEquiv, Equiv.coe_fn_mk, affMap_add_sub]
private lemma Q_comp_aff (ψ : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Q (fun x => ψ (affMap a b c d tx ty x)) = Q ψ := by
  have htot : (∑ u : F2, autocorr (fun x => ψ (affMap a b c d tx ty x)) u ^ 2) =
      ∑ u : F2, autocorr ψ u ^ 2 := by
    simp_rw [autocorr_comp_aff ψ a b c d tx ty hdet]
    exact Fintype.sum_equiv (affEquiv a b c d 0 0 hdet)
      (fun u => autocorr ψ (affMap a b c d 0 0 u) ^ 2) (fun u => autocorr ψ u ^ 2) fun _ => rfl
  have h1 := Finset.add_sum_erase Finset.univ
    (fun u => autocorr (fun x => ψ (affMap a b c d tx ty x)) u ^ 2) (Finset.mem_univ (0 : F2))
  have h2 := Finset.add_sum_erase Finset.univ
    (fun u => autocorr ψ u ^ 2) (Finset.mem_univ (0 : F2))
  have h0 : autocorr (fun x => ψ (affMap a b c d tx ty x)) 0 = autocorr ψ 0 := by
    rw [autocorr_comp_aff ψ a b c d tx ty hdet 0, affMap_lin_zero]
  unfold Q
  rw [P2_comp_aff ψ a b c d tx ty hdet]
  rw [h0] at h1
  linarith
private lemma purity_comp_aff (ψ : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    purity (fun x => ψ (affMap a b c d tx ty x)) = purity ψ := by
  rw [purity_eq_Q_add_extra, purity_eq_Q_add_extra, Q_comp_aff ψ a b c d tx ty hdet]
  congr 1
  have hstep : ∀ u : F2,
      extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) u) =
        extraG (gShift ψ (affMap a b c d 0 0 u)) := by
    intro u
    have hfun : gShift (fun x => ψ (affMap a b c d tx ty x)) u =
        fun x => gShift ψ (affMap a b c d 0 0 u) (affMap a b c d tx ty x) := by
      funext x; unfold gShift; dsimp only; rw [affMap_add_sub]
    rw [hfun]
    exact extraG_comp_aff (gShift ψ (affMap a b c d 0 0 u)) a b c d tx ty hdet
  have htot : (∑ u : F2, extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) u)) =
      ∑ u : F2, extraG (gShift ψ u) := by
    simp_rw [hstep]
    exact Fintype.sum_equiv (affEquiv a b c d 0 0 hdet)
      (fun u => extraG (gShift ψ (affMap a b c d 0 0 u)))
      (fun u => extraG (gShift ψ u)) fun _ => rfl
  have h1 := Finset.add_sum_erase Finset.univ
    (fun u => extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) u)) (Finset.mem_univ (0 : F2))
  have h2 := Finset.add_sum_erase Finset.univ
    (fun u => extraG (gShift ψ u)) (Finset.mem_univ (0 : F2))
  have h0 : extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) 0) = extraG (gShift ψ 0) := by
    rw [hstep 0, affMap_lin_zero]
  linarith
private lemma full_diff_comp_aff (ψ : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0) :
    ∀ u : F2, u ≠ 0 -> ∃ x : F2,
      ψ (affMap a b c d tx ty (x + u)) ≠ 0 /\ ψ (affMap a b c d tx ty x) ≠ 0 := by
  intro u hu
  let eL := affEquiv a b c d 0 0 hdet
  let e := affEquiv a b c d tx ty hdet
  have hu' : affMap a b c d 0 0 u ≠ 0 := by
    intro h0; apply hu; apply eL.injective
    change affMap a b c d 0 0 u = affMap a b c d 0 0 0
    rw [h0, affMap_lin_zero]
  rcases hDiff (affMap a b c d 0 0 u) hu' with ⟨y, hy1, hy2⟩
  refine ⟨e.symm y, ?_, ?_⟩
  . rw [affMap_add_sub]
    change ψ (e (e.symm y) + affMap a b c d 0 0 u) ≠ 0
    rwa [e.apply_symm_apply]
  . change ψ (e (e.symm y)) ≠ 0
    rwa [e.apply_symm_apply]
private def affImage (a b c d tx ty : ZMod 5) (E : Finset F2) : Finset F2 :=
  E.image (affMap a b c d tx ty)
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
private def detNat (a b c d : Nat) : Nat :=
  (a * d + 5 - (b * c) % 5) % 5
private lemma detNat_ne_zero (a b c d : Nat) (h : detNat a b c d ≠ 0) :
    ((a : ZMod 5) * (d : ZMod 5) - (b : ZMod 5) * (c : ZMod 5)) ≠ 0 := by
  intro h0
  have heq : ((a * d : Nat) : ZMod 5) = ((b * c : Nat) : ZMod 5) := by
    push_cast; exact sub_eq_zero.mp h0
  have hmod : (a * d) % 5 = (b * c) % 5 := (ZMod.natCast_eq_natCast_iff' _ _ 5).mp heq
  unfold detNat at h
  omega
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
private lemma sum_map_range_nat (n : Nat) (f : Nat -> Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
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
private def mkPosTbl (pts : List Nat) : List Nat :=
  (List.range 25).map fun x => pts.idxOf x
private lemma getDNat_mkPosTbl (pts : List Nat) (x : Nat) (hx : x < 25) :
    getDNat (mkPosTbl pts) x = pts.idxOf x := by
  unfold mkPosTbl
  rw [getDNat_eq_getElem _ x (by simp [hx]), List.getElem_map, List.getElem_range]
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
private def u1HitAux (pts pos : List Nat) (u h : Nat) :
    Nat -> Nat -> Nat -> Option (Nat × Nat × Nat × Nat) -> Option (Nat × Nat × Nat × Nat)
  | 0, _, cnt, res => if cnt == 1 then res else none
  | rem + 1, i, cnt, res =>
    let x := getDNat pts i
    let xu := addF2Nat x u
    let j := getDNat pos xu
    if j < 15 then
      let xh := addF2Nat x h
      let l := getDNat pos xh
      if l < 15 then
        let m := getDNat pos (addF2Nat xu h)
        if m < 15 then
          if cnt == 0 then u1HitAux pts pos u h rem (i + 1) 1 (some (sort4 i j l m))
          else none
        else u1HitAux pts pos u h rem (i + 1) cnt res
      else u1HitAux pts pos u h rem (i + 1) cnt res
    else u1HitAux pts pos u h rem (i + 1) cnt res
private def u1Hit (pts pos : List Nat) (u h : Nat) : Option (Nat × Nat × Nat × Nat) :=
  u1HitAux pts pos u h 15 0 0 none
private lemma u1HitAux_spec (pts : List Nat) (u h : Nat) :
    let pos := mkPosTbl pts
    let pred (i : Nat) : Prop :=
      getDNat pos (addF2Nat (getDNat pts i) u) < 15 ∧
      getDNat pos (addF2Nat (getDNat pts i) h) < 15 ∧
      getDNat pos (addF2Nat (addF2Nat (getDNat pts i) u) h) < 15
    ∀ rem i cnt res t,
      i + rem = 15 →
      u1HitAux pts pos u h rem i cnt res = some t →
      (cnt = 0 /\ ∃ i0, i <= i0 /\ i0 < 15 /\ pred i0 ∧
        (∀ i1, i <= i1 -> i1 < 15 -> pred i1 -> i1 = i0) ∧
        t = sort4 i0
              (getDNat pos (addF2Nat (getDNat pts i0) u))
              (getDNat pos (addF2Nat (getDNat pts i0) h))
              (getDNat pos (addF2Nat (addF2Nat (getDNat pts i0) u) h))) ∨
      (cnt = 1 /\ res = some t /\ ∀ i1, i <= i1 -> i1 < 15 -> ¬pred i1) := by
  intro pos pred rem
  induction rem with
  | zero =>
    intro i cnt res t hsum hres
    unfold u1HitAux at hres
    by_cases hc1 : cnt = 1
    . subst hc1; simp only [beq_self_eq_true, ↓reduceIte] at hres
      exact Or.inr ⟨rfl, hres, fun i1 h1 h2 => by omega⟩
    . have hbf : (cnt == 1) = false := beq_false_of_ne hc1
      simp [hbf] at hres
  | succ rem ih =>
    intro i cnt res t hsum hres
    unfold u1HitAux at hres
    dsimp only at hres
    by_cases hp : pred i
    . rcases hp with ⟨hj, hl, hm⟩
      rw [if_pos hj, if_pos hl, if_pos hm] at hres
      by_cases hc0 : cnt = 0
      . subst hc0
        simp only [beq_self_eq_true, ↓reduceIte] at hres
        rcases ih (i + 1) 1 (some (sort4 i _ _ _)) t (by omega) hres with hleft | ⟨_, hreq, hnone⟩
        . omega
        . injection hreq with ht
          refine Or.inl ⟨rfl, i, le_refl _, by omega, ⟨hj, hl, hm⟩, ?_, ht.symm⟩
          intro i1 h1 h2 hp1
          by_cases heq : i1 = i
          . exact heq
          . exfalso; exact hnone i1 (by omega) h2 hp1
      . have hbf : (cnt == 0) = false := beq_false_of_ne hc0
        simp [hbf] at hres
    . have hskip : u1HitAux pts pos u h rem (i + 1) cnt res = some t := by
        by_cases hj : getDNat pos (addF2Nat (getDNat pts i) u) < 15
        . rw [if_pos hj] at hres
          by_cases hl : getDNat pos (addF2Nat (getDNat pts i) h) < 15
          . rw [if_pos hl] at hres
            have hm : ¬(getDNat pos (addF2Nat (addF2Nat (getDNat pts i) u) h) < 15) := fun h' => hp ⟨hj, hl, h'⟩
            rwa [if_neg hm] at hres
          . rwa [if_neg hl] at hres
        . rwa [if_neg hj] at hres
      rcases ih (i + 1) cnt res t (by omega) hskip with ⟨rfl, i0, hi01, hi02, hp0, huniq, ht⟩ | ⟨rfl, hreq, hnone⟩
      . refine Or.inl ⟨rfl, i0, by omega, hi02, hp0, ?_, ht⟩
        intro i1 h1 h2 hp1
        by_cases heq : i1 = i
        . subst heq; exact absurd hp1 hp
        . exact huniq i1 (by omega) h2 hp1
      . refine Or.inr ⟨rfl, hreq, fun i1 h1 h2 hp1 => ?_⟩
        by_cases heq : i1 = i
        . subst heq; exact hp hp1
        . exact hnone i1 (by omega) h2 hp1
private lemma idxOf_lt_iff_mem (pts : List Nat) (hlen : pts.length = 15) (x : Nat) :
    pts.idxOf x < 15 ↔ x ∈ pts := by
  rw [← hlen]; exact List.idxOf_lt_length_iff
private lemma getDNat_idxOf (pts : List Nat) (x : Nat) (hx : x ∈ pts) :
    getDNat pts (pts.idxOf x) = x := by
  have hlt : pts.idxOf x < pts.length := List.idxOf_lt_length_iff.mpr hx
  rw [getDNat_eq_getElem pts _ hlt, List.getElem_idxOf]
private lemma u1Hit_le_ac_sq (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 15)
    (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0)
    (u h : Nat) (hu : u < 25) (hh : h < 25) :
    let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    (match u1Hit pts (mkPosTbl pts) u h with
     | none => (0 : ℝ)
     | some (a, b, c, d) => p a * p b * p c * p d) ≤
    ‖ac (gShift ψ (f2OfNat u)) (f2OfNat h)‖ ^ 2 := by
  intro p
  cases hhit : u1Hit pts (mkPosTbl pts) u h with
  | none => exact sq_nonneg _
  | some t =>
    rcases t with ⟨a, b, c, d⟩
    dsimp only
    rcases ptsValid_spec pts hvalid with ⟨hlt, _⟩
    rcases u1HitAux_spec pts u h 15 0 0 none (a, b, c, d) rfl hhit with
      ⟨_, i0, _, hi0, ⟨hj0, hl0, hm0⟩, huniq, hteq⟩ | hbad
    . let uF := f2OfNat u; let hF := f2OfNat h
      let x0 := f2OfNat (getDNat pts i0)
      have hxi0_lt : getDNat pts i0 < 25 := hlt _ (getDNat_mem pts i0 (by omega))
      have hadd_lt : ∀ x y, addF2Nat x y < 25 := fun x y => by unfold addF2Nat; omega
      have hj_eq : getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) u) = pts.idxOf (addF2Nat (getDNat pts i0) u) :=
        getDNat_mkPosTbl pts _ (hadd_lt _ _)
      have hl_eq : getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) h) = pts.idxOf (addF2Nat (getDNat pts i0) h) :=
        getDNat_mkPosTbl pts _ (hadd_lt _ _)
      have hm_eq : getDNat (mkPosTbl pts) (addF2Nat (addF2Nat (getDNat pts i0) u) h) =
          pts.idxOf (addF2Nat (addF2Nat (getDNat pts i0) u) h) :=
        getDNat_mkPosTbl pts _ (hadd_lt _ _)
      have hmem_j : addF2Nat (getDNat pts i0) u ∈ pts := (idxOf_lt_iff_mem pts hlen _).mp (by rwa [← hj_eq])
      have hmem_l : addF2Nat (getDNat pts i0) h ∈ pts := (idxOf_lt_iff_mem pts hlen _).mp (by rwa [← hl_eq])
      have hmem_m : addF2Nat (addF2Nat (getDNat pts i0) u) h ∈ pts := (idxOf_lt_iff_mem pts hlen _).mp (by rwa [← hm_eq])
      have hac_eq : ac (gShift ψ uF) hF = gShift ψ uF (x0 + hF) * star (gShift ψ uF x0) := by
        unfold ac
        rw [Finset.sum_eq_single x0]
        . intro x _ hne
          by_cases hxS : x ∈ setOfPts pts
          . by_cases hxuS : x + uF ∈ setOfPts pts
            . by_cases hxhS : x + hF ∈ setOfPts pts
              . by_cases hxuhS : x + hF + uF ∈ setOfPts pts
                . exfalso
                  rw [mem_setOfPts_iff pts hlt] at hxS hxuS hxhS hxuhS
                  let i1 := pts.idxOf (natOfF2 x)
                  have hi1_lt : i1 < 15 := (idxOf_lt_iff_mem pts hlen _).mpr hxS
                  have hpi1 : getDNat pts i1 = natOfF2 x := getDNat_idxOf pts _ hxS
                  have ha1 : addF2Nat (getDNat pts i1) u = natOfF2 (x + uF) := by
                    rw [hpi1, ← natOfF2_f2OfNat u hu]; exact addF2Nat_spec x uF
                  have ha2 : addF2Nat (getDNat pts i1) h = natOfF2 (x + hF) := by
                    rw [hpi1, ← natOfF2_f2OfNat h hh]; exact addF2Nat_spec x hF
                  have ha3 : addF2Nat (addF2Nat (getDNat pts i1) u) h = natOfF2 (x + hF + uF) := by
                    rw [ha1, ← natOfF2_f2OfNat h hh, addF2Nat_spec (x + uF) hF, add_right_comm]
                  have hp1 : getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i1) u) < 15 ∧
                      getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i1) h) < 15 ∧
                      getDNat (mkPosTbl pts) (addF2Nat (addF2Nat (getDNat pts i1) u) h) < 15 := by
                    rw [getDNat_mkPosTbl pts _ (hadd_lt _ _), getDNat_mkPosTbl pts _ (hadd_lt _ _),
                      getDNat_mkPosTbl pts _ (hadd_lt _ _), ha3, ha1, ha2]
                    exact ⟨(idxOf_lt_iff_mem pts hlen _).mpr hxuS,
                           (idxOf_lt_iff_mem pts hlen _).mpr hxhS,
                           (idxOf_lt_iff_mem pts hlen _).mpr hxuhS⟩
                  have heq_i := huniq i1 (Nat.zero_le _) hi1_lt hp1
                  apply hne
                  have hnx : natOfF2 x = getDNat pts i0 := by rw [← hpi1, heq_i]
                  dsimp only [x0]; rw [← hnx, f2OfNat_natOfF2]
                . simp [gShift, hsupp _ hxuhS]
              . simp [gShift, hsupp _ hxhS]
            . simp [gShift, hsupp _ hxuS]
          . simp [gShift, hsupp _ hxS]
        . intro hx0; exact absurd (Finset.mem_univ x0) hx0
      have hnorm : ‖ac (gShift ψ uF) hF‖ ^ 2 =
          ‖ψ (x0 + hF + uF)‖ ^ 2 * ‖ψ (x0 + hF)‖ ^ 2 * ‖ψ (x0 + uF)‖ ^ 2 * ‖ψ x0‖ ^ 2 := by
        rw [hac_eq]; unfold gShift; simp only [norm_mul, norm_star]; ring
      have hadd_f2 : ∀ a b : Nat, a < 25 -> b < 25 -> f2OfNat (addF2Nat a b) = f2OfNat a + f2OfNat b := fun a b ha hb => by
        apply natOfF2_inj
        rw [natOfF2_f2OfNat _ (hadd_lt a b), ← addF2Nat_spec, natOfF2_f2OfNat a ha, natOfF2_f2OfNat b hb]
      have hpj : p (getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) u)) = ‖ψ (x0 + uF)‖ ^ 2 := by
        dsimp only [p]; rw [hj_eq, getDNat_idxOf pts _ hmem_j, hadd_f2 _ _ hxi0_lt hu]
      have hpl : p (getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) h)) = ‖ψ (x0 + hF)‖ ^ 2 := by
        dsimp only [p]; rw [hl_eq, getDNat_idxOf pts _ hmem_l, hadd_f2 _ _ hxi0_lt hh]
      have hpm : p (getDNat (mkPosTbl pts) (addF2Nat (addF2Nat (getDNat pts i0) u) h)) = ‖ψ (x0 + hF + uF)‖ ^ 2 := by
        dsimp only [p]; rw [hm_eq, getDNat_idxOf pts _ hmem_m, hadd_f2 _ _ (hadd_lt _ _) hh,
          hadd_f2 _ _ hxi0_lt hu, add_right_comm]
      have hprod := sort4_prod p i0
        (getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) u))
        (getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) h))
        (getDNat (mkPosTbl pts) (addF2Nat (addF2Nat (getDNat pts i0) u) h))
      rw [← hteq] at hprod
      dsimp only at hprod
      rw [hnorm, hprod, hpj, hpl, hpm]; dsimp only [p, x0]; linarith
    . omega
private def mkU1HitsNat (pts pos a4 : List Nat) : List (Nat × Nat × Nat × Nat × Nat) :=
  (List.range 12).flatMap fun k =>
    let w : Nat := 5000 * (4 - getDNat a4 k)
    if w == 0 then []
    else
      let u := getDNat halfShiftsNat k
      (List.range 24).filterMap fun dh =>
        match u1Hit pts pos u (dh + 1) with
        | some (a, b, c, d) => some (a, b, c, d, w)
        | none => none
private def mkU1BucketsNat (pts pos a4 : List Nat) : List (List (Nat × Nat × Nat × Nat)) :=
  let hits := mkU1HitsNat pts pos a4
  (List.range 15).map fun a =>
    hits.filterMap fun e => if e.1 == a then some (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) else none
private def evalU1N (b c d : Nat) : List (Nat × Nat × Nat × Nat) -> Nat
  | [] => 0
  | (b', c', d', w) :: rest =>
    Nat.add (if Nat.beq b' b && Nat.beq c' c && Nat.beq d' d then w else 0) (evalU1N b c d rest)
private def evalU1HitsNat (a b c d : Nat) : List (Nat × Nat × Nat × Nat × Nat) -> Nat
  | [] => 0
  | (a', b', c', d', w) :: rest =>
    (if a' = a /\ b' = b /\ c' = c /\ d' = d then w else 0) + evalU1HitsNat a b c d rest
private lemma evalU1HitsNat_append (a b c d : Nat) (l1 l2 : List (Nat × Nat × Nat × Nat × Nat)) :
    evalU1HitsNat a b c d (l1 ++ l2) = evalU1HitsNat a b c d l1 + evalU1HitsNat a b c d l2 := by
  induction l1 with
  | nil => simp [evalU1HitsNat]
  | cons e rest ih => rcases e with ⟨a', b', c', d', w⟩; simp [evalU1HitsNat, ih, add_assoc]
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
private lemma evalU1HitsNat_filterMap_dh (pts pos : List Nat) (u w a b c d : Nat) (l : List Nat) :
    evalU1HitsNat a b c d (l.filterMap fun dh =>
      match u1Hit pts pos u (dh + 1) with
      | some (a', b', c', d') => some (a', b', c', d', w)
      | none => none) =
    (l.map fun dh =>
      match u1Hit pts pos u (dh + 1) with
      | some (a', b', c', d') => if a' = a /\ b' = b /\ c' = c /\ d' = d then w else 0
      | none => 0).sum := by
  induction l with
  | nil => rfl
  | cons dh rest ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases u1Hit pts pos u (dh + 1) with
    | none => simp [ih]
    | some q => rcases q with ⟨a', b', c', d'⟩; simp [evalU1HitsNat, ih]
private lemma evalU1HitsNat_flatMap_k (pts pos : List Nat) (wf : Nat -> Nat) (M a b c d : Nat) (ks : List Nat) :
    evalU1HitsNat a b c d (ks.flatMap fun k =>
      let w : Nat := wf k
      if w == 0 then []
      else
        let u := getDNat halfShiftsNat k
        (List.range M).filterMap fun dh =>
          match u1Hit pts pos u (dh + 1) with
          | some (a', b', c', d') => some (a', b', c', d', w)
          | none => none) =
    (ks.map fun k =>
      ∑ dh ∈ Finset.range M,
        match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
        | some (a', b', c', d') => if a' = a /\ b' = b /\ c' = c /\ d' = d then wf k else 0
        | none => 0).sum := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.flatMap_cons, evalU1HitsNat_append, ih, List.map_cons, List.sum_cons]
    congr 1
    by_cases hw : wf k = 0
    . have hbt : (wf k == 0) = true := beq_iff_eq.mpr hw
      change evalU1HitsNat a b c d (if wf k == 0 then [] else _) = _
      rw [if_pos hbt]; simp only [evalU1HitsNat]; symm
      exact Finset.sum_eq_zero fun dh _ => by cases u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) <;> simp [hw]
    . have hbf : (wf k == 0) = false := beq_false_of_ne hw
      change evalU1HitsNat a b c d (if wf k == 0 then [] else _) = _
      rw [if_neg (by rw [hbf]; decide), evalU1HitsNat_filterMap_dh, sum_map_range_nat]
private lemma evalU1N_mkU1BucketsNat (pts pos a4 : List Nat) (a b c d : Nat) (ha : a < 15) :
    evalU1N b c d (getDList (mkU1BucketsNat pts pos a4) a) =
      ∑ k ∈ Finset.range 12,
        ∑ dh ∈ Finset.range 24,
          let w : Nat := 5000 * (4 - getDNat a4 k)
          match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
          | some (a', b', c', d') => if a' = a /\ b' = b /\ c' = c /\ d' = d then w else 0
          | none => 0 := by
  rw [getDList_eq_getD]; unfold mkU1BucketsNat
  have ha' : a < ((List.range 15).map fun a => (mkU1HitsNat pts pos a4).filterMap fun e =>
      if e.1 == a then some (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) else none).length := by simp [ha]
  rw [List.getD_eq_getElem _ _ ha', List.getElem_map, List.getElem_range,
    evalU1N_filterMap, mkU1HitsNat,
    evalU1HitsNat_flatMap_k pts pos (fun k => 5000 * (4 - getDNat a4 k)) 24, sum_map_range_nat]
private lemma sum_U1_reg (pts a4 : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 15)
    (ha4 : ∀ k < 12, getDNat a4 k <= 4)
    (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0) :
    let pos := mkPosTbl pts
    let bks := mkU1BucketsNat pts pos a4
    let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList bks t.1) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) ≤
    ∑ k ∈ Finset.range 12,
      (5000 * (4 - (getDNat a4 k : ℝ))) * extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) := by
  intro pos bks p
  have hrew :
      (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList bks t.1) : ℝ) *
          (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) =
      ∑ k ∈ Finset.range 12,
        (5000 * (4 - (getDNat a4 k : ℝ))) *
          ∑ dh ∈ Finset.range 24,
            match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
            | none => (0 : ℝ)
            | some (a, b, c, d) => p a * p b * p c * p d := by
    have h1 : ∀ t ∈ quadsSet15,
        (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList bks t.1) : ℝ) *
          (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) =
        ∑ k ∈ Finset.range 12, ∑ dh ∈ Finset.range 24,
          (5000 * (4 - (getDNat a4 k : ℝ))) *
            (match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
             | none => (0 : ℝ)
             | some q => if q = t then p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2 else 0) := by
      intro ⟨a, b, c, d⟩ ht
      have ha15 : a < 15 := by rw [mem_quadsSet15_iff] at ht; omega
      dsimp only [bks]; rw [evalU1N_mkU1BucketsNat pts pos a4 a b c d ha15]
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk12 := Finset.mem_range.mp hk
      have h4le : getDNat a4 k <= 4 := ha4 k hk12
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun dh _ => ?_
      cases u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
      | none => simp
      | some q =>
        rcases q with ⟨a', b', c', d'⟩
        by_cases heq : a' = a /\ b' = b /\ c' = c /\ d' = d
        . rcases heq with ⟨rfl, rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h4le]
        . have hne : (a', b', c', d') ≠ (a, b, c, d) := fun h => by
            rcases Prod.mk.inj h with ⟨e1, h'⟩; rcases Prod.mk.inj h' with ⟨e2, h''⟩
            rcases Prod.mk.inj h'' with ⟨e3, e4⟩; exact heq ⟨e1, e2, e3, e4⟩
          simp [heq, hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun dh _ => ?_
    rw [← Finset.mul_sum]; congr 1
    cases hhit : u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
    | none => simp
    | some q =>
      have hq_mem : q ∈ quadsSet15 := by
        rcases u1HitAux_spec pts _ _ 15 0 0 none q rfl hhit with
          ⟨_, i0, _, hi0, ⟨hj, hl, hm⟩, _, rfl⟩ | hbad
        . exact sort4_mem_quadsSet15 _ _ _ _ hi0 hj hl hm
        . omega
      rcases q with ⟨a, b, c, d⟩
      rw [Finset.sum_eq_single (a, b, c, d)]
      . simp
      . intro t _ hne; simp [Ne.symm hne]
      . intro hn; exact absurd hq_mem hn
  rw [hrew]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk12 := Finset.mem_range.mp hk
  have hw_nn : 0 <= (5000 * (4 - (getDNat a4 k : ℝ))) := by
    have : (getDNat a4 k : ℝ) <= 4 := by exact_mod_cast ha4 k hk12
    linarith
  refine mul_le_mul_of_nonneg_left ?_ hw_nn
  have hu25 : getDNat halfShiftsNat k < 25 :=
    (by decide : ∀ c : Fin 12, getDNat halfShiftsNat c.val < 25) ⟨k, hk12⟩
  have hsum_ac :
      (∑ dh ∈ Finset.range 24, ‖ac (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) (f2OfNat (dh + 1))‖ ^ 2) =
      extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) := by
    unfold extraG
    refine Finset.sum_bij (fun dh _ => f2OfNat (dh + 1)) (fun dh hdh => ?_)
      (fun a ha b hb h => ?_) (fun v hv => ⟨natOfF2 v - 1, ?_, ?_⟩) (fun _ _ => rfl)
    . have hlt25 : dh + 1 < 25 := by have := Finset.mem_range.mp hdh; omega
      refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩
      have := congrArg natOfF2 h0
      rw [natOfF2_f2OfNat _ hlt25, show natOfF2 0 = 0 by decide] at this; omega
    . have ha' : a + 1 < 25 := by have := Finset.mem_range.mp ha; omega
      have hb' : b + 1 < 25 := by have := Finset.mem_range.mp hb; omega
      have := congrArg natOfF2 h
      rw [natOfF2_f2OfNat _ ha', natOfF2_f2OfNat _ hb'] at this; omega
    . have hv0 : natOfF2 v ≠ 0 := fun h0 => (Finset.mem_erase.mp hv).1 (natOfF2_inj (h0.trans (by decide)))
      have hv25 := natOfF2_lt v
      exact Finset.mem_range.mpr (by omega)
    . have hv0 : natOfF2 v ≠ 0 := fun h0 => (Finset.mem_erase.mp hv).1 (natOfF2_inj (h0.trans (by decide)))
      have hadd1 : natOfF2 v - 1 + 1 = natOfF2 v := by omega
      rw [hadd1, f2OfNat_natOfF2]
  rw [← hsum_ac]
  refine Finset.sum_le_sum fun dh hdh => ?_
  have hdh24 := Finset.mem_range.mp hdh
  exact u1Hit_le_ac_sq pts hvalid hlen ψ hsupp (getDNat halfShiftsNat k) (dh + 1) hu25 (by omega)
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
private def s105Meta (pts p1000 a4 : List Nat) (shTbl : List (List Nat))
    (wK bK : List Nat) (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (S R : Nat) (L : List (List (Nat × List Nat))) : Bool :=
  ptsValid pts && pts.length == 15 && S > 0 &&
  a4.length == 12 && a4.all (fun x => x <= 4) &&
  shTbl == mkShTbl pts &&
  wK == (List.range 12).map (fun k => 40000 + 5 * getDNat a4 k * getDNat p1000 k) &&
  bK == (List.range 12).map (fun k => 20000 - 1250 * getDNat a4 k) &&
  u1Bks == mkU1BucketsNat pts (mkPosTbl pts) a4 &&
  L.length == 15 &&
  (List.range 15).all fun x0 =>
    let row := getDList L x0
    row.length == 15 - x0 &&
    row.all fun e => e.2.length == R && e.1 == e.2.sum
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

namespace Mask11EFDD

private def points : List Nat := [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [2, 3, 4, 6, 8, 9, 10, 11, 15, 20]
private def I2 : List (Nat × Nat) := [(1, 5), (2, 6), (3, 7), (4, 9), (6, 10), (7, 11), (8, 12), (9, 13), (12, 14), (14, 0)]
private def A2 : List (List Int) := [
  [-564, 578], [-36, 17], [-8443, -1312, 722, 3052], [128, -5045],
  [-6780, 4852, 2484, 7389], [7939, 1090, 8225], [124, -381, -591], [11121, -2206, -3105],
  [-194, -170], [-130, -2109], [], [-4205, -353, 453, 1488],
  [], [], [9211, 1016, 9735], [956, -758],
  [7831, -1742, -3248], [-443, -1522, 522], [-687, -3354], [1074, 286],
  [], [], [-199, 132], [-8502, 6078, 2789, 9155],
  [2670, -2157], [222, -1572], [-1331, -1858, 925], [1820, 5308, -2951],
  [-2760, 6412, 9227], [-659, 1826], [], [],
  [], [-455, 1238, 663], [2205, 5356, -1784], [3195, 11320, -6077],
  [], [203, -384], [114, 131], [-5900, -1980, -48, 2033],
  [], [], [], [],
  [], [-1723, 4839, 355], [-580, -1917], [-1289, 2987, 4150],
  [-3230, -1084], [650, -677], [], [],
  [], [], [], [5532, -1444, -2896],
  [-2899, 6755, 9793], [-555, 159], [-1230, 2650], [271, 1422],
  [], [], [], [],
  [], [], [], [-697, -818],
  [219, -20], [-6872, 4816, 1764, 7501], [], [],
  [], [], [], [],
  [], [16, -1546], [-5915, -1252, 291, 2059], [8240, 1557, 9009],
  [], [], [], [],
  [], [], [], [],
  [-2333, 2073, 942, 1999], [1472, 5625, -2937], [], [],
  [], [], [], [],
  [], [], [], [791, -394]]
private def B2 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [-16413, 3427, 5321, -21028], [829, 11612, 4112, 4351, -22532], [-21391, 13733, 6553, 12724], [],
  [], [], [], [],
  [], [], [-2303, -23721, -9737, -18047], [-18109, 18781, 9492],
  [-3971, -93, -25553], [-20460, 11836, 4506, 10174], [], [],
  [], [], [], [],
  [-22434, 7018, 7443, -4675, 7041], [16173, -13268, -12691, -394, -17520], [15197, -11734, -11441, -467, -15985], [-16662, 20685, 8562],
  [677, 12068, 5273, 4302, -23672], [], [], [-4143, -143, -28688],
  [], [], [], [18921, 16102, 3944],
  [-22411, -8325, 1907], [7659, 12287, -24724, 2521, -454], [14464, -10966, -11959, -455, -15345], [-4021, -121, -27061],
  [], [], [], [],
  [], [-2226, -19876, -7519, -14972], [640, 13198, 6090, 4422, -26684], [-25204, -9292, 2264],
  [7928, 13177, -26467, 2716, -663], [], [-19756, 12940, 6438, 12317], [],
  [], [], [], [-25624, 6848, 8349, -5505, 6540],
  [-2169, -19468, -7530, -15073], [-16935, 4180, 5646, -22141], [16862, 14225, 3650], [16427, -11426, -12166, -1212, -17356],
  [605, 13279, 6132, 4286, -26522], [-25896, -9433, 1960], [], [],
  [], [], [-25121, 7406, 8765, -5353, 6871], [-2463, -18714, -6452, -14356],
  [-16590, 3800, 5505, -22501], [7394, 11976, -24359, 2010, -631], [-17756, 20492, 9220], [699, 10695, 3861, 3701, -20417],
  [-21435, 14155, 7013, 13004], [], [], [],
  [], [], [], [-25137, 6713, 8674, -4788, 6913],
  [-15972, 3630, 5170, -21634], [20207, 17431, 4237], [7294, 11823, -23897, 2771, -841], [15542, -11664, -11859, -479, -16306],
  [], [], [], [],
  [], [], [], [],
  [], [-24495, 6758, 7969, -3676, 6085], [7117, 11585, -23466, 2520, -814], []]
private def w2 : List Nat := [44966, 77447, 82417, 80962, 84724, 66240, 86593, 71158, 82414, 85823, 0, 43987, 85874, 81060, 69592, 83589, 74934, 89659, 69988, 81399, 0, 0, 44997, 72318, 84002, 72633, 94695, 76675, 79336, 74521, 0, 0, 0, 44889, 80738, 69224, 77444, 80194, 78853, 86212, 0, 0, 0, 0, 45000, 81128, 72994, 77597, 81266, 85920, 0, 0, 0, 0, 0, 42944, 74330, 91966, 83066, 77580, 0, 0, 0, 0, 0, 0, 45000, 76036, 81374, 113508, 0, 0, 0, 0, 0, 0, 0, 44879, 78736, 74439, 0, 0, 0, 0, 0, 0, 0, 0, 44267, 80750, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44960]
private def index2 : shiftIndexOk points E2 I2 5 = true := by decide
private def lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 5 = true := by decide
private def fast2 : SevenPointCertificate.groupRows E2
    (SevenPointCertificate.resZ E2 A2 B2 w2) = true := by decide +kernel
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true :=
  SevenPointCertificate.shiftRow_of_fast E2 A2 B2 w2 _ lengths2
    (SevenPointCertificate.fast_of_group _ _ fast2)

/-! Shift 6. -/
private def E3 : List Nat := [0, 2, 3, 7, 8, 9, 10, 14]
private def I3 : List (Nat × Nat) := [(0, 4), (1, 6), (2, 7), (5, 10), (6, 11), (7, 8), (8, 13), (11, 12)]
private def A3 : List (List Int) := [
  [216, 49], [], [], [9235, -17157],
  [], [3576, -7420], [3147, -26948], [-3130, -6185],
  [], [], [336, 35], [974, -1948],
  [-1006, 1359], [3643, -5010], [25888, 3025, -1461], [9838, 4218, -10767],
  [], [], [], [-2605, 3442],
  [3342, -4583], [6454, -11995], [-5096, 15095], [29289, 3531, -1533],
  [], [], [], [403, 1043],
  [1388, -9908], [2529, 956, -2306], [-1045, 1087], [],
  [], [], [], [],
  [3861, 1681, -4318], [4030, 531, -157], [-73, -1], [-89, 94],
  [], [], [], [],
  [], [-1575, 5105], [], [-763, 1612],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], []]
private def B3 : List (List Int) := [
  [], [], [5843, 28956, -18508], [],
  [], [], [], [],
  [3882, 19089, -12130], [], [], [],
  [], [], [], [],
  [], [-23986, -9351, -8935, 3398], [], [],
  [], [], [], [],
  [8910, -4513, 10676, 23289], [6296, -17313, 22394], [2369, 9632], [],
  [], [], [], [],
  [11411, 20123], [19997, 10906, -1895, -14290], [6542, -18225, 23611], [-22655, -8386, -8414, 3006],
  [], [], [], [],
  [2308, 9620], [8944, -4620, 11281, 23493], [20288, 11157, -2214, -14195], [5920, 29462, -18844],
  [-26349, -10347, -9806, 4141], [], [], [],
  [], [], [2049, 580], [11734, 20891],
  [8942, -4616, 11396, 23710], [18876, 11191, -3127, -14102], [], [-26009, -10420, -9772, 4384],
  [], [2414, 670], [], [9225, -4819, 12397, 24536],
  [17990, 11564, -3343, -15132], [5306, -14912, 19363], [], []]
private def w3 : List Nat := [44997, 93670, 59243, 63211, 93242, 111714, 83194, 117597, 0, 45000, 82286, 77719, 83524, 79055, 85925, 108159, 0, 0, 45000, 114147, 71769, 73598, 107081, 76365, 0, 0, 0, 44937, 81824, 56459, 91178, 76798, 0, 0, 0, 0, 43180, 73440, 80334, 85121, 0, 0, 0, 0, 0, 43572, 85490, 88568, 0, 0, 0, 0, 0, 0, 45000, 75012, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index3 : shiftIndexOk points E3 I3 6 = true := by decide
private def lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 4 = true := by decide
private def fast3 : SevenPointCertificate.groupRows E3
    (SevenPointCertificate.resZ E3 A3 B3 w3) = true := by decide +kernel
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true :=
  SevenPointCertificate.shiftRow_of_fast E3 A3 B3 w3 _ lengths3
    (SevenPointCertificate.fast_of_group _ _ fast3)

/-! Shift 7. -/
private def E4 : List Nat := [0, 2, 4, 6, 7, 8, 9, 13, 14, 20]
private def I4 : List (Nat × Nat) := [(0, 5), (1, 7), (3, 4), (4, 10), (5, 11), (6, 8), (7, 9), (10, 12), (11, 13), (14, 1)]
private def A4 : List (List Int) := [
  [], [2961, 2540], [1761, 161, 957], [-4272, -411, 1915],
  [1641, 452], [5063, 1429, -3626, -3524], [3406, -3444, 2642], [7196, -7242, 449, -1693],
  [11769, -3088, 10076], [], [], [527, 1612, 696],
  [-1926, 525], [4683, 1347, -3411, -3559], [5148, -5346, 3302], [253, -1615],
  [-5828, -535, 3319], [-197, 320, 313], [998, 870, 414], [-6089, 3461],
  [], [], [835, -1449], [2155, -9186],
  [-10032, -685, 5532], [3625, 884], [5046, 1300, -3137, -3629], [-462, -1327, 800],
  [8190, -8538, 393, -1826], [], [], [],
  [], [503, 854, 6], [5723, -4992, 85, -1211], [10501, -3434, 9312],
  [5128, -4579, -4575], [], [6963, -1838, -4785], [-1907, 575],
  [], [], [], [],
  [479, -1141, 527], [6413, -5689, -4619], [758, 781, 295], [6131, -1365, -4388],
  [-1676, 2388], [1676, 1360], [], [],
  [], [], [], [1005, -654, -305],
  [-374, -768, 184], [-345, 398], [537, 951], [-14, 1381],
  [], [], [], [],
  [], [], [4177, -3302, -77, -698], [372, 619],
  [], [-848, -1758, -921], [], [],
  [], [], [], [],
  [], [], [-8821, 4966], [8496, 2447, -6355, -6377],
  [], [], [], [],
  [], [], [], [],
  [], [5003, -5398, 2675], [], [],
  [], [], [], [],
  [], [], [], [3687, -950, -2792]]
private def B4 : List (List Int) := [
  [], [], [-13142, -19832, -7636, -18479, 2452], [],
  [], [], [], [],
  [], [-24234, 8618, 5656, -14887, 8874], [-8869, -6517, -5899, 20509, 15775], [],
  [], [], [], [],
  [], [], [], [-748, 20654, -2835, -13146, -13919, 1050],
  [], [-6781, -2257, -1886, 23444, 14667], [], [],
  [], [], [], [],
  [], [-15817, -6223, -1855, -21228, -11142], [2096, -10251, 22235, -11110], [-13775, -2987, -3268, -20755, -11689],
  [-1284, 20449, -1976, -10823, -15059, 1773], [], [], [],
  [-11701, -9103, -8850, 17163, 16642], [], [], [23111, 14035, -1291],
  [-1248, 21081, -3687, -10719, -11382, 3410], [-21354, 6666, 3098, -11345, 9075], [11261, 23062, 11737], [-7619, -14731, -6803, -19824, 940],
  [], [], [], [],
  [], [-8594, 23340, -6789], [9271, 18640, 9679], [2157, -10207, 22207, -11240],
  [-14305, -4041, -1614, -20245, -10577], [-8113, -2808, -4097, 22804, 15185], [-13440, -19425, -7042, -17512, 2668], [],
  [], [], [], [10790, -19950],
  [-13961, -4845, -1906, -19563, -10238], [193, 22201, -1879, -11333, -13618, 1580], [-20165, 7033, 4022, -12053, 7589], [],
  [-7127, -1142, -1446, 23908, 14533], [-11207, -16700, -6405, -15641, 2170], [], [],
  [], [18539, -4464, -17969], [10667, -19096], [21675, 13409, -1548],
  [18419, -4333, -18233], [-1582, 22861, -4030, -12524, -12092, 3523], [2670, -10274, 22578, -11253], [-25738, 7685, 4498, -13389, 10951],
  [-14332, -4863, -2369, -20713, -10893], [], [], [],
  [17759, -4070, -17687], [-9341, 24860, -6802], [], [10161, 20165, 10617],
  [378, 23561, -2862, -13793, -10925, 1928], [2529, -11299, 24501, -11995], [-22442, 7115, 3975, -12266, 9217], [-11282, -16608, -6767, -14821, 2261],
  [], [], [], [],
  [], [], [], [],
  [], [-10157, 26980, -6901], [23510, 15174, -2262], []]
private def w4 : List Nat := [45000, 77968, 71205, 82528, 84072, 90982, 82998, 90710, 75280, 70304, 0, 44830, 78831, 78758, 80645, 83449, 77092, 87386, 82326, 77404, 0, 0, 44860, 77009, 73590, 82038, 83732, 85344, 112825, 76644, 0, 0, 0, 44950, 81280, 67503, 73107, 77157, 85131, 83162, 0, 0, 0, 0, 44907, 69189, 78085, 79609, 75735, 86531, 0, 0, 0, 0, 0, 44921, 85218, 67939, 76027, 94183, 0, 0, 0, 0, 0, 0, 43556, 80855, 79726, 85440, 0, 0, 0, 0, 0, 0, 0, 45000, 81192, 68101, 0, 0, 0, 0, 0, 0, 0, 0, 45000, 77527, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43884]
private def index4 : shiftIndexOk points E4 I4 7 = true := by decide
private def lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 6 = true := by decide
private def fast4 : SevenPointCertificate.groupRows E4
    (SevenPointCertificate.resZ E4 A4 B4 w4) = true := by decide +kernel
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true :=
  SevenPointCertificate.shiftRow_of_fast E4 A4 B4 w4 _ lengths4
    (SevenPointCertificate.fast_of_group _ _ fast4)

/-! Shift 8. -/
private def E5 : List Nat := [0, 3, 4, 6, 7, 8, 13, 20]
private def I5 : List (Nat × Nat) := [(0, 6), (2, 4), (3, 5), (4, 11), (5, 8), (6, 9), (10, 13), (14, 2)]
private def A5 : List (List Int) := [
  [], [919, 1059, -8550], [], [8712, 5085, -14006],
  [6864, -3247], [5379, -2566], [2248, 4904], [],
  [], [-584, -58], [-3047, -4875], [],
  [4367, -4464], [7881, 4582, -12427], [5963, -16567], [],
  [], [], [9, -66, 23], [5011, -5248],
  [2997, 1692, -4940], [6954, -3258], [-2168, -2464], [],
  [], [], [], [1416, 1515],
  [3658, 7921], [-2732, 1232], [], [-4183, 1661],
  [], [], [], [],
  [1006, -363], [], [-1967, 7], [-3479, -5788],
  [], [], [], [],
  [], [-854, 2564], [], [583, 621, -4616],
  [], [], [], [],
  [], [], [], [14874, -7157],
  [], [], [], [],
  [], [], [], [640, 2]]
private def B5 : List (List Int) := [
  [], [2740, 20604], [8402, 15907, 20237, 13801], [],
  [], [], [], [8017, -26338, -14484],
  [], [], [], [],
  [], [], [], [-20401, -7369, 11308, -8889],
  [], [6838, 13764, 17634, 12102], [], [],
  [], [], [], [22899, -2929, -19582],
  [-20769, -14373], [-24345, -8214, 13335, -10086], [-19461, -10230, 8160], [],
  [], [], [], [],
  [-21800, -11298, 8713], [22160, -2296, -19336], [-20305, -6998, 11223, -8509], [7188, 15252, 19285, 13903],
  [], [], [], [28139, 7333],
  [-21591, -7464, 11934, -9073], [7586, -22838, -12836], [19751, -1645, -17519], [3077, 23682],
  [8969, 14286, 18549, 11732], [], [], [-18364, -14913],
  [-17582, -14200], [], [], [-28493, -15023, 12086],
  [-21381, -14799], [7989, -26324, -14473], [], [],
  [], [], [], [],
  [], [], [26726, 6714], []]
private def w5 : List Nat := [45000, 94643, 73818, 73205, 83176, 80892, 93005, 71612, 0, 44982, 83665, 73015, 74539, 70927, 104498, 86130, 0, 0, 44998, 89868, 85205, 82064, 119461, 74180, 0, 0, 0, 44784, 73718, 91035, 60819, 118986, 0, 0, 0, 0, 44942, 81688, 85997, 75439, 0, 0, 0, 0, 0, 44634, 71687, 90915, 0, 0, 0, 0, 0, 0, 45000, 68408, 0, 0, 0, 0, 0, 0, 0, 44978]
private def index5 : shiftIndexOk points E5 I5 8 = true := by decide
private def lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 4 = true := by decide
private def fast5 : SevenPointCertificate.groupRows E5
    (SevenPointCertificate.resZ E5 A5 B5 w5) = true := by decide +kernel
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true :=
  SevenPointCertificate.shiftRow_of_fast E5 A5 B5 w5 _ lengths5
    (SevenPointCertificate.fast_of_group _ _ fast5)

/-! Shift 9. -/
private def E6 : List Nat := [0, 2, 3, 4, 6, 7, 9, 11, 16, 20]
private def I6 : List (Nat × Nat) := [(0, 7), (1, 4), (2, 5), (3, 6), (4, 8), (5, 9), (7, 10), (9, 12), (13, 14), (14, 3)]
private def A6 : List (List Int) := [
  [-63, 180], [4, -12001, 2799, -9022], [-263, 55], [-1407, -1399, -806],
  [-5621, 2879, -7070, -16120], [3322, -1471, -6476], [-603, -3234, 1582], [-3638, -4886, -4281],
  [], [270, -629], [], [-4517, 16, -1265],
  [146, -241], [-2197, -5216, -4486], [321, -477], [-1529, -9262, 4127],
  [423, -204, 424, 786], [373, -777, 1285], [1877, -1352], [-5019, 7794, -1422],
  [], [], [313, -1919, -1585], [-54, -9590, 2311, -7553],
  [-1058, -6813, 3044], [80, -380], [6777, -3485, -12051], [1483, -3334],
  [], [4718, 311], [], [],
  [], [-634, 535], [463, -4549], [-1751, 983, -2116, -4652],
  [1087, -1739], [-27, -1043], [9725, -7844, 795], [],
  [], [], [], [],
  [], [66, 696, -538], [89, 2084], [],
  [-15479, 21864, -4092], [-2927, -7283, -6558], [], [],
  [], [], [], [-671, 2247],
  [-5480, -8180, -6788], [1975, -1540], [5149, 69], [-53, -4182, 940, -3169],
  [], [], [], [],
  [], [], [-187, -1737, 1786], [3378, -6599, 942],
  [-109, -304], [998, -237, 638], [], [],
  [], [], [], [],
  [], [-2107, -1296, -89], [-121, -12887, 3078, -10090], [-4121, 2252, -5432, -12862],
  [], [], [], [],
  [], [], [], [],
  [2615, -1709, -2110], [-3005, -4417, -3691], [], [],
  [], [], [], [],
  [], [], [], [-465, -1034, 286]]
private def B6 : List (List Int) := [
  [], [], [-40, -4871, 9647, -4369, 24564], [-23421, -2080, -10983, -4198],
  [], [], [], [],
  [731, -135, -6331, 26651, -10255], [-1912, 18949, 2993, 17209, 7592], [409, -4274, 9820, -5875, 26822], [],
  [], [], [], [],
  [], [], [13110, 10417, -15591], [-8695, -9950, -13995, 18770, 6441],
  [], [-22845, -2242, -10941, -4053], [], [],
  [], [], [], [],
  [-5519, -23091, -15280, 1578], [-19442, -20009, -4274], [], [311, -4710, 9612, -3135, 24591],
  [-27184, -3859, -12323, -4705], [], [], [],
  [], [], [-14502, -21671], [4415, 22944, 1333, -8795, -6883, 12467],
  [24302, 8341], [4171, 21326, 1441, -8335, -6353, 12065], [-18706, -19658, -4568], [-8392, -10056, -13335, 18615, 6218],
  [], [], [633, -4740, 10370, -4219, 27395], [],
  [], [15049, 12047, -17830], [-8507, -9769, -13331, 18146, 5991], [-4059, 20915, 3942, 17710, 8038],
  [3981, 22998, 621, -8616, -7164, 11478], [-17288, -18368, -3719], [-26300, -2288, -12234, -4726], [],
  [], [], [], [-6106, -22490, -14985, 3186],
  [4510, 20993, 2138, -8372, -5954, 13222], [-8828, -11104, -14405, 19825, 6886], [27907, 9573], [-2853, 21778, 3456, 18832, 8583],
  [], [545, -3315, 8739, -2771, 24961], [], [],
  [], [1248, -777, -5890, 27838, -7246], [12304, 9518, -14702], [1647, -861, -5646, 27175, -9237],
  [-14416, -22036], [-4942, -20411, -13459, 1414], [-4024, 20533, 3689, 17244, 7652], [4784, 22234, 2031, -8834, -6497, 13432],
  [-7961, -10564, -13983, 18198, 6770], [], [], [],
  [], [], [], [],
  [], [2228, -290, -4337, 24872, -8108], [-6034, -21465, -14182, 3317], [-2883, 20124, 3093, 17427, 7664],
  [], [], [], [],
  [], [], [], [],
  [], [2305, -1058, -4398, 24686, -10721], [3374, 23614, -892, -8485, -8092, 8853], []]
private def w6 : List Nat := [44997, 64896, 83032, 85214, 69504, 81708, 82034, 94320, 77196, 83703, 0, 43899, 86843, 80929, 83498, 72356, 77488, 76921, 93558, 77387, 0, 0, 44685, 65888, 79298, 79869, 66311, 84663, 80018, 79049, 0, 0, 0, 44965, 82226, 85987, 73654, 88736, 78164, 78607, 0, 0, 0, 0, 45000, 76513, 74847, 79634, 83279, 80292, 0, 0, 0, 0, 0, 44724, 76928, 78584, 83262, 79688, 0, 0, 0, 0, 0, 0, 44686, 79831, 84530, 76710, 0, 0, 0, 0, 0, 0, 0, 44692, 66865, 71644, 0, 0, 0, 0, 0, 0, 0, 0, 44288, 78607, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44929]
private def index6 : shiftIndexOk points E6 I6 9 = true := by decide
private def lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 6 = true := by decide
private def fast6 : SevenPointCertificate.groupRows E6
    (SevenPointCertificate.resZ E6 A6 B6 w6) = true := by decide +kernel
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true :=
  SevenPointCertificate.shiftRow_of_fast E6 A6 B6 w6 _ lengths6
    (SevenPointCertificate.fast_of_group _ _ fast6)

/-! Shift 10. -/
private def E7 : List Nat := [0, 3, 4, 6, 10, 15]
private def I7 : List (Nat × Nat) := [(0, 8), (2, 10), (3, 11), (4, 13), (8, 14), (12, 0)]
private def A7 : List (List Int) := [
  [-4293, 12462], [1164, -19265], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [355, -4387], [-20486, -4306],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [-11174, 32183], [], [],
  [], [], [], [-2805, -639]]
private def B7 : List (List Int) := [
  [], [], [-2682, -29691], [],
  [], [-12749, -15454], [], [],
  [], [], [], [],
  [], [-1921, -23910], [], [],
  [], [17391, -22732], [], [],
  [], [], [], [],
  [-11113, -13543], [], [], [],
  [], [], [], [],
  [], [15626, -20590], [], []]
private def w7 : List Nat := [36313, 101374, 75562, 120000, 104654, 99931, 0, 45000, 91231, 120000, 120000, 120000, 0, 0, 44031, 98088, 120000, 79040, 0, 0, 0, 45000, 120000, 86594, 0, 0, 0, 0, 45000, 61969, 0, 0, 0, 0, 0, 44585]
private def index7 : shiftIndexOk points E7 I7 10 = true := by decide
private def lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 2 = true := by decide
private def fast7 : SevenPointCertificate.groupRows E7
    (SevenPointCertificate.resZ E7 A7 B7 w7) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7
    (SevenPointCertificate.fast_of_group _ _ fast7)

/-! Shift 11. -/
private def E8 : List Nat := [0, 2, 3, 4, 9, 14, 16, 20]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (3, 8), (7, 12), (11, 14), (13, 1), (14, 4)]
private def A8 : List (List Int) := [
  [1738, 2057, -216], [1435, 2841], [-3451, -919], [399, -228, -164],
  [-3364, -631], [], [], [-1677, -2759],
  [], [-223, -211, -1], [5748, 5517, -1110], [449, 2232],
  [], [291, -348], [-3916, 1507], [],
  [], [], [324, 2470], [3356, 6832],
  [-2874, 470], [], [], [-14071, 19021],
  [], [], [], [-2673, -730],
  [], [-12200, 11781], [11462, 8109], [],
  [], [], [], [],
  [-1068, 732], [-7500, 3307], [-2335, -4072], [4114, -1091, -1036],
  [], [], [], [],
  [], [-3760, 5062], [9224, 9266, -1772], [-2015, -371],
  [], [], [], [],
  [], [], [-465, 1], [-3593, 3421],
  [], [], [], [],
  [], [], [], [-1678, -1529]]
private def B8 : List (List Int) := [
  [], [], [-17606, 21128, 5238], [24989, 6110, -10113],
  [], [], [-10145, 27186, 3694], [391, 28775, -2099],
  [-17413, 21005, 5355], [], [], [],
  [], [], [10605, 4225, -25769], [11908, 17385, 21103],
  [], [25404, 6707, -9328], [], [],
  [], [], [25518, 10234, -7522], [],
  [], [-18156, 21736, 5102], [25362, 5457, -12159], [],
  [], [], [], [2082, 16029, -25816],
  [1494, 14454, -22449], [11193, 15447, 18901], [], [1355, 27179, -479],
  [], [], [], [-10673, 27065, 2862],
  [-10007, 24137, 1848], [25714, 9327, -5295], [8102, 5152, -23080], [],
  [123, 28590, -2339], [], [], [],
  [], [], [], [],
  [26026, 9310, -5218], [11620, 16976, 20616], [], [],
  [], [], [], [],
  [], [9078, 4658, -23972], [1665, 14640, -22990], []]
private def w8 : List Nat := [44634, 80837, 80170, 81784, 83658, 85692, 77217, 77850, 0, 44994, 77896, 78333, 83942, 81177, 79401, 75531, 0, 0, 44688, 76059, 119575, 88756, 79375, 92009, 0, 0, 0, 44614, 82961, 105617, 110142, 73613, 0, 0, 0, 0, 44915, 75496, 79334, 76308, 0, 0, 0, 0, 0, 43011, 68883, 85851, 0, 0, 0, 0, 0, 0, 44989, 81486, 0, 0, 0, 0, 0, 0, 0, 44741]
private def index8 : shiftIndexOk points E8 I8 11 = true := by decide
private def lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 3 = true := by decide
private def fast8 : SevenPointCertificate.groupRows E8
    (SevenPointCertificate.resZ E8 A8 B8 w8) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8
    (SevenPointCertificate.fast_of_group _ _ fast8)

/-! Shift 12. -/
private def E9 : List Nat := [2, 3, 4, 8, 9, 13, 15, 16, 20]
private def I9 : List (Nat × Nat) := [(1, 11), (2, 8), (3, 9), (6, 12), (7, 13), (10, 14), (12, 1), (13, 2), (14, 5)]
private def A9 : List (List Int) := [
  [3801, 917, -2023], [], [-4192, 9157], [-2140, -623],
  [7621, 5992, -227], [-1875, 1084], [-4920, -2850], [-94, -631],
  [], [], [74, -54], [],
  [7086, 5738, -316], [-195, -5279, 3316], [-524, -27381, 7304], [-87, -604],
  [4294, -3309], [526, 12176], [], [],
  [788, -616, 769], [491, -4543, 2548], [-434, 1383], [1484, 1543],
  [4639, -3561], [-469, -227], [-4468, 77, 3414], [],
  [], [], [-769, -2671, 381], [593, 547],
  [], [196, 5877], [-7526, -780, 7154], [-1162, -2694, 1090],
  [], [], [], [],
  [], [-3276, -1906], [-3359, -162, 3003], [],
  [4112, 1425, -2919], [], [], [],
  [], [], [], [-1133, -1602, 362],
  [7698, 2517, -5282], [449, -1521], [], [],
  [], [], [], [],
  [1236, -177], [4310, 3446, -175], [-2362, 1348], [],
  [], [], [], [],
  [], [], [-595, -1163, 927], [-1096, -27513, 7318],
  [], [], [], [],
  [], [], [], [],
  [1167, 1293]]
private def B9 : List (List Int) := [
  [], [], [], [],
  [], [], [6980, -16992, 7279, 21279, -6334], [12029, 24864, 2475],
  [20380, 14767, 13079], [10545, -12741, -17051, -15032], [], [],
  [], [], [], [16166, -17632, 8731, 10386],
  [8670, -19377, 8146, 18685, 1525], [-3453, 1668], [], [10609, -13425, -17319, -14807],
  [], [], [], [],
  [-5976, 23308, -14661], [16235, -18829, 10628, 10394], [-6044, 2155, 23099, -15760], [-19980, 17617],
  [11343, 7266, -2276, -22027], [-5574, 2296, 22270, -15569], [], [],
  [], [], [], [14588, -17231, 9510, 9888],
  [20474, 13850, 11879], [-18342, 16724], [11812, 7561, -2068, -23239], [11552, -13950, -18542, -15615],
  [], [], [], [],
  [-5406, 21511, -13541], [10270, 25503, 39], [], [-7456, 23315, -14435],
  [11604, 6850, -5442, -24057], [-6258, 2272, 24211, -16689], [], [],
  [], [], [], [],
  [], [6079, -17963, 7216, 18333, -1934], [10924, 25817, 655], [22291, 14701, 12444],
  [], [], [], [],
  [], [], [14852, -17984, 10297, 9953], [7510, -17490, 7228, 17503, 494],
  [-4385, 1239], [10664, -12383, -16650, -13870], [], [],
  [], [], [], [],
  [], [6811, -17406, 7167, 17157, 92], [13030, 7850, -5277, -26609], [-5794, 1963, 22349, -15567],
  []]
private def w9 : List Nat := [44030, 80488, 114928, 84273, 77691, 81971, 74215, 81527, 79776, 0, 44999, 79401, 82246, 87246, 79832, 82164, 75107, 111838, 0, 0, 44919, 79895, 82843, 79392, 78593, 78030, 77262, 0, 0, 0, 44606, 74182, 80503, 80694, 77121, 84613, 0, 0, 0, 0, 45000, 73830, 79667, 83942, 84860, 0, 0, 0, 0, 0, 45000, 76407, 114286, 85118, 0, 0, 0, 0, 0, 0, 44921, 81641, 71265, 0, 0, 0, 0, 0, 0, 0, 44869, 40452, 0, 0, 0, 0, 0, 0, 0, 0, 44847]
private def index9 : shiftIndexOk points E9 I9 12 = true := by decide
private def lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private def fast9 : SevenPointCertificate.groupRows E9
    (SevenPointCertificate.resZ E9 A9 B9 w9) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9
    (SevenPointCertificate.fast_of_group _ _ fast9)

/-! Shift 13. -/
private def E10 : List Nat := [0, 2, 3, 7, 8, 15, 16, 20]
private def I10 : List (Nat × Nat) := [(0, 10), (1, 8), (2, 9), (5, 12), (6, 13), (12, 2), (13, 3), (14, 6)]
private def A10 : List (List Int) := [
  [-5987, -3307], [-208, -644], [792, 6102], [-5628, -4666],
  [], [-10911, -4285], [], [],
  [], [], [-15558, -8438], [],
  [1733, 9577, -11346], [], [-16683, -12318], [1263, 1079],
  [], [], [], [994, 11815, -12817],
  [-2842, 286], [-5607, -4362], [], [-11700, -10060, -869],
  [], [], [], [],
  [-2849, -5552], [-1776, -1236], [-19293, -16609, -1301], [550, 1756],
  [], [], [], [],
  [-2116, -2040], [-7258, -6209, -561], [], [1155, 8486],
  [], [], [], [],
  [], [880, 4283, -4646], [-2000, 177], [-1430, -2759],
  [], [], [], [],
  [], [], [-3877, -3089], [-7214, -5886],
  [], [], [], [],
  [], [], [], [2642, -242]]
private def B10 : List (List Int) := [
  [], [], [-26783, -4764], [],
  [], [], [22216, 18946], [-30402, -8767, -6538, 7106],
  [-24536, -4580], [], [], [],
  [], [6493, -6829, -25629, -1373], [], [7467, 24483],
  [], [5705, 1881, -18914], [], [],
  [], [7632, -8666, 6422, -20667], [8050, -8520, -32252, -1912], [-22196, -1621],
  [7478, 23964], [-26609, -7730, -5832, 6169], [-7283, 6958], [],
  [], [], [], [7341, -7503, -30302, -2070],
  [-22199, -1619], [], [-29240, -8392, -6444, 6655], [6861, 1985, -19841],
  [], [], [], [7783, -9076, 6827, -22957],
  [], [], [], [7920, -9653, 7312, -24092],
  [6139, -6358, -24156, -1739], [], [], [],
  [], [], [], [20013, 16845],
  [9127, -9863, 7433, -24456], [7731, 2605, -24537], [], [],
  [], [], [], [],
  [], [-22870, -6881, -5282, 5296], [-7415, 6866], []]
private def w10 : List Nat := [42660, 88827, 81105, 85817, 95229, 113129, 77374, 65280, 0, 45000, 84645, 78006, 108826, 82623, 98495, 87102, 0, 0, 45000, 99683, 69029, 87389, 60937, 83291, 0, 0, 0, 45000, 95818, 80275, 53296, 68196, 0, 0, 0, 0, 44567, 82187, 78303, 80503, 0, 0, 0, 0, 0, 42963, 86366, 88199, 0, 0, 0, 0, 0, 0, 43770, 110559, 0, 0, 0, 0, 0, 0, 0, 44647]
private def index10 : shiftIndexOk points E10 I10 13 = true := by decide
private def lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 4 = true := by decide
private def fast10 : SevenPointCertificate.groupRows E10
    (SevenPointCertificate.resZ E10 A10 B10 w10) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10
    (SevenPointCertificate.fast_of_group _ _ fast10)

/-! Shift 14. -/
private def E11 : List Nat := [0, 2, 4, 6, 7, 11, 15, 16, 20]
private def I11 : List (Nat × Nat) := [(0, 11), (1, 9), (3, 10), (4, 12), (5, 13), (9, 14), (12, 3), (13, 0), (14, 7)]
private def A11 : List (List Int) := [
  [], [-13391, -8741, 3564], [-4630, -16054], [5874, -24571, 2418, -14057],
  [-1210, -144], [-425, 1549], [4485, 3826, 16406], [],
  [], [], [-2475, -8743], [-6012, 11111, 6906],
  [], [], [-167, -966], [1137, -36],
  [-674, 378], [-4174, 10924, 1017, 9618], [], [],
  [], [297, 28], [5043, -25039, 1272, -14716], [1117, -1955],
  [], [6113, 5378, 20362], [], [],
  [], [], [], [-218, 1320],
  [389, 60], [], [-5148, 15046, 1223, 12583], [-5012, 8788, 6435],
  [], [], [], [],
  [], [855, -310], [-4088, 11985, 919, 10190], [],
  [-13793, -8942, 3380], [], [], [],
  [], [], [-1182, 2808, 159, 2312], [-5966, 10409, 6293],
  [-10476, -6642, 2677], [1263, -7524, -154, -4808], [], [],
  [], [], [], [],
  [-325, 251], [4478, -21922, 1333, -12765], [3020, -3140], [],
  [], [], [], [],
  [], [], [-960, -573], [-27, 2427],
  [], [], [], [],
  [], [], [], [],
  [1163, 1082, -957]]
private def B11 : List (List Int) := [
  [], [], [-11606, 13818, -5555], [],
  [], [], [1091, 3113], [-10313, -1618, 4849, -12247, 20923, -11579],
  [-16167, -3563, -25462, 8090, -1075], [-16140, -18502], [], [],
  [], [], [], [-24261, -10802, -6804],
  [-3048, 23912, 8405], [9352, -16349, -14885], [], [-17374, -19878],
  [], [], [], [],
  [-9971, -1655, 4893, -11705, 19751, -10780], [-3077, -9772], [-19499, 7088, -2887, -9066, -22713], [],
  [-17504, 6239, -3152, -6738, -20206], [8594, -14373, -13287], [], [],
  [], [], [], [-2784, 21004, 8255],
  [6114, -10321, -9376], [-14373, -5416, -25088, 8436, -862], [], [-13616, 16204, -6803],
  [], [], [], [],
  [-18388, -7840, -5431], [-2684, 19826, 8146], [-9723, -1607, 4218, -12043, 20829, -11640], [-19810, -8099, -5709],
  [-13120, -3878, -22158, 7181, -1073], [-16357, 6119, -2974, -6667, -19572], [], [],
  [], [], [], [],
  [], [-9430, -1563, 6373, -12513, 20694, -10864], [-2240, -7548], [-16749, 7879, -1789, -8617, -18028],
  [], [], [], [],
  [], [], [1341, 2643], [-9728, -1261, 5560, -11531, 19444, -10484],
  [-14338, -2039, -21438, 6953, -1304], [-13180, 15780, -6530], [], [],
  [], [], [], [],
  [], [-9036, -1240, 4670, -10980, 18492, -9885], [-12750, -3875, -20644, 7408, -793], [-14832, 6603, -2423, -6826, -17684],
  []]
private def w11 : List Nat := [45000, 76436, 88215, 77914, 108334, 96538, 104259, 77283, 70550, 0, 40870, 74785, 79553, 73138, 78487, 82355, 87383, 79667, 0, 0, 45000, 97145, 76469, 95214, 81529, 90706, 68157, 0, 0, 0, 45000, 95198, 83448, 78258, 98924, 86957, 0, 0, 0, 0, 45000, 82890, 103646, 82595, 84463, 0, 0, 0, 0, 0, 44265, 73568, 75979, 82669, 0, 0, 0, 0, 0, 0, 44990, 63463, 86086, 0, 0, 0, 0, 0, 0, 0, 44936, 88265, 0, 0, 0, 0, 0, 0, 0, 0, 44826]
private def index11 : shiftIndexOk points E11 I11 14 = true := by decide
private def lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 6 = true := by decide
private def fast11 : SevenPointCertificate.groupRows E11
    (SevenPointCertificate.resZ E11 A11 B11 w11) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11
    (SevenPointCertificate.fast_of_group _ _ fast11)

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2786843, [56644, 67587, 68524, 66136, 78472, 49788, 85611, 81588, 79445, 86371, 59642, 75527, 77217, 62070, 45289, 72319, 63294, 65196, 68375, 52135, 74626, 67874, 55734, 81739, 61024, 77625, 74705, 75776, 78902, 74250, 74653, 69990, 62691, 72140, 88211, 68138, 70568, 74177, 65540, 57250]),
  (2836608, [72559, 93091, 66411, 52043, 54004, 83365, 83225, 75922, 104082, 65330, 28381, 74477, 110506, 44861, 92420, 62952, 32162, 59571, 94132, 118016, 64485, 102629, 70353, 92472, 78407, 35897, 53098, 51071, 47070, 61750, 53244, 76713, 66048, 28500, 87923, 96233, 64415, 75028, 86176, 77586]),
  (2723462, [64467, 81427, 70475, 48166, 59622, 69172, 69430, 93219, 80977, 76794, 34545, 73354, 90306, 58619, 103842, 33534, 35374, 48768, 93067, 131147, 67198, 109230, 60497, 92379, 61865, 44041, 58920, 54785, 75152, 60719, 65198, 73688, 30056, 36330, 59763, 85968, 58243, 59318, 86223, 67584]),
  (2910229, [105963, 68878, 50769, 26098, 41875, 91410, 75968, 77157, 63965, 47631, 88954, 113933, 81292, 70098, 64620, 58400, 103657, 102044, 24570, 62726, 52730, 74693, 89094, 69425, 65586, 81784, 53043, 82081, 82163, 72623, 104569, 98922, 61736, 60851, 95551, 57370, 57540, 65302, 86349, 78809]),
  (2899036, [92934, 72800, 8931, 106044, 90637, 59072, 37483, 113757, 57490, 56401, 80243, 47854, 57923, 95463, 80721, 75217, 55983, 48686, 69199, 77495, 105107, 101565, 86166, 52543, 61877, 98151, 63458, 92315, 42867, 70742, 98765, 98851, 104986, 67900, 74029, 65283, 64708, 81089, 35762, 48539]),
  (2779947, [95101, 69976, 97927, 28024, 81477, 28187, 70880, 88136, 78614, 61548, 74317, 85910, 55206, 76135, 91152, 70726, 54878, 67007, 104387, 30401, 92709, 51909, 87372, 61701, 97544, 41013, 59242, 68334, 90215, 41468, 51020, 96709, 87321, 78662, 24503, 30867, 87829, 71932, 72557, 77051]),
  (2772104, [53981, 44447, 79716, 38323, 46276, 79000, 91813, 54235, 96031, 94444, 102585, 53411, 39020, 48954, 76203, 77828, 73906, 69415, 98178, 91339, 70857, 87317, 82698, 54268, 74049, 92376, 63498, 87044, 44328, 128197, 41040, 43474, 95549, 75958, 73867, 40654, 47876, 44185, 42076, 73688]),
  (2843658, [60969, 101389, 28917, 99042, 56915, 80085, 105648, 47122, 63143, 105833, 83324, 66944, 61679, 77809, 70536, 35681, 107229, 78507, 60356, 69546, 98326, 59632, 80974, 80178, 68009, 27657, 84228, 65464, 51507, 30764, 48629, 54977, 58211, 112123, 74488, 81943, 89036, 76044, 37208, 103586]),
  (2450156, [55709, 56152, 29255, 77217, 42984, 83849, 46193, 92949, 48730, 52652, 89345, 24849, 90403, 71404, 55629, 103970, 53834, 89234, 83612, 39225, 21728, 44984, 68646, 84057, 36983, 57605, 81325, 59852, 89704, 68754, 44075, 48527, 50176, 33102, 48328, 46118, 68112, 64150, 61091, 85644]),
  (2904727, [52716, 58717, 80790, 67986, 107223, 80852, 70477, 45715, 54953, 56634, 81676, 87784, 93385, 77819, 103384, 65917, 82565, 35017, 92377, 38849, 37885, 54448, 105809, 84406, 81614, 124843, 76761, 57710, 51019, 66290, 83562, 59687, 51213, 78056, 58705, 123180, 78255, 73410, 53969, 69069]),
  (2593704, [67291, 29944, 73584, 96075, 73006, 54477, 105227, 42219, 24499, 44527, 49362, 94977, 102959, 92153, 53083, 88504, 66009, 43566, 43335, 111861, 86877, 39484, 71868, 41811, 65851, 52907, 63546, 81957, 59409, 62242, 81801, 38170, 83063, 67461, 52202, 50773, 67161, 36328, 95587, 38548]),
  (2579593, [70032, 37892, 116390, 70073, 59778, 87197, 42831, 73168, 34564, 51408, 84990, 15933, 76532, 40627, 44358, 56188, 86197, 73928, 52427, 48488, 75688, 94073, 35327, 78134, 103204, 36738, 64570, 62948, 50863, 62769, 48832, 96591, 53790, 100445, 75275, 96696, 38235, 67209, 78895, 36310]),
  (2552429, [56519, 58575, 26117, 80745, 43314, 89007, 57692, 97933, 56697, 60210, 80979, 28914, 91092, 77522, 70631, 114985, 70046, 87556, 71641, 42756, 34906, 54488, 45289, 99144, 51998, 71848, 87658, 66201, 91710, 62541, 44139, 39708, 47346, 27797, 28348, 44702, 78858, 50842, 65604, 96371]),
  (2550798, [69893, 53889, 100068, 62018, 66322, 55344, 12376, 59920, 36173, 68351, 69641, 25689, 82413, 35742, 63332, 42851, 84812, 69253, 25393, 42437, 92322, 87775, 27404, 76197, 110527, 58662, 65315, 62092, 43217, 66833, 61748, 58051, 69595, 83555, 71922, 88270, 50850, 87691, 89442, 73413]),
  (2921968, [88899, 81164, 70358, 118553, 67418, 49305, 67516, 30456, 85831, 81906, 63317, 73558, 33353, 87634, 86899, 83152, 48527, 98513, 59929, 87523, 40912, 44759, 52367, 63014, 89710, 74107, 70972, 42405, 98592, 107655, 66198, 98326, 53695, 80832, 73712, 86518, 49260, 108574, 83394, 73155])
]
private def row1 : MatrixRow := [
  (2694955, [62842, 67865, 66696, 51638, 63098, 55780, 57548, 72807, 76320, 73102, 64446, 91451, 75269, 75214, 46748, 70698, 70075, 60387, 76385, 56476, 68920, 77665, 56119, 66240, 50661, 70082, 78907, 61281, 71131, 79097, 66284, 63175, 56255, 77252, 82156, 62109, 63609, 86158, 62684, 60325]),
  (2809405, [109004, 67156, 58711, 39491, 78799, 68258, 89701, 94819, 70293, 64285, 77408, 114043, 60581, 44147, 63546, 55508, 118898, 103703, 17082, 63895, 46480, 57611, 70445, 55327, 51585, 74960, 55919, 75310, 70796, 79159, 95745, 121691, 67555, 35529, 70663, 81207, 48914, 38675, 63982, 88524]),
  (2794043, [55025, 84114, 49596, 65001, 60858, 72933, 53872, 77309, 89655, 82085, 11338, 74028, 94013, 38063, 108549, 56825, 46309, 52745, 83861, 114800, 75444, 99105, 76296, 87004, 63980, 28667, 68322, 68775, 51738, 89427, 73370, 87826, 42688, 47423, 58461, 97472, 85434, 60381, 87936, 73315]),
  (2807936, [30727, 96940, 29864, 73995, 63063, 71791, 121495, 47347, 51515, 94858, 84026, 59587, 40424, 54129, 62912, 48407, 101633, 90781, 68470, 70694, 84842, 71768, 75195, 84602, 70162, 48335, 81762, 66327, 55175, 25744, 56559, 49338, 67060, 92876, 84324, 82312, 108141, 106642, 53689, 80425]),
  (2917727, [47148, 98299, 80720, 104825, 47241, 39039, 65511, 31469, 71846, 69576, 85822, 67129, 53412, 90786, 88306, 73140, 41191, 93892, 48608, 87555, 26262, 41782, 67792, 79922, 89386, 64657, 94213, 56706, 109257, 105552, 67360, 108762, 92859, 84274, 86486, 78672, 57454, 95249, 75643, 49924]),
  (2946803, [84725, 79958, 11126, 90097, 68344, 61211, 39916, 115522, 59608, 44761, 76152, 43905, 56792, 106086, 71519, 78463, 52589, 74398, 81369, 75313, 92995, 111650, 82612, 48182, 75205, 101619, 77536, 86236, 55855, 51936, 113303, 79080, 106159, 77359, 78389, 70487, 49533, 80777, 64259, 71777]),
  (2823631, [84192, 82459, 109906, 39808, 70851, 31434, 72969, 91454, 77696, 66713, 91264, 61841, 66337, 63206, 97546, 57551, 71885, 87093, 117681, 37369, 102009, 50329, 91391, 61509, 77476, 37692, 37070, 77210, 96596, 51890, 66281, 81316, 69923, 62005, 28038, 46418, 81397, 93737, 81439, 50650]),
  (2496418, [52834, 42983, 58046, 83158, 77410, 52297, 108151, 41835, 31050, 24934, 57727, 88784, 98167, 82403, 40799, 60970, 49514, 45752, 40328, 111088, 83106, 38181, 63418, 51849, 57857, 65725, 22818, 83661, 74269, 76027, 84322, 25798, 78756, 85837, 41107, 53235, 73864, 56785, 89516, 42057]),
  (2609097, [85507, 42677, 104003, 70916, 61542, 70586, 45838, 63238, 47879, 63335, 76602, 15494, 74367, 54639, 55157, 74516, 82802, 53880, 27498, 34711, 85289, 93973, 28829, 80630, 107746, 40038, 57071, 72589, 44968, 71591, 57722, 78467, 55033, 82224, 83290, 96590, 65634, 67933, 77489, 56804]),
  (2830353, [66836, 60958, 77532, 79556, 105318, 66453, 66694, 42150, 63461, 57506, 79934, 82620, 93539, 81017, 96566, 62676, 59911, 39803, 97107, 32704, 39856, 56402, 123624, 100398, 75639, 111914, 53810, 60473, 52202, 51373, 79149, 59803, 37792, 90178, 99382, 97700, 58664, 38854, 49456, 81343]),
  (2685688, [65072, 66017, 109849, 111392, 53203, 132824, 36915, 77608, 94891, 83279, 23736, 71730, 26176, 52820, 50554, 62852, 78133, 50676, 75091, 75392, 56414, 39617, 70456, 44567, 47502, 99332, 47279, 73205, 67239, 35520, 72620, 75550, 80673, 60094, 81377, 33685, 90438, 74604, 79533, 57773]),
  (2751829, [62025, 70554, 121884, 90839, 75115, 128734, 47692, 71372, 65342, 82542, 38057, 73741, 36104, 68897, 49056, 71043, 34679, 69891, 67101, 63365, 65098, 56851, 60193, 38271, 38744, 74642, 65390, 92147, 93280, 28950, 83413, 80757, 84112, 48446, 82915, 62270, 82644, 78360, 54343, 92970]),
  (2932564, [50513, 74053, 97947, 59506, 114811, 71434, 74993, 49233, 52884, 62440, 73716, 67782, 102431, 87908, 97216, 90571, 95804, 31209, 90742, 57927, 46979, 70687, 105332, 67339, 91196, 136766, 77580, 39294, 63581, 56371, 90951, 70557, 29246, 69977, 64876, 91963, 80503, 53138, 51129, 71979]),
  (2801615, [92890, 80341, 103754, 39102, 80970, 36002, 74460, 78138, 83399, 66190, 65453, 90546, 51546, 90769, 107809, 74972, 63723, 84590, 88641, 18984, 94109, 63331, 81971, 79780, 88040, 36310, 67705, 62312, 61963, 54410, 64005, 58429, 98629, 63306, 15513, 34716, 97407, 68865, 81182, 57353])
]
private def row2 : MatrixRow := [
  (2791139, [70227, 64677, 69340, 71781, 78149, 47645, 76658, 80372, 84303, 76211, 66368, 60803, 77640, 67991, 50922, 61732, 66693, 55873, 69734, 62551, 86226, 54393, 59395, 75641, 53159, 84549, 78916, 71863, 59037, 69014, 62876, 75217, 63728, 71110, 87843, 74021, 85026, 72791, 77234, 69430]),
  (2850730, [112946, 84963, 58187, 15972, 64167, 90924, 105282, 88725, 54897, 58051, 86372, 96442, 63879, 44989, 79785, 70789, 87916, 98767, 19851, 64703, 53892, 62864, 75498, 76639, 36175, 89139, 35365, 74912, 67375, 83598, 89245, 88380, 66309, 44650, 91053, 72728, 56825, 69154, 93067, 76255]),
  (2701251, [36692, 62538, 76732, 16792, 39622, 67550, 66462, 46449, 75304, 96921, 95095, 61247, 52120, 39996, 64398, 80775, 64643, 60905, 105595, 82143, 60880, 68312, 88408, 59090, 67108, 93219, 83210, 104249, 55242, 122600, 28886, 54010, 122095, 72114, 75514, 63127, 51273, 43198, 40674, 56063]),
  (2765863, [65437, 110729, 29126, 79200, 71269, 89940, 92538, 41304, 51142, 112734, 82670, 70523, 71896, 71358, 70975, 43035, 93001, 84076, 74640, 66836, 87315, 66384, 70846, 41937, 47892, 19512, 75414, 62691, 57879, 40927, 51995, 62897, 55230, 105980, 71567, 72413, 83132, 81596, 29452, 108375]),
  (2950574, [74607, 82943, 80368, 103861, 70336, 36276, 54149, 38326, 66301, 89783, 86591, 65399, 53615, 81230, 84737, 91886, 51179, 84542, 41572, 109770, 42695, 58317, 68706, 108987, 70969, 54102, 87047, 31165, 102542, 97200, 68968, 106724, 96364, 81334, 83701, 64002, 76650, 90163, 68837, 44630]),
  (3014122, [75402, 93586, 27759, 91354, 86162, 70868, 62688, 102051, 67730, 65780, 76622, 45476, 60092, 103187, 71912, 96188, 50943, 59103, 59860, 66862, 93390, 117680, 81026, 64137, 77081, 93737, 85874, 128249, 65213, 50691, 110671, 84278, 98037, 81680, 62588, 55730, 25056, 85247, 62434, 57698]),
  (2715396, [58657, 73887, 119294, 98390, 40650, 131747, 40842, 61238, 69294, 78427, 26742, 98271, 24886, 65101, 36034, 67829, 75458, 49519, 74608, 71871, 66445, 56619, 68702, 82609, 43948, 86065, 63867, 74003, 77559, 28384, 89248, 63323, 83197, 42481, 66141, 51346, 97368, 86857, 57306, 67183]),
  (2521450, [56161, 47094, 58261, 79929, 69140, 49008, 109162, 35883, 36722, 32793, 32939, 86127, 101705, 74184, 36656, 83155, 54933, 63338, 68266, 99777, 64212, 38488, 69109, 39515, 75255, 52536, 54769, 71568, 54404, 64914, 88716, 38093, 101039, 88384, 55811, 44954, 55877, 47393, 100377, 40803]),
  (2454306, [59050, 34054, 17044, 81235, 31654, 78666, 63499, 98975, 61773, 44027, 76542, 20636, 83782, 75823, 58437, 112578, 62863, 85808, 82073, 40904, 22630, 46729, 59215, 83284, 69382, 63302, 90232, 46314, 83295, 61271, 42088, 57053, 40601, 33331, 46930, 36083, 76931, 66873, 66809, 92530]),
  (3004156, [39905, 56823, 86715, 55740, 101544, 81616, 67884, 44812, 65488, 50711, 55670, 63718, 108341, 107213, 111727, 93406, 110386, 35263, 89235, 49298, 44521, 68605, 111043, 71314, 82409, 114284, 57854, 45374, 78441, 63525, 85549, 71968, 55057, 86875, 73070, 119599, 80207, 79005, 56207, 83754]),
  (2541563, [64411, 51738, 71290, 101316, 81891, 49032, 103678, 33955, 34730, 41098, 68722, 93477, 99501, 59871, 58597, 87160, 60067, 52060, 57007, 108129, 75464, 52178, 53722, 20541, 73519, 70072, 52243, 71382, 47451, 51563, 74967, 30426, 78099, 65425, 52129, 43056, 53417, 38783, 107099, 52297]),
  (2709936, [75579, 75807, 90155, 92665, 59082, 118565, 43594, 64295, 74235, 41662, 15005, 77207, 26691, 70090, 58449, 50279, 48773, 85696, 66308, 49682, 82018, 64839, 77822, 48230, 50969, 90811, 57278, 75953, 112877, 56216, 61611, 38337, 94387, 51455, 93624, 75147, 106959, 65930, 53225, 68429]),
  (2889340, [54097, 33376, 83941, 48873, 50279, 81499, 66193, 65783, 96321, 103164, 102930, 63323, 57229, 60064, 83486, 62108, 79011, 83010, 93571, 103684, 84233, 72118, 61589, 61825, 80883, 95487, 71035, 114130, 60884, 136998, 52287, 33961, 85671, 73587, 63062, 62617, 66342, 30791, 29506, 80392])
]
private def row3 : MatrixRow := [
  (2777308, [67782, 66957, 73764, 62674, 79374, 46976, 79314, 75440, 79499, 78467, 61194, 78628, 79615, 71696, 36014, 69632, 73094, 64060, 79510, 65545, 74631, 74394, 64091, 83157, 63531, 74027, 76469, 65623, 69486, 71068, 62394, 68534, 59591, 61379, 88042, 63693, 64945, 82750, 66048, 54220]),
  (2711781, [82314, 66874, 94868, 36346, 73325, 38747, 71984, 75940, 94967, 56460, 89166, 79013, 59641, 80112, 97905, 51710, 55061, 97579, 108968, 34922, 92166, 52301, 79881, 44483, 95397, 54785, 52082, 69394, 78687, 31776, 51132, 84416, 59472, 68821, 13087, 38641, 89872, 77724, 83071, 48691]),
  (2807772, [60175, 41857, 89048, 40330, 28190, 73496, 81198, 60179, 90897, 92802, 90011, 45091, 46532, 54815, 74709, 63603, 75981, 87072, 106944, 102078, 85287, 75261, 80419, 60162, 66324, 106578, 64175, 86575, 45939, 123610, 49759, 43983, 90129, 85170, 71354, 58450, 56445, 33978, 44138, 75028]),
  (2777252, [41847, 106728, 31457, 75323, 63978, 85290, 107986, 46554, 40346, 97207, 81403, 60004, 42967, 65078, 68961, 44496, 103838, 73350, 65329, 72485, 90765, 65124, 79371, 73273, 67648, 36621, 102040, 75857, 59753, 38846, 66068, 49031, 39079, 107003, 71658, 64536, 87852, 91154, 47045, 89901]),
  (2914681, [51970, 81100, 80711, 106333, 69154, 33600, 67666, 48271, 74180, 80082, 85841, 63198, 39678, 98050, 105006, 77761, 57929, 84858, 35529, 99430, 31949, 49001, 53964, 71850, 93584, 67090, 69650, 39970, 113586, 100260, 63932, 100193, 77014, 80868, 95999, 62154, 68275, 102445, 79884, 52666]),
  (2915042, [50050, 72289, 90286, 57989, 101959, 81396, 55618, 37390, 58800, 51775, 87693, 81834, 109008, 71054, 97344, 93635, 76099, 22247, 90661, 44349, 35069, 60833, 112501, 70897, 79342, 129736, 81249, 52074, 66671, 53688, 82666, 62789, 50978, 79762, 71644, 116309, 81537, 69133, 50236, 76452]),
  (2671612, [60767, 71225, 111188, 97946, 59505, 127159, 37161, 60865, 90640, 79758, 27403, 80052, 26762, 63201, 48093, 53643, 76846, 51849, 64817, 72858, 56411, 47786, 61988, 58676, 60002, 92892, 57016, 84775, 74039, 23086, 65844, 76143, 88982, 48431, 75171, 41220, 90816, 77002, 67466, 62128]),
  (2422594, [78757, 32860, 103641, 63618, 63747, 62825, 28536, 78165, 28974, 60944, 81083, 14881, 65376, 39114, 52010, 46810, 74813, 61843, 24693, 42285, 82368, 96240, 45240, 61085, 92381, 49758, 62152, 46030, 39259, 61015, 45977, 74524, 60157, 84819, 72296, 96054, 43267, 69969, 78146, 56882]),
  (2541097, [84879, 49657, 26388, 94954, 49694, 78136, 61898, 69387, 60084, 57548, 80798, 12549, 105254, 76111, 67775, 103317, 71814, 85261, 89744, 39808, 29491, 48811, 36349, 93487, 50308, 65439, 71629, 65780, 77125, 71046, 54975, 52655, 39249, 17747, 48474, 43552, 87567, 63562, 59137, 99658]),
  (2549378, [87103, 60977, 102253, 56056, 54834, 75100, 42856, 63826, 29846, 38645, 52939, 32952, 59167, 57136, 55432, 74092, 73285, 71462, 39629, 37504, 82846, 102431, 27156, 69108, 106800, 39344, 70105, 70090, 55326, 72697, 52705, 76768, 51036, 98671, 90440, 104444, 63248, 44828, 61155, 45086]),
  (2513902, [46216, 44309, 68917, 76855, 88278, 51441, 101402, 55472, 37798, 40265, 53335, 109314, 85419, 97213, 44505, 86008, 43730, 55405, 40481, 100799, 57404, 44781, 54219, 56718, 58857, 52407, 30905, 85676, 50848, 65131, 75353, 35877, 90815, 90206, 27353, 61640, 52990, 49159, 74182, 72219]),
  (2772755, [65662, 103894, 25867, 70102, 74985, 71379, 98739, 58000, 45987, 99627, 96908, 61785, 36312, 65830, 66605, 41455, 107146, 55561, 84386, 79908, 59390, 71456, 71604, 62355, 62707, 27376, 84468, 64038, 67728, 26139, 61480, 33615, 70072, 103816, 93384, 74494, 89229, 68487, 83762, 87017])
]
private def row4 : MatrixRow := [
  (2903628, [72398, 75785, 80850, 62602, 81796, 74683, 60401, 70694, 79844, 70682, 82477, 76536, 82207, 88885, 37815, 78128, 76332, 71276, 79707, 69426, 78054, 82990, 64232, 74277, 65583, 58032, 73396, 70312, 70837, 80959, 74317, 58349, 63776, 62110, 81748, 67278, 75811, 82098, 78636, 68309]),
  (2858351, [105707, 97444, 55748, 39566, 74436, 76884, 76883, 78756, 86837, 47303, 95798, 91797, 78892, 22488, 70688, 77092, 102720, 119721, 11768, 72113, 60324, 47382, 77802, 61923, 48419, 82792, 56249, 77135, 60268, 63006, 86081, 91919, 76208, 43075, 83775, 83718, 64410, 42330, 88198, 80696]),
  (2764190, [62271, 77215, 52268, 50477, 56794, 103694, 76554, 92379, 80374, 81305, 20428, 77566, 94409, 52360, 110367, 44729, 36914, 57070, 94462, 116359, 69242, 86914, 65931, 83645, 80362, 29432, 62241, 44139, 54561, 86282, 74057, 78491, 46557, 35095, 69197, 87032, 55491, 76325, 87161, 54040]),
  (2709738, [58273, 73795, 49490, 45761, 73049, 97148, 65270, 80443, 92763, 75663, 39922, 66622, 72986, 48662, 93397, 54971, 9198, 45772, 66880, 103839, 83693, 79433, 96044, 97506, 97757, 37816, 54442, 39160, 57850, 91132, 85473, 75245, 24831, 43061, 69176, 72715, 75166, 56043, 75714, 83577]),
  (2770047, [44261, 103528, 37013, 81479, 65669, 74082, 102875, 52809, 38994, 87274, 73265, 60898, 66480, 70463, 72098, 24443, 110224, 82182, 53932, 69685, 97975, 62851, 77553, 67762, 84310, 32611, 95663, 70671, 53918, 37587, 48716, 37577, 59300, 92251, 78789, 74479, 83007, 99671, 39951, 103751]),
  (2887053, [88467, 88533, 80930, 110536, 70648, 45371, 58905, 21600, 74232, 80167, 94886, 78608, 35578, 76859, 88345, 80817, 44028, 70513, 55045, 92178, 40306, 50372, 43772, 60203, 82721, 58789, 90428, 49146, 107265, 109118, 88234, 96199, 73682, 72989, 53431, 82146, 44943, 101119, 65509, 80435]),
  (2705049, [100452, 77732, 90052, 34861, 66638, 38023, 70208, 67679, 104347, 29706, 56965, 66905, 49109, 92927, 104848, 53772, 61487, 83572, 98532, 30808, 93415, 53449, 71950, 56567, 77280, 38071, 64533, 90483, 87404, 42709, 47657, 65233, 74666, 81405, 37188, 64778, 97830, 67958, 65834, 48016]),
  (2842649, [51693, 48016, 97068, 46520, 53266, 70408, 77681, 73539, 80353, 99633, 87221, 70812, 55285, 56103, 81154, 81391, 61514, 90148, 86005, 92205, 69270, 73057, 50032, 92747, 57943, 103946, 37347, 97852, 40975, 123962, 47832, 35782, 91983, 114144, 66468, 49808, 66365, 34901, 33469, 94751]),
  (2515287, [77277, 32288, 105955, 69924, 66859, 70303, 42376, 72227, 31029, 63842, 63830, 28998, 68081, 40388, 45136, 48780, 85086, 62710, 39148, 37279, 67109, 98159, 44264, 80383, 95398, 42406, 78023, 71710, 48918, 66003, 56871, 84877, 60923, 91951, 58044, 102950, 31747, 62997, 74335, 46703]),
  (2482964, [66140, 37904, 15552, 90573, 34491, 79944, 56311, 78038, 58581, 65737, 72423, 29370, 94288, 83386, 65524, 113582, 71927, 85810, 79451, 35771, 20759, 49300, 47928, 94960, 49767, 65838, 90869, 60093, 84920, 66965, 46837, 56056, 43225, 32033, 39071, 33427, 78707, 50352, 70893, 86161]),
  (2973532, [50835, 59406, 96645, 57068, 100281, 54721, 68062, 67992, 56508, 70745, 55413, 52906, 106704, 96723, 102797, 85117, 102825, 41668, 95889, 60272, 34650, 62058, 100754, 72863, 79256, 120780, 64180, 46415, 73027, 52781, 100591, 68249, 49050, 85518, 80661, 118263, 73002, 55163, 59600, 94094])
]
private def row5 : MatrixRow := [
  (2875369, [53347, 71263, 76330, 83847, 76312, 65447, 80397, 88728, 86572, 67715, 69414, 83427, 82411, 78410, 49498, 71818, 73043, 68650, 71926, 50899, 86421, 74295, 61197, 64571, 64241, 73215, 71034, 66491, 66751, 89263, 64537, 74098, 57703, 68993, 82596, 67342, 69420, 75586, 76546, 71615]),
  (2750086, [90100, 83426, 57438, 27187, 83714, 76527, 64894, 71100, 83304, 38349, 99377, 83419, 76274, 50474, 64511, 42096, 107615, 101058, 14011, 78658, 57221, 48274, 82233, 74733, 39844, 81440, 51245, 73787, 57155, 74282, 103660, 100149, 64919, 42395, 78848, 50254, 64064, 55087, 69801, 87163]),
  (2712821, [60899, 81194, 60379, 43747, 67761, 90543, 83335, 89170, 95275, 60940, 32652, 63264, 89089, 38171, 95498, 55813, 16687, 41006, 66010, 110801, 64479, 94593, 89073, 91463, 88507, 32363, 73827, 61703, 62199, 73530, 59978, 63481, 36527, 36013, 81225, 77451, 69117, 75667, 76992, 62399]),
  (2895896, [73585, 30217, 93304, 45628, 55225, 76840, 94060, 62015, 71856, 106931, 87878, 63454, 54587, 59603, 75426, 64547, 81901, 90306, 102795, 99346, 66380, 79573, 70366, 60372, 84229, 102505, 67974, 116037, 49887, 124440, 37040, 48018, 91942, 64480, 70876, 58515, 61669, 46398, 33158, 72533]),
  (2770180, [54897, 93183, 36579, 77023, 68520, 81830, 107946, 43649, 46369, 108837, 98334, 74829, 52922, 65811, 82798, 51484, 87734, 74930, 62435, 75922, 100646, 74315, 64384, 53512, 59207, 38385, 96923, 47930, 50146, 23455, 56716, 56554, 48632, 95392, 88458, 63148, 94459, 73268, 50310, 88308]),
  (2942410, [81180, 83721, 34218, 86012, 80377, 62385, 49994, 109902, 75921, 74806, 69452, 51982, 54186, 100552, 93977, 102836, 46775, 64165, 48164, 77521, 86352, 110190, 65551, 79319, 51744, 96436, 67478, 113788, 42051, 45381, 100693, 64383, 99020, 93894, 55025, 65948, 40046, 91467, 63057, 62461]),
  (2724116, [90394, 76172, 86831, 29775, 62147, 25465, 60080, 96565, 83656, 65304, 77382, 94220, 60445, 73012, 97280, 58243, 67724, 59537, 91930, 33697, 93828, 39046, 67693, 64520, 125173, 52099, 51740, 74054, 83034, 48363, 57785, 61128, 83035, 61448, 27790, 38957, 91955, 90667, 61369, 60573]),
  (2674721, [62480, 31852, 59435, 82327, 79915, 65740, 106034, 39187, 33343, 39089, 50886, 86950, 103682, 63836, 46881, 85041, 57729, 54961, 65332, 109350, 86007, 43712, 56212, 47776, 58273, 53056, 59559, 80365, 75543, 66908, 97275, 38285, 95784, 96612, 40984, 59573, 72385, 53350, 113050, 55962]),
  (2434099, [66925, 39374, 100014, 59788, 73956, 72111, 28794, 72215, 32635, 59844, 60172, 27574, 61628, 43814, 46094, 53476, 77739, 84097, 39891, 41129, 79770, 91625, 33365, 68562, 99744, 42948, 63729, 49840, 40119, 57816, 57208, 78989, 57112, 93563, 67338, 94017, 31138, 68119, 72473, 45354]),
  (2677497, [56862, 78282, 108020, 102762, 23818, 114737, 33972, 66696, 80931, 96728, 42408, 85277, 31403, 49914, 32741, 71297, 80112, 40536, 81821, 67248, 68824, 47492, 78933, 67053, 61403, 79034, 56248, 74545, 84280, 32104, 106154, 66168, 79663, 41588, 69267, 57963, 69659, 64874, 64806, 61874])
]
private def row6 : MatrixRow := [
  (2841750, [67126, 72419, 78301, 71464, 89058, 58680, 73409, 87155, 87517, 74723, 69936, 76991, 72610, 74002, 48333, 73491, 73169, 71926, 68832, 63457, 83018, 74013, 61513, 62992, 56782, 73513, 88406, 56873, 67824, 78343, 61439, 54198, 57680, 65086, 81749, 74124, 72876, 72166, 84732, 61824]),
  (2814668, [91915, 78341, 50749, 17187, 62998, 83164, 67801, 64104, 67836, 60341, 83985, 105273, 68374, 62805, 68426, 65131, 112934, 99679, 13272, 61934, 49416, 56462, 81065, 70899, 52473, 74998, 54253, 92685, 59867, 86446, 101224, 98313, 61893, 40998, 86202, 64090, 68647, 56078, 98949, 73461]),
  (2737088, [81523, 79429, 98129, 38300, 75748, 22395, 64488, 88035, 66503, 66801, 78281, 92609, 60931, 68258, 97086, 63306, 67759, 80461, 109279, 37732, 87767, 60001, 82405, 41946, 96560, 48484, 59315, 58030, 78475, 47763, 66364, 93952, 72237, 71361, 17491, 27338, 98709, 72951, 64666, 54220]),
  (2826320, [55265, 54014, 83885, 37115, 37679, 78075, 77684, 56653, 98139, 91289, 78502, 53401, 51818, 66480, 83932, 80612, 75675, 87837, 85334, 100599, 72725, 89574, 66158, 62912, 70235, 98619, 60352, 104685, 60477, 120063, 37099, 35730, 87406, 90638, 70711, 67538, 68782, 35080, 34315, 59233]),
  (2959880, [74392, 102845, 71466, 102341, 71515, 40859, 56994, 32060, 72253, 77924, 87162, 64220, 71620, 76298, 80249, 64319, 41937, 90462, 44627, 94562, 45792, 42434, 54863, 74037, 115648, 83979, 75188, 56166, 121261, 102261, 58816, 82453, 90335, 72904, 88327, 71727, 62441, 107600, 77695, 57848]),
  (2935616, [80353, 63982, 21829, 86927, 94089, 70513, 42853, 96834, 68676, 59523, 91990, 60450, 44101, 103686, 75825, 81130, 36712, 68824, 78161, 74399, 102761, 109487, 69378, 58800, 64696, 81224, 66110, 100392, 53327, 49423, 107312, 81008, 101107, 60834, 71635, 91525, 51257, 99856, 42750, 71877]),
  (2747854, [65487, 68831, 125845, 110623, 47596, 118079, 59631, 80662, 69522, 82325, 25584, 69290, 30654, 68891, 53946, 49798, 67125, 55925, 59177, 60182, 65565, 53092, 81199, 53201, 53001, 89546, 54437, 83953, 75999, 41941, 67690, 68975, 97079, 35508, 79173, 59793, 97379, 76422, 64284, 80444]),
  (2536552, [70772, 43650, 60677, 91330, 87510, 50112, 108343, 37741, 28864, 48399, 61763, 86099, 97799, 62103, 49638, 72252, 43510, 39360, 66664, 90818, 82094, 40496, 46882, 50456, 49930, 46962, 31051, 91916, 67877, 67123, 96565, 30902, 84233, 85106, 56074, 51390, 68200, 46560, 97283, 48048]),
  (2389443, [55105, 42336, 60533, 71241, 77861, 44975, 104205, 36121, 41254, 33684, 46884, 89858, 81725, 104589, 27013, 76049, 37749, 41695, 47227, 101962, 76156, 31126, 64214, 47002, 52244, 54446, 37960, 77649, 55987, 61425, 69260, 52567, 78905, 76713, 38338, 62084, 56966, 39437, 80738, 54160])
]
private def row7 : MatrixRow := [
  (2821778, [55897, 79263, 74474, 67742, 84931, 62338, 64745, 83147, 82758, 63911, 77676, 91916, 74933, 76998, 43531, 72270, 70355, 63614, 71202, 59816, 82850, 76989, 62489, 67226, 63646, 71855, 75638, 55475, 69185, 86441, 52589, 60506, 70765, 67404, 78128, 68268, 65784, 72795, 72499, 79729]),
  (2866447, [108045, 84015, 16720, 97363, 81035, 68084, 57341, 101642, 63527, 55821, 66497, 54448, 56160, 88712, 81428, 78060, 53848, 58600, 75256, 58277, 96642, 113409, 76212, 50803, 58789, 96015, 60945, 82727, 54278, 67429, 101436, 74126, 102353, 68906, 83499, 69673, 59027, 78421, 37205, 29673]),
  (2791760, [88106, 64521, 92235, 38308, 71077, 40361, 68884, 89435, 90471, 59859, 87324, 88669, 62387, 76221, 108730, 63576, 54753, 89364, 97898, 33338, 90491, 57524, 70805, 62176, 90867, 45907, 55306, 74544, 97308, 30715, 54263, 76543, 79753, 78978, 12815, 49422, 88194, 67652, 84858, 58122]),
  (2781618, [60594, 102626, 47253, 72559, 64070, 92065, 104720, 55618, 45354, 111319, 84024, 75731, 58625, 79262, 61130, 52577, 83531, 81276, 61948, 77294, 84786, 59021, 63986, 50815, 64631, 27050, 85210, 67420, 50075, 28885, 62697, 59563, 45100, 98481, 75202, 86238, 90582, 95537, 20773, 93990]),
  (2824381, [82444, 74871, 84522, 117073, 77691, 22114, 59614, 25856, 73950, 85413, 94236, 68772, 45402, 70356, 95693, 68042, 52639, 80850, 51016, 99251, 37871, 54071, 64223, 65161, 60031, 58303, 98107, 34076, 100354, 85019, 73564, 80786, 85120, 64421, 87826, 64317, 47562, 97057, 80922, 55785]),
  (3039305, [59782, 52223, 85613, 66967, 108916, 95654, 60515, 41831, 69701, 62166, 75575, 79061, 113984, 84600, 102747, 91196, 93561, 56271, 98836, 53909, 37920, 68088, 109439, 80418, 83207, 111043, 70144, 55112, 71598, 52654, 78663, 64009, 55757, 86461, 71723, 118610, 74278, 70196, 62487, 64390]),
  (2659497, [66680, 82130, 107954, 100841, 50253, 118552, 32380, 47843, 82459, 62053, 13614, 78417, 15827, 58309, 45990, 74923, 78542, 53482, 72984, 75076, 82908, 57455, 73808, 62276, 43945, 95570, 67028, 74534, 85390, 36164, 68604, 72360, 72922, 41239, 64973, 49304, 95580, 56203, 68282, 72643]),
  (2506749, [77630, 29584, 105172, 63676, 35896, 71283, 42350, 63863, 39133, 32909, 64149, 36037, 70798, 39194, 65002, 60861, 68704, 64577, 37897, 35728, 77095, 113710, 39675, 59811, 88652, 55922, 65267, 40032, 43513, 62083, 56288, 84712, 56520, 121033, 84179, 82075, 51273, 68976, 75203, 76287])
]
private def row8 : MatrixRow := [
  (2836095, [74043, 67252, 70791, 77371, 89618, 75153, 60817, 66896, 90979, 72448, 69712, 73669, 70707, 83104, 45978, 71195, 66725, 70391, 70085, 64057, 87343, 70542, 71748, 57552, 68366, 66890, 84238, 52693, 64078, 84578, 53091, 65173, 70537, 67662, 64512, 74071, 67310, 67787, 89131, 77802]),
  (2820745, [95904, 91600, 57943, 20891, 72411, 75114, 63432, 86904, 82720, 48451, 79508, 100488, 51139, 57768, 68299, 78574, 113819, 102421, 15830, 72256, 48264, 46865, 79307, 66121, 54035, 67730, 70489, 89440, 60018, 79419, 103878, 93206, 48951, 58349, 87228, 70404, 57871, 33172, 93865, 76661]),
  (2737631, [49872, 82042, 51691, 53547, 79244, 86384, 77716, 83915, 85498, 80150, 20092, 71043, 94641, 44653, 102032, 37824, 36705, 55616, 81403, 115829, 74923, 99266, 52178, 106381, 62438, 48495, 54816, 46313, 69749, 78585, 58738, 98268, 58979, 44112, 61731, 88790, 66381, 37766, 70890, 68935]),
  (2820210, [97615, 72710, 46955, 16322, 69704, 80037, 61427, 68689, 86115, 60462, 94274, 97797, 53006, 75725, 76452, 49803, 111410, 84289, 21779, 75089, 34270, 69631, 72831, 73542, 61625, 66812, 70498, 89202, 62076, 55270, 97201, 80574, 66617, 52592, 92478, 65623, 73010, 32695, 110898, 93105]),
  (2842694, [66539, 58537, 63691, 100792, 50859, 21536, 77787, 47710, 90704, 79301, 74147, 67592, 23312, 70568, 96260, 79917, 58574, 63898, 51519, 81508, 37997, 47338, 49551, 81290, 89169, 67209, 82207, 30268, 126783, 96839, 84769, 85843, 80039, 85093, 92026, 83111, 49880, 98731, 74491, 75309]),
  (2960666, [80400, 81330, 14467, 85155, 77031, 54932, 54170, 102379, 78152, 59846, 58351, 27501, 54646, 103529, 76933, 92679, 48004, 57333, 81262, 71764, 97977, 104997, 70220, 59513, 74676, 87999, 59979, 96111, 38010, 67147, 132324, 86649, 105325, 85830, 75930, 73516, 67580, 93469, 53743, 69807]),
  (2527561, [67911, 57861, 19028, 87139, 32014, 67753, 63984, 77272, 51349, 58442, 76803, 16319, 109184, 75852, 61894, 112093, 63516, 87252, 90050, 41425, 31905, 53129, 54254, 86614, 42634, 73372, 89337, 73479, 75884, 58677, 33673, 64359, 51374, 14232, 57941, 31934, 74781, 63402, 74912, 104527])
]
private def row9 : MatrixRow := [
  (2866054, [61630, 60003, 74680, 69346, 86143, 73430, 77019, 80993, 86998, 77618, 68449, 79400, 84420, 77457, 42507, 62641, 71328, 73220, 78718, 57081, 78258, 75508, 56705, 68390, 52548, 67915, 85256, 61243, 81651, 84573, 66282, 73171, 67325, 71079, 75754, 72217, 65450, 74165, 77287, 68196]),
  (2732158, [58300, 95827, 40304, 52518, 61578, 99687, 66713, 69946, 79025, 67817, 36703, 84025, 86611, 39079, 98826, 54979, 33663, 29810, 90045, 105279, 76215, 108373, 58297, 92948, 82866, 39198, 48934, 55032, 66488, 80888, 55893, 79275, 47209, 35383, 64307, 84962, 63276, 71572, 93645, 76662]),
  (2787401, [47142, 93266, 58442, 58746, 56619, 74828, 50216, 77551, 69416, 80604, 18894, 86543, 92736, 35142, 103619, 69857, 35792, 60079, 91032, 112514, 86402, 94732, 76326, 96874, 66270, 30265, 64207, 65030, 53550, 84220, 66390, 87780, 32632, 37883, 73350, 83387, 77306, 73443, 91796, 72520]),
  (2820980, [76762, 97776, 30349, 81161, 65585, 76793, 91787, 51786, 47580, 120866, 64345, 67285, 81715, 72599, 61839, 30203, 99756, 91578, 69126, 85191, 78412, 62276, 87604, 60682, 69631, 36935, 84190, 60525, 59421, 27221, 55869, 61200, 55358, 117522, 80928, 62670, 87424, 75484, 35062, 98484]),
  (2908153, [96116, 83661, 94800, 131173, 70418, 19181, 59863, 53769, 87710, 70131, 88401, 73724, 36687, 51608, 93878, 76320, 66187, 69872, 68697, 95641, 17335, 60982, 62987, 67947, 65572, 48326, 84999, 47585, 101679, 100408, 76475, 70529, 73621, 82060, 78806, 79346, 53613, 94207, 72429, 81410]),
  (2531101, [78896, 45694, 111321, 76267, 61769, 70645, 31670, 67469, 43945, 47191, 85426, 0, 68233, 39399, 49728, 55025, 75103, 65445, 53708, 42414, 88716, 83837, 51959, 67189, 84279, 41504, 52051, 53693, 38558, 71290, 61836, 95031, 48515, 101047, 82735, 86853, 58898, 62610, 77183, 53969])
]
private def row10 : MatrixRow := [
  (2842886, [60129, 72434, 74571, 77671, 89511, 68718, 56864, 75169, 82108, 71611, 72211, 85511, 74590, 86382, 47832, 61848, 84037, 74126, 77214, 59071, 71941, 83264, 68522, 71083, 61670, 59437, 88973, 62480, 66632, 88335, 69208, 59600, 66616, 60976, 64004, 68604, 65216, 72828, 76343, 65546]),
  (2840706, [118703, 77701, 59431, 17606, 70221, 84867, 82502, 69158, 73052, 42249, 90313, 106289, 56860, 42023, 68325, 74080, 99167, 90758, 26184, 57515, 48271, 59291, 73699, 71134, 52252, 71454, 72748, 81342, 57657, 86713, 109539, 112278, 66765, 54824, 82993, 52678, 60589, 50925, 85614, 82936]),
  (2725296, [90273, 75260, 96643, 34142, 65567, 18173, 65199, 87867, 90953, 58917, 77446, 69664, 66256, 69246, 93383, 57346, 63644, 75682, 108260, 46954, 100967, 63237, 90477, 57986, 72859, 45766, 54685, 67988, 119385, 29193, 55697, 72622, 72916, 75395, 24251, 49687, 68219, 66398, 70621, 56072]),
  (2823043, [46023, 39831, 89304, 23466, 34951, 72221, 77686, 57407, 69887, 111367, 101387, 48856, 48000, 59530, 64798, 65521, 72982, 87084, 108312, 104763, 62554, 78908, 79200, 56590, 68047, 100341, 74832, 116286, 65250, 123340, 43672, 48965, 91501, 68229, 78785, 65005, 63191, 42492, 49179, 63300]),
  (2732932, [57301, 72278, 103499, 90644, 57081, 118928, 41049, 61743, 69927, 78852, 24951, 78478, 27147, 39945, 37641, 58494, 72389, 67181, 65755, 63760, 75156, 63852, 56342, 65185, 51851, 110048, 49441, 71622, 103236, 37092, 93917, 50418, 93538, 44089, 71169, 65639, 119545, 81103, 65167, 77479])
]
private def row11 : MatrixRow := [
  (2826053, [56521, 74248, 69872, 75321, 80241, 77794, 75176, 87266, 83131, 72436, 68058, 73386, 69463, 77703, 51284, 64814, 62557, 64720, 68483, 51909, 80300, 70944, 72389, 64206, 74028, 65763, 92559, 54876, 81864, 89455, 68931, 63535, 69629, 68827, 65819, 68763, 59126, 51980, 79729, 78947]),
  (2917224, [74838, 90113, 8045, 107747, 76811, 52572, 53126, 99235, 70801, 53893, 74600, 49646, 61591, 104467, 77653, 82515, 48931, 62484, 63844, 67889, 96406, 123616, 88339, 66787, 68052, 97634, 62032, 102369, 38454, 61935, 101691, 91724, 104120, 74060, 66561, 62426, 55742, 82006, 47736, 44733]),
  (2731461, [100598, 71807, 84423, 43511, 57430, 27555, 71119, 86982, 98536, 73289, 83659, 86056, 70520, 74592, 75363, 66929, 47907, 95331, 93630, 40439, 76888, 74346, 99288, 49510, 102060, 53064, 44368, 65801, 88497, 22724, 40972, 79166, 69815, 73751, 8279, 50275, 89653, 69797, 77130, 46401]),
  (2822304, [49812, 74641, 81937, 46339, 97113, 69444, 54872, 47205, 47485, 59172, 71566, 77822, 108865, 59755, 98593, 87640, 78434, 28848, 91755, 44033, 31654, 50181, 120914, 63514, 52900, 121652, 98914, 63914, 63266, 58730, 61443, 66289, 72166, 82085, 61941, 130930, 68411, 65508, 52707, 59854])
]
private def row12 : MatrixRow := [
  (2791920, [73017, 74084, 72643, 66224, 81277, 58602, 56242, 81159, 73916, 63704, 70962, 85665, 66086, 84764, 35793, 61022, 76048, 69122, 80956, 70534, 67441, 74059, 60541, 68407, 61234, 77772, 75428, 59659, 64828, 85272, 63093, 57093, 55808, 71819, 73609, 66163, 74100, 83923, 78307, 71544]),
  (2744310, [95462, 72933, 59060, 17341, 69219, 77820, 79217, 80740, 78032, 33057, 95208, 101025, 60317, 29447, 77982, 61039, 113354, 93724, 16959, 66803, 68332, 34588, 76793, 87868, 28776, 78428, 68195, 63957, 44775, 75081, 102355, 106700, 83114, 39248, 85217, 60846, 63403, 68095, 66869, 62931]),
  (2795165, [59018, 65144, 61099, 111336, 74703, 30802, 56554, 14271, 79346, 87746, 83590, 75521, 39561, 76441, 94417, 63111, 40219, 86726, 41045, 76248, 35114, 41960, 58010, 81508, 86043, 61652, 86535, 43851, 107364, 112982, 77627, 105934, 73840, 72737, 80791, 64185, 73441, 94937, 70561, 49195])
]
private def row13 : MatrixRow := [
  (2823667, [64989, 72322, 69230, 77679, 67012, 60369, 83636, 83754, 79383, 74478, 67092, 79025, 82316, 79540, 56071, 61138, 69198, 53492, 59803, 58069, 79889, 75306, 62375, 61992, 61409, 78674, 86480, 76566, 78370, 69214, 47994, 85542, 67386, 68987, 85599, 70645, 55144, 64185, 78327, 70987]),
  (2796784, [48422, 94123, 35799, 72309, 64689, 93502, 126264, 59736, 44553, 84437, 82678, 67706, 39013, 60088, 74162, 56265, 104233, 75104, 64288, 77257, 79981, 67668, 88261, 68716, 94453, 36824, 95286, 53073, 57888, 35874, 43736, 38609, 53759, 103734, 88473, 61033, 84782, 92514, 32836, 94656])
]
private def row14 : MatrixRow := [
  (2851171, [62424, 74856, 76335, 72148, 79505, 65639, 81182, 87215, 79734, 74227, 66255, 82132, 86316, 66335, 53144, 74517, 77158, 68943, 71518, 62550, 62744, 78379, 53980, 89186, 59584, 70160, 65038, 79223, 77123, 74294, 61959, 67141, 64556, 83218, 79414, 61618, 61988, 83091, 68778, 47564])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private def certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private def cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private def packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 69122 (40 * (69122 * 69122))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 69122 (40 * (69122 * 69122)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private def packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 69122 (40 * (69122 * 69122))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 69122 (40 * (69122 * 69122)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private def packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 69122 (40 * (69122 * 69122))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 69122 (40 * (69122 * 69122)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x011efdd : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x011efdd : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 : ℝ)
    (hX : ∀ k, 0 ≤ X k) (hV : V = V2 + V3 + V4 + V5 + V6 + V7 + V8 + V9 + V10 + V11)
    (h2 : V2 ≤ 20000 * (2 * A 2 ^ 2 + X 2) + 5000 * B 2)
    (h3 : V3 ≤ 20000 * (2 * A 3 ^ 2 + X 3) + 5000 * B 3)
    (h4 : V4 ≤ 20000 * (2 * A 4 ^ 2 + X 4) + 5000 * B 4)
    (h5 : V5 ≤ 20000 * (2 * A 5 ^ 2 + X 5) + 5000 * B 5)
    (h6 : V6 ≤ 20000 * (2 * A 6 ^ 2 + X 6) + 5000 * B 6)
    (h7 : V7 ≤ 20000 * (2 * A 7 ^ 2 + X 7) + 5000 * B 7)
    (h8 : V8 ≤ 20000 * (2 * A 8 ^ 2 + X 8) + 5000 * B 8)
    (h9 : V9 ≤ 20000 * (2 * A 9 ^ 2 + X 9) + 5000 * B 9)
    (h10 : V10 ≤ 20000 * (2 * A 10 ^ 2 + X 10) + 5000 * B 10)
    (h11 : V11 ≤ 20000 * (2 * A 11 ^ 2 + X 11) + 5000 * B 11) :
    ∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * B k + (getDNat wK k : ℝ) * A k ^ 2) + V ≤
      ∑ k ∈ Finset.range 12, 20000 * (B k + 2 * A k ^ 2 + X k) := by
  have b0 : getDNat bK 0 = 20000 := by decide
  have c0 : getDNat wK 0 = 40000 := by decide
  have b1 : getDNat bK 1 = 20000 := by decide
  have c1 : getDNat wK 1 = 40000 := by decide
  have b2 : getDNat bK 2 = 15000 := by decide
  have c2 : getDNat wK 2 = 0 := by decide
  have b3 : getDNat bK 3 = 15000 := by decide
  have c3 : getDNat wK 3 = 0 := by decide
  have b4 : getDNat bK 4 = 15000 := by decide
  have c4 : getDNat wK 4 = 0 := by decide
  have b5 : getDNat bK 5 = 15000 := by decide
  have c5 : getDNat wK 5 = 0 := by decide
  have b6 : getDNat bK 6 = 15000 := by decide
  have c6 : getDNat wK 6 = 0 := by decide
  have b7 : getDNat bK 7 = 15000 := by decide
  have c7 : getDNat wK 7 = 0 := by decide
  have b8 : getDNat bK 8 = 15000 := by decide
  have c8 : getDNat wK 8 = 0 := by decide
  have b9 : getDNat bK 9 = 15000 := by decide
  have c9 : getDNat wK 9 = 0 := by decide
  have b10 : getDNat bK 10 = 15000 := by decide
  have c10 : getDNat wK 10 = 0 := by decide
  have b11 : getDNat bK 11 = 15000 := by decide
  have c11 : getDNat wK 11 = 0 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, b0, c0, b1, c1, b2, c2, b3, c3, b4, c4, b5, c5, b6, c6, b7, c7, b8, c8, b9, c9, b10, c10, b11, c11]
  push_cast
  linarith [hX 0, hX 1]

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x011efdd : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x011efdd : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x011efdd : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x011efdd : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 69122 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with ((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he
    · exact shiftHits_mem points E2 I2 5 w2 index2 e he
    · exact shiftHits_mem points E3 I3 6 w3 index3 e he
    · exact shiftHits_mem points E4 I4 7 w4 index4 e he
    · exact shiftHits_mem points E5 I5 8 w5 index5 e he
    · exact shiftHits_mem points E6 I6 9 w6 index6 e he
    · exact shiftHits_mem points E7 I7 10 w7 index7 e he
    · exact shiftHits_mem points E8 I8 11 w8 index8 e he
    · exact shiftHits_mem points E9 I9 12 w9 index9 e he
    · exact shiftHits_mem points E10 I10 13 w10 index10 e he
    · exact shiftHits_mem points E11 I11 14 w11 index11 e he
  have s2 := shiftHits_le points E2 I2 5 A2 B2 w2 _ hvalid (by decide) index2 lengths2 dominant2 ψ hsupport
  have s3 := shiftHits_le points E3 I3 6 A3 B3 w3 _ hvalid (by decide) index3 lengths3 dominant3 ψ hsupport
  have s4 := shiftHits_le points E4 I4 7 A4 B4 w4 _ hvalid (by decide) index4 lengths4 dominant4 ψ hsupport
  have s5 := shiftHits_le points E5 I5 8 A5 B5 w5 _ hvalid (by decide) index5 lengths5 dominant5 ψ hsupport
  have s6 := shiftHits_le points E6 I6 9 A6 B6 w6 _ hvalid (by decide) index6 lengths6 dominant6 ψ hsupport
  have s7 := shiftHits_le points E7 I7 10 A7 B7 w7 _ hvalid (by decide) index7 lengths7 dominant7 ψ hsupport
  have s8 := shiftHits_le points E8 I8 11 A8 B8 w8 _ hvalid (by decide) index8 lengths8 dominant8 ψ hsupport
  have s9 := shiftHits_le points E9 I9 12 A9 B9 w9 _ hvalid (by decide) index9 lengths9 dominant9 ψ hsupport
  have s10 := shiftHits_le points E10 I10 13 A10 B10 w10 _ hvalid (by decide) index10 lengths10 dominant10 ψ hsupport
  have s11 := shiftHits_le points E11 I11 14 A11 B11 w11 _ hvalid (by decide) index11 lengths11 dominant11 ψ hsupport
  refine combine (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _ _ _ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask11EFDD

namespace Mask13ADFE

private def points : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 1. -/
private def E0 : List Nat := [1, 2, 3, 5, 6, 7, 10, 15, 16]
private def I0 : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (6, 7), (8, 9), (11, 12), (12, 13)]
private def A0 : List (List Int) := [
  [], [], [-138, -196], [64, -355],
  [61, -182, 129], [7644, -20602, -2279], [-217, -63], [-184, 131],
  [-7650, 11058, 6950], [], [-99, -86], [-7, 0],
  [-33, 106, -74], [2076, -5597, -620], [14, -263], [5250, 4835, 167],
  [-5489, 7881, 4936], [-364, 247], [], [],
  [-37, -79], [7214, -19453, -2152], [34, -59], [217, 30],
  [286, -186], [-417, 287], [], [],
  [], [], [], [-136, -43],
  [8205, 7501, 322], [], [110, -388], [36, 317],
  [], [], [], [],
  [2074, 1964, -29], [115, -89], [-207, 147], [22, 222],
  [-286, 690], [], [], [],
  [], [], [], [-7602, 10962, 6882],
  [-272, 773], [], [], [],
  [], [], [], [],
  [6, 32], [-193, 7], [-297, -455], [],
  [], [], [], [],
  [], [], [-185, -76], [21, -109],
  [], [], [], [],
  [], [], [], [],
  [-13, 52, -32]]
private def B0 : List (List Int) := [
  [], [], [], [],
  [], [], [], [17461, -11225, -11657],
  [17944, 13887, 21783], [-24605, 6958, -2586, 8130, -2442], [], [],
  [], [], [], [],
  [-14133, -2667, 23995], [19802, -12908, -13077], [-3600, 13710], [-26841, 7662, -2860, 8896, -2664],
  [], [], [], [],
  [], [16978, -22711, -15558], [-13268, -2379, 22483], [-19605, -22174, -4721, 1630],
  [16193, -14292, 10820], [], [], [],
  [], [], [], [],
  [610, -22859, 3541, 9704], [-17243, -19416, -4263, 1438], [16415, -14483, 10966], [-27189, 7593, -2730, 9025, -2754],
  [], [], [], [],
  [], [23869, 14028], [716, -28027, 4356, 11870], [-20820, -23560, -5018, 1728],
  [-3256, 12426], [-23381, 6514, -2312, 7781, -2388], [], [],
  [], [], [-6023, -27709, 3948], [12014, -16248, -11140],
  [-15427, -2859, 26174], [643, -25846, 4021, 10982], [-19326, -21839, -4705, 1592], [17983, -15864, 12012],
  [], [], [], [],
  [], [], [16169, 12536, 19774], [-6554, -30173, 4301],
  [12770, -17467, -11990], [664, -25705, 3985, 10855], [], [],
  [], [], [], [21713, -14092, -14386],
  [14443, 11200, 17688], [-5717, -26259, 3744], [18565, 10896], [-26669, 7474, -2730, 8817, -2673],
  []]
private def w0 : List Nat := [45000, 83371, 109950, 74943, 88515, 57270, 79014, 91657, 59077, 0, 44998, 76321, 90821, 83469, 72701, 90828, 75038, 83502, 0, 0, 44999, 98243, 90026, 69161, 73430, 67681, 85640, 0, 0, 0, 45000, 75329, 105563, 79739, 79510, 76144, 0, 0, 0, 0, 44590, 86963, 76240, 71403, 87625, 0, 0, 0, 0, 0, 45000, 72766, 89368, 83188, 0, 0, 0, 0, 0, 0, 44998, 80253, 96815, 0, 0, 0, 0, 0, 0, 0, 44997, 77027, 0, 0, 0, 0, 0, 0, 0, 0, 44998]
private def index0 : shiftIndexOk points E0 I0 1 = true := by decide
private def lengths0 : SevenPointCertificate.shiftCheck E0 A0 B0 w0 5 = true := by decide
private def fast0 : SevenPointCertificate.groupRows E0
    (SevenPointCertificate.resZ E0 A0 B0 w0) = true := by decide +kernel
private theorem dominant0 : (SevenPointCertificate.pairsList E0.length).all
    (SevenPointCertificate.shiftRow E0 A0 B0 w0) = true :=
  SevenPointCertificate.shiftRow_of_fast E0 A0 B0 w0 _ lengths0
    (SevenPointCertificate.fast_of_group _ _ fast0)

/-! Shift 2. -/
private def E1 : List Nat := [1, 2, 4, 5, 6, 8, 11, 13, 15]
private def I1 : List (Nat × Nat) := [(0, 2), (1, 3), (3, 0), (4, 6), (5, 7), (7, 4), (9, 10), (10, 8), (11, 13)]
private def A1 : List (List Int) := [
  [], [6933, -5690, 15134], [], [],
  [-1139, -894, -4765], [-174, -150], [-83, 168, -196], [393, 62],
  [-6968, 99, -4518], [], [], [-39, 159],
  [-957, -774, -4003], [], [-175, 610, -152], [-26, 27],
  [1288, -2743, 6555], [-216, -755], [], [],
  [452, -378, 966], [196, 157], [-305, 578, -83], [-1452, -1137, -6087],
  [1345, -2854, 6793], [-77, 129, -172], [-10330, 1517, -7799], [],
  [], [], [459, -972, 2322], [-73, 106],
  [-35, 32], [-7351, 112, -4765], [], [],
  [], [], [], [],
  [23, -58, 53], [257, 43], [-53, -179], [-4965, 721, -3777],
  [-194, 127], [], [], [],
  [], [], [30, -58], [-6931, 1014, -5246],
  [-4528, 60, -2941], [], [], [],
  [], [], [], [],
  [], [], [-22, 64], [],
  [], [], [], [],
  [], [], [-162, 113], [3808, -3122, 8302],
  [], [], [], [],
  [], [], [], [],
  [17, -53, 9]]
private def B1 : List (List Int) := [
  [], [], [-1524, -21785, 14020, 397, -6220], [],
  [], [], [], [],
  [8946, -16152], [-1098, 27659], [], [],
  [], [], [], [],
  [], [-12324, 30295, -4229, 5097], [], [-1639, -23884, 15327, 434, -6788],
  [], [], [], [],
  [], [], [21424, 12239, -1875, -12943], [-30869, 6336, -4533, 2713],
  [13958, -22173, 12895], [-2051, -24467, 13807], [], [],
  [-1785, -22356, 14623, 412, -6539], [], [], [],
  [-11146, -25337, -3262], [-26823, 5512, -3940, 2349], [-9905, 2103, 24355, -3590], [-1009, 24978],
  [], [], [], [],
  [], [-11106, 2363, 27274, -4010], [-1996, -23673, 13361], [-26137, 5368, -3837, 2292],
  [], [-1602, -23679, 15266, 429, -6787], [], [],
  [], [], [-22718, -2894], [19680, 11111, -1674, -11647],
  [-9844, 24167, -3383, 4069], [-2026, -24077, 13586], [-11502, -26080, -3381], [13829, -21955, 12767],
  [], [], [], [-11752, 28823, -4064, 4873],
  [9710, -17538], [21880, 12309, -1865, -12840], [12972, -20240, 11763], [-11189, 2407, 27489, -4074],
  [-10079, -22968, -2937], [-1560, -23092, 14815, 416, -6563], [], [],
  [], [], [], [-22792, -2906],
  [22094, 12515, -1898, -13133], [-8785, 21824, -2909, 3590], [-30267, 6217, -4442, 2662], [-9910, 2142, 24344, -3617],
  []]
private def w1 : List Nat := [45000, 66214, 84384, 68952, 79917, 75552, 93771, 69534, 99503, 0, 45000, 77282, 76483, 81455, 82832, 87539, 97298, 64291, 0, 0, 44934, 80322, 84547, 81379, 81746, 80066, 72516, 0, 0, 0, 44672, 88752, 82012, 77741, 84185, 93603, 0, 0, 0, 0, 44999, 77868, 78802, 72865, 78954, 0, 0, 0, 0, 0, 44999, 74357, 86654, 91259, 0, 0, 0, 0, 0, 0, 45000, 80079, 70921, 0, 0, 0, 0, 0, 0, 0, 44997, 79915, 0, 0, 0, 0, 0, 0, 0, 0, 44998]
private def index1 : shiftIndexOk points E1 I1 2 = true := by decide
private def lengths1 : SevenPointCertificate.shiftCheck E1 A1 B1 w1 5 = true := by decide
private def fast1 : SevenPointCertificate.groupRows E1
    (SevenPointCertificate.resZ E1 A1 B1 w1) = true := by decide +kernel
private theorem dominant1 : (SevenPointCertificate.pairsList E1.length).all
    (SevenPointCertificate.shiftRow E1 A1 B1 w1) = true :=
  SevenPointCertificate.shiftRow_of_fast E1 A1 B1 w1 _ lengths1
    (SevenPointCertificate.fast_of_group _ _ fast1)

/-! Shift 5. -/
private def E2 : List Nat := [1, 2, 3, 5, 6, 8, 10, 11, 15]
private def I2 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (4, 8), (5, 9), (7, 10), (8, 11), (9, 12), (11, 14)]
private def A2 : List (List Int) := [
  [], [], [175, -335], [-485, -865],
  [-12, 1], [317, -91], [309, 13, 203], [-9887, -6264, 2032],
  [-12079, -12430, 14114], [], [50, 9], [2, 60],
  [-2, -13], [402, 114], [-97, -57], [-6160, -3891, 1295],
  [-1999, 2304, -14468], [-61, 180], [], [],
  [205, -37], [29, 9], [330, -87], [-149, -264],
  [-1311, 1519, -9457], [-324, 128], [130, 119], [],
  [], [], [], [240, 8, 175],
  [-2056, 2345, -14838], [], [-12916, -13340, 15094], [92, 11],
  [], [], [], [],
  [-2565, -1648, 595], [-369, 172], [-3147, -3265, 3695], [25, 113],
  [-131, -3], [], [], [],
  [], [], [56, 4, 32], [127, 123],
  [], [], [], [],
  [], [], [], [],
  [51, -21], [-79, 8], [14, 210], [],
  [], [], [], [],
  [], [], [], [-56, -11],
  [], [], [], [],
  [], [], [], [],
  [-64, -73]]
private def B2 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [5185, -7583, 22117, 15739], [], [],
  [], [], [], [],
  [], [-8002, 8528, -27915], [10167, 18057, -19615], [5192, -7399, 21488, 15358],
  [], [], [], [],
  [], [], [-2086, 4810, 31948], [-17758, -144, -17312, -17657],
  [15866, -15328, -19439], [6248, 23276, -3313], [], [],
  [11033, 19723, -21458], [], [], [],
  [-13439, -8786, -5618, 255, 24252], [-17078, -114, -16803, -17106], [16785, -16215, -20555], [4468, -6501, 18942, 13493],
  [], [], [], [],
  [], [7478, 27941, -4049], [16549, 13753], [-13330, -8701, -5523, 390, 23944],
  [], [9143, 16245, -17649], [], [],
  [], [], [-18998, -9612, 9321], [-1608, 3304, 23367],
  [-7304, 7737, -25427], [-12308, -7968, -5052, 276, 21955], [-15403, -98, -15047, -15265], [6985, 26211, -3798],
  [], [], [], [164, 9667],
  [-21696, -10916, 10652], [-1696, 3399, 24419], [20590, 17134], [-11701, -7667, -4863, 439, 21073],
  [14675, -14178, -17968], [5814, -8279, 24059, 17197], [], [],
  [], [], [], [182, 10745],
  [-20678, -10406, 10166], [-6968, 7463, -24381], [-13614, -8747, -5631, 309, 24332], [-18457, -167, -17913, -18312],
  []]
private def w2 : List Nat := [45000, 78936, 79284, 73608, 76120, 77343, 92983, 108269, 95018, 0, 44999, 81034, 76771, 76659, 96848, 89285, 73899, 74197, 0, 0, 44997, 90409, 71635, 77126, 77337, 89456, 67589, 0, 0, 0, 45000, 89840, 59945, 83870, 55492, 114224, 0, 0, 0, 0, 44517, 87041, 83453, 86818, 88037, 0, 0, 0, 0, 0, 44999, 82486, 83038, 85065, 0, 0, 0, 0, 0, 0, 44999, 71152, 75712, 0, 0, 0, 0, 0, 0, 0, 45000, 70154, 0, 0, 0, 0, 0, 0, 0, 0, 44999]
private def index2 : shiftIndexOk points E2 I2 5 = true := by decide
private def lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 5 = true := by decide
private def fast2 : SevenPointCertificate.groupRows E2
    (SevenPointCertificate.resZ E2 A2 B2 w2) = true := by decide +kernel
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true :=
  SevenPointCertificate.shiftRow_of_fast E2 A2 B2 w2 _ lengths2
    (SevenPointCertificate.fast_of_group _ _ fast2)

/-! Shift 6. -/
private def E3 : List Nat := [1, 2, 4, 5, 7, 10, 11, 20]
private def I3 : List (Nat × Nat) := [(0, 6), (1, 7), (3, 4), (4, 9), (6, 10), (8, 12), (9, 13), (14, 0)]
private def A3 : List (List Int) := [
  [-52, -406], [48, 268], [258, 459], [-4617, 4503, -2018],
  [], [], [16559, -9952, 1912], [74, -18],
  [], [], [], [],
  [102, -62], [24572, -14770, 2840], [], [91, 16233],
  [], [], [19, 170], [24, -14],
  [-7009, 6825, -3083], [-20227, -11679], [762, -803], [],
  [], [], [], [284, -295],
  [16291, -9801, 1864], [-224, -40], [], [313, 556],
  [], [], [], [],
  [-2586, -1495], [], [], [-163, -1274],
  [], [], [], [],
  [], [], [142, -35], [],
  [], [], [], [],
  [], [], [46, 1912], [-6965, 6801, -3037],
  [], [], [], [],
  [], [], [], [-35, -4]]
private def B3 : List (List Int) := [
  [], [], [9739, -25650, -2774], [],
  [], [], [], [19097, 6382, 717, -22113],
  [20490, -7261], [], [], [],
  [], [], [], [],
  [], [10206, -26998, -2905], [], [],
  [], [], [], [-19271, -18357, -30064],
  [-8437, -8035, -13163], [-9712, 19146, 16659], [19076, 6331, 697, -22099], [],
  [], [], [], [-1376, -6205, -27294],
  [17086, 5563, 617, -19773], [-17820, 2336], [-10904, 21556, 18682], [9313, -24722, -2636],
  [], [], [], [-14967, 9923],
  [22562, 14992, -4043], [], [], [-22059, 2891],
  [-8555, 16837, 14667], [], [], [],
  [-1323, -5790, -25385], [20252, 13506, -3625], [-14913, 9882], [17137, 5659, 662, -19745],
  [-14017, -13384, -21897], [15904, -5615], [], [],
  [], [], [], [],
  [], [-1404, -6315, -27803], [25738, 17101, -4625], []]
private def w3 : List Nat := [44991, 96368, 81961, 102265, 84288, 82492, 67170, 75252, 0, 45000, 77925, 83079, 103848, 78498, 89715, 106823, 0, 0, 44998, 75358, 68109, 92723, 103935, 39390, 0, 0, 0, 44991, 66509, 95248, 84199, 80710, 0, 0, 0, 0, 44553, 91410, 77245, 103793, 0, 0, 0, 0, 0, 45000, 105775, 79257, 0, 0, 0, 0, 0, 0, 44816, 65985, 0, 0, 0, 0, 0, 0, 0, 44998]
private def index3 : shiftIndexOk points E3 I3 6 = true := by decide
private def lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 4 = true := by decide
private def fast3 : SevenPointCertificate.groupRows E3
    (SevenPointCertificate.resZ E3 A3 B3 w3) = true := by decide +kernel
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true :=
  SevenPointCertificate.shiftRow_of_fast E3 A3 B3 w3 _ lengths3
    (SevenPointCertificate.fast_of_group _ _ fast3)

/-! Shift 7. -/
private def E4 : List Nat := [1, 3, 4, 6, 8, 10, 13, 20]
private def I4 : List (Nat × Nat) := [(0, 7), (2, 4), (3, 5), (5, 10), (7, 8), (8, 13), (10, 11), (14, 1)]
private def A4 : List (List Int) := [
  [259, -54], [], [], [-4, -68],
  [-136, -12], [-2654, -3442, -10015], [-14994, -10340, -6162], [18289, -3143],
  [], [-69, 72], [-410, 123], [-624, -78],
  [], [], [-1737, -2260, -6332], [-1077, 1762],
  [], [], [15, -117], [517, 38],
  [-78, 551], [-14382, -9914, -5915], [-2952, 1469], [],
  [], [], [], [-1548, 642],
  [-6988, -4813, -2871], [-195, 103], [], [-295, 351],
  [], [], [], [],
  [-1565, -2024, -6043], [], [-130, 69], [19, -2056],
  [], [], [], [],
  [], [], [-602, 986], [843, 68],
  [], [], [], [],
  [], [], [1667, -269], [],
  [], [], [], [],
  [], [], [], []]
private def B4 : List (List Int) := [
  [], [], [7375, 2723, -4683, -27959], [],
  [], [], [], [],
  [6748, 2455, -4408, -25860], [], [], [],
  [], [], [], [-1138, -27860],
  [], [], [], [],
  [], [], [], [22485, 23436, -12262],
  [-27027, 1668, -4152], [-1049, -28670], [11517, 11031, 9476, 21691], [],
  [], [], [], [13011, -21173],
  [10716, 10412, 8607, 20011], [-29445, 1822, -4524], [14917, 15554, -8141], [7162, 2615, -4624, -27345],
  [], [], [], [],
  [255, -18331], [-1283, 24355, 18017], [13135, -21373], [18212, 18981, -9934],
  [11106, 10640, 9188, 20962], [], [7249, 2670, -4607, -27506], [],
  [-1024, 19506, 14471], [-7835, -22802], [297, -21492], [11234, 10788, 9226, 21146],
  [-24941, 1505, -3832], [], [], [],
  [], [], [], [],
  [], [-8612, -25057], [-1335, 25399, 18788], []]
private def w4 : List Nat := [44996, 83013, 76727, 82475, 85110, 97235, 71967, 102780, 0, 44998, 119990, 78826, 75460, 74028, 88521, 80912, 0, 0, 44999, 79254, 93447, 71527, 96356, 59741, 0, 0, 0, 44859, 74624, 80463, 81257, 89109, 0, 0, 0, 0, 42845, 81981, 88047, 119788, 0, 0, 0, 0, 0, 45000, 78058, 84862, 0, 0, 0, 0, 0, 0, 44856, 70005, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index4 : shiftIndexOk points E4 I4 7 = true := by decide
private def lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 4 = true := by decide
private def fast4 : SevenPointCertificate.groupRows E4
    (SevenPointCertificate.resZ E4 A4 B4 w4) = true := by decide +kernel
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true :=
  SevenPointCertificate.shiftRow_of_fast E4 A4 B4 w4 _ lengths4
    (SevenPointCertificate.fast_of_group _ _ fast4)

/-! Shift 8. -/
private def E5 : List Nat := [2, 3, 4, 5, 7, 8, 13, 17, 20]
private def I5 : List (Nat × Nat) := [(1, 4), (2, 5), (3, 6), (4, 10), (6, 8), (7, 9), (10, 12), (13, 14), (14, 2)]
private def A5 : List (List Int) := [
  [], [2220, -19357, 8561], [-52, 142], [-71, 18],
  [150, -59, -27], [9, 4], [92, 10520, 4085], [],
  [14, 40], [], [81, -114], [-159, 595],
  [274, 148], [42, 19], [13, 8], [137, 43],
  [812, -221, 145], [], [], [],
  [55, -322], [84, 46, 6], [212, 134], [-291, 73],
  [-2294, -1474, -7011], [-264, -196], [-36, -42], [],
  [], [], [45, 6113, 2349], [-2416, -1573, -7349],
  [], [], [-3, -4], [2356, -20505, 9048],
  [], [], [], [],
  [], [79, 10157, 3914], [185, 42, 77], [226, 137],
  [-50, 187], [], [], [],
  [], [], [171, 39], [-373, -274],
  [], [-351, 1836], [], [],
  [], [], [], [],
  [], [1214, -10635, 4692], [213, 95], [],
  [], [], [], [],
  [], [], [85, 6, -1], [-2098, -1358, -6388],
  [], [], [], [],
  [], [], [], [],
  [418, -63, 105]]
private def B5 : List (List Int) := [
  [], [], [], [],
  [], [], [], [-10344, 3467, -26427, -13839],
  [-3737, 11883], [-27327, -1866, -1611], [], [],
  [], [], [], [],
  [-20909, -5061], [-29940, 6727, 7237, 3207, -5948], [-23542, 8034, -10909], [-29039, -1983, -1708],
  [], [], [], [],
  [], [18349, -5757, 9568, 18612], [13003, -15808, -13932, 3923], [-27702, 6165, 6759, 3048, -5548],
  [-3784, 12094], [-21723, 10464, -20404], [], [],
  [-23688, 8100, -10963], [], [], [-8804, 2967, -22456, -11916],
  [16256, -17637, -16305], [13488, -16503, -14480, 4074], [-27225, 6067, 6635, 2986, -5449], [-23095, 7982, -10671],
  [], [], [], [],
  [19741, -6012, 10278, 20274], [-18672, 8992, -17543], [16975, -18434, -17005], [16521, -20246, -17675, 4969],
  [], [-26193, -1776, -1586], [], [],
  [], [], [-17799, -4322], [-9969, 3556, -24944, -13194],
  [10886, 21201], [-22579, 5000, 5562, 2404, -4483], [-18006, 8671, -16918], [14818, -16089, -14810],
  [], [], [], [],
  [], [], [18105, -5557, 9447, 18559], [-8455, 3188, -20754, -11056],
  [10938, 21302], [16653, -20421, -17858, 5020], [], [],
  [], [], [], [],
  [], [], [16827, -5248, 8750, 17079], [-23029, 5188, 5551, 2459, -4574],
  []]
private def w5 : List Nat := [45000, 59710, 83109, 75441, 77938, 83136, 96853, 69553, 112239, 0, 44998, 77473, 111964, 85971, 74142, 74582, 96822, 68015, 0, 0, 44994, 70112, 76964, 68998, 88769, 79605, 88574, 0, 0, 0, 42854, 81334, 82654, 90418, 80380, 57974, 0, 0, 0, 0, 45000, 79485, 85716, 88263, 72870, 0, 0, 0, 0, 0, 44997, 85100, 91329, 119825, 0, 0, 0, 0, 0, 0, 45000, 61245, 86048, 0, 0, 0, 0, 0, 0, 0, 44998, 86894, 0, 0, 0, 0, 0, 0, 0, 0, 44989]
private def index5 : shiftIndexOk points E5 I5 8 = true := by decide
private def lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 5 = true := by decide
private def fast5 : SevenPointCertificate.groupRows E5
    (SevenPointCertificate.resZ E5 A5 B5 w5) = true := by decide +kernel
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true :=
  SevenPointCertificate.shiftRow_of_fast E5 A5 B5 w5 _ lengths5
    (SevenPointCertificate.fast_of_group _ _ fast5)

/-! Shift 9. -/
private def E6 : List Nat := [1, 2, 3, 4, 6, 7, 11, 13, 16, 20]
private def I6 : List (Nat × Nat) := [(0, 4), (1, 5), (2, 6), (3, 7), (5, 8), (6, 9), (9, 11), (10, 13), (12, 14), (14, 3)]
private def A6 : List (List Int) := [
  [323, 3303, -2153, 3383], [45, -34], [-190, 23, 36], [-139, -62],
  [-79, -1], [-7260, 4183, -880], [4, 296, 153], [-7077, -113, -6074],
  [-561, -114], [147, -30], [], [124, -41, -29],
  [-338, -133], [-30, 394, 182], [-8837, 5090, -1071], [-39, -62],
  [-9, 99], [-155, 105], [540, 269], [73, 313, -389],
  [], [], [7, 64, 30], [367, 5182, -3326, 5283],
  [33, 54], [-57, -27], [-8020, -137, -6828], [7, 3],
  [43, -208], [-26, -54], [], [],
  [], [79, -117], [129, 52], [230, -202],
  [-275, 187], [0, 69, 33], [-3415, -362, -459], [2, 327],
  [], [], [], [],
  [-10, -7, -15], [-2, 31], [-291, -69], [33, -175],
  [58, 217, -283], [-18, 366, 175], [], [],
  [], [], [], [-6054, -89, -5246],
  [348, 166], [-2138, -204, -279], [81, 136], [345, 4277, -2764, 4372],
  [], [], [], [],
  [], [], [30, 75, -118], [1, 93],
  [424, 5457, -3526, 5571], [168, -147], [], [],
  [], [], [], [],
  [], [198, -47], [-119, 15, 22], [-14671, 8456, -1781],
  [], [], [], [],
  [], [], [], [],
  [52, 25], [-173, 38], [], [],
  [], [], [], [],
  [], [], [], [-1814, -292, -205]]
private def B6 : List (List Int) := [
  [], [], [], [-11389, 4424, -19874, -11984],
  [], [], [], [],
  [18466, -18147, 1239, 2346], [8374, 24777, 2215], [-2260, 22677, 3911, -13564], [],
  [], [], [], [],
  [], [], [858, 28734, 9109], [-26712, 1226, 1764],
  [-12674, 4934, -21758, -13281], [-2556, 25289, 4381, -15012], [], [],
  [], [], [], [],
  [-9134, 10164, -14737, 23531, 9166], [17719, 8700, 18814, 3058], [], [-13489, 5205, -22872, -14086],
  [-2275, 22684, 3912, -13546], [], [], [],
  [], [], [-21422, 1359], [-905, -15207, -2918, 3843, 23287],
  [4593, 9566, 24341, -1627], [-970, -14983, -2812, 3752, 23254], [18830, 9308, 19957, 3234], [-30014, 1365, 1997],
  [], [], [], [],
  [], [794, 25559, 8324], [9346, 27497, 2474], [4844, 10031, 25909, -1837],
  [-907, -14163, -2704, 3470, 22286], [18512, 9193, 19724, 3258], [-2461, 24085, 4151, -14287], [],
  [], [], [], [-3507, 6036, -5225, 25920, 7315],
  [20634, -20208, 1351, 2550], [19069, -9203, 3516, 19904], [-22920, 1420], [-9031, 10076, -14615, 23531, 9109],
  [5113, 10615, 27598, -1993], [-915, -14125, -2712, 3552, 22214], [], [],
  [], [], [-6198, 7920, -10028, 23996, 8133], [769, 25244, 8123],
  [18521, -18036, 1153, 2196], [18023, -8715, 3305, 18827], [-26483, 1208, 1740], [7997, 23468, 2124],
  [-11389, 4421, -19463, -11921], [], [], [],
  [], [], [], [],
  [21960, -21324, 1353, 2485], [18889, -9142, 3415, 19678], [4553, 9455, 24382, -1718], [17767, 8726, 18839, 3051],
  [], [], [], [],
  [], [], [], [],
  [17786, -8573, 3303, 18603], [-3659, 6130, -5388, 25625, 7355], [-853, -14969, -2968, 3679, 23291], []]
private def w6 : List Nat := [43643, 84066, 78258, 85604, 84612, 73972, 77868, 73466, 86115, 85552, 0, 44998, 75462, 73459, 75334, 80061, 77156, 84805, 74513, 84077, 0, 0, 44998, 80773, 77501, 84127, 88083, 86275, 67915, 82350, 0, 0, 0, 44997, 74663, 78650, 68325, 81689, 96360, 80112, 0, 0, 0, 0, 44997, 79624, 74772, 84705, 72743, 83830, 0, 0, 0, 0, 0, 41789, 84302, 88803, 78035, 77670, 0, 0, 0, 0, 0, 0, 44997, 86490, 80950, 82654, 0, 0, 0, 0, 0, 0, 0, 44997, 82197, 65967, 0, 0, 0, 0, 0, 0, 0, 0, 44998, 80516, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44827]
private def index6 : shiftIndexOk points E6 I6 9 = true := by decide
private def lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 5 = true := by decide
private def fast6 : SevenPointCertificate.groupRows E6
    (SevenPointCertificate.resZ E6 A6 B6 w6) = true := by decide +kernel
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true :=
  SevenPointCertificate.shiftRow_of_fast E6 A6 B6 w6 _ lengths6
    (SevenPointCertificate.fast_of_group _ _ fast6)

/-! Shift 10. -/
private def E7 : List Nat := [1, 3, 5, 6, 7, 10, 16, 17, 20]
private def I7 : List (Nat × Nat) := [(0, 9), (2, 10), (4, 11), (5, 12), (6, 13), (8, 14), (12, 0), (13, 1), (14, 4)]
private def A7 : List (List Int) := [
  [179, -389, 2542], [], [], [-133, -96],
  [871, -3119, 8812], [1980, 371, -3345], [319, 191], [],
  [316, -317], [], [104, -126, -23], [817, -2926, 8245],
  [87, -223], [-197, -160], [-304, -175], [],
  [5578, -5348, 6768], [-2437, -13345, 3033], [], [],
  [], [2492, 475, -4220], [85, 3, -12], [10216, -9787, 12401],
  [311, -309], [-64, -32], [], [],
  [], [], [145, 2, -25], [66, 37],
  [], [-98, -57], [-1170, -6423, 1464], [35, -181, -74],
  [], [], [], [],
  [], [119, 71], [-1702, -9326, 2120], [],
  [634, -1333, 8657], [], [], [],
  [], [], [], [190, -323, -81],
  [586, -1242, 8057], [-335, -271], [], [],
  [], [], [], [],
  [35, -14], [531, -1895, 5393], [2959, 533, -5045], [],
  [], [], [], [],
  [], [], [72, -145], [36, -1, -5],
  [], [], [], [],
  [], [], [], [],
  [336, -293, 444]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [], [10780, 18421, 6613, 8165, -13861], [9080, 23995, 7737],
  [22426, 15561, -6576], [-20152, -9606], [], [],
  [], [], [], [-19032, -10672, 9481, 3486],
  [-14318, 15361, -6017, 15313], [23486, 8706, -12411, -4089], [16579, -10374, 200, 26043], [-3202, 17685],
  [], [], [], [],
  [], [], [10601, 18027, 6509, 8015, -13447], [-15509, -18769],
  [23543, 8723, -12434, -4097], [21605, 1840, -17948], [], [],
  [], [], [], [-14318, 15364, -6015, 15311],
  [22101, 15357, -6501], [15893, -9932, 185, 24958], [-20255, -9659], [21812, 1851, -18126],
  [], [], [], [],
  [-21014, -12071, 10485, 4025], [9832, 26036, 8392], [-26368, -14726, 13116, 4762], [-17139, -20744],
  [14470, -9041, 167, 22729], [20906, 7688, -11140, -3707], [], [],
  [], [], [], [],
  [-15877, 17019, -6681, 16970], [11382, 19415, 7284, 8427, -14623], [9778, 25870, 8337], [21944, 15213, -6410],
  [], [], [], [],
  [], [-25034, -14090, 12434, 4613], [-16071, 17295, -6724, 17224], [11015, 18783, 6823, 8217, -14076],
  [-3511, 19388], [19456, 1658, -16152], [], [],
  [], [], [], [],
  [], [11497, 19584, 7170, 8560, -14723], [13409, -8353, 150, 21102], [23323, 8581, -12421, -4136],
  []]
private def w7 : List Nat := [44667, 95081, 66961, 90358, 77265, 76987, 82088, 84096, 80573, 0, 44996, 99986, 79908, 71288, 64652, 91092, 79139, 70431, 0, 0, 45000, 79170, 94820, 66098, 76272, 69943, 83760, 0, 0, 0, 44998, 79612, 79612, 77778, 72796, 84412, 0, 0, 0, 0, 45000, 88297, 73561, 80683, 80470, 0, 0, 0, 0, 0, 45000, 82288, 97247, 77132, 0, 0, 0, 0, 0, 0, 44999, 86241, 83529, 0, 0, 0, 0, 0, 0, 0, 44997, 80549, 0, 0, 0, 0, 0, 0, 0, 0, 44978]
private def index7 : shiftIndexOk points E7 I7 10 = true := by decide
private def lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 5 = true := by decide
private def fast7 : SevenPointCertificate.groupRows E7
    (SevenPointCertificate.resZ E7 A7 B7 w7) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7
    (SevenPointCertificate.fast_of_group _ _ fast7)

/-! Shift 11. -/
private def E8 : List Nat := [2, 4, 5, 6, 15, 16, 17, 20]
private def I8 : List (Nat × Nat) := [(1, 10), (3, 8), (4, 12), (5, 13), (11, 0), (12, 1), (13, 2), (14, 5)]
private def A8 : List (List Int) := [
  [], [-216, -572], [-5746, 3752, 7318], [-14, -74],
  [], [], [462, 356], [2139, -15261, -10237],
  [], [], [-942, 5387], [-12, -659],
  [928, 706], [1561, -154], [], [],
  [], [], [52, 106], [65, 4],
  [], [-211, 273], [2154, -15399, -10326], [],
  [], [], [], [84, -2854],
  [-362, 473], [1011, -7246, -4856], [], [-122, -316],
  [], [], [], [],
  [-21, -346], [], [-4009, 2693, 5243], [111, 143],
  [], [], [], [],
  [], [-3558, 2245, 4387], [4, 17], [10, 0],
  [], [], [], [],
  [], [], [-47, 511], [11, -5484],
  [], [], [], [],
  [], [], [], [-6, -3]]
private def B8 : List (List Int) := [
  [], [], [], [],
  [24807, 13475, -11949], [5616, -18104, 20203, 72], [-23884, -4065, -5176, -14969], [-19850, -15195],
  [19359, -16607], [], [], [],
  [-27757, -3546], [], [26459, 14330, -12700], [-20538, 15108, 23000],
  [9167, -15875], [], [], [],
  [], [], [], [-24505, -4158, -5274, -15335],
  [-16881, 12413, 18916], [-20030, -15328], [-13413, -4137, -23699], [],
  [], [], [], [5683, -18383, 20548, 99],
  [], [], [-22242, -3818, -4803, -13938], [-28360, -3552],
  [], [], [], [],
  [], [], [5441, -17533, 19355, 67], [-23612, -4022, -5097, -14792],
  [-14655, -4526, -25880], [], [], [],
  [], [], [19731, 10753, -9532], [5606, -18224, 20317, 156],
  [17794, -15273], [-12254, -3799, -21635], [], [],
  [], [], [], [],
  [], [-13936, 10257, 15601], [10795, -18689], []]
private def w8 : List Nat := [45000, 87452, 98163, 80155, 73012, 81626, 78090, 71640, 0, 45000, 118504, 88170, 80780, 119876, 66664, 61046, 0, 0, 44998, 82066, 83668, 84411, 72788, 75961, 0, 0, 0, 44591, 79136, 75219, 81182, 80370, 0, 0, 0, 0, 44993, 74748, 89963, 119998, 0, 0, 0, 0, 0, 43151, 88366, 92859, 0, 0, 0, 0, 0, 0, 44986, 95205, 0, 0, 0, 0, 0, 0, 0, 44999]
private def index8 : shiftIndexOk points E8 I8 11 = true := by decide
private def lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 4 = true := by decide
private def fast8 : SevenPointCertificate.groupRows E8
    (SevenPointCertificate.resZ E8 A8 B8 w8) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8
    (SevenPointCertificate.fast_of_group _ _ fast8)

/-! Shift 12. -/
private def E9 : List Nat := [1, 3, 4, 5, 8, 13, 15, 16, 17, 20]
private def I9 : List (Nat × Nat) := [(0, 10), (2, 8), (3, 9), (4, 13), (7, 11), (10, 14), (11, 1), (12, 2), (13, 3), (14, 6)]
private def A9 : List (List Int) := [
  [50, -57], [369, -172], [1597, -4977, -4873], [328, -495, 9279],
  [-350, 78, 143], [], [87, 68, -116], [],
  [-187, 36, -162], [-42, -216, 60], [], [],
  [53, -54], [-212, -139, -482], [264, -376, 7206], [29, -329, -70],
  [-672, 62, -627], [0, -13], [42, 142, -172], [296, 9],
  [], [], [-41, -300, -185], [-483, -72, 399],
  [147, -234, -40], [-24, 6], [3, 7], [34, 7, 7],
  [78, 50, -98], [-53, -31], [], [],
  [], [-20, 103], [], [-782, 55, -746],
  [273, 415], [-59, -184, 41], [], [1711, -5340, -5229],
  [], [], [], [],
  [-28, -274, -32], [50, 29, -66], [291, 10], [-381, -219],
  [-220, -312], [30, 159, 33], [], [],
  [], [], [], [-129, -108, -16],
  [1, 39, -32], [-215, 120], [563, -1763, -1732], [-122, -75, -294],
  [], [], [], [],
  [], [], [], [266, -414, 7325],
  [81, -154, -27], [-29, 104], [], [],
  [], [], [], [],
  [], [123, -235, -31], [-226, -144, -535], [1, -211, -36],
  [], [], [], [],
  [], [], [], [],
  [-124, 12, 36], [-215, -66], [], [],
  [], [], [], [],
  [], [], [], [22, -24, 44]]
private def B9 : List (List Int) := [
  [], [], [-11715, 14686, -19451, -9129], [],
  [], [], [-16298, 12843, -15702], [-6780, 9864, 1610, -23961],
  [-20430, 7724, -4502, -14033], [-20647, -8944], [-11488, 14437, -19106, -8957], [],
  [], [], [], [],
  [24711, -15887, 5951, 209], [7526, 12695, 14786, 14230, -5909, 8408], [-17468, 13806, -16822], [-16546, -921, 17130, -12595],
  [], [-22990, 6881, 12031], [], [],
  [], [], [-20938, 7970, -4565, -14291], [24728, -15736, 5975, 178],
  [7813, 13337, 15497, 14957, -6206, 8760], [-22473, 1257, -1501, 13226, -18358], [-22927, 902, -3565, 13043, -18843], [-17924, -8246, -16985],
  [-20602, -8908], [], [-11003, 13811, -18284, -8577], [],
  [], [], [], [-7166, 10514, 1709, -25509],
  [-20643, -9528, -19568], [-3071, 24524, 8729], [-17740, -404, -9768, 8479, -14983], [],
  [], [], [], [],
  [], [24734, -15726, 5976, 174], [7680, 13023, 15152, 14684, -6086, 8470], [-7761, 11519, 1890, -27859],
  [-23058, 8740, -4926, -15751], [-16075, -1047, 16797, -12272], [-3573, 28525, 10241], [],
  [], [], [], [],
  [], [], [], [-7019, 10321, 1685, -25023],
  [7557, 12681, 14813, 14273, -5928, 8375], [-19192, -8838, -18162], [], [],
  [], [], [], [],
  [], [-18778, 14797, -18086], [22124, -14035, 5351, 150], [-18574, -1308, 19317, -14307],
  [-22435, 6758, 11727], [], [], [],
  [], [], [], [7714, 13047, 15132, 14626, -6048, 8545],
  [-23598, 8840, -5034, -16169], [-17341, -542, -10446, 8103, -14719], [-12777, 16051, -21243, -9963], [-26147, 7810, 13691],
  [], [], [], [],
  [], [], [], [7829, 13325, 15469, 15014, -6217, 8692],
  [-3145, 25105, 8927], [-17718, -392, -9607, 8536, -14980], [-18220, -1111, 18831, -13889], []]
private def w9 : List Nat := [44999, 80707, 76715, 62458, 75000, 80871, 86141, 84000, 85283, 94680, 0, 45000, 83967, 86095, 83039, 71361, 75031, 82772, 81060, 83660, 0, 0, 44991, 94789, 84661, 75978, 83649, 75257, 79096, 68958, 0, 0, 0, 44998, 84016, 85327, 80748, 75062, 80888, 76282, 0, 0, 0, 0, 44995, 73432, 82677, 84234, 73903, 75255, 0, 0, 0, 0, 0, 44997, 81183, 73769, 85055, 79104, 0, 0, 0, 0, 0, 0, 45000, 82978, 71426, 84006, 0, 0, 0, 0, 0, 0, 0, 44995, 73375, 84814, 0, 0, 0, 0, 0, 0, 0, 0, 44999, 75961, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44999]
private def index9 : shiftIndexOk points E9 I9 12 = true := by decide
private def lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 6 = true := by decide
private def fast9 : SevenPointCertificate.groupRows E9
    (SevenPointCertificate.resZ E9 A9 B9 w9) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9
    (SevenPointCertificate.fast_of_group _ _ fast9)

/-! Shift 13. -/
private def E10 : List Nat := [2, 3, 7, 8, 15, 16, 20]
private def I10 : List (Nat × Nat) := [(1, 8), (2, 9), (6, 11), (7, 12), (11, 2), (12, 3), (14, 7)]
private def A10 : List (List Int) := [
  [], [], [], [15410, 2800, 7326],
  [], [16605, 25835], [1426, -30882], [],
  [], [25734, 4782, 12268], [305, -488], [4528, 7043],
  [], [-6845, -17222, -13819], [], [],
  [], [184, 533], [401, -8687], [-7136, -17959, -14409],
  [], [], [], [],
  [-691, -372], [-3562, -8940, -7160], [], [],
  [], [], [], [],
  [7165, 1273, 3407], [229, -390], [201, 547], [],
  [], [], [], [],
  [], [-1687, -998], [], [],
  [], [], [], [],
  []]
private def B10 : List (List Int) := [
  [], [], [], [],
  [-10015, -5206, 4700, 19529], [], [], [-1430, -4548, -22406],
  [], [], [], [22701, 4048, 2245, -5117],
  [-14023, -7241, 6438, 27495], [], [9866, 3545, 19490], [221, 276],
  [], [], [], [],
  [-13985, -7237, 6439, 27373], [], [10943, 3949, 21641], [-1518, -4841, -23755],
  [], [], [], [26997, 4821, 2619, -6068],
  [], [], [22898, 4085, 2253, -5143], [-12389, -6442, 5679, 24412],
  [], [], [], [],
  [], [], [27100, 4850, 2581, -6049], [-1628, -5199, -25508],
  [], [], [], [],
  [], [], [11842, 4277, 23425], [253, 323],
  []]
private def w10 : List Nat := [45000, 93762, 95511, 105049, 93456, 72841, 72211, 0, 45000, 78211, 89798, 88347, 67675, 93278, 0, 0, 45000, 90481, 87590, 90945, 68065, 0, 0, 0, 44969, 71646, 79940, 80212, 0, 0, 0, 0, 41770, 85972, 84619, 0, 0, 0, 0, 0, 45000, 119799, 0, 0, 0, 0, 0, 0, 45000]
private def index10 : shiftIndexOk points E10 I10 13 = true := by decide
private def lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 4 = true := by decide
private def fast10 : SevenPointCertificate.groupRows E10
    (SevenPointCertificate.resZ E10 A10 B10 w10) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10
    (SevenPointCertificate.fast_of_group _ _ fast10)

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 4, 6, 7, 8, 11, 15, 17]
private def I11 : List (Nat × Nat) := [(0, 8), (1, 9), (3, 10), (5, 11), (6, 12), (7, 13), (9, 14), (11, 3), (13, 0)]
private def A11 : List (List Int) := [
  [], [-11, 23, 152], [], [11818, -16916, -5080],
  [-197, -51], [5067, 9537, -1163], [-110, -609], [-145, 85],
  [-264, -55], [], [], [53, -11],
  [-172, -47], [4925, 9212, -1164], [-166, 230, 472], [47, 52],
  [-263, 205], [4268, 3423, -5082], [], [],
  [-9, 32, 133], [-270, 343, 642], [], [6414, -9186, -2761],
  [3357, 1602], [3689, 2967, -4400], [41, -25], [],
  [], [], [24, 174], [184, 212],
  [-96, -157], [-176, 114], [], [181, -305],
  [], [], [], [],
  [-65, -90], [2170, 1030], [-504, -108], [849, -1533],
  [], [], [], [],
  [], [], [], [4114, 3309, -4907],
  [128, -217], [], [], [],
  [], [], [], [],
  [-186, 269], [277, -45], [71, 124, 573], [],
  [], [], [], [],
  [], [], [-177, 213, 409], [12419, -17735, -5324],
  [], [], [], [],
  [], [], [], [],
  [3042, 5656, -733]]
private def B11 : List (List Int) := [
  [], [], [-14517, -21014, -19007, 139], [],
  [], [], [], [-12336, -3699],
  [-120, -2035, -28037, 4554, 8732], [-24012, -12590, -9361], [], [],
  [], [], [], [],
  [12465, 20919, -15046, 11516], [-15322, -16521, 14930], [], [-11576, -16463, -15046, -7],
  [], [], [], [],
  [], [-218, -1635, -23411, 3648, 7342], [11396, 19209, -13815, 10558], [-27066, -5055, -47],
  [-9639, -8473, 20416, -9741], [-6786, 20566], [], [],
  [], [], [], [],
  [11700, 24825, 2780], [-26287, -4852, -20], [8222, -22295], [-25193, -13259, -9836],
  [], [], [], [],
  [], [-5744, 17429], [11153, 23613, 2650], [-12139, -10616, 25466, -12020],
  [-13794, -19765, -17981, 43], [-22207, -11702, -8679], [], [],
  [], [], [-15248, -16489, 14839], [-133, -1990, -27568, 4449, 8597],
  [11404, 19158, -13796, 10548], [-28569, -5310, -37], [-12114, -10430, 24790, -11496], [8216, -22259],
  [], [], [], [],
  [], [], [-329, -2110, -30298, 4708, 9480], [],
  [10467, 17565, -12651, 9680], [-9052, -8158, 19897, -9794], [], [],
  [], [], [], [-12512, -3728],
  [-15348, -16563, 14955], [-95, -1662, -23059, 3716, 7213], [13382, 28416, 3175], [-12365, -17796, -16104, 27],
  []]
private def w11 : List Nat := [45000, 78863, 69319, 59511, 81952, 97261, 83750, 111705, 75634, 0, 45000, 88428, 86177, 78747, 85535, 77115, 72394, 80679, 0, 0, 44998, 96518, 91766, 60689, 79374, 87010, 79940, 0, 0, 0, 44997, 74633, 74785, 77778, 68271, 111470, 0, 0, 0, 0, 44999, 84440, 69874, 119845, 83322, 0, 0, 0, 0, 0, 45000, 89252, 86404, 89983, 0, 0, 0, 0, 0, 0, 44994, 87980, 70151, 0, 0, 0, 0, 0, 0, 0, 44986, 58695, 0, 0, 0, 0, 0, 0, 0, 0, 42909]
private def index11 : shiftIndexOk points E11 I11 14 = true := by decide
private def lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 5 = true := by decide
private def fast11 : SevenPointCertificate.groupRows E11
    (SevenPointCertificate.resZ E11 A11 B11 w11) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11
    (SevenPointCertificate.fast_of_group _ _ fast11)

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I0 w0 ++ shiftHits I1 w1 ++ shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (3071210, [81282, 83416, 90581, 61653, 75960, 76004, 80757, 56006, 91014, 57575, 83560, 77739, 80009, 90341, 63614, 67900, 79326, 70042, 79374, 69070, 96306, 69660, 67921, 82132, 68893, 78080, 78511, 83401, 58649, 77607, 70468, 79200, 67329, 69883, 94793, 87712, 81356, 85478, 87198, 71410]),
  (3060595, [50694, 111286, 95566, 104409, 89694, 114270, 67065, 56955, 74523, 89275, 71375, 81261, 84268, 89641, 115656, 101856, 110904, 66191, 75561, 65093, 89078, 79014, 69470, 47520, 117248, 56753, 99669, 43942, 61207, 66169, 82545, 76411, 59968, 61009, 75795, 77534, 64545, 59858, 27145, 30172]),
  (2886835, [83376, 45401, 71540, 41193, 120730, 87962, 80993, 82990, 13879, 64972, 60480, 42374, 60323, 95224, 100015, 66109, 78021, 69963, 54814, 76790, 60459, 45712, 63745, 83154, 88168, 110487, 77508, 33802, 61714, 104707, 81950, 53204, 104003, 41130, 96265, 66307, 57089, 61862, 100727, 97693]),
  (2861443, [72658, 33795, 87953, 45137, 93837, 71987, 69819, 108780, 30547, 67518, 97391, 41624, 52076, 103382, 104909, 54854, 81863, 86203, 45629, 82102, 72074, 13102, 75133, 79268, 76339, 93647, 80602, 54246, 69434, 78229, 55108, 70979, 101157, 68691, 106137, 71722, 57453, 42047, 64599, 99412]),
  (3088072, [56353, 108925, 89078, 59111, 74154, 39853, 47036, 119317, 92624, 86917, 65467, 43570, 65664, 38201, 82548, 92899, 79152, 97523, 113774, 82137, 82858, 100963, 46625, 51221, 58028, 44719, 124507, 106620, 50231, 89177, 71781, 57394, 90615, 85669, 91716, 45975, 74589, 79521, 91359, 110201]),
  (3211188, [73871, 56912, 85931, 62190, 50523, 86002, 69390, 68607, 104713, 74382, 81414, 72263, 85597, 95073, 73777, 88056, 105358, 77645, 71316, 77943, 88202, 112560, 107379, 69166, 123085, 34642, 40448, 82702, 116246, 81060, 75802, 115264, 76298, 27926, 59271, 52530, 76376, 72539, 98021, 140708]),
  (3176645, [23572, 82821, 27553, 69629, 77551, 67805, 85694, 67752, 71961, 71008, 44383, 122106, 88643, 74887, 110215, 74780, 91995, 94528, 106797, 65629, 67804, 78250, 86422, 128452, 69501, 64510, 50798, 89128, 61157, 92518, 101139, 99530, 86013, 112338, 91947, 111478, 57158, 49734, 80186, 79273]),
  (2820927, [83356, 97952, 74786, 54026, 74987, 50740, 88083, 94307, 61136, 120042, 55148, 78159, 42043, 60899, 13628, 75319, 81697, 31731, 81315, 48080, 55569, 104651, 125069, 89029, 64050, 90127, 59278, 81059, 85606, 55571, 37129, 69382, 81239, 61370, 79304, 104125, 43002, 61786, 61205, 44942]),
  (3120817, [106373, 98448, 56621, 38902, 55584, 85163, 68665, 96676, 71294, 92929, 80347, 74289, 59679, 81372, 102651, 37527, 50190, 98571, 82568, 106747, 77467, 98463, 37121, 82709, 85949, 74374, 48425, 59649, 91717, 38301, 61335, 80950, 114419, 91369, 63196, 98636, 114003, 131839, 64894, 61405]),
  (2968498, [88453, 41690, 43731, 71011, 51233, 45472, 90989, 58758, 108026, 84711, 90719, 100621, 76797, 70349, 45075, 83992, 56862, 100255, 88457, 80310, 78404, 40546, 91022, 16000, 107365, 105873, 60990, 65552, 71142, 87201, 110432, 61589, 70470, 116938, 88780, 52129, 52912, 92625, 52908, 68109]),
  (3004634, [97098, 72059, 47286, 117675, 97761, 71530, 72985, 72512, 35429, 60102, 96254, 79055, 111051, 51958, 53010, 85196, 146225, 91093, 79270, 51124, 36897, 54087, 46368, 70515, 61703, 61578, 71019, 72828, 90716, 70477, 66688, 66550, 40703, 85290, 64143, 70447, 125417, 89844, 101398, 69293]),
  (2837960, [69831, 78372, 90405, 95051, 75891, 49748, 47545, 71655, 78462, 49691, 70170, 30525, 72212, 87253, 83465, 124706, 21421, 65531, 16367, 104856, 84272, 83642, 103731, 96999, 42375, 71231, 50522, 92890, 86590, 60528, 104915, 73136, 53041, 72275, 41041, 74471, 73913, 84221, 78922, 26088]),
  (3005064, [86879, 64348, 77407, 95491, 69074, 61330, 81952, 28215, 99788, 96816, 74793, 91324, 75602, 60827, 51890, 43949, 51180, 91699, 75723, 126770, 51761, 57492, 94944, 19466, 118447, 87126, 66714, 57576, 57753, 99816, 112817, 47998, 65558, 109596, 95105, 49851, 68582, 75684, 90204, 73517]),
  (3181052, [83319, 82516, 75903, 67250, 47194, 73540, 62237, 125040, 75078, 116276, 127734, 113113, 80295, 96274, 104468, 49723, 51820, 73773, 72811, 106690, 91269, 87807, 39217, 83578, 65716, 99867, 56548, 54492, 85235, 24773, 69752, 84926, 82890, 65829, 68921, 66059, 106269, 113400, 80187, 69263]),
  (3369574, [55427, 61745, 45566, 77877, 89674, 83076, 106076, 65784, 89434, 100536, 53185, 110127, 114351, 94932, 134490, 67578, 102923, 69323, 91053, 68756, 46332, 78304, 104721, 106524, 41520, 77381, 74663, 114396, 56735, 84331, 117260, 98651, 103013, 98369, 88952, 93377, 76083, 59216, 95292, 72541])
]
private def row1 : MatrixRow := [
  (3076625, [65185, 78608, 85499, 68939, 78964, 79665, 69656, 83475, 72394, 65089, 67552, 81719, 77783, 86152, 68614, 71120, 62943, 52689, 86251, 66831, 95787, 68960, 70625, 77452, 70843, 86672, 73972, 73130, 72603, 98222, 81473, 93122, 61423, 73608, 92102, 89225, 82729, 84446, 83315, 77788]),
  (3189742, [75560, 96296, 119698, 79109, 85789, 126640, 59341, 83732, 85002, 99861, 53485, 79193, 75380, 112407, 102845, 109507, 125225, 82462, 79652, 62141, 96079, 77798, 64681, 50221, 94173, 74291, 88081, 40194, 69373, 36227, 88755, 82192, 62933, 100260, 72571, 82385, 48246, 61523, 45289, 61145]),
  (2938571, [97401, 17485, 69386, 54456, 89361, 82504, 91624, 94213, 19291, 52712, 85227, 56529, 71205, 89789, 98574, 65264, 104022, 70729, 36152, 80170, 73995, 55964, 66177, 78690, 86607, 96437, 95554, 61620, 60169, 84773, 64150, 60466, 122900, 41089, 102785, 62964, 40838, 81197, 98897, 77205]),
  (3188097, [101306, 76851, 95745, 95979, 114010, 89657, 121874, 58455, 65445, 51697, 42629, 119786, 88995, 89040, 44359, 84342, 24526, 106510, 77153, 66038, 76409, 91146, 68354, 98135, 77033, 62333, 111983, 83606, 59127, 85953, 84171, 57744, 106668, 71643, 52034, 58827, 119170, 57540, 44179, 107645]),
  (3081889, [62874, 103708, 88417, 62563, 72622, 29528, 66499, 109031, 84091, 100024, 62984, 41170, 55085, 42111, 85500, 86646, 73906, 123651, 113293, 67559, 76662, 104025, 43451, 59139, 72848, 59669, 107539, 119139, 72394, 92874, 107297, 54141, 58233, 54722, 97302, 69802, 62924, 65178, 89539, 83749]),
  (3453330, [116208, 80269, 94346, 75691, 73237, 94650, 70761, 77724, 75059, 105325, 101317, 71247, 75051, 66269, 81966, 89770, 83234, 75395, 77187, 93808, 77134, 74414, 119554, 74832, 128439, 55411, 34228, 103105, 115779, 79670, 77787, 133722, 83947, 57929, 90968, 76941, 88605, 71064, 88643, 142644]),
  (3227146, [34825, 75274, 28299, 46541, 69823, 75636, 88379, 41331, 88303, 97107, 59684, 105420, 100720, 89112, 121595, 70030, 114398, 64424, 70579, 81571, 44569, 81967, 94517, 125912, 49924, 67997, 87623, 92763, 59489, 72835, 98509, 79986, 85961, 121827, 92065, 108998, 76142, 65963, 99188, 97860]),
  (3078847, [81222, 75803, 90031, 85463, 56790, 111109, 77011, 62520, 135924, 58475, 107091, 62925, 90363, 35099, 79595, 54487, 89392, 89103, 92437, 83474, 69119, 68701, 68922, 103175, 46445, 106124, 98098, 69159, 71068, 101443, 53504, 63239, 61303, 47950, 32181, 95581, 55086, 105995, 43323, 100117]),
  (3017160, [77646, 93231, 72610, 69130, 52453, 57111, 85779, 75297, 53528, 84225, 128605, 73359, 63635, 90816, 107777, 25350, 49935, 79407, 90212, 68586, 74921, 123211, 37843, 72776, 71045, 68514, 43281, 54877, 89144, 35922, 67448, 98336, 102957, 92671, 78612, 84691, 92697, 112199, 64512, 52811]),
  (3011835, [88147, 80442, 52224, 97177, 120505, 78737, 47067, 79100, 78027, 43129, 62451, 41527, 89339, 81402, 88445, 100308, 28574, 65807, 65839, 117270, 90333, 72955, 114437, 83381, 49241, 69781, 78787, 90683, 116550, 48465, 105297, 86257, 72947, 75744, 47729, 48982, 51811, 91128, 95613, 16197]),
  (2737350, [59013, 42106, 65028, 93570, 74332, 80456, 43954, 99759, 57536, 58684, 80634, 65948, 69874, 55899, 54033, 49038, 124578, 75114, 66584, 63346, 60880, 62889, 72168, 53150, 58939, 42668, 55798, 80227, 72644, 67075, 69630, 39284, 28723, 97000, 50054, 75681, 140432, 57345, 84486, 88791]),
  (2916767, [74329, 69914, 73012, 110682, 90953, 56920, 39103, 74690, 80358, 59986, 95449, 63018, 96481, 79204, 75322, 107908, 26055, 81902, 25842, 77849, 96723, 74060, 100578, 96576, 41176, 71372, 59419, 83200, 96112, 59891, 102779, 94034, 72936, 81635, 57805, 55435, 38810, 61284, 76047, 37918]),
  (3036123, [83685, 53439, 60560, 61059, 51201, 46414, 112179, 43185, 100032, 82197, 72386, 94476, 86489, 70547, 43031, 97161, 76118, 83695, 74230, 87961, 89630, 63387, 73233, 19273, 116678, 123123, 57183, 75763, 83110, 97171, 93613, 40744, 72078, 116245, 79752, 53911, 67852, 98776, 75350, 59206]),
  (2880055, [76968, 86002, 74065, 85473, 70107, 59227, 82987, 104285, 74640, 132889, 60696, 103248, 35426, 80110, 19611, 71019, 73996, 50409, 70757, 68890, 45824, 81797, 123853, 85449, 67879, 84795, 72532, 76161, 70474, 64239, 14080, 77634, 82851, 53375, 71352, 90816, 47515, 68505, 84136, 35983])
]
private def row2 : MatrixRow := [
  (3023079, [61575, 65870, 77725, 85804, 73744, 80496, 71608, 72047, 76059, 72527, 62124, 73304, 63075, 83018, 60575, 70463, 68045, 63869, 80479, 76944, 86056, 62346, 60072, 89289, 76540, 87635, 73352, 95082, 71715, 79696, 73784, 102904, 78084, 87607, 87526, 75489, 81179, 76579, 60513, 78280]),
  (3182744, [82257, 118634, 130334, 104518, 67685, 102672, 86517, 84141, 69299, 73499, 58106, 93237, 61711, 101100, 102299, 105623, 122711, 85547, 75016, 60052, 58831, 58682, 74561, 49845, 113591, 52240, 87658, 58908, 55061, 69455, 100635, 92068, 58055, 86515, 85578, 88831, 50031, 94647, 45359, 17235]),
  (2933139, [81134, 104592, 80870, 42567, 89835, 71835, 83293, 99483, 63741, 130119, 77656, 99417, 52452, 90059, 3909, 76342, 74566, 46138, 73491, 74235, 43968, 104308, 125391, 100764, 43103, 86000, 68202, 76229, 73958, 75790, 25310, 64986, 53043, 51872, 90906, 65719, 67197, 80675, 76471, 43513]),
  (3133331, [80514, 91924, 113051, 64815, 101500, 58578, 120035, 64503, 63479, 44615, 80038, 107978, 96256, 55637, 64611, 80997, 50893, 84236, 51579, 53194, 82265, 72635, 87629, 86893, 50061, 83792, 122097, 63572, 95522, 48385, 84171, 75562, 95904, 103073, 60471, 82693, 102572, 36456, 57429, 113716]),
  (3145491, [70094, 98998, 90966, 59617, 33236, 52280, 71080, 105142, 74195, 100375, 69943, 35634, 89327, 29436, 85504, 106490, 70061, 93773, 94499, 56956, 91285, 113937, 48103, 84552, 91450, 66535, 118534, 128018, 70181, 82769, 74371, 53152, 73579, 80396, 109414, 42817, 67720, 82331, 94221, 84520]),
  (3170745, [89948, 73561, 79625, 92757, 58115, 75078, 59102, 52950, 95954, 81664, 95649, 82623, 58175, 92581, 74255, 107453, 84405, 66389, 61419, 77014, 69892, 66900, 98477, 58543, 99607, 18518, 39462, 89110, 106067, 72567, 72718, 94354, 105578, 33799, 88498, 80477, 81358, 99839, 85452, 150812]),
  (2971502, [86304, 57975, 21393, 94822, 102660, 87009, 76591, 108721, 71745, 53890, 106936, 64152, 90036, 68380, 66881, 78070, 118466, 56150, 77669, 33950, 89436, 65002, 61153, 61525, 91276, 52394, 70172, 85330, 72041, 80298, 51627, 63485, 50758, 95778, 40565, 62612, 125911, 76041, 87464, 66834]),
  (3134466, [95100, 74027, 91654, 108557, 66971, 119768, 67232, 42192, 112807, 60967, 94920, 63452, 101630, 24475, 90322, 40651, 87553, 96511, 97183, 74421, 68103, 76136, 68421, 80898, 58739, 107566, 87188, 76930, 96894, 117318, 47153, 65774, 68304, 46304, 59349, 110862, 41566, 104107, 49768, 92693]),
  (2942580, [87849, 63272, 55432, 65899, 71493, 44552, 93603, 58831, 111161, 93357, 79088, 96028, 76886, 65875, 57375, 55678, 67056, 64859, 74348, 110203, 55194, 62981, 75601, 11396, 105890, 94782, 53729, 51979, 70450, 108827, 119839, 57651, 58359, 123361, 87047, 47887, 51545, 69425, 66713, 77079]),
  (3080886, [73678, 60328, 81894, 114299, 69108, 106941, 78385, 66015, 114491, 81828, 114559, 84616, 91630, 34817, 84837, 53464, 66969, 100914, 77067, 73557, 90447, 44942, 74690, 84331, 49455, 114317, 96032, 66795, 67731, 83917, 55881, 67027, 65786, 39053, 36918, 109572, 42719, 102376, 67129, 92371]),
  (2910360, [72863, 63364, 24589, 88067, 76592, 84999, 53506, 87529, 61119, 57684, 105627, 70032, 95374, 61717, 67246, 90099, 115372, 63972, 88014, 51664, 58429, 69390, 58315, 70647, 97396, 76144, 66317, 72101, 88370, 89321, 52406, 70382, 50133, 84782, 37018, 65842, 145239, 37924, 87149, 53626]),
  (2878712, [80114, 63842, 91033, 78553, 98041, 58005, 54696, 58146, 84964, 38499, 73212, 39229, 95752, 96606, 76925, 113198, 28502, 90814, 47639, 100726, 82722, 77093, 101904, 106255, 46003, 60909, 46554, 87231, 63167, 55007, 98707, 69683, 53343, 81873, 43142, 67204, 58664, 85167, 96458, 29130]),
  (3296049, [89424, 79541, 101361, 92673, 99368, 65969, 110994, 77468, 46546, 43459, 72833, 112467, 62623, 81911, 65648, 82193, 22291, 96338, 85521, 93470, 75702, 118745, 82318, 70577, 95555, 67229, 140274, 75908, 108380, 81274, 69450, 75807, 79393, 97252, 45386, 106971, 101086, 54403, 66026, 102215])
]
private def row3 : MatrixRow := [
  (3170369, [87255, 67688, 75899, 66977, 92453, 85788, 76839, 75685, 96018, 69218, 70423, 69801, 86908, 79357, 86279, 83861, 71834, 70138, 87377, 74623, 69746, 81716, 76801, 76234, 68709, 86057, 68005, 87611, 81885, 83951, 74620, 77022, 73133, 73695, 102888, 104997, 91293, 74767, 76983, 65835]),
  (3132400, [0, 102945, 36859, 46969, 91423, 74616, 104833, 59355, 67819, 89456, 58243, 108497, 98846, 56462, 108272, 65944, 94468, 67246, 74278, 103144, 89324, 59262, 92608, 107700, 86539, 80352, 85543, 85043, 70181, 42878, 100276, 84631, 82301, 82382, 62820, 110339, 66562, 49013, 103103, 81868]),
  (2914120, [77723, 110362, 75412, 76798, 83195, 78902, 77025, 94740, 48710, 125752, 94428, 116703, 64131, 68068, 13489, 67519, 63996, 42583, 75681, 55679, 62370, 88876, 110913, 99078, 60066, 92933, 61381, 90632, 59798, 73643, 20740, 80648, 52687, 49053, 107779, 69680, 47902, 56918, 59020, 59107]),
  (3279552, [79787, 93704, 96242, 85380, 107064, 89761, 117797, 60060, 64650, 22895, 91948, 105290, 81243, 98645, 44754, 99338, 42439, 82294, 78181, 81244, 54692, 115534, 76124, 87550, 83562, 80520, 123386, 55701, 74592, 78487, 81814, 54196, 90589, 111968, 55951, 72522, 111151, 70989, 57914, 119594]),
  (3117288, [73195, 110334, 79712, 61097, 78382, 37445, 59588, 102322, 90368, 92827, 62835, 19081, 103385, 61788, 58499, 87227, 73141, 127273, 129770, 84575, 87163, 99396, 55281, 61899, 64862, 42049, 119676, 103972, 43989, 98331, 84491, 83140, 88605, 74162, 90688, 46207, 59807, 59124, 74006, 87596]),
  (2913890, [58627, 73194, 71549, 96684, 114011, 65588, 50547, 69142, 77106, 45509, 79964, 41966, 88435, 81099, 82506, 99053, 22316, 69679, 38508, 102005, 99294, 93158, 111956, 89486, 46298, 69238, 51637, 73537, 90691, 76656, 110688, 93288, 51955, 85756, 44275, 44852, 45262, 92101, 78585, 37689]),
  (2851054, [96359, 75279, 27342, 100409, 74937, 65765, 42532, 86897, 57060, 52409, 72822, 68172, 89459, 60563, 70419, 67400, 133503, 68750, 73509, 30252, 80166, 68848, 87327, 85401, 56345, 75592, 51242, 74655, 79495, 75221, 63246, 48152, 46176, 90835, 55992, 46101, 134283, 63485, 72543, 82111]),
  (2970943, [80735, 82470, 91144, 47029, 61679, 45211, 67560, 88218, 86707, 96514, 111534, 96231, 64495, 76815, 109586, 21045, 56361, 96577, 81341, 80384, 75689, 109422, 30671, 74423, 65341, 62936, 48999, 41944, 88933, 15503, 84949, 80146, 79283, 59615, 64293, 86030, 105374, 121194, 75235, 59327]),
  (2981712, [79286, 73774, 79532, 49494, 35687, 82928, 71093, 68848, 59429, 96633, 80289, 88299, 58440, 84006, 103273, 47607, 44882, 89109, 100520, 67541, 92302, 103463, 50694, 64414, 42890, 63484, 49979, 61678, 75823, 43761, 64212, 97168, 134968, 77607, 66541, 63474, 119185, 135116, 61683, 52600]),
  (2954152, [75583, 49018, 84468, 104104, 20898, 107422, 84108, 56906, 116245, 77551, 96713, 48963, 68741, 67931, 78850, 69864, 81813, 52024, 98544, 70764, 70185, 48448, 76793, 85998, 43997, 102146, 99560, 87211, 86917, 87695, 63357, 53822, 62849, 52416, 25165, 100134, 37044, 101886, 44440, 113579]),
  (3003390, [83138, 84739, 27441, 121213, 88538, 70171, 50551, 90508, 54901, 84632, 68683, 78927, 77720, 50684, 76720, 85232, 121048, 86806, 87733, 58621, 75689, 44398, 63585, 85811, 68401, 70895, 64424, 50719, 100549, 103133, 45192, 47405, 73310, 87227, 46570, 68631, 142764, 55923, 98394, 62364]),
  (3164117, [93799, 108742, 85116, 57485, 52732, 89090, 54259, 90415, 100109, 83540, 56439, 34771, 82961, 38574, 74268, 81382, 64701, 111631, 88430, 53976, 57078, 111345, 35151, 99223, 102696, 76356, 126172, 116323, 61867, 88200, 82063, 75382, 83047, 75804, 79896, 34902, 65598, 80660, 124226, 85708])
]
private def row4 : MatrixRow := [
  (3133913, [100367, 82651, 87343, 83523, 67166, 85442, 80565, 80551, 73909, 71196, 69839, 63105, 73422, 65607, 79415, 57238, 77046, 78912, 69980, 92182, 90105, 81702, 93117, 73295, 71867, 75254, 70116, 84039, 71749, 87947, 79176, 68161, 75923, 81245, 77531, 107807, 75899, 71633, 83263, 74625]),
  (3133210, [83173, 109571, 112535, 63607, 78791, 137539, 64809, 94209, 82333, 92701, 73563, 84773, 55230, 86953, 94191, 109792, 115914, 71819, 63351, 61411, 57449, 57917, 66211, 44781, 112642, 62397, 98138, 49525, 49801, 77846, 106829, 105013, 59657, 103287, 55072, 79583, 63198, 72834, 34373, 40392]),
  (2886636, [69023, 36563, 78083, 49392, 78331, 41600, 87348, 120508, 45482, 41722, 84797, 45695, 83627, 95017, 107111, 67492, 83475, 96849, 56882, 71787, 73028, 31368, 102828, 72864, 83577, 107232, 92144, 24668, 67917, 81818, 46587, 77620, 96754, 44607, 102855, 70057, 50825, 66115, 66238, 86750]),
  (2896529, [84627, 50754, 73054, 58326, 60053, 73945, 117620, 93742, 44925, 50972, 56638, 53300, 79363, 92915, 125671, 61755, 64226, 74003, 57717, 61477, 74503, 31319, 85521, 60910, 86211, 97399, 102293, 67744, 91824, 84991, 31328, 94001, 97428, 36739, 119457, 44408, 62661, 65340, 72605, 54764]),
  (3251801, [83035, 51382, 87967, 103512, 51142, 78948, 90696, 58268, 64782, 108131, 109404, 52261, 89883, 107855, 57715, 84022, 108995, 69354, 89746, 91360, 46029, 74892, 94906, 71487, 85352, 33459, 56675, 92811, 121981, 72190, 81488, 137503, 85785, 57339, 64012, 75008, 63024, 77247, 90763, 131392]),
  (3315609, [21820, 97705, 41158, 85453, 87358, 59090, 81773, 67168, 65408, 74583, 52806, 124911, 78670, 81157, 121637, 80439, 97279, 87347, 104616, 78225, 89658, 45632, 72479, 128580, 67161, 80528, 54391, 97622, 68018, 98961, 94423, 99607, 115442, 102970, 93489, 107568, 65214, 63805, 110235, 71223]),
  (3104167, [94171, 55788, 130957, 80667, 88593, 59641, 82557, 45695, 54731, 58357, 88948, 139925, 82324, 40751, 67761, 105084, 44385, 73574, 51706, 37136, 86357, 106251, 82362, 82393, 63498, 85781, 113194, 80357, 72852, 79875, 85080, 80052, 103692, 95106, 46780, 74827, 85612, 35319, 55105, 106923]),
  (2941982, [83407, 61139, 28568, 66346, 49058, 55872, 77719, 41836, 126975, 78169, 74290, 79942, 75918, 90765, 36849, 69569, 47092, 72707, 66877, 63428, 74288, 70158, 53705, 25188, 115911, 120924, 60045, 71930, 86058, 80918, 104634, 58898, 84241, 121963, 101198, 80990, 65644, 61089, 93804, 63870]),
  (2975261, [75734, 53186, 74334, 89821, 128301, 70875, 64792, 66349, 90236, 52174, 97645, 32542, 66279, 94274, 86157, 114097, 41650, 65358, 49626, 94846, 75085, 92865, 89608, 107947, 47248, 53822, 41081, 81804, 94270, 68824, 119843, 59811, 64965, 91076, 69211, 49904, 53955, 96984, 77652, 31030]),
  (2862499, [91377, 89140, 12566, 128049, 65741, 66077, 48231, 77861, 64200, 43803, 87194, 75399, 85332, 54422, 71837, 60781, 130057, 65645, 73398, 44583, 90726, 78942, 69508, 87048, 87214, 49784, 75306, 54759, 86013, 62702, 68225, 43781, 35374, 59743, 71391, 51393, 134900, 62114, 80834, 77049]),
  (3086830, [83069, 65733, 57842, 73332, 64091, 57863, 60759, 51354, 115688, 80937, 53009, 96236, 101860, 115699, 56616, 83507, 67724, 83070, 88437, 81599, 89396, 65752, 85243, 10010, 95716, 129467, 50909, 69282, 89223, 66662, 101888, 34643, 45362, 118391, 98150, 68664, 60035, 83513, 78033, 108066])
]
private def row5 : MatrixRow := [
  (3067465, [69238, 73363, 95731, 73861, 79725, 80431, 79145, 67542, 75930, 89256, 59246, 57998, 70225, 83958, 74089, 65579, 70931, 60142, 75802, 81227, 90436, 73448, 53433, 90739, 78809, 83730, 69117, 78310, 87901, 91900, 63734, 79417, 79508, 96840, 75080, 78184, 74303, 78007, 81086, 80064]),
  (3214290, [81716, 99024, 107187, 117934, 77859, 131787, 85397, 101218, 93724, 70136, 52727, 98281, 64538, 94792, 126405, 88366, 117044, 84206, 76077, 52844, 99363, 74910, 75099, 39713, 89160, 45793, 95484, 56151, 76465, 66914, 60649, 101361, 67224, 91550, 95204, 65541, 58704, 65917, 54611, 13215]),
  (3007089, [101502, 54079, 59169, 68456, 81954, 53020, 84118, 93931, 46921, 30530, 64538, 60863, 33208, 100028, 114641, 73643, 82707, 79735, 59814, 75176, 61003, 52483, 89337, 90199, 98034, 128392, 94450, 54742, 43716, 91897, 55930, 84603, 108162, 50547, 111142, 54139, 73556, 71877, 86417, 88430]),
  (3148029, [74862, 81731, 65423, 67966, 84123, 51643, 69084, 93517, 78054, 104642, 75803, 14439, 69535, 40418, 72412, 110881, 64158, 113122, 114404, 54331, 90144, 73736, 71937, 74900, 68840, 39587, 128218, 107148, 54904, 60598, 82436, 71271, 95251, 89170, 122207, 76211, 64907, 95075, 88712, 92229]),
  (3295708, [68546, 65132, 103114, 111553, 81380, 82789, 56082, 47343, 80268, 77366, 104610, 87965, 59286, 72077, 54157, 62085, 104950, 79288, 77511, 116270, 86635, 93258, 120988, 68926, 119336, 35679, 51846, 79148, 81191, 76657, 78356, 121302, 84060, 49394, 76622, 67651, 80088, 69619, 125893, 137287]),
  (2933487, [55142, 83762, 82646, 55171, 79568, 71690, 76783, 80180, 81850, 111380, 84093, 89788, 65341, 102377, 10944, 73026, 76695, 52553, 74926, 56280, 39384, 116396, 119351, 79621, 68572, 93119, 74662, 97804, 85346, 85611, 38042, 67937, 86255, 42421, 89582, 58778, 85109, 63872, 53703, 23727]),
  (3174920, [110568, 79979, 73487, 47334, 73919, 42228, 77839, 96323, 88004, 111305, 102142, 94427, 89879, 88060, 116420, 34813, 74207, 75669, 87181, 103388, 63644, 96895, 50843, 87246, 69826, 82848, 47849, 50672, 65251, 25013, 88550, 62860, 98484, 79998, 73722, 87379, 108319, 120721, 70117, 77511]),
  (2960975, [56828, 58955, 43517, 72607, 49413, 60520, 104631, 63632, 92387, 80139, 57061, 99616, 101949, 66852, 34939, 63035, 53225, 101457, 72157, 93850, 80392, 51877, 82019, 16381, 94858, 81962, 61968, 45604, 95802, 90820, 104238, 54332, 69036, 111190, 106831, 69602, 72110, 101331, 73875, 69977]),
  (2786131, [115255, 83496, 70040, 67809, 74368, 72129, 58718, 49937, 36637, 55777, 76315, 48491, 86459, 77135, 89062, 125690, 32631, 52282, 41524, 115717, 72519, 77988, 86924, 83388, 48908, 52346, 54209, 90563, 84992, 58127, 107667, 75616, 46712, 73962, 32657, 65559, 36543, 91920, 80995, 35064]),
  (2951020, [60840, 72937, 89174, 107956, 81226, 56233, 61642, 79807, 95105, 56713, 83766, 48191, 93058, 92764, 93322, 138299, 23093, 67742, 39343, 107494, 81578, 68404, 95361, 96962, 39991, 74185, 38806, 82340, 78833, 61946, 103739, 77341, 43604, 61221, 47990, 67071, 76848, 86446, 87941, 31708])
]
private def row6 : MatrixRow := [
  (2998529, [70539, 74197, 82990, 83168, 80288, 70220, 78196, 60251, 66298, 61551, 69894, 84838, 65510, 63445, 71597, 83902, 77540, 69581, 71221, 98247, 77916, 69822, 71594, 61785, 67920, 79884, 74888, 96612, 64422, 74604, 68633, 77727, 67859, 59514, 92789, 94818, 80508, 88432, 73226, 72103]),
  (3146598, [61648, 104482, 108819, 87946, 98422, 139003, 50803, 107583, 95059, 82173, 44322, 96942, 51358, 87743, 95328, 79581, 100736, 82754, 38964, 67339, 81299, 71827, 75985, 31785, 87392, 68945, 107888, 61239, 82440, 50514, 125451, 97722, 66953, 78955, 74119, 67314, 66534, 67504, 51114, 50613]),
  (3132501, [98169, 74310, 114730, 90760, 70310, 51014, 114722, 71304, 51669, 56429, 73437, 126665, 74242, 87941, 73083, 101290, 28115, 60503, 79411, 64959, 75569, 80478, 78452, 101294, 67051, 54903, 129267, 56480, 84283, 79680, 80784, 55737, 72503, 93151, 48669, 77479, 104675, 50530, 69772, 108681]),
  (3046039, [60181, 106416, 66202, 69292, 69350, 54502, 112605, 91103, 94729, 105829, 56849, 16345, 66695, 32503, 90211, 87246, 65334, 78438, 72844, 54982, 42078, 100830, 47171, 68079, 78234, 58235, 113648, 94959, 71113, 81833, 101487, 64890, 60245, 73845, 105736, 44111, 84711, 95098, 105634, 102446]),
  (3232795, [31269, 68485, 20914, 55604, 57947, 88750, 72148, 63399, 70413, 86777, 64446, 102217, 109371, 90516, 120420, 70858, 100283, 58320, 88483, 94066, 70957, 94865, 103870, 105413, 62180, 84269, 92989, 106279, 40336, 84899, 96580, 101478, 101690, 110193, 56967, 113773, 68265, 58802, 81963, 82341]),
  (3037266, [85672, 70173, 82064, 101481, 67493, 122200, 81311, 41355, 136232, 77013, 85860, 51310, 76415, 57829, 76289, 52297, 81901, 70804, 103666, 69911, 91507, 29992, 49935, 110439, 59947, 103443, 104968, 62248, 82578, 94589, 63654, 66160, 71057, 39654, 27721, 89145, 48272, 90714, 63632, 96335]),
  (2958758, [98903, 75978, 87604, 44846, 44246, 79662, 57656, 75876, 48176, 92106, 94170, 82179, 64598, 76682, 97115, 29553, 56011, 98238, 108647, 78474, 87370, 111822, 43437, 72121, 39481, 86841, 33873, 51673, 66755, 29389, 75722, 86441, 108296, 71257, 68262, 64393, 122074, 118491, 69244, 61096]),
  (2946573, [87004, 69234, 61672, 60627, 59219, 37730, 70969, 19448, 114186, 73938, 68703, 84715, 98868, 102868, 29140, 49074, 74396, 100483, 63226, 68889, 93942, 71581, 68862, 19167, 91263, 108753, 62911, 65115, 91213, 96333, 110701, 67701, 72983, 107439, 90621, 68131, 53901, 59758, 82473, 69336]),
  (2931540, [68432, 66285, 51695, 95438, 103752, 69099, 51710, 96089, 30798, 64956, 109524, 67164, 96425, 63061, 37105, 64895, 136028, 78554, 75483, 55983, 56084, 49030, 62474, 73032, 80394, 61365, 65723, 82876, 86093, 70949, 70363, 46655, 44322, 114157, 33379, 81904, 110464, 86879, 103169, 69752])
]
private def row7 : MatrixRow := [
  (3123851, [76947, 73623, 82580, 82254, 78453, 84733, 101915, 87162, 74604, 80366, 72271, 78550, 75043, 70785, 66976, 76575, 79548, 79368, 59219, 95513, 88329, 78258, 56021, 86880, 82446, 72737, 53800, 86338, 63581, 96494, 72351, 85447, 77448, 85460, 78418, 82160, 77427, 81634, 68937, 73200]),
  (2936298, [83989, 95632, 73656, 76542, 84019, 62471, 45246, 99058, 55787, 138384, 88428, 120807, 60422, 87452, 27975, 77683, 71553, 76675, 65526, 75697, 47147, 85825, 112349, 95166, 66392, 96809, 71083, 76001, 58244, 70181, 25466, 68637, 60050, 47452, 76581, 79287, 51639, 64594, 74960, 41433]),
  (3247369, [101493, 77176, 101131, 66991, 114966, 69801, 118883, 70826, 69633, 32461, 82652, 116366, 96561, 86986, 48848, 114180, 37395, 87501, 84301, 64786, 62651, 106237, 55885, 89649, 90678, 67963, 130496, 62436, 107687, 73136, 74888, 53835, 86567, 95035, 31728, 95630, 100406, 47142, 71128, 101255]),
  (3386874, [88964, 80327, 92698, 64464, 71416, 81487, 70858, 66637, 85010, 82283, 100897, 84500, 66959, 84478, 84498, 77876, 100684, 70432, 93942, 78572, 117416, 81044, 118549, 79138, 101912, 51858, 44487, 94495, 112216, 79637, 81473, 125098, 60089, 39082, 88767, 75078, 89876, 62094, 112695, 144888]),
  (2802431, [88228, 52936, 41439, 119989, 76766, 87011, 58433, 86753, 40521, 66349, 74829, 70789, 107978, 54887, 70955, 63480, 123245, 62504, 87189, 50981, 61203, 69267, 71990, 55684, 62859, 61159, 51653, 70625, 69988, 79322, 64873, 48803, 54728, 82938, 44972, 44456, 132528, 49450, 69557, 71114]),
  (3048758, [65621, 88162, 83613, 91661, 65248, 130664, 57581, 56537, 122809, 50829, 83192, 59218, 88249, 43356, 73405, 51842, 71238, 74016, 90438, 69092, 72038, 67875, 66542, 90525, 50157, 115859, 92519, 91427, 81223, 102056, 48147, 55898, 66412, 52940, 41783, 91485, 52149, 110392, 84703, 97857]),
  (3029918, [75828, 80066, 87001, 57681, 50087, 76354, 60355, 90715, 65693, 100592, 112611, 83443, 64936, 86696, 102870, 13318, 32346, 79476, 116397, 101057, 96371, 79641, 42856, 71647, 82948, 77294, 53301, 51750, 83940, 26122, 80922, 72993, 103462, 76006, 82364, 83982, 115348, 88874, 66170, 56405]),
  (3076230, [50928, 55324, 82838, 95059, 70468, 113655, 63306, 50409, 107157, 78859, 120746, 44425, 86234, 43542, 97347, 56085, 79292, 79038, 95028, 80335, 79219, 81512, 74094, 72616, 66690, 110535, 105523, 58177, 89791, 115407, 43384, 68133, 71498, 52879, 48759, 120223, 39632, 104447, 45098, 78538])
]
private def row8 : MatrixRow := [
  (3028372, [63124, 68777, 86180, 90306, 68127, 76686, 63801, 79663, 82114, 54506, 74096, 81450, 58898, 78403, 68908, 75159, 71315, 68407, 81829, 92479, 78020, 67138, 59714, 76650, 74208, 80156, 63795, 94103, 71276, 78558, 65832, 79039, 77382, 86980, 94194, 90803, 77469, 64940, 87465, 76422]),
  (3190108, [65356, 105728, 136089, 91405, 64105, 129340, 73189, 93161, 91428, 87359, 47090, 94985, 56158, 88044, 107509, 106937, 113273, 79647, 61237, 57010, 100598, 81696, 74544, 62516, 110864, 76697, 83556, 44506, 58578, 58984, 95599, 83635, 60897, 90820, 73926, 64564, 71033, 63588, 47746, 36711]),
  (2841506, [78934, 50698, 85513, 35338, 73623, 83330, 105022, 92854, 28450, 49248, 70351, 37724, 61181, 89654, 104324, 60531, 88642, 83153, 37960, 65260, 72664, 54404, 80630, 67991, 47557, 109668, 71606, 41143, 63084, 99483, 55020, 79498, 97622, 55853, 104427, 44062, 58317, 70557, 91693, 94437]),
  (3436496, [106573, 79955, 106430, 96615, 100676, 83534, 55813, 51487, 74969, 99683, 104564, 65030, 79120, 100852, 85616, 78997, 94891, 77191, 87598, 82137, 90980, 80950, 127783, 60154, 123010, 56273, 43060, 103305, 106714, 67723, 84818, 102194, 102144, 53465, 81765, 74091, 77028, 55707, 92198, 141403]),
  (3229477, [19863, 93698, 33789, 65951, 81755, 64457, 104867, 58204, 63155, 76962, 63293, 122876, 112761, 73462, 122816, 58671, 117579, 58645, 85318, 83063, 80356, 68555, 80003, 113548, 72719, 86549, 88701, 100547, 65662, 73329, 126063, 73832, 109513, 66265, 81033, 93309, 61369, 63516, 95303, 68120]),
  (2788396, [77140, 65194, 77185, 44312, 108035, 68905, 69609, 76689, 88420, 125916, 44247, 105089, 47285, 57509, 28151, 52910, 66429, 54288, 75955, 49725, 38482, 102362, 113109, 82010, 63716, 71337, 68532, 96187, 87770, 59545, 30645, 72787, 61633, 43392, 84160, 85954, 55970, 64689, 77768, 45355]),
  (2960256, [90562, 61617, 42209, 52412, 40594, 57128, 74455, 16525, 115845, 105801, 66524, 86172, 88827, 88537, 44967, 74219, 68804, 77601, 57130, 82038, 90470, 71874, 76016, 22541, 94251, 112001, 71867, 60510, 89511, 97961, 109535, 50076, 53399, 112244, 101536, 71094, 85872, 64884, 63768, 68879])
]
private def row9 : MatrixRow := [
  (3110030, [76706, 61778, 70764, 78054, 69157, 74774, 75913, 93505, 97263, 66497, 72519, 74639, 78058, 95172, 76099, 76242, 74511, 55195, 92438, 95675, 87696, 83804, 78000, 76687, 66513, 75707, 89230, 73836, 79992, 79962, 72820, 75433, 67100, 64247, 95121, 82876, 86607, 74085, 80686, 64669]),
  (2952031, [95439, 43256, 63029, 40648, 105432, 75569, 78242, 102021, 41787, 70445, 64090, 62844, 56676, 94541, 100814, 78824, 86989, 113191, 34968, 88237, 70962, 14609, 63297, 78425, 86452, 117613, 87517, 43526, 56511, 83061, 56458, 74146, 106485, 31574, 95354, 79609, 65145, 74513, 88469, 81263]),
  (3185207, [77256, 96349, 99263, 61228, 62102, 70330, 73173, 86135, 58287, 115320, 69902, 22994, 89841, 45813, 75839, 103125, 65718, 102202, 111464, 58781, 70663, 94081, 47072, 95981, 78635, 67451, 124329, 114753, 56422, 78085, 96538, 73794, 44829, 79349, 115627, 39267, 77117, 90562, 101454, 94076]),
  (3212285, [82201, 56628, 89675, 48749, 80049, 63213, 59775, 50984, 102665, 102646, 89121, 82964, 59093, 75276, 71889, 86625, 100731, 66677, 55621, 89474, 97016, 84512, 119525, 55568, 120569, 38885, 65977, 98241, 103755, 57999, 52114, 131223, 85230, 48291, 57507, 78562, 81702, 88345, 109612, 123596]),
  (3125073, [1189, 79850, 38047, 56012, 68898, 89361, 88826, 65050, 57153, 94454, 59040, 108097, 95721, 88610, 113623, 53786, 100369, 59566, 76251, 93060, 80290, 74083, 86342, 94996, 48400, 70325, 80619, 126887, 61209, 92767, 97427, 78071, 107173, 103901, 54989, 100467, 60614, 50257, 80270, 89023]),
  (2896515, [92901, 104210, 76818, 53909, 40712, 78272, 75400, 78802, 55439, 101801, 83382, 72986, 90587, 95370, 98809, 40820, 41767, 63123, 82651, 84536, 60495, 78854, 42137, 58941, 62528, 48313, 35459, 58741, 58365, 41980, 70260, 54617, 128535, 56216, 66435, 84705, 123654, 119188, 54470, 80327])
]
private def row10 : MatrixRow := [
  (3031366, [64759, 68069, 74659, 94014, 81295, 82289, 88604, 66721, 92863, 66243, 64254, 75454, 60244, 76199, 69349, 88956, 78050, 68431, 74832, 91428, 78239, 88601, 55339, 97697, 76190, 72810, 61004, 70781, 69629, 69222, 67261, 65893, 79598, 75676, 87311, 76877, 74470, 73666, 79493, 84896]),
  (2925859, [84035, 128628, 74055, 52660, 87650, 79435, 75281, 94747, 75317, 121683, 89937, 96585, 60051, 97052, 19062, 64226, 50491, 55934, 85010, 55609, 56815, 75882, 98173, 95626, 55499, 74120, 57173, 82839, 72435, 93764, 22057, 66798, 72082, 53681, 102227, 77993, 64577, 46146, 75803, 34721]),
  (3166247, [119128, 60154, 103508, 74586, 103590, 65420, 109222, 66748, 50967, 39573, 68642, 117643, 93040, 91966, 79998, 99046, 19604, 76631, 91581, 50417, 65602, 88540, 83371, 77275, 93042, 58516, 111622, 83742, 74798, 82301, 70027, 50589, 100192, 98756, 52867, 94973, 92483, 61958, 38546, 105583]),
  (3231270, [66700, 89397, 77720, 82965, 52376, 55444, 51224, 97289, 69995, 109642, 72542, 16046, 54825, 50219, 73917, 92086, 62509, 91772, 83371, 55539, 73790, 94763, 73013, 91861, 94414, 68959, 136746, 110207, 71570, 85045, 101371, 51668, 73822, 93865, 127305, 92801, 85976, 99371, 106690, 92455]),
  (2823210, [78585, 71854, 39344, 107331, 66687, 64055, 53174, 92704, 44508, 35940, 76173, 66621, 83795, 48610, 66826, 61776, 125100, 97444, 72748, 37317, 57151, 53319, 66147, 90421, 81196, 60671, 41527, 78234, 85931, 90483, 68659, 62522, 44682, 103621, 42111, 81461, 119897, 61716, 72445, 70424])
]
private def row11 : MatrixRow := [
  (3165121, [72676, 67679, 76476, 84618, 84975, 81672, 87711, 93430, 69863, 70580, 57632, 81677, 83694, 80745, 73129, 70794, 77454, 65209, 80691, 92324, 90060, 88820, 70485, 80986, 79987, 78775, 68039, 87421, 94343, 91734, 63810, 77751, 68724, 92031, 83949, 79783, 63905, 97245, 72020, 82224]),
  (3187903, [53955, 112402, 102206, 97876, 76048, 121049, 46497, 96313, 81179, 55409, 78185, 97453, 49368, 103922, 88805, 107544, 116512, 83182, 65436, 68416, 69229, 81671, 66117, 47471, 92692, 75545, 119690, 35835, 76086, 57606, 98095, 99475, 56384, 81500, 96371, 92158, 58832, 86337, 39978, 55074]),
  (2803228, [68079, 44883, 56963, 31467, 68600, 71244, 106646, 122584, 58672, 36526, 56991, 45771, 67505, 77378, 111675, 73236, 72016, 81202, 59999, 74464, 65920, 56174, 94843, 64903, 100051, 105983, 74305, 35003, 63580, 89341, 54435, 82604, 108265, 30678, 83082, 47766, 52965, 46484, 78527, 82418]),
  (3265093, [81828, 75238, 96673, 72434, 57051, 64173, 66905, 39016, 87423, 75967, 110390, 84084, 69881, 80694, 71226, 87009, 113309, 72144, 72394, 94175, 95115, 100116, 111134, 89303, 107621, 29648, 43528, 71126, 101177, 91350, 81983, 124899, 85461, 34951, 100804, 49062, 77372, 72373, 98724, 127332])
]
private def row12 : MatrixRow := [
  (3134733, [81430, 77914, 84581, 83302, 76096, 75574, 90536, 83037, 74424, 81133, 57590, 65632, 78807, 85963, 64678, 73192, 72199, 69218, 72079, 92138, 91091, 78893, 60941, 97639, 83484, 86852, 70634, 68547, 68824, 92544, 80593, 100301, 63014, 74626, 76698, 86394, 86928, 70957, 75670, 80580]),
  (3174019, [63625, 86772, 125133, 93650, 89330, 128470, 74027, 85819, 98653, 85430, 50679, 89822, 66575, 91916, 108735, 101524, 124248, 85546, 63314, 45594, 93103, 65266, 61627, 41163, 77542, 60406, 84021, 61877, 48276, 42482, 84526, 89711, 64185, 117258, 85505, 87355, 62538, 75358, 62569, 50389]),
  (3078359, [84053, 111655, 75743, 47050, 71382, 42899, 64993, 106913, 82194, 102984, 72825, 34473, 76134, 54178, 69926, 104331, 77331, 117952, 117184, 93247, 76127, 89732, 39267, 75812, 61508, 33728, 115203, 121767, 43629, 90721, 74604, 71059, 79491, 78565, 86016, 38496, 50454, 72452, 80850, 91431])
]
private def row13 : MatrixRow := [
  (3114826, [74888, 88977, 67550, 93665, 82055, 78149, 85553, 81437, 76303, 65670, 73843, 74896, 81579, 81852, 57114, 82740, 74202, 63164, 86166, 81274, 62503, 73533, 69118, 83107, 74685, 80926, 63058, 68772, 65360, 85963, 83756, 97424, 84506, 71004, 95179, 95169, 77281, 91083, 65712, 75610]),
  (3230932, [104371, 96804, 117137, 76843, 110872, 49815, 113171, 61358, 69118, 38153, 84391, 111412, 72207, 72662, 65352, 92733, 49718, 87978, 79475, 43321, 68418, 83901, 82567, 91393, 54468, 82805, 137502, 60217, 100625, 60535, 73591, 81961, 100131, 98496, 47857, 85835, 109544, 46686, 55685, 111824])
]
private def row14 : MatrixRow := [
  (2965753, [81080, 68751, 69799, 73264, 90964, 90798, 89997, 72622, 75931, 62893, 70016, 82389, 72076, 57602, 66986, 67596, 70413, 54309, 83224, 79866, 95322, 72815, 62861, 90959, 77604, 69550, 68839, 81280, 72422, 64537, 82035, 62033, 69801, 68643, 90834, 72081, 65055, 70929, 71866, 75711])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private def certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private def cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private def packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 76532 (40 * (76532 * 76532))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 76532 (40 * (76532 * 76532)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private def packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 76532 (40 * (76532 * 76532))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 76532 (40 * (76532 * 76532)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private def packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 76532 (40 * (76532 * 76532))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 76532 (40 * (76532 * 76532)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x013adfe : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x013adfe : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V0 V1 V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 : ℝ)
    (hX : ∀ k, 0 ≤ X k) (hV : V = V0 + V1 + V2 + V3 + V4 + V5 + V6 + V7 + V8 + V9 + V10 + V11)
    (h0 : V0 ≤ 20000 * (2 * A 0 ^ 2 + X 0) + 5000 * B 0)
    (h1 : V1 ≤ 20000 * (2 * A 1 ^ 2 + X 1) + 5000 * B 1)
    (h2 : V2 ≤ 20000 * (2 * A 2 ^ 2 + X 2) + 5000 * B 2)
    (h3 : V3 ≤ 20000 * (2 * A 3 ^ 2 + X 3) + 5000 * B 3)
    (h4 : V4 ≤ 20000 * (2 * A 4 ^ 2 + X 4) + 5000 * B 4)
    (h5 : V5 ≤ 20000 * (2 * A 5 ^ 2 + X 5) + 5000 * B 5)
    (h6 : V6 ≤ 20000 * (2 * A 6 ^ 2 + X 6) + 5000 * B 6)
    (h7 : V7 ≤ 20000 * (2 * A 7 ^ 2 + X 7) + 5000 * B 7)
    (h8 : V8 ≤ 20000 * (2 * A 8 ^ 2 + X 8) + 5000 * B 8)
    (h9 : V9 ≤ 20000 * (2 * A 9 ^ 2 + X 9) + 5000 * B 9)
    (h10 : V10 ≤ 20000 * (2 * A 10 ^ 2 + X 10) + 5000 * B 10)
    (h11 : V11 ≤ 20000 * (2 * A 11 ^ 2 + X 11) + 5000 * B 11) :
    ∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * B k + (getDNat wK k : ℝ) * A k ^ 2) + V ≤
      ∑ k ∈ Finset.range 12, 20000 * (B k + 2 * A k ^ 2 + X k) := by
  have b0 : getDNat bK 0 = 15000 := by decide
  have c0 : getDNat wK 0 = 0 := by decide
  have b1 : getDNat bK 1 = 15000 := by decide
  have c1 : getDNat wK 1 = 0 := by decide
  have b2 : getDNat bK 2 = 15000 := by decide
  have c2 : getDNat wK 2 = 0 := by decide
  have b3 : getDNat bK 3 = 15000 := by decide
  have c3 : getDNat wK 3 = 0 := by decide
  have b4 : getDNat bK 4 = 15000 := by decide
  have c4 : getDNat wK 4 = 0 := by decide
  have b5 : getDNat bK 5 = 15000 := by decide
  have c5 : getDNat wK 5 = 0 := by decide
  have b6 : getDNat bK 6 = 15000 := by decide
  have c6 : getDNat wK 6 = 0 := by decide
  have b7 : getDNat bK 7 = 15000 := by decide
  have c7 : getDNat wK 7 = 0 := by decide
  have b8 : getDNat bK 8 = 15000 := by decide
  have c8 : getDNat wK 8 = 0 := by decide
  have b9 : getDNat bK 9 = 15000 := by decide
  have c9 : getDNat wK 9 = 0 := by decide
  have b10 : getDNat bK 10 = 15000 := by decide
  have c10 : getDNat wK 10 = 0 := by decide
  have b11 : getDNat bK 11 = 15000 := by decide
  have c11 : getDNat wK 11 = 0 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, b0, c0, b1, c1, b2, c2, b3, c3, b4, c4, b5, c5, b6, c6, b7, c7, b8, c8, b9, c9, b10, c10, b11, c11]
  push_cast
  linarith []

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013adfe : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x013adfe : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x013adfe : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x013adfe : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 76532 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with ((((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he
    · exact shiftHits_mem points E0 I0 1 w0 index0 e he
    · exact shiftHits_mem points E1 I1 2 w1 index1 e he
    · exact shiftHits_mem points E2 I2 5 w2 index2 e he
    · exact shiftHits_mem points E3 I3 6 w3 index3 e he
    · exact shiftHits_mem points E4 I4 7 w4 index4 e he
    · exact shiftHits_mem points E5 I5 8 w5 index5 e he
    · exact shiftHits_mem points E6 I6 9 w6 index6 e he
    · exact shiftHits_mem points E7 I7 10 w7 index7 e he
    · exact shiftHits_mem points E8 I8 11 w8 index8 e he
    · exact shiftHits_mem points E9 I9 12 w9 index9 e he
    · exact shiftHits_mem points E10 I10 13 w10 index10 e he
    · exact shiftHits_mem points E11 I11 14 w11 index11 e he
  have s0 := shiftHits_le points E0 I0 1 A0 B0 w0 _ hvalid (by decide) index0 lengths0 dominant0 ψ hsupport
  have s1 := shiftHits_le points E1 I1 2 A1 B1 w1 _ hvalid (by decide) index1 lengths1 dominant1 ψ hsupport
  have s2 := shiftHits_le points E2 I2 5 A2 B2 w2 _ hvalid (by decide) index2 lengths2 dominant2 ψ hsupport
  have s3 := shiftHits_le points E3 I3 6 A3 B3 w3 _ hvalid (by decide) index3 lengths3 dominant3 ψ hsupport
  have s4 := shiftHits_le points E4 I4 7 A4 B4 w4 _ hvalid (by decide) index4 lengths4 dominant4 ψ hsupport
  have s5 := shiftHits_le points E5 I5 8 A5 B5 w5 _ hvalid (by decide) index5 lengths5 dominant5 ψ hsupport
  have s6 := shiftHits_le points E6 I6 9 A6 B6 w6 _ hvalid (by decide) index6 lengths6 dominant6 ψ hsupport
  have s7 := shiftHits_le points E7 I7 10 A7 B7 w7 _ hvalid (by decide) index7 lengths7 dominant7 ψ hsupport
  have s8 := shiftHits_le points E8 I8 11 A8 B8 w8 _ hvalid (by decide) index8 lengths8 dominant8 ψ hsupport
  have s9 := shiftHits_le points E9 I9 12 A9 B9 w9 _ hvalid (by decide) index9 lengths9 dominant9 ψ hsupport
  have s10 := shiftHits_le points E10 I10 13 A10 B10 w10 _ hvalid (by decide) index10 lengths10 dominant10 ψ hsupport
  have s11 := shiftHits_le points E11 I11 14 A11 B11 w11 _ hvalid (by decide) index11 lengths11 dominant11 ψ hsupport
  refine combine (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask13ADFE

namespace Mask13AFCF

private def points : List Nat := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]
private def transfers : List Transfer := [
  (-4248561980240, (0, (0, 0), (6, 7)), (7, (0, 7), (1, 6))), (-3286899591730, (0, (0, 1), (6, 8)), (11, (0, 7), (1, 6))),
  (6511124452129, (7, (0, 8), (1, 7)), (11, (0, 7), (1, 6))), (-2697217713139, (0, (0, 3), (7, 8)), (11, (2, 7), (3, 6))),
  (7844336921787, (7, (3, 7), (4, 6)), (11, (2, 7), (3, 6))), (-34153025139, (0, (0, 4), (1, 3)), (3, (0, 2), (1, 1))),
  (1545417294113, (0, (0, 4), (8, 8)), (11, (3, 7), (4, 6))), (-1823342121850, (0, (0, 5), (1, 4)), (4, (0, 2), (1, 1))),
  (1954774284897, (0, (0, 5), (2, 3)), (3, (0, 3), (1, 2))), (1303190873180, (1, (0, 4), (1, 3)), (3, (0, 3), (1, 2))),
  (-2261147772551, (0, (0, 6), (4, 5)), (5, (0, 4), (1, 3))), (-3677451178180, (4, (0, 5), (1, 4)), (5, (0, 4), (1, 3))),
  (-6313383445665, (0, (0, 8), (1, 7)), (7, (6, 8), (7, 7))), (-6666848854718, (0, (0, 8), (3, 6)), (7, (0, 4), (1, 3))),
  (2408950683302, (3, (0, 7), (1, 6)), (7, (0, 4), (1, 3))), (-5127948522779, (0, (1, 3), (8, 8)), (7, (3, 8), (4, 7))),
  (2514564201822, (0, (1, 4), (2, 3)), (2, (0, 2), (1, 1))), (-383832304916, (0, (1, 5), (2, 4)), (3, (1, 3), (2, 2))),
  (-181284377085, (0, (1, 6), (5, 5)), (4, (1, 5), (2, 4))), (5802363742983, (0, (1, 7), (3, 6)), (11, (0, 3), (1, 2))),
  (2449430608188, (2, (0, 6), (1, 5)), (11, (0, 3), (1, 2))), (-4162290084910, (0, (1, 8), (2, 7)), (8, (4, 6), (5, 5))),
  (-1486708960515, (0, (1, 8), (4, 6)), (11, (0, 4), (1, 3))), (5114829031065, (3, (1, 7), (2, 6)), (11, (0, 4), (1, 3))),
  (-1106888852767, (0, (2, 5), (7, 7)), (9, (2, 6), (3, 5))), (-25728073892, (0, (2, 6), (3, 3)), (6, (1, 4), (2, 3))),
  (8137930289898, (0, (2, 7), (4, 6)), (10, (1, 4), (2, 3))), (483175505153, (2, (1, 6), (2, 5)), (10, (1, 4), (2, 3))),
  (4817229569651, (0, (2, 8), (5, 6)), (10, (1, 5), (2, 4))), (-3618380661377, (3, (2, 7), (3, 6)), (10, (1, 5), (2, 4))),
  (1397718774621, (0, (3, 8), (4, 7)), (11, (2, 4), (3, 3))), (5575143307314, (0, (4, 8), (5, 7)), (10, (3, 5), (4, 4))),
  (8353868696084, (1, (0, 1), (6, 8)), (8, (0, 6), (1, 4))), (-4582266523791, (7, (1, 8), (2, 6)), (8, (0, 6), (1, 4))),
  (5431936731364, (1, (0, 2), (7, 8)), (10, (0, 7), (1, 6))), (-8845468510079, (7, (0, 6), (2, 8)), (10, (0, 7), (1, 6))),
  (5516427505615, (1, (0, 4), (2, 5)), (6, (0, 0), (1, 2))), (2506653694263, (1, (0, 5), (2, 3)), (3, (0, 0), (2, 3))),
  (-1309101676397, (1, (0, 6), (2, 7)), (10, (0, 0), (1, 2))), (10633493498287, (1, (0, 6), (4, 5)), (6, (0, 5), (1, 4))),
  (-1607783522855, (4, (0, 3), (2, 5)), (6, (0, 5), (1, 4))), (6881801361130, (1, (0, 7), (3, 4)), (4, (0, 4), (2, 3))),
  (274067889070, (3, (0, 5), (2, 4)), (4, (0, 4), (2, 3))), (7587580334803, (1, (0, 7), (5, 5)), (6, (0, 3), (1, 5))),
  (673293931240, (1, (0, 8), (4, 7)), (10, (0, 5), (1, 3))), (-655631690659, (4, (0, 6), (2, 7)), (10, (0, 5), (1, 3))),
  (9541092139446, (1, (0, 8), (5, 6)), (8, (0, 2), (1, 3))), (-696818402209, (6, (0, 7), (1, 6)), (8, (0, 2), (1, 3))),
  (-696843673025, (1, (1, 3), (2, 5)), (5, (0, 1), (2, 2))), (3051334365969, (1, (1, 5), (2, 4)), (3, (0, 1), (3, 3))),
  (787355431123, (1, (1, 5), (8, 8)), (8, (2, 4), (3, 6))), (4063948023115, (1, (1, 6), (3, 3)), (2, (0, 4), (2, 3))),
  (8977831815305, (1, (1, 7), (2, 6)), (7, (0, 1), (2, 2))), (3498401255911, (1, (1, 7), (4, 4)), (3, (1, 5), (3, 4))),
  (-2734017128717, (1, (2, 2), (6, 8)), (10, (0, 6), (2, 7))), (-1801764229050, (1, (2, 4), (8, 8)), (10, (3, 7), (5, 6))),
  (7576240524042, (1, (2, 6), (4, 4)), (6, (0, 4), (2, 5))), (10931464353822, (1, (2, 7), (4, 5)), (6, (0, 5), (2, 3))),
  (908115059865, (3, (0, 4), (3, 5)), (6, (0, 5), (2, 3))), (4723650547814, (1, (2, 8), (4, 6)), (10, (0, 3), (2, 5))),
  (-3851038385541, (6, (0, 6), (2, 7)), (10, (0, 3), (2, 5))), (3694793510907, (1, (3, 6), (5, 7)), (4, (3, 3), (4, 5))),
  (3432818279198, (1, (3, 8), (7, 7)), (4, (3, 6), (4, 7))), (9739637032551, (1, (4, 7), (5, 6)), (6, (3, 4), (5, 5))),
  (7578906441009, (1, (4, 8), (6, 6)), (6, (4, 7), (5, 6))), (10835949794942, (1, (5, 8), (6, 7)), (6, (3, 6), (5, 7))),
  (-903694979480, (4, (3, 7), (5, 6)), (6, (3, 6), (5, 7))), (1117622227754, (2, (0, 1), (4, 8)), (4, (0, 1), (3, 8))),
  (-774833219516, (3, (0, 2), (4, 8)), (4, (0, 1), (3, 8))), (-1244306688526, (2, (0, 5), (4, 4)), (4, (1, 7), (3, 4))),
  (5644131095073, (2, (0, 7), (3, 5)), (11, (0, 5), (2, 2))), (-5044567574656, (2, (0, 8), (3, 7)), (8, (0, 4), (7, 7))),
  (5138695007334, (2, (0, 8), (5, 6)), (11, (0, 6), (2, 5))), (4038928195235, (7, (1, 6), (3, 5)), (11, (0, 6), (2, 5))),
  (-4417483903150, (2, (1, 2), (5, 7)), (10, (1, 8), (3, 6))), (6237246973045, (9, (1, 7), (2, 5)), (10, (1, 8), (3, 6))),
  (1676175830600, (2, (1, 4), (5, 8)), (10, (0, 1), (3, 8))), (2055152843023, (4, (0, 4), (7, 8)), (10, (0, 1), (3, 8))),
  (-7159674327994, (2, (1, 4), (7, 7)), (9, (2, 7), (4, 5))), (-92759163863, (2, (1, 5), (3, 3)), (6, (1, 6), (3, 4))),
  (6526738577348, (2, (1, 7), (3, 6)), (11, (1, 5), (2, 3))), (1307615867848, (6, (1, 8), (4, 6)), (11, (1, 5), (2, 3))),
  (5699750010585, (2, (1, 8), (6, 6)), (11, (1, 6), (3, 5))), (-3529535735420, (2, (2, 2), (3, 8)), (5, (0, 2), (4, 7))),
  (3390591247999, (2, (2, 2), (6, 7)), (10, (2, 8), (4, 6))), (1584826969446, (2, (2, 4), (6, 8)), (10, (0, 2), (4, 8))),
  (4671223208618, (5, (0, 4), (5, 7)), (10, (0, 2), (4, 8))), (-1588804176273, (2, (2, 6), (3, 4)), (5, (2, 5), (4, 4))),
  (-7348089663927, (2, (2, 7), (4, 5)), (9, (1, 4), (2, 2))), (2961674105467, (2, (2, 8), (4, 7)), (10, (0, 6), (8, 8))),
  (-1964589220850, (2, (3, 7), (5, 6)), (6, (3, 8), (6, 6))), (6705778005426, (2, (3, 8), (6, 7)), (11, (2, 6), (5, 5))),
  (-609305238777, (3, (0, 7), (4, 5)), (6, (0, 7), (3, 4))), (-553281619021, (4, (0, 6), (3, 5)), (6, (0, 7), (3, 4))),
  (6595474885718, (3, (0, 8), (6, 6)), (7, (0, 7), (3, 5))), (2656392830891, (3, (1, 3), (5, 8)), (5, (1, 1), (3, 7))),
  (2217225555883, (3, (1, 5), (6, 8)), (11, (0, 0), (3, 8))), (1590104524390, (3, (1, 6), (4, 5)), (5, (1, 5), (3, 3))),
  (10976572793140, (3, (1, 8), (6, 7)), (11, (0, 7), (3, 5))), (-5139521753069, (7, (1, 7), (4, 5)), (11, (0, 7), (3, 5))),
  (912823569465, (3, (2, 2), (5, 8)), (4, (1, 2), (4, 8))), (3928215644748, (3, (2, 5), (7, 8)), (11, (0, 1), (4, 8))),
  (2389357143087, (4, (1, 5), (6, 8)), (11, (0, 1), (4, 8))), (624502109469, (3, (2, 7), (5, 5)), (4, (2, 6), (4, 5))),
  (4141265997439, (3, (2, 8), (7, 7)), (11, (1, 7), (4, 5))), (7248014789527, (3, (3, 4), (6, 8)), (9, (0, 1), (3, 7))),
  (667363707072, (5, (1, 3), (5, 7)), (9, (0, 1), (3, 7))), (2766318525084, (3, (3, 7), (4, 4)), (6, (2, 7), (4, 5))),
  (3901154975762, (3, (5, 7), (8, 8)), (11, (0, 5), (7, 8))), (2293438147509, (4, (0, 7), (5, 5)), (6, (0, 6), (4, 5))),
  (5908350263940, (4, (0, 8), (6, 6)), (7, (0, 8), (4, 5))), (6610124577419, (4, (1, 8), (7, 7)), (9, (0, 5), (2, 4))),
  (-2910542675886, (4, (2, 3), (7, 8)), (8, (1, 1), (3, 7))), (868877621257, (4, (2, 4), (6, 8)), (10, (1, 1), (5, 8))),
  (1923621218191, (4, (2, 6), (3, 3)), (6, (1, 7), (3, 5))), (882556210649, (4, (2, 7), (3, 5)), (6, (1, 6), (5, 5))),
  (2705756029955, (5, (0, 0), (5, 6)), (10, (0, 8), (4, 7))), (4784682052129, (5, (0, 7), (4, 6)), (10, (2, 7), (8, 8))),
  (5408360918757, (5, (1, 4), (6, 6)), (11, (4, 8), (5, 7))), (2786550647588, (5, (1, 7), (5, 5)), (9, (0, 6), (3, 4))),
  (-1500589664503, (5, (2, 6), (3, 5)), (7, (2, 5), (3, 4))), (-1907706747600, (6, (2, 8), (3, 7)), (7, (2, 5), (3, 4))),
  (-779235811996, (5, (3, 5), (7, 7)), (9, (1, 4), (6, 7))), (5581747232493, (6, (0, 1), (6, 8)), (11, (1, 8), (2, 6))),
  (-2693799331028, (8, (0, 7), (3, 5)), (11, (1, 8), (2, 6))), (339868597803, (6, (0, 4), (8, 8)), (11, (3, 8), (5, 6))),
  (4077665300318, (6, (1, 1), (7, 8)), (8, (1, 7), (2, 5))), (7765720380628, (6, (2, 5), (8, 8)), (9, (3, 7), (4, 6))),
  (2182838204998, (7, (0, 1), (5, 7)), (11, (0, 0), (5, 6))), (2218482507913, (7, (0, 3), (6, 7)), (11, (0, 2), (6, 6))),
  (-800583292143, (7, (0, 4), (6, 8)), (10, (1, 3), (7, 7))), (1375389750857, (7, (0, 4), (7, 7)), (11, (0, 3), (6, 7))),
  (2990768256104, (7, (1, 1), (5, 8)), (11, (0, 1), (5, 7))), (6203844365199, (7, (1, 3), (6, 8)), (11, (1, 2), (6, 7))),
  (-4379111182811, (8, (0, 2), (4, 5)), (11, (1, 2), (6, 7))), (2002276146018, (7, (1, 4), (7, 8)), (11, (1, 3), (7, 7))),
  (7750657837186, (7, (2, 2), (5, 7)), (9, (0, 1), (4, 6))), (2102997124274, (7, (2, 3), (8, 8)), (8, (1, 2), (5, 6))),
  (1390341605525, (7, (2, 4), (6, 6)), (10, (0, 3), (6, 7))), (4317195413680, (8, (0, 3), (6, 6)), (10, (2, 5), (6, 7))),
  (-7357261051638, (8, (1, 3), (4, 5)), (9, (0, 3), (5, 5))), (2614462771285, (8, (2, 3), (4, 7)), (11, (2, 2), (7, 8))),
  (-529951386103, (9, (1, 2), (5, 6)), (10, (1, 4), (6, 6))), (-699861990519, (9, (2, 2), (6, 7)), (10, (3, 4), (6, 8))),
  (2181686594117, (10, (4, 5), (7, 8)), (11, (4, 4), (6, 8)))]

/-! Shift 1. -/
private def E0 : List Nat := [0, 1, 2, 6, 7, 8, 10, 15, 16]
private def I0 : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (6, 7), (8, 9), (11, 12), (12, 13)]
private def A0 : List (List Int) := [
  [1008, 9], [3504, 1634], [2073, 6629], [-1492, 14544],
  [-1988, 2098, -2837], [478069, -1312731, -179208], [782297, 213753], [],
  [-529398, 243312, 188036], [], [6994, 3513], [],
  [-10671, 18920, -17931], [446415, -1229570, -168166], [-2794, 23110], [33759, 34338],
  [-804625, 377274, 255655], [195411, 1607918, -1236893], [], [],
  [], [643532, -1772158, -242393], [-9198, 26552], [119, 295],
  [-4638, 6984], [213942, 1860513, -1423861], [-22446, 102828], [],
  [], [], [-826, 2285], [],
  [-1877, 2950], [-1147064, 540297, 387912], [], [717, 13039],
  [], [], [], [],
  [-382, -1795], [591975, 162808], [123324, 1134390, -872606], [896, 4958],
  [8151, -23230], [], [], [],
  [], [], [-5252, -4836], [-15518, 77537],
  [1166, 1022], [], [], [],
  [], [], [], [],
  [], [2672, -218], [-1954, -2162], [],
  [], [], [], [],
  [], [], [5166, 1423], [-4062, 3425],
  [], [], [], [],
  [], [], [], [],
  [1862, 6508, -299]]
private def B0 : List (List Int) := [
  [], [], [], [],
  [], [], [], [-2126563, 2699261, 578850, 774134],
  [-382917, -1270437, -1679191, 1437806], [-2490906, 716489, -301351, 812041, -233410], [], [],
  [], [], [], [],
  [586650, -2254723], [-2227677, 2803668, 601829, 803011], [-328144, 1267482], [-2654890, 744646, -305565, 864727, -253094],
  [], [], [], [],
  [], [-2716114, 871898], [688185, -2640273], [-2517891, 1473478, 770961, 871289],
  [-453660, 1613407, 215625], [-2517872, -1368448], [], [],
  [], [], [], [],
  [-3286862, 207569, -243719], [-2125002, 1244076, 650718, 734269], [-468866, 1565311, 192919], [-2557657, 716653, -296451, 835625, -242945],
  [], [], [], [],
  [], [-1098302, -2208828], [-2458935, 159490, -181983], [-2438371, 1433696, 755474, 850382],
  [-347447, 1324132], [-2590319, 724100, -293979, 847557, -249188], [], [],
  [], [], [-2046928, 2593668, 553748, 741621], [-377947, -1243162, -1645880, 1417863],
  [-959281, -826994, -225851], [-2462573, -1333821], [-1231134, -2479036], [-3295623, 210038, -244012],
  [], [], [], [],
  [], [], [-349340, -1165958, -1543143, 1314384], [-911083, -789024, -206740],
  [-3039613, 975977], [-522806, 1677673, 198360], [], [],
  [], [], [], [-2113207, 2662549, 570902, 761893],
  [-366667, -1230782, -1629043, 1401485], [-992526, -861416, -233039], [-2482544, 1459847, 767006, 860233], [-2816358, 776040, -315194, 915122, -269942],
  []]
private def w0 : List Nat := [44999, 82386, 111428, 70676, 65470, 79654, 57843, 56286, 84887, 0, 44999, 77459, 105719, 76173, 89472, 87950, 88584, 30081, 0, 0, 45000, 60871, 106459, 73524, 111723, 51639, 82721, 0, 0, 0, 44999, 80498, 110629, 71992, 92048, 57693, 0, 0, 0, 0, 44999, 77610, 71375, 112523, 88660, 0, 0, 0, 0, 0, 44999, 65144, 69041, 111092, 0, 0, 0, 0, 0, 0, 45000, 104363, 71887, 0, 0, 0, 0, 0, 0, 0, 44999, 72280, 0, 0, 0, 0, 0, 0, 0, 0, 44999]
private def index0 : shiftIndexOk points E0 I0 1 = true := by decide
private def lengths0 : SevenPointCertificate.shiftCheck E0 A0 B0 w0 5 = true := by decide
private def D0 : List ((Nat × Nat) × (Nat × Nat) × Int) := [
  ((0, 0), (6, 7), -4248561980240), ((0, 1), (6, 8), -3286899591730), ((0, 3), (7, 8), -2697217713139),
  ((0, 4), (1, 3), -34153025139), ((0, 4), (8, 8), 1545417294113), ((0, 5), (1, 4), -1823342121850),
  ((0, 5), (2, 3), 1954774284897), ((0, 6), (4, 5), -2261147772551), ((0, 8), (1, 7), -6313383445665),
  ((0, 8), (3, 6), -6666848854718), ((1, 3), (8, 8), -5127948522779), ((1, 4), (2, 3), 2514564201822),
  ((1, 5), (2, 4), -383832304916), ((1, 6), (5, 5), -181284377085), ((1, 7), (3, 6), 5802363742983),
  ((1, 8), (2, 7), -4162290084910), ((1, 8), (4, 6), -1486708960515), ((2, 5), (7, 7), -1106888852767),
  ((2, 6), (3, 3), -25728073892), ((2, 7), (4, 6), 8137930289898), ((2, 8), (5, 6), 4817229569651),
  ((3, 8), (4, 7), 1397718774621), ((4, 8), (5, 7), 5575143307314)]
private def moved0 : movedAt transfers 0 = D0 := by decide +kernel
private def movedOk0 : SevenPointCertificate.transferOk E0.length D0 = true := by decide +kernel
private def sameSum0 : (D0.all fun e => Nat.beq (SevenPointCertificate.sumOf E0 e.1)
    (SevenPointCertificate.sumOf E0 e.2.1)) = true := by decide +kernel
private def fast0 : SevenPointCertificate.groupRows E0
    (SevenPointCertificate.resT E0 A0 B0 w0 200000000 D0) = true := by decide +kernel
private theorem dominant0 : (SevenPointCertificate.pairsList E0.length).all
    (SevenPointCertificate.shiftRowT E0 A0 B0 w0 200000000 D0) = true :=
  SevenPointCertificate.shiftRowT_of_fast E0 A0 B0 w0 _ _ D0 lengths0 sameSum0
    (SevenPointCertificate.fast_of_group _ _ fast0)

/-! Shift 2. -/
private def E1 : List Nat := [0, 1, 3, 6, 7, 9, 11, 13, 15]
private def I1 : List (Nat × Nat) := [(0, 2), (1, 3), (3, 0), (4, 6), (5, 7), (7, 4), (9, 10), (10, 8), (11, 13)]
private def A1 : List (List Int) := [
  [], [186214, 1263859, 272914], [11411, -2856], [],
  [-272633, -1318913, -882245], [-39001, 56201], [-4604, 5813, -414], [-16490, 10292, 12461],
  [21, -409, 912], [], [], [],
  [-421088, -2036391, -1360582], [], [21151, -2847, -6060], [12395, -201],
  [548, -7853, 5283], [], [], [],
  [48369, 348390, 74326], [-56436, 82836], [-22575, 924, 5897], [-390275, -1861844, -1243414],
  [1432, -3291, 720], [-13464, 27217, -1011], [-1853, -6093], [],
  [], [], [-7038, 123], [9055, -6024, -4683],
  [], [-672, -4564], [], [-224682, -50298],
  [], [], [], [],
  [600, -4667, 2972], [-6993, 23059, -841], [825, -14167], [13122, 7832, -7108],
  [-6259, 9345], [], [], [],
  [], [], [8104, 350, -925], [-16012, -12073, 8292],
  [1751, 7652], [11057, 12989], [], [],
  [], [], [], [],
  [-5026, 8973], [-14327, -17310], [149127, 937470, 205387], [],
  [], [], [], [],
  [], [], [467, -8674], [18636, -10233],
  [], [], [], [],
  [], [], [], [],
  [5118, -46, 203]]
private def B1 : List (List Int) := [
  [], [], [-563836, -952449, 1531504, 287980, -1719136], [],
  [], [], [], [],
  [414780, -310053, 9565], [-2309792, 71075], [], [],
  [], [], [], [],
  [], [-1612913, -2127180, 320489], [], [-638398, -1086664, 1746611, 327947, -1957998],
  [], [], [], [],
  [], [], [-412498, 1527964, 592203, 2551068], [1071671, -1666352, 783148, 621607],
  [1615684, -921053], [-871003, 906687], [], [],
  [-691853, -1182808, 1895735, 356811, -2128650], [], [], [],
  [-1408411, 15259, 1691546, -31868], [1126021, -1759545, 834038, 636329], [-74909, 35264, 149151, -615375, -17897], [-2382580, 71559],
  [], [], [], [],
  [], [-75056, 27168, 131827, -546409, -21369], [-951234, 990149], [1166478, -1784491, 832516, 689601],
  [], [-545915, -933791, 1498149, 282005, -1680417], [], [],
  [], [], [-1362199, -1797954, 283313], [409171, -306972, 11122],
  [-454738, 1687565, 652144, 2835132], [1838783, -1047982], [-80372, 32687, 161454, -636511, -44358], [-1452398, 29299, 1739379, -35530],
  [], [], [], [-450847, 1673277, 646873, 2803223],
  [], [449820, -336020, 9191], [-1409563, 15732, 1689540, -29136], [937855, -1435814, 676717, 557439],
  [-96529, 31490, 170866, -698179, -20805], [-507795, -851239, 1369398, 256794, -1537094], [], [],
  [], [], [], [],
  [-432191, 1601099, 620889, 2669269], [-1611736, -2120238, 320821], [-84997, 21797, 155988, -608221, -25027], [-1331172, 23114, 1591650, -32935],
  []]
private def w1 : List Nat := [45000, 84766, 86954, 95375, 82807, 118362, 94157, 63599, 118658, 0, 45000, 77098, 71829, 92677, 110571, 118690, 119999, 83854, 0, 0, 44353, 112046, 117956, 65607, 62410, 118418, 73182, 0, 0, 0, 44999, 91590, 69350, 97602, 95787, 119734, 0, 0, 0, 0, 44999, 88408, 117795, 101449, 68695, 0, 0, 0, 0, 0, 44999, 94312, 117362, 84018, 0, 0, 0, 0, 0, 0, 44999, 93565, 113270, 0, 0, 0, 0, 0, 0, 0, 44999, 98462, 0, 0, 0, 0, 0, 0, 0, 0, 44999]
private def index1 : shiftIndexOk points E1 I1 2 = true := by decide
private def lengths1 : SevenPointCertificate.shiftCheck E1 A1 B1 w1 5 = true := by decide
private def D1 : List ((Nat × Nat) × (Nat × Nat) × Int) := [
  ((0, 4), (1, 3), 1303190873180), ((0, 1), (6, 8), 8353868696084), ((0, 2), (7, 8), 5431936731364),
  ((0, 4), (2, 5), 5516427505615), ((0, 5), (2, 3), 2506653694263), ((0, 6), (2, 7), -1309101676397),
  ((0, 6), (4, 5), 10633493498287), ((0, 7), (3, 4), 6881801361130), ((0, 7), (5, 5), 7587580334803),
  ((0, 8), (4, 7), 673293931240), ((0, 8), (5, 6), 9541092139446), ((1, 3), (2, 5), -696843673025),
  ((1, 5), (2, 4), 3051334365969), ((1, 5), (8, 8), 787355431123), ((1, 6), (3, 3), 4063948023115),
  ((1, 7), (2, 6), 8977831815305), ((1, 7), (4, 4), 3498401255911), ((2, 2), (6, 8), -2734017128717),
  ((2, 4), (8, 8), -1801764229050), ((2, 6), (4, 4), 7576240524042), ((2, 7), (4, 5), 10931464353822),
  ((2, 8), (4, 6), 4723650547814), ((3, 6), (5, 7), 3694793510907), ((3, 8), (7, 7), 3432818279198),
  ((4, 7), (5, 6), 9739637032551), ((4, 8), (6, 6), 7578906441009), ((5, 8), (6, 7), 10835949794942)]
private def moved1 : movedAt transfers 1 = D1 := by decide +kernel
private def movedOk1 : SevenPointCertificate.transferOk E1.length D1 = true := by decide +kernel
private def sameSum1 : (D1.all fun e => Nat.beq (SevenPointCertificate.sumOf E1 e.1)
    (SevenPointCertificate.sumOf E1 e.2.1)) = true := by decide +kernel
private def fast1 : SevenPointCertificate.groupRows E1
    (SevenPointCertificate.resT E1 A1 B1 w1 200000000 D1) = true := by decide +kernel
private theorem dominant1 : (SevenPointCertificate.pairsList E1.length).all
    (SevenPointCertificate.shiftRowT E1 A1 B1 w1 200000000 D1) = true :=
  SevenPointCertificate.shiftRowT_of_fast E1 A1 B1 w1 _ _ D1 lengths1 sameSum1
    (SevenPointCertificate.fast_of_group _ _ fast1)

/-! Shift 5. -/
private def E2 : List Nat := [1, 2, 3, 6, 8, 10, 11, 15, 20]
private def I2 : List (Nat × Nat) := [(1, 4), (2, 5), (3, 6), (4, 9), (6, 10), (8, 11), (9, 12), (11, 14), (14, 0)]
private def A2 : List (List Int) := [
  [], [-62693, -160551], [-17656, -7945], [],
  [18576, -100918], [17691, 42192], [36076, 3355, -75637], [-5635, -1991],
  [-729383, -1704577, 1431240], [], [6914, 3624], [11398, -30772],
  [], [130096, -852609, -264672], [7041, -5100, -5414], [22617, 15846],
  [-26126, 35469], [148, 1283], [], [],
  [-47093, 31918, -94847], [13732, -75379], [9499, 8120], [17160, 16767],
  [10873, -7119], [-2104, 13428], [9053, 8391], [],
  [], [], [-12830, -2119, 9817], [15370, -7047],
  [-2708, -3720], [-7851, 8614], [-847635, -1940474, 1637785], [-132852, 90721, -267396],
  [], [], [], [],
  [-6686, -11163], [742, 6622], [], [20744, -798],
  [-67142, -154758], [], [], [],
  [], [], [], [-578583, -1336077, 1125510],
  [11400, -26554], [159846, -1130039, -362552], [], [],
  [], [], [], [],
  [296, -10661], [-50647, 34711, -101791], [-2369, -1945], [],
  [], [], [], [],
  [], [], [69456, -443068, -155241], [],
  [], [], [], [],
  [], [], [], [],
  []]
private def B2 : List (List Int) := [
  [], [], [], [],
  [], [], [], [1186617, -2218017],
  [-2198851, 173019], [-1687194, 2774402, 391371], [], [],
  [], [], [], [],
  [-1507743, -1003749, -3491774], [-80772, 1648754, 2607771], [851162, 2925271], [-1650559, 2731402, 388113],
  [], [], [], [],
  [], [-1127909, 416535, 905559, -1471447], [-312086, -1447641, 2984583], [1471295, 1682577, -1289138, -570625, -1742932],
  [-2438703, 1172802, -1429656], [-326625, -1498805, 3090333], [], [],
  [], [], [], [1095986, -2047747],
  [-87920, 1702228, 2708256], [-2250533, 165109], [1389318, 1595752, -1220796, -541328, -1652485], [967876, 3329727],
  [], [], [], [],
  [-1176758, 432557, 942309, -1506587], [-710102, 106396, -110900, 1258410], [-1069021, 396355, 860325, -1385261], [-1579017, -1055831, -3662244],
  [-2109579, 1009549, -1234041], [-79401, 1537014, 2444956], [], [],
  [], [], [-2109445, 136495], [-733289, 108374, -111630, 1303404],
  [-1184043, 433760, 937096, -1516532], [1146066, 1351858, -1042795, -441513, -1402328], [-277605, -1262631, 2597334], [-1776958, 2956861, 417742],
  [], [], [], [],
  [], [], [-679196, 101237, -105607, 1202709], [-1434540, -955738, -3324828],
  [1202077, 1406876, -1080552, -465678, -1459075], [-1922594, 924551, -1127108], [], [],
  [], [], [], [],
  [], [-2043703, 124051], [-742460, 113568, -104771, 1328692], [1299592, 1503812, -1151790, -505124, -1558694],
  []]
private def w2 : List Nat := [45000, 66365, 73589, 69894, 68747, 109432, 97622, 88361, 68245, 0, 44999, 68316, 73166, 90469, 100204, 108692, 42623, 72373, 0, 0, 44938, 60454, 75045, 34896, 96158, 97844, 64495, 0, 0, 0, 44998, 59879, 85038, 88049, 74522, 92540, 0, 0, 0, 0, 44999, 78267, 77912, 49868, 96209, 0, 0, 0, 0, 0, 45000, 42691, 85307, 91869, 0, 0, 0, 0, 0, 0, 44999, 90821, 108297, 0, 0, 0, 0, 0, 0, 0, 43873, 80191, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index2 : shiftIndexOk points E2 I2 5 = true := by decide
private def lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 5 = true := by decide
private def D2 : List ((Nat × Nat) × (Nat × Nat) × Int) := [
  ((0, 2), (1, 1), -2514564201822), ((0, 6), (1, 5), 2449430608188), ((1, 6), (2, 5), 483175505153),
  ((0, 4), (2, 3), -4063948023115), ((0, 1), (4, 8), 1117622227754), ((0, 5), (4, 4), -1244306688526),
  ((0, 7), (3, 5), 5644131095073), ((0, 8), (3, 7), -5044567574656), ((0, 8), (5, 6), 5138695007334),
  ((1, 2), (5, 7), -4417483903150), ((1, 4), (5, 8), 1676175830600), ((1, 4), (7, 7), -7159674327994),
  ((1, 5), (3, 3), -92759163863), ((1, 7), (3, 6), 6526738577348), ((1, 8), (6, 6), 5699750010585),
  ((2, 2), (3, 8), -3529535735420), ((2, 2), (6, 7), 3390591247999), ((2, 4), (6, 8), 1584826969446),
  ((2, 6), (3, 4), -1588804176273), ((2, 7), (4, 5), -7348089663927), ((2, 8), (4, 7), 2961674105467),
  ((3, 7), (5, 6), -1964589220850), ((3, 8), (6, 7), 6705778005426)]
private def moved2 : movedAt transfers 2 = D2 := by decide +kernel
private def movedOk2 : SevenPointCertificate.transferOk E2.length D2 = true := by decide +kernel
private def sameSum2 : (D2.all fun e => Nat.beq (SevenPointCertificate.sumOf E2 e.1)
    (SevenPointCertificate.sumOf E2 e.2.1)) = true := by decide +kernel
private def fast2 : SevenPointCertificate.groupRows E2
    (SevenPointCertificate.resT E2 A2 B2 w2 200000000 D2) = true := by decide +kernel
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRowT E2 A2 B2 w2 200000000 D2) = true :=
  SevenPointCertificate.shiftRowT_of_fast E2 A2 B2 w2 _ _ D2 lengths2 sameSum2
    (SevenPointCertificate.fast_of_group _ _ fast2)

/-! Shift 6. -/
private def E3 : List Nat := [0, 1, 2, 3, 7, 9, 10, 11, 20]
private def I3 : List (Nat × Nat) := [(0, 4), (1, 5), (2, 6), (3, 7), (5, 10), (7, 8), (8, 12), (9, 13), (14, 1)]
private def A3 : List (List Int) := [
  [-699, -5559], [-3741, -19198], [-1236429, 730147, -356921], [6208, -5506],
  [7389, 13082], [36022, -3190], [], [438139, -1685171, 426805],
  [18132, 23603], [], [-79927, 41897, -26983], [-1123, -22],
  [5029, -19955, 11134], [], [-234521, -779806, 915572], [410114, -1579291, 401235],
  [-8034, 27210], [902, 28], [], [],
  [-3844, 954, -40], [-1407, -11024], [7725, -4606], [-13892, -19570],
  [5596, -9814], [268432, -1365401, -36795], [-4218, 971], [],
  [], [], [2163, 8519], [-415971, -1396532, 1640401],
  [-4149, 8215], [441180, -2268025, -61521], [9227, -13598], [],
  [], [], [], [],
  [10882, -12458], [397254, -1547065, 396562], [], [],
  [-2022310, 1216042, -598896], [], [], [],
  [], [], [13205, -51483, -3448], [],
  [1763, -18838], [9237, -29751, 17062], [], [],
  [], [], [], [],
  [18373, 22927], [-7317, 2207], [-417096, -1379029, 1617664], [],
  [], [], [], [],
  [], [], [-2765, 1177], [-8435, -12857],
  [], [], [], [],
  [], [], [], [],
  [2228, -10462]]
private def B3 : List (List Int) := [
  [], [], [], [1850675, 1419537, 2123401, 1183062],
  [], [], [], [],
  [2075745, -718762], [-887991, -2093663, -2025588, 13556], [], [],
  [], [], [], [],
  [], [-519796, 1011347, -2646316, 238738], [1712360, 1306710, 1979342, 1081693], [-748180, -1767822, -1708658, 12094],
  [], [], [], [],
  [], [], [146739, 451559, -2155773, -1777701], [],
  [1801820, 1375545, 2090841, 1119629], [-867418, -2034489, -1972510, 21528], [], [],
  [], [], [], [-1713688, -947084, -779421],
  [150590, 453625, -2195134, -1812970], [-481650, 923002, -2467676, 239471], [2148671, -738192], [305374, -5717, 2411245],
  [], [], [], [],
  [72939, 16578], [313974, -4260, 2408352], [-1886442, -1047106, -857384], [137445, 394866, -1905064, -1564876],
  [-525184, 1010733, -2680870, 253098], [1499977, 1152048, 1713171, 963334], [], [],
  [], [1330359, -660932, 1350756, -21004], [-29921, -142485, -1092814], [1099242, -553841, 1120423, -23376],
  [1154305, -2511159], [68277, 15198], [-1539019, -856834, -699090], [-494175, 916261, -2473055, 243505],
  [], [], [], [],
  [-32031, -149581, -1267887], [1251629, -620616, 1273395, -13952], [1134256, -2456021], [274073, -5773, 2135695],
  [160872, 462262, -2224206, -1827387], [-875378, -2072780, -2001187, 21453], [], [],
  [], [], [], [],
  [], [], [-36240, -180543, -1259905], [1351950, -673146, 1373170, -16369],
  []]
private def w3 : List Nat := [44999, 73622, 60416, 63256, 78329, 90499, 113922, 103930, 95868, 0, 44955, 86976, 66177, 83846, 85542, 92028, 111841, 78235, 0, 0, 44999, 76085, 94191, 88732, 81807, 92444, 79834, 0, 0, 0, 44999, 66391, 77256, 93263, 83405, 97794, 0, 0, 0, 0, 44998, 69257, 102042, 96818, 90336, 0, 0, 0, 0, 0, 44985, 83704, 77368, 99835, 0, 0, 0, 0, 0, 0, 44995, 74660, 88431, 0, 0, 0, 0, 0, 0, 0, 44999, 99165, 0, 0, 0, 0, 0, 0, 0, 0, 44999]
private def index3 : shiftIndexOk points E3 I3 6 = true := by decide
private def lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 4 = true := by decide
private def D3 : List ((Nat × Nat) × (Nat × Nat) × Int) := [
  ((0, 2), (1, 1), 34153025139), ((0, 3), (1, 2), -1954774284897), ((0, 3), (1, 2), -1303190873180),
  ((0, 7), (1, 6), 2408950683302), ((1, 3), (2, 2), 383832304916), ((1, 7), (2, 6), 5114829031065),
  ((2, 7), (3, 6), -3618380661377), ((0, 0), (2, 3), -2506653694263), ((0, 5), (2, 4), 274067889070),
  ((0, 1), (3, 3), -3051334365969), ((1, 5), (3, 4), -3498401255911), ((0, 4), (3, 5), 908115059865),
  ((0, 2), (4, 8), -774833219516), ((0, 7), (4, 5), -609305238777), ((0, 8), (6, 6), 6595474885718),
  ((1, 3), (5, 8), 2656392830891), ((1, 5), (6, 8), 2217225555883), ((1, 6), (4, 5), 1590104524390),
  ((1, 8), (6, 7), 10976572793140), ((2, 2), (5, 8), 912823569465), ((2, 5), (7, 8), 3928215644748),
  ((2, 7), (5, 5), 624502109469), ((2, 8), (7, 7), 4141265997439), ((3, 4), (6, 8), 7248014789527),
  ((3, 7), (4, 4), 2766318525084), ((5, 7), (8, 8), 3901154975762)]
private def moved3 : movedAt transfers 3 = D3 := by decide +kernel
private def movedOk3 : SevenPointCertificate.transferOk E3.length D3 = true := by decide +kernel
private def sameSum3 : (D3.all fun e => Nat.beq (SevenPointCertificate.sumOf E3 e.1)
    (SevenPointCertificate.sumOf E3 e.2.1)) = true := by decide +kernel
private def fast3 : SevenPointCertificate.groupRows E3
    (SevenPointCertificate.resT E3 A3 B3 w3 200000000 D3) = true := by decide +kernel
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRowT E3 A3 B3 w3 200000000 D3) = true :=
  SevenPointCertificate.shiftRowT_of_fast E3 A3 B3 w3 _ _ D3 lengths3 sameSum3
    (SevenPointCertificate.fast_of_group _ _ fast3)

/-! Shift 7. -/
private def E4 : List Nat := [0, 1, 2, 6, 8, 9, 10, 13, 20]
private def I4 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (4, 10), (6, 8), (7, 9), (8, 13), (10, 11), (14, 2)]
private def A4 : List (List Int) := [
  [], [-1576, 19180], [12793, -1345], [659, 597],
  [1405610, -379784, -112893], [-53285, 797532], [-1135802, -463730, 144299], [25, 794],
  [12269, -3783], [], [3016, -568], [14413, -502],
  [], [-37839, 558218], [-395915, 778967, -1135752], [3921, -10602],
  [1362, -4209], [-9509, -1243], [], [],
  [13875, 2012], [1957032, -520180, -147155], [-360617, 712424, -1032854], [1026, 1237],
  [-36754, 43176, -6775], [-799953, -319357, 103653], [], [],
  [], [], [-3603, 2103, -3463], [-3369, 10488],
  [-502408, -222267, 49600], [10883, 12555], [-1123, -13226], [-4103, 34970],
  [], [], [], [],
  [-2979, 4036], [-2189, 2412, -550], [], [169, 917],
  [18461, -2822], [], [], [],
  [], [], [35, -480], [-3351, -42840],
  [], [-4496, -1460], [], [],
  [], [], [], [],
  [14204, -2220], [], [-519224, 1034058, -1483036], [],
  [], [], [], [],
  [], [], [-16940, -2248], [2270072, -606097, -174949],
  [], [], [], [],
  [], [], [], [],
  []]
private def B4 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [72455, -816386, -2339765], [222699, 2860240, 126271], [], [],
  [], [], [], [],
  [], [269491, -1194522, -2738522, -890466], [-841191, 336686, -3211808, -558361], [164516, 2142507, 94192],
  [], [], [], [],
  [], [], [292555, -385746, -1805614, 1553404, -1623701], [270437, -1215498, -2786866, -899912],
  [84032, -845645, -2430842], [1417669, 1507442, -1323696, 572167], [], [],
  [-865041, 349264, -3290007, -572725], [], [], [-1081184, 2191481],
  [-2236838, -2693720], [289944, -374071, -1750081, 1501687, -1575664], [250299, -1040609, -2415361, -794335], [-836554, 334482, -3202345, -556228],
  [], [], [], [],
  [-171808, 1933135, 738785], [1312531, 1390838, -1221502, 527167], [-1998337, -2409060], [279146, -364335, -1689838, 1460101, -1514156],
  [], [221321, 2868863, 126904], [], [],
  [], [182684, -872631], [-479062, -1374164], [196162, -905424],
  [-180135, 1977049, 768366], [1357610, 1436008, -1265045, 545744], [292841, -374487, -1745046, 1498856, -1567769], [293143, -1215958, -2822670, -929679],
  [], [-789757, 319614, -3011332, -523749], [], [-185799, 2122741, 803721],
  [1233986, -231269], [-921919, 1867989], [302751, -404349, -1909474, 1639663, -1722675], [75846, -766185, -2198440],
  [1377103, 1464006, -1282767, 561443], [], [], [],
  [], [], [], [],
  [], [], [-478260, -1355261], [1087855, -204583],
  []]
private def w4 : List Nat := [45000, 78765, 62756, 69364, 48038, 89669, 101781, 94067, 89267, 0, 44999, 96867, 86844, 78311, 60748, 115707, 112118, 71039, 0, 0, 44999, 67580, 73425, 82546, 97325, 94540, 77279, 0, 0, 0, 44999, 63118, 58366, 90981, 72212, 90136, 0, 0, 0, 0, 44999, 78522, 80121, 92870, 98436, 0, 0, 0, 0, 0, 44999, 68009, 89997, 116025, 0, 0, 0, 0, 0, 0, 44998, 69658, 91981, 0, 0, 0, 0, 0, 0, 0, 44998, 86117, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index4 : shiftIndexOk points E4 I4 7 = true := by decide
private def lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 5 = true := by decide
private def D4 : List ((Nat × Nat) × (Nat × Nat) × Int) := [
  ((0, 2), (1, 1), 1823342121850), ((0, 5), (1, 4), -3677451178180), ((1, 5), (2, 4), 181284377085),
  ((0, 3), (2, 5), -1607783522855), ((0, 4), (2, 3), -6881801361130), ((0, 4), (2, 3), -274067889070),
  ((0, 6), (2, 7), -655631690659), ((3, 3), (4, 5), -3694793510907), ((3, 6), (4, 7), -3432818279198),
  ((3, 7), (5, 6), -903694979480), ((0, 1), (3, 8), -1117622227754), ((0, 1), (3, 8), 774833219516),
  ((1, 7), (3, 4), 1244306688526), ((0, 4), (7, 8), 2055152843023), ((0, 6), (3, 5), -553281619021),
  ((1, 2), (4, 8), -912823569465), ((1, 5), (6, 8), 2389357143087), ((2, 6), (4, 5), -624502109469),
  ((0, 7), (5, 5), 2293438147509), ((0, 8), (6, 6), 5908350263940), ((1, 8), (7, 7), 6610124577419),
  ((2, 3), (7, 8), -2910542675886), ((2, 4), (6, 8), 868877621257), ((2, 6), (3, 3), 1923621218191),
  ((2, 7), (3, 5), 882556210649)]
private def moved4 : movedAt transfers 4 = D4 := by decide +kernel
private def movedOk4 : SevenPointCertificate.transferOk E4.length D4 = true := by decide +kernel
private def sameSum4 : (D4.all fun e => Nat.beq (SevenPointCertificate.sumOf E4 e.1)
    (SevenPointCertificate.sumOf E4 e.2.1)) = true := by decide +kernel
private def fast4 : SevenPointCertificate.groupRows E4
    (SevenPointCertificate.resT E4 A4 B4 w4 200000000 D4) = true := by decide +kernel
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRowT E4 A4 B4 w4 200000000 D4) = true :=
  SevenPointCertificate.shiftRowT_of_fast E4 A4 B4 w4 _ _ D4 lengths4 sameSum4
    (SevenPointCertificate.fast_of_group _ _ fast4)

/-! Shift 8. -/
private def E5 : List Nat := [0, 1, 3, 7, 8, 13, 17, 20]
private def I5 : List (Nat × Nat) := [(0, 6), (1, 7), (3, 4), (5, 8), (6, 9), (10, 12), (13, 14), (14, 3)]
private def A5 : List (List Int) := [
  [-8425, -2806], [-12784, 21386], [45015, 23771], [],
  [-18785, -28351, 4171], [], [], [-191372, -77602],
  [], [4420, 1261], [], [-28887, -44523, 9824],
  [-21839, 10995], [40095, 35444], [], [-33996, -35954],
  [], [], [-5467, 8794], [],
  [], [199, 16309], [2507102, 2002869, -120232], [],
  [], [], [], [23367, 20619],
  [], [1573450, 1255420, -80526], [], [-9087, -2074],
  [], [], [], [],
  [719, 6699], [], [-242795, -98074], [37679, 20031],
  [], [], [], [],
  [], [-6779, -6179], [-52794, -8847], [-26518, -49612, 11590],
  [], [], [], [],
  [], [], [-7855, 3760], [],
  [], [], [], [],
  [], [], [], [791609, 633407, -37229]]
private def B5 : List (List Int) := [
  [], [], [-842326, -2443162], [],
  [], [], [-32224, -547831, 2434770], [1047502, -255394, 2443015],
  [-2177394, 1283698], [], [], [],
  [], [], [1021647, 1327304], [1419624, 1827271, -2078120],
  [], [-918821, -2672336], [], [],
  [], [], [], [617374, -2051617, -347317],
  [-323479, -1771256], [1558983, 2015096, -2291081], [-1566951, 356574], [],
  [], [], [], [2674653, -342813, -1135807],
  [666358, -2218228, -374444], [-288426, -1583529], [1082854, -257199, 2527989], [-2440099, 1439873],
  [], [], [], [-39166, -538117, 2357066],
  [-40525, -468863, 2068208], [2070493, -267297, -877514], [-157380, -2828061], [1271358, 1646786, -1871597],
  [910706, -217746, 2123791], [], [], [],
  [], [], [], [-173468, -3042234],
  [945982, 1224261], [-1458265, 324513], [], [],
  [], [], [], [],
  [], [2100151, -266051, -904298], [621706, -2065021, -350664], []]
private def w5 : List Nat := [44999, 88052, 86594, 103790, 92470, 97505, 88853, 84132, 0, 44999, 80071, 61284, 107043, 94343, 105972, 71623, 0, 0, 44999, 107087, 81852, 79885, 68442, 96445, 0, 0, 0, 44995, 79863, 60552, 73573, 77192, 0, 0, 0, 0, 44999, 93063, 107688, 90756, 0, 0, 0, 0, 0, 44999, 108826, 93487, 0, 0, 0, 0, 0, 0, 44999, 96131, 0, 0, 0, 0, 0, 0, 0, 39853]
private def index5 : shiftIndexOk points E5 I5 8 = true := by decide
private def lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 3 = true := by decide
private def D5 : List ((Nat × Nat) × (Nat × Nat) × Int) := [
  ((0, 4), (1, 3), 2261147772551), ((0, 4), (1, 3), 3677451178180), ((0, 1), (2, 2), 696843673025),
  ((0, 2), (4, 7), 3529535735420), ((0, 4), (5, 7), 4671223208618), ((2, 5), (4, 4), 1588804176273),
  ((1, 1), (3, 7), -2656392830891), ((1, 5), (3, 3), -1590104524390), ((1, 3), (5, 7), 667363707072),
  ((0, 0), (5, 6), 2705756029955), ((0, 7), (4, 6), 4784682052129), ((1, 4), (6, 6), 5408360918757),
  ((1, 7), (5, 5), 2786550647588), ((2, 6), (3, 5), -1500589664503), ((3, 5), (7, 7), -779235811996)]
private def moved5 : movedAt transfers 5 = D5 := by decide +kernel
private def movedOk5 : SevenPointCertificate.transferOk E5.length D5 = true := by decide +kernel
private def sameSum5 : (D5.all fun e => Nat.beq (SevenPointCertificate.sumOf E5 e.1)
    (SevenPointCertificate.sumOf E5 e.2.1)) = true := by decide +kernel
private def fast5 : SevenPointCertificate.groupRows E5
    (SevenPointCertificate.resT E5 A5 B5 w5 200000000 D5) = true := by decide +kernel
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRowT E5 A5 B5 w5 200000000 D5) = true :=
  SevenPointCertificate.shiftRowT_of_fast E5 A5 B5 w5 _ _ D5 lengths5 sameSum5
    (SevenPointCertificate.fast_of_group _ _ fast5)

/-! Shift 9. -/
private def E6 : List Nat := [0, 2, 3, 6, 7, 9, 11, 13, 16]
private def I6 : List (Nat × Nat) := [(0, 7), (2, 4), (3, 5), (4, 8), (5, 9), (7, 10), (9, 11), (10, 13), (12, 14)]
private def A6 : List (List Int) := [
  [11805, -1563], [91572, -101588], [], [10475, 6902],
  [11130, -15615, -7736], [-1023578, -607494, 358639], [7975, -303763, -1545085], [-27355, -16038, 25787, 8072],
  [], [], [-10813, 7956], [-164, 506],
  [], [-1887932, -1121833, 645929], [-1991, 2695], [1310, -1194, 5942, 714],
  [-9569, 11944], [5457, -3390], [], [],
  [], [-1824174, -1081285, 636992], [], [17826, -32401, -13381],
  [9287, -1258], [11328, -334988, -1695862], [-443926, -2606860], [],
  [], [], [], [-41499, -28377, 39405, 31565],
  [-13855, 15730], [7682, 1372], [-331825, -1988073], [-34341, -24066],
  [], [], [], [],
  [-4341, 1587], [12902, -351545, -1786387], [-5185, 11814], [-8404, -4840],
  [], [], [], [],
  [], [], [-17380, -6959, 1657, 6578], [-17692, -27776],
  [-1989, -410], [], [], [],
  [], [], [], [],
  [-14105, -10137], [], [91057, -100110], [],
  [], [], [], [],
  [], [], [], [-20639, 11867],
  [], [], [], [],
  [], [], [], [],
  [5457, -4031, -4069]]
private def B6 : List (List Int) := [
  [], [], [1631806, -1040728, -1255971, 3056979, 845546], [],
  [], [], [], [],
  [1292380, 625357, -2223191], [1430253, -900549, -1089154, 2692980, 762794], [], [],
  [], [], [], [],
  [], [1010832, 1728604, 235679], [], [-416584, 1287018],
  [], [], [], [],
  [], [], [374638, -23931], [-108367, 1966017, 1923215],
  [-801515, -1370188, -341981, 1479543, 2140741], [2641078, -923123], [], [],
  [1850888, -1172048, -1419626, 3480825, 972496], [], [], [],
  [2577533, 179304, -864681, -638140], [-1483277, 2446468, 815163], [-798053, -1321027, -327058, 1438737, 2069346], [-403673, 1256825],
  [], [], [], [],
  [], [-688814, -1196322, -303463, 1283279, 1882215], [2788996, 192752, -933714, -685688], [-105142, 1990117, 1911847],
  [], [1651401, -1039102, -1265081, 3105202, 883706], [], [],
  [], [], [840257, 1416903, 198394], [1302036, 627916, -2239559],
  [-1319613, 22617], [-1284493, 2112466, 712617], [-713459, -1200552, -292432, 1300257, 1874182], [2709034, 190472, -900467, -655658],
  [], [], [], [-1363128, 21002],
  [977592, 1666027, 228849], [1728238, 1523071], [2671283, 184162, -890420, -661438], [-93615, 1753637, 1698389],
  [-781740, -1330698, -346535, 1443229, 2078230], [1621419, -1030797, -1257752, 3047847, 844589], [], [],
  [], [], [], [1733283, 1521218],
  [1413440, 682641, -2431811], [622117, -38804], [-1169368, 1928715, 643112], [2453900, -849706],
  []]
private def w6 : List Nat := [44999, 60522, 43082, 82120, 80844, 76336, 93836, 110698, 84980, 0, 44999, 110850, 72956, 49550, 74211, 84473, 101080, 99672, 0, 0, 45000, 56350, 75794, 81858, 111290, 78525, 84331, 0, 0, 0, 45000, 111261, 20614, 86898, 57687, 93399, 0, 0, 0, 0, 44999, 24272, 83803, 90156, 78112, 0, 0, 0, 0, 0, 44997, 76915, 75480, 118057, 0, 0, 0, 0, 0, 0, 44998, 43619, 92403, 0, 0, 0, 0, 0, 0, 0, 45000, 86279, 0, 0, 0, 0, 0, 0, 0, 0, 44999]
private def index6 : shiftIndexOk points E6 I6 9 = true := by decide
private def lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 5 = true := by decide
private def D6 : List ((Nat × Nat) × (Nat × Nat) × Int) := [
  ((1, 4), (2, 3), 25728073892), ((0, 0), (1, 2), -5516427505615), ((0, 5), (1, 4), -10633493498287),
  ((0, 5), (1, 4), 1607783522855), ((0, 3), (1, 5), -7587580334803), ((0, 7), (1, 6), -696818402209),
  ((0, 4), (2, 5), -7576240524042), ((0, 5), (2, 3), -10931464353822), ((0, 5), (2, 3), -908115059865),
  ((0, 6), (2, 7), -3851038385541), ((3, 4), (5, 5), -9739637032551), ((4, 7), (5, 6), -7578906441009),
  ((3, 6), (5, 7), -10835949794942), ((3, 6), (5, 7), 903694979480), ((1, 6), (3, 4), 92759163863),
  ((1, 8), (4, 6), 1307615867848), ((3, 8), (6, 6), 1964589220850), ((0, 7), (3, 4), 609305238777),
  ((0, 7), (3, 4), 553281619021), ((2, 7), (4, 5), -2766318525084), ((0, 6), (4, 5), -2293438147509),
  ((1, 7), (3, 5), -1923621218191), ((1, 6), (5, 5), -882556210649), ((2, 8), (3, 7), -1907706747600),
  ((0, 1), (6, 8), 5581747232493), ((0, 4), (8, 8), 339868597803), ((1, 1), (7, 8), 4077665300318),
  ((2, 5), (8, 8), 7765720380628)]
private def moved6 : movedAt transfers 6 = D6 := by decide +kernel
private def movedOk6 : SevenPointCertificate.transferOk E6.length D6 = true := by decide +kernel
private def sameSum6 : (D6.all fun e => Nat.beq (SevenPointCertificate.sumOf E6 e.1)
    (SevenPointCertificate.sumOf E6 e.2.1)) = true := by decide +kernel
private def fast6 : SevenPointCertificate.groupRows E6
    (SevenPointCertificate.resT E6 A6 B6 w6 200000000 D6) = true := by decide +kernel
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRowT E6 A6 B6 w6 200000000 D6) = true :=
  SevenPointCertificate.shiftRowT_of_fast E6 A6 B6 w6 _ _ D6 lengths6 sameSum6
    (SevenPointCertificate.fast_of_group _ _ fast6)

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 3, 6, 7, 10, 15, 16, 17]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (3, 10), (4, 12), (5, 13), (8, 14), (11, 0), (12, 1), (13, 2)]
private def A7 : List (List Int) := [
  [-4407, 451], [2725, -13705, 7067], [], [-2706, -1519],
  [-7299, -14802, -2919, -3416], [], [-23475, -22334], [-913467, 1623664, 231120],
  [690900, 507433, -2083119], [], [-4440, -3757], [],
  [-8868, -35202, -490, -604], [6601, -4327], [], [-768802, 1393931, 207607],
  [379331, 271810, -1146611], [1605, -5630], [], [],
  [1536, -7755, 1468], [-507, -298], [23569, -6512], [1697471, 1977821],
  [-13496, -5717], [], [3977, 6103], [],
  [], [], [], [1300873, 1509632],
  [-861509, 1533135, 220722], [], [-485, -220], [-5419, -6442],
  [], [], [], [],
  [], [670542, 482281, -2013272], [417, 352], [-6702, -11355],
  [], [], [], [],
  [], [], [], [24187, 16991],
  [3018, -24994, -590], [-3166, -3726], [], [],
  [], [], [], [],
  [10089, -3992], [16870, 23617], [-3219, -1706, 706, -1917], [],
  [], [], [], [],
  [], [], [4137, -2486, -5139, -2580], [-731, 3821],
  [], [], [], [],
  [], [], [], [],
  [11873, -1122]]
private def B7 : List (List Int) := [
  [], [], [-3135344, -373687, 2932956], [],
  [], [], [-334266, 1876265, 304979, 1757109, 590734], [1753820, 564636, 852736, -1112973, 707800],
  [2991717, -648292, 799985], [-87723, 785171, -38064, -940837], [], [],
  [], [], [], [-1828624, -216792, 787476],
  [-335954, 1878982, 304361, 1765642, 586924], [1524693, 500437, 724883, -950985, 610211], [], [-2865395, -343419, 2681724],
  [], [], [], [],
  [2315184, -494590, 615884], [576992, -319966], [-2245018, -288163, 986900], [-2053539, 1240153, 1765556],
  [-747859, -1714503], [-503201, -920061], [], [],
  [], [], [], [],
  [1810328, -2143627], [-2362725, 1428958, 2020791], [-2143000, -1273442], [-92986, 799885, -46744, -968964],
  [], [], [], [],
  [], [-377170, 2100952, 341050, 1958620, 654374], [1745744, 568029, 830402, -1093622, 690343], [331844, -180248],
  [-2150097, -1268596], [-537405, -982714], [], [],
  [], [], [], [],
  [], [1744155, 544069, 844600, -1100444, 693475], [2553949, -558101, 682761], [-721400, -1655798],
  [], [], [], [],
  [], [], [-374916, 2092766, 340719, 1956129, 654589], [1999552, 641965, 955727, -1237657, 795122],
  [-2393901, 1443021, 2066545], [-97724, 809331, -47534, -969700], [], [],
  [], [], [], [-2170806, -280871, 955085],
  [-385889, 2165059, 352003, 2021466, 679363], [1789773, -2121759], [-2887243, -345004, 2701903], [-96485, 842737, -49538, -1023809],
  []]
private def w7 : List Nat := [44999, 112444, 27138, 75639, 80636, 75315, 84187, 73071, 44575, 0, 44999, 42399, 102499, 61459, 91337, 87059, 76347, 98113, 0, 0, 44999, 114501, 88926, 85320, 90078, 117823, 89514, 0, 0, 0, 45000, 92195, 73131, 91283, 75543, 91482, 0, 0, 0, 0, 45000, 90049, 83498, 82560, 72459, 0, 0, 0, 0, 0, 45000, 103685, 59578, 81474, 0, 0, 0, 0, 0, 0, 44999, 111960, 41222, 0, 0, 0, 0, 0, 0, 0, 44999, 111149, 0, 0, 0, 0, 0, 0, 0, 0, 44999]
private def index7 : shiftIndexOk points E7 I7 10 = true := by decide
private def lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 5 = true := by decide
private def D7 : List ((Nat × Nat) × (Nat × Nat) × Int) := [
  ((0, 7), (1, 6), 4248561980240), ((0, 8), (1, 7), 6511124452129), ((3, 7), (4, 6), 7844336921787),
  ((6, 8), (7, 7), 6313383445665), ((0, 4), (1, 3), 6666848854718), ((0, 4), (1, 3), -2408950683302),
  ((3, 8), (4, 7), 5127948522779), ((1, 8), (2, 6), -4582266523791), ((0, 6), (2, 8), -8845468510079),
  ((0, 1), (2, 2), -8977831815305), ((1, 6), (3, 5), 4038928195235), ((0, 7), (3, 5), -6595474885718),
  ((1, 7), (4, 5), -5139521753069), ((0, 8), (4, 5), -5908350263940), ((2, 5), (3, 4), 1500589664503),
  ((2, 5), (3, 4), 1907706747600), ((0, 1), (5, 7), 2182838204998), ((0, 3), (6, 7), 2218482507913),
  ((0, 4), (6, 8), -800583292143), ((0, 4), (7, 7), 1375389750857), ((1, 1), (5, 8), 2990768256104),
  ((1, 3), (6, 8), 6203844365199), ((1, 4), (7, 8), 2002276146018), ((2, 2), (5, 7), 7750657837186),
  ((2, 3), (8, 8), 2102997124274), ((2, 4), (6, 6), 1390341605525)]
private def moved7 : movedAt transfers 7 = D7 := by decide +kernel
private def movedOk7 : SevenPointCertificate.transferOk E7.length D7 = true := by decide +kernel
private def sameSum7 : (D7.all fun e => Nat.beq (SevenPointCertificate.sumOf E7 e.1)
    (SevenPointCertificate.sumOf E7 e.2.1)) = true := by decide +kernel
private def fast7 : SevenPointCertificate.groupRows E7
    (SevenPointCertificate.resT E7 A7 B7 w7 200000000 D7) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRowT E7 A7 B7 w7 200000000 D7) = true :=
  SevenPointCertificate.shiftRowT_of_fast E7 A7 B7 w7 _ _ D7 lengths7 sameSum7
    (SevenPointCertificate.fast_of_group _ _ fast7)

/-! Shift 11. -/
private def E8 : List Nat := [0, 2, 6, 9, 15, 16, 17, 20]
private def I8 : List (Nat × Nat) := [(0, 9), (2, 10), (4, 13), (7, 11), (11, 1), (12, 2), (13, 3), (14, 4)]
private def A8 : List (List Int) := [
  [], [], [-1790926, -1254160, 1116624], [-2088, 3529],
  [10320, 21170], [], [-2476560, 229425], [2056246, 1375857],
  [], [-1004, 520], [417175, -194511], [-2299987, -1608085, 1447325],
  [-1593940, 143357], [], [], [-31325, 404848],
  [], [], [-5516, 1101], [-3567, -20199],
  [42356, -18874], [-29727, 361648], [], [],
  [], [], [], [],
  [], [1341542, 884645], [48099, -21652], [-4978, 1832],
  [], [], [], [],
  [], [-2295596, -1608130, 1442054], [4251, -9489], [259, 7511],
  [], [], [], [],
  [], [320, -2331], [502356, -233649], [],
  [], [], [], [],
  [], [], [-3547, 5583], [906, 460],
  [], [], [], [],
  [], [], [], [-3061, -6211]]
private def B8 : List (List Int) := [
  [], [], [], [],
  [-1784946, -1416067, 1132406], [-1255452, 1527654, -715890], [-1223180, -1364337], [-1651989, -43171],
  [-1673147, -759428, -1829284], [], [], [],
  [-1998130, 1196083], [-1679519, -2394022, -533842, 704466], [-2135740, -1737156, 1404464], [-111831, 2440831],
  [], [-1409217, -1014481, -2798091], [], [-1984742, -890901, -2145372],
  [], [], [], [-1556559, -2218554, -494602, 661006],
  [-1202361, -858574, -2360546], [-94316, 2080810], [], [],
  [], [], [], [-1480172, 1788925, -827495],
  [], [], [-1441280, 1743849, -805977], [-1447867, -2064505, -459895, 611824],
  [], [], [], [],
  [], [], [-2059347, -1677871, 1358644], [-1976032, 1174843],
  [-704590, -1669574], [], [], [],
  [], [], [-1551603, -2214701, -493909, 646168], [-1339994, -1497961],
  [-1988147, -890687, -2146095], [-823355, -1951132], [], [],
  [], [], [], [],
  [-1787887, -46917], [-1460257, -1054523, -2911798], [], []]
private def w8 : List Nat := [45000, 86387, 89864, 81224, 87629, 97888, 72282, 75739, 0, 44999, 64718, 48453, 80078, 73333, 72241, 89324, 0, 0, 44999, 73320, 91149, 74831, 80130, 79867, 0, 0, 0, 45000, 85278, 80663, 99788, 89620, 0, 0, 0, 0, 45000, 53903, 73240, 104006, 0, 0, 0, 0, 0, 44999, 96041, 61385, 0, 0, 0, 0, 0, 0, 44999, 119999, 0, 0, 0, 0, 0, 0, 0, 44999]
private def index8 : shiftIndexOk points E8 I8 11 = true := by decide
private def lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 4 = true := by decide
private def D8 : List ((Nat × Nat) × (Nat × Nat) × Int) := [
  ((4, 6), (5, 5), 4162290084910), ((0, 6), (1, 4), -8353868696084), ((0, 6), (1, 4), 4582266523791),
  ((0, 2), (1, 3), -9541092139446), ((0, 2), (1, 3), 696818402209), ((2, 4), (3, 6), -787355431123),
  ((0, 4), (7, 7), 5044567574656), ((1, 1), (3, 7), 2910542675886), ((0, 7), (3, 5), -2693799331028),
  ((1, 7), (2, 5), -4077665300318), ((0, 2), (4, 5), -4379111182811), ((1, 2), (5, 6), -2102997124274),
  ((0, 3), (6, 6), 4317195413680), ((1, 3), (4, 5), -7357261051638), ((2, 3), (4, 7), 2614462771285)]
private def moved8 : movedAt transfers 8 = D8 := by decide +kernel
private def movedOk8 : SevenPointCertificate.transferOk E8.length D8 = true := by decide +kernel
private def sameSum8 : (D8.all fun e => Nat.beq (SevenPointCertificate.sumOf E8 e.1)
    (SevenPointCertificate.sumOf E8 e.2.1)) = true := by decide +kernel
private def fast8 : SevenPointCertificate.groupRows E8
    (SevenPointCertificate.resT E8 A8 B8 w8 200000000 D8) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRowT E8 A8 B8 w8 200000000 D8) = true :=
  SevenPointCertificate.shiftRowT_of_fast E8 A8 B8 w8 _ _ D8 lengths8 sameSum8
    (SevenPointCertificate.fast_of_group _ _ fast8)

/-! Shift 12. -/
private def E9 : List Nat := [1, 3, 8, 9, 13, 15, 16, 20]
private def I9 : List (Nat × Nat) := [(1, 10), (3, 8), (6, 11), (7, 12), (10, 14), (11, 2), (12, 3), (14, 5)]
private def A9 : List (List Int) := [
  [], [-3935161, -108918, 465836], [], [13275, 177],
  [], [143698, -96654], [-290960, 1873623], [7822, 7266],
  [], [], [3044, -2448], [-5954, 952],
  [102929, 274382, -249309], [], [], [2029, 1409],
  [], [], [24915, 61294, -56318], [],
  [168267, -112821], [-15527, -12037], [-390144, -56399], [-5992, -4014],
  [], [], [], [],
  [-285365, 1868203], [-364627, -53914], [], [-3967339, -113025, 470625],
  [], [], [], [],
  [-3137, 4029], [60, -43], [-3791690, -105463, 450123], [],
  [], [], [], [],
  [], [18525, 775], [3787, -125], [],
  [], [], [], [],
  [], [], [10036, -1476], [97130, 265707, -240021],
  [], [], [], [],
  [], [], [], []]
private def B9 : List (List Int) := [
  [], [], [], [],
  [], [609732, -529460], [674558, -746037], [275538, 316674],
  [], [], [], [],
  [], [2139785, 1673947, -1138461], [425404, -1234223, 1862048, 901553, 1065638], [-268045, 2998648, 1070829],
  [3318944, -2005301], [757143, 171587, -279683], [], [],
  [], [], [], [2246668, 1758937, -1194418],
  [-206335, 2320300, 839055], [248324, 289713], [-2244026, -1029907], [],
  [], [], [], [],
  [476250, -1405313, 2091560, 1018031, 1198048], [390859, -427284], [688160, 155436, -253072], [-838814, 407545],
  [], [], [], [],
  [], [], [491350, -1446870, 2157630, 1050366, 1235367], [602385, -519779],
  [2922713, -1767945], [], [], [],
  [], [], [2036103, 1593491, -1080309], [471113, -1396403, 2087866, 1014379, 1195483],
  [-198536, 2342921, 843101], [-2005811, -920138], [], [],
  [], [], [], [],
  [414945, -1246269, 1848585, 899254, 1059294], [724750, 162667, -266725], [-505951, 247124], []]
private def w9 : List Nat := [45000, 41428, 44816, 89347, 74759, 116589, 96966, 119118, 0, 45000, 116595, 119271, 117583, 76615, 84400, 68947, 0, 0, 44962, 89518, 116985, 71899, 79963, 72159, 0, 0, 0, 45000, 97793, 116155, 75053, 40129, 0, 0, 0, 0, 44999, 61660, 15849, 84633, 0, 0, 0, 0, 0, 44998, 95650, 116885, 0, 0, 0, 0, 0, 0, 44999, 117726, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index9 : shiftIndexOk points E9 I9 12 = true := by decide
private def lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private def D9 : List ((Nat × Nat) × (Nat × Nat) × Int) := [
  ((2, 6), (3, 5), 1106888852767), ((1, 7), (2, 5), 6237246973045), ((2, 7), (4, 5), 7159674327994),
  ((1, 4), (2, 2), 7348089663927), ((0, 1), (3, 7), -7248014789527), ((0, 1), (3, 7), -667363707072),
  ((0, 5), (2, 4), -6610124577419), ((0, 6), (3, 4), -2786550647588), ((1, 4), (6, 7), 779235811996),
  ((3, 7), (4, 6), -7765720380628), ((0, 1), (4, 6), -7750657837186), ((0, 3), (5, 5), 7357261051638),
  ((1, 2), (5, 6), -529951386103), ((2, 2), (6, 7), -699861990519)]
private def moved9 : movedAt transfers 9 = D9 := by decide +kernel
private def movedOk9 : SevenPointCertificate.transferOk E9.length D9 = true := by decide +kernel
private def sameSum9 : (D9.all fun e => Nat.beq (SevenPointCertificate.sumOf E9 e.1)
    (SevenPointCertificate.sumOf E9 e.2.1)) = true := by decide +kernel
private def fast9 : SevenPointCertificate.groupRows E9
    (SevenPointCertificate.resT E9 A9 B9 w9 200000000 D9) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRowT E9 A9 B9 w9 200000000 D9) = true :=
  SevenPointCertificate.shiftRowT_of_fast E9 A9 B9 w9 _ _ D9 lengths9 sameSum9
    (SevenPointCertificate.fast_of_group _ _ fast9)

/-! Shift 13. -/
private def E10 : List Nat := [0, 2, 3, 7, 8, 9, 15, 17, 20]
private def I10 : List (Nat × Nat) := [(0, 10), (2, 8), (3, 9), (5, 11), (6, 12), (7, 13), (11, 3), (13, 0), (14, 6)]
private def A10 : List (List Int) := [
  [4047, -5207], [9217, -2105], [-3314, 2930], [-162078, -1477550, -1137890],
  [], [-42573, 15334, -32777], [57277, 74616, 122087], [-17627, 5518],
  [-8003, 8389], [], [2190, 8421], [2076, -2014],
  [-13005, -93, -14395], [-258103, -265205, -814027], [-23177, -1309], [-49906, -11487],
  [], [-8972, 1484], [], [],
  [], [-345961, -383417, -1143681], [-6158, -2115], [-207153, -1871661, -1449969],
  [], [132688, 167476, 282072], [1122, 5703], [],
  [], [], [], [-4401, -11441],
  [-231, -1687], [-13116, 2210], [309, -2228], [9022, 3311],
  [], [], [], [],
  [-988, 1275], [-82404, 33270], [2260, -7618], [-10566, 11483],
  [-3381, -1591], [], [], [],
  [], [], [], [-8101, -11718],
  [], [-7443, -9905], [], [],
  [], [], [], [],
  [-122899, -145129, -392179], [-239170, -2183490, -1682591], [-4343, -10582], [],
  [], [], [], [],
  [], [], [482, -8841, -5962], [-64827, 26057],
  [], [], [], [],
  [], [], [], [],
  [40056, 51394, 86683]]
private def B10 : List (List Int) := [
  [], [], [-312301, 1967760, -1581055, 530494], [],
  [], [], [-1333989, 198598, 1795403], [-768146, 1634010, 257933, -1113242, 1330104],
  [-3252591, 215932, 694356, 472921], [-306381, 1951143, -1566188, 527027], [], [],
  [], [], [], [659341, 280592, 2632570],
  [-1723795, 253753, 2326846], [-784514, 251727, 2813652], [], [-1012686, -2478471, -2564319],
  [], [], [], [],
  [-875035, 1809858, 329119, -1263465, 1487277], [-1849034, 961606], [-786951, -965849, -3288482], [-848509, 273217, 3069700],
  [-2974805, 190718, 628465, 436350], [-2400995, -95964], [], [],
  [], [], [], [698382, 294220, 2761729],
  [-704643, -849672, -2889597], [379125, -1692516], [-3268201, 214073, 684394, 479833], [-954451, -2362065, -2447311],
  [], [], [], [],
  [-921749, 1907765, 349250, -1337751, 1570635], [-2503322, -99492], [-802078, 262586, 2904992], [373384, -1660750],
  [-286893, 1871808, -1494726, 504318], [-1046319, -2570794, -2657652], [], [],
  [], [1845328, -666883], [], [],
  [], [-815159, 1698131, 299860, -1182620, 1394328], [640586, 268941, 2500510], [-2031381, 1056585],
  [], [], [], [],
  [], [], [-1465787, 209687, 1985267], [2082409, -751916],
  [-994271, 2027019, 391862, -1432681, 1675096], [-275644, 1786485, -1426911, 480342], [], [],
  [], [], [], [],
  [], [], [-3142878, 207591, 664857, 456718], [-807031, -998376, -3389691],
  []]
private def w10 : List Nat := [44999, 86841, 86246, 51390, 72158, 88601, 94669, 88323, 63340, 0, 44999, 51279, 72642, 100960, 74241, 82767, 77749, 77022, 0, 0, 45000, 83256, 62871, 77270, 80210, 97655, 58168, 0, 0, 0, 45000, 57600, 89627, 85095, 89331, 78992, 0, 0, 0, 0, 44999, 46126, 86323, 95489, 75661, 0, 0, 0, 0, 0, 45000, 93784, 69452, 100749, 0, 0, 0, 0, 0, 0, 44050, 54048, 67142, 0, 0, 0, 0, 0, 0, 0, 44999, 54285, 0, 0, 0, 0, 0, 0, 0, 0, 44941]
private def index10 : shiftIndexOk points E10 I10 13 = true := by decide
private def lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 5 = true := by decide
private def D10 : List ((Nat × Nat) × (Nat × Nat) × Int) := [
  ((1, 4), (2, 3), -8137930289898), ((1, 4), (2, 3), -483175505153), ((1, 5), (2, 4), -4817229569651),
  ((1, 5), (2, 4), 3618380661377), ((3, 5), (4, 4), -5575143307314), ((0, 7), (1, 6), -5431936731364),
  ((0, 7), (1, 6), 8845468510079), ((0, 0), (1, 2), 1309101676397), ((0, 5), (1, 3), -673293931240),
  ((0, 5), (1, 3), 655631690659), ((0, 6), (2, 7), 2734017128717), ((3, 7), (5, 6), 1801764229050),
  ((0, 3), (2, 5), -4723650547814), ((0, 3), (2, 5), 3851038385541), ((1, 8), (3, 6), 4417483903150),
  ((1, 8), (3, 6), -6237246973045), ((0, 1), (3, 8), -1676175830600), ((0, 1), (3, 8), -2055152843023),
  ((2, 8), (4, 6), -3390591247999), ((0, 2), (4, 8), -1584826969446), ((0, 2), (4, 8), -4671223208618),
  ((0, 6), (8, 8), -2961674105467), ((1, 1), (5, 8), -868877621257), ((0, 8), (4, 7), -2705756029955),
  ((2, 7), (8, 8), -4784682052129), ((1, 3), (7, 7), 800583292143), ((0, 3), (6, 7), -1390341605525),
  ((2, 5), (6, 7), -4317195413680), ((1, 4), (6, 6), 529951386103), ((3, 4), (6, 8), 699861990519),
  ((4, 5), (7, 8), 2181686594117)]
private def moved10 : movedAt transfers 10 = D10 := by decide +kernel
private def movedOk10 : SevenPointCertificate.transferOk E10.length D10 = true := by decide +kernel
private def sameSum10 : (D10.all fun e => Nat.beq (SevenPointCertificate.sumOf E10 e.1)
    (SevenPointCertificate.sumOf E10 e.2.1)) = true := by decide +kernel
private def fast10 : SevenPointCertificate.groupRows E10
    (SevenPointCertificate.resT E10 A10 B10 w10 200000000 D10) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRowT E10 A10 B10 w10 200000000 D10) = true :=
  SevenPointCertificate.shiftRowT_of_fast E10 A10 B10 w10 _ _ D10 lengths10 sameSum10
    (SevenPointCertificate.fast_of_group _ _ fast10)

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 6, 7, 8, 11, 16, 17, 20]
private def I11 : List (Nat × Nat) := [(1, 8), (2, 9), (4, 11), (5, 12), (6, 13), (9, 14), (12, 0), (13, 1), (14, 7)]
private def A11 : List (List Int) := [
  [-4962, 1295, 2056], [-1353751, -83225, -904388], [-12799, 1561], [-706, -2366, -3064],
  [-4740, 3063, -11444], [3217, -4709, -5048], [24810, -21875], [11482, -10056, -6258],
  [], [], [], [-73, 1122, 1021],
  [632, 4567, 15705], [], [22180, 5135], [-790, -1871, -1308],
  [-36124, 44878], [-589338, 815363, -146651], [], [],
  [5588, -4632, -6319], [10314, 917], [-419470, -369050], [21027, -21505],
  [-455842, 607668, -112416], [-780, 274], [], [],
  [], [], [-25125, -16564], [],
  [7762, -25215, -11387], [448, 12323], [3392, -4887], [9199, -2464, -14406],
  [], [], [], [],
  [-13807, -3716], [-44084, 55580], [5752, -4700], [],
  [-2048342, -132988, -1360251], [], [], [],
  [], [], [-176691, 242091, -44447], [16660, -4450, -28483],
  [-1862206, -120888, -1236787], [], [], [],
  [], [], [], [],
  [-10345, 1847], [14207, 13678, 40650], [-7958, -2498], [],
  [], [], [], [],
  [], [], [-19280, 13242, 10224], [6848, -4787, -5780],
  [], [], [], [],
  [], [], [], [],
  []]
private def B11 : List (List Int) := [
  [], [], [], [],
  [], [], [-813968, -1376385, -1960007, 1631600, 1132899], [-40001, -1027211, 479649, -1332048, 1800256],
  [-1112721, 1399503, -1167320, -2783021], [34878, 2933599, -668852, 1017774], [], [],
  [], [], [], [2507960, 429105, -1186153],
  [-680136, -1183491, -1684666, 1415303, 982562], [-1602848, 1988091], [1697732, 1666599, -1448570, -2547848], [846255, 2860105, 100087],
  [], [], [], [],
  [], [], [2951013, 496730, -1394563], [-921515, 1160674, -970901, -2311946],
  [1761712, 1726131, -1501266, -2649472], [37868, 2749078, -621444, 960243], [], [],
  [], [], [], [],
  [-1656405, 2043155], [-1042769, 1311736, -1100867, -2624941], [], [32472, 2908737, -660511, 1013312],
  [], [], [], [],
  [-2343718, 1879737], [-782136, -1345876, -1910796, 1621856, 1149716], [-46335, -1071316, 503354, -1391000, 1875093], [1624886, 1595204, -1385432, -2441267],
  [919370, 3105192, 108329], [2371625, 630910], [], [],
  [], [], [], [],
  [-790212, -1352866, -1916980, 1626480, 1149279], [-38427, -936552, 439162, -1221815, 1643763], [-2641305, 2123219], [1804301, 1756912, -1528756, -2712003],
  [], [], [], [],
  [], [2873257, 485791, -1358160], [-876189, -1535611, -2186901, 1856217, 1300122], [-52420, -1304088, 603576, -1690552, 2286849],
  [-1135689, 1427899, -1186196, -2830961], [34468, 2998284, -681532, 1045949], [], [],
  [], [], [], [],
  [], [-47642, -1200732, 562549, -1561022, 2105947], [840581, 2838290, 98529], [2573605, 679991],
  []]
private def w11 : List Nat := [44999, 56260, 48750, 77579, 85408, 69867, 68273, 88488, 58477, 0, 45000, 75468, 43215, 65448, 85726, 80595, 81634, 82223, 0, 0, 44999, 75663, 118439, 54674, 66572, 68318, 65499, 0, 0, 0, 44995, 70375, 67499, 93667, 54778, 119998, 0, 0, 0, 0, 44998, 89861, 62576, 69223, 44549, 0, 0, 0, 0, 0, 44540, 39822, 31189, 76838, 0, 0, 0, 0, 0, 0, 44999, 67242, 76138, 0, 0, 0, 0, 0, 0, 0, 44996, 84570, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index11 : shiftIndexOk points E11 I11 14 = true := by decide
private def lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 5 = true := by decide
private def D11 : List ((Nat × Nat) × (Nat × Nat) × Int) := [
  ((0, 7), (1, 6), 3286899591730), ((0, 7), (1, 6), -6511124452129), ((2, 7), (3, 6), 2697217713139),
  ((2, 7), (3, 6), -7844336921787), ((3, 7), (4, 6), -1545417294113), ((0, 3), (1, 2), -5802363742983),
  ((0, 3), (1, 2), -2449430608188), ((0, 4), (1, 3), 1486708960515), ((0, 4), (1, 3), -5114829031065),
  ((2, 4), (3, 3), -1397718774621), ((0, 5), (2, 2), -5644131095073), ((0, 6), (2, 5), -5138695007334),
  ((0, 6), (2, 5), -4038928195235), ((1, 5), (2, 3), -6526738577348), ((1, 5), (2, 3), -1307615867848),
  ((1, 6), (3, 5), -5699750010585), ((2, 6), (5, 5), -6705778005426), ((0, 0), (3, 8), -2217225555883),
  ((0, 7), (3, 5), -10976572793140), ((0, 7), (3, 5), 5139521753069), ((0, 1), (4, 8), -3928215644748),
  ((0, 1), (4, 8), -2389357143087), ((1, 7), (4, 5), -4141265997439), ((0, 5), (7, 8), -3901154975762),
  ((4, 8), (5, 7), -5408360918757), ((1, 8), (2, 6), -5581747232493), ((1, 8), (2, 6), 2693799331028),
  ((3, 8), (5, 6), -339868597803), ((0, 0), (5, 6), -2182838204998), ((0, 2), (6, 6), -2218482507913),
  ((0, 3), (6, 7), -1375389750857), ((0, 1), (5, 7), -2990768256104), ((1, 2), (6, 7), -6203844365199),
  ((1, 2), (6, 7), 4379111182811), ((1, 3), (7, 7), -2002276146018), ((2, 2), (7, 8), -2614462771285),
  ((4, 4), (6, 8), -2181686594117)]
private def moved11 : movedAt transfers 11 = D11 := by decide +kernel
private def movedOk11 : SevenPointCertificate.transferOk E11.length D11 = true := by decide +kernel
private def sameSum11 : (D11.all fun e => Nat.beq (SevenPointCertificate.sumOf E11 e.1)
    (SevenPointCertificate.sumOf E11 e.2.1)) = true := by decide +kernel
private def fast11 : SevenPointCertificate.groupRows E11
    (SevenPointCertificate.resT E11 A11 B11 w11 200000000 D11) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRowT E11 A11 B11 w11 200000000 D11) = true :=
  SevenPointCertificate.shiftRowT_of_fast E11 A11 B11 w11 _ _ D11 lengths11 sameSum11
    (SevenPointCertificate.fast_of_group _ _ fast11)
private def Is : List (List (Nat × Nat)) := [I0, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11]

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I0 w0 ++ shiftHits I1 w1 ++ shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (51636307, [921001, 1219770, 1465052, 1110871, 1218800, 962015, 1117859, 1390819, 1283344, 1515017, 1295437, 1235638, 1343258, 1014840, 1249288, 1143189, 1197295, 1378812, 1350377, 1311208, 1309528, 1390577, 1411942, 1504581, 1256527, 1482291, 1375382, 1349548, 1217669, 1373100, 1413823, 1433135, 1579514, 1261733, 1272591, 1251770, 1190224, 1138171, 1116527, 1583784]),
  (52626272, [1230810, 1629374, 1899644, 1595104, 699014, 1227942, 1147340, 1513614, 669013, 969589, 985090, 1518331, 1350112, 2073641, 796764, 937059, 1833204, 892159, 1156731, 1374113, 853909, 1546816, 1131561, 1591753, 1514020, 1689699, 1280877, 1341442, 1879702, 1625387, 666256, 1640085, 1218312, 965360, 657090, 1811465, 1144817, 1614004, 1712925, 1242144]),
  (50285934, [1223581, 1853230, 792178, 861531, 1032622, 1501477, 1575327, 1345339, 1829791, 812974, 992921, 866483, 1869986, 824885, 1458650, 1378941, 1650595, 829127, 1584963, 1349374, 1459924, 1193466, 1489973, 649406, 1340594, 1147187, 1340644, 1107536, 1604543, 833761, 1321415, 1552301, 1231500, 1089449, 978533, 648701, 1334747, 821340, 2075969, 1430970]),
  (48310216, [1450412, 1429393, 426217, 875158, 968788, 1283195, 1454772, 1182951, 1515415, 1322432, 900734, 608096, 1305720, 985333, 1160905, 1693896, 1124770, 522199, 1466830, 1345526, 1809212, 742011, 1375300, 562347, 1008227, 1381513, 1455778, 1110042, 1983616, 1207319, 1272443, 1342378, 1166538, 1129960, 1039121, 1078738, 902682, 1207461, 2067309, 1445479]),
  (54729722, [1220207, 1883305, 858634, 1344167, 922589, 1383354, 1706444, 2112879, 1652888, 1486079, 1284716, 1189782, 1218159, 1618226, 908007, 1447801, 1770434, 1888527, 1133942, 1609149, 946380, 1680210, 835348, 1498889, 516660, 1659854, 1060079, 1259949, 1441644, 1249860, 1805321, 430287, 1704811, 1932633, 1439047, 1194417, 1620093, 1613884, 1078996, 1122071]),
  (49398362, [1073506, 1175452, 1341495, 871244, 1591078, 1172801, 1587587, 789391, 1328720, 730561, 1720675, 854795, 1061905, 1041749, 1229762, 1458104, 980670, 1407355, 1057055, 1063594, 1187886, 1435517, 1269644, 2072472, 1101759, 1024557, 1150966, 1348679, 1158721, 1291602, 1279951, 1247309, 31230, 1040635, 1782601, 1664663, 1903404, 1470605, 1281238, 1117424]),
  (57732313, [1589944, 1517745, 1489025, 1552597, 1620344, 1495436, 1386813, 1595208, 1318821, 1696675, 1263573, 1423007, 418566, 1756579, 1667288, 2075718, 939837, 1718445, 2113884, 1378325, 1213102, 1247179, 1377151, 1644947, 1586890, 1813321, 1686736, 1449634, 622232, 1041196, 2158993, 1428182, 1161054, 972402, 796944, 1512891, 1222667, 1214406, 1954630, 1609926]),
  (53302102, [1431626, 1651122, 1341248, 1923267, 1616971, 1349906, 1438316, 1395816, 1694872, 1525402, 632356, 1600003, 2222404, 1574696, 1918939, 1387351, 699564, 1354576, 1099094, 875773, 1374230, 936799, 1232868, 1652435, 1535009, 1528650, 937488, 1532479, 1252938, 967577, 912178, 852211, 1296365, 1016290, 1940160, 1451383, 1148287, 529734, 1186408, 1285311]),
  (56269821, [1597930, 1689138, 1518105, 805126, 1769306, 1591993, 1061516, 2155297, 860319, 1365852, 1639238, 930089, 1750163, 1386318, 1895591, 848115, 1197822, 2192694, 1099949, 1530853, 1509508, 1426557, 1185752, 521742, 1538071, 1159559, 1515351, 1297922, 990393, 1674893, 1094109, 1928491, 1370628, 1330108, 1760277, 1687573, 1008748, 1789031, 1473436, 1122258]),
  (58447692, [2166302, 701472, 1578617, 1097765, 1621813, 1260508, 1290816, 1025905, 2169284, 861707, 1121796, 1890505, 1595013, 714319, 1521800, 914063, 1734297, 1189880, 1535299, 1608636, 1782605, 1248370, 1762852, 1623451, 1616597, 1893620, 1344050, 1050176, 1762637, 1629623, 1715328, 966581, 1718109, 1666531, 1259507, 1859615, 1472015, 1906072, 1227356, 1342800]),
  (51447425, [1342397, 1037151, 1361058, 1318840, 1266179, 1462586, 1057434, 697038, 1601027, 1402700, 1383023, 984589, 1122007, 1791908, 1265259, 1380252, 925829, 1532705, 1710808, 2166417, 1370599, 1651816, 1601990, 1228563, 1753846, 381718, 925706, 1241890, 1270373, 514828, 867147, 1341730, 1718813, 1907078, 867187, 1405963, 994603, 1529322, 972184, 1092862]),
  (53906136, [1320959, 1414962, 1519191, 1056566, 1484730, 1544594, 587403, 2202547, 1346641, 1554721, 1845383, 1064227, 1120175, 1362266, 1737684, 788789, 1504906, 1793227, 703755, 1258458, 1611636, 1066675, 1209569, 666413, 1604786, 1259864, 1098529, 1498297, 1156374, 1558030, 1563897, 1697710, 1055967, 1582025, 1893573, 1224538, 934330, 1631758, 1717894, 663087]),
  (54563591, [1541658, 1343634, 1314678, 1775726, 1189764, 1685692, 1016768, 736578, 980497, 919917, 1675411, 1311627, 1201270, 1729339, 1516143, 1208941, 1866002, 1279902, 962597, 352844, 1275490, 1153346, 1936313, 1504046, 626798, 809959, 1913352, 1804782, 1428849, 1598955, 1420700, 1419622, 1643566, 1541292, 1630604, 1129912, 1315517, 1491477, 1208842, 2101181]),
  (53540825, [1627009, 1250122, 1140388, 1341109, 1434368, 1264412, 823243, 435647, 1520895, 1738910, 1619303, 1572988, 1621096, 1620273, 1368220, 1757079, 1028269, 1984929, 1287920, 2042126, 1225628, 1652384, 1457944, 1636700, 1486222, 557606, 1158321, 1811604, 1539314, 1064582, 1113020, 1616051, 1506338, 1627064, 542588, 780665, 1042371, 1310753, 1182716, 750648]),
  (54720482, [1310554, 873902, 1240764, 2057798, 820132, 1170455, 1821245, 983926, 1311476, 1686152, 1512486, 1618420, 1108107, 1215603, 1116331, 1435729, 1646664, 1636457, 1540715, 1502663, 1449464, 1134949, 938199, 598037, 1966811, 1564817, 1401684, 1019287, 1431753, 1613353, 1277177, 1963786, 1333412, 785725, 1863969, 913916, 2070137, 1524946, 814996, 1444485])
]
private def row1 : MatrixRow := [
  (51765408, [1063893, 1459248, 1266504, 1190156, 1331794, 1100644, 1389224, 1112255, 1298633, 1239664, 1384589, 1244874, 960069, 1116770, 1309900, 1330000, 1455724, 1418772, 1123904, 1254777, 1106559, 1066765, 1648296, 1175611, 1516284, 1349279, 1323516, 1219895, 1399625, 1547711, 1427975, 1099916, 1393753, 1275854, 1452240, 1529418, 1430882, 1189773, 1340604, 1220058]),
  (50160076, [1452242, 1213190, 1226226, 1259825, 983237, 1200847, 1088913, 1154989, 404129, 1386175, 401397, 1151377, 1177445, 1897154, 595841, 1223121, 1254295, 1078607, 1226399, 1227860, 1554672, 1220381, 1365884, 1607636, 1227102, 1792688, 1097001, 1155193, 1752772, 1455152, 564334, 1821819, 1505308, 1059936, 760543, 1799820, 1271537, 1751628, 1755734, 1037667]),
  (52746528, [1796393, 2132340, 1243308, 954737, 1358780, 1756381, 1951931, 1096427, 1770202, 1108321, 1149257, 521034, 1577515, 778373, 1169562, 1443834, 1263610, 817442, 1718169, 1652335, 1825207, 1345537, 1701131, 843935, 1034114, 1587394, 1418266, 1413769, 1545061, 1227954, 1332290, 1545376, 1252130, 1222273, 992874, 995006, 538160, 823243, 1561139, 1281718]),
  (55486606, [1405575, 904084, 1404868, 1768621, 1126976, 1380810, 1877797, 1102038, 1333895, 1244209, 1852867, 1121668, 1643822, 1525562, 846681, 1554614, 1328760, 1672976, 1410150, 1440124, 1571057, 1058464, 830722, 587219, 2065595, 1736896, 1909248, 1484492, 1389645, 1458772, 1369732, 1639298, 1414773, 869231, 1431131, 609167, 2202683, 1516503, 818092, 1577789]),
  (51169477, [949148, 756024, 1140572, 1340072, 1011470, 1312145, 1220680, 1937547, 1247656, 1212168, 1043606, 1397741, 1911342, 1573635, 1379881, 1600381, 1105392, 1583087, 1730328, 1756236, 963932, 1147460, 1504401, 1055443, 172859, 1726269, 886592, 1569607, 1335686, 1518285, 1515051, 189220, 1279768, 1660715, 1636591, 865572, 1615729, 1244470, 970237, 1102479]),
  (50384838, [973419, 1265099, 1097997, 1474311, 1249588, 895563, 1213377, 1222691, 2054021, 1035728, 1620017, 1309387, 1284547, 784532, 943320, 938086, 1171065, 1342676, 1765818, 489724, 1301314, 1924791, 1202380, 1784736, 864570, 1027746, 869178, 1445582, 951431, 1376951, 833275, 1680059, 171879, 1383759, 1614621, 1370434, 1930292, 1558937, 1659268, 1302669]),
  (54678514, [1274186, 1493928, 1216183, 1544716, 1898900, 1366009, 1384739, 1737771, 1172240, 1654083, 1479093, 1768336, 229322, 1509265, 1599140, 1262439, 1193771, 1367416, 2167823, 1100704, 1110156, 1922294, 1432828, 1067526, 1255692, 1575548, 1480906, 1800885, 1117941, 727643, 1937056, 1341168, 1771367, 510117, 675772, 1412442, 1006161, 1402753, 1242483, 1467712]),
  (58329899, [1164355, 1149919, 725563, 2084784, 1239773, 1982434, 1281200, 1576645, 1483838, 1071887, 1423268, 1020947, 1101914, 2040046, 1618454, 1182292, 1524406, 927595, 1163627, 1557782, 1205766, 1369732, 2277680, 2023895, 1368355, 865312, 1761575, 1652189, 1143819, 1588394, 1523610, 1729198, 1502745, 1716301, 1822542, 1338665, 1383128, 1280329, 1289483, 2166452]),
  (56172075, [1496380, 1692131, 1824320, 494493, 1593856, 1200283, 638460, 2167953, 1230574, 1359852, 1694400, 1118809, 1751697, 1686188, 1935390, 1067586, 1303548, 1970037, 1038157, 1399094, 1485137, 851664, 1349887, 781610, 1389425, 1500996, 1074522, 1409921, 778588, 1413899, 1231888, 1907743, 1352943, 1748965, 1922457, 1298240, 1322021, 1637707, 1760305, 1290949]),
  (54664653, [1351192, 1168598, 1646410, 1037145, 1804309, 1699414, 1933165, 1898889, 1063665, 2459779, 1540660, 1924304, 1397627, 905561, 839716, 1609370, 1769543, 658231, 1105805, 1254750, 1180134, 1076039, 1140255, 1740982, 1390898, 867751, 1800637, 1271973, 1091677, 1499714, 1269449, 1172502, 1197729, 1833847, 733051, 1327856, 1679971, 1083961, 1117722, 1120372]),
  (57421109, [2068702, 799951, 1703035, 1203689, 1425085, 1274072, 959622, 955643, 1497021, 959562, 1439904, 1641360, 1809499, 556568, 1819216, 1134353, 1434054, 1578659, 1766866, 1444298, 1930152, 1230187, 1240841, 1634142, 1536516, 1612937, 1329739, 835247, 1883719, 1509586, 1836025, 956425, 1450917, 1615291, 1083777, 1973594, 1282135, 1604547, 1518583, 1885590]),
  (53408211, [1819835, 1590778, 1099790, 879675, 1465756, 1564401, 559031, 1759947, 987193, 1333514, 1518570, 1661735, 1233756, 1488657, 1954219, 953959, 1399178, 1765926, 1180752, 1671926, 1884521, 746520, 1072339, 698346, 1397744, 773984, 1162137, 1690028, 1199455, 1625334, 1290224, 1915090, 1051319, 1465257, 1730903, 1295860, 1118927, 1416819, 1457539, 527267]),
  (56219248, [1262163, 1162731, 712193, 1439698, 1333275, 1624578, 1372918, 1200480, 1159662, 1117453, 1590694, 1492440, 1262681, 2063120, 1713983, 926075, 1098585, 590926, 788671, 1342283, 1001452, 1803366, 1818223, 1816727, 1190569, 1384870, 1820887, 1158893, 1541741, 1619722, 1648530, 1927804, 1693319, 1875185, 2011195, 1080010, 1139531, 1197352, 1284134, 1951129]),
  (51288965, [1212746, 1372702, 1023926, 1198760, 987955, 1362636, 1287050, 1714482, 1157325, 918946, 689851, 1466998, 1388242, 1517936, 1403929, 2096641, 1465014, 1656796, 860621, 1726022, 1523514, 1968670, 894281, 1204990, 516975, 1370636, 1229667, 1200027, 1161194, 1473774, 1663267, 94894, 1306191, 1338144, 1703886, 769651, 1345347, 1556548, 1254715, 1204016])
]
private def row2 : MatrixRow := [
  (52145740, [1248165, 1245413, 1578296, 1373656, 1351671, 1035238, 1428562, 1269096, 1344069, 1399684, 1263612, 1144811, 1193011, 1276487, 1304095, 1184970, 1473310, 1198942, 1096595, 1257043, 1460619, 1421480, 1233871, 1368472, 1274479, 1301686, 1540949, 1107422, 925714, 1552857, 1459266, 1428216, 1374363, 1301931, 1459983, 1459247, 1154845, 890134, 1389017, 1374463]),
  (53544447, [986112, 1496368, 1807075, 1661363, 440165, 1106516, 1161436, 1755468, 724430, 1165784, 971772, 1123506, 1468876, 1627376, 1224689, 859874, 1577369, 1082469, 1189013, 1593409, 1200839, 1741874, 1539212, 1704890, 1308889, 2049503, 1212815, 1787007, 1750362, 1383605, 627031, 1788868, 1338683, 1283016, 668517, 1708129, 1137144, 1679122, 1621288, 990583]),
  (51566374, [1036067, 1702179, 1365293, 1757069, 1661280, 1549045, 1316176, 1084921, 1330571, 1354142, 735008, 1663328, 1982837, 1365913, 1477343, 1272889, 820002, 1631399, 1130089, 816014, 1356184, 686643, 1176034, 1316975, 1691797, 1521207, 1225049, 1821836, 1576866, 965327, 921024, 560125, 1245198, 1129563, 1819697, 1602656, 906085, 599284, 1106636, 1286623]),
  (54065961, [1344434, 1112449, 1240351, 1806105, 659150, 1141875, 1623322, 1034371, 1436129, 1863480, 1751806, 1283050, 977612, 1392399, 1107909, 1767362, 1287537, 1427627, 1469987, 1306472, 1689041, 856931, 1243660, 700745, 1768564, 1751951, 1754613, 1255193, 1293120, 1586552, 1059163, 1440742, 1468199, 619746, 1329871, 1109069, 2030429, 1760600, 626550, 1687795]),
  (52376022, [1139925, 1252428, 872482, 1080079, 1485724, 1165970, 1220461, 1658220, 1572983, 1696311, 810618, 1567181, 1308058, 1744154, 1033607, 1411340, 1759219, 1478063, 1275452, 1582459, 1226292, 1707390, 1256280, 905081, 277180, 1878750, 670228, 1765621, 1152568, 1730730, 1851955, 467199, 1421033, 1644954, 1528503, 843388, 1321143, 1395945, 867239, 1349809]),
  (51527429, [1327805, 1722577, 952540, 1339488, 1327863, 1102359, 1574871, 1074018, 1692579, 670086, 2027215, 1581526, 1178514, 1228016, 1047008, 1402417, 923264, 1371679, 1239406, 408166, 1049695, 1894550, 799089, 1502862, 968275, 1277564, 1141669, 1299060, 1044184, 1385048, 1113368, 1724868, 407268, 1525666, 1505325, 1756379, 1578251, 1921384, 1402788, 1038739]),
  (51670559, [1081174, 1167642, 1726978, 1144055, 1285001, 1140005, 1600788, 649468, 1891888, 1471083, 1253429, 1166824, 878866, 1777882, 1200140, 1361888, 1137765, 1465834, 1361575, 1874214, 650290, 1605167, 1274920, 1132453, 2006247, 509344, 1142737, 1140817, 1174455, 797244, 1399018, 1186766, 1550155, 1885544, 983857, 1306471, 1118165, 1907232, 1077853, 1185325]),
  (55605257, [1135650, 1226585, 808394, 1656984, 1109977, 1924512, 1187603, 1110572, 894463, 704926, 1573187, 1489362, 1221051, 1822542, 1751795, 1309687, 1294979, 1392062, 1169295, 1235106, 1262247, 1160291, 2173095, 1707854, 1080881, 975656, 1514940, 1313549, 1461674, 1465951, 1387297, 1527114, 1632977, 2028892, 1782663, 1227843, 1229031, 1078347, 1314149, 2262074]),
  (58180751, [2195314, 918929, 1203116, 1266959, 1360188, 1239406, 1173935, 1199793, 1844460, 860346, 1346854, 1830021, 1707589, 671649, 1637991, 1230043, 1730759, 1454211, 1612751, 1531727, 1759432, 1578568, 1241536, 1548638, 2226700, 1965494, 1257661, 1035109, 1430485, 1714911, 1651168, 755025, 1406553, 1665523, 1150591, 1755320, 1350253, 1537154, 1598698, 1535891]),
  (54594398, [1362953, 1221592, 1541195, 1464659, 1745336, 1797352, 1810397, 2009129, 986219, 2076861, 1781499, 1692602, 1232914, 519690, 854681, 1293399, 1426156, 927418, 1402120, 1453159, 1007492, 1021889, 1216155, 1768629, 1257476, 634581, 1538195, 1448018, 1694733, 1731752, 913315, 1064844, 1330013, 1630248, 956730, 1374477, 1760861, 1122040, 1423643, 1099976]),
  (58600881, [1732834, 659294, 1501139, 887532, 1404303, 1264527, 1153165, 1496687, 2097655, 828659, 1268102, 1714144, 1695485, 1041802, 1509996, 1382669, 1569213, 1315273, 1796016, 1562780, 1953709, 1298741, 1529114, 2061690, 1392685, 1484293, 1605486, 987779, 1690459, 1424250, 1736283, 1322048, 2050805, 1405855, 1387975, 2017354, 1172357, 1879385, 1101238, 1218100]),
  (54000449, [1577860, 1886021, 2064730, 690392, 1486832, 1708594, 522213, 1892850, 1194999, 1384596, 1867192, 1394661, 1533217, 1504823, 1704049, 646692, 1296235, 1458436, 1185912, 1403623, 1474774, 691227, 1303614, 783537, 1117704, 1239728, 995674, 1208822, 1068580, 1112091, 1503395, 1871337, 1299892, 1499328, 1808925, 1083603, 1656383, 1458372, 1452457, 967079]),
  (50803730, [1359762, 1173755, 913247, 1232393, 1644220, 1046296, 1348977, 851468, 1418718, 1171600, 1887414, 1048109, 1199105, 918159, 1452607, 1110900, 615334, 1430788, 1485563, 1254887, 1036732, 1991513, 1319189, 1826379, 674580, 1592090, 1278055, 1139845, 1613370, 1127339, 1081731, 1384541, 0, 1158592, 1821254, 1637490, 1583014, 1460086, 1366873, 1147755])
]
private def row3 : MatrixRow := [
  (53170853, [1064244, 1423530, 1650644, 1392353, 1288998, 1228188, 1441988, 1349068, 1320777, 1375516, 1348621, 1241636, 1317076, 1294929, 1339843, 1462565, 1570929, 1494725, 1102826, 1496881, 1432745, 1154011, 1381725, 1279690, 1245360, 1091716, 1301661, 1116541, 1370382, 1326381, 1502124, 1215783, 1021944, 1164005, 1295118, 1605600, 1231742, 1401418, 1116066, 1711504]),
  (54622082, [1456914, 1203446, 1323776, 1655616, 1827598, 1370218, 1279291, 1725173, 1004055, 1781830, 1349461, 1671209, 215236, 1734697, 1631924, 1529378, 1247631, 1762469, 2258865, 825336, 1157640, 1555217, 1419773, 1024498, 1512948, 1789534, 1201836, 1479664, 717670, 1014739, 2008302, 1225857, 1335382, 914316, 556777, 1298940, 874363, 1230518, 1725685, 1724300]),
  (54295858, [1457789, 2057349, 1034197, 1673095, 1543722, 1531872, 1458120, 1260905, 1648784, 1826046, 642869, 1875400, 1848028, 1083674, 1213555, 1274698, 1105493, 1715516, 963208, 418273, 1158996, 1429701, 1017523, 1566933, 1933162, 1557385, 848006, 1371081, 1606519, 1020664, 1331963, 1031155, 1733079, 1025192, 2001929, 1904127, 1095324, 840095, 924685, 1265746]),
  (55149204, [1742920, 1269906, 1349902, 1589256, 644512, 1505965, 1863029, 1193817, 1617844, 1578219, 2038036, 1262343, 832807, 1233152, 1365287, 1449790, 1423361, 1688702, 904833, 1217830, 1578928, 1356788, 995613, 848971, 1543452, 1803464, 1737567, 1245138, 1444602, 1405578, 1062403, 1721899, 1884686, 963831, 1257100, 967053, 2403484, 1083945, 682503, 1390688]),
  (52089276, [1512160, 1350627, 845214, 984075, 1241640, 1277638, 1126583, 1891151, 791548, 718672, 1127506, 882105, 1828003, 1873490, 939183, 1542799, 1866879, 1672067, 1628848, 1793647, 1416459, 1773518, 949150, 1487860, 755172, 1510121, 1137924, 1144990, 1050711, 1266862, 1684429, 538276, 1551030, 1498307, 1650975, 714967, 1668162, 1266824, 887699, 1242005]),
  (52804699, [1100367, 1060836, 1359874, 941682, 1898009, 1783439, 1722747, 1747702, 892776, 1883031, 1604931, 1994715, 1361352, 362322, 1107129, 1434256, 1628491, 1031318, 1332950, 1354275, 1076005, 1069022, 964751, 1749748, 1278657, 826633, 1335252, 1219057, 1322359, 1932645, 802083, 1129306, 1722128, 1684053, 829179, 1150259, 1573621, 952848, 1316539, 1268352]),
  (50431851, [1212427, 804578, 1391970, 1250140, 918755, 1292815, 1254810, 780412, 1962685, 1754014, 1294393, 1139796, 1366893, 1875821, 844620, 1516301, 1172284, 1303162, 1317390, 1680758, 733939, 1398977, 1408538, 1202960, 2201932, 632995, 1250320, 1163885, 1049751, 690189, 1489063, 1316757, 1395834, 2000123, 1083762, 1226765, 982693, 1348020, 1073432, 647892]),
  (54437077, [1621388, 1441687, 1456282, 759172, 1559749, 1456085, 822456, 2264780, 1122598, 1392017, 1484419, 1268022, 1242445, 1649757, 1615749, 616385, 1252946, 1753533, 1014680, 1583266, 1487704, 694334, 1354545, 828255, 1291339, 771769, 1403475, 1647591, 1086566, 1615265, 1527314, 1893572, 1358850, 1388745, 2148423, 1432778, 1108969, 1706964, 1662110, 651093]),
  (51736485, [1251601, 1009147, 1597081, 1348673, 1217706, 1296657, 1206862, 469028, 1858452, 1850995, 1256915, 1244605, 1369171, 1962163, 883772, 1043673, 774631, 1419476, 1010365, 1757372, 1253072, 1574690, 1113964, 1467668, 1682033, 456663, 1214477, 1429252, 1256292, 676064, 1401737, 1207137, 1587153, 1846920, 1053488, 755314, 1247724, 1956450, 1502794, 1225248]),
  (55234742, [1018466, 1518134, 1903681, 880877, 2074967, 1732576, 1522367, 1468978, 808499, 2169547, 1506298, 1860268, 1823399, 774655, 1248198, 1553957, 1469830, 382134, 1457749, 1226091, 1224956, 1246496, 1464520, 1673332, 1138241, 1198537, 1393474, 1314805, 1215683, 1619701, 1193917, 1323462, 1073209, 1718445, 1164344, 851468, 2076817, 1514616, 1329132, 1098916]),
  (55875466, [1581024, 838991, 1515244, 1551553, 1727541, 1042805, 686776, 1099051, 2078140, 432802, 1475586, 1766476, 1496368, 584758, 1616556, 1241863, 1349171, 943100, 1785089, 1825623, 1718751, 875080, 1386788, 1846217, 1639537, 1923693, 1358962, 1110232, 1594833, 1360350, 1537052, 1076701, 1675232, 1416589, 1329054, 1656173, 1275526, 1607029, 1374669, 1474481]),
  (56105787, [1425527, 1117920, 1388789, 1494781, 2048235, 861762, 1472734, 1716484, 1241076, 1475298, 1497449, 1691886, 939224, 1863107, 1736427, 1839323, 1406962, 1340875, 2061579, 867028, 930162, 1603243, 1825427, 1169991, 1463029, 1427892, 1357718, 1612449, 872250, 972483, 1599887, 1233881, 1541883, 637463, 794291, 1379528, 1283336, 1477698, 1801907, 1634803])
]
private def row4 : MatrixRow := [
  (53389083, [1357226, 1377790, 1503578, 1433596, 1268804, 1083062, 1021394, 1189510, 1465100, 1240538, 1192787, 1292498, 1125941, 1162521, 1372735, 1404039, 1604579, 1279508, 1569883, 1413517, 1351502, 1434040, 1252452, 1384498, 1333395, 1359074, 1481580, 1295318, 1154485, 1478984, 1245443, 1374519, 1521305, 1401039, 1583171, 1345302, 1562042, 902174, 1472587, 1097567]),
  (51838989, [1402975, 1093152, 2003952, 1069670, 631538, 1040361, 1697713, 1214395, 891841, 1000796, 1012901, 1473651, 1317156, 2010942, 861986, 1100264, 1598237, 1140795, 1021253, 1107515, 1316693, 1725916, 1566635, 1617886, 1174434, 1845593, 850419, 1879367, 1611267, 1593968, 431803, 1673442, 1276554, 1337410, 621066, 1321808, 1131607, 1299209, 1602803, 1270016]),
  (50541651, [1701589, 2070181, 774760, 576594, 1201544, 1562842, 1352054, 1087163, 1530036, 1285005, 1135484, 500807, 1554993, 823465, 1451047, 1996645, 1395967, 699723, 1340674, 1483120, 1229216, 1154067, 1744398, 1174733, 1256241, 1076456, 1194712, 1043589, 1711927, 884093, 1151879, 1323186, 1349896, 714480, 1129471, 758721, 1094622, 1270204, 2129273, 1626794]),
  (51751125, [1103537, 1533691, 678876, 1113267, 1257129, 1721982, 1810847, 1056485, 1864672, 1226418, 1091127, 798944, 1986207, 611518, 1325200, 1122053, 1797959, 1300576, 1383849, 1796326, 1440354, 1460378, 1564179, 817152, 1016692, 1354838, 1354146, 1329756, 1229817, 1256010, 1184294, 1683527, 1170399, 755879, 981581, 1147431, 701334, 1148077, 2138373, 1436245]),
  (52182846, [1779524, 1498457, 1451517, 1721448, 1378529, 1645982, 1481209, 1000767, 1447127, 1994571, 878436, 1341812, 1853676, 1340477, 1546198, 1224892, 1046578, 1729920, 646830, 473009, 1352104, 1145513, 1221631, 1908341, 1488218, 1535876, 1389653, 1268549, 1219543, 847574, 1116753, 832623, 1375770, 907411, 1993931, 1398841, 884242, 794280, 904548, 1116486]),
  (55630377, [1362693, 1116762, 853364, 1567458, 1301967, 809965, 1491227, 1194354, 1204939, 1393848, 1228003, 1719716, 1517372, 1381299, 1477138, 1774742, 1282301, 1985297, 1110362, 1446345, 1591030, 1108820, 1078561, 1027548, 1694439, 1152715, 1684237, 1980481, 1977226, 1709691, 1569363, 2208868, 1271450, 808302, 1178174, 664058, 2084543, 1541524, 876642, 1203553]),
  (51447359, [1419658, 1287258, 1472519, 891166, 1542459, 1488460, 1415276, 1171529, 1457756, 1202083, 1563557, 1165725, 1244448, 885081, 1536589, 748164, 823770, 1241607, 1925529, 939737, 1204168, 1827871, 1092695, 1528960, 777785, 1410436, 1077901, 896066, 1294654, 868419, 1186378, 1701802, 443177, 1231137, 1745260, 1622263, 2050071, 1768952, 906177, 1390816]),
  (58209061, [1188457, 1494921, 1147233, 1882905, 1351284, 1855851, 1188525, 1325414, 721771, 681721, 1435175, 1600722, 1225079, 2058379, 1821873, 1650634, 1400460, 962027, 1238228, 1515345, 1027845, 1796589, 2097980, 1602840, 1377679, 854356, 1778026, 1310838, 1328567, 1692693, 1399916, 1310858, 1465153, 1600269, 2080418, 1338365, 1215783, 1655132, 1369215, 2160535]),
  (53646675, [1517638, 1454439, 1762641, 1107848, 1437793, 973675, 795075, 2252699, 1148721, 1599310, 1934897, 706140, 1366732, 1638504, 1999633, 1030496, 1235099, 1563847, 826456, 1507416, 1487051, 722902, 1306091, 892669, 1334203, 1229632, 950008, 1142141, 1105964, 2006722, 1188199, 1788304, 1121950, 1513922, 1775074, 1269325, 785757, 1635658, 1489876, 1042168]),
  (56065121, [1743253, 1080742, 1101009, 1321381, 1531903, 996341, 1153502, 1491885, 1597975, 773538, 1703207, 1749912, 1668384, 601703, 944987, 1603069, 1308156, 895541, 1289876, 1376747, 2290829, 1277799, 1525114, 1327086, 1674210, 1453481, 1290615, 840938, 1534466, 1360307, 1533405, 1127903, 2120703, 1589777, 1265191, 2298307, 1052719, 2022731, 1071035, 1475394]),
  (56894521, [1630023, 901612, 1556010, 1324512, 1062694, 1250426, 1080766, 1317309, 1689685, 817422, 1405723, 2011742, 1909590, 831632, 1740367, 878057, 1420196, 1082478, 1552512, 1572651, 1899028, 851304, 1644246, 1752790, 1597488, 1727656, 1368275, 859732, 1674942, 1368513, 2254249, 1072164, 1498916, 1324869, 857742, 2034254, 1399526, 1794678, 1448769, 1429973])
]
private def row5 : MatrixRow := [
  (52437907, [1400822, 1324988, 1453171, 1220941, 1130007, 1315175, 1016614, 1238428, 1220989, 1469121, 1466128, 1292819, 1395567, 1219942, 1266251, 1276791, 1104318, 1213949, 1295820, 1318935, 1409077, 1498319, 1324448, 1228534, 1153890, 1407624, 1589491, 1289619, 1035453, 1236621, 1588044, 1366475, 1407217, 1368279, 1158177, 1625318, 1365151, 861744, 1409825, 1473825]),
  (53394859, [1189366, 1413033, 1570030, 1487560, 931679, 1261340, 1522190, 1099739, 661246, 1223672, 714458, 1454085, 1530393, 1715005, 1140350, 874549, 1498430, 1115472, 1172975, 1671519, 1415836, 1766325, 1256800, 1378993, 1176583, 2196594, 1132266, 1254937, 1417221, 1799996, 425818, 1711240, 1570031, 1339526, 693126, 1735564, 1227362, 1850925, 1924610, 874015]),
  (52994108, [1624986, 1886176, 964195, 934153, 1209143, 1564411, 2058012, 1335338, 1699623, 1241424, 1085258, 649484, 1663606, 646864, 1267492, 1627117, 1542691, 1182254, 1382059, 1664850, 1191339, 1283788, 1724417, 754723, 1378456, 1309494, 1334888, 897923, 1773513, 1025734, 1479316, 1488872, 1093052, 898609, 1124167, 837359, 917415, 1210737, 2231731, 1809439]),
  (54490896, [1371826, 1330200, 1043348, 1926210, 1673862, 1198964, 1036620, 1588904, 977624, 1401278, 1507434, 1519803, 706599, 1328208, 1421902, 1749557, 1180878, 1727638, 2159203, 1356440, 1079559, 1415406, 1398106, 1784867, 1554709, 1602571, 1115086, 1548333, 1508397, 1127820, 2208839, 1870962, 1214315, 821675, 695499, 831198, 919738, 1264815, 1471885, 850618]),
  (52941821, [1548060, 1468973, 1345005, 1699966, 1589298, 1573923, 1364834, 1568347, 1782871, 1667780, 1082322, 1458466, 1890179, 1652510, 1429719, 987629, 680696, 1307447, 694118, 774703, 1752564, 1729597, 1108594, 1952623, 1789493, 1280182, 1281255, 1514163, 1383210, 1016517, 698059, 857004, 1487441, 721258, 1854979, 985166, 768945, 777901, 1067194, 1348830]),
  (50992790, [1084553, 1476618, 786956, 1162083, 1143324, 1314038, 920927, 1951885, 1414753, 1286436, 820190, 1490422, 1010707, 1822755, 1123221, 1528557, 1706532, 1357916, 1242984, 2019907, 1098515, 1509274, 815393, 1117049, 461581, 1560246, 916889, 1289756, 1319019, 1382336, 1654214, 308256, 1213098, 1473430, 1688259, 922477, 1622767, 1256141, 1140134, 1579192]),
  (51629825, [1205994, 1252050, 1388124, 1139366, 1142372, 1095490, 1387153, 462189, 1764218, 1608479, 1498388, 1230378, 1425214, 1861938, 1358558, 1506208, 1339645, 1494094, 1438767, 1762408, 795144, 1111039, 1062655, 1455395, 1864964, 564989, 1345428, 1260845, 1108529, 507589, 1239005, 1322484, 1658600, 2082496, 909066, 1294616, 839590, 1658355, 1168789, 1019214]),
  (57603381, [1465214, 1153342, 1074657, 2371686, 1850648, 1710680, 1285557, 1133586, 952321, 1036165, 1311363, 1216652, 1565344, 1992004, 1442767, 1170721, 1665718, 1319854, 1356312, 968662, 1269161, 1424217, 2367814, 1236132, 1178665, 748568, 1624327, 1384813, 1135479, 1506108, 1329516, 1564734, 1490727, 1717259, 1658044, 1455545, 1373413, 1485187, 1504112, 2106307]),
  (53340665, [1531171, 1407290, 1881341, 871143, 1542150, 1285988, 718548, 1914762, 1075392, 1353870, 1205929, 773444, 1134934, 1356588, 1794706, 739835, 1585803, 1632246, 1121284, 1262300, 1588477, 1061816, 790142, 583193, 1528198, 999467, 1138612, 1567957, 1141869, 1517016, 1413381, 1945640, 1492893, 1522826, 2196732, 1248370, 1269721, 1666450, 1609195, 869986]),
  (54183636, [1027567, 1238038, 1258535, 1064636, 2144605, 1509304, 1704371, 1903887, 1014319, 2022885, 1597792, 1880244, 1288930, 678367, 1154511, 1477174, 1853027, 775155, 1176368, 1409221, 1286909, 842280, 1044126, 1849357, 1271639, 839031, 1965453, 1355641, 1299384, 1644627, 907071, 1140657, 1294971, 1902387, 1021045, 1250882, 1652044, 1087734, 1298475, 1050987])
]
private def row6 : MatrixRow := [
  (52069303, [1282201, 1268388, 1643484, 1265106, 1611764, 1423837, 1146379, 1293612, 1155109, 1234144, 1342932, 1119518, 1333564, 1337513, 1532272, 1171728, 1471678, 1126217, 1322649, 1335902, 1192939, 1529265, 1052890, 1192126, 1318514, 1346529, 1466074, 1444947, 1499754, 1164669, 1306248, 1252280, 1067756, 1235084, 1188891, 1487049, 1312029, 1049693, 1047874, 1496695]),
  (51807974, [1606635, 1041232, 1706149, 1163655, 561672, 1045550, 1590588, 1515076, 610951, 1203147, 767702, 1564912, 1251007, 2202312, 876826, 1258142, 1612894, 1122647, 951974, 1199380, 919629, 1213778, 1810317, 1385618, 1308939, 1835753, 1262164, 1153964, 1830700, 1711834, 588711, 1469299, 1159022, 1369774, 925041, 1868195, 1062078, 1261934, 1877282, 941491]),
  (50138384, [1401482, 1023181, 846600, 1056918, 1319864, 992837, 1520146, 1076326, 1647556, 886234, 1913767, 1512394, 1412967, 1219456, 867768, 1032113, 498187, 1048898, 1602810, 767020, 1135353, 1656690, 1045793, 1775876, 801267, 1455164, 1583278, 1269139, 1203908, 1162332, 1143659, 1485364, 365084, 1421835, 1876829, 1500093, 1496348, 1723082, 1413332, 977434]),
  (58927163, [1073078, 1571736, 1625144, 1299137, 1629850, 1366829, 1652526, 1541009, 1422237, 1756710, 1377901, 1331492, 326868, 1632681, 1724460, 1704958, 1094391, 1745566, 2487064, 1211841, 1344007, 1483932, 1371701, 1847735, 1575623, 1686349, 1334847, 1812862, 1183749, 1178908, 2056554, 1514374, 1615087, 902959, 1002720, 1425939, 1196756, 1347576, 1848345, 1621662]),
  (55766237, [1547641, 942938, 1196300, 2003985, 833464, 1170184, 1715685, 883021, 1486143, 1798594, 2024067, 1524836, 1733481, 1535958, 1207735, 1549510, 1383412, 1676802, 1275419, 1411918, 1656504, 945099, 1118831, 366964, 1729729, 1577575, 1529826, 1452739, 1659825, 1829523, 1475036, 1664036, 1215740, 624747, 1315127, 1166424, 2023893, 1270389, 716354, 1526783]),
  (51364916, [1386810, 967715, 1508225, 1527214, 1948011, 1459329, 1906536, 1900768, 492531, 1515558, 1593305, 1697594, 1455705, 578548, 984543, 1641072, 1347139, 444695, 1350275, 985278, 1506290, 852139, 1297655, 1203589, 1368680, 945433, 1329295, 977195, 630680, 1157141, 1176381, 1089665, 1836742, 1657067, 1201975, 1297082, 1430618, 1631036, 1061804, 1023598]),
  (51294349, [631720, 985725, 1630171, 1291894, 1632940, 982083, 1060000, 506995, 2072985, 1652990, 1157434, 1101089, 1331248, 1859669, 1023558, 1339323, 882349, 1533211, 960124, 1815279, 951944, 1499147, 1379112, 1261183, 1827119, 516972, 1135668, 1265813, 1327548, 791635, 1480297, 1465983, 1858487, 1797232, 1042552, 1134457, 1186020, 1765432, 1160761, 996200]),
  (57652409, [1073060, 1679187, 750625, 1831972, 1182058, 1947754, 1205273, 1238935, 769116, 570766, 1554178, 1355370, 1347166, 1839064, 1693010, 1550322, 1964169, 1328882, 1125884, 1021834, 1132809, 1219030, 1986068, 1610288, 1419791, 871618, 1801699, 1606881, 1258321, 1577528, 1433034, 1642198, 1419205, 1803861, 1953532, 1331145, 1258535, 1645987, 1310409, 2341845]),
  (51572753, [1207300, 1154731, 1464258, 1390935, 1056545, 1230206, 1410689, 969076, 1725917, 1636094, 899049, 1142962, 926137, 1369544, 1021036, 1212822, 973435, 1749521, 1482733, 1832871, 1123427, 1629311, 1475350, 1070772, 1796107, 50504, 1699417, 1237609, 1394559, 686068, 1253578, 1096457, 1543810, 2006090, 1128629, 1609252, 1159753, 1501768, 1290929, 963502])
]
private def row7 : MatrixRow := [
  (52948185, [1224037, 1513863, 1714211, 1519080, 1029170, 1172194, 1070996, 1109265, 1413128, 1492007, 1511027, 1263242, 1311394, 1291191, 1109079, 1157841, 1499821, 1176796, 1678857, 1199818, 1429799, 1249558, 1357970, 1487667, 1193156, 1154288, 1372702, 1284546, 1368389, 1422334, 1374403, 1236133, 1316905, 1283833, 1453898, 1200686, 1250874, 1191309, 1354037, 1508681]),
  (54523346, [933159, 1629765, 1232401, 1436003, 1385062, 1102790, 1230612, 1833698, 1130544, 1378893, 1038830, 1398561, 1760791, 1603360, 1337519, 1573318, 1830070, 1542279, 1221910, 1695928, 1630986, 1649047, 1272849, 1337811, 628529, 2029507, 908958, 1440113, 1177862, 986949, 1649289, 366208, 1165960, 2018477, 1488506, 441392, 1962518, 1682015, 1329507, 1061370]),
  (47431834, [1168545, 1316545, 726411, 867481, 1780645, 1161099, 1128084, 836272, 1657790, 933003, 1973955, 1087754, 968103, 1141554, 1202068, 877367, 754545, 1302855, 1338077, 953371, 761927, 1539912, 1130215, 1619335, 1048770, 1322936, 932809, 1058400, 1046073, 1430582, 932777, 1252498, 221823, 846242, 1307875, 1842042, 1998013, 1419947, 1300056, 1244078]),
  (51054293, [1847866, 1891318, 1125699, 1390660, 1552694, 1418450, 1111317, 977293, 1173455, 1476010, 646810, 1826772, 1859127, 1131464, 1438407, 1437171, 813544, 1719638, 984879, 750086, 1261880, 924036, 764176, 1967283, 1645026, 1482921, 1165225, 1619283, 1446360, 858995, 1003229, 1355728, 1606371, 1121870, 1658872, 818262, 788588, 863978, 855434, 1274116]),
  (58371351, [1640507, 881926, 1634523, 1137698, 1632969, 1092379, 925922, 1245702, 2151474, 652097, 1281692, 1491419, 1334373, 756314, 1815057, 1633534, 1761985, 1193393, 1351303, 1488412, 1942296, 1182789, 1545647, 2015755, 1694234, 1754439, 1396489, 1329632, 1979353, 1557205, 1490794, 1176066, 1901769, 1614270, 1131495, 2075781, 1356996, 1611429, 1274865, 1237368]),
  (54165221, [996189, 791657, 1526518, 1134559, 2191942, 1910819, 1858337, 1682278, 914727, 1960529, 1786403, 1671965, 1127928, 577924, 827433, 1626800, 1623095, 1008770, 1457827, 1351208, 1245081, 1209430, 756894, 1324388, 1341324, 921906, 1592276, 1404135, 1465870, 1846011, 793875, 1194624, 1567228, 1926852, 1066742, 1376382, 1475544, 1048345, 1257217, 1324189]),
  (52231877, [1020191, 873080, 1793664, 1328094, 1086763, 1772491, 1351164, 694232, 1839093, 1567091, 1144135, 1298027, 1419723, 1713174, 1249057, 1701507, 573201, 1457728, 1248042, 2047476, 976820, 1683925, 1595887, 1227494, 1766277, 202484, 1114489, 1185581, 1030079, 1095603, 1495228, 1243696, 1670767, 1568826, 873570, 1233661, 1456428, 1609166, 1227625, 796338]),
  (56609780, [1357127, 1435640, 955958, 1491738, 1375720, 1966402, 1449943, 1216745, 900042, 1092096, 1145830, 1306692, 806279, 1476041, 1535343, 912472, 983320, 1260825, 904435, 1317155, 1703104, 1505889, 2124743, 1594932, 1318691, 1363706, 1662865, 1567748, 1221396, 1770383, 1885675, 1748233, 1352813, 2201170, 1785116, 1138325, 1103354, 1353342, 1019325, 2299167])
]
private def row8 : MatrixRow := [
  (52998404, [1069586, 1418068, 1651559, 1338477, 1386544, 1161104, 1404529, 1322840, 1379276, 1003063, 1319224, 1381776, 1171519, 1340741, 1341237, 1496804, 1406105, 1280112, 1173461, 1332649, 1614813, 1393470, 1120125, 1222431, 1192281, 1312730, 1478645, 1539672, 1272031, 1218139, 1436935, 1504546, 1308311, 1415073, 1305966, 1567392, 1263182, 845943, 1243338, 1364707]),
  (53116218, [1384420, 1616231, 2089653, 1376952, 431441, 1173230, 1128079, 1156904, 194778, 1372280, 1077114, 1128341, 1601262, 1532630, 1042059, 1210040, 1349902, 849256, 1282551, 1666477, 1116769, 1472845, 1449383, 1644058, 1564980, 1717085, 1230128, 1548898, 1632071, 1743642, 895132, 1366735, 1225472, 1089041, 1036304, 1722202, 1427962, 1549368, 1691814, 1328729]),
  (52669158, [1790880, 1415265, 1394464, 1001708, 1564711, 1324573, 1827182, 1330277, 1867452, 1277931, 1290708, 666456, 1669905, 1032618, 1486886, 1843167, 1324420, 655693, 1020088, 911237, 1209650, 1460547, 1731687, 678688, 1011843, 1115462, 1036453, 1344417, 1772195, 1033722, 1384379, 1432824, 1545337, 856675, 1057958, 804412, 1181643, 1390581, 2263475, 1661589]),
  (53581711, [989160, 934722, 1072329, 1540282, 756120, 1053032, 1622871, 895663, 1497190, 1751966, 1464560, 1657794, 998384, 1220309, 1696535, 1595368, 1437807, 1483580, 1308480, 1255492, 1563722, 829745, 1012546, 673034, 1712641, 1545017, 1596780, 1070633, 1560386, 1745695, 1109912, 1881414, 1481679, 743689, 1643702, 910737, 2144309, 1586975, 872350, 1665101]),
  (52436750, [961180, 1837559, 784434, 1080365, 1070659, 1501578, 1291407, 1720907, 1219138, 1294205, 1039183, 1186342, 1574871, 1760380, 888088, 1546160, 1931457, 1891468, 1640912, 1618912, 1019053, 1455443, 912016, 1267193, 336000, 1721862, 992464, 1096388, 1386463, 1318676, 1845921, 339577, 1433959, 1606972, 1435932, 1196417, 1565123, 1329135, 887551, 1451400]),
  (49809769, [1173520, 1269192, 894389, 1281717, 1538653, 911880, 1289059, 793094, 1571712, 1118698, 1457114, 1256662, 1316858, 1221196, 1190220, 764425, 728739, 1262452, 1743763, 731014, 1304804, 1950236, 1552242, 1247350, 907268, 1164808, 1413973, 1386267, 999193, 1927858, 903060, 1281861, 69034, 1366582, 1451830, 1561006, 1990760, 1395647, 1469319, 952314]),
  (53657574, [1829180, 1347928, 1543469, 667841, 1480432, 1477610, 399579, 2057131, 1428933, 1591043, 1801996, 1410939, 1032292, 1624100, 1447152, 826395, 1588653, 1717031, 1007032, 1495604, 1428456, 764489, 1266169, 606085, 1234118, 1160691, 1103124, 1346870, 1096880, 1433309, 1239495, 1744371, 1525645, 1350825, 2016908, 1672092, 950412, 1618178, 1526712, 798405])
]
private def row9 : MatrixRow := [
  (53057077, [1158615, 1333440, 1482947, 1570210, 1399410, 1062136, 1497452, 1263699, 1295788, 1201101, 1548723, 1321361, 1298243, 1301593, 1648718, 1480038, 1502938, 1290539, 1164600, 1501799, 1530446, 1441333, 1156154, 1323686, 1120026, 1371954, 1497310, 1112595, 1214443, 1447094, 1391890, 1351717, 1226139, 1406767, 1237605, 1457581, 1056445, 1034902, 1293037, 1062603]),
  (49033536, [1534366, 1704352, 994774, 903134, 1345168, 1349885, 1397239, 805183, 1467529, 1245800, 823728, 667076, 1353053, 926985, 1617175, 1316826, 1799579, 748161, 1265758, 809086, 1444175, 1235632, 1435959, 638205, 1068238, 730719, 1302233, 1449238, 1819683, 1089563, 1389781, 1097708, 1492712, 1011863, 1001544, 935347, 1359168, 1086628, 2202461, 1167822]),
  (52345297, [1578164, 1571331, 1494006, 1982192, 1701329, 1828419, 1143117, 1328011, 1424374, 1725549, 664488, 1340138, 2066964, 1221942, 1162073, 1309499, 1031843, 1673176, 1238483, 803899, 1176958, 1262888, 1103115, 1677586, 1554794, 1645884, 1058480, 1149183, 1638580, 936461, 1042030, 1282201, 1366191, 879600, 1954081, 1231938, 606632, 517126, 750125, 1222447]),
  (55187026, [1378472, 1298729, 1113330, 2024333, 604958, 883396, 1773459, 1644747, 1572422, 1326973, 1549483, 1686496, 1320680, 1156297, 1435157, 1614781, 1185718, 1489245, 1235168, 1215281, 1474551, 1153445, 1130205, 539989, 1938242, 1572123, 1867241, 1346975, 1756267, 1235593, 1398608, 1904419, 1112077, 872641, 1390384, 803778, 2095182, 1723648, 728210, 1634323]),
  (52534260, [1365893, 1275902, 725327, 1331434, 1182349, 1436277, 1165321, 1933191, 1348090, 1688968, 816853, 1165384, 956281, 1661747, 881469, 1636517, 1376417, 1646001, 1569451, 2136063, 1333311, 1551961, 724619, 1151921, 236971, 1552285, 1231979, 1010332, 1571904, 1415387, 1230659, 444948, 1560733, 1447409, 1790442, 1348007, 1526113, 1445615, 1104951, 1555778]),
  (55425056, [1132759, 1849325, 823197, 2198175, 996962, 2079738, 1286815, 989196, 1225975, 507808, 1586087, 1526758, 1127961, 1533548, 1217454, 1148188, 1599267, 1065425, 1351406, 949109, 1206976, 1311812, 1684204, 1780073, 962805, 945727, 1200015, 1436230, 1116454, 1444805, 1533224, 1999827, 1661015, 2146159, 1502733, 1347501, 1271744, 1554049, 1150980, 1973570])
]
private def row10 : MatrixRow := [
  (53539379, [1141225, 1367585, 1742012, 1523711, 1116091, 1154068, 1225386, 1264895, 1101460, 1246610, 1370400, 1288512, 1286181, 1024209, 1520662, 1530336, 1243286, 1271825, 1292153, 1697211, 1286321, 1433960, 1182923, 1488318, 1253982, 1349001, 1562682, 1225721, 1295090, 1323331, 1373732, 1454272, 1478929, 1231896, 1488310, 1324327, 1377388, 1153121, 1566306, 1281951]),
  (50224386, [986141, 1411691, 619940, 1121294, 1690036, 1051936, 884123, 994124, 1572033, 1180704, 1327222, 1314102, 1258841, 1102799, 1013552, 1344156, 555852, 1297546, 1682222, 936479, 1212552, 1878277, 1460623, 1347377, 810351, 1453067, 1847199, 867212, 1231750, 1558709, 788982, 1738114, 297010, 1311663, 1542801, 1864830, 1739787, 1619838, 1351098, 958353]),
  (55204825, [1117973, 1753073, 1426826, 1388457, 1703084, 1507579, 1695131, 1486861, 1397297, 1341035, 1456309, 1393840, 313941, 1644867, 1195719, 1503471, 847662, 1372246, 2172629, 1240213, 1622470, 1452133, 1641323, 1320071, 1357434, 1963449, 1444617, 1704536, 852493, 1489753, 2129997, 1383760, 1412529, 1060421, 758478, 1035350, 695592, 1076032, 1361139, 1485035]),
  (52373568, [903868, 1795595, 1335896, 1926879, 1595182, 965778, 1501563, 1419400, 1673111, 1893224, 723501, 1021242, 2086881, 1193969, 1615457, 1369028, 952368, 1669189, 965775, 629484, 1488637, 1159232, 1293556, 1998310, 1692558, 1410931, 655317, 1261505, 1240817, 1296020, 840568, 1110272, 1392802, 1088130, 1786442, 1341579, 813851, 877525, 916490, 1471636]),
  (51874205, [557817, 603127, 1587666, 1171381, 2173020, 1997906, 1754261, 1477005, 643089, 1471903, 1635444, 1617912, 1559637, 760348, 998547, 1557123, 1447349, 1141384, 1155564, 1154443, 1089849, 602936, 1248965, 1389729, 1191727, 1304305, 1425341, 1802523, 1341119, 1612427, 770945, 864451, 1272040, 1773555, 913038, 1313663, 1283054, 1448102, 1457792, 1303718])
]
private def row11 : MatrixRow := [
  (51962461, [1327984, 1630346, 1346479, 1229391, 1239747, 994515, 1223569, 1240444, 1215691, 1246757, 1373355, 1458173, 1263623, 1304993, 1123884, 1137115, 1321572, 1257852, 1193510, 1561965, 1452997, 1423054, 1348223, 1260493, 1319975, 1156351, 1362155, 1462160, 1173891, 1462035, 1651079, 1230115, 1409567, 1121775, 1286859, 1509665, 1349138, 944564, 1023727, 1323673]),
  (51966260, [1372944, 1137807, 1646961, 1125443, 755783, 1378771, 1707770, 1470427, 812447, 742125, 1125402, 1607643, 1327832, 1923527, 901428, 1094782, 1703547, 1119174, 813795, 1307759, 1074956, 1627064, 1188699, 1580054, 1508316, 2016141, 586420, 1599700, 1517735, 1223014, 729221, 1951978, 1205504, 1445427, 601542, 1562316, 1256466, 1238988, 1685249, 1292103]),
  (51600170, [1526593, 1835185, 882481, 674654, 1260667, 1414989, 1719425, 1408759, 1557782, 1065152, 1408302, 342395, 1828604, 884598, 1110370, 1739255, 1620317, 1054332, 1371431, 1370960, 1425295, 1304431, 1806517, 1163981, 1507265, 1337759, 1311329, 1426225, 1239455, 849226, 1348640, 1012609, 1162679, 407431, 1001130, 756462, 1270980, 1481132, 2047858, 1663515]),
  (56220651, [1243956, 977710, 1197752, 1729841, 871042, 1321364, 1975438, 1036738, 1666723, 1704118, 1597209, 1207862, 1672452, 1512349, 1451757, 1567517, 1291180, 1796025, 1353774, 1414486, 1394577, 1136424, 1087730, 499471, 1399782, 1558279, 1721552, 1569621, 1563767, 1982813, 1068887, 1901325, 1547277, 757197, 1417513, 1262619, 2131334, 1654221, 667134, 1309835])
]
private def row12 : MatrixRow := [
  (52549686, [1239903, 1159646, 1297713, 1351758, 1108295, 1195904, 1422752, 1255234, 1046341, 1415012, 1496726, 1074776, 1333259, 1178076, 1317161, 1173338, 1373271, 1368554, 1266851, 1495304, 1383755, 1256141, 1389717, 1637467, 1475814, 1271430, 1489416, 1390603, 1164680, 1090861, 1644011, 1258909, 1145379, 1258746, 1490567, 1546900, 1477667, 975540, 1402320, 1229889]),
  (51906668, [1571380, 1216065, 1874104, 1555797, 872051, 1358678, 1371447, 1500527, 843562, 1061844, 540587, 1448858, 999278, 1567644, 1417432, 1125402, 1510227, 942701, 739885, 1525562, 972005, 1319675, 1388389, 1377398, 1576940, 2108186, 1465424, 1762032, 1476864, 1118784, 613485, 1082797, 1157940, 1509899, 752241, 1790585, 1121231, 1731360, 1401843, 1136559]),
  (52532624, [1847538, 2124725, 1193643, 1704371, 1513589, 1631895, 1481734, 1155798, 1450094, 1663451, 796725, 1731041, 1979244, 1132243, 1512857, 1365631, 738312, 1687312, 986692, 719278, 1263702, 1120206, 890348, 1829832, 1721231, 1607060, 910582, 1359598, 1126656, 987151, 792556, 1024511, 1646483, 911487, 1751138, 1109306, 1050416, 514062, 1150275, 1349851])
]
private def row13 : MatrixRow := [
  (52696038, [1389624, 1122066, 1438467, 1133844, 1027376, 1208071, 1538281, 1197141, 1171314, 1327739, 1417509, 1432703, 1301310, 1271027, 1316445, 1170540, 1474609, 1741769, 1276372, 1204779, 1298366, 1252222, 1306914, 1482477, 1300557, 1270514, 1425380, 1172114, 1397881, 1205613, 1681930, 1162222, 1253630, 1367326, 1358161, 1527685, 1220328, 980427, 1524327, 1346978]),
  (56078494, [1215099, 1496133, 1491846, 1535708, 2002455, 1215680, 1562365, 1832387, 1549440, 1577006, 1348714, 1555492, 240327, 1957536, 1694196, 1680050, 1360634, 1314737, 2510749, 765126, 1175219, 1703132, 1353433, 1304861, 1388395, 1684729, 1347524, 1604141, 1089439, 1088679, 2006007, 1436804, 1579858, 695935, 844088, 1219123, 908585, 1170419, 1435420, 1137023])
]
private def row14 : MatrixRow := [
  (52563024, [1190452, 1459329, 1578815, 1286284, 1413163, 1133739, 1049787, 1378520, 1386752, 1233611, 1548065, 941741, 1405920, 1429532, 1245083, 1451851, 1294940, 1052575, 1328172, 1468732, 1182882, 1367095, 1232791, 1287934, 1564452, 1364786, 1189160, 1199922, 1356193, 1487281, 1351650, 1191410, 1373834, 1379873, 1281038, 1381558, 1369947, 1067008, 1027338, 1629809])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private def certificateShape : freeMeta points shifts 1048576 40 certificate = true := by decide
private def cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private def packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (1048576 * 1048576) 1334773 (40 * (1334773 * 1334773))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (1048576 * 1048576) 1334773 (40 * (1334773 * 1334773)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private def packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (1048576 * 1048576) 1334773 (40 * (1334773 * 1334773))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (1048576 * 1048576) 1334773 (40 * (1334773 * 1334773)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private def packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (1048576 * 1048576) 1334773 (40 * (1334773 * 1334773))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (1048576 * 1048576) 1334773 (40 * (1334773 * 1334773)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x013afcf : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x013afcf : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V0 t0 V1 t1 V2 t2 V3 t3 V4 t4 V5 t5 V6 t6 V7 t7 V8 t8 V9 t9 V10 t10 V11 t11 : ℝ)
    (ht : t0 + t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10 + t11 = 0) (hV : V = V0 + V1 + V2 + V3 + V4 + V5 + V6 + V7 + V8 + V9 + V10 + V11)
    (h0 : (200000000 : ℝ) * V0 + t0 ≤ 200000000 * (20000 * (2 * A 0 ^ 2 + X 0) + 5000 * B 0))
    (h1 : (200000000 : ℝ) * V1 + t1 ≤ 200000000 * (20000 * (2 * A 1 ^ 2 + X 1) + 5000 * B 1))
    (h2 : (200000000 : ℝ) * V2 + t2 ≤ 200000000 * (20000 * (2 * A 2 ^ 2 + X 2) + 5000 * B 2))
    (h3 : (200000000 : ℝ) * V3 + t3 ≤ 200000000 * (20000 * (2 * A 3 ^ 2 + X 3) + 5000 * B 3))
    (h4 : (200000000 : ℝ) * V4 + t4 ≤ 200000000 * (20000 * (2 * A 4 ^ 2 + X 4) + 5000 * B 4))
    (h5 : (200000000 : ℝ) * V5 + t5 ≤ 200000000 * (20000 * (2 * A 5 ^ 2 + X 5) + 5000 * B 5))
    (h6 : (200000000 : ℝ) * V6 + t6 ≤ 200000000 * (20000 * (2 * A 6 ^ 2 + X 6) + 5000 * B 6))
    (h7 : (200000000 : ℝ) * V7 + t7 ≤ 200000000 * (20000 * (2 * A 7 ^ 2 + X 7) + 5000 * B 7))
    (h8 : (200000000 : ℝ) * V8 + t8 ≤ 200000000 * (20000 * (2 * A 8 ^ 2 + X 8) + 5000 * B 8))
    (h9 : (200000000 : ℝ) * V9 + t9 ≤ 200000000 * (20000 * (2 * A 9 ^ 2 + X 9) + 5000 * B 9))
    (h10 : (200000000 : ℝ) * V10 + t10 ≤ 200000000 * (20000 * (2 * A 10 ^ 2 + X 10) + 5000 * B 10))
    (h11 : (200000000 : ℝ) * V11 + t11 ≤ 200000000 * (20000 * (2 * A 11 ^ 2 + X 11) + 5000 * B 11)) :
    ∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * B k + (getDNat wK k : ℝ) * A k ^ 2) + V ≤
      ∑ k ∈ Finset.range 12, 20000 * (B k + 2 * A k ^ 2 + X k) := by
  have b0 : getDNat bK 0 = 15000 := by decide
  have c0 : getDNat wK 0 = 0 := by decide
  have b1 : getDNat bK 1 = 15000 := by decide
  have c1 : getDNat wK 1 = 0 := by decide
  have b2 : getDNat bK 2 = 15000 := by decide
  have c2 : getDNat wK 2 = 0 := by decide
  have b3 : getDNat bK 3 = 15000 := by decide
  have c3 : getDNat wK 3 = 0 := by decide
  have b4 : getDNat bK 4 = 15000 := by decide
  have c4 : getDNat wK 4 = 0 := by decide
  have b5 : getDNat bK 5 = 15000 := by decide
  have c5 : getDNat wK 5 = 0 := by decide
  have b6 : getDNat bK 6 = 15000 := by decide
  have c6 : getDNat wK 6 = 0 := by decide
  have b7 : getDNat bK 7 = 15000 := by decide
  have c7 : getDNat wK 7 = 0 := by decide
  have b8 : getDNat bK 8 = 15000 := by decide
  have c8 : getDNat wK 8 = 0 := by decide
  have b9 : getDNat bK 9 = 15000 := by decide
  have c9 : getDNat wK 9 = 0 := by decide
  have b10 : getDNat bK 10 = 15000 := by decide
  have c10 : getDNat wK 10 = 0 := by decide
  have b11 : getDNat bK 11 = 15000 := by decide
  have c11 : getDNat wK 11 = 0 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, b0, c0, b1, c1, b2, c2, b3, c3, b4, c4, b5, c5, b6, c6, b7, c7, b8, c8, b9, c9, b10, c10, b11, c11]
  push_cast
  linarith



theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013afcf : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x013afcf : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x013afcf : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x013afcf : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 1048576 1334773 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with ((((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he
    · exact shiftHits_mem points E0 I0 1 w0 index0 e he
    · exact shiftHits_mem points E1 I1 2 w1 index1 e he
    · exact shiftHits_mem points E2 I2 5 w2 index2 e he
    · exact shiftHits_mem points E3 I3 6 w3 index3 e he
    · exact shiftHits_mem points E4 I4 7 w4 index4 e he
    · exact shiftHits_mem points E5 I5 8 w5 index5 e he
    · exact shiftHits_mem points E6 I6 9 w6 index6 e he
    · exact shiftHits_mem points E7 I7 10 w7 index7 e he
    · exact shiftHits_mem points E8 I8 11 w8 index8 e he
    · exact shiftHits_mem points E9 I9 12 w9 index9 e he
    · exact shiftHits_mem points E10 I10 13 w10 index10 e he
    · exact shiftHits_mem points E11 I11 14 w11 index11 e he
  have s0 := shiftHits_le_transfer points E0 I0 1 A0 B0 w0 _ 200000000 D0 movedOk0 hvalid (by decide) index0 lengths0 dominant0 ψ hsupport
  have s1 := shiftHits_le_transfer points E1 I1 2 A1 B1 w1 _ 200000000 D1 movedOk1 hvalid (by decide) index1 lengths1 dominant1 ψ hsupport
  have s2 := shiftHits_le_transfer points E2 I2 5 A2 B2 w2 _ 200000000 D2 movedOk2 hvalid (by decide) index2 lengths2 dominant2 ψ hsupport
  have s3 := shiftHits_le_transfer points E3 I3 6 A3 B3 w3 _ 200000000 D3 movedOk3 hvalid (by decide) index3 lengths3 dominant3 ψ hsupport
  have s4 := shiftHits_le_transfer points E4 I4 7 A4 B4 w4 _ 200000000 D4 movedOk4 hvalid (by decide) index4 lengths4 dominant4 ψ hsupport
  have s5 := shiftHits_le_transfer points E5 I5 8 A5 B5 w5 _ 200000000 D5 movedOk5 hvalid (by decide) index5 lengths5 dominant5 ψ hsupport
  have s6 := shiftHits_le_transfer points E6 I6 9 A6 B6 w6 _ 200000000 D6 movedOk6 hvalid (by decide) index6 lengths6 dominant6 ψ hsupport
  have s7 := shiftHits_le_transfer points E7 I7 10 A7 B7 w7 _ 200000000 D7 movedOk7 hvalid (by decide) index7 lengths7 dominant7 ψ hsupport
  have s8 := shiftHits_le_transfer points E8 I8 11 A8 B8 w8 _ 200000000 D8 movedOk8 hvalid (by decide) index8 lengths8 dominant8 ψ hsupport
  have s9 := shiftHits_le_transfer points E9 I9 12 A9 B9 w9 _ 200000000 D9 movedOk9 hvalid (by decide) index9 lengths9 dominant9 ψ hsupport
  have s10 := shiftHits_le_transfer points E10 I10 13 A10 B10 w10 _ 200000000 D10 movedOk10 hvalid (by decide) index10 lengths10 dominant10 ψ hsupport
  have s11 := shiftHits_le_transfer points E11 I11 14 A11 B11 w11 _ 200000000 D11 movedOk11 hvalid (by decide) index11 lengths11 dominant11 ψ hsupport
  have hcancel := moved_cancel points Is ψ transfers (by decide +kernel)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, moved0, moved1, moved2, moved3, moved4, moved5, moved6, moved7, moved8, moved9, moved10, moved11] at hcancel
  refine combine (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hcancel ?_ s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask13AFCF

namespace Mask13BEFC

private def points : List Nat := [2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 1. -/
private def E0 : List Nat := [2, 3, 5, 6, 9, 10, 11, 12, 15, 16]
private def I0 : List (Nat × Nat) := [(0, 1), (1, 2), (3, 4), (4, 5), (6, 3), (7, 8), (8, 9), (9, 10), (11, 12), (12, 13)]
private def A0 : List (List Int) := [
  [], [4168, -147], [-1490, 1018, 210], [-469, 123],
  [2248, 875], [-383, -415], [4837, -129, 2761], [5145, -883, -7187],
  [635, -836, 146], [-29, -256, -595], [], [46, -15, 15],
  [-468, 144], [], [407, -332, -25], [2011, 174, 1148],
  [5116, -879, -7188], [454, -819, -355], [-34, -274, -353], [-303, -509],
  [], [], [486, -1128, -930], [],
  [4416, -725, -6281], [320, 786], [-2094, -1013, 2838], [878, -1021, 133],
  [-557, 1462, -1572], [-2009, 4738, 7191], [], [],
  [], [90, -453], [1092, -2170, -1289], [-5833, -2840, 7918],
  [1366, -1663, 272], [-92, -493, -913], [-1827, 4295, 6479], [-903, -478, 752],
  [], [], [], [],
  [316, -255, 182], [34, 63], [257, 493], [-5953, -2920, 8136],
  [143, 675], [-285, 1077, -929], [], [],
  [], [], [], [70, -310, 203],
  [-1769, 4171, 6339], [-2201, -1085, 1999], [4360, -154], [48, 303, 2024],
  [], [], [], [],
  [], [], [-1126, -391, 1394], [],
  [91, 166, 1267], [-202, -405], [], [],
  [], [], [], [],
  [], [315, 428], [-324, -584], [],
  [], [], [], [],
  [], [], [], [],
  [], [2723, 1032], [], [],
  [], [], [], [],
  [], [], [], [105, -150, 9]]
private def B0 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [-23650, -7716, -11743, 7037], [-21975, 15401, -9928], [2911, -14977, 13977, -10003, -14067, 13334], [],
  [], [], [], [],
  [], [], [11863, -5885, 25330], [-22801, -7069, -11654, 6602],
  [2218, -2561, -17629, -19155], [-9138, -4095, -4191, 25355], [], [],
  [10315, -14471, 13492, -11988, -7605, 10294], [], [], [],
  [], [], [8861, -8597, -824, 27983], [2778, -2945, -20282, -22271],
  [9463, -14565, 13413, -11354, -8186, 10501], [], [-5093, 24269], [],
  [], [], [], [],
  [-9256, -4192, -4373, 26874], [-11594, 849, 19386, -14189, -5695], [], [],
  [], [], [], [],
  [], [], [10903, -5470, 23303], [-24442, -7860, -11956, 7234],
  [-7999, -16508, 12515, -16095], [7256, -7878, -561, 23849], [-12693, 1069, 20941, -14539, -6827], [],
  [], [], [], [],
  [-27555, -5050, -3338], [11495, -5836, 24843], [-12230, 999, 20272, -14236, -6468], [-8409, -17682, 12830, -17067],
  [-8538, -4166, -4525, 25365], [3949, -14159, 13250, -10055, -12632, 12294], [], [],
  [], [], [-19165, -7266, -18775], [-23575, -4369, -2896],
  [-9210, -3904, -4419, 26814], [-12713, 1033, 20876, -14635, -6666], [2044, -2591, -17771, -19081], [-5255, 25047],
  [4569, -14194, 13232, -10090, -11946, 12007], [], [], [],
  [], [], [-19829, -7527, -19444], [-27289, -5005, -3300],
  [-20487, 14364, -9221], [-8467, -17685, 13131, -17197], [7477, -7827, -585, 24137], [2651, -2989, -20387, -22232],
  [], [], [], [],
  [-21492, 15147, -9544], [-16544, -6305, -16222], [-24438, -7933, -11896, 7267], [-11826, 964, 19411, -13928, -5920],
  [-7913, -16437, 12743, -16235], [8905, -8453, -840, 27860], [12526, -15134, 14029, -12971, -6906, 10239], []]
private def w0 : List Nat := [45000, 73936, 85375, 73180, 77479, 85392, 78651, 77424, 79629, 79045, 0, 44998, 81952, 73812, 82749, 77006, 76900, 90785, 79140, 82519, 0, 0, 44880, 80610, 76756, 82354, 79023, 77978, 78356, 76967, 0, 0, 0, 44989, 88874, 80568, 77800, 77089, 77779, 91087, 0, 0, 0, 0, 44989, 77060, 82278, 79951, 84422, 77170, 0, 0, 0, 0, 0, 44991, 76790, 86749, 76417, 82459, 0, 0, 0, 0, 0, 0, 44831, 80694, 84912, 82051, 0, 0, 0, 0, 0, 0, 0, 44985, 73684, 73618, 0, 0, 0, 0, 0, 0, 0, 0, 45000, 74399, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44997]
private def index0 : shiftIndexOk points E0 I0 1 = true := by decide
private def lengths0 : SevenPointCertificate.shiftCheck E0 A0 B0 w0 6 = true := by decide
private def fast0 : SevenPointCertificate.groupRows E0
    (SevenPointCertificate.resZ E0 A0 B0 w0) = true := by decide +kernel
private theorem dominant0 : (SevenPointCertificate.pairsList E0.length).all
    (SevenPointCertificate.shiftRow E0 A0 B0 w0) = true :=
  SevenPointCertificate.shiftRow_of_fast E0 A0 B0 w0 _ lengths0
    (SevenPointCertificate.fast_of_group _ _ fast0)

/-! Shift 2. -/
private def E1 : List Nat := [2, 5, 7, 9, 10, 11, 13, 15]
private def I1 : List (Nat × Nat) := [(0, 2), (3, 5), (5, 6), (6, 4), (7, 9), (8, 10), (10, 7), (11, 13)]
private def A1 : List (List Int) := [
  [], [], [], [],
  [119, -30], [-2186, -1149], [-606, 469], [-9974, 6181, -8559],
  [], [-149, 63], [-589, 139], [2954, -988],
  [-12660, 293, 4310], [], [2034, 817], [-5606, 3524],
  [], [], [2456, -853], [],
  [-5664, 3514, -4831], [1451, 583], [-5157, 131, 1741], [-97, -11],
  [], [], [], [-495, -165],
  [], [-12943, 305, 4399], [-5872, 3655, -5075], [-174, 1758],
  [], [], [], [],
  [-460, 131], [3641, 410], [], [],
  [], [], [], [],
  [], [263, -49], [-39, 322], [],
  [], [], [], [],
  [], [], [2498, 304], [],
  [], [], [], [],
  [], [], [], []]
private def B1 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [-21130, -7182, 15586], [], [], [-23525, 5991],
  [], [], [], [],
  [-18536, -9806, -21073], [-26349, 5904, -4176, 1848], [], [],
  [], [], [], [],
  [-1650, 21486, -15861], [], [-27826, 6292, -4351, 1836], [],
  [], [], [], [],
  [22406, -14380], [-19240, -10258, -21745], [-19766, -6484, 14140], [19375, 10023, 13865],
  [], [], [-27688, 6275, -4331, 1806], [],
  [], [23443, 12031, 16864], [10061, -16007, 22601], [-1838, 23972, -17694],
  [-24292, 6178], [], [], [],
  [-10141, 23175], [-23020, -7674, 16576], [20212, 10326, 14582], [8439, -13557, 18980],
  [], [-26433, 5952, -4216, 1821], [], [],
  [], [], [22486, -14407], [-10218, 23377],
  [-16131, -8519, -18359], [9256, -14771, 20816], [-1796, 24934, -18367], []]
private def w1 : List Nat := [45000, 82950, 75809, 84202, 84558, 119694, 87974, 109451, 0, 44998, 82482, 90048, 63640, 71064, 76580, 117807, 0, 0, 44661, 78191, 84976, 76464, 82127, 84340, 0, 0, 0, 44985, 86595, 66095, 85557, 87298, 0, 0, 0, 0, 44988, 87914, 78598, 86508, 0, 0, 0, 0, 0, 44996, 82232, 83141, 0, 0, 0, 0, 0, 0, 44683, 71886, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index1 : shiftIndexOk points E1 I1 2 = true := by decide
private def lengths1 : SevenPointCertificate.shiftCheck E1 A1 B1 w1 4 = true := by decide
private def fast1 : SevenPointCertificate.groupRows E1
    (SevenPointCertificate.resZ E1 A1 B1 w1) = true := by decide +kernel
private theorem dominant1 : (SevenPointCertificate.pairsList E1.length).all
    (SevenPointCertificate.shiftRow E1 A1 B1 w1) = true :=
  SevenPointCertificate.shiftRow_of_fast E1 A1 B1 w1 _ lengths1
    (SevenPointCertificate.fast_of_group _ _ fast1)

/-! Shift 5. -/
private def E2 : List Nat := [2, 4, 5, 6, 7, 10, 11, 12, 15]
private def I2 : List (Nat × Nat) := [(0, 5), (2, 6), (3, 7), (4, 8), (5, 9), (7, 11), (8, 12), (9, 13), (11, 14)]
private def A2 : List (List Int) := [
  [], [267, 548], [], [],
  [-87, -850], [-31, -164, -297], [478, 225], [-12598, 23534, 3127],
  [-5776, -7960, -8369, 12523], [], [], [-25, -249],
  [971, 227], [], [-10432, 19288, 2576], [179, 288],
  [157, -391], [-443, -410], [], [],
  [-11, -18], [-18, 39], [-99, 271, 120], [],
  [-341, 156], [-5754, -7917, -8297, 12444], [-210, -160], [],
  [], [], [77, -101, 63], [-391, -174],
  [-646, 436], [-1653, -2270, -2384, 3569], [67, 138], [398, -1207],
  [], [], [], [],
  [-980, 2542, 288], [-5987, -8335, -8692, 13076], [37, 49], [-303, -303],
  [358, -339, -238], [], [], [],
  [], [], [77, 180], [368, -1045],
  [-63, -50, 73], [], [], [],
  [], [], [], [],
  [-149, 191, 17], [], [-20, -80], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [293, 96]]
private def B2 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [-25876, -2161], [9915, 4166, 19177], [], [],
  [], [], [], [],
  [], [9594, -30020, -10906], [-23720, -19232, 12646, -12524], [-16592, 20947, -19720],
  [], [], [], [],
  [], [], [], [-14664, 6457, 14702, -19904],
  [-5209, -26297], [11615, -7273, -12719, 22030], [], [],
  [], [], [], [],
  [518, 922, 17754, -17314, 10507], [-20941, -17064, 11087, -11099], [10145, 4273, 19673], [10801, -7384, -12060, 21221],
  [], [], [], [],
  [], [21635, 4987, 5553], [], [313, 267, 18899, -18160, 10703],
  [-13845, 6168, 14052, -17614], [-15746, -13216, 8276, -8379], [], [],
  [], [], [7917, -24783, -9005], [-26171, -2170],
  [-12041, 15188, -14304], [371, 774, 19078, -18624, 11217], [-13820, 6106, 14150, -18598], [10520, -7533, -12039, 20449],
  [], [], [], [5920, 1246],
  [21374, 4966, 5480], [-5075, -25570], [-13529, 17136, -16113], [156, 879, 17627, -17554, 10387],
  [10021, 4214, 19401], [11259, -8273, -13363, 22415], [], [],
  [], [], [4625, 955], [7004, -21534, -7890],
  [20693, 4752, 5316], [168, 652, 18557, -18305, 10903], [-14826, 6327, 14411, -18963], [-23712, -19330, 12467, -12620],
  []]
private def w2 : List Nat := [45000, 95809, 57535, 76547, 83637, 93803, 82087, 82051, 70106, 0, 45000, 64848, 84016, 71209, 95624, 85512, 94414, 64371, 0, 0, 44999, 78254, 94583, 79915, 90978, 70044, 118881, 0, 0, 0, 44996, 81642, 83096, 76812, 83183, 91166, 0, 0, 0, 0, 44623, 74339, 81280, 83612, 96032, 0, 0, 0, 0, 0, 44997, 83411, 95269, 80061, 0, 0, 0, 0, 0, 0, 44996, 76189, 78643, 0, 0, 0, 0, 0, 0, 0, 45000, 57470, 0, 0, 0, 0, 0, 0, 0, 0, 44995]
private def index2 : shiftIndexOk points E2 I2 5 = true := by decide
private def lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 5 = true := by decide
private def fast2 : SevenPointCertificate.groupRows E2
    (SevenPointCertificate.resZ E2 A2 B2 w2) = true := by decide +kernel
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true :=
  SevenPointCertificate.shiftRow_of_fast E2 A2 B2 w2 _ lengths2
    (SevenPointCertificate.fast_of_group _ _ fast2)

/-! Shift 6. -/
private def E3 : List Nat := [3, 4, 5, 6, 7, 9, 10, 11]
private def I3 : List (Nat × Nat) := [(1, 6), (2, 3), (3, 8), (4, 9), (5, 10), (6, 7), (7, 12), (8, 13)]
private def A3 : List (List Int) := [
  [], [], [21, -714], [533, 9],
  [62, -223], [], [15442, -8774, -3813], [12884, 9462, -18489, 1225],
  [], [], [189, -67], [-13, 80],
  [], [-24, -647], [13505, 12877, -15853, -4208], [21383, -12123, 10211],
  [], [], [5958, -3356, 3110], [-364, 151],
  [208, -90], [5418, 4724, -6822, -904], [178, -2541], [-24, 14],
  [], [], [], [-130, 156],
  [9526, -5484, -2454], [8481, -4762, 4286], [-56, 1], [-66, 589],
  [], [], [], [],
  [3793, 3199, -4922, -407], [623, -257], [-38, 574], [],
  [], [], [], [],
  [], [1975, -1140, -524], [], [151, -2223],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], []]
private def B3 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [8946, -6006, -19655, -20821, 8695], [], [], [],
  [], [], [], [],
  [-20378, 17435, -4097], [8002, 21841, 6720, 3127], [], [],
  [], [13635, -9949, -18050, -15630, 6170], [], [],
  [-19600, -16823, 6696], [-20669, 17596, -4081], [3000, -1245, -16321, -20357, 8770], [],
  [], [-3182, -7244, -26651], [], [],
  [3490, 6483, -25264], [-17749, -15193, 6406], [-2990, -6807, -25171], [9141, -6150, -18470, -19331, 7982],
  [], [], [], [],
  [9229, 25116, 7563, 3431], [-14196, 15658, 11987], [], [],
  [-2918, -7003, -26777], [], [], [],
  [362, -372], [], [-16674, 18407, 14106], [3792, 7008, -25541],
  [-18980, -16291, 6783], [9607, 23908, 7516, 3359], [], [],
  [], [352, -376], [8180, 21920, 6838, 3190], [-15323, 16909, 12949],
  [3066, 5720, -23060], [-18650, 15862, -3700], [9862, -6742, -19721, -20477, 8427], []]
private def w3 : List Nat := [45000, 69423, 83172, 84384, 85372, 80752, 103487, 90054, 0, 45000, 90197, 82324, 90655, 90459, 89136, 84560, 0, 0, 42176, 81579, 85554, 70393, 78884, 89783, 0, 0, 0, 44997, 68661, 75704, 84208, 85562, 0, 0, 0, 0, 42548, 81248, 86400, 91305, 0, 0, 0, 0, 0, 44726, 83416, 89095, 0, 0, 0, 0, 0, 0, 45000, 68902, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index3 : shiftIndexOk points E3 I3 6 = true := by decide
private def lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 5 = true := by decide
private def fast3 : SevenPointCertificate.groupRows E3
    (SevenPointCertificate.resZ E3 A3 B3 w3) = true := by decide +kernel
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true :=
  SevenPointCertificate.shiftRow_of_fast E3 A3 B3 w3 _ lengths3
    (SevenPointCertificate.fast_of_group _ _ fast3)

/-! Shift 7. -/
private def E4 : List Nat := [2, 3, 4, 5, 6, 9, 10, 13, 20]
private def I4 : List (Nat × Nat) := [(0, 6), (1, 3), (2, 4), (3, 9), (4, 10), (6, 8), (7, 13), (10, 11), (14, 0)]
private def A4 : List (List Int) := [
  [-430, 213], [94, 186], [-130, -36, -73], [-38, -36],
  [-13562, -282, -6963, 9716], [], [-15192, -6044, 14239], [814, 128, 266],
  [], [], [272, 66, 194], [],
  [-4079, -75, -2105, 2906], [-41, 473], [-168, -185], [-242, -729],
  [-480, 81], [5153, -118], [], [],
  [], [-18, 3], [-33, 166], [-11599, -224, -5937, 8287],
  [-10954, -11448], [-17595, -6947, 16465], [], [],
  [], [], [-410, 130, 8], [-112, 23],
  [-11142, -11644], [64, 13], [], [50, 83],
  [], [], [], [],
  [-2213, -877, 2082], [720, 143, 245], [], [6, 5],
  [-193, -46, -47], [], [], [],
  [], [], [1, 43], [-35, -51],
  [], [-270, 120], [], [],
  [], [], [], [],
  [], [5194, -123], [-103, 266], [],
  [], [], [], [],
  [], [], [], [-12138, -244, -6251, 8670],
  [], [], [], [],
  [], [], [], [],
  [76, -30]]
private def B4 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [-2438, 7009, -9518, -22210, -12669], [-9358, -22766, 4143, -9880], [], [],
  [], [], [], [],
  [], [-2626, 306, 3305, -28298], [3741, 13505, -19475], [-10140, -25196, 4915, -11253],
  [], [], [], [],
  [], [], [-25399, -20017, 6723, -11335], [-2398, -35, 3372, -26946],
  [-2462, 7458, -9627, -22778, -12964], [-9562, -17574, -17910], [], [],
  [-9659, -24657, 4722, -10944], [], [], [-23341, -5551, -4015],
  [-17496, -13929, 4171, -7919], [-2262, 732, 2754, -27733], [-2790, 6692, -8920, -20919, -12295], [-9473, -23364, 4768, -10069],
  [], [3653, 13174, -18995], [], [],
  [13322, 18919, -7319], [-2206, 7312, -9455, -22235, -12583], [-8648, -15825, -16177], [13876, -16721],
  [], [], [], [],
  [], [2343, -9466], [], [-1391, -26006],
  [12378, 17196, -6692], [13463, -16212], [-22162, -17299, 5982, -9823], [-11727, -21626, -22030],
  [], [3596, 13003, -18737], [], [12441, 17599, -6826],
  [-26504, -6283, -4583], [3250, -13138], [-2528, 614, 3095, -29090], [-2610, 6792, -8797, -21058, -12117],
  [-25398, -19899, 6807, -11385], [], [], [],
  [], [], [], [],
  [], [], [-31557, -7516, -5413], [-1355, -25492],
  []]
private def w4 : List Nat := [44987, 83965, 91214, 82838, 74643, 79977, 96495, 94404, 80027, 0, 44993, 75577, 76458, 80870, 90650, 86057, 81840, 77735, 0, 0, 45000, 83946, 83952, 84467, 82762, 79394, 59026, 0, 0, 0, 44988, 82012, 64846, 97794, 76871, 90412, 0, 0, 0, 0, 44499, 92581, 73865, 83970, 90548, 0, 0, 0, 0, 0, 44999, 65473, 59150, 115240, 0, 0, 0, 0, 0, 0, 45000, 91994, 65913, 0, 0, 0, 0, 0, 0, 0, 45000, 74332, 0, 0, 0, 0, 0, 0, 0, 0, 44998]
private def index4 : shiftIndexOk points E4 I4 7 = true := by decide
private def lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 5 = true := by decide
private def fast4 : SevenPointCertificate.groupRows E4
    (SevenPointCertificate.resZ E4 A4 B4 w4) = true := by decide +kernel
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true :=
  SevenPointCertificate.shiftRow_of_fast E4 A4 B4 w4 _ lengths4
    (SevenPointCertificate.fast_of_group _ _ fast4)

/-! Shift 8. -/
private def E5 : List Nat := [2, 3, 4, 5, 7, 9, 12, 13, 17, 20]
private def I5 : List (Nat × Nat) := [(0, 3), (1, 4), (2, 5), (3, 10), (5, 7), (6, 9), (9, 11), (10, 12), (13, 14), (14, 1)]
private def A5 : List (List Int) := [
  [190, 75, -43], [-5006, -801, 12547], [601, -147], [-4316, -1528, 7141],
  [-2218, -1962, 1972], [3896, -344], [-584, 67, -226], [2456, 370, 1588],
  [575, 205], [966, -801], [], [542, 70],
  [-133, 855], [983, -1135, -707], [], [-4522, -1601, 7427],
  [1557, 280, 1013], [1168, 328, 1211], [-689, -1300, -1025], [],
  [], [], [], [-4131, -3049, 2905],
  [2891, -236], [1243, -1446, -934], [636, 154, 648], [3415, 5752, 6683],
  [-3845, -1248], [252, 953, -160], [], [],
  [], [1928, 135, 1220], [3502, 5848, 7041], [-1418, -7, -550],
  [541, -341], [], [1036, -839], [-657, -113, 1620],
  [], [], [], [],
  [317, -114, 121], [998, 352, 1070], [-82, -29], [-520, -1274, -1038],
  [-118, -766, 169], [-174, 700], [], [],
  [], [], [], [],
  [-3356, -1067], [426, -282], [-94, 55], [127, -326, 88],
  [], [], [], [],
  [], [], [-5, -103, 17], [],
  [-343, 925, -260], [-4497, -1415, 7406], [], [],
  [], [], [], [],
  [], [-119, -377], [-5392, -863, 13509], [1065, -1270, -791],
  [], [], [], [],
  [], [], [], [],
  [-756, -358, 69], [2963, 4983, 5766], [], [],
  [], [], [], [],
  [], [], [], [-856, -1295, -959]]
private def B5 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [-6763, 9351, -17762, -16747, 11304], [-19627, -18780, 834, 5053], [-16309, 6254, -60, -19260], [],
  [], [], [], [],
  [], [], [-699, 23086], [-14872, -23558, 2385, 2235, -134, -169],
  [23756, -4151, -10686], [-19397, 7060, -105, -22804], [], [],
  [], [], [], [],
  [-1162, 28656, 522, -3195], [7198, -16228, 10062, 16535], [-10815, -26027, 2207, -728, -1703, 2166], [-20790, -19499, 1522, 4610],
  [8239, 19473, 18501], [], [], [-16556, 6310, -164, -19645],
  [], [], [], [-5147, 9188, -16563, -16100, 11751],
  [-4060, 26506, 8813, 7686], [8740, -18524, 11316, 19223], [-10823, -27325, 2248, -2568, -2647, 3148], [25032, -4520, -11163],
  [], [], [], [],
  [], [-570, 27395, 66, -2707], [-20610, -19820, 1294, 4394], [8129, 19312, 18365],
  [-3569, 25664, 8750, 7374], [], [25967, -4604, -11617], [],
  [], [], [], [5609, 12334, 25299],
  [-5739, 8860, -16447, -15678, 10937], [4731, 10448, 21256], [698, 23179, 16175], [-19354, -18990, 627, 4799],
  [-3906, 24764, 8213, 7232], [-17255, -23665, 2619, 3919, 595, -1182], [], [],
  [], [], [-698, 23291], [-6459, 9515, -17830, -16920, 11669],
  [5410, 11865, 24363], [-11855, -25094, 2227, -568, -1583, 1801], [7056, 16750, 15821], [8761, -18862, 11434, 19283],
  [-19012, 6996, -161, -22489], [], [], [],
  [], [], [], [-683, 27403, 353, -2922],
  [-6245, 8772, -16560, -15468, 10619], [678, 21994, 15278], [-3771, 26527, 8931, 7593], [7278, -16226, 9950, 16409],
  [], [], [], [],
  [], [], [], [],
  [699, 23117, 16308], [-785, 28750, 687, -3256], [-15880, -23322, 2375, 2414, 40, -569], []]
private def w5 : List Nat := [44997, 77039, 85191, 76032, 76576, 77305, 82611, 92415, 77134, 81713, 0, 44983, 72655, 78060, 74144, 77274, 90654, 76221, 93165, 80655, 0, 0, 45000, 78790, 74961, 79657, 79986, 77348, 77532, 85458, 0, 0, 0, 44737, 76614, 84889, 82048, 80935, 81907, 80718, 0, 0, 0, 0, 44992, 78364, 82585, 90817, 82856, 82065, 0, 0, 0, 0, 0, 45000, 75292, 73231, 84118, 78811, 0, 0, 0, 0, 0, 0, 44998, 74190, 77181, 76103, 0, 0, 0, 0, 0, 0, 0, 44991, 75157, 77917, 0, 0, 0, 0, 0, 0, 0, 0, 44964, 76261, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44833]
private def index5 : shiftIndexOk points E5 I5 8 = true := by decide
private def lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 6 = true := by decide
private def fast5 : SevenPointCertificate.groupRows E5
    (SevenPointCertificate.resZ E5 A5 B5 w5) = true := by decide +kernel
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true :=
  SevenPointCertificate.shiftRow_of_fast E5 A5 B5 w5 _ lengths5
    (SevenPointCertificate.fast_of_group _ _ fast5)

/-! Shift 9. -/
private def E6 : List Nat := [2, 3, 6, 7, 9, 11, 12, 13, 16, 20]
private def I6 : List (Nat × Nat) := [(0, 4), (1, 5), (4, 7), (5, 8), (6, 10), (8, 11), (9, 12), (10, 13), (12, 14), (14, 2)]
private def A6 : List (List Int) := [
  [-332, 367, 40], [], [3722, -6212], [1235, -428],
  [-39, 313], [224, -381, -19], [-71, 300, 194], [-671, -229, -304],
  [-6977, 6, 6180], [-160, 1954, 1446], [], [223, -121],
  [1076, -425], [], [86, -244, 92], [-106, -1219, -351],
  [-1216, -410, -570], [-5961, 540, 6085], [619, -1943, -658], [4231, 1810, -14644],
  [], [], [], [1221, -1709, -664],
  [-1517, -510, -707], [5347, -1811], [-6507, 71, 5827], [600, -1872, -667],
  [-464, 3863, 3099], [1272, -416], [], [],
  [], [382, -454, -347], [-6052, 546, 6212], [-5816, 72, 5232],
  [644, -1981, -715], [-4405, -1166, 3899], [637, 266, -2206], [-81, -156],
  [], [], [], [],
  [-317, 509, 98], [-2627, -608, 2777], [], [4502, -1515],
  [-714, -833], [761, -863, -53], [], [],
  [], [], [], [144, -123, -176],
  [3932, 1631, -13635], [-965, 502], [-174, -259], [-58, 945],
  [], [], [], [],
  [], [], [-431, 142], [-713, -870],
  [], [1444, -2045, 7], [], [],
  [], [], [], [],
  [], [], [978, -1088, -127], [3888, -6470],
  [], [], [], [],
  [], [], [], [],
  [361, -404, -154], [-5614, 513, 5640], [], [],
  [], [], [], [],
  [], [], [], [-192, -25, 296]]
private def B6 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [23985, 4366, -14598], [-10942, 9725, 543, -25329], [11195, -21604, -12310, -13991], [],
  [], [], [], [],
  [], [], [-21865, 9300, -15187, -6761], [-12558, 4388, 21342, -7391],
  [9899, 6007, 13878, 18123, 16350, -393], [-14999, 5307, 24979, -7429], [], [],
  [-9536, -12036, -24368], [], [], [],
  [], [21644, 3806, -12957], [-15212, 4396, 8307, 20743], [5927, 12012, 9573, 19129, 12005, 2141],
  [10039, -18158, -9989, -11796], [], [], [],
  [], [], [], [-20671, 8923, -14263, -6425],
  [-10291, 9003, 460, -23694], [-22642, -4356, 5918], [], [-9210, -11611, -23545],
  [], [], [], [],
  [], [16550, -15794, 13080, 3575, -5936], [16298, -15894, 13342, 3888, -5847], [20657, -10188],
  [-16480, 4503, 9046, 21899], [5250, 13623, 9312, 19812, 10895, 2653], [-11177, 9434, 767, -25321], [],
  [], [], [], [],
  [-6646, -6983, 21600], [17283, -17115, 14256, 4407, -6210], [-26433, -5004, 6838], [-16304, 4709, 9296, 21901],
  [-14905, 5219, 25109, -7847], [10021, -18430, -10158, -11983], [], [],
  [], [], [23869, 4296, -14348], [-7880, -8276, 25625],
  [-10685, 9306, 686, -24425], [-27640, -5290, 7188], [5017, 14727, 9012, 20732, 11510, 3145], [-8586, -10851, -21935],
  [11046, -21544, -12245, -13967], [], [], [],
  [], [], [-7948, -8350, 25866], [17267, -16425, 13707, 3650, -6201],
  [-20584, 9744, -14195, -6455], [-15025, 4645, 8424, 20840], [8354, 7496, 11947, 17720, 14327, 394], [-12572, 4359, 21423, -7294],
  [], [], [], [],
  [], [], [], [17419, -17255, 14149, 4314, -6297],
  [20467, -9987], [-21605, 10687, -14881, -6809], [8825, 6715, 12347, 17769, 14804, 339], []]
private def w6 : List Nat := [44985, 73032, 71247, 82413, 82566, 82712, 92017, 80266, 75282, 76894, 0, 44996, 73318, 80715, 91661, 93391, 77257, 76994, 77723, 73864, 0, 0, 45000, 86286, 78364, 75742, 77659, 79890, 78664, 87368, 0, 0, 0, 44975, 77522, 76031, 77051, 76019, 79352, 82416, 0, 0, 0, 0, 44981, 76466, 72928, 74098, 81849, 82809, 0, 0, 0, 0, 0, 44995, 75453, 86309, 82364, 76974, 0, 0, 0, 0, 0, 0, 44989, 73377, 80593, 93753, 0, 0, 0, 0, 0, 0, 0, 45000, 85430, 74710, 0, 0, 0, 0, 0, 0, 0, 0, 44982, 76298, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44991]
private def index6 : shiftIndexOk points E6 I6 9 = true := by decide
private def lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 6 = true := by decide
private def fast6 : SevenPointCertificate.groupRows E6
    (SevenPointCertificate.resZ E6 A6 B6 w6) = true := by decide +kernel
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true :=
  SevenPointCertificate.shiftRow_of_fast E6 A6 B6 w6 _ lengths6
    (SevenPointCertificate.fast_of_group _ _ fast6)

/-! Shift 10. -/
private def E7 : List Nat := [2, 3, 5, 6, 7, 10, 17, 20]
private def I7 : List (Nat × Nat) := [(0, 9), (1, 10), (3, 11), (4, 12), (5, 13), (7, 14), (13, 0), (14, 3)]
private def A7 : List (List Int) := [
  [], [-178, 11], [], [-555, -1315],
  [-12950, -2802, -9247], [-22254, -975, 8373, 2288], [], [303, 1212],
  [], [-146, 261], [-176, -414], [-8032, -1677, -5679],
  [311, -3734], [-96, -187], [2292, -8012, 7473], [1303, 2004],
  [], [], [], [],
  [-22501, -2784, 7705, 5587], [4453, -22211, 16180], [249, 1217], [-122, 2],
  [], [], [], [-6548, -639, 2092, 887],
  [-681, -1171], [], [1757, 2662], [-567, -590],
  [], [], [], [],
  [], [], [], [2336, -998],
  [], [], [], [],
  [], [], [2215, -980], [197, -2267],
  [], [], [], [],
  [], [], [-1604, -297, -1070], [-9499, -849, 3434, 1850],
  [], [], [], [],
  [], [], [], [1076, -6091, 4063]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [], [-1831, 17144, -16845, 14895], [-18554, 20076, -7064],
  [8405, -20393, 16308], [], [], [],
  [], [], [-18550, 9357, -18999], [8040, 7835, -22606, 4315, -10540],
  [5699, 7517, -28982, 6859, -5927], [-17422, 18831, -6617], [], [],
  [], [], [], [-1684, 14508, -14303, 12938],
  [-10023, -17549, 17077], [5479, 7144, -27044, 6383, -5803], [7271, -17409, 14492], [],
  [], [], [], [-17309, 8735, -17732],
  [198, 25], [-10233, -17816, 17409], [], [8141, -19592, 15839],
  [], [], [], [6778, -2269, -26615],
  [], [6598, -2229, -25913], [-599, -600], [-9305, -15797, 15438],
  [5289, 7382, -29468, 7133, -5194], [], [], [],
  [], [], [6190, -2069, -24206], [-18154, 9304, -18775],
  [-2203, 16281, -16163, 14306], [-15352, 16585, -5813], [], [],
  [], [], [], [],
  [], [-1844, 14752, -14620, 12982], [1762, 5263, -28035, 7767, 409], []]
private def w7 : List Nat := [45000, 82374, 69444, 84895, 106944, 91422, 79855, 80060, 0, 44994, 84893, 70677, 83037, 83997, 74103, 81373, 0, 0, 45000, 91702, 89767, 81214, 88494, 90734, 0, 0, 0, 42576, 84857, 91276, 81057, 85449, 0, 0, 0, 0, 45000, 68565, 83208, 81704, 0, 0, 0, 0, 0, 45000, 92479, 89575, 0, 0, 0, 0, 0, 0, 44808, 70826, 0, 0, 0, 0, 0, 0, 0, 42260]
private def index7 : shiftIndexOk points E7 I7 10 = true := by decide
private def lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 5 = true := by decide
private def fast7 : SevenPointCertificate.groupRows E7
    (SevenPointCertificate.resZ E7 A7 B7 w7) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7
    (SevenPointCertificate.fast_of_group _ _ fast7)

/-! Shift 11. -/
private def E8 : List Nat := [2, 4, 5, 6, 9, 16, 17, 20]
private def I8 : List (Nat × Nat) := [(0, 10), (2, 7), (3, 12), (4, 13), (6, 11), (12, 0), (13, 1), (14, 4)]
private def A8 : List (List Int) := [
  [-384, 1107], [2218, 884], [-3044, 3612], [-4062, 3913, 4678],
  [], [], [], [10349, -2398, 6289],
  [], [], [-11591, 5051], [],
  [-5695, 5667, 6774], [-13, 245], [], [],
  [], [], [-31, 161], [143, 127],
  [], [-56, -414], [10020, -2323, 6093], [],
  [], [], [], [-653, -685],
  [85, -528], [3504, -813, 2134], [], [254, 100],
  [], [], [], [],
  [], [], [-216, -2455], [-2266, 10675],
  [], [], [], [],
  [], [-1790, 2141], [-3885, 3758, 4499], [-129, -115],
  [], [], [], [],
  [], [], [-897, 370], [-770, -799],
  [], [], [], [],
  [], [], [], [63, 242]]
private def B8 : List (List Int) := [
  [], [], [], [],
  [], [4090, -24294, -11964, -8965], [-22836, -12608, -1250], [9419, -22114, -17345],
  [-25862, 6116], [], [], [],
  [], [5153, -26317], [-23274, 12168, -438], [-26397, 3801, -5150],
  [19568, -15884], [], [], [],
  [19293, -11238, 15206], [], [], [-27553, -15201, -1516],
  [-25077, 3628, -4869], [9510, -22520, -17926], [21202, -12323, 16609], [],
  [-26286, 6216], [], [], [3797, -23076, -11284, -8628],
  [8419, -19735, -15658], [], [], [],
  [], [], [], [],
  [], [], [3693, -23036, -11210, -8696], [-23623, -13162, -1290],
  [-26941, 14131, -460], [], [], [],
  [], [], [-26581, 13879, -451], [4037, -24630, -12066, -9171],
  [5166, -26611], [18172, -10569, 14281], [], [],
  [], [], [], [],
  [], [-28650, 4037, -5500], [19387, -15757], []]
private def w8 : List Nat := [44931, 84401, 87123, 84028, 84723, 78478, 85899, 68449, 0, 45000, 112006, 74053, 114477, 84039, 85503, 83111, 0, 0, 44998, 76135, 83513, 82712, 67883, 70373, 0, 0, 0, 44954, 83505, 82476, 77368, 82560, 0, 0, 0, 0, 45000, 73714, 82954, 114045, 0, 0, 0, 0, 0, 44610, 85232, 76629, 0, 0, 0, 0, 0, 0, 44952, 88730, 0, 0, 0, 0, 0, 0, 0, 44996]
private def index8 : shiftIndexOk points E8 I8 11 = true := by decide
private def lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 4 = true := by decide
private def fast8 : SevenPointCertificate.groupRows E8
    (SevenPointCertificate.resZ E8 A8 B8 w8) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8
    (SevenPointCertificate.fast_of_group _ _ fast8)

/-! Shift 12. -/
private def E9 : List Nat := [3, 4, 5, 9, 13, 15, 16, 17, 20]
private def I9 : List (Nat × Nat) := [(1, 7), (2, 8), (3, 13), (6, 12), (10, 14), (11, 0), (12, 1), (13, 2), (14, 5)]
private def A9 : List (List Int) := [
  [], [], [-11611, -9189, -693, -3047], [-7521, 23537, -3422],
  [-101, 547], [2807, 7080], [-522, -178], [-155, 334, -318],
  [], [], [41, 82], [25, 356],
  [-12220, -9637, -715, -3250], [-19, 1232], [-294, -119], [-128, 319, -172],
  [], [-7435, -8973], [], [],
  [-123, 83], [], [2604, 6548], [-1121, -359],
  [-119, 48, 64], [], [55, 293], [],
  [], [], [], [],
  [-7358, -8884], [-203, -67], [447, -61, -122], [-103, -135],
  [], [], [], [],
  [-769, 141, 225], [242, 396], [142, 220], [264, 1392],
  [-4206, -3303, -238, -1133], [], [], [],
  [], [], [], [],
  [-6276, 19877, -2842], [-324, 219], [], [],
  [], [], [], [],
  [-992, 3071, -453], [-13617, -10775, -813, -3590], [-53, 109], [],
  [], [], [], [],
  [], [], [503, -624], [-104, 1545],
  [], [], [], [],
  [], [], [], [],
  [-210, 273, -572]]
private def B9 : List (List Int) := [
  [], [], [], [],
  [], [-12637, -7950, -17954], [4148, 8632, 19226, 10619, -11935], [-6553, -20261, 8860],
  [-15531, -9482, 20315, 11292], [-27684, -13592, 16349, -456], [], [],
  [], [], [-19511, -26945, -1501], [-12632, -7985, -17983],
  [4645, 10263, 19308, 11470, -12838], [6460, 2138, 22892, -16294], [10976, 23095], [6794, 8511],
  [], [-27471, -13470, 16065, -496], [], [],
  [], [], [-10614, 5025, -21323], [8771, 10939],
  [5038, 23037], [], [], [],
  [], [], [], [-16050, -22041, -1294],
  [-12113, 5854, -24076], [-14061, -19448, -1062], [-14767, -9626, 19955, 10612], [6459, 2272, 23773, -16351],
  [], [], [], [],
  [], [], [], [-14554, 7111, -28595],
  [-6399, -19699, 8597], [10752, 22600], [], [],
  [], [], [], [],
  [-7077, -21800, 9503], [4384, 9896, 18472, 11320, -11709], [-14633, -9151, 19294, 10430], [-24052, -11701, 13990, -479],
  [], [], [], [],
  [], [4143, 9867, 19897, 11464, -12779], [-12913, -8165, -18376], [5823, 2104, 21665, -14858],
  [], [-19418, -9317, 11091, -461], [], [],
  [], [], [], [],
  [4312, 9967, 20435, 11721, -12978], [5022, 23061], [6079, 2210, 22058, -15395], [-14284, -8941, 18745, 9943],
  []]
private def w9 : List Nat := [45000, 59067, 75854, 79056, 81951, 89837, 84156, 93389, 76433, 0, 44999, 114062, 79531, 91070, 64546, 92655, 80196, 71416, 0, 0, 44998, 60278, 76439, 65927, 89215, 79743, 90366, 0, 0, 0, 45000, 76030, 88199, 83817, 91433, 82744, 0, 0, 0, 0, 44965, 88670, 81050, 83475, 76435, 0, 0, 0, 0, 0, 45000, 74431, 97871, 92140, 0, 0, 0, 0, 0, 0, 44468, 74889, 81729, 0, 0, 0, 0, 0, 0, 0, 44966, 83169, 0, 0, 0, 0, 0, 0, 0, 0, 44976]
private def index9 : shiftIndexOk points E9 I9 12 = true := by decide
private def lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private def fast9 : SevenPointCertificate.groupRows E9
    (SevenPointCertificate.resZ E9 A9 B9 w9) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9
    (SevenPointCertificate.fast_of_group _ _ fast9)

/-! Shift 13. -/
private def E10 : List Nat := [2, 3, 4, 7, 9, 12, 15, 16]
private def I10 : List (Nat × Nat) := [(0, 7), (1, 8), (2, 9), (5, 11), (6, 13), (9, 14), (11, 1), (12, 2)]
private def A10 : List (List Int) := [
  [], [], [-328, -229], [],
  [5379, -117, -17106], [-707, -9858], [], [-782, 178],
  [], [-88, 25], [3559, -4166], [1688, -790],
  [-5750, 5582], [], [-52, -8], [2822, -735, 10736],
  [], [], [667, 67], [3112, 4, -9669],
  [], [309, 359], [1275, -326, 4754], [],
  [], [], [], [-74, -629],
  [1066, 1213], [3117, -831, 11695], [], [],
  [], [], [], [],
  [], [], [29, 15], [],
  [], [], [], [],
  [], [35, 50], [2851, -3318], [692, 94],
  [], [], [], [],
  [], [], [637, -540], [3140, -5, -9818],
  [], [], [], [],
  [], [], [], [-1007, 821]]
private def B10 : List (List Int) := [
  [], [], [], [],
  [], [], [-6428, -21891, -19678], [-15432, 19318],
  [-4435, -27009, 440], [], [], [],
  [], [], [-11974, 10998, 16931, 14885], [-6465, -21847, -19425],
  [8840, -23251], [-4750, -28831, 486], [], [],
  [], [], [23617, 3397, -11087], [-12137, 11321, 17722, 15461],
  [-12415, -15057, -17387], [25302, 7746], [14207, 19021, -7822], [],
  [], [], [], [],
  [], [], [-14483, -17556, -20281], [8868, -23341],
  [], [], [], [],
  [], [27433, 3927, -12875], [-11977, 11009, 16951, 14819], [-14483, -17583, -20084],
  [15397, 20383, -8573], [], [], [],
  [], [], [], [-12091, 11448, 17618, 15420],
  [-15633, 19638], [17001, 22469, -9362], [], [],
  [], [], [], [22800, 3280, -10703],
  [-5790, -19368, -16940], [24896, 7612], [-4150, -25152, 455], []]
private def w10 : List Nat := [45000, 82532, 89054, 85842, 103921, 115115, 74612, 89399, 0, 44999, 75797, 84816, 116788, 73312, 81370, 68990, 0, 0, 44976, 83598, 73535, 81407, 84171, 78570, 0, 0, 0, 44979, 88695, 66525, 78729, 87742, 0, 0, 0, 0, 45000, 83698, 88497, 85219, 0, 0, 0, 0, 0, 44999, 74965, 86087, 0, 0, 0, 0, 0, 0, 44965, 82182, 0, 0, 0, 0, 0, 0, 0, 44915]
private def index10 : shiftIndexOk points E10 I10 13 = true := by decide
private def lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 4 = true := by decide
private def fast10 : SevenPointCertificate.groupRows E10
    (SevenPointCertificate.resZ E10 A10 B10 w10) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10
    (SevenPointCertificate.fast_of_group _ _ fast10)

/-! Shift 14. -/
private def E11 : List Nat := [2, 3, 4, 6, 7, 11, 15, 20]
private def I11 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (4, 11), (5, 12), (8, 14), (11, 2), (14, 6)]
private def A11 : List (List Int) := [
  [], [], [7207, 12875, 259, -21633], [],
  [-553, 495], [535, -318], [100, -183], [24026, -5623, 11196],
  [], [1360, 3972, -818, -5958], [156, -1335], [-1182, 977],
  [-2325, 7688, -1437], [-110, -214], [175, 425], [],
  [], [], [], [-4265, 13987, -2551],
  [677, 912], [1228, 305], [], [],
  [], [], [], [],
  [410, -256], [30, -55], [], [28, 14642, -8543, -17477],
  [], [], [], [],
  [549, 570], [17, 92], [8687, -1773, 4240], [-97, 219],
  [], [], [], [],
  [], [7459, -2115, 3214], [1386, 5622, -1780, -7915], [261, 364],
  [], [], [], [],
  [], [], [-762, 2538, -486], [868, 213],
  [], [], [], [],
  [], [], [], []]
private def B11 : List (List Int) := [
  [], [], [], [],
  [], [], [-22046, -2169, -11900], [-21, -684],
  [-3073, -22707, 2255], [], [], [],
  [], [], [-5991, 27082, -2086], [19763, 2703, -12087],
  [], [-3525, -26144, 2615], [], [],
  [], [], [1157, -17599, -14353, 15875], [14492, -10533, -25087, 7463, 5339],
  [15382, -10237, -24985, 6913, 4900], [22873, 3176, -14070], [-73, -140], [],
  [], [], [], [],
  [8538, -12670, -21316], [13541, -9708, -23276, 6775, 4896], [23439, 3757, -13884], [-3538, -27387, 2684],
  [], [], [], [-23695, -2331, -12769],
  [1324, -14960, -12591, 13684], [-5062, 25519, -2740], [-23861, -2351, -12850], [9222, -13688, -23040],
  [6597, -10799, -21649, 9851, 7229], [], [], [],
  [], [], [], [1215, -17268, -14609, 15435],
  [-5409, 27303, -2958], [19310, -7226, -21914, 2609, 1701], [], [],
  [], [], [], [],
  [], [1319, -15006, -12563, 13775], [8128, -12047, -20286], []]
private def w11 : List Nat := [45000, 93493, 85708, 68127, 85581, 91412, 88380, 83265, 0, 42309, 84770, 83320, 72207, 85778, 81304, 92801, 0, 0, 45000, 108981, 82120, 82919, 81545, 68273, 0, 0, 0, 45000, 81498, 79837, 82433, 90357, 0, 0, 0, 0, 44967, 81092, 75996, 83500, 0, 0, 0, 0, 0, 41477, 69277, 91263, 0, 0, 0, 0, 0, 0, 44635, 88824, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index11 : shiftIndexOk points E11 I11 14 = true := by decide
private def lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 5 = true := by decide
private def fast11 : SevenPointCertificate.groupRows E11
    (SevenPointCertificate.resZ E11 A11 B11 w11) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11
    (SevenPointCertificate.fast_of_group _ _ fast11)

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I0 w0 ++ shiftHits I1 w1 ++ shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2547704, [49798, 65647, 52818, 65723, 56135, 45692, 59659, 85919, 65222, 50476, 77079, 74923, 58224, 52228, 70761, 57998, 54050, 66406, 70761, 59457, 65205, 64542, 69494, 74603, 63976, 56036, 67737, 66223, 62717, 82888, 42541, 74584, 75766, 70652, 54003, 52747, 59338, 58784, 70832, 76060]),
  (2713978, [56947, 44664, 84517, 63293, 61155, 63553, 117849, 69300, 80385, 86446, 91050, 75283, 61856, 73382, 28286, 79816, 82367, 27929, 45691, 46620, 49411, 65123, 85887, 117157, 44176, 65716, 67176, 74292, 82054, 54980, 85261, 71798, 62173, 107740, 36719, 85937, 50711, 73370, 31178, 62730]),
  (2654413, [62186, 72255, 96326, 75576, 78181, 109917, 50792, 68031, 114821, 43945, 86322, 45506, 27874, 64890, 49123, 74793, 74612, 71126, 36290, 52346, 63840, 124025, 73210, 68182, 50215, 69424, 75890, 33652, 29888, 60582, 50781, 83414, 71921, 14295, 73742, 58887, 72436, 73710, 104764, 46643]),
  (2534217, [96663, 65103, 85588, 59082, 28659, 38784, 99395, 43461, 20293, 23310, 88373, 85706, 52638, 70196, 88378, 100074, 69223, 83781, 75931, 68040, 95987, 43705, 55979, 80351, 38023, 82230, 40550, 34403, 43038, 55079, 62118, 46866, 64022, 65217, 107552, 64093, 75860, 46465, 45662, 44339]),
  (2390100, [65941, 51374, 75931, 40143, 32254, 103251, 48002, 50723, 62224, 82411, 37585, 65105, 42833, 58747, 63884, 72081, 42975, 103994, 28827, 71621, 55843, 32054, 35847, 71857, 36289, 49760, 47763, 119327, 83893, 95193, 75240, 62289, 50741, 51016, 60993, 37042, 50454, 50786, 63560, 60247]),
  (2786099, [58389, 64998, 81402, 47922, 106947, 85306, 28106, 86759, 59346, 30283, 86136, 60571, 69239, 61612, 73264, 109593, 46941, 69881, 86575, 83287, 57660, 60750, 74480, 26823, 89147, 80356, 58114, 102198, 86712, 47811, 74893, 71343, 100262, 76463, 57533, 80445, 51200, 109679, 39960, 43713]),
  (2434206, [74524, 61198, 67848, 62866, 83301, 15431, 38661, 37166, 90764, 107143, 87948, 63625, 85256, 15202, 78323, 77292, 54585, 36336, 76068, 14947, 66459, 48921, 56860, 44388, 69243, 74605, 49960, 67913, 86892, 46682, 59787, 79950, 19967, 27480, 79391, 59900, 83380, 56691, 56769, 70484]),
  (2667746, [87169, 118187, 44777, 81813, 60288, 20911, 58355, 37266, 56132, 71545, 65741, 48794, 81787, 127232, 57179, 51496, 64003, 52996, 65977, 76318, 39978, 76198, 56333, 48505, 43638, 22527, 115230, 85250, 89755, 64017, 69295, 77184, 96433, 54569, 99981, 62387, 55351, 61286, 73386, 48477]),
  (2327961, [67632, 105796, 64413, 80414, 71008, 99115, 80256, 46065, 19190, 63666, 50218, 66816, 84384, 53728, 28407, 57581, 65982, 53713, 97014, 18725, 64697, 42461, 50183, 41691, 74053, 16362, 37776, 53046, 24410, 69149, 50515, 48986, 59303, 43880, 23725, 69241, 60676, 91321, 56440, 75923]),
  (2338100, [48319, 32519, 32030, 52189, 43985, 51266, 75133, 52512, 86440, 68751, 12392, 43555, 71249, 46115, 31912, 45423, 68730, 46600, 68382, 110858, 46207, 40340, 64665, 58141, 75836, 95491, 45636, 18932, 40297, 74985, 89817, 86064, 104723, 48297, 78182, 77767, 41427, 40576, 43901, 78456]),
  (2699186, [38439, 54743, 26179, 24902, 85554, 81913, 70600, 70990, 64887, 91350, 70048, 30966, 99711, 81191, 84880, 63005, 57311, 108085, 56922, 57233, 96131, 81934, 31421, 76795, 74698, 64364, 78181, 12160, 98263, 50828, 63527, 38483, 57367, 93305, 54899, 68017, 82045, 80452, 96771, 80636]),
  (2493263, [52278, 56181, 58089, 65174, 75199, 68053, 17560, 59119, 59793, 64251, 26824, 113391, 29789, 91298, 82067, 47137, 92440, 54544, 59165, 66695, 64523, 72511, 118621, 24071, 58458, 49488, 56758, 39983, 71376, 58194, 90239, 52252, 30250, 98667, 54155, 48888, 80535, 46894, 67804, 70549]),
  (2756899, [48152, 57506, 44072, 34391, 50553, 90351, 71159, 56755, 80464, 72039, 65609, 36357, 94850, 92452, 90659, 54117, 76350, 98349, 84846, 71027, 82520, 60116, 16521, 84092, 94039, 71472, 80898, 29351, 81535, 40743, 61904, 87589, 38657, 106111, 50257, 63192, 77062, 80531, 98724, 81527]),
  (2524017, [58907, 63665, 40688, 69541, 56051, 61508, 95605, 66488, 95575, 73538, 1857, 54078, 91600, 47606, 44308, 64035, 35263, 24054, 59377, 103107, 80720, 59015, 74439, 49186, 74754, 115640, 56964, 26806, 63212, 97101, 65178, 79270, 92945, 56777, 63484, 69230, 58065, 50568, 46403, 37409]),
  (2515704, [98129, 34790, 77738, 63076, 98954, 14824, 37500, 43855, 105864, 86236, 78227, 86199, 104145, 15726, 73034, 62418, 79251, 47660, 60750, 59474, 71204, 46026, 55923, 72422, 88922, 55454, 55586, 78659, 75205, 42354, 47384, 57644, 33083, 26781, 66608, 48373, 83942, 63843, 68852, 49589])
]
private def row1 : MatrixRow := [
  (2610165, [71002, 65287, 49585, 68315, 59170, 68141, 51383, 78785, 66781, 59282, 73962, 73816, 63087, 51451, 73082, 58616, 51022, 53976, 80108, 61909, 61836, 76639, 70397, 80558, 76072, 52311, 67999, 57768, 73366, 81561, 50270, 65735, 79217, 65547, 59484, 62242, 67131, 48467, 54404, 80401]),
  (2635815, [54065, 42534, 83365, 67730, 66471, 54651, 131341, 78419, 107114, 47178, 90215, 76440, 58812, 71932, 26138, 49147, 74751, 58087, 52760, 37964, 46821, 52726, 67304, 93158, 31293, 42735, 55672, 67461, 110248, 61734, 89341, 55062, 63042, 86951, 46862, 91770, 50229, 72360, 48474, 73458]),
  (2548999, [84614, 49380, 64498, 67679, 105153, 35449, 44667, 39425, 85839, 119197, 92160, 96067, 96464, 18689, 61236, 80648, 61505, 47379, 68685, 49096, 47684, 52364, 51802, 49929, 69665, 76855, 38456, 73083, 70488, 49127, 57205, 80953, 19783, 43031, 84841, 44877, 77098, 61252, 69442, 63234]),
  (2612967, [85342, 95737, 85511, 47302, 69169, 53786, 94601, 48289, 36249, 30814, 79012, 92873, 54956, 58424, 88895, 83748, 41246, 79207, 77757, 67832, 71246, 26517, 69381, 93106, 57514, 73662, 60084, 45550, 26965, 45760, 87700, 42573, 74033, 90201, 103108, 54936, 82655, 29499, 64859, 42868]),
  (2372847, [41285, 45539, 65775, 68658, 39906, 90104, 47548, 48076, 63692, 55801, 56786, 21779, 66413, 43619, 74038, 73811, 51006, 83542, 37390, 81260, 64508, 59198, 42222, 74625, 46548, 44844, 56223, 120278, 77811, 98196, 87335, 51021, 31404, 52502, 50165, 71102, 65786, 12190, 70510, 40351]),
  (2669848, [67786, 50210, 77643, 115279, 46277, 55580, 58957, 104917, 57839, 88741, 40501, 55505, 41023, 66440, 69699, 18221, 41098, 63672, 53360, 75842, 92975, 72081, 46075, 76304, 84492, 71317, 61580, 98250, 31265, 31484, 71688, 41689, 54777, 71550, 101912, 90451, 55158, 89406, 79761, 99043]),
  (2388095, [53961, 31394, 38587, 74628, 62727, 69263, 30960, 62739, 54195, 52806, 38584, 99950, 25049, 101438, 63443, 53549, 83567, 64995, 69784, 42045, 80692, 69195, 114977, 17467, 47820, 64233, 47331, 64894, 72132, 47122, 59671, 61566, 45695, 108235, 50627, 33837, 74741, 40477, 75724, 37995]),
  (2650480, [79957, 96542, 25493, 79160, 69840, 30750, 47429, 50355, 63234, 80388, 76961, 57182, 103765, 95766, 57527, 68744, 72941, 73606, 42426, 64416, 50390, 71229, 69894, 38484, 42001, 26748, 121759, 76998, 68559, 76629, 67725, 56598, 99240, 72343, 105802, 70875, 23770, 69096, 70535, 35323]),
  (2446879, [73590, 110775, 70712, 79644, 92949, 85225, 77700, 46740, 10385, 59147, 36365, 57519, 93681, 69627, 36125, 62198, 88169, 49718, 79097, 32155, 77234, 67342, 34166, 54126, 78059, 26373, 28808, 58690, 35903, 65681, 63651, 60526, 71075, 44579, 22811, 58893, 59484, 77377, 64500, 86080]),
  (2503676, [26334, 42317, 52433, 65111, 54320, 55909, 90472, 62294, 89880, 77552, 15359, 57393, 76731, 80376, 48293, 53470, 77504, 36682, 79958, 108295, 74560, 23451, 66392, 61585, 68497, 109130, 44885, 47634, 51829, 79836, 43655, 78849, 109466, 25264, 75312, 57359, 58145, 45429, 64938, 66777]),
  (2526040, [69544, 107400, 13927, 67578, 47414, 34657, 56858, 47647, 57858, 58474, 91262, 47623, 84698, 105087, 62343, 52265, 65156, 41599, 55003, 82680, 20439, 57960, 75232, 53868, 45081, 44698, 118481, 84339, 69779, 61694, 83231, 48124, 75665, 43706, 84175, 40348, 46303, 88371, 82905, 52568]),
  (2405085, [70303, 41880, 56367, 84872, 69027, 66534, 37111, 73282, 48217, 61046, 26109, 81426, 30156, 85638, 66674, 43927, 93525, 56303, 62372, 60535, 88361, 67637, 107746, 21602, 39125, 56023, 59509, 33512, 84727, 52221, 62372, 69796, 38888, 102694, 53989, 25901, 77763, 55894, 51247, 40774]),
  (2711532, [63472, 41974, 47091, 21331, 51005, 84086, 71650, 40882, 59467, 96297, 60732, 45470, 80214, 87460, 83381, 65973, 59792, 100319, 79189, 67482, 80432, 84132, 24015, 69176, 81607, 76462, 91137, 11881, 107119, 55696, 59185, 46465, 48177, 80847, 48670, 77935, 82986, 91182, 102675, 84486]),
  (2612368, [102613, 89786, 77840, 47321, 56022, 62152, 86822, 43902, 40523, 22371, 85683, 87563, 59878, 56921, 104566, 58284, 50550, 82755, 75050, 72432, 73964, 29487, 68801, 90078, 29228, 90582, 53843, 30175, 26945, 67083, 67422, 65665, 58821, 77122, 98049, 89167, 78737, 47574, 68991, 37600])
]
private def row2 : MatrixRow := [
  (2691543, [69179, 67466, 42803, 64896, 63456, 81844, 69749, 89398, 61645, 61354, 67352, 77556, 71051, 57185, 80566, 66733, 81587, 64022, 70194, 61654, 53533, 72268, 71282, 69545, 87006, 57440, 70019, 64374, 70658, 77439, 66615, 68240, 63150, 56301, 71607, 64079, 57728, 48208, 58560, 73801]),
  (2723481, [86385, 57888, 67637, 112089, 77176, 50916, 67293, 117840, 46672, 89129, 47497, 45202, 25332, 47709, 67481, 24363, 31794, 66682, 55418, 77521, 77370, 76496, 52583, 82964, 67877, 82903, 68878, 104668, 33627, 51771, 66973, 36616, 46709, 78223, 97908, 76040, 76004, 97504, 77025, 109318]),
  (2522796, [45475, 44346, 62839, 62106, 90572, 26423, 46313, 41602, 77669, 100567, 89294, 81674, 102594, 17167, 68204, 54758, 66883, 48439, 94251, 33096, 47899, 66524, 58785, 68383, 68133, 85884, 38843, 86852, 74049, 55922, 52804, 82408, 19804, 41851, 88944, 62005, 75780, 72563, 89904, 31187]),
  (2589485, [102935, 76070, 73348, 69727, 40536, 57677, 92218, 46053, 36674, 28980, 92437, 68751, 75901, 72219, 82122, 89004, 66756, 96484, 90656, 62184, 65494, 38099, 79595, 66782, 42111, 101917, 36724, 33271, 19623, 54471, 66327, 49230, 53043, 89279, 103271, 72963, 71709, 33775, 55208, 35861]),
  (2750776, [47671, 52798, 83902, 56052, 90428, 75389, 34406, 73032, 53874, 19577, 80023, 50877, 78308, 71905, 69908, 105365, 36751, 85780, 59384, 67725, 45396, 50319, 83905, 35705, 94234, 88678, 49038, 102785, 92771, 52061, 68466, 79873, 107396, 65769, 59889, 76505, 77180, 109668, 40124, 77859]),
  (2682366, [46906, 59232, 40009, 19553, 53190, 81583, 56945, 53830, 78919, 80464, 50104, 44536, 73126, 88805, 76364, 91875, 64003, 87071, 96405, 61346, 85530, 62543, 24599, 95153, 77736, 72502, 85686, 19283, 100237, 52679, 51280, 42712, 52470, 94600, 56028, 46097, 69697, 100591, 104692, 83985]),
  (2413516, [16677, 62095, 65799, 67183, 102616, 54871, 34433, 57207, 50686, 77420, 44974, 78779, 46686, 86824, 79643, 29104, 81397, 66469, 35216, 77301, 67620, 72507, 106939, 32684, 61166, 39895, 52468, 23277, 66071, 61461, 76929, 58914, 38921, 108674, 62343, 26627, 105919, 43278, 33961, 58482]),
  (2660130, [77259, 106303, 34574, 86494, 56533, 10893, 48235, 46657, 57013, 82605, 69881, 52127, 76079, 116020, 57551, 68241, 74702, 56524, 57640, 63589, 54875, 52753, 79148, 65647, 49935, 43682, 110358, 84394, 80961, 68542, 57895, 42104, 116415, 49144, 83235, 60363, 70177, 49934, 89102, 52546]),
  (2339807, [82997, 101195, 70553, 74503, 62172, 85012, 78765, 47045, 25443, 60054, 37261, 64401, 103108, 62769, 39240, 47615, 65897, 58736, 82663, 24793, 75807, 58448, 49750, 44415, 74559, 29661, 31943, 58792, 26416, 57626, 51473, 49411, 71340, 36834, 5928, 68737, 58620, 88596, 51041, 76188]),
  (2448551, [87514, 103130, 60586, 74033, 56291, 73293, 99558, 55760, 16009, 68784, 27794, 73735, 93517, 63644, 48690, 72852, 41196, 48921, 57467, 24853, 101432, 82226, 52918, 41469, 75334, 49900, 48723, 57735, 47127, 90514, 61041, 72327, 47276, 58183, 6694, 56244, 53619, 98082, 56095, 43985]),
  (2615365, [78744, 91159, 57966, 83233, 41456, 19264, 42054, 40751, 48311, 65150, 60092, 73711, 94928, 101033, 42901, 46767, 57154, 54384, 54720, 85145, 32036, 60738, 64147, 57434, 63835, 40499, 143127, 60901, 82210, 54998, 88915, 74135, 98927, 53922, 87400, 66876, 45388, 63692, 86563, 50699]),
  (2392094, [47638, 21064, 68512, 82838, 84201, 58464, 29967, 50699, 36927, 59034, 43758, 96686, 27121, 82772, 74832, 42818, 88336, 45527, 45070, 66170, 90048, 72764, 105326, 13123, 57336, 45141, 63699, 35127, 84918, 50510, 68926, 62411, 38297, 102081, 61949, 49924, 71185, 43228, 59417, 64250]),
  (2346253, [57533, 80569, 90266, 45157, 40385, 87620, 51450, 56584, 70726, 87962, 57261, 37077, 22445, 57584, 101856, 67048, 53877, 74541, 53703, 96615, 50657, 48480, 17850, 48194, 37877, 37904, 56066, 108686, 82041, 88304, 63104, 51640, 41086, 46870, 35801, 72446, 52175, 28368, 41360, 47085])
]
private def row3 : MatrixRow := [
  (2648897, [63697, 74109, 65499, 69077, 51304, 66028, 56533, 64896, 69047, 64577, 81493, 72616, 63709, 59951, 61015, 63531, 48322, 68585, 86896, 71886, 74965, 86242, 73389, 65576, 73745, 65897, 79850, 64003, 63320, 64869, 61803, 75703, 66441, 69750, 48238, 53455, 63518, 44135, 51452, 79775]),
  (2744586, [86298, 59480, 88295, 54243, 66873, 65833, 107588, 73746, 90190, 76761, 91491, 56151, 64496, 84732, 22127, 53328, 91812, 42565, 40717, 40786, 64450, 56569, 91568, 116073, 39834, 80993, 57343, 79423, 93228, 61219, 77740, 62746, 63403, 102477, 38910, 89025, 47386, 64531, 35669, 64487]),
  (2669600, [55569, 88603, 91762, 64315, 59034, 91019, 55221, 77487, 91068, 65847, 79472, 55878, 15851, 51502, 48616, 87138, 87874, 76592, 24239, 55641, 53838, 97950, 71888, 63075, 80402, 51186, 66257, 24126, 32633, 90581, 53553, 102528, 69473, 32847, 73631, 69565, 76275, 83537, 108491, 45036]),
  (2613196, [65297, 36579, 68893, 53800, 57194, 79031, 81261, 62073, 87698, 91453, 101781, 75171, 66516, 76890, 38319, 58997, 82957, 20760, 37597, 29456, 52950, 61125, 83488, 110560, 41148, 72704, 70572, 67466, 55543, 70896, 91611, 40473, 85746, 98442, 35052, 85690, 51331, 81352, 26460, 58864]),
  (2850487, [55915, 35740, 91974, 68207, 98277, 79807, 61569, 62835, 49894, 18709, 76893, 56057, 75702, 82985, 100780, 84014, 40539, 82814, 66851, 66432, 40092, 40046, 88128, 37505, 96049, 81838, 78085, 81179, 97646, 72380, 93078, 96054, 89207, 43183, 55385, 95281, 65219, 101875, 55740, 86523]),
  (2683995, [65555, 43355, 63205, 102655, 66775, 65752, 75902, 94929, 51493, 85213, 57533, 53810, 22923, 72344, 63601, 36928, 47825, 59279, 60008, 74283, 83359, 77929, 44571, 61339, 81708, 74020, 79465, 97412, 36217, 41043, 84270, 34078, 41971, 63072, 107957, 68782, 65851, 92756, 75760, 109067]),
  (2529735, [69598, 27108, 56672, 57759, 97322, 14088, 54472, 49072, 103585, 98075, 90112, 91686, 97000, 37230, 62995, 57476, 74864, 67494, 93665, 54459, 71461, 57573, 36314, 72718, 80990, 69150, 50252, 83244, 59710, 55457, 71040, 72158, 17563, 19168, 64357, 49885, 78236, 71393, 65890, 28444]),
  (2569009, [85398, 90013, 79632, 50198, 43950, 47368, 87195, 69522, 53950, 14703, 89335, 99732, 79414, 48483, 103222, 73944, 51287, 80456, 59415, 70894, 73180, 25421, 49567, 76308, 38956, 69902, 55760, 31174, 24420, 58481, 75775, 60343, 59078, 95472, 104589, 70773, 71460, 38924, 68822, 42493]),
  (2348611, [43621, 51054, 25641, 24412, 61995, 48618, 99703, 58304, 102554, 56760, 2685, 45176, 64285, 45190, 41958, 55612, 60008, 23653, 66037, 113722, 67260, 40540, 68985, 46623, 64815, 100860, 49942, 52492, 42465, 74829, 58039, 86536, 95563, 49750, 69889, 58437, 55062, 42478, 52094, 80964]),
  (2711863, [37792, 63208, 35322, 18563, 76838, 86556, 66363, 63874, 81891, 70929, 48145, 45329, 94659, 81470, 95949, 71082, 69017, 100306, 80416, 35223, 82953, 87925, 29131, 90079, 63155, 87634, 83110, 36317, 101531, 44075, 43883, 45852, 58527, 95799, 65038, 58156, 53221, 80077, 106854, 75614]),
  (2329741, [33669, 54733, 78618, 85358, 88873, 56628, 34743, 56264, 44488, 54546, 35349, 88657, 40285, 102626, 82850, 19636, 70398, 62112, 43271, 67414, 40283, 71169, 109025, 38632, 82190, 53610, 39808, 36372, 74295, 40715, 49472, 46315, 50849, 101293, 46405, 42014, 80798, 41786, 58100, 26092]),
  (2432352, [33302, 50761, 58991, 53082, 67216, 45791, 77563, 48377, 89334, 61027, 2000, 30487, 74870, 40446, 34700, 71818, 76418, 35345, 81874, 99317, 61369, 55627, 56513, 49584, 58938, 103188, 53784, 40353, 53449, 79427, 59670, 75934, 107140, 67926, 91351, 61433, 52280, 45860, 42560, 83247])
]
private def row4 : MatrixRow := [
  (2588577, [55374, 71367, 53564, 68415, 56793, 65022, 63561, 85742, 67774, 57968, 77961, 78620, 67999, 57043, 67024, 47186, 50917, 77743, 72071, 56544, 62696, 70630, 68741, 74830, 75247, 70017, 76780, 57078, 66341, 77505, 52253, 71114, 70471, 55820, 56358, 52216, 49795, 50697, 54021, 77279]),
  (2691027, [70704, 43266, 88304, 48777, 56032, 71920, 87868, 53380, 103353, 92448, 102890, 82978, 57132, 84489, 36668, 69848, 77648, 27334, 53956, 30357, 57541, 56159, 85492, 98113, 43228, 77085, 75821, 74871, 63646, 68617, 81270, 45881, 70357, 100697, 23346, 97998, 53215, 67693, 39723, 70922]),
  (2648154, [61055, 65559, 97030, 75756, 78013, 82491, 63561, 57199, 98586, 42267, 69829, 34402, 32043, 54873, 40071, 88770, 76635, 73270, 17790, 52151, 65667, 112262, 74524, 78370, 71844, 53644, 78898, 32209, 42453, 86079, 49561, 87984, 70470, 23188, 83148, 53666, 108136, 66109, 93795, 54796]),
  (2454273, [48913, 81447, 79047, 54230, 55143, 82222, 42547, 51701, 64827, 87932, 54011, 51677, 39416, 46728, 77195, 64968, 55539, 110429, 42659, 95989, 71749, 49817, 29787, 57355, 42525, 49876, 42944, 121605, 76111, 101764, 76091, 42552, 55749, 56596, 31518, 73454, 51011, 22093, 70551, 44505]),
  (2832142, [64561, 51990, 84585, 51079, 96180, 77980, 36544, 84188, 49858, 28493, 82282, 50186, 89631, 77545, 66615, 93787, 43238, 86882, 68988, 87065, 65774, 50814, 84796, 31879, 91246, 96759, 72370, 101277, 69725, 61116, 55466, 87788, 85886, 60038, 55160, 101893, 87846, 111343, 27829, 61460]),
  (2669136, [62537, 58407, 50075, 135952, 64929, 78781, 63112, 104707, 58153, 74035, 74780, 39756, 48154, 58948, 74219, 45628, 58306, 37567, 50525, 99261, 82266, 68722, 39341, 72702, 76683, 83383, 65386, 87551, 26869, 25414, 91881, 42360, 36843, 80199, 89739, 50772, 58090, 90731, 70639, 91733]),
  (2512807, [77592, 51805, 59405, 56874, 86682, 9678, 63463, 44918, 83449, 106204, 81490, 79608, 89180, 20488, 90160, 75744, 53184, 24898, 72622, 25545, 70018, 81382, 56504, 43276, 79838, 82453, 40861, 79822, 83960, 68501, 64365, 77996, 23447, 35088, 72712, 49720, 69163, 58772, 78235, 43705]),
  (2400232, [74246, 94255, 68493, 75358, 76673, 87675, 81682, 51649, 7270, 54539, 34615, 70895, 107183, 68087, 24216, 63602, 82610, 58253, 80833, 26423, 75346, 62574, 42686, 41204, 65523, 32275, 39513, 63758, 28879, 69820, 60161, 48590, 59586, 36867, 16562, 64629, 53922, 83031, 73791, 92958]),
  (2360957, [38537, 51030, 22812, 38187, 60653, 58753, 85124, 59533, 112003, 71647, 11589, 46364, 62150, 56044, 51223, 70294, 54707, 37405, 78538, 110639, 57215, 41985, 77044, 45004, 77732, 73246, 41725, 31414, 33224, 60978, 70762, 66863, 98427, 47001, 80012, 80301, 42837, 55896, 42658, 59401]),
  (2677044, [68035, 62475, 34810, 19009, 69290, 76090, 63787, 52453, 65118, 75307, 64151, 27676, 64156, 74975, 111053, 53863, 69800, 77475, 93537, 68788, 69733, 81625, 26976, 90751, 53168, 65977, 70967, 21587, 93698, 49768, 42481, 72943, 63118, 99913, 42138, 74743, 91090, 85197, 104006, 85317]),
  (2777285, [68856, 48535, 25296, 31142, 49977, 82369, 77406, 66313, 65848, 87194, 48948, 44908, 85557, 76094, 90622, 87189, 77315, 104724, 78943, 53929, 73326, 79944, 34704, 85469, 80557, 74925, 77516, 34911, 96543, 39651, 49943, 50394, 69947, 101461, 48391, 66728, 86414, 87494, 111034, 76768])
]
private def row5 : MatrixRow := [
  (2546014, [66717, 62683, 43417, 68925, 52279, 70957, 53750, 81153, 60559, 58585, 82515, 68097, 68139, 42204, 52239, 54765, 61626, 68430, 69879, 65181, 68855, 67422, 74738, 77107, 71102, 54483, 76793, 56611, 67871, 66984, 57066, 59026, 76628, 66121, 66226, 43713, 62468, 56374, 50151, 74175]),
  (2708911, [64563, 80823, 104574, 76770, 84606, 92922, 68524, 77944, 95275, 68691, 78645, 43136, 25295, 66091, 40479, 77123, 99397, 84642, 52642, 65904, 75790, 100120, 77156, 82654, 53421, 69312, 58723, 39827, 51102, 57918, 37716, 94034, 72490, 4720, 74269, 49206, 55638, 69887, 97394, 39488]),
  (2558829, [82445, 74901, 79176, 35584, 32615, 46051, 66596, 65019, 39164, 29050, 71831, 110885, 71312, 70620, 83137, 84348, 67270, 91888, 71025, 70150, 51230, 42580, 69843, 84247, 59458, 92442, 65053, 41156, 10108, 62780, 74523, 30916, 50913, 57465, 94187, 88276, 89275, 55076, 56127, 40107]),
  (2495866, [55830, 82111, 61966, 65703, 33155, 101878, 49699, 35717, 67611, 82961, 46229, 41666, 66653, 54261, 99291, 63045, 54238, 99944, 26105, 92494, 53632, 39544, 67742, 90874, 39867, 62130, 49480, 121253, 81331, 94676, 81504, 37868, 47996, 41951, 28706, 43454, 68521, 47159, 66329, 51292]),
  (2792317, [43225, 69296, 83276, 78472, 90667, 65264, 47564, 86277, 53219, 17274, 67691, 48233, 68291, 54378, 86651, 85166, 26059, 75863, 73598, 67107, 93399, 39832, 80051, 33770, 80990, 87970, 77305, 88827, 98636, 71550, 62136, 104472, 108101, 69108, 43004, 96979, 65180, 111736, 43094, 48606]),
  (2657520, [88466, 36221, 77487, 116866, 53990, 51147, 61805, 103223, 51994, 89268, 44299, 44449, 22845, 60052, 70060, 36883, 42565, 46203, 72528, 76246, 70522, 82151, 39205, 73701, 47202, 81165, 71358, 90238, 40394, 46928, 70024, 36389, 55749, 80010, 91977, 83397, 73117, 100531, 79479, 97386]),
  (2566845, [87698, 103735, 56597, 95345, 41051, 12966, 51102, 33842, 74801, 69715, 64571, 66296, 89791, 119327, 59002, 57025, 57213, 66285, 36084, 70664, 28750, 67865, 56897, 47780, 68711, 38888, 112030, 77733, 72425, 31325, 57966, 69198, 97009, 62658, 84508, 61588, 33881, 62715, 71165, 50643]),
  (2434513, [81929, 91232, 60493, 52381, 89038, 88535, 99716, 59993, 6106, 63211, 46690, 64171, 92419, 62174, 63534, 43964, 52122, 31741, 85066, 38262, 73683, 65165, 65659, 46879, 60787, 11708, 50894, 72185, 28571, 57778, 56636, 72262, 71493, 35886, 5996, 68593, 77451, 76579, 82137, 81394]),
  (2348835, [27987, 57615, 32470, 25857, 65297, 51082, 92662, 52924, 101445, 63920, 2359, 43934, 67008, 50989, 26839, 62841, 60793, 31758, 70086, 106698, 59343, 47699, 61818, 46680, 76967, 90550, 39130, 42940, 33869, 83013, 72943, 75009, 92402, 59868, 83278, 67379, 47059, 48576, 44689, 81059]),
  (2523902, [53690, 34200, 72138, 85747, 76874, 73313, 54544, 63317, 50922, 49269, 37754, 92011, 41071, 106123, 75749, 27194, 97441, 60813, 61392, 73207, 62574, 76202, 112622, 19810, 79950, 49703, 45849, 31914, 102679, 56333, 80737, 52888, 38812, 94095, 60480, 43645, 78544, 27189, 70666, 52441])
]
private def row6 : MatrixRow := [
  (2690703, [67956, 67619, 45000, 66608, 52958, 62833, 68801, 83071, 65591, 65360, 85983, 75040, 57309, 62638, 54993, 69687, 72797, 73306, 82156, 67827, 70140, 66697, 72947, 60765, 81690, 57080, 68807, 67487, 63323, 68499, 72069, 75924, 68249, 70202, 57164, 57178, 73368, 41583, 66339, 83659]),
  (2742600, [89938, 71809, 51977, 128267, 50292, 59222, 78823, 103173, 53977, 78705, 47942, 72860, 46489, 46779, 60450, 42930, 18089, 57285, 37398, 81414, 112821, 96662, 45204, 62457, 76215, 91685, 64345, 77733, 70368, 53301, 88582, 46906, 46608, 81234, 80784, 72878, 64526, 106361, 67948, 58163]),
  (2592897, [103071, 28388, 83579, 71969, 95964, 50200, 50780, 41346, 89970, 107896, 87948, 78616, 103738, 31413, 70704, 56141, 49719, 38739, 87260, 57073, 53670, 38297, 51168, 58157, 81671, 59136, 48975, 56529, 94150, 44704, 73367, 90749, 23863, 34112, 85385, 45100, 75078, 57008, 82443, 54821]),
  (2583235, [87818, 87454, 84739, 23100, 62878, 50246, 96357, 63958, 38155, 30877, 86680, 114292, 54286, 51641, 107885, 72175, 57815, 76225, 67258, 80062, 86716, 40295, 66950, 68795, 31657, 80938, 48297, 39196, 27002, 62802, 69806, 25917, 73415, 65360, 105594, 54928, 67237, 55234, 68499, 50696]),
  (2426293, [40811, 64318, 83698, 43163, 39133, 78002, 36067, 56826, 43486, 76282, 44511, 38386, 67947, 39070, 46075, 73365, 68167, 110666, 54535, 95509, 59457, 50798, 58946, 78956, 40358, 65104, 66592, 120379, 64183, 98573, 82298, 56481, 19023, 64380, 40173, 67562, 60276, 30133, 68769, 33835]),
  (2733305, [52431, 53229, 33333, 21175, 73007, 96562, 70620, 59497, 68272, 84955, 46870, 47079, 74689, 80626, 90091, 77169, 57590, 101280, 84270, 59258, 77175, 74425, 28051, 93678, 81193, 79128, 86174, 14564, 107371, 42760, 49051, 50879, 61854, 102785, 58451, 63817, 66373, 87644, 105347, 70582]),
  (2349913, [63201, 19358, 59614, 78554, 86415, 61410, 32575, 54308, 54509, 41546, 33930, 104577, 35759, 90611, 73941, 34101, 97834, 74305, 59038, 61464, 53869, 81918, 89191, 14692, 28948, 62534, 64692, 44957, 65396, 63555, 51419, 57262, 39929, 103224, 52501, 32268, 68507, 55327, 47559, 55115]),
  (2628358, [84297, 106530, 28488, 80228, 57894, 17252, 51171, 32609, 50441, 79436, 79483, 42715, 95827, 106709, 64904, 58266, 80472, 59835, 50027, 74737, 43925, 80567, 63805, 53084, 46874, 31768, 118049, 83869, 72290, 58456, 65968, 69390, 100901, 60332, 98926, 75715, 40253, 61656, 67377, 33832]),
  (2365339, [55432, 97738, 72734, 85854, 67635, 87485, 74056, 57424, 17261, 46773, 34171, 72912, 105750, 57140, 33556, 70673, 65599, 39973, 96435, 25072, 60021, 53098, 42945, 45767, 63313, 14446, 44305, 54622, 29760, 72084, 54788, 51047, 55085, 51739, 12593, 79103, 61765, 93549, 71529, 90107])
]
private def row7 : MatrixRow := [
  (2601356, [73709, 63083, 52828, 62180, 67235, 78635, 54993, 73811, 52372, 63813, 86646, 74948, 74195, 46965, 56656, 45800, 77318, 71163, 71878, 76026, 56793, 76511, 61862, 67595, 67420, 74022, 78827, 63013, 69585, 61431, 56031, 66706, 71920, 62369, 55310, 49819, 58808, 55510, 50330, 73240]),
  (2625136, [60239, 55807, 88983, 50738, 72778, 52366, 105494, 63799, 93958, 62858, 73925, 66101, 53836, 83946, 37155, 59698, 104879, 32051, 33078, 28457, 50452, 60455, 70613, 124301, 59010, 73112, 66804, 84888, 79611, 53054, 73394, 60680, 55100, 95707, 41827, 94000, 41022, 64673, 22738, 73549]),
  (2496128, [82255, 64623, 95460, 67592, 50682, 91452, 47868, 48933, 108549, 49694, 72732, 32557, 45862, 45288, 56065, 83921, 59237, 67838, 11655, 51710, 71040, 107582, 92780, 78481, 60977, 45992, 68259, 33246, 33814, 54800, 25070, 79685, 76372, 20430, 69421, 38235, 89155, 74806, 82820, 59190]),
  (2683855, [71734, 72175, 102583, 45302, 71157, 90356, 58534, 86444, 86417, 67571, 80343, 51023, 22072, 45996, 48142, 84865, 83611, 65812, 39922, 63744, 72940, 107987, 95298, 59105, 54686, 48928, 72023, 35209, 29399, 61320, 58363, 100074, 77763, 24363, 68372, 74642, 59026, 68957, 123572, 54025]),
  (2832596, [65408, 49052, 117065, 67864, 95944, 62189, 33711, 68419, 49682, 36719, 68839, 25089, 75906, 65585, 96953, 103463, 54379, 64319, 79992, 78580, 64021, 36369, 83843, 35386, 100357, 86576, 75228, 76733, 80942, 71359, 67616, 88059, 113320, 83631, 52680, 78255, 76038, 108025, 27100, 67900]),
  (2714439, [67491, 55346, 56223, 118877, 81770, 57803, 81623, 104178, 49909, 93000, 49250, 43184, 41165, 43324, 61797, 32429, 26966, 71870, 44564, 67543, 77931, 85009, 60218, 68402, 60050, 86863, 67323, 98656, 32928, 51048, 82855, 19837, 55836, 80694, 103202, 69542, 79029, 86606, 84544, 115554]),
  (2556538, [65983, 29074, 60602, 65126, 111721, 30014, 58534, 71572, 105290, 102955, 81632, 86543, 94850, 34988, 68220, 68975, 62412, 54442, 101435, 27517, 51307, 49993, 36554, 58663, 65569, 46750, 55677, 77478, 64221, 69242, 58781, 80893, 23020, 32735, 101996, 59531, 88360, 68793, 53874, 31216]),
  (2339684, [38002, 31123, 26427, 55475, 36987, 51992, 97803, 54894, 93341, 57463, 15434, 45261, 81188, 50331, 40618, 62485, 57283, 22738, 69294, 115587, 51875, 48170, 65472, 45403, 59345, 107727, 35569, 40907, 49339, 75294, 65635, 90469, 91009, 52406, 70461, 64364, 42111, 42224, 60580, 77598])
]
private def row8 : MatrixRow := [
  (2644269, [58211, 67721, 63903, 70413, 47172, 59563, 60549, 52720, 62388, 62744, 72464, 93321, 62960, 53133, 55120, 53898, 68974, 70580, 73264, 78222, 70843, 87642, 62337, 68824, 85064, 70220, 72353, 70263, 70388, 66986, 54556, 74428, 75770, 64234, 52819, 59382, 59749, 55527, 63652, 71912]),
  (2740647, [64170, 52849, 101075, 42891, 57752, 66602, 112515, 97988, 76671, 90927, 90412, 82935, 66585, 62815, 31965, 63558, 85394, 34548, 29635, 52048, 59217, 46345, 84698, 102875, 30241, 58434, 67926, 76993, 94003, 44034, 62896, 76779, 77907, 108606, 35619, 98565, 60222, 69028, 61079, 61845]),
  (2660014, [81156, 95176, 94160, 62824, 58989, 102186, 48664, 89697, 110412, 47602, 82306, 36402, 18880, 70637, 49425, 68079, 76162, 67678, 63537, 49929, 43810, 114315, 80335, 69791, 53575, 69341, 68759, 27808, 43586, 81661, 65858, 77822, 62440, 14673, 67196, 48966, 78892, 71186, 95891, 50208]),
  (2305663, [53512, 49992, 67251, 64712, 41098, 95616, 34736, 53020, 49652, 67964, 38839, 39364, 53009, 40263, 89183, 81205, 46192, 72251, 38404, 67598, 45820, 66747, 15976, 77885, 26648, 46201, 62601, 117720, 81835, 75880, 65918, 61284, 57185, 57754, 42760, 84371, 73011, 1409, 56807, 43990]),
  (2735307, [60967, 37247, 84107, 68921, 96136, 58237, 63537, 80705, 48275, 0, 83365, 36523, 68137, 68730, 72923, 110948, 56104, 72366, 72580, 87402, 52811, 52260, 82894, 33705, 98551, 83624, 64819, 100246, 94884, 50271, 79949, 64102, 100634, 62388, 33195, 74639, 63502, 100445, 59419, 55759]),
  (2697454, [78228, 50925, 75141, 114682, 49213, 41687, 58931, 114283, 56350, 85472, 47341, 43716, 32323, 60943, 78988, 26175, 45936, 61554, 66774, 72207, 105828, 74208, 57828, 87820, 74854, 78578, 67794, 97279, 22525, 34402, 80507, 33828, 52470, 73455, 99525, 73667, 53588, 98930, 70945, 98554]),
  (2225104, [53894, 88852, 64356, 70742, 48645, 65713, 63949, 49024, 22131, 63596, 59496, 57315, 84729, 51318, 32489, 71116, 65143, 54518, 85602, 6328, 78317, 60225, 51254, 20204, 58461, 16464, 22409, 49560, 41870, 61472, 59765, 44775, 66945, 45847, 25174, 76466, 56216, 83005, 63495, 84224])
]
private def row9 : MatrixRow := [
  (2650356, [58281, 71929, 58243, 56731, 54494, 66739, 68787, 72194, 52644, 74582, 77965, 70887, 58504, 53725, 67394, 67915, 72926, 66916, 76229, 69484, 57544, 84007, 79624, 58132, 87733, 57892, 77682, 68374, 61410, 78349, 49049, 69402, 52064, 62880, 72421, 77424, 49943, 58987, 57101, 73769]),
  (2736316, [55109, 69234, 89671, 45151, 68846, 57571, 96875, 65341, 94017, 59669, 88823, 84901, 65271, 77810, 25148, 36338, 102788, 44330, 34619, 33164, 52324, 53244, 71822, 105314, 49434, 78353, 70090, 86041, 83980, 74520, 86907, 70633, 61667, 102904, 35677, 95330, 60246, 75989, 42692, 84473]),
  (2722544, [84729, 74017, 90688, 67903, 70746, 75348, 99893, 62266, 64685, 11483, 78588, 105955, 83389, 56159, 78088, 80070, 50840, 93133, 90283, 81444, 63231, 53792, 74356, 67109, 23990, 61423, 45698, 41081, 52712, 69176, 72164, 19815, 55574, 69000, 123413, 87966, 69386, 49482, 72065, 51404]),
  (2329510, [67544, 70348, 89235, 38111, 41834, 99602, 50785, 60229, 57761, 87663, 45651, 40189, 40835, 63812, 91803, 69151, 50802, 72906, 33804, 76934, 27589, 43901, 12591, 53102, 50399, 61461, 39565, 114159, 95448, 94964, 63748, 45286, 45629, 45354, 53474, 51935, 52836, 32242, 47933, 48895]),
  (2740873, [60879, 49817, 84376, 62801, 79713, 56167, 40947, 85141, 65869, 15750, 61562, 45688, 67899, 66975, 80077, 99942, 52727, 102523, 83776, 64867, 60520, 40816, 84209, 40005, 94711, 81464, 89397, 90098, 76666, 45115, 91926, 92911, 93489, 63669, 36599, 72351, 62139, 111549, 27300, 58443]),
  (2584490, [92227, 96159, 24961, 68676, 41308, 26966, 39363, 53734, 65022, 64437, 71687, 71234, 82440, 119173, 40411, 63187, 54138, 46133, 60024, 67891, 43407, 69798, 47885, 54784, 43234, 23823, 117177, 77742, 74537, 64893, 78379, 71883, 97156, 55449, 98931, 57374, 67062, 75819, 67574, 48412])
]
private def row10 : MatrixRow := [
  (2670487, [66750, 65542, 55095, 72687, 63937, 75589, 72317, 68743, 62757, 69765, 73721, 67427, 62368, 58571, 64312, 72503, 67338, 71992, 79283, 66638, 59874, 76349, 62076, 67307, 82077, 58036, 75356, 70224, 59366, 73207, 39685, 86111, 61423, 79592, 71410, 59207, 57482, 48271, 45952, 80147]),
  (2524961, [65751, 55673, 55457, 66129, 101942, 1500, 58939, 60062, 94190, 106925, 83915, 86815, 76559, 32348, 79619, 81033, 78025, 62730, 78260, 33326, 59368, 69300, 43698, 60202, 80372, 81610, 28601, 73736, 85361, 35183, 72280, 72456, 28448, 16548, 72593, 55152, 70542, 59351, 50435, 50527]),
  (2577782, [78158, 81155, 88588, 46504, 33677, 63411, 83021, 34880, 32660, 13084, 79794, 111085, 63816, 60912, 98585, 80513, 67276, 74282, 57638, 62436, 72933, 44320, 55419, 84802, 58829, 91585, 53517, 40810, 26526, 63938, 64203, 46609, 56581, 68161, 119837, 59159, 84199, 66733, 53602, 54544]),
  (2417690, [54221, 70467, 71354, 63937, 37062, 101820, 40102, 67535, 55376, 74133, 40565, 48085, 61808, 34725, 80025, 76562, 66305, 82562, 27296, 100320, 50384, 39779, 30170, 80990, 47523, 30870, 48642, 104075, 93411, 86736, 100226, 63914, 44896, 52334, 45706, 41896, 65831, 30482, 54076, 51489]),
  (2279992, [44119, 46846, 57523, 71768, 96845, 65953, 40397, 47569, 46226, 53338, 31371, 91439, 21837, 98742, 65074, 31331, 66507, 56066, 48448, 68946, 56093, 62725, 110417, 40049, 52639, 49185, 66585, 32724, 78131, 43934, 51337, 56680, 26676, 88655, 60309, 21172, 73241, 53627, 48712, 56756])
]
private def row11 : MatrixRow := [
  (2640497, [60642, 60685, 57628, 63310, 58304, 61654, 65912, 70321, 65928, 58701, 76503, 66661, 61957, 61484, 67170, 50595, 79029, 66198, 76215, 62473, 80270, 69228, 76286, 73229, 87523, 46525, 62688, 81381, 67699, 83356, 36293, 66002, 70641, 67472, 70230, 65986, 61005, 55086, 69872, 58355]),
  (2627275, [49866, 60638, 88186, 62229, 46416, 71617, 90332, 85782, 69489, 84681, 96509, 65733, 68230, 75795, 23032, 41366, 84640, 34384, 58694, 33880, 31886, 55697, 80722, 103275, 36529, 82885, 55010, 50224, 95903, 69427, 71875, 64309, 64316, 95056, 45374, 113680, 56945, 76166, 20201, 66296]),
  (2627542, [59114, 80290, 95035, 81649, 53644, 91339, 50525, 69349, 109582, 57467, 90993, 48119, 23738, 40514, 34039, 88062, 84143, 77368, 34160, 53260, 49299, 115054, 79257, 60441, 56438, 65154, 67708, 30243, 29252, 67451, 62679, 85972, 76284, 31812, 69046, 40957, 81469, 78940, 106864, 50832]),
  (2862315, [60319, 39914, 80327, 50143, 110361, 70388, 49531, 57397, 46699, 33403, 96534, 33890, 75528, 83391, 73013, 103816, 32921, 78954, 56692, 79888, 71728, 51525, 90844, 46362, 95866, 83603, 61752, 99404, 72198, 78070, 86912, 94354, 93355, 61262, 58685, 76608, 98694, 98530, 45333, 84121])
]
private def row12 : MatrixRow := [
  (2631928, [74255, 67781, 54003, 75569, 61355, 52124, 56797, 66522, 63819, 62455, 75992, 68964, 46805, 65322, 69324, 76584, 68238, 58392, 77825, 66448, 73239, 73419, 59363, 75937, 76418, 53622, 58961, 62583, 71979, 83901, 43139, 70580, 72136, 66594, 63519, 65849, 52617, 50837, 60204, 88457]),
  (2707271, [56353, 59726, 93568, 43593, 34877, 71431, 100552, 65929, 87302, 85905, 89532, 87281, 78035, 76412, 24905, 68630, 62638, 42265, 36436, 44606, 62652, 61687, 96731, 95669, 25286, 61034, 48380, 88006, 100394, 45276, 52713, 77397, 54660, 101370, 58426, 97815, 60819, 76195, 45745, 87040]),
  (2429542, [43926, 71059, 56472, 55835, 29852, 96387, 45220, 66161, 49018, 80760, 44473, 53955, 45731, 46564, 82362, 75685, 73758, 92599, 32014, 89346, 54178, 35149, 48521, 84239, 38275, 39970, 50555, 108491, 87760, 110032, 83089, 48683, 40216, 33617, 46343, 65769, 73273, 39897, 67561, 42747])
]
private def row13 : MatrixRow := [
  (2597285, [68823, 65764, 52834, 69743, 68268, 76509, 59877, 71677, 61176, 62757, 78709, 69000, 60355, 72752, 69222, 71206, 54879, 66452, 71501, 63372, 54918, 62887, 72499, 67990, 77187, 70913, 65726, 65654, 63648, 84136, 41495, 69467, 51447, 61563, 63457, 58852, 32004, 52178, 65444, 80944]),
  (2645587, [91370, 96998, 87692, 43285, 59281, 71251, 99471, 44039, 42066, 26046, 84709, 103590, 52593, 60574, 85481, 62955, 51348, 83973, 81954, 55293, 83578, 29035, 56774, 75964, 58801, 103172, 63977, 50688, 42777, 51082, 78929, 46558, 78673, 70514, 99165, 57135, 78357, 27279, 67180, 41980])
]
private def row14 : MatrixRow := [
  (2631029, [59157, 64928, 59811, 75099, 62169, 66427, 58689, 66683, 57906, 66943, 70183, 69799, 69116, 62091, 75882, 65672, 52867, 70105, 77201, 53606, 66759, 80837, 74590, 84009, 79365, 61481, 63548, 67219, 71063, 77215, 48409, 78459, 65368, 63519, 73846, 61006, 33174, 50693, 55900, 70235])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private def certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private def cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private def packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 64489 (40 * (64489 * 64489))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 64489 (40 * (64489 * 64489)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private def packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 64489 (40 * (64489 * 64489))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 64489 (40 * (64489 * 64489)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private def packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 64489 (40 * (64489 * 64489))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 64489 (40 * (64489 * 64489)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x013befc : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x013befc : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V0 V1 V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 : ℝ)
    (hX : ∀ k, 0 ≤ X k) (hV : V = V0 + V1 + V2 + V3 + V4 + V5 + V6 + V7 + V8 + V9 + V10 + V11)
    (h0 : V0 ≤ 20000 * (2 * A 0 ^ 2 + X 0) + 5000 * B 0)
    (h1 : V1 ≤ 20000 * (2 * A 1 ^ 2 + X 1) + 5000 * B 1)
    (h2 : V2 ≤ 20000 * (2 * A 2 ^ 2 + X 2) + 5000 * B 2)
    (h3 : V3 ≤ 20000 * (2 * A 3 ^ 2 + X 3) + 5000 * B 3)
    (h4 : V4 ≤ 20000 * (2 * A 4 ^ 2 + X 4) + 5000 * B 4)
    (h5 : V5 ≤ 20000 * (2 * A 5 ^ 2 + X 5) + 5000 * B 5)
    (h6 : V6 ≤ 20000 * (2 * A 6 ^ 2 + X 6) + 5000 * B 6)
    (h7 : V7 ≤ 20000 * (2 * A 7 ^ 2 + X 7) + 5000 * B 7)
    (h8 : V8 ≤ 20000 * (2 * A 8 ^ 2 + X 8) + 5000 * B 8)
    (h9 : V9 ≤ 20000 * (2 * A 9 ^ 2 + X 9) + 5000 * B 9)
    (h10 : V10 ≤ 20000 * (2 * A 10 ^ 2 + X 10) + 5000 * B 10)
    (h11 : V11 ≤ 20000 * (2 * A 11 ^ 2 + X 11) + 5000 * B 11) :
    ∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * B k + (getDNat wK k : ℝ) * A k ^ 2) + V ≤
      ∑ k ∈ Finset.range 12, 20000 * (B k + 2 * A k ^ 2 + X k) := by
  have b0 : getDNat bK 0 = 15000 := by decide
  have c0 : getDNat wK 0 = 0 := by decide
  have b1 : getDNat bK 1 = 15000 := by decide
  have c1 : getDNat wK 1 = 0 := by decide
  have b2 : getDNat bK 2 = 15000 := by decide
  have c2 : getDNat wK 2 = 0 := by decide
  have b3 : getDNat bK 3 = 15000 := by decide
  have c3 : getDNat wK 3 = 0 := by decide
  have b4 : getDNat bK 4 = 15000 := by decide
  have c4 : getDNat wK 4 = 0 := by decide
  have b5 : getDNat bK 5 = 15000 := by decide
  have c5 : getDNat wK 5 = 0 := by decide
  have b6 : getDNat bK 6 = 15000 := by decide
  have c6 : getDNat wK 6 = 0 := by decide
  have b7 : getDNat bK 7 = 15000 := by decide
  have c7 : getDNat wK 7 = 0 := by decide
  have b8 : getDNat bK 8 = 15000 := by decide
  have c8 : getDNat wK 8 = 0 := by decide
  have b9 : getDNat bK 9 = 15000 := by decide
  have c9 : getDNat wK 9 = 0 := by decide
  have b10 : getDNat bK 10 = 15000 := by decide
  have c10 : getDNat wK 10 = 0 := by decide
  have b11 : getDNat bK 11 = 15000 := by decide
  have c11 : getDNat wK 11 = 0 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, b0, c0, b1, c1, b2, c2, b3, c3, b4, c4, b5, c5, b6, c6, b7, c7, b8, c8, b9, c9, b10, c10, b11, c11]
  push_cast
  linarith []

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013befc : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x013befc : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x013befc : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x013befc : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 64489 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with ((((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he
    · exact shiftHits_mem points E0 I0 1 w0 index0 e he
    · exact shiftHits_mem points E1 I1 2 w1 index1 e he
    · exact shiftHits_mem points E2 I2 5 w2 index2 e he
    · exact shiftHits_mem points E3 I3 6 w3 index3 e he
    · exact shiftHits_mem points E4 I4 7 w4 index4 e he
    · exact shiftHits_mem points E5 I5 8 w5 index5 e he
    · exact shiftHits_mem points E6 I6 9 w6 index6 e he
    · exact shiftHits_mem points E7 I7 10 w7 index7 e he
    · exact shiftHits_mem points E8 I8 11 w8 index8 e he
    · exact shiftHits_mem points E9 I9 12 w9 index9 e he
    · exact shiftHits_mem points E10 I10 13 w10 index10 e he
    · exact shiftHits_mem points E11 I11 14 w11 index11 e he
  have s0 := shiftHits_le points E0 I0 1 A0 B0 w0 _ hvalid (by decide) index0 lengths0 dominant0 ψ hsupport
  have s1 := shiftHits_le points E1 I1 2 A1 B1 w1 _ hvalid (by decide) index1 lengths1 dominant1 ψ hsupport
  have s2 := shiftHits_le points E2 I2 5 A2 B2 w2 _ hvalid (by decide) index2 lengths2 dominant2 ψ hsupport
  have s3 := shiftHits_le points E3 I3 6 A3 B3 w3 _ hvalid (by decide) index3 lengths3 dominant3 ψ hsupport
  have s4 := shiftHits_le points E4 I4 7 A4 B4 w4 _ hvalid (by decide) index4 lengths4 dominant4 ψ hsupport
  have s5 := shiftHits_le points E5 I5 8 A5 B5 w5 _ hvalid (by decide) index5 lengths5 dominant5 ψ hsupport
  have s6 := shiftHits_le points E6 I6 9 A6 B6 w6 _ hvalid (by decide) index6 lengths6 dominant6 ψ hsupport
  have s7 := shiftHits_le points E7 I7 10 A7 B7 w7 _ hvalid (by decide) index7 lengths7 dominant7 ψ hsupport
  have s8 := shiftHits_le points E8 I8 11 A8 B8 w8 _ hvalid (by decide) index8 lengths8 dominant8 ψ hsupport
  have s9 := shiftHits_le points E9 I9 12 A9 B9 w9 _ hvalid (by decide) index9 lengths9 dominant9 ψ hsupport
  have s10 := shiftHits_le points E10 I10 13 A10 B10 w10 _ hvalid (by decide) index10 lengths10 dominant10 ψ hsupport
  have s11 := shiftHits_le points E11 I11 14 A11 B11 w11 _ hvalid (by decide) index11 lengths11 dominant11 ψ hsupport
  refine combine (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask13BEFC

namespace Mask13BFCE

private def points : List Nat := [1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [1, 2, 3, 6, 7, 8, 10, 11, 12, 15]
private def I2 : List (Nat × Nat) := [(0, 3), (1, 4), (2, 5), (3, 8), (4, 9), (5, 10), (7, 11), (8, 12), (9, 13), (11, 14)]
private def A2 : List (List Int) := [
  [-281, -271], [], [-507, -87], [],
  [-279, -390], [1017, -2729, -279], [817, 265], [4982, 4645, 195],
  [2503, 6315, -18675, 15891], [-2186, 760], [], [-919, -255],
  [-1070, 43], [-248, -367], [244, -650, -57], [-50, 0, 5],
  [2390, 2224, 86], [1401, 3442, -10205, 8624], [3591, -2536, 1246, 13524], [3293, -1929, -5124],
  [], [], [-36, 236], [831, -2252, -228],
  [100, 23, -747], [], [867, 2352, -6994, 6070], [3052, -2138, 1047, 11429],
  [-33, 175], [-4434, 1436, -2890, -4158], [], [],
  [], [1962, 1745, 117], [611, 1927, -5761, 5132], [2988, -1864, 943, 11044],
  [-1516, 534], [2171, -1241, -3345], [-6671, 2342, -4285, -6543], [-694, 460],
  [], [], [], [],
  [569, -257, 166, 2221], [202, -1247], [3775, -2234, -5884], [-7290, 2408, -4832, -7007],
  [10, -32], [495, 632, 1231], [], [],
  [], [], [], [278, 108],
  [-5482, 1783, -3715, -5393], [-664, -550], [], [-1067, -605],
  [], [], [], [],
  [], [], [], [-33, 34],
  [-477, 31, -5], [-677, 28], [], [],
  [], [], [], [],
  [], [-282, 328, 568], [-1010, -607], [459, 825],
  [], [], [], [],
  [], [], [], [],
  [], [-1562, -1418], [], [],
  [], [], [], [],
  [], [], [], [-108, 68, -71]]
private def B2 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [-4622, -30346], [-6019, -16705, 11663, -3197, -22902, 10678], [],
  [], [], [], [],
  [], [], [], [-26782, 773, 14580],
  [-9411, 10483, -22697], [-4803, -1795, 13967, -7669, -20452, 7942], [], [],
  [], [], [], [],
  [], [15445, -1104, 6343, -24874], [-4113, -1011, -25420, 5901, 5124, 12714], [20903, -12271, -2768, -11754, -4619, 6565],
  [-18251, 10274, 1867, -16674], [], [], [],
  [], [], [], [],
  [-16238, 17512, 7313], [-2331, 446, -24110, 5204, 3042, 13095], [18495, -11315, -2884, -13244, -5365, 9340], [-5144, 3905, 15878, -9971, -21692, 7998],
  [], [], [], [],
  [], [], [-20750, -21030], [-16967, 18233, 7724],
  [-3474, -793, -25266, 5796, 4559, 13240], [-9311, 10396, -22606], [-5056, -10092, 12238, -5573, -21353, 9184], [],
  [], [], [], [],
  [7272, -15155, -15930, -10716], [14192, -1142, 5841, -22512], [-22472, 458, 12319], [17426, -11197, -2921, -14953, -6169, 11793],
  [-18375, 10335, 1826, -16783], [-19023, -19259], [], [],
  [], [], [-1837, -17797], [7491, -15607, -16417, -11024],
  [13362, -609, 5474, -22435], [-3210, -1169, -22360, 4867, 4571, 11575], [15225, -10116, -3018, -15588, -6515, 13490], [-17307, 9589, 1637, -15768],
  [-4977, -9239, 12212, -5072, -20500, 8864], [], [], [],
  [-4066, -25716], [-1836, -17902], [7313, -15186, -15904, -10829], [-15209, 16626, 7024],
  [-2442, 10, -23298, 4972, 3377, 12488], [21662, -12706, -2803, -11746, -4618, 6500], [-9294, 10294, -22373], [-5099, -9411, 11981, -5592, -21278, 8650],
  [], [], [], [],
  [], [8065, -16931, -17838, -11958], [14090, -1320, 5820, -21868], [-22978, 409, 12640],
  [-2789, 131, -24919, 5910, 3358, 13518], [20563, -12506, -2734, -13074, -5268, 8399], [-20282, 11457, 2040, -18382], []]
private def w2 : List Nat := [44992, 64997, 84305, 75658, 88797, 75930, 87405, 101671, 53734, 72619, 0, 44954, 81865, 80101, 80237, 85999, 82284, 75844, 93615, 71435, 0, 0, 44996, 83699, 81477, 75962, 82548, 77109, 87283, 72694, 0, 0, 0, 44653, 70430, 77945, 77955, 84616, 86587, 79320, 0, 0, 0, 0, 44730, 77493, 80833, 72896, 82957, 84272, 0, 0, 0, 0, 0, 44995, 79553, 87822, 77995, 85528, 0, 0, 0, 0, 0, 0, 45000, 80809, 85342, 77092, 0, 0, 0, 0, 0, 0, 0, 44972, 79082, 77158, 0, 0, 0, 0, 0, 0, 0, 0, 45000, 75543, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44997]
private def index2 : shiftIndexOk points E2 I2 5 = true := by decide
private def lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 6 = true := by decide
private def fast2 : SevenPointCertificate.groupRows E2
    (SevenPointCertificate.resZ E2 A2 B2 w2) = true := by decide +kernel
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true :=
  SevenPointCertificate.shiftRow_of_fast E2 A2 B2 w2 _ lengths2
    (SevenPointCertificate.fast_of_group _ _ fast2)

/-! Shift 6. -/
private def E3 : List Nat := [1, 2, 3, 6, 7, 9, 10, 11, 20]
private def I3 : List (Nat × Nat) := [(0, 4), (1, 5), (2, 6), (3, 9), (4, 10), (6, 7), (7, 12), (8, 13), (14, 0)]
private def A3 : List (List Int) := [
  [-674, 1008], [], [140, 5, -274], [-79, 697],
  [-39, 4], [99, -3524, 4725], [170, -112], [1103, -163, 955],
  [-2742, -1650], [], [-93, 8, 221], [],
  [-101, 27], [-883, -742], [12, -113], [880, 86, 845],
  [-5354, 664, -6450, 5562], [485, -603], [], [],
  [260, -121], [-536, -498], [200, -5151, 6907], [-38, 778],
  [-7813, 1067, -9452, 8356], [265, -247], [], [],
  [], [], [586, 60, 548], [-3827, 464, -4611, 3925],
  [], [], [423, 246], [186, -111],
  [], [], [], [],
  [-278, 278], [86, -51], [391, 215], [],
  [-1599, 2735], [], [], [],
  [], [], [-1696, 204, -2045, 1714], [],
  [273, -77], [-471, -54, 888], [], [],
  [], [], [], [],
  [], [-2661, -1604], [260, -5392, 7235], [],
  [], [], [], [],
  [], [], [696, 279], [76, -13],
  [], [], [], [],
  [], [], [], [],
  [136, -24]]
private def B3 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [-5198, -25525, 5303, -3501], [-1730, 26429, 10537, 5014], [], [],
  [], [], [], [],
  [], [28435, 8274, -9833], [11429, 19419, 19890], [-1706, 25230, 9778, 5446],
  [], [], [], [],
  [], [], [-8676, -26969, 7557, -13391], [19984, 4362, -19882],
  [-21728, 2016, 17316, -885], [-6719, -20722, 5737, -10413], [], [],
  [11614, 19321, 19956], [], [], [],
  [-5888, -28234, 5985, -3759], [19106, 4211, -18945], [-22704, 2052, 18148, -894], [-1769, 25988, 10059, 5439],
  [], [], [], [],
  [-21075, -13865], [-7560, -23399, 6599, -11627], [23368, 6769, -8063], [-5120, -24730, 5375, -3362],
  [], [9641, 16872, 17003], [], [],
  [], [10746, -5192, -11160, 19955], [12545, -5938, -12981, 23100], [-70, -24072],
  [-22126, -14564], [-22348, 1843, 17846, -799], [-7143, -22166, 6315, -10940], [-4571, -27535, 6101, -4683],
  [], [], [], [26446, 7468],
  [10495, -5449, -11242, 19963], [-80, -27415], [19562, 4280, -19578], [-21389, 1801, 17093, -679],
  [27466, 7965, -8970], [-1711, 26104, 10382, 4969], [], [],
  [], [], [], [],
  [], [], [23201, 6534], [12506, -6704, -13488, 24065],
  []]
private def w3 : List Nat := [44925, 78117, 74826, 79291, 75910, 79091, 75259, 82132, 83541, 0, 44996, 81763, 81159, 82848, 87154, 90950, 81679, 71284, 0, 0, 44995, 89178, 73793, 86070, 73848, 82413, 68048, 0, 0, 0, 44967, 76959, 74678, 78902, 80773, 119997, 0, 0, 0, 0, 44991, 86663, 84894, 82331, 87677, 0, 0, 0, 0, 0, 44497, 78088, 75080, 86689, 0, 0, 0, 0, 0, 0, 45000, 78676, 86874, 0, 0, 0, 0, 0, 0, 0, 44971, 71879, 0, 0, 0, 0, 0, 0, 0, 0, 44997]
private def index3 : shiftIndexOk points E3 I3 6 = true := by decide
private def lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 4 = true := by decide
private def fast3 : SevenPointCertificate.groupRows E3
    (SevenPointCertificate.resZ E3 A3 B3 w3) = true := by decide +kernel
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true :=
  SevenPointCertificate.shiftRow_of_fast E3 A3 B3 w3 _ lengths3
    (SevenPointCertificate.fast_of_group _ _ fast3)

/-! Shift 7. -/
private def E4 : List Nat := [1, 2, 6, 8, 9, 10, 13, 20]
private def I4 : List (Nat × Nat) := [(0, 5), (1, 6), (3, 10), (5, 7), (6, 8), (7, 13), (10, 11), (14, 1)]
private def A4 : List (List Int) := [
  [], [10061, -4506], [], [],
  [7233, -29261, 12110], [125, 456], [9658, -7387], [726, -1498],
  [], [-207, -112], [-6740, -6524], [5615, -22471, 9267],
  [], [-2444, 5073, -4548], [578, 327], [],
  [], [], [-449, 1012, -1048], [9830, -7504],
  [752, 481], [284, 99], [934, -39], [],
  [], [], [], [-167, 39],
  [-2095, 4382, -3982], [], [1068, 403], [6437, -2939],
  [], [], [], [],
  [], [3368, -123], [], [-48, 41],
  [], [], [], [],
  [], [], [], [6911, -28025, 11602],
  [], [], [], [],
  [], [], [155, -339], [-6594, -6370],
  [], [], [], [],
  [], [], [], []]
private def B4 : List (List Int) := [
  [], [], [], [],
  [], [], [], [-20006, 5439, -2355],
  [-3951, -2236], [], [], [],
  [], [], [], [-102, 8075, -1442, -26651, 12086],
  [-23367, 3620], [-11032, 5629, 24222], [], [],
  [22213, -3715, -18389], [], [], [15518, -19259],
  [-40, 7879, -1305, -25776, 11984], [-28679, 7873, -3446], [20282, -3930, -17690], [],
  [], [], [], [380, -925],
  [], [-295, 6823, -1246, -23224, 10270], [], [-2406, -1355],
  [], [], [], [1821, -740],
  [1625, -660], [116, -217], [-11723, 6068, 25824], [-592, 6814, -1258, -24077, 10352],
  [-26901, 7377, -3261], [], [20279, -3906, -17474], [],
  [25279, -12920], [13825, -17168], [-99, 8473, -1450, -27897, 12809], [-21248, 3286],
  [-11354, 5804, 24869], [], [], [],
  [], [], [], [],
  [], [], [25049, -12861], []]
private def w4 : List Nat := [45000, 112893, 92043, 76409, 67238, 119834, 72309, 98092, 0, 44996, 78595, 44064, 85349, 117376, 95683, 73817, 0, 0, 44882, 75365, 77690, 77939, 69144, 89414, 0, 0, 0, 44997, 117644, 83238, 96821, 117446, 0, 0, 0, 0, 45000, 79995, 80946, 119806, 0, 0, 0, 0, 0, 45000, 83408, 71609, 0, 0, 0, 0, 0, 0, 44992, 76153, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index4 : shiftIndexOk points E4 I4 7 = true := by decide
private def lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 5 = true := by decide
private def fast4 : SevenPointCertificate.groupRows E4
    (SevenPointCertificate.resZ E4 A4 B4 w4) = true := by decide +kernel
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true :=
  SevenPointCertificate.shiftRow_of_fast E4 A4 B4 w4 _ lengths4
    (SevenPointCertificate.fast_of_group _ _ fast4)

/-! Shift 8. -/
private def E5 : List Nat := [1, 3, 7, 8, 9, 12, 13, 17, 20]
private def I5 : List (Nat × Nat) := [(0, 6), (2, 3), (4, 7), (5, 8), (6, 9), (9, 11), (10, 12), (13, 14), (14, 2)]
private def A5 : List (List Int) := [
  [-137, -132], [9980, -4584, -982], [-1010, -786], [32, 86],
  [339, -2407], [-953, -1301], [134, -50], [],
  [9, 829, 476], [], [], [463, -3305],
  [], [-422, -569], [-76, 810], [-34, -742, 850],
  [-18389, -3595, -4536, -4519], [], [], [],
  [396, -132], [57, -903], [-94, -1461, 1703], [],
  [-10177, -2067, -2613, -2317], [506, -241], [-383, 258], [],
  [], [], [-141, -694, 919], [503, -3097],
  [-4842, -1031, -1327, -967], [2, -127], [-5, 225], [],
  [], [], [], [],
  [-245, -356], [-44, -1361], [], [270, -524, -469],
  [7402, -3393, -721], [], [], [],
  [], [], [816, -159], [-5, 67],
  [9996, -4595, -990], [-428, -619], [], [],
  [], [], [], [],
  [-102, 185, 235], [], [-1995, -1552], [],
  [], [], [], [],
  [], [], [-320, 515], [285, -1690],
  [], [], [], [],
  [], [], [], [],
  [-6078, -1210, -1532, -1444]]
private def B5 : List (List Int) := [
  [], [], [], [],
  [], [], [], [12075, -5974, -12431, -25468],
  [-24525, -5177, -4010, -5117], [-22262, -1705], [], [],
  [], [], [], [],
  [-2787, 23303], [16322, -15934, 12945, -6776], [-29148, -6472, -5407, -5855], [-17376, -15378, -10445, 15711],
  [], [], [], [],
  [], [], [23946, 8558, 14041], [],
  [-7772, -11521, -8087, 22870], [2019, 25639, -6202], [], [],
  [], [], [], [-12071, -20192, 16391],
  [16358, -15864, 13667, -6625], [-28049, -6072, -4883, -5744], [-30145, -2292], [2348, 29163, -7250],
  [], [], [], [],
  [11169, -5873, -11719, -23842], [-3119, 26031], [10412, -5516, -10960, -22303], [-7916, -11760, -8098, 22859],
  [-15786, -14065, -9670, 14249], [17511, -16972, 14341, -7189], [], [],
  [], [], [26296, 9409, 15409], [-18756, 10166],
  [-24446, -5356, -4360, -4981], [-8139, -12111, -8423, 23078], [-15689, -14437, -10456, 14355], [2217, 27094, -6635],
  [], [], [], [],
  [], [-21445, 11623], [9847, -4884, -10123, -20655], [-12383, -20675, 16956],
  [-7782, -11709, -8748, 23160], [-16659, -14902, -10228, 15101], [], [],
  [], [], [], [],
  [], [-11137, -18446, 15801], [20688, 7613, 11947], [14806, -14406, 12213, -6065],
  []]
private def w5 : List Nat := [44997, 88993, 72165, 119999, 82207, 85502, 69125, 70767, 86426, 0, 45000, 74725, 80921, 75951, 82147, 97178, 72855, 83310, 0, 0, 44990, 84963, 74048, 80546, 80491, 90234, 77798, 0, 0, 0, 44932, 74079, 81460, 79176, 87500, 78895, 0, 0, 0, 0, 44990, 77305, 81501, 76555, 73406, 0, 0, 0, 0, 0, 44965, 80847, 73368, 84273, 0, 0, 0, 0, 0, 0, 44994, 78387, 88244, 0, 0, 0, 0, 0, 0, 0, 44981, 89218, 0, 0, 0, 0, 0, 0, 0, 0, 42857]
private def index5 : shiftIndexOk points E5 I5 8 = true := by decide
private def lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 4 = true := by decide
private def fast5 : SevenPointCertificate.groupRows E5
    (SevenPointCertificate.resZ E5 A5 B5 w5) = true := by decide +kernel
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true :=
  SevenPointCertificate.shiftRow_of_fast E5 A5 B5 w5 _ lengths5
    (SevenPointCertificate.fast_of_group _ _ fast5)

/-! Shift 9. -/
private def E6 : List Nat := [2, 3, 6, 7, 8, 9, 11, 12, 13, 16]
private def I6 : List (Nat × Nat) := [(1, 3), (2, 4), (3, 7), (4, 8), (5, 9), (6, 10), (8, 11), (9, 12), (10, 13), (12, 14)]
private def A6 : List (List Int) := [
  [262, 360], [], [], [-40, -471],
  [56, 7], [1511, 970], [812, 256, -1085], [-5778, -9014, -4789, 3935],
  [1762, -9004, 3416, 2277], [5649, 3206, -4374], [], [],
  [-39, -755], [-1047, 18], [566, 372], [-629, -1356],
  [-7023, -10648, -5656, 4723], [2847, -14204, 5361, 3420], [2810, 1213, 1347], [-28648, -5263, -4110, -1944],
  [], [], [205, 163], [-1078, -366, 1490],
  [-6218, -9548, -5091, 4430], [1155, -6109, 2393, 1493], [-2944, -4049], [6102, 3432, -4688],
  [-12739, -2360, -1862, -839], [-206, -106], [], [],
  [], [-1172, -2092, -1041, 834], [2159, -10937, 4158, 2674], [1952, 837, 996],
  [3914, 2215, -2980], [-9105, -1663, -1273, -645], [1215, -9640, -6915], [-41, 3],
  [], [], [], [],
  [18, 44, -108], [785, 983], [-15703, -2862, -2210, -1115], [877, -7219, -5103],
  [13, -283], [781, -3757, -1017], [], [],
  [], [], [], [424, 155, -684],
  [861, -7336, -5242], [-9, 408], [-1799, -2487], [-223, -39],
  [], [], [], [],
  [], [], [282, 89], [-1524, 159],
  [197, -872, -230], [], [], [],
  [], [], [], [],
  [], [659, -2276, -538], [-177, -21], [],
  [], [], [], [],
  [], [], [], [],
  [], [516, 753], [], [],
  [], [], [], [],
  [], [], [], [-354, -733]]
private def B6 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [-29361, -291], [12981, -13783, 9857, 7857, -13898, 8607], [],
  [], [], [], [],
  [], [], [], [-16229, -19834],
  [25055, 8864, -9399, -9181, 3929, 2496], [-3941, 2487, -25030, 3624], [], [],
  [], [-27264, -1168, -13311, -5024], [], [],
  [], [], [13632, 13820, 12181, -2903, 17910, 5730], [24571, 7291, -7140, -4911, 1706, 3146],
  [13120, -13974, 9702, 7649, -13926, 9346], [], [], [],
  [], [], [], [],
  [3152, -3835, 20251, 14126], [12786, 13565, 11634, -3517, 16813, 5349], [-22869, -1279, -11557, -4153], [12754, -13098, 9368, 6493, -12975, 9858],
  [], [], [], [],
  [], [], [13568, -6736, 19904], [3812, -4652, 24509, 17091],
  [], [-23134, -1162, -11128, -4249], [13675, -14665, 10351, 8231, -14649, 9442], [],
  [], [], [], [],
  [-22429, -14339, 3235], [-8000, 11296], [8556, 17696, 9013, 865, 16716, 1580], [25017, 6967, -7111, -5971, 1667, 3571],
  [-4008, 2442, -25140, 3603], [17091, -8768, 25519], [], [],
  [], [], [13760, 13365, -19308], [-19740, -12611, 2838],
  [3271, -4065, 21288, 14853], [7316, 19315, 8479, 2114, 16602, 865], [20050, 8118, -9064, -9706, 4258, 1608], [-4160, 2499, -25918, 3776],
  [13143, -13614, 10229, 7657, -13774, 8635], [], [], [],
  [-27231, -204], [11962, 11593, -16793], [13980, -6802, 20092], [3149, -3881, 20385, 14206],
  [12674, 13398, 11496, -3008, 16730, 5730], [26696, 7911, -8017, -6897, 2499, 3404], [-22343, -997, -10689, -4124], [13166, -14002, 9966, 7367, -14022, 9568],
  [], [], [], [],
  [11500, 11125, -16131], [-18358, -11665, 2722], [-8311, 11731], [-19733, -24127],
  [17207, 11646, 14410, -6309, 18459, 8724], [24105, 9689, -10478, -11123, 5366, 1645], [-4016, 2478, -25591, 3686], []]
private def w6 : List Nat := [44989, 80769, 74968, 75627, 88284, 88555, 83947, 75307, 77866, 73824, 0, 45000, 86903, 82704, 79650, 73439, 99568, 79645, 91464, 43704, 0, 0, 44995, 79756, 77457, 70312, 81233, 81398, 79126, 94185, 0, 0, 0, 44622, 76077, 85801, 79736, 76647, 80769, 95973, 0, 0, 0, 0, 44997, 75884, 73602, 82801, 80291, 108877, 0, 0, 0, 0, 0, 44964, 64887, 84513, 74281, 71421, 0, 0, 0, 0, 0, 0, 44995, 80600, 88383, 65199, 0, 0, 0, 0, 0, 0, 0, 44704, 79440, 73003, 0, 0, 0, 0, 0, 0, 0, 0, 45000, 85420, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44966]
private def index6 : shiftIndexOk points E6 I6 9 = true := by decide
private def lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 6 = true := by decide
private def fast6 : SevenPointCertificate.groupRows E6
    (SevenPointCertificate.resZ E6 A6 B6 w6) = true := by decide +kernel
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true :=
  SevenPointCertificate.shiftRow_of_fast E6 A6 B6 w6 _ lengths6
    (SevenPointCertificate.fast_of_group _ _ fast6)

/-! Shift 10. -/
private def E7 : List Nat := [1, 2, 3, 6, 7, 10, 16, 17]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (3, 12), (4, 13), (7, 14), (12, 0), (13, 1)]
private def A7 : List (List Int) := [
  [244, 205], [], [274, -1008], [-2149, 12524],
  [-10935, 1964, 7673], [], [-211, 3150], [-1023, -74],
  [], [123, -431], [], [-9166, 1700, 6450],
  [-15697, 7844, -1675], [16357, -5598], [-1488, -79], [1384, 596],
  [], [], [-146, 157], [-8775, 4351, -747],
  [], [768, -835], [2080, 955], [],
  [], [], [], [2821, -996],
  [560, -608], [], [], [63, 53],
  [], [], [], [],
  [], [-358, 5322], [936, 651], [],
  [], [], [], [],
  [], [], [-489, 666], [1145, 1055],
  [], [], [], [],
  [], [], [-1233, 6940], [-5608, 1042, 3950],
  [], [], [], [],
  [], [], [], [-8201, 4156, -1204]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [], [7940, 18132, 1820, 17115], [25999, 3299, -4506],
  [12235, -24404, 11032, 13044], [], [], [],
  [], [], [-30453, 7240, 8151], [7269, 16456, 1673, 15373],
  [], [9399, -18825, 8558, 10021], [], [],
  [], [], [10507, -27511], [-24641, 5241, 6824],
  [19460, 11919], [-784, 14520, -17426], [15630, 15839], [],
  [], [], [], [],
  [20269, -19007], [19403, 11901], [-1083, 19607, -24462], [10899, -21824, 9921, 11662],
  [], [], [], [],
  [29371, 3670, -5274], [], [9693, -25371], [-1147, 20751, -25598],
  [17819, 18072], [], [], [],
  [], [], [], [8282, 18762, 1918, 17586],
  [29468, 3493, -5501], [17736, -16643], [], [],
  [], [], [], [-25585, 5908, 6982],
  [8442, 18731, 2065, 17146], [], [11454, -22976, 10472, 12255], []]
private def w7 : List Nat := [44994, 68144, 119945, 85888, 72279, 74803, 85099, 84590, 0, 44989, 89180, 87818, 78556, 105055, 67576, 91747, 0, 0, 44997, 90415, 70800, 83052, 76374, 85939, 0, 0, 0, 44552, 78489, 65641, 83322, 83087, 0, 0, 0, 0, 45000, 86371, 74393, 83981, 0, 0, 0, 0, 0, 45000, 90388, 119878, 0, 0, 0, 0, 0, 0, 42515, 71645, 0, 0, 0, 0, 0, 0, 0, 40700]
private def index7 : shiftIndexOk points E7 I7 10 = true := by decide
private def lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 4 = true := by decide
private def fast7 : SevenPointCertificate.groupRows E7
    (SevenPointCertificate.resZ E7 A7 B7 w7) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7
    (SevenPointCertificate.fast_of_group _ _ fast7)

/-! Shift 11. -/
private def E8 : List Nat := [1, 2, 6, 9, 15, 16, 17, 20]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 10), (3, 13), (6, 11), (11, 0), (12, 1), (13, 2), (14, 3)]
private def A8 : List (List Int) := [
  [], [], [2096, -163, 6238], [-711, -670],
  [], [-66, 216], [1465, -2805], [-6554, 29961, 11899],
  [], [-62, -256], [-1021, -1325], [4163, -8018],
  [-13, 72], [165, -303], [], [-7055, -109],
  [], [], [-302, 25], [12417, -870],
  [-4759, 22872, 8999], [-6850, -111], [], [],
  [], [], [], [],
  [], [], [-6091, 28250, 11196], [-431, -1915],
  [], [], [], [],
  [88, -31], [3853, -7350], [3135, -293, 9263], [10880, -765],
  [], [], [], [],
  [], [1233, -168, 3303], [-1286, -1706], [],
  [], [], [], [],
  [], [], [], [-634, -8],
  [], [], [], [],
  [], [], [], []]
private def B8 : List (List Int) := [
  [], [], [], [],
  [-12199, -13579, 13780, 11378, 5843], [25240, 11498, -4264], [-313, 4375, -28973], [],
  [-7066, 28303, -1056], [], [], [],
  [-15395, -16310], [-15554, -16366, 16653, 13784, 7780], [23699, 10484, -4147], [14823, 26054],
  [136, -586], [23572, 1080], [], [377, 523],
  [], [], [], [-13895, -15246, 15587, 12800, 6725],
  [202, 267], [13226, 23161], [], [],
  [], [], [], [-210, 2957, -19582],
  [], [], [-312, 4214, -27945], [-14653, -15536, 15810, 13255, 7128],
  [], [], [], [],
  [], [], [24894, 11300, -4347], [-16638, -17490],
  [-6151, 25148, -938], [], [], [],
  [], [], [-13102, -13692, 13864, 11689, 6438], [],
  [-530, -750], [-7115, 28651, -1262], [], [],
  [], [], [], [],
  [150, -287], [25303, 1161], [199, 307], []]
private def w8 : List Nat := [45000, 77394, 117815, 119946, 85665, 80624, 76565, 65888, 0, 44996, 92019, 80350, 94847, 68112, 85562, 72584, 0, 0, 44995, 112232, 48721, 79338, 83528, 76123, 0, 0, 0, 45000, 73373, 90863, 71973, 100195, 0, 0, 0, 0, 44999, 82999, 115170, 114046, 0, 0, 0, 0, 0, 44375, 76116, 87920, 0, 0, 0, 0, 0, 0, 45000, 119972, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index8 : shiftIndexOk points E8 I8 11 = true := by decide
private def lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 5 = true := by decide
private def fast8 : SevenPointCertificate.groupRows E8
    (SevenPointCertificate.resZ E8 A8 B8 w8) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8
    (SevenPointCertificate.fast_of_group _ _ fast8)

/-! Shift 12. -/
private def E9 : List Nat := [1, 3, 8, 9, 13, 15, 16, 20]
private def I9 : List (Nat × Nat) := [(0, 10), (2, 7), (5, 11), (6, 12), (10, 14), (11, 1), (12, 2), (14, 4)]
private def A9 : List (List Int) := [
  [], [-15750, 5302, 21121], [], [276, -11],
  [], [8074, 3655], [-7696, 302], [-138, 25],
  [], [], [931, -543], [-538, -206],
  [1210, -256, 268], [], [], [376, 455],
  [], [], [782, -175, 116], [],
  [8506, 3851], [57, 69], [1896, 602], [-676, -813],
  [], [], [], [],
  [-9588, 389], [1275, 389], [], [-18476, 6222, 24782],
  [], [], [], [],
  [38, 90], [-401, -488], [-15927, 5323, 21305], [],
  [], [], [], [],
  [], [-34, -32], [1190, -773], [],
  [], [], [], [],
  [], [], [-15, -293], [2192, -451, 543],
  [], [], [], [],
  [], [], [], []]
private def B9 : List (List Int) := [
  [], [], [], [],
  [], [24563, 12097], [-2007, 1790], [251, -386],
  [], [], [], [],
  [], [-9447, -19766, 10156], [18806, 9309, 6215, -15830, 7037], [-8588, 16525, -26275],
  [15571, 16372], [-13913, 1128, 27907], [], [],
  [], [], [], [-10820, -23183, 11518],
  [-6230, 11989, -19053], [383, -618], [-7146, 26982], [],
  [], [], [], [],
  [20624, 10241, 6566, -18183, 7674], [-1407, 1255], [-11408, 919, 22906], [994, -2218],
  [], [], [], [],
  [], [], [21842, 10617, 6979, -19087, 8044], [26213, 12906],
  [15356, 16145], [], [], [],
  [], [], [-10868, -23670, 11442], [18989, 9476, 6031, -16888, 7075],
  [-7281, 14002, -22212], [-6059, 22880], [], [],
  [], [], [], [],
  [17022, 8701, 5704, -14975, 6526], [-13183, 1059, 26442], [984, -2022], []]
private def w9 : List Nat := [45000, 83883, 94475, 92717, 71857, 78588, 116671, 119987, 0, 45000, 71258, 119956, 119740, 90845, 81047, 68121, 0, 0, 44965, 81045, 82857, 66623, 79336, 80583, 0, 0, 0, 45000, 115099, 77226, 78899, 70286, 0, 0, 0, 0, 44998, 95155, 46079, 86758, 0, 0, 0, 0, 0, 44999, 91888, 76295, 0, 0, 0, 0, 0, 0, 44995, 119480, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index9 : shiftIndexOk points E9 I9 12 = true := by decide
private def lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private def fast9 : SevenPointCertificate.groupRows E9
    (SevenPointCertificate.resZ E9 A9 B9 w9) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9
    (SevenPointCertificate.fast_of_group _ _ fast9)

/-! Shift 13. -/
private def E10 : List Nat := [2, 3, 7, 8, 9, 12, 15, 20]
private def I10 : List (Nat × Nat) := [(1, 7), (2, 8), (4, 11), (5, 12), (6, 13), (9, 14), (11, 2), (14, 5)]
private def A10 : List (List Int) := [
  [69, -62], [], [], [3551, -2898, 6728],
  [-12573, -12131], [-3692, 6673], [], [79, -27],
  [], [], [9209, -7564, 16937], [-9143, -8824],
  [-357, -2435], [-1929, 4403, 8847], [], [-685, -826],
  [], [], [-567, 718], [-1585, 3656, 7411],
  [1258, -292], [], [142, -49], [-243, 678],
  [], [], [], [333, -79],
  [], [-984, -1137], [-583, -702], [],
  [], [], [], [],
  [], [], [496, 652], [-803, 1344],
  [], [], [], [],
  [], [68, 45], [-432, 1574], [-221, -1504],
  [], [], [], [],
  [], [], [3891, -3205, 6961], [-1291, 2916, 5911],
  [], [], [], [],
  [], [], [], [-306, -291]]
private def B10 : List (List Int) := [
  [], [], [], [],
  [], [], [-9123, 20423, -13838], [-17020, -25523],
  [19220, 20437, 6191], [], [], [],
  [], [], [-8159, -3651, -24655, -3247], [-20464, -5257, 23092],
  [2554, -19826, -2039, -15844], [4016, -24986], [], [],
  [], [], [], [-10779, 24003, -16231],
  [-17685, -10457], [2535, -20996, -2247, -16635], [17376, 18249, 5427], [],
  [], [], [], [-8129, -3714, -27403, -4127],
  [-14479, -21694], [-20378, -12090], [], [20807, 22036, 6611],
  [], [], [], [22709, 570],
  [], [27518, 684], [2326, -24368, -2835, -18825], [4229, -26464],
  [-20340, -5210, 22836], [], [], [],
  [], [], [-6870, -2977, -22141, -2841], [-9759, 21525, -14556],
  [], [-16966, -4283, 18941], [], [],
  [], [], [], [],
  [], [-7833, -3835, -25769, -3707], [3412, -23636, -2166, -19256], []]
private def w10 : List Nat := [44999, 78729, 87260, 95579, 70724, 117091, 85409, 72944, 0, 45000, 66533, 75475, 91625, 77044, 85084, 70959, 0, 0, 44957, 83238, 119916, 71918, 92281, 72184, 0, 0, 0, 44994, 71888, 83975, 81435, 77608, 0, 0, 0, 0, 45000, 71882, 119966, 94075, 0, 0, 0, 0, 0, 44999, 86618, 82191, 0, 0, 0, 0, 0, 0, 41306, 70454, 0, 0, 0, 0, 0, 0, 0, 44990]
private def index10 : shiftIndexOk points E10 I10 13 = true := by decide
private def lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 4 = true := by decide
private def fast10 : SevenPointCertificate.groupRows E10
    (SevenPointCertificate.resZ E10 A10 B10 w10) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10
    (SevenPointCertificate.fast_of_group _ _ fast10)

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 3, 6, 7, 8, 11, 17, 20]
private def I11 : List (Nat × Nat) := [(0, 7), (1, 8), (2, 9), (3, 11), (4, 12), (5, 13), (8, 14), (13, 0), (14, 6)]
private def A11 : List (List Int) := [
  [276, -40], [-2615, -6692, 6088], [687, -376], [],
  [837, 731], [-5724, 8847, -12083, -9580], [434, 96, 290], [1965, -1713],
  [], [], [201, -48], [],
  [1805, 1588], [-1633, 2588, -3356, -2741], [13, -414], [-999, 983],
  [-124, -123], [361, 845], [], [],
  [183, -149], [-4033, 6376, -8353, -6783], [-258, 1375], [2205, -2128],
  [-1825, 536, -605], [-386, 366], [86, -16], [],
  [], [], [-479, 85, -246], [-515, 499],
  [-2481, 286, -525], [], [778, -18], [-562, 340],
  [], [], [], [],
  [-1500, 33, -171], [], [2547, -2215], [],
  [363, -54], [], [], [],
  [], [], [], [-212, -240],
  [], [-2844, -7698, 6951], [], [],
  [], [], [], [],
  [-443, 427], [-2251, -5629, 5138], [1700, -1638], [],
  [], [], [], [],
  [], [], [-1281, 1928, -2804, -2147], [-1195, -188, -241],
  [], [], [], [],
  [], [], [], [],
  [375, -271]]
private def B11 : List (List Int) := [
  [], [], [], [],
  [], [], [], [-3978, -14605, -20025, 760],
  [18744, -15886, -3843, -18902], [-7622, 2266, 6982, 27496], [], [],
  [], [], [], [],
  [-10475, -11391, -22157], [191, -26985], [2454, 22521], [-6937, 1624, 6254, 25444],
  [], [], [], [],
  [], [8908, -13912, 24591], [18428, -20982, 1725, -13812], [12056, -9157, -24147, -2868],
  [6122, 9865, -26114], [15150, -17231, 1432, -11364], [], [],
  [], [], [], [9525, -14942, 26413],
  [15394, -13037, -3115, -15462], [11137, -8474, -22739, -2510], [5420, 9205, -24591], [-7163, 2023, 6659, 26313],
  [], [], [], [],
  [], [113, -25364], [15610, -13304, -3174, -15770], [12961, -9830, -26299, -2746],
  [2233, 20422], [-7198, 2142, 6760, 26424], [], [],
  [], [-7517, 22907], [-11267, -12324, -24079], [-4382, -16924, -23360, 1079],
  [-9141, 27873], [11852, -8924, -23487, -2968], [6611, 10269, -27115], [16702, -19137, 1417, -12583],
  [], [], [], [],
  [], [], [7587, -11909, 20792], [-11038, -11998, -23710],
  [-4153, -16487, -23130, 866], [17590, -14828, -3725, -17615], [], [],
  [], [], [], [],
  [], [], [-4499, -16004, -21761, 823], [15053, -17313, 1110, -11416],
  []]
private def w11 : List Nat := [44995, 72161, 94307, 78974, 87151, 70390, 77051, 88124, 71212, 0, 44997, 83136, 78873, 82631, 86019, 77277, 83477, 83546, 0, 0, 44997, 78483, 83960, 71340, 76776, 76104, 71320, 0, 0, 0, 44984, 80368, 98569, 80972, 88384, 69396, 0, 0, 0, 0, 44884, 79983, 75211, 78602, 119992, 0, 0, 0, 0, 0, 45000, 79718, 78759, 85152, 0, 0, 0, 0, 0, 0, 44980, 74168, 82191, 0, 0, 0, 0, 0, 0, 0, 44107, 87027, 0, 0, 0, 0, 0, 0, 0, 0, 44988]
private def index11 : shiftIndexOk points E11 I11 14 = true := by decide
private def lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 4 = true := by decide
private def fast11 : SevenPointCertificate.groupRows E11
    (SevenPointCertificate.resZ E11 A11 B11 w11) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11
    (SevenPointCertificate.fast_of_group _ _ fast11)

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2735380, [73945, 81947, 55501, 66431, 65982, 78519, 62481, 72389, 79758, 67922, 72251, 56038, 46691, 59362, 75233, 53164, 70378, 70600, 82404, 55777, 62109, 72991, 77390, 74185, 43390, 60840, 65030, 72390, 61991, 66406, 72531, 58000, 75292, 83469, 61164, 70031, 69496, 81202, 86179, 74521]),
  (2962693, [45799, 63415, 50038, 112301, 66958, 80901, 104327, 78516, 100024, 41582, 71349, 71181, 74495, 31934, 34796, 87010, 95163, 53147, 89837, 87484, 95348, 104142, 43911, 67279, 119321, 68571, 77663, 103288, 39934, 83918, 58717, 26479, 91854, 77018, 96344, 92137, 67088, 59163, 84285, 65976]),
  (2763772, [56006, 83723, 112047, 72942, 70617, 82405, 95006, 20632, 74556, 126851, 61742, 100642, 69291, 63616, 65497, 63943, 76251, 56780, 82477, 44163, 29223, 66016, 98902, 33758, 82394, 83825, 67625, 55187, 20929, 89032, 105908, 51912, 25538, 72852, 92334, 58353, 45833, 97254, 38915, 68795]),
  (2852326, [68137, 56803, 42184, 62077, 89438, 30746, 115589, 53454, 30708, 80192, 37799, 67477, 83813, 108525, 70620, 49704, 64434, 64736, 87765, 93410, 91592, 70277, 44472, 81381, 52009, 58228, 76799, 57314, 83166, 27260, 109512, 77108, 80137, 79037, 113172, 67102, 85301, 80306, 113256, 47286]),
  (2827642, [59013, 63359, 125946, 45512, 79075, 92153, 52269, 66789, 72857, 53548, 57841, 87152, 65119, 29575, 125302, 52075, 81024, 77043, 48689, 93059, 102683, 70609, 58431, 66609, 33710, 52358, 64152, 54386, 109746, 93999, 81779, 54882, 99996, 42910, 88137, 103785, 69481, 54439, 44559, 53591]),
  (2523454, [65387, 65004, 31132, 81938, 48836, 64000, 53712, 50714, 57340, 91044, 44168, 45296, 88776, 56366, 44974, 81469, 34879, 104773, 40283, 46178, 94913, 105008, 105485, 56709, 53902, 76711, 74691, 63121, 96138, 70226, 56470, 44936, 42162, 96284, 73647, 58152, 37843, 6765, 45888, 68134]),
  (2934635, [78109, 98644, 112039, 102217, 99832, 46148, 38175, 74722, 58188, 54353, 40262, 58505, 35994, 104136, 85369, 69783, 71939, 88443, 86223, 67515, 44153, 103365, 49187, 91196, 102846, 73413, 82262, 58155, 97306, 71268, 23902, 83715, 45748, 104239, 60219, 80567, 95554, 96292, 36240, 64412]),
  (2419750, [86268, 44036, 80029, 64782, 68291, 42957, 49847, 83061, 53508, 41112, 84208, 91141, 54166, 40610, 93804, 75877, 48772, 39394, 74734, 28390, 52219, 36767, 45587, 60467, 84875, 68031, 49446, 98160, 66323, 56959, 36472, 73584, 44330, 51654, 89993, 20692, 54796, 40494, 110085, 33829]),
  (2774480, [84473, 42871, 60298, 29211, 76765, 100261, 71906, 71971, 99218, 25312, 118889, 86065, 75796, 113508, 68664, 75007, 23746, 62949, 60788, 70461, 55088, 72263, 48772, 88750, 90091, 67626, 72193, 80834, 57907, 41444, 113345, 58949, 64939, 87693, 45691, 83476, 51290, 64899, 23970, 87101]),
  (2398955, [34598, 47189, 59176, 48556, 4808, 39796, 55751, 86689, 27594, 67271, 76517, 10383, 60797, 45175, 47313, 75263, 47483, 80675, 82773, 90012, 50104, 26373, 65931, 54632, 77432, 51134, 75578, 53080, 52986, 81369, 75794, 86343, 107742, 59005, 71111, 62370, 77616, 87325, 18412, 76799]),
  (3008157, [71257, 101406, 55551, 68702, 99297, 92803, 48050, 76254, 55530, 86128, 91791, 84585, 71200, 79854, 32181, 52771, 102463, 54353, 69726, 59966, 84767, 60064, 75677, 44181, 90820, 74121, 71643, 76062, 128795, 52873, 71964, 111688, 94636, 28580, 73330, 76082, 44960, 75239, 92036, 126771]),
  (2597404, [31563, 78238, 63899, 44172, 29844, 39146, 64206, 91777, 51867, 79731, 84338, 65449, 36618, 52682, 48846, 99414, 46238, 86906, 58041, 113323, 54811, 56350, 50916, 51825, 56471, 63810, 68357, 44102, 37996, 100311, 50985, 92619, 96972, 67919, 79646, 32856, 98623, 82452, 44831, 99254]),
  (2741510, [94704, 67235, 36108, 11286, 77563, 91971, 48832, 71143, 103802, 53575, 109375, 80808, 90884, 96143, 68927, 71823, 54101, 65314, 37921, 83324, 59378, 65721, 38846, 87910, 91107, 93130, 51441, 52919, 57016, 46306, 92687, 74504, 59679, 98012, 52819, 86891, 42211, 74987, 41006, 60101]),
  (2463879, [71605, 20843, 75622, 55651, 81751, 60497, 43007, 74119, 35189, 59010, 95313, 103827, 60638, 67659, 69532, 43944, 39903, 50487, 90284, 52708, 46622, 52444, 70680, 71791, 78313, 72745, 31133, 98403, 60190, 88700, 32696, 65264, 47636, 49800, 64199, 41301, 69617, 22270, 111279, 37207]),
  (2710746, [90067, 69654, 125751, 48583, 64897, 112461, 53814, 73977, 69362, 39462, 33218, 70157, 74761, 42176, 84260, 54227, 88834, 59345, 29517, 107454, 46823, 74447, 64594, 56429, 24136, 65970, 101653, 49682, 87681, 78962, 83957, 68740, 92246, 51179, 68208, 81482, 98793, 32607, 58118, 33062])
]
private def row1 : MatrixRow := [
  (2739550, [66079, 74666, 75808, 48441, 56220, 70951, 77453, 60557, 81803, 61673, 69010, 62332, 81363, 66127, 59519, 61001, 62596, 62268, 90214, 46506, 79858, 53147, 68058, 80649, 60903, 72613, 87562, 73567, 81765, 74816, 61275, 63253, 63073, 73272, 56544, 65007, 72167, 71233, 71666, 74535]),
  (2893413, [73380, 64870, 51949, 98452, 68488, 61190, 101993, 50833, 69520, 22407, 59261, 73093, 77705, 31241, 51462, 91622, 83784, 51911, 73402, 85166, 97225, 105485, 75826, 78387, 117322, 61216, 61904, 97781, 58308, 92766, 91013, 24363, 112198, 75691, 56079, 70109, 56076, 82524, 77607, 59804]),
  (2903681, [70147, 72479, 54166, 67273, 75746, 70620, 60146, 94292, 73910, 76266, 103296, 64250, 99730, 105576, 72683, 83859, 96748, 86025, 41359, 64041, 107097, 66492, 118114, 96775, 63500, 33812, 83337, 52283, 35641, 92996, 50153, 68265, 34972, 26484, 90083, 73364, 81810, 92404, 65448, 38039]),
  (2966391, [80814, 88414, 41284, 56757, 96108, 47535, 111449, 65757, 40818, 86651, 64533, 69457, 70488, 76736, 78534, 62078, 42737, 76436, 95334, 92231, 72086, 73265, 64056, 76384, 75624, 90037, 62348, 39699, 100250, 29104, 94651, 69194, 61580, 74551, 96124, 94067, 116161, 71279, 115335, 46445]),
  (2721682, [72641, 69453, 132499, 45936, 85123, 114072, 69841, 73447, 55766, 52359, 51580, 66536, 79468, 34096, 110600, 32093, 88632, 79045, 32713, 92362, 68720, 69946, 55097, 62252, 60434, 54534, 77847, 49038, 88406, 73299, 77818, 48840, 93956, 52374, 64123, 72127, 85814, 26542, 53556, 48697]),
  (2545006, [63825, 61314, 17455, 84967, 42273, 56308, 45175, 40770, 81247, 90010, 33833, 64584, 62978, 73089, 55396, 59007, 48093, 102678, 36451, 74603, 91914, 110907, 88730, 43037, 40732, 78743, 69791, 84957, 88776, 70959, 69759, 43538, 33328, 95961, 67242, 42211, 66593, 24161, 52289, 87322]),
  (2774287, [49119, 44200, 93473, 102961, 75179, 67093, 78485, 53247, 79735, 85801, 35619, 35850, 62325, 79562, 76968, 108615, 77533, 64075, 46420, 95666, 86539, 32872, 67023, 88167, 53364, 96248, 34373, 79097, 67164, 38781, 33823, 114927, 63603, 73599, 19427, 90864, 55679, 78930, 98775, 89106]),
  (2455410, [65699, 47913, 69416, 64300, 80100, 54317, 36549, 84008, 63423, 55158, 74561, 83596, 83429, 70175, 89899, 88127, 41225, 23468, 65387, 39816, 35068, 61623, 48080, 51860, 61593, 51634, 23535, 101952, 80685, 86518, 46786, 78780, 52878, 48954, 75901, 32451, 74096, 47190, 95837, 19423]),
  (2750765, [62950, 52957, 57320, 38426, 91553, 78957, 61320, 71957, 115732, 44128, 121716, 78702, 65674, 92635, 93602, 78030, 27577, 68816, 37638, 76392, 40708, 76889, 46954, 100265, 69452, 75652, 72905, 46245, 71365, 44293, 97135, 58319, 75788, 94024, 72605, 80655, 11832, 71052, 51464, 77081]),
  (2421621, [26853, 63704, 63531, 43792, 34645, 36860, 67097, 97377, 33184, 66546, 67467, 51981, 33428, 49242, 34877, 72664, 41421, 55683, 57768, 92616, 57079, 37192, 88242, 51354, 72454, 43890, 69418, 54174, 55027, 57569, 55804, 77309, 103071, 79364, 88149, 56228, 91438, 86610, 12328, 94185]),
  (2818983, [72334, 85131, 55241, 91642, 51917, 104614, 22687, 57896, 56862, 86192, 101609, 71469, 71797, 81765, 33200, 36459, 96031, 83549, 66715, 52603, 71740, 61905, 44816, 29523, 97522, 70950, 70579, 67183, 106819, 66220, 74774, 100209, 88756, 25431, 71270, 88139, 34303, 87881, 84788, 96462]),
  (2581360, [72731, 65261, 50766, 64942, 41970, 50769, 75937, 106079, 44113, 53538, 87929, 48444, 54899, 49773, 44711, 48273, 46545, 76576, 101965, 104432, 34769, 46966, 80182, 68465, 41360, 92416, 39189, 56141, 41238, 93752, 44790, 92792, 110870, 58964, 82534, 49687, 68215, 74560, 22298, 92519]),
  (2880128, [89444, 33359, 57715, 41098, 104229, 96714, 61176, 73340, 95883, 52566, 110580, 103376, 60272, 89570, 84072, 87369, 20682, 75056, 53038, 78273, 59961, 75132, 52880, 101271, 78398, 67255, 95224, 54607, 50651, 45321, 101909, 67436, 83434, 99135, 55308, 71847, 32544, 82118, 48751, 89134]),
  (2556240, [72099, 57394, 40974, 93592, 45133, 81910, 35738, 61859, 59489, 94380, 36187, 61451, 62636, 63425, 70675, 73693, 53267, 88214, 67409, 28241, 95509, 123749, 79255, 58669, 33569, 124052, 56703, 32643, 51426, 63031, 72815, 31296, 41636, 73627, 75707, 45276, 74165, 31499, 58773, 85074])
]
private def row2 : MatrixRow := [
  (2798634, [57004, 62323, 69300, 50271, 66788, 62020, 71325, 64206, 84300, 70295, 66853, 64937, 98558, 74182, 63955, 83918, 71927, 61762, 75731, 63304, 66099, 66538, 60933, 65271, 52132, 62281, 82715, 84554, 83762, 81619, 65104, 67240, 66571, 71133, 64417, 65656, 82359, 74222, 66951, 86118]),
  (2906333, [76497, 96329, 111390, 63381, 97420, 34496, 43159, 74546, 53519, 56023, 69599, 49620, 35085, 102270, 78683, 60281, 89598, 97817, 98954, 57764, 55554, 112781, 63619, 81444, 89643, 70496, 86231, 74057, 76801, 73866, 42209, 93100, 61948, 104793, 32946, 56737, 87230, 86359, 59503, 50585]),
  (2890274, [65487, 105365, 32311, 76466, 58647, 73097, 88690, 104161, 87533, 72892, 73140, 76200, 88981, 105282, 90166, 71457, 95538, 84200, 49895, 75752, 92192, 68368, 123523, 106085, 60998, 29423, 82039, 47583, 32888, 70537, 52278, 71760, 64618, 23229, 60428, 55747, 79933, 81112, 61932, 50341]),
  (3011097, [93878, 77265, 36383, 71617, 72956, 49304, 100240, 52353, 36668, 111934, 60486, 80578, 90948, 89481, 81120, 58972, 43941, 86983, 82573, 92093, 68993, 66503, 29040, 90094, 74470, 87129, 64126, 58955, 97634, 52782, 105779, 81888, 89115, 64236, 99185, 79758, 109978, 86087, 99967, 35605]),
  (2640613, [73133, 44804, 119320, 53324, 112834, 94241, 57416, 90173, 81236, 71827, 41466, 53608, 69379, 24517, 71925, 36899, 89300, 88383, 32814, 78213, 70096, 69059, 40228, 50023, 39606, 58885, 91655, 38464, 57668, 89376, 81768, 63763, 89128, 44253, 72068, 86700, 84546, 29784, 59863, 38868]),
  (2731968, [43217, 89021, 61012, 99118, 50088, 88658, 37987, 67426, 74331, 75596, 102917, 72996, 73014, 66049, 40180, 16834, 88097, 82702, 85564, 55816, 77520, 62246, 37279, 28526, 92179, 44531, 77399, 64143, 103786, 48255, 74375, 91504, 75797, 23874, 65990, 99098, 30300, 85763, 80052, 98728]),
  (2882481, [53738, 63245, 90415, 102769, 83438, 81835, 99574, 67309, 89085, 75443, 48933, 56711, 46890, 83680, 62861, 87438, 56562, 46231, 65522, 101568, 74553, 23713, 80580, 82960, 46105, 124661, 59733, 69061, 77182, 60417, 48518, 124193, 73428, 65451, 25458, 98895, 54651, 56835, 96841, 75999]),
  (2506165, [48659, 41520, 71668, 58656, 70029, 78338, 40960, 86450, 55968, 47747, 58618, 109544, 68221, 59578, 84555, 55673, 53661, 44059, 63787, 42405, 58554, 46721, 66966, 59937, 75860, 53210, 35431, 107990, 62848, 55564, 42306, 89910, 67552, 76139, 80963, 11406, 68668, 56267, 120594, 29183]),
  (2746386, [88943, 58707, 50438, 23548, 77056, 101968, 47583, 81868, 116676, 46241, 119063, 70766, 60865, 94917, 76940, 75809, 41067, 61571, 35791, 67298, 56245, 69432, 28854, 97354, 84604, 78407, 48879, 61126, 59911, 48101, 99265, 55870, 56854, 108587, 76806, 88885, 39040, 66253, 53213, 71585]),
  (2808645, [66687, 24959, 89278, 96137, 74606, 69909, 92591, 52862, 65161, 67951, 69999, 55413, 69803, 78381, 67814, 61928, 75562, 48811, 61581, 101552, 86396, 22372, 87968, 101144, 54530, 115566, 45467, 76643, 60838, 61575, 29783, 93904, 61206, 82875, 32466, 114639, 54372, 65253, 85842, 84821]),
  (2797858, [75120, 72332, 60729, 77263, 74471, 65188, 53263, 75800, 58321, 60470, 95405, 107410, 46312, 74615, 25916, 44504, 106830, 78979, 79089, 53932, 80623, 70325, 75122, 30599, 84926, 62617, 87937, 65905, 114454, 28351, 77481, 74573, 73106, 27155, 67642, 78765, 37540, 60058, 82559, 132171]),
  (2521234, [62712, 69528, 64417, 50545, 22273, 45585, 52178, 97394, 45724, 77644, 60515, 43019, 41511, 36908, 55218, 89098, 42243, 69108, 74653, 116550, 47933, 45257, 81475, 54164, 75569, 55618, 48987, 53024, 42909, 63610, 39398, 70599, 101758, 65383, 105637, 56715, 80089, 86769, 23079, 106438]),
  (2773402, [77776, 101679, 106023, 57326, 94740, 12899, 61034, 73592, 37040, 42271, 76138, 17263, 43413, 89732, 93729, 81821, 87200, 90226, 101597, 40958, 49694, 103318, 71396, 86608, 98104, 51250, 62444, 68523, 94393, 71528, 62785, 85531, 47150, 83024, 44544, 64577, 56914, 69631, 54849, 60682])
]
private def row3 : MatrixRow := [
  (2781770, [72189, 65004, 58933, 63743, 64390, 65777, 76719, 64571, 84909, 73654, 70437, 67202, 74963, 72398, 72174, 74468, 68333, 82559, 71528, 47150, 59929, 50669, 62005, 65644, 48106, 63867, 71682, 80683, 85968, 83447, 64898, 52615, 72607, 84092, 65272, 78794, 88056, 71715, 64577, 76043]),
  (2950705, [76850, 61466, 55952, 114067, 70669, 73302, 81351, 55859, 54326, 43584, 87328, 63305, 73258, 33153, 54661, 73500, 68464, 27256, 69029, 48931, 76798, 96288, 70738, 97621, 117367, 86256, 85289, 91200, 54879, 111196, 79644, 47758, 124196, 72011, 67381, 80570, 83546, 79124, 76852, 65680]),
  (2827264, [55734, 87399, 89972, 59750, 68187, 95348, 85565, 24218, 67592, 114254, 65064, 87126, 57260, 46139, 70684, 77768, 84489, 48109, 88763, 58374, 19133, 54308, 115037, 54839, 77344, 85387, 82912, 72336, 40436, 84463, 112571, 78494, 37772, 71672, 87880, 79557, 50503, 76589, 52827, 61409]),
  (2689052, [25940, 82896, 80658, 66360, 65463, 100768, 116737, 56518, 64112, 98489, 35518, 104516, 56597, 51619, 73612, 61897, 67998, 51167, 83416, 46960, 11163, 65728, 108172, 40388, 86916, 77545, 81858, 48143, 49663, 61536, 99998, 73377, 34151, 79778, 59229, 76489, 61516, 82903, 42820, 56438]),
  (2974003, [65182, 107115, 59390, 90031, 45614, 65743, 88950, 108572, 71922, 69263, 109393, 69597, 92899, 98399, 102061, 85234, 68365, 70798, 52885, 76181, 107164, 63288, 106974, 88202, 57044, 46886, 103291, 48680, 43520, 87466, 65512, 77417, 30312, 40502, 63028, 66784, 88197, 65720, 70544, 55878]),
  (2916549, [114100, 79677, 22611, 51415, 66307, 54970, 84967, 44794, 34619, 89491, 56078, 38909, 93668, 88264, 102177, 52767, 66897, 58781, 89202, 116329, 60561, 84672, 59782, 53695, 85991, 73677, 64679, 60261, 80577, 42876, 94482, 65068, 72478, 79524, 97758, 86651, 94524, 75344, 114721, 63205]),
  (2767224, [81215, 63926, 105272, 43857, 82511, 109310, 70692, 65428, 85574, 41396, 44978, 69189, 58638, 25162, 105747, 31670, 87788, 89318, 46786, 106591, 82807, 74896, 55009, 54617, 50077, 69775, 77815, 50376, 87095, 94263, 81122, 78988, 87004, 43094, 67733, 76481, 88485, 34041, 55446, 43052]),
  (2473501, [62620, 52820, 40782, 74628, 62501, 56640, 52267, 54424, 50655, 74224, 23553, 75558, 81301, 61773, 54800, 87831, 42816, 93902, 44196, 37196, 89882, 111059, 62672, 59336, 49702, 98810, 90137, 31083, 74364, 67469, 56279, 60474, 45106, 64359, 76754, 50957, 29721, 27127, 51226, 92497]),
  (2448980, [56976, 50513, 54232, 73389, 84519, 61544, 8776, 90722, 70684, 52526, 69095, 89566, 65960, 52190, 77546, 82917, 46229, 22087, 84775, 63191, 53792, 50328, 69890, 51171, 64540, 28775, 29871, 106958, 66837, 64825, 64717, 75705, 41942, 73508, 68529, 51171, 70527, 33357, 99350, 25750]),
  (2720888, [95891, 59901, 58995, 28682, 69057, 108136, 67116, 72754, 107796, 41579, 94814, 79480, 66884, 100668, 61143, 62285, 37585, 63731, 34890, 74068, 59297, 72718, 31295, 112521, 91977, 72721, 66597, 65133, 59286, 38463, 90356, 68752, 65785, 101156, 59432, 60076, 30343, 79482, 39498, 70545]),
  (2488934, [52427, 49522, 76704, 51146, 37073, 33257, 82215, 97466, 48164, 78724, 93337, 20913, 61423, 39058, 39202, 78113, 47959, 84578, 75710, 97911, 52060, 60406, 63601, 50102, 62775, 46254, 38479, 53468, 53934, 67129, 68816, 84344, 93861, 54128, 71630, 25927, 72787, 90829, 35392, 98110]),
  (2544719, [45354, 62265, 69574, 36030, 27331, 44103, 51399, 117995, 32520, 73053, 73824, 67990, 36672, 42435, 29682, 86645, 61549, 78743, 83030, 105677, 52485, 32965, 55573, 74201, 63200, 72594, 55097, 50753, 31233, 73983, 52324, 70333, 114398, 68836, 90298, 43729, 87953, 88985, 43599, 96309])
]
private def row4 : MatrixRow := [
  (2681539, [63977, 76759, 66720, 55845, 75695, 71494, 69506, 52266, 82047, 57853, 60146, 64878, 68576, 74653, 55735, 69124, 69146, 76797, 78191, 39783, 69162, 47599, 55120, 79705, 60104, 59648, 70820, 71866, 72234, 71598, 58181, 52807, 66649, 72057, 71850, 69246, 83292, 71452, 66540, 82418]),
  (2850571, [62627, 76751, 53247, 111662, 84145, 74994, 81997, 66049, 59505, 33195, 59324, 61990, 70798, 29905, 39993, 85677, 69235, 21313, 61598, 75782, 86598, 98542, 74133, 84959, 109602, 75099, 84453, 99275, 49271, 76457, 75437, 20973, 114125, 71775, 69885, 80591, 67804, 92952, 76760, 62093]),
  (2739839, [63352, 62647, 95068, 66735, 59161, 88994, 111138, 23498, 38496, 117270, 67946, 81611, 65430, 63657, 75250, 85066, 107102, 57365, 78277, 58412, 19400, 50858, 91508, 58379, 82587, 64079, 75902, 81785, 50842, 80548, 112517, 59452, 22583, 71007, 68587, 53792, 46534, 72142, 45906, 64956]),
  (3080514, [88602, 90552, 100226, 67828, 94873, 50083, 30398, 79556, 68449, 69922, 51871, 47564, 60780, 88890, 93459, 79478, 91233, 110870, 105040, 68806, 55925, 106728, 71931, 59688, 121801, 65685, 80632, 88143, 75029, 88388, 44563, 99202, 66786, 120723, 60819, 59457, 76785, 87771, 54550, 57428]),
  (2956944, [76937, 103118, 63068, 86123, 67767, 70659, 77629, 102396, 84672, 80718, 94709, 47973, 113422, 100019, 95364, 52405, 74707, 77262, 39291, 58693, 90750, 69367, 112500, 113281, 75822, 41355, 85650, 58309, 21389, 78019, 52513, 79463, 56291, 19916, 84039, 46086, 78229, 72091, 80526, 74416]),
  (2910134, [98010, 64222, 42226, 46945, 89201, 40289, 90434, 42583, 34515, 97599, 51593, 76443, 96245, 73816, 69505, 53014, 37285, 81166, 82953, 111768, 60346, 77931, 51710, 83130, 74970, 72461, 79126, 57851, 86258, 45942, 90419, 64058, 66726, 58789, 103810, 82826, 102723, 90664, 120410, 60172]),
  (2670946, [87569, 31961, 121839, 53063, 80481, 99190, 49739, 59234, 77437, 51859, 59722, 61632, 73333, 46584, 91087, 51502, 91213, 65860, 51479, 100257, 61831, 66153, 65672, 42888, 35514, 67641, 103286, 54928, 105333, 70394, 70183, 49739, 85065, 36975, 58090, 75663, 103726, 38958, 41742, 32124]),
  (2846796, [63399, 49802, 89625, 103323, 56312, 70810, 85427, 63603, 78962, 54047, 43707, 61632, 81456, 74838, 64600, 68404, 81503, 55423, 59459, 100708, 86440, 20525, 81786, 98538, 53866, 108225, 45642, 70542, 69021, 65434, 42299, 115351, 53253, 93755, 25745, 104888, 47517, 65117, 96400, 95412]),
  (2443665, [61416, 50652, 55024, 69164, 94776, 46580, 62572, 90983, 72809, 63918, 67814, 96188, 66105, 45356, 88570, 53739, 33780, 26422, 77708, 43582, 67158, 52172, 56002, 47811, 56718, 44772, 54536, 112363, 69442, 58815, 39928, 105144, 40351, 64249, 72592, 26974, 51216, 39417, 91126, 25721]),
  (2717754, [107208, 43455, 61075, 47527, 71177, 71758, 64032, 71535, 118532, 59456, 107928, 91306, 55464, 109233, 78825, 84301, 32589, 59802, 52243, 63665, 57447, 61410, 53187, 71433, 88549, 73329, 63308, 32031, 53574, 43883, 105090, 56424, 92814, 96088, 44039, 76409, 29084, 71665, 39309, 57570]),
  (2826285, [67488, 83318, 55591, 81174, 63084, 105165, 40419, 79635, 51594, 73427, 107603, 81394, 49923, 89928, 24776, 28295, 116485, 62030, 55729, 51378, 81210, 84508, 55549, 17064, 62012, 60927, 56572, 87593, 98196, 44497, 89262, 103065, 67365, 41173, 84636, 90398, 55230, 78170, 85930, 114492])
]
private def row5 : MatrixRow := [
  (2821972, [76230, 84215, 76080, 63722, 67659, 74275, 78940, 75854, 86732, 63739, 51949, 70722, 76775, 79765, 58480, 65980, 58692, 74529, 71588, 53525, 71871, 54387, 63810, 56246, 57707, 66555, 68283, 77437, 71932, 85865, 72510, 58102, 68231, 76728, 63526, 66962, 83154, 79233, 76114, 93868]),
  (2926454, [59801, 56842, 45500, 96334, 63913, 73128, 99416, 68117, 95760, 38017, 74661, 61376, 57809, 38958, 49751, 80049, 83405, 31040, 103129, 74894, 105790, 109527, 44656, 88006, 120562, 69650, 94011, 113526, 42413, 84968, 72533, 27087, 99205, 76326, 79765, 78777, 75198, 60611, 68627, 63316]),
  (2547237, [62849, 45114, 39682, 74361, 49814, 80624, 36203, 51501, 57462, 84256, 42844, 54017, 81115, 65815, 52092, 47992, 34474, 95716, 76126, 55429, 103517, 108387, 101162, 70128, 49432, 123239, 61341, 46371, 70728, 81609, 47321, 46319, 50115, 70795, 74564, 38240, 51858, 27711, 60550, 76364]),
  (2936699, [90243, 85567, 119744, 83498, 90027, 22607, 22302, 80197, 73528, 63212, 53885, 61327, 43618, 104683, 77237, 65469, 96966, 107666, 99396, 67221, 50385, 106002, 68547, 62096, 96291, 76695, 88560, 67924, 50104, 63767, 55524, 81361, 69876, 103237, 56165, 67164, 64200, 81880, 65132, 53396]),
  (2978657, [76890, 72768, 59044, 83066, 72811, 77942, 77787, 106492, 60923, 78863, 98099, 77150, 88776, 111022, 92752, 80717, 80352, 70079, 28911, 74374, 100465, 68391, 119206, 88774, 74393, 45575, 88069, 59985, 32606, 80531, 50064, 76035, 39484, 33246, 80347, 65413, 107515, 76252, 55229, 68259]),
  (2788402, [72265, 78151, 30834, 62031, 74918, 46339, 102043, 32152, 28853, 62087, 58830, 69813, 60863, 109331, 76353, 47443, 54045, 67082, 100341, 105574, 61503, 67471, 55832, 81314, 56693, 65635, 73839, 41542, 93557, 47747, 96642, 57301, 71770, 71860, 94805, 72789, 104930, 71686, 116134, 46004]),
  (2821723, [59511, 88863, 57947, 78954, 69947, 53464, 59675, 86612, 77658, 87718, 107630, 105200, 41230, 56989, 40738, 33251, 118891, 70202, 66674, 58318, 69995, 78881, 55916, 45326, 79656, 79636, 66282, 78523, 131121, 40170, 71888, 86872, 58888, 22324, 64278, 71975, 51518, 76878, 64150, 107974]),
  (2807103, [72207, 44798, 96105, 104832, 67440, 63903, 75983, 47866, 83739, 70209, 58690, 52108, 88776, 60333, 66882, 114662, 92481, 55603, 70029, 85464, 72254, 32194, 77741, 105807, 46002, 80936, 37281, 69481, 77742, 24523, 37808, 97088, 68833, 78471, 27682, 97112, 65761, 55454, 87589, 95234]),
  (2442645, [65825, 46278, 59449, 72194, 73035, 47294, 39930, 84627, 52076, 35680, 61372, 104714, 76537, 58352, 97481, 82159, 32425, 42279, 66014, 46052, 39119, 49062, 53789, 48349, 63083, 51114, 33063, 118846, 71343, 82759, 46706, 80678, 36964, 54637, 79562, 64801, 62326, 45059, 87833, 29779]),
  (2734536, [56338, 50397, 82237, 110236, 74190, 80541, 106498, 39114, 95228, 93309, 54098, 29563, 60963, 69981, 88843, 108965, 84796, 71242, 73403, 81404, 91996, 46522, 45951, 71115, 38353, 83624, 32783, 62398, 58887, 39958, 22884, 106267, 70502, 53587, 28157, 86507, 53358, 74631, 82162, 73548])
]
private def row6 : MatrixRow := [
  (2733789, [67244, 87521, 65538, 65129, 53318, 59265, 53591, 58013, 74408, 56369, 61750, 78267, 79509, 50549, 68799, 83107, 65542, 77229, 70423, 57410, 54147, 54473, 61797, 87948, 57318, 72801, 78974, 70633, 72024, 75577, 71420, 64950, 71524, 56104, 70833, 80465, 69297, 72783, 77656, 80084]),
  (2713867, [116847, 39753, 123226, 51509, 100499, 60115, 62482, 82658, 68078, 59569, 44729, 80634, 56718, 47190, 86331, 32024, 98707, 76548, 53508, 84846, 88854, 62217, 78733, 59235, 35425, 59803, 105358, 57598, 56698, 55269, 99094, 43808, 99322, 37935, 57044, 91138, 60157, 25228, 51900, 63080]),
  (2614046, [48162, 54694, 45155, 84005, 49430, 92469, 45498, 47151, 44941, 93205, 46936, 62002, 59881, 74767, 57950, 79112, 29821, 119852, 58941, 42627, 101214, 112112, 105139, 72480, 63865, 113552, 56942, 58572, 86844, 57875, 56108, 25386, 68424, 76337, 65444, 46400, 62971, 4466, 59443, 83873]),
  (3043894, [87596, 120201, 122369, 85103, 61489, 41630, 35655, 91522, 72126, 72407, 71859, 72610, 43449, 103143, 55094, 82262, 87504, 83103, 109964, 79840, 48079, 114218, 60294, 72605, 84146, 66334, 87352, 49282, 66767, 91153, 48762, 95494, 84736, 122042, 50451, 54072, 76766, 62173, 77672, 52570]),
  (2977530, [84820, 82427, 45595, 99191, 66274, 99538, 48930, 90797, 76765, 75195, 96588, 67640, 108236, 90904, 83160, 80431, 79988, 85654, 65079, 92893, 101192, 68888, 109891, 89070, 64910, 30199, 80506, 44216, 22211, 79499, 58767, 81866, 43635, 36835, 87426, 49934, 80295, 101141, 71730, 55214]),
  (2406650, [68424, 44595, 69031, 40377, 25601, 25777, 84606, 96383, 48669, 41845, 81923, 24121, 52322, 51902, 42489, 79616, 37045, 80065, 59935, 84330, 54514, 33997, 75209, 41139, 83061, 59373, 38885, 51939, 54577, 57171, 71820, 86924, 109441, 59590, 79847, 40306, 86253, 89487, 21176, 72885]),
  (2831572, [51768, 88166, 83551, 80970, 49321, 91587, 48701, 72594, 51256, 88148, 123772, 77895, 86126, 73242, 49577, 22914, 97543, 77145, 71421, 44642, 82047, 75013, 50979, 15884, 85650, 55856, 55494, 80173, 116510, 31998, 64731, 80009, 75424, 36015, 65876, 88026, 56718, 94720, 83005, 107105]),
  (2779977, [53542, 50667, 73041, 109905, 66699, 68360, 91618, 65568, 87858, 82633, 40892, 33235, 63440, 85004, 71566, 77362, 90075, 41445, 74429, 100766, 86828, 14399, 79835, 86654, 29532, 103478, 33975, 71457, 74284, 58358, 40226, 111070, 60885, 84393, 35039, 100182, 33768, 69724, 100295, 77490]),
  (2614259, [88062, 53387, 70802, 61417, 93848, 55087, 52808, 86873, 53652, 65667, 87035, 103275, 95138, 60637, 103493, 82620, 27364, 24639, 61740, 44260, 58294, 54567, 51378, 40515, 73577, 48635, 36291, 128691, 67126, 97991, 33650, 93421, 58209, 66991, 80934, 37925, 46257, 38161, 87283, 42559])
]
private def row7 : MatrixRow := [
  (2753032, [72409, 71419, 55261, 72006, 63398, 73513, 70611, 68564, 67310, 62948, 68844, 73989, 75269, 82874, 69483, 64263, 89469, 73640, 65171, 51722, 62377, 48377, 57864, 61495, 45668, 76750, 68686, 73427, 67375, 82293, 70810, 53611, 81373, 90273, 61676, 60754, 75940, 80833, 70470, 70817]),
  (2905011, [63855, 52807, 37293, 101229, 76714, 67384, 100052, 57551, 85026, 45069, 61304, 98633, 47470, 29753, 41389, 86386, 84515, 41443, 65814, 78035, 104148, 113776, 64781, 76283, 108252, 53205, 75511, 89294, 47281, 111460, 65179, 47304, 97141, 80522, 67100, 92749, 68561, 75974, 81449, 63319]),
  (2747291, [38651, 74735, 80478, 49962, 79703, 90839, 89467, 67715, 52773, 125228, 53312, 88500, 59115, 51846, 69994, 78776, 94724, 37667, 85351, 29156, 32430, 80663, 77931, 79490, 74713, 89640, 59320, 61283, 46294, 71677, 113642, 79719, 15586, 72955, 67612, 85784, 70167, 74214, 36155, 60024]),
  (2729730, [66115, 92204, 94320, 80770, 64903, 71674, 103922, 30749, 56406, 117006, 65591, 69417, 60457, 50929, 73526, 62249, 92724, 42890, 63797, 54448, 4633, 69819, 98040, 95022, 78514, 72160, 54822, 78431, 67632, 68596, 118139, 53168, 20761, 65143, 71023, 58938, 53605, 74723, 42472, 69992]),
  (2844846, [83402, 77464, 38946, 42342, 88259, 48694, 100453, 37659, 46303, 63763, 44888, 80661, 94631, 108665, 70100, 51110, 49654, 64689, 101760, 109873, 63008, 78400, 67798, 54227, 61252, 61261, 48697, 46671, 76257, 38599, 84921, 68405, 65321, 60630, 111198, 90003, 112637, 78474, 113958, 59813]),
  (2809193, [70320, 57774, 129820, 40948, 76571, 102497, 51076, 84919, 86403, 61523, 40603, 73939, 62660, 53090, 84475, 42856, 87716, 87390, 47132, 97268, 68441, 79575, 71988, 72023, 39670, 55810, 79072, 87482, 94668, 76316, 98665, 45619, 101924, 34233, 60692, 79461, 93259, 36947, 57632, 36736]),
  (2566218, [64551, 77120, 39684, 91856, 42707, 91389, 48578, 53087, 53476, 83782, 47136, 50631, 80498, 55689, 55787, 73956, 33410, 81002, 59687, 46748, 91516, 128017, 80420, 61816, 31510, 91278, 72459, 49218, 85632, 55140, 53858, 54371, 55384, 89589, 83337, 39555, 40781, 20211, 66594, 84758]),
  (2734051, [72876, 57193, 49342, 31887, 102922, 100963, 64526, 66537, 112348, 31520, 129014, 71519, 71700, 75128, 72097, 88230, 14094, 82428, 38135, 79678, 39549, 71134, 34968, 93760, 87591, 83895, 72161, 30730, 70766, 45123, 85825, 50835, 78753, 93339, 61518, 86578, 34120, 73120, 46063, 82086])
]
private def row8 : MatrixRow := [
  (2785728, [75837, 74516, 68428, 53212, 60073, 76579, 80617, 79136, 78255, 80042, 59221, 69839, 79196, 68925, 69104, 62657, 77038, 69578, 71826, 54721, 88765, 59207, 59470, 61352, 59315, 70809, 69224, 75117, 80052, 73564, 60692, 59341, 68168, 89747, 52050, 52849, 70623, 90730, 67708, 68145]),
  (2931982, [78144, 60252, 70793, 123813, 69763, 53380, 91105, 56072, 81185, 31016, 65173, 83890, 72351, 28327, 51434, 89706, 79770, 32222, 51932, 70557, 93465, 107247, 73888, 87995, 114915, 71070, 43768, 77663, 65315, 98362, 83040, 40020, 96961, 75362, 81720, 66146, 78229, 105691, 63834, 66406]),
  (2627572, [54748, 71130, 89055, 56482, 81762, 100580, 90950, 6646, 56478, 122488, 58740, 78152, 69663, 58756, 48176, 69851, 94085, 61563, 73119, 44033, 4799, 57483, 81833, 64309, 76219, 65611, 77034, 69980, 25786, 82956, 69154, 53524, 27939, 71684, 85919, 79550, 54650, 80945, 50381, 61359]),
  (2945407, [70039, 77297, 35835, 67662, 71092, 63911, 74099, 105602, 72850, 80087, 104722, 64553, 95428, 82920, 101529, 94271, 103699, 64854, 74413, 55435, 87070, 62275, 130159, 107134, 57647, 44738, 102088, 38418, 40525, 74837, 70955, 71072, 75657, 28685, 55158, 61926, 82241, 60897, 76026, 57601]),
  (2898344, [103254, 76046, 47027, 63576, 72830, 46720, 92955, 60901, 11206, 82361, 57748, 54301, 76526, 88131, 70995, 67564, 53023, 54355, 81164, 94014, 79321, 72110, 54451, 77165, 47569, 56339, 76096, 54373, 92592, 42391, 110725, 77573, 65429, 96619, 114773, 96958, 90399, 79539, 115650, 43575]),
  (2713088, [84144, 62679, 123435, 56843, 71570, 94611, 56885, 58031, 99945, 31283, 50144, 64495, 68948, 39338, 88372, 46476, 96979, 67002, 67937, 99168, 92595, 54076, 37871, 55194, 48134, 70926, 93883, 42214, 80821, 76541, 95133, 67890, 70886, 39421, 92950, 63326, 92642, 23036, 38792, 48472]),
  (2519734, [52344, 44034, 34221, 86150, 71326, 46841, 29444, 102013, 75236, 61634, 52602, 96789, 83392, 30144, 91066, 61210, 22765, 61732, 71845, 54842, 46296, 42481, 54555, 56818, 72951, 43521, 55893, 131007, 79433, 73819, 68688, 99265, 30602, 61923, 67767, 53622, 75595, 50039, 88059, 37770])
]
private def row9 : MatrixRow := [
  (2778613, [71776, 84983, 66339, 64631, 78151, 67289, 80882, 68955, 76635, 69608, 67089, 76323, 82401, 69359, 67470, 75466, 72701, 70749, 73761, 64099, 74492, 39185, 51874, 57808, 64848, 58797, 71126, 73131, 75264, 82914, 66169, 49660, 62653, 84363, 64951, 58673, 75267, 64315, 64068, 90388]),
  (2786570, [85040, 58619, 40918, 110638, 87206, 52324, 100136, 64282, 89255, 41565, 76588, 60182, 57059, 35981, 45903, 58764, 76248, 20281, 72049, 59130, 89405, 103806, 74118, 53341, 106153, 90303, 76356, 74796, 39970, 89723, 77477, 29002, 104122, 68898, 42595, 72224, 75416, 90984, 80216, 55497]),
  (2927864, [112381, 102574, 119525, 75381, 104578, 30495, 40502, 74807, 53285, 51945, 49656, 58861, 31649, 87772, 83660, 85247, 87708, 90799, 86212, 43872, 43730, 97603, 70252, 72910, 78846, 52378, 99593, 79667, 75084, 51264, 30976, 94655, 80483, 111381, 67759, 74662, 64136, 87054, 55915, 68607]),
  (2949422, [68528, 104752, 54060, 91053, 72692, 102107, 85518, 82448, 66674, 74876, 96345, 62821, 82740, 107079, 105766, 106911, 67158, 69245, 59162, 68249, 104673, 75357, 109167, 86150, 44317, 34179, 90416, 59048, 29973, 68306, 52434, 77254, 57114, 12556, 75072, 50690, 83832, 92586, 58825, 59289]),
  (2863467, [81175, 74603, 23379, 46878, 68070, 41824, 103534, 36032, 41829, 76071, 65288, 63110, 77269, 87455, 76240, 55334, 51522, 81425, 111258, 86762, 82749, 79224, 42794, 75423, 74907, 68368, 74385, 52225, 76100, 33192, 97186, 76444, 62751, 73005, 105161, 95706, 109738, 66290, 118844, 49917]),
  (2800439, [49296, 25653, 102127, 98764, 78696, 74013, 76455, 57784, 79019, 85178, 55242, 28326, 80808, 96673, 49836, 98686, 92565, 69834, 63231, 95719, 85243, 11346, 66963, 104461, 48333, 112675, 38509, 82987, 71368, 38123, 42224, 73561, 77221, 65320, 36856, 108788, 50118, 60219, 101063, 67156])
]
private def row10 : MatrixRow := [
  (2836429, [78401, 75563, 66945, 67100, 66064, 62751, 76602, 67461, 83916, 62321, 64245, 91716, 70534, 57093, 72143, 82441, 62919, 95752, 77280, 57425, 66685, 50602, 68951, 67124, 53559, 61169, 74146, 81120, 71817, 75691, 79837, 64605, 75821, 73063, 55240, 67002, 76527, 78873, 73569, 82356]),
  (2597820, [73740, 90622, 46280, 94346, 29100, 85717, 55615, 69679, 55010, 90431, 45828, 40670, 64576, 65045, 64809, 82133, 30302, 103736, 64269, 49075, 101719, 99481, 73054, 49517, 46639, 108587, 70827, 82392, 71531, 42313, 54770, 32435, 45107, 82539, 81940, 58155, 54750, 3358, 53868, 83855]),
  (3064629, [62938, 102823, 138444, 66629, 91567, 26854, 39739, 85665, 79472, 77872, 54104, 65390, 65497, 108614, 82604, 79787, 79585, 96671, 107220, 70972, 68367, 104972, 56394, 52298, 113292, 79603, 84051, 67829, 53697, 85973, 48517, 95172, 72506, 102956, 61547, 63519, 71287, 74496, 67659, 58047]),
  (2966262, [57672, 75082, 56622, 70817, 51274, 81229, 89663, 108149, 88050, 75628, 95496, 53609, 94113, 98800, 100303, 89673, 101369, 89606, 38447, 57198, 92234, 87146, 113629, 96118, 75828, 33288, 74530, 52686, 45245, 81589, 57210, 76447, 41320, 20835, 73650, 53061, 79576, 88276, 91908, 58886]),
  (2904239, [54343, 88236, 73147, 86184, 40364, 87369, 64234, 76117, 60929, 75583, 122798, 97453, 62629, 69522, 64322, 0, 104559, 65494, 84831, 52752, 103869, 76924, 46654, 38336, 65211, 65099, 64070, 81788, 118970, 59313, 61584, 86768, 86802, 53227, 80548, 93616, 40027, 79141, 64532, 106894])
]
private def row11 : MatrixRow := [
  (2763055, [67788, 64679, 71306, 60920, 65595, 73511, 69827, 67307, 90184, 80689, 56196, 58048, 68299, 73628, 67805, 67666, 75883, 72036, 81518, 54565, 69130, 63781, 61840, 82917, 51446, 70057, 54789, 76635, 78332, 83776, 64771, 49672, 72258, 66891, 76708, 55053, 64438, 94854, 72119, 66138]),
  (2909001, [63471, 47136, 55416, 116963, 77597, 54465, 110415, 54100, 79698, 46596, 92101, 62923, 74010, 28693, 51829, 84401, 80337, 55708, 56064, 74274, 80970, 125220, 53429, 69325, 103340, 62996, 74978, 94790, 45421, 100857, 68563, 31436, 107720, 81393, 58945, 83128, 70694, 74949, 87050, 67600]),
  (2702864, [48170, 81990, 95557, 67752, 70326, 103199, 99123, 43374, 52447, 118016, 41307, 93105, 71486, 40425, 58285, 62438, 81790, 60310, 79065, 46753, 7905, 58228, 90008, 48784, 82738, 67612, 90445, 59186, 30175, 79506, 106496, 74994, 30554, 77129, 56212, 87081, 61295, 82442, 41432, 55724]),
  (2854304, [51997, 79690, 29818, 52319, 73330, 46520, 106910, 42172, 27556, 76250, 33537, 72565, 108967, 98148, 86972, 49026, 57201, 48394, 80423, 113800, 87748, 79605, 52581, 75543, 72894, 53966, 76820, 45178, 91824, 49223, 97067, 77483, 63845, 96613, 111547, 61458, 76000, 85318, 97643, 66353])
]
private def row12 : MatrixRow := [
  (2726942, [66772, 62280, 58804, 47820, 61465, 77781, 69633, 69734, 76219, 66558, 50916, 64855, 58423, 74685, 78830, 75058, 73571, 67779, 68729, 49796, 67958, 59069, 66788, 57663, 59938, 65230, 68976, 63169, 71650, 90786, 59439, 59647, 74566, 78260, 62896, 69936, 70916, 86431, 89659, 84257]),
  (2813846, [56534, 59966, 46395, 100135, 83556, 34939, 85464, 55525, 67122, 52394, 80779, 73360, 57570, 32835, 45948, 70348, 90658, 16406, 39127, 55348, 108134, 97515, 58262, 93614, 95733, 82201, 79359, 88659, 52124, 107416, 81123, 40364, 107924, 73417, 68002, 91057, 84348, 93796, 55210, 51179]),
  (2981349, [89147, 68607, 49118, 100747, 77906, 81155, 61280, 88021, 82382, 78216, 99252, 66522, 78806, 93932, 91098, 68600, 89471, 98017, 44317, 75843, 98448, 34975, 126710, 83824, 92095, 48311, 98140, 47255, 37387, 92030, 58416, 62501, 29273, 33517, 93356, 54047, 97519, 81618, 78574, 50916])
]
private def row13 : MatrixRow := [
  (2802852, [74044, 82373, 66641, 54261, 76326, 74515, 70483, 56319, 79907, 63809, 73434, 69091, 64223, 73373, 58630, 72477, 76437, 84163, 55291, 67653, 67253, 55258, 81589, 54832, 56817, 69722, 62384, 88942, 77437, 74575, 67593, 52379, 70418, 88351, 66435, 59648, 87303, 75791, 77425, 75250]),
  (2884365, [62651, 110207, 110046, 65607, 114189, 33601, 41508, 97886, 53173, 41686, 34210, 39686, 61832, 87037, 87398, 63987, 78205, 106250, 100543, 57410, 65451, 96266, 71072, 85316, 106724, 68266, 86182, 84720, 75744, 52629, 44739, 83255, 57184, 94418, 37027, 76287, 67524, 75397, 42301, 66751])
]
private def row14 : MatrixRow := [
  (2777130, [72846, 68909, 75953, 55591, 55457, 58437, 63945, 55571, 99822, 80160, 54576, 80084, 58921, 78988, 59247, 69110, 60859, 62625, 63154, 69183, 67737, 78587, 90990, 68909, 74592, 58682, 66346, 74701, 79400, 72531, 65516, 64288, 78690, 68736, 61646, 63251, 66397, 83154, 76654, 72885])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private def certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private def cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private def packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 69036 (40 * (69036 * 69036))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 69036 (40 * (69036 * 69036)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private def packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 69036 (40 * (69036 * 69036))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 69036 (40 * (69036 * 69036)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private def packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 69036 (40 * (69036 * 69036))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 69036 (40 * (69036 * 69036)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x013bfce : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x013bfce : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 : ℝ)
    (hX : ∀ k, 0 ≤ X k) (hV : V = V2 + V3 + V4 + V5 + V6 + V7 + V8 + V9 + V10 + V11)
    (h2 : V2 ≤ 20000 * (2 * A 2 ^ 2 + X 2) + 5000 * B 2)
    (h3 : V3 ≤ 20000 * (2 * A 3 ^ 2 + X 3) + 5000 * B 3)
    (h4 : V4 ≤ 20000 * (2 * A 4 ^ 2 + X 4) + 5000 * B 4)
    (h5 : V5 ≤ 20000 * (2 * A 5 ^ 2 + X 5) + 5000 * B 5)
    (h6 : V6 ≤ 20000 * (2 * A 6 ^ 2 + X 6) + 5000 * B 6)
    (h7 : V7 ≤ 20000 * (2 * A 7 ^ 2 + X 7) + 5000 * B 7)
    (h8 : V8 ≤ 20000 * (2 * A 8 ^ 2 + X 8) + 5000 * B 8)
    (h9 : V9 ≤ 20000 * (2 * A 9 ^ 2 + X 9) + 5000 * B 9)
    (h10 : V10 ≤ 20000 * (2 * A 10 ^ 2 + X 10) + 5000 * B 10)
    (h11 : V11 ≤ 20000 * (2 * A 11 ^ 2 + X 11) + 5000 * B 11) :
    ∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * B k + (getDNat wK k : ℝ) * A k ^ 2) + V ≤
      ∑ k ∈ Finset.range 12, 20000 * (B k + 2 * A k ^ 2 + X k) := by
  have b0 : getDNat bK 0 = 20000 := by decide
  have c0 : getDNat wK 0 = 40000 := by decide
  have b1 : getDNat bK 1 = 20000 := by decide
  have c1 : getDNat wK 1 = 40000 := by decide
  have b2 : getDNat bK 2 = 15000 := by decide
  have c2 : getDNat wK 2 = 0 := by decide
  have b3 : getDNat bK 3 = 15000 := by decide
  have c3 : getDNat wK 3 = 0 := by decide
  have b4 : getDNat bK 4 = 15000 := by decide
  have c4 : getDNat wK 4 = 0 := by decide
  have b5 : getDNat bK 5 = 15000 := by decide
  have c5 : getDNat wK 5 = 0 := by decide
  have b6 : getDNat bK 6 = 15000 := by decide
  have c6 : getDNat wK 6 = 0 := by decide
  have b7 : getDNat bK 7 = 15000 := by decide
  have c7 : getDNat wK 7 = 0 := by decide
  have b8 : getDNat bK 8 = 15000 := by decide
  have c8 : getDNat wK 8 = 0 := by decide
  have b9 : getDNat bK 9 = 15000 := by decide
  have c9 : getDNat wK 9 = 0 := by decide
  have b10 : getDNat bK 10 = 15000 := by decide
  have c10 : getDNat wK 10 = 0 := by decide
  have b11 : getDNat bK 11 = 15000 := by decide
  have c11 : getDNat wK 11 = 0 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, b0, c0, b1, c1, b2, c2, b3, c3, b4, c4, b5, c5, b6, c6, b7, c7, b8, c8, b9, c9, b10, c10, b11, c11]
  push_cast
  linarith [hX 0, hX 1]

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013bfce : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x013bfce : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x013bfce : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x013bfce : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 69036 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with ((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he
    · exact shiftHits_mem points E2 I2 5 w2 index2 e he
    · exact shiftHits_mem points E3 I3 6 w3 index3 e he
    · exact shiftHits_mem points E4 I4 7 w4 index4 e he
    · exact shiftHits_mem points E5 I5 8 w5 index5 e he
    · exact shiftHits_mem points E6 I6 9 w6 index6 e he
    · exact shiftHits_mem points E7 I7 10 w7 index7 e he
    · exact shiftHits_mem points E8 I8 11 w8 index8 e he
    · exact shiftHits_mem points E9 I9 12 w9 index9 e he
    · exact shiftHits_mem points E10 I10 13 w10 index10 e he
    · exact shiftHits_mem points E11 I11 14 w11 index11 e he
  have s2 := shiftHits_le points E2 I2 5 A2 B2 w2 _ hvalid (by decide) index2 lengths2 dominant2 ψ hsupport
  have s3 := shiftHits_le points E3 I3 6 A3 B3 w3 _ hvalid (by decide) index3 lengths3 dominant3 ψ hsupport
  have s4 := shiftHits_le points E4 I4 7 A4 B4 w4 _ hvalid (by decide) index4 lengths4 dominant4 ψ hsupport
  have s5 := shiftHits_le points E5 I5 8 A5 B5 w5 _ hvalid (by decide) index5 lengths5 dominant5 ψ hsupport
  have s6 := shiftHits_le points E6 I6 9 A6 B6 w6 _ hvalid (by decide) index6 lengths6 dominant6 ψ hsupport
  have s7 := shiftHits_le points E7 I7 10 A7 B7 w7 _ hvalid (by decide) index7 lengths7 dominant7 ψ hsupport
  have s8 := shiftHits_le points E8 I8 11 A8 B8 w8 _ hvalid (by decide) index8 lengths8 dominant8 ψ hsupport
  have s9 := shiftHits_le points E9 I9 12 A9 B9 w9 _ hvalid (by decide) index9 lengths9 dominant9 ψ hsupport
  have s10 := shiftHits_le points E10 I10 13 A10 B10 w10 _ hvalid (by decide) index10 lengths10 dominant10 ψ hsupport
  have s11 := shiftHits_le points E11 I11 14 A11 B11 w11 _ hvalid (by decide) index11 lengths11 dominant11 ψ hsupport
  refine combine (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _ _ _ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask13BFCE

namespace Mask13EEF6

private def points : List Nat := [1, 2, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [1, 2, 4, 5, 6, 9, 10, 11, 15]
private def I2 : List (Nat × Nat) := [(0, 4), (1, 5), (2, 6), (3, 7), (4, 8), (6, 10), (7, 11), (8, 12), (11, 14)]
private def A2 : List (List Int) := [
  [], [2094, 1964], [-199, 7], [8350, 1179],
  [168, 286], [-886, 37, -549], [251, 67], [6195, 6198, -588],
  [2975, 12412, -9780], [], [], [4470, 7565],
  [-119, -170], [-32, 2747], [12515, 1696], [12098, 10767, 933],
  [-917, 518], [121, -878], [], [],
  [-75, -54], [], [-326, 359, -337], [-4, 1021],
  [1842, -1286], [-696, 747, -1712], [-266, -2412], [],
  [], [], [-769, 504, -973], [-334, -98],
  [1711, -1244], [780, -1949], [3180, 13066, -10173], [-3359, 239],
  [], [], [], [],
  [4460, 4009, 384], [-246, 23, 46], [2277, 8382, -7007], [254, -1120],
  [249, -833], [], [], [],
  [], [], [-78, -189], [-345, -3285],
  [1868, -4742], [], [], [],
  [], [], [], [],
  [-509, 908], [824, -2518], [-1135, 38], [],
  [], [], [], [],
  [], [], [], [3920, 6692],
  [], [], [], [],
  [], [], [], [],
  [658, 118, 356]]
private def B2 : List (List Int) := [
  [], [], [-18228, -8580, 18951], [],
  [], [], [], [],
  [-26754, -13430, 1600], [10975, -18457, -19490, -5444], [], [],
  [], [], [], [],
  [], [18240, -17928], [], [-19096, -8973, 19797],
  [], [], [], [],
  [], [], [-5397, -19293, 20405, -10635], [21047, 18148, -4137, -15412],
  [-772, -23410], [-19726, -18848, -2291], [], [],
  [11953, -20214, -21193, -5755], [], [], [],
  [17937, -15520, 8468, 2198, 9623], [18047, 15008, -3066, -13046], [-76, -22167, -15940], [8768, -15545, -16588, -5084],
  [], [-18225, -8947, 19649], [], [],
  [], [-737, -23249], [-90, -23334, -16476], [19826, -19331, 8292, 533, 9471],
  [], [], [], [],
  [], [], [-3938, -15625, 17276, -8881], [],
  [-24727, -12372, 1510], [18982, -17098, 7816, 969, 9720], [17726, 14729, -2232, -11859], [-19262, -18350, -2265],
  [], [], [], [5828, -17897],
  [-5232, -17997, 18825, -9795], [18622, -18319], [-21031, -20005, -2406], [18363, -15686, 8862, 2332, 9845],
  [-90, -22946, -16059], [9424, -15869, -16628, -4489], [], [],
  [], [], [], [5259, -15777],
  [-5168, -16751, 17318, -9013], [-23820, -11997, 1486], [18318, -16956, 8668, 1955, 9341], [20386, 17933, -4844, -15658],
  []]
private def w2 : List Nat := [45000, 76056, 81746, 65095, 83407, 92891, 88146, 98428, 62135, 0, 45000, 74283, 92566, 83095, 71226, 106840, 79864, 87254, 0, 0, 44998, 82519, 82708, 73671, 81408, 85683, 73163, 0, 0, 0, 44910, 89016, 68088, 79320, 63368, 105603, 0, 0, 0, 0, 43193, 80082, 79932, 81725, 85538, 0, 0, 0, 0, 0, 44997, 83809, 79479, 84323, 0, 0, 0, 0, 0, 0, 44945, 87784, 80471, 0, 0, 0, 0, 0, 0, 0, 45000, 66700, 0, 0, 0, 0, 0, 0, 0, 0, 44970]
private def index2 : shiftIndexOk points E2 I2 5 = true := by decide
private def lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 5 = true := by decide
private def fast2 : SevenPointCertificate.groupRows E2
    (SevenPointCertificate.resZ E2 A2 B2 w2) = true := by decide +kernel
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true :=
  SevenPointCertificate.shiftRow_of_fast E2 A2 B2 w2 _ lengths2
    (SevenPointCertificate.fast_of_group _ _ fast2)

/-! Shift 6. -/
private def E3 : List Nat := [1, 4, 5, 7, 9, 10, 11, 14, 20]
private def I3 : List (Nat × Nat) := [(0, 5), (2, 3), (3, 8), (5, 9), (6, 7), (7, 12), (8, 13), (10, 11), (14, 0)]
private def A3 : List (List Int) := [
  [859, -237], [-1207, 223], [-4323, 8450, 5254], [2066, 1469],
  [1298, 1135], [-55, 44], [-703, 879], [3105, -5368, 15058],
  [-622, 65], [], [], [-612, -416],
  [-3776, 7407, 4577], [2415, 1702], [698, -649, 24], [1287, -2291, 6224],
  [-1737, 1411], [-3959, 1058], [], [],
  [1470, -1369, 6091], [9, 61], [-1498, 1587, -18], [1380, 879, 1705],
  [357, 1214], [1575, 1197], [983, -179], [],
  [], [], [-311, 525, 117], [625, -1192],
  [], [-85, -157], [317, 1110], [-104, 592],
  [], [], [], [],
  [-367, 264], [411, 241], [1887, 534, 1726], [-1393, -2762],
  [], [], [], [],
  [], [], [-513, 434], [-870, 26],
  [-6696, 1803], [1549, 1372], [], [],
  [], [], [], [],
  [], [-1798, 1652], [-4618, 9188, 5638], [],
  [], [], [], [],
  [], [], [], [1487, 1130],
  [], [], [], [],
  [], [], [], [],
  [490, 145, 450]]
private def B3 : List (List Int) := [
  [], [-6492, 12062, 7990, -21517], [], [],
  [], [], [], [],
  [4882, -21132, 13655, 8794, 7056], [], [], [],
  [], [], [], [],
  [], [-6078, -7136, 2944, -30834], [-4037, -4990, 1861, -24946], [4685, -20612, 13536, 8704, 6603],
  [], [], [-4578, 15509, -22738], [],
  [], [], [-721, -10677, 23600, -3977], [4977, -21613, 13959, 8849, 7197],
  [-17680, 8198, 22393], [-6742, 12072, 8188, -21376], [], [],
  [], [], [], [-19675, -8478],
  [-15852, 7671, 20133], [3646, -23072, 15827], [], [-7007, 13690, 8492, -24170],
  [], [], [], [],
  [-7433, 25876, 4549], [-7411, 25511, 4494], [26373, -5621], [3427, -22156, 14963],
  [-16008, 7914, 20214], [5279, -23229, 15137, 9561, 7562], [], [],
  [-4894, 16659, -24409], [], [-1177, -10589, 24142, -3688], [-20289, -8765],
  [4689, -20987, 13442, 8504, 7048], [-5833, -6833, 2837, -29923], [-10904, -25394], [-4305, 14847, -21711],
  [], [-6806, 12882, 8107, -22602], [], [],
  [-1561, -10846, 25238, -3620], [-5624, -6243, 2418, -25575], [-10876, -25269], [3634, -23239, 15769],
  [], [], [], [],
  [], [], [], [],
  [], [-1617, -11980, 27631, -4338], [-7609, 27825, 4765], [26336, -5605],
  []]
private def w3 : List Nat := [44960, 84201, 80766, 78835, 84077, 83703, 84437, 106738, 80780, 0, 45000, 82502, 71433, 79757, 83597, 93293, 81242, 66796, 0, 0, 42942, 84240, 80836, 83393, 81663, 83277, 85585, 0, 0, 0, 44980, 75268, 83625, 70790, 82092, 97032, 0, 0, 0, 0, 44989, 72729, 81469, 79425, 82724, 0, 0, 0, 0, 0, 44976, 84444, 72731, 73364, 0, 0, 0, 0, 0, 0, 45000, 80259, 70381, 0, 0, 0, 0, 0, 0, 0, 45000, 83575, 0, 0, 0, 0, 0, 0, 0, 0, 44975]
private def index3 : shiftIndexOk points E3 I3 6 = true := by decide
private def lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 5 = true := by decide
private def fast3 : SevenPointCertificate.groupRows E3
    (SevenPointCertificate.resZ E3 A3 B3 w3) = true := by decide +kernel
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true :=
  SevenPointCertificate.shiftRow_of_fast E3 A3 B3 w3 _ lengths3
    (SevenPointCertificate.fast_of_group _ _ fast3)

/-! Shift 7. -/
private def E4 : List Nat := [2, 4, 6, 7, 9, 10, 13, 14, 20]
private def I4 : List (Nat × Nat) := [(1, 6), (2, 4), (4, 9), (5, 10), (6, 8), (7, 13), (9, 11), (10, 12), (14, 1)]
private def A4 : List (List Int) := [
  [1344, 40], [56, 752], [7414, 4065, 4201], [-578, -889],
  [-928, -672], [951, -10744, -7668], [-608, 1595], [-507, -938],
  [-697, 244], [], [], [1195, -1808],
  [-1787, -1337], [10833, 6157, 6285], [-2027, 1197], [283, -5664, -4174],
  [1311, -623, -209], [13003, 3619], [], [],
  [452, -3949, -3075], [-824, 29, 109], [-375, 1307], [-2237, 2945],
  [-181, -178], [-262, 662, 1552], [39, 402], [],
  [], [], [-906, 381], [-265, -568],
  [-180, 6608], [-580, 1038, 3178], [-1771, 2312], [],
  [], [], [], [],
  [-361, 180, 59], [-640, -597], [-226, 5032], [],
  [50, 304], [], [], [],
  [], [], [], [1130, 5],
  [18978, 5253], [878, -1204], [], [],
  [], [], [], [],
  [], [205, -79], [10335, 5559, 5851], [],
  [], [], [], [],
  [], [], [-91, -28], [-598, -908],
  [], [], [], [],
  [], [], [], [],
  [-11, 111, 207]]
private def B4 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [2022, -3239, 15050, -15109, 18562], [-7491, -12155, 20971, 9051], [], [],
  [], [], [], [],
  [], [-17034, 12852, -10732, -19771], [-14319, 10062, -9635, -17420], [1813, -2688, 14090, -14513, 18043],
  [], [], [-7661, -12507, 20046, 8100], [],
  [], [], [8236, 10868, -8575, -20583], [5254, 22864, -13414],
  [-9691, -26392, 2630], [-17709, -12156, 17288], [], [],
  [], [], [], [14950, -22561, 1918],
  [2654, -3244, 14703, -14911, 18180], [5548, 24205, -14136], [], [-8938, -13745, 23639, 10547],
  [], [], [], [],
  [7260, 20370], [], [8998, 12172, -8516, -22299], [-14943, 11238, -9705, -17968],
  [-9909, -26287, 3008], [-22111, 14583], [], [-8307, -13223, 22173, 9479],
  [-18953, -13044, 18068], [], [8336, 11491, -7527, -20366], [7259, 20274],
  [1861, -2658, 14523, -14836, 18524], [-21617, 14305], [-16722, 12667, -10590, -19728], [],
  [], [], [], [14965, -22818, 1878],
  [-20508, 6405], [-9686, -25768, 3102], [2333, -4151, 16146, -15952, 19100], [5444, 23692, -13930],
  [], [-17982, -12327, 16521], [], [],
  [], [], [], [],
  [], [-20810, 6550], [15862, -24753, 1890], [9773, 13435, -8863, -24152],
  []]
private def w4 : List Nat := [44908, 83691, 80412, 83428, 80603, 111242, 86205, 82534, 79276, 0, 45000, 82503, 79880, 69434, 79778, 94332, 96811, 62820, 0, 0, 43735, 81951, 85778, 80984, 80761, 81481, 85833, 0, 0, 0, 44951, 73036, 77902, 85827, 74443, 83191, 0, 0, 0, 0, 44990, 84882, 71660, 80750, 96612, 0, 0, 0, 0, 0, 45000, 78668, 57820, 96090, 0, 0, 0, 0, 0, 0, 45000, 82584, 68005, 0, 0, 0, 0, 0, 0, 0, 44999, 73046, 0, 0, 0, 0, 0, 0, 0, 0, 44995]
private def index4 : shiftIndexOk points E4 I4 7 = true := by decide
private def lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 5 = true := by decide
private def fast4 : SevenPointCertificate.groupRows E4
    (SevenPointCertificate.resZ E4 A4 B4 w4) = true := by decide +kernel
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true :=
  SevenPointCertificate.shiftRow_of_fast E4 A4 B4 w4 _ lengths4
    (SevenPointCertificate.fast_of_group _ _ fast4)

/-! Shift 8. -/
private def E5 : List Nat := [1, 2, 4, 5, 6, 7, 13, 14, 17]
private def I5 : List (Nat × Nat) := [(0, 6), (1, 3), (2, 5), (3, 9), (4, 10), (5, 7), (9, 12), (10, 13), (13, 14)]
private def A5 : List (List Int) := [
  [], [189, 344], [1674, -7640], [54, -2479],
  [397, -39], [-1262, -1568], [-922, 999], [13138, -5570, -13902],
  [-834, 1118], [], [], [415, 76],
  [330, 18], [-1589, -2081], [-1816, 310, 276], [7631, -2908, -7763],
  [548, -1188], [5948, -7961, 12807], [], [],
  [154, 71], [-1759, 269, 331], [], [12, -1613],
  [1191, -981, -577], [-1305, -850], [-70, 638], [],
  [], [], [3548, -1643, -3639], [237, -677],
  [451, -795, -95], [-272, 371], [4613, -6428, 10066], [934, 423],
  [], [], [], [],
  [419, -617, -126], [-838, -597], [5644, -7582, 12166], [1735, -148],
  [1095, 6595], [], [], [],
  [], [], [-175, 377], [2192, -183],
  [-28, 261], [], [], [],
  [], [], [], [],
  [], [756, 318], [1362, -6248], [],
  [], [], [], [],
  [], [], [270, 4000], [1295, 214],
  [], [], [], [],
  [], [], [], [],
  [-894, 143, 158]]
private def B5 : List (List Int) := [
  [], [], [-17091, 18595, 14147], [],
  [], [], [], [],
  [26706, -1375], [-17163, -17351, -129, -11472], [], [],
  [], [], [], [],
  [], [-14774, -177, -24940], [], [-16729, 17747, 13007],
  [], [], [], [],
  [], [], [-25690, 12120, -5723, 12287], [877, 7827, -15038, 21805],
  [-5843, 11776, -12950, -2678, -19261], [-9956, 24361, -6778], [], [],
  [], [], [], [],
  [6330, 26076], [972, 8934, -18437, 26866], [-21774, 16525, 4526], [-15936, -16029, 498, -9978],
  [], [], [], [],
  [], [-10622, 25828, -7388], [6345, 26140], [-6995, 13495, -15005, -2949, -21819],
  [-16808, 17988, 13374], [-20602, -20709, -248, -13946], [], [],
  [], [], [-21879, 10294, -4743, 10500], [6221, 13593],
  [26402, -1356], [-5878, 12582, -13429, -3385, -19438], [-22143, 17719, 5273], [-10117, 24805, -6949],
  [], [], [], [],
  [-20973, 9837, -4692, 10036], [-13888, -476, -23496], [947, 6171, -13935, 19948], [-5838, 12494, -13677, -3130, -19906],
  [-20802, 16117, 4619], [-16283, -16363, -6, -10848], [], [],
  [], [], [], [-20882, 9376, -4826, 9818],
  [6248, 13663], [-14062, -225, -23677], [948, 8621, -18151, 26542], [-6498, 12016, -13472, -2397, -19768],
  []]
private def w5 : List Nat := [45000, 83629, 75038, 81509, 83990, 78072, 84037, 100153, 84146, 0, 45000, 81790, 84060, 62533, 83647, 102476, 86944, 64845, 0, 0, 44997, 82909, 81616, 72820, 84917, 82620, 70448, 0, 0, 0, 43572, 89438, 80708, 81863, 80247, 87764, 0, 0, 0, 0, 44969, 67553, 66526, 80683, 106479, 0, 0, 0, 0, 0, 44991, 81461, 84304, 82080, 0, 0, 0, 0, 0, 0, 45000, 87437, 62495, 0, 0, 0, 0, 0, 0, 0, 44196, 81682, 0, 0, 0, 0, 0, 0, 0, 0, 44956]
private def index5 : shiftIndexOk points E5 I5 8 = true := by decide
private def lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 5 = true := by decide
private def fast5 : SevenPointCertificate.groupRows E5
    (SevenPointCertificate.resZ E5 A5 B5 w5) = true := by decide +kernel
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true :=
  SevenPointCertificate.shiftRow_of_fast E5 A5 B5 w5 _ lengths5
    (SevenPointCertificate.fast_of_group _ _ fast5)

/-! Shift 9. -/
private def E6 : List Nat := [1, 2, 5, 6, 7, 9, 11, 13, 16, 20]
private def I6 : List (Nat × Nat) := [(0, 3), (1, 4), (3, 10), (4, 7), (5, 8), (6, 9), (8, 11), (9, 13), (12, 14), (14, 2)]
private def A6 : List (List Int) := [
  [-1970, -2263, 714], [], [-4208, -2171, 272], [253, 33, -562],
  [-4813, -6112, -451], [], [-3792, -20, -64], [1933, -331, -1757],
  [-4842, -3252, -1910], [284, 129, 145], [], [20, 553, -1525],
  [498, 40, -1136], [-3368, -4241, -281], [], [-7786, -3877, -5],
  [127, 750, 760], [-2235, 2196, -538], [-7902, -6678, -391], [-54, -277, 219],
  [], [], [-590, 811, 129], [595, 2151, -3072],
  [-271, -338, 148], [-287, 28, 298], [], [-5142, -4136, -186],
  [1021, 400, 296], [], [], [],
  [], [1429, -206, 85], [69, 398, 367], [-1156, 1239, -169],
  [-5707, -3933, -2275], [], [305, 822, -564], [],
  [], [], [], [],
  [274, 172, -468], [678, 2752, -3928], [-5408, -4589, -289], [-1478, -179, 430],
  [], [-880, -918, 420], [], [],
  [], [], [], [367, 2278, 1661],
  [-1717, -62, 986], [-4250, -2884, -1721], [], [29, 161, -484],
  [], [], [], [],
  [], [], [570, 1760, -1207], [],
  [-611, -870, 444], [-8188, -4203, 402], [], [],
  [], [], [], [],
  [], [3035, 1139, 889], [-659, -583, 1081], [-5142, -6384, -350],
  [], [], [], [],
  [], [], [], [],
  [666, 110, -1350], [1251, 4653, -6639], [], [],
  [], [], [], [],
  [], [], [], [110, 14, 0]]
private def B6 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [-8406, 20513, 15495, 9436], [10325, 18344, -18104, -2135], [-15971, 9469, 12022, -16953], [],
  [], [], [], [],
  [], [], [4048, 14487, -21350, 11977], [-13009, -1390, -23614, -5928],
  [4939, 11046, 20183, 7034, 14434], [-8192, -7198, -19819, -15645], [], [],
  [], [-15187, 9382, 13081, -17625], [], [],
  [], [-6802, 20259, 16393, 8485], [9345, -9056, 19007, -15904], [4981, 11011, 20182, 6990, 14484],
  [-16214, 9571, 12151, -17211], [], [], [-6195, -12426, -9758, -22129],
  [], [], [], [4485, 14025, -20830, 11797],
  [8466, 21247, -17239, -3096], [9227, -8169, 18624, -15981], [-5797, -12872, -9748, -22054], [-15138, 9394, 13220, -17681],
  [], [], [], [],
  [], [4046, -3892, -25209, 10038], [-7791, -7506, -19888, -16578], [-13134, -1738, -24918, -6328],
  [], [], [-6055, -13309, -9898, -22549], [],
  [], [], [], [-8027, -14179, 20163, 9180],
  [-6248, 19929, 16786, 7959], [-8106, -13679, 20514, 9210], [9809, 18433, -17862, -2146], [9617, -9664, 19507, -16176],
  [4881, 10781, 20138, 7337, 14442], [-14387, -811, -22843, -5913], [], [],
  [], [], [3945, -3928, -25173, 10038], [4281, 13975, -20721, 11672],
  [-9051, -7196, -20593, -16804], [-14003, -1171, -23369, -5962], [8890, 19855, -16975, -2888], [4770, 10599, 19622, 6981, 14040],
  [-6150, -12958, -9799, -22335], [], [], [],
  [], [], [4269, 13914, -20604, 11637], [-7397, 19984, 15814, 8682],
  [-7719, -14008, 20748, 9239], [4276, -4010, -26244, 10165], [9428, -8532, 18696, -16064], [-7542, -7620, -19925, -15637],
  [], [], [], [],
  [], [], [], [],
  [-9165, -15406, 20776, 9722], [4815, -3766, -26540, 9663], [4847, 10655, 19694, 6984, 14171], []]
private def w6 : List Nat := [44522, 81166, 78296, 80803, 75468, 80629, 80214, 81380, 77087, 81222, 0, 44866, 82098, 77927, 82294, 74393, 82017, 80532, 73362, 81795, 0, 0, 44948, 79359, 80953, 79969, 82017, 75811, 81346, 80129, 0, 0, 0, 44895, 79744, 80969, 75934, 81044, 80966, 80506, 0, 0, 0, 0, 44982, 77815, 77079, 81390, 81417, 81519, 0, 0, 0, 0, 0, 44595, 81580, 80233, 78678, 82170, 0, 0, 0, 0, 0, 0, 44754, 79969, 81468, 73380, 0, 0, 0, 0, 0, 0, 0, 44434, 82078, 74876, 0, 0, 0, 0, 0, 0, 0, 0, 44885, 77910, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44997]
private def index6 : shiftIndexOk points E6 I6 9 = true := by decide
private def lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 5 = true := by decide
private def fast6 : SevenPointCertificate.groupRows E6
    (SevenPointCertificate.resZ E6 A6 B6 w6) = true := by decide +kernel
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true :=
  SevenPointCertificate.shiftRow_of_fast E6 A6 B6 w6 _ lengths6
    (SevenPointCertificate.fast_of_group _ _ fast6)

/-! Shift 10. -/
private def E7 : List Nat := [1, 4, 5, 6, 7, 10, 16, 17, 20]
private def I7 : List (Nat × Nat) := [(0, 8), (2, 10), (3, 11), (4, 12), (5, 13), (7, 14), (12, 0), (13, 1), (14, 3)]
private def A7 : List (List Int) := [
  [842, -1450, 2958], [-1077, 1713], [-6104, -92], [-1355, -1798],
  [46, -117], [-8085, -6645, -5418], [100, -1863], [],
  [-1904, 592], [], [], [100, 342],
  [-2818, 1220], [-6674, -145], [-2919, 864], [3101, 9908, -12762],
  [-5285, -4646], [4860, 278], [], [],
  [], [-9452, -7723, -6280], [341, -75, 713], [1828, 5366, -6400],
  [-1934, 621], [417, -447], [-1524, 2393], [],
  [], [], [385, -411, -703], [],
  [-1334, -1318], [795, -851], [-51, 1234], [-542, -685],
  [], [], [], [],
  [-2187, 619], [167, -3185], [-327, 3585], [2824, 168],
  [663, -1674, 2844], [], [], [],
  [], [], [], [-344, -388],
  [1731, -2696, 5780], [-875, 451], [], [],
  [], [], [], [],
  [-1095, -1412], [-145, -164], [-8835, -7301, -5959], [],
  [], [], [], [],
  [], [], [439, -331], [-174, 149, 79],
  [], [], [], [],
  [], [], [], [],
  [1016, 2634, -3198]]
private def B7 : List (List Int) := [
  [], [5951, 24577], [], [],
  [], [], [152, 2522, 23775, -3432, -15812], [-21169, 16430, -9839],
  [-5032, 23515, -1644, 1120], [], [], [],
  [], [], [], [],
  [8872, 3037, 26941], [19351, 1938, 19190, -6944], [21791, 2190, 21313, -6904], [-7024, 28376, -3982, 2005],
  [], [], [], [],
  [], [], [-539, 2554, 22281, -3001, -15153], [22040, -3395],
  [17891, 20741], [6947, 5612, -27321], [], [],
  [], [], [], [2311, 1912, 23041, -12308],
  [-7887, 31435, -4332, 2312], [24091, -13981, 3993], [5463, 22682], [6460, 4907, -26643],
  [], [], [], [],
  [9468, 3219, 27071], [-20599, 15564, -8718], [2461, 2170, 23183, -12391], [19396, -2959],
  [22286, 2245, 21465, -7627], [24197, -13903, 3951], [], [],
  [], [], [], [],
  [2997, 2409, 22230, -12068], [405, 2047, 22707, -3358, -15139], [-19359, 15828, -9414], [-5939, 25607, -2653, 1535],
  [], [], [], [],
  [], [9262, 3086, 26299], [2056, 1789, 26785, -14207], [-556, 2539, 23758, -3280, -16132],
  [18625, 21584], [6943, 6104, -27064], [], [],
  [], [], [], [],
  [], [-76, 2886, 23534, -3344, -14633], [17085, 1612, 18010, -7285], [23208, -13519, 3759],
  []]
private def w7 : List Nat := [44420, 87823, 69058, 94881, 66275, 75926, 78153, 79256, 90688, 0, 45000, 76272, 82014, 78182, 84448, 106466, 76836, 79080, 0, 0, 45000, 69268, 92751, 97096, 87063, 80632, 82503, 0, 0, 0, 44958, 81217, 68792, 81909, 73588, 85393, 0, 0, 0, 0, 44741, 79770, 83655, 77489, 77790, 0, 0, 0, 0, 0, 45000, 84967, 77176, 80576, 0, 0, 0, 0, 0, 0, 44839, 79101, 78059, 0, 0, 0, 0, 0, 0, 0, 44984, 83220, 0, 0, 0, 0, 0, 0, 0, 0, 44089]
private def index7 : shiftIndexOk points E7 I7 10 = true := by decide
private def lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 5 = true := by decide
private def fast7 : SevenPointCertificate.groupRows E7
    (SevenPointCertificate.resZ E7 A7 B7 w7) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7
    (SevenPointCertificate.fast_of_group _ _ fast7)

/-! Shift 11. -/
private def E8 : List Nat := [2, 4, 5, 6, 9, 14, 15, 16, 20]
private def I8 : List (Nat × Nat) := [(1, 9), (2, 7), (3, 12), (4, 13), (6, 11), (10, 14), (11, 0), (12, 1), (14, 4)]
private def A8 : List (List Int) := [
  [13, -329, 65], [-2541, -1314], [-1048, -3924], [-71, 11311],
  [-1867, 675], [2789, -1122, 13678], [], [253, -1244],
  [443, 330], [], [], [683, 1171],
  [-2602, -3044], [-26, 13568], [46, 500], [-10353, -7257],
  [9777, 7449, -12341], [1119, 2214], [], [],
  [418, -640, 17], [2484, -1021, 12631], [], [-6536, -4385],
  [-138, -1578], [1412, 2508], [-457, 532], [],
  [], [], [], [-82, -60, 152],
  [6720, 3489, -6515], [2630, 4601], [1170, 870], [-1678, -879],
  [], [], [], [],
  [-129, 188], [739, -3287], [569, 1115], [76, 677],
  [132, -675, 224], [], [], [],
  [], [], [], [-591, 3104, -29],
  [-1323, 1755], [791, 1400], [], [],
  [], [], [], [],
  [-1237, -1402], [-4400, 1334], [-2959, 3601, 724], [],
  [], [], [], [],
  [], [], [-1211, -2736], [3168, -1306, 15883],
  [], [], [], [],
  [], [], [], [],
  [2139, 1961, -3131]]
private def B8 : List (List Int) := [
  [], [], [], [],
  [], [], [17761, 18743, 11017], [-2861, -6581, 9686, -4653, 24937],
  [-12462, -13816, 14913, -631], [4872, -22838], [], [],
  [], [], [], [9969, 22777, -15363],
  [], [-2506, -10972, 14175, 21429], [-18087, -8607], [-24165, -221],
  [], [], [-20681, -6533, 17824], [],
  [], [], [944, 20401, 7505, -12418], [-2921, -13353, 15682, 24789],
  [-15162, -16963, 17661, -900], [-21018, -6689, 18045], [], [4315, -20110],
  [], [], [], [-2926, -6091, 9496, -4702, 23999],
  [-17562, -19693, 20663, -1059], [7424, 15046, -22093], [], [],
  [], [], [], [],
  [9937, 22920, -15298], [18347, 18203, 12161], [1045, 23312, 8600, -14175], [-2822, -12597, 15620, 23984],
  [-18174, -8657], [7817, 15727, -22869], [], [],
  [], [], [], [],
  [1243, 26049, 9639, -15990], [9178, 21248, -14128], [-3374, -6617, 10205, -5131, 26430], [-24099, -141],
  [], [], [], [],
  [], [-3015, -6029, 9743, -4903, 24962], [1003, 20409, 7492, -12595], [17746, 16190, 12457],
  [-12958, -14637, 14873, -755], [-20002, -5893, 17646], [], [],
  [], [], [], [],
  [], [-2643, -6683, 9660, -4443, 24889], [6710, 14330, -21515], [-2964, -11342, 12281, 19594],
  []]
private def w8 : List Nat := [44993, 92325, 99112, 61238, 63586, 69399, 80593, 80478, 91535, 0, 45000, 90707, 77680, 72314, 79015, 69296, 104830, 80352, 0, 0, 44968, 71053, 80596, 67608, 68440, 80209, 88593, 0, 0, 0, 45000, 98844, 94748, 81829, 88278, 83125, 0, 0, 0, 0, 44997, 77860, 75712, 83366, 77068, 0, 0, 0, 0, 0, 45000, 90460, 89561, 80661, 0, 0, 0, 0, 0, 0, 44825, 81633, 83221, 0, 0, 0, 0, 0, 0, 0, 44550, 73186, 0, 0, 0, 0, 0, 0, 0, 0, 44087]
private def index8 : shiftIndexOk points E8 I8 11 = true := by decide
private def lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 5 = true := by decide
private def fast8 : SevenPointCertificate.groupRows E8
    (SevenPointCertificate.resZ E8 A8 B8 w8) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8
    (SevenPointCertificate.fast_of_group _ _ fast8)

/-! Shift 12. -/
private def E9 : List Nat := [1, 2, 4, 5, 9, 13, 15, 17, 20]
private def I9 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 8), (3, 13), (6, 12), (9, 14), (11, 1), (13, 2), (14, 5)]
private def A9 : List (List Int) := [
  [], [-956, -205, 498], [-5496, -9877, 4919], [-6972, -6714],
  [-2224, 155], [-632, 211], [617, 745], [-24, -843],
  [-1625, -4012, -3326], [], [-52, 98], [],
  [-32, -240], [-8275, -8025], [-591, -111, -108], [1825, 2716],
  [2994, 2481], [-2496, 3926], [], [],
  [-1189, -212, 463], [362, 395], [4688, 496], [-136, -256],
  [1970, 1698], [933, 1122], [4653, -1105], [],
  [], [], [-404, -17, -197], [-727, 239],
  [-11, -298], [], [-1606, 2496], [-5478, -9716, 5112],
  [], [], [], [],
  [], [2556, 3862], [10677, -2539], [-3363, -8493, -7063],
  [1277, 240], [], [], [],
  [], [], [-1104, -2451, -1916], [1353, -336, 3611],
  [-6088, -10700, 5774], [2542, 305], [], [],
  [], [], [], [],
  [-981, 343], [-31, -85], [245, -1963, -540], [],
  [], [], [], [],
  [], [], [-36, -231], [2160, 3811],
  [], [], [], [],
  [], [], [], [],
  []]
private def B9 : List (List Int) := [
  [], [], [-14311, -23080, -5081], [],
  [], [], [23378, 10584, -10836], [-12757, 2628, -985, 22812],
  [3513, -21884], [-18698, -11092], [], [],
  [], [], [], [-19454, -17629, -408, -10679, -7017],
  [-14274, 21888, -822], [-10067, 22602, -13832], [], [-15142, -24098, -5059],
  [], [], [], [],
  [-16106, 4169, -398, 28057], [-18806, -16422, -171, -10282, -6923], [9775, -19524, 21715, -5975], [9496, -18461, 20849, -4952],
  [-8625, -4983, -31008, -5247], [3772, -22845], [], [-18977, -11380],
  [], [], [], [-15366, 22730, -678],
  [-7908, -4433, -28785, -4672], [-10032, 22504, -13767], [11580, 22851], [],
  [], [], [], [],
  [-13433, 2840, -1608, 24205], [-18895, -17016, -727, -10296, -6674], [23555, 10552, -10373], [-11862, 2441, -1513, 21315],
  [-6236, -3653, -22804, -3931], [9082, -17887, 20014, -5140], [], [],
  [], [], [], [],
  [], [-16247, 24186, -836], [24321, 11159, -10250], [-9954, 22309, -13509],
  [], [], [], [],
  [], [], [-19237, -17055, 88, -10624, -7081], [],
  [8833, -16221, 18433, -4408], [-14014, -22394, -4787], [], [],
  [], [], [], [],
  [], [-18408, -16841, -381, -10076, -6529], [11319, 22252], [-5939, -3570, -25072, -4256],
  []]
private def w9 : List Nat := [45000, 96305, 74235, 70806, 73121, 80094, 81154, 85413, 93945, 0, 44998, 78220, 65584, 73525, 81291, 76829, 85067, 78741, 0, 0, 44915, 93178, 86074, 89831, 66454, 81041, 69657, 0, 0, 0, 44988, 95487, 90609, 77518, 78361, 74809, 0, 0, 0, 0, 45000, 77456, 72922, 113332, 81066, 0, 0, 0, 0, 0, 44453, 80285, 75734, 81332, 0, 0, 0, 0, 0, 0, 44945, 83959, 88625, 0, 0, 0, 0, 0, 0, 0, 44996, 84303, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index9 : shiftIndexOk points E9 I9 12 = true := by decide
private def lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private def fast9 : SevenPointCertificate.groupRows E9
    (SevenPointCertificate.resZ E9 A9 B9 w9) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9
    (SevenPointCertificate.fast_of_group _ _ fast9)

/-! Shift 13. -/
private def E10 : List Nat := [1, 2, 7, 9, 16]
private def I10 : List (Nat × Nat) := [(0, 10), (1, 7), (5, 11), (6, 13), (12, 2)]
private def A10 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  []]
private def B10 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  []]
private def w10 : List Nat := [45000, 120000, 120000, 120000, 120000, 0, 45000, 120000, 120000, 120000, 0, 0, 45000, 120000, 120000, 0, 0, 0, 45000, 120000, 0, 0, 0, 0, 45000]
private def index10 : shiftIndexOk points E10 I10 13 = true := by decide
private def lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 0 = true := by decide
private def fast10 : SevenPointCertificate.groupRows E10
    (SevenPointCertificate.resZ E10 A10 B10 w10) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10
    (SevenPointCertificate.fast_of_group _ _ fast10)

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 4, 6, 7, 11, 15, 17, 20]
private def I11 : List (Nat × Nat) := [(0, 7), (1, 8), (2, 9), (4, 11), (5, 12), (8, 14), (11, 2), (13, 0), (14, 6)]
private def A11 : List (List Int) := [
  [-741, -636], [-630, -203, -67], [], [-474, 630],
  [10682, 7516], [-275, -655, 121], [1678, -1554], [1104, 164],
  [3873, -3057], [], [], [7602, -8957, 3462],
  [8137, 5676], [680, -798], [-638, -724], [-1312, 275],
  [1034, 2], [-3746, -3856, 2663], [], [],
  [-1295, -303, 202], [1072, -2341], [498, 16], [-58, 105],
  [3188, -83], [871, -842], [2784, -1072], [],
  [], [], [-29, -125, 21], [-261, -341],
  [-232, 181], [2071, -1691], [], [7114, -8527, 3319],
  [], [], [], [],
  [], [1892, 354], [-9704, -10305, 6854], [5153, -2003],
  [-1725, -1566], [], [], [],
  [], [], [-2580, -3573, 1637], [7757, -9524, 3672],
  [-1338, 73, 942], [-278, 158], [], [],
  [], [], [], [],
  [-231, 886], [-1590, 2065], [-565, 893], [],
  [], [], [], [],
  [], [], [-20, 71], [1000, -349, 541],
  [], [], [], [],
  [], [], [], [],
  []]
private def B11 : List (List Int) := [
  [], [], [-3050, -26882, 6622], [],
  [], [], [-5873, -16114, 19135], [-17485, 19107, -12254, -7300, -4781],
  [-9620, -25351, 5772], [-22732, -775], [], [],
  [], [], [], [13514, 14610, -15212, -6528],
  [14337, -2235, -23548], [-12487, -17293], [], [-3123, -27677, 6889],
  [], [], [], [],
  [-16694, 18224, -11312, -7093, -4602], [16752, 18025, -18829, -8186], [-18025, -1487, 22363, -13646], [22940, -9098, -14625, 15075],
  [-17752, -1320, 22510, -13178], [-12380, -17251], [], [],
  [], [], [], [-5902, -17516, 20045],
  [-9912, -26335, 6022], [20389, -8016, -12660, 13198], [-7803, -24868], [-23978, -789],
  [], [], [], [],
  [14590, 15605, -16613, -7240], [13895, -2119, -23565], [-16561, 17597, -11949, -6747, -3953], [12948, 14060, -14633, -6383],
  [17516, -7106, -11196, 11257], [-15936, -1540, 19989, -12163], [], [],
  [], [], [], [],
  [], [-16422, 18282, -11093, -6997, -4318], [], [-13648, -2738, 18610, -10952],
  [], [], [], [],
  [], [], [-6376, -18745, 21652], [15120, -2762, -24508],
  [-9793, -25620, 5412], [-3566, -25813, 6033], [], [],
  [], [], [], [],
  [], [-15826, 17788, -10938, -6859, -5091], [19405, -7385, -12140, 13031], [-7864, -25107],
  []]
private def w11 : List Nat := [44952, 94109, 81210, 67459, 70066, 82330, 86723, 75081, 80355, 0, 45000, 71336, 65215, 79223, 80560, 86404, 81693, 95451, 0, 0, 44907, 97124, 86021, 88988, 78977, 68572, 68882, 0, 0, 0, 44998, 91211, 89526, 79913, 76958, 76108, 0, 0, 0, 0, 45000, 79622, 107632, 76626, 80488, 0, 0, 0, 0, 0, 43893, 78777, 80785, 82019, 0, 0, 0, 0, 0, 0, 44957, 83888, 82529, 0, 0, 0, 0, 0, 0, 0, 44999, 85318, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index11 : shiftIndexOk points E11 I11 14 = true := by decide
private def lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 5 = true := by decide
private def fast11 : SevenPointCertificate.groupRows E11
    (SevenPointCertificate.resZ E11 A11 B11 w11) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11
    (SevenPointCertificate.fast_of_group _ _ fast11)

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2947225, [79210, 86825, 69445, 72513, 73754, 59497, 71251, 80411, 91246, 67491, 73779, 83940, 66791, 72938, 80639, 76058, 64287, 79930, 84438, 72477, 66721, 82176, 62465, 69098, 69053, 52756, 62255, 81966, 77287, 74762, 83824, 72804, 88205, 62190, 64089, 95602, 71308, 52931, 66324, 84489]),
  (2846048, [135755, 73067, 50372, 96448, 63946, 81815, 69362, 84147, 39151, 59829, 81943, 92093, 84556, 78796, 51676, 92145, 27861, 62349, 74144, 86369, 88195, 34211, 81728, 88369, 82937, 102387, 45574, 62715, 28770, 81273, 91131, 79616, 88911, 54713, 57163, 29997, 104514, 51291, 42057, 64672]),
  (2754748, [43174, 60636, 59817, 40806, 101878, 65247, 106641, 70949, 77544, 47364, 87078, 57773, 82202, 81136, 59816, 105243, 67132, 92515, 35720, 21670, 87193, 49867, 112941, 85110, 82802, 51735, 69764, 53612, 68653, 86910, 73637, 5604, 62859, 64682, 82337, 66771, 59783, 51454, 80498, 94195]),
  (2854471, [21726, 85885, 79903, 69220, 91135, 60560, 45220, 45395, 67040, 107183, 44685, 77118, 83770, 65235, 61932, 92830, 71032, 60272, 68775, 52574, 89388, 105413, 42004, 110515, 115697, 82161, 83002, 95241, 56457, 41423, 60566, 104719, 107208, 50765, 54347, 45162, 56968, 62317, 93904, 45724]),
  (2891022, [112346, 88047, 96915, 11525, 67663, 120591, 60445, 69121, 68990, 62001, 58395, 86215, 64764, 49409, 99607, 46989, 71066, 43532, 41827, 72553, 83587, 56763, 92488, 59282, 57804, 47065, 84541, 89565, 98018, 67634, 48770, 89343, 99309, 104877, 73287, 64641, 52379, 63249, 106990, 59429]),
  (3113537, [55788, 69729, 83422, 62572, 71862, 53445, 58722, 80982, 80045, 86109, 78662, 107628, 119420, 70498, 68098, 46308, 89011, 55312, 72836, 106107, 76142, 72026, 78918, 102403, 49303, 97673, 119342, 94557, 89540, 90625, 91732, 34081, 72556, 98335, 75387, 81145, 67720, 105805, 15568, 84123]),
  (2813623, [53832, 61959, 100788, 85679, 82015, 56378, 80052, 64784, 59418, 83629, 109843, 98654, 70048, 55883, 88922, 87913, 88703, 84815, 44898, 77350, 58391, 40724, 21668, 48360, 47139, 56798, 37608, 71453, 42649, 87975, 56794, 69579, 62659, 82374, 92228, 111496, 75015, 113360, 89443, 12347]),
  (2853961, [75668, 39335, 78747, 80145, 85146, 76891, 60105, 73095, 64127, 108715, 75158, 61801, 37507, 88589, 33207, 8673, 109467, 105302, 46575, 79154, 72484, 111187, 65253, 68980, 75645, 88853, 23524, 62404, 77770, 88045, 113969, 66783, 71596, 72699, 54819, 52044, 64308, 65707, 83233, 87251]),
  (2820862, [59724, 127233, 78562, 69867, 38883, 84506, 39754, 107445, 66801, 75394, 52815, 46016, 52657, 91469, 64734, 65467, 66702, 85355, 55702, 56185, 8065, 54975, 83683, 61533, 83215, 102163, 101798, 97052, 57602, 72186, 61696, 69017, 24673, 67495, 78743, 92739, 91358, 66763, 85341, 75494]),
  (2848700, [97695, 44133, 51623, 79810, 96689, 49585, 97981, 87528, 75393, 65491, 54419, 39841, 81972, 21837, 107359, 36690, 60873, 78701, 80667, 78663, 44156, 74572, 76273, 91684, 100052, 94476, 59143, 58079, 91516, 54166, 15589, 89754, 67588, 59645, 57234, 86924, 78999, 102332, 72565, 87003]),
  (2567432, [28339, 64228, 26277, 64145, 8170, 50999, 85797, 59991, 50413, 71923, 60524, 88297, 83302, 70856, 62963, 35939, 105570, 74132, 96439, 72607, 88225, 26572, 83126, 39944, 79533, 32145, 71096, 47794, 84870, 44867, 77500, 116716, 62622, 49907, 76743, 60299, 62515, 62402, 64274, 75371]),
  (2954976, [77531, 40387, 72025, 104495, 106238, 97796, 62631, 33418, 68013, 72449, 57035, 71649, 39755, 128524, 79418, 100282, 52243, 80266, 109495, 65166, 64128, 76441, 59331, 44295, 73458, 71384, 114966, 45267, 97981, 56659, 48980, 72622, 72219, 110905, 97525, 78030, 69214, 68187, 36901, 77667]),
  (2769291, [66999, 113646, 58834, 76478, 46454, 94139, 53923, 86842, 117247, 61142, 53658, 16143, 45311, 76207, 62296, 71007, 77917, 80530, 71010, 54956, 37557, 44880, 59099, 61010, 67150, 101110, 117326, 91364, 27746, 107719, 59864, 62967, 48720, 64107, 65624, 65831, 89580, 58334, 91334, 63230]),
  (2945036, [95762, 68289, 64771, 76842, 101513, 90444, 55445, 62651, 58346, 79389, 59997, 47827, 77947, 98051, 53466, 42562, 130356, 98273, 58769, 103895, 92187, 107084, 82976, 54012, 42872, 94976, 31166, 62381, 58410, 82633, 92464, 73018, 68823, 58001, 62272, 72318, 39773, 66510, 91919, 86646]),
  (3036449, [75945, 73643, 78225, 72377, 68008, 48628, 82267, 48823, 103553, 62962, 82757, 106166, 113873, 72010, 40097, 66881, 93896, 32767, 88217, 123818, 82127, 65323, 52994, 88443, 61029, 98580, 101401, 104780, 94793, 77428, 73430, 26540, 42578, 104827, 66118, 62853, 63390, 85665, 52227, 97010])
]
private def row1 : MatrixRow := [
  (2953945, [72253, 77851, 80321, 62264, 71653, 83777, 56765, 90502, 80916, 73010, 76957, 67567, 98825, 85339, 76543, 74624, 72274, 88505, 81714, 66742, 69062, 86350, 57123, 73489, 84096, 59110, 53014, 64679, 73066, 68068, 69067, 69638, 81411, 79495, 72715, 77452, 72993, 78897, 60407, 65411]),
  (2852247, [62982, 66843, 77903, 49490, 101518, 50302, 123066, 87379, 53558, 61489, 78194, 38562, 87644, 85941, 39706, 103319, 84550, 50384, 59931, 38563, 90699, 47932, 98993, 77469, 73946, 29828, 67368, 83556, 67985, 62366, 71621, 18330, 70797, 68355, 92855, 79533, 87458, 71118, 84291, 106423]),
  (2729219, [71254, 55204, 90372, 95896, 55695, 24058, 72989, 64064, 56871, 78096, 81651, 87186, 58090, 45744, 83450, 108084, 81753, 81552, 51636, 81213, 55329, 50476, 38225, 34561, 47141, 65554, 39080, 88236, 61696, 112017, 51509, 56143, 81349, 99375, 90753, 91601, 35792, 91579, 87830, 26115]),
  (2995647, [9984, 78441, 64785, 77914, 79986, 58516, 62580, 83385, 67970, 66871, 48516, 87953, 46422, 59080, 99941, 94436, 65692, 58199, 76772, 59308, 106916, 86678, 65672, 110916, 125840, 76045, 63562, 123594, 57293, 69479, 90872, 118426, 73957, 65806, 75366, 66563, 57643, 63443, 83731, 67094]),
  (2965721, [83216, 54918, 90008, 25862, 66488, 114551, 77935, 74688, 94565, 69680, 55974, 91505, 63350, 69193, 103628, 45840, 67701, 44342, 33097, 78131, 71564, 58499, 78657, 77099, 55220, 52711, 78335, 82440, 117011, 88361, 74666, 105678, 108661, 86115, 98454, 54178, 86938, 35257, 104671, 46534]),
  (2894860, [55178, 87574, 98778, 66296, 49884, 54269, 67369, 63477, 107666, 67755, 108122, 64191, 38912, 43296, 90033, 74005, 28441, 68276, 120111, 80166, 75187, 117153, 112042, 76203, 28332, 58559, 83895, 30734, 55660, 70134, 89862, 68420, 74919, 56869, 99115, 57748, 65517, 86985, 83144, 70583]),
  (2554179, [43581, 77885, 32968, 59710, 35245, 55639, 83087, 43810, 77979, 82147, 57514, 89155, 85733, 83469, 45404, 42604, 101055, 84674, 86614, 70455, 89513, 19013, 82532, 38087, 85670, 26156, 83468, 33949, 65121, 55840, 64665, 112548, 50229, 51016, 61886, 74162, 35597, 76152, 45397, 64450]),
  (2904606, [82350, 59221, 72409, 60786, 101240, 68278, 52307, 55519, 69741, 85298, 85954, 45958, 30419, 97832, 45687, 29862, 124771, 98475, 75853, 84245, 86591, 87374, 66735, 82002, 54274, 101262, 30418, 67972, 77890, 94872, 113511, 80366, 71932, 62204, 42995, 69757, 48817, 61471, 93709, 84249]),
  (2871658, [83264, 12210, 85447, 112623, 96411, 88705, 34726, 49271, 59584, 83793, 61125, 72346, 66704, 105957, 96208, 101639, 62859, 70006, 85146, 55408, 46705, 67278, 58264, 50635, 69619, 64321, 123597, 49921, 85655, 40589, 85920, 73758, 50665, 96866, 63403, 78969, 65401, 42298, 79436, 94926]),
  (2773446, [93632, 39252, 38791, 92777, 98242, 67747, 115440, 75437, 100967, 85647, 45013, 48053, 77618, 22533, 92863, 25789, 46212, 86476, 49391, 74688, 39734, 83375, 72716, 81072, 91234, 83512, 61982, 55426, 66713, 48728, 37789, 78688, 72574, 54986, 54236, 81806, 79163, 99931, 60943, 92270]),
  (2722779, [83573, 67081, 43659, 79654, 98849, 57671, 95000, 72419, 84391, 64608, 68477, 40946, 80065, 17624, 124123, 32786, 66392, 67914, 70672, 63970, 45151, 72430, 59940, 56385, 78417, 103577, 55652, 59707, 91308, 58827, 21270, 71408, 73768, 46068, 45813, 68207, 78546, 92692, 64409, 99330]),
  (2891081, [103091, 38142, 49126, 93491, 98270, 82313, 58871, 61596, 20269, 47386, 50295, 64373, 70365, 91207, 79620, 111112, 83824, 85712, 105561, 40091, 63514, 83900, 51307, 52529, 48941, 92936, 111843, 72578, 99925, 26093, 80498, 84572, 47172, 115573, 90580, 73504, 56153, 55645, 70924, 78179]),
  (2978497, [46714, 135095, 72395, 84268, 18198, 103422, 48356, 71067, 77787, 57676, 54452, 61934, 57948, 85784, 66241, 56080, 86463, 99856, 65721, 65943, 40626, 55316, 83265, 75794, 74638, 109541, 106859, 78680, 61837, 91963, 49120, 51130, 58763, 79946, 79237, 84837, 113214, 76463, 101845, 90023]),
  (2809630, [81069, 85531, 99514, 64638, 47030, 60196, 66648, 81728, 59859, 51193, 99534, 70429, 43871, 42164, 66348, 74016, 46591, 37302, 102135, 90024, 68303, 131618, 116520, 60404, 62652, 56259, 77866, 37238, 76961, 45506, 91902, 68628, 46791, 58896, 80755, 52185, 70322, 108871, 81547, 46586])
]
private def row2 : MatrixRow := [
  (2954386, [71748, 64139, 71219, 64073, 74546, 83173, 63364, 100101, 90806, 73774, 76216, 79559, 80910, 73727, 64413, 83283, 73482, 84727, 82364, 77883, 69574, 80256, 60426, 59013, 76291, 71264, 67498, 59682, 76892, 63298, 69787, 71593, 91085, 54661, 69886, 83037, 88952, 63622, 73693, 70369]),
  (3021750, [68715, 81228, 79716, 63576, 76484, 42724, 70879, 58535, 87726, 45935, 77417, 101832, 97718, 76966, 71638, 42955, 80266, 60299, 82714, 120387, 82664, 57246, 50603, 83107, 65345, 96451, 124873, 105619, 79048, 65519, 104783, 18281, 98490, 90752, 55793, 69165, 79169, 93628, 33702, 79802]),
  (2959457, [80338, 95266, 95323, 86530, 48514, 60268, 79927, 72430, 101183, 53054, 85284, 70969, 47080, 62357, 81303, 79564, 41402, 38368, 92781, 82165, 94820, 124859, 105534, 70556, 60456, 65173, 69362, 12824, 61270, 56147, 91404, 66183, 50880, 80545, 119659, 72241, 63347, 100968, 78542, 60581]),
  (2822497, [66497, 73963, 77059, 98125, 57438, 25359, 73877, 66218, 60474, 107684, 70377, 94289, 89868, 49056, 100801, 110637, 69375, 113553, 38835, 90371, 57916, 60826, 36377, 62162, 46548, 58292, 39366, 67014, 73734, 92655, 56292, 56789, 61191, 87106, 84132, 62113, 62700, 91670, 100749, 31009]),
  (2903492, [109858, 67015, 81482, 0, 69087, 98731, 51451, 78755, 59958, 112050, 66054, 81967, 59860, 69150, 103376, 39231, 62243, 53674, 53366, 88843, 84535, 60968, 90921, 74629, 77195, 37131, 91836, 81468, 89225, 82113, 60923, 82245, 87921, 103111, 89266, 81810, 49607, 43812, 82651, 45974]),
  (2846591, [96293, 26608, 64136, 95891, 76507, 71004, 49459, 53781, 29797, 54670, 47734, 67389, 61852, 91648, 95461, 115583, 82149, 79299, 97695, 27803, 57870, 77105, 44883, 65897, 48061, 86711, 114792, 59616, 97582, 22845, 88755, 92308, 60673, 113832, 58592, 77444, 67467, 47744, 79175, 100480]),
  (2898143, [80306, 47778, 48842, 82388, 93517, 97808, 118657, 69376, 87282, 65017, 59428, 56341, 93323, 35752, 124603, 33453, 71764, 72132, 99598, 77847, 21981, 63643, 75894, 119702, 93948, 78763, 40209, 78925, 62903, 46661, 50124, 75919, 57927, 53623, 71038, 81456, 67516, 98883, 71632, 72184]),
  (2915442, [84940, 98005, 69741, 79871, 116810, 62393, 52150, 74841, 54031, 96977, 55583, 76992, 37523, 86594, 47834, 22496, 118490, 101580, 67840, 72556, 74949, 103611, 74721, 59076, 62897, 86235, 22380, 73568, 79978, 84251, 114165, 68000, 55131, 66372, 59954, 54021, 65265, 68010, 82734, 82877]),
  (2748182, [56037, 121624, 73536, 71728, 18810, 94408, 41577, 88401, 97054, 68064, 44881, 23561, 50130, 95881, 61189, 70306, 62107, 83487, 75859, 58545, 26341, 59237, 66945, 52983, 76529, 88458, 105487, 113291, 30849, 100224, 49799, 61332, 43884, 67164, 67803, 69316, 73912, 66401, 89945, 81097]),
  (3029351, [70100, 69294, 54105, 58703, 104841, 73844, 51428, 62749, 48024, 98639, 74998, 55230, 55823, 106433, 53981, 27077, 104635, 96745, 79140, 100050, 79699, 107610, 73159, 75102, 60506, 98259, 19890, 64989, 71801, 117375, 109968, 87123, 47231, 67240, 92231, 62298, 80537, 76384, 86229, 105881]),
  (2528691, [37132, 63821, 48848, 68015, 23418, 59304, 97542, 46386, 65955, 60101, 78629, 90648, 77339, 80023, 41696, 33823, 109973, 65893, 75015, 66811, 90855, 20194, 88302, 21201, 70857, 45384, 77106, 39513, 75637, 48762, 59802, 128240, 69196, 43254, 58261, 55757, 60435, 87013, 36068, 62482]),
  (2705213, [78133, 69910, 49111, 80167, 109666, 77451, 102813, 73311, 67531, 64538, 42071, 36261, 88501, 35143, 91069, 19160, 40257, 76190, 104025, 74066, 34908, 81334, 59512, 103469, 73274, 71398, 64324, 57134, 84116, 61914, 20499, 68066, 69611, 62584, 57349, 67345, 69382, 93330, 53887, 72403]),
  (3001901, [26481, 82099, 73390, 105925, 90871, 65499, 60533, 65613, 80219, 79966, 95568, 67631, 63734, 43745, 54202, 82377, 77365, 41535, 55654, 54611, 109768, 96248, 59872, 99377, 144316, 89505, 82815, 91223, 75680, 72579, 61557, 106839, 91167, 75967, 69698, 70874, 46258, 45877, 87319, 57944])
]
private def row3 : MatrixRow := [
  (3054465, [83971, 76839, 69781, 67986, 58643, 82470, 83079, 84768, 82678, 74435, 76615, 80139, 72371, 80522, 76729, 99282, 80137, 85306, 68013, 80260, 70217, 85974, 63858, 71640, 88668, 65766, 68130, 68132, 89912, 79310, 67819, 79611, 78154, 71233, 54076, 74779, 81918, 82081, 65401, 83762]),
  (2785436, [124382, 64614, 47626, 87409, 73669, 84678, 57901, 78641, 54872, 79623, 79289, 86221, 79926, 81930, 50241, 85164, 3118, 62529, 55632, 70915, 99234, 36192, 89277, 90020, 74381, 103231, 52649, 63721, 34454, 90912, 80907, 68962, 69586, 52878, 47985, 65920, 94731, 58217, 55004, 48795]),
  (2895062, [54478, 72536, 85516, 36295, 117617, 54325, 114251, 90462, 55699, 80723, 81199, 58184, 78536, 83494, 49154, 103824, 89978, 62599, 80196, 26880, 68933, 35704, 105419, 76371, 78132, 40136, 77852, 64672, 73159, 79101, 75501, 31832, 74045, 39878, 85849, 82862, 71542, 62278, 91639, 104211]),
  (2774926, [121572, 87030, 49735, 85758, 53587, 80052, 57477, 73463, 31572, 81865, 83901, 105522, 88743, 73597, 60844, 93444, 11505, 56151, 81202, 60426, 76435, 38943, 86466, 84849, 53271, 115136, 40170, 77018, 46495, 78055, 74652, 75279, 73323, 57742, 50682, 48697, 69789, 54043, 57806, 78629]),
  (3019481, [86173, 49854, 109732, 17175, 75544, 105531, 82886, 74743, 81253, 83289, 56980, 77190, 69539, 70944, 93471, 46899, 61297, 51640, 52492, 88187, 86737, 52176, 90521, 73831, 48944, 65009, 80347, 87131, 120674, 91013, 59411, 116524, 80954, 87498, 115718, 46585, 82387, 54399, 90688, 54115]),
  (2929687, [52554, 68181, 69740, 61734, 89461, 48461, 65836, 77382, 91918, 65951, 80646, 112480, 97782, 69916, 51575, 44366, 74471, 43695, 82891, 112808, 78945, 73228, 57405, 75229, 70076, 90481, 119178, 99624, 88688, 85487, 79223, 12835, 53905, 87470, 49644, 67463, 74757, 89931, 37875, 76395]),
  (2821836, [68775, 56122, 74031, 96818, 70416, 55305, 66129, 61625, 49444, 61179, 70528, 90645, 66069, 37873, 81607, 115383, 91584, 96501, 53256, 81955, 69131, 48199, 38388, 48022, 31676, 74181, 53274, 73212, 53715, 92574, 62567, 62458, 77609, 76329, 103928, 107015, 55109, 122453, 93010, 33741]),
  (2891050, [26306, 85331, 89565, 96744, 97135, 84416, 42634, 73549, 65512, 79851, 90534, 70274, 78972, 49274, 58276, 90668, 85602, 51403, 53542, 63651, 94978, 93231, 57774, 106811, 119979, 68547, 79497, 103819, 60655, 30192, 53233, 103506, 86527, 51577, 72810, 40610, 43818, 68423, 68179, 53645]),
  (2874516, [63739, 118844, 93676, 88127, 41579, 90265, 64941, 90303, 86866, 55154, 50444, 48008, 49883, 89547, 46794, 60092, 87560, 92993, 61113, 81401, 33494, 50286, 80776, 76060, 74090, 93050, 96902, 97307, 42854, 64790, 43014, 63306, 33993, 59051, 81371, 105939, 120971, 44406, 92509, 59018]),
  (2922543, [71060, 13150, 55292, 125757, 77981, 75255, 57634, 57812, 51056, 73229, 74401, 67239, 64102, 97284, 105597, 86350, 73551, 59034, 86616, 44374, 62248, 78190, 50115, 66323, 59717, 66696, 128214, 40304, 77151, 63466, 90898, 91423, 63064, 120470, 69560, 71201, 69229, 42703, 84544, 110253]),
  (2833247, [69250, 59165, 41014, 96429, 95129, 83078, 106277, 63222, 80290, 62861, 45507, 36709, 93707, 34966, 124399, 29110, 58858, 69331, 88890, 76627, 26496, 69369, 86311, 94579, 91298, 72098, 24865, 86010, 81801, 52526, 59493, 72787, 75488, 74051, 67745, 68494, 78269, 104496, 54784, 77468]),
  (2750845, [73282, 122928, 53932, 77815, 30673, 92187, 44484, 78555, 72973, 68717, 49500, 36864, 64006, 64280, 54520, 62711, 76432, 73294, 50216, 61167, 11552, 79964, 59032, 65516, 73691, 85251, 104788, 94072, 71979, 91994, 70464, 52033, 43756, 60934, 100760, 96886, 110681, 28842, 77896, 62218])
]
private def row4 : MatrixRow := [
  (2953957, [85421, 65658, 81531, 62143, 51659, 74344, 73609, 87222, 77404, 71306, 77415, 72376, 83186, 85875, 77439, 86443, 86433, 79603, 75510, 63970, 68880, 90280, 61089, 77309, 67535, 68149, 64218, 70363, 82032, 73291, 78863, 82563, 82441, 52672, 57800, 87956, 71072, 69814, 61204, 67879]),
  (2781390, [123764, 81296, 49596, 85335, 63855, 92892, 86696, 39349, 58214, 97338, 81473, 78533, 57568, 64052, 50103, 106689, 31204, 52519, 79531, 74623, 81374, 29295, 82337, 93665, 60054, 106440, 50758, 68519, 36404, 84548, 82267, 73167, 81018, 58204, 36702, 53648, 88823, 51109, 44962, 63466]),
  (2883577, [51761, 55065, 87328, 56759, 87545, 55472, 124136, 79291, 40782, 68920, 80581, 46949, 85010, 86282, 51602, 104939, 83177, 78791, 73454, 44132, 76361, 47694, 114927, 85678, 84623, 45430, 70024, 66688, 79639, 80341, 65133, 16016, 81788, 60776, 88233, 66125, 65464, 51040, 97676, 97945]),
  (2939640, [9962, 83553, 66258, 82113, 103527, 54088, 54586, 68689, 66051, 62694, 93469, 90283, 56643, 54734, 70638, 98826, 78194, 48995, 61516, 69333, 81333, 99054, 70926, 87309, 127036, 85536, 80489, 108681, 58382, 63879, 67482, 117508, 98362, 54142, 65301, 66639, 67932, 30157, 75430, 59910]),
  (2902577, [107913, 69531, 71655, 9660, 84160, 106581, 64952, 56691, 84103, 63963, 52930, 74252, 70861, 65972, 88668, 50220, 73578, 48389, 36988, 69341, 79891, 59582, 90744, 65008, 41258, 72752, 90909, 83037, 109817, 89331, 52561, 99255, 106292, 93832, 102206, 55056, 75150, 56513, 91321, 37654]),
  (2889869, [58187, 81121, 81227, 73854, 48994, 65780, 51974, 76836, 93166, 66309, 114411, 39255, 57350, 56412, 75067, 86928, 49216, 43645, 99528, 96045, 76960, 119940, 108477, 84749, 56210, 78089, 68352, 9267, 79470, 58252, 92316, 64527, 57447, 84060, 99504, 44258, 54808, 90304, 89366, 58208]),
  (2883402, [43981, 69876, 97117, 83098, 87606, 55105, 71472, 59798, 66161, 101985, 73986, 100195, 71254, 42752, 82453, 102030, 80676, 99291, 66852, 80937, 57261, 39327, 29611, 56695, 53544, 66949, 57554, 50178, 66361, 112025, 63112, 69115, 67015, 82219, 76472, 90282, 79991, 113802, 97816, 17448]),
  (2865698, [93161, 88423, 67619, 79675, 112251, 72653, 55251, 64201, 63000, 73273, 54073, 63391, 51978, 95654, 45852, 15682, 119839, 96691, 70148, 68268, 95487, 99911, 67069, 51987, 57982, 88103, 4899, 82664, 62635, 81065, 106364, 63116, 63427, 79905, 66449, 54431, 49432, 69567, 87295, 82827]),
  (2788591, [63587, 127880, 80956, 73115, 25596, 84063, 46711, 93759, 80372, 75168, 59728, 35442, 45013, 97976, 52953, 67592, 75317, 81986, 41297, 66121, 12269, 56180, 78583, 58247, 89223, 91320, 105715, 102794, 54507, 74695, 47513, 59392, 35686, 61740, 84142, 80764, 95792, 72930, 72802, 79665]),
  (2945533, [82496, 14306, 72744, 112450, 102958, 90744, 52250, 57228, 40230, 66803, 68650, 76835, 59077, 117759, 93051, 89790, 61625, 79458, 86552, 43277, 77810, 84616, 51802, 54098, 64296, 49343, 119813, 65406, 83443, 51743, 78317, 93830, 36573, 102118, 84693, 57885, 99938, 73560, 54111, 93855]),
  (2861368, [85964, 25645, 89480, 105392, 86051, 86824, 56893, 39738, 50292, 68190, 92488, 71050, 61739, 101941, 96558, 78062, 53817, 86079, 78425, 49840, 53232, 78929, 45653, 53363, 57670, 52724, 118695, 73404, 52170, 36165, 78422, 92413, 51761, 115558, 73429, 79704, 62328, 54620, 65507, 101153])
]
private def row5 : MatrixRow := [
  (2955742, [76970, 75468, 68364, 62544, 62247, 91168, 80525, 92788, 74085, 67565, 71860, 74066, 71722, 73298, 80234, 84349, 68784, 85458, 84110, 79315, 78886, 84476, 57144, 56931, 77880, 67939, 68379, 84248, 77316, 63045, 76233, 63866, 89049, 62778, 52886, 87623, 61878, 78457, 68199, 73609]),
  (2878065, [48161, 63644, 63159, 57419, 98086, 65216, 120474, 95382, 47201, 68914, 90213, 63030, 82502, 83316, 30070, 100896, 82959, 39521, 50959, 30399, 52939, 56461, 120411, 78189, 82106, 46911, 58776, 73059, 83834, 76969, 68124, 33069, 78975, 83629, 59665, 84556, 65996, 79261, 111729, 101885]),
  (2720209, [62931, 81454, 90660, 86592, 76938, 46525, 52588, 58580, 60071, 77732, 97784, 81837, 88617, 36705, 120423, 87584, 91665, 71662, 60985, 52860, 66103, 37978, 35535, 20706, 51125, 79861, 34994, 64283, 67557, 99831, 45119, 41469, 68529, 71660, 84969, 73970, 72647, 99474, 89761, 30445]),
  (2847205, [23303, 58609, 81770, 84895, 74220, 62860, 35777, 43576, 70905, 64896, 52400, 78510, 64504, 50536, 51654, 94390, 60624, 57840, 58347, 59874, 108698, 94134, 78323, 84008, 119581, 82466, 63714, 134796, 52911, 61060, 55838, 109124, 93428, 42253, 89427, 54340, 63914, 82850, 64433, 82417]),
  (3124320, [85508, 71923, 79413, 74555, 76853, 33758, 87053, 64474, 107912, 64400, 88098, 93789, 112453, 82365, 55933, 49012, 83326, 48218, 81744, 105918, 90261, 59032, 58304, 90858, 63876, 98594, 122984, 123553, 99962, 81916, 97803, 49946, 47034, 91780, 54936, 67109, 72907, 92648, 49856, 64256]),
  (2821725, [72907, 88749, 90979, 76500, 65186, 56458, 63727, 52905, 94682, 50082, 95829, 60135, 24746, 75342, 59718, 81875, 28537, 46271, 104480, 93173, 77864, 117329, 101541, 56938, 67786, 72952, 76317, 14090, 94882, 56711, 63666, 51985, 73071, 69364, 114032, 71793, 53985, 89971, 60889, 54278]),
  (2506382, [44916, 70552, 39706, 62522, 19108, 51938, 71795, 56219, 63887, 70967, 61755, 86213, 90594, 73297, 47464, 32453, 90506, 97151, 86340, 70084, 82104, 18981, 80116, 45367, 86991, 33163, 82644, 33756, 60119, 34573, 83942, 111884, 56218, 58064, 63777, 64761, 38128, 71580, 56993, 55754]),
  (3014137, [66362, 81843, 51987, 60455, 123387, 79520, 58484, 61923, 69081, 95308, 81109, 75349, 43370, 104640, 55790, 36837, 119264, 112678, 80970, 100831, 88241, 105786, 61863, 61775, 61557, 87590, 12095, 63804, 62943, 102365, 108229, 74800, 50300, 67903, 85343, 60064, 75556, 49183, 75019, 100533]),
  (2843292, [62519, 110905, 74693, 95156, 25525, 86434, 69962, 87417, 85405, 75468, 50590, 29721, 36322, 99634, 62020, 68828, 98253, 69360, 50338, 71838, 35871, 73492, 79384, 70923, 71857, 80874, 104415, 93930, 43251, 75088, 39213, 67064, 48189, 74787, 68471, 95919, 115399, 58521, 75835, 60421]),
  (2843421, [95118, 42352, 51107, 80155, 97610, 45988, 100380, 87023, 88944, 63040, 47529, 54981, 84065, 25463, 105432, 27343, 55311, 86253, 80088, 72577, 34363, 79127, 75692, 106330, 96261, 89432, 64763, 51251, 61921, 62384, 25557, 85974, 74321, 59144, 60903, 85339, 81697, 86620, 69796, 101787])
]
private def row6 : MatrixRow := [
  (2905305, [78565, 60295, 87882, 63585, 49391, 77735, 81643, 75469, 88830, 75523, 64999, 78911, 75894, 81545, 68621, 79842, 77378, 76732, 73219, 62702, 75483, 92199, 60797, 68832, 72365, 76263, 61383, 67050, 86201, 69657, 64807, 72326, 77323, 63376, 47044, 79264, 88277, 64176, 71926, 67795]),
  (3096846, [57260, 70755, 77822, 72494, 65697, 56351, 35450, 62749, 97375, 42093, 64895, 107975, 112408, 67778, 48899, 60325, 91285, 76573, 72347, 114894, 81414, 60641, 67791, 105817, 78494, 99183, 126210, 74204, 89278, 84714, 87067, 22012, 86746, 93628, 61651, 71513, 76136, 105935, 67767, 101220]),
  (2953905, [84615, 87373, 84108, 88439, 47835, 56191, 74523, 81945, 75987, 53615, 111926, 46383, 47775, 47205, 65863, 82927, 52667, 57035, 100079, 99810, 68318, 124916, 124956, 70190, 57455, 63780, 80365, 41398, 85789, 45173, 110035, 83487, 55299, 73568, 83577, 61321, 66943, 97558, 89130, 24346]),
  (2980535, [19407, 108998, 80162, 81554, 93643, 75064, 64242, 39443, 45749, 73874, 60581, 77791, 84840, 51388, 86172, 83878, 74205, 49069, 67125, 57625, 115200, 106213, 58935, 77065, 128604, 101241, 72938, 94282, 56833, 52669, 76544, 94132, 110245, 65850, 75225, 59126, 70608, 48746, 81584, 59685]),
  (2979357, [115987, 69786, 90073, 25918, 90469, 116073, 68915, 72005, 87551, 62582, 40180, 88228, 86300, 73549, 96094, 64422, 70027, 52234, 29780, 105676, 82535, 61312, 100563, 56352, 55683, 50667, 80122, 87161, 84980, 81039, 57138, 105219, 82114, 82511, 96868, 64133, 36384, 48798, 98042, 61887]),
  (3017206, [75784, 28277, 42908, 117805, 88961, 86846, 72921, 72615, 53504, 72042, 64763, 64155, 37356, 110188, 109795, 92061, 80356, 75199, 98088, 35801, 84651, 83545, 62651, 61657, 49178, 57446, 121660, 90707, 76678, 52670, 85551, 85960, 60549, 123604, 67260, 88278, 77901, 70446, 56137, 81252]),
  (2665911, [75422, 70726, 60772, 78126, 100753, 91278, 94544, 81395, 64656, 47453, 41716, 46843, 99674, 26032, 99577, 17435, 52308, 72090, 98253, 65951, 28993, 77557, 49322, 108040, 79793, 53290, 42737, 61072, 74493, 47168, 23465, 68688, 71888, 54817, 65281, 65524, 74891, 102962, 46050, 84876]),
  (2548043, [51584, 80570, 35911, 70201, 30235, 43184, 87094, 57441, 84670, 69991, 59489, 82933, 78896, 70772, 55667, 44630, 98822, 77588, 76284, 66524, 100129, 8256, 71199, 28951, 82730, 45385, 80810, 31826, 78460, 48570, 82041, 118683, 55018, 55096, 67608, 44781, 52728, 57988, 41566, 73732]),
  (2818364, [80799, 54431, 63633, 57730, 104156, 72366, 43206, 44297, 63118, 86992, 84174, 39591, 37686, 96714, 42186, 30736, 119253, 104789, 63483, 88465, 73298, 99807, 73538, 64092, 67091, 93641, 22539, 73990, 55233, 101437, 99729, 72536, 71326, 57531, 70556, 58489, 59781, 67668, 58981, 99296])
]
private def row7 : MatrixRow := [
  (2934902, [74827, 88733, 75369, 74096, 62793, 72695, 86104, 78766, 72244, 68079, 75762, 66506, 83354, 76543, 75135, 80327, 63397, 79403, 59181, 66969, 82934, 89489, 67487, 70510, 59325, 68244, 68144, 83771, 92879, 85345, 69515, 77697, 67370, 66141, 48784, 85786, 67177, 73034, 51522, 79465]),
  (2784624, [127238, 72072, 42887, 83046, 44194, 92297, 68968, 70228, 37234, 79483, 78831, 112116, 71973, 75631, 62966, 82641, 25287, 48596, 83464, 70867, 90562, 46117, 69701, 89519, 70100, 98747, 56381, 62829, 25055, 86861, 80388, 63886, 88558, 42284, 50846, 51372, 99944, 50037, 61919, 69499]),
  (2941169, [53083, 63360, 49186, 33535, 107778, 63156, 134857, 84041, 46967, 66089, 77941, 59068, 79474, 108645, 45787, 107073, 73546, 71177, 62946, 50188, 68807, 62024, 94518, 89673, 84442, 34368, 78081, 70842, 57879, 80725, 73915, 36610, 75403, 59996, 90976, 72130, 75804, 87267, 110055, 99757]),
  (2808803, [104532, 62991, 64557, 92088, 64950, 90847, 75448, 83478, 44514, 73347, 80598, 95452, 62310, 79535, 59815, 88744, 33888, 45436, 59025, 91123, 88765, 33448, 85525, 81628, 63514, 98730, 52730, 54868, 21602, 85392, 95604, 76317, 77286, 60298, 49072, 53762, 117816, 62733, 40011, 57024]),
  (2950585, [106381, 67227, 82111, 23051, 77332, 108530, 66339, 73931, 105423, 72557, 54402, 92605, 69866, 49224, 95227, 51460, 67509, 56429, 27313, 58050, 57752, 60035, 98463, 65722, 55642, 57848, 80389, 83073, 127553, 74583, 89944, 87856, 99786, 76075, 109016, 71694, 72845, 37189, 98610, 41543]),
  (3109349, [91078, 66883, 83970, 66375, 76491, 23287, 60910, 84229, 110077, 74791, 77559, 90347, 107748, 66790, 61860, 50197, 96649, 61477, 86621, 110251, 109101, 57013, 57982, 88610, 77314, 75584, 109500, 105936, 77884, 54352, 84598, 29799, 65211, 98640, 72143, 66314, 97110, 83979, 59704, 90985]),
  (2841473, [66276, 84868, 102877, 75867, 41343, 56626, 70333, 68635, 102159, 51245, 97033, 60172, 36234, 44664, 70783, 82934, 35608, 55502, 111052, 90187, 76973, 125270, 123455, 63763, 39541, 58114, 75727, 45977, 46351, 44115, 92108, 69086, 66671, 71199, 83742, 58830, 49095, 97396, 82942, 66720]),
  (2875441, [60296, 133785, 66382, 100566, 34148, 97870, 59805, 89070, 81307, 73394, 51731, 36391, 43532, 104991, 62805, 61416, 88808, 79392, 70237, 80260, 29773, 56810, 72251, 76740, 64614, 86704, 87855, 97340, 49306, 61156, 30406, 53766, 64661, 77248, 100466, 98084, 96891, 46493, 81222, 67469])
]
private def row8 : MatrixRow := [
  (2955319, [79226, 83726, 71445, 75389, 66128, 79795, 75166, 74875, 85275, 66697, 68999, 61898, 96491, 89386, 64354, 85122, 63855, 70267, 65969, 83880, 63838, 83030, 63877, 60652, 79254, 57631, 54678, 70950, 83949, 78462, 75117, 81128, 86267, 75903, 59439, 80102, 69193, 74947, 63288, 85671]),
  (3002397, [57256, 66870, 75275, 71403, 100841, 58421, 129202, 100694, 62430, 93933, 94383, 63364, 77247, 97376, 44530, 92474, 93074, 60101, 59996, 26517, 76172, 62750, 113238, 75465, 77768, 50684, 82383, 65086, 76581, 67686, 53413, 22429, 98095, 59687, 83644, 61253, 76198, 77753, 103479, 93246]),
  (2769337, [45302, 72611, 76042, 44735, 105239, 48643, 116555, 102683, 47991, 70052, 63479, 50505, 81406, 84250, 38458, 98674, 83959, 59544, 73280, 25898, 78100, 59724, 102313, 82003, 62715, 38001, 64178, 61351, 61032, 73682, 51768, 19955, 92822, 74984, 82233, 62525, 88268, 48569, 89327, 86481]),
  (2998502, [37915, 78866, 81590, 97241, 92306, 70750, 54516, 44745, 72025, 86348, 92674, 55618, 84804, 30616, 63187, 90450, 75877, 56830, 68242, 62981, 119852, 101673, 67244, 73552, 124327, 66435, 84370, 121194, 59479, 80282, 61548, 113828, 62709, 49586, 93051, 55036, 79432, 45412, 64401, 77510]),
  (2878920, [92894, 63276, 103576, 7767, 81007, 116038, 64540, 66938, 83044, 76236, 60836, 97122, 53079, 55846, 97639, 49067, 64274, 47315, 23069, 88016, 78626, 59965, 94458, 67666, 53654, 51009, 96516, 72012, 90511, 78870, 52755, 91143, 94297, 89056, 71242, 84206, 57109, 39655, 95363, 69228]),
  (3023986, [63696, 66942, 82424, 55038, 77734, 22176, 73230, 80672, 91268, 71506, 71757, 106393, 102776, 71656, 65272, 54030, 86815, 62368, 65951, 127742, 80307, 68764, 45253, 105054, 61846, 95016, 116070, 82557, 82107, 53567, 99090, 32460, 80980, 95411, 76202, 62850, 93008, 72565, 35784, 85649]),
  (2861906, [69652, 84091, 84367, 65161, 103106, 79238, 59557, 48389, 79398, 87868, 65374, 73839, 36250, 87108, 46033, 30766, 110061, 111388, 77786, 74090, 75340, 101577, 46191, 88412, 38422, 90428, 19948, 55682, 66105, 87823, 107764, 66626, 70986, 58555, 72390, 47007, 45386, 58521, 91833, 99388])
]
private def row9 : MatrixRow := [
  (2899399, [67691, 78895, 71049, 65413, 68430, 81717, 70871, 76726, 88926, 67496, 87011, 76941, 83561, 66699, 63506, 85225, 63972, 76721, 73409, 67698, 74954, 79826, 55073, 53934, 64941, 63423, 54290, 70672, 86220, 67606, 73353, 76771, 76557, 64820, 58940, 84843, 87277, 69544, 60397, 94001]),
  (2854848, [121263, 69081, 50590, 82453, 52429, 95400, 67515, 80713, 41961, 85409, 86176, 96947, 69958, 71439, 62981, 89795, 18322, 86093, 76695, 58948, 91807, 28967, 93108, 93585, 76563, 114108, 46679, 71731, 31350, 83525, 90843, 68691, 88186, 65799, 57277, 36261, 82519, 63558, 41287, 64836]),
  (2738510, [60666, 87080, 86270, 70938, 52533, 60433, 71291, 83832, 97708, 40458, 84403, 54396, 42847, 62107, 84867, 75772, 41046, 35654, 82424, 86683, 97484, 120670, 97252, 84189, 58280, 54892, 63417, 16414, 59292, 56626, 98568, 62991, 34809, 64859, 93006, 62388, 60602, 93192, 60137, 38034]),
  (2695037, [51977, 50114, 109298, 91111, 56687, 37995, 65534, 73867, 43240, 74714, 77524, 83274, 72681, 44015, 96296, 106867, 77505, 87381, 53062, 94303, 41513, 47077, 36996, 40645, 39641, 64639, 34503, 82915, 59756, 95244, 49835, 45440, 86976, 79376, 100962, 88700, 46673, 92979, 80065, 33657]),
  (2893197, [39605, 83726, 86769, 85129, 84370, 71829, 56176, 39069, 47918, 65168, 81856, 73706, 85353, 35845, 57809, 90165, 83868, 67707, 63045, 57081, 90926, 113730, 57059, 86278, 137637, 77034, 91252, 104949, 59640, 78580, 60824, 95112, 81583, 47791, 88768, 60144, 50207, 43625, 50824, 61040]),
  (2833213, [55507, 49264, 58615, 71529, 100656, 75743, 98556, 73534, 77372, 73692, 56056, 61004, 72910, 42189, 116016, 32334, 58695, 59785, 95322, 71211, 9813, 63458, 82937, 112618, 90999, 90342, 40246, 73235, 80509, 62917, 49339, 87347, 61497, 61641, 56972, 100614, 68632, 103323, 50225, 86559])
]
private def row10 : MatrixRow := [
  (2999904, [78311, 74283, 81962, 70695, 52860, 81782, 84699, 76186, 70866, 71881, 78783, 47977, 87371, 80013, 79361, 84364, 76719, 78010, 69372, 72330, 92778, 84844, 60011, 76830, 72415, 68468, 62795, 73526, 91403, 82102, 74499, 77916, 72897, 72245, 62297, 86072, 77601, 78899, 58149, 76332]),
  (3013599, [62197, 62218, 89746, 69527, 65762, 34235, 64631, 59160, 100370, 64413, 71722, 121608, 107365, 74888, 51384, 47871, 90839, 41802, 85482, 104197, 73381, 71090, 70296, 95392, 55236, 106670, 121357, 102699, 95048, 72698, 88413, 26144, 76417, 81311, 43029, 78356, 68588, 92387, 39698, 85972]),
  (2839421, [61370, 86096, 64504, 64012, 54146, 63873, 56112, 67104, 118202, 43744, 92744, 75060, 49984, 53225, 89050, 92278, 46617, 71310, 88555, 64264, 75336, 118306, 114659, 84385, 72486, 56191, 73719, 13743, 73390, 62423, 106223, 46859, 44972, 66185, 105750, 74342, 57154, 78948, 66054, 46046]),
  (2840146, [67873, 58184, 95950, 77531, 78252, 43226, 86027, 59484, 62432, 81250, 112199, 88904, 85867, 56167, 89417, 89190, 80846, 89101, 49678, 65784, 45682, 48876, 25683, 38647, 50902, 69451, 46235, 80278, 30918, 87328, 73767, 67140, 61254, 100315, 100542, 106157, 58271, 110725, 99773, 20840]),
  (2982147, [90818, 40176, 60674, 101041, 113744, 83733, 52009, 55165, 39796, 63140, 71466, 76555, 51612, 113173, 104359, 97813, 71566, 97017, 93674, 39919, 57735, 81472, 59270, 53864, 60478, 57654, 121694, 70430, 92125, 38857, 76719, 86044, 54730, 106387, 59968, 65622, 97443, 67560, 69906, 86739])
]
private def row11 : MatrixRow := [
  (2863320, [72598, 74081, 84700, 66228, 56126, 77257, 57915, 76958, 67375, 59488, 75802, 78207, 87907, 70458, 69321, 75009, 66234, 80576, 65535, 61331, 63976, 91404, 56616, 69111, 69723, 53859, 64150, 61197, 64136, 80886, 67611, 75357, 89376, 84322, 59916, 76370, 84545, 71294, 66607, 89758]),
  (2961485, [138136, 85623, 45090, 91909, 53268, 77905, 76658, 61609, 58948, 122554, 83306, 102378, 80619, 80318, 68401, 112731, 38750, 86080, 73102, 86169, 74844, 48826, 81438, 100736, 64523, 97014, 56487, 56618, 57329, 71849, 70316, 68224, 93243, 51468, 46388, 14354, 88908, 61897, 73537, 59932]),
  (2811034, [49695, 60028, 70574, 43607, 92744, 48735, 113211, 77882, 39510, 65375, 88499, 42914, 68095, 95700, 53154, 116472, 81777, 60941, 70530, 47352, 63442, 41540, 102615, 100521, 93627, 29188, 64171, 70247, 85292, 83206, 68604, 18741, 72093, 67483, 62829, 82186, 62587, 48459, 106102, 101306]),
  (2990429, [78975, 53947, 86877, 20529, 67086, 117651, 72356, 94834, 81281, 69378, 62062, 79387, 72343, 80403, 102134, 65721, 66972, 35814, 27534, 92447, 84203, 45223, 82731, 73444, 43170, 76547, 83995, 72729, 112343, 84722, 65137, 118463, 101963, 84448, 111225, 43858, 65089, 57058, 95017, 61333])
]
private def row12 : MatrixRow := [
  (2945882, [78929, 76254, 73445, 78336, 69794, 64932, 70715, 65627, 75298, 58378, 74470, 61347, 81450, 81157, 65529, 81278, 58051, 79624, 67045, 65322, 82464, 75176, 80839, 79735, 65559, 61533, 59505, 86776, 83767, 90582, 74220, 87944, 69502, 77036, 48516, 96036, 71166, 80783, 69579, 78183]),
  (2833887, [122049, 78503, 44674, 61146, 43419, 92504, 49991, 84704, 18597, 117082, 93618, 106849, 72952, 79807, 76653, 70397, 31517, 44466, 107313, 65047, 85001, 44650, 87454, 96009, 84525, 95422, 48385, 66304, 50222, 87704, 63988, 54912, 82698, 66984, 53231, 66541, 77359, 59683, 54645, 46882]),
  (2983964, [31826, 76347, 85784, 93625, 80908, 69347, 88548, 58667, 65889, 95262, 30082, 76214, 69286, 55424, 74223, 79061, 45152, 66398, 50041, 62919, 116257, 103917, 54078, 78972, 130570, 92941, 81505, 117309, 58237, 44719, 102124, 101603, 89819, 56489, 78324, 60597, 64065, 60998, 87403, 49034])
]
private def row13 : MatrixRow := [
  (2953408, [73610, 73548, 59864, 68416, 72352, 79544, 64794, 96621, 95799, 71186, 70293, 76854, 73158, 72819, 67584, 82745, 54647, 79582, 77499, 74885, 74590, 77672, 56097, 56627, 77928, 61334, 63797, 83184, 78032, 79880, 73899, 75809, 81875, 69872, 72091, 93753, 66496, 66610, 68460, 89602]),
  (2814181, [52620, 74143, 93611, 77753, 90560, 48768, 58920, 68432, 59211, 77102, 75586, 102793, 79268, 45843, 84026, 103039, 72460, 98265, 40902, 72755, 64467, 39386, 34628, 52390, 44993, 69620, 56047, 53621, 60270, 105310, 61575, 72088, 55183, 68451, 84084, 93612, 75208, 125271, 100455, 21465])
]
private def row14 : MatrixRow := [
  (2926606, [69961, 64378, 73588, 71460, 60995, 82577, 71812, 91016, 94193, 73654, 68887, 61980, 86655, 71557, 62110, 74549, 72903, 79346, 95025, 58637, 84624, 79761, 64364, 60343, 60645, 59413, 68335, 79118, 74595, 81475, 73457, 83439, 80937, 70119, 58993, 85132, 72856, 76505, 60098, 67114])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private def certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private def cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private def packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 71971 (40 * (71971 * 71971))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 71971 (40 * (71971 * 71971)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private def packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 71971 (40 * (71971 * 71971))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 71971 (40 * (71971 * 71971)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private def packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 71971 (40 * (71971 * 71971))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 71971 (40 * (71971 * 71971)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x013eef6 : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x013eef6 : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 : ℝ)
    (hX : ∀ k, 0 ≤ X k) (hV : V = V2 + V3 + V4 + V5 + V6 + V7 + V8 + V9 + V10 + V11)
    (h2 : V2 ≤ 20000 * (2 * A 2 ^ 2 + X 2) + 5000 * B 2)
    (h3 : V3 ≤ 20000 * (2 * A 3 ^ 2 + X 3) + 5000 * B 3)
    (h4 : V4 ≤ 20000 * (2 * A 4 ^ 2 + X 4) + 5000 * B 4)
    (h5 : V5 ≤ 20000 * (2 * A 5 ^ 2 + X 5) + 5000 * B 5)
    (h6 : V6 ≤ 20000 * (2 * A 6 ^ 2 + X 6) + 5000 * B 6)
    (h7 : V7 ≤ 20000 * (2 * A 7 ^ 2 + X 7) + 5000 * B 7)
    (h8 : V8 ≤ 20000 * (2 * A 8 ^ 2 + X 8) + 5000 * B 8)
    (h9 : V9 ≤ 20000 * (2 * A 9 ^ 2 + X 9) + 5000 * B 9)
    (h10 : V10 ≤ 20000 * (2 * A 10 ^ 2 + X 10) + 5000 * B 10)
    (h11 : V11 ≤ 20000 * (2 * A 11 ^ 2 + X 11) + 5000 * B 11) :
    ∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * B k + (getDNat wK k : ℝ) * A k ^ 2) + V ≤
      ∑ k ∈ Finset.range 12, 20000 * (B k + 2 * A k ^ 2 + X k) := by
  have b0 : getDNat bK 0 = 20000 := by decide
  have c0 : getDNat wK 0 = 40000 := by decide
  have b1 : getDNat bK 1 = 20000 := by decide
  have c1 : getDNat wK 1 = 40000 := by decide
  have b2 : getDNat bK 2 = 15000 := by decide
  have c2 : getDNat wK 2 = 0 := by decide
  have b3 : getDNat bK 3 = 15000 := by decide
  have c3 : getDNat wK 3 = 0 := by decide
  have b4 : getDNat bK 4 = 15000 := by decide
  have c4 : getDNat wK 4 = 0 := by decide
  have b5 : getDNat bK 5 = 15000 := by decide
  have c5 : getDNat wK 5 = 0 := by decide
  have b6 : getDNat bK 6 = 15000 := by decide
  have c6 : getDNat wK 6 = 0 := by decide
  have b7 : getDNat bK 7 = 15000 := by decide
  have c7 : getDNat wK 7 = 0 := by decide
  have b8 : getDNat bK 8 = 15000 := by decide
  have c8 : getDNat wK 8 = 0 := by decide
  have b9 : getDNat bK 9 = 15000 := by decide
  have c9 : getDNat wK 9 = 0 := by decide
  have b10 : getDNat bK 10 = 15000 := by decide
  have c10 : getDNat wK 10 = 0 := by decide
  have b11 : getDNat bK 11 = 15000 := by decide
  have c11 : getDNat wK 11 = 0 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, b0, c0, b1, c1, b2, c2, b3, c3, b4, c4, b5, c5, b6, c6, b7, c7, b8, c8, b9, c9, b10, c10, b11, c11]
  push_cast
  linarith [hX 0, hX 1]

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x013eef6 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x013eef6 : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x013eef6 : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x013eef6 : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 71971 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with ((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he
    · exact shiftHits_mem points E2 I2 5 w2 index2 e he
    · exact shiftHits_mem points E3 I3 6 w3 index3 e he
    · exact shiftHits_mem points E4 I4 7 w4 index4 e he
    · exact shiftHits_mem points E5 I5 8 w5 index5 e he
    · exact shiftHits_mem points E6 I6 9 w6 index6 e he
    · exact shiftHits_mem points E7 I7 10 w7 index7 e he
    · exact shiftHits_mem points E8 I8 11 w8 index8 e he
    · exact shiftHits_mem points E9 I9 12 w9 index9 e he
    · exact shiftHits_mem points E10 I10 13 w10 index10 e he
    · exact shiftHits_mem points E11 I11 14 w11 index11 e he
  have s2 := shiftHits_le points E2 I2 5 A2 B2 w2 _ hvalid (by decide) index2 lengths2 dominant2 ψ hsupport
  have s3 := shiftHits_le points E3 I3 6 A3 B3 w3 _ hvalid (by decide) index3 lengths3 dominant3 ψ hsupport
  have s4 := shiftHits_le points E4 I4 7 A4 B4 w4 _ hvalid (by decide) index4 lengths4 dominant4 ψ hsupport
  have s5 := shiftHits_le points E5 I5 8 A5 B5 w5 _ hvalid (by decide) index5 lengths5 dominant5 ψ hsupport
  have s6 := shiftHits_le points E6 I6 9 A6 B6 w6 _ hvalid (by decide) index6 lengths6 dominant6 ψ hsupport
  have s7 := shiftHits_le points E7 I7 10 A7 B7 w7 _ hvalid (by decide) index7 lengths7 dominant7 ψ hsupport
  have s8 := shiftHits_le points E8 I8 11 A8 B8 w8 _ hvalid (by decide) index8 lengths8 dominant8 ψ hsupport
  have s9 := shiftHits_le points E9 I9 12 A9 B9 w9 _ hvalid (by decide) index9 lengths9 dominant9 ψ hsupport
  have s10 := shiftHits_le points E10 I10 13 A10 B10 w10 _ hvalid (by decide) index10 lengths10 dominant10 ψ hsupport
  have s11 := shiftHits_le points E11 I11 14 A11 B11 w11 _ hvalid (by decide) index11 lengths11 dominant11 ψ hsupport
  refine combine (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _ _ _ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask13EEF6

end PuritySupport15

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro ψ hψ ⟨m, hm, hmask⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact PuritySupport15.Mask11EFDD.bound ψ hψ hmask
  · exact PuritySupport15.Mask13ADFE.bound ψ hψ hmask
  · exact PuritySupport15.Mask13AFCF.bound ψ hψ hmask
  · exact PuritySupport15.Mask13BEFC.bound ψ hψ hmask
  · exact PuritySupport15.Mask13BFCE.bound ψ hψ hmask
  · exact PuritySupport15.Mask13EEF6.bound ψ hψ hmask
