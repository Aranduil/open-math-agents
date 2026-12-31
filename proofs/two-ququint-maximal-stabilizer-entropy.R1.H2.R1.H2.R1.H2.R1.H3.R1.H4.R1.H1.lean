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
which then has an exact integer sum-of-squares certificate. To keep the check small, pairs whose coefficient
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

namespace Mask03BDEF

private def points : List Nat := [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 40000, 40000, 40000, 40000, 40000, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 20000, 20000, 20000, 20000, 20000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 2, 3, 5, 6, 7, 15, 16, 17]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (12, 0), (13, 1), (14, 2)]
private def A7 : List (List Int) := [
  [3372, -262], [-318, 926], [-5040, -5623], [1674, 597],
  [-2101, 16537, -8093], [6387, -17485, -1960], [9724, 4829, -4531, 5231, 17421], [-1687, 2457],
  [-1996, -3858], [-3532, 8337, -11248], [], [-3241, -2802],
  [-6841, -2328], [-2540, -937], [4821, -13126, -1355], [11677, 5334, -3755, 7120, 16250],
  [-244, 6274, -9639, 18417], [-1815, -2779], [-4815, 8104, -12650], [-3445, 8356, 13410],
  [], [], [1126, 856], [513, -27],
  [13738, 5580, -3582, 4715, 18171], [3006, 6563, -11355, 14769], [14573, -4259, -9185], [-4354, 8049, -12396],
  [-3321, 7774, 11675], [5700, 7066], [], [],
  [], [-91, -308], [1920, 7876, -13097, 20085], [16338, -4619, -8605],
  [-3088, 19394, -10135], [-2387, 5637, 8603], [6090, 7437], [-673, 1001],
  [], [], [], [],
  [], [], [-670, -904], [],
  [-33, -2346], [-5728, 926, -1141], [], [],
  [], [], [], [1161, 1095],
  [], [-190, -3871], [-9249, 1809, -1163], [6789, -3135],
  [], [], [], [],
  [], [], [], [-444, 777, 302],
  [8640, -4693], [], [], [],
  [], [], [], [],
  [], [-1576, 8101, -4520], [3705, -10042, -1150], [13517, 5015, -1526, 5029, 11771],
  [], [], [], [],
  [], [], [], [],
  [-69, 650, -1543, -484, 4325], [-1261, 4136, -5871, 13697], [], [],
  [], [], [], [],
  [], [], [], [5957, -1857, -3140]]
private def B7 : List (List Int) := [
  [], [], [], [2032, 17936, -13934, -3032, -24844],
  [], [], [], [-6946, -3939, -2606, 9001, 19826, -10889],
  [-608, -16579, 16691, -13188], [-15546, 11545, -12296], [-11748, 10822, -17786, 16598, 3101, -4082, -9936], [],
  [], [], [], [],
  [], [-2917, 4020, -13033, 1295, -22224], [-13583, -7166, -2682, 8741, 17546, -9894], [1001, -12461, 12023, -11400],
  [1093, 12659, -6411, -2792, -18966], [-13538, 8917, -12666, 13806, 1706, -1533, -4669], [], [],
  [], [], [], [-8112, -5505, 19032],
  [-2964, 3169, -13011, 1012, -20206], [-10061, -10552, -3152, 8793, 18750, -7731], [], [-832, 12691, -7840, 31, -18724],
  [-10170, 11326, -19478, 17274, 3084, -5398, -14193], [], [], [],
  [], [-15970, 13322, -13545], [-7948, -5222, 18270], [-2853, 4948, -11240, 1558, -23539],
  [15044, -3914, -9388], [-4551, -17401, -9265], [4007, 1317], [4013, -8784],
  [], [], [], [],
  [], [], [-7267, 12496], [16504, -4698, -10610],
  [-2546, -16052, -6220], [5293, 1799], [-6730, 8101, -21706, 14094, 9430, -7037, -12690], [],
  [], [], [], [],
  [5563, -12219], [-5991, 10845], [15673, -2707, -9837], [-2274, -14399, -5701],
  [2088, 16341, -11977, -3545, -23593], [-18095, 14628, -11010, 18571, -5232, -463, -8420], [], [],
  [], [], [], [],
  [], [], [-8658, -12914, -3623, 8961, 17496, -7179], [-644, -15912, 15967, -12451],
  [-15049, 13095, -13100], [], [], [],
  [], [], [], [],
  [-3395, 5225, -12769, 1721, -25784], [-9288, -5402, -3328, 10886, 18533, -13198], [769, -16417, 15684, -13971], [-8763, 9827, -16997, 17101, -621, -3087, -11643],
  [], [], [], [],
  [], [], [-7846, -5384, 18539], [-2194, 4898, -10038, 2189, -22106],
  [-13225, -4896, -2727, 9276, 16329, -12339], [325, 16669, -10512, -1127, -23276], [-13944, 9938, -13627, 12008, 5556, -4199, -6915], []]
private def w7 : List Nat := [44427, 71353, 88646, 62521, 86341, 92032, 87522, 86394, 82669, 83266, 0, 44082, 85344, 90942, 89662, 74964, 88747, 84943, 71294, 85383, 0, 0, 44899, 62507, 89853, 84898, 86769, 85213, 79739, 80320, 0, 0, 0, 44994, 83302, 100321, 83330, 83624, 94167, 84153, 0, 0, 0, 0, 45000, 65990, 70734, 85359, 76240, 96536, 0, 0, 0, 0, 0, 44872, 64700, 86068, 77355, 86052, 0, 0, 0, 0, 0, 0, 45000, 91474, 79601, 84438, 0, 0, 0, 0, 0, 0, 0, 40571, 69195, 54721, 0, 0, 0, 0, 0, 0, 0, 0, 43911, 71989, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42559]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 7 = true := by decide
private theorem fast7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.fastRow E7 (SevenPointCertificate.resZ E7 A7 B7 w7)) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7 fast7

/-! Shift 11. -/
private def E8 : List Nat := [0, 1, 2, 5, 6, 15, 16, 17]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (4, 13), (5, 14), (12, 1), (13, 2), (14, 3)]
private def A8 : List (List Int) := [
  [], [], [3212, -11806], [7399, -2003],
  [-18, -8849, 20266], [], [673, 12302], [-835, -14197, -21017],
  [], [-51, -871], [], [516, -9116, 18963],
  [2507, -18711, 9767, 13906], [855, 6934], [-532, -6175, -10004], [-2602, -677],
  [], [], [], [900, -14807, 8833, 10329],
  [6627, -2286], [-1039, -13362, -19161], [-343, -177], [],
  [], [], [], [],
  [], [], [981, -1434], [15027, -5534],
  [], [], [], [],
  [], [3931, -5646], [5748, -1871], [],
  [], [], [], [],
  [], [-1029, 682], [-23, -6417, 13675], [895, -18581, 9281, 12964],
  [], [], [], [],
  [], [], [61, -3314, 2773, 2031], [6608, -2432],
  [], [], [], [],
  [], [], [], []]
private def B8 : List (List Int) := [
  [], [], [], [],
  [], [25547, 15686, 5731, 4688, -8122], [-4645, -6262, -18604], [],
  [-9338, 21085, 14067, -7854, -1625], [], [], [],
  [], [-21511, 9724, 1561, 6427], [19884, 14737, 4930, 7029, -4409], [-5177, -8184, -22661],
  [-4971, -1413], [-8619, 19088, 16010, -10795, 1898], [], [],
  [], [-13197, 7327], [-23354, 10524, 937, 6864], [25861, 12872, 5431, -319, -11880],
  [-10319, 16915], [9143, -9187], [], [],
  [], [], [], [],
  [], [-6504, 10025], [9654, -10022], [-9580, 22580, 17264, -11292, -764],
  [], [], [], [],
  [], [], [], [21311, 10068, 4369, -1619, -10980],
  [-2088, -5703, -16980], [], [], [],
  [], [], [], [-23234, 11413, 1164, 6060],
  [24801, 9306, 4885, -5492, -15139], [-7289, 17724, 12351, -7463, -2364], [], [],
  [], [], [], [-14084, 11859],
  [-19111, 9525, 902, 4942], [-3617, -32], [-9501, 20487, 14909, -9684, 1043], []]
private def w8 : List Nat := [45000, 80300, 111179, 97431, 95548, 69025, 92065, 87800, 0, 44961, 79245, 89450, 80600, 87507, 77788, 89273, 0, 0, 45000, 99759, 107859, 81268, 84784, 69739, 0, 0, 0, 45000, 68611, 85110, 84440, 90227, 0, 0, 0, 0, 45000, 101372, 68926, 95940, 0, 0, 0, 0, 0, 44923, 79534, 89331, 0, 0, 0, 0, 0, 0, 43859, 76163, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 5 = true := by decide
private theorem fast8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.fastRow E8 (SevenPointCertificate.resZ E8 A8 B8 w8)) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8 fast8

/-! Shift 12. -/
private def E9 : List Nat := [0, 1, 3, 5, 8, 15, 16]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (3, 8), (4, 14), (7, 12), (12, 2), (13, 3)]
private def A9 : List (List Int) := [
  [], [-1862, 5607], [], [-4874, -4860],
  [10090, -13229], [], [15123, -22341], [],
  [], [], [-8754, 5044, 18359], [],
  [11207, -16231], [], [], [],
  [-158, 903], [10377, -13650], [-10519, 5847, 21876], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [-1001, -314], [-11870, 6531, 24580], [], [],
  [], [], [], [],
  []]
private def B9 : List (List Int) := [
  [], [], [26361, 3747, -15933], [],
  [], [6120, -1115, -26844], [], [2947, 21019],
  [], [], [], [],
  [9362, 2707], [6784, -1334, -29753], [], [21737, 3092, -13183],
  [], [], [], [-15274, -16790],
  [19478, -1564], [21500, 3579], [], [14419, -6211],
  [], [26461, 3251, -15940], [], [],
  [], [15904, -8393], [15882, 2667], [],
  [], [], [], [],
  [], [], [6403, -819, -28069], [19743, -1447],
  [], [], [], [],
  [], [13058, 3682], [-15224, -16671], [1267, 10584],
  []]
private def w9 : List Nat := [45000, 95730, 71859, 93877, 106158, 82035, 83608, 0, 45000, 87207, 98042, 103831, 95798, 73347, 0, 0, 44957, 92974, 75861, 94240, 100908, 0, 0, 0, 45000, 71758, 78523, 110796, 0, 0, 0, 0, 45000, 100406, 94515, 0, 0, 0, 0, 0, 44944, 74931, 0, 0, 0, 0, 0, 0, 45000]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 3 = true := by decide
private theorem fast9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.fastRow E9 (SevenPointCertificate.resZ E9 A9 B9 w9)) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9 fast9

/-! Shift 13. -/
private def E10 : List Nat := [0, 2, 3, 7, 8, 15, 17]
private def I10 : List (Nat × Nat) := [(0, 11), (2, 8), (3, 9), (6, 12), (7, 13), (12, 3), (14, 0)]
private def A10 : List (List Int) := [
  [-434, -211], [], [], [-15693, 4498],
  [], [-10627, 6304], [-1941, -4103], [],
  [], [-633, -2332], [6930, -941], [9817, 18886, 6549],
  [-2998, -6332], [], [], [],
  [], [10885, 21423, 7266], [], [],
  [-15510, 9246], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [4605, 9459, 3045], [-10805, 3076], [], [],
  [], [], [], [],
  [-201, 20]]
private def B10 : List (List Int) := [
  [], [], [-14454, -15783, -19015], [],
  [], [26160, -7757, -6904], [19845, -998, 15010], [-13905, -15469, -18622],
  [], [], [], [],
  [-11168, -21048], [25148, -7981, -6698], [], [9807, -23381],
  [], [], [], [17632, -776, 13562],
  [], [], [-19421, 12097], [],
  [], [], [], [],
  [], [], [-16903, 11384], [8772, -20912],
  [], [], [], [],
  [], [], [19187, -1358, 13696], [-11317, -20421],
  [], [], [], [],
  [], [27440, -7882, -7233], [], [-14531, -15837, -19072],
  []]
private def w10 : List Nat := [44988, 81029, 79020, 106674, 120000, 72757, 87963, 0, 45000, 87565, 91378, 95202, 89157, 82950, 0, 0, 45000, 88488, 99234, 95229, 103697, 0, 0, 0, 45000, 94287, 92121, 76630, 0, 0, 0, 0, 45000, 92745, 120000, 0, 0, 0, 0, 0, 39002, 72404, 0, 0, 0, 0, 0, 0, 44997]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 3 = true := by decide
private theorem fast10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.fastRow E10 (SevenPointCertificate.resZ E10 A10 B10 w10)) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10 fast10

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 3, 6, 7, 8, 16, 17]
private def I11 : List (Nat × Nat) := [(1, 8), (2, 9), (3, 10), (5, 12), (6, 13), (7, 14), (13, 0), (14, 1)]
private def A11 : List (List Int) := [
  [], [], [-185, -9301], [1973, 1643],
  [6813, -17089, -6673], [-16536, 14866, 15666, 9958], [], [4083, -3196],
  [], [-51, 2417], [], [6467, -16171, -6546],
  [-14598, 13296, 13414, 7972], [-3982, 7930], [9912, -7584], [-5345, -3497],
  [], [], [], [-14300, 13046, 13052, 7594],
  [-3308, 8014], [], [-8451, -6039], [],
  [], [], [], [],
  [], [-9419, -3755], [], [8974, 1540],
  [], [], [], [],
  [3223, 1616], [], [4720, 773], [-3761, 671],
  [], [], [], [],
  [], [], [-6688, 2335], [],
  [], [], [], [],
  [], [], [980, 541], [4727, -13475, -4886],
  [], [], [], [],
  [], [], [], [-4927, 4335, 4368, 2217]]
private def B11 : List (List Int) := [
  [], [], [], [],
  [], [], [-1301, -8551, -18684, -18681], [19218, 13846, 8782],
  [14114, 13657, -190, 4111, -18213], [], [], [],
  [], [], [3519, -296, -22545], [-3706, -12073, -13583, -19470],
  [-13446, -2671], [14934, 12529, 88, -4287, -25159], [], [],
  [], [], [], [5171, -2, -23511],
  [-4763, 12444, 22230], [5547, 4397], [], [],
  [], [], [], [],
  [417, 6335], [-3573, 8508, 15052], [7110, 6110], [17184, 16556, -2360, -2482, -17543],
  [], [], [], [],
  [], [246, 12399], [-5293, 12921, 23164], [-13481, -2738],
  [10281, 6200, 3747, -3566, -31755], [], [], [],
  [], [], [], [-646, -9456, -18660, -19637],
  [19530, 13915, 8954], [], [], [],
  [], [], [], [4531, 2817, -24488],
  [913, -5152, -18004, -14937], [17095, 12089, 7704], [14330, 12418, 698, -1078, -24293], []]
private def w11 : List Nat := [45000, 83281, 106276, 86084, 98834, 78047, 81355, 86747, 0, 44707, 68431, 100185, 72743, 108372, 86174, 81806, 0, 0, 45000, 89862, 111846, 83423, 114605, 91024, 0, 0, 0, 45000, 75556, 105396, 78817, 84447, 0, 0, 0, 0, 44348, 61036, 86094, 90537, 0, 0, 0, 0, 0, 45000, 117490, 95113, 0, 0, 0, 0, 0, 0, 44937, 61042, 0, 0, 0, 0, 0, 0, 0, 41644]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 5 = true := by decide
private theorem fast11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.fastRow E11 (SevenPointCertificate.resZ E11 A11 B11 w11)) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11 fast11

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2469245, [55641, 88695, 56717, 72472, 65934, 59678, 64124, 48337, 65259, 48710, 60473, 58437, 71409, 70313, 67140, 60736, 59383, 58868, 35473, 65621, 53180, 67168, 61578, 53857, 64458, 52760, 75433, 64259, 61985, 51932, 59441, 70686, 70227, 47337, 50235, 66568, 49765, 68160, 82557, 64239]),
  (2632926, [58738, 78857, 118441, 89757, 73150, 49764, 89087, 22097, 64024, 56546, 46945, 49203, 68849, 86573, 35170, 56731, 63256, 63410, 74996, 57520, 90664, 66479, 54502, 69407, 64953, 96628, 60907, 87156, 102688, 60307, 61031, 69018, 65462, 64809, 51061, 26635, 85809, 58903, 17461, 75932]),
  (2689270, [75641, 62850, 74682, 66384, 68557, 119870, 40782, 81918, 58738, 93020, 49399, 100757, 71779, 76861, 68243, 67929, 32973, 47984, 55362, 88522, 78562, 101029, 56047, 49672, 84146, 81423, 78332, 77548, 16633, 30246, 69332, 58337, 23592, 70886, 75823, 70387, 77135, 59601, 58802, 69486]),
  (2626161, [74303, 61166, 75695, 78959, 55638, 98606, 33594, 73370, 48252, 90827, 27486, 87162, 65525, 83159, 64489, 86748, 50923, 68621, 63656, 68458, 73068, 100101, 47313, 62508, 99882, 48205, 78101, 69228, 10533, 35527, 71467, 70378, 17332, 70296, 79949, 58813, 85275, 60336, 65659, 65553]),
  (2171199, [46805, 67164, 46319, 61372, 81673, 57081, 19835, 70786, 75846, 79508, 91882, 76656, 79240, 59722, 47750, 6830, 86915, 48080, 66494, 38251, 63847, 49934, 68429, 24703, 44581, 44886, 43703, 39285, 71808, 37169, 43917, 21598, 32459, 68793, 63158, 14273, 56103, 44445, 66727, 63172]),
  (2544942, [43613, 34090, 56403, 65245, 105930, 35834, 84238, 63999, 50346, 72724, 85291, 68209, 68029, 70823, 64746, 95255, 89846, 58600, 39906, 47352, 58942, 74059, 43238, 94268, 45650, 74809, 40227, 76117, 56008, 90493, 67899, 48768, 26599, 12665, 104891, 72534, 51788, 87323, 65436, 52749]),
  (2418939, [46256, 19235, 48524, 94252, 26849, 42123, 33543, 58453, 60477, 88117, 40632, 84292, 62000, 50850, 93024, 64028, 63921, 66823, 23356, 61604, 51277, 29255, 72117, 38376, 57649, 92901, 49171, 87744, 79093, 82962, 80358, 68568, 66890, 91572, 29988, 75174, 72649, 78101, 59469, 27266]),
  (2411089, [47254, 50017, 52849, 46040, 47163, 48088, 87593, 107124, 63334, 71892, 34173, 37463, 47728, 53956, 46112, 35513, 24202, 62278, 70059, 43107, 54085, 125036, 68001, 83503, 61342, 66130, 60091, 42390, 69626, 98707, 41578, 50416, 55748, 72820, 28530, 51630, 57773, 89831, 85503, 72404]),
  (2666396, [58932, 70879, 90212, 49779, 68509, 76518, 48057, 106943, 85246, 74938, 42306, 66632, 45376, 21037, 98025, 67759, 76711, 69306, 70914, 38157, 75938, 61165, 62449, 84098, 51395, 46741, 59985, 62522, 92839, 32591, 85865, 70557, 115105, 27454, 74382, 70230, 82530, 44025, 71506, 68783]),
  (2362805, [69817, 41257, 45210, 27767, 55518, 61613, 57677, 14751, 44896, 33460, 58683, 47878, 38379, 41872, 46390, 73431, 73193, 86664, 56721, 73029, 63380, 93822, 98858, 49669, 42636, 102563, 48312, 39015, 58303, 45148, 61993, 85292, 59841, 77783, 90483, 69094, 68281, 6981, 91535, 61610]),
  (2431297, [47613, 99023, 87314, 50836, 60522, 70860, 36888, 53596, 39363, 67549, 73572, 62861, 43904, 58101, 35243, 59216, 83325, 53094, 99434, 63867, 29677, 40087, 84983, 93836, 81757, 64312, 37316, 62684, 36764, 74572, 39160, 62616, 60381, 57415, 32332, 127967, 44169, 56948, 40180, 57960]),
  (2463938, [88665, 59502, 37485, 44422, 69981, 59494, 41386, 71404, 56512, 79006, 54751, 27021, 62667, 109430, 52361, 77773, 49872, 52235, 41298, 104597, 77436, 43855, 68701, 54456, 48514, 25768, 63614, 26259, 69153, 82305, 61055, 48438, 105956, 71451, 85391, 67237, 77282, 69377, 22690, 55138]),
  (2719977, [58949, 79577, 79981, 46097, 52694, 78842, 56792, 107287, 89253, 79869, 59369, 64033, 69966, 15910, 86247, 81302, 73002, 58780, 86469, 34545, 64600, 52784, 55194, 66230, 62216, 57678, 70652, 61738, 91575, 49465, 79581, 76055, 114878, 17379, 82717, 69057, 100895, 47702, 80723, 59894]),
  (2330051, [55118, 12701, 60986, 74668, 82604, 86083, 80191, 69514, 43493, 0, 99626, 42404, 38039, 43027, 69458, 69286, 36780, 33517, 67044, 49887, 50528, 22808, 34610, 50607, 91345, 29067, 79688, 54482, 64735, 68738, 81794, 73233, 44884, 85054, 48528, 60491, 72621, 57141, 58850, 86421]),
  (2449709, [82782, 60123, 33182, 45389, 64415, 55862, 48782, 72943, 47230, 67262, 49535, 36543, 80920, 109359, 40856, 91113, 45974, 59690, 54345, 121725, 77249, 37923, 69879, 68107, 58783, 40024, 68097, 15377, 74917, 73749, 61667, 26038, 108075, 59698, 81015, 53817, 70427, 68046, 29194, 39597])
]
private def row1 : MatrixRow := [
  (2512694, [56453, 77654, 50357, 72526, 69001, 57945, 57678, 45195, 69268, 50047, 58281, 58773, 81903, 66782, 74134, 54048, 56191, 50827, 47629, 60557, 56883, 64358, 60631, 78052, 70592, 53452, 74624, 62430, 64882, 46450, 60366, 74169, 74748, 64984, 54176, 66318, 52433, 72615, 82048, 63234]),
  (2663062, [60822, 81962, 117523, 99353, 65121, 54900, 77349, 22955, 66605, 46757, 48621, 38820, 67629, 89981, 36056, 65762, 76373, 69188, 74482, 43269, 105407, 73301, 55089, 57787, 58119, 89137, 70056, 84694, 87238, 70379, 85603, 59709, 65221, 68332, 44842, 35112, 83247, 66906, 27303, 72052]),
  (2745423, [66342, 61902, 68568, 77920, 78017, 116908, 40875, 82789, 59416, 91676, 56907, 96886, 66804, 86416, 78681, 82943, 33837, 69271, 70555, 93692, 72265, 105872, 55291, 47452, 91699, 81002, 72003, 69116, 13823, 29205, 60694, 73791, 28057, 67410, 61240, 58811, 79860, 61886, 60778, 74763]),
  (2447706, [117733, 80110, 54348, 61350, 34675, 36966, 109883, 68639, 97113, 44670, 44529, 86618, 44645, 57871, 75600, 50271, 80496, 84036, 69367, 56165, 55400, 34128, 37684, 67136, 68411, 73521, 80228, 45200, 26847, 66341, 53906, 70007, 42388, 56149, 80291, 49097, 30711, 62621, 50280, 42275]),
  (2200172, [50323, 59889, 32893, 66045, 89098, 48658, 25698, 67018, 77300, 86768, 87150, 63656, 67518, 65822, 36841, 17649, 87325, 66828, 70232, 31799, 67361, 37858, 63947, 35497, 69273, 51260, 40681, 51859, 55845, 34134, 38705, 23180, 47584, 70128, 55764, 9183, 68720, 45551, 70982, 64150]),
  (2505464, [41201, 36868, 56804, 61701, 101461, 42054, 69443, 50728, 74556, 70598, 94670, 71047, 79225, 60208, 49588, 104591, 63402, 63905, 46528, 47662, 63449, 81984, 39302, 92983, 30184, 57464, 36991, 81919, 45699, 88215, 67258, 50085, 34816, 23153, 102345, 77817, 46689, 90457, 62068, 46346]),
  (2324535, [41002, 21131, 35560, 103339, 20290, 60046, 43707, 51196, 52563, 88054, 25924, 82261, 54079, 44993, 79575, 56200, 73332, 66118, 37107, 76334, 47299, 33772, 69098, 39267, 39288, 79614, 37873, 86768, 70429, 77616, 83949, 74616, 62432, 74579, 33285, 66080, 64455, 83485, 53633, 34186]),
  (2300632, [64080, 24618, 67905, 52638, 74681, 91802, 83671, 64686, 36063, 751, 79759, 46195, 56475, 27781, 80417, 84539, 49223, 40073, 68569, 59726, 50210, 25532, 29625, 36989, 82374, 33247, 71253, 58706, 72789, 69281, 66563, 43617, 37701, 84403, 40010, 60105, 73847, 62886, 63629, 84213]),
  (2682417, [71759, 66414, 85079, 64371, 73364, 84617, 69301, 96192, 76375, 84818, 52261, 74832, 71212, 27362, 98187, 69857, 65454, 80520, 67921, 42887, 83313, 59606, 68231, 68292, 68014, 43328, 30236, 66540, 91238, 54575, 70995, 67131, 113815, 19356, 64127, 79222, 58637, 15825, 65715, 71438]),
  (2363948, [79926, 43858, 42716, 21043, 64966, 46232, 43211, 9816, 52187, 52633, 57451, 42112, 36915, 34542, 58231, 66857, 73625, 64368, 51315, 70500, 68008, 97063, 80766, 47210, 39704, 81998, 55389, 54993, 57838, 62096, 51867, 92248, 68631, 91235, 91452, 71410, 67531, 11729, 75579, 84697]),
  (2372038, [42984, 103865, 97735, 37401, 54648, 62667, 25669, 53430, 31947, 63267, 71425, 69398, 36681, 71443, 41919, 59812, 76428, 56599, 98456, 58194, 25180, 42879, 69957, 87487, 75429, 59449, 34330, 51046, 41858, 67837, 51521, 68777, 56060, 59585, 36224, 118882, 40188, 67725, 41748, 61908]),
  (2460792, [77945, 45831, 44237, 42469, 59416, 41544, 47256, 17516, 48656, 46999, 75701, 50143, 29310, 29923, 47098, 74662, 66245, 87372, 42820, 75494, 69249, 93029, 100927, 60272, 42477, 96065, 75812, 51126, 51971, 59307, 57985, 84740, 66013, 77451, 84946, 72421, 76416, 5904, 93435, 90609]),
  (2707975, [76320, 73635, 85284, 51576, 75494, 93133, 40125, 108689, 73259, 54564, 42875, 79361, 56432, 23070, 92000, 64581, 77506, 81020, 74620, 41722, 63643, 75967, 65895, 58416, 66145, 54469, 57499, 65493, 112242, 64393, 88043, 66863, 108075, 17244, 78896, 62572, 65792, 42120, 80986, 47956]),
  (2323571, [62667, 19825, 73539, 53618, 77441, 89270, 102281, 59395, 36354, 13745, 89736, 58845, 44617, 27930, 68876, 79676, 41652, 39443, 64943, 54736, 41256, 34568, 52254, 45855, 85070, 14844, 69890, 63252, 64861, 47724, 82764, 43941, 56349, 95478, 51788, 55004, 67279, 68388, 45641, 78776])
]
private def row2 : MatrixRow := [
  (2500004, [53035, 86357, 57769, 70977, 74946, 55056, 64797, 46071, 56481, 49999, 50662, 63773, 88467, 58561, 76689, 59623, 57411, 64699, 52748, 74147, 46198, 69607, 55618, 66783, 64862, 49748, 68409, 58476, 63746, 54549, 55733, 66536, 67889, 62880, 57399, 57600, 58319, 70738, 80385, 62261]),
  (2653218, [55727, 78026, 113563, 80221, 55352, 62493, 69827, 32930, 82557, 44193, 62376, 38725, 65780, 86786, 42217, 76225, 104188, 63641, 58758, 68428, 119111, 78039, 37832, 55494, 57020, 81916, 62723, 88668, 94149, 65537, 61192, 50560, 69773, 73608, 23579, 37461, 73790, 65769, 39066, 75918]),
  (2564334, [42427, 43812, 50086, 40843, 51510, 64399, 93564, 115974, 71430, 66318, 45530, 41798, 55832, 68530, 58838, 41208, 37986, 69744, 66835, 44288, 52477, 109105, 89949, 88731, 75151, 76793, 54601, 53679, 76919, 100775, 28382, 62776, 63744, 88352, 38371, 36238, 56754, 88382, 71284, 80919]),
  (2415048, [120784, 80436, 51960, 63728, 44525, 33870, 99438, 68661, 118525, 40771, 48566, 81417, 43439, 48549, 67066, 45421, 71037, 81811, 75375, 61221, 60566, 50149, 43401, 59172, 63336, 55947, 68024, 50486, 22861, 67250, 60626, 76491, 42822, 58181, 69881, 54913, 36040, 63725, 37584, 26993]),
  (2221617, [57973, 58214, 41625, 73393, 71840, 67270, 30879, 66597, 67326, 93794, 83587, 66464, 72685, 56645, 37177, 6855, 105223, 61568, 66960, 35250, 63584, 38699, 60407, 36821, 32838, 40289, 50580, 40522, 49766, 37384, 46960, 31379, 44510, 66237, 60491, 16018, 63146, 62013, 77653, 80995]),
  (2551354, [37868, 39740, 48175, 47818, 99076, 27352, 82124, 66037, 53974, 64163, 93551, 76519, 70808, 87898, 67549, 95258, 84532, 47950, 54545, 54708, 70172, 71010, 47859, 82385, 41822, 65892, 28753, 88034, 55032, 87253, 74206, 67393, 30853, 18137, 100470, 67183, 48403, 82211, 66016, 58625]),
  (2450144, [89597, 60174, 31626, 56065, 78216, 49705, 54592, 82407, 42780, 69382, 50290, 41592, 71353, 100569, 48922, 79810, 41176, 52196, 52902, 113362, 95494, 36168, 82811, 73156, 46161, 40306, 67906, 21891, 73966, 67915, 45366, 35753, 94943, 51245, 70322, 84376, 66044, 56692, 22725, 50188]),
  (2235472, [74021, 15124, 66071, 51259, 71790, 88393, 79679, 47862, 35112, 22652, 85221, 43890, 48742, 31404, 84451, 70312, 41441, 30572, 52866, 38736, 43878, 41710, 36944, 35095, 87128, 13982, 66812, 66719, 55434, 67306, 61712, 61114, 64759, 85352, 59140, 55410, 73393, 66419, 28281, 85286]),
  (2693419, [68469, 69277, 95248, 53046, 81678, 84536, 55211, 103763, 71444, 77122, 47148, 82885, 56146, 30282, 86073, 63520, 58786, 79065, 69518, 23888, 80603, 55554, 65202, 74755, 55610, 41761, 46035, 64096, 95156, 45906, 77429, 85676, 119636, 29283, 80180, 71077, 73932, 37931, 77830, 58662]),
  (2415617, [75134, 31131, 52519, 31802, 56191, 43649, 54313, 15651, 53898, 32151, 66112, 56213, 41110, 41089, 51182, 71455, 75530, 79789, 57367, 78498, 66540, 92387, 100428, 61740, 48834, 103622, 56922, 34867, 49244, 36205, 68932, 82394, 71719, 71876, 82599, 67133, 68205, 15960, 92620, 78606]),
  (2504923, [48440, 105272, 90835, 54765, 55630, 72300, 16568, 48192, 41140, 62572, 78731, 74427, 35956, 56086, 29907, 62792, 89126, 48037, 99432, 59425, 14242, 50320, 86891, 86688, 98591, 68138, 54024, 61583, 50716, 90273, 47222, 58061, 68353, 63211, 51823, 112218, 37467, 74148, 42003, 59318]),
  (2423160, [68633, 39952, 50542, 27671, 59450, 66890, 70850, 10334, 60725, 52772, 78642, 41086, 32085, 39529, 42457, 81875, 72036, 85715, 45009, 78761, 57389, 90600, 104714, 62659, 44762, 83789, 53034, 52203, 44557, 39029, 69114, 85231, 72452, 83650, 66807, 60570, 75711, 15589, 99141, 57145]),
  (2613785, [58365, 51608, 90649, 49451, 63937, 75349, 51505, 98710, 84107, 75446, 45046, 71737, 65286, 42824, 88875, 69264, 51098, 98715, 79754, 33207, 68677, 58000, 49002, 56858, 62103, 46575, 55514, 73017, 93652, 49779, 79072, 64098, 124856, 11994, 69297, 76639, 51356, 25370, 81178, 71815])
]
private def row3 : MatrixRow := [
  (2393097, [59029, 86473, 59095, 69863, 71673, 59836, 75879, 48187, 61707, 56126, 55690, 57109, 78120, 59699, 60734, 57078, 55188, 52093, 34531, 64036, 42786, 70504, 60778, 60169, 55089, 50936, 67815, 64692, 60648, 43972, 57631, 66966, 62075, 45590, 55708, 64662, 52564, 64562, 66807, 56997]),
  (2365612, [51999, 19549, 47517, 105690, 29196, 43272, 38560, 57088, 70541, 89036, 40215, 89286, 53582, 42419, 68662, 68968, 55891, 53082, 28018, 61575, 54959, 43194, 59267, 34251, 49994, 86651, 50165, 79578, 80846, 81786, 74460, 61733, 72131, 87022, 19671, 90532, 59131, 77686, 75185, 13224]),
  (2441404, [51266, 44673, 64229, 40435, 45497, 58464, 92421, 116252, 51806, 70481, 43655, 23540, 68917, 62402, 59208, 29192, 31829, 76950, 70809, 49867, 40572, 107143, 78628, 76008, 52228, 78541, 49114, 43220, 62695, 101527, 39502, 66363, 58086, 72383, 33176, 37609, 45980, 83397, 78810, 84529]),
  (2462866, [112979, 75320, 53100, 51177, 35692, 5929, 102733, 81841, 89740, 42203, 62260, 86667, 44020, 65003, 78813, 38007, 88199, 68303, 80951, 51701, 80816, 49903, 54723, 52796, 77023, 52853, 84651, 56281, 20030, 68475, 67122, 87087, 48043, 55180, 68757, 56935, 39053, 57040, 40792, 30668]),
  (2281698, [61288, 50693, 55988, 78151, 90172, 63562, 31106, 64926, 75516, 82029, 92477, 61173, 73802, 80166, 53584, 261, 83408, 67393, 66920, 20208, 50990, 39501, 69490, 34726, 45896, 60393, 55929, 33183, 52724, 42375, 48463, 6680, 45555, 73861, 75192, 36774, 64697, 47363, 80100, 64983]),
  (2405038, [53857, 87067, 86356, 23402, 56287, 72112, 17350, 26931, 52927, 70871, 74377, 72643, 43881, 58966, 57745, 49606, 85504, 42753, 101899, 65105, 9766, 60436, 73643, 78403, 84599, 57777, 45239, 67928, 53405, 84615, 38649, 68076, 64167, 60111, 46454, 106726, 44598, 71323, 22711, 66773]),
  (2435423, [71331, 82742, 28369, 50820, 67199, 59733, 50497, 78138, 35895, 69225, 52648, 47070, 58089, 95815, 45716, 85466, 35184, 76026, 47137, 111975, 86060, 38796, 68410, 66296, 46891, 31065, 64494, 7321, 85659, 75653, 61059, 33911, 84588, 70755, 84877, 70620, 73448, 72555, 16277, 47613]),
  (2312694, [58301, 15090, 63238, 59656, 85308, 90195, 94274, 54002, 45234, 3479, 75843, 56286, 43334, 27867, 80469, 75934, 44282, 27810, 68567, 67587, 46935, 21949, 33164, 48021, 97345, 31579, 65954, 52241, 71037, 59882, 80806, 47560, 46159, 83019, 47625, 60653, 70694, 69836, 52619, 88860]),
  (2616911, [60503, 80933, 61021, 47846, 58126, 109659, 59292, 93748, 71729, 67273, 59506, 60909, 70414, 32222, 99040, 76295, 71714, 92383, 71563, 23364, 63537, 60298, 57247, 73371, 63764, 45928, 54868, 68443, 102475, 69030, 79632, 63469, 92631, 21320, 63157, 64806, 86952, 9391, 63440, 45612]),
  (2508885, [84207, 76138, 34255, 62681, 73964, 46139, 50373, 84643, 40145, 75865, 50200, 32184, 60678, 100163, 50116, 92876, 43755, 65432, 57480, 116482, 84912, 40812, 77699, 55230, 49446, 36120, 68820, 14668, 77806, 71361, 67829, 42081, 95115, 62058, 80927, 68994, 71531, 67085, 26971, 51644]),
  (2379921, [44439, 86794, 103641, 36614, 37157, 67981, 17525, 37685, 44739, 72493, 81020, 70424, 42899, 69858, 41930, 49537, 74005, 50510, 107607, 67823, 11728, 47002, 73864, 79724, 78751, 56990, 52781, 65324, 46267, 78634, 44368, 64965, 61108, 47645, 40611, 123076, 33343, 63048, 38796, 67215]),
  (2342309, [71241, 48170, 45936, 33324, 53581, 42250, 53630, 8443, 45816, 45559, 57014, 30042, 27413, 28548, 50781, 77008, 66557, 74272, 48032, 74443, 76239, 84232, 92596, 53995, 45807, 106269, 50228, 44616, 46689, 43555, 59085, 92243, 66418, 82607, 92776, 62042, 72444, 12125, 98666, 77617])
]
private def row4 : MatrixRow := [
  (2546067, [51216, 75385, 49890, 71618, 66277, 53433, 65608, 48661, 65839, 49270, 57857, 62512, 79968, 69596, 72161, 43134, 56073, 61893, 55232, 75843, 52556, 59631, 63006, 73324, 67831, 52839, 72598, 71065, 72599, 43487, 56902, 78015, 67759, 61951, 65424, 70340, 67172, 69864, 80039, 68199]),
  (2654435, [63644, 75289, 103683, 96240, 50669, 72225, 80370, 29701, 64807, 37464, 71648, 51036, 76264, 84846, 39681, 59897, 84039, 59832, 81991, 50927, 93374, 92144, 31860, 66515, 40892, 92626, 81560, 74335, 107911, 69702, 68282, 49690, 68558, 74499, 45138, 45331, 80389, 52000, 27821, 57555]),
  (2715122, [80348, 50748, 79136, 98231, 58057, 99606, 56793, 90142, 40166, 105800, 51842, 76906, 77095, 79415, 68839, 82779, 51743, 49126, 71124, 93234, 75163, 93939, 58143, 53047, 94982, 73195, 75979, 76283, 20165, 28012, 47734, 68373, 29737, 67044, 77376, 67623, 63046, 44476, 67885, 71790]),
  (2706371, [73743, 61932, 67797, 67098, 64296, 108623, 37146, 85237, 60330, 106813, 60501, 75450, 59423, 85424, 70743, 75874, 59028, 41558, 54706, 92362, 61778, 104372, 29301, 41476, 94361, 66528, 77561, 90843, 21831, 43547, 51830, 83492, 40974, 88345, 85683, 64974, 77728, 47701, 55098, 70864]),
  (2246437, [39583, 74726, 36578, 64909, 77961, 53298, 41979, 62475, 75977, 104427, 93152, 54992, 69452, 57061, 38911, 27925, 85751, 55415, 81561, 32551, 64847, 29248, 63619, 19593, 55204, 66579, 53987, 29757, 59529, 28986, 41830, 29587, 41050, 59461, 64291, 25021, 73151, 63977, 79472, 68564]),
  (2536673, [39906, 37521, 50720, 67637, 97762, 30795, 59658, 77904, 64762, 58945, 103058, 62154, 65059, 66895, 60411, 102490, 65257, 51675, 48025, 52600, 64442, 66187, 43894, 109557, 24468, 72444, 60643, 89387, 53975, 86712, 68978, 61293, 25564, 26813, 94998, 70192, 51268, 70708, 65653, 66263]),
  (2382769, [58335, 22085, 43869, 85946, 22113, 58829, 34062, 56175, 43284, 81783, 34487, 91112, 64124, 57937, 59348, 66587, 70083, 43925, 41618, 63420, 48256, 33255, 75930, 32912, 56736, 85854, 60246, 88598, 82534, 89179, 91781, 79827, 72927, 62471, 34779, 56921, 57029, 81250, 74902, 18260]),
  (2554488, [42776, 52050, 58492, 32120, 56395, 54517, 114900, 98603, 73908, 89199, 54583, 45785, 53416, 62711, 47946, 43920, 41242, 69637, 63538, 60103, 39525, 115751, 103297, 89524, 70085, 55466, 58833, 62092, 67149, 84359, 60320, 53877, 60726, 92665, 26740, 35857, 51555, 76471, 70470, 63885]),
  (2667756, [68887, 75650, 87149, 61706, 69079, 88834, 60710, 97323, 88853, 81890, 51291, 64837, 59906, 34264, 87183, 76248, 54456, 74328, 66432, 22388, 65620, 55075, 62216, 69981, 66202, 42737, 45828, 63000, 87918, 59118, 75638, 72859, 116671, 14426, 72575, 66653, 98063, 22660, 80222, 58880]),
  (2370365, [68947, 44604, 53201, 22821, 47247, 61565, 47230, 11701, 51910, 46749, 66158, 34760, 43128, 22988, 52338, 72916, 64453, 81719, 46814, 81840, 91379, 76552, 95352, 58949, 45704, 96660, 55002, 43615, 47484, 55887, 59390, 89092, 61820, 77392, 85928, 64238, 59276, 18869, 92051, 72636]),
  (2389891, [56135, 85734, 98166, 35334, 45717, 66450, 13768, 44865, 48580, 59698, 72994, 60559, 39660, 71462, 44799, 56240, 77956, 61719, 95675, 62322, 16021, 47835, 79606, 91725, 88190, 59689, 48660, 50319, 59529, 73835, 48938, 66642, 35739, 45217, 39571, 121545, 46273, 70594, 37144, 64986])
]
private def row5 : MatrixRow := [
  (2544984, [60108, 81458, 55269, 71083, 66857, 54270, 70812, 53319, 54522, 53527, 67173, 58679, 86363, 64583, 68948, 48437, 58574, 67709, 47006, 69772, 52398, 63423, 59629, 67688, 72884, 53822, 71176, 73040, 67417, 45459, 51859, 66318, 76854, 64464, 63258, 74232, 53266, 69196, 82522, 57610]),
  (2727333, [76207, 67967, 107632, 81623, 62652, 68764, 77953, 16894, 76822, 63229, 69533, 41347, 76785, 93352, 40838, 50245, 79038, 59775, 75954, 50545, 94706, 82824, 35203, 61052, 56798, 97335, 69168, 86399, 103729, 70928, 71506, 66370, 77836, 83817, 54612, 48370, 71564, 63530, 17922, 76509]),
  (2711280, [62276, 54655, 68102, 81547, 61226, 106103, 39468, 96712, 41973, 90517, 64440, 93107, 48853, 83291, 66919, 76295, 48634, 70122, 78047, 87433, 86552, 101450, 39122, 55345, 87739, 72004, 70950, 69303, 28953, 17177, 49775, 89002, 32181, 80463, 79685, 67550, 73812, 73066, 64238, 53193]),
  (2508649, [103798, 78841, 56995, 70250, 42638, 32078, 88128, 85847, 119046, 31436, 60050, 78920, 49089, 46679, 67327, 55208, 70322, 85611, 68944, 62903, 63830, 25141, 57816, 73826, 59243, 65856, 94030, 61456, 25843, 72970, 49493, 90560, 36672, 65968, 75518, 51770, 44643, 54090, 36706, 49108]),
  (2276780, [57053, 66065, 31107, 70789, 78387, 70385, 24741, 66915, 70970, 81767, 92324, 74681, 71699, 55981, 30370, 20776, 92490, 50214, 75687, 34610, 59590, 43328, 74466, 31515, 66312, 59833, 61200, 45122, 70320, 45738, 56820, 20299, 54537, 57656, 72849, 5873, 39431, 51431, 75697, 67752]),
  (2619851, [38496, 45860, 47610, 55311, 103330, 39583, 90229, 58276, 60430, 80750, 103040, 73960, 69663, 75303, 69192, 110604, 72243, 63942, 57510, 50303, 54431, 68755, 64636, 96761, 22485, 63574, 40210, 97094, 59557, 80887, 70581, 53101, 29535, 40765, 94016, 62692, 55596, 81590, 63079, 54871]),
  (2258474, [34101, 13903, 53167, 85206, 13269, 47683, 32686, 46805, 61442, 90589, 32642, 78945, 53875, 61758, 81568, 56684, 49224, 67763, 45250, 67972, 43989, 34159, 53375, 36170, 39256, 81015, 56003, 92310, 71161, 69248, 91979, 57910, 74637, 67716, 39068, 79404, 35020, 65883, 60836, 34803]),
  (2277684, [64613, 18495, 81893, 61091, 71230, 82758, 88461, 50691, 32380, 19106, 87357, 43845, 42144, 26808, 78478, 81881, 34535, 38311, 59130, 55001, 47475, 24567, 44618, 39427, 93551, 14887, 65692, 66830, 62277, 60485, 71478, 52846, 50528, 86084, 52218, 48218, 68964, 74721, 49790, 84820]),
  (2634432, [62016, 66690, 66757, 26867, 80236, 99419, 50354, 88677, 80971, 80577, 38229, 68376, 66508, 21188, 100673, 59347, 69040, 72614, 75077, 32059, 85576, 55148, 52592, 88103, 53780, 45042, 75043, 69746, 95811, 55878, 82656, 70921, 97507, 23571, 61088, 74121, 83097, 31977, 69923, 57177]),
  (2398448, [71669, 50911, 36372, 37455, 52387, 47367, 52259, 13798, 34300, 31592, 51648, 67062, 37027, 36329, 40527, 81483, 63032, 78208, 64123, 60071, 73554, 85266, 96312, 63415, 38686, 99437, 59530, 47898, 42994, 52612, 59631, 71771, 78313, 84609, 92003, 70766, 73970, 16388, 97272, 86401])
]
private def row6 : MatrixRow := [
  (2521833, [55676, 85960, 60574, 75543, 70027, 55196, 59334, 53463, 55541, 45679, 62073, 57832, 69764, 70051, 75405, 47320, 51370, 65042, 59261, 70790, 50835, 61790, 60723, 68176, 60731, 52106, 61913, 70758, 65576, 43891, 57639, 78193, 69159, 64294, 66616, 65158, 57750, 78651, 85364, 56609]),
  (2714027, [47690, 60233, 109240, 92200, 60703, 56854, 89086, 25380, 79628, 45155, 63939, 56005, 66888, 87660, 30102, 43526, 84432, 64332, 88599, 78768, 87504, 82742, 36236, 64639, 58558, 97764, 84755, 75883, 105564, 59546, 83071, 49666, 72084, 61369, 51230, 51303, 95157, 57864, 36906, 71766]),
  (2519463, [56878, 44496, 57496, 41769, 43154, 73482, 79881, 104320, 63602, 59306, 43523, 50855, 71810, 54551, 35068, 40544, 31947, 58387, 74633, 54584, 47667, 111762, 86189, 83140, 76415, 71024, 62507, 46887, 79312, 108155, 49935, 56595, 67608, 67484, 44916, 26512, 39506, 95927, 90700, 66936]),
  (2541874, [122151, 78616, 57531, 53823, 45259, 30421, 115354, 74596, 108655, 49558, 58179, 89217, 44044, 66490, 77268, 59184, 85263, 75947, 80800, 60220, 52144, 48727, 66161, 57165, 53876, 49803, 76995, 59253, 33364, 58851, 72085, 68744, 41738, 74388, 62756, 54322, 40073, 64683, 43166, 31004]),
  (2138913, [47279, 57252, 56477, 58536, 65179, 57028, 29011, 60294, 78039, 84998, 89616, 71814, 61596, 75473, 44732, 20202, 75407, 55596, 73529, 38613, 56724, 38134, 48517, 24721, 38629, 55464, 54231, 40413, 55489, 31518, 39586, 8832, 52424, 53583, 60951, 20503, 46014, 47965, 86508, 78036]),
  (2552007, [22025, 45449, 55139, 51642, 83598, 32614, 86218, 66614, 56844, 77226, 94507, 59268, 91241, 57914, 65816, 106352, 72402, 40880, 65366, 46137, 68513, 61497, 48746, 71860, 41345, 78764, 40769, 70027, 51324, 79670, 72254, 67919, 37086, 19276, 115628, 67179, 69033, 99186, 62430, 52249]),
  (2464446, [85147, 67896, 45385, 42530, 76936, 54112, 33770, 83379, 47170, 61706, 55227, 34888, 71204, 106734, 58286, 86683, 35819, 68157, 52569, 116202, 94647, 33531, 69525, 60799, 42166, 40770, 72472, 12425, 75392, 83290, 51293, 39252, 88096, 60181, 66932, 71829, 72546, 65667, 34771, 45062]),
  (2326111, [64747, 31389, 53012, 60166, 82364, 93837, 90304, 70027, 36671, 5305, 70661, 42527, 45207, 33119, 66402, 84818, 56025, 33535, 68453, 54837, 54820, 22530, 30296, 48321, 89892, 40227, 57026, 66578, 72517, 49920, 81004, 43814, 48720, 97028, 51598, 67798, 48134, 62662, 55547, 94273]),
  (2725239, [62579, 82303, 72575, 49556, 73416, 91410, 62370, 88977, 84820, 85331, 57404, 81707, 57580, 22569, 101652, 73104, 65947, 92178, 70605, 39923, 71437, 67146, 62673, 70812, 68245, 35001, 45813, 77454, 96271, 65945, 81153, 66535, 117426, 26591, 64207, 59362, 72846, 19679, 70517, 70120])
]
private def row7 : MatrixRow := [
  (2522285, [52662, 88067, 55410, 71097, 61523, 66318, 66298, 52259, 56783, 45468, 66048, 64847, 91906, 65574, 76016, 58163, 56786, 56821, 50375, 67601, 51848, 70347, 63605, 65539, 54238, 51002, 70175, 59806, 72438, 53551, 60598, 73204, 61388, 69885, 59071, 64863, 52701, 61383, 80172, 56449]),
  (2339280, [64239, 23901, 44806, 83421, 18687, 48106, 45239, 61083, 45596, 95039, 37059, 75937, 57881, 63347, 71902, 61492, 53671, 60520, 34181, 55062, 43642, 29574, 80365, 51727, 40325, 74844, 49602, 109382, 78894, 64160, 97125, 64614, 56613, 84042, 30015, 67082, 68105, 66897, 60066, 21037]),
  (2395995, [36960, 36742, 65256, 25122, 44964, 66111, 95354, 106017, 65090, 72913, 33827, 29383, 67606, 70824, 41299, 35822, 23739, 67832, 79412, 56202, 44948, 96922, 65095, 70853, 55550, 71790, 67523, 62154, 56861, 98406, 37698, 62615, 73216, 63530, 34654, 41786, 32422, 78410, 85846, 75241]),
  (2521213, [103420, 88632, 54642, 51173, 30812, 22681, 103420, 75932, 117551, 55604, 58589, 76551, 70751, 38559, 67798, 64395, 72707, 72427, 85828, 52575, 65508, 38287, 51860, 44440, 65324, 67910, 91378, 44582, 26238, 67412, 66891, 79327, 40866, 67910, 71525, 67290, 54624, 65199, 42373, 38222]),
  (2257262, [45471, 58776, 36384, 84528, 85026, 53904, 21941, 72389, 74116, 81502, 106508, 70663, 64205, 57552, 34971, 19109, 76303, 68782, 60604, 28568, 70460, 33080, 67939, 44161, 48542, 51763, 79497, 39859, 54287, 53419, 37198, 31138, 40296, 64113, 52275, 27264, 69477, 36915, 77256, 77021]),
  (2422810, [44887, 105575, 90390, 45102, 56545, 70093, 36410, 45652, 34431, 61397, 56232, 81758, 40280, 64632, 35532, 65405, 87978, 43723, 99645, 52273, 14766, 45161, 81921, 96836, 77648, 63765, 42617, 58165, 37163, 71700, 49845, 50837, 69575, 65302, 45083, 115653, 44471, 65003, 37965, 71394]),
  (2454009, [79047, 68834, 37245, 49405, 66599, 53686, 40565, 77831, 53204, 70149, 52667, 27916, 67508, 106577, 57159, 94744, 38157, 63158, 57120, 117563, 82244, 33232, 73324, 64711, 49852, 40591, 72203, 6389, 75511, 70577, 61545, 31172, 101391, 63967, 78109, 65811, 65417, 68015, 23765, 47049]),
  (2263924, [61839, 21744, 72807, 67205, 73433, 87295, 95684, 53282, 35454, 13774, 90527, 44265, 33176, 34337, 71388, 74795, 33976, 24466, 59363, 44064, 51294, 31499, 42962, 35521, 97532, 14662, 62587, 59788, 60134, 62799, 72482, 60975, 63878, 79642, 61897, 48141, 59977, 75265, 47021, 82994])
]
private def row8 : MatrixRow := [
  (2543624, [54337, 89651, 60663, 79932, 54912, 60904, 67852, 53756, 56263, 53354, 63588, 51176, 77571, 74032, 78088, 49345, 57912, 61114, 46432, 64196, 54411, 61862, 63361, 61935, 64845, 47237, 64714, 67409, 70419, 53867, 55146, 74597, 66132, 66887, 71370, 70553, 54409, 70372, 79994, 69026]),
  (2677860, [73927, 78177, 116324, 91543, 67793, 57992, 79410, 21173, 63872, 61339, 67900, 46612, 67048, 68349, 25723, 51699, 65361, 59066, 72948, 61498, 104708, 71151, 33371, 77400, 58235, 104351, 73629, 81488, 95395, 64144, 70514, 62610, 76769, 67706, 46398, 32856, 89240, 70255, 35415, 64471]),
  (2801728, [77460, 54224, 67380, 74948, 65816, 115342, 36184, 88653, 67490, 92355, 60677, 86935, 68777, 90767, 67685, 84341, 48779, 73375, 65249, 83811, 76156, 98292, 55406, 43674, 99421, 76534, 80539, 79209, 36692, 33864, 58520, 73995, 17746, 72862, 72807, 75207, 78832, 62702, 63407, 75615]),
  (2718510, [71975, 57482, 52498, 76743, 64154, 105857, 51306, 88282, 50693, 94827, 50631, 95601, 66099, 88059, 54618, 82871, 48520, 52354, 71728, 80762, 76065, 101210, 43141, 53231, 104621, 75995, 83977, 88681, 29402, 23892, 51082, 63377, 40810, 79461, 86300, 71795, 66427, 46992, 61270, 65721]),
  (2190435, [44901, 75166, 36875, 64610, 71731, 71555, 41810, 54285, 89446, 87485, 91366, 70717, 55192, 65262, 41384, 27156, 95239, 42010, 61276, 38901, 73921, 46158, 69443, 19656, 42713, 43643, 61438, 41019, 54484, 34891, 46766, 12309, 46638, 51768, 44178, 14098, 55255, 52890, 85051, 67749]),
  (2514955, [38018, 47844, 64489, 56339, 97146, 30687, 77785, 57605, 51760, 73667, 87579, 74106, 71309, 65220, 61379, 108970, 70549, 62688, 33997, 55625, 54099, 68540, 49016, 85942, 31334, 66493, 53244, 80621, 58014, 89746, 69881, 53099, 18327, 5498, 110071, 60934, 52654, 90682, 63604, 66394]),
  (2389854, [45251, 34712, 49652, 87078, 31333, 46127, 43248, 57867, 60054, 95742, 33828, 93928, 59894, 50930, 78644, 70413, 60554, 36876, 13577, 54244, 59773, 23644, 72527, 51214, 58282, 96033, 62169, 76990, 77217, 81609, 90470, 73066, 59983, 87429, 19778, 77941, 59335, 67281, 64132, 27029])
]
private def row9 : MatrixRow := [
  (2520226, [62746, 77284, 49847, 69723, 58799, 62417, 61208, 47186, 62936, 45083, 63872, 56687, 82637, 69510, 81040, 44935, 49518, 58026, 57590, 66719, 56752, 64348, 66598, 75453, 66027, 55719, 66554, 72598, 69666, 43529, 54971, 64325, 67120, 59839, 67155, 70069, 58694, 75461, 80174, 57411]),
  (2730247, [64701, 66235, 111318, 94179, 57359, 64042, 82498, 21331, 63105, 50277, 70410, 62031, 77268, 82518, 25638, 41487, 70330, 73982, 86128, 59029, 100064, 77983, 40131, 73789, 48278, 92631, 67668, 84189, 83001, 71906, 87855, 55615, 86771, 75016, 54160, 46006, 84551, 68917, 29098, 78752]),
  (2763994, [58264, 67012, 68632, 73854, 73423, 108988, 44766, 90401, 53122, 92348, 59384, 95450, 63612, 90140, 82007, 80258, 40119, 59351, 77034, 96897, 71601, 98867, 44616, 40308, 90683, 84421, 83766, 77210, 13515, 36865, 69449, 72270, 34822, 77326, 71307, 63360, 74186, 52315, 64591, 67454]),
  (2436178, [120866, 91308, 51314, 55465, 46541, 36860, 105228, 68625, 110929, 51194, 42942, 83773, 45882, 49336, 65205, 52876, 71601, 89240, 64413, 58923, 57889, 29690, 43041, 55899, 58952, 61580, 79237, 62811, 31893, 65312, 53131, 82786, 33041, 63118, 70119, 57458, 27303, 59865, 36511, 44021]),
  (2239463, [58108, 70477, 55524, 58531, 79956, 60576, 28202, 64556, 80604, 88118, 85501, 75511, 66468, 66169, 39022, 16490, 69924, 46181, 55422, 24769, 72081, 26535, 79644, 30406, 47543, 60482, 62089, 47068, 53910, 38042, 50552, 5508, 41220, 65277, 63860, 22482, 61996, 50184, 84819, 85656]),
  (2528533, [42214, 40512, 52643, 51013, 95249, 29047, 67399, 58068, 44857, 69957, 79815, 52888, 76240, 74154, 72520, 105299, 85903, 60445, 50252, 37667, 82867, 67779, 50491, 99081, 45441, 62771, 50187, 91458, 42642, 92211, 80049, 51420, 20142, 12198, 100386, 62719, 53988, 88515, 68545, 59501])
]
private def row10 : MatrixRow := [
  (2561144, [56439, 82700, 58981, 66317, 58506, 57645, 61385, 48070, 61321, 50766, 67201, 55038, 83651, 71530, 81584, 49971, 62692, 64478, 54298, 76803, 61141, 62275, 58836, 69624, 66564, 46588, 64288, 66367, 66275, 52884, 59435, 74360, 66073, 66626, 60704, 65790, 58386, 74726, 90951, 59875]),
  (2726795, [57287, 80189, 108841, 102301, 55152, 59182, 86249, 17519, 74566, 51632, 69318, 52937, 57826, 92079, 39431, 57899, 60931, 67124, 83713, 58054, 105841, 72929, 45050, 60010, 63745, 100955, 70989, 77015, 97791, 80936, 70616, 54783, 75810, 60858, 48298, 43617, 88376, 61709, 36052, 79185]),
  (2472440, [49423, 48103, 54614, 29870, 48866, 68093, 93658, 100300, 70364, 75748, 30550, 37884, 53480, 61148, 53461, 31189, 30289, 44233, 60519, 45369, 64546, 109014, 83501, 100540, 66013, 76886, 68503, 42380, 66280, 94284, 50824, 61042, 59725, 74258, 32947, 41627, 39653, 95676, 78157, 79423]),
  (2459465, [114443, 82303, 51874, 59436, 32449, 24742, 99197, 73566, 105984, 40581, 36855, 76291, 51700, 61700, 70765, 60671, 85631, 85672, 86939, 50609, 66966, 43838, 53884, 58370, 65914, 53460, 83019, 60430, 18337, 59432, 76055, 72527, 39562, 61425, 73100, 50656, 26863, 57249, 40663, 46307]),
  (2198647, [52504, 80759, 48438, 64946, 84335, 52946, 25730, 66982, 69443, 84888, 88440, 83995, 61731, 54605, 42839, 18489, 71652, 49445, 74653, 42691, 71196, 40239, 68906, 28872, 36766, 47780, 54829, 44177, 59701, 40540, 43372, 19457, 34835, 63987, 50355, 4569, 60693, 48069, 81909, 78884])
]
private def row11 : MatrixRow := [
  (2502665, [54439, 85418, 58785, 70539, 55250, 67962, 68112, 46272, 59125, 52616, 64003, 56631, 78222, 60878, 68104, 51801, 60821, 59927, 43003, 73750, 54810, 67433, 64330, 61694, 54280, 44161, 79048, 69656, 67874, 52350, 49333, 74998, 61352, 57149, 62903, 70008, 60543, 73544, 81205, 60336]),
  (2326950, [49281, 22609, 43772, 102226, 16414, 51655, 37213, 55467, 60889, 77572, 18639, 90095, 73989, 49864, 72258, 70871, 56464, 56775, 32067, 55250, 42997, 28836, 76364, 46631, 38195, 86702, 43655, 84508, 72597, 76292, 92467, 61962, 60647, 88908, 28399, 68911, 70176, 74487, 62662, 28184]),
  (2454721, [41683, 55173, 54014, 46080, 49521, 52127, 101353, 106126, 62797, 90095, 31452, 28695, 53793, 59658, 63841, 33437, 26343, 52071, 78825, 54295, 41129, 109933, 71113, 84205, 53420, 72154, 61375, 41886, 62791, 105437, 42644, 58914, 57281, 71855, 30045, 38670, 52193, 78983, 81073, 98241]),
  (2460969, [120159, 88767, 48717, 53679, 41375, 36749, 99432, 75095, 121424, 37034, 56403, 83670, 42026, 60419, 70625, 47552, 63754, 71716, 73266, 62191, 61426, 30244, 50365, 52047, 58011, 71003, 72886, 59281, 23208, 72291, 59484, 91882, 41867, 55480, 79188, 52570, 34425, 60325, 40975, 39958])
]
private def row12 : MatrixRow := [
  (2525723, [60285, 73709, 45987, 61955, 56640, 53365, 65403, 62503, 59076, 41113, 69415, 62268, 79507, 81547, 69417, 41751, 67083, 53765, 51768, 68725, 58162, 63293, 66944, 67141, 73157, 50027, 51313, 77148, 74768, 52241, 60232, 80143, 60451, 58211, 65882, 69015, 68692, 63794, 73855, 65972]),
  (2512842, [55433, 73051, 112859, 86036, 63987, 58476, 82665, 23463, 53131, 50284, 53755, 52177, 63882, 82465, 28109, 31824, 67906, 78775, 52059, 51667, 85676, 82264, 18463, 63473, 63653, 98888, 65145, 73039, 87564, 61231, 75856, 48798, 74913, 61538, 57384, 44854, 89271, 60677, 19096, 59055]),
  (2678828, [39185, 45292, 60002, 72954, 85666, 89696, 42310, 83760, 53526, 82486, 51328, 94652, 61003, 87029, 80824, 84262, 59842, 81188, 69623, 74128, 75057, 101992, 52216, 42418, 113735, 79705, 90353, 68971, 30939, 19412, 25372, 83082, 43981, 77099, 66701, 57828, 79852, 71001, 47312, 53046])
]
private def row13 : MatrixRow := [
  (2537048, [56374, 74917, 52204, 64997, 65985, 45636, 60472, 53567, 59006, 44419, 58548, 63106, 84251, 66635, 75286, 53103, 56593, 72272, 54868, 64436, 62489, 59245, 74030, 70138, 83563, 53897, 53647, 75199, 60480, 50247, 50016, 68134, 71633, 60895, 58568, 63971, 72576, 78429, 74810, 68406]),
  (2502950, [76245, 78277, 101265, 98122, 63257, 55960, 69699, 20982, 70321, 41756, 60801, 51975, 58389, 71627, 32984, 57140, 48318, 75788, 63034, 40375, 104719, 105845, 16060, 52594, 45141, 84704, 54159, 68138, 77760, 72237, 63635, 38853, 71768, 60273, 26583, 70870, 92322, 76254, 36323, 48397])
]
private def row14 : MatrixRow := [
  (2581498, [68044, 72991, 62658, 78162, 57781, 58002, 62446, 67363, 51836, 47041, 61365, 56806, 88410, 62454, 73882, 47141, 75331, 65723, 55272, 77132, 60490, 62900, 67936, 60333, 57734, 51172, 51288, 69191, 56553, 53509, 60399, 74936, 68828, 65100, 58847, 70750, 66423, 80856, 80294, 74119])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private theorem packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 62095 (40 * (62095 * 62095))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 62095 (40 * (62095 * 62095)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private theorem packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 62095 (40 * (62095 * 62095))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 62095 (40 * (62095 * 62095)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private theorem packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 62095 (40 * (62095 * 62095))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 62095 (40 * (62095 * 62095)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x003bdef : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x003bdef : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V7 V8 V9 V10 V11 : ℝ)
    (hX : ∀ k, 0 ≤ X k) (hV : V = V7 + V8 + V9 + V10 + V11)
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
  have b2 : getDNat bK 2 = 20000 := by decide
  have c2 : getDNat wK 2 = 40000 := by decide
  have b3 : getDNat bK 3 = 20000 := by decide
  have c3 : getDNat wK 3 = 40000 := by decide
  have b4 : getDNat bK 4 = 20000 := by decide
  have c4 : getDNat wK 4 = 40000 := by decide
  have b5 : getDNat bK 5 = 20000 := by decide
  have c5 : getDNat wK 5 = 40000 := by decide
  have b6 : getDNat bK 6 = 20000 := by decide
  have c6 : getDNat wK 6 = 40000 := by decide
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
  linarith [hX 0, hX 1, hX 2, hX 3, hX 4, hX 5, hX 6]

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x003bdef : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x003bdef : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x003bdef : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x003bdef : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 62095 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with (((he | he) | he) | he) | he
    · exact shiftHits_mem points E7 I7 10 w7 index7 e he
    · exact shiftHits_mem points E8 I8 11 w8 index8 e he
    · exact shiftHits_mem points E9 I9 12 w9 index9 e he
    · exact shiftHits_mem points E10 I10 13 w10 index10 e he
    · exact shiftHits_mem points E11 I11 14 w11 index11 e he
  have s7 := shiftHits_le points E7 I7 10 A7 B7 w7 _ hvalid (by decide) index7 lengths7 dominant7 ψ hsupport
  have s8 := shiftHits_le points E8 I8 11 A8 B8 w8 _ hvalid (by decide) index8 lengths8 dominant8 ψ hsupport
  have s9 := shiftHits_le points E9 I9 12 A9 B9 w9 _ hvalid (by decide) index9 lengths9 dominant9 ψ hsupport
  have s10 := shiftHits_le points E10 I10 13 A10 B10 w10 _ hvalid (by decide) index10 lengths10 dominant10 ψ hsupport
  have s11 := shiftHits_le points E11 I11 14 A11 B11 w11 _ hvalid (by decide) index11 lengths11 dominant11 ψ hsupport
  refine combine (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask03BDEF

namespace Mask03BDF7

private def points : List Nat := [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 40000, 40000, 40000, 40000, 40000, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 20000, 20000, 20000, 20000, 20000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 2, 5, 6, 7, 15, 16, 17]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (4, 12), (5, 13), (6, 14), (12, 0), (13, 1), (14, 2)]
private def A7 : List (List Int) := [
  [], [], [-1350, -1942], [-152, 2108],
  [-8057, -19149, -5863], [-13708, 7605, 19499, -8109, 2671], [], [-4200, 2978],
  [-6559, 9501, 6318], [], [-800, 688], [],
  [-7959, -18003, -5795], [-12092, 7640, 19099, -8539, 4441], [12640, 16607, 12428], [-3615, 2564],
  [-2257, 2206, 1421], [3678, -2561], [], [],
  [], [-13373, 7900, 19975, -8332, 3634], [9972, 12633, 9308], [-2611, -291],
  [-10629, 15690, 10143], [951, -604], [], [],
  [], [], [], [],
  [141, 5464], [], [-341, 3338], [-5230, -9341, -8546],
  [], [], [], [],
  [-364, 7], [], [-1245, 5480], [-952, -1955, -2382],
  [11071, -2458], [], [], [],
  [], [], [], [-4642, -8659, -7808],
  [10380, -2235], [], [], [],
  [], [], [], [],
  [-1384, -3711], [-5325, -12103, -3922], [-17459, 7250, 20136, -7437, -614], [],
  [], [], [], [],
  [], [], [-1038, 1133, 2690, -1092, 1323], [6564, 8135, 5964],
  [], [], [], [],
  [], [], [], [],
  [2095, 2307]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [], [-15140, 7850, 4316, 5565, -12293, -16158], [25153, -6243, -11189, -5728],
  [6379, -2168], [-21662, 2479, 16550, -10126, -5492, -9592], [], [],
  [], [], [], [9957, 116, -11176, -13119],
  [-15241, 8384, 4295, 6115, -11556, -16518], [17697, -4855, -8839, -4160], [2618, 17212, 15620], [-19445, 4895, 18016, -11872, -3658, 7461],
  [], [], [], [],
  [1531, -4157], [12537, 1770, -15537, -19687], [-15280, 8366, 4531, 6334, -11447, -17224], [-12808, 9117, -8603],
  [-2618, -5006], [], [], [],
  [], [], [], [],
  [5346, -5671], [-10480, 7015, -7752], [-2385, -5502], [-21511, 1676, 13963, -16572, -2354, -1078],
  [], [], [], [],
  [], [], [5532, -6494], [-11616, 8493, -9674],
  [4332, 19077, 15409], [-18916, 7311, 22829, -2781, -7775, 2120], [], [],
  [], [], [], [],
  [], [-16415, 9477, 4834, 7128, -11380, -17594], [18067, -4599, -8066, -4179], [9310, -3165],
  [], [], [], [],
  [], [], [11844, 2332, -14067, -17186], [-14118, 7938, 4300, 6304, -10080, -15558],
  [21331, -5367, -10199, -4917], [-17760, 8375, 25118, -4072, -6193, 8063], [], [],
  [], [], [], [481, -3872],
  [9990, 2933, -12722, -16420], [-16661, 8859, 4317, 6082, -13059, -15669], [3451, 17737, 14851], [-23556, -368, 10570, -18180, -2957, -7557],
  []]
private def w7 : List Nat := [45000, 71300, 92365, 103717, 93663, 85055, 82368, 77191, 109068, 0, 44944, 73168, 97351, 75942, 86859, 99209, 81159, 97385, 0, 0, 45000, 83853, 100918, 104622, 95916, 80471, 80409, 0, 0, 0, 45000, 72908, 87499, 76375, 87488, 109855, 0, 0, 0, 0, 44993, 69744, 96915, 86267, 86575, 0, 0, 0, 0, 0, 45000, 107290, 83762, 78612, 0, 0, 0, 0, 0, 0, 44214, 53667, 51719, 0, 0, 0, 0, 0, 0, 0, 44371, 59602, 0, 0, 0, 0, 0, 0, 0, 0, 44514]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 6 = true := by decide
private theorem fast7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.fastRow E7 (SevenPointCertificate.resZ E7 A7 B7 w7)) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7 fast7

/-! Shift 11. -/
private def E8 : List Nat := [0, 1, 2, 4, 5, 6, 15, 16]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (3, 8), (4, 13), (5, 14), (12, 1), (13, 2)]
private def A8 : List (List Int) := [
  [1181, -1001], [-2472, -5409], [1333, -3692], [622, -69],
  [9900, 13919, 2917], [-13073, -4955, -13312], [-2974, 3792], [-4132, -700],
  [], [1415, -55], [-974, 4437], [-572, 421],
  [-15399, -5931, -16025], [-15010, 12056, -4959], [-538, -369], [-2531, 18],
  [], [], [2686, -237], [768, 2213],
  [-14568, 13592, -3684], [], [-14984, -1873], [],
  [], [], [], [-54, 399],
  [], [11349, 16511, 3237], [], [-7786, 9916],
  [], [], [], [],
  [], [], [], [1064, 1318],
  [], [], [], [],
  [], [], [119, 159], [],
  [], [], [], [],
  [], [], [4007, 5998, 455], [-12152, -4685, -12461],
  [], [], [], [],
  [], [], [], [-7205, 6014, -2113]]
private def B8 : List (List Int) := [
  [], [], [], [6760, 5781, -7369, 4556, -27948],
  [], [], [2148, -14039, 9715, 24157], [-16990, 12572, 7113],
  [6982, 6242, 1111, 6037, -24993], [], [], [-12483, 22271, 1888],
  [], [], [12314, -11948, 16894], [700, -12125, 10365, 20382],
  [-11687, 22734, 1010], [5862, 5574, -10387, 4134, -28359], [], [],
  [], [], [], [13035, -12239, 16909],
  [], [], [-14450, 27627, 1337], [],
  [], [], [-19782, 14809, 9235], [],
  [2935, -14644], [4432, -7817], [], [15297, -8638],
  [], [], [], [],
  [10304, -5745], [3356, -16697], [7169, -13125], [],
  [7633, 6692, -7064, 5390, -31282], [], [], [],
  [], [], [], [],
  [649, -10335, 9362, 18134], [-18920, 13999, 7844], [], [],
  [], [], [], [],
  [12181, -12091, 17669], [1359, -11104, 8162, 19070], [6932, 6263, -5422, 5358, -28763], []]
private def w8 : List Nat := [44879, 80727, 86507, 73216, 93832, 94405, 74855, 94254, 0, 44899, 69235, 87204, 89504, 85735, 90986, 86161, 0, 0, 44635, 71031, 99472, 108816, 108598, 89719, 0, 0, 0, 44991, 104569, 99403, 85204, 112051, 0, 0, 0, 0, 45000, 61971, 93813, 89517, 0, 0, 0, 0, 0, 45000, 89223, 92228, 0, 0, 0, 0, 0, 0, 42386, 55117, 0, 0, 0, 0, 0, 0, 0, 40371]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 5 = true := by decide
private theorem fast8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.fastRow E8 (SevenPointCertificate.resZ E8 A8 B8 w8)) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8 fast8

/-! Shift 12. -/
private def E9 : List Nat := [0, 1, 4, 5, 8, 15, 17]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (3, 9), (4, 14), (7, 12), (12, 2), (14, 3)]
private def A9 : List (List Int) := [
  [-61, -524], [], [], [-19056, -5662],
  [], [], [], [],
  [], [73, -505], [], [-11616, -2270, -19314],
  [-8988, 18663], [], [], [],
  [], [-10912, -2128, -18163], [-8633, -1974], [],
  [-1265, 2967], [], [], [],
  [], [], [5641, -9906], [],
  [], [], [], [],
  [], [], [2586, -4367], [],
  [], [], [], [],
  [-5538, -2189], [-12278, -2495], [], [],
  [], [], [], [],
  [-5731, -1213, -9386]]
private def B9 : List (List Int) := [
  [], [], [21793, -17737], [],
  [], [-9792, 26159], [], [22235, -17769],
  [], [-27501, -856, 364], [], [],
  [], [-10032, 12351, 11344], [], [],
  [], [], [], [-16324, 20448, 19522],
  [22746, 223, -7439], [], [12141, 13043], [],
  [], [-30076, -940, 404], [], [],
  [], [], [10903, 12051], [],
  [], [], [], [],
  [], [], [-8550, 22873], [22795, 38, -7072],
  [], [], [], [],
  [], [22474, 226, -7145], [-14103, 17649, 16743], [-32538, -600, 342],
  []]
private def w9 : List Nat := [44985, 79493, 80523, 100239, 120000, 80991, 120000, 0, 45000, 82128, 104123, 94343, 98544, 100906, 0, 0, 45000, 97324, 102873, 66714, 90840, 0, 0, 0, 45000, 74719, 83688, 92190, 0, 0, 0, 0, 45000, 91518, 79176, 0, 0, 0, 0, 0, 43226, 59191, 0, 0, 0, 0, 0, 0, 38878]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 3 = true := by decide
private theorem fast9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.fastRow E9 (SevenPointCertificate.resZ E9 A9 B9 w9)) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9 fast9

/-! Shift 13. -/
private def E10 : List Nat := [0, 2, 4, 7, 8, 16, 17]
private def I10 : List (Nat × Nat) := [(0, 11), (2, 8), (3, 10), (6, 12), (7, 13), (13, 3), (14, 0)]
private def A10 : List (List Int) := [
  [], [], [932, 1730], [-154, 7453, 16662],
  [4341, -11079], [833, -522], [], [],
  [-395, -948], [], [-6127, -15555], [],
  [], [], [], [],
  [], [], [-433, 7086, 15975], [],
  [19433, 2931], [], [], [],
  [], [], [], [-1115, -6449],
  [], [], [], [],
  [], [-60, -317], [], [],
  [], [], [], [],
  [60, 3374, 7592], [3171, -9484], [], [],
  [], [], [], [],
  [-342, -410]]
private def B10 : List (List Int) := [
  [], [], [-9817, -28386, 16335], [],
  [], [22392, -5309, -16003], [-16274, -3641, 17847], [715, 29927],
  [], [], [], [],
  [], [25736, 6579], [], [1120, 26772],
  [], [], [], [-17152, -3915, 19402],
  [], [], [], [-11521, -12307],
  [], [], [], [],
  [-7795, -8439], [], [], [-8993, -26569, 14986],
  [], [], [], [],
  [], [], [18047, -5372, -13481], [-16341, -3628, 18572],
  [], [], [], [],
  [], [28882, 7331], [24791, -6152, -17669], [-8423, -22337, 14014],
  []]
private def w10 : List Nat := [45000, 75193, 61358, 103339, 106320, 80666, 90169, 0, 44947, 84100, 106024, 120000, 120000, 84718, 0, 0, 45000, 105790, 104718, 85702, 100687, 0, 0, 0, 45000, 69431, 93185, 73462, 0, 0, 0, 0, 45000, 88738, 71768, 0, 0, 0, 0, 0, 41547, 76684, 0, 0, 0, 0, 0, 0, 44985]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 3 = true := by decide
private theorem fast10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.fastRow E10 (SevenPointCertificate.resZ E10 A10 B10 w10)) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10 fast10

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 4, 6, 7, 8, 15, 16, 17]
private def I11 : List (Nat × Nat) := [(1, 8), (2, 9), (3, 11), (5, 12), (6, 13), (7, 14), (12, 3), (13, 0), (14, 1)]
private def A11 : List (List Int) := [
  [], [917, -73], [], [-3754, -15943, 27600, 7239],
  [4304, 19681, -9921], [6112, -807, -20796], [4085, 9774], [-2013, 7032],
  [851, -2159], [], [], [],
  [4032, 18408, -9505], [6667, -600, -21450], [19945, -18600, 7703], [422, -2069],
  [1576, -5813], [-7861, 10581], [], [],
  [218, 38], [15884, -14983, 6275], [-4300, 14730], [-3186, -9921, 17694, 5556],
  [-2979, 3949], [], [2453, 6078], [],
  [], [], [], [],
  [-3497, 447], [], [-5219, -1516], [-3302, -345, -3124],
  [], [], [], [],
  [2911, -624], [], [-3494, -950], [-5708, -707, -5344],
  [-1927, -7325], [], [], [],
  [], [], [], [-538, -119, -350],
  [597, 919], [], [], [],
  [], [], [], [],
  [7126, -6644, 2714], [-2156, 7375], [530, -7740, 13303, 1522], [],
  [], [], [], [],
  [], [], [-2451, -2254, 4458, 2964], [2074, 9492, -4734],
  [], [], [], [],
  [], [], [], [],
  [874, -114, -3717]]
private def B11 : List (List Int) := [
  [], [], [1789, 26955, -5815, 6245], [],
  [], [], [-9043, 18105, -5296], [-1852, -11990, 11516, 12311],
  [-17152, -5697, -6411, 18285, -7282], [-8238, 12014, 8757, -32788, 1197], [], [],
  [], [], [], [4695, 5350, 21396],
  [-11115, 22994, -7804], [-2678, -16797, 15773, 14960], [], [1374, 27015, -5413, 6031],
  [], [], [], [],
  [-14766, -4648, -5487, 15841, -6222], [-19018, 14993, 10077], [6352, 6845, 27623], [996, -4314],
  [-330, 9937], [1511, -2988], [], [],
  [], [], [], [],
  [-7175, -1381], [1222, -5564], [], [3431, 10855, 5161, -28987, 2559],
  [], [], [], [],
  [], [1811, -5560], [-2556, -827], [-388, 7721],
  [1442, 29813, -5959, 6581], [-12820, 9439, 8414, -24394, 568], [], [],
  [], [], [], [],
  [], [-15087, -6414, -5382, 15418, -7052], [-21587, 16804, 11224], [4038, 5052, 21844],
  [], [], [], [],
  [], [], [-3168, -17982, 16944, 15740], [-18694, -5396, -7079, 20240, -7379],
  [-18864, 15131, 8819], [-6075, 5350, 1921, -28353, -2950], [], [],
  [], [], [], [-8782, 18008, -6016],
  [-3892, -15175, 15034, 14165], [-16108, -4879, -5617, 17520, -7803], [2214, 29464, -6738, 6938], [-7143, 13000, 11283, -21169, 5018],
  []]
private def w11 : List Nat := [45000, 51688, 79870, 64896, 92113, 94765, 92507, 95756, 81974, 0, 45000, 80131, 92783, 93130, 79482, 94354, 82527, 73217, 0, 0, 44996, 93630, 108226, 94385, 90806, 85598, 75339, 0, 0, 0, 45000, 69848, 70892, 90741, 75110, 97079, 0, 0, 0, 0, 44556, 74018, 75626, 72277, 83525, 0, 0, 0, 0, 0, 45000, 94028, 86810, 85866, 0, 0, 0, 0, 0, 0, 39884, 72956, 59696, 0, 0, 0, 0, 0, 0, 0, 43011, 73124, 0, 0, 0, 0, 0, 0, 0, 0, 44269]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 5 = true := by decide
private theorem fast11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.fastRow E11 (SevenPointCertificate.resZ E11 A11 B11 w11)) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11 fast11

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2969450, [79241, 72326, 75354, 68589, 82392, 72042, 71532, 57486, 58650, 91001, 66988, 76943, 65710, 64185, 78835, 90085, 60612, 77029, 81446, 67952, 82727, 75628, 70397, 64049, 96542, 60583, 71793, 81581, 58126, 81426, 76923, 70509, 79408, 68697, 72065, 61460, 89825, 94734, 81884, 72695]),
  (3088186, [41993, 121559, 61998, 78444, 93633, 77534, 74769, 85149, 60006, 40407, 89804, 69259, 103104, 75935, 111045, 87469, 85153, 59914, 26055, 70920, 80341, 69864, 59969, 102947, 108933, 68720, 81961, 103659, 95108, 47637, 65904, 95740, 87953, 77284, 57526, 44330, 49973, 78270, 98299, 99618]),
  (3026023, [89807, 97874, 75353, 90662, 76776, 62508, 88654, 58721, 74985, 57685, 47247, 101831, 110885, 48568, 66255, 46998, 55896, 46882, 92875, 67593, 123730, 81356, 100737, 74296, 29766, 85435, 66924, 122217, 100425, 89979, 100796, 57718, 51563, 57593, 69358, 67097, 93886, 57455, 61895, 75742]),
  (3006930, [49816, 97476, 93110, 71782, 85158, 65466, 83265, 82046, 51618, 38384, 71646, 37603, 101797, 65024, 93754, 64559, 89682, 56154, 29867, 59789, 89673, 63020, 68415, 106376, 124285, 66424, 88814, 95729, 83716, 50185, 71816, 96443, 77827, 88564, 63711, 71615, 38287, 88843, 86851, 98340]),
  (3004592, [128095, 95233, 69440, 75602, 54268, 55813, 122209, 86673, 92846, 44502, 69827, 64014, 78150, 100437, 57115, 64130, 91595, 90367, 96545, 81243, 49947, 64831, 48783, 85357, 96233, 70111, 111244, 72698, 24961, 72092, 77000, 75799, 69108, 81058, 82352, 43349, 87814, 52885, 57848, 63018]),
  (2667724, [72367, 73272, 77755, 89874, 70051, 67792, 55921, 81486, 69445, 78873, 98352, 73219, 87952, 84395, 44415, 40319, 90161, 90008, 60491, 54465, 60521, 70445, 85614, 15213, 65645, 58425, 81146, 48395, 64788, 61811, 30291, 13924, 47167, 57133, 63995, 57286, 52328, 76036, 101733, 95215]),
  (3059986, [83662, 59611, 75037, 84211, 93131, 83169, 78667, 66986, 85875, 83692, 92850, 62931, 76129, 59162, 98139, 69204, 101666, 87164, 39004, 65397, 66864, 118783, 30954, 81823, 43205, 72076, 101411, 73960, 68236, 137804, 69531, 85201, 59479, 66974, 72713, 102492, 63059, 82577, 88608, 28549]),
  (2962557, [42051, 36130, 87633, 101411, 38136, 48223, 91352, 64656, 105769, 101463, 58594, 61843, 48779, 102010, 60165, 80011, 102050, 57463, 69687, 77292, 47886, 66036, 87295, 67946, 78365, 101549, 67850, 98340, 110517, 71667, 81317, 96276, 66921, 71193, 32265, 53660, 94305, 98025, 69904, 66522]),
  (2820027, [90885, 40093, 39940, 88891, 78699, 117013, 74152, 69947, 78866, 32326, 76688, 88981, 37489, 82801, 61699, 90786, 49018, 67547, 61489, 76673, 70430, 79916, 47077, 66339, 82165, 54327, 52798, 94229, 104904, 56369, 68062, 39769, 86086, 97583, 84351, 97784, 56160, 80219, 21524, 75952]),
  (2952616, [82166, 81575, 75738, 76253, 52824, 92019, 63563, 79861, 95028, 90836, 57261, 110760, 44182, 52236, 73904, 37066, 94104, 64268, 72658, 66104, 78225, 78498, 84835, 106108, 105753, 39093, 49656, 24641, 98171, 63311, 67281, 110488, 72991, 41914, 108268, 76274, 84347, 53857, 76925, 69574]),
  (2774010, [66041, 85683, 76264, 39460, 91565, 83556, 53354, 15590, 65849, 55360, 76550, 45652, 37148, 82814, 62996, 82150, 81591, 72674, 86826, 79592, 64869, 75967, 73059, 67681, 53104, 105892, 43466, 80404, 47473, 59960, 75077, 99916, 56093, 74015, 75393, 96969, 74593, 11708, 105553, 92103]),
  (3036091, [39235, 69284, 41801, 87925, 81933, 83483, 97637, 116123, 63339, 82452, 63825, 70026, 74117, 80744, 79588, 96234, 93568, 52645, 95779, 78493, 89374, 44902, 104669, 97553, 48360, 76066, 66581, 65354, 22369, 86922, 46047, 62627, 107124, 62185, 71645, 121539, 78736, 83533, 72422, 79852]),
  (2791447, [84998, 27840, 60722, 76520, 86957, 97616, 58003, 66056, 74068, 50826, 89137, 71397, 52964, 74649, 85468, 71455, 35930, 59056, 77272, 54871, 48122, 83952, 53648, 78531, 80586, 65476, 83341, 102124, 107526, 44637, 59700, 38500, 112159, 80623, 97001, 91006, 64430, 63246, 7176, 73858]),
  (2962197, [70022, 97056, 82053, 74968, 96917, 77152, 53154, 102070, 97613, 101921, 56041, 52909, 107131, 48551, 70394, 92484, 52564, 98839, 57349, 97101, 62385, 57854, 58997, 48154, 62698, 81275, 57858, 31345, 76306, 39556, 120072, 75884, 75304, 113005, 57171, 91035, 85377, 73346, 58018, 50268]),
  (3112258, [39673, 59183, 47280, 92424, 81288, 70329, 86189, 125262, 69958, 72633, 64220, 84272, 71840, 60290, 87125, 110956, 86591, 60764, 105300, 70496, 73005, 45481, 114508, 103073, 55443, 83871, 89551, 65572, 28076, 92801, 57291, 58186, 103030, 57950, 75018, 125840, 79912, 77446, 79709, 100422])
]
private def row1 : MatrixRow := [
  (2945961, [77792, 69237, 83429, 60041, 74042, 53849, 70224, 57605, 56884, 82964, 79644, 79156, 71441, 70828, 79609, 88934, 68735, 83346, 86901, 64240, 90676, 60383, 73812, 73458, 82862, 52919, 68756, 80757, 78491, 79146, 83780, 68835, 85339, 59653, 64582, 72586, 82108, 83171, 68684, 77062]),
  (2976952, [34674, 110746, 69285, 63404, 90445, 76100, 89849, 59585, 40323, 38079, 67626, 58447, 108679, 78851, 79336, 67048, 74447, 39455, 38775, 69678, 77213, 70524, 47574, 94262, 116957, 79225, 105402, 62545, 102114, 66093, 74321, 96464, 95453, 82533, 63721, 67687, 37600, 95651, 93864, 92917]),
  (3022254, [85096, 96437, 91124, 69685, 67466, 102415, 95692, 66869, 53574, 75019, 41295, 108678, 97708, 32592, 83827, 33133, 67218, 56343, 98256, 63032, 95234, 86051, 78432, 83458, 43542, 113727, 63966, 117393, 76249, 73274, 83340, 36079, 43617, 86928, 68551, 63287, 92507, 90402, 70516, 70242]),
  (3071486, [85949, 78943, 86357, 48861, 60593, 64487, 58881, 131852, 40843, 87574, 76932, 67452, 48662, 111661, 75562, 80993, 47717, 72501, 70712, 91365, 88724, 122175, 95363, 70621, 46418, 76031, 66928, 63886, 77338, 100034, 75377, 101174, 70844, 97701, 87461, 31819, 61741, 79728, 66621, 103605]),
  (3079446, [105765, 86049, 81020, 77504, 64446, 54082, 113567, 80200, 88134, 39146, 84765, 88897, 76578, 97017, 61541, 55507, 105953, 110140, 91367, 77547, 52560, 72463, 35903, 87865, 99182, 79313, 92699, 72365, 14676, 82718, 88799, 71666, 82611, 92686, 80135, 44569, 94458, 63873, 52088, 79592]),
  (2729772, [66983, 62963, 56395, 80710, 88008, 63952, 61614, 70170, 96632, 74952, 104477, 67767, 91905, 68550, 54595, 41660, 94127, 92864, 75412, 47907, 73701, 67842, 97688, 25314, 63612, 50903, 76562, 48449, 75806, 56179, 32401, 28770, 65638, 83058, 68123, 34826, 49869, 77552, 107837, 83999]),
  (2986812, [78138, 52933, 76996, 76743, 98899, 68790, 81979, 56365, 71928, 89690, 85881, 62163, 85250, 58103, 94047, 85628, 104489, 87782, 42497, 70031, 57927, 107878, 36366, 89221, 30084, 59115, 98387, 77988, 80593, 128228, 57247, 82282, 46612, 57490, 94651, 91365, 68554, 83533, 82791, 28168]),
  (3011746, [70648, 76584, 74421, 72162, 88543, 85438, 47680, 112698, 91717, 90197, 32890, 47299, 114802, 60558, 79395, 80121, 70605, 120401, 59812, 114286, 71621, 56514, 46878, 52176, 70390, 75494, 58769, 42944, 87546, 63307, 117474, 72244, 87514, 85269, 56475, 92148, 96108, 59670, 61671, 67277]),
  (2628283, [71027, 40609, 38997, 96852, 76181, 98233, 60598, 65636, 66282, 30936, 75762, 74952, 40031, 67283, 65818, 70131, 25198, 61349, 68469, 76476, 50646, 83700, 65638, 70704, 86285, 52999, 59718, 90520, 93523, 66856, 56899, 54936, 81941, 96924, 67440, 85139, 64800, 63746, 8924, 56125]),
  (3054924, [82539, 97866, 91835, 80189, 74334, 91073, 77676, 80082, 107814, 90546, 75201, 120406, 49997, 54675, 78528, 50125, 83555, 58741, 79910, 66897, 75779, 88356, 86548, 99597, 109409, 50412, 41740, 22058, 92451, 63106, 60679, 102801, 63204, 38056, 103670, 84550, 80488, 60681, 67550, 71800]),
  (2831503, [57575, 77938, 83418, 38318, 84123, 94584, 61121, 17801, 74376, 65675, 70037, 52156, 40569, 80227, 64812, 87066, 88925, 74761, 80424, 88265, 81984, 59903, 72460, 55336, 62515, 99761, 57379, 89198, 43694, 67220, 78896, 99514, 53169, 82205, 86783, 95503, 63903, 5368, 102368, 92173]),
  (3013152, [89190, 96393, 91663, 82125, 53490, 89213, 69958, 84559, 98995, 89385, 63399, 118019, 39917, 50083, 78692, 38597, 81486, 61724, 81553, 64393, 60519, 65572, 79795, 103532, 102330, 50477, 44796, 21363, 100838, 69239, 62837, 103298, 69302, 38642, 116196, 90843, 81375, 65526, 85521, 78317]),
  (2879191, [96438, 23025, 47179, 108597, 86763, 116546, 85297, 76877, 73718, 32991, 91507, 82189, 42822, 68040, 63874, 90956, 26635, 71533, 58886, 79547, 65409, 72861, 59294, 61584, 85569, 61706, 71150, 93533, 103001, 64823, 62323, 64086, 79414, 81014, 73480, 96091, 65911, 72397, 28108, 94017]),
  (3092267, [79212, 76596, 86096, 85134, 96172, 99640, 34455, 103835, 89698, 90155, 50373, 47749, 125722, 64137, 74291, 91550, 59371, 112723, 74931, 99634, 67375, 54884, 73780, 59266, 88796, 88018, 66540, 37720, 84021, 66788, 135264, 70436, 69358, 86701, 56442, 82072, 81860, 66241, 65972, 49259])
]
private def row2 : MatrixRow := [
  (2982928, [83721, 73473, 85494, 63989, 87623, 59484, 77820, 66304, 67862, 92102, 65523, 72683, 58119, 58974, 79273, 90033, 71456, 88443, 68131, 73046, 88921, 58146, 86192, 72126, 86233, 57322, 82775, 87789, 74392, 67078, 66885, 77610, 79322, 73665, 68496, 69749, 76052, 85465, 75656, 65501]),
  (3079194, [75371, 106337, 82966, 95538, 74682, 105107, 92076, 63931, 62403, 73191, 53553, 111063, 117924, 38387, 95031, 61463, 76332, 53592, 95816, 68324, 99645, 92230, 91429, 65628, 31664, 88693, 72413, 115829, 87136, 59682, 66751, 67791, 66334, 70134, 55350, 38609, 107376, 63236, 52156, 84021]),
  (3056028, [49298, 40129, 83817, 119009, 31866, 54078, 85230, 47423, 102325, 94935, 61858, 68145, 47808, 120338, 76723, 64124, 111443, 68291, 57091, 76820, 69552, 71232, 78742, 56301, 84758, 115774, 57313, 91214, 91187, 67836, 103804, 83009, 83979, 75074, 50823, 59266, 90716, 110506, 79272, 74919]),
  (3081559, [68289, 68924, 71173, 21243, 85554, 59742, 61414, 132340, 62497, 78473, 89004, 77011, 52279, 107170, 76878, 75466, 50954, 67880, 74294, 84406, 99744, 121274, 86110, 61704, 54403, 93509, 62731, 72107, 83532, 106377, 67837, 96034, 90002, 103562, 91850, 17515, 70353, 80525, 72977, 84422]),
  (3031979, [107865, 95753, 70481, 77570, 67468, 38833, 113696, 82903, 103107, 43871, 71406, 75247, 82230, 100300, 49225, 57288, 90861, 102240, 103586, 93424, 55323, 66932, 32118, 85224, 90254, 62318, 96998, 87410, 20103, 68695, 78401, 76589, 72352, 76682, 104570, 45295, 88550, 75165, 52692, 68954]),
  (2673275, [75045, 77899, 60120, 87486, 70255, 70253, 58785, 76964, 81473, 77102, 113381, 56222, 82808, 80189, 64443, 33482, 86615, 92987, 68840, 47265, 65497, 59313, 97620, 23713, 51438, 53644, 81079, 40647, 71546, 63845, 24911, 27456, 58345, 71919, 55739, 48085, 58889, 72702, 104478, 80795]),
  (3077754, [36548, 67363, 42349, 81633, 72162, 77685, 92079, 122843, 83914, 74059, 54961, 80694, 70750, 78383, 74423, 113861, 93969, 47340, 90408, 53492, 83105, 56715, 114866, 93542, 56520, 78000, 82204, 72648, 21771, 91928, 63608, 53047, 107445, 58483, 70577, 132527, 75034, 78478, 85512, 92828]),
  (2959635, [82875, 70660, 87914, 86663, 108255, 87438, 59496, 103505, 86085, 103800, 55650, 60342, 132349, 70727, 66273, 90471, 49467, 90309, 56635, 93073, 70130, 60467, 65501, 54313, 82169, 93288, 38673, 26562, 56823, 50274, 116344, 83410, 76347, 74669, 60974, 84663, 62040, 64716, 45136, 51149]),
  (2837269, [103853, 34741, 43637, 85491, 80694, 107313, 71185, 76968, 66770, 35453, 79422, 69335, 38877, 75778, 59084, 72808, 61954, 71669, 59446, 68213, 71437, 77524, 51272, 62614, 83078, 51608, 52085, 98799, 113832, 60773, 66595, 46344, 87994, 106100, 86571, 109709, 68312, 77252, 16539, 86140]),
  (2961367, [68950, 100742, 84315, 75158, 55181, 92294, 70657, 83799, 107921, 90526, 64406, 113050, 41518, 49382, 83273, 40594, 69325, 67660, 77017, 68905, 63825, 78392, 76269, 109333, 103656, 44911, 35857, 26450, 93609, 69891, 60918, 101264, 62977, 32432, 114385, 81520, 85445, 65039, 77887, 72634]),
  (2859055, [53498, 74857, 102308, 46309, 80332, 84222, 44569, 17656, 63367, 60255, 84156, 61087, 42246, 76158, 67656, 93771, 81255, 76167, 89070, 91133, 68314, 64872, 67272, 61430, 61268, 110319, 69453, 85235, 48338, 62566, 83588, 93511, 55409, 81124, 84595, 93900, 75103, 0, 106531, 96155]),
  (3015856, [79479, 72961, 74007, 77062, 51061, 102831, 46971, 74744, 96777, 89269, 63232, 118553, 54341, 36802, 74661, 46166, 103753, 54694, 93611, 74313, 64983, 78184, 87794, 109677, 116596, 39487, 52808, 29124, 87747, 81444, 72942, 103326, 62901, 59171, 112358, 67770, 73361, 70850, 89906, 70139]),
  (2796039, [88754, 42748, 42633, 94178, 72177, 114593, 77781, 67322, 61451, 40091, 90730, 103972, 33071, 73474, 53594, 88038, 37173, 84956, 47222, 73816, 40943, 78427, 61907, 84774, 83053, 62956, 69587, 101625, 98681, 63010, 78082, 32520, 97879, 95433, 66298, 84547, 58834, 53352, 37065, 59292])
]
private def row3 : MatrixRow := [
  (2982810, [83021, 73489, 81509, 66376, 89688, 62929, 81146, 56103, 58302, 89624, 65318, 82031, 64485, 71198, 78891, 90266, 56773, 74040, 81615, 73801, 85432, 68530, 68589, 62807, 88845, 64050, 87352, 64809, 72843, 79259, 68843, 70013, 86813, 68282, 65798, 69198, 83272, 88393, 84583, 74494]),
  (2699021, [63338, 74985, 69024, 73581, 80058, 63256, 62712, 74000, 95864, 64163, 111506, 68024, 87159, 76130, 48491, 38438, 88300, 108273, 70769, 56551, 72590, 69652, 91851, 23916, 52297, 55527, 76912, 47853, 75596, 55189, 28363, 23651, 54944, 59796, 58272, 58397, 47119, 87690, 94524, 90260]),
  (2958057, [89458, 54329, 68780, 81625, 70224, 76648, 80547, 62392, 73296, 75653, 87912, 40864, 86857, 56982, 86262, 90492, 90270, 82007, 43284, 65149, 69911, 139233, 43570, 92846, 37785, 65904, 96241, 62524, 72294, 122400, 55163, 84574, 45461, 52463, 76972, 100383, 78368, 84328, 86749, 27857]),
  (2952634, [54791, 40744, 91135, 120535, 31665, 36538, 85548, 67939, 102393, 103506, 53519, 61863, 45455, 108307, 59457, 84014, 102315, 50489, 68325, 88401, 61480, 75786, 77008, 65647, 75622, 101028, 58343, 92827, 102343, 63897, 87828, 82367, 66913, 66580, 31809, 59817, 80331, 98297, 79293, 68479]),
  (3134212, [76737, 78435, 87921, 55504, 66516, 73168, 56851, 123665, 38648, 83181, 83460, 75461, 49244, 121705, 81255, 66182, 50680, 82481, 71857, 80706, 93995, 112488, 101054, 62793, 48381, 96830, 79251, 60753, 77159, 106105, 84157, 112705, 84697, 94008, 99809, 33754, 46124, 79070, 62010, 95412]),
  (2916362, [65888, 81858, 83806, 66981, 61504, 90571, 57739, 78880, 100568, 93807, 65802, 117833, 44183, 49202, 72762, 32727, 89363, 55076, 75659, 55018, 76436, 74974, 80379, 105852, 113134, 41400, 46151, 24904, 89673, 74002, 70261, 105297, 63317, 39891, 105941, 75312, 86528, 58638, 65861, 79184]),
  (2846264, [75199, 85682, 78412, 38191, 98155, 89255, 61561, 20895, 79213, 57731, 67728, 51495, 42816, 82973, 83484, 88172, 86976, 68803, 93719, 87772, 60498, 57439, 63713, 64518, 51915, 110675, 35985, 84304, 53589, 60292, 67742, 102994, 62449, 75084, 83427, 90094, 62639, 21882, 108029, 90764]),
  (3147441, [42326, 62273, 44310, 93498, 87359, 77350, 87378, 128424, 87568, 71147, 53671, 81516, 67567, 58951, 81772, 106344, 97731, 63201, 95296, 70665, 78954, 49203, 107931, 86903, 54207, 76439, 77873, 87323, 28305, 86775, 55102, 66271, 119485, 66921, 82597, 124300, 80350, 80164, 91707, 88284]),
  (2962795, [72824, 68985, 75799, 64446, 92628, 96951, 47924, 109899, 85227, 91273, 48133, 55699, 130288, 64048, 78524, 84197, 62022, 103664, 68929, 105483, 72918, 47300, 61986, 54526, 80540, 79661, 53758, 26948, 81219, 61721, 125836, 69378, 71510, 85312, 53909, 82774, 80827, 62067, 57281, 46381]),
  (3075513, [83751, 82727, 62187, 52908, 97577, 91309, 67507, 103713, 87094, 111132, 60231, 58704, 126158, 72909, 76253, 73033, 61295, 109215, 45468, 97862, 50804, 54221, 75237, 59093, 76922, 80633, 66879, 39201, 87086, 56932, 130330, 75584, 76247, 96604, 52307, 93571, 99068, 61264, 67334, 55163]),
  (3082928, [32364, 67204, 38519, 69902, 72588, 74155, 80256, 109902, 85035, 94916, 62116, 73820, 75453, 88283, 91819, 99222, 94098, 52650, 100233, 64024, 75562, 61679, 104557, 102923, 53729, 66026, 90842, 86781, 30104, 83020, 65631, 40843, 118776, 62694, 78296, 126493, 76670, 73455, 67490, 90798]),
  (2835766, [72472, 94716, 81627, 50701, 87986, 80356, 44534, 15939, 75586, 66521, 80622, 45054, 42484, 76657, 64232, 96283, 74596, 66606, 84245, 84504, 62010, 64351, 71336, 62856, 48406, 107217, 55375, 89998, 51814, 54445, 74628, 98546, 54824, 80411, 84192, 97252, 79525, 20038, 98183, 94638])
]
private def row4 : MatrixRow := [
  (2960332, [81588, 80248, 74758, 67950, 69154, 65510, 64344, 61566, 55148, 90706, 70535, 77099, 68536, 71412, 80258, 85599, 61109, 88175, 97951, 65222, 81834, 68742, 64831, 63402, 91335, 65188, 74791, 83829, 71685, 77949, 70301, 77103, 83602, 60260, 69688, 77604, 70336, 91338, 77540, 62106]),
  (3078985, [52110, 105891, 70399, 86768, 66369, 62067, 60432, 92221, 57001, 49248, 89267, 64154, 114292, 73865, 85615, 72505, 77190, 60630, 31233, 90304, 75403, 66369, 50290, 107119, 111895, 64064, 85429, 108353, 99919, 53235, 63027, 101664, 90370, 77196, 65762, 78105, 43848, 72203, 108812, 94361]),
  (3045024, [93576, 80448, 80421, 81394, 68132, 78999, 81472, 59703, 69291, 63269, 44800, 129944, 124130, 60445, 83709, 40802, 55869, 58687, 104940, 68972, 104240, 78473, 88758, 88857, 31441, 94879, 68237, 104779, 89278, 83121, 70907, 70795, 50432, 91619, 37300, 78075, 82393, 59659, 67991, 74787]),
  (3136611, [98401, 85300, 85188, 91659, 78048, 78075, 105328, 54208, 68651, 86541, 46746, 107470, 127149, 47972, 63602, 33885, 62151, 55060, 102195, 67096, 111384, 99622, 86392, 82804, 43449, 98015, 63461, 105904, 88181, 73623, 70688, 68389, 77810, 85109, 56166, 82470, 82549, 58026, 70077, 87767]),
  (2981611, [111049, 81705, 57812, 53986, 68102, 41330, 101392, 80915, 105252, 51480, 74859, 72381, 84868, 102932, 72529, 55179, 84645, 74676, 100706, 82879, 37783, 81348, 53212, 91363, 93723, 70491, 120465, 86001, 24299, 56917, 80233, 72072, 81369, 72482, 88419, 44998, 98909, 58030, 48279, 62541]),
  (2757276, [66128, 78459, 77189, 90801, 86302, 52235, 53481, 74124, 85690, 74809, 110989, 70978, 80765, 65614, 41903, 40100, 78200, 92900, 76953, 37644, 61686, 65371, 86688, 31882, 46634, 56962, 86526, 45502, 77175, 41790, 46781, 33536, 60255, 91598, 82288, 63449, 57037, 88073, 112298, 86481]),
  (3040475, [80511, 39942, 77848, 85086, 85001, 76459, 75510, 59714, 70595, 76554, 102353, 64726, 78394, 55973, 110141, 85296, 100309, 78431, 55361, 67246, 71763, 107611, 33592, 95871, 35209, 72192, 114064, 58013, 80286, 119868, 81663, 78431, 40812, 62775, 82992, 96191, 70839, 85706, 83280, 43867]),
  (3084573, [53284, 44908, 101292, 114720, 47925, 59499, 71230, 55658, 91991, 86700, 60814, 66606, 50956, 102525, 63652, 79459, 121746, 63411, 79963, 100532, 50902, 78232, 105086, 69608, 82494, 97212, 67329, 94082, 108240, 61571, 95764, 79407, 83481, 72354, 49847, 52571, 88951, 100658, 79336, 50577]),
  (2823547, [68150, 48657, 44494, 109182, 82764, 120099, 77399, 60558, 74957, 30486, 91847, 85804, 40896, 77924, 60641, 81683, 21390, 73047, 64232, 86334, 65726, 72018, 59847, 65342, 82203, 47001, 57815, 95012, 99853, 79531, 69686, 42746, 91174, 101116, 78842, 86755, 66040, 69461, 22673, 70162]),
  (2923974, [67841, 103663, 80035, 74530, 53150, 82491, 68443, 69687, 112700, 99521, 58097, 115172, 45808, 40416, 88686, 48353, 79257, 50304, 68408, 73970, 60238, 71133, 81485, 90535, 108306, 41010, 52314, 23750, 92802, 90324, 64468, 96620, 59110, 48658, 111624, 72578, 78664, 52735, 62010, 85078]),
  (2738431, [61994, 78175, 78121, 39982, 87250, 91992, 58068, 11134, 61975, 61293, 72533, 35917, 43099, 74050, 68069, 88310, 78870, 64735, 85063, 91319, 71468, 53793, 71316, 72732, 52196, 112926, 48280, 76598, 45305, 60753, 75769, 90067, 57713, 67009, 88963, 82585, 69067, 14798, 101110, 94034])
]
private def row5 : MatrixRow := [
  (2953547, [78956, 73256, 72233, 63518, 59251, 62761, 68857, 63195, 52484, 84476, 75924, 84893, 69735, 74189, 80308, 85004, 57159, 91934, 89744, 69390, 82141, 70633, 76448, 63283, 89888, 57532, 72310, 83312, 69439, 77170, 82288, 75077, 82085, 68920, 62164, 84127, 76114, 80736, 82605, 60008]),
  (3079783, [41211, 106452, 69844, 82834, 78029, 71621, 86357, 88829, 34169, 67335, 103572, 61999, 111055, 76339, 84152, 63622, 77403, 51463, 42384, 85869, 74722, 74192, 53821, 117364, 127411, 77696, 72158, 96651, 86738, 52295, 67821, 85332, 75198, 86401, 66279, 78959, 39256, 71734, 104347, 86869]),
  (3118798, [100090, 82908, 76301, 85158, 58966, 89026, 94908, 54512, 73889, 80754, 53876, 118905, 121684, 40199, 75097, 36397, 71547, 45160, 93571, 73300, 115632, 84415, 82188, 62668, 41965, 102777, 67540, 113039, 81999, 80533, 75889, 70187, 64566, 98113, 67794, 77057, 83582, 65412, 70402, 86792]),
  (3122779, [83044, 86308, 106573, 51590, 75754, 67889, 51333, 125934, 61759, 82528, 82676, 72749, 48213, 108037, 70478, 85082, 37346, 55724, 83026, 88592, 86194, 110024, 94289, 62850, 45324, 83004, 85219, 64000, 74790, 92085, 71784, 106824, 78276, 118626, 92941, 42085, 50472, 86489, 70203, 82665]),
  (3091560, [110070, 73702, 75032, 78841, 69819, 43096, 114414, 87051, 97382, 37227, 92082, 77727, 84805, 92164, 65995, 73425, 85672, 93834, 106353, 86918, 60134, 61279, 50526, 90185, 97959, 67441, 119545, 75287, 31685, 65705, 83586, 81837, 60196, 75715, 90693, 43154, 102134, 58994, 53431, 76465]),
  (2764491, [74392, 62712, 66972, 83881, 80575, 69372, 39819, 70723, 82210, 65925, 96018, 71176, 93134, 70765, 43375, 39164, 92338, 92129, 85959, 52995, 49203, 73688, 102122, 36149, 67852, 53906, 93471, 45334, 81830, 57695, 43992, 27002, 64455, 77494, 67788, 50433, 55585, 81027, 114603, 87228]),
  (3050320, [91883, 48315, 70237, 76549, 97121, 78205, 97208, 58145, 73156, 89579, 94720, 77869, 79039, 65337, 102127, 93028, 95356, 82155, 35495, 56881, 53546, 112413, 55116, 94429, 27140, 63524, 101572, 69328, 84121, 105162, 82051, 81488, 51373, 64448, 83093, 92475, 60917, 81217, 96983, 27519]),
  (2958405, [66846, 77134, 70519, 64158, 104823, 94026, 58890, 91099, 89862, 108858, 55059, 57019, 134856, 62659, 73724, 92200, 53404, 101007, 51702, 84536, 52237, 46359, 73435, 57631, 84288, 94559, 55473, 30231, 69776, 64223, 125161, 79235, 61349, 84408, 61147, 78072, 80284, 71172, 36417, 60567]),
  (2767823, [93838, 31875, 56651, 99067, 93809, 107366, 62159, 67779, 70828, 35148, 82729, 78057, 30368, 69573, 54726, 68881, 35122, 70421, 47266, 60501, 64275, 62628, 66555, 77209, 81352, 60312, 71956, 98360, 100890, 61811, 63094, 60019, 97744, 94760, 76807, 89459, 65290, 71356, 14905, 72877]),
  (2980578, [73730, 97846, 86456, 70395, 56256, 108048, 67955, 89401, 113395, 90696, 59293, 106158, 32971, 55604, 81315, 42971, 85159, 62218, 81901, 56921, 82344, 67176, 80858, 105529, 100463, 30702, 54561, 36354, 95344, 62028, 69911, 104646, 51102, 40031, 103226, 78453, 83585, 68297, 79452, 67827])
]
private def row6 : MatrixRow := [
  (3016183, [89533, 66853, 77774, 59427, 64201, 67453, 67972, 55748, 64956, 93956, 84881, 83450, 74258, 70000, 84605, 90966, 67834, 83224, 80676, 69551, 90837, 72630, 74214, 65797, 91365, 60503, 70959, 85604, 60887, 71585, 76438, 77250, 89920, 70877, 67837, 79139, 75699, 86421, 78242, 72661]),
  (3068167, [55059, 111256, 59710, 74183, 84286, 70479, 62120, 93135, 50601, 52636, 85055, 64692, 109331, 75567, 80051, 70727, 81163, 44611, 44520, 71492, 69140, 64737, 40846, 101380, 122103, 82590, 76504, 107840, 97606, 50908, 65095, 95460, 78793, 80738, 74430, 77330, 45395, 96939, 110958, 88701]),
  (3042302, [39152, 19782, 92788, 117784, 54419, 46183, 84344, 66868, 92432, 91814, 85335, 74754, 42851, 93390, 65731, 74126, 98295, 63693, 81690, 87558, 62003, 57564, 83789, 62625, 89775, 113814, 82723, 82972, 103158, 62769, 95078, 98601, 58485, 75256, 40342, 64535, 94000, 100503, 70678, 70643]),
  (3198215, [89917, 74610, 96368, 44933, 72453, 79323, 45529, 117891, 54841, 79021, 84826, 68687, 61737, 101867, 71506, 83738, 56570, 63973, 99724, 96749, 70878, 101237, 109074, 77240, 56232, 82303, 81052, 68743, 92231, 115280, 75215, 94514, 83614, 108140, 103747, 33505, 48043, 90332, 73453, 89119]),
  (3054128, [114092, 89061, 72439, 67954, 61589, 45760, 129964, 80104, 83482, 41241, 84113, 89413, 82257, 100443, 53269, 71661, 91217, 97959, 83857, 84236, 36180, 72586, 66152, 92252, 84614, 69128, 97037, 79940, 31723, 56105, 97281, 68092, 80883, 83987, 98689, 49066, 94646, 52135, 63075, 56446]),
  (2699380, [57538, 63939, 69037, 77380, 81578, 58518, 52637, 65369, 85956, 83180, 94698, 69940, 96888, 86767, 74108, 33394, 79282, 73212, 82077, 46636, 54739, 80247, 86731, 25128, 54015, 54186, 98297, 48057, 72694, 43128, 45207, 14103, 76848, 61770, 81160, 58565, 51827, 71002, 97742, 91800]),
  (3042622, [45547, 60835, 39125, 78237, 75998, 81231, 101426, 111234, 71497, 70086, 56008, 73234, 68728, 67279, 80277, 107692, 91909, 51364, 79930, 79335, 88793, 35980, 118911, 98281, 51293, 83504, 85279, 57626, 28854, 93286, 54979, 50487, 111554, 61072, 73573, 113097, 85544, 79559, 84792, 95186]),
  (2989997, [67661, 60821, 79833, 61524, 87485, 97955, 51019, 107533, 82265, 101475, 57725, 55399, 131506, 63620, 75568, 90249, 59959, 117843, 63828, 88140, 67687, 43662, 60380, 59737, 82668, 100497, 60451, 38437, 86875, 58760, 122105, 67370, 69563, 73891, 74528, 80157, 86380, 52985, 51994, 50462]),
  (2853690, [85468, 48152, 53241, 105070, 78717, 126395, 84623, 55088, 68451, 42924, 84626, 60461, 41199, 75851, 67986, 80388, 37216, 77546, 71626, 62973, 58386, 74458, 63028, 72371, 83379, 53914, 59641, 91371, 106102, 66910, 62757, 52398, 87662, 103567, 87058, 91330, 57676, 79422, 12165, 82094])
]
private def row7 : MatrixRow := [
  (2980310, [86559, 71934, 73804, 60896, 66045, 67054, 70566, 63495, 67183, 89066, 76208, 77147, 65828, 67289, 80380, 81548, 60833, 95610, 83067, 77753, 89806, 70499, 74511, 67843, 88827, 60497, 68531, 91059, 61634, 73781, 76442, 74587, 85535, 60984, 63490, 76922, 69966, 94982, 81315, 66834]),
  (3106411, [81436, 44822, 85005, 81356, 88962, 96220, 65457, 49917, 70283, 58902, 90593, 73616, 95595, 55587, 90278, 91133, 120708, 86444, 57752, 80244, 60319, 123434, 64479, 101254, 45441, 55651, 97779, 67875, 77324, 123888, 80836, 82489, 60525, 65743, 86326, 79900, 62230, 92462, 93039, 21107]),
  (3041792, [50455, 47044, 80717, 93986, 48740, 41322, 103426, 58574, 96599, 98827, 75973, 66594, 50109, 100514, 60643, 71179, 99169, 56264, 72650, 90347, 39557, 68705, 100658, 70130, 77379, 106667, 69226, 86743, 117856, 66627, 105385, 85057, 79712, 69954, 41500, 68763, 88368, 97056, 80496, 58821]),
  (3145409, [82944, 66179, 93579, 36470, 82324, 67362, 45661, 119180, 56614, 102739, 84268, 74346, 63068, 114034, 89195, 69279, 44550, 55156, 85077, 77116, 72736, 115667, 95673, 66710, 52702, 92505, 97513, 76653, 83854, 86151, 70520, 94413, 102286, 88315, 109234, 42267, 63375, 76025, 58702, 90967]),
  (3054066, [112313, 111995, 79006, 81612, 68377, 42083, 103652, 83764, 101060, 48499, 87550, 73267, 68725, 88590, 57741, 69570, 91529, 77857, 105104, 81181, 54036, 69329, 40625, 83210, 79970, 64275, 111552, 72233, 23252, 49364, 91414, 83951, 75678, 105050, 88009, 56714, 91400, 73045, 51133, 56351]),
  (2793657, [68886, 78342, 77335, 40838, 86466, 79272, 46249, 14976, 72752, 65236, 66172, 40682, 37331, 82840, 64840, 91342, 76770, 71837, 84476, 72906, 73645, 65477, 71499, 73451, 57829, 99066, 55723, 86122, 50265, 56654, 75127, 93270, 44317, 84858, 88605, 94142, 80851, 12942, 107968, 102298]),
  (3169099, [39853, 69034, 55065, 87413, 79207, 94617, 92394, 114294, 80367, 75127, 57784, 80961, 72480, 83464, 79300, 119145, 93628, 61575, 101168, 55254, 84598, 49917, 103251, 103126, 51612, 75235, 82021, 65411, 32356, 88211, 60718, 53570, 104787, 70042, 72396, 128026, 80293, 86417, 87259, 97723]),
  (3090625, [77757, 75393, 71042, 72918, 95148, 97219, 49095, 103607, 87801, 97323, 48865, 51265, 124677, 62408, 76222, 98453, 77901, 118745, 66302, 88014, 76216, 54278, 58021, 56999, 86454, 91020, 59068, 33564, 95498, 69996, 125816, 68370, 81615, 81339, 61005, 74128, 93696, 58458, 53312, 71617])
]
private def row8 : MatrixRow := [
  (2992259, [84436, 77724, 77766, 55300, 60277, 69042, 74888, 61300, 56029, 81979, 87975, 70197, 76091, 66682, 80756, 88031, 63005, 80368, 92011, 64386, 75175, 68218, 71893, 62435, 90335, 62820, 69287, 74503, 76125, 86393, 72855, 73817, 81268, 74540, 65082, 83282, 92712, 91778, 77026, 74472]),
  (3089735, [62113, 121871, 64033, 92886, 58776, 56767, 56396, 76894, 53651, 58557, 90177, 64770, 112248, 83611, 91482, 85688, 78099, 48447, 25688, 85823, 76094, 55912, 60291, 98555, 125488, 88947, 85703, 97835, 97389, 69095, 63128, 74277, 81193, 72131, 92845, 81125, 40305, 74581, 95487, 91377]),
  (3031071, [95384, 91343, 76900, 83576, 62805, 76497, 78377, 56814, 71433, 79126, 54414, 116866, 103282, 32401, 71047, 41353, 62227, 59571, 84121, 77501, 120485, 65311, 84533, 92281, 32353, 112503, 71899, 107640, 86854, 84341, 70899, 52848, 61023, 89469, 58874, 56953, 100445, 65250, 66763, 75309]),
  (3134462, [93392, 81012, 76501, 75575, 62978, 90615, 81497, 58207, 79376, 77483, 51470, 111089, 111982, 54835, 75164, 34404, 53201, 78236, 87209, 62756, 119710, 81834, 92881, 98587, 43058, 118899, 85180, 107572, 84165, 67678, 60685, 61924, 49719, 102073, 57080, 80151, 103554, 73232, 71545, 77953]),
  (3016986, [110911, 100121, 67006, 79496, 69123, 59901, 115938, 87788, 91362, 56016, 68356, 62966, 71341, 98195, 56305, 62573, 79850, 89436, 109213, 81412, 49137, 60097, 39910, 96277, 89010, 63424, 108822, 99527, 23917, 65479, 100064, 66102, 61432, 56649, 97324, 30337, 90666, 72012, 63648, 65843]),
  (2723736, [66021, 88668, 69120, 93574, 79216, 78399, 66639, 76385, 86937, 59846, 102196, 69920, 91353, 79224, 69359, 46368, 88042, 94514, 74236, 50346, 61777, 69288, 97246, 12589, 43442, 47927, 77677, 47831, 79774, 51199, 24098, 37582, 71247, 58853, 54456, 33642, 59960, 75007, 98755, 91023]),
  (3001806, [69404, 59039, 72059, 90086, 93942, 64144, 92742, 56902, 64446, 71128, 78824, 61100, 88909, 61789, 82872, 95812, 88304, 81348, 50354, 63300, 76228, 130160, 45386, 86952, 29929, 48377, 104407, 71796, 88509, 124075, 76612, 88005, 42093, 48402, 96441, 92540, 74273, 75828, 86096, 29193])
]
private def row9 : MatrixRow := [
  (2977116, [86279, 80324, 79804, 59317, 63058, 66100, 70092, 60004, 58944, 88364, 84159, 74455, 65193, 64378, 77649, 84217, 57123, 90026, 80212, 77833, 86298, 71768, 75867, 69387, 88075, 65959, 71008, 79944, 64045, 74124, 71840, 69385, 89494, 65625, 64530, 80025, 86477, 91735, 81583, 62416]),
  (3099893, [47520, 108930, 60477, 74726, 76945, 70009, 64444, 88224, 60437, 46818, 105775, 51029, 114321, 84856, 89378, 76240, 71352, 53706, 27502, 74475, 92239, 65012, 63417, 111859, 123589, 86273, 77634, 102179, 93586, 51511, 61692, 88293, 67202, 78500, 75940, 77793, 60854, 88384, 100015, 86757]),
  (3199012, [80832, 99374, 95456, 87410, 69793, 89636, 92232, 55569, 73098, 74857, 56112, 127525, 120640, 55402, 68873, 51185, 66523, 66017, 103039, 68082, 113383, 86441, 80696, 78921, 47842, 103700, 63828, 107770, 94565, 95716, 64986, 55231, 53386, 97045, 61617, 75904, 103211, 66944, 61983, 84188]),
  (3136633, [75493, 82627, 82668, 39149, 71197, 76444, 63629, 129939, 55887, 89069, 87211, 70475, 47828, 113533, 81987, 79914, 43460, 80494, 78429, 89433, 96472, 102976, 102234, 78123, 40240, 76615, 84005, 70931, 89601, 102015, 75397, 101890, 76846, 95220, 88350, 22463, 50358, 79103, 63746, 101182]),
  (3000865, [112024, 91092, 66076, 72534, 73613, 39381, 113949, 80267, 99836, 47951, 86599, 65803, 86672, 99112, 52986, 74773, 85553, 75617, 102156, 81359, 64132, 55661, 50106, 87003, 85484, 49088, 105837, 93714, 32411, 69411, 99321, 66801, 53766, 70409, 107404, 42839, 95282, 59094, 47472, 58277]),
  (2695920, [56510, 72319, 72481, 81317, 84109, 66451, 71891, 63628, 74887, 68747, 87226, 67549, 91949, 78329, 41940, 40483, 76069, 91707, 72926, 57493, 64597, 69802, 94242, 27770, 60073, 47774, 92000, 35784, 79147, 56308, 33644, 21605, 62191, 67803, 69295, 49165, 53806, 81131, 116336, 95436])
]
private def row10 : MatrixRow := [
  (2984049, [83170, 78410, 82687, 57191, 58175, 64810, 69626, 60301, 61043, 78529, 79369, 78806, 72398, 68665, 79159, 95799, 60151, 92869, 91685, 64077, 80187, 64224, 79546, 71828, 86630, 61936, 74239, 79299, 76771, 78811, 73918, 76133, 81351, 66217, 63676, 82916, 73685, 92669, 75785, 67308]),
  (3196806, [51467, 115514, 75885, 89077, 77802, 69413, 75239, 85492, 46449, 64168, 113011, 59822, 106537, 89239, 80424, 76477, 73383, 58577, 31796, 89568, 83281, 51452, 57843, 106467, 125673, 83792, 83337, 101370, 104060, 68202, 66572, 76180, 78612, 77851, 87443, 77436, 64481, 71430, 110967, 91017]),
  (2954138, [37753, 41198, 83311, 113082, 56468, 32569, 97927, 59289, 96722, 106076, 53164, 56640, 50356, 102110, 47285, 89681, 98234, 46980, 79214, 82502, 58900, 76086, 88684, 66472, 79276, 93326, 62768, 94787, 116330, 63994, 94345, 89398, 65598, 67269, 43000, 54270, 81780, 98271, 70853, 58170]),
  (3103572, [80230, 76994, 85500, 32159, 75196, 72964, 60299, 121845, 58577, 87321, 75502, 67587, 45390, 108849, 65744, 68944, 48210, 72055, 76562, 95464, 94751, 100964, 96236, 79475, 45184, 90498, 87232, 59199, 86475, 109189, 74263, 102565, 87422, 97855, 96912, 28433, 41355, 89939, 66171, 94062]),
  (2941470, [113153, 85735, 84673, 69465, 63597, 44533, 125688, 83223, 93665, 45534, 70376, 59162, 81918, 90974, 60861, 59949, 87956, 79567, 91359, 72917, 57179, 51670, 49395, 91667, 88328, 57490, 110801, 83438, 14363, 60380, 94918, 79573, 62666, 83101, 92306, 40044, 76331, 67852, 46057, 69606])
]
private def row11 : MatrixRow := [
  (2975646, [87230, 76144, 66299, 62376, 57429, 65309, 70242, 56735, 61673, 85365, 72223, 79371, 74100, 64920, 80206, 95841, 59461, 86117, 85445, 66316, 76688, 66449, 78727, 60313, 94409, 71558, 78599, 78214, 69086, 84954, 72694, 74111, 83585, 65798, 74100, 72885, 78074, 91623, 82322, 68655]),
  (2977000, [76079, 58082, 79587, 76261, 103838, 80417, 95814, 44873, 61076, 69246, 73323, 63997, 81900, 51260, 84092, 86282, 96056, 74836, 42880, 81876, 63483, 109144, 32780, 91942, 25884, 58513, 113067, 53626, 90423, 128539, 71437, 91985, 67968, 53441, 76469, 83682, 64976, 93396, 88859, 35611]),
  (2980298, [57503, 33435, 95924, 106197, 51194, 48490, 94798, 64101, 97786, 108179, 50440, 45426, 47608, 106421, 60197, 75347, 106135, 55264, 72054, 76649, 54486, 62827, 85651, 71318, 83647, 107315, 65876, 94983, 111386, 62097, 78268, 91952, 69889, 64992, 34433, 59501, 90353, 100072, 73703, 64401]),
  (3098203, [78606, 64318, 85559, 34035, 81692, 73758, 63194, 133029, 49067, 92140, 78593, 70740, 50531, 97464, 62316, 79574, 44262, 69458, 80616, 79453, 81774, 115223, 90820, 75492, 47176, 83380, 73658, 76386, 85383, 96293, 85475, 101401, 80130, 97064, 98051, 15114, 55469, 88086, 77128, 106295])
]
private def row12 : MatrixRow := [
  (2997447, [84092, 83525, 76975, 68827, 66282, 67303, 83771, 67523, 65737, 72643, 80692, 65571, 66842, 61432, 85317, 77922, 66011, 86263, 79237, 65350, 84468, 92202, 85986, 51042, 93296, 71253, 74013, 77469, 62234, 73934, 73846, 86743, 80457, 64439, 58576, 88878, 79043, 87984, 67697, 72572]),
  (2965371, [57648, 103998, 90043, 80159, 62580, 64062, 50684, 98952, 33805, 44793, 77403, 70034, 103491, 87566, 91684, 95398, 85227, 28647, 21075, 89348, 84363, 82761, 59375, 93204, 121834, 73290, 72809, 92089, 77909, 55693, 63209, 52431, 52561, 79880, 66746, 74216, 71610, 79557, 96543, 78694]),
  (3062846, [86941, 74924, 85717, 89484, 70426, 68662, 75139, 52323, 78273, 71682, 42192, 127818, 101409, 75927, 94702, 20265, 74389, 87494, 76814, 49481, 129589, 72446, 63900, 85046, 50525, 116826, 61224, 99399, 72221, 97577, 73072, 62358, 68241, 99808, 52003, 74695, 72677, 66206, 62811, 78160])
]
private def row13 : MatrixRow := [
  (2990412, [71980, 79659, 79868, 71383, 62534, 64314, 74079, 56882, 62904, 72163, 84181, 77479, 75248, 68625, 72963, 78410, 59487, 87782, 75706, 60964, 89929, 82955, 84482, 61920, 89198, 69769, 67873, 76642, 61695, 78074, 92034, 83295, 90382, 57635, 69092, 78558, 79181, 94966, 71798, 74323]),
  (3099245, [52236, 108812, 64193, 65674, 90089, 54847, 69729, 91708, 41577, 44206, 92210, 67072, 94341, 83477, 108418, 78591, 96884, 47786, 29140, 83357, 90596, 78701, 60060, 96144, 134281, 91815, 60104, 87999, 95463, 56111, 56078, 57407, 68684, 96858, 85511, 71707, 84742, 89486, 92919, 80232])
]
private def row14 : MatrixRow := [
  (2980864, [79857, 73642, 80353, 50064, 72053, 65443, 75381, 61954, 74147, 74086, 88148, 76765, 72944, 63177, 84152, 73387, 65074, 87373, 73801, 84359, 83537, 73223, 81490, 58103, 83533, 64456, 69541, 83959, 67390, 78834, 74430, 80985, 95834, 54543, 64084, 81814, 76217, 94413, 69315, 69003])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private theorem packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 74506 (40 * (74506 * 74506))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 74506 (40 * (74506 * 74506)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private theorem packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 74506 (40 * (74506 * 74506))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 74506 (40 * (74506 * 74506)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private theorem packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 74506 (40 * (74506 * 74506))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 74506 (40 * (74506 * 74506)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x003bdf7 : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x003bdf7 : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V7 V8 V9 V10 V11 : ℝ)
    (hX : ∀ k, 0 ≤ X k) (hV : V = V7 + V8 + V9 + V10 + V11)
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
  have b2 : getDNat bK 2 = 20000 := by decide
  have c2 : getDNat wK 2 = 40000 := by decide
  have b3 : getDNat bK 3 = 20000 := by decide
  have c3 : getDNat wK 3 = 40000 := by decide
  have b4 : getDNat bK 4 = 20000 := by decide
  have c4 : getDNat wK 4 = 40000 := by decide
  have b5 : getDNat bK 5 = 20000 := by decide
  have c5 : getDNat wK 5 = 40000 := by decide
  have b6 : getDNat bK 6 = 20000 := by decide
  have c6 : getDNat wK 6 = 40000 := by decide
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
  linarith [hX 0, hX 1, hX 2, hX 3, hX 4, hX 5, hX 6]

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x003bdf7 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x003bdf7 : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x003bdf7 : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x003bdf7 : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 74506 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with (((he | he) | he) | he) | he
    · exact shiftHits_mem points E7 I7 10 w7 index7 e he
    · exact shiftHits_mem points E8 I8 11 w8 index8 e he
    · exact shiftHits_mem points E9 I9 12 w9 index9 e he
    · exact shiftHits_mem points E10 I10 13 w10 index10 e he
    · exact shiftHits_mem points E11 I11 14 w11 index11 e he
  have s7 := shiftHits_le points E7 I7 10 A7 B7 w7 _ hvalid (by decide) index7 lengths7 dominant7 ψ hsupport
  have s8 := shiftHits_le points E8 I8 11 A8 B8 w8 _ hvalid (by decide) index8 lengths8 dominant8 ψ hsupport
  have s9 := shiftHits_le points E9 I9 12 A9 B9 w9 _ hvalid (by decide) index9 lengths9 dominant9 ψ hsupport
  have s10 := shiftHits_le points E10 I10 13 A10 B10 w10 _ hvalid (by decide) index10 lengths10 dominant10 ψ hsupport
  have s11 := shiftHits_le points E11 I11 14 A11 B11 w11 _ hvalid (by decide) index11 lengths11 dominant11 ψ hsupport
  refine combine (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask03BDF7

namespace Mask03BDFB

private def points : List Nat := [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 40000, 40000, 40000, 40000, 40000, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 20000, 20000, 20000, 20000, 20000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 3, 5, 6, 7, 15, 16]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 11), (4, 12), (5, 13), (6, 14), (12, 0), (13, 1)]
private def A7 : List (List Int) := [
  [], [-107, 19], [], [-564, -5584, -28198],
  [2578, -16178, 9831], [-19250, -5531, -13878], [], [3116, 296],
  [], [], [], [3720, -21258, 13364],
  [-18241, -5440, -13239], [25292, 4287], [3818, 87], [],
  [], [], [-346, -6], [22749, 3844],
  [], [-418, -4477, -22743], [], [],
  [], [], [], [],
  [], [-38, -681], [], [811, 2836],
  [], [], [], [],
  [-141, 152], [], [798, 3139], [1620, 1215],
  [], [], [], [],
  [], [], [2038, 1290], [],
  [], [], [], [],
  [], [], [-224, -2218, -11261], [4533, -26058, 16510],
  [], [], [], [],
  [], [], [], [-6944, -1907, -5067]]
private def B7 : List (List Int) := [
  [], [], [5001, 18230, -18283], [],
  [], [], [5939, -9764, -11814, -5109], [18967, 1815, 11271],
  [-33403, 5416, -387, 13388], [], [], [],
  [], [], [-12353, 2162], [9696, -12716, -16686, -7835],
  [], [3153, 26476, -16493], [], [],
  [], [], [18460, -16593], [],
  [-1828, 8229], [-769, 2448], [-2822, 7369], [],
  [], [], [], [],
  [-626, -5848], [-1594, 7986], [], [-26370, 3906, -683, 10773],
  [], [], [], [],
  [-4056, 11293], [-409, -3561], [-959, 2950], [4745, 24921, -19732],
  [-25893, 5065, 931, 9111], [], [], [],
  [], [], [], [10301, -14915, -18692, -8284],
  [22631, 2334, 13461], [15981, -14396], [], [],
  [], [], [], [-11168, 1955],
  [10014, -12927, -16597, -7335], [22722, 1672, 13437], [-29647, 4926, -41, 11366], []]
private def w7 : List Nat := [45000, 53775, 85419, 75115, 100019, 83112, 105186, 95005, 0, 45000, 70853, 87452, 89803, 86453, 111406, 90224, 0, 0, 44993, 90271, 120000, 92644, 89195, 120000, 0, 0, 0, 45000, 78642, 68330, 82670, 113137, 0, 0, 0, 0, 44997, 81001, 84534, 89961, 0, 0, 0, 0, 0, 45000, 96576, 85018, 0, 0, 0, 0, 0, 0, 38409, 19770, 0, 0, 0, 0, 0, 0, 0, 41122]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 4 = true := by decide
private theorem fast7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.fastRow E7 (SevenPointCertificate.resZ E7 A7 B7 w7)) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7 fast7

/-! Shift 11. -/
private def E8 : List Nat := [0, 1, 4, 5, 6, 15, 17]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 10), (3, 8), (4, 13), (5, 14), (12, 1), (14, 2)]
private def A8 : List (List Int) := [
  [35, -1416], [], [], [-795, 14160, 12214],
  [-15510, 12791], [], [], [],
  [], [32, 1274], [-16394, 13547], [18249, 645],
  [2079, 783], [], [], [],
  [], [4608, -1447], [-1120, 14180, 11961], [],
  [1237, 456], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [-78, 3389, 3021], [19335, 681], [], [],
  [], [], [], [],
  [2189, -554]]
private def B8 : List (List Int) := [
  [], [], [3047, -19098, -20784], [],
  [], [6841, -26930], [], [4163, -24242, -15692],
  [], [-3959, 26382], [], [],
  [-16400, 5236], [-4470, -17373, 31894], [], [],
  [], [], [], [-2019, -12342, 24389],
  [9312, -26526], [-2649, 13689], [], [4317, 15643],
  [], [], [], [],
  [5004, 18159], [-2815, 14194], [], [4166, -25277, -21705],
  [], [], [], [],
  [], [], [6304, -24951], [-3713, -12752, 22585],
  [], [], [], [],
  [], [9238, -26505], [-15952, 5085], [-3319, 22084],
  []]
private def w8 : List Nat := [44899, 77437, 79700, 92762, 82051, 81398, 120000, 0, 45000, 84334, 97385, 92857, 104934, 53048, 0, 0, 45000, 105665, 102728, 82438, 80395, 0, 0, 0, 45000, 63630, 86885, 80607, 0, 0, 0, 0, 45000, 85675, 105983, 0, 0, 0, 0, 0, 43968, 76348, 0, 0, 0, 0, 0, 0, 44744]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 3 = true := by decide
private theorem fast8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.fastRow E8 (SevenPointCertificate.resZ E8 A8 B8 w8)) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8 fast8

/-! Shift 12. -/
private def E9 : List Nat := [0, 1, 3, 4, 5, 8, 16, 17]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (2, 8), (3, 9), (4, 14), (7, 12), (13, 2), (14, 3)]
private def A9 : List (List Int) := [
  [-1082, -365], [886, 366], [245, -820], [-2032, 2323],
  [], [-12318, -5642, 10874], [-2856, 5600], [8213, -6270],
  [], [500, -1266], [-2244, 2555], [-882, 309],
  [-6601, 18882], [-4483, -6957, -22769], [18710, -14218], [],
  [], [], [-1594, 220], [-34, 535],
  [-19918, -8877, 17759], [-9430, 27003], [], [1124, -264],
  [], [], [], [-188, 2314],
  [-4078, -6478, -21248], [2377, 5347], [-3258, 431], [-2467, 4358],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [497, 946], [-19089, -8515, 16941],
  [], [], [], [],
  [], [], [], [-2061, -3837, -11262]]
private def B9 : List (List Int) := [
  [], [], [4261, 9043, -20791, -13341], [-11983, 15837, -18084, -3065],
  [], [], [13359, -1198, -15555], [2762, 11167, -23043],
  [-12993, 17282, -19875, -3377], [], [], [4603, 8768, -20810, -13567],
  [], [], [], [15145, -1084, -17792],
  [], [-1779, 12780, -24791, -13335], [], [],
  [], [], [4686, -27907, -3575], [-547, 15693],
  [], [], [-12927, 17344, -20019, -3369], [],
  [], [], [3479, 12976, -26568], [4062, -24817, -3430],
  [-15946, -3047], [-8727, 6074], [815, 1043], [],
  [], [2336, 12339, -26581, -16052], [], [],
  [], [614, 787], [-13525, -2446], [-12570, 8774],
  [], [], [], [],
  [], [], [], [],
  [-580, 15947], [2942, 11638, -23808], [], [],
  [], [], [], [],
  [3358, -20331, -2694], [14091, -1689, -16435], [-12909, 17357, -19996, -3474], []]
private def w9 : List Nat := [44934, 76258, 84453, 82981, 106822, 104909, 96931, 81494, 0, 44906, 71475, 84196, 94342, 90603, 92387, 92644, 0, 0, 44870, 75983, 80365, 69650, 79323, 107604, 0, 0, 0, 44729, 94495, 106537, 75142, 86538, 0, 0, 0, 0, 45000, 63903, 107267, 98405, 0, 0, 0, 0, 0, 45000, 84454, 96424, 0, 0, 0, 0, 0, 0, 44941, 39813, 0, 0, 0, 0, 0, 0, 0, 37708]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 4 = true := by decide
private theorem fast9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.fastRow E9 (SevenPointCertificate.resZ E9 A9 B9 w9)) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9 fast9

/-! Shift 13. -/
private def E10 : List Nat := [0, 3, 4, 7, 8, 15, 16, 17]
private def I10 : List (Nat × Nat) := [(0, 11), (2, 9), (3, 10), (6, 12), (7, 13), (12, 2), (13, 3), (14, 0)]
private def A10 : List (List Int) := [
  [], [-10484, 7343], [], [1623, 22312, 2895, 10059],
  [1576, -7202], [15610, 9626, -20633], [-242, -1514], [],
  [], [], [], [-1894, 2476],
  [-16316, 10479, -14377], [], [-1121, -7202], [15216, 9010, -20384],
  [], [], [1278, -952], [-15988, 10175, -13514],
  [2794, 19351, 1867, 9695], [-1611, -8336], [5635, 3532, -7536], [-359, -3589],
  [], [], [], [],
  [], [], [394, 1954], [410, 335],
  [], [], [], [],
  [], [492, 2164], [185, 261], [],
  [], [], [], [],
  [], [-656, 896], [-13427, 8627, -11330], [951, 30193, 3903, 12810],
  [], [], [], [],
  [], [], [632, 2284, 283, 1214], [1148, -7774],
  [], [], [], [],
  [], [], [], []]
private def B10 : List (List Int) := [
  [], [13339, 14788], [12033, -17616, -15361, -11850, 10591], [],
  [], [9972, -6050], [-32501, 3872, -1400, 12614], [-8597, 8441, 16787, 12198, -551],
  [], [], [], [],
  [], [-9654, 11053, 20122, 14531, -1112], [13118, -9273, 12514], [],
  [], [17919, -19131, -5389, -8845, 7569], [], [],
  [], [-16779, 1840, -703, 6346], [-9368, 10318, 19554, 13926, -683], [15215, -11049, 14678],
  [], [5542, -2625], [359, -1191], [],
  [], [], [], [],
  [1229, -3114], [], [4796, -2482], [18077, -22080, -12091, -12486, 10994],
  [], [], [], [],
  [], [], [], [-9066, 10374, 19567, 13764, -554],
  [11340, -8123, 10609], [], [], [],
  [], [], [], [-19388, 2458, -664, 7485],
  [-8538, 10336, 18971, 13197, -556], [16435, -16519, -3452, -7178, 5877], [], [],
  [], [], [], [8956, -5474],
  [-23831, 2837, -946, 9114], [5212, 6336], [13689, -18445, -13023, -11177, 10028], []]
private def w10 : List Nat := [45000, 91977, 72816, 89495, 116721, 75093, 58263, 91197, 0, 45000, 77417, 117633, 90863, 78367, 96609, 83588, 0, 0, 44872, 92833, 94552, 100111, 76397, 90898, 0, 0, 0, 45000, 58136, 81878, 97880, 114476, 0, 0, 0, 0, 45000, 104396, 84289, 87003, 0, 0, 0, 0, 0, 44938, 68797, 62039, 0, 0, 0, 0, 0, 0, 44640, 70777, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 5 = true := by decide
private theorem fast10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.fastRow E10 (SevenPointCertificate.resZ E10 A10 B10 w10)) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10 fast10

/-! Shift 14. -/
private def E11 : List Nat := [1, 3, 4, 6, 7, 8, 15, 16, 17]
private def I11 : List (Nat × Nat) := [(1, 8), (2, 10), (3, 11), (5, 12), (6, 13), (7, 14), (12, 3), (13, 0), (14, 1)]
private def A11 : List (List Int) := [
  [-162, -276], [], [], [26368, 3787, 2426, -5090],
  [-2048, -5583], [10206, -2552, 21503], [173, 709], [],
  [-3748, 2796], [], [], [82, -93],
  [10189, -2683, 21667], [-4620, -11893, 17142], [-19581, -10600, 8659], [-3912, 3272],
  [331, -1113], [-1297, -1649], [], [],
  [], [-4625, -12430, 17541], [-17012, -9583, 7526], [27613, 3761, 3226, -5622],
  [291, -902], [369, 415], [-337, -1336], [],
  [], [], [], [],
  [-681, -267], [], [885, -2383], [1888, -598, -331],
  [], [], [], [],
  [143, 623], [], [638, -1662], [2497, -793, -557],
  [-3537, -84], [], [], [],
  [], [], [], [2522, -809, -558],
  [-1674, -68], [], [], [],
  [], [], [], [],
  [-1361, -3793, 5374], [-5916, -2959, 2722], [16488, 2543, 1081, -3037], [],
  [], [], [], [],
  [], [], [3852, 205, 917, -877], [-2612, -6814],
  [], [], [], [],
  [], [], [], [],
  [3730, -1017, 8040]]
private def B11 : List (List Int) := [
  [], [], [17267, -15903, -11897, -8370], [],
  [], [], [15945, -10909, 13225], [-19259, 2660, 21241],
  [-10913, -7181, 8279, 8666, 16561], [18682, -17912, -12780, -4840], [], [],
  [], [], [], [17996, -1786, -11446, 10876],
  [-19675, 20004, -8266], [16772, -11494, 13842], [], [8637, -24451, 9729, -23957, -2041],
  [], [], [], [],
  [-13267, -8157, 10116, 8887, 18009], [17287, -1400, -11741, 11000], [-12408, 11832, -5354], [-11248, -7505],
  [359, 462], [-784, -995], [], [],
  [], [], [], [],
  [], [-3291, -3063], [-621, -961], [9291, -13590, 6939, -26410, -8835],
  [], [], [], [],
  [], [-1092, -950], [-9456, -6250], [-3774, -2949],
  [18937, -17781, -12963, -6623], [4820, -25006, 7868, -14880, 3613], [], [],
  [], [], [], [],
  [], [-10453, -7122, 7690, 8884, 16590], [20544, -2577, -12858, 12412], [-17193, 16846, -7053],
  [], [], [], [],
  [], [], [-16261, 2083, 17525], [-13476, -8674, 10427, 10142, 19941],
  [21668, -2690, -13730, 13220], [14843, -17342, 10283, -15446, -4397], [], [],
  [], [], [], [16199, -11098, 13425],
  [-19825, 2548, 21383], [-12036, -6661, 9997, 7141, 15857], [21746, -20692, -14929, -6746], [-1009, -20646, 4134, -22567, 416],
  []]
private def w11 : List Nat := [44994, 77169, 81867, 73786, 118231, 91241, 92565, 78541, 89477, 0, 45000, 52738, 90958, 96157, 85036, 89881, 77152, 89528, 0, 0, 45000, 95740, 98039, 77920, 82545, 92001, 103773, 0, 0, 0, 45000, 65264, 75639, 91336, 90882, 91508, 0, 0, 0, 0, 44979, 72754, 82436, 76337, 76536, 0, 0, 0, 0, 0, 45000, 88176, 77858, 90419, 0, 0, 0, 0, 0, 0, 42743, 73205, 47092, 0, 0, 0, 0, 0, 0, 0, 44174, 69646, 0, 0, 0, 0, 0, 0, 0, 0, 41019]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 5 = true := by decide
private theorem fast11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.fastRow E11 (SevenPointCertificate.resZ E11 A11 B11 w11)) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11 fast11

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2829059, [55771, 56195, 81485, 84545, 61494, 84372, 79525, 64999, 80841, 70273, 72412, 83893, 65480, 75908, 71407, 82911, 65696, 88360, 64936, 48696, 68002, 75531, 63643, 87678, 86655, 55416, 67961, 69725, 70758, 66246, 72918, 71094, 73296, 66856, 64928, 67370, 49525, 72137, 64161, 75960]),
  (2846410, [49588, 86818, 58016, 88217, 55915, 85399, 80899, 45752, 77689, 65790, 48540, 26188, 111295, 40101, 98348, 72158, 81837, 96028, 63406, 71227, 117293, 64036, 26631, 57100, 76802, 80930, 80087, 78605, 61087, 126799, 64507, 79418, 82717, 78831, 78609, 74610, 83419, 23400, 70434, 37884]),
  (2911975, [110521, 49570, 78498, 90265, 29813, 36675, 36625, 62859, 93367, 82842, 98359, 80353, 111538, 59379, 88956, 61728, 101863, 60073, 109951, 57291, 65527, 67239, 71071, 39225, 94230, 108435, 58296, 61644, 76222, 55953, 63555, 69828, 61271, 84863, 102528, 63910, 54939, 88884, 37232, 86597]),
  (2725271, [30281, 78218, 54354, 79038, 53645, 70674, 73931, 56111, 52877, 69333, 86619, 37320, 96572, 50844, 87463, 61563, 76310, 105111, 55093, 87686, 76305, 40118, 30467, 48984, 68104, 102418, 95453, 57448, 55787, 118388, 66439, 73602, 112835, 64779, 57630, 95809, 60636, 14919, 53595, 68512]),
  (2862475, [73350, 82250, 52844, 62208, 57899, 46005, 98469, 104641, 92410, 101283, 93077, 90269, 56119, 62753, 72768, 63813, 38664, 71542, 31575, 74276, 48649, 56445, 86402, 83999, 56030, 69329, 77033, 62557, 132061, 72643, 69152, 80296, 58073, 56197, 114624, 52696, 83640, 19570, 91881, 64983]),
  (2595609, [84686, 84599, 38795, 56953, 62803, 85657, 100893, 80858, 36340, 55182, 24631, 81471, 100753, 51006, 89188, 74710, 13603, 55247, 80084, 50931, 68055, 83463, 103307, 21051, 86253, 56076, 44893, 31255, 65742, 58900, 65517, 80768, 69941, 56691, 45540, 75420, 56932, 76374, 79318, 61723]),
  (2576740, [46066, 34555, 70986, 44478, 88330, 77188, 58375, 69440, 69009, 66281, 83777, 10344, 46729, 33209, 70459, 61327, 79605, 23868, 51055, 40804, 66607, 73850, 49917, 52928, 88980, 68594, 70301, 73490, 77216, 26400, 106395, 92758, 95712, 66221, 82003, 34348, 82535, 88582, 93676, 60342]),
  (2828671, [66791, 90624, 101799, 65944, 90767, 79594, 39296, 80217, 66301, 84849, 38552, 83686, 65536, 70773, 79422, 69849, 65175, 103335, 74877, 97106, 67747, 62397, 38354, 75696, 47693, 86693, 116548, 51167, 34224, 20868, 80814, 106707, 45139, 28469, 85918, 64749, 87627, 99252, 54805, 59311]),
  (2817515, [63138, 82652, 89909, 96078, 72557, 83222, 29556, 87308, 68131, 27177, 78614, 44266, 85954, 102948, 28920, 62446, 59539, 61967, 60766, 99751, 52410, 97262, 95732, 63998, 40139, 46335, 68680, 112621, 70492, 58863, 46161, 114255, 77721, 89686, 49166, 86255, 53158, 40858, 75686, 93138]),
  (2635964, [52259, 58966, 48636, 60267, 100164, 65319, 55941, 48210, 58722, 101217, 61752, 48978, 59681, 69069, 42748, 93575, 71969, 92893, 77145, 18336, 59553, 54690, 89792, 76544, 29465, 90795, 23482, 86337, 67099, 76529, 60124, 61306, 22249, 83300, 52751, 89216, 107924, 68780, 53215, 96966]),
  (2780344, [80460, 65095, 81829, 24991, 72445, 66724, 49554, 76079, 73337, 73070, 102184, 85317, 85037, 103392, 73758, 35342, 40354, 79382, 74193, 66521, 122183, 17243, 112353, 77232, 78583, 53827, 73731, 101460, 47680, 83203, 73895, 36777, 66270, 72145, 46388, 43805, 69691, 78436, 64643, 51735]),
  (2627208, [85028, 81634, 52141, 84284, 70202, 66913, 51859, 12017, 62349, 75651, 51161, 65677, 21667, 81240, 62228, 93995, 49941, 30524, 60888, 94343, 54308, 53808, 68904, 81458, 60768, 32185, 74191, 44374, 59529, 92837, 45941, 43879, 101105, 100828, 111241, 73372, 66581, 108681, 46474, 53002]),
  (2851225, [79636, 78406, 93829, 93175, 62569, 91038, 36897, 80458, 66662, 23142, 88671, 48446, 89096, 106351, 34405, 73792, 63360, 48211, 66756, 92862, 50543, 121206, 87043, 57387, 49573, 49925, 82973, 96276, 70222, 60032, 43602, 95057, 75204, 85364, 52641, 85685, 66677, 33722, 77977, 92354]),
  (2890563, [75496, 74112, 114113, 53177, 57205, 65474, 99011, 116474, 54512, 91509, 54712, 106637, 57547, 40320, 41759, 55613, 121299, 45076, 94081, 91530, 68456, 87255, 65277, 97173, 58556, 50905, 39714, 60915, 69413, 91332, 82853, 65310, 97590, 82376, 35699, 80123, 85849, 66504, 62128, 33478]),
  (2678831, [74901, 65476, 50953, 99259, 69068, 39406, 77722, 0, 71941, 63488, 45979, 55964, 35079, 79332, 61400, 90660, 72620, 20807, 65806, 114067, 70857, 59212, 102870, 105112, 75238, 35431, 95154, 42875, 55663, 69420, 71029, 33170, 73532, 75911, 88176, 92213, 75799, 82121, 49926, 71194])
]
private def row1 : MatrixRow := [
  (2789991, [69927, 67093, 73026, 84439, 72134, 80009, 61236, 62510, 66980, 67427, 61235, 86478, 60911, 62908, 66033, 65844, 74863, 85394, 80483, 56130, 57864, 64360, 78881, 77036, 83757, 57820, 79325, 76174, 80548, 77350, 90292, 55368, 62083, 51561, 60618, 63954, 76978, 56906, 60992, 73064]),
  (2963550, [104438, 68189, 68681, 97006, 24560, 45153, 33375, 106178, 96593, 94246, 77191, 59387, 81894, 70149, 72754, 82462, 96125, 76765, 101023, 84767, 51383, 65071, 66659, 38090, 92687, 91211, 77292, 74871, 50664, 76757, 71686, 85246, 69900, 85612, 88950, 46772, 65370, 105911, 26586, 91896]),
  (2951365, [97619, 34845, 81259, 81361, 23346, 45129, 34910, 81365, 97977, 91138, 70647, 58783, 110161, 72468, 85458, 91316, 117440, 66669, 106910, 65246, 56744, 73117, 78090, 57658, 79185, 105135, 66964, 67658, 65706, 62615, 82092, 61492, 69148, 82077, 97205, 57029, 42118, 95306, 48554, 89425]),
  (3016026, [73073, 84520, 49875, 34364, 117938, 43535, 41736, 66139, 71996, 77968, 72814, 77340, 62433, 89865, 88281, 75327, 66384, 87402, 73199, 90316, 56940, 113974, 35198, 62606, 117218, 74723, 74721, 64468, 103176, 90536, 84878, 64929, 66014, 85370, 48558, 93511, 43767, 99975, 110017, 80942]),
  (2961224, [68875, 73205, 54606, 41053, 61161, 55847, 81901, 103317, 82978, 109281, 88151, 83972, 67232, 62708, 82932, 71725, 39021, 58986, 42092, 79533, 45303, 72786, 102657, 96345, 51048, 77569, 73200, 76139, 105475, 98250, 70191, 92656, 66865, 38123, 140145, 65374, 86465, 36256, 87138, 70663]),
  (2733937, [74129, 103728, 44866, 60307, 61722, 89900, 99899, 94933, 28554, 63148, 18420, 73577, 90306, 56842, 85118, 112170, 29961, 47913, 100615, 48810, 76453, 81986, 115156, 30822, 81222, 75637, 50884, 59072, 64607, 49398, 57466, 63393, 90966, 46967, 56504, 65846, 62160, 79237, 86391, 54852]),
  (2554902, [64687, 24727, 77782, 55545, 88370, 89888, 84894, 73032, 61641, 53143, 103581, 17245, 18504, 30238, 65334, 71562, 88231, 46338, 42524, 66273, 68172, 82115, 62537, 40768, 87851, 70739, 47072, 82771, 68585, 25765, 102643, 69947, 71739, 62405, 76909, 37095, 71041, 74703, 82703, 45803]),
  (2848300, [81775, 50929, 83696, 77342, 64083, 53458, 99910, 119250, 72738, 60590, 71319, 107348, 63084, 47402, 56916, 18929, 87407, 59896, 94756, 71239, 91727, 70115, 29285, 111134, 59109, 46861, 36138, 49502, 74152, 68970, 73145, 86475, 107332, 93713, 42075, 91139, 89588, 73657, 66889, 45227]),
  (2760252, [75457, 80120, 91857, 77525, 60193, 91954, 27901, 74069, 86150, 16795, 84409, 50091, 81474, 114870, 36215, 46583, 52599, 54298, 68758, 70130, 47657, 113367, 97905, 65117, 52159, 61432, 79342, 76366, 60363, 56984, 48157, 96777, 88373, 77519, 48626, 95718, 63150, 25803, 71715, 92274]),
  (2656316, [58179, 77383, 48611, 50200, 77857, 65701, 76917, 49692, 65065, 93202, 83985, 68674, 64933, 80827, 35273, 81930, 64185, 94651, 64026, 19001, 44012, 65006, 50056, 79841, 35412, 98093, 25892, 79613, 25218, 58756, 68138, 58883, 43756, 90397, 65547, 89710, 107931, 71367, 69691, 108705]),
  (2812589, [37266, 71468, 104935, 27055, 81535, 56912, 71000, 63466, 63657, 77551, 100296, 79293, 99308, 104895, 73313, 44535, 27127, 90291, 82682, 80558, 117856, 26329, 104546, 69528, 61562, 56113, 64437, 98161, 51815, 86722, 80951, 52804, 73042, 84056, 58783, 25411, 59798, 97196, 50139, 56197]),
  (2633270, [64752, 53904, 28223, 63604, 84804, 70473, 77253, 50592, 61586, 83817, 72250, 61341, 70229, 70733, 56892, 84954, 59301, 106748, 55308, 16565, 49117, 63613, 56320, 82991, 22813, 99827, 28168, 80220, 41374, 70963, 46642, 59349, 29048, 92426, 66030, 98963, 103320, 79673, 54843, 114241]),
  (2822362, [78708, 70069, 73477, 83187, 51867, 83966, 48379, 48739, 82660, 18420, 86026, 54920, 90116, 89006, 33115, 54678, 71463, 58086, 84203, 77372, 57975, 94902, 109071, 78847, 39888, 62397, 76865, 108893, 85478, 42742, 54316, 122664, 68401, 69904, 53239, 111803, 42180, 42494, 87967, 73879]),
  (2806708, [76377, 36481, 79401, 71743, 68237, 75412, 87466, 128625, 61772, 78330, 52299, 110183, 51583, 54290, 72579, 27367, 102772, 49259, 72894, 75029, 77181, 69572, 61759, 118256, 66846, 63682, 51346, 49424, 60630, 66202, 44512, 69533, 101742, 110362, 29003, 83781, 74129, 61802, 69512, 45335])
]
private def row2 : MatrixRow := [
  (2776871, [64389, 57310, 65207, 97202, 76034, 86601, 65842, 64859, 77256, 61583, 54109, 82166, 72245, 70860, 63916, 66655, 68362, 92864, 73248, 54004, 60388, 67238, 73460, 63458, 82879, 57958, 76696, 71080, 76749, 71203, 66630, 50915, 73773, 69332, 66902, 55698, 70237, 68256, 76969, 62338]),
  (2848435, [48943, 94599, 80914, 93684, 71783, 90191, 66022, 65722, 60447, 55578, 88774, 49977, 100616, 33814, 97633, 68122, 87092, 66515, 45697, 77202, 74800, 33685, 36978, 72028, 72952, 96346, 77161, 75965, 34111, 144791, 80517, 65576, 74598, 55433, 73256, 97271, 64632, 37403, 80886, 56721]),
  (2585973, [53337, 43454, 74912, 29067, 76253, 109570, 54596, 60539, 63118, 77118, 83038, 28819, 41157, 14001, 82743, 71881, 76454, 44102, 52202, 58463, 62942, 105871, 49862, 60970, 78087, 56698, 62347, 85722, 68292, 29066, 74394, 77858, 94915, 76703, 96064, 19133, 68386, 68465, 78109, 77265]),
  (2881635, [73956, 88667, 81802, 81577, 85055, 88041, 70259, 75305, 69463, 84068, 41000, 77272, 56517, 89809, 91267, 64494, 81177, 118374, 53247, 106689, 98237, 68997, 51667, 80457, 49497, 89434, 88255, 50716, 44456, 15106, 81060, 117939, 38787, 31708, 82391, 55132, 83782, 83967, 54649, 37359]),
  (3073910, [75019, 99792, 34260, 37257, 119191, 47418, 58856, 52089, 81577, 60142, 73305, 86800, 43634, 94764, 83453, 72979, 81424, 79377, 76907, 77875, 93403, 121206, 46882, 49963, 110954, 96046, 80167, 73763, 114241, 89570, 96482, 59941, 63071, 78960, 54723, 94671, 62239, 78418, 92731, 80360]),
  (2820462, [74768, 66732, 63773, 58313, 73090, 34428, 87015, 102944, 74639, 116857, 96069, 76631, 67539, 62008, 69380, 62192, 32087, 72307, 53031, 76987, 5393, 52704, 90680, 84450, 65189, 74032, 87649, 53828, 116235, 79371, 75228, 75332, 59890, 51401, 100446, 68168, 60118, 36704, 104945, 57909]),
  (2692979, [63537, 70373, 99564, 13277, 62649, 31404, 73538, 65220, 60725, 48924, 107712, 85671, 88528, 96893, 77023, 62808, 48491, 106628, 52031, 61904, 92833, 28000, 83619, 75765, 72477, 25362, 64848, 86039, 32388, 67240, 87447, 56936, 80174, 82194, 57509, 27998, 62931, 86160, 67965, 78194]),
  (2591486, [74850, 69206, 46562, 91152, 69064, 40259, 60020, 16027, 71873, 58149, 42072, 57793, 30683, 77616, 69755, 79272, 47538, 34820, 64477, 102232, 88009, 60460, 74852, 103386, 60892, 24954, 81386, 42500, 60284, 69709, 58270, 49922, 76900, 86870, 112917, 95663, 64267, 80094, 37081, 59650]),
  (2841449, [43120, 85562, 97042, 74056, 66918, 49690, 71474, 124090, 51107, 81467, 62152, 92184, 62566, 44125, 23082, 25961, 110814, 48388, 84082, 70878, 92425, 90210, 73958, 83406, 60662, 45446, 55132, 31757, 80505, 88113, 64331, 68537, 93647, 94466, 58139, 77929, 98080, 79358, 81180, 55410]),
  (2698307, [80665, 85497, 92271, 66518, 55024, 93113, 34341, 67156, 81899, 24558, 69676, 46828, 73499, 105035, 15219, 56846, 59925, 75514, 72057, 74221, 35021, 87376, 103603, 61675, 30573, 72267, 53673, 99400, 84043, 63556, 54574, 119527, 76410, 65290, 49113, 112513, 33000, 42784, 66256, 57791]),
  (2756586, [66696, 52893, 59624, 91625, 85052, 63702, 91881, 4057, 62122, 71899, 44374, 80195, 44500, 90488, 67594, 99121, 67751, 19157, 61072, 126999, 56812, 34009, 91838, 78670, 65483, 62011, 82748, 53631, 55513, 60074, 87068, 45042, 99726, 94099, 86233, 98120, 61642, 77062, 36066, 79937]),
  (2962284, [71704, 53707, 93275, 33753, 72558, 80335, 80801, 66923, 58218, 77725, 116559, 69199, 80270, 100063, 98857, 39158, 47217, 82324, 97522, 63657, 119781, 31320, 115190, 77763, 49048, 50899, 91067, 96388, 66109, 85521, 96274, 47109, 78329, 75037, 43171, 42842, 55261, 104812, 66112, 86426]),
  (2626571, [63595, 55024, 47095, 74091, 87160, 53985, 79958, 54762, 70455, 112798, 62247, 46130, 72096, 66477, 46872, 94366, 61918, 73533, 68600, 13971, 68063, 70932, 57623, 93990, 32158, 87884, 38188, 85381, 60178, 73506, 42401, 62138, 16396, 84308, 25193, 86677, 119869, 71588, 50332, 94633])
]
private def row3 : MatrixRow := [
  (2719184, [58987, 68157, 69403, 85795, 69218, 71205, 67769, 57449, 64957, 54285, 66220, 84033, 73856, 57031, 60280, 58110, 72842, 78648, 78980, 66061, 60350, 76547, 58652, 73690, 80731, 48655, 69223, 75663, 86915, 74936, 65273, 64446, 63617, 49449, 68556, 55133, 68264, 77476, 56197, 82125]),
  (2593427, [84837, 88496, 44906, 69958, 56333, 71493, 105919, 83337, 40293, 54814, 30618, 60077, 97791, 80423, 80469, 70540, 19654, 52361, 85564, 56527, 83251, 78935, 84879, 22445, 95017, 85233, 21885, 42807, 62901, 46403, 67144, 56885, 75604, 35376, 62718, 68878, 72525, 67840, 79051, 49240]),
  (2538049, [62227, 43340, 99934, 38394, 86491, 76676, 70712, 67707, 79850, 58774, 82848, 17764, 38288, 20928, 71623, 62722, 75806, 35467, 48974, 24665, 69449, 86302, 50951, 37101, 88537, 65914, 83424, 88408, 71036, 26599, 97096, 64814, 85061, 74154, 82103, 44930, 68933, 65507, 78341, 46199]),
  (2848743, [76203, 99301, 105461, 91367, 86876, 79377, 57513, 70900, 83885, 110725, 38595, 74177, 50574, 69669, 78571, 53311, 68816, 110632, 62573, 94022, 76239, 69960, 51987, 62266, 44741, 81850, 103566, 52057, 47951, 20063, 76185, 111231, 48861, 32489, 71007, 66950, 57965, 93606, 71612, 45609]),
  (3060877, [56299, 105060, 29190, 29374, 121854, 60472, 55347, 86215, 103789, 70114, 54119, 83182, 51944, 98980, 85541, 73131, 87457, 63793, 79396, 96022, 77171, 106886, 49964, 70434, 111276, 76601, 70628, 75226, 84802, 94959, 94311, 65542, 54989, 84917, 60604, 81005, 42649, 73138, 97649, 96847]),
  (2678053, [82748, 63660, 30708, 69307, 92760, 69516, 62553, 55385, 62586, 94916, 69412, 49857, 65397, 61194, 43926, 76241, 49795, 93257, 70958, 26655, 66372, 69454, 65893, 78513, 25154, 83175, 36066, 84847, 57017, 74441, 72784, 57267, 18582, 96498, 47951, 95310, 130539, 73872, 53022, 100465]),
  (2811956, [57067, 91636, 88949, 37366, 75611, 48443, 57757, 66399, 72958, 74164, 116959, 85353, 81966, 92662, 58096, 57174, 44195, 91241, 70058, 62771, 111877, 13918, 102775, 67154, 78244, 52986, 81542, 90007, 56626, 66121, 66200, 46855, 84761, 94182, 46271, 22548, 68164, 100807, 69237, 60856]),
  (2688439, [61929, 65455, 61097, 80734, 69519, 50884, 79150, 11168, 68514, 84351, 35418, 64804, 38679, 80798, 60209, 91214, 52360, 31434, 66926, 103156, 65694, 34265, 83174, 87738, 64535, 40619, 81789, 57337, 65912, 62672, 82799, 65488, 94755, 100161, 102653, 99635, 59387, 85197, 29375, 67455]),
  (2787225, [65224, 33730, 69724, 68217, 58470, 80378, 70896, 133713, 49274, 69435, 44713, 105183, 53690, 47936, 78792, 20077, 90076, 53704, 72989, 68225, 83219, 74350, 72835, 123425, 67684, 62703, 45543, 39207, 72680, 75498, 60658, 84095, 87454, 119033, 42991, 82294, 76234, 66505, 64973, 51398]),
  (2986500, [63355, 52509, 77094, 65862, 62136, 87696, 97099, 116471, 41670, 70799, 80285, 102603, 50438, 63577, 65297, 39177, 127404, 52393, 99583, 75554, 87763, 82209, 73510, 100745, 26668, 60883, 53442, 29505, 78754, 87878, 64187, 63949, 111306, 84551, 55827, 84708, 95676, 99033, 96961, 57943]),
  (2726241, [85328, 61387, 52570, 102664, 90529, 59931, 77270, 33810, 72390, 51575, 69121, 58329, 48547, 87170, 53570, 110266, 55222, 31766, 42435, 104291, 86703, 67673, 75024, 100211, 74593, 39319, 90755, 22778, 48358, 66422, 57276, 46223, 76733, 88711, 100155, 88786, 64739, 84031, 38574, 61006]),
  (2837240, [75472, 73394, 102920, 32723, 73515, 46636, 73163, 51760, 59719, 76379, 100800, 99220, 98156, 99681, 83943, 64420, 51673, 86110, 58454, 65250, 105885, 34855, 101534, 69635, 75336, 43777, 72545, 111130, 52161, 78120, 66341, 59254, 68035, 96676, 47128, 19594, 56724, 79080, 69705, 56337])
]
private def row4 : MatrixRow := [
  (2747344, [50168, 67543, 75762, 76876, 66415, 82704, 75636, 72665, 63951, 57443, 57844, 81095, 65577, 75410, 52793, 76841, 84816, 72139, 70565, 48152, 73462, 68957, 65824, 74289, 82503, 59452, 79697, 70867, 81672, 77829, 70430, 59431, 48301, 54948, 68729, 61516, 59501, 69081, 67051, 79409]),
  (2821723, [68020, 74720, 83083, 71124, 53318, 89487, 67736, 50645, 43695, 81821, 64886, 33709, 91387, 32452, 77108, 81404, 84287, 86152, 46932, 89871, 93318, 26490, 41004, 67746, 70006, 90769, 88263, 66404, 66849, 119484, 66670, 70552, 91713, 68951, 52023, 110324, 59121, 33697, 95647, 70855]),
  (2922372, [141197, 27689, 67409, 86556, 31251, 45791, 42457, 82130, 85755, 77099, 67555, 81981, 84925, 64688, 62740, 79332, 100323, 60429, 80001, 68445, 85738, 56936, 86838, 36115, 80886, 101858, 76608, 80282, 74826, 72972, 69604, 74748, 57745, 86054, 92771, 60918, 54499, 88669, 49532, 97020]),
  (2855020, [126865, 38342, 61050, 82808, 39372, 38681, 45497, 83117, 87319, 96628, 69498, 93930, 87664, 49774, 72503, 87356, 102809, 65400, 66529, 53186, 73451, 60629, 81667, 43776, 75954, 86487, 77229, 86364, 55245, 67968, 59227, 78107, 77349, 80420, 87090, 64216, 23073, 87131, 37698, 103611]),
  (2936489, [75639, 63754, 61087, 60964, 66513, 48501, 104459, 105880, 82984, 99645, 114000, 75680, 56499, 81964, 70242, 98944, 36564, 70168, 58868, 71739, 32653, 62907, 79164, 95243, 59211, 82308, 89222, 61352, 111583, 91353, 63285, 88396, 66948, 35872, 108673, 59104, 78608, 38024, 79621, 48868]),
  (2745420, [88782, 95337, 65975, 80640, 63278, 79051, 111994, 87526, 20085, 60378, 40110, 69634, 94705, 52498, 100728, 96467, 21528, 49311, 81443, 63859, 77408, 93366, 96551, 36096, 85945, 69710, 27739, 65825, 57835, 65011, 72631, 65993, 77041, 42559, 46519, 73444, 63405, 81430, 61053, 62530]),
  (2616437, [50593, 32299, 67234, 51161, 67212, 83932, 77586, 46180, 72077, 60421, 102489, 26171, 41611, 22452, 72691, 56534, 82265, 27077, 62514, 64662, 66066, 100880, 73105, 54700, 85205, 72946, 82376, 101884, 60785, 33430, 83717, 69638, 73481, 54807, 76031, 46056, 90593, 82015, 92581, 48980]),
  (2897855, [68308, 73464, 92245, 85535, 86763, 81702, 76759, 68525, 85480, 89766, 32891, 97420, 56751, 78360, 84737, 75002, 80542, 118400, 47900, 108143, 64956, 61854, 61310, 56928, 46697, 79727, 106189, 67858, 44753, 14829, 58319, 104433, 53688, 39947, 67022, 67400, 88321, 98669, 76752, 49510]),
  (2853252, [85102, 100339, 80686, 88952, 64562, 107505, 40672, 68606, 100076, 23886, 80177, 43913, 73966, 100130, 38171, 48318, 59140, 72791, 93964, 72641, 42965, 90663, 93496, 74504, 51270, 53238, 63729, 98895, 70995, 52085, 52375, 108443, 83672, 89123, 63085, 91795, 41216, 31071, 74740, 82295]),
  (2698442, [74002, 74506, 42957, 68814, 93227, 60000, 72733, 55526, 58213, 87443, 69746, 53561, 81794, 68971, 52541, 70016, 69423, 94854, 63585, 24175, 40052, 75373, 58895, 91042, 31967, 100942, 36003, 91911, 38159, 67156, 75761, 47921, 29870, 103981, 56841, 84652, 119425, 64740, 47367, 100297]),
  (2794222, [54081, 76085, 94369, 33136, 60905, 52003, 57018, 58801, 61599, 67097, 118348, 88112, 103168, 99905, 80098, 51029, 41953, 92473, 74136, 66392, 101938, 23955, 100424, 74074, 79902, 36707, 77714, 95914, 49911, 69821, 76491, 48587, 68209, 96966, 47920, 31530, 77063, 90696, 67852, 47840])
]
private def row5 : MatrixRow := [
  (2758760, [60350, 63856, 64700, 73717, 54540, 96269, 73796, 63269, 66324, 64915, 63917, 89307, 67175, 81029, 66280, 63446, 75376, 60510, 72130, 50433, 64741, 67258, 58649, 86919, 79356, 69181, 86666, 75533, 75514, 73015, 69264, 58036, 53453, 58932, 70383, 65783, 57671, 71095, 68866, 77106]),
  (2768542, [67818, 83971, 69576, 67154, 50255, 99223, 71289, 48302, 75144, 82600, 77190, 46336, 79407, 38586, 78718, 90427, 88125, 75811, 52790, 86657, 93019, 27955, 36381, 45528, 58346, 81237, 90552, 55955, 55691, 129257, 39062, 81182, 93162, 70855, 43196, 80499, 63110, 35805, 96106, 62265]),
  (2962680, [132876, 37041, 50910, 113968, 37178, 65788, 46660, 90916, 93175, 100649, 84299, 76759, 84195, 56761, 49756, 74939, 85944, 74138, 73787, 84424, 82566, 76202, 78868, 42095, 84312, 95136, 56687, 82506, 58841, 81451, 81571, 70912, 68275, 80614, 89090, 43727, 40433, 96975, 45558, 92698]),
  (3057802, [72863, 91428, 60930, 36987, 112013, 41352, 66527, 46979, 89743, 84739, 63822, 88870, 51581, 92466, 94518, 64435, 75940, 78136, 74602, 92063, 72498, 123186, 56082, 63582, 112420, 85341, 71821, 85589, 107045, 86030, 88110, 71370, 68632, 72551, 28622, 88137, 56815, 74823, 78038, 87116]),
  (3020813, [78658, 81647, 67955, 55980, 49247, 48764, 98173, 100574, 82163, 95020, 120513, 69506, 74300, 72854, 68279, 85353, 45072, 71053, 44609, 70322, 25057, 65897, 98351, 94604, 75949, 82781, 90946, 53905, 110041, 78763, 81684, 79974, 68727, 43125, 109543, 80507, 96971, 49826, 90451, 63669]),
  (2700911, [65366, 94141, 47391, 76294, 59501, 73155, 125606, 88686, 35071, 55293, 29982, 84364, 101401, 64344, 90900, 94090, 41584, 49695, 80373, 76318, 60239, 75985, 97263, 20654, 79286, 75988, 48026, 65402, 56083, 33529, 58983, 49630, 78644, 56798, 49365, 66415, 69935, 70524, 81120, 73487]),
  (2642106, [60937, 28172, 79417, 63216, 96335, 84312, 85644, 64811, 44827, 61218, 102344, 12462, 22149, 31837, 83916, 54563, 77411, 39082, 73597, 64014, 74489, 83399, 67876, 48527, 59126, 60368, 68223, 105543, 69398, 42743, 89623, 70068, 65907, 65481, 85935, 43487, 56147, 90469, 100283, 64750]),
  (2870642, [58699, 65264, 84166, 72384, 77806, 57834, 92507, 124376, 75117, 47984, 67944, 91999, 83562, 40128, 56771, 27430, 112772, 53924, 90893, 72269, 70967, 76401, 57682, 110823, 42756, 66138, 46961, 37351, 82635, 89983, 52144, 66419, 90662, 99993, 50526, 78973, 87054, 109228, 58689, 41428]),
  (2729786, [80076, 84541, 94763, 82013, 46424, 80803, 29006, 66370, 81792, 16432, 63236, 43237, 70901, 108758, 36360, 64062, 60627, 65892, 86401, 82328, 42705, 100307, 89983, 59912, 26317, 56647, 67156, 102638, 87891, 53687, 37215, 93301, 77846, 80870, 54943, 95125, 59021, 42031, 84025, 74144]),
  (2659647, [57637, 60046, 46866, 80783, 104130, 52555, 60332, 63229, 71601, 90137, 83361, 59115, 65686, 72981, 55676, 95954, 62193, 89130, 68951, 12265, 56448, 66443, 59483, 81597, 39508, 92646, 37764, 69721, 33397, 59318, 53645, 52336, 34431, 89548, 44739, 89168, 118591, 55270, 61250, 111716])
]
private def row6 : MatrixRow := [
  (2722101, [54349, 62908, 63292, 79698, 59191, 88249, 73311, 69260, 70611, 58738, 61836, 73842, 66127, 80845, 54829, 64216, 76730, 71178, 58322, 67147, 64596, 65600, 69884, 83979, 79645, 66554, 67667, 68272, 80724, 80311, 62318, 59601, 51429, 52456, 63040, 55003, 56119, 87580, 74948, 77696]),
  (2833213, [62420, 75015, 64402, 65853, 55857, 96651, 71439, 45189, 47416, 72598, 73761, 42913, 119721, 38549, 84885, 73623, 95808, 79285, 36574, 102641, 101466, 42837, 44214, 52503, 73046, 76081, 83275, 56138, 69855, 120577, 52633, 82986, 76456, 71070, 60016, 77322, 98071, 28356, 84087, 77624]),
  (2927498, [69540, 86575, 84319, 86668, 83367, 87351, 50804, 59955, 72347, 85163, 54432, 98078, 62428, 58807, 84424, 60231, 81400, 117563, 79830, 87983, 66148, 78349, 70779, 72389, 47441, 78737, 124302, 58287, 38465, 19439, 62789, 105613, 49517, 26702, 79827, 81216, 89656, 95212, 76895, 54470]),
  (3119733, [68786, 80610, 53455, 30441, 122865, 60148, 78091, 69184, 91141, 69949, 62938, 90805, 54347, 102298, 86885, 86493, 84292, 71383, 81689, 115024, 60828, 97774, 43719, 58381, 115747, 93578, 75273, 94148, 98120, 82953, 76397, 61248, 70425, 90582, 49888, 93841, 59752, 74904, 74263, 87088]),
  (3074430, [78085, 55434, 82563, 58612, 70728, 66589, 117694, 103853, 94883, 98140, 90094, 64594, 67772, 81972, 93620, 81480, 41720, 82053, 57702, 72783, 37634, 77863, 99381, 92661, 46908, 56825, 92640, 57877, 101860, 96431, 84725, 68406, 64251, 54414, 121812, 73409, 75129, 38102, 90411, 83320]),
  (2722352, [88176, 95691, 44621, 74899, 80756, 87443, 112997, 93526, 36833, 68451, 62014, 73621, 122049, 50953, 72259, 81547, 14925, 36072, 107414, 69515, 62621, 78739, 74507, 45244, 98859, 65322, 58244, 55208, 52264, 40693, 36350, 48267, 69843, 49724, 59006, 74404, 65631, 75964, 67900, 69800]),
  (2624394, [66398, 83075, 56667, 99520, 71343, 18813, 63358, 6389, 66722, 58300, 51085, 61774, 51505, 79017, 81935, 90315, 68485, 27623, 50888, 88893, 76303, 62767, 89484, 114674, 74478, 25643, 78957, 43150, 50543, 68151, 72335, 44007, 79174, 84920, 102976, 85328, 71272, 70667, 34178, 53282]),
  (2899290, [68932, 54034, 75722, 81882, 63217, 57307, 91048, 127944, 63988, 57032, 71924, 106781, 57510, 56876, 61196, 26452, 107608, 63282, 90226, 74230, 82213, 57419, 56018, 107298, 58956, 62732, 29823, 43617, 73578, 60874, 71575, 73667, 102414, 100178, 48167, 105107, 93770, 76754, 83806, 54133]),
  (2735838, [61766, 84901, 87724, 91080, 43453, 94188, 23793, 87733, 70846, 24644, 89180, 49044, 69716, 101760, 51093, 62354, 48211, 64336, 72563, 88390, 38291, 110383, 76583, 50506, 42836, 43299, 67037, 105074, 66766, 65800, 59674, 95900, 70810, 90771, 58516, 102444, 58137, 32575, 59049, 74612])
]
private def row7 : MatrixRow := [
  (2742828, [55565, 58930, 73930, 78740, 50454, 78581, 78848, 57149, 67353, 69494, 47772, 73871, 66934, 80845, 53418, 68247, 75850, 79822, 72722, 55845, 67922, 63967, 59654, 67287, 75687, 62896, 78147, 71397, 96864, 68468, 73034, 60455, 61086, 65180, 61981, 68931, 62084, 81302, 77922, 74194]),
  (2553343, [53495, 33489, 78237, 45291, 79702, 81223, 89832, 64825, 70909, 52910, 82630, 33768, 33118, 23402, 86826, 72193, 86614, 25302, 64216, 64902, 50043, 80554, 51020, 49639, 72653, 74798, 74770, 125292, 55599, 31356, 63878, 70206, 70688, 69485, 76343, 41387, 64864, 72627, 89225, 46032]),
  (2938632, [82601, 95913, 81329, 95479, 90841, 86879, 76557, 73073, 76119, 92531, 45920, 77427, 52365, 74976, 106731, 42010, 86889, 116106, 57566, 89490, 78872, 76975, 71620, 69445, 29570, 73387, 104303, 54524, 39938, 23827, 82697, 96481, 57076, 35595, 69283, 63966, 79601, 95096, 66716, 68858]),
  (3147263, [79425, 93685, 63488, 39494, 124410, 55347, 52373, 65195, 58725, 81040, 86522, 82047, 57897, 108576, 93044, 105294, 85902, 64517, 84829, 85387, 98373, 127889, 36846, 74103, 109962, 71414, 80737, 77450, 105001, 82051, 61774, 60033, 64825, 78044, 57810, 81141, 58199, 80828, 84684, 88902]),
  (3077471, [78934, 69901, 86415, 61997, 55707, 44913, 110217, 103959, 83643, 115990, 95065, 62846, 60143, 83015, 64763, 86648, 45317, 67345, 64285, 80155, 29097, 76181, 93056, 88700, 63109, 66226, 88232, 70616, 115273, 99023, 85468, 87473, 87293, 36030, 95476, 71732, 107913, 40042, 84327, 70946]),
  (2792376, [53108, 75674, 103391, 30620, 63627, 53618, 59424, 60307, 83773, 60778, 112985, 96691, 76970, 90078, 74635, 64973, 29317, 90095, 83464, 69639, 122951, 22832, 100778, 66185, 65018, 64898, 74066, 94881, 58339, 73824, 72564, 38536, 72278, 81855, 41571, 25028, 77103, 77241, 65070, 64191]),
  (2711589, [73249, 82576, 53927, 89098, 78640, 65435, 60525, 1977, 86455, 64678, 52590, 70542, 38933, 94355, 81632, 89048, 68299, 19369, 48772, 80074, 53556, 38370, 93902, 90583, 66999, 33080, 71713, 35664, 48760, 85315, 71550, 55313, 88961, 93286, 109774, 95557, 80049, 96387, 49824, 52772]),
  (3019373, [49755, 54149, 71177, 81110, 70431, 67373, 95894, 120873, 51510, 60592, 76557, 112297, 73205, 51385, 56537, 35207, 117064, 65144, 96253, 65097, 89668, 86549, 64475, 110402, 56616, 70947, 52414, 52473, 66669, 79404, 59658, 85240, 107181, 117237, 67306, 88345, 90512, 92568, 75323, 34776])
]
private def row8 : MatrixRow := [
  (2790522, [62910, 81702, 63503, 82884, 52595, 88895, 78794, 60657, 62618, 59682, 65411, 86525, 65081, 80920, 56408, 66951, 79333, 69865, 67869, 56826, 72804, 73563, 61668, 83009, 70464, 69384, 72813, 74250, 81915, 67557, 78483, 48480, 58810, 67153, 76381, 58413, 57698, 67700, 84308, 76240]),
  (2738360, [62447, 82697, 90987, 74918, 64353, 84563, 68349, 45667, 64764, 61003, 74500, 45106, 83086, 26580, 79454, 75775, 85908, 75229, 49107, 93288, 87220, 34943, 49743, 54784, 56811, 103337, 82681, 30950, 62957, 134256, 51443, 71212, 73418, 63094, 41071, 69598, 64621, 39735, 96282, 82423]),
  (2939439, [119797, 43145, 64847, 88949, 39497, 53224, 22427, 90483, 78689, 95548, 73597, 72525, 113204, 65058, 77761, 88787, 117698, 58950, 77156, 68114, 63192, 55365, 84359, 50278, 78884, 104146, 59550, 62830, 81437, 53923, 90690, 70436, 64978, 90714, 94226, 51256, 43413, 83896, 53869, 92541]),
  (2916842, [114522, 28215, 58549, 105441, 25980, 38457, 41357, 77856, 111905, 94649, 76410, 79290, 102904, 84794, 83497, 86125, 99787, 50799, 97411, 54947, 67035, 68976, 68530, 39766, 76672, 94211, 65078, 71378, 52952, 70111, 77749, 73695, 70107, 81011, 78893, 49460, 52702, 87207, 80864, 77550]),
  (3075963, [50495, 64511, 96210, 67833, 54117, 79930, 97901, 99321, 99243, 110716, 104290, 74759, 75306, 76061, 99349, 97112, 47226, 71578, 50396, 63721, 35460, 73720, 91498, 86519, 81383, 50588, 70942, 60871, 123750, 90102, 62028, 81113, 67009, 53063, 121233, 75963, 95114, 39164, 66706, 69662]),
  (2734172, [67769, 88082, 48532, 71681, 59688, 76869, 100800, 102302, 33482, 50647, 14556, 58921, 102286, 73255, 78991, 95928, 21820, 62695, 87419, 47384, 81134, 77826, 102879, 29420, 117139, 78929, 46678, 50775, 52118, 52043, 50751, 64325, 90028, 48837, 72105, 83256, 74411, 76665, 78917, 62829]),
  (2685317, [70093, 45108, 101482, 61309, 107368, 82475, 76300, 67052, 84642, 52895, 83112, 25948, 30458, 12400, 71304, 58185, 78227, 42364, 60091, 37466, 68391, 87170, 68487, 49332, 83053, 81108, 71185, 111650, 63473, 52518, 86935, 45846, 87470, 61854, 97621, 47401, 66375, 81299, 77301, 48569])
]
private def row9 : MatrixRow := [
  (2773770, [68155, 63398, 73197, 75260, 52987, 97321, 70530, 56973, 65398, 61226, 59968, 81489, 75785, 87074, 59425, 67907, 76781, 76122, 62982, 62980, 63831, 65789, 55398, 78886, 85237, 60144, 63103, 69363, 83587, 72358, 77361, 59248, 56966, 57313, 74145, 58345, 70153, 79202, 77247, 71136]),
  (2779322, [69529, 76399, 69686, 68388, 46400, 85887, 77694, 45316, 63245, 54594, 75190, 37899, 93377, 43264, 93853, 84869, 76008, 78949, 68801, 86091, 99850, 30034, 18316, 48157, 47820, 91045, 100132, 48693, 71704, 120233, 56733, 81771, 76692, 86454, 52258, 80599, 81176, 36329, 92928, 62959]),
  (2895726, [118263, 38545, 61206, 88463, 47526, 29106, 45028, 76956, 83307, 78478, 65842, 109794, 103729, 59753, 65730, 73212, 108340, 49595, 81916, 56373, 63668, 70063, 74401, 29636, 63522, 87125, 87887, 83150, 52693, 80215, 96267, 83133, 64894, 81128, 107034, 48126, 45202, 77153, 59202, 100065]),
  (3135680, [48653, 74033, 29571, 35080, 111964, 47557, 70132, 76924, 95408, 65978, 60292, 74542, 67473, 103257, 91867, 84949, 89840, 98068, 86616, 96686, 85059, 122003, 57625, 72115, 116534, 87727, 81761, 88500, 90641, 95345, 83906, 60266, 65599, 74051, 56370, 102715, 46224, 83187, 88676, 68486]),
  (3010708, [73384, 67338, 81371, 80976, 60671, 48277, 86647, 102033, 88820, 87911, 106277, 88132, 59152, 67868, 92681, 91546, 28390, 82867, 54890, 58351, 33371, 73163, 85728, 94066, 58448, 83302, 83980, 85269, 115735, 89867, 68514, 48915, 80278, 40461, 120539, 73046, 92585, 32259, 90832, 52768]),
  (2699606, [84929, 112713, 62596, 68111, 70814, 77819, 110528, 78334, 48050, 57224, 53168, 70752, 113717, 50990, 92586, 76289, 34618, 44303, 102391, 59002, 68970, 66866, 86508, 33932, 98325, 71244, 30609, 47826, 59327, 41208, 41550, 68465, 59780, 40480, 75191, 89101, 51740, 73114, 62484, 63952])
]
private def row10 : MatrixRow := [
  (2732675, [63097, 64964, 52887, 81537, 59638, 87649, 72708, 68057, 64300, 48890, 69609, 84442, 56646, 78618, 64834, 70891, 81569, 75662, 71087, 53252, 60160, 63985, 65433, 76793, 80994, 57646, 76220, 63278, 78458, 83657, 76894, 70663, 61121, 55895, 63939, 54164, 63113, 73687, 60709, 75529]),
  (2741088, [73803, 85741, 67858, 66367, 56888, 82260, 78928, 29308, 78458, 60557, 82306, 48917, 98255, 22540, 90521, 86221, 92759, 87346, 52884, 94662, 97488, 47618, 34412, 82866, 59858, 75175, 67005, 34852, 48293, 104398, 49150, 77621, 79785, 67696, 48594, 63553, 55366, 17666, 110733, 82380]),
  (2924461, [78707, 95102, 106300, 111703, 104855, 89257, 29369, 91143, 72315, 87158, 44963, 91439, 48293, 56310, 96553, 66495, 67444, 117269, 68549, 81494, 67834, 65592, 51934, 75676, 60439, 77813, 104555, 75243, 24859, 38835, 72969, 86330, 62773, 18128, 76806, 80932, 80882, 87129, 68247, 42767]),
  (3119879, [71720, 87170, 49702, 40083, 123181, 48386, 67723, 56810, 101147, 49728, 71718, 89574, 56517, 86478, 87868, 68237, 85869, 89943, 74892, 104917, 78096, 111966, 51144, 47506, 118656, 97867, 65419, 88318, 109027, 92043, 64012, 53336, 65095, 80617, 64281, 95344, 67602, 93030, 77891, 86966]),
  (2982221, [73359, 73903, 78132, 67564, 56090, 38300, 103050, 97316, 82713, 95736, 103793, 76368, 63100, 76182, 81286, 87450, 42473, 76447, 44141, 69301, 29699, 60438, 97225, 86179, 57483, 77232, 79247, 68520, 133707, 85324, 68176, 91211, 71195, 43788, 112290, 68191, 92865, 30323, 84813, 57611])
]
private def row11 : MatrixRow := [
  (2756414, [62384, 74390, 82254, 77383, 48078, 73651, 80193, 70615, 65338, 53065, 71957, 77521, 55441, 88514, 58282, 66324, 74142, 66276, 68778, 63552, 80891, 67325, 46522, 70311, 76617, 74892, 72268, 65833, 80960, 66146, 71680, 52355, 56996, 58669, 69599, 69616, 71822, 70871, 65318, 89585]),
  (2550024, [62245, 40971, 83490, 61798, 100883, 74446, 73725, 49465, 71461, 49540, 103605, 22362, 48099, 15520, 80212, 48528, 93520, 36333, 41082, 40189, 59193, 71416, 61841, 49407, 91948, 75288, 69383, 103770, 86447, 26507, 81351, 63427, 66591, 59142, 73242, 47915, 70640, 77419, 77344, 40279]),
  (2955772, [52717, 127256, 89326, 97572, 83370, 85790, 44473, 96545, 87356, 103289, 41342, 67386, 50895, 71375, 100283, 70152, 96156, 111557, 65749, 87243, 69425, 58023, 68706, 53849, 58411, 69094, 116650, 57044, 51854, 22048, 73952, 99958, 52111, 50768, 70050, 59272, 94983, 93065, 51508, 55169]),
  (3180813, [62525, 74798, 48149, 29782, 110516, 63499, 57910, 65290, 96863, 62945, 68033, 83310, 62332, 87067, 115932, 86269, 83041, 102743, 83233, 90221, 77178, 122562, 63178, 83034, 120400, 89519, 63166, 81485, 100042, 81126, 86337, 59652, 74882, 80256, 70005, 106571, 46045, 81568, 68172, 91177])
]
private def row12 : MatrixRow := [
  (2705022, [72299, 71397, 84883, 61410, 60128, 76316, 78455, 71962, 55502, 74284, 44878, 74010, 63900, 87118, 52566, 59483, 75030, 73457, 61223, 55085, 72071, 74298, 55279, 67678, 78386, 74824, 74516, 64587, 73740, 71454, 77394, 60379, 59956, 75649, 78405, 56372, 55831, 55293, 60290, 65234]),
  (2566151, [58680, 75646, 64852, 67748, 44508, 64584, 54431, 38816, 53331, 86929, 88221, 39723, 67975, 22065, 79591, 60594, 42128, 84101, 77584, 89240, 64839, 44308, 34467, 68132, 67030, 95337, 82016, 11905, 62586, 116300, 74937, 85238, 64103, 69722, 30864, 80660, 30304, 49416, 99818, 73422]),
  (2811151, [88291, 49591, 38237, 93010, 53277, 39603, 18560, 99024, 102414, 91250, 54020, 72796, 102876, 63928, 48638, 69442, 85480, 38545, 83576, 64891, 79637, 48696, 50088, 37708, 83156, 64216, 66093, 77722, 72510, 74785, 100810, 91209, 90540, 60465, 91098, 37277, 72323, 85451, 64386, 105532])
]
private def row13 : MatrixRow := [
  (2658603, [47036, 64659, 64745, 71678, 78206, 76119, 66304, 73063, 66224, 61052, 67159, 78965, 84235, 84866, 63312, 56887, 74952, 67352, 64106, 63694, 62036, 65428, 49608, 74250, 71594, 59883, 59884, 69098, 71336, 79087, 67861, 71539, 61496, 47763, 79170, 51391, 53514, 66796, 56373, 65882]),
  (2757629, [52141, 74451, 67442, 63571, 42112, 101065, 62832, 22516, 68096, 81184, 65525, 44007, 73596, 23726, 77730, 68849, 64603, 98719, 92965, 96372, 100366, 67860, 45887, 62659, 61754, 83709, 66541, 32943, 70997, 121711, 57171, 92847, 91443, 71660, 63496, 49248, 78608, 29264, 89481, 78482])
]
private def row14 : MatrixRow := [
  (2695675, [69148, 66784, 62616, 67139, 66766, 84427, 71440, 64101, 53969, 55946, 65389, 74554, 71133, 94129, 50253, 66217, 78183, 75111, 57184, 63808, 74033, 71057, 54395, 79329, 72993, 83152, 66046, 61784, 78033, 60839, 79891, 61459, 66497, 49160, 73161, 55026, 64605, 62827, 62137, 60954])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private theorem packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 70050 (40 * (70050 * 70050))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 70050 (40 * (70050 * 70050)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private theorem packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 70050 (40 * (70050 * 70050))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 70050 (40 * (70050 * 70050)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private theorem packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 70050 (40 * (70050 * 70050))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 70050 (40 * (70050 * 70050)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x003bdfb : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x003bdfb : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V7 V8 V9 V10 V11 : ℝ)
    (hX : ∀ k, 0 ≤ X k) (hV : V = V7 + V8 + V9 + V10 + V11)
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
  have b2 : getDNat bK 2 = 20000 := by decide
  have c2 : getDNat wK 2 = 40000 := by decide
  have b3 : getDNat bK 3 = 20000 := by decide
  have c3 : getDNat wK 3 = 40000 := by decide
  have b4 : getDNat bK 4 = 20000 := by decide
  have c4 : getDNat wK 4 = 40000 := by decide
  have b5 : getDNat bK 5 = 20000 := by decide
  have c5 : getDNat wK 5 = 40000 := by decide
  have b6 : getDNat bK 6 = 20000 := by decide
  have c6 : getDNat wK 6 = 40000 := by decide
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
  linarith [hX 0, hX 1, hX 2, hX 3, hX 4, hX 5, hX 6]

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x003bdfb : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x003bdfb : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x003bdfb : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x003bdfb : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 70050 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with (((he | he) | he) | he) | he
    · exact shiftHits_mem points E7 I7 10 w7 index7 e he
    · exact shiftHits_mem points E8 I8 11 w8 index8 e he
    · exact shiftHits_mem points E9 I9 12 w9 index9 e he
    · exact shiftHits_mem points E10 I10 13 w10 index10 e he
    · exact shiftHits_mem points E11 I11 14 w11 index11 e he
  have s7 := shiftHits_le points E7 I7 10 A7 B7 w7 _ hvalid (by decide) index7 lengths7 dominant7 ψ hsupport
  have s8 := shiftHits_le points E8 I8 11 A8 B8 w8 _ hvalid (by decide) index8 lengths8 dominant8 ψ hsupport
  have s9 := shiftHits_le points E9 I9 12 A9 B9 w9 _ hvalid (by decide) index9 lengths9 dominant9 ψ hsupport
  have s10 := shiftHits_le points E10 I10 13 A10 B10 w10 _ hvalid (by decide) index10 lengths10 dominant10 ψ hsupport
  have s11 := shiftHits_le points E11 I11 14 A11 B11 w11 _ hvalid (by decide) index11 lengths11 dominant11 ψ hsupport
  refine combine (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask03BDFB

namespace Mask03BDFD

private def points : List Nat := [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 40000, 40000, 40000, 40000, 40000, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 20000, 20000, 20000, 20000, 20000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 10. -/
private def E7 : List Nat := [0, 2, 3, 5, 6, 7, 15, 17]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 10), (2, 11), (4, 12), (5, 13), (6, 14), (12, 0), (14, 1)]
private def A7 : List (List Int) := [
  [700, 210], [], [], [-675, -3690, -19488],
  [], [3181, -16198, 11049], [1120, 823], [1409, 6673],
  [], [], [-537, -178], [3995, -20804, 13493],
  [8128, 14437], [-8611, -21201, -7052], [762, 2620], [],
  [], [], [], [7942, 14229],
  [-8382, -20461, -6886], [-620, -3472, -17898], [], [-2298, -946],
  [], [], [], [],
  [], [-285, 92], [], [-6055, -4380],
  [], [], [], [],
  [-122, -168], [], [], [],
  [], [], [], [],
  [], [], [-4271, -2568], [],
  [], [], [], [],
  [], [], [4, -1108, -4751], [4078, -21327, 13577],
  [], [], [], [],
  [], [], [], [-3330, -8027, -2710]]
private def B7 : List (List Int) := [
  [], [], [4903, -19933, 19783, -1501], [],
  [], [], [10200, -14549, -18516, -8453], [20126, 1268, 11764],
  [8583, -16327, 22103, 2915], [], [], [],
  [], [], [12485, -11248], [10078, -15488, -18259, -7093],
  [], [-32555, -11990, 8868], [], [],
  [], [], [28466, 166, 16316], [-22396, 3924],
  [-2001, 11044], [-4063, 11269], [-1708, -15885], [],
  [], [], [], [],
  [], [-3853, 12184], [-4672, 13088], [-29803, -9910, 8398],
  [], [], [], [],
  [-1819, -17509], [-2713, 11837], [-3892, 12091], [7700, -21555, 24741, 74],
  [-22101, -9466, 5656], [], [], [],
  [], [], [], [9583, -14260, -17847, -8005],
  [], [18683, 1623, 10972], [], [],
  [], [], [], [11367, -10207],
  [-25526, 4465], [7909, -11978, -14818, -6518], [7331, -18835, 21709, 1715], []]
private def w7 : List Nat := [44973, 78136, 79250, 94007, 120000, 84776, 83402, 90421, 0, 45000, 55872, 81282, 98109, 83957, 105507, 83742, 0, 0, 45000, 93959, 83526, 95293, 66172, 93841, 0, 0, 0, 45000, 67152, 63193, 86111, 105537, 0, 0, 0, 0, 44997, 89497, 120000, 86424, 0, 0, 0, 0, 0, 45000, 95154, 96595, 0, 0, 0, 0, 0, 0, 43809, 43072, 0, 0, 0, 0, 0, 0, 0, 40855]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 4 = true := by decide
private theorem fast7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.fastRow E7 (SevenPointCertificate.resZ E7 A7 B7 w7)) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7 fast7

/-! Shift 11. -/
private def E8 : List Nat := [0, 2, 4, 5, 6, 16, 17]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 11), (3, 8), (4, 13), (5, 14), (13, 1), (14, 2)]
private def A8 : List (List Int) := [
  [], [], [531, 1960], [-13388, -12008],
  [], [-4880, -28190], [], [],
  [289, 1392], [], [10930, 4389], [13067, -11198],
  [], [], [], [],
  [], [-1720, -1477], [-11739, -10577], [],
  [-1945, -11094], [], [], [],
  [], [], [], [-1231, 731],
  [], [], [], [],
  [], [2397, -1781], [], [],
  [], [], [], [],
  [7805, 3343], [13887, -12292], [], [],
  [], [], [], [],
  [1897, 1625]]
private def B8 : List (List Int) := [
  [], [], [-20248, 3046, -23435], [],
  [], [], [9164, -17063], [28623, -6428],
  [], [], [], [],
  [9870, -23278, -7548], [23803, 5084], [], [26536, -5845],
  [], [], [], [10129, -16460],
  [10375, -29919], [], [], [13908, -4345],
  [], [], [], [],
  [18160, -6007], [], [], [-21685, 3262, -25096],
  [], [], [], [],
  [], [], [9881, -23555, -7178], [26079, 5463],
  [], [], [], [],
  [], [8503, -23980], [8962, -21323, -6301], [-18350, 2694, -22375],
  []]
private def w8 : List Nat := [45000, 76970, 71370, 103827, 101706, 79074, 101243, 0, 44898, 83083, 113063, 105192, 85187, 90378, 0, 0, 45000, 109126, 107515, 101323, 63516, 0, 0, 0, 45000, 64465, 84800, 87529, 0, 0, 0, 0, 45000, 84055, 91265, 0, 0, 0, 0, 0, 41395, 60571, 0, 0, 0, 0, 0, 0, 44687]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 3 = true := by decide
private theorem fast8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.fastRow E8 (SevenPointCertificate.resZ E8 A8 B8 w8)) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8 fast8

/-! Shift 12. -/
private def E9 : List Nat := [0, 3, 4, 5, 8, 15, 16, 17]
private def I9 : List (Nat × Nat) := [(0, 10), (2, 8), (3, 9), (4, 14), (7, 12), (12, 1), (13, 2), (14, 3)]
private def A9 : List (List Int) := [
  [], [1836, -1393], [], [5982, -9567],
  [-5810, 19621, -4776], [-3639, 6956, 4194], [-4012, -2893], [],
  [], [], [], [-7281, 24706, -5920],
  [178, -8142], [], [1439, 1204], [-2747, 7879, 4625],
  [], [], [-416, 572], [128, 338],
  [18347, -4853, 3011], [2419, 2339], [-4153, 10106, 5719], [-938, -818],
  [], [], [], [],
  [], [3121, -27], [], [],
  [], [], [], [],
  [], [], [], [9857, -1197],
  [], [], [], [],
  [], [1836, -3071], [722, -4811], [12930, -2605, 2779],
  [], [], [], [],
  [], [], [-381, -391, -1545], [-5919, 19992, -4821],
  [], [], [], [],
  [], [], [], [-2837, -1056]]
private def B9 : List (List Int) := [
  [], [-12700, -13450, 19297], [-145, 29428, -5404, -11285], [],
  [], [-14977, -24475], [-14106, -12474, 3864], [-21268, 12574, 450, 4865],
  [], [], [], [],
  [], [-24246, 16384, -716, 7186], [-11112, -14598, 8348, -19426], [16075, 3499],
  [], [-270, 22870, 423, -11590], [], [],
  [], [-21060, -19262, 5845], [-22814, 15369, -390, 6658], [-10200, -14778, 8090, -19607],
  [-3256, -15227], [], [], [],
  [-14718, -14782, 21426], [], [], [],
  [], [-2645, -15554], [], [],
  [], [], [], [],
  [], [], [], [-13819, -22581],
  [-9333, -13241, 7311, -17544], [], [], [],
  [], [], [], [13486, 3005],
  [-24434, 14019, 2, 5534], [-794, 26724, -3149, -11264], [], [],
  [], [], [], [-11502, -14760, 8691, -20144],
  [-16273, -14431, 4634], [-13742, -14829, 19977], [529, 25307, -2657, -11002], []]
private def w9 : List Nat := [45000, 84005, 68870, 101511, 97921, 74871, 100300, 88284, 0, 45000, 87119, 85076, 104236, 74577, 80641, 101915, 0, 0, 44974, 119993, 101538, 76997, 72336, 81305, 0, 0, 0, 45000, 75289, 84469, 110454, 78426, 0, 0, 0, 0, 45000, 88816, 78791, 90342, 0, 0, 0, 0, 0, 44359, 76235, 70522, 0, 0, 0, 0, 0, 0, 44864, 58660, 0, 0, 0, 0, 0, 0, 0, 44541]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 4 = true := by decide
private theorem fast9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.fastRow E9 (SevenPointCertificate.resZ E9 A9 B9 w9)) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9 fast9

/-! Shift 13. -/
private def E10 : List Nat := [0, 2, 3, 4, 7, 8, 15, 16, 17]
private def I10 : List (Nat × Nat) := [(0, 11), (1, 8), (2, 9), (3, 10), (6, 12), (7, 13), (12, 2), (13, 3), (14, 0)]
private def A10 : List (List Int) := [
  [-1080, 304], [-1786, 927], [-1093, 986], [121, -266],
  [6330, -14922, -2570, 13513], [-11141, -3599], [-3306, -1560, -3966], [-592, -144],
  [-1858, 3137], [], [-84, -240], [-782, 395],
  [-106, 505], [-6379, -944], [-8440, 11359, 1313], [-2562, 4672],
  [9479, -7609], [-6063, -454, 145], [], [],
  [-281, 1435], [-830, 502], [-10789, 12256, 1003], [-1692, 2078, 19547],
  [8817, -6719], [-10402, -588, 212], [-9230, -4264, -11305], [],
  [], [], [-1601, 2667], [-1855, 2404, 21669],
  [5917, -13647, -2359, 12048], [-12574, -151, 119], [-3371, -1326, -4504], [-62, 547],
  [], [], [], [],
  [], [], [], [-1129, -1379],
  [336, -1452], [], [], [],
  [], [], [], [-1067, -1131],
  [1189, -2123], [], [], [],
  [], [], [], [],
  [-5286, 6276, 688], [-1411, 1794, 12961], [4298, -8325, -1833, 7635], [],
  [], [], [], [],
  [], [], [1928, -3568, -964, 3179], [-11422, -3299],
  [], [], [], [],
  [], [], [], [],
  [-3536, -446]]
private def B10 : List (List Int) := [
  [], [], [-4337, -520, -22718, 10441], [22515, 3611, 1422, 16160, 7228, 10018],
  [], [], [16512, -9679, -10406], [5479, 926, 15510, -24937],
  [18112, -17091, 11613, -56, 522], [-6142, -1255, -28204, 12547], [], [],
  [], [], [], [-1652, -3540, -7924, 25272],
  [25924, -913], [20237, -12143, -12412], [], [23932, 3840, 868, 15843, 8284, 8323],
  [], [], [], [],
  [17266, -14751, 12713, 439, -871], [-1510, -4786, -7790, 24451], [25486, -1351], [],
  [-4451, -682, -22633, 10633], [11585, 15020, 2768, 15659, 12328, 13421], [], [],
  [], [4784, 467, 14078, -22762], [17846, -16967, 10428, -284, 240], [-1330, -5631, -7846, 25032],
  [], [-16125, 838], [-9356, -9958], [53, 9558],
  [], [], [], [],
  [], [379, 11004], [], [-16104, 583],
  [-7337, -8061], [24471, 9568, 2370, 18428, 11938, 11168], [], [],
  [], [], [], [],
  [], [], [16471, -15888, 11630, -2, 1422], [-1204, -5850, -7504, 23782],
  [], [], [], [],
  [], [], [], [4072, 144, 12591, -18903],
  [17209, -17267, 9466, -825, 1191], [14570, 9192, 1848, 13943, 9162, 10073], [], [],
  [], [], [], [],
  [22171, -12673, -14057], [4938, 1856, 11753, -21350], [-5405, -569, -28499, 12914], [18097, 5965, 1378, 15985, 7807, 11966],
  []]
private def w10 : List Nat := [44936, 70187, 87681, 73208, 97401, 107084, 94814, 75316, 81570, 0, 44996, 71104, 87707, 104884, 109899, 82743, 78967, 82597, 0, 0, 44893, 72713, 97283, 87552, 79941, 80383, 75871, 0, 0, 0, 44516, 91493, 95459, 75122, 82565, 83902, 0, 0, 0, 0, 45000, 54858, 86949, 93217, 77400, 0, 0, 0, 0, 0, 45000, 86999, 85402, 88910, 0, 0, 0, 0, 0, 0, 41608, 77338, 62101, 0, 0, 0, 0, 0, 0, 0, 43624, 71700, 0, 0, 0, 0, 0, 0, 0, 0, 44364]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 6 = true := by decide
private theorem fast10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.fastRow E10 (SevenPointCertificate.resZ E10 A10 B10 w10)) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10 fast10

/-! Shift 14. -/
private def E11 : List Nat := [2, 3, 4, 6, 7, 8, 15, 16]
private def I11 : List (Nat × Nat) := [(1, 9), (2, 10), (3, 11), (5, 12), (6, 13), (7, 14), (12, 3), (13, 0)]
private def A11 : List (List Int) := [
  [], [], [1855, -2044], [],
  [-16489, 6412], [10850, 16436, 11263, -7536], [], [-10154, -10853],
  [], [-819, 967], [], [-14502, 5466],
  [10231, 16171, 10707, -7211], [-10430, -13177, 6314], [-5477, -6806], [2760, 493],
  [], [], [], [13480, 19515, 13736, -8987],
  [-11118, -14679, 7281], [-945, 2265], [-3343, -603], [],
  [], [], [], [],
  [], [48, -4381], [], [5621, -16936],
  [], [], [], [],
  [978, 2962], [], [796, -2225], [2039, 1406],
  [], [], [], [],
  [], [], [-202, -134], [],
  [], [], [], [],
  [], [], [5671, 7959, 5748, -3746], [-11875, -15287, 7811],
  [], [], [], [],
  [], [], [], [-82, 187]]
private def B11 : List (List Int) := [
  [], [], [], [],
  [], [], [8435, 17323, -9603], [],
  [-7596, -1819, -4047, 22229, 14441], [], [], [],
  [], [], [325, 13624, 832, -17825], [7995, 20614, -11621],
  [-18943, -4292], [-8085, -2016, -5781, 22390, 15048], [], [],
  [], [], [8457, 20355, 1153], [1815, 16454, 2501, -23273],
  [3921, 23219, -3810], [-2924, 4164], [], [],
  [], [], [], [],
  [-2219, -16041], [3380, 18449, -2770], [-1601, 2937], [-9481, -2135, -14562, 22326, 16794],
  [], [], [], [],
  [], [-2271, -14329], [3867, 21704, -3413], [-19027, -4196],
  [-6871, -1833, 4824, 25509, 14565], [], [], [],
  [], [], [], [8021, 18961, 1578],
  [1803, 13050, 2939, -19293], [7599, 19833, -11144], [], [],
  [], [], [], [],
  [9081, 21315, 1461], [248, 16765, 2690, -22192], [-9722, -2742, -7703, 25629, 17635], []]
private def w11 : List Nat := [45000, 80997, 100755, 91549, 91237, 91423, 96827, 108955, 0, 44919, 78469, 106695, 75385, 93360, 90976, 88410, 0, 0, 45000, 78398, 99834, 94815, 95063, 78904, 0, 0, 0, 45000, 65650, 100058, 98682, 104078, 0, 0, 0, 0, 44513, 73165, 91999, 92745, 0, 0, 0, 0, 0, 45000, 91231, 80957, 0, 0, 0, 0, 0, 0, 37870, 41753, 0, 0, 0, 0, 0, 0, 0, 44997]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 5 = true := by decide
private theorem fast11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.fastRow E11 (SevenPointCertificate.resZ E11 A11 B11 w11)) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11 fast11

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2832036, [60657, 70309, 80303, 90686, 56600, 68480, 77253, 69104, 68970, 59749, 78418, 86698, 61179, 79467, 59289, 73164, 68411, 81567, 79164, 51588, 69487, 64946, 57002, 76351, 85047, 63295, 83099, 66021, 87205, 67643, 83507, 63024, 64042, 64056, 77755, 59938, 60349, 80114, 64039, 74060]),
  (2826086, [114028, 25984, 101395, 93199, 58759, 41711, 13902, 91095, 48395, 100020, 48858, 70632, 84359, 63987, 72620, 102062, 90450, 71247, 53950, 76315, 55856, 78315, 74560, 55090, 66114, 86461, 61158, 81590, 70604, 108326, 76933, 58442, 56828, 62571, 93516, 52698, 74750, 44981, 55212, 89113]),
  (2866982, [123461, 34449, 73259, 83780, 39296, 34573, 27259, 71472, 64216, 97696, 74023, 87268, 95857, 73959, 77008, 96671, 105071, 51522, 68171, 92700, 61924, 82867, 78627, 55213, 85149, 96417, 51350, 72234, 65117, 92397, 71670, 73406, 53538, 66183, 91295, 37224, 53586, 56139, 56994, 93941]),
  (2872339, [49609, 94352, 61176, 84989, 50868, 95097, 73636, 57471, 90854, 67679, 80085, 32922, 115925, 47329, 91572, 43278, 86637, 85276, 83073, 72096, 74619, 36315, 50987, 49073, 72744, 110484, 95591, 60413, 63433, 102913, 66628, 90981, 114306, 65302, 67671, 71219, 62728, 57418, 33999, 61591]),
  (3097572, [71913, 86848, 78587, 34238, 58339, 88649, 87264, 71492, 88242, 88013, 101155, 89155, 69345, 78569, 81212, 77454, 41427, 85039, 50435, 75111, 39043, 86983, 109175, 83254, 61469, 81119, 99056, 59071, 112489, 73499, 67914, 75084, 92169, 56430, 133130, 79505, 85214, 27303, 99119, 74059]),
  (2732995, [70225, 79809, 60333, 84291, 75206, 78437, 105502, 94439, 38418, 78899, 41033, 58604, 92895, 65912, 88002, 90441, 32129, 54138, 61876, 45792, 70171, 89535, 91739, 44654, 90334, 67160, 16021, 29287, 74844, 74455, 75412, 80297, 72179, 40796, 41981, 75188, 48904, 83752, 111040, 58865]),
  (2707876, [67764, 34359, 65106, 42557, 101578, 93256, 65909, 62352, 75118, 65039, 86236, 35417, 44542, 13370, 75917, 58772, 77430, 32794, 54720, 64899, 81016, 67721, 69571, 66235, 91516, 60411, 76947, 98549, 69831, 36444, 102595, 71728, 79834, 79517, 91030, 28009, 70157, 92986, 101255, 55389]),
  (3028828, [89799, 91991, 94151, 84397, 98186, 83664, 58024, 78477, 71139, 97150, 39318, 88289, 66312, 67570, 88582, 68333, 64987, 132650, 62161, 111611, 78378, 78814, 60451, 81042, 60857, 79653, 101438, 65418, 41631, 29564, 80860, 107602, 50425, 38407, 73868, 65856, 75524, 100329, 73911, 48009]),
  (2846182, [59200, 99793, 84427, 86536, 81128, 77503, 40886, 86743, 88014, 13706, 76827, 61054, 105546, 76519, 44237, 83768, 96932, 72189, 59717, 88859, 55659, 83093, 68828, 85599, 37851, 12292, 43310, 100143, 83020, 68490, 40846, 92455, 86503, 76201, 65244, 74864, 59949, 78930, 88726, 60595]),
  (2777181, [44918, 51447, 64537, 64464, 59045, 61263, 75899, 65091, 71306, 91577, 89723, 72441, 100919, 68907, 41964, 39230, 37622, 71501, 75706, 74650, 85413, 69269, 68614, 91094, 35798, 93871, 29465, 86745, 82570, 32271, 84236, 80142, 36572, 88831, 59324, 97835, 114842, 70268, 43207, 104604]),
  (2978394, [64859, 75662, 95423, 46255, 86093, 54792, 63842, 78243, 76787, 90930, 98391, 79503, 83047, 124272, 72892, 59740, 44781, 78513, 90495, 65231, 97408, 46075, 122791, 64766, 93260, 47675, 89839, 101197, 27932, 88951, 79603, 54103, 92365, 85868, 26352, 52462, 65298, 68027, 75134, 69537]),
  (2772502, [68803, 64418, 72490, 81972, 78839, 76696, 72247, 24072, 75988, 78162, 41202, 53767, 27284, 95260, 63189, 106950, 61330, 40595, 54821, 90891, 64589, 54121, 82574, 85988, 67081, 55897, 81128, 31002, 45602, 73134, 60688, 60680, 89761, 108523, 86788, 118755, 69813, 87196, 44785, 75421]),
  (2889431, [75280, 97698, 67746, 91322, 88914, 83455, 44863, 68798, 59515, 17213, 100808, 73434, 104572, 78102, 46925, 88985, 89259, 72098, 57142, 74820, 49537, 98856, 65480, 89639, 39043, 35528, 59578, 115334, 78205, 72920, 29282, 99373, 86227, 76491, 63767, 80860, 51048, 75021, 80308, 61985]),
  (2981317, [122531, 90611, 97646, 39717, 53492, 55070, 101997, 89213, 61452, 65663, 59267, 104849, 37615, 47045, 63463, 27000, 110153, 68797, 90760, 69928, 102150, 88036, 47021, 96660, 71955, 73109, 57652, 50902, 79647, 96375, 71013, 63859, 89598, 110277, 53583, 80927, 90953, 56897, 91967, 52467]),
  (2879144, [81526, 67770, 54384, 95312, 82534, 76246, 83230, 14685, 71824, 70986, 43573, 47975, 39691, 78621, 53769, 113488, 65074, 35041, 78256, 99667, 70411, 68137, 96681, 100441, 82181, 56349, 94823, 41760, 62947, 87501, 61630, 70461, 71302, 94842, 81099, 117083, 81636, 83501, 37925, 64782])
]
private def row1 : MatrixRow := [
  (2869184, [67988, 70778, 56402, 86668, 56203, 75717, 71426, 66582, 55532, 54888, 66780, 80699, 80433, 79795, 73748, 62817, 71689, 80347, 73434, 64615, 60049, 64121, 65515, 88886, 97760, 69078, 84783, 76098, 86354, 71582, 82222, 70985, 72398, 70001, 75424, 55638, 70478, 80711, 63375, 67185]),
  (2945141, [36319, 89796, 92850, 85113, 44459, 94594, 58461, 63517, 95903, 66231, 94172, 40121, 98633, 32073, 102008, 72758, 81391, 88481, 88510, 68461, 84642, 41459, 43570, 39232, 75910, 105961, 98843, 55455, 69550, 93385, 75855, 75297, 100737, 92512, 50901, 101151, 47522, 55806, 68081, 75421]),
  (3037720, [119686, 16341, 88170, 98064, 35904, 50009, 45148, 86775, 93523, 94623, 50603, 90758, 99525, 82101, 74573, 117258, 99242, 53381, 92682, 62186, 76646, 100939, 73644, 55228, 64828, 89061, 73377, 77340, 63695, 88734, 86375, 81899, 59985, 72645, 97708, 52417, 60119, 61873, 60288, 90367]),
  (3019306, [103444, 93385, 92129, 74617, 114307, 88808, 46373, 64396, 83773, 96978, 57171, 103870, 71616, 64723, 89258, 62743, 65644, 111549, 50850, 89451, 87462, 72619, 52496, 81098, 65852, 81673, 102028, 59824, 43053, 29290, 81385, 118027, 55534, 27587, 64734, 67331, 80916, 102354, 69969, 50989]),
  (3021897, [40800, 99843, 27645, 41669, 108794, 25015, 69496, 78081, 91729, 74683, 53881, 55330, 59793, 101520, 91301, 85165, 97106, 96980, 79242, 84513, 89859, 107367, 40186, 50900, 105008, 80520, 58092, 87367, 87243, 82295, 87461, 52937, 51613, 79859, 90520, 89838, 73770, 76254, 81615, 86607]),
  (3052415, [70568, 93013, 67076, 31212, 55149, 73350, 94962, 74257, 94749, 87867, 104409, 98535, 71008, 68840, 72188, 87679, 39811, 79327, 68471, 82166, 59580, 70934, 110715, 88516, 61515, 71613, 91103, 67416, 114817, 68448, 79208, 75055, 91292, 39330, 134216, 78135, 72390, 15310, 82786, 65399]),
  (2745154, [78450, 79080, 53043, 71257, 74422, 95203, 110697, 98190, 50577, 68574, 43741, 62020, 93289, 72658, 89580, 101029, 38326, 56129, 47438, 46368, 72028, 92554, 96306, 38292, 95836, 86756, 27139, 38761, 75335, 65773, 44198, 78383, 70310, 46971, 33409, 76121, 73829, 74667, 76986, 51429]),
  (2854370, [53715, 55653, 59630, 93365, 92304, 76181, 64887, 35954, 73770, 90402, 60136, 61339, 37621, 88306, 56314, 113485, 72475, 33688, 54004, 98321, 88339, 51570, 83805, 106565, 81757, 43669, 81458, 25860, 50318, 75892, 75154, 63509, 108150, 94319, 85509, 111672, 71034, 85940, 42299, 56001]),
  (2823156, [99473, 71322, 84067, 48314, 50379, 68057, 88238, 118390, 43208, 65621, 63033, 98817, 33100, 51937, 65743, 17332, 99908, 69428, 93393, 70391, 102247, 78754, 41914, 98598, 65444, 60714, 64565, 45698, 62774, 96918, 40115, 79271, 82228, 98446, 64451, 85364, 75851, 50410, 77136, 52107]),
  (2898255, [77402, 94807, 79123, 108802, 84253, 84523, 39767, 85079, 92204, 22118, 100098, 61376, 85126, 86957, 25009, 65822, 81663, 76243, 73068, 87922, 51807, 101831, 79352, 74607, 37437, 48547, 38293, 108582, 88996, 75335, 44970, 73680, 91118, 59345, 67695, 92032, 40015, 83195, 79766, 50290]),
  (2803465, [43904, 62625, 60418, 67561, 61677, 63981, 67282, 66353, 74138, 98054, 79210, 82733, 107775, 55067, 32869, 39061, 27516, 63672, 66347, 76215, 76646, 79032, 72120, 78291, 50857, 79616, 38042, 81302, 80870, 54560, 88851, 78035, 38141, 101644, 54191, 84059, 134490, 78428, 48984, 108848]),
  (2971326, [64378, 88046, 88788, 41922, 77110, 68254, 74241, 77031, 58481, 95122, 102072, 64140, 78669, 132320, 71908, 61541, 62358, 81759, 102825, 50312, 83658, 58506, 135124, 68839, 71268, 65005, 90430, 95887, 16702, 82392, 79488, 56933, 87755, 82908, 35498, 31751, 54736, 77648, 76017, 79504]),
  (2837002, [30077, 36663, 77464, 82183, 70587, 58247, 93520, 66910, 68581, 93391, 73071, 78184, 90234, 64854, 33024, 41285, 64821, 70094, 70232, 75023, 69667, 55919, 71798, 93917, 45089, 102771, 38024, 99667, 81320, 31209, 84551, 95799, 50362, 88853, 52298, 93966, 121229, 60258, 53408, 108452]),
  (2947732, [74484, 89265, 78224, 101113, 81784, 83415, 56358, 64151, 76331, 13767, 93292, 73983, 96879, 81868, 68526, 76513, 109123, 78420, 72296, 85361, 47210, 99798, 89223, 62317, 19736, 10511, 45981, 96818, 80623, 66524, 54327, 81465, 76260, 86981, 77562, 90582, 51180, 93669, 91015, 70797])
]
private def row2 : MatrixRow := [
  (2821806, [59858, 57529, 69281, 84584, 62998, 89277, 68068, 71678, 65074, 63632, 53445, 78539, 66193, 79910, 59559, 63942, 73026, 91939, 75432, 50224, 65275, 70051, 69875, 79138, 95674, 67470, 77043, 71640, 82698, 75266, 67810, 59473, 63452, 66460, 74552, 65531, 64052, 73891, 70516, 77751]),
  (2954878, [58586, 94403, 80016, 111396, 70215, 91671, 67841, 68535, 98135, 77502, 81961, 37055, 110188, 28380, 81678, 59682, 76155, 83925, 78995, 71022, 81096, 23050, 42812, 56058, 69062, 101199, 95209, 73542, 54267, 119847, 84730, 67327, 93990, 64907, 65627, 95416, 60362, 39194, 69405, 70437]),
  (2661220, [63497, 41223, 73722, 50418, 88069, 82209, 69254, 63504, 60400, 61861, 85183, 22690, 42146, 15714, 78729, 65541, 70755, 41159, 71207, 68388, 80212, 78555, 69606, 55537, 83188, 59129, 77395, 104700, 73813, 32209, 93470, 71642, 71576, 87392, 98347, 21832, 71546, 80664, 89719, 45019]),
  (3025197, [88000, 90370, 85177, 79783, 107385, 94670, 60606, 69303, 71424, 84762, 45787, 102765, 56718, 67272, 87700, 66409, 66159, 123437, 81195, 102967, 86942, 78844, 75535, 54336, 58115, 76390, 101819, 59753, 47219, 32222, 80081, 125189, 54317, 32334, 69358, 66650, 82418, 88655, 60681, 62450]),
  (3090659, [52034, 105671, 27245, 52509, 109476, 34701, 73306, 94560, 89356, 71353, 71029, 55489, 50086, 110441, 91731, 89410, 103924, 86710, 58319, 66375, 81537, 101168, 43203, 48826, 96345, 81079, 78059, 84386, 98233, 88714, 104101, 70938, 62724, 78062, 75308, 91142, 82509, 73710, 67368, 89522]),
  (3045348, [66481, 84953, 81430, 41978, 53565, 65482, 91984, 75374, 90418, 88659, 87358, 92277, 68064, 69863, 88682, 80305, 33386, 80224, 56126, 77474, 31669, 73841, 105233, 94470, 56533, 69948, 99614, 69971, 111052, 80628, 61447, 68535, 84744, 51199, 132675, 79357, 81125, 41071, 99613, 78540]),
  (2930118, [79208, 76006, 104744, 42399, 88646, 49825, 79866, 71350, 75578, 82275, 98037, 78149, 63805, 110408, 65175, 84029, 30389, 91649, 93676, 50081, 75236, 48506, 95603, 56820, 73398, 49592, 85762, 95950, 25550, 98302, 75141, 63225, 86563, 96780, 37347, 33939, 70200, 89462, 68130, 89317]),
  (2764533, [64447, 66066, 56370, 90592, 81116, 67704, 71344, 24365, 77515, 88679, 51049, 59361, 23008, 83329, 50424, 107948, 66511, 43110, 56902, 92139, 72263, 58557, 88082, 100500, 61367, 64817, 68685, 41988, 43305, 84126, 62529, 62147, 85006, 93004, 92600, 111847, 60829, 93297, 42517, 55088]),
  (2857195, [95739, 98517, 78816, 46209, 62276, 53317, 89941, 110403, 56317, 61635, 59872, 100162, 47442, 43439, 52202, 27104, 108206, 68510, 85835, 71370, 98110, 88649, 56613, 105081, 59940, 69696, 64944, 31281, 63917, 84675, 51732, 61117, 85605, 110125, 69059, 63008, 82692, 56309, 80265, 57065]),
  (2822457, [80705, 92241, 76514, 79517, 85772, 62961, 55022, 51647, 66582, 16490, 86568, 76526, 104577, 78026, 63748, 63918, 94504, 82847, 69697, 64443, 44906, 82023, 85559, 65958, 26924, 24762, 44848, 93232, 101844, 56696, 49694, 99919, 87286, 82611, 75931, 88135, 35808, 88697, 70954, 64365]),
  (2736200, [60682, 55081, 52457, 88663, 78854, 75861, 79827, 39079, 64950, 89363, 40146, 68254, 30372, 100237, 60832, 103764, 65447, 24077, 65269, 102234, 56057, 39890, 63944, 87755, 61754, 62377, 80089, 50039, 44377, 61844, 54066, 69842, 99046, 101680, 87134, 110843, 61074, 79706, 52556, 66678]),
  (3007599, [70253, 65394, 95337, 53662, 84052, 61568, 81351, 87090, 54868, 80933, 101536, 60771, 97022, 134834, 77293, 40234, 49746, 83164, 77697, 83655, 93616, 57277, 127611, 67965, 79682, 50660, 92260, 92371, 22833, 97997, 85318, 44479, 87442, 87299, 47219, 46246, 62885, 80789, 72381, 70809]),
  (2857672, [44946, 56938, 71051, 77522, 64743, 67211, 63470, 74789, 67269, 86310, 83237, 71588, 114807, 58763, 48057, 47928, 30831, 56339, 73673, 69935, 85789, 78679, 62001, 101518, 47859, 85809, 50517, 77350, 81821, 46493, 86209, 77760, 33409, 90221, 47200, 96611, 133221, 79411, 48287, 118100])
]
private def row3 : MatrixRow := [
  (2790464, [52244, 62674, 64982, 83087, 67685, 71023, 76830, 60794, 59816, 61821, 72655, 95515, 63514, 59972, 67347, 73272, 75536, 84707, 73969, 64412, 69919, 62635, 68409, 74986, 89460, 60803, 67896, 69392, 78284, 81316, 71914, 56757, 63116, 58769, 82403, 57133, 62158, 81664, 65277, 76318]),
  (2772534, [85213, 87666, 62149, 75082, 56158, 87691, 110438, 103270, 48278, 73564, 49882, 51076, 94129, 77230, 82526, 97802, 44002, 54362, 64780, 48317, 68572, 88136, 89481, 34003, 98383, 83199, 15779, 35636, 68552, 53697, 64756, 64319, 79938, 37424, 47512, 79333, 73237, 93303, 88954, 54705]),
  (2615829, [75429, 47337, 84176, 61431, 88911, 76603, 69313, 62108, 65737, 51228, 91843, 23703, 36932, 34398, 65264, 58382, 63772, 41840, 34319, 48169, 86715, 85305, 61873, 42229, 83831, 65624, 92706, 99506, 64169, 22344, 98336, 64470, 65232, 93106, 92416, 40359, 79656, 55243, 89043, 52771]),
  (2917459, [93413, 94324, 83830, 89424, 96161, 72955, 49804, 67005, 73534, 107967, 52477, 99095, 60584, 62088, 91679, 61614, 57947, 128826, 48724, 99616, 69746, 78984, 60831, 71461, 58802, 71697, 100102, 47278, 51207, 28462, 80919, 105930, 35332, 50623, 55683, 70903, 57387, 89900, 90630, 50515]),
  (3041934, [39013, 97843, 22296, 39756, 109613, 31730, 54578, 89219, 97090, 76114, 62670, 52820, 57754, 104332, 94439, 75743, 94978, 73339, 81461, 72152, 76944, 112317, 44061, 60305, 105836, 83954, 76667, 82034, 93118, 93219, 87772, 72080, 60303, 75281, 72928, 91964, 65912, 84948, 81666, 93685]),
  (2758446, [46661, 60951, 47414, 66286, 58791, 67476, 64660, 68901, 65987, 97896, 83672, 68988, 93711, 58493, 29674, 42117, 42890, 81253, 67915, 70675, 63037, 71709, 82919, 94461, 41956, 94943, 27003, 84645, 79827, 49236, 97166, 79236, 36927, 96659, 54550, 91439, 117343, 73844, 41248, 95887]),
  (2980994, [80258, 85081, 93003, 37248, 87364, 54903, 72693, 64779, 67811, 90927, 87884, 78741, 73842, 112968, 65968, 63784, 43976, 85060, 99292, 67911, 79658, 41395, 119215, 57540, 88633, 57943, 87298, 108957, 38756, 88197, 65309, 65831, 94109, 104390, 37046, 24462, 66019, 87204, 66718, 88821]),
  (2815831, [73186, 52726, 68147, 81273, 89604, 69808, 71162, 24119, 74296, 79827, 23079, 43007, 50966, 94522, 59925, 94700, 72864, 47111, 69691, 94082, 71345, 47396, 89030, 106833, 74826, 47163, 80845, 34160, 62039, 66690, 59481, 69918, 97940, 100812, 91673, 116723, 69846, 86327, 45705, 62984]),
  (2925966, [93166, 64726, 82213, 63979, 55781, 77541, 74600, 137913, 39716, 58676, 70489, 93889, 26214, 62115, 79151, 21290, 102673, 71226, 101119, 63992, 98792, 81290, 60427, 100879, 68284, 69259, 70690, 38747, 68907, 86718, 42967, 79555, 87186, 104308, 61144, 87476, 79575, 53908, 81220, 64165]),
  (2996740, [100043, 67276, 76066, 57748, 60461, 75970, 97530, 123545, 50920, 48534, 64450, 101082, 47688, 56845, 86446, 20372, 89822, 68414, 95654, 87960, 104206, 95913, 59652, 99117, 55345, 72831, 75337, 45957, 63409, 101293, 54789, 59840, 77609, 110804, 71082, 79236, 83431, 62627, 77991, 69445]),
  (2789210, [69914, 72653, 58873, 82276, 94271, 77989, 68829, 45508, 70382, 97855, 64943, 63652, 52823, 103235, 54904, 119017, 70378, 19185, 72661, 91595, 73568, 34957, 62578, 97710, 61387, 45963, 99400, 16869, 71565, 59925, 65313, 53392, 87411, 90687, 77100, 101121, 75102, 74772, 36416, 53031]),
  (3046487, [70559, 82946, 120353, 45781, 83129, 54887, 84159, 47497, 62446, 94315, 98967, 87198, 71101, 110174, 94168, 79906, 61819, 84587, 71186, 48565, 96352, 59735, 113558, 74958, 75145, 62414, 72736, 116190, 38846, 106663, 85431, 51036, 91381, 90095, 21194, 50411, 75134, 76210, 73841, 61414])
]
private def row4 : MatrixRow := [
  (2886198, [64715, 68396, 79661, 72133, 65394, 93575, 88332, 69463, 72236, 61674, 68265, 85790, 71219, 79098, 59281, 70509, 86346, 79320, 66126, 61146, 66855, 64938, 59169, 80328, 83443, 65500, 79979, 69846, 83372, 75669, 74625, 53890, 60240, 65206, 74432, 56295, 67690, 88255, 64407, 89380]),
  (2987534, [57378, 95198, 73011, 99672, 51977, 79492, 73269, 74118, 74968, 82066, 82557, 22259, 97059, 33997, 78668, 59858, 78284, 100576, 75654, 78477, 89246, 15875, 56790, 52278, 52782, 103869, 102721, 65973, 81401, 103859, 74220, 72210, 108354, 73915, 67458, 89230, 57073, 78532, 85976, 87234]),
  (2987866, [128155, 10950, 68288, 70961, 28383, 55745, 39281, 96948, 77545, 89014, 61883, 82579, 98855, 81380, 66021, 114073, 110181, 67504, 71285, 76586, 93028, 67771, 78903, 59210, 71417, 70102, 72789, 90049, 71711, 78424, 81451, 89056, 67436, 64115, 78981, 74353, 65098, 61353, 67858, 89144]),
  (2849212, [132434, 20407, 71180, 60094, 27756, 50412, 37116, 81463, 78524, 84432, 59948, 80041, 91839, 71759, 66810, 117664, 97014, 78138, 58524, 79562, 80308, 84792, 61263, 48778, 68088, 79969, 70569, 83306, 53379, 80244, 71343, 72946, 69476, 72174, 83285, 65739, 53483, 47342, 57047, 100564]),
  (3060826, [71681, 80442, 89986, 48854, 68828, 71583, 96208, 77420, 83453, 94520, 104681, 77226, 70930, 91598, 78732, 91216, 41153, 67893, 79635, 70568, 49228, 77915, 82705, 102112, 51035, 75913, 95581, 65689, 116723, 68020, 53478, 77993, 92098, 29537, 121027, 75424, 84267, 20451, 87790, 77233]),
  (2863155, [73744, 78098, 72170, 82359, 71485, 80304, 125173, 81048, 30977, 83029, 60050, 76925, 82752, 65627, 90881, 105638, 54535, 58718, 53658, 50507, 74715, 98950, 88540, 36821, 85398, 87179, 20762, 53226, 87353, 79634, 73084, 70897, 93243, 45309, 29369, 72940, 78495, 85575, 79393, 44594]),
  (2639770, [75048, 48815, 70405, 62282, 78792, 67802, 88878, 54100, 74126, 48863, 92759, 24245, 37416, 20583, 72972, 59258, 82165, 29197, 57862, 68310, 64244, 85409, 85267, 53146, 86099, 68716, 104902, 106250, 70576, 40905, 85140, 75345, 49890, 71608, 64946, 41260, 77935, 65498, 84938, 43818]),
  (2970685, [77416, 79017, 92396, 83284, 103799, 80145, 60924, 72617, 81437, 95531, 39857, 115161, 68424, 69241, 92101, 63141, 71482, 98802, 67143, 121158, 51418, 64522, 51988, 69473, 58656, 84639, 98308, 70463, 45252, 25181, 80970, 101527, 61847, 40044, 53913, 70960, 80237, 94359, 82425, 51427]),
  (2946362, [69646, 93873, 80873, 101757, 95802, 79784, 53502, 59607, 83040, 12753, 95995, 78619, 105393, 72730, 63598, 71171, 99156, 75564, 63658, 76665, 58371, 96042, 87633, 81320, 49293, 28275, 27579, 104529, 77177, 62171, 40825, 101170, 88038, 83297, 79898, 87673, 42375, 70235, 70867, 76408]),
  (2829281, [40834, 59514, 66140, 69538, 60290, 60845, 68491, 68936, 73357, 93420, 78166, 80818, 109470, 43321, 52257, 53780, 32482, 64473, 77486, 59229, 74568, 78060, 73607, 101419, 46173, 78478, 41335, 98175, 80935, 52413, 80011, 81642, 29176, 102077, 51016, 102459, 125166, 75236, 37384, 107104]),
  (3014548, [70981, 85212, 93924, 54056, 85450, 54880, 70132, 72498, 52231, 88895, 86633, 73134, 79365, 127836, 67709, 55370, 40179, 84774, 104009, 69777, 77517, 51782, 131350, 64337, 88128, 62101, 89426, 104838, 29770, 106370, 75523, 64281, 82306, 91925, 43738, 29486, 71175, 80116, 72785, 80549])
]
private def row5 : MatrixRow := [
  (2898414, [73078, 61431, 70108, 73614, 66622, 97370, 83054, 73892, 69525, 64905, 73335, 78942, 73237, 83490, 64043, 64453, 77284, 83733, 67205, 61915, 74456, 55043, 63187, 89075, 97305, 64790, 74828, 80027, 82452, 72943, 71973, 62352, 53978, 62450, 75587, 73133, 60253, 83246, 64375, 75725]),
  (2990334, [72802, 95242, 63416, 88599, 54950, 103714, 71768, 53518, 81367, 77686, 92626, 38654, 104157, 39135, 77880, 66019, 75804, 100133, 79173, 79903, 81140, 26741, 33933, 36531, 64063, 105370, 88224, 71057, 54989, 111256, 60538, 73421, 99831, 92581, 70895, 92218, 72663, 62810, 89570, 85957]),
  (2920110, [138230, 23296, 66692, 76022, 57390, 51410, 32511, 84202, 76743, 92023, 65758, 87674, 86950, 65997, 52403, 100733, 100500, 65018, 52203, 83831, 76487, 78276, 91412, 53085, 66390, 90764, 69053, 72679, 79779, 97581, 91302, 75871, 61734, 68390, 74993, 59473, 46748, 49924, 53626, 102957]),
  (3069379, [63024, 106868, 46266, 37535, 99620, 32316, 69138, 70671, 79726, 81617, 69908, 57835, 47860, 114409, 107623, 76726, 106225, 77464, 74325, 77893, 86700, 93493, 34686, 60147, 85468, 88054, 56098, 99873, 107818, 95448, 93337, 67345, 60159, 71384, 67540, 99127, 79705, 82649, 75439, 67860]),
  (3150246, [76985, 82912, 78155, 51715, 48149, 72812, 104244, 61834, 89216, 93981, 101277, 75890, 61755, 78377, 73957, 79818, 55909, 77723, 69713, 75853, 17393, 90294, 108240, 94088, 76507, 75548, 111031, 65067, 120848, 84758, 60837, 95783, 81348, 53629, 112156, 80378, 100100, 42817, 101333, 67816]),
  (2792829, [70972, 80980, 59157, 78187, 68779, 80749, 132773, 100416, 34893, 80800, 40589, 83332, 90980, 64199, 77701, 110535, 47835, 44929, 58374, 60183, 49100, 77653, 77384, 38341, 88201, 90553, 35042, 61971, 72208, 54359, 62284, 77658, 89362, 53368, 30348, 78750, 61755, 79940, 91445, 56744]),
  (2735219, [76455, 31746, 74081, 52683, 91948, 86432, 80746, 60729, 76752, 69427, 96053, 23137, 44314, 14932, 82563, 67224, 80539, 34599, 85360, 65947, 79936, 88467, 67805, 61106, 70534, 48455, 86488, 104192, 73496, 28304, 95307, 57753, 72377, 73505, 78546, 44163, 75240, 83175, 94670, 56033]),
  (2933545, [105086, 85220, 84567, 59805, 72381, 57301, 98869, 114092, 51122, 39845, 58470, 106781, 48448, 47604, 67334, 28607, 98879, 71525, 95113, 79297, 98802, 84610, 59320, 111768, 64496, 83763, 65830, 29098, 63162, 92910, 51596, 54501, 85645, 114499, 73050, 59076, 87084, 54474, 74420, 55095]),
  (2846291, [58676, 105482, 77956, 95960, 80396, 77321, 36229, 80632, 73846, 8719, 96060, 72384, 102834, 77223, 45158, 93408, 107728, 77669, 51079, 79649, 46729, 91548, 83084, 85682, 33008, 23873, 43245, 101079, 84390, 67540, 31192, 88646, 84690, 74452, 67770, 75423, 54868, 72832, 82136, 55695]),
  (2766405, [41688, 52208, 52575, 78331, 44273, 58898, 55768, 72490, 104362, 81905, 84512, 84427, 92986, 73160, 47428, 41428, 29921, 66506, 70557, 66992, 81177, 70476, 72356, 91111, 42691, 96670, 33561, 82305, 74498, 37659, 77491, 69933, 47523, 81495, 42637, 95760, 135395, 77468, 59073, 96711])
]
private def row6 : MatrixRow := [
  (2823832, [70112, 63657, 66619, 75993, 63159, 96666, 83970, 59333, 69844, 61378, 60001, 80598, 68402, 84166, 59829, 62993, 75074, 82039, 70662, 69626, 71139, 68840, 67505, 74379, 81587, 69453, 78004, 72807, 86794, 78997, 69712, 46900, 49486, 63879, 73298, 63558, 61079, 77421, 66449, 78424]),
  (2987118, [51929, 94161, 75201, 100838, 58383, 91425, 67388, 64182, 85449, 92526, 89278, 37437, 107037, 38364, 81467, 55347, 87929, 83984, 77232, 76896, 85929, 22248, 57014, 31124, 71635, 99490, 98854, 55761, 82032, 112098, 44164, 79103, 90769, 91011, 68639, 76315, 71877, 71664, 84410, 76528]),
  (3002884, [88150, 93699, 75495, 78654, 86992, 80300, 58387, 71933, 85118, 91474, 57247, 94137, 58305, 56922, 78808, 62260, 77897, 112374, 74466, 114862, 68050, 89019, 82223, 69391, 66184, 82214, 117929, 54733, 39654, 30498, 74357, 103238, 48413, 29596, 47116, 74379, 80321, 102170, 81025, 64894]),
  (3112551, [36277, 90894, 37768, 58459, 109435, 26768, 77933, 101272, 78510, 70669, 65605, 70225, 51745, 108077, 102909, 85111, 100856, 71366, 79720, 90702, 69580, 87306, 36889, 64847, 90479, 93155, 73524, 96334, 99503, 83619, 91209, 66743, 63912, 79114, 72653, 98507, 59458, 84390, 89302, 97726]),
  (3207445, [69336, 70972, 92132, 51480, 62745, 87575, 102075, 74641, 96309, 91412, 94787, 83294, 67768, 75383, 101192, 80590, 45483, 79974, 66871, 76924, 38803, 91204, 100112, 103520, 55604, 70507, 86844, 71884, 110296, 86219, 73435, 73611, 100987, 50870, 129799, 76973, 86934, 41522, 99635, 87743]),
  (2830584, [89736, 77012, 69803, 81913, 84763, 84210, 121118, 103800, 32082, 76415, 67449, 61239, 101018, 69699, 78847, 114201, 29303, 48738, 66986, 42813, 74625, 97971, 61507, 53239, 86989, 87937, 43590, 53787, 71596, 60210, 40266, 73558, 82067, 40599, 44105, 76308, 67293, 80741, 69248, 63803]),
  (2808325, [57042, 58586, 72444, 91511, 80710, 70962, 62120, 33081, 77132, 92699, 47137, 45744, 30022, 92459, 51784, 111258, 74700, 42260, 80113, 90497, 81097, 54924, 82608, 104385, 72143, 55416, 74193, 29593, 54710, 65804, 56687, 63664, 107944, 86981, 92141, 112841, 72070, 86553, 35510, 56800]),
  (2866736, [104601, 85510, 73819, 58463, 51013, 74926, 73875, 109974, 56116, 45602, 60953, 104659, 31762, 46858, 86138, 17655, 91258, 57208, 94442, 73566, 104536, 89464, 62429, 99281, 76782, 66576, 60393, 52090, 67062, 85199, 49859, 63946, 86005, 106843, 52972, 94143, 89157, 40371, 71737, 49493]),
  (2838839, [53359, 93326, 76909, 94872, 76934, 81588, 39641, 66339, 68771, 9781, 92102, 74576, 105971, 82557, 66229, 74161, 106223, 83422, 64528, 68268, 21540, 100940, 97076, 69486, 35623, 37304, 44127, 87934, 75164, 61994, 51952, 91313, 75016, 88231, 72404, 88061, 50865, 75455, 79303, 55494])
]
private def row7 : MatrixRow := [
  (2833928, [68830, 64454, 71660, 74985, 61070, 87900, 74793, 54566, 62523, 59795, 59248, 81908, 69698, 79549, 67228, 64000, 75657, 85895, 74148, 58194, 74753, 61395, 61733, 83497, 88182, 64951, 78030, 77410, 94659, 71402, 75409, 55925, 67648, 58276, 65312, 65113, 61937, 78607, 70419, 83169]),
  (2649960, [62248, 31544, 78725, 55680, 87386, 79713, 85288, 70830, 64613, 63833, 77067, 35440, 36975, 35917, 81702, 51002, 80133, 24023, 56910, 77209, 58689, 58829, 68249, 46844, 82180, 74636, 80772, 118055, 66154, 22201, 84575, 79731, 72413, 82175, 79454, 47857, 65138, 69033, 97793, 58944]),
  (3149596, [84780, 78647, 95418, 88397, 92451, 98825, 72027, 86067, 82971, 94779, 57498, 94450, 63578, 69271, 112171, 64969, 77070, 113775, 77255, 116300, 76735, 89641, 72559, 77236, 44215, 76387, 107951, 52931, 55657, 33120, 95132, 97481, 58254, 45417, 61768, 63152, 73576, 114567, 64752, 68366]),
  (3116306, [49159, 91326, 36495, 51671, 123025, 43038, 67429, 97997, 63897, 78884, 87362, 57233, 59856, 112946, 95075, 100842, 94145, 78598, 83604, 76571, 84438, 95236, 32577, 65227, 88897, 83731, 85894, 80987, 101452, 82220, 80937, 58265, 44324, 85586, 78138, 97368, 76734, 71688, 81203, 92251]),
  (3115210, [80016, 84159, 100659, 35112, 57941, 80773, 108833, 63296, 101109, 92146, 100980, 85714, 59181, 71768, 82775, 79515, 46842, 78249, 58484, 87734, 51071, 79661, 80694, 94237, 68162, 66145, 70452, 75260, 109672, 97456, 67478, 81556, 87103, 34914, 120301, 89904, 89450, 31007, 94821, 70580]),
  (2942186, [66350, 70927, 100751, 45273, 86719, 44197, 76114, 59650, 80969, 75339, 99403, 80748, 74626, 129427, 73364, 68201, 42304, 87006, 80262, 62472, 91346, 45506, 119544, 65431, 68671, 72438, 79582, 104293, 29341, 94634, 75618, 54041, 87961, 88657, 25955, 36609, 75128, 77363, 78627, 67339]),
  (2887213, [79296, 63826, 68493, 90382, 75298, 81026, 57212, 24477, 71588, 81286, 54981, 65875, 40467, 98833, 66223, 104241, 68573, 26051, 69201, 82986, 53880, 56847, 75412, 89968, 76206, 56573, 84338, 32304, 55178, 75942, 82189, 58287, 102084, 105916, 89619, 119992, 92910, 108397, 46148, 54708]),
  (2891040, [110755, 78277, 62612, 62852, 72767, 60868, 94072, 116102, 56039, 47432, 65721, 109413, 47639, 47317, 62818, 24250, 96150, 64911, 99671, 61483, 79347, 80596, 50478, 112664, 62918, 79624, 75106, 40838, 56069, 86629, 46764, 63887, 90674, 111834, 63747, 66085, 83301, 57898, 86185, 55247])
]
private def row8 : MatrixRow := [
  (2846497, [69460, 69942, 65515, 81502, 55940, 98092, 78679, 58352, 75988, 68143, 72106, 87586, 60521, 81722, 64800, 68222, 83022, 81581, 74998, 57586, 71882, 66313, 62949, 77939, 86551, 64801, 66887, 79895, 74689, 70694, 70219, 50719, 59358, 57135, 76333, 65071, 62652, 76638, 70909, 81106]),
  (3012935, [63704, 99102, 66367, 115578, 58131, 90278, 75251, 57972, 88601, 79540, 82597, 38826, 103901, 45876, 85058, 59715, 86235, 76948, 94123, 66499, 86799, 16899, 54226, 39296, 50457, 105990, 91946, 58658, 69007, 109480, 73012, 80642, 84184, 81822, 76259, 81287, 79510, 64307, 98373, 76479]),
  (2956287, [123232, 22862, 92887, 71706, 34383, 47371, 33098, 81250, 73872, 88521, 59777, 78241, 105387, 74557, 81063, 112515, 106172, 62631, 68676, 83485, 71548, 80139, 85526, 68099, 71106, 91163, 70249, 76405, 82991, 81945, 81504, 69718, 47459, 83898, 76300, 53949, 48148, 61377, 65125, 87952]),
  (2966094, [122123, 5742, 71476, 82944, 39614, 35969, 36101, 74479, 86590, 72140, 77670, 91845, 106460, 75103, 72929, 106959, 91339, 58240, 61335, 97760, 89328, 86296, 75845, 70465, 81876, 97995, 70797, 68146, 77557, 91368, 74539, 70945, 65176, 64585, 74343, 49330, 63693, 68062, 71608, 87322]),
  (3157564, [70756, 89892, 87095, 41637, 51348, 80522, 94851, 77668, 89883, 94325, 85677, 93129, 71605, 72412, 86574, 80277, 41721, 77728, 68268, 85773, 27882, 74873, 105983, 85417, 67285, 66256, 91158, 78179, 115409, 83350, 77439, 74671, 94811, 53553, 142218, 80799, 96084, 36489, 93991, 70576]),
  (2871127, [76094, 70790, 65686, 91771, 72680, 83567, 117350, 116392, 50316, 80347, 35103, 61316, 90232, 70952, 69479, 112189, 46715, 69398, 70350, 24427, 71392, 96812, 90231, 33541, 102751, 78469, 28032, 46828, 76195, 64283, 64188, 87389, 93954, 43598, 47377, 81304, 78810, 82543, 78360, 49916]),
  (2583588, [72647, 40754, 79517, 56231, 105435, 77143, 68684, 72258, 72751, 44504, 84853, 33911, 39783, 22494, 83196, 56611, 68693, 27665, 47013, 46669, 77004, 70489, 65872, 46007, 79139, 71518, 94094, 110601, 59721, 33079, 88811, 65455, 57729, 71844, 91759, 39662, 79147, 50648, 74570, 55627])
]
private def row9 : MatrixRow := [
  (2830259, [60642, 71696, 69623, 80346, 61710, 93698, 76179, 58244, 65985, 64369, 62815, 85822, 72277, 82516, 63168, 68204, 80213, 80863, 77519, 52853, 65240, 74509, 64725, 84874, 81756, 69939, 77940, 72835, 70575, 70117, 82828, 45640, 58465, 63634, 71782, 62149, 61133, 66966, 77393, 79017]),
  (2964984, [65054, 94599, 58113, 108097, 62511, 91366, 63560, 55412, 107927, 77219, 90618, 45864, 103011, 42395, 106335, 76287, 76202, 87632, 92925, 56594, 88880, 16223, 50040, 49081, 63042, 100827, 79714, 51134, 64518, 96486, 57571, 76244, 84569, 90929, 64451, 75881, 73619, 51563, 96210, 72281]),
  (2950407, [123479, 19841, 74748, 78305, 25587, 41255, 36556, 75002, 68899, 79529, 68099, 94017, 99876, 74249, 72803, 109993, 105748, 56854, 67676, 84914, 81063, 88785, 77341, 48412, 68888, 86115, 79394, 81873, 62905, 91833, 89548, 76047, 63894, 64838, 85612, 65441, 63178, 61510, 61591, 94709]),
  (3154341, [49282, 102044, 31106, 60660, 121686, 28358, 77930, 101350, 92160, 69149, 50588, 55379, 72086, 104564, 92231, 89017, 91921, 71998, 80035, 76845, 91839, 98464, 40984, 63067, 104607, 78361, 84646, 101780, 96741, 90529, 91794, 56788, 54676, 74241, 86464, 97009, 83077, 79416, 70948, 90521]),
  (3044849, [64275, 77033, 94721, 46893, 59522, 81650, 74164, 85707, 92402, 82136, 92415, 84955, 52193, 82589, 75989, 85981, 31928, 93726, 56096, 81414, 26198, 76652, 95441, 83418, 65791, 85549, 83224, 69808, 104223, 89246, 53593, 72928, 92150, 42298, 128418, 72152, 105897, 24958, 102976, 74140]),
  (2762659, [89054, 90882, 71527, 85101, 72331, 63810, 110582, 97171, 46659, 81542, 57665, 57594, 99116, 61510, 76037, 92771, 43799, 62074, 65253, 43089, 64084, 86435, 88464, 40258, 112583, 84857, 11947, 36985, 66171, 54581, 64889, 63398, 84214, 29693, 58485, 75151, 67702, 85690, 74072, 45433])
]
private def row10 : MatrixRow := [
  (2826175, [69838, 69086, 66663, 76103, 56787, 98575, 71050, 52663, 67990, 58156, 67814, 90119, 59441, 85810, 66887, 67802, 75963, 76702, 70416, 61958, 73343, 69492, 59044, 72398, 89944, 64571, 70436, 70005, 78242, 78189, 77247, 55327, 63199, 60797, 70797, 60131, 71317, 73591, 74370, 83912]),
  (2995159, [67669, 103702, 51588, 114944, 52310, 94861, 84912, 51655, 83734, 93291, 94652, 39557, 97097, 49543, 92526, 60160, 94333, 85639, 74611, 63116, 81557, 20524, 48025, 54018, 53065, 107335, 82185, 73377, 50757, 105663, 57966, 87407, 84842, 88920, 84296, 70604, 65219, 64624, 91853, 73022]),
  (3051224, [82838, 90876, 106836, 97357, 100348, 84272, 50293, 78091, 70282, 83839, 43041, 97756, 59905, 54506, 87671, 77666, 61370, 119514, 76994, 112624, 77627, 81555, 61023, 73243, 61626, 77425, 107293, 68266, 37188, 49049, 91565, 103318, 45773, 27332, 65279, 69824, 91088, 90562, 75162, 60947]),
  (2991952, [50412, 99013, 29660, 58364, 111189, 12750, 69848, 81780, 76404, 67051, 74942, 59454, 53461, 97936, 99373, 77343, 95550, 70239, 86351, 88557, 68194, 98648, 48165, 52730, 99746, 101289, 64163, 89601, 83244, 95362, 61706, 49693, 36258, 62128, 93184, 92201, 78289, 96583, 71072, 90019]),
  (3102425, [64826, 92497, 86891, 40083, 50718, 72731, 82487, 83336, 92814, 85146, 99721, 94317, 64445, 70162, 90947, 81722, 45552, 75852, 63967, 79393, 29854, 62700, 98107, 91525, 72746, 77272, 83654, 68553, 124630, 75036, 74791, 78382, 113113, 47494, 136515, 62760, 98374, 45035, 73294, 70983])
]
private def row11 : MatrixRow := [
  (2852488, [62847, 71401, 80722, 80552, 55920, 93859, 77772, 68817, 79639, 58117, 56543, 79009, 66046, 84896, 65722, 72895, 77400, 74796, 76629, 53403, 63128, 66149, 59947, 86711, 79714, 72005, 72784, 77345, 82222, 75554, 82791, 57775, 59209, 63068, 67746, 54920, 66384, 79323, 68277, 80451]),
  (2605220, [65247, 39044, 71556, 50699, 98121, 69356, 69253, 68386, 71789, 49664, 99912, 38341, 33589, 0, 84078, 63798, 85848, 34421, 69109, 55404, 65996, 59269, 88878, 54811, 90186, 68156, 82540, 95565, 65837, 39685, 76575, 58573, 55872, 57759, 92291, 44282, 79707, 88355, 71682, 51586]),
  (3068517, [92397, 108581, 89891, 90193, 96522, 78970, 52083, 66265, 69724, 98056, 47840, 108678, 66693, 62114, 92466, 61019, 70043, 105099, 64872, 97302, 73046, 83530, 65792, 85067, 73727, 82557, 119337, 69109, 47137, 28385, 71061, 116645, 44702, 36471, 70895, 68996, 73528, 109182, 72969, 57573]),
  (3108601, [37796, 103017, 19644, 48950, 102113, 37120, 77050, 98134, 91728, 63095, 57989, 61162, 64273, 101620, 105769, 91966, 98232, 94805, 78965, 91365, 82816, 98156, 51335, 53956, 111732, 87790, 73776, 95343, 94036, 71274, 87532, 54867, 56703, 93851, 86258, 94166, 67356, 64822, 64623, 93416])
]
private def row12 : MatrixRow := [
  (2781081, [59001, 76109, 81043, 78900, 54975, 83652, 70739, 66099, 77586, 66799, 71197, 81528, 61406, 86951, 61412, 59101, 78399, 71789, 46676, 57005, 78278, 76459, 57630, 64129, 80682, 60272, 82286, 61678, 82163, 66634, 78504, 59824, 66355, 63661, 68191, 62343, 66814, 66068, 69525, 79218]),
  (2806344, [67090, 84795, 53888, 122877, 60534, 57437, 62273, 55204, 85971, 89849, 92574, 37841, 88817, 41212, 95111, 53082, 54360, 98780, 93980, 56813, 66341, 26277, 47712, 58562, 71759, 71443, 65732, 41406, 62944, 102703, 92629, 86798, 64795, 83158, 68527, 84422, 33419, 39526, 120244, 65459]),
  (3005296, [125271, 11735, 71527, 53819, 74094, 70723, 30006, 73282, 101531, 97527, 73368, 90365, 98708, 69515, 58649, 95183, 92096, 59862, 61651, 79815, 68581, 91935, 65317, 67878, 89896, 100727, 65881, 63230, 84379, 95435, 79245, 94762, 73661, 79640, 62936, 50468, 29850, 79774, 68381, 104593])
]
private def row13 : MatrixRow := [
  (2775378, [58499, 66694, 70123, 61629, 76630, 86061, 63292, 57346, 76615, 55143, 56754, 87648, 70145, 75680, 69520, 63786, 63150, 69973, 75535, 60263, 73541, 76148, 65701, 77582, 66698, 83089, 67035, 61600, 81074, 76895, 83534, 61234, 75794, 61871, 68539, 51801, 50095, 77058, 68398, 83205]),
  (2908184, [61364, 94521, 60479, 105346, 41831, 94483, 76993, 53707, 72468, 97469, 86637, 24616, 88119, 52066, 91377, 58080, 70291, 96365, 93787, 80501, 90874, 30132, 25194, 53307, 54124, 90330, 56184, 64579, 61139, 107792, 67378, 100734, 83785, 94104, 104330, 41696, 60833, 72290, 83632, 65247])
]
private def row14 : MatrixRow := [
  (2795820, [53253, 72545, 75205, 65272, 61288, 84693, 70476, 64517, 70006, 68778, 66884, 84627, 71237, 79975, 48759, 64767, 77623, 73305, 82279, 63597, 91925, 72475, 62509, 72925, 77617, 59631, 80305, 66188, 82666, 73360, 80819, 65925, 64055, 47668, 72655, 71323, 54674, 64946, 69558, 65510])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private theorem packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 72477 (40 * (72477 * 72477))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 72477 (40 * (72477 * 72477)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private theorem packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 72477 (40 * (72477 * 72477))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 72477 (40 * (72477 * 72477)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private theorem packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 72477 (40 * (72477 * 72477))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 72477 (40 * (72477 * 72477)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x003bdfd : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x003bdfd : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V7 V8 V9 V10 V11 : ℝ)
    (hX : ∀ k, 0 ≤ X k) (hV : V = V7 + V8 + V9 + V10 + V11)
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
  have b2 : getDNat bK 2 = 20000 := by decide
  have c2 : getDNat wK 2 = 40000 := by decide
  have b3 : getDNat bK 3 = 20000 := by decide
  have c3 : getDNat wK 3 = 40000 := by decide
  have b4 : getDNat bK 4 = 20000 := by decide
  have c4 : getDNat wK 4 = 40000 := by decide
  have b5 : getDNat bK 5 = 20000 := by decide
  have c5 : getDNat wK 5 = 40000 := by decide
  have b6 : getDNat bK 6 = 20000 := by decide
  have c6 : getDNat wK 6 = 40000 := by decide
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
  linarith [hX 0, hX 1, hX 2, hX 3, hX 4, hX 5, hX 6]

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x003bdfd : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x003bdfd : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x003bdfd : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x003bdfd : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 72477 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with (((he | he) | he) | he) | he
    · exact shiftHits_mem points E7 I7 10 w7 index7 e he
    · exact shiftHits_mem points E8 I8 11 w8 index8 e he
    · exact shiftHits_mem points E9 I9 12 w9 index9 e he
    · exact shiftHits_mem points E10 I10 13 w10 index10 e he
    · exact shiftHits_mem points E11 I11 14 w11 index11 e he
  have s7 := shiftHits_le points E7 I7 10 A7 B7 w7 _ hvalid (by decide) index7 lengths7 dominant7 ψ hsupport
  have s8 := shiftHits_le points E8 I8 11 A8 B8 w8 _ hvalid (by decide) index8 lengths8 dominant8 ψ hsupport
  have s9 := shiftHits_le points E9 I9 12 A9 B9 w9 _ hvalid (by decide) index9 lengths9 dominant9 ψ hsupport
  have s10 := shiftHits_le points E10 I10 13 A10 B10 w10 _ hvalid (by decide) index10 lengths10 dominant10 ψ hsupport
  have s11 := shiftHits_le points E11 I11 14 A11 B11 w11 _ hvalid (by decide) index11 lengths11 dominant11 ψ hsupport
  refine combine (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask03BDFD

namespace Mask03BDFE

private def points : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 40000, 40000, 40000, 40000, 40000, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 20000, 20000, 20000, 20000, 20000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 10. -/
private def E7 : List Nat := [1, 2, 3, 5, 6, 7, 16, 17]
private def I7 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (4, 12), (5, 13), (6, 14), (13, 0), (14, 1)]
private def A7 : List (List Int) := [
  [], [], [-602, -532], [],
  [-415, -4579, -23509], [11542, -26999, -2983, -2423], [], [278, -10],
  [], [-499, 545], [], [-1116, -3225, -18619],
  [9090, -21665, -2756, -2061], [6378, -18566, -1782], [2790, 915], [-3185, -3185],
  [], [], [], [9643, -22708, -2765, -2059],
  [4572, -13327, -1366], [], [-144, -327], [],
  [], [], [], [],
  [], [803, 1715], [], [1701, -2651],
  [], [], [], [],
  [-1243, -2768], [], [213, -512], [-2961, 4424],
  [], [], [], [],
  [], [], [-3545, 4555], [],
  [], [], [], [],
  [], [], [-548, -2063, -11533], [8796, -20314, -2048, -1744],
  [], [], [], [],
  [], [], [], [3530, -10248, -1028]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [], [-2187, 295, 4338, 23441], [13267, 15036],
  [-9966, 5363, -9205, -9918, 25067], [], [], [],
  [], [], [4816, 6175, -20584, 2497], [-1945, 33, 4117, 23652],
  [-11702, -17755], [-7293, 9799, -9759, 7196, 26182], [], [],
  [], [], [-8000, 18252], [4554, 4627, -24935, 2561],
  [6751, -13610, -11339], [12834, -2787], [], [],
  [], [], [], [],
  [-391, 392], [7237, -13686, -11758], [12880, -2823], [-7201, 5060, -8155, 1260, 24620],
  [], [], [], [],
  [], [1224, -658], [8002, -15948, -13364], [-11448, -17224],
  [-9456, 10039, -10394, -3653, 24642], [], [], [],
  [], [], [], [3869, 3077, -25914, 2788],
  [-2078, -70, 3571, 21295], [11796, 13394], [], [],
  [], [], [], [-5875, 17122],
  [4314, 4120, -24116, 2282], [-2227, 22, 4123, 23850], [-10275, 8598, -11217, -2594, 29729], []]
private def w7 : List Nat := [45000, 73023, 97358, 102030, 91293, 76150, 91341, 99890, 0, 44972, 70913, 93459, 72908, 100474, 95004, 89977, 0, 0, 45000, 88970, 101287, 95151, 100136, 86476, 0, 0, 0, 45000, 82415, 98434, 84812, 103118, 0, 0, 0, 0, 44539, 74059, 96455, 87464, 0, 0, 0, 0, 0, 45000, 102406, 90460, 0, 0, 0, 0, 0, 0, 38121, 35338, 0, 0, 0, 0, 0, 0, 0, 39071]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 5 = true := by decide
private theorem fast7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.fastRow E7 (SevenPointCertificate.resZ E7 A7 B7 w7)) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7 fast7

/-! Shift 11. -/
private def E8 : List Nat := [1, 2, 4, 5, 6, 15, 16, 17]
private def I8 : List (Nat × Nat) := [(0, 10), (1, 11), (3, 8), (4, 13), (5, 14), (12, 0), (13, 1), (14, 2)]
private def A8 : List (List Int) := [
  [], [2969, 1329], [], [-5989, -13565],
  [14449, -81, -4892, -17243], [-1169, 3592], [-2549, 5368], [650, 1337],
  [], [], [], [10014, -149, -4166, -13288],
  [8295, 1233], [-535, 1017], [3011, 3208], [152, 634],
  [], [], [1297, 517], [-9043, 2527],
  [-9616, 10502], [-58, -329], [], [-1065, 3094],
  [], [], [], [],
  [], [], [1698, -96], [-5174, 240],
  [], [], [], [],
  [], [3595, -197], [-5176, 417], [],
  [], [], [], [],
  [], [-1865, 1995], [-7026, -15672], [6167, -113, -2961, -8586],
  [], [], [], [],
  [], [], [2948, 40, -1148, -3892], [9213, 1458],
  [], [], [], [],
  [], [], [], [-982, 194]]
private def B8 : List (List Int) := [
  [], [], [16057, -23039, 2177], [],
  [], [-18494, -6303, 18327, -1259], [2783, -23514, -4596, 6195], [-13756, -16722, 12347],
  [-2246, 6381, -4652, 30734], [], [], [],
  [], [3527, -20918, 12646], [-18564, -6359, 19041, -1053], [1578, -27811, -122, 9324],
  [], [15349, -23746, 878], [], [],
  [], [-16418, -18953, 14596], [], [3636, -24718, 15952],
  [-12529, 3025], [], [], [],
  [], [], [], [],
  [], [-13296, 2287], [], [-2978, 7785, -4454, 31079],
  [], [], [], [],
  [], [], [], [2813, -24512, -3798, 7110],
  [-14993, -16923, 13307], [], [], [],
  [], [], [], [-17712, -5984, 18177, -986],
  [2030, -26347, -1875, 8220], [-1889, 5500, -3927, 26090], [], [],
  [], [], [], [3685, -22491, 13873],
  [-17727, -5884, 17934, -972], [16946, -25565, 1633], [-2655, 6868, -3802, 26343], []]
private def w8 : List Nat := [45000, 68871, 80331, 100698, 93495, 83325, 87225, 88823, 0, 45000, 79988, 105286, 107381, 89436, 81595, 76833, 0, 0, 44902, 115591, 109861, 77903, 120000, 75531, 0, 0, 0, 45000, 67239, 86313, 85810, 83062, 0, 0, 0, 0, 45000, 84939, 80181, 86427, 0, 0, 0, 0, 0, 44626, 68753, 66802, 0, 0, 0, 0, 0, 0, 43739, 77516, 0, 0, 0, 0, 0, 0, 0, 44949]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 4 = true := by decide
private theorem fast8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.fastRow E8 (SevenPointCertificate.resZ E8 A8 B8 w8)) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8 fast8

/-! Shift 12. -/
private def E9 : List Nat := [1, 3, 4, 5, 8, 15, 16, 17]
private def I9 : List (Nat × Nat) := [(0, 11), (2, 8), (3, 9), (4, 14), (7, 12), (12, 1), (13, 2), (14, 3)]
private def A9 : List (List Int) := [
  [-18, -946], [], [], [-9303, -20076, 12820],
  [15229, -15896, 3571], [436, -416], [], [-846, 1093],
  [], [], [-49, 1361], [-16969, -2425],
  [-9587, -21014, 13528], [-1150, 1646], [409, -708], [365, -96],
  [], [], [], [13960, -14593, 3316],
  [6643, -9224, -3251], [-1426, 2622], [1078, -202], [256, -287],
  [], [], [], [],
  [], [-121, 190], [], [],
  [], [], [], [],
  [], [], [], [-1441, 3160],
  [], [], [], [],
  [], [], [-6242, -13250, 8452], [5238, -7854, -2933],
  [], [], [], [],
  [], [], [3283, -4480, -1504], [-14303, -2065],
  [], [], [], [],
  [], [], [], [6410, -6919, 1418]]
private def B9 : List (List Int) := [
  [], [], [21477, -3469, 18019, 12441], [],
  [], [-23346, 14820, -3462], [21136, -7966], [-215, -19656, 4630],
  [18561, -3769, 13660, 11528], [], [], [],
  [], [10957, 6385, -16847], [-6976, -24765, 8331, -8271], [-23452, 14948, -3135],
  [], [18040, -24566, -14497], [], [],
  [], [-326, -30269, 7412], [16508, 8061, -23467], [-6322, -22673, 7527, -7578],
  [3627, -8067], [-5146, -2928], [], [],
  [23975, -4278, 19423, 14244], [], [], [],
  [-3504, -2324], [], [3993, -8944], [],
  [], [], [], [],
  [], [], [], [19999, -7190],
  [-5197, -19733, 6283, -6505], [], [], [],
  [], [], [], [-20728, 13080, -2837],
  [14290, 6006, -19076], [15166, -21261, -12336], [], [],
  [], [], [], [-5651, -20545, 6877, -6804],
  [-351, -28263, 6850], [22061, -3545, 17869, 13046], [13937, -18571, -11104], []]
private def w9 : List Nat := [44954, 86089, 72362, 83389, 94247, 81147, 94490, 99511, 0, 45000, 62951, 103554, 84173, 97565, 79976, 80828, 0, 0, 45000, 99056, 108213, 70990, 75529, 86585, 0, 0, 0, 45000, 61337, 97414, 89560, 92619, 0, 0, 0, 0, 45000, 95090, 89791, 77104, 0, 0, 0, 0, 0, 45000, 63990, 65674, 0, 0, 0, 0, 0, 0, 43343, 76435, 0, 0, 0, 0, 0, 0, 0, 40450]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 4 = true := by decide
private theorem fast9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.fastRow E9 (SevenPointCertificate.resZ E9 A9 B9 w9)) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9 fast9

/-! Shift 13. -/
private def E10 : List Nat := [2, 3, 4, 7, 8, 15, 16]
private def I10 : List (Nat × Nat) := [(1, 8), (2, 9), (3, 10), (6, 12), (7, 13), (12, 2), (13, 3)]
private def A10 : List (List Int) := [
  [], [], [5296, 2145], [],
  [6650, -10367, 15543], [], [11877, 29806], [],
  [-2217, -345], [], [8474, -12524, 19340], [3369, 18267, -14458],
  [2031, 5199], [2371, 1251], [], [],
  [], [3405, 19391, -14965], [5997, 10125], [2275, 1087],
  [], [], [], [],
  [], [], [], [-1585, 2048],
  [], [], [], [],
  [], [-1474, 3725], [], [],
  [], [], [], [],
  [4103, -4951, 8853], [3647, 20618, -15842], [], [],
  [], [], [], [],
  [2464, 4335]]
private def B10 : List (List Int) := [
  [], [], [], [],
  [], [-1898, 20696, -21643], [], [-7290, -1706, -26306, 4448],
  [], [], [], [],
  [2340, -15780, -11313, 13559], [-1239, 13317, -13702], [], [-8045, -5773, -27440, 4983],
  [], [], [], [13287, 12831],
  [2709, -17323, -15175, 17146], [-192, 16054], [-6666, 507], [],
  [], [], [], [],
  [], [-189, 12423], [-6451, 308], [-8881, -3986, -31114, 5337],
  [], [], [], [],
  [], [], [2272, -13662, -11475, 13371], [-1000, 13440, -14034],
  [], [], [], [],
  [], [11896, 11412], [2470, -15399, -13466, 15370], [-8152, -5290, -28684, 5257],
  []]
private def w10 : List Nat := [45000, 81607, 118366, 107111, 100334, 74982, 68526, 0, 44747, 76208, 87628, 84576, 90126, 101308, 0, 0, 45000, 89420, 110990, 102622, 78415, 0, 0, 0, 45000, 65433, 94886, 106076, 0, 0, 0, 0, 45000, 100267, 86959, 0, 0, 0, 0, 0, 39013, 38288, 0, 0, 0, 0, 0, 0, 43756]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 4 = true := by decide
private theorem fast10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.fastRow E10 (SevenPointCertificate.resZ E10 A10 B10 w10)) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10 fast10

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 3, 4, 6, 7, 8, 15, 17]
private def I11 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (3, 11), (5, 12), (6, 13), (7, 14), (12, 3), (14, 0)]
private def A11 : List (List Int) := [
  [-1705, 1543], [707, 303], [416, -2431], [768, 1635],
  [4628, 6353, -26027], [2205, -16173], [11115, 17762, 11776, -8095], [667, 1128],
  [-6462, 3684], [], [-155, -193], [77, -917],
  [1282, -4734], [2656, -16848], [11702, 18011, 12021, -7927], [16165, 4513, -6527, -7114],
  [], [-6829, -8132], [], [],
  [614, -1536], [-485, 194], [8909, 14263, 9144, -6012], [24218, 6982, -9202, -10041],
  [-15711, 12042], [-3336, 1877], [], [],
  [], [], [759, -509], [21616, 7397, -7026, -8769],
  [-14340, 10891], [3498, 4914, -19697], [-3133, -3605], [810, 1539],
  [], [], [], [],
  [], [], [341, 29], [],
  [417, 2675], [], [], [],
  [], [], [-38, -390], [],
  [], [], [], [],
  [], [], [], [],
  [], [984, 2984], [], [],
  [], [], [], [],
  [], [], [10764, 3247, -3930, -4408], [3492, 4843, -19711],
  [], [], [], [],
  [], [], [], [],
  [5169, 8159, 5224, -3340]]
private def B11 : List (List Int) := [
  [], [], [], [8057, -785, -25860, 12479, -11127],
  [], [], [], [13560, 20991, 5459],
  [15423, 5242, 782, -16922], [-9998, 6906, 2589, -30273, -2529], [], [],
  [], [], [], [],
  [9314, -21456, -733], [-21087, -11362], [6601, -1078, -20678, 8639, -9193], [-5315, 8486, 6964, -22199, 870],
  [], [], [], [],
  [], [-21762, 2823], [15953, 22335, 5171], [],
  [6644, -1253, -20663, 8447, -9468], [-8558, 11833, 10218, -25805, 2354], [], [],
  [], [], [13781, 4050, 478, -16386], [10697, -27515, 218],
  [2677, 16966, 5212], [16330, -8556, -6722], [2753, -1549], [834, -3315],
  [], [], [], [],
  [], [-382, -5751], [2659, 17258, 5373], [15045, -8003, -6066],
  [1619, -738], [-6575, 5067, 571, -29164, -3426], [], [],
  [], [], [713, 660], [-684, -5087],
  [1432, 14420, 3919], [12132, -6402, -4819], [8210, -1440, -26613, 11961, -12293], [-10267, 13395, 12793, -23016, 4053],
  [], [], [], [],
  [], [], [], [14310, 6214, 800, -15520],
  [-19714, 2555], [8164, -22314, 644], [], [],
  [], [], [], [],
  [10333, 17005, 4852], [-18533, -9900], [13158, 3312, 192, -17056], [8906, -1375, -28007, 12070, -12452],
  []]
private def w11 : List Nat := [44734, 66109, 88122, 69145, 66930, 105016, 87789, 87198, 89617, 0, 44996, 87840, 87113, 86200, 69876, 99937, 92617, 85673, 0, 0, 44862, 70530, 99371, 62600, 89140, 95189, 80995, 0, 0, 0, 44958, 87001, 103628, 88211, 95106, 76270, 0, 0, 0, 0, 45000, 73424, 66397, 95754, 98658, 0, 0, 0, 0, 0, 44991, 70266, 100241, 97925, 0, 0, 0, 0, 0, 0, 45000, 91256, 96247, 0, 0, 0, 0, 0, 0, 0, 36934, 40472, 0, 0, 0, 0, 0, 0, 0, 0, 38412]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 5 = true := by decide
private theorem fast11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.fastRow E11 (SevenPointCertificate.resZ E11 A11 B11 w11)) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11 fast11

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2563835, [56550, 69535, 58548, 74103, 76676, 85721, 63062, 58279, 52689, 64506, 51735, 56323, 58318, 53878, 71473, 62563, 55637, 72070, 72776, 62975, 69861, 82628, 54755, 65202, 61909, 62931, 47829, 61717, 44304, 60028, 70179, 68680, 84403, 60266, 60781, 63155, 46016, 68574, 74268, 78932]),
  (2416922, [68738, 57773, 34269, 45604, 133194, 42954, 78972, 74403, 54522, 56429, 35094, 38866, 20056, 64014, 55312, 81842, 58365, 66787, 55789, 34917, 19075, 32674, 76900, 73864, 64095, 55453, 69058, 64409, 53018, 97867, 79637, 92715, 57769, 67448, 89689, 76126, 65210, 68158, 30231, 25626]),
  (2796379, [100159, 61149, 81887, 76693, 70988, 74140, 71105, 64546, 83920, 70909, 57646, 37181, 89476, 30084, 88149, 95647, 55444, 40559, 59677, 75670, 56708, 82743, 57666, 120962, 60952, 77949, 85832, 67487, 102869, 78431, 98377, 76303, 56370, 60330, 24029, 13831, 94197, 44921, 79293, 72100]),
  (2710309, [73251, 75433, 77386, 86017, 57987, 80966, 59468, 69623, 94596, 83254, 75730, 38677, 57094, 17957, 89596, 88341, 36821, 62744, 53672, 89660, 45476, 65578, 38742, 106454, 85988, 68752, 80425, 52983, 115412, 74970, 96911, 57736, 57366, 67083, 33504, 52649, 83708, 22364, 73599, 62336]),
  (2741107, [58675, 70168, 64435, 83003, 92329, 84382, 71279, 31648, 76335, 66402, 103895, 63533, 61923, 65050, 69654, 38333, 119859, 92833, 52865, 51643, 85782, 68582, 53602, 62957, 94202, 84542, 71009, 34397, 62377, 59094, 56823, 35875, 84757, 84691, 74114, 53298, 98456, 95555, 38394, 24356]),
  (2661365, [93757, 59418, 43073, 101888, 66505, 58763, 49571, 98588, 37449, 93759, 49378, 65792, 56835, 123630, 63368, 61111, 75991, 35148, 31186, 57277, 86794, 79341, 88885, 63938, 95137, 71553, 29384, 99907, 63771, 63766, 67671, 25662, 44013, 74597, 44851, 80668, 69448, 56487, 42002, 91003]),
  (2262714, [51424, 39931, 90227, 48646, 42462, 55713, 79931, 71257, 38399, 52393, 65710, 74632, 68378, 66132, 48508, 83457, 73094, 59266, 36153, 91483, 102255, 38164, 15203, 40674, 36663, 36381, 30210, 45981, 66396, 88704, 68113, 71240, 53156, 36872, 22511, 68537, 49772, 77673, 54671, 22342]),
  (2633050, [79010, 60878, 78857, 39856, 15776, 67362, 25347, 81918, 78984, 87817, 34197, 61473, 70221, 94444, 35525, 79455, 75613, 99034, 69560, 73980, 65300, 55628, 74916, 58232, 86660, 56410, 67758, 44861, 82097, 58718, 66014, 74745, 114059, 41925, 115995, 30178, 54810, 48297, 46480, 80660]),
  (2472614, [78866, 66245, 54106, 39953, 63550, 34198, 51267, 63144, 109231, 55715, 71878, 85783, 28089, 70193, 93338, 52870, 82595, 61852, 79399, 52180, 95898, 40526, 47615, 51937, 50063, 39731, 54506, 58959, 40801, 56455, 40836, 72192, 42731, 102436, 55300, 42999, 63713, 20923, 115802, 84739]),
  (2564665, [14079, 31580, 70555, 83055, 50007, 66040, 79236, 105316, 79802, 68564, 102090, 41124, 86174, 75611, 53860, 72749, 55841, 77611, 91502, 67416, 44726, 58923, 54819, 73590, 72571, 36858, 102500, 97283, 12666, 33370, 47800, 81662, 40765, 53692, 54055, 65255, 74343, 68727, 38145, 80703]),
  (2746428, [73573, 46165, 86442, 86594, 53868, 62877, 61825, 55474, 80659, 40482, 44323, 134628, 59819, 25177, 74585, 52570, 67224, 55515, 65142, 60260, 48939, 61385, 61765, 71239, 87288, 78694, 56534, 113787, 71373, 69790, 35700, 85713, 69687, 26409, 88413, 107732, 87284, 86616, 84613, 66265]),
  (2363179, [59151, 65542, 86140, 36154, 87628, 60487, 48525, 71948, 65193, 40713, 41645, 43237, 77050, 49101, 56374, 12968, 42807, 50282, 61909, 87947, 46823, 60779, 76749, 33621, 38447, 88242, 87355, 48477, 74122, 18499, 86966, 2985, 40810, 61685, 80127, 76047, 72795, 68712, 90711, 64426]),
  (2706516, [67735, 53814, 80676, 88052, 44382, 64830, 66550, 54547, 76053, 50295, 42525, 113013, 50975, 32213, 70650, 41049, 42892, 86477, 67731, 63848, 46114, 57219, 62068, 74416, 83428, 81330, 33728, 103287, 104252, 62726, 30013, 98113, 39454, 58503, 79159, 81816, 87117, 114179, 67846, 83441]),
  (2526445, [30463, 32101, 73633, 85687, 49556, 72341, 90332, 71562, 84362, 61391, 111440, 46669, 88929, 88755, 54278, 64920, 45613, 46718, 70562, 50780, 51833, 65639, 40921, 71855, 58069, 51534, 122396, 98096, 18041, 45911, 54431, 76947, 44512, 45006, 77011, 56976, 40939, 72085, 35332, 78819]),
  (2569708, [63515, 65706, 34453, 59382, 73070, 24272, 58927, 58369, 120971, 54582, 79363, 95358, 31636, 88760, 84978, 63214, 74392, 79617, 88167, 51713, 77058, 60701, 54668, 32939, 41745, 54415, 57568, 64608, 64631, 66255, 58493, 67109, 56017, 98844, 56863, 30850, 58002, 26112, 109724, 82661])
]
private def row1 : MatrixRow := [
  (2589602, [59805, 67223, 78851, 77699, 71431, 62388, 65844, 63659, 54579, 63082, 62209, 64561, 78467, 44311, 63740, 56048, 53373, 71207, 75171, 55688, 84983, 73241, 50968, 70615, 53853, 51082, 51966, 73830, 57685, 83390, 72922, 59943, 63794, 76044, 73732, 70520, 57835, 47131, 63836, 62896]),
  (2556313, [102990, 97903, 51377, 39743, 118946, 70953, 64313, 86863, 55847, 52272, 69903, 32286, 9407, 64729, 52804, 97100, 44360, 81105, 57271, 49722, 29788, 29721, 51757, 57792, 65222, 32880, 59417, 88790, 59397, 71740, 68799, 84823, 70102, 72612, 80624, 86916, 80377, 70249, 48234, 47179]),
  (2804857, [96103, 64651, 93270, 70549, 63528, 97307, 91818, 56591, 105114, 74750, 52994, 55075, 64825, 44928, 102776, 109224, 27025, 65743, 49389, 81098, 56096, 74828, 43438, 109290, 75000, 95881, 86952, 37339, 88546, 65862, 85350, 57950, 50069, 65832, 26227, 51984, 79467, 43208, 70652, 74128]),
  (2628200, [85575, 98075, 31314, 33676, 42614, 88795, 111247, 38773, 38593, 44978, 65037, 76243, 114593, 72804, 54174, 35875, 92456, 38562, 79315, 86909, 52767, 46015, 100618, 71491, 67000, 57100, 65797, 72618, 70735, 64955, 66557, 89846, 61896, 62495, 59443, 72586, 75224, 21824, 44249, 75376]),
  (2625001, [71665, 68466, 75136, 80907, 76872, 104065, 49966, 37385, 74459, 67472, 107829, 66225, 53685, 70747, 78743, 21917, 102366, 76735, 61155, 40273, 81934, 66587, 50674, 62101, 87028, 63133, 81190, 22958, 59358, 58920, 50620, 38649, 88879, 66946, 70800, 60554, 99836, 81892, 33607, 13267]),
  (2597959, [78017, 80012, 63993, 96277, 55546, 41893, 49775, 79047, 24103, 114372, 65607, 80869, 37207, 111465, 85650, 61072, 77953, 38181, 27028, 65321, 84393, 71777, 73683, 68374, 82860, 61148, 49178, 80943, 68431, 57713, 64255, 13986, 45270, 57811, 56195, 76477, 61549, 55502, 29348, 105678]),
  (2242622, [42613, 48874, 57652, 45434, 61338, 42679, 68829, 59172, 41350, 30174, 67732, 75356, 48255, 74703, 43329, 76749, 68850, 45145, 47550, 110637, 99134, 64242, 29423, 62003, 63106, 48958, 35741, 40473, 69360, 74126, 59988, 79151, 59879, 26759, 18184, 50409, 36771, 83295, 58821, 26378]),
  (2597083, [43513, 90521, 16314, 64074, 45674, 64324, 43764, 78377, 62814, 74030, 89503, 65354, 68214, 23571, 28815, 95523, 43712, 69445, 42625, 67753, 89243, 88454, 114699, 72240, 28957, 90379, 82940, 40137, 54124, 55187, 37999, 57236, 75323, 83651, 58556, 99880, 60844, 83041, 90969, 55304]),
  (2568116, [72128, 50936, 33413, 46348, 63001, 28889, 74260, 72936, 102272, 83699, 76951, 86764, 38799, 83513, 98790, 61883, 74939, 71214, 98015, 55689, 79163, 47608, 62042, 50187, 51385, 81680, 45309, 83133, 60779, 50591, 39304, 61534, 65089, 90253, 63100, 23868, 48540, 24241, 118307, 47564]),
  (2547446, [19234, 26241, 64050, 77586, 67030, 70633, 65914, 95787, 90940, 78041, 111510, 40950, 91906, 80561, 51601, 57421, 59385, 62827, 62212, 78319, 29633, 75424, 34576, 62409, 58082, 37198, 92660, 98779, 40255, 30723, 43564, 93019, 56186, 66538, 50147, 71730, 60487, 59091, 43987, 90810]),
  (2697294, [55553, 42503, 80902, 86601, 53118, 66553, 75148, 59662, 69079, 56896, 35767, 131959, 60722, 32629, 77815, 44293, 64245, 82920, 57765, 46855, 42574, 67738, 84250, 74603, 71787, 63071, 48419, 105024, 94278, 49234, 37322, 86855, 57862, 37027, 79135, 73109, 81752, 117399, 76378, 68492]),
  (2430271, [62502, 69426, 106967, 32164, 92744, 66907, 58612, 67693, 77786, 30551, 40867, 33327, 90995, 82610, 35554, 32797, 57684, 39205, 74764, 43423, 59150, 54417, 75817, 46318, 47415, 84760, 65648, 47774, 86442, 29668, 85452, 10582, 36314, 50329, 77453, 61466, 39998, 93308, 91828, 89554]),
  (2680261, [77530, 46717, 90466, 69445, 34784, 66633, 50414, 52285, 78442, 59115, 46897, 111921, 48888, 16292, 75555, 40180, 61298, 66124, 60176, 52882, 43107, 55503, 77458, 66774, 95559, 60306, 54310, 107107, 80502, 79876, 46751, 96268, 61226, 31487, 65274, 89299, 85783, 110193, 86719, 80715]),
  (2703536, [17129, 23503, 69557, 75648, 63147, 67247, 68839, 96208, 79214, 70157, 103521, 37719, 98513, 85987, 65480, 67141, 52280, 59771, 78866, 78704, 48840, 60366, 47624, 61386, 71819, 67028, 99758, 95444, 32087, 36834, 67500, 98605, 55445, 95908, 53562, 69928, 67377, 79401, 37155, 98838])
]
private def row2 : MatrixRow := [
  (2592712, [48535, 63179, 73880, 63036, 67529, 68514, 61039, 46272, 61409, 62259, 53174, 57027, 68076, 57380, 78290, 72285, 57949, 76715, 81472, 63809, 83204, 55029, 59997, 79277, 52138, 76088, 45435, 69662, 48845, 73739, 69731, 58921, 72574, 69155, 68255, 76330, 61386, 64717, 51988, 74412]),
  (2633286, [105795, 58601, 50284, 20158, 122228, 74594, 65092, 77559, 38474, 76639, 63423, 70067, 21574, 75032, 61289, 82878, 41006, 55725, 54919, 47886, 33142, 44075, 60266, 71310, 64157, 60665, 77469, 87264, 52956, 64519, 101973, 90753, 80336, 79849, 89271, 89797, 60839, 70048, 52518, 38856]),
  (2565880, [69254, 76710, 94567, 67532, 18562, 69626, 41669, 80577, 74900, 92194, 22311, 66178, 68716, 76951, 22236, 74105, 75792, 84546, 50263, 84492, 55738, 54004, 46123, 59714, 81690, 39485, 58053, 36646, 65915, 54801, 57689, 77946, 117980, 68762, 108068, 34086, 51450, 42949, 58828, 84772]),
  (2540935, [63731, 107150, 28506, 39011, 28971, 79338, 128462, 28450, 38349, 53308, 76747, 64074, 78582, 58038, 65107, 32430, 92323, 38769, 73892, 76023, 32671, 58632, 86818, 58730, 63484, 63381, 54502, 58035, 75307, 67166, 74496, 90428, 67235, 61610, 68421, 65029, 63735, 46099, 41085, 92810]),
  (2680129, [74755, 60481, 69084, 85808, 92151, 69461, 70651, 58148, 64247, 68328, 119648, 62805, 73819, 47167, 81774, 29734, 95963, 81736, 55577, 36777, 83202, 68559, 63682, 54020, 98901, 77964, 60189, 30741, 65014, 55489, 57877, 44346, 99685, 73436, 81770, 38286, 66530, 100908, 32716, 28700]),
  (2542906, [69325, 86369, 54922, 100490, 68446, 33910, 56435, 76808, 36218, 99781, 41500, 68603, 41713, 101893, 72438, 55731, 68143, 39273, 30887, 53833, 84505, 96521, 84476, 54694, 86989, 65209, 54020, 79944, 51670, 64276, 66989, 26044, 55250, 42387, 34385, 77460, 87583, 45065, 29570, 99151]),
  (2474890, [47381, 70271, 102515, 45311, 92394, 83968, 57593, 84524, 84735, 41287, 48773, 54259, 88255, 64403, 50645, 40061, 60467, 37880, 70857, 66434, 47963, 59400, 82311, 30879, 57074, 90268, 43622, 59912, 82404, 20108, 92620, 20167, 37643, 35231, 91770, 75112, 57581, 56704, 90044, 52064]),
  (2627147, [58460, 89612, 38960, 60534, 47629, 42555, 48772, 72532, 67397, 82572, 99087, 53716, 76053, 37518, 40888, 80906, 47455, 58395, 25279, 83483, 76555, 95788, 102666, 84891, 28342, 83598, 65562, 39957, 54014, 58956, 35229, 76381, 74813, 82790, 69486, 112826, 52560, 74574, 97677, 48679]),
  (2399852, [62771, 62132, 24421, 52519, 58947, 41865, 59785, 60964, 108970, 72733, 63275, 91173, 33183, 81634, 109824, 66467, 61530, 62184, 83273, 50799, 71124, 34269, 60647, 33757, 41103, 51858, 53020, 68687, 48327, 48708, 37669, 52075, 68141, 92952, 50986, 13961, 57877, 40257, 109845, 56140]),
  (2558836, [28231, 23403, 61273, 89727, 59866, 66226, 86962, 96188, 91559, 69706, 98917, 36739, 90076, 77137, 42570, 55100, 49963, 57699, 77332, 57849, 63149, 58467, 41735, 78811, 74278, 40892, 108745, 97994, 23153, 46469, 52706, 84767, 32720, 65099, 70058, 67024, 48208, 57873, 47056, 83109]),
  (2745529, [37464, 90809, 37205, 56598, 43654, 54153, 56759, 88856, 66689, 75339, 89616, 71579, 75735, 57541, 32703, 96090, 37950, 75785, 47350, 59636, 99698, 105800, 107160, 73409, 25144, 82014, 81580, 38950, 70377, 72019, 47302, 70150, 66165, 81660, 72568, 107423, 79987, 77394, 99210, 36008]),
  (2425553, [54664, 55330, 86016, 39171, 84787, 59440, 43441, 83383, 57820, 34610, 33203, 30856, 74096, 60042, 64248, 19556, 61510, 76573, 83191, 98960, 40800, 62308, 72149, 35121, 45010, 78482, 87387, 45981, 86629, 16814, 84363, 8564, 33508, 59929, 81274, 71918, 74218, 77085, 88547, 74569]),
  (2645114, [70465, 56878, 69427, 70274, 39040, 74260, 42400, 58808, 86562, 39863, 41854, 139638, 67041, 20592, 68882, 50435, 68442, 77990, 51663, 32468, 42394, 72525, 48629, 62178, 93210, 73861, 65278, 107810, 74543, 79072, 50047, 82491, 48359, 41242, 52190, 90061, 68943, 108546, 76039, 80714])
]
private def row3 : MatrixRow := [
  (2576675, [53332, 63221, 67739, 71528, 80256, 72046, 57700, 46475, 57901, 67286, 60094, 63530, 64447, 50121, 77879, 52573, 56573, 77540, 72290, 80948, 72568, 68268, 75555, 75542, 50624, 65552, 52047, 68305, 46171, 70585, 68067, 61402, 71797, 60721, 77322, 58397, 46453, 57926, 58326, 77568]),
  (2227868, [57609, 18415, 57652, 53325, 47631, 43522, 75158, 57505, 32615, 37564, 73609, 75710, 53197, 63752, 44531, 81699, 60772, 54909, 60807, 101276, 110491, 41817, 35174, 51917, 57563, 45156, 34207, 30932, 80549, 70824, 71072, 70987, 49651, 28073, 32322, 60919, 45814, 78951, 45376, 34815]),
  (2538526, [69218, 71610, 78887, 65095, 24619, 69381, 48790, 74018, 77250, 86079, 8263, 50825, 63664, 81723, 23174, 74587, 66574, 79043, 61132, 71224, 64776, 53455, 55042, 46950, 106811, 48174, 65308, 25521, 62028, 72174, 47539, 84121, 114928, 52283, 109424, 37410, 61614, 42021, 64932, 78859]),
  (2629890, [68961, 121360, 32426, 47735, 38454, 79802, 130048, 39856, 31497, 49032, 73537, 63465, 90791, 50675, 44115, 46006, 90375, 69775, 92549, 72204, 47801, 59132, 84758, 41526, 82500, 68750, 66800, 79553, 77599, 68756, 74775, 78826, 59257, 66672, 45243, 59231, 72033, 34553, 49026, 80436]),
  (2727122, [78378, 70769, 64014, 84857, 97276, 84985, 64514, 47747, 64641, 68796, 95069, 56097, 76907, 71892, 75697, 35071, 120236, 90862, 56429, 46618, 91527, 69417, 31767, 72567, 82296, 78738, 71525, 33220, 64387, 65340, 36472, 48543, 74247, 81753, 78619, 51837, 95256, 91365, 39074, 18317]),
  (2646333, [68784, 46581, 84633, 82400, 53646, 59278, 59809, 53891, 78224, 43635, 46802, 124472, 54912, 31030, 59134, 33381, 54840, 75396, 53931, 54949, 44042, 73434, 65298, 67936, 82310, 57701, 63579, 119767, 87234, 71091, 21551, 86417, 64654, 22976, 64129, 84613, 98056, 101792, 75848, 74177]),
  (2366637, [51192, 62050, 90515, 49840, 82017, 50796, 61254, 92972, 55621, 28715, 29825, 33138, 79912, 54044, 57023, 30413, 69513, 44733, 80141, 63090, 37966, 56707, 66165, 39520, 38507, 94877, 76568, 46722, 96645, 22005, 69467, 9106, 51623, 49016, 82102, 71610, 60084, 73473, 89305, 68365]),
  (2654904, [53965, 99607, 39460, 48387, 41189, 55415, 58769, 94450, 64490, 81448, 82812, 69298, 87127, 41819, 38795, 92515, 33701, 73230, 36281, 60669, 93306, 98063, 117226, 82890, 18938, 63362, 66054, 34557, 66286, 45499, 35175, 63621, 76956, 80690, 73336, 95697, 73416, 85806, 83086, 47513]),
  (2460654, [64572, 48267, 51126, 36723, 55908, 24640, 79170, 58179, 114995, 55970, 79479, 86811, 33604, 76529, 95681, 60599, 73092, 72560, 77274, 26691, 77758, 43414, 81142, 41418, 45457, 51118, 40860, 75362, 63334, 64301, 40664, 49998, 69311, 109547, 53199, 33899, 55752, 27709, 101329, 63212]),
  (2486345, [69460, 57949, 37524, 45815, 65843, 17071, 49316, 42954, 110861, 60700, 74379, 91694, 44848, 86873, 99212, 69013, 69379, 47988, 82945, 40255, 74466, 35808, 68714, 35961, 43424, 65899, 66208, 82039, 64297, 70563, 47681, 62966, 70207, 108429, 46453, 22818, 55127, 35526, 92541, 73139]),
  (2622100, [59172, 87201, 6533, 62725, 35148, 69356, 27962, 60870, 82587, 62624, 89364, 61229, 90933, 38819, 37847, 109777, 68912, 64695, 23548, 59239, 71816, 94398, 103352, 66992, 40186, 80952, 63438, 44050, 47719, 72441, 63120, 53583, 62577, 80676, 58195, 106250, 44905, 107128, 94989, 66792]),
  (2430193, [44421, 54821, 105090, 34752, 84728, 60181, 38406, 72700, 49273, 37151, 36261, 43464, 82720, 72372, 56988, 40195, 83136, 35662, 79951, 75532, 39360, 53586, 73098, 45986, 53753, 88014, 86012, 50785, 71190, 29896, 86951, 6975, 49088, 56835, 65036, 81430, 69777, 68588, 106176, 59853])
]
private def row4 : MatrixRow := [
  (2555334, [51080, 68555, 60257, 75394, 68838, 72456, 51968, 44956, 53363, 60130, 55007, 55139, 71803, 63388, 74620, 61084, 56583, 68889, 83728, 62512, 66106, 84475, 62075, 76989, 55543, 61609, 41853, 75271, 50845, 71921, 75438, 64822, 68984, 63976, 73373, 57524, 50217, 65714, 69646, 59203]),
  (2613783, [106634, 88666, 55979, 62328, 109778, 35062, 63761, 72166, 45837, 49499, 71320, 48497, 31874, 69511, 60648, 94273, 55815, 87259, 61706, 46336, 34262, 38983, 71082, 51650, 68007, 33787, 85538, 81864, 53500, 57444, 105940, 92535, 62826, 58285, 91078, 87422, 61513, 70941, 56040, 34137]),
  (2780989, [74998, 46749, 69861, 85927, 60058, 92860, 81617, 66449, 83853, 54278, 65191, 40149, 77306, 51033, 117049, 114629, 55289, 76279, 40300, 70000, 54021, 65473, 70023, 108113, 80502, 65201, 86683, 56847, 111593, 65424, 81139, 53404, 56991, 54390, 44602, 39903, 76029, 31023, 89580, 66173]),
  (2789213, [81220, 61089, 80060, 77516, 61368, 80263, 80013, 57686, 90480, 80330, 79877, 51482, 78946, 45455, 108983, 120417, 49842, 49784, 45474, 63820, 46284, 80157, 50620, 99357, 88394, 87062, 78868, 47042, 102348, 56333, 94435, 62455, 60311, 46927, 43341, 44221, 63006, 40907, 88554, 64486]),
  (2663034, [93092, 65623, 44056, 108316, 63013, 64043, 41621, 81147, 37849, 94514, 52428, 65077, 46507, 112898, 72399, 58177, 80223, 42095, 43884, 53074, 85195, 83808, 67571, 47215, 81136, 80759, 60244, 74685, 66994, 84152, 66644, 32473, 33908, 58233, 48877, 95857, 59076, 61570, 47483, 107118]),
  (2260828, [57576, 17439, 79185, 56418, 58600, 66593, 60227, 56129, 27446, 43015, 82625, 75611, 45734, 66383, 44867, 74820, 56072, 57748, 62775, 93908, 91703, 54713, 48375, 28365, 55849, 41571, 35947, 23440, 83005, 72542, 65912, 88540, 43348, 46337, 13571, 51073, 50214, 77814, 64280, 41058]),
  (2514915, [63935, 73732, 87875, 78257, 28358, 65560, 41320, 63906, 73761, 73539, 29768, 56471, 64093, 81413, 0, 81355, 62015, 72279, 57258, 71365, 57868, 57043, 59595, 45990, 90053, 68947, 76647, 46219, 64654, 77787, 46799, 80597, 91625, 60745, 108521, 13400, 58939, 44883, 58538, 79805]),
  (2785819, [78535, 114992, 50539, 26289, 20625, 79819, 120986, 54781, 38861, 52407, 76101, 69847, 84633, 66635, 70749, 32138, 85579, 44356, 91716, 90005, 64946, 65972, 85021, 54998, 69811, 70150, 81432, 74560, 65496, 95916, 83285, 94295, 65979, 63038, 63119, 66284, 82248, 53996, 57066, 78614]),
  (2549261, [17752, 12504, 76664, 59444, 50348, 66350, 75841, 90593, 91374, 81191, 105676, 29105, 78323, 82804, 70079, 60771, 58604, 64100, 79051, 64177, 41177, 70035, 53096, 74797, 68387, 35566, 93158, 94289, 22291, 35476, 53536, 87843, 51009, 64992, 54545, 78375, 62824, 76435, 26655, 90024]),
  (2687147, [62864, 45234, 80535, 90979, 62395, 65329, 66678, 63784, 66369, 43180, 28785, 146950, 60212, 35090, 72845, 54401, 58792, 59604, 62433, 48076, 33073, 66395, 69830, 75264, 75618, 72207, 64585, 110053, 80471, 58934, 17401, 84047, 74961, 38318, 68651, 82477, 92357, 101266, 81441, 65263]),
  (2389681, [45577, 71512, 101374, 29052, 82853, 68529, 64558, 90234, 78696, 38948, 35123, 32368, 75990, 71018, 53330, 25257, 60294, 32364, 76117, 52329, 41656, 38156, 71222, 55322, 40384, 82980, 58496, 47412, 91433, 32757, 80215, 1149, 51453, 50218, 77401, 81179, 57630, 86308, 92562, 66225])
]
private def row5 : MatrixRow := [
  (2585488, [51357, 68194, 67544, 65052, 66643, 62388, 49348, 54488, 60362, 55294, 56916, 48503, 80901, 57775, 82977, 67464, 64132, 70996, 83010, 54984, 73859, 79357, 66409, 74112, 58084, 50405, 49195, 79368, 62555, 82972, 65454, 59088, 74018, 65144, 70671, 64791, 50864, 67831, 57123, 65860]),
  (2609157, [91720, 95688, 62191, 21962, 131512, 60917, 53185, 67944, 48170, 62115, 63585, 47464, 42132, 83583, 67083, 109821, 60337, 67618, 43186, 48462, 29988, 42478, 58463, 57683, 65815, 46348, 79550, 91435, 46499, 56436, 81180, 100305, 68342, 56245, 81411, 76201, 70109, 77396, 62225, 32373]),
  (2734037, [82823, 53603, 66465, 76806, 62272, 65510, 67712, 53594, 88782, 70879, 69477, 56431, 89425, 48411, 107957, 98092, 41945, 66639, 35731, 78749, 38854, 78606, 59083, 112618, 84783, 63792, 90492, 43195, 105433, 66102, 93709, 62162, 47688, 59498, 38495, 34605, 77263, 44002, 85339, 67015]),
  (2759974, [67917, 50927, 84082, 90382, 93210, 90548, 66771, 50973, 50094, 75653, 109267, 69464, 69631, 74235, 77989, 39957, 118015, 72669, 70442, 37353, 74272, 68905, 61971, 62004, 72567, 66211, 71874, 20711, 64268, 60967, 47944, 52962, 92633, 90310, 68303, 51772, 102931, 86133, 56955, 26702]),
  (2646608, [80581, 88789, 59775, 110705, 63317, 58419, 55555, 89728, 36751, 94686, 71773, 66581, 35460, 111612, 64560, 68030, 50882, 28853, 42315, 60060, 82491, 95309, 68812, 50214, 68509, 63618, 52502, 85905, 72103, 80718, 62685, 27681, 29945, 64612, 66494, 61802, 79402, 58839, 37098, 99437]),
  (2427575, [66690, 36706, 81674, 61186, 35756, 58343, 78283, 76977, 37977, 22431, 73583, 80175, 50368, 83915, 58996, 89076, 66616, 67229, 69745, 117871, 91796, 60281, 37673, 42265, 45400, 57782, 42878, 39453, 65628, 88538, 71907, 77671, 51135, 43796, 18747, 64568, 45707, 83765, 58147, 26841]),
  (2666598, [59972, 65715, 85462, 61114, 31328, 74694, 28454, 87452, 77179, 82091, 27008, 71626, 75096, 72698, 33086, 91293, 82154, 93256, 65971, 92718, 51514, 53157, 56110, 37479, 100037, 75131, 59921, 45833, 62007, 62196, 68174, 78530, 97441, 82545, 106104, 39282, 55911, 40712, 51676, 84471]),
  (2440326, [67110, 56089, 28315, 45273, 68694, 22487, 77994, 47733, 115940, 78203, 66858, 104012, 50290, 76132, 91931, 65356, 52854, 66046, 80622, 53143, 74185, 28723, 47851, 33390, 26099, 69206, 53553, 80399, 49062, 65926, 42375, 35501, 82855, 97154, 47579, 28083, 64593, 38553, 91926, 68231]),
  (2547346, [21766, 18832, 73454, 78804, 51921, 69434, 74411, 86436, 78792, 73927, 110069, 37753, 71749, 79203, 52764, 48478, 50438, 71034, 80831, 61912, 57656, 58952, 59926, 77730, 61629, 65818, 111705, 96337, 12966, 35422, 60552, 97709, 41646, 48885, 58168, 55707, 47801, 66345, 47369, 93015]),
  (2703275, [81397, 44218, 93056, 82333, 65305, 64090, 56944, 50378, 65285, 56024, 42029, 140247, 62628, 23371, 63410, 40598, 44918, 55622, 61521, 51123, 51193, 65742, 59184, 80616, 84633, 69892, 56821, 101462, 86380, 63040, 21748, 100486, 52460, 51920, 82039, 88444, 76694, 106886, 79564, 79574])
]
private def row6 : MatrixRow := [
  (2582485, [44064, 72678, 67773, 71392, 67695, 67276, 47921, 33353, 60480, 69679, 55997, 61208, 76487, 66695, 77398, 62532, 50319, 75248, 79126, 59902, 76670, 69091, 60148, 71859, 56814, 66976, 53770, 66936, 52502, 61980, 79086, 66338, 76641, 61747, 64390, 77285, 63401, 58479, 65896, 65253]),
  (2563627, [86970, 72605, 37756, 42948, 115398, 49714, 69367, 62676, 38833, 59007, 44582, 68832, 30595, 75350, 60691, 100091, 57618, 66170, 49128, 51694, 26902, 40055, 56737, 75245, 53509, 37239, 79953, 86714, 53395, 44832, 105551, 87802, 62732, 83186, 101657, 76680, 70866, 87278, 56031, 37238]),
  (2621991, [70190, 118668, 32629, 53848, 36695, 80759, 121998, 36163, 41403, 44213, 84465, 73977, 101102, 66956, 50862, 39416, 70006, 35282, 84600, 76814, 50655, 50479, 79011, 56773, 68938, 61819, 69850, 65928, 78092, 83133, 65473, 91146, 45761, 66865, 76810, 63700, 72460, 30590, 53568, 70894]),
  (2799625, [69149, 66457, 72492, 78350, 77691, 83970, 74317, 55961, 77749, 69753, 101167, 60704, 66177, 73434, 80089, 41439, 107334, 80108, 64699, 45470, 87590, 90391, 58059, 57449, 85289, 87518, 90774, 38077, 60799, 67218, 61620, 46565, 84285, 79701, 83402, 45521, 90291, 101679, 30343, 6544]),
  (2717750, [66823, 79445, 74519, 92389, 66294, 52587, 50647, 81688, 45054, 101849, 67472, 70682, 39718, 115580, 89168, 75443, 68361, 27711, 38553, 62503, 71997, 97840, 92172, 49370, 92882, 74423, 37715, 86168, 57597, 88191, 67072, 40151, 29217, 65892, 52102, 73586, 70058, 63245, 44139, 97447]),
  (2168135, [62505, 25150, 61992, 67440, 39796, 49785, 62743, 51312, 31702, 35490, 64561, 73170, 55792, 61730, 53447, 83578, 80376, 56626, 53208, 95919, 62055, 54928, 26613, 39516, 58055, 57126, 42481, 30192, 50671, 80560, 68391, 68822, 52928, 33620, 4420, 65546, 28774, 79675, 69892, 27548]),
  (2639474, [51912, 76641, 22803, 56451, 42196, 73164, 41876, 90757, 68701, 80519, 85588, 60757, 63889, 26919, 18931, 98536, 58114, 60393, 53844, 58909, 87394, 77821, 119634, 88219, 21362, 75895, 75803, 40083, 70932, 67458, 43405, 56544, 69307, 88433, 61462, 115893, 51714, 89712, 84895, 62608]),
  (2496791, [82086, 59271, 41228, 36691, 65788, 23662, 50366, 55145, 127828, 43625, 82883, 88780, 28061, 86021, 92428, 47877, 73978, 59684, 82942, 42019, 89449, 47076, 56031, 44877, 38228, 52586, 56910, 63633, 60206, 77823, 46131, 62619, 67597, 100854, 48015, 34705, 60873, 27081, 103560, 88174]),
  (2608073, [31721, 11967, 63619, 88173, 65674, 74097, 89852, 92314, 89717, 76061, 95379, 22131, 76245, 88382, 52728, 48783, 42558, 52897, 83529, 73461, 57862, 77651, 50799, 64122, 56763, 46423, 106688, 91560, 32500, 39432, 48506, 105008, 54626, 56469, 64699, 70683, 57835, 76627, 37081, 93451])
]
private def row7 : MatrixRow := [
  (2572629, [54143, 61456, 67378, 75818, 69437, 63573, 51817, 50480, 54060, 58847, 58400, 58022, 78943, 52585, 81106, 62665, 60344, 69282, 84362, 62144, 67623, 76542, 65574, 71359, 61132, 52868, 51183, 72139, 52554, 81746, 73161, 56833, 74455, 64763, 76722, 74619, 44411, 54676, 65042, 60365]),
  (2658216, [67240, 61365, 88752, 58434, 3401, 69238, 44183, 80090, 71220, 67732, 26746, 50218, 58324, 93702, 39104, 75865, 74008, 88790, 51311, 87990, 61270, 51897, 71414, 52529, 92870, 74794, 72084, 50856, 57271, 84142, 66968, 79171, 113923, 69017, 115384, 31453, 67104, 54430, 68661, 65265]),
  (2770330, [61456, 103567, 36073, 36605, 49729, 90238, 116317, 36704, 46922, 54111, 79113, 80095, 99644, 74137, 66614, 45704, 89144, 40645, 85580, 90220, 45547, 54809, 87638, 44805, 80114, 64867, 64845, 69776, 89549, 73852, 75553, 90177, 67636, 91803, 57444, 71703, 62453, 49749, 52553, 92839]),
  (2758983, [75270, 64650, 54034, 94970, 90527, 85239, 63062, 32805, 81726, 69738, 102934, 61067, 75308, 61622, 70070, 38086, 115063, 77771, 50003, 47712, 86515, 69588, 49236, 51713, 87328, 95509, 79388, 33585, 49593, 69303, 65189, 48597, 84255, 82342, 72425, 54903, 81602, 112380, 42821, 31054]),
  (2639504, [73379, 70525, 63112, 107370, 68208, 62691, 46009, 96018, 29173, 100279, 56859, 66471, 39741, 110005, 76116, 58227, 55542, 38291, 46483, 51899, 78587, 85020, 91915, 44877, 75898, 78190, 32500, 66326, 63492, 86078, 79880, 48182, 40349, 63449, 40948, 69704, 87061, 57553, 35543, 97554]),
  (2367283, [64578, 64331, 98856, 37773, 89107, 58766, 56832, 85458, 54146, 27172, 36122, 32976, 81063, 52900, 55948, 18905, 55435, 52323, 70301, 78399, 52241, 62224, 73070, 38812, 39435, 94992, 85921, 54930, 85077, 15065, 68888, 5272, 44692, 52178, 75547, 61455, 58319, 70559, 86991, 70224]),
  (2660729, [52292, 101129, 40175, 51554, 48587, 60403, 47552, 79251, 73684, 84680, 90091, 70838, 73235, 35673, 28119, 100226, 36108, 68666, 53654, 69459, 77736, 94817, 107244, 82117, 29857, 74083, 67038, 31288, 45596, 59967, 31072, 59408, 60509, 93152, 68092, 104768, 71526, 85506, 92576, 59001]),
  (2518308, [86798, 56973, 48792, 68062, 65047, 15733, 71713, 61885, 124442, 70170, 77581, 88099, 27067, 73350, 76475, 47938, 70326, 56103, 97932, 46322, 90331, 44644, 65756, 44161, 29528, 61512, 48639, 75795, 57552, 54241, 56124, 71237, 63706, 92290, 58481, 33263, 58422, 16084, 108916, 56818])
]
private def row8 : MatrixRow := [
  (2567531, [49710, 70988, 68768, 67674, 64993, 71202, 54277, 43409, 60657, 60046, 51573, 46223, 66550, 69318, 77737, 71038, 54659, 66965, 91993, 58265, 64396, 83045, 56682, 77307, 55607, 61023, 45068, 72011, 61679, 71723, 58544, 64892, 73689, 68377, 64982, 71920, 57942, 65142, 63046, 64411]),
  (2634780, [102902, 87646, 67425, 47297, 113678, 57350, 73077, 65849, 46667, 75862, 47146, 51523, 46556, 78111, 63487, 104071, 64325, 85115, 50116, 38312, 31266, 26464, 65440, 53213, 41099, 54254, 84402, 87152, 48545, 68104, 85745, 103480, 60242, 65426, 70867, 89254, 57505, 82095, 57081, 36631]),
  (2744299, [90918, 44896, 74474, 88918, 58187, 73809, 75788, 54463, 93011, 67033, 62892, 46903, 66300, 47025, 103126, 92510, 41760, 62168, 37431, 71905, 56048, 59955, 66972, 124934, 66966, 81673, 89378, 46682, 113014, 60587, 99687, 66110, 63279, 59140, 38664, 40967, 69136, 42302, 72433, 72855]),
  (2782538, [82301, 52395, 67656, 74218, 71116, 72444, 58197, 56106, 87905, 64554, 65225, 55022, 85062, 49538, 88250, 105124, 61655, 63629, 50972, 68754, 68009, 68282, 61766, 127749, 69350, 65565, 96264, 48526, 111817, 67209, 104396, 60027, 50152, 44275, 36901, 28232, 84690, 43737, 82779, 82689]),
  (2678310, [68855, 93598, 73393, 94486, 65189, 51932, 57973, 95159, 22913, 113748, 49013, 85740, 36380, 116005, 83842, 56023, 59814, 44265, 31867, 70003, 66676, 92813, 79778, 69518, 81792, 66358, 58684, 82141, 58458, 83285, 71937, 19823, 36535, 74306, 48808, 74519, 63689, 53891, 35061, 90040]),
  (2301270, [65879, 27106, 73306, 38919, 56084, 60360, 87946, 63319, 36176, 40332, 72275, 83629, 51073, 53513, 67437, 89658, 45457, 55525, 64468, 107711, 112942, 53647, 37011, 36258, 61828, 58950, 36625, 29839, 68555, 76701, 65074, 63782, 54822, 35074, 25004, 53518, 27314, 95195, 32787, 36171]),
  (2541868, [75954, 61257, 88363, 60419, 26413, 62626, 45460, 77265, 78788, 91459, 21966, 63373, 75032, 68665, 19953, 83704, 75249, 85240, 49635, 78603, 33659, 71938, 57720, 48321, 91491, 55134, 51588, 18914, 47965, 74648, 57378, 80471, 111139, 62521, 112758, 24071, 49201, 53084, 56938, 93505])
]
private def row9 : MatrixRow := [
  (2577966, [53883, 61125, 68270, 72120, 69773, 67741, 50079, 36374, 50940, 67527, 55039, 55977, 72441, 62965, 72551, 61282, 48554, 74224, 91055, 55697, 74209, 75496, 64380, 74075, 56232, 56206, 65122, 72931, 65828, 77863, 64520, 59571, 75209, 67859, 69194, 70276, 52639, 59128, 63884, 65727]),
  (2645783, [103560, 85381, 61747, 33235, 115203, 43141, 65993, 63831, 42169, 56161, 67018, 52163, 35656, 82645, 49145, 106751, 58992, 92353, 53515, 32476, 43619, 31599, 52586, 65741, 55034, 65671, 81923, 88992, 66213, 63396, 88801, 94855, 56127, 78739, 84075, 78424, 58103, 83060, 50836, 56854]),
  (2814855, [69026, 61590, 76191, 70610, 74045, 87683, 73533, 63959, 94488, 57029, 61163, 50688, 65532, 48567, 102712, 106111, 57074, 54969, 40250, 76699, 62949, 87389, 56781, 115442, 76558, 61905, 90051, 50258, 97867, 66810, 105467, 66981, 67066, 44803, 36499, 35579, 90230, 41498, 89465, 79338]),
  (2752183, [79037, 63651, 72181, 79363, 97086, 84091, 49761, 45880, 75317, 80064, 96710, 71966, 74021, 39914, 70609, 40189, 126651, 72894, 67179, 62090, 92934, 50571, 42210, 67949, 88024, 87570, 75480, 36400, 40375, 75879, 57107, 33746, 78021, 90897, 75189, 60388, 104395, 92317, 27240, 26837]),
  (2631375, [66750, 91015, 68559, 104141, 71156, 61450, 59984, 100707, 33687, 98432, 61233, 83585, 28499, 111386, 81231, 49140, 48441, 46414, 41309, 43979, 65484, 90390, 66667, 55175, 72862, 93108, 39563, 60453, 50250, 88138, 82264, 33893, 47403, 54220, 41686, 80868, 68828, 43168, 41036, 104821]),
  (2173466, [44532, 20996, 61365, 51133, 64009, 58777, 68899, 63678, 41755, 44476, 55471, 75362, 31906, 54738, 37056, 80865, 67102, 51514, 67325, 104860, 81226, 45764, 54767, 58426, 58506, 47230, 33787, 23013, 76898, 95500, 57049, 77216, 39938, 46776, 17348, 49611, 26860, 77529, 34166, 26037])
]
private def row10 : MatrixRow := [
  (2586260, [50465, 71060, 62588, 69582, 63518, 62048, 52896, 49238, 55782, 65667, 57342, 53420, 70660, 67745, 64601, 55972, 49084, 76544, 91574, 55466, 69713, 81297, 51433, 83921, 65689, 62829, 55046, 75520, 57291, 77970, 76574, 59694, 71139, 67514, 61799, 68753, 57382, 64086, 74746, 58612]),
  (2693281, [100862, 73265, 62588, 39880, 128227, 50223, 70808, 57860, 45785, 69359, 46207, 57246, 42245, 91633, 43492, 104413, 78227, 89378, 64161, 41211, 46864, 46298, 72733, 57504, 53405, 43883, 87825, 85320, 59178, 53964, 93288, 108003, 68268, 62042, 67050, 98644, 66152, 64502, 58544, 42744]),
  (2589930, [72799, 93810, 25720, 17538, 40631, 107523, 105748, 48225, 30918, 66494, 84747, 79098, 80780, 47937, 65823, 22880, 74379, 36311, 73891, 73412, 45186, 58674, 78956, 52598, 66221, 68787, 57926, 58684, 62622, 82371, 102274, 93102, 68067, 65999, 73132, 65496, 66464, 36293, 49364, 89050]),
  (2749867, [62822, 47714, 61923, 86915, 103528, 77998, 76015, 55436, 86420, 94861, 77643, 54067, 59229, 51846, 62712, 27364, 123722, 75116, 71282, 56231, 79130, 77486, 56329, 72009, 82375, 82645, 77796, 20142, 65707, 85486, 49803, 58014, 62852, 90930, 74767, 51778, 99593, 92027, 40044, 18110]),
  (2620773, [90719, 85411, 64722, 101355, 61937, 50367, 59271, 106385, 23348, 97830, 49140, 74543, 40618, 90464, 90037, 60291, 78906, 29976, 48707, 54311, 77566, 96858, 69925, 64288, 68927, 75203, 54605, 84117, 55706, 73904, 67642, 23024, 34360, 64818, 56910, 66536, 54613, 51940, 21457, 100036])
]
private def row11 : MatrixRow := [
  (2549724, [58439, 65118, 63011, 67372, 69646, 65754, 49604, 50727, 47670, 58510, 55056, 48877, 77436, 56178, 79585, 62565, 56875, 69366, 80222, 59405, 78296, 74590, 51135, 70441, 54383, 58197, 55630, 83606, 64931, 72906, 57314, 57249, 87198, 63413, 69439, 70016, 58746, 56102, 58280, 66436]),
  (2554490, [68405, 55319, 91124, 68903, 37461, 51251, 42080, 55902, 71762, 79797, 31636, 67064, 66999, 81240, 31550, 76681, 67998, 97454, 55752, 94541, 34708, 66271, 67049, 53577, 86251, 70590, 73073, 23606, 58045, 82107, 41842, 79368, 91043, 59758, 131012, 27249, 46479, 33851, 51449, 84243]),
  (2615808, [76925, 108290, 40123, 37293, 36104, 78772, 122582, 48390, 29533, 56067, 68866, 74612, 91700, 53079, 59679, 37537, 91882, 18047, 84334, 76587, 39360, 55661, 83629, 72491, 71739, 64273, 51962, 70500, 64891, 58238, 83483, 93462, 72499, 87355, 56062, 59484, 68576, 43248, 45901, 82592]),
  (2740962, [76968, 80240, 78804, 87038, 87033, 98260, 52095, 52235, 80678, 80204, 114288, 65331, 57829, 61782, 81650, 25596, 100907, 87056, 72041, 54940, 73390, 74276, 48564, 72068, 85017, 59682, 75724, 23225, 55485, 68224, 55764, 42242, 71510, 82667, 72295, 51971, 93354, 93847, 36451, 10231])
]
private def row12 : MatrixRow := [
  (2567177, [65620, 76175, 60989, 71652, 72433, 61627, 61315, 70074, 50402, 63694, 58708, 55517, 76510, 59621, 68416, 57794, 53193, 62748, 84149, 56741, 65153, 71205, 53230, 75492, 85504, 59162, 55498, 64614, 54962, 66456, 51754, 69144, 85692, 62924, 51925, 64656, 43027, 65006, 79682, 54713]),
  (2527294, [80271, 99821, 52878, 62102, 114544, 62345, 82198, 49168, 54885, 52715, 57737, 31316, 24087, 56839, 31624, 102782, 70072, 107503, 50992, 33734, 59086, 55553, 61130, 36484, 56070, 49484, 71943, 107790, 71296, 57703, 80605, 89919, 58065, 47398, 63832, 76180, 70481, 49207, 48561, 38894]),
  (2803633, [96667, 35339, 68452, 84934, 64043, 111302, 87604, 64309, 88790, 35645, 46664, 37874, 94142, 66067, 102920, 106235, 61260, 68188, 26854, 76715, 76326, 51131, 103248, 103139, 87270, 50603, 63850, 68286, 78907, 62129, 79180, 62735, 64783, 55599, 38978, 45363, 93224, 38388, 93821, 62669])
]
private def row13 : MatrixRow := [
  (2613630, [67404, 52040, 63449, 63097, 71167, 59590, 58573, 71087, 50577, 65907, 61216, 49494, 91243, 69369, 61101, 56801, 54458, 70558, 73207, 58566, 73200, 62391, 56626, 77356, 73806, 59694, 52552, 80046, 69749, 83988, 59181, 58517, 80871, 72371, 64750, 77744, 56516, 53771, 75818, 55779]),
  (2544338, [77610, 100589, 74213, 40978, 99706, 72059, 80808, 46646, 40833, 95604, 42861, 43546, 37617, 67601, 59479, 96042, 78431, 93406, 33989, 44761, 62344, 28857, 31546, 43622, 23253, 41978, 86618, 100451, 61959, 55127, 74855, 85593, 55633, 66774, 73825, 89693, 68750, 61284, 59919, 45478])
]
private def row14 : MatrixRow := [
  (2568584, [59928, 56324, 50210, 55305, 62429, 57511, 56748, 56393, 46735, 67526, 72895, 52376, 65006, 62785, 65805, 52201, 54588, 86991, 73196, 66810, 81027, 62702, 55227, 78718, 78310, 68547, 49810, 79747, 69812, 65315, 71112, 53945, 81026, 52355, 72061, 69179, 61592, 57311, 69246, 69780])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private theorem packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 64635 (40 * (64635 * 64635))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 64635 (40 * (64635 * 64635)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private theorem packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 64635 (40 * (64635 * 64635))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 64635 (40 * (64635 * 64635)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private theorem packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 64635 (40 * (64635 * 64635))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 64635 (40 * (64635 * 64635)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x003bdfe : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x003bdfe : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V7 V8 V9 V10 V11 : ℝ)
    (hX : ∀ k, 0 ≤ X k) (hV : V = V7 + V8 + V9 + V10 + V11)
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
  have b2 : getDNat bK 2 = 20000 := by decide
  have c2 : getDNat wK 2 = 40000 := by decide
  have b3 : getDNat bK 3 = 20000 := by decide
  have c3 : getDNat wK 3 = 40000 := by decide
  have b4 : getDNat bK 4 = 20000 := by decide
  have c4 : getDNat wK 4 = 40000 := by decide
  have b5 : getDNat bK 5 = 20000 := by decide
  have c5 : getDNat wK 5 = 40000 := by decide
  have b6 : getDNat bK 6 = 20000 := by decide
  have c6 : getDNat wK 6 = 40000 := by decide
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
  linarith [hX 0, hX 1, hX 2, hX 3, hX 4, hX 5, hX 6]

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x003bdfe : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x003bdfe : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x003bdfe : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x003bdfe : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 64635 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with (((he | he) | he) | he) | he
    · exact shiftHits_mem points E7 I7 10 w7 index7 e he
    · exact shiftHits_mem points E8 I8 11 w8 index8 e he
    · exact shiftHits_mem points E9 I9 12 w9 index9 e he
    · exact shiftHits_mem points E10 I10 13 w10 index10 e he
    · exact shiftHits_mem points E11 I11 14 w11 index11 e he
  have s7 := shiftHits_le points E7 I7 10 A7 B7 w7 _ hvalid (by decide) index7 lengths7 dominant7 ψ hsupport
  have s8 := shiftHits_le points E8 I8 11 A8 B8 w8 _ hvalid (by decide) index8 lengths8 dominant8 ψ hsupport
  have s9 := shiftHits_le points E9 I9 12 A9 B9 w9 _ hvalid (by decide) index9 lengths9 dominant9 ψ hsupport
  have s10 := shiftHits_le points E10 I10 13 A10 B10 w10 _ hvalid (by decide) index10 lengths10 dominant10 ψ hsupport
  have s11 := shiftHits_le points E11 I11 14 A11 B11 w11 _ hvalid (by decide) index11 lengths11 dominant11 ψ hsupport
  refine combine (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask03BDFE

namespace Mask03BEEF

private def points : List Nat := [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 40000, 40000, 40000, 40000, 40000, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 20000, 20000, 20000, 20000, 20000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 2, 3, 5, 6, 7, 15, 16, 17]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (12, 0), (13, 1), (14, 2)]
private def A7 : List (List Int) := [
  [-675, 31], [-866, -709], [-2747, -4159], [3700, 1107],
  [-3080, 18280, -9732], [6950, -18889, -2064], [10441, 4941, -4229, 4917, 17978], [-1071, 1813],
  [1104, 2048], [-3519, 6887, -10234], [], [-1279, -155],
  [-6775, -2240], [-2263, -1173], [5153, -14084, -1555], [10351, 4911, -4312, 5041, 17301],
  [903, 7666, -12322, 20894], [-166, -253], [-3379, 5876, -9697], [-2737, 6505, 10044],
  [], [], [1202, 108], [-1309, 60],
  [15350, 6308, -4139, 6654, 19966], [2481, 6414, -11006, 15063], [13114, -3874, -7595], [-4364, 8839, -12370],
  [-3994, 9393, 14188], [2048, 2514], [], [],
  [], [-1227, -1614], [1360, 7301, -12194, 19205], [14634, -4125, -8237],
  [-2518, 17237, -8778], [-2070, 4977, 7978], [2840, 3491], [-1388, 2097],
  [], [], [], [],
  [], [], [-530, -1355], [],
  [-114, -3430], [-2206, -63, -390], [], [],
  [], [], [], [1781, -1714],
  [], [-38, -2973], [-3573, 1149, -651], [10724, -4505],
  [], [], [], [],
  [], [], [], [-1645, 681, 65],
  [2507, 540], [], [], [],
  [], [], [], [],
  [], [-1018, 7658, -3791], [3521, -9655, -1073], [13712, 5188, -1072, 4183, 10305],
  [], [], [], [],
  [], [], [], [],
  [-669, 619, -1822, 1618, 4091], [-1245, 3450, -4659, 11663], [], [],
  [], [], [], [],
  [], [], [], [2373, -1082, -2216]]
private def B7 : List (List Int) := [
  [], [], [], [2007, 18876, -15737, -2876, -25752],
  [], [], [], [-8519, -6592, -2848, 8860, 18401, -10091],
  [991, -16724, 15556, -13903], [-13948, 11011, -11380], [-12125, 11709, -17959, 16776, 3130, -4746, -11444], [],
  [], [], [], [],
  [], [-3611, 3101, -15223, 879, -22708], [-10944, -7123, -3000, 9307, 16463, -10021], [857, -13642, 12883, -11682],
  [932, 12173, -5493, -2556, -18394], [-15963, 9451, -11356, 14463, -60, -376, -3798], [], [],
  [], [], [], [-7790, -5232, 18151],
  [-2444, 1338, -16404, 856, -18270], [-10772, -11161, -3697, 10441, 18777, -9421], [], [-227, 11937, -8179, -223, -17225],
  [-9094, 11672, -20443, 17778, 3602, -5766, -14782], [], [], [],
  [], [-16026, 13613, -13512], [-7344, -4991, 17249], [-2980, 5221, -12796, 1744, -25691],
  [15012, -3628, -9566], [-2845, -15538, -6690], [4195, 1571], [3574, -8096],
  [], [], [], [],
  [], [], [-6774, 12082], [13475, -3289, -8370],
  [-3185, -18005, -7570], [4999, 1366], [-6093, 8154, -21631, 14115, 9475, -6863, -12568], [],
  [], [], [], [],
  [3883, -8225], [-5060, 8630], [13203, -3064, -8329], [-3200, -15204, -6865],
  [1089, 16499, -10887, -2737, -24015], [-17951, 13613, -11802, 17963, -4179, -986, -8135], [], [],
  [], [], [], [],
  [], [], [-8364, -8751, -3101, 8893, 17224, -8570], [21, -15530, 15258, -12672],
  [-16242, 13752, -13666], [], [], [],
  [], [], [], [],
  [-3642, 6295, -11594, 1838, -27217], [-11997, -6788, -3071, 9948, 19290, -11780], [-764, -16291, 16724, -13153], [-9259, 9944, -17199, 17700, -1411, -2548, -10770],
  [], [], [], [],
  [], [], [-7813, -5326, 18390], [-1598, 6810, -6743, 2827, -23784],
  [-11244, -4373, -2526, 8756, 19363, -12057], [855, 16116, -9404, -2572, -23541], [-14056, 10184, -13731, 11903, 6447, -4503, -6911], []]
private def w7 : List Nat := [44976, 67368, 92552, 55283, 81580, 89938, 90927, 87624, 83930, 89507, 0, 44916, 82611, 94365, 93918, 83145, 82595, 81453, 81121, 88000, 0, 0, 44927, 59031, 82219, 80650, 95112, 86614, 74154, 79242, 0, 0, 0, 44794, 87447, 103705, 86547, 84126, 100168, 76535, 0, 0, 0, 0, 45000, 66721, 71086, 89732, 72837, 98368, 0, 0, 0, 0, 0, 44694, 67293, 87828, 78809, 79830, 0, 0, 0, 0, 0, 0, 45000, 87856, 83736, 82555, 0, 0, 0, 0, 0, 0, 0, 41297, 68752, 57525, 0, 0, 0, 0, 0, 0, 0, 0, 43820, 74382, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44413]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 7 = true := by decide
private theorem fast7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.fastRow E7 (SevenPointCertificate.resZ E7 A7 B7 w7)) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7 fast7

/-! Shift 11. -/
private def E8 : List Nat := [0, 1, 2, 5, 6, 9, 15, 16, 17]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (4, 13), (5, 14), (7, 12), (12, 1), (13, 2), (14, 3)]
private def A8 : List (List Int) := [
  [], [], [3545, -3898], [11684, 5266, -13676],
  [12381, -14142, 1736, 16367], [-5820, -6021], [], [-3851, 8416],
  [-1402, 7140, 3226], [], [-1417, 3956], [],
  [12464, -12769, 1831, 15309], [-9448, 2812, 20042, -10185], [9593, 4229, -10870], [-1514, 3454],
  [-1546, 7882, 3544], [-90, 496], [], [],
  [], [-6865, 485, 15650, -9680], [-522, -3863], [12617, -15011, 1898, 16898],
  [-755, 4225, 2047], [-279, 151], [], [],
  [], [], [1969, -2610], [],
  [], [-4027, -9829], [1734, -3586, 13761], [-2897, -220],
  [], [], [], [],
  [], [-370, 3539], [2118, -3971, 17849], [-6168, -764],
  [], [], [], [],
  [], [], [], [],
  [-1402, -4378], [2071, -4321, 17886], [], [],
  [], [], [], [],
  [2337, 1160, -3044], [6416, -8336, 1519, 8691], [-8608, 3525, 17184, -7090], [],
  [], [], [], [],
  [], [], [-692, -1127, 2674, -3113], [348, 2116],
  [], [], [], [],
  [], [], [], [],
  [-316, -168]]
private def B8 : List (List Int) := [
  [], [], [], [],
  [], [], [3804, -7276, -15861, 23709, -9610], [-20839, 4296, -3053],
  [28564, -2520], [10134, 6190, -8910, 4091, 27326, 11845], [], [],
  [], [], [], [15294, 13862, -13862, 9643, -548],
  [3012, -5249, -12676, 19215, -9800], [-21031, 4044, -2862], [-10585, -16662, -14014], [14639, -4226, 4884, 539, 22424, 10707],
  [], [], [], [],
  [17505, 12570, 5323], [16690, 14947, -13876, 10516, -561], [3712, -7145, -16795, 24039, -8784], [-1798, 8791],
  [-2211, -5325, -16397], [-7384, 6112], [], [],
  [13519, 1179, 3428, 3121, 26624, 7969], [], [], [],
  [], [-1324, 7461], [-3056, -6032, -17806], [11041, -3088, -8521, -1620, 20988, 17546],
  [], [-9912, -15408, -13296], [], [],
  [], [-2832, -6415, -20012], [-8611, 5176], [],
  [], [], [], [],
  [], [], [], [],
  [], [2987, -6293, -10967, 17804, -7467], [-17877, 3743, -2510], [15861, 14979, -14632, 8937, -627],
  [], [], [], [],
  [], [], [14124, 12937, -13891, 9645, -917], [3576, -6287, -13123, 21067, -9838],
  [16003, 12066, 4957], [12381, -1867, 6027, 930, 22252, 7817], [], [],
  [], [], [], [16608, 11945, 5065],
  [14425, 13299, -14182, 9517, -904], [27701, -2349], [-10285, -16162, -14070], [10327, 4435, -9078, 3239, 25625, 11757],
  []]
private def w8 : List Nat := [45000, 63792, 89308, 98408, 88788, 94010, 71327, 92614, 75718, 0, 44116, 76311, 77086, 86997, 103547, 83712, 83016, 96644, 0, 0, 45000, 96104, 101101, 86314, 94229, 79723, 69903, 0, 0, 0, 44465, 72248, 71100, 87280, 77052, 97369, 0, 0, 0, 0, 45000, 93745, 86060, 79811, 86126, 0, 0, 0, 0, 0, 45000, 81484, 97629, 64211, 0, 0, 0, 0, 0, 0, 44194, 73062, 70145, 0, 0, 0, 0, 0, 0, 0, 44069, 69065, 0, 0, 0, 0, 0, 0, 0, 0, 44992]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 6 = true := by decide
private theorem fast8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.fastRow E8 (SevenPointCertificate.resZ E8 A8 B8 w8)) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8 fast8

/-! Shift 12. -/
private def E9 : List Nat := [0, 1, 3, 5, 9, 15, 16]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (3, 8), (4, 14), (7, 13), (12, 2), (13, 3)]
private def A9 : List (List Int) := [
  [], [3243, 1655], [], [7158, 5516, 16591],
  [], [], [-11132, -4474], [],
  [], [], [-37, -502], [8081, 6563, 16550],
  [-4054, -1708], [], [], [],
  [2047, 1480], [], [17203, -13429], [],
  [], [], [], [],
  [], [], [-8283, 300], [],
  [], [], [], [],
  [], [], [-3333, 384], [],
  [], [], [], [],
  [2475, 1944, 4110], [-106, -617], [], [],
  [], [], [], [],
  [7787, -6023]]
private def B9 : List (List Int) := [
  [], [], [28773, 1459], [],
  [], [-9738, -20750, -10617], [], [-12532, -18111, -16422],
  [], [], [], [],
  [-2615, 3457, 25702], [-12445, -25204, -13027], [], [27417, 1398],
  [], [], [], [],
  [-14027, -20010], [], [16030, -11903], [],
  [], [-13538, -19295, -17303], [], [],
  [17408, -12521], [], [], [],
  [], [], [], [],
  [], [], [-11329, -22588, -11713], [-2355, 3889, 26443],
  [], [], [], [],
  [], [-2762, 3852, 27868], [-13637, -19684], [-12483, -18614, -16513],
  []]
private def w9 : List Nat := [45000, 81599, 78499, 102152, 97009, 88094, 112802, 0, 45000, 82317, 100055, 100883, 85062, 72008, 0, 0, 44680, 120000, 96185, 120000, 90142, 0, 0, 0, 45000, 77251, 77777, 80045, 0, 0, 0, 0, 45000, 84004, 90765, 0, 0, 0, 0, 0, 43658, 81231, 0, 0, 0, 0, 0, 0, 40154]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 3 = true := by decide
private theorem fast9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.fastRow E9 (SevenPointCertificate.resZ E9 A9 B9 w9)) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9 fast9

/-! Shift 13. -/
private def E10 : List Nat := [0, 2, 3, 7, 9, 15, 17]
private def I10 : List (Nat × Nat) := [(0, 11), (2, 8), (3, 9), (6, 12), (7, 14), (12, 3), (14, 0)]
private def A10 : List (List Int) := [
  [-1292, -4724], [], [], [-17055, -5772, -9066],
  [-189, 21397, 4348], [-221, -5510], [-2899, 3208], [],
  [], [2814, 8503], [-394, 19406, 3458], [],
  [-13412, 22159], [], [], [],
  [], [3916, 9801], [-21581, -7474, -11294], [],
  [-446, -5424], [], [], [],
  [], [], [], [3051, -1473],
  [], [], [], [],
  [], [-298, 186], [], [],
  [], [], [], [],
  [1531, 3639], [-19636, -7051, -10320], [], [],
  [], [], [], [],
  [-950, 7926, 709]]
private def B10 : List (List Int) := [
  [], [], [-19634, 3485, 22003, 3289], [],
  [], [2395, 22401, -842], [1267, -16277, 17924, 4883], [-19036, 1448, 20752, 2551],
  [], [], [], [],
  [], [3205, 29891, -1106], [], [],
  [], [], [], [988, -20065, 20121, 5087],
  [-15800, 1168], [-1723, 13633], [], [-7551, -10723],
  [], [], [], [],
  [-4718, -7381], [-2520, 17975], [], [-21659, 2913, 23840, 3541],
  [], [], [], [],
  [], [], [797, -17830, 18932, 3712], [-17152, 1023],
  [], [], [], [],
  [], [2130, 21269, -706], [640, -18205, 17309, 4048], [-19033, 2412, 21143, 2846],
  []]
private def w10 : List Nat := [43800, 79919, 75370, 90237, 92323, 93066, 88481, 0, 45000, 115988, 100563, 103527, 86454, 74751, 0, 0, 45000, 105829, 87540, 78284, 105968, 0, 0, 0, 45000, 67075, 85462, 96554, 0, 0, 0, 0, 45000, 105230, 87609, 0, 0, 0, 0, 0, 44219, 51749, 0, 0, 0, 0, 0, 0, 41788]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 4 = true := by decide
private theorem fast10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.fastRow E10 (SevenPointCertificate.resZ E10 A10 B10 w10)) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10 fast10

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 3, 6, 7, 16, 17]
private def I11 : List (Nat × Nat) := [(1, 8), (2, 9), (3, 10), (5, 12), (6, 13), (13, 0), (14, 1)]
private def A11 : List (List Int) := [
  [], [], [6689, -2748], [-678, 565],
  [-10334, -16792, -12442], [], [3907, 595], [],
  [-2181, 792], [], [-8122, -13137, -9794], [-4900, -20368, -1659],
  [11000, 1282], [13155, -2378], [], [],
  [], [-3984, -17087, -138], [], [23383, -3664],
  [], [], [], [],
  [], [], [], [1734, 7138],
  [], [], [], [],
  [], [1583, 6529], [], [],
  [], [], [], [],
  [-1204, 609], [-8068, -13406, -9852], [], [],
  [], [], [], [],
  [-893, -3577, 114]]
private def B11 : List (List Int) := [
  [], [], [], [],
  [], [-23526, -17644, 490, -6164], [4340, 18544], [-16542, 20958, 4940, -13820],
  [], [], [], [],
  [-7817, 6462, -19085], [-21071, -15175, 3289, -3958], [], [-14849, 18473, 4514, -11698],
  [], [], [], [],
  [-10216, 8428, -24860], [-2001, 14731], [-18763, -1785], [],
  [], [], [], [],
  [], [-1320, 11631], [-18559, -2420], [-18147, 22449, 5149, -14726],
  [], [], [], [],
  [], [], [-20618, -15924, 174, -5313], [4349, 17805],
  [], [], [], [],
  [], [-9318, 7760, -23119], [-21651, -15876, 2120, -4766], [-13769, 17417, 4337, -11040],
  []]
private def w11 : List Nat := [45000, 73586, 117384, 108909, 92820, 74849, 101083, 0, 44730, 84051, 85512, 91067, 90512, 76026, 0, 0, 45000, 104606, 102485, 91989, 80329, 0, 0, 0, 45000, 66168, 84653, 83224, 0, 0, 0, 0, 45000, 100945, 82598, 0, 0, 0, 0, 0, 44908, 71222, 0, 0, 0, 0, 0, 0, 44319]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 4 = true := by decide
private theorem fast11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.fastRow E11 (SevenPointCertificate.resZ E11 A11 B11 w11)) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11 fast11

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2869173, [77580, 61565, 74028, 85377, 75655, 62562, 71587, 66719, 63397, 55226, 77311, 73564, 76771, 88219, 70651, 80897, 60312, 85895, 70701, 72521, 77960, 86093, 82171, 80276, 53982, 58938, 93363, 66815, 58524, 57457, 56552, 65844, 74704, 74039, 60748, 82173, 71500, 79085, 66950, 71461]),
  (2743572, [52503, 90214, 70927, 64695, 53892, 66619, 72328, 64155, 41897, 82873, 107225, 87919, 54011, 59775, 89472, 90431, 79981, 44181, 59594, 72791, 30345, 88520, 20333, 80638, 54594, 58563, 88032, 54239, 117640, 45288, 83033, 54459, 94672, 50280, 76640, 66475, 82381, 82738, 76641, 32578]),
  (2787252, [77287, 92463, 73549, 104869, 31539, 74591, 47961, 79035, 90930, 86485, 53701, 83076, 45550, 94017, 105531, 34119, 107963, 101374, 57801, 45334, 81888, 58780, 57075, 74689, 68685, 32814, 88626, 49970, 53882, 95833, 72481, 75306, 24380, 61037, 88290, 50150, 50966, 61395, 86533, 67297]),
  (2613482, [98179, 85124, 65559, 111435, 42741, 83053, 74428, 41131, 85630, 93150, 47132, 72796, 43741, 62529, 70884, 40354, 107067, 80834, 40271, 41071, 68626, 42829, 60430, 72177, 42181, 23622, 81566, 45765, 39195, 82626, 70492, 59416, 43230, 66510, 96590, 52136, 65923, 58981, 93615, 60463]),
  (2990795, [88532, 82125, 99948, 72945, 66244, 106452, 83052, 55686, 41292, 77934, 83293, 95336, 50900, 92126, 53180, 72013, 63491, 83450, 100950, 100359, 76523, 65930, 49475, 43290, 98165, 85023, 70981, 109813, 74632, 51758, 75210, 61925, 56621, 101928, 83747, 38421, 27138, 79874, 55817, 115216]),
  (2898690, [85773, 72037, 72758, 89130, 114830, 74394, 83625, 103906, 50496, 57943, 66689, 63054, 67206, 33101, 86828, 71788, 51004, 83444, 49352, 93078, 118468, 67562, 38353, 72348, 73945, 78845, 35709, 100329, 64940, 70460, 57388, 96796, 40431, 73556, 91328, 80821, 100549, 70804, 70156, 25466]),
  (2731420, [55136, 25105, 67306, 37431, 63605, 53229, 55174, 76674, 65766, 44784, 56851, 85934, 48179, 90605, 53515, 99368, 63916, 66576, 82802, 59448, 66218, 27180, 74477, 85019, 46772, 85104, 59183, 92501, 60205, 61860, 127147, 65978, 65514, 73852, 75502, 83373, 73960, 56542, 132796, 66833]),
  (2728870, [85867, 94794, 99465, 63810, 79359, 38279, 57103, 49887, 79042, 62333, 45189, 66143, 101395, 50349, 90263, 101429, 82015, 65955, 89854, 40216, 40619, 38960, 58771, 51309, 89571, 78338, 52461, 71173, 71808, 48370, 15864, 64104, 66510, 65382, 60092, 79999, 98153, 52652, 77567, 104420]),
  (2795479, [57020, 51454, 47828, 79542, 83982, 86655, 98243, 54270, 76442, 68062, 30651, 93381, 97605, 44006, 47765, 78690, 87241, 62057, 45851, 71184, 75968, 69536, 65975, 64580, 67142, 91023, 93118, 31746, 115089, 86381, 73973, 110368, 56711, 95589, 34175, 94311, 30721, 47313, 56994, 72837]),
  (2981454, [44961, 84784, 45238, 73483, 63063, 63015, 78811, 76766, 96078, 104584, 59722, 60541, 76942, 99107, 96483, 68535, 64264, 92049, 48645, 95253, 61004, 47578, 95234, 59016, 69498, 105581, 73703, 91314, 79729, 94441, 74176, 11665, 100932, 114605, 78885, 80484, 90576, 65500, 43613, 51596]),
  (2989960, [74914, 77862, 81880, 71722, 59415, 79449, 58431, 93201, 122384, 88312, 74085, 74443, 83160, 58357, 79156, 94203, 77888, 24371, 53865, 74149, 38321, 115203, 111098, 60767, 72132, 76139, 67729, 105054, 28901, 58998, 77828, 120515, 74901, 69868, 91994, 76897, 44956, 80379, 61231, 55802]),
  (2604625, [64717, 64273, 65640, 35410, 73080, 99154, 31647, 33193, 45421, 78464, 46277, 63284, 39835, 45803, 95233, 52352, 33030, 57276, 99028, 43350, 91849, 73332, 100068, 107887, 71534, 74436, 61524, 65257, 68569, 91292, 59225, 70363, 94922, 56110, 57934, 48610, 56035, 92020, 39807, 57384]),
  (2747937, [57793, 25031, 48647, 62144, 89285, 92880, 90859, 64607, 66361, 66575, 39458, 74232, 97292, 60486, 53510, 72962, 99350, 70036, 32079, 67719, 58778, 89177, 61160, 75054, 68102, 95020, 85094, 39820, 117499, 91631, 70275, 90883, 39462, 79847, 42200, 81553, 36347, 55010, 47736, 91983]),
  (2871646, [78931, 89016, 41262, 39762, 79380, 78489, 66028, 76286, 76614, 62883, 111065, 94459, 62140, 71349, 32728, 44352, 60791, 47947, 77467, 77271, 104719, 83445, 112766, 39006, 101015, 43742, 86264, 59424, 85601, 82410, 64265, 61531, 61019, 36119, 80335, 80388, 118764, 29113, 82220, 91280]),
  (2724444, [68568, 58597, 72060, 35428, 83552, 90417, 40151, 42868, 67200, 83222, 37901, 63418, 56009, 48152, 104963, 38348, 49814, 62874, 100973, 53539, 105408, 76397, 85917, 111136, 64531, 71309, 56714, 70480, 69072, 83885, 80716, 59812, 108429, 41711, 44754, 53230, 58042, 102541, 43612, 78694])
]
private def row1 : MatrixRow := [
  (2891498, [60840, 68664, 81197, 83447, 67139, 63869, 64047, 75115, 66309, 48031, 87586, 81440, 80319, 85734, 67501, 77784, 64959, 87709, 64641, 61701, 85942, 80701, 79101, 82195, 55648, 61487, 83604, 72255, 59863, 68001, 58787, 73692, 80167, 72960, 66191, 79580, 70076, 83540, 65261, 74415]),
  (2838823, [59869, 71631, 85781, 73440, 60450, 67453, 106782, 57949, 47664, 94837, 110216, 90418, 65285, 45727, 83743, 77536, 78128, 47163, 81664, 44371, 37845, 90448, 32099, 85726, 42784, 61703, 92845, 60168, 108790, 53155, 88306, 54704, 106988, 63774, 79286, 54225, 93022, 64521, 86140, 32187]),
  (2618949, [69547, 90669, 60232, 100483, 37889, 47272, 40965, 68503, 71730, 92087, 50924, 83869, 57279, 80438, 90103, 24517, 117700, 88969, 32226, 55530, 91492, 51236, 62652, 81541, 85352, 38023, 65074, 47142, 47674, 66053, 79898, 63865, 40412, 67185, 91326, 35065, 41161, 55454, 87040, 60372]),
  (2783459, [79206, 89385, 94710, 52295, 87214, 39358, 61535, 54551, 90440, 61861, 38289, 72374, 97423, 49087, 99625, 109245, 62047, 65066, 90132, 48877, 40313, 49965, 44007, 70117, 84774, 65906, 75734, 73431, 65828, 56734, 10323, 73910, 62314, 79179, 81531, 77815, 95762, 44369, 75465, 113262]),
  (2963331, [86920, 67127, 109426, 83550, 68188, 116453, 79774, 54724, 65886, 63754, 73747, 91700, 38777, 75047, 44164, 67620, 52115, 86174, 85859, 100205, 64390, 77203, 44381, 38631, 94617, 84726, 76870, 101052, 69090, 47041, 83450, 55016, 75792, 105968, 82050, 43119, 34487, 82875, 77558, 113805]),
  (2843571, [82737, 58337, 83199, 89235, 103674, 60401, 90291, 107593, 56344, 72575, 63230, 71499, 52556, 37168, 72805, 73745, 47674, 86386, 44365, 77921, 117023, 67474, 54072, 67600, 85826, 66129, 15012, 102026, 84022, 75687, 58254, 85601, 45078, 66323, 80454, 71396, 103541, 76868, 62929, 26521]),
  (2771629, [54495, 103275, 68570, 71962, 69186, 55317, 100789, 83003, 56046, 68790, 81779, 26584, 80317, 96960, 63997, 55459, 31682, 78687, 90167, 92452, 36989, 52963, 54986, 74844, 85888, 62832, 48611, 21231, 41187, 89230, 98431, 114418, 69579, 65983, 68014, 66215, 68534, 83220, 57298, 81659]),
  (2820390, [80082, 105489, 47861, 38451, 92841, 76882, 55979, 90900, 81559, 62952, 111623, 77181, 44605, 71955, 44177, 50289, 59627, 46322, 68884, 80435, 99250, 88878, 100962, 44678, 75690, 51841, 85457, 51321, 83104, 69722, 83388, 47279, 64471, 47364, 68481, 93610, 92552, 8640, 70874, 104734]),
  (2766540, [46523, 39598, 35188, 79326, 101009, 82208, 89203, 50971, 68143, 46354, 68354, 94518, 87870, 42156, 58714, 64101, 96529, 76997, 37468, 64012, 47002, 67488, 86475, 63891, 68064, 105013, 74198, 47729, 120607, 89897, 63470, 106772, 40057, 80222, 53217, 72709, 37969, 70489, 58701, 83328]),
  (2936381, [50187, 82367, 42152, 74669, 57435, 75972, 77193, 74543, 110663, 85436, 54609, 52108, 77214, 113811, 57110, 48639, 59831, 78517, 73648, 77674, 50435, 57643, 95475, 78723, 80276, 97540, 82746, 101459, 94539, 99233, 45037, 19538, 83935, 111527, 82817, 70350, 92779, 78434, 57830, 32287]),
  (2920877, [71629, 58325, 81066, 72677, 61669, 80612, 76121, 93832, 123557, 99400, 79280, 72327, 86743, 57150, 75180, 84256, 90988, 7999, 59582, 64623, 55765, 108263, 96045, 64504, 79664, 84416, 60458, 96231, 21513, 52270, 77455, 93598, 70631, 58261, 83051, 87265, 42998, 87525, 47215, 56733]),
  (3027943, [48538, 80719, 39881, 78369, 36862, 90155, 74511, 68828, 103757, 83978, 58107, 50420, 79594, 92329, 65312, 82087, 84493, 90840, 76903, 98098, 59005, 32288, 106847, 60224, 81232, 77086, 77676, 78916, 101085, 86407, 55766, 31163, 92592, 111674, 99994, 85013, 114105, 92759, 52045, 48285]),
  (2839326, [66901, 41309, 40101, 66605, 91340, 91551, 105677, 68174, 63898, 63985, 57050, 80811, 96028, 61589, 69846, 41362, 103523, 95036, 42220, 71871, 44893, 77427, 76774, 98043, 47998, 111503, 72204, 60346, 119211, 65874, 59578, 100307, 46420, 63874, 42707, 85361, 43393, 51234, 52708, 100594]),
  (2778857, [81601, 91780, 41327, 58513, 89049, 76975, 55154, 91324, 85256, 61936, 113788, 75358, 48191, 56727, 46162, 53024, 47832, 47549, 77110, 83261, 102740, 88608, 102803, 34169, 67136, 54073, 81731, 42457, 79327, 74573, 78226, 45147, 71495, 56381, 69029, 86653, 87419, 1425, 78427, 95121])
]
private def row2 : MatrixRow := [
  (2791717, [64976, 72103, 58806, 87320, 63112, 52585, 59316, 77326, 50893, 61769, 85953, 81427, 73623, 72980, 62795, 84549, 76458, 74839, 68152, 64985, 89100, 74561, 76027, 74148, 64061, 67398, 71953, 68125, 56890, 59573, 54935, 67072, 80836, 71580, 60992, 78858, 63246, 87749, 59369, 71277]),
  (2940070, [56137, 70756, 111044, 88852, 68614, 76027, 72352, 63732, 50921, 90869, 111467, 91378, 77898, 62225, 87703, 80898, 65135, 63261, 73321, 48507, 45041, 84743, 45085, 81909, 66770, 81703, 115475, 52868, 110338, 33820, 108077, 64025, 76977, 62451, 73932, 53338, 101215, 69284, 74611, 27311]),
  (2682182, [64801, 81848, 65649, 64259, 58585, 55460, 85422, 111431, 57619, 66091, 70394, 37182, 65775, 76258, 46533, 45845, 39099, 79206, 83718, 82938, 22850, 69146, 46740, 61427, 81198, 71833, 38738, 7623, 42605, 81749, 88953, 103464, 90351, 81315, 66774, 62004, 82409, 89639, 66252, 88999]),
  (2624387, [81925, 75865, 105556, 61163, 78139, 17136, 63231, 48408, 90940, 65862, 43526, 64145, 96458, 49702, 92174, 86965, 62810, 54699, 74590, 52915, 41635, 45774, 51225, 44095, 69710, 52239, 57236, 81378, 83926, 58338, 9512, 66445, 70985, 62893, 68296, 76939, 85688, 55147, 65889, 110828]),
  (3001281, [98648, 78678, 104149, 85189, 78144, 114255, 79866, 47992, 52018, 75703, 75076, 95625, 51187, 94449, 43828, 76219, 62664, 93483, 103937, 89176, 63970, 83275, 53712, 37625, 99976, 77121, 58530, 102888, 73833, 51512, 73828, 51686, 64803, 95841, 76624, 55133, 29728, 80663, 66617, 103630]),
  (2809571, [51697, 23052, 64613, 74697, 76464, 40910, 61474, 72088, 58757, 52635, 43983, 86083, 68043, 82615, 45948, 97144, 54103, 51124, 89638, 69699, 63755, 39730, 78536, 93987, 57192, 72094, 77130, 104194, 53459, 88160, 124184, 67217, 54923, 66719, 81965, 84833, 69558, 57605, 133015, 76548]),
  (2770500, [70551, 52691, 83639, 45304, 90783, 90890, 24833, 28570, 65758, 68445, 47935, 60934, 33734, 41988, 109489, 57532, 50322, 60485, 98140, 65038, 86756, 79730, 105016, 113890, 78307, 68964, 66517, 59917, 65889, 100394, 72350, 80900, 110881, 52042, 66823, 51609, 60027, 94082, 40834, 68511]),
  (2682641, [75297, 106131, 35199, 34212, 70686, 81381, 47799, 75191, 80728, 57300, 100091, 80702, 53845, 72651, 19856, 31195, 41678, 45476, 76569, 66525, 91254, 94092, 90747, 49175, 80645, 58509, 88062, 69665, 85254, 67442, 57673, 60981, 54197, 49339, 72894, 84648, 96068, 22441, 79134, 77909]),
  (2771275, [39870, 33976, 49223, 66946, 88639, 82739, 106667, 59288, 89612, 47075, 50335, 77612, 86325, 55984, 48831, 63768, 109990, 62239, 43437, 61949, 85504, 75232, 56355, 83897, 73236, 90028, 81261, 36779, 119099, 76389, 73794, 95540, 56242, 91843, 53718, 83503, 34597, 52347, 40861, 86545]),
  (3024333, [55754, 90208, 43465, 74452, 68630, 67653, 69292, 68604, 99422, 91355, 53535, 48568, 86904, 89014, 71207, 67693, 83695, 92959, 63191, 92034, 56772, 42099, 107465, 59250, 68556, 99386, 78612, 88970, 95466, 81809, 71195, 18852, 89586, 115497, 103239, 94605, 96673, 88757, 45387, 44522]),
  (2937906, [78156, 70721, 79445, 68240, 54340, 95330, 76090, 113597, 115716, 90566, 75585, 63986, 88526, 69214, 84574, 76430, 80369, 21627, 55175, 71902, 39403, 109265, 104477, 74246, 60119, 74340, 59799, 105788, 29458, 45145, 77656, 97609, 68823, 56205, 77121, 79909, 42758, 77905, 62611, 65680]),
  (2872102, [30511, 81627, 45127, 78441, 55746, 74182, 84553, 79924, 94770, 94859, 58664, 55817, 72592, 85136, 84028, 81770, 57376, 88018, 66204, 101206, 60802, 50475, 99570, 56595, 67130, 97062, 71833, 70539, 81414, 102773, 55318, 0, 91787, 111463, 77671, 68842, 82593, 56396, 52219, 47069]),
  (2781469, [42424, 43104, 50775, 64876, 91471, 78500, 97094, 37808, 83110, 65022, 58295, 92781, 90692, 59980, 55458, 50973, 104317, 83090, 42496, 70624, 69903, 68071, 78754, 61547, 79457, 83482, 66354, 50875, 123489, 64766, 73773, 112938, 46315, 78753, 19830, 91388, 42489, 72668, 61921, 71806])
]
private def row3 : MatrixRow := [
  (2788344, [65989, 80662, 54247, 78621, 68368, 71381, 65876, 71173, 45085, 65459, 70638, 65797, 75338, 82973, 64866, 88954, 66533, 65701, 59614, 64586, 85979, 76803, 73789, 71546, 60609, 66485, 84735, 65867, 67303, 58349, 47423, 66107, 76550, 72547, 67547, 85806, 60970, 88296, 70266, 69506]),
  (2736807, [45135, 16790, 97778, 66829, 71867, 38233, 53582, 86305, 49134, 42815, 48468, 86771, 53373, 98072, 39689, 81446, 68967, 51516, 92661, 71983, 65223, 29602, 82814, 78301, 41525, 74929, 68932, 98883, 67993, 85413, 107648, 60694, 56681, 57012, 77074, 100488, 66635, 63699, 123199, 68648]),
  (2706207, [70610, 85305, 78938, 72995, 75846, 54827, 77461, 83396, 49811, 56448, 84615, 34167, 104135, 96231, 26739, 46789, 55049, 78407, 82049, 76335, 34881, 58298, 57369, 65765, 91327, 66725, 30840, 11248, 31649, 79766, 97430, 101731, 89839, 74186, 69283, 66386, 80352, 88769, 50102, 70108]),
  (2622247, [79958, 89428, 94885, 51466, 86172, 22440, 76347, 48347, 88082, 67410, 38721, 52142, 96137, 58329, 91492, 93395, 62351, 53337, 72563, 48986, 49168, 35930, 52177, 62100, 81964, 69099, 70149, 83338, 76703, 39947, 20109, 63453, 66091, 53435, 61602, 44934, 87999, 45446, 68424, 118191]),
  (2806853, [96852, 68936, 74696, 47727, 94365, 77115, 83638, 94998, 63087, 56946, 64369, 55134, 54351, 47176, 85585, 76073, 52920, 95704, 41176, 86823, 115059, 72158, 30224, 69522, 70802, 80392, 21412, 92879, 69534, 54154, 64064, 92415, 48981, 83354, 80502, 81126, 102045, 64398, 79858, 16303]),
  (2876541, [56533, 87952, 72053, 66936, 36479, 85155, 78052, 98227, 126985, 84659, 78660, 67128, 75862, 70000, 61110, 77772, 68201, 15339, 66934, 49582, 42135, 112432, 97095, 89727, 81978, 91101, 54037, 121140, 39509, 44923, 71025, 95355, 62030, 64353, 77875, 76539, 40860, 73657, 60393, 56758]),
  (2778485, [85151, 47911, 69295, 59870, 96507, 80420, 34711, 38503, 79220, 76892, 42847, 63261, 30548, 51435, 100324, 48738, 51420, 47580, 107767, 64418, 97010, 69520, 90709, 109761, 75168, 72682, 65344, 57519, 72764, 90855, 73063, 80591, 111716, 44713, 55151, 63642, 59701, 107208, 36061, 68489]),
  (2834389, [83486, 104432, 38065, 41204, 90873, 79455, 55525, 81520, 88022, 57469, 110129, 98601, 47420, 66829, 39700, 45718, 52118, 45287, 69653, 82431, 100170, 88901, 102453, 38757, 76208, 47963, 85700, 54716, 78773, 74224, 79908, 62334, 64766, 50260, 64095, 86658, 110110, 15339, 77187, 97930]),
  (2822703, [66882, 29945, 30024, 75211, 91741, 77788, 78649, 60811, 71733, 71654, 68579, 105059, 94600, 68645, 58029, 69142, 84305, 87616, 39327, 80573, 42695, 85841, 70389, 92287, 54664, 101813, 53959, 52001, 121672, 101390, 57645, 105732, 47474, 79249, 46346, 72173, 36311, 45982, 53659, 91108]),
  (2770352, [62126, 56846, 88098, 59497, 78650, 94666, 37360, 41926, 50583, 71151, 49427, 52355, 37581, 30790, 110703, 59894, 39376, 69894, 110782, 50531, 89334, 86493, 116791, 98454, 73196, 76974, 56650, 55626, 73123, 104825, 66699, 73802, 104457, 58188, 71182, 60587, 54921, 77126, 48649, 71039]),
  (2899096, [68492, 78025, 72745, 64322, 48285, 76575, 77553, 85349, 118329, 88134, 71889, 77543, 84438, 54257, 79687, 84205, 84465, 29024, 70922, 79070, 40573, 120238, 100927, 58076, 73951, 67057, 60248, 111488, 25489, 54372, 76771, 98938, 61493, 50725, 67771, 90010, 39805, 87822, 68085, 51948]),
  (3082584, [54925, 76456, 52306, 78204, 76373, 72124, 79056, 86862, 102424, 84875, 64783, 48472, 76761, 97908, 95145, 60134, 80574, 94269, 57986, 97760, 50658, 51565, 91551, 62102, 78578, 98737, 105597, 104383, 72307, 115019, 62810, 16782, 98866, 109250, 74830, 69536, 96541, 80167, 52296, 53612])
]
private def row4 : MatrixRow := [
  (2819390, [82495, 61235, 63202, 66857, 55991, 51380, 69578, 69621, 65731, 57287, 83367, 75067, 78939, 70646, 61797, 82454, 72508, 90971, 65358, 65262, 89775, 77817, 76633, 75288, 61208, 76810, 87710, 68545, 51489, 61594, 64447, 67509, 75792, 70600, 62542, 69916, 74284, 86514, 57805, 73366]),
  (2960997, [71773, 77615, 87105, 68347, 56960, 70888, 78917, 60242, 53476, 99519, 124378, 88567, 95608, 59094, 101907, 86793, 65470, 62934, 77009, 63265, 42499, 87220, 31512, 88946, 70065, 80960, 90590, 50204, 114469, 61353, 104576, 44272, 77017, 39995, 79809, 64762, 85846, 76332, 82742, 37961]),
  (2851805, [101292, 100092, 73302, 96422, 61759, 61861, 59671, 65353, 81958, 91200, 52699, 71832, 48500, 69986, 90106, 47588, 100821, 101330, 31097, 53528, 72538, 55620, 81495, 81818, 77776, 43762, 86267, 37053, 53489, 88843, 77649, 67597, 46914, 59581, 109006, 64194, 35230, 73684, 111454, 67438]),
  (2960276, [68238, 75066, 77793, 71391, 60399, 61054, 95519, 71438, 62621, 94101, 108238, 90737, 80722, 59821, 81473, 87373, 87412, 45320, 95209, 54140, 57033, 94865, 13816, 96318, 71949, 70424, 94652, 54104, 119223, 64325, 93838, 43942, 94786, 50011, 82763, 63273, 81739, 75028, 74656, 35466]),
  (3040482, [92005, 76365, 89110, 92360, 89329, 109617, 78901, 60318, 46426, 54065, 83468, 80749, 64059, 84920, 63520, 63643, 69955, 73255, 88934, 89270, 69945, 74409, 44912, 35094, 100549, 84819, 84040, 118988, 69980, 77833, 81684, 45058, 67973, 94283, 79112, 36298, 34936, 99367, 68699, 122234]),
  (2901293, [90975, 46199, 80149, 74374, 85331, 93347, 95969, 83542, 64726, 56899, 74001, 43342, 62132, 50451, 74874, 82729, 64876, 85792, 34626, 95772, 113771, 69512, 46397, 80872, 81802, 45349, 22481, 100765, 82981, 81008, 55178, 94260, 53875, 64565, 101613, 71639, 116475, 74017, 67835, 36792]),
  (2833600, [55932, 24011, 71632, 58128, 67816, 70158, 67570, 74625, 55921, 72350, 52085, 91915, 75987, 86390, 56893, 76228, 69536, 54323, 94438, 69002, 75408, 26608, 71980, 94713, 43144, 80015, 52094, 96158, 46104, 72799, 106027, 60601, 57756, 65529, 64744, 108101, 78335, 72757, 137674, 78113]),
  (2636077, [37010, 88129, 60095, 90304, 54456, 63440, 88048, 94869, 55954, 58210, 81476, 19941, 78613, 63229, 55701, 51675, 55260, 84728, 101050, 90761, 36864, 56056, 53381, 60898, 73266, 69616, 35874, 13940, 32303, 73563, 95437, 92524, 83294, 62020, 68324, 74181, 72804, 70847, 52842, 85094]),
  (2753137, [49795, 36122, 45097, 57121, 89261, 89251, 95655, 59134, 77754, 55790, 46636, 75356, 96309, 52321, 57002, 65321, 99283, 83397, 47907, 77545, 63344, 80147, 73374, 72222, 46871, 91246, 79661, 44284, 126400, 85444, 71029, 104430, 41240, 81893, 40675, 63929, 36826, 52775, 56734, 84556]),
  (2971984, [43591, 75765, 57055, 66681, 66831, 71451, 66067, 75701, 102093, 104965, 52363, 46646, 80821, 99819, 83954, 56675, 67979, 91663, 49257, 87180, 61957, 51554, 85882, 54482, 74729, 94941, 87051, 91395, 82540, 90216, 76301, 21555, 103032, 119979, 76866, 92010, 95202, 71871, 46069, 47795]),
  (2882170, [72960, 79917, 69581, 79051, 50113, 87672, 68843, 91462, 120324, 71955, 82445, 78694, 81265, 72028, 84553, 88286, 72197, 10764, 52586, 57953, 36049, 108235, 106482, 65789, 66195, 80122, 51053, 107001, 32189, 49810, 77148, 104833, 66585, 61660, 79180, 79559, 43165, 84389, 57705, 52372])
]
private def row5 : MatrixRow := [
  (2880179, [70532, 73047, 66942, 71692, 62229, 54047, 78110, 72010, 61758, 69173, 87160, 77554, 68262, 68629, 65401, 92512, 68911, 91460, 62959, 71051, 86235, 80259, 83923, 81280, 61572, 68493, 84312, 66844, 54283, 64684, 54595, 72089, 79724, 73971, 55060, 71257, 69444, 85087, 74673, 78955]),
  (2899711, [49779, 81797, 85314, 77687, 66306, 70678, 65123, 62843, 63973, 96421, 116605, 77468, 81087, 55635, 79691, 72905, 69816, 69612, 89658, 50153, 33407, 101403, 25264, 91190, 66171, 68568, 95413, 64926, 118762, 63262, 85575, 49564, 69619, 49813, 69252, 60490, 87994, 90564, 96196, 29727]),
  (2773889, [101826, 97511, 78088, 97492, 36350, 56883, 63427, 76890, 78629, 75668, 35311, 83774, 55588, 69964, 89421, 32884, 117643, 91210, 41400, 51026, 83636, 60763, 79767, 75564, 80707, 38497, 78383, 38120, 59349, 77357, 90096, 54508, 36700, 64111, 91119, 54084, 52737, 68456, 92007, 66943]),
  (2783668, [76974, 81974, 99712, 62370, 58489, 50268, 59632, 49748, 92864, 66988, 42574, 66473, 98219, 57180, 83822, 109022, 78073, 63018, 81082, 46658, 52176, 40377, 56343, 47063, 86617, 63878, 56626, 72204, 87166, 53776, 13121, 80761, 73119, 58528, 85499, 79242, 113112, 55368, 68199, 115353]),
  (2973747, [94922, 72348, 88761, 81536, 67810, 116030, 81756, 55038, 60957, 74199, 74538, 98617, 70973, 70398, 46573, 58740, 65765, 86778, 99249, 102190, 78586, 64280, 42040, 47983, 95178, 62876, 62055, 105900, 72438, 45040, 80996, 40330, 76037, 95568, 73203, 56005, 29537, 89962, 73032, 115523]),
  (2800974, [85127, 58601, 73910, 91921, 82938, 74434, 84151, 106335, 49809, 51151, 72638, 34097, 46491, 30316, 89923, 68185, 42606, 88571, 37599, 84537, 105586, 72182, 49501, 68885, 83175, 82583, 29142, 105001, 82772, 66350, 58958, 88055, 63629, 72603, 81732, 77950, 91199, 53541, 81525, 33265]),
  (2715868, [44420, 28588, 65769, 53418, 64977, 41504, 67961, 59391, 65695, 61830, 52911, 77139, 53392, 95600, 61524, 86376, 61323, 51769, 94082, 75555, 65884, 32941, 72647, 64396, 62768, 66301, 72408, 100759, 57463, 87814, 113201, 73612, 46557, 61747, 44074, 99830, 67572, 71831, 134568, 56271]),
  (2774331, [87529, 101619, 40605, 32518, 92035, 74962, 43244, 72572, 84555, 58878, 101346, 83451, 44343, 75812, 34384, 43474, 63577, 51218, 74809, 88966, 94228, 93064, 84191, 47020, 68651, 63098, 87699, 58461, 80069, 66112, 69535, 56739, 64139, 41560, 73002, 96870, 99720, 21429, 72319, 86528]),
  (2835235, [49458, 45033, 47846, 79662, 81070, 104782, 84101, 61764, 77984, 54329, 66141, 87161, 93824, 62720, 65269, 84782, 99617, 79834, 31918, 65320, 62494, 71546, 73283, 75492, 60016, 89299, 62407, 47760, 127585, 98840, 75082, 102235, 48169, 75251, 33905, 80757, 35545, 50832, 48801, 93321]),
  (3019514, [53524, 81506, 50338, 68364, 75752, 75563, 90862, 83602, 97047, 104136, 47939, 47763, 81325, 94285, 78318, 66704, 73327, 88605, 65275, 89948, 57419, 45604, 103370, 54825, 68481, 83133, 93071, 83605, 85419, 92840, 59628, 18198, 99234, 118717, 89231, 87755, 89292, 85121, 54488, 35900])
]
private def row6 : MatrixRow := [
  (2841691, [68392, 63485, 66571, 78705, 59222, 60602, 73381, 76199, 67577, 66282, 83246, 68193, 71231, 74471, 57260, 91245, 74435, 84702, 67347, 61683, 93909, 79494, 69417, 75711, 62575, 72916, 87809, 68807, 51280, 69122, 53925, 66991, 79418, 64197, 55988, 74427, 68639, 88228, 66003, 78606]),
  (2712590, [99676, 86877, 70510, 89069, 46578, 54258, 61640, 60652, 74078, 87627, 64295, 77487, 60406, 81421, 98558, 35118, 100326, 98783, 24313, 52708, 79988, 55562, 77666, 80541, 78024, 49024, 68947, 41247, 54062, 80144, 83249, 47977, 36509, 41177, 101120, 58751, 33693, 61131, 89691, 69707]),
  (2821595, [65660, 82025, 72132, 70637, 71994, 74145, 96438, 112469, 59950, 64663, 79846, 46604, 95794, 89962, 63425, 31260, 55654, 79322, 103001, 101357, 41995, 52816, 50972, 84746, 66001, 64695, 32381, 11947, 35360, 68430, 83794, 99397, 83259, 71552, 58767, 73659, 82311, 88165, 65542, 89468]),
  (2700880, [72446, 83844, 105674, 62289, 75340, 46558, 61793, 62855, 84847, 59802, 45545, 52998, 91879, 40707, 103875, 107088, 71000, 66491, 89442, 43190, 49887, 39445, 65189, 43327, 86612, 75118, 60585, 60737, 74982, 56893, 20151, 59594, 69597, 65102, 61416, 66805, 92568, 37395, 78044, 109770]),
  (2861374, [88080, 72550, 94814, 78491, 73283, 90746, 80291, 43487, 54389, 61813, 88518, 93568, 53805, 76910, 57577, 60499, 66605, 81813, 99290, 94933, 66346, 66137, 50597, 16787, 104559, 57409, 62609, 107448, 71284, 50827, 79817, 53220, 67949, 98912, 60338, 63982, 18923, 96400, 64879, 91489]),
  (2833294, [100790, 59703, 65019, 83203, 103032, 76121, 90990, 97385, 41570, 42148, 54087, 43415, 56211, 54112, 90542, 75539, 63518, 71326, 51166, 78460, 110711, 84153, 34155, 63171, 85395, 78082, 41629, 107743, 75239, 79726, 61826, 81809, 43017, 64537, 87899, 73406, 102740, 71693, 61171, 26855]),
  (2707302, [68662, 57599, 78176, 36873, 80637, 99447, 30588, 25895, 69673, 77830, 38685, 66907, 44156, 51944, 100432, 57185, 36604, 55542, 91722, 62453, 95753, 78630, 91370, 109588, 71255, 58434, 67133, 56496, 65089, 92886, 73604, 72956, 108548, 54359, 64277, 57090, 64120, 95020, 34903, 64781]),
  (2907446, [85934, 96595, 36050, 45884, 91160, 84911, 53887, 88405, 84096, 64861, 107975, 95992, 59821, 70357, 35854, 31847, 57612, 45386, 75362, 67160, 98619, 84042, 96261, 35981, 82630, 57243, 94178, 63847, 81908, 85454, 62645, 75098, 81128, 51185, 73884, 85034, 106371, 30440, 89602, 92747]),
  (2732951, [40309, 26453, 47418, 72056, 86389, 92396, 79490, 48394, 78258, 59634, 51722, 81267, 91323, 52965, 48304, 59217, 97898, 80223, 38717, 64873, 60398, 87135, 67571, 76734, 78538, 102337, 74786, 43905, 114945, 85282, 59693, 107170, 42794, 89999, 41108, 75010, 39735, 50482, 57313, 80710])
]
private def row7 : MatrixRow := [
  (2847757, [66676, 68294, 68574, 71592, 55531, 62717, 70694, 69304, 68726, 55393, 78847, 64127, 75331, 82663, 66632, 87265, 63959, 85948, 66340, 63941, 90868, 90047, 76287, 78934, 61196, 70680, 88219, 64985, 60371, 60579, 55768, 65844, 70118, 73129, 58521, 74388, 72095, 93188, 73270, 76716]),
  (2757653, [85377, 57899, 82939, 65989, 100311, 76941, 93480, 85429, 63667, 64792, 68455, 44256, 58530, 44746, 71986, 75700, 57353, 84699, 37758, 77895, 109095, 70786, 39975, 48819, 92372, 49243, 32804, 107066, 68326, 78927, 57608, 83252, 48383, 65121, 59640, 91122, 91493, 81597, 77258, 6564]),
  (2774772, [63080, 22988, 66331, 61670, 66842, 55975, 47244, 79817, 40102, 47883, 48247, 63267, 60598, 112587, 58250, 93901, 82226, 39168, 88931, 67102, 67083, 43774, 64228, 78268, 57166, 78483, 71279, 101123, 58193, 100599, 111975, 66449, 61434, 64421, 72170, 86350, 72214, 54366, 121195, 77793]),
  (2789381, [51678, 82154, 65385, 69775, 55848, 73383, 100857, 74649, 49766, 68612, 74016, 40700, 91772, 95538, 47894, 58472, 57765, 88529, 86798, 96566, 37547, 60144, 65440, 74148, 95172, 50056, 38589, 18341, 35630, 80862, 93909, 111771, 86087, 61438, 80812, 56810, 101927, 78903, 52234, 79404]),
  (2705438, [78769, 86805, 86403, 56317, 82662, 44178, 67195, 65184, 84331, 62121, 49925, 75633, 123284, 55131, 103331, 71668, 69596, 61512, 78109, 46948, 47164, 32000, 45362, 73616, 64937, 61925, 54011, 88430, 65898, 47324, 10651, 62280, 78649, 61501, 56835, 71295, 88888, 51163, 76500, 117907]),
  (2959636, [49459, 76115, 51979, 80383, 68039, 72082, 82954, 93005, 101932, 100493, 50397, 57656, 70336, 102765, 72718, 59945, 66638, 87156, 65118, 93227, 55983, 40084, 104000, 63168, 65722, 102705, 87046, 86381, 87228, 88162, 49901, 12456, 97757, 114579, 78141, 71163, 93208, 67149, 53278, 39128]),
  (2898339, [77338, 70990, 78142, 66777, 51913, 84734, 74110, 93952, 112464, 91701, 74924, 63330, 87982, 70605, 80691, 86195, 89523, 12845, 65007, 72491, 46635, 115251, 110947, 60383, 55913, 82220, 51359, 96994, 31606, 45081, 75022, 98885, 69442, 56453, 93460, 77713, 41406, 73511, 51841, 58503]),
  (2669385, [72980, 73116, 67769, 49794, 88372, 89175, 17440, 28759, 57898, 75487, 28553, 61915, 40225, 43054, 87527, 46775, 49987, 59974, 98444, 74237, 87606, 73048, 88420, 101626, 57442, 70239, 79628, 69526, 68850, 86750, 76787, 78178, 105562, 35953, 59840, 66609, 64263, 95541, 31532, 60504])
]
private def row8 : MatrixRow := [
  (2840188, [77821, 71379, 68322, 70800, 50019, 56864, 77820, 63133, 65314, 76179, 83656, 63724, 74908, 74500, 68407, 90292, 59647, 90189, 76035, 71038, 87768, 81770, 78111, 74538, 43406, 64588, 80696, 74810, 63782, 73371, 64643, 72174, 64017, 70099, 54535, 69977, 65614, 78710, 68740, 78792]),
  (2945501, [62574, 79410, 107958, 72497, 67603, 54171, 50774, 77521, 45925, 100848, 118204, 74600, 82505, 63232, 77303, 69802, 97725, 56608, 84159, 67674, 49533, 88819, 28482, 91012, 67973, 76396, 107147, 63820, 123484, 50145, 101201, 62380, 83820, 58942, 64628, 60873, 87414, 69735, 67497, 31107]),
  (2732373, [91048, 101664, 74033, 86172, 34021, 66860, 54146, 81092, 81638, 79702, 35512, 92397, 42251, 81177, 94380, 43319, 106165, 101406, 34543, 36622, 77987, 58950, 69950, 82112, 75742, 29268, 68398, 45859, 60299, 78714, 87877, 61829, 43944, 68054, 92887, 50750, 49271, 64502, 81225, 66607]),
  (2793011, [111699, 74754, 58387, 89816, 51116, 62097, 48522, 88500, 80511, 84716, 53927, 79091, 61833, 90337, 90171, 49980, 113251, 99748, 47418, 52233, 85068, 62441, 77021, 99293, 95127, 38202, 61678, 37729, 57274, 65502, 70820, 50136, 53043, 70213, 84716, 37514, 36459, 55091, 107828, 59749]),
  (2914393, [83093, 54406, 102994, 99921, 76624, 118593, 78584, 48225, 60998, 62800, 76149, 94105, 49771, 82393, 61933, 66159, 44177, 90977, 90213, 91259, 65788, 69395, 45248, 16429, 96262, 77432, 92348, 96570, 65881, 38847, 87672, 52053, 67416, 83252, 85031, 54750, 37407, 85085, 61005, 103148]),
  (2855738, [97900, 74314, 58671, 92769, 104680, 79352, 88455, 88505, 58488, 45646, 57660, 41405, 55370, 67153, 90344, 78696, 48340, 69822, 44931, 99153, 121212, 81383, 38013, 63800, 69732, 65040, 24934, 99123, 87291, 66082, 52095, 93751, 55170, 75254, 78156, 77486, 96765, 70990, 82633, 15174]),
  (2738938, [28068, 11258, 79878, 62494, 76691, 41156, 57679, 69311, 69213, 42340, 60409, 91356, 53983, 97942, 48542, 76483, 69240, 56274, 87345, 65148, 72056, 27727, 66109, 86952, 41052, 80982, 64799, 97275, 50041, 81983, 106385, 66999, 64206, 60991, 91775, 91016, 73146, 63973, 128386, 78275])
]
private def row9 : MatrixRow := [
  (2906148, [69560, 77044, 66470, 86931, 64897, 65764, 72420, 71453, 66381, 67878, 82830, 70739, 63111, 81024, 65690, 91841, 71804, 81921, 62445, 67393, 86879, 83990, 74549, 78527, 55961, 71850, 85454, 66947, 57933, 68625, 58760, 72841, 70846, 71711, 50086, 70540, 82592, 89524, 71865, 89072]),
  (3050041, [61365, 80724, 84932, 65482, 84335, 69047, 74578, 79523, 53345, 111934, 125696, 75627, 89267, 49642, 84440, 87876, 85507, 67736, 89912, 46128, 48349, 94403, 36953, 91687, 73263, 63876, 96298, 61092, 121548, 63539, 99107, 54093, 83215, 64288, 76879, 57496, 80807, 77977, 97117, 40958]),
  (2736825, [88127, 85299, 68386, 102299, 43040, 55427, 65164, 66391, 80867, 86932, 46145, 79356, 56695, 75131, 94521, 32333, 101081, 88425, 44425, 57156, 85669, 64463, 79816, 85341, 89884, 48292, 83213, 31989, 48591, 71882, 75651, 53725, 29970, 62744, 99511, 44043, 44706, 56138, 103551, 60446]),
  (2680070, [72027, 83234, 94877, 62228, 86141, 33184, 62751, 49760, 100235, 55814, 50984, 60098, 97412, 70974, 109083, 96905, 68790, 55268, 84593, 50285, 50603, 41391, 47285, 54588, 84625, 69508, 58138, 76833, 74127, 46925, 7467, 73074, 72404, 55101, 63321, 53814, 88264, 37074, 73567, 107318]),
  (2964002, [81664, 63006, 98814, 76705, 64038, 105259, 84577, 54599, 61615, 64423, 78528, 95890, 47220, 88920, 63470, 60260, 60831, 99284, 109682, 94070, 71927, 75983, 39134, 29084, 83946, 53453, 80196, 110071, 72913, 59118, 79164, 71966, 71150, 102736, 92523, 48383, 28239, 76250, 52281, 112630]),
  (2851506, [103311, 72710, 79048, 77763, 86427, 95145, 100524, 80071, 53181, 52339, 75632, 50664, 67753, 38195, 85779, 76141, 62313, 81855, 43073, 77902, 116784, 62434, 40455, 64201, 64158, 63515, 32788, 107262, 64320, 86850, 67382, 89384, 50479, 76590, 75049, 73255, 106573, 60479, 70976, 18746])
]
private def row10 : MatrixRow := [
  (2857707, [72835, 59887, 68104, 75786, 53671, 48124, 69866, 79397, 63233, 73143, 84193, 71328, 67137, 75251, 63105, 85438, 74774, 88187, 73421, 69859, 88316, 87918, 75628, 73305, 57812, 77983, 81674, 71041, 60090, 75952, 55598, 69813, 65995, 71668, 56995, 64698, 75001, 84255, 62988, 84238]),
  (2952799, [65845, 80412, 95724, 63006, 63382, 64644, 80419, 66566, 59930, 98238, 115471, 59600, 90762, 52877, 92011, 90022, 85350, 57897, 87992, 71810, 45786, 90940, 39419, 96387, 60586, 62801, 98941, 60467, 123791, 45618, 109368, 48580, 65654, 56162, 70102, 54187, 85694, 77738, 79885, 38735]),
  (2750596, [51877, 99627, 73400, 77413, 73480, 69869, 81970, 97445, 55968, 51600, 87985, 33382, 91193, 99508, 46423, 54507, 48484, 88538, 96384, 81473, 35364, 43602, 52630, 71340, 81699, 63011, 49280, 15506, 41546, 87089, 88227, 114078, 74370, 59869, 67095, 62925, 72901, 84891, 52245, 72402]),
  (2600139, [89765, 76197, 101832, 78816, 80630, 50467, 70541, 35448, 92137, 69427, 48157, 56866, 90142, 50919, 87475, 87936, 77179, 57761, 85467, 35357, 40727, 32045, 54598, 49818, 56036, 60321, 63200, 71587, 62036, 50908, 9038, 68413, 67583, 68012, 54388, 53595, 106134, 36326, 71612, 101243]),
  (2918079, [77643, 66326, 86223, 89065, 72197, 105050, 76532, 49093, 46886, 71616, 78420, 83635, 67568, 86160, 52932, 64678, 65514, 87088, 101960, 107002, 77184, 79089, 46540, 30462, 95045, 64995, 63399, 105086, 76054, 36557, 72905, 50254, 79048, 91155, 95433, 49979, 10947, 78090, 72734, 107535])
]
private def row11 : MatrixRow := [
  (2899664, [75125, 76461, 72427, 81612, 61091, 54719, 62869, 72832, 60244, 68018, 77874, 68953, 75576, 76006, 64863, 87971, 75532, 80568, 64986, 79096, 92724, 82261, 79435, 65554, 50820, 75056, 89563, 71105, 61881, 77657, 60517, 76021, 77329, 63662, 57329, 64533, 74855, 89088, 70162, 83289]),
  (2774079, [55459, 40727, 74407, 69081, 63380, 55133, 72242, 46983, 56327, 59031, 58697, 73991, 58001, 106930, 47250, 86202, 72282, 47746, 89543, 44002, 74609, 28882, 78021, 76748, 37068, 77867, 54694, 108205, 58035, 86075, 121130, 77364, 67302, 65661, 70204, 94684, 71360, 52227, 129724, 66805]),
  (2644569, [55553, 98867, 73635, 75124, 75988, 56789, 85219, 87094, 43283, 60029, 78949, 20239, 80341, 82493, 25473, 41089, 62721, 72085, 75390, 79716, 23071, 62432, 56804, 63119, 85981, 57284, 34367, 18417, 35675, 77602, 94648, 100622, 91273, 78495, 64415, 64581, 71844, 94744, 59643, 79475]),
  (2739055, [88435, 76785, 104691, 65766, 80026, 37825, 59261, 45065, 96935, 55928, 44783, 54898, 95102, 74623, 103425, 94367, 67979, 65761, 92789, 45277, 44488, 42449, 52019, 51786, 86521, 56298, 72179, 72019, 76707, 55834, 8091, 78342, 67391, 68665, 68404, 78995, 98613, 41086, 65109, 104338])
]
private def row12 : MatrixRow := [
  (2793210, [74850, 69393, 62367, 64057, 55118, 51672, 82616, 65201, 45624, 67467, 86327, 70784, 63884, 72464, 71311, 83953, 74454, 76133, 58094, 71478, 83794, 73075, 80060, 72630, 59902, 77183, 87027, 72350, 52187, 62691, 56614, 76424, 74777, 77043, 64680, 64254, 72530, 80623, 59995, 78124]),
  (2965061, [40946, 77261, 88755, 80676, 81255, 57550, 68280, 71727, 47154, 95872, 105233, 101558, 99040, 39843, 85095, 76711, 84489, 55615, 99205, 74207, 58613, 98440, 34630, 101001, 61657, 47408, 107172, 65181, 95085, 51274, 100113, 59160, 74570, 83722, 82438, 56275, 93693, 58828, 73755, 31574]),
  (2736468, [105569, 95355, 56743, 77472, 37818, 61771, 41201, 87816, 77168, 56031, 28456, 108018, 45781, 76021, 88666, 55991, 99256, 101277, 31172, 47676, 63657, 73377, 68991, 72123, 88363, 49632, 62179, 34389, 59809, 65452, 91451, 60328, 67265, 82162, 81211, 43203, 54133, 73233, 108296, 57956])
]
private def row13 : MatrixRow := [
  (2795431, [72250, 71778, 60661, 62505, 60549, 64175, 62834, 70121, 63761, 61548, 86684, 75889, 55513, 71610, 60089, 94590, 76666, 88589, 62021, 63157, 81636, 67686, 74812, 74726, 59385, 83255, 80845, 67663, 54095, 48748, 67250, 74170, 71390, 79386, 60356, 69729, 78192, 82893, 64830, 69394]),
  (2847541, [72145, 61890, 106671, 71615, 56769, 50846, 63790, 91145, 37855, 98459, 121065, 88978, 87609, 38935, 65666, 73301, 73986, 41966, 77642, 73353, 38933, 75187, 51861, 98363, 54250, 42576, 100297, 67719, 122629, 70172, 80411, 59496, 75218, 80304, 64295, 49192, 81333, 77106, 73696, 30817])
]
private def row14 : MatrixRow := [
  (2866501, [62504, 77053, 72663, 81974, 68202, 62137, 69888, 64995, 47057, 79029, 76836, 68579, 68923, 76871, 58046, 88681, 80570, 78914, 62252, 59156, 86543, 86994, 81181, 73524, 67984, 82829, 77172, 67982, 53655, 58439, 58896, 68660, 76150, 71435, 58109, 73623, 85505, 81834, 72793, 78863])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private theorem packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 70614 (40 * (70614 * 70614))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 70614 (40 * (70614 * 70614)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private theorem packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 70614 (40 * (70614 * 70614))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 70614 (40 * (70614 * 70614)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private theorem packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 70614 (40 * (70614 * 70614))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 70614 (40 * (70614 * 70614)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x003beef : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x003beef : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V7 V8 V9 V10 V11 : ℝ)
    (hX : ∀ k, 0 ≤ X k) (hV : V = V7 + V8 + V9 + V10 + V11)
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
  have b2 : getDNat bK 2 = 20000 := by decide
  have c2 : getDNat wK 2 = 40000 := by decide
  have b3 : getDNat bK 3 = 20000 := by decide
  have c3 : getDNat wK 3 = 40000 := by decide
  have b4 : getDNat bK 4 = 20000 := by decide
  have c4 : getDNat wK 4 = 40000 := by decide
  have b5 : getDNat bK 5 = 20000 := by decide
  have c5 : getDNat wK 5 = 40000 := by decide
  have b6 : getDNat bK 6 = 20000 := by decide
  have c6 : getDNat wK 6 = 40000 := by decide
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
  linarith [hX 0, hX 1, hX 2, hX 3, hX 4, hX 5, hX 6]

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x003beef : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x003beef : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x003beef : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x003beef : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 70614 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with (((he | he) | he) | he) | he
    · exact shiftHits_mem points E7 I7 10 w7 index7 e he
    · exact shiftHits_mem points E8 I8 11 w8 index8 e he
    · exact shiftHits_mem points E9 I9 12 w9 index9 e he
    · exact shiftHits_mem points E10 I10 13 w10 index10 e he
    · exact shiftHits_mem points E11 I11 14 w11 index11 e he
  have s7 := shiftHits_le points E7 I7 10 A7 B7 w7 _ hvalid (by decide) index7 lengths7 dominant7 ψ hsupport
  have s8 := shiftHits_le points E8 I8 11 A8 B8 w8 _ hvalid (by decide) index8 lengths8 dominant8 ψ hsupport
  have s9 := shiftHits_le points E9 I9 12 A9 B9 w9 _ hvalid (by decide) index9 lengths9 dominant9 ψ hsupport
  have s10 := shiftHits_le points E10 I10 13 A10 B10 w10 _ hvalid (by decide) index10 lengths10 dominant10 ψ hsupport
  have s11 := shiftHits_le points E11 I11 14 A11 B11 w11 _ hvalid (by decide) index11 lengths11 dominant11 ψ hsupport
  refine combine (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask03BEEF

namespace Mask03BEF7

private def points : List Nat := [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 40000, 40000, 40000, 40000, 40000, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 20000, 20000, 20000, 20000, 20000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 2, 5, 6, 7, 15, 16, 17]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (4, 12), (5, 13), (6, 14), (12, 0), (13, 1), (14, 2)]
private def A7 : List (List Int) := [
  [], [], [-891, -1725], [-378, 2056],
  [-8315, -19274, -6057], [-12856, 7080, 18207, -7550, 2608], [], [4037, -2556],
  [-5958, 8579, 5503], [], [338, 1464], [],
  [-7094, -15737, -5138], [-12115, 7880, 19336, -8478, 4360], [10470, 13751, 10338], [-5903, 4532],
  [-4263, 5662, 3695], [-662, 427], [], [],
  [], [-14307, 7912, 20409, -8295, 2994], [12576, 15990, 11757], [-262, 602],
  [-5983, 8441, 5409], [-680, 481], [], [],
  [], [], [], [],
  [28, 4650], [], [-1664, 8159], [-6080, -10944, -10127],
  [], [], [], [],
  [597, -2048], [], [-1177, 5219], [-3820, -6963, -6263],
  [7542, -1623], [], [], [],
  [], [], [], [-6482, -12076, -10902],
  [4610, -971], [], [], [],
  [], [], [], [],
  [378, 113], [-3694, -8749, -2748], [-17840, 7421, 20753, -8100, -348], [],
  [], [], [], [],
  [], [], [746, 1083, 1692, -980, 2156], [7216, 9655, 7365],
  [], [], [], [],
  [], [], [], [],
  [930, -450]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [], [-16352, 8768, 4882, 7031, -12352, -17580], [23857, -6554, -11246, -5344],
  [8157, -2773], [-22905, 2677, 17787, -9808, -6182, -12040], [], [],
  [], [], [], [10833, 131, -12698, -15525],
  [-15702, 8747, 4297, 6272, -11598, -16676], [16737, -4190, -7395, -3833], [3883, 20459, 17267], [-18835, 5341, 18482, -10689, -3890, 8348],
  [], [], [], [],
  [1678, -6137], [11673, 1662, -14307, -17967], [-16472, 8760, 4334, 6132, -12967, -15595], [-11197, 8141, -8804],
  [-2319, -4293], [], [], [],
  [], [], [], [],
  [6020, -6738], [-13837, 9657, -10195], [-1940, -4217], [-20040, 2972, 15874, -14156, -2723, 1805],
  [], [], [], [],
  [], [], [3536, -4062], [-11019, 7751, -7684],
  [3356, 18444, 15840], [-19442, 4919, 18728, -6624, -6185, -1460], [], [],
  [], [], [], [],
  [], [-14362, 8358, 4282, 6134, -9919, -17362], [18675, -4217, -8717, -4411], [5151, -1752],
  [], [], [], [],
  [], [], [13149, 3047, -16191, -20193], [-15137, 8339, 4144, 5838, -11377, -15177],
  [23755, -6086, -10894, -5420], [-17345, 6599, 21362, -7498, -4330, 7871], [], [],
  [], [], [], [1061, -4762],
  [8410, 2680, -10868, -13906], [-15239, 7915, 4547, 6390, -12129, -16929], [3303, 17290, 14527], [-22364, 1532, 13146, -13922, -4495, -5047],
  []]
private def w7 : List Nat := [45000, 63622, 83221, 106323, 92051, 89463, 76041, 80501, 109318, 0, 44887, 73802, 102590, 66882, 98269, 91248, 77131, 101615, 0, 0, 45000, 81917, 91316, 107950, 111159, 86638, 79210, 0, 0, 0, 45000, 76325, 88801, 83404, 73928, 105843, 0, 0, 0, 0, 44772, 78140, 95469, 79398, 97553, 0, 0, 0, 0, 0, 45000, 103183, 81419, 80495, 0, 0, 0, 0, 0, 0, 44992, 68229, 50466, 0, 0, 0, 0, 0, 0, 0, 44488, 64280, 0, 0, 0, 0, 0, 0, 0, 0, 44946]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 6 = true := by decide
private theorem fast7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.fastRow E7 (SevenPointCertificate.resZ E7 A7 B7 w7)) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7 fast7

/-! Shift 11. -/
private def E8 : List Nat := [0, 1, 2, 4, 5, 6, 9, 15, 16]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (3, 8), (4, 13), (5, 14), (7, 12), (12, 1), (13, 2)]
private def A8 : List (List Int) := [
  [-2384, 1907], [-1673, -3672], [780, -899], [-1667, 207],
  [22163, -2005, -5810, -10869], [13341, -10161, -19302, 2106], [-14518, 10598], [1065, -6348],
  [-2586, -798], [], [818, -1156], [575, -2290],
  [3691, -2931], [12074, -9273, -17868, 2114], [-4957, -18511, -5452], [24509, -2264, -6505, -11884],
  [-1042, -197], [-2293, 1073], [], [],
  [715, -70], [70, 255], [-5483, -20797, -5991], [-5297, 22150],
  [14832, -11467, -21857, 2548], [-4096, 1468], [], [],
  [], [], [-266, 1212], [-19719, 14406],
  [19982, -1707, -5548, -9501], [-4492, 18480], [], [1598, -9786],
  [], [], [], [],
  [-323, -1758], [], [], [-572, 216],
  [502, 365], [], [], [],
  [], [], [], [502, 462],
  [-542, -403], [], [], [],
  [], [], [], [],
  [], [], [909, -383], [],
  [], [], [], [],
  [], [], [11976, -988, -3222, -5842], [14439, -11275, -21234, 2649],
  [], [], [], [],
  [], [], [], [],
  [-2471, -8847, -2464]]
private def B8 : List (List Int) := [
  [], [], [], [30555, -6331, 1715, -9607, -4448, -219],
  [], [], [], [-6783, 17206, -14092, -12091],
  [11709, 7276, 6850], [24991, -11122, -3591, -2086, 7636, -1984], [], [],
  [-10644, 16785, -135, -11838], [], [], [],
  [9745, -1773, 14637, 3531], [-5514, 15905, -17902, -4963], [-10386, 17374, 330, -11052], [30985, -5916, 827, -5385, -6855, -1137],
  [], [], [], [],
  [], [12579, 9523], [13540, -1794, 19744, 5370], [],
  [], [-15399, 26201, 133, -16832], [], [],
  [], [], [18429, 11739, 11147], [],
  [7506, -1279, -11794], [10725, -6419, -694], [306, -404], [-2730, -4860],
  [], [], [26446, -7170, 1828, -13990, 2881, 887], [],
  [], [-3851, -6937], [7610, -1160, -12522], [9998, -5995, -582],
  [-564, 3324], [30018, -7019, -1821, 1376, -6317, -2718], [], [-14718, 24696, -175, -16429],
  [], [], [6971, -4145, -588], [123, -1677],
  [-876, 4862], [6804, -1168, -11064], [], [],
  [], [], [], [],
  [], [], [], [-3838, 11720, -16935, 1319],
  [14956, 9386, 8955], [12263, -1719, 18778, 4658], [], [],
  [], [], [], [],
  [11706, -2675, 20573, 3386], [-4905, 14492, -19308, -1479], [11118, 8497], [33899, -9910, -947, -6213, -379, -1477],
  []]
private def w8 : List Nat := [44532, 77798, 93329, 65420, 77789, 83938, 100538, 83585, 107784, 0, 44899, 66069, 92128, 84388, 89346, 80388, 103702, 88254, 0, 0, 44973, 59648, 95060, 87253, 76991, 106606, 89739, 0, 0, 0, 44922, 88627, 93267, 93411, 89915, 115082, 0, 0, 0, 0, 44839, 69857, 72052, 97948, 91035, 0, 0, 0, 0, 0, 45000, 65153, 100378, 89546, 0, 0, 0, 0, 0, 0, 45000, 93617, 110159, 0, 0, 0, 0, 0, 0, 0, 35553, 15862, 0, 0, 0, 0, 0, 0, 0, 0, 40475]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 6 = true := by decide
private theorem fast8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.fastRow E8 (SevenPointCertificate.resZ E8 A8 B8 w8)) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8 fast8

/-! Shift 12. -/
private def E9 : List Nat := [0, 1, 4, 5, 9, 15, 17]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (3, 9), (4, 14), (7, 13), (12, 2), (14, 3)]
private def A9 : List (List Int) := [
  [-174, -146], [], [], [-21148, -7542, 5857],
  [-12334, -8238, -18176], [], [], [],
  [], [-1101, -1491], [], [-19721, -6954, 5334],
  [1316, -97], [], [], [],
  [], [-16319, -10904, -23997], [], [],
  [1683, -180], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [-9073, -3229, 2504], [], [], [],
  [], [], [], [],
  [-7700, -5153, -11381]]
private def B9 : List (List Int) := [
  [], [], [3823, -22652, -12079], [],
  [], [-1473, 26485], [-22304, 261], [4089, -27494, -13343],
  [], [23269, -12494], [], [],
  [-18788, -17614], [27325, 7501], [], [],
  [], [], [], [26903, 7767],
  [16282, -6260], [-5425, -5584], [7434, -9971], [],
  [], [4015, -27949, -13335], [], [],
  [6573, -8787], [], [-5672, -5808], [],
  [], [], [], [],
  [], [], [-1078, 21427], [-16537, -15587],
  [], [], [], [],
  [], [18491, -7024], [-20429, 238], [26893, -14295],
  []]
private def w9 : List Nat := [44997, 72466, 86318, 90046, 86460, 84818, 95123, 0, 45000, 84950, 112265, 96712, 86750, 79853, 0, 0, 45000, 71946, 116704, 80795, 104641, 0, 0, 0, 45000, 71245, 96986, 100437, 0, 0, 0, 0, 45000, 94178, 99129, 0, 0, 0, 0, 0, 40047, 73620, 0, 0, 0, 0, 0, 0, 34230]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 3 = true := by decide
private theorem fast9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.fastRow E9 (SevenPointCertificate.resZ E9 A9 B9 w9)) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9 fast9

/-! Shift 13. -/
private def E10 : List Nat := [0, 2, 4, 7, 9, 16, 17]
private def I10 : List (Nat × Nat) := [(0, 11), (2, 8), (3, 10), (6, 12), (7, 14), (13, 3), (14, 0)]
private def A10 : List (List Int) := [
  [], [], [2081, 305], [-734, -396],
  [7106, -7948, -16991], [-12957, 10801], [], [],
  [-1170, -399], [], [7507, -8689, -18001], [-69, -21233],
  [], [], [], [],
  [], [47, -24648], [2777, 20660], [],
  [-11603, 9547], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [-644, -719], [3093, 22886], [], [],
  [], [], [], [],
  [3304, -4058, -8084]]
private def B10 : List (List Int) := [
  [], [], [3539, 24542], [],
  [], [-5387, -27062], [-12080, 15720, -15427], [-23561, 10544, -760],
  [], [], [], [],
  [], [27256, -7902], [], [-28903, 11276, -3548],
  [], [], [], [-12524, 16945, -16200],
  [16635, 14913], [16672, 13695], [-3689, 5857], [],
  [], [], [], [],
  [], [11269, 9114], [-2815, 4379], [-30756, 12538, -2904],
  [], [], [], [],
  [], [], [-5579, -28423], [15776, 14344],
  [], [], [], [],
  [], [20105, -5878], [-11386, 15400, -14733], [3908, 27101],
  []]
private def w10 : List Nat := [45000, 86656, 89036, 96689, 99881, 67703, 88448, 0, 44922, 71244, 94809, 86954, 120000, 79733, 0, 0, 45000, 89623, 96916, 84678, 83754, 0, 0, 0, 45000, 64421, 78050, 98061, 0, 0, 0, 0, 45000, 97268, 90806, 0, 0, 0, 0, 0, 44953, 55845, 0, 0, 0, 0, 0, 0, 40362]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 3 = true := by decide
private theorem fast10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.fastRow E10 (SevenPointCertificate.resZ E10 A10 B10 w10)) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10 fast10

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 4, 6, 7, 15, 16, 17]
private def I11 : List (Nat × Nat) := [(1, 8), (2, 9), (3, 11), (5, 12), (6, 13), (12, 3), (13, 0), (14, 1)]
private def A11 : List (List Int) := [
  [], [-177, 3193], [], [-4460, -4197, 18570],
  [-16433, -8610, -3461], [1643, 1579], [3208, 4090], [-644, -2971],
  [], [], [], [-20095, -10537, -4117],
  [6943, 10688], [1615, 2576], [1604, 6994], [3906, 10758],
  [], [], [169, -2113], [1910, -24],
  [-11632, -21477], [1061, 2916], [], [1725, 1365],
  [], [], [], [],
  [], [], [-160, 890], [4952, 996],
  [], [], [], [],
  [], [-845, 3625], [1267, 306], [],
  [], [], [], [],
  [], [1679, -163], [-14312, -26492], [-2981, -2726, 11996],
  [], [], [], [],
  [], [], [-1300, -1998, 6048], [-9439, -4969, -2291],
  [], [], [], [],
  [], [], [], [2798, 4403]]
private def B11 : List (List Int) := [
  [], [], [-24205, 4167, 4362], [],
  [], [-11447, 196, 25942], [5975, -10991, 21513, -12306], [3407, 2469, -10531, 21326],
  [-13465, 11624, 17884, 17386], [], [], [],
  [], [1400, -19888], [-11591, 834, 25839], [5133, -11095, 21381, -11907],
  [], [-31392, 5073, 5918], [], [],
  [], [3838, 2777, -12880, 25381], [-8792, 2065], [1348, -20004],
  [-10721, 2814], [], [], [],
  [], [], [], [],
  [], [-12257, 2769], [], [-14783, 12773, 19539, 18901],
  [], [], [], [],
  [], [], [], [4151, 2927, -11717, 24500],
  [-9562, 2196], [], [], [],
  [], [], [], [4937, -9706, 18877, -10665],
  [3834, 2702, -11676, 23772], [-11365, 9784, 14912, 14245], [], [],
  [], [], [], [-9908, 782, 22037],
  [5473, -10689, 20797, -11938], [-34946, 5536, 6700], [-12622, 10891, 16452, 15638], []]
private def w11 : List Nat := [45000, 72560, 88886, 94738, 102189, 79537, 80110, 90365, 0, 45000, 67689, 93408, 103981, 99662, 77288, 76031, 0, 0, 44774, 119816, 90171, 77891, 115921, 99659, 0, 0, 0, 45000, 63964, 81833, 90525, 89502, 0, 0, 0, 0, 45000, 114494, 83742, 84038, 0, 0, 0, 0, 0, 44856, 42157, 47149, 0, 0, 0, 0, 0, 0, 42884, 74389, 0, 0, 0, 0, 0, 0, 0, 43638]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 4 = true := by decide
private theorem fast11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.fastRow E11 (SevenPointCertificate.resZ E11 A11 B11 w11)) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11 fast11

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2571092, [63514, 54247, 76868, 54778, 74645, 50345, 58420, 68102, 60883, 68531, 58879, 51991, 74232, 75798, 58507, 67150, 68340, 53224, 74965, 80192, 59665, 57331, 69868, 53599, 56257, 54488, 52176, 58564, 60874, 62747, 76743, 59913, 64997, 56419, 71622, 86064, 79017, 54529, 55681, 86927]),
  (2679758, [61655, 66390, 76644, 60168, 76210, 94161, 57494, 46428, 74620, 64490, 114998, 40757, 77197, 41178, 92751, 28274, 11421, 57966, 71272, 53984, 46509, 68792, 104447, 77404, 78577, 79117, 71727, 59160, 48079, 90500, 66481, 74368, 31717, 69397, 46886, 62022, 72719, 101318, 61392, 101088]),
  (2688435, [59785, 79242, 67915, 42332, 73481, 55526, 53636, 46820, 50569, 116695, 103420, 53248, 70146, 60483, 43414, 60773, 84945, 54116, 118272, 60704, 84050, 69796, 24116, 73127, 59555, 120188, 105244, 70070, 92884, 44091, 51106, 56009, 73572, 41299, 79261, 48552, 63535, 66122, 57522, 52814]),
  (2780769, [76690, 76395, 78904, 66775, 97450, 72221, 65262, 53054, 58942, 29905, 111167, 47840, 86955, 57137, 91133, 28975, 33180, 54771, 75761, 37640, 64544, 98887, 114236, 56631, 94012, 89075, 70241, 50652, 43733, 83082, 55081, 83542, 45200, 74024, 41312, 64279, 88991, 81103, 88361, 93626]),
  (2576416, [69116, 28488, 60821, 37224, 97800, 87562, 101497, 23515, 52667, 84167, 70460, 94751, 78300, 54223, 61829, 104404, 94029, 87705, 42425, 90830, 40349, 77025, 74282, 52739, 75528, 69204, 21238, 79352, 51426, 54887, 40334, 75183, 70781, 46447, 48942, 41278, 38497, 69184, 68831, 59096]),
  (2364737, [51878, 87235, 57370, 69205, 17463, 64491, 69926, 72252, 86259, 52531, 82570, 57242, 59463, 49205, 81274, 96182, 73087, 66815, 58614, 71311, 85804, 16654, 45683, 48263, 85672, 33887, 62046, 52718, 5738, 25016, 43055, 71893, 48304, 46737, 53291, 42965, 99490, 79578, 44736, 48834]),
  (2579623, [79732, 69040, 65183, 72857, 86540, 45665, 52158, 64317, 128880, 64333, 67916, 72846, 59951, 47459, 62007, 67040, 13681, 36554, 49610, 85466, 74491, 84631, 47079, 68584, 67287, 62873, 44255, 110482, 87415, 69900, 58007, 69955, 52156, 71923, 71506, 85135, 70605, 40103, 43050, 8951]),
  (2837492, [85206, 63637, 51723, 77798, 73997, 107661, 44664, 84258, 66687, 45771, 48173, 94891, 51403, 72625, 57507, 53140, 66088, 77092, 69209, 71721, 92691, 21298, 56146, 96567, 58216, 71752, 67767, 77942, 54614, 110332, 68537, 95339, 87111, 21588, 87008, 89332, 77111, 67690, 103782, 69418]),
  (2397195, [33291, 84230, 83176, 120168, 56816, 63019, 64092, 26690, 61862, 66187, 17352, 52631, 57548, 69793, 33795, 67456, 49056, 48143, 52204, 75509, 35692, 44996, 63536, 44319, 60355, 103293, 80934, 48413, 40503, 54796, 76320, 74660, 64927, 83979, 52264, 65155, 17287, 52067, 92401, 58280]),
  (2535501, [63663, 74202, 52503, 80303, 41222, 76515, 66148, 75155, 50945, 97561, 37050, 49532, 57801, 28468, 79841, 57623, 60919, 63060, 67978, 63533, 66604, 114811, 79367, 32782, 37499, 30069, 78586, 65991, 43316, 98337, 61891, 23985, 124880, 59762, 79457, 40328, 64138, 69836, 61980, 57860]),
  (2442253, [98900, 33302, 66818, 79885, 49727, 22551, 53477, 31292, 65812, 50215, 39191, 70127, 61896, 71010, 69378, 51612, 83987, 84803, 39396, 38569, 86196, 54483, 53379, 82224, 31279, 65761, 62331, 66364, 80514, 83133, 33114, 52031, 41082, 105679, 71329, 17785, 83417, 62515, 48834, 98855]),
  (2707933, [22177, 69977, 50547, 60221, 76932, 93460, 49982, 91358, 50941, 70371, 55011, 85124, 64487, 112911, 71781, 67880, 72922, 76599, 74166, 33885, 84366, 93982, 46012, 69458, 43536, 67634, 22940, 70350, 70160, 43145, 119179, 53209, 42851, 107403, 63944, 58469, 78995, 97563, 78519, 45486]),
  (2499138, [39229, 91117, 83449, 89913, 64768, 62807, 82563, 38478, 84690, 71548, 23892, 78044, 50820, 70328, 14225, 52131, 52218, 62613, 35846, 52002, 52906, 62815, 73030, 61734, 74762, 86929, 96645, 40182, 31210, 35066, 100537, 100543, 87025, 81432, 52364, 70707, 9815, 40055, 54292, 86408]),
  (2435135, [76961, 59832, 88973, 58843, 23403, 80043, 85135, 77582, 31378, 44730, 109720, 24791, 66341, 88054, 35858, 67759, 51279, 72056, 42510, 55236, 54180, 55839, 70420, 64224, 57155, 27018, 61702, 44198, 115703, 72425, 54425, 73828, 66875, 64690, 67579, 62481, 39347, 49925, 65557, 27080]),
  (2785667, [14877, 85247, 59337, 60500, 75408, 91714, 50019, 73581, 58232, 69189, 54660, 78939, 71101, 103209, 84189, 54176, 84803, 80382, 80432, 36876, 63918, 88841, 45712, 85885, 73167, 52862, 29426, 79643, 71299, 51365, 105972, 48966, 47156, 115143, 93776, 75247, 76764, 99170, 67929, 46555])
]
private def row1 : MatrixRow := [
  (2558529, [57184, 63207, 69867, 53481, 82687, 51096, 57370, 76590, 66167, 61144, 65126, 58733, 55152, 81297, 57933, 68272, 64323, 52320, 79722, 55329, 66856, 61260, 73016, 45391, 55887, 65929, 57496, 66929, 69308, 58247, 62360, 50500, 65914, 47880, 70230, 83944, 72127, 61429, 61340, 85486]),
  (2634124, [50915, 52794, 71721, 55909, 88882, 62302, 41828, 45668, 48593, 48464, 106611, 37676, 63304, 37075, 80731, 24430, 33312, 75125, 64284, 39080, 32227, 94491, 98207, 73660, 96898, 54335, 78972, 74166, 55361, 88203, 64694, 108469, 57031, 80993, 33166, 74415, 91388, 86636, 75066, 87042]),
  (2688509, [84252, 76762, 54994, 59250, 56779, 52337, 50012, 30734, 19384, 108535, 89471, 37212, 101560, 50998, 43698, 53907, 95017, 65397, 81480, 68638, 87509, 84017, 29511, 79256, 65114, 112348, 92510, 61910, 76747, 31773, 55633, 82373, 83696, 45056, 93209, 79370, 77999, 63481, 48748, 57832]),
  (2722674, [75363, 63838, 67168, 70867, 76993, 121788, 39313, 67618, 68421, 39197, 37459, 102246, 58836, 61531, 50386, 40960, 61287, 74080, 83284, 86414, 89392, 25587, 48102, 100412, 55364, 52802, 61221, 64948, 49141, 106443, 65832, 89023, 72632, 19032, 97883, 80633, 72077, 69816, 89924, 65361]),
  (2573651, [69855, 44764, 63640, 42682, 95430, 75449, 88481, 23232, 67098, 85290, 62082, 110614, 70555, 42380, 74257, 101996, 82659, 77887, 66160, 66563, 37280, 69985, 83986, 41723, 80515, 68154, 7217, 75286, 84153, 59454, 44531, 83018, 50173, 32243, 69740, 34322, 39696, 77994, 71477, 51630]),
  (2397177, [54056, 74337, 50926, 60782, 31327, 57388, 82755, 75609, 100220, 53683, 65304, 57377, 51561, 73245, 91783, 86569, 71122, 62544, 73886, 43349, 74530, 24456, 42122, 50059, 99312, 46025, 83286, 42892, 24040, 37047, 57506, 79829, 62361, 35701, 29550, 32879, 109556, 65357, 46954, 35892]),
  (2562072, [97381, 109481, 33366, 28438, 44910, 45217, 79069, 96985, 30613, 40401, 43897, 87503, 51954, 53367, 91029, 66717, 72411, 70618, 66209, 102706, 31046, 63487, 64553, 82391, 74086, 70700, 89915, 84914, 71362, 56270, 67791, 38409, 26340, 69613, 43601, 67172, 42763, 45577, 74664, 85146]),
  (2609295, [73369, 68347, 113309, 82176, 56152, 95597, 91152, 74974, 25758, 42636, 116880, 59547, 74356, 79963, 39864, 94512, 48245, 82108, 65829, 51604, 58709, 47373, 64028, 75087, 44198, 24607, 69257, 32609, 118411, 76384, 65544, 48780, 65363, 73822, 58425, 62574, 45482, 41459, 58247, 42558]),
  (2446890, [21170, 104111, 90249, 99253, 60273, 66338, 63062, 30701, 72765, 79525, 27855, 69622, 51573, 63515, 12393, 62792, 67534, 46982, 34299, 66325, 52772, 56594, 70212, 50078, 55830, 74176, 86315, 66096, 45520, 49827, 78524, 97193, 59651, 81524, 40962, 67945, 17110, 53736, 64307, 88181]),
  (2562642, [79654, 56042, 66203, 82918, 45485, 77274, 80282, 99998, 70824, 103018, 43962, 47060, 58424, 20884, 66449, 40906, 59191, 55002, 76767, 75571, 67140, 108378, 62517, 23145, 44531, 31500, 63459, 63018, 50607, 90122, 63932, 31915, 112750, 62878, 75710, 29941, 52679, 81156, 73791, 67559]),
  (2539483, [82309, 29716, 66154, 66299, 68188, 6533, 68397, 46691, 77229, 40236, 35792, 57151, 60617, 67710, 69349, 66976, 83200, 84296, 49316, 61689, 81317, 44455, 71685, 103289, 17640, 69997, 63224, 65748, 80769, 77107, 47045, 64230, 71571, 114732, 62412, 18793, 93855, 68272, 43843, 91651]),
  (2670767, [83964, 65225, 70976, 88570, 47019, 82733, 75487, 104597, 66334, 99979, 44111, 41090, 58970, 29066, 67364, 52288, 75163, 39907, 70284, 73408, 53147, 115249, 63292, 28256, 61037, 32951, 64607, 66560, 56064, 94126, 56747, 44997, 114236, 64451, 79949, 31944, 65802, 84705, 81346, 74766]),
  (2446146, [38156, 85844, 59733, 112556, 71068, 70418, 68423, 17434, 87280, 51537, 27600, 57723, 35803, 64715, 28598, 56309, 60269, 59519, 63494, 65778, 43200, 51479, 74632, 54110, 69746, 78840, 89894, 39199, 57067, 32399, 97098, 69789, 73827, 81937, 55660, 78502, 10376, 72418, 68999, 64717]),
  (2536098, [86499, 58451, 97957, 81091, 37362, 95000, 59935, 73424, 28843, 49195, 103427, 53012, 79935, 88982, 54376, 84291, 54687, 69570, 31476, 34532, 68787, 48059, 91569, 77176, 53425, 29307, 74800, 41596, 119806, 57874, 50427, 44755, 78237, 64165, 50110, 80201, 51916, 34510, 72329, 25004])
]
private def row2 : MatrixRow := [
  (2586952, [66599, 57560, 78221, 59624, 61309, 63411, 78922, 69202, 55182, 65060, 52239, 55261, 72568, 81964, 61112, 61505, 59649, 52842, 68956, 59576, 71752, 58311, 76541, 50807, 72933, 83442, 54606, 61354, 57176, 72748, 70056, 54671, 59706, 53649, 61523, 88748, 70071, 64639, 45461, 77996]),
  (2585795, [85742, 81981, 49950, 57732, 74612, 69188, 34751, 15724, 34990, 111898, 86917, 61092, 105865, 52896, 65959, 62133, 71036, 65666, 99709, 71511, 97234, 66390, 13415, 60637, 53850, 77092, 110557, 42450, 66991, 47949, 72818, 61846, 54682, 43294, 69471, 60310, 66090, 65975, 36102, 59290]),
  (2618840, [97739, 115268, 47146, 24512, 61232, 43715, 86460, 93798, 40054, 44871, 41270, 96385, 52677, 28665, 92480, 80014, 55309, 52850, 63404, 68991, 34800, 51801, 68908, 89672, 69548, 69137, 80970, 92478, 88340, 44175, 76349, 32580, 44273, 63936, 48295, 77292, 54692, 71482, 89617, 83655]),
  (2769290, [62428, 28077, 70237, 55487, 69560, 97763, 58084, 76475, 80362, 59250, 33215, 88647, 49081, 79699, 56247, 47186, 61332, 73454, 85588, 88598, 88427, 35884, 49060, 118946, 67010, 50936, 76378, 58684, 63689, 111122, 68960, 99623, 62229, 15258, 81706, 77213, 70628, 68726, 116507, 67534]),
  (2623188, [61369, 37145, 43742, 44773, 98983, 74334, 99194, 33957, 71808, 81021, 80036, 120611, 65291, 54974, 80171, 98626, 99747, 86056, 50673, 58488, 42642, 68071, 82002, 48906, 60921, 82240, 14954, 51915, 72195, 62164, 41151, 82998, 83943, 36990, 51849, 63890, 40927, 70640, 66757, 57034]),
  (2516971, [72124, 63368, 65298, 70407, 74804, 42402, 40427, 70560, 133940, 58315, 72998, 72323, 67044, 53446, 65858, 53542, 25307, 79523, 48942, 90198, 64980, 91393, 42316, 68156, 49096, 66860, 45040, 88662, 68184, 69472, 49874, 53098, 45368, 63413, 73680, 108644, 59432, 44998, 28220, 15259]),
  (2740917, [28575, 68314, 40844, 71227, 70268, 99396, 71030, 80380, 44778, 75637, 63156, 81355, 64857, 119988, 80238, 51336, 67811, 82146, 67794, 41142, 74425, 86783, 44914, 68313, 52084, 55751, 25784, 81377, 55752, 32441, 115124, 56931, 29279, 121328, 98476, 58739, 84263, 88292, 82610, 57979]),
  (2587480, [89621, 81115, 110075, 72903, 53209, 96626, 89612, 84673, 32410, 42023, 111067, 43200, 74071, 86842, 41229, 86239, 53684, 57605, 64886, 49774, 67846, 44426, 78775, 86615, 47668, 19929, 55827, 40679, 114173, 71446, 65288, 60868, 73948, 75225, 50009, 50314, 38529, 37526, 65153, 22372]),
  (2441391, [31279, 101004, 74346, 106398, 68099, 51906, 66984, 25869, 81537, 74245, 35324, 73633, 27131, 83726, 14244, 59131, 58467, 57605, 55917, 66661, 29794, 56718, 62704, 55713, 60307, 67934, 85944, 38562, 44683, 38012, 87084, 82887, 75070, 78561, 47035, 67032, 21675, 62323, 79540, 86307]),
  (2558921, [56608, 58903, 55721, 86772, 41769, 91307, 82130, 83430, 61102, 93728, 49110, 44090, 53565, 19127, 85426, 38707, 74355, 36641, 69760, 67795, 73421, 104369, 83079, 39699, 38923, 28606, 77773, 81745, 40914, 103773, 72162, 28227, 113798, 61771, 83306, 37666, 44824, 76418, 56896, 61505]),
  (2579988, [106823, 29348, 70321, 75098, 62092, 13423, 53770, 54910, 67856, 35082, 39262, 59920, 70590, 71019, 80866, 63502, 87280, 76498, 35565, 64843, 88826, 50883, 66461, 86372, 22574, 87155, 68640, 61038, 64579, 78259, 42726, 75595, 57979, 116387, 77193, 15341, 90628, 71209, 45958, 94117]),
  (2687249, [78085, 75980, 51830, 99226, 38469, 71160, 79656, 87804, 64544, 122026, 38705, 61356, 52040, 29229, 63262, 49858, 69301, 70775, 63181, 54653, 90813, 119627, 98148, 44535, 54361, 29423, 58901, 70518, 58595, 86042, 58051, 34970, 112589, 51983, 66483, 48741, 79523, 58011, 76272, 68523]),
  (2551314, [19719, 97671, 92354, 121094, 71298, 60557, 43459, 37651, 75238, 50598, 19834, 55031, 70963, 66035, 49259, 79511, 59132, 52341, 44468, 76944, 51054, 59987, 76297, 35613, 79231, 94166, 97190, 55594, 66008, 36988, 80902, 89010, 67447, 77026, 69977, 53684, 3686, 53981, 89130, 71186])
]
private def row3 : MatrixRow := [
  (2552120, [71123, 50769, 70693, 51562, 65840, 60605, 58633, 75152, 59477, 68330, 48531, 54916, 56546, 74046, 46927, 63367, 70827, 56696, 84445, 72018, 69975, 61946, 81514, 47897, 76715, 54375, 60433, 72720, 66167, 65451, 67665, 73000, 48147, 60593, 60670, 78906, 63680, 68464, 46162, 67137]),
  (2377665, [44501, 70761, 62328, 52848, 14229, 55633, 85318, 72288, 81348, 47702, 74481, 51336, 57769, 60767, 104048, 96301, 71022, 49143, 57592, 45351, 73559, 17779, 40580, 46593, 69154, 49370, 66650, 66000, 7037, 40915, 52206, 90575, 67194, 45040, 51468, 62446, 103043, 62967, 64158, 46165]),
  (2524622, [69259, 49527, 52909, 73847, 85680, 35948, 65794, 46866, 105521, 50068, 79091, 71011, 61515, 80827, 60130, 53665, 15940, 49722, 40758, 112698, 49166, 84260, 32112, 68586, 72676, 64006, 46913, 105343, 54607, 86414, 51520, 44385, 77551, 73787, 68458, 99844, 83030, 41540, 48230, 11418]),
  (2613065, [82751, 110625, 50612, 26602, 59334, 56667, 77827, 99449, 51415, 47912, 45989, 87966, 58073, 38446, 92732, 68836, 65790, 83416, 48983, 103701, 32058, 56028, 74823, 76652, 49785, 80173, 93025, 71544, 82473, 39123, 76901, 11291, 35896, 48238, 54902, 83644, 57473, 80693, 69673, 81544]),
  (2571464, [48137, 18838, 57696, 28518, 112927, 69225, 90370, 45119, 75393, 84851, 78100, 104367, 67583, 53113, 76548, 104162, 81796, 82900, 63371, 66997, 36212, 68879, 78067, 62898, 78109, 72340, 25931, 51064, 60440, 51271, 44852, 76677, 81267, 38856, 63274, 45636, 18993, 68910, 75556, 62221]),
  (2658219, [71934, 80539, 59656, 103994, 51239, 55167, 91129, 95511, 51726, 116675, 37724, 49372, 60334, 27024, 79867, 43779, 64511, 69652, 79318, 61517, 80748, 101635, 84337, 37076, 45170, 26167, 55290, 63673, 52307, 97504, 60985, 36309, 117573, 53904, 68658, 41920, 68591, 65376, 76806, 73522]),
  (2599202, [94632, 18410, 75903, 82090, 73426, 24645, 65708, 49227, 74384, 45675, 30683, 59905, 78078, 82441, 87955, 66518, 93923, 74658, 42380, 47492, 76198, 46666, 59402, 97376, 16753, 67980, 67273, 59829, 81112, 96751, 44599, 68216, 50095, 108679, 60264, 29026, 81547, 83552, 41013, 94738]),
  (2734155, [21697, 92402, 53752, 57554, 82013, 104960, 55033, 84138, 35616, 70939, 54581, 70507, 72753, 92944, 65445, 75366, 72294, 76754, 70051, 35111, 82840, 76150, 49769, 73667, 46557, 66107, 16996, 88499, 61495, 54693, 109476, 57758, 45249, 121864, 71853, 62459, 92660, 88943, 82149, 41061]),
  (2413024, [67483, 57981, 94840, 76450, 39315, 99564, 73626, 71995, 27196, 55059, 114662, 33416, 57899, 70455, 40755, 84580, 35873, 61190, 47754, 40924, 39480, 46087, 59401, 81876, 59594, 13298, 58690, 38281, 126128, 64797, 45691, 49914, 60128, 70727, 75684, 64910, 51566, 42944, 61240, 51571]),
  (2724542, [63176, 52188, 89060, 106468, 42872, 86537, 90513, 89433, 38970, 25527, 117583, 69611, 77302, 84619, 70174, 92787, 56684, 83731, 67365, 69324, 61751, 69089, 75450, 59873, 54323, 22010, 90025, 42315, 116037, 60352, 83780, 75851, 71591, 65382, 80100, 71490, 40148, 22323, 39674, 49054]),
  (2779606, [38842, 63166, 50524, 53090, 72627, 96478, 71337, 105121, 73522, 100194, 67345, 93516, 69484, 119291, 63102, 33951, 69498, 86113, 60585, 43587, 66859, 81979, 43764, 62516, 50339, 80094, 31371, 71097, 64463, 34948, 126135, 61464, 41349, 114703, 83354, 48336, 87056, 71001, 75415, 51990]),
  (2601529, [89382, 38213, 56910, 70193, 56278, 22537, 63197, 32426, 85596, 45933, 38833, 55047, 61722, 76201, 76779, 66681, 107366, 69934, 46711, 60033, 92645, 47492, 78222, 104335, 30412, 73298, 73781, 57237, 84499, 92055, 44682, 61413, 56507, 115158, 58225, 26317, 69242, 76469, 46330, 93238])
]
private def row4 : MatrixRow := [
  (2607802, [70712, 50109, 66592, 60782, 74871, 57593, 58776, 84347, 71196, 71649, 58271, 45375, 63444, 66986, 48952, 75751, 79256, 63469, 68937, 60867, 57794, 50744, 78679, 49588, 69153, 69150, 57494, 67150, 62884, 76857, 77858, 59382, 53868, 63679, 70115, 86827, 66783, 60401, 55339, 76122]),
  (2757419, [58441, 68840, 58704, 78664, 50616, 93027, 42013, 56437, 75628, 56532, 120610, 58783, 81501, 49991, 79411, 46673, 34322, 90991, 73921, 66952, 31588, 82707, 114683, 65084, 69358, 97318, 74898, 52798, 45575, 92024, 60277, 75098, 41516, 78565, 31022, 60709, 88318, 89258, 73914, 90652]),
  (2647299, [75775, 80400, 44502, 73174, 63061, 40647, 47693, 37554, 37010, 109323, 108736, 66159, 72584, 41837, 40471, 64865, 98157, 61424, 98983, 62488, 86756, 81198, 37942, 83913, 55054, 94354, 101962, 58447, 67302, 48233, 70374, 66509, 43288, 39933, 98989, 62129, 72355, 54648, 47184, 51886]),
  (2758504, [50782, 71629, 78920, 72644, 76367, 69774, 49019, 69440, 67619, 62750, 118181, 58949, 74690, 54520, 84225, 20439, 32683, 77714, 83524, 82870, 34305, 77801, 116133, 59353, 61974, 84340, 68408, 41860, 47308, 78656, 56598, 94114, 53247, 83869, 35153, 63429, 94233, 78855, 79152, 92977]),
  (2534232, [62816, 44362, 48522, 26779, 90190, 81817, 95530, 40723, 65490, 87131, 66304, 105185, 62407, 43151, 61596, 81263, 88589, 89649, 42252, 66762, 58827, 74838, 91661, 58784, 86584, 89083, 9341, 53253, 61749, 51062, 47664, 85297, 86196, 47972, 59290, 37671, 33903, 42536, 52688, 55315]),
  (2456305, [52974, 64870, 70835, 60880, 37313, 60414, 65095, 95218, 96846, 62885, 74846, 67188, 56447, 47536, 79470, 92771, 79874, 56871, 46184, 52197, 68856, 30134, 30519, 37406, 92551, 38038, 80971, 39367, 29929, 21449, 39463, 85206, 72555, 60288, 48917, 52082, 109569, 87694, 65798, 44799]),
  (2671000, [67485, 77210, 69860, 74718, 80334, 37510, 64282, 59481, 119902, 64671, 72464, 78424, 68156, 74584, 63973, 65277, 30905, 57296, 31196, 89505, 57199, 101427, 37831, 72564, 88199, 68108, 60915, 87754, 72499, 98841, 51346, 40609, 63420, 76059, 73239, 92501, 84850, 43658, 44144, 8604]),
  (2650889, [102566, 99867, 63784, 44984, 58028, 56371, 75539, 97725, 50309, 45590, 33584, 88110, 50615, 50491, 103458, 62951, 75981, 64356, 44889, 86931, 44316, 76128, 75575, 80985, 64632, 81729, 90337, 66624, 96285, 24506, 71557, 20640, 39172, 44085, 39349, 83320, 67082, 54403, 92379, 81656]),
  (2554033, [36932, 102423, 88203, 118834, 63655, 49772, 65420, 16336, 81665, 58130, 35703, 60930, 52061, 74327, 28021, 59668, 68003, 58736, 56902, 54378, 52420, 54600, 68669, 40160, 82947, 81845, 96345, 68503, 47822, 46028, 86657, 79370, 76414, 84802, 57693, 63834, 11076, 54659, 98040, 72050]),
  (2583315, [64674, 71334, 43033, 87600, 35613, 70636, 69052, 90995, 57111, 115190, 31783, 32604, 71950, 33228, 85943, 43454, 59524, 49620, 66644, 74378, 86107, 101808, 84649, 42557, 63576, 26551, 73621, 80846, 63591, 97480, 55554, 44188, 111167, 52256, 71905, 29378, 38139, 81009, 51466, 73101]),
  (2469331, [90897, 30118, 64715, 63955, 64478, 12737, 62687, 35863, 63237, 22540, 29267, 59777, 57281, 71938, 66516, 62197, 73101, 82267, 69812, 58056, 91886, 57494, 58456, 98082, 27860, 74044, 50538, 42385, 78511, 77237, 47921, 62619, 72246, 114006, 64188, 20737, 81373, 75884, 37224, 95201])
]
private def row5 : MatrixRow := [
  (2575239, [63868, 57550, 71098, 58271, 57431, 46842, 48066, 85210, 71518, 63628, 69441, 61609, 63343, 68304, 54246, 72150, 73932, 58416, 74668, 57714, 63863, 57912, 73649, 50664, 74243, 76955, 51924, 66159, 64125, 73780, 76709, 49464, 56436, 58710, 80241, 72200, 59887, 47252, 62861, 80900]),
  (2715570, [64247, 56262, 71800, 52663, 78222, 79380, 28515, 64631, 77911, 53530, 107816, 51536, 75467, 42477, 74841, 45094, 30754, 79068, 86381, 57045, 51382, 105817, 115260, 60697, 72009, 71942, 82525, 53457, 47525, 69009, 57847, 92964, 43600, 87904, 28360, 54690, 87072, 72146, 100571, 83153]),
  (2743168, [80493, 80856, 52033, 74546, 77727, 54518, 54495, 45777, 32103, 113349, 102148, 47811, 78246, 43985, 56123, 66135, 104588, 53253, 103520, 62348, 78702, 66877, 29704, 83837, 53171, 113275, 104881, 56224, 68797, 61772, 70045, 75173, 77451, 62733, 73845, 75641, 68452, 59047, 45051, 34436]),
  (2726125, [81555, 56637, 65177, 53043, 47813, 114680, 38805, 76954, 75917, 47561, 33886, 86205, 45168, 64317, 48592, 39657, 59685, 76628, 68944, 84811, 93432, 46941, 43552, 89872, 65437, 63321, 68305, 51463, 75392, 99501, 59910, 113597, 72556, 27681, 96417, 88360, 62691, 77324, 92136, 72202]),
  (2643333, [55300, 65793, 58900, 20828, 97230, 75456, 94349, 35135, 74970, 86550, 69670, 87196, 72537, 57190, 74136, 89466, 103317, 88705, 51292, 66919, 34549, 76604, 84033, 59006, 97184, 72467, 10760, 60707, 76109, 67832, 37376, 90143, 81742, 40555, 67723, 41383, 39760, 62372, 60936, 57153]),
  (2501630, [54921, 62619, 79351, 69167, 31389, 57353, 72544, 66970, 88248, 58548, 81049, 67659, 40747, 51729, 92035, 69036, 99060, 58019, 52421, 57504, 94541, 17747, 60338, 43680, 104628, 36672, 83775, 69040, 26619, 29772, 66824, 68594, 74193, 55042, 35974, 50093, 105305, 74576, 57493, 36355]),
  (2761989, [57915, 71440, 72326, 82252, 96674, 44489, 67159, 76092, 109070, 57218, 75678, 84622, 77979, 77540, 75139, 78489, 22925, 47309, 40653, 104956, 79746, 101791, 37274, 56563, 67765, 63913, 66369, 100882, 79482, 86623, 66370, 72458, 65552, 71326, 58236, 90596, 82349, 34261, 35304, 25204]),
  (2488178, [83587, 52697, 112528, 76043, 46759, 89477, 70108, 80665, 22904, 35802, 113001, 41290, 92752, 74950, 44954, 77925, 51475, 57556, 32896, 43518, 55315, 54564, 73148, 97419, 53040, 16271, 64789, 49021, 112726, 47515, 60336, 58701, 69797, 62673, 68809, 66175, 31793, 48587, 56384, 40228]),
  (2513242, [41278, 94899, 81705, 116214, 69623, 45452, 66936, 24295, 82683, 55429, 19340, 48071, 51558, 71007, 44508, 74000, 43864, 66082, 49904, 48297, 56530, 54792, 68686, 41470, 62969, 91190, 96301, 57881, 53768, 47470, 90518, 86612, 67468, 67627, 66116, 63260, 4317, 78503, 93801, 68818]),
  (2500556, [60027, 55516, 44879, 101066, 53164, 78974, 95821, 94248, 51675, 106352, 21642, 45416, 63981, 31596, 61834, 41039, 55210, 58402, 74812, 55360, 69306, 110455, 76786, 28057, 48287, 35466, 67233, 57139, 58757, 84584, 38136, 30380, 101806, 49570, 70567, 50737, 76670, 61188, 60922, 73496])
]
private def row6 : MatrixRow := [
  (2673144, [67045, 51877, 64698, 68167, 62551, 52403, 61439, 81830, 70670, 68331, 58816, 63059, 72241, 78101, 48360, 75817, 69191, 58364, 80864, 70211, 63906, 60907, 72724, 50905, 85728, 74045, 53134, 58401, 70876, 70619, 74771, 58026, 63411, 65924, 66970, 82563, 71584, 56516, 57961, 90138]),
  (2768413, [79570, 69536, 65071, 74645, 70324, 60516, 50746, 49414, 31109, 108852, 111293, 44266, 64116, 39506, 47336, 76611, 100371, 76583, 86677, 65922, 77115, 80705, 15477, 75643, 69336, 117154, 104633, 72840, 61487, 59057, 66826, 72060, 59769, 63706, 89685, 67895, 70006, 67172, 49885, 55498]),
  (2715352, [77620, 118574, 59449, 22337, 67588, 60098, 97448, 80911, 57308, 43994, 41465, 81971, 63045, 58009, 97692, 60523, 77039, 61990, 65194, 78591, 27517, 70743, 61959, 82904, 82107, 63990, 106336, 73570, 95852, 45377, 52285, 20398, 42004, 68510, 62153, 90442, 57078, 74219, 82431, 84631]),
  (2775102, [81413, 54388, 69458, 67589, 56630, 115209, 40483, 58574, 75587, 55686, 38029, 84674, 31551, 78037, 68287, 37403, 74369, 68562, 66087, 76350, 102281, 38694, 67414, 102099, 58768, 62607, 69407, 65540, 72967, 90783, 58042, 98170, 76314, 19543, 83689, 106517, 75364, 51961, 105464, 71112]),
  (2672328, [50357, 52452, 64978, 41516, 100184, 75115, 73481, 37130, 72804, 69934, 74826, 95726, 79926, 65206, 90679, 100729, 106260, 78318, 45131, 79414, 55933, 86754, 79408, 41244, 76494, 73768, 20749, 69760, 81320, 58818, 47428, 87952, 79834, 30177, 59802, 31771, 29903, 70269, 65073, 71705]),
  (2404942, [41136, 63190, 65217, 47668, 26230, 56054, 82042, 80586, 76764, 63669, 70906, 68611, 68114, 51504, 86666, 60945, 76793, 67783, 43830, 58311, 81180, 4321, 57469, 43460, 99400, 48654, 72417, 40150, 26665, 30185, 63917, 86231, 77196, 62381, 49048, 55124, 110728, 69174, 41751, 29472]),
  (2656573, [26727, 72448, 62224, 52411, 64075, 82689, 52766, 65492, 29516, 71134, 45517, 78834, 70390, 112241, 80126, 62636, 63471, 77268, 78026, 35514, 77206, 92179, 47304, 81301, 57956, 60476, 12073, 73813, 49433, 41989, 108325, 50725, 48916, 118232, 80426, 66503, 87700, 89426, 88943, 40142]),
  (2710330, [84448, 66456, 99461, 98380, 46861, 90292, 94819, 81174, 34613, 36246, 117181, 62379, 86012, 88660, 46614, 92779, 51231, 77240, 73861, 45190, 54975, 48581, 75553, 74060, 51794, 18746, 77640, 63599, 122942, 67070, 65663, 62679, 74302, 76315, 63918, 54580, 44891, 31347, 65238, 42540]),
  (2337221, [39594, 97788, 85156, 110648, 68249, 53803, 68024, 37189, 69611, 54692, 29757, 57828, 41791, 74765, 15084, 49297, 49743, 45829, 42520, 56471, 34593, 56043, 57054, 65121, 65862, 87231, 77317, 54977, 27620, 40583, 81618, 81128, 77301, 65651, 41668, 59625, 0, 69971, 69547, 76472])
]
private def row7 : MatrixRow := [
  (2587599, [73171, 50512, 74458, 60891, 65207, 57119, 51470, 70876, 61050, 63895, 55725, 48926, 71921, 79229, 53782, 74288, 75095, 54440, 70122, 68237, 55117, 63735, 78788, 49269, 74490, 69368, 53260, 61873, 64612, 71363, 88482, 53369, 65399, 52559, 68039, 76728, 74558, 56355, 54311, 75510]),
  (2379054, [25633, 59699, 62950, 55008, 32082, 64296, 63503, 86315, 88091, 51218, 70863, 57230, 62378, 43603, 92198, 76797, 85280, 55745, 49320, 57621, 90707, 21788, 35289, 33916, 102766, 47266, 84643, 49344, 39778, 35932, 52446, 79361, 62988, 55569, 34157, 50435, 104402, 68055, 39053, 51329]),
  (2606297, [76707, 60541, 65640, 59967, 84714, 52073, 71184, 71102, 120916, 59716, 70452, 87465, 74765, 62298, 54361, 36257, 11145, 58600, 28788, 97305, 71071, 91955, 36319, 63692, 78162, 79694, 57294, 86002, 69714, 65591, 64269, 53100, 72476, 82655, 69101, 94082, 78760, 42983, 20632, 24749]),
  (2690494, [95133, 98753, 51633, 15903, 59139, 56701, 98629, 90733, 42155, 51049, 26576, 77319, 58361, 54726, 90764, 76821, 74299, 61308, 53871, 98792, 40888, 73122, 75228, 75181, 59784, 74448, 106155, 71205, 84021, 47744, 55862, 41100, 39900, 69276, 44945, 98557, 66430, 75269, 87299, 71415]),
  (2906923, [81658, 66835, 59777, 67100, 60991, 117099, 61603, 52673, 83258, 55544, 30698, 78571, 61932, 87594, 65234, 48416, 68550, 83920, 76347, 79942, 90707, 40368, 56585, 107707, 92819, 61122, 77455, 61352, 62488, 118702, 60012, 92269, 67007, 24200, 105197, 81303, 80787, 65451, 102357, 71293]),
  (2690812, [75605, 82930, 65063, 81251, 37247, 72849, 71696, 85570, 73862, 123647, 44081, 52048, 51563, 38763, 73677, 63591, 56540, 58496, 68075, 62267, 77226, 116532, 64290, 38768, 48806, 9604, 60874, 74015, 63958, 93364, 52826, 41118, 124756, 62147, 65251, 46067, 61672, 85855, 70063, 94799]),
  (2583582, [86770, 34196, 79504, 73421, 73707, 21188, 69877, 37192, 76517, 37197, 44406, 69104, 66533, 65993, 76700, 63667, 98898, 63957, 41566, 45643, 82897, 49475, 61685, 97433, 19041, 61267, 66644, 59987, 83925, 86658, 45135, 54479, 63823, 114129, 66903, 27547, 89070, 87519, 36787, 103142]),
  (2677498, [19856, 67142, 38898, 63928, 75453, 90815, 77093, 83321, 45639, 74864, 54753, 65185, 80210, 118921, 67262, 53272, 69337, 81639, 73217, 36197, 85836, 84735, 48745, 69795, 50394, 60845, 20989, 88900, 58996, 37572, 108719, 59691, 29352, 105648, 74098, 54966, 80283, 90037, 87517, 43378])
]
private def row8 : MatrixRow := [
  (2596176, [69280, 53929, 54406, 58830, 68382, 52678, 46268, 74137, 73206, 64177, 70262, 59707, 78257, 68087, 48864, 73393, 74044, 57288, 73341, 72816, 64685, 53772, 76461, 54679, 75623, 54177, 61138, 69687, 62752, 67830, 83676, 51684, 60586, 64004, 77542, 72499, 56318, 47407, 66265, 84039]),
  (2758065, [49614, 66042, 52570, 55988, 52815, 70515, 52097, 69638, 85322, 67060, 116908, 53008, 73352, 59738, 66444, 54711, 19091, 86064, 77940, 64483, 59800, 75615, 133331, 82482, 64378, 90011, 78550, 64610, 42408, 73355, 39118, 80836, 55076, 82793, 41307, 59487, 73176, 93891, 89283, 85158]),
  (2696071, [68616, 68039, 58293, 74288, 62005, 39803, 50417, 59562, 47163, 103618, 95611, 45553, 69622, 42782, 43470, 69940, 96275, 69041, 108248, 62095, 65416, 89974, 31548, 94985, 51054, 109307, 100041, 78332, 75132, 37052, 67145, 85676, 61279, 36679, 87256, 54450, 78280, 61681, 52114, 44229]),
  (2827394, [81296, 72410, 57552, 81694, 66550, 43201, 65842, 56642, 39244, 89081, 92761, 50580, 80738, 52935, 48153, 83003, 96329, 43589, 112777, 63896, 59850, 88366, 40974, 100802, 71298, 112674, 95506, 69665, 70696, 40951, 71700, 90376, 77376, 49180, 93740, 62009, 83907, 77020, 46769, 46262]),
  (2598879, [54982, 29896, 47596, 51676, 102785, 88677, 86497, 22611, 61705, 71776, 82092, 96026, 59058, 55262, 90664, 88469, 111618, 85648, 44196, 66056, 24570, 68908, 77180, 46845, 75512, 76980, 18737, 85566, 76912, 56740, 36776, 83552, 82667, 36772, 58492, 57557, 43921, 56589, 65726, 71587]),
  (2364947, [65183, 71021, 50521, 66432, 50098, 71307, 55116, 65620, 82574, 62001, 75343, 66352, 77635, 56234, 98849, 73321, 70835, 58811, 59706, 43905, 92100, 6334, 33170, 23618, 90611, 33129, 91558, 44380, 24224, 30848, 53550, 74015, 56446, 48398, 37518, 48567, 93495, 76162, 48904, 37056]),
  (2586625, [67458, 67443, 75270, 47223, 92569, 29955, 58643, 55495, 95372, 64629, 84912, 80589, 54620, 90554, 55712, 53123, 15276, 43495, 30240, 106555, 78807, 95635, 27183, 45264, 69704, 71588, 66552, 95314, 73178, 93992, 49898, 50000, 81632, 72291, 64877, 76353, 80513, 51033, 53577, 20101])
]
private def row9 : MatrixRow := [
  (2587551, [70451, 57357, 58550, 60322, 72085, 52463, 52342, 71236, 76930, 56994, 68740, 42376, 71816, 64239, 49480, 78527, 74626, 57733, 75390, 57119, 67761, 63538, 69193, 58922, 72988, 56595, 51265, 71309, 59088, 61004, 73613, 52350, 66649, 65648, 77034, 83330, 61096, 51129, 70251, 86012]),
  (2781801, [54046, 68803, 66853, 68073, 52342, 70199, 58611, 50590, 84844, 45907, 123524, 57348, 77947, 56960, 75183, 30511, 31076, 76178, 88978, 60502, 57155, 93219, 121333, 67943, 77090, 87945, 70085, 52265, 52518, 76395, 47720, 79471, 51310, 82760, 42517, 65346, 84481, 94151, 89368, 90254]),
  (2709733, [77901, 67053, 61270, 86690, 66211, 59631, 38944, 54719, 42227, 108614, 95974, 55031, 69768, 59094, 59467, 52925, 95572, 44843, 113834, 74525, 62139, 69893, 31144, 103375, 66266, 110392, 88043, 79358, 80426, 25605, 59343, 65746, 79064, 42204, 77457, 56767, 67723, 71165, 40060, 49270]),
  (2723174, [66046, 50408, 63861, 59269, 57461, 118220, 58698, 65104, 63787, 34875, 34403, 83943, 65850, 72333, 49150, 40249, 53899, 80283, 81333, 66551, 104444, 38124, 35400, 94087, 75763, 75979, 71130, 66778, 54183, 119140, 73879, 85914, 72753, 7847, 88019, 72908, 75254, 61880, 107089, 76880]),
  (2650097, [55698, 43438, 54468, 26843, 107769, 64899, 85340, 41242, 69748, 79355, 88616, 100276, 60861, 57258, 92322, 92297, 96476, 81006, 52841, 63413, 66013, 74485, 76522, 35902, 80586, 93456, 28934, 46199, 81199, 73114, 50384, 83546, 83391, 40276, 71405, 38665, 19546, 59758, 68611, 63939]),
  (2402365, [50861, 50546, 62736, 65193, 47392, 59995, 65873, 81107, 77569, 48955, 73266, 64360, 35669, 61628, 81015, 79548, 82893, 71218, 69644, 58344, 78431, 18271, 53776, 20211, 105625, 28135, 98944, 63717, 29717, 32847, 46357, 79763, 46874, 54045, 46553, 50180, 100306, 79861, 44273, 36667])
]
private def row10 : MatrixRow := [
  (2634912, [72828, 51351, 56483, 58510, 61541, 53537, 55773, 72685, 71641, 62166, 66490, 56720, 76628, 75576, 50435, 77523, 71609, 57092, 74726, 54531, 68604, 60489, 71068, 53671, 76904, 66461, 57430, 72089, 67141, 66474, 81131, 52597, 75456, 62629, 64588, 90138, 63408, 59805, 58039, 88945]),
  (2779364, [59237, 72639, 63697, 74463, 69038, 76418, 40984, 64476, 77508, 52269, 118394, 55028, 83221, 59193, 88680, 57366, 21199, 76915, 80488, 69941, 61133, 85146, 119604, 77397, 69654, 87989, 71233, 44327, 29593, 68194, 36452, 72599, 54590, 84049, 41791, 69522, 73096, 91749, 83926, 96166]),
  (2558045, [69399, 98011, 72721, 8202, 89437, 54604, 90526, 94221, 26784, 42642, 31946, 80898, 51915, 59749, 90638, 52010, 51883, 54535, 71046, 77768, 49590, 61706, 65723, 71788, 74780, 81489, 108805, 75759, 88139, 31278, 40179, 15456, 57060, 56273, 49456, 73357, 62141, 54343, 84297, 87491]),
  (2717978, [56212, 38990, 59665, 69757, 66703, 104461, 42552, 88306, 59819, 25294, 35621, 90699, 39367, 67890, 58598, 38869, 63522, 80370, 78466, 71783, 85074, 44681, 41117, 109396, 84510, 61524, 75069, 62353, 67156, 106875, 51707, 104881, 87952, 26885, 91936, 87079, 63552, 71331, 85781, 72175]),
  (2594855, [72588, 47144, 55842, 40901, 111388, 65046, 89345, 36095, 56313, 78700, 78941, 90807, 49068, 67612, 89137, 90499, 94810, 92679, 47580, 61641, 50797, 85180, 83608, 33930, 79924, 78367, 8870, 57362, 70039, 63269, 54003, 97245, 66784, 24362, 59048, 47809, 31465, 62110, 62110, 62437])
]
private def row11 : MatrixRow := [
  (2623036, [66923, 53211, 56169, 58101, 61220, 45725, 56485, 71940, 65001, 71270, 72402, 63947, 78878, 74420, 55417, 64766, 70701, 60291, 70482, 54569, 63803, 50383, 76869, 51905, 75150, 63161, 58451, 83910, 64085, 69096, 77607, 57458, 72205, 65227, 71887, 84970, 58414, 48480, 73917, 84140]),
  (2430642, [63025, 65603, 64154, 66448, 107320, 28166, 54229, 56387, 90112, 58142, 76338, 60864, 58693, 77308, 58233, 47750, 26806, 47358, 21062, 85927, 73099, 95482, 28179, 53489, 67716, 56048, 64625, 106786, 53111, 101233, 38357, 57980, 40036, 57976, 57070, 96145, 69653, 53491, 39487, 6754]),
  (2620825, [103772, 97602, 57673, 31130, 67064, 58965, 101320, 85756, 13847, 35718, 26582, 88994, 62158, 55679, 91140, 72995, 70819, 64131, 63370, 92237, 43833, 76787, 63124, 70219, 80067, 78076, 93553, 68360, 62765, 53467, 58531, 22802, 29859, 70537, 46752, 86244, 59565, 59555, 74483, 81294]),
  (2775812, [70823, 63193, 70470, 60324, 66828, 111932, 40393, 73472, 68636, 35574, 44161, 90044, 45484, 53148, 37562, 35394, 72828, 87640, 76683, 91402, 89389, 42196, 45372, 88622, 62020, 55446, 65721, 65175, 72956, 102400, 66958, 106871, 78830, 23494, 84941, 91428, 88160, 69600, 99198, 81044])
]
private def row12 : MatrixRow := [
  (2570071, [68947, 65631, 37410, 54726, 71569, 66284, 54877, 71956, 76841, 70894, 60906, 38826, 71503, 71184, 57197, 71560, 62421, 71160, 72821, 71822, 54993, 43986, 62118, 60488, 76730, 63458, 59768, 60671, 80788, 73027, 81123, 58633, 62712, 71703, 58853, 62905, 57436, 67128, 54974, 70042]),
  (2673210, [46633, 85254, 70827, 61722, 43201, 72426, 44755, 62907, 97172, 73900, 117550, 65652, 74647, 57823, 68164, 47003, 22879, 86230, 81581, 108055, 70466, 58972, 129207, 82979, 41094, 87326, 46041, 41703, 35141, 59873, 20809, 50696, 31963, 71292, 62918, 71662, 67712, 91858, 75315, 87802]),
  (2590902, [86563, 77159, 51692, 67858, 57549, 46392, 48256, 40305, 41957, 105466, 80391, 80102, 65821, 16038, 51525, 74075, 74100, 3446, 111840, 52878, 57246, 66009, 65949, 90962, 43660, 100192, 71410, 70331, 89410, 51071, 85365, 87604, 42344, 39487, 90980, 71130, 81850, 73740, 43183, 35566])
]
private def row13 : MatrixRow := [
  (2517264, [55691, 62995, 53852, 55327, 71573, 49206, 55463, 67708, 62583, 61898, 69683, 54014, 61682, 68637, 66981, 75505, 60973, 34605, 72100, 55198, 63012, 57559, 71808, 67100, 57663, 53733, 50945, 71920, 59617, 61148, 75923, 61839, 67691, 57739, 74269, 80861, 68676, 45593, 72719, 81775]),
  (2808596, [57665, 44884, 97902, 36973, 69443, 83016, 50977, 60367, 85547, 82788, 92898, 56609, 95574, 56404, 81100, 52408, 18729, 83460, 96125, 65567, 58512, 89489, 124940, 89443, 70909, 73694, 87868, 51995, 35935, 56382, 50714, 82928, 49315, 80578, 40741, 81050, 67995, 83325, 73416, 90931])
]
private def row14 : MatrixRow := [
  (2609333, [76064, 61804, 60930, 60741, 60624, 63117, 59791, 69469, 75182, 65281, 71687, 52118, 72794, 68476, 74521, 82915, 57939, 55287, 67385, 52098, 58076, 46856, 56825, 58545, 66227, 66290, 53087, 75861, 49223, 72281, 77593, 56035, 74108, 64140, 81218, 72967, 63127, 47760, 72409, 88482])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private theorem packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 65208 (40 * (65208 * 65208))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 65208 (40 * (65208 * 65208)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private theorem packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 65208 (40 * (65208 * 65208))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 65208 (40 * (65208 * 65208)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private theorem packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 65208 (40 * (65208 * 65208))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 65208 (40 * (65208 * 65208)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x003bef7 : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x003bef7 : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V7 V8 V9 V10 V11 : ℝ)
    (hX : ∀ k, 0 ≤ X k) (hV : V = V7 + V8 + V9 + V10 + V11)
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
  have b2 : getDNat bK 2 = 20000 := by decide
  have c2 : getDNat wK 2 = 40000 := by decide
  have b3 : getDNat bK 3 = 20000 := by decide
  have c3 : getDNat wK 3 = 40000 := by decide
  have b4 : getDNat bK 4 = 20000 := by decide
  have c4 : getDNat wK 4 = 40000 := by decide
  have b5 : getDNat bK 5 = 20000 := by decide
  have c5 : getDNat wK 5 = 40000 := by decide
  have b6 : getDNat bK 6 = 20000 := by decide
  have c6 : getDNat wK 6 = 40000 := by decide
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
  linarith [hX 0, hX 1, hX 2, hX 3, hX 4, hX 5, hX 6]

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x003bef7 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x003bef7 : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x003bef7 : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x003bef7 : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 65208 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with (((he | he) | he) | he) | he
    · exact shiftHits_mem points E7 I7 10 w7 index7 e he
    · exact shiftHits_mem points E8 I8 11 w8 index8 e he
    · exact shiftHits_mem points E9 I9 12 w9 index9 e he
    · exact shiftHits_mem points E10 I10 13 w10 index10 e he
    · exact shiftHits_mem points E11 I11 14 w11 index11 e he
  have s7 := shiftHits_le points E7 I7 10 A7 B7 w7 _ hvalid (by decide) index7 lengths7 dominant7 ψ hsupport
  have s8 := shiftHits_le points E8 I8 11 A8 B8 w8 _ hvalid (by decide) index8 lengths8 dominant8 ψ hsupport
  have s9 := shiftHits_le points E9 I9 12 A9 B9 w9 _ hvalid (by decide) index9 lengths9 dominant9 ψ hsupport
  have s10 := shiftHits_le points E10 I10 13 A10 B10 w10 _ hvalid (by decide) index10 lengths10 dominant10 ψ hsupport
  have s11 := shiftHits_le points E11 I11 14 A11 B11 w11 _ hvalid (by decide) index11 lengths11 dominant11 ψ hsupport
  refine combine (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask03BEF7

end PuritySupport15

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro ψ hψ ⟨m, hm, hmask⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PuritySupport15.Mask03BDEF.bound ψ hψ hmask
  · exact PuritySupport15.Mask03BDF7.bound ψ hψ hmask
  · exact PuritySupport15.Mask03BDFB.bound ψ hψ hmask
  · exact PuritySupport15.Mask03BDFD.bound ψ hψ hmask
  · exact PuritySupport15.Mask03BDFE.bound ψ hψ hmask
  · exact PuritySupport15.Mask03BEEF.bound ψ hψ hmask
  · exact PuritySupport15.Mask03BEF7.bound ψ hψ hmask
