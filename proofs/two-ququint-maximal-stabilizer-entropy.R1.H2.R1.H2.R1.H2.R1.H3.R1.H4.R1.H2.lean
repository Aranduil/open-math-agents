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

namespace Mask03BEFB

private def points : List Nat := [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 40000, 40000, 40000, 40000, 40000, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 20000, 20000, 20000, 20000, 20000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 3, 5, 6, 7, 15, 16]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 11), (4, 12), (5, 13), (6, 14), (12, 0), (13, 1)]
private def A7 : List (List Int) := [
  [], [-3, 112], [], [-1152, -4850, -26517],
  [3257, -18723, 11656], [-13222, -3876, -9617], [], [-5825, -35],
  [], [], [], [2925, -17792, 10954],
  [-17318, -5101, -12662], [17997, 3005], [-6106, -547], [],
  [], [], [282, -50], [16159, 2721],
  [], [-1008, -3777, -21571], [], [],
  [], [], [], [],
  [], [102, 64], [], [1173, 4213],
  [], [], [], [],
  [90, 36], [], [1422, 5151], [-385, -232],
  [], [], [], [],
  [], [], [-288, -191], [],
  [], [], [], [],
  [], [], [-428, -1925, -10570], [3359, -19720, 12136],
  [], [], [], [],
  [], [], [], [-7284, -2138, -5462]]
private def B7 : List (List Int) := [
  [], [], [5053, 17457, -18189], [],
  [], [], [7384, -10169, -13307, -6355], [19014, 1435, 11259],
  [-33695, 5632, -161, 13301], [], [], [],
  [], [], [-22903, 4009], [8927, -12816, -15376, -6038],
  [], [3467, 26807, -17291], [], [],
  [], [], [20904, -18787], [],
  [-1066, 4986], [-5596, 17498], [-4543, 11947], [],
  [], [], [], [],
  [-1867, -16916], [-2804, 13121], [], [-26736, 4620, 168, 10106],
  [], [], [], [],
  [-4711, 13219], [-1399, -12626], [-4219, 13165], [4479, 25929, -19458],
  [-25395, 4044, -340, 10133], [], [], [],
  [], [], [], [10361, -14422, -17916, -7599],
  [22235, 1625, 13157], [14914, -13441], [], [],
  [], [], [], [-21508, 3764],
  [9897, -14693, -17768, -7272], [24952, 1652, 14750], [-28328, 4608, -115, 10878], []]
private def w7 : List Nat := [45000, 52798, 86944, 82298, 80666, 96036, 101230, 93784, 0, 45000, 68519, 80868, 86684, 95284, 91088, 94158, 0, 0, 44995, 98404, 120000, 86413, 80503, 120000, 0, 0, 0, 45000, 78084, 66449, 85296, 95204, 0, 0, 0, 0, 44999, 81797, 85064, 85868, 0, 0, 0, 0, 0, 45000, 99839, 77855, 0, 0, 0, 0, 0, 0, 39217, 45524, 0, 0, 0, 0, 0, 0, 0, 40625]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 4 = true := by decide
private theorem fast7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.fastRow E7 (SevenPointCertificate.resZ E7 A7 B7 w7)) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7 fast7

/-! Shift 11. -/
private def E8 : List Nat := [0, 1, 4, 5, 6, 9, 15, 17]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 10), (3, 8), (4, 13), (5, 14), (7, 12), (12, 1), (14, 2)]
private def A8 : List (List Int) := [
  [-506, -1616], [], [], [8709, -16653, 14692, 12391],
  [-4558, -26343], [-12521, 1477, -21023], [], [],
  [], [], [-336, -2273], [-3472, -20087],
  [14240, -13838], [7878, -15181, 13136, 10855], [654, -343], [],
  [], [], [], [-11671, 1388, -19510],
  [7245, -13799, 12302, 10521], [], [], [2136, -453],
  [], [], [], [450, -149],
  [], [], [], [],
  [], [], [], [],
  [], [649, -33], [5660, 1197], [],
  [], [], [], [],
  [], [], [], [8105, 1728],
  [], [], [], [],
  [], [], [3920, -7423, 6387, 5234], [11111, -10877],
  [], [], [], [],
  [], [], [], [-3846, 426, -6895]]
private def B8 : List (List Int) := [
  [], [], [-11060, 9877, -24934, 3881], [],
  [], [], [-7471, 21300], [3184, -28313],
  [-20748, 9968, -19447, -4290], [], [-19593, -13005, 13576], [],
  [], [], [13866, -19324, 2229], [-5622, -28648, -4449],
  [], [], [], [],
  [], [], [-5135, -21660, -3763], [-24560, 5156],
  [-10996, 1469, -8676], [-7235, 8375], [-914, 10584], [],
  [], [-15525, 8851, -20776, -580], [], [],
  [-1227, 15422], [-10416, 1419, -8424], [], [-15754, 10852, -22092, -159],
  [], [-21538, -14227, 14406], [], [],
  [-7897, 9207], [], [-15062, 2124, -11294], [],
  [], [], [], [],
  [], [], [], [-7067, 20223],
  [-3642, -23313, -3159], [11005, -18914, -1065], [], [],
  [], [], [], [-24131, 5304],
  [13819, -20419, 1196], [3205, -21052], [-24987, -16506, 16803], []]
private def w8 : List Nat := [44856, 73678, 77167, 73953, 72295, 82595, 94524, 79411, 0, 45000, 82869, 93097, 91212, 90853, 91438, 76394, 0, 0, 45000, 88416, 94751, 102053, 94515, 88271, 0, 0, 0, 44988, 77298, 82432, 97054, 89478, 0, 0, 0, 0, 45000, 76287, 89988, 89533, 0, 0, 0, 0, 0, 45000, 96000, 93892, 0, 0, 0, 0, 0, 0, 38065, 48954, 0, 0, 0, 0, 0, 0, 0, 41873]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 4 = true := by decide
private theorem fast8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.fastRow E8 (SevenPointCertificate.resZ E8 A8 B8 w8)) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8 fast8

/-! Shift 12. -/
private def E9 : List Nat := [0, 1, 3, 4, 5, 9, 16, 17]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (2, 8), (3, 9), (4, 14), (7, 13), (13, 2), (14, 3)]
private def A9 : List (List Int) := [
  [-657, 919], [-3601, 2723], [2083, -3159], [1092, -320],
  [-11465, -5711], [-5349, -18680, -4969], [-10168, 7445], [8278, -16376],
  [], [169, 440], [866, -504], [42, 2168],
  [], [-14347, -7182], [13190, -24247], [],
  [], [], [-330, 225], [-219, -3008],
  [-11819, -15512, 11334], [11576, 2408], [], [302, -2081],
  [], [], [], [-670, 1638],
  [-6672, -22649, -6079], [-8930, -11695, 8447], [557, -1653], [-3683, 2694],
  [], [], [], [],
  [], [], [-331, 2387], [],
  [], [], [], [],
  [], [], [], [-277, 405],
  [], [], [], [],
  [], [], [5204, 655], [-15123, -20279, 14922],
  [], [], [], [],
  [], [], [], [-3232, -11597, -3142]]
private def B9 : List (List Int) := [
  [], [], [-14398, -17228, 11385], [-7194, 17322, 1758, -19171, 5517],
  [], [], [-3204, -14932], [-13672, -19037, 15738],
  [-12330, 19265, 4121, -20138, -3203], [], [], [-14687, -17186, 11292],
  [], [], [], [-2610, -13129],
  [], [-18568, -21542, 14031], [], [],
  [], [], [14848, -2717, -14355, 21174], [17491, 2676],
  [], [], [-12361, 19565, 4044, -20231, -2937], [],
  [], [], [-12915, -18112, 14616], [12293, -2133, -12830, 15424],
  [7622, -7023], [-13872, 8813], [], [5666, 2260],
  [], [-13368, 23269, 4225, -24867, -477], [], [],
  [-13534, 8390], [], [11453, 4578], [9007, -8776],
  [], [], [], [],
  [], [], [], [],
  [17284, 2670], [12222, -3454, -11210, 18249], [], [],
  [], [], [], [],
  [10466, -1401, -9891, 15439], [-9433, -12834, 11258], [-9693, 18797, 2834, -19921, 1608], []]
private def w9 : List Nat := [44935, 71182, 87597, 82290, 106425, 87208, 100397, 63314, 0, 44988, 69663, 87835, 106494, 107128, 81905, 111040, 0, 0, 44991, 71052, 94560, 105403, 75887, 104122, 0, 0, 0, 44842, 88415, 97698, 84422, 91049, 0, 0, 0, 0, 45000, 52170, 104415, 97615, 0, 0, 0, 0, 0, 45000, 89000, 100965, 0, 0, 0, 0, 0, 0, 43624, 34131, 0, 0, 0, 0, 0, 0, 0, 37259]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private theorem fast9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.fastRow E9 (SevenPointCertificate.resZ E9 A9 B9 w9)) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9 fast9

/-! Shift 13. -/
private def E10 : List Nat := [0, 3, 4, 7, 9, 15, 16, 17]
private def I10 : List (Nat × Nat) := [(0, 11), (2, 9), (3, 10), (6, 12), (7, 14), (12, 2), (13, 3), (14, 0)]
private def A10 : List (List Int) := [
  [], [925, 1138], [], [21774, -11232, -810, -14570],
  [-178, -416], [-7646, 11629, -189], [-19, -345], [],
  [], [], [], [718, -141],
  [21838, -11352, -487, -14750], [], [-4400, 2273], [-5204, 8893, -329],
  [], [], [-638, -482], [-1170, 1827],
  [9271, 5552], [-4894, 2638], [-4723, 7499, -228], [401, 855],
  [], [], [], [],
  [], [], [], [6642, 13463],
  [], [], [], [],
  [], [5821, 11650], [], [],
  [], [], [], [],
  [], [-394, 148], [-1481, 3476], [20296, -10581, -1610, -14052],
  [], [], [], [],
  [], [], [1757, -841, 221, -849], [3199, 1869],
  [], [], [], [],
  [], [], [], [-196, 510]]
private def B10 : List (List Int) := [
  [], [-14550, -15159, -16139], [14090, 21912, -5843, 5371], [],
  [], [3619, -366], [-22234, 6954, 12865], [-7824, 3801, -7452, -14640, 22872],
  [], [], [], [],
  [], [-7454, 3675, -7265, -14047, 22062], [12723, -11528, -18174], [739, -8070],
  [], [15660, 23465, -6589, 5184], [], [],
  [], [-25041, 5603, 12766], [-7175, 3653, -7421, -13763, 21858], [14121, -12712, -19139],
  [], [-2772, -6109], [], [],
  [], [], [], [],
  [-3457, -7995], [], [], [-14819, -15983, -16443],
  [], [], [], [],
  [], [], [], [-7356, 3670, -7233, -13919, 21934],
  [134, -7159], [], [], [],
  [], [], [], [-24609, 5126, 12228],
  [15607, -14186, -20774], [15639, 20143, -5774, 3955], [], [],
  [], [], [], [648, 64],
  [-7122, 3509, -6978, -13416, 21104], [-12541, -13804, -14147], [13565, 23431, -6077, 6238], []]
private def w10 : List Nat := [45000, 84793, 82917, 79338, 116195, 109650, 84582, 76567, 0, 45000, 76693, 117722, 78819, 79705, 87519, 111402, 0, 0, 44967, 119764, 114160, 77382, 76714, 83589, 0, 0, 0, 45000, 82728, 80263, 80929, 108708, 0, 0, 0, 0, 45000, 108954, 76180, 83145, 0, 0, 0, 0, 0, 44990, 84321, 56403, 0, 0, 0, 0, 0, 0, 44770, 78869, 0, 0, 0, 0, 0, 0, 0, 44984]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 5 = true := by decide
private theorem fast10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.fastRow E10 (SevenPointCertificate.resZ E10 A10 B10 w10)) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10 fast10

/-! Shift 14. -/
private def E11 : List Nat := [1, 3, 4, 6, 7, 15, 16, 17]
private def I11 : List (Nat × Nat) := [(1, 8), (2, 10), (3, 11), (5, 12), (6, 13), (12, 3), (13, 0), (14, 1)]
private def A11 : List (List Int) := [
  [-1294, 80], [], [], [8668, 4757, 2515],
  [13881, -1260], [-115, 4302], [], [-1865, 21],
  [], [], [-1912, 260], [-7966, -5268],
  [7544, 9527, 13999], [-2854, -38], [-1301, 715], [-445, 3592],
  [], [], [], [6594, 8413, 12000],
  [-8970, -9777], [-312, 153], [-871, 6041], [-48, 3635],
  [], [], [], [],
  [], [], [2415, -2276], [-1666, 2343],
  [], [], [], [],
  [], [2689, -2462], [133, -138], [],
  [], [], [], [],
  [], [2872, 3605, 5023], [-8610, -9187], [5653, 4051, 1762],
  [], [], [], [],
  [], [], [2553, 1818, 795], [15492, -1409],
  [], [], [], [],
  [], [], [], [-2849, -2225]]
private def B11 : List (List Int) := [
  [], [], [-24946, 7158, 12067], [],
  [], [22776, -17323, -6600], [-25235, -5362, -16510], [-143, -19323, 9364, -9211],
  [-23846, 6727, 12803], [], [], [],
  [], [15556, 530, 17752], [25199, -6967], [18473, -13423, -5879],
  [], [-16139, 2715, -19392, -24337], [], [],
  [], [-71, -23360, 11091, -11097], [16818, 1045, 19264], [22453, -6394],
  [], [3540, -10901], [], [],
  [], [], [], [],
  [], [], [2542, -7605], [-15397, 2746, -19158, -23945],
  [], [], [], [],
  [], [], [], [-155, -20228, 9814, -9829],
  [18735, 976, 21503], [], [], [],
  [], [], [], [-20620, -4389, -13527],
  [-210, -20435, 10331, -9972], [-11782, 2522, -16227, -19875], [], [],
  [], [], [], [25202, -19142, -7331],
  [-21424, -4613, -14194], [-28157, 8039, 13835], [-14003, 1746, -14548, -18685], []]
private def w11 : List Nat := [44915, 81109, 79042, 114794, 110285, 75954, 73093, 92528, 0, 45000, 58004, 108870, 102816, 91720, 85711, 91544, 0, 0, 45000, 107086, 107982, 80399, 85384, 92088, 0, 0, 0, 45000, 60749, 89894, 88077, 66821, 0, 0, 0, 0, 45000, 78618, 88807, 85913, 0, 0, 0, 0, 0, 42675, 71897, 64982, 0, 0, 0, 0, 0, 0, 44475, 69904, 0, 0, 0, 0, 0, 0, 0, 44345]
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
  (2864179, [80743, 71184, 65735, 57748, 79887, 85279, 61028, 103303, 71279, 79217, 65967, 82366, 75703, 74665, 64451, 81488, 59763, 81846, 66255, 63396, 70150, 81712, 66829, 62629, 74066, 61516, 72408, 60810, 74365, 72712, 85456, 66494, 70849, 69406, 47881, 65728, 74825, 72821, 59360, 82859]),
  (2869249, [62555, 63874, 110178, 59187, 55839, 60020, 64086, 57255, 96339, 37041, 95753, 52097, 54595, 108764, 80227, 87254, 48832, 62786, 70559, 58068, 83111, 129865, 41666, 94765, 72928, 97589, 58104, 95235, 30190, 107824, 61169, 77577, 62402, 50539, 52516, 52740, 87922, 79641, 78630, 69527]),
  (2817404, [94095, 41335, 45462, 88929, 64635, 60958, 74578, 75311, 63271, 94933, 71989, 67659, 51714, 57875, 122411, 66677, 62369, 78583, 7859, 85129, 42163, 109456, 117043, 70752, 77558, 69925, 111637, 78849, 62413, 58016, 25276, 79581, 64036, 59125, 79003, 72378, 54004, 80516, 64321, 65580]),
  (2683585, [61011, 80007, 77822, 45607, 39441, 80469, 38060, 42796, 69592, 40723, 99828, 28026, 57370, 93955, 67616, 94229, 51979, 67356, 82053, 54532, 83801, 117798, 29850, 76090, 84773, 97523, 65308, 94289, 32117, 66747, 57902, 73208, 54430, 38622, 58820, 63954, 84291, 89407, 77177, 65006]),
  (2822997, [68049, 81880, 49390, 71093, 35918, 100577, 90089, 49625, 90958, 61175, 67900, 100196, 84020, 84546, 89983, 70064, 93748, 84993, 72862, 39028, 57501, 79863, 69499, 54261, 46583, 60273, 42583, 52249, 62996, 49612, 90710, 74564, 133849, 55263, 106898, 65818, 95123, 36625, 61886, 40747]),
  (2892443, [92447, 49425, 71953, 80889, 82449, 84565, 87286, 83545, 53878, 96705, 105070, 67161, 97027, 35477, 58761, 4636, 80233, 62838, 101434, 110974, 80680, 71927, 52579, 99961, 70553, 89811, 57366, 73154, 53991, 27126, 89693, 78379, 80125, 57585, 50385, 70529, 80078, 77727, 72703, 51338]),
  (2942640, [77254, 82364, 106185, 92595, 65551, 68211, 61372, 26622, 99469, 89184, 43168, 106441, 105477, 47694, 36921, 73422, 67291, 95579, 71024, 56457, 55139, 90317, 54704, 80920, 47942, 104342, 109621, 88812, 102164, 69555, 68030, 45026, 46013, 77105, 88145, 91904, 63622, 66697, 41469, 78832]),
  (2776023, [60302, 64994, 87305, 45484, 110132, 69632, 106404, 60129, 60446, 75990, 70502, 89077, 89305, 100349, 86955, 58835, 71053, 82386, 86184, 33224, 71691, 54988, 83922, 81080, 69996, 44558, 47189, 90140, 96394, 52783, 36419, 57211, 45815, 73983, 64706, 33994, 24602, 79865, 101065, 56934]),
  (2982766, [103141, 69304, 48018, 41825, 89177, 73050, 88297, 64603, 103583, 45974, 58541, 26341, 82749, 52843, 92059, 70960, 70906, 55160, 47976, 86290, 81967, 52192, 80121, 73188, 81362, 85531, 45938, 84812, 97213, 98191, 115827, 34943, 49492, 102217, 107648, 62984, 88268, 94512, 85203, 90360]),
  (2877843, [64836, 92851, 91378, 76651, 65007, 78184, 94325, 80994, 72239, 68126, 71427, 45815, 48724, 83685, 89921, 96951, 79873, 57641, 75907, 51325, 74068, 26941, 79407, 79057, 80528, 111142, 105896, 22466, 78334, 68656, 81289, 108471, 35081, 100987, 52497, 68600, 85703, 53538, 50343, 28979]),
  (2933148, [100505, 106799, 92586, 78737, 79536, 55044, 47317, 39672, 31298, 63842, 98612, 71939, 46805, 68034, 52504, 63336, 43910, 83108, 67800, 82041, 101543, 76578, 102422, 48289, 52621, 42204, 73656, 36875, 78168, 82397, 97378, 110300, 87184, 75572, 79078, 92490, 50321, 83010, 112680, 76957]),
  (2660640, [35898, 62305, 62999, 43691, 112552, 41584, 66619, 81045, 57373, 64412, 70006, 75616, 18074, 48910, 60345, 66659, 95952, 55559, 83146, 68534, 5054, 58205, 33451, 55264, 73810, 79633, 85129, 78738, 54286, 101255, 71263, 50105, 109383, 88595, 75431, 94542, 51841, 73766, 81855, 67755]),
  (3025840, [87351, 74723, 45324, 46590, 85079, 87865, 90656, 52131, 101943, 65147, 79195, 33592, 97563, 55222, 93710, 83168, 68647, 29096, 39491, 100217, 81652, 64810, 76187, 66716, 89514, 76913, 49845, 79540, 100030, 92988, 116814, 31762, 64061, 98886, 107454, 75280, 78942, 81572, 78001, 98163]),
  (2664462, [75634, 84538, 61225, 94053, 45846, 59285, 47127, 102627, 77104, 47820, 55045, 70284, 61037, 28179, 57251, 47829, 72250, 51568, 77819, 69860, 121086, 31716, 72881, 73802, 50834, 55229, 66909, 95349, 77881, 105795, 10611, 66500, 92207, 69919, 70500, 37495, 67411, 66935, 47582, 97439]),
  (2846372, [20924, 78764, 48281, 64431, 103474, 39276, 88956, 84358, 50603, 62544, 75194, 63873, 45673, 70107, 52123, 68788, 89606, 98119, 110020, 84943, 28315, 63100, 48288, 75488, 102513, 53177, 112734, 70678, 36793, 96143, 79090, 45473, 95929, 82372, 104770, 75583, 58857, 80152, 56190, 80670])
]
private def row1 : MatrixRow := [
  (2897342, [83543, 71918, 63966, 71508, 70844, 77086, 65284, 90854, 73314, 81688, 66445, 62671, 80633, 76475, 74173, 89965, 72795, 74613, 68493, 68637, 80054, 72996, 63827, 54125, 78616, 55956, 88486, 75380, 59083, 68570, 73996, 58235, 82640, 83585, 44820, 70166, 70679, 68386, 77124, 85713]),
  (2718811, [81273, 41406, 21617, 80196, 57863, 69726, 75099, 53472, 44585, 96967, 49637, 57386, 41597, 53127, 97641, 82191, 57221, 66422, 33239, 84065, 64255, 94041, 109225, 59784, 90232, 82884, 84904, 55322, 71554, 58862, 32400, 86255, 74925, 55357, 78289, 61500, 76701, 133436, 53096, 51059]),
  (2759688, [70763, 32657, 57734, 96948, 81955, 80112, 80970, 65492, 48021, 77280, 63738, 84055, 37623, 53109, 108338, 68034, 73710, 82041, 23747, 86484, 64329, 101189, 115449, 64181, 75395, 60371, 112818, 62606, 62512, 54922, 55050, 55916, 48582, 30956, 83193, 54769, 71160, 100333, 41979, 71167]),
  (2787475, [49471, 62948, 75459, 53898, 109497, 84097, 87142, 52991, 71399, 86597, 72896, 73306, 83852, 121701, 69634, 55463, 50569, 97030, 78282, 48226, 70420, 51125, 77913, 103515, 70830, 37586, 64221, 98396, 104404, 49052, 50656, 62651, 66091, 68594, 57404, 30803, 16196, 78812, 96097, 48251]),
  (2928582, [94893, 81717, 57888, 68094, 46156, 110134, 99190, 60592, 95618, 46594, 75714, 120619, 83695, 100051, 76400, 80080, 73260, 78237, 69938, 47090, 46726, 76955, 76559, 47505, 67108, 67281, 48785, 61370, 69431, 51202, 91360, 70228, 134687, 32734, 98063, 74077, 93220, 42009, 59400, 53922]),
  (3048869, [91975, 44975, 94244, 85186, 96536, 90519, 106013, 96041, 63908, 83736, 91989, 69966, 97167, 40996, 75028, 10847, 76209, 47394, 101075, 113853, 79758, 96188, 52786, 85748, 62187, 99173, 65373, 78584, 56515, 30624, 71948, 96168, 82700, 75640, 53573, 73219, 82456, 68147, 88207, 72218]),
  (2912194, [46577, 74110, 73152, 103729, 24659, 47408, 66001, 87724, 47193, 70432, 18987, 81951, 67337, 98480, 66271, 73201, 104404, 80607, 67498, 112092, 53753, 78672, 55177, 82045, 91706, 47007, 35900, 88305, 100316, 65476, 84170, 100585, 45751, 70568, 70061, 75064, 97874, 67762, 107284, 82905]),
  (2524577, [65452, 78787, 77886, 89938, 40919, 73176, 55206, 88917, 69871, 58234, 62916, 54924, 61846, 29139, 36534, 52682, 72453, 50153, 68522, 83176, 98956, 26751, 68968, 63766, 52313, 50810, 48206, 89995, 82187, 114696, 19035, 62855, 96130, 47776, 74438, 42563, 57053, 49708, 30044, 77596]),
  (2969474, [62241, 77170, 43236, 48133, 74374, 73397, 99639, 44343, 92167, 80831, 98489, 31984, 93498, 73847, 88662, 65198, 83305, 41625, 38818, 93358, 81700, 61488, 71652, 64182, 65925, 78306, 53304, 77005, 109458, 101886, 120882, 36385, 52339, 93636, 104438, 57362, 81557, 76167, 72336, 105151]),
  (2801596, [63475, 81047, 104069, 55016, 64618, 92501, 76527, 77748, 66415, 53413, 59972, 62593, 71959, 70592, 108112, 98338, 59597, 46304, 80975, 56291, 65561, 7957, 80743, 81892, 85322, 90068, 104276, 30536, 76472, 79097, 84790, 102397, 34354, 87294, 52151, 74373, 86656, 45512, 54486, 28097]),
  (2804837, [94661, 88809, 84743, 67152, 79242, 66883, 56713, 28348, 56968, 66974, 94022, 71117, 21492, 41747, 45561, 58838, 52338, 80680, 77455, 60057, 108698, 84321, 95073, 37425, 46606, 31556, 77241, 32732, 72249, 77906, 88911, 104372, 65760, 80265, 79383, 100994, 64281, 57160, 126564, 79540]),
  (2831958, [56062, 102853, 86772, 72808, 68591, 82938, 83807, 90642, 70837, 63532, 82363, 63865, 59958, 70005, 102526, 107833, 83739, 61891, 74245, 46874, 74974, 10133, 67063, 92597, 81303, 100880, 91862, 14511, 66526, 51262, 74488, 105058, 30866, 86711, 53753, 84122, 75188, 55258, 46110, 37152]),
  (2959053, [79440, 75853, 40283, 69887, 72953, 69248, 93119, 71608, 99045, 77049, 106881, 20307, 77412, 76461, 69626, 70616, 76891, 66360, 64264, 99863, 74505, 65433, 71902, 65764, 62371, 72153, 41006, 61766, 107991, 76284, 118157, 17543, 42125, 101396, 114712, 61013, 86382, 98865, 58380, 84139]),
  (2559471, [87158, 59996, 76721, 68421, 42117, 60270, 34651, 94373, 43515, 52180, 70679, 72617, 68724, 49602, 33855, 60252, 74982, 58277, 69956, 82804, 106327, 24941, 84529, 81517, 46356, 83781, 51073, 73244, 94725, 98897, 20820, 48226, 101498, 48772, 67840, 46293, 58219, 44345, 28357, 88561])
]
private def row2 : MatrixRow := [
  (2864986, [71533, 66032, 60429, 78659, 81372, 59930, 70260, 89294, 82513, 83804, 59089, 80174, 70008, 72521, 78126, 84423, 60187, 53397, 77738, 77677, 81524, 78331, 63815, 59120, 60683, 64619, 75322, 71562, 69464, 88276, 90093, 72036, 73634, 70574, 46140, 62945, 65157, 68196, 71654, 74675]),
  (2870966, [85681, 68050, 82796, 52255, 54857, 71794, 60379, 41097, 87187, 55433, 105566, 46674, 61456, 108391, 86078, 103745, 59037, 79840, 79681, 61037, 76147, 89959, 38268, 92224, 78051, 98106, 70385, 83920, 18752, 86430, 42735, 69828, 59119, 41439, 47103, 70064, 94894, 71635, 68624, 122249]),
  (2933600, [79184, 96915, 102306, 98580, 75825, 73791, 52681, 29451, 84031, 91729, 40708, 111659, 106699, 48999, 43788, 73008, 48586, 90575, 66790, 61111, 49341, 87756, 45722, 51760, 64574, 105123, 107287, 94999, 88328, 51187, 65424, 52174, 56963, 94179, 78305, 65265, 76008, 85035, 52832, 84922]),
  (2834171, [51001, 59651, 65019, 93210, 20214, 60737, 68679, 91159, 31199, 58505, 20842, 91605, 80531, 96176, 55932, 80130, 95024, 77725, 67331, 101672, 51084, 73705, 59770, 75910, 99235, 56880, 40252, 80972, 78338, 64564, 67329, 84989, 29208, 76298, 75054, 77994, 98406, 57652, 119455, 100734]),
  (2919747, [69593, 57393, 91329, 59709, 113062, 70329, 86311, 46063, 64385, 96533, 67142, 74892, 106578, 116119, 99679, 70664, 72224, 84481, 86309, 39762, 77655, 48184, 76174, 91635, 89601, 38730, 48047, 99433, 94330, 65526, 38505, 65127, 75031, 77333, 59396, 50304, 28199, 75952, 107232, 40796]),
  (3009325, [87552, 51912, 96622, 74271, 88055, 112308, 104483, 83858, 67985, 102994, 93359, 69941, 88461, 32601, 46112, 33424, 84983, 47927, 88421, 115311, 85384, 85369, 55788, 102980, 56356, 87237, 70864, 94703, 44238, 42285, 78264, 85228, 70556, 45872, 64032, 91863, 83809, 66736, 87047, 40134]),
  (2755909, [80480, 74596, 94854, 54235, 80353, 68567, 50313, 35817, 41230, 63817, 96376, 87627, 35074, 53397, 55840, 44281, 59627, 81080, 64425, 50836, 98593, 78305, 79571, 32200, 51042, 32604, 79759, 27511, 85269, 86948, 88437, 93449, 59008, 69608, 77913, 98333, 78728, 58628, 121923, 85255]),
  (2694227, [40984, 84519, 65465, 44329, 99818, 42780, 70617, 80080, 56015, 69880, 69644, 67791, 37212, 61488, 57193, 42332, 89960, 84881, 83530, 72971, 0, 52070, 33335, 78043, 95215, 50638, 98550, 67736, 41931, 104006, 88493, 48468, 104786, 74542, 94371, 74035, 53922, 80171, 72438, 59988]),
  (2578712, [78321, 73878, 71734, 72183, 35266, 68450, 45976, 95311, 81407, 37814, 59081, 54098, 69928, 28775, 52966, 38919, 82082, 74567, 65655, 74413, 108585, 25220, 70757, 72569, 48976, 55430, 65644, 91593, 81359, 110291, 20923, 58163, 92606, 63097, 81076, 32601, 65648, 50508, 49359, 73483]),
  (2984704, [79530, 93568, 59702, 47831, 73388, 86388, 98234, 68541, 102791, 66550, 86847, 9423, 82021, 65264, 84917, 69321, 75534, 43254, 53728, 92749, 72621, 83147, 75728, 79900, 58102, 75159, 40766, 61297, 117141, 76460, 114961, 21750, 53572, 103185, 117582, 57242, 75491, 87621, 73186, 100212]),
  (2838741, [28181, 63871, 49831, 42016, 109828, 47956, 59109, 93519, 52711, 58840, 79343, 72515, 26013, 56101, 53964, 82281, 94918, 78692, 95538, 73736, 27577, 67497, 44872, 77644, 90469, 99187, 67446, 82146, 62693, 87219, 69513, 53327, 120923, 98810, 90681, 120203, 41653, 80282, 71513, 66123]),
  (2755846, [69915, 84944, 80350, 77640, 90735, 63287, 56654, 28095, 65293, 40784, 83065, 70757, 36331, 66904, 19749, 55975, 48154, 89230, 81513, 77401, 116482, 95374, 122096, 50795, 62028, 37083, 58637, 26922, 55975, 70498, 93966, 89651, 62832, 85293, 77525, 100263, 45687, 58870, 89757, 69336]),
  (2887946, [56194, 90458, 101406, 72022, 50007, 69348, 89906, 91040, 79979, 45860, 80038, 47980, 69307, 64816, 92888, 87189, 86789, 69439, 78691, 35269, 65867, 34698, 96383, 84282, 92008, 109252, 107332, 38540, 86833, 60154, 103900, 121318, 37744, 82937, 40685, 65531, 66702, 57779, 39014, 38361])
]
private def row3 : MatrixRow := [
  (2909838, [77664, 71625, 64395, 73931, 80912, 68202, 46735, 95763, 80110, 89090, 72231, 66120, 81663, 69976, 78316, 77848, 69571, 68689, 65237, 71225, 68495, 88522, 64244, 68170, 72035, 61898, 82288, 67007, 82875, 79307, 80063, 73269, 83420, 73467, 45286, 62128, 71354, 64882, 79760, 72065]),
  (3002899, [89824, 54723, 90274, 60506, 76944, 101933, 107860, 87869, 50425, 90817, 92401, 72765, 91879, 36169, 61270, 17083, 92111, 51540, 92052, 95405, 80407, 91815, 56297, 94512, 48838, 88752, 62814, 96661, 51090, 33338, 74874, 108707, 74666, 87274, 54682, 76227, 89707, 77637, 78475, 62276]),
  (2949298, [78690, 93260, 105773, 98301, 78762, 55481, 52505, 21066, 79470, 95650, 37810, 94483, 113818, 48183, 50942, 71043, 68446, 108874, 76130, 57358, 53973, 84145, 67355, 59173, 61246, 120145, 94433, 87844, 89662, 61641, 68780, 45979, 52351, 99294, 83944, 63193, 81754, 62243, 44984, 81114]),
  (2855912, [53118, 77291, 57558, 95198, 26735, 61359, 56080, 100041, 39888, 73559, 11776, 82823, 73547, 105895, 54414, 81248, 70137, 70203, 66924, 105442, 48147, 65460, 68407, 99946, 80649, 59808, 33850, 76240, 84443, 59905, 69736, 95604, 37858, 68599, 85155, 100446, 94802, 68801, 111968, 82852]),
  (2810755, [87215, 82080, 40818, 73742, 47867, 94993, 95832, 62190, 86281, 57734, 71624, 99213, 80738, 83106, 68161, 94514, 60080, 58238, 83334, 28243, 43025, 77889, 74288, 56637, 48812, 50012, 55241, 69303, 70820, 34980, 89300, 85709, 131327, 46794, 98289, 67992, 99680, 41532, 56920, 56202]),
  (2793408, [50139, 78276, 109386, 72494, 44985, 72169, 98712, 93717, 65569, 38838, 76796, 58593, 70905, 66876, 94395, 87130, 72411, 53165, 76657, 45430, 58603, 23229, 86818, 73479, 94581, 106185, 106408, 23597, 79787, 69824, 93942, 96118, 43809, 87586, 38530, 58176, 60680, 57976, 62657, 44780]),
  (2918854, [84030, 103253, 99963, 70724, 75747, 57422, 73646, 42732, 56357, 61667, 86543, 78604, 36922, 44884, 69792, 60010, 32769, 86640, 80680, 71953, 106759, 74043, 97478, 29008, 52680, 38406, 77693, 52133, 69286, 92047, 85768, 97673, 74531, 76229, 80161, 93539, 64005, 64399, 135262, 83416]),
  (2837549, [69405, 82636, 51962, 54731, 106784, 41075, 76487, 90002, 53109, 65200, 68269, 68050, 28332, 75927, 58353, 55118, 111119, 78142, 78934, 69718, 15554, 53233, 50010, 60873, 81435, 84118, 94390, 93795, 36154, 109911, 77644, 60830, 100997, 86398, 92525, 99772, 49239, 78851, 69758, 58709]),
  (2525984, [75717, 66824, 78515, 64504, 48450, 56380, 59992, 89750, 63580, 59624, 71099, 54906, 59369, 55649, 38309, 49444, 57374, 57655, 53837, 90348, 106140, 24989, 67171, 62489, 51699, 71354, 54172, 74076, 105856, 104415, 9079, 60006, 106399, 54624, 72905, 51341, 63991, 45151, 18340, 70461]),
  (2523465, [48854, 72557, 57924, 88991, 67190, 92275, 47080, 78508, 98182, 46153, 52335, 59215, 74591, 42671, 13288, 47369, 78030, 60771, 51752, 80388, 105099, 32024, 90252, 75912, 64007, 50836, 48195, 67362, 56518, 107560, 13344, 63361, 88696, 64399, 55079, 51851, 70425, 57624, 30222, 72575]),
  (2796321, [40433, 51458, 58829, 33633, 116309, 39177, 82140, 79795, 70411, 58880, 62909, 94781, 49368, 47512, 53454, 88182, 83772, 77535, 90274, 83154, 19677, 57651, 20616, 86390, 84051, 68851, 84352, 60477, 49834, 98350, 84965, 73433, 102854, 65340, 100736, 87698, 30221, 97154, 65359, 96306]),
  (2833375, [95053, 86728, 82795, 70778, 78829, 62269, 53550, 33458, 51822, 77014, 94470, 84702, 22470, 42076, 68986, 52195, 61403, 90993, 87707, 49813, 119329, 74970, 78977, 41064, 71271, 38735, 58551, 37650, 82291, 78480, 87176, 83129, 56954, 78104, 77056, 106154, 65308, 52499, 115236, 83330])
]
private def row4 : MatrixRow := [
  (2853789, [64847, 72517, 75164, 66425, 83212, 59385, 56791, 98469, 78593, 85797, 64121, 70988, 80228, 66165, 78564, 77547, 70055, 74781, 71916, 73609, 78146, 81673, 79067, 50747, 70828, 58113, 59203, 74353, 67075, 75699, 87073, 66629, 76716, 78512, 48443, 62664, 72987, 62892, 62157, 71638]),
  (2683968, [52837, 72883, 81354, 71486, 69668, 54867, 34160, 53481, 78069, 43254, 111698, 24563, 54688, 104265, 83152, 76619, 47801, 68565, 80092, 41795, 75877, 97306, 36504, 74470, 75687, 85467, 51512, 106519, 33317, 62066, 56477, 73364, 52356, 40185, 69371, 80460, 95130, 76805, 53864, 81934]),
  (2786462, [72225, 31654, 62162, 102804, 49756, 57215, 84822, 59618, 53589, 86375, 69362, 63899, 43868, 42340, 119763, 81106, 77003, 94589, 27173, 83511, 69497, 93829, 109399, 81016, 66684, 55659, 86526, 65903, 56233, 57485, 57580, 67371, 75158, 56341, 77350, 85410, 52558, 112375, 42181, 55073]),
  (2770185, [54762, 76991, 103646, 63419, 57662, 64759, 54160, 59948, 85350, 24289, 108587, 51077, 67887, 91774, 88376, 83600, 36579, 68289, 79729, 49850, 65084, 95776, 52565, 72062, 86956, 100871, 33088, 86078, 25269, 71436, 47306, 67407, 59767, 47735, 52582, 78604, 94453, 94028, 72616, 95768]),
  (2979164, [87337, 65974, 43809, 78146, 51607, 101656, 89632, 73567, 78787, 59285, 71086, 97142, 84451, 86335, 77073, 100885, 71217, 85105, 83653, 37418, 70073, 76471, 77788, 53845, 65780, 84563, 57951, 60980, 63518, 55930, 95781, 81482, 133394, 45321, 117635, 56683, 96229, 37823, 69595, 54157]),
  (3068077, [90833, 47684, 84995, 84213, 96003, 96240, 105807, 90668, 69171, 93278, 108143, 78244, 87670, 48268, 64133, 22339, 90696, 67321, 96501, 120193, 89166, 77992, 48074, 90253, 71020, 99741, 54964, 70403, 48818, 34266, 78159, 92913, 72775, 60977, 61899, 86806, 77865, 63416, 73954, 72216]),
  (2981487, [73741, 96790, 75956, 103493, 78197, 45447, 67388, 27104, 80530, 91236, 47399, 105889, 118376, 59933, 45474, 65929, 58030, 91722, 97130, 59647, 67805, 78769, 62594, 62476, 64620, 106647, 107482, 77984, 88983, 74201, 72014, 48454, 52622, 75992, 71107, 76186, 89755, 95411, 39505, 79469]),
  (2977411, [61128, 58313, 59437, 103315, 34017, 59854, 56598, 87798, 42239, 62293, 22080, 72734, 72018, 105853, 50381, 90096, 82976, 85394, 83683, 108870, 61086, 67204, 69733, 99416, 95423, 58329, 51004, 85716, 105422, 70223, 78902, 79809, 57174, 68064, 64025, 110099, 98671, 59225, 111195, 87614]),
  (2935370, [109210, 65349, 50483, 66234, 61367, 57472, 86745, 68292, 124505, 77883, 96120, 28476, 68437, 77260, 74575, 76937, 63828, 37484, 54566, 92131, 68589, 51501, 71816, 76419, 64589, 74405, 52250, 58325, 98126, 78302, 110015, 22752, 51490, 108478, 110002, 46187, 76136, 104996, 88701, 84937]),
  (2929540, [72817, 98360, 88321, 74949, 62637, 87279, 89884, 90685, 78829, 48817, 83679, 63449, 62768, 59931, 93038, 105323, 80717, 59136, 71417, 48236, 67753, 29929, 69898, 85808, 101717, 99816, 99085, 39766, 103157, 80474, 94204, 121781, 23962, 79106, 35241, 76415, 66270, 52658, 44563, 37665]),
  (2800194, [93357, 108772, 76780, 61147, 83785, 63905, 61659, 38907, 27029, 56874, 81792, 76992, 41395, 56601, 56143, 57249, 38976, 66217, 82511, 59531, 114230, 87461, 98715, 31724, 60375, 42214, 79949, 24665, 71506, 79089, 84171, 89275, 62332, 71127, 79461, 103966, 58375, 64047, 121849, 86041])
]
private def row5 : MatrixRow := [
  (2891428, [63133, 74297, 74595, 57802, 69928, 77093, 54901, 102107, 75907, 103432, 66536, 71965, 77567, 80631, 66385, 75877, 63491, 76352, 67526, 70167, 79009, 80453, 79392, 55240, 67354, 63456, 68800, 70774, 63159, 77150, 82051, 68430, 73946, 75720, 61179, 81156, 68821, 74116, 63437, 68093]),
  (2718127, [54384, 80417, 84180, 59179, 70332, 64072, 31051, 55095, 72409, 20638, 111512, 45931, 72005, 108544, 79651, 79636, 54398, 68351, 62289, 60443, 77405, 105812, 30497, 83046, 56571, 82962, 61612, 95595, 40771, 69704, 57656, 77636, 58837, 40338, 49420, 80975, 85989, 94176, 61315, 73293]),
  (2770818, [84192, 22524, 53459, 95437, 64052, 62583, 67968, 58143, 68748, 79476, 58695, 73606, 43709, 38432, 139086, 84995, 74072, 84106, 38483, 86632, 66540, 93597, 115936, 82734, 72886, 63231, 77459, 65762, 47894, 57431, 54754, 63096, 64387, 62162, 77237, 79041, 51902, 88264, 43930, 64177]),
  (2936914, [67209, 86957, 78451, 63307, 113248, 84085, 99337, 71145, 69194, 89981, 79233, 81247, 75766, 94173, 82389, 81272, 79881, 106080, 79543, 37617, 93206, 59188, 73239, 116092, 77601, 40196, 47532, 82166, 93750, 51656, 29924, 49492, 55053, 76891, 70132, 43629, 37041, 78702, 96285, 45024]),
  (2935365, [93286, 74865, 38949, 68772, 44488, 80716, 102399, 67294, 91968, 53381, 76532, 100335, 94520, 90680, 71954, 84950, 81043, 64786, 81002, 32448, 62838, 96971, 78249, 68951, 61688, 56712, 57865, 56883, 72671, 60928, 81084, 80393, 129599, 56011, 100244, 75796, 102365, 37025, 56689, 48035]),
  (3073609, [82169, 30192, 93292, 76885, 82186, 100143, 95366, 83721, 56859, 83015, 99260, 64863, 82390, 53438, 55145, 25902, 64216, 53313, 102304, 119682, 86477, 85142, 66686, 98837, 82813, 101553, 69901, 83478, 66435, 38109, 74438, 89453, 99157, 89822, 51565, 81650, 95047, 71202, 80251, 57252]),
  (2913845, [75008, 89303, 76102, 119438, 90024, 61954, 67763, 22450, 107217, 80807, 29609, 97192, 101392, 54419, 18951, 76621, 59965, 92347, 67071, 56801, 62581, 90598, 69729, 69081, 68862, 118744, 84133, 74555, 68527, 76871, 71775, 62466, 52453, 92626, 56590, 73212, 60953, 85965, 49944, 79746]),
  (2668904, [73765, 70835, 69937, 74649, 52958, 87185, 54189, 90451, 96000, 52834, 54866, 50021, 70108, 39740, 49460, 44664, 76038, 63794, 69546, 80978, 100197, 18767, 76234, 70344, 52615, 56874, 69044, 79354, 85692, 114032, 5744, 79898, 95173, 41536, 78672, 51757, 67421, 65459, 39796, 98277]),
  (3064676, [83586, 99496, 53653, 70422, 76988, 84138, 87475, 72787, 93752, 63894, 92463, 22516, 83734, 73282, 98141, 72877, 77860, 36421, 56677, 89207, 69241, 73878, 78455, 72453, 56528, 80171, 47193, 64587, 105145, 87978, 108756, 30028, 60263, 110677, 105613, 63321, 78119, 101149, 83655, 98097]),
  (2857449, [56111, 80855, 87560, 77988, 50634, 51595, 95326, 97095, 76284, 45613, 87181, 71553, 66672, 70875, 82804, 101975, 72672, 57351, 74121, 52719, 74025, 7750, 85482, 71461, 67815, 100886, 106154, 55704, 86138, 60590, 103051, 110908, 37548, 82837, 44807, 74629, 70781, 71752, 59329, 28818])
]
private def row6 : MatrixRow := [
  (2842645, [57833, 77245, 76705, 55242, 70833, 70321, 65562, 98092, 81334, 92692, 67803, 73239, 77582, 70051, 68121, 81121, 67530, 66322, 73949, 73111, 76380, 77957, 85600, 51870, 68805, 61271, 74996, 75135, 60349, 71275, 81081, 54313, 69136, 66452, 48432, 78621, 69408, 67075, 68038, 71763]),
  (2760579, [65593, 29356, 54015, 91006, 69423, 76004, 78788, 56301, 50785, 87404, 56995, 59959, 33486, 52727, 127350, 76059, 77128, 88660, 47107, 88310, 67656, 99377, 111104, 58574, 70642, 69750, 72407, 56692, 67360, 60055, 42756, 71901, 63853, 61329, 81937, 86334, 72236, 99684, 22198, 58278]),
  (2914853, [51898, 74313, 37767, 99155, 22148, 44447, 81466, 84594, 45526, 69284, 42421, 76627, 80631, 101182, 56924, 77205, 80584, 98462, 82091, 112890, 60889, 69959, 56175, 78716, 95049, 53045, 55778, 84400, 99975, 71573, 72128, 72660, 41436, 71631, 68939, 89414, 114066, 67791, 98341, 73273]),
  (2956770, [55446, 56686, 68570, 53894, 111443, 93345, 77523, 55617, 58384, 83257, 87984, 86302, 77437, 113463, 77675, 90037, 79226, 88429, 101339, 54441, 84446, 64182, 88141, 92126, 91660, 59104, 59345, 91593, 109309, 48721, 30276, 52103, 70908, 81983, 69211, 46570, 23697, 80294, 93425, 49178]),
  (2816534, [81582, 77482, 35560, 83131, 67318, 104503, 92736, 42594, 107921, 43323, 55572, 97950, 80670, 95662, 59656, 80113, 82887, 70021, 64391, 44966, 61546, 82211, 81371, 67583, 59280, 46997, 54082, 48716, 51055, 51150, 94184, 78736, 131835, 54618, 71907, 73123, 88266, 32516, 57683, 61637]),
  (2997893, [84978, 31864, 75858, 97267, 97084, 99593, 91079, 87441, 51349, 98894, 109702, 73006, 106153, 35560, 47627, 34870, 81909, 54165, 99183, 106318, 74406, 75402, 58655, 89627, 69389, 97870, 58019, 70729, 37141, 57111, 90012, 95128, 75558, 42577, 62989, 54394, 81886, 77199, 88775, 77126]),
  (2830136, [60157, 88181, 54519, 47680, 102023, 38554, 84347, 85274, 48527, 68449, 69804, 69051, 29615, 67178, 57614, 53776, 99482, 78378, 100782, 66124, 13278, 62965, 37481, 75099, 92328, 60864, 118374, 78656, 27885, 104863, 74859, 62624, 102890, 89228, 102948, 83087, 60381, 79354, 66294, 67163]),
  (2572535, [86937, 66297, 63688, 83675, 56848, 49802, 55374, 91210, 72482, 51416, 74614, 68318, 63255, 58280, 36991, 51225, 62751, 36357, 62525, 84361, 92692, 17942, 87467, 63852, 52507, 72146, 58857, 78299, 89352, 105091, 6409, 65585, 92287, 62646, 67147, 43604, 69906, 58092, 36208, 76040]),
  (2993561, [69179, 79263, 43113, 45102, 72333, 92750, 87526, 56176, 100510, 63397, 83214, 34278, 85819, 66641, 87656, 77505, 63971, 41470, 27188, 106084, 83512, 58741, 74003, 80048, 90931, 93021, 47350, 67391, 105392, 88329, 122666, 30104, 68562, 104987, 101492, 56676, 68822, 85085, 83437, 99837])
]
private def row7 : MatrixRow := [
  (2857980, [68115, 66193, 65891, 58781, 77546, 73576, 52924, 97697, 79747, 86928, 66321, 72933, 81022, 73167, 61530, 79237, 71391, 76636, 67517, 63730, 73564, 83917, 82359, 56936, 69605, 72689, 69315, 67220, 78198, 75050, 87357, 58295, 72298, 63307, 42782, 78724, 68925, 74557, 70486, 71514]),
  (2954538, [87750, 40338, 73716, 81323, 99524, 95227, 91904, 57276, 73867, 83968, 93735, 61559, 103042, 56535, 47604, 17345, 99541, 55525, 89234, 114678, 72930, 81804, 65081, 100274, 60164, 92676, 60841, 70150, 43373, 46966, 87140, 107955, 75737, 65742, 41336, 86623, 73111, 58109, 75478, 65357]),
  (2961373, [77769, 69873, 95206, 118358, 82749, 59887, 54612, 34529, 83934, 90830, 39180, 115575, 118956, 58160, 46443, 72420, 42990, 90965, 80033, 54075, 61985, 68501, 45453, 62005, 64620, 114756, 96389, 70837, 76445, 74350, 69686, 58731, 56014, 88247, 99178, 73625, 69674, 88941, 54429, 80963]),
  (2853450, [62366, 80346, 53414, 102218, 21359, 52416, 59091, 87633, 43519, 90602, 35604, 92291, 56511, 82065, 60211, 78033, 101089, 72923, 74340, 87184, 65990, 66484, 50192, 102171, 102431, 49331, 43409, 82955, 89528, 53241, 72130, 75432, 34694, 63834, 74372, 90352, 87888, 49483, 107855, 98463]),
  (2953714, [44316, 73499, 62336, 49391, 98681, 77276, 111009, 45896, 42615, 80338, 85216, 74344, 102713, 114361, 87617, 71388, 75126, 105578, 116413, 55502, 85757, 67481, 87190, 86831, 77888, 36998, 77777, 103119, 99845, 76742, 41708, 46966, 66819, 78427, 56852, 38452, 40782, 72378, 91145, 46942]),
  (2881647, [63846, 94644, 102613, 78951, 45584, 82008, 99066, 88307, 69488, 45225, 90129, 54096, 52159, 69306, 87008, 104427, 87587, 69245, 51967, 59748, 79050, 29201, 67679, 69483, 103551, 104214, 108255, 32567, 95812, 61703, 95015, 107159, 46000, 96237, 35910, 68380, 53588, 53997, 44209, 34233]),
  (2852258, [98381, 77839, 76649, 54092, 91929, 61598, 55202, 28396, 52836, 59251, 92335, 78847, 34157, 56712, 47339, 56812, 45825, 88537, 73199, 70087, 97847, 72722, 104684, 42512, 52575, 43859, 79609, 31170, 80303, 92868, 80562, 104131, 59769, 83163, 79743, 96727, 84337, 60494, 123474, 81686]),
  (2749688, [43481, 71130, 53780, 49524, 110729, 42941, 70442, 95814, 67107, 63953, 60152, 68741, 21031, 67452, 51494, 55959, 91076, 62036, 86833, 64451, 6533, 52618, 44915, 75228, 73940, 77251, 103855, 76283, 39150, 92700, 67967, 56541, 110382, 86990, 98954, 94393, 40589, 86547, 87637, 79089])
]
private def row8 : MatrixRow := [
  (2854381, [63146, 73856, 67453, 62036, 80149, 67373, 50855, 91261, 89091, 93232, 68807, 82869, 76256, 75690, 73774, 79538, 72494, 62131, 70755, 74699, 75964, 77733, 86720, 49037, 78230, 63034, 59722, 71907, 62805, 68222, 80598, 69493, 66159, 74701, 51362, 67708, 72309, 67031, 65487, 70694]),
  (2813314, [47334, 87819, 94582, 59011, 73930, 67240, 25798, 55784, 86414, 27580, 108930, 39748, 74394, 101983, 87688, 80560, 55462, 65848, 79899, 51419, 75297, 86362, 50978, 86764, 64924, 83281, 68505, 104325, 34891, 55034, 56591, 82657, 52085, 37326, 79606, 90774, 95908, 85705, 62219, 88659]),
  (2746683, [78717, 26451, 57689, 88175, 62614, 65992, 79140, 75294, 58043, 78957, 60063, 73753, 50183, 35566, 118316, 73133, 53042, 86126, 27892, 70727, 60929, 96108, 114166, 86733, 73686, 53697, 92201, 60318, 57940, 44951, 52302, 68945, 60389, 57122, 88104, 95317, 50602, 94456, 39815, 79029]),
  (2681134, [77362, 30634, 42874, 92967, 54924, 59717, 77738, 61569, 38761, 79591, 65801, 79518, 51106, 58078, 129250, 63262, 73145, 58091, 40344, 68096, 62557, 94406, 111049, 77485, 51905, 68171, 93152, 78333, 64612, 52226, 61811, 52755, 53192, 51144, 78626, 99287, 41041, 75821, 35374, 75359]),
  (2972876, [108964, 92703, 42582, 71425, 64520, 106898, 103121, 78017, 80372, 33739, 68538, 111900, 81780, 108367, 73205, 85877, 73118, 82755, 65617, 54440, 60119, 102615, 64589, 54724, 59752, 62594, 59434, 51832, 77017, 55309, 81561, 73884, 134187, 48221, 90483, 60674, 103332, 37027, 48598, 58986]),
  (3052384, [87838, 44579, 92122, 80256, 97510, 94041, 103425, 73500, 64943, 90788, 83950, 72532, 92536, 52104, 76252, 21680, 82930, 34933, 100060, 129958, 88963, 72787, 61383, 95747, 62073, 91937, 77363, 79546, 41807, 35027, 71243, 96676, 89728, 75453, 48166, 70686, 97955, 71972, 88885, 59050]),
  (3053013, [94921, 78250, 100363, 114117, 77611, 75110, 58028, 14430, 96846, 105439, 41452, 99713, 104650, 56648, 65694, 82987, 62842, 95546, 81632, 56343, 44162, 67776, 48596, 45613, 67330, 117516, 85003, 78772, 88553, 87569, 52665, 68879, 71636, 103942, 64052, 78820, 65869, 93643, 54845, 105150])
]
private def row9 : MatrixRow := [
  (2884154, [73230, 81065, 76272, 58752, 71472, 70456, 49403, 103367, 75037, 94225, 63344, 70592, 82380, 80558, 69211, 78332, 75670, 68541, 70983, 73924, 77035, 85618, 79306, 56235, 65059, 61665, 70750, 66299, 60719, 66478, 79832, 67664, 70352, 82582, 65069, 70900, 62178, 70341, 62272, 76986]),
  (2698035, [67683, 81598, 99051, 50403, 59963, 43520, 39824, 51833, 80272, 32645, 113189, 42383, 72116, 102094, 84195, 78197, 53185, 60443, 60573, 54644, 72414, 102588, 36459, 75082, 84337, 82238, 53033, 104587, 39450, 57632, 44457, 68344, 54093, 44318, 62037, 84777, 90876, 76334, 60170, 76998]),
  (2681325, [63600, 17530, 46697, 82565, 52600, 74385, 72550, 68027, 52844, 65621, 63436, 78737, 63653, 49312, 134188, 61800, 52171, 88689, 24448, 77617, 58753, 87995, 110344, 79779, 51163, 69211, 94194, 60502, 60062, 57999, 55401, 61346, 61017, 66412, 69463, 96505, 45817, 87398, 48830, 68664]),
  (2972905, [80062, 42903, 80353, 65183, 122703, 84546, 92218, 61218, 55372, 81885, 64012, 67017, 96717, 117295, 73473, 91377, 79436, 73543, 94520, 37059, 83860, 69230, 92099, 100958, 85413, 45062, 68992, 94515, 96397, 76633, 43970, 56479, 65069, 61604, 58095, 42999, 27783, 86036, 109235, 47584]),
  (2996256, [114061, 79499, 49961, 86888, 43613, 104166, 94961, 57602, 89709, 55485, 81740, 104842, 80975, 94332, 77146, 107396, 85055, 68955, 81759, 47319, 59859, 72835, 70247, 51055, 75175, 50701, 75572, 61242, 60498, 48528, 83088, 66873, 139138, 43036, 86206, 71781, 94684, 42636, 59173, 78465]),
  (3084920, [89103, 68399, 62035, 93937, 101954, 88642, 88091, 90562, 60345, 90054, 109948, 74986, 98228, 43576, 75125, 16212, 73923, 56319, 78236, 116587, 75982, 88071, 60847, 95084, 86650, 97216, 68339, 80691, 47174, 46700, 61975, 112159, 94068, 79049, 40125, 64309, 89159, 63657, 87545, 69858])
]
private def row10 : MatrixRow := [
  (2881644, [53549, 66563, 75390, 65879, 80860, 67367, 50709, 99854, 72155, 86994, 72032, 76174, 77899, 78056, 73468, 83550, 78878, 71721, 66723, 72160, 79988, 83260, 78918, 48383, 61949, 65717, 72976, 74057, 71002, 65637, 81914, 68426, 75590, 83514, 56996, 62269, 75124, 65985, 64843, 75115]),
  (2690608, [60244, 64333, 77969, 43795, 66752, 71834, 28795, 62908, 100166, 30491, 103640, 59322, 69870, 105213, 72990, 72521, 45263, 66397, 61813, 51034, 87773, 92107, 23814, 68620, 85855, 87257, 51861, 92251, 35187, 55787, 48799, 81820, 39488, 44288, 78209, 90537, 84196, 96975, 65935, 64499]),
  (2832499, [51347, 64707, 48736, 99675, 23870, 62144, 70836, 79465, 49132, 73729, 17473, 72722, 72751, 102985, 52033, 85391, 79136, 85930, 84904, 112671, 43004, 61546, 63797, 75372, 97820, 52751, 43854, 72276, 77302, 60650, 64813, 96277, 40784, 63355, 60679, 79032, 99142, 72651, 117775, 99982]),
  (3013359, [68323, 69627, 61808, 72092, 114551, 89050, 94089, 58889, 74583, 97534, 84829, 70643, 90322, 107771, 84667, 84918, 74130, 87235, 87403, 36882, 81690, 66137, 86848, 98629, 84890, 46299, 82394, 107410, 93925, 70890, 20704, 55553, 63254, 69005, 63726, 46135, 24994, 67524, 120411, 53595]),
  (2945334, [81757, 91292, 36079, 81833, 56848, 96431, 100863, 66777, 87783, 54191, 76689, 110491, 83630, 84013, 81900, 97129, 79976, 61351, 72835, 35723, 53367, 95587, 72683, 67056, 46901, 65495, 45642, 53962, 75090, 55810, 82911, 72160, 140451, 45093, 107184, 74546, 103024, 39437, 62223, 49121])
]
private def row11 : MatrixRow := [
  (2903191, [64328, 76761, 73600, 56683, 73047, 60063, 47323, 89969, 86410, 96492, 73328, 87313, 76643, 72525, 73564, 73836, 80443, 73760, 74457, 77343, 73164, 73533, 87155, 68045, 75168, 54786, 70284, 69166, 62643, 61030, 75693, 75401, 68731, 83935, 71213, 61513, 77991, 68181, 58733, 78938]),
  (3000713, [80366, 112153, 92764, 117407, 76530, 55203, 59079, 32842, 89653, 89140, 38164, 96454, 112360, 43575, 69518, 60505, 56020, 102022, 70050, 48047, 49102, 88382, 67532, 51293, 74952, 125831, 80158, 87883, 85160, 80468, 61185, 55727, 67558, 92376, 66831, 69857, 63999, 87653, 66909, 76005]),
  (2839057, [52846, 75016, 55839, 92023, 21497, 50354, 75672, 83844, 34824, 78857, 9501, 61126, 77497, 109913, 52220, 80467, 97584, 79000, 53297, 103002, 61816, 75255, 56896, 81990, 100040, 65030, 45193, 58702, 84781, 63055, 59743, 97346, 52253, 64737, 75881, 86860, 95846, 73810, 118837, 76607]),
  (2979968, [72334, 73043, 86959, 68630, 130052, 97252, 97838, 55853, 56201, 84940, 77895, 88395, 68960, 127329, 76790, 86981, 76294, 86579, 79721, 62494, 78938, 54719, 85603, 88940, 77650, 39511, 70580, 94351, 102015, 58551, 32466, 54714, 57057, 58565, 56195, 31057, 43036, 93487, 97130, 50863])
]
private def row12 : MatrixRow := [
  (2941929, [59977, 68974, 87803, 56897, 58565, 73087, 52528, 76792, 73244, 92790, 66588, 89251, 72435, 76450, 71879, 79822, 80460, 70822, 70190, 71097, 84158, 81562, 77056, 78164, 59647, 63288, 70599, 75664, 65673, 79509, 92513, 85323, 75486, 81273, 81098, 60982, 66301, 76599, 61261, 76122]),
  (2618607, [64073, 80016, 82645, 47824, 67936, 55655, 33672, 55471, 68909, 53009, 89942, 26607, 55336, 109622, 73295, 52975, 28014, 65858, 59421, 42948, 67849, 82569, 49761, 86506, 83154, 89807, 79394, 108718, 43689, 35449, 79575, 77153, 59074, 29446, 62651, 52779, 94408, 62855, 62901, 97641]),
  (2652968, [70366, 14824, 71196, 76067, 59254, 68668, 87633, 70981, 77846, 80017, 61516, 79409, 49100, 41794, 109979, 68156, 82803, 79086, 34147, 84424, 47457, 112686, 96969, 75053, 44372, 62947, 105017, 72773, 68013, 65020, 57850, 32548, 35743, 41637, 56664, 87350, 53890, 47945, 61160, 60608])
]
private def row13 : MatrixRow := [
  (2860212, [62929, 71941, 82373, 45170, 55970, 87057, 61815, 89203, 77980, 95353, 68436, 82790, 77395, 74882, 59048, 76586, 74362, 69850, 61975, 70876, 73482, 73770, 82151, 65809, 56587, 73560, 77070, 75485, 56337, 82939, 82109, 61683, 65994, 70670, 66069, 72522, 68452, 68938, 73857, 66737]),
  (2578951, [58322, 76741, 84195, 46049, 59350, 69566, 23705, 38780, 88623, 36976, 84509, 41834, 78800, 87489, 84637, 68240, 45927, 52028, 56419, 60411, 80042, 96672, 6199, 60672, 82768, 60106, 84507, 104576, 46766, 49951, 65012, 85951, 55324, 36110, 75717, 60964, 81136, 74413, 67354, 62110])
]
private def row14 : MatrixRow := [
  (2921612, [82511, 69775, 76012, 49512, 60600, 79443, 67959, 94517, 72910, 96016, 67544, 69838, 74072, 71880, 61311, 82050, 71306, 80848, 73081, 66419, 78391, 82952, 75403, 70127, 58659, 62325, 70137, 78887, 53872, 76781, 76692, 79498, 64635, 88957, 80035, 62650, 77359, 82535, 66728, 67385])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private theorem packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 71375 (40 * (71375 * 71375))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 71375 (40 * (71375 * 71375)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private theorem packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 71375 (40 * (71375 * 71375))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 71375 (40 * (71375 * 71375)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private theorem packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 71375 (40 * (71375 * 71375))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 71375 (40 * (71375 * 71375)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x003befb : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x003befb : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x003befb : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x003befb : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x003befb : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x003befb : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 71375 40 certificate certificateShape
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

end Mask03BEFB

namespace Mask03BEFD

private def points : List Nat := [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 40000, 40000, 40000, 40000, 40000, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 20000, 20000, 20000, 20000, 20000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 10. -/
private def E7 : List Nat := [0, 2, 3, 5, 6, 7, 15, 17]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 10), (2, 11), (4, 12), (5, 13), (6, 14), (12, 0), (14, 1)]
private def A7 : List (List Int) := [
  [92, 34], [], [], [-1045, -4975, -26130],
  [], [3511, -18058, 12066], [-191, -207], [-162, -661],
  [], [], [-119, -58], [5155, -26796, 17713],
  [11221, 20146], [-8530, -20578, -6850], [-224, -923], [],
  [], [], [], [11011, 19671],
  [-8705, -21066, -7009], [-958, -5082, -26408], [], [1172, 255],
  [], [], [], [],
  [], [22, -22], [], [1273, 734],
  [], [], [], [],
  [-87, -94], [], [], [],
  [], [], [], [],
  [], [], [2069, 1522], [],
  [], [], [], [],
  [], [], [-417, -2274, -11546], [5035, -26130, 17042],
  [], [], [], [],
  [], [], [], [-3932, -9434, -3152]]
private def B7 : List (List Int) := [
  [], [], [5598, -18715, 19817, -493], [],
  [], [], [8078, -12341, -14738, -5928], [19973, 696, 11566],
  [7896, -17317, 21839, 2178], [], [], [],
  [], [], [-1559, 1414], [9405, -13922, -17252, -7527],
  [], [-33539, -12338, 9129], [], [],
  [], [], [22382, 331, 12872], [-20928, 3665],
  [133, -599], [1414, -3991], [-638, -6403], [],
  [], [], [], [],
  [], [1326, -4184], [1665, -4588], [-26112, -9630, 7107],
  [], [], [], [],
  [-613, -5724], [241, -1119], [1190, -3682], [7196, -19407, 22383, 857],
  [-25328, -9307, 6894], [], [], [],
  [], [], [], [8324, -12178, -15419, -7048],
  [], [16173, 759, 9391], [], [],
  [], [], [], [-1806, 1623],
  [-25265, 4421], [8053, -11833, -14986, -6871], [9116, -22517, 26874, 1772], []]
private def w7 : List Nat := [44998, 77804, 81272, 84549, 120000, 94141, 96500, 93316, 0, 45000, 51976, 66185, 92447, 92776, 119732, 88171, 0, 0, 45000, 92519, 90373, 83043, 86662, 97357, 0, 0, 0, 45000, 78745, 73491, 94749, 119596, 0, 0, 0, 0, 44998, 81217, 120000, 87106, 0, 0, 0, 0, 0, 45000, 102153, 96166, 0, 0, 0, 0, 0, 0, 38066, 4298, 0, 0, 0, 0, 0, 0, 0, 39279]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 4 = true := by decide
private theorem fast7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.fastRow E7 (SevenPointCertificate.resZ E7 A7 B7 w7)) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7 fast7

/-! Shift 11. -/
private def E8 : List Nat := [0, 2, 4, 5, 6, 9, 16, 17]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 11), (3, 8), (4, 13), (5, 14), (7, 12), (13, 1), (14, 2)]
private def A8 : List (List Int) := [
  [], [], [30, -99], [-18164, -16397],
  [22552, 13080], [-4606, 31, -24121], [357, -2413], [],
  [], [-88, -192], [], [1613, -1657],
  [18832, -24114, -12809], [19191, 11194], [], [],
  [], [], [], [-4625, 33, -24214],
  [-16527, -14905], [12537, -16062, -8579], [], [-145, 984],
  [], [], [], [693, 2],
  [], [], [-57, -307], [-214, -951],
  [], [], [], [],
  [], [605, 230], [-693, -2377], [],
  [], [], [], [],
  [], [], [], [154, -664],
  [], [], [], [],
  [], [], [584, -712], [15470, -19664, -10507],
  [], [], [], [],
  [], [], [], [-1394, 9, -7414]]
private def B8 : List (List Int) := [
  [], [], [6933, -13752, 487, -30552], [],
  [], [], [], [-24550, 1330, 4634],
  [-22561, 20090, -5078], [], [], [],
  [], [], [14904, -23378, 511], [-3534, 10159],
  [], [-18122, 17996, -5831], [], [],
  [], [], [-17879, 1498, 3101], [-3656, -2654, -21354],
  [-10905, 468], [], [1999, -3577], [],
  [], [5238, -10627, 935, -23641], [], [],
  [2431, -4449], [1935, -2256], [-195, 1752], [6234, -12163, -79, -26976],
  [], [-23634, 22148, -6350], [], [],
  [2296, -2636], [-136, 1586], [-8188, 318], [],
  [], [], [], [],
  [], [], [], [15586, -24176, 728],
  [-4202, 12012], [-4211, -2758, -24824], [], [],
  [], [], [], [-4702, -3118, -27563],
  [10999, -17056, 631], [-24119, 1431, 4476], [6539, -13638, 1029, -29907], []]
private def w8 : List Nat := [45000, 73080, 61456, 84102, 84730, 89235, 119701, 88702, 0, 44996, 85686, 119731, 64545, 95192, 81553, 114215, 0, 0, 45000, 88774, 95078, 92203, 103424, 96128, 0, 0, 0, 44975, 74274, 84992, 78598, 80373, 0, 0, 0, 0, 45000, 65507, 111595, 99385, 0, 0, 0, 0, 0, 45000, 87921, 89786, 0, 0, 0, 0, 0, 0, 44956, 26965, 0, 0, 0, 0, 0, 0, 0, 42152]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 4 = true := by decide
private theorem fast8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.fastRow E8 (SevenPointCertificate.resZ E8 A8 B8 w8)) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8 fast8

/-! Shift 12. -/
private def E9 : List Nat := [0, 3, 4, 5, 9, 15, 16, 17]
private def I9 : List (Nat × Nat) := [(0, 10), (2, 8), (3, 9), (4, 14), (7, 13), (12, 1), (13, 2), (14, 3)]
private def A9 : List (List Int) := [
  [], [-1481, 183], [], [-1110, 2380],
  [-3836, -14657, -15939], [-1895, -2517, -13952], [4741, 2154], [],
  [], [], [], [16634, 2109, -15594],
  [-4303, 12682, -11000], [], [-53, 127], [-2170, -2380, -14847],
  [], [], [1003, -140], [-3824, -15301, -16798],
  [16609, 2102, -15398], [-1159, 2209], [-1966, -2610, -14425], [1537, 556],
  [], [], [], [],
  [], [901, 1130], [-1471, 11], [],
  [], [], [], [],
  [], [], [533, 616], [-3157, 127],
  [], [], [], [],
  [], [-558, 1033], [], [-3302, 9725, -8223],
  [], [], [], [],
  [], [], [-1861, 5607, -5103], [12359, 1646, -11304],
  [], [], [], [],
  [], [], [], [-1597, -6959, -7736]]
private def B9 : List (List Int) := [
  [], [21722, -12350], [-9764, -8875, 16576, 2420, -19503], [],
  [], [-7832, -25682], [-4900, 24676], [411, -22855, 1478, -16706],
  [], [], [], [],
  [], [179, -23038, 1645, -17558], [13862, 15466, -3207, -14999], [25436, 903, -13621],
  [], [-4900, -11860, 18550, 3361, -17064], [], [],
  [], [-4758, 24338], [1002, -23898, 1683, -17182], [12802, 14571, -3181, -14301],
  [537, -956], [], [-471, -457], [],
  [-9617, -13990, 23495, 3929, -24423], [], [], [],
  [], [-330, -444], [-29, -1], [],
  [], [], [], [],
  [], [], [], [-8664, -28388],
  [24101, 831, -12951], [], [], [],
  [], [], [], [18928, 696, -10316],
  [13824, 15470, -2925, -14967], [-7780, -8936, 15869, 2456, -17448], [], [],
  [], [], [], [12183, 13613, -3044, -13528],
  [419, -16020, 1153, -12004], [19518, -11044], [-6457, -9783, 16572, 2694, -16627], []]
private def w9 : List Nat := [45000, 88669, 78245, 119594, 95818, 73723, 86997, 79810, 0, 45000, 79437, 93783, 104966, 77911, 86668, 66790, 0, 0, 44948, 93431, 94129, 88939, 65551, 90323, 0, 0, 0, 45000, 47392, 75848, 96632, 93699, 0, 0, 0, 0, 45000, 82536, 86817, 99387, 0, 0, 0, 0, 0, 44930, 84866, 86198, 0, 0, 0, 0, 0, 0, 41952, 71049, 0, 0, 0, 0, 0, 0, 0, 39457]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private theorem fast9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.fastRow E9 (SevenPointCertificate.resZ E9 A9 B9 w9)) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9 fast9

/-! Shift 13. -/
private def E10 : List Nat := [0, 2, 3, 4, 7, 9, 15, 16, 17]
private def I10 : List (Nat × Nat) := [(0, 11), (1, 8), (2, 9), (3, 10), (6, 12), (7, 14), (12, 2), (13, 3), (14, 0)]
private def A10 : List (List Int) := [
  [-181, 219], [147, -368], [881, -783], [-862, 303],
  [8392, -3845, 13016, 20725], [-2260, 8937, 20195], [-6333, -2461, 2105], [526, 339],
  [1483, 618], [], [540, -112], [27, 699],
  [67, 85], [-2445, 9485, 21426], [-5803, 26309, 3506], [147, 53],
  [44, -2017], [440, -316, 2604], [], [],
  [406, 5], [-2127, 1824], [-7390, -2509], [7969, -3519, 12517, 20531],
  [26, -1644], [435, -452, 2747], [-5472, -1855, 1386], [],
  [], [], [244, -130], [-5292, 22973, 3211],
  [3623, 6645], [180, -113, 796], [-5668, -2244, 1951], [557, 441],
  [], [], [], [],
  [], [], [], [],
  [1234, -684], [], [], [],
  [], [], [], [546, -74],
  [], [], [], [],
  [], [], [], [],
  [-3839, -1302], [-2922, 12978, 1738], [5626, -3209, 10002, 14212], [],
  [], [], [], [],
  [], [], [1782, -949, 2860, 3728], [4115, 7725],
  [], [], [], [],
  [], [], [], [],
  [-946, 3929, 8874]]
private def B10 : List (List Int) := [
  [], [], [21884, -3219, 9028, 7261, -5238], [18252, -13343, 4158, -6835, -18403],
  [], [], [-21224, 8792, -1092], [-25356, -13189, -5798],
  [-12503, -16930, -2631, -13352, 5352], [29326, -2468, 5981, 7822, -7510], [], [],
  [], [], [], [-20912, 51, 5121, 15986],
  [22864, -451, 18903], [-25488, 10639, -1280], [], [20296, -14973, 3723, -4430, -18132],
  [], [], [], [],
  [-14974, -20290, -3222, -15945, 6496], [-18960, 106, 4717, 14393], [19765, -508, 16319], [],
  [22018, -3263, 9061, 6987, -5049], [11466, -9487, 5385, -12920, -19189], [], [],
  [], [-20158, -10488, -4662], [-14595, -19850, -3238, -15547, 6310], [-24093, 275, 5720, 18340],
  [1174, -944], [-7073, 4981], [1419, 9844], [],
  [], [], [], [],
  [], [958, 6644], [1273, -1116], [],
  [-8295, 6013], [29935, -3764, 10309, 9129, -7221], [], [],
  [], [], [], [],
  [], [], [-12210, -16683, -2534, -12845, 5245], [12816, -362, 10676],
  [], [], [], [],
  [], [], [], [-19876, -10344, -4571],
  [-21600, 186, 5122, 16424], [21700, -15816, 2152, 1127, -14654], [], [],
  [], [], [], [],
  [-19050, 7852, -945], [-11200, -15326, -2488, -11347, 4856], [26987, -3244, 8365, 8116, -6778], [12443, -9466, 5572, -13445, -19707],
  []]
private def w10 : List Nat := [44995, 69018, 87383, 74264, 85677, 93105, 91020, 77455, 87030, 0, 44983, 70056, 87406, 88506, 82947, 84043, 75781, 81421, 0, 0, 44991, 80326, 112007, 87293, 72727, 90156, 85372, 0, 0, 0, 44995, 91694, 111887, 93060, 72997, 72493, 0, 0, 0, 0, 45000, 62398, 88683, 93852, 98626, 0, 0, 0, 0, 0, 45000, 106065, 81871, 94057, 0, 0, 0, 0, 0, 0, 44177, 63915, 56769, 0, 0, 0, 0, 0, 0, 0, 43690, 73938, 0, 0, 0, 0, 0, 0, 0, 0, 40245]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 5 = true := by decide
private theorem fast10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.fastRow E10 (SevenPointCertificate.resZ E10 A10 B10 w10)) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10 fast10

/-! Shift 14. -/
private def E11 : List Nat := [2, 3, 4, 6, 7, 15, 16]
private def I11 : List (Nat × Nat) := [(1, 9), (2, 10), (3, 11), (5, 12), (6, 13), (12, 3), (13, 0)]
private def A11 : List (List Int) := [
  [], [], [3485, 4489], [],
  [24061, 719], [], [-24631, -5491], [],
  [-890, -1357], [], [20421, 585], [5908, -14815, -8838],
  [-16860, -3733], [1043, 6918], [], [],
  [], [9043, -22850, -13471], [15094, 10792], [37, 653],
  [], [], [], [],
  [], [], [], [-6536, 10450],
  [], [], [], [],
  [], [-1344, 2353], [], [],
  [], [], [], [],
  [4036, -10233, -6039], [16642, 11886], [], [],
  [], [], [], [],
  []]
private def B11 : List (List Int) := [
  [], [], [], [],
  [], [8961, 16621], [], [3940, 15002, 21553, -1949],
  [], [], [], [],
  [10419, 8264, 18968], [8775, 16284], [], [5072, 17372, 24202, -3580],
  [], [], [], [-17650, 7823, 10780],
  [12828, 10203, 23522], [-14192, 1589], [219, -95], [],
  [], [], [], [],
  [], [-10814, 1416], [1088, -436], [5732, 20408, 28641, -3336],
  [], [], [], [],
  [], [], [-15921, 7416, 10139], [10879, 8688, 20351],
  [], [], [], [],
  [], [], [-18532, 8203, 11352], [4804, 17365, 24593, -2812],
  []]
private def w11 : List Nat := [45000, 84554, 118384, 109803, 91025, 102172, 88156, 0, 44867, 73696, 99127, 97426, 78256, 100443, 0, 0, 45000, 80731, 102716, 95531, 78902, 0, 0, 0, 45000, 55961, 99436, 112402, 0, 0, 0, 0, 45000, 89231, 93020, 0, 0, 0, 0, 0, 37125, 52221, 0, 0, 0, 0, 0, 0, 45000]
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
  (3115030, [79939, 60871, 85805, 86818, 82898, 85506, 67890, 90164, 83759, 65329, 69728, 78835, 84817, 73282, 79135, 95544, 70680, 77751, 92477, 58576, 86455, 98113, 76543, 76494, 78224, 88657, 73527, 77564, 77498, 69552, 66878, 84285, 81195, 62781, 76177, 72063, 90755, 59454, 63378, 85633]),
  (3102308, [111222, 79915, 40465, 24017, 96178, 53396, 97190, 61034, 96034, 72215, 54221, 72606, 106625, 94905, 38607, 70246, 107987, 104174, 84987, 83035, 63244, 65169, 99469, 91077, 88648, 82512, 111971, 84965, 74003, 61608, 46924, 75491, 58038, 72246, 32392, 75522, 123488, 91894, 72892, 81696]),
  (3189929, [89054, 79202, 27305, 42997, 89549, 80994, 111211, 89953, 78524, 87824, 75525, 77314, 88534, 122233, 36816, 96787, 104070, 89139, 80193, 93346, 76638, 87134, 103968, 71488, 97824, 90090, 104698, 88402, 85994, 60401, 62784, 87510, 29584, 42117, 42676, 61491, 95729, 111763, 82514, 66554]),
  (3049398, [117543, 58254, 109151, 69837, 56106, 64674, 73875, 85413, 56273, 103075, 46615, 85790, 71546, 69363, 115546, 82031, 49015, 61356, 34671, 58125, 51759, 85699, 114296, 89652, 86477, 76909, 104980, 64961, 89259, 88528, 79970, 77014, 80282, 80950, 72217, 45048, 54048, 121916, 52899, 64275]),
  (3312429, [57408, 75811, 116113, 74878, 81383, 111911, 83479, 94809, 71367, 90998, 113184, 85771, 85723, 54603, 74283, 42923, 80346, 45117, 85477, 96537, 89866, 60986, 108357, 128677, 55889, 140792, 58880, 79906, 42152, 91226, 75854, 102705, 86586, 98350, 39534, 80149, 84804, 85759, 104920, 74916]),
  (3086541, [95138, 84387, 82444, 111060, 111445, 80323, 99744, 56633, 68853, 68918, 86595, 86105, 98528, 28170, 66882, 75864, 59293, 82331, 80003, 94747, 66904, 89902, 67937, 27218, 32073, 102817, 76706, 50709, 102444, 62418, 75625, 44546, 46655, 62511, 85222, 121946, 52945, 113783, 93215, 93502]),
  (2972603, [35189, 106363, 78413, 71147, 61590, 65073, 54361, 107075, 23056, 60167, 40213, 78486, 47422, 84917, 62252, 56696, 65079, 61066, 73460, 64005, 62306, 89476, 70352, 82091, 76793, 68233, 54505, 125001, 92474, 91957, 62378, 107869, 40100, 88571, 104499, 119069, 86960, 79874, 90385, 83680]),
  (3289158, [46215, 121279, 49652, 93141, 56840, 101689, 80893, 41693, 77282, 79179, 99059, 122605, 86101, 105403, 106010, 86403, 65258, 103652, 61869, 90147, 30324, 109693, 75604, 44017, 79626, 90727, 85843, 84953, 81365, 79844, 89369, 121074, 111604, 79535, 74069, 71110, 66620, 43760, 98402, 97249]),
  (2997684, [101133, 84398, 74001, 48518, 86693, 71086, 29124, 81214, 76957, 113156, 89094, 60264, 82652, 103526, 69385, 70597, 78662, 52866, 109729, 84766, 73825, 34810, 24775, 55949, 116050, 87043, 72283, 31209, 87663, 105985, 77426, 85132, 85444, 59515, 89507, 78895, 56921, 65407, 62393, 79631]),
  (2982387, [88617, 58999, 67019, 78936, 72147, 99222, 83540, 67292, 72330, 112695, 71181, 60363, 26155, 26134, 47217, 61526, 75761, 94339, 70461, 78485, 95407, 47179, 107651, 32805, 112631, 62178, 54020, 88314, 90301, 67181, 100216, 59591, 95263, 99316, 89109, 43530, 116607, 45509, 85057, 78103]),
  (3118229, [77845, 68605, 85968, 73793, 70689, 83128, 103639, 116091, 91261, 60439, 111437, 79190, 81852, 44592, 95949, 98888, 92889, 85523, 55055, 121858, 58726, 86578, 25807, 93161, 108419, 32919, 100709, 108046, 52600, 86291, 98935, 50298, 57880, 85753, 69107, 79519, 66682, 54027, 37967, 66114]),
  (3097551, [60162, 94775, 78882, 84748, 51299, 54119, 114397, 67358, 50157, 54871, 80515, 36376, 117961, 88064, 64086, 78684, 68441, 69387, 60065, 73821, 144245, 60404, 77524, 110135, 52775, 43951, 92723, 48302, 61987, 65330, 118130, 87268, 112047, 45041, 114538, 58743, 89443, 83326, 86060, 97411]),
  (2966012, [94016, 89762, 68965, 55983, 77352, 67119, 26675, 78782, 73599, 115997, 96077, 50467, 95919, 110948, 77251, 73269, 92869, 36200, 108825, 62931, 69442, 51232, 27107, 56691, 109721, 81025, 71807, 39025, 99755, 100387, 84646, 67784, 83081, 50689, 71317, 108231, 62555, 66571, 62888, 49052]),
  (3027987, [62159, 65792, 52999, 101725, 116357, 68285, 50356, 49339, 99652, 51735, 58609, 72576, 18361, 112955, 92512, 83432, 80232, 109694, 95456, 59828, 100872, 73019, 74180, 82341, 51287, 64343, 96507, 76008, 55737, 108135, 102879, 68067, 71542, 106877, 38659, 81363, 45592, 88402, 67280, 72843]),
  (3266336, [86321, 83936, 103796, 88839, 9983, 77233, 102283, 71355, 66711, 63675, 67926, 85535, 95715, 104424, 43816, 76548, 108626, 83755, 78540, 95366, 139423, 90635, 72037, 86262, 39414, 49994, 83715, 47982, 72919, 84095, 83742, 85990, 123255, 91088, 114387, 58441, 83335, 102970, 73206, 89063])
]
private def row1 : MatrixRow := [
  (3052568, [80261, 56700, 86546, 59286, 67129, 77034, 80690, 73011, 76120, 66968, 87244, 85405, 78967, 73803, 77811, 86707, 65967, 63623, 89461, 68844, 93477, 95983, 82907, 75754, 96894, 88863, 81765, 67261, 70140, 61627, 76899, 62191, 76554, 78378, 79003, 69971, 66061, 72265, 74573, 80425]),
  (3133687, [118210, 50795, 74671, 86892, 68140, 92642, 67901, 72845, 48459, 111359, 46950, 86342, 79447, 72746, 115418, 80294, 25316, 65029, 46749, 56423, 53527, 78810, 98405, 115086, 79101, 59398, 78510, 77592, 81321, 115626, 91160, 84146, 98706, 61217, 70308, 54924, 91175, 114463, 61773, 101811]),
  (3353495, [71266, 69003, 42882, 51952, 91248, 106965, 100561, 71276, 85853, 101150, 68136, 82543, 93915, 116985, 47687, 87829, 103640, 93844, 99500, 99824, 84578, 92107, 82566, 77193, 92964, 66449, 120833, 91092, 101069, 56885, 81426, 71562, 42325, 43767, 43652, 75137, 131797, 134536, 91953, 85545]),
  (3146791, [68896, 85359, 72418, 55126, 93898, 92818, 106835, 71786, 107514, 83324, 66988, 76147, 75159, 72521, 130468, 81478, 95945, 62592, 74590, 49170, 82170, 83404, 68666, 114322, 46700, 49116, 55877, 97666, 137991, 65009, 33679, 53688, 76284, 68675, 116299, 77063, 60406, 64514, 114457, 57773]),
  (3308546, [57744, 127828, 59618, 97336, 65842, 87197, 96049, 50516, 69987, 82919, 88685, 96477, 88675, 93125, 102032, 116005, 64865, 97100, 70150, 69747, 29704, 108187, 75038, 50106, 91071, 94902, 111811, 96001, 69473, 58786, 80168, 116213, 100950, 93294, 76096, 77134, 65968, 38745, 105803, 87199]),
  (3277150, [49033, 87167, 102347, 69254, 74339, 111110, 84917, 80849, 84942, 95324, 106315, 86923, 93759, 32661, 74067, 62989, 108531, 84025, 95261, 66345, 92223, 74146, 99972, 123589, 55751, 127713, 60851, 61816, 60002, 115807, 52074, 128856, 71889, 80971, 45369, 80651, 87993, 59228, 68000, 80091]),
  (2868429, [58208, 117361, 84921, 69970, 72175, 63536, 75602, 107877, 34067, 34167, 9691, 100218, 50139, 83370, 60007, 46713, 60272, 61086, 93285, 53251, 69412, 92668, 71273, 89196, 85294, 67165, 43975, 90191, 74922, 72809, 71839, 93901, 57989, 66880, 74952, 105769, 93681, 49102, 69149, 92346]),
  (3074267, [100046, 103959, 96287, 85068, 42438, 50298, 114255, 88016, 70368, 55287, 86216, 60426, 88054, 101133, 49957, 76299, 89972, 77553, 40724, 99307, 134114, 88058, 54739, 65125, 25862, 47047, 70448, 48295, 77544, 75109, 87057, 96887, 109836, 67264, 87796, 49791, 65326, 88035, 68427, 91844]),
  (3019967, [50365, 70680, 75333, 77437, 119859, 74071, 55870, 40889, 91549, 33486, 75830, 80270, 5145, 107848, 67646, 93060, 75524, 103626, 91508, 53774, 87717, 55887, 74810, 92028, 42258, 81071, 103832, 71493, 62690, 124237, 119651, 58604, 76874, 92010, 73073, 71038, 51640, 84111, 78429, 74744]),
  (3097689, [90532, 82590, 99204, 52230, 107362, 83507, 17876, 92581, 62769, 109652, 97577, 40798, 94027, 117445, 86170, 59394, 80345, 55446, 111790, 90380, 61610, 56743, 42860, 49592, 99326, 81364, 83422, 44301, 95115, 90383, 93475, 100461, 96728, 59084, 87158, 68287, 73447, 61780, 79603, 41275]),
  (2973597, [70893, 63307, 43939, 85051, 73651, 66772, 91327, 87492, 89976, 121272, 80087, 56431, 20869, 23284, 68589, 89172, 68031, 73953, 89844, 79116, 81634, 59705, 74515, 33018, 67876, 74020, 57443, 76021, 88473, 52764, 99706, 75836, 84750, 125498, 98214, 58534, 131993, 59982, 62400, 68159]),
  (3071111, [60999, 67973, 71926, 98200, 85339, 85806, 76150, 132883, 79982, 51001, 132227, 65406, 93759, 40412, 95158, 86006, 77300, 95643, 47058, 118078, 46113, 60479, 50962, 99974, 113200, 41104, 92595, 116741, 48186, 76520, 89978, 45682, 49834, 75936, 59494, 74500, 61485, 74797, 55990, 76235]),
  (3051799, [66911, 54678, 68445, 105575, 77939, 62656, 94418, 69650, 93490, 120871, 83926, 38360, 43684, 58886, 45010, 68779, 92490, 78341, 52702, 73785, 92131, 58787, 135576, 20194, 121116, 55120, 36477, 89995, 81664, 66573, 96791, 73039, 82481, 111528, 81411, 82224, 100330, 65013, 71972, 78781]),
  (2966616, [85990, 62350, 74494, 52545, 71179, 88122, 9097, 104133, 85234, 95955, 70261, 66586, 113309, 121621, 82273, 68244, 85918, 60234, 90265, 89420, 78852, 16373, 29046, 34145, 77981, 104817, 65083, 51975, 85836, 94601, 79728, 70189, 95792, 61900, 95153, 93137, 62034, 53405, 73560, 65779])
]
private def row2 : MatrixRow := [
  (3030654, [86655, 79419, 98947, 60088, 79791, 62036, 68180, 64043, 88236, 70650, 83925, 78727, 68451, 73013, 80112, 87558, 65768, 69451, 83786, 67950, 80137, 91708, 73116, 73999, 74122, 88943, 79475, 79527, 62065, 57925, 72597, 72895, 73167, 58168, 80466, 74686, 86974, 71062, 71628, 91208]),
  (3140012, [111148, 72791, 81751, 66826, 76204, 83340, 87874, 80577, 57753, 132882, 38772, 89810, 74107, 63377, 120565, 76138, 49858, 61308, 57428, 48780, 51885, 65845, 96155, 97583, 60351, 67010, 101766, 73197, 64394, 104892, 89855, 101618, 102758, 68948, 79574, 70756, 63579, 125212, 41307, 82038]),
  (2877546, [53081, 83074, 88426, 78779, 72366, 59559, 65390, 110497, 7187, 42118, 31561, 73286, 48415, 93982, 69877, 49879, 78989, 68328, 93166, 84471, 47726, 86636, 73306, 68603, 86494, 61648, 42863, 90656, 77899, 71979, 53453, 101478, 42075, 94860, 94778, 100065, 86158, 66503, 80254, 97681]),
  (3062485, [74448, 74288, 92399, 52275, 77373, 77030, 93413, 63442, 100029, 80064, 77233, 93545, 100347, 86251, 121561, 68821, 111173, 65620, 88113, 59401, 69515, 52824, 96502, 97264, 52372, 42532, 36759, 108089, 116783, 66025, 46987, 53298, 66346, 82290, 106414, 56999, 44439, 49734, 102643, 57844]),
  (3249524, [67253, 103911, 48820, 98883, 69000, 92852, 87886, 41166, 65729, 66156, 101221, 113755, 93248, 107388, 92232, 79477, 67270, 99179, 76118, 64614, 29958, 96945, 57885, 55524, 89874, 94782, 90659, 95498, 71405, 51109, 91129, 118227, 115205, 99693, 78654, 64603, 60822, 53878, 111798, 85718]),
  (3201201, [85866, 94743, 96517, 127152, 90376, 69336, 78600, 55680, 69463, 94690, 67082, 52155, 104522, 36805, 59986, 90247, 73721, 96970, 97291, 100592, 66872, 113124, 72114, 43923, 43217, 92174, 81355, 87108, 104919, 85770, 59632, 40258, 56351, 82502, 77574, 117132, 50384, 116027, 100406, 68565]),
  (3037423, [61970, 73762, 74658, 75386, 61683, 88464, 92230, 99878, 89678, 58709, 98582, 79651, 79889, 29010, 101831, 86076, 91370, 89326, 61105, 110909, 63338, 76367, 31789, 87971, 109002, 31948, 102331, 109806, 42331, 90667, 104189, 61472, 54584, 70933, 77475, 79722, 73981, 55217, 51144, 58989]),
  (3074313, [75896, 81504, 98337, 90370, 36174, 68779, 103912, 90996, 74568, 53448, 59730, 30131, 108240, 101905, 61430, 91299, 100458, 83430, 53309, 97627, 117199, 75141, 70042, 73562, 34131, 49253, 86340, 45500, 70166, 53790, 93068, 94970, 112506, 71548, 106040, 38225, 77763, 77740, 85195, 80591]),
  (3014462, [72778, 82310, 62194, 86920, 125259, 75122, 60845, 57014, 86970, 35317, 60671, 60463, 25698, 98832, 69293, 84920, 73009, 106044, 75507, 62115, 102552, 61723, 90882, 94788, 54690, 89041, 96220, 65692, 67975, 104848, 119007, 64483, 72985, 97106, 53400, 82946, 36359, 64500, 65780, 68204]),
  (2943362, [70484, 86561, 77976, 48874, 62283, 89962, 18845, 90569, 74434, 95597, 90255, 48470, 96476, 89171, 59437, 83841, 80718, 50115, 83206, 76580, 70984, 27040, 39343, 48971, 103649, 113088, 69437, 49394, 114715, 118687, 75073, 65156, 95366, 58240, 68368, 91255, 61516, 55334, 65386, 78506]),
  (3138105, [70205, 95488, 68445, 92013, 39620, 50731, 85497, 71491, 82282, 61269, 89506, 72128, 99164, 97002, 47828, 62104, 105983, 45239, 33487, 78835, 136156, 88292, 68592, 76313, 48790, 42507, 76843, 58373, 64185, 91734, 97193, 80147, 123142, 71228, 100246, 70134, 100518, 102605, 92909, 99881]),
  (3218988, [58554, 69833, 80451, 95821, 77401, 83660, 86081, 111359, 85068, 61353, 123850, 90166, 86326, 44163, 97999, 84590, 70083, 92326, 62382, 127803, 83189, 66007, 52687, 107882, 116191, 43717, 110518, 114553, 54926, 88290, 95306, 57151, 56498, 57619, 83703, 78113, 65912, 74440, 40239, 82778]),
  (3049201, [75849, 62193, 44331, 78493, 71009, 80122, 96481, 87047, 87687, 117960, 83570, 67671, 31293, 40516, 65764, 81257, 55124, 88798, 101154, 73181, 96492, 64079, 98533, 41008, 87665, 68092, 54979, 52893, 98499, 48621, 98110, 59534, 80244, 125946, 92259, 63708, 138440, 61317, 63137, 66145])
]
private def row3 : MatrixRow := [
  (3061824, [84770, 75519, 78109, 80212, 77576, 70927, 65962, 76208, 95052, 75318, 65398, 76241, 76239, 67507, 79508, 91039, 79427, 83977, 77108, 66549, 87629, 94685, 67717, 64001, 79629, 90781, 73037, 95843, 64748, 79136, 65643, 91203, 72070, 59476, 70218, 63238, 81504, 62851, 66992, 88777]),
  (3181246, [79939, 83640, 94446, 105586, 93785, 27151, 57975, 48100, 75270, 85982, 77437, 93318, 110537, 30168, 70913, 87027, 64588, 116256, 94695, 119242, 49590, 103283, 82011, 58526, 61959, 90782, 48396, 57777, 87007, 82476, 75788, 49827, 74780, 68293, 92400, 113686, 72665, 122648, 99711, 73586]),
  (2782154, [54529, 98288, 80826, 76789, 38237, 82144, 56577, 95452, 28609, 58790, 19918, 74560, 40322, 88484, 71082, 42125, 45629, 69180, 100572, 87548, 69077, 72690, 72272, 90342, 88683, 61269, 28392, 100846, 66081, 53263, 56885, 94177, 61275, 84463, 59813, 111070, 67125, 77724, 83930, 73116]),
  (2952030, [95907, 68854, 74214, 42478, 91901, 89680, 118460, 64621, 113892, 60138, 73114, 87146, 89987, 75565, 94981, 82098, 84259, 69981, 79914, 65808, 72317, 49210, 93519, 87836, 55728, 41118, 35902, 82608, 110702, 64359, 26509, 65929, 70955, 58416, 99465, 78427, 31674, 43175, 107210, 53973]),
  (3302303, [40727, 56262, 117124, 75945, 89869, 85152, 87416, 100878, 75239, 82495, 108933, 83875, 95822, 35496, 71441, 62545, 110013, 49304, 88332, 74004, 94294, 70046, 102502, 113988, 74586, 122889, 92184, 53013, 37131, 93570, 51116, 115483, 81611, 97071, 58765, 95487, 82907, 67423, 120384, 86981]),
  (3060250, [64738, 70272, 76579, 73471, 74352, 78929, 110830, 69202, 105985, 100538, 84457, 48208, 60203, 46517, 74088, 66145, 48587, 64532, 70723, 78929, 87723, 59968, 112763, 19227, 97946, 68643, 50578, 75691, 102346, 66650, 123556, 72434, 78002, 119340, 76812, 72965, 122872, 40155, 71783, 73511]),
  (2971710, [59745, 77974, 56671, 66158, 61061, 64733, 90697, 123249, 76057, 54307, 107894, 72512, 83187, 38571, 99768, 76053, 79762, 72137, 75525, 108793, 47474, 71323, 39595, 95694, 81381, 45779, 111153, 110367, 54621, 82108, 113455, 36675, 60341, 74115, 69863, 88525, 81183, 47664, 42039, 73501]),
  (3031538, [72056, 90641, 66066, 81741, 58249, 62628, 96026, 83296, 34960, 44925, 78937, 31862, 101195, 84773, 58946, 74032, 101798, 69801, 36511, 85262, 129273, 79086, 61844, 72948, 30694, 67198, 73116, 67629, 70513, 81729, 98687, 83458, 106163, 58723, 109808, 49625, 83625, 95860, 100106, 97748]),
  (2984460, [58175, 60286, 82177, 75914, 120754, 84993, 49573, 56093, 93298, 31331, 80244, 56769, 8069, 94735, 49391, 100563, 67507, 107275, 70963, 63506, 70440, 81810, 79295, 102160, 48661, 78481, 95523, 61844, 83363, 109802, 93246, 56807, 93880, 108514, 47670, 65721, 40764, 87348, 82103, 85412]),
  (3123138, [58557, 68685, 80764, 96091, 132387, 91320, 51897, 59227, 93058, 50839, 77535, 74201, 19006, 128518, 74284, 107675, 75206, 109505, 77392, 58238, 92095, 52799, 90002, 92117, 51171, 75464, 92222, 68543, 67144, 100482, 102334, 62398, 72558, 108109, 69930, 62617, 48729, 80149, 70550, 79340]),
  (3156577, [95605, 100112, 93315, 96672, 19819, 68767, 98125, 78721, 63245, 64210, 83238, 89534, 93783, 99491, 50606, 82276, 109954, 93554, 53818, 79455, 136871, 69864, 49000, 90407, 29359, 52105, 61641, 44077, 75913, 78374, 97345, 81009, 100817, 84893, 98949, 57914, 104068, 74900, 63143, 91628]),
  (3105957, [78200, 82087, 70614, 78151, 71747, 66754, 96296, 116191, 84631, 62138, 111599, 82335, 88320, 49514, 102219, 54254, 85425, 77098, 74214, 107872, 72625, 71275, 37085, 89810, 113042, 58539, 121222, 115429, 36231, 76188, 89025, 27724, 60521, 86739, 95274, 82412, 56729, 72696, 37991, 65741])
]
private def row4 : MatrixRow := [
  (2999675, [78648, 64282, 78364, 82948, 64493, 70208, 55159, 61945, 95270, 78671, 89971, 64768, 75497, 79021, 73800, 66801, 71899, 74084, 74280, 63612, 80110, 91566, 78369, 86060, 82872, 73672, 90534, 79911, 59099, 67670, 66096, 74194, 57737, 70643, 81877, 82103, 85708, 67445, 78760, 81528]),
  (3088171, [102675, 36155, 69788, 86045, 61365, 78934, 70249, 85668, 46929, 109253, 54415, 95819, 80892, 68511, 109290, 82133, 81924, 67425, 15814, 36825, 42395, 58959, 103879, 93475, 69483, 83871, 97667, 85386, 74331, 99591, 95032, 92833, 91823, 77060, 98163, 82460, 75584, 122305, 32614, 71151]),
  (3182738, [74632, 69108, 56994, 50052, 80580, 89806, 107867, 74855, 95319, 108326, 47636, 74937, 88972, 136238, 44495, 73669, 96122, 115629, 65509, 108342, 63859, 74655, 77250, 88654, 104655, 91388, 75772, 66963, 93485, 71780, 76782, 63775, 40223, 57065, 44946, 59994, 113167, 106117, 78458, 74662]),
  (3103445, [113152, 44976, 86351, 103486, 73906, 104021, 86159, 79307, 60468, 99054, 54028, 90381, 79415, 77926, 119484, 64761, 57494, 61076, 58096, 44675, 50775, 49094, 99794, 68182, 61502, 51360, 109774, 80800, 70191, 85257, 85637, 105500, 85309, 70284, 76341, 83217, 83551, 128125, 40703, 59833]),
  (3404896, [83253, 94439, 92797, 90371, 93582, 96462, 90983, 100888, 77385, 84426, 101964, 83190, 85482, 29790, 89791, 58652, 111789, 71033, 81660, 68448, 101738, 67149, 92053, 124156, 78220, 127506, 81397, 51391, 68696, 77276, 60460, 119637, 87070, 91282, 31293, 92000, 101480, 71676, 109746, 84285]),
  (3132795, [106303, 82543, 84158, 130965, 83416, 50770, 77120, 53698, 72916, 76447, 64671, 80367, 114720, 38840, 54595, 72991, 83418, 90119, 113067, 97958, 63236, 109741, 83903, 50435, 53506, 98853, 67730, 82878, 91992, 87534, 79826, 42962, 59395, 81752, 77669, 87615, 51765, 109558, 76046, 47317]),
  (2981356, [54984, 83261, 94789, 85381, 56333, 58098, 78734, 98986, 30578, 41454, 26133, 109712, 52229, 98311, 53875, 68802, 58200, 56857, 98422, 75904, 81313, 87035, 66019, 85695, 102598, 67402, 56355, 78145, 92235, 73893, 58418, 108562, 48283, 90019, 94215, 120381, 80161, 70328, 65931, 73325]),
  (3119977, [76478, 82982, 78170, 66781, 101278, 86932, 94134, 59520, 111480, 89633, 73333, 69799, 73578, 90051, 108092, 86682, 115065, 49332, 69159, 65308, 71339, 59658, 111795, 94419, 80585, 33680, 26289, 104958, 106800, 73273, 37076, 52660, 92369, 65958, 101055, 75948, 50748, 61342, 106330, 65908]),
  (3076642, [105266, 87333, 81817, 57318, 75803, 89415, 22087, 107576, 97332, 101004, 79522, 54118, 91655, 87218, 71800, 76425, 85166, 55576, 115211, 73936, 84271, 51685, 34496, 39422, 107601, 100652, 68744, 55621, 101236, 89983, 93307, 82986, 102461, 41465, 76252, 82422, 40777, 58176, 63427, 86080]),
  (3047326, [69654, 53458, 71452, 67663, 86103, 48924, 95440, 87357, 84994, 123923, 80584, 72676, 50947, 44953, 54297, 95506, 45398, 92762, 83737, 69428, 98032, 60753, 91251, 43357, 98871, 79516, 72699, 68567, 96206, 40742, 90470, 61180, 110919, 126777, 78140, 58903, 113223, 35760, 64447, 78257]),
  (3019208, [60423, 86353, 74747, 61184, 87898, 70560, 104113, 113787, 78321, 46734, 122222, 78454, 96837, 48932, 97964, 85664, 72048, 65421, 54620, 123038, 76526, 74071, 39442, 84279, 92966, 29087, 100705, 114665, 51852, 101165, 94442, 56509, 52308, 82263, 53385, 69601, 66320, 63086, 34132, 53084])
]
private def row5 : MatrixRow := [
  (3077337, [66852, 61778, 100070, 75756, 79352, 62833, 72895, 64386, 76182, 72691, 92665, 77015, 66825, 80815, 83078, 89020, 68095, 76887, 63796, 76293, 98812, 93984, 78456, 74762, 96721, 89814, 71081, 84710, 78650, 72078, 68756, 77605, 73390, 61382, 74464, 71150, 77296, 81120, 74449, 71373]),
  (3091415, [82994, 43341, 95009, 93260, 70808, 82191, 60239, 85208, 63502, 95340, 57076, 86312, 80806, 60031, 121404, 71619, 74560, 79183, 53452, 40738, 35314, 68683, 105261, 88674, 84560, 37309, 99378, 48147, 93543, 83602, 96780, 106150, 99037, 67952, 73990, 71861, 78165, 133096, 45416, 77424]),
  (3188628, [70426, 74272, 45623, 31946, 96381, 77565, 111846, 66265, 86175, 87478, 45863, 63896, 87496, 109841, 50074, 64497, 123506, 111921, 71782, 93630, 65982, 73696, 70326, 80357, 97091, 107656, 106502, 85118, 100927, 64621, 73804, 84614, 41459, 60400, 70220, 72153, 117158, 104091, 71827, 70143]),
  (3275115, [39079, 106922, 25509, 95401, 57616, 72342, 90289, 71282, 78704, 61113, 113657, 104835, 101495, 109802, 91091, 91419, 60280, 102931, 86068, 65366, 45365, 107304, 95859, 56249, 91259, 100551, 99927, 75971, 75141, 76579, 65685, 101021, 125261, 91274, 83152, 88367, 55596, 56804, 82097, 76452]),
  (3327050, [56861, 66091, 90903, 108031, 86748, 116470, 97427, 96966, 84232, 86855, 101818, 76175, 82918, 55063, 71367, 64802, 97334, 46114, 93376, 100505, 87915, 50189, 106875, 128510, 79094, 126405, 69832, 53439, 49927, 96981, 36975, 104788, 94126, 98320, 47009, 80495, 88359, 77406, 95952, 74397]),
  (3099708, [89587, 81802, 85542, 128339, 114961, 54679, 75689, 50265, 90516, 73774, 57312, 94641, 106058, 44383, 63177, 76736, 72435, 65565, 98094, 113700, 48464, 104200, 60363, 55943, 52085, 94487, 59295, 59521, 83070, 68479, 72188, 25978, 85749, 64320, 81866, 109227, 77307, 106940, 74290, 78681]),
  (3125943, [77261, 105107, 104236, 95787, 72294, 61446, 92111, 112372, 40386, 64896, 31331, 108120, 44421, 111374, 46159, 45933, 51631, 62965, 98076, 59545, 71505, 81240, 67906, 83942, 109561, 57930, 43985, 102664, 73541, 88566, 65382, 92344, 54307, 88073, 84976, 108062, 84577, 78116, 89565, 114250]),
  (3043290, [88215, 74059, 57825, 101157, 127484, 63640, 43378, 45682, 90891, 56938, 63974, 76038, 13783, 102406, 78825, 91120, 83271, 102233, 93764, 59653, 105335, 61205, 82805, 103465, 37090, 68107, 105785, 67308, 58991, 108917, 115364, 67688, 59758, 95440, 52393, 61548, 48707, 64201, 79528, 85319]),
  (3033850, [107574, 88104, 64099, 50752, 83215, 73606, 6481, 91110, 64940, 119823, 100845, 46716, 102722, 105842, 75684, 78587, 83241, 40078, 112474, 92978, 87608, 48805, 32542, 46551, 103110, 94012, 72656, 43673, 86163, 97850, 94491, 83611, 87115, 56341, 67077, 87911, 61588, 61785, 71919, 60171]),
  (3023278, [80870, 77723, 76322, 40733, 71411, 97403, 90135, 73703, 98756, 97802, 83240, 71018, 60876, 27084, 38595, 77473, 55913, 94418, 71426, 55104, 89614, 71673, 105926, 30863, 103567, 66986, 47186, 69592, 89820, 57677, 104718, 61296, 91819, 141071, 87170, 69004, 117605, 40453, 59378, 77855])
]
private def row6 : MatrixRow := [
  (2986714, [71795, 60505, 93321, 83298, 73721, 76973, 71410, 65709, 88239, 70955, 77310, 64875, 72360, 89436, 90617, 65757, 62678, 69057, 71342, 72390, 85335, 86763, 72831, 71079, 77901, 91823, 73823, 82755, 55147, 60830, 63603, 71227, 78391, 63495, 80729, 77605, 88921, 72971, 65951, 73786]),
  (3236143, [62216, 63816, 59440, 30628, 88124, 43724, 87802, 63545, 90596, 103541, 56891, 81617, 88525, 111853, 63236, 62518, 112627, 118062, 74012, 104460, 68057, 64676, 70684, 91887, 102152, 90666, 101017, 101307, 94767, 65099, 75681, 63873, 76240, 57382, 50129, 80524, 120973, 113955, 96254, 83587]),
  (3132988, [81007, 65097, 67472, 71262, 101759, 69536, 95983, 68077, 103541, 80140, 70604, 79888, 99642, 96514, 106128, 96358, 99634, 55567, 83682, 59732, 78161, 67253, 89320, 134445, 70361, 44474, 45292, 85033, 114350, 53573, 44045, 51568, 76139, 92919, 107576, 81022, 51139, 49205, 93390, 52100]),
  (3278675, [56909, 118977, 12257, 110986, 67808, 82928, 86422, 57300, 83204, 72502, 113936, 108870, 90998, 109401, 95803, 86417, 66778, 76053, 68040, 73187, 54040, 106302, 88118, 51894, 97128, 93151, 80145, 80034, 83449, 70377, 72515, 97949, 119213, 72019, 71216, 74180, 71330, 62708, 96977, 97154]),
  (3465702, [66281, 67153, 108476, 90004, 84761, 117343, 86252, 81284, 91844, 82279, 97099, 89384, 83288, 44583, 67750, 73622, 117946, 49159, 107601, 109253, 95524, 59879, 101723, 109256, 63100, 124861, 75475, 85421, 58134, 89810, 69891, 126658, 79715, 99396, 62250, 90486, 90996, 81211, 93356, 93198]),
  (3208267, [83956, 107822, 102322, 126596, 99814, 53137, 92423, 74633, 78546, 78894, 66981, 98665, 116612, 33442, 64590, 83626, 63556, 99036, 103840, 73580, 76412, 104607, 65421, 52074, 61713, 95918, 71820, 53524, 82217, 71378, 82735, 23853, 67710, 69056, 78534, 109474, 76198, 112332, 97731, 53489]),
  (3071578, [92297, 89955, 77298, 83993, 30237, 71754, 101273, 77833, 48124, 45977, 81617, 49046, 101974, 90021, 54038, 76321, 102158, 73159, 55602, 92249, 138111, 77240, 57650, 82732, 33764, 39665, 91635, 48494, 63084, 81717, 81431, 89031, 100588, 80581, 101520, 46995, 83650, 95000, 78692, 105072]),
  (3041029, [77775, 76755, 75838, 59336, 110035, 76924, 45951, 74051, 97680, 28095, 58377, 81790, 6860, 99283, 75438, 96903, 67110, 95556, 86577, 83547, 95255, 71983, 95077, 92637, 52698, 87727, 85860, 73315, 61892, 103756, 108453, 49407, 100474, 103731, 38978, 66802, 27738, 89172, 77022, 85171]),
  (3072690, [115385, 92061, 80757, 52843, 90166, 78580, 0, 85031, 61416, 115737, 96441, 66961, 88533, 104769, 68473, 87554, 82638, 33820, 97113, 83313, 86160, 58353, 39457, 49937, 101485, 91957, 81420, 47138, 103134, 93465, 102495, 85882, 86025, 41329, 86763, 82936, 66172, 54598, 79022, 53371])
]
private def row7 : MatrixRow := [
  (2998814, [78844, 56732, 79971, 78667, 69614, 77685, 71144, 58677, 79692, 83175, 90816, 73113, 69001, 83081, 81742, 71779, 62388, 81833, 68756, 71659, 85666, 104948, 66076, 90311, 85495, 81027, 62644, 65902, 66290, 72493, 69767, 74098, 64251, 63010, 82137, 76653, 81690, 75852, 71923, 70212]),
  (3180205, [76112, 105277, 89526, 134459, 105467, 62854, 78087, 50337, 78925, 89303, 74805, 94288, 119304, 30296, 31795, 102650, 61952, 84624, 102948, 88600, 66799, 78340, 72784, 70795, 60199, 97099, 70202, 80061, 90005, 78909, 78752, 52259, 50856, 62752, 102956, 97520, 62308, 114256, 65878, 65866]),
  (3014410, [67413, 117314, 89822, 89993, 79518, 48074, 81779, 137408, 34526, 59673, 38417, 88322, 42876, 92474, 65494, 65717, 48113, 80489, 81934, 63316, 69226, 81858, 61945, 89120, 99348, 63310, 36995, 74424, 89240, 67563, 53727, 107498, 52942, 86637, 69467, 93518, 81580, 83642, 90849, 88849]),
  (3190473, [84037, 64794, 76062, 61314, 92297, 62744, 104139, 94411, 100744, 87069, 88707, 112136, 90630, 110904, 109313, 63818, 91133, 76715, 94135, 71937, 93693, 63512, 112063, 92538, 57147, 52440, 45258, 95006, 112404, 77019, 34490, 35933, 80214, 83490, 110734, 63797, 38243, 50126, 96552, 58775]),
  (3366809, [72344, 97649, 41978, 108235, 65607, 95342, 76431, 50945, 56113, 46344, 117614, 93813, 88036, 110673, 94960, 102213, 73830, 83462, 94662, 92984, 32011, 110457, 96457, 63699, 98159, 93436, 91927, 82349, 97778, 56274, 81315, 108214, 123789, 94833, 83312, 86433, 94995, 52312, 86687, 69137]),
  (2949189, [66276, 62594, 71110, 67046, 53643, 72413, 79465, 82419, 94135, 109941, 71304, 64591, 51794, 31934, 73505, 91052, 56684, 79255, 86637, 65782, 95762, 57834, 101415, 25130, 87335, 70370, 62272, 73418, 84231, 44623, 98519, 57569, 79281, 134901, 75340, 57021, 131884, 46301, 72145, 62258]),
  (3058747, [90915, 77823, 69836, 63712, 63561, 74935, 83704, 115989, 101119, 43215, 88753, 71339, 94144, 32782, 105503, 77655, 64859, 87831, 51883, 127578, 64973, 62156, 38167, 101829, 114157, 42023, 110198, 98726, 46337, 68465, 104230, 50395, 55248, 85214, 82186, 80537, 50724, 61228, 64816, 90002]),
  (2972150, [76139, 91769, 72703, 69322, 26815, 84553, 93087, 75607, 55386, 44205, 74655, 51783, 90061, 89162, 33888, 92979, 109312, 65334, 52699, 80335, 112529, 79098, 69555, 80157, 31271, 45529, 69438, 52945, 51901, 77729, 92935, 74066, 121502, 59919, 109933, 38944, 71184, 114532, 80978, 108211])
]
private def row8 : MatrixRow := [
  (3024598, [78181, 60319, 91412, 80467, 73327, 80719, 64687, 75411, 82950, 59403, 99217, 67657, 68027, 85219, 83066, 87861, 63110, 78137, 80176, 66939, 76802, 82847, 73842, 76258, 68998, 92909, 73326, 81582, 71708, 63899, 63008, 74689, 63105, 63062, 81428, 67529, 92857, 73553, 71751, 85160]),
  (3296356, [119777, 57071, 91799, 74145, 66372, 102871, 68439, 81132, 50109, 110038, 79779, 87962, 74256, 76342, 121281, 82704, 75119, 64717, 50242, 49453, 45448, 68752, 110570, 71368, 64675, 55042, 114277, 72306, 77727, 98057, 72815, 76397, 77874, 107342, 101286, 108733, 83887, 136947, 62522, 106723]),
  (3204915, [63790, 59477, 62089, 38400, 69063, 92031, 103170, 78723, 93079, 105571, 43988, 74777, 101977, 122680, 45451, 71325, 98332, 122132, 85708, 96867, 73390, 82546, 91035, 83491, 85848, 87601, 102749, 81935, 80908, 63960, 78991, 63636, 41587, 51160, 47703, 78192, 104605, 101773, 84186, 90989]),
  (3276104, [78186, 61271, 59288, 37877, 92411, 82730, 88371, 89027, 72295, 113295, 61020, 89464, 90964, 125426, 45283, 65726, 127267, 121413, 85140, 82338, 82910, 91663, 82578, 78962, 84903, 92330, 110698, 113883, 94079, 41190, 84197, 67484, 62472, 46931, 51509, 69955, 104944, 91746, 76166, 78712]),
  (3362754, [74826, 57332, 107324, 68672, 88250, 103279, 79509, 88209, 79947, 81725, 89052, 106800, 75693, 44388, 77806, 66969, 121699, 55532, 92006, 110824, 98864, 86116, 92431, 120285, 83487, 131254, 67779, 56353, 34156, 96983, 57652, 108696, 99755, 95703, 46466, 85967, 92843, 76239, 100300, 61583]),
  (3067516, [91240, 88192, 91458, 120691, 101940, 56852, 81398, 39637, 64977, 74007, 66704, 70071, 107238, 23896, 59470, 70688, 60324, 94629, 111591, 111056, 52517, 95121, 69777, 49692, 50893, 96008, 70977, 72843, 98224, 68638, 72332, 43503, 75150, 61758, 81575, 86780, 59485, 125327, 93724, 57133]),
  (2910597, [56040, 96343, 77776, 82165, 77993, 63450, 54995, 107956, 38566, 44286, 28113, 86112, 64029, 88489, 53256, 39868, 39508, 57782, 86349, 62788, 71298, 84158, 68010, 78312, 105387, 38867, 56020, 96955, 79649, 73178, 48541, 121792, 44696, 100234, 73216, 104306, 89079, 86360, 91699, 92976])
]
private def row9 : MatrixRow := [
  (3097486, [85704, 72542, 89953, 87465, 74372, 79160, 70383, 61485, 92867, 85278, 77941, 72498, 75807, 86803, 79429, 71555, 62372, 82056, 68248, 75059, 90578, 89656, 75742, 84716, 82890, 78276, 76418, 94263, 51691, 69921, 68568, 85017, 63651, 65631, 89215, 91574, 80359, 62537, 70692, 75114]),
  (3041614, [95543, 46512, 85572, 70562, 67190, 87738, 78290, 82179, 65557, 97832, 54924, 110101, 95814, 74290, 117958, 75280, 46383, 62175, 20369, 41628, 50393, 35825, 92561, 71912, 48891, 76277, 97469, 78851, 80717, 86912, 86081, 89187, 86189, 87958, 71732, 90969, 75426, 124662, 38858, 94847]),
  (3238997, [56088, 61786, 59216, 24320, 81268, 75776, 83350, 91565, 101114, 101887, 74338, 87501, 95542, 123501, 41863, 83965, 99020, 124502, 98573, 98743, 66880, 84776, 93067, 78476, 68448, 64550, 90374, 90333, 82890, 58802, 83341, 82008, 47751, 47736, 53861, 78208, 117404, 113821, 85374, 86979]),
  (3309563, [67181, 112654, 36699, 103409, 77428, 91757, 89414, 36923, 57122, 67724, 100604, 113777, 88046, 96031, 107779, 97418, 81237, 96881, 88355, 71238, 46056, 109354, 65619, 54269, 104211, 94097, 85242, 92100, 81850, 47305, 77671, 110077, 126011, 81166, 76650, 58747, 77149, 58265, 82052, 99995]),
  (3244395, [74944, 80628, 83238, 63539, 105163, 101344, 90208, 69745, 81395, 64432, 102658, 84152, 96655, 39403, 67050, 40290, 106669, 30166, 83047, 86342, 89538, 84195, 93236, 114712, 71708, 124136, 90740, 57675, 50524, 88732, 46795, 111403, 88972, 116937, 37224, 88967, 106586, 73841, 84372, 73034]),
  (3014301, [89850, 89996, 87164, 127610, 94063, 56672, 66279, 68893, 87196, 74598, 55739, 82421, 98176, 16263, 52315, 82450, 90209, 102944, 64168, 87946, 59692, 104813, 82146, 50421, 67631, 99010, 70567, 51919, 85933, 64456, 84840, 64826, 49887, 58350, 72675, 87878, 34768, 114828, 108617, 26092])
]
private def row10 : MatrixRow := [
  (3021442, [81358, 68685, 90975, 74588, 60808, 64266, 60264, 70761, 97820, 63623, 91520, 75898, 63805, 80335, 80472, 79522, 63256, 75548, 73636, 67775, 83945, 83981, 71493, 70577, 75515, 90946, 83965, 88731, 67553, 73481, 58599, 73420, 72092, 66570, 74841, 68803, 92027, 78851, 85581, 75556]),
  (3133478, [107637, 39470, 89998, 101050, 52549, 89609, 67178, 99257, 71595, 105761, 71385, 92131, 76173, 67194, 117291, 68038, 68765, 72581, 41295, 40731, 49197, 75255, 115350, 71008, 61127, 45814, 112785, 55343, 86857, 83996, 82668, 98040, 77792, 73061, 67249, 108412, 64305, 117515, 56718, 91298]),
  (3175502, [100978, 97493, 76552, 34745, 88355, 80690, 85050, 60746, 112819, 70947, 71457, 81704, 100481, 67872, 114808, 84858, 100008, 69047, 90149, 52871, 83669, 71058, 117254, 104194, 77542, 26873, 38530, 102933, 107099, 74364, 45843, 67372, 69298, 77740, 112730, 73500, 50804, 72951, 105982, 54136]),
  (3200857, [69037, 130252, 18175, 93532, 60614, 108788, 69366, 48654, 63827, 73368, 101751, 117783, 88965, 101738, 79441, 86836, 78356, 87659, 69127, 60554, 32100, 108732, 77619, 64408, 107970, 98809, 92656, 76514, 63221, 58492, 69936, 90556, 106062, 97039, 90106, 48459, 58894, 67172, 95528, 88761]),
  (3257242, [62925, 61429, 88218, 84921, 97071, 84118, 108557, 81366, 76030, 98627, 103565, 78890, 88135, 43621, 69242, 69221, 104905, 40639, 78908, 80515, 96794, 67799, 94393, 133436, 91268, 134302, 60124, 62040, 34268, 88935, 45993, 115446, 95547, 99768, 33554, 90656, 82408, 70537, 91022, 68049])
]
private def row11 : MatrixRow := [
  (3037454, [95618, 78468, 84052, 79406, 62737, 72314, 71792, 61784, 91696, 74247, 86503, 71254, 75016, 94352, 88250, 76962, 67471, 76491, 62284, 75761, 85038, 77355, 70071, 75533, 81210, 91016, 73198, 75659, 64008, 62329, 76374, 76260, 45792, 83828, 74541, 71267, 77937, 72378, 85318, 71884]),
  (2802155, [48842, 100954, 74461, 71729, 78898, 60824, 75328, 116654, 38775, 40355, 2272, 91777, 59761, 84495, 61082, 39375, 66641, 62467, 77188, 82788, 69877, 84172, 76593, 66181, 101509, 71300, 53588, 78460, 69633, 67870, 42998, 114619, 41946, 86013, 89521, 74522, 59574, 73298, 66195, 79620]),
  (3088144, [68726, 45093, 64635, 40675, 94406, 84951, 86680, 64766, 105685, 77283, 70322, 101237, 92409, 71016, 119903, 89848, 99703, 61971, 85824, 51595, 98976, 74280, 78241, 104444, 68491, 59919, 25481, 111895, 108956, 72860, 26048, 56887, 85003, 70925, 126507, 77450, 45932, 72504, 95118, 51499]),
  (3305142, [86225, 103715, 16820, 114749, 65962, 100798, 69800, 48409, 65919, 57032, 90166, 116483, 92573, 94422, 101885, 88910, 55239, 93768, 79429, 95147, 45488, 110646, 99449, 71918, 99756, 99147, 91566, 77484, 78210, 88654, 63303, 104277, 121939, 58601, 83322, 51841, 96901, 35509, 88791, 100889])
]
private def row12 : MatrixRow := [
  (3076281, [87326, 80172, 83092, 70139, 71598, 76448, 71336, 61499, 83818, 83307, 85494, 60187, 71739, 82795, 69318, 61679, 45840, 77104, 69761, 83882, 66873, 79104, 74345, 97403, 74911, 95194, 77891, 89239, 72308, 75434, 69866, 77393, 75284, 76690, 92558, 76198, 85356, 73395, 82726, 87579]),
  (3024110, [108341, 56094, 85959, 75032, 79339, 104517, 120228, 85233, 50838, 91481, 70865, 100065, 58602, 71381, 94620, 88141, 54148, 43802, 38094, 50020, 36052, 52211, 90227, 46656, 43009, 69978, 98938, 71024, 83460, 117488, 72103, 81668, 74438, 50952, 65851, 109909, 80958, 105528, 56815, 90045]),
  (3299897, [42244, 59316, 63288, 58758, 65366, 106884, 98046, 90102, 81227, 106626, 69284, 64616, 84191, 105005, 68266, 87852, 81088, 103739, 94123, 72969, 102855, 120625, 78058, 81014, 69481, 90112, 96895, 113966, 122758, 63443, 102413, 77282, 50935, 25365, 42345, 93745, 100194, 96819, 87826, 80776])
]
private def row13 : MatrixRow := [
  (3119319, [83263, 84280, 91433, 80858, 75311, 90261, 70048, 85102, 94538, 73891, 81644, 60196, 69485, 76410, 72181, 65332, 63345, 75911, 85536, 58883, 73538, 101248, 82279, 83169, 70103, 77356, 84227, 80874, 87382, 81618, 83303, 81410, 62467, 65244, 91543, 68398, 86006, 61089, 80118, 80039]),
  (3140867, [99926, 65012, 108191, 70648, 59778, 69045, 102634, 75203, 38772, 101577, 71657, 83955, 83814, 73271, 129056, 116070, 88591, 67111, 43743, 18188, 48205, 72871, 104626, 54756, 64412, 80122, 124667, 64587, 72436, 83786, 84213, 83414, 56338, 87387, 70286, 98507, 68305, 86067, 68371, 101269])
]
private def row14 : MatrixRow := [
  (3148142, [74481, 79117, 102799, 80376, 79032, 70357, 71955, 73500, 84644, 89855, 91436, 57562, 70328, 84039, 79179, 72431, 74510, 92034, 85744, 87291, 58602, 76408, 87206, 83967, 68987, 78918, 68113, 90960, 76746, 87601, 72908, 86571, 66416, 76993, 92573, 57114, 75506, 76119, 78683, 87081])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private theorem packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 77660 (40 * (77660 * 77660))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 77660 (40 * (77660 * 77660)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private theorem packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 77660 (40 * (77660 * 77660))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 77660 (40 * (77660 * 77660)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private theorem packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 77660 (40 * (77660 * 77660))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 77660 (40 * (77660 * 77660)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x003befd : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x003befd : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x003befd : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x003befd : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x003befd : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x003befd : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 77660 40 certificate certificateShape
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

end Mask03BEFD

namespace Mask03BEFE

private def points : List Nat := [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 40000, 40000, 40000, 40000, 40000, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 20000, 20000, 20000, 20000, 20000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 10. -/
private def E7 : List Nat := [1, 2, 3, 5, 6, 7, 16, 17]
private def I7 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (4, 12), (5, 13), (6, 14), (13, 0), (14, 1)]
private def A7 : List (List Int) := [
  [], [], [1411, -634], [],
  [-668, -3901, -20920], [11268, -26436, -2976, -2377], [], [-3594, -1117],
  [], [-251, 236], [], [-1005, -3610, -20401],
  [9319, -22047, -2574, -2076], [6133, -18068, -1735], [88, 72], [-2856, -3102],
  [], [], [], [8987, -21160, -2486, -1933],
  [5685, -16758, -1653], [], [12144, 11551], [],
  [], [], [], [],
  [], [3936, 6464], [], [5788, -9073],
  [], [], [], [],
  [-1717, -1055], [], [2856, -4522], [-956, 1482],
  [], [], [], [],
  [], [], [-986, 1171], [],
  [], [], [], [],
  [], [], [-204, -1962, -10043], [9353, -21688, -2235, -1885],
  [], [], [], [],
  [], [], [], [3086, -9105, -863]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [], [-2395, 34, 4469, 25147], [10133, 11491],
  [-9902, 5989, -9584, -8951, 24770], [], [], [],
  [], [], [3501, 3304, -22100, 2853], [-2123, 552, 4334, 22843],
  [-11432, -17314], [-7265, 9581, -9398, 6315, 25742], [], [],
  [], [], [-6461, 18313], [4603, 4305, -28026, 3087],
  [7052, -14431, -11934], [13027, -2837], [], [],
  [], [], [], [],
  [5190, -1764], [5968, -12267, -10120], [13046, -2854], [-7315, 4254, -8151, 1475, 26472],
  [], [], [], [],
  [], [3943, -1499], [8724, -17869, -14763], [-11501, -17344],
  [-9439, 9755, -10295, -4510, 23638], [], [], [],
  [], [], [], [4802, 4824, -24849, 2070],
  [-1418, -347, 3626, 22370], [10118, 11483], [], [],
  [], [], [], [-6403, 14241],
  [4325, 4872, -20729, 2153], [-1875, 207, 4706, 25854], [-9985, 9083, -11208, -1459, 29380], []]
private def w7 : List Nat := [45000, 74027, 98356, 99979, 95829, 77980, 87095, 107555, 0, 44993, 73228, 89598, 76379, 100755, 94013, 91840, 0, 0, 45000, 93076, 95286, 89332, 87098, 78264, 0, 0, 0, 45000, 77950, 95480, 86595, 102018, 0, 0, 0, 0, 44795, 76533, 92784, 96005, 0, 0, 0, 0, 0, 45000, 108170, 85293, 0, 0, 0, 0, 0, 0, 39761, 33021, 0, 0, 0, 0, 0, 0, 0, 40339]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 5 = true := by decide
private theorem fast7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.fastRow E7 (SevenPointCertificate.resZ E7 A7 B7 w7)) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7 fast7

/-! Shift 11. -/
private def E8 : List Nat := [1, 2, 4, 5, 6, 9, 15, 16, 17]
private def I8 : List (Nat × Nat) := [(0, 10), (1, 11), (3, 8), (4, 13), (5, 14), (7, 12), (12, 0), (13, 1), (14, 2)]
private def A8 : List (List Int) := [
  [], [41, -38], [], [1344, 1305, -20059],
  [4951, -12814, 7388, 12726], [-15241, -14295, -12745], [-152, 359], [-437, -1214],
  [223, 191], [], [], [],
  [4900, -16014, 9350, 15002], [17501, -13543, -11398], [1243, 1090, -20304], [-270, -938],
  [-788, -69], [7517, -2556], [], [],
  [-742, -246], [-6630, 4471], [-12644, -11293, -10706], [15563, -12032, -9974],
  [4083, -1388], [], [238, 1281], [],
  [], [], [-155, -221], [],
  [], [-132, -278], [3186, 2038, -2007], [-1913, -4041],
  [], [], [], [],
  [], [531, -494], [949, 1021, -346], [506, 1070],
  [], [], [], [],
  [], [], [], [],
  [-38, 905], [5577, 3031, -3685], [], [],
  [], [], [], [],
  [-6392, -6228, -5253], [843, 175, -12309], [1617, -6621, 3726, 5953], [],
  [], [], [], [],
  [], [], [502, -2201, 1192, 1978], [10080, -7753, -6313],
  [], [], [], [],
  [], [], [], [],
  [2625, -1658]]
private def B8 : List (List Int) := [
  [], [], [1687, 894, 25942, -18486], [],
  [], [], [968, -8909, -7921, -8885, 15685], [11449, -13856, -16958, 8899],
  [-19550, 26090, 2310], [25532, -16887, -7328, 6667, -18389], [], [],
  [], [], [], [15570, -17639, -1523, -11173],
  [867, -10356, -8594, -10683, 18884], [9533, -12029, -12988, 7556], [], [-5619, 4773, 13539, -24560],
  [], [], [], [],
  [-13476, 18006, 1473], [21012, 8425], [17158, -19242, -1777, -12212], [-2691, -5024],
  [-3347, -11889], [], [], [],
  [17605, -17039, -13125, 6207, -13288], [], [], [],
  [-8479, -5873], [-1103, -2411], [6075, -7391], [25046, -8637, 2243, 3848, -16363],
  [], [-2467, 3636, 22134, -24442], [], [],
  [], [-1613, -5474], [7988, -9649], [-6718, -4651],
  [], [], [], [],
  [], [], [], [],
  [], [13063, -16518, -16468, 9507], [-15724, 21006, 1680], [535, -10160, -7782, -11186, 18779],
  [], [], [], [],
  [], [], [452, -11285, -8271, -12665, 21066], [12799, -16348, -16340, 9572],
  [15978, -18315, -1556, -11452], [18108, -14107, -8609, 5193, -13496], [], [],
  [], [], [], [16972, -19862, -1634, -12160],
  [862, -10255, -8472, -10613, 18550], [21217, 8533], [-3076, 3040, 17273, -22574], [22292, -9801, -1060, 4169, -14501],
  []]
private def w8 : List Nat := [45000, 51331, 69081, 98081, 94416, 88417, 96591, 85424, 66583, 0, 45000, 77957, 82723, 88665, 91404, 85916, 87338, 93779, 0, 0, 44968, 116801, 95321, 92336, 93669, 94375, 79067, 0, 0, 0, 44996, 70525, 70618, 79741, 79075, 77346, 0, 0, 0, 0, 45000, 64641, 85329, 80445, 88278, 0, 0, 0, 0, 0, 45000, 87907, 83743, 91155, 0, 0, 0, 0, 0, 0, 39637, 71880, 73877, 0, 0, 0, 0, 0, 0, 0, 44476, 68831, 0, 0, 0, 0, 0, 0, 0, 0, 44516]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 5 = true := by decide
private theorem fast8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.fastRow E8 (SevenPointCertificate.resZ E8 A8 B8 w8)) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8 fast8

/-! Shift 12. -/
private def E9 : List Nat := [1, 3, 4, 5, 9, 15, 16, 17]
private def I9 : List (Nat × Nat) := [(0, 11), (2, 8), (3, 9), (4, 14), (7, 13), (12, 1), (13, 2), (14, 3)]
private def A9 : List (List Int) := [
  [-1507, -241], [], [], [7718, -19122],
  [-3575, -2830], [3149, 1], [], [-884, 1062],
  [], [], [-4228, -7], [-9119, -13907, -11212],
  [-8017, 1609, 19057], [-2055, 1925], [2587, -1805], [538, -1904],
  [], [], [], [1100, 3563],
  [-8439, -12762, -10342], [429, -348], [710, -3399], [1593, -22],
  [], [], [], [],
  [], [6063, -1246], [1368, 458], [],
  [], [], [], [],
  [], [], [786, -150], [4307, 1968],
  [], [], [], [],
  [], [-2015, -1117], [6153, -15337], [-3356, 854, 9299],
  [], [], [], [],
  [], [], [-4244, 804, 9947], [-4433, -6832, -5631],
  [], [], [], [],
  [], [], [], [-378, 882]]
private def B9 : List (List Int) := [
  [], [], [-14376, 19202, 21785], [],
  [], [-18786, 22567, -2520, -5293], [4888, 18670], [-7736, 19661],
  [-9072, 13489, 18554], [], [], [],
  [], [-4333, -8748, -26233], [-21147, 3750, -1225, 7559], [-15170, 18160, -2246, -4368],
  [], [8585, 23270, -11680, 20870], [], [],
  [], [-7663, 19475], [-3977, -8191, -24811], [-25776, 3134, -2210, 9774],
  [], [], [5419, 9642], [],
  [8048, 21058, -10691, 18772], [], [], [],
  [], [6627, 12233], [], [],
  [], [], [], [],
  [], [], [], [4318, 16662],
  [-16525, 20038, -1490, -4393], [], [], [],
  [], [], [], [-19398, 23518, -1829, -5163],
  [-23369, 3498, -1591, 8715], [5622, 17518, -8434, 14571], [], [],
  [], [], [], [-26526, 4061, -1508, 9974],
  [-4174, -8434, -25370], [-15536, 20940, 24208], [7680, 17884, -9378, 17639], []]
private def w9 : List Nat := [44883, 89574, 67501, 98737, 118960, 74676, 101376, 97584, 0, 45000, 59747, 99886, 88819, 80429, 93507, 90600, 0, 0, 45000, 113187, 102947, 98084, 84470, 81141, 0, 0, 0, 45000, 71255, 103270, 71926, 78906, 0, 0, 0, 0, 45000, 85194, 88126, 82269, 0, 0, 0, 0, 0, 44734, 75247, 51782, 0, 0, 0, 0, 0, 0, 39119, 76202, 0, 0, 0, 0, 0, 0, 0, 44953]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 4 = true := by decide
private theorem fast9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.fastRow E9 (SevenPointCertificate.resZ E9 A9 B9 w9)) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9 fast9

/-! Shift 13. -/
private def E10 : List Nat := [2, 3, 4, 7, 9, 15, 16]
private def I10 : List (Nat × Nat) := [(1, 8), (2, 9), (3, 10), (6, 12), (7, 14), (12, 2), (13, 3)]
private def A10 : List (List Int) := [
  [], [], [3781, 2386], [],
  [-12901, 12582, 10431], [], [1148, 7723], [],
  [223, -61], [], [4954, 2313], [7832, -13800],
  [385, 3061], [-940, -2063], [], [],
  [], [-16988, 16622, 13817], [], [-1265, -3166],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [2466, 1123], [-13151, 12951, 10710], [], [],
  [], [], [], [],
  [3502, -5935]]
private def B10 : List (List Int) := [
  [], [], [], [],
  [], [-16012, 6653, 20799], [5495, 20296], [14385, -1357, 23057],
  [], [], [], [],
  [-28737, 6174, -4091], [-15988, 6643, 20880], [26578, -12586], [15616, -1582, 24830],
  [], [], [], [16624, 10591],
  [-22354, 4678, -3085], [-12489, -13326], [], [],
  [], [], [], [],
  [], [], [-10932, -11561], [22613, -10800],
  [], [], [], [],
  [], [], [-25696, 5283, -3457], [5771, 21407],
  [], [], [], [],
  [], [17570, 10527], [-15086, 6249, 19538], [16354, -1612, 26196],
  []]
private def w10 : List Nat := [45000, 82980, 75759, 103322, 98319, 83337, 94845, 0, 44996, 76855, 118505, 107410, 75490, 82956, 0, 0, 45000, 82206, 107341, 99992, 93444, 0, 0, 0, 45000, 88600, 84992, 99023, 0, 0, 0, 0, 45000, 95421, 87581, 0, 0, 0, 0, 0, 44632, 49414, 0, 0, 0, 0, 0, 0, 42625]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 3 = true := by decide
private theorem fast10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.fastRow E10 (SevenPointCertificate.resZ E10 A10 B10 w10)) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10 fast10

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 3, 4, 6, 7, 15, 17]
private def I11 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (3, 11), (5, 12), (6, 13), (12, 3), (14, 0)]
private def A11 : List (List Int) := [
  [-952, 132], [1188, -1277], [843, 1854], [-118, -2240],
  [-13499, -7743], [-19705, 12811], [751, 1347], [-521, -3211],
  [], [618, 391], [1, -1242], [2118, -1160],
  [-17321, 11149], [22494, -10729, -6250], [], [5621, 1198],
  [], [], [896, -320], [315, -60],
  [18950, -8838, -5232], [-18987, -11835, 6707], [-682, -3051], [],
  [], [], [], [-113, 179],
  [-17767, -10734, 6271], [], [3434, 629], [1593, 2960],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [-10806, -6759, 3891], [-11311, -6428],
  [], [], [], [],
  [], [], [], [7161, -3470, -1996]]
private def B11 : List (List Int) := [
  [], [], [], [-506, 1596, -25524, 14995],
  [], [], [-9379, -27459, 7060], [4323, 837, -23081],
  [-8463, 9368, -11810, 23877], [], [], [],
  [], [], [24294, -5076], [22636, 8597],
  [326, 1392, -23513, 13212], [-7658, 8692, -10735, 22019], [], [],
  [], [], [19457, 9496], [-6542, -19615, 4646],
  [], [-9, 1576, -23544, 13132], [-8742, 9191, -12090, 23666], [],
  [], [], [4617, 738, -22675], [24565, -5133],
  [-565, -7248], [8128, -4154], [-2016, 2492], [],
  [], [], [], [],
  [], [-665, -8685], [7696, -3895], [-6583, 11635],
  [-10323, 11488, -14293, 28846], [], [], [],
  [], [], [], [],
  [3714, 743, -21758], [20362, 9749], [], [],
  [], [], [], [],
  [-9421, -26859, 7471], [22711, 8740], [-367, 2041, -30707, 17584], []]
private def w11 : List Nat := [44953, 76399, 83318, 75791, 105246, 92379, 75290, 91863, 0, 44972, 83209, 83245, 94617, 83197, 89201, 89033, 0, 0, 44954, 76637, 96255, 89000, 96072, 97543, 0, 0, 0, 44997, 96489, 111064, 92589, 87945, 0, 0, 0, 0, 45000, 56253, 95612, 76701, 0, 0, 0, 0, 0, 45000, 94517, 90391, 0, 0, 0, 0, 0, 0, 36119, 48714, 0, 0, 0, 0, 0, 0, 0, 41634]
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
  (2692818, [72394, 93776, 63482, 59994, 71412, 63693, 52293, 79104, 51724, 77048, 69792, 65516, 68794, 61658, 80328, 43757, 73483, 59473, 63145, 75714, 68655, 82152, 61013, 71636, 71790, 78379, 75092, 58957, 65405, 53577, 83107, 56673, 71958, 53006, 63177, 67869, 61061, 65571, 74550, 62610]),
  (2498034, [33169, 52654, 85844, 53125, 58913, 66158, 85698, 54525, 96261, 44227, 74282, 70565, 42767, 122889, 69253, 47185, 45464, 71774, 64416, 45761, 76784, 93568, 68646, 46940, 40504, 101968, 43895, 61247, 70419, 70054, 88188, 70272, 40040, 20963, 34678, 43853, 111823, 40816, 45846, 42600]),
  (2825386, [53031, 42812, 4814, 77948, 68617, 92700, 82008, 74654, 84721, 64289, 89655, 56080, 109146, 35017, 81222, 94770, 88865, 60530, 72793, 58282, 79341, 88762, 68197, 88406, 88231, 85787, 80876, 78602, 59243, 68000, 57855, 41327, 36376, 63685, 40824, 98957, 109918, 84641, 51723, 62681]),
  (2778613, [67114, 62339, 29686, 83594, 80196, 91136, 75452, 47781, 103217, 40560, 76266, 62248, 109853, 20534, 80331, 71656, 94728, 40775, 73309, 38130, 68486, 86470, 101685, 81778, 92706, 62587, 91520, 83453, 70317, 81849, 65572, 59726, 25326, 76874, 26992, 105831, 56370, 48348, 77018, 66800]),
  (2879671, [97855, 7225, 103735, 74091, 84437, 85529, 57433, 75265, 65863, 95209, 77565, 69890, 93566, 78656, 54995, 60673, 35548, 72835, 51710, 53435, 94065, 47592, 47905, 77912, 88717, 98641, 98295, 96186, 28851, 58657, 92636, 110850, 76142, 62015, 59490, 55159, 46455, 90167, 80144, 74277]),
  (2899744, [49573, 65779, 79454, 89152, 80273, 85694, 71745, 69561, 83967, 90911, 85688, 72966, 24760, 53613, 58674, 101018, 39753, 77249, 76383, 80790, 66027, 73619, 95136, 39197, 109596, 61663, 68024, 37626, 98135, 34034, 98812, 71671, 51656, 61165, 128316, 95987, 49067, 98740, 62197, 62073]),
  (2707601, [74959, 99989, 97998, 106375, 47971, 77996, 36640, 38017, 73785, 23520, 64021, 104811, 33930, 54566, 71624, 53174, 90839, 57029, 56923, 56025, 93719, 29457, 42317, 61420, 86491, 55524, 77342, 103845, 67223, 78749, 31982, 42530, 86647, 70170, 84739, 56747, 87174, 89560, 82876, 58897]),
  (2779496, [85972, 81395, 40659, 68730, 81002, 75969, 28426, 90653, 61905, 78084, 82613, 77620, 61286, 119397, 56732, 94352, 84098, 87235, 47016, 65216, 44712, 94900, 115779, 51764, 46467, 29075, 72474, 100066, 58676, 50993, 52165, 62121, 63703, 102649, 52810, 26526, 57371, 99055, 59527, 70303]),
  (2636683, [60314, 49210, 71478, 88195, 43844, 38071, 51113, 65841, 39301, 73466, 27739, 24673, 78506, 41029, 102999, 104853, 76937, 72096, 48124, 56493, 66766, 74923, 96591, 37140, 53331, 63980, 45455, 76637, 82430, 98896, 60929, 75811, 111085, 29034, 67060, 70908, 64995, 61328, 81875, 103227]),
  (2563738, [53959, 78189, 39874, 67090, 61914, 23919, 55693, 65073, 83963, 58635, 69955, 48277, 102491, 79481, 55856, 62307, 71411, 75527, 62370, 86768, 22067, 21336, 25737, 73017, 108941, 63836, 49248, 85242, 115378, 66039, 72212, 100574, 48926, 76484, 72171, 41048, 57548, 34570, 59550, 67062]),
  (2688260, [62868, 61705, 62896, 49503, 83765, 76646, 102116, 89208, 118588, 86328, 54051, 70573, 21702, 39964, 32433, 48130, 77894, 79529, 66369, 80277, 52668, 101012, 33347, 86306, 50259, 43158, 51202, 64083, 59268, 107169, 62027, 69284, 111930, 63519, 52281, 70920, 39306, 74597, 55013, 76366]),
  (2598575, [57135, 64469, 63608, 49489, 85840, 77033, 104123, 62271, 18493, 89842, 67695, 84432, 30080, 68952, 94689, 80344, 73385, 65437, 74527, 59027, 55766, 0, 77960, 95389, 22570, 105762, 92767, 53951, 78546, 85621, 42918, 48912, 40453, 79126, 61773, 58299, 40529, 51848, 60530, 74984]),
  (2723268, [65393, 41614, 72224, 50524, 72684, 64538, 87879, 90906, 113684, 86509, 84950, 79727, 26848, 48126, 47572, 40249, 85535, 86487, 80695, 88245, 65882, 108783, 28116, 87995, 61479, 41480, 47307, 58784, 56782, 98484, 37381, 58244, 109811, 77096, 52141, 77194, 45207, 53470, 59027, 84216]),
  (2624989, [45965, 94073, 42029, 47621, 61218, 24612, 57349, 70721, 82763, 65005, 65546, 74645, 121719, 74266, 49632, 54120, 51116, 78888, 92772, 64800, 27141, 31246, 45044, 72366, 101912, 84642, 50276, 94466, 87356, 60644, 57629, 105542, 70775, 75912, 90824, 54302, 50363, 52022, 20368, 73299]),
  (2727411, [57052, 43779, 80130, 91188, 59839, 50985, 50105, 97395, 41431, 58536, 41721, 24930, 79574, 38899, 103614, 93317, 58752, 79061, 42136, 63485, 78650, 81361, 92607, 48465, 50709, 71130, 51953, 65671, 87416, 93592, 45077, 89761, 107419, 38080, 73269, 74242, 83534, 53027, 81382, 104137])
]
private def row1 : MatrixRow := [
  (2675736, [61116, 79719, 61033, 62591, 67471, 56635, 72879, 77327, 62793, 69304, 62114, 66190, 67840, 72641, 76253, 65872, 54008, 59043, 56195, 71852, 97654, 63640, 65216, 74156, 95591, 68109, 69574, 52230, 57403, 54952, 57873, 58246, 70079, 78564, 52647, 64547, 67373, 60924, 71189, 72893]),
  (2680349, [24127, 62590, 82074, 62042, 80523, 68677, 75594, 28941, 111604, 49844, 95910, 78812, 61056, 114437, 67774, 51650, 43583, 32567, 63967, 33591, 84960, 88377, 83975, 36180, 37489, 86612, 60197, 62486, 91417, 85287, 76590, 72800, 68512, 55246, 61359, 63348, 91669, 26454, 96274, 61754]),
  (2884045, [77941, 52180, 11505, 75050, 94172, 90244, 56419, 64751, 80864, 68881, 68542, 65680, 95242, 35227, 97162, 54653, 91140, 73323, 73413, 54144, 54780, 98240, 88557, 92279, 88382, 75317, 89058, 79334, 52476, 88321, 62489, 58977, 22908, 58555, 55118, 96274, 108718, 70346, 96241, 67142]),
  (2775999, [83968, 71079, 22876, 66213, 77667, 84530, 54271, 97690, 63721, 70412, 64390, 84445, 68448, 116388, 70560, 91077, 66902, 66510, 57774, 67060, 66033, 99372, 90744, 33802, 42348, 37184, 91059, 100529, 76987, 46138, 47073, 60694, 75455, 97763, 80127, 32796, 49630, 104865, 40179, 57240]),
  (2859648, [86236, 33292, 90612, 53467, 79321, 91684, 40582, 53609, 61798, 76340, 95620, 75611, 95623, 84980, 57837, 69645, 86058, 75366, 51568, 49768, 102498, 51333, 44330, 80837, 77836, 97167, 90258, 75181, 40213, 68322, 99173, 113140, 88199, 46541, 53537, 71583, 21002, 98101, 68538, 62842]),
  (2945103, [66224, 86145, 80041, 83052, 96411, 80499, 71988, 54360, 77245, 85859, 84273, 89166, 31531, 56461, 71145, 96641, 52849, 86403, 81587, 77735, 53247, 76370, 95105, 50276, 115949, 58369, 73282, 53101, 97641, 22969, 107322, 71025, 71262, 36296, 95390, 104923, 48042, 78910, 50738, 75271]),
  (2609942, [90215, 70844, 65705, 62161, 46384, 39984, 110946, 33024, 20729, 33476, 85344, 32777, 86640, 69625, 32112, 54317, 46631, 99105, 74414, 66360, 69803, 90964, 66427, 74534, 53420, 49280, 85832, 65815, 54786, 69681, 95536, 25005, 75770, 75534, 100184, 67156, 64665, 78878, 74033, 51846]),
  (2686754, [97663, 79945, 76448, 41605, 47963, 102321, 77171, 57596, 48073, 47552, 44895, 85809, 68524, 52767, 68053, 65822, 69479, 31141, 78815, 138838, 50699, 55368, 63609, 24319, 47410, 66731, 59326, 46550, 55267, 74900, 86038, 102189, 64870, 92355, 39019, 86133, 87489, 67825, 73085, 63092]),
  (2734001, [63080, 51108, 77956, 96651, 44796, 32843, 57690, 86923, 37623, 73932, 24382, 35706, 77015, 41495, 97397, 105678, 65579, 78764, 49939, 56897, 70202, 86073, 93157, 40575, 52165, 75807, 41386, 80457, 83208, 98423, 68890, 75907, 108116, 43900, 62825, 78184, 70636, 63968, 76432, 108236]),
  (2546362, [27568, 74802, 33375, 70567, 49655, 22970, 39459, 60088, 88949, 62370, 68043, 62590, 101049, 73416, 47951, 52912, 53288, 92571, 63361, 85179, 30411, 22002, 34904, 69319, 87075, 64211, 55007, 82695, 109549, 77225, 68437, 106372, 48944, 82783, 75523, 52025, 62960, 59955, 61664, 65138]),
  (2645789, [82168, 57838, 67810, 91545, 88782, 79556, 80585, 80359, 119177, 100744, 56276, 37560, 33638, 50207, 29547, 60390, 71236, 77432, 78129, 81946, 54313, 86064, 31207, 76526, 64109, 62830, 40445, 69757, 55016, 96305, 45185, 49868, 92872, 90511, 46031, 65893, 32201, 49431, 69851, 42449]),
  (2547929, [49039, 52741, 70937, 53721, 83178, 84945, 81542, 50768, 26821, 92521, 55514, 65189, 37265, 76479, 86283, 70705, 70217, 54485, 83480, 50691, 49641, 9305, 83183, 116917, 27116, 95011, 85242, 63837, 71864, 75187, 39417, 45075, 39043, 79859, 88087, 66923, 38202, 42659, 41645, 93195]),
  (2710749, [81317, 67854, 70065, 66319, 84702, 68872, 87680, 79121, 123943, 102618, 56879, 52778, 31072, 42477, 34383, 64719, 88742, 61190, 83466, 80180, 61066, 104465, 26420, 100997, 58380, 46113, 40352, 76074, 62043, 95131, 63193, 54735, 101787, 78600, 35726, 63461, 36661, 55892, 53260, 68016]),
  (2682962, [40540, 63822, 46503, 66380, 40549, 24077, 52041, 82124, 86740, 75146, 77308, 68382, 103842, 78282, 67463, 57086, 69280, 77458, 73253, 85717, 19138, 38023, 27636, 76947, 97735, 56433, 59792, 67413, 114635, 68668, 75103, 103349, 42037, 82192, 95636, 42704, 72232, 55034, 77207, 75055])
]
private def row2 : MatrixRow := [
  (2643188, [60054, 86526, 58825, 67568, 74895, 63452, 54139, 70746, 56823, 76559, 55858, 67544, 66838, 71505, 69220, 43428, 66627, 82643, 60421, 74210, 82326, 74908, 58816, 69203, 75423, 66194, 68341, 60667, 54114, 59661, 68314, 58529, 50521, 57311, 58210, 71351, 60791, 59103, 90110, 71414]),
  (2702188, [59905, 72761, 67498, 46646, 66524, 70876, 57338, 72590, 91357, 51979, 80739, 71011, 41643, 112761, 69168, 49205, 59174, 40566, 58440, 56870, 63197, 112275, 81206, 72198, 38252, 114050, 62253, 46017, 103698, 65110, 87781, 75307, 78927, 44962, 69030, 41201, 115907, 29997, 70905, 32864]),
  (2600516, [96954, 80238, 70978, 70775, 44623, 49662, 114403, 15037, 49378, 25901, 68598, 31407, 93545, 61654, 35187, 59006, 52587, 81362, 58944, 54236, 72217, 76617, 81655, 96247, 54534, 35379, 84395, 68454, 61227, 53141, 100445, 38451, 83960, 90855, 83013, 63752, 54875, 53961, 71553, 61310]),
  (2677373, [63943, 79199, 42297, 71627, 76701, 66742, 48581, 94852, 63475, 61214, 79879, 86339, 66804, 109676, 78321, 90782, 73359, 66379, 55780, 54026, 37274, 89431, 95673, 53177, 35463, 12869, 80497, 110218, 43872, 27084, 56326, 68910, 73542, 94692, 50019, 44695, 47095, 96129, 57697, 72734]),
  (2858505, [99246, 10917, 87956, 53089, 75661, 73523, 38133, 67586, 52835, 86122, 96306, 82428, 94754, 81564, 63477, 54320, 87829, 56433, 75819, 48554, 92439, 56397, 58321, 73613, 92743, 89182, 95927, 62818, 37997, 75137, 103874, 108108, 97282, 49689, 66295, 49821, 32217, 91939, 76626, 61528]),
  (2602370, [88165, 77904, 96484, 88481, 63480, 72272, 41350, 65428, 65946, 30014, 63604, 87052, 27257, 40330, 77680, 58178, 97754, 67533, 74379, 43888, 109738, 34670, 29233, 53298, 79950, 47617, 68495, 97731, 72861, 69444, 39402, 47986, 66123, 65087, 90793, 38977, 100220, 76829, 48292, 38445]),
  (2646460, [73991, 68864, 61586, 61204, 77244, 77039, 91442, 67968, 23115, 86068, 74930, 69009, 27754, 79986, 70497, 81469, 77182, 57176, 81581, 54863, 58472, 16415, 71179, 91474, 31529, 106547, 100499, 55287, 78323, 94976, 54784, 51619, 30582, 73518, 65782, 66091, 44842, 42819, 44515, 104239]),
  (2694015, [88655, 80897, 71047, 45879, 56690, 97382, 84469, 62019, 35547, 67139, 40375, 93739, 83977, 61629, 70189, 69563, 60957, 23221, 90364, 121977, 64009, 63125, 59138, 12398, 54622, 58525, 34869, 58632, 49082, 91755, 78385, 94048, 51911, 102689, 55522, 80675, 82135, 73736, 69597, 53447]),
  (2661135, [60087, 54812, 82871, 99890, 42040, 46821, 39441, 69032, 47326, 71242, 14615, 22126, 79256, 39955, 103409, 101901, 71013, 80994, 66417, 69657, 59405, 82348, 98417, 42764, 51338, 80023, 53870, 73593, 73703, 99280, 79240, 62668, 104662, 28566, 64143, 61789, 61523, 64929, 68585, 87384]),
  (2596034, [44252, 81102, 46604, 56234, 52592, 29127, 67059, 63135, 87680, 65981, 54835, 69872, 101581, 60591, 67786, 54775, 60039, 68212, 64433, 78181, 15731, 38980, 33377, 68790, 115848, 72960, 56822, 95155, 124915, 65063, 71149, 94811, 53167, 71629, 73859, 34106, 48046, 60490, 50085, 76980]),
  (2651273, [92970, 67919, 93606, 28939, 60211, 79929, 62342, 63504, 59562, 53145, 41323, 83129, 84489, 53809, 58071, 92755, 40262, 30704, 107209, 122284, 66969, 70045, 40108, 45923, 31932, 51514, 57481, 47872, 62801, 55430, 52130, 112220, 42640, 73079, 51362, 103819, 81934, 79029, 83505, 65318]),
  (2686886, [69010, 73839, 70987, 58358, 85400, 75890, 98860, 74711, 28386, 77265, 71167, 63005, 37881, 78524, 93324, 82179, 72986, 74723, 83927, 47009, 45884, 9675, 81202, 101837, 35105, 105439, 96206, 36749, 88144, 80099, 43017, 52128, 40348, 86657, 52586, 64789, 50508, 53558, 63708, 81816]),
  (2769372, [92822, 60933, 61865, 69783, 68463, 74040, 101970, 80870, 135550, 114663, 68740, 45762, 29697, 58008, 39048, 45963, 79804, 80694, 65975, 82614, 55386, 79190, 47348, 81187, 61026, 50900, 37675, 66446, 53619, 99549, 28859, 60672, 112410, 69635, 59106, 81922, 50340, 72161, 72711, 71966])
]
private def row3 : MatrixRow := [
  (2655948, [58475, 85622, 63156, 65389, 56734, 64134, 80898, 83203, 60379, 71961, 59758, 63870, 72108, 65343, 72192, 59424, 48163, 70267, 61567, 74785, 94878, 65770, 57692, 72083, 80587, 79121, 64179, 72771, 58278, 53827, 68188, 53812, 59891, 58953, 49806, 62705, 64089, 71121, 70249, 60520]),
  (2692176, [74515, 95650, 107465, 96700, 78525, 60805, 36359, 55898, 59259, 37942, 74430, 86887, 31389, 44016, 75652, 41325, 112349, 72295, 85318, 46269, 89202, 31785, 42913, 58648, 75558, 43885, 72264, 94763, 60615, 61298, 48581, 53675, 74689, 64077, 75973, 41420, 118581, 89457, 55704, 66040]),
  (2551790, [95464, 60429, 69778, 39146, 53108, 42726, 102475, 26385, 31512, 42687, 87177, 37149, 90032, 62599, 29648, 42631, 65726, 95180, 71834, 50133, 68469, 88739, 79738, 69961, 56951, 32797, 73090, 50976, 61679, 55346, 98023, 22915, 83164, 82097, 94816, 62293, 71615, 59587, 74778, 68937]),
  (2602264, [62951, 69463, 29116, 68504, 77349, 90906, 51873, 89323, 58797, 65370, 78332, 65928, 64887, 96621, 46609, 82292, 60096, 68484, 44831, 67981, 48324, 100045, 93009, 32270, 42245, 36656, 86791, 92098, 61119, 32277, 34657, 70404, 59277, 94784, 61645, 11584, 54931, 113206, 55181, 82048]),
  (2830817, [42954, 92473, 72436, 85752, 90272, 89486, 68540, 47246, 77449, 73671, 81103, 93386, 29761, 53370, 62880, 111348, 38090, 80929, 70153, 60370, 63963, 65961, 87076, 57056, 107571, 48225, 61779, 30947, 86037, 31995, 112252, 79949, 67731, 52264, 91776, 107387, 47368, 89290, 52049, 68472]),
  (2678267, [74472, 48614, 56965, 66209, 89517, 61955, 85856, 90544, 119842, 85032, 51955, 50346, 11422, 51255, 38289, 60866, 70792, 69106, 71078, 74521, 49319, 92625, 26209, 97057, 66608, 52478, 46226, 79079, 61889, 99577, 55115, 52321, 113558, 95302, 41006, 76871, 43402, 74906, 63289, 62794]),
  (2585177, [51335, 48526, 62218, 75183, 84709, 94980, 87875, 58410, 31913, 85231, 58403, 53266, 34856, 88604, 74368, 70951, 60551, 75240, 83416, 69995, 60555, 1978, 70170, 92341, 20330, 92921, 102462, 64344, 71630, 82427, 44855, 52470, 40717, 72364, 76392, 76703, 42482, 32432, 55036, 82538]),
  (2669774, [105513, 76292, 87689, 43641, 60820, 84921, 75934, 55756, 35730, 50258, 43663, 84708, 76555, 86162, 72212, 80211, 62403, 26278, 92716, 125919, 42995, 69197, 47786, 30675, 60282, 61268, 48983, 40451, 51707, 83999, 62230, 91921, 43340, 93206, 35388, 101142, 76572, 77194, 67088, 56969]),
  (2707714, [51274, 55625, 81531, 77854, 59272, 45641, 41618, 70897, 36731, 65977, 26771, 49896, 86789, 44679, 114289, 104026, 63390, 82709, 55684, 66436, 81607, 80955, 91819, 34692, 54180, 62601, 44754, 72834, 80386, 116952, 60428, 65020, 123290, 34288, 71023, 74678, 54092, 60109, 76929, 85988]),
  (2758635, [53787, 64100, 93409, 108557, 54526, 46343, 51167, 74354, 43402, 73742, 34516, 28176, 92284, 54181, 110817, 104096, 62526, 74372, 53112, 62343, 61608, 93221, 91222, 43735, 54288, 69376, 53867, 73615, 66077, 104157, 60995, 72837, 109455, 38220, 64467, 65319, 65890, 53481, 75863, 101132]),
  (2815317, [114280, 82373, 83508, 41362, 44200, 97167, 99451, 63619, 64437, 61292, 60628, 66089, 74999, 80734, 85448, 72684, 81115, 35875, 82997, 137084, 54707, 48610, 61274, 26059, 56530, 61558, 52270, 51803, 31061, 72718, 60813, 103306, 61014, 88491, 63827, 97174, 94446, 70230, 67258, 62826]),
  (2684845, [70724, 68077, 68041, 61649, 66424, 62714, 95256, 61041, 44112, 96079, 50540, 103870, 41269, 62049, 60173, 79988, 95437, 84020, 71513, 69050, 49445, 7076, 93859, 109513, 16542, 108435, 101025, 56394, 89103, 58900, 42701, 50006, 42545, 59203, 66885, 64813, 48038, 47201, 73547, 87588])
]
private def row4 : MatrixRow := [
  (2691367, [56286, 76463, 72952, 65569, 56772, 67262, 53595, 81560, 65246, 76312, 56944, 63758, 75334, 78570, 68856, 47208, 72577, 65468, 64551, 74446, 93665, 69698, 70904, 68266, 85029, 70430, 63519, 52183, 67865, 55697, 62531, 49268, 61624, 78068, 67661, 78832, 54701, 61435, 75584, 64678]),
  (2672331, [32077, 68204, 77857, 67799, 64977, 65168, 71618, 32009, 104969, 53115, 77462, 75228, 60285, 120367, 44516, 72671, 65210, 22588, 54966, 34355, 75036, 92048, 86492, 64863, 45748, 105314, 38582, 68607, 84965, 73328, 70477, 80777, 74211, 52820, 59917, 66492, 102739, 37902, 75052, 51520]),
  (2869174, [47238, 55922, 30476, 68591, 81830, 101667, 66164, 83233, 94634, 59146, 74592, 66365, 110571, 16709, 68530, 81481, 112939, 81504, 69685, 55815, 55088, 79404, 82953, 71508, 73646, 75130, 98541, 82518, 54333, 83746, 72933, 52294, 32193, 70650, 57444, 110374, 103399, 60473, 70686, 54769]),
  (2604955, [27795, 52327, 90946, 59802, 77382, 75572, 75745, 46275, 89683, 50598, 63460, 74429, 51772, 121180, 39982, 62718, 68458, 43219, 37392, 57059, 60463, 96178, 67502, 58441, 38003, 107281, 47366, 71179, 84676, 67847, 78061, 64496, 55131, 34761, 67160, 61767, 104818, 51488, 79760, 42783]),
  (2863519, [78222, 88956, 88160, 78647, 75506, 86902, 91945, 54209, 85753, 93532, 91944, 75248, 26123, 63405, 84573, 90541, 54323, 88137, 68399, 75210, 49797, 64944, 93497, 48091, 107879, 48373, 53718, 52343, 69928, 29870, 94763, 79168, 60603, 35428, 100351, 103804, 50360, 72299, 45185, 63383]),
  (2675251, [90655, 73687, 103191, 95700, 58512, 57379, 56471, 58756, 48337, 40797, 57217, 122398, 43474, 39409, 70605, 44297, 103444, 91567, 69750, 54710, 84021, 49794, 48774, 70645, 70280, 55229, 69161, 81405, 78062, 50104, 18981, 61151, 67726, 45515, 73472, 48874, 112263, 88913, 61929, 58596]),
  (2660825, [89386, 63650, 87925, 43636, 39136, 48200, 109327, 40694, 36590, 32512, 94960, 37250, 96045, 46733, 41248, 55812, 39217, 82558, 77535, 64834, 68571, 91494, 80552, 93100, 61231, 50728, 76157, 84425, 68629, 55776, 90319, 34837, 80173, 93996, 96207, 54656, 66366, 53693, 71518, 61149]),
  (2682550, [72973, 78858, 42667, 70938, 63130, 84666, 46298, 113463, 64020, 75118, 82123, 69146, 71499, 99885, 64407, 96407, 60075, 59541, 59313, 54285, 55807, 99168, 93842, 61890, 33411, 13400, 74378, 100697, 64281, 36911, 37858, 78153, 58147, 80659, 69428, 32103, 44905, 89667, 65203, 63830]),
  (2661975, [45707, 93324, 30153, 68765, 54114, 19028, 45936, 65889, 92497, 61313, 80311, 61020, 100954, 82069, 66860, 58890, 64515, 95766, 56240, 95975, 27453, 28019, 20840, 81363, 87773, 70755, 60415, 69352, 103720, 83168, 78362, 106792, 48743, 76978, 83024, 41736, 61434, 62163, 57667, 72892]),
  (2785142, [62043, 48651, 63712, 79518, 79125, 57723, 94518, 100390, 112633, 66594, 57628, 79151, 22190, 54406, 37927, 60852, 76297, 80028, 82300, 73100, 52371, 94370, 33354, 93330, 66310, 61807, 40441, 60548, 60297, 111902, 62263, 54580, 115772, 98075, 48024, 81098, 38451, 81478, 70186, 71699]),
  (2482193, [58611, 37865, 48831, 58087, 73589, 90047, 68160, 45002, 29249, 93967, 63022, 70983, 30012, 76712, 94691, 74905, 60563, 51289, 86902, 54357, 59331, 6666, 78402, 107846, 30147, 78176, 75137, 46764, 68878, 84131, 51919, 42360, 40158, 74546, 74225, 62577, 52925, 35192, 45938, 100031])
]
private def row5 : MatrixRow := [
  (2695931, [55963, 93413, 74052, 61503, 56724, 57593, 59761, 79368, 65775, 89423, 57216, 61903, 71579, 71452, 68651, 54069, 61252, 59661, 53662, 72032, 91866, 70790, 67491, 77320, 78453, 63008, 68397, 65420, 49934, 67202, 65898, 60006, 56251, 73156, 67358, 78275, 67851, 64387, 67379, 70437]),
  (2776896, [43003, 81761, 85477, 70646, 67328, 67138, 72247, 54159, 91162, 54022, 64382, 74298, 58209, 135428, 54593, 59984, 86768, 46463, 72578, 27997, 59696, 104096, 72762, 63934, 33235, 113292, 45624, 64610, 76133, 69043, 85515, 83367, 67578, 51661, 79716, 71210, 103322, 37906, 74534, 52019]),
  (2872782, [57813, 46493, 22003, 84680, 72642, 97699, 73171, 84118, 96073, 41479, 63611, 70416, 114635, 33427, 67519, 88627, 100587, 69605, 78813, 66609, 68903, 82392, 82966, 85475, 84683, 81135, 93881, 77355, 49721, 81156, 66395, 47391, 38786, 73518, 71124, 99609, 91936, 48037, 58830, 59469]),
  (2837902, [79461, 2540, 98694, 66589, 66833, 83408, 57013, 62917, 46106, 93872, 86603, 92114, 94139, 80616, 61842, 58701, 81905, 86447, 46751, 57266, 92425, 65729, 40815, 84384, 79398, 84860, 88353, 78068, 45895, 58454, 88826, 121329, 75066, 52649, 57522, 68821, 37792, 78199, 79169, 56331]),
  (2917020, [48956, 76715, 91070, 83417, 79731, 98746, 83203, 67618, 65575, 82212, 91013, 74931, 37143, 52990, 72284, 84625, 37878, 79569, 88824, 74970, 58426, 82332, 101439, 62981, 128023, 60874, 54790, 40727, 97973, 24282, 85177, 82933, 72260, 52727, 95295, 90230, 63137, 73472, 46878, 71594]),
  (2696989, [88319, 83012, 101624, 95888, 62488, 73356, 42264, 75717, 70919, 24142, 67454, 89823, 45106, 37942, 65794, 52490, 82312, 66267, 86745, 41438, 98739, 31756, 50845, 72469, 71795, 40976, 65233, 88458, 78823, 64413, 21745, 61644, 68205, 49265, 88216, 50542, 104743, 85533, 88631, 61858]),
  (2683830, [96788, 77257, 81358, 57509, 35649, 53559, 91761, 22541, 51501, 42588, 103630, 32439, 85546, 56254, 52055, 55499, 49619, 94048, 55010, 60894, 58029, 86410, 73372, 82687, 59199, 47370, 96450, 51340, 77144, 71901, 94993, 26573, 78550, 104675, 85729, 46582, 68486, 67069, 91568, 60198]),
  (2739250, [70508, 53692, 92801, 94704, 52682, 39211, 40332, 80821, 44051, 63392, 21400, 34149, 79047, 42344, 113416, 98638, 58289, 89498, 55853, 73026, 60592, 80158, 99194, 43551, 57423, 89139, 49010, 80817, 83147, 100096, 73102, 59425, 109404, 39508, 53479, 70090, 62549, 62048, 74304, 94360]),
  (2570644, [43854, 83438, 36110, 60113, 53308, 21156, 53686, 59415, 90307, 65304, 60117, 69290, 104661, 73772, 71844, 51149, 64044, 74500, 73334, 79346, 15391, 24987, 30477, 73717, 94078, 55391, 58257, 83148, 111477, 73631, 78833, 97682, 59234, 60958, 77704, 46264, 59598, 55073, 49927, 76069]),
  (2676439, [76238, 60189, 49723, 77728, 113366, 53194, 102709, 75889, 107651, 95094, 70003, 51786, 26300, 40878, 50433, 55635, 81153, 66253, 82722, 76234, 71946, 96426, 33692, 81327, 68724, 53434, 45584, 47825, 55967, 104766, 39981, 67276, 104635, 82823, 49071, 46935, 33908, 59059, 68476, 51406])
]
private def row6 : MatrixRow := [
  (2583771, [64198, 84473, 74487, 51462, 67062, 66409, 56222, 78556, 65163, 77988, 45540, 61738, 75824, 70243, 65908, 55570, 60270, 64487, 46316, 58082, 74405, 64681, 65963, 76044, 83223, 64234, 66062, 46322, 55138, 50829, 61550, 56931, 65812, 70320, 59061, 74489, 67847, 61980, 64203, 64679]),
  (2831104, [63783, 45489, 22080, 51911, 65827, 84974, 76292, 84991, 89275, 39082, 77511, 78168, 103866, 31733, 79835, 92916, 92987, 63502, 71037, 46080, 60983, 86346, 86031, 83416, 90720, 73687, 95522, 87917, 57351, 86689, 54522, 53012, 46695, 64788, 65560, 118685, 94347, 56159, 61372, 45963]),
  (2755043, [62860, 60018, 49866, 57854, 71396, 98195, 42459, 94641, 54375, 56943, 82407, 80909, 71885, 108241, 77399, 72568, 65189, 75892, 63047, 72361, 50944, 95272, 113442, 58830, 48678, 30545, 65926, 95159, 65105, 44214, 40970, 62256, 76576, 107826, 66872, 28169, 53346, 92433, 52515, 87460]),
  (2839730, [93167, 7536, 106411, 54781, 68693, 82567, 38759, 66665, 71881, 93462, 96130, 73626, 97991, 70574, 62010, 68385, 40953, 62952, 67166, 44213, 97112, 55654, 48917, 81989, 70559, 80443, 95985, 83206, 50512, 64624, 89807, 118171, 63979, 54060, 59365, 59365, 45779, 92321, 92004, 67956]),
  (3035770, [58949, 97292, 85651, 83709, 85968, 84008, 77987, 60706, 72833, 96779, 109240, 77234, 29670, 55225, 77943, 109199, 51995, 88451, 78722, 74971, 59928, 76712, 90863, 62522, 119053, 66038, 60995, 34845, 89454, 44380, 85595, 86459, 72197, 64713, 104607, 93561, 63741, 78375, 61016, 64184]),
  (2690404, [94127, 102736, 97323, 104207, 62474, 75442, 50366, 65246, 67660, 26180, 83134, 78365, 41632, 52507, 65064, 58680, 88992, 71552, 65870, 60621, 97155, 14472, 46524, 62811, 79236, 56962, 49982, 105108, 51341, 65069, 35108, 55071, 67410, 49395, 77903, 49489, 104910, 77955, 63583, 68742]),
  (2670544, [104527, 62293, 67833, 53296, 51473, 85798, 89625, 44160, 54119, 67524, 35991, 91021, 70596, 68084, 84745, 74634, 63217, 22469, 89723, 129302, 60944, 58494, 51316, 26903, 47457, 48958, 45292, 43611, 49062, 71392, 79808, 93179, 46075, 100117, 49083, 88015, 94843, 71323, 72147, 62095]),
  (2690053, [48860, 62551, 69327, 90031, 72225, 51033, 53915, 79987, 30085, 69300, 34456, 21016, 88749, 40624, 109797, 100961, 65203, 87661, 59841, 73330, 72639, 83181, 78650, 39257, 44364, 58737, 55377, 60298, 79108, 98581, 50840, 83370, 121683, 20030, 66652, 63292, 76058, 48993, 86163, 93828]),
  (2592488, [35960, 80898, 35707, 67129, 50673, 18624, 44425, 65434, 83017, 65096, 72138, 73445, 103406, 76726, 52804, 42892, 52366, 84526, 67780, 103396, 36225, 33294, 38422, 79004, 87818, 70239, 48732, 86744, 107431, 85297, 78660, 102569, 45710, 71720, 82061, 51137, 56426, 60860, 34242, 59455])
]
private def row7 : MatrixRow := [
  (2695555, [58739, 91925, 77082, 59950, 56411, 62867, 59714, 85849, 62413, 85660, 56739, 61229, 74106, 72550, 66080, 52598, 63024, 63252, 52578, 63952, 87529, 75318, 67564, 72967, 78411, 69712, 68832, 53954, 62120, 62879, 54758, 61137, 57824, 78274, 70827, 81249, 65682, 61333, 68915, 69552]),
  (2714509, [72228, 84764, 120222, 104897, 55953, 75201, 40599, 61750, 67703, 40916, 77991, 82589, 46363, 39373, 71509, 61362, 86410, 68546, 94185, 51675, 84824, 35073, 49045, 68909, 77650, 50854, 73203, 77725, 73828, 72572, 30795, 45080, 69804, 64384, 69998, 39334, 111204, 99617, 70834, 45540]),
  (2656813, [113860, 85747, 71481, 52977, 31554, 45362, 127456, 16071, 63663, 45704, 85855, 23494, 84082, 63590, 51309, 50476, 65635, 84970, 55608, 58561, 65650, 73523, 86038, 80936, 43127, 44458, 78626, 63153, 62804, 56023, 88344, 51717, 70488, 74356, 94377, 69104, 59840, 82615, 80320, 53859]),
  (2732609, [68881, 64414, 43493, 66220, 66343, 82915, 59280, 94647, 58078, 76295, 76577, 95308, 76330, 101805, 71317, 86612, 85144, 85695, 55710, 78933, 61915, 98457, 103562, 50345, 40385, 26389, 73103, 86172, 73975, 24410, 36796, 68838, 72584, 87654, 59745, 12569, 49564, 82342, 58616, 71191]),
  (2848661, [85840, 16617, 93418, 52873, 82838, 87027, 40856, 48091, 55258, 91004, 93275, 71448, 102716, 75574, 64340, 42780, 63615, 69075, 74275, 47793, 93371, 58182, 63551, 85361, 90661, 97211, 73158, 88655, 35561, 61746, 76986, 118980, 95196, 67957, 68817, 63961, 40735, 80045, 53313, 76501]),
  (2661711, [72684, 54857, 49514, 63040, 62818, 75679, 95680, 94452, 126205, 89670, 71999, 58089, 27427, 50668, 41729, 28067, 71181, 79406, 87971, 73152, 51970, 77484, 39562, 78127, 56234, 56200, 34619, 72618, 62595, 80460, 51301, 48988, 120748, 64988, 33433, 87857, 44315, 73217, 67953, 84754]),
  (2626686, [57714, 56423, 57087, 57015, 79309, 77313, 101029, 78549, 24527, 82286, 53354, 77769, 31287, 69648, 74993, 82625, 67159, 51843, 87689, 60339, 55546, 8039, 80175, 116052, 33826, 104344, 91556, 61954, 76244, 68557, 52332, 50172, 41586, 66102, 65968, 52801, 44914, 56510, 75934, 96116]),
  (2716839, [113089, 74545, 74817, 42926, 69495, 88258, 73654, 48691, 52300, 60647, 32326, 89954, 84601, 63605, 79268, 72276, 47228, 28893, 103356, 125456, 63972, 70630, 57686, 20393, 54441, 65404, 50305, 41434, 60987, 78455, 76346, 99249, 53917, 100377, 37208, 79542, 88176, 60267, 72654, 60011])
]
private def row8 : MatrixRow := [
  (2601539, [62734, 79653, 77405, 60033, 68147, 61265, 52339, 90609, 63261, 73380, 53615, 56973, 74629, 67639, 67531, 53921, 70417, 62633, 53536, 66115, 77364, 67954, 65563, 72259, 79786, 69379, 57390, 47823, 51525, 52560, 66890, 50528, 52473, 72621, 66281, 72994, 62023, 58216, 72620, 69455]),
  (2779250, [24727, 75865, 95716, 65203, 91505, 59311, 89556, 48884, 107338, 52388, 85633, 81416, 66380, 115194, 67219, 75244, 65900, 43552, 53141, 39112, 60980, 89957, 59449, 45541, 34124, 116624, 43155, 68576, 67363, 54478, 68375, 70616, 77365, 71052, 78166, 61230, 105114, 48060, 92560, 63181]),
  (2921763, [64584, 63548, 17047, 75918, 78605, 89620, 78519, 69034, 94788, 64944, 75569, 96236, 130652, 45670, 84200, 89610, 96785, 69152, 70831, 60587, 64100, 76131, 81440, 77309, 83272, 64815, 88547, 75602, 46874, 92621, 54800, 35311, 53472, 55231, 64684, 110320, 96407, 61208, 62970, 60750]),
  (2895991, [60346, 57999, 20097, 65440, 85083, 88178, 75367, 77218, 101738, 62614, 75159, 77015, 115111, 24255, 83362, 80916, 90974, 73718, 65461, 60696, 70273, 84334, 85217, 87504, 73742, 69462, 107141, 77512, 51258, 87814, 55073, 55984, 44897, 54349, 74378, 101734, 106115, 54401, 57427, 56629]),
  (2992713, [61724, 80647, 66337, 94838, 85223, 84599, 79157, 62903, 72505, 91032, 88019, 86662, 22049, 56361, 81718, 95252, 37675, 82080, 82318, 79604, 69926, 79389, 98858, 65867, 127333, 61684, 48547, 41065, 97080, 31897, 108009, 76307, 65198, 54128, 108290, 91378, 66419, 76108, 57626, 76901]),
  (2723424, [85849, 95742, 98304, 112728, 73542, 68678, 34054, 42517, 63520, 43821, 58882, 81270, 36182, 52779, 74076, 34114, 106121, 80710, 98313, 53359, 98217, 46524, 47948, 73495, 74945, 44771, 66155, 103705, 70366, 59309, 42344, 62955, 53568, 49981, 61011, 47310, 111112, 89088, 67306, 58753]),
  (2638770, [100222, 76925, 62933, 57883, 50012, 35220, 109911, 36807, 30338, 34032, 91216, 44959, 89316, 58439, 31741, 39533, 39506, 91871, 66487, 52472, 72149, 93546, 74422, 92134, 47778, 47363, 83825, 55775, 64773, 67658, 97583, 38348, 83259, 82313, 99592, 66806, 70108, 71420, 76310, 53785])
]
private def row9 : MatrixRow := [
  (2669662, [55498, 80339, 68058, 52899, 60195, 48761, 56378, 77303, 72975, 80612, 50223, 69114, 68104, 69556, 69569, 53516, 62730, 65049, 67982, 80456, 83719, 63505, 74888, 76957, 78324, 73601, 72989, 66912, 43230, 51460, 73819, 49752, 65253, 66927, 69232, 70291, 69355, 64747, 72395, 72989]),
  (2645039, [27522, 56521, 85939, 72066, 88430, 52954, 72604, 38668, 87003, 55372, 91285, 74954, 60340, 121633, 62703, 58069, 70661, 9932, 47839, 53716, 53645, 101190, 66825, 60771, 43942, 102116, 58348, 57540, 74153, 65417, 66643, 62510, 80793, 45298, 75929, 63720, 97463, 46484, 83009, 51032]),
  (2857929, [62548, 54007, 17418, 58141, 76098, 88402, 67267, 80111, 83181, 56122, 88303, 66130, 112146, 28874, 69314, 93275, 104638, 72440, 69970, 54912, 71643, 85237, 67885, 75507, 82093, 86742, 94451, 76657, 65084, 77729, 58048, 44570, 43758, 62422, 60129, 122451, 103832, 67508, 46020, 62866]),
  (2937230, [103745, 14406, 77318, 75020, 83504, 95514, 41722, 59126, 71280, 88786, 86628, 83066, 103334, 92821, 72611, 59590, 75624, 66782, 66092, 46287, 109416, 50024, 52593, 86858, 88950, 86443, 75372, 61404, 41054, 80677, 109992, 102927, 86639, 54651, 63197, 44091, 37045, 89994, 82878, 69769]),
  (2859871, [67711, 87329, 75773, 93444, 92840, 94340, 52757, 64416, 66359, 86402, 85429, 95796, 24615, 46143, 64682, 83345, 29153, 85354, 67317, 65036, 41532, 76475, 100470, 65418, 106937, 56883, 57816, 31547, 76048, 48150, 110276, 85358, 62190, 51238, 103872, 103357, 67934, 69690, 52920, 63519]),
  (2592971, [84931, 81789, 105001, 90579, 52259, 70536, 46988, 57327, 57948, 38370, 65616, 77315, 27917, 51264, 75744, 48991, 105925, 81477, 89328, 46398, 93701, 53113, 45401, 67247, 85568, 51547, 50811, 93257, 71164, 65793, 44319, 50497, 49398, 49159, 57086, 25509, 116153, 84119, 34528, 48898])
]
private def row10 : MatrixRow := [
  (2630376, [61930, 82025, 68213, 48687, 66000, 53712, 61463, 83715, 68657, 83412, 51943, 60838, 71855, 65157, 70989, 40513, 66657, 59798, 61815, 61694, 84036, 69013, 72546, 59021, 79998, 69158, 71643, 53019, 57275, 49926, 66021, 58313, 61902, 69018, 69876, 74657, 67441, 67273, 66395, 74772]),
  (2745901, [31059, 67998, 80698, 62729, 76476, 59484, 81505, 59885, 97438, 60730, 75985, 78319, 55071, 113223, 59171, 68455, 67904, 31052, 55219, 47845, 53155, 87430, 64530, 62889, 30439, 124932, 43835, 70166, 67597, 59001, 80816, 68226, 78078, 59361, 92986, 56931, 116446, 59579, 94983, 44275]),
  (2668480, [90492, 80015, 29362, 71850, 63349, 84324, 36247, 106309, 52619, 65526, 85340, 84804, 59034, 94864, 75256, 73041, 72608, 69919, 47693, 67588, 53400, 100167, 103770, 65296, 30771, 41697, 77490, 85466, 87939, 22239, 61689, 73503, 74040, 85018, 39138, 27850, 53714, 78529, 50247, 46277]),
  (2858689, [99620, 4512, 90942, 75486, 69624, 75788, 68266, 68035, 66791, 98940, 99567, 74395, 103021, 76804, 76652, 56123, 54197, 86124, 54035, 53382, 103234, 48769, 51495, 74113, 78933, 98799, 64744, 75211, 39223, 64496, 101708, 102100, 63531, 54563, 47852, 47671, 52983, 100045, 75156, 61759]),
  (2890495, [53807, 73782, 77935, 92079, 89583, 83414, 71758, 60889, 78732, 64269, 88335, 79409, 21297, 59964, 68879, 108582, 24829, 80037, 83006, 83248, 72189, 71937, 97719, 69732, 119801, 60096, 57981, 46822, 84745, 23203, 97903, 80332, 59389, 54583, 90941, 105517, 56955, 69188, 51774, 75854])
]
private def row11 : MatrixRow := [
  (2667333, [63362, 71952, 80769, 61129, 65265, 51396, 61166, 82636, 66836, 74248, 49946, 63922, 75529, 77228, 61529, 59568, 67778, 62722, 59512, 78551, 83728, 70746, 74589, 74767, 84481, 71201, 69825, 48121, 55108, 52213, 56415, 52537, 52841, 70312, 61444, 69732, 68079, 60861, 75224, 80065]),
  (2667010, [82488, 67605, 72421, 63851, 53173, 43989, 123982, 40060, 22290, 29875, 89973, 36571, 99700, 62420, 39652, 43525, 56302, 92394, 76615, 64081, 65236, 84782, 79877, 93773, 50134, 38133, 68996, 62109, 59468, 56070, 102597, 38721, 81736, 84067, 89975, 69479, 65213, 81428, 88796, 45453]),
  (2631903, [73574, 68642, 17405, 80682, 53298, 85187, 43984, 101641, 60667, 65343, 87112, 77857, 60108, 111245, 63631, 97096, 68529, 72999, 49775, 68973, 66590, 98300, 98643, 51128, 40786, 37651, 77007, 85528, 66832, 30286, 49640, 60821, 63893, 84094, 50657, 19921, 46279, 95046, 43373, 57680]),
  (2987817, [91090, 22582, 96719, 68819, 69123, 97455, 70109, 70202, 80222, 77551, 87699, 74403, 100320, 80117, 72547, 41143, 66006, 70191, 78949, 35382, 108518, 60499, 51615, 78026, 83086, 92824, 95118, 77785, 51561, 66800, 107350, 121986, 73807, 58347, 40891, 54082, 36887, 102437, 84617, 90952])
]
private def row12 : MatrixRow := [
  (2605936, [61380, 81013, 66484, 53754, 63227, 49520, 55467, 76208, 66556, 79761, 53979, 64223, 60595, 66502, 47869, 56256, 69765, 63120, 69327, 52512, 76986, 66465, 82760, 50278, 80161, 64765, 83475, 49040, 54991, 75637, 72140, 64982, 58316, 72374, 63066, 67265, 64440, 66169, 69888, 65220]),
  (2526545, [41118, 54399, 75766, 62689, 111455, 70513, 80201, 35698, 84858, 51137, 81715, 63023, 52140, 87972, 47922, 50211, 39302, 32701, 9233, 61279, 54685, 90367, 66686, 33339, 52929, 117762, 55466, 71374, 83648, 63814, 58821, 57897, 63767, 54073, 63047, 48328, 105125, 59245, 79923, 52917]),
  (2876156, [55795, 57543, 20544, 56244, 67267, 105167, 77148, 96255, 83767, 56567, 64539, 65966, 96480, 51114, 79227, 104930, 81122, 81421, 60244, 52557, 85836, 87366, 39673, 58823, 77169, 79244, 110475, 106967, 57925, 92520, 66898, 35294, 39803, 76669, 88471, 108822, 91946, 60771, 58275, 39312])
]
private def row13 : MatrixRow := [
  (2651618, [52888, 70422, 75830, 55577, 55318, 44664, 57085, 76111, 78454, 78974, 73288, 57951, 59288, 61946, 73077, 60204, 62361, 60992, 60591, 70663, 93339, 64928, 74929, 56140, 74516, 61832, 74034, 62988, 60122, 69338, 61735, 55037, 51081, 79179, 76934, 75764, 59423, 67006, 72203, 75406]),
  (2607720, [33772, 76492, 70737, 49183, 71991, 92175, 53855, 23482, 87118, 42564, 74950, 68855, 49473, 113185, 57866, 70059, 62914, 15851, 29995, 58068, 57024, 90277, 56892, 60410, 69488, 125466, 51272, 72647, 72595, 60993, 60116, 50060, 81116, 47783, 81323, 56171, 84019, 60158, 109722, 57603])
]
private def row14 : MatrixRow := [
  (2616147, [58605, 92481, 72039, 64847, 68804, 50415, 56563, 79675, 72820, 73994, 63969, 61089, 71976, 71029, 78223, 60584, 73273, 54205, 64278, 59575, 73929, 52744, 63531, 57094, 63318, 53671, 74609, 58038, 51883, 55570, 79826, 51597, 70623, 61454, 57536, 81373, 55604, 68458, 71489, 65356])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private theorem packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 67716 (40 * (67716 * 67716))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 67716 (40 * (67716 * 67716)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private theorem packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 67716 (40 * (67716 * 67716))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 67716 (40 * (67716 * 67716)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private theorem packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 67716 (40 * (67716 * 67716))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 67716 (40 * (67716 * 67716)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x003befe : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x003befe : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x003befe : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x003befe : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x003befe : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x003befe : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 67716 40 certificate certificateShape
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

end Mask03BEFE

namespace Mask03BF6F

private def points : List Nat := [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 40000, 40000, 40000, 40000, 40000, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 20000, 20000, 20000, 20000, 20000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 2, 3, 5, 6, 15, 16, 17]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (12, 0), (13, 1), (14, 2)]
private def A7 : List (List Int) := [
  [759, -141], [65, 87], [-330, -795], [-749, -261],
  [-4373, 12658], [-17698, -10034, -12336], [-1358, 517], [-3808, 1747],
  [-2143, 5552, -257], [], [-1022, 18], [-620, -122],
  [538, -299], [-10260, -5800, -7224], [8755, 14858, 17690, -4880], [-3267, 1287],
  [-2064, 5978, -673], [6247, -881, -1555], [], [],
  [-168, -509], [-2053, -6], [9323, 14592, 17086, -5540], [10582, 9239, -11769],
  [-2550, 7334, -374], [11100, -1683, -2848], [2000, -6168], [],
  [], [], [-707, -831], [12859, 10545, -13514],
  [-6810, -6821], [3347, -652, -1248], [831, -2742], [-1813, 663],
  [], [], [], [],
  [], [], [], [-459, -615],
  [1003, 2313], [], [], [],
  [], [], [], [706, -231],
  [1261, 1629], [], [], [],
  [], [], [], [],
  [-2272, 6021], [-13895, -7931, -9799], [5249, 8753, 10247, -2396], [],
  [], [], [], [],
  [], [], [1546, 3409, 4075, -34], [5964, 5046, -6753],
  [], [], [], [],
  [], [], [], [],
  [-1285, -1304]]
private def B7 : List (List Int) := [
  [], [], [], [6652, 15939, -26895, 10015],
  [], [], [15681, 6518, -16549, 13877, 128], [5943, -25161, -8099],
  [20290, 4936], [-2333, 20340, -8868, 5767, 13942, -16897], [], [],
  [], [], [], [13210, -10258, -5000, -19744, 1965],
  [15243, 6387, -16502, 13876, 513], [6193, -26042, -8191], [4551, 11456, -19267, 7038], [-6639, 16713, -19998, 12165, 1245, -10617],
  [], [], [], [],
  [-5578, -15327, 16717], [13673, -10969, -5552, -20666, 2063], [13920, 6079, -16298, 13986, 767], [],
  [4722, 11870, -18806, 7361], [-1272, 19643, -10126, 3722, 14320, -18612], [], [],
  [], [20127, 4926], [-7293, -18981, 21592], [13793, -10350, -5803, -21466, 2302],
  [-4119, -9202], [-150, -2201], [-2164, -5484], [],
  [], [], [], [],
  [], [], [-5925, -13002], [7, -5355],
  [-3717, -10167], [-3680, 22864, -12581, 7646, 13762, -18103], [], [],
  [], [], [], [],
  [], [], [14266, 6276, -15704, 13645, -63], [3717, -16679, -5083],
  [], [], [], [],
  [], [], [], [12032, -9195, -4567, -17979, 1808],
  [13655, 5395, -15142, 12304, 683], [-2299, 14989, -16144, 4732, 7136, -15313], [], [],
  [], [], [], [],
  [-5820, -14438, 17812], [13363, -10569, -6012, -20897, 2252], [6937, 16962, -27573, 10624], [-5295, 17704, -11321, 10815, 6315, -10687],
  []]
private def w7 : List Nat := [44969, 69451, 91327, 63870, 105949, 91695, 82151, 82422, 96422, 0, 44947, 70700, 91428, 110200, 78083, 84462, 81063, 78707, 0, 0, 44985, 67022, 87137, 101773, 89702, 74820, 83270, 0, 0, 0, 44940, 97039, 109495, 97872, 75605, 79955, 0, 0, 0, 0, 45000, 56492, 86214, 91135, 91702, 0, 0, 0, 0, 0, 45000, 104079, 89952, 81591, 0, 0, 0, 0, 0, 0, 42928, 62479, 48805, 0, 0, 0, 0, 0, 0, 0, 43467, 77632, 0, 0, 0, 0, 0, 0, 0, 0, 44832]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 6 = true := by decide
private theorem fast7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.fastRow E7 (SevenPointCertificate.resZ E7 A7 B7 w7)) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7 fast7

/-! Shift 11. -/
private def E8 : List Nat := [0, 1, 2, 5, 6, 9, 15, 16, 17]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (4, 13), (5, 14), (7, 12), (12, 1), (13, 2), (14, 3)]
private def A8 : List (List Int) := [
  [], [], [-2034, -1124], [5340, 20561, 7588],
  [-14024, -4940, 16728, -1807], [-5665, -11052], [], [941, -857],
  [-3854, -243, 1086], [], [636, 846], [],
  [-16682, -5804, 19471, -2153], [-12258, 3015, 11161, -12391], [4625, 15805, 6124], [-415, 383],
  [-8579, -927, 3687], [752, 1851], [], [],
  [], [-15333, 4417, 13280, -15910], [688, 2174], [-18175, -5929, 20446, -2109],
  [-17753, -2814, 10548], [368, 801], [], [],
  [], [], [4846, -3493], [],
  [], [4604, -7168], [2264, -3243, -2471], [-378, -2044],
  [], [], [], [],
  [], [-5344, 2998], [1930, -2312, -1957], [94, -504],
  [], [], [], [],
  [], [], [], [],
  [3381, -5824], [3670, -4640, -4199], [], [],
  [], [], [], [],
  [1312, 4977, 1680], [-6924, -2391, 8090, -841], [-9516, 2206, 8546, -9210], [],
  [], [], [], [],
  [], [], [-1080, 66, 1348, -131], [521, 2096],
  [], [], [], [],
  [], [], [], [],
  [-3204, -6739]]
private def B8 : List (List Int) := [
  [], [], [], [],
  [], [], [1729, 11817, 13907, -17011, -9268], [-3810, -11761, -19520],
  [24736, 11732], [-9649, -2916, -3422, 30297, 61, 1398], [], [],
  [], [], [], [1347, 5974, -12262, 18470, 10498],
  [1885, 11034, 13125, -16072, -10525], [-3761, -12543, -20859], [5939, -11286, -21940], [-10149, -1070, -278, 22789, 5339, 6787],
  [], [], [], [],
  [9849, 13679, 14377], [1705, 7831, -14590, 21434, 11639], [881, 11551, 13763, -16085, -12927], [-3210, 8078],
  [-7176, -10999, -8848], [391, 889], [], [],
  [-12075, -5471, 376, 27160, 5221, 12614], [], [], [],
  [], [-2384, 5795], [-9560, -14330, -11629], [-8935, 1532, -3862, 28488, 1582, -3465],
  [], [5673, -11883, -22693], [], [],
  [], [-6587, -10154, -8241], [-474, -916], [],
  [], [], [], [],
  [], [], [], [],
  [], [1722, 11038, 12946, -15812, -10302], [-3705, -12496, -20075], [494, 6298, -12873, 21234, 11111],
  [], [], [], [],
  [], [], [-480, 6390, -11809, 19816, 10043], [2461, 13591, 16014, -19944, -8035],
  [9563, 12899, 13892], [-3620, -5010, -6278, 27731, -5421, 1952], [], [],
  [], [], [], [9423, 13935, 14342],
  [54, 6229, -12379, 20427, 10616], [23364, 11030], [6882, -14155, -27163], [-15825, -1059, 1963, 27480, 9503, 8210],
  []]
private def w8 : List Nat := [45000, 68340, 87529, 90779, 94790, 101566, 84434, 93225, 81719, 0, 44943, 85093, 72674, 96162, 104511, 88023, 82262, 89471, 0, 0, 45000, 85746, 98140, 80599, 73739, 76361, 82527, 0, 0, 0, 43214, 73841, 65004, 83941, 85208, 95349, 0, 0, 0, 0, 45000, 83703, 90709, 74508, 83899, 0, 0, 0, 0, 0, 45000, 81001, 95188, 83990, 0, 0, 0, 0, 0, 0, 43533, 70016, 58055, 0, 0, 0, 0, 0, 0, 0, 44847, 61352, 0, 0, 0, 0, 0, 0, 0, 0, 42214]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 6 = true := by decide
private theorem fast8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.fastRow E8 (SevenPointCertificate.resZ E8 A8 B8 w8)) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8 fast8

/-! Shift 12. -/
private def E9 : List Nat := [0, 1, 3, 5, 8, 9, 15, 16]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (3, 8), (4, 14), (6, 12), (7, 13), (12, 2), (13, 3)]
private def A9 : List (List Int) := [
  [], [-147, 90], [], [-3928, -10426, -14506],
  [-8770, 14520], [-7503, 19112], [], [4757, -2245],
  [], [], [], [6637, -14658, -5889],
  [-7600, 19329], [-4606, -11861, -16572], [3339, -1246], [],
  [], [], [-399, -30], [-9259, 14979],
  [9329, -21176, -8243], [-3395, -5444], [], [],
  [], [], [], [],
  [285, -1054], [], [942, -2638], [],
  [], [], [], [],
  [], [], [], [-55, -296],
  [], [], [], [],
  [], [-1171, 379], [-238, 483], [-27, -97],
  [], [], [], [],
  [], [], [-1952, -4688, -6400], [9937, -22320, -8838],
  [], [], [], [],
  [], [], [], [-2154, -3449]]
private def B9 : List (List Int) := [
  [], [], [29023, 11587, 8618], [],
  [], [], [9093, -2068, -25373], [],
  [-14023, 28696, 4440, 12090], [], [], [],
  [], [], [686, 14430, 17854], [6913, -1106, -20012],
  [], [22193, 8957, 6041], [], [],
  [], [], [-14771, 9002], [-5269, -11883, 24007],
  [-9996, -4797], [13269, -3030], [13089, 7418], [],
  [31922, 12802, 9135], [-11589, 23454, 9538, 5997], [], [],
  [4757, -6703], [17425, 9809], [-11910, -5989], [],
  [], [], [], [],
  [19136, -4477], [6571, -9245], [], [],
  [-12348, 25641, -3924, 15619], [], [], [],
  [], [], [], [7788, -1533, -22727],
  [-5036, -11018, 21973], [995, 17490, 21075], [], [],
  [], [], [], [743, 17471, 21949],
  [-13681, 8303], [-5570, -12375, 24889], [-12107, 24599, 6510, 8589], []]
private def w9 : List Nat := [45000, 60698, 67456, 97123, 102234, 79608, 83462, 118616, 0, 45000, 89537, 96057, 78437, 91739, 92991, 97525, 0, 0, 44991, 93176, 80943, 117941, 105039, 82734, 0, 0, 0, 45000, 56622, 79433, 90630, 80622, 0, 0, 0, 0, 45000, 66535, 88521, 107189, 0, 0, 0, 0, 0, 44923, 82433, 79816, 0, 0, 0, 0, 0, 0, 41661, 42855, 0, 0, 0, 0, 0, 0, 0, 44173]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 4 = true := by decide
private theorem fast9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.fastRow E9 (SevenPointCertificate.resZ E9 A9 B9 w9)) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9 fast9

/-! Shift 13. -/
private def E10 : List Nat := [0, 2, 3, 8, 9, 15, 17]
private def I10 : List (Nat × Nat) := [(0, 11), (2, 8), (3, 9), (6, 13), (7, 14), (12, 3), (14, 0)]
private def A10 : List (List Int) := [
  [-323, -621], [], [], [],
  [-2892, -4323], [-3602, -580], [284, -745], [],
  [], [2925, 5842], [-1977, 4715], [-24125, 9171],
  [-1124, 3514], [], [], [],
  [], [-22298, 8503], [-8683, -14472], [],
  [-2230, -351], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [-254, 601], [-9843, -16240], [], [],
  [], [], [], [],
  [-736, -1401]]
private def B10 : List (List Int) := [
  [], [], [-2732, 3669, 28461], [],
  [], [-25617, 9420], [-7874, -11694, -23951], [-3541, 1422, 27746],
  [], [], [], [],
  [29129, 866], [-25865, 9485], [], [-23515, -15491],
  [], [], [], [-7092, -11161, -22065],
  [19463, 13981], [], [-3520, -18212], [],
  [], [], [], [],
  [], [], [-1901, -9885], [-23652, -15570],
  [], [], [], [],
  [], [], [27326, 781], [18421, 13465],
  [], [], [], [],
  [], [], [-8100, -11822, -24624], [-3208, 3113, 30102],
  []]
private def w10 : List Nat := [44975, 80779, 78452, 120000, 118646, 82085, 81347, 0, 45000, 78219, 101489, 86693, 76856, 82051, 0, 0, 45000, 91524, 100691, 86913, 91031, 0, 0, 0, 45000, 79907, 82633, 120000, 0, 0, 0, 0, 45000, 93968, 79414, 0, 0, 0, 0, 0, 44978, 55662, 0, 0, 0, 0, 0, 0, 44873]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 3 = true := by decide
private theorem fast10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.fastRow E10 (SevenPointCertificate.resZ E10 A10 B10 w10)) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10 fast10

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 3, 6, 8, 16, 17]
private def I11 : List (Nat × Nat) := [(1, 8), (2, 9), (3, 10), (5, 12), (6, 14), (13, 0), (14, 1)]
private def A11 : List (List Int) := [
  [], [], [-2886, -2187], [-903, -3020],
  [7215, 27283, -15394], [], [-61, 136], [],
  [-2121, -1388], [], [-635, -7162], [],
  [96, -550], [-3604, 7088], [], [],
  [], [4644, 17793, -10030], [], [-8476, 16531],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [-297, -702], [-635, -4150], [], [],
  [], [], [], [],
  [3416, 12770, -7206]]
private def B11 : List (List Int) := [
  [], [], [], [],
  [], [-513, -22032, 11710], [-18222, 1082], [-1651, 24625, 16233],
  [], [], [], [],
  [-12374, 1497, 27224], [-464, -23544, 12274], [23797, -8394], [-1482, 22240, 14829],
  [], [], [], [],
  [-7816, 800, 18544], [-13156, 12562], [], [],
  [], [], [], [],
  [], [], [-12364, 11933], [22934, -8137],
  [], [], [], [],
  [], [], [-825, -28001, 15395], [],
  [], [], [], [],
  [], [-10359, 1523, 21702], [-17278, 1084], [-1822, 26484, 17386],
  []]
private def w11 : List Nat := [45000, 76368, 87505, 102958, 68328, 88860, 103337, 0, 44677, 84164, 117415, 120000, 75158, 81579, 0, 0, 45000, 98060, 105236, 102743, 99719, 0, 0, 0, 45000, 90391, 68912, 90969, 0, 0, 0, 0, 45000, 120000, 105014, 0, 0, 0, 0, 0, 44970, 68768, 0, 0, 0, 0, 0, 0, 33665]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 3 = true := by decide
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
  (2825390, [64466, 72948, 80594, 73077, 80724, 80030, 81391, 74749, 81301, 62232, 76518, 68731, 84557, 65138, 56215, 68918, 76442, 56220, 67248, 56719, 93921, 87554, 67913, 73661, 69466, 66724, 77830, 72620, 65328, 65083, 61125, 51893, 68708, 65705, 57304, 67679, 66175, 83492, 83300, 51691]),
  (2953504, [81451, 26968, 82049, 82192, 92628, 51533, 45283, 139966, 47095, 80491, 89793, 64286, 82455, 58666, 61189, 52396, 55814, 88312, 81943, 61030, 93738, 45993, 87429, 81814, 36241, 93405, 77804, 65989, 66452, 88078, 96136, 46930, 72289, 122134, 83857, 58864, 86106, 70575, 68242, 85888]),
  (3001734, [46940, 83357, 75291, 85067, 60853, 106829, 80757, 81227, 114654, 71850, 91440, 66899, 85526, 63463, 56899, 61169, 51482, 66964, 125836, 54104, 35760, 75895, 66503, 57249, 83776, 61551, 117764, 68755, 103298, 97130, 42184, 113548, 61291, 96276, 85617, 63795, 59906, 50650, 49047, 81132]),
  (3038590, [70192, 74275, 69362, 86587, 48790, 93955, 85089, 81187, 108495, 75180, 88757, 88567, 97453, 57440, 72431, 61107, 41192, 70945, 126316, 54499, 37819, 57973, 86044, 19703, 74194, 59365, 126465, 96536, 98987, 82175, 58195, 96744, 91137, 71849, 56169, 68390, 69019, 59307, 85089, 91611]),
  (2812617, [62585, 81341, 67417, 73808, 90040, 42337, 104452, 75073, 85547, 48295, 45271, 48293, 106840, 103317, 78135, 62390, 61880, 79127, 57947, 83462, 37071, 58456, 56179, 99023, 107240, 76539, 68297, 88983, 36196, 85397, 100765, 67187, 103853, 77770, 29764, 66524, 62110, 32908, 38826, 61972]),
  (2731828, [66794, 48345, 107464, 66043, 70147, 59906, 92119, 80241, 57603, 78355, 54358, 67105, 21381, 53761, 100425, 53315, 103651, 64953, 83615, 55767, 65906, 56206, 126792, 98223, 75997, 74741, 71245, 73914, 73472, 40990, 36565, 66897, 70957, 27111, 70439, 86850, 38356, 44893, 56537, 90389]),
  (2633277, [62236, 50946, 78836, 72125, 63380, 80751, 48207, 19236, 90628, 78275, 37442, 34837, 56385, 57050, 76849, 55427, 35733, 61118, 52790, 107103, 71102, 58746, 97545, 70267, 34303, 27716, 65344, 95724, 61292, 72857, 80110, 65590, 57331, 89783, 92561, 115785, 66918, 61067, 85826, 44056]),
  (2972565, [83607, 48704, 87834, 93003, 48111, 55106, 85563, 84625, 66158, 58717, 52675, 51771, 78917, 131723, 41542, 95398, 61090, 47638, 42872, 113857, 70147, 81474, 70176, 69412, 66967, 87816, 77762, 70461, 83874, 40079, 44665, 113714, 72137, 54065, 102247, 62131, 86633, 112972, 83608, 93314]),
  (2713799, [44662, 89248, 58610, 83881, 67469, 79197, 102236, 40040, 34023, 101529, 89279, 111078, 88483, 65157, 66456, 12792, 67395, 82778, 36964, 57203, 50851, 73413, 47455, 59712, 69319, 61003, 50777, 68666, 66528, 52434, 95704, 51793, 51569, 45663, 98969, 50530, 91263, 69873, 73776, 106021]),
  (2741473, [82253, 63828, 68070, 50975, 38102, 86314, 43480, 93936, 104481, 95719, 51951, 104662, 36354, 77480, 67065, 85796, 56724, 94162, 32926, 64746, 72097, 48099, 41188, 76347, 90415, 69591, 49340, 69785, 85926, 116103, 66996, 49700, 71058, 55046, 72427, 53657, 26949, 97558, 68421, 61746]),
  (2845212, [124073, 83381, 43677, 21185, 115737, 85251, 81598, 68837, 32513, 47757, 59502, 95322, 67947, 42934, 83928, 68056, 48244, 55035, 50192, 78983, 77192, 61902, 66258, 57974, 98213, 97498, 93205, 50906, 91985, 73897, 62599, 99379, 38346, 75581, 54320, 103156, 96504, 80402, 56042, 55701]),
  (2913514, [33314, 89859, 75315, 70710, 58665, 74464, 34847, 65382, 37328, 68149, 81366, 116497, 88469, 102969, 92974, 106766, 69130, 96224, 67516, 94776, 89801, 120262, 90580, 71321, 33396, 58799, 71892, 45433, 84738, 64225, 83833, 83284, 69559, 80728, 38308, 82155, 40577, 44090, 64032, 71781]),
  (2685297, [49520, 89691, 24979, 73895, 48256, 95158, 98651, 39605, 31499, 82987, 94223, 79947, 74775, 55291, 47269, 15159, 80089, 59579, 51028, 72484, 57360, 87187, 57757, 72846, 77110, 76004, 29299, 61672, 66472, 60148, 91591, 59722, 69190, 76765, 98406, 32858, 72190, 61013, 96887, 116735]),
  (2785194, [100727, 97377, 45000, 58245, 63835, 28619, 62060, 52264, 92138, 56676, 109884, 49354, 29673, 108765, 95301, 99606, 66493, 83673, 130813, 41287, 58445, 81902, 39938, 82502, 70265, 58229, 68856, 61094, 30268, 59175, 75423, 57061, 40410, 65124, 72785, 67002, 95970, 69232, 93855, 65868]),
  (3063728, [47080, 108098, 71135, 84799, 52457, 83353, 35097, 83523, 40958, 60119, 83787, 97867, 60065, 94765, 96713, 75429, 103991, 96687, 76158, 88176, 90976, 121251, 93765, 69870, 42957, 44941, 64827, 49884, 98875, 72715, 90663, 109506, 104723, 74327, 27976, 89523, 73010, 84350, 61751, 57581])
]
private def row1 : MatrixRow := [
  (2891680, [56208, 63724, 97215, 63680, 77592, 79721, 72426, 64205, 78753, 67159, 72894, 61152, 88155, 72474, 58435, 65036, 85293, 76186, 78741, 63300, 74480, 83059, 58887, 81456, 82297, 74794, 75652, 67715, 84210, 65349, 72178, 59791, 70743, 70609, 67262, 72960, 81741, 79558, 80122, 46468]),
  (2773767, [73984, 20283, 81882, 78587, 90768, 56234, 39235, 118773, 38722, 59571, 76491, 72559, 76999, 59742, 48998, 51465, 68998, 77724, 104269, 64659, 90870, 42276, 62852, 23108, 27711, 79285, 71988, 66264, 50483, 94022, 117503, 50544, 79979, 82151, 86785, 84104, 69130, 80890, 71853, 82026]),
  (2988455, [70911, 80138, 68931, 104314, 46588, 87712, 94122, 70185, 119869, 71168, 67757, 70028, 75611, 50020, 45483, 51768, 34530, 97872, 129300, 54665, 62468, 79472, 80207, 39593, 93643, 62552, 103374, 75228, 85912, 86789, 47257, 112449, 69465, 97479, 68625, 60814, 67438, 62738, 48531, 93449]),
  (2911280, [84207, 44105, 78014, 83401, 56558, 58705, 99762, 93006, 62557, 74292, 49212, 50288, 69486, 121504, 45432, 93558, 76718, 24735, 50266, 123697, 51976, 84730, 60319, 69829, 46284, 82209, 82269, 83228, 95855, 44126, 64516, 108991, 57206, 53561, 72165, 57243, 72927, 103027, 90725, 90591]),
  (2771362, [57607, 95240, 69891, 67350, 86598, 44698, 96718, 74646, 89895, 45517, 49148, 68422, 102007, 95967, 73387, 73277, 66661, 56427, 57064, 90382, 51476, 30182, 59155, 90675, 88076, 57914, 77216, 82884, 32058, 78712, 101495, 65049, 119728, 78872, 38909, 49646, 76675, 35826, 29694, 66218]),
  (3086119, [112092, 75592, 60133, 73851, 109070, 53492, 69758, 31086, 103084, 96089, 81140, 93157, 96609, 57694, 72323, 96576, 128956, 98223, 62330, 78386, 60554, 80960, 76194, 53623, 52772, 95425, 59424, 93858, 56343, 50056, 55507, 55827, 95603, 85882, 93284, 79489, 55971, 93482, 53757, 88467]),
  (2781815, [61715, 49536, 68938, 77054, 69455, 95220, 56796, 41021, 88096, 94200, 63437, 39420, 51768, 67854, 82896, 69135, 35431, 46317, 44027, 81463, 80422, 76434, 88891, 78573, 61487, 33625, 55476, 123293, 58371, 73748, 67652, 71826, 60514, 108207, 75529, 133160, 68697, 55288, 76992, 49851]),
  (2787049, [92461, 105294, 55027, 71937, 82412, 39802, 50292, 52299, 81463, 79891, 99642, 45900, 33188, 109764, 88639, 76891, 37479, 70862, 112537, 42030, 67671, 77527, 52732, 100436, 63502, 86335, 78166, 55810, 34141, 65461, 65715, 68432, 38492, 43692, 60562, 61739, 90741, 75204, 103117, 69764]),
  (2731595, [38049, 93772, 42065, 65440, 73204, 88702, 92016, 65749, 28551, 122116, 97055, 88392, 68616, 58766, 51640, 22117, 68668, 73505, 42887, 71068, 54625, 74363, 44647, 67391, 66134, 66339, 56367, 46944, 76751, 61109, 72021, 67671, 83379, 49538, 94795, 60592, 91149, 49345, 96634, 99423]),
  (2887439, [66629, 75850, 74773, 50169, 41165, 84089, 53467, 93447, 118301, 70104, 84253, 96797, 48793, 72820, 67638, 88278, 64765, 108068, 19037, 81281, 74524, 50024, 61743, 75104, 99872, 86000, 61881, 78153, 82293, 130349, 76254, 45021, 43301, 46031, 91395, 57119, 37383, 80643, 78808, 71817]),
  (2776061, [103455, 87565, 51541, 19457, 75269, 80792, 62691, 68285, 41099, 48271, 54852, 76332, 88947, 34075, 93573, 67019, 67096, 54471, 51829, 51718, 62696, 68211, 99633, 44609, 96230, 95493, 74475, 58604, 83536, 71546, 83806, 99102, 25808, 77230, 49454, 86032, 105117, 95049, 55219, 65874]),
  (2861228, [87578, 77894, 85315, 66570, 34531, 103043, 49818, 108851, 95497, 92480, 66414, 93152, 36039, 83484, 76243, 100841, 73672, 93007, 32489, 62833, 75919, 40412, 51343, 71476, 98285, 49370, 57558, 78181, 83020, 122089, 63948, 43074, 68924, 52439, 86872, 37733, 47297, 93099, 69986, 50452]),
  (2741990, [72974, 83370, 43843, 93264, 57051, 102034, 95887, 45491, 27570, 103095, 83318, 97973, 89545, 60866, 58930, 3810, 67669, 51664, 41955, 48016, 65626, 90660, 34416, 93227, 57547, 60308, 52935, 74361, 67958, 80032, 79455, 59775, 80398, 51827, 79134, 52071, 78977, 68542, 81655, 104761]),
  (2846575, [92958, 102108, 49175, 79856, 77901, 43809, 55784, 48364, 85341, 69091, 99965, 59963, 41349, 108812, 81591, 92464, 49413, 60475, 120669, 43606, 74677, 69121, 70116, 97048, 71570, 84385, 69169, 53035, 27157, 61671, 67832, 62351, 46822, 50713, 76965, 65525, 96604, 68275, 110207, 60638])
]
private def row2 : MatrixRow := [
  (2898326, [61794, 78970, 76919, 67741, 68471, 70421, 89630, 79628, 78332, 76523, 68747, 58534, 73821, 49105, 65906, 80883, 69677, 73334, 69218, 60605, 81595, 82813, 72600, 74264, 71484, 76253, 84663, 60365, 80575, 57854, 77494, 52796, 82849, 80967, 57996, 73180, 76607, 86654, 89713, 59345]),
  (2965931, [62674, 40916, 99202, 106027, 120846, 65894, 58882, 119117, 43577, 37835, 87435, 79061, 73857, 62046, 62939, 55632, 63044, 85011, 86005, 60401, 101412, 41688, 66208, 52929, 54296, 83251, 57959, 71726, 31119, 91146, 93376, 70637, 68314, 106132, 87389, 78238, 70798, 99017, 79520, 90375]),
  (2785223, [59666, 53184, 58280, 83602, 75140, 92288, 47699, 45026, 78652, 78452, 50211, 37516, 63796, 54499, 75120, 69085, 41359, 85395, 57060, 104335, 67873, 50589, 95907, 107499, 51529, 21056, 67020, 102213, 67334, 64826, 68585, 67920, 48709, 90850, 92206, 113541, 96441, 60462, 86372, 53926]),
  (2960354, [101387, 46402, 96146, 94362, 52060, 54067, 88792, 86421, 57474, 69510, 68761, 55014, 86478, 121523, 53851, 87047, 58929, 34340, 53787, 125931, 57652, 75928, 74866, 56652, 66428, 72640, 83739, 71015, 90395, 50501, 45077, 91226, 71713, 59341, 77633, 45581, 90431, 108501, 92164, 86589]),
  (2757639, [74226, 37669, 93783, 68943, 54050, 73544, 99006, 85433, 60690, 52824, 69644, 73611, 32877, 58502, 103331, 58852, 97637, 62118, 82135, 56119, 78852, 65231, 109454, 100895, 67276, 91822, 77768, 80502, 78191, 39664, 37565, 51865, 81097, 25706, 76091, 93234, 34944, 32596, 45929, 93963]),
  (3007567, [84848, 83158, 61190, 77238, 106094, 43330, 57536, 44807, 102962, 117679, 90771, 67812, 103419, 50154, 76312, 90971, 131688, 81620, 70556, 87823, 74541, 59884, 63454, 51185, 56061, 106633, 59061, 104713, 80720, 53483, 48391, 73248, 73687, 78162, 79225, 69850, 56029, 75597, 44914, 68761]),
  (2960574, [44900, 93020, 74882, 76961, 73359, 81494, 45667, 72178, 59292, 50686, 72878, 114073, 76953, 111472, 98349, 66225, 76692, 99461, 75371, 98161, 89784, 130920, 89086, 71559, 35319, 56150, 69649, 52946, 100137, 71521, 78805, 75177, 62477, 69758, 27859, 81518, 58116, 76692, 47335, 53692]),
  (2911575, [100071, 105680, 59670, 68878, 63704, 48304, 60200, 43426, 84801, 76001, 111496, 76194, 46350, 112146, 85036, 102848, 56755, 64151, 113628, 50704, 65572, 66826, 55735, 92242, 65406, 82591, 87655, 58887, 21579, 65731, 81731, 56902, 43507, 62390, 68163, 82678, 82225, 55348, 111938, 74426]),
  (2616315, [31559, 78679, 51256, 77476, 60573, 70179, 103612, 33176, 37092, 105270, 83149, 108518, 72549, 64794, 56479, 19914, 68102, 55934, 45838, 54660, 54875, 72944, 44516, 67487, 66358, 57415, 48197, 64798, 78074, 56661, 93077, 52054, 48730, 60015, 93475, 45877, 89686, 80527, 62532, 100208]),
  (2896205, [73670, 85668, 70848, 54504, 40685, 86777, 51143, 111886, 101295, 86936, 65658, 110165, 56152, 72371, 73878, 82466, 67856, 108219, 25542, 70420, 60413, 43154, 59413, 81019, 93232, 68940, 60892, 81472, 71584, 113441, 55973, 61532, 67519, 41519, 81679, 62951, 42751, 99040, 92304, 61238]),
  (2817404, [118580, 68790, 47348, 11039, 94307, 92353, 57501, 63077, 45017, 58977, 65782, 61433, 90472, 47468, 88852, 64698, 70551, 47040, 43064, 50535, 82078, 73102, 86803, 64586, 104794, 76172, 92654, 46326, 69878, 82841, 80464, 111950, 46048, 61138, 63954, 89587, 91227, 83780, 52978, 70160]),
  (2953575, [82038, 70541, 77852, 70917, 56629, 77850, 49039, 105980, 114598, 90266, 70442, 99838, 36067, 66168, 62711, 86050, 49150, 107412, 34301, 66810, 63743, 72030, 77912, 70074, 99642, 86085, 29837, 74814, 87238, 119743, 85796, 76641, 85935, 30279, 97878, 51027, 62671, 66640, 99216, 41715]),
  (2803052, [49457, 82851, 53126, 84541, 46303, 67162, 99572, 30540, 28144, 96211, 88103, 106765, 73866, 81701, 59256, 9437, 77963, 66673, 45621, 44536, 73501, 77733, 42639, 69156, 86507, 74437, 47798, 76885, 88070, 72960, 75779, 52836, 82284, 80948, 95008, 61831, 106443, 69193, 77634, 99582])
]
private def row3 : MatrixRow := [
  (2907764, [64705, 83890, 91733, 54530, 75449, 78237, 71024, 88686, 75587, 80965, 63196, 58500, 76135, 76525, 64765, 69490, 72325, 80544, 66414, 48795, 82786, 88245, 68980, 79158, 72995, 72593, 80238, 70849, 76455, 52285, 59885, 60706, 83024, 75170, 72473, 72274, 69251, 77652, 86415, 64835]),
  (2947059, [84764, 76600, 80236, 67694, 102072, 51421, 45953, 24808, 94200, 107253, 76409, 66967, 115950, 39526, 85596, 85904, 118425, 80361, 89492, 91869, 59868, 61471, 48459, 58769, 55228, 97113, 48417, 74187, 65975, 65562, 45869, 83249, 95024, 63872, 103677, 71690, 42473, 93754, 57580, 69322]),
  (2697341, [58457, 59158, 55297, 78209, 59906, 82778, 51148, 27451, 73117, 70698, 49402, 26432, 47140, 66647, 70932, 64955, 40490, 75363, 46026, 89435, 86012, 69976, 99779, 77929, 56047, 28039, 47180, 126415, 61011, 74044, 57619, 73117, 62815, 103535, 84170, 117822, 82214, 57872, 86213, 52491]),
  (2618458, [48995, 80468, 64211, 53643, 75082, 37908, 94077, 68412, 85177, 56594, 36607, 39809, 92900, 91511, 76475, 60435, 77138, 65128, 50533, 78803, 33146, 45701, 63457, 84156, 73990, 75685, 79053, 89923, 35462, 85632, 98512, 64167, 104689, 82840, 12856, 48498, 63138, 41829, 41824, 59994]),
  (2682767, [70207, 49266, 87518, 88120, 66759, 64322, 90089, 68492, 52881, 58199, 56185, 63058, 28769, 38091, 90444, 64298, 102908, 48856, 89472, 67163, 81779, 50083, 125116, 99487, 80801, 64911, 70319, 44020, 78796, 49743, 43957, 50255, 77137, 23608, 74266, 83194, 39033, 53490, 52033, 95642]),
  (2742720, [120449, 64277, 50213, 1941, 83558, 84870, 64795, 68513, 49035, 60028, 54631, 82993, 107008, 40691, 94256, 80103, 54450, 53622, 43225, 53916, 72200, 66621, 83933, 55907, 85960, 88364, 80626, 42212, 69902, 74186, 70374, 100431, 33182, 74056, 57044, 80143, 99643, 66259, 61412, 67691]),
  (2824760, [25258, 90793, 71559, 85436, 50580, 65143, 25823, 68650, 40875, 48229, 78994, 113983, 75952, 89819, 81623, 89290, 80629, 88607, 71326, 88375, 76617, 130460, 89255, 65461, 38725, 66565, 68452, 52127, 91010, 71689, 82954, 75296, 63117, 67923, 27507, 81268, 72161, 79957, 38562, 54710]),
  (2861410, [102929, 96524, 54031, 76638, 74190, 33426, 54009, 56995, 95857, 76928, 119791, 70063, 37333, 110308, 85381, 86760, 51905, 66899, 117792, 40375, 61464, 59964, 54718, 102126, 59455, 78919, 80632, 50109, 39770, 55359, 87208, 61292, 34440, 54070, 58557, 81641, 91886, 74177, 100271, 67218]),
  (2629429, [53069, 82547, 46877, 73956, 44629, 78005, 99503, 36076, 39735, 114748, 86185, 98581, 75795, 65665, 55498, 13116, 48708, 52339, 46867, 52874, 78562, 78019, 42644, 76646, 54634, 79191, 45727, 61050, 75937, 64711, 86671, 54004, 76906, 62286, 94867, 35103, 84254, 57140, 63363, 92941]),
  (2942809, [35528, 91480, 63638, 82208, 75145, 84573, 40168, 72616, 46260, 61060, 79863, 123756, 78497, 93386, 82661, 100668, 84652, 78197, 77384, 99642, 87452, 125240, 90282, 64377, 26468, 57677, 70821, 41270, 94072, 86765, 79392, 76077, 84963, 76592, 27887, 74951, 60662, 48381, 63628, 54470]),
  (2832033, [108774, 80138, 41121, 4463, 103419, 71503, 71150, 65612, 47416, 41521, 45393, 97688, 71965, 45692, 86355, 69735, 66117, 51928, 58939, 67631, 93617, 67502, 61218, 53683, 108536, 83893, 88388, 69704, 105892, 66402, 63274, 96578, 35986, 78825, 72776, 96988, 105767, 71795, 50589, 64060]),
  (2987854, [83614, 76687, 66352, 69680, 51180, 101503, 62645, 106127, 105279, 76138, 77335, 82528, 38805, 68910, 74784, 90852, 76025, 112721, 32638, 98955, 67345, 56674, 51979, 84181, 96951, 91616, 50945, 86542, 96750, 125791, 83604, 49205, 45259, 51222, 83476, 44676, 39235, 74430, 93904, 61311])
]
private def row4 : MatrixRow := [
  (2868235, [52991, 73284, 81978, 58244, 67263, 73355, 84608, 67420, 78148, 63597, 75852, 67203, 73631, 57002, 55591, 84200, 67244, 75905, 64479, 58442, 83682, 81469, 72706, 76237, 80991, 71001, 81788, 71128, 71989, 50727, 80614, 59508, 85976, 73580, 72455, 71455, 63359, 91469, 85443, 62221]),
  (2981486, [59464, 37768, 68306, 88749, 102827, 61674, 52225, 128369, 35298, 65711, 56802, 69477, 63345, 85020, 71450, 56110, 70623, 78309, 97004, 48468, 103398, 57670, 67772, 56652, 56680, 91647, 69148, 77889, 42438, 98300, 104817, 63737, 77936, 108936, 112476, 75292, 66775, 99281, 73920, 79723]),
  (2986225, [50675, 94742, 74487, 87173, 64093, 108012, 99204, 56183, 94422, 80950, 64207, 80950, 72921, 73536, 30775, 86256, 52627, 84116, 130795, 57812, 58081, 63468, 90230, 30741, 85305, 68342, 111540, 66764, 86073, 106771, 46013, 93899, 45559, 92296, 69754, 66149, 60096, 55075, 52225, 93908]),
  (2852139, [59564, 25903, 62260, 93478, 85905, 59870, 60745, 127564, 34999, 69717, 77801, 73593, 69625, 61010, 61583, 55658, 80289, 81855, 96132, 64632, 86420, 48920, 79344, 34451, 49524, 77268, 74780, 66945, 32856, 96980, 115365, 57304, 62568, 96562, 84019, 80021, 71132, 106638, 62773, 66086]),
  (2706572, [56883, 97417, 58758, 70115, 83735, 58282, 85836, 71056, 77501, 43892, 44184, 48570, 80964, 85062, 69770, 62291, 75451, 59585, 62324, 99676, 42018, 46331, 66752, 92416, 102237, 74045, 49165, 77162, 31472, 78077, 87532, 65734, 108641, 101642, 21773, 44063, 52151, 42908, 51216, 79885]),
  (2762722, [77603, 49430, 110757, 67686, 65652, 70755, 84993, 90410, 46817, 68373, 76414, 75041, 33031, 56593, 103074, 89769, 107269, 52804, 83111, 53278, 83049, 55904, 108262, 81480, 86145, 50245, 66793, 82205, 73001, 42994, 39276, 43776, 72051, 45198, 80199, 61104, 66079, 27463, 37500, 97138]),
  (3103205, [82461, 72427, 68541, 73457, 94684, 63022, 62949, 37689, 90317, 126371, 95538, 60501, 117806, 60304, 106630, 88880, 115173, 90783, 82597, 89880, 82121, 69061, 74576, 53781, 76993, 101018, 49107, 84458, 63631, 63862, 41889, 84507, 99895, 69271, 93713, 62746, 60716, 95454, 45076, 51320]),
  (2803480, [66967, 60488, 71666, 83733, 74525, 102029, 49378, 36885, 76448, 74859, 58136, 42510, 46691, 62354, 67734, 64772, 43323, 67838, 57345, 96910, 72035, 64619, 109541, 75136, 50540, 37475, 54666, 123468, 62876, 79982, 67385, 73521, 77138, 84954, 93883, 99907, 103338, 50652, 90601, 27172]),
  (2713650, [54648, 85712, 51715, 78765, 64756, 91468, 90733, 42359, 27929, 106736, 94309, 100848, 80909, 72462, 55701, 0, 52953, 68610, 55072, 53998, 66980, 77248, 34968, 77391, 70869, 62952, 41157, 73555, 83084, 60762, 73721, 52044, 74535, 53428, 92542, 50999, 88118, 66324, 75509, 107781]),
  (2808820, [86718, 56176, 74660, 63168, 43471, 84165, 46378, 97292, 124288, 78448, 68836, 96369, 33350, 74182, 72825, 82331, 62786, 104649, 16635, 67722, 53010, 48199, 54957, 60961, 84148, 88724, 39470, 53660, 105259, 110304, 84336, 56153, 71048, 47061, 67915, 71686, 46394, 73871, 77918, 79297]),
  (2764654, [112260, 79874, 44419, 14773, 93537, 91466, 74089, 71165, 56399, 43603, 54816, 83981, 93369, 40232, 92305, 65225, 72427, 35227, 41761, 52392, 71533, 68915, 79175, 51879, 88355, 91900, 90205, 43133, 75207, 79570, 65091, 97271, 30768, 77698, 52369, 91722, 96404, 81634, 66300, 52205])
]
private def row5 : MatrixRow := [
  (2854880, [62939, 70886, 77817, 65073, 74849, 63497, 96060, 75002, 70781, 61702, 73124, 59189, 74192, 57271, 52929, 83157, 78555, 87805, 69401, 65093, 82119, 87151, 61363, 84064, 75292, 64912, 79920, 61892, 81297, 62949, 69766, 56516, 67963, 80487, 72035, 67138, 70515, 75367, 81683, 53129]),
  (3019082, [57325, 60803, 53921, 88988, 45377, 106977, 98681, 61020, 87384, 80229, 63868, 90790, 75489, 43293, 47611, 92177, 55380, 102488, 134941, 63421, 31422, 65485, 81295, 51305, 88942, 69343, 101614, 72264, 71685, 84818, 62852, 121614, 72654, 90408, 62966, 70424, 67016, 67788, 69892, 105132]),
  (3001700, [60669, 51564, 53783, 97577, 73511, 108406, 84895, 54275, 111468, 80848, 55798, 96083, 74799, 58905, 59066, 72526, 57221, 91705, 124161, 56705, 62766, 68294, 67444, 54210, 82657, 46762, 123625, 71333, 78857, 82660, 56295, 118427, 76095, 80224, 66114, 45256, 69922, 61737, 71098, 93959]),
  (2950060, [92793, 51763, 90588, 88615, 39942, 89112, 91216, 95539, 56929, 62569, 64167, 44068, 79698, 122850, 72334, 100185, 72080, 41451, 61381, 114431, 57418, 69184, 54510, 55292, 67880, 71711, 71497, 88690, 93018, 29226, 63190, 91321, 59232, 57125, 85362, 48406, 86973, 105229, 79248, 83837]),
  (2840029, [61807, 96902, 74153, 68972, 83585, 58738, 97870, 73381, 79386, 65328, 64137, 36157, 101066, 104892, 78241, 58215, 73848, 72167, 62881, 76342, 43743, 38503, 76004, 89000, 101091, 49751, 66264, 64215, 45382, 98935, 103478, 70832, 116240, 67894, 31935, 60220, 74192, 61965, 28293, 64024]),
  (2805592, [85446, 31384, 111510, 57564, 74196, 71068, 96618, 73492, 70184, 60443, 63228, 83207, 23009, 63447, 101162, 57940, 89358, 60779, 92119, 44927, 81118, 77977, 119944, 85418, 69534, 73347, 49961, 67515, 81484, 58571, 52960, 64198, 97444, 27984, 82799, 69372, 63091, 35393, 54876, 81525]),
  (3079691, [77850, 74602, 63601, 75715, 114030, 47549, 64976, 33622, 96936, 104000, 80976, 79645, 100757, 60210, 85501, 102812, 125046, 74345, 74066, 72642, 79906, 60388, 53063, 52402, 53637, 103295, 43357, 92080, 96985, 76646, 41532, 70373, 97721, 79629, 87312, 85715, 78551, 88340, 52923, 76955]),
  (2917127, [106894, 109124, 58749, 80325, 62965, 34974, 55935, 53708, 90065, 72442, 108844, 69949, 56191, 113819, 85455, 97694, 56187, 61554, 119818, 35243, 73755, 72412, 63876, 97073, 61027, 85633, 72607, 58032, 29591, 68520, 72453, 51643, 36038, 54203, 64098, 82754, 95638, 64732, 112551, 70556]),
  (2615700, [43797, 87976, 45302, 85234, 52464, 81257, 92105, 42503, 45561, 86407, 82712, 103653, 63797, 42909, 60745, 11727, 58230, 39528, 47150, 63604, 55728, 93995, 31144, 76598, 43109, 80872, 56604, 54205, 65361, 68988, 79140, 49548, 79637, 61067, 100048, 47799, 97638, 78953, 59246, 99359]),
  (2841854, [77135, 68305, 74147, 63670, 31077, 74552, 28407, 100567, 114231, 76903, 85257, 100910, 36682, 61971, 67718, 83064, 74333, 92163, 18108, 81614, 59425, 61481, 58013, 76191, 116527, 85160, 71611, 74965, 77904, 118392, 74129, 55136, 61004, 54839, 81312, 50695, 39771, 82662, 73654, 58169])
]
private def row6 : MatrixRow := [
  (2915814, [61061, 66874, 83722, 55248, 79586, 84070, 77505, 75940, 72766, 88940, 63094, 59015, 71919, 64449, 60568, 77035, 77781, 74162, 81470, 70482, 83257, 98033, 66897, 92097, 87110, 67751, 71709, 68903, 66030, 65162, 73480, 61253, 68388, 70314, 66622, 64446, 73772, 88320, 76947, 59636]),
  (2935653, [62281, 25681, 72315, 68417, 96936, 48298, 50556, 131439, 19220, 76453, 81039, 78189, 74152, 90399, 53690, 56061, 72941, 82765, 98742, 66363, 88101, 46139, 77991, 55065, 60564, 85809, 75611, 72294, 55422, 92914, 99933, 62268, 75450, 113693, 115589, 76861, 66927, 67805, 77918, 63362]),
  (3068507, [88885, 84327, 66945, 75090, 111987, 59155, 58021, 28579, 94614, 97921, 98493, 85615, 99161, 53443, 74697, 93087, 128183, 71007, 82511, 97760, 81092, 60387, 62433, 47913, 61442, 100536, 50804, 95112, 69383, 69812, 48971, 80638, 104381, 67291, 98313, 73556, 70661, 84788, 46220, 45293]),
  (2941039, [66347, 56532, 75208, 86757, 51678, 77138, 62547, 31536, 85366, 82937, 59976, 40925, 63979, 63036, 90904, 60283, 39012, 70140, 53608, 94320, 95842, 63774, 84329, 90644, 72651, 37806, 44568, 110821, 84370, 89413, 62444, 67502, 70845, 110956, 83343, 142780, 107804, 58584, 83918, 66416]),
  (3030761, [91222, 66779, 75419, 83391, 52910, 63963, 106599, 95342, 68054, 56493, 71700, 34037, 80917, 111808, 74477, 90732, 70923, 27467, 54964, 114793, 74624, 85973, 68883, 54567, 53462, 76010, 57231, 94340, 105463, 51074, 66723, 107907, 67595, 65708, 78656, 39297, 78305, 106078, 107575, 99300]),
  (2629120, [50690, 86213, 63666, 54582, 79491, 46422, 79360, 73947, 73148, 46019, 48713, 42185, 74557, 91885, 89815, 81103, 76860, 73635, 64014, 85043, 34305, 42792, 47246, 70445, 99903, 45967, 69367, 80962, 38567, 76478, 96425, 52048, 105354, 83513, 34276, 37863, 81804, 45939, 26753, 77765]),
  (2733331, [121540, 67841, 48721, 32436, 106354, 75341, 51497, 54624, 37852, 28520, 61564, 74096, 86396, 39197, 78221, 59948, 49006, 67011, 40821, 54146, 80399, 74873, 74548, 59320, 112342, 86733, 96742, 54047, 91036, 76001, 69730, 112630, 42811, 57649, 59246, 71076, 95572, 69480, 64302, 49662]),
  (2954394, [29812, 117201, 73674, 86485, 63825, 81350, 26209, 79437, 38766, 49187, 80936, 107163, 72912, 104981, 101329, 88237, 80114, 96966, 63841, 84458, 89349, 123856, 85469, 68100, 34308, 53567, 74536, 43688, 85720, 69478, 72949, 93942, 78068, 84091, 24395, 85270, 44807, 83672, 60505, 71741]),
  (2841348, [102590, 102646, 55089, 88060, 64110, 37109, 60850, 71596, 99213, 69686, 115465, 66788, 44196, 104597, 95692, 87094, 47050, 56426, 118936, 27956, 50964, 80569, 55062, 100515, 60900, 72598, 65420, 50497, 32919, 56410, 77954, 60070, 36998, 59757, 76335, 79596, 91491, 56423, 107727, 53994])
]
private def row7 : MatrixRow := [
  (2923901, [65046, 75509, 89010, 65841, 61247, 80306, 91533, 74971, 63849, 72055, 69385, 61651, 83732, 57976, 56340, 89313, 84031, 83101, 71076, 57163, 78011, 77995, 59977, 85727, 78365, 72986, 80900, 72724, 73906, 61058, 77207, 60760, 73294, 79281, 63589, 78318, 75934, 74871, 87427, 58436]),
  (2793898, [64690, 44092, 94038, 67589, 69841, 55488, 97787, 71601, 61988, 52613, 64603, 77416, 24914, 63242, 94661, 59571, 101445, 47262, 87797, 47967, 84943, 61598, 119160, 83516, 79778, 88800, 68969, 76701, 95785, 55952, 46220, 43891, 79067, 38525, 64672, 94485, 61526, 46028, 50521, 105156]),
  (3063961, [73684, 92397, 58048, 74624, 100136, 67263, 52990, 48717, 101013, 87495, 91718, 60928, 104480, 48051, 85131, 87332, 125911, 90184, 89780, 98845, 67396, 66947, 69436, 55318, 71219, 117146, 23937, 96727, 74514, 51909, 44751, 72725, 83896, 83079, 92955, 66204, 58309, 85735, 67007, 76024]),
  (2712176, [71225, 68405, 67695, 70418, 57989, 98070, 44943, 36264, 73140, 87225, 51016, 33661, 45495, 61395, 68025, 73586, 41961, 63997, 57591, 90660, 75675, 57535, 98111, 69398, 59110, 16875, 57304, 123604, 58114, 78059, 56893, 59076, 66633, 100038, 87130, 102775, 95749, 66289, 73985, 47062]),
  (3041856, [110918, 54046, 93943, 93576, 44672, 75014, 88886, 87402, 62871, 58346, 69971, 57023, 72386, 118025, 58907, 79920, 80740, 42540, 49434, 124499, 67841, 73940, 65732, 65073, 63170, 62466, 71258, 67639, 89339, 50545, 62789, 106046, 86567, 72688, 71226, 57912, 88893, 119021, 81317, 95275]),
  (2968448, [86711, 81613, 60271, 64326, 40930, 77197, 61312, 114849, 118041, 76309, 81294, 95815, 41800, 66144, 74826, 79656, 71449, 103269, 28136, 91017, 70594, 60799, 56255, 78029, 101191, 73432, 69632, 71806, 92127, 130741, 73271, 39862, 64239, 39305, 93129, 64970, 50704, 75234, 86142, 62021]),
  (2798530, [121182, 64866, 39193, 5830, 91714, 90867, 66998, 68497, 51121, 52369, 65371, 84184, 110975, 40244, 87265, 72380, 54518, 53970, 45377, 62395, 83529, 71078, 98879, 54289, 83033, 93861, 90051, 48067, 66550, 74560, 72482, 99595, 40222, 60988, 52837, 76029, 89270, 75613, 69166, 69115]),
  (2853775, [40206, 100975, 86456, 76509, 65694, 70472, 30040, 73377, 38926, 58863, 55821, 102978, 78707, 91478, 107727, 108164, 64624, 96791, 72714, 80715, 84203, 129709, 76832, 55820, 30327, 52854, 55775, 41930, 97654, 71079, 80548, 91290, 69871, 77030, 38044, 74058, 56169, 44575, 57759, 67011])
]
private def row8 : MatrixRow := [
  (2929818, [69431, 71646, 84998, 57543, 73515, 73304, 86849, 66137, 67438, 67790, 67151, 70726, 75190, 62233, 58841, 85882, 79286, 78280, 74966, 63684, 79348, 90627, 57258, 83336, 83566, 62422, 83116, 65397, 71566, 60463, 77351, 54827, 84402, 82197, 74447, 79498, 67216, 81246, 93625, 63020]),
  (2915786, [77023, 37278, 64227, 95927, 91211, 57294, 55824, 124650, 45411, 73249, 65924, 58802, 68610, 74047, 60386, 65088, 83079, 65719, 85242, 50502, 104529, 50913, 68146, 53139, 37940, 82293, 70392, 57693, 50557, 88019, 125374, 70547, 67315, 115994, 106326, 80662, 57634, 75224, 67821, 85775]),
  (2968303, [50772, 69068, 54202, 87603, 61463, 107596, 96113, 66462, 104969, 72683, 58765, 89989, 60883, 63009, 46493, 78344, 71971, 83017, 122103, 40919, 48658, 72367, 62331, 53801, 74962, 60669, 108929, 81871, 79435, 94509, 53145, 133377, 67366, 86420, 71602, 60591, 67656, 54144, 64512, 85534]),
  (3024947, [59520, 77400, 70069, 91549, 51589, 92696, 90326, 60640, 103693, 73160, 56057, 86225, 66455, 57498, 50051, 73314, 59034, 89279, 120585, 63292, 75883, 77366, 62439, 57676, 90982, 65580, 123208, 77475, 71595, 95163, 51564, 129243, 60144, 90475, 81080, 55935, 71844, 45905, 52761, 96197]),
  (2764799, [50603, 104931, 80007, 87728, 98732, 49978, 93389, 88262, 85320, 41557, 42015, 53912, 97811, 89487, 74534, 66107, 49365, 58595, 62383, 79544, 40673, 38631, 68606, 83589, 110929, 59401, 38462, 60191, 40544, 81560, 81373, 71118, 116183, 92082, 36500, 66768, 67227, 48911, 44519, 63272]),
  (2738694, [74208, 50536, 92656, 88140, 61137, 57896, 85187, 90253, 53520, 63480, 61579, 77368, 33591, 42749, 99801, 64685, 110761, 45578, 91331, 66925, 84068, 65295, 133421, 97043, 91936, 61633, 65579, 56898, 72538, 49811, 21591, 49047, 73539, 32459, 73795, 72626, 40634, 35691, 62627, 87082]),
  (2979972, [59549, 65922, 80820, 73159, 113575, 64484, 32472, 47474, 98019, 109816, 102726, 54380, 118762, 48885, 75639, 88480, 116484, 66605, 88498, 80440, 62625, 62206, 47766, 65979, 68214, 111008, 53947, 76958, 97038, 63398, 42104, 75162, 94118, 64767, 90826, 65524, 71743, 77828, 46676, 55896])
]
private def row9 : MatrixRow := [
  (2812804, [62269, 66547, 80845, 61479, 67844, 69414, 86425, 65766, 79827, 54069, 67683, 57245, 79870, 62100, 56787, 78014, 88771, 76428, 66873, 48895, 81797, 84187, 57367, 73622, 71402, 63202, 78565, 63441, 78374, 66290, 69047, 62277, 73771, 74148, 71481, 68541, 76002, 78039, 89350, 54750]),
  (2815008, [73831, 41649, 60076, 113102, 79939, 50073, 48146, 117089, 23438, 63594, 45448, 59263, 62973, 60358, 77993, 43879, 88498, 75146, 95807, 64931, 93325, 48434, 56514, 42871, 57811, 95537, 90734, 72503, 43558, 94397, 99217, 59514, 71093, 104099, 92723, 69957, 55848, 80211, 81190, 60239]),
  (3014129, [73267, 67499, 66236, 105822, 67878, 94887, 75585, 70183, 110483, 83780, 56708, 92966, 67722, 48325, 44914, 65685, 55033, 82596, 128687, 54766, 51801, 91671, 65551, 63670, 95860, 51509, 111364, 76419, 88339, 83577, 50310, 122163, 62712, 95691, 68268, 51959, 65802, 54954, 53925, 95562]),
  (2911303, [93321, 39055, 97200, 86781, 53016, 47145, 94226, 90335, 59074, 73650, 68223, 51439, 77937, 124091, 44914, 90164, 63725, 26643, 46070, 127938, 46958, 80799, 80265, 65032, 59021, 83536, 80420, 68843, 87915, 47446, 41051, 101509, 60432, 68138, 75448, 42373, 77329, 113246, 90950, 85645]),
  (2898776, [49976, 79857, 59452, 77448, 121393, 71841, 98204, 82994, 86279, 46710, 58937, 51916, 101958, 112857, 82090, 69091, 64438, 55806, 62608, 91961, 35552, 57496, 72947, 98214, 123482, 54391, 66087, 62333, 48006, 86167, 101646, 54863, 105265, 88365, 47801, 54761, 78499, 39771, 41641, 55673]),
  (2802500, [72588, 42115, 90247, 55750, 57428, 73948, 95440, 85664, 59130, 42986, 66839, 79905, 49420, 53917, 102459, 57377, 91945, 63002, 103894, 59821, 71736, 58175, 123633, 95468, 72051, 80822, 74138, 82521, 94589, 50070, 55283, 41801, 90884, 6274, 83147, 94154, 36587, 38428, 55464, 93400])
]
private def row10 : MatrixRow := [
  (2926761, [71366, 76095, 84942, 65902, 72530, 61681, 79314, 68987, 67527, 69175, 73826, 61254, 73546, 47252, 54216, 81454, 87216, 78805, 67586, 70430, 70131, 90007, 65547, 90568, 82922, 59314, 86226, 62878, 74392, 69939, 80880, 67183, 85051, 76034, 73609, 72588, 74062, 76972, 91644, 63710]),
  (2921002, [66915, 36954, 58086, 88874, 85732, 55191, 41994, 127556, 47916, 70844, 56442, 74775, 83475, 72057, 64649, 47947, 83930, 50077, 104907, 71027, 107684, 59059, 65103, 48955, 67619, 77423, 80584, 60128, 41138, 100006, 112943, 61005, 74256, 87318, 113787, 89859, 58053, 78005, 79681, 69048]),
  (2729980, [56966, 46889, 69092, 89558, 75114, 112868, 41247, 45091, 88315, 77032, 78514, 18951, 63568, 70387, 77012, 56807, 41258, 64937, 44989, 86130, 46526, 76862, 99473, 75985, 55046, 37349, 67341, 94315, 67276, 67963, 59393, 52933, 60450, 99754, 91056, 125251, 81006, 52676, 75624, 38976]),
  (3019268, [89204, 53343, 88436, 79782, 30447, 68038, 90638, 95550, 57730, 58979, 87110, 59604, 103076, 115250, 69772, 99668, 51120, 27383, 74318, 119352, 47671, 74693, 72504, 42415, 68292, 79623, 86195, 97020, 106254, 45461, 56912, 73200, 89064, 51845, 80826, 57166, 82037, 98157, 107225, 83908]),
  (2740972, [60921, 98132, 72150, 71872, 78024, 52728, 87651, 85094, 92869, 43022, 45836, 38046, 107220, 93706, 54997, 62415, 57641, 70375, 68559, 85555, 44881, 47339, 71778, 83603, 100511, 79475, 45844, 71867, 41246, 77147, 94592, 47320, 106645, 84768, 25898, 62140, 78521, 42584, 24095, 83905])
]
private def row11 : MatrixRow := [
  (2934052, [65304, 79861, 93462, 64988, 70883, 76216, 87188, 72854, 69380, 75678, 63654, 57383, 74975, 54852, 59416, 84963, 72249, 76947, 79282, 67613, 84302, 86630, 59843, 80825, 83591, 73039, 77044, 66326, 82233, 62179, 83617, 54600, 78776, 72942, 67271, 74545, 73362, 79908, 88061, 57810]),
  (3007375, [80512, 68460, 69259, 81910, 109557, 64123, 54335, 31333, 95614, 104646, 91358, 63358, 119885, 51572, 96441, 97147, 110490, 85853, 85985, 77454, 58023, 58633, 54584, 49889, 50860, 109062, 51259, 83073, 77621, 63982, 50919, 77621, 101272, 59861, 97650, 68285, 53288, 89154, 55162, 57885]),
  (2755495, [63122, 66834, 60587, 80332, 52376, 92812, 46992, 35209, 85429, 77576, 72757, 18584, 51868, 59912, 71208, 60263, 28770, 64766, 49252, 94549, 72726, 65144, 102612, 70075, 51572, 40724, 68878, 118299, 66775, 76383, 55329, 56847, 80345, 103151, 78951, 130908, 88207, 63895, 78293, 53183]),
  (2883155, [88627, 45131, 86534, 93344, 57477, 54299, 100393, 91813, 58628, 48010, 72824, 55553, 85850, 123184, 42787, 95483, 57208, 38801, 52756, 116800, 49160, 84289, 70634, 43925, 72124, 68869, 62187, 75359, 84677, 39636, 36939, 92654, 66035, 56113, 81494, 59016, 82250, 113024, 91132, 88136])
]
private def row12 : MatrixRow := [
  (2981066, [77376, 84562, 106155, 61508, 69528, 80292, 71736, 73860, 69206, 69878, 73187, 65711, 70102, 54370, 64744, 74559, 71031, 85215, 72566, 75844, 75018, 84929, 67737, 81049, 74009, 81079, 84419, 81831, 69257, 54229, 87966, 59377, 81402, 79952, 63860, 73914, 72174, 79523, 77416, 80495]),
  (2772434, [70677, 47401, 56437, 70043, 76280, 29721, 63535, 138022, 54201, 104730, 70190, 59926, 70062, 67631, 46248, 45743, 83652, 57208, 96621, 62076, 98937, 51637, 62727, 34299, 48451, 69881, 75646, 93050, 67583, 71446, 127122, 72791, 53005, 94757, 69602, 77013, 53202, 61747, 62915, 56219]),
  (2950946, [39632, 49757, 61930, 96931, 57623, 103782, 89327, 62319, 117206, 74084, 44549, 91072, 76868, 59383, 56355, 76162, 65242, 102757, 100835, 49145, 95213, 46114, 56688, 76714, 70684, 60004, 113278, 79364, 59452, 64164, 63071, 130905, 56821, 64267, 58630, 60261, 89979, 75700, 57267, 97411])
]
private def row13 : MatrixRow := [
  (2917448, [72710, 78547, 95410, 76705, 67567, 70423, 79206, 71842, 71674, 64471, 79131, 62064, 77307, 59833, 62257, 74481, 70352, 93092, 62236, 63280, 84307, 56051, 67627, 95585, 65783, 78334, 86247, 68177, 81055, 51068, 81088, 74988, 73988, 74626, 70588, 64817, 83375, 72300, 70118, 64738]),
  (2809152, [74927, 39850, 84095, 60706, 85935, 35043, 56567, 96941, 62516, 78118, 41909, 66020, 78974, 84494, 66012, 15253, 80807, 72751, 100734, 69683, 93191, 38493, 74032, 50132, 27949, 69984, 81911, 56293, 60229, 100652, 109106, 69882, 65229, 109160, 100780, 72511, 37840, 93406, 88563, 58474])
]
private def row14 : MatrixRow := [
  (2949879, [85532, 81011, 84576, 71412, 87608, 63503, 87628, 64799, 77065, 73146, 80766, 73352, 66793, 51609, 62831, 79470, 62313, 81758, 59251, 74170, 84419, 83303, 70369, 74689, 67458, 65388, 94817, 72862, 72691, 57605, 79133, 57299, 87098, 81629, 68254, 69750, 64411, 76647, 79393, 74071])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private theorem packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 71689 (40 * (71689 * 71689))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 71689 (40 * (71689 * 71689)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private theorem packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 71689 (40 * (71689 * 71689))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 71689 (40 * (71689 * 71689)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private theorem packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 71689 (40 * (71689 * 71689))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 71689 (40 * (71689 * 71689)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x003bf6f : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x003bf6f : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x003bf6f : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x003bf6f : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x003bf6f : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x003bf6f : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 71689 40 certificate certificateShape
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

end Mask03BF6F

namespace Mask03BF77

private def points : List Nat := [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 40000, 40000, 40000, 40000, 40000, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 20000, 20000, 20000, 20000, 20000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 2, 5, 6, 15, 16, 17]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (4, 12), (5, 13), (12, 0), (13, 1), (14, 2)]
private def A7 : List (List Int) := [
  [], [], [-2635, -1763], [1382, 7004],
  [-10253, -23121, -7438], [], [4819, -1991], [22414, 16759, 21484],
  [], [-669, 262], [], [-7904, -18883, -5924],
  [14130, -17489, 3841, 2734], [9315, -3264], [7543, 5841, 6847], [2323, -3520],
  [], [], [], [14229, -16731, 4649, 2888],
  [2875, -1504], [13925, 10695, 12968], [1857, -2997], [],
  [], [], [], [],
  [], [], [-3573, 4393], [-2432, -2178],
  [], [], [], [],
  [], [-1573, 1110], [598, 1062], [],
  [], [], [], [],
  [], [680, 3312], [-8133, -17435, -5821], [19362, -22729, 5994, 3805],
  [], [], [], [],
  [], [], [3330, -3898, 1153, 622], [3402, -1279],
  [], [], [], [],
  [], [], [], []]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [9653, -7574, 14326, 6393, -19908], [-971, -11969, -17864], [],
  [25688, -8205, 11767, -4765, 7654], [], [], [],
  [], [4040, 1430, -19371, 10008], [9183, -6436, 13558, 5794, -17398], [-640, -9489, -14818],
  [14276, -5654], [26440, -9667, -4058, -4513, 8682], [], [],
  [], [9850, 11176], [6372, 3935, -26915, 15158], [8442, -6187, 13198, 5558, -18047],
  [6307, -1372], [3749, -10770], [], [],
  [], [], [], [],
  [], [5004, -1163], [3761, -9420], [29499, -10267, 5445, -4934, 9868],
  [], [], [], [],
  [], [], [], [9144, -7263, 13946, 6176, -19757],
  [-411, -8115, -12256], [], [], [],
  [], [], [], [4390, 3457, -17701, 10705],
  [8919, -8073, 12983, 6284, -19103], [21506, -6158, 14173, -4212, 5719], [], [],
  [], [], [], [9244, 10491],
  [5510, 3193, -24422, 13660], [7292, -2428], [26967, -10594, -5765, -4652, 9546], []]
private def w7 : List Nat := [45000, 72652, 107708, 115368, 85246, 80351, 95474, 57757, 0, 44973, 74763, 90789, 92291, 90440, 80811, 103608, 0, 0, 45000, 94380, 114328, 85077, 68864, 87984, 0, 0, 0, 45000, 63651, 82033, 95439, 109690, 0, 0, 0, 0, 45000, 109002, 84040, 78820, 0, 0, 0, 0, 0, 44427, 62210, 69949, 0, 0, 0, 0, 0, 0, 43597, 70065, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 5 = true := by decide
private theorem fast7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.fastRow E7 (SevenPointCertificate.resZ E7 A7 B7 w7)) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7 fast7

/-! Shift 11. -/
private def E8 : List Nat := [0, 1, 2, 4, 5, 6, 9, 15, 16]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (3, 8), (4, 13), (5, 14), (7, 12), (12, 1), (13, 2)]
private def A8 : List (List Int) := [
  [-31, 25], [-193, 51], [-1105, -582], [-1292, -2566],
  [6972, -10496, 2309, -19155], [-6900, -16927, 6859, -181], [-9526, 10006], [3047, -6925],
  [5464, 1709], [], [330, -964], [338, -391],
  [-2507, 599], [-8863, -21971, 7900, 198], [7291, 9785, -6960], [6791, -10305, 2183, -19008],
  [4598, 712], [5706, 4009], [], [],
  [-602, -1195], [635, -1146], [8850, 14302, -10731], [-6946, 264],
  [-9016, -22710, 8195, 50], [-550, -252], [], [],
  [], [], [1008, -1136], [-10989, 12495],
  [7405, -11085, 2001, -20091], [-6495, 429], [], [5196, -12741],
  [], [], [], [],
  [549, 690], [], [], [-5186, -4129],
  [148, 124], [], [], [],
  [], [], [], [-246, 263],
  [3729, -547], [], [], [],
  [], [], [], [],
  [], [], [-3890, -3132], [],
  [], [], [], [],
  [], [], [3364, -4647, 510, -8613], [-8009, -20249, 7420, -236],
  [], [], [], [],
  [], [], [], [],
  [3416, 6182, -4644]]
private def B8 : List (List Int) := [
  [], [], [], [9467, 24506, -12829, -6396, -12430, -5092],
  [], [], [], [1271, -6798, 17102, -21384],
  [-6942, -12648, 9425], [14488, 11538, -11995, 3339, -16733, -7752], [], [],
  [-14606, -8845, -11883, 8068], [], [], [],
  [4605, -9031, 3407, 19128], [-238, -6340, 16252, -16238], [-13840, -8364, -13235, 7673], [8061, 25902, -13390, -6732, -12070, -5685],
  [], [], [], [],
  [], [-4301, 17041], [5360, -10398, 5688, 22258], [],
  [], [-23185, -14515, -19609, 12293], [], [],
  [], [], [-10750, -19960, 14847], [],
  [-2948, 10115, -19206], [-5921, 11811, 201], [-372, -5161], [-2950, -2629],
  [], [], [4873, 17759, -13046, 3694, -18455, -10764], [],
  [], [-2153, -1693], [-2219, 7225, -13378], [-8933, 18586, -68],
  [-10263, 14874], [15333, 22173, -11973, -8586, -9942, -2183], [], [-20625, -12808, -18685, 11069],
  [], [], [-8205, 16093, 546], [-182, -4517],
  [-12194, 17684], [-2904, 9759, -18418], [], [],
  [], [], [], [],
  [], [], [], [-1387, -6492, 15947, -11527],
  [-8554, -14855, 10847], [5170, -10667, 4282, 22465], [], [],
  [], [], [], [],
  [5858, -9335, 3965, 21588], [523, -8523, 19668, -19013], [-5138, 18899], [15459, 19196, -13456, -2443, -15466, -6214],
  []]
private def w8 : List Nat := [44999, 78090, 95144, 65781, 69452, 100562, 94126, 77257, 103510, 0, 44947, 63060, 94774, 80080, 98326, 93058, 94903, 89164, 0, 0, 44909, 55720, 98759, 96320, 63715, 104535, 86769, 0, 0, 0, 44884, 105374, 74402, 95735, 83280, 110532, 0, 0, 0, 0, 44960, 67628, 71028, 96239, 89835, 0, 0, 0, 0, 0, 45000, 66938, 98713, 78938, 0, 0, 0, 0, 0, 0, 45000, 86823, 99573, 0, 0, 0, 0, 0, 0, 0, 39630, 39918, 0, 0, 0, 0, 0, 0, 0, 0, 41426]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 6 = true := by decide
private theorem fast8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.fastRow E8 (SevenPointCertificate.resZ E8 A8 B8 w8)) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8 fast8

/-! Shift 12. -/
private def E9 : List Nat := [0, 1, 4, 5, 8, 9, 15, 17]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (3, 9), (4, 14), (6, 12), (7, 13), (12, 2), (14, 3)]
private def A9 : List (List Int) := [
  [60, -405], [], [], [-3064, -22980, -677],
  [8540, -15551], [-9411, 27405, -1988, 3725], [], [],
  [], [], [457, -414], [],
  [-8479, 23893, -1991, 3337], [-2265, -22552, 29], [-9844, 7723], [],
  [], [], [], [-7523, 22061, -1541, 2978],
  [-11285, -1438], [9131, -16359], [], [-3776, 2908],
  [], [], [], [],
  [-7, 2344], [], [-4599, 12323], [],
  [], [], [], [],
  [], [], [], [-2320, 7032],
  [], [], [], [],
  [], [36, 33], [], [],
  [], [], [], [],
  [], [], [-1100, -8246, -220], [-13219, -1735],
  [], [], [], [],
  [], [], [], [-3463, 9835, -747, 1336]]
private def B9 : List (List Int) := [
  [], [], [20580, -3634, 23448, 5968], [],
  [], [], [20031, 15212], [19399, -12229],
  [10323, 1110, 23280, 7628], [], [15802, 11873, 16243], [],
  [], [], [-22876, -9613], [5833, -5159, -20152],
  [], [], [], [],
  [], [], [8655, -7626, -29849], [-19559, 13169, 3331],
  [592, 6149], [-17921, -6987, 6002], [], [],
  [16023, 11794, 16474], [17311, -6208, 21155, 2665], [], [],
  [2976, 4510], [], [-14490, -6076, 5529], [],
  [], [], [], [],
  [-16975, -6960, 6226], [2770, 4270], [302, 3174], [],
  [14390, 2495, 25508, 10015], [], [], [],
  [], [], [], [19250, 14554],
  [-23624, 14324, 3913], [-22602, -9832], [], [],
  [], [], [], [-18812, 13147, 3236],
  [7035, -5518, -22837], [17949, -11713], [20481, 15054, 21341], []]
private def w9 : List Nat := [44991, 84602, 68891, 91195, 102800, 58359, 88367, 93706, 0, 45000, 87255, 99699, 87104, 93018, 81386, 96662, 0, 0, 45000, 92272, 99655, 101941, 68798, 90510, 0, 0, 0, 45000, 86363, 80357, 82230, 93139, 0, 0, 0, 0, 45000, 71787, 81070, 87184, 0, 0, 0, 0, 0, 44999, 89624, 97031, 0, 0, 0, 0, 0, 0, 41536, 56034, 0, 0, 0, 0, 0, 0, 0, 39445]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 4 = true := by decide
private theorem fast9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.fastRow E9 (SevenPointCertificate.resZ E9 A9 B9 w9)) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9 fast9

/-! Shift 13. -/
private def E10 : List Nat := [0, 2, 4, 8, 9, 16, 17]
private def I10 : List (Nat × Nat) := [(0, 11), (2, 8), (3, 10), (6, 13), (7, 14), (13, 3), (14, 0)]
private def A10 : List (List Int) := [
  [], [], [3041, -3977], [-7910, -17982, 16917],
  [814, 654], [4269, 917], [], [],
  [2121, -2788], [], [], [],
  [], [], [], [],
  [], [-6713, 4831], [-7244, -14916, 14086], [],
  [9998, 1853], [], [], [],
  [], [], [], [-7255, -3330],
  [], [], [], [],
  [], [-11557, -5183], [], [],
  [], [], [], [],
  [-1961, 1875], [-8102, -17215, 16328], [], [],
  [], [], [], [],
  [115, 673]]
private def B10 : List (List Int) := [
  [], [], [24962, 13482, -1896], [],
  [], [-6628, 10736], [16248, -23267, 4304, -5140], [8049, 27223],
  [], [], [], [],
  [], [], [], [7939, 26395],
  [], [], [], [15359, -22512, 4631, -5114],
  [14910, 8468], [], [], [-12027, -6557],
  [], [], [], [],
  [-14811, -6890], [], [], [24892, 13922, -2014],
  [], [], [], [],
  [], [], [15333, -22304, 3466, -4717], [14450, 8043],
  [], [], [], [],
  [], [-6199, 9481], [14822, -22061, 4543, -5019], [22650, 12406, -1814],
  []]
private def w10 : List Nat := [45000, 79706, 78323, 86393, 106603, 111085, 77485, 0, 44385, 82013, 120000, 120000, 120000, 120000, 0, 0, 45000, 107197, 96329, 80485, 100128, 0, 0, 0, 45000, 79125, 81658, 110397, 0, 0, 0, 0, 45000, 98303, 82389, 0, 0, 0, 0, 0, 44631, 55057, 0, 0, 0, 0, 0, 0, 44976]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 4 = true := by decide
private theorem fast10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.fastRow E10 (SevenPointCertificate.resZ E10 A10 B10 w10)) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10 fast10

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 4, 6, 8, 15, 16, 17]
private def I11 : List (Nat × Nat) := [(1, 8), (2, 9), (3, 11), (5, 12), (6, 14), (12, 3), (13, 0), (14, 1)]
private def A11 : List (List Int) := [
  [], [209, 349], [], [-21358, -18337, -2753, 3197],
  [-6994, -10420], [4200, 229], [-10, -76], [-1164, 121],
  [], [], [], [-7536, -2277],
  [8420, 18416, -4772], [-2100, 1704], [-1441, 211], [-3987, -7461],
  [], [], [-59, -214], [10431, 23275, -5862],
  [-17660, -14468, -2115, 2646], [-518, -788], [], [997, 24],
  [], [], [], [],
  [], [], [], [54, -2084],
  [], [], [], [],
  [], [-810, -2685], [], [],
  [], [], [], [],
  [], [4778, 11051, -2761], [], [-10059, -8190, -1394, 1947],
  [], [], [], [],
  [], [], [-5309, -4640, -736, 852], [-9659, -2509],
  [], [], [], [],
  [], [], [], [-3965, -5075]]
private def B11 : List (List Int) := [
  [], [], [-3731, 1736, 19094, -20620], [],
  [], [-24406, 4456, 3816], [-3744, -1709, 24454], [17153, 11312, -20712, 2457],
  [-23346, -9929, 17374], [], [], [],
  [], [14790, -4287, -15803], [-30525, 5161, 5130], [-3590, -3086, 31006],
  [], [-1709, 2697, 19462, -20244], [], [],
  [], [13263, 9006, -16003, 1901], [-9403, 24253], [19682, -5739, -21829],
  [], [13582, -33], [-54, 2295], [],
  [], [], [], [],
  [-52, 3940], [], [9428, -93], [-3993, 2280, 22226, -23809],
  [], [], [], [],
  [], [], [], [11701, 7786, -15587, 1060],
  [16532, -5224, -17477], [], [], [],
  [], [], [], [-1619, -3624, 23902],
  [-9089, 22670], [-20118, -8186, 15058], [], [],
  [], [], [], [-23667, 4250, 3714],
  [13726, 11141, -17091, 1600], [-1045, 3557, 23170, -23173], [-20210, -8625, 15190], []]
private def w11 : List Nat := [45000, 72717, 79665, 79486, 111348, 87611, 89251, 77070, 0, 45000, 80060, 107676, 98357, 95289, 70657, 67230, 0, 0, 44997, 85491, 88918, 94117, 86168, 75108, 0, 0, 0, 45000, 65899, 97919, 90646, 90182, 0, 0, 0, 0, 45000, 89303, 90173, 89640, 0, 0, 0, 0, 0, 37370, 85075, 56917, 0, 0, 0, 0, 0, 0, 42448, 79340, 0, 0, 0, 0, 0, 0, 0, 42926]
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
  (2460383, [67282, 52017, 57864, 58457, 56223, 55558, 48869, 70895, 50608, 55221, 68895, 75240, 62003, 50062, 69557, 61361, 45903, 62900, 78397, 47542, 69470, 74392, 83749, 59651, 77929, 43271, 73978, 59121, 57823, 53689, 50277, 60795, 59582, 68820, 61153, 49290, 75170, 66875, 54861, 65633]),
  (2654364, [64604, 62459, 85922, 91858, 56439, 41255, 90062, 48869, 43962, 65683, 84944, 95702, 69545, 53531, 78055, 42263, 76151, 23613, 66317, 76511, 91006, 53616, 34706, 125573, 49343, 76087, 76927, 70921, 82672, 71019, 56626, 25622, 66456, 56554, 82873, 49847, 85749, 50722, 86842, 43458]),
  (2495448, [5973, 50191, 66342, 61781, 57656, 78071, 76231, 45162, 103786, 66876, 66374, 56342, 71154, 58004, 52093, 55342, 45703, 54424, 54700, 83438, 52667, 97190, 80454, 81540, 84212, 87554, 42033, 64845, 84660, 38295, 52454, 67717, 43601, 88932, 111233, 54409, 26003, 63489, 14251, 50266]),
  (2425481, [76238, 54983, 74380, 72691, 68240, 27021, 102660, 56227, 51563, 70086, 69161, 78074, 66675, 75776, 71154, 10570, 59426, 17599, 76935, 73169, 82192, 41734, 34254, 101787, 42212, 70631, 86613, 52285, 78824, 57943, 55602, 28852, 46846, 52635, 64395, 42959, 91265, 45063, 80353, 16408]),
  (2472559, [64610, 93086, 85296, 82016, 80895, 53596, 55541, 85030, 57229, 50129, 29751, 47870, 12282, 73097, 34389, 58288, 55461, 60639, 52838, 87275, 89396, 37377, 95719, 73969, 78373, 18545, 43233, 40553, 77850, 86872, 79938, 46564, 52604, 81071, 51191, 89396, 41607, 42540, 55665, 70778]),
  (2537695, [102510, 77117, 54815, 63410, 21360, 78074, 77894, 58625, 98463, 61677, 26189, 49889, 49601, 53238, 59824, 85795, 76313, 31676, 106074, 56243, 36961, 48068, 92999, 67918, 51154, 81271, 47114, 90383, 19945, 39824, 66864, 54217, 82487, 48529, 85823, 60007, 58093, 49621, 83106, 84524]),
  (2354219, [30622, 104148, 41063, 86454, 37698, 53002, 50185, 53287, 67958, 81124, 91375, 51163, 58838, 65719, 49189, 64373, 23945, 40727, 65460, 50981, 52844, 77386, 26372, 23077, 74346, 71679, 75053, 16568, 55162, 37599, 70551, 58291, 47574, 52094, 46879, 100578, 64623, 66881, 99782, 69569]),
  (2632432, [69398, 23274, 83167, 65663, 51443, 65877, 54534, 40879, 75093, 103987, 51134, 114577, 91596, 86396, 94140, 80778, 62343, 66100, 62855, 72192, 43661, 39632, 77898, 41285, 71120, 69763, 52190, 47575, 75664, 109002, 57331, 84022, 62101, 34464, 30337, 81724, 49983, 71582, 60033, 57639]),
  (2249067, [37746, 74224, 51836, 44913, 78983, 55713, 71157, 81302, 2249, 43901, 52840, 60836, 46532, 81369, 43539, 96160, 57411, 51016, 48613, 76616, 28215, 79449, 78012, 39243, 30011, 100203, 75858, 93909, 63635, 59722, 42613, 22287, 67312, 30460, 24038, 41567, 56709, 68870, 38768, 51230]),
  (2336062, [36215, 62626, 67616, 36969, 38507, 36749, 46810, 84892, 39462, 78535, 38338, 30302, 94914, 48161, 65063, 52455, 92774, 64521, 32628, 32728, 45471, 83836, 54750, 63791, 60594, 60627, 55746, 77006, 40197, 84262, 81941, 92786, 56640, 101349, 44904, 48531, 66668, 10249, 81289, 45160]),
  (2301658, [41741, 50632, 83173, 65960, 70714, 86956, 35436, 47411, 67993, 55152, 48621, 40789, 47874, 77482, 104003, 35555, 104020, 61681, 43275, 38265, 92067, 59690, 28364, 62122, 73162, 34504, 39084, 86661, 49872, 4817, 49901, 57378, 54942, 36432, 28910, 62743, 50233, 88687, 57813, 77543]),
  (2523689, [70685, 23477, 21427, 56404, 86714, 48954, 64746, 74635, 55153, 75285, 73524, 43157, 32197, 69146, 56682, 41800, 45334, 108885, 81392, 41116, 44317, 69304, 41602, 81490, 21124, 58334, 47410, 90236, 63615, 84169, 72887, 71353, 48734, 69295, 84061, 113196, 72233, 93042, 60854, 65720]),
  (2425195, [50383, 81285, 51837, 72727, 68853, 64619, 89423, 101541, 22924, 61911, 53985, 73194, 66130, 64549, 55251, 100061, 69142, 81023, 15346, 52611, 52076, 68180, 89434, 30218, 7061, 94482, 89923, 77751, 77629, 37208, 45660, 17078, 78621, 52572, 42366, 56403, 51221, 70247, 30512, 59758]),
  (2421821, [59928, 89045, 73917, 58653, 67063, 102697, 58121, 21925, 66348, 20609, 67198, 39191, 83268, 50415, 50270, 68179, 65013, 98793, 42520, 64520, 62528, 9895, 41344, 48658, 74555, 48925, 103892, 61341, 29708, 100937, 67088, 64732, 21038, 49241, 87674, 29278, 88370, 81699, 41406, 61839]),
  (2519217, [105103, 2370, 18769, 64085, 75131, 58174, 49803, 70550, 51210, 43293, 84913, 43427, 50172, 86397, 51894, 47534, 44049, 84542, 51978, 61676, 41040, 86618, 35126, 95947, 28476, 67736, 52727, 68068, 51452, 87711, 88354, 52691, 50341, 90471, 70273, 88277, 47145, 98827, 73799, 99068])
]
private def row1 : MatrixRow := [
  (2403652, [54872, 59167, 54085, 51418, 60931, 55764, 55019, 71359, 47401, 59467, 57712, 72745, 74188, 42936, 53833, 47172, 46692, 62747, 82831, 46951, 62830, 74775, 76865, 64599, 65070, 59314, 61074, 42866, 59192, 49546, 51700, 64939, 63707, 57964, 67270, 49743, 70941, 77041, 60252, 66674]),
  (2540402, [74688, 60260, 71496, 70375, 81852, 40853, 102569, 42841, 49577, 71123, 63821, 94215, 81199, 50858, 74332, 47508, 76336, 37233, 75066, 94915, 78434, 63919, 10917, 94570, 23859, 45070, 81595, 61993, 88729, 60477, 53989, 32040, 51673, 58490, 84349, 40416, 89253, 34664, 78289, 46559]),
  (2485037, [21264, 41632, 69860, 52475, 56544, 72520, 73242, 43640, 111316, 80753, 78123, 51267, 64461, 67738, 56945, 60805, 31519, 81191, 33476, 104489, 55842, 71950, 88993, 68386, 89351, 76229, 39546, 78708, 65692, 30465, 31126, 57996, 42396, 98259, 92927, 47167, 59666, 55499, 34245, 47334]),
  (2519129, [59543, 4244, 72228, 90315, 55181, 79797, 33413, 52245, 66655, 79870, 30599, 105541, 88256, 78758, 63651, 78523, 72490, 46949, 56180, 66085, 40383, 32053, 84998, 61239, 77317, 75394, 58763, 47717, 71847, 98946, 34930, 84326, 61072, 29733, 41047, 90700, 60372, 58934, 71694, 57141]),
  (2431735, [66993, 97132, 107638, 58820, 77958, 35599, 78172, 79083, 58485, 43295, 25290, 51450, 36394, 73587, 31747, 41893, 38161, 80826, 49821, 79187, 78671, 46165, 87704, 76070, 78300, 32972, 38551, 33595, 77339, 75783, 70203, 44613, 56453, 61687, 54814, 89635, 35858, 29428, 56301, 96062]),
  (2500506, [76694, 46504, 40132, 17493, 85321, 28628, 35808, 51102, 85918, 26669, 56284, 59865, 53314, 42868, 50783, 81497, 79852, 63447, 54478, 72950, 114063, 59267, 43227, 22029, 83127, 90293, 77406, 65734, 84849, 55970, 64020, 86883, 103079, 65567, 70935, 78104, 70588, 45633, 58339, 51786]),
  (2347324, [38732, 97576, 34986, 92314, 35818, 70410, 45932, 43997, 64817, 79160, 93515, 56623, 43078, 58258, 47032, 68572, 44060, 24758, 74494, 58843, 68468, 85940, 26612, 30078, 74133, 75923, 68553, 25054, 61527, 46687, 71379, 54270, 25678, 62865, 34007, 107882, 54864, 49658, 86083, 64688]),
  (2332302, [64997, 77941, 51864, 73128, 35832, 82980, 74547, 37800, 57395, 26634, 60352, 48440, 67400, 49544, 51182, 45955, 75793, 96399, 34242, 56987, 63029, 30302, 44570, 34646, 87250, 58083, 100948, 54409, 28686, 104243, 67842, 58500, 17606, 29539, 94256, 34488, 73570, 82991, 32394, 65538]),
  (2264630, [47985, 79940, 56548, 58070, 84490, 65250, 41427, 79863, 23422, 52034, 60459, 70538, 63338, 70030, 74724, 91554, 48528, 50918, 43375, 60815, 48156, 64573, 79667, 38529, 20018, 89372, 77736, 96431, 61013, 56086, 46144, 7247, 63271, 51968, 27156, 46361, 40177, 56950, 14849, 55618]),
  (2378217, [38527, 69062, 72877, 48788, 26073, 50685, 41200, 75256, 43026, 77748, 40249, 23892, 82104, 20739, 68836, 50007, 85388, 78677, 55217, 35988, 33554, 66776, 53019, 77281, 61721, 49995, 71330, 93126, 75132, 90649, 78913, 83643, 71445, 108066, 41462, 53851, 48799, 29502, 82805, 22809]),
  (2311640, [49400, 56909, 73434, 65972, 61030, 79447, 55494, 47760, 80153, 50528, 49389, 62418, 26895, 93118, 84327, 39582, 89654, 63848, 49484, 31671, 64362, 77562, 29182, 77156, 67441, 15024, 64512, 75628, 61447, 99, 58077, 84473, 75665, 37846, 19503, 38804, 51089, 81287, 48375, 73595]),
  (2348626, [55238, 69452, 59908, 48888, 35373, 40713, 52622, 83882, 33836, 86580, 45920, 16770, 96543, 38915, 73501, 60231, 79318, 69562, 33193, 42820, 39545, 80104, 50620, 76411, 68013, 47132, 54084, 70474, 46386, 86230, 78541, 95706, 65207, 107435, 39773, 41587, 55684, 18185, 82298, 21946]),
  (2401018, [41859, 63141, 77144, 51866, 69509, 58409, 63111, 72195, 393, 49472, 75909, 56599, 53663, 73457, 59162, 113642, 68750, 54873, 50630, 81953, 40791, 77923, 92431, 38726, 13392, 94853, 88399, 83739, 64461, 61073, 57018, 19957, 71823, 48816, 28143, 49108, 49198, 78604, 40923, 65903]),
  (2521735, [72686, 91859, 68152, 52254, 86340, 103601, 73781, 41377, 57217, 47774, 81405, 55523, 78188, 78666, 32011, 58655, 75457, 88601, 63969, 39716, 60913, 20651, 45368, 51660, 95291, 61599, 100921, 57744, 19496, 100186, 66043, 64999, 32658, 42895, 96838, 29816, 53746, 78429, 49707, 45543])
]
private def row2 : MatrixRow := [
  (2413105, [58994, 52042, 57470, 47249, 54257, 55971, 66788, 68956, 56376, 48237, 63594, 69171, 63182, 45724, 63594, 53725, 49513, 63303, 72758, 61703, 64465, 71492, 81474, 63788, 68428, 57597, 69902, 42228, 56325, 55971, 54325, 60535, 51351, 59270, 48348, 47420, 66097, 86790, 79510, 55182]),
  (2598362, [11540, 53472, 51441, 74994, 56708, 74208, 37638, 58193, 92947, 64382, 54214, 67067, 67389, 77537, 69481, 77034, 52366, 56764, 47132, 98020, 43239, 73890, 80778, 83375, 101415, 82262, 33891, 74623, 78529, 29073, 66301, 45021, 51414, 109362, 114745, 42474, 79995, 77585, 39093, 48770]),
  (2431766, [39242, 110128, 59379, 93641, 41858, 48306, 55186, 47307, 57069, 72757, 100862, 56408, 59190, 58163, 52190, 60678, 33890, 45129, 83657, 45148, 44093, 73726, 21978, 38603, 86102, 96114, 63529, 24101, 67508, 47662, 65279, 63108, 42242, 56025, 35760, 101038, 64299, 40278, 81562, 98571]),
  (2540668, [49285, 17176, 74826, 83779, 63625, 84465, 44782, 53035, 72600, 99289, 45035, 110780, 102069, 75629, 71242, 70006, 53269, 65484, 66413, 73433, 49963, 27537, 88853, 36497, 53403, 57548, 39032, 52069, 78322, 99575, 51091, 87332, 62219, 17185, 44793, 89886, 56824, 53694, 71556, 47067]),
  (2506523, [102780, 78975, 65111, 49710, 24726, 68305, 66925, 56354, 97905, 70577, 28978, 58418, 33876, 45240, 78552, 89332, 68871, 29468, 98269, 54643, 43643, 44064, 91258, 59716, 41956, 79819, 45094, 88713, 31038, 43311, 97415, 50335, 62793, 38833, 86070, 56539, 59902, 46529, 91570, 80910]),
  (2359522, [78282, 29283, 34262, 29693, 75085, 29849, 37720, 36588, 83323, 30213, 50485, 66296, 49636, 50671, 23382, 76798, 70434, 65515, 54710, 71965, 108921, 42651, 48233, 36226, 77721, 96805, 75771, 60155, 59922, 46048, 54745, 83415, 114955, 68839, 54873, 75068, 67691, 37465, 58256, 47572]),
  (2574525, [73728, 23564, 30867, 60286, 92813, 49430, 53140, 75352, 65995, 52733, 72330, 52118, 49187, 91903, 82021, 46401, 18531, 85374, 71152, 25013, 65022, 60578, 37681, 84958, 21078, 72292, 49134, 102548, 48572, 88521, 79186, 62744, 39171, 94171, 63321, 107249, 64254, 104016, 64755, 93336]),
  (2423200, [61699, 81148, 66812, 65304, 48168, 90420, 59871, 36642, 50979, 33705, 68583, 31435, 62787, 60429, 44640, 68202, 58992, 100752, 68491, 52319, 57004, 21436, 39069, 61075, 71043, 62603, 111062, 60437, 47320, 105579, 72712, 81533, 31772, 29767, 98585, 31233, 74378, 72976, 30842, 51396]),
  (2264736, [44170, 94303, 51057, 54011, 68402, 52885, 67901, 81124, 4144, 44023, 56861, 79204, 47822, 67931, 50665, 96749, 64751, 57332, 29403, 66646, 39062, 69005, 82540, 41686, 19533, 99163, 70575, 99038, 66030, 53925, 32357, 22817, 57684, 41951, 35818, 62557, 41849, 67571, 27954, 54237]),
  (2288153, [50728, 58712, 71476, 33902, 49989, 31557, 57243, 83440, 36601, 75278, 50584, 22075, 101502, 59504, 69064, 51745, 89766, 42150, 38514, 26862, 32647, 79563, 61314, 63293, 66223, 50357, 43138, 76927, 40209, 88656, 81714, 96391, 48093, 98614, 41588, 44779, 56499, 18227, 73922, 25307]),
  (2387054, [56102, 45029, 71853, 64410, 74234, 98446, 68848, 43383, 67270, 62900, 65436, 36764, 41186, 93196, 74162, 15605, 119767, 59231, 41084, 27683, 57575, 64462, 45711, 58331, 77114, 28031, 61278, 62608, 79872, 11854, 51523, 60901, 91436, 47606, 29374, 40454, 56696, 82054, 63693, 89892]),
  (2566118, [73980, 78831, 69551, 58605, 48820, 62655, 57576, 96222, 31342, 84184, 68779, 51473, 99487, 58083, 50765, 47525, 79293, 83806, 34267, 43470, 54840, 82795, 57048, 59594, 87870, 55972, 50231, 95147, 35482, 75764, 87644, 92311, 61666, 110371, 50730, 43914, 34261, 26168, 103520, 22076]),
  (2352287, [56277, 81705, 38595, 74253, 78163, 67760, 63473, 90136, 33324, 53806, 71001, 47365, 64430, 71036, 59743, 92595, 44527, 54646, 28335, 76403, 46523, 76025, 90643, 35032, 23553, 85781, 79092, 105074, 62986, 59840, 28755, 10478, 86369, 32913, 26081, 38571, 59708, 62446, 32891, 61953])
]
private def row3 : MatrixRow := [
  (2440178, [66017, 59134, 54599, 55761, 69157, 57003, 65805, 55034, 48573, 45434, 68240, 78425, 76694, 36708, 63910, 64880, 62503, 68861, 86281, 50264, 60799, 70868, 76026, 67442, 65342, 48548, 52614, 52945, 61827, 52417, 42705, 57830, 56013, 61684, 67786, 60142, 55158, 67635, 61915, 67199]),
  (2527398, [95514, 74865, 59956, 34167, 23378, 69019, 80316, 67273, 101702, 82611, 31165, 52740, 37228, 57741, 91767, 75083, 73990, 48659, 100528, 62177, 48244, 46614, 96649, 42512, 35820, 78567, 53836, 76418, 26040, 46034, 87355, 42136, 58202, 44584, 82327, 54424, 59985, 47957, 100949, 78866]),
  (2437603, [81479, 34315, 51910, 29121, 83494, 43239, 39869, 44971, 78843, 19577, 72285, 67638, 21940, 34486, 54736, 101022, 68037, 46599, 59516, 78424, 105011, 48600, 39662, 21252, 83277, 74668, 74111, 62573, 81802, 57799, 77135, 87501, 103282, 72828, 52714, 73828, 64046, 44692, 62314, 39007]),
  (2550498, [66674, 16988, 73239, 98520, 61601, 74002, 43374, 64941, 78608, 85213, 43513, 119092, 93577, 77359, 67885, 73311, 65068, 49742, 54828, 71044, 36018, 31966, 62689, 54072, 74278, 74904, 44390, 54178, 84488, 101859, 43574, 92476, 48908, 20713, 32351, 75972, 49160, 46932, 69407, 73584]),
  (2321080, [43855, 92180, 86446, 78176, 64194, 22487, 63266, 77960, 61838, 46183, 17364, 38376, 43625, 89598, 27709, 52973, 30097, 72825, 62812, 75527, 81517, 39941, 88673, 63464, 62776, 4338, 36949, 28721, 69224, 84480, 66655, 44444, 81675, 63834, 63713, 78145, 33647, 52976, 54470, 73947]),
  (2415728, [61448, 75134, 78570, 45902, 39067, 73172, 59270, 60520, 22525, 75711, 38554, 48696, 98542, 30098, 56071, 53475, 72915, 80433, 35938, 47770, 31472, 80247, 51253, 81053, 65844, 49581, 59664, 94984, 50564, 71465, 95895, 80009, 65627, 108107, 35778, 64860, 40891, 25822, 92442, 16359]),
  (2365744, [54413, 56613, 71032, 67661, 64746, 77202, 58180, 37052, 73320, 44697, 62967, 46429, 35734, 97044, 87946, 32796, 109747, 61968, 41636, 31162, 60234, 77369, 49691, 82399, 77081, 26308, 45553, 70182, 71662, 13047, 61478, 74697, 69654, 29979, 11405, 44614, 71104, 86774, 57126, 73042]),
  (2493422, [97534, 8015, 30198, 64973, 76377, 38339, 61467, 65932, 57376, 69305, 72911, 50463, 38049, 74445, 46758, 28851, 35915, 86532, 60054, 52312, 49594, 79689, 35691, 72430, 42191, 70649, 49380, 98868, 47141, 98142, 76725, 58060, 38833, 88105, 63626, 88012, 61769, 95830, 55853, 107028]),
  (2404318, [46104, 88526, 59365, 61430, 65353, 97193, 48014, 37666, 65216, 35311, 63013, 35988, 81599, 52485, 62229, 71497, 68952, 93292, 51046, 54725, 64301, 15912, 36158, 59385, 69860, 60987, 102118, 53166, 15164, 107712, 61459, 61967, 29889, 37717, 91278, 28052, 79751, 82246, 46246, 61946]),
  (2511844, [69729, 88162, 67962, 61141, 59406, 90658, 59700, 45742, 65825, 34647, 81761, 32805, 86922, 58685, 63515, 65966, 67705, 88488, 52150, 59732, 62628, 10892, 53360, 51419, 77052, 52031, 108923, 52414, 35621, 101395, 71967, 72518, 25716, 51385, 85909, 33838, 86032, 82178, 30294, 65571]),
  (2653938, [81298, 28208, 25903, 76103, 91363, 60396, 65232, 84745, 56529, 74178, 57262, 44231, 35523, 81486, 69667, 53349, 22439, 107622, 72428, 23124, 74382, 84257, 41579, 75970, 21182, 77441, 53340, 89760, 64252, 80154, 80329, 75310, 46451, 82683, 84039, 100265, 80478, 96345, 62799, 71836]),
  (2362819, [45507, 56887, 85873, 52673, 73545, 94007, 48527, 47239, 62050, 74299, 55605, 52925, 31751, 78065, 99537, 43704, 102761, 50122, 43150, 26249, 76765, 68255, 34617, 71796, 69416, 19027, 47551, 73932, 70946, 1687, 61770, 65931, 81331, 33075, 31411, 61083, 54498, 94560, 44854, 75838])
]
private def row4 : MatrixRow := [
  (2394671, [70579, 55364, 54377, 50863, 61410, 65905, 56489, 76031, 35709, 54449, 66585, 73402, 61851, 51728, 62630, 56397, 47810, 59157, 72907, 58629, 66581, 68731, 76729, 52897, 67924, 48054, 54956, 50326, 57283, 48935, 43826, 73521, 53024, 64740, 62778, 42378, 74018, 63546, 61633, 70519]),
  (2583749, [61494, 66166, 64170, 102693, 50095, 24764, 94109, 58960, 39733, 75133, 85316, 94010, 57448, 51336, 71373, 11658, 83362, 36420, 60818, 92467, 93507, 57276, 42899, 92391, 34840, 62268, 82361, 72481, 60304, 80557, 54500, 52060, 88709, 49350, 86901, 41798, 81599, 50916, 69952, 47555]),
  (2506718, [22574, 44216, 69207, 58176, 57914, 84105, 80375, 25156, 85215, 80619, 88382, 43872, 42533, 62002, 70563, 63997, 40435, 74572, 48335, 85661, 40831, 71235, 90312, 70962, 72087, 81614, 48725, 68296, 92518, 39533, 40517, 77233, 56655, 96965, 107066, 48913, 38292, 45144, 35934, 55977]),
  (2583370, [76478, 65923, 89635, 85403, 72515, 39753, 94571, 42661, 34370, 64967, 66607, 90811, 46176, 62451, 96773, 22681, 59212, 22720, 61879, 81715, 77171, 62301, 36611, 96690, 52249, 63410, 99671, 72580, 58371, 71998, 41417, 41043, 77944, 67328, 85558, 59631, 84852, 49023, 79440, 28781]),
  (2545426, [69202, 91530, 97291, 93440, 70592, 30559, 76337, 93372, 58802, 59526, 19621, 52329, 30165, 75704, 40393, 80328, 57481, 90920, 34029, 57890, 92575, 53879, 95109, 64063, 55680, 20508, 48727, 26773, 88232, 65138, 75619, 48292, 63086, 77663, 68989, 85719, 51825, 48985, 56508, 78545]),
  (2575420, [109091, 82321, 53084, 56005, 45176, 63580, 74405, 65677, 100139, 79960, 34577, 44170, 44522, 53529, 90171, 98427, 77057, 42070, 104429, 66402, 40010, 60460, 76855, 63136, 53982, 70680, 53959, 76609, 12900, 44919, 69584, 57394, 79062, 47433, 85944, 46657, 45077, 45506, 75057, 85404]),
  (2435721, [100368, 41780, 40590, 26756, 80164, 54660, 31278, 31441, 69176, 25993, 66546, 46678, 62298, 57652, 38300, 70166, 81935, 63771, 52708, 77505, 87594, 61263, 50602, 27043, 69115, 88296, 66622, 40120, 81373, 50970, 72146, 71352, 129971, 65379, 69821, 72992, 67879, 43138, 58336, 41944]),
  (2469194, [51714, 100850, 47014, 88792, 48235, 63839, 50199, 57606, 57479, 97960, 102372, 53723, 62871, 63147, 35111, 62227, 43132, 52596, 68873, 55035, 62801, 91076, 24828, 26647, 92163, 81090, 71299, 30904, 60764, 41404, 67709, 51686, 40806, 48758, 50713, 93827, 46648, 53410, 103639, 66247]),
  (2355185, [24769, 85354, 62753, 32311, 88286, 65361, 62170, 91312, 24171, 59337, 63664, 69607, 60291, 64476, 46857, 94433, 57383, 50702, 51748, 68243, 37275, 77843, 72489, 47684, 31085, 93530, 80179, 102372, 58360, 72268, 47055, 9520, 81554, 35802, 29933, 52827, 47307, 75366, 22902, 56606]),
  (2319185, [66152, 70604, 68917, 38066, 37703, 51215, 62258, 57762, 36463, 71970, 48735, 39870, 105271, 42710, 54180, 67951, 67197, 53901, 28575, 41782, 34029, 75404, 50691, 80536, 58707, 39137, 45658, 92051, 49933, 73625, 98234, 93636, 57678, 111369, 23748, 45913, 56918, 25882, 75868, 18886]),
  (2316926, [35632, 47273, 70083, 69090, 66967, 82490, 72822, 41176, 78391, 52833, 54752, 55968, 34875, 78595, 77096, 36059, 115127, 65717, 37774, 32580, 69566, 73491, 38598, 68396, 65890, 18259, 45404, 71430, 65221, 2778, 66200, 71387, 67599, 30841, 20693, 46168, 60688, 93383, 61881, 73753])
]
private def row5 : MatrixRow := [
  (2408689, [63498, 58399, 53409, 45273, 59475, 79223, 52692, 73912, 47122, 60153, 60067, 68036, 65276, 40841, 75416, 47835, 52899, 57991, 72377, 52099, 75813, 58423, 71683, 60558, 66328, 56149, 61609, 42605, 54718, 60136, 40895, 55482, 61287, 75061, 61031, 54418, 66407, 72118, 57263, 70712]),
  (2447690, [28654, 56145, 58473, 70213, 63576, 90872, 71425, 27319, 84471, 63308, 72634, 76578, 46224, 73339, 71708, 54633, 22760, 57023, 28653, 88314, 31487, 77924, 76798, 62845, 75242, 68882, 42473, 71624, 74812, 34953, 55773, 76010, 65511, 111560, 104923, 36265, 41118, 51807, 36525, 44836]),
  (2481066, [22026, 53478, 46637, 64443, 66753, 72615, 70328, 37470, 73350, 54062, 87262, 48329, 63056, 84837, 75800, 67434, 45057, 43135, 33775, 88326, 40856, 65994, 93693, 74576, 78813, 82351, 24364, 63933, 87190, 37860, 52020, 91355, 44581, 104220, 107263, 29137, 50281, 46294, 42974, 65138]),
  (2659254, [73767, 30079, 59966, 104440, 81821, 75748, 47576, 61140, 73543, 96912, 40207, 101492, 93563, 67307, 90955, 88739, 70490, 64534, 70739, 88337, 38329, 48228, 68672, 61567, 73706, 69204, 61915, 33763, 65741, 93942, 40248, 98578, 61461, 27213, 45185, 86276, 32083, 66654, 55061, 50073]),
  (2435578, [75960, 73432, 93160, 79561, 69994, 48186, 53111, 77754, 42290, 43864, 32942, 36367, 38619, 86390, 18612, 55922, 58586, 74780, 59012, 88677, 69216, 50364, 96408, 84939, 66312, 22152, 50507, 11797, 82637, 68565, 84107, 34964, 70440, 77695, 61684, 82127, 38816, 44669, 56159, 74801]),
  (2661326, [100551, 83213, 53871, 52244, 43143, 80148, 78910, 78025, 91625, 74090, 43500, 70579, 54577, 76514, 72240, 78317, 82595, 41467, 95537, 46495, 56986, 61570, 95079, 45092, 61391, 80229, 51572, 80296, 22000, 43809, 102033, 45911, 67969, 48717, 97637, 43237, 36908, 55371, 99419, 68459]),
  (2560853, [94496, 65173, 49345, 28734, 92094, 32390, 27531, 37967, 97922, 20218, 76125, 57729, 80661, 51338, 54345, 69663, 70697, 59606, 68590, 83184, 95453, 58288, 50269, 24277, 71983, 78433, 59434, 70575, 96137, 58310, 64747, 71348, 112958, 69890, 53464, 65360, 79861, 55355, 58511, 48392]),
  (2436940, [64550, 93127, 69371, 52921, 58628, 80285, 69524, 39634, 67035, 27496, 69002, 31804, 76535, 72512, 47976, 69269, 57456, 104664, 63101, 57269, 48378, 16049, 40036, 65674, 77105, 57492, 104066, 57291, 42067, 96217, 62947, 71673, 18868, 30155, 88680, 21130, 83517, 94724, 45846, 42866]),
  (2315955, [36029, 81071, 43837, 56566, 77745, 45589, 56835, 109495, 24421, 44283, 64678, 81784, 62569, 69762, 61664, 82271, 71253, 58128, 34989, 59247, 46113, 71706, 91117, 35986, 29363, 95216, 78334, 102005, 64392, 50193, 60042, 10137, 53494, 31972, 32257, 58452, 51415, 64134, 16323, 51088]),
  (2365338, [43691, 59532, 75166, 50135, 37037, 43364, 34204, 84501, 60987, 90600, 40809, 19431, 97712, 43217, 58692, 61759, 90064, 66498, 53450, 41563, 48825, 92294, 48701, 74923, 58148, 48409, 61064, 79186, 48214, 95060, 73023, 76661, 54538, 104681, 30635, 35138, 62026, 21146, 73036, 27218])
]
private def row6 : MatrixRow := [
  (2436738, [67852, 60399, 62580, 53063, 56975, 65306, 53555, 71970, 49764, 63109, 74917, 78341, 60222, 36899, 65389, 48636, 49942, 66299, 70002, 56996, 78657, 65777, 80908, 54409, 62006, 50144, 52956, 53637, 52164, 58953, 46928, 69439, 52619, 67323, 56715, 48153, 72908, 67108, 59970, 73748]),
  (2603543, [64991, 63449, 71898, 85750, 57545, 46656, 78866, 55363, 45936, 70275, 82566, 76288, 70531, 79449, 100205, 31740, 67934, 32931, 74598, 82731, 107895, 54680, 31796, 104306, 28029, 56088, 81790, 69460, 64228, 72211, 39072, 32461, 81472, 55105, 91889, 60693, 79422, 37554, 80572, 35118]),
  (2534860, [91912, 60631, 57517, 24723, 97408, 33644, 50358, 47834, 90088, 37048, 73955, 75889, 66213, 74976, 26633, 68105, 73629, 69289, 65601, 56850, 109541, 54712, 39994, 7410, 88161, 89812, 57439, 76678, 72658, 57562, 52995, 78289, 96673, 74092, 64468, 58084, 46902, 54846, 81763, 30478]),
  (2437905, [51888, 115330, 31235, 99861, 34758, 63572, 45576, 45307, 72724, 90950, 96471, 33856, 70509, 54996, 55697, 63090, 39459, 46644, 68179, 64177, 47986, 71260, 36373, 24211, 74388, 61611, 69613, 31574, 69036, 47163, 60529, 48867, 56983, 63787, 37852, 104816, 80818, 64732, 78234, 63793]),
  (2733317, [65789, 23237, 75997, 85116, 57945, 85407, 63338, 73252, 85567, 101697, 38481, 111739, 80534, 86123, 76933, 82013, 76089, 77783, 46436, 59726, 50944, 40204, 85117, 52362, 50476, 81081, 63773, 33723, 88166, 92471, 58667, 98277, 60477, 40145, 38502, 91888, 78398, 67547, 57609, 50288]),
  (2492183, [69913, 90002, 83121, 88811, 87600, 42285, 74492, 84822, 59253, 61460, 22232, 38610, 37591, 68446, 32099, 69938, 47838, 74663, 75643, 92501, 82320, 53014, 78943, 82763, 69713, 23567, 52696, 16978, 61021, 78136, 82233, 57405, 74998, 73123, 51660, 69731, 28307, 49530, 32975, 71750]),
  (2277972, [35573, 38292, 85772, 51729, 63901, 77982, 73604, 42527, 56855, 57119, 46919, 43049, 28260, 61920, 99290, 39616, 107057, 64279, 52360, 56392, 61648, 73623, 30606, 63906, 81884, 19652, 43196, 68358, 64201, 2779, 74621, 61898, 67132, 24353, 22019, 57047, 60607, 102481, 52780, 62685]),
  (2518397, [92732, 11004, 17180, 46405, 77374, 51565, 67194, 72259, 59361, 51884, 78871, 52563, 43110, 80951, 60669, 38143, 51573, 82938, 68069, 45878, 40127, 80061, 38234, 88042, 41241, 60726, 50494, 81845, 51931, 91592, 71937, 47643, 42619, 90459, 73947, 118525, 54430, 106539, 52943, 85339]),
  (2418210, [57608, 85988, 71662, 50612, 64681, 102219, 66047, 32242, 61516, 37897, 62271, 48222, 80649, 53997, 35124, 69669, 72449, 76175, 44095, 34417, 56538, 29034, 41152, 56561, 79217, 53667, 112728, 59736, 31606, 106567, 68460, 58305, 21893, 42652, 99312, 38186, 76642, 77054, 34702, 66658])
]
private def row7 : MatrixRow := [
  (2401072, [69129, 54212, 52885, 52583, 45580, 72371, 58201, 69135, 49092, 56169, 73183, 73971, 50000, 47351, 59810, 53364, 48478, 73183, 79509, 44269, 64083, 70033, 79881, 61808, 63040, 51799, 60201, 46868, 67790, 62804, 45671, 60641, 63632, 62737, 58288, 44189, 72626, 61130, 60595, 60781]),
  (2639076, [110889, 83334, 46347, 73170, 36308, 73611, 88564, 67757, 102442, 57128, 31848, 22938, 67123, 49613, 79738, 83613, 66447, 31523, 97617, 74091, 37635, 52651, 97719, 47492, 51993, 66817, 53313, 102975, 46996, 47174, 66877, 56424, 82805, 47762, 72305, 49533, 74657, 57455, 92871, 89521]),
  (2563949, [89855, 57916, 47619, 36627, 90222, 34706, 46733, 51840, 87046, 32073, 60089, 73407, 54552, 47565, 50389, 92696, 81756, 78118, 46804, 57159, 100776, 61812, 48547, 22730, 60629, 88111, 72760, 48269, 87722, 44884, 76775, 81350, 113465, 74142, 71742, 72641, 76395, 56102, 58279, 29646]),
  (2436381, [59219, 109159, 35176, 89580, 60433, 50033, 50808, 53837, 65091, 108345, 102658, 47403, 51394, 59732, 58529, 76038, 48478, 44690, 76988, 61505, 46427, 97272, 22417, 37951, 81571, 70456, 67250, 14446, 47991, 43396, 55269, 74588, 50257, 52980, 33273, 93223, 53995, 51754, 68715, 64054]),
  (2629718, [77226, 3660, 83359, 91345, 53755, 66998, 45149, 61031, 68475, 74352, 56165, 106936, 93153, 85459, 75161, 82184, 77683, 71592, 52901, 91670, 33745, 50422, 75704, 53937, 66987, 63680, 58328, 33900, 68585, 93829, 49864, 88980, 56110, 29148, 44183, 78252, 50216, 66870, 79716, 69008]),
  (2426845, [52615, 69623, 76235, 47974, 21861, 61423, 32768, 87552, 41199, 71310, 51841, 60967, 106577, 27017, 49279, 57336, 79909, 82053, 34508, 51906, 36948, 80478, 44275, 88706, 64244, 39931, 66543, 98790, 50520, 64435, 90337, 76958, 65738, 99112, 48632, 60918, 37302, 25524, 91178, 32323]),
  (2370329, [38282, 49685, 80855, 44032, 91559, 92385, 69038, 31491, 74441, 69198, 56234, 47633, 37273, 79622, 82090, 38017, 103127, 60077, 44659, 17724, 56927, 64401, 41021, 76762, 83594, 23336, 55563, 70170, 67626, 6626, 70767, 57011, 82962, 39717, 17513, 48791, 70640, 87152, 66060, 76268]),
  (2573939, [79378, 26548, 33176, 67324, 102567, 43537, 58820, 75023, 61734, 65758, 68183, 50520, 41459, 65799, 58822, 36626, 30300, 89210, 72636, 44176, 55188, 75975, 36553, 73533, 25861, 62275, 39039, 104238, 57329, 84701, 90236, 76406, 32234, 81508, 77164, 100878, 80953, 106742, 55079, 86451])
]
private def row8 : MatrixRow := [
  (2396371, [65386, 52823, 58429, 51896, 66490, 79034, 51239, 80064, 49770, 67975, 66207, 73272, 62076, 37786, 49134, 61089, 59555, 57473, 72169, 55250, 59148, 59827, 56850, 56558, 65760, 39404, 57461, 58357, 57400, 51375, 38202, 53708, 64258, 70055, 72791, 61023, 70609, 60709, 53795, 71964]),
  (2601472, [63771, 65946, 82732, 81739, 49768, 46426, 110455, 55580, 31181, 65155, 92863, 85900, 74854, 74192, 65753, 33764, 69921, 22206, 69703, 79068, 92550, 47255, 36987, 110009, 32173, 71721, 61170, 61639, 47197, 60531, 60048, 58207, 91216, 51880, 81416, 72081, 98860, 45271, 61539, 38745]),
  (2451541, [16424, 39113, 50141, 58318, 57199, 69489, 79987, 47224, 107407, 76618, 79913, 57415, 61999, 81230, 65052, 50833, 35884, 71748, 42439, 85231, 53783, 79729, 90900, 68034, 83734, 78176, 48059, 71387, 73294, 24590, 49136, 69372, 42376, 89706, 99363, 43042, 46197, 32069, 22356, 52574]),
  (2470243, [18957, 40217, 77338, 50188, 69017, 69951, 89562, 45411, 102351, 77238, 92823, 49747, 58874, 54982, 86243, 54149, 17997, 72342, 35063, 86234, 39586, 68892, 76185, 62320, 80299, 84845, 30113, 59270, 72195, 42928, 64397, 61326, 65812, 84994, 97822, 36306, 47774, 41778, 34594, 70123]),
  (2450113, [67330, 97112, 83729, 72497, 84448, 31265, 50154, 67312, 59193, 68975, 36636, 46944, 33323, 75567, 22559, 56175, 49684, 78113, 54474, 100185, 100949, 61375, 107618, 86079, 60599, 4788, 39925, 25925, 59548, 85410, 77642, 51342, 53425, 59741, 54826, 67505, 42440, 49828, 51045, 74428]),
  (2623393, [93090, 83261, 51852, 57074, 25918, 67896, 49429, 74833, 96119, 70274, 21583, 54951, 45356, 53637, 87582, 87632, 89605, 26498, 97607, 58395, 49830, 59964, 95872, 65953, 55455, 88735, 37431, 84656, 40974, 49206, 99399, 47618, 59190, 50348, 104692, 40077, 74908, 60974, 81655, 83864]),
  (2351903, [73885, 52186, 49373, 19826, 71281, 32399, 16087, 29805, 95408, 31251, 61806, 59115, 50402, 34768, 39667, 71060, 72256, 55716, 59913, 64175, 109694, 49970, 44180, 29354, 55485, 91115, 62763, 56229, 96112, 64835, 61040, 78854, 117933, 63597, 67866, 71460, 49839, 60512, 47549, 33137])
]
private def row9 : MatrixRow := [
  (2421608, [62034, 61891, 52259, 47622, 49072, 64222, 57122, 85567, 53895, 54318, 68202, 82573, 65381, 40371, 59385, 52512, 56323, 71869, 74895, 57762, 62643, 67770, 68981, 61233, 67124, 47701, 54329, 47219, 57949, 54811, 43878, 60988, 62287, 63781, 63428, 48319, 72545, 73437, 57431, 68479]),
  (2503713, [57119, 50384, 85499, 86048, 57177, 36719, 104019, 57262, 55126, 69815, 87302, 76677, 71097, 53187, 71695, 30080, 78043, 13642, 59975, 84490, 84511, 56746, 30974, 95638, 31849, 59844, 68929, 58179, 38265, 77289, 50472, 33286, 90551, 59609, 82925, 63285, 88300, 57376, 54576, 35753]),
  (2458030, [13210, 37339, 50116, 60376, 51410, 85797, 81289, 41382, 94386, 59959, 85240, 51035, 57961, 59292, 70967, 74914, 29808, 63574, 36490, 97997, 51319, 64712, 77013, 83800, 81644, 77534, 36654, 64666, 80311, 34999, 57615, 69121, 52058, 95866, 101079, 40738, 33884, 56449, 49687, 46339]),
  (2581611, [58099, 9117, 72588, 84725, 62407, 83312, 53539, 60970, 72842, 104761, 32582, 105126, 98322, 67601, 76969, 66182, 57337, 57013, 62234, 70823, 46727, 36590, 82285, 46851, 67768, 73964, 52694, 42119, 89398, 108674, 50203, 87715, 63271, 14221, 39727, 74624, 44783, 70494, 76044, 56910]),
  (2463844, [55940, 88558, 88860, 74290, 84576, 34862, 68270, 78533, 64407, 61786, 15818, 39311, 50786, 69107, 29522, 58721, 38680, 70032, 57706, 80422, 107793, 63055, 88517, 82295, 65396, 11268, 57381, 28719, 73345, 76268, 78148, 48607, 73919, 60712, 59866, 73003, 16476, 51124, 45855, 91910]),
  (2607741, [101470, 81820, 74094, 54255, 40741, 69619, 66912, 65058, 92730, 59054, 31993, 54779, 54358, 56131, 78353, 93024, 85159, 22981, 113748, 69552, 31375, 63477, 84580, 52854, 38840, 63689, 51902, 89162, 43940, 37038, 80005, 59219, 54419, 46872, 103239, 52021, 51546, 58095, 96269, 83368])
]
private def row10 : MatrixRow := [
  (2395130, [63449, 52590, 58124, 40246, 50040, 76712, 58599, 90934, 52953, 51154, 71619, 74409, 63247, 38905, 64111, 60886, 48814, 59586, 68018, 54451, 64913, 59970, 62093, 62617, 66536, 47234, 57060, 42967, 63905, 54470, 50762, 56271, 57536, 63727, 64920, 60994, 68060, 63336, 58914, 69998]),
  (2633568, [58927, 61746, 84668, 73066, 74611, 42910, 100412, 54098, 48441, 75713, 83550, 87116, 64019, 63342, 75057, 39958, 71919, 13936, 62040, 70282, 83536, 54962, 35088, 112915, 40881, 57903, 95858, 70191, 58951, 71590, 42004, 37229, 87046, 58061, 91325, 68206, 89229, 44878, 82271, 45633]),
  (2433881, [33242, 107912, 53113, 91717, 36195, 51581, 43653, 39098, 63694, 90213, 81575, 54561, 58534, 56849, 41804, 66609, 29964, 31821, 76207, 53924, 61701, 105872, 31469, 31346, 66926, 75964, 87736, 18359, 75815, 46430, 71886, 67305, 40280, 56196, 52563, 83968, 57720, 78497, 89544, 72038]),
  (2532695, [62412, 23957, 68971, 79032, 64076, 76099, 44181, 64527, 83693, 78181, 43008, 98790, 101013, 66320, 64584, 65926, 70012, 56744, 48552, 85671, 29716, 45276, 76158, 56218, 41795, 59836, 52078, 46937, 91640, 96971, 46682, 110425, 51568, 0, 51886, 88419, 43984, 68278, 77640, 51439]),
  (2412174, [66698, 91433, 75256, 73112, 94503, 32863, 75022, 70494, 54291, 53492, 21993, 41610, 44986, 77531, 28567, 46573, 50238, 75312, 72127, 83255, 83388, 43323, 104572, 84125, 71909, 13279, 44377, 22506, 82660, 66656, 78473, 33698, 54225, 66182, 49459, 79247, 36352, 47500, 63838, 57049])
]
private def row11 : MatrixRow := [
  (2419381, [71285, 58791, 62820, 48165, 50595, 78524, 58989, 75172, 48102, 60455, 71536, 78442, 61221, 39649, 50520, 60218, 48975, 59934, 74637, 51999, 67973, 63109, 71942, 63662, 64951, 49201, 48816, 50495, 59210, 55885, 45489, 67525, 59096, 67280, 57843, 52040, 80683, 63885, 55641, 64626]),
  (2447712, [99788, 59492, 46849, 14641, 100879, 31929, 34507, 22779, 79383, 33030, 51685, 70675, 76297, 41625, 36849, 70587, 83509, 54076, 62748, 72018, 105447, 68572, 43065, 29907, 61489, 84828, 59489, 63941, 94820, 46737, 69814, 82901, 82617, 64902, 74093, 68759, 58563, 49985, 48091, 46346]),
  (2367758, [43764, 100613, 37106, 92896, 49817, 53388, 42711, 42563, 74269, 74507, 97244, 53142, 39391, 62644, 48022, 57173, 41486, 34840, 67078, 53855, 44873, 100585, 48094, 29099, 76081, 65572, 87318, 8499, 76971, 52531, 66798, 49015, 25215, 57007, 40537, 87156, 72069, 59449, 101366, 53014]),
  (2621610, [67152, 13992, 64809, 81120, 56863, 69827, 56191, 45525, 77157, 95029, 36353, 111239, 103411, 87133, 80154, 68362, 60899, 68606, 56295, 67924, 43719, 54547, 92702, 50982, 77316, 63363, 65201, 47456, 77914, 103914, 35387, 86218, 59729, 22144, 37845, 90266, 51792, 63255, 69569, 60250])
]
private def row12 : MatrixRow := [
  (2354981, [61984, 50501, 52225, 58149, 53333, 75221, 57952, 79718, 55780, 41036, 70219, 70953, 47690, 54106, 54106, 76678, 55434, 51137, 76574, 52776, 67629, 50526, 55044, 63303, 53455, 51369, 45170, 51264, 68043, 60497, 49019, 64812, 50167, 72756, 50508, 49813, 68533, 56884, 67323, 63294]),
  (2470014, [63458, 50354, 87223, 91904, 37782, 37942, 79166, 47037, 43150, 55470, 58006, 80637, 66125, 85109, 55453, 38767, 60629, 21827, 67999, 48957, 86746, 37311, 52695, 113465, 59282, 80242, 84693, 65496, 31633, 51972, 20869, 42736, 94359, 60327, 82255, 91225, 92534, 46780, 67997, 30402]),
  (2410380, [18550, 49866, 71122, 65589, 73486, 61482, 81984, 24543, 76176, 48402, 81140, 59242, 52762, 52200, 79474, 52503, 25579, 84021, 57167, 70237, 43520, 65272, 80292, 70525, 100657, 107593, 21900, 70173, 65443, 35286, 55513, 69288, 48561, 81503, 81957, 47888, 58084, 6420, 35188, 79792])
]
private def row13 : MatrixRow := [
  (2348335, [60820, 63498, 55904, 46760, 55352, 62715, 72146, 75572, 54134, 61594, 64803, 62701, 68106, 50203, 46242, 55041, 57503, 68650, 77805, 56372, 58947, 47159, 51277, 60546, 52285, 69491, 42967, 44260, 66265, 49270, 38228, 65654, 57219, 64036, 54497, 46533, 66362, 55112, 63239, 79067]),
  (2462592, [40030, 54197, 88940, 87499, 40471, 11761, 91958, 59400, 50332, 54854, 69033, 90537, 68038, 73658, 82393, 31602, 45818, 36369, 56318, 65927, 70315, 40532, 29787, 81077, 47228, 55553, 77744, 66487, 45887, 64464, 48417, 32789, 95770, 58398, 94020, 62381, 98385, 62312, 91585, 40326])
]
private def row14 : MatrixRow := [
  (2438033, [64118, 54981, 59674, 41101, 47921, 67594, 73381, 87284, 53247, 64506, 62201, 67407, 62645, 50880, 59971, 60373, 59004, 62690, 68162, 67956, 75215, 44827, 60047, 57077, 60393, 68306, 57730, 45286, 65338, 52083, 45337, 68532, 48725, 73241, 50642, 50410, 72108, 71316, 62035, 74289])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private theorem packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 61360 (40 * (61360 * 61360))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 61360 (40 * (61360 * 61360)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private theorem packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 61360 (40 * (61360 * 61360))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 61360 (40 * (61360 * 61360)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private theorem packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 61360 (40 * (61360 * 61360))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 61360 (40 * (61360 * 61360)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x003bf77 : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x003bf77 : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x003bf77 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x003bf77 : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x003bf77 : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x003bf77 : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 61360 40 certificate certificateShape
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

end Mask03BF77

namespace Mask03BF7E

private def points : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 40000, 40000, 40000, 40000, 40000, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 20000, 20000, 20000, 20000, 20000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 10. -/
private def E7 : List Nat := [1, 2, 3, 5, 6, 16, 17]
private def I7 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (4, 12), (5, 13), (13, 0), (14, 1)]
private def A7 : List (List Int) := [
  [], [], [1001, -1444], [],
  [-410, -4579, -23032], [], [-15649, -9245], [],
  [-1457, 867], [], [-820, -3800, -20083], [3061, -15930, 10251],
  [-4707, -3001], [3845, -945], [], [],
  [], [3202, -16351, 10434], [-53, -859], [-7336, 2292],
  [], [], [], [],
  [], [], [], [-2214, 1334],
  [], [], [], [],
  [], [-971, 627], [], [],
  [], [], [], [],
  [-26, -2396, -11678], [2612, -14621, 9290], [], [],
  [], [], [], [],
  [-273, -409]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [16376, -6827, 15740], [], [17752, 15189, 1121, 19658],
  [], [], [], [],
  [4713, -8889, 3498, 24522], [16151, -6270, 15838], [], [21392, 12397, 9578, 11391],
  [], [], [], [27921, -9861],
  [3540, -8810, 3347, 26605], [-9520, -10692], [-10649, 14160], [],
  [], [], [], [],
  [], [-6779, -7415], [-11294, 14208], [21168, 15669, 4971, 18139],
  [], [], [], [],
  [], [], [2453, -5656, 2339, 19833], [14879, -6706, 14652],
  [], [], [], [],
  [], [21112, -7319], [1628, -10418, 4920, 25770], [20437, 15194, 4906, 17444],
  []]
private def w7 : List Nat := [45000, 73323, 119845, 109752, 92417, 91873, 103481, 0, 44856, 78360, 83380, 96540, 82701, 91664, 0, 0, 45000, 100675, 103491, 73204, 79541, 0, 0, 0, 45000, 67633, 98158, 94701, 0, 0, 0, 0, 45000, 95881, 80025, 0, 0, 0, 0, 0, 37892, 55809, 0, 0, 0, 0, 0, 0, 44987]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 4 = true := by decide
private theorem fast7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.fastRow E7 (SevenPointCertificate.resZ E7 A7 B7 w7)) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7 fast7

/-! Shift 11. -/
private def E8 : List Nat := [1, 2, 4, 5, 6, 9, 15, 16, 17]
private def I8 : List (Nat × Nat) := [(0, 10), (1, 11), (3, 8), (4, 13), (5, 14), (7, 12), (12, 0), (13, 1), (14, 2)]
private def A8 : List (List Int) := [
  [], [-1099, 310], [], [4506, -17702, -1768],
  [12146, 6930, -7689, 16189], [4325, -20476, -11348], [-4540, 1739], [2522, 841],
  [-601, 3643], [], [], [],
  [10677, 5567, -6792, 15057], [3670, 18804, 16128], [6579, -24705, -3212], [1366, 589],
  [31, -448], [-1599, -7893], [], [],
  [979, -285], [-5469, 3810], [4545, -22078, -12017], [3404, 17864, 15636],
  [-708, -1594], [], [-10648, 3655], [],
  [], [], [561, 189], [],
  [], [3649, -779], [918, -50, 1124], [600, -1587],
  [], [], [], [],
  [], [-223, -66], [239, 21, 318], [-479, 1777],
  [], [], [], [],
  [], [], [], [],
  [6928, -1675], [5555, -454, 6844], [], [],
  [], [], [], [],
  [1105, -7850, -3721], [2469, -9234, -994], [7132, 4488, -4590, 8552], [],
  [], [], [], [],
  [], [], [2672, 1390, -1590, 4005], [1861, 10417, 8873],
  [], [], [], [],
  [], [], [], [],
  [441, -664]]
private def B8 : List (List Int) := [
  [], [], [-2013, 3674, -5726, 28070], [],
  [], [], [-3126, -18919, 5380, 12776, -3049], [8838, -15730, -14574, 7705],
  [-22982, -5671, 15727], [-6180, -6552, -36256, 6517, 2772], [], [],
  [], [], [], [-1928, -19801, -7513, -13673],
  [-3443, -18413, 4018, 14250, -1712], [8355, -13177, -14140, 7029], [], [-4245, 7395, -3511, 26553],
  [], [], [], [],
  [-19836, -4866, 13265], [15710, -14950], [-1831, -25312, -9308, -13989], [-671, 4472],
  [-1319, -2785], [], [], [],
  [-5703, 4994, -29183, 7560, 4307], [], [], [],
  [-3417, -6147], [-460, 5912], [3440, 7609], [-4406, -9864, -27601, 2636, -266],
  [], [-3102, 5605, -5471, 30596], [], [],
  [], [-769, -1627], [5091, 12568], [-5043, -9387],
  [], [], [], [],
  [], [], [], [],
  [], [10828, -18415, -19146, 8845], [-18053, -5038, 14649], [-3412, -19408, 5482, 13838, -2669],
  [], [], [], [],
  [], [], [-3667, -22617, 6135, 16405, -3004], [9703, -17247, -17882, 8202],
  [-2128, -24363, -8910, -15075], [-5703, 523, -26275, 6389, 715], [], [],
  [], [], [], [-2199, -20642, -7691, -14785],
  [-3644, -20787, 5949, 14835, -2774], [11832, -11275], [-2451, 4500, -5315, 28547], [-3545, -7752, -26546, 2763, 2578],
  []]
private def w8 : List Nat := [45000, 47645, 78086, 102137, 91687, 91498, 90359, 89780, 78934, 0, 45000, 80495, 98632, 86881, 77607, 87928, 91338, 92117, 0, 0, 44947, 117778, 83886, 85561, 90192, 96484, 67343, 0, 0, 0, 44982, 75722, 70759, 74245, 77855, 84420, 0, 0, 0, 0, 45000, 69642, 91697, 80896, 84572, 0, 0, 0, 0, 0, 45000, 89151, 72222, 102747, 0, 0, 0, 0, 0, 0, 41164, 77155, 68265, 0, 0, 0, 0, 0, 0, 0, 43617, 70882, 0, 0, 0, 0, 0, 0, 0, 0, 44967]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 5 = true := by decide
private theorem fast8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.fastRow E8 (SevenPointCertificate.resZ E8 A8 B8 w8)) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8 fast8

/-! Shift 12. -/
private def E9 : List Nat := [1, 3, 4, 5, 8, 9, 15, 16, 17]
private def I9 : List (Nat × Nat) := [(0, 11), (2, 8), (3, 9), (4, 14), (6, 12), (7, 13), (12, 1), (13, 2), (14, 3)]
private def A9 : List (List Int) := [
  [76, 276], [], [], [12561, -15589, -14359],
  [24018, 987, -13902], [1462, -4876], [-6533, -2896], [],
  [-514, -947], [], [], [116, 251],
  [-20811, -12129, -563], [12854, -15312, -14635], [-9962, 10697, -6806, 9705], [391, 432],
  [491, 42], [-2929, -225], [], [],
  [], [20228, 981, -11902], [-10981, 11714, -7604, 10786], [-16285, -9453, -367],
  [-802, -80], [-4530, -330], [-1389, -464], [],
  [], [], [], [-925, 242],
  [], [522, -2905, 533], [-4426, -449], [],
  [], [], [], [],
  [], [], [], [605, -1213],
  [-1026, -3889, -792], [], [], [],
  [], [], [1282, -633], [3458, -6060],
  [-547, -3806, -360], [-1547, -235], [], [],
  [], [], [], [],
  [-1356, 1794], [8133, -9768, -9163], [-9333, 9938, -5949, 8629], [],
  [], [], [], [],
  [], [], [-2464, 2834, -1550, 2316], [-7276, -4327, -108],
  [], [], [], [],
  [], [], [], [],
  [8027, 430, -4877]]
private def B9 : List (List Int) := [
  [], [], [-12467, 21266, 5184, 15197], [],
  [], [], [5986, -9428, -5799, -28819], [9429, 14353],
  [-14989, 9117, 17263], [-11080, 21731, 2976, 12122], [], [],
  [], [], [], [13125, 2711, -15367, 800],
  [969, -9462, -12671, 7857, -16793], [4448, -7604, -4419, -23284], [], [-14376, 14187, 28795, -15674, 1646],
  [], [], [], [],
  [-17743, 10776, 20468], [16806, 4004, -18118, 2770], [1571, -8207, -11461, 7481, -16679], [752, 7563],
  [13427, 2131], [1110, 2929], [], [-13033, 23293, 4811, 15534],
  [-8405, 8186, 22847, -14613, 9429], [], [], [],
  [9868, 1870], [9649, -6088], [390, 3781], [],
  [], [], [], [],
  [], [], [637, 2088], [8201, -5407],
  [], [-11429, 11357, 21196, -10571, -2803], [], [],
  [], [], [], [],
  [], [7744, 11826], [584, -10946, -13718, 8863, -17393], [3832, -9117, -4304, -23487],
  [], [], [], [],
  [], [], [5945, -9519, -5962, -28153], [17763, 3928, -21319, 894],
  [712, -11702, -17099, 9375, -18483], [-11474, 11413, 20982, -10340, -2907], [], [],
  [], [], [], [460, -10285, -15510, 8069, -15343],
  [-12812, 8090, 15826], [19687, 4534, -22914, 1754], [-12587, 21370, 5302, 15345], [-8264, 8020, 20241, -12515, 7160],
  []]
private def w9 : List Nat := [44995, 82459, 76725, 86762, 76400, 118704, 68001, 105254, 89651, 0, 45000, 45721, 81731, 82797, 102050, 99163, 90249, 87603, 0, 0, 45000, 91919, 97677, 97440, 77473, 87247, 93125, 0, 0, 0, 45000, 71110, 71895, 109555, 71304, 87646, 0, 0, 0, 0, 45000, 78576, 85529, 80594, 95154, 0, 0, 0, 0, 0, 44897, 84166, 76285, 73063, 0, 0, 0, 0, 0, 0, 44746, 66847, 61277, 0, 0, 0, 0, 0, 0, 0, 43905, 78905, 0, 0, 0, 0, 0, 0, 0, 0, 40579]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private theorem fast9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.fastRow E9 (SevenPointCertificate.resZ E9 A9 B9 w9)) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9 fast9

/-! Shift 13. -/
private def E10 : List Nat := [2, 3, 4, 8, 9, 15, 16]
private def I10 : List (Nat × Nat) := [(1, 8), (2, 9), (3, 10), (6, 13), (7, 14), (12, 2), (13, 3)]
private def A10 : List (List Int) := [
  [], [], [-5974, -7585], [707, -3003],
  [10092, 9441, 17367], [], [1705, 11827], [],
  [4809, 3081], [], [10476, 9460, 17623], [-7361, -20913, -57],
  [-122, -845], [-138, -2610], [], [],
  [], [-9517, -22397, -142], [], [-1936, -20399],
  [], [], [], [],
  [], [], [], [-1884, 789],
  [], [], [], [],
  [], [-6440, 2563], [], [],
  [], [], [], [],
  [-203, 28], [8227, 7746, 13919], [], [],
  [], [], [], [],
  [-4178, -10840, -60]]
private def B10 : List (List Int) := [
  [], [], [], [],
  [], [-655, -17210, -19176, -14402], [-11185, -23868], [13097, 12807, -17189, 12178],
  [], [], [], [],
  [20233, 11081, -3608], [-86, -15114, -15528, -12272], [], [19591, 13653, -12529, 16858],
  [], [], [], [],
  [20057, 11126, -4105], [-13453, 8106], [6055, -785], [],
  [], [], [], [],
  [], [-12578, 7986], [12048, -1570], [17266, 13988, -15821, 15418],
  [], [], [], [],
  [], [], [76, -16929, -15926, -14132], [-8926, -19182],
  [], [], [], [],
  [], [19246, 10555, -3405], [-830, -12390, -14467, -10639], [17625, 14107, -15771, 15844],
  []]
private def w10 : List Nat := [45000, 81034, 115338, 107189, 95368, 76412, 78120, 0, 43368, 69431, 92643, 84323, 92703, 88650, 0, 0, 45000, 90387, 112619, 99006, 92853, 0, 0, 0, 45000, 70910, 83002, 95119, 0, 0, 0, 0, 45000, 95215, 96165, 0, 0, 0, 0, 0, 44997, 53457, 0, 0, 0, 0, 0, 0, 38250]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 4 = true := by decide
private theorem fast10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.fastRow E10 (SevenPointCertificate.resZ E10 A10 B10 w10)) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10 fast10

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 3, 4, 6, 8, 15, 17]
private def I11 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (3, 11), (5, 12), (6, 14), (12, 3), (14, 0)]
private def A11 : List (List Int) := [
  [-3371, -627], [155, 252], [3463, -1321], [512, 1647],
  [-10785, -20932, 6792], [15146, -133, 19272], [279, 836], [-776, -1890],
  [], [4019, -1537], [168, 522], [3938, -589],
  [], [16477, 12089, 2065], [], [16295, -12724],
  [], [], [-866, -283], [-2180, -1135],
  [12620, -654, 15625], [], [-4915, -9170], [],
  [], [], [], [775, 4346],
  [20012, 14566, 2757], [-9911, -19126, 6253], [2520, -1991], [897, 812],
  [], [], [], [],
  [], [], [], [3965, 2840],
  [], [], [], [],
  [], [], [434, 135], [],
  [], [], [], [],
  [], [], [10047, 6778, 1067], [-7131, -14792, 4218],
  [], [], [], [],
  [], [], [], [7264, -112, 9114]]
private def B11 : List (List Int) := [
  [], [], [], [9886, 2048, -3404, -25473, 11141],
  [], [], [16498, 13740, -18467], [-19561, -1551, -8021, 10226],
  [4448, 26991, -10718], [], [], [],
  [], [], [-9361, -16038, -11421], [],
  [9322, 1859, -1440, -22787, 9931], [4208, 24936, -8609], [], [],
  [], [], [], [13063, 12291, -14571],
  [], [9205, 1553, -2168, -22855, 10325], [5092, 27650, -10725], [],
  [], [], [-19935, -1625, -8225, 10346], [-11279, -20716, -14248],
  [-1068, 13041], [14639, 8300], [], [-8660, 710],
  [], [], [], [],
  [-8168, 450], [], [-1374, 17495], [10539, 6010],
  [11588, 2047, -1937, -28048, 12515], [], [], [],
  [], [], [], [],
  [-17069, -836, -7291, 9247], [-9955, -19292, -12933], [], [],
  [], [], [], [],
  [14734, 10721, -16581], [-17935, -1027, -7537, 9920], [11712, 2265, -3441, -29702, 13113], []]
private def w11 : List Nat := [44411, 76836, 83797, 75525, 81409, 86611, 79860, 92093, 0, 44073, 84303, 83166, 105840, 98903, 96235, 98626, 0, 0, 44958, 74423, 99807, 104601, 114587, 93298, 0, 0, 0, 44025, 85211, 87483, 90745, 81957, 0, 0, 0, 0, 45000, 65723, 98464, 88462, 0, 0, 0, 0, 0, 45000, 88061, 96103, 0, 0, 0, 0, 0, 0, 37598, 45212, 0, 0, 0, 0, 0, 0, 0, 38207]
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
  (2733774, [68702, 49485, 63819, 56301, 70777, 72124, 61281, 54006, 56727, 92868, 72178, 71524, 71919, 56039, 67999, 63531, 68812, 65524, 60563, 63392, 86961, 73888, 87718, 66895, 67567, 59677, 61197, 80373, 72798, 60326, 70874, 70091, 67467, 62771, 70655, 67035, 84733, 52682, 73771, 88724]),
  (2841635, [71751, 69168, 63880, 82191, 37364, 78236, 87288, 90503, 85144, 65298, 109790, 111559, 64991, 60310, 78140, 26598, 81117, 45694, 58235, 52414, 80683, 108998, 34124, 93903, 49384, 94104, 56890, 48154, 87722, 84495, 59891, 76746, 61743, 93496, 53474, 86141, 99568, 44905, 67346, 40197]),
  (2973297, [40817, 84289, 61643, 51664, 67527, 81131, 66552, 73662, 84270, 87795, 97293, 89056, 81791, 129966, 26279, 88554, 49085, 102236, 43881, 94253, 64183, 73778, 61493, 65570, 76904, 55530, 68260, 75447, 81907, 90406, 75407, 42577, 109256, 91705, 108122, 81513, 47345, 54905, 72162, 75083]),
  (2961440, [51645, 110521, 87344, 52666, 46303, 75474, 72385, 64995, 80811, 85883, 85140, 87322, 62231, 105881, 23126, 87522, 53474, 87714, 28525, 90488, 72519, 64216, 94980, 70947, 88433, 66718, 77556, 68020, 93196, 112275, 61391, 49163, 102101, 75774, 87220, 77269, 39140, 65542, 72104, 83426]),
  (2513952, [82911, 76718, 72110, 31138, 80732, 89351, 63988, 55451, 69656, 59521, 79639, 45039, 100623, 9787, 70094, 78989, 55625, 63054, 89019, 67114, 49087, 67989, 37600, 34530, 56325, 75393, 74738, 54324, 103423, 72249, 74250, 49271, 50122, 47235, 89101, 88218, 32326, 39127, 30417, 47668]),
  (2496159, [43750, 62455, 60976, 59999, 72615, 55587, 45033, 102923, 48441, 75330, 36567, 96874, 73274, 60138, 49311, 42993, 90755, 71029, 82087, 88466, 70385, 59410, 76341, 46315, 121517, 74035, 70771, 29169, 56689, 18171, 62603, 46884, 72821, 84492, 40951, 32782, 57292, 57192, 68287, 31449]),
  (2647685, [71465, 53091, 54215, 73815, 87364, 92705, 77377, 27306, 44301, 10415, 68911, 82783, 23323, 53836, 73184, 100832, 55914, 76361, 48800, 72271, 70951, 55997, 78106, 56619, 86295, 77302, 37891, 71759, 82496, 80045, 66026, 60519, 56736, 106138, 18075, 82216, 60992, 104148, 68470, 78635]),
  (2713426, [58253, 74511, 83210, 30485, 87582, 68365, 74483, 73680, 109284, 89266, 42169, 80074, 48420, 68042, 130969, 109936, 96811, 80990, 41256, 68931, 63509, 86686, 51279, 58101, 26535, 66810, 72711, 73961, 37712, 67697, 29328, 64696, 59932, 59367, 65505, 37064, 55942, 73547, 87689, 58638]),
  (2832439, [74452, 65794, 27630, 102788, 59858, 23301, 62728, 85065, 100497, 71598, 49198, 73044, 74436, 60306, 93798, 88418, 32534, 58446, 70145, 57555, 44716, 42646, 100543, 73916, 84472, 58069, 75891, 71844, 99669, 97680, 103505, 78630, 41878, 79545, 96225, 51144, 76466, 66679, 105037, 52293]),
  (2768447, [83854, 28001, 77952, 72895, 86719, 72424, 71635, 54949, 34112, 48287, 71403, 23816, 99665, 111133, 83191, 38584, 113424, 64902, 53249, 68877, 46479, 51752, 95090, 123473, 64214, 91779, 65194, 32219, 68430, 78074, 69162, 65414, 66008, 71177, 98618, 56579, 51075, 82795, 63403, 68440]),
  (2537007, [79080, 72230, 91496, 74352, 94830, 17443, 43944, 77952, 58924, 88402, 69108, 49628, 58856, 74473, 54114, 45166, 40826, 103562, 52311, 26638, 44924, 42604, 32394, 72973, 58982, 59581, 69033, 71707, 48880, 80331, 75887, 109340, 84045, 65012, 15886, 93142, 61043, 50752, 46840, 80316]),
  (2709145, [66905, 58825, 70408, 137495, 55868, 58540, 80597, 64507, 93039, 75658, 68883, 42022, 50075, 55317, 13024, 90012, 86068, 67016, 76547, 76668, 76544, 96333, 60780, 65621, 49219, 103460, 60732, 107705, 56451, 33848, 71142, 74173, 63056, 51401, 83719, 30633, 53275, 77520, 32030, 74029]),
  (2604319, [78220, 76142, 101132, 82962, 69443, 12631, 44725, 74094, 48613, 83245, 62944, 59800, 57857, 78837, 76454, 60421, 51575, 89512, 63598, 36724, 43215, 31884, 30456, 68653, 58263, 50688, 72299, 65758, 54076, 61447, 59441, 113582, 93404, 79842, 41035, 109923, 65065, 46642, 50199, 99518]),
  (2766668, [80050, 50586, 93442, 63415, 100600, 74644, 74190, 63775, 38722, 25494, 52437, 36494, 95056, 118578, 69930, 36240, 103982, 57946, 47647, 51340, 61264, 77293, 98395, 100652, 53221, 71673, 68071, 27298, 78592, 71465, 65476, 80630, 54428, 56821, 118026, 65098, 69555, 86592, 59068, 68482]),
  (2934622, [81892, 60224, 40181, 103660, 63710, 27797, 54969, 84963, 102811, 70429, 54771, 71456, 75518, 65934, 99280, 106630, 40028, 68867, 103506, 50074, 57774, 63761, 99235, 78779, 75561, 54108, 78398, 58252, 104446, 94132, 117909, 61541, 50921, 66982, 81876, 59334, 82236, 68745, 100246, 53686])
]
private def row1 : MatrixRow := [
  (2803554, [78338, 48604, 66408, 62989, 69285, 73779, 74224, 62580, 59761, 90018, 69080, 92417, 83601, 59995, 76538, 69137, 67300, 67373, 66269, 70784, 74245, 65026, 86708, 62605, 74856, 65791, 52354, 71126, 65434, 61367, 65784, 73423, 90668, 57026, 75594, 63682, 77732, 61073, 68922, 81658]),
  (2830671, [61357, 85192, 62307, 84881, 52357, 76836, 84499, 86993, 72321, 83502, 116077, 103322, 54193, 55367, 80623, 13848, 76358, 28326, 54816, 36965, 72316, 92453, 40728, 90526, 83079, 90586, 40703, 76983, 99404, 99065, 44437, 63900, 64961, 102394, 69586, 68311, 67033, 74712, 77312, 42042]),
  (3039441, [44108, 90115, 75450, 52827, 63992, 82073, 59646, 83008, 91373, 87847, 96977, 74899, 75941, 104569, 29558, 82353, 59364, 102295, 40682, 99065, 83264, 60681, 78378, 71476, 71970, 60254, 94778, 89948, 79619, 102304, 85284, 31343, 99178, 100024, 89257, 88944, 43722, 54775, 68349, 89751]),
  (2710683, [64515, 78694, 61608, 38804, 96860, 59682, 75245, 80509, 96336, 86330, 54333, 73964, 57266, 75200, 124076, 94945, 79733, 93560, 50949, 69157, 56467, 107151, 46808, 67449, 41447, 67291, 65156, 65668, 20313, 55692, 40073, 64264, 52838, 83137, 70040, 33569, 33924, 65557, 94820, 67253]),
  (2532042, [79311, 93353, 57571, 31981, 70917, 85077, 59155, 51685, 76634, 47819, 69572, 38857, 86541, 6442, 83278, 75721, 62728, 63334, 87802, 71938, 42276, 60934, 50420, 46650, 81545, 79205, 76572, 52409, 107853, 73129, 53361, 51061, 63862, 35780, 95890, 81042, 39625, 45741, 23444, 71527]),
  (2808278, [51858, 92535, 61049, 53181, 20408, 86182, 75860, 81100, 48468, 73542, 70837, 59697, 73249, 51269, 53868, 75339, 91544, 91530, 105982, 103022, 73668, 53609, 62314, 83192, 56688, 26371, 48625, 74038, 35798, 81335, 79648, 113160, 39512, 52105, 71819, 98086, 82819, 103130, 87479, 64362]),
  (2567936, [58400, 35454, 56594, 66725, 85324, 89389, 78240, 17568, 52188, 0, 64648, 92366, 38160, 51341, 56344, 93900, 51591, 96940, 67009, 48937, 67227, 63548, 73117, 46379, 61358, 69307, 45097, 81335, 72901, 81163, 68118, 70631, 71224, 96128, 29920, 77214, 57358, 101775, 72607, 60411]),
  (2586692, [78391, 92844, 62370, 77866, 78404, 77683, 77402, 49038, 61934, 48110, 113950, 54165, 76175, 80321, 69767, 49805, 40270, 8993, 78840, 78510, 50125, 60550, 79802, 65888, 53918, 38093, 111018, 89510, 22329, 44241, 65340, 28877, 85492, 45126, 35818, 57594, 78812, 68643, 88299, 62379]),
  (2888005, [77621, 61338, 34268, 100548, 78043, 31659, 42095, 82245, 106594, 70069, 47623, 81067, 68543, 69928, 95566, 100744, 31105, 62604, 87029, 61183, 51939, 47844, 107893, 96322, 72901, 55515, 82096, 68566, 114958, 82738, 101905, 75833, 36859, 64436, 71220, 59049, 88873, 74317, 95635, 49234]),
  (2749420, [90207, 44449, 76207, 63723, 76423, 63364, 55588, 64440, 61674, 38926, 59747, 18848, 83774, 111024, 74083, 39706, 131630, 54420, 65556, 59197, 52801, 60755, 96277, 103457, 49025, 71870, 44790, 21894, 66471, 78391, 81077, 58785, 85057, 81145, 100444, 67962, 71857, 85066, 66369, 72941]),
  (2559117, [70198, 70276, 105386, 84373, 63283, 35022, 41192, 87872, 47535, 81205, 64854, 40073, 85153, 92383, 67709, 76132, 49918, 77888, 46711, 37501, 51108, 27937, 25068, 55680, 73340, 92670, 50343, 55523, 69405, 62634, 45029, 83719, 70411, 52443, 17003, 98352, 80435, 47206, 74299, 101848]),
  (2755547, [68519, 56269, 78628, 117784, 71009, 73386, 59097, 65779, 79044, 70725, 66367, 60369, 70431, 70631, 12253, 88044, 61940, 56952, 68611, 90907, 62451, 89164, 39695, 68272, 52973, 95446, 75788, 92967, 65870, 36512, 66942, 97553, 54858, 64559, 103792, 13870, 88757, 93530, 21611, 84192]),
  (2565516, [59649, 65020, 94262, 91372, 72540, 26821, 60422, 83459, 38586, 91576, 52230, 39086, 80377, 88146, 79211, 61259, 29876, 98007, 38212, 30313, 55803, 52391, 18085, 73160, 79205, 74346, 60280, 66690, 62206, 85788, 54289, 82378, 86513, 39653, 24286, 97241, 66526, 61428, 59518, 85306]),
  (2805032, [83238, 44181, 93332, 75727, 91913, 67857, 61903, 56532, 42481, 40434, 59677, 20140, 77889, 95294, 88533, 42097, 127985, 68734, 56514, 75920, 59353, 52121, 104756, 122152, 49220, 96786, 57708, 43168, 57511, 87093, 84308, 56377, 74348, 75330, 102466, 62297, 58928, 61029, 69508, 60192])
]
private def row2 : MatrixRow := [
  (2752349, [84403, 56359, 64666, 58357, 81401, 75558, 63356, 58528, 57943, 87710, 69818, 80047, 69555, 58028, 65913, 62208, 75204, 62374, 73441, 72133, 82907, 49084, 71492, 71239, 67841, 61939, 60541, 87387, 66938, 81180, 74079, 59825, 65410, 55609, 67313, 61320, 67769, 62263, 68227, 92984]),
  (2757577, [66740, 97993, 59966, 77762, 63896, 44816, 75364, 70251, 56508, 83899, 90470, 88497, 58721, 60474, 79170, 15863, 91557, 24036, 57608, 63112, 69512, 122507, 41286, 63740, 55991, 62206, 47578, 75869, 100441, 95087, 51701, 63692, 50928, 120170, 57084, 66774, 99895, 61409, 67251, 57753]),
  (2612910, [59101, 50906, 39756, 60334, 70846, 92105, 82197, 34397, 34584, 9517, 58876, 75792, 34905, 42990, 65110, 90811, 55639, 91438, 43486, 50242, 51495, 56200, 83873, 50321, 80089, 101114, 69967, 74494, 70256, 75895, 56185, 62344, 67102, 105623, 39562, 75510, 68318, 113786, 80453, 87291]),
  (2862124, [67047, 80901, 94898, 35757, 91681, 77363, 75320, 80527, 108781, 80994, 59964, 76543, 48608, 73140, 139533, 89742, 93646, 92330, 27348, 77684, 66128, 100460, 53881, 47906, 44924, 67649, 78625, 69623, 35944, 58773, 74311, 72148, 50982, 60693, 70083, 38805, 53865, 77986, 89266, 78265]),
  (2566716, [50518, 44745, 91891, 59829, 66336, 48637, 53022, 91069, 51018, 81266, 51525, 85127, 71986, 63134, 49952, 61357, 93006, 84367, 91642, 72203, 91807, 63971, 82001, 38946, 133685, 54868, 69700, 40109, 65402, 12912, 66092, 43367, 51527, 81568, 39605, 44475, 58039, 64453, 66123, 35436]),
  (2871962, [48964, 88987, 58699, 44645, 39201, 87986, 83155, 96734, 70156, 69169, 76460, 36741, 88403, 42240, 48518, 65547, 74049, 96161, 108446, 114415, 63260, 67020, 77027, 94630, 76770, 48135, 37354, 65424, 37675, 77306, 51258, 115701, 43119, 64378, 58957, 91771, 91305, 97146, 100141, 74909]),
  (2709055, [77250, 61006, 49076, 111078, 51080, 47599, 50131, 48223, 67316, 78739, 56019, 52727, 59095, 80274, 39619, 102090, 79122, 52065, 83006, 95299, 72081, 89749, 42807, 72556, 53992, 104186, 68021, 123498, 69337, 31147, 76307, 95328, 73647, 65631, 76026, 40645, 50918, 92688, 16255, 53422]),
  (2548112, [74074, 74860, 71995, 90589, 47672, 68921, 81896, 68329, 66312, 39132, 105624, 56292, 61896, 72966, 78337, 64215, 44032, 13826, 80085, 75809, 61475, 69321, 90812, 58597, 38422, 31208, 104828, 72836, 26291, 48656, 50901, 24295, 102390, 35143, 50175, 61267, 69289, 68862, 83808, 62674]),
  (2803640, [58403, 58999, 33781, 99248, 71442, 28897, 66705, 86430, 95765, 70328, 60536, 87848, 63613, 67069, 87444, 94623, 26517, 57941, 91202, 57733, 30393, 39383, 107440, 84496, 60995, 69321, 88126, 50708, 106602, 87360, 110074, 75918, 27224, 62898, 78765, 46774, 85660, 63873, 96408, 66698]),
  (2788034, [83026, 30353, 84882, 74547, 96380, 67460, 59078, 55245, 49647, 42115, 65357, 24176, 96387, 103645, 77369, 47770, 120990, 63093, 52068, 63601, 59348, 70853, 101041, 119142, 56378, 74661, 56901, 24406, 71073, 86524, 80839, 76406, 86646, 64759, 91113, 65014, 57636, 77613, 61166, 49326]),
  (2648565, [69397, 88840, 74501, 82768, 68871, 84138, 95801, 53663, 55846, 49231, 86339, 58547, 98041, 90665, 78220, 57559, 32444, 10933, 83543, 69346, 55416, 69598, 75582, 70738, 56599, 35884, 107471, 91255, 36252, 36476, 58833, 37404, 108525, 30422, 32662, 62099, 78553, 71229, 98336, 46538]),
  (2824668, [69784, 70712, 66136, 121353, 61579, 44856, 76339, 41813, 109441, 64153, 62551, 38665, 60086, 65261, 26558, 90444, 87481, 56652, 72789, 81417, 91933, 85781, 52472, 74949, 75199, 120682, 53985, 117971, 53427, 33383, 77487, 84377, 65230, 62024, 102416, 50874, 62394, 76134, 40280, 75600]),
  (2552931, [96807, 88571, 88625, 69682, 57604, 27983, 44754, 82264, 40433, 88820, 80643, 51380, 54913, 85584, 68293, 69216, 47688, 102604, 56020, 18613, 48682, 34835, 41610, 56442, 54482, 72595, 64602, 49827, 52371, 67227, 70157, 107561, 98546, 62235, 24125, 86389, 77015, 37002, 48270, 78461])
]
private def row3 : MatrixRow := [
  (2700298, [74295, 49508, 61374, 58437, 72030, 74081, 67824, 63387, 67726, 83133, 64268, 82063, 70368, 51843, 68846, 52780, 56503, 68060, 54366, 60908, 84291, 71348, 75729, 77205, 69862, 62671, 53887, 73174, 69058, 57500, 70466, 61944, 76964, 46508, 77920, 73125, 78887, 61001, 69919, 87039]),
  (2861250, [49383, 89728, 67000, 38440, 31274, 89685, 78885, 98952, 64895, 63678, 76138, 45277, 76712, 53159, 67450, 76219, 76557, 84698, 110810, 102558, 83718, 72157, 79635, 95962, 68182, 26746, 37865, 73950, 43938, 79724, 85046, 107713, 31016, 60310, 52136, 86914, 89930, 101793, 61689, 81328]),
  (2614650, [46110, 37808, 42781, 77297, 67957, 98644, 63715, 22653, 46358, 9533, 61345, 78084, 51231, 42590, 66392, 104244, 61316, 84775, 43920, 49483, 71069, 74319, 83544, 38712, 68846, 89742, 59128, 69679, 66653, 77650, 65414, 75996, 74058, 104181, 29359, 88539, 74530, 97900, 77769, 71326]),
  (2536164, [87630, 92499, 52771, 40738, 77365, 93200, 65657, 71481, 77766, 57781, 75377, 50340, 78340, 3955, 69862, 69862, 67395, 53593, 89627, 73821, 31566, 55840, 48951, 41271, 65338, 75536, 71164, 43470, 98105, 62679, 66796, 57927, 66034, 58773, 96197, 94791, 12131, 48853, 34416, 57266]),
  (2501569, [46187, 59267, 71739, 41691, 61225, 51090, 53990, 88446, 62101, 64775, 38945, 98432, 88997, 58787, 47009, 48121, 96080, 66676, 66136, 72213, 98831, 40240, 78649, 52347, 125173, 73425, 84437, 46713, 58150, 35514, 80077, 51811, 56235, 85415, 33723, 27515, 58567, 60690, 50709, 21441]),
  (2548775, [62075, 78850, 89469, 80789, 83475, 19146, 67496, 93115, 56203, 85824, 48381, 37726, 83375, 94084, 62353, 52602, 43121, 89996, 62249, 22644, 39085, 47149, 26859, 62299, 63758, 66767, 54157, 50665, 57935, 78040, 61146, 85879, 89849, 59980, 17892, 96813, 76080, 58393, 45893, 97163]),
  (2807929, [74382, 64687, 82132, 124966, 67317, 81408, 74099, 61388, 89119, 80342, 72801, 52958, 67877, 55411, 12870, 102976, 69674, 65693, 65889, 80206, 63680, 81180, 50020, 79024, 56152, 110577, 54367, 103445, 63630, 33896, 66362, 99294, 72054, 66942, 88127, 17793, 84664, 68094, 38243, 64190]),
  (2640220, [82772, 94666, 63903, 91964, 66764, 77954, 76703, 53054, 65390, 33742, 109235, 52874, 82505, 92714, 79895, 58560, 44972, 13298, 80759, 80103, 61690, 61811, 85419, 61287, 57105, 37173, 98939, 94087, 25472, 42051, 60639, 35202, 95556, 35534, 36852, 61791, 77373, 59456, 91598, 59358]),
  (2853596, [61353, 55018, 49199, 107537, 73634, 34720, 73276, 79402, 83802, 77060, 62707, 78112, 61059, 60672, 87945, 105446, 40549, 56868, 93827, 48070, 41564, 44966, 84173, 82306, 80462, 46336, 79164, 62314, 103530, 90970, 106112, 72684, 45058, 68468, 95287, 49049, 75270, 50047, 124323, 61257]),
  (2874665, [68480, 48696, 45741, 96301, 63553, 33095, 68314, 83278, 99963, 73398, 50705, 85397, 63275, 67932, 93061, 86267, 33927, 63851, 94811, 57312, 28250, 49103, 99314, 80758, 77775, 71944, 95405, 62029, 101301, 92974, 109480, 63834, 34544, 67695, 86853, 56723, 84329, 62325, 106569, 66103]),
  (2577161, [99675, 80728, 63411, 74501, 57991, 80168, 63064, 44197, 56264, 49315, 105244, 56557, 39069, 97932, 61552, 57284, 49053, 29733, 91440, 72526, 58533, 74077, 66459, 58292, 71840, 43013, 116167, 76476, 19683, 47494, 48109, 44740, 87186, 27036, 49877, 69366, 87790, 62183, 93612, 45524]),
  (2821373, [71793, 68912, 81013, 120636, 52804, 84318, 77640, 62724, 93924, 94792, 69209, 40953, 57646, 62828, 21443, 80373, 74583, 72683, 71688, 72334, 71692, 87996, 63521, 73765, 48179, 111827, 71783, 106795, 75899, 27886, 69578, 87762, 51871, 62050, 80716, 18635, 68958, 96318, 32872, 80974])
]
private def row4 : MatrixRow := [
  (2774381, [81796, 49998, 61881, 61901, 80771, 74533, 73644, 65558, 59834, 88300, 54982, 82526, 80813, 69240, 67607, 69958, 64486, 54943, 62175, 72724, 79795, 64095, 82461, 60690, 72728, 70631, 61174, 76320, 59341, 70842, 54554, 73450, 63809, 63065, 76388, 77981, 85750, 53905, 64427, 85305]),
  (2985413, [80357, 84230, 71228, 87205, 47852, 51529, 94014, 91014, 57107, 58646, 110137, 93517, 61364, 58660, 103684, 23241, 81367, 42210, 74553, 61398, 101740, 101822, 45381, 67485, 78913, 90988, 71137, 78132, 104135, 98229, 43405, 81166, 75691, 102239, 72308, 62075, 80459, 63223, 71711, 61861]),
  (3039133, [54438, 88285, 67330, 54020, 60317, 85330, 61519, 68362, 88298, 72067, 83910, 94468, 75722, 127280, 25555, 82362, 54603, 121423, 64757, 87537, 81676, 90216, 90042, 74378, 74148, 65295, 93024, 75170, 90463, 97474, 72574, 61173, 95036, 74174, 79967, 82281, 40431, 46579, 58538, 78911]),
  (2946526, [62799, 73170, 76428, 95789, 60951, 60937, 86002, 90459, 87258, 58361, 97677, 98855, 65376, 68369, 94507, 13725, 81513, 49059, 93508, 52265, 81764, 100958, 34030, 71816, 73204, 86711, 55360, 72639, 98260, 93097, 25944, 61888, 71553, 108957, 69391, 78258, 95818, 70173, 64797, 64900]),
  (2498788, [58256, 67307, 76343, 56949, 69868, 56156, 23879, 77301, 50816, 68611, 40779, 84296, 46070, 59009, 34959, 37228, 92116, 81055, 75606, 76696, 96182, 60623, 75529, 45441, 124183, 54095, 103853, 46776, 51476, 35461, 58803, 62801, 54552, 71503, 58680, 45814, 70701, 60941, 73424, 14650]),
  (2781455, [51615, 91157, 71793, 57643, 8877, 73379, 93235, 61549, 58932, 77256, 53265, 55803, 77298, 42862, 57933, 63616, 70285, 84769, 108348, 100012, 78006, 66671, 67778, 99391, 63854, 32763, 47975, 55963, 42407, 71056, 69105, 106601, 39722, 64963, 69990, 97808, 74461, 102439, 89102, 81773]),
  (2657229, [51898, 62461, 55571, 66584, 88826, 90845, 91501, 41991, 26890, 2721, 55574, 101790, 49586, 56695, 57972, 105082, 59221, 74334, 39916, 47501, 62507, 65572, 74281, 52981, 54334, 77641, 56765, 61346, 79440, 55312, 71807, 75399, 76135, 102016, 48770, 89877, 68721, 115389, 70455, 71522]),
  (2795612, [58290, 76592, 81232, 43031, 95414, 63481, 75819, 81715, 87427, 87760, 38571, 73735, 70367, 68870, 125899, 93060, 91530, 85806, 29878, 73908, 69740, 106153, 33467, 59399, 44829, 63941, 77535, 78556, 44986, 76179, 58613, 66388, 72188, 41063, 60867, 37729, 40681, 91267, 98906, 70740]),
  (2772977, [85941, 36852, 85056, 74509, 89627, 60184, 60798, 49679, 30489, 55467, 72799, 22729, 80261, 108768, 85562, 42859, 115680, 75812, 58766, 74676, 62282, 59290, 90750, 118828, 69263, 78741, 44125, 31762, 81159, 80077, 74925, 50824, 76221, 52455, 102641, 65291, 59453, 88766, 66211, 53399]),
  (2542593, [63865, 95710, 78860, 79843, 74467, 21893, 63100, 81369, 74351, 81070, 54014, 40199, 52074, 84787, 68555, 42969, 59801, 86923, 53189, 27747, 51133, 11677, 42005, 72794, 59950, 65608, 59910, 69400, 58382, 57002, 70757, 91230, 90835, 68192, 19400, 111441, 70708, 36247, 51635, 99501]),
  (2707411, [73442, 62349, 64818, 128821, 61094, 77203, 63032, 59861, 92361, 75685, 59521, 40248, 66704, 63589, 16502, 94033, 72018, 65114, 66382, 87146, 70355, 73670, 37425, 67245, 41885, 96834, 70444, 100973, 60710, 54019, 70071, 86554, 59586, 75324, 81174, 14512, 86660, 80673, 24380, 64994])
]
private def row5 : MatrixRow := [
  (2728469, [76033, 49515, 55781, 71194, 79399, 79646, 78600, 64527, 57791, 92602, 60726, 82096, 61294, 71629, 71433, 63022, 60924, 61313, 67877, 64380, 81764, 65097, 79070, 57683, 73829, 59154, 59409, 66735, 56894, 77608, 65711, 71571, 66090, 52684, 80225, 72168, 77491, 58821, 54070, 82613]),
  (2881011, [46514, 79113, 78183, 59913, 49396, 69393, 70072, 68119, 93861, 63771, 73037, 92492, 80798, 114972, 20577, 69691, 53873, 111387, 57627, 86252, 61232, 90281, 91798, 70386, 70497, 52649, 75801, 85292, 75021, 104546, 51920, 37962, 91269, 87336, 83771, 85232, 30242, 40389, 66979, 89367]),
  (2959768, [52002, 88282, 73784, 55870, 54419, 85776, 64675, 77198, 70447, 73444, 69105, 80366, 72080, 122088, 28520, 84178, 54091, 94088, 49986, 102153, 63112, 89352, 86155, 75692, 76559, 73933, 97601, 79372, 82990, 109577, 66975, 47079, 81158, 89433, 74040, 81141, 32823, 32585, 71272, 96367]),
  (2641646, [80042, 90466, 70781, 52638, 78506, 107025, 66676, 47484, 85909, 58119, 51766, 47514, 88923, 13624, 86524, 68948, 66989, 74963, 96917, 65489, 46654, 52822, 35981, 59292, 70865, 52619, 84368, 61202, 118220, 55834, 55454, 42956, 59178, 59021, 95920, 88691, 50289, 40376, 37483, 75118]),
  (2534450, [41952, 71768, 94100, 63777, 78097, 59826, 43251, 89792, 47964, 60015, 38414, 106971, 73303, 63259, 41171, 62168, 91624, 64937, 74565, 74702, 86434, 43940, 64584, 52548, 115018, 48385, 82413, 30781, 56184, 36672, 64713, 58059, 56036, 87909, 64001, 37305, 66319, 58860, 59565, 23068]),
  (2878936, [49369, 87211, 68237, 50514, 36447, 77203, 92021, 89896, 43879, 83692, 59484, 38853, 97853, 34135, 57212, 75342, 59780, 83703, 101328, 105033, 81543, 74570, 56312, 99248, 73015, 46068, 50698, 65470, 35186, 95321, 84006, 94214, 52863, 66380, 67512, 90712, 84650, 108762, 94185, 67029]),
  (2591570, [60984, 47674, 45774, 72522, 74382, 76564, 78420, 25157, 41644, 6472, 51933, 79855, 29640, 54284, 70969, 82125, 50386, 84388, 47761, 58032, 71266, 60125, 63314, 50411, 76579, 86476, 40361, 80685, 68192, 60493, 82729, 57832, 67955, 106550, 58776, 97645, 55406, 110166, 82067, 75576]),
  (2846149, [68961, 64167, 54220, 94493, 69233, 33048, 42475, 87912, 94850, 72313, 64034, 83762, 51602, 61638, 79145, 93111, 41631, 66598, 88414, 48468, 29443, 54696, 109205, 87884, 75372, 64159, 70807, 75312, 103445, 90937, 109166, 62337, 28100, 55592, 84902, 53072, 94300, 63858, 114740, 58747]),
  (2811842, [105406, 30111, 82908, 50530, 91447, 70566, 61489, 66416, 51124, 45490, 68900, 22606, 94078, 112396, 70820, 46435, 108789, 56955, 48349, 60750, 63542, 59511, 103649, 115009, 47803, 63874, 73105, 36962, 80379, 66621, 70556, 78474, 70143, 84257, 103181, 66623, 69189, 92628, 65515, 55256]),
  (2660101, [72298, 84539, 91011, 79705, 83845, 16330, 59662, 63088, 58170, 91341, 78575, 36273, 70972, 78234, 64508, 65251, 50731, 92603, 51862, 33869, 64296, 28768, 39984, 67667, 75696, 82896, 80699, 52084, 61236, 56531, 59399, 109125, 84650, 64812, 25691, 99489, 71173, 43504, 69312, 100222])
]
private def row6 : MatrixRow := [
  (2777082, [86519, 52571, 63476, 60904, 77743, 82017, 78014, 69666, 64796, 83245, 49486, 77658, 72185, 64519, 70411, 53468, 57879, 58851, 73042, 68716, 82273, 67540, 90006, 57037, 67577, 74972, 61478, 81956, 59583, 74156, 68446, 74858, 70239, 57892, 69900, 74110, 78013, 54859, 67356, 79665]),
  (2905493, [56659, 74936, 63420, 88853, 52582, 63082, 93591, 88029, 61476, 68301, 116040, 96974, 63056, 77841, 92776, 26540, 87045, 40880, 78463, 48034, 94698, 100838, 33235, 60473, 56770, 92606, 73051, 68619, 91609, 89563, 49238, 71769, 46693, 108650, 74662, 84698, 94699, 57563, 64522, 52959]),
  (2683958, [58132, 39253, 60372, 74366, 82515, 98451, 91444, 43662, 41440, 11882, 56538, 63437, 42829, 45329, 70378, 96492, 41840, 95144, 47891, 56559, 75256, 77306, 63356, 46659, 73272, 83286, 51848, 59293, 82573, 78045, 82330, 52120, 91021, 92299, 33244, 75074, 73285, 113953, 88006, 73778]),
  (2762356, [58731, 84537, 85855, 31318, 87050, 57953, 85586, 53368, 112762, 85457, 49208, 83894, 49136, 76884, 125876, 91230, 97614, 84977, 44027, 65721, 63023, 74386, 49758, 68953, 44428, 86142, 71718, 80521, 26695, 59992, 58209, 52532, 51248, 60413, 75483, 47388, 47794, 70750, 93022, 68717]),
  (2562713, [101137, 93733, 58885, 45137, 79584, 92928, 61747, 52989, 67219, 56794, 77819, 45234, 76258, 13364, 73897, 72169, 68913, 78730, 74544, 64538, 38798, 73984, 44896, 50489, 78956, 58593, 87366, 57130, 103732, 75487, 60449, 52013, 49352, 35168, 97194, 82612, 51837, 38552, 26934, 43552]),
  (2603152, [60569, 62994, 87436, 55035, 61069, 57011, 63692, 82169, 58402, 71359, 34372, 76164, 76516, 52514, 50731, 58481, 86697, 77481, 89252, 73884, 109579, 50037, 71865, 62631, 121788, 47781, 94733, 37258, 59525, 28521, 66494, 45297, 64788, 106405, 49086, 25889, 67205, 55808, 63180, 39454]),
  (2756763, [75938, 66075, 67521, 127631, 50845, 78603, 71275, 56534, 83819, 80160, 60313, 37389, 57111, 68583, 33793, 83157, 68830, 68940, 52618, 97880, 67761, 75454, 45564, 70139, 52873, 96433, 60395, 125169, 74834, 31786, 84255, 82408, 64487, 76336, 88623, 21936, 81337, 76882, 26480, 66596]),
  (2635889, [67583, 76690, 67010, 76767, 58006, 92839, 52920, 49713, 69658, 62065, 116194, 65542, 71637, 94368, 68379, 76260, 48839, 6039, 82672, 54183, 52524, 71032, 74348, 67566, 60614, 42217, 112183, 70044, 27798, 34228, 62141, 37210, 98469, 35482, 41494, 70748, 85686, 78426, 86221, 70094]),
  (2812621, [54189, 57569, 28504, 110497, 63983, 20626, 59892, 79048, 107162, 73028, 54174, 76083, 74342, 59503, 90013, 94012, 39013, 66919, 81203, 53624, 45021, 52306, 106225, 74280, 77819, 60147, 74938, 52606, 111091, 95752, 96047, 70371, 51459, 49487, 82028, 51971, 80631, 71189, 108222, 57647])
]
private def row7 : MatrixRow := [
  (2755219, [85369, 56360, 55128, 70616, 71520, 78099, 69283, 57812, 59789, 93564, 50817, 75689, 64774, 71406, 74850, 62712, 59349, 57750, 71929, 68450, 83327, 73330, 80754, 54108, 80792, 57849, 58637, 74124, 58251, 75535, 62983, 81050, 76570, 62220, 79484, 75740, 71627, 62294, 59852, 71426]),
  (2866259, [58254, 97833, 69944, 50306, 29895, 71753, 83545, 69720, 59115, 62214, 69383, 63340, 90024, 51770, 49571, 74070, 86863, 87038, 108578, 90586, 86214, 56403, 61160, 97950, 68330, 68095, 40934, 78160, 11735, 76624, 94601, 85725, 27786, 52960, 82021, 107578, 83004, 91435, 95244, 76498]),
  (2651384, [76170, 49304, 45326, 67198, 85518, 99009, 70419, 30703, 30862, 11310, 68744, 70847, 34326, 44523, 55791, 103670, 70014, 95909, 44098, 38599, 83533, 81608, 69565, 58211, 68710, 69510, 70597, 82850, 74994, 71043, 72196, 64582, 59927, 91813, 29914, 87804, 80085, 90309, 86169, 65624]),
  (2769820, [70662, 88312, 76938, 40542, 78382, 58288, 81319, 53374, 112357, 82904, 49018, 76181, 58795, 67942, 127860, 88185, 75153, 99171, 46888, 73109, 79949, 79208, 49926, 53689, 41256, 71406, 68128, 53025, 45796, 45947, 37970, 67513, 63191, 72205, 81131, 25103, 55705, 79256, 105263, 88773]),
  (2619482, [66249, 99641, 81641, 42097, 98949, 95877, 63565, 58589, 62832, 47331, 72021, 70009, 94286, 19001, 75269, 69873, 53690, 67711, 81804, 68468, 26754, 64836, 57955, 45091, 65609, 67524, 72148, 45067, 104389, 49875, 64749, 64833, 59189, 45406, 114417, 89326, 58052, 49108, 20701, 65550]),
  (2693042, [84554, 94054, 110194, 72030, 77409, 16614, 59697, 73061, 50388, 97267, 70267, 54367, 63445, 72301, 63641, 71175, 47863, 87846, 56975, 24390, 46175, 44794, 49516, 78756, 69512, 81194, 66657, 58974, 58431, 61172, 75161, 109208, 98651, 74089, 20876, 99392, 66287, 50036, 50143, 86480]),
  (2755482, [68215, 61383, 80767, 131037, 53985, 75192, 73339, 76038, 79434, 86646, 60555, 37405, 49123, 54266, 21225, 87034, 75361, 71356, 66171, 75522, 76882, 92957, 49758, 77355, 43160, 89719, 59672, 106252, 82338, 26791, 77169, 77250, 82121, 57402, 88066, 25310, 63793, 84239, 37259, 73935]),
  (2599470, [71096, 81728, 65707, 77559, 53850, 83657, 70652, 48885, 60303, 41610, 100760, 63883, 78816, 92992, 80862, 47462, 38443, 19621, 85393, 77923, 51160, 55362, 75385, 67803, 57494, 47295, 100987, 97868, 35414, 33349, 65075, 32120, 103081, 35977, 42735, 54698, 72922, 71381, 96509, 61653])
]
private def row8 : MatrixRow := [
  (2782583, [75716, 62323, 65411, 65229, 72534, 84900, 74128, 63152, 63987, 94076, 60815, 74168, 66223, 77717, 75457, 62700, 60239, 62229, 68469, 65995, 92509, 74281, 90679, 57298, 62875, 69363, 61393, 64456, 74574, 70445, 80001, 70113, 59543, 51887, 62354, 71633, 82005, 62493, 52631, 76582]),
  (2955248, [59501, 69690, 68921, 75378, 54102, 65819, 66287, 111744, 72035, 49112, 106546, 103996, 67580, 66456, 104401, 19658, 78594, 54105, 87568, 49829, 113748, 80484, 36239, 75590, 45161, 103794, 66585, 84025, 106358, 75748, 45201, 77593, 80177, 97318, 74923, 79113, 76492, 68450, 77096, 59831]),
  (3062904, [71140, 84041, 69179, 48280, 65320, 70551, 71492, 95735, 95115, 76175, 84031, 76828, 69738, 105597, 17522, 85525, 61156, 101462, 48890, 97493, 72482, 85155, 99127, 76055, 84484, 73062, 100646, 82048, 83271, 98947, 55542, 34509, 96438, 83553, 83167, 97833, 42782, 56000, 70858, 91675]),
  (2956337, [51031, 90720, 65744, 40763, 63836, 79284, 66709, 59683, 94407, 79300, 81113, 66454, 71962, 123903, 20944, 90437, 43551, 88686, 50065, 101470, 79547, 84282, 73674, 86091, 92647, 67771, 76509, 73623, 90692, 95031, 53189, 46280, 104697, 89906, 84712, 87507, 49666, 33036, 79443, 77972]),
  (2408140, [32261, 59509, 81118, 56188, 57720, 53734, 64928, 91390, 73336, 60213, 41917, 88015, 47675, 59651, 37078, 49850, 95329, 52899, 57741, 65190, 104934, 35225, 65078, 47066, 120632, 51802, 81286, 32755, 55874, 34813, 84518, 60088, 56102, 72597, 57232, 35100, 46844, 48625, 65599, 26228]),
  (2789538, [41783, 85927, 69931, 45164, 27971, 90956, 58275, 82064, 59686, 73972, 86942, 67665, 72355, 42760, 56769, 68298, 82004, 89118, 101440, 110299, 57537, 55180, 68506, 95880, 70826, 31142, 24273, 81076, 26885, 91520, 67641, 105795, 36767, 53737, 65597, 87090, 89042, 113399, 70884, 83382]),
  (2651771, [48237, 39399, 51916, 64764, 73586, 95601, 71722, 26660, 42340, 18395, 75864, 80249, 39992, 43304, 57963, 108158, 67057, 82489, 33428, 33763, 72019, 80736, 74200, 51931, 68262, 65556, 70057, 59842, 77444, 54283, 83861, 67077, 70189, 102673, 44715, 95667, 77448, 108342, 84076, 88506])
]
private def row9 : MatrixRow := [
  (2736436, [84474, 51696, 62312, 58983, 85995, 80306, 71979, 74795, 69267, 85489, 50437, 78418, 61255, 70813, 57955, 54286, 59955, 52863, 66137, 63102, 81456, 70209, 75890, 54743, 64004, 62733, 65218, 69312, 57945, 79530, 68066, 77436, 67580, 57512, 80559, 76268, 76366, 69179, 61989, 79924]),
  (3005476, [39646, 57473, 79968, 84708, 61376, 72724, 80328, 81740, 84972, 66430, 111144, 82792, 46672, 68727, 101401, 22857, 80700, 52554, 101196, 54015, 91122, 97596, 30436, 66453, 79435, 90493, 71915, 79592, 100356, 89630, 49135, 84596, 86479, 105639, 77665, 84275, 97745, 57006, 77740, 56745]),
  (3009448, [52056, 87429, 69429, 53667, 52511, 81445, 56415, 75961, 76356, 83372, 83007, 90354, 78038, 127859, 30879, 86460, 47913, 113636, 64193, 88591, 62920, 86504, 93495, 67307, 70972, 70729, 81461, 87995, 77936, 93244, 74553, 34538, 91417, 95033, 95818, 86220, 45617, 50178, 65390, 78550]),
  (2485857, [71730, 87868, 61988, 32679, 82638, 90204, 60612, 50677, 77324, 53073, 78732, 38972, 94810, 8407, 69747, 67067, 70007, 68063, 90842, 67250, 35516, 59612, 46359, 36368, 68128, 65319, 66434, 66772, 108733, 69616, 56964, 49507, 52455, 34021, 95373, 89903, 35044, 37383, 32936, 56724]),
  (2524058, [38071, 67593, 104266, 49530, 65179, 41769, 38029, 88037, 55022, 78533, 39294, 76153, 65556, 47172, 41638, 41563, 94793, 63414, 71273, 75221, 94894, 72898, 79452, 33931, 114499, 47040, 73731, 54943, 69055, 47168, 100384, 32425, 65583, 88937, 38844, 26854, 70070, 70934, 63612, 36698]),
  (2741338, [44152, 80919, 61710, 44149, 10893, 89945, 88708, 81169, 67697, 62919, 65068, 66427, 79998, 51637, 60642, 60757, 66306, 84031, 73768, 104418, 71719, 66717, 55666, 115297, 67162, 45551, 45810, 55237, 37742, 65756, 86311, 103432, 32606, 48585, 60216, 100946, 94680, 93341, 79731, 69520])
]
private def row10 : MatrixRow := [
  (2719632, [76168, 58045, 67500, 62713, 62111, 84117, 77017, 61166, 61812, 93423, 49279, 78017, 61651, 72535, 68926, 62808, 62936, 58374, 70755, 56961, 84523, 63154, 92522, 56868, 57794, 73285, 63115, 73589, 61647, 74126, 64044, 78443, 71217, 57048, 73936, 76697, 70959, 57456, 60338, 62557]),
  (3006311, [57167, 81777, 60431, 79415, 67908, 60929, 81733, 83464, 56164, 79040, 110292, 91398, 49811, 76646, 100362, 17873, 97617, 51759, 104266, 51942, 89811, 96650, 42189, 74687, 67266, 93311, 81471, 90438, 111409, 79598, 39436, 72486, 61101, 98978, 64133, 84187, 80850, 85005, 73348, 59963]),
  (2717303, [64061, 85337, 86489, 22812, 80389, 50419, 72681, 54204, 107980, 92817, 48636, 64918, 48713, 75595, 128901, 91336, 88679, 73288, 33309, 79485, 68239, 106201, 53148, 52131, 39430, 45730, 63401, 72360, 53647, 58756, 54615, 68727, 52741, 76039, 61169, 34207, 59139, 83507, 91349, 72718]),
  (2475209, [78675, 68650, 60990, 31448, 51321, 89043, 62256, 46556, 76194, 53911, 72262, 58258, 98417, 16163, 79725, 59673, 65063, 79156, 70549, 82768, 26036, 68548, 37504, 41851, 61632, 73497, 67970, 55285, 110212, 53034, 78611, 37389, 57090, 41820, 93922, 95210, 65347, 24482, 25806, 58885]),
  (2513997, [39124, 49107, 83566, 43810, 71095, 45485, 59004, 102919, 61883, 63859, 42989, 89500, 77721, 59369, 42357, 55882, 93163, 71642, 69310, 70212, 106708, 50123, 68750, 49738, 130845, 53680, 83599, 47333, 62165, 26331, 76644, 48697, 66052, 70929, 48405, 31368, 60764, 64280, 54247, 21342])
]
private def row11 : MatrixRow := [
  (2741970, [87952, 50832, 62171, 67435, 70024, 73003, 74425, 65599, 77149, 82067, 49713, 87156, 64360, 72084, 66906, 57041, 64973, 62339, 65803, 69650, 91172, 56013, 78112, 57438, 58549, 60294, 63638, 68943, 68659, 74751, 60363, 70494, 69638, 52095, 77028, 79869, 81194, 65800, 60013, 77225]),
  (2623738, [59678, 31582, 42497, 49308, 67526, 90366, 80285, 47620, 43386, 79, 69363, 70114, 24511, 44347, 63856, 87481, 57621, 89628, 36204, 49682, 73343, 73777, 69134, 46344, 63581, 79121, 74874, 63542, 76413, 55968, 97043, 58460, 81685, 101754, 48841, 87652, 83173, 104963, 77495, 101441]),
  (2731606, [58322, 87208, 73280, 21925, 82565, 59438, 79181, 58664, 104269, 92681, 59883, 85125, 72771, 78314, 135980, 100158, 83624, 102097, 36373, 63095, 60540, 97234, 72329, 52568, 34814, 75932, 53033, 68571, 33526, 54712, 40789, 79503, 59007, 63952, 59736, 23659, 61389, 68498, 85021, 51840]),
  (2535717, [68536, 83263, 66255, 37168, 72209, 99194, 64941, 66739, 75521, 61903, 60845, 33691, 85832, 10122, 80168, 62064, 57044, 55570, 69064, 71165, 25269, 70464, 50140, 35166, 72966, 70791, 75804, 61110, 115103, 58475, 67396, 55350, 64822, 48446, 104250, 101215, 53444, 42877, 30318, 51017])
]
private def row12 : MatrixRow := [
  (2778733, [68821, 58838, 62749, 78630, 70982, 94817, 51718, 62850, 69967, 89891, 59955, 77937, 77402, 66842, 77796, 73114, 72218, 56113, 65546, 55045, 76826, 66649, 87294, 51912, 68017, 72514, 59522, 67003, 50119, 78136, 68769, 75305, 74113, 71676, 72405, 80354, 71521, 66216, 61428, 67723]),
  (2884790, [68425, 63121, 62892, 66716, 64241, 61889, 72508, 80575, 71264, 71522, 116165, 117183, 85746, 71938, 81057, 37428, 78677, 45686, 96036, 63924, 110798, 84234, 28675, 82819, 31253, 110078, 54611, 56084, 108769, 94029, 46992, 73122, 64826, 83926, 41866, 61461, 75764, 60441, 77726, 60323]),
  (2811888, [63011, 87357, 19214, 53173, 81631, 81271, 60022, 98135, 69236, 87163, 77826, 73992, 64289, 105706, 26023, 81551, 44750, 94135, 63357, 97196, 49544, 110656, 84794, 93167, 79059, 66917, 52325, 69262, 68312, 71976, 38970, 48660, 83321, 97797, 67420, 82347, 23864, 30033, 82985, 81441])
]
private def row13 : MatrixRow := [
  (2816062, [85849, 70505, 62328, 83678, 82482, 83508, 72258, 75745, 58859, 90357, 55557, 79983, 70904, 59201, 81473, 63249, 63454, 53949, 75257, 77566, 68664, 61526, 80525, 59892, 76038, 75459, 58913, 62427, 54439, 74146, 72693, 71671, 79150, 71539, 76276, 74182, 49431, 65229, 66538, 71162]),
  (2885859, [71340, 81690, 56190, 52764, 70593, 49260, 68320, 102627, 55067, 57209, 113199, 100838, 54697, 53415, 81168, 35528, 96590, 25905, 79155, 71105, 104480, 66570, 28380, 76684, 52040, 80273, 63854, 100759, 107502, 103996, 44513, 75131, 80832, 97783, 74484, 62591, 88063, 62267, 72933, 66064])
]
private def row14 : MatrixRow := [
  (2768752, [85795, 57447, 69401, 70382, 83225, 75937, 71944, 64047, 67891, 90459, 66359, 80728, 55466, 77236, 69828, 64212, 65879, 47334, 66080, 82234, 70729, 63534, 77183, 50224, 80187, 63120, 56657, 59579, 58909, 79179, 71676, 70440, 60132, 60584, 69103, 76937, 72699, 77033, 56656, 82307])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private theorem packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 68414 (40 * (68414 * 68414))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 68414 (40 * (68414 * 68414)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private theorem packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 68414 (40 * (68414 * 68414))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 68414 (40 * (68414 * 68414)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private theorem packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 68414 (40 * (68414 * 68414))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 68414 (40 * (68414 * 68414)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x003bf7e : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x003bf7e : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x003bf7e : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x003bf7e : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x003bf7e : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x003bf7e : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 68414 40 certificate certificateShape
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

end Mask03BF7E

namespace Mask11BEFE

private def points : List Nat := [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 2. -/
private def E1 : List Nat := [1, 2, 4, 5, 7, 9, 10, 11, 13]
private def I1 : List (Nat × Nat) := [(0, 2), (1, 3), (3, 0), (4, 6), (6, 7), (7, 5), (8, 10), (9, 11), (11, 8)]
private def A1 : List (List Int) := [
  [], [-441, 69], [], [-1531, -2067, -15822],
  [476, 746], [], [1257, -324], [18326, 22094, 349, 11358],
  [1199, -1086, 7628, -21990], [], [], [],
  [], [228, 91], [-2298, -3216, -24310], [20429, 24750, 151, 12853],
  [156, -276], [18117, -8008, -2856], [], [],
  [717, -28], [249, 76], [-1405, -1803, -14008], [246, 528],
  [1075, -1400, 8346, -24000], [18590, -7936, -2920], [14327, 17089, 620, 8554], [],
  [], [], [1964, -466, -336], [7074, 8537, 276, 4384],
  [1072, -837, 6485, -18704], [-5446, 15345, -951], [], [344, 511],
  [], [], [], [],
  [191, -43, 703, -2036], [-506, 136], [407, -45], [314, 485],
  [-4918, 14016, -690], [], [], [],
  [], [], [-53, 75], [],
  [-5716, 16312, -857], [-1071, 137], [], [],
  [], [], [], [],
  [], [-426, 354], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [272, -124]]
private def B1 : List (List Int) := [
  [], [], [-4581, 17070, -13230, 6668, 8925, -12281], [],
  [], [], [], [],
  [], [8072, -4653, -13354], [], [],
  [], [], [], [],
  [], [], [], [-4710, 17797, -14177, 7280, 8764, -13078],
  [], [], [], [],
  [], [], [], [-15162, 2219, -11410],
  [-2462, 391, -23902, 16279, -11546], [-10593, -9313, -17465, -7002, 5856], [], [],
  [10131, -6053, -16779], [], [], [],
  [-12110, -10503, -20164, -8305, 6806], [14422, 8884, -7485], [-680, 1081, -20490, 14560, -12135], [-4211, 15559, -12108, 6245, 8092, -11178],
  [], [], [], [],
  [], [-3332, -364, -21901, 14560, -8890], [26573, 5527], [16122, 9898, -7927],
  [], [-4738, 18418, -14464, 7363, 9391, -13731], [], [],
  [], [], [7967, 220, -11304], [],
  [254, -1769], [14337, 8777, -6942], [-5021, -786, -22408, 13973, -6580], [-12743, -11487, -21425, -8609, 7709],
  [], [], [-3615, 16181, -12872, 6482, 7813, -12978], [],
  [9299, 224, -13499], [-4310, 5035], [-13688, -11425, -23011, -8775, 7526], [-14839, 2159, -11239],
  [28850, 6044], [9545, -5396, -15265], [], [],
  [-3256, 3793], [-28, -820], [11149, 285, -16054], [-4687, -707, -20139, 12409, -5640],
  [-11691, -9394, -20168, -6888, 6682], [-18682, 2722, -14025], [], [-4949, 18705, -14315, 7532, 9475, -13290],
  []]
private def w1 : List Nat := [45000, 106732, 81882, 88901, 81018, 80904, 110349, 72341, 91530, 0, 45000, 77962, 71208, 102849, 52834, 60241, 106557, 99937, 0, 0, 44973, 90631, 70889, 98946, 87399, 96946, 72349, 0, 0, 0, 44788, 81094, 79268, 90158, 70948, 89288, 0, 0, 0, 0, 44765, 74894, 81666, 102424, 72754, 0, 0, 0, 0, 0, 44999, 75654, 61581, 92284, 0, 0, 0, 0, 0, 0, 45000, 102321, 84396, 0, 0, 0, 0, 0, 0, 0, 45000, 74879, 0, 0, 0, 0, 0, 0, 0, 0, 44994]
private theorem index1 : shiftIndexOk points E1 I1 2 = true := by decide
private theorem lengths1 : SevenPointCertificate.shiftCheck E1 A1 B1 w1 6 = true := by decide
private theorem fast1 : (SevenPointCertificate.pairsList E1.length).all
    (SevenPointCertificate.fastRow E1 (SevenPointCertificate.resZ E1 A1 B1 w1)) = true := by decide +kernel
private theorem dominant1 : (SevenPointCertificate.pairsList E1.length).all
    (SevenPointCertificate.shiftRow E1 A1 B1 w1) = true :=
  SevenPointCertificate.shiftRow_of_fast E1 A1 B1 w1 _ lengths1 fast1

/-! Shift 5. -/
private def E2 : List Nat := [1, 2, 4, 5, 6, 7, 10, 11, 15]
private def I2 : List (Nat × Nat) := [(0, 5), (1, 6), (3, 7), (4, 8), (5, 9), (6, 10), (8, 12), (9, 13), (12, 14)]
private def A2 : List (List Int) := [
  [], [-534, 1742], [13359, 5838], [652, -2049],
  [-1347, 340], [-3989, 4009], [-260, -367], [-2783, 1366, 2227, -3462],
  [5667, -1981, -6096], [], [], [-11350, 2308],
  [-2543, 653], [-2807, 2805], [15, -21], [-3249, 1965, 2475, -4037],
  [-133, -247], [-1778, 6596, -13122], [], [],
  [190, -188], [112, -209], [-1102, -591], [191, -591],
  [919, 1684], [-3114, 2331], [], [],
  [], [], [-647, 363], [342, 459],
  [-1714, 1110, 1256, -2290], [], [6196, -2163, -6694], [452, 57],
  [], [], [], [],
  [-1802, 411, 1706, -1787], [702, 2574], [4446, -1569, -4826], [22, -282, 697],
  [-417, 551], [], [], [],
  [], [], [22, 432], [-2806, 10113, -19814],
  [], [32, 641], [], [],
  [], [], [], [],
  [39, 2], [2032, -2897], [7372, 3215], [],
  [], [], [], [],
  [], [], [69, 21], [-13949, 2834],
  [], [], [], [],
  [], [], [], [],
  [581, -168]]
private def B2 : List (List Int) := [
  [], [], [16571, 4128, -24506], [],
  [], [], [], [],
  [15793, 17110], [-9188, 19711, -11896, -1640], [], [],
  [], [], [], [],
  [], [-7451, 19799], [], [15161, 3260, -21862],
  [], [], [], [],
  [], [], [9797, 18213, 21403, 12387], [-21802, 4017, 1615, 16105, 16152],
  [-20849, 765, -21780], [10426, 26720, -9313], [], [],
  [], [], [], [],
  [8519, -22435, 14816, -68, 2415], [-20920, 3297, 2163, 14411, 15310], [], [-9690, 20519, -12426, -1738],
  [], [], [], [],
  [], [9415, 24717, -8511], [8733, -22821, 15463, 104, 2072], [-21062, 812, -21923],
  [14261, 3216, -20861], [-11368, 24108, -14629, -2069], [], [],
  [], [], [8567, 16214, 19023, 10785], [20205, -10420],
  [16398, 17754], [8686, -21104, 14574, 409, 2129], [-18274, 2921, 1815, 12656, 13303], [-18083, 756, -19057],
  [], [], [], [-8700, -22371],
  [8626, 16317, 18911, 11131], [-8547, 22584], [8679, 23714, -7839], [8612, -21522, 15185, 368, 1357],
  [-18739, 3556, 1367, 13234, 13018], [-11531, 23737, -14577, -2007], [], [],
  [], [], [], [-8494, -21843],
  [7987, 13466, 17114, 8941], [16187, -8379], [8983, -23084, 15813, 219, 1994], [-20131, 3085, 1966, 15124, 16050],
  []]
private def w2 : List Nat := [45000, 88976, 64762, 69051, 79840, 79799, 79265, 89862, 89228, 0, 45000, 77370, 74173, 74448, 77975, 92314, 78886, 86679, 0, 0, 44995, 74527, 119921, 73735, 90610, 90088, 68038, 0, 0, 0, 44972, 86365, 87001, 83103, 80647, 92526, 0, 0, 0, 0, 44522, 73207, 83576, 81473, 89077, 0, 0, 0, 0, 0, 44990, 60324, 84486, 103367, 0, 0, 0, 0, 0, 0, 44999, 73726, 73382, 0, 0, 0, 0, 0, 0, 0, 44999, 64620, 0, 0, 0, 0, 0, 0, 0, 0, 44981]
private theorem index2 : shiftIndexOk points E2 I2 5 = true := by decide
private theorem lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 5 = true := by decide
private theorem fast2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.fastRow E2 (SevenPointCertificate.resZ E2 A2 B2 w2)) = true := by decide +kernel
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true :=
  SevenPointCertificate.shiftRow_of_fast E2 A2 B2 w2 _ lengths2 fast2

/-! Shift 6. -/
private def E3 : List Nat := [1, 3, 4, 5, 6, 7, 9, 10, 20]
private def I3 : List (Nat × Nat) := [(0, 6), (2, 7), (3, 4), (4, 9), (5, 10), (6, 11), (7, 8), (8, 13), (14, 0)]
private def A3 : List (List Int) := [
  [-3784, -2295, -4943], [316, -18], [-285, -727], [3493, -2324],
  [-9801, 4154], [-2767, -2770, 3238], [3616, -19159, 2546, -982], [-4836, 73, 8286],
  [], [], [-161, -64], [-3978, -2013, -4281],
  [-7942, -7975, 9261], [50, -1158], [2715, -14623, 1928, -722], [-4455, 1886],
  [-1593, 1361, 163], [], [], [],
  [], [29, -542], [2526, -13322, 1818, -663], [3056, -1935],
  [-9733, -9659, 11194], [7897, 9688, 13329], [], [],
  [], [], [-91, -100], [-3090, 29, 5240],
  [-583, 52], [8316, 10206, 14273], [2393, 2604], [-710, -1833],
  [], [], [], [],
  [751, 65], [-1828, 1527, 166], [42, 104], [],
  [-421, -300], [], [], [],
  [], [], [228, -98, -571], [252, -30, -486],
  [], [-7265, -3759, -7645], [], [],
  [], [], [], [],
  [-732, 1042, 136], [], [1029, -56], [],
  [], [], [], [],
  [], [], [], [6299, -33454, 4500, -1669],
  [], [], [], [],
  [], [], [], [],
  [1099, 1069]]
private def B3 : List (List Int) := [
  [], [], [-3298, 16987, -15605, 18231, -2190], [],
  [], [], [], [],
  [-19063, -8595, -18639, 1851, -7108], [-3421, 14821, -13418, 15486, -2009], [], [],
  [], [], [], [],
  [], [-9204, 23086, -503, 16897, -1837], [], [-4308, 12841, 2056, 23837],
  [], [], [], [],
  [], [], [-12471, -1144, -19859, 17763], [-12416, -1111, -19723, 17622],
  [-26439, 4936], [-17768, -7976, -15222, 2122, -6013], [], [],
  [], [-3651, 11771, 1619, 21217], [], [-13271, 27578],
  [-18934, 1422, -11664], [-7956, 20398, -618, 14952, -1543], [-25753, 4825], [-5201, 15075, 2468, 28259],
  [], [], [-3811, 17701, -16692, 19286, -2860], [],
  [12340, -6210], [-17368, -7777, -15136, 2075, -5935], [-10321, -1012, -16410, 14697], [-8559, 20808, -1126, 14874, -1597],
  [-3473, 18566, -16751, 19279, -1820], [-3828, 11551, 1751, 21305], [], [],
  [], [12695, 4853], [-8034, 21381, 411, 16208, -1701], [-17760, -8033, -16057, 1813, -6342],
  [-15181, 1175, -9400], [], [], [-2118, 14154, -13338, 16086, -1944],
  [], [], [1467, -6017], [1631, -6309],
  [12674, 4915], [10304, -5229], [-22034, 1712, -13647], [-13972, -1312, -22201, 19864],
  [-8455, 22935, -554, 17048, -1860], [-21418, -9604, -18033, 2667, -7169], [], [],
  [], [], [], [],
  [], [], [], [-11526, 23266],
  []]
private def w3 : List Nat := [42797, 87231, 75963, 76372, 89504, 87170, 61245, 113272, 78068, 0, 44997, 80295, 73207, 84647, 79083, 84764, 110538, 74659, 0, 0, 45000, 87400, 76293, 82780, 88322, 96629, 76663, 0, 0, 0, 44998, 65199, 69364, 70912, 85640, 72973, 0, 0, 0, 0, 44970, 89461, 70668, 65779, 110444, 0, 0, 0, 0, 0, 44978, 87720, 75404, 104495, 0, 0, 0, 0, 0, 0, 44917, 73266, 118028, 0, 0, 0, 0, 0, 0, 0, 45000, 27194, 0, 0, 0, 0, 0, 0, 0, 0, 44882]
private theorem index3 : shiftIndexOk points E3 I3 6 = true := by decide
private theorem lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 5 = true := by decide
private theorem fast3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.fastRow E3 (SevenPointCertificate.resZ E3 A3 B3 w3)) = true := by decide +kernel
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true :=
  SevenPointCertificate.shiftRow_of_fast E3 A3 B3 w3 _ lengths3 fast3

/-! Shift 7. -/
private def E4 : List Nat := [2, 3, 4, 5, 6, 9, 13, 20]
private def I4 : List (Nat × Nat) := [(1, 7), (2, 4), (3, 5), (4, 10), (5, 11), (7, 9), (11, 12), (14, 1)]
private def A4 : List (List Int) := [
  [356, -207], [3266, -8473], [-1182, 7909, 7503], [1818, 1202],
  [-13841, -13484, 13075, 1531], [], [11522, 4993, -6981], [],
  [], [-122, -270, -680], [], [-8226, -8130, 7955, 799],
  [1353, -8565], [1493, 1270], [-396, 6794], [],
  [], [], [], [1018, -6333],
  [], [-19060, -18690, 18230, 1943], [236, 67], [],
  [], [], [], [-1532, -801, 937],
  [-530, 8616], [], [], [3874, -10072],
  [], [], [], [],
  [-510, -1277], [16333, 7150, -9894], [], [-1169, 8158, 7859],
  [], [], [], [],
  [], [], [], [1169, -1137],
  [], [], [], [],
  [], [], [], [-21133, -20569, 20089, 2163],
  [], [], [], [],
  [], [], [], []]
private def B4 : List (List Int) := [
  [], [], [], [],
  [], [], [], [22443, -10683, 2167, -11565, 32],
  [-20185, -13247, -2930, -5081], [], [], [],
  [], [], [], [-24355, -18630, 750, -5513],
  [633, -1587], [-27632, -17173, -1148, -3643], [], [],
  [], [], [], [-6607, 5322, -22743],
  [-20261, -14967, 811, -5229], [20714, -10101, 1566, -10728, 118], [4631, 1039], [],
  [], [-27761, -18948, -3286, -6781], [], [2351, 9833],
  [-7656, 6169, -26253], [-20603, -15158, 2444, -3883], [23576, -12105, 391, -11703, 530], [-21135, -12548, -490, -2052],
  [], [523, -1217], [], [-1137, 835],
  [23624, -11499, 2014, -12274, 6], [4898, 993], [], [],
  [], [], [], [906, -3147],
  [-949, 683], [2159, 9077], [677, -2453], [-25223, -19138, 1543, -5633],
  [22587, -10392, 2473, -12038, 137], [-4892, 3943, -16739], [], [],
  [], [], [], [],
  [], [], [], []]
private def w4 : List Nat := [44991, 85010, 113840, 86635, 53370, 77748, 109609, 82186, 0, 44970, 66348, 77681, 82475, 118558, 113330, 71440, 0, 0, 45000, 116816, 78012, 67562, 119672, 90538, 0, 0, 0, 44806, 85843, 60676, 68171, 109065, 0, 0, 0, 0, 44904, 99122, 81539, 113415, 0, 0, 0, 0, 0, 45000, 104016, 119330, 0, 0, 0, 0, 0, 0, 45000, 56102, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index4 : shiftIndexOk points E4 I4 7 = true := by decide
private theorem lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 5 = true := by decide
private theorem fast4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.fastRow E4 (SevenPointCertificate.resZ E4 A4 B4 w4)) = true := by decide +kernel
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true :=
  SevenPointCertificate.shiftRow_of_fast E4 A4 B4 w4 _ lengths4 fast4

/-! Shift 8. -/
private def E5 : List Nat := [1, 2, 3, 4, 5, 7, 9, 12, 13, 20]
private def I5 : List (Nat × Nat) := [(0, 7), (1, 4), (2, 5), (3, 6), (4, 11), (6, 8), (7, 10), (10, 12), (11, 13), (14, 2)]
private def A5 : List (List Int) := [
  [-1954, -71, -275], [-260, 22], [320, 377, 48], [879, 560, 902],
  [2220, -3783, -2475], [1130, -5517, -3021, 1184], [106, 835], [-3576, -3097],
  [-204, 316, -439, -959], [-74, -20], [], [-530, -257, -153],
  [1225, 862, 1002], [-321, 775], [-3370, -6383, -3235], [456, 1085],
  [4870, -7317, -4988], [-124, 470, -253, -828], [5321, 354, -5316], [],
  [], [], [-610, 703], [-2963, -129, -418],
  [2375, -11615, -6067, 2728], [100, 745], [-4510, -8502, -4320], [4218, 894, -4681],
  [1766, -2531, 446], [], [], [],
  [], [-39, 133], [498, 1146], [3264, -4537, -3190],
  [477, -1977, -832, 626], [3288, -4682, 870], [-77, 120], [1785, -367],
  [], [], [], [],
  [2861, -328, -2463], [-11, -12], [-1728, 3678, -3373, -8679], [396, -286],
  [], [284, 178, 207], [], [],
  [], [], [], [-476, 1047, -977, -2466],
  [2782, -3976, 714], [], [-1453, 135], [-2842, -65, -400],
  [], [], [], [],
  [], [], [-1477, -862], [],
  [277, -252], [-1438, -1533, -662], [], [],
  [], [], [], [],
  [], [-469, 54], [], [-6991, -13155, -6689],
  [], [], [], [],
  [], [], [], [],
  [-63, -21], [2178, -10602, -5463, 2564], [], [],
  [], [], [], [],
  [], [], [], [-245, 15]]
private def B5 : List (List Int) := [
  [], [], [], [-14624, -11108, 28, -19299, 10697],
  [], [], [], [],
  [], [-7608, 7379, -14441, 1952, 21632], [-14165, -13944, -11104, 6717, -16075], [],
  [], [], [], [],
  [], [], [], [10524, -15188, 2659, 21125],
  [-15597, -11231, -1098, -17391, 9875], [-14214, -14207, -10731, 6929, -14627], [], [],
  [], [], [], [],
  [], [-14528, -8268, -1389, -22001, 1646, 7013], [], [-15698, -10802, -1174, -17600, 10357],
  [-14026, -13663, -11155, 6399, -16527], [], [], [],
  [], [], [], [1315, 14036, 20140, 13136],
  [1267, 14692, 20738, 13441], [-14585, -8978, -437, -22013, 1470, 6060], [9804, -14595, 4482, 21140], [-7419, 7303, -14905, 2235, 21608],
  [], [], [-12251, -11613, -10325, 5169, -16520], [],
  [], [21207, 9913, -12363], [-6765, 6998, -15375, 2743, 21442], [-14772, -7307, -22555],
  [1173, 13495, 19101, 12392], [-15242, -6000, -5529, -22867, 2091, 9659], [-16549, -10031, -2454, -15940, 9982], [],
  [], [], [], [20513, 10577, 13878],
  [-14279, -11204, 3859, -21455, 1502, 2819], [10814, -14215, 3478, 21765], [-7283, 7358, -15242, 2470, 22071], [-14060, -7005, -21553],
  [], [-18000, -10830, -3034, -15849, 10420], [], [],
  [], [-10036, 1526, -25222], [20909, -13543], [20687, 9713, -12085],
  [-8586, 1275, -21621], [-16116, 20866], [10220, -14354, 3187, 21415], [-14881, -7635, -23124],
  [-14247, -9573, 1117, -21474, 1577, 4944], [], [], [],
  [20653, 10473, 13776], [22508, -14583], [19999, 9568, -11396], [-10316, 1539, -25976],
  [-13863, -8048, -748, -20831, 1757, 5923], [-7351, 7219, -15069, 2318, 21383], [1242, 14860, 20979, 13558], [-16415, -16383, -12491, 8020, -17248],
  [], [], [], [],
  [], [], [], [],
  [], [-18475, 24111], [22411, 11893, 15430], []]
private def w5 : List Nat := [44804, 78900, 81458, 78697, 77320, 77966, 79222, 87850, 83635, 80367, 0, 44981, 80786, 80889, 76022, 80913, 74650, 86530, 81200, 80261, 0, 0, 44956, 78452, 71952, 84876, 72798, 90833, 88443, 79135, 0, 0, 0, 44998, 79799, 71955, 84172, 83569, 80820, 80987, 0, 0, 0, 0, 44281, 83286, 80276, 81025, 83519, 84949, 0, 0, 0, 0, 0, 44580, 78282, 79277, 80101, 83323, 0, 0, 0, 0, 0, 0, 44852, 80803, 77677, 82796, 0, 0, 0, 0, 0, 0, 0, 44988, 67215, 60532, 0, 0, 0, 0, 0, 0, 0, 0, 44998, 68230, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44996]
private theorem index5 : shiftIndexOk points E5 I5 8 = true := by decide
private theorem lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 6 = true := by decide
private theorem fast5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.fastRow E5 (SevenPointCertificate.resZ E5 A5 B5 w5)) = true := by decide +kernel
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true :=
  SevenPointCertificate.shiftRow_of_fast E5 A5 B5 w5 _ lengths5 fast5

/-! Shift 9. -/
private def E6 : List Nat := [1, 2, 3, 6, 7, 9, 11, 12, 16, 20]
private def I6 : List (Nat × Nat) := [(0, 4), (1, 5), (2, 6), (5, 8), (6, 9), (7, 11), (9, 12), (10, 13), (13, 14), (14, 3)]
private def A6 : List (List Int) := [
  [741, -1107, 419], [366, -9518], [-2361, 5638, 381], [6788, 9434, 5074, -2786],
  [1048, 5], [-394, -928], [-1208, -342], [-552, -224, -775, -604],
  [-777, 563], [], [], [-1347, 3742, 88],
  [], [953, -11], [544, 668], [1513, 411],
  [-2017, -719, -2795, -1790], [470, -715, 196], [-289, 6763, -242], [-2581, -1986, 575],
  [], [], [322, -7], [189, 228],
  [-486, -987], [4940, 6790, 3741, -2021], [3189, -5055, 1270], [-38, 18],
  [7, 36], [12872, -5356, 4914], [], [],
  [], [-329, 38], [-2161, -798, -2815, -1845], [42, -68],
  [564, -414], [-370, 6679, -369], [-1165, -785, 101], [-592, 861],
  [], [], [], [],
  [3378, -4044, 937], [129, -1854], [-198, 3399, -137], [-13, -104],
  [7154, -3040, 2713], [124, -194, -54], [], [],
  [], [], [], [-561, -226, -698, -486],
  [32, 1591], [], [], [-1020, 3030, 204],
  [], [], [], [],
  [], [], [1124, 677, 144], [10938, -4601, 4161],
  [1268, -1895, 653], [2454, 672], [], [],
  [], [], [], [],
  [], [], [181, -5064], [6860, 9204, 5369, -2799],
  [], [], [], [],
  [], [], [], [],
  [1281, 1776, 963, -544], [-33, -949], [], [],
  [], [], [], [],
  [], [], [], [-84, -639]]
private def B6 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [-15277, 10848, 11841, 16172], [-13036, -2376, -977, 22434], [-2918, 14798, 19764, 11806], [],
  [], [], [], [],
  [], [], [4552, -28559, -257], [4238, -18883, 21786],
  [-4567, 20429, -3123], [-2985, 15384, 20066, 12090], [], [],
  [], [], [], [],
  [8991, -8681, 21464], [3256, 22600, -11936, 2935], [20988, 928, 8691, -12758, 10369], [2717, 12772, 1572, -10308, 22443],
  [3014, 26829, -14675, 3026], [], [], [-5391, 23563, -4934],
  [], [], [], [4250, -27172, -25],
  [-15749, -1994, -921, 26245], [21009, 1902, 9625, -13132, 11469], [3015, 12679, 1507, -11269, 22541], [-2893, 15907, 20494, 11629],
  [], [], [], [],
  [], [9816, -9252, 23203], [3063, 26800, -14827, 3493], [3581, -17564, 20216],
  [-15220, -2145, -967, 25547], [], [-6988, 31155, -4859], [],
  [], [], [], [-6416, 8888, 19805, 9303, 11636],
  [-16299, 10813, 12754, 17275], [-6646, 9260, 19835, 9103, 11602], [1659, -24089], [21161, 3318, 9248, -13241, 9945],
  [2721, 12204, 1455, -10243, 21606], [4580, -19033, 22021], [], [],
  [], [], [4120, -26189, -197], [-16101, 10219, 12734, 17152],
  [-7317, 10016, 21754, 10305, 12570], [-13600, -2212, -962, 23133], [20093, 2126, 8802, -12866, 10067], [3216, 22470, -12038, 2368],
  [-2874, 14932, 20222, 11419], [], [], [],
  [], [], [], [-15751, 9914, 12500, 16816],
  [-7190, 9866, 20334, 9306, 11655], [11429, -10932, 26987], [20500, 2003, 9242, -12701, 10835], [2988, 11929, 1350, -10343, 21515],
  [], [], [], [],
  [], [], [], [],
  [-6685, 9338, 21660, 10420, 12824], [1514, -21977], [2160, 13274, 1704, -10559, 22861], []]
private def w6 : List Nat := [44902, 77588, 95725, 72210, 72861, 71965, 77737, 84789, 82313, 86008, 0, 44208, 80280, 80807, 77880, 83376, 82176, 78959, 75883, 76994, 0, 0, 44994, 72324, 79578, 71078, 88980, 75434, 89154, 75450, 0, 0, 0, 44993, 78334, 89568, 79047, 81458, 80628, 82126, 0, 0, 0, 0, 43565, 67673, 82908, 82368, 77362, 83979, 0, 0, 0, 0, 0, 44944, 76465, 86711, 71078, 82768, 0, 0, 0, 0, 0, 0, 44911, 73565, 80298, 75972, 0, 0, 0, 0, 0, 0, 0, 45000, 82569, 87313, 0, 0, 0, 0, 0, 0, 0, 0, 44697, 79060, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44979]
private theorem index6 : shiftIndexOk points E6 I6 9 = true := by decide
private theorem lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 5 = true := by decide
private theorem fast6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.fastRow E6 (SevenPointCertificate.resZ E6 A6 B6 w6)) = true := by decide +kernel
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true :=
  SevenPointCertificate.shiftRow_of_fast E6 A6 B6 w6 _ lengths6 fast6

/-! Shift 10. -/
private def E7 : List Nat := [1, 2, 3, 5, 6, 10, 16, 20]
private def I7 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (4, 12), (5, 13), (8, 14), (13, 0), (14, 4)]
private def A7 : List (List Int) := [
  [], [], [-765, -571], [],
  [-7259, -6619, -8926], [19368, -23932, 16437], [], [1207, 295],
  [], [-243, -181], [-1654, 2643], [-4902, -4440, -5975],
  [1704, 2284], [-5148, 166], [], [3231, -2293],
  [], [], [1688, -573, -214], [2057, 2762],
  [], [], [], [],
  [], [], [], [],
  [11208, -13779, 9536], [-6408, 596], [-1, 121], [-22, 29],
  [], [], [], [],
  [242, -387], [], [1532, -1089], [1293, -383, -456],
  [], [], [], [],
  [], [], [3710, -1157, -221], [],
  [], [], [], [],
  [], [], [-4292, -3896, -5247], [11726, -14484, 9992],
  [], [], [], [],
  [], [], [], [-1889, 591]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [], [-10490, -97, 25137, 6026], [-2889, 4281],
  [2097, -22142, 15061], [], [], [],
  [], [], [-10756, 25243, -15537], [20902, 19844],
  [], [2427, -24630, 16551], [], [],
  [], [], [27882, -8789], [-12092, -6871, 24800],
  [6191, -8805, -3652, 26155], [-13372, -7564, 26684], [18282, 17251], [],
  [], [], [], [-9711, -208, 23727, 5257],
  [-2978, -10088], [6152, -8825, -3666, 26657], [-12477, -7074, 24114], [2051, -20171, 13570],
  [], [], [], [-7546, 18033, -11083],
  [], [], [25705, -8682], [-2902, -9830],
  [5900, -8638, -3668, 25334], [], [], [],
  [], [], [], [-7967, 18630, -11222],
  [-9251, -105, 22650, 4946], [-2417, 3664], [], [],
  [], [], [], [],
  [], [-11362, -304, 27202, 6034], [6441, -9442, -3966, 28004], []]
private def w7 : List Nat := [45000, 83925, 119953, 79336, 105658, 59097, 81088, 118587, 0, 44994, 75190, 68623, 77605, 118673, 70285, 77680, 0, 0, 44837, 87815, 80639, 83193, 77267, 79576, 0, 0, 0, 45000, 69916, 112676, 93173, 85752, 0, 0, 0, 0, 44989, 81765, 88669, 94649, 0, 0, 0, 0, 0, 45000, 118277, 74722, 0, 0, 0, 0, 0, 0, 41942, 51113, 0, 0, 0, 0, 0, 0, 0, 44804]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 4 = true := by decide
private theorem fast7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.fastRow E7 (SevenPointCertificate.resZ E7 A7 B7 w7)) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7 fast7

/-! Shift 11. -/
private def E8 : List Nat := [1, 2, 4, 5, 9, 15, 16, 20]
private def I8 : List (Nat × Nat) := [(0, 10), (1, 11), (3, 8), (4, 13), (7, 12), (12, 0), (13, 1), (14, 5)]
private def A8 : List (List Int) := [
  [], [-901, -734], [1746, -2881], [-8791, -6016, 8332],
  [-105, 69], [], [527, 1683], [747, 1519],
  [], [1584, 111], [], [372, -1726],
  [-18125, -12612, 16840], [734, 2587], [], [],
  [], [], [-1062, -892], [],
  [], [], [-465, 866], [1239, -35],
  [], [], [], [-1143, 541],
  [], [-1769, 130], [655, 1310], [1369, -2268],
  [], [], [], [],
  [], [551, -10], [-2145, 158], [3478, 302],
  [], [], [], [],
  [], [-369, 50], [-14565, -10172, 13475], [-1557, 756],
  [], [], [], [],
  [], [], [217, -481], [],
  [], [], [], [],
  [], [], [], [-272, 480]]
private def B8 : List (List Int) := [
  [], [], [24504, -8916], [],
  [], [-5635, -25321, -4598, 4412], [-18621, -671, -13737], [-29696, -10146],
  [-20749, -1546, 22124], [], [], [],
  [], [5606, 10740], [-6303, -27241, -4919, 4574], [4086, -32918],
  [], [28751, -10529], [], [],
  [], [-24490, 14285], [], [-11862, -24080, 4717],
  [-12426, -24937, 4828], [-19894, -461], [-24723, -8500], [],
  [-19217, -1347, 20388], [], [], [-26438, -279, -20062],
  [-18720, -417], [2843, -23781], [-29432, 9867], [],
  [], [], [], [-20548, 12062],
  [], [], [], [-19126, -162, -14561],
  [-6525, -28377, -5125, 4779], [], [], [],
  [], [], [], [-6128, -26316, -4730, 4444],
  [4583, 8743], [-18622, -1320, 19831], [], [],
  [], [], [], [],
  [], [-28222, 9442], [-12734, -25972, 4878], []]
private def w8 : List Nat := [45000, 73813, 85435, 70875, 102468, 84324, 93049, 70616, 0, 44873, 73126, 100044, 52760, 112299, 78654, 64985, 0, 0, 44903, 85826, 71819, 79808, 119951, 82782, 0, 0, 0, 44919, 80661, 90950, 81282, 64572, 0, 0, 0, 0, 45000, 75137, 114896, 91004, 0, 0, 0, 0, 0, 44992, 58049, 75568, 0, 0, 0, 0, 0, 0, 44985, 76975, 0, 0, 0, 0, 0, 0, 0, 44984]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 4 = true := by decide
private theorem fast8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.fastRow E8 (SevenPointCertificate.resZ E8 A8 B8 w8)) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8 fast8

/-! Shift 12. -/
private def E9 : List Nat := [1, 3, 4, 9, 13, 15, 16, 20]
private def I9 : List (Nat × Nat) := [(0, 11), (2, 8), (3, 9), (7, 13), (11, 14), (12, 1), (13, 2), (14, 6)]
private def A9 : List (List Int) := [
  [572, 571], [11320, 15264, -9123], [], [842, 2512],
  [], [], [-158, 226], [1153, -1079],
  [], [], [772, 925], [782, 326],
  [74, 612], [], [762, -215], [],
  [], [], [-476, 187], [1012, -2768],
  [], [2673, -757], [-382, -481], [9486, 6006],
  [], [], [], [],
  [116, -166], [9355, 5980], [], [5707, 7717, -4599],
  [], [], [], [],
  [470, -365], [2125, -1224], [10187, 13733, -8169], [633, -1722],
  [], [], [], [],
  [], [376, 1106], [], [],
  [], [], [], [],
  [], [], [949, 642], [25, 374],
  [], [], [], [],
  [], [], [], [-92, -199]]
private def B9 : List (List Int) := [
  [], [], [-32748, -4054], [],
  [], [-28261, 14033], [6890, 18547], [-12979, -18584],
  [-24016, -3098], [], [], [],
  [], [26429, -7663], [1762, 27036, 2048, -9060], [-15814, 23888, 11669],
  [], [-13155, 28674], [], [],
  [], [-903, 31935, 2899], [25410, -7417], [-17365, -26077, -7137],
  [-14588, 22048, 10772], [-12451, -17811], [-19698, 13365], [],
  [], [], [], [-819, 30119, 2698],
  [1944, 28157, 2097, -9388], [6051, 16435], [-472, 24878, 2185], [-14120, -21370, -5120],
  [], [], [], [],
  [], [], [], [-22726, 11020],
  [], [], [], [],
  [], [], [], [1741, 26320, 1954, -8876],
  [-13734, 20783, 10176], [-11492, 25048], [], [],
  [], [], [], [],
  [2804, 25489, 1975, -7648], [-17535, 11936], [-13539, -20471, -4334], []]
private def w9 : List Nat := [44967, 68462, 65556, 78900, 75543, 70219, 100421, 94183, 0, 45000, 70164, 96349, 104643, 82139, 78952, 72155, 0, 0, 44986, 91233, 88804, 68160, 84946, 62072, 0, 0, 0, 45000, 85882, 81940, 81081, 68579, 0, 0, 0, 0, 44981, 119699, 65839, 83833, 0, 0, 0, 0, 0, 44931, 82026, 97502, 0, 0, 0, 0, 0, 0, 44933, 88934, 0, 0, 0, 0, 0, 0, 0, 44997]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 4 = true := by decide
private theorem fast9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.fastRow E9 (SevenPointCertificate.resZ E9 A9 B9 w9)) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9 fast9

/-! Shift 13. -/
private def E10 : List Nat := [2, 3, 4, 7, 12, 15, 16]
private def I10 : List (Nat × Nat) := [(1, 8), (2, 9), (3, 10), (6, 12), (10, 14), (12, 2), (13, 3)]
private def A10 : List (List Int) := [
  [], [], [7787, 828], [],
  [-30411, 9200], [], [-9343, -32143], [],
  [1406, 2], [20, 986], [2631, 4009], [],
  [-4401, -15112], [-8529, -7338, 11156], [], [],
  [804, -7], [54, 10], [], [-10954, -9496, 14307],
  [], [], [], [],
  [-5108, 1437], [-13291, -11597, 17350], [], [],
  [], [], [], [],
  [], [-1, 767], [1944, -142], [],
  [], [], [], [],
  [1252, 1627], [58, -3], [], [],
  [], [], [], [],
  []]
private def B10 : List (List Int) := [
  [], [], [], [],
  [], [-17059, -12797], [], [-29878, -4401, 3207],
  [], [], [], [],
  [-22155, 11377, 9568, -5580], [-16328, -12214], [], [-25508, -3941, 2979],
  [], [], [], [-9794, -13763, -21443],
  [-21838, 11130, 9725, -4977], [-16119, -22362], [-19067, 3270], [-13494, 5072],
  [], [], [], [],
  [], [-10347, -14642, -22640], [-24198, 12314, 10735, -5738], [-13404, -18575],
  [], [], [], [],
  [], [], [-23718, 11759, 10667, -5172], [-15128, 5720],
  [], [], [], [],
  [], [-10802, -15251, -23597], [-17249, 2991], [-20691, -3012, 2128],
  []]
private def w10 : List Nat := [45000, 73882, 116932, 82005, 69526, 97261, 63976, 0, 44899, 86197, 100137, 78299, 70464, 86656, 0, 0, 44967, 109609, 75732, 61998, 83993, 0, 0, 0, 43591, 63156, 77932, 74695, 0, 0, 0, 0, 45000, 106891, 104485, 0, 0, 0, 0, 0, 44788, 97913, 0, 0, 0, 0, 0, 0, 45000]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 4 = true := by decide
private theorem fast10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.fastRow E10 (SevenPointCertificate.resZ E10 A10 B10 w10)) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10 fast10

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 3, 4, 6, 7, 11, 15, 20]
private def I11 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (3, 11), (5, 12), (6, 13), (9, 14), (12, 3), (14, 7)]
private def A11 : List (List Int) := [
  [355, 821, 959], [-1327, -666], [422, -1230], [-403, -28],
  [], [438, -532], [294, 1388], [],
  [-10351, -19430], [], [1, 68], [-1519, -212],
  [2808, 6377, -3671, -19187], [362, -434], [62, 469], [-188, 1278],
  [-672, -720], [18549, -15165, 343], [], [],
  [304, 955, -529, -2614], [77, 151, 231], [24, 218], [-8077, 5436, -4989],
  [-828, -1643], [-665, -2202], [], [],
  [], [], [-244, -138], [-15121, 9682, -9296],
  [164, -3967], [197, -209], [], [],
  [], [], [], [],
  [-157, -525], [24, -147], [-1130, -1294], [-6320, -11951],
  [2155, 5059, -2860, -15008], [], [], [],
  [], [], [222, 214], [-535, -1750],
  [10604, -8604, 141], [207, 376, 452], [], [],
  [], [], [], [],
  [3049, -2586, 125], [1916, 3999, -2184, -12183], [112, -1638], [],
  [], [], [], [],
  [], [], [-4469, 2784, -2692], [-102, 105],
  [], [], [], [],
  [], [], [], [],
  []]
private def B11 : List (List Int) := [
  [], [], [], [-6979, 28550, -7648],
  [], [], [], [-21601, -6350],
  [24468, -12217], [17677, -14856, 3622, 20792], [], [],
  [], [], [], [],
  [-14565, 9796, 12074], [5775, -10705], [-6150, 24722, -6655], [14292, -12224, 2717, 17122],
  [], [], [], [],
  [], [-9147, -20358, -14430], [-11534, 6865, -22871], [],
  [-6259, 24688, -6676], [16131, -13943, 3092, 19364], [], [],
  [], [], [-18270, 12397, -14814, -2292], [1597, -4775, 30226, -7010, 9859],
  [4079, 9897, 29449, 966], [1622, -4702, 30745, -7060, 9971], [-12671, 7185, -24411], [6286, -11656],
  [], [], [], [],
  [-17918, -5365], [26207, -12929], [3514, 8469, 25295, 636], [1432, -4218, 26923, -6252, 8784],
  [-10366, 6297, -20567], [13310, -11791, 2425, 16195], [], [],
  [], [-16543, 11155, 13746], [], [-18329, 12423, -14942, -2739],
  [-10147, -22073, -15274], [-19512, 13253, 16300], [3575, 8026, 23970, 891], [1305, -3901, 25059, -5747, 8153],
  [], [], [], [],
  [], [], [], [-17977, 11882, -13567, -1625],
  [-9873, -21314, -14631], [1452, -4051, 24966, -6030, 8272], [], [],
  [], [], [], [],
  [], [], [-17681, 12251, -14853, -2189], [3677, 8860, 26412, 803],
  []]
private def w11 : List Nat := [44913, 70959, 85250, 73875, 70861, 77276, 119899, 94653, 58369, 0, 44999, 87169, 63826, 64019, 83771, 83863, 97257, 83892, 0, 0, 44591, 78037, 79592, 70968, 78656, 84417, 84837, 0, 0, 0, 44995, 90790, 90705, 78892, 84390, 65734, 0, 0, 0, 0, 44984, 90781, 87224, 78308, 89324, 0, 0, 0, 0, 0, 44995, 82613, 72381, 90626, 0, 0, 0, 0, 0, 0, 44198, 74025, 85459, 0, 0, 0, 0, 0, 0, 0, 43251, 80484, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 5 = true := by decide
private theorem fast11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.fastRow E11 (SevenPointCertificate.resZ E11 A11 B11 w11)) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11 fast11

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I1 w1 ++ shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (3121978, [78389, 77607, 92397, 73506, 86351, 62438, 69359, 72546, 68337, 87565, 81291, 79331, 111597, 78195, 76325, 77632, 88469, 71081, 77946, 87913, 75096, 70807, 68572, 68295, 82217, 83292, 90898, 76726, 83278, 79559, 64761, 87225, 81879, 80700, 79646, 73102, 79302, 61121, 73742, 63485]),
  (2974027, [74302, 108659, 72379, 48961, 120489, 72464, 56905, 43104, 88857, 82137, 61457, 78155, 86093, 39007, 106559, 116795, 83307, 62115, 86840, 25088, 38495, 87028, 92404, 58940, 73048, 75088, 65717, 52049, 45929, 76768, 68285, 79278, 66774, 61017, 63157, 63184, 74347, 126174, 106287, 86385]),
  (3120798, [125532, 71189, 101859, 77514, 82135, 68797, 100887, 87029, 81111, 89363, 38025, 61555, 70708, 93670, 58352, 81541, 74267, 80532, 125663, 65949, 79582, 73622, 84616, 115728, 83170, 108867, 49677, 54898, 110863, 101580, 102239, 49674, 63979, 61565, 35033, 45108, 70465, 87806, 26314, 80334]),
  (2979759, [102387, 66366, 94821, 61575, 80962, 69699, 92755, 73402, 78201, 76705, 42849, 76268, 72293, 81687, 65264, 100782, 91162, 69135, 127413, 78748, 100943, 67615, 85983, 127242, 73707, 65320, 62588, 43333, 97673, 69814, 72122, 30936, 58221, 61235, 46613, 69609, 72018, 54812, 12194, 105307]),
  (2694568, [59486, 70546, 76738, 77816, 75519, 42598, 78333, 86255, 65499, 31505, 47007, 76491, 69035, 68747, 23750, 46727, 107790, 74380, 68317, 97585, 98819, 93204, 82677, 49947, 62216, 82120, 54695, 75533, 25090, 48774, 67576, 97634, 90241, 54700, 32818, 72927, 47476, 83693, 79838, 50466]),
  (2977189, [50733, 79621, 55435, 58982, 103906, 66305, 22515, 89394, 60962, 66726, 94581, 79424, 49196, 84963, 58432, 103930, 62569, 105625, 51845, 76408, 75624, 95725, 47097, 132939, 67059, 71014, 98259, 101122, 82995, 77434, 87023, 97615, 62079, 35400, 81666, 43402, 71264, 57372, 77958, 92590]),
  (3061512, [22555, 96473, 31897, 103799, 98473, 105046, 132209, 83147, 107528, 93757, 84647, 68820, 71240, 74365, 75330, 36050, 81500, 83906, 91392, 49323, 91304, 53621, 57979, 80885, 97170, 65326, 90662, 51228, 61836, 58411, 94362, 94154, 76919, 93092, 78510, 63445, 79907, 42250, 77074, 61920]),
  (3111539, [95369, 32948, 77557, 101067, 99423, 107966, 68772, 55232, 30384, 45642, 75924, 89261, 46070, 120333, 85108, 57543, 76592, 97954, 95553, 53597, 68103, 72368, 98673, 52415, 89710, 59068, 85760, 73995, 91773, 98512, 58478, 91103, 78807, 85279, 76568, 102433, 60383, 68601, 94745, 92470]),
  (3007945, [68900, 80743, 64236, 127360, 58725, 64099, 22014, 80989, 94884, 62954, 105624, 76334, 68722, 72643, 83195, 81509, 56359, 100573, 101980, 103583, 74905, 92859, 76320, 71584, 80695, 86667, 36525, 57563, 47965, 82237, 54331, 36036, 42653, 95725, 98082, 100982, 108903, 61822, 75113, 51552]),
  (2845137, [65456, 23800, 78816, 50075, 25417, 71749, 80174, 81898, 84691, 48832, 77170, 33581, 74282, 50742, 82522, 74861, 66754, 90741, 75715, 84423, 22035, 69070, 103831, 88735, 54594, 74539, 84218, 48279, 99757, 27158, 75783, 99972, 112923, 121308, 88775, 50696, 67381, 72087, 92974, 69323]),
  (3087963, [59321, 80404, 118610, 98917, 77257, 68952, 108139, 80113, 50627, 98980, 91716, 64796, 56649, 48988, 56128, 92949, 53445, 53469, 30167, 82184, 89512, 30627, 108104, 100884, 89927, 76940, 76523, 92228, 60389, 85200, 82811, 66800, 49407, 85210, 113628, 108545, 50977, 118544, 65935, 63961]),
  (2906560, [72042, 83623, 66869, 53186, 50079, 59025, 70575, 21033, 60355, 65308, 86355, 64051, 83312, 56051, 109967, 30267, 44009, 54046, 80192, 90580, 104845, 82320, 26351, 76262, 53732, 59168, 68702, 83284, 98752, 87707, 109952, 55175, 119899, 48802, 66043, 116265, 94740, 96478, 73198, 83960]),
  (2828642, [82794, 77820, 126380, 88117, 67756, 65786, 111920, 80241, 71834, 71551, 93250, 57630, 42731, 39353, 69839, 91244, 40493, 66675, 13666, 71571, 81859, 13988, 71857, 61980, 81331, 67149, 95343, 66903, 68951, 98698, 55727, 81009, 44888, 58062, 98753, 86064, 54348, 96152, 47669, 67260]),
  (2952504, [80416, 43298, 90285, 44407, 39837, 52913, 80223, 67627, 105247, 78186, 66735, 45176, 70357, 83126, 101681, 82366, 75008, 99866, 35234, 72258, 48380, 84611, 85342, 98787, 65609, 69599, 74500, 72633, 83187, 26276, 81080, 64397, 104907, 148929, 69818, 55652, 62418, 64555, 94883, 82695]),
  (3004223, [51501, 106031, 31750, 87388, 94464, 107400, 98530, 86893, 100855, 98056, 80642, 40699, 92091, 73173, 89091, 18679, 92013, 79402, 86567, 52513, 97180, 45122, 91424, 83180, 64678, 37861, 85986, 76385, 58235, 94869, 103491, 70000, 52892, 87625, 77756, 45638, 70930, 43400, 94145, 55688])
]
private def row1 : MatrixRow := [
  (3009255, [65359, 79528, 97585, 67316, 77381, 80068, 71307, 69109, 67022, 85590, 77858, 80119, 78757, 66111, 81671, 84854, 67307, 67933, 86075, 77549, 83311, 87302, 72345, 62957, 70598, 82335, 72111, 80765, 88306, 67849, 81925, 89782, 76402, 71579, 91463, 62600, 69768, 53280, 60507, 55571]),
  (2919475, [86579, 81621, 54340, 40774, 94878, 60398, 77575, 23344, 90354, 87698, 65655, 96509, 77537, 44144, 100037, 130695, 77522, 55467, 105456, 41109, 64042, 56308, 95025, 78774, 68846, 51808, 49315, 50475, 39933, 62660, 62130, 105231, 52165, 77171, 59170, 89358, 93946, 98263, 89325, 83838]),
  (3186455, [122192, 66168, 83718, 64644, 91951, 66342, 93386, 75998, 91172, 74167, 47470, 44759, 68052, 77583, 64466, 79022, 111339, 74559, 114410, 90340, 85417, 66335, 77406, 112483, 99373, 116679, 54318, 60950, 117945, 92910, 116358, 50630, 57886, 80806, 47056, 71654, 76345, 83411, 29129, 87626]),
  (3031890, [92247, 47672, 73475, 75733, 118102, 92410, 73178, 74882, 24054, 55811, 95660, 81864, 36665, 109457, 101666, 62679, 89143, 109871, 70793, 71430, 71475, 71800, 89032, 27971, 76139, 46099, 81544, 73577, 73002, 103561, 73180, 78970, 75537, 104851, 70497, 65012, 67826, 72940, 61419, 90666]),
  (2841162, [58009, 47249, 81800, 85586, 78327, 73407, 90062, 86509, 93308, 9705, 36127, 79312, 82023, 62356, 34030, 63914, 94699, 101344, 75049, 69209, 113343, 72390, 82338, 56055, 67762, 85307, 53222, 109604, 41270, 38500, 57932, 100197, 83026, 53277, 61796, 81338, 64144, 78511, 69191, 69934]),
  (3178212, [76847, 77866, 58150, 54837, 121643, 55015, 29266, 98258, 86472, 59082, 99125, 82138, 47897, 81374, 54338, 86396, 62070, 64794, 60232, 96689, 96311, 75488, 57354, 140971, 76788, 85538, 95113, 101845, 96346, 72013, 59901, 97420, 80348, 56455, 97343, 66351, 91023, 59945, 110458, 108712]),
  (2885734, [85001, 110768, 52019, 63902, 42870, 93494, 58576, 111244, 69850, 75890, 91786, 105785, 80057, 104632, 32888, 95965, 76990, 16926, 84502, 74441, 64616, 55366, 45633, 32593, 89917, 62887, 71289, 71663, 69307, 50871, 77275, 61843, 101801, 84361, 55295, 78637, 41938, 88339, 67156, 87361]),
  (2925145, [82326, 26347, 56797, 55827, 58790, 90926, 70837, 105984, 78904, 117317, 48670, 88153, 69327, 80602, 79999, 63804, 87361, 46414, 33023, 65883, 57711, 107970, 88598, 58164, 69296, 107611, 99769, 76588, 60456, 104703, 65412, 54852, 65548, 33103, 65635, 103898, 117180, 53260, 70812, 57288]),
  (2979468, [81093, 82875, 69077, 136110, 59791, 64529, 35415, 97958, 88497, 61606, 81989, 84750, 78418, 58589, 88033, 88682, 47159, 113945, 99823, 111403, 65990, 82850, 55832, 66214, 82136, 78474, 45746, 53995, 56671, 82125, 42772, 35780, 45992, 91066, 85248, 95235, 90656, 56316, 90798, 45830]),
  (2791704, [78045, 36378, 84421, 39462, 20924, 70797, 63298, 64491, 86566, 55315, 70584, 36268, 77730, 77916, 73662, 65481, 70768, 92852, 51867, 76098, 32929, 68244, 98254, 100382, 74164, 63153, 86189, 30242, 87678, 32874, 80123, 74822, 105287, 120100, 100798, 41442, 71879, 73357, 99557, 57307]),
  (2946571, [75328, 86779, 112096, 103852, 68567, 59930, 97082, 76065, 74036, 99004, 105659, 49189, 63642, 64027, 66012, 80139, 50174, 67106, 12976, 76721, 77853, 18954, 100387, 84079, 58947, 79467, 95893, 86278, 65715, 73134, 60828, 80578, 46130, 71186, 90334, 87418, 54941, 109612, 34664, 81789]),
  (2988310, [63862, 81784, 63661, 79032, 63678, 73159, 84721, 30371, 51835, 76963, 66318, 77226, 95476, 66420, 82635, 28936, 37838, 88745, 78158, 81718, 86667, 90765, 21384, 78494, 41222, 60952, 76135, 79854, 90093, 85912, 96357, 49683, 133814, 67417, 79188, 110910, 107515, 118797, 64293, 76322]),
  (3115609, [65117, 85260, 89971, 115746, 64874, 75076, 107705, 74655, 38636, 89299, 104407, 42778, 67858, 62798, 73872, 104264, 68347, 65205, 29469, 77107, 79311, 46082, 109086, 91774, 75817, 86111, 99764, 84386, 72906, 76486, 79954, 74781, 51312, 60567, 110201, 107174, 46022, 110958, 61474, 88999]),
  (2980221, [86423, 101952, 53106, 65099, 13252, 98971, 80122, 87870, 79953, 76874, 99980, 123077, 80653, 95151, 28694, 106530, 73537, 47895, 94582, 46893, 61678, 57317, 53503, 42221, 71925, 62622, 76096, 104598, 80172, 75233, 90098, 54841, 76530, 95806, 58635, 58219, 55050, 69219, 88206, 107638])
]
private def row2 : MatrixRow := [
  (3022222, [62695, 81050, 90072, 61724, 73080, 78427, 74479, 68866, 83026, 82022, 81571, 88677, 67930, 76461, 77619, 68920, 82569, 68265, 74075, 91465, 83041, 83901, 79752, 64285, 61349, 77109, 77020, 82854, 106147, 61609, 61443, 78400, 61703, 75396, 69029, 77427, 78143, 82734, 69999, 57888]),
  (2944137, [75859, 107556, 50669, 46872, 99531, 38465, 74299, 33410, 87164, 66483, 60070, 78298, 70927, 62596, 97362, 118131, 92837, 54523, 83323, 38128, 32646, 103073, 74721, 72595, 80003, 59644, 71797, 65059, 40750, 86316, 72574, 110971, 43545, 101273, 59310, 94133, 85818, 108798, 71751, 72857]),
  (3037883, [78201, 99018, 68058, 77745, 49285, 111773, 71213, 110615, 87338, 43553, 98466, 106776, 82104, 84057, 35544, 104766, 77765, 53163, 95972, 33915, 64241, 37918, 33840, 29257, 76775, 81114, 92037, 92299, 85504, 57181, 91671, 68312, 90218, 86071, 79073, 75359, 78008, 75973, 77215, 96490]),
  (3239003, [84001, 47471, 91362, 75915, 108189, 98583, 87088, 76978, 35175, 62447, 100730, 82820, 57625, 109303, 88677, 71907, 101012, 114031, 83355, 65404, 67808, 89458, 101649, 39465, 75538, 58476, 61008, 55643, 95274, 115306, 65085, 74959, 88739, 79241, 95970, 99911, 49520, 68830, 104893, 110157]),
  (2773231, [50299, 51352, 81280, 85554, 82481, 52680, 68684, 74915, 62957, 37249, 40898, 57215, 114192, 62216, 37459, 72793, 113263, 101346, 64723, 81117, 87640, 64505, 96045, 50280, 52509, 101550, 53813, 114617, 43787, 53436, 95692, 85452, 68911, 45840, 37374, 68448, 37415, 67472, 94682, 61090]),
  (3107976, [35804, 96490, 42410, 92340, 104762, 112703, 97475, 97103, 113935, 98474, 71621, 58817, 83721, 106660, 100148, 25943, 90010, 77593, 83323, 67861, 95157, 74210, 77471, 100044, 93610, 27321, 96271, 53075, 53509, 56241, 108819, 77761, 54075, 82138, 75284, 51607, 67019, 69386, 76679, 61106]),
  (3084917, [60633, 67397, 75500, 67071, 82849, 79545, 90335, 38703, 54617, 78373, 82413, 81211, 95302, 56981, 81523, 48679, 33628, 88026, 88906, 114305, 65449, 81193, 27584, 80028, 65209, 64793, 84664, 100640, 61221, 95247, 116228, 66087, 138135, 71221, 75101, 114189, 89570, 109372, 47734, 65255]),
  (3015671, [111889, 31624, 56416, 62088, 67375, 104793, 76651, 89461, 84577, 99975, 56173, 80637, 84637, 61933, 75335, 70001, 91707, 33025, 25866, 61200, 87177, 116198, 73224, 71019, 83062, 99242, 93569, 60628, 60598, 96847, 64526, 63066, 79334, 48157, 86636, 102972, 116311, 42272, 85542, 59928]),
  (2949370, [80014, 98904, 59067, 130147, 52511, 76574, 15327, 91978, 78643, 67613, 89800, 66181, 77977, 44867, 95428, 81134, 57519, 115830, 89714, 102174, 82985, 75829, 68813, 65704, 67683, 88189, 35581, 42615, 67061, 72589, 60157, 36357, 47694, 87766, 85596, 95102, 91756, 62430, 83984, 60077]),
  (2790190, [60503, 34265, 84667, 61277, 36356, 65813, 57371, 73288, 83114, 59197, 54465, 26016, 77634, 66370, 82360, 71398, 75922, 81328, 67647, 70299, 36172, 67231, 90784, 95250, 65163, 68839, 103737, 49835, 95621, 24601, 64891, 66712, 113873, 135661, 88222, 53952, 57422, 57334, 89674, 75926]),
  (2891104, [86533, 44877, 27856, 69739, 70249, 80786, 81864, 101624, 59787, 107922, 37692, 81409, 54098, 68646, 101003, 62975, 72889, 38271, 56974, 46721, 73704, 106902, 81346, 55105, 87017, 113395, 88927, 96991, 63454, 75265, 50953, 57290, 85076, 49699, 105742, 97840, 90855, 43026, 57477, 59125]),
  (2836937, [65022, 80109, 74983, 60124, 55331, 76765, 83053, 24366, 41796, 80528, 90996, 50143, 90892, 47654, 92562, 35954, 46379, 77231, 69882, 103460, 70534, 72407, 23115, 68178, 73821, 50953, 67483, 79533, 75573, 88442, 105549, 61904, 114698, 46228, 50192, 92497, 101096, 90695, 63883, 92926]),
  (3169457, [95662, 45053, 67443, 84962, 92840, 72281, 91850, 61786, 51927, 37313, 103967, 108827, 58134, 121109, 80182, 51943, 72365, 95375, 79520, 78596, 63252, 86479, 115348, 48368, 109047, 46573, 70261, 61378, 98176, 124378, 59145, 80317, 86175, 74839, 72823, 88010, 63158, 75288, 97938, 97369])
]
private def row3 : MatrixRow := [
  (3162660, [78055, 97629, 100716, 72746, 73877, 80938, 76455, 90763, 70083, 67581, 89369, 87574, 87357, 68114, 79699, 67789, 95817, 73197, 78225, 77372, 70549, 90816, 84772, 77241, 67255, 77609, 83660, 79670, 84676, 64137, 73919, 82532, 81545, 68523, 82705, 75067, 89479, 76296, 73430, 65423]),
  (3065820, [41402, 93826, 39889, 99948, 98192, 107785, 98595, 86875, 115497, 108355, 94121, 54544, 86333, 72552, 96805, 22321, 78891, 72410, 90349, 65704, 103091, 48838, 79373, 82445, 85024, 59523, 104784, 61080, 63632, 68084, 94317, 80128, 55112, 78608, 53613, 44946, 64386, 58432, 97451, 58559]),
  (2997234, [91997, 105752, 47459, 63033, 42317, 112546, 66973, 84319, 81183, 66544, 95527, 116786, 63525, 110871, 30100, 105134, 65555, 43472, 95236, 59274, 61451, 28186, 50774, 33316, 76800, 80194, 84674, 98356, 86700, 50377, 99029, 42279, 80910, 89477, 78283, 79861, 64300, 73769, 99572, 91323]),
  (3078139, [96916, 42613, 89448, 78779, 96656, 85431, 66478, 79096, 37571, 60526, 92348, 88498, 57418, 120598, 72805, 48390, 77266, 97768, 89942, 61385, 81355, 86686, 102879, 39187, 86648, 28807, 73794, 49072, 99249, 121189, 46221, 90348, 86264, 91226, 59348, 96935, 39218, 77247, 100246, 82288]),
  (3113070, [71618, 84451, 59944, 55718, 104272, 73115, 35282, 101243, 82421, 57974, 83951, 84104, 42508, 65474, 74452, 99806, 46296, 83761, 49100, 88419, 105918, 93905, 41145, 139857, 64411, 82109, 92761, 101430, 82209, 96667, 68962, 101923, 84370, 68781, 85257, 51263, 57288, 46893, 98232, 105780]),
  (2955675, [72724, 83875, 116055, 107706, 69542, 69835, 105550, 89537, 55714, 88802, 93253, 47721, 57089, 57922, 64652, 105485, 51227, 75559, 16382, 61216, 87112, 21797, 81874, 83626, 75052, 80083, 99889, 71038, 57068, 83697, 60058, 68454, 55022, 63801, 96204, 93633, 49982, 123784, 49989, 63666]),
  (2995063, [62463, 89787, 71620, 81206, 68908, 67990, 79624, 26152, 46401, 95651, 64409, 95151, 97066, 62587, 92338, 41138, 30126, 106800, 66844, 83893, 80227, 63768, 23036, 64238, 68750, 85067, 78135, 61888, 88749, 74900, 110926, 74460, 130358, 52833, 64215, 105507, 100477, 94411, 54609, 88355]),
  (2884784, [101318, 8394, 46111, 60335, 55439, 98260, 74077, 89964, 82053, 123546, 64050, 85295, 87658, 72536, 89665, 64580, 85323, 57316, 27690, 55649, 65028, 113937, 75535, 63328, 63730, 95808, 80209, 86431, 73481, 71247, 57608, 69012, 58055, 30962, 63197, 102799, 82036, 63350, 70553, 69219]),
  (2919156, [73359, 75219, 53156, 141258, 59962, 63073, 39732, 86318, 89302, 73798, 107670, 53740, 74645, 48654, 68317, 84313, 49107, 80906, 93323, 111251, 66741, 102342, 71653, 68521, 75298, 77372, 13302, 69648, 77550, 66073, 37237, 55494, 46885, 89538, 75537, 88582, 104394, 61565, 82523, 61798]),
  (2904692, [50860, 72916, 96505, 122608, 53713, 63326, 36013, 91641, 70587, 92169, 89738, 53210, 77377, 58379, 85336, 79928, 57255, 77036, 104827, 92594, 57705, 84241, 58443, 57956, 87327, 77156, 8328, 76180, 53229, 86619, 50157, 53362, 59007, 77103, 62049, 65119, 116174, 65842, 91384, 91293]),
  (2864507, [81825, 28821, 35712, 52048, 53786, 88792, 83131, 92526, 81593, 115014, 53290, 89131, 66535, 70196, 64253, 67059, 91601, 49701, 34685, 57321, 63736, 114071, 83776, 56114, 86654, 76356, 89436, 74366, 66235, 96331, 65682, 43519, 67910, 33361, 99797, 97065, 112099, 47255, 67480, 66244]),
  (2758745, [63274, 70260, 82990, 75677, 68410, 46387, 82688, 73511, 85646, 21752, 21731, 62681, 96592, 96140, 43806, 62607, 70755, 79177, 76893, 89231, 92114, 68255, 97423, 48180, 61724, 89877, 56021, 106623, 24722, 73420, 73700, 101540, 83889, 39724, 77708, 64045, 52823, 57094, 66735, 52920])
]
private def row4 : MatrixRow := [
  (3048095, [64009, 87575, 96382, 69585, 75987, 72885, 76915, 68196, 61630, 89972, 80447, 86898, 89269, 73448, 72532, 70812, 80170, 68885, 80433, 79556, 76746, 85877, 79972, 66673, 65658, 81841, 70171, 77526, 97558, 72355, 70508, 90118, 74167, 75810, 93777, 62396, 75126, 59357, 67381, 59492]),
  (2879357, [87959, 77259, 56939, 47444, 97687, 91365, 65095, 26601, 72218, 69847, 49436, 80956, 106088, 34832, 99643, 108476, 81133, 39086, 84603, 40288, 61339, 77096, 93103, 82669, 58008, 52125, 56706, 60737, 46560, 98069, 60448, 92950, 52701, 79931, 71904, 53890, 71331, 114032, 95258, 83545]),
  (3103752, [117682, 74752, 85039, 79651, 98786, 77041, 116894, 89329, 92181, 65720, 45930, 62643, 71888, 65437, 56466, 100018, 68326, 85007, 101408, 75938, 75631, 91859, 82592, 112850, 93524, 91924, 52104, 63190, 112726, 96525, 97534, 32132, 79586, 69296, 44854, 39849, 69699, 74357, 18760, 74624]),
  (2881865, [83422, 78234, 54393, 62030, 109301, 85437, 76356, 2518, 90623, 70283, 60583, 76192, 77352, 41006, 81982, 125036, 95477, 41315, 76869, 46780, 63800, 72988, 76123, 69304, 62482, 56012, 60183, 44832, 61740, 65555, 51304, 103170, 61717, 81380, 66591, 71373, 102492, 102370, 96532, 76728]),
  (3093187, [74742, 66441, 50738, 66684, 101692, 40052, 25524, 95643, 80868, 76409, 82609, 90719, 39339, 89473, 57494, 82506, 62012, 76666, 61222, 77603, 103985, 73436, 53142, 142344, 63341, 66861, 87526, 104434, 89411, 88090, 72865, 111371, 85736, 50958, 94356, 47834, 89523, 68362, 104110, 97066]),
  (3061284, [33796, 104563, 52989, 75410, 93736, 126954, 101905, 89911, 105284, 105825, 70886, 57729, 81517, 92713, 83605, 26484, 65078, 78749, 86116, 64869, 108762, 61810, 88502, 97522, 80996, 36593, 82016, 59668, 48893, 57285, 99770, 67825, 44055, 99129, 73030, 69707, 78469, 57369, 89099, 62665]),
  (3046049, [98367, 102839, 63109, 70871, 43638, 102643, 64401, 86799, 83443, 90785, 101713, 112101, 75403, 109148, 27107, 103790, 67096, 36641, 90295, 60369, 43463, 38848, 47699, 45188, 86410, 87423, 72193, 98234, 72585, 60575, 106377, 65858, 96715, 95686, 57620, 78070, 53205, 68269, 86446, 94627]),
  (3221604, [90711, 48114, 73756, 93120, 121601, 85986, 87722, 81544, 33459, 68680, 88966, 76549, 41246, 113166, 114564, 66933, 79007, 94934, 88041, 74073, 62671, 74926, 111093, 26518, 88008, 70310, 68231, 65681, 91602, 99528, 59744, 91073, 103200, 81176, 77046, 100213, 47935, 77894, 89809, 112774]),
  (2913618, [70807, 35571, 79612, 34773, 20802, 60520, 64909, 82558, 90387, 55038, 68628, 27276, 86917, 77007, 94947, 71890, 73884, 89276, 61499, 76661, 53830, 74125, 93802, 98805, 86441, 72352, 87338, 54097, 91058, 35141, 72041, 76556, 111993, 136583, 96033, 65213, 56153, 72358, 88167, 68570]),
  (2962128, [65880, 85912, 122954, 97956, 68470, 58836, 101692, 85593, 60335, 97562, 91932, 52799, 65546, 69145, 57197, 87903, 57215, 70461, 28569, 73700, 79605, 31008, 83144, 87691, 77168, 86746, 99768, 74554, 57071, 82668, 36331, 57698, 48210, 63707, 90008, 83360, 56336, 129309, 57059, 81030]),
  (2889104, [99310, 46257, 80904, 38913, 26586, 49119, 79590, 89578, 84010, 61504, 66326, 55139, 82990, 59948, 91674, 70937, 63021, 96422, 58476, 85829, 37271, 64417, 93652, 90622, 71988, 59145, 102042, 40854, 87424, 14773, 86088, 92819, 85112, 118167, 84539, 72586, 76789, 57062, 82214, 85007])
]
private def row5 : MatrixRow := [
  (3033735, [62964, 69674, 91942, 60059, 76405, 80196, 70186, 59293, 68698, 94384, 83256, 81417, 83326, 72402, 71145, 77209, 79895, 73631, 79519, 92332, 89689, 77389, 75502, 64710, 91505, 82202, 78185, 81676, 90255, 69140, 62355, 79400, 71221, 81681, 72676, 64064, 76741, 72326, 75522, 49563]),
  (2948942, [69102, 88561, 53003, 54054, 107183, 56639, 62685, 33729, 92940, 83499, 53654, 103002, 87805, 38272, 84361, 117885, 71205, 57396, 89383, 44440, 46906, 72670, 102931, 74178, 58971, 63502, 79147, 51407, 31358, 99752, 60019, 106121, 60841, 93943, 58197, 78232, 82567, 118137, 92316, 68949]),
  (3053548, [94665, 95265, 66357, 70975, 80077, 64929, 98402, 84277, 67474, 71938, 42187, 70710, 65723, 69132, 54510, 85992, 87016, 89530, 102781, 83989, 69539, 56358, 92251, 114289, 96493, 107184, 49051, 45068, 128064, 92085, 90578, 50951, 70015, 75456, 33638, 75561, 78119, 69966, 25978, 86975]),
  (2831007, [48592, 81231, 72566, 76878, 70391, 57360, 96534, 75096, 72228, 17630, 23577, 76322, 91093, 74344, 55592, 63882, 85249, 91600, 59549, 82112, 121814, 84321, 81629, 46672, 61318, 111613, 43656, 107265, 29730, 50788, 78307, 81108, 70385, 68663, 62492, 73558, 57356, 64280, 87620, 76606]),
  (3103128, [92867, 77939, 49958, 53840, 99981, 44032, 37346, 90426, 71361, 76000, 90294, 81052, 53217, 91329, 68017, 91407, 65210, 100887, 34740, 81568, 102035, 82994, 40879, 146221, 69965, 73949, 90940, 111032, 75011, 87965, 64868, 98565, 78172, 87929, 65879, 47976, 81980, 50692, 97060, 97545]),
  (3056006, [35803, 103531, 45365, 100615, 90511, 105253, 118377, 93316, 99768, 105913, 106560, 46868, 79400, 62820, 97877, 23127, 83400, 66624, 95309, 48683, 87653, 46585, 87692, 87281, 66895, 72869, 98752, 53960, 58784, 76365, 74747, 96224, 82148, 84333, 57532, 52500, 73057, 30573, 85679, 73257]),
  (2955785, [78451, 89877, 87805, 67834, 43592, 91361, 63584, 115183, 77983, 81293, 88513, 101622, 81282, 96531, 44450, 86299, 69962, 32765, 93698, 61654, 34414, 42477, 46838, 35504, 89722, 56713, 62371, 109918, 69994, 70353, 100931, 71575, 72828, 89267, 38727, 55679, 80027, 78818, 89824, 106066]),
  (2984374, [92485, 89024, 71283, 153342, 46600, 60866, 19867, 78730, 99799, 76454, 101049, 56512, 76762, 57642, 81549, 76131, 77032, 88957, 95245, 106197, 73905, 102896, 67748, 60012, 76694, 73925, 27777, 59826, 56815, 73395, 43763, 45363, 62418, 81209, 95503, 63182, 98328, 63444, 74044, 78601]),
  (2781126, [64335, 20348, 85168, 58059, 40670, 48160, 71169, 79778, 103320, 61213, 52459, 42887, 68725, 77488, 102187, 79537, 56203, 77421, 60921, 75391, 35864, 59522, 78759, 87559, 50030, 75260, 94197, 48505, 98087, 39072, 86488, 74078, 109161, 113989, 88641, 62721, 47914, 62151, 89186, 54503]),
  (3038592, [82303, 88451, 122723, 101137, 64894, 66481, 93585, 75068, 72230, 85698, 96131, 52174, 69918, 57599, 64696, 82532, 57743, 58576, 13633, 62822, 83580, 38952, 91882, 86681, 84602, 77230, 92383, 85131, 77611, 77430, 79365, 77063, 38912, 60893, 115049, 106630, 44922, 117668, 51712, 82502])
]
private def row6 : MatrixRow := [
  (3001050, [81318, 86743, 97032, 63174, 69083, 79032, 66709, 64865, 63711, 72797, 74197, 92386, 86231, 72188, 101130, 60411, 76829, 73060, 74028, 66642, 86254, 66863, 73661, 81238, 90807, 76880, 70847, 84331, 80492, 63631, 69284, 81740, 65430, 72187, 69596, 65522, 83104, 67829, 67904, 61884]),
  (3066228, [120061, 81962, 82288, 60546, 84532, 88501, 101894, 76802, 75879, 76042, 43700, 52287, 56872, 70296, 35994, 70993, 84706, 73449, 122350, 93022, 77267, 79656, 82123, 107502, 70093, 108958, 60388, 57862, 108811, 102657, 79643, 50607, 51382, 82977, 47397, 60169, 93854, 77567, 30490, 84649]),
  (3232789, [93378, 57075, 98941, 82906, 110985, 79461, 87468, 70155, 47864, 74441, 95084, 88239, 39171, 115127, 91931, 63092, 94429, 90459, 61118, 63917, 84333, 87513, 110338, 43911, 76438, 52959, 37915, 68409, 88581, 93365, 80436, 78154, 113179, 110620, 69210, 99975, 64770, 61623, 100848, 104971]),
  (2733656, [58288, 85189, 58430, 75213, 73802, 43578, 88204, 72510, 73543, 29095, 43813, 64089, 67037, 53657, 46157, 40318, 114936, 88663, 51998, 83741, 84807, 86921, 81993, 32805, 58086, 117140, 54843, 114315, 53436, 48852, 72479, 81618, 64644, 50954, 57561, 74947, 52939, 68602, 87438, 77015]),
  (3056851, [46154, 71833, 62228, 62230, 84512, 67614, 44951, 110257, 71415, 75679, 66375, 85011, 53476, 71198, 77825, 104664, 60209, 87479, 61868, 95830, 93674, 70720, 40343, 133915, 71310, 61510, 74865, 96702, 92685, 93297, 55773, 96281, 66353, 51461, 83222, 48357, 74218, 52720, 103350, 135287]),
  (3019523, [47849, 87690, 34645, 106582, 84597, 72942, 115383, 98792, 89573, 100135, 95453, 43918, 99960, 97225, 80357, 35462, 100512, 71911, 98764, 40935, 98564, 61261, 62479, 97738, 80068, 34382, 96474, 51694, 56923, 78611, 92389, 78876, 71203, 65952, 81189, 38329, 74931, 59577, 89454, 46744]),
  (2940791, [89150, 8287, 51306, 51117, 51426, 95163, 77201, 93377, 86214, 122106, 53992, 97118, 67823, 70503, 83701, 84008, 90834, 53520, 42158, 66915, 74419, 112652, 76767, 54996, 75882, 86912, 87269, 72997, 65603, 84688, 80508, 61188, 57431, 32877, 91032, 108092, 108146, 48167, 69808, 55438]),
  (2966592, [73719, 80116, 49107, 121762, 48948, 45898, 26117, 78645, 115169, 50372, 114826, 73599, 74663, 75429, 95706, 74293, 70313, 91777, 99693, 103509, 64508, 89501, 72523, 69103, 93593, 77928, 38725, 63993, 59473, 85911, 44527, 43577, 52172, 87707, 95009, 93828, 84105, 73723, 60434, 52591]),
  (2923159, [55010, 87603, 76565, 68794, 77091, 71311, 78117, 28226, 50927, 78592, 73561, 45425, 91109, 64120, 89173, 45349, 31834, 66298, 82255, 103456, 74639, 83214, 26526, 71522, 38177, 52860, 87948, 94611, 95701, 77271, 103003, 55777, 123038, 48833, 56306, 127042, 87236, 101638, 68459, 84542])
]
private def row7 : MatrixRow := [
  (3094048, [71396, 83838, 96245, 58143, 74441, 79359, 61620, 67110, 65469, 82847, 79480, 76759, 97568, 73784, 88951, 75592, 93404, 75420, 82196, 83393, 84061, 64649, 71933, 70189, 89868, 87071, 86460, 82450, 81834, 80455, 68852, 74034, 77274, 75850, 84596, 69950, 79872, 63579, 76972, 57084]),
  (2947663, [20070, 96729, 58753, 81678, 75115, 110677, 110945, 81440, 113955, 93009, 87040, 41976, 69874, 73762, 96776, 26469, 87665, 76088, 84550, 67749, 81128, 61265, 69597, 77943, 83355, 27031, 80649, 66798, 61106, 93021, 94086, 91756, 51080, 75375, 51954, 49251, 72199, 48981, 72761, 84007]),
  (2941095, [77785, 86450, 45458, 52697, 24904, 103383, 73483, 109660, 66207, 65223, 117638, 94488, 90568, 100922, 36331, 103413, 74516, 45595, 93413, 28217, 80064, 44384, 54519, 32174, 54997, 71833, 62591, 102255, 82531, 70611, 94167, 52510, 81806, 94487, 72188, 56667, 79785, 91452, 74913, 96810]),
  (3092147, [102252, 37845, 101874, 89985, 129320, 85370, 83511, 83855, 53112, 39266, 89764, 77161, 26087, 110263, 99310, 57740, 65289, 86785, 93742, 66595, 50435, 61695, 81504, 24964, 85044, 58668, 77630, 68273, 98361, 103464, 66217, 95368, 83863, 73870, 92023, 99377, 61799, 63833, 87793, 78840]),
  (2784289, [79502, 90201, 86160, 66217, 91772, 26587, 110078, 67247, 70102, 34558, 25384, 71949, 89141, 85338, 53615, 64976, 73815, 94502, 50338, 84662, 105157, 78588, 68883, 40282, 70941, 95687, 46496, 96582, 20027, 51025, 80136, 70531, 78088, 59267, 57164, 60662, 59869, 46533, 104906, 77321]),
  (3083046, [60631, 83332, 125695, 107710, 50178, 53788, 108930, 66088, 58002, 99107, 104494, 62930, 58840, 73818, 47020, 90680, 70439, 63476, 27301, 62778, 72917, 52499, 100464, 101883, 89887, 74862, 92484, 87139, 55203, 93003, 80878, 74181, 48890, 75348, 117283, 90919, 46464, 117268, 54086, 82151]),
  (3071910, [68336, 76380, 67780, 78094, 78603, 61378, 83689, 40653, 60495, 87857, 80323, 93448, 102775, 51160, 73070, 32105, 24848, 95879, 82976, 91778, 69112, 81237, 36114, 76010, 56911, 66022, 83936, 92886, 81821, 79623, 104030, 73441, 134277, 66010, 68795, 111276, 102864, 117324, 59714, 78880]),
  (2906669, [89048, 86753, 63857, 136392, 54928, 65294, 18914, 83767, 91741, 75344, 100531, 78555, 78430, 53798, 88222, 88223, 54923, 112873, 90326, 106418, 68023, 91554, 62145, 54677, 65188, 75989, 43309, 42166, 52108, 68121, 72861, 45036, 29499, 81042, 83713, 82648, 82674, 63227, 76212, 48140])
]
private def row8 : MatrixRow := [
  (3078424, [84456, 78452, 90828, 81993, 56843, 83991, 77392, 62490, 65898, 78949, 73850, 89821, 86671, 65665, 87789, 75702, 84476, 66172, 76957, 86548, 86772, 77047, 69598, 79624, 96266, 71768, 81182, 83731, 89849, 69954, 56221, 85217, 76659, 75020, 74712, 67030, 72194, 64856, 84797, 60984]),
  (2916755, [74771, 94935, 32302, 84065, 105474, 63075, 56109, 17140, 97236, 88440, 40741, 81775, 100571, 69061, 98552, 121351, 99713, 50566, 63914, 56947, 45730, 84961, 88674, 63178, 51432, 46085, 65064, 57765, 71724, 77457, 53967, 95033, 66756, 87675, 79472, 56446, 62434, 108278, 65210, 92676]),
  (2993496, [121055, 54108, 87172, 65295, 84815, 70353, 94778, 70606, 84342, 71870, 62173, 61868, 65539, 61554, 54559, 87909, 96322, 80755, 133316, 71658, 89427, 78861, 80877, 111505, 80134, 95071, 54011, 60935, 109696, 84254, 100346, 35620, 54987, 57503, 35877, 44448, 59450, 76405, 17721, 86321]),
  (3076077, [106153, 88561, 71998, 44240, 85679, 71092, 107579, 73776, 92861, 55472, 57436, 70229, 73080, 81871, 56156, 79901, 86452, 85246, 102950, 75259, 61038, 65030, 100380, 122096, 94771, 107153, 45003, 67462, 130580, 103634, 81066, 44859, 64359, 62596, 51260, 58878, 75007, 73231, 27070, 74613]),
  (3049359, [93221, 72828, 41438, 42893, 95073, 36638, 47291, 114627, 56088, 91253, 92146, 91574, 65695, 69755, 62414, 82712, 65817, 95255, 68221, 113312, 85205, 58576, 67638, 124595, 57550, 50781, 92147, 81090, 78412, 47602, 64977, 120034, 65137, 49138, 84875, 61046, 91944, 56397, 89994, 123970]),
  (3146644, [48691, 102154, 53004, 91932, 113599, 100717, 106070, 106908, 117581, 102880, 74414, 50505, 104191, 93697, 86470, 22487, 78504, 80046, 83421, 51862, 91751, 70856, 63753, 82255, 108974, 45251, 91764, 51761, 73762, 62651, 108562, 81582, 45122, 76712, 71816, 64348, 66659, 69237, 95864, 54831]),
  (2676470, [59091, 36901, 91064, 44400, 40787, 61668, 65934, 62312, 62050, 56869, 59653, 26918, 59462, 70048, 72226, 64386, 67282, 79779, 80966, 58895, 28603, 73458, 80521, 93467, 77338, 81514, 96446, 29061, 73040, 28446, 69254, 59165, 98021, 119912, 103832, 45587, 66673, 65177, 96279, 69985])
]
private def row9 : MatrixRow := [
  (2946525, [70230, 84114, 93079, 70079, 69093, 65974, 75935, 77139, 74498, 75805, 76606, 100567, 68553, 75207, 89827, 68752, 64569, 53199, 75037, 77605, 73236, 85651, 82031, 77003, 80190, 69011, 74036, 84622, 86778, 68263, 70142, 71501, 76152, 65775, 67164, 54899, 66735, 71008, 65387, 51073]),
  (3110211, [71362, 87310, 40979, 58183, 94651, 53087, 79091, 21343, 116730, 71413, 53263, 85420, 87403, 65519, 111016, 123653, 98160, 56750, 91477, 50114, 60548, 69312, 90068, 75729, 77953, 74793, 56606, 81369, 55183, 110966, 65068, 104365, 64932, 87158, 96430, 77365, 93437, 115556, 74201, 62248]),
  (3078009, [110556, 91366, 103927, 56719, 82509, 77333, 96451, 71145, 65882, 78113, 40743, 51467, 62830, 88258, 44754, 70659, 94937, 75432, 137773, 73742, 71928, 69774, 80318, 112624, 78828, 117901, 63213, 44363, 101582, 88287, 89896, 54598, 44897, 61072, 70226, 68415, 90732, 72521, 34158, 88080]),
  (2808021, [67907, 67166, 65233, 94898, 81338, 33815, 91054, 55576, 81931, 35195, 35637, 63161, 86254, 86425, 38710, 58387, 94096, 87845, 67453, 93737, 91912, 73827, 88474, 42313, 76386, 98555, 68545, 118850, 43487, 49308, 99435, 71367, 58310, 43801, 47330, 69419, 36469, 68647, 103266, 72502]),
  (3023597, [61141, 84675, 67518, 54867, 95855, 53215, 36718, 98888, 69317, 65848, 81747, 69172, 46843, 71076, 55926, 110048, 62245, 84841, 73421, 80451, 87664, 88589, 36019, 137040, 59298, 51943, 87046, 94867, 88258, 91278, 79601, 108495, 71200, 44546, 83200, 68516, 73862, 42963, 101697, 103703]),
  (2915709, [69382, 85135, 80683, 129503, 69129, 64028, 0, 96336, 91757, 67347, 111555, 58261, 76924, 61068, 63295, 87187, 70001, 79673, 95158, 109527, 72369, 87936, 71137, 65791, 94367, 78691, 33325, 39063, 38515, 66034, 59015, 44859, 77606, 90315, 72895, 86894, 84814, 69885, 62593, 53656])
]
private def row10 : MatrixRow := [
  (3029784, [69035, 92723, 99655, 60901, 77808, 69109, 79373, 74758, 77188, 64279, 80361, 93606, 86163, 83570, 85334, 60813, 75565, 65098, 71960, 74491, 74779, 89969, 68249, 74306, 77329, 80307, 85660, 80924, 79976, 67363, 59016, 58210, 60157, 83894, 79239, 68760, 86463, 70624, 68877, 73892]),
  (2981216, [79989, 101751, 44054, 88023, 107478, 87418, 67013, 17027, 77566, 73108, 29524, 85452, 92082, 60881, 87338, 125955, 89880, 57505, 64481, 54287, 35202, 94638, 54301, 75065, 61671, 70308, 84759, 59253, 47015, 104600, 62025, 98953, 64507, 103033, 67156, 55193, 79961, 116348, 85083, 71333]),
  (3103756, [83981, 53088, 81154, 75653, 109742, 69246, 73311, 67279, 44331, 39249, 100334, 82972, 56169, 110934, 75432, 61022, 79381, 99892, 92863, 60792, 59568, 93002, 104849, 48759, 100806, 33689, 76681, 66696, 102683, 124479, 70956, 91159, 74215, 77841, 69669, 118792, 47091, 54196, 90411, 81389]),
  (2822411, [79312, 90368, 85823, 85982, 50238, 49186, 86988, 70414, 70678, 27044, 26952, 59174, 83587, 97477, 45554, 58543, 81753, 91410, 66508, 85626, 103678, 82565, 100505, 47134, 51798, 89970, 71039, 92425, 10066, 75244, 78682, 105062, 83804, 43860, 64365, 55004, 71664, 56747, 84560, 61622]),
  (2892042, [73527, 35670, 39925, 57870, 66981, 83257, 59782, 102207, 56574, 128948, 49040, 85334, 46867, 79951, 85037, 82712, 96914, 57157, 35837, 58644, 77503, 110933, 101357, 49986, 84252, 85751, 101623, 75644, 58261, 69401, 68295, 46787, 81160, 40240, 69684, 101744, 110959, 63133, 50990, 62105])
]
private def row11 : MatrixRow := [
  (3130540, [71530, 84153, 96593, 71150, 64124, 84821, 73338, 72289, 78002, 86646, 81168, 87572, 73920, 72504, 80909, 80048, 73522, 80580, 74902, 80636, 91383, 100172, 81159, 69039, 99070, 79221, 78473, 74621, 78301, 67659, 73384, 82157, 85173, 70408, 82964, 52954, 72798, 86037, 73471, 63689]),
  (3070730, [90455, 95011, 67683, 59126, 40227, 134375, 58355, 109239, 82194, 46277, 104289, 104353, 103154, 96315, 39043, 112504, 72807, 41397, 88234, 43556, 68287, 37131, 49109, 42532, 71353, 84256, 68186, 93321, 80923, 61931, 105976, 68430, 75255, 91157, 79803, 81440, 69791, 81074, 77997, 94184]),
  (3081976, [111324, 35439, 78407, 72854, 113951, 89662, 75900, 86551, 34365, 68769, 97324, 78783, 25357, 99103, 79617, 49256, 78017, 100016, 95163, 72589, 85735, 82578, 91022, 25734, 71818, 54911, 81095, 64461, 75744, 112524, 60285, 91394, 83049, 113361, 67121, 92064, 49686, 79340, 77861, 79746]),
  (2967072, [40813, 63087, 64018, 69051, 66449, 64438, 94042, 36067, 74378, 82411, 84425, 104518, 83923, 34654, 86734, 43738, 54433, 99873, 98319, 76715, 90329, 66958, 35223, 69611, 47718, 54716, 75889, 81399, 92781, 69190, 102347, 59431, 127280, 57703, 67857, 120670, 97841, 97342, 49672, 81029])
]
private def row12 : MatrixRow := [
  (3006157, [62737, 98122, 94743, 69372, 73424, 87674, 70704, 76485, 72473, 77044, 75095, 87033, 81138, 78356, 84742, 71411, 76615, 77902, 74443, 87115, 58059, 87503, 82990, 77507, 60573, 78713, 95580, 78030, 81457, 66206, 59979, 66918, 69019, 66785, 59510, 70219, 68148, 67923, 71105, 63305]),
  (2993260, [75610, 104517, 54674, 65069, 110152, 63229, 75468, 34607, 81556, 85037, 46681, 85471, 67597, 65630, 78527, 131848, 96182, 29395, 79227, 64502, 60453, 85405, 75917, 64061, 69389, 63424, 64022, 46670, 50823, 67119, 63267, 112512, 71567, 106688, 55475, 83316, 93944, 117571, 88713, 57945]),
  (3080427, [67426, 80103, 52969, 61467, 123177, 60724, 14516, 82697, 77104, 82599, 84361, 101211, 46136, 77290, 64924, 82094, 62432, 92231, 43912, 78095, 98504, 51110, 55354, 129373, 65066, 101434, 83572, 95128, 92754, 79597, 68110, 97573, 89122, 63861, 90104, 36284, 81247, 58640, 102599, 105527])
]
private def row13 : MatrixRow := [
  (3002689, [58343, 81779, 94035, 70347, 81785, 82804, 62681, 68147, 58581, 79249, 75139, 89760, 70085, 77722, 89093, 69203, 82338, 70400, 82929, 81455, 75483, 86046, 82874, 71342, 73431, 78504, 79756, 89730, 86135, 55941, 73685, 69469, 69386, 70417, 85806, 52593, 78437, 73561, 63487, 60731]),
  (2791112, [65280, 58173, 73387, 85858, 57389, 70544, 92239, 73758, 68002, 30379, 38099, 68103, 106976, 91223, 72135, 63964, 86869, 97474, 61254, 71997, 100872, 76237, 72957, 52619, 59376, 111447, 39810, 103653, 29204, 52253, 55938, 116473, 77590, 34255, 54247, 69365, 41648, 59737, 64478, 85850])
]
private def row14 : MatrixRow := [
  (3153021, [66358, 78235, 92665, 67152, 74485, 80837, 89223, 90310, 70722, 78254, 85836, 80863, 81403, 78339, 74892, 73395, 92576, 75555, 79491, 91904, 72961, 92917, 67995, 78544, 74013, 83683, 70210, 88517, 91444, 70933, 70885, 82088, 71149, 77374, 82887, 68091, 85548, 84859, 86488, 49940])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private theorem packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 74825 (40 * (74825 * 74825))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 74825 (40 * (74825 * 74825)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private theorem packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 74825 (40 * (74825 * 74825))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 74825 (40 * (74825 * 74825)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private theorem packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 74825 (40 * (74825 * 74825))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 74825 (40 * (74825 * 74825)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x011befe : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x011befe : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V1 V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 : ℝ)
    (hX : ∀ k, 0 ≤ X k) (hV : V = V1 + V2 + V3 + V4 + V5 + V6 + V7 + V8 + V9 + V10 + V11)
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
  have b0 : getDNat bK 0 = 20000 := by decide
  have c0 : getDNat wK 0 = 40000 := by decide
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
  linarith [hX 0]

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x011befe : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x011befe : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x011befe : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x011befe : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 74825 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with (((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he) | he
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
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask11BEFE

end PuritySupport15

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro ψ hψ ⟨m, hm, hmask⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PuritySupport15.Mask03BEFB.bound ψ hψ hmask
  · exact PuritySupport15.Mask03BEFD.bound ψ hψ hmask
  · exact PuritySupport15.Mask03BEFE.bound ψ hψ hmask
  · exact PuritySupport15.Mask03BF6F.bound ψ hψ hmask
  · exact PuritySupport15.Mask03BF77.bound ψ hψ hmask
  · exact PuritySupport15.Mask03BF7E.bound ψ hψ hmask
  · exact PuritySupport15.Mask11BEFE.bound ψ hψ hmask
