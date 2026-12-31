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

namespace Mask11BFCF

private def points : List Nat := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 2. -/
private def E1 : List Nat := [0, 1, 3, 6, 7, 9, 10, 11, 13]
private def I1 : List (Nat × Nat) := [(0, 2), (1, 3), (3, 0), (4, 6), (5, 7), (7, 4), (8, 10), (9, 11), (11, 8)]
private def A1 : List (List Int) := [
  [], [-73, 7], [], [],
  [-5426, -12620, -3976], [138, 53], [-470, -68], [7499, -7705, 7449, -26370],
  [13361, -425, 5472, 13410], [], [], [],
  [-8266, -19240, -6065], [], [-236, -397], [8442, -8665, 8386, -29688],
  [-937, -673], [263, 19378, -2984], [], [],
  [-142, 17], [132, 52], [-288, -494], [-5655, -13212, -4158],
  [12707, -354, 5217, 12779], [228, 17857, -2729], [6499, -6687, 6457, -22859], [],
  [], [], [-266, -188], [11380, -354, 4653, 11417],
  [-218, -33], [], [8403, -5392, 2882], [-16, -21],
  [], [], [], [],
  [19, 3262, -472], [2907, -2990, 2878, -10229], [11735, -7507, 4050], [],
  [-71, -9], [], [], [],
  [], [], [4094, -149, 1657, 4087], [-22, -35],
  [-194, -4], [9094, -5809, 3157], [], [],
  [], [], [], [],
  [], [190, -110], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [285, -95]]
private def B1 : List (List Int) := [
  [], [], [-4577, 17431, -14623, 6805, 8748, -13378], [],
  [], [], [], [],
  [], [9116, -5735, -14844], [], [],
  [], [], [], [],
  [], [], [], [-4433, 16644, -13875, 6825, 8106, -12657],
  [], [], [], [],
  [], [], [], [-12075, -10997, -10109, -21270, 5309],
  [-9832, 24607], [9468, -20746, -7201], [], [],
  [-4189, 15833, -13185, 6247, 7946, -12062], [], [], [],
  [12252, 14296, -727], [-12781, -11003, -10077, -22080, 4618], [2187, 1226, -4454, -22220, -7105], [11297, -7110, -18399],
  [], [], [], [],
  [], [2393, 1397, -4923, -23854, -7828], [9092, -19913, -6929], [-13767, -9335, -8888, -22234, 1310],
  [], [-4410, 16170, -13302, 6539, 8029, -11975], [], [],
  [], [], [13106, 9222, 5650], [],
  [-337, 150], [3037, 1764, -6298, -30934, -10063], [8106, -17745, -6178], [-7017, -12620, -10930, -16173, 12148],
  [], [], [-4516, 16526, -13701, 6688, 8236, -12379], [],
  [13120, 9211, 5653], [-426, -386], [-11088, 28065], [2810, 1654, -5869, -28773, -9403],
  [16090, 18766, -968], [9100, -5720, -14820], [], [],
  [-439, -376], [-387, 134], [19879, 13983, 8569], [18767, 21922, -1126],
  [-7269, -11955, -10379, -16103, 11000], [2484, 1458, -5010, -24545, -8079], [], [-4703, 17610, -14754, 6949, 8848, -13425],
  []]
private def w1 : List Nat := [45000, 103182, 77978, 77523, 92021, 86887, 105551, 76675, 100557, 0, 45000, 81916, 61126, 75259, 93629, 65095, 105486, 100766, 0, 0, 44998, 91403, 91466, 66220, 102385, 103664, 54233, 0, 0, 0, 44994, 80081, 85510, 64491, 69069, 78297, 0, 0, 0, 0, 44456, 78058, 88537, 71931, 85809, 0, 0, 0, 0, 0, 43186, 83144, 89398, 78621, 0, 0, 0, 0, 0, 0, 45000, 103239, 82648, 0, 0, 0, 0, 0, 0, 0, 45000, 77164, 0, 0, 0, 0, 0, 0, 0, 0, 44995]
private def index1 : shiftIndexOk points E1 I1 2 = true := by decide
private def lengths1 : SevenPointCertificate.shiftCheck E1 A1 B1 w1 6 = true := by decide
private def fast1 : SevenPointCertificate.groupRows E1
    (SevenPointCertificate.resZ E1 A1 B1 w1) = true := by decide +kernel
private theorem dominant1 : (SevenPointCertificate.pairsList E1.length).all
    (SevenPointCertificate.shiftRow E1 A1 B1 w1) = true :=
  SevenPointCertificate.shiftRow_of_fast E1 A1 B1 w1 _ lengths1
    (SevenPointCertificate.fast_of_group _ _ fast1)

/-! Shift 5. -/
private def E2 : List Nat := [1, 2, 3, 6, 7, 8, 10, 11, 15, 20]
private def I2 : List (Nat × Nat) := [(1, 4), (2, 5), (3, 6), (4, 9), (5, 10), (6, 11), (8, 12), (9, 13), (12, 14), (14, 0)]
private def A2 : List (List Int) := [
  [-56, -71], [170, -16], [104, -249], [],
  [-168, 23], [-1309, -1744, 1258], [-9, -177], [744, -278, -221],
  [445, -89], [-8474, -343, 15094], [], [88, -210],
  [-1172, -521], [-338, 57], [-372, -447, 322], [-774, 4836, -430, -1290],
  [267, 16, -180], [1262, -125, -271], [-1240, 478, 927], [16, -115, 158],
  [], [], [-1147, -1043, -5691], [-1456, -1937, 1395],
  [-364, 2249, -195, -604], [-531, -265], [-5861, 583, 1261], [302, -298, 82],
  [-559, 366, -386], [-21, 101], [], [],
  [], [-189, -42, 149], [-10680, 1056, 2281], [1027, -1116, 219],
  [157, -36], [-435, 166, 327], [-9542, -390, 16997], [-1223, -1186, -6704],
  [], [], [], [],
  [-450, 473, -103], [181, 1706], [-1121, 431, 839], [-651, 440, -480],
  [-2, 99, -133], [593, 520], [], [],
  [], [], [], [38, 15],
  [-529, 336, -341], [], [-5, 92], [195, -22],
  [], [], [], [],
  [], [], [], [-5961, -239, 10624],
  [-883, -388], [-941, 5798, -507, -1563], [], [],
  [], [], [], [],
  [], [-4, 43, -73], [-2069, -1990, -11087], [-261, -129],
  [], [], [], [],
  [], [], [], [],
  [-528, 2486, -232, -556], [36, 361], [], [],
  [], [], [], [],
  [], [], [], []]
private def B2 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [-13957, -13169], [22870, 182, 11609], [6549, 12487, -4525, -21865, -14613], [],
  [], [], [], [],
  [], [], [-15439, -13619, 23154, 5866], [-9673, 25339, 11843],
  [-17519, -14518], [5823, 2661, -7802, -22201, -14224], [], [],
  [], [], [], [],
  [-3891, 15720, 3254, -3296, 18226], [22940, -6614, 4598, -10186], [13070, -3952, 14557, 10076, -9157, -20993], [-19077, -17891, -9573, 5366, -11335],
  [25043, -7221, 5016, -11183], [], [], [],
  [], [], [], [-13533, -12768],
  [27806, 164, 14136], [11741, -2382, 11239, 8567, -6571, -17612], [-16525, -15237, -6686, 4843, -9278], [5494, -2774, -9911, -22938, -14339],
  [], [], [], [],
  [], [-13114, -11933, 19816, 5116], [-9816, 25699, 12020], [24728, 162, 12567],
  [12974, -3710, 14088, 9951, -8814, -20491], [-20054, -16614], [5283, -589, -8412, -21408, -13663], [],
  [], [], [], [-4121, 18485, 3657, -2870, 21261],
  [-20456, -3739, -8801, 10174], [-3984, 17266, 3472, -2995, 19916], [-14387, -12702, 21619, 5458], [-16323, -15384, -7909, 4604, -9972],
  [26064, -7544, 5191, -11520], [-8692, 22825, 10656], [], [],
  [], [], [23079, -12328], [-23443, -4290, -10066, 11661],
  [-4444, 18789, 3806, -3478, 21724], [10560, -2695, 11087, 7971, -6962, -16483], [-19000, -18229, -10199, 5123, -12454], [24688, -7109, 4956, -11022],
  [6450, 10402, -5373, -22220, -14690], [], [], [],
  [], [], [], [-23825, -4361, -10236, 11848],
  [-4461, 20570, 4034, -2943, 23608], [-12164, -10900, 18266, 4703], [12219, -2561, 11884, 8966, -7074, -18469], [-15565, -14942, -8168, 4232, -10189],
  [], [], [], [],
  [], [], [], [],
  [23290, -12438], [-23284, -4249, -10017, 11587], [11975, -3109, 12548, 9060, -7727, -18670], []]
private def w2 : List Nat := [44998, 74451, 94111, 68778, 71346, 74617, 89327, 85734, 101577, 72118, 0, 44996, 80063, 73346, 85146, 80232, 83411, 79651, 70150, 76202, 0, 0, 43259, 78131, 86744, 71124, 74910, 76425, 89173, 85254, 0, 0, 0, 44996, 70586, 85972, 85682, 88713, 59403, 100298, 0, 0, 0, 0, 44977, 82651, 75097, 71024, 68732, 83307, 0, 0, 0, 0, 0, 44999, 84468, 79695, 88872, 78380, 0, 0, 0, 0, 0, 0, 45000, 68165, 81521, 83279, 0, 0, 0, 0, 0, 0, 0, 44999, 80742, 80255, 0, 0, 0, 0, 0, 0, 0, 0, 44657, 79948, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index2 : shiftIndexOk points E2 I2 5 = true := by decide
private def lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 6 = true := by decide
private def fast2 : SevenPointCertificate.groupRows E2
    (SevenPointCertificate.resZ E2 A2 B2 w2) = true := by decide +kernel
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true :=
  SevenPointCertificate.shiftRow_of_fast E2 A2 B2 w2 _ lengths2
    (SevenPointCertificate.fast_of_group _ _ fast2)

/-! Shift 6. -/
private def E3 : List Nat := [0, 1, 2, 3, 6, 7, 9, 10, 20]
private def I3 : List (Nat × Nat) := [(0, 4), (1, 5), (2, 6), (3, 7), (4, 10), (5, 11), (7, 8), (8, 13), (14, 1)]
private def A3 : List (List Int) := [
  [24, -63], [2082, -3926, -8868], [-495, -567, -1036], [-81, 302],
  [-18, -36], [3019, 6631, -1784], [-37, -116, 40], [255, 55],
  [-57, -132], [], [-65, -47, -260], [-95, 323],
  [2032, -1973, -4044], [4290, 9459, -2545], [117, 49], [-1547, -15753, -6572],
  [-797, -61], [], [], [],
  [874, -851, -1785], [8, -87], [230, 96], [-409, -1266, 519],
  [-143, -238], [-1425, 790], [], [],
  [], [], [474, -666, -1479], [-148, -457, 275],
  [-1219, -12333, -5135], [1853, 4097, -1098], [-540, -9, -712], [],
  [], [], [], [],
  [-317, 116], [-398, -86, -432], [814, 161], [],
  [4294, -7984, -18032], [], [], [],
  [], [], [], [-343, -27],
  [], [-1279, -1480, -2713], [], [],
  [], [], [], [],
  [-195, -36, -224], [], [2300, -2238, -4493], [],
  [], [], [], [],
  [], [], [-42, -81], [-2304, -23395, -9750],
  [], [], [], [],
  [], [], [], [],
  []]
private def B3 : List (List Int) := [
  [], [], [], [24373, -17345, -674, 1715, 3087],
  [], [], [], [],
  [18662, -3266, -15359], [-1514, -15129, 12552, 23083], [], [],
  [], [], [], [],
  [], [12151, -7100, -23878, -8018, 115], [21440, -15344, -553, 1443, 2739], [-1318, -13131, 10920, 20013],
  [], [], [], [],
  [], [], [16179, 11813, -18415], [],
  [21003, -15026, -594, 1439, 2550], [-1466, -14950, 12384, 22778], [], [],
  [], [], [], [-9408, -19691, -20095, 523],
  [9962, -5865, -19639, -6645, 116], [22431, -3923, -18458], [14463, 9834, 16757, 9347], [-8159, -17161, -17469, 461],
  [], [], [26146, -18749, -760, 1819, 3178], [],
  [], [19390, 14138, -22066], [11599, -6976, -22928, -7634, -139], [22241, -3881, -18289],
  [16059, 10933, 18597, 10342], [-1415, -14158, 11753, 21594], [], [],
  [], [-19719, 8816], [15869, 10762, 18433, 10245], [-8688, -18227, -18578, 475],
  [17228, 12551, -19606], [11110, -6375, -21781, -7254, 43], [], [20000, -14165, -483, 1362, 2666],
  [], [], [-13726, 11520], [27734, -9574],
  [-12228, 10264], [], [-18595, 8318], [17158, 11733, 19751, 11227],
  [-8739, -18321, -18679, 497], [12816, -7503, -25187, -8399, 15], [], [],
  [], [], [], [],
  [], [], [], [25772, -8902],
  []]
private def w3 : List Nat := [44999, 69000, 84666, 74603, 91824, 64047, 79379, 76954, 90257, 0, 44995, 85297, 84988, 71318, 81639, 67656, 107223, 78374, 0, 0, 44764, 75106, 86294, 77686, 78059, 119866, 82979, 0, 0, 0, 44855, 86661, 69489, 84371, 99211, 75983, 0, 0, 0, 0, 44993, 79637, 67509, 72589, 99630, 0, 0, 0, 0, 0, 45000, 89501, 81940, 96111, 0, 0, 0, 0, 0, 0, 44994, 73726, 102418, 0, 0, 0, 0, 0, 0, 0, 44999, 50441, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index3 : shiftIndexOk points E3 I3 6 = true := by decide
private def lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 5 = true := by decide
private def fast3 : SevenPointCertificate.groupRows E3
    (SevenPointCertificate.resZ E3 A3 B3 w3) = true := by decide +kernel
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true :=
  SevenPointCertificate.shiftRow_of_fast E3 A3 B3 w3 _ lengths3
    (SevenPointCertificate.fast_of_group _ _ fast3)

/-! Shift 7. -/
private def E4 : List Nat := [0, 1, 2, 6, 8, 9, 13, 20]
private def I4 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (4, 11), (6, 8), (7, 9), (11, 12), (14, 2)]
private def A4 : List (List Int) := [
  [], [31, -76], [559, -295], [-6, 40],
  [-10517, -6128, -4590], [1364, 135], [-583, 585], [],
  [], [206, -100], [-3271, 2572], [],
  [879, 85], [-91, 348], [-469, -194], [519, -131],
  [], [], [25, 41], [-19741, -11499, -8617],
  [-160, 562], [-12, 96], [192, -908], [],
  [], [], [], [-64, 75],
  [-772, -318], [251, -1186], [], [-18, 47],
  [], [], [], [],
  [], [-137, 156], [], [-6583, 5178],
  [], [], [], [],
  [], [-94, 59], [], [143, 205],
  [], [], [], [],
  [], [], [279, -70], [-22482, -13098, -9813],
  [], [], [], [],
  [], [], [], []]
private def B4 : List (List Int) := [
  [], [], [], [],
  [], [], [], [19995, 25770, 3629],
  [13624, -27353, -647], [], [], [],
  [], [], [], [-16757, 20302, 6391],
  [-3042, 4674, 22614], [11668, -23418, -552], [], [],
  [], [], [], [-5920, -12893, -24734, -6047],
  [-14846, 17994, 5666], [17629, 22723, 3198], [-18251, -12772, -18131], [],
  [], [-4515, 6850, 33488], [], [10523, -2780],
  [14039, 20215], [-5074, -11050, -21190, -5178], [-19114, 23169, 7285], [-3082, 4528, 22547],
  [], [], [], [14746, -6938],
  [-17640, -12344, -17501], [12301, 17716], [-5622, -12145, -23284, -5659], [],
  [15560, -31276, -742], [], [], [],
  [12190, -5740], [-8269, -28964], [9095, -2400], [-5721, -12422, -23831, -5815],
  [18909, 24375, 3431], [-18330, -12844, -18172], [], [],
  [], [], [], [],
  [], [], [-7273, -25539], []]
private def w4 : List Nat := [45000, 73286, 92854, 91183, 81251, 81414, 110888, 66146, 0, 44996, 84891, 78132, 88776, 96734, 74622, 83294, 0, 0, 44999, 48942, 72221, 82334, 115532, 77519, 0, 0, 0, 44999, 93046, 60488, 80561, 114075, 0, 0, 0, 0, 45000, 58954, 71826, 103213, 0, 0, 0, 0, 0, 44999, 78441, 119996, 0, 0, 0, 0, 0, 0, 44995, 46077, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index4 : shiftIndexOk points E4 I4 7 = true := by decide
private def lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 4 = true := by decide
private def fast4 : SevenPointCertificate.groupRows E4
    (SevenPointCertificate.resZ E4 A4 B4 w4) = true := by decide +kernel
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true :=
  SevenPointCertificate.shiftRow_of_fast E4 A4 B4 w4 _ lengths4
    (SevenPointCertificate.fast_of_group _ _ fast4)

/-! Shift 8. -/
private def E5 : List Nat := [0, 1, 3, 7, 8, 9, 12, 13, 20]
private def I5 : List (Nat × Nat) := [(0, 6), (1, 7), (3, 4), (5, 8), (6, 9), (7, 10), (10, 12), (11, 13), (14, 3)]
private def A5 : List (List Int) := [
  [], [77, -39], [5, 1], [-3801, -2488, 4132],
  [3366, 10590, 4567], [703, 84], [3, 530], [105, 302, 415],
  [285, -304], [], [42, -9], [259, 120],
  [4244, 13311, 5717], [603, 77], [355, 54], [396, 831, 1204],
  [189, 511], [178, 63], [], [],
  [31, -30], [611, 93], [], [-13527, -8852, 14662],
  [-244, -93], [-11884, 1817, -73], [], [],
  [], [], [-11, -43], [-511, -193],
  [-8084, 1213, -4], [], [31, -67, -149], [71, -1],
  [], [], [], [],
  [1190, -222, 45], [16, 732], [30, -90, 12], [268, 6],
  [-10, 34], [], [], [],
  [], [], [-135, -221, -303], [298, 2],
  [], [238, 97], [], [],
  [], [], [], [],
  [], [345, -384], [-11676, -7630, 12642], [],
  [], [], [], [],
  [], [], [60, 77], [5458, 17109, 7363],
  [], [], [], [],
  [], [], [], [],
  [59, -153, -107]]
private def B5 : List (List Int) := [
  [], [], [-10890, 14685, 18820], [],
  [], [], [], [],
  [-10234, 1020, 18117, -20634], [-10793, -26404, -3709, -12551], [], [],
  [], [], [], [],
  [], [3637, 22264, -177, -14880], [], [-12550, 17037, 21952],
  [], [], [], [],
  [], [], [-18561, -8867, 3975, -20474], [-5911, -22028],
  [3924, 24369, -319, -16339], [21736, 13660, -4672, 8082], [], [],
  [], [], [], [15597, 9884, 2747, 15104],
  [-15884, -7623, 3442, -17523], [-5161, -19270], [-10280, 981, 18222, -20782], [-9127, -24476, 516, -17592],
  [], [], [], [],
  [-14566, 17741, -14310], [23593, 14835, -5095, 8777], [-17982, -8822, 4129, -19870], [3709, 23278, -374, -15652],
  [-10279, 13958, 18007], [-11301, -25232, -7978, -5302], [], [],
  [], [19155, -5525], [19465, 12305, 3195, 18528], [],
  [17668, -5097], [-9155, 890, 16240, -18501], [24032, 15106, -5083, 8911], [-17792, -8497, 3808, -19628],
  [], [], [], [-11093, 13514, -10902],
  [15623, 9895, 2712, 15075], [], [3608, 22255, -215, -14901], [-9673, 1047, 17066, -19397],
  [21456, 13497, -4636, 7991], [-9463, -23508, -2632, -12170], [], [],
  [], [], [], [],
  [], [], [-15909, 19406, -15652], [21781, 13773, 3623, 20800],
  []]
private def w5 : List Nat := [45000, 70752, 85577, 92103, 81317, 75988, 75795, 98757, 77002, 0, 44999, 73512, 64789, 100081, 79340, 119882, 91155, 83478, 0, 0, 44999, 82670, 76471, 56145, 103088, 112773, 77094, 0, 0, 0, 44999, 70378, 85421, 85468, 83478, 91167, 0, 0, 0, 0, 44925, 77166, 74450, 81888, 83414, 0, 0, 0, 0, 0, 44990, 80569, 83606, 100124, 0, 0, 0, 0, 0, 0, 45000, 80125, 58546, 0, 0, 0, 0, 0, 0, 0, 44997, 45669, 0, 0, 0, 0, 0, 0, 0, 0, 44997]
private def index5 : shiftIndexOk points E5 I5 8 = true := by decide
private def lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 4 = true := by decide
private def fast5 : SevenPointCertificate.groupRows E5
    (SevenPointCertificate.resZ E5 A5 B5 w5) = true := by decide +kernel
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true :=
  SevenPointCertificate.shiftRow_of_fast E5 A5 B5 w5 _ lengths5
    (SevenPointCertificate.fast_of_group _ _ fast5)

/-! Shift 9. -/
private def E6 : List Nat := [0, 2, 3, 6, 7, 8, 9, 11, 12, 16]
private def I6 : List (Nat × Nat) := [(0, 7), (2, 4), (3, 5), (4, 8), (5, 9), (6, 10), (7, 11), (9, 12), (10, 13), (13, 14)]
private def A6 : List (List Int) := [
  [-82, -36], [8388, -4217], [457, -226], [-290, -126, 19],
  [460, -104, -281], [507, 247], [111, -5, 124], [-30, -84, 311],
  [-104, -149, 77], [-33, 207], [], [],
  [-35, -9], [413, 200], [8, 13, 26], [282, -405],
  [250, 104, -18], [312, 119, 294], [-846, 352, -37, -594], [-6227, 1174, 4405],
  [], [], [], [-48, -1, -57],
  [340, -484], [-93, -37, 8], [374, -88, -228], [-1434, 538, -358, -1086],
  [-161, 11, 310], [430, -198, -148], [], [],
  [], [-36, -42, -5], [816, 451, 1003], [-1160, 428, -307, -870],
  [-224, 40, 684], [], [-8854, 1716, 6282], [71, -19],
  [], [], [], [],
  [-1333, 505, -320, -976], [-61, -10, 74], [146, 79, -396], [-2427, 471, 1718],
  [101, -39, -34], [51, -55], [], [],
  [], [], [], [171, 84, -420],
  [-161, -237, 401], [458, -205, -163], [48, -170], [5, 421],
  [], [], [], [],
  [], [], [376, 50, 181], [10, -29],
  [-44, 318], [], [], [],
  [], [], [], [],
  [], [25, 50], [20, -24], [11655, -5868],
  [], [], [], [],
  [], [], [], [],
  [104, 39], [369, -181], [], [],
  [], [], [], [],
  [], [], [], [305, -59, -168]]
private def B6 : List (List Int) := [
  [], [], [6030, -3321, 16100, 9229, 20227], [],
  [], [], [], [],
  [], [15959, 12475, 2311, 19470], [5824, -3345, 16210, 9402, 20073], [],
  [], [], [], [],
  [], [], [], [-20732, 12564],
  [], [-8985, 6756, -16889, -17509, 7386], [], [],
  [], [], [], [],
  [], [23007, 8906, -16429], [-1904, 25497, 6361, -9316], [-22157, 12720, 13822, -2341, 7588, -269],
  [19095, 14676, 8905, -3903], [], [], [],
  [5569, -3251, 15810, 9198, 19456], [], [], [],
  [27231, 8218, -162], [-9285, 11866, 22580, -6511, 5263], [-20936, 11980, 12974, -2164, 7117, -76], [-4082, 8680, -17562, -16191, 9466],
  [], [], [], [],
  [], [], [21978, 16864, 10251, -4473], [-1892, 25349, 6336, -9265],
  [-11332, -4796, 30753, -4973, 6174], [5954, -3399, 16722, 9730, 20657], [-4638, 9096, -18604, -17228, 9903], [],
  [], [], [], [],
  [-20138, 11583, 12518, -2108, 6849, -118], [26136, 7972, -159], [-2008, 26836, 6737, -9847], [],
  [6109, -3524, 16676, 9529, 20699], [-9386, 6730, -17039, -17705, 7375], [], [],
  [], [], [-22439, 13603], [16926, 13286, 2370, 20546],
  [-22789, -6034], [-9542, 4129, 24494, -5462, 5297], [-20674, 11866, 12846, -2176, 7064, -186], [19690, 15136, 9192, -4003],
  [28020, 8463, -123], [], [], [],
  [22415, 8687, -16011], [1725, 25741], [14896, 11584, 2259, 18294], [-1953, 26109, 6537, -9552],
  [-9575, 9596, 23297, -6355, 5302], [-19633, 11313, 12200, -2047, 6662, -88], [21429, 16471, 10007, -4362], [-6581, 8423, -18493, -17962, 9181],
  [], [], [], [],
  [], [1555, 23655], [16049, 12533, 2346, 19614], [-24063, -6373],
  [20921, 8129, -14980], [-9960, -2630, 27007, -4608, 5501], [-22044, 12727, 13782, -2357, 7537, -275], []]
private def w6 : List Nat := [44999, 75632, 79939, 80944, 79528, 75356, 82608, 85565, 78285, 80258, 0, 45000, 81363, 74642, 79650, 81380, 82661, 75450, 86660, 87637, 0, 0, 45000, 86271, 79707, 61997, 76661, 92029, 85200, 76058, 0, 0, 0, 44999, 82295, 77479, 82238, 81702, 72985, 91900, 0, 0, 0, 0, 44845, 77737, 77635, 80150, 80247, 79756, 0, 0, 0, 0, 0, 44988, 80408, 84119, 84454, 89008, 0, 0, 0, 0, 0, 0, 44990, 77160, 77509, 83591, 0, 0, 0, 0, 0, 0, 0, 44999, 76840, 67136, 0, 0, 0, 0, 0, 0, 0, 0, 44998, 74974, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44992]
private def index6 : shiftIndexOk points E6 I6 9 = true := by decide
private def lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 6 = true := by decide
private def fast6 : SevenPointCertificate.groupRows E6
    (SevenPointCertificate.resZ E6 A6 B6 w6) = true := by decide +kernel
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true :=
  SevenPointCertificate.shiftRow_of_fast E6 A6 B6 w6 _ lengths6
    (SevenPointCertificate.fast_of_group _ _ fast6)

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 2, 3, 6, 10, 15, 16]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (3, 11), (4, 13), (8, 14), (12, 0), (13, 1)]
private def A7 : List (List Int) := [
  [-39, -62, 121], [-98, 91, 222], [96, -161], [1778, -7911],
  [401, -31], [], [], [11562, -15459, -1540],
  [], [-18, 37], [1258, -5594], [-11, -27],
  [99, 261], [], [9616, -12889, -1263], [2, -227],
  [], [], [-21, -66], [395, -680, 1096],
  [], [-1480, 54], [-4, -17], [320, 380],
  [], [], [], [-51, -36, 68],
  [], [], [551, 655], [],
  [], [], [], [],
  [-351, 31], [18303, -24522, -2418], [], [],
  [], [], [], [],
  [], [], [387, -661, 1057], [-231, -76, 381],
  [], [], [], [],
  [], [], [], [234, -19],
  [], [], [], [],
  [], [], [], [98, 154]]
private def B7 : List (List Int) := [
  [], [], [], [21819, -1505, 13547],
  [], [], [-2629, -11525, -5155, 23259], [21880, -6403, 15154],
  [315, 9781, -5281, -21518], [], [], [],
  [], [], [-11426, 23580], [-2434, -10769, -4781, 21733],
  [26286, -1812, 16506], [437, 13434, -7092, -29325], [], [],
  [], [], [-6150, 9871, 29910], [-12394, 25589],
  [], [26266, -1811, 16549], [324, 9817, -5238, -21512], [],
  [], [], [-8226, -25810], [-6238, 9405, 28131],
  [6235, 926], [-11969, 10739], [15503, 25215], [],
  [], [], [], [],
  [-2919, -13044, -5791, 26311], [24909, -7284, 17234], [-8425, -26408], [-4536, 8014, 24752],
  [14149, 23007], [], [], [],
  [], [], [], [],
  [21711, -6355, 15027], [-11982, 10743], [], [],
  [], [], [], [],
  [-3161, -13969, -6209, 28167], [5817, 859], [355, 10573, -5501, -22976], []]
private def w7 : List Nat := [44996, 90660, 71663, 83618, 118004, 74776, 84635, 63778, 0, 44999, 63808, 71646, 107066, 71473, 72660, 89142, 0, 0, 44999, 90573, 76193, 81471, 68505, 79566, 0, 0, 0, 44997, 120000, 85126, 83271, 74064, 0, 0, 0, 0, 44993, 36413, 83121, 68147, 0, 0, 0, 0, 0, 45000, 106964, 118260, 0, 0, 0, 0, 0, 0, 45000, 86493, 0, 0, 0, 0, 0, 0, 0, 44997]
private def index7 : shiftIndexOk points E7 I7 10 = true := by decide
private def lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 4 = true := by decide
private def fast7 : SevenPointCertificate.groupRows E7
    (SevenPointCertificate.resZ E7 A7 B7 w7) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7
    (SevenPointCertificate.fast_of_group _ _ fast7)

/-! Shift 11. -/
private def E8 : List Nat := [0, 1, 2, 9, 15, 16, 20]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (7, 12), (12, 1), (13, 2), (14, 4)]
private def A8 : List (List Int) := [
  [], [], [136, -366], [],
  [1442, 80], [875, -3012], [7188, -3365], [],
  [-4, 41], [], [-482, -4545], [544, -1887],
  [-409, 778], [], [], [],
  [-289, 124], [-9662, -13273], [-375, 771], [],
  [], [], [], [],
  [], [], [5005, -2344], [-791, 358],
  [], [], [], [],
  [-93, -906], [-8570, -11763], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [546, 42]]
private def B8 : List (List Int) := [
  [], [], [], [],
  [23163, -7193], [-22694, -27348], [3423, 27664], [-17837, 7817, -23457],
  [], [], [], [12790, 6835, -24748],
  [25280, -7812], [], [], [-15518, 6807, -20037],
  [], [], [23553, -8068], [12115, 6441, -23468],
  [30491, 3416], [1596, -21091], [], [25903, 2906],
  [], [], [], [-20523, -24732],
  [], [], [], [12378, 6605, -23937],
  [], [], [], [],
  [], [], [23060, -7897], [-18395, 7996, -23936],
  [], [], [], [],
  [], [], [3516, 28455], [1471, -19518],
  []]
private def w8 : List Nat := [45000, 73525, 119992, 97631, 90482, 56361, 77999, 0, 44999, 85568, 118954, 78668, 84955, 120000, 0, 0, 44994, 72551, 88971, 83049, 72931, 0, 0, 0, 45000, 81508, 88765, 68318, 0, 0, 0, 0, 44957, 60645, 78897, 0, 0, 0, 0, 0, 45000, 100844, 0, 0, 0, 0, 0, 0, 44984]
private def index8 : shiftIndexOk points E8 I8 11 = true := by decide
private def lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 3 = true := by decide
private def fast8 : SevenPointCertificate.groupRows E8
    (SevenPointCertificate.resZ E8 A8 B8 w8) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8
    (SevenPointCertificate.fast_of_group _ _ fast8)

/-! Shift 12. -/
private def E9 : List Nat := [0, 1, 3, 8, 9, 13, 15, 16, 20]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (3, 8), (6, 12), (7, 13), (11, 14), (12, 2), (13, 3), (14, 5)]
private def A9 : List (List Int) := [
  [], [420, 595], [13732, 14030, 5578], [55, 42],
  [172, 47], [36, 36], [142, 10], [-6373, -9114, 7632],
  [-1133, -293], [], [], [-12575, -10869, -855],
  [286, 74], [61, -82], [], [-8556, -12215, 10237],
  [250, -608], [-16, 188], [], [],
  [-67, -107], [63, 26], [-362, -610], [-325, 60, 530],
  [], [], [-72, -270], [],
  [], [], [-80, 14, 124], [],
  [-10625, -15162, 12704], [-10, -45], [-14, 104], [2549, 2602, 1033],
  [], [], [], [],
  [-13, -135], [73, -152], [-12, 95], [-528, -135],
  [-10149, -8756, -691], [], [], [],
  [], [], [12, 57], [7485, 7660, 3045],
  [-5986, -5159, -410], [512, 338], [], [],
  [], [], [], [],
  [63, -82], [37, -3], [], [],
  [], [], [], [],
  [], [], [-109, -254], [-93, 46, 129],
  [], [], [], [],
  [], [], [], [],
  [245, 18]]
private def B9 : List (List Int) := [
  [], [], [-19660, 20984], [],
  [], [], [13342, -16581, 6696], [11921, 18460],
  [15347, -20137, 6674, -10850], [-23291, 21207, -8178], [], [],
  [], [], [], [21246, 19122],
  [11178, -13882, 5635], [-5597, -20315], [], [-19037, 20292],
  [], [], [], [],
  [-22832, -944, 12146, -8931], [5606, -18351, 11024, 12042, 15862], [6139, -27868, 3113, -14784], [4315, -19605, 2187, -10399],
  [14250, -11384], [14988, -19786, 6647, -10738], [], [],
  [], [], [], [-24688, -1204, 13322, -9774],
  [25288, -18458, 14292], [5652, -25613, 2869, -13589], [-5275, -19137], [-20364, 18540, -7133],
  [], [], [], [],
  [10183, 15771], [-22001, -967, 11780, -8657], [5855, -19101, 11475, 12591, 16581], [17390, -21636, 8713],
  [15487, -20370, 6852, -11101], [17089, -12417, 9703], [], [],
  [], [], [], [],
  [], [5460, -17864, 10712, 11758, 15466], [20803, 18723], [12559, -10036],
  [], [], [], [],
  [], [], [-22360, -1047, 12033, -8836], [5119, -16510, 9903, 10895, 14360],
  [4909, -22259, 2482, -11821], [-20655, 18800, -7240], [], [],
  [], [], [], [],
  [], [4863, -15925, 9488, 10439, 13691], [15250, -19993, 6857, -10834], [25376, -18459, 14305],
  []]
private def w9 : List Nat := [45000, 67018, 57829, 94202, 60775, 85064, 95109, 86758, 79765, 0, 45000, 67440, 103361, 75955, 71786, 62785, 102506, 97796, 0, 0, 44998, 81218, 100271, 77657, 82526, 75683, 67867, 0, 0, 0, 44997, 79534, 53540, 77942, 83801, 75084, 0, 0, 0, 0, 44998, 92979, 80832, 83895, 93369, 0, 0, 0, 0, 0, 44999, 100877, 83594, 86794, 0, 0, 0, 0, 0, 0, 44998, 78374, 80166, 0, 0, 0, 0, 0, 0, 0, 44995, 60531, 0, 0, 0, 0, 0, 0, 0, 0, 44996]
private def index9 : shiftIndexOk points E9 I9 12 = true := by decide
private def lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private def fast9 : SevenPointCertificate.groupRows E9
    (SevenPointCertificate.resZ E9 A9 B9 w9) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9
    (SevenPointCertificate.fast_of_group _ _ fast9)

/-! Shift 13. -/
private def E10 : List Nat := [0, 2, 3, 7, 8, 12, 15, 20]
private def I10 : List (Nat × Nat) := [(0, 11), (2, 8), (3, 9), (5, 12), (6, 13), (10, 14), (12, 3), (14, 6)]
private def A10 : List (List Int) := [
  [-1, -1], [-179, -17221, -3785], [824, -3], [-40, -29],
  [], [], [-5593, -5247, -14207], [],
  [], [], [-206, -354], [],
  [-11672, 3083, -19190], [-393, 458], [], [-1363, -90],
  [], [], [], [-9535, 2353, -16741],
  [], [10738, -22374, 10075], [], [-434, 466],
  [], [], [], [-78, 24],
  [8909, -18542, 8348], [], [-343, -56], [-98, -10540, -2300],
  [], [], [], [],
  [], [-8545, -7843, -21846], [-480, 516], [458, 20],
  [], [], [], [],
  [], [], [-153, -15566, -3407], [-13, 22],
  [], [], [], [],
  [], [], [-2532, 643, -4330], [5694, -11859, 5340],
  [], [], [], [],
  [], [], [], [-2208, -2063, -5614]]
private def B10 : List (List Int) := [
  [], [], [26203, -18168], [],
  [], [], [-13287, 14054], [-4248, -24498, -7752, 4154, -4365],
  [20615, -14301], [], [], [],
  [], [], [15158, 17262, -16829, -6638], [-5875, 26471],
  [], [-5890, 992], [], [],
  [], [], [-8876, -18290, -9518, -13321], [-4584, -25054, -3141],
  [-4836, 21789], [-4820, -27569, -8767, 4675, -4888], [32, 253], [],
  [], [], [], [14440, 16441, -16026, -6369],
  [-4071, -22398, -2788], [], [-6085, -34635, -10987, 5920, -6171], [-3608, 607],
  [], [], [], [-7906, -16411, -8645, -12063],
  [16547, 18838, -18374, -7280], [-13693, 14483], [], [-4356, -24335, -7610, 4222, -4423],
  [63, 506], [], [], [],
  [], [], [], [-9122, -18835, -9837, -13720],
  [12124, 13894, -13381, -5510], [-3505, -19262, -2402], [], [],
  [], [], [], [],
  [], [-9168, -19065, -10090, -14069], [-4416, -23809, -7724, 4037, -4209], []]
private def w10 : List Nat := [44999, 72978, 69131, 95091, 93699, 69036, 88261, 84270, 0, 45000, 118207, 74705, 94299, 100118, 77249, 83144, 0, 0, 45000, 101160, 48477, 84129, 85932, 87049, 0, 0, 0, 44999, 94687, 84676, 83844, 75368, 0, 0, 0, 0, 45000, 89396, 92502, 92385, 0, 0, 0, 0, 0, 45000, 87848, 82635, 0, 0, 0, 0, 0, 0, 43720, 75919, 0, 0, 0, 0, 0, 0, 0, 42966]
private def index10 : shiftIndexOk points E10 I10 13 = true := by decide
private def lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 5 = true := by decide
private def fast10 : SevenPointCertificate.groupRows E10
    (SevenPointCertificate.resZ E10 A10 B10 w10) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10
    (SevenPointCertificate.fast_of_group _ _ fast10)

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 3, 6, 7, 11, 16, 20]
private def I11 : List (Nat × Nat) := [(1, 8), (2, 9), (3, 10), (4, 12), (5, 13), (9, 14), (13, 0), (14, 7)]
private def A11 : List (List Int) := [
  [-1141, 3720, 1704], [], [-36, 713], [455, -286],
  [115, -304], [-187, 177], [-24, 78], [],
  [], [1, 149], [], [7, -25],
  [1, 0], [109, 133], [296, -502], [-27866, -11085, 4109],
  [], [], [-269, -413], [635, -375],
  [], [-87, -7], [], [1397, -206],
  [], [], [], [-127, 145],
  [-309, -407], [-145, 476], [-16318, -6489, 2410], [-411, -631],
  [], [], [], [],
  [-50, -108], [566, -957], [865, -133], [-4173, 13667, 6301],
  [], [], [], [],
  [], [-4612, -1844, 723], [-3049, 9987, 4583], [],
  [], [], [], [],
  [], [], [321, -221], [],
  [], [], [], [],
  [], [], [], []]
private def B11 : List (List Int) := [
  [], [], [], [],
  [], [], [-21219, 15445, -11767], [3993, 28441],
  [21918, 15522, 9330], [], [], [],
  [], [], [-30, -323], [],
  [], [21689, 15358, 9233], [], [],
  [], [], [-13898, -17714], [3491, -29228],
  [-17359, 10855, 8961, 21981], [-12899, -18267, 1617, -21861], [3205, -26976], [],
  [], [], [], [-15, -370],
  [3579, 25294], [-18878, 11729, 9696, 23892], [-14167, -19846, 1527, -24012], [14447, 10231, 6162],
  [], [], [], [-11940, -15222],
  [-19310, 14001, -10670], [41, -25901, 113], [], [-14063, 8765, 7403, 17941],
  [-9600, -13710, 1396, -16232], [], [], [],
  [], [], [], [-20515, 14931, -11375],
  [65, -25130, 196], [-15400, 9520, 7990, 19614], [], [],
  [], [], [], [],
  [], [50, -25021, 143], [-14012, -19787, 1755, -23709], []]
private def w11 : List Nat := [44095, 79580, 119973, 70852, 87363, 85858, 78636, 78758, 0, 44998, 80423, 70969, 62059, 86454, 119976, 74185, 0, 0, 44987, 83072, 61326, 119999, 94652, 76577, 0, 0, 0, 44997, 102418, 87423, 65629, 119964, 0, 0, 0, 0, 44998, 92658, 88383, 89089, 0, 0, 0, 0, 0, 43738, 74679, 88696, 0, 0, 0, 0, 0, 0, 44991, 62347, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index11 : shiftIndexOk points E11 I11 14 = true := by decide
private def lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 4 = true := by decide
private def fast11 : SevenPointCertificate.groupRows E11
    (SevenPointCertificate.resZ E11 A11 B11 w11) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11
    (SevenPointCertificate.fast_of_group _ _ fast11)

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I1 w1 ++ shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (3287724, [79371, 85583, 75253, 92030, 95592, 82860, 94267, 80132, 79116, 84842, 67257, 101327, 82125, 88179, 70945, 70427, 88426, 85066, 82512, 102156, 80877, 79317, 78507, 85098, 73033, 68137, 86089, 88602, 66249, 81937, 89306, 85333, 58378, 94274, 88361, 76080, 75530, 95755, 76056, 73339]),
  (3128208, [120370, 100225, 57032, 81429, 44994, 62051, 111533, 83078, 77769, 57921, 62885, 71508, 41660, 79064, 62545, 77660, 98574, 44136, 110610, 68127, 101372, 73588, 110796, 96942, 106710, 111202, 110155, 57543, 69047, 80375, 72137, 43573, 69455, 97660, 79647, 61571, 96607, 42064, 79258, 55335]),
  (3157882, [93836, 97171, 74086, 112344, 89529, 70299, 75614, 71257, 92582, 75576, 93862, 86523, 57183, 105591, 79112, 107583, 52552, 71787, 74755, 71595, 48236, 110246, 72171, 18611, 71169, 110795, 76180, 63011, 73539, 143928, 84238, 75046, 77048, 87989, 44843, 84726, 34403, 68586, 107943, 52337]),
  (3159626, [113801, 86399, 90238, 123688, 62226, 70069, 67670, 65153, 94691, 111024, 106592, 90596, 56610, 77800, 90131, 103881, 49238, 93528, 57109, 61551, 56582, 118967, 60261, 49435, 81770, 107899, 46386, 54183, 57261, 128986, 75842, 76968, 69567, 75056, 80009, 54314, 47481, 103493, 83382, 59789]),
  (2858282, [55915, 102865, 58418, 75979, 53138, 120634, 89717, 58515, 51888, 116467, 64104, 99094, 68353, 75190, 67818, 79931, 101082, 75395, 58018, 35558, 47185, 48278, 78283, 44696, 65651, 24625, 81043, 62998, 84216, 57679, 75019, 51491, 81577, 58040, 69977, 108250, 79264, 70404, 83129, 78398]),
  (3412886, [105066, 113535, 81590, 62679, 61355, 107040, 67804, 134177, 91971, 99721, 70460, 73679, 98119, 60192, 121901, 85234, 94969, 114703, 90701, 91428, 25046, 51902, 57751, 90771, 108291, 92178, 59979, 93687, 81605, 69338, 102806, 80047, 82779, 97965, 52783, 51706, 97856, 75644, 91582, 122846]),
  (2997771, [80385, 55123, 86048, 91480, 110409, 65846, 56914, 63279, 54320, 23723, 81087, 92492, 71509, 39903, 71421, 120067, 107308, 88566, 80383, 63920, 85891, 47241, 20555, 89623, 85762, 93381, 67585, 125640, 86464, 71908, 66550, 84453, 60700, 57832, 44410, 87959, 92252, 85119, 88742, 51521]),
  (3236332, [68101, 59715, 102544, 99412, 76932, 103569, 56260, 55677, 83635, 74339, 71773, 66768, 120961, 103007, 34433, 64360, 88378, 101972, 71558, 69894, 60273, 72093, 121888, 146300, 114304, 82874, 82466, 59933, 54565, 72606, 48918, 104905, 107032, 65718, 67155, 88109, 41765, 74126, 107791, 90223]),
  (3025111, [74417, 61483, 112827, 93040, 89201, 61109, 65256, 100851, 98483, 82535, 80630, 82664, 74381, 49152, 94668, 26887, 117875, 45871, 77886, 90219, 93823, 111201, 61865, 48470, 34601, 76040, 83035, 66341, 61040, 47050, 34867, 62038, 111418, 92154, 79013, 85671, 64464, 66519, 68549, 97517]),
  (3539212, [88098, 75731, 72121, 92814, 124440, 74370, 79907, 78626, 79831, 87198, 65279, 105492, 62817, 92012, 116701, 67057, 76515, 84934, 90692, 64428, 94160, 109538, 93238, 94718, 107691, 73508, 47918, 54297, 151936, 105444, 81383, 71819, 86551, 78038, 119775, 117199, 109569, 67317, 68979, 127071]),
  (3204178, [86340, 74992, 57395, 30625, 40206, 77940, 46800, 75111, 105679, 60750, 91043, 123109, 104782, 82904, 99258, 79360, 57152, 56169, 29444, 91219, 134473, 69943, 99692, 79244, 85337, 86583, 64149, 121403, 75963, 80633, 95084, 64623, 94831, 80439, 93307, 83919, 72943, 103446, 66179, 81709]),
  (3032697, [76281, 89105, 62162, 83122, 102837, 95835, 80699, 91704, 77881, 65181, 73934, 7272, 44540, 89528, 55727, 74539, 38883, 102942, 88617, 104788, 103411, 64258, 73339, 57049, 91974, 70524, 91904, 88956, 65407, 62989, 77148, 93707, 112548, 28506, 97376, 56628, 62374, 103768, 41183, 84071]),
  (3006363, [85258, 37232, 100923, 84922, 77655, 49049, 55818, 92940, 63833, 89028, 67936, 58667, 90999, 74629, 79688, 39818, 92015, 75563, 80178, 102010, 93093, 129909, 65935, 33712, 44602, 74549, 74272, 81183, 61818, 28078, 43728, 57804, 92779, 115955, 75145, 92690, 86293, 64415, 89976, 102266]),
  (3252367, [80999, 64103, 122415, 16174, 82071, 43647, 96988, 75823, 98090, 105110, 99530, 60603, 93878, 65054, 66488, 103880, 67746, 65877, 95372, 55096, 72254, 86045, 76858, 104232, 56752, 51709, 110888, 84807, 100197, 83814, 125578, 77645, 67229, 80405, 108354, 79387, 45796, 85993, 100632, 94848]),
  (3218739, [11208, 67566, 78722, 72353, 73762, 81449, 92877, 87561, 89052, 101186, 122795, 68028, 100924, 85423, 74977, 62558, 67286, 97843, 84712, 81940, 101908, 81720, 81030, 77174, 64059, 95728, 75843, 70657, 84978, 92891, 113206, 124965, 72731, 83760, 52877, 60836, 133699, 33325, 56850, 58280])
]
private def row1 : MatrixRow := [
  (3299870, [86495, 93990, 103407, 89094, 95939, 81400, 83081, 74289, 78953, 87299, 76119, 93619, 87338, 92844, 69298, 67378, 82025, 86995, 87810, 83304, 87313, 71315, 92168, 78687, 74605, 92764, 76140, 80117, 70784, 69374, 86409, 77888, 62369, 80429, 72854, 94341, 83038, 99704, 69501, 79393]),
  (3079397, [152789, 95776, 64781, 102741, 46091, 60879, 101843, 71468, 75423, 57602, 90274, 59967, 43407, 63648, 78282, 63681, 98020, 73193, 78049, 34737, 84526, 68401, 93387, 103336, 92370, 115735, 110393, 67467, 78642, 55619, 83811, 47104, 81024, 74581, 78940, 63759, 94123, 41148, 61583, 70797]),
  (3203341, [97356, 83282, 69006, 115535, 90338, 70020, 61068, 56935, 106252, 87463, 93078, 72328, 69495, 97006, 87319, 90909, 70956, 85943, 61721, 65189, 37913, 121341, 91741, 27639, 72927, 92925, 71155, 81310, 62505, 147870, 90305, 55405, 75345, 84944, 67963, 73051, 46590, 93071, 117670, 60472]),
  (3217621, [31631, 86959, 95598, 111109, 75570, 81058, 111305, 83491, 100997, 80300, 104149, 49543, 145724, 55965, 89420, 80981, 64168, 60492, 86934, 91640, 102371, 77033, 83389, 78489, 67701, 61949, 98561, 80228, 75118, 118421, 74710, 106276, 79681, 73837, 62296, 80662, 95169, 30324, 23182, 61190]),
  (2886208, [72204, 66691, 65296, 60714, 24100, 123783, 85678, 48107, 50069, 110170, 63124, 87917, 88616, 112120, 63052, 86308, 102909, 75577, 96840, 66845, 41797, 73973, 87483, 40227, 64873, 31520, 59507, 83325, 86590, 58161, 64776, 71343, 64568, 58057, 101963, 93153, 70187, 63533, 60853, 60199]),
  (3526314, [103929, 117039, 86062, 81277, 64862, 114552, 49654, 127323, 64504, 92028, 73159, 72735, 105783, 107338, 137076, 95186, 89364, 90478, 89091, 108889, 44673, 56176, 50760, 105624, 103904, 73585, 87255, 84866, 72156, 76496, 128649, 75865, 104691, 96948, 58028, 47769, 103564, 78337, 103443, 103196]),
  (2938675, [88948, 60270, 75439, 75625, 122882, 70553, 47925, 70468, 57886, 36302, 58476, 65704, 65188, 46573, 88534, 97889, 100378, 76761, 85111, 58148, 106776, 71579, 36976, 93613, 94109, 53126, 41874, 119785, 87205, 79992, 90851, 104317, 59537, 45945, 47790, 88599, 78111, 95256, 83645, 10529]),
  (3218110, [68588, 59233, 115419, 36583, 76966, 42786, 88389, 82156, 85587, 80120, 110396, 71249, 56707, 67452, 68075, 113829, 70917, 74755, 105288, 84361, 51071, 75287, 61813, 121385, 37615, 73830, 132489, 76298, 95163, 93189, 85139, 66085, 68317, 41865, 105130, 101441, 68462, 111124, 97323, 96228]),
  (2951547, [89263, 32136, 103543, 66562, 101713, 63619, 69302, 105676, 84486, 74642, 74383, 84998, 82089, 21038, 80249, 46759, 93352, 79309, 72507, 107160, 67122, 118335, 69124, 38506, 45345, 78683, 72651, 66142, 44602, 37910, 61021, 42793, 98937, 103093, 69212, 92040, 73758, 48797, 84386, 106304]),
  (3310172, [63705, 58562, 46919, 96545, 116651, 63809, 72776, 99083, 83953, 93305, 61153, 113469, 62347, 91193, 106139, 65974, 60371, 77700, 106540, 70691, 84419, 81490, 90268, 94087, 108295, 64539, 31114, 47212, 137817, 111288, 78489, 69815, 75254, 79145, 105732, 106108, 86549, 61392, 66601, 119673]),
  (3360805, [80191, 90328, 40119, 39185, 44097, 79047, 63770, 97092, 77053, 57283, 129374, 113634, 90525, 83589, 95375, 85765, 61549, 91640, 38497, 104862, 127816, 94764, 111365, 68926, 86684, 94854, 73595, 121904, 97389, 72067, 53297, 96542, 65872, 85264, 97203, 88697, 100536, 102430, 80908, 77717]),
  (3345458, [52570, 63989, 84050, 108478, 115068, 86009, 79814, 84176, 98977, 68953, 45196, 100143, 41576, 107262, 109375, 102390, 56928, 74830, 82406, 50266, 82974, 87179, 78071, 101712, 78312, 75146, 48430, 74932, 137320, 75343, 62801, 90520, 75013, 125115, 124495, 84601, 90263, 61673, 60100, 119002]),
  (2975387, [92822, 17803, 97083, 70957, 78290, 69984, 44038, 94533, 52551, 75875, 76458, 75181, 74113, 61990, 61797, 42542, 96189, 84167, 79798, 121915, 111302, 99310, 45905, 44470, 40153, 75390, 90755, 53876, 51715, 73714, 63318, 61288, 93486, 125979, 73407, 75540, 78228, 66361, 79848, 103256]),
  (2933032, [64244, 100068, 47668, 74891, 47622, 123445, 81666, 39692, 48034, 133163, 74398, 115528, 89796, 52199, 45325, 112374, 111487, 67133, 83741, 57682, 43720, 82000, 69817, 51514, 71942, 42874, 58198, 56995, 82889, 47672, 75778, 74632, 64203, 75190, 91999, 81172, 72380, 72175, 70942, 76784])
]
private def row2 : MatrixRow := [
  (3217535, [85937, 80109, 85765, 85199, 101212, 84702, 79668, 67979, 89593, 71968, 74992, 74296, 92767, 89193, 63850, 76156, 78107, 66526, 69212, 78821, 66219, 72437, 84231, 75913, 81159, 68113, 93579, 99152, 73477, 81768, 84124, 63824, 71703, 88026, 76299, 84272, 93577, 92502, 73132, 97976]),
  (3053234, [106594, 79767, 36099, 96954, 50646, 61720, 88292, 85259, 51260, 44363, 55095, 49735, 50593, 73021, 79727, 58815, 101804, 35054, 113175, 48281, 97102, 72393, 114780, 95814, 88325, 123999, 111567, 58090, 73430, 77262, 101707, 55518, 54796, 104952, 89901, 64958, 71347, 80457, 79498, 71084]),
  (3111891, [68033, 61065, 101513, 89087, 53993, 65120, 97631, 29182, 61883, 90204, 55216, 69012, 121175, 93126, 73911, 43512, 53334, 86130, 56645, 72485, 65600, 82247, 103080, 130691, 94887, 81763, 50399, 52712, 71123, 70425, 52224, 107371, 116328, 77609, 61205, 90310, 62502, 99142, 116953, 83063]),
  (3205311, [39546, 69486, 95245, 116366, 60691, 103502, 90085, 94055, 85391, 89995, 109253, 71796, 107294, 61024, 95611, 65916, 66616, 83648, 60595, 78763, 100495, 98737, 67382, 109755, 70447, 70744, 98959, 60778, 59072, 114153, 97065, 107498, 24433, 54556, 67552, 78449, 108295, 61614, 42513, 67936]),
  (2887715, [66698, 97787, 46471, 71427, 38367, 132207, 46686, 52193, 48127, 113664, 87394, 77670, 83240, 64631, 61883, 94883, 92233, 76531, 89058, 47736, 78511, 73803, 70418, 45997, 59275, 13412, 63962, 54779, 87606, 57509, 69560, 54772, 79042, 76722, 89042, 109080, 85369, 86052, 74675, 69243]),
  (3434246, [85208, 138627, 81689, 87400, 62432, 88107, 81518, 134719, 85352, 106464, 84990, 56826, 90910, 76927, 130216, 78200, 98912, 111614, 88547, 103083, 61887, 44934, 57171, 102150, 86147, 56176, 51993, 98958, 80044, 76252, 97672, 62420, 88643, 115329, 56670, 50410, 84370, 88633, 105638, 97008]),
  (3009911, [37366, 85516, 62300, 88642, 95132, 86432, 109784, 79409, 65181, 78634, 55437, 37347, 46176, 75390, 80275, 78220, 27475, 90373, 73553, 98909, 120267, 58239, 57107, 41524, 92635, 98332, 90640, 99243, 59677, 50048, 84139, 85166, 102837, 25484, 94988, 50808, 68614, 107826, 79194, 91592]),
  (3331553, [74879, 57264, 121006, 28805, 67335, 71668, 86750, 89482, 93763, 110026, 90396, 78557, 63564, 60207, 56947, 102013, 70391, 79649, 106571, 100496, 39819, 106862, 85313, 122589, 53764, 80689, 132448, 104054, 108400, 81870, 101555, 84235, 93052, 58868, 105782, 83128, 34008, 80195, 80557, 84596]),
  (3122066, [101134, 32473, 110776, 83758, 93890, 58098, 83577, 123299, 66808, 90145, 79032, 111867, 83567, 63308, 64071, 30663, 105791, 88248, 84466, 91933, 102250, 111241, 67311, 50041, 32745, 74219, 74007, 72496, 39322, 55677, 48941, 65110, 99312, 96494, 85610, 82744, 77543, 71220, 80159, 88720]),
  (3528670, [80881, 77251, 51355, 103682, 131583, 69810, 75014, 71561, 93831, 105828, 67616, 104549, 62626, 81558, 109605, 65520, 89771, 89257, 110908, 78467, 96163, 100718, 85365, 94197, 114831, 76543, 58811, 65035, 146883, 96979, 64035, 85874, 96706, 84169, 105016, 115833, 102111, 60244, 48821, 109663]),
  (3208996, [82414, 95121, 72375, 26416, 48661, 78402, 45014, 75418, 94654, 41252, 100634, 112760, 74595, 104058, 104944, 89943, 71008, 92479, 37696, 125023, 104507, 68818, 124417, 77771, 75468, 89598, 64817, 93824, 71757, 68885, 70726, 84007, 58739, 80875, 99257, 100610, 72518, 76549, 66172, 86814]),
  (3501007, [81608, 57626, 55568, 82240, 127034, 75972, 76200, 72923, 86191, 108417, 38677, 109560, 74458, 80793, 100371, 83778, 116481, 93516, 105318, 65255, 97672, 89899, 104768, 81878, 90714, 92496, 58481, 63250, 126672, 114268, 81842, 92754, 98694, 69236, 114254, 78791, 101710, 66395, 61507, 123740]),
  (3298798, [98491, 118604, 96382, 68225, 55068, 88119, 58540, 137373, 97813, 70883, 58046, 78246, 87191, 108161, 109352, 100286, 80409, 73550, 120594, 91165, 34819, 62435, 56647, 89932, 96184, 75418, 48565, 62025, 56167, 72176, 96616, 85181, 98987, 86376, 62252, 42122, 104375, 101027, 86100, 84896])
]
private def row3 : MatrixRow := [
  (3294828, [75244, 82853, 86122, 74833, 107597, 78379, 86296, 81016, 67628, 92552, 90380, 107208, 80707, 91531, 72999, 93570, 78656, 71377, 82276, 74199, 90881, 67130, 92021, 75479, 88712, 76710, 89932, 76760, 62751, 79621, 89401, 82362, 81055, 91866, 75225, 72226, 82670, 83996, 76833, 83774]),
  (3074756, [77270, 65711, 107035, 89636, 111225, 76433, 67584, 58247, 59694, 30082, 69385, 76904, 69515, 24596, 77892, 113008, 129227, 88360, 78763, 83802, 83711, 76090, 59650, 83768, 108142, 80053, 54162, 111524, 87791, 60605, 89375, 80376, 47729, 56033, 42415, 85531, 100086, 89759, 88671, 34916]),
  (3101079, [81981, 79853, 72796, 99331, 74856, 48458, 41034, 49858, 89837, 72745, 83055, 56555, 114645, 88491, 34287, 63741, 84287, 89366, 65081, 80672, 71648, 59011, 106151, 142181, 112349, 52632, 63870, 48644, 65412, 81572, 41026, 105335, 129515, 77228, 67553, 65258, 65904, 80957, 108820, 85084]),
  (3086941, [16557, 102966, 72338, 83472, 54338, 69564, 98163, 114254, 97894, 77861, 96022, 62107, 96953, 81179, 67131, 63181, 79264, 66602, 55996, 48454, 103296, 118682, 74434, 101249, 60329, 63725, 79586, 84518, 68626, 112384, 76285, 99434, 47073, 76169, 39853, 76106, 124308, 62390, 32295, 81903]),
  (2896227, [65039, 90834, 41391, 63085, 59681, 133499, 68686, 38790, 51079, 122660, 85903, 91818, 90084, 54919, 40370, 64450, 65939, 62650, 81972, 78995, 40550, 74665, 80176, 50612, 58810, 48539, 78558, 62462, 123053, 49343, 83621, 53813, 67850, 91382, 87681, 81168, 94258, 80080, 82736, 55026]),
  (3331095, [97954, 69793, 62215, 42167, 43836, 101783, 65915, 81309, 83914, 63673, 104651, 111458, 77909, 87010, 116664, 84102, 67618, 99355, 22350, 114554, 117069, 94319, 128378, 91928, 84346, 97922, 78866, 109138, 100559, 74634, 75652, 77547, 81488, 77621, 77200, 98217, 54071, 80171, 52165, 81574]),
  (2992147, [66824, 83638, 55715, 82249, 92818, 90844, 108158, 64787, 67164, 70264, 57322, 19850, 46798, 87215, 69562, 69398, 31922, 105384, 62289, 87472, 101862, 56875, 76435, 31744, 93035, 58394, 92513, 95057, 58256, 73817, 94893, 91783, 109010, 26586, 106203, 58773, 90044, 71028, 79658, 106508]),
  (3374477, [83877, 79963, 121825, 38494, 74519, 56333, 95944, 69764, 99360, 103229, 98981, 60278, 70219, 53331, 65715, 121752, 66755, 47475, 100418, 106532, 68013, 97530, 68524, 131156, 27742, 65916, 117802, 85279, 109757, 85660, 116324, 85493, 89286, 60566, 106017, 100469, 61255, 79407, 105936, 97581]),
  (2964838, [94962, 28834, 130222, 71034, 78889, 51444, 60951, 115370, 69756, 68728, 80027, 97562, 70637, 71838, 61311, 40235, 102671, 93527, 88715, 99728, 82753, 98974, 53540, 36981, 55817, 77303, 73461, 52841, 51124, 49858, 37746, 39952, 98734, 99374, 83579, 93744, 83848, 55048, 72287, 91433]),
  (3007745, [68017, 100517, 83994, 77483, 89809, 78524, 103645, 78221, 76706, 78478, 50450, 37850, 66922, 87364, 71061, 61990, 31524, 99475, 79704, 87537, 102410, 58865, 48021, 34439, 99517, 82763, 110068, 98247, 58729, 67230, 65774, 94381, 90210, 25429, 107241, 67453, 55144, 97393, 47508, 87652]),
  (3323102, [71079, 104416, 51186, 23030, 45602, 88187, 76156, 94820, 104339, 29066, 81811, 148156, 121884, 76715, 111408, 84435, 75908, 105817, 54256, 98331, 98469, 86780, 99441, 61518, 74491, 106458, 71822, 103040, 87569, 67137, 73736, 81945, 92028, 81101, 101661, 98569, 59272, 72518, 92715, 66230]),
  (3123547, [85043, 27589, 72961, 99497, 104972, 72332, 79027, 110465, 81743, 66452, 66535, 76043, 52479, 75188, 83692, 116394, 103744, 102835, 67124, 73985, 92319, 46085, 51565, 88087, 80603, 64759, 76933, 124051, 107822, 48709, 70797, 107058, 56315, 72434, 57426, 87023, 87374, 78494, 105064, 2529])
]
private def row4 : MatrixRow := [
  (3228762, [74061, 68921, 78758, 80379, 83993, 85890, 85349, 87889, 87206, 93169, 74564, 86752, 86124, 86013, 73994, 71601, 74255, 62247, 72771, 87014, 87849, 75255, 76690, 87652, 87218, 69332, 81228, 80358, 80629, 78239, 95942, 65028, 61807, 97793, 89951, 60515, 94395, 99811, 87854, 70266]),
  (3075950, [112946, 75695, 53105, 64020, 54917, 90942, 95518, 66449, 97051, 62626, 59771, 48261, 25000, 78132, 79199, 93064, 82342, 58434, 116821, 69519, 93807, 74384, 137498, 96690, 88182, 123637, 118357, 47574, 77074, 63967, 81981, 58138, 76035, 87248, 60684, 61536, 86744, 57683, 51038, 49881]),
  (3208797, [112690, 80661, 79297, 109369, 71578, 66142, 65791, 80005, 106597, 111827, 98324, 90723, 62423, 124138, 72174, 87033, 74156, 66279, 57225, 62654, 46462, 110442, 67020, 22547, 84829, 114870, 70377, 78590, 79829, 133183, 88430, 86874, 58853, 58729, 54404, 79399, 45331, 85296, 109210, 55036]),
  (3236471, [94478, 81378, 86023, 99445, 86445, 99493, 45373, 74180, 128314, 107333, 112544, 94076, 56564, 105373, 82587, 69502, 77812, 67785, 74012, 34468, 64623, 111024, 63816, 35137, 62731, 106840, 80405, 96481, 75047, 135673, 72506, 76878, 96475, 82214, 57441, 59187, 48947, 84279, 96310, 53272]),
  (3106695, [74482, 49180, 109192, 69018, 70602, 67588, 84886, 51084, 114162, 76035, 71576, 79858, 118636, 80796, 72471, 74532, 74984, 106410, 76258, 48193, 78381, 61007, 88123, 106719, 111853, 66450, 61064, 23084, 74790, 46691, 67043, 120469, 93438, 81290, 59773, 59933, 30567, 92456, 112973, 100648]),
  (3173048, [33376, 76062, 92711, 84011, 65487, 91397, 106608, 122213, 42335, 57559, 117909, 63799, 110054, 77161, 55176, 69837, 79968, 73301, 67746, 83022, 94482, 79007, 59123, 79365, 73444, 92580, 85482, 53984, 81284, 104164, 106132, 121243, 81634, 103443, 52708, 89581, 100890, 37077, 30488, 77205]),
  (2825220, [59048, 108298, 46327, 77143, 44079, 106645, 49622, 51044, 43926, 129409, 62570, 106134, 73671, 66920, 66597, 106698, 105502, 78488, 61674, 64742, 54778, 79594, 77589, 55981, 61306, 33045, 76082, 38546, 75880, 50853, 66994, 72369, 43232, 67468, 103055, 91036, 64682, 68236, 53802, 82155]),
  (3369123, [78566, 121401, 62255, 76256, 47493, 83210, 54679, 115192, 93077, 50344, 34796, 103116, 109087, 90105, 119288, 93016, 90523, 107642, 100479, 99362, 32449, 72406, 53949, 86263, 67815, 95612, 96530, 82370, 70722, 86217, 98585, 74816, 124916, 78694, 68797, 70602, 106315, 106472, 89941, 75765]),
  (3307643, [90926, 92256, 99435, 35556, 88036, 55059, 98056, 67798, 55240, 109412, 124791, 63827, 60248, 75062, 55247, 115954, 82520, 58531, 107018, 86480, 71068, 75138, 58632, 131377, 24978, 87768, 94512, 106555, 89228, 77463, 84547, 83957, 78447, 65277, 102351, 90329, 74589, 82309, 111364, 96302]),
  (2987798, [85570, 43742, 105268, 78530, 87267, 35360, 52335, 133947, 59533, 72798, 96531, 79248, 74588, 58295, 59595, 46107, 87943, 84311, 88594, 98195, 65096, 133582, 86150, 47335, 73118, 63738, 66226, 68273, 40785, 40276, 39477, 55874, 92477, 95391, 92648, 78604, 88718, 74088, 64646, 93539]),
  (3519940, [92900, 75678, 60139, 103069, 128525, 74417, 79596, 91503, 82698, 84963, 46512, 120267, 51062, 74952, 90399, 79059, 71587, 85241, 116680, 61768, 103161, 82603, 91541, 96407, 101275, 81988, 48370, 68932, 132665, 120005, 73281, 89498, 82042, 94233, 122739, 112051, 96673, 48056, 67514, 135891])
]
private def row5 : MatrixRow := [
  (3231940, [85765, 89036, 82223, 74385, 95512, 89829, 88191, 80429, 75152, 69238, 71967, 72733, 82800, 89982, 68675, 75075, 81770, 76889, 66276, 70885, 72366, 76574, 80003, 84283, 70726, 89648, 73369, 80640, 60757, 90852, 78681, 65827, 79574, 88309, 92467, 101462, 101010, 100506, 77401, 80673]),
  (3044470, [118615, 76908, 48237, 94922, 56516, 71564, 116505, 66848, 83596, 55727, 88208, 69555, 57316, 53088, 98648, 49724, 97628, 62685, 102759, 36525, 97058, 62854, 110277, 89736, 87732, 115526, 108705, 46231, 84344, 40420, 103175, 35464, 78524, 88782, 67491, 71425, 59784, 79331, 54923, 57114]),
  (3318011, [87021, 75206, 79838, 121779, 65488, 50868, 84511, 57146, 105518, 117148, 100819, 79844, 71980, 106389, 83346, 107452, 63647, 94012, 57971, 74174, 62939, 111989, 74308, 21296, 97832, 122774, 65540, 87323, 67183, 124169, 105816, 73068, 97307, 91637, 53428, 92619, 50209, 84397, 109428, 40592]),
  (3194547, [77783, 52778, 110022, 82914, 101467, 98069, 67004, 68466, 60295, 26862, 59031, 100716, 53510, 43516, 69783, 115482, 114365, 96546, 86356, 97135, 95049, 60458, 64700, 76342, 96915, 82343, 76191, 100164, 92985, 82701, 72429, 107811, 67690, 87740, 61182, 72073, 99492, 79015, 116400, 20767]),
  (3038899, [64125, 75599, 103508, 90631, 78004, 71813, 58561, 71717, 74191, 89216, 40687, 61089, 128112, 87155, 59004, 54306, 55210, 75557, 46934, 55397, 77508, 77448, 96001, 128560, 105008, 92136, 78921, 47469, 93167, 66152, 26484, 107555, 100247, 62887, 76627, 59035, 41757, 95905, 97952, 67264]),
  (3059047, [27924, 67072, 62477, 84410, 72557, 92052, 86322, 95557, 83012, 66964, 116496, 67400, 112614, 85020, 75132, 47462, 62865, 81922, 77136, 70052, 76898, 101769, 66797, 86150, 47323, 81067, 105313, 50850, 70141, 111453, 95581, 124117, 55546, 54424, 38031, 70419, 123077, 49439, 46788, 69418]),
  (2936801, [63187, 105503, 49332, 78310, 49917, 119308, 64532, 47062, 25546, 113638, 72258, 75827, 100067, 85722, 66228, 80498, 102015, 62546, 98207, 64061, 66988, 93980, 61575, 50459, 64758, 30284, 73116, 79961, 75049, 34177, 85855, 72208, 68731, 84360, 97595, 109772, 65534, 51522, 82220, 64893]),
  (3110924, [65183, 109045, 65803, 75818, 108788, 100822, 105107, 89030, 68225, 68045, 79252, 54600, 32637, 81290, 64452, 57371, 42967, 99376, 74686, 87072, 118535, 77370, 59714, 36732, 92457, 59646, 82336, 89043, 70105, 64328, 88652, 107671, 105567, 36858, 86291, 53782, 53117, 103009, 84891, 111251]),
  (3325057, [57376, 72702, 119348, 38542, 78859, 34913, 90145, 95646, 81181, 108222, 117538, 67148, 78357, 69555, 63789, 110384, 78856, 42377, 115791, 71230, 66133, 60119, 74534, 112753, 46965, 75213, 123630, 96945, 103957, 75063, 97635, 71079, 70402, 64940, 115777, 89246, 66949, 95709, 120174, 105875]),
  (3157935, [102062, 86774, 59604, 43687, 61968, 72088, 53686, 70893, 84061, 40047, 113744, 114598, 111989, 88052, 114640, 104448, 50280, 57763, 34983, 112327, 103812, 64495, 97318, 70709, 71959, 83717, 65184, 121584, 94734, 81170, 39269, 74678, 83525, 83209, 70425, 83271, 67145, 76404, 44926, 102707])
]
private def row6 : MatrixRow := [
  (3194947, [84650, 67279, 74493, 66758, 91683, 80713, 99626, 66533, 91446, 75040, 74667, 81056, 88089, 98402, 75775, 87124, 85269, 100302, 79829, 81041, 69337, 85616, 77698, 80322, 73338, 68703, 84970, 76491, 75118, 83636, 63003, 65621, 82680, 86209, 85197, 57180, 90465, 90246, 75897, 73445]),
  (3057096, [116161, 65638, 47554, 108245, 56993, 63448, 100889, 82269, 71086, 74083, 84172, 77833, 51049, 70303, 113364, 85819, 56322, 88214, 105860, 44898, 76470, 63268, 116769, 109754, 66990, 106841, 103190, 51526, 43745, 38212, 95054, 62701, 54016, 101211, 77837, 79106, 64198, 57805, 57583, 66620]),
  (3545351, [96925, 111208, 89132, 98370, 44219, 87638, 76324, 112394, 70832, 90672, 42883, 66680, 108072, 72636, 120209, 87272, 112166, 114073, 105725, 99034, 57402, 65078, 81796, 88641, 81605, 90016, 59040, 105417, 75367, 85450, 116826, 76248, 113352, 70262, 65236, 67013, 121025, 97456, 93811, 127846]),
  (3023733, [86549, 49891, 104622, 105058, 128930, 85963, 66526, 63635, 67517, 48724, 56713, 68314, 58942, 42150, 77870, 98661, 86604, 73677, 82766, 84768, 69992, 67384, 60906, 89741, 96039, 63049, 44683, 121634, 98319, 66838, 88592, 95923, 26323, 75199, 41027, 77665, 88352, 98941, 93385, 21861]),
  (3254933, [80831, 87168, 89342, 95937, 82568, 84330, 92282, 61743, 61434, 83201, 58755, 79356, 105080, 95320, 57155, 49895, 82987, 63253, 40901, 56089, 72083, 90870, 84679, 136290, 121991, 83741, 83289, 73181, 85705, 59170, 28491, 131864, 128775, 83375, 72752, 91456, 52796, 69783, 117201, 79814]),
  (3146555, [32220, 75381, 104230, 56793, 78922, 82128, 92216, 67789, 87818, 81142, 96665, 64652, 115151, 64590, 93278, 59843, 77753, 97227, 75338, 62993, 103143, 84106, 79610, 70923, 66296, 80288, 101555, 53722, 65951, 110175, 118738, 128264, 70501, 90299, 54139, 77224, 102283, 26915, 29951, 66343]),
  (3441741, [90076, 85988, 66358, 41887, 36943, 88962, 71065, 85312, 96878, 53479, 111883, 104475, 102153, 64432, 89256, 80113, 70210, 95838, 57074, 116231, 112680, 77519, 134675, 67347, 94090, 99113, 75531, 133772, 87166, 87990, 69469, 86797, 77057, 80758, 132625, 98905, 78929, 86841, 90258, 61606]),
  (2972472, [40108, 102489, 58129, 90419, 120184, 88673, 107199, 90642, 85801, 74997, 55811, 26399, 56432, 83945, 70852, 64369, 41359, 70396, 70631, 120907, 101509, 43033, 68900, 48756, 71412, 89660, 73466, 80413, 68047, 55555, 89027, 89349, 93867, 30701, 111863, 51025, 46200, 84334, 74119, 81494]),
  (3007581, [46272, 95176, 80561, 93790, 96446, 84858, 90292, 92404, 64486, 70283, 70272, 52859, 34039, 79877, 79279, 74052, 28974, 83891, 51302, 104567, 100053, 54635, 62751, 42119, 99267, 96436, 82765, 71771, 54598, 66930, 76877, 83363, 92242, 34462, 125808, 50740, 68928, 116917, 61698, 91541])
]
private def row7 : MatrixRow := [
  (3114772, [94476, 78436, 73595, 66858, 96690, 67828, 80332, 77686, 69406, 81266, 63020, 77482, 86660, 100815, 75095, 92259, 75181, 75993, 64180, 84852, 80876, 89180, 78805, 77456, 73594, 69292, 86828, 67011, 75354, 83910, 80855, 71408, 71030, 72098, 73148, 50433, 83817, 75544, 80711, 91312]),
  (2966373, [50389, 113330, 34746, 67265, 49404, 113734, 76574, 54499, 36665, 92762, 76866, 122245, 118631, 59754, 53634, 84319, 83122, 63846, 101148, 76874, 43327, 108833, 78035, 44143, 87620, 52284, 83378, 61341, 94475, 47425, 81226, 48701, 74505, 68377, 82134, 98761, 71099, 67694, 88850, 54358]),
  (3514999, [113151, 119531, 104778, 95036, 50959, 118535, 70489, 124635, 119681, 94125, 63922, 78519, 88604, 92386, 135286, 85907, 107863, 79820, 95603, 120890, 55571, 51897, 33953, 103439, 101293, 83975, 76667, 88045, 69787, 58407, 87237, 68702, 90785, 74368, 66887, 58656, 114511, 93693, 82548, 94858]),
  (3029529, [60880, 51024, 109840, 120985, 96282, 84082, 61899, 66937, 68482, 0, 46140, 71712, 69993, 66056, 79830, 119337, 88368, 102735, 65331, 65935, 90049, 78292, 49698, 90733, 74342, 64014, 56940, 115654, 122728, 68586, 79963, 81557, 44769, 98595, 93824, 63085, 85921, 70136, 76650, 28145]),
  (3171093, [70301, 84692, 86742, 75970, 79300, 92881, 66254, 49495, 75209, 76728, 70044, 53770, 95451, 62628, 69515, 80921, 69974, 59670, 53084, 63464, 82882, 72093, 111629, 121348, 104170, 79112, 55099, 42383, 54180, 80305, 44071, 137301, 107685, 100763, 63129, 95846, 51151, 86830, 133099, 111924]),
  (3452457, [70995, 57932, 56566, 94233, 115580, 57317, 94953, 89708, 84616, 84248, 71010, 118137, 46497, 97231, 107440, 66145, 72415, 86244, 122181, 60448, 88173, 86083, 90048, 95103, 115974, 71635, 55267, 63301, 135575, 104815, 66034, 77773, 74216, 80183, 117001, 108682, 105607, 57882, 80739, 124470]),
  (3223850, [99646, 78939, 76354, 25624, 39617, 96022, 79323, 75526, 98912, 31521, 102101, 107685, 93562, 86490, 97165, 86208, 70586, 69470, 18642, 124643, 100337, 53986, 126057, 57866, 71953, 108075, 58099, 107024, 99210, 88644, 59173, 68684, 70435, 70356, 101155, 103527, 88935, 88148, 61150, 83000]),
  (3367643, [73263, 67308, 127506, 35976, 78404, 52240, 85940, 76275, 79262, 102206, 96685, 74628, 52397, 55451, 60565, 113797, 92105, 54979, 98443, 87585, 57361, 88006, 70791, 118645, 62214, 76408, 142691, 98016, 111112, 94367, 91959, 76990, 85953, 71421, 95827, 107153, 57749, 118832, 71947, 105186])
]
private def row8 : MatrixRow := [
  (3224214, [81886, 81097, 68893, 61124, 112157, 80178, 89533, 80054, 74539, 84091, 86880, 91984, 84909, 86542, 76477, 72186, 85384, 78452, 80076, 76309, 72968, 82273, 75909, 91107, 74641, 87907, 61044, 90299, 55992, 80814, 91179, 79648, 77129, 92131, 90804, 69566, 77094, 85860, 77535, 77563]),
  (2991420, [118528, 86985, 38286, 72929, 56907, 54799, 93104, 66797, 71439, 46727, 65467, 52167, 54192, 71638, 83330, 77246, 89323, 45439, 102023, 47752, 87438, 60441, 121294, 82024, 92847, 115994, 117847, 54304, 79769, 71766, 77812, 63536, 56516, 115641, 83213, 36277, 90304, 52116, 66438, 70765]),
  (3267404, [124488, 92038, 85451, 109397, 72112, 79877, 61888, 74072, 113494, 81274, 94204, 63014, 71676, 117571, 65640, 105943, 58679, 71713, 69993, 74237, 39112, 118731, 84758, 24441, 78374, 102168, 63181, 61318, 77169, 128877, 97202, 86275, 88092, 90189, 67211, 80365, 53104, 96930, 98254, 44892]),
  (3362413, [97411, 65795, 89806, 127029, 88781, 82763, 78350, 94334, 111366, 101036, 92363, 69255, 86537, 122524, 76250, 89989, 67808, 77018, 59666, 57632, 56832, 102043, 94100, 29553, 80367, 95814, 90558, 94289, 72059, 125375, 98543, 68078, 85853, 77422, 71092, 95117, 51890, 68484, 122468, 46763]),
  (3108613, [45182, 86256, 73777, 83086, 65052, 55463, 88172, 99313, 80356, 104589, 99388, 62580, 104947, 76931, 48787, 62684, 79091, 61906, 48377, 95415, 101257, 75860, 50688, 90900, 76235, 72806, 82305, 75967, 88752, 122565, 98842, 123197, 56053, 84603, 43155, 87052, 119443, 43566, 25505, 68510]),
  (2778618, [70576, 97988, 49832, 68143, 47307, 124382, 64841, 61748, 31913, 111980, 76425, 92132, 72237, 77228, 49751, 87039, 93963, 82392, 67543, 37210, 30700, 39963, 77971, 47346, 63517, 14089, 74375, 67851, 81037, 68467, 75173, 59908, 78035, 79990, 99550, 101239, 69072, 65382, 60900, 59423]),
  (3030843, [110433, 61414, 94301, 89624, 79651, 63762, 29128, 88277, 86914, 91500, 77779, 67876, 67758, 64148, 70266, 42940, 78990, 85231, 93767, 99934, 124716, 119216, 66294, 60030, 26702, 46915, 74058, 66501, 48179, 44300, 58321, 48133, 87046, 113985, 83717, 90120, 96632, 63106, 83612, 85567])
]
private def row9 : MatrixRow := [
  (3188333, [61279, 67450, 60780, 71853, 80983, 78864, 83070, 86400, 79073, 91929, 69971, 85116, 79753, 94259, 62788, 83525, 82692, 64325, 95161, 79009, 79883, 73385, 75680, 72739, 75371, 94316, 69548, 89800, 71423, 85374, 71845, 74226, 82662, 88647, 76909, 85081, 87146, 107166, 83522, 85330]),
  (3088449, [115527, 73994, 33631, 83903, 61539, 46893, 89659, 99824, 72285, 84607, 85792, 46140, 54614, 87470, 120719, 81407, 92433, 71836, 98446, 41660, 107491, 48842, 103194, 84633, 82688, 98190, 135648, 54325, 81382, 37664, 78691, 73838, 48888, 95288, 61671, 74271, 73235, 82372, 72407, 51352]),
  (3280496, [121035, 97811, 85740, 129382, 88700, 62961, 80629, 75829, 101394, 87106, 102191, 102110, 63757, 121214, 78917, 106418, 54769, 81410, 56314, 57108, 54601, 119400, 63268, 32846, 69944, 85570, 74064, 71411, 63023, 115090, 101923, 88021, 74489, 92979, 64840, 71161, 37715, 97397, 96144, 51815]),
  (3122258, [62101, 63996, 88882, 82415, 81165, 68339, 66040, 32773, 110081, 89212, 78260, 75232, 107578, 90685, 54050, 62547, 87724, 105036, 63665, 67295, 93601, 66135, 97498, 138627, 101952, 79261, 68946, 24700, 57828, 70548, 48611, 108330, 106129, 68007, 55546, 62706, 49989, 87068, 123852, 75848]),
  (3236187, [37615, 92786, 100980, 103610, 73177, 67315, 91278, 89504, 63263, 68886, 134020, 72969, 109132, 95224, 76139, 92053, 75815, 77338, 116884, 77014, 91081, 69787, 68435, 75850, 67608, 75773, 78592, 61112, 58726, 110767, 78586, 127736, 84533, 81897, 44543, 107963, 110489, 28964, 23545, 75198]),
  (3225904, [52188, 108736, 119985, 31872, 54127, 45365, 82331, 73806, 74662, 84558, 97397, 69883, 49761, 57168, 70418, 90970, 72586, 79889, 102953, 83015, 75989, 78926, 78355, 126480, 40950, 56512, 121727, 106495, 104822, 127373, 89492, 51508, 75905, 69841, 95565, 81712, 48204, 87458, 116251, 90669])
]
private def row10 : MatrixRow := [
  (3197218, [69450, 89640, 70759, 74513, 89345, 77916, 85440, 62916, 98790, 76414, 80527, 77351, 70047, 82327, 69139, 57649, 85076, 93074, 80785, 83063, 64817, 74242, 73511, 76714, 79651, 90653, 82244, 94383, 74870, 70550, 81355, 80385, 59914, 94294, 83867, 83826, 81335, 95009, 85127, 96250]),
  (3047205, [124933, 83894, 42930, 93411, 59296, 36423, 119937, 67035, 56842, 57152, 80452, 65707, 54717, 82598, 112706, 83418, 83765, 49955, 102563, 60950, 82025, 54789, 116515, 97357, 76292, 102640, 113936, 67717, 56631, 70360, 75452, 69604, 55935, 96172, 76325, 41578, 74939, 51788, 77383, 71083]),
  (3067454, [78409, 58510, 106484, 79438, 116674, 96436, 54015, 45727, 71423, 40434, 74862, 82014, 73667, 38551, 73783, 113007, 117292, 86230, 116984, 69893, 94995, 69770, 52655, 71156, 119988, 76420, 54155, 126774, 89299, 82841, 73390, 72716, 54162, 62943, 44400, 79420, 74485, 67466, 85525, 21061]),
  (3291075, [63896, 77950, 112525, 88294, 72154, 85791, 77297, 51519, 53883, 103229, 87773, 73510, 72700, 88102, 95070, 75582, 68742, 99729, 48656, 57189, 85280, 73716, 83619, 118917, 119327, 112492, 80481, 49147, 70776, 61879, 28656, 113543, 118983, 84618, 73995, 94850, 78235, 94163, 120564, 74243]),
  (3027507, [62265, 88337, 66074, 83951, 105143, 90529, 114733, 92578, 74205, 84850, 63676, 27490, 60915, 37587, 54695, 86642, 33528, 96608, 74756, 109511, 99906, 63705, 92914, 39473, 101389, 62827, 79043, 87804, 57215, 78272, 80788, 68275, 116216, 30835, 85212, 60545, 77031, 89975, 62411, 85598])
]
private def row11 : MatrixRow := [
  (3187133, [79003, 80775, 83545, 61970, 103424, 97037, 86691, 64493, 80694, 91086, 73617, 85154, 79648, 85969, 75496, 65283, 78479, 74588, 79575, 85021, 70290, 81250, 78528, 86467, 58508, 97261, 72985, 86473, 75278, 83955, 75723, 72985, 64464, 76977, 87140, 60851, 89046, 88546, 87381, 81477]),
  (3425762, [86507, 106110, 86356, 82554, 49714, 115631, 74735, 134234, 97234, 83651, 69652, 73679, 112299, 71567, 115790, 83188, 91281, 110005, 96320, 96166, 41215, 50102, 56693, 86505, 113125, 89594, 68146, 86121, 93374, 72271, 115624, 57596, 89602, 97730, 51633, 39067, 81585, 78795, 98138, 122173]),
  (2956771, [60358, 63050, 101601, 111781, 92320, 69943, 76191, 72058, 68244, 32902, 59974, 93081, 46080, 25091, 73916, 129362, 106099, 89564, 51497, 86999, 75763, 74094, 44078, 98093, 95196, 83352, 47550, 103724, 95772, 76525, 85726, 64608, 37218, 54285, 51979, 69975, 78106, 83176, 98027, 29413]),
  (3144383, [105316, 53934, 72981, 35136, 22702, 80802, 90591, 65695, 99321, 51656, 108763, 103498, 114867, 109092, 90289, 73886, 63513, 73895, 41974, 84480, 96327, 59722, 105856, 73184, 93415, 75959, 44053, 110355, 98912, 71233, 71297, 50375, 65308, 58307, 90514, 111909, 82161, 101703, 50558, 90844])
]
private def row12 : MatrixRow := [
  (3208162, [85838, 71067, 73817, 83388, 107970, 82248, 72238, 79655, 77850, 72031, 78856, 87866, 93257, 78925, 73996, 79673, 76157, 67818, 77542, 88148, 67731, 65060, 88268, 78986, 71928, 64991, 87801, 75414, 65134, 88220, 89412, 70568, 91168, 85247, 86298, 76156, 96283, 102690, 71781, 76686]),
  (3084368, [126848, 100400, 47169, 88200, 59655, 76080, 102411, 81180, 75192, 56667, 54370, 48144, 52860, 61318, 89280, 69814, 82000, 50498, 112844, 41842, 99944, 92923, 126509, 107126, 96829, 99088, 121147, 66110, 60591, 57916, 85577, 54514, 59702, 102974, 42756, 69174, 70011, 85436, 50536, 58733]),
  (3189046, [20863, 93719, 91639, 112000, 68810, 75990, 101378, 102235, 90062, 74697, 112808, 60291, 122420, 71414, 93475, 51897, 113135, 47642, 59339, 64963, 103554, 87890, 63034, 84172, 42695, 90876, 79167, 53903, 76872, 110915, 105902, 111798, 83010, 64528, 72037, 88105, 96596, 45349, 35123, 64743])
]
private def row13 : MatrixRow := [
  (3248913, [79177, 87141, 77134, 91428, 75980, 72053, 74456, 58210, 97860, 77928, 78225, 92253, 70145, 95520, 65554, 67478, 73380, 89288, 84265, 88890, 79612, 82403, 68985, 82570, 94842, 64348, 91066, 99175, 73115, 76092, 83718, 81220, 71907, 86302, 80913, 85891, 89593, 93268, 76377, 91151]),
  (3231481, [79425, 70368, 94239, 82486, 84262, 95605, 89904, 40266, 65114, 86320, 65370, 63235, 123038, 71124, 84109, 45552, 51330, 76350, 61136, 62858, 71395, 85439, 91371, 122573, 95930, 88519, 81368, 52787, 94783, 61607, 37912, 113410, 124068, 89595, 41407, 92018, 78882, 112471, 126808, 77047])
]
private def row14 : MatrixRow := [
  (3225191, [74721, 85907, 73699, 81788, 98576, 79487, 88485, 70974, 72087, 74379, 76885, 70974, 86877, 104892, 81590, 68524, 93195, 87767, 78198, 94435, 58439, 88722, 80453, 84910, 87063, 75957, 90309, 97195, 64394, 72762, 78799, 73018, 68062, 80699, 82986, 87882, 76922, 65062, 80565, 87552])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private def certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private def cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private def packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 79487 (40 * (79487 * 79487))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 79487 (40 * (79487 * 79487)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private def packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 79487 (40 * (79487 * 79487))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 79487 (40 * (79487 * 79487)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private def packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 79487 (40 * (79487 * 79487))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 79487 (40 * (79487 * 79487)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x011bfcf : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x011bfcf : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x011bfcf : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x011bfcf : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x011bfcf : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x011bfcf : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 79487 40 certificate certificateShape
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

end Mask11BFCF

namespace Mask11EDFE

private def points : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 2. -/
private def E1 : List Nat := [1, 2, 4, 5, 6, 8, 11, 13, 14]
private def I1 : List (Nat × Nat) := [(0, 2), (1, 3), (3, 0), (4, 6), (5, 7), (7, 4), (9, 10), (10, 8), (11, 9)]
private def A1 : List (List Int) := [
  [], [243, -94], [], [],
  [-1498, -3521, -1107], [85, 40], [14393, 14181, -925], [-722, -397],
  [18979, -21589, -5480, -844], [], [], [],
  [-1384, -3184, -1019], [], [-32, -39], [-15401, 11836, -1790],
  [18646, -21119, -5349, -861], [181, -130, -269], [], [],
  [59, 8], [395, 148], [-109, -189], [-1616, -3704, -1184],
  [17892, -20333, -5151, -787], [13591, 13402, -845], [-21390, 16360, -2514], [],
  [], [], [418, -610, -192, 112], [-159, 262, 274],
  [-4899, 3759, -574], [-226, 496], [], [6729, 460, -12750],
  [], [], [], [],
  [3772, 3676, -167], [-81, -45], [-372, 256], [7157, 487, -13539],
  [], [], [], [],
  [], [], [-30, 227, 192], [3763, 237, -7170],
  [-209, 464], [-798, 546], [], [],
  [], [], [], [],
  [-104, 15], [], [], [],
  [], [], [], [],
  [], [], [], [-94, 77],
  [], [], [], [],
  [], [], [], [],
  []]
private def B1 : List (List Int) := [
  [], [], [-975, -23151, -3423, 13694, -10041, 5251], [],
  [], [], [], [],
  [], [19584, -7332, 10214], [], [],
  [], [], [], [],
  [], [], [], [-221, -21235, -3016, 12722, -9608, 5172],
  [], [], [], [],
  [], [], [], [-88, -4730, -26117, 17529],
  [13386, 20080, 5687, -10051], [-9129, -8604, 774, -26524], [], [],
  [-646, -21548, -3120, 12818, -9470, 4997], [], [], [],
  [12911, -6225, 26411], [-74, -4809, -26570, 17835], [-24821, 2406, 2981], [20119, -7495, 10509],
  [], [], [], [],
  [], [-28587, 2765, 3455], [-8861, -8016, 830, -25911], [-42, -3676, -20471, 13745],
  [], [-455, -22809, -3273, 13626, -10139, 5451], [], [],
  [], [], [952, -29], [93, -16],
  [-4751, 17345, 9918], [-8163, -7596, 809, -24081], [9933, -4836, 20259], [13431, 20266, 5674, -10167],
  [], [], [-363, -21087, -2922, 12537, -9491, 4951], [-3855, 13994, 7986],
  [], [157, -27], [14338, 21981, 5949, -11068], [-27516, 2674, 3324],
  [11302, -5217, 23325], [-387, -23224, -3306, 13898, -10397, 5569], [], [],
  [], [-3855, 13978, 7938], [1112, -69], [-106, -3688, -20092, 13450],
  [14990, 22780, 6275, -11433], [-8671, -7805, 760, -25474], [], [17585, -6557, 9185],
  []]
private def w1 : List Nat := [45000, 92915, 76772, 69412, 74055, 78157, 99497, 106241, 77146, 0, 45000, 82950, 83554, 67640, 79256, 100973, 78847, 106330, 0, 0, 44999, 76915, 88458, 88036, 60874, 101745, 83359, 0, 0, 0, 44968, 91420, 80403, 84739, 77668, 79685, 0, 0, 0, 0, 43610, 77531, 93364, 69494, 74314, 0, 0, 0, 0, 0, 44994, 80383, 85035, 80671, 0, 0, 0, 0, 0, 0, 44998, 75865, 83745, 0, 0, 0, 0, 0, 0, 0, 45000, 98168, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index1 : shiftIndexOk points E1 I1 2 = true := by decide
private def lengths1 : SevenPointCertificate.shiftCheck E1 A1 B1 w1 6 = true := by decide
private def fast1 : SevenPointCertificate.groupRows E1
    (SevenPointCertificate.resZ E1 A1 B1 w1) = true := by decide +kernel
private theorem dominant1 : (SevenPointCertificate.pairsList E1.length).all
    (SevenPointCertificate.shiftRow E1 A1 B1 w1) = true :=
  SevenPointCertificate.shiftRow_of_fast E1 A1 B1 w1 _ lengths1
    (SevenPointCertificate.fast_of_group _ _ fast1)

/-! Shift 5. -/
private def E2 : List Nat := [1, 2, 3, 5, 6, 8, 10, 11, 15]
private def I2 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (4, 8), (5, 9), (7, 10), (8, 12), (9, 13), (12, 14)]
private def A2 : List (List Int) := [
  [], [], [-248, -94], [-29, 234],
  [742, 649], [810, -209], [157, -394, 287], [-5738, 7287, -5931],
  [-4506, -17157, -3005], [], [159, 84], [849, -321],
  [-35, -39], [-237, 738], [1062, -163], [-3806, 4853, -3956],
  [6675, -6217, -8067], [-478, -363], [], [],
  [-438, -313], [-357, 1122], [946, -240], [-12, 38],
  [3737, -3432, -4482], [395, -233], [-26, 25], [],
  [], [], [], [341, -889, 644],
  [9744, -9126, -11811], [], [-2784, -10560, -1867], [230, 29],
  [], [], [], [],
  [-847, 1187, -967], [442, -243], [-1610, -6169, -1065], [-447, -341],
  [253, -74], [], [], [],
  [], [], [295, -688, 482], [-1077, 1022],
  [], [], [], [],
  [], [], [], [],
  [-116, -79], [371, -89], [502, -193], [],
  [], [], [], [],
  [], [], [], [-173, -166],
  [], [], [], [],
  [], [], [], [],
  [330, -24]]
private def B2 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [-23578, -6271, -2684, 15321], [], [],
  [], [], [], [],
  [], [23208, -10984, -14473], [-1507, -24505, 8813], [-22483, -5987, -2554, 14721],
  [], [], [], [],
  [], [], [-18480, -25020, 2086], [-6296, -5627, 2825, -27301],
  [-19155, 7962, 22597], [12500, -20444, 9954], [], [],
  [-1737, -27835, 9997], [], [], [],
  [-26059, 5922, 3358, 13762, 1329], [-6641, -5848, 3005, -28590], [-18204, 7610, 21514], [-20700, -5495, -2413, 13531],
  [], [], [], [],
  [], [15451, -25127, 12090], [7895, 22283], [-25451, 5818, 3178, 13483, 1354],
  [], [-1542, -25334, 9117], [], [],
  [], [], [22724, 4288, -8891], [-14904, -20008, 1693],
  [21937, -10398, -13587], [-24166, 5618, 2994, 12558, 1465], [-5833, -5120, 2638, -24855], [12223, -19758, 9449],
  [], [], [], [-5329, 22925],
  [22315, 4209, -8724], [-15274, -20544, 1724], [7113, 20083], [-22176, 5115, 2808, 11745, 1123],
  [-17896, 7451, 21117], [-25839, -6812, -2950, 16758], [], [],
  [], [], [], [-4339, 18775],
  [22912, 4319, -8958], [21398, -10133, -13248], [-24631, 5524, 3226, 12920, 1258], [-7242, -6426, 3287, -31357],
  []]
private def w2 : List Nat := [45000, 78140, 85974, 78765, 74122, 69151, 89294, 86240, 103814, 0, 44998, 81729, 72953, 74733, 91999, 86047, 82995, 76545, 0, 0, 44985, 86266, 77344, 76233, 79010, 87072, 71406, 0, 0, 0, 45000, 87552, 60224, 80781, 91164, 101430, 0, 0, 0, 0, 44844, 83621, 83660, 86732, 88802, 0, 0, 0, 0, 0, 44959, 88436, 78914, 83196, 0, 0, 0, 0, 0, 0, 44998, 69812, 79178, 0, 0, 0, 0, 0, 0, 0, 45000, 65606, 0, 0, 0, 0, 0, 0, 0, 0, 44994]
private def index2 : shiftIndexOk points E2 I2 5 = true := by decide
private def lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 5 = true := by decide
private def fast2 : SevenPointCertificate.groupRows E2
    (SevenPointCertificate.resZ E2 A2 B2 w2) = true := by decide +kernel
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true :=
  SevenPointCertificate.shiftRow_of_fast E2 A2 B2 w2 _ lengths2
    (SevenPointCertificate.fast_of_group _ _ fast2)

/-! Shift 6. -/
private def E3 : List Nat := [1, 2, 4, 5, 7, 8, 10, 14, 20]
private def I3 : List (Nat × Nat) := [(0, 6), (1, 7), (3, 4), (4, 9), (6, 10), (7, 11), (8, 13), (11, 12), (14, 0)]
private def A3 : List (List Int) := [
  [69, -42], [-226, 82, -185], [-569, 303], [-12, 3],
  [], [-2198, -8241, 3717, -4803], [-19452, -4748, 2264], [-76, 109, 34],
  [], [], [], [],
  [155, 430], [-3563, -13377, 6042, -7795], [-1147, -700], [-1602, 2627],
  [-16764, -4347, 1766], [], [], [],
  [131, -137, 137], [-1295, -4889, 2201, -2851], [1334, 19], [228, 647],
  [13, 22], [119, -315], [328, -528], [],
  [], [], [-136, 123, 187], [-2049, 3347],
  [124, -309], [469, -185], [], [-446, 222],
  [], [], [], [],
  [-47, -81], [-132, 400, 162], [-86, 243], [],
  [707, -368], [], [], [],
  [], [], [-2613, -500, 418], [],
  [5, -37], [-308, 128, -267], [], [],
  [], [], [], [],
  [], [258, -424], [-1699, -1029], [],
  [], [], [], [],
  [], [], [], [-5015, -18837, 8517, -10986],
  [], [], [], [],
  [], [], [], [],
  [0, 8]]
private def B3 : List (List Int) := [
  [], [], [5632, 16333, 21304, 1677], [],
  [], [], [], [],
  [-9278, -5728, 14, 25070, -5109], [18474, -18002, 8990], [], [],
  [], [], [], [],
  [], [-10751, 13112, 8314, 28694], [], [5956, 17335, 22547, 1806],
  [], [], [], [],
  [], [], [-15283, 12022, -10845, -18850], [-14336, 10731, -10329, -18152],
  [-12790, -22082, 2195], [-9637, -5823, -45, 25882, -5045], [], [],
  [5700, 16959, 21924, 1750], [], [], [-7624, 6309, -24892],
  [-9625, -5905, -133, 25933, -5223], [-27031, -13337], [-13156, -22638, 2227], [5713, 16895, 21794, 1723],
  [], [], [], [],
  [5762, 9375], [-7736, 9445, 5979, 20637], [-9126, -5486, 53, 24357, -4748], [-14043, 9549, -10126, -19144],
  [], [15971, -15553, 7821], [], [],
  [], [8170, -20951, -10295], [], [7480, -19209, -9423],
  [-20736, -20516], [-24040, -11872], [-15219, -26237, 2615], [-9422, 11545, 7268, 25220],
  [], [17917, -17460, 8714], [], [7683, -19603, -9721],
  [3996, 6537], [-6426, 5319, -20943], [-15107, 10820, -10731, -19636], [-10078, 12340, 7813, 26961],
  [-9424, -5649, 118, 25176, -4861], [], [], [],
  [], [], [], [],
  [], [], [-8522, 7007, -27752], [-22585, -22330],
  []]
private def w3 : List Nat := [44999, 82685, 82220, 82156, 78633, 83981, 99697, 93107, 81325, 0, 45000, 77619, 87187, 60124, 83450, 93839, 101911, 61001, 0, 0, 44996, 76965, 85384, 82104, 77455, 94584, 77428, 0, 0, 0, 44995, 79428, 79802, 84043, 77698, 84109, 0, 0, 0, 0, 44999, 92082, 73654, 67910, 113913, 0, 0, 0, 0, 0, 44636, 74453, 81089, 89406, 0, 0, 0, 0, 0, 0, 45000, 84897, 75207, 0, 0, 0, 0, 0, 0, 0, 45000, 40901, 0, 0, 0, 0, 0, 0, 0, 0, 44999]
private def index3 : shiftIndexOk points E3 I3 6 = true := by decide
private def lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 5 = true := by decide
private def fast3 : SevenPointCertificate.groupRows E3
    (SevenPointCertificate.resZ E3 A3 B3 w3) = true := by decide +kernel
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true :=
  SevenPointCertificate.shiftRow_of_fast E3 A3 B3 w3 _ lengths3
    (SevenPointCertificate.fast_of_group _ _ fast3)

/-! Shift 7. -/
private def E4 : List Nat := [1, 3, 4, 6, 7, 8, 13, 14, 20]
private def I4 : List (Nat × Nat) := [(0, 7), (2, 4), (3, 5), (5, 10), (6, 11), (7, 8), (10, 12), (11, 13), (14, 1)]
private def A4 : List (List Int) := [
  [158, -73, 124], [], [], [-26, -356],
  [-3, 226], [4121, 9155, -3950], [-191, -1603, 1304], [95, -180],
  [459, 261], [], [-146, -142], [-254, 561, -274],
  [4122, 9255, -4017], [149, 137], [8, 73], [-229, -63],
  [10282, 19734, 7889], [-3, 147], [], [],
  [29, 2], [211, 198], [31, 288], [-49, -655],
  [12996, 24952, 9996], [-110, 106], [], [],
  [], [], [1069, 2011, 672], [-155, 133],
  [-202, -1724, 1376], [], [-487, 39, 1000], [72, 51],
  [], [], [], [],
  [-117, -1344, 961], [146, -289], [-316, 34, 650], [-393, -7],
  [-48, 80, -47], [], [], [],
  [], [], [125, 70], [473, -79],
  [], [448, 4], [], [],
  [], [], [], [],
  [201, 115], [], [197, -211], [],
  [], [], [], [],
  [], [], [36, 334], [3714, 8303, -3611],
  [], [], [], [],
  [], [], [], [],
  [-91, -1, 201]]
private def B4 : List (List Int) := [
  [], [], [-9901, 7392, -28930], [],
  [], [], [], [],
  [5178, -17680, 20819, 4191], [-8186, 5854, -23359], [], [],
  [], [], [], [],
  [], [7019, -27721, -5851, -4370], [], [-11084, -24349, -6325, -8389],
  [], [], [], [],
  [], [], [3480, 122, 27288], [-4313, 25198, 16981],
  [6293, -25475, -5388, -4149], [15237, -12337, -17812, -11801], [], [],
  [], [], [], [2430, -21594, -14521],
  [5195, -17800, 21186, 4139], [3524, 173, 27894], [6662, -26299, -5565, -4148], [-11471, -24763, -6479, -8321],
  [], [], [], [],
  [-22913, 2908, 16720], [14855, -11929, -17210, -11274], [-3741, 22708, 15197], [3632, 265, 28852],
  [-7884, 5801, -23011], [-10450, -23137, -5901, -7847], [], [],
  [], [-23265, 6545], [-22906, 2908, 16732], [4734, -2295],
  [], [13147, -10685, -15444, -10339], [5142, -17617, 20724, 4159], [-4033, 23844, 16023],
  [], [], [], [-28200, 7927],
  [2455, -21601, -14518], [5530, -2680], [6575, -25778, -5434, -4023], [15071, -12198, -17610, -11655],
  [5145, -17538, 20768, 4148], [-11661, -25389, -6662, -8731], [], [],
  [], [], [], [],
  [], [], [-22545, 2862, 16443], [2855, -25284, -16998],
  []]
private def w4 : List Nat := [44996, 87653, 70519, 72898, 79506, 74866, 79128, 77093, 80465, 0, 44997, 78670, 77318, 80470, 81969, 118613, 57957, 76446, 0, 0, 44999, 77949, 80785, 77692, 75425, 118109, 82161, 0, 0, 0, 44715, 77196, 88488, 88378, 82263, 85846, 0, 0, 0, 0, 44862, 82948, 80792, 78898, 79347, 0, 0, 0, 0, 0, 44998, 77911, 80871, 90785, 0, 0, 0, 0, 0, 0, 44996, 74940, 80653, 0, 0, 0, 0, 0, 0, 0, 44994, 68392, 0, 0, 0, 0, 0, 0, 0, 0, 44996]
private def index4 : shiftIndexOk points E4 I4 7 = true := by decide
private def lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 4 = true := by decide
private def fast4 : SevenPointCertificate.groupRows E4
    (SevenPointCertificate.resZ E4 A4 B4 w4) = true := by decide +kernel
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true :=
  SevenPointCertificate.shiftRow_of_fast E4 A4 B4 w4 _ lengths4
    (SevenPointCertificate.fast_of_group _ _ fast4)

/-! Shift 8. -/
private def E5 : List Nat := [2, 3, 4, 5, 6, 7, 8, 13, 20]
private def I5 : List (Nat × Nat) := [(1, 4), (2, 5), (3, 6), (4, 10), (5, 11), (6, 8), (7, 9), (10, 13), (14, 2)]
private def A5 : List (List Int) := [
  [], [499, -424], [750, 1427, 1693], [-210, 354],
  [375, 8642, 7562], [-5272, -199, -7769], [16, 16, -10], [13371, -4439, -9205],
  [], [], [534, 1493, 1130], [72, 31],
  [792, 17735, 15557], [-2910, -92, -4267], [208, 207, -82], [-3, -16],
  [-522, 719, -180], [], [], [],
  [668, 769], [-8116, -319, -11945], [-317, -315, 129], [-39, -113],
  [-535, 883], [1151, -567, -20152], [], [],
  [], [], [1108, -268, -843], [-1534, 2134, -490],
  [312, -117, -2083], [-18, -119], [], [-79, 67],
  [], [], [], [],
  [-85, 34, 604], [-29, -349], [-331, 2], [],
  [1293, 2566, 2871], [], [], [],
  [], [], [-312, 74], [13715, -4638, -9374],
  [-796, -108], [46, 10], [], [],
  [], [], [], [],
  [-624, 877, -184], [], [1611, 995], [],
  [], [], [], [],
  [], [], [], [909, 20312, 17827],
  [], [], [], [],
  [], [], [], [],
  [-312, -44]]
private def B5 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [-13591, 18011, -18745, 2612], [-13330, -10457, 6597, -8677, -14725], [], [],
  [], [], [], [],
  [], [-23900, 12917, -4731, -9408, 11277], [4214, -10324, -24421, -4844], [-15718, -12986, 9232, -11652, -19572],
  [], [], [], [],
  [], [], [-11210, -3910, 23879, 12427], [-19489, 11851, -3206, -8150, 9664],
  [-12197, 16219, -16876, 2363], [-5811, -30931, 12702], [], [],
  [], [4001, -10046, -23657, -4687], [], [1265, -6444],
  [-11575, -1752, 23803, 11110], [-19491, 10473, -3761, -7552, 9070], [-11752, 15504, -16145, 2241], [-11708, -11631, 7784, -10831, -16334],
  [], [], [], [],
  [-21067, -3264], [-4444, -19850, 19924], [-11491, -617, 23236, 10136], [-18837, 11467, -2889, -7733, 9154],
  [4532, -11139, -26265, -5178], [-16030, -12545, 8027, -10515, -17836], [], [],
  [], [-16484, 26582], [-4420, -23601, 9672], [-5075, -22916, 23097],
  [-10405, -3626, 21952, 11519], [], [4618, -11446, -26998, -5316], [-11866, -11199, 7868, -10527, -16559],
  [], [], [], [-16077, -2472],
  [1116, -5722], [], [-22393, 12593, -4184, -9009, 10735], [-14671, 19640, -20376, 2859],
  [-4095, -21786, 8951], [-3709, -16839, 17072], [], [],
  [], [], [], [],
  [], [], [], [-13459, 21740],
  []]
private def w5 : List Nat := [45000, 88843, 82514, 85472, 72045, 75052, 86493, 92609, 76634, 0, 44808, 69011, 57028, 86513, 81239, 65779, 118258, 71193, 0, 0, 44947, 51974, 87778, 88084, 83145, 99612, 76720, 0, 0, 0, 44899, 83788, 76713, 85070, 76303, 117841, 0, 0, 0, 0, 44981, 74620, 74520, 68783, 96450, 0, 0, 0, 0, 0, 44994, 69467, 91391, 71082, 0, 0, 0, 0, 0, 0, 44939, 90561, 119820, 0, 0, 0, 0, 0, 0, 0, 45000, 50748, 0, 0, 0, 0, 0, 0, 0, 0, 44994]
private def index5 : shiftIndexOk points E5 I5 8 = true := by decide
private def lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 5 = true := by decide
private def fast5 : SevenPointCertificate.groupRows E5
    (SevenPointCertificate.resZ E5 A5 B5 w5) = true := by decide +kernel
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true :=
  SevenPointCertificate.shiftRow_of_fast E5 A5 B5 w5 _ lengths5
    (SevenPointCertificate.fast_of_group _ _ fast5)

/-! Shift 9. -/
private def E6 : List Nat := [1, 2, 3, 4, 5, 6, 7, 11, 16, 20]
private def I6 : List (Nat × Nat) := [(0, 4), (1, 5), (2, 6), (3, 7), (4, 11), (5, 8), (6, 9), (9, 12), (13, 14), (14, 3)]
private def A6 : List (List Int) := [
  [369, 25, 171, 423], [-279, -544], [348, 175], [187, 280, 69],
  [3477, -2415, -4691], [-12, 585, 314], [533, -563, 228], [73, -5, -21],
  [421, 567], [-548, 604], [], [327, 121],
  [571, 641, 183], [30, -23, 25], [-52, 23, 22], [-92, 103, -35],
  [1495, -5691, -2536], [-361, 30], [1113, -371], [-66, -272, 116],
  [], [], [120, -35, 90], [3130, -672, 1572, 2907],
  [400, -424, 161], [2091, -7950, -3535], [-744, -726], [216, 237],
  [], [-769, -941], [], [],
  [], [-112, -217], [1335, -4939, -2206], [-919, -927],
  [3797, -2634, -5121], [-35, -5], [0, 93], [],
  [], [], [], [],
  [-15, -40], [-100, 204], [202, -44, -506], [],
  [409, -451], [-133, -11, -26], [], [],
  [], [], [], [63, -17, -323],
  [-451, 6], [417, 488], [-142, -254, 139], [-46, 64, -26],
  [], [], [], [],
  [], [], [-344, -238], [1585, -485],
  [-193, -237], [2198, -645, 1132, 1827], [], [],
  [], [], [], [],
  [], [-160, -354, 205], [2337, -513, 1178, 2172], [2646, -1852, -3582],
  [], [], [], [],
  [], [], [], [],
  [-18, 102, 54], [-159, 321], [], [],
  [], [], [], [],
  [], [], [], [-75, 141]]
private def B6 : List (List Int) := [
  [], [], [], [-9649, 11556, 11129, -21504],
  [], [], [], [],
  [-6200, 21685, 10751, -12423], [-12828, 1267, -22586, -13151], [-4839, 15835, -8263, -12232, -17425], [],
  [], [], [], [],
  [], [], [24494, 3571, -11729], [27096, -2935, 17164],
  [-9529, 11365, 10969, -21019], [-1820, 14634, -5301, -13736, -19943], [], [],
  [], [], [], [],
  [286, 22581, 7436], [-2370, 1201, 4936, 27872], [], [-9527, 11374, 10960, -21136],
  [-7051, 17150, -10555, -11546, -16128], [], [], [],
  [], [], [18108, 23854], [-3246, 21158, -11941, 9386, 4568, -1089],
  [-3529, 23272, -13038, 10138, 4921, -1405], [-2521, 1285, 4754, 26653], [21577, -2337, 13675], [-12427, 1260, -21821, -12734],
  [], [], [], [],
  [], [-5957, 20299, 9961, -11269], [-2458, 24222, 5296, -12610], [-3256, 21169, -11628, 9474, 4677, -866],
  [-2864, 1466, 4937, 27522], [23287, -2541, 14741], [-4349, 16035, -8068, -12929, -18604], [],
  [], [], [], [26260, 3592, -12501],
  [-11746, 1258, -21505, -12185], [-2884, 25815, 5496, -13388], [-3466, 22661, -12446, 10103, 4953, -1016], [-2491, 1287, 5077, 28530],
  [-9372, 11173, 10775, -20693], [-3291, 14802, -6423, -12471, -18012], [], [],
  [], [396, 29841, 9805], [-6429, 22262, 10996, -12653], [-27735, 4252, -6146],
  [19435, 25766], [327, 24676, 8110], [-12342, 1344, -22131, -12723], [-2590, 24855, 5394, -12928],
  [-3384, 22322, -12889, 9669, 4641, -1449], [], [], [],
  [], [], [], [],
  [26112, 3935, -12477], [-6439, 22315, 11066, -12647], [-25833, 3984, -5598], [-2644, 24235, 5195, -12580],
  [], [], [], [],
  [], [], [], [],
  [], [-26928, 4166, -5742], [-3622, 23816, -13540, 10449, 5050, -1372], []]
private def w6 : List Nat := [44980, 80196, 80888, 79347, 75352, 80986, 82441, 79102, 81045, 77503, 0, 44993, 78362, 80650, 82949, 84681, 73737, 78738, 82416, 68121, 0, 0, 44998, 76505, 87078, 76385, 79541, 67914, 91736, 79511, 0, 0, 0, 44996, 78730, 81612, 75240, 86260, 75153, 84453, 0, 0, 0, 0, 44999, 77276, 82135, 79710, 77330, 86310, 0, 0, 0, 0, 0, 44994, 82431, 78943, 78901, 77061, 0, 0, 0, 0, 0, 0, 44991, 80213, 84266, 70166, 0, 0, 0, 0, 0, 0, 0, 44989, 80428, 80063, 0, 0, 0, 0, 0, 0, 0, 0, 44997, 74981, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44998]
private def index6 : shiftIndexOk points E6 I6 9 = true := by decide
private def lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 6 = true := by decide
private def fast6 : SevenPointCertificate.groupRows E6
    (SevenPointCertificate.resZ E6 A6 B6 w6) = true := by decide +kernel
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true :=
  SevenPointCertificate.shiftRow_of_fast E6 A6 B6 w6 _ lengths6
    (SevenPointCertificate.fast_of_group _ _ fast6)

/-! Shift 10. -/
private def E7 : List Nat := [1, 3, 4, 5, 6, 10, 16, 20]
private def I7 : List (Nat × Nat) := [(0, 9), (2, 10), (3, 11), (4, 12), (5, 13), (8, 14), (13, 0), (14, 4)]
private def A7 : List (List Int) := [
  [9, -253], [], [-25, 251], [],
  [321, 242], [131, 24393, -15002], [], [-3362, -902],
  [], [5159, 4849, -1765], [-75, -685], [],
  [-9207, 13708], [], [], [],
  [], [], [], [-7879, 11716],
  [-710, 29], [], [19989, 10523, -17392], [],
  [], [], [], [],
  [72, 14083, -8664], [14297, 7569, -12469], [-2563, -694], [-4, 39],
  [], [], [], [],
  [], [], [], [4859, 4680, -1715],
  [], [], [], [],
  [], [], [7995, 7636, -2809], [-409, 57],
  [], [], [], [],
  [], [], [159, 99], [69, 12588, -7747],
  [], [], [], [],
  [], [], [], [1662, 798, -1382]]
private def B7 : List (List Int) := [
  [], [], [23002, 18673], [],
  [], [], [459, -23163, 6430, 12292], [3135, -8956, 22185],
  [20971, 17001], [], [], [],
  [], [], [-26454, -6622], [-26446, 12958],
  [], [5244, 14897], [], [],
  [], [], [], [-16706, -14572, 17901, -13669],
  [-19027, -16301, 19939, -15338], [11341, -29889], [2564, -7349, 18218], [],
  [], [], [], [534, -24324, 6808, 12867],
  [1828, 1876], [-22836, 11213], [13146, -34664], [3808, 10855],
  [], [], [], [12567, -17765, -3339],
  [], [-25499, -6374], [15599, -22063, -4164], [1444, 1476],
  [-16957, -14491, 17707, -13637], [], [], [],
  [], [], [], [13357, -18908, -3575],
  [600, -25415, 7056, 13472], [2484, -7077, 17507], [], [],
  [], [], [], [],
  [], [511, -22740, 6377, 12135], [-12779, -10571, 12863, -9991], []]
private def w7 : List Nat := [44996, 83559, 76107, 56971, 119648, 78993, 83541, 90282, 0, 42337, 107504, 68901, 74004, 85458, 82816, 76634, 0, 0, 45000, 90408, 51254, 82627, 79359, 70063, 0, 0, 0, 45000, 99712, 98926, 92211, 79806, 0, 0, 0, 0, 45000, 70148, 76121, 93342, 0, 0, 0, 0, 0, 45000, 95355, 84726, 0, 0, 0, 0, 0, 0, 44997, 82058, 0, 0, 0, 0, 0, 0, 0, 44733]
private def index7 : shiftIndexOk points E7 I7 10 = true := by decide
private def lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 4 = true := by decide
private def fast7 : SevenPointCertificate.groupRows E7
    (SevenPointCertificate.resZ E7 A7 B7 w7) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7
    (SevenPointCertificate.fast_of_group _ _ fast7)

/-! Shift 11. -/
private def E8 : List Nat := [2, 3, 4, 5, 14, 15, 16, 20]
private def I8 : List (Nat × Nat) := [(1, 10), (2, 11), (3, 8), (4, 13), (11, 14), (12, 0), (13, 1), (14, 5)]
private def A8 : List (List Int) := [
  [-30, -104], [18321, -1444, -3376], [-74, 265], [-201, 143],
  [-49, 249], [], [148, -271], [],
  [], [42, 75], [], [],
  [], [774, -1261], [3003, 2775, 14538], [26, -36],
  [], [], [], [814, 785],
  [], [4573, 4232, 22074], [364, 384], [],
  [], [], [], [130, -156],
  [2067, 1912, 9936], [], [], [18546, -1443, -3441],
  [], [], [], [],
  [33, 52], [-82, -279], [12645, -958, -2381], [283, 260],
  [], [], [], [],
  [], [], [], [390, -358],
  [], [], [], [],
  [], [], [-93, 28], [-4, 34],
  [], [], [], [],
  [], [], [], [-41, -4]]
private def B8 : List (List Int) := [
  [], [], [], [],
  [], [-27792, -10484, -6212], [-10650, 13274, 12666, 19643], [27667, -17323, -3450],
  [15299, -17221, 22852], [], [], [],
  [], [16160, 13646], [-18856, -7034, -4133], [-10228, 18294],
  [], [11620, -13089, 17364], [], [],
  [], [], [18493, 15617], [24937, 20194, 5299],
  [-7779, 13934], [23425, -14659, -2904], [12851, 13219], [],
  [], [], [], [-24204, -2106, -9329],
  [-24134, -9119, -5414], [-10528, 13082, 12518, 18990], [-30096, -2619, -11599], [17763, 14599, 3704],
  [], [], [], [],
  [], [], [], [-28599, -2484, -10981],
  [13933, 14332], [], [], [],
  [], [], [], [-10242, 12525, 12194, 18847],
  [20072, -12575, -2517], [14202, -15955, 21180], [], [],
  [], [], [], [],
  [-10426, 12998, 12354, 19250], [], [18807, 15348, 3982], []]
private def w8 : List Nat := [44999, 49899, 119996, 107262, 85249, 73955, 78198, 66127, 0, 44999, 89607, 81397, 80035, 97520, 87488, 98035, 0, 0, 45000, 102941, 67641, 93693, 90691, 67113, 0, 0, 0, 44997, 87545, 72767, 81716, 68240, 0, 0, 0, 0, 44999, 100018, 83306, 79950, 0, 0, 0, 0, 0, 45000, 74757, 119985, 0, 0, 0, 0, 0, 0, 44998, 89742, 0, 0, 0, 0, 0, 0, 0, 44999]
private def index8 : shiftIndexOk points E8 I8 11 = true := by decide
private def lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 4 = true := by decide
private def fast8 : SevenPointCertificate.groupRows E8
    (SevenPointCertificate.resZ E8 A8 B8 w8) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8
    (SevenPointCertificate.fast_of_group _ _ fast8)

/-! Shift 12. -/
private def E9 : List Nat := [1, 2, 3, 4, 8, 13, 15, 16, 20]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (2, 8), (3, 9), (7, 12), (10, 14), (12, 1), (13, 2), (14, 6)]
private def A9 : List (List Int) := [
  [-11, 80], [265, -452, 2310, -13088], [-14013, -1753, -4862], [-241, 91],
  [], [], [237, -214], [6486, 4514],
  [-526, -34], [], [-1779, -140, -615], [740, -275],
  [154, 421], [-150, 226], [-169, 217], [4086, 2844],
  [-467, -83], [], [], [],
  [13, 184], [5, -471], [316, -36], [3825, -14495, -11885],
  [1143, 270], [30, 93], [-670, 596], [],
  [], [], [174, -293, 1367, -7745], [25, 5],
  [], [97, 329], [-92, -72], [1580, -3229],
  [], [], [], [],
  [599, -1893, -1677], [317, -302], [-124, 120], [1138, -2328],
  [260, -423, 2071, -11904], [], [], [],
  [], [], [-325, -23], [363, -583, 2816, -16323],
  [-8905, -1069, -3042], [], [], [],
  [], [], [], [],
  [-71, 281], [-455, 60], [156, -203], [],
  [], [], [], [],
  [], [], [166, 34], [2689, -10598, -8591],
  [], [], [], [],
  [], [], [], [],
  [137, 113]]
private def B9 : List (List Int) := [
  [], [], [], [19030, -19877, -6537],
  [], [], [-19825, -1470, 12557], [-10998, -21537],
  [29183, -11142], [-4082, -12544, -20752, 16428], [], [],
  [], [], [], [14682, 5070, 525, -18200, 16628],
  [-28280, -2066, 17839], [-13110, -19614, 12987], [19007, -19883, -6597], [-3759, -10110, -18512, 14945],
  [], [], [], [],
  [22089, 4108, 3963, 14656], [15834, 5761, 521, -19738, 17866], [-13422, -19084], [],
  [16492, -17301, -5749], [-4400, -11882, -21701, 17500], [], [],
  [], [25546, -2554], [24024, 4459, 4326, 15965], [-9736, 21492, 13635],
  [-13652, -20525, 13588], [20378, -7755], [26104, -2821, -17535], [-9300, 20397, 12900],
  [], [], [], [],
  [22972, 4252, 4091, 15212], [14345, 5114, 496, -17837, 16184], [-19679, -1604, 12461], [-10551, -20638],
  [25949, -2583], [19808, -2072, -12969], [], [],
  [], [], [], [],
  [], [], [13870, 4922, 575, -17133, 15589], [-14087, -21185, 14015],
  [], [], [], [],
  [], [], [], [21971, 4090, 4140, 14784],
  [-11109, -15749], [-3619, -11002, -18367, 14551], [], [],
  [], [], [], [],
  [], [14176, 5046, 554, -17536, 15918], [21982, -2298, -14569], [-10518, 23154, 14668],
  []]
private def w9 : List Nat := [44999, 67424, 68837, 79997, 80385, 79387, 92349, 87637, 71195, 0, 44821, 85848, 89771, 96225, 92740, 76296, 63875, 83737, 0, 0, 44997, 73102, 70151, 74837, 83165, 70350, 92741, 0, 0, 0, 41900, 86552, 85998, 87037, 76467, 82222, 0, 0, 0, 0, 44660, 91746, 82322, 82905, 72987, 0, 0, 0, 0, 0, 44994, 64072, 96940, 80618, 0, 0, 0, 0, 0, 0, 44995, 85827, 84959, 0, 0, 0, 0, 0, 0, 0, 44998, 67236, 0, 0, 0, 0, 0, 0, 0, 0, 44998]
private def index9 : shiftIndexOk points E9 I9 12 = true := by decide
private def lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private def fast9 : SevenPointCertificate.groupRows E9
    (SevenPointCertificate.resZ E9 A9 B9 w9) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9
    (SevenPointCertificate.fast_of_group _ _ fast9)

/-! Shift 13. -/
private def E10 : List Nat := [1, 2, 3, 7, 8, 15, 16, 20]
private def I10 : List (Nat × Nat) := [(0, 11), (1, 8), (2, 9), (6, 12), (7, 13), (12, 2), (13, 3), (14, 7)]
private def A10 : List (List Int) := [
  [46, -16], [418, 26], [1835, -752], [],
  [-410, 811], [], [-81, -9089], [],
  [], [-385, 106], [], [-315, 595],
  [-218, 393, 535], [-22, -6426], [165, -71], [810, 523],
  [], [], [], [-413, 742, 1131],
  [257, -213], [270, -118], [], [18141, -11512, -9539],
  [], [], [], [],
  [-498, 970], [528, 349], [25866, -16379, -13577], [-39, -19],
  [], [], [], [],
  [14, 481], [1378, -876, -732], [], [-2, 4],
  [], [], [], [],
  [], [-147, 237, 123], [150, -100], [-470, 891],
  [], [], [], [],
  [], [], [], [620, 1483],
  [], [], [], [],
  [], [], [], []]
private def B10 : List (List Int) := [
  [], [], [], [],
  [], [-20845, -15212], [], [9799, -16640, 23490],
  [-2396, -9950, -4798, -25443], [], [], [],
  [], [-3751, 22465, -16466, 4736], [-24095, -17645], [-18733, -11218],
  [], [-3352, -9361, -4446, -26658], [], [],
  [], [-26952, 370, 5769, 4530], [-3699, 22130, -16317, 4737], [],
  [8244, -14444, 20386], [19920, 11119, -18128], [-621, -410], [],
  [], [], [], [-3799, 22620, -16810, 4929],
  [-22607, -13566], [10762, -18433, 26059], [20208, 11264, -18397], [-2631, -8707, -4185, -23588],
  [], [], [], [-26598, 505, 5682, 4432],
  [], [], [], [-27589, 483, 6090, 4577],
  [-3642, 21941, -16402, 4889], [], [], [],
  [], [], [], [],
  [-27976, 398, 6010, 4703], [-2977, -9256, -4421, -25565], [], [],
  [], [], [], [],
  [], [18226, 10170, -16588], [-479, -326], []]
private def w10 : List Nat := [44999, 81235, 119802, 85390, 85202, 86704, 115867, 73765, 0, 44990, 78535, 77523, 63240, 77318, 75401, 96114, 0, 0, 45000, 119871, 76309, 80977, 80394, 92368, 0, 0, 0, 45000, 87108, 79008, 63915, 78351, 0, 0, 0, 0, 44987, 80457, 77947, 82017, 0, 0, 0, 0, 0, 44994, 81615, 84410, 0, 0, 0, 0, 0, 0, 45000, 119852, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index10 : shiftIndexOk points E10 I10 13 = true := by decide
private def lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 4 = true := by decide
private def fast10 : SevenPointCertificate.groupRows E10
    (SevenPointCertificate.resZ E10 A10 B10 w10) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10
    (SevenPointCertificate.fast_of_group _ _ fast10)

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 4, 6, 7, 11, 15]
private def I11 : List (Nat × Nat) := [(0, 8), (1, 9), (3, 10), (5, 12), (6, 13), (9, 14), (12, 3)]
private def A11 : List (List Int) := [
  [], [116, 136], [], [],
  [3931, -7146], [-249, -2], [], [],
  [], [5869, -26765], [2496, -4533], [],
  [-380, -259], [-483, -90], [], [],
  [-33, -124], [-839, -1118], [], [],
  [], [], [], [],
  [21, 53], [-344, -231], [-970, -182], [],
  [], [], [], [],
  [], [], [-5358, 313], [],
  [], [], [], [],
  [-949, 61], [4474, -20406], [], [],
  [], [], [], [],
  [-235, -318]]
private def B11 : List (List Int) := [
  [], [], [9864, -31766], [],
  [], [], [], [-16060, 20701],
  [], [], [], [],
  [], [-16160, 9551], [], [7132, -22970],
  [], [], [], [],
  [12069, 25856, -8505], [2644, 26232, 19053], [26729, 6854, 19142], [],
  [], [], [], [],
  [], [2309, 22898, 16637], [], [-14836, 19119],
  [], [], [], [],
  [9176, 19553, -6412], [-16361, 9671], [1994, 19838, 14400], [21335, 5411, 15361],
  [], [], [], [],
  [], [10932, 23300, -7648], [], [23580, 6151, 16830],
  []]
private def w11 : List Nat := [45000, 85675, 64681, 67093, 116673, 119995, 120000, 0, 45000, 53533, 62269, 79678, 94607, 102369, 0, 0, 44998, 119901, 120000, 101939, 75673, 0, 0, 0, 44998, 90708, 89706, 83955, 0, 0, 0, 0, 45000, 83978, 118559, 0, 0, 0, 0, 0, 44954, 54322, 0, 0, 0, 0, 0, 0, 44991]
private def index11 : shiftIndexOk points E11 I11 14 = true := by decide
private def lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 3 = true := by decide
private def fast11 : SevenPointCertificate.groupRows E11
    (SevenPointCertificate.resZ E11 A11 B11 w11) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11
    (SevenPointCertificate.fast_of_group _ _ fast11)

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I1 w1 ++ shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (3161436, [85711, 72871, 64797, 89636, 74788, 86032, 99476, 93478, 72379, 81673, 71674, 65959, 98250, 74167, 92664, 83274, 65256, 69758, 81531, 85433, 87126, 83325, 71450, 81086, 82201, 78093, 70404, 96015, 69524, 74161, 95420, 67848, 61612, 74939, 73237, 84534, 81453, 76630, 65545, 78026]),
  (2985866, [44635, 99400, 64549, 63764, 64370, 45673, 49981, 92313, 77212, 33404, 78217, 60170, 133035, 104465, 85884, 60677, 71300, 77134, 33822, 51453, 76692, 81995, 106944, 68713, 76712, 57904, 68357, 70162, 65251, 93061, 88559, 100532, 60904, 73550, 117992, 48795, 63360, 95886, 85669, 93370]),
  (3256418, [70959, 70639, 88832, 75739, 93399, 51460, 53241, 63296, 75613, 77974, 37965, 117735, 82256, 108748, 53639, 69900, 80498, 68392, 100159, 85640, 107051, 95766, 63275, 111249, 46996, 82665, 122070, 85045, 52689, 59363, 99462, 112907, 51226, 57908, 67170, 130672, 89349, 107966, 115738, 71767]),
  (3213521, [61538, 61325, 96199, 70207, 54288, 60305, 52270, 85040, 63285, 109973, 66553, 96036, 70927, 138480, 47050, 72870, 52645, 55603, 90076, 75060, 88485, 92304, 103271, 123342, 73675, 90408, 102987, 86208, 76852, 56071, 82454, 82404, 73025, 43998, 90726, 128738, 92940, 103994, 97292, 44617]),
  (3296541, [105269, 97696, 90942, 75604, 57429, 110980, 79136, 44096, 52341, 108748, 81290, 69248, 75841, 70891, 50326, 79436, 94163, 94388, 89523, 96018, 89742, 101494, 96688, 104026, 80761, 61207, 41054, 111580, 64840, 71369, 67053, 86534, 134885, 75311, 52355, 59751, 47441, 92620, 88410, 146055]),
  (3175528, [70852, 90940, 67145, 82886, 103261, 64754, 137015, 88235, 106233, 45851, 77959, 109711, 34807, 78729, 45166, 85812, 57640, 82317, 122854, 84075, 58283, 93881, 104028, 66010, 60185, 91800, 102765, 81837, 86729, 71255, 83963, 46531, 102405, 60926, 111797, 34908, 77719, 74901, 42789, 86574]),
  (3062160, [45881, 88839, 36816, 99872, 117698, 59790, 30390, 62206, 87837, 83614, 77018, 55489, 76246, 50324, 78442, 98643, 37727, 86486, 94340, 91620, 105770, 86494, 68438, 59439, 97971, 77855, 103921, 68391, 143504, 52320, 72032, 68260, 90542, 87159, 46299, 81485, 58115, 67845, 86118, 80924]),
  (2788315, [63071, 46095, 69658, 83147, 46115, 94947, 82871, 44019, 65397, 86330, 51315, 62158, 75047, 79106, 84727, 103175, 92214, 90717, 103324, 56693, 64757, 20885, 111187, 90794, 45986, 52560, 47316, 42837, 86788, 79400, 94966, 90104, 65496, 73866, 59416, 51802, 60135, 64754, 75146, 29994]),
  (3153806, [59415, 79107, 70383, 71135, 64797, 108927, 64844, 104312, 73520, 65945, 88181, 113031, 74971, 61370, 122109, 72713, 96654, 124313, 117227, 50102, 47199, 84768, 55561, 71274, 116408, 71410, 72605, 84441, 55942, 60976, 27696, 89532, 79442, 69546, 110802, 126765, 52187, 40262, 77607, 76327]),
  (3110960, [69248, 108664, 76958, 93863, 122672, 75495, 73505, 83989, 52896, 124232, 91211, 49486, 53279, 79783, 72180, 55467, 133328, 89519, 43751, 44539, 48840, 55472, 70536, 64853, 86549, 58913, 84031, 104768, 92907, 86398, 79570, 51476, 75337, 50023, 74810, 81490, 134231, 87694, 58700, 70297]),
  (3080013, [113780, 88114, 100476, 65330, 74161, 25722, 82179, 76239, 85499, 100717, 71481, 54336, 59006, 38528, 86255, 57938, 58751, 54473, 85160, 68930, 53764, 47342, 73463, 74035, 123167, 103684, 105171, 48905, 34162, 102411, 97707, 71962, 89267, 123244, 79080, 86690, 57285, 95770, 83571, 82258]),
  (3015873, [74900, 39255, 76046, 41458, 60202, 105543, 55541, 94563, 55157, 72748, 78054, 82664, 73113, 54871, 62219, 45552, 95990, 52291, 77637, 117487, 59439, 86842, 54800, 75266, 51360, 97763, 66380, 47505, 106203, 61055, 68799, 78460, 55992, 137085, 103987, 76594, 118547, 100402, 51845, 102258]),
  (3219552, [92596, 54289, 100242, 107025, 57534, 64339, 112635, 73006, 88636, 89435, 100968, 113818, 74471, 125066, 108787, 98550, 102593, 48149, 45057, 86112, 64003, 85527, 20165, 54222, 70919, 70671, 67769, 71456, 114686, 106290, 62685, 74545, 85209, 75101, 61224, 61151, 62273, 77142, 118481, 72725]),
  (3176584, [76513, 99624, 81119, 93945, 139841, 105048, 71973, 97645, 73545, 103442, 113325, 67728, 98025, 68281, 45086, 68916, 96779, 66157, 49826, 41365, 72728, 29641, 63487, 86956, 76509, 70729, 84717, 80465, 75397, 83058, 65898, 71190, 91184, 47041, 76700, 68532, 141184, 65209, 82515, 85261]),
  (3238952, [42411, 87623, 47296, 104097, 99660, 81654, 61119, 81634, 103274, 69760, 105224, 64564, 51271, 55595, 65325, 94661, 32929, 115531, 54566, 107544, 120886, 79711, 75677, 91371, 101714, 60751, 98076, 78587, 126226, 95762, 71777, 107215, 80993, 105948, 51132, 93276, 54838, 81021, 74685, 63568])
]
private def row1 : MatrixRow := [
  (3055588, [77458, 61501, 82554, 109773, 73602, 84476, 91793, 79671, 67757, 69149, 79199, 69224, 97047, 54069, 86476, 72151, 69497, 71743, 79077, 79563, 90302, 82240, 73877, 76213, 74896, 75342, 72955, 70727, 70414, 66839, 81988, 69686, 74669, 61009, 74482, 80065, 81937, 81149, 69314, 71704]),
  (2957643, [67235, 99755, 67404, 89852, 74471, 50716, 40591, 97604, 47667, 36658, 66994, 60220, 99018, 109115, 69222, 80736, 55802, 67958, 43230, 66822, 62137, 64180, 112303, 57941, 89321, 59604, 60188, 70170, 71741, 80864, 87047, 99723, 79373, 70463, 139759, 45073, 49614, 107601, 81811, 77660]),
  (3298714, [60517, 55957, 93268, 89769, 83461, 66661, 55473, 69621, 105297, 85659, 56118, 96257, 74786, 116070, 53287, 61578, 72642, 68992, 84825, 69628, 85710, 103328, 70619, 122431, 45392, 89960, 120159, 74751, 54168, 67773, 88318, 126185, 85686, 60828, 59625, 130020, 102810, 113817, 102683, 74585]),
  (3040526, [100237, 70184, 64676, 35356, 99709, 103004, 89743, 57635, 94852, 67505, 46863, 65779, 45047, 96577, 130261, 101309, 63227, 72935, 33503, 96975, 100838, 89199, 111919, 60536, 81201, 79724, 68822, 78439, 47674, 54180, 75079, 56460, 63709, 63599, 82706, 87626, 104588, 35301, 92603, 70946]),
  (3255248, [101254, 89867, 96952, 69785, 42061, 107330, 62649, 61890, 73793, 120200, 90441, 50474, 100554, 71870, 44642, 103553, 75590, 71369, 84737, 94624, 84616, 89916, 96316, 82601, 70381, 50749, 49952, 137513, 73850, 89417, 77264, 78899, 120747, 69838, 75419, 76896, 56087, 65715, 62173, 133264]),
  (3316043, [81800, 106039, 56082, 100533, 95871, 62461, 131332, 96071, 118860, 76470, 87325, 107476, 76999, 86135, 43658, 79695, 75409, 87777, 115133, 109241, 38219, 90574, 118703, 54895, 48656, 92442, 100090, 77106, 75247, 71730, 94127, 72906, 88391, 83166, 99434, 62916, 78688, 62376, 41378, 70632]),
  (3205743, [65522, 91541, 66229, 79312, 102779, 72876, 32088, 77342, 110449, 97436, 99621, 65039, 84884, 55171, 70465, 125201, 61875, 103924, 69808, 90129, 97988, 97022, 60311, 60978, 117494, 88223, 99871, 48718, 141549, 34750, 69928, 79954, 77325, 89936, 41113, 74738, 66097, 97216, 78889, 61952]),
  (2890057, [66918, 35975, 72317, 33416, 64250, 88514, 86565, 86043, 39356, 70006, 70448, 61635, 76332, 90806, 46333, 35119, 86509, 72021, 69874, 123285, 64364, 68209, 53509, 77261, 59132, 75033, 66168, 63447, 106157, 53505, 50639, 60502, 69428, 136669, 87945, 88701, 103632, 94365, 45130, 90539]),
  (3180135, [89432, 69830, 71299, 60938, 58448, 101950, 49170, 105090, 94955, 63211, 100767, 133352, 82190, 72994, 116565, 53913, 89854, 124489, 111835, 56731, 61922, 56458, 44545, 75982, 110527, 80705, 90007, 101547, 66495, 57199, 49331, 84858, 59542, 53348, 103016, 104140, 61491, 65640, 62477, 83892]),
  (3279019, [73670, 74908, 106360, 111787, 44714, 41552, 102454, 59770, 64904, 91159, 91845, 121493, 74576, 109755, 107820, 87157, 95019, 62311, 60503, 95627, 84002, 78191, 54845, 40603, 65619, 78993, 72592, 92325, 127311, 122333, 81944, 59860, 74565, 81274, 74910, 72979, 72771, 48640, 123486, 94392]),
  (2983193, [76674, 70720, 99004, 49691, 83876, 34759, 115877, 60469, 61944, 94839, 43763, 77584, 73135, 27892, 69599, 87197, 58700, 68115, 81480, 60859, 51863, 63954, 85261, 78107, 123316, 114822, 102410, 59561, 39589, 115357, 65529, 77924, 65432, 96432, 49597, 79209, 38156, 93692, 84523, 102282]),
  (3117876, [93667, 81157, 86909, 59808, 80669, 51034, 91856, 90510, 67394, 70116, 80131, 59472, 71665, 42931, 83944, 97665, 51172, 57628, 92664, 56319, 50383, 43575, 69447, 81116, 121231, 114204, 104341, 67559, 28784, 93208, 89290, 59704, 91582, 123359, 59577, 82396, 71370, 97246, 111822, 90971]),
  (3229557, [83039, 67498, 111060, 127855, 80365, 55625, 71426, 89410, 65356, 85455, 81903, 120394, 45713, 113845, 115330, 85285, 101172, 60220, 53668, 89909, 94809, 93488, 47094, 69333, 55470, 76661, 64708, 64988, 94982, 130278, 71402, 60475, 85628, 106640, 66597, 73146, 47558, 50005, 94225, 77542]),
  (2781689, [76506, 60597, 55065, 62578, 61984, 102081, 77367, 44252, 78855, 78822, 61193, 61623, 54184, 86544, 82015, 79334, 93049, 61897, 114021, 16608, 72071, 56444, 74402, 93380, 46643, 82206, 30731, 74147, 92659, 78644, 98833, 102883, 73219, 80709, 54501, 37997, 55492, 71589, 78785, 17779])
]
private def row2 : MatrixRow := [
  (3167235, [78006, 75050, 98516, 88780, 74260, 83550, 76795, 74909, 77809, 64900, 91537, 61063, 92941, 74498, 98122, 65427, 73288, 85105, 86161, 71537, 92693, 79424, 74655, 60750, 64144, 95896, 85129, 76772, 81253, 73134, 96397, 71071, 86913, 72311, 79243, 81981, 81830, 74875, 73383, 73127]),
  (2878254, [111950, 84360, 56126, 97134, 83683, 49258, 47937, 102845, 65770, 32649, 76553, 64565, 108071, 91802, 74334, 77028, 68260, 42494, 39192, 48344, 80393, 77459, 86340, 65682, 68855, 57489, 59683, 60555, 56997, 74555, 66383, 104563, 59640, 64660, 115443, 43831, 49688, 105108, 73029, 85546]),
  (2817825, [77491, 66949, 59674, 66036, 64216, 95436, 78405, 61626, 79514, 79307, 44834, 73862, 99342, 83102, 59815, 95834, 88975, 86768, 97165, 51432, 57562, 40931, 84894, 102865, 48865, 88225, 54273, 48809, 91496, 109835, 105192, 87968, 52018, 56594, 32049, 67241, 39524, 40219, 59222, 40260]),
  (3164682, [75442, 91068, 62455, 34931, 79904, 110267, 81382, 93455, 94092, 69038, 29722, 74145, 64022, 104520, 139426, 88458, 97535, 63981, 39357, 101056, 116482, 81243, 110984, 79891, 91941, 78176, 81135, 80145, 53496, 80393, 56964, 51733, 97201, 75237, 65217, 81701, 90683, 54354, 78761, 64689]),
  (3240678, [94458, 85278, 105274, 54651, 37539, 103901, 52110, 45122, 96080, 113284, 90556, 77962, 90579, 51058, 48275, 112601, 90659, 73808, 88107, 66793, 87680, 96612, 104363, 65408, 55618, 44332, 70395, 116650, 77152, 105953, 52712, 65788, 114563, 75044, 91527, 87517, 69632, 98446, 65440, 117751]),
  (3384898, [101111, 92421, 35663, 84819, 98947, 64663, 146482, 100237, 101781, 96445, 107583, 117519, 71855, 62335, 54287, 71951, 71495, 84334, 96818, 103367, 64189, 115221, 105730, 86801, 49709, 94842, 89560, 64215, 74979, 71276, 96019, 85390, 117769, 70120, 115607, 68143, 65866, 71003, 53466, 60880]),
  (3052204, [82430, 86847, 86903, 65962, 49965, 35820, 109588, 62646, 73827, 115310, 75120, 45292, 67225, 49161, 87159, 68694, 48298, 79135, 54757, 70157, 58711, 54127, 87217, 88740, 115991, 129346, 93821, 62116, 33136, 93029, 75191, 80909, 67637, 105786, 58959, 82779, 60525, 95657, 99028, 95203]),
  (3052645, [69730, 58968, 58529, 57288, 68965, 118805, 88851, 91205, 42800, 69146, 59925, 67127, 92178, 65971, 65843, 52494, 83013, 47189, 82777, 126691, 60334, 62739, 56172, 88808, 51867, 111393, 62235, 70739, 119030, 54516, 47797, 71089, 57644, 135789, 89236, 94028, 100996, 102765, 54345, 93628]),
  (3201389, [58451, 108125, 73974, 97003, 139999, 93220, 75292, 90742, 60965, 129840, 100761, 69838, 40213, 65190, 74634, 57574, 114569, 80231, 58033, 32511, 79182, 39427, 73155, 92343, 81420, 68598, 66125, 95472, 96610, 84887, 83475, 49518, 69050, 39848, 82700, 82293, 137711, 92308, 74603, 91499]),
  (3152116, [86538, 46777, 98453, 104611, 50555, 65871, 120131, 76831, 62595, 82530, 77433, 101180, 55881, 127283, 83730, 85025, 104427, 74382, 50199, 93776, 65644, 81863, 14068, 44951, 99513, 45995, 79858, 67601, 108793, 90909, 86737, 76991, 109779, 61723, 71269, 52606, 59298, 84869, 113471, 87970]),
  (2958516, [48651, 57492, 74742, 43890, 74677, 88492, 59638, 86676, 51502, 75532, 78016, 65782, 69161, 72035, 67906, 62889, 89225, 76247, 60542, 105678, 37369, 105227, 41785, 76690, 40190, 88508, 63918, 68606, 89835, 68093, 79979, 72100, 54314, 151442, 92125, 83654, 110206, 67360, 52886, 105456]),
  (3027989, [115536, 63334, 97868, 65237, 71270, 33655, 90097, 87075, 87860, 72583, 97866, 63174, 66295, 49722, 71947, 63282, 73185, 48640, 89536, 58586, 41527, 56201, 92496, 78366, 133945, 92527, 107052, 79519, 37012, 82802, 83672, 47893, 59319, 126316, 43620, 87691, 62591, 90117, 86619, 71956]),
  (3029590, [109009, 74727, 80761, 38853, 118119, 97249, 51578, 47555, 104891, 46691, 52411, 75107, 67715, 91925, 98796, 79280, 76386, 61260, 56026, 120681, 83245, 109904, 110478, 51919, 105717, 74493, 62667, 73173, 46451, 79577, 52655, 66793, 84674, 64500, 52556, 63610, 124973, 33877, 87034, 52274])
]
private def row3 : MatrixRow := [
  (3180976, [71700, 82945, 81018, 86961, 76556, 80778, 84438, 77432, 69622, 73241, 81942, 65452, 102043, 88073, 79511, 71092, 76689, 89046, 98233, 67099, 94326, 88843, 76805, 58887, 79091, 80704, 73495, 64709, 74376, 85908, 100677, 64072, 74847, 79966, 76321, 83562, 93363, 74989, 71917, 80247]),
  (3163539, [48952, 78195, 32995, 106346, 81666, 58626, 48329, 73753, 114584, 120043, 77054, 75822, 96013, 47600, 80288, 110634, 67487, 100837, 74898, 101725, 116968, 73427, 77926, 67230, 96340, 57005, 91878, 65474, 125595, 31388, 65270, 69530, 78435, 109332, 60102, 74514, 66349, 96722, 87562, 56645]),
  (2739957, [62929, 65334, 71070, 76145, 49930, 107069, 87604, 44815, 94703, 56262, 55550, 90586, 72218, 55381, 68202, 82193, 74872, 75018, 84263, 45639, 53605, 18800, 84212, 104711, 50937, 62576, 29372, 64328, 79556, 67914, 133991, 85796, 67913, 73493, 53842, 57585, 60257, 60075, 82518, 28693]),
  (3224669, [111317, 103709, 72665, 35723, 89861, 108226, 95071, 59359, 91727, 23667, 50459, 79045, 46114, 80815, 110523, 80279, 101667, 56583, 38429, 111393, 107451, 90930, 115027, 65678, 118330, 85682, 61373, 71746, 73970, 78587, 85477, 71405, 95516, 61078, 73332, 105610, 102226, 57012, 94512, 63095]),
  (3236555, [95556, 98581, 103669, 61251, 41747, 110432, 79356, 45134, 71048, 89441, 75834, 61960, 93317, 62981, 43124, 75758, 98903, 81354, 87390, 64468, 84419, 106028, 100778, 76543, 74180, 38395, 90582, 129352, 96422, 84966, 49461, 76093, 116070, 73191, 66044, 56060, 62004, 92381, 88211, 134071]),
  (3200590, [71074, 60149, 90760, 119664, 55662, 45708, 90161, 73208, 67843, 85960, 100208, 129147, 68191, 117790, 112544, 96152, 107047, 34551, 59226, 105446, 58825, 77078, 32336, 53620, 79505, 62508, 85535, 83644, 106297, 113183, 96269, 63789, 82946, 79430, 63263, 64155, 63725, 55949, 99465, 88577]),
  (3004216, [90591, 68761, 112673, 50458, 92206, 29784, 89906, 61839, 72401, 86796, 66379, 71191, 69103, 41692, 77366, 77520, 42779, 62570, 72263, 50414, 46918, 56856, 73271, 64495, 121723, 121702, 107650, 67385, 38428, 87545, 97938, 60042, 89928, 121214, 54945, 78758, 46905, 88219, 95467, 98135]),
  (3279648, [81732, 32918, 87880, 93486, 64509, 100088, 75560, 106066, 69482, 69507, 92065, 73717, 75500, 72857, 125512, 52730, 77833, 137431, 106263, 81902, 71565, 60538, 72084, 88523, 105110, 67008, 55149, 100209, 65665, 77813, 31757, 100715, 105810, 88813, 129961, 118571, 54991, 48097, 84735, 75496]),
  (3146208, [59161, 92957, 79634, 102171, 122931, 77306, 70231, 91506, 83912, 112242, 89969, 68453, 50578, 66064, 59724, 66630, 121098, 98674, 47840, 58739, 67852, 17336, 81956, 88771, 84526, 71104, 69151, 97145, 71699, 103736, 72577, 64787, 44120, 40818, 84819, 79925, 133071, 84808, 65775, 102412]),
  (3148734, [70927, 66213, 68311, 59385, 66344, 109576, 66818, 99899, 75057, 54156, 118782, 114867, 84735, 79592, 120694, 69597, 80649, 125723, 110543, 55924, 55371, 74634, 54536, 80511, 100180, 71046, 92696, 97863, 59421, 66678, 35055, 82505, 67048, 59121, 96305, 109819, 46970, 50346, 77683, 73154]),
  (2940573, [67456, 65135, 63172, 34235, 74654, 105942, 65618, 88942, 49887, 83853, 72569, 58123, 66611, 75139, 73340, 69245, 70762, 59133, 79394, 115013, 44167, 104096, 36730, 82717, 63902, 91285, 54304, 38373, 100717, 77247, 47441, 93199, 66190, 119619, 75217, 67675, 113528, 94319, 40175, 91449]),
  (3105953, [122538, 114406, 83938, 60255, 36614, 111712, 65040, 57515, 48241, 104734, 52848, 83849, 66447, 51626, 30158, 80951, 73850, 92838, 99180, 81347, 105804, 105569, 80876, 72426, 53651, 66330, 81549, 118203, 78544, 78371, 63563, 78309, 74854, 63819, 67483, 64709, 51263, 78738, 70840, 132965])
]
private def row4 : MatrixRow := [
  (3097054, [76541, 79933, 97278, 90444, 70375, 65722, 74098, 64447, 74354, 57629, 77020, 72390, 88534, 71083, 88717, 68659, 74340, 91137, 75580, 74125, 93323, 86074, 61040, 93994, 85062, 93198, 73153, 84220, 71826, 75535, 83056, 63015, 83895, 74530, 80555, 69279, 84211, 77960, 69132, 61590]),
  (2967179, [84564, 71295, 52790, 97164, 90777, 53115, 35827, 90224, 34433, 27102, 80149, 68032, 106621, 102495, 71574, 88215, 70385, 61921, 41015, 76870, 53129, 78634, 125638, 55263, 77890, 72416, 54572, 87139, 66703, 81514, 69341, 103338, 69746, 69547, 120565, 60215, 52998, 110012, 78061, 75890]),
  (3165038, [53225, 52330, 70925, 81997, 77713, 83799, 60561, 70258, 64950, 92667, 46422, 90499, 82130, 133697, 51790, 64842, 74512, 63477, 103063, 54088, 94381, 118649, 72356, 92417, 61212, 77549, 129177, 58565, 41942, 62128, 99759, 90002, 74935, 53029, 67719, 113622, 107083, 93891, 103015, 80662]),
  (3144562, [64374, 70373, 80912, 102155, 76362, 96290, 43653, 63883, 87228, 83621, 52986, 91300, 50673, 124571, 53606, 51997, 51310, 59305, 94723, 92818, 85746, 85353, 60514, 111770, 58241, 67708, 128568, 62747, 50807, 73974, 99870, 92590, 67649, 52350, 70603, 121833, 72872, 116757, 97534, 74936]),
  (3285667, [67435, 82613, 62055, 83421, 98615, 69036, 149435, 94020, 119012, 68213, 95723, 100423, 46544, 72723, 43338, 91381, 67713, 76717, 98667, 87057, 64034, 99573, 99371, 87572, 65672, 103756, 87349, 75112, 84226, 82878, 59981, 70611, 109109, 63926, 123251, 55872, 82051, 82079, 51376, 63727]),
  (3103457, [31755, 78677, 40444, 81668, 88661, 65405, 50306, 73775, 88433, 55914, 93346, 69487, 77400, 55895, 45109, 106954, 52151, 97166, 84608, 104564, 112319, 85893, 80538, 58013, 130889, 60053, 101744, 77830, 140018, 65152, 82989, 94809, 75107, 80877, 34374, 73903, 79856, 69887, 76385, 81103]),
  (3098010, [111731, 70024, 91893, 46785, 116511, 118139, 55628, 72183, 99278, 55986, 39576, 82894, 57111, 85831, 117058, 77079, 98162, 55581, 48237, 103270, 106549, 104839, 121882, 44861, 77286, 78758, 96643, 63497, 53410, 77500, 75248, 50797, 66645, 79734, 76154, 63361, 84015, 30320, 71610, 71944]),
  (3224926, [109934, 92016, 88866, 70991, 43292, 126036, 61836, 47883, 81838, 94991, 110771, 66731, 97847, 54218, 55794, 103591, 78308, 82907, 84098, 47892, 86139, 95221, 93813, 85011, 45532, 45500, 66456, 127405, 60573, 80873, 57271, 58219, 124147, 80509, 58578, 92874, 68442, 90290, 93231, 115002]),
  (3259494, [92709, 109515, 92733, 82012, 120715, 74906, 77921, 101426, 60407, 128687, 89308, 62844, 62272, 61984, 71742, 49547, 107671, 101961, 56948, 45883, 76140, 34907, 70510, 74882, 80576, 80175, 86935, 92193, 108656, 94700, 93575, 85619, 59944, 36786, 85477, 67590, 134473, 83408, 73023, 88734]),
  (3206823, [68327, 95393, 104942, 98661, 49173, 33112, 119093, 76856, 68337, 91559, 89607, 123017, 67659, 111714, 111123, 88227, 100236, 51456, 54908, 98284, 84337, 70884, 35205, 40214, 56722, 66381, 77154, 90039, 113198, 113050, 57848, 84371, 76943, 81408, 61120, 73961, 59472, 71518, 105270, 86044]),
  (3277303, [84248, 120217, 105274, 96545, 128197, 62787, 66795, 118346, 81865, 126902, 109762, 53213, 58030, 72955, 66056, 53823, 103683, 90874, 49869, 60001, 59869, 45478, 75625, 100395, 69988, 62137, 58741, 86736, 102273, 82492, 96025, 62499, 66814, 58829, 85235, 91353, 124129, 68302, 93077, 77864])
]
private def row5 : MatrixRow := [
  (3173175, [82739, 68203, 96107, 83845, 75478, 75876, 82650, 87241, 90648, 63145, 81997, 63343, 99059, 75573, 85862, 61353, 89520, 80464, 89505, 95444, 86152, 80994, 63122, 71612, 82109, 88316, 80872, 87173, 83015, 73403, 80757, 84546, 76042, 65179, 69165, 61707, 74438, 82148, 86253, 68120]),
  (2841164, [70639, 84905, 61117, 80394, 85516, 41754, 30673, 101250, 54919, 41875, 81324, 49336, 76325, 95729, 82295, 66681, 64882, 77719, 31988, 65782, 73451, 75125, 108639, 71684, 58845, 58244, 70764, 70003, 48185, 76687, 64241, 102687, 69711, 77871, 115036, 36285, 39195, 107305, 87556, 84547]),
  (3135260, [68520, 64788, 80148, 90609, 67535, 61610, 76976, 60399, 81063, 75984, 47175, 65879, 68604, 134537, 60953, 74414, 62727, 76489, 98197, 57791, 82706, 97884, 74736, 90231, 57882, 76015, 129377, 76061, 48145, 45821, 96016, 97360, 59269, 46957, 68469, 141108, 96348, 93303, 95202, 87972]),
  (3142747, [94710, 83674, 101971, 56516, 64141, 94822, 69446, 33830, 94360, 107872, 76774, 57634, 101670, 71124, 41883, 98884, 71488, 91198, 76183, 78407, 83200, 110665, 79403, 82168, 61268, 45460, 57592, 126489, 66849, 111466, 48831, 64683, 105070, 62759, 68094, 79186, 52332, 89305, 63756, 117584]),
  (3131393, [65019, 88105, 45165, 79864, 103655, 57389, 152032, 95080, 110967, 75272, 100141, 92513, 73539, 55824, 41052, 88752, 73338, 55835, 105097, 79932, 67757, 91539, 88543, 95038, 39223, 81005, 101120, 63623, 67630, 69585, 40118, 71139, 98482, 66210, 119954, 51166, 90223, 56756, 72957, 60754]),
  (2904944, [73650, 81892, 59501, 22301, 57174, 104531, 88039, 77994, 68619, 76849, 90968, 87532, 73027, 91828, 66970, 75452, 86382, 99527, 108949, 50813, 56043, 43240, 107725, 79575, 63617, 60938, 57833, 67115, 87486, 97482, 106080, 73067, 43980, 78060, 32897, 69229, 53314, 68113, 103516, 13636]),
  (3078161, [112470, 97519, 75351, 63858, 75568, 119777, 55143, 57247, 86332, 57680, 32952, 80907, 53177, 74646, 117000, 78346, 92393, 45975, 45559, 110450, 80460, 94220, 112990, 67728, 107680, 78430, 85550, 65588, 63158, 70571, 63127, 68112, 93078, 56225, 74512, 82885, 116274, 28000, 81501, 55722]),
  (3236217, [66610, 77364, 74089, 87390, 86900, 100633, 80382, 94150, 58681, 73289, 100246, 94381, 75068, 64250, 114567, 63802, 61692, 129892, 95692, 75702, 88866, 75226, 46969, 106416, 109825, 59982, 68588, 72723, 69043, 98190, 39673, 115314, 74549, 77692, 108896, 130061, 45366, 41440, 59708, 72910]),
  (3188081, [67870, 93593, 76504, 105214, 120192, 76249, 77654, 67766, 72189, 134484, 99229, 75152, 60618, 69923, 75420, 37856, 125003, 100335, 47104, 47993, 76398, 41200, 72978, 66265, 86818, 71236, 80851, 95113, 87140, 82679, 94812, 70898, 71995, 44321, 78345, 74768, 139602, 96805, 50079, 75430]),
  (3261255, [85476, 60357, 100960, 114310, 58703, 61647, 99694, 70616, 67465, 82888, 112084, 132995, 68924, 111445, 98945, 121428, 97905, 72614, 40663, 67832, 79608, 98394, 23907, 60444, 62368, 70706, 53906, 47620, 102787, 108684, 89326, 45992, 90764, 103055, 74273, 66055, 66013, 84849, 113921, 91632])
]
private def row6 : MatrixRow := [
  (3059543, [73760, 69150, 96281, 88407, 61808, 62152, 70756, 90048, 82010, 73267, 80441, 64380, 83769, 73100, 85963, 85162, 88418, 74512, 85304, 94363, 87992, 74934, 64191, 73536, 78513, 82409, 68916, 89237, 65346, 62686, 85381, 77186, 77526, 61529, 68433, 75483, 82649, 75696, 60288, 64561]),
  (2946468, [59294, 81827, 34106, 74892, 61271, 53507, 57374, 98066, 59492, 41030, 82107, 70754, 111691, 84900, 79310, 94778, 69405, 83177, 2140, 56127, 72144, 83644, 104873, 64150, 65096, 83726, 69018, 87462, 61327, 96516, 64606, 112637, 67457, 59357, 105788, 60124, 64659, 117783, 76976, 73877]),
  (3149159, [106311, 86311, 75033, 45869, 95059, 114571, 71907, 49823, 90908, 39302, 58380, 86324, 72943, 88987, 101011, 93558, 73896, 63509, 47139, 108463, 95076, 57225, 100136, 69560, 109746, 72616, 82293, 58268, 50759, 76228, 80734, 73717, 107342, 69099, 79474, 70701, 126985, 43208, 85744, 70944]),
  (3215697, [92484, 64466, 98872, 57396, 61598, 109149, 64808, 66000, 91580, 85072, 89748, 59147, 93524, 51179, 48184, 88242, 101542, 86294, 68323, 61305, 94336, 101931, 96093, 92996, 51614, 54657, 66952, 118473, 74297, 100031, 71067, 71619, 129255, 79204, 62009, 80360, 47243, 72432, 69310, 142905]),
  (3206549, [54423, 91584, 55363, 85261, 86843, 79497, 45909, 100040, 102532, 111687, 91800, 55110, 51415, 72683, 91031, 99365, 34672, 80549, 95535, 96357, 108171, 97312, 78669, 75622, 107550, 52055, 93222, 55648, 136381, 62302, 50856, 101180, 78131, 106877, 34452, 57819, 78493, 92752, 81992, 75409]),
  (2983946, [81758, 52664, 58325, 53565, 63484, 102524, 91705, 51499, 70199, 93119, 67679, 52346, 76188, 86206, 88501, 98081, 81514, 94388, 111826, 62226, 48744, 48317, 94102, 99060, 44930, 75362, 53480, 75119, 103461, 84747, 119998, 98909, 57580, 77628, 64374, 50285, 63007, 61336, 107392, 18318]),
  (2971770, [77544, 57142, 67604, 50959, 75292, 107440, 79668, 72460, 49901, 72244, 67036, 72864, 88886, 80150, 53200, 53472, 83847, 60474, 62425, 105936, 66833, 75461, 38363, 87578, 59747, 102452, 56401, 71768, 99342, 46572, 58830, 66548, 49255, 135382, 107252, 83109, 101265, 94106, 32990, 99972]),
  (3161703, [81937, 59569, 80935, 74313, 82872, 98042, 72210, 90381, 81430, 55000, 90334, 109339, 79035, 59586, 107443, 51711, 76787, 146745, 114050, 54743, 56179, 67439, 44216, 87357, 119776, 73443, 69403, 76105, 71597, 69925, 28973, 96823, 78491, 63076, 118770, 122199, 50706, 49558, 78216, 72989]),
  (3004517, [94289, 74516, 75062, 86552, 70574, 41178, 100655, 45610, 78863, 93371, 85168, 62919, 76957, 37799, 84583, 40773, 50615, 31055, 80072, 72634, 44990, 67039, 68390, 88329, 142826, 90869, 91475, 71527, 32968, 106717, 94722, 68941, 79985, 110074, 51227, 78609, 61522, 97145, 85248, 88669])
]
private def row7 : MatrixRow := [
  (3187047, [82342, 65937, 87161, 76065, 83064, 72596, 78944, 88420, 72239, 76732, 70631, 77312, 102159, 83957, 75010, 80059, 87103, 85268, 84255, 88315, 100785, 82728, 60036, 83094, 87325, 69826, 77459, 94319, 69033, 83441, 97680, 68373, 71303, 81725, 83657, 63111, 84035, 77089, 70614, 63845]),
  (2917274, [91144, 62813, 55480, 84908, 65426, 103517, 81367, 37624, 68864, 72402, 62748, 74530, 64577, 80649, 70921, 83188, 91796, 89644, 101852, 45637, 56014, 55970, 94172, 120057, 64979, 91731, 27750, 51339, 95701, 97554, 123505, 96490, 63198, 78230, 47869, 56515, 43831, 53147, 73628, 36507]),
  (3055236, [117184, 84454, 81078, 34411, 108798, 94808, 80645, 51417, 100081, 63252, 52005, 82824, 65172, 103818, 96651, 60082, 72183, 73902, 38991, 119753, 103209, 96003, 131705, 52975, 87688, 74615, 54063, 66139, 57631, 77402, 56020, 52974, 50701, 71313, 59812, 87436, 91142, 26800, 99070, 77029]),
  (3123265, [48381, 80352, 59736, 72079, 105513, 48261, 128081, 94179, 111077, 72995, 98405, 84801, 70310, 53386, 70895, 97404, 56156, 73283, 104495, 111114, 41473, 96727, 98320, 83529, 27504, 78705, 87014, 96039, 61296, 68061, 76808, 62596, 115695, 64138, 102180, 63853, 75305, 69759, 55585, 57775]),
  (3164412, [58205, 80099, 40410, 96225, 95044, 71664, 39445, 96739, 106345, 71133, 103746, 53495, 51120, 63416, 74260, 136730, 44329, 93660, 89083, 71586, 97584, 87658, 65355, 80141, 115555, 60864, 100779, 74131, 125291, 42935, 79179, 62480, 74080, 113790, 40542, 71251, 83863, 79029, 90896, 82275]),
  (3070716, [87769, 63937, 112694, 48610, 90570, 37754, 83076, 65050, 70163, 94972, 68450, 92807, 75403, 49113, 81660, 56307, 45606, 57317, 89662, 44139, 64790, 39723, 87534, 68689, 122927, 132421, 105198, 80133, 41066, 90453, 80098, 88129, 89756, 129427, 59204, 63318, 58390, 79671, 82723, 92007]),
  (2864232, [80159, 90654, 69655, 51889, 45804, 94938, 66259, 88396, 33628, 54602, 54525, 78119, 61217, 39053, 56011, 64023, 82961, 58739, 83190, 105112, 58540, 81212, 31124, 71608, 37819, 108359, 47617, 71089, 92747, 53369, 73638, 73565, 53230, 120595, 95615, 94464, 110139, 81484, 47821, 101263]),
  (2999836, [67891, 45713, 80161, 50671, 57661, 93147, 77474, 95304, 53891, 56581, 72930, 57288, 80527, 66624, 62633, 40070, 98234, 59592, 95140, 119527, 50855, 74627, 66005, 67350, 58167, 121286, 56757, 59898, 116928, 77069, 43180, 65913, 55348, 107965, 83205, 93166, 121494, 111290, 52130, 86144])
]
private def row8 : MatrixRow := [
  (3072611, [78449, 78448, 104256, 78510, 61600, 66218, 66019, 82355, 88619, 61985, 91559, 69789, 76273, 65781, 78520, 75483, 84432, 83204, 89185, 84693, 98052, 77452, 66310, 74945, 74416, 87129, 73106, 81047, 71068, 66816, 87647, 75369, 63704, 65737, 77076, 65962, 84765, 80394, 67921, 68317]),
  (3014756, [76190, 106241, 57351, 90914, 86892, 72702, 44798, 111729, 52435, 35523, 81161, 61388, 88516, 88230, 95211, 93065, 79170, 64357, 38558, 67011, 73127, 66913, 102538, 68114, 57216, 59271, 72589, 79587, 53404, 97292, 63638, 120574, 68993, 74739, 99801, 51834, 32049, 127618, 78683, 75334]),
  (3299862, [66407, 45096, 97307, 74774, 86898, 71182, 68716, 77741, 70108, 89839, 33507, 108480, 94139, 113782, 59431, 74116, 64147, 71756, 86221, 65273, 83707, 103716, 76567, 104345, 59592, 93457, 122596, 83745, 64603, 55507, 105915, 126843, 77078, 42899, 65527, 123011, 102341, 111962, 103147, 74384]),
  (2907458, [93355, 89250, 33063, 101229, 86495, 40524, 48819, 83728, 57543, 26643, 82606, 57617, 112136, 100135, 71616, 71754, 75308, 77720, 32928, 53434, 75176, 73859, 92898, 57657, 47648, 76857, 75980, 96157, 56030, 82759, 43471, 95522, 69767, 91461, 108545, 51703, 63727, 106901, 87274, 58163]),
  (3215059, [73885, 109003, 81688, 76792, 90672, 65851, 125273, 113507, 97739, 83450, 96909, 90938, 59103, 65586, 42820, 81297, 49608, 49140, 96861, 93076, 57125, 105080, 110160, 104015, 56483, 87023, 79734, 69885, 91431, 64151, 72495, 57394, 109715, 62331, 121329, 72842, 68090, 59481, 73655, 49442]),
  (3176473, [40008, 81129, 28871, 106535, 90654, 69689, 37398, 87829, 115149, 88002, 79630, 55331, 66639, 52268, 83851, 90420, 35238, 86117, 94086, 94814, 119676, 79594, 81817, 66590, 94583, 54511, 102471, 78558, 143924, 62744, 72269, 79941, 79998, 101634, 53837, 89490, 78976, 70429, 97185, 84588]),
  (3229202, [82248, 113599, 103110, 88567, 150129, 85739, 63629, 92863, 53187, 133531, 103046, 61109, 82114, 72098, 72478, 67920, 101099, 95235, 61538, 32772, 62826, 56302, 78942, 55196, 70423, 67289, 82778, 65673, 92037, 80390, 93680, 55150, 61226, 53968, 87686, 82994, 130908, 75264, 71771, 88688])
]
private def row9 : MatrixRow := [
  (3103947, [81832, 70974, 103510, 91398, 75057, 68140, 75880, 74092, 84033, 82502, 95357, 68683, 70835, 74795, 88032, 80315, 69433, 65193, 85378, 77184, 80419, 94593, 77323, 85721, 77581, 76863, 56918, 83583, 75790, 60526, 81731, 91014, 60548, 77576, 74394, 71314, 83993, 78626, 61027, 71784]),
  (3146113, [76179, 80519, 67608, 111578, 77490, 60039, 59659, 64077, 65958, 87009, 20407, 80987, 67214, 114024, 41578, 60636, 70142, 102647, 109944, 79519, 93933, 98129, 53199, 102158, 47077, 77924, 104574, 66285, 34110, 46153, 87299, 117002, 86078, 69676, 67677, 109444, 106201, 91476, 115807, 74697]),
  (3365158, [60237, 59554, 95499, 94825, 93649, 72521, 60255, 78324, 73357, 83282, 52089, 105145, 94050, 111403, 51945, 55552, 85660, 65849, 91320, 81648, 118698, 82364, 79603, 116105, 57829, 91187, 119867, 71347, 49480, 66874, 104733, 114024, 91718, 65628, 78621, 139568, 88661, 106578, 100989, 55120]),
  (3180431, [102560, 76432, 103665, 62395, 21427, 112752, 56882, 42747, 114489, 92635, 84764, 57107, 90161, 68148, 45156, 84785, 71050, 82377, 90205, 53855, 88518, 95376, 86325, 72815, 61697, 40641, 78815, 90740, 84769, 110413, 68346, 56900, 124933, 79474, 90969, 87911, 70761, 92710, 70669, 114057]),
  (3227607, [60980, 81305, 45459, 83849, 93830, 70527, 140479, 95237, 102712, 60981, 96045, 77308, 44109, 73567, 65393, 106403, 63616, 80791, 113528, 95059, 63773, 100605, 89540, 99659, 43188, 81814, 105789, 92967, 57983, 108442, 86677, 48484, 88972, 56202, 121517, 48089, 88903, 63617, 64620, 65588]),
  (3300065, [74589, 84457, 59295, 68421, 52965, 107242, 72644, 86629, 66761, 96122, 99110, 117879, 87682, 64671, 130663, 60965, 73387, 142204, 96546, 73820, 42495, 91185, 63604, 79328, 124774, 101255, 70396, 84454, 56702, 54896, 69725, 100401, 87304, 50175, 124669, 112911, 58592, 59186, 78176, 73785])
]
private def row10 : MatrixRow := [
  (3082967, [79443, 72905, 78320, 78198, 77575, 75241, 89781, 79662, 79946, 70449, 83909, 83547, 91117, 70077, 66026, 84624, 87239, 78020, 78042, 94531, 86276, 80536, 54478, 91306, 101694, 65207, 76398, 70396, 67015, 75480, 79545, 77715, 51226, 63057, 78369, 67372, 77346, 73766, 68284, 78849]),
  (2917135, [86523, 95056, 44608, 73435, 81671, 55192, 53270, 68251, 69382, 24390, 94613, 71661, 91396, 110737, 95939, 71175, 74853, 68662, 39826, 32101, 73662, 96491, 90055, 59129, 63133, 74161, 79235, 73948, 63887, 81729, 55154, 129821, 62553, 70218, 95081, 31575, 53368, 116725, 57065, 87404]),
  (2728695, [81725, 72992, 63189, 85292, 55627, 91604, 78333, 59091, 66162, 69330, 46069, 87102, 75726, 72076, 61252, 76827, 77444, 93807, 77440, 57073, 48907, 40806, 97350, 108164, 40638, 63505, 45665, 73176, 93358, 93608, 105062, 67794, 55046, 78184, 27112, 71718, 49033, 59439, 61969, 0]),
  (3142635, [103896, 97867, 77396, 46275, 78247, 113772, 80717, 48132, 110236, 40239, 51156, 72586, 65409, 104841, 106282, 95282, 88577, 61282, 15508, 104359, 92134, 88106, 101910, 59908, 105146, 103717, 70473, 76787, 68860, 45397, 83976, 56288, 96638, 62562, 76492, 105268, 101694, 50233, 75563, 59424]),
  (2923446, [78420, 63188, 81496, 68143, 94551, 33843, 82514, 59470, 68418, 71870, 70974, 57873, 95221, 41676, 71268, 57704, 52545, 39038, 82856, 41441, 66392, 53272, 69535, 73487, 119527, 128954, 102607, 65635, 52414, 105978, 81320, 54852, 96395, 97381, 50467, 95182, 45908, 58252, 85810, 107569])
]
private def row11 : MatrixRow := [
  (3067996, [87280, 89312, 90416, 67962, 76122, 55098, 86310, 84967, 76531, 73658, 83659, 61683, 94124, 81920, 78303, 72286, 77946, 87492, 83898, 90210, 90621, 78769, 70725, 81260, 75999, 75010, 53897, 68458, 75008, 60382, 74500, 80773, 71331, 67365, 62375, 84228, 80322, 63908, 71109, 82779]),
  (3230030, [47525, 84655, 53375, 96826, 92161, 60132, 29299, 87429, 107666, 95427, 77925, 76514, 75312, 65038, 78146, 119254, 63386, 106207, 66627, 89186, 101797, 97841, 84185, 83422, 110203, 89006, 98933, 66325, 139980, 43594, 92972, 52329, 73820, 95522, 50341, 79566, 48203, 101514, 68296, 80091]),
  (2811585, [56097, 67222, 80304, 56872, 53210, 82211, 62693, 38855, 59852, 107682, 66472, 78590, 95535, 94972, 66582, 64879, 37096, 69450, 95688, 62598, 56397, 35338, 98994, 89490, 69083, 73347, 46028, 72498, 109355, 89316, 108916, 75268, 69501, 71370, 79160, 56491, 69088, 57760, 84849, 2476]),
  (3246568, [69264, 73695, 98254, 101153, 74150, 81943, 101830, 107325, 87056, 102673, 61914, 117487, 79417, 113744, 124646, 75595, 77684, 51144, 60620, 105724, 93071, 63718, 30872, 28771, 57991, 80727, 66727, 79400, 93072, 107473, 90561, 70106, 91919, 83452, 60706, 43497, 53852, 72768, 115163, 97404])
]
private def row12 : MatrixRow := [
  (3074879, [60976, 80047, 90188, 94887, 66152, 75675, 82644, 72575, 84133, 69814, 89752, 72895, 86549, 60848, 82000, 73956, 79523, 74941, 93435, 83058, 97698, 80315, 77357, 61621, 77151, 86478, 55141, 75105, 64679, 67708, 84755, 75910, 65113, 70100, 71425, 71141, 90733, 72844, 78201, 77356]),
  (2986177, [85515, 64224, 27090, 73072, 88655, 51157, 53899, 93959, 56289, 27912, 88985, 65814, 103191, 88200, 86378, 73759, 98710, 58056, 52378, 62700, 77838, 82310, 128460, 51540, 69269, 52815, 56635, 63792, 64969, 90377, 77391, 106309, 69969, 66405, 110472, 62653, 56188, 118993, 88890, 90959]),
  (3218256, [58265, 82161, 61264, 84877, 108557, 55691, 155351, 89614, 106898, 76413, 83176, 87122, 59246, 80467, 49863, 98801, 70915, 65792, 119178, 100308, 47686, 92581, 108461, 77830, 45652, 72102, 104411, 77945, 79695, 69624, 65302, 83279, 107160, 53118, 117874, 58762, 78528, 72690, 46437, 65160])
]
private def row13 : MatrixRow := [
  (3189591, [73909, 85199, 93017, 83718, 78066, 87043, 100071, 81526, 76577, 80250, 75741, 71651, 94745, 81675, 89757, 73417, 71504, 82312, 87629, 64513, 101205, 90163, 79343, 83558, 81262, 80205, 67451, 64583, 73085, 61677, 90103, 76644, 60793, 81123, 74862, 63558, 76289, 81216, 79083, 91068]),
  (3269042, [103409, 77321, 109411, 64549, 45388, 122289, 67054, 70867, 65373, 99678, 72331, 77744, 84640, 59296, 38140, 113720, 109343, 88348, 84275, 92451, 78189, 76106, 111843, 92447, 75512, 42523, 85766, 128359, 72611, 77684, 64639, 76876, 104317, 73828, 62458, 65553, 40900, 89727, 75464, 128613])
]
private def row14 : MatrixRow := [
  (3054406, [71260, 86551, 80906, 83282, 59161, 72474, 88703, 84728, 77173, 70728, 62422, 79433, 92207, 76879, 85582, 77160, 85534, 75830, 77473, 71757, 99859, 67183, 76709, 86391, 83916, 55191, 83717, 67870, 72132, 65105, 75508, 65116, 67299, 86621, 79533, 83540, 85275, 62616, 59305, 72277])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private def certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private def cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private def packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 77774 (40 * (77774 * 77774))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 77774 (40 * (77774 * 77774)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private def packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 77774 (40 * (77774 * 77774))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 77774 (40 * (77774 * 77774)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private def packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 77774 (40 * (77774 * 77774))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 77774 (40 * (77774 * 77774)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x011edfe : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x011edfe : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x011edfe : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x011edfe : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x011edfe : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x011edfe : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 77774 40 certificate certificateShape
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

end Mask11EDFE

namespace Mask11EEFE

private def points : List Nat := [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 2. -/
private def E1 : List Nat := [1, 2, 4, 5, 7, 9, 11, 13, 14]
private def I1 : List (Nat × Nat) := [(0, 2), (1, 3), (3, 0), (4, 6), (6, 7), (7, 5), (9, 10), (10, 8), (11, 9)]
private def A1 : List (List Int) := [
  [], [56, 16], [], [-991, -1688, -11993],
  [-212, -399], [], [11951, 8934, 11627], [-1734, 206, 288],
  [20281, -23352, -6010, -495], [], [], [],
  [], [-155, -56], [-1191, -1850, -13560], [9735, -14671, -3378],
  [18422, -20920, -5279, -824], [-2877, 984], [], [],
  [549, -94], [-790, -302], [-661, -928, -6994], [-430, -808],
  [17282, -19634, -4972, -677], [14093, 10575, 13581], [10360, -15678, -3542], [],
  [], [], [196, -311, -64, -41], [2482, 1848, 2410],
  [-1904, -868, -559], [-2240, 1537], [4380, 64, -8347], [],
  [], [], [], [],
  [-1242, -742, -508], [-2042, 711], [2172, 8, -4181], [245, -541],
  [-2379, 1630], [], [], [],
  [], [], [3597, -5544, -1142], [-157, 341],
  [], [3634, 40, -6859], [], [],
  [], [], [], [],
  [-496, 61], [], [], [],
  [], [], [], [],
  [], [], [], [-625, -38],
  [], [], [], [],
  [], [], [], [],
  []]
private def B1 : List (List Int) := [
  [], [], [-272, -20668, -2847, 12516, -9166, 4995], [],
  [], [], [], [],
  [], [15626, -6005, 8736], [], [],
  [], [], [], [],
  [], [], [], [-288, -23569, -3174, 14398, -10340, 5756],
  [], [], [], [],
  [], [], [], [-387, -4291, -20755, 14319],
  [11832, 23800, 1466, -9301], [-8398, -7269, 539, -24750], [], [],
  [25846, -9953, 14405], [], [], [],
  [-9183, -7827, 757, -26617], [10884, -4306, 24415], [11577, 23339, 1299, -8922], [-206, -21325, -2523, 12839, -9415, 5150],
  [], [], [], [],
  [], [12565, 25350, 1369, -9628], [-27015, 3363, -2350], [9198, -3649, 20585],
  [], [-251, -22909, -2889, 13839, -10092, 5463], [], [],
  [], [], [-1416, 104], [89, -24],
  [-5722, 19024, 10919], [-9020, -7934, 567, -26522], [-144, -4015, -21235, 15120], [-24610, 3001, -2060],
  [], [], [-164, -22289, -3021, 13628, -9912, 5445], [-4818, 16208, 9499],
  [], [229, -35], [12028, 23623, 1549, -8893], [-8322, -7290, 763, -24950],
  [-377, -5070, -24092, 16580], [-304, -21860, -2639, 13393, -9450, 5188], [], [],
  [], [-4313, 14471, 8444], [-1997, 100], [-372, -4943, -24903, 17469],
  [-28824, 3623, -2628], [11819, -4327, 26585], [], [16226, -6251, 9055],
  []]
private def w1 : List Nat := [45000, 102172, 84951, 79896, 77257, 75246, 102007, 101034, 70348, 0, 45000, 74349, 80245, 83343, 73229, 103926, 79719, 104569, 0, 0, 44984, 83153, 79486, 93873, 58835, 95252, 101514, 0, 0, 0, 44991, 82171, 71035, 77227, 76346, 72505, 0, 0, 0, 0, 44882, 76941, 84104, 82707, 77040, 0, 0, 0, 0, 0, 42749, 89046, 75941, 73727, 0, 0, 0, 0, 0, 0, 44987, 80974, 79021, 0, 0, 0, 0, 0, 0, 0, 45000, 100762, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index1 : shiftIndexOk points E1 I1 2 = true := by decide
private def lengths1 : SevenPointCertificate.shiftCheck E1 A1 B1 w1 6 = true := by decide
private def fast1 : SevenPointCertificate.groupRows E1
    (SevenPointCertificate.resZ E1 A1 B1 w1) = true := by decide +kernel
private theorem dominant1 : (SevenPointCertificate.pairsList E1.length).all
    (SevenPointCertificate.shiftRow E1 A1 B1 w1) = true :=
  SevenPointCertificate.shiftRow_of_fast E1 A1 B1 w1 _ lengths1
    (SevenPointCertificate.fast_of_group _ _ fast1)

/-! Shift 5. -/
private def E2 : List Nat := [1, 2, 4, 5, 6, 9, 10, 11, 15]
private def I2 : List (Nat × Nat) := [(0, 5), (1, 6), (3, 7), (4, 8), (5, 9), (7, 11), (8, 12), (9, 13), (12, 14)]
private def A2 : List (List Int) := [
  [], [-836, -344], [201, -68], [1118, 935],
  [-474, 21], [-908, -564, -4735], [-1628, 1483], [207, -307, -52],
  [-4996, -1859, 249], [], [], [-3928, -3389],
  [-2538, 273], [1025, -1941], [1885, 1544], [-16846, 15603, -1148],
  [-1170, -980], [1827, -1740], [], [],
  [325, 140], [], [-560, -322, -3121], [352, -640],
  [459, -210], [-1305, 853, 1028], [-1225, 71], [],
  [], [], [-576, 399, 550], [-278, 241],
  [584, -316], [108, -416], [-7740, -2784, 368], [-612, 281],
  [], [], [], [],
  [-1628, 1046, -339], [191, -141, -229], [-8717, -3196, 433], [-600, 569],
  [259, 34], [], [], [],
  [], [], [528, 246], [-601, 20],
  [-255, 995], [], [], [],
  [], [], [], [],
  [-128, 102], [960, 136], [71, -36], [],
  [], [], [], [],
  [], [], [], [-3738, -3243],
  [], [], [], [],
  [], [], [], [],
  [-346, -163, -2049]]
private def B2 : List (List Int) := [
  [], [], [-24224, 11441, -4370], [],
  [], [], [], [],
  [586, -16924, 22026], [-17039, -13570, 6410, 20852], [], [],
  [], [], [], [],
  [], [-3978, -27687], [], [-26305, 12439, -4760],
  [], [], [], [],
  [], [], [8076, -7522, 20889, 17688], [-25771, -5826, -9259, -2958],
  [23139, -10618], [16249, -24736, 4661], [], [],
  [-16941, -13402, 6347, 20654], [], [], [],
  [1952, -22511, 10222, 2315, 15866], [-25713, -5917, -9200, -3040], [-17749, 8653, 20507], [-14479, -11560, 5490, 17683],
  [], [-25409, 11927, -4505], [], [],
  [], [23374, -10708], [-16637, 8134, 19239], [1339, -20844, 8990, 1897, 15424],
  [], [], [], [],
  [], [], [7274, -6913, 19321, 15728], [],
  [667, -17737, 23013], [1850, -21786, 10093, 2095, 15125], [-24722, -5184, -8868, -2611], [14751, -22444, 4333],
  [], [], [], [-28074, 148],
  [7369, -6843, 18954, 16390], [-3948, -27515], [14569, -21848, 4542], [1376, -20591, 9183, 1766, 14903],
  [-18876, 8888, 21546], [-16148, -12343, 5926, 19312], [], [],
  [], [], [], [-24163, 128],
  [7346, -6821, 18899, 16279], [704, -17312, 22542], [1498, -21291, 9376, 2018, 15499], [-28624, -6125, -10269, -3136],
  []]
private def w2 : List Nat := [45000, 72440, 83157, 80264, 76382, 85768, 83688, 80583, 79979, 0, 45000, 75186, 87266, 80256, 84047, 93571, 83432, 80561, 0, 0, 44993, 75118, 78967, 82044, 77753, 81191, 76373, 0, 0, 0, 44959, 85687, 73302, 79335, 81097, 90783, 0, 0, 0, 0, 44805, 79585, 79503, 83194, 83862, 0, 0, 0, 0, 0, 44983, 82976, 74969, 79582, 0, 0, 0, 0, 0, 0, 44998, 78893, 80611, 0, 0, 0, 0, 0, 0, 0, 45000, 70168, 0, 0, 0, 0, 0, 0, 0, 0, 44781]
private def index2 : shiftIndexOk points E2 I2 5 = true := by decide
private def lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 5 = true := by decide
private def fast2 : SevenPointCertificate.groupRows E2
    (SevenPointCertificate.resZ E2 A2 B2 w2) = true := by decide +kernel
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true :=
  SevenPointCertificate.shiftRow_of_fast E2 A2 B2 w2 _ lengths2
    (SevenPointCertificate.fast_of_group _ _ fast2)

/-! Shift 6. -/
private def E3 : List Nat := [1, 3, 4, 5, 7, 9, 10, 14, 20]
private def I3 : List (Nat × Nat) := [(0, 6), (2, 7), (3, 4), (4, 9), (6, 10), (7, 8), (8, 13), (11, 12), (14, 0)]
private def A3 : List (List Int) := [
  [64, 88, -98], [-1712, -314], [-2382, 244], [897, -1832],
  [-3977, -4183, -4362], [8515, 17522, -497], [123, -2151], [9499, 493],
  [], [], [], [413, 831, -533],
  [-2277, -2283, -2465], [4602, 9470, -265], [], [-161, 392, 1070],
  [-678, 420], [10, 97], [], [],
  [], [286, 653], [768, -1492], [-1561, -1564, -1683],
  [2698, -4914, 284], [-165, 463, 1021], [-1136, -247], [],
  [], [], [849, -73], [-697, 469],
  [3320, -6122, 390], [-830, 2341], [-370, 600], [-176, 52],
  [], [], [], [],
  [482, -1374, 369], [-15, 375], [], [],
  [-2489, -1538, 227], [], [], [],
  [], [], [115, -12, -251], [-108, 181],
  [], [-1966, -277], [], [],
  [], [], [], [],
  [], [-1747, -396], [9488, 19543, -528], [],
  [], [], [], [],
  [], [], [-20, 227], [-2, -14],
  [], [], [], [],
  [], [], [], [],
  [-110, 325]]
private def B3 : List (List Int) := [
  [], [], [-14707, 24025, 9660, -8149], [],
  [], [], [], [],
  [20289, -20613, 11668, 2575, -3453], [-12378, 20147, 7684, -7308], [], [],
  [], [], [], [],
  [], [-13325, 967, -13513, -20376], [], [-16082, 22111, 3298],
  [], [], [], [],
  [], [], [-8383, 17235, -15466, -11303], [-8063, 16603, -14790, -10743],
  [13194, -18138], [18343, -18618, 10600, 2273, -2952], [], [],
  [-17770, 24394, 3577], [], [], [10834, -6497, 27242],
  [16075, -16874, 9449, 1830, -3295], [-9973, 20665, -18341, -13279], [-12693, 985, -12694, -19007], [-13281, 22240, 8460, -7626],
  [], [], [], [],
  [21452, 15413], [-12967, 990, -13362, -20134], [16948, -17325, 9913, 2183, -2821], [26292, -9657, 7398],
  [], [-12948, 21897, 9143, -7020], [], [],
  [], [14628, 420], [15234, 447], [16203, 11675],
  [10538, -23586, -13834], [21890, -8176, 6061], [-13551, 880, -14385, -22958], [19598, -19788, 11166, 2488, -3265],
  [], [-17938, 24650, 3619], [], [],
  [9375, -20658, -12088], [9074, -5644, 23455], [-9431, 19573, -17336, -12525], [16174, -22224],
  [25076, -9201, 7046], [], [], [],
  [], [], [], [],
  [], [], [9551, -5884, 24134], [11256, -25048, -14644],
  []]
private def w3 : List Nat := [44998, 86269, 72052, 86050, 85050, 63357, 108153, 115476, 70438, 0, 45000, 82022, 94021, 62490, 85080, 99990, 86928, 81185, 0, 0, 45000, 79506, 85634, 77649, 75486, 86718, 83218, 0, 0, 0, 44963, 79927, 71383, 90553, 73501, 74912, 0, 0, 0, 0, 44886, 80992, 74079, 82224, 84681, 0, 0, 0, 0, 0, 44995, 74138, 81844, 109094, 0, 0, 0, 0, 0, 0, 45000, 72714, 60973, 0, 0, 0, 0, 0, 0, 0, 44997, 71571, 0, 0, 0, 0, 0, 0, 0, 0, 44993]
private def index3 : shiftIndexOk points E3 I3 6 = true := by decide
private def lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 5 = true := by decide
private def fast3 : SevenPointCertificate.groupRows E3
    (SevenPointCertificate.resZ E3 A3 B3 w3) = true := by decide +kernel
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true :=
  SevenPointCertificate.shiftRow_of_fast E3 A3 B3 w3 _ lengths3
    (SevenPointCertificate.fast_of_group _ _ fast3)

/-! Shift 7. -/
private def E4 : List Nat := [2, 3, 4, 6, 7, 9, 13, 14, 20]
private def I4 : List (Nat × Nat) := [(1, 7), (2, 4), (3, 5), (5, 10), (6, 11), (7, 9), (10, 12), (11, 13), (14, 1)]
private def A4 : List (List Int) := [
  [-87, -1668], [], [644, 1069, 1784], [5433, 11413, -4169],
  [-618, 239, 504], [-73, 92], [-76, 439], [1839, -39, -1295],
  [-8, -19], [], [238, 442, 390], [-619, -576],
  [-2264, 231, 2164], [7, 148], [], [1024, -58, -760],
  [-16748, 14455, 2498], [-141, 400], [], [],
  [], [-19, 143], [-201, 348], [6792, 14179, -5204],
  [-20688, 17444, 3058], [986, 5869, -7532], [], [],
  [], [], [-3002, 2870, 492], [1261, 7496, -9625],
  [35, -142], [], [126, -252, 314], [698, 1200, 1556],
  [], [], [], [],
  [], [2082, -188, -1626], [-275, 164, -485], [],
  [251, 319], [], [], [],
  [], [], [547, 2922, -3813], [],
  [], [174, -2115], [], [],
  [], [], [], [],
  [], [-439, -185], [6143, 12836, -4678], [],
  [], [], [], [],
  [], [], [110, 1123], [-2843, 281, 2745],
  [], [], [], [],
  [], [], [], [],
  [-33, 23, -60]]
private def B4 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [9733, -7832, 1392, -24492, 4827], [-17123, -17328, 567, -10088], [], [],
  [], [], [], [],
  [], [-5131, -6551, -26487, -9761], [-14150, 14525, 9870], [-19421, -20178, 474, -11519],
  [], [], [], [],
  [], [], [11100, -5866, 15444, -20410], [10475, -5510, 14569, -19206],
  [-4761, -6008, -24427, -9004], [9776, -7580, 1962, -26471, 5042], [], [],
  [-14735, 15241, 10411], [], [], [-8109, 12317, -22405, 10099],
  [12285, 13000, 25207], [11653, -6165, 16213, -21445], [-4784, -5503, -22861, -8258], [-18967, -20382, 285, -11422],
  [], [], [], [],
  [7654, 20224, 17190], [9492, -7792, 1829, -25242, 4623], [-11823, -17583], [11386, 12152, 23598],
  [], [-19598, 20210, 13822], [], [],
  [], [20668, 6825], [-7419, 11311, -20592, 9315], [-1144, -4086],
  [15381, 5075], [7920, -6427, 1488, -20289, 4002], [-14400, -21423], [13652, -7206, 18996, -25096],
  [], [], [], [8322, 22022, 18374],
  [-8031, 12245, -22398, 10215], [-1647, -5845], [-4971, -5598, -23469, -8486], [9184, -7196, 1762, -24541, 4690],
  [10189, 11191, 21256], [-20217, -21571, 318, -12145], [], [],
  [], [], [], [],
  [], [], [8014, 21066, 18185], [-7831, 11925, -21829, 9960],
  []]
private def w4 : List Nat := [44859, 85222, 94330, 75080, 72198, 79363, 85300, 75154, 80941, 0, 44977, 74101, 82680, 75170, 97552, 119016, 54191, 76686, 0, 0, 45000, 75846, 87791, 64577, 69800, 113547, 79364, 0, 0, 0, 44123, 67191, 92108, 93304, 86046, 78708, 0, 0, 0, 0, 45000, 70469, 86666, 81825, 81836, 0, 0, 0, 0, 0, 43830, 58551, 85956, 96086, 0, 0, 0, 0, 0, 0, 45000, 68906, 66844, 0, 0, 0, 0, 0, 0, 0, 44935, 80251, 0, 0, 0, 0, 0, 0, 0, 0, 44997]
private def index4 : shiftIndexOk points E4 I4 7 = true := by decide
private def lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 5 = true := by decide
private def fast4 : SevenPointCertificate.groupRows E4
    (SevenPointCertificate.resZ E4 A4 B4 w4) = true := by decide +kernel
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true :=
  SevenPointCertificate.shiftRow_of_fast E4 A4 B4 w4 _ lengths4
    (SevenPointCertificate.fast_of_group _ _ fast4)

/-! Shift 8. -/
private def E5 : List Nat := [1, 2, 3, 4, 5, 6, 7, 13, 20]
private def I5 : List (Nat × Nat) := [(0, 7), (1, 4), (2, 5), (3, 6), (4, 10), (5, 11), (6, 8), (10, 13), (14, 2)]
private def A5 : List (List Int) := [
  [-1034, 4259, -643], [327, -18], [-1129, -708], [3851, 1305, -1791],
  [56, 786], [-1106, 1922], [-6477, -6664, -4043, 3299], [-423, -110],
  [-585, 100], [], [-435, -200], [2661, 903, -1237],
  [-3122, -4436, -6254], [-630, 1141], [-9707, -10050, -6103, 4986], [-12289, -9929, -2106],
  [-496, -1348], [], [], [],
  [-1565, -2193, -3200], [-1775, 7362, -1064], [-9779, -10203, -6203, 5114], [-4669, -3818, -807],
  [-206, -341], [755, 188], [], [],
  [], [], [-273, 22], [-11490, -9357, -1980],
  [-37, -195], [79, 1218], [1131, 4082, 2760], [],
  [], [], [], [],
  [838, 1186], [3108, 776], [1017, 4157, 2989], [],
  [3996, 1299, -1904], [], [], [],
  [], [], [54, -228, -325], [],
  [], [-4281, -6056, -8612], [], [],
  [], [], [], [],
  [-40, 41], [1590, -250], [-1437, 5753, -883], [],
  [], [], [], [],
  [], [], [-104, 98], [-11876, -12372, -7509, 6184],
  [], [], [], [],
  [], [], [], [],
  [-125, -5]]
private def B5 : List (List Int) := [
  [], [], [], [1581, -25958, -11428, 12108],
  [], [], [], [],
  [-8877, -18963, 12575, -10387], [-13851, -14002, -23091, -8022, -217], [], [],
  [], [], [], [],
  [], [11366, -12658, -18230, 14516], [1117, -20660, -9372, 9991], [-11342, -11540, -18741, -5988, 357],
  [], [], [], [],
  [], [], [-13551, 6086, -13458, -2778, 21713], [],
  [1337, -21637, -9688, 10374], [-13102, -13660, -22185, -7268, -420], [], [],
  [], [], [], [-18294, -7804, 2772, -19741],
  [-19045, -8423, 3263, -20668], [-12109, 5595, -11953, -2487, 19619], [10870, -12008, -17397, 13864], [-9103, -19642, 13811, -11683],
  [], [], [], [],
  [11453, -15131], [9439, -19444], [-17055, -7517, 2898, -18504], [-11560, 5193, -11517, -2228, 18562],
  [10319, -11582, -16761, 13258], [-11427, -11756, -19161, -6441, -413], [], [],
  [], [-18479, 9167], [-9736, -20816, 13791, -11444], [9333, -19214],
  [-17597, -7626, 2821, -19039], [-12125, 5531, -11869, -2582, 19537], [1364, -21078, -9365, 10000], [-13316, -13684, -22901, -7808, 613],
  [], [], [9493, 16366, 17423], [9514, 16432, 17336],
  [-17708, 8780], [12305, -16283], [], [-13611, 6349, -13507, -2866, 22076],
  [11967, -13225, -19233, 15291], [-9022, -19359, 13252, -11048], [], [],
  [], [], [], [],
  [], [], [], [11521, 19923, 20936],
  []]
private def w5 : List Nat := [44018, 70719, 89123, 71336, 76394, 96395, 71855, 86936, 84761, 0, 44987, 87076, 83000, 84320, 72222, 84483, 100363, 78377, 0, 0, 44124, 71902, 68917, 86010, 83079, 99142, 75952, 0, 0, 0, 44996, 69028, 85131, 84582, 118720, 80351, 0, 0, 0, 0, 44894, 85607, 86944, 74821, 100929, 0, 0, 0, 0, 0, 44990, 72481, 73908, 92264, 0, 0, 0, 0, 0, 0, 44998, 82178, 85125, 0, 0, 0, 0, 0, 0, 0, 44998, 52162, 0, 0, 0, 0, 0, 0, 0, 0, 44999]
private def index5 : shiftIndexOk points E5 I5 8 = true := by decide
private def lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 5 = true := by decide
private def fast5 : SevenPointCertificate.groupRows E5
    (SevenPointCertificate.resZ E5 A5 B5 w5) = true := by decide +kernel
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true :=
  SevenPointCertificate.shiftRow_of_fast E5 A5 B5 w5 _ lengths5
    (SevenPointCertificate.fast_of_group _ _ fast5)

/-! Shift 9. -/
private def E6 : List Nat := [1, 2, 3, 5, 6, 7, 9, 11, 16, 20]
private def I6 : List (Nat × Nat) := [(0, 4), (1, 5), (2, 6), (4, 11), (5, 8), (6, 9), (7, 10), (9, 12), (13, 14), (14, 3)]
private def A6 : List (List Int) := [
  [-540, -550, -948], [], [632, 1428, -162], [-907, -11, 240],
  [1401, -215, -123, -37], [-214, -154, -80], [948, 308], [-82, 198, -78],
  [-589, 885], [221, 437], [], [-616, -1125, 183],
  [-2514, 145], [-66, -197, 127, 104], [99, 88, 20], [-881, 1676],
  [-986, 0, 172], [-703, 197, -541], [1352, 750], [386, 2283, -137],
  [], [], [252, 488], [269, 194, 92],
  [-120, 296], [442, 147], [-1057, 360, -7, -82], [716, -387, -472],
  [], [22, -124], [], [],
  [], [-275, 232], [519, -753, 6579], [139, -999, 2],
  [2715, -2199, -902], [], [604, 1201], [-436, 26],
  [], [], [], [],
  [185, -504, 184], [-1230, 1358, -490], [-71, -139], [-745, 1108],
  [254, 1910, 8], [399, 775], [], [],
  [], [], [], [235, -442, 227],
  [333, -642, 4563], [2191, 1193], [-55, 193], [-316, -315, -491],
  [], [], [], [],
  [], [], [19, 196, 83], [-346, -270],
  [], [774, 1531, -177], [], [],
  [], [], [], [],
  [], [-78, 41, 188], [47, 22, -173], [-1111, 62, 132],
  [], [], [], [],
  [], [], [], [],
  [424, -12, -63, -28], [237, -370, 3115], [], [],
  [], [], [], [],
  [], [], [], [-710, -586]]
private def B6 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [16712, -2621, -87, 22408], [-996, 28184, -367, -2599], [11884, -8550, -14110, 17151, -9024], [],
  [], [], [], [],
  [], [], [-22634, -9921, 16387], [-5995, 7642, 17174, 21204],
  [-16964, -11350, -365, -19132], [12099, -8700, -14299, 17518, -9049], [], [],
  [], [], [], [],
  [13374, -2660, 25471], [-6367, 24463, -10434, 5311], [17251, 22483, -2709, -5374, 3257], [-5920, 24625, -10144, 5175],
  [-5855, 7498, 16894, 20891], [], [], [],
  [12044, -7843, -14592, 17093, -9785], [], [], [17210, -2517, -216, 22790],
  [-8619, 6084, 10606, 23761], [16415, 21395, -2481, -5220, 3372], [-6517, 25300, -10635, 5300], [12116, -7576, -14432, 16943, -9655],
  [], [], [-16761, -10965, -227, -19036], [],
  [], [-21550, -9358, 15733], [-1640, 28068, -1021, -2349], [-8928, 5619, 10029, 24633],
  [16735, 21890, -2590, -5427, 3346], [-16788, -11323, -474, -18748], [12301, -7925, -14402, 17146, -9531], [],
  [], [], [], [13660, -2197, 25031],
  [-6425, 25537, -10595, 5253], [-5655, 7297, 16499, 20242], [-771, 27868, -59, -2693], [],
  [], [-17649, -11283, -162, -19974], [], [],
  [], [14253, -13670, 18235, -6275], [17013, -2953, -108, 22662], [14397, -13485, 18280, -6283],
  [], [-930, 27481, -229, -2592], [-8922, 5475, 9836, 24646], [16691, 21722, -2584, -5118, 3135],
  [-6069, 7578, 16993, 21244], [], [], [],
  [], [], [], [-20572, -9026, 14943],
  [17043, -2834, -150, 22632], [14829, -14183, 19071, -6412], [12788, -2402, 24460], [-8693, 5763, 10134, 23986],
  [], [], [], [],
  [], [], [], [],
  [], [14784, -14520, 19210, -6390], [16037, 21071, -2350, -5127, 3109], []]
private def w6 : List Nat := [44924, 80549, 80737, 77458, 80478, 80142, 78285, 79409, 80527, 79876, 0, 44915, 78916, 81439, 81399, 78888, 81589, 81819, 75916, 77785, 0, 0, 44984, 79376, 78807, 79658, 80711, 119954, 78264, 81196, 0, 0, 0, 44993, 78153, 81860, 78977, 81857, 83510, 78891, 0, 0, 0, 0, 44982, 79501, 81819, 79221, 79276, 79986, 0, 0, 0, 0, 0, 44984, 77042, 80031, 78703, 79078, 0, 0, 0, 0, 0, 0, 44996, 78273, 81620, 81755, 0, 0, 0, 0, 0, 0, 0, 44997, 80657, 77972, 0, 0, 0, 0, 0, 0, 0, 0, 44989, 82369, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44957]
private def index6 : shiftIndexOk points E6 I6 9 = true := by decide
private def lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 5 = true := by decide
private def fast6 : SevenPointCertificate.groupRows E6
    (SevenPointCertificate.resZ E6 A6 B6 w6) = true := by decide +kernel
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true :=
  SevenPointCertificate.shiftRow_of_fast E6 A6 B6 w6 _ lengths6
    (SevenPointCertificate.fast_of_group _ _ fast6)

/-! Shift 10. -/
private def E7 : List Nat := [1, 3, 4, 5, 6, 10, 16, 20]
private def I7 : List (Nat × Nat) := [(0, 9), (2, 10), (3, 11), (4, 12), (5, 13), (8, 14), (13, 0), (14, 4)]
private def A7 : List (List Int) := [
  [575, -891], [], [-211, -2685], [],
  [401, 820], [8787, 3824, -30429], [], [-1179, 1326],
  [], [-783, 732, 795], [1805, -2890], [],
  [6312, 5121], [], [], [],
  [], [], [], [5596, 4542],
  [2641, 696], [], [15781, -14853, 12475], [],
  [], [], [], [],
  [4513, 1944, -15641], [13428, -13150, 10865], [-971, 1250], [-113, -1298],
  [], [], [], [],
  [], [], [], [-1316, 1201, 1311],
  [], [], [], [],
  [], [], [-1132, 1024, 1100], [1704, 455],
  [], [], [], [],
  [], [], [130, 199], [3424, 1402, -11908],
  [], [], [], [],
  [], [], [], [1206, -1557, 1170]]
private def B7 : List (List Int) := [
  [], [], [-14092, 26947], [],
  [], [], [476, 13107, -5012, -23839], [-17918, -16023, -6662],
  [-12147, 23201], [], [], [],
  [], [], [-22538, 19909], [1067, 27493],
  [], [-20627, -13486], [], [],
  [], [], [], [15000, -21073, -10589, -10118],
  [17152, -23892, -11686, -11893], [20467, -15777], [-17031, -15242, -6344], [],
  [], [], [], [432, 12842, -4987, -23398],
  [133, -390], [1152, 28946], [29370, -22625], [-19822, -12939],
  [], [], [], [19375, -1291, 15507],
  [], [-19598, 17871], [20354, -1357, 16283], [111, -475],
  [16173, -22470, -11085, -11179], [], [], [],
  [], [], [], [19166, -1279, 15318],
  [316, 13806, -5309, -24837], [-12586, -11276, -4695], [], [],
  [], [], [], [],
  [], [394, 13035, -5096, -23833], [12904, -17440, -8220, -9401], []]
private def w7 : List Nat := [44943, 85708, 73400, 62848, 119948, 69110, 81728, 88732, 0, 44910, 89051, 86609, 74736, 84827, 74783, 82149, 0, 0, 45000, 89270, 50901, 85936, 88733, 75821, 0, 0, 0, 45000, 78542, 96422, 89693, 83042, 0, 0, 0, 0, 45000, 69284, 78211, 88877, 0, 0, 0, 0, 0, 45000, 104441, 81641, 0, 0, 0, 0, 0, 0, 44996, 80894, 0, 0, 0, 0, 0, 0, 0, 44736]
private def index7 : shiftIndexOk points E7 I7 10 = true := by decide
private def lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 4 = true := by decide
private def fast7 : SevenPointCertificate.groupRows E7
    (SevenPointCertificate.resZ E7 A7 B7 w7) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7
    (SevenPointCertificate.fast_of_group _ _ fast7)

/-! Shift 11. -/
private def E8 : List Nat := [2, 3, 4, 5, 9, 14, 15, 16, 20]
private def I8 : List (Nat × Nat) := [(1, 10), (2, 11), (3, 8), (4, 13), (7, 12), (11, 14), (12, 0), (13, 1), (14, 5)]
private def A8 : List (List Int) := [
  [-348, 477, 128], [15988, 9861, 7948], [-931, 108], [4104, 8435, -2394],
  [-300, 107], [513, -447], [], [-5867, -871, -2157],
  [], [], [293, -56], [],
  [891, -713], [2459, 4923, -1335], [], [-14175, -2088, -5391],
  [-19, 13970, 12104], [-1307, 2197], [], [],
  [], [568, -152], [528, -411], [747, 136],
  [-47, 10719, 8924], [621, -778], [384, 2477], [],
  [], [], [-261, -21], [],
  [-17, 9615, 8238], [-447, 800], [], [9605, 5918, 4767],
  [], [], [], [],
  [453, 119], [-10325, -1552, -3967], [252, 1663], [-541, 937],
  [-913, 1532, 660], [], [], [],
  [], [], [-687, 249], [-538, 862, 362],
  [6032, 3751, 3039], [1226, -338], [], [],
  [], [], [], [],
  [], [157, -40], [-370, 51], [],
  [], [], [], [],
  [], [], [1713, 3648, -1097], [1203, -1298],
  [], [], [], [],
  [], [], [], [],
  [707, -741]]
private def B8 : List (List Int) := [
  [], [], [], [],
  [], [], [-3413, 7928, -8027, -25770], [-19729, -6610, -9889, -5615, 16809],
  [-22028, -16050, -4871, -6612], [-9134, -9050, 14741, 14263], [], [],
  [], [], [], [-1496, -15793],
  [-3012, 6897, -6925, -23139], [22381, -4963], [], [-12590, -12474, 20083, 19376],
  [], [], [], [],
  [14785, 19445], [-1599, -16829], [-13509, -11806, -22690], [21084, -4678],
  [-23397, -16899, -4994, -6677], [-12266, -20114, 687], [], [-11195, -10966, 17520, 16986],
  [], [], [], [-14428, 8358, -26476],
  [-21849, -15793, -4658, -6262], [-14133, -23200, 784], [17804, -18914, 18852], [],
  [], [], [], [],
  [14084, 18520], [-3430, 7900, -8022, -25635], [-17127, -5737, -8583, -4801, 14350], [-13126, 7629, -24215],
  [-11534, -9969, -19016], [13578, -14987, 14558], [], [],
  [], [], [], [],
  [], [-11290, 6754, -21927], [-17156, -5746, -8773, -4711, 14323], [-15279, -25093, 856],
  [], [], [], [],
  [], [], [-17611, -5901, -9145, -4898, 15181], [-3817, 8490, -8475, -27988],
  [-18443, -13299, -3905, -5225], [-12387, -12257, 19727, 19046], [], [],
  [], [], [], [],
  [], [-21607, -7279, -11009, -6355, 18240], [17602, -19060, 18753], [-12984, -11210, -21650],
  []]
private def w8 : List Nat := [44980, 69894, 119955, 91992, 80608, 80191, 79848, 75766, 79485, 0, 44994, 65356, 74808, 81466, 88555, 95697, 70915, 93395, 0, 0, 45000, 92207, 68471, 79127, 80436, 105661, 77849, 0, 0, 0, 44995, 77947, 82282, 87263, 85847, 63549, 0, 0, 0, 0, 44988, 82716, 88275, 72850, 92751, 0, 0, 0, 0, 0, 44972, 76749, 89036, 69212, 0, 0, 0, 0, 0, 0, 45000, 67218, 68752, 0, 0, 0, 0, 0, 0, 0, 44127, 81693, 0, 0, 0, 0, 0, 0, 0, 0, 44947]
private def index8 : shiftIndexOk points E8 I8 11 = true := by decide
private def lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 5 = true := by decide
private def fast8 : SevenPointCertificate.groupRows E8
    (SevenPointCertificate.resZ E8 A8 B8 w8) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8
    (SevenPointCertificate.fast_of_group _ _ fast8)

/-! Shift 12. -/
private def E9 : List Nat := [1, 2, 3, 4, 9, 13, 15, 16, 20]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (2, 8), (3, 9), (7, 13), (10, 14), (12, 1), (13, 2), (14, 6)]
private def A9 : List (List Int) := [
  [-364, 476], [-350, 277, -515], [-8958, -15417, -2143, -16853], [-342, 488],
  [302, 514], [], [], [-2179, 873, 2818],
  [417, -578], [], [-1618, -2923, -571, -3042], [1784, -2511],
  [-2, -1], [214, 410], [-1062, 1323], [-1422, 552, 1892],
  [289, -42], [], [], [],
  [-274, 88], [-411, 424], [963, 1605], [-30, 14],
  [1247, -384], [647, -1869], [], [],
  [], [], [-131, 114, -162], [-1722, -376],
  [], [852, -2452], [347, -949], [29, -144],
  [], [], [], [],
  [], [-2082, 820, 2790], [-5, 44], [],
  [-4548, -7847, -1095, -8571], [], [], [],
  [], [], [239, -55], [-447, 380, -600],
  [-5834, -10062, -1388, -10998], [-1847, -370], [], [],
  [], [], [], [],
  [-124, -212], [-409, -811], [-1140, 1344], [],
  [], [], [], [],
  [], [], [89, -165], [-172, -150],
  [], [], [], [],
  [], [], [], [],
  [446, -466]]
private def B9 : List (List Int) := [
  [], [], [], [-9996, -27047, 10919],
  [], [], [5405, -5369, -25078, -4191], [11421, 16501],
  [14288, 16281], [-907, 24219, 9073, 11370], [], [],
  [], [], [], [-25153, -1077, 9577, -10479, 2038],
  [5184, -5441, -24658, -4510], [-19528, -20510, -2062], [-8206, -22643, 9633], [-774, 20846, 7819, 9805],
  [], [], [], [],
  [-20264, -13512], [-24792, -1151, 9453, -10275, 2223], [7387, -28208, -14278], [],
  [-8396, -22750, 9212], [-1784, 28127, 10190, 13525], [], [],
  [], [-20548, -13257, -23246], [-18844, -12576], [-20506, 11561, -19336],
  [6688, -25549, -12917], [-17693, -19229, -1510], [10286, 11672], [5741, -18811],
  [], [], [], [],
  [-21785, -14050, -24621], [-25786, -837, 10186, -10546, 2108], [5938, -5429, -26287, -4081], [9956, 14605],
  [-14466, -9319, -16305], [-16376, 9709, -15573], [], [],
  [], [], [], [],
  [], [], [6197, -6062, -28510, -4563], [-19961, -20642, -2265],
  [], [], [], [],
  [], [], [], [-24290, -657, 9578, -9924, 2119],
  [5817, -22266, -11267], [-1491, 27154, 9951, 12958], [], [],
  [], [], [], [],
  [], [-23343, -1208, 8935, -9689, 1783], [5837, -19152], [-17593, 10122, -16633],
  []]
private def w9 : List Nat := [44981, 80027, 56027, 72447, 76765, 75748, 84774, 99189, 96512, 0, 43959, 89903, 86353, 85734, 81235, 77726, 85753, 79687, 0, 0, 44995, 65928, 107722, 104377, 90254, 79011, 67293, 0, 0, 0, 44996, 100503, 91901, 62745, 94286, 73596, 0, 0, 0, 0, 45000, 89111, 74559, 80742, 48242, 0, 0, 0, 0, 0, 44996, 78480, 74262, 83659, 0, 0, 0, 0, 0, 0, 44996, 69633, 99800, 0, 0, 0, 0, 0, 0, 0, 44998, 85565, 0, 0, 0, 0, 0, 0, 0, 0, 44978]
private def index9 : shiftIndexOk points E9 I9 12 = true := by decide
private def lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private def fast9 : SevenPointCertificate.groupRows E9
    (SevenPointCertificate.resZ E9 A9 B9 w9) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9
    (SevenPointCertificate.fast_of_group _ _ fast9)

/-! Shift 13. -/
private def E10 : List Nat := [1, 2, 3, 7, 15, 16]
private def I10 : List (Nat × Nat) := [(0, 11), (1, 8), (2, 9), (6, 12), (12, 2), (13, 3)]
private def A10 : List (List Int) := [
  [], [], [-2057, 3053], [],
  [], [1001, -4467], [], [-3, -167],
  [], [], [848, -3858], [11, -279],
  [], [], [], [-29146, 19812],
  [3, 17], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [-10155, 6904], [], [], [],
  [], [], [], []]
private def B10 : List (List Int) := [
  [], [], [], [],
  [10797, 26831], [], [8504, -21519, 10730], [],
  [], [], [-26787, -9928], [11604, 28846],
  [], [10807, -26490, 12912], [], [],
  [17393, 5778], [-24931, -9257], [], [],
  [], [], [], [],
  [], [], [], [18977, 6430],
  [], [], [], [],
  [], [], [9314, -22584, 10947], []]
private def w10 : List Nat := [45000, 87474, 119321, 120000, 78176, 118951, 0, 44997, 70738, 120000, 78413, 71657, 0, 0, 45000, 57898, 103203, 84637, 0, 0, 0, 45000, 99926, 120000, 0, 0, 0, 0, 37459, 84168, 0, 0, 0, 0, 0, 45000]
private def index10 : shiftIndexOk points E10 I10 13 = true := by decide
private def lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 3 = true := by decide
private def fast10 : SevenPointCertificate.groupRows E10
    (SevenPointCertificate.resZ E10 A10 B10 w10) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10
    (SevenPointCertificate.fast_of_group _ _ fast10)

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 4, 6, 7, 11, 15, 20]
private def I11 : List (Nat × Nat) := [(0, 8), (1, 9), (3, 10), (5, 12), (6, 13), (9, 14), (12, 3), (14, 7)]
private def A11 : List (List Int) := [
  [-342, -393], [195, 3305], [], [],
  [2487, -1292], [-174, -785], [], [132, -269],
  [], [], [28443, -2251, -6462], [601, -313],
  [], [-86, -183], [1341, -1767], [18143, -2614, 3683],
  [], [], [34, 527], [73, -352],
  [27107, -15339], [-5, 452], [], [],
  [], [], [], [-74, -184],
  [-134, -286], [1693, -2316], [-366, 681], [15216, -1199, -3420],
  [], [], [], [],
  [], [], [20467, -2963, 4152], [-480, -577],
  [], [], [], [],
  [], [5519, -611, 1138], [15713, -1247, -3545], [10392, -5968],
  [], [], [], [],
  [], [], [34, -154], [-118, -33],
  [], [], [], [],
  [], [], [], []]
private def B11 : List (List Int) := [
  [], [], [9698, 26551], [],
  [], [], [-9255, -21582], [18617, -20616],
  [-7695, 18315], [], [], [],
  [], [], [4408, -13554, 9351], [-1832, -2118],
  [], [9709, 26519], [], [],
  [], [], [-16424, 2876, -20173, -11579], [-3173, 24025, 7430, 23437],
  [-28102, -18965, -9603, -10547], [-3122, 22924, 7039, 22376], [-1180, -1364], [],
  [], [], [], [-8814, -20552],
  [19112, -21527], [-25123, -16763, -8591, -9331], [], [-7676, 18248],
  [], [], [], [3781, -11614, 7923],
  [], [-15372, 2527, -19271, -11358], [5301, -16170, 11208], [-16219, -11686, -5704, -6416],
  [-2729, 18534, 5406, 18604], [], [], [],
  [], [], [], [-15960, 2817, -19687, -11450],
  [], [-2766, 17414, 5004, 17371], [], [],
  [], [], [], [],
  [], [-14366, 2273, -18007, -10608], [-22321, -15074, -7682, -8363], []]
private def w11 : List Nat := [44986, 99718, 80049, 52357, 78172, 119966, 92428, 81414, 0, 45000, 37330, 65702, 66348, 82843, 105224, 102128, 0, 0, 44985, 119830, 71495, 99229, 79047, 60411, 0, 0, 0, 44997, 100398, 95922, 80902, 82761, 0, 0, 0, 0, 45000, 83685, 97752, 109374, 0, 0, 0, 0, 0, 43392, 75063, 80402, 0, 0, 0, 0, 0, 0, 44998, 77278, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index11 : shiftIndexOk points E11 I11 14 = true := by decide
private def lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 4 = true := by decide
private def fast11 : SevenPointCertificate.groupRows E11
    (SevenPointCertificate.resZ E11 A11 B11 w11) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11
    (SevenPointCertificate.fast_of_group _ _ fast11)

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I1 w1 ++ shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (3201476, [87551, 77482, 75228, 81283, 70022, 88519, 89074, 85233, 83704, 66294, 65022, 88665, 104348, 73844, 89177, 79639, 61679, 90215, 71851, 79017, 78848, 88955, 80606, 78430, 91987, 70703, 71724, 87494, 85045, 72865, 77965, 96470, 80526, 79995, 75580, 68690, 82524, 67244, 84614, 73364]),
  (2964127, [110393, 70972, 80284, 79486, 98343, 43192, 68168, 64304, 73478, 85696, 80296, 78648, 45471, 52161, 115999, 69489, 41041, 25374, 99577, 93934, 40974, 93297, 90234, 63260, 105693, 101747, 110583, 43190, 84008, 58015, 46623, 85991, 77055, 72056, 64865, 81579, 83589, 48992, 61308, 74762]),
  (3244573, [65874, 122604, 84981, 104381, 75354, 68001, 105699, 74783, 65855, 75237, 124463, 96369, 89363, 53529, 70575, 70704, 121537, 70560, 72585, 37604, 35270, 75871, 70369, 60743, 68528, 85769, 79642, 90714, 123104, 82119, 63542, 51145, 75800, 102571, 75770, 114822, 62027, 66013, 112012, 98684]),
  (3172909, [76701, 131843, 71644, 74206, 55883, 64218, 117007, 109604, 66397, 84685, 119826, 88233, 86229, 54170, 68629, 74516, 116701, 65333, 67730, 54629, 49494, 62791, 80623, 44330, 48621, 93053, 78269, 82715, 128739, 70820, 83111, 52529, 102678, 80238, 73285, 90267, 64003, 71970, 92336, 74853]),
  (2889520, [102892, 44236, 84796, 80124, 61225, 74449, 44461, 71017, 66418, 48755, 56479, 96395, 71189, 74307, 92872, 72908, 107818, 100383, 54344, 59505, 31108, 69207, 50668, 77537, 58659, 66436, 100149, 107633, 47944, 96743, 111288, 90784, 88008, 50412, 68642, 94447, 28260, 95785, 32125, 59112]),
  (3083145, [66054, 107127, 56988, 43024, 43383, 69981, 50388, 61850, 81841, 67887, 57863, 64562, 58069, 54579, 93589, 91921, 51025, 75269, 86245, 109020, 87962, 65106, 47615, 108287, 66210, 102917, 77562, 84883, 72810, 94795, 105981, 62978, 62623, 131669, 39621, 96769, 93940, 104924, 104598, 81230]),
  (2960210, [19672, 54933, 90819, 76772, 72027, 37523, 63568, 91535, 69136, 27463, 58433, 77483, 69007, 97355, 84373, 132099, 94802, 102882, 126401, 70721, 84281, 80606, 90147, 59275, 49970, 60757, 71553, 53155, 93025, 76690, 75264, 59468, 77750, 87558, 94643, 33493, 94801, 54105, 64077, 82588]),
  (2845742, [84414, 62615, 35014, 97392, 55879, 92135, 36404, 57573, 62013, 117553, 62879, 45164, 88388, 74118, 91245, 81060, 64098, 58308, 31256, 23706, 91111, 73410, 73942, 111530, 66676, 76305, 67106, 51364, 89575, 60029, 79773, 71478, 69845, 69482, 128038, 57387, 63838, 69092, 66577, 87970]),
  (3197763, [88420, 64226, 106090, 34546, 96979, 85137, 103836, 68282, 65485, 100457, 66279, 48107, 47046, 153009, 58471, 53207, 48747, 90483, 88285, 74195, 90244, 42067, 60845, 82889, 61870, 67869, 95669, 95270, 125388, 110070, 86475, 100613, 86090, 77195, 96235, 92062, 64822, 60993, 86378, 73432]),
  (2820927, [52645, 55229, 43879, 84456, 70719, 92854, 42985, 95614, 60720, 77470, 73793, 65718, 84957, 78124, 25058, 82480, 72386, 68989, 77174, 82289, 64192, 48644, 86298, 64090, 57955, 126134, 49265, 107389, 66388, 100588, 16095, 105485, 76648, 46061, 60119, 71789, 115903, 59602, 70013, 40730]),
  (2912392, [51675, 77159, 89328, 66297, 64721, 125310, 79647, 73178, 69920, 53980, 52173, 81373, 19522, 75567, 90293, 54032, 98045, 51457, 52889, 113300, 93366, 80918, 93198, 35446, 98851, 45339, 42222, 97491, 65070, 42387, 54152, 67195, 53330, 95397, 108254, 79810, 69934, 88230, 62501, 99435]),
  (3106695, [68653, 69819, 60493, 88161, 103564, 102665, 94567, 101264, 84521, 75588, 116429, 20276, 82114, 78704, 70790, 88830, 59849, 111882, 68766, 100502, 69829, 94814, 80358, 55534, 60286, 79726, 84391, 36059, 16531, 41464, 100635, 71909, 76118, 57835, 78398, 115050, 56195, 74070, 113014, 97042]),
  (2984264, [98424, 70816, 101381, 81761, 93869, 72804, 96341, 53672, 81201, 85531, 67606, 65037, 122373, 78414, 63978, 48119, 129961, 55591, 82749, 73455, 106788, 34123, 79302, 84588, 101529, 69593, 67296, 43470, 31099, 84577, 98002, 51775, 57688, 84834, 45564, 47989, 98026, 46356, 62486, 66096]),
  (2797953, [43064, 77839, 39866, 81957, 86965, 95359, 57636, 99638, 53501, 84034, 99964, 79993, 92197, 72139, 52044, 78366, 42235, 60891, 98987, 55217, 59759, 39194, 73442, 64572, 84369, 87507, 66116, 129488, 37627, 74353, 23100, 81795, 74141, 59025, 57988, 68219, 84507, 88487, 54443, 37929]),
  (2895242, [36576, 72251, 79304, 53677, 86225, 17850, 67108, 59424, 52414, 56983, 58734, 92345, 93490, 79748, 40885, 120389, 78442, 109335, 101491, 89185, 49735, 79473, 86010, 83219, 83080, 47141, 91763, 67419, 91001, 32103, 82006, 49284, 62403, 77489, 98421, 40686, 88104, 81631, 69282, 89136])
]
private def row1 : MatrixRow := [
  (3093361, [88778, 84963, 71510, 86268, 83334, 79655, 90782, 68153, 68993, 54356, 65216, 76097, 83441, 79737, 70977, 85700, 63793, 73582, 54347, 73292, 78987, 88072, 70099, 74615, 89064, 72930, 76551, 87399, 83655, 68126, 84278, 96845, 75377, 71867, 82937, 59537, 85601, 82119, 89186, 73142]),
  (2917203, [109522, 92406, 76383, 84263, 82574, 38878, 91651, 73480, 68229, 78466, 69628, 66510, 34003, 40130, 113111, 57651, 47530, 40959, 107504, 96543, 48227, 87529, 96379, 55006, 68446, 108463, 107920, 54078, 75103, 52297, 60310, 79929, 109227, 73040, 84163, 48860, 68741, 54596, 44352, 71116]),
  (3320871, [61776, 125198, 74616, 93625, 88504, 67345, 104952, 86839, 73262, 75880, 120921, 102190, 91894, 84799, 79235, 77302, 129995, 47107, 75307, 47326, 50591, 63437, 94768, 86695, 71067, 102183, 59176, 95102, 109503, 56232, 81692, 75337, 87425, 104464, 61876, 109355, 49076, 68463, 92339, 94017]),
  (3140206, [74523, 72164, 61731, 47038, 37338, 101770, 26173, 72195, 92728, 117907, 87284, 56461, 108368, 75066, 106230, 88608, 92086, 73735, 44008, 48239, 93946, 77102, 64537, 115651, 89998, 76355, 89613, 59479, 97030, 53682, 43292, 75172, 118994, 68785, 117992, 60371, 101850, 89892, 67745, 95068]),
  (2928376, [87858, 23717, 112775, 75061, 55478, 105455, 64022, 68922, 76796, 44296, 64948, 89125, 53448, 74086, 100838, 91434, 98024, 85472, 60539, 42915, 25646, 65240, 77457, 89272, 53249, 74836, 101491, 83792, 66404, 80929, 100437, 83775, 62712, 61357, 61679, 93972, 59981, 114666, 46908, 49364]),
  (2943351, [60924, 111343, 55223, 45445, 51742, 52222, 71924, 94726, 64690, 62741, 75513, 62761, 71705, 52095, 119648, 55421, 45994, 78811, 53155, 97439, 83916, 101816, 63146, 122352, 42744, 72916, 63147, 70509, 60952, 118261, 92055, 71048, 42763, 133100, 53279, 77649, 90770, 79012, 75141, 45253]),
  (3097976, [86783, 93898, 90121, 75857, 102102, 87281, 86607, 71888, 124862, 119127, 77464, 119090, 39189, 55403, 39102, 62996, 87188, 104527, 86081, 51816, 129233, 105696, 53333, 81441, 56107, 68402, 78913, 83185, 85727, 61695, 76429, 72801, 48281, 40487, 57157, 71705, 75902, 74513, 62278, 53309]),
  (3217607, [71875, 73115, 62880, 98680, 83234, 120517, 96322, 110868, 74938, 84224, 110511, 32545, 89288, 67341, 70542, 100748, 76449, 129640, 77921, 115655, 54662, 90684, 61638, 59976, 65981, 86295, 70162, 23687, 37943, 74063, 84504, 95915, 75794, 57621, 78845, 105893, 80990, 75507, 84089, 106065]),
  (3171468, [89344, 58485, 103069, 37997, 90311, 83181, 100789, 67677, 61760, 86284, 77152, 38709, 79872, 131183, 71344, 67493, 35758, 79972, 108125, 66905, 105870, 51635, 61489, 69935, 75122, 75662, 91079, 83480, 136274, 131407, 79008, 75218, 60577, 80097, 89505, 99796, 43865, 74963, 76041, 75035]),
  (2917509, [101298, 62471, 121438, 84960, 81737, 63769, 89215, 60298, 65695, 78345, 74775, 84701, 118355, 77686, 67903, 51009, 97512, 54031, 68616, 76139, 103046, 16938, 68314, 55961, 73988, 54981, 53625, 41586, 25999, 85290, 96787, 42852, 103039, 77204, 62926, 49918, 119164, 61471, 79543, 64924]),
  (2835496, [57381, 86887, 70572, 51339, 57184, 107314, 73198, 48693, 80050, 73400, 42576, 95708, 32646, 93929, 73249, 51742, 85763, 68479, 51008, 85168, 63479, 93954, 95728, 32605, 105747, 36313, 21916, 87723, 59094, 84824, 53695, 61048, 71782, 75684, 75557, 100657, 76952, 66482, 59919, 126051]),
  (2893452, [59118, 62985, 74232, 45554, 56731, 92328, 70814, 67883, 97756, 58620, 72856, 89845, 42934, 69784, 71267, 57502, 81532, 48788, 62392, 117047, 61346, 93425, 73597, 57964, 111223, 55148, 28467, 114805, 52547, 89417, 71943, 48555, 65445, 58940, 109374, 87724, 49815, 46098, 94799, 122852]),
  (2970462, [102016, 77063, 114925, 91654, 81392, 58832, 67918, 44708, 74518, 62891, 75930, 62582, 107031, 76528, 62082, 31975, 119357, 74362, 70752, 81959, 103602, 35915, 101103, 67351, 92359, 70516, 74363, 36847, 33513, 94430, 67057, 55803, 72671, 74882, 64792, 53495, 96801, 83050, 96850, 56587]),
  (3095181, [64182, 85187, 91131, 110250, 70898, 77774, 65945, 95791, 141397, 99200, 84370, 96411, 41044, 63153, 28599, 79327, 62897, 79765, 78071, 74474, 135771, 93762, 60818, 75511, 58859, 88525, 92349, 80845, 97087, 64669, 105325, 60480, 65515, 38969, 30743, 58823, 63244, 74245, 74664, 85111])
]
private def row2 : MatrixRow := [
  (3194052, [72579, 80867, 71273, 87458, 83544, 79653, 81936, 80374, 75438, 52881, 75638, 77439, 78636, 82319, 80184, 82747, 83182, 65932, 70227, 99416, 98061, 89273, 80364, 90814, 81388, 72047, 84840, 83542, 87273, 81969, 71326, 94838, 89540, 66323, 68715, 74797, 69502, 83680, 89054, 74983]),
  (3017192, [107181, 67793, 73475, 57752, 82989, 55273, 101426, 58637, 83253, 80586, 86254, 79632, 51460, 48399, 126953, 61896, 48156, 40112, 117769, 92775, 50891, 66071, 97278, 73800, 104855, 90633, 119824, 64560, 77205, 50651, 42800, 87523, 62672, 54264, 72171, 72771, 96760, 51178, 60353, 99161]),
  (3028222, [76451, 68490, 110402, 102628, 86775, 81809, 92221, 94593, 136209, 103265, 62812, 103892, 29638, 54600, 52972, 79909, 61540, 88044, 65183, 52396, 99477, 100598, 50924, 88946, 82894, 79141, 58552, 65647, 104610, 49854, 81868, 48673, 42969, 36887, 62721, 61112, 81646, 102201, 76243, 49430]),
  (3003776, [93821, 76496, 63459, 72512, 49071, 75075, 18656, 78181, 49018, 105061, 97678, 41537, 76580, 67175, 102020, 83389, 88486, 74841, 43297, 24238, 125240, 79683, 104057, 100750, 88517, 76721, 74388, 57736, 87139, 63289, 74338, 80928, 75952, 66265, 123674, 61529, 67017, 73511, 70153, 72298]),
  (2977332, [105679, 30399, 74814, 79506, 41977, 77447, 45497, 89164, 87427, 77103, 44578, 90390, 97003, 95966, 101035, 55350, 99445, 87965, 75872, 73514, 23895, 70327, 92599, 82172, 33704, 45142, 103473, 108445, 65574, 70970, 101319, 75734, 78704, 43829, 47122, 109581, 47292, 111173, 60873, 75273]),
  (2972374, [27476, 97484, 67275, 78910, 80668, 20184, 48664, 74442, 53058, 65031, 51413, 102363, 95122, 104921, 76878, 117367, 94441, 119365, 108064, 84432, 63417, 75579, 88299, 62490, 75040, 42979, 75254, 70027, 97057, 42939, 95376, 64245, 62425, 70776, 79220, 41526, 105477, 40522, 74266, 77902]),
  (2964833, [70262, 83136, 62108, 40107, 69254, 119783, 63507, 42483, 99690, 54811, 60444, 100979, 49862, 87425, 70434, 67567, 80744, 55977, 61226, 94267, 78686, 93937, 100751, 38245, 107807, 69556, 17410, 90158, 79233, 85793, 85660, 56986, 72502, 77189, 85842, 79229, 78344, 68448, 35110, 129881]),
  (3196724, [88148, 86306, 71144, 68698, 105833, 125037, 88256, 104408, 87702, 68005, 114657, 46299, 106567, 95270, 79923, 105229, 58963, 98996, 76445, 83258, 72023, 110171, 64870, 41431, 60643, 89536, 90568, 46572, 11431, 50467, 95741, 84065, 48847, 70176, 92381, 94909, 79067, 66136, 90008, 78538]),
  (2826085, [35781, 62951, 48960, 92598, 74875, 100080, 46027, 94798, 53225, 85286, 79528, 74942, 98832, 64846, 27610, 65248, 41486, 74886, 88722, 79097, 56465, 56650, 97087, 61523, 70521, 121749, 65301, 125627, 56442, 85304, 21241, 76026, 97564, 66487, 62533, 57877, 99028, 75942, 69426, 13514]),
  (2796223, [97239, 79116, 110154, 86488, 72674, 64227, 102012, 62834, 63609, 54227, 46107, 48695, 101990, 62375, 52585, 51327, 108419, 53799, 38013, 73955, 93047, 4207, 73635, 73871, 75829, 83537, 65830, 29878, 43298, 98761, 86299, 70594, 72193, 61268, 57420, 42228, 102212, 67238, 78156, 86877]),
  (3135375, [76187, 68419, 66094, 82914, 89306, 120518, 92036, 94198, 85893, 62449, 102836, 43745, 81847, 77298, 72716, 101721, 77922, 110610, 83098, 85488, 63924, 98648, 37321, 36852, 59542, 83424, 80906, 24672, 25773, 58272, 87123, 100453, 75317, 74153, 96042, 115348, 88069, 80473, 88540, 85228]),
  (2970135, [57048, 84914, 101185, 55891, 64046, 100019, 77743, 75141, 82395, 75714, 50409, 93662, 42562, 72260, 57994, 86510, 69921, 48475, 54588, 106881, 69715, 96408, 106669, 55432, 106183, 35521, 30215, 102611, 46487, 88075, 56695, 46294, 72564, 99758, 118357, 95632, 54522, 66567, 58491, 106581]),
  (3060908, [71620, 41099, 32633, 74802, 44464, 74856, 50612, 33762, 84678, 117509, 100714, 62879, 72505, 89332, 80076, 90206, 96105, 75069, 27546, 37255, 113944, 85919, 86290, 113307, 74526, 101776, 77365, 59756, 80489, 58536, 63737, 84086, 94920, 102219, 118715, 76334, 82204, 69480, 77923, 81660])
]
private def row3 : MatrixRow := [
  (3119757, [96430, 73133, 61660, 88507, 73568, 83092, 89633, 73454, 58444, 62680, 66334, 98984, 89199, 73231, 80378, 90822, 67464, 74883, 74041, 81303, 95587, 90408, 78841, 77766, 80831, 72675, 73118, 75331, 79807, 83494, 69781, 80004, 75065, 74522, 82740, 72142, 65113, 77680, 90964, 66648]),
  (2932762, [27406, 69998, 79174, 89345, 93857, 31529, 63503, 58103, 75487, 45470, 57284, 78761, 94761, 104499, 72824, 106295, 78144, 117452, 99692, 66661, 69153, 81807, 96565, 59583, 61952, 29009, 102428, 52899, 99986, 54735, 67929, 52078, 74066, 108322, 67107, 43398, 81790, 64258, 66260, 89192]),
  (3038614, [90224, 79283, 89414, 103746, 92639, 66342, 62202, 94801, 140116, 107609, 73744, 103149, 54121, 64034, 33177, 75958, 73293, 63317, 82993, 65404, 105953, 110290, 40764, 102119, 73718, 65316, 58642, 77785, 90665, 50056, 95604, 55305, 57401, 44998, 56015, 65600, 75508, 70861, 61167, 65281]),
  (3031674, [71363, 88976, 51116, 74125, 59412, 110773, 11591, 57978, 63850, 120609, 91106, 58723, 69671, 63785, 93334, 82732, 83284, 87572, 37331, 41999, 79311, 75643, 70804, 107990, 96453, 81185, 102294, 66373, 79500, 76474, 62220, 77297, 102051, 62325, 119350, 32278, 64420, 68308, 83503, 104565]),
  (3052823, [52140, 93439, 72630, 54848, 48569, 90629, 66502, 74804, 93517, 65976, 47733, 56081, 67551, 36042, 106544, 80204, 44547, 76296, 79605, 84579, 90065, 78358, 61184, 108705, 54705, 89504, 75435, 84486, 73812, 96427, 105281, 77604, 42132, 144326, 35452, 96332, 99966, 87422, 95266, 64125]),
  (2965628, [93484, 62739, 130452, 83981, 87195, 84975, 93268, 42906, 57057, 72382, 76761, 76780, 100956, 65663, 72569, 49255, 110052, 64213, 68725, 66141, 94785, 22080, 59495, 62810, 94795, 74267, 59049, 48009, 36860, 85795, 91035, 38788, 95961, 90834, 67360, 42219, 118342, 79334, 84827, 59429]),
  (2894644, [78832, 86117, 87920, 55390, 51490, 110573, 57774, 65400, 81422, 59275, 53743, 80461, 34059, 88099, 50008, 52007, 81096, 59690, 38838, 97219, 66190, 116606, 100199, 27804, 101962, 56844, 42998, 99124, 63328, 99798, 78175, 42826, 67548, 78988, 88636, 98320, 78601, 43242, 66000, 108042]),
  (3129354, [77654, 75253, 113147, 48286, 83394, 80961, 113167, 76345, 48510, 106609, 63437, 46833, 50182, 119173, 58329, 46921, 40365, 108175, 82402, 85259, 83680, 60659, 75366, 110716, 80901, 58356, 65935, 75344, 104872, 92294, 90201, 120642, 110237, 84078, 77491, 82321, 41813, 52678, 72994, 64374]),
  (2728101, [40982, 65375, 44665, 71120, 80570, 79338, 48953, 92922, 59072, 73513, 79414, 60743, 84860, 83468, 36994, 84118, 49520, 61002, 100492, 49472, 77836, 43417, 79524, 38169, 84320, 115738, 63567, 119196, 53017, 79278, 15336, 86911, 71998, 60467, 51746, 81890, 76496, 83989, 70648, 27965]),
  (3247183, [81489, 57320, 110984, 37963, 99511, 74750, 99709, 118242, 65733, 113403, 63272, 61437, 73498, 126909, 73643, 71612, 51063, 99898, 79331, 88040, 82229, 46665, 52899, 95439, 96080, 72288, 65882, 66266, 116620, 108605, 61039, 92588, 97044, 87612, 99175, 84850, 47823, 85234, 59769, 81269]),
  (3071502, [78027, 68279, 55877, 81364, 116226, 94655, 87357, 98014, 79402, 68083, 121213, 29100, 84128, 83309, 70143, 99918, 73561, 104004, 66246, 107939, 65393, 96468, 58259, 54174, 40635, 80900, 70000, 32083, 21757, 51953, 96309, 87715, 50268, 62689, 93784, 109619, 77637, 71128, 97867, 86019]),
  (2950143, [89652, 13807, 62816, 107509, 47011, 78051, 58161, 87227, 83489, 45513, 66718, 75508, 70924, 78388, 92756, 47069, 114398, 79262, 82086, 81121, 27827, 61553, 78313, 91003, 43413, 52335, 85886, 96347, 74387, 82735, 111142, 98386, 80178, 46317, 73618, 90318, 49088, 120937, 59414, 65480])
]
private def row4 : MatrixRow := [
  (3203553, [74241, 66493, 63298, 78891, 83918, 89638, 81205, 76919, 71514, 75773, 71111, 93905, 88599, 60792, 81316, 72860, 78568, 73298, 85749, 78666, 87744, 84447, 97444, 70582, 82607, 74851, 86639, 71428, 89310, 96616, 93227, 86893, 74807, 76382, 90272, 79969, 81180, 80278, 88462, 63661]),
  (2977256, [95900, 60010, 98278, 82451, 57681, 26324, 94519, 58324, 68321, 105772, 88753, 85770, 67557, 46182, 103021, 60799, 40152, 41546, 86727, 110316, 55661, 101121, 99114, 54092, 81257, 108001, 122761, 67847, 60674, 60575, 50384, 91744, 74657, 74310, 71084, 55597, 62595, 48641, 52470, 106268]),
  (3196069, [71490, 116239, 98648, 99299, 55094, 82963, 113104, 70693, 69133, 68075, 130221, 85163, 94759, 83538, 77617, 73609, 121695, 58655, 90613, 52006, 33881, 70337, 73819, 89901, 70788, 94713, 48426, 75753, 108068, 62433, 70165, 75844, 73516, 100371, 76978, 94382, 42436, 53038, 108102, 60504]),
  (3039478, [98290, 92258, 84132, 90740, 89467, 57617, 94331, 64043, 52094, 88689, 84615, 62184, 32149, 62405, 110090, 94491, 51682, 20546, 100825, 99521, 52490, 92555, 85221, 65865, 78855, 122335, 118741, 50892, 67487, 56384, 74762, 93039, 84108, 60432, 78762, 65003, 86035, 55691, 35821, 84831]),
  (2882392, [57485, 107258, 53744, 33403, 50232, 53581, 47989, 75377, 73202, 82600, 58836, 66045, 56457, 52862, 100322, 66786, 46330, 72649, 71924, 89511, 71082, 64856, 59538, 108630, 53891, 84984, 58769, 65511, 60128, 103556, 100812, 80285, 30585, 133233, 35054, 79576, 81816, 105382, 112309, 75802]),
  (2927146, [35825, 82231, 69675, 87490, 69149, 22424, 67202, 65164, 47123, 40512, 57210, 91027, 74031, 90665, 71730, 147625, 75632, 113744, 112268, 68202, 79313, 71925, 88686, 63860, 60652, 54587, 76527, 62162, 92220, 66625, 82313, 56534, 62826, 72467, 87389, 42967, 77127, 58307, 73470, 108260]),
  (3074424, [71962, 72528, 38901, 79164, 24412, 87712, 42043, 44617, 106783, 105322, 109026, 48579, 87072, 105386, 120593, 81335, 98415, 84794, 42177, 68864, 107189, 72825, 73788, 98843, 80399, 86697, 83965, 52826, 81622, 69889, 56263, 76902, 94045, 57350, 120960, 57282, 82294, 59172, 68786, 73642]),
  (2881809, [106034, 33098, 70128, 60605, 56321, 77977, 70662, 80929, 65802, 40656, 56442, 92497, 79054, 76395, 87394, 74112, 99886, 88868, 77179, 51541, 30667, 84396, 64584, 113953, 54686, 54032, 98493, 95546, 62095, 63180, 97481, 78564, 91282, 46319, 42432, 112277, 65061, 87748, 41749, 51684]),
  (2863824, [33286, 79315, 48275, 87877, 81022, 96114, 55557, 72171, 73273, 85143, 74070, 66647, 88420, 88930, 30639, 72226, 50208, 74463, 92454, 52011, 73209, 64241, 95452, 56906, 80724, 110220, 66276, 134019, 37479, 77921, 17900, 101470, 78390, 73886, 57762, 68941, 93253, 81074, 64162, 28438]),
  (3012074, [109998, 88109, 109574, 94262, 96474, 48141, 85410, 58896, 58175, 84034, 55792, 80646, 91545, 69821, 67458, 38422, 109287, 68945, 84071, 76174, 107201, 16096, 62726, 52460, 70771, 60826, 57262, 62317, 29945, 88244, 78818, 45092, 108086, 65464, 70025, 77240, 130108, 87048, 88706, 78405]),
  (2743993, [58474, 69046, 37319, 68411, 88480, 73947, 61266, 103974, 55582, 64927, 93953, 63960, 82467, 55693, 30553, 74289, 61637, 73270, 62231, 63749, 61591, 50405, 80084, 61907, 89637, 101645, 63419, 128844, 61235, 94836, 19253, 81882, 73056, 65853, 62707, 49608, 98283, 64565, 65922, 26033])
]
private def row5 : MatrixRow := [
  (3216484, [88480, 86550, 70907, 95627, 85473, 95663, 88544, 61611, 61827, 74981, 70908, 79558, 99930, 77916, 81210, 89700, 73706, 86106, 68363, 90151, 83926, 94157, 72029, 77168, 77543, 75212, 85989, 91637, 85013, 81394, 75932, 76914, 77245, 68926, 78642, 75740, 81667, 81656, 74865, 73618]),
  (3059405, [105756, 86866, 74729, 88032, 94863, 30706, 83472, 52237, 101012, 70955, 77848, 77387, 53586, 53942, 119540, 71141, 39513, 57640, 86278, 112994, 56420, 57193, 111075, 61041, 88071, 135691, 104031, 59055, 73222, 78568, 63063, 85980, 83318, 55680, 80050, 72565, 56958, 58949, 40743, 99235]),
  (3124035, [64293, 109612, 66367, 98256, 81183, 65519, 110587, 101307, 78760, 78290, 103463, 84557, 88912, 39128, 84479, 64277, 123113, 70891, 68714, 43544, 41218, 54877, 62242, 54049, 62149, 79120, 57693, 87517, 128191, 69625, 67076, 68802, 99150, 111177, 75237, 106306, 61689, 46650, 87877, 78138]),
  (2790559, [88871, 12167, 65315, 77562, 48705, 61358, 67607, 74269, 66708, 61406, 76226, 86342, 75103, 68851, 92084, 84553, 88545, 78284, 58979, 62664, 37186, 83825, 76398, 58053, 24554, 46187, 79933, 87894, 62869, 80193, 107213, 90503, 101439, 54138, 39509, 84211, 34888, 129898, 44811, 71258]),
  (3028801, [31649, 119715, 59373, 46030, 60088, 56835, 76575, 84751, 78559, 76378, 76130, 80884, 89593, 63917, 115492, 60526, 39053, 72223, 79156, 98498, 81580, 56340, 26471, 115904, 60343, 80495, 59143, 99489, 53976, 96854, 94762, 67994, 44033, 118875, 62876, 90150, 101715, 105622, 58046, 88708]),
  (3085518, [98874, 98084, 81249, 80494, 100150, 65856, 96334, 102345, 137216, 107462, 71152, 111952, 32483, 67475, 43444, 88142, 75487, 88444, 74525, 58635, 103949, 90531, 53508, 101060, 79578, 62202, 70498, 66592, 74079, 81680, 55011, 51304, 62475, 47370, 49156, 47383, 72676, 107198, 62690, 66775]),
  (2914116, [81297, 71309, 26291, 82958, 39724, 109986, 27132, 58356, 66523, 112679, 103492, 66234, 75788, 75040, 101506, 70951, 67216, 73118, 47115, 24254, 98454, 62347, 95996, 121803, 69192, 72821, 77035, 46750, 91383, 47747, 62527, 70387, 76619, 70263, 130892, 57074, 68878, 59771, 75782, 77426]),
  (3142969, [80722, 32322, 103985, 67667, 95472, 85251, 105106, 71518, 61489, 95674, 71573, 50543, 44098, 126766, 56557, 39209, 38019, 104752, 97554, 78277, 73510, 59737, 55847, 102290, 79495, 59159, 69859, 80592, 118751, 99928, 79101, 109316, 97569, 90752, 82533, 73560, 53696, 68765, 107786, 74169]),
  (2811502, [29046, 68683, 53531, 58804, 74965, 85474, 46601, 97984, 53486, 78734, 64881, 69259, 108237, 72717, 31328, 75394, 76853, 79571, 86803, 58031, 68041, 68255, 83165, 51777, 101931, 125339, 69511, 93966, 68318, 86060, 16387, 110613, 62931, 50287, 32769, 81843, 83001, 75884, 68031, 43011]),
  (2944701, [86692, 86289, 119121, 76139, 93530, 78738, 85220, 44028, 87625, 63875, 49923, 53216, 119212, 82589, 59937, 38724, 107488, 34381, 77908, 67532, 103055, 37748, 95645, 70798, 48300, 65989, 75273, 51722, 29233, 88087, 84896, 64033, 90922, 67027, 57736, 42708, 92567, 80878, 107505, 78412])
]
private def row6 : MatrixRow := [
  (3085567, [61819, 71104, 59149, 76324, 70827, 84714, 106965, 65290, 72077, 82870, 58550, 82276, 82658, 59451, 76200, 77213, 81682, 81254, 76082, 67129, 93598, 85499, 84933, 64358, 86215, 79211, 95541, 84698, 75401, 75633, 85056, 74559, 77693, 78275, 75223, 82213, 72098, 73794, 78858, 69077]),
  (3224723, [105627, 100355, 100305, 88046, 44227, 60369, 105969, 97005, 58139, 76107, 120898, 103738, 89579, 65175, 68851, 95275, 112032, 61376, 78914, 43298, 51490, 73261, 58454, 58315, 81920, 97077, 37231, 79056, 120574, 31353, 79939, 78415, 81062, 112830, 78456, 102229, 51868, 83072, 104485, 88351]),
  (2962288, [47362, 68724, 58992, 52789, 65204, 91353, 34891, 64704, 76472, 126136, 97733, 61973, 84004, 74843, 114180, 80333, 74823, 45341, 62324, 44696, 92362, 90545, 57511, 115053, 79084, 78316, 68345, 74873, 64513, 64978, 79506, 71833, 113411, 31214, 121733, 31349, 55250, 59323, 100061, 86151]),
  (2911614, [78729, 49002, 88672, 79663, 72070, 62613, 49749, 60762, 83439, 66374, 71422, 85068, 55518, 77786, 89246, 102733, 97099, 69310, 66718, 45753, 44184, 65799, 73822, 79284, 31745, 34911, 97902, 99946, 43903, 87301, 106192, 107925, 95876, 40257, 54609, 128479, 52916, 105202, 49514, 60121]),
  (2903585, [38635, 72124, 75163, 71830, 78850, 10671, 67363, 77352, 57685, 51783, 53744, 59726, 60409, 110208, 50429, 134746, 99911, 109213, 84585, 81905, 64742, 72491, 88856, 69852, 62921, 68572, 89337, 72675, 87919, 52806, 81352, 58584, 45350, 88559, 97249, 43356, 88221, 63718, 77138, 83555]),
  (3030946, [91551, 67218, 65580, 97617, 111156, 83704, 72198, 83618, 151725, 89807, 89048, 117663, 73262, 79552, 46583, 73602, 77298, 66170, 77888, 75680, 112791, 84811, 34547, 99665, 80899, 64200, 76136, 74775, 89117, 48853, 82048, 55095, 37665, 64362, 27860, 41468, 72028, 64656, 57200, 71850]),
  (3116176, [76031, 73375, 58676, 82669, 111660, 125783, 80134, 110951, 69214, 72305, 117104, 14034, 81633, 74798, 59607, 78832, 61324, 110552, 67325, 103313, 69167, 98725, 73766, 47940, 61311, 86076, 83861, 26026, 36592, 55345, 97250, 72289, 73510, 52559, 75971, 117051, 99847, 73840, 84521, 101209]),
  (3168675, [81654, 45700, 97021, 61162, 104498, 92486, 106492, 82518, 37056, 108597, 70054, 64889, 59898, 127855, 62488, 49619, 34516, 103612, 92824, 84100, 91693, 48008, 49259, 101610, 88357, 48803, 76750, 59298, 118337, 100521, 69480, 103983, 98969, 102616, 84982, 87668, 49316, 77241, 66695, 78050]),
  (2922522, [70716, 89386, 89919, 49082, 73497, 109352, 65930, 73280, 85439, 44736, 52061, 89609, 36314, 68660, 65429, 66800, 100125, 41797, 45335, 114673, 76104, 88572, 75001, 36080, 122184, 37370, 29030, 94363, 70163, 78206, 52894, 75096, 63541, 74361, 110314, 93260, 71446, 73004, 67478, 101915])
]
private def row7 : MatrixRow := [
  (3159420, [80491, 68686, 58855, 81141, 81773, 85352, 95743, 64413, 79981, 75588, 81173, 95581, 87929, 69304, 76557, 85764, 64219, 84482, 75148, 79477, 68204, 82646, 79911, 75845, 85025, 70639, 69839, 67973, 77061, 95785, 68887, 85521, 87329, 75516, 76597, 63038, 92639, 93799, 83636, 87873]),
  (3019788, [33220, 73828, 84182, 76056, 74047, 26972, 75637, 93493, 59931, 57817, 55020, 69714, 82906, 77164, 43566, 132072, 80673, 101058, 100109, 77542, 67923, 58567, 124631, 71849, 85606, 41809, 102544, 84455, 74180, 57970, 98852, 47033, 46305, 81215, 122802, 45692, 83576, 75928, 75118, 98726]),
  (3016049, [75624, 69968, 100201, 88620, 72992, 62929, 84628, 94901, 146241, 91717, 75562, 93274, 21004, 59095, 54538, 69429, 78101, 108774, 83108, 60949, 127496, 94829, 45823, 74447, 62766, 80757, 78450, 63384, 88440, 53203, 51131, 48808, 70993, 42052, 58170, 58381, 69526, 108995, 75759, 70984]),
  (2916767, [95094, 43016, 93993, 74039, 52624, 66377, 45298, 58271, 71629, 39428, 93786, 87475, 95559, 82034, 90998, 65145, 78985, 86764, 73236, 44475, 24717, 82579, 52347, 92954, 71799, 57402, 106313, 111543, 52689, 82028, 103720, 77470, 68897, 49887, 61026, 99599, 52341, 124199, 32223, 74808]),
  (3012199, [61847, 109202, 51548, 46669, 44073, 68422, 56643, 72256, 78944, 79221, 72661, 60494, 55066, 52123, 96935, 76812, 54082, 64405, 81255, 116734, 85392, 75185, 60204, 118088, 57621, 85473, 68917, 80098, 61631, 95679, 96588, 51931, 69588, 137977, 40430, 81701, 93648, 96109, 105571, 50976]),
  (2948101, [95181, 61461, 111306, 71009, 90877, 51487, 99508, 53170, 61533, 68453, 48569, 57258, 125325, 65122, 64160, 42081, 121043, 40130, 75822, 78167, 127446, 41523, 81563, 76579, 70310, 81853, 73288, 69358, 20085, 89653, 75042, 60477, 88095, 75013, 64455, 40679, 70405, 78366, 100691, 81558]),
  (2910399, [59028, 91069, 71637, 38260, 61081, 117131, 62203, 66414, 93196, 41775, 49188, 102880, 42708, 105075, 48764, 40526, 82769, 54769, 49731, 105797, 59734, 101975, 109563, 52254, 99430, 73083, 40732, 77083, 68271, 85762, 72302, 44711, 83703, 81464, 101705, 102797, 67158, 55461, 47729, 101481]),
  (3199501, [94144, 74798, 116418, 44723, 104823, 88284, 76700, 62135, 68372, 80536, 92082, 46470, 67869, 131708, 65208, 68230, 35329, 97596, 93138, 87425, 82469, 44164, 66299, 83365, 88171, 63434, 90479, 80994, 145208, 126677, 69780, 79195, 74100, 77237, 84609, 85067, 41386, 66321, 89115, 65443])
]
private def row8 : MatrixRow := [
  (3107147, [86340, 78032, 52370, 79150, 92509, 67022, 77101, 74887, 76724, 65958, 66699, 74679, 82461, 80945, 62799, 81957, 74670, 64798, 81185, 79699, 82116, 94022, 66069, 79749, 95423, 75736, 79054, 74141, 73958, 73497, 76386, 72514, 97925, 89341, 83021, 88055, 73316, 90410, 82842, 59587]),
  (2960173, [99087, 79241, 94107, 101044, 104135, 48880, 68399, 43371, 63791, 80814, 81450, 75758, 52900, 57087, 85717, 50823, 38148, 51600, 73117, 105810, 32444, 85524, 90896, 80778, 76595, 116964, 127189, 68685, 73528, 54511, 55989, 88310, 71505, 78180, 72359, 49788, 73480, 61106, 53895, 93168]),
  (3328336, [60578, 118446, 79639, 98832, 69607, 75205, 114996, 94040, 74307, 77867, 122550, 96656, 78423, 67586, 68605, 82219, 138998, 39622, 70327, 42113, 43704, 64465, 86627, 85029, 69389, 97318, 81166, 101980, 111566, 76960, 82493, 84279, 81360, 103252, 61722, 110164, 59653, 46954, 115537, 94102]),
  (3054833, [111814, 84031, 105593, 86911, 88080, 23492, 86686, 39851, 81677, 79468, 88717, 78422, 77159, 41026, 107192, 54855, 40410, 58638, 101552, 104494, 50587, 111896, 97514, 68853, 63841, 109628, 78938, 60548, 81247, 75602, 36337, 100385, 74638, 65803, 94666, 80999, 75561, 63344, 33582, 90796]),
  (2861771, [49916, 121687, 62818, 39577, 38495, 56416, 72319, 102282, 65820, 62459, 75293, 66208, 70719, 56804, 105078, 39977, 49494, 89287, 58973, 107941, 83451, 92326, 53410, 103391, 52289, 66644, 79888, 71993, 72145, 95482, 89681, 55594, 47533, 105891, 51039, 81278, 93799, 68534, 72888, 32952]),
  (3107316, [43684, 76982, 85179, 80003, 80938, 27704, 57825, 83969, 67444, 44420, 54897, 90616, 79697, 103709, 102923, 122072, 105526, 124889, 121463, 85242, 79123, 79308, 107981, 71650, 70728, 55151, 72203, 68439, 100457, 33154, 68278, 67087, 66035, 82960, 85029, 54797, 95268, 53661, 82085, 74740]),
  (2743453, [60486, 52550, 45974, 91790, 73412, 96153, 58335, 108020, 64746, 82670, 57884, 90403, 108435, 76054, 50092, 75537, 51474, 72807, 85096, 59626, 64624, 29523, 79700, 63266, 59730, 104653, 55536, 109630, 51891, 62622, 0, 82883, 57894, 67857, 68189, 89227, 90394, 54602, 56047, 33641])
]
private def row9 : MatrixRow := [
  (3060057, [68076, 63763, 54175, 92554, 98694, 67899, 73822, 74266, 76545, 75455, 61979, 74972, 86415, 62383, 68836, 70583, 72710, 77492, 75034, 86534, 82214, 87230, 68535, 75865, 98722, 66621, 71827, 72964, 77111, 81057, 83269, 78415, 89892, 83638, 80352, 84533, 62586, 81067, 86403, 65569]),
  (3146629, [83863, 99947, 74371, 101328, 65107, 59463, 97435, 87519, 89448, 59412, 117299, 75868, 80336, 53083, 67087, 55383, 118362, 70565, 88722, 36030, 26107, 65682, 69913, 71599, 65200, 69565, 58631, 84266, 128278, 56150, 48490, 98896, 67287, 112406, 82481, 103431, 66158, 71073, 118753, 101635]),
  (3313537, [68019, 142762, 86418, 91820, 67062, 69597, 110415, 100891, 68322, 79041, 110197, 100192, 100301, 82023, 68901, 73050, 121927, 63653, 70431, 45823, 33834, 84055, 73088, 69459, 82118, 109275, 70218, 74730, 122183, 58822, 78613, 72910, 97141, 106092, 69358, 97976, 45089, 79349, 95497, 72885]),
  (3038337, [90273, 38342, 78198, 74615, 66341, 81202, 66567, 64479, 60203, 49252, 87011, 83440, 70056, 91973, 113965, 80180, 107907, 69313, 58008, 89925, 67440, 72064, 121243, 100522, 43544, 47293, 76509, 93266, 71542, 56409, 105132, 101668, 103635, 42283, 39024, 102082, 49295, 120690, 50013, 53433]),
  (2996132, [70984, 92763, 47717, 24403, 45042, 88245, 74076, 75376, 75811, 70459, 49784, 77746, 67353, 44587, 101194, 70901, 52401, 81239, 78298, 106524, 69291, 59043, 46024, 119584, 56334, 99296, 66578, 82850, 76872, 70159, 113976, 62908, 63050, 133410, 29985, 65395, 105814, 101786, 104496, 74378]),
  (3149293, [94715, 64048, 105805, 35039, 95688, 100671, 114989, 86872, 48565, 117153, 75537, 67664, 67852, 120443, 66752, 58335, 51902, 92299, 110558, 85016, 85609, 47305, 58778, 101336, 84116, 42417, 80639, 75691, 119611, 98621, 71920, 98371, 74988, 81527, 80178, 72547, 42991, 46044, 65354, 61347])
]
private def row10 : MatrixRow := [
  (3087762, [83403, 66410, 56625, 84545, 79626, 79067, 95056, 69616, 63797, 96896, 65626, 68534, 92769, 73702, 87430, 82482, 66909, 80825, 76412, 64787, 81941, 88064, 77672, 57805, 87903, 73310, 73227, 84042, 81744, 86762, 84338, 70039, 57263, 81568, 70751, 77132, 76350, 82432, 79545, 81357]),
  (3064960, [96089, 61849, 89305, 83959, 102479, 50424, 70192, 39641, 71887, 91970, 57557, 102366, 62062, 57558, 102294, 71417, 60128, 40953, 100317, 112100, 49375, 98741, 67294, 60112, 69752, 138117, 126931, 37427, 78713, 76460, 40557, 93920, 81534, 66360, 86929, 83036, 67394, 55421, 68534, 93806]),
  (3054610, [83602, 75760, 95334, 102053, 101103, 53647, 87738, 105337, 148206, 99780, 82919, 107241, 40425, 49160, 51893, 82909, 57214, 77101, 62414, 45683, 118807, 97051, 64682, 100506, 84999, 62977, 66128, 64457, 88795, 57595, 62864, 66118, 54379, 38171, 42924, 73874, 80976, 90697, 70049, 59042]),
  (2989203, [58493, 70805, 59766, 58932, 38970, 113330, 24955, 60799, 64186, 107235, 101601, 63790, 96853, 49865, 98543, 96273, 86764, 62572, 69315, 34733, 104059, 73333, 71181, 118997, 88727, 75506, 78552, 43181, 93439, 63345, 82264, 58009, 100874, 38559, 126072, 58953, 61447, 69630, 79391, 85904]),
  (2906068, [71283, 87028, 82339, 42290, 79425, 117466, 51554, 69629, 79907, 50350, 42853, 103585, 30681, 99084, 71783, 47751, 98470, 58356, 57506, 81563, 75770, 106364, 93232, 25104, 102256, 66333, 32317, 85472, 80715, 80226, 84003, 55160, 71046, 86101, 95103, 76548, 72975, 54944, 45582, 93914])
]
private def row11 : MatrixRow := [
  (3148364, [72323, 63165, 66473, 68168, 84553, 66409, 85294, 83943, 72183, 75174, 90223, 91519, 77554, 76987, 77759, 72134, 75671, 68051, 72956, 69549, 82714, 90798, 82728, 69851, 94099, 66611, 81877, 71049, 73465, 99740, 90941, 88733, 77266, 73611, 89101, 68915, 91242, 93333, 84831, 67371]),
  (3012095, [29724, 74398, 88890, 82665, 92279, 27243, 60276, 71328, 78529, 48842, 54339, 63588, 70300, 76889, 82840, 141140, 102325, 116572, 113497, 70839, 71025, 70606, 89326, 56750, 53556, 37595, 85786, 88170, 101747, 69643, 97024, 50245, 69879, 83567, 108423, 44722, 96241, 39551, 70628, 81108]),
  (3126901, [96975, 64694, 96436, 92186, 86033, 83127, 72505, 103299, 119520, 115881, 99919, 95676, 63193, 57140, 29851, 61507, 84052, 71764, 70849, 95448, 118582, 95910, 73956, 76203, 49789, 67272, 86444, 105442, 113616, 63735, 83560, 48666, 46591, 54997, 42861, 44842, 68182, 76841, 68154, 81203]),
  (3115008, [110373, 90122, 131414, 115802, 65531, 71359, 86952, 56555, 54671, 60615, 60723, 48886, 103621, 74992, 67681, 48752, 115890, 74362, 66011, 71398, 123851, 37511, 76205, 80025, 88459, 83638, 65487, 59710, 32949, 91413, 72999, 71032, 86540, 82552, 77155, 62925, 117604, 80274, 63980, 84989])
]
private def row12 : MatrixRow := [
  (3055179, [101735, 77834, 59479, 80959, 71255, 74392, 64383, 76279, 72896, 69763, 60077, 89710, 102257, 81220, 58960, 84202, 58281, 66337, 77545, 82345, 71094, 80420, 72734, 71025, 82467, 65765, 80040, 74241, 90081, 70142, 83491, 68647, 79754, 78442, 76629, 82341, 78764, 79221, 87630, 72342]),
  (3087079, [108275, 100851, 83120, 101308, 96683, 65164, 61081, 66456, 74269, 84330, 79593, 96150, 49683, 60465, 114006, 78164, 47316, 57937, 77980, 96531, 27806, 73805, 77029, 73799, 87728, 111059, 131594, 59238, 61484, 91602, 58108, 104845, 75287, 80523, 69513, 30168, 56878, 52532, 53315, 111404]),
  (2885481, [50480, 120608, 57267, 53443, 59036, 56261, 66927, 62522, 56903, 65054, 73967, 85359, 64132, 48932, 112461, 65602, 23770, 87653, 80374, 79485, 83096, 79385, 48852, 100122, 27462, 79918, 41802, 66839, 61794, 108310, 101320, 63854, 50610, 120682, 53156, 79940, 84633, 109308, 77499, 76663])
]
private def row13 : MatrixRow := [
  (3166739, [84865, 78567, 70293, 76118, 65821, 62672, 84431, 77542, 88171, 66307, 75673, 70213, 87201, 89094, 74527, 77423, 60498, 64083, 68972, 70203, 91574, 95516, 76642, 70795, 86457, 76656, 89473, 91492, 76930, 78688, 82408, 93768, 84856, 78888, 92539, 73200, 94760, 82288, 85339, 71796]),
  (2826331, [82057, 31578, 83057, 82363, 55937, 66975, 74340, 57489, 76353, 42207, 67032, 49301, 48619, 77948, 113735, 65882, 97496, 97362, 62391, 46738, 31850, 79671, 66157, 86314, 70368, 53024, 91690, 110451, 68797, 74395, 114536, 85325, 79842, 29484, 44833, 95592, 57471, 98815, 48869, 59987])
]
private def row14 : MatrixRow := [
  (3230517, [77429, 78372, 69520, 80818, 78793, 71863, 78808, 97571, 68306, 88900, 63537, 78790, 87356, 83847, 92950, 79350, 70819, 81379, 70460, 79288, 84932, 93875, 97277, 66769, 85889, 67960, 88333, 87117, 75154, 82235, 81662, 79572, 80070, 74380, 72540, 86701, 90269, 82004, 98786, 76836])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private def certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private def cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private def packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 75881 (40 * (75881 * 75881))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 75881 (40 * (75881 * 75881)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private def packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 75881 (40 * (75881 * 75881))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 75881 (40 * (75881 * 75881)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private def packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 75881 (40 * (75881 * 75881))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 75881 (40 * (75881 * 75881)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x011eefe : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x011eefe : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x011eefe : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x011eefe : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x011eefe : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x011eefe : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 75881 40 certificate certificateShape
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

end Mask11EEFE

namespace Mask11EF7E

private def points : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 1. -/
private def E0 : List Nat := [1, 2, 3, 5, 8, 9, 10, 13, 14, 15]
private def I0 : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (4, 5), (6, 7), (7, 4), (8, 9), (10, 11), (11, 8), (12, 13)]
private def A0 : List (List Int) := [
  [], [102, 187], [1177, 1928, 782], [-2517, -4936, -1630],
  [], [-15, -328, -40], [9250, 9401, -5244, -7928], [3048, 846],
  [3411, 899, 4336], [-2, 565], [], [14, 294, 41],
  [609, -21], [46, 52], [52, -948, -168], [-3408, -6628, -2191],
  [-2139, -1331, -224], [3407, 765, 4185], [-1059, -1057, 547, 914], [5, -1, 36],
  [], [], [], [],
  [-3818, -7498, -2474], [-7, -8], [-182, -268, 202], [2305, 2405, -1412, -1864],
  [-1217, -812, -68], [-4535, -2586, 527, -2050], [], [],
  [], [2513, 506, 2976], [-14, -1208, 688], [2101, 593],
  [], [-8459, -4812, 984, -3815], [12, -612], [481, 261],
  [], [], [], [],
  [1374, 1484, -950, -1051], [-605, -403, -37], [-5794, -3240, 672, -2601], [16, -474],
  [-1008, 1475, -742], [-439, -53, -161], [], [],
  [], [], [], [-278, -691, 465],
  [15, -186], [1073, -1519, 851], [-2921, -1628, 380, -1300], [121, 799],
  [], [], [], [],
  [], [], [152, 102], [1855, 164, 678],
  [0, 64], [-100, -2], [], [],
  [], [], [], [],
  [], [], [], [104, 168],
  [], [], [], [],
  [], [], [], [],
  [905, -91, 432], [959, 1117, 588], [], [],
  [], [], [], [],
  [], [], [], [-23, -322, -54]]
private def B0 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [-21999, -9485, -16959, 7362], [12967, -5581, -7488, 13326, -4879, -20750], [],
  [], [], [], [],
  [], [], [], [6136, 6526, -3428, 4081, -26886],
  [-13681, -16044, 16951], [11035, -4595, -6845, 11640, -4933, -19287], [], [],
  [], [], [], [],
  [], [-11451, 21807, 779], [713, -21425, 16465], [13470, -12525, -16814],
  [-17721, 19367, -13654, -3794, 5587], [], [-13103, -15326, 16174], [13392, -5587, -7679, 13328, -3790, -18943],
  [], [], [], [],
  [-16356, 17898, -12569, -3487, 5142], [9325, -20323, -3697, 16414, 7011], [-27402, -933, 1289, 3040, -7045], [],
  [], [], [], [],
  [], [], [15224, -14279, -19016], [-16106, 17545, -12338, -3429, 5034],
  [7650, -19606, -2337, 15233, 8284], [], [12971, -5430, -7304, 13097, -3719, -18480], [],
  [], [], [], [],
  [], [-13479, 25697, 901], [6803, 6847, -3652, 4378, -28558], [-27368, 10199, 1740, 36, -4708],
  [-15873, 17273, -12227, -3394, 5002], [11194, -20615, -4652, 16518, 5717], [], [-13695, -16054, 16962],
  [9664, -4345, -6377, 10603, -6555, -21757], [], [5587, 5939, -3001, 3656, -24365], [-20517, -8257, -15807, 6643],
  [-20096, -16400], [16855, -15780, -21048], [-27233, 4814, 1577, 1509, -5904], [638, -20843, 16027],
  [], [], [], [],
  [-12928, 24623, 882], [5626, 6388, -3140, 3886, -25917], [-22078, -8815, -17038, 7108], [768, -22790, 17566],
  [6685, -20194, -1507, 15693, 9785], [-28287, 1208, 1372, 2513, -6364], [], [10559, -4695, -6754, 11340, -6034, -21727],
  [], [], [], [],
  [], [-17692, -14408], [5994, 6244, -3294, 3937, -25842], [-19367, -7778, -14977, 6256],
  [-25093, 9038, 1609, 138, -3858], [-18340, 19848, -14115, -3886, 5759], [9745, -20216, -3954, 16363, 6575], []]
private def w0 : List Nat := [45000, 75631, 83118, 81798, 80778, 80129, 106782, 85373, 79725, 74197, 0, 44995, 83903, 88947, 78341, 79152, 77535, 79357, 81373, 78423, 0, 0, 45000, 73942, 75537, 82547, 72930, 85528, 74593, 88046, 0, 0, 0, 44226, 86493, 78742, 76088, 65679, 78554, 93954, 0, 0, 0, 0, 44693, 81074, 80614, 79766, 79972, 81534, 0, 0, 0, 0, 0, 44960, 76125, 85205, 76831, 85015, 0, 0, 0, 0, 0, 0, 44997, 83151, 80914, 83557, 0, 0, 0, 0, 0, 0, 0, 45000, 79189, 71107, 0, 0, 0, 0, 0, 0, 0, 0, 44947, 78360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44993]
private def index0 : shiftIndexOk points E0 I0 1 = true := by decide
private def lengths0 : SevenPointCertificate.shiftCheck E0 A0 B0 w0 6 = true := by decide
private def fast0 : SevenPointCertificate.groupRows E0
    (SevenPointCertificate.resZ E0 A0 B0 w0) = true := by decide +kernel
private theorem dominant0 : (SevenPointCertificate.pairsList E0.length).all
    (SevenPointCertificate.shiftRow E0 A0 B0 w0) = true :=
  SevenPointCertificate.shiftRow_of_fast E0 A0 B0 w0 _ lengths0
    (SevenPointCertificate.fast_of_group _ _ fast0)

/-! Shift 2. -/
private def E1 : List Nat := [1, 2, 4, 6, 8, 9, 11, 13, 14]
private def I1 : List (Nat × Nat) := [(0, 2), (1, 3), (3, 0), (5, 6), (6, 4), (7, 5), (9, 10), (10, 8), (11, 9)]
private def A1 : List (List Int) := [
  [], [-72, 367], [], [1, 28],
  [], [8951, -9829, -10873], [12916, -17771, -3019, 3517], [159, -72],
  [13510, 11586, 17854, -20051], [], [], [],
  [-476, 501], [8983, -9892, -11072], [], [-15370, -6456, -1423],
  [12363, 10964, 16298, -18549], [692, 265], [], [],
  [-42, 203], [9825, -10805, -12016], [99, 232], [-629, 551],
  [10801, 9395, 14218, -16087], [12394, -17011, -2885, 3368], [-17223, -7215, -1540], [],
  [], [], [3302, -4323, -555, 693], [-53, 25],
  [4649, 3989, 6207, -6929], [-9468, 12201, -1607], [-356, -218], [-3, 348],
  [], [], [], [],
  [-22, 0], [10310, -14074, -2339, 2748], [-836, -489], [],
  [-9084, 11711, -1543], [], [], [],
  [], [], [751, 305, 54], [2, 512],
  [-10709, 13803, -1801], [], [], [],
  [], [], [], [],
  [-30, 78], [], [], [],
  [], [], [], [],
  [], [], [], [248, 370],
  [], [], [], [],
  [], [], [], [],
  []]
private def B1 : List (List Int) := [
  [], [], [10094, 10963, 639, -1287, 1800, 21841], [],
  [], [], [], [],
  [], [1974, -9940, 11212], [], [],
  [], [], [], [],
  [], [], [], [11602, 12300, 739, -1557, 1933, 24816],
  [], [], [], [],
  [], [], [], [6749, -12070, -7431, -14453, -13538],
  [17125, 6813, 5474], [-12041, 17632, -7790, 12887, 2631], [], [],
  [9329, 10193, 648, -1154, 1735, 20264], [], [], [],
  [-14793, 21585, -9437, 15767, 3046], [6907, -27498], [19134, 7623, 6046], [10896, 11807, 684, -1128, 1974, 23428],
  [], [], [], [],
  [], [-9916, -8250, 11414], [-15301, 22153, -9625, 15472, 3075], [6583, -11628, -7227, -13995, -13362],
  [], [2262, -10961, 12476], [], [],
  [], [], [1043, 410], [-27, 62],
  [-278, 17176, 12984], [7014, -13049, -7942, -15331, -14108], [-13384, -11109, 15367], [-11628, 16862, -7135, 12050, 2278],
  [], [], [11023, 11896, 836, -1443, 2039, 23816], [-229, 14200, 10736],
  [], [-96, 304], [-11839, 17411, -7696, 12796, 2740], [7952, -14705, -8927, -17329, -16132],
  [19546, 7782, 6208], [10470, 11084, 1275, -2228, 2086, 22850], [], [],
  [], [-245, 15360, 11599], [735, 360], [-13504, -11224, 15518],
  [6871, -27368], [8828, -16231, -9817, -18965, -17362], [], [2612, -13060, 14749],
  []]
private def w1 : List Nat := [45000, 108572, 84779, 88068, 68416, 90416, 94730, 104150, 68120, 0, 45000, 74578, 101492, 64749, 66682, 106001, 75859, 101445, 0, 0, 44997, 67636, 96957, 89705, 63519, 96860, 102411, 0, 0, 0, 43479, 79367, 83476, 72113, 86302, 92536, 0, 0, 0, 0, 44999, 90083, 93018, 74015, 69085, 0, 0, 0, 0, 0, 44965, 88945, 80519, 65056, 0, 0, 0, 0, 0, 0, 44998, 81723, 78141, 0, 0, 0, 0, 0, 0, 0, 45000, 100243, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index1 : shiftIndexOk points E1 I1 2 = true := by decide
private def lengths1 : SevenPointCertificate.shiftCheck E1 A1 B1 w1 6 = true := by decide
private def fast1 : SevenPointCertificate.groupRows E1
    (SevenPointCertificate.resZ E1 A1 B1 w1) = true := by decide +kernel
private theorem dominant1 : (SevenPointCertificate.pairsList E1.length).all
    (SevenPointCertificate.shiftRow E1 A1 B1 w1) = true :=
  SevenPointCertificate.shiftRow_of_fast E1 A1 B1 w1 _ lengths1
    (SevenPointCertificate.fast_of_group _ _ fast1)

/-! Shift 5. -/
private def E2 : List Nat := [1, 3, 4, 5, 6, 8, 9, 10, 11, 15]
private def I2 : List (Nat × Nat) := [(0, 5), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (8, 12), (9, 13), (12, 14)]
private def A2 : List (List Int) := [
  [201, 5], [], [1242, -3304], [69, -67],
  [-356, -477, 251], [-609, -687, -958], [370, 448, 112], [148, 325, 167],
  [-134, 256, 1855], [5486, -4357, -983], [], [-631, -23],
  [687, -67], [-236, 563], [877, 988, 1366], [26, -20],
  [-502, -647, 313], [197, -94, -369], [1644, -1378, 803, -7992], [-1135, 586],
  [], [], [], [-627, -719, -972],
  [340, 327, 178], [188, 262, -105], [230, -548], [1343, -1138, 654, -6579],
  [-27, 174, 408], [-1657, 903, 692], [], [],
  [], [-400, 83, 293], [566, 971, 519], [-431, -33, 264],
  [838, -691, 405, -4082], [-435, -49], [5955, -4733, -1078], [73, -9],
  [], [], [], [],
  [-120, 106, 1399], [1323, -1101, 635, -6498], [-315, 77, 181], [8091, -6428, -1464],
  [], [-284, 59], [], [],
  [], [], [], [179, 461, 233],
  [-107, 254, 1597], [-2688, 1356], [-1653, 903, 696], [],
  [], [], [], [],
  [], [], [97, 96, 143], [-105, 57, 42],
  [-631, -43], [], [], [],
  [], [], [], [],
  [], [-340, -174], [311, -55], [898, -2390],
  [], [], [], [],
  [], [], [], [],
  [], [-452, -50], [], [],
  [], [], [], [],
  [], [], [], [226, 288, 60]]
private def B2 : List (List Int) := [
  [], [], [-9603, 21953, 12869, 2152, -11336], [],
  [], [], [], [],
  [], [24716, 6755, 10217], [-9123, 20021, 11123, 1180, -11209], [],
  [], [], [], [],
  [], [], [], [-16603, -21563],
  [], [1305, -23303, 12868, 8386, 2164], [], [],
  [], [], [], [],
  [], [27983, -8414, 13241], [-6813, 5761, -21156, -17120], [-22652, 4596, -9357, 13522, -4304],
  [-19450, -6885, -16284, 13884], [], [], [-10902, 19522, 6944, -3890, -16156],
  [1605, -24722, 12796, 8254, 2725], [], [], [],
  [8018, -7926, -12233, 11023, 18029, -12841], [-5801, 24581, -15795], [-23041, 4712, -9436, 13695, -4275], [1405, -23094, 12143, 7797, 2530],
  [], [], [-10853, 19364, 6661, -4056, -16264], [],
  [], [], [-23556, 4792, -9728, 14056, -4479], [8089, -8132, -12586, 11114, 18745, -13258],
  [-6654, 5625, -20647, -16721], [], [-10935, 17684, 4183, -6189, -17440], [],
  [], [], [], [],
  [-5621, 23859, -15326], [-19748, 1289, -15772, 10829], [7267, -7222, -11207, 10034, 16422, -11663], [],
  [], [1328, -22951, 12338, 8056, 2244], [], [],
  [], [], [22633, -6858, 10610], [1954, 16876, 18971],
  [24651, 6666, 10289], [7210, -7191, -11132, 9918, 16483, -11686], [-6576, 5550, -20440, -16516], [-21186, 4309, -8727, 12619, -3979],
  [-20625, 423, -16690, 11910], [], [], [],
  [-26758, 7505], [-17904, -23302], [2199, 18961, 21351], [-17524, -6765, -14649, 12525],
  [7064, -7172, -11101, 9761, 16216, -11535], [-4725, 20040, -12870], [-23721, 4835, -9744, 14119, -4430], [1426, -24115, 13360, 8749, 2157],
  [], [], [], [],
  [], [-24477, 6875], [21767, -6586, 10217], [2088, 17969, 20208],
  [25999, 7174, 10641], [7951, -8009, -12270, 10929, 17700, -12694], [-6971, 5886, -21638, -17519], []]
private def w2 : List Nat := [44997, 83258, 75730, 78983, 75567, 75404, 78194, 86398, 81207, 79451, 0, 44979, 80709, 78823, 75449, 72966, 82075, 87563, 73365, 82885, 0, 0, 45000, 75723, 77587, 80902, 83134, 79758, 78978, 68337, 0, 0, 0, 44986, 82424, 78769, 76446, 83277, 80831, 87678, 0, 0, 0, 0, 44900, 78106, 79087, 76320, 84206, 88916, 0, 0, 0, 0, 0, 44984, 82334, 83612, 90318, 83219, 0, 0, 0, 0, 0, 0, 44997, 77698, 74980, 77967, 0, 0, 0, 0, 0, 0, 0, 44991, 77831, 76083, 0, 0, 0, 0, 0, 0, 0, 0, 45000, 77071, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44991]
private def index2 : shiftIndexOk points E2 I2 5 = true := by decide
private def lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 6 = true := by decide
private def fast2 : SevenPointCertificate.groupRows E2
    (SevenPointCertificate.resZ E2 A2 B2 w2) = true := by decide +kernel
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true :=
  SevenPointCertificate.shiftRow_of_fast E2 A2 B2 w2 _ lengths2
    (SevenPointCertificate.fast_of_group _ _ fast2)

/-! Shift 6. -/
private def E3 : List Nat := [2, 3, 4, 5, 8, 9, 10, 14, 20]
private def I3 : List (Nat × Nat) := [(1, 6), (2, 7), (3, 4), (4, 9), (6, 11), (7, 8), (8, 13), (11, 12), (14, 0)]
private def A3 : List (List Int) := [
  [-40, -79], [-3770, -1229], [125, -64], [-6568, 6745, -1282],
  [109, -9094], [-802, -275], [-5686, -2482, -3941], [-34, -22],
  [], [], [100, -152], [],
  [46, -173], [-567, -178], [-2038, 2092, -397], [-5762, -883, -1749, 315],
  [-8263, -3629, -5714], [65, -385], [], [],
  [119, 85], [17, -38], [-6884, 7092, -1324], [12, -46],
  [378, 736], [-4053, -813, -1246, 79], [-17, -538], [],
  [], [], [], [-3690, -636, -1163, 144],
  [434, 851], [6, 108], [90, -182], [-3393, -1105],
  [], [], [], [],
  [51, 25], [-8150, -3586, -5643], [157, 528], [],
  [-258, -148], [], [], [],
  [], [], [-4663, -860, -1416, 182], [-75, 195],
  [3, 10], [15, 326], [], [],
  [], [], [], [],
  [], [-14, -503], [122, -9596], [],
  [], [], [], [],
  [], [], [36, -188], [0, -2],
  [], [], [], [],
  [], [], [], [],
  [-54, -411]]
private def B3 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [-11481, -4360, 30519, 11943], [-24646, -3162, 5233, -3249, -17986], [], [],
  [], [], [], [],
  [], [5472, -27762], [-18816, 17560], [-20221, -2464, 4256, -2771, -14597],
  [], [], [], [],
  [], [], [-15635, 13994, -22432], [4358, -22221],
  [-8911, -3249, 23534, 9246], [-22122, 10691, -2888, -10141, 12378], [], [-18725, 17430],
  [-24073, -2529, 5325, -3359, -17489], [], [], [-10177, -3418, -24046],
  [-22268, 10312, -2878, -8986, 11677], [-16405, 14520, -18804, 2452], [-13422, 12054, -18791], [],
  [], [], [], [],
  [8806, 16651], [-7613, -2704, 19908, 7809], [-20789, 10051, -2594, -9772, 11774], [-17939, 15893, -20477, 2621],
  [], [-20347, -2254, 3854, -3287, -14495], [], [],
  [], [], [9895, 18824], [-9804, 22421],
  [6373, -23391, -12205], [-14054, 12481, -16019, 2030], [-10367, -4082, 27715, 10844], [-21151, 9852, -2540, -9152, 11474],
  [], [-25568, -3177, 5507, -3375, -18635], [], [-8260, 18971],
  [6611, -23584, -12314], [-10399, -3528, -24214], [-15005, 13449, -21267], [-20941, 10121, -2860, -9488, 11633],
  [-13866, 12349, -16019, 2133], [], [], [],
  [], [], [], [],
  [], [], [-11690, -3912, -27767], [6888, -25140, -13114],
  []]
private def w3 : List Nat := [44999, 70269, 86879, 89846, 74484, 93834, 94684, 98593, 58756, 0, 44998, 87308, 83531, 78004, 80861, 88199, 76717, 79958, 0, 0, 44998, 76595, 81099, 69969, 83129, 83721, 72811, 0, 0, 0, 45000, 86506, 73383, 89297, 77082, 84688, 0, 0, 0, 0, 44999, 81700, 69490, 81275, 102254, 0, 0, 0, 0, 0, 43772, 81683, 89701, 119994, 0, 0, 0, 0, 0, 0, 45000, 67347, 69245, 0, 0, 0, 0, 0, 0, 0, 44998, 77427, 0, 0, 0, 0, 0, 0, 0, 0, 44990]
private def index3 : shiftIndexOk points E3 I3 6 = true := by decide
private def lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 5 = true := by decide
private def fast3 : SevenPointCertificate.groupRows E3
    (SevenPointCertificate.resZ E3 A3 B3 w3) = true := by decide +kernel
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true :=
  SevenPointCertificate.shiftRow_of_fast E3 A3 B3 w3 _ lengths3
    (SevenPointCertificate.fast_of_group _ _ fast3)

/-! Shift 7. -/
private def E4 : List Nat := [1, 2, 3, 4, 6, 8, 9, 13, 14, 20]
private def I4 : List (Nat × Nat) := [(0, 6), (1, 7), (2, 4), (3, 5), (5, 10), (6, 8), (7, 9), (10, 12), (11, 13), (14, 1)]
private def A4 : List (List Int) := [
  [-168, -136], [229, -76, 399], [3974, 2215, -1215], [-297, -232],
  [-27, -3, -28], [9688, -1852, -3502], [-68, 202, 195], [-25, 398],
  [311, -279, 3010], [92, -371], [], [4564, 2462, -1171],
  [-225, -176], [-62, -343, -328], [-1209, -3204, -2616], [-1299, 3840, 3643],
  [-72, -10], [281, -315, 3051], [64, 66, 183], [241, -62],
  [], [], [-26, -184, -199], [-386, -231],
  [3605, -679, -1322], [-269, -40], [-161, 15, -116], [-118, 784, 6],
  [-467, 14302, -19834, -2925], [-19, -42], [], [],
  [], [34, 8, 70], [-1030, 3050, 2915], [-90, 2, -93],
  [-4675, -12480, -9487], [-589, 16423, -22793, -3351], [-42, -174], [],
  [], [], [], [],
  [19, 916, -1257, -197], [-52, 867], [303, -417, 3587], [],
  [487, 176], [-74, -470, -455], [], [],
  [], [], [], [-77, 691, -91],
  [42, 2490, -3415, -517], [], [-83, -46], [254, -123, 421],
  [], [], [], [],
  [], [], [103, 192], [-246, -120],
  [], [7049, 3877, -2045], [], [],
  [], [], [], [],
  [], [0, -41], [-79, 18], [-4334, -11585, -8770],
  [], [], [], [],
  [], [], [], [],
  [-173, -56], [13626, -2574, -4978], [], [],
  [], [], [], [],
  [], [], [], [-13, 65]]
private def B4 : List (List Int) := [
  [], [], [], [-8965, -6002, 7906, -25685, -2787],
  [], [], [], [],
  [], [15715, -8604, 7418, 17614], [-6162, 12540, -2440, 22543, -10620], [],
  [], [], [], [],
  [], [], [], [-7264, 15238, 13891, 14774, -1029],
  [-9547, -3390, 8066, -24396, -1287], [-5734, 13447, -1034, 21039, -8873], [], [],
  [], [], [], [],
  [], [14735, -23968, 5338, 885], [], [-8181, -7429, 6882, -24069, -3379],
  [-6413, 12686, -2782, 23322, -11153], [], [], [],
  [], [], [], [24848, 16342, -4223, -4163],
  [25041, 10504, -4150, 1476, -3007], [24302, 15993, -4001, -3942], [14331, -23379, 5156, 878], [-7361, 15313, 14161, 14670, -903],
  [], [], [-9139, -4816, 7689, -24886, -2046], [],
  [], [-4042, -7463, 26039, 3339], [-7965, 16694, 15307, 16273, -1037], [19060, -10445, 9014, 21412],
  [25869, 10955, -4012, 1561, -3132], [21619, 14220, -3657, -3590], [-7281, -10379, 6448, -24788, -5060], [],
  [], [], [], [25976, -8810],
  [14924, -24825, 5705, 1079], [-7770, 16513, 15253, 15900, -995], [16353, -8949, 7751, 18345], [25608, 10759, -3995, 1631, -2979],
  [], [-5671, 14238, -374, 20679, -8196], [], [],
  [], [-15504, -21656], [-19214, -6579, 18254], [-4284, -7267, 26915, 3255],
  [1116, 2463], [-12236, -17078], [-7801, 16361, 14947, 16032, -967], [25249, 10779, -4008, 1420, -3158],
  [21407, 14099, -3596, -3579], [], [], [],
  [27180, -9197], [-18665, -6375, 17716], [-4191, -7304, 26073, 3222], [1116, 2460],
  [13895, -22884, 5137, 892], [15102, -8267, 7114, 16891], [25674, 10610, -4256, 1654, -2930], [-6533, 13144, -2683, 23757, -11255],
  [], [], [], [],
  [], [], [], [],
  [], [-20531, -7057, 19671], [-4423, -7612, 27425, 3353], []]
private def w4 : List Nat := [44997, 78881, 80664, 77672, 81706, 72405, 76358, 82708, 78369, 85679, 0, 43585, 83187, 81976, 75174, 67907, 79024, 79214, 84852, 85133, 0, 0, 44995, 76084, 80273, 79118, 82789, 119601, 51607, 78956, 0, 0, 0, 44999, 83793, 85203, 66667, 57887, 119633, 74017, 0, 0, 0, 0, 44875, 77843, 79875, 79504, 82789, 81916, 0, 0, 0, 0, 0, 44974, 82601, 80912, 88382, 82368, 0, 0, 0, 0, 0, 0, 44997, 85856, 79941, 81085, 0, 0, 0, 0, 0, 0, 0, 44999, 74313, 65590, 0, 0, 0, 0, 0, 0, 0, 0, 44998, 67101, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44999]
private def index4 : shiftIndexOk points E4 I4 7 = true := by decide
private def lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 5 = true := by decide
private def fast4 : SevenPointCertificate.groupRows E4
    (SevenPointCertificate.resZ E4 A4 B4 w4) = true := by decide +kernel
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true :=
  SevenPointCertificate.shiftRow_of_fast E4 A4 B4 w4 _ lengths4
    (SevenPointCertificate.fast_of_group _ _ fast4)

/-! Shift 8. -/
private def E5 : List Nat := [1, 2, 3, 5, 6, 8, 13, 20]
private def I5 : List (Nat × Nat) := [(0, 7), (1, 4), (2, 5), (4, 10), (5, 11), (6, 9), (10, 13), (14, 2)]
private def A5 : List (List Int) := [
  [], [-4379, -7109], [-69, -17], [-278, 221],
  [-4155, 624], [543, -647], [-684, -716], [856, 836],
  [], [118, 8], [5, -1380], [-2801, 419],
  [8440, 14466, 4713], [], [-5225, 11500], [],
  [], [], [3449, 5367], [12697, 21758, 7085],
  [579, -659], [-220, 168], [-395, -289, 1000], [],
  [], [], [], [-2785, 6296],
  [-72, -58, 333], [], [], [10, -74],
  [], [], [], [],
  [], [471, 488], [], [8273, 13006],
  [], [], [], [],
  [], [-137, -85, 380], [], [-5221, -8485],
  [], [], [], [],
  [], [], [315, 299], [15618, 26768, 8719],
  [], [], [], [],
  [], [], [], []]
private def B5 : List (List Int) := [
  [], [], [], [],
  [], [], [], [-24760, -170],
  [-23336, -20819, -13871], [], [], [],
  [], [], [], [-17367, -21157, 16485, 3981],
  [-14194, 6163, 21808], [-15916, -14237, -9530], [], [],
  [], [], [], [-1887, -14943, 5063, 22328],
  [-19448, -22828], [-1744, -14191, 4842, 20917], [-14893, -18267, 14210, 3427], [],
  [], [-14238, 6120, 21783], [], [-3, 8],
  [5303, 15048, -17879], [-19007, -22343], [-1741, -14024, 4772, 20812], [-14126, -12601, -8394],
  [], [], [], [-2161, 630],
  [-17180, -20999, 16334, 3945], [-19757, -137], [7243, 21001, -24878], [],
  [-16018, 6781, 24345], [], [], [],
  [2831, 30243], [-1876, 539], [8, -65], [-1940, -15132, 5122, 22475],
  [-17325, -21155, 16451, 3973], [4980, 15215, -17844], [], [],
  [], [], [], [],
  [], [], [2439, 26207], []]
private def w5 : List Nat := [45000, 57994, 84247, 75025, 90405, 69038, 73817, 89273, 0, 44999, 92562, 86328, 61840, 100482, 111831, 68158, 0, 0, 42963, 47299, 87179, 64373, 119936, 82448, 0, 0, 0, 42629, 98553, 84266, 81794, 119998, 0, 0, 0, 0, 45000, 75214, 68294, 107865, 0, 0, 0, 0, 0, 44989, 91264, 115037, 0, 0, 0, 0, 0, 0, 44990, 33537, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index5 : shiftIndexOk points E5 I5 8 = true := by decide
private def lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 4 = true := by decide
private def fast5 : SevenPointCertificate.groupRows E5
    (SevenPointCertificate.resZ E5 A5 B5 w5) = true := by decide +kernel
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true :=
  SevenPointCertificate.shiftRow_of_fast E5 A5 B5 w5 _ lengths5
    (SevenPointCertificate.fast_of_group _ _ fast5)

/-! Shift 9. -/
private def E6 : List Nat := [1, 2, 4, 5, 6, 9, 11, 16, 20]
private def I6 : List (Nat × Nat) := [(0, 4), (1, 5), (3, 6), (4, 11), (5, 8), (7, 10), (9, 12), (13, 14), (14, 3)]
private def A6 : List (List Int) := [
  [-42, 9], [-617, -349], [-110, -163], [-10971, -2266, 13875],
  [49, -7, -50], [1026, 1540], [800, -102], [63, 7],
  [-60, -116], [], [-94, 105], [-4089, 4047],
  [-604, -180, 179], [-43, 198], [-15158, -3149, 19197], [-180, 111],
  [], [-507, 1443, 1221], [], [],
  [-247, -150], [], [437, 645], [-202, 991],
  [1042, 1721, 2713], [-11651, -5687, 16457], [], [],
  [], [], [517, 846, 1293], [133, -66],
  [], [], [44, 57], [-141, -208],
  [], [], [], [],
  [118, 5], [-41, -69, -36], [200, -13], [-211, 586, 500],
  [-3907, 3802], [], [], [],
  [], [], [-333, 811], [-9946, -5042, 13283],
  [], [-163, -41], [], [],
  [], [], [], [],
  [-163, 402, 359], [-302, 142], [-6775, -1393, 8560], [],
  [], [], [], [],
  [], [], [-125, -15, 72], [410, -205],
  [], [], [], [],
  [], [], [], [],
  [-1889, -887, 2674]]
private def B6 : List (List Int) := [
  [], [], [3587, -2435, -27012], [],
  [], [], [], [-5417, 5993, -6113, -28343],
  [-46, -21875, -13230], [17326, -409, -25910], [], [],
  [], [], [], [],
  [23479, 9941, 13034], [-22713, -4308, 4849, -11756], [], [3747, -2722, -28866],
  [], [], [], [],
  [], [], [9370, -25900, -3926, -2865], [9398, -25877, -3951, -3488],
  [6124, 12074], [148, -27396, -16395], [], [],
  [17353, -604, -25952], [], [], [-5191, 5834, -6119, -27120],
  [-3590, -5512, -28804, -4551], [9584, -26419, -4022, -3336], [-25086, -4726, 5308, -13045], [14236, -239, -21306],
  [], [3180, -2222, -24176], [], [],
  [24490, 10257, 13520], [6237, 12315], [-26123, -4961, 5671, -13421], [-3842, -5898, -29903, -4631],
  [], [], [], [],
  [], [-14543, 19351, 972], [-4797, 5386, -5587, -24964], [-15659, 20870, 1013],
  [8253, -16397], [-77, -21271, -12917], [-2972, -4578, -25849, -4275], [-22746, -4303, 4933, -11649],
  [], [], [], [],
  [], [], [22947, 9635, 12685], [-4768, 5427, -5768, -24923],
  [7528, -15008], [-3780, -5827, -28745, -4355], [], [],
  [], [], [], [],
  [], [], [-18375, 24432, 1269], [8745, -24052, -3675, -3368],
  []]
private def w6 : List Nat := [44999, 71390, 82575, 64812, 75316, 110300, 84645, 74701, 87321, 0, 44998, 75610, 110813, 79140, 43623, 85908, 79001, 84999, 0, 0, 44995, 69032, 77469, 71688, 102580, 98052, 80888, 0, 0, 0, 44866, 87164, 71250, 89034, 80983, 78300, 0, 0, 0, 0, 44998, 90022, 84185, 84636, 74126, 0, 0, 0, 0, 0, 44961, 70162, 105904, 90652, 0, 0, 0, 0, 0, 0, 44982, 75319, 67134, 0, 0, 0, 0, 0, 0, 0, 44997, 85997, 0, 0, 0, 0, 0, 0, 0, 0, 44422]
private def index6 : shiftIndexOk points E6 I6 9 = true := by decide
private def lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 4 = true := by decide
private def fast6 : SevenPointCertificate.groupRows E6
    (SevenPointCertificate.resZ E6 A6 B6 w6) = true := by decide +kernel
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true :=
  SevenPointCertificate.shiftRow_of_fast E6 A6 B6 w6 _ lengths6
    (SevenPointCertificate.fast_of_group _ _ fast6)

/-! Shift 10. -/
private def E7 : List Nat := [1, 3, 4, 5, 6, 10, 16, 20]
private def I7 : List (Nat × Nat) := [(0, 9), (2, 10), (3, 11), (4, 12), (5, 13), (8, 14), (13, 0), (14, 4)]
private def A7 : List (List Int) := [
  [85, 253], [], [-2642, 17442], [],
  [-80, 45], [-13335, -18856, -26951], [], [-233, 434],
  [], [-695, -4785, -5966], [351, 869], [],
  [16205, 5372], [], [], [],
  [], [], [], [12048, 4011],
  [70, 254], [], [16521, 3752, -13711], [],
  [], [], [], [],
  [-6412, -9058, -12989], [15914, 3333, -13364], [-102, 140], [-1347, 8931],
  [], [], [], [],
  [], [], [], [-1002, -7002, -8706],
  [], [], [], [],
  [], [], [-1149, -7936, -9871], [-5, -23],
  [], [], [], [],
  [], [], [-31, 0], [-5116, -7235, -10425],
  [], [], [], [],
  [], [], [], [2047, 684, -1599]]
private def B7 : List (List Int) := [
  [], [], [-6960, 26647], [],
  [], [], [-26633, 712, 9234, -4652], [-16858, -320, 8420],
  [-7319, 28101], [], [], [],
  [], [], [-24851, 476], [28277, -490],
  [], [-15556, 6330], [], [],
  [], [], [], [-14283, -7226, 22296, 14392],
  [-15877, -7934, 24647, 16027], [-6999, 32817], [-17869, -359, 8910], [],
  [], [], [], [-25354, 701, 8812, -4484],
  [260, 228], [25238, -471], [-7048, 33065], [-13720, 5585],
  [], [], [], [263, -22710, -4864],
  [], [-28252, 542], [320, -29611, -6355], [189, 175],
  [-13538, -6418, 20572, 13767], [], [], [],
  [], [], [], [281, -25438, -5436],
  [-26076, 685, 9080, -4552], [-15823, -294, 7925], [], [],
  [], [], [], [],
  [], [-25438, 716, 8846, -4540], [-11153, -5368, 17054, 11351], []]
private def w7 : List Nat := [44996, 77838, 66514, 61031, 119993, 57012, 79163, 102227, 0, 42049, 105853, 63702, 73567, 80076, 89110, 80008, 0, 0, 45000, 91996, 62847, 74135, 96248, 71976, 0, 0, 0, 45000, 94434, 97847, 86161, 78867, 0, 0, 0, 0, 45000, 78139, 80820, 86733, 0, 0, 0, 0, 0, 45000, 96249, 82676, 0, 0, 0, 0, 0, 0, 44999, 81994, 0, 0, 0, 0, 0, 0, 0, 44638]
private def index7 : shiftIndexOk points E7 I7 10 = true := by decide
private def lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 4 = true := by decide
private def fast7 : SevenPointCertificate.groupRows E7
    (SevenPointCertificate.resZ E7 A7 B7 w7) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7
    (SevenPointCertificate.fast_of_group _ _ fast7)

/-! Shift 11. -/
private def E8 : List Nat := [2, 3, 4, 5, 9, 14, 15, 16, 20]
private def I8 : List (Nat × Nat) := [(1, 10), (2, 11), (3, 8), (4, 13), (7, 12), (11, 14), (12, 0), (13, 1), (14, 5)]
private def A8 : List (List Int) := [
  [122, 224, -140], [-5743, 179, -17932], [105, 668], [-2278, -2900, -5542],
  [145, -55], [75, -43], [], [-4606, -4180, -4094],
  [], [], [-20, -198], [],
  [68, 3], [-2051, -2500, -4946], [], [-5932, -5256, -5016],
  [324, -10330, 3345], [-10, -250], [], [],
  [], [225, -241], [92, 16], [280, 486],
  [332, -10917, 3541], [-257, -621], [-410, 491], [],
  [], [], [144, -24], [],
  [145, -4871, 1582], [-66, 64], [], [-4787, 140, -15006],
  [], [], [], [],
  [-215, -412], [-7027, -6290, -6085], [-234, 288], [-117, 585],
  [-196, 1010, -506], [], [], [],
  [], [], [-132, 232], [25, 1124, -604],
  [-2983, 96, -9291], [130, -139], [], [],
  [], [], [], [],
  [], [-178, 78], [157, -26], [],
  [], [], [], [],
  [], [], [-1055, -1213, -2659], [44, -8],
  [], [], [], [],
  [], [], [], [],
  [-114, -213]]
private def B8 : List (List Int) := [
  [], [], [], [],
  [], [], [28422, 5058, 8644, 920], [-24040, -2318, 4210, -5634, 9825],
  [-18423, 7657, 18278, 10113], [3172, 18970, -7874, -14720], [], [],
  [], [], [], [-14993, 16657],
  [25197, 4533, 7788, 762], [13970, 17209], [], [3898, 23401, -9764, -18136],
  [], [], [], [],
  [-13472, 22500], [-17427, 19328], [22945, -15724, 13483], [12851, 15859],
  [-18793, 7622, 18687, 10363], [-16620, -13335, -10643], [], [3643, 21769, -9074, -16921],
  [], [], [], [-15847, 19152, -15096],
  [-17726, 7151, 17471, 9797], [-19963, -16001, -12754], [1561, 31355, -1227], [],
  [], [], [], [],
  [-12423, 20730], [25046, 4400, 7518, 627], [-23297, -2370, 4028, -5804, 9262], [-17379, 20990, -16528],
  [16198, -11018, 9501], [1282, 25421, -963], [], [],
  [], [], [], [],
  [], [-15006, 18123, -14249], [-23758, -2423, 4034, -5917, 9434], [-19488, -15600, -12456],
  [], [], [], [],
  [], [], [-25605, -2489, 4438, -6472, 10474], [27493, 4889, 8500, 744],
  [-17160, 6923, 16906, 9484], [3550, 21153, -8829, -16376], [], [],
  [], [], [], [],
  [], [-27187, -2723, 4505, -6976, 10968], [1553, 30683, -1193], [19169, -13215, 11290],
  []]
private def w8 : List Nat := [44994, 69840, 119976, 96949, 81669, 84820, 74552, 80761, 78280, 0, 44997, 70647, 76606, 77391, 85796, 90486, 78265, 95430, 0, 0, 45000, 91627, 70645, 69194, 79020, 86113, 72203, 0, 0, 0, 44998, 77209, 94984, 82165, 78345, 65303, 0, 0, 0, 0, 44989, 81260, 84462, 77351, 90730, 0, 0, 0, 0, 0, 44996, 81002, 79329, 73207, 0, 0, 0, 0, 0, 0, 45000, 79687, 72733, 0, 0, 0, 0, 0, 0, 0, 44515, 86521, 0, 0, 0, 0, 0, 0, 0, 0, 44996]
private def index8 : shiftIndexOk points E8 I8 11 = true := by decide
private def lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 5 = true := by decide
private def fast8 : SevenPointCertificate.groupRows E8
    (SevenPointCertificate.resZ E8 A8 B8 w8) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8
    (SevenPointCertificate.fast_of_group _ _ fast8)

/-! Shift 12. -/
private def E9 : List Nat := [1, 2, 3, 4, 8, 9, 13, 15, 16]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (2, 8), (3, 9), (6, 12), (7, 13), (10, 14), (12, 1), (13, 2)]
private def A9 : List (List Int) := [
  [69, 131], [-529, -436, -782], [-9751, -7725, -3312], [228, 671],
  [], [-8330, 7757, -5873], [], [-192, 177],
  [23074, 5695, 9863], [], [-3002, -2094, -1141], [165, 510],
  [-117, 189], [-7642, 7137, -5401], [21125, 3552, 111], [],
  [5519, 1341, 2399], [-20, 82], [], [],
  [226, 19], [-240, -355], [15549, 2605, 75], [-4280, -16, 1625],
  [117, -417], [-103, 341], [1651, 1729], [],
  [], [], [-497, -386, -726], [-6706, -385, 2638],
  [], [-1124, -5875], [1987, 2061], [],
  [], [], [], [],
  [102, -196], [-834, -4317], [106, -90], [],
  [63, -7], [], [], [],
  [], [], [], [21970, 5449, 9351],
  [-178, 285], [], [], [],
  [], [], [], [],
  [], [-1351, -1077, -1973], [-9385, -7240, -3268], [],
  [], [], [], [],
  [], [], [-4674, 4319, -3270], [5085, 844, 24],
  [], [], [], [],
  [], [], [], [],
  [-3287, -126, 1339]]
private def B9 : List (List Int) := [
  [], [], [], [26792, 211, 4144],
  [], [], [], [11994, 1579, -22240, -2240],
  [19344, -7408], [3897, -212, 18644, -15955, -8214], [], [],
  [], [], [], [],
  [-18975, -7681, -2083, -17182, 2742], [12794, 1693, -23703, -2496], [29143, 260, 4635], [4688, -190, 20398, -17532, -8818],
  [], [], [], [],
  [], [404, 22916, 15666], [-20250, -8223, -2190, -18348, 2915], [],
  [29166, 213, 4231], [3895, -264, 19745, -16968, -9240], [], [],
  [], [], [-29435, -478], [314, 23489, 16123],
  [3172, 25656, 5344], [-18015, -1190], [-18403, -17999, -4863], [-27270, -8557],
  [], [], [], [],
  [], [5868, 6767], [2988, 23981, 5048], [-21445, -1416],
  [-19275, -18698, -5257], [4612, -243, 21595, -18576, -9800], [], [],
  [], [], [-23310, -9315, -2627, -21100, 3431], [13076, 1672, -24279, -2926],
  [22100, -8463], [-27086, -397], [-21523, -20835, -5926], [-24641, -7729],
  [], [], [], [],
  [], [], [], [-18728, -7440, -2158, -16950, 2755],
  [13076, 1787, -24394, -2757], [3281, 26568, 5495], [], [],
  [], [], [], [],
  [407, 22451, 15313], [-19188, -7587, -2239, -17438, 2728], [5038, 5779], [4180, -252, 20411, -17517, -9263],
  []]
private def w9 : List Nat := [44998, 85702, 68169, 83222, 85157, 107784, 65299, 87696, 65438, 0, 44263, 78823, 76567, 96775, 66578, 81409, 81789, 83267, 0, 0, 44997, 81070, 73256, 95856, 91988, 81456, 78332, 0, 0, 0, 44952, 76551, 82561, 81519, 76257, 79410, 0, 0, 0, 0, 44997, 72593, 73375, 84717, 83064, 0, 0, 0, 0, 0, 45000, 56661, 81152, 82885, 0, 0, 0, 0, 0, 0, 45000, 82314, 109500, 0, 0, 0, 0, 0, 0, 0, 42440, 77329, 0, 0, 0, 0, 0, 0, 0, 0, 44369]
private def index9 : shiftIndexOk points E9 I9 12 = true := by decide
private def lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private def fast9 : SevenPointCertificate.groupRows E9
    (SevenPointCertificate.resZ E9 A9 B9 w9) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9
    (SevenPointCertificate.fast_of_group _ _ fast9)

/-! Shift 13. -/
private def E10 : List Nat := [1, 2, 3, 8, 15, 16, 20]
private def I10 : List (Nat × Nat) := [(0, 11), (1, 8), (2, 9), (6, 13), (12, 2), (13, 3), (14, 6)]
private def A10 : List (List Int) := [
  [], [-3341, 913], [100, 276], [],
  [], [-12167, -5084], [], [],
  [6, -88], [], [-190, -146], [-8667, -3623],
  [1, -6], [], [], [],
  [], [-6123, 4168], [12, -5], [],
  [-21544, -4298], [], [], [],
  [-730, 253], [-14183, -2848], [], [-1387, 379],
  [], [], [], [],
  [-83, 23], [-4533, 3085], [], [],
  [], [], [], [],
  [], [-1725, 317], [], [],
  [], [], [], [],
  []]
private def B10 : List (List Int) := [
  [], [], [], [],
  [16211, -20207], [], [15478, -23692], [-20691, 18731, 2672],
  [], [], [], [9548, -19951, -18285],
  [18835, -23398], [5254, 25097], [], [-21056, 19067, 2697],
  [], [], [3527, -23552, -1989], [10290, -21604, -19709],
  [], [5496, 26248], [17538, -26844], [-6552, 25128],
  [], [], [], [4043, -27057, -2292],
  [], [], [], [9290, -19404, -17727],
  [], [], [], [],
  [], [], [4350, -28663, -2413], [-18368, 16619, 2486],
  [], [], [], [],
  [], [], [-6083, 23332], [],
  []]
private def w10 : List Nat := [45000, 80092, 119995, 84041, 86444, 111305, 79956, 0, 44999, 79291, 68587, 74410, 74888, 87126, 0, 0, 45000, 83539, 91444, 71946, 95868, 0, 0, 0, 44969, 70682, 77684, 82210, 0, 0, 0, 0, 44998, 87508, 90930, 0, 0, 0, 0, 0, 45000, 119845, 0, 0, 0, 0, 0, 0, 45000]
private def index10 : shiftIndexOk points E10 I10 13 = true := by decide
private def lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 3 = true := by decide
private def fast10 : SevenPointCertificate.groupRows E10
    (SevenPointCertificate.resZ E10 A10 B10 w10) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10
    (SevenPointCertificate.fast_of_group _ _ fast10)

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 4, 6, 11, 15, 20]
private def I11 : List (Nat × Nat) := [(0, 8), (1, 9), (3, 10), (5, 12), (9, 14), (12, 3), (14, 7)]
private def A11 : List (List Int) := [
  [], [-21689, 12145], [], [],
  [-14238, 506], [], [-12986, -23273], [],
  [], [-13379, -4128, 30180], [], [],
  [-728, 1012], [-671, 933], [], [],
  [-3747, 2088], [-2571, -328], [-696, 1104], [],
  [], [], [], [],
  [-2736, 98], [-870, 1185], [-4830, -8638], [-5889, -1779, 13357],
  [], [], [], [],
  [-285, 428], [-7727, -2366, 17361], [], [],
  [], [], [], [],
  [-1465, -112], [-577, 913], [], [],
  [], [], [], [],
  []]
private def B11 : List (List Int) := [
  [], [], [19211, 20449], [],
  [], [22492, 10425], [], [],
  [], [], [], [],
  [-6773, -6062], [-898, 1228], [], [16925, 18008],
  [], [], [], [-17017, -19859, 11344, 6347],
  [34293, -3944, 2000], [-2072, -30566, 6042], [31813, -3699, 1857], [-523, 812],
  [], [], [], [20734, 9589],
  [], [-17700, -20603, 11914, 6547], [-6211, -5571], [-1687, -23855, 4692],
  [], [], [], [],
  [], [], [-15905, -18486, 10680, 5874], [23805, -2747, 1387],
  [], [], [], [],
  [], [], [-15352, -17867, 10269, 5683], [-1507, -24131, 4833],
  []]
private def w11 : List Nat := [45000, 89103, 80638, 71246, 109851, 89271, 84485, 0, 45000, 34118, 68540, 73870, 115789, 119817, 0, 0, 44079, 119617, 116433, 77353, 60221, 0, 0, 0, 44625, 90193, 77938, 83093, 0, 0, 0, 0, 44986, 72856, 85366, 0, 0, 0, 0, 0, 44891, 89544, 0, 0, 0, 0, 0, 0, 45000]
private def index11 : shiftIndexOk points E11 I11 14 = true := by decide
private def lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 4 = true := by decide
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
  (3344171, [79967, 91486, 96656, 74232, 98362, 84246, 76201, 94255, 79416, 67571, 85105, 71802, 76666, 80624, 101699, 86445, 76972, 75449, 102368, 94523, 70249, 75832, 87975, 84129, 97404, 82607, 65198, 66636, 81376, 101425, 82058, 78064, 78317, 94006, 81034, 82684, 96557, 81366, 77604, 85605]),
  (3161947, [40808, 88215, 92638, 86447, 69382, 72150, 83056, 83935, 97776, 58693, 83467, 97844, 53030, 104368, 36761, 79939, 104654, 81927, 72196, 102299, 119387, 94694, 65593, 59164, 31860, 79415, 74356, 50387, 85264, 105148, 97053, 42792, 62144, 84992, 125970, 79061, 96705, 46197, 103033, 69147]),
  (3375901, [78969, 59863, 89202, 59565, 116205, 72018, 107461, 65733, 95479, 124736, 80784, 94737, 108750, 118377, 70364, 82910, 69508, 98936, 82118, 50089, 67198, 94913, 111104, 78368, 111446, 72179, 96291, 116360, 67980, 104961, 49750, 76955, 76177, 126716, 101978, 22667, 80056, 50431, 90634, 53933]),
  (3450429, [38148, 61116, 89506, 48304, 102659, 64884, 105150, 76934, 98259, 119146, 78539, 92527, 118498, 133367, 80789, 95050, 82589, 92103, 50872, 71711, 73246, 87004, 106435, 80924, 111189, 89180, 105748, 90650, 60385, 87327, 46743, 100897, 109068, 125212, 107976, 53900, 93123, 78003, 61819, 81449]),
  (3438134, [67414, 65634, 51483, 106746, 103209, 91259, 122301, 138488, 40397, 78360, 86427, 116536, 71457, 61264, 84182, 77296, 75813, 100028, 70793, 81169, 94672, 101744, 121619, 69351, 93232, 100103, 82864, 121694, 85324, 101785, 65713, 44638, 65372, 37382, 63865, 116012, 81783, 114195, 70610, 115920]),
  (3531873, [96097, 51073, 105646, 97496, 103096, 121697, 81017, 90934, 69413, 110764, 45812, 67804, 103470, 106115, 108409, 83716, 117301, 81811, 111820, 88736, 114457, 55287, 77731, 94127, 24739, 64656, 109182, 81447, 95448, 66508, 81116, 103085, 103081, 86147, 68911, 98844, 105118, 72703, 85551, 101508]),
  (3070666, [89418, 124093, 84247, 63332, 57978, 119886, 44903, 61706, 40326, 94910, 88020, 115012, 83349, 90656, 88248, 69498, 93445, 54983, 56101, 54861, 45478, 85818, 70751, 68948, 93089, 36062, 90961, 62079, 120721, 73579, 61350, 87933, 66278, 57614, 86697, 59201, 78904, 61082, 89968, 99181]),
  (3426302, [60644, 117356, 57110, 92380, 86651, 64966, 106074, 99139, 104696, 36693, 75949, 78613, 106223, 73942, 112104, 54691, 117720, 104825, 91321, 60206, 40899, 62677, 66988, 80242, 69600, 111657, 94998, 109995, 100557, 71213, 103125, 114796, 81578, 64879, 101327, 85054, 83436, 93941, 133229, 54808]),
  (3089027, [72128, 67382, 59704, 99253, 70842, 85137, 50442, 90661, 97554, 80953, 91449, 54636, 55346, 70237, 72340, 52435, 71422, 64652, 88454, 88486, 63829, 96912, 60582, 110406, 94667, 81650, 81716, 100174, 35679, 74488, 23130, 92301, 74428, 111646, 54829, 119103, 20345, 72110, 130480, 107039]),
  (3423936, [93617, 60013, 119145, 115796, 27705, 87223, 51538, 80406, 93426, 72047, 77942, 80125, 88832, 58731, 78172, 99134, 74264, 98925, 61532, 98271, 63527, 95415, 84658, 54261, 97866, 93249, 105745, 87538, 84183, 119186, 97124, 81319, 163582, 77103, 64719, 94212, 89194, 108819, 85839, 59553]),
  (3228339, [112101, 86186, 71695, 94505, 71368, 86085, 106751, 62974, 73906, 89363, 82850, 116806, 72715, 110932, 81473, 62514, 44209, 33998, 73599, 75927, 107371, 77097, 91731, 72818, 77170, 105197, 46118, 51274, 66997, 82400, 112582, 136980, 91404, 77494, 48730, 79073, 80608, 70657, 86624, 56057]),
  (2971167, [71972, 58585, 64471, 58054, 41914, 68376, 66631, 67103, 46498, 86085, 93593, 22037, 90411, 59439, 33342, 73326, 70778, 98849, 114532, 47560, 104627, 51333, 102953, 82203, 93432, 91862, 58653, 67071, 85424, 48519, 88977, 87201, 58914, 80070, 100857, 59465, 97166, 125457, 73927, 79500]),
  (3145442, [77544, 101518, 98318, 63167, 90771, 83080, 111447, 70099, 119831, 93472, 100088, 76626, 63126, 49789, 86516, 80062, 63090, 61457, 81719, 129556, 82374, 69095, 69372, 82117, 80129, 91538, 132120, 74976, 86996, 26720, 86849, 49977, 74673, 56817, 45121, 45272, 69894, 90640, 48472, 81014]),
  (3385696, [125530, 93201, 107820, 116007, 66957, 59791, 60032, 57336, 73462, 65413, 72083, 77141, 68017, 40687, 71213, 106329, 76881, 121796, 63644, 100399, 68692, 80509, 99716, 47187, 77005, 64867, 87133, 110179, 89342, 114006, 90631, 80839, 153187, 101624, 89172, 73558, 58771, 110101, 85424, 80014]),
  (3353654, [119408, 63666, 52373, 64667, 107879, 63511, 78779, 65158, 99936, 68569, 83875, 90135, 108735, 59942, 79499, 111038, 85576, 81359, 54356, 96452, 106017, 113618, 25538, 134202, 91103, 64256, 73668, 81439, 71447, 93957, 97179, 94227, 69659, 82038, 120452, 105662, 89775, 93512, 34463, 76529])
]
private def row1 : MatrixRow := [
  (3279237, [80135, 84896, 85672, 80848, 100297, 82070, 65404, 78502, 83963, 66829, 76769, 79366, 74781, 78956, 95867, 84843, 69111, 81157, 108097, 83953, 69442, 100292, 97696, 82571, 69796, 85305, 76426, 86372, 76317, 99458, 85334, 85621, 72568, 64638, 80583, 72664, 80654, 92370, 82135, 77479]),
  (3291385, [32894, 104038, 85397, 82226, 55296, 51941, 90113, 81905, 89181, 72298, 74235, 81278, 41456, 126777, 68023, 89160, 122510, 85468, 68208, 114757, 121010, 113192, 103530, 77813, 46902, 89697, 97950, 34459, 92347, 103585, 50885, 83494, 87311, 74094, 103774, 99416, 95406, 52508, 76441, 70410]),
  (3310258, [80576, 51711, 103399, 52667, 113964, 48899, 122966, 51095, 96838, 94270, 72675, 80466, 116668, 101610, 57019, 67392, 68683, 84071, 90538, 39435, 68943, 88496, 88556, 44911, 94127, 77607, 97919, 110634, 78664, 108739, 51586, 85201, 87697, 127868, 102630, 44943, 113486, 60071, 90664, 92574]),
  (3588408, [60201, 115910, 17208, 60293, 87455, 91801, 88502, 91672, 103526, 71558, 123593, 72427, 81642, 80389, 123177, 73192, 99088, 93354, 86899, 76976, 46059, 50337, 95973, 96459, 83576, 92831, 98378, 109785, 118874, 69917, 128568, 110954, 101879, 115482, 112476, 98968, 94051, 84036, 116623, 64319]),
  (3445141, [83427, 80385, 46106, 117653, 83813, 87912, 120730, 129479, 51728, 99578, 96855, 102909, 119469, 45506, 59073, 89156, 96045, 60137, 90144, 89459, 69184, 119447, 103932, 47458, 88562, 83700, 74900, 108140, 91667, 85124, 77175, 51364, 67341, 62133, 77264, 113272, 104343, 85343, 73677, 111551]),
  (3353877, [120513, 70753, 43796, 68630, 85164, 82892, 77688, 67728, 94913, 56429, 56105, 95269, 117328, 72636, 88223, 107466, 96983, 91064, 53835, 96367, 108770, 124897, 27544, 141579, 101543, 98266, 60836, 90193, 79140, 79440, 71553, 74809, 69852, 79920, 91467, 81053, 99321, 94638, 75077, 60197]),
  (3052092, [60052, 112162, 89957, 62327, 80390, 93005, 36248, 69631, 58188, 115365, 57522, 114112, 67770, 102100, 68738, 68353, 61703, 82702, 45555, 34772, 41700, 81459, 74918, 109639, 96675, 36469, 74258, 64143, 106062, 56386, 81184, 77163, 84807, 53229, 64953, 101869, 82211, 91496, 89654, 103165]),
  (3224334, [51960, 32009, 82958, 68255, 65881, 112168, 67435, 76456, 67736, 93791, 100558, 39055, 80171, 68505, 50106, 109746, 75981, 90523, 110650, 77624, 97031, 56752, 97740, 67479, 127017, 99882, 64681, 37802, 92470, 60319, 83341, 99427, 74752, 84768, 93398, 89602, 103507, 128535, 77952, 66311]),
  (3241827, [67829, 68610, 85772, 94548, 80169, 90708, 59150, 106276, 86071, 92217, 115591, 58058, 88308, 79758, 81951, 63700, 68274, 32856, 93218, 92402, 87655, 99266, 42428, 110829, 88431, 66628, 89796, 96056, 34251, 87216, 46843, 89043, 75637, 114452, 73576, 103272, 25112, 68507, 116384, 120979]),
  (3179634, [87378, 91144, 89538, 91953, 63534, 66326, 93001, 78025, 121122, 79900, 91735, 99785, 92324, 52935, 95109, 64129, 77227, 102613, 81510, 117109, 70301, 69970, 77956, 94486, 90782, 110355, 139988, 53346, 66753, 34230, 88403, 50265, 57987, 63483, 51765, 33875, 74850, 76414, 43580, 94448]),
  (3256582, [118329, 63089, 81653, 95652, 55610, 98198, 120267, 80225, 82513, 89703, 87746, 127490, 66232, 110482, 82012, 43244, 50565, 87470, 75132, 98778, 82043, 64804, 97473, 68791, 74314, 78247, 14555, 74303, 72764, 83467, 118844, 139296, 76884, 90876, 55128, 82693, 60295, 70441, 69976, 66998]),
  (3260269, [100035, 86393, 90351, 103627, 73149, 74720, 96151, 69380, 78785, 88986, 92353, 111364, 62995, 104562, 72482, 63079, 71527, 69431, 71303, 95038, 95636, 53395, 96349, 88908, 92723, 114449, 7129, 92531, 43349, 63260, 111051, 131360, 98978, 75362, 69245, 63833, 75610, 65629, 69415, 76346]),
  (3122527, [88256, 88329, 104727, 83966, 60391, 60245, 127042, 83630, 101703, 77857, 110339, 73975, 45976, 64534, 106998, 82434, 48815, 99025, 85225, 96753, 68473, 77763, 57029, 99887, 91335, 78112, 135087, 49309, 91229, 53092, 80530, 58766, 70719, 63049, 22276, 51189, 86350, 68477, 47802, 81833]),
  (3132427, [71195, 124482, 100678, 77270, 111501, 76492, 34705, 70846, 66590, 111062, 55911, 96221, 61224, 101332, 82537, 112586, 77402, 97411, 21388, 56054, 54235, 67096, 82287, 67807, 94828, 56820, 71053, 80669, 123836, 38519, 67962, 82299, 65155, 54164, 88814, 77452, 60512, 83448, 101279, 107305])
]
private def row2 : MatrixRow := [
  (3312823, [72231, 94570, 84894, 85684, 76771, 92225, 87001, 71693, 92344, 75615, 85811, 77181, 86032, 84275, 85803, 107646, 71822, 48190, 95785, 74950, 88723, 82081, 85140, 92404, 79738, 90875, 70706, 88440, 90197, 86981, 86621, 66271, 82146, 82793, 71562, 77198, 81862, 88057, 92513, 77992]),
  (3278922, [41140, 111656, 79048, 79647, 52424, 74653, 79001, 99081, 80995, 71367, 102882, 91972, 40307, 108872, 51237, 74317, 110741, 85779, 96175, 115719, 118597, 116613, 91407, 67058, 68572, 69994, 92160, 51782, 92992, 114250, 89515, 71778, 73939, 65486, 118965, 61520, 90203, 16067, 81251, 79760]),
  (3205484, [97031, 108152, 121371, 73698, 97983, 76207, 65003, 54512, 74410, 120250, 67970, 98261, 84706, 80893, 92791, 54314, 44799, 69173, 57811, 85153, 41477, 99547, 88458, 83946, 85662, 20418, 50982, 60835, 142017, 63277, 78141, 90038, 46738, 61898, 81575, 113205, 103765, 81593, 97336, 90088]),
  (3624202, [87751, 112595, 60513, 72878, 84847, 86759, 104717, 83492, 91918, 68574, 118594, 86657, 81409, 83061, 114378, 70333, 116404, 99138, 81005, 77629, 21726, 57382, 80972, 92659, 72340, 120775, 117653, 94012, 102579, 93862, 110331, 115388, 70775, 87236, 112882, 90990, 90482, 112545, 124865, 72096]),
  (3349350, [108978, 56010, 78209, 102915, 104474, 116902, 76486, 68729, 74574, 118464, 49488, 60830, 60558, 97769, 97524, 60725, 99601, 80917, 128361, 66405, 120915, 47693, 43659, 76290, 37609, 67061, 111532, 115401, 108336, 90825, 80422, 102638, 95577, 73274, 63169, 89680, 83107, 76677, 67686, 89880]),
  (3320159, [119403, 62233, 32706, 46208, 105571, 85317, 66043, 69590, 90389, 39643, 80003, 97277, 125505, 71726, 71191, 112538, 79133, 95384, 59106, 109127, 92791, 90689, 53175, 139207, 79669, 79691, 75553, 76200, 86427, 101062, 67294, 78433, 90195, 68800, 102120, 88391, 110999, 78344, 48367, 94659]),
  (3270890, [99086, 75031, 74368, 87110, 97879, 81896, 109163, 82829, 91016, 74408, 82356, 100541, 90973, 127556, 51834, 52139, 43861, 71698, 59374, 95248, 95144, 49789, 83373, 65722, 72186, 104372, 28510, 80400, 62959, 88596, 133591, 133482, 87516, 70053, 71885, 89325, 60841, 84512, 65662, 94606]),
  (3110813, [69901, 65171, 71780, 48603, 64966, 80219, 61127, 95185, 31118, 101338, 89669, 31062, 77109, 58514, 68399, 81685, 60295, 94332, 113867, 66689, 97573, 57065, 92671, 65530, 108328, 107386, 64507, 53103, 68993, 66847, 72767, 102130, 53495, 75398, 103731, 67636, 116393, 131543, 92410, 82278]),
  (3458454, [115400, 98552, 114570, 124979, 35010, 61806, 54025, 86136, 85527, 67885, 73431, 58916, 102597, 62676, 69737, 80484, 79287, 96169, 62807, 100934, 78022, 90852, 75222, 61994, 97187, 79463, 102311, 96422, 85253, 123038, 88880, 76514, 155450, 98088, 90976, 89529, 68453, 125624, 79404, 64844]),
  (3136050, [63506, 74856, 120482, 94397, 103130, 76795, 95888, 86071, 117569, 80445, 112453, 101464, 72201, 43163, 87982, 92537, 60195, 97073, 85762, 84434, 64714, 88477, 61187, 65896, 47842, 103856, 131256, 51234, 58124, 35218, 75957, 69740, 82228, 63043, 48387, 54235, 84762, 84269, 31626, 83596]),
  (2909499, [67350, 38939, 65214, 50096, 48722, 61472, 68848, 98808, 39086, 83258, 73004, 8947, 69608, 60251, 58079, 86900, 75603, 92862, 103225, 55588, 80859, 66812, 90502, 73106, 98346, 99197, 54990, 52670, 83055, 47202, 100619, 86075, 70836, 82534, 96250, 72452, 93383, 117100, 69609, 68042]),
  (3331321, [101355, 61100, 94739, 88986, 77938, 82547, 94525, 93024, 69919, 81919, 75674, 150396, 72479, 103115, 67554, 72697, 67130, 70180, 68085, 106789, 111426, 51586, 87211, 75975, 101627, 111642, 38313, 73033, 55720, 55429, 127306, 115347, 89304, 101849, 68993, 84185, 62420, 65405, 90229, 64170]),
  (3471064, [47151, 104183, 67418, 63571, 70254, 84190, 117955, 87590, 97581, 50268, 85463, 90436, 89222, 57018, 117809, 66257, 123411, 114078, 88573, 48012, 38294, 58799, 72842, 99632, 91190, 112836, 98864, 97926, 105495, 64667, 102493, 113070, 95301, 98361, 100073, 108809, 89892, 69591, 119394, 63095])
]
private def row3 : MatrixRow := [
  (3267015, [81862, 95524, 89038, 75767, 95053, 84876, 86863, 89835, 86365, 66312, 62487, 83034, 98838, 73838, 86582, 75999, 91345, 60788, 92421, 77893, 79555, 82985, 86684, 85036, 87625, 74737, 68804, 56062, 76372, 84353, 83621, 74782, 88649, 79290, 96914, 82538, 69531, 95491, 81178, 78088]),
  (3222748, [126341, 73660, 53835, 58987, 83305, 87086, 75876, 78815, 75848, 59282, 90068, 83199, 108278, 70403, 84464, 133729, 87067, 89509, 57596, 87233, 80440, 97683, 21588, 127039, 84260, 88268, 75166, 81867, 75914, 118097, 62135, 76568, 45167, 89397, 72197, 74337, 101293, 77442, 52061, 57248]),
  (3129504, [66338, 103806, 96364, 108708, 89436, 86775, 41975, 72425, 72555, 102107, 67005, 99541, 71972, 83704, 88240, 100263, 71462, 68218, 35344, 49364, 70660, 77076, 48241, 80580, 110360, 39885, 63072, 87737, 121395, 26264, 81133, 89083, 77394, 49349, 90630, 60625, 107800, 68413, 119279, 84926]),
  (3535003, [75161, 84218, 50584, 139566, 89076, 106989, 110048, 109267, 52296, 85058, 95094, 121349, 94662, 53696, 75260, 91173, 83253, 68678, 88062, 90204, 81236, 107834, 139762, 80483, 81300, 81604, 79264, 113601, 86178, 89340, 64312, 50952, 70375, 68102, 77990, 119900, 121668, 91258, 55600, 110550]),
  (3533727, [123220, 95650, 100755, 97482, 113549, 105488, 54408, 80988, 45104, 124648, 61592, 50588, 94618, 108482, 112509, 91675, 98309, 69498, 127702, 91207, 105531, 77770, 75514, 75871, 37054, 91520, 108873, 92271, 94498, 66066, 80557, 104179, 90431, 79388, 75317, 105674, 99739, 75632, 79931, 70439]),
  (3218473, [91603, 91463, 94067, 84162, 89219, 74486, 103570, 57872, 111174, 85685, 82106, 87195, 81812, 55551, 114551, 65909, 49763, 98022, 63986, 132024, 82205, 68988, 88414, 89318, 91756, 118497, 123411, 40613, 94965, 43596, 84461, 42436, 51343, 90349, 38182, 46681, 65191, 72906, 69966, 100975]),
  (3242660, [91858, 78816, 87797, 106024, 71103, 85304, 113866, 76026, 88145, 106026, 90235, 110737, 75574, 104360, 66153, 60661, 67547, 68236, 77467, 96870, 80654, 62582, 79719, 78993, 64312, 116038, 0, 90702, 66195, 67152, 117212, 132754, 90699, 83244, 55318, 64148, 57096, 76723, 59714, 76600]),
  (3215315, [62222, 69835, 81744, 95986, 108530, 117752, 51486, 72152, 113585, 81257, 107550, 61120, 58420, 64763, 50795, 82433, 67240, 83779, 103422, 73398, 75773, 104382, 54388, 81906, 87251, 81384, 79837, 82397, 36643, 84579, 41647, 96229, 92437, 92529, 49508, 120993, 36463, 79364, 114688, 115448]),
  (3430696, [123568, 76391, 116401, 108893, 40428, 59075, 50324, 102923, 82569, 64814, 79151, 70523, 85825, 68508, 68796, 93308, 57288, 92322, 59098, 93951, 68250, 77301, 101332, 68869, 94527, 75129, 111375, 102033, 101053, 130241, 110024, 76757, 161731, 77459, 82386, 76414, 64253, 95750, 85505, 76151]),
  (3123395, [61240, 57495, 82043, 69321, 88464, 87489, 51808, 95860, 101465, 67517, 98842, 61321, 56759, 78322, 78922, 52214, 68988, 47176, 75959, 91427, 77774, 95434, 66345, 101621, 67220, 72270, 82312, 117267, 47902, 72579, 55728, 83723, 63172, 122451, 63455, 118847, 26523, 79786, 118044, 118310]),
  (3108456, [74796, 39808, 100687, 42495, 42801, 79359, 61130, 70003, 45351, 85873, 93823, 40202, 68200, 64810, 64896, 67615, 96980, 124942, 111892, 59007, 104129, 66816, 107895, 83334, 103188, 90531, 62123, 72284, 83415, 68368, 82891, 77333, 44063, 81347, 90593, 69015, 101088, 140950, 71858, 72565]),
  (3260291, [90779, 45637, 23194, 111257, 77113, 77617, 124462, 90100, 49032, 67386, 85624, 93475, 84474, 87879, 93949, 86003, 75718, 66350, 88475, 77283, 84021, 101752, 125205, 56820, 99407, 54499, 89859, 123179, 70520, 65422, 77887, 40361, 79176, 35669, 78421, 127374, 82178, 95438, 81922, 95374])
]
private def row4 : MatrixRow := [
  (3301074, [82294, 100073, 90363, 89763, 93414, 83633, 103618, 79404, 84045, 73294, 81245, 65577, 96244, 90154, 71550, 72205, 100082, 80673, 92474, 80121, 82787, 81681, 75285, 77988, 88928, 73874, 82141, 77026, 82428, 83565, 82251, 78332, 72856, 76640, 97943, 77446, 54619, 95397, 74122, 75539]),
  (3245912, [17492, 123404, 71460, 74647, 49222, 62988, 75697, 101637, 95326, 74226, 54248, 93725, 55241, 112412, 69033, 100533, 98248, 102522, 67504, 122802, 131049, 107491, 82368, 61432, 53262, 76319, 81140, 48528, 74338, 107283, 81422, 86358, 68522, 94456, 86704, 88166, 99586, 53182, 69878, 72061]),
  (3386065, [61091, 38843, 125212, 64717, 124093, 79104, 111516, 76014, 65650, 97442, 91093, 89559, 94872, 129635, 102878, 102183, 57719, 85532, 68255, 56329, 55352, 81895, 109194, 86614, 102692, 79890, 106308, 95052, 46349, 95333, 44553, 79085, 103745, 127410, 105315, 55216, 87959, 53233, 83425, 65708]),
  (3191881, [35042, 100586, 61460, 71032, 31751, 79282, 93064, 51257, 68695, 87660, 75800, 65335, 66236, 101788, 83598, 80319, 81317, 83640, 63870, 96058, 126499, 128669, 93273, 69723, 56899, 88165, 102475, 29415, 88551, 112782, 85264, 104099, 79657, 72539, 107938, 84366, 83199, 24619, 97882, 78077]),
  (3444694, [117643, 54507, 113823, 81292, 81835, 118520, 74827, 90948, 73683, 108074, 73038, 74142, 100531, 90148, 106489, 65006, 125257, 98164, 109232, 72562, 134459, 33019, 76794, 78698, 23473, 63500, 118997, 105241, 78980, 70159, 73479, 97339, 88287, 79603, 60616, 101675, 98875, 67724, 75514, 88541]),
  (3303675, [135743, 59553, 54772, 60599, 98119, 83961, 70946, 83043, 93468, 57669, 62630, 94692, 104443, 70315, 85769, 108254, 82682, 89608, 47082, 87636, 98419, 100685, 48351, 143453, 71885, 95537, 73527, 86071, 69107, 92034, 67209, 81368, 71410, 46516, 129050, 87201, 102899, 85203, 57263, 65503]),
  (3395762, [50514, 104911, 48481, 77290, 79102, 62901, 112152, 94252, 90641, 40012, 73017, 80706, 40621, 76404, 119830, 77102, 96302, 82251, 103092, 62816, 39842, 53652, 68654, 108855, 73972, 123438, 90678, 109931, 135135, 74616, 97576, 119297, 95337, 95781, 95718, 88085, 94271, 78700, 105927, 73900]),
  (3415716, [85412, 88640, 61271, 121269, 89619, 84221, 107011, 91021, 41802, 77315, 103910, 94493, 102292, 47486, 99114, 90263, 129457, 60938, 75200, 59077, 81468, 139033, 111445, 53678, 107385, 86492, 63433, 98399, 61759, 58727, 84592, 48423, 87476, 95701, 52481, 107943, 111617, 67935, 73272, 114646]),
  (3368675, [114989, 95335, 113652, 125242, 24200, 73191, 48794, 71094, 83064, 73561, 75897, 91949, 77412, 59190, 66035, 92816, 65714, 82156, 65935, 74644, 64578, 69280, 79124, 67496, 80377, 80891, 96312, 101159, 88169, 126659, 100846, 58916, 147908, 104385, 103752, 79376, 72205, 118665, 81419, 72288]),
  (3256165, [89047, 91728, 81642, 93801, 76644, 68546, 70740, 71719, 140032, 95073, 91182, 86945, 90919, 65359, 92243, 65357, 55944, 98048, 106022, 132047, 68176, 95993, 85470, 83758, 85862, 97499, 134766, 74511, 67430, 24671, 110700, 42850, 69166, 56901, 42768, 48777, 81589, 71363, 56841, 94036]),
  (3456477, [89845, 78044, 105272, 110651, 47482, 78456, 49893, 95472, 101958, 91488, 78969, 77091, 106362, 52641, 60317, 99325, 71982, 71725, 77376, 100437, 76509, 71983, 70548, 59428, 119228, 74876, 101217, 74524, 103188, 135724, 91459, 75832, 169973, 77173, 81117, 76314, 77828, 103939, 92644, 78187])
]
private def row5 : MatrixRow := [
  (3376751, [79995, 93284, 102893, 78149, 85481, 97540, 86601, 79971, 90178, 71279, 84252, 64942, 78392, 81714, 94580, 84425, 72651, 83935, 102870, 82367, 73685, 107151, 85096, 94551, 86151, 76336, 58679, 81173, 92434, 85681, 88040, 75752, 79682, 91847, 86968, 81295, 81082, 86046, 75779, 93824]),
  (3400846, [74489, 79924, 91175, 65026, 122748, 84940, 117317, 41234, 89583, 93093, 68159, 75776, 120076, 106908, 54858, 61484, 61745, 71477, 54310, 66523, 83914, 97884, 128242, 80515, 119232, 83066, 122425, 95339, 80544, 91062, 54594, 90245, 89717, 136432, 95654, 61559, 86911, 61321, 87159, 54186]),
  (3285640, [43132, 45411, 95725, 45248, 106654, 71256, 97004, 65046, 82103, 123510, 85946, 80618, 108138, 104103, 89467, 80431, 57229, 88433, 74581, 67858, 69321, 98990, 102670, 69547, 92988, 59518, 110432, 140516, 58191, 105383, 61188, 83288, 89121, 112452, 102559, 45702, 88016, 74020, 68546, 41299]),
  (3421176, [88422, 93557, 40338, 128354, 99454, 74624, 106683, 119507, 56653, 94633, 98320, 79846, 92350, 72200, 113973, 85418, 108287, 88677, 65281, 66351, 86405, 103744, 104254, 29926, 106763, 93442, 66678, 95463, 67406, 88140, 71534, 40947, 70721, 85378, 76361, 118576, 101912, 81982, 51857, 106759]),
  (3485771, [131369, 83221, 87440, 80575, 87658, 111702, 92885, 73092, 58498, 115061, 45643, 69776, 66039, 87873, 102848, 94290, 124967, 109509, 113570, 88704, 114267, 44226, 86491, 80405, 50754, 47615, 103401, 87967, 86588, 63885, 81905, 97728, 122572, 105154, 67241, 94719, 73158, 64886, 75388, 112701]),
  (3116077, [101934, 89437, 106152, 76772, 87179, 114723, 15705, 91102, 72402, 69660, 71898, 107234, 80094, 77434, 68202, 67336, 78751, 76020, 39768, 54018, 66785, 86968, 82615, 53557, 104145, 53761, 88621, 90907, 117348, 33717, 94113, 91167, 56221, 64942, 101455, 71966, 85897, 30516, 101757, 93798]),
  (3512959, [54545, 113051, 59153, 48483, 85548, 71960, 111569, 89007, 85964, 48191, 127213, 79991, 97513, 72581, 118062, 53007, 103216, 118128, 81881, 68662, 54622, 44492, 77195, 95034, 79561, 93584, 99980, 105097, 113345, 92999, 110901, 107032, 87761, 83671, 79070, 105528, 94346, 100858, 141910, 58248]),
  (3071165, [65414, 61077, 46663, 106695, 96896, 87560, 38155, 79066, 114965, 82974, 83883, 75122, 55937, 71479, 61886, 50450, 82074, 66226, 106580, 90681, 72945, 77239, 72588, 95336, 82793, 77813, 80438, 86700, 47019, 91291, 29623, 73003, 68495, 100605, 66157, 108028, 18436, 85757, 115199, 97917]),
  (3295612, [102215, 68292, 130466, 99496, 46946, 71371, 56608, 84656, 79680, 58093, 69527, 92785, 73556, 54418, 88338, 100487, 65728, 76051, 52253, 74924, 63209, 67348, 86406, 62042, 66788, 91472, 106257, 87847, 83926, 147198, 94448, 57637, 149211, 85599, 90391, 84964, 63257, 117214, 75500, 69008]),
  (3073956, [80280, 88594, 94286, 93618, 87593, 40979, 95358, 68025, 120253, 76906, 103277, 95138, 83615, 59236, 90984, 87654, 53593, 89129, 105512, 88061, 65217, 75302, 75227, 80216, 69304, 84407, 120874, 45220, 55725, 37972, 83120, 59639, 67573, 56614, 26307, 47549, 92234, 82846, 59332, 87187])
]
private def row6 : MatrixRow := [
  (3261596, [73673, 87142, 81717, 71800, 97909, 85271, 79384, 67155, 96198, 66906, 92541, 72023, 74794, 77279, 107290, 85799, 80527, 66119, 79105, 96331, 85252, 75729, 90549, 65369, 80811, 76012, 71051, 82193, 81662, 99560, 86140, 80990, 79821, 70162, 83713, 83329, 84341, 97030, 78408, 70511]),
  (3197771, [34256, 91360, 82238, 82553, 65323, 75881, 97916, 69146, 84964, 80841, 77692, 65310, 42806, 97282, 45613, 100069, 91539, 117612, 82670, 113290, 92571, 136511, 61814, 75592, 31118, 69400, 62905, 55196, 80171, 90188, 107222, 55749, 82783, 91859, 91346, 91902, 110483, 35943, 105732, 70925]),
  (3060403, [86620, 101729, 82602, 75638, 80052, 85825, 23837, 92852, 79447, 103694, 89534, 101950, 86760, 104553, 103156, 65242, 60857, 98761, 37860, 42995, 54606, 87695, 90965, 77645, 86874, 14015, 71998, 45044, 109665, 51522, 71885, 87816, 65505, 38262, 88649, 71567, 88933, 59982, 96421, 97390]),
  (3437587, [58871, 114417, 49271, 72712, 73606, 70659, 100962, 112505, 98790, 60154, 87530, 69464, 84787, 54701, 113987, 61996, 86191, 105596, 81960, 60407, 39903, 55370, 73340, 91799, 83308, 121952, 90357, 111258, 121817, 62159, 103049, 111082, 85264, 120599, 107927, 114704, 88785, 65277, 108698, 62373]),
  (3427240, [107435, 86985, 80835, 69015, 107566, 104603, 85944, 96503, 88842, 127459, 47943, 51545, 98387, 90916, 87558, 86993, 120234, 83708, 75862, 75057, 139848, 44428, 76129, 76452, 35734, 57643, 114794, 100704, 79500, 64371, 94724, 84201, 106740, 85473, 48055, 101435, 87731, 88854, 78269, 88765]),
  (3347819, [130802, 74053, 62577, 48000, 108676, 37590, 69115, 56386, 66109, 71635, 84892, 122148, 102888, 73515, 69747, 132761, 99688, 104052, 73104, 102411, 81376, 91691, 33684, 130814, 79546, 99565, 60038, 91773, 68019, 101541, 64274, 96055, 84902, 50029, 96836, 83097, 95108, 82952, 73793, 92577]),
  (3255914, [99960, 63287, 84513, 90173, 66771, 71313, 109569, 94357, 108800, 83287, 98718, 130322, 90599, 123486, 65345, 49101, 64814, 70784, 83607, 74898, 95952, 67207, 92016, 69968, 72904, 103319, 12193, 66547, 68090, 64816, 120864, 123306, 96127, 76236, 56544, 84336, 57657, 68800, 63621, 71707]),
  (3027021, [73576, 36994, 73077, 82496, 41502, 68894, 80605, 86766, 51049, 93309, 76341, 21238, 90815, 83239, 56928, 99135, 78235, 85703, 129207, 69098, 84805, 55597, 87153, 65594, 119477, 82818, 61470, 73742, 69641, 51256, 87349, 71385, 45164, 56381, 122272, 73031, 72141, 116038, 81272, 72228]),
  (3110795, [69313, 42790, 92278, 45896, 53627, 77133, 64549, 92641, 34670, 86304, 77487, 37572, 73364, 56294, 46787, 85804, 83700, 76839, 123963, 64860, 107860, 61544, 106560, 84360, 109095, 111252, 62192, 56373, 76919, 55388, 94688, 103111, 51584, 80008, 102196, 60366, 110594, 129373, 84443, 77018])
]
private def row7 : MatrixRow := [
  (3344308, [86445, 73472, 98565, 74146, 87480, 94671, 93445, 83261, 88780, 78343, 76354, 93467, 77467, 74714, 92990, 98455, 85780, 67498, 102511, 77561, 80637, 77386, 94437, 89031, 89268, 77817, 75737, 66374, 72197, 89986, 88023, 67619, 89712, 71151, 97661, 81613, 68299, 80847, 99366, 81742]),
  (3368182, [135225, 64692, 50271, 50197, 94306, 74285, 86859, 81840, 86422, 64519, 77026, 95039, 97309, 57957, 66773, 110101, 95254, 87294, 56154, 108001, 93367, 113627, 33110, 128525, 90655, 74500, 85180, 89837, 78293, 79533, 79836, 106883, 77504, 75295, 137056, 81420, 90882, 92065, 42930, 78160]),
  (3200112, [73336, 93917, 105160, 115062, 84418, 101661, 43801, 62451, 92738, 94408, 76534, 112077, 64741, 112985, 80423, 88558, 51247, 93381, 51303, 53347, 71016, 70683, 53152, 85437, 103499, 27736, 67937, 71341, 139168, 38826, 69847, 70937, 55736, 66135, 101142, 86967, 89929, 90356, 97416, 91304]),
  (3412352, [73078, 61287, 40801, 119397, 92697, 79012, 112373, 96579, 35810, 81192, 71027, 114617, 70736, 39409, 111677, 93911, 105656, 95132, 74352, 81215, 81039, 121459, 129903, 61517, 94949, 69405, 74919, 99441, 93892, 96028, 86124, 67991, 67736, 100189, 46170, 97574, 89296, 95569, 63777, 125416]),
  (3450866, [107144, 91118, 113315, 87452, 108163, 83403, 72368, 91861, 71908, 127230, 59801, 61191, 111911, 89591, 92540, 86223, 117767, 81421, 116280, 84355, 124360, 38056, 83376, 87197, 36131, 82345, 94878, 96397, 105364, 72353, 56564, 97738, 98654, 76687, 47232, 119330, 89184, 44627, 76624, 68727]),
  (3196472, [87361, 109621, 94903, 101037, 90043, 78722, 101021, 90110, 110256, 82760, 94315, 88175, 72990, 59361, 95593, 56504, 53035, 86793, 80848, 97950, 86664, 69068, 73818, 99571, 86801, 105552, 138879, 43171, 65419, 40825, 88362, 37225, 63846, 86693, 53000, 47621, 82351, 80853, 37777, 77578]),
  (3286362, [117302, 79663, 77287, 90335, 79557, 63852, 110818, 85554, 86127, 101890, 96439, 118699, 63834, 132495, 47562, 62507, 81294, 48180, 61239, 81585, 96693, 45107, 84971, 66290, 81659, 123490, 29258, 81638, 74751, 102237, 128279, 125193, 80096, 70586, 55052, 76299, 54640, 78731, 62075, 83098]),
  (3130791, [71847, 79115, 70773, 94834, 81223, 85711, 35217, 109554, 108101, 71337, 109641, 67020, 54430, 70336, 76573, 57909, 89066, 52987, 82367, 101749, 75313, 81412, 64182, 95800, 89675, 79128, 71594, 99644, 26698, 88365, 15842, 98297, 67243, 114351, 54926, 98085, 37299, 80333, 117874, 104940])
]
private def row8 : MatrixRow := [
  (3335289, [87316, 89458, 93171, 67719, 78541, 82121, 86798, 88341, 92819, 81225, 80219, 73544, 83761, 81360, 92291, 95873, 76853, 73637, 96094, 58600, 92488, 109635, 85838, 80300, 72315, 86927, 78225, 89788, 81757, 83948, 99072, 75958, 74901, 75938, 78566, 72848, 65677, 96788, 91170, 83409]),
  (3187149, [40466, 80643, 72618, 91081, 60383, 47805, 72497, 86494, 79286, 73360, 79719, 108460, 37352, 89539, 63429, 100268, 94759, 104012, 79192, 119182, 117128, 109397, 81417, 61224, 28142, 78350, 81117, 63431, 76636, 102109, 87441, 65809, 65243, 92136, 109621, 80223, 97390, 45459, 107598, 56733]),
  (3277256, [49289, 55999, 91139, 61287, 118072, 62739, 114832, 55785, 85262, 109797, 77276, 87510, 117004, 112137, 73035, 65813, 80160, 81704, 98653, 65942, 61497, 98018, 102648, 68799, 97172, 74293, 81681, 119435, 75542, 94436, 32156, 82443, 110501, 115943, 96096, 19206, 94112, 64154, 70351, 55338]),
  (3215640, [32024, 91262, 94092, 81627, 55024, 73368, 86938, 71745, 89343, 84244, 55322, 87887, 54744, 103103, 49712, 106599, 110060, 79795, 76277, 107724, 90559, 108086, 84608, 82796, 58798, 75700, 94807, 46594, 57919, 95161, 117405, 52067, 69137, 78192, 115011, 113376, 104033, 25381, 94358, 60762]),
  (3544733, [124073, 84470, 99320, 77369, 95756, 101204, 81809, 84969, 54408, 110751, 65737, 83772, 74920, 104005, 91991, 74916, 120178, 97937, 136338, 81349, 127997, 62420, 59960, 81223, 69819, 49273, 114487, 93563, 101232, 74674, 82747, 92421, 106017, 103253, 40258, 107127, 105377, 76233, 82698, 68682]),
  (3345719, [117022, 62980, 44569, 64272, 88998, 64922, 66437, 49331, 105866, 59134, 76540, 92908, 105387, 77150, 61858, 121450, 98077, 60633, 70105, 82267, 86338, 97457, 39567, 154667, 88156, 99633, 72882, 99653, 93819, 104088, 80147, 83526, 75405, 67566, 104206, 95000, 117478, 70808, 48793, 96624]),
  (3285500, [81747, 102951, 128786, 119235, 41448, 81316, 64166, 80528, 64902, 64011, 65193, 77121, 86535, 41837, 78891, 82880, 76333, 67867, 45882, 98523, 80244, 64613, 74340, 85689, 91247, 74547, 91259, 102614, 83785, 129681, 89381, 72694, 151054, 71921, 78405, 70381, 74457, 117558, 76023, 55455])
]
private def row9 : MatrixRow := [
  (3346930, [81936, 101062, 93171, 70873, 97049, 85211, 74368, 86728, 84209, 71508, 86433, 73969, 92989, 89381, 80553, 102610, 91542, 84761, 86358, 76465, 85156, 84623, 96271, 82087, 82490, 81811, 70525, 80860, 87896, 93722, 98012, 65731, 74666, 88799, 78722, 81460, 54925, 94748, 79243, 74007]),
  (3134699, [58293, 42550, 75558, 52701, 93361, 82693, 116330, 53856, 72304, 91259, 87256, 87740, 103025, 118290, 85321, 96729, 51144, 82372, 80638, 61796, 56296, 83310, 116307, 74186, 99721, 51834, 104201, 125116, 50228, 82610, 55930, 65442, 108057, 79669, 93237, 58551, 76243, 41904, 75818, 42823]),
  (3319124, [66975, 60909, 96127, 48038, 112406, 72093, 122114, 46446, 107685, 91673, 61265, 69440, 107270, 117999, 86519, 64290, 55984, 74239, 82218, 68465, 86755, 94289, 96806, 47587, 115863, 80070, 99011, 115743, 73560, 109626, 44041, 74329, 85479, 109248, 101862, 47515, 99183, 65886, 87432, 72684]),
  (3446937, [86107, 72144, 55349, 122966, 86973, 56880, 106673, 91437, 65205, 71887, 113007, 107692, 100652, 77882, 76022, 94421, 112855, 67926, 83309, 64565, 75971, 108969, 115227, 57753, 97148, 75029, 83376, 105521, 84059, 78200, 77038, 58284, 59754, 83005, 52383, 116193, 120510, 89502, 60540, 134523]),
  (3425954, [113723, 61722, 93259, 89275, 122428, 98533, 78862, 78900, 79546, 117281, 48060, 55411, 95398, 74936, 102439, 73044, 127283, 68377, 109996, 81026, 120779, 39878, 87344, 83709, 30013, 51405, 111179, 82948, 95134, 85986, 89296, 90851, 87335, 88593, 64819, 88257, 102506, 65276, 97690, 93457]),
  (3115313, [61687, 74917, 67364, 79699, 102705, 105558, 58707, 79738, 96778, 77477, 69913, 73673, 41657, 82453, 54399, 24727, 83815, 68194, 92873, 64215, 72658, 99562, 68650, 119512, 92150, 76518, 85342, 76510, 43595, 111343, 45766, 88285, 82792, 95318, 44619, 113646, 44012, 91833, 98417, 104236])
]
private def row10 : MatrixRow := [
  (3245405, [90901, 87838, 93959, 73234, 91710, 76010, 74774, 89634, 93561, 73677, 75118, 69942, 79379, 84943, 100315, 89434, 82660, 75963, 80611, 80642, 68386, 68413, 89130, 73982, 82460, 79379, 66471, 74942, 61218, 99004, 85052, 72482, 57476, 93983, 85561, 84792, 90971, 88622, 79288, 79488]),
  (3314047, [30738, 99075, 93528, 81031, 67648, 70401, 92643, 65194, 81675, 78604, 68067, 95951, 57937, 92476, 59160, 89948, 92678, 108296, 81408, 114760, 129962, 115663, 76662, 69895, 37505, 81432, 82717, 43005, 88153, 107095, 104143, 52363, 63965, 95015, 126879, 90872, 75433, 56607, 115661, 79802]),
  (3119591, [81836, 89135, 110943, 82525, 89793, 92325, 42286, 74447, 78066, 103877, 78201, 112197, 70342, 92239, 90309, 55481, 88129, 82966, 32466, 44397, 67191, 76210, 65831, 73655, 99490, 35567, 60963, 60877, 140973, 58670, 59824, 77487, 71181, 42728, 93664, 64300, 104601, 75935, 105237, 93247]),
  (3653625, [58315, 115076, 42649, 77544, 99574, 84908, 114483, 110824, 94028, 73832, 127238, 87835, 87125, 83806, 112691, 67151, 100405, 91634, 95429, 75775, 30422, 57009, 65822, 103453, 85426, 111168, 104910, 86772, 120937, 83551, 121422, 108343, 93272, 95287, 117311, 100692, 85692, 101435, 122493, 57886]),
  (3354890, [105894, 81099, 103724, 95885, 75386, 69199, 123693, 88439, 95806, 113366, 94738, 92685, 76938, 111258, 55121, 54017, 44604, 73187, 85962, 109016, 80821, 74833, 83985, 77193, 77529, 111122, 17686, 92464, 93823, 88715, 112039, 130515, 71779, 57590, 77935, 104400, 45842, 67286, 62915, 76401])
]
private def row11 : MatrixRow := [
  (3315465, [87397, 88567, 77349, 78069, 80035, 89469, 74173, 92078, 100092, 89778, 80105, 82452, 66764, 87652, 93935, 97793, 98602, 77001, 83882, 67360, 78317, 79287, 90000, 80524, 92340, 104216, 75718, 74408, 86454, 96008, 74383, 73179, 68985, 85506, 81631, 80297, 57479, 91557, 77464, 75159]),
  (3323127, [127419, 77718, 43353, 60176, 84147, 92400, 94053, 80555, 81315, 68252, 60785, 86622, 109320, 77245, 72113, 118442, 76004, 88514, 62641, 108766, 87765, 124063, 34067, 153370, 82978, 80284, 67954, 85172, 74028, 89423, 54271, 92681, 77223, 65244, 109269, 77065, 96294, 84934, 51042, 66160]),
  (3098192, [30553, 84935, 74027, 98699, 77165, 96069, 36542, 76631, 73629, 95246, 54957, 101079, 80673, 109532, 106825, 85631, 79700, 61646, 20455, 86377, 64618, 69967, 67216, 80322, 113375, 33150, 72288, 71120, 117106, 40080, 58553, 100947, 77285, 75891, 82027, 60774, 96949, 102741, 76712, 106700]),
  (3297546, [86237, 98141, 89463, 107713, 89732, 89991, 83534, 82899, 97870, 75404, 118692, 95550, 51888, 68766, 83261, 76045, 71324, 85226, 109918, 115650, 43084, 84567, 69592, 82893, 63713, 107560, 155776, 72014, 72357, 30469, 94171, 71892, 71418, 70939, 84653, 27035, 91254, 93366, 47460, 86029])
]
private def row12 : MatrixRow := [
  (3367529, [86254, 89730, 99882, 73417, 97544, 95248, 79283, 82808, 82356, 64541, 74896, 77707, 91448, 81630, 93675, 94567, 84601, 86327, 92878, 77182, 88214, 89161, 86847, 75736, 100111, 90166, 76982, 77229, 75509, 102642, 98227, 75647, 72015, 65022, 75959, 78671, 67126, 84236, 92930, 89125]),
  (3357884, [40744, 137447, 85673, 74005, 47725, 55132, 90810, 110934, 80120, 95575, 69302, 86032, 63918, 83270, 63909, 90174, 98257, 87972, 91139, 114835, 112860, 115811, 84444, 70480, 51046, 71191, 88970, 60733, 62876, 107699, 82501, 95906, 72214, 71370, 125814, 73594, 111326, 36952, 104229, 90895]),
  (3413152, [120820, 63701, 89035, 84304, 100059, 110537, 72595, 82715, 56867, 126406, 63527, 60872, 96968, 85502, 119033, 95747, 111318, 121264, 97373, 82581, 114529, 41430, 80969, 83384, 13403, 69016, 106783, 90041, 84201, 85934, 76344, 99173, 81482, 91702, 56277, 96990, 86119, 57706, 73602, 82843])
]
private def row13 : MatrixRow := [
  (3262198, [80194, 109618, 74242, 72536, 87147, 99015, 72991, 77712, 80669, 56542, 83497, 69178, 90646, 93205, 82591, 92661, 64150, 76464, 89138, 76074, 99131, 76818, 94805, 81781, 80998, 88067, 78166, 78364, 86082, 82424, 73587, 76183, 83983, 85025, 68324, 85914, 71353, 78686, 85883, 78354]),
  (3473348, [85933, 68783, 49122, 117337, 84799, 110234, 109692, 108813, 35248, 84249, 103775, 115641, 100248, 57154, 92169, 81150, 85036, 84146, 71151, 73078, 75813, 134579, 123872, 54362, 89927, 94607, 79510, 111944, 83954, 70169, 59071, 55573, 82374, 71534, 71369, 119031, 106968, 84523, 72821, 113589])
]
private def row14 : MatrixRow := [
  (3378328, [95436, 95529, 92754, 80730, 73531, 89166, 79034, 82744, 90557, 64684, 84998, 76940, 91978, 104960, 90821, 79614, 80193, 89907, 97875, 77239, 84060, 86779, 82308, 85412, 82646, 80336, 68783, 85637, 93771, 89532, 87004, 52870, 71005, 99612, 84276, 77107, 81387, 91462, 83335, 92316])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private def certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private def cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private def packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 82394 (40 * (82394 * 82394))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 82394 (40 * (82394 * 82394)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private def packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 82394 (40 * (82394 * 82394))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 82394 (40 * (82394 * 82394)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private def packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 82394 (40 * (82394 * 82394))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 82394 (40 * (82394 * 82394)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x011ef7e : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x011ef7e : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x011ef7e : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x011ef7e : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x011ef7e : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x011ef7e : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 82394 40 certificate certificateShape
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

end Mask11EF7E

namespace Mask11EFCF

private def points : List Nat := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [1, 2, 3, 6, 8, 9, 10, 11, 15, 20]
private def I2 : List (Nat × Nat) := [(1, 4), (2, 5), (3, 6), (4, 9), (6, 10), (7, 11), (8, 12), (9, 13), (12, 14), (14, 0)]
private def A2 : List (List Int) := [
  [], [1217, 2317], [39, -3128, -1331], [131, 410],
  [4161, -2855], [-1244, 738, -3384, 2871], [-302, 617], [2322, 726, -1452, 1014],
  [152, -40], [8513, 239, 4949], [], [12, -1067, -666],
  [-1767, 62], [], [-723, 476, -2481, 1915], [3092, 4102, 2961],
  [755, 316, -541, 411], [-534, -18, -550], [518, -2241], [657, 1970],
  [], [], [-405, 347, 1526], [2595, -1777],
  [4244, 5427, 3899], [36, 22], [-717, 111, -896], [-193, 180],
  [-3726, 652], [-261, -244], [], [],
  [], [324, 265, -608, 319], [228, -570], [-2579, 1739],
  [-83, 64], [35, -322], [8770, 409, 5130], [272, 3, 709],
  [], [], [], [],
  [-201, 658], [568, 611, -1170, 590], [-5230, 916], [34, -19],
  [1008, 894], [-192, -210], [], [],
  [], [], [], [-1030, 215, -1347],
  [-1185, 1064], [274, 617], [], [116, -1857, -310],
  [], [], [], [],
  [], [], [], [9714, 182, 5632],
  [-1614, 63], [-2013, 1093, -5366, 4522], [], [],
  [], [], [], [],
  [], [87, 291], [56, 303, 1945], [4277, 5491, 3969],
  [], [], [], [],
  [], [], [], [],
  [-585, 149, -1274, 990], [-96, 122], [], [],
  [], [], [], [],
  [], [], [], [188, 79]]
private def B2 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [19690, 7707, -15087], [11586, -1915, -4196, -25325], [12497, -21494, 12836, 5413], [],
  [], [], [], [],
  [], [], [-12512, -15328, 20592], [20933, -1810, -833, -18707, 2063],
  [-24474, -11932, -497], [12561, -20633, 12770, 5798], [], [],
  [], [], [], [],
  [10319, -15564, -12166, -18419], [-6588, 4571, -19377, -18691], [-10989, 6969, 10514, -23171, 3158], [3254, 30116, 5113],
  [-7309, 4707, -19696, -18603], [], [], [-26035, -12800, -521],
  [], [], [], [20437, 7739, -15669],
  [19620, -3740, -145, -20507, 2323], [11524, -2086, -4091, -25273], [-12249, 6665, 10237, -23163, 2864], [-24730, -12084, -500],
  [], [], [], [],
  [], [9850, -14745, -11506, -17405], [-6723, 5106, -19559, -18890], [20784, -2229, -1873, -18838, 2299],
  [11888, -2210, -4223, -25050], [], [11977, -20520, 12284, 5242], [],
  [], [], [], [389, -25485, 5282, 1568, -8721],
  [533, -25827, 5247, 1814, -8652], [10039, -15435, -11848, -18077], [-12232, -14880, 19188], [2405, 25567, 4189],
  [22544, -50, -1523, -17193, 1818], [11297, -1508, -4195, -25657], [], [],
  [], [], [-19230, 19351], [663, -25575, 5137, 2045, -8339],
  [10023, -14541, -11836, -17548], [-12639, 5836, 9657, -21996, 2243], [-6476, 4989, -19103, -18523], [21653, -1174, -1153, -18007, 2036],
  [13038, -21752, 13296, 5909], [], [], [],
  [], [], [], [632, -26378, 5242, 2010, -8740],
  [-12565, -15301, 19556], [23290, 8638, -17687], [-13186, 5108, 10044, -22480, 1476], [3041, 26145, 4502],
  [], [], [], [],
  [], [], [], [],
  [-17584, 17686], [701, -27091, 5373, 2142, -8882], [-10502, 6480, 10448, -22545, 2720], []]
private def w2 : List Nat := [45000, 79045, 82341, 78653, 77481, 78375, 81325, 82334, 86263, 75303, 0, 44920, 80832, 72814, 79837, 78211, 79634, 82238, 78958, 79965, 0, 0, 44868, 79025, 74666, 80422, 82970, 81999, 77484, 80537, 0, 0, 0, 44965, 82088, 77418, 86149, 81198, 74623, 83816, 0, 0, 0, 0, 44975, 82733, 78116, 81256, 81187, 82507, 0, 0, 0, 0, 0, 44852, 79584, 79978, 73506, 82019, 0, 0, 0, 0, 0, 0, 45000, 70949, 79449, 86173, 0, 0, 0, 0, 0, 0, 0, 44995, 84151, 74451, 0, 0, 0, 0, 0, 0, 0, 0, 44850, 81141, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44997]
private def index2 : shiftIndexOk points E2 I2 5 = true := by decide
private def lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 5 = true := by decide
private def fast2 : SevenPointCertificate.groupRows E2
    (SevenPointCertificate.resZ E2 A2 B2 w2) = true := by decide +kernel
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true :=
  SevenPointCertificate.shiftRow_of_fast E2 A2 B2 w2 _ lengths2
    (SevenPointCertificate.fast_of_group _ _ fast2)

/-! Shift 6. -/
private def E3 : List Nat := [0, 1, 2, 3, 7, 8, 9, 10, 14, 20]
private def I3 : List (Nat × Nat) := [(0, 4), (1, 5), (2, 6), (3, 7), (5, 10), (6, 11), (7, 8), (8, 13), (11, 12), (14, 1)]
private def A3 : List (List Int) := [
  [50, 106], [711, -111], [927, 104, -951], [49, 728, -4261],
  [613, -1537], [-1119, 425], [117, -10216, -4338, -3967], [-5313, 1243, 7315],
  [658, -1131], [-4134, -2544], [], [-819, 52, 836],
  [-74, 1002, -5598], [1284, -2507, -1187], [-912, 327], [-117, -9819, -4005, -3819],
  [8960, -1197, 6603, 5149], [-4842, -887, -6686, 9631], [-5316, 1249, 7439], [],
  [], [], [377, -178, -185], [285, -79],
  [26, -8911, -3765, -3494], [6979, -955, 4692, 4094], [-2387, -1213], [781, -1381, 7680],
  [-4947, -251, -6697, 10099], [], [], [],
  [], [-431, 71], [8497, -1260, 5865, 5009], [-969, -460],
  [371, -755], [814, 716], [1434, -2694, 13049], [-1236, -48],
  [], [], [], [],
  [-562, 768], [-7239, 1643, 9939], [-4396, -219, -5618, 8373], [-493, 507],
  [], [-29, -270, -30], [], [],
  [], [], [], [-1980, -530, -2773, 4054],
  [945, -2196, 9582], [-66, -682], [-1000, 1062], [75, 384, -2301],
  [], [], [], [],
  [], [], [257, 401], [],
  [594, 580], [185, -499, -214], [], [],
  [], [], [], [],
  [], [-3946, -2421], [], [14716, -2158, 10937, 8491],
  [], [], [], [],
  [], [], [], [],
  [-1963, 4], [80, -18797, -7881, -7298], [], [],
  [], [], [], [],
  [], [], [], []]
private def B3 : List (List Int) := [
  [], [], [], [-7804, -15015, -14150, 22675],
  [], [], [], [],
  [], [-669, -6465, -9390, 27989], [-5470, -4008, 19318, -7253, -1667, -21938], [],
  [], [], [], [],
  [], [], [], [21518, 1089, 3155, 14653, -12915, 306],
  [-6401, -12073, -11043, 18192], [301, -2952, 14626, -3483, 897, -22110], [], [],
  [], [], [], [],
  [], [6585, 3798, -25841, 6935, -6596, 3439], [], [-6641, -12058, -10766, 18306],
  [-4068, -3868, 18539, -6291, -840, -22449], [], [], [],
  [], [], [], [-20906, -15821, 10857, -11119],
  [6295, 3637, -25927, 6963, -6632, 3277], [20380, 268, 3022, 13178, -12272, 175], [-737, -5167, -8088, 23639], [23726, -17348],
  [], [], [], [],
  [], [21300, -1670, 11192], [-17752, -13257, 9143, -9460], [5385, 2236, -24938, 6567, -5736, 2995],
  [19875, 901, 2947, 13715, -12830, 100], [-577, -5604, -8268, 24665], [-1003, -2490, 15457, -1687, -588, -22307], [],
  [], [], [], [13824, -20586, 1709],
  [20529, -15096], [-17289, -12971, 8827, -9280], [5950, 2602, -24738, 7340, -7151, 3899], [20525, 818, 2977, 14357, -13180, 131],
  [-6547, -12753, -12167, 19180], [-1282, -2758, 15631, -2805, -285, -21832], [], [],
  [], [19995, 9036, -7788], [-28296, 4570], [19481, 8786, -7586],
  [13985, -21172, 1690], [19218, -1494, 10156], [-18961, -14092, 10173, -9915], [6754, 3376, -24068, 5812, -7034, 3244],
  [20485, 1144, 2942, 14230, -12521, 207], [], [-4677, -4678, 19803, -8393, -72, -23042], [],
  [19791, 8889, -7744], [13015, -19288, 1623], [21102, -1705, 11076], [-13393, -24472],
  [4995, 2496, -25755, 7314, -4712, 3288], [19128, 813, 2812, 13276, -12414, 89], [-651, -6016, -8165, 24741], [],
  [], [], [], [],
  [], [], [], [],
  [], [-26787, 4287], [-13633, -25130], []]
private def w3 : List Nat := [44999, 72182, 87929, 69028, 78449, 86729, 80585, 74756, 93380, 73130, 0, 44930, 82153, 87506, 82510, 76601, 80847, 86202, 88538, 77211, 0, 0, 44989, 74023, 82136, 77717, 80923, 84589, 82885, 78551, 0, 0, 0, 44989, 70140, 84519, 79431, 96205, 72106, 73479, 0, 0, 0, 0, 44953, 74958, 77875, 81979, 80949, 90908, 0, 0, 0, 0, 0, 43582, 78214, 83471, 84651, 88835, 0, 0, 0, 0, 0, 0, 44988, 80554, 84193, 92877, 0, 0, 0, 0, 0, 0, 0, 43926, 68135, 62555, 0, 0, 0, 0, 0, 0, 0, 0, 44807, 55693, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index3 : shiftIndexOk points E3 I3 6 = true := by decide
private def lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 6 = true := by decide
private def fast3 : SevenPointCertificate.groupRows E3
    (SevenPointCertificate.resZ E3 A3 B3 w3) = true := by decide +kernel
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true :=
  SevenPointCertificate.shiftRow_of_fast E3 A3 B3 w3 _ lengths3
    (SevenPointCertificate.fast_of_group _ _ fast3)

/-! Shift 7. -/
private def E4 : List Nat := [0, 1, 2, 6, 7, 8, 9, 13, 14, 20]
private def I4 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (4, 10), (5, 11), (6, 8), (7, 9), (10, 12), (11, 13), (14, 2)]
private def A4 : List (List Int) := [
  [], [-127, -589], [-141, -357, -155], [-455, -182],
  [-19, -150], [-4416, 8554, -4609, -4359], [12775, -4251, -9017, 3415], [-153, -891, -4038],
  [3416, 11997, 4329, 12310], [], [], [634, 2398, 805],
  [160, 2108], [452, -2583], [-2395, 4716, -2539, -2550], [13152, -4491, -9281, 3550],
  [3152, -1480], [3010, 8188, 3516, 9039], [2230, 1345, -4417, 10637], [480, 84],
  [], [], [725, 537], [-4267, 8333, -4644, -4323],
  [5554, -1664, -3986, 1576], [5578, -2804], [-283, -76], [1707, 1203, -4279, 9313],
  [-1376, 2258, -691], [-358, -1445], [], [],
  [], [1600, 538], [-583, -1511, -5978], [3992, 12279, 4576, 13153],
  [2518, 1510, -4680, 11607], [], [-118, 1507, -586], [-331, -2426],
  [], [], [], [],
  [-15, 406, -219, 306], [1392, 967, -3050, 7023], [2312, -2003, 803], [-195, 3620, -1216],
  [1731, 80], [1876, 6158, 1957], [], [],
  [], [], [], [1501, -3083, 911],
  [2099, 659], [-874, -2], [-368, 752], [131, 1521],
  [], [], [], [],
  [], [], [-55, -434, -2089], [54, 1011],
  [], [1052, -1374], [], [],
  [], [], [], [],
  [], [-162, 146], [-609, -2509], [-7093, 13853, -7690, -7192],
  [], [], [], [],
  [], [], [], [],
  [], [11628, -3878, -8245, 3062], [], [],
  [], [], [], [],
  [], [], [], [-2, 270, -72]]
private def B4 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [7898, -6810, 5685, 25596, 11250], [14268, -10023, 9635, -6124, -15326, -13348], [],
  [], [], [], [],
  [], [], [], [-5245, 19289, -9716, -6433, -9374, -15588],
  [-16922, -14074, -11078, 13218], [13704, -10007, 9135, -5297, -14292, -12418], [], [],
  [], [], [], [],
  [], [5992, -8245, 1190, 4860, -23121, -11831], [-4203, 16783, -7963, -7004, -9688, -15546], [4942, -9790, 4913, 23412, 5716],
  [-13781, -1989, -21054], [], [], [],
  [-19638, -16109, -12895, 15095], [], [], [1219, 3627, -27696],
  [6185, -8453, 1811, 4993, -22880, -11812], [-4714, 18486, -8499, -5189, -8516, -13176], [6516, -6501, 4924, 22443, 9125], [14359, -9921, 10823, -5719, -15919, -14278],
  [], [], [], [],
  [], [-23043, -5669, 4423, 3524], [8945, 16145, 3641], [6394, -7883, -180, 4698, -21737, -11203],
  [-4904, 16775, -9159, -7067, -9457, -16894], [-14883, -12604, -9308, 11987], [14332, -10089, 7077, -6204, -13025, -11676], [],
  [], [], [], [5285, -12167, -20256],
  [-15037, -2192, -23124], [11532, 20438, 4616], [5795, -8571, 1024, 4285, -22992, -11913], [],
  [-15008, -12025, -9979, 11241], [15484, -11201, 8912, -6428, -15174, -13197], [], [],
  [], [-19268, -214], [5644, -13018, -21758], [-23170, -5638, 4191, 2818],
  [1151, 2741, -22692], [6443, -7624, 553, 5104, -21259, -10922], [-4672, 17469, -9099, -8342, -10652, -18097], [6881, -4571, 4645, 20640, 10153],
  [-15740, -2240, -23766], [], [], [],
  [-21423, -293], [4556, -10510, -17405], [-27380, -6633, 4640, 2480], [12178, 21828, 4884],
  [5809, -8393, 1751, 4666, -22738, -11748], [-4405, 18653, -8367, -6909, -9968, -15120], [6563, -10157, 5770, 26983, 8256], [13212, -9000, 10448, -5250, -15042, -13611],
  [], [], [], [],
  [], [], [], [],
  [], [-31503, -7642, 5047, 2092], [1007, 4079, -28290], []]
private def w4 : List Nat := [45000, 77610, 80897, 82620, 79950, 95655, 68004, 85406, 80753, 73860, 0, 44659, 81880, 83394, 82490, 69247, 90792, 81782, 91318, 76676, 0, 0, 44959, 81747, 82603, 77343, 80144, 88340, 78558, 79714, 0, 0, 0, 44857, 72494, 71430, 59770, 85138, 87436, 80614, 0, 0, 0, 0, 44982, 81835, 89709, 73250, 80646, 87981, 0, 0, 0, 0, 0, 44368, 75239, 89016, 79312, 90569, 0, 0, 0, 0, 0, 0, 44770, 79069, 71211, 101285, 0, 0, 0, 0, 0, 0, 0, 44997, 79476, 48309, 0, 0, 0, 0, 0, 0, 0, 0, 45000, 67718, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44995]
private def index4 : shiftIndexOk points E4 I4 7 = true := by decide
private def lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 6 = true := by decide
private def fast4 : SevenPointCertificate.groupRows E4
    (SevenPointCertificate.resZ E4 A4 B4 w4) = true := by decide +kernel
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true :=
  SevenPointCertificate.shiftRow_of_fast E4 A4 B4 w4 _ lengths4
    (SevenPointCertificate.fast_of_group _ _ fast4)

/-! Shift 8. -/
private def E5 : List Nat := [0, 1, 3, 6, 7, 8, 13, 20]
private def I5 : List (Nat × Nat) := [(0, 6), (1, 7), (3, 4), (4, 11), (5, 8), (6, 9), (10, 13), (14, 3)]
private def A5 : List (List Int) := [
  [], [134, 138, -423], [750, -79], [-1574, -9663],
  [-112, 124], [3415, 4328, -4970], [-41, 221], [],
  [], [-398, -54], [], [246, 355],
  [4283, 5249, -6213], [2352, -2234], [323, -2324, 1190], [-110, -399],
  [], [], [-950, 1413, 1527], [1829, -1804],
  [], [-1681, -10324], [-2385, -6428], [],
  [], [], [], [],
  [582, 650], [-305, -2208, 1326], [], [-6840, 9241, 11704],
  [], [], [], [],
  [-575, -980, 739], [], [-1884, -2836], [828, 147],
  [], [], [], [],
  [], [470, 1149], [], [-944, 87],
  [], [], [], [],
  [], [], [-120, -456], [4955, 6396, -7265],
  [], [], [], [],
  [], [], [], [502, 420]]
private def B5 : List (List Int) := [
  [], [], [-23344, -18036, -6347], [],
  [], [], [], [-12301, 6393, -25621, -17116],
  [-18031, -13129, 11168], [], [], [],
  [], [], [], [19428, 13306, 707, 10159],
  [], [-20468, -15933, -5576], [], [],
  [], [], [], [5970, -5927, 25322],
  [20913, 14218, 669, 10832], [-9516, 5006, -20255, -13471], [6716, -6041, 27118], [],
  [], [], [], [],
  [23164, 5546, 17430], [23712, 16071, 678, 12336], [], [-21465, -15651, 13340],
  [], [], [], [-6170, 28438, 492],
  [4804, -4718, 20264], [23117, 5434, 17078], [-11151, 5913, -23054, -15503], [-22746, -17581, -6182],
  [-19069, -14279, 12285], [], [], [17051, -17551],
  [17772, -18290], [-6158, 28355, 453], [], [23970, 5583, 17819],
  [19373, 13206, 760, 10124], [-10022, 4858, -19983, -13375], [], [],
  [], [], [], [],
  [], [], [-5679, 26966, 460], []]
private def w5 : List Nat := [45000, 88877, 74443, 77343, 76440, 94446, 87478, 62921, 0, 44990, 84805, 84622, 67115, 76694, 77546, 87081, 0, 0, 44737, 78820, 120000, 67972, 117648, 84401, 0, 0, 0, 45000, 75778, 76428, 73837, 106540, 0, 0, 0, 0, 44907, 84078, 86780, 77612, 0, 0, 0, 0, 0, 44922, 84887, 90014, 0, 0, 0, 0, 0, 0, 44988, 76106, 0, 0, 0, 0, 0, 0, 0, 44977]
private def index5 : shiftIndexOk points E5 I5 8 = true := by decide
private def lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 4 = true := by decide
private def fast5 : SevenPointCertificate.groupRows E5
    (SevenPointCertificate.resZ E5 A5 B5 w5) = true := by decide +kernel
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true :=
  SevenPointCertificate.shiftRow_of_fast E5 A5 B5 w5 _ lengths5
    (SevenPointCertificate.fast_of_group _ _ fast5)

/-! Shift 9. -/
private def E6 : List Nat := [0, 2, 3, 6, 7, 9, 11, 16]
private def I6 : List (Nat × Nat) := [(0, 7), (2, 4), (3, 5), (4, 8), (5, 9), (7, 10), (9, 12), (13, 14)]
private def A6 : List (List Int) := [
  [-57, 29], [4370, -4704], [], [-4422, -2228],
  [-3144, -7788, -3481], [12366, -2400, -4293], [1806, 1170], [],
  [], [], [-114, -80], [],
  [18169, -3606, -6238], [-3945, -1603], [-355, 1254, -783], [1335, -1462],
  [], [], [], [34321, -6661, -11900],
  [], [-5017, -12278, -6543], [-7188, 886], [],
  [], [], [], [],
  [-1986, 6958, -4370], [], [], [-2993, 1651],
  [], [], [], [],
  [-2560, 428], [3160, 1935], [863, -929], [],
  [], [], [], [],
  [], [380, -997, 714], [], [],
  [], [], [], [],
  [], [], [-931, 555], [5700, -5844],
  [], [], [], [],
  [], [], [], [-838, -2139, -980]]
private def B6 : List (List Int) := [
  [], [], [-20814, -20193, 3002, -4344], [],
  [], [], [], [6159, -23837, -17046],
  [-19172, -18391, 3018, -4719], [], [], [],
  [], [], [], [24613, -6842],
  [], [-11209, -6866], [], [],
  [], [], [], [-28134, 375],
  [-9669, 2438], [-6306, 17446, 8305, -13927], [], [],
  [], [-23651, -22990, 3628, -6102], [], [],
  [5322, 13889, -22401], [9108, -10269, -27259], [-7333, 19584, 9456, -16225], [-11862, -7689],
  [], [], [], [],
  [-6888, 19028, 9078, -15237], [5002, 13298, -21237], [-11143, 2803], [],
  [-17255, -16394, 2466, -2764], [], [], [],
  [24622, -6903], [5889, -23853, -16981], [], [8830, -9953, -26398],
  [-7115, 19720, 9359, -15676], [6330, 15935, -26292], [], [],
  [], [], [], [],
  [4738, -20847, -14736], [-27121, 284], [8023, -9068, -24062], []]
private def w6 : List Nat := [44998, 81078, 76556, 113802, 79714, 74936, 87073, 75164, 0, 45000, 111358, 89646, 54322, 86449, 75282, 87173, 0, 0, 45000, 51802, 80501, 102461, 117377, 80416, 0, 0, 0, 45000, 106434, 63084, 76305, 119415, 0, 0, 0, 0, 44662, 90302, 81277, 86290, 0, 0, 0, 0, 0, 44916, 70736, 83218, 0, 0, 0, 0, 0, 0, 44940, 80387, 0, 0, 0, 0, 0, 0, 0, 44687]
private def index6 : shiftIndexOk points E6 I6 9 = true := by decide
private def lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 4 = true := by decide
private def fast6 : SevenPointCertificate.groupRows E6
    (SevenPointCertificate.resZ E6 A6 B6 w6) = true := by decide +kernel
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true :=
  SevenPointCertificate.shiftRow_of_fast E6 A6 B6 w6 _ lengths6
    (SevenPointCertificate.fast_of_group _ _ fast6)

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 3, 6, 10, 15, 16]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (3, 10), (4, 13), (8, 14), (12, 0), (13, 1)]
private def A7 : List (List Int) := [
  [-1737, 2808], [16441, -10587, 10766], [], [2202, -19932],
  [], [], [22976, -3461, 7930], [],
  [], [], [444, -1215], [],
  [31051, -4648, 10789], [], [], [],
  [6375, -3886, 4116], [], [], [],
  [], [], [], [],
  [], [30819, -4601, 10714], [], [],
  [], [], [], [],
  [], [-4019, 6715], [13914, -8809, 8621], [],
  [], [], [], [],
  [], [2021, -19071], [], [],
  [], [], [], [],
  [218, -656]]
private def B7 : List (List Int) := [
  [], [], [-25356, -11632], [],
  [], [-11480, 25430, 3585, -5514], [2573, -12763, 16405], [491, 584],
  [], [], [], [],
  [], [-11299, 24181, 3061, -5221], [], [-19886, -9069],
  [], [], [], [],
  [-16209, 21968], [-198, -1657], [11045, 3637], [],
  [], [], [], [],
  [-11422, 23653, 3202, -5452], [2414, -13038, 16657], [-14070, 18824], [],
  [], [], [], [],
  [], [], [2060, -11025, 14165], [9911, 3289],
  [], [], [], [],
  [], [-11859, 25900, 3498, -5385], [-150, -1429], [479, 531],
  []]
private def w7 : List Nat := [44454, 95054, 81088, 99752, 83504, 78913, 67929, 0, 45000, 96115, 113155, 97336, 64889, 82549, 0, 0, 41364, 120000, 92384, 120000, 82733, 0, 0, 0, 45000, 65709, 103677, 77365, 0, 0, 0, 0, 45000, 111485, 102619, 0, 0, 0, 0, 0, 45000, 101583, 0, 0, 0, 0, 0, 0, 44976]
private def index7 : shiftIndexOk points E7 I7 10 = true := by decide
private def lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 4 = true := by decide
private def fast7 : SevenPointCertificate.groupRows E7
    (SevenPointCertificate.resZ E7 A7 B7 w7) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7
    (SevenPointCertificate.fast_of_group _ _ fast7)

/-! Shift 11. -/
private def E8 : List Nat := [0, 2, 3, 9, 14, 15, 16, 20]
private def I8 : List (Nat × Nat) := [(0, 9), (2, 10), (3, 11), (7, 12), (11, 14), (12, 1), (13, 2), (14, 4)]
private def A8 : List (List Int) := [
  [3773, -529, -4408], [], [], [-1496, -1968],
  [], [4517, -206], [], [16425, 8409],
  [], [119, 146, 42], [12972, -2168, -15178], [6414, -582],
  [2054, -154], [], [4851, 3670, -11494], [],
  [], [], [], [-100, -270],
  [], [13468, 10365, -31633], [], [8024, -1225],
  [], [], [], [],
  [8683, 6844, -20558], [], [14146, 7236], [633, 178, -179],
  [], [], [], [],
  [2436, 272], [-722, -36, 317], [5504, -970, -6886], [-1845, -2532],
  [], [], [], [],
  [], [], [7911, -663], [],
  [], [], [], [],
  [], [], [-143, -383], [489, 12],
  [], [], [], [],
  [], [], [], [1842, -72]]
private def B8 : List (List Int) := [
  [], [], [-19166, 20386], [],
  [], [], [-27796, 7536, -722], [15246, -21052, 6198],
  [-16713, 17791], [], [], [],
  [], [-7257, -1788, -17259, 27593], [-11312, 12095, 16290, 12749], [11301, -8705, 28121],
  [], [-13716, -202], [], [],
  [], [], [-6393, -1222, -15810, 24697], [],
  [1411, -20220], [9142, -7225, 22535], [-57, 9814], [],
  [], [], [], [-30115, 8151, -763],
  [-25114, 6632, -448], [-4959, -1025, -12568, 19764], [-11223, 12399, 16189, 12675], [16354, -23303, 6723],
  [], [], [], [],
  [], [], [], [-10587, 11422, 15311, 11962],
  [-41, 10385], [], [], [],
  [], [], [], [-5583, -1142, -14152, 21827],
  [9347, -7339, 23071], [-9484, -157], [], [],
  [], [], [], [],
  [-12608, 13473, 18080, 14166], [16273, -23847, 6702], [1419, -20067], []]
private def w8 : List Nat := [43302, 90207, 80853, 99151, 86255, 118977, 78503, 67272, 0, 44997, 90423, 85744, 91077, 64244, 76435, 70285, 0, 0, 45000, 115179, 84878, 55523, 74886, 116704, 0, 0, 0, 45000, 49969, 88996, 71917, 71278, 0, 0, 0, 0, 44698, 114575, 82391, 76105, 0, 0, 0, 0, 0, 45000, 112348, 76079, 0, 0, 0, 0, 0, 0, 44991, 99753, 0, 0, 0, 0, 0, 0, 0, 44830]
private def index8 : shiftIndexOk points E8 I8 11 = true := by decide
private def lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 4 = true := by decide
private def fast8 : SevenPointCertificate.groupRows E8
    (SevenPointCertificate.resZ E8 A8 B8 w8) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8
    (SevenPointCertificate.fast_of_group _ _ fast8)

/-! Shift 12. -/
private def E9 : List Nat := [1, 2, 3, 8, 9, 13, 15, 16, 20]
private def I9 : List (Nat × Nat) := [(1, 10), (2, 11), (3, 8), (6, 12), (7, 13), (10, 14), (12, 2), (13, 3), (14, 5)]
private def A9 : List (List Int) := [
  [], [764, 771, 603], [6635, 18621, -16105, 14171], [],
  [1186, -1816, -1443], [], [-332, 299], [-874, 21799, 12749],
  [284, 451], [], [1385, 2957, -3082, 1894], [],
  [731, -989, -814], [5083, 8417, -841], [278, 130], [-355, 8290, 4799],
  [-891, 386], [], [], [],
  [], [5318, 8870, -795], [784, -613], [-2947, 15887, -1016],
  [-838, 255], [], [2290, -690], [],
  [], [], [-908, 5036, -321], [],
  [-2387, 2438], [392, -63], [667, -488], [278, 284, 227],
  [], [], [], [],
  [], [-530, 17937, 10677], [579, -262], [],
  [6302, 16200, -14761, 12217], [], [], [],
  [], [], [760, 638], [655, 633, 469],
  [6454, 18368, -16089, 14047], [], [], [],
  [], [], [], [],
  [879, -1766, -1522], [3615, 6047, -550], [275, 144], [],
  [], [], [], [],
  [], [], [1065, -126], [-3025, 18503, -1189],
  [], [], [], [],
  [], [], [], [],
  []]
private def B9 : List (List Int) := [
  [], [], [], [],
  [], [], [15948, 15380, -5226, -16326], [-2125, -2248],
  [-4511, 15724, 12245], [327, 10288, 18235, -13124], [], [],
  [], [], [], [-9382, -18476, -13672, 8966, 14168, -3918],
  [13420, 12877, -4346, -13660], [-5906, -9960, -18041, 18019], [], [-431, 11487, 19901, -13590],
  [], [], [], [],
  [-16694, -17030, -17502], [-8780, -16929, -11818, 8682, 13601, -3997], [-639, 20130, -11958], [-6790, -12980, -23297, 22658],
  [-6833, 22062, 18274], [17812, 19109, -6343], [], [],
  [], [], [], [-14894, -15090, -15563],
  [-405, 13197, -7805], [-4505, -8748, -15800, 15315], [-5553, 17783, 14846], [139, 12473, 22258, -15445],
  [], [], [], [],
  [], [-7949, -16365, -11723, 8059, 13169, -3725], [15876, 15225, -5788, -16566], [-1923, -1586],
  [17701, 18938, -6278], [489, -199], [], [],
  [], [], [], [],
  [], [-8461, -16020, -12073, 7904, 12105, -3465], [15971, 15498, -5456, -16658], [-4903, -9174, -16357, 15804],
  [], [], [], [],
  [], [], [-15082, -15442, -15809], [-8544, -17600, -12795, 8395, 13776, -3669],
  [-492, 17001, -10147], [56, 11946, 21073, -14691], [], [],
  [], [], [], [],
  [], [-9762, -18259, -12477, 9152, 14278, -4038], [20688, 21382, -6933], [-51, 183],
  []]
private def w9 : List Nat := [45000, 89385, 77448, 56464, 107896, 83966, 80752, 87594, 99108, 0, 43811, 84356, 76522, 86079, 80405, 69766, 92382, 80787, 0, 0, 45000, 78486, 91576, 106582, 76210, 81015, 92282, 0, 0, 0, 43685, 75521, 83847, 85241, 84172, 85399, 0, 0, 0, 0, 45000, 98183, 79853, 78990, 86531, 0, 0, 0, 0, 0, 44950, 88668, 58625, 75585, 0, 0, 0, 0, 0, 0, 44688, 77370, 73332, 0, 0, 0, 0, 0, 0, 0, 44942, 102350, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index9 : shiftIndexOk points E9 I9 12 = true := by decide
private def lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 6 = true := by decide
private def fast9 : SevenPointCertificate.groupRows E9
    (SevenPointCertificate.resZ E9 A9 B9 w9) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9
    (SevenPointCertificate.fast_of_group _ _ fast9)

/-! Shift 13. -/
private def E10 : List Nat := [0, 1, 2, 3, 7, 8, 15, 20]
private def I10 : List (Nat × Nat) := [(0, 10), (1, 11), (2, 8), (3, 9), (5, 12), (6, 13), (12, 3), (14, 6)]
private def A10 : List (List Int) := [
  [319, 184], [141, 1294], [110, 586, 18], [5632, -1431, -10442],
  [], [902, -268], [-8022, 522], [],
  [], [-67, 580, 224], [5078, -1552, -9628], [-1087, 946],
  [2601, -914], [487, 1461], [], [],
  [], [], [-447, 448], [2664, 1171],
  [426, 1491], [110, 86, -246], [], [-1470, 218],
  [], [], [], [331, -347],
  [16095, -8744, -11535], [], [], [629, -1211],
  [], [], [], [],
  [], [5474, 130], [-823, 121], [18, 2017, 511],
  [], [], [], [],
  [], [], [-554, 1104], [4563, -1024, -8437],
  [], [], [], [],
  [], [], [2439, -1205, -1801], [7302, 187],
  [], [], [], [],
  [], [], [], [1626, -277]]
private def B10 : List (List Int) := [
  [], [], [], [8587, -24016, -15854],
  [], [], [], [-15865, -4731, -16366, -13573],
  [18068, 4747, 11203, -16905], [], [], [],
  [], [], [], [240, 15204, -19672],
  [7579, -21296, -14029], [19467, 5112, 11665, -17331], [], [],
  [], [], [9691, 6771, 23605], [25727, -10547, 10184],
  [], [7676, -21281, -14092], [18221, 4805, 11212, -16677], [],
  [], [], [-20509, 1381, 15878], [15817, -16853],
  [26838, -10880, 10567], [561, 19885, -25227], [-15071, -4297, -15466, -12779], [],
  [], [], [], [11256, 7813, 28321],
  [16448, -17563], [24596, -10329, 9986], [385, 16142, -20592], [-20446, -5752, -20907, -17303],
  [17312, 4652, 10714, -15647], [], [], [-17080, 1190, 13210],
  [], [], [], [],
  [-22274, 1750, 17017], [10935, 7601, 27196], [], [],
  [], [], [], [],
  [], [], [-17886, -5041, -18351, -15122], []]
private def w10 : List Nat := [44992, 81901, 84592, 67765, 72484, 91005, 116768, 83692, 0, 44979, 71877, 84376, 68012, 79312, 120000, 89089, 0, 0, 44979, 81630, 87474, 85756, 85152, 76047, 0, 0, 0, 44987, 96569, 60618, 86268, 93196, 0, 0, 0, 0, 45000, 84452, 80525, 70290, 0, 0, 0, 0, 0, 45000, 74074, 91963, 0, 0, 0, 0, 0, 0, 44467, 71794, 0, 0, 0, 0, 0, 0, 0, 44863]
private def index10 : shiftIndexOk points E10 I10 13 = true := by decide
private def lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 4 = true := by decide
private def fast10 : SevenPointCertificate.groupRows E10
    (SevenPointCertificate.resZ E10 A10 B10 w10) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10
    (SevenPointCertificate.fast_of_group _ _ fast10)

/-! Shift 14. -/
private def E11 : List Nat := [0, 1, 2, 6, 7, 11, 16, 20]
private def I11 : List (Nat × Nat) := [(0, 11), (1, 8), (2, 9), (4, 12), (5, 13), (9, 14), (13, 0), (14, 7)]
private def A11 : List (List Int) := [
  [], [329, -1502], [1227, 17530, 7712, 8201], [-50, 56],
  [-18455, 3709, -6546], [1772, -1788], [], [],
  [], [438, 5506, 2415, 2535], [], [-12392, 2629, -4927],
  [-1048, -1214], [1937, -1600], [546, -120], [],
  [], [], [], [-319, -443],
  [], [1841, 330], [1031, -945], [-15290, -19804, 10123],
  [], [], [], [-52, 477],
  [5161, 866], [225, -26], [-10161, -13658, 6594], [-53, -8],
  [], [], [], [],
  [], [2017, -1553], [], [1282, 20137, 8382, 9293],
  [], [], [], [],
  [], [-1764, -2151, 1208], [661, 13116, 5560, 6201], [354, -532],
  [], [], [], [],
  [], [], [-6203, 1231, -2151], [270, -85],
  [], [], [], [],
  [], [], [], []]
private def B11 : List (List Int) := [
  [], [], [], [],
  [], [], [-5063, -17570, 2778, 18616], [-13848, 16081, -5876, 8155, -23378],
  [9961, -22430, 10397], [], [], [],
  [], [], [-20011, 7179, -12939], [-23583, 5679, -4958],
  [], [9063, -21022, 9784], [], [],
  [], [], [-18473, 11400, -2656], [1654, 1128],
  [-24004, 6597, -5146], [-11751, 14804, -5252, 6700, -20731], [-12586, -11277, -18688], [],
  [], [], [], [-22691, 13941, -3191],
  [432, 258], [-24655, 6587, -5229], [-13843, 16118, -5952, 8120, -23590], [9195, -21110, 9813],
  [], [], [], [],
  [-21881, 13402, -3018], [-22425, 7941, -14885], [-4972, -18219, 3129, 19154], [-12092, 12267, -4954, 7524, -19331],
  [-13529, -12013, -19947], [], [], [],
  [], [], [], [-22815, 8131, -15023],
  [-4860, -17084, 3161, 17906], [-10825, 14032, -4830, 6047, -19258], [], [],
  [], [], [], [],
  [], [-5043, -17805, 3139, 18738], [-10277, -9282, -15348], []]
private def w11 : List Nat := [45000, 84360, 98221, 87688, 100126, 86307, 85569, 65103, 0, 42860, 89010, 67787, 85940, 80308, 89014, 89350, 0, 0, 45000, 88243, 64536, 83158, 95988, 83375, 0, 0, 0, 44987, 87306, 82420, 62719, 84029, 0, 0, 0, 0, 45000, 83414, 87695, 91810, 0, 0, 0, 0, 0, 44539, 70664, 84807, 0, 0, 0, 0, 0, 0, 42767, 98629, 0, 0, 0, 0, 0, 0, 0, 45000]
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
  (3069336, [82150, 72333, 81932, 91112, 85355, 91994, 76641, 74586, 80851, 77341, 53211, 66770, 63047, 74902, 74812, 69649, 63383, 74652, 58261, 68983, 82337, 104619, 77547, 81916, 79117, 95364, 72404, 80445, 69811, 85047, 88096, 80737, 81755, 75739, 70072, 65456, 82931, 73680, 67609, 72689]),
  (3176296, [88855, 68887, 82817, 110318, 68197, 68862, 80993, 114566, 72406, 67536, 93701, 66498, 116505, 92308, 32849, 98857, 69517, 63088, 91653, 94373, 53194, 95342, 87189, 70189, 62647, 82071, 115596, 84428, 70575, 43469, 83198, 72780, 74521, 45693, 96094, 97762, 88748, 116531, 48838, 44645]),
  (2958925, [46666, 87626, 49952, 87052, 113450, 72861, 18603, 58381, 79684, 47094, 115416, 80359, 28155, 76726, 94910, 107962, 67227, 111246, 84878, 87804, 72497, 52970, 69702, 82088, 71189, 83047, 63794, 105096, 40780, 54238, 77173, 72006, 71441, 87369, 89231, 79923, 93684, 68940, 35540, 72165]),
  (2808705, [41597, 84215, 33139, 70093, 83462, 48136, 35649, 67854, 75358, 65317, 78272, 67544, 29889, 67400, 79530, 104401, 70811, 106375, 94057, 98282, 74171, 61814, 54028, 74338, 109859, 67366, 36082, 127101, 46940, 59169, 72169, 55439, 77963, 69634, 61690, 72756, 106673, 73572, 50771, 55789]),
  (3313068, [88667, 29481, 82523, 61590, 76731, 43816, 77570, 55338, 66911, 75619, 110908, 106628, 70172, 86792, 92109, 67652, 114124, 90349, 89421, 57674, 74198, 112182, 58511, 109106, 105193, 77365, 113980, 95479, 126429, 74532, 94405, 103134, 53843, 86897, 80846, 65289, 89941, 71692, 68820, 107151]),
  (2950789, [80110, 46067, 93219, 106766, 88963, 93379, 74938, 83630, 31159, 106143, 86230, 47812, 63376, 81870, 101529, 52217, 70876, 76239, 114590, 48294, 92207, 73832, 68080, 59253, 77409, 46909, 74304, 68345, 86561, 75272, 27468, 21257, 106468, 59307, 94315, 65311, 79458, 71687, 92955, 62984]),
  (3075581, [57961, 79074, 57653, 72912, 133123, 84926, 105766, 78406, 55654, 68590, 105430, 89166, 83655, 77807, 105658, 94897, 100393, 63801, 47669, 82006, 30422, 65050, 79294, 102935, 56624, 92365, 60542, 38784, 71222, 98089, 101762, 53114, 73248, 81005, 44768, 79621, 55272, 81984, 113190, 51743]),
  (3147680, [71832, 74304, 96092, 35654, 55138, 96883, 68814, 78196, 50886, 44481, 81029, 54772, 78308, 80447, 83417, 77481, 74359, 46580, 82187, 93927, 107992, 41718, 109347, 90164, 49105, 84784, 36778, 91662, 94314, 115230, 74037, 104443, 97953, 63549, 78185, 94307, 100289, 112411, 65868, 110757]),
  (2824928, [82416, 74077, 68176, 53898, 61756, 50138, 119079, 29815, 117603, 51588, 89874, 82298, 64420, 90091, 66343, 17445, 38999, 90641, 80036, 89402, 75804, 77468, 77597, 65034, 73081, 57659, 72075, 25033, 40980, 76627, 81024, 60964, 77260, 56925, 64031, 98398, 88427, 81276, 68775, 88395]),
  (3000659, [78992, 87596, 53758, 70161, 68401, 81337, 18109, 76814, 75365, 122233, 92376, 84652, 139744, 53923, 76656, 47456, 41182, 56915, 71126, 81300, 64068, 96686, 71607, 36064, 103029, 67881, 57328, 76241, 57782, 84351, 72541, 99099, 50587, 89886, 86508, 56570, 67370, 87336, 112718, 84911]),
  (2755739, [59508, 79564, 108210, 46601, 53497, 49448, 35249, 89548, 103899, 66259, 39876, 92211, 45237, 63573, 61398, 72346, 77505, 24874, 66700, 72191, 58278, 63075, 71096, 85003, 54683, 93385, 87809, 93023, 79947, 38995, 83990, 38633, 94338, 53330, 83980, 71285, 37342, 44985, 116245, 98623]),
  (2757876, [47635, 112568, 57418, 88183, 45876, 76423, 108227, 51228, 43853, 64727, 54632, 65045, 85687, 57868, 65371, 72856, 118388, 62713, 67403, 48081, 66871, 60867, 64112, 67623, 58201, 78335, 101496, 69418, 48317, 108713, 55739, 98875, 34130, 49829, 110534, 66118, 78920, 32047, 56850, 56699]),
  (2867903, [93843, 71744, 81254, 85764, 43907, 46703, 116340, 15780, 123307, 72736, 90834, 97337, 80156, 79296, 63418, 30562, 57823, 102151, 53949, 87897, 61252, 70991, 73704, 75019, 58317, 48514, 47318, 41169, 60393, 71068, 59764, 71951, 113207, 59227, 46465, 107017, 97170, 67497, 65460, 77599]),
  (2822436, [44202, 96760, 53347, 71307, 57566, 100434, 98405, 70615, 49634, 67743, 48417, 63241, 96489, 88348, 50919, 49457, 127381, 75477, 53609, 45611, 81517, 59001, 45652, 65657, 73390, 79231, 91316, 64475, 70467, 76019, 54232, 108516, 41272, 77925, 102696, 96563, 78941, 37151, 52704, 56749]),
  (3038682, [73209, 39871, 66330, 67493, 54798, 83052, 113770, 106840, 97606, 109112, 69545, 61897, 81267, 58908, 66552, 128467, 55275, 101284, 61449, 76444, 111886, 36733, 89083, 37859, 78171, 86329, 90367, 54587, 78280, 52577, 91918, 64532, 71374, 121968, 61761, 68121, 50895, 61283, 53482, 104307])
]
private def row1 : MatrixRow := [
  (3076543, [83112, 66452, 73837, 77251, 94016, 78635, 75069, 86886, 83040, 79622, 49246, 67816, 70862, 71952, 80099, 59665, 70462, 72486, 67530, 74649, 76174, 93675, 84687, 96349, 84114, 89103, 62646, 79529, 69282, 82682, 93187, 79156, 77110, 81230, 85257, 79037, 80336, 69263, 62348, 68691]),
  (3134373, [81594, 84229, 88641, 114676, 64229, 61573, 78504, 123761, 70789, 45185, 86304, 73371, 130412, 103837, 51022, 73462, 48754, 75134, 83234, 86325, 36963, 63680, 87253, 78933, 70430, 86659, 115480, 94254, 74588, 48407, 79681, 74589, 82163, 62679, 85829, 72618, 87136, 111017, 53662, 43316]),
  (3010018, [35755, 92461, 63351, 73665, 121496, 81128, 31391, 61554, 95221, 65959, 102010, 59169, 28262, 71952, 74961, 102929, 62631, 133742, 85368, 97492, 80813, 75509, 58304, 71966, 71086, 65394, 70122, 101431, 33020, 51365, 76752, 73618, 69780, 74949, 77241, 58364, 117803, 78075, 75927, 88002]),
  (3134361, [67332, 59545, 106723, 62662, 49506, 85305, 109308, 71586, 89108, 72626, 86324, 71395, 80568, 97568, 51509, 122262, 56119, 88120, 71232, 89608, 96764, 48701, 107669, 58526, 126221, 90098, 68721, 80904, 70859, 88523, 80425, 52100, 59350, 129954, 87126, 75163, 45467, 35130, 72704, 71550]),
  (3169017, [55159, 24649, 99514, 39849, 75740, 45575, 71043, 65260, 85665, 76977, 92530, 93340, 80496, 84565, 104510, 56738, 114168, 99985, 101326, 74362, 75524, 112193, 68803, 82825, 85516, 87759, 100758, 83724, 118567, 75934, 65544, 93771, 27995, 84392, 59758, 71823, 81085, 101330, 82181, 68084]),
  (2893489, [94328, 52186, 109823, 118931, 81619, 99529, 73815, 86073, 53385, 90942, 99264, 50412, 58513, 93045, 112435, 44503, 68338, 42603, 81197, 60089, 102363, 58508, 46401, 76293, 76585, 48305, 57608, 60993, 91145, 64860, 37728, 38954, 78067, 71827, 83916, 40445, 76355, 70513, 69762, 71831]),
  (3096343, [59080, 86780, 61916, 74990, 118288, 85599, 115385, 58503, 68839, 70973, 97879, 82787, 88602, 79398, 100648, 98642, 95072, 58593, 75494, 66058, 19436, 63528, 45491, 79550, 66623, 108911, 51902, 65182, 85582, 95982, 100834, 56074, 113894, 84265, 38680, 77005, 53980, 94853, 100482, 50563]),
  (2777659, [42484, 98597, 77005, 87558, 48954, 95045, 86312, 68245, 41524, 66386, 49561, 61868, 83856, 58895, 66698, 64671, 107653, 80985, 57970, 44470, 71088, 59368, 28070, 65600, 54123, 66022, 99473, 53925, 49223, 111233, 73758, 104785, 42651, 65188, 110092, 89422, 74457, 43303, 57950, 69191]),
  (2908250, [78191, 76425, 62718, 65842, 37534, 34489, 122732, 24486, 118837, 80129, 82418, 95695, 79074, 89326, 79900, 27418, 54486, 89301, 63580, 84342, 74593, 74506, 82258, 77975, 67053, 59018, 58848, 39822, 52391, 61225, 75814, 59902, 99900, 57858, 64860, 111060, 97075, 87626, 66829, 92714]),
  (3209960, [96257, 141019, 55269, 72798, 91126, 89505, 75176, 74955, 96983, 64895, 55866, 65920, 67648, 88360, 105881, 86660, 68507, 73906, 100781, 87032, 116451, 105370, 78867, 69848, 61503, 28999, 111243, 79397, 103608, 80660, 68824, 86481, 89321, 100683, 48113, 88596, 30426, 73607, 71620, 57799]),
  (2588954, [65855, 57549, 77156, 31922, 67081, 51082, 37576, 94569, 75486, 43444, 32491, 95678, 45609, 52577, 46636, 83423, 70222, 40112, 81945, 71779, 58990, 72480, 52282, 61625, 61990, 75129, 83818, 57592, 86787, 40308, 88551, 39226, 85324, 53086, 84882, 69806, 39756, 60769, 103615, 90746]),
  (2949119, [83606, 71694, 20239, 84632, 58888, 90816, 19807, 69147, 77754, 116828, 99007, 81218, 112996, 53489, 79015, 68207, 55934, 37611, 54694, 76866, 58896, 99276, 88770, 33058, 101609, 75282, 75433, 66862, 58387, 90421, 60452, 107223, 65402, 72740, 74599, 69770, 88105, 57711, 115816, 76859]),
  (2736652, [99654, 78887, 75008, 61520, 36105, 40627, 109806, 41987, 96120, 83680, 96123, 94074, 63686, 61732, 56825, 29093, 50206, 101510, 56180, 67975, 59944, 65250, 89350, 87157, 64948, 36986, 42289, 61281, 49365, 67044, 73025, 59111, 77079, 56589, 40935, 111428, 84001, 78632, 55487, 75953]),
  (3298627, [84841, 26020, 97788, 66609, 78563, 21729, 83974, 65264, 58742, 79012, 97803, 108419, 68709, 79424, 109257, 71431, 103873, 113228, 88990, 48061, 74374, 91766, 85658, 85296, 89331, 74788, 116879, 89892, 114303, 78977, 86469, 126164, 54658, 87098, 79014, 68674, 90709, 85845, 90458, 76537])
]
private def row2 : MatrixRow := [
  (3047979, [94317, 71743, 64467, 67505, 82724, 84421, 72475, 77194, 83153, 76633, 43041, 85012, 81076, 71148, 74572, 63680, 80740, 79703, 76508, 77451, 69518, 80878, 78689, 78926, 79579, 92203, 63410, 86714, 76284, 83933, 88305, 61991, 77861, 85831, 73474, 71561, 93576, 65203, 69350, 63130]),
  (3199026, [78823, 102652, 107469, 106644, 90767, 52415, 85581, 131852, 82586, 67792, 90494, 54154, 134597, 92189, 21000, 67943, 73050, 57206, 75279, 68094, 54671, 92592, 79874, 91508, 100178, 89550, 107069, 81991, 67002, 43327, 69492, 56835, 63342, 56243, 85373, 85369, 106989, 113036, 50160, 63838]),
  (3159683, [87990, 73639, 95672, 25584, 69464, 106603, 68359, 92154, 56125, 56945, 82020, 59461, 79776, 84296, 87543, 81359, 98843, 41489, 79770, 87899, 96004, 35454, 94134, 74456, 50768, 73034, 57399, 93074, 84173, 108260, 79844, 98549, 89330, 57580, 61844, 99390, 94842, 109340, 65048, 122169]),
  (3114188, [58754, 55378, 100540, 67508, 53976, 91332, 99224, 74759, 90619, 110101, 88550, 68802, 75638, 90883, 63159, 114280, 48970, 66680, 68399, 61782, 98216, 56667, 93251, 46012, 90518, 82373, 76578, 82638, 84030, 71422, 103132, 54036, 67355, 145835, 90704, 76835, 48114, 61149, 53617, 82372]),
  (3228282, [63647, 23540, 87874, 71613, 71658, 27773, 90391, 72768, 71507, 66575, 85468, 100860, 79064, 67273, 107424, 58715, 112787, 97532, 119546, 60037, 65121, 85135, 70911, 79508, 83926, 74517, 101899, 87647, 117390, 65912, 83731, 117908, 61178, 99429, 70853, 72898, 90813, 83336, 95043, 85075]),
  (2905956, [85940, 46718, 69777, 109706, 69181, 84248, 78546, 74255, 47545, 108627, 81559, 57429, 77156, 93127, 107300, 62101, 97896, 70119, 83081, 68676, 114342, 60204, 47228, 80515, 75565, 36271, 52752, 79676, 84356, 62185, 24968, 14474, 80566, 64219, 87374, 41745, 90183, 80358, 85946, 70042]),
  (2772288, [53272, 56058, 81600, 73722, 61935, 55120, 44567, 70468, 114716, 39998, 25337, 88769, 54090, 69653, 56872, 99903, 76536, 36903, 67636, 72023, 65987, 71971, 73993, 94212, 55633, 68632, 75566, 71249, 81451, 50112, 71856, 63081, 82182, 52996, 103140, 52947, 39210, 79320, 129157, 90415]),
  (2891523, [42453, 96404, 73756, 92328, 38484, 106149, 103279, 68155, 49609, 74768, 51780, 73751, 76507, 63724, 70052, 68818, 103878, 80566, 45088, 71262, 87405, 71721, 25448, 70410, 54345, 79248, 111043, 76405, 54876, 96458, 85047, 111150, 42028, 48922, 97564, 75938, 82800, 32196, 65704, 72004]),
  (2927854, [94746, 78665, 51866, 69218, 79734, 71253, 46604, 58806, 60397, 113709, 91480, 65026, 118231, 65076, 82640, 52238, 28288, 41459, 77600, 101318, 66281, 79078, 65444, 53898, 104419, 78678, 54586, 77329, 45612, 62907, 85423, 124420, 50660, 71321, 67156, 55519, 60803, 66062, 110725, 99179]),
  (3299972, [84416, 146425, 78404, 93394, 93626, 76499, 59143, 75197, 103887, 79543, 55905, 72594, 88056, 58755, 90452, 86629, 81899, 89455, 106231, 87768, 118398, 101473, 83527, 83537, 78409, 21972, 99190, 69308, 98106, 98637, 83873, 74436, 82894, 90439, 55793, 90849, 35602, 75717, 82415, 67119]),
  (3144010, [128260, 131850, 74365, 81240, 63996, 94232, 75366, 91926, 95222, 77421, 69190, 78326, 35233, 65354, 79775, 91396, 67442, 81326, 106609, 64591, 81590, 113174, 76340, 94705, 74989, 19409, 83515, 71157, 93257, 89037, 74367, 92859, 66700, 85366, 45974, 86637, 31271, 86961, 67870, 55712]),
  (2899788, [84508, 74893, 48628, 65367, 64180, 83810, 23128, 54945, 70655, 96581, 92933, 70599, 127365, 46850, 92458, 67080, 41655, 65328, 53270, 59717, 63521, 114866, 83292, 26301, 109238, 77736, 65712, 60702, 50835, 90453, 59885, 102089, 70621, 68755, 83504, 55717, 57420, 89324, 97140, 88727]),
  (2990042, [105728, 50300, 95808, 98732, 87430, 108459, 84424, 87396, 43613, 106586, 92898, 74334, 44424, 80239, 90822, 49461, 65928, 79458, 86457, 88311, 94684, 54250, 54513, 69966, 87544, 68605, 85055, 72003, 91203, 78013, 0, 25837, 93214, 54847, 91081, 45080, 83276, 75068, 81493, 63502])
]
private def row3 : MatrixRow := [
  (3095974, [70871, 71056, 72544, 87264, 68710, 85443, 74849, 72537, 78535, 70725, 78587, 71011, 73326, 60832, 93186, 74055, 72066, 68781, 59310, 85777, 79591, 86314, 77085, 80883, 81102, 83634, 90197, 73598, 84012, 82548, 106660, 79776, 88879, 69306, 89099, 78242, 80163, 66576, 52498, 76346]),
  (3027722, [39975, 79319, 71767, 72953, 116767, 97713, 89742, 45526, 53761, 82804, 99322, 57192, 104477, 68991, 90245, 87911, 78801, 59115, 75154, 53831, 23390, 70560, 78609, 107112, 41439, 100368, 54332, 48805, 91963, 75570, 96939, 68248, 106895, 126426, 38807, 69545, 62504, 91976, 110409, 38459]),
  (3142509, [83779, 69382, 100683, 36227, 45751, 115626, 67705, 100843, 51500, 46523, 74345, 74322, 82440, 62963, 88354, 82879, 85770, 61463, 84620, 97917, 86830, 32242, 106754, 81935, 53278, 68565, 40420, 102275, 73834, 114059, 64648, 94956, 86574, 56736, 49327, 88119, 108086, 118489, 70115, 132175]),
  (3238947, [73645, 63123, 87977, 85494, 65279, 91752, 105475, 63533, 76313, 107464, 82750, 88714, 52882, 107244, 31943, 106968, 48251, 78520, 87212, 83236, 86763, 76129, 121184, 60403, 93967, 92068, 78884, 97409, 68180, 108395, 84062, 38440, 54608, 137868, 100266, 81133, 37893, 68172, 62261, 103087]),
  (3102208, [79541, 15841, 97127, 37001, 81589, 30602, 93825, 72917, 80017, 65605, 97108, 76499, 61837, 70631, 99053, 53214, 102648, 84193, 108744, 49159, 68101, 106019, 86312, 87321, 98142, 84936, 122434, 86309, 101698, 76879, 75395, 111513, 24724, 76130, 51736, 56084, 93230, 73896, 86746, 77452]),
  (3322384, [119468, 151991, 79068, 73467, 79050, 87148, 58955, 83931, 121074, 87362, 64918, 90913, 69024, 76226, 84625, 76558, 91479, 71072, 114489, 78656, 98951, 96188, 68924, 87320, 88080, 23467, 78017, 74356, 113548, 100278, 70397, 87264, 81691, 95507, 66952, 99109, 33853, 87159, 59219, 52630]),
  (2729107, [76813, 49906, 103359, 56332, 49924, 32186, 41631, 86923, 87325, 44491, 23474, 75595, 53080, 50788, 75703, 100138, 65847, 59059, 59979, 68827, 62209, 71263, 59171, 76440, 38701, 82876, 67011, 80057, 89819, 48759, 79148, 53452, 97370, 70068, 110182, 70399, 33187, 60199, 131433, 85983]),
  (2735802, [72660, 67425, 62515, 73023, 33753, 46249, 122882, 31676, 121878, 72012, 90835, 90647, 72476, 89535, 70853, 15695, 53343, 93701, 67222, 63862, 54097, 72987, 87512, 64456, 41498, 46285, 62763, 40918, 53991, 52810, 60837, 63719, 102692, 62043, 48152, 112375, 93631, 70253, 56123, 76418]),
  (2950830, [114256, 73195, 53657, 68380, 75439, 85283, 39066, 47484, 68356, 104108, 92964, 79803, 133939, 56612, 97204, 73410, 34116, 55533, 62356, 90258, 72724, 92098, 68260, 34352, 105371, 87996, 59838, 61493, 39110, 69827, 62560, 117194, 40826, 66977, 79262, 51173, 52989, 80602, 102341, 100418]),
  (2797812, [64478, 77383, 108410, 51413, 50511, 51816, 19302, 89452, 91026, 50365, 53514, 140555, 63163, 74304, 49409, 72385, 90000, 45806, 64894, 48119, 84448, 68927, 70185, 85952, 52135, 97788, 81920, 81200, 71429, 39867, 86065, 47125, 109917, 52812, 94681, 49643, 30876, 46098, 104714, 85725]),
  (3356756, [113031, 147006, 52592, 92771, 68615, 87241, 74820, 82790, 94381, 82945, 63961, 60404, 56047, 86819, 76129, 81933, 56388, 108371, 118446, 77619, 117697, 101629, 76657, 86405, 84754, 70863, 91458, 60924, 123953, 97069, 73272, 94587, 81900, 58863, 61119, 91352, 54753, 69600, 116025, 61567]),
  (3146917, [46414, 76553, 60989, 77962, 135069, 79117, 99279, 60994, 52864, 94375, 98144, 84958, 81135, 108452, 71498, 115888, 99370, 47409, 41865, 87956, 47752, 73345, 59447, 103037, 64817, 106544, 54509, 33433, 97236, 84431, 84151, 83669, 100819, 83260, 38880, 99957, 60041, 98101, 100414, 52783])
]
private def row4 : MatrixRow := [
  (3073648, [91447, 66204, 65360, 87830, 81336, 92230, 81885, 73091, 82951, 72448, 40178, 86838, 72516, 79009, 75429, 65006, 81739, 79833, 73289, 77491, 67175, 76582, 80722, 69619, 82023, 85457, 60209, 85945, 73888, 77889, 89047, 77187, 65759, 78530, 80408, 70310, 91533, 83045, 83476, 68734]),
  (3162250, [105950, 80517, 91210, 105428, 68118, 51418, 88424, 110008, 79606, 48035, 95753, 64907, 117530, 89319, 36713, 96336, 59791, 47125, 87603, 91781, 60742, 87758, 68235, 85150, 77808, 88661, 117131, 79679, 59960, 54431, 82303, 67039, 74684, 54407, 86251, 80220, 101076, 123855, 51484, 45804]),
  (2995324, [53480, 99623, 56177, 79961, 112793, 73309, 34967, 63985, 81911, 62809, 110249, 78289, 12479, 70122, 87549, 91245, 59217, 116850, 77072, 83875, 93053, 49986, 55616, 66215, 77803, 100643, 66525, 108479, 46388, 42663, 62954, 85648, 66026, 82124, 91255, 100401, 91896, 81857, 61734, 58096]),
  (2922437, [56115, 98036, 60800, 78045, 121189, 54471, 43844, 53860, 80874, 70070, 97850, 61530, 23531, 64641, 67599, 80153, 47039, 97110, 99138, 90784, 101878, 43195, 38246, 69985, 70146, 92404, 76335, 91287, 42111, 49064, 96535, 85303, 60652, 83072, 81493, 64368, 101109, 87026, 64095, 77454]),
  (3126279, [82537, 69131, 81961, 37738, 53817, 112136, 67765, 92310, 51615, 39826, 89025, 47984, 64621, 66241, 69341, 73326, 92877, 48749, 81429, 88649, 113852, 46731, 104727, 91233, 50282, 84638, 50033, 96390, 78086, 103148, 76325, 111306, 106582, 60896, 58756, 99793, 105832, 91150, 73291, 112150]),
  (3016331, [82529, 62027, 93140, 89441, 71188, 86769, 117878, 96688, 91211, 69310, 104215, 68132, 71903, 77907, 24295, 97526, 61178, 93901, 58285, 44744, 94273, 51323, 112843, 53675, 116002, 65514, 61275, 71130, 54814, 80768, 90195, 57578, 51872, 115449, 58394, 75370, 38188, 43104, 67617, 94680]),
  (3010060, [91894, 56327, 88871, 111238, 65163, 85160, 75132, 68672, 47915, 121337, 84186, 41215, 52501, 104580, 88954, 69750, 76754, 83669, 104295, 60576, 106185, 64924, 81108, 95270, 95757, 65401, 58801, 62216, 93025, 74965, 35835, 40140, 99327, 26894, 85950, 43369, 77133, 67555, 103246, 54770]),
  (3034426, [52449, 82376, 49394, 75516, 114640, 86214, 100711, 72948, 51307, 82023, 104159, 86912, 69547, 88115, 74680, 105510, 86919, 50475, 43997, 98596, 38777, 88692, 50968, 101522, 58528, 91681, 46997, 41208, 92927, 98566, 83348, 55384, 85680, 89572, 32231, 98181, 68418, 81214, 102714, 51330]),
  (2786687, [42653, 91455, 50873, 83551, 64516, 71341, 101990, 79257, 43799, 70846, 49938, 65492, 92580, 67726, 80703, 66514, 97318, 89004, 57542, 47309, 67024, 67748, 65753, 87533, 38974, 86981, 90445, 52764, 52678, 109829, 44003, 105689, 44579, 60861, 114828, 69683, 58474, 50435, 32992, 71007]),
  (2923439, [67759, 79942, 79018, 65501, 48538, 47899, 112128, 30842, 130945, 75793, 79800, 92633, 88164, 79324, 90170, 28521, 45675, 98631, 66488, 98364, 63388, 65350, 78815, 70361, 54036, 52456, 69313, 39706, 63646, 65854, 71789, 52229, 108660, 57535, 67456, 108285, 107024, 63453, 64088, 93860]),
  (2965437, [85383, 77737, 58930, 70079, 68405, 71998, 26808, 56072, 65193, 104937, 85172, 83379, 129348, 50242, 98560, 86578, 45009, 59129, 60041, 73367, 64200, 118496, 86864, 34427, 109926, 90739, 64074, 62475, 43337, 84160, 52802, 112969, 65996, 57596, 72603, 58724, 54149, 80985, 93366, 101182])
]
private def row5 : MatrixRow := [
  (3122313, [91384, 74690, 73381, 75861, 99591, 74066, 74073, 77142, 83688, 83696, 43079, 82619, 81226, 87066, 72170, 63184, 79214, 76141, 64599, 71678, 79980, 82503, 78370, 73043, 78546, 89720, 73441, 87399, 76454, 95499, 82471, 71168, 84808, 81482, 75606, 76877, 94064, 68281, 71036, 73017]),
  (3152121, [102520, 89852, 75041, 96044, 70520, 68873, 82192, 99373, 86107, 57816, 87131, 47726, 125269, 106113, 40018, 90595, 64467, 67593, 87810, 67318, 60729, 75929, 84789, 87497, 74378, 88979, 116201, 85674, 74652, 24731, 92282, 67335, 66378, 53772, 84200, 69269, 97816, 124700, 64357, 46075]),
  (2976747, [60620, 106823, 80101, 77030, 134781, 61678, 34015, 50073, 88722, 71183, 102794, 72097, 37210, 55805, 74636, 112270, 72126, 104150, 94054, 89460, 87936, 46692, 47497, 71308, 69977, 86316, 74483, 87094, 41093, 51551, 69343, 81364, 74266, 77590, 72532, 55568, 102438, 65709, 45046, 89316]),
  (2928939, [73703, 77892, 68220, 72267, 114721, 78520, 91430, 73746, 51611, 63214, 106917, 64937, 70181, 73466, 88072, 91366, 87996, 71074, 40372, 55928, 39223, 52576, 75742, 107571, 81513, 96919, 52750, 40041, 70540, 95883, 101685, 66117, 82423, 86079, 26042, 84441, 40646, 81991, 104732, 26392]),
  (3199537, [75921, 87571, 93836, 32001, 44739, 104617, 67666, 90149, 41754, 47479, 95319, 104556, 82877, 78733, 51615, 72259, 83165, 67518, 101501, 86150, 108243, 46511, 117091, 96936, 50483, 90307, 51307, 79245, 72311, 109599, 70227, 106200, 112025, 69714, 73750, 64597, 97643, 88782, 83896, 101244]),
  (3250690, [73038, 21666, 112451, 58670, 80012, 57236, 86986, 59336, 76907, 69490, 93825, 107355, 60395, 79441, 99618, 64039, 104668, 93984, 88613, 70690, 72435, 104390, 63950, 98575, 101184, 69940, 124502, 86944, 107765, 66542, 79998, 111877, 42534, 87634, 52917, 64700, 93728, 81536, 91118, 90001]),
  (2924729, [84558, 41231, 79643, 120392, 86221, 96632, 67852, 82354, 37424, 92821, 92921, 57369, 71191, 90646, 93927, 42480, 102689, 60976, 91077, 74284, 117668, 63957, 59852, 69072, 87618, 64425, 58811, 76255, 81262, 51459, 18012, 36267, 102706, 56786, 73950, 67327, 65354, 61820, 83042, 62398]),
  (2863643, [69918, 79846, 88773, 69453, 58218, 45648, 38763, 74057, 92270, 49346, 34760, 66564, 46661, 72631, 70818, 86769, 73628, 58329, 39619, 80625, 63575, 70844, 71960, 95930, 48767, 94270, 76641, 87767, 96191, 41870, 70364, 52941, 86834, 69478, 119573, 90369, 28726, 73144, 129183, 98520]),
  (2743601, [30175, 104413, 55712, 72604, 44999, 80474, 107012, 74766, 54675, 83646, 53892, 43192, 76260, 70158, 53616, 55534, 112142, 66520, 50440, 56182, 69177, 59995, 34098, 79216, 66729, 76008, 89459, 52979, 80436, 98214, 60579, 115095, 39505, 61093, 105259, 72285, 80359, 45430, 40935, 70338]),
  (3280851, [99021, 142181, 43517, 88347, 70938, 97312, 83599, 96649, 108941, 71554, 68827, 100432, 53614, 72035, 102745, 86657, 67257, 67054, 115966, 74289, 97724, 115829, 75419, 80847, 74048, 28302, 91998, 82884, 107355, 89235, 76729, 88981, 79708, 75325, 64294, 92103, 36182, 72291, 73691, 66971])
]
private def row6 : MatrixRow := [
  (3119895, [83166, 79879, 88065, 67931, 89516, 84604, 76252, 91090, 77058, 81147, 53425, 88537, 77668, 68403, 78437, 57591, 76770, 79967, 77225, 75298, 77934, 88583, 80589, 68553, 90820, 94647, 64264, 78406, 72572, 76601, 93594, 67262, 88700, 70708, 77534, 73833, 94813, 67020, 68628, 72805]),
  (3239754, [91093, 74787, 84257, 109534, 78341, 73678, 88134, 109944, 64861, 62588, 94325, 64350, 128751, 102855, 34031, 98693, 63614, 71715, 72249, 89057, 63023, 94784, 77696, 78655, 51676, 61514, 113894, 109192, 72992, 24871, 98552, 81285, 92021, 60671, 91843, 90261, 98016, 100318, 71767, 49866]),
  (2946404, [85100, 50404, 88125, 95474, 92504, 80266, 77293, 77008, 41359, 104950, 84647, 38416, 81754, 88493, 103549, 55295, 88079, 79810, 106893, 64224, 104041, 66065, 65503, 68702, 78625, 51457, 71880, 71242, 76904, 69736, 17254, 33094, 110440, 53218, 87899, 36438, 62256, 77968, 83834, 76205]),
  (3106446, [46946, 78378, 67188, 72704, 126375, 77459, 112231, 68698, 61648, 93759, 100181, 86851, 69596, 80630, 95485, 111202, 102563, 45117, 39513, 75789, 30238, 78683, 59930, 98200, 67865, 91153, 53747, 46940, 67607, 101818, 101767, 69650, 100845, 80598, 49469, 84673, 55508, 101163, 104773, 49506]),
  (3094036, [73819, 56900, 90785, 80922, 48673, 85191, 110811, 68925, 83742, 79445, 87424, 69537, 76596, 92580, 45774, 125176, 58853, 89648, 59098, 62377, 104877, 44561, 94086, 26144, 115365, 84074, 66262, 74757, 95890, 83818, 105329, 53852, 65603, 127914, 80081, 74582, 49653, 50354, 58371, 92187]),
  (3212864, [78984, 25464, 85942, 33632, 72858, 27997, 70963, 86203, 64970, 86095, 107230, 92098, 61246, 83086, 95532, 59437, 106182, 97124, 95906, 65731, 70290, 104005, 68120, 96617, 91058, 80099, 114972, 102187, 117612, 90402, 80561, 103700, 37819, 86742, 60352, 81892, 89161, 74808, 90515, 75272]),
  (3111394, [84800, 144400, 58924, 69032, 62888, 91436, 71467, 84362, 92882, 80896, 37414, 70491, 67267, 71391, 112750, 91178, 74132, 91206, 117750, 90883, 91474, 82781, 83621, 86361, 86872, 30431, 93101, 64268, 107424, 65750, 73871, 92848, 68567, 75660, 43079, 78969, 40288, 65719, 73617, 41144]),
  (2590158, [67278, 64879, 81248, 54753, 63986, 35621, 37995, 75813, 78866, 45822, 17751, 87713, 58227, 55941, 42011, 97781, 68700, 37091, 56415, 61992, 59259, 72421, 49656, 89803, 59924, 78218, 78517, 77187, 87006, 48448, 68891, 32637, 80930, 60265, 76790, 64028, 42959, 70329, 99323, 103684]),
  (2656622, [71560, 59435, 86327, 54330, 56493, 54295, 37998, 70446, 93614, 48514, 34614, 97886, 43213, 60189, 39280, 99677, 72821, 45734, 58792, 54090, 67555, 87495, 60832, 96937, 48160, 63632, 70449, 76156, 75885, 55290, 88599, 43137, 81062, 55067, 104188, 48091, 38544, 60670, 116037, 79528])
]
private def row7 : MatrixRow := [
  (3135871, [84164, 81147, 72480, 92426, 83943, 84656, 77276, 78314, 78177, 80310, 41085, 74070, 66092, 86108, 85456, 73813, 77982, 80221, 71174, 72749, 65931, 82775, 95223, 73721, 89498, 84398, 74527, 69599, 70160, 77301, 87454, 75665, 76585, 76569, 77007, 74350, 101902, 74179, 80734, 86650]),
  (3357686, [73710, 32757, 85944, 54763, 78243, 51667, 83985, 75781, 81264, 82568, 116455, 103796, 73848, 84635, 104606, 69429, 96252, 100970, 95926, 50494, 68759, 105384, 65642, 114231, 89691, 83358, 113451, 73924, 124553, 67618, 87819, 111903, 53189, 88200, 88320, 73904, 94698, 61654, 83322, 110973]),
  (2844749, [100597, 33204, 108588, 111713, 80711, 109690, 69820, 63182, 30317, 91560, 79929, 77208, 56142, 90352, 99081, 54278, 61882, 68461, 70301, 87258, 100792, 66762, 48968, 64566, 81569, 51887, 77394, 55034, 99509, 63029, 18886, 31626, 78023, 65164, 68445, 41829, 76489, 85254, 63968, 61281]),
  (3107540, [97970, 74195, 74808, 30002, 43542, 119329, 66990, 90079, 47641, 49013, 79329, 80023, 69661, 52158, 68432, 87549, 89697, 73804, 83805, 64023, 93820, 39915, 114682, 90894, 56909, 76108, 64703, 100004, 57216, 103817, 52040, 99714, 104919, 63878, 53873, 89169, 86754, 125292, 83478, 108305]),
  (3130776, [60441, 63170, 99127, 95957, 57777, 88606, 110127, 89410, 93398, 81933, 103787, 88849, 73607, 92619, 19278, 104051, 73745, 77786, 81587, 69233, 97799, 55190, 107343, 48098, 100727, 88777, 52818, 79291, 69516, 77546, 94811, 61989, 60446, 125722, 71341, 52799, 46060, 44934, 80339, 90742]),
  (3016689, [92133, 83500, 54701, 60479, 67717, 74169, 38541, 85176, 79447, 110701, 109661, 82254, 115591, 44413, 97833, 58696, 49849, 59072, 48045, 111174, 55228, 96090, 84737, 41692, 103495, 76516, 46795, 82755, 60780, 87854, 64048, 104061, 39125, 73786, 94060, 65677, 72567, 59174, 110776, 74321]),
  (3278800, [85687, 143522, 60987, 83658, 86225, 87729, 64855, 94995, 112554, 74037, 54718, 80826, 78694, 78101, 93555, 77449, 77828, 85802, 116749, 86020, 105883, 110928, 72242, 80518, 72439, 24741, 88082, 66858, 119953, 91251, 75652, 86606, 82440, 86551, 55202, 90995, 23169, 83018, 67513, 70768]),
  (2860844, [52375, 93427, 79491, 92803, 44127, 99947, 93807, 69867, 55744, 73446, 52005, 68642, 83965, 51107, 58729, 64690, 121748, 83619, 57949, 58006, 68049, 56213, 40201, 75257, 55789, 75297, 100096, 73525, 48496, 115772, 65154, 110354, 42903, 60457, 106684, 95573, 75872, 38979, 60071, 40608])
]
private def row8 : MatrixRow := [
  (3049777, [93550, 81481, 73088, 74422, 85183, 79118, 80977, 87592, 73380, 81979, 50460, 88498, 73452, 70962, 84311, 70873, 82825, 82973, 63965, 66094, 80950, 88714, 84671, 68267, 63496, 86876, 66698, 71050, 68609, 63250, 93176, 72184, 80343, 80496, 72529, 55364, 89124, 73510, 64864, 80423]),
  (3226822, [88527, 79896, 90602, 106397, 69447, 53760, 84059, 123014, 67257, 70737, 87367, 59947, 115880, 89024, 52853, 86243, 52476, 60297, 78073, 93936, 71906, 79302, 82426, 83539, 70085, 92552, 127427, 87456, 65241, 39036, 90771, 65777, 73194, 61503, 96726, 106218, 107460, 120595, 63279, 32537]),
  (3019693, [26593, 113787, 72539, 89188, 107461, 48037, 39082, 57981, 72701, 69144, 83966, 79038, 33813, 63510, 78502, 106960, 74689, 112597, 83412, 102924, 71914, 66021, 81022, 73676, 100395, 106524, 51407, 90742, 66307, 51005, 43840, 85695, 84054, 71862, 78298, 83798, 104245, 72469, 45445, 75050]),
  (3130075, [92095, 99321, 96956, 79874, 79223, 69921, 100671, 110061, 67159, 50466, 101142, 48294, 117940, 88524, 53377, 91477, 52634, 66613, 63596, 77961, 47687, 79416, 81797, 62078, 71994, 68647, 109271, 100879, 90625, 24575, 77096, 70449, 78398, 51031, 95097, 81465, 104740, 109984, 73739, 43802]),
  (3043564, [50902, 52808, 77066, 71516, 62330, 89008, 115237, 71474, 64921, 112829, 80910, 84358, 88349, 79061, 32390, 123542, 49063, 96183, 68356, 82015, 97751, 48186, 98896, 37527, 78176, 74504, 72454, 86894, 94367, 70808, 93378, 42363, 47671, 119718, 71064, 85276, 41102, 59320, 66513, 105278]),
  (3254571, [81339, 22140, 97762, 80969, 75027, 39643, 87328, 70573, 78934, 73655, 106123, 108578, 65395, 71064, 109056, 60629, 112795, 91076, 89365, 60361, 69405, 98596, 64347, 82539, 89490, 90020, 109776, 106033, 114979, 69996, 89584, 116105, 38956, 74920, 54295, 80874, 69463, 80897, 75255, 97229]),
  (2911565, [78386, 61481, 58418, 67037, 30814, 54898, 107751, 36346, 120477, 79240, 81028, 100059, 76444, 104185, 69545, 40763, 54369, 109218, 57452, 88221, 37224, 80200, 74632, 76573, 62531, 36976, 54109, 67261, 54286, 81008, 72936, 58102, 118282, 64758, 68485, 111584, 102642, 74260, 64179, 75405])
]
private def row9 : MatrixRow := [
  (3034944, [92871, 72339, 62892, 78229, 96576, 81625, 72649, 71595, 79258, 87145, 57928, 68102, 79525, 67142, 67780, 61874, 89561, 85348, 68162, 85914, 68415, 70257, 97716, 75764, 65008, 84248, 72708, 81842, 88014, 66135, 85790, 79227, 82981, 73325, 73086, 67742, 79995, 60481, 64854, 70841]),
  (3017222, [49833, 97442, 58491, 71542, 134353, 67737, 30510, 62031, 82399, 38566, 109630, 85459, 31906, 81600, 80751, 99695, 71713, 107581, 76148, 89880, 86427, 67451, 58006, 69230, 98283, 78388, 46918, 89098, 56986, 56952, 62206, 81189, 68765, 62967, 114533, 84373, 99217, 75387, 46759, 86820]),
  (2926993, [41076, 93480, 65806, 94716, 102020, 56560, 27378, 62351, 90539, 60479, 93810, 81149, 35647, 73607, 83029, 108321, 64816, 112818, 76585, 77998, 72340, 54749, 50115, 78293, 76381, 71596, 40987, 100149, 55495, 55070, 66747, 85986, 71165, 94459, 81986, 68653, 105556, 87888, 32328, 74865]),
  (3172467, [82534, 79221, 95249, 30520, 53935, 120051, 67078, 84991, 58301, 48875, 80619, 45289, 71373, 70450, 65568, 91364, 73731, 52320, 100722, 83121, 102845, 64011, 100077, 79611, 47892, 104472, 46644, 91878, 84734, 118401, 66665, 98678, 97403, 54637, 56235, 90950, 112847, 104916, 70668, 123591]),
  (3100663, [70954, 38554, 69348, 88452, 68386, 92621, 110826, 88083, 104967, 78829, 83726, 73393, 77091, 82066, 69089, 132511, 58674, 79788, 80217, 66168, 96673, 37567, 113214, 52943, 106319, 74959, 89946, 80523, 49000, 83880, 79596, 61785, 59894, 119846, 64661, 82474, 50524, 32960, 65519, 84637]),
  (2853199, [49969, 120766, 68252, 98437, 38856, 85200, 104405, 51222, 34300, 58005, 47307, 53470, 93154, 62079, 73363, 68057, 121922, 80836, 62592, 62679, 63020, 65736, 45046, 86723, 63712, 83990, 105304, 77897, 50180, 103483, 55315, 82282, 34552, 70445, 91003, 77152, 75916, 37535, 63638, 85399])
]
private def row10 : MatrixRow := [
  (3075973, [98802, 66829, 75880, 72426, 94063, 67132, 74287, 96937, 82003, 88827, 47130, 84538, 81269, 79184, 72082, 75517, 82488, 92739, 63517, 75017, 76297, 76088, 80166, 75836, 64121, 80138, 65509, 66631, 69755, 77194, 71369, 82963, 76631, 87389, 82895, 72030, 84995, 70296, 75874, 69129]),
  (3221529, [93933, 93401, 93295, 107330, 70290, 73433, 85594, 122203, 68637, 64050, 96949, 66885, 116559, 81650, 42131, 78915, 57041, 76938, 69842, 94895, 38334, 82763, 71268, 81917, 85363, 80260, 127145, 108932, 73915, 49707, 84243, 54767, 82580, 57145, 91547, 78400, 94794, 113562, 59429, 51487]),
  (2945593, [74564, 44681, 60577, 103929, 66458, 63737, 81270, 84398, 43007, 105493, 71615, 55248, 72089, 99939, 98233, 80307, 83292, 69583, 104789, 69156, 115467, 87976, 41881, 84479, 92726, 48158, 52179, 88145, 70065, 98133, 52973, 11462, 94323, 36506, 86390, 41809, 90328, 73483, 80531, 66214]),
  (3074050, [50605, 78461, 65960, 78981, 118699, 95507, 90047, 59256, 59960, 83342, 109600, 66300, 75933, 59225, 84300, 100679, 80223, 57404, 64070, 61600, 35019, 87843, 61931, 108826, 45103, 105587, 56552, 37386, 78592, 105869, 108260, 52863, 86864, 106821, 45632, 87304, 78263, 90479, 114169, 40535]),
  (3153000, [81896, 128736, 66050, 73214, 86149, 89535, 57176, 75277, 99659, 61051, 64466, 80448, 92652, 69475, 86222, 59024, 91376, 97354, 115889, 95817, 101260, 110464, 80970, 82796, 71491, 22264, 72379, 67485, 119487, 96638, 89004, 75218, 55363, 83928, 68150, 77416, 14424, 96477, 54856, 41464])
]
private def row11 : MatrixRow := [
  (3097522, [87803, 71441, 61545, 79547, 88924, 77432, 71813, 80000, 77075, 86639, 51067, 78030, 74449, 86278, 75757, 63273, 90086, 86969, 61356, 77235, 69176, 82900, 101658, 73460, 64839, 80415, 71341, 72070, 79251, 69151, 87406, 82555, 86639, 86308, 90102, 64981, 85159, 73991, 75321, 74080]),
  (3283844, [64746, 38649, 93795, 53931, 74548, 48058, 81914, 49783, 84247, 75973, 106394, 87673, 78218, 67593, 99444, 62655, 108010, 118196, 92262, 49526, 70408, 111005, 67913, 101541, 88453, 90409, 124046, 100893, 124405, 73192, 79638, 93622, 47802, 87499, 61571, 64035, 91005, 85537, 83819, 101436]),
  (2916079, [73833, 35207, 103725, 113891, 85594, 88900, 72290, 90924, 44666, 107708, 78290, 55276, 49202, 102245, 108913, 55421, 68478, 58140, 90374, 53907, 113127, 70169, 61893, 72364, 82082, 46630, 70684, 59241, 73071, 62941, 29770, 44464, 97064, 54663, 77455, 51021, 85751, 78056, 84014, 64635]),
  (2953459, [79260, 70658, 62212, 69411, 67017, 103666, 27893, 42089, 92783, 108923, 83974, 58894, 134273, 59872, 93239, 51859, 21837, 51143, 78701, 65868, 48454, 83922, 64338, 83162, 106879, 94846, 65012, 73133, 52600, 75172, 61512, 110092, 74082, 106621, 70395, 57037, 61921, 68081, 91760, 80868])
]
private def row12 : MatrixRow := [
  (3058878, [77737, 66943, 77858, 76128, 92923, 81121, 83255, 86011, 77083, 77658, 42071, 84955, 70805, 73437, 71184, 58586, 90048, 74523, 83152, 80275, 56358, 73170, 78079, 63205, 86737, 69684, 70804, 77535, 68101, 77616, 77833, 77851, 81163, 92970, 77969, 68687, 83863, 91176, 77670, 82654]),
  (3170927, [86328, 81445, 98591, 117537, 56187, 54016, 54493, 121779, 64818, 65166, 98207, 67659, 120685, 103244, 39652, 80659, 65101, 60877, 84315, 91797, 45099, 76726, 96584, 86200, 68470, 83417, 115265, 86829, 71863, 52882, 97097, 67723, 83013, 69538, 86786, 83660, 97938, 110434, 41784, 37063]),
  (2952000, [53913, 45124, 75889, 46930, 73798, 78246, 111677, 94196, 86733, 77010, 84968, 48679, 74924, 76970, 44943, 92805, 43432, 77811, 59612, 77799, 116798, 59979, 97356, 44992, 120850, 79773, 97726, 52921, 71948, 71637, 89077, 42823, 65899, 115628, 73957, 89429, 33845, 52340, 48750, 100813])
]
private def row13 : MatrixRow := [
  (3089344, [90101, 72798, 75200, 70917, 85742, 85322, 85805, 75995, 74402, 83471, 61681, 78690, 57021, 69436, 70862, 66753, 89743, 78631, 68318, 90120, 65258, 93171, 95814, 72484, 76725, 85051, 74964, 85526, 70807, 77453, 81663, 78348, 98156, 75655, 89719, 60382, 72246, 68211, 66057, 70646]),
  (3262852, [88938, 81724, 104152, 27331, 58838, 119314, 77614, 85991, 58927, 37165, 84033, 63310, 90332, 87518, 87034, 89230, 95595, 53572, 94487, 85485, 114257, 38919, 102858, 93264, 49358, 74688, 38468, 97727, 69906, 99885, 78616, 97784, 91814, 66855, 73445, 78018, 114978, 107387, 81820, 122215])
]
private def row14 : MatrixRow := [
  (3021981, [72702, 75542, 79257, 91619, 84377, 65397, 67057, 90587, 75261, 86608, 56245, 73263, 65583, 71752, 77762, 50345, 75486, 60447, 75915, 85962, 71919, 77311, 87982, 63668, 68619, 84351, 65855, 76092, 84699, 82347, 91603, 71544, 66580, 80121, 66627, 83433, 91910, 66617, 75146, 84390])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private def certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private def cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private def packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 75795 (40 * (75795 * 75795))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 75795 (40 * (75795 * 75795)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private def packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 75795 (40 * (75795 * 75795))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 75795 (40 * (75795 * 75795)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private def packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 75795 (40 * (75795 * 75795))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 75795 (40 * (75795 * 75795)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x011efcf : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x011efcf : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x011efcf : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x011efcf : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x011efcf : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x011efcf : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 75795 40 certificate certificateShape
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

end Mask11EFCF

namespace Mask11EFDB

private def points : List Nat := [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 2. -/
private def E1 : List Nat := [1, 3, 4, 6, 7, 9, 11, 13, 14]
private def I1 : List (Nat × Nat) := [(1, 2), (2, 0), (3, 1), (4, 6), (5, 7), (7, 4), (9, 10), (10, 8), (11, 9)]
private def A1 : List (List Int) := [
  [-118, -5], [], [], [208, 413],
  [-82, -20], [-298, -658, -4578], [16128, 18545, -5916, 8573], [19739, 3415, 1387],
  [16928, -13053, -2121], [], [], [-250, 8],
  [], [-237, -535, -3676], [90, 161], [20714, 3527, 1384],
  [467, -142], [17374, 19997, -6248, 9253], [], [],
  [], [-307, -641, -4476], [], [-6, -8],
  [21273, -16417, -2617], [18909, 21580, -7050, 9776], [-41, 60, 7], [],
  [], [], [66, 89, 15, 70], [-131, 201, 49],
  [5907, -4525, -737], [-304, -25], [], [419, -308, -170],
  [], [], [], [],
  [4713, 839, 346], [625, -165], [522, 491], [655, -549, -252],
  [], [], [], [],
  [], [], [107, -60, -115], [412, -283, -171],
  [8, 1], [175, 179], [], [],
  [], [], [], [],
  [-328, 122], [], [], [],
  [], [], [], [],
  [], [], [], [-505, 255],
  [], [], [], [],
  [], [], [], [],
  []]
private def B1 : List (List Int) := [
  [], [], [11, -21356, -2781, 13178, -9666, 5268], [],
  [], [], [], [],
  [], [-94, -22580, -2914, 13821, -10241, 5416], [], [],
  [], [], [], [],
  [], [], [], [18227, -7007, 9988],
  [], [], [], [],
  [], [], [], [-20463, 13889, 7194, 12160],
  [4841, -14458, -185, -27454], [-14178, 18872, 3644, 4974], [], [],
  [67, -21810, -2846, 13463, -9925, 5366], [], [], [],
  [-4039, -202, -25042], [-18658, 17258, -4786], [4920, -15232, -65, -28631], [20938, -8060, 11510],
  [], [], [], [],
  [], [3855, -11449, -130, -21788], [-4730, -244, -29475], [-20321, 13605, 6988, 12224],
  [], [30, -22018, -2897, 13632, -9963, 5434], [], [],
  [], [], [1702, -7532, -18637], [589, -99],
  [1036, -165], [-20155, 13486, 6903, 12119], [-19442, 18071, -5079], [-14409, 19307, 3844, 5230],
  [], [], [-65, -22261, -2861, 13683, -10070, 5365], [531, -86],
  [1531, -6779, -16785], [], [-18645, 25332, 5169, 7031], [-4374, -233, -27391],
  [-21517, 19914, -5528], [-99, -21691, -2783, 13345, -9773, 5212], [], [],
  [536, -101], [], [968, -4301, -10556], [3631, -11948, 88, -22081],
  [-18207, 24350, 4827, 6569], [-20471, 13764, 7030, 12077], [], [18818, -7252, 10391],
  []]
private def w1 : List Nat := [44999, 77820, 82067, 79426, 87825, 87891, 64023, 99823, 96913, 0, 45000, 95942, 70688, 85861, 75437, 97809, 103485, 78677, 0, 0, 45000, 89211, 66202, 80183, 83498, 71571, 113456, 0, 0, 0, 44997, 88204, 77586, 80864, 66725, 87808, 0, 0, 0, 0, 43846, 79588, 83456, 81486, 70456, 0, 0, 0, 0, 0, 44998, 88859, 75494, 79807, 0, 0, 0, 0, 0, 0, 44993, 81049, 78942, 0, 0, 0, 0, 0, 0, 0, 45000, 94249, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index1 : shiftIndexOk points E1 I1 2 = true := by decide
private def lengths1 : SevenPointCertificate.shiftCheck E1 A1 B1 w1 6 = true := by decide
private def fast1 : SevenPointCertificate.groupRows E1
    (SevenPointCertificate.resZ E1 A1 B1 w1) = true := by decide +kernel
private theorem dominant1 : (SevenPointCertificate.pairsList E1.length).all
    (SevenPointCertificate.shiftRow E1 A1 B1 w1) = true :=
  SevenPointCertificate.shiftRow_of_fast E1 A1 B1 w1 _ lengths1
    (SevenPointCertificate.fast_of_group _ _ fast1)

/-! Shift 5. -/
private def E2 : List Nat := [1, 3, 4, 6, 8, 9, 10, 11, 15, 20]
private def I2 : List (Nat × Nat) := [(1, 4), (2, 6), (3, 7), (4, 9), (6, 10), (7, 11), (8, 12), (9, 13), (12, 14), (14, 0)]
private def A2 : List (List Int) := [
  [59, 180], [278, 213], [-16, -44], [-693, -655, 992],
  [103, 474], [326, 1020, 1211, -1022], [280, 10], [-5072, 3486, -2124],
  [-11, 3], [1434, -957, 1033], [], [-320, 9, 78],
  [-253, -274], [94, 635], [-3272, 4040], [-221, -153, 307],
  [-115, 33], [7, 18, -108], [-56, 20], [52, 90],
  [], [], [-267, -186], [422, 937, 978, -806],
  [-496, -493, 721], [], [-1, 3, -17], [177, -131, 82],
  [-5227, 1963, 3969], [120, 377], [], [],
  [], [-3670, 2612, -1861], [13, 20, -127], [-1249, 928, -583],
  [157, -81], [], [916, -568, 562], [-164, 95, 37],
  [], [], [], [],
  [527, 154], [-4384, 3050, -1927], [46, -5], [-4720, 1774, 3582],
  [133, 112], [448, 312], [], [],
  [], [], [], [-58, 63],
  [-7100, 2677, 5379], [-55, 209], [108, 361], [186, 164],
  [], [], [], [],
  [], [], [], [926, -616, 663],
  [-30, -162], [579, 1506, 1589, -1332], [], [],
  [], [], [], [],
  [], [], [43, 54, -30], [-2327, 2856],
  [], [], [], [],
  [], [], [], [],
  [227, 557, 546, -480], [-251, 193, -91], [], [],
  [], [], [], [],
  [], [], [], [0, 12]]
private def B2 : List (List Int) := [
  [], [], [15207, 17255, -3265, -17007], [],
  [], [], [], [],
  [-27035, 5490, -2998, 7192], [286, -25815, 9714], [14686, 16626, -3257, -16417], [],
  [], [], [], [],
  [], [], [-21160, -11026, 10140], [189, 16676, 6010, 22017],
  [], [26626, 977, -14249], [], [],
  [], [], [], [],
  [14431, -7054, 19103, 8079, -9718], [-16195, 20995, -5281, -9456], [10501, -18520, -8389, -8232, 12926, 26], [108, 16734, 5776, 22081],
  [20719, -10647, 15408, 6229], [], [], [15462, 17266, -3020, -16756],
  [], [], [], [-26568, 5398, -2950, 7069],
  [20885, -10764, 15503, 6299], [11646, -20843, -9674, -9261, 14525, 115], [-15799, 20472, -5163, -9227], [14408, 16101, -2821, -15700],
  [], [], [], [],
  [], [-22382, -11664, 10729], [241, 16673, 6109, 22013], [263, -27219, 10059],
  [10485, -18784, -8748, -8276, 13113, -18], [], [21367, 913, -11538], [],
  [], [], [], [14869, -7148, 19460, 8276, -9796],
  [15185, -7339, 19923, 8474, -10055], [-3715, -14291, 20816], [-25745, 5289, -2888, 6760], [-16281, 21193, -5243, -9579],
  [20122, -10274, 14885, 6068], [294, -25790, 9738], [], [],
  [], [], [-28781, -12396], [-25223, -13033, 12090],
  [-3823, -14745, 21463], [10510, -18763, -8573, -8343, 13140, -73], [172, 15342, 5571, 20222], [20816, -10593, 15491, 6202],
  [27114, 908, -14419], [], [], [],
  [], [], [], [14961, -7116, 19469, 8300, -9610],
  [-4198, -16214, 23589], [-26257, 5309, -2913, 7019], [10568, -18712, -8506, -8324, 13023, 255], [-16123, 20877, -5289, -9407],
  [], [], [], [],
  [], [], [], [],
  [-22819, -9822], [14664, -7001, 19080, 8145, -9515], [10710, -19289, -9064, -8495, 13485, -135], []]
private def w2 : List Nat := [44997, 81382, 78555, 81978, 78384, 79816, 77280, 68777, 78912, 81754, 0, 44994, 74345, 79930, 70628, 77884, 87431, 72386, 86392, 80049, 0, 0, 44994, 78922, 80921, 81012, 82757, 85361, 78520, 78973, 0, 0, 0, 43810, 83933, 78506, 78324, 81086, 79187, 80313, 0, 0, 0, 0, 44983, 88860, 81557, 84316, 78150, 82378, 0, 0, 0, 0, 0, 44998, 77671, 78799, 81224, 79230, 0, 0, 0, 0, 0, 0, 45000, 72720, 81342, 88792, 0, 0, 0, 0, 0, 0, 0, 45000, 79385, 80072, 0, 0, 0, 0, 0, 0, 0, 0, 44954, 78844, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44999]
private def index2 : shiftIndexOk points E2 I2 5 = true := by decide
private def lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 6 = true := by decide
private def fast2 : SevenPointCertificate.groupRows E2
    (SevenPointCertificate.resZ E2 A2 B2 w2) = true := by decide +kernel
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true :=
  SevenPointCertificate.shiftRow_of_fast E2 A2 B2 w2 _ lengths2
    (SevenPointCertificate.fast_of_group _ _ fast2)

/-! Shift 6. -/
private def E3 : List Nat := [0, 1, 3, 7, 8, 9, 10, 14, 20]
private def I3 : List (Nat × Nat) := [(0, 4), (1, 5), (2, 7), (5, 10), (6, 11), (7, 8), (8, 13), (11, 12), (14, 1)]
private def A3 : List (List Int) := [
  [], [-517, -105], [531, 467], [2304, 2513],
  [20, -147], [4310, 5963, 2939], [-438, 872, -673], [-206, -224],
  [198, -22], [], [98, 197], [-102, -376],
  [-28, 134], [9747, 13405, 6691], [-4075, 2165, 6476], [2046, -2118, -3526],
  [-223, 455, -358], [], [], [],
  [-199, -2], [-6760, 3637, 10872], [], [1367, 1481],
  [-1274, -195], [-13, 291], [749, 1384], [],
  [], [], [225, 339], [234, -468, 362],
  [2288, -2366, -3917], [216, 10], [], [-139, 609],
  [], [], [], [],
  [1439, -1475, -2396], [-1, 11], [554, -375], [-63, -4],
  [517, 512], [], [], [],
  [], [], [-596, 70], [],
  [-24, 48], [-121, -445], [], [],
  [], [], [], [],
  [134, -36], [], [-7631, 4090, 12212], [],
  [], [], [], [],
  [], [], [195, 354], [9802, 13502, 6726],
  [], [], [], [],
  [], [], [], [],
  []]
private def B3 : List (List Int) := [
  [], [], [21717, 442, 28123], [],
  [], [], [], [],
  [-19333, 6466, -15588], [-18666, -959, 9657, 20998], [], [],
  [], [], [], [],
  [], [4319, 20837, -18846, 208, 6885], [], [13690, 323, 17866],
  [], [], [], [],
  [], [], [212, 24988, -8331, -17753], [6173, -10540, 20776, -13142],
  [3867, 19633, -17515, 333, 6381], [-21554, -4302], [], [],
  [], [], [], [19323, 1608],
  [174, 20160, -6711, -14309], [5266, -11413, 21957, -12052], [-23070, 7695, -18604], [-17977, -1235, 8216, 19839],
  [], [], [], [],
  [-9400, 17538], [-19914, -3978], [131, 19297, -6366, -13720], [4036, 20057, -18060, 276, 6568],
  [19776, 359, 25501], [-17990, -1348, 7969, 19824], [], [],
  [], [-334, -18860, -17715], [8441, -28090], [-342, -18273, -17128],
  [18872, 1581], [221, 25579, -8545, -18202], [5277, -11450, 22021, -11908], [4066, 20409, -18254, 312, 6662],
  [], [-17601, -875, 9130, 19776], [], [-376, -22325, -20924],
  [-10412, 19440], [16169, 25843], [6422, -11273, 22156, -13798], [4146, 20502, -18478, 285, 6715],
  [-19497, 6598, -15782], [], [], [],
  [], [], [], [],
  [], [], [7779, -26142], [13909, 22229],
  []]
private def w3 : List Nat := [45000, 75810, 56838, 81740, 87186, 96239, 76913, 73176, 87069, 0, 44997, 94656, 82597, 64757, 86778, 87574, 95663, 77227, 0, 0, 44997, 86987, 73122, 80398, 101983, 73530, 69424, 0, 0, 0, 44990, 80689, 66614, 67064, 77520, 101181, 0, 0, 0, 0, 44499, 80901, 80693, 78793, 100175, 0, 0, 0, 0, 0, 44981, 79462, 86362, 86507, 0, 0, 0, 0, 0, 0, 44998, 80749, 71597, 0, 0, 0, 0, 0, 0, 0, 44991, 69437, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index3 : shiftIndexOk points E3 I3 6 = true := by decide
private def lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 5 = true := by decide
private def fast3 : SevenPointCertificate.groupRows E3
    (SevenPointCertificate.resZ E3 A3 B3 w3) = true := by decide +kernel
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true :=
  SevenPointCertificate.shiftRow_of_fast E3 A3 B3 w3 _ lengths3
    (SevenPointCertificate.fast_of_group _ _ fast3)

/-! Shift 7. -/
private def E4 : List Nat := [0, 1, 4, 6, 7, 8, 9, 13, 14]
private def I4 : List (Nat × Nat) := [(0, 5), (1, 6), (3, 4), (4, 10), (5, 11), (6, 8), (7, 9), (10, 12), (11, 13)]
private def A4 : List (List Int) := [
  [158, 291], [], [], [-322, -19],
  [1833, -813, 3808], [7958, 1671, -2802], [-156, 55], [-8722, -6803, -6638, -20076],
  [-12187, 11398, -5118, 15775], [], [], [-94, -141],
  [6724, -2981, 13918], [9124, 1896, -3197], [-33, 40], [301, 36],
  [-14798, 13293, -6335, 18415], [1891, -15213, 12396], [], [],
  [], [425, 57], [931, -42], [4694, -2027, 9701],
  [11536, 2412, -4060], [2442, 3191, -16381], [-5192, -5904, -8357, -26045], [],
  [], [], [305, 426, -3124], [-6980, -4067, -1991, -5392],
  [-3497, 3510, -1371, 4786], [1326, -10752, 8706], [], [-3676, -835],
  [], [], [], [],
  [-3009, 2788, -1286, 3879], [1111, -8894, 7221], [-752, -334], [-2714, -617],
  [62, -123], [], [], [],
  [], [], [237, -79], [858, 1124, -5864],
  [7, -35], [48, -15], [], [],
  [], [], [], [],
  [-1942, -1368, -1118, -3316], [117, -33], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  []]
private def B4 : List (List Int) := [
  [], [], [-4347, -7384, 1177, 2603, 18887, 19407], [],
  [], [], [], [],
  [], [2700, -13454, 2706, 3151, 22453, 14272], [], [-19178, 2512, -16489, 10014],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [8325, -20843, -13468, -10677],
  [-2170, -10792, -25804, 2013], [-23075, -8502, 11465, 7634, -6049], [], [],
  [], [-21357, 2768, -18380, 11257], [], [],
  [-21345, -7897, 10640, 7241, -5593], [7622, -19070, -12368, -9787], [-7301, 3363, -27735, -4830], [-4906, -6644, 1236, 2998, 18667, 20472],
  [], [], [], [],
  [], [-6951, 3064, -25715, -4521], [-20136, -7445, 10027, 6859, -5278], [300, -9406, -26053],
  [-17981, 2358, -15473, 9416], [1244, -11629, 2231, 2784, 20564, 14324], [], [],
  [], [], [147, -8638, -23671], [-7010, 3077, -25661, -4528],
  [-2126, -10501, -25018, 1993], [], [-17517, 2282, -15066, 9186], [180, -11149, 2135, 2918, 20896, 15895],
  [], [], [], [-273, -315],
  [], [-1026, 1968], [-20720, -7594, 10355, 6851, -5458], [7260, -18250, -11701, -9272],
  [-1984, -10149, -24557, 1928], [260, -9456, -26110], [], [],
  [-728, 1399], [-410, -429], [], [-6175, 2505, -21446, -3858],
  [-19886, -7288, 9878, 6547, -5228], [8452, -21373, -13654, -10828], [-1834, -9506, -23137, 1796], [-3143, -9672, 1869, 3496, 22448, 21246],
  []]
private def w4 : List Nat := [44993, 74331, 79253, 80037, 83328, 79329, 88250, 91515, 92199, 0, 45000, 82684, 68054, 81620, 88183, 83114, 81252, 100548, 0, 0, 45000, 78437, 77097, 75621, 74997, 105528, 79496, 0, 0, 0, 44497, 72765, 84684, 63924, 86453, 93328, 0, 0, 0, 0, 43322, 74496, 88794, 89179, 89182, 0, 0, 0, 0, 0, 44996, 76845, 84314, 78403, 0, 0, 0, 0, 0, 0, 44103, 81438, 88386, 0, 0, 0, 0, 0, 0, 0, 45000, 66277, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private def index4 : shiftIndexOk points E4 I4 7 = true := by decide
private def lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 6 = true := by decide
private def fast4 : SevenPointCertificate.groupRows E4
    (SevenPointCertificate.resZ E4 A4 B4 w4) = true := by decide +kernel
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true :=
  SevenPointCertificate.shiftRow_of_fast E4 A4 B4 w4 _ lengths4
    (SevenPointCertificate.fast_of_group _ _ fast4)

/-! Shift 8. -/
private def E5 : List Nat := [0, 1, 3, 4, 6, 7, 8, 13, 20]
private def I5 : List (Nat × Nat) := [(0, 6), (1, 7), (2, 4), (3, 5), (4, 11), (5, 8), (6, 9), (10, 13), (14, 2)]
private def A5 : List (List Int) := [
  [110, 382], [-18, -25, -284], [-588, -761, -567], [17, 86],
  [603, 692, -889], [199, 717, -1603], [2704, 4241, -5414], [668, 78],
  [], [], [363, -373, 564], [30, 201],
  [110, 84], [304, 986, -2307], [2780, 4384, -5684], [27, -44],
  [-531, 403, 487], [-660, -260], [], [],
  [37, -11, 343], [440, -431, 783], [547, -843], [1, -65],
  [666, 787, -989], [-1325, 11640], [], [],
  [], [], [187, 250, 182], [-8, -44],
  [679, 806, -992], [246, 882, -1988], [-136, 63], [],
  [], [], [], [],
  [4, 320], [290, 53], [-17, -1, -95], [],
  [90, 32, 1032], [], [], [],
  [], [], [192, -154, -216], [],
  [14, -13], [453, -440, 810], [], [],
  [], [], [], [],
  [-206, -1470], [], [187, 176, 163], [],
  [], [], [], [],
  [], [], [-81, -40], [3601, 5629, -7203],
  [], [], [], [],
  [], [], [], [],
  [-53, 48]]
private def B5 : List (List Int) := [
  [], [], [-639, 2967, 22414, 14419], [15526, 4535, 19588, 2018, 12664],
  [], [], [], [],
  [18246, 3543, 19235, -13792], [10014, 8521, 21477, 5495, 13744], [], [],
  [-655, 2936, 22346, 14477], [], [], [],
  [], [3506, 2732, 1565, -28397], [], [-761, 3228, 24956, 15998],
  [], [], [], [],
  [], [], [-4893, 22031, 14626, 12251], [],
  [], [7696, 10221, 22399, 7113, 14328], [], [],
  [], [], [], [8168, 16398, 21638],
  [3410, 2657, 1529, -27718], [15005, 4731, 16741, -12980], [-4453, 20146, 13432, 11228], [7419, -10769, -22941, 13567],
  [], [], [], [],
  [], [7767, -14203, -19354, 10852], [3333, 2605, 1575, -27395], [7685, 15432, 20365],
  [-4652, 21199, 14199, 11838], [12834, 6116, 20188, 3789, 13129], [], [],
  [], [-448, -20226, -16895], [-4594, 20866, 14065, 11721], [7487, -13983, -18107, 10099],
  [16088, 2049, 16328, -11165], [8088, 16404, 21483], [-745, 3446, 26111, 16706], [11672, 7197, 20631, 4236, 13223],
  [], [], [-13490, 18712], [-14325, 19786],
  [-457, -20230, -16887], [], [], [9312, -20754, -16998, 8657],
  [3520, 2731, 1551, -28435], [18886, 4668, 20445, -15190], [], [],
  [], [], [], [],
  [], [], [], [-526, -23299, -19446],
  []]
private def w5 : List Nat := [44992, 77333, 83961, 79510, 80451, 82121, 77682, 90142, 74716, 0, 44969, 75510, 84100, 84865, 78492, 85927, 85234, 78543, 0, 0, 44993, 73884, 83340, 84401, 87181, 113137, 76334, 0, 0, 0, 44992, 75929, 79253, 79958, 119998, 79809, 0, 0, 0, 0, 44994, 80175, 71333, 75934, 119945, 0, 0, 0, 0, 0, 44993, 79676, 78458, 85209, 0, 0, 0, 0, 0, 0, 44889, 68639, 93388, 0, 0, 0, 0, 0, 0, 0, 44998, 69108, 0, 0, 0, 0, 0, 0, 0, 0, 44998]
private def index5 : shiftIndexOk points E5 I5 8 = true := by decide
private def lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 5 = true := by decide
private def fast5 : SevenPointCertificate.groupRows E5
    (SevenPointCertificate.resZ E5 A5 B5 w5) = true := by decide +kernel
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true :=
  SevenPointCertificate.shiftRow_of_fast E5 A5 B5 w5 _ lengths5
    (SevenPointCertificate.fast_of_group _ _ fast5)

/-! Shift 9. -/
private def E6 : List Nat := [0, 3, 4, 6, 7, 9, 11, 16, 20]
private def I6 : List (Nat × Nat) := [(0, 7), (2, 5), (3, 6), (4, 8), (5, 9), (7, 10), (9, 12), (13, 14), (14, 3)]
private def A6 : List (List Int) := [
  [], [-372, -412], [184, -666], [-8919, 2122, 6616],
  [-744, 402, -228], [576, -185], [-10463, -8137, 3109], [],
  [100, 750], [], [81, -47], [-11370, -9371, -7648],
  [1285, -402], [102, -727], [-946, 442, -22], [-40, 77],
  [], [-143, -36], [], [],
  [-170, -155], [127, -894], [-6400, 1539, 4759], [],
  [16, -13], [-346, -660, 32], [], [],
  [], [], [], [-305, -362],
  [-43, 41], [], [187, 508], [31, -621],
  [], [], [], [],
  [91, -97], [-12308, -9559, 3636], [], [-112, 10],
  [-6501, -5345, -4357], [], [], [],
  [], [], [-13, -1], [-590, -833, 90],
  [47, 411], [172, -614], [], [],
  [], [], [], [],
  [-66, -66], [-10709, -8834, -7213], [-8535, 2027, 6321], [],
  [], [], [], [],
  [], [], [-173, 49, 286], [-4750, -3711, 1410],
  [], [], [], [],
  [], [], [], [],
  [-150, -251, 26]]
private def B6 : List (List Int) := [
  [], [422, 31966, -876], [25964, -4484, -7175], [],
  [], [], [], [-10758, -3983, -12898, 24841],
  [18406, -7794, 20618, 3024], [], [], [],
  [], [], [], [],
  [27040, -3562, -5159, -9074], [20523, 16839, 210], [], [27831, -4976, -7660],
  [], [], [], [],
  [], [3107, 21278], [98, 1336, 26501, -6927, 6822], [-9837, -22636],
  [23281, 19128, 401], [17724, 2656, -13460], [], [],
  [394, 29386, -814], [], [], [5839, -25617],
  [22817, 3325, -17117], [158, 1540, 28208, -7239, 7461], [17236, 14147, 258], [30081, -5409, -8262],
  [], [], [], [],
  [23720, -3195, -4545, -7916], [44, 1146, 22709, -5936, 5838], [-10642, -24485], [20225, -8488, 22646, 3293],
  [], [361, 27198, -752], [], [],
  [], [-10746, -3957, -12983, 24780], [4613, -20240], [3215, 21741],
  [27514, -3720, -5280, -9175], [20583, -8743, 23046, 3375], [159, 1272, 24904, -6482, 6516], [20321, 3097, -15462],
  [], [], [], [],
  [], [], [], [-9418, -3507, -11213, 21738],
  [25349, -3508, -4955, -8413], [15830, -6510, 17732, 2563], [], [],
  [], [], [], [],
  [], [], [-9387, -3450, -11286, 21737], [23, 1394, 26551, -6865, 6853],
  []]
private def w6 : List Nat := [45000, 68845, 82689, 83148, 78727, 90663, 89184, 74248, 78282, 0, 44999, 63319, 74505, 74663, 84305, 95849, 77359, 84758, 0, 0, 44997, 94839, 91834, 69760, 75852, 96849, 80068, 0, 0, 0, 45000, 69869, 76780, 67869, 119985, 85464, 0, 0, 0, 0, 44998, 70173, 84683, 85035, 82700, 0, 0, 0, 0, 0, 44999, 86865, 82480, 74291, 0, 0, 0, 0, 0, 0, 44999, 77062, 79157, 0, 0, 0, 0, 0, 0, 0, 44993, 78033, 0, 0, 0, 0, 0, 0, 0, 0, 44994]
private def index6 : shiftIndexOk points E6 I6 9 = true := by decide
private def lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 5 = true := by decide
private def fast6 : SevenPointCertificate.groupRows E6
    (SevenPointCertificate.resZ E6 A6 B6 w6) = true := by decide +kernel
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true :=
  SevenPointCertificate.shiftRow_of_fast E6 A6 B6 w6 _ lengths6
    (SevenPointCertificate.fast_of_group _ _ fast6)

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 3, 4, 6, 10, 15, 16]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (3, 11), (4, 13), (8, 14), (12, 0), (13, 1)]
private def A7 : List (List Int) := [
  [5523, -3928, 3740], [-15, 21, -42], [24, 51], [-5801, -6003],
  [-1100, 651], [], [351, 158], [10437, 7009, -16451],
  [], [90, 287], [-3721, -3862], [11965, -8509, 8108],
  [327, -1855], [], [9675, 6319, -15333], [],
  [], [], [20, -105, 101], [-31, -27],
  [], [], [], [1380, 385],
  [], [], [], [29, -4],
  [-30, -50], [], [1352, 384], [899, 720],
  [], [], [], [],
  [], [16558, 11012, -26160], [], [],
  [], [], [], [],
  [], [], [16586, -11813, 11224], [58, -202, 224],
  [], [], [], [],
  [], [], [123, 174], [-747, 425],
  [], [], [], [],
  [], [], [], [111, -767]]
private def B7 : List (List Int) := [
  [], [], [4236, 20094, -22695], [-7652, -24665, -1636, 14045],
  [], [], [-13452, 1108, 18702, -8446], [-14330, 11915, 22705, -3725],
  [-5927, -19052, -1231, 10886], [], [], [4242, 20071, -22714],
  [], [], [-10137, -12268], [-13867, 1103, 19331, -8706],
  [], [3610, 17158, -19385], [], [],
  [], [], [-7425, 28012], [28618, 9253],
  [], [], [-7064, -22764, -1514, 12957], [],
  [], [], [-13874, 11517, 22033, -3613], [-8012, 30220],
  [-11253, -2774], [-9078, 99], [], [],
  [], [], [], [],
  [-13752, 1092, 19283, -8664], [-15650, 13069, 24867, -4117], [25350, 8049], [-11192, -13546],
  [], [], [], [],
  [], [], [], [],
  [-13447, 11293, 21358, -3546], [-7199, 72], [], [],
  [], [], [], [],
  [-17221, 1380, 23984, -10864], [-10449, -2567], [-6618, -21305, -1351, 12207], []]
private def w7 : List Nat := [42003, 94093, 73160, 73171, 113201, 88139, 89827, 54729, 0, 44995, 84400, 59095, 115701, 67448, 88904, 87850, 0, 0, 44998, 83085, 120000, 84629, 78009, 74665, 0, 0, 0, 44999, 119999, 104562, 78718, 71060, 0, 0, 0, 0, 45000, 66010, 81145, 70413, 0, 0, 0, 0, 0, 45000, 90375, 114206, 0, 0, 0, 0, 0, 0, 44997, 87535, 0, 0, 0, 0, 0, 0, 0, 44969]
private def index7 : shiftIndexOk points E7 I7 10 = true := by decide
private def lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 4 = true := by decide
private def fast7 : SevenPointCertificate.groupRows E7
    (SevenPointCertificate.resZ E7 A7 B7 w7) = true := by decide +kernel
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true :=
  SevenPointCertificate.shiftRow_of_fast E7 A7 B7 w7 _ lengths7
    (SevenPointCertificate.fast_of_group _ _ fast7)

/-! Shift 11. -/
private def E8 : List Nat := [0, 3, 4, 9, 14, 15, 20]
private def I8 : List (Nat × Nat) := [(0, 9), (2, 11), (3, 8), (7, 12), (11, 14), (12, 1), (14, 4)]
private def A8 : List (List Int) := [
  [], [940, 1403], [-13111, 6925, 5026], [-89, -253],
  [], [486, -337], [], [],
  [], [], [], [],
  [-30555, 8297], [23537, -2902], [], [],
  [310, 463], [], [478, -581], [],
  [-509, 518], [], [], [],
  [115, -215], [-23949, 6499], [51, -51], [-11270, 5959, 4316],
  [], [], [], [],
  [7346, -939], [-13928, 7358, 5338], [-14, 4], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [17, -8]]
private def B8 : List (List Int) := [
  [], [], [23528, 7383], [],
  [], [-19617, -5511], [-12684, -5095, -22837, -9193], [],
  [], [], [], [],
  [], [], [], [30933, 9651],
  [], [], [], [12328, 24185, 8070],
  [19493, 18299], [15264, 14343], [13579, -6728], [-13514, -5412, -23719, -9639],
  [], [], [], [11747, 23008, 7680],
  [13483, 26475, 8833], [11810, -20940, -7689], [-21822, -6122], [-12431, -4978, -21892, -8882],
  [], [], [], [],
  [], [], [11408, -20282, -7467], [11667, -5800],
  [], [], [], [],
  [], [], [11707, -20471, -7472], [-13081, -5226, -22869, -9267],
  []]
private def w8 : List Nat := [45000, 119856, 77339, 98060, 71963, 99222, 80355, 0, 45000, 67500, 108517, 88145, 69876, 91879, 0, 0, 44983, 76629, 94286, 79899, 84231, 0, 0, 0, 44996, 52336, 90136, 74623, 0, 0, 0, 0, 42257, 97679, 89402, 0, 0, 0, 0, 0, 45000, 79635, 0, 0, 0, 0, 0, 0, 44999]
private def index8 : shiftIndexOk points E8 I8 11 = true := by decide
private def lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 4 = true := by decide
private def fast8 : SevenPointCertificate.groupRows E8
    (SevenPointCertificate.resZ E8 A8 B8 w8) = true := by decide +kernel
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true :=
  SevenPointCertificate.shiftRow_of_fast E8 A8 B8 w8 _ lengths8
    (SevenPointCertificate.fast_of_group _ _ fast8)

/-! Shift 12. -/
private def E9 : List Nat := [1, 3, 4, 8, 9, 13, 16, 20]
private def I9 : List (Nat × Nat) := [(1, 10), (2, 8), (3, 9), (6, 12), (7, 13), (10, 14), (13, 2), (14, 5)]
private def A9 : List (List Int) := [
  [-16, -26], [-23423, 8027, 15585], [], [],
  [], [], [-1649, 1492], [-143, -102],
  [], [], [-449, -1062], [],
  [-17814, -3230, -12769], [212, 129, -101], [], [],
  [], [], [-13, -205], [-10828, -1841, -7746],
  [-766, -18], [-11, -280], [-520, 267], [198, 895],
  [], [], [], [54, 193, 9],
  [-2, -361], [], [211, 1032], [-7, -13],
  [], [], [], [],
  [], [-907, 833], [], [-15335, 5264, 10190],
  [], [], [], [],
  [], [69, -24], [-10734, 3670, 7119], [-391, -8],
  [], [], [], [],
  [], [], [-2895, -499, -2083], [366, 368, -139],
  [], [], [], [],
  [], [], [], [-99, -48]]
private def B9 : List (List Int) := [
  [], [], [13675, 26047], [],
  [], [], [11301, 14870], [-13534, 8589],
  [12662, 24064], [], [], [],
  [], [], [-22175, 11847, 3858, 14296], [15092, 20210, -12791],
  [], [-11528, -17532], [], [],
  [], [], [-19855, 20333, -3166], [-2191, -3087, -18724, -22654],
  [], [-23123, 13063, -5420], [-1904, -2824, -17156, -20565], [],
  [], [], [], [-21241, 21527, -3386],
  [14917, 19994, -12646], [-13096, 8329], [-25905, 14552, -6133], [-12570, -19110],
  [], [], [], [5320, -25184],
  [-23482, 12546, 4002, 15142], [9946, 13080], [6628, -31412], [-25234, 14049, -6079],
  [-2155, -2712, -16222, -20152], [], [], [],
  [], [], [], [-18467, 18473, -2941],
  [-18966, 10027, 3603, 11680], [15928, 21338, -13491], [], [],
  [], [], [], [],
  [], [-19559, 10496, 3322, 12927], [-1777, -2827, -17293, -20462], []]
private def w9 : List Nat := [44999, 40230, 76727, 120000, 80890, 72294, 102310, 107151, 0, 45000, 97919, 83265, 83413, 106494, 77432, 80008, 0, 0, 44997, 74523, 73948, 68463, 79099, 76050, 0, 0, 0, 44996, 93833, 76445, 85396, 73697, 0, 0, 0, 0, 45000, 85860, 89517, 68537, 0, 0, 0, 0, 0, 44999, 66479, 86449, 0, 0, 0, 0, 0, 0, 44349, 83538, 0, 0, 0, 0, 0, 0, 0, 44999]
private def index9 : shiftIndexOk points E9 I9 12 = true := by decide
private def lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 4 = true := by decide
private def fast9 : SevenPointCertificate.groupRows E9
    (SevenPointCertificate.resZ E9 A9 B9 w9) = true := by decide +kernel
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true :=
  SevenPointCertificate.shiftRow_of_fast E9 A9 B9 w9 _ lengths9
    (SevenPointCertificate.fast_of_group _ _ fast9)

/-! Shift 13. -/
private def E10 : List Nat := [0, 1, 3, 7, 8, 15, 16, 20]
private def I10 : List (Nat × Nat) := [(0, 10), (1, 11), (2, 9), (5, 12), (6, 13), (12, 2), (13, 3), (14, 6)]
private def A10 : List (List Int) := [
  [], [-656, -346], [90, 136], [2360, 612],
  [37, -50], [842, -362], [-4528, 17049], [],
  [], [511, -631], [], [0, 6],
  [], [-3435, 12914], [], [],
  [], [], [-296, -167], [190, 563],
  [270, 549], [], [], [-1702, -322, -64],
  [], [], [], [],
  [-1130, -775], [], [-2210, -398, -64], [508, -644],
  [], [], [], [],
  [2593, -2382], [-264, -23, 22], [], [115, 175],
  [], [], [], [],
  [], [129, 433], [278, 646], [-761, -505],
  [], [], [], [],
  [], [], [332, 67], [4223, -4302],
  [], [], [], [],
  [], [], [], [134, -51]]
private def B10 : List (List Int) := [
  [], [], [-498, -30805], [],
  [], [15956, -12961], [-681, 30605], [17382, -14409, 20309],
  [-8257, 14963, 27192], [], [], [],
  [], [], [17239, -13974], [1440, -26870],
  [], [-542, -25953], [], [],
  [], [-11990, -1358, -24922, -621], [-29532, 420, -1195], [-11432, -22897],
  [21616, -15523], [1604, -29663], [-24720, 15599], [],
  [], [], [], [-25631, 376, -1044],
  [-12113, -24234], [19937, -14318], [17085, -14164, 19970], [-7600, 13710, 24967],
  [], [], [], [-12581, -1859, -26457, -789],
  [], [], [], [-12379, -1678, -26024, -762],
  [-29238, 430, -1181], [], [], [],
  [], [], [], [-667, 26098],
  [-11382, -1447, -23902, -691], [-7254, 13205, 23926], [], [],
  [], [], [], [],
  [], [15120, -12510, 17568], [-24237, 15300], []]
private def w10 : List Nat := [45000, 68398, 72537, 84291, 83298, 98828, 57584, 73889, 0, 44966, 86307, 75875, 89875, 111070, 95377, 83796, 0, 0, 44994, 77261, 75414, 81645, 76312, 87098, 0, 0, 0, 45000, 76451, 78305, 85668, 87056, 0, 0, 0, 0, 44379, 77173, 84828, 76879, 0, 0, 0, 0, 0, 44989, 80001, 85269, 0, 0, 0, 0, 0, 0, 44993, 77106, 0, 0, 0, 0, 0, 0, 0, 44998]
private def index10 : shiftIndexOk points E10 I10 13 = true := by decide
private def lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 4 = true := by decide
private def fast10 : SevenPointCertificate.groupRows E10
    (SevenPointCertificate.resZ E10 A10 B10 w10) = true := by decide +kernel
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true :=
  SevenPointCertificate.shiftRow_of_fast E10 A10 B10 w10 _ lengths10
    (SevenPointCertificate.fast_of_group _ _ fast10)

/-! Shift 14. -/
private def E11 : List Nat := [0, 1, 4, 6, 7, 11, 15, 16, 20]
private def I11 : List (Nat × Nat) := [(0, 11), (1, 8), (3, 10), (4, 12), (5, 13), (9, 14), (12, 3), (13, 0), (14, 7)]
private def A11 : List (List Int) := [
  [-113, -277], [4537, -12390, 5447], [], [2417, 868, -10271, 7113],
  [-5111, -6752, -3227], [68, -11], [-137, 220, -137], [549, 221],
  [], [], [-95, -90, -93], [-291, -678],
  [-3205, -4553, -2344], [], [-75, 50], [174, 79],
  [209, -52], [1392, 3436], [], [],
  [], [-204, 836], [9255, 4016, -32322, 21712], [-831, -906],
  [], [150, 234, -122], [], [],
  [], [], [-64, 44], [],
  [229, -59], [1311, 3259], [134, 243, -293], [2693, -7387, 3275],
  [], [], [], [],
  [], [], [-181, -500, 314], [],
  [-386, -780, -404], [], [], [],
  [], [], [-98, -247, 204], [5017, -13596, 5895],
  [-31, -155, -71], [2460, 1027, -9126, 6179], [], [],
  [], [], [], [],
  [-165, 165], [4644, 2166, -14375, 9441], [-124, -146], [],
  [], [], [], [],
  [], [], [-2207, -2978, -1458], [-76, 76],
  [], [], [], [],
  [], [], [], [],
  [-35, 76, -81]]
private def B11 : List (List Int) := [
  [], [], [-15549, -13640, -4006, -17031], [],
  [], [], [-22313, 3403, -2400, -10966], [-4107, -11596, -12955, -10641, 17360],
  [-12164, 14493, 6708, 20449, 711], [-16964, -14869, -4413, -18526], [], [],
  [], [], [], [3491, 24404, 12333],
  [-26400, 4525, -2739, -12688], [-2193, -10426, 25057], [], [],
  [], [], [], [],
  [-4058, -12942, -14729, -11977, 19309], [-2726, 4574], [31836, -3880, 7937, 3345], [-2044, -8750, 20885],
  [-12832, 15273, 6982, 21245, 965], [-17802, 9881], [], [],
  [], [], [], [3439, 24095, 12181],
  [-12138, 6733], [-2599, -11278, 27001], [], [-17098, -14927, -4434, -18668],
  [], [], [], [],
  [683, -764], [3221, 22464, 11349], [-23852, 4354, -2451, -11339], [877, -926],
  [-11380, 13330, 5984, 19203, 643], [32971, -4105, 8210, 3554], [], [],
  [], [], [], [],
  [], [-3760, -11270, -12778, -10386, 16888], [-2382, 3968], [22304, -2597, 5531, 2342],
  [], [], [], [],
  [], [], [-23168, 4547, -2319, -10828], [-4026, -12045, -13615, -11128, 18025],
  [-12693, 15379, 6923, 21285, 818], [-16548, -14532, -4230, -18042], [], [],
  [], [], [], [],
  [], [-3912, -11622, -13189, -10929, 17422], [-11949, 14059, 6302, 19953, 804], [23125, -2605, 5722, 2458],
  []]
private def w11 : List Nat := [44995, 66233, 83303, 86016, 106259, 87809, 88222, 83293, 78916, 0, 44998, 119972, 73226, 76849, 83876, 82005, 75701, 82244, 0, 0, 45000, 99234, 39100, 119841, 74140, 118576, 64861, 0, 0, 0, 44999, 75834, 84388, 84507, 85987, 79332, 0, 0, 0, 0, 45000, 60801, 118908, 80230, 119899, 0, 0, 0, 0, 0, 44993, 80745, 75033, 76204, 0, 0, 0, 0, 0, 0, 44996, 62475, 81050, 0, 0, 0, 0, 0, 0, 0, 44206, 90982, 0, 0, 0, 0, 0, 0, 0, 0, 44997]
private def index11 : shiftIndexOk points E11 I11 14 = true := by decide
private def lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 5 = true := by decide
private def fast11 : SevenPointCertificate.groupRows E11
    (SevenPointCertificate.resZ E11 A11 B11 w11) = true := by decide +kernel
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true :=
  SevenPointCertificate.shiftRow_of_fast E11 A11 B11 w11 _ lengths11
    (SevenPointCertificate.fast_of_group _ _ fast11)

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I1 w1 ++ shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (3020573, [78484, 69927, 63328, 73301, 79889, 83391, 92544, 64279, 52405, 78489, 76829, 74925, 84548, 73276, 60421, 69389, 71987, 85976, 90899, 66698, 86057, 87346, 60368, 63358, 72918, 67460, 94591, 83018, 80521, 58572, 78986, 72330, 81487, 70675, 79452, 90876, 85022, 77502, 68667, 70382]),
  (3162672, [86185, 93754, 110555, 106481, 111072, 49609, 127999, 89021, 81540, 66459, 86584, 51263, 65140, 64456, 53527, 87761, 76769, 88499, 61137, 20858, 91875, 70380, 55667, 60771, 85092, 136465, 30805, 62038, 77950, 86311, 95569, 91849, 89508, 69107, 85038, 59257, 74061, 89960, 82494, 89806]),
  (3198594, [61814, 61329, 63929, 96284, 85203, 90975, 58606, 91723, 80482, 88099, 66468, 69446, 117294, 84111, 54091, 75656, 137757, 88423, 74835, 75030, 87671, 70634, 109866, 53564, 84701, 24689, 58208, 71307, 78620, 77006, 79859, 130253, 78232, 74277, 121229, 51040, 51766, 79724, 105937, 88456]),
  (3027672, [88643, 95863, 113959, 95353, 106291, 73722, 95110, 115033, 85879, 98317, 86906, 61094, 83939, 43272, 73750, 66883, 69614, 55524, 56326, 21484, 82911, 77134, 42001, 62290, 73095, 127541, 34734, 81447, 81011, 49969, 86829, 77736, 83360, 63183, 84425, 48187, 63493, 80472, 47802, 93090]),
  (3049047, [100344, 64260, 67565, 115474, 59304, 54372, 66830, 80603, 79271, 40927, 98705, 83746, 67464, 76290, 104037, 93051, 90487, 75764, 57174, 78067, 47617, 102468, 91283, 70437, 87358, 72609, 118397, 73660, 94797, 69596, 72835, 41561, 92870, 51186, 87508, 15832, 119532, 54403, 83987, 47376]),
  (3037423, [69533, 95099, 62259, 32812, 59262, 50104, 73477, 56868, 63672, 116983, 39246, 62024, 76886, 67419, 101682, 116654, 85972, 64293, 58717, 71506, 51740, 92129, 62856, 58711, 56555, 85244, 95493, 95875, 105523, 133446, 34237, 97837, 92642, 74296, 62181, 73427, 74125, 121523, 77871, 67244]),
  (3098672, [55410, 41423, 103319, 79576, 79821, 84122, 82160, 67726, 121598, 109969, 34440, 68862, 34866, 96892, 96902, 91641, 65479, 66063, 58870, 78910, 101623, 99597, 61449, 105232, 99418, 51396, 93448, 105224, 78570, 72139, 86195, 60928, 93739, 69432, 71529, 96842, 51841, 34720, 58020, 89281]),
  (2813313, [41119, 70832, 68073, 113284, 45135, 66297, 60179, 49311, 86672, 63622, 77874, 73707, 58285, 25428, 74775, 39342, 70169, 71188, 91153, 70652, 109700, 55106, 59073, 111496, 39770, 58332, 53099, 76145, 74091, 104428, 41018, 47115, 53593, 90938, 99026, 78296, 101718, 89666, 84503, 69103]),
  (3089694, [143833, 105036, 90037, 55345, 64218, 57662, 88188, 91046, 101452, 66370, 74542, 84621, 92179, 102013, 88722, 73713, 84987, 94708, 75246, 86122, 64674, 68083, 39114, 83568, 27872, 37738, 69351, 57823, 53703, 77359, 80618, 90748, 41916, 97070, 55882, 91890, 102505, 61192, 94274, 74274]),
  (2830181, [34212, 86989, 94132, 64905, 41496, 112276, 98193, 127147, 82222, 40333, 48656, 59092, 71381, 85436, 40698, 76932, 53177, 88256, 88321, 66661, 5618, 49768, 99338, 89039, 98714, 80786, 95270, 56427, 81187, 57205, 43595, 72645, 52860, 55852, 59601, 85769, 75919, 92629, 60078, 57366]),
  (3085787, [54658, 51714, 57846, 41177, 100569, 85407, 81032, 64143, 69976, 62237, 96990, 103778, 107876, 57871, 91876, 92327, 60289, 73703, 84126, 111098, 77498, 31886, 80304, 111923, 45306, 120080, 89254, 63154, 91314, 49112, 79043, 105475, 95397, 111330, 60762, 47723, 69380, 46723, 70443, 90987]),
  (3138767, [56659, 102775, 96525, 95203, 69902, 59077, 58426, 29987, 83718, 83382, 129745, 120636, 92448, 103598, 68792, 76335, 105720, 60449, 92895, 91131, 54894, 93779, 64589, 79853, 121404, 80303, 67101, 60228, 47206, 59718, 48461, 55566, 83015, 98919, 55399, 103942, 50469, 83151, 66206, 87161]),
  (2925777, [131409, 114805, 77701, 58807, 54464, 62868, 81579, 99824, 88641, 61493, 50893, 75181, 78132, 91805, 101887, 52295, 82445, 60290, 93153, 73547, 63139, 89503, 36095, 96471, 31144, 44065, 70787, 54893, 53013, 56241, 121659, 85079, 42205, 96556, 54142, 73922, 55850, 69126, 91271, 49397]),
  (3276005, [82950, 105607, 65547, 90909, 53770, 59705, 54134, 52509, 87733, 92009, 135345, 111982, 81017, 101521, 73151, 70001, 91597, 44092, 107266, 85164, 63211, 97231, 87787, 74867, 112271, 90526, 85349, 55055, 46418, 94939, 83538, 87521, 83542, 98623, 85073, 106915, 61603, 85203, 20540, 109784]),
  (2903561, [101267, 72122, 46015, 69322, 111452, 101727, 32343, 93919, 44448, 75235, 55099, 63718, 35940, 76920, 49547, 76090, 57243, 110294, 52814, 99790, 98302, 98691, 117285, 61149, 64104, 96931, 52948, 63963, 31218, 79761, 72454, 31679, 62347, 88065, 61856, 72478, 66454, 87528, 71424, 99619])
]
private def row1 : MatrixRow := [
  (3154936, [76463, 74028, 82684, 70427, 70204, 68043, 65842, 86891, 70452, 83975, 68757, 60866, 83124, 93298, 68689, 78164, 70789, 78223, 97423, 73842, 101335, 86117, 76330, 77064, 75837, 79596, 94457, 79711, 89008, 66795, 84501, 69865, 81378, 88689, 65200, 86387, 76480, 88348, 87405, 78249]),
  (3165374, [62949, 87063, 89319, 64242, 68450, 95043, 49984, 98828, 85386, 101538, 65521, 77198, 99878, 85492, 94011, 43658, 141580, 106417, 99936, 78022, 90346, 54558, 97572, 44987, 88677, 60183, 46894, 94603, 59495, 59056, 46320, 128220, 69714, 69093, 106222, 47539, 75515, 57044, 84335, 90486]),
  (3271639, [61418, 79231, 74838, 100442, 82963, 104235, 82850, 90149, 69440, 82928, 60598, 77105, 133500, 77655, 73363, 64819, 130386, 81857, 80886, 83299, 93297, 66241, 119038, 55167, 92896, 21793, 40470, 82703, 79878, 73986, 64734, 120910, 88488, 86476, 107567, 51832, 82311, 80176, 94418, 77296]),
  (2857179, [80491, 76636, 44511, 60490, 104098, 81294, 61986, 78854, 29917, 50649, 39326, 84273, 45653, 105116, 71188, 66548, 64521, 108677, 25165, 106883, 98296, 107635, 93594, 80551, 68172, 93894, 42055, 59849, 65888, 59206, 46148, 50452, 62375, 75530, 95324, 67147, 55285, 109733, 57082, 82687]),
  (3025933, [127384, 65471, 71281, 91944, 79987, 62087, 27581, 66739, 93026, 32022, 87767, 75233, 61695, 65891, 93848, 80334, 80544, 75615, 85731, 63086, 56465, 92355, 92785, 88723, 101535, 66669, 93416, 99521, 100265, 54973, 79771, 54746, 94590, 50626, 100756, 34495, 110516, 71093, 69263, 26104]),
  (2920471, [77532, 87341, 36982, 34015, 54442, 88563, 96863, 62746, 54742, 121071, 71964, 29606, 67712, 58700, 88653, 98211, 90088, 49631, 82078, 74082, 31532, 108356, 61327, 57976, 47662, 79636, 93584, 106829, 84402, 123284, 48256, 86158, 79473, 76224, 68061, 57410, 66339, 91300, 58282, 69358]),
  (3139177, [62377, 44263, 100015, 67294, 85267, 87969, 103367, 85960, 105195, 94630, 56234, 77812, 48372, 63316, 79999, 116848, 47662, 91236, 47761, 85468, 104897, 93419, 63055, 92327, 118172, 41313, 86542, 94640, 59015, 107393, 83548, 75274, 80073, 86652, 99075, 103296, 62616, 29258, 60944, 46623]),
  (3168968, [67138, 91126, 82186, 123275, 79481, 76894, 72390, 37426, 96389, 93174, 102594, 141408, 75054, 120456, 56213, 63352, 94490, 43413, 84274, 75019, 55688, 84058, 67906, 74499, 98433, 90599, 84317, 88994, 63964, 84955, 51384, 61467, 60542, 101287, 55994, 106801, 48498, 90443, 56921, 66466]),
  (2998771, [131392, 112187, 91188, 52366, 62839, 56658, 98144, 93793, 74293, 70329, 59727, 102209, 73813, 82847, 98763, 67494, 90554, 86922, 79039, 81246, 52330, 74157, 37795, 89986, 21848, 40375, 73741, 47940, 67009, 60830, 113416, 84733, 27750, 91205, 76757, 80868, 76080, 61302, 85669, 69177]),
  (2790714, [92707, 45187, 65783, 57874, 49652, 64572, 88647, 50993, 74458, 66506, 74323, 78657, 94381, 64571, 62081, 51669, 59409, 15761, 59534, 109090, 96202, 59383, 85615, 38112, 78109, 83706, 57784, 74973, 89601, 91837, 104901, 88941, 52594, 6964, 32262, 95266, 90513, 74242, 91108, 72746]),
  (2962466, [49916, 47827, 27452, 45564, 99422, 94757, 80844, 53895, 109592, 63093, 87289, 105273, 79736, 53210, 68046, 101791, 74693, 92346, 47279, 75632, 88609, 25514, 71031, 94706, 49028, 113450, 114710, 78387, 73723, 31602, 80642, 94683, 103419, 114479, 41554, 61296, 52952, 61580, 72216, 81228]),
  (2778807, [43540, 86031, 96906, 68327, 60537, 84141, 76125, 114368, 72377, 76280, 74522, 66320, 85574, 71989, 59087, 70620, 52123, 85422, 89353, 57365, 16828, 41793, 97234, 84842, 88824, 57275, 113277, 30360, 71485, 44673, 44020, 55704, 84096, 15817, 63590, 91718, 66368, 81004, 45195, 93697]),
  (3026303, [107818, 109339, 62046, 87466, 76700, 74769, 90232, 71917, 81218, 53739, 47415, 68060, 101383, 65308, 114618, 64465, 96202, 75048, 75576, 71393, 39504, 89876, 37576, 96776, 52919, 37557, 84106, 49451, 40415, 64245, 133319, 80447, 43293, 99282, 61084, 93166, 79787, 73357, 101909, 73522]),
  (3047292, [100284, 65030, 69807, 98538, 64239, 50450, 49557, 92960, 77064, 36282, 101236, 70911, 65509, 86256, 120916, 72256, 87885, 80023, 67388, 70827, 52231, 87105, 98862, 53248, 89917, 74130, 106565, 85072, 105832, 83815, 66636, 39396, 103262, 70661, 75969, 28356, 130835, 31878, 75159, 60945])
]
private def row2 : MatrixRow := [
  (3060211, [76986, 62001, 78797, 79866, 83756, 65133, 91120, 78266, 62257, 71951, 81699, 69177, 80422, 94616, 66190, 63842, 78780, 82396, 89518, 86363, 76871, 79560, 69211, 73647, 52727, 88974, 87505, 85058, 80376, 74497, 64784, 70345, 78635, 68793, 80489, 88288, 74155, 66964, 95077, 61119]),
  (3136849, [106936, 57794, 109147, 116760, 96849, 32883, 104763, 97209, 81159, 90084, 71836, 72150, 66809, 57944, 90567, 96731, 82847, 64277, 61704, 21704, 98248, 56929, 53735, 55505, 80064, 113612, 56944, 80552, 100098, 47237, 72140, 79250, 93467, 76602, 93836, 69126, 58010, 115840, 50437, 105064]),
  (3185539, [51247, 51653, 136420, 54956, 100721, 88426, 108191, 79836, 92354, 81885, 52915, 84127, 23909, 63082, 94762, 109261, 80309, 81059, 61350, 104936, 98560, 97311, 62796, 85367, 101183, 42396, 89045, 92415, 67690, 108518, 96203, 71170, 92198, 58907, 74308, 99739, 68781, 38741, 61020, 77792]),
  (2768066, [39455, 61269, 78106, 82923, 59634, 59475, 60020, 65837, 80361, 59560, 93908, 69877, 57548, 45739, 50202, 35622, 48893, 67996, 92866, 65878, 119069, 38346, 56843, 105694, 56663, 40577, 64123, 64966, 84960, 127556, 51294, 60245, 49568, 104021, 104777, 66360, 99518, 72624, 47120, 78573]),
  (2903687, [86090, 78893, 42883, 59734, 91940, 70302, 81078, 49948, 49008, 50326, 39787, 81620, 46784, 103635, 51214, 65889, 54873, 124708, 52773, 111247, 79747, 98484, 102870, 68219, 82210, 68180, 22545, 53231, 42218, 68830, 67488, 45386, 101936, 92802, 77770, 79745, 85851, 100532, 65040, 107871]),
  (3131321, [94379, 88641, 69863, 92970, 93947, 65703, 31624, 76535, 98626, 25917, 75662, 59188, 83744, 86568, 99795, 69409, 71862, 78898, 79378, 65485, 70684, 78632, 84452, 66002, 107771, 68107, 113377, 113080, 87834, 81003, 91284, 54853, 114055, 74196, 63147, 32890, 136120, 71210, 72188, 42242]),
  (2730812, [79947, 69536, 92659, 37214, 62476, 63300, 59089, 51090, 70887, 76305, 82712, 75522, 60905, 62998, 78634, 42133, 29635, 10906, 54184, 97209, 94634, 63873, 90056, 34981, 97502, 78750, 77014, 70954, 72241, 46697, 105052, 77246, 30561, 44120, 77458, 77455, 71641, 89502, 113927, 59807]),
  (3041261, [42644, 60604, 56248, 46224, 105767, 101345, 88864, 48633, 104727, 80377, 107611, 98334, 109115, 34049, 79754, 110867, 75463, 90704, 50464, 107403, 65533, 54341, 68870, 84554, 43008, 108970, 93851, 44810, 94488, 26456, 80463, 82641, 105254, 107340, 64012, 56239, 78120, 55348, 58024, 69742]),
  (2993649, [136157, 111019, 74981, 65386, 39917, 57232, 104903, 96062, 93701, 60052, 51321, 75316, 93500, 77388, 86439, 89869, 90822, 67296, 81729, 75917, 82294, 102391, 37550, 97358, 37062, 38703, 82282, 50987, 30752, 51104, 107909, 72535, 39557, 112402, 34902, 67756, 76582, 64260, 95644, 82612]),
  (2944815, [30273, 104518, 74634, 60319, 58630, 95612, 74375, 144506, 99049, 59834, 55317, 70855, 72505, 73555, 41063, 73823, 55096, 86682, 88952, 48588, 16888, 64178, 109249, 95102, 81264, 69655, 101129, 53166, 90689, 60100, 54833, 58798, 62117, 44485, 68361, 109354, 83044, 106192, 73727, 74298]),
  (2947733, [42148, 45913, 39630, 62109, 76824, 112265, 82347, 53175, 65418, 62992, 68224, 103023, 96003, 32949, 90892, 93827, 71573, 90584, 75433, 93169, 60670, 50917, 54534, 88836, 75878, 137604, 86782, 62453, 91743, 49735, 88160, 99197, 84081, 104618, 51124, 47644, 56164, 48606, 75830, 74659]),
  (2720759, [104390, 40616, 78146, 29161, 36167, 70926, 45171, 63266, 59851, 89182, 75823, 78702, 108549, 60363, 69034, 56190, 53164, 19445, 61837, 68326, 76293, 68093, 110068, 60737, 90819, 73955, 29103, 89687, 90378, 75506, 103583, 50202, 62831, 38832, 60992, 84105, 49818, 70130, 111202, 56116]),
  (3165116, [57494, 53659, 89657, 98521, 78969, 113076, 111370, 72813, 74924, 104644, 70456, 70564, 43762, 97209, 103563, 113223, 56984, 75990, 55065, 76153, 84471, 88377, 71531, 128021, 103130, 55849, 73481, 94828, 46770, 95624, 100589, 87002, 85191, 32027, 81807, 91134, 63945, 26878, 65021, 71344])
]
private def row3 : MatrixRow := [
  (3140170, [68749, 74259, 71547, 69376, 90252, 79645, 78102, 71692, 71628, 90483, 72197, 79279, 82540, 81671, 68209, 61258, 60493, 89358, 87126, 70859, 68599, 83221, 64367, 80962, 78980, 74328, 96090, 85120, 92473, 68415, 86127, 67227, 71988, 76887, 89155, 79453, 83091, 86982, 98498, 89484]),
  (2866374, [80869, 116777, 44546, 32666, 77472, 63176, 80482, 61479, 49653, 107799, 65842, 30622, 59020, 65569, 80369, 117397, 73847, 47238, 69244, 57384, 34491, 73214, 59669, 53033, 78214, 59409, 86899, 103212, 86059, 116621, 28002, 99344, 79251, 91246, 63570, 70214, 86259, 82004, 66261, 67951]),
  (3193331, [50249, 59041, 81132, 89320, 90058, 101157, 117902, 76873, 99565, 99278, 55376, 82597, 46880, 83034, 105231, 111862, 50541, 72447, 57362, 101845, 103663, 87698, 47649, 105226, 112768, 54413, 68107, 95138, 39163, 80148, 81219, 77825, 101970, 61616, 81912, 125051, 71046, 41702, 78910, 46357]),
  (2830946, [22060, 72313, 74351, 101895, 56791, 32151, 42614, 62433, 81797, 53196, 66674, 77425, 61434, 41557, 56458, 57799, 71434, 72488, 99539, 76780, 117441, 78073, 48788, 102906, 38023, 82867, 68505, 57132, 63488, 125512, 58530, 76996, 62323, 87824, 102878, 71414, 79284, 79707, 89253, 58813]),
  (2770559, [93097, 75919, 41440, 89724, 98408, 66510, 49285, 81638, 29578, 73487, 62248, 69054, 65634, 96301, 45549, 70821, 23365, 115444, 35165, 104587, 83138, 101020, 108600, 75402, 62883, 66504, 43011, 69852, 47824, 63403, 52961, 60559, 67748, 68653, 64113, 67092, 54724, 83828, 50140, 91850]),
  (2752735, [39085, 68463, 89040, 60524, 37908, 82321, 78040, 113571, 85652, 59366, 63268, 59640, 83214, 76287, 33420, 85701, 77414, 99540, 89498, 66339, 29817, 54228, 82980, 73961, 81358, 68178, 81551, 34614, 91023, 58891, 59819, 71572, 62136, 13376, 47339, 106703, 81780, 85319, 49040, 70759]),
  (2809292, [91679, 61376, 90834, 32145, 58572, 69543, 68732, 49300, 72932, 54352, 83114, 67414, 55914, 65101, 66467, 61162, 53348, 9241, 61259, 97887, 100799, 61702, 103688, 23034, 107209, 76349, 91327, 78017, 74989, 61883, 106034, 91424, 38465, 46035, 72113, 75884, 73626, 71150, 100685, 84507]),
  (3301641, [81448, 104183, 76938, 97585, 79492, 68249, 68657, 52232, 84662, 82489, 108440, 137579, 85265, 105100, 83059, 58452, 108191, 54614, 98506, 84319, 62035, 95138, 76660, 76916, 121829, 105701, 73469, 54791, 67006, 96678, 46320, 73202, 66612, 101135, 61485, 118969, 51317, 83080, 67177, 82661]),
  (2955935, [130338, 99237, 84859, 66898, 56202, 75898, 86019, 100938, 71351, 54158, 65805, 61657, 95123, 97309, 76888, 79956, 91276, 69633, 83491, 87420, 73019, 92994, 30436, 94282, 25036, 41861, 73087, 50975, 60081, 55791, 104738, 66753, 43032, 100746, 42814, 81301, 62377, 46472, 101813, 73871]),
  (3284814, [78658, 95873, 90386, 75419, 50848, 79407, 40799, 53938, 100077, 84265, 125796, 123242, 96044, 127228, 58534, 74784, 113374, 64088, 83974, 87862, 56638, 86144, 75525, 77156, 88771, 110342, 63771, 94217, 66309, 116087, 102128, 34994, 80856, 93195, 72416, 92310, 41348, 99795, 51904, 76312]),
  (3007169, [76275, 38951, 63750, 26595, 89235, 95393, 93838, 40090, 93160, 78452, 105665, 92356, 77331, 60044, 80131, 86659, 76975, 100640, 70328, 93494, 58391, 27019, 79138, 119214, 43771, 118653, 68219, 61581, 85957, 39047, 72119, 106120, 101543, 109772, 64893, 58354, 78760, 51284, 61839, 62133]),
  (2851002, [35004, 83557, 64565, 101377, 61852, 66330, 68535, 37462, 105028, 39644, 91574, 68719, 58203, 34078, 80281, 50778, 60793, 81675, 103016, 55116, 119863, 69143, 78764, 90835, 18056, 58095, 58922, 61913, 77324, 120221, 64145, 59616, 68444, 68030, 98515, 72002, 70534, 83892, 77377, 87724])
]
private def row4 : MatrixRow := [
  (3081255, [72301, 72768, 71240, 83422, 76725, 86494, 79086, 75618, 43602, 65863, 69287, 69068, 89177, 76567, 79621, 57904, 79394, 81668, 88590, 63473, 78591, 85927, 67116, 91549, 87342, 84510, 90769, 86846, 83817, 76251, 83419, 81976, 72664, 78219, 62854, 88893, 75844, 66615, 80223, 75962]),
  (3035802, [96124, 88510, 107152, 115134, 83378, 58420, 83843, 101774, 92917, 97832, 80440, 55003, 87091, 30861, 82090, 62842, 57365, 89684, 39925, 39013, 83391, 76203, 41062, 44803, 82613, 121301, 44068, 64737, 98395, 66382, 92489, 81209, 89113, 81980, 82266, 62459, 55885, 71094, 49731, 97223]),
  (3072962, [31559, 73811, 80498, 82674, 102272, 77879, 47623, 84574, 79111, 90844, 75636, 68036, 125594, 67671, 82475, 77773, 128636, 96575, 91968, 70139, 86838, 76822, 102476, 40617, 89131, 11853, 53019, 79376, 64755, 58592, 75253, 100460, 71264, 67283, 91829, 45689, 55054, 71582, 95616, 100105]),
  (3098535, [43874, 80060, 66761, 82630, 64379, 88514, 63730, 105177, 85722, 98292, 75808, 91179, 106009, 92097, 105021, 74123, 113833, 106767, 87974, 60071, 100126, 69561, 98985, 33567, 78002, 48654, 46447, 84180, 59518, 52800, 38975, 124848, 51782, 71019, 86595, 50704, 71188, 47084, 103729, 88750]),
  (2936278, [45424, 77978, 70908, 102759, 31494, 59080, 69069, 47473, 80450, 52662, 88756, 74371, 44464, 45961, 54268, 62865, 67331, 64716, 106408, 71685, 124132, 56298, 73078, 122368, 55765, 56682, 54437, 60362, 75968, 126004, 68523, 69911, 72425, 91405, 99196, 63133, 106594, 87100, 67726, 87049]),
  (2873446, [89996, 88664, 61096, 66103, 99482, 87036, 51851, 42280, 43482, 63619, 28442, 63709, 52605, 97021, 110512, 61240, 61869, 111564, 35662, 106261, 78586, 90262, 127998, 74057, 65533, 82770, 39438, 44417, 48097, 77519, 71980, 47611, 78347, 85207, 53743, 91331, 63776, 103137, 52546, 74597]),
  (2975138, [83812, 92997, 52134, 14151, 37109, 82403, 57737, 67730, 47660, 123030, 80845, 42805, 81669, 72767, 88196, 114305, 78470, 47963, 82847, 54769, 51249, 88426, 63618, 71637, 58685, 87507, 47733, 106057, 90816, 117089, 67563, 62054, 122470, 82805, 85575, 74139, 60278, 88982, 81460, 63596]),
  (3232002, [65252, 46381, 104476, 66080, 100305, 99956, 130982, 78906, 113994, 111160, 67150, 89389, 53040, 87615, 74808, 78525, 63040, 76906, 54664, 99830, 97045, 95350, 76652, 133816, 93473, 53552, 77775, 95759, 46934, 112135, 84550, 82736, 100573, 31586, 72579, 79664, 65369, 47593, 70760, 51642]),
  (3316491, [83223, 90609, 65155, 99039, 99066, 64765, 44317, 50607, 111098, 92538, 128493, 119533, 92586, 118603, 64484, 71823, 85377, 48121, 93198, 81266, 45977, 92096, 69087, 75865, 105943, 90680, 86401, 78393, 71367, 89834, 70090, 69133, 52534, 97823, 89039, 127003, 51290, 110000, 57531, 82504]),
  (3041788, [145791, 107907, 93717, 72820, 43604, 62163, 83848, 92989, 93706, 64363, 73055, 72730, 74952, 95067, 56360, 82819, 96594, 76920, 70989, 81774, 72114, 71654, 36635, 90556, 16169, 39235, 90922, 65122, 54558, 60241, 105985, 92216, 45316, 101496, 61346, 86844, 58766, 58322, 111473, 80650]),
  (2867233, [36657, 72806, 68277, 56890, 44207, 83784, 90063, 126747, 118383, 62859, 47321, 60561, 82348, 82482, 43844, 73615, 61416, 90371, 101037, 54243, 12785, 58842, 92575, 72804, 84431, 91093, 90968, 46569, 77790, 42559, 54474, 52761, 72454, 38321, 74873, 120136, 96513, 96840, 59053, 73481])
]
private def row5 : MatrixRow := [
  (3137177, [67441, 81449, 73436, 81428, 77556, 66276, 80424, 94626, 51398, 67831, 83094, 71126, 85809, 70942, 64154, 75935, 79606, 75989, 74545, 67465, 83599, 78767, 88767, 83634, 83688, 79855, 87922, 98751, 82383, 69069, 82718, 79839, 69597, 92702, 70910, 94082, 76931, 79337, 93141, 70955]),
  (3225559, [93270, 109765, 122795, 93316, 107151, 88647, 75079, 114539, 105165, 66082, 99604, 49257, 71855, 75267, 81267, 74627, 53628, 78810, 47444, 49809, 104122, 84961, 41966, 47734, 67073, 109622, 37279, 72298, 121776, 79788, 73025, 101674, 95152, 77294, 67056, 61794, 76761, 83141, 63197, 102469]),
  (3037239, [56030, 77255, 85590, 64433, 66473, 95596, 64102, 91707, 94256, 104248, 71015, 90446, 90008, 84639, 92344, 50060, 146854, 110521, 71821, 63089, 94667, 53421, 95981, 45689, 77550, 30668, 71020, 94959, 42212, 46926, 58198, 95494, 62796, 58688, 86681, 43586, 54988, 82774, 91710, 78744]),
  (3183636, [49847, 34697, 71525, 78751, 86039, 87571, 89376, 90508, 110017, 107602, 63182, 63423, 48543, 91963, 102679, 116527, 51798, 78803, 55762, 80101, 87395, 115792, 65040, 122402, 118081, 53706, 82492, 87205, 55852, 97223, 107804, 80702, 65364, 62352, 66755, 90281, 63862, 42037, 73026, 87551]),
  (2663687, [23093, 74276, 83328, 106344, 61637, 78443, 21232, 48372, 70917, 63347, 73234, 63189, 49784, 43414, 59841, 36890, 68575, 57472, 92260, 57252, 100057, 45870, 41196, 90980, 33841, 75309, 60258, 70003, 65579, 103970, 57529, 45173, 66937, 93246, 90519, 73627, 93521, 51695, 97609, 73868]),
  (3059518, [99310, 67381, 66854, 102510, 79133, 39486, 57392, 93520, 91258, 50916, 97288, 76970, 57113, 86962, 86586, 80975, 90998, 80182, 85876, 91690, 61973, 101059, 102088, 63149, 85057, 78358, 99370, 83028, 93322, 64931, 72000, 52032, 113862, 61944, 73340, 20951, 134556, 46110, 55152, 14836]),
  (3052831, [93209, 96190, 64819, 44235, 33655, 74629, 73659, 49733, 29568, 122124, 63168, 44832, 52234, 60330, 104052, 89688, 98494, 58560, 63717, 55780, 57929, 94986, 65303, 80813, 68939, 88850, 114522, 68179, 71714, 112205, 62310, 111781, 123691, 75933, 65698, 69438, 74532, 116184, 67067, 90081]),
  (3025613, [70231, 46932, 51037, 43300, 97963, 74048, 80849, 27252, 90665, 76753, 97545, 88028, 109641, 65998, 81067, 91488, 48916, 94645, 89228, 92914, 56159, 33173, 87517, 113610, 48030, 105721, 78287, 73328, 85002, 34546, 76884, 116314, 92917, 96050, 58922, 60743, 70139, 49481, 83515, 86775]),
  (3203947, [68803, 98978, 89607, 105255, 67640, 78655, 76667, 46280, 82993, 73452, 135783, 117937, 71102, 99991, 56319, 99339, 104058, 49004, 107707, 116845, 47131, 94667, 63547, 53324, 102158, 113469, 67001, 87725, 39820, 85818, 62347, 56595, 48961, 83760, 60954, 99292, 67022, 103177, 34196, 86568]),
  (2834657, [87949, 42821, 75678, 40204, 74155, 73773, 106157, 52485, 71563, 71359, 66206, 90558, 98634, 69676, 79080, 31348, 47469, 916, 73986, 90422, 99422, 54408, 96099, 23000, 95983, 69444, 67831, 63942, 84685, 71972, 106298, 79131, 60333, 32457, 66660, 83633, 80628, 81677, 103720, 68895])
]
private def row6 : MatrixRow := [
  (3125243, [79233, 77913, 64409, 69228, 73677, 88814, 80758, 85016, 63372, 79118, 82126, 93914, 73759, 78276, 68099, 61662, 65220, 91943, 95001, 73005, 97092, 75088, 70879, 68782, 84786, 82635, 91505, 102777, 81632, 70241, 80798, 73609, 65795, 75346, 82085, 73568, 76842, 77957, 77399, 71884]),
  (3189823, [91931, 87946, 121875, 112841, 98729, 60294, 109104, 90655, 87690, 89622, 97777, 57161, 75082, 50561, 81951, 73045, 73590, 84286, 36321, 34112, 81675, 82930, 59089, 53528, 71564, 147319, 45449, 82375, 75090, 55133, 94327, 93049, 78138, 74509, 92188, 76028, 78763, 98936, 54949, 80211]),
  (2813295, [63381, 105475, 28131, 42756, 59861, 66032, 54775, 72269, 28157, 121528, 79765, 22162, 64866, 83993, 103883, 99818, 77073, 46680, 66929, 73734, 52027, 83698, 38038, 66548, 59825, 77179, 90669, 101421, 75975, 90156, 40109, 94917, 86632, 67574, 79277, 69623, 80406, 78244, 51403, 68306]),
  (3141732, [63495, 40436, 97789, 83398, 106300, 99730, 104273, 75013, 95374, 101360, 45384, 77912, 50842, 71332, 110483, 123485, 57832, 75289, 60104, 84905, 86327, 101470, 41589, 105960, 111449, 37998, 66109, 97449, 59442, 68900, 71487, 64420, 68941, 49672, 94018, 110678, 80273, 40593, 86986, 73235]),
  (2782513, [80683, 91650, 47413, 65534, 104065, 103568, 66877, 59724, 31085, 39965, 35563, 86710, 56493, 90634, 76491, 62041, 67088, 102050, 38611, 60300, 81739, 92991, 121832, 55029, 65689, 77512, 57906, 37451, 43013, 85235, 74308, 48529, 78379, 70723, 79467, 88653, 67389, 77420, 30207, 82496]),
  (2969620, [97740, 84351, 74230, 110584, 61188, 40033, 46897, 75415, 76138, 55446, 72946, 70583, 79248, 87771, 115017, 66173, 69164, 98834, 51232, 70228, 57581, 74657, 81604, 76520, 108797, 68497, 110437, 65535, 100452, 83464, 89851, 43310, 94924, 67005, 57725, 12577, 110424, 53772, 80570, 28700]),
  (2852255, [95998, 52850, 77763, 61833, 43749, 79510, 82675, 58122, 76193, 64734, 83112, 72139, 77501, 50455, 58893, 54663, 47594, 0, 48044, 102299, 89624, 69103, 127668, 39024, 75459, 72088, 67747, 78574, 92427, 72813, 100247, 98183, 57011, 35903, 57168, 103159, 81861, 63507, 111745, 70817]),
  (2949008, [60946, 56810, 70860, 53714, 101401, 91531, 82597, 32727, 76129, 51963, 89232, 100197, 93189, 38703, 85185, 94895, 50882, 84244, 80415, 81403, 46228, 19468, 82907, 101359, 53819, 93775, 103404, 76005, 86582, 59054, 60693, 91370, 111789, 103253, 42306, 55117, 37735, 64994, 91805, 90322]),
  (3023565, [59197, 26412, 41566, 54879, 93810, 92400, 77729, 68001, 67762, 72240, 93681, 98590, 89775, 52257, 68216, 98354, 91433, 80944, 58647, 98649, 57214, 12857, 68080, 109212, 53914, 108254, 82670, 58355, 91485, 54326, 106694, 105331, 96721, 114324, 56557, 62664, 79309, 59326, 76989, 84741])
]
private def row7 : MatrixRow := [
  (3054100, [69124, 61559, 83897, 71030, 73826, 79681, 73116, 90682, 50430, 73352, 84333, 83864, 63233, 79520, 72186, 63507, 68277, 78072, 93063, 68441, 72517, 83533, 63808, 69707, 72202, 67837, 83438, 84150, 87420, 59535, 80931, 76549, 92394, 79214, 76701, 96989, 75860, 82590, 87848, 79684]),
  (3053125, [104062, 73187, 74602, 86495, 62528, 57621, 43685, 83381, 75533, 36019, 93986, 95200, 79435, 61162, 116113, 75846, 100512, 82516, 83301, 64465, 59472, 93664, 104961, 83778, 102816, 78116, 85733, 92387, 123649, 71869, 81711, 33531, 102960, 69240, 64168, 23256, 102029, 34177, 56341, 39618]),
  (2992048, [80612, 97268, 26319, 45536, 74558, 78357, 70226, 74155, 54091, 124587, 51845, 47858, 64903, 85296, 89815, 91145, 87524, 29828, 77326, 43938, 45586, 98425, 65574, 64799, 52244, 87583, 96259, 87450, 74639, 130267, 48623, 114819, 94266, 78879, 65661, 75115, 90611, 74057, 67456, 84548]),
  (2838914, [31687, 63205, 84164, 101542, 59916, 49004, 48309, 40449, 75900, 83938, 59685, 55623, 66547, 33124, 73453, 36129, 76053, 74038, 91329, 56546, 120088, 62594, 68852, 125144, 43984, 66810, 68399, 58560, 85580, 101630, 55524, 55235, 62827, 96798, 98582, 70964, 101769, 100766, 70414, 63753]),
  (2776008, [78023, 65802, 53668, 76522, 103364, 82319, 61717, 71658, 10861, 45406, 24003, 90457, 45951, 85530, 80090, 70348, 52916, 95857, 54170, 91317, 62868, 99359, 115229, 77658, 79756, 100303, 19924, 61165, 39721, 72356, 75846, 67550, 61309, 84041, 82656, 61966, 53755, 76424, 51240, 92903]),
  (2929544, [51863, 106890, 82893, 71547, 55751, 105487, 103981, 109050, 90050, 46568, 63443, 27192, 72041, 105915, 36316, 82414, 69077, 77220, 100462, 60657, 42809, 32481, 93125, 100939, 94212, 88680, 102335, 45030, 95173, 64820, 51224, 55774, 55147, 42442, 69209, 75841, 61504, 81201, 62550, 96231]),
  (2896321, [97500, 61019, 79204, 27536, 79010, 55122, 101495, 51139, 62430, 83616, 83824, 81359, 81055, 46006, 68469, 59771, 51965, 9662, 73514, 112050, 106828, 62034, 111880, 34354, 106320, 73347, 65498, 70843, 80759, 74424, 100694, 60276, 39623, 41194, 69440, 67209, 80332, 84531, 124724, 76265]),
  (3224695, [86228, 87575, 89858, 112744, 76429, 94778, 50134, 45601, 97135, 85953, 126224, 106980, 99183, 120131, 38658, 89714, 94844, 47266, 98156, 115009, 56738, 92901, 49839, 70161, 100330, 85406, 68421, 63382, 71906, 102436, 57157, 55001, 80933, 88605, 64019, 92270, 39558, 97187, 64858, 60987])
]
private def row8 : MatrixRow := [
  (3136983, [76655, 69139, 83789, 84420, 80208, 86651, 81884, 74278, 58854, 94072, 70602, 62403, 86728, 68762, 71402, 66135, 75032, 91890, 85571, 78105, 78915, 68491, 87067, 74910, 70188, 79044, 102504, 88722, 74810, 80725, 89270, 62099, 73525, 88002, 64245, 79525, 84664, 85710, 85199, 72788]),
  (3046457, [83147, 80849, 110818, 129682, 89387, 43545, 115477, 95592, 61891, 60216, 89306, 40122, 69795, 62925, 73948, 89059, 70053, 79568, 55591, 36941, 80791, 80613, 44522, 44461, 71489, 115405, 33790, 87054, 96197, 59526, 90461, 97937, 94118, 77662, 64836, 71350, 45328, 96775, 73956, 82274]),
  (3152668, [51451, 73063, 75916, 93376, 80043, 102809, 70876, 83479, 85200, 85040, 46953, 65623, 113381, 97016, 60163, 81637, 129880, 66528, 74741, 83346, 73238, 55602, 97752, 54139, 91228, 25245, 60400, 79497, 75562, 58518, 72529, 113857, 81835, 78635, 134776, 42669, 57863, 84583, 101000, 93219]),
  (3144890, [93768, 98078, 110165, 110029, 109874, 78669, 104142, 86603, 105946, 77836, 106608, 45189, 84207, 35603, 101584, 76704, 54344, 90985, 67094, 44746, 73626, 79400, 79288, 32179, 44531, 106996, 19137, 75024, 100245, 86270, 78022, 77278, 86482, 72707, 84624, 86211, 54011, 78674, 60823, 87188]),
  (2932213, [117400, 79261, 31850, 69005, 101380, 105048, 67667, 64378, 32570, 59346, 46366, 89196, 38720, 81091, 43627, 81097, 70738, 106384, 66360, 81691, 93592, 101630, 102565, 67540, 68513, 86924, 38989, 55285, 51818, 60282, 55770, 43383, 88121, 68543, 84095, 92691, 81541, 73138, 71614, 113004]),
  (3107736, [93246, 54292, 63838, 83959, 76041, 68841, 58128, 111503, 98617, 21084, 96730, 87128, 74119, 85049, 107914, 84262, 80032, 75509, 62627, 54927, 61258, 103764, 110503, 47792, 90460, 74830, 116071, 65941, 73679, 84010, 64489, 42992, 99983, 84716, 96300, 37903, 127730, 54165, 90434, 42870]),
  (3029000, [131942, 124372, 80426, 68297, 63775, 62395, 96540, 97781, 92163, 36414, 45612, 79642, 112658, 81948, 78678, 70340, 88382, 69297, 81769, 84114, 79846, 85040, 28491, 108467, 36951, 43614, 83314, 68279, 54297, 56091, 99482, 77831, 53078, 87932, 50868, 75972, 61056, 63126, 95375, 73345])
]
private def row9 : MatrixRow := [
  (3212698, [84977, 76325, 78749, 78208, 74335, 68990, 61150, 85199, 71352, 91811, 82172, 83609, 80577, 72319, 81386, 79712, 59005, 87818, 90783, 78603, 79320, 56654, 87341, 90927, 76146, 80423, 84077, 88593, 87819, 79990, 89971, 75155, 86630, 69607, 73376, 90623, 83485, 92468, 84585, 88428]),
  (3202426, [53512, 86026, 57417, 108022, 82652, 105282, 74344, 85113, 90079, 89905, 100870, 74792, 105109, 76489, 80841, 81886, 121463, 91121, 77468, 77424, 101340, 74550, 111889, 57216, 66374, 14512, 56325, 83542, 74818, 61360, 64434, 105994, 81083, 50894, 112906, 46550, 41277, 82223, 115340, 79984]),
  (3267155, [74558, 65513, 84258, 79111, 77023, 99242, 79131, 100923, 85594, 100436, 57987, 68458, 117429, 101819, 68078, 55694, 141360, 82579, 86846, 77890, 113225, 51397, 114874, 46095, 90546, 39026, 53713, 82438, 64611, 72899, 51789, 117366, 80626, 84417, 104090, 52610, 84147, 89377, 90478, 79502]),
  (2871865, [29891, 47872, 73954, 95689, 50138, 63511, 65346, 59738, 105287, 54171, 88766, 65570, 58178, 28328, 51864, 42149, 71303, 76657, 91643, 58086, 114757, 84904, 54349, 120355, 51939, 69736, 65820, 61924, 55633, 115365, 50122, 74775, 52033, 99840, 81052, 61094, 107073, 113490, 78477, 80986]),
  (2905137, [96775, 77498, 44701, 75043, 107611, 66670, 57720, 58909, 30330, 61012, 39296, 61915, 46666, 115296, 64641, 41284, 90045, 130329, 50380, 92470, 103202, 99078, 102014, 76044, 63982, 93558, 77770, 50327, 72430, 62809, 68742, 32701, 85615, 69355, 68685, 84610, 40051, 85940, 73376, 86257]),
  (3087974, [73301, 79545, 66276, 68531, 62658, 42248, 72079, 53588, 84282, 85499, 125273, 117609, 106869, 114245, 44602, 63639, 81155, 64952, 104147, 72919, 55924, 98882, 61545, 82585, 123342, 98987, 47064, 79249, 52635, 94097, 67210, 56143, 65271, 107710, 78784, 95510, 31828, 70030, 52712, 85049])
]
private def row10 : MatrixRow := [
  (3064380, [70434, 78583, 69399, 81683, 77764, 84352, 72900, 69082, 67625, 95476, 80487, 82325, 68839, 80097, 67766, 70899, 59943, 93823, 81277, 72914, 68295, 69994, 67382, 67101, 85124, 58813, 85556, 84877, 92319, 67282, 105151, 73187, 70045, 86423, 65295, 78835, 81989, 84479, 70501, 76064]),
  (3143702, [88153, 84061, 131344, 126324, 112142, 62309, 64812, 102728, 88947, 90095, 86744, 37061, 88536, 58581, 74402, 84680, 52961, 79063, 62922, 38255, 70779, 82611, 58494, 54515, 63462, 127200, 59589, 78958, 81145, 77332, 90389, 100201, 77668, 69055, 84021, 73816, 50019, 75789, 69725, 84814]),
  (2895935, [69280, 95521, 49861, 24323, 65200, 73917, 74872, 72593, 52165, 108146, 86197, 35722, 62756, 70731, 101947, 97586, 69236, 66500, 49412, 66297, 42814, 92605, 53839, 40927, 47866, 66253, 91592, 116709, 85980, 125233, 15851, 93233, 82507, 90209, 75891, 68842, 68478, 94423, 75965, 74456]),
  (3105691, [61711, 42339, 136775, 48920, 88749, 90040, 90642, 85549, 112148, 89114, 39405, 86046, 39101, 73873, 84335, 81057, 80029, 98387, 63670, 93035, 88923, 94917, 46401, 111310, 114102, 51003, 69010, 109846, 62759, 91323, 74693, 67714, 90710, 56212, 81770, 87114, 50275, 29095, 60256, 83333]),
  (2879859, [112893, 54143, 79577, 45643, 57541, 64847, 69324, 45055, 76557, 48600, 96089, 70418, 53924, 62454, 71924, 41032, 57868, 15197, 54031, 79582, 87626, 44628, 89568, 53735, 113894, 80052, 81018, 89089, 72598, 52071, 93045, 103218, 58239, 38962, 87707, 106383, 90759, 86180, 119490, 74898])
]
private def row11 : MatrixRow := [
  (3074841, [75876, 66786, 66502, 88276, 74706, 77213, 83956, 67753, 62974, 93948, 80849, 86028, 77845, 79789, 73933, 78231, 63544, 82767, 85370, 79480, 57737, 62882, 67562, 67023, 72587, 64148, 80349, 94207, 79598, 73238, 96200, 76534, 64018, 73159, 85122, 81137, 94903, 75154, 70674, 92783]),
  (3012996, [101873, 67460, 62806, 93356, 86794, 54348, 55556, 92367, 75725, 32285, 96264, 78364, 68038, 83675, 115115, 68969, 85858, 60969, 91779, 65261, 63050, 91172, 93998, 63520, 100395, 73996, 97185, 85115, 91594, 52679, 61553, 50367, 104268, 71998, 90298, 26994, 132748, 32182, 57412, 35610]),
  (3045269, [86887, 113118, 42498, 37984, 59463, 76329, 74453, 63132, 50506, 114074, 60378, 45795, 75756, 62808, 86564, 122452, 96463, 55243, 75151, 56382, 63213, 104524, 60191, 61727, 59617, 87524, 91252, 94216, 86509, 134124, 22424, 100918, 84090, 74634, 83947, 69362, 90274, 79417, 67317, 74553]),
  (2969939, [33832, 81915, 90796, 49916, 48999, 88670, 92388, 118337, 90713, 44030, 53960, 58478, 63399, 55378, 54260, 100872, 92505, 100454, 105273, 96225, 41253, 79011, 79993, 68663, 90444, 78926, 89005, 58532, 111991, 49342, 62396, 49167, 55885, 48447, 79313, 116618, 73346, 95741, 49771, 71695])
]
private def row12 : MatrixRow := [
  (3094583, [75407, 60354, 89125, 77897, 84860, 62138, 90560, 84532, 44945, 76920, 76051, 76930, 82337, 79319, 65818, 86691, 80043, 87394, 86893, 78918, 78863, 61709, 77674, 69254, 76859, 71426, 83961, 73460, 72563, 93232, 86257, 76958, 68146, 87666, 82439, 88458, 82851, 73167, 80186, 62322]),
  (3215954, [62832, 115165, 104078, 111282, 93992, 50964, 101186, 108708, 90110, 79781, 78325, 74056, 73077, 71838, 86004, 85412, 41815, 75450, 36229, 52230, 103536, 68787, 46697, 58450, 69393, 109544, 32125, 75550, 87812, 64170, 104362, 94385, 147264, 73091, 74645, 87628, 79924, 97743, 75557, 72757]),
  (2822558, [102368, 86280, 50697, 78714, 106306, 80782, 68369, 37438, 47270, 69176, 35843, 80603, 36322, 91087, 49161, 85309, 84064, 108795, 23305, 93524, 78178, 85946, 99449, 66419, 66468, 66092, 53103, 47977, 41539, 57781, 68228, 35839, 75142, 84181, 85995, 69729, 74510, 97029, 53821, 99719])
]
private def row13 : MatrixRow := [
  (3065771, [76590, 65213, 69458, 87226, 78770, 88061, 62062, 84213, 74919, 77106, 55916, 67814, 90929, 87445, 70181, 83213, 56690, 71773, 101436, 86109, 90667, 65458, 66960, 74657, 71755, 83760, 84051, 80702, 78975, 76180, 87644, 78303, 68695, 74061, 82416, 67711, 84730, 74976, 61646, 77300]),
  (2727131, [21444, 69707, 74669, 112522, 56136, 62591, 73966, 52814, 70353, 68629, 82725, 73214, 34406, 56780, 71985, 28599, 67802, 64478, 81279, 45224, 123913, 70973, 59910, 121795, 53999, 46655, 50882, 64934, 88501, 97557, 48331, 60445, 44593, 93556, 59225, 63122, 103475, 84937, 70728, 50277])
]
private def row14 : MatrixRow := [
  (3136326, [78251, 76986, 96444, 72203, 83909, 62447, 78739, 71643, 65881, 94319, 75057, 92239, 71133, 80938, 68718, 80752, 59497, 88821, 91819, 76986, 76436, 79417, 85220, 72908, 61351, 75930, 101607, 79210, 76287, 72508, 72945, 88824, 68724, 82009, 89418, 72978, 83503, 80469, 82547, 67253])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private def certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private def cells : cellsOk 40 4194304 certificate = true := by decide +kernel
private def packed0 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 75595 (40 * (75595 * 75595))
    certificate 0 2 = true := by decide +kernel
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 75595 (40 * (75595 * 75595)) certificate 0 2 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed0
private def packed1 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 75595 (40 * (75595 * 75595))
    certificate 2 3 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 75595 (40 * (75595 * 75595)) certificate 2 3 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed1
private def packed2 : s105Packed (2 ^ 64) ((2 ^ 64) ^ (40 - 1)) shifts wK bK hits (65536 * 65536) 75595 (40 * (75595 * 75595))
    certificate 5 10 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 75595 (40 * (75595 * 75595)) certificate 5 10 = true :=
  s105Hoist_of_packed 40 4194304 (2 ^ 64) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _ cells _ _ packed2

private theorem maskSpec (i : Fin 25) :
    (0x011efdb : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x011efdb : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x011efdb : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x011efdb : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x011efdb : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x011efdb : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 75595 40 certificate certificateShape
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

end Mask11EFDB

end PuritySupport15

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro ψ hψ ⟨m, hm, hmask⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact PuritySupport15.Mask11BFCF.bound ψ hψ hmask
  · exact PuritySupport15.Mask11EDFE.bound ψ hψ hmask
  · exact PuritySupport15.Mask11EEFE.bound ψ hψ hmask
  · exact PuritySupport15.Mask11EF7E.bound ψ hψ hmask
  · exact PuritySupport15.Mask11EFCF.bound ψ hψ hmask
  · exact PuritySupport15.Mask11EFDB.bound ψ hψ hmask
