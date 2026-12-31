import OMAReductions.R_target_discounted_sum_decidable_R1
import Mathlib

-- Step target-discounted-sum-decidable.R1.H1
-- Credit: @charlesbreeze
-- Credit: @vmancier for the statement, @winsid96 for the reduction and the arithmetic goal.
-- Credit: Boker, Henzinger and Otop for the source problem.
-- Source: https://arxiv.org/abs/2511.22979
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420537
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42e87c101ea88d85c9338f491cde75678bb77a90/reductions/target-discounted-sum-decidable.R1.lean
-- Credit: GPT-6 for the proof and the decoding lemmas adapted from @charlesbreeze's
-- unpublished discounted-sum-automata-equivalence.R1.H2 draft (5d7457e40e).
-- Source: https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Data/Rat/Denumerable.lean
-- Source: https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Logic/Denumerable.lean
-- Source: https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Computability/RE.lean

namespace OMA.OrbitArithmetic

open Primrec

/- Rational inputs are coded by their rank among the legal numerator and
denominator pairs. Recover that pair by a bounded primitive recursive search.
This uses the actual Denumerable instance of the input, without changing it. -/

def raw (x : ℚ) := Nat.pair (Equiv.intEquivNat x.num) x.den

abbrev legalDec : DecidablePred (fun n => n ∈ Set.range raw) :=
  Encodable.decidableRangeEncode ℚ

def countBefore (k : ℕ) : ℕ :=
  (List.range k).countP (fun n => @decide _ (legalDec n))

theorem rank_eq (x : ℚ) :
    @Encodable.encode ℚ (inferInstance : Primcodable ℚ).toEncodable x = countBefore (raw x) := by
  rfl

theorem zig (z : ℤ) :
    (Equiv.intEquivNat z + 1) / 2 = z.natAbs := by
  cases z with
  | ofNat n => change (2*n + 1)/2 = n; omega
  | negSucc n => change (2*n + 1 + 1)/2 = n+1; omega

theorem legal (n : ℕ) :
    (n ∈ Set.range raw) ↔ 0 < n.unpair.2 ∧
      Nat.Coprime ((n.unpair.1 + 1)/2) n.unpair.2 := by
  constructor
  · rintro ⟨x,rfl⟩
    unfold raw
    rw [Nat.unpair_pair]
    exact ⟨x.pos, by rw [zig]; exact x.reduced⟩
  · rintro ⟨positive,copr⟩
    let z := Equiv.intEquivNat.symm n.unpair.1
    have hz : Equiv.intEquivNat z = n.unpair.1 := Equiv.apply_symm_apply _ _
    have hc : Nat.Coprime z.natAbs n.unpair.2 := by rw [← zig, hz]; exact copr
    refine ⟨⟨z, n.unpair.2, positive.ne', hc⟩, ?_⟩
    change Nat.pair (Equiv.intEquivNat z) n.unpair.2 = n
    rw [hz, Nat.pair_unpair]

theorem coprDD (a b : ℕ) (hb : 0 < b) :
    Nat.Coprime a b ↔ ¬ ∃ d < b + 1, 1 < d ∧ a % d = 0 ∧ b % d = 0 := by
  constructor
  · rintro c ⟨d,_,hd,e,f⟩
    exact hd.ne' (Nat.eq_one_of_dvd_coprimes c (Nat.dvd_of_mod_eq_zero e) (Nat.dvd_of_mod_eq_zero f))
  · intro h
    by_contra hn
    have hg := Nat.gcd_pos_of_pos_right a hb
    have hu := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
    unfold Nat.Coprime at hn
    exact h ⟨a.gcd b,by omega,by omega, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b),
      Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)⟩

theorem preLegal : PrimrecPred (fun n => n ∈ Set.range raw) := by
  have pa : Primrec (fun n : ℕ => (n.unpair.1 + 1)/2) :=
    nat_div.comp (succ.comp (fst.comp unpair)) (const 2)
  have pb : Primrec (fun n : ℕ => n.unpair.2) := snd.comp unpair
  have rel : PrimrecRel (fun d n : ℕ => 1 < d ∧ ((n.unpair.1 + 1)/2) % d = 0 ∧
      n.unpair.2 % d = 0) :=
    (nat_lt.comp (const 1) fst).and
      ((Primrec.eq.comp (nat_mod.comp (pa.comp snd) fst) (const 0)).and
        (Primrec.eq.comp (nat_mod.comp (pb.comp snd) fst) (const 0)))
  have hd := rel.exists_lt.comp (succ.comp pb) Primrec.id
  apply ((nat_lt.comp (const 0) pb).and hd.not).of_eq
  intro n
  rw [legal]
  exact and_congr_right fun h => (coprDD _ _ h).symm

theorem count_mono {i j : ℕ} (h : i ≤ j) : countBefore i ≤ countBefore j :=
  (List.range_sublist.mpr h).countP_le

theorem count_lt {i j : ℕ} (h : i < j) (hi : i ∈ Set.range raw) :
    countBefore i < countBefore j := by
  apply lt_of_lt_of_le _ (count_mono h)
  have h' : @decide _ (legalDec i) = true := @decide_eq_true _ (legalDec i) hi
  simp [countBefore, List.range_succ, h']

theorem enough (k : ℕ) : k ≤ countBefore (Nat.pair k 1) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h := Nat.pair_lt_pair_left 1 (Nat.lt_succ_self k)
    have h' : Nat.pair k 1 ∈ Set.range raw := (legal _).mpr (by simp)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (count_lt h h'))

theorem preCount : Primrec countBefore := by
  let _ := legalDec
  exact (list_length.comp ((listFilter preLegal).comp list_range)).of_eq fun n =>
    List.countP_eq_length_filter.symm

theorem preRaw : Primrec raw := by
  let rank := @Encodable.encode ℚ (inferInstance : Primcodable ℚ).toEncodable
  have pr : Primrec rank := Primrec.encode
  have bounds : PrimrecBounded raw := by
    refine ⟨_,Primrec₂.natPair.comp pr (const 1),fun x => ?_⟩
    change raw x ≤ Nat.pair (rank x) 1
    by_contra! hh
    have hl : Nat.pair (rank x) 1 ∈ Set.range raw := (legal _).mpr (by simp)
    have h := lt_of_le_of_lt (enough _) (count_lt hh hl)
    exact h.ne (rank_eq x)
  refine of_graph bounds ?_
  apply PrimrecRel.of_eq (r := fun x n => n ∈ Set.range raw ∧ rank x = countBefore n)
  · exact (preLegal.comp snd).and (Primrec.eq.comp (pr.comp fst) (preCount.comp snd))
  intro x n
  constructor
  · rintro ⟨hn,h⟩
    have e : countBefore (raw x) = countBefore n := (rank_eq x).symm.trans h
    rcases lt_trichotomy (raw x) n with lo|eq|hi
    · exact ((count_lt lo ⟨x,rfl⟩).ne e).elim
    · exact eq
    · exact ((count_lt hi hn).ne e.symm).elim
  · rintro rfl
    exact ⟨⟨x,rfl⟩,rank_eq x⟩

/- Keep signed values as two naturals divided by a positive denominator.
No normalization or unbounded search is required when extending a run. -/

abbrev Fr := ℕ × ℕ × ℕ

def val (a : Fr) : ℚ := ((a.1 : ℚ) - a.2.1) / (a.2.2 : ℚ)

def fraction (x : ℚ) : Fr :=
  let u := (raw x).unpair
  (if u.1 % 2 = 0 then u.1 / 2 else 0,
   if u.1 % 2 = 0 then 0 else (u.1+1)/2, u.2)

theorem preFrac : Primrec fraction := by
  have r := unpair.comp preRaw
  have a := fst.comp r
  have p := Primrec.eq.comp (nat_mod.comp a (const 2)) (const 0)
  exact (Primrec.ite p (nat_div.comp a (const 2)) (const 0)).pair
    ((Primrec.ite p (const 0) (nat_div.comp (succ.comp a) (const 2))).pair (snd.comp r))

theorem digits (z : ℤ) :
    let u := Equiv.intEquivNat z
    ((if u % 2 = 0 then u / 2 else 0 : ℕ) : ℚ) -
      ((if u % 2 = 0 then 0 else (u+1)/2 : ℕ) : ℚ) = z := by
  cases z with
  | ofNat k =>
    show ((if (2*k)%2=0 then (2*k)/2 else 0 : ℕ) : ℚ) -
      ((if (2*k)%2=0 then 0 else (2*k+1)/2 : ℕ) : ℚ) = (Int.ofNat k : ℤ)
    simp [show 2*k % 2 = 0 by omega, show 2*k / 2 = k by omega]
  | negSucc k =>
    show ((if (2*k+1)%2=0 then (2*k+1)/2 else 0 : ℕ) : ℚ) -
      ((if (2*k+1)%2=0 then 0 else (2*k+1+1)/2 : ℕ) : ℚ) = (Int.negSucc k : ℤ)
    rw [if_neg (by omega),if_neg (by omega),show (2*k+1+1)/2 = k+1 by omega]
    simp [Int.negSucc_eq]

theorem exactFrac (x : ℚ) : val (fraction x) = x := by
  unfold val fraction raw
  rw [Nat.unpair_pair]
  dsimp only
  rw [digits x.num, Rat.num_div_den]

theorem fracPos (x : ℚ) : 0 < (fraction x).2.2 := by
  simpa only [fraction, raw, Nat.unpair_pair] using x.pos


/- Operations on unreduced triples suffice to recognize the graphs of the
operations. Search for the canonical output code only after this test. -/

def plus (x y : Fr) : Fr :=
  (x.1 * y.2.2 + y.1 * x.2.2, x.2.1 * y.2.2 + y.2.1 * x.2.2, x.2.2 * y.2.2)

def times (x y : Fr) : Fr :=
  (x.1 * y.1 + x.2.1 * y.2.1, x.1 * y.2.1 + x.2.1 * y.1, x.2.2 * y.2.2)

theorem prePlus : Primrec₂ plus := by
  have x : Primrec (@Prod.fst Fr Fr) := fst
  have y : Primrec (@Prod.snd Fr Fr) := snd
  have d := snd.comp (snd.comp x)
  have e := snd.comp (snd.comp y)
  exact Primrec₂.mk ((nat_add.comp (nat_mul.comp (fst.comp x) e)
    (nat_mul.comp (fst.comp y) d)).pair
    ((nat_add.comp (nat_mul.comp (fst.comp (snd.comp x)) e)
      (nat_mul.comp (fst.comp (snd.comp y)) d)).pair (nat_mul.comp d e)))

theorem preTimes : Primrec₂ times := by
  have x : Primrec (@Prod.fst Fr Fr) := fst
  have y : Primrec (@Prod.snd Fr Fr) := snd
  have a := fst.comp x
  have b := fst.comp (snd.comp x)
  have c := fst.comp y
  have d := fst.comp (snd.comp y)
  exact Primrec₂.mk ((nat_add.comp (nat_mul.comp a c) (nat_mul.comp b d)).pair
    ((nat_add.comp (nat_mul.comp a d) (nat_mul.comp b c)).pair
      (nat_mul.comp (snd.comp (snd.comp x)) (snd.comp (snd.comp y)))))

theorem plus_val (x y : Fr) (hx : 0 < x.2.2) (hy : 0 < y.2.2) :
    val (plus x y) = val x + val y := by
  have dx : (0 : ℚ) < x.2.2 := by exact_mod_cast hx
  have dy : (0 : ℚ) < y.2.2 := by exact_mod_cast hy
  simp only [val, plus, Nat.cast_mul, Nat.cast_add]
  field_simp
  ring

theorem times_val (x y : Fr) : val (times x y) = val x * val y := by
  simp only [val, times, Nat.cast_mul, Nat.cast_add, div_mul_div_comm]
  ring

theorem le_iff (x y : Fr) (hx : 0 < x.2.2) (hy : 0 < y.2.2) :
    x.1 * y.2.2 + y.2.1 * x.2.2 ≤ y.1 * x.2.2 + x.2.1 * y.2.2 ↔ val x ≤ val y := by
  have dx : (0 : ℚ) < x.2.2 := by exact_mod_cast hx
  have dy : (0 : ℚ) < y.2.2 := by exact_mod_cast hy
  rw [val, val, div_le_div_iff₀ dx dy, sub_mul, sub_mul]
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  constructor <;> intro h <;> linarith only [h]

variable {A : Type} [Primcodable A]

theorem testLe {x y : A → Fr} (px : Primrec x) (py : Primrec y)
    (dx : ∀ i, 0 < (x i).2.2) (dy : ∀ i, 0 < (y i).2.2) :
    PrimrecPred (fun i => val (x i) ≤ val (y i)) := by
  have d := snd.comp (snd.comp px)
  have e := snd.comp (snd.comp py)
  exact (nat_le.comp
    (nat_add.comp (nat_mul.comp (fst.comp px) e) (nat_mul.comp (fst.comp (snd.comp py)) d))
    (nat_add.comp (nat_mul.comp (fst.comp py) d) (nat_mul.comp (fst.comp (snd.comp px)) e))).of_eq
      fun i => le_iff _ _ (dx i) (dy i)

theorem testEq {x y : A → Fr} (px : Primrec x) (py : Primrec y)
    (dx : ∀ i, 0 < (x i).2.2) (dy : ∀ i, 0 < (y i).2.2) :
    PrimrecPred (fun i => val (x i) = val (y i)) :=
  ((testLe px py dx dy).and (testLe py px dy dx)).of_eq fun _ => le_antisymm_iff.symm

/- Every rational has a code, so searching the decidable graph terminates. -/
theorem search (g : A → ℚ) (hg : PrimrecPred (fun z : A × ℚ => z.2 = g z.1)) :
    Computable g := by
  let readQ := fun n : ℕ => (@Encodable.decode ℚ
    (inferInstance : Primcodable ℚ).toEncodable n).getD 0
  have reread (q : ℚ) : readQ (@Encodable.encode ℚ
      (inferInstance : Primcodable ℚ).toEncodable q) = q := by
    unfold readQ
    rw [@Encodable.encodek ℚ (inferInstance : Primcodable ℚ).toEncodable q]
    rfl
  have pr : Primrec readQ := option_getD.comp Primrec.decode (const 0)
  let P := fun x n => readQ n = g x
  have ok : ComputablePred (fun z : A × ℕ => P z.1 z.2) :=
    (hg.comp (fst.pair (pr.comp snd))).computablePred
  have ex (x) : ∃ n, P x n := ⟨_, reread (g x)⟩
  exact (pr.to_comp.comp (Computable.find (P := P) ok ex)).of_eq fun x =>
    Nat.find_spec (ex x)

abbrev Trial := (ℚ × ℚ) × ℚ

theorem subComp : Computable₂ (fun a b : ℚ => a - b) := by
  apply Computable₂.mk
  apply search
  have a : Primrec (fun t : Trial => fraction t.1.1) := preFrac.comp (fst.comp fst)
  have b : Primrec (fun t : Trial => fraction t.1.2) := preFrac.comp (snd.comp fst)
  have c : Primrec (fun t : Trial => fraction t.2) := preFrac.comp snd
  apply (testEq (prePlus.comp c b) a (fun _ => Nat.mul_pos (fracPos _) (fracPos _))
    (fun _ => fracPos _)).of_eq
  intro t
  rw [plus_val _ _ (fracPos _) (fracPos _), exactFrac, exactFrac, exactFrac]
  exact eq_sub_iff_add_eq.symm

theorem divComp : Computable₂ (fun a b : ℚ => a / b) := by
  apply Computable₂.mk
  apply search
  have a : Primrec (fun t : Trial => fraction t.1.1) := preFrac.comp (fst.comp fst)
  have b : Primrec (fun t : Trial => fraction t.1.2) := preFrac.comp (snd.comp fst)
  have c : Primrec (fun t : Trial => fraction t.2) := preFrac.comp snd
  have bz : PrimrecPred (fun t : Trial => t.1.2 = 0) :=
    Primrec.eq.comp (snd.comp fst) (const 0)
  have cz : PrimrecPred (fun t : Trial => t.2 = 0) := Primrec.eq.comp snd (const 0)
  have prod := testEq (preTimes.comp c b) a (fun _ => Nat.mul_pos (fracPos _) (fracPos _))
    (fun _ => fracPos _)
  apply ((bz.and cz).or (bz.not.and prod)).of_eq
  intro t
  rw [times_val, exactFrac, exactFrac, exactFrac]
  by_cases h : t.1.2 = 0
  · simp [h]
  · simp [h, eq_div_iff h]

theorem leComp : Computable₂ (fun a b : ℚ => decide (a ≤ b)) := by
  have h : PrimrecRel (fun a b : ℚ => a ≤ b) := by
    have a : Primrec (fun t : ℚ × ℚ => fraction t.1) := preFrac.comp fst
    have b : Primrec (fun t : ℚ × ℚ => fraction t.2) := preFrac.comp snd
    unfold PrimrecRel
    exact (testLe a b (fun _ => fracPos _) (fun _ => fracPos _)).of_eq fun _ => by
      rw [exactFrac, exactFrac]
  exact h.decide.to_comp

end OMA.OrbitArithmetic

theorem OMA.solution : OMA.R_target_discounted_sum_decidable_R1.H1 := by
  exact ⟨OMA.OrbitArithmetic.subComp, OMA.OrbitArithmetic.divComp, OMA.OrbitArithmetic.leComp⟩
